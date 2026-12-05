module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_18932.TopChains

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse

/-!
# General-Poset Palindromicity of Chow and Augmented Chow Polynomials

This module proves palindromicity of `chowPoly P` (at degree `totalRank P - 1`) and
`augChowPoly P` (at degree `totalRank P`) for every finite graded bounded poset `P`, without any
$R$-labeling assumption, under standard Lean axioms.

The proof uses an elementary incidence-algebra and Möbius inversion recurrence on the partial
chain sums $H(u) = \sum_{\mathcal{C}_1 = u} \overline{\chi}_{P,\mathcal{C}}(x)$:

1. One-step chain decomposition gives $x H(u) = \sum_{w \in [u,\top]} \chi_{[u,w]}(x) H(w)$ for
   every $u < \top$.
2. Summing over $x \in [u,\top]$ and applying left Möbius orthogonality (`sum_Icc_posetMu_left`)
   gives $\sum_{w \in [u,\top]} x^{\mathrm{rk}(w)-\mathrm{rk}(u)} H(w) =
   x \sum_{w \in [u,\top]} H(w) - (x - 1)$ for all $u \in P$.
3. Strong induction on $\mathrm{grade}(\top) - \mathrm{grade}(u)$ proves
   $\mathrm{reflect}(\mathrm{grade}(\top) - \mathrm{grade}(u) - 1, H(u)) = H(u)$ for all
   $u < \top$, from which both `reflect_chowPoly` and `reflect_augChowPoly` follow immediately.

## Main declarations

- `Papers.«arxiv-2406.18932».reflect_chowPoly`:
  `Polynomial.reflect (totalRank P - 1) (chowPoly P) = chowPoly P` for every finite graded
  bounded poset `P`.
- `Papers.«arxiv-2406.18932».reflect_augChowPoly`:
  `Polynomial.reflect (totalRank P) (augChowPoly P) = augChowPoly P` for every finite graded
  bounded poset `P`.
- `Papers.«arxiv-2406.18932».coeff_chowPoly_symm`,
  `Papers.«arxiv-2406.18932».coeff_augChowPoly_symm`: coefficient-level palindromicity for
  `chowPoly P` and `augChowPoly P`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:evaluation}`):

- Remark on general-poset palindromicity (lines 530--535) and non-circular input to Theorem 2.6:
  `reflect_chowPoly`, `reflect_augChowPoly`, `coeff_chowPoly_symm`, `coeff_augChowPoly_symm`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Polynomial Reflection and Interval Helpers -/

section ReflectionHelpers

private lemma reflect_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, reflect_add, ih]

private lemma reflect_C_mul_X_pow (c : ℤ) {k N : ℕ} (hk : k ≤ N) :
    Polynomial.reflect N (C c * X ^ k) = C c * X ^ (N - k) := by
  have h1 : (C c).natDegree ≤ 0 := (natDegree_C c).le
  have h2 : (X ^ k : ℤ[X]).natDegree ≤ k := natDegree_X_pow_le k
  rw [show N = 0 + (N - k + k) by omega,
    reflect_mul (C c) (X ^ k) h1 (h2.trans (Nat.le_add_left k (N - k))), reflect_C]
  simp

private lemma reflect_X_pow_sub_one (n : ℕ) :
    Polynomial.reflect n (X ^ n - 1 : ℤ[X]) = -(X ^ n - 1) := by
  rw [show (X ^ n - 1 : ℤ[X]) = C (1 : ℤ) * X ^ n + C (-1 : ℤ) * X ^ 0 by
      simp [sub_eq_add_neg],
    reflect_add, reflect_C_mul_X_pow 1 le_rfl, reflect_C_mul_X_pow (-1) (Nat.zero_le n)]
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, C_1, C_neg, one_mul, neg_mul]
  ring

private lemma reflect_X_pow_sub_X (k : ℕ) :
    Polynomial.reflect (k + 1) (X ^ k - X : ℤ[X]) = -(X ^ k - X) := by
  rw [show (X ^ k - X : ℤ[X]) = C (1 : ℤ) * X ^ k + C (-1 : ℤ) * X ^ 1 by
      simp [sub_eq_add_neg],
    reflect_add, reflect_C_mul_X_pow 1 (Nat.le_succ k),
    reflect_C_mul_X_pow (-1) (Nat.succ_le_succ (Nat.zero_le k))]
  rw [show k + 1 - k = 1 by omega, show k + 1 - 1 = k by omega]
  simp only [pow_one, C_1, C_neg, one_mul, neg_mul]
  ring

private lemma intervalChi_self {P : Type*} [PartialOrder P] [Finite P] [GradeOrder ℕ P] (u : P) :
    intervalChi u u = 1 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalChi_eq_sum, Icc_self, sum_singleton]
  simp [posetMu_self]

end ReflectionHelpers

/-! ### 2. Partial Chain Sums and Incidence-Algebra Recurrence -/

section ChainReducedSum

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]

private noncomputable def chainReducedSum (u : P) : ℤ[X] :=
  let _ : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
  let _ : DecidablePred (fun C : TopChain P ↦ C.minElem = u) := Classical.decPred _
  ∑ C : TopChain P with C.minElem = u, C.chainReducedChi

private lemma chainReducedSum_eq_sum (u : P) [instFT : Fintype (TopChain P)]
    [instDP : DecidablePred (fun C : TopChain P ↦ C.minElem = u)] :
    chainReducedSum u = ∑ C : TopChain P with C.minElem = u, C.chainReducedChi := by
  rw [chainReducedSum]
  have hft : Fintype.ofFinite (TopChain P) = instFT := Subsingleton.elim _ _
  have hdp : Classical.decPred (fun C : TopChain P ↦ C.minElem = u) = instDP :=
    Subsingleton.elim _ _
  rw [hft, hdp]

private lemma chainReducedSum_top : chainReducedSum (⊤ : P) = 1 := by
  classical
  let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
  let _ := instFT
  rw [chainReducedSum_eq_sum]
  let C₀ : TopChain P :=
    ⟨{⊤}, fun x hx y hy hxy ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy,
      Finset.mem_singleton_self ⊤⟩
  have hC₀_min : C₀.minElem = ⊤ := (TopChain.minElem_eq_top_iff C₀).mpr rfl
  have hfilt : (Finset.univ.filter fun C : TopChain P ↦ C.minElem = ⊤) = {C₀} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h ↦ TopChain.ext ((TopChain.minElem_eq_top_iff C).mp h), fun h ↦ h ▸ hC₀_min⟩
  rw [hfilt, Finset.sum_singleton]
  exact TopChain.chainReducedChi_of_minElem_eq_top hC₀_min

private lemma natDegree_chainReducedSum_le {u : P} (hu : u < ⊤) :
    (chainReducedSum u).natDegree ≤ grade ℕ (⊤ : P) - grade ℕ u - 1 := by
  classical
  let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
  let _ := instFT
  rw [chainReducedSum_eq_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun C hC ↦ ?_)
  have hmin : C.minElem = u := (Finset.mem_filter.mp hC).2
  have hcard : 2 ≤ C.1.card := by
    have hmem : u ∈ C.1 := hmin ▸ C.minElem_mem
    have hpair : ({u, ⊤} : Finset P) ⊆ C.1 :=
      Finset.insert_subset_iff.mpr ⟨hmem, Finset.singleton_subset_iff.mpr C.2.2⟩
    simpa [Finset.card_pair hu.ne] using Finset.card_le_card hpair
  have hdeg := C.natDegree_chainReducedChi_le
  have hsub : totalRank P - relRank u = grade ℕ (⊤ : P) - grade ℕ u := by
    simpa [relRank_top] using relRank_sub_relRank (le_top : u ≤ ⊤)
  rw [hmin, hsub] at hdeg
  dsimp only [Function.comp_apply]
  omega

private lemma chainReducedSum_eq_sum_Ioc [LocallyFiniteOrder P] {u : P} (hu : u < ⊤) :
    chainReducedSum u = ∑ w ∈ Ioc u ⊤, intervalReducedChi u w * chainReducedSum w := by
  classical
  let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
  let _ := instFT
  rw [chainReducedSum_eq_sum]
  have hrhs :
      ∑ w ∈ Ioc u ⊤, intervalReducedChi u w * chainReducedSum w =
        ∑ p ∈ (Ioc u ⊤).sigma (fun w ↦ Finset.univ.filter fun C' : TopChain P ↦ C'.minElem = w),
          intervalReducedChi u p.1 * p.2.chainReducedChi := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [chainReducedSum_eq_sum, Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_bij
    (fun C hC ↦
      have hne : C.minElem ≠ ⊤ := (Finset.mem_filter.mp hC).2 ▸ hu.ne
      ⟨(C.eraseMin hne).minElem, C.eraseMin hne⟩)
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun C hC ↦ ?_)
  · have hmin : C.minElem = u := (Finset.mem_filter.mp hC).2
    have hne : C.minElem ≠ ⊤ := hmin ▸ hu.ne
    have hlt : u < (C.eraseMin hne).minElem := hmin ▸ C.minElem_lt_minElem_eraseMin hne
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_top⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · have hmin₁ : C₁.minElem = u := (Finset.mem_filter.mp hC₁).2
    have hmin₂ : C₂.minElem = u := (Finset.mem_filter.mp hC₂).2
    have hne₁ : C₁.minElem ≠ ⊤ := hmin₁ ▸ hu.ne
    have hne₂ : C₂.minElem ≠ ⊤ := hmin₂ ▸ hu.ne
    have herase : C₁.eraseMin hne₁ = C₂.eraseMin hne₂ := by
      have := congrArg Sigma.snd heq
      simpa using this
    apply TopChain.ext
    rw [← TopChain.insertBelow_eraseMin C₁ hne₁, ← TopChain.insertBelow_eraseMin C₂ hne₂]
    simp only [TopChain.coe_insertBelow, hmin₁, hmin₂, herase]
  · rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter] at hp
    obtain ⟨⟨huw, _⟩, _, hmin⟩ := hp
    have hu' : u < p.2.minElem := hmin.symm ▸ huw
    refine ⟨TopChain.insertBelow u p.2 hu',
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, TopChain.minElem_insertBelow u p.2 hu'⟩, ?_⟩
    have her : (TopChain.insertBelow u p.2 hu').eraseMin
        (by rw [TopChain.minElem_insertBelow]; exact hu.ne) = p.2 := by
      convert TopChain.eraseMin_insertBelow u p.2 hu'
    cases p with
    | mk w C' =>
      dsimp only at hmin her ⊢
      exact Sigma.ext (by rw [her, hmin]) (heq_of_eq her)
  · have hmin : C.minElem = u := (Finset.mem_filter.mp hC).2
    have hne : C.minElem ≠ ⊤ := hmin ▸ hu.ne
    dsimp only
    conv_lhs => rw [← TopChain.insertBelow_eraseMin C hne]
    rw [TopChain.chainReducedChi_insertBelow]
    congr 2

private lemma X_mul_chainReducedSum [LocallyFiniteOrder P] {u : P} (hu : u < ⊤) :
    X * chainReducedSum u = ∑ w ∈ Icc u ⊤, intervalChi u w * chainReducedSum w := by
  classical
  have hIcc : Icc u (⊤ : P) = insert u (Ioc u ⊤) := by
    ext w
    simp only [mem_Icc, mem_insert, mem_Ioc]
    exact ⟨fun ⟨huw, hwt⟩ ↦ (eq_or_lt_of_le huw).elim (fun h ↦ Or.inl h.symm)
        fun h ↦ Or.inr ⟨h, hwt⟩,
      fun h ↦ h.elim (fun heq ↦ by subst heq; exact ⟨le_rfl, le_top⟩)
        fun ⟨huw, hwt⟩ ↦ ⟨huw.le, hwt⟩⟩
  have hnot : u ∉ Ioc u (⊤ : P) := fun h ↦ (mem_Ioc.mp h).1.false
  have hsub :
      (X - 1) * chainReducedSum u = ∑ w ∈ Ioc u ⊤, intervalChi u w * chainReducedSum w := by
    rw [chainReducedSum_eq_sum_Ioc hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← mul_assoc, X_sub_one_mul_intervalReducedChi (mem_Ioc.mp hw).1]
  rw [hIcc, Finset.sum_insert hnot, intervalChi_self, one_mul, ← hsub]
  ring

private lemma sum_Icc_X_pow_mul_chainReducedSum [LocallyFiniteOrder P] (u : P) :
    ∑ w ∈ Icc u ⊤, X ^ (grade ℕ w - grade ℕ u) * chainReducedSum w =
      X * (∑ w ∈ Icc u ⊤, chainReducedSum w) - (X - 1) := by
  classical
  have hIcc_top : Icc u (⊤ : P) = insert ⊤ (Ico u ⊤) := by
    ext x
    simp only [mem_Icc, mem_insert, mem_Ico]
    exact ⟨fun ⟨hux, hxt⟩ ↦ (eq_or_lt_of_le hxt).elim Or.inl fun h ↦ Or.inr ⟨hux, h⟩,
      fun h ↦ h.elim (fun heq ↦ by subst heq; exact ⟨le_top, le_rfl⟩)
        fun ⟨hux, hxt⟩ ↦ ⟨hux, hxt.le⟩⟩
  have htop_not : (⊤ : P) ∉ Ico u ⊤ := fun h ↦ (mem_Ico.mp h).2.false
  let S : ℤ[X] := ∑ x ∈ Icc u ⊤, ∑ w ∈ Icc x ⊤, intervalChi x w * chainReducedSum w
  have hS_rhs : S = X * (∑ w ∈ Icc u ⊤, chainReducedSum w) - (X - 1) := by
    dsimp only [S]
    rw [hIcc_top, Finset.sum_insert htop_not, Finset.sum_insert htop_not]
    have htop_term : ∑ w ∈ Icc (⊤ : P) ⊤, intervalChi ⊤ w * chainReducedSum w = 1 := by
      rw [Icc_self, Finset.sum_singleton, intervalChi_self, chainReducedSum_top, one_mul]
    have hIco_eq :
        ∑ x ∈ Ico u ⊤, ∑ w ∈ Icc x ⊤, intervalChi x w * chainReducedSum w =
          ∑ x ∈ Ico u ⊤, X * chainReducedSum x :=
      Finset.sum_congr rfl fun x hx ↦ (X_mul_chainReducedSum (mem_Ico.mp hx).2).symm
    rw [htop_term, hIco_eq, chainReducedSum_top, ← Finset.mul_sum]
    ring
  have hS_lhs : S = ∑ w ∈ Icc u ⊤, X ^ (grade ℕ w - grade ℕ u) * chainReducedSum w := by
    let term : P → P → P → ℤ[X] := fun x w a ↦
      C (posetMu x a) * X ^ (grade ℕ w - grade ℕ a) * chainReducedSum w
    have h1 : S = ∑ x ∈ Icc u ⊤, ∑ w ∈ Icc u ⊤, ∑ a ∈ Icc u ⊤,
        if x ≤ a ∧ a ≤ w then term x w a else 0 := by
      dsimp only [S]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hux : u ≤ x := (mem_Icc.mp hx).1
      have hsub_w : Icc x (⊤ : P) = (Icc u ⊤).filter (fun w ↦ x ≤ w) := by
        ext w
        simp only [mem_Icc, mem_filter]
        exact ⟨fun ⟨hxw, hwt⟩ ↦ ⟨⟨hux.trans hxw, hwt⟩, hxw⟩, fun ⟨⟨_, hwt⟩, hxw⟩ ↦ ⟨hxw, hwt⟩⟩
      rw [hsub_w, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      split_ifs with hxw
      · rw [intervalChi_eq_sum, Finset.sum_mul]
        have hsub_a : Icc x w = (Icc u ⊤).filter (fun a ↦ x ≤ a ∧ a ≤ w) := by
          ext a
          simp only [mem_Icc, mem_filter]
          exact ⟨fun ⟨hxa, haw⟩ ↦ ⟨⟨hux.trans hxa, le_top⟩, hxa, haw⟩,
            fun ⟨_, hxa, haw⟩ ↦ ⟨hxa, haw⟩⟩
        rw [hsub_a, Finset.sum_filter]
      · symm
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [ite_eq_right_iff]
        intro ⟨hxa, haw⟩
        exact absurd (hxa.trans haw) hxw
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.sum_comm]
    have huw : u ≤ w := (mem_Icc.mp hw).1
    have hu_in : u ∈ Icc u (⊤ : P) := mem_Icc.mpr ⟨le_rfl, le_top⟩
    rw [Finset.sum_eq_single u]
    · have hxa_eq :
          ∑ x ∈ Icc u ⊤, (if x ≤ u ∧ u ≤ w then term x w u else 0) =
            term u w u := by
        rw [Finset.sum_eq_single u]
        · simp [huw]
        · intro x hx hne
          rw [ite_eq_right_iff]
          intro ⟨hxu, _⟩
          exact absurd (le_antisymm hxu (mem_Icc.mp hx).1) hne
        · intro h; exact absurd hu_in h
      rw [hxa_eq]
      dsimp only [term]
      simp [posetMu_self]
    · intro a ha hne
      by_cases haw : a ≤ w
      · have hfilt : (Icc u ⊤).filter (fun x ↦ x ≤ a ∧ a ≤ w) = Icc u a := by
          ext x
          simp only [mem_filter, mem_Icc]
          exact ⟨fun ⟨⟨hux, _⟩, hxa, _⟩ ↦ ⟨hux, hxa⟩,
            fun ⟨hux, hxa⟩ ↦ ⟨⟨hux, le_top⟩, hxa, haw⟩⟩
        rw [← Finset.sum_filter, hfilt]
        have hfactor :
            ∑ x ∈ Icc u a, term x w a =
              C (∑ x ∈ Icc u a, posetMu x a) *
                (X ^ (grade ℕ w - grade ℕ a) * chainReducedSum w) := by
          dsimp only [term]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hfactor, sum_Icc_posetMu_left u a, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne,
          C_0, zero_mul]
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [ite_eq_right_iff]
        intro ⟨_, h⟩
        exact absurd h haw
    · intro h; exact absurd hu_in h
  exact hS_lhs.symm.trans hS_rhs

private lemma X_sub_one_mul_chainReducedSum [LocallyFiniteOrder P] {u : P} (hu : u < ⊤) :
    (X - 1) * chainReducedSum u =
      (X ^ (grade ℕ (⊤ : P) - grade ℕ u) - 1) +
        ∑ w ∈ Ioo u ⊤, (X ^ (grade ℕ w - grade ℕ u) - X) * chainReducedSum w := by
  classical
  have hIcc : Icc u (⊤ : P) = insert u (insert ⊤ (Ioo u ⊤)) := by
    ext w
    simp only [mem_Icc, mem_insert, mem_Ioo]
    constructor
    · intro ⟨huw, hwt⟩
      rcases eq_or_lt_of_le huw with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hwt with rfl | hlt2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hlt1, hlt2⟩)
    · rintro (rfl | rfl | ⟨hlt1, hlt2⟩)
      · exact ⟨le_rfl, le_top⟩
      · exact ⟨le_top, le_rfl⟩
      · exact ⟨hlt1.le, hlt2.le⟩
  have htop_not : (⊤ : P) ∉ Ioo u ⊤ := fun h ↦ (mem_Ioo.mp h).2.false
  have hu_not : u ∉ insert (⊤ : P) (Ioo u ⊤) := by
    simp only [mem_insert, mem_Ioo, not_or]
    exact ⟨hu.ne, fun h ↦ h.1.false⟩
  have hrec := sum_Icc_X_pow_mul_chainReducedSum u
  rw [hIcc, Finset.sum_insert hu_not, Finset.sum_insert htop_not,
    Finset.sum_insert hu_not, Finset.sum_insert htop_not] at hrec
  simp only [Nat.sub_self, pow_zero, one_mul, chainReducedSum_top, mul_one] at hrec
  have hdiff :
      ∑ w ∈ Ioo u ⊤, (X ^ (grade ℕ w - grade ℕ u) - X) * chainReducedSum w =
        (∑ w ∈ Ioo u ⊤, X ^ (grade ℕ w - grade ℕ u) * chainReducedSum w) -
          X * ∑ w ∈ Ioo u ⊤, chainReducedSum w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hdiff]
  have h0 :
      (X * (chainReducedSum u + (1 + ∑ x ∈ Ioo u ⊤, chainReducedSum x)) - (X - 1)) -
        (chainReducedSum u +
          (X ^ (grade ℕ (⊤ : P) - grade ℕ u) +
            ∑ x ∈ Ioo u ⊤, X ^ (grade ℕ x - grade ℕ u) * chainReducedSum x)) = 0 :=
    sub_eq_zero.mpr hrec.symm
  rw [← sub_eq_zero, ← h0]
  ring

private lemma reflect_chainReducedSum {u : P} (hu : u < ⊤) :
    Polynomial.reflect (grade ℕ (⊤ : P) - grade ℕ u - 1) (chainReducedSum u) =
      chainReducedSum u := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  suffices h : ∀ (d : ℕ) (v : P), v < ⊤ → grade ℕ (⊤ : P) - grade ℕ v = d →
      Polynomial.reflect (d - 1) (chainReducedSum v) = chainReducedSum v from
    h _ u hu rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v hv hd
    have hd_pos : 1 ≤ d := by
      have := grade_strictMono (𝕆 := ℕ) hv
      omega
    have hrec := X_sub_one_mul_chainReducedSum hv
    rw [hd] at hrec
    have href := congrArg (Polynomial.reflect d) hrec
    have hlhs :
        Polynomial.reflect d ((X - 1) * chainReducedSum v) =
          (1 - X) * Polynomial.reflect (d - 1) (chainReducedSum v) := by
      have hnd1 : (X - 1 : ℤ[X]).natDegree ≤ 1 := natDegree_X_sub_C_le 1
      have hnd2 : (chainReducedSum v).natDegree ≤ d - 1 := by
        simpa [hd] using natDegree_chainReducedSum_le hv
      have hmul := reflect_mul (X - 1) (chainReducedSum v) hnd1 hnd2
      rw [show 1 + (d - 1) = d by omega] at hmul
      have h1 : Polynomial.reflect 1 (X - 1 : ℤ[X]) = 1 - X := by
        rw [show (X - 1 : ℤ[X]) = X ^ 1 - 1 by simp, reflect_X_pow_sub_one 1]
        ring
      rw [hmul, h1]
    have hrhs :
        Polynomial.reflect d
            ((X ^ d - 1) +
              ∑ w ∈ Ioo v ⊤, (X ^ (grade ℕ w - grade ℕ v) - X) * chainReducedSum w) =
          -((X ^ d - 1) +
            ∑ w ∈ Ioo v ⊤, (X ^ (grade ℕ w - grade ℕ v) - X) * chainReducedSum w) := by
      rw [reflect_add, reflect_X_pow_sub_one d, reflect_sum, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨hvw, hwt⟩ := mem_Ioo.mp hw
      set k := grade ℕ w - grade ℕ v
      set dw := grade ℕ (⊤ : P) - grade ℕ w
      have hgv_lt : grade ℕ v < grade ℕ w := grade_strictMono hvw
      have hgw_lt : grade ℕ w < grade ℕ (⊤ : P) := grade_strictMono hwt
      have hdw_lt : dw < d := by omega
      have hsplit : d = (k + 1) + (dw - 1) := by omega
      have hnd_fac : (X ^ k - X : ℤ[X]).natDegree ≤ k + 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_X_pow_le k).trans (Nat.le_succ k)
        · exact natDegree_X_le.trans (by omega)
      have hnd_Hw : (chainReducedSum w).natDegree ≤ dw - 1 := natDegree_chainReducedSum_le hwt
      rw [hsplit, reflect_mul _ _ hnd_fac hnd_Hw, reflect_X_pow_sub_X k,
        ih dw hdw_lt w hwt rfl, neg_mul]
    rw [hlhs, hrhs, ← hrec] at href
    have href' :
        (1 - X) * Polynomial.reflect (d - 1) (chainReducedSum v) =
          (1 - X) * chainReducedSum v := by
      rw [href]; ring
    exact mul_left_cancel₀ Polynomial.one_sub_X_ne_zero href'

end ChainReducedSum

/-! ### 3. General-Poset Palindromicity of `chowPoly` and `augChowPoly` -/

section Palindromicity

variable (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]

/-- General-poset palindromicity of the Chow polynomial:
`Polynomial.reflect (totalRank P - 1) (chowPoly P) = chowPoly P` for every finite graded
bounded poset `P`, without any $R$-labeling hypothesis. -/
theorem reflect_chowPoly :
    Polynomial.reflect (totalRank P - 1) (chowPoly P) = chowPoly P := by
  classical
  by_cases hr : totalRank P = 0
  · simp [hr, reflect_one]
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr
    have hbot_lt : (⊥ : P) < ⊤ := lt_of_le_of_ne bot_le fun heq ↦ by
      rw [← relRank_top, ← heq, relRank_bot] at hr
      exact hr rfl
    let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    let _ := instFT
    rw [chowPoly_eq_sum hr1, ← chainReducedSum_eq_sum (⊥ : P)]
    exact reflect_chainReducedSum hbot_lt

/-- General-poset palindromicity of the augmented Chow polynomial:
`Polynomial.reflect (totalRank P) (augChowPoly P) = augChowPoly P` for every finite graded
bounded poset `P`, without any $R$-labeling hypothesis. -/
theorem reflect_augChowPoly :
    Polynomial.reflect (totalRank P) (augChowPoly P) = augChowPoly P := by
  classical
  by_cases hr : totalRank P = 0
  · simp [hr, reflect_one]
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr
    let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
    let _ := instFT
    let _ := instLF
    have haug :
        augChowPoly P =
          ∑ w ∈ Icc (⊥ : P) ⊤, X ^ (grade ℕ w - grade ℕ (⊥ : P)) * chainReducedSum w := by
      rw [augChowPoly_eq_sum hr1, ← Finset.sum_fiberwise_of_maps_to
        (g := fun C : TopChain P ↦ C.minElem) (t := Icc (⊥ : P) ⊤)
        (fun C _ ↦ mem_Icc.mpr ⟨bot_le, le_top⟩)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [chainReducedSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hrw : relRank w = grade ℕ w - grade ℕ (⊥ : P) := by
        simpa [relRank_bot] using relRank_sub_relRank (bot_le : (⊥ : P) ≤ w)
      rw [(Finset.mem_filter.mp hC).2, hrw]
    have hIcc_top : Icc (⊥ : P) ⊤ = insert ⊤ (Ico (⊥ : P) ⊤) := by
      ext w
      simp only [mem_Icc, mem_insert, mem_Ico]
      exact ⟨fun ⟨hbw, hwt⟩ ↦ (eq_or_lt_of_le hwt).elim Or.inl fun h ↦ Or.inr ⟨hbw, h⟩,
        fun h ↦ h.elim (fun heq ↦ by subst heq; exact ⟨bot_le, le_rfl⟩)
          fun ⟨hbw, hwt⟩ ↦ ⟨hbw, hwt.le⟩⟩
    have htop_not : (⊤ : P) ∉ Ico (⊥ : P) ⊤ := fun h ↦ (mem_Ico.mp h).2.false
    have href :
        Polynomial.reflect (totalRank P) (augChowPoly P) =
          1 + ∑ w ∈ Ico (⊥ : P) ⊤, X * chainReducedSum w := by
      rw [haug, reflect_sum, hIcc_top, Finset.sum_insert htop_not]
      congr 1
      · rw [chainReducedSum_top, mul_one]
        have h := reflect_C_mul_X_pow 1 (le_refl (totalRank P))
        simp only [C_1, one_mul, Nat.sub_self, pow_zero] at h
        exact h
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwt : w < ⊤ := (mem_Ico.mp hw).2
        set rw_val := grade ℕ w - grade ℕ (⊥ : P)
        set dw := grade ℕ (⊤ : P) - grade ℕ w
        have hbw : grade ℕ (⊥ : P) ≤ grade ℕ w := grade_mono bot_le
        have hwt_g : grade ℕ w < grade ℕ (⊤ : P) := grade_strictMono hwt
        have htr : totalRank P = grade ℕ (⊤ : P) - grade ℕ (⊥ : P) := by
          simpa [relRank_top, relRank_bot] using relRank_sub_relRank (bot_le : (⊥ : P) ≤ ⊤)
        have hsplit : totalRank P = (rw_val + 1) + (dw - 1) := by omega
        have hnd1 : (X ^ rw_val : ℤ[X]).natDegree ≤ rw_val + 1 :=
          (natDegree_X_pow_le rw_val).trans (Nat.le_succ rw_val)
        have hnd2 : (chainReducedSum w).natDegree ≤ dw - 1 := natDegree_chainReducedSum_le hwt
        rw [hsplit, reflect_mul _ _ hnd1 hnd2, reflect_chainReducedSum hwt]
        have hXref : Polynomial.reflect (rw_val + 1) (X ^ rw_val : ℤ[X]) = X := by
          have h := reflect_C_mul_X_pow 1 (Nat.le_succ rw_val)
          rw [show rw_val + 1 - rw_val = 1 by omega] at h
          simp only [C_1, one_mul, pow_one] at h
          exact h
        rw [hXref]
    rw [href, haug, sum_Icc_X_pow_mul_chainReducedSum (⊥ : P),
      hIcc_top, Finset.sum_insert htop_not, chainReducedSum_top, ← Finset.mul_sum]
    ring

/-- Coefficient-level palindromicity of `chowPoly P`: for every `i ≤ totalRank P - 1`,
`(chowPoly P).coeff (totalRank P - 1 - i) = (chowPoly P).coeff i`. -/
theorem coeff_chowPoly_symm {i : ℕ} (hi : i ≤ totalRank P - 1) :
    (chowPoly P).coeff (totalRank P - 1 - i) = (chowPoly P).coeff i := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff i) (reflect_chowPoly P)
  rwa [coeff_reflect, revAt_le hi] at h

/-- Coefficient-level palindromicity of `augChowPoly P`: for every `i ≤ totalRank P`,
`(augChowPoly P).coeff (totalRank P - i) = (augChowPoly P).coeff i`. -/
theorem coeff_augChowPoly_symm {i : ℕ} (hi : i ≤ totalRank P) :
    (augChowPoly P).coeff (totalRank P - i) = (augChowPoly P).coeff i := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff i) (reflect_augChowPoly P)
  rwa [coeff_reflect, revAt_le hi] at h

end Palindromicity

end Papers.arxiv_2406_18932
