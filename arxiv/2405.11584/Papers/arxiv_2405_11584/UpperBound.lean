module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2405_11584.Basic

import PaperLib.Combinatorics.SetFamily.FranklWilson
import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Papers.arxiv_2405_11584.TreewidthSeparators

/-!
# Frankl--Wilson Independence Number and Upper Bound for $q$-Kneser Treewidth

Formalizes Section 2 of Klaus Metsch, "On the treewidth of generalized $q$-Kneser graphs"
(`arXiv:2405.11584v1`), under standard Lean axioms:

1. **Frankl--Wilson $t$-intersecting Erdős--Ko--Rado theorem
   (`natCard_le_qBinom_of_finrank_inf_ge`)** and **independence number
   (`indepNum_qKneserGraph_eq_of_two_mul_le`, `indepNum_qKneserGraph_eq`)**:
   for $k > t \ge 1$ and $\dim_F V > 2k - t$,
   $\alpha(K_q(V, k, t)) = \max\{\binom{n - t}{k - t}_q, \binom{2k - t}{k - t}_q\}$, proved via
   `Submodule.natCard_le_qBinom_of_isSIntersecting`, $t$-star witnesses, and projective duality
   (`qKneserGraphIsoDual`).
2. **Maximum degree bound (`maxDegree_qKneserGraph_le`)**:
   $\Delta(K_q(V, k, t)) \le \binom{n}{k}_q - \alpha(K_q(V, k, t)) - 1$ for $k > t \ge 1$ and
   $n > 2k - t$.
3. **Treewidth upper bound (`treewidth_qKneserGraph_le`,
   `treewidth_qKneserGraph_le_of_two_mul_le`)**:
   $\mathrm{tw}(K_q(V, k, t)) \le \binom{n}{k}_q - \alpha(K_q(V, k, t)) - 1$ via the Harvey--Wood
   inequality (`treewidth_le_max_maxDegree_card_sub_indepNum_sub_one`).

## Main declarations

* `Papers.«arxiv-2405.11584».natCard_le_qBinom_of_finrank_inf_ge`: Frankl--Wilson $t$-intersecting
  Erdős--Ko--Rado bound for subspaces over finite division rings.
* `Papers.«arxiv-2405.11584».indepNum_qKneserGraph_eq_of_two_mul_le`,
  `Papers.«arxiv-2405.11584».indepNum_qKneserGraph_eq`: exact independence number of
  $K_q(V, k, t)$ via the Frankl--Wilson $t$-intersecting theorem.
* `Papers.«arxiv-2405.11584».maxDegree_qKneserGraph_le_of_two_mul_le`,
  `Papers.«arxiv-2405.11584».maxDegree_qKneserGraph_le`: upper bound on $\Delta(K_q(V, k, t))$.
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_le`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_le_of_two_mul_le`: upper bound on
  $\mathrm{tw}(K_q(V, k, t))$.

## Source correspondence

* Section 2 (An upper bound for the treewidth):
  - Result `\ref{Frankl&Wilson}`: `natCard_le_qBinom_of_finrank_inf_ge`,
    `indepNum_qKneserGraph_eq_of_two_mul_le`, `indepNum_qKneserGraph_eq`.
  - Maximum degree lemma: `maxDegree_qKneserGraph_le`.
  - Corollary `\ref{upperbound}`: `treewidth_qKneserGraph_le`,
    `treewidth_qKneserGraph_le_of_two_mul_le`.
-/

public section

namespace Papers.arxiv_2405_11584

section FranklWilson

/-- **Frankl--Wilson $t$-Intersecting Erdős--Ko--Rado Theorem for Vector Spaces**: over any finite
division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, if $1 \le t \le k$ and
$2k \le \dim_F V$, then any family $\mathcal{C}$ of $k$-dimensional subspaces of $V$ such that
$\dim_F(A_1 \sqcap A_2) \ge t$ for all $A_1, A_2 \in \mathcal{C}$ satisfies
$|\mathcal{C}| \le \binom{\dim_F V - t}{k - t}_q$. -/
theorem natCard_le_qBinom_of_finrank_inf_ge {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hkV : 2 * k ≤ Module.finrank F V) {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, t ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    Nat.card 𝒞 ≤ qBinom (Nat.card F) (Module.finrank F V - t) (k - t) :=
  Submodule.natCard_le_qBinom_of_isSIntersecting ht htk hkV h𝒞
    ((Submodule.isSIntersecting_iff).mpr hInt)

end FranklWilson

section UpperBound

private lemma qBinom_le_qBinom_of_le_left {q n m k : ℕ} (hq : 1 ≤ q) (hnm : n ≤ m) :
    qBinom q n k ≤ qBinom q m k := by
  cases k with
  | zero => simp
  | succ r =>
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      rw [qBinom_succ_succ]
      have hqpow : 1 ≤ q ^ (r + 1) := Nat.one_le_pow (r + 1) q hq
      have hmul : qBinom q m (r + 1) ≤ q ^ (r + 1) * qBinom q m (r + 1) :=
        Nat.le_mul_of_pos_left _ hqpow
      exact ih.trans (hmul.trans (Nat.le_add_right _ _))

private lemma exists_tStar_indepSet {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {t k : ℕ} (htk : t ≤ k)
    (hkV : k ≤ Module.finrank F V) :
    ∃ (T : Submodule F V) (s : Finset (Grassmann.Slice F V k)),
      Module.finrank F T = t ∧
      (qKneserGraph F V k t).IsIndepSet (s : Set (Grassmann.Slice F V k)) ∧
      (∀ A : Grassmann.Slice F V k, A ∈ s ↔ T ≤ A.1) ∧
      s.card = qBinom (Nat.card F) (Module.finrank F V - t) (k - t) := by
  classical
  have htV : t ≤ Module.finrank F V := htk.trans hkV
  obtain ⟨T, -, hTdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := t)
    (by rw [finrank_top]; exact htV)
  let s : Finset (Grassmann.Slice F V k) := Finset.univ.filter fun A ↦ T ≤ A.1
  have hs_indep : (qKneserGraph F V k t).IsIndepSet (s : Set (Grassmann.Slice F V k)) := by
    intro A hA B hB _ hadj
    simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA hB
    rw [qKneserGraph_adj_iff] at hadj
    have hdim : t ≤ Module.finrank F ↥(A.1 ⊓ B.1) := by
      rw [← hTdim]
      exact Submodule.finrank_mono (le_inf hA hB)
    exact absurd hadj.2 (not_lt.mpr hdim)
  let e : s ≃ {B : Submodule F V // T ≤ B ∧ B ≤ ⊤ ∧
      Module.finrank F B = Module.finrank F T + (k - t)} :=
    { toFun := fun ⟨A, hA⟩ ↦ ⟨A.1, by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        exact ⟨hA, le_top, by rw [A.2, hTdim, Nat.add_sub_of_le htk]⟩⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨⟨B, by rw [hB.2.2, hTdim, Nat.add_sub_of_le htk]⟩, by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hB.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : s.card = qBinom (Nat.card F) (Module.finrank F V - t) (k - t) := by
    rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : T ≤ ⊤) (k - t), finrank_top, hTdim]
  refine ⟨T, s, hTdim, hs_indep, ?_, hcard⟩
  intro A
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Frankl--Wilson independence number for $q$-Kneser graphs ($n \ge 2k$)**: over any finite
field $F$ of cardinality $q = \mathrm{Nat.card}\, F$, if $1 \le t \le k$ and $2k \le \dim_F V$,
then $\alpha(K_q(V, k, t)) = \binom{\dim_F V - t}{k - t}_q$. -/
theorem indepNum_qKneserGraph_eq_of_two_mul_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t k : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkV : 2 * k ≤ Module.finrank F V) :
    (qKneserGraph F V k t).indepNum =
      qBinom (Nat.card F) (Module.finrank F V - t) (k - t) := by
  classical
  have hk_le : k ≤ Module.finrank F V := by omega
  obtain ⟨_, s_low, _, hs_indep, _, hcard_low⟩ := exists_tStar_indepSet htk hk_le
  have hlower : qBinom (Nat.card F) (Module.finrank F V - t) (k - t) ≤
      (qKneserGraph F V k t).indepNum :=
    hcard_low ▸ hs_indep.card_le_indepNum
  obtain ⟨s_max, hs_max⟩ := (qKneserGraph F V k t).exists_isNIndepSet_indepNum
  let 𝒞 : Set (Submodule F V) := Subtype.val '' (s_max : Set (Grassmann.Slice F V k))
  have hcard_𝒞 : Nat.card 𝒞 = (qKneserGraph F V k t).indepNum := by
    rw [← hs_max.card_eq, Nat.card_image_of_injective Subtype.coe_injective,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h𝒞_dim : ∀ A ∈ 𝒞, Module.finrank F A = k := by
    rintro _ ⟨A, _, rfl⟩
    exact A.2
  have h𝒞_int : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, t ≤ Module.finrank F ↥(A₁ ⊓ A₂) := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩
    by_cases heq : A₁ = A₂
    · subst heq
      rw [inf_idem, A₁.2]
      exact htk
    · have hnot : ¬ (qKneserGraph F V k t).Adj A₁ A₂ :=
        hs_max.isIndepSet hA₁ hA₂ heq
      rw [qKneserGraph_adj_iff] at hnot
      push Not at hnot
      exact hnot (Subtype.coe_ne_coe.mpr heq)
  have hupper : (qKneserGraph F V k t).indepNum ≤
      qBinom (Nat.card F) (Module.finrank F V - t) (k - t) :=
    hcard_𝒞 ▸ natCard_le_qBinom_of_finrank_inf_ge ht htk hkV h𝒞_dim h𝒞_int
  exact le_antisymm hupper hlower

/-- **Frankl--Wilson independence number for generalized $q$-Kneser graphs**: for
integers $k > t \ge 1$ and $\dim_F V > 2k - t$ over a finite field $F$ of cardinality $q$,
$\alpha(K_q(V, k, t)) = \max\{\binom{\dim_F V - t}{k - t}_q, \binom{2k - t}{k - t}_q\}$. -/
theorem indepNum_qKneserGraph_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hn : 2 * k - t < Module.finrank F V) :
    (qKneserGraph F V k t).indepNum =
      max (qBinom (Nat.card F) (Module.finrank F V - t) (k - t))
        (qBinom (Nat.card F) (2 * k - t) (k - t)) := by
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  rcases le_or_gt (2 * k) (Module.finrank F V) with hkV | hkV
  · rw [indepNum_qKneserGraph_eq_of_two_mul_le ht htk.le hkV]
    have hle : qBinom (Nat.card F) (2 * k - t) (k - t) ≤
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) :=
      qBinom_le_qBinom_of_le_left hq (by omega)
    exact (max_eq_left hle).symm
  · have hkn : k ≤ Module.finrank F V := by omega
    have h2kt : 2 * k - t ≤ Module.finrank F V := hn.le
    let iso := qKneserGraphIsoDual F V rfl hkn h2kt
    have hind : (qKneserGraph F V k t).indepNum =
        (qKneserGraph F (Module.Dual F V) (Module.finrank F V - k)
          (Module.finrank F V + t - 2 * k)).indepNum :=
      SimpleGraph.indepNum_eq_of_iso iso
    have hdual_dim : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
      Subspace.dual_finrank_eq
    have ht' : 1 ≤ Module.finrank F V + t - 2 * k := by omega
    have htk' : Module.finrank F V + t - 2 * k ≤ Module.finrank F V - k := by omega
    have hkV' : 2 * (Module.finrank F V - k) ≤ Module.finrank F (Module.Dual F V) := by
      rw [hdual_dim]
      omega
    rw [hind, indepNum_qKneserGraph_eq_of_two_mul_le ht' htk' hkV', hdual_dim]
    have hsub1 : Module.finrank F V - (Module.finrank F V + t - 2 * k) = 2 * k - t := by omega
    have hsub2 : Module.finrank F V - k - (Module.finrank F V + t - 2 * k) = k - t := by omega
    rw [hsub1, hsub2]
    have hle : qBinom (Nat.card F) (Module.finrank F V - t) (k - t) ≤
        qBinom (Nat.card F) (2 * k - t) (k - t) :=
      qBinom_le_qBinom_of_le_left hq (by omega)
    exact (max_eq_right hle).symm

private lemma maxDegree_qKneserGraph_le_aux {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V) :
    (qKneserGraph F V k t).maxDegree ≤
      qBinom (Nat.card F) (Module.finrank F V) k - (qKneserGraph F V k t).indepNum - 1 := by
  classical
  have hind : (qKneserGraph F V k t).indepNum =
      qBinom (Nat.card F) (Module.finrank F V - t) (k - t) :=
    indepNum_qKneserGraph_eq_of_two_mul_le ht htk.le hkV
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun A ↦ ?_
  have htotal : (qKneserGraph F V k t).degree A +
      ((qKneserGraph F V k t).neighborFinset A)ᶜ.card =
        qBinom (Nat.card F) (Module.finrank F V) k := by
    rw [← (qKneserGraph F V k t).card_neighborFinset_eq_degree,
      Finset.card_add_card_compl, Grassmann.card_slice]
  suffices hnonadj :
      (qKneserGraph F V k t).indepNum + 1 ≤ ((qKneserGraph F V k t).neighborFinset A)ᶜ.card by
    omega
  have htA : t ≤ Module.finrank F A.1 := by rw [A.2]; exact htk.le
  obtain ⟨T₀, hT₀A, hT₀dim⟩ := Submodule.exists_le_and_finrank_eq A.1 (h := t) htA
  have hnot_le : ¬ A.1 ≤ T₀ := fun hAT₀ ↦ by
    have hle := Submodule.finrank_mono hAT₀
    rw [A.2, hT₀dim] at hle
    omega
  have hex : ∃ v ∈ A.1, v ∉ T₀ := by
    by_contra h
    push Not at h
    exact hnot_le fun x hx ↦ h x hx
  obtain ⟨v, hvA, hvT₀⟩ := hex
  obtain ⟨T₀', hT₀'T₀, hT₀'dim⟩ := Submodule.exists_le_and_finrank_eq T₀ (h := t - 1)
    (by rw [hT₀dim]; omega)
  have hvT₀' : v ∉ T₀' := fun hv ↦ hvT₀ (hT₀'T₀ hv)
  let T₁ : Submodule F V := T₀' ⊔ F ∙ v
  have hT₁A : T₁ ≤ A.1 :=
    sup_le (hT₀'T₀.trans hT₀A) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvA))
  have hT₁dim : Module.finrank F T₁ = t := by
    rw [Submodule.finrank_sup_span_singleton hvT₀', hT₀'dim]
    omega
  have hTne : T₁ ≠ T₀ := fun heq ↦ by
    have hvT₁ : v ∈ T₁ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    rw [heq] at hvT₁
    exact hvT₀ hvT₁
  have hkt_le : k - t ≤ Module.finrank F V - Module.finrank F A.1 := by
    rw [A.2]
    omega
  obtain ⟨B₀_sub, hB₀dim, hB₀inf⟩ :=
    Submodule.exists_finrank_eq_add_and_inf_eq A.1 T₁ hT₁A hkt_le
  have hB₀k : Module.finrank F B₀_sub = k := by
    rw [hB₀dim, hT₁dim]
    omega
  let B₀ : Grassmann.Slice F V k := ⟨B₀_sub, hB₀k⟩
  let S₀ : Finset (Grassmann.Slice F V k) := Finset.univ.filter fun B ↦ T₀ ≤ B.1
  have hS₀_card : S₀.card = (qKneserGraph F V k t).indepNum := by
    rw [hind]
    let e : S₀ ≃ {B : Submodule F V // T₀ ≤ B ∧ B ≤ ⊤ ∧
        Module.finrank F B = Module.finrank F T₀ + (k - t)} :=
      { toFun := fun ⟨B, hB⟩ ↦ ⟨B.1, by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          exact ⟨hB, le_top, by rw [B.2, hT₀dim]; omega⟩⟩
        invFun := fun ⟨B, hB⟩ ↦ ⟨⟨B, by rw [hB.2.2, hT₀dim]; omega⟩, by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hB.1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe S₀, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : T₀ ≤ ⊤) (k - t), finrank_top, hT₀dim]
  have hB₀_notMem : B₀ ∉ S₀ := by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hT₀B₀
    have hT₀T₁ : T₀ ≤ T₁ := hB₀inf ▸ le_inf hT₀B₀ hT₀A
    exact hTne (Submodule.eq_of_le_of_finrank_eq hT₀T₁ (by rw [hT₀dim, hT₁dim])).symm
  have hsub : insert B₀ S₀ ⊆ ((qKneserGraph F V k t).neighborFinset A)ᶜ := by
    intro B hB
    simp only [Finset.mem_compl, SimpleGraph.mem_neighborFinset, qKneserGraph_adj_iff,
      not_and, not_lt]
    intro _
    rcases Finset.mem_insert.mp hB with rfl | hBS₀
    · rw [inf_comm, hB₀inf, hT₁dim]
    · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hBS₀
      rw [← hT₀dim]
      exact Submodule.finrank_mono (le_inf hT₀A hBS₀)
  calc (qKneserGraph F V k t).indepNum + 1
      = S₀.card + 1 := by rw [hS₀_card]
    _ = (insert B₀ S₀).card := (Finset.card_insert_of_notMem hB₀_notMem).symm
    _ ≤ ((qKneserGraph F V k t).neighborFinset A)ᶜ.card := Finset.card_le_card hsub

/-- **Maximum degree upper bound for $q$-Kneser graphs ($n \ge 2k$)**: for $k > t \ge 1$ and
$\dim_F V \ge 2k$, $\Delta(K_q(V, k, t)) \le \binom{\dim_F V}{k}_q - \alpha(K_q(V, k, t)) - 1$. -/
theorem maxDegree_qKneserGraph_le_of_two_mul_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V) :
    (qKneserGraph F V k t).maxDegree ≤
      qBinom (Nat.card F) (Module.finrank F V) k - (qKneserGraph F V k t).indepNum - 1 :=
  maxDegree_qKneserGraph_le_aux ht htk hkV

/-- **Maximum degree upper bound for generalized $q$-Kneser graphs**: for integers $k > t \ge 1$
and $\dim_F V > 2k - t$ over a finite field $F$,
$\Delta(K_q(V, k, t)) \le \binom{\dim_F V}{k}_q - \alpha(K_q(V, k, t)) - 1$. -/
theorem maxDegree_qKneserGraph_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hn : 2 * k - t < Module.finrank F V) :
    (qKneserGraph F V k t).maxDegree ≤
      qBinom (Nat.card F) (Module.finrank F V) k - (qKneserGraph F V k t).indepNum - 1 := by
  classical
  rcases le_or_gt (2 * k) (Module.finrank F V) with hkV | hkV
  · exact maxDegree_qKneserGraph_le_aux ht htk hkV
  · have hkn : k ≤ Module.finrank F V := by omega
    let iso := qKneserGraphIsoDual F V rfl hkn hn.le
    have hdeg : (qKneserGraph F V k t).maxDegree =
        (qKneserGraph F (Module.Dual F V) (Module.finrank F V - k)
          (Module.finrank F V + t - 2 * k)).maxDegree :=
      SimpleGraph.Iso.maxDegree_eq iso
    have hind : (qKneserGraph F V k t).indepNum =
        (qKneserGraph F (Module.Dual F V) (Module.finrank F V - k)
          (Module.finrank F V + t - 2 * k)).indepNum :=
      SimpleGraph.indepNum_eq_of_iso iso
    have hdual_dim : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
      Subspace.dual_finrank_eq
    have ht' : 1 ≤ Module.finrank F V + t - 2 * k := by omega
    have htk' : Module.finrank F V + t - 2 * k < Module.finrank F V - k := by omega
    have hkV' : 2 * (Module.finrank F V - k) ≤ Module.finrank F (Module.Dual F V) := by
      rw [hdual_dim]
      omega
    have hbound := maxDegree_qKneserGraph_le_aux ht' htk' hkV'
    rw [hdual_dim, qBinom_symm (Nat.card F) hkn] at hbound
    rw [hdeg, hind]
    exact hbound

/-- **Treewidth upper bound for generalized $q$-Kneser graphs**: for integers
$k > t \ge 1$ and $\dim_F V > 2k - t$ over a finite field $F$,
$\mathrm{tw}(K_q(V, k, t)) \le \binom{\dim_F V}{k}_q - \alpha(K_q(V, k, t)) - 1$. -/
theorem treewidth_qKneserGraph_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hn : 2 * k - t < Module.finrank F V) :
    (qKneserGraph F V k t).treewidth ≤
      qBinom (Nat.card F) (Module.finrank F V) k - (qKneserGraph F V k t).indepNum - 1 := by
  classical
  have htw := treewidth_le_max_maxDegree_card_sub_indepNum_sub_one (qKneserGraph F V k t)
  rw [Grassmann.card_slice] at htw
  exact htw.trans (max_le (maxDegree_qKneserGraph_le ht htk hn) le_rfl)

/-- **Treewidth upper bound for $q$-Kneser graphs ($n \ge 2k$)**: for integers $k > t \ge 1$
and $\dim_F V \ge 2k$ over a finite field $F$,
$\mathrm{tw}(K_q(V, k, t)) \le \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$. -/
theorem treewidth_qKneserGraph_le_of_two_mul_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ}
    (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V) :
    (qKneserGraph F V k t).treewidth ≤
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1 := by
  have hn : 2 * k - t < Module.finrank F V := by omega
  have h := treewidth_qKneserGraph_le (F := F) (V := V) ht htk hn
  rwa [indepNum_qKneserGraph_eq_of_two_mul_le ht htk.le hkV] at h

end UpperBound

end Papers.arxiv_2405_11584
