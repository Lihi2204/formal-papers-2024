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

public import Papers.arxiv_2405_11584.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Papers.arxiv_2405_11584.SubspacePairEstimates
import Papers.arxiv_2405_11584.TreewidthSeparators
import Papers.arxiv_2405_11584.UpperBound
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Separator Double Counting for Generalized $q$-Kneser Graphs

Formalizes the separator double-counting step from the lower-bound proof in Section 3 of
Klaus Metsch, "On the treewidth of generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under
standard Lean axioms:

* Given a generalized $q$-Kneser graph $K_q(V, k, t)$ with $1 \le t < k$ and $2k \le \dim_F V$,
  if $\mathrm{tw}(K_q(V, k, t)) \ne \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$,
  then a minimal-width balanced separator produces two adjacent $k$-subspaces $S_1, S_2$ whose
  intersection dimension $s < t$ satisfies a strict Gaussian $q$-binomial double-counting bound
  (`exists_subspace_pair_sum_bound`).

## Main declarations

* `Papers.«arxiv-2405.11584».exists_subspace_pair_sum_bound`: separator double-counting sum bound
  relating $\binom{\dim_F V - t}{k - t}_q / 2$ to subspace-pair counts over $i \in [2t - k, s]$.

## Source correspondence

* Section 3 (A lower bound for the treewidth):
  - Double-counting step in Theorem `\ref{mainwork}`: `exists_subspace_pair_sum_bound`.
-/

public section

namespace Papers.arxiv_2405_11584

private lemma card_sdiff_pos_and_compl_ncard {V : Type*} [Finite V] {X Y : Set V}
    (hXY : X ⊆ Y) :
    (Y \ X).ncard + X.ncard = Y.ncard :=
  Set.ncard_sdiff_add_ncard_of_subset hXY (Set.toFinite _)

/-- **Separator double-counting sum bound**: for a generalized $q$-Kneser graph $K_q(V, k, t)$
with $1 \le t < k$ and $2k \le \dim_F V$, if
$\mathrm{tw}(K_q(V, k, t)) \ne \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$, then
there exists an integer $s < t$ such that
$\frac{1}{2}\binom{\dim_F V - t}{k - t}_q < \sum_{i = 2t - k}^{s} \binom{s}{i}_q
\binom{k - i}{t - i}_q^2 \binom{\dim_F V - (2t - i)}{k - (2t - i)}_q$. -/
theorem exists_subspace_pair_sum_bound
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V)
    (hne : (qKneserGraph F V k t).treewidth ≠
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1) :
    ∃ s : ℕ, s < t ∧
      qBinom (Nat.card F : ℝ) (Module.finrank F V - t) (k - t) / 2 <
        ∑ i ∈ Finset.Icc (2 * t - k) s,
          qBinom (Nat.card F : ℝ) s i *
            qBinom (Nat.card F : ℝ) (k - i) (t - i) ^ 2 *
            qBinom (Nat.card F : ℝ) (Module.finrank F V - (2 * t - i))
              (k - (2 * t - i)) := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  let G := qKneserGraph F V k t
  have htw_le : G.treewidth ≤ qBinom q n k - qBinom q (n - t) (k - t) - 1 :=
    treewidth_qKneserGraph_le_of_two_mul_le (F := F) (V := V) ht htk hkV
  have htw_lt : G.treewidth < qBinom q n k - qBinom q (n - t) (k - t) - 1 :=
    lt_of_le_of_ne htw_le hne
  have hguard : qBinom q (n - t) (k - t) + G.treewidth + 2 ≤ qBinom q n k := by omega
  obtain ⟨_, _, _, _, P, _, _, _, hP_card, hP_bal⟩ :=
    exists_treeDecomposition_minimal_and_balanced_separator G
  let Y : Set (Grassmann.Slice F V k) := Pᶜ
  have hPY_card : P.ncard + Y.ncard = qBinom q n k := by
    have huniv : P.ncard + Pᶜ.ncard = Nat.card (Grassmann.Slice F V k) := by
      rw [Set.ncard_add_ncard_compl P (Set.toFinite _), Nat.card_eq_fintype_card]
    rw [Grassmann.natCard_slice F V k] at huniv
    exact huniv
  have hY_ge : qBinom q (n - t) (k - t) + 1 ≤ Y.ncard := by omega
  have hind_eq : G.indepNum = qBinom q (n - t) (k - t) :=
    indepNum_qKneserGraph_eq_of_two_mul_le (F := F) (V := V) ht htk.le hkV
  have hY_not_indep : ¬ G.IsIndepSet Y := by
    intro hY_ind
    let Yfin : Finset (Grassmann.Slice F V k) := Y.toFinset
    have hYfin_ind : G.IsIndepSet (Yfin : Set (Grassmann.Slice F V k)) := by
      simpa [Yfin] using hY_ind
    have hYfin_le : Yfin.card ≤ G.indepNum := hYfin_ind.card_le_indepNum
    have hYfin_card : Yfin.card = Y.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  have hex_edge : ∃ S₁ ∈ Y, ∃ S₂ ∈ Y, S₁ ≠ S₂ ∧ G.Adj S₁ S₂ := by
    by_contra hno
    push Not at hno
    exact hY_not_indep fun u hu v hv huv ↦ hno u hu v hv huv
  obtain ⟨S₁, hS₁Y, S₂, hS₂Y, _, hS_adj⟩ := hex_edge
  let c : (G.induce Pᶜ).ConnectedComponent :=
    (G.induce Pᶜ).connectedComponentMk ⟨S₁, hS₁Y⟩
  let X : Set (Grassmann.Slice F V k) := Subtype.val '' c.supp
  have hXY : X ⊆ Y := by
    rintro _ ⟨⟨v, hv⟩, _, rfl⟩
    exact hv
  have hS₁X : S₁ ∈ X := ⟨⟨S₁, hS₁Y⟩, rfl, rfl⟩
  have hS₂X : S₂ ∈ X := by
    refine ⟨⟨S₂, hS₂Y⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      ((SimpleGraph.induce_adj.mpr hS_adj).reachable)).symm
  have hX_ncard : X.ncard = Nat.card c := by
    rw [← c.ncard_supp, Set.ncard_image_of_injective c.supp Subtype.coe_injective]
  have h2X_le : 2 * X.ncard ≤ Y.ncard := by
    rw [hX_ncard]
    simpa [Y, Nat.card_coe_set_eq] using hP_bal c
  have hYX_lt : qBinom q (n - t) (k - t) < 2 * (Y \ X).ncard := by
    have hsum := card_sdiff_pos_and_compl_ncard hXY
    omega
  have hS_adj' : S₁.1 ≠ S₂.1 ∧ Module.finrank F ↥(S₁.1 ⊓ S₂.1) < t :=
    (qKneserGraph_adj_iff.mp hS_adj)
  let s : ℕ := Module.finrank F ↥(S₁.1 ⊓ S₂.1)
  have hs_lt : s < t := hS_adj'.2
  have hK_inf₁ : ∀ K ∈ Y \ X, t ≤ Module.finrank F ↥(S₁.1 ⊓ K.1) := by
    intro K ⟨hKY, hKX⟩
    have hK_ne : S₁ ≠ K := fun h ↦ hKX (h ▸ hS₁X)
    have hnot : ¬ G.Adj S₁ K := by
      intro hadj
      apply hKX
      refine ⟨⟨K, hKY⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.induce_adj.mpr hadj).reachable)).symm
    rw [qKneserGraph_adj_iff] at hnot
    push Not at hnot
    exact hnot (Subtype.coe_ne_coe.mpr hK_ne)
  have hK_inf₂ : ∀ K ∈ Y \ X, t ≤ Module.finrank F ↥(S₂.1 ⊓ K.1) := by
    intro K ⟨hKY, hKX⟩
    have hK_ne : S₂ ≠ K := fun h ↦ hKX (h ▸ hS₂X)
    have hnot : ¬ G.Adj S₂ K := by
      intro hadj
      apply hKX
      refine ⟨⟨K, hKY⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      have h12 : (G.induce Pᶜ).Adj ⟨S₁, hS₁Y⟩ ⟨S₂, hS₂Y⟩ :=
        SimpleGraph.induce_adj.mpr hS_adj
      have h2K : (G.induce Pᶜ).Adj ⟨S₂, hS₂Y⟩ ⟨K, hKY⟩ :=
        SimpleGraph.induce_adj.mpr hadj
      have hreach : (G.induce Pᶜ).Reachable ⟨S₁, hS₁Y⟩ ⟨K, hKY⟩ :=
        h12.reachable.trans h2K.reachable
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
    rw [qKneserGraph_adj_iff] at hnot
    push Not at hnot
    exact hnot (Subtype.coe_ne_coe.mpr hK_ne)
  let M₁ := {T₁ : Submodule F V // T₁ ≤ S₁.1 ∧ Module.finrank F T₁ = t}
  let M₂ := {T₂ : Submodule F V // T₂ ≤ S₂.1 ∧ Module.finrank F T₂ = t}
  let CType := {p : (M₁ × M₂) × ↥(Y \ X) // p.1.1.1 ≤ p.2.1.1 ∧ p.1.2.1 ≤ p.2.1.1}
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  cases nonempty_fintype F
  cases nonempty_fintype (Grassmann.Slice F V k)
  cases nonempty_fintype CType
  cases nonempty_fintype ↥(Y \ X)
  have hproj_surj : Function.Surjective (fun p : CType ↦ p.1.2) := by
    intro K
    have h1 : t ≤ Module.finrank F ↥(S₁.1 ⊓ K.1.1) := hK_inf₁ K.1 K.2
    have h2 : t ≤ Module.finrank F ↥(S₂.1 ⊓ K.1.1) := hK_inf₂ K.1 K.2
    obtain ⟨T₁, hT₁_le, hT₁_dim⟩ := Submodule.exists_le_and_finrank_eq (S₁.1 ⊓ K.1.1) h1
    obtain ⟨T₂, hT₂_le, hT₂_dim⟩ := Submodule.exists_le_and_finrank_eq (S₂.1 ⊓ K.1.1) h2
    exact ⟨⟨((⟨T₁, hT₁_le.trans inf_le_left, hT₁_dim⟩,
        ⟨T₂, hT₂_le.trans inf_le_left, hT₂_dim⟩), K),
      hT₁_le.trans inf_le_right, hT₂_le.trans inf_le_right⟩, rfl⟩
  have hYX_le_C : (Y \ X).ncard ≤ Nat.card CType := by
    rw [← Nat.card_coe_set_eq (Y \ X), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective _ hproj_surj
  let iOf (p : CType) : ℕ := Module.finrank F ↥(p.1.1.1.1 ⊓ p.1.1.2.1)
  have hiOf_mem : ∀ p : CType, iOf p ∈ Finset.Icc (2 * t - k) s := by
    intro p
    rw [Finset.mem_Icc]
    have his : iOf p ≤ s :=
      Submodule.finrank_mono (inf_le_inf p.1.1.1.2.1 p.1.1.2.2.1)
    have hsup_le : Module.finrank F ↥(p.1.1.1.1 ⊔ p.1.1.2.1) ≤ k :=
      (Submodule.finrank_mono (sup_le p.2.1 p.2.2)).trans p.1.2.1.2.le
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq p.1.1.1.1 p.1.1.2.1
    rw [p.1.1.1.2.2, p.1.1.2.2.2] at hgrass
    change _ + iOf p = _ at hgrass
    omega
  let CFiber (i : ℕ) := {p : CType // iOf p = i}
  have hC_card_eq : Nat.card CType = ∑ i ∈ Finset.Icc (2 * t - k) s, Nat.card (CFiber i) := by
    let e : CType ≃ Σ i : ↥(Finset.Icc (2 * t - k) s), CFiber i.1 :=
      { toFun := fun p ↦ ⟨⟨iOf p, hiOf_mem p⟩, ⟨p, rfl⟩⟩
        invFun := fun q ↦ q.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_sigma,
      Finset.sum_coe_sort (Finset.Icc (2 * t - k) s) (fun i ↦ Nat.card (CFiber i))]
  have hCFiber_le : ∀ i ∈ Finset.Icc (2 * t - k) s,
      Nat.card (CFiber i) ≤
        qBinom q s i * qBinom q (k - i) (t - i) ^ 2 *
          qBinom q (n - (2 * t - i)) (k - (2 * t - i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    let PairType := {m : M₁ × M₂ // Module.finrank F ↥(m.1.1 ⊓ m.2.1) = i}
    let ExtType (m : PairType) :=
      {K : Submodule F V //
        m.1.1.1 ⊔ m.1.2.1 ≤ K ∧ K ≤ ⊤ ∧ Module.finrank F K = 2 * t - i + (k - (2 * t - i))}
    let f : CFiber i → Σ m : PairType, ExtType m := fun ⟨p, hp⟩ ↦
      have hit : i ≤ t := hi.2.trans hs_lt.le
      ⟨⟨p.1.1, hp⟩, ⟨p.1.2.1.1, sup_le p.2.1 p.2.2, le_top, by
        rw [p.1.2.1.2]
        omega⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨⟨m₁, K₁⟩, h₁⟩, hp₁⟩ ⟨⟨⟨m₂, K₂⟩, h₂⟩, hp₂⟩ hfeq
      have hm : m₁ = m₂ := congr_arg (fun x : Σ m : PairType, ExtType m ↦ x.1.1) hfeq
      have hK_sub : K₁.1.1 = K₂.1.1 := congr_arg (fun x : Σ m : PairType, ExtType m ↦ x.2.1) hfeq
      have hK : K₁ = K₂ := Subtype.ext (Subtype.ext hK_sub)
      exact Subtype.ext (Subtype.ext (Prod.ext hm hK))
    cases nonempty_fintype (CFiber i)
    cases nonempty_fintype PairType
    cases nonempty_fintype (Σ m : PairType, ExtType m)
    have hcard_le : Nat.card (CFiber i) ≤ Nat.card (Σ m : PairType, ExtType m) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hf_inj
    rw [Nat.card_sigma] at hcard_le
    have hExt_card : ∀ m : PairType,
        Nat.card (ExtType m) = qBinom q (n - (2 * t - i)) (k - (2 * t - i)) := by
      intro m
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq m.1.1.1 m.1.2.1
      rw [m.1.1.2.2, m.1.2.2.2, m.2] at hgrass
      have hit : i ≤ t := hi.2.trans hs_lt.le
      have hdim_sup : Module.finrank F ↥(m.1.1.1 ⊔ m.1.2.1) = 2 * t - i := by omega
      have hnc := Submodule.natCard_le_and_le_and_finrank_eq
        (le_top : m.1.1.1 ⊔ m.1.2.1 ≤ ⊤) (k - (2 * t - i))
      rw [finrank_top, hdim_sup] at hnc
      exact hnc
    rw [Finset.sum_congr rfl fun m _ ↦ hExt_card m, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card] at hcard_le
    have hPair_le := natCard_subspace_pairs_finrank_inf_eq_le (t := t) (i := i) S₁.2 S₂.2 rfl
    exact hcard_le.trans (Nat.mul_le_mul_right _ hPair_le)
  have hmain_nat :
      qBinom q (n - t) (k - t) <
        2 * ∑ i ∈ Finset.Icc (2 * t - k) s,
          qBinom q s i * qBinom q (k - i) (t - i) ^ 2 *
            qBinom q (n - (2 * t - i)) (k - (2 * t - i)) := by
    have hsum_le : Nat.card CType ≤ ∑ i ∈ Finset.Icc (2 * t - k) s,
        qBinom q s i * qBinom q (k - i) (t - i) ^ 2 *
          qBinom q (n - (2 * t - i)) (k - (2 * t - i)) := by
      rw [hC_card_eq]
      exact Finset.sum_le_sum hCFiber_le
    omega
  have hmain_real :
      qBinom (q : ℝ) (n - t) (k - t) <
        2 * ∑ i ∈ Finset.Icc (2 * t - k) s,
          qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 *
            qBinom (q : ℝ) (n - (2 * t - i)) (k - (2 * t - i)) := by
    have hR :
        ((qBinom q (n - t) (k - t) : ℕ) : ℝ) <
          ((2 * ∑ i ∈ Finset.Icc (2 * t - k) s,
            qBinom q s i * qBinom q (k - i) (t - i) ^ 2 *
              qBinom q (n - (2 * t - i)) (k - (2 * t - i)) : ℕ) : ℝ) := by
      exact_mod_cast hmain_nat
    push_cast [qBinom_natCast] at hR
    exact hR
  refine ⟨s, hs_lt, ?_⟩
  linarith

end Papers.arxiv_2405_11584
