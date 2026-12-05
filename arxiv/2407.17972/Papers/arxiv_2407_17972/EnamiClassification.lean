/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.TargetLaplacianRank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# $\mathbb{F}_2$-Laplacian Classification of Planar Subgraphs of Rank 1 and 2

Proves Enami's classification of subgraphs without isolated vertices in a Wagner-planar graph
whose $\mathbb{F}_2$ graph Laplacian has rank `1` or `2` (`arXiv:2407.17972`), under standard
Lean axioms:

1. **Projective-plane target family (`isEnamiProjective_iff_laplacianZMod2`,
   `isEnamiProjective_iff_no_isolated_laplacianZMod2`)**: a subgraph `H` of a Wagner-planar graph
   satisfies `Subgraph.IsEnamiProjective H` ($K_2$ or $K_4$) iff `H.coe` has no isolated vertices
   and $\mathrm{rank}_{\mathbb{F}_2}(L(H)) = 1$ (which automatically forces an odd-degree vertex).
2. **Torus target family (`isEnamiTorus_iff_laplacianZMod2`)**: `Subgraph.IsEnamiTorus H`
   ($K_{2,2,2}$, $K_{2,2m}$, or $K_{1,1,2m-1}$ for $m \ge 1$) iff `H.coe` has no isolated
   vertices, every vertex of `H.coe` has even degree, and
   $\mathrm{rank}_{\mathbb{F}_2}(L(H)) = 2$.
3. **Klein-bottle target family (`isEnamiKleinBottle_iff_laplacianZMod2`)**:
   `Subgraph.IsEnamiKleinBottle H` ($K_{2,2m-1}$, $K_{1,1,2m}$ for $m \ge 1$, or $A_1, \dots, A_6$)
   iff `H.coe` has no isolated vertices, `H.coe` has at least one odd-degree vertex, and
   $\mathrm{rank}_{\mathbb{F}_2}(L(H)) = 2$.

## Main declarations

* `Papers.«arxiv-2407.17972».iso_completeGraph_fin2_or_fin4_of_laplacianZMod2_rank_one`.
* `Papers.«arxiv-2407.17972».isEnamiProjective_iff_no_isolated_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».isEnamiProjective_iff_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».isEnamiTorus_or_isEnamiKleinBottle_iff_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».isEnamiTorus_iff_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».isEnamiKleinBottle_iff_laplacianZMod2`.

## Source correspondence

* `main_final.tex`: Theorem 4 (`L136-144`).
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y h; decide

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma natCast_zmod2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← natCast_zmod2_eq_zero_iff]
  rcases zmod2_zero_or_one (n : ZMod 2) with h | h <;> simp [h]

/-! ### 1. Partition Equivalence and Block-Graph Isomorphism Builders -/

private noncomputable def equivOfCover2 {V₀ : Type*}
    {P Q : Finset V₀} {n₁ n₂ : ℕ} (hPQ : Disjoint P Q)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q) (hP : P.card = n₁) (hQ : Q.card = n₂) :
    Fin n₁ ⊕ Fin n₂ ≃ V₀ := by
  let eP : Fin n₁ ≃ P := (P.equivFinOfCardEq hP).symm
  let eQ : Fin n₂ ≃ Q := (Q.equivFinOfCardEq hQ).symm
  refine Equiv.ofBijective (Sum.elim (Subtype.val ∘ eP) (Subtype.val ∘ eQ)) ⟨?_, ?_⟩
  · rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (eP.injective (Subtype.ext h))
    · have h' : (eP i).1 = (eQ j').1 := h
      exact False.elim (Finset.disjoint_left.mp hPQ (eP i).2 (h' ▸ (eQ j').2))
    · have h' : (eQ j).1 = (eP i').1 := h
      exact False.elim (Finset.disjoint_left.mp hPQ (h' ▸ (eP i').2) (eQ j).2)
    · exact congrArg Sum.inr (eQ.injective (Subtype.ext h))
  · intro v
    rcases hcov v with hvP | hvQ
    · exact ⟨.inl (eP.symm ⟨v, hvP⟩), by simp⟩
    · exact ⟨.inr (eQ.symm ⟨v, hvQ⟩), by simp⟩

private lemma equivOfCover2_inl_mem {V₀ : Type*}
    {P Q : Finset V₀} {n₁ n₂ : ℕ} (hPQ : Disjoint P Q)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q) (hP : P.card = n₁) (hQ : Q.card = n₂) (i : Fin n₁) :
    equivOfCover2 hPQ hcov hP hQ (.inl i) ∈ P :=
  ((P.equivFinOfCardEq hP).symm i).2

private lemma equivOfCover2_inr_mem {V₀ : Type*}
    {P Q : Finset V₀} {n₁ n₂ : ℕ} (hPQ : Disjoint P Q)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q) (hP : P.card = n₁) (hQ : Q.card = n₂) (j : Fin n₂) :
    equivOfCover2 hPQ hcov hP hQ (.inr j) ∈ Q :=
  ((Q.equivFinOfCardEq hQ).symm j).2

private noncomputable def equivOfCover3 {V₀ : Type*}
    {P Q R : Finset V₀} {n₁ n₂ n₃ : ℕ}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hP : P.card = n₁) (hQ : Q.card = n₂) (hR : R.card = n₃) :
    Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃ ≃ V₀ := by
  let eP : Fin n₁ ≃ P := (P.equivFinOfCardEq hP).symm
  let eQ : Fin n₂ ≃ Q := (Q.equivFinOfCardEq hQ).symm
  let eR : Fin n₃ ≃ R := (R.equivFinOfCardEq hR).symm
  refine Equiv.ofBijective
    (Sum.elim (Subtype.val ∘ eP) (Sum.elim (Subtype.val ∘ eQ) (Subtype.val ∘ eR))) ⟨?_, ?_⟩
  · rintro (i | j | k) (i' | j' | k') h
    · exact congrArg Sum.inl (eP.injective (Subtype.ext h))
    · have h' : (eP i).1 = (eQ j').1 := h
      exact False.elim (Finset.disjoint_left.mp hPQ (eP i).2 (h' ▸ (eQ j').2))
    · have h' : (eP i).1 = (eR k').1 := h
      exact False.elim (Finset.disjoint_left.mp hPR (eP i).2 (h' ▸ (eR k').2))
    · have h' : (eQ j).1 = (eP i').1 := h
      exact False.elim (Finset.disjoint_left.mp hPQ (h' ▸ (eP i').2) (eQ j).2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (eQ.injective (Subtype.ext h))
    · have h' : (eQ j).1 = (eR k').1 := h
      exact False.elim (Finset.disjoint_left.mp hQR (eQ j).2 (h' ▸ (eR k').2))
    · have h' : (eR k).1 = (eP i').1 := h
      exact False.elim (Finset.disjoint_left.mp hPR (h' ▸ (eP i').2) (eR k).2)
    · have h' : (eR k).1 = (eQ j').1 := h
      exact False.elim (Finset.disjoint_left.mp hQR (h' ▸ (eQ j').2) (eR k).2)
    · exact congrArg (Sum.inr ∘ Sum.inr) (eR.injective (Subtype.ext h))
  · intro v
    rcases hcov v with hvP | hvQ | hvR
    · exact ⟨.inl (eP.symm ⟨v, hvP⟩), by simp⟩
    · exact ⟨.inr (.inl (eQ.symm ⟨v, hvQ⟩)), by simp⟩
    · exact ⟨.inr (.inr (eR.symm ⟨v, hvR⟩)), by simp⟩

private lemma equivOfCover3_inl_mem {V₀ : Type*}
    {P Q R : Finset V₀} {n₁ n₂ n₃ : ℕ}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hP : P.card = n₁) (hQ : Q.card = n₂) (hR : R.card = n₃) (i : Fin n₁) :
    equivOfCover3 hPQ hPR hQR hcov hP hQ hR (.inl i) ∈ P :=
  ((P.equivFinOfCardEq hP).symm i).2

private lemma equivOfCover3_inr_inl_mem {V₀ : Type*}
    {P Q R : Finset V₀} {n₁ n₂ n₃ : ℕ}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hP : P.card = n₁) (hQ : Q.card = n₂) (hR : R.card = n₃) (j : Fin n₂) :
    equivOfCover3 hPQ hPR hQR hcov hP hQ hR (.inr (.inl j)) ∈ Q :=
  ((Q.equivFinOfCardEq hQ).symm j).2

private lemma equivOfCover3_inr_inr_mem {V₀ : Type*}
    {P Q R : Finset V₀} {n₁ n₂ n₃ : ℕ}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hP : P.card = n₁) (hQ : Q.card = n₂) (hR : R.card = n₃) (k : Fin n₃) :
    equivOfCover3 hPQ hPR hQR hcov hP hQ hR (.inr (.inr k)) ∈ R :=
  ((R.equivFinOfCardEq hR).symm k).2

private lemma iso_completeBipartite_of_cover2 {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {P Q : Finset V₀} {n₁ n₂ : ℕ}
    (hPQ : Disjoint P Q) (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q)
    (hP : P.card = n₁) (hQ : Q.card = n₂)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ G₀.Adj u v)
    (hiQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G₀.Adj u v)
    (hcross : ∀ u ∈ P, ∀ v ∈ Q, G₀.Adj u v) :
    Nonempty (G₀ ≃g completeBipartiteGraph (Fin n₁) (Fin n₂)) := by
  let e := equivOfCover2 hPQ hcov hP hQ
  refine ⟨SimpleGraph.Iso.symm ⟨e, ?_⟩⟩
  rintro (i | j) (i' | j')
  · exact iff_of_false (hiP _ (equivOfCover2_inl_mem hPQ hcov hP hQ i)
      _ (equivOfCover2_inl_mem hPQ hcov hP hQ i')) (by simp)
  · exact iff_of_true (hcross _ (equivOfCover2_inl_mem hPQ hcov hP hQ i)
      _ (equivOfCover2_inr_mem hPQ hcov hP hQ j')) (by simp)
  · exact iff_of_true (hcross _ (equivOfCover2_inl_mem hPQ hcov hP hQ i')
      _ (equivOfCover2_inr_mem hPQ hcov hP hQ j)).symm (by simp)
  · exact iff_of_false (hiQ _ (equivOfCover2_inr_mem hPQ hcov hP hQ j)
      _ (equivOfCover2_inr_mem hPQ hcov hP hQ j')) (by simp)

private lemma iso_two_cliques_of_cover2 {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {P Q : Finset V₀} {n₁ n₂ : ℕ}
    {Target : SimpleGraph (Fin (n₁ + n₂))}
    (hPQ : Disjoint P Q) (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q)
    (hP : P.card = n₁) (hQ : Q.card = n₂)
    (hcP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G₀.Adj u v)
    (hcQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G₀.Adj u v)
    (hncross : ∀ u ∈ P, ∀ v ∈ Q, ¬ G₀.Adj u v)
    (htarget : ∀ a b : Fin n₁ ⊕ Fin n₂,
      Target.Adj (finSumFinEquiv a) (finSumFinEquiv b) ↔
        (match a, b with
        | .inl i, .inl i' => decide (i ≠ i')
        | .inr j, .inr j' => decide (j ≠ j')
        | _, _ => false) = true) :
    Nonempty (G₀ ≃g Target) := by
  let e := finSumFinEquiv.symm.trans (equivOfCover2 hPQ hcov hP hQ)
  refine ⟨SimpleGraph.Iso.symm ⟨e, fun {x y} ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective y
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, htarget]
  rcases a with i | j <;> rcases b with i' | j'
  · by_cases h : i = i'
    · subst h; simp
    · simp [h, hcP _ (equivOfCover2_inl_mem hPQ hcov hP hQ i)
        _ (equivOfCover2_inl_mem hPQ hcov hP hQ i')
        ((equivOfCover2 hPQ hcov hP hQ).injective.ne (by simp [h]))]
  · simp [hncross _ (equivOfCover2_inl_mem hPQ hcov hP hQ i)
      _ (equivOfCover2_inr_mem hPQ hcov hP hQ j')]
  · exact iff_of_false (fun h ↦ hncross _ (equivOfCover2_inl_mem hPQ hcov hP hQ i')
      _ (equivOfCover2_inr_mem hPQ hcov hP hQ j) h.symm) (by simp)
  · by_cases h : j = j'
    · subst h; simp
    · simp [h, hcQ _ (equivOfCover2_inr_mem hPQ hcov hP hQ j)
        _ (equivOfCover2_inr_mem hPQ hcov hP hQ j')
        ((equivOfCover2 hPQ hcov hP hQ).injective.ne (by simp [h]))]

private lemma iso_completeTripartite_of_cover3 {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {P Q R : Finset V₀} {n₁ n₂ n₃ : ℕ}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hP : P.card = n₁) (hQ : Q.card = n₂) (hR : R.card = n₃)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ G₀.Adj u v)
    (hiQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G₀.Adj u v)
    (hiR : ∀ u ∈ R, ∀ v ∈ R, ¬ G₀.Adj u v)
    (hAB : ∀ u ∈ P, ∀ v ∈ Q, G₀.Adj u v)
    (hAC : ∀ u ∈ P, ∀ v ∈ R, G₀.Adj u v)
    (hBC : ∀ u ∈ Q, ∀ v ∈ R, G₀.Adj u v) :
    Nonempty (G₀ ≃g completeTripartiteGraph n₁ n₂ n₃) := by
  let e := equivOfCover3 hPQ hPR hQR hcov hP hQ hR
  refine ⟨SimpleGraph.Iso.symm ⟨e, ?_⟩⟩
  rintro (i | j | k) (i' | j' | k')
  · exact iff_of_false (hiP _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i)
      _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i')) (by simp)
  · exact iff_of_true (hAB _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i)
      _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j')) (by simp)
  · exact iff_of_true (hAC _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i)
      _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k')) (by simp)
  · exact iff_of_true (hAB _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i')
      _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j)).symm (by simp)
  · exact iff_of_false (hiQ _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j)
      _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j')) (by simp)
  · exact iff_of_true (hBC _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j)
      _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k')) (by simp)
  · exact iff_of_true (hAC _ (equivOfCover3_inl_mem hPQ hPR hQR hcov hP hQ hR i')
      _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k)).symm (by simp)
  · exact iff_of_true (hBC _ (equivOfCover3_inr_inl_mem hPQ hPR hQR hcov hP hQ hR j')
      _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k)).symm (by simp)
  · exact iff_of_false (hiR _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k)
      _ (equivOfCover3_inr_inr_mem hPQ hPR hQR hcov hP hQ hR k')) (by simp)

private lemma iso_glued_cliques_of_cover3 {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {P R Q : Finset V₀} {n₁ n₂ n₃ : ℕ}
    {Target : SimpleGraph (Fin (n₁ + (n₂ + n₃)))}
    (hPR : Disjoint P R) (hPQ : Disjoint P Q) (hRQ : Disjoint R Q)
    (hcov : ∀ v : V₀, v ∈ P ∨ v ∈ R ∨ v ∈ Q)
    (hP : P.card = n₁) (hR : R.card = n₂) (hQ : Q.card = n₃)
    (hcP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → G₀.Adj u v)
    (hiR : ∀ u ∈ R, ∀ v ∈ R, ¬ G₀.Adj u v)
    (hcQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G₀.Adj u v)
    (hcPR : ∀ u ∈ P, ∀ v ∈ R, G₀.Adj u v)
    (hncPQ : ∀ u ∈ P, ∀ v ∈ Q, ¬ G₀.Adj u v)
    (hcRQ : ∀ u ∈ R, ∀ v ∈ Q, G₀.Adj u v)
    (htarget : ∀ a b : Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃,
      Target.Adj
        (finSumFinEquiv ((Equiv.sumCongr (Equiv.refl (Fin n₁)) finSumFinEquiv) a))
        (finSumFinEquiv ((Equiv.sumCongr (Equiv.refl (Fin n₁)) finSumFinEquiv) b)) ↔
        (match a, b with
        | .inl i, .inl i' => decide (i ≠ i')
        | .inr (.inl _), .inr (.inl _) => false
        | .inr (.inr j), .inr (.inr j') => decide (j ≠ j')
        | .inl _, .inr (.inl _) => true
        | .inr (.inl _), .inl _ => true
        | .inr (.inl _), .inr (.inr _) => true
        | .inr (.inr _), .inr (.inl _) => true
        | .inl _, .inr (.inr _) => false
        | .inr (.inr _), .inl _ => false) = true) :
    Nonempty (G₀ ≃g Target) := by
  let eFin : Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃ ≃ Fin (n₁ + (n₂ + n₃)) :=
    (Equiv.sumCongr (Equiv.refl (Fin n₁)) finSumFinEquiv).trans finSumFinEquiv
  let e := eFin.symm.trans (equivOfCover3 hPR hPQ hRQ hcov hP hR hQ)
  refine ⟨SimpleGraph.Iso.symm ⟨e, fun {x y} ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := eFin.surjective x
  obtain ⟨b, rfl⟩ := eFin.surjective y
  simp only [e, eFin, Equiv.trans_apply, htarget]
  have hmP := equivOfCover3_inl_mem hPR hPQ hRQ hcov hP hR hQ
  have hmR := equivOfCover3_inr_inl_mem hPR hPQ hRQ hcov hP hR hQ
  have hmQ := equivOfCover3_inr_inr_mem hPR hPQ hRQ hcov hP hR hQ
  have hinj := (equivOfCover3 hPR hPQ hRQ hcov hP hR hQ).injective
  rcases a with i | k | j <;> rcases b with i' | k' | j'
  · by_cases h : i = i'
    · subst h; simp
    · simp [h, hcP _ (hmP i) _ (hmP i') (hinj.ne (by simp [h]))]
  · simp [hcPR _ (hmP i) _ (hmR k')]
  · simp [hncPQ _ (hmP i) _ (hmQ j')]
  · simp [(hcPR _ (hmP i') _ (hmR k)).symm]
  · simp [hiR _ (hmR k) _ (hmR k')]
  · simp [hcRQ _ (hmR k) _ (hmQ j')]
  · have hnc : ¬ G₀.Adj (equivOfCover3 hPR hPQ hRQ hcov hP hR hQ (.inr (.inr j)))
        (equivOfCover3 hPR hPQ hRQ hcov hP hR hQ (.inl i')) :=
      fun h ↦ hncPQ _ (hmP i') _ (hmQ j) h.symm
    simp [hnc]
  · simp [(hcRQ _ (hmR k') _ (hmQ j)).symm]
  · by_cases h : j = j'
    · subst h; simp
    · simp [h, hcQ _ (hmQ j) _ (hmQ j') (hinj.ne (by simp [h]))]

/-! ### 2. Converse Direction: Rank-1 and Rank-2 Planar Classification -/

private lemma nonempty_of_finrank_laplacianZMod2_pos {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj]
    (hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 G₀))) :
    Nonempty V₀ := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hsub : Subsingleton (LinearMap.range (laplacianZMod2 G₀)) := inferInstance
  rw [Module.finrank_zero_of_subsingleton] at hpos
  omega

/-- Any finite Wagner-planar graph without isolated vertices whose $\mathbb{F}_2$-Laplacian has
rank `1` is isomorphic to $K_2$ or $K_4$. -/
theorem iso_completeGraph_fin2_or_fin4_of_laplacianZMod2_rank_one
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj]
    (hplan : G₀.IsWagnerPlanar) (hni : ∀ u : V₀, ∃ v : V₀, G₀.Adj u v)
    (hrank : Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 G₀)) = 1) :
    Nonempty (G₀ ≃g completeGraph (Fin 2)) ∨ Nonempty (G₀ ≃g completeGraph (Fin 4)) := by
  have hneV : Nonempty V₀ := nonempty_of_finrank_laplacianZMod2_pos (by rw [hrank]; decide)
  let R := LinearMap.range (laplacianZMod2 G₀)
  let b : Module.Basis (Fin 1) (ZMod 2) R := Module.finBasisOfFinrankEq (ZMod 2) R hrank
  let α : V₀ → ZMod 2 := (b 0).1
  have hα_ne : α ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hcol_eq : ∀ u : V₀, lapCol G₀ u = α := by
    intro u
    let x : R := ⟨lapCol G₀ u, lapCol_mem_range_laplacianZMod2 G₀ u⟩
    have hx : x = b.repr x 0 • b 0 := (b.sum_repr x).symm.trans (Fin.sum_univ_one _)
    have hval : lapCol G₀ u = b.repr x 0 • α := congrArg Subtype.val hx
    rcases zmod2_zero_or_one (b.repr x 0) with hc | hc
    · rw [hc, zero_smul] at hval
      exact False.elim (lapCol_ne_zero_of_no_isolated hni u hval)
    · simpa [hc] using hval
  have hα_const : ∀ u v : V₀, α u = α v := fun u v ↦ by
    calc α u = lapCol G₀ v u := by rw [hcol_eq]
    _ = lapCol G₀ u v := lapCol_symm G₀ v u
    _ = α v := by rw [hcol_eq]
  have hα_one : ∀ u : V₀, α u = 1 := by
    intro u
    rcases zmod2_zero_or_one (α u) with h0 | h1
    · exfalso; apply hα_ne; ext v; rw [hα_const v u, h0]; rfl
    · exact h1
  have hclq : ∀ u v : V₀, u ≠ v → G₀.Adj u v := by
    intro u v huv
    have h1 : lapCol G₀ u v = 1 := by rw [hcol_eq, hα_one]
    by_contra hnadj
    simp [lapCol_apply, huv.symm, hnadj] at h1
  obtain ⟨u₀⟩ := hneV
  obtain ⟨v₀, huv₀⟩ := hni u₀
  have : Nontrivial V₀ := ⟨⟨u₀, v₀, huv₀.ne⟩⟩
  have hcard_gt : 1 < Fintype.card V₀ := Fintype.one_lt_card
  have hcard_le : Fintype.card V₀ ≤ 4 := by
    simpa using card_clique_le_four hplan (S := Finset.univ) (fun u _ v _ h ↦ hclq u v h)
  have hcard_even : Even (Fintype.card V₀) := by
    rw [← natCast_zmod2_eq_zero_iff]
    have hsum := sum_lapCol G₀ u₀
    simp only [hcol_eq, hα_one, Finset.sum_const, Finset.card_univ, nsmul_one] at hsum
    exact hsum
  obtain ⟨k, hk⟩ := hcard_even
  have h24 : Fintype.card V₀ = 2 ∨ Fintype.card V₀ = 4 := by omega
  rcases h24 with hc2 | hc4
  · left
    refine ⟨⟨Fintype.equivFinOfCardEq hc2, fun {u v} ↦ ?_⟩⟩
    simp only [completeGraph_eq_top, top_adj, (Fintype.equivFinOfCardEq hc2).injective.ne_iff]
    exact ⟨fun h ↦ hclq u v h, fun h ↦ h.ne⟩
  · right
    refine ⟨⟨Fintype.equivFinOfCardEq hc4, fun {u v} ↦ ?_⟩⟩
    simp only [completeGraph_eq_top, top_adj, (Fintype.equivFinOfCardEq hc4).injective.ne_iff]
    exact ⟨fun h ↦ hclq u v h, fun h ↦ h.ne⟩

private def colFiber {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (G₀ : SimpleGraph V₀)
    [DecidableRel G₀.Adj] (p : V₀ → ZMod 2) : Finset V₀ :=
  Finset.univ.filter (fun u ↦ lapCol G₀ u = p)

private lemma mem_colFiber {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {p : V₀ → ZMod 2} {u : V₀} :
    u ∈ colFiber G₀ p ↔ lapCol G₀ u = p := by
  simp [colFiber]

private lemma disjoint_colFiber {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {p q : V₀ → ZMod 2} (hpq : p ≠ q) :
    Disjoint (colFiber G₀ p) (colFiber G₀ q) := by
  rw [Finset.disjoint_left]
  intro u hup huq
  exact hpq ((mem_colFiber.mp hup).symm.trans (mem_colFiber.mp huq))

private lemma const_on_colFiber {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {p : V₀ → ZMod 2} {u u' : V₀}
    (hu : u ∈ colFiber G₀ p) (hu' : u' ∈ colFiber G₀ p) : p u' = p u := by
  calc p u' = lapCol G₀ u u' := by rw [mem_colFiber.mp hu]
  _ = lapCol G₀ u' u := lapCol_symm G₀ u u'
  _ = p u := by rw [mem_colFiber.mp hu']

private lemma colFiber_indep_of_zero {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {p : V₀ → ZMod 2} {u₀ : V₀}
    (hu₀ : u₀ ∈ colFiber G₀ p) (h0 : p u₀ = 0) :
    ∀ u ∈ colFiber G₀ p, ∀ v ∈ colFiber G₀ p, ¬ G₀.Adj u v := by
  intro u hu v hv hadj
  have hval : lapCol G₀ u v = 0 := by
    rw [mem_colFiber.mp hu, const_on_colFiber hu₀ hv, h0]
  simp [lapCol_apply, hadj.ne.symm, hadj] at hval

private lemma colFiber_clique_of_one {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {p : V₀ → ZMod 2} {u₀ : V₀}
    (hu₀ : u₀ ∈ colFiber G₀ p) (h1 : p u₀ = 1) :
    ∀ u ∈ colFiber G₀ p, ∀ v ∈ colFiber G₀ p, u ≠ v → G₀.Adj u v := by
  intro u hu v hv huv
  have hval : lapCol G₀ u v = 1 := by
    rw [mem_colFiber.mp hu, const_on_colFiber hu₀ hv, h1]
  by_contra hnadj
  simp [lapCol_apply, huv.symm, hnadj] at hval

private lemma colFiber_cross_eq {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {p q : V₀ → ZMod 2} (hpq : p ≠ q)
    {u v : V₀} (hu : u ∈ colFiber G₀ p) (hv : v ∈ colFiber G₀ q) :
    p v = q u ∧ (p v = 1 → G₀.Adj u v) ∧ (p v = 0 → ¬ G₀.Adj u v) := by
  have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (disjoint_colFiber hpq) hu (h ▸ hv)
  have hpv : p v = if G₀.Adj u v then 1 else 0 := by
    simp [← mem_colFiber.mp hu, lapCol_apply, huv.symm]
  have hqu : q u = if G₀.Adj u v then 1 else 0 := by
    rw [← mem_colFiber.mp hv, ← lapCol_symm G₀ u v]
    simp [lapCol_apply, huv.symm]
  refine ⟨hpv.trans hqu.symm, fun h1 ↦ ?_, fun h0 hadj ↦ ?_⟩
  · by_contra hn; simp [hn] at hpv; exact zero_ne_one (hpv.symm.trans h1)
  · simp [hadj] at hpv; exact one_ne_zero (hpv.symm.trans h0)

private lemma sum_on_colFiber {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {p : V₀ → ZMod 2} (f : V₀ → ZMod 2)
    (u₀ : V₀) (hconst : ∀ u ∈ colFiber G₀ p, f u = f u₀) :
    ∑ u ∈ colFiber G₀ p, f u = ((colFiber G₀ p).card : ZMod 2) * f u₀ := by
  rw [Finset.sum_congr rfl fun u hu ↦ hconst u hu, Finset.sum_const, nsmul_eq_mul]

private lemma card_le_three_of_clique_with_apex {V₀ : Type*} {G₀ : SimpleGraph V₀}
    (hplan : G₀.IsWagnerPlanar) {S : Finset V₀} {r₀ : V₀} (hr₀ : r₀ ∉ S)
    (hcS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G₀.Adj u v) (hcr : ∀ u ∈ S, G₀.Adj u r₀) : S.card ≤ 3 := by
  classical
  have hclq : ∀ x ∈ insert r₀ S, ∀ y ∈ insert r₀ S, x ≠ y → G₀.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hx0 | hxS <;>
      rcases Finset.mem_insert.mp hy with hy0 | hyS
    · exact absurd (hx0.trans hy0.symm) hxy
    · rw [hx0]; exact (hcr y hyS).symm
    · rw [hy0]; exact hcr x hxS
    · exact hcS x hxS y hyS hxy
  have hle := card_clique_le_four hplan hclq
  rw [Finset.card_insert_of_notMem hr₀] at hle; omega

private lemma isEnamiKleinBottle_of_indep_clique_cross {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph) {A B : Finset H.verts} {a₀ b₀ : H.verts}
    (hAB : Disjoint A B) (hcov : ∀ v : H.verts, v ∈ A ∨ v ∈ B) (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (hiA : ∀ u ∈ A, ∀ v ∈ A, ¬ H.coe.Adj u v) (hcB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → H.coe.Adj u v)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, H.coe.Adj u v)
    (hBeven : Even B.card) (hsum : (A.card : ZMod 2) + (B.card : ZMod 2) = 0) :
    Subgraph.IsEnamiKleinBottle H := by
  classical
  have hplanH : H.coe.IsWagnerPlanar := Subgraph.isWagnerPlanar_coe hplan H
  have hBle3 : B.card ≤ 3 := card_le_three_of_clique_with_apex hplanH
    (Finset.disjoint_left.mp hAB ha₀) hcB (fun u hu ↦ (hcross a₀ ha₀ u hu).symm)
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
  obtain ⟨kB, hkB⟩ := hBeven
  have hB2 : B.card = 2 := by omega
  have hAeven : Even A.card := (natCast_zmod2_eq_zero_iff _).mp
    (by have h2z : (B.card : ZMod 2) = 0 := by rw [hB2]; decide
        simpa [h2z] using hsum)
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  obtain ⟨m, hm⟩ := hAeven
  obtain ⟨b₁, b₂, hb12, hBpair⟩ := Finset.card_eq_two.mp hB2
  have hb₁B : b₁ ∈ B := hBpair ▸ Finset.mem_insert_self b₁ {b₂}
  have hb₂B : b₂ ∈ B := hBpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
  rw [Subgraph.isEnamiKleinBottle_iff]; right; left
  refine ⟨m, by omega, iso_completeTripartite_of_cover3 (P := {b₁}) (Q := {b₂}) (R := A)
    (Finset.disjoint_singleton.mpr hb12)
    (Finset.disjoint_singleton_left.mpr fun h ↦ Finset.disjoint_left.mp hAB h hb₁B)
    (Finset.disjoint_singleton_left.mpr fun h ↦ Finset.disjoint_left.mp hAB h hb₂B)
    (fun v ↦ (hcov v).elim (Or.inr ∘ Or.inr) fun hvB ↦ by
      rw [hBpair] at hvB
      exact (Finset.mem_insert.mp hvB).elim
        (fun h ↦ Or.inl (h ▸ Finset.mem_singleton_self _)) (Or.inr ∘ Or.inl))
    (Finset.card_singleton b₁) (Finset.card_singleton b₂) (by omega : A.card = 2 * m)
    (fun _ hu _ hv h ↦ by simp_all) (fun _ hu _ hv h ↦ by simp_all) hiA
    (fun _ hu _ hv ↦ by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact hcB b₁ hb₁B b₂ hb₂B hb12)
    (fun _ hu v hv ↦ by rw [Finset.mem_singleton.mp hu]; exact (hcross v hv b₁ hb₁B).symm)
    (fun _ hu v hv ↦ by rw [Finset.mem_singleton.mp hu]; exact (hcross v hv b₂ hb₂B).symm)⟩

private lemma classify_two_fibers {W : Type*} {K : SimpleGraph W} (hplan : K.IsWagnerPlanar)
    (H : K.Subgraph) [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    {p q : H.verts → ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (hcov : ∀ u : H.verts, u ∈ colFiber H.coe p ∨ u ∈ colFiber H.coe q)
    (hPne : (colFiber H.coe p).Nonempty) (hQne : (colFiber H.coe q).Nonempty) :
    Subgraph.IsEnamiTorus H ∨ Subgraph.IsEnamiKleinBottle H := by
  have hplanH : H.coe.IsWagnerPlanar := Subgraph.isWagnerPlanar_coe hplan H
  set P := colFiber H.coe p
  set Q := colFiber H.coe q
  have hPQ : Disjoint P Q := disjoint_colFiber hpq
  obtain ⟨u₀, hu₀⟩ := hPne
  obtain ⟨v₀, hv₀⟩ := hQne
  have hcovU : P ∪ Q = Finset.univ := by
    ext x; simp [hcov x]
  have hsum_p : (P.card : ZMod 2) * p u₀ + (Q.card : ZMod 2) * p v₀ = 0 := by
    have hs := sum_lapCol H.coe u₀
    rw [mem_colFiber.mp hu₀, ← hcovU, Finset.sum_union hPQ,
      sum_on_colFiber p u₀ (fun u hu ↦ const_on_colFiber hu₀ hu),
      sum_on_colFiber p v₀ (fun v hv ↦
        (colFiber_cross_eq hpq hu₀ hv).1.trans (colFiber_cross_eq hpq hu₀ hv₀).1.symm)] at hs
    exact hs
  have hsum_q : (P.card : ZMod 2) * p v₀ + (Q.card : ZMod 2) * q v₀ = 0 := by
    have hs := sum_lapCol H.coe v₀
    rw [mem_colFiber.mp hv₀, ← hcovU, Finset.sum_union hPQ,
      sum_on_colFiber q u₀ (fun u hu ↦
        (colFiber_cross_eq hpq hu hv₀).1.symm.trans (colFiber_cross_eq hpq hu₀ hv₀).1),
      sum_on_colFiber q v₀ (fun v hv ↦ const_on_colFiber hv₀ hv),
      ← (colFiber_cross_eq hpq hu₀ hv₀).1] at hs
    exact hs
  rcases zmod2_zero_or_one (p v₀) with hη0 | hη1
  · -- No cross-edges (`η = 0`): disjoint union of two even cliques (`kleinA1`–`kleinA3`)
    have hncross : ∀ u ∈ P, ∀ v ∈ Q, ¬ H.coe.Adj u v := fun u hu v hv ↦
      (colFiber_cross_eq hpq hu hv).2.2
        ((colFiber_cross_eq hpq hu hv).1.trans
          ((colFiber_cross_eq hpq hu hv₀).1.symm.trans hη0))
    have hpu1 : p u₀ = 1 := by
      rcases zmod2_zero_or_one (p u₀) with h0 | h1
      · exfalso; apply hp; ext w
        rcases hcov w with hw | hw
        · rw [const_on_colFiber hu₀ hw, h0]; rfl
        · rw [(colFiber_cross_eq hpq hu₀ hw).1, ← (colFiber_cross_eq hpq hu₀ hv₀).1, hη0]; rfl
      · exact h1
    have hqv1 : q v₀ = 1 := by
      rcases zmod2_zero_or_one (q v₀) with h0 | h1
      · exfalso; apply hq; ext w
        rcases hcov w with hw | hw
        · rw [← (colFiber_cross_eq hpq hw hv₀).1, hη0]; rfl
        · rw [const_on_colFiber hv₀ hw, h0]; rfl
      · exact h1
    have hcP := colFiber_clique_of_one hu₀ hpu1
    have hcQ := colFiber_clique_of_one hv₀ hqv1
    have hPeven : Even P.card := by
      rw [← natCast_zmod2_eq_zero_iff]; simpa [hη0, hpu1] using hsum_p
    have hQeven : Even Q.card := by
      rw [← natCast_zmod2_eq_zero_iff]; simpa [hη0, hqv1] using hsum_q
    have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hPle4 : P.card ≤ 4 := card_clique_le_four hplanH hcP
    have hQle4 : Q.card ≤ 4 := card_clique_le_four hplanH hcQ
    obtain ⟨kP, hkP⟩ := hPeven
    obtain ⟨kQ, hkQ⟩ := hQeven
    have hP24 : P.card = 2 ∨ P.card = 4 := by omega
    have hQ24 : Q.card = 2 ∨ Q.card = 4 := by omega
    right; rw [Subgraph.isEnamiKleinBottle_iff]
    rcases hP24 with hP2 | hP4 <;> rcases hQ24 with hQ2 | hQ4
    · right; right; left
      exact iso_two_cliques_of_cover2 hPQ hcov hP2 hQ2 hcP hcQ hncross (by decide)
    · right; right; right; left
      exact iso_two_cliques_of_cover2 hPQ hcov hP2 hQ4 hcP hcQ hncross (by decide)
    · right; right; right; left
      exact iso_two_cliques_of_cover2 hPQ.symm (fun v ↦ (hcov v).symm) hQ2 hP4 hcQ hcP
        (fun u hu v hv h ↦ hncross v hv u hu h.symm) (by decide)
    · right; right; right; right; left
      exact iso_two_cliques_of_cover2 hPQ hcov hP4 hQ4 hcP hcQ hncross (by decide)
  · -- All cross-edges (`η = 1`): `K_{2,2m}` or `K_{1,1,2m}`
    have hcross : ∀ u ∈ P, ∀ v ∈ Q, H.coe.Adj u v := fun u hu v hv ↦
      (colFiber_cross_eq hpq hu hv).2.1
        ((colFiber_cross_eq hpq hu hv).1.trans
          ((colFiber_cross_eq hpq hu hv₀).1.symm.trans hη1))
    have hnot_both : ¬ (p u₀ = 1 ∧ q v₀ = 1) := by
      rintro ⟨h1, h2⟩; apply hpq; ext w
      rcases hcov w with hw | hw
      · rw [const_on_colFiber hu₀ hw, h1, ← (colFiber_cross_eq hpq hw hv₀).1, hη1]
      · rw [(colFiber_cross_eq hpq hu₀ hw).1, ← (colFiber_cross_eq hpq hu₀ hv₀).1, hη1,
          const_on_colFiber hv₀ hw, h2]
    rcases zmod2_zero_or_one (p u₀) with hp0 | hp1 <;>
      rcases zmod2_zero_or_one (q v₀) with hq0 | hq1
    · -- `p|_P = 0, q|_Q = 0`: `K_{|P|, |Q|}` with both even -> `K_{2, 2m}` (Torus)
      have hiP := colFiber_indep_of_zero hu₀ hp0
      have hiQ := colFiber_indep_of_zero hv₀ hq0
      have hQeven : Even Q.card := by
        rw [← natCast_zmod2_eq_zero_iff]; simpa [hp0, hη1] using hsum_p
      have hPeven : Even P.card := by
        rw [← natCast_zmod2_eq_zero_iff]; simpa [hq0, hη1] using hsum_q
      have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
      have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
      have hnbic := not_biclique_three_three hplanH hPQ hcross
      obtain ⟨kP, hkP⟩ := hPeven
      obtain ⟨kQ, hkQ⟩ := hQeven
      left; rw [Subgraph.isEnamiTorus_iff]; right; left
      by_cases hP3 : 3 ≤ P.card
      · have hQ2 : Q.card = 2 := by omega
        exact ⟨kP, by omega, iso_completeBipartite_of_cover2 hPQ.symm (fun v ↦ (hcov v).symm)
          hQ2 (by omega : P.card = 2 * kP) hiQ hiP (fun u hu v hv ↦ (hcross v hv u hu).symm)⟩
      · have hP2 : P.card = 2 := by omega
        exact ⟨kQ, by omega, iso_completeBipartite_of_cover2 hPQ hcov
          hP2 (by omega : Q.card = 2 * kQ) hiP hiQ hcross⟩
    · exact Or.inr (isEnamiKleinBottle_of_indep_clique_cross hplan H hPQ hcov hu₀ hv₀
        (colFiber_indep_of_zero hu₀ hp0) (colFiber_clique_of_one hv₀ hq1) hcross
        ((natCast_zmod2_eq_zero_iff _).mp (by simpa [hp0, hη1] using hsum_p))
        (by simpa [hη1, hq1] using hsum_q))
    · exact Or.inr (isEnamiKleinBottle_of_indep_clique_cross hplan H hPQ.symm
        (fun v ↦ (hcov v).symm) hv₀ hu₀
        (colFiber_indep_of_zero hv₀ hq0) (colFiber_clique_of_one hu₀ hp1)
        (fun u hu v hv ↦ (hcross v hv u hu).symm)
        ((natCast_zmod2_eq_zero_iff _).mp (by simpa [hq0, hη1] using hsum_q))
        (by rw [add_comm]; simpa [hη1, hp1] using hsum_p))
    · exact False.elim (hnot_both ⟨hp1, hq1⟩)

private lemma classify_three_two_cross {W : Type*} {K : SimpleGraph W} (hplan : K.IsWagnerPlanar)
    (H : K.Subgraph) {P Q R : Finset H.verts}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : H.verts, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hRne : R.Nonempty)
    (hcP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → H.coe.Adj u v)
    (hcQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.coe.Adj u v)
    (hiR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.coe.Adj u v)
    (hncPQ : ∀ u ∈ P, ∀ v ∈ Q, ¬ H.coe.Adj u v)
    (hcPR : ∀ u ∈ P, ∀ v ∈ R, H.coe.Adj u v)
    (hcQR : ∀ u ∈ Q, ∀ v ∈ R, H.coe.Adj u v)
    (hparPR : (P.card : ZMod 2) = (R.card : ZMod 2))
    (hparQR : (Q.card : ZMod 2) = (R.card : ZMod 2)) :
    Subgraph.IsEnamiKleinBottle H := by
  classical
  have hplanH : H.coe.IsWagnerPlanar := Subgraph.isWagnerPlanar_coe hplan H
  obtain ⟨p₀, hp₀⟩ := hPne
  obtain ⟨q₀, hq₀⟩ := hQne
  obtain ⟨r₀, hr₀⟩ := hRne
  have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
  have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨q₀, hq₀⟩
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
  have hPle3 : P.card ≤ 3 := card_le_three_of_clique_with_apex hplanH
    (Finset.disjoint_right.mp hPR hr₀) hcP (fun u hu ↦ hcPR u hu r₀ hr₀)
  have hQle3 : Q.card ≤ 3 := card_le_three_of_clique_with_apex hplanH
    (Finset.disjoint_right.mp hQR hr₀) hcQ (fun u hu ↦ hcQR u hu r₀ hr₀)
  rw [Subgraph.isEnamiKleinBottle_iff]
  rcases zmod2_zero_or_one (R.card : ZMod 2) with hReven_z | hRodd_z
  · -- All even (`2, 2, 2`) -> `kleinA6`
    obtain ⟨kP, hkP⟩ := (natCast_zmod2_eq_zero_iff P.card).mp (hparPR.trans hReven_z)
    obtain ⟨kQ, hkQ⟩ := (natCast_zmod2_eq_zero_iff Q.card).mp (hparQR.trans hReven_z)
    obtain ⟨kR, hkR⟩ := (natCast_zmod2_eq_zero_iff R.card).mp hReven_z
    have hP2 : P.card = 2 := by omega
    have hQ2 : Q.card = 2 := by omega
    have hq₀_not_P : q₀ ∉ P := Finset.disjoint_right.mp hPQ hq₀
    have hdisj_ins : Disjoint (insert q₀ P) R :=
      Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hQR hq₀, hPR⟩
    have hnbic := not_biclique_three_three hplanH hdisj_ins (fun x hx y hy ↦ by
      rcases Finset.mem_insert.mp hx with hx0 | hxP
      · rw [hx0]; exact hcQR q₀ hq₀ y hy
      · exact hcPR x hxP y hy)
    rw [Finset.card_insert_of_notMem hq₀_not_P] at hnbic
    have hR2 : R.card = 2 := by omega
    right; right; right; right; right; right; right
    exact iso_glued_cliques_of_cover3 hPR hPQ hQR.symm
      (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
        exact Or.inr (Or.inl h)])
      hP2 hR2 hQ2 hcP hiR hcQ hcPR hncPQ (fun u hu v hv ↦ (hcQR v hv u hu).symm)
      (by decide)
  · -- All odd: `|P|, |Q| ∈ {1, 3}`
    obtain ⟨kP, hkP⟩ := (natCast_zmod2_eq_one_iff P.card).mp (hparPR.trans hRodd_z)
    obtain ⟨kQ, hkQ⟩ := (natCast_zmod2_eq_one_iff Q.card).mp (hparQR.trans hRodd_z)
    obtain ⟨kR, hkR⟩ := (natCast_zmod2_eq_one_iff R.card).mp hRodd_z
    have hP13 : P.card = 1 ∨ P.card = 3 := by omega
    have hQ13 : Q.card = 1 ∨ Q.card = 3 := by omega
    rcases hP13 with hP1 | hP3 <;> rcases hQ13 with hQ1 | hQ3
    · -- `(1, 1, 2m-1)` -> `K_{2, 2m-1}`
      left
      have hPQ_indep : ∀ u ∈ P ∪ Q, ∀ v ∈ P ∪ Q, ¬ H.coe.Adj u v := by
        intro u hu v hv hadj
        rcases Finset.mem_union.mp hu with huP | huQ <;>
          rcases Finset.mem_union.mp hv with hvP | hvQ
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hP1
          rw [hx] at huP hvP
          rw [Finset.mem_singleton.mp huP, Finset.mem_singleton.mp hvP] at hadj
          exact H.coe.ne_of_adj hadj rfl
        · exact hncPQ u huP v hvQ hadj
        · exact hncPQ v hvP u huQ hadj.symm
        · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hQ1
          rw [hy] at huQ hvQ
          rw [Finset.mem_singleton.mp huQ, Finset.mem_singleton.mp hvQ] at hadj
          exact H.coe.ne_of_adj hadj rfl
      refine ⟨kR + 1, by omega, iso_completeBipartite_of_cover2
        (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩)
        (fun v ↦ by rcases hcov v with h | h | h <;>
          [exact Or.inl (Finset.mem_union_left _ h);
           exact Or.inl (Finset.mem_union_right _ h);
           exact Or.inr h])
        (by rw [Finset.card_union_of_disjoint hPQ, hP1, hQ1])
        (by omega : R.card = 2 * (kR + 1) - 1)
        hPQ_indep hiR
        (fun u hu v hv ↦ by
          rcases Finset.mem_union.mp hu with huP | huQ
          · exact hcPR u huP v hv
          · exact hcQR u huQ v hv)⟩
    · -- `(1, 3, 1)` -> `kleinA4` (swap `P` and `Q`)
      have hnbic := not_biclique_three_three hplanH hQR hcQR
      have hR1 : R.card = 1 := by omega
      right; right; right; right; right; left
      exact iso_glued_cliques_of_cover3 hQR hPQ.symm hPR.symm
        (fun v ↦ by rcases hcov v with h | h | h <;>
          [exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)])
        hQ3 hR1 hP1 hcQ hiR hcP hcQR (fun u hu v hv h ↦ hncPQ v hv u hu h.symm)
        (fun u hu v hv ↦ (hcPR v hv u hu).symm) (by decide)
    · -- `(3, 1, 1)` -> `kleinA4`
      have hnbic := not_biclique_three_three hplanH hPR hcPR
      have hR1 : R.card = 1 := by omega
      right; right; right; right; right; left
      exact iso_glued_cliques_of_cover3 hPR hPQ hQR.symm
        (fun v ↦ by rcases hcov v with h | h | h <;>
          [exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)])
        hP3 hR1 hQ1 hcP hiR hcQ hcPR hncPQ (fun u hu v hv ↦ (hcQR v hv u hu).symm)
        (by decide)
    · -- `(3, 3, 1)` -> `kleinA5`
      have hnbic := not_biclique_three_three hplanH hPR hcPR
      have hR1 : R.card = 1 := by omega
      right; right; right; right; right; right; left
      exact iso_glued_cliques_of_cover3 hPR hPQ hQR.symm
        (fun v ↦ by rcases hcov v with h | h | h <;>
          [exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)])
        hP3 hR1 hQ3 hcP hiR hcQ hcPR hncPQ (fun u hu v hv ↦ (hcQR v hv u hu).symm)
        (by decide)

private lemma classify_three_all_cross_sorted {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph) {P Q R : Finset H.verts}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : H.verts, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hPne : P.Nonempty)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ H.coe.Adj u v)
    (hiQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ H.coe.Adj u v)
    (hiR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.coe.Adj u v)
    (hcPQ : ∀ u ∈ P, ∀ v ∈ Q, H.coe.Adj u v)
    (hcPR : ∀ u ∈ P, ∀ v ∈ R, H.coe.Adj u v)
    (hcQR : ∀ u ∈ Q, ∀ v ∈ R, H.coe.Adj u v)
    (hparPR : (P.card : ZMod 2) = (R.card : ZMod 2))
    (hparQR : (Q.card : ZMod 2) = (R.card : ZMod 2))
    (hlePQ : P.card ≤ Q.card) (hleQR : Q.card ≤ R.card) :
    Subgraph.IsEnamiTorus H := by
  classical
  have hplanH : H.coe.IsWagnerPlanar := Subgraph.isWagnerPlanar_coe hplan H
  have hPpos : 0 < P.card := Finset.card_pos.mpr hPne
  have hnbic := not_biclique_three_three hplanH (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩)
    (fun u hu v hv ↦ by
      rcases Finset.mem_union.mp hu with huP | huQ
      · exact hcPR u huP v hv
      · exact hcQR u huQ v hv)
  rw [Finset.card_union_of_disjoint hPQ] at hnbic
  rw [Subgraph.isEnamiTorus_iff]
  rcases zmod2_zero_or_one (R.card : ZMod 2) with hReven_z | hRodd_z
  · -- All even (`≥ 2`): `P.card + Q.card ≥ 4 ≥ 3`, so `R.card < 3`, forcing `(2, 2, 2)`
    obtain ⟨kP, hkP⟩ := (natCast_zmod2_eq_zero_iff P.card).mp (hparPR.trans hReven_z)
    obtain ⟨kQ, hkQ⟩ := (natCast_zmod2_eq_zero_iff Q.card).mp (hparQR.trans hReven_z)
    obtain ⟨kR, hkR⟩ := (natCast_zmod2_eq_zero_iff R.card).mp hReven_z
    left
    exact iso_completeTripartite_of_cover3 hPQ hPR hQR hcov
      (by omega) (by omega) (by omega) hiP hiQ hiR hcPQ hcPR hcQR
  · -- All odd (`≥ 1`): `Q.card ≥ 3 → R.card ≥ 3 ∧ P.card + Q.card ≥ 4`, impossible; so `(1,1,2m-1)`
    obtain ⟨kP, hkP⟩ := (natCast_zmod2_eq_one_iff P.card).mp (hparPR.trans hRodd_z)
    obtain ⟨kQ, hkQ⟩ := (natCast_zmod2_eq_one_iff Q.card).mp (hparQR.trans hRodd_z)
    obtain ⟨kR, hkR⟩ := (natCast_zmod2_eq_one_iff R.card).mp hRodd_z
    right; right
    exact ⟨kR + 1, by omega, iso_completeTripartite_of_cover3 hPQ hPR hQR hcov
      (by omega) (by omega) (by omega : R.card = 2 * (kR + 1) - 1) hiP hiQ hiR hcPQ hcPR hcQR⟩

private lemma classify_three_all_cross {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph) {P Q R : Finset H.verts}
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcov : ∀ v : H.verts, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hRne : R.Nonempty)
    (hiP : ∀ u ∈ P, ∀ v ∈ P, ¬ H.coe.Adj u v)
    (hiQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ H.coe.Adj u v)
    (hiR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.coe.Adj u v)
    (hcPQ : ∀ u ∈ P, ∀ v ∈ Q, H.coe.Adj u v)
    (hcPR : ∀ u ∈ P, ∀ v ∈ R, H.coe.Adj u v)
    (hcQR : ∀ u ∈ Q, ∀ v ∈ R, H.coe.Adj u v)
    (hparPR : (P.card : ZMod 2) = (R.card : ZMod 2))
    (hparQR : (Q.card : ZMod 2) = (R.card : ZMod 2)) :
    Subgraph.IsEnamiTorus H := by
  have hPQ_symm : ∀ u ∈ Q, ∀ v ∈ P, H.coe.Adj u v := fun u hu v hv ↦ (hcPQ v hv u hu).symm
  have hPR_symm : ∀ u ∈ R, ∀ v ∈ P, H.coe.Adj u v := fun u hu v hv ↦ (hcPR v hv u hu).symm
  have hQR_symm : ∀ u ∈ R, ∀ v ∈ Q, H.coe.Adj u v := fun u hu v hv ↦ (hcQR v hv u hu).symm
  rcases le_total P.card Q.card with hPQle | hQPle
  · rcases le_total Q.card R.card with hQRle | hRQle
    · exact classify_three_all_cross_sorted hplan H hPQ hPR hQR hcov hPne
        hiP hiQ hiR hcPQ hcPR hcQR hparPR hparQR hPQle hQRle
    · rcases le_total P.card R.card with hPRle | hRPle
      · exact classify_three_all_cross_sorted hplan H hPR hPQ hQR.symm
          (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h);
            exact Or.inr (Or.inl h)])
          hPne hiP hiR hiQ hcPR hcPQ hQR_symm
          (hparPR.trans hparQR.symm) hparQR.symm hPRle hRQle
      · exact classify_three_all_cross_sorted hplan H hPR.symm hQR.symm hPQ
          (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inr (Or.inl h);
            exact Or.inr (Or.inr h); exact Or.inl h])
          hRne hiR hiP hiQ hPR_symm hQR_symm hcPQ
          hparQR.symm (hparPR.trans hparQR.symm) hRPle hPQle
  · rcases le_total P.card R.card with hPRle | hRPle
    · exact classify_three_all_cross_sorted hplan H hPQ.symm hQR hPR
        (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h;
          exact Or.inr (Or.inr h)])
        hQne hiQ hiP hiR hPQ_symm hcQR hcPR hparQR hparPR hQPle hPRle
    · rcases le_total Q.card R.card with hQRle | hRQle
      · exact classify_three_all_cross_sorted hplan H hQR hPQ.symm hPR.symm
          (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inr (Or.inr h); exact Or.inl h;
            exact Or.inr (Or.inl h)])
          hQne hiQ hiR hiP hcQR hPQ_symm hPR_symm
          (hparQR.trans hparPR.symm) hparPR.symm hQRle hRPle
      · exact classify_three_all_cross_sorted hplan H hQR.symm hPR.symm hPQ.symm
          (fun v ↦ by rcases hcov v with h | h | h <;> [exact Or.inr (Or.inr h);
            exact Or.inr (Or.inl h); exact Or.inl h])
          hRne hiR hiQ hiP hQR_symm hPR_symm hPQ_symm
          hparPR.symm (hparQR.trans hparPR.symm) hRQle hQPle

private lemma classify_three_fibers {W : Type*} {K : SimpleGraph W} (hplan : K.IsWagnerPlanar)
    (H : K.Subgraph) [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    {p q r : H.verts → ZMod 2} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hsum_pqr : p + q + r = 0)
    (hcov : ∀ u : H.verts,
      u ∈ colFiber H.coe p ∨ u ∈ colFiber H.coe q ∨ u ∈ colFiber H.coe r)
    (hPne : (colFiber H.coe p).Nonempty) (hQne : (colFiber H.coe q).Nonempty)
    (hRne : (colFiber H.coe r).Nonempty) :
    Subgraph.IsEnamiTorus H ∨ Subgraph.IsEnamiKleinBottle H := by
  set P := colFiber H.coe p
  set Q := colFiber H.coe q
  set R := colFiber H.coe r
  have hPQ : Disjoint P Q := disjoint_colFiber hpq
  have hPR : Disjoint P R := disjoint_colFiber hpr
  have hQR : Disjoint Q R := disjoint_colFiber hqr
  obtain ⟨u₀, hu₀⟩ := id hPne
  obtain ⟨v₀, hv₀⟩ := id hQne
  obtain ⟨w₀, hw₀⟩ := id hRne
  have hcovU : P ∪ Q ∪ R = Finset.univ := by
    ext x; simp [Finset.mem_union, hcov x]
  let ηPQ : ZMod 2 := p v₀
  let ηPR : ZMod 2 := p w₀
  let ηQR : ZMod 2 := q w₀
  have hqu₀ : q u₀ = ηPQ := (colFiber_cross_eq hpq hu₀ hv₀).1.symm
  have hru₀ : r u₀ = ηPR := (colFiber_cross_eq hpr hu₀ hw₀).1.symm
  have hrv₀ : r v₀ = ηQR := (colFiber_cross_eq hqr hv₀ hw₀).1.symm
  have hpu₀ : p u₀ = ηPQ + ηPR := by
    have h := congrFun hsum_pqr u₀
    simp only [Pi.add_apply, Pi.zero_apply, hqu₀, hru₀] at h
    have h' : p u₀ + (ηPQ + ηPR) = 0 := by rwa [add_assoc] at h
    exact zmod2_eq_of_add_eq_zero h'
  have hqv₀ : q v₀ = ηPQ + ηQR := by
    have h := congrFun hsum_pqr v₀
    simp only [Pi.add_apply, Pi.zero_apply, hrv₀] at h
    have h' : q v₀ + (ηPQ + ηQR) = 0 := by
      calc q v₀ + (ηPQ + ηQR) = ηPQ + q v₀ + ηQR := by ring
      _ = p v₀ + q v₀ + ηQR := rfl
      _ = 0 := h
    exact zmod2_eq_of_add_eq_zero h'
  have hrw₀ : r w₀ = ηPR + ηQR := by
    have h := congrFun hsum_pqr w₀
    simp only [Pi.add_apply, Pi.zero_apply] at h
    have h' : r w₀ + (ηPR + ηQR) = 0 := by
      calc r w₀ + (ηPR + ηQR) = p w₀ + q w₀ + r w₀ := by ring
      _ = 0 := h
    exact zmod2_eq_of_add_eq_zero h'
  have hp_on_Q : ∀ v ∈ Q, p v = ηPQ := fun v hv ↦
    (colFiber_cross_eq hpq hu₀ hv).1.trans hqu₀
  have hp_on_R : ∀ w ∈ R, p w = ηPR := fun w hw ↦
    (colFiber_cross_eq hpr hu₀ hw).1.trans hru₀
  have hq_on_P : ∀ u ∈ P, q u = ηPQ := fun u hu ↦
    (colFiber_cross_eq hpq hu hv₀).1.symm
  have hq_on_R : ∀ w ∈ R, q w = ηQR := fun w hw ↦
    (colFiber_cross_eq hqr hv₀ hw).1.trans hrv₀
  have hr_on_P : ∀ u ∈ P, r u = ηPR := fun u hu ↦
    (colFiber_cross_eq hpr hu hw₀).1.symm
  have hr_on_Q : ∀ v ∈ Q, r v = ηQR := fun v hv ↦
    (colFiber_cross_eq hqr hv hw₀).1.symm
  have hsumP : (P.card : ZMod 2) * (ηPQ + ηPR) + (Q.card : ZMod 2) * ηPQ +
      (R.card : ZMod 2) * ηPR = 0 := by
    have hs := sum_lapCol H.coe u₀
    rw [mem_colFiber.mp hu₀, ← hcovU,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩), Finset.sum_union hPQ,
      sum_on_colFiber p u₀ (fun u hu ↦ const_on_colFiber hu₀ hu),
      sum_on_colFiber p v₀ (fun v hv ↦ hp_on_Q v hv),
      sum_on_colFiber p w₀ (fun w hw ↦ hp_on_R w hw), hpu₀] at hs
    exact hs
  have hsumQ : (P.card : ZMod 2) * ηPQ + (Q.card : ZMod 2) * (ηPQ + ηQR) +
      (R.card : ZMod 2) * ηQR = 0 := by
    have hs := sum_lapCol H.coe v₀
    rw [mem_colFiber.mp hv₀, ← hcovU,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩), Finset.sum_union hPQ,
      sum_on_colFiber q u₀ (fun u hu ↦ (hq_on_P u hu).trans hqu₀.symm),
      sum_on_colFiber q v₀ (fun v hv ↦ const_on_colFiber hv₀ hv),
      sum_on_colFiber q w₀ (fun w hw ↦ hq_on_R w hw), hqu₀, hqv₀] at hs
    exact hs
  have hsumR : (P.card : ZMod 2) * ηPR + (Q.card : ZMod 2) * ηQR +
      (R.card : ZMod 2) * (ηPR + ηQR) = 0 := by
    have hs := sum_lapCol H.coe w₀
    rw [mem_colFiber.mp hw₀, ← hcovU,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩), Finset.sum_union hPQ,
      sum_on_colFiber r u₀ (fun u hu ↦ (hr_on_P u hu).trans hru₀.symm),
      sum_on_colFiber r v₀ (fun v hv ↦ (hr_on_Q v hv).trans hrv₀.symm),
      sum_on_colFiber r w₀ (fun w hw ↦ const_on_colFiber hw₀ hw), hru₀, hrv₀, hrw₀] at hs
    exact hs
  rcases zmod2_zero_or_one ηPQ with hPQ0 | hPQ1 <;>
    rcases zmod2_zero_or_one ηPR with hPR0 | hPR1
  · -- `(0, 0, *)` -> `p = 0`, impossible
    exfalso; apply hp; ext x
    rcases hcov x with hx | hx | hx
    · rw [const_on_colFiber hu₀ hx, hpu₀, hPQ0, hPR0]; rfl
    · rw [hp_on_Q x hx, hPQ0]; rfl
    · rw [hp_on_R x hx, hPR0]; rfl
  · rcases zmod2_zero_or_one ηQR with hQR0 | hQR1
    · -- `(0, 1, 0)` -> `q = 0`, impossible
      exfalso; apply hq; ext x
      rcases hcov x with hx | hx | hx
      · rw [hq_on_P x hx, hPQ0]; rfl
      · rw [const_on_colFiber hv₀ hx, hqv₀, hPQ0, hQR0]; rfl
      · rw [hq_on_R x hx, hQR0]; rfl
    · -- `(0, 1, 1)` -> two cross blocks (`P, Q` cliques, `R` indep) -> Klein bottle
      right
      exact classify_three_two_cross hplan H hPQ hPR hQR hcov hPne hQne hRne
        (colFiber_clique_of_one hu₀ (by rw [hpu₀, hPQ0, hPR1]; decide))
        (colFiber_clique_of_one hv₀ (by rw [hqv₀, hPQ0, hQR1]; decide))
        (colFiber_indep_of_zero hw₀ (by rw [hrw₀, hPR1, hQR1]; decide))
        (fun u hu v hv ↦ (colFiber_cross_eq hpq hu hv).2.2 ((hp_on_Q v hv).trans hPQ0))
        (fun u hu w hw ↦ (colFiber_cross_eq hpr hu hw).2.1 ((hp_on_R w hw).trans hPR1))
        (fun v hv w hw ↦ (colFiber_cross_eq hqr hv hw).2.1 ((hq_on_R w hw).trans hQR1))
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ0, hPR1] using hsumP))
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ0, hQR1] using hsumQ))
  · rcases zmod2_zero_or_one ηQR with hQR0 | hQR1
    · -- `(1, 0, 0)` -> `r = 0`, impossible
      exfalso; apply hr; ext x
      rcases hcov x with hx | hx | hx
      · rw [hr_on_P x hx, hPR0]; rfl
      · rw [hr_on_Q x hx, hQR0]; rfl
      · rw [const_on_colFiber hw₀ hx, hrw₀, hPR0, hQR0]; rfl
    · -- `(1, 0, 1)` -> two cross blocks (`P, R` cliques, `Q` indep) -> Klein bottle
      right
      exact classify_three_two_cross hplan H hPR hPQ hQR.symm
        (fun x ↦ by rcases hcov x with h | h | h <;>
          [exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)])
        hPne hRne hQne
        (colFiber_clique_of_one hu₀ (by rw [hpu₀, hPQ1, hPR0]; decide))
        (colFiber_clique_of_one hw₀ (by rw [hrw₀, hPR0, hQR1]; decide))
        (colFiber_indep_of_zero hv₀ (by rw [hqv₀, hPQ1, hQR1]; decide))
        (fun u hu w hw ↦ (colFiber_cross_eq hpr hu hw).2.2 ((hp_on_R w hw).trans hPR0))
        (fun u hu v hv ↦ (colFiber_cross_eq hpq hu hv).2.1 ((hp_on_Q v hv).trans hPQ1))
        (fun w hw v hv ↦ ((colFiber_cross_eq hqr hv hw).2.1 ((hq_on_R w hw).trans hQR1)).symm)
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ1, hPR0] using hsumP))
        (zmod2_eq_of_add_eq_zero (by
          simpa [add_comm, hPR0, hQR1] using hsumR)).symm
  · rcases zmod2_zero_or_one ηQR with hQR0 | hQR1
    · -- `(1, 1, 0)` -> two cross blocks (`Q, R` cliques, `P` indep) -> Klein bottle
      exact Or.inr (classify_three_two_cross hplan H hQR hPQ.symm hPR.symm
        (fun x ↦ by rcases hcov x with h | h | h <;>
          [exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)])
        hQne hRne hPne
        (colFiber_clique_of_one hv₀ (by rw [hqv₀, hPQ1, hQR0]; decide))
        (colFiber_clique_of_one hw₀ (by rw [hrw₀, hPR1, hQR0]; decide))
        (colFiber_indep_of_zero hu₀ (by rw [hpu₀, hPQ1, hPR1]; decide))
        (fun v hv w hw ↦ (colFiber_cross_eq hqr hv hw).2.2 ((hq_on_R w hw).trans hQR0))
        (fun v hv u hu ↦ ((colFiber_cross_eq hpq hu hv).2.1 ((hp_on_Q v hv).trans hPQ1)).symm)
        (fun w hw u hu ↦ ((colFiber_cross_eq hpr hu hw).2.1 ((hp_on_R w hw).trans hPR1)).symm)
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ1, hQR0] using hsumQ)).symm
        (zmod2_eq_of_add_eq_zero (by simpa [hPR1, hQR0] using hsumR)).symm)
    · -- `(1, 1, 1)` -> complete tripartite (`P, Q, R` indep) -> Torus
      exact Or.inl (classify_three_all_cross hplan H hPQ hPR hQR hcov hPne hQne hRne
        (colFiber_indep_of_zero hu₀ (by rw [hpu₀, hPQ1, hPR1]; decide))
        (colFiber_indep_of_zero hv₀ (by rw [hqv₀, hPQ1, hQR1]; decide))
        (colFiber_indep_of_zero hw₀ (by rw [hrw₀, hPR1, hQR1]; decide))
        (fun u hu v hv ↦ (colFiber_cross_eq hpq hu hv).2.1 ((hp_on_Q v hv).trans hPQ1))
        (fun u hu w hw ↦ (colFiber_cross_eq hpr hu hw).2.1 ((hp_on_R w hw).trans hPR1))
        (fun v hv w hw ↦ (colFiber_cross_eq hqr hv hw).2.1 ((hq_on_R w hw).trans hQR1))
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ1, hQR1, zmod2_add_self] using hsumQ))
        (zmod2_eq_of_add_eq_zero (by simpa [hPQ1, hPR1, zmod2_add_self] using hsumP)))

private lemma isEnamiTorus_or_kleinBottle_of_rank_two {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w)
    (hrank : Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2) :
    Subgraph.IsEnamiTorus H ∨ Subgraph.IsEnamiKleinBottle H := by
  let S := LinearMap.range (laplacianZMod2 H.coe)
  let b : Module.Basis (Fin 2) (ZMod 2) S := Module.finBasisOfFinrankEq (ZMod 2) S hrank
  let α : H.verts → ZMod 2 := (b 0).1
  let β : H.verts → ZMod 2 := (b 1).1
  let γ : H.verts → ZMod 2 := α + β
  have hα : α ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hβ : β ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
  have hαβ : α ≠ β := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (b.injective (Subtype.ext h))
  have hγ : γ ≠ 0 := fun h ↦ hαβ (funext fun v ↦ zmod2_eq_of_add_eq_zero (congrFun h v))
  have hαγ : α ≠ γ := fun h ↦ hβ (funext fun v ↦ by
    have hv := congrFun h v; dsimp only [γ, Pi.add_apply, Pi.zero_apply] at hv ⊢
    generalize α v = x, β v = y at hv ⊢; revert x y hv; decide)
  have hβγ : β ≠ γ := fun h ↦ hα (funext fun v ↦ by
    have hv := congrFun h v; dsimp only [γ, Pi.add_apply, Pi.zero_apply] at hv ⊢
    generalize α v = x, β v = y at hv ⊢; revert x y hv; decide)
  have hsum : α + β + γ = 0 := funext fun v ↦ by
    dsimp only [γ, Pi.add_apply, Pi.zero_apply]
    generalize α v = x, β v = y; revert x y; decide
  have hcov : ∀ u : H.verts,
      u ∈ colFiber H.coe α ∨ u ∈ colFiber H.coe β ∨ u ∈ colFiber H.coe γ := by
    intro u
    let x : S := ⟨lapCol H.coe u, lapCol_mem_range_laplacianZMod2 H.coe u⟩
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 :=
      (b.sum_repr x).symm.trans (Fin.sum_univ_two _)
    have hval : lapCol H.coe u = b.repr x 0 • α + b.repr x 1 • β := congrArg Subtype.val hx
    rcases zmod2_zero_or_one (b.repr x 0) with c0 | c0 <;>
      rcases zmod2_zero_or_one (b.repr x 1) with c1 | c1
    · rw [c0, c1, zero_smul, zero_smul, add_zero] at hval
      exact False.elim (lapCol_ne_zero_of_no_isolated hni u hval)
    · rw [c0, c1, zero_smul, zero_add, one_smul] at hval
      exact Or.inr (Or.inl (mem_colFiber.mpr hval))
    · rw [c0, c1, one_smul, zero_smul, add_zero] at hval
      exact Or.inl (mem_colFiber.mpr hval)
    · rw [c0, c1, one_smul, one_smul] at hval
      exact Or.inr (Or.inr (mem_colFiber.mpr hval))
  have hnot_single : ∀ p : H.verts → ZMod 2, p ≠ 0 → ¬ (∀ u : H.verts, u ∈ colFiber H.coe p) := by
    intro p hp0 hall
    have hle : S ≤ Submodule.span (ZMod 2) {p} := by
      rw [show S = LinearMap.range (laplacianZMod2 H.coe) from rfl,
        range_laplacianZMod2_eq_span_lapCol, Submodule.span_le]
      rintro _ ⟨u, rfl⟩; rw [mem_colFiber.mp (hall u)]; exact Submodule.subset_span rfl
    have hfr := Submodule.finrank_mono hle
    rw [hrank, finrank_span_singleton hp0] at hfr; omega
  by_cases hX : (colFiber H.coe α).Nonempty
  · by_cases hY : (colFiber H.coe β).Nonempty
    · by_cases hZ : (colFiber H.coe γ).Nonempty
      · exact classify_three_fibers hplan H hα hβ hγ hαβ hαγ hβγ hsum hcov hX hY hZ
      · rw [Finset.not_nonempty_iff_eq_empty] at hZ
        exact classify_two_fibers hplan H hα hβ hαβ
          (fun u ↦ by rcases hcov u with h | h | h <;> simp_all) hX hY
    · rw [Finset.not_nonempty_iff_eq_empty] at hY
      have hZ : (colFiber H.coe γ).Nonempty := by
        by_contra hZ0; rw [Finset.not_nonempty_iff_eq_empty] at hZ0
        exact hnot_single α hα fun u ↦ by rcases hcov u with h | h | h <;> simp_all
      exact classify_two_fibers hplan H hα hγ hαγ
        (fun u ↦ by rcases hcov u with h | h | h <;> simp_all) hX hZ
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    have hcovYZ : ∀ u : H.verts, u ∈ colFiber H.coe β ∨ u ∈ colFiber H.coe γ := fun u ↦ by
      rcases hcov u with h | h | h <;> simp_all
    have hY : (colFiber H.coe β).Nonempty := by
      by_contra hY0; rw [Finset.not_nonempty_iff_eq_empty] at hY0
      exact hnot_single γ hγ fun u ↦ (hcovYZ u).resolve_left (by simp [hY0])
    have hZ : (colFiber H.coe γ).Nonempty := by
      by_contra hZ0; rw [Finset.not_nonempty_iff_eq_empty] at hZ0
      exact hnot_single β hβ fun u ↦ (hcovYZ u).resolve_right (by simp [hZ0])
    exact classify_two_fibers hplan H hβ hγ hβγ hcovYZ hY hZ

/-! ### 3. Main Equivalence Theorems for Enami's Target Families -/

/-- Enami's projective-plane classification (two-conjunct form): a subgraph `H` of a Wagner-planar
graph `K` belongs to `Subgraph.IsEnamiProjective` ($K_2$ or $K_4$) iff `H.coe` has no isolated
vertices and $\mathbb{F}_2$-Laplacian rank `1`. -/
theorem isEnamiProjective_iff_no_isolated_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj] :
    Subgraph.IsEnamiProjective H ↔
      (∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) ∧
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 1 :=
  ⟨fun h ↦ ⟨h.no_isolated, h.finrank_range_laplacianZMod2⟩,
   fun ⟨hni, hrank⟩ ↦ (Subgraph.isEnamiProjective_iff H).mpr
     (iso_completeGraph_fin2_or_fin4_of_laplacianZMod2_rank_one
       (Subgraph.isWagnerPlanar_coe hplan H) hni hrank)⟩

/-- Enami's projective-plane classification: a subgraph `H` of a Wagner-planar graph `K` belongs
to `Subgraph.IsEnamiProjective` ($K_2$ or $K_4$) iff `H.coe` has no isolated vertices, has an
odd-degree vertex, and has $\mathbb{F}_2$-Laplacian rank `1`. -/
theorem isEnamiProjective_iff_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj] :
    Subgraph.IsEnamiProjective H ↔
      (∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) ∧
      (∃ v : H.verts, Odd (H.coe.degree v)) ∧
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 1 :=
  ⟨fun h ↦ ⟨h.no_isolated, h.exists_odd_degree, h.finrank_range_laplacianZMod2⟩,
   fun ⟨hni, _, hrank⟩ ↦ (isEnamiProjective_iff_no_isolated_laplacianZMod2 hplan H).mpr
     ⟨hni, hrank⟩⟩

/-- A subgraph `H` of a Wagner-planar graph `K` belongs to either `Subgraph.IsEnamiTorus` or
`Subgraph.IsEnamiKleinBottle` iff `H.coe` has no isolated vertices and $\mathbb{F}_2$-Laplacian
rank `2`. -/
theorem isEnamiTorus_or_isEnamiKleinBottle_iff_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj] :
    Subgraph.IsEnamiTorus H ∨ Subgraph.IsEnamiKleinBottle H ↔
      (∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) ∧
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2 := by
  constructor
  · rintro (ht | hk)
    · exact ⟨ht.no_isolated, ht.finrank_range_laplacianZMod2⟩
    · exact ⟨hk.no_isolated, hk.finrank_range_laplacianZMod2⟩
  · rintro ⟨hni, hrank⟩
    exact isEnamiTorus_or_kleinBottle_of_rank_two hplan H hni hrank

/-- Enami's torus classification: a subgraph `H` of a Wagner-planar graph `K` belongs to
`Subgraph.IsEnamiTorus` ($K_{2,2,2}$, $K_{2,2m}$, or $K_{1,1,2m-1}$ for $m \ge 1$) iff `H.coe`
has no isolated vertices, every vertex has even degree, and `laplacianZMod2 H.coe` has rank `2`. -/
theorem isEnamiTorus_iff_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj] :
    Subgraph.IsEnamiTorus H ↔
      (∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) ∧
      (∀ v : H.verts, Even (H.coe.degree v)) ∧
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2 := by
  constructor
  · exact fun ht ↦ ⟨ht.no_isolated, ht.even_degree, ht.finrank_range_laplacianZMod2⟩
  · rintro ⟨hni, heven, hrank⟩
    rcases isEnamiTorus_or_kleinBottle_of_rank_two hplan H hni hrank with ht | hk
    · exact ht
    · obtain ⟨v, hv⟩ := hk.exists_odd_degree
      exact False.elim ((Nat.not_odd_iff_even.mpr (heven v)) hv)

/-- Enami's Klein-bottle classification: a subgraph `H` of a Wagner-planar graph `K` belongs to
`Subgraph.IsEnamiKleinBottle` ($K_{2,2m-1}$, $K_{1,1,2m}$ for $m \ge 1$, or $A_1, \dots, A_6$) iff
`H.coe` has no isolated vertices, has an odd-degree vertex, and `laplacianZMod2 H.coe` has
rank `2`. -/
theorem isEnamiKleinBottle_iff_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph)
    [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj] :
    Subgraph.IsEnamiKleinBottle H ↔
      (∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) ∧
      (∃ v : H.verts, Odd (H.coe.degree v)) ∧
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2 := by
  constructor
  · exact fun hk ↦ ⟨hk.no_isolated, hk.exists_odd_degree, hk.finrank_range_laplacianZMod2⟩
  · rintro ⟨hni, ⟨v, hv⟩, hrank⟩
    rcases isEnamiTorus_or_kleinBottle_of_rank_two hplan H hni hrank with ht | hk
    · exact False.elim ((Nat.not_odd_iff_even.mpr (ht.even_degree v)) hv)
    · exact hk

end Papers.arxiv_2407_17972
