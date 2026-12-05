module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wushuang Zhai, Yan Yang, "Counterexamples
   to Two Conjectures on Mean Color Numbers of Graphs", arXiv:2405.01890,
   https://arxiv.org/abs/2405.01890, DOI: https://doi.org/10.1002/jgt.70050. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Papers.arxiv_2405_01890.CliqueExtension
public import Papers.arxiv_2405_01890.PendantReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Dong's Conjectures and Bartels–Welsh Remarks (`arXiv:2405.01890`)

This module formalizes Example 2.7, the concrete `11`-vertex witness, the infinite family of
counterexamples disproving Dong's two conjectures, and Remark 2.8 from Wushuang Zhai and Yan Yang,
*Counterexamples to two conjectures on mean color numbers of graphs* (`arXiv:2405.01890`,
published in *Journal of Graph Theory*, DOI `10.1002/jgt.70050`), strictly inside
`namespace Papers.arxiv_2405_01890`:

1. **Example 2.7 (`joinCliquePlusVertex`)**:
   - Explicit join graph $(K_i + v) \vee (K_j + u)$ realizing the $t = 0, s = 2$ case of
     Construction 2.3 (`joinCliquePlusVertex_isCliqueTwoExtension`), plus the converse isomorphism
     `IsCliqueTwoExtension.nonempty_iso_joinCliquePlusVertex`.
   - Mean color number comparison inequalities
     `meanColorNumber_joinCliquePlusVertex_lt_isolate` and
     `meanColorNumber_joinCliquePlusVertex_lt_deleteAllButOne` whenever
     $i > (j + 1)^2 + 1 + \frac{2}{j}$.
   - Concrete `11`-vertex witness (`joinCliquePlusVertex_eight_one_counterexample`, $i = 8, j = 1$),
     the infinite family `infinite_counterexamples_dongConjectures`, and the formal disproofs
     `not_dongIsolationConjecture` and `not_dongPendantReductionConjecture`.
2. **Remark 2.8 (Bartels–Welsh counterexamples of arbitrary chromatic number $k \ge 4$)**:
   - Exact chromatic number `chromaticNumber_joinCliquePlusVertex` and existence of
     Bartels–Welsh spanning-subgraph counterexamples of every chromatic number $k \ge 4$
     (`exists_bartelsWelsh_counterexample_chromaticNumber_eq`).

## Main declarations

* `Papers.arxiv_2405_01890.joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.joinCliquePlusVertex_def`,
  `Papers.arxiv_2405_01890.joinCliquePlusVertex_isCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.nonempty_iso_joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.meanColorNumber_joinCliquePlusVertex_lt_isolate`,
  `Papers.arxiv_2405_01890.meanColorNumber_joinCliquePlusVertex_lt_deleteAllButOne`,
  `Papers.arxiv_2405_01890.joinCliquePlusVertex_eight_one_counterexample`,
  `Papers.arxiv_2405_01890.infinite_counterexamples_dongConjectures`,
  `Papers.arxiv_2405_01890.not_dongIsolationConjecture`,
  `Papers.arxiv_2405_01890.not_dongPendantReductionConjecture`.
* `Papers.arxiv_2405_01890.chromaticNumber_joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.exists_bartelsWelsh_counterexample_chromaticNumber_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.01890`):

* Example 2.7 & Abstract (lines 94–95, 150–151, 229–232):
  `Papers.arxiv_2405_01890.joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.joinCliquePlusVertex_isCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.nonempty_iso_joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.meanColorNumber_joinCliquePlusVertex_lt_isolate`,
  `Papers.arxiv_2405_01890.meanColorNumber_joinCliquePlusVertex_lt_deleteAllButOne`,
  `Papers.arxiv_2405_01890.joinCliquePlusVertex_eight_one_counterexample`,
  `Papers.arxiv_2405_01890.infinite_counterexamples_dongConjectures`,
  `Papers.arxiv_2405_01890.not_dongIsolationConjecture`,
  `Papers.arxiv_2405_01890.not_dongPendantReductionConjecture`.
* Remark 2.8 (lines 242–245):
  `Papers.arxiv_2405_01890.chromaticNumber_joinCliquePlusVertex`,
  `Papers.arxiv_2405_01890.exists_bartelsWelsh_counterexample_chromaticNumber_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01890

open SimpleGraph

section Example27

/-- The join graph $(K_i + v) \vee (K_j + u)$, realizing the `t = 0`, `s = 2` case of a
two-vertex clique extension. -/
@[expose] def joinCliquePlusVertex (i j : ℕ) :
    SimpleGraph ((Fin i ⊕ Unit) ⊕ (Fin j ⊕ Unit)) :=
  ((⊤ : SimpleGraph (Fin i)) ⊕g (⊥ : SimpleGraph Unit)).join
    ((⊤ : SimpleGraph (Fin j)) ⊕g (⊥ : SimpleGraph Unit))

/-- Definitional expansion of `joinCliquePlusVertex`. -/
lemma joinCliquePlusVertex_def (i j : ℕ) :
    joinCliquePlusVertex i j =
      ((⊤ : SimpleGraph (Fin i)) ⊕g (⊥ : SimpleGraph Unit)).join
        ((⊤ : SimpleGraph (Fin j)) ⊕g (⊥ : SimpleGraph Unit)) := rfl

private noncomputable def joinCliquePlusVertexIsoExt (i j : ℕ) :
    joinCliquePlusVertex i j ≃g
      cliqueTwoExtension ((⊤ : SimpleGraph (Fin i ⊕ Fin j)))
        (Set.range Sum.inl) (Set.range Sum.inr) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr ()) => .inr 1
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr ()) => .inr 0
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr 0 => .inr (.inr ())
    | .inr 1 => .inl (.inr ())
  left_inv := by
    rintro ((a | ⟨⟩) | (b | ⟨⟩)) <;> rfl
  right_inv := by
    rintro ((a | b) | r)
    · rfl
    · rfl
    · fin_cases r <;> rfl
  map_rel_iff' := by
    rintro ((a | ⟨⟩) | (b | ⟨⟩)) ((a' | ⟨⟩) | (b' | ⟨⟩)) <;>
      simp [joinCliquePlusVertex, top_adj]

/-- For `1 ≤ i` and `1 ≤ j`, `(K_i + v) ∨ (K_j + u)` satisfies `IsCliqueTwoExtension` with
`k = i + j`, `s = 2`, and `t = 0`. -/
theorem joinCliquePlusVertex_isCliqueTwoExtension {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IsCliqueTwoExtension (joinCliquePlusVertex i j)
      (.inr (.inr ())) (.inl (.inr ()))
      (Set.range (fun a : Fin i ↦ Sum.inl (Sum.inl a)) ∪
        Set.range (fun b : Fin j ↦ Sum.inr (Sum.inl b)))
      (i + j) 2 i j 0 := by
  classical
  let G₀ : SimpleGraph (Fin i ⊕ Fin j) := ⊤
  let K₀ : Set (Fin i ⊕ Fin j) := Set.univ
  let A : Set (Fin i ⊕ Fin j) := Set.range Sum.inl
  let B : Set (Fin i ⊕ Fin j) := Set.range Sum.inr
  have hk : 2 ≤ i + j := by omega
  have hV₀ : Fintype.card (Fin i ⊕ Fin j) = (i + j) + 2 - 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hK₀ : G₀.IsClique K₀ := fun a _ b _ hab ↦ hab
  have hK₀card : K₀.ncard = i + j := by
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have hAK : A ⊆ K₀ := Set.subset_univ A
  have hBK : B ⊆ K₀ := Set.subset_univ B
  have hAcard : A.ncard = i + 0 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin, add_zero]
  have hBcard : B.ncard = j := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  have hAB_union : A ∪ B = K₀ := by
    ext x
    rcases x with a | b <;> simp [A, B, K₀]
  have hAB_inter : (A ∩ B).ncard = 0 := by
    have hinter : A ∩ B = ∅ := by
      ext x
      simp [A, B]
    rw [hinter, Set.ncard_empty]
  have hext := cliqueTwoExtension_isCliqueTwoExtension G₀ hk (by omega) hi hj hV₀ hK₀ hK₀card
    hAK hBK hAcard hBcard hAB_union hAB_inter
  let e := joinCliquePlusVertexIsoExt i j
  let G₁ := joinCliquePlusVertex i j
  let u₁ : (Fin i ⊕ Unit) ⊕ (Fin j ⊕ Unit) := .inr (.inr ())
  let v₁ : (Fin i ⊕ Unit) ⊕ (Fin j ⊕ Unit) := .inl (.inr ())
  let K₁ : Set ((Fin i ⊕ Unit) ⊕ (Fin j ⊕ Unit)) :=
    Set.range (fun a : Fin i ↦ Sum.inl (Sum.inl a)) ∪
      Set.range (fun b : Fin j ↦ Sum.inr (Sum.inl b))
  have he_u : e u₁ = .inr 0 := rfl
  have he_v : e v₁ = .inr 1 := rfl
  have he_K : e '' K₁ = Sum.inl '' K₀ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨.inl a, Set.mem_univ _, rfl⟩
      · exact ⟨.inr b, Set.mem_univ _, rfl⟩
    · rintro ⟨a | b, _, rfl⟩
      · exact ⟨.inl (.inl a), Or.inl ⟨a, rfl⟩, rfl⟩
      · exact ⟨.inr (.inl b), Or.inr ⟨b, rfl⟩, rfl⟩
  have he_nb : ∀ z, e '' G₁.neighborSet z = (cliqueTwoExtension G₀ A B).neighborSet (e z) := by
    intro z
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact e.map_rel_iff.mpr hy
    · intro hw
      refine ⟨e.symm w, e.map_rel_iff.mp ?_, e.apply_symm_apply w⟩
      simpa using hw
  have he_nb_sdiff : ∀ z w, e '' (G₁.neighborSet z \ {w}) =
      (cliqueTwoExtension G₀ A B).neighborSet (e z) \ {e w} := by
    intro z w
    rw [Set.image_sdiff e.injective, he_nb, Set.image_singleton]
  rw [isCliqueTwoExtension_iff] at hext ⊢
  rcases hext with ⟨h01, hadj, hk', hs', hi', hj', hcard', hdisj, hKcl, hKnc,
    huK, hunc, hvK, hvnc, huncard, htnc⟩
  refine ⟨fun hEq ↦ h01 (congrArg e hEq), e.map_rel_iff.mp hadj, hk', hs', hi', hj', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr e.toEquiv]
    exact hcard'
  · rw [Set.disjoint_left]
    intro x hx hxuv
    have hex : e x ∈ Sum.inl '' K₀ := he_K ▸ Set.mem_image_of_mem e hx
    have hex_uv : e x ∈ ({.inr 0, .inr 1} : Set ((Fin i ⊕ Fin j) ⊕ Fin 2)) := by
      rcases hxuv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Set.disjoint_left.mp hdisj hex hex_uv
  · intro x hx y hy hxy
    exact e.map_rel_iff.mp (hKcl (he_K ▸ Set.mem_image_of_mem e hx)
      (he_K ▸ Set.mem_image_of_mem e hy) (e.injective.ne hxy))
  · rw [← Set.ncard_image_of_injective K₁ e.injective, he_K, hKnc]
  · intro x hx
    have hx' : e x ∈ (cliqueTwoExtension G₀ A B).neighborSet (.inr 0) \ {.inr 1} := by
      rw [← he_u, ← he_v, ← he_nb_sdiff]
      exact Set.mem_image_of_mem e hx
    have hxK := huK hx'
    rw [← he_K] at hxK
    obtain ⟨y, hy, hyEq⟩ := hxK
    exact e.injective hyEq ▸ hy
  · rw [← Set.ncard_image_of_injective _ e.injective, he_nb_sdiff, he_u, he_v, hunc]
  · intro x hx
    have hx' : e x ∈ (cliqueTwoExtension G₀ A B).neighborSet (.inr 1) \ {.inr 0} := by
      rw [← he_u, ← he_v, ← he_nb_sdiff]
      exact Set.mem_image_of_mem e hx
    have hxK := hvK hx'
    rw [← he_K] at hxK
    obtain ⟨y, hy, hyEq⟩ := hxK
    exact e.injective hyEq ▸ hy
  · rw [← Set.ncard_image_of_injective _ e.injective, he_nb_sdiff, he_u, he_v, hvnc]
  · rw [← Set.ncard_image_of_injective _ e.injective, Set.image_union, he_nb, he_nb,
      he_u, he_v, huncard]
  · rw [← Set.ncard_image_of_injective _ e.injective, Set.image_inter e.injective,
      he_nb, he_nb, he_u, he_v, htnc]

/-- Any two-vertex clique extension with `s = 2` and `t = 0` is isomorphic to
`(K_i + v) ∨ (K_j + u)`. -/
theorem IsCliqueTwoExtension.nonempty_iso_joinCliquePlusVertex {V₁ : Type*} [Fintype V₁]
    {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁} {k i j : ℕ}
    (h : IsCliqueTwoExtension G₁ u v K k 2 i j 0) :
    Nonempty (G₁ ≃g joinCliquePlusVertex i j) := by
  classical
  have hik : i + j = k := h.add_eq
  rw [isCliqueTwoExtension_iff] at h
  rcases h with ⟨huv, hadj, _, _, _, _, hcardV, hdisj, hKcl, _, huK, hunc, hvK, hvnc, _, htnc⟩
  let A : Set V₁ := G₁.neighborSet u \ {v}
  let B : Set V₁ := G₁.neighborSet v \ {u}
  have hne_u : ∀ {x}, x ∈ A → x ≠ u :=
    fun hx hEq ↦ Set.disjoint_left.mp hdisj (huK hx) (hEq ▸ Or.inl rfl)
  have hne_v : ∀ {x}, x ∈ B → x ≠ v :=
    fun hx hEq ↦ Set.disjoint_left.mp hdisj (hvK hx) (hEq ▸ Or.inr rfl)
  have hinter : A ∩ B = ∅ := by
    rw [← Set.ncard_eq_zero (Set.toFinite _)]
    have heq : A ∩ B = G₁.neighborSet u ∩ G₁.neighborSet v := by
      ext x
      simp only [A, B, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (G₁.ne_of_adj h2).symm⟩, ⟨h2, (G₁.ne_of_adj h1).symm⟩⟩⟩
    rw [heq, htnc]
  have hAcard : Fintype.card A = i := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hunc, add_zero]
  have hBcard : Fintype.card B = j := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hvnc]
  let eA : A ≃ Fin i := Fintype.equivOfCardEq (by rw [hAcard, Fintype.card_fin])
  let eB : B ≃ Fin j := Fintype.equivOfCardEq (by rw [hBcard, Fintype.card_fin])
  let f : (Fin i ⊕ Unit) ⊕ (Fin j ⊕ Unit) → V₁ := fun
    | .inl (.inl a) => (eA.symm a).1
    | .inl (.inr ()) => v
    | .inr (.inl b) => (eB.symm b).1
    | .inr (.inr ()) => u
  have hfinj : Function.Injective f := by
    rintro ((a | ⟨⟩) | (b | ⟨⟩)) ((a' | ⟨⟩) | (b' | ⟨⟩)) hEq
    · dsimp [f] at hEq
      have ha_eq : a = a' := eA.symm.injective (Subtype.ext hEq)
      subst ha_eq
      rfl
    · dsimp [f] at hEq
      have haK : (eA.symm a).1 ∈ K := huK (eA.symm a).2
      exact False.elim (Set.disjoint_left.mp hdisj haK (hEq ▸ Or.inr rfl))
    · dsimp [f] at hEq
      have haA : (eA.symm a).1 ∈ A := (eA.symm a).2
      have hbB : (eB.symm b').1 ∈ B := (eB.symm b').2
      have hmem : (eA.symm a).1 ∈ A ∩ B := ⟨haA, hEq ▸ hbB⟩
      rw [hinter] at hmem
      exact False.elim hmem
    · dsimp [f] at hEq
      have haK : (eA.symm a).1 ∈ K := huK (eA.symm a).2
      exact False.elim (Set.disjoint_left.mp hdisj haK (hEq ▸ Or.inl rfl))
    · dsimp [f] at hEq
      have haK : (eA.symm a').1 ∈ K := huK (eA.symm a').2
      exact False.elim (Set.disjoint_left.mp hdisj haK (hEq.symm ▸ Or.inr rfl))
    · rfl
    · dsimp [f] at hEq
      have hbK : (eB.symm b').1 ∈ K := hvK (eB.symm b').2
      exact False.elim (Set.disjoint_left.mp hdisj hbK (hEq.symm ▸ Or.inr rfl))
    · dsimp [f] at hEq
      exact False.elim (huv hEq.symm)
    · dsimp [f] at hEq
      have haA : (eA.symm a').1 ∈ A := (eA.symm a').2
      have hbB : (eB.symm b).1 ∈ B := (eB.symm b).2
      have hmem : (eB.symm b).1 ∈ A ∩ B := ⟨hEq ▸ haA, hbB⟩
      rw [hinter] at hmem
      exact False.elim hmem
    · dsimp [f] at hEq
      have hbK : (eB.symm b).1 ∈ K := hvK (eB.symm b).2
      exact False.elim (Set.disjoint_left.mp hdisj hbK (hEq ▸ Or.inr rfl))
    · dsimp [f] at hEq
      have hb_eq : b = b' := eB.symm.injective (Subtype.ext hEq)
      subst hb_eq
      rfl
    · dsimp [f] at hEq
      have hbK : (eB.symm b).1 ∈ K := hvK (eB.symm b).2
      exact False.elim (Set.disjoint_left.mp hdisj hbK (hEq ▸ Or.inl rfl))
    · dsimp [f] at hEq
      have haK : (eA.symm a').1 ∈ K := huK (eA.symm a').2
      exact False.elim (Set.disjoint_left.mp hdisj haK (hEq.symm ▸ Or.inl rfl))
    · dsimp [f] at hEq
      exact False.elim (huv hEq)
    · dsimp [f] at hEq
      have hbK : (eB.symm b').1 ∈ K := hvK (eB.symm b').2
      exact False.elim (Set.disjoint_left.mp hdisj hbK (hEq.symm ▸ Or.inl rfl))
    · rfl
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, hcardV]
      omega⟩
  have hrel : ∀ x y, G₁.Adj (f x) (f y) ↔ (joinCliquePlusVertex i j).Adj x y := by
    rintro ((a | ⟨⟩) | (b | ⟨⟩)) ((a' | ⟨⟩) | (b' | ⟨⟩))
    · dsimp [f]
      have haK : (eA.symm a).1 ∈ K := huK (eA.symm a).2
      have ha'K : (eA.symm a').1 ∈ K := huK (eA.symm a').2
      simp only [joinCliquePlusVertex, join_adj_inl, sum_adj_inl, top_adj, ne_eq]
      constructor
      · intro hG hadj_eq
        apply G₁.ne_of_adj hG
        exact congrArg (fun z ↦ (eA.symm z).1) hadj_eq
      · intro hne
        exact hKcl haK ha'K (fun hEq ↦ hne (eA.symm.injective (Subtype.ext hEq)))
    · have haA : (eA.symm a).1 ∈ A := (eA.symm a).2
      have hnotB : (eA.symm a).1 ∉ B := fun hB ↦ by
        have hm : (eA.symm a).1 ∈ A ∩ B := ⟨haA, hB⟩
        rw [hinter] at hm
        exact hm
      have hnot_adj : ¬ G₁.Adj (eA.symm a).1 v := fun hG ↦ hnotB ⟨G₁.adj_symm hG, hne_u haA⟩
      simp [f, joinCliquePlusVertex, hnot_adj]
    · have haA : (eA.symm a).1 ∈ A := (eA.symm a).2
      have hbB : (eB.symm b').1 ∈ B := (eB.symm b').2
      have hne : (eA.symm a).1 ≠ (eB.symm b').1 := fun hEq ↦ by
        have hm : (eA.symm a).1 ∈ A ∩ B := ⟨haA, hEq ▸ hbB⟩
        rw [hinter] at hm
        exact hm
      simp [f, joinCliquePlusVertex, hKcl (huK haA) (hvK hbB) hne]
    · have haA : (eA.symm a).1 ∈ A := (eA.symm a).2
      simp only [f, joinCliquePlusVertex, join_adj_inl_inr, iff_true]
      exact G₁.adj_symm haA.1
    · have haA : (eA.symm a').1 ∈ A := (eA.symm a').2
      have hnotB : (eA.symm a').1 ∉ B := fun hB ↦ by
        have hm : (eA.symm a').1 ∈ A ∩ B := ⟨haA, hB⟩
        rw [hinter] at hm
        exact hm
      have hnot_adj : ¬ G₁.Adj v (eA.symm a').1 := fun hG ↦ hnotB ⟨hG, hne_u haA⟩
      simp [f, joinCliquePlusVertex, hnot_adj]
    · simp [f, joinCliquePlusVertex]
    · have hbB : (eB.symm b').1 ∈ B := (eB.symm b').2
      simp only [f, joinCliquePlusVertex, join_adj_inl_inr, iff_true]
      exact hbB.1
    · simp [f, joinCliquePlusVertex, hadj.symm]
    · have haA : (eA.symm a').1 ∈ A := (eA.symm a').2
      have hbB : (eB.symm b).1 ∈ B := (eB.symm b).2
      have hne : (eB.symm b).1 ≠ (eA.symm a').1 := fun hEq ↦ by
        have hm : (eA.symm a').1 ∈ A ∩ B := ⟨haA, hEq ▸ hbB⟩
        rw [hinter] at hm
        exact hm
      simp [f, joinCliquePlusVertex, hKcl (hvK hbB) (huK haA) hne]
    · have hbB : (eB.symm b).1 ∈ B := (eB.symm b).2
      simp only [f, joinCliquePlusVertex, join_adj_inr_inl, iff_true]
      exact G₁.adj_symm hbB.1
    · dsimp [f]
      have hbK : (eB.symm b).1 ∈ K := hvK (eB.symm b).2
      have hb'K : (eB.symm b').1 ∈ K := hvK (eB.symm b').2
      simp only [joinCliquePlusVertex, join_adj_inr, sum_adj_inl, top_adj, ne_eq]
      constructor
      · intro hG hEq
        apply G₁.ne_of_adj hG
        exact congrArg (fun z ↦ (eB.symm z).1) hEq
      · intro hne
        exact hKcl hbK hb'K (fun hEq ↦ hne (eB.symm.injective (Subtype.ext hEq)))
    · have hbB : (eB.symm b).1 ∈ B := (eB.symm b).2
      have hnotA : (eB.symm b).1 ∉ A := fun hA ↦ by
        have hm : (eB.symm b).1 ∈ A ∩ B := ⟨hA, hbB⟩
        rw [hinter] at hm
        exact hm
      have hnot_adj : ¬ G₁.Adj (eB.symm b).1 u := fun hG ↦ hnotA ⟨G₁.adj_symm hG, hne_v hbB⟩
      simp [f, joinCliquePlusVertex, hnot_adj]
    · have haA : (eA.symm a').1 ∈ A := (eA.symm a').2
      simp only [f, joinCliquePlusVertex, join_adj_inr_inl, iff_true]
      exact haA.1
    · simp [f, joinCliquePlusVertex, hadj]
    · have hbB : (eB.symm b').1 ∈ B := (eB.symm b').2
      have hnotA : (eB.symm b').1 ∉ A := fun hA ↦ by
        have hm : (eB.symm b').1 ∈ A ∩ B := ⟨hA, hbB⟩
        rw [hinter] at hm
        exact hm
      have hnot_adj : ¬ G₁.Adj u (eB.symm b').1 := fun hG ↦ hnotA ⟨hG, hne_v hbB⟩
      simp [f, joinCliquePlusVertex, hnot_adj]
    · simp [f, joinCliquePlusVertex]
  let invIso : joinCliquePlusVertex i j ≃g G₁ :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        intro x y
        exact hrel x y }
  exact ⟨invIso.symm⟩

/-- For `G₁ = (K_i + v) ∨ (K_j + u)` (`1 ≤ i`, `1 ≤ j`), if $i > (j + 1)^2 + 1 + \frac{2}{j}$,
then $\mu(G_1) < \mu((G_1 - v) \cup K_1)$, violating Dong's vertex-isolation inequality at `v`.
-/
theorem meanColorNumber_joinCliquePlusVertex_lt_isolate {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hbound : ((j : ℝ) + 1) ^ 2 + 1 + 2 / (j : ℝ) < i) :
    ¬ DongIsolationConjectureAt (joinCliquePlusVertex i j) (.inl (.inr ())) := by
  classical
  rw [dongIsolationConjectureAt_iff, not_le]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hi_thm : (((j : ℤ) ^ 3 + 2 * ((2 : ℤ) - (0 : ℕ) - 1) * (j : ℤ) ^ 2 +
      ((0 : ℤ) ^ 2 + 2 * 0 - 2 * 0 * 2 + (2 : ℤ) ^ 2 - 2) * j +
      (2 : ℤ) ^ 2 - 2 : ℤ) : ℝ) / ((j : ℝ) - (0 : ℕ)) < i := by
    have heq : (((j : ℤ) ^ 3 + 2 * ((2 : ℤ) - (0 : ℕ) - 1) * (j : ℤ) ^ 2 +
        ((0 : ℤ) ^ 2 + 2 * 0 - 2 * 0 * 2 + (2 : ℤ) ^ 2 - 2) * j +
        (2 : ℤ) ^ 2 - 2 : ℤ) : ℝ) / ((j : ℝ) - (0 : ℕ)) =
        ((j : ℝ) + 1) ^ 2 + 1 + 2 / (j : ℝ) := by
      push_cast
      field_simp [hjpos.ne']
      ring
    rwa [heq]
  exact meanColorNumber_lt_isolate_of_isCliqueTwoExtension
    (joinCliquePlusVertex_isCliqueTwoExtension hi hj) hj hi_thm

/-- For `G₁ = (K_i + v) ∨ (K_j + u)` (`1 ≤ i`, `1 ≤ j`), if $i > (j + 1)^2 + 1 + \frac{2}{j}$,
then for every neighbor `x` of `v`, deleting all incident edges at `v` except `s(v, x)` strictly
increases the mean color number. -/
theorem meanColorNumber_joinCliquePlusVertex_lt_deleteAllButOne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hbound : ((j : ℝ) + 1) ^ 2 + 1 + 2 / (j : ℝ) < i) :
    ∀ x ∈ (joinCliquePlusVertex i j).neighborSet (.inl (.inr ())),
      ¬ DongPendantReductionConjectureAt (joinCliquePlusVertex i j) (.inl (.inr ())) x := by
  classical
  exact (counterexample_dongIsolation_is_counterexample_dongPendantReduction
    (joinCliquePlusVertex i j) (.inl (.inr ()))
    (meanColorNumber_joinCliquePlusVertex_lt_isolate hi hj hbound)).2

/-- Smallest concrete counterexample from `(K_i + v) ∨ (K_j + u)` (`i = 8, j = 1`): an
`11`-vertex graph with vertex `v` of degree at least `2` refuting both Dong's vertex-isolation
inequality and Dong's pendant-reduction inequality. -/
theorem joinCliquePlusVertex_eight_one_counterexample :
    Fintype.card ((Fin 8 ⊕ Unit) ⊕ (Fin 1 ⊕ Unit)) = 11 ∧
      2 ≤ ((joinCliquePlusVertex 8 1).neighborSet (.inl (.inr ()))).ncard ∧
      ¬ DongIsolationConjectureAt (joinCliquePlusVertex 8 1) (.inl (.inr ())) ∧
      ∀ x ∈ (joinCliquePlusVertex 8 1).neighborSet (.inl (.inr ())),
        ¬ DongPendantReductionConjectureAt (joinCliquePlusVertex 8 1) (.inl (.inr ())) x := by
  classical
  have hbound : (((1 : ℕ) : ℝ) + 1) ^ 2 + 1 + 2 / ((1 : ℕ) : ℝ) < ((8 : ℕ) : ℝ) := by norm_num
  have h1 := meanColorNumber_joinCliquePlusVertex_lt_isolate
    (by decide : 1 ≤ 8) (by decide : 1 ≤ 1) hbound
  have h2 := counterexample_dongIsolation_is_counterexample_dongPendantReduction
    (joinCliquePlusVertex 8 1) (.inl (.inr ())) h1
  refine ⟨by simp, h2.1, h1, h2.2⟩

private lemma dongConjectures_transport {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {v : V} [Fintype ({v}ᶜ : Set V)] (e : V ≃ W)
    [Fintype ({e v}ᶜ : Set W)]
    (hdeg : 2 ≤ (G.neighborSet v).ncard)
    (hc2 : ¬ DongIsolationConjectureAt G v)
    (hc1 : ∀ x ∈ G.neighborSet v, ¬ DongPendantReductionConjectureAt G v x) :
    2 ≤ ((G.map e).neighborSet (e v)).ncard ∧
      ¬ DongIsolationConjectureAt (G.map e) (e v) ∧
      ∀ y ∈ (G.map e).neighborSet (e v), ¬ DongPendantReductionConjectureAt (G.map e) (e v) y := by
  classical
  let G' := G.map e
  have he_adj : ∀ a b, G'.Adj (e a) (e b) ↔ G.Adj a b := by
    intro a b
    simp only [G', map_adj']
    constructor
    · rintro ⟨_, a', b', hab, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]
      exact hab
    · intro hab
      exact ⟨e.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  have he : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := he_adj _ _ }
  have hnb : G'.neighborSet (e v) = e '' G.neighborSet v := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, (he_adj v (e.symm y)).mp ?_, e.apply_symm_apply y⟩
      simpa using hy
    · rintro ⟨x, hx, rfl⟩
      exact (he_adj v x).mpr hx
  have hiso_compl : G.induce ({v}ᶜ : Set V) ≃g G'.induce ({e v}ᶜ : Set W) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun hEq ↦ hx (e.injective hEq)⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, fun hEq ↦ hy (by
        change y = e v
        rw [← e.apply_symm_apply y]
        exact congrArg e hEq)⟩
      left_inv := fun ⟨x, _⟩ ↦ by simp
      right_inv := fun ⟨y, _⟩ ↦ by simp
      map_rel_iff' := by
        rintro ⟨a, _⟩ ⟨b, _⟩
        exact he_adj a b }
  have hiso_del : ∀ x : V,
      G.deleteEdges (G.incidenceSet v \ {s(v, x)}) ≃g
        G'.deleteEdges (G'.incidenceSet (e v) \ {s(e v, e x)}) := fun x ↦
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [deleteEdges_adj, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hab', hnot'⟩
          have hab : G.Adj a b := (he_adj a b).mp hab'
          refine ⟨hab, fun ⟨⟨_, hmem⟩, hpair⟩ ↦ hnot' ⟨⟨hab', ?_⟩, ?_⟩⟩
          · rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp
          · intro hEq
            exact hpair (by
              rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [e.injective ha, e.injective hb]
              · rw [e.injective ha, e.injective hb, Sym2.eq_swap])
        · rintro ⟨hab, hnot⟩
          have hab' : G'.Adj (e a) (e b) := (he_adj a b).mpr hab
          refine ⟨hab', fun ⟨⟨_, hmem⟩, hpair⟩ ↦ hnot ⟨⟨hab, ?_⟩, ?_⟩⟩
          · rcases Sym2.mem_iff.mp hmem with hEq | hEq
            · rw [e.injective hEq]; exact Sym2.mem_iff.mpr (Or.inl rfl)
            · rw [e.injective hEq]; exact Sym2.mem_iff.mpr (Or.inr rfl)
          · intro hEq
            exact hpair (by
              rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, Sym2.eq_swap]) }
  refine ⟨?_, ?_, ?_⟩
  · rwa [hnb, Set.ncard_image_of_injective _ e.injective]
  · rw [dongIsolationConjectureAt_iff] at hc2 ⊢
    have he1 := he.meanColorNumber_eq
    have he2 := (Iso.sumCongr hiso_compl
      (Iso.refl (G := (⊥ : SimpleGraph Unit)))).meanColorNumber_eq
    linarith
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hnb ▸ hy
    have hcx := hc1 x hx
    rw [dongPendantReductionConjectureAt_iff] at hcx ⊢
    rw [← (hiso_del x).meanColorNumber_eq, ← he.meanColorNumber_eq]
    exact hcx

/-- **Infinite family of counterexamples (Abstract)**: for every `N : ℕ`, there exists `n ≥ N`, a
finite simple graph `G` on `Fin n`, and a vertex `v : Fin n` with `d_G(v) ≥ 2` witnessing a
counterexample to both `DongIsolationConjectureAt` and `DongPendantReductionConjectureAt`. -/
theorem infinite_counterexamples_dongConjectures :
    ∀ N : ℕ, ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (v : Fin n),
      2 ≤ (G.neighborSet v).ncard ∧
      ¬ DongIsolationConjectureAt G v ∧
      ∀ x ∈ G.neighborSet v, ¬ DongPendantReductionConjectureAt G v x := by
  intro N
  classical
  let i := max 8 N
  let n := Fintype.card ((Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit))
  have hn : n ≥ N := by
    dsimp [n]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
    omega
  let e : ((Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit)) ≃ Fin n := Fintype.equivFin _
  have hi : 1 ≤ i := by omega
  have hbound : (((1 : ℕ) : ℝ) + 1) ^ 2 + 1 + 2 / ((1 : ℕ) : ℝ) < (i : ℝ) := by
    have hi8 : (8 : ℝ) ≤ i := by exact_mod_cast le_max_left 8 N
    norm_num at hi8 ⊢
    linarith
  have h1 := meanColorNumber_joinCliquePlusVertex_lt_isolate hi (le_refl 1) hbound
  have h2 := counterexample_dongIsolation_is_counterexample_dongPendantReduction
    (joinCliquePlusVertex i 1) (.inl (.inr ())) h1
  obtain ⟨hdeg, hc2, hc1⟩ := dongConjectures_transport e h2.1 h1 h2.2
  exact ⟨n, hn, (joinCliquePlusVertex i 1).map e, e (.inl (.inr ())), hdeg, hc2, hc1⟩

/-- Disproof of Dong's vertex-isolation conjecture (`DongIsolationConjecture`). -/
theorem not_dongIsolationConjecture : ¬ DongIsolationConjecture := by
  intro hconj
  obtain ⟨_, _, G, v, _, hnot, _⟩ := infinite_counterexamples_dongConjectures 0
  exact hnot (hconj G v)

/-- Disproof of Dong's all-but-one-edge-deletion conjecture
(`DongPendantReductionConjecture`). -/
theorem not_dongPendantReductionConjecture : ¬ DongPendantReductionConjecture := by
  intro hconj
  obtain ⟨_, _, G, v, hdeg, _, hnot⟩ := infinite_counterexamples_dongConjectures 0
  have hne : (G.neighborSet v).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨x, hx⟩ := hne
  exact hnot x hx (hconj G v (by omega) x hx)

end Example27

section Remark28

/-- Exact chromatic number of $(K_i + v) \vee (K_j + u)$ for `1 ≤ i` and `1 ≤ j`:
$\chi((K_i + v) \vee (K_j + u)) = i + j$. -/
theorem chromaticNumber_joinCliquePlusVertex {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (joinCliquePlusVertex i j).chromaticNumber = ((i + j : ℕ) : ℕ∞) := by
  rw [joinCliquePlusVertex_def, chromaticNumber_join, chromaticNumber_sum, chromaticNumber_sum,
    chromaticNumber_top, chromaticNumber_top, chromaticNumber_bot, Fintype.card_fin,
    Fintype.card_fin]
  have hi_le : (1 : ℕ∞) ≤ i := Nat.cast_le.mpr hi
  have hj_le : (1 : ℕ∞) ≤ j := Nat.cast_le.mpr hj
  rw [max_eq_left hi_le, max_eq_left hj_le, Nat.cast_add]

/-- For every $k \ge 4$, there exists a finite simple graph `G₁` on `k + 2` vertices and an edge
`G₁.Adj u v` such that $\chi(G_1) = k$ and $\mu(G_1) < \mu(G_1 - uv)$, giving Bartels–Welsh
spanning-subgraph counterexamples of every chromatic number at least `4`. -/
theorem exists_bartelsWelsh_counterexample_chromaticNumber_eq {k : ℕ} (hk : 4 ≤ k) :
    ∃ (G₁ : SimpleGraph (Fin (k + 2))) (u v : Fin (k + 2)),
      G₁.Adj u v ∧
      G₁.chromaticNumber = (k : ℕ∞) ∧
      G₁.meanColorNumber < (G₁.deleteEdges {s(u, v)}).meanColorNumber := by
  classical
  let i := k - 1
  have hi1 : 1 ≤ i := by omega
  have hik : i + 1 = k := by omega
  have hcard : Fintype.card ((Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit)) = k + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
    omega
  let e : ((Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit)) ≃ Fin (k + 2) :=
    Fintype.equivOfCardEq (by simp [hcard])
  let H := joinCliquePlusVertex i 1
  let G₁ := H.map e
  let u₀ : (Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit) := .inr (.inr ())
  let v₀ : (Fin i ⊕ Unit) ⊕ (Fin 1 ⊕ Unit) := .inl (.inr ())
  have he_adj : ∀ a b, G₁.Adj (e a) (e b) ↔ H.Adj a b := by
    intro a b
    simp only [G₁, map_adj']
    constructor
    · rintro ⟨_, a', b', hab, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]
      exact hab
    · intro hab
      exact ⟨e.injective.ne hab.ne, a, b, hab, rfl, rfl⟩
  have he : H ≃g G₁ :=
    { toEquiv := e
      map_rel_iff' := he_adj _ _ }
  have hext := joinCliquePlusVertex_isCliqueTwoExtension hi1 (le_refl 1)
  have hbound : (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) / (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) <
      (i : ℝ) := by
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
    norm_num
    linarith
  have hlt := meanColorNumber_lt_deleteEdge_of_isCliqueTwoExtension hext (by omega) hbound
  have hiso_del :
      H.deleteEdges {s(u₀, v₀)} ≃g G₁.deleteEdges {s(e u₀, e v₀)} :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun ⟨hab', hne'⟩ ↦ ⟨(he_adj a b).mp hab', fun hEq ↦ hne' ?_⟩,
          fun ⟨hab, hne⟩ ↦ ⟨(he_adj a b).mpr hab, fun hEq ↦ hne ?_⟩⟩
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
        · rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [e.injective ha, e.injective hb]
          · rw [e.injective ha, e.injective hb, Sym2.eq_swap] }
  have hchi : G₁.chromaticNumber = (k : ℕ∞) := by
    rw [← chromaticNumber_congr he, chromaticNumber_joinCliquePlusVertex hi1 (le_refl 1), hik]
  have hlt' : G₁.meanColorNumber < (G₁.deleteEdges {s(e u₀, e v₀)}).meanColorNumber := by
    rwa [← he.meanColorNumber_eq, ← hiso_del.meanColorNumber_eq]
  exact ⟨G₁, e u₀, e v₀, (he_adj u₀ v₀).mpr hext.2.1, hchi, hlt'⟩

end Remark28

end Papers.arxiv_2405_01890
