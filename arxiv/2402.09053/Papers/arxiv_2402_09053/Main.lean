module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Cartesian products of two
   $CR$ sets", arXiv:2402.09053, https://arxiv.org/abs/2402.09053v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09053.Defs

import Papers.arxiv_2402_09053.Intersection
import Papers.arxiv_2402_09053.WordSet
import Mathlib.Algebra.Free

/-!
# Cartesian Products of Two $CR$ Sets

This module formalizes Theorem 1.3 of Sayan Goswami's article *"Cartesian products
of two $CR$ sets"* (`arXiv:2402.09053`), proving that the Cartesian product $A \times B$ of two
combinatorially rich ($CR$) sets in arbitrary semigroups $S$ and $T$ is a $CR$-set in $S \times T$,
and instantiating the theorem on a concrete pair of infinite semigroups (the non-commutative free
semigroup on `Bool` and `Multiplicative ℕ+`). All proofs rely only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isCRSet_prod`: main theorem showing that if $A \subseteq S$ and $B \subseteq T$ are $CR$-sets
  in semigroups $S$ and $T$, then $A \times B$ is a $CR$-set in $S \times T$.
- `exists_nontrivial_semigroup_prod_isCRSet`: non-vacuity witness exhibiting two infinite
  semigroups $S, T$ (with $S$ non-commutative) and proper nonempty $CR$-sets $A \subsetneq S$,
  $B \subsetneq T$ whose product $A \times B$ is a $CR$-set.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09053`), Section 1: `isCRSet_prod` (combining
`exists_iprStar_inter` from
`Papers.arxiv_2402_09053.Intersection` and `thetaSet_isIPrStar_crRadius` from
`Papers.arxiv_2402_09053.WordSet`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_09053

/-- **Main Theorem (Goswami)**: If $S$ and $T$ are semigroups, $A \subseteq S$ is a $CR$-set,
and $B \subseteq T$ is a $CR$-set, then $A \times B$ is a $CR$-set in $S \times T$. -/
theorem isCRSet_prod {S T : Type*} [Semigroup S] [Semigroup T]
    {A : Set S} {B : Set T} (hA : A.IsCRSet) (hB : B.IsCRSet) :
    (A ×ˢ B).IsCRSet := by
  classical
  rw [Set.isCRSet_iff]
  intro k
  rw [Set.isKCRSet_iff]
  let u : ℕ+ := crRadius hA k
  let v : ℕ+ := crRadius hB k
  obtain ⟨l, hl⟩ := exists_iprStar_inter u v
  refine ⟨l, fun F hF hcard ↦ ?_⟩
  let F₀ : Semigroup.NonemptyFinset (ℕ+ → S × T) := Semigroup.NonemptyFinset.mk' F hF
  let F₁ : Semigroup.NonemptyFinset (ℕ+ → S) := F₀.image (fun f n ↦ (f n).1)
  let F₂ : Semigroup.NonemptyFinset (ℕ+ → T) := F₀.image (fun f n ↦ (f n).2)
  have hcard₁ : F₁.card ≤ k :=
    Subtype.coe_le_coe.mp (Finset.card_image_le.trans hcard)
  have hcard₂ : F₂.card ≤ k :=
    Subtype.coe_le_coe.mp (Finset.card_image_le.trans hcard)
  have hΘ₁ : IsIPrStar u (thetaSet A F₁) := thetaSet_isIPrStar_crRadius hA hcard₁
  have hΘ₂ : IsIPrStar v (thetaSet B F₂) := thetaSet_isIPrStar_crRadius hB hcard₂
  have hΘ₁₂ : IsIPrStar l (thetaSet A F₁ ∩ thetaSet B F₂) := hl _ _ hΘ₁ hΘ₂
  let H : Fin l → Semigroup.NonemptyFinset ℕ+ :=
    fun i ↦ Semigroup.NonemptyFinset.singleton ⟨i.1 + 1, Nat.succ_pos i.1⟩
  have hH_ip : IsIPrSet l (finiteUnionsFin H) := by
    rw [isIPrSet_iff]
    refine ⟨H, fun i hi ↦ ?_, rfl⟩
    let x : ℕ+ := ⟨i.1 + 1, Nat.succ_pos i.1⟩
    let y : ℕ+ := ⟨i.1 + 1 + 1, Nat.succ_pos (i.1 + 1)⟩
    change (Semigroup.NonemptyFinset.singleton x).max' <
      (Semigroup.NonemptyFinset.singleton y).min'
    rw [Semigroup.NonemptyFinset.max'_singleton, Semigroup.NonemptyFinset.min'_singleton]
    exact (PNat.coe_lt_coe x y).mp (Nat.lt_succ_self (i.1 + 1))
  obtain ⟨L, ⟨hL₁, hL₂⟩, hLH⟩ := (isIPrStar_iff.mp hΘ₁₂) hH_ip
  let t : Semigroup.IncreasingTuple L.card := L.toIncreasingTuple
  have ht_le : ∀ j : Fin (L.card : ℕ), t j ≤ l := by
    intro j
    have hmemL : t j ∈ L :=
      Eq.subst (motive := fun S : Semigroup.NonemptyFinset ℕ+ ↦ t j ∈ S)
        L.toNonemptyFinset_toIncreasingTuple
        ((Semigroup.IncreasingTuple.mem_toNonemptyFinset L.toIncreasingTuple).mpr ⟨j, rfl⟩)
    obtain ⟨K, hKL⟩ := mem_finiteUnionsFin_iff.mp hLH
    obtain ⟨i, _, hi⟩ := (hKL (t j)).mp hmemL
    have hi_eq : t j = ⟨i.1 + 1, Nat.succ_pos i.1⟩ :=
      Semigroup.NonemptyFinset.mem_singleton.mp hi
    rw [hi_eq]
    exact (PNat.coe_le_coe _ _).mp i.2
  obtain ⟨a, ha⟩ := mem_thetaSet_iff.mp hL₁
  obtain ⟨b, hb⟩ := mem_thetaSet_iff.mp hL₂
  let c : Fin ((L.card : ℕ) + 1) → S × T := fun j ↦ (a j, b j)
  refine ⟨L.card, c, t, t.strictMono, ht_le, fun f hf ↦ ?_⟩
  rw [Set.mem_prod, Semigroup.fst_combWord, Semigroup.snd_combWord]
  exact ⟨ha _ (Semigroup.NonemptyFinset.mem_image.mpr ⟨f, hf, rfl⟩),
    hb _ (Semigroup.NonemptyFinset.mem_image.mpr ⟨f, hf, rfl⟩)⟩

/-- Concrete non-vacuity witness: there exist infinite semigroups $S$ and $T$ (with $S$
non-commutative) and proper nonempty $CR$-sets $A \subsetneq S$ and $B \subsetneq T$ such that
$A \times B$ is a $CR$-set in $S \times T$. -/
theorem exists_nontrivial_semigroup_prod_isCRSet :
    ∃ (S : Type) (T : Type) (_ : Semigroup S) (_ : Semigroup T)
      (A : Set S) (B : Set T),
      Infinite S ∧ Infinite T ∧ (∃ x y : S, x * y ≠ y * x) ∧
      A.Nonempty ∧ A ≠ Set.univ ∧ B.Nonempty ∧ B ≠ Set.univ ∧
      A.IsCRSet ∧ B.IsCRSet ∧ (A ×ˢ B).IsCRSet := by
  let S := FreeSemigroup Bool
  let T := Multiplicative ℕ+
  let A : Set S := {w : S | w.head = true ∨ true ∈ w.tail}
  let B : Set T := Multiplicative.toAdd ⁻¹' {n : ℕ+ | Even (n : ℕ)}
  have hS_inf : Infinite S := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨true, List.replicate n true⟩ : S)) ?_
    intro n₁ n₂ h
    have hlen := congrArg FreeSemigroup.length h
    simpa [FreeSemigroup.length] using hlen
  have hT_inf : Infinite T := by
    refine Infinite.of_injective (fun n : ℕ ↦ Multiplicative.ofAdd ⟨n + 1, Nat.succ_pos n⟩) ?_
    intro n₁ n₂ h
    have hval := congrArg PNat.val (Multiplicative.ofAdd.injective h)
    dsimp at hval
    omega
  have hS_noncomm : ∃ x y : S, x * y ≠ y * x := by
    refine ⟨FreeSemigroup.of true, FreeSemigroup.of false, fun h ↦ ?_⟩
    have hhead := congrArg FreeSemigroup.head h
    simp [FreeSemigroup.of] at hhead
  have hA_ne : A.Nonempty := ⟨FreeSemigroup.of true, Or.inl rfl⟩
  have hA_univ : A ≠ Set.univ := by
    intro h
    have hmem : FreeSemigroup.of false ∈ A := h ▸ Set.mem_univ (FreeSemigroup.of false)
    change (FreeSemigroup.of false).head = true ∨ true ∈ (FreeSemigroup.of false).tail at hmem
    simp [FreeSemigroup.of] at hmem
  have hB_ne : B.Nonempty := ⟨Multiplicative.ofAdd 2, by simp [B]⟩
  have hB_univ : B ≠ Set.univ := by
    intro h
    apply Set.even_pnat_ne_univ
    ext n
    refine ⟨fun _ ↦ Set.mem_univ n, fun _ ↦ ?_⟩
    have hmem : Multiplicative.ofAdd n ∈ B := h ▸ Set.mem_univ (Multiplicative.ofAdd n)
    change Even (n : ℕ) at hmem
    exact hmem
  have hA_ideal : Semigroup.IsTwoSidedIdeal A := by
    rw [Semigroup.isTwoSidedIdeal_iff]
    refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
    · change (s * x).head = true ∨ true ∈ (s * x).tail
      rw [FreeSemigroup.head_mul, FreeSemigroup.tail_mul]
      rcases hx with hx | hx
      · exact Or.inr (List.mem_append_right s.tail (hx.symm ▸ List.mem_cons_self))
      · exact Or.inr (List.mem_append_right s.tail (List.mem_cons_of_mem x.head hx))
    · change (x * s).head = true ∨ true ∈ (x * s).tail
      rw [FreeSemigroup.head_mul, FreeSemigroup.tail_mul]
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_append_left _ hx)
  have hA_cr : A.IsCRSet := hA_ideal.isCRSet hA_ne
  have hB_cr : B.IsCRSet := Set.isCRSet_multiplicative_iff_isAddCRSet.mpr Set.isAddCRSet_even_pnat
  exact ⟨S, T, inferInstance, inferInstance, A, B, hS_inf, hT_inf, hS_noncomm,
    hA_ne, hA_univ, hB_ne, hB_univ, hA_cr, hB_cr, isCRSet_prod hA_cr hB_cr⟩

end Papers.arxiv_2402_09053
