module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Polynomial
   sumset structures on $\mathbb{N}$: an ultrafilter proof", arXiv:2404.08724,
   https://arxiv.org/abs/2404.08724. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2404_08724.StoneCechExtension

import Mathlib.Data.Finset.Basic

/-!
# Ultrafilter Proof and Sharp Characterization of Monochromatic Function Sumsets

Formalizes Section 2 of `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12), proving the paper's ultrafilter pushforward claim under the missing finite-to-one (or
injective-slice) hypothesis, the inductive construction of distinct-valued sumset sequences from
$A \in \tilde{f}(p) + \tilde{f}(p)$, the repaired forms of Theorem `\ref{2}` (under finite-to-one
and under infinite-image hypotheses), and the sharp necessary-and-sufficient characterization on
both $\mathbb{N}^+$ (`posNat`) and $\mathbb{N}$ (`natSet`).

## Main declarations

- `Papers.arxiv_2404_08724.IsPartitionRegularImageSumset`: partition regularity of
  `f '' B + f '' C` over finite partitions of `S : Set ℤ`, with equivalence to arbitrary finite
  colorings (`isPartitionRegularImageSumset_iff_coloring`).
- `Papers.arxiv_2404_08724.isNonprincipal_map_of_finiteToOne`,
  `Papers.arxiv_2404_08724.isNonprincipal_map_of_injOn`,
  `Papers.arxiv_2404_08724.target_mem_map_of_sdiff_finite`,
  `Papers.arxiv_2404_08724.exists_nonprincipal_map_mem_of_image_inter_infinite`: repaired
  Section 2 pushforward claims.
- `Papers.arxiv_2404_08724.exists_injective_seqs_add_mem_of_mem_ultraAdd`,
  `Papers.arxiv_2404_08724.exists_infinite_image_sumset_mem_of_image_inter_infinite`:
  inductive ultrafilter construction yielding infinite sets `B, C` and infinite images
  `f '' B, f '' C`.
- `Papers.arxiv_2404_08724.theorem2_of_finiteToOne_of_sdiff_finite`,
  `Papers.arxiv_2404_08724.theorem2_of_image_infinite_of_sdiff_finite`,
  `Papers.arxiv_2404_08724.isPartitionRegularImageSumset_posNat_iff`,
  `Papers.arxiv_2404_08724.isPartitionRegularImageSumset_natSet_iff`: repaired forms and
  sharp characterization of Theorem `\ref{2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12), Section 1 (`\label{2}`, lines 90--92) and Section 2 (lines 114--134).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2404_08724/Counterexamples.lean`:
1. Literal Theorem `\ref{2}` requires an additional hypothesis ruling out functions taking values
   outside $\mathbb{N}$ cofinitely often (sharply, `{n ∈ S | f n ∈ S}.Infinite`, or
   `(f '' S).Infinite` alongside `(f '' S \ S).Finite`).
2. Section 2's intermediate claim that $\tilde{f}(p)$ is nonprincipal for every nonprincipal
   $p \in \beta\mathbb{N}$ requires $f|_S$ to be finite-to-one (or restricting $p$ to an
   injective slice $S_0 \subseteq S$), and the inductive choice of $\langle x_n \rangle$,
   $\langle y_n \rangle$ requires explicitly avoiding previously chosen image values to ensure
   infiniteness of $B$ and $C$.
-/

public section

namespace Papers.arxiv_2404_08724

open Filter Set
open scoped Pointwise

section Predicate

/-- A function `f : ℤ → ℤ` is *partition regular for image sumsets on `S`* if for every finite
partition `S = ⋃ i : Fin r, P i` with `P i ⊆ S`, there exist a cell `i : Fin r` and infinite
subsets `B, C ⊆ S` such that `f '' B + f '' C ⊆ P i`. -/
@[expose] def IsPartitionRegularImageSumset (S : Set ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ (r : ℕ) (P : Fin r → Set ℤ), (∀ i, P i ⊆ S) → S = ⋃ i, P i →
    ∃ i : Fin r, ∃ B C : Set ℤ,
      B ⊆ S ∧ C ⊆ S ∧ B.Infinite ∧ C.Infinite ∧ f '' B + f '' C ⊆ P i

/-- Definitional equality for `IsPartitionRegularImageSumset`. -/
lemma isPartitionRegularImageSumset_def (S : Set ℤ) (f : ℤ → ℤ) :
    IsPartitionRegularImageSumset S f =
      (∀ (r : ℕ) (P : Fin r → Set ℤ), (∀ i, P i ⊆ S) → S = ⋃ i, P i →
        ∃ i : Fin r, ∃ B C : Set ℤ,
          B ⊆ S ∧ C ⊆ S ∧ B.Infinite ∧ C.Infinite ∧ f '' B + f '' C ⊆ P i) :=
  rfl

/-- Characterization of `IsPartitionRegularImageSumset`. -/
@[simp, grind =]
lemma isPartitionRegularImageSumset_iff {S : Set ℤ} {f : ℤ → ℤ} :
    IsPartitionRegularImageSumset S f ↔
      ∀ (r : ℕ) (P : Fin r → Set ℤ), (∀ i, P i ⊆ S) → S = ⋃ i, P i →
        ∃ i : Fin r, ∃ B C : Set ℤ,
          B ⊆ S ∧ C ⊆ S ∧ B.Infinite ∧ C.Infinite ∧ f '' B + f '' C ⊆ P i :=
  Iff.rfl

/-- Partition regularity of image sumsets is equivalent to monochromaticity for arbitrary finite
colorings `c : ℤ → κ` (`κ : Type`, `[Finite κ]`). -/
theorem isPartitionRegularImageSumset_iff_coloring {S : Set ℤ} {f : ℤ → ℤ} :
    IsPartitionRegularImageSumset S f ↔
      ∀ (κ : Type) [Finite κ] (c : ℤ → κ),
        ∃ col : κ, ∃ B C : Set ℤ,
          B ⊆ S ∧ C ⊆ S ∧ B.Infinite ∧ C.Infinite ∧
            f '' B + f '' C ⊆ S ∩ {z : ℤ | c z = col} := by
  constructor
  · intro h κ _ c
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    let P : Fin r → Set ℤ := fun i ↦ S ∩ {z : ℤ | e (c z) = i}
    have hPsub : ∀ i, P i ⊆ S := fun _ ↦ Set.inter_subset_left
    have hPeq : S = ⋃ i, P i := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, P]
      exact ⟨fun hz ↦ ⟨e (c z), hz, rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    obtain ⟨i, B, C, hBS, hCS, hBinf, hCinf, hsum⟩ := h r P hPsub hPeq
    refine ⟨e.symm i, B, C, hBS, hCS, hBinf, hCinf, ?_⟩
    intro z hz
    rcases hsum hz with ⟨hzS, hze⟩
    exact ⟨hzS, by simpa using congrArg e.symm hze⟩
  · intro h r P _ hPeq
    classical
    by_cases hS : S.Nonempty
    · have hr : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        obtain ⟨x, hx⟩ := hS
        rw [hPeq] at hx
        simp at hx
      let c : ℤ → Fin r := fun z ↦
        if hz : z ∈ S then Classical.choose (Set.mem_iUnion.mp (hPeq ▸ hz)) else ⟨0, hr⟩
      obtain ⟨col, B, C, hBS, hCS, hBinf, hCinf, hsum⟩ := h (Fin r) c
      refine ⟨col, B, C, hBS, hCS, hBinf, hCinf, ?_⟩
      intro z hz
      rcases hsum hz with ⟨hzS, hzc⟩
      have hspec : z ∈ P (Classical.choose (Set.mem_iUnion.mp (hPeq ▸ hzS))) :=
        Classical.choose_spec (Set.mem_iUnion.mp (hPeq ▸ hzS))
      have heq : Classical.choose (Set.mem_iUnion.mp (hPeq ▸ hzS)) = col := by
        simpa [c, hzS] using hzc
      exact heq ▸ hspec
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      obtain ⟨_, B, _, hBsub, _, hBinf, _⟩ := h (Fin 1) (fun _ ↦ 0)
      obtain ⟨b, hb⟩ := hBinf.nonempty
      exact False.elim (Set.notMem_empty b (hBsub hb))

end Predicate

section PushforwardClaims

/-- If `S ∈ p`, `p` is nonprincipal, and `f` is finite-to-one on `S`, then `p.map f` is
nonprincipal. -/
theorem isNonprincipal_map_of_finiteToOne {α β : Type*} {f : α → β} {p : Ultrafilter α}
    {S : Set α} (hp : IsNonprincipal p) (hSp : S ∈ p)
    (hfto : ∀ z : β, (S ∩ f ⁻¹' {z}).Finite) :
    IsNonprincipal (p.map f) := by
  rw [isNonprincipal_iff_forall_ne_pure]
  intro z hz
  have hzmem : ({z} : Set β) ∈ p.map f := by
    rw [hz]
    exact Ultrafilter.mem_pure.mpr rfl
  rw [Ultrafilter.mem_map] at hzmem
  exact hp.notMem_of_finite (hfto z) (Filter.inter_mem hSp hzmem)

/-- If `S ∈ p`, `p` is nonprincipal, and `f` is injective on `S`, then `p.map f` is
nonprincipal. -/
theorem isNonprincipal_map_of_injOn {α β : Type*} {f : α → β} {p : Ultrafilter α}
    {S : Set α} (hp : IsNonprincipal p) (hSp : S ∈ p) (hinj : Set.InjOn f S) :
    IsNonprincipal (p.map f) := by
  refine isNonprincipal_map_of_finiteToOne hp hSp fun z ↦ ?_
  refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ hinj hx₁.1 hx₂.1 ?_
  have h1 : f x₁ = z := hx₁.2
  have h2 : f x₂ = z := hx₂.2
  exact h1.trans h2.symm

/-- Section 2 target-membership lemma: if `S ∈ p`, `p.map f` is nonprincipal, and
`f '' S \ T` is finite, then `T ∈ p.map f`. -/
theorem target_mem_map_of_sdiff_finite {α β : Type*} {f : α → β} {p : Ultrafilter α}
    {S : Set α} {T : Set β} (hSp : S ∈ p) (hnp : IsNonprincipal (p.map f))
    (hfin : (f '' S \ T).Finite) : T ∈ p.map f := by
  have himg : f '' S ∈ p.map f := by
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset hSp (Set.subset_preimage_image f S)
  have hsplit : f '' S = (f '' S \ T) ∪ (f '' S ∩ T) := by
    ext y
    constructor
    · intro hy
      by_cases hyT : y ∈ T
      · exact Or.inr ⟨hy, hyT⟩
      · exact Or.inl ⟨hy, hyT⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  rw [hsplit, Ultrafilter.union_mem_iff] at himg
  rcases himg with hbad | hgood
  · exact False.elim (hnp.notMem_of_finite hfin hbad)
  · exact Filter.mem_of_superset hgood Set.inter_subset_right

/-- Whenever `f '' S ∩ T` is infinite, there exists an infinite slice `S₀ ⊆ S` on which `f` is
injective and `f '' S₀ ⊆ T`, and hence a nonprincipal ultrafilter `p` with `S₀ ∈ p`,
`IsNonprincipal (p.map f)`, `f '' S₀ ∈ p.map f`, and `T ∈ p.map f`. -/
theorem exists_nonprincipal_map_mem_of_image_inter_infinite {α β : Type*} (f : α → β)
    {S : Set α} {T : Set β} (hinf : (f '' S ∩ T).Infinite) :
    ∃ S₀ ⊆ S, S₀.Infinite ∧ Set.InjOn f S₀ ∧ f '' S₀ ⊆ T ∧
      ∃ p : Ultrafilter α, IsNonprincipal p ∧ S₀ ∈ p ∧
        IsNonprincipal (p.map f) ∧ f '' S₀ ∈ p.map f ∧ T ∈ p.map f := by
  classical
  let g : (f '' S ∩ T : Set β) → α := fun y ↦ Classical.choose y.2.1
  have hg_mem : ∀ y : (f '' S ∩ T : Set β), g y ∈ S := fun y ↦
    (Classical.choose_spec y.2.1).1
  have hg_eq : ∀ y : (f '' S ∩ T : Set β), f (g y) = y.1 := fun y ↦
    (Classical.choose_spec y.2.1).2
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦ Subtype.ext <| by
    calc (y₁ : β) = f (g y₁) := (hg_eq y₁).symm
      _ = f (g y₂) := congrArg f h
      _ = (y₂ : β) := hg_eq y₂
  let S₀ : Set α := Set.range g
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨y, rfl⟩
    exact hg_mem y
  have _ : Infinite (f '' S ∩ T : Set β) := Set.infinite_coe_iff.mpr hinf
  have hS₀_inf : S₀.Infinite := Set.infinite_range_of_injective hg_inj
  have hS₀_inj : Set.InjOn f S₀ := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hfeq
    have hy : y₁ = y₂ := Subtype.ext <| by
      calc (y₁ : β) = f (g y₁) := (hg_eq y₁).symm
        _ = f (g y₂) := hfeq
        _ = (y₂ : β) := hg_eq y₂
    rw [hy]
  have hS₀_img : f '' S₀ ⊆ T := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [hg_eq y]
    exact y.2.2
  obtain ⟨p, hp_np, hp_S₀⟩ := exists_nonprincipal_mem_of_infinite hS₀_inf
  have hmap_np : IsNonprincipal (p.map f) := isNonprincipal_map_of_injOn hp_np hp_S₀ hS₀_inj
  have hmap_img : f '' S₀ ∈ p.map f := by
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset hp_S₀ (Set.subset_preimage_image f S₀)
  have hmap_T : T ∈ p.map f := Filter.mem_of_superset hmap_img hS₀_img
  exact ⟨S₀, hS₀_sub, hS₀_inf, hS₀_inj, hS₀_img, p, hp_np, hp_S₀, hmap_np, hmap_img, hmap_T⟩

end PushforwardClaims

section InductiveConstruction

private def IsGoodPairPrefix (q : Ultrafilter ℤ) (U A : Set ℤ) (n : ℕ)
    (u v : ℕ → ℤ) : Prop :=
  (∀ i < n, u i ∈ U ∧ {y : ℤ | u i + y ∈ A} ∈ q) ∧
  (∀ j < n, v j ∈ U ∧ {y : ℤ | v j + y ∈ A} ∈ q) ∧
  (∀ i < n, ∀ j < n, i ≠ j → u i ≠ u j) ∧
  (∀ i < n, ∀ j < n, i ≠ j → v i ≠ v j) ∧
  (∀ i < n, ∀ j < n, u i + v j ∈ A)

private lemma exists_step_goodPairPrefix {q : Ultrafilter ℤ} (hq : IsNonprincipal q)
    {U A : Set ℤ} (hU : U ∈ q) (hA : A ∈ Ultrafilter.ultraAdd q q)
    {n : ℕ} {u v : ℕ → ℤ} (hgood : IsGoodPairPrefix q U A n u v) :
    ∃ uNew vNew : ℤ,
      IsGoodPairPrefix q U A (n + 1)
        (Function.update u n uNew) (Function.update v n vNew) := by
  classical
  rcases hgood with ⟨hu_mem, hv_mem, hu_inj, hv_inj, hsum⟩
  have hD : {r : ℤ | {y : ℤ | r + y ∈ A} ∈ q} ∈ q := Ultrafilter.mem_ultraAdd.mp hA
  have hEu : (⋂ i ∈ Finset.range n, {y : ℤ | u i + y ∈ A}) ∈ q :=
    (Filter.biInter_finset_mem (Finset.range n)).mpr fun i hi ↦
      (hu_mem i (Finset.mem_range.mp hi)).2
  have hEv : (((Finset.range n).image v : Finset ℤ) : Set ℤ)ᶜ ∈ q :=
    hq.compl_mem_of_finite (Finset.finite_toSet _)
  have hEmem := Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU hD) hEu) hEv
  obtain ⟨vNew, ⟨⟨⟨hvU, hvD⟩, hvI⟩, hvF⟩⟩ := Ultrafilter.nonempty_of_mem hEmem
  have hv_u : ∀ i < n, u i + vNew ∈ A := fun i hi ↦
    Set.mem_iInter₂.mp hvI i (Finset.mem_range.mpr hi)
  have hv_fresh : ∀ j < n, v j ≠ vNew := fun j hj hEq ↦
    hvF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hEq⟩))
  have hFv : (⋂ j ∈ Finset.range n, {y : ℤ | v j + y ∈ A}) ∈ q :=
    (Filter.biInter_finset_mem (Finset.range n)).mpr fun j hj ↦
      (hv_mem j (Finset.mem_range.mp hj)).2
  have hFu : (((Finset.range n).image u : Finset ℤ) : Set ℤ)ᶜ ∈ q :=
    hq.compl_mem_of_finite (Finset.finite_toSet _)
  have hFmem :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU hD) hvD) hFv) hFu
  obtain ⟨uNew, ⟨⟨⟨⟨huU, huD⟩, hu_vNew⟩, huI⟩, huF⟩⟩ := Ultrafilter.nonempty_of_mem hFmem
  have hu_v : ∀ j < n, uNew + v j ∈ A := fun j hj ↦ by
    have hmem : v j + uNew ∈ A := Set.mem_iInter₂.mp huI j (Finset.mem_range.mpr hj)
    rwa [add_comm] at hmem
  have hu_vNew' : uNew + vNew ∈ A := by
    have hmem : vNew + uNew ∈ A := hu_vNew
    rwa [add_comm] at hmem
  have hu_fresh : ∀ i < n, u i ≠ uNew := fun i hi hEq ↦
    huF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hEq⟩))
  refine ⟨uNew, vNew, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [Function.update_of_ne hi'.ne]
      exact hu_mem i hi'
    · rw [Function.update_self]
      exact ⟨huU, huD⟩
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hj'.ne]
      exact hv_mem j hj'
    · rw [Function.update_self]
      exact ⟨hvU, hvD⟩
  · intro i hi j hj hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hj'.ne]
      exact hu_inj i hi' j hj' hij
    · rw [Function.update_of_ne hi'.ne, Function.update_self]
      exact hu_fresh i hi'
    · rw [Function.update_self, Function.update_of_ne hj'.ne]
      exact (hu_fresh j hj').symm
    · exact False.elim (hij rfl)
  · intro i hi j hj hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hj'.ne]
      exact hv_inj i hi' j hj' hij
    · rw [Function.update_of_ne hi'.ne, Function.update_self]
      exact hv_fresh i hi'
    · rw [Function.update_self, Function.update_of_ne hj'.ne]
      exact (hv_fresh j hj').symm
    · exact False.elim (hij rfl)
  · intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hj'.ne]
      exact hsum i hi' j hj'
    · rw [Function.update_of_ne hi'.ne, Function.update_self]
      exact hv_u i hi'
    · rw [Function.update_self, Function.update_of_ne hj'.ne]
      exact hu_v j hj'
    · rw [Function.update_self, Function.update_self]
      exact hu_vNew'

private noncomputable def buildPairPrefixes {q : Ultrafilter ℤ} (hq : IsNonprincipal q)
    {U A : Set ℤ} (hU : U ∈ q) (hA : A ∈ Ultrafilter.ultraAdd q q) :
    ∀ n : ℕ, {uv : (ℕ → ℤ) × (ℕ → ℤ) // IsGoodPairPrefix q U A n uv.1 uv.2}
  | 0 =>
      ⟨(fun _ ↦ 0, fun _ ↦ 0),
        ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
         fun _ h ↦ absurd h (Nat.not_lt_zero _),
         fun _ h ↦ absurd h (Nat.not_lt_zero _),
         fun _ h ↦ absurd h (Nat.not_lt_zero _),
         fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1 =>
      let prev := buildPairPrefixes hq hU hA n
      let ex := exists_step_goodPairPrefix hq hU hA prev.2
      let uNew := Classical.choose ex
      let exv := Classical.choose_spec ex
      let vNew := Classical.choose exv
      ⟨(Function.update prev.1.1 n uNew, Function.update prev.1.2 n vNew),
        Classical.choose_spec exv⟩

private lemma buildPairPrefixes_fst_stable {q : Ultrafilter ℤ} (hq : IsNonprincipal q)
    {U A : Set ℤ} (hU : U ∈ q) (hA : A ∈ Ultrafilter.ultraAdd q q)
    {k n m : ℕ} (hkn : k < n) (hnm : n ≤ m) :
    (buildPairPrefixes hq hU hA m).1.1 k = (buildPairPrefixes hq hU hA n).1.1 k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hm : n ≤ m := Nat.le_of_lt_succ hlt
      have hkm : k ≠ m := by omega
      change Function.update (buildPairPrefixes hq hU hA m).1.1 m _ k = _
      rw [Function.update_of_ne hkm]
      exact ih hm

private lemma buildPairPrefixes_snd_stable {q : Ultrafilter ℤ} (hq : IsNonprincipal q)
    {U A : Set ℤ} (hU : U ∈ q) (hA : A ∈ Ultrafilter.ultraAdd q q)
    {k n m : ℕ} (hkn : k < n) (hnm : n ≤ m) :
    (buildPairPrefixes hq hU hA m).1.2 k = (buildPairPrefixes hq hU hA n).1.2 k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hm : n ≤ m := Nat.le_of_lt_succ hlt
      have hkm : k ≠ m := by omega
      change Function.update (buildPairPrefixes hq hU hA m).1.2 m _ k = _
      rw [Function.update_of_ne hkm]
      exact ih hm

/-- **Section 2 inductive construction**: given a nonprincipal ultrafilter `q` on `ℤ`, a set
`U ∈ q`, and `A ∈ Ultrafilter.ultraAdd q q`, there exist injective sequences `u, v : ℕ → ℤ`
taking values in `U` such that `u i + v j ∈ A` for all `i, j : ℕ`. -/
theorem exists_injective_seqs_add_mem_of_mem_ultraAdd {q : Ultrafilter ℤ} (hq : IsNonprincipal q)
    {U A : Set ℤ} (hU : U ∈ q) (hA : A ∈ Ultrafilter.ultraAdd q q) :
    ∃ u v : ℕ → ℤ,
      Function.Injective u ∧ Function.Injective v ∧
      Set.range u ⊆ U ∧ Set.range v ⊆ U ∧
      Set.range u + Set.range v ⊆ A := by
  let P := buildPairPrefixes hq hU hA
  let u : ℕ → ℤ := fun n ↦ (P (n + 1)).1.1 n
  let v : ℕ → ℤ := fun n ↦ (P (n + 1)).1.2 n
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    let N : ℕ := max i j + 1
    have hiN : i < N := Nat.lt_succ_of_le (le_max_left i j)
    have hjN : j < N := Nat.lt_succ_of_le (le_max_right i j)
    have hui : (P N).1.1 i = u i :=
      buildPairPrefixes_fst_stable hq hU hA (Nat.lt_succ_self i)
        (Nat.add_le_add_right (le_max_left i j) 1)
    have huj : (P N).1.1 j = u j :=
      buildPairPrefixes_fst_stable hq hU hA (Nat.lt_succ_self j)
        (Nat.add_le_add_right (le_max_right i j) 1)
    exact (P N).2.2.2.1 i hiN j hjN hne (by rw [hui, huj, hij])
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    by_contra hne
    let N : ℕ := max i j + 1
    have hiN : i < N := Nat.lt_succ_of_le (le_max_left i j)
    have hjN : j < N := Nat.lt_succ_of_le (le_max_right i j)
    have hvi : (P N).1.2 i = v i :=
      buildPairPrefixes_snd_stable hq hU hA (Nat.lt_succ_self i)
        (Nat.add_le_add_right (le_max_left i j) 1)
    have hvj : (P N).1.2 j = v j :=
      buildPairPrefixes_snd_stable hq hU hA (Nat.lt_succ_self j)
        (Nat.add_le_add_right (le_max_right i j) 1)
    exact (P N).2.2.2.2.1 i hiN j hjN hne (by rw [hvi, hvj, hij])
  have hu_range : Set.range u ⊆ U := by
    rintro _ ⟨i, rfl⟩
    exact ((P (i + 1)).2.1 i (Nat.lt_succ_self i)).1
  have hv_range : Set.range v ⊆ U := by
    rintro _ ⟨j, rfl⟩
    exact ((P (j + 1)).2.2.1 j (Nat.lt_succ_self j)).1
  have hsum : Set.range u + Set.range v ⊆ A := by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change u i + v j ∈ A
    let N : ℕ := max i j + 1
    have hiN : i < N := Nat.lt_succ_of_le (le_max_left i j)
    have hjN : j < N := Nat.lt_succ_of_le (le_max_right i j)
    have hui : (P N).1.1 i = u i :=
      buildPairPrefixes_fst_stable hq hU hA (Nat.lt_succ_self i)
        (Nat.add_le_add_right (le_max_left i j) 1)
    have hvj : (P N).1.2 j = v j :=
      buildPairPrefixes_snd_stable hq hU hA (Nat.lt_succ_self j)
        (Nat.add_le_add_right (le_max_right i j) 1)
    rw [← hui, ← hvj]
    exact (P N).2.2.2.2.2 i hiN j hjN
  exact ⟨u, v, hu_inj, hv_inj, hu_range, hv_range, hsum⟩

/-- Master ultrafilter theorem for injective-slice pullbacks: whenever `f '' S ∩ T` is infinite
and `T + T ⊆ T`, every finite partition of `T` admits a cell `P i` and infinite subsets
`B, C ⊆ S` with `f '' B, f '' C ⊆ T` both infinite and `f '' B + f '' C ⊆ P i`. -/
theorem exists_infinite_image_sumset_mem_of_image_inter_infinite
    {f : ℤ → ℤ} {S T : Set ℤ} (hinf : (f '' S ∩ T).Infinite)
    (hTadd : T + T ⊆ T) {r : ℕ} {P : Fin r → Set ℤ} (hPeq : T = ⋃ i, P i) :
    ∃ i : Fin r, ∃ B C : Set ℤ,
      B ⊆ S ∧ C ⊆ S ∧ B.Infinite ∧ C.Infinite ∧
      f '' B ⊆ T ∧ f '' C ⊆ T ∧ (f '' B).Infinite ∧ (f '' C).Infinite ∧
      f '' B + f '' C ⊆ P i := by
  classical
  obtain ⟨S₀, hS₀_sub, _, _, hS₀_img, p, _, _, hmap_np, hmap_img, hmap_T⟩ :=
    exists_nonprincipal_map_mem_of_image_inter_infinite f hinf
  have hultra_sub : ∀ {q : Ultrafilter ℤ}, T ∈ q → T ∈ Ultrafilter.ultraAdd q q := by
    intro q hq
    rw [Ultrafilter.mem_ultraAdd]
    refine Filter.mem_of_superset hq fun x hx ↦ ?_
    exact Filter.mem_of_superset hq fun y hy ↦ hTadd ⟨x, hx, y, hy, rfl⟩
  have hT_add : T ∈ Ultrafilter.ultraAdd (p.map f) (p.map f) := hultra_sub hmap_T
  obtain ⟨i, hi_mem⟩ := exists_mem_of_eq_iUnion_finite hT_add hPeq
  obtain ⟨u, v, hu_inj, hv_inj, hu_U, hv_U, huv_A⟩ :=
    exists_injective_seqs_add_mem_of_mem_ultraAdd hmap_np hmap_img hi_mem
  have hx_ex : ∀ n : ℕ, ∃ x ∈ S₀, f x = u n := fun n ↦ hu_U ⟨n, rfl⟩
  have hy_ex : ∀ n : ℕ, ∃ y ∈ S₀, f y = v n := fun n ↦ hv_U ⟨n, rfl⟩
  let x : ℕ → ℤ := fun n ↦ Classical.choose (hx_ex n)
  let y : ℕ → ℤ := fun n ↦ Classical.choose (hy_ex n)
  have hx_mem : ∀ n, x n ∈ S₀ := fun n ↦ (Classical.choose_spec (hx_ex n)).1
  have hx_eq : ∀ n, f (x n) = u n := fun n ↦ (Classical.choose_spec (hx_ex n)).2
  have hy_mem : ∀ n, y n ∈ S₀ := fun n ↦ (Classical.choose_spec (hy_ex n)).1
  have hy_eq : ∀ n, f (y n) = v n := fun n ↦ (Classical.choose_spec (hy_ex n)).2
  have hx_inj : Function.Injective x := fun i j hij ↦
    hu_inj (by rw [← hx_eq i, ← hx_eq j, hij])
  have hy_inj : Function.Injective y := fun i j hij ↦
    hv_inj (by rw [← hy_eq i, ← hy_eq j, hij])
  let B : Set ℤ := Set.range x
  let C : Set ℤ := Set.range y
  have hfB_eq : f '' B = Set.range u := by
    ext z
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hx_eq n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨x n, ⟨n, rfl⟩, hx_eq n⟩
  have hfC_eq : f '' C = Set.range v := by
    ext z
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hy_eq n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨y n, ⟨n, rfl⟩, hy_eq n⟩
  refine ⟨i, B, C, ?_, ?_, Set.infinite_range_of_injective hx_inj,
    Set.infinite_range_of_injective hy_inj, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hS₀_sub (hx_mem n)
  · rintro _ ⟨n, rfl⟩
    exact hS₀_sub (hy_mem n)
  · rw [hfB_eq]
    exact hu_U.trans hS₀_img
  · rw [hfC_eq]
    exact hv_U.trans hS₀_img
  · rw [hfB_eq]
    exact Set.infinite_range_of_injective hu_inj
  · rw [hfC_eq]
    exact Set.infinite_range_of_injective hv_inj
  · rw [hfB_eq, hfC_eq]
    exact huv_A

end InductiveConstruction

section MainTheorems

/-- Faithful repaired Section 2 ultrafilter theorem under finite-to-one on `posNat`:
1. For every nonprincipal `p` with `posNat ∈ p`, `p.map f` is nonprincipal and `posNat ∈ p.map f`.
2. For every finite partition of `posNat`, there exist infinite `B, C ⊆ posNat` with infinite
   images `f '' B, f '' C ⊆ posNat` such that `f '' B + f '' C` lies in a single cell. -/
theorem theorem2_of_finiteToOne_of_sdiff_finite {f : ℤ → ℤ}
    (hsdiff : (f '' posNat \ posNat).Finite)
    (hfto : ∀ z : ℤ, (posNat ∩ f ⁻¹' {z}).Finite) :
    (∀ p : Ultrafilter ℤ, IsNonprincipal p → posNat ∈ p →
      IsNonprincipal (p.map f) ∧ posNat ∈ p.map f) ∧
    (∀ (r : ℕ) (P : Fin r → Set ℤ), posNat = ⋃ i, P i →
      ∃ i : Fin r, ∃ B C : Set ℤ,
        B ⊆ posNat ∧ C ⊆ posNat ∧ B.Infinite ∧ C.Infinite ∧
        f '' B ⊆ posNat ∧ f '' C ⊆ posNat ∧
        (f '' B).Infinite ∧ (f '' C).Infinite ∧ f '' B + f '' C ⊆ P i) := by
  refine ⟨fun p hp hpos ↦ ?_, fun r P hPeq ↦ ?_⟩
  · have hnp : IsNonprincipal (p.map f) := isNonprincipal_map_of_finiteToOne hp hpos hfto
    exact ⟨hnp, target_mem_map_of_sdiff_finite hpos hnp hsdiff⟩
  · have himg_inf : (f '' posNat ∩ posNat).Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have htotal_fin : (f '' posNat).Finite := by
        have hsub : f '' posNat ⊆ (f '' posNat \ posNat) ∪ (f '' posNat ∩ posNat) := by
          intro y hy
          by_cases hyP : y ∈ posNat
          · exact Or.inr ⟨hy, hyP⟩
          · exact Or.inl ⟨hy, hyP⟩
        exact (hsdiff.union hfin).subset hsub
      have hpos_sub : posNat ⊆ ⋃ z ∈ (f '' posNat), (posNat ∩ f ⁻¹' {z}) := fun n hn ↦
        Set.mem_iUnion₂.mpr ⟨f n, ⟨n, hn, rfl⟩, hn, rfl⟩
      have hpos_fin : posNat.Finite :=
        (htotal_fin.biUnion fun z _ ↦ hfto z).subset hpos_sub
      exact infinite_posNat hpos_fin
    have hadd : posNat + posNat ⊆ posNat := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a + b ∈ posNat
      rw [mem_posNat_iff] at ha hb ⊢
      omega
    exact exists_infinite_image_sumset_mem_of_image_inter_infinite himg_inf hadd hPeq

/-- Repaired Theorem `\ref{2}` matching the abstract/title intention: if `f '' posNat \ posNat`
is finite and `f '' posNat` is infinite, then for every finite partition of `posNat` there exist
infinite subsets `B, C ⊆ posNat` (with `f '' B, f '' C ⊆ posNat` also infinite) such that
`f '' B + f '' C` is monochromatic. -/
theorem theorem2_of_image_infinite_of_sdiff_finite {f : ℤ → ℤ}
    (hsdiff : (f '' posNat \ posNat).Finite)
    (hinf : (f '' posNat).Infinite) :
    ∀ (r : ℕ) (P : Fin r → Set ℤ), posNat = ⋃ i, P i →
      ∃ i : Fin r, ∃ B C : Set ℤ,
        B ⊆ posNat ∧ C ⊆ posNat ∧ B.Infinite ∧ C.Infinite ∧
        f '' B ⊆ posNat ∧ f '' C ⊆ posNat ∧
        (f '' B).Infinite ∧ (f '' C).Infinite ∧ f '' B + f '' C ⊆ P i := by
  have hinter_inf : (f '' posNat ∩ posNat).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsub : f '' posNat ⊆ (f '' posNat \ posNat) ∪ (f '' posNat ∩ posNat) := fun y hy ↦ by
      by_cases hyP : y ∈ posNat
      · exact Or.inr ⟨hy, hyP⟩
      · exact Or.inl ⟨hy, hyP⟩
    exact hinf ((hsdiff.union hfin).subset hsub)
  have hadd : posNat + posNat ⊆ posNat := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a + b ∈ posNat
    rw [mem_posNat_iff] at ha hb ⊢
    omega
  exact fun r P hPeq ↦
    exists_infinite_image_sumset_mem_of_image_inter_infinite hinter_inf hadd hPeq

private lemma isPartitionRegularImageSumset_of_preimage_infinite {S : Set ℤ}
    (hSadd : S + S ⊆ S) {f : ℤ → ℤ} (hpre : (S ∩ f ⁻¹' S).Infinite) :
    IsPartitionRegularImageSumset S f := by
  intro r P _ hPeq
  by_cases himg : (f '' S ∩ S).Infinite
  · obtain ⟨i, B, C, hBS, hCS, hBinf, hCinf, _, _, _, _, hsum⟩ :=
      exists_infinite_image_sumset_mem_of_image_inter_infinite himg hSadd hPeq
    exact ⟨i, B, C, hBS, hCS, hBinf, hCinf, hsum⟩
  · rw [Set.not_infinite] at himg
    have hsub_img : f '' (S ∩ f ⁻¹' S) ⊆ f '' S ∩ S := by
      rintro _ ⟨n, ⟨hnS, hfnS⟩, rfl⟩
      exact ⟨⟨n, hnS, rfl⟩, hfnS⟩
    have himg_fin : (f '' (S ∩ f ⁻¹' S)).Finite := himg.subset hsub_img
    have hcover : S ∩ f ⁻¹' S ⊆ ⋃ y ∈ f '' (S ∩ f ⁻¹' S), {n ∈ S ∩ f ⁻¹' S | f n = y} :=
      fun n hn ↦ Set.mem_iUnion₂.mpr ⟨f n, ⟨n, hn, rfl⟩, hn, rfl⟩
    have hfib : ∃ y ∈ f '' (S ∩ f ⁻¹' S), ({n ∈ S ∩ f ⁻¹' S | f n = y}).Infinite := by
      by_contra hnone
      push Not at hnone
      exact hpre ((himg_fin.biUnion fun y hy ↦ hnone y hy).subset hcover)
    obtain ⟨y, hy_img, hfib_inf⟩ := hfib
    have hyS : y ∈ S := (hsub_img hy_img).2
    have hy2S : y + y ∈ S := hSadd ⟨y, hyS, y, hyS, rfl⟩
    have hy2U : y + y ∈ ⋃ i, P i := hPeq ▸ hy2S
    obtain ⟨i, hiP⟩ := Set.mem_iUnion.mp hy2U
    let B : Set ℤ := {n ∈ S ∩ f ⁻¹' S | f n = y}
    refine ⟨i, B, B, fun _ h ↦ h.1.1, fun _ h ↦ h.1.1, hfib_inf, hfib_inf, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change f a + f b ∈ P i
    rw [ha.2, hb.2]
    exact hiP

/-- **Sharp exact characterization of Theorem `\ref{2}` on $\mathbb{N}^+$**: a function
`f : ℤ → ℤ` satisfies `IsPartitionRegularImageSumset posNat f` if and only if
`{n ∈ posNat | f n ∈ posNat}` is infinite. -/
theorem isPartitionRegularImageSumset_posNat_iff {f : ℤ → ℤ} :
    IsPartitionRegularImageSumset posNat f ↔ (posNat ∩ f ⁻¹' posNat).Infinite := by
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let P : Fin 1 → Set ℤ := fun _ ↦ posNat
    have hPsub : ∀ i, P i ⊆ posNat := fun _ ↦ subset_rfl
    have hPeq : posNat = ⋃ i, P i := by ext z; simp [P]
    obtain ⟨_, B, C, hBsub, hCsub, hBinf, hCinf, hsum⟩ := h 1 P hPsub hPeq
    obtain ⟨b, hbB, hbf⟩ := (hBinf.sdiff hfin).nonempty
    obtain ⟨c, hcC, hcf⟩ := (hCinf.sdiff hfin).nonempty
    have hfb_le : f b ≤ 0 := by
      have : f b ∉ posNat := fun hf ↦ hbf ⟨hBsub hbB, hf⟩
      simpa [mem_posNat_iff] using this
    have hfc_le : f c ≤ 0 := by
      have : f c ∉ posNat := fun hf ↦ hcf ⟨hCsub hcC, hf⟩
      simpa [mem_posNat_iff] using this
    have hmem : f b + f c ∈ P 0 := hsum ⟨f b, ⟨b, hbB, rfl⟩, f c, ⟨c, hcC, rfl⟩, rfl⟩
    have hpos : 0 < f b + f c := mem_posNat_iff.mp hmem
    omega
  · intro hpre
    have hadd : posNat + posNat ⊆ posNat := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a + b ∈ posNat
      rw [mem_posNat_iff] at ha hb ⊢
      omega
    exact isPartitionRegularImageSumset_of_preimage_infinite hadd hpre

/-- **Sharp exact characterization of Theorem `\ref{2}` on $\mathbb{N}_{\ge 0}$**: a function
`f : ℤ → ℤ` satisfies `IsPartitionRegularImageSumset natSet f` if and only if
`{n ∈ natSet | f n ∈ natSet}` is infinite. -/
theorem isPartitionRegularImageSumset_natSet_iff {f : ℤ → ℤ} :
    IsPartitionRegularImageSumset natSet f ↔ (natSet ∩ f ⁻¹' natSet).Infinite := by
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let P : Fin 1 → Set ℤ := fun _ ↦ natSet
    have hPsub : ∀ i, P i ⊆ natSet := fun _ ↦ subset_rfl
    have hPeq : natSet = ⋃ i, P i := by ext z; simp [P]
    obtain ⟨_, B, C, hBsub, hCsub, hBinf, hCinf, hsum⟩ := h 1 P hPsub hPeq
    obtain ⟨b, hbB, hbf⟩ := (hBinf.sdiff hfin).nonempty
    obtain ⟨c, hcC, hcf⟩ := (hCinf.sdiff hfin).nonempty
    have hfb_lt : f b < 0 := by
      have : f b ∉ natSet := fun hf ↦ hbf ⟨hBsub hbB, hf⟩
      simpa [mem_natSet_iff] using this
    have hfc_lt : f c < 0 := by
      have : f c ∉ natSet := fun hf ↦ hcf ⟨hCsub hcC, hf⟩
      simpa [mem_natSet_iff] using this
    have hmem : f b + f c ∈ P 0 := hsum ⟨f b, ⟨b, hbB, rfl⟩, f c, ⟨c, hcC, rfl⟩, rfl⟩
    have hnonneg : 0 ≤ f b + f c := mem_natSet_iff.mp hmem
    omega
  · intro hpre
    have hadd : natSet + natSet ⊆ natSet := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a + b ∈ natSet
      rw [mem_natSet_iff] at ha hb ⊢
      omega
    exact isPartitionRegularImageSumset_of_preimage_infinite hadd hpre

end MainTheorems

end Papers.arxiv_2404_08724
