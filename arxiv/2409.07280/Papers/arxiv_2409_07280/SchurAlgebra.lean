module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Pavol Zlatoš, "Schur
   ultrafilters and Bohr compactifications of topological groups", arXiv:2409.07280,
   https://arxiv.org/abs/2409.07280, DOI: https://doi.org/10.1007/s11856-026-2933-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2409_07280.Defs
import Mathlib.Tactic.Group

/-!
# Algebraic and Topological Properties of Schur Ultrafilters

This module formalizes the algebraic and topological theory of Schur and infinitary Schur
ultrafilters in Section 3 of `arXiv:2409.07280` (Serhii Bardyla and Pavol
Zlatoš, *Schur ultrafilters and Bohr compactifications of topological groups*) under standard
Lean axioms.

## Main declarations

- `mem_mul_inv_of_mem_mul_of_isSchur`, `mem_inv_mul_of_mem_mul_of_isSchur`: difference-set
  membership properties for products with a Schur ultrafilter.
- `isSchur_tfae`, `isSchur_iff_left_mul_set_mem`, `isSchur_iff_right_mul_set_mem`,
  `isSchur_iff_mul_mem`, `isSchur_iff_mul_inv_mem`, `isSchur_iff_inv_mul_mem`: six-way
  characterization of Schur ultrafilters on a group.
- `IsSchur.ultrafilterInv`, `isSchur_ultrafilterInv_iff`: stability of Schur ultrafilters under
  ultrafilter inversion.
- `isInfinitarySchur_mul_inv_of_isFree`, `isInfinitarySchur_inv_mul_of_isFree`,
  `isSchur_mul_inv`, `isSchur_inv_mul`: Protasov's $uu^{-1}$ and $u^{-1}u$ properties.
- `isInfinitarySchur_mul_idempotent_mul_inv`, `isInfinitarySchur_inv_mul_idempotent_mul`:
  conjugation of an idempotent ultrafilter by a free ultrafilter yields an infinitary Schur
  ultrafilter.
- `IsSchur.mul`, `schurSubsemigroup`, `schurSubmonoid`, `IsSchur.mul_isInfinitarySchur`,
  `isLeftIdeal_infinitarySchur_in_schur`, `infinitarySchurSubsemigroup`: subsemigroup and left
  ideal structure on commutative groups.
- `isIdempotentElem_apply_of_isSchur`, `exists_isIdempotentElem_apply_eq_of_isSchur`: continuous
  homomorphic images of Schur ultrafilters into Hausdorff topological semigroups are idempotents
  realized by idempotent ultrafilters.
- `isClosed_schurSet`, `isClosed_infinitarySchurSet`, `isNowhereDense_freeSchur_in_remainder`,
  `isNowhereDense_freeSchurSet`: closedness of $\mathrm{Sch}(G)$ and $\mathrm{Sch}^\infty(G)$ and
  nowhere-density of free Schur ultrafilters in $\beta G \setminus G$.

## Source correspondence

- Section 3: Lemma 3.1, Proposition 3.2,
  Lemma 3.3 (inversion lemma, L336), Lemma 3.4, Proposition 3.5, Proposition 3.6, Proposition 3.7,
  Proposition 3.17, Lemma 3.18, and Proposition 3.19.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07280

open Filter Topology
open scoped Pointwise

universe u v

private lemma mem_ultrafilter_iff_forall_inter_nonempty {X : Type u} {u : Ultrafilter X}
    {A : Set X} : A ∈ u ↔ ∀ B ∈ u, (A ∩ B).Nonempty :=
  ⟨fun hA _ hB => Filter.nonempty_of_mem (Filter.inter_mem hA hB),
    fun h => by_contra fun hnot =>
      let ⟨_, hxA, hxAc⟩ := h Aᶜ (u.compl_mem_iff_notMem.mpr hnot); hxAc hxA⟩

/-! ### Difference sets and six-way characterization of Schur ultrafilters -/

section GroupSchur
variable {G : Type u} [Group G]

/-- If `u` is a Schur ultrafilter on `G` and `U ∈ u * v`, then `U * U⁻¹ ∈ u`. -/
theorem mem_mul_inv_of_mem_mul_of_isSchur {u v : Ultrafilter G} (hu : u ∈ schurSet G)
    {U : Set G} (hU : U ∈ u * v) : U * U⁻¹ ∈ u := by
  rw [mem_schurSet_iff] at hu
  rw [mem_ultrafilter_iff_forall_inter_nonempty]
  intro B hB
  rw [mem_ultrafilter_mul_iff] at hU
  obtain ⟨a, ⟨_, haB⟩, b, ⟨hbV, _⟩, habV, _⟩ := isSchur_iff.mp hu _ (Filter.inter_mem hU hB)
  obtain ⟨t, hbt, habt⟩ := Filter.nonempty_of_mem (Filter.inter_mem hbV habV)
  refine ⟨a, ?_, haB⟩
  have heq : ((a * b) * t) * (b * t)⁻¹ = a := by group
  rw [← heq]
  exact Set.mul_mem_mul habt (Set.inv_mem_inv.mpr hbt)

/-- If `u` is a Schur ultrafilter on `G` and `U ∈ v * u`, then `U⁻¹ * U ∈ u`. -/
theorem mem_inv_mul_of_mem_mul_of_isSchur {u v : Ultrafilter G} (hu : u ∈ schurSet G)
    {U : Set G} (hU : U ∈ v * u) : U⁻¹ * U ∈ u := by
  rw [mem_schurSet_iff] at hu
  rw [mem_ultrafilter_iff_forall_inter_nonempty]
  intro B hB
  rw [mem_ultrafilter_mul_iff] at hU
  obtain ⟨x, hxU⟩ := Filter.nonempty_of_mem hU
  obtain ⟨a, ⟨hxa, _⟩, b, ⟨_, hbB⟩, hxab, _⟩ := isSchur_iff.mp hu _ (Filter.inter_mem hxU hB)
  refine ⟨b, ?_, hbB⟩
  have heq : (x * a)⁻¹ * (x * (a * b)) = b := by group
  rw [← heq]
  exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hxa) hxab

/-- Left-multiplier characterization of Schur ultrafilters on a group. -/
theorem isSchur_iff_left_mul_set_mem {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, {x ∈ U | ∃ y ∈ U, x * y ∈ U} ∈ u := by
  refine ⟨fun hu U hU => ?_, fun h => isSchur_iff.mpr fun U hU => ?_⟩
  · by_contra hnot
    have hW : U ∩ {x ∈ U | ∃ y ∈ U, x * y ∈ U}ᶜ ∈ u :=
      Filter.inter_mem hU (u.compl_mem_iff_notMem.mpr hnot)
    obtain ⟨x, ⟨hxU, hxnot⟩, y, ⟨hyU, _⟩, hxyU, _⟩ := isSchur_iff.mp hu _ hW
    exact hxnot ⟨hxU, y, hyU, hxyU⟩
  · obtain ⟨x, hxU, y, hyU, hxyU⟩ := Filter.nonempty_of_mem (h U hU)
    exact ⟨x, hxU, y, hyU, hxyU⟩

/-- Right-multiplier characterization of Schur ultrafilters on a group. -/
theorem isSchur_iff_right_mul_set_mem {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, {y ∈ U | ∃ x ∈ U, x * y ∈ U} ∈ u := by
  refine ⟨fun hu U hU => ?_, fun h => isSchur_iff.mpr fun U hU => ?_⟩
  · by_contra hnot
    have hW : U ∩ {y ∈ U | ∃ x ∈ U, x * y ∈ U}ᶜ ∈ u :=
      Filter.inter_mem hU (u.compl_mem_iff_notMem.mpr hnot)
    obtain ⟨x, ⟨hxU, _⟩, y, ⟨hyU, hynot⟩, hxyU, _⟩ := isSchur_iff.mp hu _ hW
    exact hynot ⟨hyU, x, hxU, hxyU⟩
  · obtain ⟨y, hyU, x, hxU, hxyU⟩ := Filter.nonempty_of_mem (h U hU)
    exact ⟨x, hxU, y, hyU, hxyU⟩

/-- Product-set characterization `∀ U, V ∈ u, U * V ∈ u` of Schur ultrafilters on a group. -/
theorem isSchur_iff_mul_mem {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, ∀ V ∈ u, U * V ∈ u := by
  refine ⟨fun hu U hU V hV => ?_, fun h => isSchur_iff.mpr fun U hU => ?_⟩
  · rw [mem_ultrafilter_iff_forall_inter_nonempty]
    intro W hW
    obtain ⟨x, ⟨⟨hxU, _⟩, _⟩, y, ⟨⟨_, hyV⟩, _⟩, _, hxyW⟩ :=
      isSchur_iff.mp hu _ (Filter.inter_mem (Filter.inter_mem hU hV) hW)
    exact ⟨x * y, Set.mul_mem_mul hxU hyV, hxyW⟩
  · obtain ⟨_, ⟨x, hxU, y, hyU, rfl⟩, hxyU⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (h U hU U hU) hU)
    exact ⟨x, hxU, y, hyU, hxyU⟩

/-- Right difference-set characterization `∀ U ∈ u, U * U⁻¹ ∈ u` of Schur ultrafilters. -/
theorem isSchur_iff_mul_inv_mem {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, U * U⁻¹ ∈ u := by
  refine ⟨fun hu U hU => ?_, fun h => isSchur_iff.mpr fun U hU => ?_⟩
  · exact mem_mul_inv_of_mem_mul_of_isSchur (mem_schurSet_iff.mpr hu)
      (v := 1) (by rwa [mul_one])
  · obtain ⟨_, ⟨x, hxU, b, hbU, rfl⟩, hzU⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (h U hU) hU)
    exact ⟨x * b, hzU, b⁻¹, Set.mem_inv.mp hbU, by simpa using hxU⟩

/-- Left difference-set characterization `∀ U ∈ u, U⁻¹ * U ∈ u` of Schur ultrafilters. -/
theorem isSchur_iff_inv_mul_mem {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, U⁻¹ * U ∈ u := by
  refine ⟨fun hu U hU => ?_, fun h => isSchur_iff.mpr fun U hU => ?_⟩
  · exact mem_inv_mul_of_mem_mul_of_isSchur (mem_schurSet_iff.mpr hu)
      (v := 1) (by rwa [one_mul])
  · obtain ⟨_, ⟨a, haU, y, hyU, rfl⟩, hzU⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (h U hU) hU)
    exact ⟨a⁻¹, Set.mem_inv.mp haU, a * y, hzU, by simpa using hyU⟩

/-- Six-way equivalence characterizing Schur ultrafilters on a group `G`. -/
theorem isSchur_tfae (u : Ultrafilter G) :
    List.TFAE
      [ IsSchur u,
        ∀ U ∈ u, {x ∈ U | ∃ y ∈ U, x * y ∈ U} ∈ u,
        ∀ U ∈ u, {y ∈ U | ∃ x ∈ U, x * y ∈ U} ∈ u,
        ∀ U ∈ u, ∀ V ∈ u, U * V ∈ u,
        ∀ U ∈ u, U * U⁻¹ ∈ u,
        ∀ U ∈ u, U⁻¹ * U ∈ u ] := by
  refine List.tfae_of_forall (b := IsSchur u) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isSchur_iff_left_mul_set_mem.symm
  · exact isSchur_iff_right_mul_set_mem.symm
  · exact isSchur_iff_mul_mem.symm
  · exact isSchur_iff_mul_inv_mem.symm
  · exact isSchur_iff_inv_mul_mem.symm

/-! ### Inversion, $uu^{-1}$, and conjugation of idempotents -/

/-- If `u` is a Schur ultrafilter on a group `G`, then `ultrafilterInv u` is also Schur. -/
theorem IsSchur.ultrafilterInv {u : Ultrafilter G} (hu : IsSchur u) :
    IsSchur (Papers.arxiv_2409_07280.ultrafilterInv u) := by
  rw [isSchur_iff] at hu ⊢
  intro U hU
  rw [mem_ultrafilterInv_iff] at hU
  obtain ⟨x, hx, y, hy, hxy⟩ := hu U⁻¹ hU
  exact ⟨y⁻¹, Set.mem_inv.mp hy, x⁻¹, Set.mem_inv.mp hx,
    by rw [← mul_inv_rev]; exact Set.mem_inv.mp hxy⟩

theorem isSchur_ultrafilterInv_iff {u : Ultrafilter G} :
    IsSchur (ultrafilterInv u) ↔ IsSchur u :=
  ⟨fun h => ultrafilterInv_ultrafilterInv u ▸ h.ultrafilterInv, IsSchur.ultrafilterInv⟩

/-- For any free ultrafilter `u` on a group `G`, `u * ultrafilterInv u` is infinitary Schur. -/
theorem isInfinitarySchur_mul_inv_of_isFree {u : Ultrafilter G} (hu : u.IsFree) :
    IsInfinitarySchur (u * ultrafilterInv u) := by
  rw [isInfinitarySchur_iff]
  intro W hW
  rw [mem_ultrafilter_mul_iff] at hW
  have hW' : {x : G | {y : G | x * y⁻¹ ∈ W} ∈ u} ∈ u :=
    Filter.mem_of_superset hW fun _ hx => mem_ultrafilterInv_iff.mp hx
  obtain ⟨a, haU⟩ := Filter.nonempty_of_mem hW'
  obtain ⟨b, hbU, habW⟩ := Filter.nonempty_of_mem (Filter.inter_mem hW' haU)
  have hVab : {y : G | a * y⁻¹ ∈ W} ∩ {y : G | b * y⁻¹ ∈ W} ∈ u := Filter.inter_mem haU hbU
  have hVab_inf : ({y : G | a * y⁻¹ ∈ W} ∩ {y : G | b * y⁻¹ ∈ W}).Infinite := fun hfin =>
    (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu _ hfin hVab
  refine ⟨a * b⁻¹, habW, (fun y : G => b * y⁻¹) ''
      ({y : G | a * y⁻¹ ∈ W} ∩ {y : G | b * y⁻¹ ∈ W}), ?_, ?_, ?_⟩
  · rintro _ ⟨y, ⟨_, hby⟩, rfl⟩; exact hby
  · exact hVab_inf.image fun _ _ _ _ h => inv_injective (mul_left_cancel h)
  · rintro _ ⟨y, ⟨hay, _⟩, rfl⟩
    have heq : a * b⁻¹ * (b * y⁻¹) = a * y⁻¹ := by group
    rwa [heq]

/-- For any free ultrafilter `u` on a group `G`, `ultrafilterInv u * u` is infinitary Schur. -/
theorem isInfinitarySchur_inv_mul_of_isFree {u : Ultrafilter G} (hu : u.IsFree) :
    IsInfinitarySchur (ultrafilterInv u * u) := by
  have h := isInfinitarySchur_mul_inv_of_isFree (isFree_ultrafilterInv_iff.mpr hu)
  rwa [ultrafilterInv_ultrafilterInv] at h

/-- For every ultrafilter `u` on a group `G`, `u * ultrafilterInv u` is Schur. -/
theorem isSchur_mul_inv (u : Ultrafilter G) : IsSchur (u * ultrafilterInv u) := by
  by_cases hu : u.IsFree
  · exact (isInfinitarySchur_mul_inv_of_isFree hu).isSchur
  · rw [isFree_iff_notMem_range_pure, Set.mem_range, not_not] at hu
    obtain ⟨g, rfl⟩ := hu
    have heq : (pure g : Ultrafilter G) * ultrafilterInv (pure g) = 1 := by
      rw [ultrafilterInv_pure, ← pureMonoidHom_apply, ← pureMonoidHom_apply, ← map_mul,
        mul_inv_cancel, map_one]
    rw [heq]; exact isSchur_one

/-- For every ultrafilter `u` on a group `G`, `ultrafilterInv u * u` is Schur. -/
theorem isSchur_inv_mul (u : Ultrafilter G) : IsSchur (ultrafilterInv u * u) := by
  have h := isSchur_mul_inv (ultrafilterInv u)
  rwa [ultrafilterInv_ultrafilterInv] at h

/-- For any idempotent ultrafilter `e` and free ultrafilter `u` on `G`, `u * e * ultrafilterInv u`
is infinitary Schur. -/
theorem isInfinitarySchur_mul_idempotent_mul_inv {e u : Ultrafilter G} (he : IsIdempotentElem e)
    (hu : u.IsFree) : IsInfinitarySchur (u * e * ultrafilterInv u) := by
  by_cases he_free : e.IsFree
  · rw [isInfinitarySchur_iff]
    intro F hF
    rw [mem_ultrafilter_mul_iff] at hF
    let H₀ : Set G := {h : G | {w : G | h * w⁻¹ ∈ F} ∈ u}
    have hH₀ : H₀ ∈ u * e := Filter.mem_of_superset hF fun _ hh => mem_ultrafilterInv_iff.mp hh
    rw [mem_ultrafilter_mul_iff] at hH₀
    let U : Set G := {x : G | {c : G | x * c ∈ H₀} ∈ e}
    obtain ⟨x, hxU⟩ := Filter.nonempty_of_mem (hH₀ : U ∈ u)
    obtain ⟨b, hbEx, I₀, hI₀e, hbI₀⟩ := isIdempotentElem_ultrafilter_iff.mp he _ hxU
    obtain ⟨v, hvU, hxbvF⟩ := Filter.nonempty_of_mem (Filter.inter_mem hH₀ hbEx)
    have hCe : I₀ ∩ {c : G | v * c ∈ H₀} ∈ e := Filter.inter_mem hI₀e hvU
    have hCinf : (I₀ ∩ {c : G | v * c ∈ H₀}).Infinite := fun hfin =>
      (Ultrafilter.isFree_iff_notMem_of_finite e).mp he_free _ hfin hCe
    let cSeq : ℕ ↪ ↥(I₀ ∩ {c : G | v * c ∈ H₀}) := hCinf.natEmbedding
    have hVmem : ∀ n : ℕ,
        {w : G | (x * b * (cSeq n).1) * w⁻¹ ∈ F} ∩ {w : G | (v * (cSeq n).1) * w⁻¹ ∈ F} ∈ u :=
      fun n => Filter.inter_mem (by rw [mul_assoc]; exact hbI₀ ⟨(cSeq n).1, (cSeq n).2.1, rfl⟩)
        (cSeq n).2.2
    classical
    let state : ∀ n : ℕ,
        { S : Finset G // S.card = n ∧ ∀ z ∈ S, z ∈ F ∧ (x * b * v⁻¹) * z ∈ F } :=
      Nat.rec ⟨∅, rfl, by simp⟩ fun n ⟨S, hcard, hSF⟩ =>
        let X : Set G := (fun y : G => y⁻¹ * (v * (cSeq n).1)) '' (S : Set G)
        let hXcompl : Xᶜ ∈ u := (Ultrafilter.isFree_iff_compl_mem_of_finite u).mp hu _
          (S.finite_toSet.image _)
        let hWn := Filter.nonempty_of_mem (Filter.inter_mem (hVmem n) hXcompl)
        let w : G := Classical.choose hWn
        let hw := Classical.choose_spec hWn
        let z : G := (v * (cSeq n).1) * w⁻¹
        have hzw : z⁻¹ * (v * (cSeq n).1) = w := by dsimp only [z]; group
        have hz_notMem : z ∉ S := fun hzS => hw.2 ⟨z, hzS, hzw⟩
        ⟨insert z S, by rw [Finset.card_insert_of_notMem hz_notMem, hcard], fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · refine ⟨hw.1.2, ?_⟩
            have heq : x * b * v⁻¹ * (v * (cSeq n).1 * w⁻¹) = x * b * (cSeq n).1 * w⁻¹ := by group
            rw [heq]; exact hw.1.1
          · exact hSF y hyS⟩
    let F' : Set G := ⋃ n : ℕ, ((state n).1 : Set G)
    refine ⟨x * b * v⁻¹, hxbvF, F', ?_, ?_, ?_⟩
    · rintro y ⟨_, ⟨n, rfl⟩, hyn⟩; exact ((state n).2.2 y hyn).1
    · intro hfin
      let m := hfin.toFinset.card
      have hsub : (state (m + 1)).1 ⊆ hfin.toFinset := fun y hy =>
        hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨m + 1, hy⟩)
      have hle : m + 1 ≤ m := by
        calc m + 1 = ((state (m + 1)).1).card := ((state (m + 1)).2.1).symm
          _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
      exact Nat.not_succ_le_self m hle
    · rintro y ⟨_, ⟨n, rfl⟩, hyn⟩; exact ((state n).2.2 y hyn).2
  · rw [isFree_iff_notMem_range_pure, Set.mem_range, not_not] at he_free
    obtain ⟨g, rfl⟩ := he_free
    have hg1 : g = 1 := isSchur_pure_iff.mp (IsIdempotentElem.isSchur he)
    subst hg1
    change IsInfinitarySchur (u * 1 * ultrafilterInv u)
    rw [mul_one]
    exact isInfinitarySchur_mul_inv_of_isFree hu

/-- For any idempotent ultrafilter `e` and free ultrafilter `u` on `G`, `ultrafilterInv u * e * u`
is infinitary Schur. -/
theorem isInfinitarySchur_inv_mul_idempotent_mul {e u : Ultrafilter G} (he : IsIdempotentElem e)
    (hu : u.IsFree) : IsInfinitarySchur (ultrafilterInv u * e * u) := by
  have h := isInfinitarySchur_mul_idempotent_mul_inv he (isFree_ultrafilterInv_iff.mpr hu)
  rwa [ultrafilterInv_ultrafilterInv] at h

end GroupSchur

/-! ### Subsemigroup and left-ideal structure on commutative groups -/

section CommGroupSchur
variable {G : Type u} [CommGroup G]

/-- Protasov's theorem: on a commutative group `G`, the product of two Schur ultrafilters is
Schur. -/
theorem IsSchur.mul {u v : Ultrafilter G} (hu : IsSchur u) (hv : IsSchur v) :
    IsSchur (u * v) := by
  rw [isSchur_iff] at hu hv ⊢
  intro W hW
  rw [mem_ultrafilter_mul_iff] at hW
  obtain ⟨a, ha, b, hb, hab⟩ := hu _ hW
  obtain ⟨x, ⟨⟨hax, _⟩, _⟩, y, ⟨⟨_, hby⟩, _⟩, ⟨_, _⟩, habxy⟩ :=
    hv _ (Filter.inter_mem (Filter.inter_mem ha hb) hab)
  refine ⟨a * x, hax, b * y, hby, ?_⟩
  rwa [mul_mul_mul_comm]

variable (G) in
/-- Subsemigroup of Schur ultrafilters `Sch(G)` on a commutative group `G`. -/
def schurSubsemigroup : Subsemigroup (Ultrafilter G) where
  carrier := schurSet G
  mul_mem' hu hv := mem_schurSet_iff.mpr ((mem_schurSet_iff.mp hu).mul (mem_schurSet_iff.mp hv))

@[simp, grind =] theorem mem_schurSubsemigroup_iff {u : Ultrafilter G} :
    u ∈ schurSubsemigroup G ↔ IsSchur u := by exact mem_schurSet_iff
@[simp] theorem coe_schurSubsemigroup :
    (schurSubsemigroup G : Set (Ultrafilter G)) = schurSet G := by rfl

variable (G) in
/-- Submonoid of Schur ultrafilters `Sch(G)` on a commutative group `G`. -/
def schurSubmonoid : Submonoid (Ultrafilter G) where
  toSubsemigroup := schurSubsemigroup G
  one_mem' := mem_schurSet_iff.mpr isSchur_one

@[simp, grind =] theorem mem_schurSubmonoid_iff {u : Ultrafilter G} :
    u ∈ schurSubmonoid G ↔ IsSchur u := by exact mem_schurSet_iff
@[simp] theorem coe_schurSubmonoid :
    (schurSubmonoid G : Set (Ultrafilter G)) = schurSet G := by rfl

/-- On a commutative group `G`, left-multiplying an infinitary Schur ultrafilter by any Schur
ultrafilter yields an infinitary Schur ultrafilter. -/
theorem IsSchur.mul_isInfinitarySchur {u v : Ultrafilter G} (hu : IsSchur u)
    (hv : IsInfinitarySchur v) : IsInfinitarySchur (u * v) := by
  rw [isSchur_iff] at hu
  rw [isInfinitarySchur_iff] at hv ⊢
  intro F hF
  rw [mem_ultrafilter_mul_iff] at hF
  obtain ⟨a, ha, b, hb, hab⟩ := hu _ hF
  obtain ⟨x, ⟨⟨hax, _⟩, _⟩, Y, hYV, hYinf, hxY⟩ :=
    hv _ (Filter.inter_mem (Filter.inter_mem ha hb) hab)
  refine ⟨a * x, hax, (b * ·) '' Y, ?_, hYinf.image (mul_right_injective b).injOn, ?_⟩
  · rintro _ ⟨y, hyY, rfl⟩; exact (hYV hyY).1.2
  · rintro _ ⟨y, hyY, rfl⟩
    rw [mul_mul_mul_comm]
    exact (hxY y hyY).2

/-- On an infinite commutative group `G`, `Sch^∞(G)` forms a left ideal of `Sch(G)`. -/
theorem isLeftIdeal_infinitarySchur_in_schur [Infinite G] :
    Semigroup.IsLeftIdeal (schurSubsemigroup G)
      {u : schurSubsemigroup G | IsInfinitarySchur u.1} := by
  rw [Semigroup.isLeftIdeal_iff]
  refine ⟨?_, fun s _ hp => (mem_schurSubsemigroup_iff.mp s.2).mul_isInfinitarySchur hp⟩
  obtain ⟨e, hfree, hidem⟩ := exists_isFree_isIdempotentElem (G := G)
  exact ⟨⟨e, mem_schurSubsemigroup_iff.mpr (IsIdempotentElem.isSchur hidem)⟩,
    IsIdempotentElem.isInfinitarySchur_of_isFree hidem hfree⟩

variable (G) in
/-- Subsemigroup of infinitary Schur ultrafilters `Sch^∞(G)` on a commutative group `G`. -/
def infinitarySchurSubsemigroup : Subsemigroup (Ultrafilter G) where
  carrier := infinitarySchurSet G
  mul_mem' hu hv := mem_infinitarySchurSet_iff.mpr <|
    (mem_infinitarySchurSet_iff.mp hu).isSchur.mul_isInfinitarySchur
      (mem_infinitarySchurSet_iff.mp hv)

@[simp, grind =] theorem mem_infinitarySchurSubsemigroup_iff {u : Ultrafilter G} :
    u ∈ infinitarySchurSubsemigroup G ↔ IsInfinitarySchur u := by exact mem_infinitarySchurSet_iff
@[simp] theorem coe_infinitarySchurSubsemigroup :
    (infinitarySchurSubsemigroup G : Set (Ultrafilter G)) = infinitarySchurSet G := by rfl

end CommGroupSchur

/-! ### Continuous homomorphic images into Hausdorff topological semigroups -/

section HomomorphicImages
variable {G : Type u} [Group G] {S : Type v} [Semigroup S] [TopologicalSpace S] [T2Space S]
  [ContinuousMul S]

/-- For any continuous multiplicative homomorphism `f : Ultrafilter G → S` into a Hausdorff
topological semigroup `S`, the image `f u` of every Schur ultrafilter `u` is idempotent. -/
theorem isIdempotentElem_apply_of_isSchur {F : Type*} [FunLike F (Ultrafilter G) S]
    [MulHomClass F (Ultrafilter G) S] {f : F} (hf : Continuous f) {u : Ultrafilter G}
    (hu : IsSchur u) : IsIdempotentElem (f u) := by
  have hlim₁ : Tendsto (fun g : G => f (pure g)) (u : Filter G) (𝓝 (f u)) :=
    hf.continuousAt.tendsto.comp (Ultrafilter.tendsto_pure_self u)
  have hlim₂ : Tendsto (fun g : G => f (pure g)) (u : Filter G) (𝓝 (f u * f u)) := by
    rw [tendsto_nhds]
    intro W hWopen hWmem
    have hmul : (fun p : S × S => p.1 * p.2) ⁻¹' W ∈ 𝓝 (f u, f u) :=
      continuous_mul.continuousAt (hWopen.mem_nhds hWmem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul
    obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := hmul
    have hU : (fun g : G => f (pure g)) ⁻¹' V₁ ∩ (fun g : G => f (pure g)) ⁻¹' V₂ ∈ u :=
      Filter.inter_mem (hlim₁ hV₁) (hlim₁ hV₂)
    refine Filter.mem_of_superset (isSchur_iff_mul_mem.mp hu _ hU _ hU) ?_
    rintro _ ⟨x, ⟨hx₁, _⟩, y, ⟨_, hy₂⟩, rfl⟩
    have hpure : (pure (x * y) : Ultrafilter G) = pure x * pure y := by
      rw [← pureMonoidHom_apply, map_mul, pureMonoidHom_apply, pureMonoidHom_apply]
    change f (pure (x * y)) ∈ W
    rw [hpure, map_mul]
    exact hV₁₂ (Set.mk_mem_prod hx₁ hy₂)
  exact tendsto_nhds_unique hlim₂ hlim₁

/-- For any continuous multiplicative homomorphism `f : Ultrafilter G → S` into a Hausdorff
topological semigroup `S` and Schur ultrafilter `u`, there exists an idempotent ultrafilter
`e : Ultrafilter G` such that `f e = f u`. -/
theorem exists_isIdempotentElem_apply_eq_of_isSchur {F : Type*} [FunLike F (Ultrafilter G) S]
    [MulHomClass F (Ultrafilter G) S] {f : F} (hf : Continuous f) {u : Ultrafilter G}
    (hu : IsSchur u) : ∃ e : Ultrafilter G, IsIdempotentElem e ∧ f e = f u := by
  have hidem_fu : IsIdempotentElem (f u) := isIdempotentElem_apply_of_isSchur hf hu
  let K : Subsemigroup (Ultrafilter G) :=
    { carrier := f ⁻¹' {f u}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb ⊢
        rw [map_mul, ha, hb, hidem_fu] }
  have hne : Nonempty K := ⟨⟨u, rfl⟩⟩
  have hcl : IsClosed (K : Set (Ultrafilter G)) := isClosed_singleton.preimage hf
  have hcpt : CompactSpace K := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨⟨e, he_eq⟩, hidem⟩ :=
    Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := K)
  exact ⟨e, congrArg Subtype.val hidem, he_eq⟩

end HomomorphicImages

/-! ### Closedness and nowhere-density in the Stone–Čech remainder -/

/-- For any magma `G`, the set `Sch(G)` of Schur ultrafilters is closed in `Ultrafilter G`. -/
theorem isClosed_schurSet {G : Type u} [Mul G] : IsClosed (schurSet G) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  rw [Set.mem_compl_iff, mem_schurSet_iff, isSchur_iff] at hu
  push Not at hu
  obtain ⟨U, hUu, hUdisj⟩ := hu
  refine ⟨{v : Ultrafilter G | U ∈ v}, fun v hv hvs => ?_, ultrafilter_isOpen_basic U, hUu⟩
  obtain ⟨x, hxU, y, hyU, hxyU⟩ := isSchur_iff.mp (mem_schurSet_iff.mp hvs) U hv
  exact hUdisj x hxU y hyU hxyU

/-- For any magma `G`, the set `Sch^∞(G)` of infinitary Schur ultrafilters is closed in
`Ultrafilter G`. -/
theorem isClosed_infinitarySchurSet {G : Type u} [Mul G] : IsClosed (infinitarySchurSet G) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  rw [Set.mem_compl_iff, mem_infinitarySchurSet_iff, isInfinitarySchur_iff] at hu
  push Not at hu
  obtain ⟨U, hUu, hUfin⟩ := hu
  refine ⟨{v : Ultrafilter G | U ∈ v}, fun v hv hvs => ?_, ultrafilter_isOpen_basic U, hUu⟩
  obtain ⟨x, hxU, V, hVU, hVinf, hxV⟩ :=
    isInfinitarySchur_iff.mp (mem_infinitarySchurSet_iff.mp hvs) U hv
  obtain ⟨y, hyV, hnot⟩ := hUfin x hxU V hVU hVinf
  exact hnot (hxV y hyV)

private lemma exists_infinite_subset_mul_disjoint {G : Type u} [Group G] {A₀ : Set G}
    (hA₀ : A₀.Infinite) : ∃ B ⊆ A₀, B.Infinite ∧ ∀ x ∈ B, ∀ y ∈ B, x * y ∉ B := by
  classical
  let A : Set G := A₀ \ {1}
  have hAinf : A.Infinite := hA₀.sdiff (Set.finite_singleton 1)
  have h1notA : (1 : G) ∉ A := fun h => h.2 rfl
  let A_sq : Set G := (fun x : G => x * x) '' A
  have hexAstar : ∃ Astar ⊆ A, (1 : G) ∉ Astar ∧
      ∀ B : Finset G, (B : Set G) ⊆ Astar → (Astar \ {x ∈ Astar | x * x ∈ B}).Infinite := by
    by_cases hdiff : (A \ A_sq).Infinite
    · refine ⟨A \ A_sq, Set.sdiff_subset, fun h => h1notA h.1, fun B hB => ?_⟩
      have hempty : {x ∈ A \ A_sq | x * x ∈ B} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hx hxxB => (hB hxxB).2 ⟨x, hx.1, rfl⟩
      rw [hempty, Set.sdiff_empty]; exact hdiff
    · rw [Set.not_infinite] at hdiff
      refine ⟨A, Set.Subset.rfl, h1notA, fun B _ hfinD => hAinf ?_⟩
      have hAsq_sub : A_sq ⊆ ((fun x : G => x * x) '' (A \ {x ∈ A | x * x ∈ B})) ∪ B := by
        rintro _ ⟨x, hxA, rfl⟩
        exact if hxx : x * x ∈ B then Or.inr hxx else Or.inl ⟨x, ⟨hxA, fun h => hxx h.2⟩, rfl⟩
      have hAsq_fin : A_sq.Finite := ((hfinD.image _).union B.finite_toSet).subset hAsq_sub
      exact (hdiff.union hAsq_fin).subset fun x hxA =>
        if h : x ∈ A_sq then Or.inr h else Or.inl ⟨hxA, h⟩
  obtain ⟨Astar, hAstarA, h1not, hAstar_inf⟩ := hexAstar
  let badSet (B : Finset G) : Set G :=
    (B : Set G) ∪ ((B : Set G) * (B : Set G)) ∪
      (fun p : G × G => p.2 * p.1⁻¹) '' ((B : Set G) ×ˢ (B : Set G)) ∪
      (fun p : G × G => p.1⁻¹ * p.2) '' ((B : Set G) ×ˢ (B : Set G))
  have hrem_nonempty : ∀ (B : Finset G), (B : Set G) ⊆ Astar →
      ((Astar \ {x ∈ Astar | x * x ∈ B}) \ badSet B).Nonempty := fun B hBA => by
    refine ((hAstar_inf B hBA).sdiff ?_).nonempty
    have hBfin : (B : Set G).Finite := B.finite_toSet
    have hBB : ((B : Set G) ×ˢ (B : Set G)).Finite := hBfin.prod hBfin
    exact ((hBfin.union (hBfin.mul hBfin)).union (hBB.image _)).union (hBB.image _)
  let state : ∀ n : ℕ, { B : Finset G // (B : Set G) ⊆ Astar ∧ B.card = n ∧
      ∀ x ∈ B, ∀ y ∈ B, x * y ∉ B } :=
    Nat.rec ⟨∅, by simp, rfl, by simp⟩ fun n ⟨B, hBA, hcard, hsum⟩ =>
      let z : G := Classical.choose (hrem_nonempty B hBA)
      let hz := Classical.choose_spec (hrem_nonempty B hBA)
      have hzAstar : z ∈ Astar := hz.1.1
      have hzD : z ∉ {x ∈ Astar | x * x ∈ B} := hz.1.2
      have hzNotB : z ∉ B := fun h => hz.2 (Or.inl (Or.inl (Or.inl h)))
      have hzNotBB : z ∉ (B : Set G) * (B : Set G) := fun h => hz.2 (Or.inl (Or.inl (Or.inr h)))
      have hzNotCL : z ∉ (fun p : G × G => p.2 * p.1⁻¹) '' ((B : Set G) ×ˢ (B : Set G)) :=
        fun h => hz.2 (Or.inl (Or.inr h))
      have hzNotCR : z ∉ (fun p : G × G => p.1⁻¹ * p.2) '' ((B : Set G) ×ˢ (B : Set G)) :=
        fun h => hz.2 (Or.inr h)
      have hz1 : z ≠ 1 := fun h => h1not (h ▸ hzAstar)
      ⟨insert z B,
        fun x hx => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB
          · exact hzAstar
          · exact hBA hxB,
        by rw [Finset.card_insert_of_notMem hzNotB, hcard],
        fun x hx y hy hxy => by
          rcases Finset.mem_insert.mp hx with rfl | hxB <;>
            rcases Finset.mem_insert.mp hy with rfl | hyB <;>
            rcases Finset.mem_insert.mp hxy with hprod | hprod
          · exact hz1 (by simpa using congrArg (z⁻¹ * ·) hprod)
          · exact hzD ⟨hzAstar, hprod⟩
          · exact h1not ((by simpa using congrArg (z⁻¹ * ·) hprod : y = 1) ▸ hBA hyB)
          · exact hzNotCL ⟨(y, z * y), ⟨hyB, hprod⟩, by group⟩
          · exact h1not ((by simpa using congrArg (· * z⁻¹) hprod : x = 1) ▸ hBA hxB)
          · exact hzNotCR ⟨(x, x * z), ⟨hxB, hprod⟩, by group⟩
          · exact hzNotBB (hprod ▸ Set.mul_mem_mul hxB hyB)
          · exact hsum x hxB y hyB hprod⟩
  have hmono : Monotone fun n : ℕ => (state n).1 :=
    monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  let Binf : Set G := ⋃ n : ℕ, ((state n).1 : Set G)
  refine ⟨Binf, ?_, ?_, ?_⟩
  · rintro x ⟨_, ⟨n, rfl⟩, hxn⟩; exact Set.sdiff_subset (hAstarA ((state n).2.1 hxn))
  · intro hfin
    let m := hfin.toFinset.card
    have hsub : (state (m + 1)).1 ⊆ hfin.toFinset := fun y hy =>
      hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨m + 1, hy⟩)
    exact Nat.not_succ_le_self m <| by
      calc m + 1 = ((state (m + 1)).1).card := ((state (m + 1)).2.2.1).symm
        _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
  · rintro x ⟨_, ⟨i, rfl⟩, hxi⟩ y ⟨_, ⟨j, rfl⟩, hyj⟩ ⟨_, ⟨k, rfl⟩, hxyk⟩
    let N := max i (max j k)
    exact (state N).2.2.2
      x (hmono (le_max_left i (max j k)) hxi)
      y (hmono ((le_max_left j k).trans (le_max_right i _)) hyj)
      (hmono ((le_max_right j k).trans (le_max_right i _)) hxyk)

private lemma exists_isFree_mem_not_isSchur_of_infinite {G : Type u} [Group G] {A₀ : Set G}
    (hA₀ : A₀.Infinite) : ∃ u : Ultrafilter G, u.IsFree ∧ A₀ ∈ u ∧ ¬ IsSchur u := by
  obtain ⟨B, hBA₀, hBinf, hBdisj⟩ := exists_infinite_subset_mul_disjoint hA₀
  let _ : Infinite B := hBinf.to_subtype
  let u : Ultrafilter G := (Filter.hyperfilter B).map Subtype.val
  have hu_free : u.IsFree := (Ultrafilter.isFree_iff_notMem_of_finite u).mpr fun s hs hsu =>
    (Ultrafilter.isFree_iff_notMem_of_finite (Filter.hyperfilter B)).mp
      (Ultrafilter.isFree_hyperfilter B) _ (hs.preimage Subtype.val_injective.injOn) hsu
  have hBu : B ∈ u :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun x _ => x.2)
  refine ⟨u, hu_free, Filter.mem_of_superset hBu hBA₀, fun hSch => ?_⟩
  obtain ⟨x, hxB, y, hyB, hxyB⟩ := isSchur_iff.mp hSch B hBu
  exact hBdisj x hxB y hyB hxyB

/-- On any group `G`, the set of free Schur ultrafilters is nowhere dense in the Stone–Čech
remainder `{u : Ultrafilter G // u.IsFree}`. -/
theorem isNowhereDense_freeSchur_in_remainder {G : Type u} [Group G] :
    IsNowhereDense {p : {u : Ultrafilter G // u.IsFree} | IsSchur p.1} := by
  have hcl : IsClosed {p : {u : Ultrafilter G // u.IsFree} | IsSchur p.1} := by
    convert (isClosed_schurSet (G := G)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : {u : Ultrafilter G // u.IsFree} → _))
      using 1
    ext p; simp
  rw [hcl.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro p₀ hp₀
  obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := {p : {u : Ultrafilter G // u.IsFree} | IsSchur p.1}))
  have hp₀O : p₀.1 ∈ O := by rwa [← Set.mem_preimage, hOeq]
  obtain ⟨_, ⟨A₀, rfl⟩, hp₀A₀, hA₀O⟩ :=
    ultrafilterBasis_is_basis.mem_nhds_iff.mp (hOopen.mem_nhds hp₀O)
  have hA₀inf : A₀.Infinite := fun hfin =>
    (Ultrafilter.isFree_iff_notMem_of_finite p₀.1).mp p₀.2 _ hfin hp₀A₀
  obtain ⟨u, hu_free, hA₀u, hnotSch⟩ := exists_isFree_mem_not_isSchur_of_infinite hA₀inf
  have hu_int : (⟨u, hu_free⟩ : {u : Ultrafilter G // u.IsFree}) ∈
      interior {p : {u : Ultrafilter G // u.IsFree} | IsSchur p.1} := by
    rw [← hOeq]; exact hA₀O hA₀u
  exact hnotSch (interior_subset hu_int)

/-- On any group `G`, the set `{u : Ultrafilter G | u.IsFree ∧ IsSchur u}` of free Schur
ultrafilters is nowhere dense in `Ultrafilter G`. -/
theorem isNowhereDense_freeSchurSet {G : Type u} [Group G] :
    IsNowhereDense {u : Ultrafilter G | u.IsFree ∧ IsSchur u} := by
  have hcl : IsClosed {u : Ultrafilter G | u.IsFree ∧ IsSchur u} := by
    convert isClosed_isFree_set.inter (isClosed_schurSet (G := G)) using 1
    ext u; simp
  rw [hcl.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro u₀ hu₀
  obtain ⟨_, ⟨A₀, rfl⟩, hu₀A₀, hA₀sub⟩ :=
    ultrafilterBasis_is_basis.mem_nhds_iff.mp (isOpen_interior.mem_nhds hu₀)
  have hA₀inf : A₀.Infinite := fun hfin =>
    (Ultrafilter.isFree_iff_notMem_of_finite u₀).mp (interior_subset hu₀).1 _ hfin hu₀A₀
  obtain ⟨u, _, hA₀u, hnotSch⟩ := exists_isFree_mem_not_isSchur_of_infinite hA₀inf
  exact hnotSch (interior_subset (hA₀sub hA₀u)).2

end Papers.arxiv_2409_07280
