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

import PaperLib.Combinatorics.IPSet.BergelsonRobertson

/-!
# Piecewise Syndeticity and $\mathrm{IP}_r^*$ Intersection on $\mathcal{P}_f(\mathbb{N}_+)$

This module bridges the definitions of piecewise syndeticity and $\mathrm{IP}$, $\mathrm{IP}_r$,
$\mathrm{IP}^*$, and $\mathrm{IP}_r^*$ families on `Semigroup.NonemptyFinset ℕ+` from
`Papers.arxiv_2402_09053.Defs` with the canonical `Set` predicates on `ℕ+` and `Finset ℕ+` in
`PaperLib`, and proves the quantitative Bergelson--Robertson $\mathrm{IP}_r^*$ intersection
theorem on `Semigroup.NonemptyFinset ℕ+` under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet`: equivalence between
  `IsPiecewiseSyndetic` and `Set.IsAddPiecewiseSyndeticSet` on `ℕ+`.
- `IsIPSet.isFinsetIPSet_image`, `isFinsetIPSet_image_iff_exists_subset`: correspondence between
  `IsIPSet` on `Semigroup.NonemptyFinset ℕ+` and `Set.IsFinsetIPSet` on `Finset ℕ+`.
- `IsIPrSet.isFinsetIPrSet_image`, `isFinsetIPrSet_image_iff_exists_subset`: correspondence
  between `IsIPrSet r` on `Semigroup.NonemptyFinset ℕ+` and `Set.IsFinsetIPrSet r` on
  `Finset ℕ+`.
- `isIPStar_iff_isFinsetIPStar`, `isIPrStar_iff_isFinsetIPrStar`: correspondence between
  `IsIPStar` / `IsIPrStar r` and `Set.IsFinsetIPStar` / `Set.IsFinsetIPrStar r`.
- `exists_iprStar_inter`: Bergelson--Robertson quantitative $\mathrm{IP}_r^*$ intersection theorem
  on `Semigroup.NonemptyFinset ℕ+`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09053`):
- Section 1: piecewise syndeticity (`isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet`).
- Section 2: Bergelson--Robertson quantitative $\mathrm{IP}_r^*$ intersection
  theorem (`exists_iprStar_inter`) and its finset bridge lemmas.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_09053

private lemma fin_forall_lt_of_succ_lt {r : ℕ} (H : Fin r → Semigroup.NonemptyFinset ℕ+)
    (hstep : ∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min') :
    ∀ i j : Fin r, i < j → ∀ x ∈ (H i : Finset ℕ+), ∀ y ∈ (H j : Finset ℕ+), x < y := by
  intro i j hij
  have hlt_step : ∀ (d : ℕ) (hd : i.1 + 1 + d < r),
      ∀ x ∈ (H i : Finset ℕ+), ∀ y ∈ (H ⟨i.1 + 1 + d, hd⟩ : Finset ℕ+), x < y := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact (Finset.max'_lt_min'_iff (H i).nonempty (H ⟨i.1 + 1, hd⟩).nonempty).mp (hstep i hd)
    | succ d ih =>
      intro hd x hx y hy
      have hd' : i.1 + 1 + d < r := by omega
      let mid : Fin r := ⟨i.1 + 1 + d, hd'⟩
      obtain ⟨z, hz⟩ := (H mid).nonempty
      have hxz : x < z := ih hd' x hx z hz
      have hzy : z < y :=
        (Finset.max'_lt_min'_iff (H mid).nonempty (H ⟨mid.1 + 1, hd⟩).nonempty).mp
          (hstep mid hd) z hz y hy
      exact lt_trans hxz hzy
  have hij_nat : i.1 < j.1 := hij
  have hj_lt : j.1 < r := j.2
  have hd : i.1 + 1 + (j.1 - i.1 - 1) < r := by omega
  have hj_eq : (⟨i.1 + 1 + (j.1 - i.1 - 1), hd⟩ : Fin r) = j :=
    Fin.ext (show i.1 + 1 + (j.1 - i.1 - 1) = j.1 by omega)
  simpa [hj_eq] using hlt_step (j.1 - i.1 - 1) hd

private lemma toFinset_image_finiteUnionsSeq (H : ℕ+ → Semigroup.NonemptyFinset ℕ+) :
    (Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) ''
        finiteUnionsSeq H =
      Finset.orderedFiniteUnions (fun n : ℕ ↦ (H (Finset.natOrderIsoPNat n)).toFinset) := by
  ext M
  simp only [Set.mem_image, mem_finiteUnionsSeq_iff, Finset.mem_orderedFiniteUnions_iff]
  constructor
  · rintro ⟨L, ⟨K, hLK⟩, rfl⟩
    refine ⟨(K : Finset ℕ+).image Finset.pnatOrderIsoNat, K.nonempty.image _, fun x ↦ ?_⟩
    change x ∈ L ↔ ∃ n ∈ (K : Finset ℕ+).image Finset.pnatOrderIsoNat,
      x ∈ (H (Finset.natOrderIsoPNat n)).toFinset
    rw [hLK x]
    simp only [Finset.mem_image, Semigroup.NonemptyFinset.mem_coe]
    constructor
    · rintro ⟨p, hpK, hxHp⟩
      have hp_eq : Finset.natOrderIsoPNat (Finset.pnatOrderIsoNat p) = p :=
        Finset.pnatOrderIsoNat.symm_apply_apply p
      exact ⟨Finset.pnatOrderIsoNat p, ⟨p, hpK, rfl⟩, hp_eq.symm ▸ hxHp⟩
    · rintro ⟨n, ⟨p, hpK, rfl⟩, hxHp⟩
      have hp_eq : Finset.natOrderIsoPNat (Finset.pnatOrderIsoNat p) = p :=
        Finset.pnatOrderIsoNat.symm_apply_apply p
      rw [hp_eq] at hxHp
      exact ⟨p, hpK, hxHp⟩
  · rintro ⟨K, hK_ne, hMK⟩
    have hM_ne : M.Nonempty :=
      Finset.nonempty_of_mem_orderedFiniteUnions
        (fun n ↦ (H (Finset.natOrderIsoPNat n)).nonempty)
        (Finset.mem_orderedFiniteUnions_iff.mpr ⟨K, hK_ne, hMK⟩)
    refine ⟨Semigroup.NonemptyFinset.mk' M hM_ne,
      ⟨Semigroup.NonemptyFinset.mk' (K.image Finset.natOrderIsoPNat) (hK_ne.image _),
        fun x ↦ ?_⟩, rfl⟩
    change x ∈ M ↔ ∃ p ∈ K.image Finset.natOrderIsoPNat, x ∈ H p
    rw [hMK x]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨n, hnK, hxHn⟩
      exact ⟨Finset.natOrderIsoPNat n, ⟨n, hnK, rfl⟩, hxHn⟩
    · rintro ⟨p, ⟨n, hnK, rfl⟩, hxHn⟩
      exact ⟨n, hnK, hxHn⟩

private lemma toFinset_image_finiteUnionsFin {r : ℕ+}
    (H : Fin r → Semigroup.NonemptyFinset ℕ+) :
    (Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) ''
        finiteUnionsFin H =
      Finset.orderedFiniteUnionsFin (fun i : Fin r ↦ (H i).toFinset) := by
  ext M
  simp only [Set.mem_image, mem_finiteUnionsFin_iff, Finset.mem_orderedFiniteUnionsFin_iff]
  constructor
  · rintro ⟨L, ⟨K, hLK⟩, rfl⟩
    exact ⟨(K : Finset (Fin r)), K.nonempty, fun x ↦ hLK x⟩
  · rintro ⟨K, hK_ne, hMK⟩
    have hM_ne : M.Nonempty :=
      Finset.nonempty_of_mem_orderedFiniteUnionsFin (fun i ↦ (H i).nonempty)
        (Finset.mem_orderedFiniteUnionsFin_iff.mpr ⟨K, hK_ne, hMK⟩)
    exact ⟨Semigroup.NonemptyFinset.mk' M hM_ne,
      ⟨Semigroup.NonemptyFinset.mk' K hK_ne, fun x ↦ hMK x⟩, rfl⟩

private lemma exists_isIPSet_image_subset_of_isFinsetIPSet {C : Set (Finset ℕ+)}
    (hC : C.IsFinsetIPSet) :
    ∃ B : Set (Semigroup.NonemptyFinset ℕ+),
      IsIPSet B ∧
      (Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' B ⊆ C := by
  obtain ⟨G, hG_ne, hG_ord, hG_sub⟩ := hC
  let H : ℕ+ → Semigroup.NonemptyFinset ℕ+ :=
    fun p ↦ Semigroup.NonemptyFinset.mk' (G (Finset.pnatOrderIsoNat p))
      (hG_ne (Finset.pnatOrderIsoNat p))
  have hH_ord : ∀ p : ℕ+, (H p).max' < (H (p + 1)).min' := by
    intro p
    have hp_succ : Finset.pnatOrderIsoNat (p + 1) = Finset.pnatOrderIsoNat p + 1 := by
      have hp_pos : 0 < (p : ℕ) := p.pos
      simp only [Finset.pnatOrderIsoNat_apply, PNat.add_coe, PNat.one_coe]
      omega
    refine (Finset.max'_lt_min'_iff (H p).nonempty (H (p + 1)).nonempty).mpr fun x hx y hy ↦ ?_
    change x ∈ G (Finset.pnatOrderIsoNat p) at hx
    change y ∈ G (Finset.pnatOrderIsoNat (p + 1)) at hy
    rw [hp_succ] at hy
    exact hG_ord (Finset.pnatOrderIsoNat p) x hx y hy
  have hG_eq : (fun n : ℕ ↦ (H (Finset.natOrderIsoPNat n)).toFinset) = G := by
    ext n x
    have hn_eq : Finset.pnatOrderIsoNat (Finset.natOrderIsoPNat n) = n :=
      Finset.pnatOrderIsoNat.apply_symm_apply n
    change x ∈ G (Finset.pnatOrderIsoNat (Finset.natOrderIsoPNat n)) ↔ x ∈ G n
    rw [hn_eq]
  refine ⟨finiteUnionsSeq H, isIPSet_iff.mpr ⟨H, hH_ord, rfl⟩, ?_⟩
  rw [toFinset_image_finiteUnionsSeq, hG_eq]
  exact hG_sub

private lemma exists_isIPrSet_image_subset_of_isFinsetIPrSet {r : ℕ+} {C : Set (Finset ℕ+)}
    (hC : C.IsFinsetIPrSet (r : ℕ)) :
    ∃ B : Set (Semigroup.NonemptyFinset ℕ+),
      IsIPrSet r B ∧
      (Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' B ⊆ C := by
  obtain ⟨G, hG_ne, hG_ord, hG_sub⟩ := hC
  let H : Fin r → Semigroup.NonemptyFinset ℕ+ :=
    fun i ↦ Semigroup.NonemptyFinset.mk' (G i) (hG_ne i)
  have hstep : ∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min' :=
    fun i hi ↦ (Finset.max'_lt_min'_iff (H i).nonempty (H ⟨i.1 + 1, hi⟩).nonempty).mpr
      (hG_ord i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1))
  refine ⟨finiteUnionsFin H, isIPrSet_iff.mpr ⟨H, hstep, rfl⟩, ?_⟩
  rw [toFinset_image_finiteUnionsFin]
  exact hG_sub

/-- A subset $A \subseteq \mathbb{N}_+$ satisfies `IsPiecewiseSyndetic` if and only if it satisfies
`Set.IsAddPiecewiseSyndeticSet`. -/
theorem isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet {A : Set ℕ+} :
    IsPiecewiseSyndetic A ↔ Set.IsAddPiecewiseSyndeticSet A := by
  rw [isPiecewiseSyndetic_iff, Set.isAddPiecewiseSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨y₀, hy₀⟩ := hF {1}
    obtain ⟨t₀, ht₀F, _⟩ := hy₀ 1 (Finset.mem_singleton_self 1)
    refine ⟨F, ⟨t₀, ht₀F⟩, Set.isAddThickSet_iff.mpr fun G ↦ ?_⟩
    obtain ⟨y, hy⟩ := hF G
    refine ⟨y, fun g hg ↦ ?_⟩
    obtain ⟨t, htF, hmem⟩ := hy g hg
    exact Set.mem_iUnion₂.mpr ⟨t, htF, Set.mem_leftAddPreimageSet_iff.mpr hmem⟩
  · rintro ⟨F, _, hT⟩
    rw [Set.isAddThickSet_iff] at hT
    refine ⟨F, fun G ↦ ?_⟩
    obtain ⟨y, hy⟩ := hT G
    refine ⟨y, fun g hg ↦ ?_⟩
    obtain ⟨t, htF, hmem⟩ := Set.mem_iUnion₂.mp (hy g hg)
    exact ⟨t, htF, Set.mem_leftAddPreimageSet_iff.mp hmem⟩

/-- The image of an $\mathrm{IP}$-set in $\mathcal{P}_f(\mathbb{N}_+)$ under `toFinset` is a
finset $\mathrm{IP}$-set in `Finset ℕ+`. -/
theorem IsIPSet.isFinsetIPSet_image {A : Set (Semigroup.NonemptyFinset ℕ+)}
    (hA : IsIPSet A) :
    Set.IsFinsetIPSet
      ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' A) := by
  obtain ⟨H, hH_ord, rfl⟩ := isIPSet_iff.mp hA
  rw [toFinset_image_finiteUnionsSeq]
  refine ⟨fun n : ℕ ↦ (H (Finset.natOrderIsoPNat n)).toFinset,
    fun n ↦ (H (Finset.natOrderIsoPNat n)).nonempty, fun n x hx y hy ↦ ?_, Set.Subset.rfl⟩
  have hlt := hH_ord (Finset.natOrderIsoPNat n)
  have hsucc : Finset.natOrderIsoPNat (n + 1) = Finset.natOrderIsoPNat n + 1 := Subtype.ext rfl
  rw [← hsucc] at hlt
  exact (Finset.max'_lt_min'_iff (H (Finset.natOrderIsoPNat n)).nonempty
    (H (Finset.natOrderIsoPNat (n + 1))).nonempty).mp hlt x hx y hy

/-- The `toFinset`-image of $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is a finset
$\mathrm{IP}$-set in `Finset ℕ+` if and only if $A$ contains an $\mathrm{IP}$-set. -/
theorem isFinsetIPSet_image_iff_exists_subset {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    Set.IsFinsetIPSet
        ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' A) ↔
      ∃ B ⊆ A, IsIPSet B := by
  constructor
  · intro hA
    obtain ⟨B, hB, hsub⟩ := exists_isIPSet_image_subset_of_isFinsetIPSet hA
    exact ⟨B, (Set.image_subset_image_iff Subtype.coe_injective).mp hsub, hB⟩
  · rintro ⟨B, hBA, hB⟩
    exact hB.isFinsetIPSet_image.mono (Set.image_mono hBA)

/-- The image of an $\mathrm{IP}_r$-set in $\mathcal{P}_f(\mathbb{N}_+)$ under `toFinset` is a
finset $\mathrm{IP}_r$-set in `Finset ℕ+`. -/
theorem IsIPrSet.isFinsetIPrSet_image {r : ℕ+} {B : Set (Semigroup.NonemptyFinset ℕ+)}
    (hB : IsIPrSet r B) :
    Set.IsFinsetIPrSet (r : ℕ)
      ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' B) := by
  obtain ⟨H, hstep, rfl⟩ := isIPrSet_iff.mp hB
  rw [toFinset_image_finiteUnionsFin]
  exact ⟨fun i : Fin r ↦ (H i).toFinset, fun i ↦ (H i).nonempty,
    fin_forall_lt_of_succ_lt H hstep, Set.Subset.rfl⟩

/-- The `toFinset`-image of $B \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is a finset
$\mathrm{IP}_r$-set in `Finset ℕ+` if and only if $B$ contains an $\mathrm{IP}_r$-set. -/
theorem isFinsetIPrSet_image_iff_exists_subset {r : ℕ+}
    {B : Set (Semigroup.NonemptyFinset ℕ+)} :
    Set.IsFinsetIPrSet (r : ℕ)
        ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' B) ↔
      ∃ B' ⊆ B, IsIPrSet r B' := by
  constructor
  · intro hB
    obtain ⟨B', hB', hsub⟩ := exists_isIPrSet_image_subset_of_isFinsetIPrSet hB
    exact ⟨B', (Set.image_subset_image_iff Subtype.coe_injective).mp hsub, hB'⟩
  · rintro ⟨B', hB'B, hB'⟩
    exact hB'.isFinsetIPrSet_image.mono (Set.image_mono hB'B)

/-- A subset $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an $\mathrm{IP}^*$-set if and only if
its `toFinset`-image is a finset $\mathrm{IP}^*$-set in `Finset ℕ+`. -/
theorem isIPStar_iff_isFinsetIPStar {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPStar A ↔
      Set.IsFinsetIPStar
        ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' A) := by
  rw [isIPStar_iff, Set.isFinsetIPStar_iff]
  constructor
  · intro hA C hC
    obtain ⟨B, hB, hBC⟩ := exists_isIPSet_image_subset_of_isFinsetIPSet hC
    obtain ⟨L, hLA, hLB⟩ := hA hB
    exact ⟨L.toFinset, ⟨L, hLA, rfl⟩, hBC ⟨L, hLB, rfl⟩⟩
  · intro hA B hB
    obtain ⟨_, ⟨L₁, hL₁, rfl⟩, ⟨L₂, hL₂, hEq⟩⟩ := hA hB.isFinsetIPSet_image
    exact ⟨L₁, hL₁, Subtype.coe_injective hEq.symm ▸ hL₂⟩

/-- A subset $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an $\mathrm{IP}_r^*$-set if and only
if its `toFinset`-image is a finset $\mathrm{IP}_r^*$-set in `Finset ℕ+`. -/
theorem isIPrStar_iff_isFinsetIPrStar {r : ℕ+} {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPrStar r A ↔
      Set.IsFinsetIPrStar (r : ℕ)
        ((Semigroup.NonemptyFinset.toFinset : Semigroup.NonemptyFinset ℕ+ → Finset ℕ+) '' A) := by
  rw [isIPrStar_iff, Set.isFinsetIPrStar_iff]
  constructor
  · intro hA C hC
    obtain ⟨B, hB, hBC⟩ := exists_isIPrSet_image_subset_of_isFinsetIPrSet hC
    obtain ⟨L, hLA, hLB⟩ := hA hB
    exact ⟨L.toFinset, ⟨L, hLA, rfl⟩, hBC ⟨L, hLB, rfl⟩⟩
  · intro hA B hB
    obtain ⟨_, ⟨L₁, hL₁, rfl⟩, ⟨L₂, hL₂, hEq⟩⟩ := hA hB.isFinsetIPrSet_image
    exact ⟨L₁, hL₁, Subtype.coe_injective hEq.symm ▸ hL₂⟩

/-- **Bergelson--Robertson quantitative $\mathrm{IP}_r^*$ intersection theorem** on
$\mathcal{P}_f(\mathbb{N}_+)$: for all $r, s \in \mathbb{N}_+$, there exists $l \in \mathbb{N}_+$
such that the intersection of any $\mathrm{IP}_r^*$-set and $\mathrm{IP}_s^*$-set in
$\mathcal{P}_f(\mathbb{N}_+)$ is an $\mathrm{IP}_l^*$-set. -/
theorem exists_iprStar_inter (r s : ℕ+) :
    ∃ l : ℕ+, ∀ A B : Set (Semigroup.NonemptyFinset ℕ+),
      IsIPrStar r A → IsIPrStar s B → IsIPrStar l (A ∩ B) := by
  obtain ⟨l, hl⟩ := Set.exists_isFinsetIPrStar_inter_pnat r s
  refine ⟨l, fun A B hA hB ↦ ?_⟩
  rw [isIPrStar_iff_isFinsetIPrStar] at hA hB ⊢
  exact (Set.image_inter Subtype.coe_injective) ▸ hl _ _ hA hB

end Papers.arxiv_2402_09053
