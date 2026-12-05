module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01415.Defs
public import PaperLib.Combinatorics.Enumerative.Composition

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Extended Bijection and Subset Enumeration for Colored Cycles

This module formalizes the subset bijection extension and counting formulas from Section 3 of
Holden Mui, *Coalescence Probabilities of Cycle Products*
(`arXiv:2409.01415`):

- `lemma_extendedbijection`: explicit bijection between $t$-colored $k$-subsets of $r$-colored
  $n$-cycles and dependent pairs consisting of a $t$-colored $k$-subset of an $r$-colored
  $n$-strip together with a prescribed-multiplicity $(s_1, \dots, s_r)$-colored $n$-cycle.
- `lemma_coloredstrip`: explicit bijection between $t$-colored $k$-subsets of $r$-colored
  $n$-strips and triples consisting of an $(r+k)$-colored $(n+t)$-strip, a $t$-element subset of
  colors `Fin r`, and a $t$-colored $k$-strip.
- `card_coloredStrip` and `card_coloredCycleSubset_of_seq`: exact enumeration of $r$-colored
  $n$-strips as $\binom{n-1}{r-1}$ and of $t$-colored $k$-subsets of $r$-colored $n$-cycles as
  $\binom{n+t-1}{r+k-1}\binom{r}{t}\binom{k-1}{t-1}\frac{n!}{n-r+1}$.

## Main declarations

- `Papers.arxiv_2409_01415.lemma_extendedbijection`: bijection decomposing `ColoredCycleSubset`
  into `ColoredStripSubset` and `SeqColoredCycle`.
- `Papers.arxiv_2409_01415.lemma_coloredstrip`: box-insertion and prefix-count bijection for
  `ColoredStripSubset`.
- `Papers.arxiv_2409_01415.card_coloredStrip`: cardinality of `ColoredStrip m c`.
- `Papers.arxiv_2409_01415.card_coloredCycleSubset_of_seq`: cardinality of
  `ColoredCycleSubset n r k t` given the prescribed-multiplicity cycle count.

## Source correspondence

- `main.tex`:
  - `\label{lemma:extendedbijection}`: `lemma_extendedbijection`.
  - `\label{lemma:coloredstrip}`: `lemma_coloredstrip`.
  - `\label{corollary:coloredcyclesubset}`: `card_coloredStrip`, `card_coloredCycleSubset_of_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_01415

open Equiv Finset

section StripAndPosSeq

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

private lemma fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) : HEq (Fin.cast h x) x := by
  subst h
  rfl

private lemma sum_fin_cast_eq {a b : ℕ} (h : a = b) (f : Fin a → ℕ) :
    (∑ x : Fin a, f x) = ∑ y : Fin b, f (Fin.cast h.symm y) := by
  subst h
  rfl

private def sigmaFinSuccEquiv {r : ℕ} (s : Fin (r + 1) → ℕ) :
    (Σ i : Fin (r + 1), Fin (s i)) ≃ Fin (s 0) ⊕ Σ i : Fin r, Fin (s i.succ) where
  toFun p :=
    Fin.cases (fun j ↦ Sum.inl j) (fun i j ↦ Sum.inr ⟨i, j⟩) p.1 p.2
  invFun
    | Sum.inl j => ⟨0, j⟩
    | Sum.inr ⟨i, j⟩ => ⟨i.succ, j⟩
  left_inv := fun ⟨i, j⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i j
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

private def sigmaFinEquiv : {r : ℕ} → (s : Fin r → ℕ) →
    (Σ i : Fin r, Fin (s i)) ≃ Fin (∑ i : Fin r, s i)
  | 0, _ =>
    { toFun := fun p ↦ Fin.elim0 p.1
      invFun := fun x ↦ Fin.elim0 x
      left_inv := fun p ↦ Fin.elim0 p.1
      right_inv := fun x ↦ Fin.elim0 x }
  | _ + 1, s =>
    ((sigmaFinSuccEquiv s).trans
      (Equiv.sumCongr (Equiv.refl _) (sigmaFinEquiv fun i ↦ s i.succ))).trans
      (finSumFinEquiv.trans (finCastEquiv (Fin.sum_univ_succ s).symm))

private lemma sigmaFinEquiv_apply_val :
    {r : ℕ} → (s : Fin r → ℕ) → (p : Σ i : Fin r, Fin (s i)) →
    ((sigmaFinEquiv s) p).1 = (∑ j ∈ Finset.Iio p.1, s j) + p.2.1
  | 0, _, p => Fin.elim0 p.1
  | n + 1, s, ⟨i, j⟩ => by
    refine Fin.cases ?_ ?_ i j
    · intro j₀
      simp [sigmaFinEquiv, sigmaFinSuccEquiv, finCastEquiv]
    · intro i₀ j₀
      have ih := sigmaFinEquiv_apply_val (fun k ↦ s k.succ) ⟨i₀, j₀⟩
      let succEmb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
      have hIio : Finset.Iio i₀.succ = insert 0 ((Finset.Iio i₀).map succEmb) := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [succEmb]
        · intro k₀
          simp [succEmb, Fin.succ_lt_succ_iff]
      have hsum : (∑ m ∈ Finset.Iio i₀.succ, s m) = s 0 + ∑ m ∈ Finset.Iio i₀, s m.succ := by
        rw [hIio, Finset.sum_insert (by simp [succEmb]), Finset.sum_map]
        rfl
      simp only [sigmaFinEquiv, sigmaFinSuccEquiv, finCastEquiv, Equiv.trans_apply,
        Fin.cases_succ, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr,
        finSumFinEquiv_apply_right, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd]
      rw [ih, hsum, add_assoc]

private lemma sigmaFinEquiv_lt_of_fst_lt {r : ℕ} (s : Fin r → ℕ)
    {p q : Σ i : Fin r, Fin (s i)} (hlt : p.1 < q.1) :
    (sigmaFinEquiv s p).1 < (sigmaFinEquiv s q).1 := by
  rw [sigmaFinEquiv_apply_val, sigmaFinEquiv_apply_val]
  have hsub : insert p.1 (Finset.Iio p.1) ⊆ Finset.Iio q.1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_Iio] at hx ⊢
    rcases hx with rfl | hx
    · exact hlt
    · exact hx.trans hlt
  have hsum := Finset.sum_le_sum_of_subset (f := s) hsub
  rw [Finset.sum_insert (by simp)] at hsum
  have hp2 := p.2.2
  omega

private lemma sigmaFinEquiv_symm_fst_mono {r : ℕ} (s : Fin r → ℕ) :
    Monotone fun x : Fin (∑ i : Fin r, s i) ↦ ((sigmaFinEquiv s).symm x).1 := by
  intro x y hxy
  by_contra hnot
  push Not at hnot
  have hlt := sigmaFinEquiv_lt_of_fst_lt s hnot
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
  exact not_lt_of_ge hxy hlt

private abbrev PosSeq (n r : ℕ) : Type :=
  {s : Fin r → ℕ // (∀ i : Fin r, 1 ≤ s i) ∧ ∑ i : Fin r, s i = n}

private def stripOfPosSeq {n r : ℕ} (s : PosSeq n r) : ColoredStrip n r where
  color x := ((sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)).1
  monotone_color _ _ hxy := sigmaFinEquiv_symm_fst_mono s.1 hxy
  surjective_color i :=
    ⟨Fin.cast s.2.2 (sigmaFinEquiv s.1 ⟨i, ⟨0, s.2.1 i⟩⟩), by simp⟩

private lemma stripOfPosSeq_counts {n r : ℕ} (s : PosSeq n r) :
    (stripOfPosSeq s).counts = s.1 := by
  classical
  ext i
  change (Finset.univ.filter fun x : Fin n ↦
    ((sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)).1 = i).card = s.1 i
  rw [← Finset.card_fin (s.1 i)]
  symm
  refine Finset.card_bij (s := Finset.univ)
    (t := Finset.univ.filter fun x : Fin n ↦
      ((sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)).1 = i)
    (fun (j : Fin (s.1 i)) _ ↦ Fin.cast s.2.2 (sigmaFinEquiv s.1 ⟨i, j⟩)) ?_ ?_ ?_
  · intro j _
    simp
  · intro j₁ _ j₂ _ h
    have h1 := (sigmaFinEquiv s.1).injective (Fin.cast_injective s.2.2 h)
    exact eq_of_heq (Sigma.mk.inj h1).2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    set p := (sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)
    have hxi : s.1 p.1 = s.1 i := congrArg s.1 hx
    refine ⟨Fin.cast hxi p.2, Finset.mem_univ _, ?_⟩
    have hp : (⟨i, Fin.cast hxi p.2⟩ : Σ k : Fin r, Fin (s.1 k)) = p :=
      Sigma.ext hx.symm (fin_cast_heq hxi p.2)
    rw [hp]
    simp [p]

private lemma card_filter_lt_of_monotone {n r : ℕ} (f : Fin n → Fin r)
    (i : Fin r) :
    (Finset.univ.filter fun x : Fin n ↦ f x < i).card =
      ∑ j ∈ Finset.Iio i, (Finset.univ.filter fun x : Fin n ↦ f x = j).card := by
  classical
  have heq : (Finset.univ.filter fun x : Fin n ↦ f x < i) =
      (Finset.Iio i).biUnion (fun j ↦ Finset.univ.filter fun x : Fin n ↦ f x = j) := by
    ext x
    simp
  rw [heq, Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma filter_lt_eq_Iio_of_monotone {n r : ℕ} {f : Fin n → Fin r} (hf : Monotone f)
    (i : Fin r) :
    (Finset.univ.filter fun x : Fin n ↦ f x < i) =
      Finset.univ.filter fun x : Fin n ↦ x.1 <
        ∑ j ∈ Finset.Iio i, (Finset.univ.filter fun y : Fin n ↦ f y = j).card := by
  classical
  set A := Finset.univ.filter fun x : Fin n ↦ f x < i
  set B := Finset.univ.filter fun x : Fin n ↦ x.1 < A.card
  have hsub : A ⊆ B := by
    intro x hx
    have hIic : Finset.Iic x ⊆ A := by
      intro y hy
      simp only [Finset.mem_Iic] at hy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_le_of_lt (hf hy) hx
    have hcard : (Finset.Iic x).card ≤ A.card := Finset.card_le_card hIic
    rw [Fin.card_Iic] at hcard
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hAle : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  have hBcard : B.card = A.card := by
    rw [← Finset.card_fin A.card]
    symm
    refine Finset.card_bij (s := Finset.univ) (t := B)
      (fun (k : Fin A.card) _ ↦ (⟨k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro k _
      simp [B]
    · intro k₁ _ k₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro x hx
      have hxlt : x.1 < A.card := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x.1, hxlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← card_filter_lt_of_monotone f i]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hBcard)

private lemma stripOfPosSeq_counts_eq {n r : ℕ} (S : ColoredStrip n r) :
    stripOfPosSeq ⟨S.counts, S.counts_pos, S.sum_counts⟩ = S := by
  ext x
  set S' := stripOfPosSeq ⟨S.counts, S.counts_pos, S.sum_counts⟩
  have hcnt : S'.counts = S.counts := stripOfPosSeq_counts ⟨S.counts, S.counts_pos, S.sum_counts⟩
  have hlt : ∀ i : Fin r, S'.color x < i ↔ S.color x < i := by
    intro i
    have h1 := filter_lt_eq_Iio_of_monotone S'.monotone_color i
    have h2 := filter_lt_eq_Iio_of_monotone S.monotone_color i
    have hc : (∑ j ∈ Finset.Iio i, (Finset.univ.filter fun y : Fin n ↦ S'.color y = j).card) =
        ∑ j ∈ Finset.Iio i, (Finset.univ.filter fun y : Fin n ↦ S.color y = j).card := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrFun hcnt j
    rw [hc] at h1
    have hmem : x ∈ Finset.univ.filter (fun y : Fin n ↦ S'.color y < i) ↔
        x ∈ Finset.univ.filter (fun y : Fin n ↦ S.color y < i) := by
      rw [h1, h2]
    simpa [S'] using hmem
  refine le_antisymm ?_ ?_
  · by_contra hnot
    push Not at hnot
    exact lt_irrefl _ ((hlt (S'.color x)).mpr hnot)
  · by_contra hnot
    push Not at hnot
    exact lt_irrefl _ ((hlt (S.color x)).mp hnot)

private noncomputable def coloredStripEquivPosSeq (n r : ℕ) : ColoredStrip n r ≃ PosSeq n r where
  toFun S := ⟨S.counts, S.counts_pos, S.sum_counts⟩
  invFun s := stripOfPosSeq s
  left_inv S := stripOfPosSeq_counts_eq S
  right_inv s := Subtype.ext (stripOfPosSeq_counts s)

end StripAndPosSeq

section ExtendedBijection

private noncomputable def colorCounts {n r : ℕ} (c : Fin n → Fin r) (i : Fin r) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin n ↦ c x = i).card

private lemma sum_colorCounts {n r : ℕ} (c : Fin n → Fin r) :
    ∑ i : Fin r, colorCounts c i = n := by
  classical
  simp only [colorCounts]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma colorCounts_pos {n r : ℕ} {c : Fin n → Fin r} (hc : Function.Surjective c)
    (i : Fin r) : 1 ≤ colorCounts c i := by
  classical
  obtain ⟨x, hx⟩ := hc i
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

private noncomputable def fiberSortEquiv {n r : ℕ} (c : Fin n → Fin r) : Equiv.Perm (Fin n) := by
  classical
  let e1 : Fin n ≃ Σ i : Fin r, {x : Fin n // x ∈ Finset.univ.filter fun y : Fin n ↦ c y = i} :=
    { toFun := fun x ↦ ⟨c x, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨x, hx⟩⟩ ↦ by
        have hxi : c x = i := (Finset.mem_filter.mp hx).2
        subst hxi
        rfl }
  let e2 : (Σ i : Fin r, {x : Fin n // x ∈ Finset.univ.filter fun y : Fin n ↦ c y = i}) ≃
      (Σ i : Fin r, Fin (colorCounts c i)) :=
    Equiv.sigmaCongrRight fun i ↦
      ((Finset.univ.filter fun y : Fin n ↦ c y = i).orderIsoOfFin rfl).toEquiv.symm
  exact (e1.trans e2).trans ((sigmaFinEquiv (colorCounts c)).trans
    (finCastEquiv (sum_colorCounts c)))

private lemma stripOfPosSeq_color_fiberSortEquiv {n r : ℕ} {c : Fin n → Fin r}
    (hc : Function.Surjective c) (x : Fin n) :
    (stripOfPosSeq ⟨colorCounts c, colorCounts_pos hc, sum_colorCounts c⟩).color
      (fiberSortEquiv c x) = c x := by
  classical
  dsimp only [stripOfPosSeq, fiberSortEquiv]
  simp only [Equiv.trans_apply, finCastEquiv, Equiv.coe_fn_mk, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply]
  rfl

private noncomputable def extendedBijectionTo {n r k t : ℕ} (S : ColoredCycleSubset n r k t) :
    (p : ColoredStripSubset n r k t) × SeqColoredCycle n r p.strip.counts :=
  let c := S.cycle.color
  let s : PosSeq n r := ⟨colorCounts c, colorCounts_pos S.cycle.surjective_color,
    sum_colorCounts c⟩
  let strip := stripOfPosSeq s
  let σ : Equiv.Perm (Fin n) := fiberSortEquiv c
  let p : ColoredStripSubset n r k t :=
    { strip := strip
      subset := S.subset.map σ.toEmbedding
      card_subset := by rw [Finset.card_map, S.card_subset]
      card_image_color := by
        have himg : (S.subset.map σ.toEmbedding).image strip.color = S.subset.image c := by
          ext col
          simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, (stripOfPosSeq_color_fiberSortEquiv S.cycle.surjective_color x).symm⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨σ x, ⟨x, hx, rfl⟩,
              stripOfPosSeq_color_fiberSortEquiv S.cycle.surjective_color x⟩
        rw [himg, S.card_image_color] }
  let seq : SeqColoredCycle n r p.strip.counts :=
    { cycle := S.cycle
      color_card := fun i ↦ by
        have hcnt : p.strip.counts = colorCounts c := stripOfPosSeq_counts s
        rw [hcnt]
        rfl }
  ⟨p, seq⟩

private noncomputable def extendedBijectionInv {n r k t : ℕ}
    (q : (p : ColoredStripSubset n r k t) × SeqColoredCycle n r p.strip.counts) :
    ColoredCycleSubset n r k t :=
  let c := q.2.cycle.color
  let s : PosSeq n r := ⟨colorCounts c, colorCounts_pos q.2.cycle.surjective_color,
    sum_colorCounts c⟩
  let σ : Equiv.Perm (Fin n) := fiberSortEquiv c
  have hstrip : stripOfPosSeq s = q.1.strip := by
    have hs_eq : s = ⟨q.1.strip.counts, q.1.strip.counts_pos, q.1.strip.sum_counts⟩ :=
      Subtype.ext (funext fun i ↦ q.2.color_card i)
    rw [hs_eq]
    exact stripOfPosSeq_counts_eq q.1.strip
  { cycle := q.2.cycle
    subset := q.1.subset.map σ.symm.toEmbedding
    card_subset := by rw [Finset.card_map, q.1.card_subset]
    card_image_color := by
      have himg : (q.1.subset.map σ.symm.toEmbedding).image c =
          q.1.subset.image q.1.strip.color := by
        ext col
        simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          refine ⟨y, hy, ?_⟩
          have hcol := stripOfPosSeq_color_fiberSortEquiv q.2.cycle.surjective_color (σ.symm y)
          rw [σ.apply_symm_apply, hstrip] at hcol
          exact hcol
        · rintro ⟨y, hy, rfl⟩
          refine ⟨σ.symm y, ⟨y, hy, rfl⟩, ?_⟩
          have hcol := stripOfPosSeq_color_fiberSortEquiv q.2.cycle.surjective_color (σ.symm y)
          rw [σ.apply_symm_apply, hstrip] at hcol
          exact hcol.symm
      rw [himg, q.1.card_image_color] }

/-- Bijection between $t$-colored $k$-subsets of an $r$-colored $n$-cycle and dependent pairs
consisting of a $t$-colored $k$-subset of an $r$-colored $n$-strip together with an
$(s_1, \dots, s_r)$-colored $n$-cycle having the same color multiplicities as the strip. -/
noncomputable def lemma_extendedbijection (n r k t : ℕ) :
    ColoredCycleSubset n r k t ≃
      (p : ColoredStripSubset n r k t) × SeqColoredCycle n r p.strip.counts where
  toFun := extendedBijectionTo
  invFun := extendedBijectionInv
  left_inv S := by
    ext1
    · rfl
    · ext x
      simp [extendedBijectionTo, extendedBijectionInv]
  right_inv q := by
    obtain ⟨p, seq⟩ := q
    set c := seq.cycle.color
    have hs_eq : (⟨p.strip.counts, p.strip.counts_pos, p.strip.sum_counts⟩ : PosSeq n r) =
        ⟨colorCounts c, colorCounts_pos seq.cycle.surjective_color, sum_colorCounts c⟩ :=
      Subtype.ext (funext fun i ↦ (seq.color_card i).symm)
    have hstrip : p.strip = stripOfPosSeq
        ⟨colorCounts c, colorCounts_pos seq.cycle.surjective_color, sum_colorCounts c⟩ :=
      (stripOfPosSeq_counts_eq p.strip).symm.trans (congrArg stripOfPosSeq hs_eq)
    have hp : p = (extendedBijectionTo (extendedBijectionInv ⟨p, seq⟩)).1 := by
      dsimp only [extendedBijectionTo, extendedBijectionInv]
      ext1
      · exact hstrip
      · ext x
        simp
    rcases hq' : extendedBijectionTo (extendedBijectionInv ⟨p, seq⟩) with ⟨p', seq'⟩
    have hp1 : p' = p := (congrArg Sigma.fst hq').symm.trans hp.symm
    subst p'
    have hcyc' : seq'.cycle = seq.cycle := congrArg (fun r ↦ r.2.cycle) hq'.symm
    exact congrArg (Sigma.mk p) (SeqColoredCycle.ext hcyc')

end ExtendedBijection

section ColoredStripBijection

private lemma orderIsoOfFin_range_eq {m a : ℕ} {B : Finset (Fin m)} (hB : B.card = a)
    (f : Fin a → Fin m) (hf : StrictMono f) (himg : Finset.univ.image f = B) (j : Fin a) :
    (B.orderIsoOfFin hB j).1 = f j := by
  let toB : Fin a → B := fun i ↦
    ⟨f i, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hsurj : Function.Surjective toB := by
    rintro ⟨x, hx⟩
    rw [← himg, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact ⟨k, rfl⟩
  let iso : Fin a ≃o B :=
    RelIso.ofSurjective ⟨⟨toB, fun _ _ h ↦ hf.injective (Subtype.mk.inj h)⟩,
      fun {_ _} ↦ hf.le_iff_le⟩ hsurj
  have heq : B.orderIsoOfFin hB = iso := Subsingleton.elim _ _
  exact congrArg Subtype.val (congrArg (fun g : Fin a ≃o B ↦ g j) heq)

private def finsetBoundary {m a : ℕ} {B : Finset (Fin m)} (hB : B.card = a)
    (j : Fin (a + 2)) : ℕ :=
  if hj0 : j.1 = 0 then 0
  else if h : j.1 ≤ a then
    ((B.orderIsoOfFin hB ⟨j.1 - 1,
      Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hj0)
        ((Nat.lt_succ_of_le h).trans_eq (Nat.add_comm a 1))⟩).1).1 + 1
  else m + 1

private lemma finsetBoundary_strictMono {m a : ℕ} {B : Finset (Fin m)} (hB : B.card = a) :
    StrictMono (finsetBoundary hB) := by
  intro j₁ j₂ hlt
  have hj1lt := j₁.2
  have hj2lt := j₂.2
  have hval : j₁.1 < j₂.1 := hlt
  simp only [finsetBoundary]
  by_cases hj1 : j₁.1 = 0
  · have hj2 : j₂.1 ≠ 0 := by omega
    simp only [hj1, hj2, ↓reduceDIte]
    split_ifs
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
  · have hj2 : j₂.1 ≠ 0 := by omega
    simp only [hj1, hj2, ↓reduceDIte]
    split_ifs with h1 h2 h2
    · have hidx :
          (⟨j₁.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hj1)
            ((Nat.lt_succ_of_le h1).trans_eq (Nat.add_comm a 1))⟩ : Fin a) <
          ⟨j₂.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hj2)
            ((Nat.lt_succ_of_le h2).trans_eq (Nat.add_comm a 1))⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      have hord := (B.orderIsoOfFin hB).strictMono hidx
      exact Nat.succ_lt_succ hord
    · exact Nat.succ_lt_succ ((B.orderIsoOfFin hB _).1.2)
    · omega
    · omega

private lemma sum_finsetBoundary_diff {m a : ℕ} {B : Finset (Fin m)} (hB : B.card = a) :
    ∀ n (hn : n ≤ a + 1),
      (∑ j : Fin n,
        (finsetBoundary hB ⟨j.1 + 1, by omega⟩ - finsetBoundary hB ⟨j.1, by omega⟩)) =
        finsetBoundary hB ⟨n, by omega⟩
  | 0, _ => by simp [finsetBoundary]
  | n + 1, hn => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_finsetBoundary_diff hB n (by omega)
    have hsimp : (∑ x : Fin n,
        (finsetBoundary hB ⟨(x.castSucc).1 + 1, by omega⟩ -
          finsetBoundary hB ⟨(x.castSucc).1, by omega⟩)) =
        finsetBoundary hB ⟨n, by omega⟩ := ih
    rw [hsimp]
    have hle : finsetBoundary hB ⟨n, by omega⟩ ≤ finsetBoundary hB ⟨n + 1, by omega⟩ :=
      (finsetBoundary_strictMono hB).monotone (Fin.le_def.mpr (by simp))
    simp only [Fin.val_last]
    omega

private def posSeqPsum {m a : ℕ} (b : PosSeq (m + 1) (a + 1)) (j : Fin (a + 2)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (a + 1) ↦ l.1 < j.1), b.1 l

private lemma posSeqPsum_zero {m a : ℕ} (b : PosSeq (m + 1) (a + 1)) :
    posSeqPsum b 0 = 0 := by
  simp [posSeqPsum]

private lemma posSeqPsum_succ {m a : ℕ} (b : PosSeq (m + 1) (a + 1)) (j : Fin (a + 1)) :
    posSeqPsum b j.succ = posSeqPsum b j.castSucc + b.1 j := by
  simp only [posSeqPsum, Fin.val_succ, Fin.val_castSucc]
  have hfilt : (Finset.univ.filter fun l : Fin (a + 1) ↦ l.1 < j.1 + 1) =
      insert j (Finset.univ.filter fun l : Fin (a + 1) ↦ l.1 < j.1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma posSeqPsum_last {m a : ℕ} (b : PosSeq (m + 1) (a + 1)) :
    posSeqPsum b (Fin.last (a + 1)) = m + 1 := by
  have hfilt : (Finset.univ.filter fun l : Fin (a + 1) ↦ l.1 < (Fin.last (a + 1)).1) =
      Finset.univ := by
    ext l
    have hl := l.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hl⟩
  simp only [posSeqPsum, hfilt]
  exact b.2.2

private lemma posSeqPsum_strictMono {m a : ℕ} (b : PosSeq (m + 1) (a + 1)) :
    StrictMono (posSeqPsum b) := by
  intro j₁ j₂ hlt
  have hj1lt := j₁.2
  have hj2lt := j₂.2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
  induction d generalizing j₂ with
  | zero =>
    have hj : j₂ = (⟨j₁.1, by omega⟩ : Fin (a + 1)).succ := Fin.ext (by simp; omega)
    rw [hj, posSeqPsum_succ]
    have hb := b.2.1 ⟨j₁.1, by omega⟩
    have hcs : (⟨j₁.1, by omega⟩ : Fin (a + 1)).castSucc = j₁ := Fin.ext rfl
    rw [hcs]
    omega
  | succ d ih =>
    have hmid_lt : j₁.1 + d + 1 < a + 2 := by omega
    have hlt1 : j₁ < ⟨j₁.1 + d + 1, hmid_lt⟩ := Fin.lt_def.mpr (by dsimp; omega)
    have hih := ih hlt1 hmid_lt rfl
    have hj2_eq : j₂ = (⟨j₁.1 + d + 1, by omega⟩ : Fin (a + 1)).succ := Fin.ext (by simp; omega)
    rw [hj2_eq, posSeqPsum_succ]
    have hcs : (⟨j₁.1 + d + 1, by omega⟩ : Fin (a + 1)).castSucc =
        ⟨j₁.1 + d + 1, hmid_lt⟩ := Fin.ext rfl
    rw [hcs]
    have hb := b.2.1 ⟨j₁.1 + d + 1, by omega⟩
    omega

private noncomputable def finsetCardEquivPosSeq (m a : ℕ) :
    {B : Finset (Fin m) // B.card = a} ≃ PosSeq (m + 1) (a + 1) where
  toFun B :=
    ⟨fun j : Fin (a + 1) ↦ finsetBoundary B.2 j.succ - finsetBoundary B.2 j.castSucc,
     fun j ↦ Nat.sub_pos_of_lt (finsetBoundary_strictMono B.2 (Fin.castSucc_lt_succ (i := j))),
     by
       have hsum := sum_finsetBoundary_diff B.2 (a + 1) le_rfl
       have hlast : finsetBoundary B.2 ⟨a + 1, by omega⟩ = m + 1 := by
         simp [finsetBoundary]
       rw [hlast] at hsum
       exact hsum⟩
  invFun b :=
    let f : Fin a → Fin m := fun j ↦
      ⟨posSeqPsum b ⟨j.1 + 1, by omega⟩ - 1, by
        have hj := j.2
        have hpos := posSeqPsum_strictMono b
          (Fin.lt_def.mpr (by dsimp; omega) :
            (0 : Fin (a + 2)) < ⟨j.1 + 1, by omega⟩)
        rw [posSeqPsum_zero] at hpos
        have hlt := posSeqPsum_strictMono b
          (Fin.lt_def.mpr (by dsimp; omega) :
            (⟨j.1 + 1, by omega⟩ : Fin (a + 2)) < Fin.last (a + 1))
        rw [posSeqPsum_last] at hlt
        omega⟩
    have hf : StrictMono f := fun j₁ j₂ hlt ↦ by
      have hj1 := j₁.2
      have hj2 := j₂.2
      have hval : j₁.1 < j₂.1 := hlt
      have hpos := posSeqPsum_strictMono b
        (Fin.lt_def.mpr (by dsimp; omega) :
          (0 : Fin (a + 2)) < ⟨j₁.1 + 1, by omega⟩)
      rw [posSeqPsum_zero] at hpos
      have hlt2 := posSeqPsum_strictMono b
        (Fin.lt_def.mpr (by dsimp; omega) :
          (⟨j₁.1 + 1, by omega⟩ : Fin (a + 2)) < ⟨j₂.1 + 1, by omega⟩)
      exact Fin.lt_def.mpr (by dsimp [f]; omega)
    ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
      Fintype.card_fin]⟩
  left_inv B := by
    let b0 : PosSeq (m + 1) (a + 1) :=
      ⟨fun l : Fin (a + 1) ↦ finsetBoundary B.2 l.succ - finsetBoundary B.2 l.castSucc,
       fun l ↦ Nat.sub_pos_of_lt (finsetBoundary_strictMono B.2 (Fin.castSucc_lt_succ (i := l))),
       by
         have hsum := sum_finsetBoundary_diff B.2 (a + 1) le_rfl
         have hlast : finsetBoundary B.2 ⟨a + 1, by omega⟩ = m + 1 := by
           simp [finsetBoundary]
         rw [hlast] at hsum
         exact hsum⟩
    have hps : ∀ k (hk : k ≤ a + 1),
        posSeqPsum b0 ⟨k, by omega⟩ = finsetBoundary B.2 ⟨k, by omega⟩ := by
      intro k hk
      induction k with
      | zero => simp [posSeqPsum_zero, finsetBoundary]
      | succ k ih =>
        have hstep : (⟨k + 1, by omega⟩ : Fin (a + 2)) = (⟨k, by omega⟩ : Fin (a + 1)).succ :=
          Fin.ext rfl
        rw [hstep, posSeqPsum_succ]
        have ih' := ih (by omega)
        have hle : finsetBoundary B.2 ⟨k, by omega⟩ ≤ finsetBoundary B.2 ⟨k + 1, by omega⟩ :=
          (finsetBoundary_strictMono B.2).monotone (Fin.le_def.mpr (by simp))
        change posSeqPsum b0 ⟨k, by omega⟩ +
          (finsetBoundary B.2 ⟨k + 1, by omega⟩ - finsetBoundary B.2 ⟨k, by omega⟩) =
          finsetBoundary B.2 ⟨k + 1, by omega⟩
        rw [ih']
        omega
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj := j.2
      have hval := hps (j.1 + 1) (by omega)
      have hbd : finsetBoundary B.2 ⟨j.1 + 1, by omega⟩ =
          ((B.1.orderIsoOfFin B.2 j).1).1 + 1 := by
        simp [finsetBoundary, Nat.le_of_lt_succ (by omega : j.1 + 1 < a + 1)]
      rw [hbd] at hval
      have heq : (⟨posSeqPsum b0 ⟨j.1 + 1, by omega⟩ - 1,
          by have := (B.1.orderIsoOfFin B.2 j).1.2; omega⟩ : Fin m) =
          (B.1.orderIsoOfFin B.2 j).1 := by
        apply Fin.ext
        change posSeqPsum b0 ⟨j.1 + 1, by omega⟩ - 1 = ((B.1.orderIsoOfFin B.2 j).1).1
        omega
      rw [heq]
      exact (B.1.orderIsoOfFin B.2 j).2
    · intro hx
      let j := (B.1.orderIsoOfFin B.2).symm ⟨x, hx⟩
      refine ⟨j, ?_⟩
      have hj := j.2
      have hval := hps (j.1 + 1) (by omega)
      have hbd : finsetBoundary B.2 ⟨j.1 + 1, by omega⟩ =
          ((B.1.orderIsoOfFin B.2 j).1).1 + 1 := by
        simp [finsetBoundary, Nat.le_of_lt_succ (by omega : j.1 + 1 < a + 1)]
      have hjx : (B.1.orderIsoOfFin B.2 j).1 = x :=
        congrArg Subtype.val ((B.1.orderIsoOfFin B.2).apply_symm_apply ⟨x, hx⟩)
      rw [hbd, hjx] at hval
      apply Fin.ext
      change posSeqPsum b0 ⟨j.1 + 1, by omega⟩ - 1 = x.1
      omega
  right_inv b := by
    ext j
    let f : Fin a → Fin m := fun i ↦
      ⟨posSeqPsum b ⟨i.1 + 1, by omega⟩ - 1, by
        have hi := i.2
        have hpos := posSeqPsum_strictMono b
          (Fin.lt_def.mpr (by dsimp; omega) :
            (0 : Fin (a + 2)) < ⟨i.1 + 1, by omega⟩)
        rw [posSeqPsum_zero] at hpos
        have hlt := posSeqPsum_strictMono b
          (Fin.lt_def.mpr (by dsimp; omega) :
            (⟨i.1 + 1, by omega⟩ : Fin (a + 2)) < Fin.last (a + 1))
        rw [posSeqPsum_last] at hlt
        omega⟩
    have hf : StrictMono f := fun i₁ i₂ hlt ↦ by
      have hi1 := i₁.2
      have hi2 := i₂.2
      have hval : i₁.1 < i₂.1 := hlt
      have hpos := posSeqPsum_strictMono b
        (Fin.lt_def.mpr (by dsimp; omega) :
          (0 : Fin (a + 2)) < ⟨i₁.1 + 1, by omega⟩)
      rw [posSeqPsum_zero] at hpos
      have hlt2 := posSeqPsum_strictMono b
        (Fin.lt_def.mpr (by dsimp; omega) :
          (⟨i₁.1 + 1, by omega⟩ : Fin (a + 2)) < ⟨i₂.1 + 1, by omega⟩)
      exact Fin.lt_def.mpr (by dsimp [f]; omega)
    have hbd : ∀ k : Fin (a + 2), finsetBoundary
        (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin] :
          (Finset.univ.image f).card = a) k = posSeqPsum b k := by
      intro k
      have hklt := k.2
      simp only [finsetBoundary]
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        rw [hk_eq, posSeqPsum_zero]
        simp
      · simp only [hk0, ↓reduceDIte]
        split_ifs with hka
        · have hoi := orderIsoOfFin_range_eq
            (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
              Fintype.card_fin] : (Finset.univ.image f).card = a)
            f hf rfl ⟨k.1 - 1, by omega⟩
          rw [hoi]
          have hpos := posSeqPsum_strictMono b
            (Fin.lt_def.mpr (by dsimp; omega) :
              (0 : Fin (a + 2)) < ⟨k.1 - 1 + 1, by omega⟩)
          rw [posSeqPsum_zero] at hpos
          have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (a + 2)) = k := Fin.ext (by dsimp; omega)
          have hps_eq : posSeqPsum b ⟨k.1 - 1 + 1, by omega⟩ = posSeqPsum b k :=
            congrArg (posSeqPsum b) hk_eq
          dsimp [f]
          omega
        · have hk_eq : k = Fin.last (a + 1) := Fin.ext (by dsimp; omega)
          rw [hk_eq, posSeqPsum_last]
    change finsetBoundary _ j.succ - finsetBoundary _ j.castSucc = b.1 j
    rw [hbd j.succ, hbd j.castSucc, posSeqPsum_succ]
    omega

private structure StripFiberData (n r k t : ℕ) where
  s : PosSeq n r
  B : ∀ i : Fin r, Finset (Fin (s.1 i))
  sum_card : ∑ i : Fin r, (B i).card = k
  support_card : (Finset.univ.filter fun i : Fin r ↦ (B i).Nonempty).card = t

private lemma StripFiberData.ext_of_eq {n r k t : ℕ} {d₁ d₂ : StripFiberData n r k t}
    (hs : d₁.s = d₂.s)
    (hB : ∀ (i : Fin r) (j : Fin (d₁.s.1 i)),
      j ∈ d₁.B i ↔ Fin.cast (congrFun (congrArg Subtype.val hs) i) j ∈ d₂.B i) :
    d₁ = d₂ := by
  obtain ⟨s₁, B₁, _, _⟩ := d₁
  obtain ⟨s₂, B₂, _, _⟩ := d₂
  dsimp only at hs hB
  subst hs
  congr 1
  ext i j
  exact hB i j

private noncomputable def stripSubsetToFiberData {n r k t : ℕ}
    (p : ColoredStripSubset n r k t) : StripFiberData n r k t :=
  let s : PosSeq n r := ⟨p.strip.counts, p.strip.counts_pos, p.strip.sum_counts⟩
  let U : Finset (Σ i : Fin r, Fin (s.1 i)) :=
    p.subset.map ⟨fun x ↦ (sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x),
      fun _ _ h ↦ Fin.cast_injective s.2.2.symm ((sigmaFinEquiv s.1).symm.injective h)⟩
  let B : ∀ i : Fin r, Finset (Fin (s.1 i)) := fun i ↦
    Finset.univ.filter fun j : Fin (s.1 i) ↦ (⟨i, j⟩ : Σ m : Fin r, Fin (s.1 m)) ∈ U
  have hU : Finset.univ.sigma B = U := by
    ext ⟨i, j⟩
    simp [B]
  have hsum : ∑ i : Fin r, (B i).card = k := by
    rw [← Finset.card_sigma, hU, Finset.card_map, p.card_subset]
  have hsupp : (Finset.univ.filter fun i : Fin r ↦ (B i).Nonempty).card = t := by
    have himg : (Finset.univ.filter fun i : Fin r ↦ (B i).Nonempty) =
        p.subset.image p.strip.color := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, B, U,
        Finset.mem_image, Finset.mem_map]
      constructor
      · rintro ⟨j, x, hx, hxj⟩
        refine ⟨x, hx, ?_⟩
        have hfst : ((sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)).1 = i :=
          congrArg Sigma.fst hxj
        have hstrip := stripOfPosSeq_counts_eq p.strip
        rw [← hstrip]
        exact hfst
      · rintro ⟨x, hx, rfl⟩
        have hstrip := stripOfPosSeq_counts_eq p.strip
        set q := (sigmaFinEquiv s.1).symm (Fin.cast s.2.2.symm x)
        have hcol : p.strip.color x = q.1 := by
          conv_lhs => rw [← hstrip]
          rfl
        refine ⟨Fin.cast (congrArg s.1 hcol.symm) q.2, x, hx, ?_⟩
        exact Sigma.ext hcol.symm (fin_cast_heq (congrArg s.1 hcol.symm) q.2).symm
    rw [himg, p.card_image_color]
  { s := s, B := B, sum_card := hsum, support_card := hsupp }

private noncomputable def fiberDataToStripSubset {n r k t : ℕ}
    (d : StripFiberData n r k t) : ColoredStripSubset n r k t :=
  let strip := stripOfPosSeq d.s
  let U : Finset (Σ i : Fin r, Fin (d.s.1 i)) := Finset.univ.sigma d.B
  let subset : Finset (Fin n) :=
    U.map ⟨fun q ↦ Fin.cast d.s.2.2 (sigmaFinEquiv d.s.1 q),
      fun _ _ h ↦ (sigmaFinEquiv d.s.1).injective (Fin.cast_injective d.s.2.2 h)⟩
  { strip := strip
    subset := subset
    card_subset := by rw [Finset.card_map, Finset.card_sigma, d.sum_card]
    card_image_color := by
      have hmem_subset : ∀ x : Fin n, x ∈ subset ↔
          ∃ (i : Fin r) (j : Fin (d.s.1 i)), j ∈ d.B i ∧
            Fin.cast d.s.2.2 (sigmaFinEquiv d.s.1 ⟨i, j⟩) = x := by
        intro x
        simp only [subset, U, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, j⟩, hj, rfl⟩
          exact ⟨i, j, hj, rfl⟩
        · rintro ⟨i, j, hj, rfl⟩
          exact ⟨⟨i, j⟩, hj, rfl⟩
      have himg : subset.image strip.color =
          Finset.univ.filter fun i : Fin r ↦ (d.B i).Nonempty := by
        ext i
        rw [Finset.mem_image, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hmem_subset, Finset.Nonempty]
        constructor
        · rintro ⟨_, ⟨i', j, hj, rfl⟩, hcol⟩
          have hi' : i' = i := by simpa [strip, stripOfPosSeq] using hcol
          subst hi'
          exact ⟨j, hj⟩
        · rintro ⟨j, hj⟩
          exact ⟨_, ⟨i, j, hj, rfl⟩, by simp [strip, stripOfPosSeq]⟩
      rw [himg, d.support_card] }

private noncomputable def stripSubsetEquivFiberData (n r k t : ℕ) :
    ColoredStripSubset n r k t ≃ StripFiberData n r k t where
  toFun := stripSubsetToFiberData
  invFun := fiberDataToStripSubset
  left_inv p := by
    ext1
    · exact stripOfPosSeq_counts_eq p.strip
    · ext x
      simp only [fiberDataToStripSubset, stripSubsetToFiberData,
        Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨y, hy, hyq⟩, hx_eq⟩
        change (sigmaFinEquiv p.strip.counts).symm (Fin.cast p.strip.sum_counts.symm y) =
          ⟨i, j⟩ at hyq
        change Fin.cast p.strip.sum_counts (sigmaFinEquiv p.strip.counts ⟨i, j⟩) = x at hx_eq
        rw [← hyq] at hx_eq
        rw [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self] at hx_eq
        rwa [← hx_eq]
      · intro hx
        refine ⟨(sigmaFinEquiv p.strip.counts).symm (Fin.cast p.strip.sum_counts.symm x),
          ⟨x, hx, rfl⟩, ?_⟩
        change Fin.cast p.strip.sum_counts
          (sigmaFinEquiv p.strip.counts
            ((sigmaFinEquiv p.strip.counts).symm (Fin.cast p.strip.sum_counts.symm x))) = x
        rw [Equiv.apply_symm_apply]
        exact Fin.cast_eq_self _
  right_inv d := by
    refine StripFiberData.ext_of_eq (Subtype.ext (stripOfPosSeq_counts d.s)) fun i j ↦ ?_
    have hcast : (stripSubsetToFiberData (fiberDataToStripSubset d)).s.1 i = d.s.1 i :=
      congrFun (stripOfPosSeq_counts d.s) i
    have hmem_lhs : j ∈ (stripSubsetToFiberData (fiberDataToStripSubset d)).B i ↔
        ∃ (i' : Fin r) (j' : Fin (d.s.1 i')), j' ∈ d.B i' ∧
          (sigmaFinEquiv (stripOfPosSeq d.s).counts).symm
            (Fin.cast (stripOfPosSeq d.s).sum_counts.symm
              (Fin.cast d.s.2.2 (sigmaFinEquiv d.s.1 ⟨i', j'⟩))) = ⟨i, j⟩ := by
      dsimp only [stripSubsetToFiberData, fiberDataToStripSubset]
      constructor
      · intro hj
        have hmem := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨_, ⟨⟨i', j'⟩, hj', rfl⟩, heq⟩
        exact ⟨i', j', hj', heq⟩
      · rintro ⟨i', j', hj', heq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
        exact ⟨_, ⟨⟨i', j'⟩, hj', rfl⟩, heq⟩
    rw [hmem_lhs]
    constructor
    · rintro ⟨i', j', hj', heq⟩
      have hval : (∑ m ∈ Finset.Iio i', d.s.1 m) + j'.1 =
          (∑ m ∈ Finset.Iio i, d.s.1 m) + j.1 := by
        have h0 := congrArg (sigmaFinEquiv (stripOfPosSeq d.s).counts) heq
        rw [Equiv.apply_symm_apply] at h0
        have h1 : Fin.cast d.s.2.2 (sigmaFinEquiv d.s.1 ⟨i', j'⟩) =
            Fin.cast (stripOfPosSeq d.s).sum_counts
              (sigmaFinEquiv (stripOfPosSeq d.s).counts ⟨i, j⟩) :=
          Fin.cast_injective (stripOfPosSeq d.s).sum_counts.symm (by simpa using h0)
        have h2 := congrArg Fin.val h1
        simp only [Fin.val_cast, sigmaFinEquiv_apply_val, stripOfPosSeq_counts d.s] at h2
        exact h2
      have hi_eq : i' = i := by
        rcases lt_trichotomy i' i with hlt | rfl | hgt
        · have hsub : insert i' (Finset.Iio i') ⊆ Finset.Iio i := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_Iio] at hx ⊢
            rcases hx with rfl | hx
            · exact hlt
            · exact hx.trans hlt
          have hsum := Finset.sum_le_sum_of_subset (f := d.s.1) hsub
          rw [Finset.sum_insert (by simp)] at hsum
          have hj'lt := j'.2
          omega
        · rfl
        · have hsub : insert i (Finset.Iio i) ⊆ Finset.Iio i' := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_Iio] at hx ⊢
            rcases hx with rfl | hx
            · exact hgt
            · exact hx.trans hgt
          have hsum := Finset.sum_le_sum_of_subset (f := d.s.1) hsub
          rw [Finset.sum_insert (by simp)] at hsum
          have hjlt := j.2
          have hjlt' : j.1 < d.s.1 i := hcast ▸ hjlt
          omega
      subst hi_eq
      have hj_eq : Fin.cast hcast j = j' := Fin.ext (by dsimp; omega)
      rwa [hj_eq]
    · intro hmem
      refine ⟨i, Fin.cast hcast j, hmem, ?_⟩
      apply (sigmaFinEquiv (stripOfPosSeq d.s).counts).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [sigmaFinEquiv_apply_val, stripOfPosSeq_counts d.s]

private def stripBlockLen {r k t : ℕ} (I : {I : Finset (Fin r) // I.card = t})
    (v : PosSeq k t) (i : Fin r) : ℕ :=
  if h : i ∈ I.1 then v.1 ((I.1.orderIsoOfFin I.2).symm ⟨i, h⟩) + 1 else 1

private lemma sum_stripBlockLen {r k t : ℕ} (htr : t ≤ r)
    (I : {I : Finset (Fin r) // I.card = t}) (v : PosSeq k t) :
    ∑ i : Fin r, stripBlockLen I v i = r + k := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
    (fun i ↦ i ∈ I.1) (stripBlockLen I v)).symm
  rw [hsplit]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ∈ I.1), stripBlockLen I v i) =
      k + t := by
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1) = I.1 := by
      ext i; simp
    rw [hfilt]
    let eI := I.1.orderIsoOfFin I.2
    have hbij : (∑ i ∈ I.1, stripBlockLen I v i) = ∑ m : Fin t, (v.1 m + 1) := by
      refine Finset.sum_bij (fun i (hi : i ∈ I.1) ↦ eI.symm ⟨i, hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        exact Subtype.mk.inj (eI.symm.injective h)
      · intro m _
        exact ⟨(eI m).1, (eI m).2, eI.symm_apply_apply m⟩
      · intro i hi
        simp [stripBlockLen, hi, eI]
    rw [hbij, Finset.sum_add_distrib, v.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ∉ I.1), stripBlockLen I v i) =
      r - t := by
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1) = I.1 := by
      ext i; simp
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ∉ I.1), stripBlockLen I v i) =
        ∑ _ ∈ Finset.univ.filter (fun i : Fin r ↦ i ∉ I.1), 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ I.1 := (Finset.mem_filter.mp hi).2
      simp [stripBlockLen, hni]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_not,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hfilt, I.2]
  rw [h1, h2]
  omega

private noncomputable def fiberDataToU {n r k t : ℕ} (htr : t ≤ r)
    (d : StripFiberData n r k t)
    (I : {I : Finset (Fin r) // I.card = t}) (v : PosSeq k t)
    (hv : ∀ m : Fin t, (d.B (I.1.orderIsoOfFin I.2 m).1).card = v.1 m) :
    PosSeq (n + t) (r + k) :=
  let eI := I.1.orderIsoOfFin I.2
  let blk : ∀ i : Fin r, Fin (stripBlockLen I v i) → ℕ := fun i j ↦
    if h : i ∈ I.1 then
      (finsetCardEquivPosSeq (d.s.1 i) (v.1 (eI.symm ⟨i, h⟩))
        ⟨d.B i, by
          have heq : (eI (eI.symm ⟨i, h⟩)).1 = i :=
            congrArg Subtype.val (eI.apply_symm_apply ⟨i, h⟩)
          rw [← hv (eI.symm ⟨i, h⟩), heq]⟩).1 (Fin.cast (by simp [stripBlockLen, h, eI]) j)
    else d.s.1 i
  have hblk_pos : ∀ i j, 1 ≤ blk i j := fun i j ↦ by
    dsimp [blk]
    split_ifs with h
    · exact (finsetCardEquivPosSeq _ _ _).2.1 _
    · exact d.s.2.1 i
  have hblk_sum : (∑ i : Fin r, ∑ j : Fin (stripBlockLen I v i), blk i j) = n + t := by
    have hterm : ∀ i : Fin r, (∑ j : Fin (stripBlockLen I v i), blk i j) =
        d.s.1 i + if i ∈ I.1 then 1 else 0 := fun i ↦ by
      dsimp [blk]
      split_ifs with h
      · have hlen : stripBlockLen I v i = v.1 (eI.symm ⟨i, h⟩) + 1 := by
          simp [stripBlockLen, h, eI]
        rw [sum_fin_cast_eq hlen]
        exact (finsetCardEquivPosSeq _ _ _).2.2
      · have hlen : stripBlockLen I v i = 1 := by simp [stripBlockLen, h]
        rw [sum_fin_cast_eq hlen]
        simp
    simp_rw [hterm, Finset.sum_add_distrib, d.s.2.2, Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1) = I.1 := by ext i; simp
    rw [hfilt, I.2]
  ⟨fun x : Fin (r + k) ↦
     let p := (sigmaFinEquiv (stripBlockLen I v)).symm (Fin.cast (sum_stripBlockLen htr I v).symm x)
     blk p.1 p.2,
   fun x ↦ hblk_pos _ _,
   by
     rw [sum_fin_cast_eq (sum_stripBlockLen htr I v).symm
       (fun x : Fin (r + k) ↦
         let p := (sigmaFinEquiv (stripBlockLen I v)).symm
           (Fin.cast (sum_stripBlockLen htr I v).symm x);
         blk p.1 p.2)]
     simp only [Fin.cast_cast, Fin.cast_eq_self]
     rw [(sigmaFinEquiv (stripBlockLen I v)).symm.sum_comp
         (fun p : Σ i : Fin r, Fin (stripBlockLen I v i) ↦ blk p.1 p.2),
       Fintype.sum_sigma]
     exact hblk_sum⟩

private noncomputable def fiberDataTo {n r k t : ℕ} (htr : t ≤ r) (d : StripFiberData n r k t) :
    PosSeq (n + t) (r + k) × {I : Finset (Fin r) // I.card = t} × PosSeq k t :=
  let I : {I : Finset (Fin r) // I.card = t} :=
    ⟨Finset.univ.filter fun i : Fin r ↦ (d.B i).Nonempty, d.support_card⟩
  let eI := I.1.orderIsoOfFin I.2
  have hmemI : ∀ m : Fin t, (d.B (eI m).1).Nonempty := fun m ↦
    (Finset.mem_filter.mp (eI m).2).2
  let v : PosSeq k t :=
    ⟨fun m : Fin t ↦ (d.B (eI m).1).card,
     fun m ↦ Finset.card_pos.mpr (hmemI m),
     by
       have hsum : (∑ m : Fin t, (d.B (eI m).1).card) = ∑ i ∈ I.1, (d.B i).card := by
         refine Finset.sum_bij (fun m _ ↦ (eI m).1) (fun m _ ↦ (eI m).2) ?_ ?_ ?_
         · intro m₁ _ m₂ _ h
           exact eI.injective (Subtype.ext h)
         · intro i hi
           exact ⟨eI.symm ⟨i, hi⟩, Finset.mem_univ _,
             congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)⟩
         · intro _ _; rfl
       have hsub : (∑ i ∈ I.1, (d.B i).card) = ∑ i : Fin r, (d.B i).card := by
         refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
         have hnot : ¬ (d.B i).Nonempty := fun hne ↦
           hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
         rw [Finset.not_nonempty_iff_eq_empty] at hnot
         simp [hnot]
       exact (hsum.trans hsub).trans d.sum_card⟩
  ⟨fiberDataToU htr d I v (fun _ ↦ rfl), I, v⟩

private noncomputable def fiberDataInv {n r k t : ℕ} (htr : t ≤ r)
    (q : PosSeq (n + t) (r + k) × {I : Finset (Fin r) // I.card = t} × PosSeq k t) :
    StripFiberData n r k t :=
  let u := q.1
  let I := q.2.1
  let v := q.2.2
  let eI := I.1.orderIsoOfFin I.2
  let blk : ∀ i : Fin r, Fin (stripBlockLen I v i) → ℕ := fun i j ↦
    u.1 (Fin.cast (sum_stripBlockLen htr I v) (sigmaFinEquiv (stripBlockLen I v) ⟨i, j⟩))
  have hblk_pos : ∀ i j, 1 ≤ blk i j := fun i j ↦ u.2.1 _
  have hblk_sum : (∑ i : Fin r, ∑ j : Fin (stripBlockLen I v i), blk i j) = n + t := by
    rw [← Fintype.sum_sigma (f := fun p : Σ i : Fin r, Fin (stripBlockLen I v i) ↦ blk p.1 p.2),
      (sigmaFinEquiv (stripBlockLen I v)).sum_comp
        (fun x : Fin (∑ i : Fin r, stripBlockLen I v i) ↦
          u.1 (Fin.cast (sum_stripBlockLen htr I v) x)),
      sum_fin_cast_eq (sum_stripBlockLen htr I v)
        (fun x : Fin (∑ i : Fin r, stripBlockLen I v i) ↦
          u.1 (Fin.cast (sum_stripBlockLen htr I v) x))]
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact u.2.2
  let sFn : Fin r → ℕ := fun i ↦
    if i ∈ I.1 then (∑ j : Fin (stripBlockLen I v i), blk i j) - 1
    else ∑ j : Fin (stripBlockLen I v i), blk i j
  have hs_pos : ∀ i : Fin r, 1 ≤ sFn i := fun i ↦ by
    dsimp [sFn]
    split_ifs with h
    · have hlen : stripBlockLen I v i = v.1 (eI.symm ⟨i, h⟩) + 1 := by
        simp [stripBlockLen, h, eI]
      have hge : stripBlockLen I v i ≤ ∑ j : Fin (stripBlockLen I v i), blk i j := by
        calc stripBlockLen I v i = ∑ _ : Fin (stripBlockLen I v i), 1 := by simp
          _ ≤ ∑ j : Fin (stripBlockLen I v i), blk i j :=
            Finset.sum_le_sum fun j _ ↦ hblk_pos i j
      have hv := v.2.1 (eI.symm ⟨i, h⟩)
      omega
    · have hlen : stripBlockLen I v i = 1 := by simp [stripBlockLen, h]
      calc 1 = ∑ _ : Fin (stripBlockLen I v i), 1 := by simp [hlen]
        _ ≤ ∑ j : Fin (stripBlockLen I v i), blk i j :=
          Finset.sum_le_sum fun j _ ↦ hblk_pos i j
  have hs_sum : ∑ i : Fin r, sFn i = n := by
    have hrel : ∀ i : Fin r, sFn i + (if i ∈ I.1 then 1 else 0) =
        ∑ j : Fin (stripBlockLen I v i), blk i j := fun i ↦ by
      dsimp [sFn]
      split_ifs with h
      · have hge := hs_pos i
        simp only [sFn, h, ↓reduceIte] at hge
        omega
      · omega
    have htot : (∑ i : Fin r, sFn i) + (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1).card =
        ∑ i : Fin r, ∑ j : Fin (stripBlockLen I v i), blk i j := by
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrel i
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
      exact hsum
    have hfilt : (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1).card = t := by
      have heq : (Finset.univ.filter fun i : Fin r ↦ i ∈ I.1) = I.1 := by ext i; simp
      rw [heq]
      exact I.2
    rw [hfilt, hblk_sum] at htot
    exact Nat.add_right_cancel htot
  let s : PosSeq n r := ⟨sFn, hs_pos, hs_sum⟩
  let B : ∀ i : Fin r, Finset (Fin (s.1 i)) := fun i ↦
    if h : i ∈ I.1 then
      let m := eI.symm ⟨i, h⟩
      have hlen : stripBlockLen I v i = v.1 m + 1 := by simp [stripBlockLen, h, eI, m]
      let b : PosSeq (s.1 i + 1) (v.1 m + 1) :=
        ⟨fun j ↦ blk i (Fin.cast hlen.symm j),
         fun j ↦ hblk_pos i _,
         by
           rw [sum_fin_cast_eq hlen.symm (fun j ↦ blk i (Fin.cast hlen.symm j))]
           simp only [Fin.cast_cast, Fin.cast_eq_self]
           have hsi : s.1 i = (∑ j : Fin (stripBlockLen I v i), blk i j) - 1 := by
             dsimp [s, sFn]
             exact ite_eq_left h
           have hge : 1 ≤ s.1 i := hs_pos i
           omega⟩
      ((finsetCardEquivPosSeq (s.1 i) (v.1 m)).symm b).1
    else ∅
  have hB_card : ∀ (i : Fin r) (h : i ∈ I.1), (B i).card = v.1 (eI.symm ⟨i, h⟩) := by
    intro i h
    simp only [B, dite_eq_left h]
    exact ((finsetCardEquivPosSeq (s.1 i) (v.1 (eI.symm ⟨i, h⟩))).symm _).2
  have hsupp : (Finset.univ.filter fun i : Fin r ↦ (B i).Nonempty) = I.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i ∈ I.1
    · simp only [h, iff_true]
      rw [← Finset.card_pos, hB_card i h]
      exact v.2.1 _
    · simp [B, dite_eq_right h, h]
  { s := s
    B := B
    sum_card := by
      have hsub : (∑ i : Fin r, (B i).card) = ∑ i ∈ I.1, (B i).card := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_).symm
        simp [B, dite_eq_right hni]
      rw [hsub]
      have hbij : (∑ i ∈ I.1, (B i).card) = ∑ m : Fin t, v.1 m := by
        refine Finset.sum_bij (fun i (hi : i ∈ I.1) ↦ eI.symm ⟨i, hi⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ h
          exact Subtype.mk.inj (eI.symm.injective h)
        · intro m _
          exact ⟨(eI m).1, (eI m).2, eI.symm_apply_apply m⟩
        · intro i hi
          exact hB_card i hi
      rw [hbij, v.2.2]
    support_card := by rw [hsupp, I.2] }

private lemma finsetCardEquivPosSeq_symm_mem {m₁ m₂ a₁ a₂ : ℕ}
    (hm : m₁ = m₂) (ha : a₁ = a₂)
    (b₁ : PosSeq (m₁ + 1) (a₁ + 1)) (b₂ : PosSeq (m₂ + 1) (a₂ + 1))
    (hb : ∀ j : Fin (a₁ + 1), b₁.1 j = b₂.1 (Fin.cast (by omega) j))
    (x : Fin m₁) :
    x ∈ ((finsetCardEquivPosSeq m₁ a₁).symm b₁).1 ↔
      Fin.cast hm x ∈ ((finsetCardEquivPosSeq m₂ a₂).symm b₂).1 := by
  subst hm ha
  have hbeq : b₁ = b₂ := Subtype.ext (funext fun j ↦ hb j)
  subst hbeq
  rfl

private lemma fiberDataTo_inv_left {n r k t : ℕ} (htr : t ≤ r) (d : StripFiberData n r k t) :
    fiberDataInv htr (fiberDataTo htr d) = d := by
  obtain ⟨s, B, hsum, hsupp⟩ := d
  let q := fiberDataTo htr ⟨s, B, hsum, hsupp⟩
  have hq1 : q.1 = fiberDataToU htr ⟨s, B, hsum, hsupp⟩ q.2.1 q.2.2 (fun _ ↦ rfl) := rfl
  have hI_val : q.2.1.1 = Finset.univ.filter fun j : Fin r ↦ (B j).Nonempty := rfl
  have hv_apply : ∀ m : Fin t,
      q.2.2.1 m = (B ((q.2.1.1.orderIsoOfFin q.2.1.2 m).1)).card := fun _ ↦ rfl
  have hs_eq : (fiberDataInv htr q).s = s := by
    ext i
    dsimp only [fiberDataInv]
    by_cases h : i ∈ q.2.1.1
    · rw [ite_eq_left h]
      have hlen : stripBlockLen q.2.1 q.2.2 i =
          (B ((q.2.1.1.orderIsoOfFin q.2.1.2
            ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩)).1)).card + 1 := by
        simp [stripBlockLen, h, hv_apply]
      have hsum_i : (∑ j : Fin (stripBlockLen q.2.1 q.2.2 i),
          q.1.1 (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
            (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2) ⟨i, j⟩))) = s.1 i + 1 := by
        rw [sum_fin_cast_eq hlen]
        have hterm : ∀ j : Fin ((B _).card + 1),
            q.1.1 (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
              (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2)
                ⟨i, Fin.cast hlen.symm j⟩)) =
            (finsetCardEquivPosSeq (s.1 i) _ ⟨B i, by
              have heq : ((q.2.1.1.orderIsoOfFin q.2.1.2
                  ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩)).1) = i :=
                congrArg Subtype.val ((q.2.1.1.orderIsoOfFin q.2.1.2).apply_symm_apply ⟨i, h⟩)
              rw [heq]⟩).1 j := by
          intro j
          have h1 : ((sigmaFinEquiv (stripBlockLen q.2.1 q.2.2)).symm
              (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2).symm
                (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
                  (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2) ⟨i, Fin.cast hlen.symm j⟩)))) =
              ⟨i, Fin.cast hlen.symm j⟩ := by
            simp
          rw [hq1]
          dsimp only [fiberDataToU]
          rw [h1]
          simp only [dite_eq_left h]
          exact congrArg (finsetCardEquivPosSeq (s.1 i) _ _).1 (Fin.ext rfl)
        simp_rw [hterm]
        exact (finsetCardEquivPosSeq (s.1 i) _ _).2.2
      rw [hsum_i]
      omega
    · rw [ite_eq_right h]
      have hlen : stripBlockLen q.2.1 q.2.2 i = 1 := by simp [stripBlockLen, h]
      rw [sum_fin_cast_eq hlen, Fintype.sum_unique]
      change q.1.1 (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
        (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2) ⟨i, Fin.cast hlen.symm 0⟩)) = s.1 i
      rw [hq1]
      dsimp only [fiberDataToU]
      simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply, dite_eq_right h]
  refine StripFiberData.ext_of_eq hs_eq fun i x ↦ ?_
  by_cases h : i ∈ q.2.1.1
  · have hi_eq : ((q.2.1.1.orderIsoOfFin q.2.1.2
        ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩)).1) = i :=
      congrArg Subtype.val ((q.2.1.1.orderIsoOfFin q.2.1.2).apply_symm_apply ⟨i, h⟩)
    have hcard_eq : (B ((q.2.1.1.orderIsoOfFin q.2.1.2
        ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩)).1)).card = (B i).card := by
      generalize ((q.2.1.1.orderIsoOfFin q.2.1.2
        ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩)).1) = i' at hi_eq ⊢
      subst hi_eq
      rfl
    have hv1 : q.2.2.1 ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩) = (B i).card :=
      (hv_apply _).trans hcard_eq
    obtain ⟨b_inv, hB_eq, hb_val⟩ :
        ∃ b_inv : PosSeq ((fiberDataInv htr q).s.1 i + 1)
            (q.2.2.1 ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩) + 1),
          (fiberDataInv htr q).B i =
            ((finsetCardEquivPosSeq ((fiberDataInv htr q).s.1 i)
              (q.2.2.1 ((q.2.1.1.orderIsoOfFin q.2.1.2).symm ⟨i, h⟩))).symm b_inv).1 ∧
          ∀ j, b_inv.1 j = q.1.1 (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
            (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2)
              ⟨i, Fin.cast (by simp [stripBlockLen, h]) j⟩)) := by
      dsimp only [fiberDataInv]
      rw [dite_eq_left h]
      exact ⟨_, rfl, fun _ ↦ rfl⟩
    rw [hB_eq]
    have hcast_i : (fiberDataInv htr q).s.1 i = s.1 i :=
      congrFun (congrArg Subtype.val hs_eq) i
    have hmem := finsetCardEquivPosSeq_symm_mem hcast_i hv1
      b_inv (finsetCardEquivPosSeq (s.1 i) (B i).card ⟨B i, rfl⟩)
      (fun j ↦ by
        have h1 : ((sigmaFinEquiv (stripBlockLen q.2.1 q.2.2)).symm
            (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2).symm
              (Fin.cast (sum_stripBlockLen htr q.2.1 q.2.2)
                (sigmaFinEquiv (stripBlockLen q.2.1 q.2.2)
                  ⟨i, Fin.cast (by simp [stripBlockLen, h]) j⟩)))) =
            ⟨i, Fin.cast (by simp [stripBlockLen, h]) j⟩ := by
          simp
        rw [hb_val j, hq1]
        dsimp only [fiberDataToU]
        rw [h1]
        simp only [dite_eq_left h]
        have h_eq : ∀ (k₂ : ℕ) (hk : k₂ = (B i).card)
            (j₁' : Fin (k₂ + 1)) (j₂' : Fin ((B i).card + 1)),
            j₁'.1 = j₂'.1 →
            (finsetCardEquivPosSeq (s.1 i) k₂ ⟨B i, hk.symm⟩).1 j₁' =
              (finsetCardEquivPosSeq (s.1 i) (B i).card ⟨B i, rfl⟩).1 j₂' := by
          rintro _ rfl j₁' j₂' hj
          exact congrArg (finsetCardEquivPosSeq (s.1 i) (B i).card ⟨B i, rfl⟩).1 (Fin.ext hj)
        exact h_eq _ hv1 _ _ rfl)
      x
    rw [hmem, Equiv.symm_apply_apply]
  · have hiB : i ∉ Finset.univ.filter fun j : Fin r ↦ (B j).Nonempty := by
      rw [← hI_val]
      exact h
    have hnot : B i = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
      hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hB_eq : (fiberDataInv htr q).B i = ∅ := by
      dsimp only [fiberDataInv]
      rw [dite_eq_right h]
      rfl
    dsimp only
    rw [hB_eq, hnot]
    simp only [Finset.notMem_empty]

private lemma fiberDataTo_inv_right {n r k t : ℕ} (htr : t ≤ r)
    (q : PosSeq (n + t) (r + k) × {I : Finset (Fin r) // I.card = t} × PosSeq k t) :
    fiberDataTo htr (fiberDataInv htr q) = q := by
  obtain ⟨u, I, v⟩ := q
  let d := fiberDataInv htr ⟨u, I, v⟩
  have hsupp_eq : (Finset.univ.filter fun i : Fin r ↦ (d.B i).Nonempty) = I.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i ∈ I.1
    · simp only [h, iff_true]
      rw [← Finset.card_pos]
      have hc : (d.B i).card = v.1 ((I.1.orderIsoOfFin I.2).symm ⟨i, h⟩) := by
        dsimp only [d, fiberDataInv]
        rw [dite_eq_left h]
        exact ((finsetCardEquivPosSeq _ _).symm _).2
      rw [hc]
      exact v.2.1 _
    · dsimp only [d, fiberDataInv]
      rw [dite_eq_right h]
      simp [h]
  have hI : I = (fiberDataTo htr d).2.1 := (Subtype.ext hsupp_eq).symm
  have hv_fn : ∀ m : Fin t, (d.B (I.1.orderIsoOfFin I.2 m).1).card = v.1 m := by
    intro m
    have hmem : (I.1.orderIsoOfFin I.2 m).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 m).2
    have hcard : (d.B (I.1.orderIsoOfFin I.2 m).1).card =
        v.1 ((I.1.orderIsoOfFin I.2).symm ⟨(I.1.orderIsoOfFin I.2 m).1, hmem⟩) := by
      dsimp only [d, fiberDataInv]
      rw [dite_eq_left hmem]
      exact ((finsetCardEquivPosSeq _ _).symm _).2
    have hsub : (⟨(I.1.orderIsoOfFin I.2 m).1, hmem⟩ : I.1) = I.1.orderIsoOfFin I.2 m :=
      Subtype.ext rfl
    rw [hcard, hsub, OrderIso.symm_apply_apply]
  have hv : v = (fiberDataTo htr d).2.2 := by
    ext m
    symm
    change (d.B ((fiberDataTo htr d).2.1.1.orderIsoOfFin (fiberDataTo htr d).2.1.2 m).1).card =
      v.1 m
    have hoi : ((fiberDataTo htr d).2.1.1.orderIsoOfFin (fiberDataTo htr d).2.1.2 m).1 =
        (I.1.orderIsoOfFin I.2 m).1 := by
      generalize (fiberDataTo htr d).2.1 = I' at hI ⊢
      subst hI
      rfl
    rw [hoi]
    exact hv_fn m
  have hu_eq : ∀ (I' : {I : Finset (Fin r) // I.card = t}) (v' : PosSeq k t)
      (hv' : ∀ m : Fin t, (d.B (I'.1.orderIsoOfFin I'.2 m).1).card = v'.1 m),
      I = I' → v = v' → fiberDataToU htr d I' v' hv' = u := by
    rintro I' v' hv' rfl rfl
    ext x
    dsimp only [fiberDataToU]
    set p := (sigmaFinEquiv (stripBlockLen I v)).symm
      (Fin.cast (sum_stripBlockLen htr I v).symm x)
    by_cases h : p.1 ∈ I.1
    · simp only [dite_eq_left h]
      let m := (I.1.orderIsoOfFin I.2).symm ⟨p.1, h⟩
      have hlen : stripBlockLen I v p.1 = v.1 m + 1 := by simp [stripBlockLen, h, m]
      let b_p : PosSeq (d.s.1 p.1 + 1) (v.1 m + 1) :=
        ⟨fun j ↦ u.1 (Fin.cast (sum_stripBlockLen htr I v)
            (sigmaFinEquiv (stripBlockLen I v) ⟨p.1, Fin.cast hlen.symm j⟩)),
         fun j ↦ u.2.1 _,
         by
           rw [sum_fin_cast_eq hlen.symm
             (fun j ↦ u.1 (Fin.cast (sum_stripBlockLen htr I v)
               (sigmaFinEquiv (stripBlockLen I v) ⟨p.1, Fin.cast hlen.symm j⟩)))]
           simp only [Fin.cast_cast, Fin.cast_eq_self]
           have hds : d.s.1 p.1 =
               (∑ j : Fin (stripBlockLen I v p.1),
                 u.1 (Fin.cast (sum_stripBlockLen htr I v)
                   (sigmaFinEquiv (stripBlockLen I v) ⟨p.1, j⟩))) - 1 := by
             dsimp only [d, fiberDataInv]
             exact ite_eq_left h
           have hge : 1 ≤ d.s.1 p.1 := d.s.2.1 p.1
           omega⟩
      have hright := (finsetCardEquivPosSeq (d.s.1 p.1) (v.1 m)).right_inv b_p
      simp only [Equiv.toFun_as_coe, Equiv.invFun_as_coe] at hright
      have hdb : d.B p.1 = ((finsetCardEquivPosSeq (d.s.1 p.1) (v.1 m)).symm b_p).1 := by
        dsimp only [d, fiberDataInv]
        rw [dite_eq_left h]
        rfl
      have hcard_p : (d.B p.1).card = v.1 m := by
        rw [hdb]
        exact ((finsetCardEquivPosSeq (d.s.1 p.1) (v.1 m)).symm b_p).2
      have hcongr := congrFun (congrArg Subtype.val hright) (Fin.cast hlen p.2)
      have hp_eq : (⟨p.1, Fin.cast hlen.symm (Fin.cast hlen p.2)⟩ :
          Σ i : Fin r, Fin (stripBlockLen I v i)) = p :=
        Sigma.ext rfl (heq_of_eq (by simp))
      have harg : (⟨d.B p.1, hcard_p⟩ :
          {B : Finset (Fin (d.s.1 p.1)) // B.card = v.1 m}) =
          ((finsetCardEquivPosSeq (d.s.1 p.1) (v.1 m)).symm b_p) :=
        Subtype.ext hdb
      change (finsetCardEquivPosSeq (d.s.1 p.1) (v.1 m) ⟨d.B p.1, hcard_p⟩).1
        (Fin.cast hlen p.2) = u.1 x
      rw [harg, hcongr]
      dsimp only [b_p]
      rw [hp_eq]
      simp [p]
    · simp only [dite_eq_right h]
      have hlen : stripBlockLen I v p.1 = 1 := by simp [stripBlockLen, h]
      have hds : d.s.1 p.1 =
          ∑ j : Fin (stripBlockLen I v p.1),
            u.1 (Fin.cast (sum_stripBlockLen htr I v)
              (sigmaFinEquiv (stripBlockLen I v) ⟨p.1, j⟩)) := by
        simp [d, fiberDataInv, h]
      rw [hds, sum_fin_cast_eq hlen, Fintype.sum_unique]
      have hq2 : (⟨p.1, Fin.cast hlen.symm (default : Fin 1)⟩ :
          Σ i : Fin r, Fin (stripBlockLen I v i)) = p :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by have := p.2.2; simp; omega)))
      rw [hq2]
      simp [p]
  have hu : (fiberDataTo htr d).1 = u := hu_eq _ _ (fun _ ↦ rfl) hI hv
  exact Prod.ext hu (Prod.ext hI.symm hv.symm)

private noncomputable def fiberDataEquivPosSeqTriple {n r k t : ℕ} (htr : t ≤ r) :
    StripFiberData n r k t ≃
      PosSeq (n + t) (r + k) × {I : Finset (Fin r) // I.card = t} × PosSeq k t where
  toFun := fiberDataTo htr
  invFun := fiberDataInv htr
  left_inv := fiberDataTo_inv_left htr
  right_inv := fiberDataTo_inv_right htr

/-- Bijection between $t$-colored $k$-subsets of $r$-colored $n$-strips and triples consisting of
an $(r+k)$-colored $(n+t)$-strip, a $t$-element subset of colors `Fin r`, and a $t$-colored
$k$-strip. -/
noncomputable def lemma_coloredstrip {n r k t : ℕ} (htr : t ≤ r) :
    ColoredStripSubset n r k t ≃
      ColoredStrip (n + t) (r + k) × {I : Finset (Fin r) // I.card = t} × ColoredStrip k t :=
  (stripSubsetEquivFiberData n r k t).trans
    ((fiberDataEquivPosSeqTriple htr).trans
      (Equiv.prodCongr (coloredStripEquivPosSeq (n + t) (r + k)).symm
        (Equiv.prodCongr (Equiv.refl _) (coloredStripEquivPosSeq k t).symm)))

end ColoredStripBijection

section EnumerationCorollaries

private def posSeqEquivComposition (m c : ℕ) :
    PosSeq m c ≃ {comp : Composition m // comp.length = c} where
  toFun s :=
    ⟨{ blocks := List.ofFn s.1
       blocks_pos := fun hm ↦ by
         obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
         exact s.2.1 i
       blocks_sum := by
         rw [List.sum_ofFn]
         exact s.2.2 },
     by simp [Composition.length]⟩
  invFun comp :=
    have hlen : comp.1.blocks.length = c := by simpa [Composition.length] using comp.2
    ⟨fun i : Fin c ↦ comp.1.blocks[Fin.cast hlen.symm i],
     fun i ↦ comp.1.blocks_pos (List.getElem_mem _),
     by
       calc ∑ i : Fin c, comp.1.blocks[Fin.cast hlen.symm i]
           = ∑ i : Fin comp.1.blocks.length, comp.1.blocks[i] :=
             (finCastEquiv hlen.symm).sum_comp (fun i : Fin comp.1.blocks.length ↦ comp.1.blocks[i])
         _ = m := (Fin.sum_univ_getElem comp.1.blocks).trans comp.1.blocks_sum⟩
  left_inv s := Subtype.ext <| funext fun i ↦ by simp
  right_inv comp := Subtype.ext <| by
    ext1
    have hlen : comp.1.blocks.length = c := by simpa [Composition.length] using comp.2
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp

/-- The number of $c$-colored $m$-strips for positive integers $m$ and $c$ is
$\binom{m - 1}{c - 1}$. -/
theorem card_coloredStrip {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) :
    Fintype.card (ColoredStrip m c) = Nat.choose (m - 1) (c - 1) := by
  rw [Fintype.card_congr ((coloredStripEquivPosSeq m c).trans (posSeqEquivComposition m c)),
    Fintype.card_subtype, Composition.card_filter_length_eq_choose hm hc]

/-- Exact enumeration of $t$-colored $k$-subsets of $r$-colored $n$-cycles given the
prescribed-multiplicity cycle count $\frac{n!}{n - r + 1}$. -/
theorem card_coloredCycleSubset_of_seq {n r k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (htr : t ≤ r)
    (hseq : ∀ s : Fin r → ℕ, (∀ i : Fin r, 1 ≤ s i) → ∑ i : Fin r, s i = n →
      Fintype.card (SeqColoredCycle n r s) = n.factorial / (n - r + 1)) :
    Fintype.card (ColoredCycleSubset n r k t) =
      Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t *
        Nat.choose (k - 1) (t - 1) * (n.factorial / (n - r + 1)) := by
  classical
  have h1 : Fintype.card (ColoredCycleSubset n r k t) =
      Fintype.card (ColoredStripSubset n r k t) * (n.factorial / (n - r + 1)) := by
    rw [Fintype.card_congr (lemma_extendedbijection n r k t), Fintype.card_sigma]
    simp_rw [fun p : ColoredStripSubset n r k t ↦
      hseq p.strip.counts p.strip.counts_pos p.strip.sum_counts,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h2 : Fintype.card {I : Finset (Fin r) // I.card = t} = Nat.choose r t := by
    have heq : (Finset.univ.filter fun I : Finset (Fin r) ↦ I.card = t) =
        (Finset.univ : Finset (Fin r)).powersetCard t := by
      ext I
      simp [Finset.mem_powersetCard]
    rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [h1, Fintype.card_congr (lemma_coloredstrip htr),
    Fintype.card_prod, Fintype.card_prod,
    card_coloredStrip (by omega) (by omega), h2, card_coloredStrip (by omega) ht]
  ring

end EnumerationCorollaries

end Papers.arxiv_2409_01415
