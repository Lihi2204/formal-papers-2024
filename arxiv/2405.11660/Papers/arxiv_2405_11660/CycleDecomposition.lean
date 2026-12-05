module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lages, Pedro Lopes, "On a
   Conjecture by Hayashi on Finite Connected Quandles", arXiv:2405.11660,
   https://arxiv.org/abs/2405.11660, DOI: https://doi.org/10.26493/1855-3974.3529.4e5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11660.Basic

/-!
# Cycle Decomposition of Right Translations and Cycle Quandle Tables

Cycle decomposition coordinates for a finite connected quandle `Q` with profile
`L = (ℓ₁, …, ℓ_c)`, the five right-translation identities, divisibility constraints on
pairwise cycle products `ℛ_{t, u} = C_t * C_u`, singleton-row fiber multiplicities, and cycle
quandle tables.

## Main declarations

- `Papers.«arxiv-2405.11660».cumLen`, `Papers.«arxiv-2405.11660».blockStart`,
  `Papers.«arxiv-2405.11660».blockEnd`, `Papers.«arxiv-2405.11660».cycleBlock`,
  `Papers.«arxiv-2405.11660».unionBlocks`: cumulative profile sums `a_s`, `a_s'`, and index
  blocks `C_s` in `Fin L.sum`.
- `Papers.«arxiv-2405.11660».CycleDecomposition`,
  `Papers.«arxiv-2405.11660».exists_cycleDecomposition`: canonical cycle decomposition of
  `rightTranslation x₀` on a finite connected quandle `Q`, with blocks `cycleSet s`, unions
  `cycleUnion S`, cycle elements `cycleElem s k`, and membership/order lemmas.
- `Papers.«arxiv-2405.11660».CycleDecomposition.perm_one`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.perm_two`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.perm_three`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.perm_four`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.perm_five`: the five right-translation
  conjugation and commutation identities.
- `Papers.«arxiv-2405.11660».CycleDecomposition.dvd_lcm_of_mem_cycleSet`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.prodSet`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.prodSet_subset_cycleUnion_dvd_lcm`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.prodSet_subset_cycleUnion_not_dvd`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.prodSet_subset_cycleUnion_of_isLatin`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.prodSet_subset_singleton_cycleSet`,
  `Papers.«arxiv-2405.11660».CycleDecomposition.IsCycleQuandleTable`: divisibility and Latin
  inclusions for `ℛ_{t, u}`, singleton-row fiber counts `ℓ_u / ℓ_v`, and cycle quandle tables.

## Source correspondence

`hayashi-AMC-rev2.tex` (lines 1–738):
- `\label{def:quandleNotation}`: `cumLen`, `blockStart`, `blockEnd`, `cycleBlock`, `unionBlocks`,
  `CycleDecomposition.cycleSet`, `CycleDecomposition.cycleUnion`.
- `\label{thm:perm}`: `CycleDecomposition.perm_one`, `CycleDecomposition.perm_two`,
  `CycleDecomposition.perm_three`, `CycleDecomposition.perm_four`, `CycleDecomposition.perm_five`.
- `\label{prop:main}`: `CycleDecomposition.dvd_lcm_of_mem_cycleSet`.
- `\label{cor:main}`: `CycleDecomposition.prodSet_subset_cycleUnion_dvd_lcm`.
- `\label{cor:content}`: `CycleDecomposition.prodSet_subset_cycleUnion_not_dvd`.
- `\label{cor:latin}`: `CycleDecomposition.prodSet_subset_cycleUnion_of_isLatin`.
- `\label{cor:byone}`: `CycleDecomposition.prodSet_subset_singleton_cycleSet`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

/-! ### Cumulative Profile Sums and Index Blocks -/

section CumulativeBlocks

/-- Cumulative sum `a_s = ∑_{r < s} L[r]` of the first `s` entries of a profile `L : List ℕ`
(with `a_0 = 0`). -/
def cumLen (L : List ℕ) (s : ℕ) : ℕ :=
  (L.take s).sum

/-- `cumLen L 0 = 0`. -/
@[simp] theorem cumLen_zero (L : List ℕ) : cumLen L 0 = 0 :=
  rfl

/-- Recurrence `cumLen L (s + 1) = cumLen L s + L[s]` for `s < L.length`. -/
theorem cumLen_succ (L : List ℕ) {s : ℕ} (hs : s < L.length) :
    cumLen L (s + 1) = cumLen L s + L[s] := by
  rw [cumLen, cumLen, List.take_succ_eq_append_getElem hs, List.sum_append, List.sum_singleton]

/-- Total cumulative length `cumLen L L.length = L.sum`. -/
@[simp] theorem cumLen_length (L : List ℕ) : cumLen L L.length = L.sum := by
  simp [cumLen]

/-- Monotonicity of `cumLen L` in `s`. -/
theorem cumLen_mono (L : List ℕ) {s t : ℕ} (hst : s ≤ t) : cumLen L s ≤ cumLen L t := by
  induction hst with
  | refl => exact le_rfl
  | @step m hm ih =>
    rcases lt_or_ge m L.length with hlt | hge
    · rw [cumLen_succ L hlt]
      exact Nat.le_add_right_of_le ih
    · have h1 : L.take (m + 1) = L := List.take_of_length_le (by omega)
      have h2 : L.take m = L := List.take_of_length_le hge
      change (L.take s).sum ≤ (L.take (m + 1)).sum
      change (L.take s).sum ≤ (L.take m).sum at ih
      rw [h1]
      rw [h2] at ih
      exact ih

/-- `cumLen L s ≤ L.sum` for all `s : ℕ`. -/
theorem cumLen_le_sum (L : List ℕ) (s : ℕ) : cumLen L s ≤ L.sum := by
  rcases le_or_gt s L.length with hle | hgt
  · simpa [cumLen_length] using cumLen_mono L hle
  · rw [cumLen, List.take_of_length_le (by omega)]

/-- Zero-based start offset `a_{s-1}` of cycle block `s : Fin L.length` in `Fin L.sum`. -/
def blockStart (L : List ℕ) (s : Fin L.length) : ℕ :=
  cumLen L s.1

/-- Zero-based exclusive end offset `a_s` of cycle block `s : Fin L.length` in `Fin L.sum`. -/
def blockEnd (L : List ℕ) (s : Fin L.length) : ℕ :=
  cumLen L (s.1 + 1)

/-- `blockEnd L s = blockStart L s + L[s]`. -/
theorem blockEnd_eq (L : List ℕ) (s : Fin L.length) :
    blockEnd L s = blockStart L s + L[s] :=
  cumLen_succ L s.2

/-- Index block `C_s ⊆ Fin L.sum` corresponding to cycle `s : Fin L.length`. -/
def cycleBlock (L : List ℕ) (s : Fin L.length) : Finset (Fin L.sum) :=
  Finset.univ.filter (fun x : Fin L.sum ↦ blockStart L s ≤ x.1 ∧ x.1 < blockEnd L s)

/-- Membership in `cycleBlock L s`. -/
@[simp, grind =] theorem mem_cycleBlock_iff {L : List ℕ} {s : Fin L.length}
    {x : Fin L.sum} :
    x ∈ cycleBlock L s ↔ blockStart L s ≤ x.1 ∧ x.1 < blockEnd L s := by
  simp [cycleBlock]

/-- Cardinality `(cycleBlock L s).card = L[s]`. -/
theorem card_cycleBlock (L : List ℕ) (s : Fin L.length) :
    (cycleBlock L s).card = L[s] := by
  symm
  rw [← Fintype.card_fin L[s]]
  refine Finset.card_bij (s := Finset.univ) (t := cycleBlock L s)
    (fun (j : Fin L[s]) _ ↦
      ⟨blockStart L s + j.1, lt_of_lt_of_le
        (by rw [← blockEnd, blockEnd_eq]; exact Nat.add_lt_add_left j.2 _)
        (cumLen_le_sum L (s.1 + 1))⟩)
    ?_ ?_ ?_
  · intro j _
    rw [mem_cycleBlock_iff]
    dsimp only
    rw [blockEnd_eq]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
  · intro x hx
    rw [mem_cycleBlock_iff, blockEnd_eq] at hx
    refine ⟨⟨x.1 - blockStart L s, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    exact Nat.add_sub_cancel' hx.1

/-- Distinct index blocks `cycleBlock L s` and `cycleBlock L t` are disjoint. -/
theorem pairwise_disjoint_cycleBlock (L : List ℕ) :
    Pairwise (fun s t : Fin L.length ↦ Disjoint (cycleBlock L s) (cycleBlock L t)) := by
  intro s t hst
  rw [Finset.disjoint_left]
  intro x hxs hxt
  rw [mem_cycleBlock_iff] at hxs hxt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with hlt | hgt
  · have hle : blockEnd L s ≤ blockStart L t := cumLen_mono L hlt
    omega
  · have hle : blockEnd L t ≤ blockStart L s := cumLen_mono L hgt
    omega

/-- The index blocks `cycleBlock L s` cover `Fin L.sum`. -/
theorem biUnion_cycleBlock_eq_univ (L : List ℕ) :
    (Finset.univ.biUnion (cycleBlock L) : Finset (Fin L.sum)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun s _ t _ hst ↦ pairwise_disjoint_cycleBlock L hst), Fintype.card_fin]
  simp only [card_cycleBlock]
  rw [← List.sum_ofFn]
  simp [List.ofFn_getElem]

/-- Union of index blocks `C_{s₁, …, s_r}` indexed by `S : Finset (Fin L.length)`. -/
def unionBlocks (L : List ℕ) (S : Finset (Fin L.length)) : Finset (Fin L.sum) :=
  S.biUnion (cycleBlock L)

/-- Cardinality of `unionBlocks L S` equals `∑ s ∈ S, L[s]`. -/
theorem card_unionBlocks (L : List ℕ) (S : Finset (Fin L.length)) :
    (unionBlocks L S).card = ∑ s ∈ S, L[s] := by
  rw [unionBlocks, Finset.card_biUnion (fun s _ t _ hst ↦ pairwise_disjoint_cycleBlock L hst)]
  simp only [card_cycleBlock]

end CumulativeBlocks

/-! ### Cycle Decomposition of a Finite Connected Quandle -/

section CycleDecompositionDef

variable (Q : Type*) [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- Cycle decomposition of a finite connected quandle `Q` along the disjoint-cycle structure of
the right translation `rightTranslation base` at a chosen basepoint `base : Q`. -/
structure CycleDecomposition (hconn : Rack.IsConnected Q) where
  /-- Distinguished element `1 ∈ X` whose right translation `R_1` determines the cycle blocks. -/
  base : Q
  /-- Distinguished representative `a_s` at the end of each cycle `C_s` of `R_1`. -/
  rep : Fin (Quandle.profile Q hconn).length → Q
  /-- The first cycle `C_1 = {1}` has `a_1 = 1`. -/
  rep_zero :
    rep ⟨0, List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)⟩ = base
  /-- The `s`-th orbit of `R_1` has length `ℓ_s`. -/
  card_permOrbit_rep :
    ∀ s : Fin (Quandle.profile Q hconn).length,
      ((rightTranslation base).permOrbit (rep s)).card = (Quandle.profile Q hconn)[s]
  /-- Distinct indices `s ≠ t` label disjoint cycles of `R_1`. -/
  pairwise_disjoint_permOrbit :
    Pairwise (fun s t : Fin (Quandle.profile Q hconn).length ↦
      Disjoint ((rightTranslation base).permOrbit (rep s))
        ((rightTranslation base).permOrbit (rep t)))
  /-- The cycles `C_1, …, C_c` partition `Q`. -/
  biUnion_permOrbit_eq_univ :
    (Finset.univ.biUnion fun s : Fin (Quandle.profile Q hconn).length ↦
      (rightTranslation base).permOrbit (rep s)) = Finset.univ

end CycleDecompositionDef

private lemma list_pairwise_of_mergeSort_le {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.mergeSort (fun a b ↦ decide (f a ≤ f b))).map f).Pairwise (· ≤ ·) := by
  have hp := List.pairwise_mergeSort
    (le := fun a b : α ↦ decide (f a ≤ f b))
    (fun a b c hab hbc ↦ decide_eq_true ((decide_eq_true_eq.mp hab).trans
      (decide_eq_true_eq.mp hbc)))
    (fun a b ↦ decide_eq_true (le_total (f a) (f b)))
    l
  rw [List.pairwise_map]
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

private lemma list_eq_of_perm_of_pairwise_le {l₁ l₂ : List ℕ}
    (hperm : l₁.Perm l₂) (hp₁ : l₁.Pairwise (· ≤ ·)) (hp₂ : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ le_antisymm h12 h21) hp₁ hp₂

private lemma permOrbit_eq_of_mem_perm {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (hy : y ∈ σ.permOrbit x) :
    σ.permOrbit y = σ.permOrbit x := by
  obtain ⟨i, rfl⟩ := Equiv.Perm.mem_permOrbit.mp hy
  ext z
  simp only [Equiv.Perm.mem_permOrbit]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + i, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - i, by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩

/-- Every finite connected quandle admits a `CycleDecomposition`. -/
theorem exists_cycleDecomposition (Q : Type*) [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) : Nonempty (CycleDecomposition Q hconn) := by
  obtain ⟨x₀⟩ := hconn.1
  let σ : Equiv.Perm Q := rightTranslation x₀
  let L : List ℕ := Quandle.profile Q hconn
  have hL_eq : L = σ.cycleLengths := (Quandle.pointCycleLengths_eq_profile hconn x₀).symm
  let raw : List (Finset Q) := σ.orbitsFinset.toList
  let sorted : List (Finset Q) := raw.mergeSort (fun A B : Finset Q ↦ decide (A.card ≤ B.card))
  have hperm_sorted : sorted.Perm raw := List.mergeSort_perm raw _
  have hmap_eq : sorted.map Finset.card = L := by
    apply list_eq_of_perm_of_pairwise_le
    · rw [← Multiset.coe_eq_coe]
      have h1 : (sorted.map Finset.card : Multiset ℕ) = (raw.map Finset.card : Multiset ℕ) :=
        Multiset.coe_eq_coe.mpr (hperm_sorted.map Finset.card)
      have h2 : (raw.map Finset.card : Multiset ℕ) = σ.partition.parts := by
        rw [← Equiv.Perm.orbitsFinset_card_multiset_eq_parts σ]
        change Multiset.map Finset.card (raw : Multiset (Finset Q)) =
          Multiset.map Finset.card σ.orbitsFinset.val
        rw [Finset.coe_toList]
      have h3 : (L : Multiset ℕ) = σ.partition.parts := by
        rw [hL_eq, Equiv.Perm.cycleLengths_def, Multiset.sort_eq]
      exact h1.trans (h2.trans h3.symm)
    · exact list_pairwise_of_mergeSort_le Finset.card raw
    · exact Quandle.pairwise_le_profile hconn
  have hlen : sorted.length = L.length := by
    rw [← hmap_eq, List.length_map]
  have hmem_sorted : ∀ O : Finset Q, O ∈ sorted ↔ O ∈ σ.orbitsFinset := fun O ↦ by
    rw [hperm_sorted.mem_iff, Finset.mem_toList]
  have hnodup_sorted : sorted.Nodup :=
    hperm_sorted.nodup_iff.mpr σ.orbitsFinset.nodup_toList
  have hx₀_orb : σ.permOrbit x₀ ∈ sorted :=
    (hmem_sorted _).mpr (σ.permOrbit_mem_orbitsFinset x₀)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp hx₀_orb
  have hpos_len : 0 < L.length := List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)
  let getSorted : Fin L.length → Finset Q :=
    fun k ↦ sorted[k.1]'(Nat.lt_of_lt_of_eq k.2 hlen.symm)
  have hgetSorted_card : ∀ k : Fin L.length, (getSorted k).card = L[k] := by
    intro k
    have hk : L[k.1]'k.2 = (sorted.map Finset.card)[k.1]'(by rw [hmap_eq]; exact k.2) :=
      List.getElem_of_eq hmap_eq.symm k.2
    simpa [getSorted] using hk.symm
  have hgetSorted_inj : Function.Injective getSorted := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_sorted).mp hab)
  let i₀Fin : Fin L.length := ⟨i₀, Nat.lt_of_lt_of_eq hi₀ hlen⟩
  let zeroFin : Fin L.length := ⟨0, hpos_len⟩
  let swapIdx : Fin L.length ≃ Fin L.length := Equiv.swap zeroFin i₀Fin
  let orbitAt : Fin L.length → Finset Q := fun s ↦ getSorted (swapIdx s)
  have horbitAt_zero : orbitAt zeroFin = σ.permOrbit x₀ := by
    change getSorted (swapIdx zeroFin) = σ.permOrbit x₀
    rw [Equiv.swap_apply_left]
    exact hi₀_eq
  have horbitAt_eq : ∀ u v : Fin L.length, swapIdx u = v → (orbitAt u).card = L[v] := by
    intro u v huv
    rw [← hgetSorted_card v]
    exact congrArg Finset.card (congrArg getSorted huv)
  have horbitAt_card : ∀ s : Fin L.length, (orbitAt s).card = L[s] := by
    intro s
    have hx₀_card : (σ.permOrbit x₀).card = 1 := by
      have hfix : Function.IsFixedPt σ x₀ := Quandle.rightTrans_self x₀
      have heq : σ.permOrbit x₀ = {x₀} := by
        ext z
        simp only [Equiv.Perm.mem_permOrbit, Finset.mem_singleton]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hfix.perm_zpow k, fun h ↦ ⟨0, h.symm⟩⟩
      rw [heq, Finset.card_singleton]
    have hL0 : L[zeroFin] = 1 := by
      have hh := Quandle.head_profile_eq_one hconn
      simpa [L, List.head_eq_getElem, zeroFin] using hh
    by_cases hs0 : s = zeroFin
    · subst hs0
      rw [horbitAt_zero, hx₀_card, hL0]
    · by_cases hsi : s = i₀Fin
      · subst hsi
        have h1 : (orbitAt i₀Fin).card = L[zeroFin] :=
          horbitAt_eq i₀Fin zeroFin (Equiv.swap_apply_right zeroFin i₀Fin)
        have hi₀_card : (getSorted i₀Fin).card = 1 := by
          change (sorted[i₀]'(Nat.lt_of_lt_of_eq i₀Fin.2 hlen.symm)).card = 1
          rw [hi₀_eq, hx₀_card]
        rw [h1, hL0, ← hgetSorted_card i₀Fin, hi₀_card]
      · exact horbitAt_eq s s (Equiv.swap_apply_of_ne_of_ne hs0 hsi)
  have horbitAt_mem : ∀ s : Fin L.length, orbitAt s ∈ σ.orbitsFinset := fun s ↦
    (hmem_sorted _).mp (List.getElem_mem _)
  have hrep_exists : ∀ s : Fin L.length, ∃ y : Q,
      (s = zeroFin → y = x₀) ∧ σ.permOrbit y = orbitAt s := by
    intro s
    by_cases hs0 : s = zeroFin
    · subst hs0
      exact ⟨x₀, fun _ ↦ rfl, horbitAt_zero.symm⟩
    · obtain ⟨y, hy⟩ := Equiv.Perm.mem_orbitsFinset.mp (horbitAt_mem s)
      exact ⟨y, fun h ↦ absurd h hs0, hy⟩
  let rep : Fin L.length → Q := fun s ↦ Classical.choose (hrep_exists s)
  have hrep_spec : ∀ s : Fin L.length,
      (s = zeroFin → rep s = x₀) ∧ σ.permOrbit (rep s) = orbitAt s :=
    fun s ↦ Classical.choose_spec (hrep_exists s)
  refine ⟨⟨x₀, rep, (hrep_spec zeroFin).1 rfl, ?_, ?_, ?_⟩⟩
  · intro s
    rw [(hrep_spec s).2]
    exact horbitAt_card s
  · intro s t hst
    rw [(hrep_spec s).2, (hrep_spec t).2]
    have hne_orb : orbitAt s ≠ orbitAt t :=
      fun heq ↦ hst (swapIdx.injective (hgetSorted_inj heq))
    obtain ⟨a, ha⟩ := Equiv.Perm.mem_orbitsFinset.mp (horbitAt_mem s)
    obtain ⟨b, hb⟩ := Equiv.Perm.mem_orbitsFinset.mp (horbitAt_mem t)
    rw [Finset.disjoint_left]
    intro z hza hzb
    have hza' : z ∈ σ.permOrbit a := ha.symm ▸ hza
    have hzb' : z ∈ σ.permOrbit b := hb.symm ▸ hzb
    exact hne_orb
      (ha.symm.trans ((permOrbit_eq_of_mem_perm hza').symm.trans
        ((permOrbit_eq_of_mem_perm hzb').trans hb)))
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hz_mem : σ.permOrbit z ∈ sorted :=
      (hmem_sorted _).mpr (σ.permOrbit_mem_orbitsFinset z)
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hz_mem
    let jFin : Fin L.length := ⟨j, Nat.lt_of_lt_of_eq hj hlen⟩
    refine ⟨swapIdx.symm jFin, ?_⟩
    rw [(hrep_spec (swapIdx.symm jFin)).2]
    have horb_eq : orbitAt (swapIdx.symm jFin) = σ.permOrbit z := by
      change getSorted (swapIdx (swapIdx.symm jFin)) = σ.permOrbit z
      rw [swapIdx.apply_symm_apply]
      exact hj_eq
    rw [horb_eq]
    exact Equiv.Perm.self_mem_permOrbit σ z

/-! ### Cycle Elements, Five Right-Translation Identities, and `ℛ_{t, u}` -/

namespace CycleDecomposition

variable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q] {hconn : Rack.IsConnected Q}
  (d : CycleDecomposition Q hconn)

/-- The `s`-th cycle subset `C_s ⊆ Q` of `rightTranslation d.base`. -/
def cycleSet (s : Fin (Quandle.profile Q hconn).length) : Finset Q :=
  (rightTranslation d.base).permOrbit (d.rep s)

/-- Membership in `d.cycleSet s`. -/
theorem mem_cycleSet_iff {s : Fin (Quandle.profile Q hconn).length} {x : Q} :
    x ∈ d.cycleSet s ↔ x ∈ (rightTranslation d.base).permOrbit (d.rep s) :=
  Iff.rfl

/-- Cardinality `(d.cycleSet s).card = (Quandle.profile Q hconn)[s]`. -/
@[simp] theorem card_cycleSet (s : Fin (Quandle.profile Q hconn).length) :
    (d.cycleSet s).card = (Quandle.profile Q hconn)[s] :=
  d.card_permOrbit_rep s

/-- `d.rep s ∈ d.cycleSet s`. -/
@[simp] theorem rep_mem_cycleSet (s : Fin (Quandle.profile Q hconn).length) :
    d.rep s ∈ d.cycleSet s :=
  Equiv.Perm.self_mem_permOrbit _ _

/-- `d.base ∈ d.cycleSet 0`. -/
@[simp] theorem base_mem_cycleSet_zero :
    d.base ∈ d.cycleSet ⟨0, List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)⟩ := by
  rw [← d.rep_zero]
  exact d.rep_mem_cycleSet _

/-- `d.cycleSet 0 = {d.base}`. -/
theorem cycleSet_zero_eq_singleton :
    d.cycleSet ⟨0, List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)⟩ = {d.base} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨d.base_mem_cycleSet_zero, fun x hx ↦ ?_⟩
  have h1 :
      (d.cycleSet ⟨0, List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)⟩).card = 1 := by
    rw [card_cycleSet]
    have hh := Quandle.head_profile_eq_one hconn
    simpa [List.head_eq_getElem] using hh
  exact Finset.card_le_one.mp (le_of_eq h1) x hx d.base d.base_mem_cycleSet_zero

/-- Disjointness of `d.cycleSet s` and `d.cycleSet t` for `s ≠ t`. -/
theorem disjoint_cycleSet {s t : Fin (Quandle.profile Q hconn).length} (hst : s ≠ t) :
    Disjoint (d.cycleSet s) (d.cycleSet t) :=
  d.pairwise_disjoint_permOrbit hst

/-- Every element `x : Q` belongs to `d.cycleSet s` for a unique `s`. -/
theorem existsUnique_mem_cycleSet (x : Q) :
    ∃! s : Fin (Quandle.profile Q hconn).length, x ∈ d.cycleSet s := by
  have hx : x ∈ Finset.univ.biUnion
      (fun s : Fin (Quandle.profile Q hconn).length ↦
        (rightTranslation d.base).permOrbit (d.rep s)) := by
    rw [d.biUnion_permOrbit_eq_univ]
    exact Finset.mem_univ x
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hx
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  by_contra hts
  exact Finset.disjoint_left.mp (d.disjoint_cycleSet hts) ht hs

/-- Union `C_{s₁, …, s_r}` of cycle subsets over `S : Finset (Fin c)`. -/
def cycleUnion (S : Finset (Fin (Quandle.profile Q hconn).length)) : Finset Q :=
  S.biUnion d.cycleSet

/-- Membership in `d.cycleUnion S`. -/
@[simp, grind =] theorem mem_cycleUnion_iff
    {S : Finset (Fin (Quandle.profile Q hconn).length)} {x : Q} :
    x ∈ d.cycleUnion S ↔ ∃ s ∈ S, x ∈ d.cycleSet s :=
  Finset.mem_biUnion

/-- Cardinality of `d.cycleUnion S` equals `∑ s ∈ S, (Quandle.profile Q hconn)[s]`. -/
theorem card_cycleUnion (S : Finset (Fin (Quandle.profile Q hconn).length)) :
    (d.cycleUnion S).card = ∑ s ∈ S, (Quandle.profile Q hconn)[s] := by
  rw [cycleUnion, Finset.card_biUnion (fun s _ t _ hst ↦ d.disjoint_cycleSet hst)]
  simp only [card_cycleSet]

/-- Invariance of `d.cycleSet s` under integer powers of `rightTranslation d.base`. -/
theorem zpow_base_mem_cycleSet {s : Fin (Quandle.profile Q hconn).length} {x : Q}
    (hx : x ∈ d.cycleSet s) (m : ℤ) :
    (rightTranslation d.base ^ m) x ∈ d.cycleSet s := by
  obtain ⟨k, rfl⟩ := Equiv.Perm.mem_permOrbit.mp hx
  exact Equiv.Perm.mem_permOrbit.mpr ⟨m + k, by rw [zpow_add, Equiv.Perm.mul_apply]⟩

/-- Invariance of `d.cycleSet s` under natural powers of `rightTranslation d.base`. -/
theorem pow_base_mem_cycleSet {s : Fin (Quandle.profile Q hconn).length} {x : Q}
    (hx : x ∈ d.cycleSet s) (m : ℕ) :
    (rightTranslation d.base ^ m) x ∈ d.cycleSet s := by
  simpa using d.zpow_base_mem_cycleSet hx (m : ℤ)

/-- For any `x ∈ d.cycleSet s` and `m : ℕ`, `(rightTranslation d.base ^ m) x = x` iff
`L[s] ∣ m`. -/
theorem pow_base_apply_eq_self_iff {s : Fin (Quandle.profile Q hconn).length} {x : Q}
    (hx : x ∈ d.cycleSet s) (m : ℕ) :
    (rightTranslation d.base ^ m) x = x ↔ (Quandle.profile Q hconn)[s] ∣ m := by
  rw [Equiv.Perm.pow_apply_eq_self_iff_card_permOrbit_dvd]
  have horb : (rightTranslation d.base).permOrbit x = d.cycleSet s :=
    permOrbit_eq_of_mem_perm hx
  rw [horb, d.card_cycleSet s]

/-- For `x ∈ d.cycleSet s` with `2 ≤ L[s]`, `rightTranslation d.base x ≠ x`. -/
theorem base_rightTrans_ne_of_mem_cycleSet {s : Fin (Quandle.profile Q hconn).length} {x : Q}
    (hx : x ∈ d.cycleSet s) (h2 : 2 ≤ (Quandle.profile Q hconn)[s]) :
    rightTranslation d.base x ≠ x := by
  intro hfix
  have h1 : (rightTranslation d.base ^ 1) x = x := by simpa using hfix
  have hdvd := (d.pow_base_apply_eq_self_iff hx 1).mp h1
  have hle := Nat.le_of_dvd Nat.zero_lt_one hdvd
  omega

/-- The `k`-th element `a_{s-1} + k` (for `1 ≤ k ≤ ℓ_s`) of cycle `s`, defined by
`(rightTranslation d.base ^ k) (d.rep s)`. -/
def cycleElem (s : Fin (Quandle.profile Q hconn).length) (k : ℕ) : Q :=
  (rightTranslation d.base ^ k) (d.rep s)

/-- `d.cycleElem s k ∈ d.cycleSet s` for all `k : ℕ`. -/
@[simp] theorem cycleElem_mem_cycleSet (s : Fin (Quandle.profile Q hconn).length) (k : ℕ) :
    d.cycleElem s k ∈ d.cycleSet s :=
  d.pow_base_mem_cycleSet (d.rep_mem_cycleSet s) k

/-- `d.cycleElem s (Quandle.profile Q hconn)[s] = d.rep s` (the end element `a_s`). -/
theorem cycleElem_length_eq_rep (s : Fin (Quandle.profile Q hconn).length) :
    d.cycleElem s (Quandle.profile Q hconn)[s] = d.rep s := by
  rw [cycleElem, d.pow_base_apply_eq_self_iff (d.rep_mem_cycleSet s)]

/-- Every `x ∈ d.cycleSet s` equals `d.cycleElem s k` for some `1 ≤ k ≤ L[s]`. -/
theorem exists_one_le_cycleElem_eq {s : Fin (Quandle.profile Q hconn).length} {x : Q}
    (hx : x ∈ d.cycleSet s) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (Quandle.profile Q hconn)[s] ∧ d.cycleElem s k = x := by
  obtain ⟨r, hr_lt, hr_eq⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hx
  have hcard : ((rightTranslation d.base).permOrbit (d.rep s)).card =
      (Quandle.profile Q hconn)[s] := d.card_cycleSet s
  have hr_lt' : r < (Quandle.profile Q hconn)[s] := hcard ▸ hr_lt
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨(Quandle.profile Q hconn)[s],
      Quandle.pos_of_mem_profile (List.getElem_mem s.2), le_rfl,
      (d.cycleElem_length_eq_rep s).trans hr_eq⟩
  · exact ⟨r, hr_pos, Nat.le_of_lt hr_lt', hr_eq⟩

/-- **Theorem 2.2 (1)**: `rightTranslation d.base` fixes `d.base` and advances `d.cycleElem s k` to
`d.cycleElem s (k + 1)` (with `d.cycleElem s L[s] = d.rep s` wrapping to `d.cycleElem s 1`). -/
theorem perm_one (s : Fin (Quandle.profile Q hconn).length) (k : ℕ) :
    rightTranslation d.base d.base = d.base ∧
      rightTranslation d.base (d.cycleElem s k) = d.cycleElem s (k + 1) ∧
      rightTranslation d.base (d.rep s) = d.cycleElem s 1 := by
  refine ⟨Quandle.rightTrans_self d.base, ?_, ?_⟩
  · rw [cycleElem, cycleElem, pow_succ', Equiv.Perm.mul_apply]
  · simp [cycleElem]

omit [Fintype Q] [DecidableEq Q] in
private lemma rightTranslation_act_eq (x y : Q) :
    rightTranslation (rightOp y x) =
      rightTranslation x * rightTranslation y * (rightTranslation x)⁻¹ :=
  Rack.rightTrans_act x y

private lemma rightTranslation_pow_base_act (x : Q) (k : ℕ) :
    rightTranslation ((rightTranslation d.base ^ k) x) =
      rightTranslation d.base ^ k * rightTranslation x * (rightTranslation d.base ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, rightTranslation_apply, rightTranslation_act_eq, ih]
    simp only [mul_inv_rev, mul_assoc]

/-- **Theorem 2.2 (2)**: `R_{a_{s-1} + k} = R_1^k * R_{a_s} * R_1^{-k}` for all `s` and `k`. -/
theorem perm_two (s : Fin (Quandle.profile Q hconn).length) (k : ℕ) :
    rightTranslation (d.cycleElem s k) =
      rightTranslation d.base ^ k * rightTranslation (d.rep s) *
        (rightTranslation d.base ^ k)⁻¹ :=
  d.rightTranslation_pow_base_act (d.rep s) k

/-- **Theorem 2.2 (3)**: if `R_{a_s}(1) = d.cycleElem t k ∈ C_t`, then
`R_1^k * R_{a_t} * R_1^{-k} = R_{a_s} * R_1 * R_{a_s}^{-1}`. -/
theorem perm_three (s t : Fin (Quandle.profile Q hconn).length) (k : ℕ)
    (hk : rightTranslation (d.rep s) d.base = d.cycleElem t k) :
    rightTranslation d.base ^ k * rightTranslation (d.rep t) * (rightTranslation d.base ^ k)⁻¹ =
      rightTranslation (d.rep s) * rightTranslation d.base *
        (rightTranslation (d.rep s))⁻¹ := by
  rw [← d.perm_two t k, ← hk, rightTranslation_apply, rightTranslation_act_eq]

omit [Fintype Q] [DecidableEq Q] in
/-- **Theorem 2.2 (4)**: if `R_j(i) = i`, then `R_i * R_j = R_j * R_i`. -/
theorem perm_four {i j : Q} (h : rightTranslation j i = i) :
    rightTranslation i * rightTranslation j = rightTranslation j * rightTranslation i :=
  Rack.commute_rightTrans_of_fixed h

/-- **Theorem 2.2 (5)**: if `R_{a_t}(a_{s-1} + k) = 1`, then
`R_{a_t}^{-1} * R_1 * R_{a_t} = R_1^k * R_{a_s} * R_1^{-k}`. -/
theorem perm_five (s t : Fin (Quandle.profile Q hconn).length) (k : ℕ)
    (hk : rightTranslation (d.rep t) (d.cycleElem s k) = d.base) :
    (rightTranslation (d.rep t))⁻¹ * rightTranslation d.base * rightTranslation (d.rep t) =
      rightTranslation d.base ^ k * rightTranslation (d.rep s) *
        (rightTranslation d.base ^ k)⁻¹ := by
  rw [← d.perm_two s k, ← hk, rightTranslation_apply, rightTranslation_act_eq]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

private lemma pow_base_rightOp_eq {m : ℕ} (x y : Q) :
    (rightTranslation d.base ^ m) (rightOp x y) =
      rightOp ((rightTranslation d.base ^ m) x) ((rightTranslation d.base ^ m) y) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      rightTranslation_apply, rightTranslation_apply, rightTranslation_apply, ih]
    simp only [rightOp_def]
    exact Shelf.self_distrib (x := d.base) (y := (rightTranslation d.base ^ n) y)
      (z := (rightTranslation d.base ^ n) x)

/-- **Proposition 2.1**: if `i_t ∈ C_t`, `i_u ∈ C_u`, and `i_t * i_u ∈ C_v`, then
`ℓ_v ∣ [ℓ_t, ℓ_u]`. -/
theorem dvd_lcm_of_mem_cycleSet {t u v : Fin (Quandle.profile Q hconn).length}
    {i_t i_u : Q} (ht : i_t ∈ d.cycleSet t) (hu : i_u ∈ d.cycleSet u)
    (hv : rightOp i_t i_u ∈ d.cycleSet v) :
    (Quandle.profile Q hconn)[v] ∣
      Nat.lcm (Quandle.profile Q hconn)[t] (Quandle.profile Q hconn)[u] := by
  set m := Nat.lcm (Quandle.profile Q hconn)[t] (Quandle.profile Q hconn)[u]
  have hmt : (rightTranslation d.base ^ m) i_t = i_t :=
    (d.pow_base_apply_eq_self_iff ht m).mpr (Nat.dvd_lcm_left _ _)
  have hmu : (rightTranslation d.base ^ m) i_u = i_u :=
    (d.pow_base_apply_eq_self_iff hu m).mpr (Nat.dvd_lcm_right _ _)
  have hact := d.pow_base_rightOp_eq (m := m) i_t i_u
  rw [hmt, hmu] at hact
  exact (d.pow_base_apply_eq_self_iff hv m).mp hact

/-- Product subset `ℛ_{t, u} := {x * y | x ∈ C_t ∧ y ∈ C_u}` for cycle indices `t, u`. -/
def prodSet (t u : Fin (Quandle.profile Q hconn).length) : Finset Q :=
  (d.cycleSet t ×ˢ d.cycleSet u).image (fun p ↦ rightOp p.1 p.2)

/-- Membership characterization for `d.prodSet t u`. -/
@[simp, grind =] theorem mem_prodSet_iff {t u : Fin (Quandle.profile Q hconn).length} {z : Q} :
    z ∈ d.prodSet t u ↔ ∃ x ∈ d.cycleSet t, ∃ y ∈ d.cycleSet u, rightOp x y = z := by
  simp only [prodSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

/-- Every product subset `d.prodSet t u` is nonempty. -/
theorem prodSet_nonempty (t u : Fin (Quandle.profile Q hconn).length) :
    (d.prodSet t u).Nonempty := by
  refine ⟨rightOp (d.rep t) (d.rep u), ?_⟩
  rw [d.mem_prodSet_iff]
  exact ⟨d.rep t, d.rep_mem_cycleSet t, d.rep u, d.rep_mem_cycleSet u, rfl⟩

/-- **Corollary 2.2**: `ℛ_{t, u} ⊆ ⋃_{w : ℓ_w ∣ [ℓ_t, ℓ_u]} C_w`. -/
theorem prodSet_subset_cycleUnion_dvd_lcm (t u : Fin (Quandle.profile Q hconn).length) :
    d.prodSet t u ⊆
      d.cycleUnion (Finset.univ.filter fun w : Fin (Quandle.profile Q hconn).length ↦
        (Quandle.profile Q hconn)[w] ∣
          Nat.lcm (Quandle.profile Q hconn)[t] (Quandle.profile Q hconn)[u]) := by
  intro z hz
  obtain ⟨i_t, ht, i_u, hu, rfl⟩ := d.mem_prodSet_iff.mp hz
  obtain ⟨v, hv, _⟩ := d.existsUnique_mem_cycleSet (rightOp i_t i_u)
  rw [mem_cycleUnion_iff]
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, d.dvd_lcm_of_mem_cycleSet ht hu hv⟩, hv⟩

/-- **Corollary 2.3**: if `ℓ_t ∤ ℓ_u`, then
`ℛ_{t, u} ⊆ ⋃_{w : ℓ_w ∤ ℓ_u ∧ (ℓ_u ∤ ℓ_w ∨ ℓ_t ∣ ℓ_w)} C_w`. -/
theorem prodSet_subset_cycleUnion_not_dvd {t u : Fin (Quandle.profile Q hconn).length}
    (htu : ¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[u]) :
    d.prodSet t u ⊆
      d.cycleUnion (Finset.univ.filter fun w : Fin (Quandle.profile Q hconn).length ↦
        ¬ (Quandle.profile Q hconn)[w] ∣ (Quandle.profile Q hconn)[u] ∧
          (¬ (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[w] ∨
            (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[w])) := by
  intro z hz
  obtain ⟨i_t, ht, i_u, hu, rfl⟩ := d.mem_prodSet_iff.mp hz
  obtain ⟨v, hv, _⟩ := d.existsUnique_mem_cycleSet (rightOp i_t i_u)
  rw [mem_cycleUnion_iff]
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, hv⟩
  by_contra hbad
  have hcases : (Quandle.profile Q hconn)[v] ∣ (Quandle.profile Q hconn)[u] ∨
      ((Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[v] ∧
        ¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[v]) := by
    tauto
  set m := Nat.lcm (Quandle.profile Q hconn)[u] (Quandle.profile Q hconn)[v]
  have hmu : (rightTranslation d.base ^ m) i_u = i_u :=
    (d.pow_base_apply_eq_self_iff hu m).mpr (Nat.dvd_lcm_left _ _)
  have hmv : (rightTranslation d.base ^ m) (rightOp i_t i_u) = rightOp i_t i_u :=
    (d.pow_base_apply_eq_self_iff hv m).mpr (Nat.dvd_lcm_right _ _)
  have hact := d.pow_base_rightOp_eq (m := m) i_t i_u
  rw [hmu, hmv] at hact
  have hrinj : rightTranslation i_u ((rightTranslation d.base ^ m) i_t) =
      rightTranslation i_u i_t := hact.symm
  have hmt : (rightTranslation d.base ^ m) i_t = i_t :=
    (rightTranslation i_u).injective hrinj
  have htm : (Quandle.profile Q hconn)[t] ∣ m :=
    (d.pow_base_apply_eq_self_iff ht m).mp hmt
  rcases hcases with hvu | ⟨huv, htv⟩
  · have hm_eq : m = (Quandle.profile Q hconn)[u] := Nat.lcm_eq_left hvu
    exact htu (hm_eq ▸ htm)
  · have hm_eq : m = (Quandle.profile Q hconn)[v] := Nat.lcm_eq_right huv
    exact htv (hm_eq ▸ htm)

/-- **Corollary 2.4**: if `Q` is Latin, `ℓ_t ∤ ℓ_u`, and `ℓ_u ∤ ℓ_t`, then `ℛ_{t, u}` is
contained in the union of `C_w` over indices `w` satisfying
`ℓ_w ∤ ℓ_u ∧ ℓ_w ∤ ℓ_t ∧ (ℓ_u ∤ ℓ_w ∨ ℓ_t ∣ ℓ_w) ∧ (ℓ_t ∤ ℓ_w ∨ ℓ_u ∣ ℓ_w)`. -/
theorem prodSet_subset_cycleUnion_of_isLatin (hlatin : Shelf.IsLatin Q)
    {t u : Fin (Quandle.profile Q hconn).length}
    (htu : ¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[u])
    (hut : ¬ (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[t]) :
    d.prodSet t u ⊆
      d.cycleUnion (Finset.univ.filter fun w : Fin (Quandle.profile Q hconn).length ↦
        ¬ (Quandle.profile Q hconn)[w] ∣ (Quandle.profile Q hconn)[u] ∧
        ¬ (Quandle.profile Q hconn)[w] ∣ (Quandle.profile Q hconn)[t] ∧
        (¬ (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[w] ∨
          (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[w]) ∧
        (¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[w] ∨
          (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[w])) := by
  intro z hz
  obtain ⟨i_t, ht, i_u, hu, rfl⟩ := d.mem_prodSet_iff.mp hz
  obtain ⟨v, hv, _⟩ := d.existsUnique_mem_cycleSet (rightOp i_t i_u)
  have hz1 := d.prodSet_subset_cycleUnion_not_dvd htu hz
  rw [mem_cycleUnion_iff] at hz1
  obtain ⟨v₁, hv₁_mem, hv₁⟩ := hz1
  have hv_eq : v₁ = v := (d.existsUnique_mem_cycleSet (rightOp i_t i_u)).unique hv₁ hv
  rcases hv_eq with rfl
  rw [Finset.mem_filter] at hv₁_mem
  have hcond1 := hv₁_mem.2
  have hcond2 : ¬ (Quandle.profile Q hconn)[v₁] ∣ (Quandle.profile Q hconn)[t] ∧
      (¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[v₁] ∨
        (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[v₁]) := by
    by_contra hbad
    have hcases : (Quandle.profile Q hconn)[v₁] ∣ (Quandle.profile Q hconn)[t] ∨
        ((Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[v₁] ∧
          ¬ (Quandle.profile Q hconn)[u] ∣ (Quandle.profile Q hconn)[v₁]) := by
      tauto
    set m := Nat.lcm (Quandle.profile Q hconn)[t] (Quandle.profile Q hconn)[v₁]
    have hmt : (rightTranslation d.base ^ m) i_t = i_t :=
      (d.pow_base_apply_eq_self_iff ht m).mpr (Nat.dvd_lcm_left _ _)
    have hmv : (rightTranslation d.base ^ m) (rightOp i_t i_u) = rightOp i_t i_u :=
      (d.pow_base_apply_eq_self_iff hv₁ m).mpr (Nat.dvd_lcm_right _ _)
    have hact := d.pow_base_rightOp_eq (m := m) i_t i_u
    rw [hmt, hmv] at hact
    have hlinj : leftTranslation i_t ((rightTranslation d.base ^ m) i_u) =
        leftTranslation i_t i_u := hact.symm
    have hmu : (rightTranslation d.base ^ m) i_u = i_u :=
      (hlatin i_t).injective hlinj
    have hum : (Quandle.profile Q hconn)[u] ∣ m :=
      (d.pow_base_apply_eq_self_iff hu m).mp hmu
    rcases hcases with hvt | ⟨htv, huv⟩
    · have hm_eq : m = (Quandle.profile Q hconn)[t] := Nat.lcm_eq_left hvt
      exact hut (hm_eq ▸ hum)
    · have hm_eq : m = (Quandle.profile Q hconn)[v₁] := Nat.lcm_eq_right htv
      exact huv (hm_eq ▸ hum)
  rw [mem_cycleUnion_iff]
  exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁,
    hcond1.1, hcond2.1, hcond1.2, hcond2.2⟩, hv₁⟩

/-- **Corollary 2.5**: if `C_t = {i_t}`, then there exists `v` such that `ℓ_v ∣ ℓ_u`,
`ℛ_{t, u} ⊆ C_v`, and for every `i_v ∈ C_v`, the equation `i_t * x = i_v` has `ℓ_u / ℓ_v`
solutions `x ∈ C_u`. -/
theorem prodSet_subset_singleton_cycleSet {t u : Fin (Quandle.profile Q hconn).length}
    {i_t : Q} (ht : d.cycleSet t = {i_t}) :
    ∃ v : Fin (Quandle.profile Q hconn).length,
      (Quandle.profile Q hconn)[v] ∣ (Quandle.profile Q hconn)[u] ∧
      d.prodSet t u ⊆ d.cycleSet v ∧
      ∀ i_v ∈ d.cycleSet v,
        ((d.cycleSet u).filter (fun x ↦ rightOp i_t x = i_v)).card =
          (Quandle.profile Q hconn)[u] / (Quandle.profile Q hconn)[v] := by
  have hit_mem : i_t ∈ d.cycleSet t := ht ▸ Finset.mem_singleton_self i_t
  have hit_fix : ∀ m : ℕ, (rightTranslation d.base ^ m) i_t = i_t := by
    intro m
    have hcard1 : (d.cycleSet t).card = 1 := by rw [ht, Finset.card_singleton]
    rw [card_cycleSet] at hcard1
    exact (d.pow_base_apply_eq_self_iff hit_mem m).mpr (hcard1 ▸ one_dvd m)
  obtain ⟨v, hv, _⟩ := d.existsUnique_mem_cycleSet (rightOp i_t (d.rep u))
  have hdvd : (Quandle.profile Q hconn)[v] ∣ (Quandle.profile Q hconn)[u] := by
    have hcard1 : (d.cycleSet t).card = 1 := by rw [ht, Finset.card_singleton]
    rw [card_cycleSet] at hcard1
    have h := d.dvd_lcm_of_mem_cycleSet hit_mem (d.rep_mem_cycleSet u) hv
    rw [hcard1] at h
    simpa using h
  have hsub : d.prodSet t u ⊆ d.cycleSet v := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := d.mem_prodSet_iff.mp hz
    rw [ht, Finset.mem_singleton] at hx
    subst hx
    obtain ⟨k, _, _, rfl⟩ := d.exists_one_le_cycleElem_eq hy
    rw [cycleElem, ← hit_fix k, ← d.pow_base_rightOp_eq]
    exact d.pow_base_mem_cycleSet hv k
  refine ⟨v, hdvd, hsub, fun i_v hiv ↦ ?_⟩
  set lu := (Quandle.profile Q hconn)[u]
  set lv := (Quandle.profile Q hconn)[v]
  have hlv_pos : 0 < lv := Quandle.pos_of_mem_profile (List.getElem_mem v.2)
  have hlu_pos : 0 < lu := Quandle.pos_of_mem_profile (List.getElem_mem u.2)
  have horb : (rightTranslation d.base).permOrbit (rightOp i_t (d.rep u)) = d.cycleSet v :=
    permOrbit_eq_of_mem_perm hv
  obtain ⟨r', hr'_lt, hr'_eq⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit (horb.symm ▸ hiv)
  have hcard_orb : ((rightTranslation d.base).permOrbit (rightOp i_t (d.rep u))).card = lv := by
    rw [horb]
    exact d.card_cycleSet v
  have hr'_lt' : r' < lv := hcard_orb ▸ hr'_lt
  let q := lu / lv
  have hlu_eq : lu = lv * q := (Nat.mul_div_cancel' hdvd).symm
  have hcard_eq : ((d.cycleSet u).filter (fun x ↦ rightOp i_t x = i_v)).card =
      (Finset.univ : Finset (Fin q)).card := by
    symm
    refine Finset.card_bij
      (fun (k : Fin q) _ ↦ (rightTranslation d.base ^ (r' + lv * k.1)) (d.rep u))
      ?_ ?_ ?_
    · intro k _
      refine Finset.mem_filter.mpr ⟨d.pow_base_mem_cycleSet (d.rep_mem_cycleSet u) _, ?_⟩
      rw [← hit_fix (r' + lv * k.1), ← d.pow_base_rightOp_eq, add_comm r' (lv * k.1),
        pow_add, Equiv.Perm.mul_apply, hr'_eq]
      exact (d.pow_base_apply_eq_self_iff hiv (lv * k.1)).mpr (dvd_mul_right lv k.1)
    · intro k₁ _ k₂ _ heq
      have hm1 : r' + lv * k₁.1 < lu := by
        rw [hlu_eq]
        calc r' + lv * k₁.1 < lv + lv * k₁.1 := Nat.add_lt_add_right hr'_lt' _
          _ = lv * (k₁.1 + 1) := by ring
          _ ≤ lv * q := Nat.mul_le_mul_left lv k₁.2
      have hm2 : r' + lv * k₂.1 < lu := by
        rw [hlu_eq]
        calc r' + lv * k₂.1 < lv + lv * k₂.1 := Nat.add_lt_add_right hr'_lt' _
          _ = lv * (k₂.1 + 1) := by ring
          _ ≤ lv * q := Nat.mul_le_mul_left lv k₂.2
      have hpow_le : ∀ a b : ℕ, a ≤ b → b < lu →
          (rightTranslation d.base ^ a) (d.rep u) = (rightTranslation d.base ^ b) (d.rep u) →
          a = b := by
        intro a b hle hb hab
        obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hfix : (rightTranslation d.base ^ δ) ((rightTranslation d.base ^ a) (d.rep u)) =
            (rightTranslation d.base ^ a) (d.rep u) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm δ a]
          exact hab.symm
        have hdvd_δ : lu ∣ δ :=
          (d.pow_base_apply_eq_self_iff
            (d.pow_base_mem_cycleSet (d.rep_mem_cycleSet u) a) δ).mp hfix
        rcases Nat.eq_zero_or_pos δ with rfl | hpos
        · rfl
        · have hle_δ := Nat.le_of_dvd hpos hdvd_δ
          omega
      have hidx : r' + lv * k₁.1 = r' + lv * k₂.1 := by
        rcases le_total (r' + lv * k₁.1) (r' + lv * k₂.1) with hle | hle
        · exact hpow_le _ _ hle hm2 heq
        · exact (hpow_le _ _ hle hm1 heq.symm).symm
      have hmul : lv * k₁.1 = lv * k₂.1 := Nat.add_left_cancel hidx
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hlv_pos hmul)
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hx_u, hx_op⟩ := hx
      obtain ⟨m, hm_lt, hm_eq⟩ := Equiv.Perm.exists_pow_lt_of_mem_permOrbit hx_u
      have hcu : ((rightTranslation d.base).permOrbit (d.rep u)).card = lu := d.card_cycleSet u
      have hm_lt' : m < lu := hcu ▸ hm_lt
      have hm_v : (rightTranslation d.base ^ m) (rightOp i_t (d.rep u)) = i_v := by
        rw [d.pow_base_rightOp_eq, hit_fix m, hm_eq, hx_op]
      have hdvd_diff : lv ∣ (m + lv - r') := by
        have h1 : (rightTranslation d.base ^ (m + lv)) (rightOp i_t (d.rep u)) = i_v := by
          rw [pow_add, Equiv.Perm.mul_apply,
            (d.pow_base_apply_eq_self_iff hv lv).mpr dvd_rfl, hm_v]
        have h2 : (rightTranslation d.base ^ (m + lv - r')) i_v = i_v := by
          nth_rw 1 [← hr'_eq]
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          exact h1
        exact (d.pow_base_apply_eq_self_iff hiv _).mp h2
      have hm_ge : r' ≤ m := by
        by_contra hlt
        have hlt' : m < r' := Nat.lt_of_not_ge hlt
        have hpos : 0 < m + lv - r' := by omega
        have hle := Nat.le_of_dvd hpos hdvd_diff
        omega
      obtain ⟨t', ht'⟩ := hdvd_diff
      have ht'_pos : 1 ≤ t' := by
        by_contra h0
        have ht'0 : t' = 0 := by omega
        rw [ht'0, mul_zero] at ht'
        omega
      let k : ℕ := t' - 1
      have hk_eq : m = r' + lv * k := by
        have hsucc : k + 1 = t' := by omega
        have hmul : lv * t' = lv * k + lv := by
          rw [← hsucc, Nat.mul_succ]
        omega
      have hk_lt : k < q := by
        by_contra hge
        have hge' : q ≤ k := Nat.le_of_not_lt hge
        have h1 : lu ≤ lv * k := by rw [hlu_eq]; exact Nat.mul_le_mul_left lv hge'
        omega
      exact ⟨⟨k, hk_lt⟩, Finset.mem_univ _, by rw [← hk_eq, hm_eq]⟩
  exact hcard_eq.trans (Finset.card_fin q)

/-- Predicate expressing that `table` is a valid cycle quandle table for `d`, i.e., every
nonempty table entry `table t u` contains `ℛ_{t, u}`. -/
def IsCycleQuandleTable
    (table : Fin (Quandle.profile Q hconn).length →
      Fin (Quandle.profile Q hconn).length →
      Finset (Fin (Quandle.profile Q hconn).length)) : Prop :=
  ∀ t u : Fin (Quandle.profile Q hconn).length,
    (table t u).Nonempty → d.prodSet t u ⊆ d.cycleUnion (table t u)

end CycleDecomposition

end Papers.arxiv_2405_11660
