module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Papers.arxiv_2410_13558.ZonalPartitionInvariants

/-!
# James's Zonal Polynomial Coefficients: Positivity, Recursion, and Uniqueness

Formalizes the recursive definition, strict positivity, and uniqueness of James's zonal
polynomial coefficients `b_{κ;g}` normalized by `b_{κ; 1^f} = f!` (Theorem 5.1, lines 597–605 of
Haoming Wang, *An explicit formula for zonal polynomials*, `arXiv:2410.13558`, `CC0 1.0`).
Re-exports `ZonalPartitionInvariants`.

## Main declarations

* `Papers.arxiv_2410_13558.monicZonalCoeff`, `Papers.arxiv_2410_13558.monicZonalCoeff_self`,
  `Papers.arxiv_2410_13558.monicZonalCoeff_of_strictlyDominates`,
  `Papers.arxiv_2410_13558.monicZonalCoeff_pos_of_dominates`: monic recursive coefficients
  `c_{κ;g}` with `c_{κ;κ} = 1` and strict positivity for `κ ⊵ g`.
* `Papers.arxiv_2410_13558.jamesZonalCoeff`, `Papers.arxiv_2410_13558.jamesZonalCoeff_bottom`,
  `Papers.arxiv_2410_13558.jamesZonalCoeff_of_strictlyDominates`,
  `Papers.arxiv_2410_13558.jamesZonalCoeff_unique`: James's normalized zonal coefficients
  `b_{κ;g}` satisfying `b_{κ; 1^f} = f!` and uniqueness (Theorem 5.1).

## Source correspondence

* `inventiones.tex` Section 5 (Theorem 5.1, lines 597–605).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Finset MvPolynomial

section ZonalCoefficients

private noncomputable def finEquivFinCoeff (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv

private def padPartAtCoeff {f : ℕ} (ξ : f.Partition) (i : ℕ) : ℕ :=
  (ξ.parts.sort (· ≥ ·)).getD i 0

private lemma dominates_prefix_sum_padPartAt {f : ℕ} {κ μ : f.Partition}
    (hdom : κ.Dominates μ) (k : ℕ) :
    ∑ i ∈ Finset.range k, padPartAtCoeff μ i ≤ ∑ i ∈ Finset.range k, padPartAtCoeff κ i := by
  simp only [padPartAtCoeff]
  rw [sum_range_getD_sort_eq_sum_take μ k, sum_range_getD_sort_eq_sum_take κ k]
  exact (Nat.Partition.dominates_iff.mp hdom) k

/-- Monic recursive zonal coefficients `c_{κ;g}` normalized by `c_{κ;κ} = 1`. -/
noncomputable def monicZonalCoeff {f : ℕ} (κ g : f.Partition) : ℝ :=
  if g = κ then 1
  else if κ.Dominates g then
    (∑ h ∈ (Finset.univ.filter
        (fun h : f.Partition ↦ κ.Dominates h ∧ h.StrictlyDominates g)).attach,
      monicZonalCoeff κ h.1 * laplaceBeltramiUpperCoeff h.1 g) /
    ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
      (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ))
  else 0
termination_by domDist κ g
decreasing_by
  have hf := Finset.mem_filter.mp h.2
  exact domDist_lt_of_strictlyDominates hf.2.1 hf.2.2

theorem monicZonalCoeff_def {f : ℕ} (κ g : f.Partition) :
    monicZonalCoeff κ g =
      if g = κ then 1
      else if κ.Dominates g then
        (∑ h ∈ (Finset.univ.filter
            (fun h : f.Partition ↦ κ.Dominates h ∧ h.StrictlyDominates g)).attach,
          monicZonalCoeff κ h.1 * laplaceBeltramiUpperCoeff h.1 g) /
        ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
          (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ))
      else 0 := by
  conv_lhs => rw [monicZonalCoeff]

@[simp]
theorem monicZonalCoeff_self {f : ℕ} (κ : f.Partition) : monicZonalCoeff κ κ = 1 := by
  rw [monicZonalCoeff]; simp

theorem monicZonalCoeff_eq_zero_of_not_dominates {f : ℕ} {κ g : f.Partition}
    (h : ¬ κ.Dominates g) : monicZonalCoeff κ g = 0 := by
  rw [monicZonalCoeff]; have hne : g ≠ κ := fun heq ↦ h (heq ▸ Nat.Partition.dominates_refl κ)
  simp [hne, h]

theorem monicZonalCoeff_of_strictlyDominates {f : ℕ} {κ g : f.Partition}
    (h : κ.StrictlyDominates g) :
    monicZonalCoeff κ g =
      (∑ h' ∈ Finset.univ.filter (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
        monicZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g) /
      ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
        (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ)) := by
  rw [monicZonalCoeff]; have h1 := Nat.Partition.strictlyDominates_iff.mp h
  simp only [Ne.symm h1.2, ↓reduceIte, h1.1]; congr 1
  exact Finset.sum_attach _ (fun h' : f.Partition ↦
    monicZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g)

/-- Constructing a partition from an antitone `Fin f → ℕ` summing to `f`. -/
private def partOfAntitone {f : ℕ} (s : Fin f → ℕ) (hs_sum : ∑ i : Fin f, s i = f) :
    f.Partition :=
  Nat.Partition.ofSums f (Finset.univ.val.map s) (by simpa [Finset.sum] using hs_sum)

private lemma padParts_partOfAntitone {f : ℕ} {s : Fin f → ℕ} (hs_anti : Antitone s)
    (hs_sum : ∑ i : Fin f, s i = f) (i : Fin f) :
    padParts f (partOfAntitone s hs_sum) i = s i := by
  let L := List.ofFn s
  have hL_pair : L.Pairwise (· ≥ ·) := List.pairwise_iff_getElem.mpr fun a b _ hb hab ↦ by
    simp only [L, List.getElem_ofFn]; exact hs_anti (Fin.mk_le_mk.mpr hab.le)
  have hsort : (partOfAntitone s hs_sum).parts.sort (· ≥ ·) = L.filter (· ≠ 0) := by
    have hp : (partOfAntitone s hs_sum).parts = ((L.filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
      have hfn : (Finset.univ.val.map s : Multiset ℕ) = (L : Multiset ℕ) :=
        Multiset.ext.mpr fun x ↦ by simp [L, List.count_ofFn]
      simp [partOfAntitone, Nat.Partition.ofSums, hfn, Multiset.filter_coe]
    rw [hp]; exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (List.Pairwise.filter _ hL_pair) (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  rw [padParts_apply, hsort]
  have hfilt : ∀ (M : List ℕ) (idx : ℕ), M.Pairwise (· ≥ ·) →
      (M.filter (· ≠ 0)).getD idx 0 = M.getD idx 0 := fun M ↦ by
    induction M with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro idx hpair; cases x with
      | zero =>
        have hxs0 : ∀ y ∈ xs, y = 0 := fun y hy ↦
          Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hpair).1 y hy)
        have hf0 : xs.filter (· ≠ 0) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hxs0 y hy]
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, hf0, List.getD_nil]
        cases idx with
        | zero => simp
        | succ m =>
          simp only [List.getD_cons_succ]
          rcases lt_or_ge m xs.length with hm | hm
          · rw [List.getD_eq_getElem _ _ hm]; exact (hxs0 _ (List.getElem_mem hm)).symm
          · rw [List.getD_eq_default _ _ hm]
      | succ d =>
        simp only [List.filter_cons, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, not_false_eq_true, decide_true, ↓reduceIte]
        cases idx with
        | zero => simp
        | succ m => simp only [List.getD_cons_succ]; exact ih m (List.pairwise_cons.mp hpair).2
  rw [hfilt L i.1 hL_pair, List.getD_eq_getElem _ _ (by simp [L])]; simp [L]

private lemma exists_covering_step_of_strictlyDominates {f : ℕ} {κ g : f.Partition}
    (hstrict : κ.StrictlyDominates g) :
    ∃ h : f.Partition, κ.Dominates h ∧ h.StrictlyDominates g ∧
      0 < laplaceBeltramiUpperCoeff h g := by
  classical
  obtain ⟨k₀, hk₀_lt, hk₀_strict⟩ := strictlyDominates_exists_strict_prefix hstrict
  have hdom := (Nat.Partition.strictlyDominates_iff.mp hstrict).1
  let P_k : ℕ → Prop := fun m ↦ m < f ∧
    ∑ i ∈ Finset.range (m + 1), padPartAtCoeff g i <
      ∑ i ∈ Finset.range (m + 1), padPartAtCoeff κ i
  have ex_k : ∃ m, P_k m := ⟨k₀, hk₀_lt, hk₀_strict⟩
  let k' : ℕ := Nat.find ex_k
  have hk'_lt : k' < f := (Nat.find_spec ex_k).1
  have hk'_strict :
      ∑ i ∈ Finset.range (k' + 1), padPartAtCoeff g i <
        ∑ i ∈ Finset.range (k' + 1), padPartAtCoeff κ i := (Nat.find_spec ex_k).2
  have hk'_min : ∀ m < k', ¬ P_k m := fun m hm ↦ Nat.find_min ex_k hm
  have hsum_f_eq : ∀ ξ : f.Partition, ∑ i ∈ Finset.range f, padPartAtCoeff ξ i = f := fun ξ ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ padPartAtCoeff ξ i) f]
    dsimp only [padPartAtCoeff]; simp_rw [← padParts_apply]
    exact sum_padParts_eq f ξ ξ.card_parts_le
  let P_l : ℕ → Prop := fun m ↦ k' < m ∧ m < f ∧
    ∑ i ∈ Finset.range (m + 1), padPartAtCoeff g i =
      ∑ i ∈ Finset.range (m + 1), padPartAtCoeff κ i
  have hex_l : ∃ m, P_l m := ⟨f - 1, by
    have hk'_ne : k' ≠ f - 1 := fun heq ↦ by
      have hs1 := hk'_strict
      rw [show k' + 1 = f by omega, hsum_f_eq g, hsum_f_eq κ] at hs1
      omega
    refine ⟨by omega, by omega, ?_⟩
    rw [show f - 1 + 1 = f by omega, hsum_f_eq g, hsum_f_eq κ]⟩
  let l : ℕ := Nat.find hex_l
  have hk'_lt_l : k' < l := (Nat.find_spec hex_l).1
  have hl_lt : l < f := (Nat.find_spec hex_l).2.1
  have hl_eq :
      ∑ i ∈ Finset.range (l + 1), padPartAtCoeff g i =
        ∑ i ∈ Finset.range (l + 1), padPartAtCoeff κ i := (Nat.find_spec hex_l).2.2
  have hl_min : ∀ m < l, ¬ P_l m := fun m hm ↦ Nat.find_min hex_l hm
  have hmid_lt : ∀ m, k' ≤ m → m < l →
      ∑ i ∈ Finset.range (m + 1), padPartAtCoeff g i <
        ∑ i ∈ Finset.range (m + 1), padPartAtCoeff κ i := by
    intro m hkm hml
    rcases eq_or_lt_of_le hkm with rfl | hk'm
    · exact hk'_strict
    · have hle := dominates_prefix_sum_padPartAt hdom (m + 1)
      by_contra hge
      exact hl_min m hml ⟨hk'm, by omega, by omega⟩
  have hpad_mk : ∀ (ξ : f.Partition) (r : ℕ) (hr : r < f),
      padParts f ξ ⟨r, hr⟩ = padPartAtCoeff ξ r := fun ξ r hr ↦ padParts_apply f ξ ⟨r, hr⟩
  have hgk'_lt_κ : padParts f g ⟨k', hk'_lt⟩ < padParts f κ ⟨k', hk'_lt⟩ := by
    rw [hpad_mk, hpad_mk]
    cases hk0 : k' with
    | zero => simpa [hk0] using hk'_strict
    | succ m =>
      have hm_not : ¬ P_k m := hk'_min m (by omega)
      have hm_ge : ∑ i ∈ Finset.range (m + 1), padPartAtCoeff κ i ≤
          ∑ i ∈ Finset.range (m + 1), padPartAtCoeff g i := by
        dsimp only [P_k] at hm_not; omega
      have heq := le_antisymm hm_ge (dominates_prefix_sum_padPartAt hdom (m + 1))
      have hlt := hk'_strict
      rw [hk0, Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1), heq] at hlt
      omega
  have hκl_lt_gl : padParts f κ ⟨l, hl_lt⟩ < padParts f g ⟨l, hl_lt⟩ := by
    rw [hpad_mk, hpad_mk]
    have hlt := hmid_lt (l - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hlt
    have heq := hl_eq
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    omega
  have hgk'_lt_prev : ∀ h_pos : 0 < k',
      padParts f g ⟨k', hk'_lt⟩ < padParts f g ⟨k' - 1, by omega⟩ := by
    intro hk_pos
    have hκ_anti := padParts_antitone f κ (Fin.mk_le_mk.mpr (Nat.sub_le k' 1) :
      (⟨k' - 1, by omega⟩ : Fin f) ≤ ⟨k', hk'_lt⟩)
    have hprev_eq : padParts f g ⟨k' - 1, by omega⟩ = padParts f κ ⟨k' - 1, by omega⟩ := by
      rw [hpad_mk, hpad_mk]
      have hm1_not : ¬ P_k (k' - 1) := hk'_min (k' - 1) (by omega)
      have hm1_ge : ∑ i ∈ Finset.range (k' - 1 + 1), padPartAtCoeff κ i ≤
          ∑ i ∈ Finset.range (k' - 1 + 1), padPartAtCoeff g i := by
        dsimp only [P_k] at hm1_not; omega
      have heq1 := le_antisymm hm1_ge (dominates_prefix_sum_padPartAt hdom (k' - 1 + 1))
      cases hk1 : k' - 1 with
      | zero => simpa [hk1] using heq1.symm
      | succ m =>
        have hm_not : ¬ P_k m := hk'_min m (by omega)
        have hm_ge : ∑ i ∈ Finset.range (m + 1), padPartAtCoeff κ i ≤
            ∑ i ∈ Finset.range (m + 1), padPartAtCoeff g i := by
          dsimp only [P_k] at hm_not; omega
        have heq0 := le_antisymm hm_ge (dominates_prefix_sum_padPartAt hdom (m + 1))
        rw [hk1, Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1),
          heq0] at heq1
        omega
    omega
  have hgl_gt_next : ∀ hl_lt_pred : l + 1 < f,
      padParts f g ⟨l + 1, hl_lt_pred⟩ < padParts f g ⟨l, hl_lt⟩ := by
    intro hl1
    have hκ_anti := padParts_antitone f κ (Fin.mk_le_mk.mpr (Nat.le_succ l) :
      (⟨l, hl_lt⟩ : Fin f) ≤ ⟨l + 1, hl1⟩)
    have hκl_lt_gl' : padPartAtCoeff κ l < padPartAtCoeff g l := by
      simpa only [hpad_mk] using hκl_lt_gl
    rw [hpad_mk, hpad_mk] at hκ_anti ⊢
    have hle := dominates_prefix_sum_padPartAt hdom (l + 1 + 1)
    rw [Finset.sum_range_succ (n := l + 1), Finset.sum_range_succ (n := l + 1), hl_eq] at hle
    omega
  have hgl_pos : 1 ≤ padParts f g ⟨l, hl_lt⟩ := by omega
  let s : Fin f → ℕ := fun i ↦
    if i.1 = k' then padParts f g i + 1
    else if i.1 = l then padParts f g i - 1
    else padParts f g i
  have hs_anti : Antitone s := by
    intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hg_ij := padParts_antitone f g hij
      have h_prev_bound : j.1 = k' → padParts f g j + 1 ≤ padParts f g i := fun hjk ↦ by
        have hk_pos : 0 < k' := by omega
        have hle1 : padParts f g ⟨k' - 1, by omega⟩ ≤ padParts f g i :=
          padParts_antitone f g (Fin.mk_le_mk.mpr (by omega) : i ≤ ⟨k' - 1, by omega⟩)
        have hlt2 : padParts f g j < padParts f g ⟨k' - 1, by omega⟩ := by
          convert hgk'_lt_prev hk_pos using 1; congr 1; exact Fin.ext hjk
        omega
      have h_next_bound : i.1 = l → padParts f g j ≤ padParts f g i - 1 := fun hil ↦ by
        have hl1 : l + 1 < f := by omega
        have hle1 : padParts f g j ≤ padParts f g ⟨l + 1, hl1⟩ :=
          padParts_antitone f g (Fin.mk_le_mk.mpr (by omega) : ⟨l + 1, hl1⟩ ≤ j)
        have hlt2 : padParts f g ⟨l + 1, hl1⟩ < padParts f g i := by
          convert hgl_gt_next hl1 using 1; congr 1; exact Fin.ext hil
        omega
      dsimp only [s]; split_ifs <;> omega
  let ik : Fin f := ⟨k', hk'_lt⟩
  let il : Fin f := ⟨l, hl_lt⟩
  have hsplit_sum : ∀ fn : Fin f → ℕ, ∑ i : Fin f, fn i =
      fn ik + fn il + ∑ i ∈ (Finset.univ.erase ik).erase il, fn i := fun fn ↦ by
    rw [← Finset.add_sum_erase Finset.univ fn (Finset.mem_univ ik),
      ← Finset.add_sum_erase (Finset.univ.erase ik) fn
        (Finset.mem_erase.mpr ⟨by simp [ik, il, Fin.ext_iff]; omega, Finset.mem_univ il⟩)]; ring
  have hs_ik : s ik = padParts f g ik + 1 := by simp [s, ik]
  have hs_il : s il = padParts f g il - 1 := by simp [s, il, show l ≠ k' by omega]
  have hs_sum : ∑ i : Fin f, s i = f := by
    have h1 := hsplit_sum s
    have h2 : padParts f g ik + padParts f g il +
        ∑ i ∈ (Finset.univ.erase ik).erase il, padParts f g i = f :=
      (hsplit_sum (padParts f g)).symm.trans (sum_padParts_eq f g g.card_parts_le)
    have hrest : ∑ i ∈ (Finset.univ.erase ik).erase il, s i =
        ∑ i ∈ (Finset.univ.erase ik).erase il, padParts f g i :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [s, show i.1 ≠ l from fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h),
          show i.1 ≠ k' from fun h ↦
            (Finset.ne_of_mem_erase (Finset.mem_erase.mp hi).2) (Fin.ext h)]
    have hgl_pos' : 1 ≤ padParts f g il := hgl_pos
    rw [hs_ik, hs_il, hrest] at h1
    omega
  let h : f.Partition := partOfAntitone s hs_sum
  have hpad_h : ∀ i : Fin f, padParts f h i = s i := padParts_partOfAntitone hs_anti hs_sum
  have hsum_h : ∀ r ≤ f, ∑ i ∈ Finset.range r, padPartAtCoeff h i =
      (∑ i ∈ Finset.range r, padPartAtCoeff g i) + (if k' < r ∧ r ≤ l then 1 else 0) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
      have hhr : padPartAtCoeff h r = s ⟨r, hr⟩ := by rw [← hpad_mk h r hr, hpad_h]
      rw [hhr]
      have hgr : padParts f g ⟨r, hr⟩ = padPartAtCoeff g r := hpad_mk g r hr
      have hgl_pos_at : 1 ≤ padPartAtCoeff g l := by simpa only [hpad_mk] using hgl_pos
      dsimp only [s]; rw [hgr]
      by_cases hrk : r = k'
      · subst hrk; split_ifs <;> omega
      · by_cases hrl : r = l
        · subst hrl; split_ifs <;> omega
        · split_ifs <;> omega
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [Nat.Partition.dominates_iff]; intro m
    rw [← sum_range_getD_sort_eq_sum_take h m, ← sum_range_getD_sort_eq_sum_take κ m]
    change ∑ i ∈ Finset.range m, padPartAtCoeff h i ≤
      ∑ i ∈ Finset.range m, padPartAtCoeff κ i
    have hmin : ∀ ξ : f.Partition, ∑ i ∈ Finset.range m, padPartAtCoeff ξ i =
        ∑ i ∈ Finset.range (min m f), padPartAtCoeff ξ i := fun ξ ↦ by
      rcases le_or_gt m f with hmf | hmf
      · rw [min_eq_left hmf]
      · rw [min_eq_right hmf.le]
        dsimp only [padPartAtCoeff]
        rw [sum_range_getD_sort_eq_sum_take, sum_range_getD_sort_eq_sum_take]
        have hlen : (ξ.parts.sort (· ≥ ·)).length ≤ f := by
          rw [Multiset.length_sort]; exact ξ.card_parts_le
        rw [List.take_of_length_le hlen, List.take_of_length_le (by omega)]
    rw [hmin h, hmin κ, hsum_h (min m f) (min_le_right m f)]; split_ifs with hcond
    · have hlt := hmid_lt (min m f - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ min m f)] at hlt; omega
    · exact dominates_prefix_sum_padPartAt hdom (min m f)
  · let M_rest : Multiset ℕ := ((Finset.univ.erase ik).erase il).val.map (padParts f g)
    have hsplit_ms : ∀ fn : Fin f → ℕ, (Finset.univ.val.map fn) =
        fn ik ::ₘ fn il ::ₘ ((Finset.univ.erase ik).erase il).val.map fn := fun fn ↦ by
      have huniv : (Finset.univ : Finset (Fin f)) =
          insert ik (insert il ((Finset.univ.erase ik).erase il)) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
      conv_lhs => rw [huniv]
      rw [Finset.insert_val_of_notMem (by simp [ik, il, Fin.ext_iff]; omega),
        Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons, Multiset.map_cons]
    have hms_rest : Multiset.map s ((Finset.univ.erase ik).erase il).val = M_rest :=
      Multiset.map_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_val.mp hx
        have hxl : x.1 ≠ l := fun h1 ↦ (Finset.ne_of_mem_erase hx') (Fin.ext h1)
        have hxk : x.1 ≠ k' := fun h1 ↦
          (Finset.ne_of_mem_erase (Finset.mem_erase.mp hx').2) (Fin.ext h1)
        simp [s, hxk, hxl]
    have hs_mult : ((padParts f g ik + 1) ::ₘ (padParts f g il - 1) ::ₘ M_rest).sum = f := by
      have hs := hs_sum
      rw [Finset.sum_eq_multiset_sum (M := ℕ), hsplit_ms s, hms_rest, hs_ik, hs_il] at hs
      exact hs
    have hg_mult : (padParts f g ik ::ₘ padParts f g il ::ₘ M_rest).sum = f := by
      have hs := sum_padParts_eq f g g.card_parts_le
      rw [Finset.sum_eq_multiset_sum (M := ℕ), hsplit_ms] at hs; exact hs
    have hg_eq : g = partOfAntitone (padParts f g) (sum_padParts_eq f g g.card_parts_le) :=
      partition_eq_of_padParts_eq fun i ↦
        (padParts_partOfAntitone (padParts_antitone f g)
          (sum_padParts_eq f g g.card_parts_le) i).symm
    have hh_of : h = Nat.Partition.ofSums f
        ((padParts f g ik + 1) ::ₘ (padParts f g il - 1) ::ₘ M_rest) hs_mult := by
      refine Nat.Partition.ext ?_; simp only [h, partOfAntitone, Nat.Partition.ofSums]
      rw [hsplit_ms s, hms_rest, hs_ik, hs_il]
    have hg_of : g = Nat.Partition.ofSums f
        (padParts f g ik ::ₘ padParts f g il ::ₘ M_rest) hg_mult := by
      refine Nat.Partition.ext ?_
      conv_lhs => rw [hg_eq]
      simp only [partOfAntitone, Nat.Partition.ofSums]
      rw [hsplit_ms]
    have hgl_pos' : 1 ≤ padParts f g il := hgl_pos
    have hg_kl : padParts f g il ≤ padParts f g ik :=
      padParts_antitone f g (Fin.mk_le_mk.mpr (by omega) : ik ≤ il)
    have htr := strictlyDominates_transfer M_rest (p := padParts f g ik + 1)
      (q := padParts f g il - 1) (t := 1) (by omega) le_rfl (by omega) hs_mult
      (by rw [show (padParts f g ik + 1) - 1 = padParts f g ik by omega,
        show (padParts f g il - 1) + 1 = padParts f g il by omega]; exact hg_mult)
    rw [← hh_of] at htr; convert htr using 1
    refine Nat.Partition.ext ?_
    conv_lhs => rw [hg_of]
    simp only [Nat.Partition.ofSums]
    rw [show padParts f g ik + 1 - 1 = padParts f g ik by omega,
      show padParts f g il - 1 + 1 = padParts f g il by omega]
  · rw [laplaceBeltramiUpperCoeff_def]; refine mul_pos (by positivity) ?_
    let a0 : Fin f →₀ ℕ := TauCeti.partWeight (Fin f) h
    let ik_f : Fin f := (finEquivFinCoeff f).symm ik
    let il_f : Fin f := (finEquivFinCoeff f).symm il
    have ha0_eq : ∀ r : Fin f, a0 r = s (finEquivFinCoeff f r) := fun r ↦ by
      rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition,
        ← hpad_h (finEquivFinCoeff f r), padParts_apply]
      rfl
    have hgl_pos' : 1 ≤ padParts f g il := hgl_pos
    have hg_kl : padParts f g il ≤ padParts f g ik :=
      padParts_antitone f g (Fin.mk_le_mk.mpr (by omega) : ik ≤ il)
    have ha0_ik : a0 ik_f = padParts f g ik + 1 := by
      rw [ha0_eq ik_f]; simp [ik_f, s, ik]
    have ha0_il : a0 il_f = padParts f g il - 1 := by
      rw [ha0_eq il_f]; simp [il_f, s, il, show l ≠ k' by omega]
    have hh_card : h.parts.card ≤ Fintype.card (Fin f) :=
      (Fintype.card_fin f).symm ▸ h.card_parts_le
    have ha0_supp : a0 ∈ (MvPolynomial.msymm (Fin f) ℝ h).support := by
      rw [MvPolynomial.mem_support_iff]
      have hdeg := TauCeti.degree_partWeight h hh_card
      rw [TauCeti.coeff_msymm (σ := Fin f) ℝ h hdeg, ite_eq_left_iff.mpr fun hne ↦ absurd
        (TauCeti.weightPartition_partWeight h hdeg) hne]
      exact one_ne_zero
    have ha0_lt : a0 il_f < a0 ik_f := by omega
    have htr_eq : transferExp a0 ik_f il_f 1 = TauCeti.partWeight (Fin f) g := by
      ext r
      have hg_eq : TauCeti.partWeight (Fin f) g r = padParts f g (finEquivFinCoeff f r) := by
        rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition, padParts_apply]; rfl
      rw [hg_eq]
      by_cases hrl : r = il_f
      · subst hrl
        rw [transferExp_apply_same_right, ha0_il]
        have hfin : finEquivFinCoeff f il_f = il := Equiv.apply_symm_apply _ _
        rw [hfin]; omega
      · by_cases hrk : r = ik_f
        · subst hrk
          rw [transferExp_apply_same_left a0 hrl, ha0_ik]
          have hfin : finEquivFinCoeff f ik_f = ik := Equiv.apply_symm_apply _ _
          rw [hfin]; omega
        · rw [transferExp_apply_of_ne a0 hrk hrl, ha0_eq r]
          have hne_k : (finEquivFinCoeff f r).1 ≠ k' := fun h1 ↦
            hrk ((finEquivFinCoeff f).injective (Fin.ext (h1.trans (by simp [ik_f, ik]))))
          have hne_l : (finEquivFinCoeff f r).1 ≠ l := fun h1 ↦
            hrl ((finEquivFinCoeff f).injective (Fin.ext (h1.trans (by simp [il_f, il]))))
          simp [s, hne_k, hne_l]
    have hnonneg : ∀ (i j : Fin f) (a : Fin f →₀ ℕ) (t : ℕ),
        0 ≤ if transferExp a i j t = TauCeti.partWeight (Fin f) g then
          ((a i - a j : ℕ) : ℝ) else 0 :=
      fun _ _ _ _ ↦ by split_ifs <;> positivity
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t _ ↦ hnonneg i j a t)
      (Finset.mem_univ ik_f))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun t _ ↦ hnonneg ik_f j a t)
      (Finset.mem_univ il_f))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ ↦
      Finset.sum_nonneg fun t _ ↦ hnonneg ik_f il_f a t)
      (Finset.mem_filter.mpr ⟨ha0_supp, ha0_lt⟩))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun t _ ↦ hnonneg ik_f il_f a0 t)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd htr_eq hne]; exact Nat.cast_pos.mpr (by omega)

/-- Strict positivity `0 < monicZonalCoeff κ g` for every `κ ⊵ g`. -/
theorem monicZonalCoeff_pos_of_dominates {f : ℕ} {κ g : f.Partition} (hdom : κ.Dominates g) :
    0 < monicZonalCoeff κ g := by
  have hmain : ∀ (d : ℕ) (g : f.Partition), domDist κ g = d → κ.Dominates g →
      0 < monicZonalCoeff κ g := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hd hdom_g; rcases eq_or_ne g κ with rfl | hne
      · simp
      · have hstrict := Nat.Partition.strictlyDominates_iff.mpr ⟨hdom_g, Ne.symm hne⟩
        rw [monicZonalCoeff_of_strictlyDominates hstrict]
        refine div_pos ?_ (partQuadSum_sub_add_partWeightedSum_sub_pos hstrict)
        obtain ⟨h₀, hκh₀, hh₀g, hpos_c⟩ := exists_covering_step_of_strictlyDominates hstrict
        have hmem : h₀ ∈ Finset.univ.filter
            (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, hκh₀, hh₀g⟩
        have hterm : 0 < monicZonalCoeff κ h₀ * laplaceBeltramiUpperCoeff h₀ g :=
          mul_pos
            (ih (domDist κ h₀) (hd ▸ domDist_lt_of_strictlyDominates hκh₀ hh₀g) h₀ rfl hκh₀)
            hpos_c
        refine lt_of_lt_of_le hterm (Finset.single_le_sum
          (f := fun h' : f.Partition ↦ monicZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g)
          (fun h' hh' ↦ ?_) hmem)
        have hh'_spec := Finset.mem_filter.mp hh'
        exact mul_nonneg (ih (domDist κ h')
          (hd ▸ domDist_lt_of_strictlyDominates hh'_spec.2.1 hh'_spec.2.2) h' rfl
          hh'_spec.2.1).le (laplaceBeltramiUpperCoeff_nonneg h' g)
  exact hmain (domDist κ g) g rfl hdom

/-- James's recursive zonal polynomial coefficients `b_{κ;g}` normalized by `b_{κ; 1^f} = f!`. -/
noncomputable def jamesZonalCoeff {f : ℕ} (κ g : f.Partition) : ℝ :=
  ((f.factorial : ℝ) / monicZonalCoeff κ (TauCeti.Nat.Partition.ones f)) * monicZonalCoeff κ g

theorem jamesZonalCoeff_def {f : ℕ} (κ g : f.Partition) :
    jamesZonalCoeff κ g =
      ((f.factorial : ℝ) / monicZonalCoeff κ (TauCeti.Nat.Partition.ones f)) *
        monicZonalCoeff κ g := by rfl

/-- **Bottom normalization `b_{κ; 1^f} = f!`**. -/
@[simp]
theorem jamesZonalCoeff_bottom {f : ℕ} (κ : f.Partition) :
    jamesZonalCoeff κ (TauCeti.Nat.Partition.ones f) = (f.factorial : ℝ) := by
  dsimp only [jamesZonalCoeff]
  exact div_mul_cancel₀ _ (monicZonalCoeff_pos_of_dominates (dominates_bottomPartition κ)).ne'

theorem jamesZonalCoeff_eq_zero_of_not_dominates {f : ℕ} {κ g : f.Partition}
    (h : ¬ κ.Dominates g) : jamesZonalCoeff κ g = 0 := by
  simp [jamesZonalCoeff, monicZonalCoeff_eq_zero_of_not_dominates h]

theorem jamesZonalCoeff_pos_of_dominates {f : ℕ} {κ g : f.Partition} (hdom : κ.Dominates g) :
    0 < jamesZonalCoeff κ g := by
  dsimp only [jamesZonalCoeff]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos f))
    (monicZonalCoeff_pos_of_dominates (dominates_bottomPartition κ)))
    (monicZonalCoeff_pos_of_dominates hdom)

/-- **James's explicit recursion**: for every `κ ⊳ g`,
`b_{κ;g} = (∑_{κ ⊵ h ⊳ g} b_{κ;h} * (1/2) C_{h,g}) / (A_κ - A_g + B_g - B_κ)`. -/
theorem jamesZonalCoeff_of_strictlyDominates {f : ℕ} {κ g : f.Partition}
    (h : κ.StrictlyDominates g) :
    jamesZonalCoeff κ g =
      (∑ h' ∈ Finset.univ.filter (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
        jamesZonalCoeff κ h' * laplaceBeltramiUpperCoeff h' g) /
      ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
        (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ)) := by
  dsimp only [jamesZonalCoeff]
  rw [monicZonalCoeff_of_strictlyDominates h, mul_div_assoc', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun h' _ ↦ by ring

/-- **Uniqueness of James's zonal recursion**: any coefficient family `c : f.Partition → ℝ`
supported on `{g | κ.Dominates g}`, satisfying James's recursion for `κ.StrictlyDominates g`, and
normalized by `c (TauCeti.Nat.Partition.ones f) = f!` coincides identically with
`jamesZonalCoeff κ`. -/
theorem jamesZonalCoeff_unique {f : ℕ} (κ : f.Partition) (c : f.Partition → ℝ)
    (hsupp : ∀ g : f.Partition, ¬ κ.Dominates g → c g = 0)
    (hrec : ∀ g : f.Partition, κ.StrictlyDominates g →
      c g =
        (∑ h' ∈ Finset.univ.filter
            (fun h' : f.Partition ↦ κ.Dominates h' ∧ h'.StrictlyDominates g),
          c h' * laplaceBeltramiUpperCoeff h' g) /
        ((partQuadSum κ : ℝ) - (partQuadSum g : ℝ) +
          (partWeightedSum g : ℝ) - (partWeightedSum κ : ℝ)))
    (hbot : c (TauCeti.Nat.Partition.ones f) = (f.factorial : ℝ)) :
    ∀ g : f.Partition, c g = jamesZonalCoeff κ g := by
  have hratio : ∀ (d : ℕ) (g : f.Partition), domDist κ g = d → κ.Dominates g →
      c g = c κ * monicZonalCoeff κ g := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hd hdom; rcases eq_or_ne g κ with rfl | hne
      · simp
      · have hstrict := Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, Ne.symm hne⟩
        rw [hrec g hstrict, monicZonalCoeff_of_strictlyDominates hstrict, mul_div_assoc',
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun h' hh' ↦ ?_
        have hh'_spec := Finset.mem_filter.mp hh'
        rw [ih (domDist κ h') (hd ▸ domDist_lt_of_strictlyDominates hh'_spec.2.1 hh'_spec.2.2)
          h' rfl hh'_spec.2.1]; ring
  have hcκ : c κ = (f.factorial : ℝ) / monicZonalCoeff κ (TauCeti.Nat.Partition.ones f) := by
    have hb := hratio (domDist κ (TauCeti.Nat.Partition.ones f))
      (TauCeti.Nat.Partition.ones f) rfl (dominates_bottomPartition κ)
    rw [hbot] at hb
    exact (eq_div_iff
      (monicZonalCoeff_pos_of_dominates (dominates_bottomPartition κ)).ne').mpr hb.symm
  intro g; by_cases hdom : κ.Dominates g
  · rw [hratio (domDist κ g) g rfl hdom, hcκ]; rfl
  · rw [hsupp g hdom, jamesZonalCoeff_eq_zero_of_not_dominates hdom]

end ZonalCoefficients

end Papers.arxiv_2410_13558
