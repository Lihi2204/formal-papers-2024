module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.BurgeTranspose
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import Papers.arxiv_2406_12610.ModifiedAscent

/-!
# Difference Fishburn Permutations and the Burge Transpose

This module formalizes Section 7 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan,
*Modified difference ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 2343–2910), under standard Lean axioms.

## Main declarations

- `subpermLe`, `IsDActive`, `dActiveSet`, `ascentBottomValues`, `IsDFishburn`,
  `ContainsDFishburnPattern`, `isDFishburn_iff_avoidsDFishburnPattern`: restriction $\pi^{(k)}$,
  $d$-active elements, ascent bottoms, $\mathcal{F}_d$, $\mathfrak{f}_d$, and Prop. 7.1.
- `IsDFishburnActiveSite`, `dActiveSiteList`, `fishburnInsertion`, `isDFishburn_insertMax_iff`:
  $d$-active sites, $\Phi_d$, and Zang–Zhou Lemma 2.5.
- `burgeTranspose_injective_modDAscentSeq`, `imgDFishburn`, `imgDFishburnEquiv`, `imgd_treelike`:
  Prop. `t-inj`, $\mathcal{A}_{d, n} \simeq \mathrm{img}_{d, n}$, and tree-like $\mathrm{img}_d$.
- `IsImgActiveSite`, `imgActiveSiteList`, `IsSortRunBoundary`, `sites_sortalh_a`/`b`/`c`,
  `act_sites_pos`, `actsites_imgd_before`/`after`, `act_iff`,
  `fishburnInsertion_eq_burgeTranspose_dHat`, `dAscentEquivDFishburn`: $\mathrm{img}_d$-active
  sites, $\mathrm{img}_{d, n} = \mathcal{F}_{d, n}$, and $\Phi_d = T \circ \hat{\phantom{a}}_d$.

## Source correspondence (`mda.tex`, Section 7, lines 2343–2910)

- `2350–2399`: `subpermLe`, `IsDActive`, `dActiveSet`, `dActiveSet_641523_two`,
  `ascentBottomValues`, `IsDFishburn`.
- `2426–2476`: `ContainsDFishburnPattern`, `isDFishburn_iff_avoidsDFishburnPattern`,
  `IsDFishburnActiveSite`, `dActiveSiteList`, `fishburnInsertion`.
- `2558–2624`: `burgeTranspose_injective_modDAscentSeq` (`t-inj`), `imgDFishburn`,
  `imgDFishburnEquiv` (`burget_bij`), `burgeTranspose_dHat_snoc`, `imgd_treelike`.
- `2685–2768`: `IsImgActiveSite`, `IsSortRunBoundary`, `sites_sortalh_a`/`b`/`c`, `act_sites_pos`,
  `actsites_imgd_common_lt`/`gt`, `actsites_imgd_before`/`after`.
- `2805–2894`: `isDFishburn_insertMax_iff` (`lemmaZZ`), `act_iff`, `imgDFishburn_eq_isDFishburn`,
  `isDFishburnActiveSite_iff_isImgActiveSite`, `fishburnInsertion_eq_burgeTranspose_dHat`
  (`dfish_thm`), `dAscentEquivDFishburn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Subpermutations $\pi^{(k)}$ and `insertMax` / `deleteMax` helpers -/

private def castPerm {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  Equiv.permCongr (Fin.castOrderIso h).toEquiv π

private theorem castPerm_rfl {a : ℕ} (h : a = a) (π : Equiv.Perm (Fin a)) :
    castPerm h π = π := Equiv.ext fun _ ↦ rfl

private theorem succAbove_lt_iff {m : ℕ} (j : Fin (m + 1)) (x : Fin m) :
    j.succAbove x < j ↔ x.castSucc < j := by
  by_cases h : x.castSucc < j; · simp [Fin.succAbove_of_castSucc_lt, h]
  rw [Fin.succAbove_of_le_castSucc j x (not_lt.mp h)]
  have : j.val ≤ x.val := not_lt.mp h; exact iff_of_false (by simp [Fin.lt_def]; omega) h

private theorem lt_succAbove_iff {m : ℕ} (j : Fin (m + 1)) (x : Fin m) :
    j < j.succAbove x ↔ j ≤ x.castSucc := by
  by_cases h : x.castSucc < j; · simp [Fin.succAbove_of_castSucc_lt, h, h.not_gt, h.not_ge]
  rw [Fin.succAbove_of_le_castSucc j x (not_lt.mp h)]
  have : j.val ≤ x.val := not_lt.mp h; exact iff_of_true (by simp [Fin.lt_def]; omega) this

/-- Restriction $\pi^{(k)}$ of `π : Equiv.Perm (Fin n)` to the first `k` values `{0, …, k - 1}`
in order of appearance, obtained by iteratively deleting the maximum entry. -/
def subpermLe : ∀ {n : ℕ}, Equiv.Perm (Fin n) → (k : ℕ) → k ≤ n → Equiv.Perm (Fin k)
  | 0, π, _, hk => castPerm (Nat.eq_zero_of_le_zero hk).symm π
  | m + 1, π, k, hk =>
    if hlt : k ≤ m then subpermLe (Equiv.Perm.deleteMax π) k hlt
    else castPerm (Nat.le_antisymm hk (Nat.lt_of_not_ge hlt)).symm π

@[simp] theorem subpermLe_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    subpermLe π n le_rfl = π := by rcases n with _ | m <;> simp [subpermLe, castPerm_rfl]

theorem subpermLe_deleteMax {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) {k : ℕ} (hk : k ≤ m) :
    subpermLe π k (Nat.le_succ_of_le hk) = subpermLe (Equiv.Perm.deleteMax π) k hk := by
  simp [subpermLe, hk]

@[simp] theorem subpermLe_insertMax {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1))
    {k : ℕ} (hk : k ≤ m) :
    subpermLe (Equiv.Perm.insertMax ρ j) k (Nat.le_succ_of_le hk) = subpermLe ρ k hk := by
  rw [subpermLe_deleteMax, Equiv.Perm.deleteMax_insertMax]

/-- Relative position order in `subpermLe π k hk` matches relative position order in `π`. -/
theorem subpermLe_symm_lt_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n)
    {a b : Fin k} :
    (subpermLe π k hk).symm a < (subpermLe π k hk).symm b ↔
      π.symm (Fin.castLE hk a) < π.symm (Fin.castLE hk b) := by
  induction n generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le a.isLt hk))
  | succ m ih =>
    by_cases hlt : k ≤ m
    · rw [subpermLe_deleteMax π hlt, ih (Equiv.Perm.deleteMax π) hlt]
      conv_rhs => rw [← Equiv.Perm.insertMax_deleteMax π]
      rw [show Fin.castLE hk a = (Fin.castLE hlt a).castSucc from rfl,
        show Fin.castLE hk b = (Fin.castLE hlt b).castSucc from rfl,
        Equiv.Perm.insertMax_symm_castSucc, Equiv.Perm.insertMax_symm_castSucc,
        Fin.succAbove_lt_succAbove_iff]
    · have hkm : k = m + 1 := Nat.le_antisymm hk (Nat.lt_of_not_ge hlt)
      subst hkm; rw [subpermLe_self]; rfl

/-- Example from Section 7: for $\pi = 641523$, $\pi^{(4)} = 4123$. -/
theorem subpermLe_641523_four :
    subpermLe (⟨![5, 3, 0, 4, 1, 2], ![2, 4, 5, 1, 3, 0], by decide, by decide⟩ :
        Equiv.Perm (Fin 6)) 4 (by decide) =
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ := by decide

/-! ### $d$-active elements, ascent bottoms, $\mathcal{F}_d$, and the $d$-Fishburn pattern -/

/-- Auxiliary Boolean prefix evaluator for `IsDActive`, returning `[active 0, ..., active (k-1)]`
by structural recursion on `k`. -/
def isDActivePrefix (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let acc := isDActivePrefix d π k
    let b : Bool :=
      if hk : k < n then
        match k with
        | 0 => true
        | r + 1 =>
          let v : Fin n := ⟨r + 1, hk⟩
          let u : Fin n := ⟨r, Nat.lt_of_succ_lt hk⟩
          !(decide (π.symm v < π.symm u) &&
            decide (d ≤ ((Finset.univ : Finset (Fin r)).filter fun x ↦
              let x' : Fin n := ⟨x.val, x.isLt.trans (Nat.lt_of_succ_lt hk)⟩
              π.symm v < π.symm x' ∧ π.symm x' < π.symm u ∧
                acc.getD x.val false = true).card))
      else false
    acc ++ [b]

private theorem length_isDActivePrefix (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (isDActivePrefix d π k).length = k := by induction k <;> simp [isDActivePrefix, *]

private theorem getD_isDActivePrefix_eq (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) {x k : ℕ}
    (hx : x < k) :
    (isDActivePrefix d π k).getD x false = (isDActivePrefix d π (x + 1)).getD x false := by
  induction k with
  | zero => exact absurd hx (Nat.not_lt_zero x)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl; swap; { rfl }
    rw [isDActivePrefix, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [length_isDActivePrefix]; exact hlt)]
    exact ih hlt

private theorem getD_isDActivePrefix_self_zero (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n))
    (h0 : 0 < n) : (isDActivePrefix d π 1).getD 0 false = true := by
  (conv_lhs => rw [isDActivePrefix]); split_ifs; rfl

private theorem getD_isDActivePrefix_self_succ (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) {r : ℕ}
    (hk : r + 1 < n) :
    (isDActivePrefix d π (r + 2)).getD (r + 1) false =
      !(decide (π.symm ⟨r + 1, hk⟩ < π.symm ⟨r, Nat.lt_of_succ_lt hk⟩) &&
        decide (d ≤ ((Finset.univ : Finset (Fin r)).filter fun x ↦
          let x' : Fin n := ⟨x.val, x.isLt.trans (Nat.lt_of_succ_lt hk)⟩
          π.symm ⟨r + 1, hk⟩ < π.symm x' ∧ π.symm x' < π.symm ⟨r, Nat.lt_of_succ_lt hk⟩ ∧
            (isDActivePrefix d π (r + 1)).getD x.val false = true).card)) := by
  (conv_lhs => rw [isDActivePrefix]); split_ifs
  simp [List.getD_eq_getElem?_getD, length_isDActivePrefix]

/-- Recursive `Prop` definition of $d$-activity indexed by `k < n` (`mda.tex:2352-2359`). -/
def isDActiveVal (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : (k : ℕ) → k < n → Prop
  | 0, _ => True
  | k + 1, hk =>
    let v : Fin n := ⟨k + 1, hk⟩
    let u : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    ¬ (π.symm v < π.symm u ∧
        ∃ S : Finset (Fin n), S.card = d ∧ ∀ x ∈ S, ∃ hx : x.val < k,
          π.symm v < π.symm x ∧ π.symm x < π.symm u ∧
            isDActiveVal d π x.val (hx.trans (Nat.lt_of_succ_lt hk)))
termination_by k => k
decreasing_by exact Nat.lt_succ_of_lt hx

/-- Equivalence between `isDActiveVal` and the computable Boolean prefix evaluator
`isDActivePrefix`. -/
theorem isDActiveVal_iff_isDActivePrefix (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k < n),
      isDActiveVal d π k hk ↔ (isDActivePrefix d π (k + 1)).getD k false = true := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rcases k with _ | k
    · rw [getD_isDActivePrefix_self_zero d π hk, isDActiveVal]; exact iff_of_true trivial rfl
    · rw [getD_isDActivePrefix_self_succ d π hk, isDActiveVal]
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
      let v : Fin n := ⟨k + 1, hk⟩; let u : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let F : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter fun x ↦
        let x' : Fin n := ⟨x.val, x.isLt.trans (Nat.lt_of_succ_lt hk)⟩
        π.symm v < π.symm x' ∧ π.symm x' < π.symm u ∧
          (isDActivePrefix d π (k + 1)).getD x.val false = true
      let T : Finset (Fin n) := F.image fun x ↦ ⟨x.val, x.isLt.trans (Nat.lt_of_succ_lt hk)⟩
      have hT_mem : ∀ x : Fin n, x ∈ T ↔ ∃ hx : x.val < k, π.symm v < π.symm x ∧
          π.symm x < π.symm u ∧ isDActiveVal d π x.val (hx.trans (Nat.lt_of_succ_lt hk)) := by
        intro x; simp only [T, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun ⟨hxk, h1, h2, hv⟩ ↦ ?_⟩
        · rintro ⟨y, ⟨h1, h2, hb⟩, rfl⟩
          rw [getD_isDActivePrefix_eq d π (Nat.lt_succ_of_lt y.isLt)] at hb
          exact ⟨y.isLt, h1, h2, (ih y.val (Nat.lt_succ_of_lt y.isLt) _).mpr hb⟩
        · have hb := (ih x.val (Nat.lt_succ_of_lt hxk) _).mp hv
          rw [← getD_isDActivePrefix_eq d π (Nat.lt_succ_of_lt hxk)] at hb
          exact ⟨⟨x.val, hxk⟩, ⟨h1, h2, hb⟩, Fin.ext rfl⟩
      have hT_card : T.card = F.card :=
        Finset.card_image_of_injective F fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      change (π.symm v < π.symm u → _) ↔ ¬ π.symm v < π.symm u ∨ ¬ d ≤ F.card
      refine ⟨fun h ↦ by_cases (fun hvu : π.symm v < π.symm u ↦ Or.inr fun hle ↦ ?_) Or.inl,
        fun h hvu ⟨S, hSc, hS⟩ ↦ (hT_card ▸ h.elim (fun hc ↦ absurd hvu hc) id)
          (hSc ▸ Finset.card_le_card fun x hx ↦ (hT_mem x).mpr (hS x hx))⟩
      rcases Finset.exists_subset_card_eq (hT_card.symm ▸ hle) with ⟨S, hST, hSc⟩
      exact h hvu ⟨S, hSc, fun x hx ↦ (hT_mem x).mp (hST hx)⟩

/-- Value `v : Fin n` is $d$-active in `π : Equiv.Perm (Fin n)` (`mda.tex:2352-2359`):
`v = 0` (1-indexed `1`) is always active; for `v > 0` (1-indexed `k ≥ 2`), `v` is $d$-inactive
iff `v` appears to the left of `v - 1` in `π` with at least `d` $d$-active elements `< v - 1`
between `v` and `v - 1`. -/
def IsDActive (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  isDActiveVal d π v.val v.isLt

theorem isDActive_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    IsDActive d π v ↔ isDActiveVal d π v.val v.isLt := by rfl

/-- Computable decidability of `IsDActive`. -/
instance instDecidableIsDActive (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    Decidable (IsDActive d π v) :=
  decidable_of_iff ((isDActivePrefix d π (v.val + 1)).getD v.val false = true)
    ((isDActiveVal_iff_isDActivePrefix d π v.val v.isLt).symm.trans (isDActive_def d π v).symm)

@[simp] theorem isDActive_zero (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) {v : Fin n}
    (hv : v.val = 0) : IsDActive d π v := by
  cases v with | mk val _ => dsimp at hv; subst hv; rw [isDActive_def, isDActiveVal]; trivial

@[simp] theorem isDActive_zero_fin (d : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    IsDActive d π 0 := isDActive_zero d π rfl

/-- Recursive unfolding of `IsDActive d π v` for `0 < v.val`. -/
theorem isDActive_iff_of_pos (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) {v : Fin n}
    (hv : 0 < v.val) :
    IsDActive d π v ↔
      ¬ (π.symm v < π.symm ⟨v.val - 1, (Nat.sub_lt hv Nat.one_pos).trans v.isLt⟩ ∧
        d ≤ (Finset.univ.filter fun x : Fin n ↦ x.val < v.val - 1 ∧ π.symm v < π.symm x ∧
          π.symm x < π.symm ⟨v.val - 1, (Nat.sub_lt hv Nat.one_pos).trans v.isLt⟩ ∧
          IsDActive d π x).card) := by
  rcases v with ⟨_ | k, hk'⟩
  · exact absurd hv (Nat.lt_irrefl 0)
  · rw [isDActive_def, isDActiveVal]; dsimp only
    let T := Finset.univ.filter fun x : Fin n ↦ x.val < k ∧
      π.symm ⟨k + 1, hk'⟩ < π.symm x ∧ π.symm x < π.symm ⟨k, Nat.lt_of_succ_lt hk'⟩ ∧
      IsDActive d π x
    have hT : ∀ S : Finset (Fin n), (∀ x ∈ S, ∃ hx : x.val < k,
        π.symm ⟨k + 1, hk'⟩ < π.symm x ∧ π.symm x < π.symm ⟨k, Nat.lt_of_succ_lt hk'⟩ ∧
        isDActiveVal d π x.val (hx.trans (Nat.lt_of_succ_lt hk'))) ↔ S ⊆ T := fun S ↦
      ⟨fun hS x hx ↦ let ⟨h0, h1, h2, h3⟩ := hS x hx
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2, (isDActive_def _ _ _).mpr h3⟩,
       fun hST x hx ↦ let ht := (Finset.mem_filter.mp (hST hx)).2
          ⟨ht.1, ht.2.1, ht.2.2.1, (isDActive_def _ _ _).mp ht.2.2.2⟩⟩
    exact not_congr (and_congr_right fun _ ↦
      ⟨fun ⟨S, hSc, hS⟩ ↦ hSc.symm.trans_le (Finset.card_le_card ((hT S).mp hS)),
       fun hle ↦ let ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq hle; ⟨S, hSc, (hT S).mpr hST⟩⟩)

/-- If `v` appears to the right of `v - 1` in `π`, then `v` is $d$-active. -/
theorem isDActive_of_symm_lt (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) {v : Fin n}
    (hv : 0 < v.val)
    (hlt : π.symm ⟨v.val - 1, (Nat.sub_lt hv Nat.one_pos).trans v.isLt⟩ < π.symm v) :
    IsDActive d π v := (isDActive_iff_of_pos d π hv).mpr fun ⟨h, _⟩ ↦ hlt.asymm h

/-- Finset $\mathrm{Act}_d(\pi)$ of $d$-active elements of `π : Equiv.Perm (Fin n)`. -/
def dActiveSet (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsDActive d π)

theorem dActiveSet_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    dActiveSet d π = Finset.univ.filter (IsDActive d π) := by rfl

@[simp, grind =] theorem mem_dActiveSet_iff (d : ℕ) {n : ℕ} {π : Equiv.Perm (Fin n)} {v : Fin n} :
    v ∈ dActiveSet d π ↔ IsDActive d π v := by simp [dActiveSet_def]

/-- Example from Section 7 (`mda.tex:2360-2386`): for $\pi = 641523$ and $d = 2$,
$\mathrm{Act}_2(\pi) = \{1, 2, 3, 5, 6\}$ (`{0, 1, 2, 4, 5}` in 0-indexed coordinates). -/
theorem dActiveSet_641523_two :
    dActiveSet 2 (⟨![5, 3, 0, 4, 1, 2], ![2, 4, 5, 1, 3, 0], by decide, by decide⟩ :
        Equiv.Perm (Fin 6)) = {0, 1, 2, 4, 5} := by decide

/-- An element `v : Fin k` is $d$-active in $\pi^{(k)}$ if and only if its value `Fin.castLE hk v`
is $d$-active in `π`. -/
theorem isDActive_subpermLe (d : ℕ) {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : k ≤ n) (v : Fin k) :
    IsDActive d (subpermLe π k hk) v ↔ IsDActive d π (Fin.castLE hk v) := by
  rcases v with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp
    · rw [isDActive_iff_of_pos d (subpermLe π k hk) (Nat.succ_pos m),
        isDActive_iff_of_pos d π (Nat.succ_pos m),
        show (⟨(⟨m + 1, hm⟩ : Fin k).val - 1, _⟩ : Fin k) = ⟨m, Nat.lt_of_succ_lt hm⟩ from rfl,
        show (⟨(Fin.castLE hk ⟨m + 1, hm⟩).val - 1, _⟩ : Fin n) =
          Fin.castLE hk ⟨m, Nat.lt_of_succ_lt hm⟩ from rfl, subpermLe_symm_lt_iff]
      refine not_congr (and_congr_right fun _ ↦ ?_)
      have hcard :
          (Finset.univ.filter fun x : Fin k ↦ x.val < m ∧
            (subpermLe π k hk).symm ⟨m + 1, hm⟩ < (subpermLe π k hk).symm x ∧
            (subpermLe π k hk).symm x < (subpermLe π k hk).symm ⟨m, Nat.lt_of_succ_lt hm⟩ ∧
            IsDActive d (subpermLe π k hk) x).card =
          (Finset.univ.filter fun y : Fin n ↦ y.val < m ∧
            π.symm (Fin.castLE hk ⟨m + 1, hm⟩) < π.symm y ∧
            π.symm y < π.symm (Fin.castLE hk ⟨m, Nat.lt_of_succ_lt hm⟩) ∧ IsDActive d π y).card :=
        Finset.card_bij (fun x _ ↦ Fin.castLE hk x)
          (fun x hx ↦ let h := (Finset.mem_filter.mp hx).2
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (subpermLe_symm_lt_iff π hk).mp h.2.1,
              (subpermLe_symm_lt_iff π hk).mp h.2.2.1,
              (ih x.val (Nat.lt_succ_of_lt h.1) x.isLt).mp h.2.2.2⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
          (fun y hy ↦ let h := (Finset.mem_filter.mp hy).2
            have hyk : y.val < k := h.1.trans (Nat.lt_of_succ_lt hm)
            ⟨⟨y.val, hyk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1,
              (subpermLe_symm_lt_iff π hk).mpr h.2.1, (subpermLe_symm_lt_iff π hk).mpr h.2.2.1,
              (ih y.val (Nat.lt_succ_of_lt h.1) hyk).mpr h.2.2.2⟩, Fin.ext rfl⟩)
      change d ≤ _ ↔ d ≤ _; simp only [Fin.val_castLE, Nat.add_sub_cancel] at hcard ⊢; rw [hcard]

/-- Inserting the maximum `Fin.last m` preserves the $d$-activity status of every smaller value
`v.castSucc`. -/
@[simp] theorem isDActive_insertMax_castSucc (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m))
    (j : Fin (m + 1)) (v : Fin m) :
    IsDActive d (Equiv.Perm.insertMax ρ j) v.castSucc ↔ IsDActive d ρ v := by
  have h := isDActive_subpermLe d (Equiv.Perm.insertMax ρ j) (Nat.le_succ m) v
  rw [subpermLe_insertMax ρ j le_rfl, subpermLe_self] at h; exact h.symm

/-- Exact criterion for the newly inserted maximum `Fin.last (r + 1)` to be $d$-active in
`Equiv.Perm.insertMax ρ j`. -/
theorem isDActive_insertMax_last (d : ℕ) {r : ℕ} (ρ : Equiv.Perm (Fin (r + 1)))
    (j : Fin (r + 2)) :
    IsDActive d (Equiv.Perm.insertMax ρ j) (Fin.last (r + 1)) ↔
      (ρ.symm (Fin.last r)).val < j.val ∨
        ((Finset.univ : Finset (Fin (r + 1))).filter fun i ↦
          j.val ≤ i.val ∧ i < ρ.symm (Fin.last r) ∧ IsDActive d ρ (ρ i)).card < d := by
  let π := Equiv.Perm.insertMax ρ j
  rw [isDActive_iff_of_pos d π (Nat.succ_pos r),
    show (⟨(Fin.last (r + 1)).val - 1, _⟩ : Fin (r + 2)) =
      (Fin.last r).castSucc from Fin.ext (by simp)]
  have hleft : π.symm (Fin.last (r + 1)) < π.symm (Fin.last r).castSucc ↔
      j.val ≤ (ρ.symm (Fin.last r)).val := by
    rw [Equiv.Perm.insertMax_symm_last, Equiv.Perm.insertMax_symm_castSucc, lt_succAbove_iff]; rfl
  have hcard :
      (Finset.univ.filter fun x : Fin (r + 2) ↦ x.val < (Fin.last (r + 1)).val - 1 ∧
        π.symm (Fin.last (r + 1)) < π.symm x ∧ π.symm x < π.symm (Fin.last r).castSucc ∧
        IsDActive d π x).card =
      ((Finset.univ : Finset (Fin (r + 1))).filter fun i ↦
        j.val ≤ i.val ∧ i < ρ.symm (Fin.last r) ∧ IsDActive d ρ (ρ i)).card := by
    refine Finset.card_bij (fun x hx ↦ ρ.symm ⟨x.val, by
        have := (Finset.mem_filter.mp hx).2.1
        simp only [Fin.val_last, Nat.add_sub_cancel] at this
        exact this.trans (Nat.lt_succ_self r)⟩)
      (fun x hx ↦ ?_)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val (ρ.symm.injective hab)))
      (fun i hi ↦ ?_)
    · have h := (Finset.mem_filter.mp hx).2; simp only [Fin.val_last, Nat.add_sub_cancel] at h
      let x' : Fin (r + 1) := ⟨x.val, h.1.trans (Nat.lt_succ_self r)⟩
      have h1 := h.2.1; have h2 := h.2.2.1; have ha := h.2.2.2
      rw [show x = x'.castSucc from Fin.ext rfl] at h1 h2 ha
      simp only [π, Equiv.Perm.insertMax_symm_last, Equiv.Perm.insertMax_symm_castSucc,
        lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff, isDActive_insertMax_castSucc]
        at h1 h2 ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, by simpa using ha⟩
    · have hi' := (Finset.mem_filter.mp hi).2
      have hr : (ρ i).val < r := Nat.lt_of_le_of_ne (Fin.le_last (ρ i)) fun h ↦ hi'.2.1.ne
        (by have := congrArg ρ.symm (Fin.ext (h.trans (Fin.val_last r).symm))
            rwa [Equiv.symm_apply_apply] at this)
      refine ⟨(ρ i).castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simp only [Fin.val_last, Nat.add_sub_cancel, Fin.val_castSucc, π,
        Equiv.Perm.insertMax_symm_last, Equiv.Perm.insertMax_symm_castSucc,
        Equiv.symm_apply_apply, lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff,
        isDActive_insertMax_castSucc]
      exact ⟨hr, hi'.1, hi'.2.1, hi'.2.2⟩
  rw [hleft, hcard]; omega

/-- Finset $\mathrm{AscBot}(\pi) = \{p_i \in [n-1] \mid p_i < p_{i+1}\}$ of ascent bottom values
of `π : Equiv.Perm (Fin n)`. -/
def ascentBottomValues {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦
    ∃ (i : Fin n) (h : i.val + 1 < n), π i = v ∧ π i < π ⟨i.val + 1, h⟩

theorem ascentBottomValues_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ascentBottomValues π = Finset.univ.filter fun v : Fin n ↦
      ∃ (i : Fin n) (h : i.val + 1 < n), π i = v ∧ π i < π ⟨i.val + 1, h⟩ := by rfl

@[simp, grind =] theorem mem_ascentBottomValues_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {v : Fin n} :
    v ∈ ascentBottomValues π ↔
      ∃ (i : Fin n) (h : i.val + 1 < n), π i = v ∧ π i < π ⟨i.val + 1, h⟩ := by
  simp [ascentBottomValues_def]

private theorem succAbove_succ_add_one {m : ℕ} (j : Fin (m + 1)) (k : Fin m)
    (hk : k.val + 1 < m) (hne : j ≠ (⟨k.val + 1, hk⟩ : Fin m).castSucc)
    (h : (j.succAbove k).val + 1 < m + 1) :
    (⟨(j.succAbove k).val + 1, h⟩ : Fin (m + 1)) = j.succAbove ⟨k.val + 1, hk⟩ := by
  apply Fin.ext; dsimp only
  by_cases h1 : k.castSucc < j
  · have h2 : (⟨k.val + 1, hk⟩ : Fin m).castSucc < j :=
      lt_of_le_of_ne (Fin.le_def.mpr h1) hne.symm
    rw [Fin.succAbove_of_castSucc_lt j k h1, Fin.succAbove_of_castSucc_lt j _ h2]; rfl
  · have h2 : j ≤ (⟨k.val + 1, hk⟩ : Fin m).castSucc := (not_lt.mp h1).trans (Nat.le_succ _)
    rw [Fin.succAbove_of_le_castSucc j k (not_lt.mp h1), Fin.succAbove_of_le_castSucc j _ h2]; rfl

@[simp] theorem ascentBottomValues_insertMax_zero {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    ascentBottomValues (Equiv.Perm.insertMax ρ 0) =
      (ascentBottomValues ρ).map Fin.castSuccEmb := by
  ext w; refine Fin.lastCases ?_ (fun v ↦ ?_) w
  · simp only [mem_ascentBottomValues_iff, Finset.mem_map, Fin.castSuccEmb_apply,
      Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    rintro ⟨i, _, heq, hlt⟩; exact (heq ▸ hlt).not_ge (Fin.le_last _)
  · simp only [mem_ascentBottomValues_iff, Finset.mem_map, Fin.castSuccEmb_apply,
      Fin.castSucc_inj, exists_eq_right]
    refine ⟨fun ⟨i, h, heq, hlt⟩ ↦ ?_, fun ⟨k, hk, heq_val, hlt⟩ ↦ ?_⟩
    · have hi0 : i ≠ 0 := fun h0 ↦ Fin.castSucc_ne_last v <|
        (h0 ▸ heq).symm.trans (Equiv.Perm.insertMax_apply_self ρ 0)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi0
      have hk : k.val + 1 < m := by simp only [Fin.succAbove_zero, Fin.val_succ] at h; omega
      rw [Equiv.Perm.insertMax_apply_succAbove] at heq hlt
      rw [succAbove_succ_add_one 0 k hk (Fin.ext_iff.not.mpr (by simp)) h,
        Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hlt
      exact ⟨k, hk, Fin.castSucc_injective _ heq, hlt⟩
    · have hp : ((0 : Fin (m + 1)).succAbove k).val + 1 < m + 1 := by simp [hk]
      refine ⟨(0 : Fin (m + 1)).succAbove k, hp,
        (Equiv.Perm.insertMax_apply_succAbove ρ 0 k).trans (congrArg Fin.castSucc heq_val), ?_⟩
      rwa [succAbove_succ_add_one 0 k hk (Fin.ext_iff.not.mpr (by simp)) hp,
        Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]

@[simp] theorem ascentBottomValues_insertMax_succ {m : ℕ} (ρ : Equiv.Perm (Fin m)) (i : Fin m) :
    ascentBottomValues (Equiv.Perm.insertMax ρ i.succ) =
      insert (ρ i).castSucc ((ascentBottomValues ρ).map Fin.castSuccEmb) := by
  ext w; refine Fin.lastCases ?_ (fun v ↦ ?_) w
  · simp only [mem_ascentBottomValues_iff, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false, exists_false]
    exact ⟨fun ⟨_, _, heq, hlt⟩ ↦ False.elim ((heq ▸ hlt).not_ge (Fin.le_last _)),
      fun h ↦ h.elim (fun h1 ↦ False.elim (Fin.castSucc_ne_last _ h1.symm)) False.elim⟩
  · simp only [mem_ascentBottomValues_iff, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    by_cases hvi : v = ρ i
    · subst hvi; refine iff_of_true ⟨i.castSucc, by simp, ?_, ?_⟩ (Or.inl rfl)
      · rw [← Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ,
          Equiv.Perm.insertMax_apply_succAbove]
      · rw [show (⟨i.castSucc.val + 1, by simp⟩ : Fin (m + 1)) = i.succ from rfl,
          ← Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ,
          Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_self]
        exact Fin.castSucc_lt_last _
    · simp only [hvi, false_or]
      refine ⟨fun ⟨p, hp, heq, hlt⟩ ↦ ?_, fun ⟨k, hk, heq_val, hlt⟩ ↦ ?_⟩
      · have hpn : p ≠ i.succ := fun h0 ↦ Fin.castSucc_ne_last v <|
          (h0 ▸ heq).symm.trans (Equiv.Perm.insertMax_apply_self ρ i.succ)
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpn
        rw [Equiv.Perm.insertMax_apply_succAbove] at heq hlt
        have hki : k ≠ i := fun h0 ↦ hvi (Fin.castSucc_injective _ (h0 ▸ heq)).symm
        have hk : k.val + 1 < m := by
          rcases lt_or_gt_of_ne hki with h | h; { omega }
          rw [Fin.succAbove_of_le_castSucc i.succ k
            (Fin.le_iff_val_le_val.mpr (by simp; omega))] at hp; simpa using hp
        rw [succAbove_succ_add_one i.succ k hk (Fin.ext_iff.not.mpr (by simp; omega)) hp,
          Equiv.Perm.insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hlt
        exact ⟨k, hk, Fin.castSucc_injective _ heq, hlt⟩
      · have hki : k ≠ i := fun h0 ↦ hvi (heq_val.symm.trans (congrArg ρ h0))
        have hp : (i.succ.succAbove k).val + 1 < m + 1 := by
          by_cases h1 : k.castSucc < i.succ
          · rw [Fin.succAbove_of_castSucc_lt i.succ k h1]; simp
          · rw [Fin.succAbove_of_le_castSucc i.succ k (not_lt.mp h1)]; simpa using hk
        refine ⟨i.succ.succAbove k, hp, (Equiv.Perm.insertMax_apply_succAbove ρ i.succ k).trans
          (congrArg Fin.castSucc heq_val), ?_⟩
        rwa [succAbove_succ_add_one i.succ k hk (Fin.ext_iff.not.mpr (by simp; omega)) hp,
          Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]

/-- A permutation `π : Equiv.Perm (Fin n)` is a $d$-Fishburn permutation ($\pi \in \mathcal{F}_d$)
if every ascent bottom value of `π` is $d$-active:
$\mathrm{AscBot}(\pi) \subseteq \mathrm{Act}_d(\pi)$. -/
def IsDFishburn (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ascentBottomValues π ⊆ dActiveSet d π

theorem isDFishburn_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDFishburn d π ↔ ascentBottomValues π ⊆ dActiveSet d π := by rfl

@[simp, grind =] theorem isDFishburn_iff (d : ℕ) {n : ℕ} {π : Equiv.Perm (Fin n)} :
    IsDFishburn d π ↔ ascentBottomValues π ⊆ dActiveSet d π := by rfl

/-- Computable decidability of `IsDFishburn d`. -/
instance instDecidablePredIsDFishburn (d : ℕ) {n : ℕ} :
    DecidablePred (IsDFishburn d (n := n)) :=
  fun π ↦ decidable_of_iff (ascentBottomValues π ⊆ dActiveSet d π) (isDFishburn_def d π).symm

theorem isDFishburn_zero_len (d : ℕ) (π : Equiv.Perm (Fin 0)) : IsDFishburn d π :=
  fun v _ ↦ v.elim0

theorem isDFishburn_one_len (d : ℕ) (π : Equiv.Perm (Fin 1)) : IsDFishburn d π := by
  intro v hv; simp only [mem_ascentBottomValues_iff] at hv; rcases hv with ⟨i, hi, _⟩; omega

/-- Occurrence of the $d$-Fishburn bivincular pattern $\mathfrak{f}_d$ (`mda.tex:2417-2420`):
an ascent $p_i < p_{i+1}$ followed by $p_j = p_i - 1$ ($j > i + 1$) with $p_i$ $d$-inactive. -/
def ContainsDFishburnPattern (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i : Fin n) (h : i.val + 1 < n) (j : Fin n),
    i.val + 1 < j.val ∧ π i < π ⟨i.val + 1, h⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
      ¬ IsDActive d π (π i)

theorem containsDFishburnPattern_def (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsDFishburnPattern d π ↔
      ∃ (i : Fin n) (h : i.val + 1 < n) (j : Fin n),
        i.val + 1 < j.val ∧ π i < π ⟨i.val + 1, h⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
          ¬ IsDActive d π (π i) := by rfl

/-- Computable decidability of `ContainsDFishburnPattern d`. -/
instance instDecidablePredContainsDFishburnPattern (d : ℕ) {n : ℕ} :
    DecidablePred (ContainsDFishburnPattern d (n := n)) :=
  fun π ↦ decidable_of_iff
    (∃ (i : Fin n) (h : i.val + 1 < n) (j : Fin n),
      i.val + 1 < j.val ∧ π i < π ⟨i.val + 1, h⟩ ∧ (π j : ℕ) + 1 = (π i : ℕ) ∧
        ¬ IsDActive d π (π i))
    (containsDFishburnPattern_def d π).symm

/-- Proposition (`mda.tex:2426-2431`): a permutation is $d$-Fishburn if and only if it avoids the
$d$-Fishburn bivincular pattern $\mathfrak{f}_d$. -/
theorem isDFishburn_iff_avoidsDFishburnPattern (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDFishburn d π ↔ ¬ ContainsDFishburnPattern d π := by
  refine ⟨fun hfish ⟨i, h, _, _, hlt, _, hna⟩ ↦
    hna ((mem_dActiveSet_iff d).mp (hfish (mem_ascentBottomValues_iff.mpr ⟨i, h, rfl, hlt⟩))), ?_⟩
  intro havoid v hv; rw [mem_dActiveSet_iff]; rw [mem_ascentBottomValues_iff] at hv
  rcases hv with ⟨i, h, rfl, hlt⟩; by_contra hna
  have hpos : 0 < (π i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hna (isDActive_zero d π h0)
  let u : Fin n := ⟨(π i : ℕ) - 1, (Nat.sub_lt hpos Nat.one_pos).trans (π i).isLt⟩
  have hsymm : π.symm (π i) < π.symm u :=
    by_contra fun hc ↦ hna ((isDActive_iff_of_pos d π hpos).mpr fun ⟨h1, _⟩ ↦ hc h1)
  have hij : i < π.symm u := by simpa only [Equiv.symm_apply_apply] using hsymm
  have hji1 : π.symm u ≠ ⟨i.val + 1, h⟩ := fun heq ↦ hlt.asymm (Fin.lt_def.mpr (heq ▸
    ((congrArg Fin.val (Equiv.apply_symm_apply π u)).symm ▸ Nat.sub_lt hpos Nat.one_pos)))
  exact havoid ⟨i, h, π.symm u, by
    have : i.val < (π.symm u).val := hij
    have : (π.symm u).val ≠ i.val + 1 := fun h2 ↦ hji1 (Fin.ext h2); omega,
    hlt, by rw [Equiv.apply_symm_apply]; dsimp [u]; omega, hna⟩

/-! ### $\mathcal{F}_d$-active sites, $\Phi_d$, and Zang–Zhou Lemma 2.5 -/

/-- Site `j : Fin (m + 1)` of `ρ : Equiv.Perm (Fin m)` is $\mathcal{F}_d$-active if `j = 0`
(the site before `ρ`) or `j = i.succ` immediately follows a $d$-active element `ρ i`. -/
def IsDFishburnActiveSite (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) : Prop :=
  j = 0 ∨ ∃ i : Fin m, j = i.succ ∧ IsDActive d ρ (ρ i)

theorem isDFishburnActiveSite_def (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) :
    IsDFishburnActiveSite d ρ j ↔ j = 0 ∨ ∃ i : Fin m, j = i.succ ∧ IsDActive d ρ (ρ i) := by
  rfl

@[simp] theorem isDFishburnActiveSite_zero (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    IsDFishburnActiveSite d ρ 0 := Or.inl rfl

@[simp, grind =] theorem isDFishburnActiveSite_succ (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m))
    (i : Fin m) : IsDFishburnActiveSite d ρ i.succ ↔ IsDActive d ρ (ρ i) :=
  ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 (Fin.succ_ne_zero i))
    fun ⟨_, hk, ha⟩ ↦ Fin.succ_injective _ hk ▸ ha, fun ha ↦ Or.inr ⟨i, rfl, ha⟩⟩

/-- Computable decidability of `IsDFishburnActiveSite d ρ j`. -/
instance instDecidableIsDFishburnActiveSite (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m))
    (j : Fin (m + 1)) : Decidable (IsDFishburnActiveSite d ρ j) :=
  decidable_of_iff (j = 0 ∨ ∃ i : Fin m, j = i.succ ∧ IsDActive d ρ (ρ i))
    (isDFishburnActiveSite_def d ρ j).symm

/-- Zang–Zhou Lemma 2.5 (`mda.tex:2805-2811`): inserting `Fin.last m` at site `j` into `ρ`
yields a $d$-Fishburn permutation if and only if `ρ` is $d$-Fishburn and `j` is an
$\mathcal{F}_d$-active site of `ρ`. -/
theorem isDFishburn_insertMax_iff (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) :
    IsDFishburn d (Equiv.Perm.insertMax ρ j) ↔
      IsDFishburn d ρ ∧ IsDFishburnActiveSite d ρ j := by
  rw [isDFishburn_iff, isDFishburn_iff]
  have hmap : ∀ k : Fin (m + 1), (ascentBottomValues ρ).map Fin.castSuccEmb ⊆
      dActiveSet d (Equiv.Perm.insertMax ρ k) ↔ ascentBottomValues ρ ⊆ dActiveSet d ρ := by
    intro k
    simp only [Finset.subset_iff, Finset.mem_map, Fin.castSuccEmb_apply, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, mem_dActiveSet_iff, isDActive_insertMax_castSucc]
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [ascentBottomValues_insertMax_zero, hmap]; simp
  · rw [ascentBottomValues_insertMax_succ, Finset.insert_subset_iff, hmap,
      isDFishburnActiveSite_succ, mem_dActiveSet_iff, isDActive_insertMax_castSucc, and_comm]

/-- Ordered list of $\mathcal{F}_d$-active sites of `ρ : Equiv.Perm (Fin m)`. -/
def dActiveSiteList (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (fun j ↦ decide (IsDFishburnActiveSite d ρ j))

theorem dActiveSiteList_def (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    dActiveSiteList d ρ =
      (List.finRange (m + 1)).filter (fun j ↦ decide (IsDFishburnActiveSite d ρ j)) := by rfl

@[simp, grind =] theorem mem_dActiveSiteList_iff (d : ℕ) {m : ℕ} {ρ : Equiv.Perm (Fin m)}
    {j : Fin (m + 1)} : j ∈ dActiveSiteList d ρ ↔ IsDFishburnActiveSite d ρ j := by
  simp [dActiveSiteList_def]

theorem pairwise_lt_dActiveSiteList (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    (dActiveSiteList d ρ).Pairwise (· < ·) := by
  rw [dActiveSiteList_def]; exact (List.pairwise_lt_finRange (m + 1)).filter _

/-- Recursive map $\Phi_d : \mathcal{A}_{d, n} \to \mathcal{F}_{d, n}$ inserting `n` at the
`a`-th $\mathcal{F}_d$-active site of $\Phi_d(\beta)$ (`mda.tex:2464-2476`). -/
def fishburnInsertion (d : ℕ) : ∀ {n : ℕ}, DAscentSeq d n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin 0)
  | m + 1, α =>
    let p := dAscentSeqSuccEquiv d m α
    Equiv.Perm.insertMax (fishburnInsertion d p.1)
      ((dActiveSiteList d (fishburnInsertion d p.1)).getD p.2.val 0)

@[simp] theorem fishburnInsertion_zero (d : ℕ) (α : DAscentSeq d 0) :
    fishburnInsertion d α = Equiv.refl (Fin 0) := by rfl

theorem fishburnInsertion_snoc (d m : ℕ) (β : DAscentSeq d m)
    (a : Fin (dAscCount d (endToNatSeq β.1) + 1)) :
    fishburnInsertion d ((dAscentSeqSuccEquiv d m).symm ⟨β, a⟩) =
      Equiv.Perm.insertMax (fishburnInsertion d β)
        ((dActiveSiteList d (fishburnInsertion d β)).getD a.val 0) := by
  dsimp only [fishburnInsertion]; rw [(dAscentSeqSuccEquiv d m).apply_symm_apply]

/-! ### Burge transpose injectivity (`t-inj`), $\mathrm{img}_d$, and tree-like generation -/

/-- Site `j : Fin (m + 1)` at which `(a, m)` is inserted in `δ.burgeTranspose`: the number of
entries of `δ : Combinatorics.CayleyPerm m` strictly less than `a`. -/
def siteBefore (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m) : Fin (m + 1) :=
  ⟨((Finset.univ : Finset (Fin m)).filter fun k ↦ (δ k : ℕ) < a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩

theorem val_siteBefore (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m) :
    (siteBefore a δ : ℕ) =
      ((Finset.univ : Finset (Fin m)).filter fun k ↦ (δ k : ℕ) < a).card := by rfl

theorem siteBefore_eq_filter_sort (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m) :
    (siteBefore a δ : ℕ) =
      ((Finset.univ : Finset (Fin m)).filter fun q ↦ (δ.sort q : ℕ) < a).card := by
  rw [val_siteBefore]; rcases δ.exists_perm_sort with ⟨σ, hσ⟩
  refine Finset.card_bij (fun k _ ↦ σ.symm k)
    (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                   rwa [hσ, Equiv.apply_symm_apply])
    (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun q hq ↦ ⟨σ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hσ q ▸ (Finset.mem_filter.mp hq).2⟩, Equiv.symm_apply_apply σ q⟩)

theorem lt_siteBefore_iff_val_sort_lt (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m)
    (p : Fin m) : p.val < (siteBefore a δ).val ↔ (δ.sort p : ℕ) < a := by
  rw [siteBefore_eq_filter_sort]
  set S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun q ↦ (δ.sort q : ℕ) < a
  refine ⟨fun hp ↦ by_contra fun hge ↦ ?_, fun hp ↦ ?_⟩
  · push Not at hge
    have hsub : S ⊆ Finset.Iio p := fun q hq ↦ Finset.mem_Iio.mpr <| lt_of_not_ge fun hpq ↦
      ((Finset.mem_filter.mp hq).2.trans_le hge).not_ge (δ.monotone_sort hpq)
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio p); omega
  · have hsub : Finset.Iic p ⊆ S := fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q,
      Nat.lt_of_le_of_lt (Fin.le_def.mp (δ.monotone_sort (Finset.mem_Iic.mp hq))) hp⟩
    have hle := (Fin.card_Iic p).symm.trans_le (Finset.card_le_card hsub); omega

theorem castSucc_lt_siteBefore_iff (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m) (p : Fin m) :
    p.castSucc < siteBefore a δ ↔ (δ.sort p : ℕ) < a := lt_siteBefore_iff_val_sort_lt a δ p

theorem siteBefore_le_castSucc_iff (a : ℕ) {m : ℕ} (δ : Combinatorics.CayleyPerm m) (p : Fin m) :
    siteBefore a δ ≤ p.castSucc ↔ a ≤ (δ.sort p : ℕ) := by
  rw [← not_lt, castSucc_lt_siteBefore_iff, not_lt]

@[simp] theorem siteBefore_zero {m : ℕ} (δ : Combinatorics.CayleyPerm m) :
    siteBefore 0 δ = 0 := by ext; simp [val_siteBefore]

@[simp] theorem siteBefore_maxVal {m : ℕ} (δ : Combinatorics.CayleyPerm m) :
    siteBefore δ.maxVal δ = Fin.last m := by
  ext; rw [val_siteBefore, Fin.val_last,
    Finset.filter_eq_self.mpr fun k _ ↦ δ.val_apply_lt_maxVal k, Finset.card_univ,
    Fintype.card_fin]

theorem siteBefore_strictMono {m : ℕ} (δ : Combinatorics.CayleyPerm m) {a₁ a₂ : ℕ}
    (hlt : a₁ < a₂) (hmax : a₂ ≤ δ.maxVal) : siteBefore a₁ δ < siteBefore a₂ δ := by
  rw [Fin.lt_def, val_siteBefore, val_siteBefore]; have h1lt : a₁ < δ.maxVal := hlt.trans_le hmax
  rcases CayleyPerm.mem_range_iff_lt_maxVal.mpr
      (show (⟨a₁, h1lt.trans_le δ.maxVal_le⟩ : Fin m).val < δ.maxVal from h1lt) with ⟨k, hk⟩
  have hkv : (δ k : ℕ) = a₁ := congrArg Fin.val hk
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt⟩,
     fun heq ↦ by
      have hm : k ∈ (Finset.univ : Finset (Fin m)).filter fun x ↦ (δ x : ℕ) < a₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkv ▸ hlt⟩
      rw [← heq, Finset.mem_filter] at hm; exact absurd (hkv ▸ hm.2) (lt_irrefl a₁)⟩)

theorem siteBefore_lt_last_of_lt_maxVal {m a : ℕ} {δ : Combinatorics.CayleyPerm m}
    (ha : a < δ.maxVal) : siteBefore a δ < Fin.last m :=
  siteBefore_maxVal δ ▸ siteBefore_strictMono δ ha le_rfl

private theorem toNatSeq_eq_snocSeq_succEquiv (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    α.toNatSeq = snocSeq (dAscentSeqSuccEquiv d m α).1.toNatSeq
      (dAscentSeqSuccEquiv d m α).2.val := by
  have hp := congrArg (fun x : DAscentSeq d (m + 1) ↦ endToNatSeq x.1)
    ((dAscentSeqSuccEquiv d m).symm_apply_apply α)
  simpa only [DAscentSeq.toNatSeq_def, endToNatSeq_dAscentSeqSuccEquiv_symm] using hp.symm

private theorem burgeTranspose_snoc_aux {m : ℕ} (γ : Combinatorics.CayleyPerm (m + 1))
    (δ : Combinatorics.CayleyPerm m) (a : ℕ) (hlast : (γ (Fin.last m) : ℕ) = a)
    (hord : ∀ i j : Fin m, δ i < δ j ↔ γ i.castSucc < γ j.castSucc)
    (hcut : ∀ i : Fin m, (γ i.castSucc : ℕ) < a ↔ (δ i : ℕ) < a) :
    γ.burgeTranspose = Equiv.Perm.insertMax δ.burgeTranspose (siteBefore a δ) := by
  let j₀ := siteBefore a δ; let ρ := δ.burgeTranspose
  refine CayleyPerm.burgeTranspose_eq_iff.mpr fun p₁ p₂ hp ↦ ?_; dsimp only
  rw [← CayleyPerm.burgeKey_apply, ← CayleyPerm.burgeKey_apply, CayleyPerm.burgeKey_lt_iff]
  by_cases hp1 : p₁ = j₀
  · subst hp1; obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp.ne'
    have hge : a ≤ (δ (ρ q₂) : ℕ) := by
      rw [δ.apply_burgeTranspose_eq_sort q₂]
      exact (siteBefore_le_castSucc_iff a δ q₂).mp ((lt_succAbove_iff j₀ q₂).mp hp)
    have hle : γ (Fin.last m) ≤ γ (ρ q₂).castSucc := by
      change (γ (Fin.last m) : ℕ) ≤ (γ (ρ q₂).castSucc : ℕ)
      rw [hlast, ← not_lt, hcut]; exact not_lt.mpr hge
    rw [Equiv.Perm.insertMax_apply_self, Equiv.Perm.insertMax_apply_succAbove]
    exact (lt_or_eq_of_le hle).elim Or.inl fun h ↦ Or.inr ⟨h, Fin.castSucc_lt_last (ρ q₂)⟩
  · obtain ⟨q₁, rfl⟩ := Fin.exists_succAbove_eq hp1
    by_cases hp2 : p₂ = j₀
    · subst hp2
      have hlt_a : (δ (ρ q₁) : ℕ) < a := by
        rw [δ.apply_burgeTranspose_eq_sort q₁]
        exact (castSucc_lt_siteBefore_iff a δ q₁).mp ((succAbove_lt_iff j₀ q₁).mp hp)
      rw [Equiv.Perm.insertMax_apply_self, Equiv.Perm.insertMax_apply_succAbove]
      exact Or.inl (show (γ (ρ q₁).castSucc : ℕ) < (γ (Fin.last m) : ℕ) from
        hlast ▸ (hcut (ρ q₁)).mpr hlt_a)
    · obtain ⟨q₂, rfl⟩ := Fin.exists_succAbove_eq hp2
      have hk := δ.strictMono_burgeKey_comp_burgeTranspose (j₀.succAbove_lt_succAbove_iff.mp hp)
      dsimp only at hk
      rw [← CayleyPerm.burgeKey_apply, ← CayleyPerm.burgeKey_apply, CayleyPerm.burgeKey_lt_iff]
        at hk
      rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove]
      refine hk.elim (fun h ↦ Or.inl ((hord (ρ q₁) (ρ q₂)).mp h)) fun ⟨heq, hdual⟩ ↦
        Or.inr ⟨?_, Fin.castSucc_lt_castSucc_iff.mpr hdual⟩
      rw [le_antisymm_iff, ← not_lt, ← not_lt, ← hord (ρ q₂) (ρ q₁), ← hord (ρ q₁) (ρ q₂)]
      exact ⟨not_lt.mpr heq.le, not_lt.mpr heq.ge⟩

/-- Explicit `insertMax` recursion for `(dHat d α).burgeTranspose` (`mda.tex:2622-2624`). -/
theorem burgeTranspose_dHat_snoc (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    let p := dAscentSeqSuccEquiv d m α
    (dHat d α).burgeTranspose =
      Equiv.Perm.insertMax (dHat d p.1).burgeTranspose (siteBefore p.2.val (dHat d p.1)) := by
  dsimp only; let p := dAscentSeqSuccEquiv d m α
  have hα : α.toNatSeq = snocSeq p.1.toNatSeq p.2.val := toNatSeq_eq_snocSeq_succEquiv d m α
  refine burgeTranspose_snoc_aux (dHat d α) (dHat d p.1) p.2.val
    (by rw [val_dHat_apply, hα, dHatSeq_last, snocSeq_last]) (fun i j ↦ ?_) (fun i ↦ ?_)
  · rcases m with _ | r; { exact i.elim0 }
    simp only [Fin.lt_def, val_dHat_apply, hα, dHatSeq_snocSeq_succ]
    split_ifs <;> simp only [snocSeq_castSucc, liftGe_apply]; split_ifs <;> omega
  · rcases m with _ | r; { exact i.elim0 }
    simp only [val_dHat_apply, hα, dHatSeq_snocSeq_succ]
    split_ifs <;> simp only [snocSeq_castSucc, liftGe_apply]; split_ifs <;> omega

/-- Injectivity of `α ↦ (dHat d α).burgeTranspose` on `DAscentSeq d n`. -/
theorem burgeTranspose_dHat_injective (d n : ℕ) :
    Function.Injective (fun α : DAscentSeq d n ↦ (dHat d α).burgeTranspose) := by
  induction n with
  | zero => intro _ _ _; exact DAscentSeq.ext (Subsingleton.elim _ _)
  | succ m ih =>
    intro α₁ α₂ heq
    have heq' := (burgeTranspose_dHat_snoc d m α₁).symm.trans
      (heq.trans (burgeTranspose_dHat_snoc d m α₂))
    set p₁ := dAscentSeqSuccEquiv d m α₁; set p₂ := dAscentSeqSuccEquiv d m α₂
    have hp1 : p₁.1 = p₂.1 := ih <| by
      simpa only [Equiv.Perm.deleteMax_insertMax] using congrArg Equiv.Perm.deleteMax heq'
    have hsite' : siteBefore p₁.2.val (dHat d p₁.1) = siteBefore p₂.2.val (dHat d p₁.1) := by
      simpa only [Equiv.Perm.insertMax_symm_last, hp1] using
        congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π.symm (Fin.last m)) heq'
    have hmax : ∀ q : DAscentSeq d m, (dHat d q).maxVal = dAscCount d (endToNatSeq q.1) :=
      fun q ↦ by rw [maxVal_dHat, DAscentSeq.toNatSeq_def]
    have hval : p₁.2.val = p₂.2.val := Nat.le_antisymm
      (not_lt.mp fun h ↦ absurd hsite'.symm (siteBefore_strictMono (dHat d p₁.1) h
        (by rw [hmax]; exact Nat.le_of_lt_succ p₁.2.isLt)).ne)
      (not_lt.mp fun h ↦ absurd hsite' (siteBefore_strictMono (dHat d p₁.1) h
        (by rw [hmax, hp1]; exact Nat.le_of_lt_succ p₂.2.isLt)).ne)
    exact (dAscentSeqSuccEquiv d m).injective
      (Sigma.ext hp1 ((Fin.heq_ext_iff (by rw [hp1])).mpr hval))

/-- Proposition `\label{t-inj}` (`mda.tex:2558-2560`): the Burge transpose is injective on
modified `d`-ascent sequences $\hat{\mathcal{A}}_{d, n}$. -/
theorem burgeTranspose_injective_modDAscentSeq (d n : ℕ) :
    Set.InjOn (Combinatorics.CayleyPerm.burgeTranspose (n := n)) {γ | IsModDAscentSeq d γ} := by
  intro γ₁ h₁ γ₂ h₂ heq
  rcases isModDAscentSeq_iff.mp h₁ with ⟨α₁, rfl⟩
  rcases isModDAscentSeq_iff.mp h₂ with ⟨α₂, rfl⟩
  exact congrArg (dHat d) (burgeTranspose_dHat_injective d n heq)

/-- Image $\mathrm{img}_{d, n} = T(\hat{\mathcal{A}}_{d, n})$ of modified `d`-ascent sequences
under the Burge transpose (`mda.tex:2543`). -/
def imgDFishburn (d n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  Combinatorics.CayleyPerm.burgeTranspose ''
    {γ : Combinatorics.CayleyPerm n | IsModDAscentSeq d γ}

theorem imgDFishburn_def (d n : ℕ) :
    imgDFishburn d n =
      Combinatorics.CayleyPerm.burgeTranspose '' {γ | IsModDAscentSeq d γ} := by rfl

@[simp, grind =] theorem mem_imgDFishburn_iff {d n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ imgDFishburn d n ↔ ∃ α : DAscentSeq d n, (dHat d α).burgeTranspose = π := by
  simp [imgDFishburn_def, isModDAscentSeq_iff]

/-- Computable decidability of `π ∈ imgDFishburn d n`. -/
instance instDecidablePredMemImgDFishburn (d n : ℕ) : DecidablePred (· ∈ imgDFishburn d n) :=
  fun π ↦ decidable_of_iff (∃ α : DAscentSeq d n, (dHat d α).burgeTranspose = π)
    mem_imgDFishburn_iff.symm

private theorem existsUnique_burgeTranspose_dHat_eq {d n : ℕ}
    (π : {π : Equiv.Perm (Fin n) // π ∈ imgDFishburn d n}) :
    ∃! α : DAscentSeq d n, (dHat d α).burgeTranspose = π.1 :=
  existsUnique_of_exists_of_unique (mem_imgDFishburn_iff.mp π.2)
    fun _ _ h₁ h₂ ↦ burgeTranspose_dHat_injective d n (h₁.trans h₂.symm)

/-- Corollary `\label{burget_bij}` (`mda.tex:2613-2616`): `T ∘ dHat d` is a bijection from
`DAscentSeq d n` onto `imgDFishburn d n`. -/
def imgDFishburnEquiv (d n : ℕ) :
    DAscentSeq d n ≃ {π : Equiv.Perm (Fin n) // π ∈ imgDFishburn d n} where
  toFun α := ⟨(dHat d α).burgeTranspose, mem_imgDFishburn_iff.mpr ⟨α, rfl⟩⟩
  invFun π := Fintype.choose _ (existsUnique_burgeTranspose_dHat_eq π)
  left_inv α := burgeTranspose_dHat_injective d n <|
    Fintype.choose_spec _ (existsUnique_burgeTranspose_dHat_eq
      ⟨(dHat d α).burgeTranspose, mem_imgDFishburn_iff.mpr ⟨α, rfl⟩⟩)
  right_inv π := Subtype.ext (Fintype.choose_spec _ (existsUnique_burgeTranspose_dHat_eq π))

@[simp, grind =] theorem coe_imgDFishburnEquiv_apply (d n : ℕ) (α : DAscentSeq d n) :
    (imgDFishburnEquiv d n α).1 = (dHat d α).burgeTranspose := by rfl

/-- Lemma `\label{imgd_treelike}` (`mda.tex:2622-2624`): removing the maximum `Fin.last m` from
any `π ∈ imgDFishburn d (m + 1)` yields a permutation in `imgDFishburn d m` (so `img_d` is
tree-like). -/
theorem imgd_treelike (d m : ℕ) {π : Equiv.Perm (Fin (m + 1))} (hπ : π ∈ imgDFishburn d (m + 1)) :
    Equiv.Perm.deleteMax π ∈ imgDFishburn d m ∧
      π = Equiv.Perm.insertMax (Equiv.Perm.deleteMax π) (π.symm (Fin.last m)) := by
  rcases mem_imgDFishburn_iff.mp hπ with ⟨α, rfl⟩
  exact ⟨mem_imgDFishburn_iff.mpr ⟨(dAscentSeqSuccEquiv d m α).1,
      by rw [burgeTranspose_dHat_snoc, Equiv.Perm.deleteMax_insertMax]⟩,
    (Equiv.Perm.insertMax_deleteMax _).symm⟩

/-! ### $\mathrm{img}_d$-active sites, $\mathrm{img}_d = \mathcal{F}_d$, and $\Phi_d$ -/

/-- A site `j : Fin (m + 1)` of `ρ : Equiv.Perm (Fin m)` is $\mathrm{img}_d$-active if inserting
`Fin.last m` at `j` produces a permutation in $\mathrm{img}_{d, m + 1}$ (`mda.tex:2650-2659`). -/
def IsImgActiveSite (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) : Prop :=
  Equiv.Perm.insertMax ρ j ∈ imgDFishburn d (m + 1)

theorem isImgActiveSite_def (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) (j : Fin (m + 1)) :
    IsImgActiveSite d ρ j ↔ Equiv.Perm.insertMax ρ j ∈ imgDFishburn d (m + 1) := by rfl

/-- Computable decidability of `IsImgActiveSite d ρ j`. -/
instance instDecidableIsImgActiveSite (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m))
    (j : Fin (m + 1)) : Decidable (IsImgActiveSite d ρ j) :=
  inferInstanceAs (Decidable (Equiv.Perm.insertMax ρ j ∈ imgDFishburn d (m + 1)))

/-- Ordered list of $\mathrm{img}_d$-active sites of `ρ : Equiv.Perm (Fin m)`. -/
def imgActiveSiteList (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (fun j ↦ decide (IsImgActiveSite d ρ j))

theorem imgActiveSiteList_def (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    imgActiveSiteList d ρ =
      (List.finRange (m + 1)).filter (fun j ↦ decide (IsImgActiveSite d ρ j)) := by rfl

@[simp, grind =] theorem mem_imgActiveSiteList_iff (d : ℕ) {m : ℕ} {ρ : Equiv.Perm (Fin m)}
    {j : Fin (m + 1)} : j ∈ imgActiveSiteList d ρ ↔ IsImgActiveSite d ρ j := by
  simp [imgActiveSiteList_def]

theorem pairwise_lt_imgActiveSiteList (d : ℕ) {m : ℕ} (ρ : Equiv.Perm (Fin m)) :
    (imgActiveSiteList d ρ).Pairwise (· < ·) := by
  rw [imgActiveSiteList_def]; exact (List.pairwise_lt_finRange (m + 1)).filter _

/-- A site `j : Fin (m + 1)` is a run boundary of `u : Combinatorics.CayleyPerm m` if it lies
before `u`, after `u`, or between two strictly increasing adjacent entries of `u`. -/
def IsSortRunBoundary {m : ℕ} (u : Combinatorics.CayleyPerm m) (j : Fin (m + 1)) : Prop :=
  j = 0 ∨ j = Fin.last m ∨
    ∃ (i : Fin m) (h : i.val + 1 < m), j = i.succ ∧ u i < u ⟨i.val + 1, h⟩

theorem isSortRunBoundary_def {m : ℕ} (u : Combinatorics.CayleyPerm m) (j : Fin (m + 1)) :
    IsSortRunBoundary u j ↔ j = 0 ∨ j = Fin.last m ∨
      ∃ (i : Fin m) (h : i.val + 1 < m), j = i.succ ∧ u i < u ⟨i.val + 1, h⟩ := by rfl

private theorem isSortRunBoundary_sort_iff_exists_siteBefore {m : ℕ}
    (δ : Combinatorics.CayleyPerm m) (j : Fin (m + 1)) :
    IsSortRunBoundary δ.sort j ↔ ∃ a ≤ δ.maxVal, j = siteBefore a δ := by
  rw [isSortRunBoundary_def]; refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨i, h, rfl, hlt⟩)
    · exact ⟨0, Nat.zero_le _, (siteBefore_zero δ).symm⟩
    · exact ⟨δ.maxVal, le_rfl, (siteBefore_maxVal δ).symm⟩
    · let a : ℕ := (δ.sort ⟨i.val + 1, h⟩ : ℕ)
      have h1 := (castSucc_lt_siteBefore_iff a δ i).mpr hlt
      have h2 := (siteBefore_le_castSucc_iff a δ ⟨i.val + 1, h⟩).mpr le_rfl
      exact ⟨a,
        by simpa [CayleyPerm.maxVal_sort] using (δ.sort.val_apply_lt_maxVal ⟨i.val + 1, h⟩).le,
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.le_def, Fin.lt_def] at h1 h2 ⊢
                    omega)⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases ha0 : a = 0; · subst ha0; exact Or.inl (siteBefore_zero δ)
    by_cases ham : a = δ.maxVal; · subst ham; exact Or.inr (Or.inl (siteBefore_maxVal δ))
    have hs0 : 0 < (siteBefore a δ).val := by
      simpa [siteBefore_zero] using siteBefore_strictMono δ (Nat.pos_of_ne_zero ha0) ha
    have hsm := siteBefore_lt_last_of_lt_maxVal (lt_of_le_of_ne ha ham)
    let i : Fin m := ⟨(siteBefore a δ).val - 1, (Nat.sub_lt hs0 Nat.one_pos).trans hsm⟩
    have hi1 : i.val + 1 < m := by change (siteBefore a δ).val - 1 + 1 < m; omega
    have h1 := (castSucc_lt_siteBefore_iff a δ i).mp (Fin.lt_def.mpr (Nat.sub_lt hs0 Nat.one_pos))
    have h2 := (siteBefore_le_castSucc_iff a δ ⟨i.val + 1, hi1⟩).mp
      (Fin.le_def.mpr (by change (siteBefore a δ).val ≤ _ - 1 + 1; omega))
    exact Or.inr (Or.inr ⟨i, hi1, Fin.ext (by change _ = _ - 1 + 1; omega), h1.trans_le h2⟩)

private theorem isImgActiveSite_iff_exists_siteBefore {d m : ℕ} (β : DAscentSeq d m)
    (j : Fin (m + 1)) :
    IsImgActiveSite d (dHat d β).burgeTranspose j ↔
      ∃ a : Fin (dAscCount d β.toNatSeq + 1), j = siteBefore a.val (dHat d β) := by
  refine ⟨fun hj ↦ ?_, fun ⟨a, h⟩ ↦ ?_⟩
  · rcases mem_imgDFishburn_iff.mp hj with ⟨α, hα⟩
    have heq := (burgeTranspose_dHat_snoc d m α).symm.trans hα
    set p := dAscentSeqSuccEquiv d m α
    have hp1 : p.1 = β := burgeTranspose_dHat_injective d m <| by
      simpa only [Equiv.Perm.deleteMax_insertMax] using congrArg Equiv.Perm.deleteMax heq
    have hsite : siteBefore p.2.val (dHat d p.1) = j := by
      simpa only [Equiv.Perm.insertMax_symm_last] using
        congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π.symm (Fin.last m)) heq
    exact ⟨⟨p.2.val, by rw [← hp1, DAscentSeq.toNatSeq_def]; exact p.2.isLt⟩,
      by simpa only [hp1] using hsite.symm⟩
  · subst h; refine mem_imgDFishburn_iff.mpr ⟨(dAscentSeqSuccEquiv d m).symm
      ⟨β, ⟨a.val, by rw [← DAscentSeq.toNatSeq_def]; exact a.isLt⟩⟩, ?_⟩
    rw [burgeTranspose_dHat_snoc, (dAscentSeqSuccEquiv d m).apply_symm_apply]

/-- Lemma `\label{sites_sortalh}` (a) (`mda.tex:2688-2689`): `(dHat d β).sort` is weakly
increasing with `dAscCount d β.toNatSeq` distinct values `{0, …, dAscCount d β.toNatSeq - 1}`
attained in order from left to right. -/
theorem sites_sortalh_a (d m : ℕ) (β : DAscentSeq d m) :
    Monotone (dHat d β).sort ∧ (dHat d β).sort.maxVal = dAscCount d β.toNatSeq ∧
      ∀ k < dAscCount d β.toNatSeq, ∃ i : Fin m, ((dHat d β).sort i : ℕ) = k := by
  refine ⟨(dHat d β).monotone_sort, by rw [CayleyPerm.maxVal_sort, maxVal_dHat], fun k hk ↦ ?_⟩
  have hltm : k < (dHat d β).sort.maxVal := by rwa [CayleyPerm.maxVal_sort, maxVal_dHat]
  have ⟨i, hi⟩ := CayleyPerm.mem_range_iff_lt_maxVal.mpr (show (⟨k,
    hltm.trans_le (dHat d β).sort.maxVal_le⟩ : Fin m).val < (dHat d β).sort.maxVal from hltm)
  exact ⟨i, congrArg Fin.val hi⟩

/-- Lemma `\label{sites_sortalh}` (b) (`mda.tex:2690-2691`): the $\mathrm{img}_d$-active sites
of `(dHat d β).burgeTranspose` are precisely the run-boundary sites of `(dHat d β).sort`. -/
theorem sites_sortalh_b (d m : ℕ) (β : DAscentSeq d m) (j : Fin (m + 1)) :
    IsImgActiveSite d (dHat d β).burgeTranspose j ↔ IsSortRunBoundary (dHat d β).sort j := by
  rw [isImgActiveSite_iff_exists_siteBefore, isSortRunBoundary_sort_iff_exists_siteBefore,
    maxVal_dHat]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, Nat.le_of_lt_succ a.isLt, ha⟩,
    fun ⟨a, ha, hj⟩ ↦ ⟨⟨a, Nat.lt_succ_of_le ha⟩, hj⟩⟩

private theorem imgActiveSiteList_dHat (d m : ℕ) (β : DAscentSeq d m) :
    imgActiveSiteList d (dHat d β).burgeTranspose =
      List.ofFn (fun a : Fin (dAscCount d β.toNatSeq + 1) ↦ siteBefore a.val (dHat d β)) := by
  let f : Fin (dAscCount d β.toNatSeq + 1) → Fin (m + 1) := fun a ↦ siteBefore a.val (dHat d β)
  have hf_sm : StrictMono f := fun _ a₂ hlt ↦
    siteBefore_strictMono (dHat d β) hlt (by rw [maxVal_dHat]; exact Nat.le_of_lt_succ a₂.isLt)
  have hL := pairwise_lt_imgActiveSiteList d (dHat d β).burgeTranspose
  have hR : (List.ofFn f).Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ h ↦ hf_sm h
  refine (List.perm_of_nodup_nodup_toFinset_eq (hL.imp ne_of_lt) (hR.imp ne_of_lt) ?_)
    |>.eq_of_pairwise' hL hR
  ext j; simp only [List.mem_toFinset, mem_imgActiveSiteList_iff,
    isImgActiveSite_iff_exists_siteBefore, List.mem_ofFn, f]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- Lemma `\label{sites_sortalh}` (c) (`mda.tex:2692-2693`): the number of
$\mathrm{img}_d$-active sites of `(dHat d β).burgeTranspose` equals `dAscCount d β.toNatSeq + 1`.
-/
theorem sites_sortalh_c (d m : ℕ) (β : DAscentSeq d m) :
    (imgActiveSiteList d (dHat d β).burgeTranspose).length = dAscCount d β.toNatSeq + 1 := by
  rw [imgActiveSiteList_dHat, List.length_ofFn]

/-- Lemma `\label{act_sites_pos}` (`mda.tex:2735-2741`): for `α` obtained from `β` by appending
`a`, `(dHat d α).burgeTranspose` inserts `Fin.last m` at the `a`-th $\mathrm{img}_d$-active
site of `(dHat d β).burgeTranspose`. -/
theorem act_sites_pos (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    let p := dAscentSeqSuccEquiv d m α
    let ρ := (dHat d p.1).burgeTranspose
    (dHat d α).burgeTranspose =
      Equiv.Perm.insertMax ρ ((imgActiveSiteList d ρ).getD p.2.val 0) := by
  dsimp only; let p := dAscentSeqSuccEquiv d m α
  rw [imgActiveSiteList_dHat, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left_of_eq_true (eq_true (by simpa only [DAscentSeq.toNatSeq_def] using p.2.isLt))]
  exact burgeTranspose_dHat_snoc d m α

private theorem isSortRunBoundary_succ_iff {m : ℕ} (u : Combinatorics.CayleyPerm (m + 1))
    (i : Fin m) : IsSortRunBoundary u i.castSucc.succ ↔ u i.castSucc < u i.succ := by
  rw [isSortRunBoundary_def]
  have h0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
  have hl : i.castSucc.succ ≠ Fin.last (m + 1) :=
    Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)
  simp only [h0, hl, false_or]
  refine ⟨fun ⟨k, _, hk, hlt⟩ ↦ ?_, fun hlt ↦ ⟨i.castSucc, Nat.succ_lt_succ i.isLt, rfl, hlt⟩⟩
  have hki : k = i.castSucc := Fin.succ_injective _ hk.symm; subst hki; exact hlt

private theorem val_sort_dHat_siteBefore (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    let p := dAscentSeqSuccEquiv d m α
    ((dHat d α).sort (siteBefore p.2.val (dHat d p.1)) : ℕ) = p.2.val := by
  dsimp only; rw [← CayleyPerm.apply_burgeTranspose_eq_sort, burgeTranspose_dHat_snoc,
    Equiv.Perm.insertMax_apply_self, val_dHat_apply, toNatSeq_eq_snocSeq_succEquiv,
    dHatSeq_last, snocSeq_last]

private theorem sort_dHat_succAbove_lt_iff (d m : ℕ) (α : DAscentSeq d (m + 1)) (k₁ k₂ : Fin m) :
    let p := dAscentSeqSuccEquiv d m α
    let j₀ := siteBefore p.2.val (dHat d p.1)
    (dHat d α).sort (j₀.succAbove k₁) < (dHat d α).sort (j₀.succAbove k₂) ↔
      (dHat d p.1).sort k₁ < (dHat d p.1).sort k₂ := by
  rcases m with _ | r; { exact k₁.elim0 }
  dsimp only; simp only [← CayleyPerm.apply_burgeTranspose_eq_sort]
  rw [burgeTranspose_dHat_snoc, Equiv.Perm.insertMax_apply_succAbove,
    Equiv.Perm.insertMax_apply_succAbove]
  simp only [Fin.lt_def, val_dHat_apply, toNatSeq_eq_snocSeq_succEquiv, dHatSeq_snocSeq_succ]
  split_ifs <;> simp only [snocSeq_castSucc, liftGe_apply]; split_ifs <;> omega

private theorem val_sort_dHat_succAbove_of_lt (d m : ℕ) (α : DAscentSeq d (m + 1))
    {k : Fin m} (hk : k.castSucc < siteBefore (dAscentSeqSuccEquiv d m α).2.val
      (dHat d (dAscentSeqSuccEquiv d m α).1)) :
    let p := dAscentSeqSuccEquiv d m α
    let j₀ := siteBefore p.2.val (dHat d p.1)
    ((dHat d α).sort (j₀.succAbove k) : ℕ) = ((dHat d p.1).sort k : ℕ) := by
  rcases m with _ | r; { exact k.elim0 }
  dsimp only; have hlt_a := (castSucc_lt_siteBefore_iff _ _ k).mp hk
  simp only [← CayleyPerm.apply_burgeTranspose_eq_sort] at hlt_a ⊢
  rw [burgeTranspose_dHat_snoc, Equiv.Perm.insertMax_apply_succAbove]
  simp only [val_dHat_apply] at hlt_a ⊢; rw [toNatSeq_eq_snocSeq_succEquiv, dHatSeq_snocSeq_succ]
  split_ifs <;> simp only [snocSeq_castSucc, liftGe_apply]; split_ifs <;> omega

private theorem val_sort_dHat_succAbove_of_ge (d r : ℕ) (α : DAscentSeq d (r + 2))
    {k : Fin (r + 1)} (hk : siteBefore (dAscentSeqSuccEquiv d (r + 1) α).2.val
      (dHat d (dAscentSeqSuccEquiv d (r + 1) α).1) ≤ k.castSucc) :
    let p := dAscentSeqSuccEquiv d (r + 1) α
    let j₀ := siteBefore p.2.val (dHat d p.1)
    ((dHat d α).sort (j₀.succAbove k) : ℕ) = ((dHat d p.1).sort k : ℕ) +
      if p.1.toNatSeq (Fin.last r) < p.2.val + d then 1 else 0 := by
  dsimp only; have hge_a := (siteBefore_le_castSucc_iff _ _ k).mp hk
  simp only [← CayleyPerm.apply_burgeTranspose_eq_sort] at hge_a ⊢
  rw [burgeTranspose_dHat_snoc, Equiv.Perm.insertMax_apply_succAbove]
  simp only [val_dHat_apply] at hge_a ⊢; rw [toNatSeq_eq_snocSeq_succEquiv, dHatSeq_snocSeq_succ]
  split_ifs with hlt
  · simp only [snocSeq_castSucc, liftGe_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hge_a hc)]
  · simp only [snocSeq_castSucc]; omega

/-- Number of $\mathrm{img}_d$-active sites of `π : Equiv.Perm (Fin (m + 1))` at or before
`Fin.last m` (`mda.tex:2764-2765`). -/
def countImgActiveSitesBeforeMax (d : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : ℕ :=
  ((Finset.univ : Finset (Fin (m + 2))).filter fun x ↦
    x.val ≤ (π.symm (Fin.last m)).val ∧ IsImgActiveSite d π x).card

/-- Common sites strictly left of the insertion point preserve $\mathrm{img}_d$-activity
(`mda.tex:2762-2763`). -/
theorem actsites_imgd_common_lt (d m : ℕ) (α : DAscentSeq d (m + 1)) {k : Fin (m + 1)}
    (hk : k < siteBefore (dAscentSeqSuccEquiv d m α).2.val
      (dHat d (dAscentSeqSuccEquiv d m α).1)) :
    IsImgActiveSite d (dHat d α).burgeTranspose k.castSucc ↔
      IsImgActiveSite d (dHat d (dAscentSeqSuccEquiv d m α).1).burgeTranspose k := by
  let j₀ := siteBefore (dAscentSeqSuccEquiv d m α).2.val (dHat d (dAscentSeqSuccEquiv d m α).1)
  rw [sites_sortalh_b, sites_sortalh_b]
  by_cases hk0 : k = 0; · subst hk0; simp [isSortRunBoundary_def]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk0; rcases m with _ | r; { exact i.elim0 }
  let q : Fin r := ⟨i.val, by have : i.val + 1 < j₀.val := hk; have := j₀.isLt; omega⟩
  rw [show i = q.castSucc from rfl,
    show q.castSucc.succ.castSucc = q.castSucc.castSucc.succ from rfl,
    isSortRunBoundary_succ_iff, isSortRunBoundary_succ_iff]
  have hlt := sort_dHat_succAbove_lt_iff d (r + 1) α q.castSucc q.succ; dsimp only at hlt
  rwa [Fin.succAbove_of_castSucc_lt j₀ q.castSucc (Fin.castSucc_lt_succ.trans hk),
    Fin.succAbove_of_castSucc_lt j₀ q.succ hk] at hlt

/-- Common sites strictly right of the insertion point preserve $\mathrm{img}_d$-activity
(`mda.tex:2762-2763`). -/
theorem actsites_imgd_common_gt (d m : ℕ) (α : DAscentSeq d (m + 1)) {k : Fin (m + 1)}
    (hk : siteBefore (dAscentSeqSuccEquiv d m α).2.val
      (dHat d (dAscentSeqSuccEquiv d m α).1) < k) :
    IsImgActiveSite d (dHat d α).burgeTranspose k.succ ↔
      IsImgActiveSite d (dHat d (dAscentSeqSuccEquiv d m α).1).burgeTranspose k := by
  let j₀ := siteBefore (dAscentSeqSuccEquiv d m α).2.val (dHat d (dAscentSeqSuccEquiv d m α).1)
  rw [sites_sortalh_b, sites_sortalh_b]
  by_cases hlast : k = Fin.last m; · subst hlast; simp [isSortRunBoundary_def, Fin.succ_last]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (lt_of_le_of_lt (Fin.zero_le j₀) hk).ne'
  rcases m with _ | r; { exact i.elim0 }
  let q : Fin r := ⟨i.val, by have : i.val + 1 ≠ r + 1 := fun h ↦ hlast (Fin.ext h); omega⟩
  have h1 : j₀ ≤ q.castSucc.castSucc := Nat.lt_succ_iff.mp hk
  have h2 : j₀ ≤ q.succ.castSucc := h1.trans (Fin.castSucc_le_castSucc_iff.mpr q.castSucc_le_succ)
  rw [show i = q.castSucc from rfl, show q.castSucc.succ.succ = q.succ.castSucc.succ from rfl,
    isSortRunBoundary_succ_iff, isSortRunBoundary_succ_iff]
  have hlt := sort_dHat_succAbove_lt_iff d (r + 1) α q.castSucc q.succ; dsimp only at hlt
  rwa [Fin.succAbove_of_le_castSucc j₀ q.castSucc h1, Fin.succAbove_of_le_castSucc j₀ q.succ h2]
    at hlt

/-- Lemma `\label{actsites_imgd}` (site before `n`, `mda.tex:2763`): the site immediately
before `Fin.last m` in `(dHat d α).burgeTranspose` is always $\mathrm{img}_d$-active. -/
theorem actsites_imgd_before (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    let p := dAscentSeqSuccEquiv d m α
    IsImgActiveSite d (dHat d α).burgeTranspose (siteBefore p.2.val (dHat d p.1)).castSucc := by
  dsimp only; let p := dAscentSeqSuccEquiv d m α; set j₀ := siteBefore p.2.val (dHat d p.1)
  rw [sites_sortalh_b]; by_cases hj0 : j₀ = 0; · rw [hj0]; simp [isSortRunBoundary_def]
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
  have hj_lt : i.castSucc < j₀ := hi ▸ Fin.castSucc_lt_succ
  have hval1 := val_sort_dHat_succAbove_of_lt d m α hj_lt; dsimp only at hval1
  rw [Fin.succAbove_of_castSucc_lt j₀ i hj_lt] at hval1
  have hval2 := val_sort_dHat_siteBefore d m α; dsimp only at hval2
  rw [show j₀.castSucc = i.castSucc.succ from Fin.ext (by simp [← hi]),
    isSortRunBoundary_succ_iff, show i.succ = j₀ from hi, Fin.lt_def, hval1, hval2]
  exact (castSucc_lt_siteBefore_iff p.2.val (dHat d p.1) i).mp hj_lt

private theorem countImgActiveSitesBeforeMax_dHat_eq_filter (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    let p := dAscentSeqSuccEquiv d m α
    let j₀ := siteBefore p.2.val (dHat d p.1)
    countImgActiveSitesBeforeMax d (dHat d α).burgeTranspose =
      ((Finset.univ : Finset (Fin (m + 1))).filter fun k ↦
        k.val ≤ j₀.val ∧ IsImgActiveSite d (dHat d p.1).burgeTranspose k).card := by
  set p := dAscentSeqSuccEquiv d m α; set j₀ := siteBefore p.2.val (dHat d p.1)
  have hsymm : (dHat d α).burgeTranspose.symm (Fin.last m) = j₀ := by
    rw [burgeTranspose_dHat_snoc, Equiv.Perm.insertMax_symm_last]
  rw [countImgActiveSitesBeforeMax, hsymm]
  refine Finset.card_bij (fun x hx ↦ ⟨x.val, by have := (Finset.mem_filter.mp hx).2.1; omega⟩)
    (fun x hx ↦ let hx' := (Finset.mem_filter.mp hx).2
      let k : Fin (m + 1) := ⟨x.val, by omega⟩
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1,
        (lt_or_eq_of_le (Fin.le_def.mpr (by simpa only [Fin.val_castSucc] using hx'.1))).elim
          (fun hlt ↦ (actsites_imgd_common_lt d m α hlt).mp
            ((show x = k.castSucc from Fin.ext rfl) ▸ hx'.2))
          (fun heq ↦ (isImgActiveSite_iff_exists_siteBefore p.1 _).mpr
            ⟨⟨p.2.val, by rw [DAscentSeq.toNatSeq_def]; exact p.2.isLt⟩, heq⟩)⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun k hk ↦ let hk' := (Finset.mem_filter.mp hk).2
      ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.1,
        (lt_or_eq_of_le (Fin.le_def.mpr hk'.1)).elim
          (fun hlt ↦ (actsites_imgd_common_lt d m α hlt).mpr hk'.2)
          (fun heq ↦ by rw [heq]; exact actsites_imgd_before d m α)⟩, Fin.ext rfl⟩)

private theorem countImgActiveSitesBeforeMax_dHat (d m : ℕ) (α : DAscentSeq d (m + 1)) :
    countImgActiveSitesBeforeMax d (dHat d α).burgeTranspose =
      (dAscentSeqSuccEquiv d m α).2.val + 1 := by
  let p := dAscentSeqSuccEquiv d m α; let δ := dHat d p.1; let j₀ := siteBefore p.2.val δ
  rw [countImgActiveSitesBeforeMax_dHat_eq_filter]
  have hp_max : p.2.val ≤ δ.maxVal := by
    rw [maxVal_dHat, DAscentSeq.toNatSeq_def]; exact Nat.le_of_lt_succ p.2.isLt
  have hcard : (Finset.univ : Finset (Fin (p.2.val + 1))).card =
      ((Finset.univ : Finset (Fin (m + 1))).filter fun k ↦
        k.val ≤ j₀.val ∧ IsImgActiveSite d δ.burgeTranspose k).card :=
    Finset.card_bij (fun q _ ↦ siteBefore q.val δ)
      (fun q _ ↦ let hq := Nat.le_of_lt_succ q.isLt
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eq_or_lt_of_le hq).elim
          (fun h ↦ by rw [h]) (fun h ↦ (siteBefore_strictMono δ h hp_max).le),
          (isImgActiveSite_iff_exists_siteBefore p.1 _).mpr ⟨⟨q.val, by
            rw [DAscentSeq.toNatSeq_def]; exact Nat.lt_of_le_of_lt hq p.2.isLt⟩, rfl⟩⟩)
      (fun a _ b _ hab ↦ Fin.ext <| Nat.le_antisymm
        (not_lt.mp fun h ↦ absurd hab.symm
          (siteBefore_strictMono δ h ((Nat.le_of_lt_succ a.isLt).trans hp_max)).ne)
        (not_lt.mp fun h ↦ absurd hab
          (siteBefore_strictMono δ h ((Nat.le_of_lt_succ b.isLt).trans hp_max)).ne))
      (fun k hk ↦ by
        rcases (isImgActiveSite_iff_exists_siteBefore p.1 k).mp
          (Finset.mem_filter.mp hk).2.2 with ⟨a, rfl⟩
        have ham : a.val ≤ δ.maxVal := by rw [maxVal_dHat]; exact Nat.le_of_lt_succ a.isLt
        have hale : a.val ≤ p.2.val := by_contra fun hgt ↦
          (Fin.lt_def.mp (siteBefore_strictMono δ (Nat.not_le.mp hgt) ham)).not_ge
            (Finset.mem_filter.mp hk).2.1
        exact ⟨⟨a.val, Nat.lt_succ_of_le hale⟩, Finset.mem_univ _, rfl⟩)
  rw [← hcard, Finset.card_univ, Fintype.card_fin]

/-- Lemma `\label{actsites_imgd}` (site after `n`, `mda.tex:2764-2767`): the site immediately
after `Fin.last (r + 1)` in `(dHat d α).burgeTranspose` is $\mathrm{img}_d$-active iff
`t < s + d` (i.e. $s > t - d$). -/
theorem actsites_imgd_after (d r : ℕ) (α : DAscentSeq d (r + 2)) :
    let p := dAscentSeqSuccEquiv d (r + 1) α
    let j₀ := siteBefore p.2.val (dHat d p.1)
    let π := (dHat d α).burgeTranspose
    let ρ := (dHat d p.1).burgeTranspose
    IsImgActiveSite d π j₀.succ ↔
      countImgActiveSitesBeforeMax d ρ < countImgActiveSitesBeforeMax d π + d := by
  dsimp only; set p := dAscentSeqSuccEquiv d (r + 1) α; set δ := dHat d p.1
  set j₀ := siteBefore p.2.val δ
  have hs : countImgActiveSitesBeforeMax d (dHat d α).burgeTranspose = p.2.val + 1 :=
    countImgActiveSitesBeforeMax_dHat d (r + 1) α
  have ht : countImgActiveSitesBeforeMax d δ.burgeTranspose = p.1.toNatSeq (Fin.last r) + 1 := by
    simpa only [val_snd_dAscentSeqSuccEquiv, DAscentSeq.toNatSeq_apply] using
      countImgActiveSitesBeforeMax_dHat d r p.1
  rw [hs, ht, sites_sortalh_b]
  by_cases hlt : p.1.toNatSeq (Fin.last r) < p.2.val + d
  · refine iff_of_true ?_ (by omega)
    by_cases hlast : j₀ = Fin.last (r + 1)
    · rw [hlast]; simp [isSortRunBoundary_def, Fin.succ_last]
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hlast
      have hk_le : j₀ ≤ k.castSucc := hk ▸ le_rfl
      have hv2 := val_sort_dHat_succAbove_of_ge d r α hk_le
      change ((dHat d α).sort (j₀.succAbove k) : ℕ) = (δ.sort k : ℕ) +
        (if p.1.toNatSeq (Fin.last r) < p.2.val + d then 1 else 0) at hv2
      rw [Fin.succAbove_of_le_castSucc j₀ k hk_le,
        ite_eq_left_iff.mpr (fun h' ↦ absurd hlt h')] at hv2
      have hk_a := (siteBefore_le_castSucc_iff p.2.val δ k).mp hk_le
      rw [← hk, isSortRunBoundary_succ_iff, Fin.lt_def, hk, val_sort_dHat_siteBefore]
      change p.2.val < ((dHat d α).sort k.succ : ℕ); omega
  · refine iff_of_false ?_ (by omega)
    have hb_lt : p.1.toNatSeq (Fin.last r) < δ.maxVal := by
      simpa only [δ, val_dHat_apply, dHatSeq_last] using
        (dHat d p.1).val_apply_lt_maxVal (Fin.last r)
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr (siteBefore_lt_last_of_lt_maxVal
      (lt_of_le_of_lt (show p.2.val ≤ p.1.toNatSeq (Fin.last r) by omega) hb_lt)).ne
    change k.castSucc = j₀ at hk; have hk_le : j₀ ≤ k.castSucc := hk ▸ le_rfl
    have hsort_k : (δ.sort k : ℕ) = p.2.val := by
      have hge := (siteBefore_le_castSucc_iff p.2.val δ k).mp hk_le
      have hp_lt_max : p.2.val < dAscCount d p.1.toNatSeq := by
        rw [← maxVal_dHat]; exact lt_of_le_of_lt (by omega) hb_lt
      rcases (sites_sortalh_a d (r + 1) p.1).2.2 p.2.val hp_lt_max with ⟨q, hq⟩
      have hkq : k ≤ q := by_contra fun hqk ↦ lt_irrefl p.2.val <| by
        have hltq := (castSucc_lt_siteBefore_iff p.2.val δ q).mp
          (lt_of_lt_of_eq (Fin.castSucc_lt_castSucc_iff.mpr (Nat.not_le.mp hqk)) hk)
        rwa [hq] at hltq
      have hle_q := Fin.le_def.mp (δ.monotone_sort hkq); rw [hq] at hle_q; omega
    have hv2 := val_sort_dHat_succAbove_of_ge d r α hk_le
    change ((dHat d α).sort (j₀.succAbove k) : ℕ) = (δ.sort k : ℕ) +
      (if p.1.toNatSeq (Fin.last r) < p.2.val + d then 1 else 0) at hv2
    rw [Fin.succAbove_of_le_castSucc j₀ k hk_le,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt)] at hv2
    rw [← hk, isSortRunBoundary_succ_iff, Fin.lt_def, hk, val_sort_dHat_siteBefore]
    change ¬ (p.2.val < ((dHat d α).sort k.succ : ℕ)); omega

private theorem perm_fin_le_one_eq {n : ℕ} (hn : n ≤ 1) (π₁ π₂ : Equiv.Perm (Fin n)) :
    π₁ = π₂ := Equiv.ext fun i ↦ Fin.ext (by omega)

/-- Simultaneous statement of Theorem `\label{act_iff}` (`mda.tex:2817-2824`): for all `d, n`,
`imgDFishburn d n = {π | IsDFishburn d π}`, and for `π ∈ imgDFishburn d n`,
$\mathcal{F}_d$-active sites coincide with $\mathrm{img}_d$-active sites. -/
theorem act_iff (d n : ℕ) :
    (imgDFishburn d n = {π : Equiv.Perm (Fin n) | IsDFishburn d π}) ∧
      (∀ π ∈ imgDFishburn d n, ∀ j : Fin (n + 1),
        IsDFishburnActiveSite d π j ↔ IsImgActiveSite d π j) := by
  let α₁ : DAscentSeq d 1 := ⟨fun _ ↦ 0, by rw [isDAscentSeq_def]; intro i; fin_cases i; simp⟩
  induction n with
  | zero =>
    refine ⟨by
      ext π; exact iff_of_true (mem_imgDFishburn_iff.mpr
        ⟨⟨Fin.elim0, isDAscentSeq_zero_len d _⟩, perm_fin_le_one_eq (by omega) _ _⟩)
        (isDFishburn_zero_len d π), fun π _ j ↦ by
      rw [Fin.eq_zero j]; exact iff_of_true (isDFishburnActiveSite_zero d π)
        (mem_imgDFishburn_iff.mpr ⟨α₁, perm_fin_le_one_eq (by omega) _ _⟩)⟩
  | succ m ih =>
    rcases m with _ | r
    · refine ⟨by ext π; exact iff_of_true (mem_imgDFishburn_iff.mpr
          ⟨α₁, perm_fin_le_one_eq (by omega) _ _⟩) (isDFishburn_one_len d π), fun π _ j ↦ ?_⟩
      have hπ : π = (dHat d α₁).burgeTranspose := perm_fin_le_one_eq (by omega) _ _
      refine Fin.cases (iff_of_true (isDFishburnActiveSite_zero d π) (by
          rw [hπ, isImgActiveSite_iff_exists_siteBefore]; exact ⟨0, (siteBefore_zero _).symm⟩))
        (fun i ↦ ?_) j
      rw [Fin.eq_zero i]
      refine iff_of_true
        ((isDFishburnActiveSite_succ d π 0).mpr (by rw [Fin.eq_zero (π 0)]; simp)) ?_
      have hcnt : dAscCount d (endToNatSeq α₁.1) = 1 := dAscCount_one d _
      have hs := (siteBefore_maxVal (dHat d α₁)).symm
      rw [maxVal_dHat, DAscentSeq.toNatSeq_def, hcnt] at hs
      rw [hπ, isImgActiveSite_iff_exists_siteBefore]
      exact ⟨⟨1, by rw [DAscentSeq.toNatSeq_def, hcnt]; omega⟩,
        (Fin.ext (by simp) : (0 : Fin 1).succ = Fin.last 1).trans hs⟩
    · rcases ih with ⟨ih_set, ih_site⟩
      have hset : imgDFishburn d (r + 2) = {π : Equiv.Perm (Fin (r + 2)) | IsDFishburn d π} := by
        ext π; have hπ_ins := (Equiv.Perm.insertMax_deleteMax π).symm
        set ρ := Equiv.Perm.deleteMax π; set j₀ := π.symm (Fin.last (r + 1))
        simp only [Set.mem_ofPred_eq]; refine ⟨fun hπ ↦ ?_, fun hπ ↦ ?_⟩
        · rcases imgd_treelike d (r + 1) hπ with ⟨hρ, _⟩
          have hjf := (ih_site ρ hρ j₀).mpr (by rw [isImgActiveSite_def, ← hπ_ins]; exact hπ)
          rw [hπ_ins, isDFishburn_insertMax_iff]; exact ⟨(congrArg (ρ ∈ ·) ih_set).mp hρ, hjf⟩
        · rw [hπ_ins, isDFishburn_insertMax_iff] at hπ
          exact hπ_ins ▸ (ih_site ρ ((congrArg (ρ ∈ ·) ih_set).mpr hπ.1) j₀).mp hπ.2
      refine ⟨hset, fun π hπ x ↦ ?_⟩
      rcases mem_imgDFishburn_iff.mp hπ with ⟨α, rfl⟩
      set p := dAscentSeqSuccEquiv d (r + 1) α
      set ρ := (dHat d p.1).burgeTranspose; set j₀ := siteBefore p.2.val (dHat d p.1)
      have hρ_mem : ρ ∈ imgDFishburn d (r + 1) := mem_imgDFishburn_iff.mpr ⟨p.1, rfl⟩
      have hπ_eq : (dHat d α).burgeTranspose = Equiv.Perm.insertMax ρ j₀ :=
        burgeTranspose_dHat_snoc d (r + 1) α
      have hj₀_img : IsImgActiveSite d ρ j₀ := by rw [isImgActiveSite_def, ← hπ_eq]; exact hπ
      have hj₀_fish := (ih_site ρ hρ_mem j₀).mpr hj₀_img
      have hfish_succ : ∀ k : Fin (r + 1),
          IsDFishburnActiveSite d (dHat d α).burgeTranspose (j₀.succAbove k).succ ↔
            IsDFishburnActiveSite d ρ k.succ := fun k ↦ by
        rw [isDFishburnActiveSite_succ, isDFishburnActiveSite_succ, hπ_eq,
          Equiv.Perm.insertMax_apply_succAbove, isDActive_insertMax_castSucc]
      rcases lt_trichotomy x j₀.castSucc with hx_lt | rfl | hx_gt
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (hx_lt.trans (Fin.castSucc_lt_last j₀)).ne
        have hk_lt : k < j₀ := Fin.castSucc_lt_castSucc_iff.mp hx_lt
        have hfish : IsDFishburnActiveSite d (dHat d α).burgeTranspose k.castSucc ↔
            IsDFishburnActiveSite d ρ k := by
          by_cases hk0 : k = 0; · subst hk0; simp
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk0; have hf := hfish_succ i
          rwa [Fin.succAbove_of_castSucc_lt j₀ i (Fin.castSucc_lt_succ.trans hk_lt)] at hf
        exact hfish.trans
          ((ih_site ρ hρ_mem k).trans (actsites_imgd_common_lt d (r + 1) α hk_lt).symm)
      · refine iff_of_true ?_ (actsites_imgd_before d (r + 1) α)
        by_cases hj0 : j₀ = 0; · rw [hj0]; simp
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0; have hf := hfish_succ i
        rw [Fin.succAbove_of_castSucc_lt j₀ i (hi ▸ Fin.castSucc_lt_succ),
          show i.castSucc.succ = j₀.castSucc from Fin.ext (by simp [← hi])] at hf
        exact hf.mpr (hi ▸ hj₀_fish)
      · have hx_ge : j₀.succ ≤ x := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hx_gt))
        rcases eq_or_lt_of_le hx_ge with rfl | hx_gt'
        · have hafter := actsites_imgd_after d r α; dsimp only at hafter
          have hfish_after : IsDFishburnActiveSite d (dHat d α).burgeTranspose j₀.succ ↔
              IsDActive d (Equiv.Perm.insertMax ρ j₀) (Fin.last (r + 1)) := by
            rw [isDFishburnActiveSite_succ, hπ_eq, Equiv.Perm.insertMax_apply_self]
          rw [hfish_after, hafter, isDActive_insertMax_last]
          set u₀ := ρ.symm (Fin.last r)
          set T := (Finset.univ : Finset (Fin (r + 2))).filter fun k ↦
            k.val ≤ u₀.val ∧ IsImgActiveSite d ρ k
          set S := (Finset.univ : Finset (Fin (r + 2))).filter fun k ↦
            k.val ≤ j₀.val ∧ IsImgActiveSite d ρ k
          have ht : countImgActiveSitesBeforeMax d ρ = T.card := rfl
          have hs : countImgActiveSitesBeforeMax d (dHat d α).burgeTranspose = S.card :=
            countImgActiveSitesBeforeMax_dHat_eq_filter d (r + 1) α
          rw [ht, hs]
          by_cases hu : u₀.val < j₀.val
          · have hsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
              ⟨fun k hk ↦ let hk' := (Finset.mem_filter.mp hk).2
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.1.trans hu.le, hk'.2⟩,
              fun heq ↦ hu.not_ge <| by
                have hjS : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj₀_img⟩
                rw [← heq, Finset.mem_filter] at hjS; exact hjS.2.1⟩
            exact iff_of_true (Or.inl hu)
              (Nat.lt_of_lt_of_le (Finset.card_lt_card hsub) (Nat.le_add_right _ _))
          · have hju := Nat.not_lt.mp hu
            have hsum : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card
              fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hk).2.1.trans hju, (Finset.mem_filter.mp hk).2.2⟩
            let C := (Finset.univ : Finset (Fin (r + 1))).filter fun i ↦
              j₀.val ≤ i.val ∧ i < u₀ ∧ IsDActive d ρ (ρ i)
            have hgt0 : ∀ k ∈ T \ S, j₀.val < k.val := fun k hk ↦ by_contra fun hle ↦
              let hk' := Finset.mem_sdiff.mp hk
              hk'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Nat.not_lt.mp hle, (Finset.mem_filter.mp hk'.1).2.2⟩)
            have hC : (T \ S).card = C.card := Finset.card_bij
              (fun k hk ↦ ⟨k.val - 1, by
                have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2.1
                have := u₀.isLt; omega⟩)
              (fun k hk ↦ by
                have hk_gt := hgt0 k hk; rw [Finset.mem_sdiff, Finset.mem_filter] at hk
                let i : Fin (r + 1) := ⟨k.val - 1, by have := u₀.isLt; omega⟩
                have hact := (isDFishburnActiveSite_succ d ρ i).mp ((ih_site ρ hρ_mem i.succ).mpr
                  ((Fin.ext (by simp [i]; omega) : k = i.succ) ▸ hk.1.2.2))
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega,
                  Fin.lt_def.mpr (by simp; omega), hact⟩)
              (fun a ha b hb hab ↦ by
                have := hgt0 a ha; have := hgt0 b hb
                have hv := congrArg Fin.val hab; exact Fin.ext (by dsimp only at hv; omega))
              (fun i hi ↦ let hi' := (Finset.mem_filter.mp hi).2
                ⟨i.succ, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2.1,
                  (ih_site ρ hρ_mem i.succ).mp ((isDFishburnActiveSite_succ d ρ i).mpr hi'.2.2)⟩,
                  fun hS ↦ by have := (Finset.mem_filter.mp hS).2.1; change i.val + 1 ≤ _ at this
                              omega⟩, Fin.ext (by simp)⟩)
            simp only [hu, false_or]; dsimp only [C] at hC; rw [← hsum, hC]; omega
        · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (lt_of_le_of_lt (Fin.zero_le _) hx_gt).ne'
          have hk_gt : j₀ < k := Fin.succ_lt_succ_iff.mp hx_gt'
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (lt_of_le_of_lt (Fin.zero_le j₀) hk_gt).ne'
          have hf := hfish_succ i
          rw [Fin.succAbove_of_le_castSucc j₀ i (Nat.lt_succ_iff.mp hk_gt)] at hf
          exact hf.trans
            ((ih_site ρ hρ_mem i.succ).trans (actsites_imgd_common_gt d (r + 1) α hk_gt).symm)

theorem imgDFishburn_eq_isDFishburn (d n : ℕ) :
    imgDFishburn d n = {π : Equiv.Perm (Fin n) | IsDFishburn d π} := (act_iff d n).1

theorem isDFishburnActiveSite_iff_isImgActiveSite (d n : ℕ) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ imgDFishburn d n) (j : Fin (n + 1)) :
    IsDFishburnActiveSite d π j ↔ IsImgActiveSite d π j := (act_iff d n).2 π hπ j

theorem dActiveSiteList_eq_imgActiveSiteList (d n : ℕ) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ imgDFishburn d n) : dActiveSiteList d π = imgActiveSiteList d π :=
  List.filter_congr fun j _ ↦
    decide_eq_decide.mpr (isDFishburnActiveSite_iff_isImgActiveSite d n hπ j)

/-- Theorem `\label{dfish_thm}` (`mda.tex:2889-2894`): the recursive $d$-Fishburn insertion map
$\Phi_d$ equals $T \circ \hat{\phantom{a}}_d$ for all `d, n`. -/
theorem fishburnInsertion_eq_burgeTranspose_dHat (d n : ℕ) (α : DAscentSeq d n) :
    fishburnInsertion d α = (dHat d α).burgeTranspose := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    conv_lhs => rw [((dAscentSeqSuccEquiv d m).symm_apply_apply α).symm]
    rw [fishburnInsertion_snoc, ih, dActiveSiteList_eq_imgActiveSiteList d m
      (mem_imgDFishburn_iff.mpr ⟨(dAscentSeqSuccEquiv d m α).1, rfl⟩)]
    exact (act_sites_pos d m α).symm

/-- Bijection $\mathcal{A}_{d, n} \simeq \mathcal{F}_{d, n}$ realized by $\Phi_d = T \circ
\hat{\phantom{a}}_d$ (`mda.tex:2889-2894`). -/
def dAscentEquivDFishburn (d n : ℕ) :
    DAscentSeq d n ≃ {π : Equiv.Perm (Fin n) // IsDFishburn d π} :=
  (imgDFishburnEquiv d n).trans
    (Equiv.subtypeEquivRight fun π ↦ by rw [imgDFishburn_eq_isDFishburn d n]; rfl)

@[simp, grind =] theorem coe_dAscentEquivDFishburn_apply (d n : ℕ) (α : DAscentSeq d n) :
    (dAscentEquivDFishburn d n α).1 = fishburnInsertion d α := by
  change (imgDFishburnEquiv d n α).1 = fishburnInsertion d α
  rw [coe_imgDFishburnEquiv_apply, fishburnInsertion_eq_burgeTranspose_dHat]

theorem card_dFishburn (d n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) // IsDFishburn d π} = Fintype.card (DAscentSeq d n) :=
  Fintype.card_congr (dAscentEquivDFishburn d n).symm

end Papers.arxiv_2406_12610
