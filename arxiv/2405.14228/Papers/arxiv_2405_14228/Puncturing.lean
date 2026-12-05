module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14228.KendallSpace

/-!
# Permutation Puncturing, Inversion Slices, and Support Decomposition (`arXiv:2405.14228v1`)

This module formalizes general $S$-puncturing, inversion-set slices, the index compression map
$\psi_i$, single-coordinate puncturing, and the inversion-count decomposition under
singleton-complement puncturing from Section 3 (`lines 159–212`) of Benjamin Jany and Alberto
Ravagnani, *$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`).

## Main declarations

* `Papers.arxiv_2405_14228.puncturePerm`, `Papers.arxiv_2405_14228.eq_puncturePerm_of_lt_iff`,
  `Papers.arxiv_2405_14228.punctureCode`, `Papers.arxiv_2405_14228.example_punct_fin_six`:
  $S$-puncturing of permutations and codes, order-characterization uniqueness, and concrete
  verification on `Fin 6`.
* `Papers.arxiv_2405_14228.permInvSetLt`, `Papers.arxiv_2405_14228.permInvSetGt`,
  `Papers.arxiv_2405_14228.permInvSetAt`, `Papers.arxiv_2405_14228.permInvSetNe`,
  `Papers.arxiv_2405_14228.psiMap`, `Papers.arxiv_2405_14228.punctureErase`:
  inversion-set slices at value `i`, order-preserving index compression $\psi_i$, and
  single-coordinate puncturing `punctureErase i σ`.
* `Papers.arxiv_2405_14228.puncturePerm_erase_eq`,
  `Papers.arxiv_2405_14228.punctureCode_erase_eq_image_permCongr`,
  `Papers.arxiv_2405_14228.card_permInvSet_punctureErase`,
  `Papers.arxiv_2405_14228.card_permInvSet_puncturePerm_erase`:
  bridge between `puncturePerm (Finset.univ.erase i)` and `punctureErase i`, and inversion-count
  decomposition under single-coordinate puncturing.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 3, `lines 165–212`):
  - Definition (`lines 165–171`): `puncturePerm`, `puncturePerm_lt_iff`,
    `eq_puncturePerm_of_lt_iff`, `punctureCode`
  - Example (`\label{ex:punct}`, `lines 175–177`): `example_punct_fin_six`
  - Notation (`lines 182–197`): `permInvSetLt`, `permInvSetGt`, `permInvSetAt`, `permInvSetNe`,
    `psiMap`
  - Lemma (`\label{lem:supportpuncture}`, `lines 201–204`): `card_permInvSet_punctureErase`,
    `card_permInvSet_puncturePerm_erase`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section GeneralPuncturing

variable {n : ℕ}

/-- Two permutations on `Fin m` agreeing in their pairwise strict order relations are equal. -/
theorem eq_of_lt_iff_lt {m : ℕ} {σ τ : Perm (Fin m)}
    (h : ∀ k l : Fin m, σ k < σ l ↔ τ k < τ l) : σ = τ := by
  ext x
  have hc : (Finset.univ.filter fun j : Fin m ↦ σ j < σ x).card =
      (Finset.univ.filter fun j : Fin m ↦ τ j < τ x).card := by
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h j x
  have hcard : ∀ (ρ : Perm (Fin m)) (y : Fin m),
      (Finset.univ.filter fun j : Fin m ↦ ρ j < ρ y).card = (ρ y).val := by
    intro ρ y
    have himg : (Finset.univ.filter fun j : Fin m ↦ ρ j < ρ y) =
        (Finset.univ.filter fun z : Fin m ↦ z < ρ y).map ρ.symm.toEmbedding := by
      ext j
      simp [Finset.mem_map_equiv]
    rw [himg, Finset.card_map]
    simp_rw [Fin.lt_def]
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (ρ y).isLt.le]
  rw [hcard σ x, hcard τ x] at hc
  exact hc

/-- The $S$-puncturing $\sigma|_S \in \mathfrak{S}_{|S|}$ of `σ : Perm (Fin n)` onto a subset
`S : Finset (Fin n)`: the unique permutation of `Fin S.card` preserving the relative order of the
entries `σ i₁, ..., σ i_s` for `i₁ < ... < i_s` in `S`. -/
noncomputable def puncturePerm (S : Finset (Fin n)) (σ : Perm (Fin n)) : Perm (Fin S.card) :=
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let T : Finset (Fin n) := S.image σ
  have hT : T.card = S.card := Finset.card_image_of_injective S σ.injective
  let eT : Fin S.card ≃o T := T.orderIsoOfFin hT
  Equiv.ofBijective
    (fun j : Fin S.card ↦ eT.symm ⟨σ (eS j).1, Finset.mem_image_of_mem σ (eS j).2⟩)
    ((Finite.injective_iff_bijective (f := fun j : Fin S.card ↦
      eT.symm ⟨σ (eS j).1, Finset.mem_image_of_mem σ (eS j).2⟩)).mp fun j₁ j₂ hj ↦ by
      have hsub := eT.symm.injective hj
      exact eS.injective (Subtype.ext (σ.injective (congrArg Subtype.val hsub))))

/-- Order-preservation characterization of `puncturePerm`:
`puncturePerm S σ j < puncturePerm S σ l ↔ σ (S.orderIsoOfFin rfl j).1 <
σ (S.orderIsoOfFin rfl l).1`. -/
@[simp, grind =]
theorem puncturePerm_lt_iff (S : Finset (Fin n)) (σ : Perm (Fin n)) (j l : Fin S.card) :
    puncturePerm S σ j < puncturePerm S σ l ↔
      σ (S.orderIsoOfFin rfl j).1 < σ (S.orderIsoOfFin rfl l).1 := by
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let T : Finset (Fin n) := S.image σ
  have hT : T.card = S.card := Finset.card_image_of_injective S σ.injective
  let eT : Fin S.card ≃o T := T.orderIsoOfFin hT
  change eT.symm ⟨σ (eS j).1, _⟩ < eT.symm ⟨σ (eS l).1, _⟩ ↔ _
  exact eT.symm.lt_iff_lt

/-- Uniqueness of `puncturePerm S σ`: any permutation on `Fin S.card` matching the pairwise
relative order of `σ` along `S.orderIsoOfFin rfl` equals `puncturePerm S σ`. -/
theorem eq_puncturePerm_of_lt_iff {S : Finset (Fin n)} {σ : Perm (Fin n)} {τ : Perm (Fin S.card)}
    (h : ∀ j l : Fin S.card,
      τ j < τ l ↔ σ (S.orderIsoOfFin rfl j).1 < σ (S.orderIsoOfFin rfl l).1) :
    τ = puncturePerm S σ :=
  eq_of_lt_iff_lt fun j l ↦ (h j l).trans (puncturePerm_lt_iff S σ j l).symm

/-- The $S$-puncturing `C|_S = {σ|_S | σ ∈ C}` of a code `C : Finset (Perm (Fin n))`. -/
noncomputable def punctureCode (S : Finset (Fin n)) (C : Finset (Perm (Fin n))) :
    Finset (Perm (Fin S.card)) :=
  C.image (puncturePerm S)

/-- Unfolding equation for `punctureCode`. -/
theorem punctureCode_def (S : Finset (Fin n)) (C : Finset (Perm (Fin n))) :
    punctureCode S C = C.image (puncturePerm S) := by rfl

/-- Membership characterization for `punctureCode S C`. -/
@[simp, grind =]
theorem mem_punctureCode_iff {S : Finset (Fin n)} {C : Finset (Perm (Fin n))}
    {τ : Perm (Fin S.card)} :
    τ ∈ punctureCode S C ↔ ∃ σ ∈ C, puncturePerm S σ = τ := by
  exact Finset.mem_image

/-- Puncturing never increases code cardinality. -/
theorem punctureCode_card_le (S : Finset (Fin n)) (C : Finset (Perm (Fin n))) :
    (punctureCode S C).card ≤ C.card := by
  exact Finset.card_image_le

/-- Concrete verification of puncturing on `Fin 6`: for `σ = [5, 0, 2, 4, 1, 3]`
(`[6, 1, 3, 5, 2, 4]` in $1$-based notation) and `S = {2, 4, 5}` (`{3, 5, 6}`), `puncturePerm S σ`
equals `Equiv.swap 0 1` (`[1, 0, 2]`, i.e., `[2, 1, 3]`). -/
theorem example_punct_fin_six :
    let σ : Perm (Fin 6) :=
      Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 5 * Equiv.swap 3 4 * Equiv.swap 4 5
    let S : Finset (Fin 6) := {2, 4, 5}
    (σ 0 = 5 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 4 ∧ σ 4 = 1 ∧ σ 5 = 3) ∧
      ∃ hS : S.card = 3,
        Equiv.permCongr (finCongr hS) (puncturePerm S σ) = Equiv.swap (0 : Fin 3) 1 := by
  classical
  let σ : Perm (Fin 6) :=
    Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 5 * Equiv.swap 3 4 * Equiv.swap 4 5
  let S : Finset (Fin 6) := {2, 4, 5}
  have hentries : σ 0 = 5 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 4 ∧ σ 4 = 1 ∧ σ 5 = 3 := by decide
  have hS : S.card = 3 := by decide
  refine ⟨hentries, hS, ?_⟩
  let g₁ : Fin S.card ≃o Fin 3 := { toEquiv := finCongr hS, map_rel_iff' := @fun _ _ ↦ Iff.rfl }
  let f : Fin 3 → S := fun k ↦
    if k = 0 then ⟨2, by decide⟩ else if k = 1 then ⟨4, by decide⟩ else ⟨5, by decide⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide, fun y ↦ ?_⟩
    rcases y with ⟨y, hy⟩
    fin_cases y <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact ⟨0, rfl⟩
    · exact absurd hy (by decide)
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let g₂ : Fin 3 ≃o S :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := @fun a b ↦ by
        change f a ≤ f b ↔ a ≤ b
        fin_cases a <;> fin_cases b <;> decide }
  have huniq : S.orderIsoOfFin rfl = g₁.trans g₂ := Subsingleton.elim _ _
  have hval : ∀ k : Fin 3, σ (S.orderIsoOfFin rfl (finCongr hS.symm k)).1 =
      if k = 0 then 2 else if k = 1 then 1 else 3 := by
    intro k
    have hk := congrArg (fun (e : Fin S.card ≃o S) ↦ (e (finCongr hS.symm k)).1) huniq
    change (S.orderIsoOfFin rfl (finCongr hS.symm k)).1 = (f k).1 at hk
    rw [hk]
    fin_cases k
    · exact hentries.2.2.1
    · exact hentries.2.2.2.2.1
    · exact hentries.2.2.2.2.2
  apply eq_of_lt_iff_lt
  intro k l
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Fin.lt_def, Fin.lt_def]
  change ((puncturePerm S σ) ((finCongr hS.symm) k)).val <
      ((puncturePerm S σ) ((finCongr hS.symm) l)).val ↔ _
  rw [← Fin.lt_def, puncturePerm_lt_iff, hval k, hval l]
  fin_cases k <;> fin_cases l <;> decide

end GeneralPuncturing

section SingleCoordinatePuncturing

variable {n : ℕ}

/-- The subset $I_{\sigma, <i} = \{(i, j) \in I_\sigma\}$ of inversions of `σ` with first
coordinate `i`. -/
def permInvSetLt (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n × Fin n) :=
  (permInvSet σ).filter fun p ↦ p.1 = i

/-- Unfolding equation for `permInvSetLt`. -/
theorem permInvSetLt_def (σ : Perm (Fin n)) (i : Fin n) :
    permInvSetLt σ i = (permInvSet σ).filter fun p ↦ p.1 = i := by rfl

/-- Membership characterization for `permInvSetLt σ i`. -/
@[simp, grind =]
theorem mem_permInvSetLt_iff {σ : Perm (Fin n)} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ permInvSetLt σ i ↔ p ∈ permInvSet σ ∧ p.1 = i := by
  simp [permInvSetLt_def]

/-- The subset $I_{\sigma, >i} = \{(j, i) \in I_\sigma\}$ of inversions of `σ` with second
coordinate `i`. -/
def permInvSetGt (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n × Fin n) :=
  (permInvSet σ).filter fun p ↦ p.2 = i

/-- Unfolding equation for `permInvSetGt`. -/
theorem permInvSetGt_def (σ : Perm (Fin n)) (i : Fin n) :
    permInvSetGt σ i = (permInvSet σ).filter fun p ↦ p.2 = i := by rfl

/-- Membership characterization for `permInvSetGt σ i`. -/
@[simp, grind =]
theorem mem_permInvSetGt_iff {σ : Perm (Fin n)} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ permInvSetGt σ i ↔ p ∈ permInvSet σ ∧ p.2 = i := by
  simp [permInvSetGt_def]

/-- The subset $I_{\sigma, i} = I_{\sigma, <i} \cup I_{\sigma, >i}$ of inversions of `σ` involving
value `i`. -/
def permInvSetAt (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n × Fin n) :=
  permInvSetLt σ i ∪ permInvSetGt σ i

/-- Unfolding equation for `permInvSetAt`. -/
theorem permInvSetAt_def (σ : Perm (Fin n)) (i : Fin n) :
    permInvSetAt σ i = permInvSetLt σ i ∪ permInvSetGt σ i := by rfl

/-- Membership characterization for `permInvSetAt σ i`. -/
@[simp, grind =]
theorem mem_permInvSetAt_iff {σ : Perm (Fin n)} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ permInvSetAt σ i ↔ p ∈ permInvSet σ ∧ (p.1 = i ∨ p.2 = i) := by
  simp only [permInvSetAt_def, Finset.mem_union, mem_permInvSetLt_iff, mem_permInvSetGt_iff]
  tauto

/-- The subset $I_{\sigma, \neq i} = I_\sigma \setminus I_{\sigma, i}$ of inversions of `σ` not
involving value `i`. -/
def permInvSetNe (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n × Fin n) :=
  permInvSet σ \ permInvSetAt σ i

/-- Unfolding equation for `permInvSetNe`. -/
theorem permInvSetNe_def (σ : Perm (Fin n)) (i : Fin n) :
    permInvSetNe σ i = permInvSet σ \ permInvSetAt σ i := by rfl

/-- Membership characterization for `permInvSetNe σ i`. -/
@[simp, grind =]
theorem mem_permInvSetNe_iff {σ : Perm (Fin n)} {i : Fin n} {p : Fin n × Fin n} :
    p ∈ permInvSetNe σ i ↔ p ∈ permInvSet σ ∧ p.1 ≠ i ∧ p.2 ≠ i := by
  simp only [permInvSetNe_def, Finset.mem_sdiff, mem_permInvSetAt_iff]
  tauto

/-- `permInvSetAt σ i` is a subset of `permInvSet σ`. -/
theorem permInvSetAt_subset_permInvSet (σ : Perm (Fin n)) (i : Fin n) :
    permInvSetAt σ i ⊆ permInvSet σ := fun _ hp ↦ (mem_permInvSetAt_iff.mp hp).1

/-- Cardinality of `permInvSetNe σ i` as `(permInvSet σ).card - (permInvSetAt σ i).card`. -/
theorem card_permInvSetNe_eq (σ : Perm (Fin n)) (i : Fin n) :
    (permInvSetNe σ i).card = (permInvSet σ).card - (permInvSetAt σ i).card := by
  exact Finset.card_sdiff_of_subset (permInvSetAt_subset_permInvSet σ i)

/-- The order-preserving index compression $\psi_i : (\mathrm{Fin}\,(n + 1) \setminus \{i\}) \to
\mathrm{Fin}\,n$ sending $j < i$ to $j$ and $j > i$ to $j - 1$. -/
def psiMap (i j : Fin (n + 1)) (hj : j ≠ i) : Fin n :=
  if _ : j < i then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by omega⟩

/-- Underlying natural-number value of `psiMap i j hj`. -/
theorem val_psiMap (i j : Fin (n + 1)) (hj : j ≠ i) :
    (psiMap i j hj).val = if j < i then j.val else j.val - 1 := by
  dsimp [psiMap]
  split_ifs <;> rfl

/-- `psiMap i` is a left inverse to `i.succAbove`. -/
@[simp, grind =]
theorem psiMap_succAbove (i : Fin (n + 1)) (k : Fin n) :
    psiMap i (i.succAbove k) (Fin.succAbove_ne i k) = k := by
  apply Fin.ext
  rw [val_psiMap]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    split_ifs with hlt
    · rfl
    · exact (hlt (by simpa [Fin.lt_def] using h)).elim
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    have hle : i ≤ k.succ := le_trans h (Fin.castSucc_le_succ k)
    split_ifs with hlt
    · exact (not_lt.mpr hle hlt).elim
    · simp

/-- `i.succAbove` is a left inverse to `psiMap i` away from `i`. -/
@[simp, grind =]
theorem succAbove_psiMap (i j : Fin (n + 1)) (hj : j ≠ i) :
    i.succAbove (psiMap i j hj) = j := by
  apply Fin.ext
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hcast : (psiMap i j hj).castSucc < i := by
      rw [Fin.lt_def, Fin.val_castSucc, val_psiMap]
      split_ifs with h
      · exact Fin.lt_def.mp hlt
      · exact (h hlt).elim
    rw [Fin.succAbove_of_castSucc_lt _ _ hcast, Fin.val_castSucc, val_psiMap]
    split_ifs with h
    · rfl
    · exact (h hlt).elim
  · have hle : i ≤ (psiMap i j hj).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, val_psiMap]
      split_ifs with h
      · exact (not_lt.mpr hgt.le h).elim
      · have := Fin.lt_def.mp hgt
        omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, val_psiMap]
    split_ifs with h
    · exact (not_lt.mpr hgt.le h).elim
    · have := Fin.lt_def.mp hgt
      omega

/-- `psiMap i` strictly preserves and reflects `<` away from `i`. -/
theorem psiMap_lt_psiMap_iff {i j₁ j₂ : Fin (n + 1)} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) :
    psiMap i j₁ hj₁ < psiMap i j₂ hj₂ ↔ j₁ < j₂ := by
  rw [← Fin.succAbove_lt_succAbove_iff (p := i), succAbove_psiMap, succAbove_psiMap]

/-- `psiMap i` is injective on `{j : Fin (n + 1) | j ≠ i}`. -/
theorem psiMap_eq_psiMap_iff {i j₁ j₂ : Fin (n + 1)} (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) :
    psiMap i j₁ hj₁ = psiMap i j₂ hj₂ ↔ j₁ = j₂ := by
  constructor
  · intro h
    have := congrArg i.succAbove h
    rwa [succAbove_psiMap, succAbove_psiMap] at this
  · intro h
    subst h
    rfl

/-- Single-coordinate puncturing of `σ : Perm (Fin (n + 1))` at position `i : Fin (n + 1)`,
producing a permutation in `Perm (Fin n)` by deleting position `i` and value `σ i`. -/
def punctureErase (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) : Perm (Fin n) where
  toFun k := psiMap (σ i) (σ (i.succAbove k)) (σ.injective.ne (Fin.succAbove_ne i k))
  invFun y := psiMap i (σ.symm ((σ i).succAbove y))
    (fun h ↦ Fin.succAbove_ne (σ i) y (by simpa using congrArg σ h))
  left_inv k := by
    dsimp only
    refine ((psiMap_eq_psiMap_iff _ (Fin.succAbove_ne i k)).mpr ?_).trans (psiMap_succAbove i k)
    rw [succAbove_psiMap, σ.symm_apply_apply]
  right_inv y := by
    dsimp only
    refine ((psiMap_eq_psiMap_iff _ (Fin.succAbove_ne (σ i) y)).mpr ?_).trans
      (psiMap_succAbove (σ i) y)
    rw [succAbove_psiMap, σ.apply_symm_apply]

/-- Evaluation formula for `punctureErase i σ k`. -/
@[simp, grind =]
theorem punctureErase_apply (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) (k : Fin n) :
    punctureErase i σ k =
      psiMap (σ i) (σ (i.succAbove k)) (σ.injective.ne (Fin.succAbove_ne i k)) := by rfl

/-- Evaluation formula for `(punctureErase i σ).symm y`. -/
@[simp, grind =]
theorem punctureErase_symm_apply (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) (y : Fin n) :
    (punctureErase i σ).symm y =
      psiMap i (σ.symm ((σ i).succAbove y))
        (fun h ↦ Fin.succAbove_ne (σ i) y (by simpa using congrArg σ h)) := by rfl

/-- Evaluation formula for `(punctureErase i σ)⁻¹ y`. -/
@[simp, grind =]
theorem punctureErase_inv_apply (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) (y : Fin n) :
    (punctureErase i σ)⁻¹ y =
      psiMap i (σ⁻¹ ((σ i).succAbove y))
        (fun h ↦ Fin.succAbove_ne (σ i) y (by simpa using congrArg σ h)) := by rfl

/-- Relative-order characterization of `punctureErase i σ` via `i.succAbove`. -/
@[grind =]
theorem punctureErase_lt_iff (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) (k l : Fin n) :
    punctureErase i σ k < punctureErase i σ l ↔ σ (i.succAbove k) < σ (i.succAbove l) := by
  rw [punctureErase_apply, punctureErase_apply, psiMap_lt_psiMap_iff]

/-- Single-coordinate puncturing fixes the identity permutation. -/
@[simp, grind =]
theorem punctureErase_one (i : Fin (n + 1)) : punctureErase i (1 : Perm (Fin (n + 1))) = 1 := by
  ext k
  rw [← Fin.ext_iff, punctureErase_apply]
  simp only [Perm.coe_one, id_eq]
  rw [psiMap_succAbove]

/-- `punctureErase i` is injective on permutations taking the same value at position `i`. -/
theorem punctureErase_injective_of_apply_eq {i : Fin (n + 1)} {σ τ : Perm (Fin (n + 1))}
    (happly : σ i = τ i) (hp : punctureErase i σ = punctureErase i τ) : σ = τ := by
  ext x
  by_cases hx : x = i
  · subst hx; exact congrArg Fin.val happly
  · have hpk := congrFun (congrArg DFunLike.coe hp) (psiMap i x hx)
    rw [punctureErase_apply, punctureErase_apply] at hpk
    have h1 := congrArg (σ i).succAbove hpk
    have hs1 : i.succAbove (psiMap i x hx) = x := succAbove_psiMap i x hx
    have hL : (σ i).succAbove (psiMap (σ i) (σ (i.succAbove (psiMap i x hx)))
        (σ.injective.ne (Fin.succAbove_ne i (psiMap i x hx)))) = σ x := by
      rw [succAbove_psiMap, hs1]
    have hR : (τ i).succAbove (psiMap (τ i) (τ (i.succAbove (psiMap i x hx)))
        (τ.injective.ne (Fin.succAbove_ne i (psiMap i x hx)))) = τ x := by
      rw [succAbove_psiMap, hs1]
    have hR' : (σ i).succAbove (psiMap (τ i) (τ (i.succAbove (psiMap i x hx)))
        (τ.injective.ne (Fin.succAbove_ne i (psiMap i x hx)))) = τ x := by
      simpa only [happly] using hR
    rw [hL, hR'] at h1
    exact congrArg Fin.val h1

/-- Exact identification between `puncturePerm (Finset.univ.erase i) σ` and `punctureErase i σ`
up to the canonical cardinality cast `finCongr`. -/
theorem puncturePerm_erase_eq (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) :
    puncturePerm (Finset.univ.erase i) σ =
      Equiv.permCongr
        (finCongr (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]))
        (punctureErase i σ) := by
  set S : Finset (Fin (n + 1)) := Finset.univ.erase i
  have hScard : S.card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have heS : ∀ k : Fin S.card, (S.orderIsoOfFin rfl k).1 = i.succAbove (finCongr hScard k) := by
    let g₁ : Fin S.card ≃o Fin n :=
      { toEquiv := finCongr hScard
        map_rel_iff' := @fun _ _ ↦ Iff.rfl }
    let g₂ : Fin n ≃o S :=
      { toEquiv :=
          { toFun := fun j ↦ ⟨i.succAbove j, Finset.mem_erase.mpr
              ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩⟩
            invFun := fun x ↦ psiMap i x.1 (Finset.mem_erase.mp x.2).1
            left_inv := fun j ↦ psiMap_succAbove i j
            right_inv := fun x ↦ Subtype.ext (succAbove_psiMap i x.1 _) }
        map_rel_iff' := @fun a b ↦ Fin.succAbove_le_succAbove_iff }
    let g : Fin S.card ≃o S := g₁.trans g₂
    have huniq : S.orderIsoOfFin rfl = g := Subsingleton.elim _ _
    intro k
    have hk := congrArg (fun (e : Fin S.card ≃o S) ↦ (e k).1) huniq
    change (S.orderIsoOfFin rfl k).1 = i.succAbove ((finCongr hScard) k)
    exact hk
  apply eq_of_lt_iff_lt
  intro k l
  rw [puncturePerm_lt_iff, heS k, heS l, Equiv.permCongr_apply, Equiv.permCongr_apply]
  change _ ↔ ((finCongr hScard.symm) ((punctureErase i σ) ((finCongr hScard) k))) <
    ((finCongr hScard.symm) ((punctureErase i σ) ((finCongr hScard) l)))
  rw [Fin.lt_def, Fin.lt_def]
  change σ (i.succAbove ((finCongr hScard) k)) < σ (i.succAbove ((finCongr hScard) l)) ↔
    ((punctureErase i σ) ((finCongr hScard) k)).val <
      ((punctureErase i σ) ((finCongr hScard) l)).val
  rw [← Fin.lt_def, punctureErase_lt_iff]

private lemma permInvSet_punctureErase_map (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) :
    (permInvSet (punctureErase i σ)).card = (permInvSetNe σ (σ i)).card := by
  classical
  set j := σ i
  refine Finset.card_bij (fun p _ ↦ (j.succAbove p.1, j.succAbove p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rcases mem_permInvSet_iff.mp hp with ⟨hba, hinv⟩
    dsimp only at hba hinv
    rw [mem_permInvSetNe_iff, mem_permInvSet_iff]
    have h1 : j.succAbove b < j.succAbove a := Fin.succAbove_lt_succAbove_iff.mpr hba
    have h2 : σ⁻¹ (j.succAbove a) < σ⁻¹ (j.succAbove b) := by
      rw [punctureErase_inv_apply, punctureErase_inv_apply, psiMap_lt_psiMap_iff] at hinv
      exact hinv
    exact ⟨⟨h1, h2⟩, Fin.succAbove_ne j a, Fin.succAbove_ne j b⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    exact Prod.ext (Fin.succAbove_right_injective (Prod.ext_iff.mp h).1)
      (Fin.succAbove_right_injective (Prod.ext_iff.mp h).2)
  · intro ⟨s, l⟩ hp
    rcases mem_permInvSetNe_iff.mp hp with ⟨hs, hsne, hlne⟩
    rcases mem_permInvSet_iff.mp hs with ⟨hls, hσinv⟩
    dsimp only at hls hσinv hsne hlne
    refine ⟨(psiMap j s hsne, psiMap j l hlne), mem_permInvSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (psiMap_lt_psiMap_iff hlne hsne).mpr hls
    · dsimp only
      rw [punctureErase_inv_apply, punctureErase_inv_apply, psiMap_lt_psiMap_iff,
        succAbove_psiMap, succAbove_psiMap]
      exact hσinv
    · ext <;> simp [succAbove_psiMap]

/-- Inversion-set cardinality under single-coordinate puncturing (`punctureErase`):
`|I_{σ|_{S_i}}| = |I_σ| - |I_{σ, σ(i)}| = |I_{σ, ≠ σ(i)}|`. -/
theorem card_permInvSet_punctureErase (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) :
    (permInvSet (punctureErase i σ)).card = (permInvSet σ).card - (permInvSetAt σ (σ i)).card ∧
      (permInvSet (punctureErase i σ)).card = (permInvSetNe σ (σ i)).card := by
  have h2 := permInvSet_punctureErase_map i σ
  exact ⟨h2.trans (card_permInvSetNe_eq σ (σ i)), h2⟩

private lemma card_permInvSet_permCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (σ : Perm (Fin m₁)) :
    (permInvSet (Equiv.permCongr (finCongr h) σ)).card = (permInvSet σ).card := by
  subst h
  have heq : Equiv.permCongr (finCongr rfl) σ = σ := by ext x; simp
  rw [heq]

/-- Inversion-set cardinality under single-coordinate puncturing (`puncturePerm` on
`Finset.univ.erase i`): `|I_{σ|_{S_i}}| = |I_σ| - |I_{σ, σ(i)}| = |I_{σ, ≠ σ(i)}|`. -/
theorem card_permInvSet_puncturePerm_erase (i : Fin (n + 1)) (σ : Perm (Fin (n + 1))) :
    (permInvSet (puncturePerm (Finset.univ.erase i) σ)).card =
        (permInvSet σ).card - (permInvSetAt σ (σ i)).card ∧
      (permInvSet (puncturePerm (Finset.univ.erase i) σ)).card =
        (permInvSetNe σ (σ i)).card := by
  rw [puncturePerm_erase_eq, card_permInvSet_permCongr]
  exact card_permInvSet_punctureErase i σ

/-- `punctureCode (Finset.univ.erase i) D` coincides with `D.image (punctureErase i)` under the
canonical cardinality equivalence `finCongr`. -/
theorem punctureCode_erase_eq_image_permCongr (i : Fin (n + 1))
    (D : Finset (Perm (Fin (n + 1)))) :
    punctureCode (Finset.univ.erase i) D =
      (D.image (punctureErase i)).image
        (Equiv.permCongr (finCongr (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]))) := by
  ext τ
  simp only [mem_punctureCode_iff, Finset.mem_image, exists_exists_and_eq_and,
    puncturePerm_erase_eq]

/-- Puncturing `D : Finset (Perm (Fin (n + 1)))` along `Finset.univ.erase i` has the same
cardinality as `D.image (punctureErase i)`. -/
theorem card_punctureCode_erase_eq (i : Fin (n + 1))
    (D : Finset (Perm (Fin (n + 1)))) :
    (punctureCode (Finset.univ.erase i) D).card = (D.image (punctureErase i)).card := by
  rw [punctureCode_erase_eq_image_permCongr]
  exact Finset.card_image_of_injective _ (Equiv.permCongr _).injective

end SingleCoordinatePuncturing

end Papers.arxiv_2405_14228
