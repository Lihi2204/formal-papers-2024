module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v2, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.GroupTheory.Coxeter.DoubleCoset
public import Papers.arxiv_2406_00963.Multigrading

import PaperLib.GroupTheory.Perm.Bruhat
import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# Parabolic Subgroups, Double Cosets, and Componentwise Bruhat Criterion

Parabolic generator sets `ι(M)` in `S_r` attached to `r`-element multisets `M : Fin r →o Fin n`,
Erratum 1 counterexamples and repaired surjective-multiset bijection (`main.tex` line 1188),
Proposition 2.2 (`\label{p:MOcosetcorr}` (i)–(iv)) relating `(M, O)`-parabolic double cosets to
monomials in `𝒜_{M, O}` and Algorithm 2.1 (`permOfExpMatrix`), Douglass's three-way equivalence
defining the double-coset Bruhat poset, and Proposition 2.3
characterizing double-coset Bruhat order via componentwise reverse order on cumulative prefix-sum
matrices `C^*`, for `arXiv:2406.00963` (`arXiv:2406.00963v2`).

## Main declarations

* Parabolic generator sets & Erratum 1: `parabolicGenSet`, `parabolicGenSet_eq_compl_partialSums`,
  `comp_eq_of_mem_parabolic`, `apply_of_mem_parabolic`, `erratum_parabolicGenSet_not_injective`,
  `erratum_parabolicGenSet_not_surjective`, `surjectiveMultisetEquivParabolic`
* `(M, O)`-double cosets & Proposition 2.2: `moDoubleCoset`,
  `isMinimalDoubleCosetRep_permOfExpMatrix`, `eq_permOfExpMatrix_of_isMinimalDoubleCosetRep`,
  `isBruhatMinimum_moDoubleCoset_permOfExpMatrix`, `permMaximalDoubleCosetRep`,
  `isBruhatMinimum_moDoubleCoset_iff_bruhatLT`, `isBruhatMaximum_moDoubleCoset_iff_bruhatLT`,
  `existsUnique_isBruhatMinimum_moDoubleCoset`, `existsUnique_isBruhatMaximum_moDoubleCoset`,
  `prop_moDoubleCoset_extremal`, `moDoubleCoset_eq_iff_permMonomial_eq`, `MODoubleCosetQuotient`,
  `mkMODoubleCosetQuotient`, `moDoubleCosetQuotientEquivExpMatrix`,
  `card_moDoubleCosetQuotient_eq_finrank`
* Double-coset Bruhat order & Douglass TFAE: `DoubleCosetBruhatLE`,
  `douglass_permDoubleCosetBruhat_tfae`, `douglass_doubleCosetBruhat_tfae`,
  `doubleCosetBruhatLE_iff_maximalRep`, `doubleCosetBruhatLE_iff_exists_bruhatLE`,
  `instPartialOrderMODoubleCosetQuotient`
* Proposition 2.3: `doubleCosetBruhatLE_iff_prefixSum_ge`,
  `doubleCosetBruhatLE_iff_prefixSum_ge_of_permMonomial_eq`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v2`):
  - `\label{eq:parabolics}` (lines 1176–1190) -> `parabolicGenSet`,
    `parabolicGenSet_eq_compl_partialSums`, `comp_eq_of_mem_parabolic`,
    `surjectiveMultisetEquivParabolic`
  - `\label{p:MOcosetcorr}` (Proposition 2.2 (i)–(iv), lines 1202–1262) ->
    `prop_moDoubleCoset_extremal`, `moDoubleCoset_eq_iff_permMonomial_eq`,
    `card_moDoubleCosetQuotient_eq_finrank`, `isBruhatMinimum_moDoubleCoset_permOfExpMatrix`,
    `eq_permOfExpMatrix_of_isMinimalDoubleCosetRep`
  - Double-coset Bruhat poset & Douglass [Lem. 2.2] (lines 1269–1287) ->
    `DoubleCosetBruhatLE`, `douglass_permDoubleCosetBruhat_tfae`,
    `douglass_doubleCosetBruhat_tfae`, `instPartialOrderMODoubleCosetQuotient`
  - `\label{p:doubleehresmann}` (Proposition 2.3, lines 1305–1319) ->
    `doubleCosetBruhatLE_iff_prefixSum_ge`,
    `doubleCosetBruhatLE_iff_prefixSum_ge_of_permMonomial_eq`

## Formalization Notes

* **Erratum 1 (`main.tex` line 1188, `arXiv:2406.00963v2`)**: The claim "the map
  `$M \mapsto \iota(M)$` is bijective" fails when multisets may omit elements of `$[n]$`
  (`erratum_parabolicGenSet_not_injective`, `erratum_parabolicGenSet_not_surjective`). Restricting
  to surjective multisets (`1 ≤ n`, `1 ≤ r`, `α_i ≥ 1`) yields an exact equivalence onto subsets
  of coboundary size `n - 1` (`surjectiveMultisetEquivParabolic`).
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Parabolic generator sets `ι(M)`, stabilization, and Erratum 1 -/

section ParabolicGenSet
variable {n r : ℕ}

/-- Parabolic generator index set `ι(M) = {j : Fin (r - 1) | m_j = m_{j+1}}`. -/
def parabolicGenSet (M : Fin r →o Fin n) : Set (Fin (r - 1)) :=
  {j : Fin (r - 1) | M (TauCeti.BraidGroup.strand j) = M (TauCeti.BraidGroup.strandSucc j)}

theorem parabolicGenSet_def (M : Fin r →o Fin n) :
    parabolicGenSet M = {j : Fin (r - 1) |
      M (TauCeti.BraidGroup.strand j) = M (TauCeti.BraidGroup.strandSucc j)} := by rfl

@[simp, grind =] theorem mem_parabolicGenSet (M : Fin r →o Fin n) (j : Fin (r - 1)) :
    j ∈ parabolicGenSet M ↔
      M (TauCeti.BraidGroup.strand j) = M (TauCeti.BraidGroup.strandSucc j) := Iff.rfl

/-- `parabolicGenSet M` is the complement in `Fin (r - 1)` of the cumulative multiplicity cutoffs
`j + 1 = ∑_{i' ≤ i} α_{i'}`. -/
theorem parabolicGenSet_eq_compl_partialSums (M : Fin r →o Fin n) :
    parabolicGenSet M = Set.univ \ {j : Fin (r - 1) |
      ∃ i : Fin n, j.val + 1 = ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i'} := by
  ext j; simp only [mem_parabolicGenSet, Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, true_and]
  have hle : TauCeti.BraidGroup.strand j ≤ TauCeti.BraidGroup.strandSucc j :=
    Fin.le_def.mpr (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])
  refine ⟨fun heq ⟨i, hi⟩ ↦ ?_, fun hno ↦ le_antisymm (M.monotone hle) ?_⟩
  · have h1 := (M_le_iff_lt_sum_Iic M (TauCeti.BraidGroup.strand j) i).mpr
      (by rw [TauCeti.BraidGroup.val_strand]; omega)
    have h2 : ¬ M (TauCeti.BraidGroup.strandSucc j) ≤ i := by
      rw [M_le_iff_lt_sum_Iic, TauCeti.BraidGroup.val_strandSucc]; omega
    exact h2 (heq ▸ h1)
  · by_contra hnot
    let i₀ : Fin n := M (TauCeti.BraidGroup.strand j)
    have h1 := (M_le_iff_lt_sum_Iic M (TauCeti.BraidGroup.strand j) i₀).mp le_rfl
    have h2 := mt (M_le_iff_lt_sum_Iic M (TauCeti.BraidGroup.strandSucc j) i₀).mpr hnot
    rw [TauCeti.BraidGroup.val_strand] at h1; rw [TauCeti.BraidGroup.val_strandSucc] at h2
    exact hno ⟨i₀, by omega⟩

private lemma apply_simple_eq_of_mem_parabolicGenSet (M : Fin r →o Fin n) {j : Fin (r - 1)}
    (hj : j ∈ parabolicGenSet M) (k : Fin r) :
    M ((TauCeti.permCoxeterSystem r).simple j k) = M k := by
  rw [mem_parabolicGenSet] at hj
  simp only [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap,
    Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Every `p` in the parabolic subgroup of `parabolicGenSet M` satisfies `M ∘ p = M`. -/
theorem comp_eq_of_mem_parabolic (M : Fin r →o Fin n) {p : Equiv.Perm (Fin r)}
    (hp : p ∈ (TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) : M ∘ p = M := by
  obtain ⟨ω, hω, hprod⟩ := (TauCeti.permCoxeterSystem r).exists_wordProd_eq_of_mem_parabolic hp
  subst hprod; clear hp
  induction ω with
  | nil => funext k; simp
  | cons j ω ih =>
    have hj := hω j List.mem_cons_self
    have hrest := ih fun j' hj' ↦ hω j' (List.mem_cons_of_mem j hj')
    funext k; simp only [Function.comp_apply, CoxeterSystem.wordProd_cons, Equiv.Perm.mul_apply,
      apply_simple_eq_of_mem_parabolicGenSet M hj]
    exact congrFun hrest k

@[simp] theorem apply_of_mem_parabolic (M : Fin r →o Fin n) {p : Equiv.Perm (Fin r)}
    (hp : p ∈ (TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) (k : Fin r) :
    M (p k) = M k := congrFun (comp_eq_of_mem_parabolic M hp) k

/-- The unrestricted map `parabolicGenSet` is not injective (`n = 2, r = 2`). -/
theorem erratum_parabolicGenSet_not_injective :
    ∃ M₁ M₂ : Fin 2 →o Fin 2, M₁ ≠ M₂ ∧ parabolicGenSet M₁ = parabolicGenSet M₂ :=
  ⟨OrderHom.const (Fin 2) 0, OrderHom.const (Fin 2) 1,
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →o Fin 2 ↦ f 0) h,
    by ext j; simp [parabolicGenSet]⟩

/-- The unrestricted map `parabolicGenSet` is not surjective (`n = 2, r = 3`). -/
theorem erratum_parabolicGenSet_not_surjective :
    ¬ Function.Surjective (parabolicGenSet (n := 2) (r := 3)) := by
  intro hsurj; obtain ⟨M, hM⟩ := hsurj ∅
  have hs0 : TauCeti.BraidGroup.strand (n := 3) 0 = 0 := Fin.ext (TauCeti.BraidGroup.val_strand 0)
  have hss0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
  have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 := Fin.ext (TauCeti.BraidGroup.val_strand 1)
  have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
  have h0 : M 0 ≠ M 1 := by
    have : (0 : Fin 2) ∉ parabolicGenSet M := by simp [hM]
    rwa [mem_parabolicGenSet, hs0, hss0] at this
  have h1 : M 1 ≠ M 2 := by
    have : (1 : Fin 2) ∉ parabolicGenSet M := by simp [hM]
    rwa [mem_parabolicGenSet, hs1, hss1] at this
  have hv0 : (M 0).val < (M 1).val := (lt_of_le_of_ne (M.monotone (by decide)) h0 : M 0 < M 1)
  have hv1 : (M 1).val < (M 2).val := (lt_of_le_of_ne (M.monotone (by decide)) h1 : M 1 < M 2)
  have hv2 := (M 2).isLt; omega

private def countBreaksLt (B : Finset (Fin (r - 1))) (m : ℕ) : ℕ :=
  (B.filter fun j : Fin (r - 1) ↦ j.val < m).card

private lemma countBreaksLt_succ (B : Finset (Fin (r - 1))) (j : Fin (r - 1)) :
    countBreaksLt B (j.val + 1) = countBreaksLt B j.val + if j ∈ B then 1 else 0 := by
  by_cases hj : j ∈ B
  · have hins : (B.filter fun j' : Fin (r - 1) ↦ j'.val < j.val + 1) =
        insert j (B.filter fun j' : Fin (r - 1) ↦ j'.val < j.val) := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      exact ⟨fun ⟨hB, hlt⟩ ↦ (Nat.lt_succ_iff.mp hlt).eq_or_lt.elim Or.inl fun h ↦ Or.inr ⟨hB, h⟩,
        fun h ↦ h.elim (fun heq ↦ ⟨Fin.ext heq ▸ hj, by omega⟩) fun ⟨hB, hlt⟩ ↦ ⟨hB, by omega⟩⟩
    rw [countBreaksLt, countBreaksLt, hins, Finset.card_insert_of_notMem (by simp)]; simp [hj]
  · have heq : (B.filter fun j' : Fin (r - 1) ↦ j'.val < j.val + 1) =
        B.filter fun j' : Fin (r - 1) ↦ j'.val < j.val := by
      ext j'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hB, hlt⟩ ↦ ⟨hB, by
          have : j'.val ≠ j.val := fun hv ↦ hj (Fin.ext hv ▸ hB); omega⟩,
        fun ⟨hB, hlt⟩ ↦ ⟨hB, by omega⟩⟩
    rw [countBreaksLt, countBreaksLt, heq]; simp [hj]

private lemma val_eq_countBreaksLt_of_surjective (hn : 1 ≤ n) (hr : 1 ≤ r) {M : Fin r →o Fin n}
    (hM : Function.Surjective M) [Fintype (parabolicGenSet M)] (k : Fin r) :
    (M k).val = countBreaksLt (Finset.univ \ (parabolicGenSet M).toFinset) k.val := by
  set B := Finset.univ \ (parabolicGenSet M).toFinset
  have h0 : (M ⟨0, hr⟩).val = 0 := by
    obtain ⟨k₀, hk₀⟩ := hM ⟨0, hn⟩
    have hle := Fin.le_def.mp
      (M.monotone (show (⟨0, hr⟩ : Fin r) ≤ k₀ from Fin.le_def.mpr (Nat.zero_le k₀.val)))
    rw [hk₀] at hle; dsimp only at hle; omega
  have hstep (j : Fin (r - 1)) : (M (TauCeti.BraidGroup.strandSucc j)).val =
      (M (TauCeti.BraidGroup.strand j)).val + if j ∈ B then 1 else 0 := by
    have hjB : j ∈ B ↔ M (TauCeti.BraidGroup.strand j) ≠ M (TauCeti.BraidGroup.strandSucc j) := by
      simp [B]
    by_cases hmem : j ∈ B
    · have hlt0 : M (TauCeti.BraidGroup.strand j) < M (TauCeti.BraidGroup.strandSucc j) :=
        lt_of_le_of_ne (M.monotone (Fin.le_def.mpr
          (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])))
          (hjB.mp hmem)
      have hlt : (M (TauCeti.BraidGroup.strand j)).val <
          (M (TauCeti.BraidGroup.strandSucc j)).val := hlt0
      have hle1 : (M (TauCeti.BraidGroup.strandSucc j)).val ≤
          (M (TauCeti.BraidGroup.strand j)).val + 1 := by
        by_contra hgt
        obtain ⟨k', hk'⟩ := hM ⟨(M (TauCeti.BraidGroup.strand j)).val + 1,
          by have := (M (TauCeti.BraidGroup.strandSucc j)).isLt; omega⟩
        rcases le_or_gt k' (TauCeti.BraidGroup.strand j) with hk'le | hk'gt
        · have hle := Fin.le_def.mp (M.monotone hk'le); rw [hk'] at hle; dsimp only at hle; omega
        · have hk'ge : TauCeti.BraidGroup.strandSucc j ≤ k' := Fin.le_def.mpr (by
            have : (TauCeti.BraidGroup.strand j).val < k'.val := hk'gt
            rw [TauCeti.BraidGroup.val_strand] at this
            rw [TauCeti.BraidGroup.val_strandSucc]; omega)
          have hge := Fin.le_def.mp (M.monotone hk'ge); rw [hk'] at hge; dsimp only at hge; omega
      simp only [hmem, ↓reduceIte]; omega
    · simp [hmem, not_ne_iff.mp (mt hjB.mpr hmem)]
  suffices ∀ m : ℕ, (hm : m < r) → (M ⟨m, hm⟩).val = countBreaksLt B m from this k.val k.isLt
  intro m; induction m with
  | zero => intro _; simp [h0, countBreaksLt]
  | succ m ih =>
    intro hm; let j : Fin (r - 1) := ⟨m, by omega⟩
    have hs : TauCeti.BraidGroup.strand j = ⟨m, by omega⟩ :=
      Fin.ext (TauCeti.BraidGroup.val_strand j)
    have hss : TauCeti.BraidGroup.strandSucc j = ⟨m + 1, hm⟩ :=
      Fin.ext (TauCeti.BraidGroup.val_strandSucc j)
    have hst := hstep j; rw [hs, hss] at hst; rw [hst, ih (by omega), countBreaksLt_succ B j]

private lemma card_sdiff_parabolicGenSet_of_surjective (hn : 1 ≤ n) (hr : 1 ≤ r)
    {M : Fin r →o Fin n} (hM : Function.Surjective M) [Fintype (parabolicGenSet M)] :
    (Finset.univ \ (parabolicGenSet M).toFinset).card = n - 1 := by
  obtain ⟨k₁, hk₁⟩ := hM ⟨n - 1, by omega⟩
  have hle := Fin.le_def.mp
    (M.monotone (show k₁ ≤ (⟨r - 1, by omega⟩ : Fin r) from Fin.le_def.mpr (by dsimp; omega)))
  rw [hk₁] at hle; dsimp only at hle
  have hlt := (M ⟨r - 1, by omega⟩).isLt
  have h := val_eq_countBreaksLt_of_surjective hn hr hM ⟨r - 1, by omega⟩
  dsimp only at h; rw [countBreaksLt, Finset.filter_true_of_mem fun j _ ↦ j.isLt] at h; omega

private def multisetOfParabolicFinset (hn : 1 ≤ n) (S : Finset (Fin (r - 1)))
    (hS : (Finset.univ \ S).card = n - 1) : Fin r →o Fin n where
  toFun k := ⟨countBreaksLt (Finset.univ \ S) k.val, by
    have hle := Finset.card_filter_le (Finset.univ \ S) (fun j : Fin (r - 1) ↦ j.val < k.val)
    rw [← countBreaksLt] at hle; omega⟩
  monotone' _ _ hk := Fin.le_def.mpr <| Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans_le hk⟩

private lemma surjective_multisetOfParabolicFinset (hn : 1 ≤ n) (hr : 1 ≤ r)
    (S : Finset (Fin (r - 1))) (hS : (Finset.univ \ S).card = n - 1) :
    Function.Surjective (multisetOfParabolicFinset hn S hS) := by
  set B := Finset.univ \ S
  have hivt : ∀ m : ℕ, m < r → ∀ y ≤ countBreaksLt B m, ∃ x ≤ m, countBreaksLt B x = y := by
    intro m; induction m with
    | zero =>
      intro _ y hy; have h0 : countBreaksLt B 0 = 0 := by simp [countBreaksLt]
      rw [h0] at hy; exact ⟨0, le_rfl, by rw [h0]; omega⟩
    | succ m ih =>
      intro hm y hy; by_cases hyle : y ≤ countBreaksLt B m
      · obtain ⟨x, hxm, hx⟩ := ih (by omega) y hyle; exact ⟨x, by omega, hx⟩
      · refine ⟨m + 1, le_rfl, ?_⟩
        have hsucc := countBreaksLt_succ B ⟨m, by omega⟩
        dsimp only at hsucc; rw [hsucc] at hy ⊢; split_ifs at hy ⊢ <;> omega
  intro i
  have hi : i.val ≤ countBreaksLt B (r - 1) := by
    rw [countBreaksLt, Finset.filter_true_of_mem fun j _ ↦ j.isLt, hS]; have := i.isLt; omega
  obtain ⟨x, hxr, hx⟩ := hivt (r - 1) (by omega) i.val hi
  exact ⟨⟨x, by omega⟩, Fin.ext hx⟩

/-- For `1 ≤ n` and `1 ≤ r`, `M ↦ parabolicGenSet M` restricts to an equivalence between surjective
`r`-element multisets `M : Fin r →o Fin n` and subsets `S : Finset (Fin (r - 1))` with
`(Finset.univ \ S).card = n - 1` (both `1 ≤ n` and `1 ≤ r` are required since `Fin 0 → Fin 1` has
no surjection). -/
noncomputable def surjectiveMultisetEquivParabolic (hn : 1 ≤ n) (hr : 1 ≤ r) :
    {M : Fin r →o Fin n // Function.Surjective M} ≃
      {S : Finset (Fin (r - 1)) // (Finset.univ \ S).card = n - 1} where
  toFun M := by
    classical
    exact ⟨(parabolicGenSet M.1).toFinset, card_sdiff_parabolicGenSet_of_surjective hn hr M.2⟩
  invFun S := ⟨multisetOfParabolicFinset hn S.1 S.2,
    surjective_multisetOfParabolicFinset hn hr S.1 S.2⟩
  left_inv M := by
    classical
    exact Subtype.ext (OrderHom.ext _ _ (funext fun k ↦
      Fin.ext (val_eq_countBreaksLt_of_surjective hn hr M.2 k).symm))
  right_inv S := by
    classical
    refine Subtype.ext (Finset.ext fun j ↦ ?_)
    rw [Set.mem_toFinset, mem_parabolicGenSet, Fin.ext_iff]
    change countBreaksLt (Finset.univ \ S.1) (TauCeti.BraidGroup.strand j).val =
      countBreaksLt (Finset.univ \ S.1) (TauCeti.BraidGroup.strandSucc j).val ↔ j ∈ S.1
    rw [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc, countBreaksLt_succ]
    by_cases hj : j ∈ S.1 <;> simp [hj]

@[simp, grind =] theorem coe_surjectiveMultisetEquivParabolic_apply (hn : 1 ≤ n) (hr : 1 ≤ r)
    (M : {M : Fin r →o Fin n // Function.Surjective M}) [Fintype (parabolicGenSet M.1)] :
    (surjectiveMultisetEquivParabolic hn hr M).1 = (parabolicGenSet M.1).toFinset := by
  ext j; simp [surjectiveMultisetEquivParabolic]

@[simp, grind =] theorem val_surjectiveMultisetEquivParabolic_symm_apply (hn : 1 ≤ n) (hr : 1 ≤ r)
    (S : {S : Finset (Fin (r - 1)) // (Finset.univ \ S).card = n - 1}) (k : Fin r) :
    (((surjectiveMultisetEquivParabolic hn hr).symm S).1 k).val =
      ((Finset.univ \ S.1).filter fun j : Fin (r - 1) ↦ j.val < k.val).card := by rfl

end ParabolicGenSet

/-! ### 2. `(M, O)`-double cosets and extremal representatives -/

section Proposition22
variable {n r : ℕ}

/-- The `(M, O)`-parabolic double coset of `w : Equiv.Perm (Fin r)`. When permutations act on
positions left-to-right `(u · v)(k) = v(u(k))` (`p · w · q = q ∘ w ∘ p`), `Equiv.Perm (Fin r)`
composes right-to-left `(q * w * p) k = q (w (p k))`, so `W_{ι(M)} · w · W_{ι(O)}` corresponds to
`DoubleCoset.doubleCoset w (parabolic (ι O)) (parabolic (ι M))`. -/
noncomputable def moDoubleCoset (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    Set (Equiv.Perm (Fin r)) :=
  DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
    ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M))

theorem moDoubleCoset_def (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    moDoubleCoset M O w = DoubleCoset.doubleCoset w
      ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
      ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) := by rfl

@[simp, grind =] theorem mem_moDoubleCoset (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    v ∈ moDoubleCoset M O w ↔
      ∃ q ∈ (TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O),
        ∃ p ∈ (TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M), v = q * w * p :=
  DoubleCoset.mem_doubleCoset

theorem self_mem_moDoubleCoset (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    w ∈ moDoubleCoset M O w := DoubleCoset.mem_doubleCoset_self _ _ w

/-- The reconstructed permutation `permOfExpMatrix M O C hC` is
`(parabolicGenSet O, parabolicGenSet M)`-minimal. -/
theorem isMinimalDoubleCosetRep_permOfExpMatrix (M O : Fin r →o Fin n)
    (C : Matrix (Fin n) (Fin n) ℕ) (hC : HasMarginals M O C) :
    (TauCeti.permCoxeterSystem r).IsMinimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) (permOfExpMatrix M O C hC) := by
  rw [CoxeterSystem.isMinimalDoubleCosetRep_iff]; refine ⟨fun i hi hd ↦ ?_, fun j hj hd ↦ ?_⟩
  · exact lt_asymm (TauCeti.isLeftDescent_permCoxeterSystem_iff.mp hd)
      (permOfExpMatrix_symm_strictMono_on_colBlock M O C hC (Fin.lt_def.mpr
        (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])) hi)
  · exact lt_asymm (TauCeti.isRightDescent_permCoxeterSystem_iff.mp hd)
      (permOfExpMatrix_strictMono_on_rowBlock M O C hC (Fin.lt_def.mpr
        (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])) hj)

private lemma eq_of_isLowerOn_of_card_eq {α : Type*} [LinearOrder α] {S A B : Finset α}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hcard : A.card = B.card)
    (hA : ∀ a ∈ A, ∀ x ∈ S, x ≤ a → x ∈ A) (hB : ∀ b ∈ B, ∀ x ∈ S, x ≤ b → x ∈ B) : A = B := by
  by_cases hsub : A ⊆ B
  · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hsub
    exact (Finset.eq_of_subset_of_card_le (fun b hbB ↦
      hA a haA b (hBS hbB) (le_of_not_gt fun hab ↦ haB (hB b hbB a (hAS haA) hab.le)))
      hcard.le).symm

private lemma eq_on_fiber_of_mono_of_card_le {m : ℕ} {f g : Fin r → Fin m} (S : Finset (Fin r))
    (hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y) (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → g x ≤ g y)
    (hcard : ∀ k : Fin m, (S.filter fun x ↦ f x ≤ k).card = (S.filter fun x ↦ g x ≤ k).card)
    {p : Fin r} (hp : p ∈ S) : f p = g p := by
  have hset (k : Fin m) : (S.filter fun x ↦ f x ≤ k) = S.filter fun x ↦ g x ≤ k :=
    eq_of_isLowerOn_of_card_eq (Finset.filter_subset _ S) (Finset.filter_subset _ S) (hcard k)
      (fun a ha x hx hxa ↦ Finset.mem_filter.mpr ⟨hx, hxa.lt_or_eq.elim
        (fun hlt ↦ (hf x hx a (Finset.mem_filter.mp ha).1 hlt).trans
          (Finset.mem_filter.mp ha).2) fun heq ↦ heq ▸ (Finset.mem_filter.mp ha).2⟩)
      (fun b hb x hx hxb ↦ Finset.mem_filter.mpr ⟨hx, hxb.lt_or_eq.elim
        (fun hlt ↦ (hg x hx b (Finset.mem_filter.mp hb).1 hlt).trans
          (Finset.mem_filter.mp hb).2) fun heq ↦ heq ▸ (Finset.mem_filter.mp hb).2⟩)
  refine le_antisymm ?_ ?_
  · have hm : p ∈ S.filter (fun x ↦ g x ≤ g p) := Finset.mem_filter.mpr ⟨hp, le_rfl⟩
    rw [← hset (g p)] at hm; exact (Finset.mem_filter.mp hm).2
  · have hm : p ∈ S.filter (fun x ↦ f x ≤ f p) := Finset.mem_filter.mpr ⟨hp, le_rfl⟩
    rw [hset (f p)] at hm; exact (Finset.mem_filter.mp hm).2

private lemma strictMono_on_block_of_forall_not_isRightDescent (M : Fin r →o Fin n)
    {d : Equiv.Perm (Fin r)}
    (hd : ∀ j ∈ parabolicGenSet M, ¬ (TauCeti.permCoxeterSystem r).IsRightDescent d j)
    {p₁ p₂ : Fin r} (hp : p₁ < p₂) (hM : M p₁ = M p₂) : d p₁ < d p₂ := by
  have hle : ∀ m : ℕ, ∀ a b : Fin r, b.val = a.val + m → M a = M b → d a ≤ d b := fun m ↦ by
    induction m with
    | zero => intro a b hab _; exact (congrArg d (Fin.ext (by omega))).le
    | succ m ih =>
      intro a b hab hMab; let j : Fin (r - 1) := ⟨a.val + m, by have := b.isLt; omega⟩
      let c : Fin r := TauCeti.BraidGroup.strand j
      have hb : TauCeti.BraidGroup.strandSucc j = b :=
        Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; dsimp [j]; omega)
      have hac : M a = M c := le_antisymm
        (M.monotone (Fin.le_def.mpr (by rw [TauCeti.BraidGroup.val_strand]; dsimp [j]; omega)))
        (hMab ▸ M.monotone
          (Fin.le_def.mpr (by rw [TauCeti.BraidGroup.val_strand]; dsimp [j]; omega)))
      have hj : j ∈ parabolicGenSet M := by rw [mem_parabolicGenSet, hb, ← hMab, ← hac]
      have hnot := mt TauCeti.isRightDescent_permCoxeterSystem_iff.mpr (hd j hj)
      rw [hb] at hnot
      exact (ih a c (by rw [TauCeti.BraidGroup.val_strand]) hac).trans (le_of_not_gt hnot)
  exact lt_of_le_of_ne (hle (p₂.val - p₁.val) p₁ p₂ (by have : p₁.val < p₂.val := hp; omega) hM)
    (d.injective.ne hp.ne)

private lemma card_filter_row_col_le (M O : Fin r →o Fin n) (u : Equiv.Perm (Fin r))
    (i j : Fin n) :
    (Finset.univ.filter fun p : Fin r ↦ M p = i ∧ O (u p) ≤ j).card =
      ∑ j' ∈ Finset.Iic j, expMatrixOfPerm M O 1 u i j' := by
  have hunion : (Finset.univ.filter fun p : Fin r ↦ M p = i ∧ O (u p) ≤ j) =
      (Finset.Iic j).biUnion fun j' ↦
        Finset.univ.filter fun p : Fin r ↦ M p = i ∧ O (u p) = j' := by ext p; simp; tauto
  rw [hunion, Finset.card_biUnion (fun j₁ _ j₂ _ hj ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hj (h1.2.symm.trans h2.2))]
  exact Finset.sum_congr rfl fun j' _ ↦ (expMatrixOfPerm_apply M O 1 u i j').symm

/-- **Uniqueness of minimal double-coset representative for an exponent matrix**: if `d` is
`(parabolicGenSet O, parabolicGenSet M)`-minimal and `expMatrixOfPerm M O 1 d = C`, then
`d = permOfExpMatrix M O C hC`. -/
theorem eq_permOfExpMatrix_of_isMinimalDoubleCosetRep (M O : Fin r →o Fin n)
    {C : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) {d : Equiv.Perm (Fin r)}
    (hd : (TauCeti.permCoxeterSystem r).IsMinimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) d)
    (hexp : expMatrixOfPerm M O 1 d = C) : d = permOfExpMatrix M O C hC := by
  set w := permOfExpMatrix M O C hC
  obtain ⟨hdL, hdR⟩ := (TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_iff.mp hd
  have hOd_eq (p : Fin r) : O (d p) = O (w p) :=
    eq_on_fiber_of_mono_of_card_le (Finset.univ.filter fun x : Fin r ↦ M x = M p)
      (fun x hx y hy hxy ↦ O.monotone (strictMono_on_block_of_forall_not_isRightDescent M hdR hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).le)
      (fun x hx y hy hxy ↦ O.monotone (permOfExpMatrix_strictMono_on_rowBlock M O C hC hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).le)
      (fun j ↦ by
        rw [Finset.filter_filter, Finset.filter_filter, card_filter_row_col_le,
          card_filter_row_col_le, hexp, expMatrixOfPerm_permOfExpMatrix M O C hC])
      (by simp)
  have hsymm_eq (q : Fin r) : d.symm q = w.symm q := by
    have hcard_inv (u : Equiv.Perm (Fin r)) (hu : ∀ x, O (u x) = O (w x)) (p : Fin r) :
        ((Finset.univ.filter fun y : Fin r ↦ O y = O q).filter fun y ↦ u.symm y ≤ p).card =
          (Finset.univ.filter fun x : Fin r ↦ O (w x) = O q ∧ x ≤ p).card := by
      rw [Finset.filter_filter]
      exact Finset.card_bij (fun y _ ↦ u.symm y)
        (fun y hy ↦ by
          obtain ⟨hyO, hle⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [← hu, Equiv.apply_symm_apply]; exact hyO, hle⟩)
        (fun _ _ _ _ h ↦ u.symm.injective h)
        (fun x hx ↦ by
          obtain ⟨hxO, hle⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨u x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hu], by simpa using hle⟩,
            by simp⟩)
    exact eq_on_fiber_of_mono_of_card_le (Finset.univ.filter fun y : Fin r ↦ O y = O q)
      (fun x hx y hy hxy ↦ (strictMono_on_block_of_forall_not_isRightDescent O
        (fun i hi ↦ mt (TauCeti.permCoxeterSystem r).isRightDescent_inv_iff.mp (hdL i hi)) hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).le)
      (fun x hx y hy hxy ↦ (permOfExpMatrix_symm_strictMono_on_colBlock M O C hC hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).le)
      (fun p ↦ (hcard_inv d hOd_eq p).trans (hcard_inv w (fun _ ↦ rfl) p).symm) (by simp)
  ext p
  exact congrArg Fin.val (d.symm.injective
    (by rw [Equiv.symm_apply_apply, hsymm_eq (w p), Equiv.symm_apply_apply]))

@[simp, grind =] theorem minimalDoubleCosetRep_permOfExpMatrix (M O : Fin r →o Fin n)
    (C : Matrix (Fin n) (Fin n) ℕ) (hC : HasMarginals M O C) :
    (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) (permOfExpMatrix M O C hC) =
      permOfExpMatrix M O C hC :=
  (isMinimalDoubleCosetRep_permOfExpMatrix M O C hC).minimalDoubleCosetRep_eq

/-- The reconstructed permutation `permOfExpMatrix M O C hC` is the unique Bruhat minimum of its
`(M, O)`-double coset. -/
theorem isBruhatMinimum_moDoubleCoset_permOfExpMatrix (M O : Fin r →o Fin n)
    (C : Matrix (Fin n) (Fin n) ℕ) (hC : HasMarginals M O C) :
    (TauCeti.permCoxeterSystem r).IsBruhatMinimum
      (moDoubleCoset M O (permOfExpMatrix M O C hC)) (permOfExpMatrix M O C hC) :=
  ((TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_iff).mpr
    (minimalDoubleCosetRep_permOfExpMatrix M O C hC).symm

@[grind =] theorem isBruhatMinimum_moDoubleCoset_permOfExpMatrix_iff (M O : Fin r →o Fin n)
    (C : Matrix (Fin n) (Fin n) ℕ) (hC : HasMarginals M O C) (u : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsBruhatMinimum
      (moDoubleCoset M O (permOfExpMatrix M O C hC)) u ↔ u = permOfExpMatrix M O C hC := by
  rw [moDoubleCoset_def, (TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_iff,
    minimalDoubleCosetRep_permOfExpMatrix]

end Proposition22

section MaximalDoubleCosetRep
variable {r : ℕ}

private lemma revPerm_mul_simple_mul_revPerm (j : Fin (r - 1)) :
    (Fin.revPerm : Equiv.Perm (Fin r)) * (TauCeti.permCoxeterSystem r).simple j * Fin.revPerm =
      (TauCeti.permCoxeterSystem r).simple j.rev := by
  have h1 : Fin.revPerm (TauCeti.BraidGroup.strand j) = TauCeti.BraidGroup.strandSucc j.rev :=
    Fin.ext (by simp [Fin.revPerm_apply, Fin.val_rev, TauCeti.BraidGroup.val_strand,
      TauCeti.BraidGroup.val_strandSucc]; omega)
  have h2 : Fin.revPerm (TauCeti.BraidGroup.strandSucc j) = TauCeti.BraidGroup.strand j.rev :=
    Fin.ext (by simp [Fin.revPerm_apply, Fin.val_rev, TauCeti.BraidGroup.val_strand,
      TauCeti.BraidGroup.val_strandSucc]; omega)
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
    Equiv.mul_swap_eq_swap_mul, mul_assoc,
    (Equiv.Perm.isLongest_revPerm r).mul_self, mul_one, h1, h2, Equiv.swap_comm]

private lemma conj_revPerm_mem_parabolic {J : Set (Fin (r - 1))} {p : Equiv.Perm (Fin r)}
    (hp : p ∈ (TauCeti.permCoxeterSystem r).parabolic J) :
    (Fin.revPerm : Equiv.Perm (Fin r)) * p * Fin.revPerm ∈
      (TauCeti.permCoxeterSystem r).parabolic (Fin.rev ⁻¹' J) := by
  obtain ⟨ω, hω, hprod⟩ := (TauCeti.permCoxeterSystem r).exists_wordProd_eq_of_mem_parabolic hp
  subst hprod; clear hp
  induction ω with
  | nil => simp [(Equiv.Perm.isLongest_revPerm r).mul_self]
  | cons j ω ih =>
    have hmul : (Fin.revPerm : Equiv.Perm (Fin r)) *
        ((TauCeti.permCoxeterSystem r).simple j * (TauCeti.permCoxeterSystem r).wordProd ω) *
        Fin.revPerm = ((Fin.revPerm : Equiv.Perm (Fin r)) *
          (TauCeti.permCoxeterSystem r).simple j * Fin.revPerm) *
          (Fin.revPerm * (TauCeti.permCoxeterSystem r).wordProd ω * Fin.revPerm) := by
      simp only [mul_assoc, (Equiv.Perm.isLongest_revPerm r).mul_mul_cancel_left]
    rw [CoxeterSystem.wordProd_cons, hmul, revPerm_mul_simple_mul_revPerm]
    exact Subgroup.mul_mem _ ((TauCeti.permCoxeterSystem r).simple_mem_parabolic
      (by simpa using hω j List.mem_cons_self))
      (ih fun j' hj' ↦ hω j' (List.mem_cons_of_mem j hj'))

private lemma mul_revPerm_mem_doubleCoset_iff (I J : Set (Fin (r - 1)))
    (u w : Equiv.Perm (Fin r)) :
    u * Fin.revPerm ∈ DoubleCoset.doubleCoset (w * Fin.revPerm)
      ((TauCeti.permCoxeterSystem r).parabolic I)
      ((TauCeti.permCoxeterSystem r).parabolic (Fin.rev ⁻¹' J)) ↔
      u ∈ DoubleCoset.doubleCoset w
        ((TauCeti.permCoxeterSystem r).parabolic I)
        ((TauCeti.permCoxeterSystem r).parabolic J) := by
  have hw0 := Equiv.Perm.isLongest_revPerm r
  have hpre : Fin.rev ⁻¹' (Fin.rev ⁻¹' J) = J := by ext j; simp
  simp only [DoubleCoset.mem_doubleCoset]
  refine ⟨fun ⟨q, hq, p', hp', heq⟩ ↦ ⟨q, hq, Fin.revPerm * p' * Fin.revPerm,
      hpre ▸ conj_revPerm_mem_parabolic hp', ?_⟩,
    fun ⟨q, hq, p, hp, heq⟩ ↦ ⟨q, hq, Fin.revPerm * p * Fin.revPerm,
      conj_revPerm_mem_parabolic hp, ?_⟩⟩
  · calc u = (u * Fin.revPerm) * Fin.revPerm := (hw0.mul_mul_cancel_right u).symm
      _ = q * (w * Fin.revPerm) * p' * Fin.revPerm := by rw [heq]
      _ = q * w * (Fin.revPerm * p' * Fin.revPerm) := by simp only [mul_assoc]
  · rw [heq]; simp only [mul_assoc, hw0.mul_mul_cancel_left]

private lemma isMinimalDoubleCosetRep_mul_revPerm_iff (I J : Set (Fin (r - 1)))
    (u : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsMinimalDoubleCosetRep I (Fin.rev ⁻¹' J) (u * Fin.revPerm) ↔
      (∀ i ∈ I, (TauCeti.permCoxeterSystem r).IsLeftDescent u i) ∧
        (∀ j ∈ J, (TauCeti.permCoxeterSystem r).IsRightDescent u j) := by
  have hw0 := Equiv.Perm.isLongest_revPerm r
  have hL (i : Fin (r - 1)) :
      ¬ (TauCeti.permCoxeterSystem r).IsLeftDescent (u * Fin.revPerm) i ↔
        (TauCeti.permCoxeterSystem r).IsLeftDescent u i := by
    rw [CoxeterSystem.isLeftDescent_iff, CoxeterSystem.isLeftDescent_iff, ← mul_assoc]
    have h1 := hw0.length_mul_add_length ((TauCeti.permCoxeterSystem r).simple i * u)
    have h2 := hw0.length_mul_add_length u
    have h3 := (TauCeti.permCoxeterSystem r).length_simple_mul u i; omega
  have hR (j : Fin (r - 1)) :
      ¬ (TauCeti.permCoxeterSystem r).IsRightDescent (u * Fin.revPerm) j ↔
        (TauCeti.permCoxeterSystem r).IsRightDescent u j.rev := by
    have hmul : u * Fin.revPerm * (TauCeti.permCoxeterSystem r).simple j =
        u * (TauCeti.permCoxeterSystem r).simple j.rev * Fin.revPerm := by
      have hs := revPerm_mul_simple_mul_revPerm j.rev
      rw [Fin.rev_rev] at hs; rw [← hs]; simp only [mul_assoc, hw0.mul_mul_cancel_left]
    rw [CoxeterSystem.isRightDescent_iff, CoxeterSystem.isRightDescent_iff, hmul]
    have h1 := hw0.length_mul_add_length (u * (TauCeti.permCoxeterSystem r).simple j.rev)
    have h2 := hw0.length_mul_add_length u
    have h3 := (TauCeti.permCoxeterSystem r).length_mul_simple u j.rev; omega
  rw [(TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_iff]
  refine and_congr (forall₂_congr fun i _ ↦ hL i)
    ⟨fun h j hj ↦ ?_, fun h j hj ↦ (hR j).mpr (h _ hj)⟩
  simpa using (hR j.rev).mp (h j.rev (by simpa using hj))

/-- Maximal `(I, J)`-double-coset representative in `Equiv.Perm (Fin r)`, obtained from
`minimalDoubleCosetRep` via right multiplication by the longest element `Fin.revPerm`. -/
noncomputable def permMaximalDoubleCosetRep (I J : Set (Fin (r - 1)))
    (w : Equiv.Perm (Fin r)) : Equiv.Perm (Fin r) :=
  (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I (Fin.rev ⁻¹' J) (w * Fin.revPerm) *
    Fin.revPerm

theorem permMaximalDoubleCosetRep_def (I J : Set (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    permMaximalDoubleCosetRep I J w =
      (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I (Fin.rev ⁻¹' J) (w * Fin.revPerm) *
        Fin.revPerm := by rfl

/-- `permMaximalDoubleCosetRep I J w` is the Bruhat maximum of the `(I, J)`-double coset of `w`. -/
theorem isBruhatMaximum_permMaximalDoubleCosetRep (I J : Set (Fin (r - 1)))
    (w : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsBruhatMaximum
      (DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic I)
        ((TauCeti.permCoxeterSystem r).parabolic J))
      (permMaximalDoubleCosetRep I J w) := by
  have hw0 := Equiv.Perm.isLongest_revPerm r
  set d := (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I (Fin.rev ⁻¹' J) (w * Fin.revPerm)
  have hd_eq : permMaximalDoubleCosetRep I J w * Fin.revPerm = d :=
    hw0.mul_mul_cancel_right d
  rw [CoxeterSystem.isBruhatMaximum_iff]
  refine ⟨(mul_revPerm_mem_doubleCoset_iff I J _ w).mp
      (hd_eq.symm ▸ (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset
        I (Fin.rev ⁻¹' J) (w * Fin.revPerm)), fun u hu ↦ ?_⟩
  have hmem := (mul_revPerm_mem_doubleCoset_iff I J u w).mpr hu
  have hmin := (TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_minimalDoubleCosetRep
    I (Fin.rev ⁻¹' J) (w * Fin.revPerm)
  exact hw0.bruhatLE_mul_iff.mp (hd_eq.symm ▸ hmin.bruhatLE hmem)

@[grind =] theorem isBruhatMaximum_doubleCoset_perm_iff (I J : Set (Fin (r - 1)))
    (w u : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsBruhatMaximum
      (DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic I)
        ((TauCeti.permCoxeterSystem r).parabolic J)) u ↔
      u = permMaximalDoubleCosetRep I J w :=
  ⟨fun h ↦ h.unique (isBruhatMaximum_permMaximalDoubleCosetRep I J w),
    fun h ↦ h ▸ isBruhatMaximum_permMaximalDoubleCosetRep I J w⟩

private lemma bruhatLT_mul_simple_iff_not_isRightDescent (u : Equiv.Perm (Fin r))
    (j : Fin (r - 1)) :
    (TauCeti.permCoxeterSystem r).BruhatLT u (u * (TauCeti.permCoxeterSystem r).simple j) ↔
      ¬ (TauCeti.permCoxeterSystem r).IsRightDescent u j := by
  rw [(TauCeti.permCoxeterSystem r).isRightDescent_iff]
  refine ⟨fun h hd ↦ by have := h.length_lt; omega, fun hnd ↦ ?_⟩
  have hlen := (TauCeti.permCoxeterSystem r).length_mul_simple u j
  exact (TauCeti.permCoxeterSystem r).bruhatLT_mul_right_of_length_lt
    ((TauCeti.permCoxeterSystem r).isReflection_simple j) (by omega)

private lemma mul_simple_bruhatLT_iff_isRightDescent (u : Equiv.Perm (Fin r)) (j : Fin (r - 1)) :
    (TauCeti.permCoxeterSystem r).BruhatLT (u * (TauCeti.permCoxeterSystem r).simple j) u ↔
      (TauCeti.permCoxeterSystem r).IsRightDescent u j := by
  conv_rhs => rw [(TauCeti.permCoxeterSystem r).isRightDescent_iff_not_isRightDescent_mul]
  rw [← bruhatLT_mul_simple_iff_not_isRightDescent,
    (TauCeti.permCoxeterSystem r).simple_mul_simple_cancel_right]

private lemma bruhatLT_simple_mul_iff_not_isLeftDescent (u : Equiv.Perm (Fin r))
    (i : Fin (r - 1)) :
    (TauCeti.permCoxeterSystem r).BruhatLT u ((TauCeti.permCoxeterSystem r).simple i * u) ↔
      ¬ (TauCeti.permCoxeterSystem r).IsLeftDescent u i := by
  rw [(TauCeti.permCoxeterSystem r).isLeftDescent_iff]
  refine ⟨fun h hd ↦ by have := h.length_lt; omega, fun hnd ↦ ?_⟩
  have hlen := (TauCeti.permCoxeterSystem r).length_simple_mul u i
  exact (TauCeti.permCoxeterSystem r).bruhatLT_mul_left_of_length_lt
    ((TauCeti.permCoxeterSystem r).isReflection_simple i) (by omega)

private lemma simple_mul_bruhatLT_iff_isLeftDescent (u : Equiv.Perm (Fin r)) (i : Fin (r - 1)) :
    (TauCeti.permCoxeterSystem r).BruhatLT ((TauCeti.permCoxeterSystem r).simple i * u) u ↔
      (TauCeti.permCoxeterSystem r).IsLeftDescent u i := by
  conv_rhs => rw [(TauCeti.permCoxeterSystem r).isLeftDescent_iff_not_isLeftDescent_mul]
  rw [← bruhatLT_simple_mul_iff_not_isLeftDescent,
    (TauCeti.permCoxeterSystem r).simple_mul_simple_cancel_left]

/-- **Douglass's 3-way double-coset Bruhat equivalence (`[Dou90, Lem. 2.2]`)** on
`Equiv.Perm (Fin r)` for arbitrary parabolic generator sets `I, J`. -/
theorem douglass_permDoubleCosetBruhat_tfae (I J : Set (Fin (r - 1)))
    (v w : Equiv.Perm (Fin r)) :
    [ (TauCeti.permCoxeterSystem r).BruhatLE
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w),
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permMaximalDoubleCosetRep I J v) (permMaximalDoubleCosetRep I J w),
      ∃ v' ∈ DoubleCoset.doubleCoset v ((TauCeti.permCoxeterSystem r).parabolic I)
          ((TauCeti.permCoxeterSystem r).parabolic J),
        ∃ w' ∈ DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic I)
          ((TauCeti.permCoxeterSystem r).parabolic J),
          (TauCeti.permCoxeterSystem r).BruhatLE v' w' ].TFAE := by
  have hw0 := Equiv.Perm.isLongest_revPerm r
  have h32 {I' J' : Set (Fin (r - 1))} {a b : Equiv.Perm (Fin r)}
      (hex : ∃ a' ∈ DoubleCoset.doubleCoset a ((TauCeti.permCoxeterSystem r).parabolic I')
          ((TauCeti.permCoxeterSystem r).parabolic J'),
        ∃ b' ∈ DoubleCoset.doubleCoset b ((TauCeti.permCoxeterSystem r).parabolic I')
            ((TauCeti.permCoxeterSystem r).parabolic J'),
          (TauCeti.permCoxeterSystem r).BruhatLE a' b') :
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permMaximalDoubleCosetRep I' J' a) (permMaximalDoubleCosetRep I' J' b) := by
    obtain ⟨a', ha', b', hb', hab⟩ := hex
    have hma : permMaximalDoubleCosetRep I' J' a ∈
        DoubleCoset.doubleCoset a' ((TauCeti.permCoxeterSystem r).parabolic I')
          ((TauCeti.permCoxeterSystem r).parabolic J') := by
      rw [DoubleCoset.doubleCoset_eq_of_mem ha']
      exact (isBruhatMaximum_permMaximalDoubleCosetRep I' J' a).mem
    obtain ⟨x, hx, z, hz, hma_eq⟩ := DoubleCoset.mem_doubleCoset.mp hma
    have hmb : (TauCeti.permCoxeterSystem r).IsBruhatMaximum
        (DoubleCoset.doubleCoset b' ((TauCeti.permCoxeterSystem r).parabolic I')
          ((TauCeti.permCoxeterSystem r).parabolic J'))
        (permMaximalDoubleCosetRep I' J' b) := by
      rw [DoubleCoset.doubleCoset_eq_of_mem hb']
      exact isBruhatMaximum_permMaximalDoubleCosetRep I' J' b
    rw [hma_eq]
    exact (TauCeti.permCoxeterSystem r).bruhatLE_of_isBruhatMaximum_doubleCoset hab hmb hx hz
  have h13 (h1 : (TauCeti.permCoxeterSystem r).BruhatLE
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w)) :
      ∃ v' ∈ DoubleCoset.doubleCoset v ((TauCeti.permCoxeterSystem r).parabolic I)
          ((TauCeti.permCoxeterSystem r).parabolic J),
        ∃ w' ∈ DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic I)
            ((TauCeti.permCoxeterSystem r).parabolic J),
          (TauCeti.permCoxeterSystem r).BruhatLE v' w' :=
    ⟨_, (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset I J v,
      _, (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset I J w, h1⟩
  have h21 (h2 : (TauCeti.permCoxeterSystem r).BruhatLE
      (permMaximalDoubleCosetRep I J v) (permMaximalDoubleCosetRep I J w)) :
      (TauCeti.permCoxeterSystem r).BruhatLE
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w) := by
    have hdual := h32 (I' := I) (J' := Fin.rev ⁻¹' J) (a := w * Fin.revPerm)
      (b := v * Fin.revPerm)
      ⟨permMaximalDoubleCosetRep I J w * Fin.revPerm,
        (mul_revPerm_mem_doubleCoset_iff I J _ w).mpr
          (isBruhatMaximum_permMaximalDoubleCosetRep I J w).mem,
        permMaximalDoubleCosetRep I J v * Fin.revPerm,
        (mul_revPerm_mem_doubleCoset_iff I J _ v).mpr
          (isBruhatMaximum_permMaximalDoubleCosetRep I J v).mem,
        hw0.bruhatLE_mul_iff.mpr h2⟩
    have hpre : Fin.rev ⁻¹' (Fin.rev ⁻¹' J) = J := by ext j; simp
    simp only [permMaximalDoubleCosetRep_def, hpre, hw0.mul_mul_cancel_right] at hdual
    exact hw0.bruhatLE_mul_iff.mp hdual
  have hiff12 : (TauCeti.permCoxeterSystem r).BruhatLE
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w) ↔
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permMaximalDoubleCosetRep I J v) (permMaximalDoubleCosetRep I J w) :=
    ⟨fun h ↦ h32 (h13 h), h21⟩
  have hiff13 : (TauCeti.permCoxeterSystem r).BruhatLE
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w) ↔
      ∃ v' ∈ DoubleCoset.doubleCoset v ((TauCeti.permCoxeterSystem r).parabolic I)
          ((TauCeti.permCoxeterSystem r).parabolic J),
        ∃ w' ∈ DoubleCoset.doubleCoset w ((TauCeti.permCoxeterSystem r).parabolic I)
            ((TauCeti.permCoxeterSystem r).parabolic J),
          (TauCeti.permCoxeterSystem r).BruhatLE v' w' :=
    ⟨h13, fun h ↦ h21 (h32 h)⟩
  refine List.tfae_of_forall (b := (TauCeti.permCoxeterSystem r).BruhatLE
    ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J v)
    ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep I J w)) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨trivial, hiff12.symm, hiff13.symm⟩

end MaximalDoubleCosetRep

section Proposition22Rest
variable {n r : ℕ}

/-- Bruhat-minimum characterization in `moDoubleCoset M O w` via strict Bruhat ascents. -/
theorem isBruhatMinimum_moDoubleCoset_iff_bruhatLT (M O : Fin r →o Fin n)
    (w u : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsBruhatMinimum (moDoubleCoset M O w) u ↔
      u ∈ moDoubleCoset M O w ∧
        (∀ j ∈ parabolicGenSet M,
          (TauCeti.permCoxeterSystem r).BruhatLT u
            (u * (TauCeti.permCoxeterSystem r).simple j)) ∧
        (∀ i ∈ parabolicGenSet O,
          (TauCeti.permCoxeterSystem r).BruhatLT u
            ((TauCeti.permCoxeterSystem r).simple i * u)) := by
  simp only [moDoubleCoset_def, (TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_iff,
    (TauCeti.permCoxeterSystem r).eq_minimalDoubleCosetRep_iff,
    (TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_iff,
    bruhatLT_mul_simple_iff_not_isRightDescent, bruhatLT_simple_mul_iff_not_isLeftDescent]
  tauto

/-- Bruhat-maximum characterization in `moDoubleCoset M O w` via strict Bruhat descents. -/
theorem isBruhatMaximum_moDoubleCoset_iff_bruhatLT (M O : Fin r →o Fin n)
    (w u : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).IsBruhatMaximum (moDoubleCoset M O w) u ↔
      u ∈ moDoubleCoset M O w ∧
        (∀ j ∈ parabolicGenSet M,
          (TauCeti.permCoxeterSystem r).BruhatLT
            (u * (TauCeti.permCoxeterSystem r).simple j) u) ∧
        (∀ i ∈ parabolicGenSet O,
          (TauCeti.permCoxeterSystem r).BruhatLT
            ((TauCeti.permCoxeterSystem r).simple i * u) u) := by
  have hw0 := Equiv.Perm.isLongest_revPerm r
  have heq : (u = permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w) ↔
      u * Fin.revPerm = (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
        (parabolicGenSet O) (Fin.rev ⁻¹' parabolicGenSet M) (w * Fin.revPerm) :=
    ⟨fun h ↦ by rw [h, permMaximalDoubleCosetRep_def, hw0.mul_mul_cancel_right],
      fun h ↦ by rw [permMaximalDoubleCosetRep_def, ← h, hw0.mul_mul_cancel_right]⟩
  simp only [moDoubleCoset_def, isBruhatMaximum_doubleCoset_perm_iff, heq,
    (TauCeti.permCoxeterSystem r).eq_minimalDoubleCosetRep_iff,
    isMinimalDoubleCosetRep_mul_revPerm_iff, mul_revPerm_mem_doubleCoset_iff,
    mul_simple_bruhatLT_iff_isRightDescent, simple_mul_bruhatLT_iff_isLeftDescent]
  tauto

/-- Every `(M, O)`-double coset has a unique Bruhat minimum. -/
theorem existsUnique_isBruhatMinimum_moDoubleCoset (M O : Fin r →o Fin n)
    (w : Equiv.Perm (Fin r)) :
    ∃! u : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMinimum (moDoubleCoset M O w) u :=
  ⟨(TauCeti.permCoxeterSystem r).minimalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w,
    (TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_minimalDoubleCosetRep _ _ w,
    fun _ hu ↦ ((TauCeti.permCoxeterSystem r).isBruhatMinimum_doubleCoset_iff).mp hu⟩

/-- Every `(M, O)`-double coset has a unique Bruhat maximum. -/
theorem existsUnique_isBruhatMaximum_moDoubleCoset (M O : Fin r →o Fin n)
    (w : Equiv.Perm (Fin r)) :
    ∃! u' : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMaximum (moDoubleCoset M O w) u' :=
  ⟨permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w,
    isBruhatMaximum_permMaximalDoubleCosetRep _ _ w,
    fun _ hu ↦ hu.unique (isBruhatMaximum_permMaximalDoubleCosetRep _ _ w)⟩

/-- Every `(M, O)`-double coset admits a unique Bruhat minimum (characterized by having no right
descents in `parabolicGenSet M` and no left descents in `parabolicGenSet O`) and a unique Bruhat
maximum (characterized by having all right descents in `parabolicGenSet M` and all left descents
in `parabolicGenSet O`). -/
theorem prop_moDoubleCoset_extremal (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    (∃! u : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMinimum (moDoubleCoset M O w) u) ∧
    (∀ u : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMinimum (moDoubleCoset M O w) u ↔
        u ∈ moDoubleCoset M O w ∧
          (∀ j ∈ parabolicGenSet M,
            (TauCeti.permCoxeterSystem r).BruhatLT u
              (u * (TauCeti.permCoxeterSystem r).simple j)) ∧
          (∀ i ∈ parabolicGenSet O,
            (TauCeti.permCoxeterSystem r).BruhatLT u
              ((TauCeti.permCoxeterSystem r).simple i * u))) ∧
    (∃! u' : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMaximum (moDoubleCoset M O w) u') ∧
    (∀ u' : Equiv.Perm (Fin r),
      (TauCeti.permCoxeterSystem r).IsBruhatMaximum (moDoubleCoset M O w) u' ↔
        u' ∈ moDoubleCoset M O w ∧
          (∀ j ∈ parabolicGenSet M,
            (TauCeti.permCoxeterSystem r).BruhatLT
              (u' * (TauCeti.permCoxeterSystem r).simple j) u') ∧
          (∀ i ∈ parabolicGenSet O,
            (TauCeti.permCoxeterSystem r).BruhatLT
              ((TauCeti.permCoxeterSystem r).simple i * u') u')) :=
  ⟨existsUnique_isBruhatMinimum_moDoubleCoset M O w,
    isBruhatMinimum_moDoubleCoset_iff_bruhatLT M O w,
    existsUnique_isBruhatMaximum_moDoubleCoset M O w,
    isBruhatMaximum_moDoubleCoset_iff_bruhatLT M O w⟩

/-- Permutations in the same `(M, O)`-double coset have identical exponent matrices. -/
theorem expMatrixOfPerm_eq_of_mem_moDoubleCoset (M O : Fin r →o Fin n)
    {v w : Equiv.Perm (Fin r)} (hv : v ∈ moDoubleCoset M O w) :
    expMatrixOfPerm M O 1 v = expMatrixOfPerm M O 1 w := by
  obtain ⟨q, hq, p, hp, rfl⟩ := (mem_moDoubleCoset M O v w).mp hv
  ext i j; rw [expMatrixOfPerm_apply, expMatrixOfPerm_apply]
  exact Finset.card_bij (fun k _ ↦ p k)
    (fun k hk ↦ by
      obtain ⟨hkM, hkO⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (apply_of_mem_parabolic M hp k).trans hkM,
        by simpa [Equiv.Perm.mul_apply, apply_of_mem_parabolic O hq] using hkO⟩)
    (fun _ _ _ _ h ↦ p.injective h)
    (fun k' hk' ↦ by
      obtain ⟨hkM, hkO⟩ := (Finset.mem_filter.mp hk').2
      exact ⟨p⁻¹ k', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (apply_of_mem_parabolic M (Subgroup.inv_mem _ hp) k').trans hkM,
        by simpa [Equiv.Perm.mul_apply, apply_of_mem_parabolic O hq] using hkO⟩, by simp⟩)

/-- Permutations in the same `(M, O)`-double coset determine the same monomial
`(x_{M, O})^{1, ·}`. -/
theorem permMonomial_eq_of_mem_moDoubleCoset (R : Type*) [CommSemiring R]
    (M O : Fin r →o Fin n) {v w : Equiv.Perm (Fin r)} (hv : v ∈ moDoubleCoset M O w) :
    permMonomial R M O 1 v = permMonomial R M O 1 w := by
  rw [permMonomial_eq_expMonomial, permMonomial_eq_expMonomial,
    expMatrixOfPerm_eq_of_mem_moDoubleCoset M O hv]

/-- Two permutations generate the same `(M, O)`-double coset if and only if their generalized
submatrix monomials over `ℤ` coincide. -/
theorem moDoubleCoset_eq_iff_permMonomial_eq (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    moDoubleCoset M O v = moDoubleCoset M O w ↔
      permMonomial ℤ M O 1 v = permMonomial ℤ M O 1 w := by
  refine ⟨fun h ↦ permMonomial_eq_of_mem_moDoubleCoset ℤ M O (h ▸ self_mem_moDoubleCoset M O v),
    fun h ↦ ?_⟩
  let dv := (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
    (parabolicGenSet O) (parabolicGenSet M) v
  let dw := (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
    (parabolicGenSet O) (parabolicGenSet M) w
  have hdv_mem : dv ∈ moDoubleCoset M O v :=
    (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset _ _ v
  have hdw_mem : dw ∈ moDoubleCoset M O w :=
    (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset _ _ w
  have hmon : permMonomial ℤ M O 1 dv = permMonomial ℤ M O 1 dw :=
    (permMonomial_eq_of_mem_moDoubleCoset ℤ M O hdv_mem).trans
      (h.trans (permMonomial_eq_of_mem_moDoubleCoset ℤ M O hdw_mem).symm)
  rw [permMonomial_eq_expMonomial, permMonomial_eq_expMonomial] at hmon
  have hexp : expMatrixOfPerm M O 1 dv = expMatrixOfPerm M O 1 dw := expMonomial_injective ℤ hmon
  have hrep : dv = dw :=
    (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep M O (hasMarginals_expMatrixOfPerm M O 1 dw)
      ((TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_minimalDoubleCosetRep _ _ v)
      hexp).trans
    (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep M O (hasMarginals_expMatrixOfPerm M O 1 dw)
      ((TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_minimalDoubleCosetRep _ _ w) rfl).symm
  exact DoubleCoset.doubleCoset_eq_of_mem
    (((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_eq_iff).mp hrep)

theorem mem_moDoubleCoset_iff_permMonomial_eq (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    v ∈ moDoubleCoset M O w ↔ permMonomial ℤ M O 1 v = permMonomial ℤ M O 1 w :=
  ⟨permMonomial_eq_of_mem_moDoubleCoset ℤ M O, fun h ↦
    ((moDoubleCoset_eq_iff_permMonomial_eq M O v w).mpr h) ▸ self_mem_moDoubleCoset M O v⟩

theorem moDoubleCoset_eq_setOf_permMonomial_eq (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    moDoubleCoset M O w = {v : Equiv.Perm (Fin r) |
      permMonomial ℤ M O 1 v = permMonomial ℤ M O 1 w} := by
  ext v; exact mem_moDoubleCoset_iff_permMonomial_eq M O v w

/-- Quotient type of `(M, O)`-parabolic double cosets `W_{ι(M)} \ 𝔖_r / W_{ι(O)}`. -/
@[expose] def MODoubleCosetQuotient (M O : Fin r →o Fin n) : Type :=
  DoubleCoset.Quotient
    (((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O)) : Set (Equiv.Perm (Fin r)))
    ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M))

theorem moDoubleCosetQuotient_def (M O : Fin r →o Fin n) :
    MODoubleCosetQuotient M O = DoubleCoset.Quotient
      (((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O)) : Set (Equiv.Perm (Fin r)))
      ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) := by rfl

/-- Canonical quotient map sending `w : Equiv.Perm (Fin r)` to its `(M, O)`-double coset class. -/
noncomputable def mkMODoubleCosetQuotient (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    MODoubleCosetQuotient M O :=
  DoubleCoset.mk ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
    ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) w

theorem mkMODoubleCosetQuotient_def (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    mkMODoubleCosetQuotient M O w =
      DoubleCoset.mk ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
        ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) w := by rfl

theorem mkMODoubleCosetQuotient_surjective (M O : Fin r →o Fin n) :
    Function.Surjective (mkMODoubleCosetQuotient M O) := Quotient.mk''_surjective

@[simp, grind =] theorem mkMODoubleCosetQuotient_eq_iff (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    mkMODoubleCosetQuotient M O v = mkMODoubleCosetQuotient M O w ↔
      moDoubleCoset M O v = moDoubleCoset M O w := Quotient.eq

theorem mkMODoubleCosetQuotient_eq_iff_permMonomial_eq (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    mkMODoubleCosetQuotient M O v = mkMODoubleCosetQuotient M O w ↔
      permMonomial ℤ M O 1 v = permMonomial ℤ M O 1 w :=
  (mkMODoubleCosetQuotient_eq_iff M O v w).trans (moDoubleCoset_eq_iff_permMonomial_eq M O v w)

private def minimalRepEquivExpMatrix (M O : Fin r →o Fin n) :
    {d : Equiv.Perm (Fin r) // (TauCeti.permCoxeterSystem r).IsMinimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) d} ≃ ExpMatrixWithMarginals M O where
  toFun d := ⟨expMatrixOfPerm M O 1 d.1, hasMarginals_expMatrixOfPerm M O 1 d.1⟩
  invFun C := ⟨permOfExpMatrix M O C.1 C.2, isMinimalDoubleCosetRep_permOfExpMatrix M O C.1 C.2⟩
  left_inv d := Subtype.ext
    (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep M O
      (hasMarginals_expMatrixOfPerm M O 1 d.1) d.2 rfl).symm
  right_inv C := Subtype.ext (expMatrixOfPerm_permOfExpMatrix M O C.1 C.2)

/-- Explicit bijection between `MODoubleCosetQuotient M O` and `ExpMatrixWithMarginals M O`. -/
noncomputable def moDoubleCosetQuotientEquivExpMatrix (M O : Fin r →o Fin n) :
    MODoubleCosetQuotient M O ≃ ExpMatrixWithMarginals M O :=
  (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
    (parabolicGenSet O) (parabolicGenSet M)).symm).trans (minimalRepEquivExpMatrix M O)

@[simp, grind =] theorem moDoubleCosetQuotientEquivExpMatrix_mk (M O : Fin r →o Fin n)
    (w : Equiv.Perm (Fin r)) :
    (moDoubleCosetQuotientEquivExpMatrix M O (mkMODoubleCosetQuotient M O w)).1 =
      expMatrixOfPerm M O 1 w := by
  change expMatrixOfPerm M O 1
    (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm
      (DoubleCoset.mk ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
        ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M)) w)).1 = _
  rw [CoxeterSystem.doubleCosetQuotientEquiv_symm_apply_mk]
  exact expMatrixOfPerm_eq_of_mem_moDoubleCoset M O
    ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset _ _ w)

@[simp, grind =] theorem moDoubleCosetQuotientEquivExpMatrix_symm_apply (M O : Fin r →o Fin n)
    (C : ExpMatrixWithMarginals M O) :
    (moDoubleCosetQuotientEquivExpMatrix M O).symm C =
      mkMODoubleCosetQuotient M O (permOfExpMatrix M O C.1 C.2) := by
  change (TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
    (parabolicGenSet O) (parabolicGenSet M) ((minimalRepEquivExpMatrix M O).symm C) =
    DoubleCoset.mk ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet O))
      ((TauCeti.permCoxeterSystem r).parabolic (parabolicGenSet M))
      (permOfExpMatrix M O C.1 C.2)
  exact (TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv_apply _ _ _

/-- Decidable equality on `MODoubleCosetQuotient M O`. -/
noncomputable instance instDecidableEqMODoubleCosetQuotient (M O : Fin r →o Fin n) :
    DecidableEq (MODoubleCosetQuotient M O) :=
  (moDoubleCosetQuotientEquivExpMatrix M O).decidableEq

/-- Finite enumeration of `MODoubleCosetQuotient M O`. -/
noncomputable instance instFintypeMODoubleCosetQuotient (M O : Fin r →o Fin n) :
    Fintype (MODoubleCosetQuotient M O) :=
  Fintype.ofEquiv (ExpMatrixWithMarginals M O) (moDoubleCosetQuotientEquivExpMatrix M O).symm

/-- The number of `(M, O)`-parabolic double cosets equals the `ℤ`-rank of
`multigradedComponent M O` and the cardinality of `ExpMatrixWithMarginals M O`. -/
theorem card_moDoubleCosetQuotient_eq_finrank (M O : Fin r →o Fin n) :
    Fintype.card (MODoubleCosetQuotient M O) = Module.finrank ℤ (multigradedComponent M O) ∧
      Module.finrank ℤ (multigradedComponent M O) = Fintype.card (ExpMatrixWithMarginals M O) :=
  ⟨(Fintype.card_congr (moDoubleCosetQuotientEquivExpMatrix M O)).trans
    (finrank_multigradedComponent M O).symm, finrank_multigradedComponent M O⟩

end Proposition22Rest

/-! ### 3. Double-coset Bruhat order and Douglass's three-way equivalence -/

section DoubleCosetBruhat
variable {n r : ℕ}

/-- Preorder on `Equiv.Perm (Fin r)` comparing `(M, O)`-double cosets via Bruhat order on their
minimal double-coset representatives. -/
def DoubleCosetBruhatLE (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) : Prop :=
  (TauCeti.permCoxeterSystem r).BruhatLE
    ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) v)
    ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w)

theorem doubleCosetBruhatLE_def (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    DoubleCosetBruhatLE M O v w = (TauCeti.permCoxeterSystem r).BruhatLE
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
        (parabolicGenSet O) (parabolicGenSet M) v)
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
        (parabolicGenSet O) (parabolicGenSet M) w) := by rfl

@[simp, grind =] theorem doubleCosetBruhatLE_iff (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    DoubleCosetBruhatLE M O v w ↔ (TauCeti.permCoxeterSystem r).BruhatLE
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
        (parabolicGenSet O) (parabolicGenSet M) v)
      ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
        (parabolicGenSet O) (parabolicGenSet M) w) := Iff.rfl

/-- Douglass's three-way equivalence for `(M, O)`-double cosets: Bruhat order on minimal
representatives, Bruhat order on maximal representatives, and existence of Bruhat-comparable coset
representatives are mutually equivalent. -/
theorem douglass_doubleCosetBruhat_tfae (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    [ (TauCeti.permCoxeterSystem r).BruhatLE
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
          (parabolicGenSet O) (parabolicGenSet M) v)
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
          (parabolicGenSet O) (parabolicGenSet M) w),
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) v)
        (permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w),
      ∃ v' ∈ moDoubleCoset M O v, ∃ w' ∈ moDoubleCoset M O w,
        (TauCeti.permCoxeterSystem r).BruhatLE v' w' ].TFAE :=
  douglass_permDoubleCosetBruhat_tfae (parabolicGenSet O) (parabolicGenSet M) v w

theorem doubleCosetBruhatLE_iff_maximalRep (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    DoubleCosetBruhatLE M O v w ↔
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) v)
        (permMaximalDoubleCosetRep (parabolicGenSet O) (parabolicGenSet M) w) :=
  (douglass_doubleCosetBruhat_tfae M O v w).out 1 2

theorem doubleCosetBruhatLE_iff_exists_bruhatLE (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    DoubleCosetBruhatLE M O v w ↔
      ∃ v' ∈ moDoubleCoset M O v, ∃ w' ∈ moDoubleCoset M O w,
        (TauCeti.permCoxeterSystem r).BruhatLE v' w' :=
  (douglass_doubleCosetBruhat_tfae M O v w).out 1 3

/-- Induced double-coset Bruhat `PartialOrder` on `MODoubleCosetQuotient M O`. -/
noncomputable instance instPartialOrderMODoubleCosetQuotient (M O : Fin r →o Fin n) :
    PartialOrder (MODoubleCosetQuotient M O) where
  le q₁ q₂ := (TauCeti.permCoxeterSystem r).BruhatLE
    (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm q₁).1
    (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm q₂).1
  le_refl _ := (TauCeti.permCoxeterSystem r).bruhatLE_refl _
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ :=
    ((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm.injective (Subtype.ext (h₁.antisymm h₂))

@[simp, grind =] theorem mkMODoubleCosetQuotient_le_iff (M O : Fin r →o Fin n)
    (v w : Equiv.Perm (Fin r)) :
    mkMODoubleCosetQuotient M O v ≤ mkMODoubleCosetQuotient M O w ↔
      DoubleCosetBruhatLE M O v w := by
  change (TauCeti.permCoxeterSystem r).BruhatLE
    (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm (mkMODoubleCosetQuotient M O v)).1
    (((TauCeti.permCoxeterSystem r).doubleCosetQuotientEquiv
      (parabolicGenSet O) (parabolicGenSet M)).symm (mkMODoubleCosetQuotient M O w)).1 ↔ _
  rw [mkMODoubleCosetQuotient_def, mkMODoubleCosetQuotient_def,
    CoxeterSystem.doubleCosetQuotientEquiv_symm_apply_mk,
    CoxeterSystem.doubleCosetQuotientEquiv_symm_apply_mk, doubleCosetBruhatLE_iff]

end DoubleCosetBruhat

/-! ### 4. Proposition 2.3: prefix-sum Bruhat criterion -/

section Proposition23
variable {n r : ℕ}

private def rankCut (u : Equiv.Perm (Fin r)) (A B : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin r ↦ p.val < A ∧ (u p).val < B).card

private lemma bruhatLE_iff_rankCut_ge (u₁ u₂ : Equiv.Perm (Fin r)) :
    (TauCeti.permCoxeterSystem r).BruhatLE u₁ u₂ ↔
      ∀ A ≤ r, ∀ B ≤ r, rankCut u₂ A B ≤ rankCut u₁ A B := by
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge]
  refine ⟨fun h A hA B hB ↦ ?_, fun h a b ↦ ?_⟩
  · rcases A with _ | A'
    · simp [rankCut]
    · rcases B with _ | B'
      · simp [rankCut]
      · exact h ⟨A', hA⟩ ⟨B', hB⟩
  · exact h (a.val + 1) a.isLt (b.val + 1) b.isLt

private lemma rankCut_symm (u : Equiv.Perm (Fin r)) (A B : ℕ) :
    rankCut u.symm B A = rankCut u A B := by
  simp only [rankCut]
  exact Finset.card_bij (fun q _ ↦ u.symm q)
    (fun q hq ↦ by
      obtain ⟨hB, hA⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, by simpa using hB⟩)
    (fun _ _ _ _ h ↦ u.symm.injective h)
    (fun p hp ↦ by
      obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨u p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, by simpa using hA⟩, by simp⟩)

private lemma rankCut_sum_Iic_eq_prefixSum (M O : Fin r →o Fin n) (u : Equiv.Perm (Fin r))
    (i j : Fin n) :
    rankCut u (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i')
      (∑ j' ∈ Finset.Iic j, multisetMultiplicity O j') =
      prefixSum (expMatrixOfPerm M O 1 u) i j := by
  have hfilt : (Finset.univ.filter fun p : Fin r ↦
      p.val < (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i') ∧
        (u p).val < ∑ j' ∈ Finset.Iic j, multisetMultiplicity O j') =
      (Finset.Iic i).biUnion fun i' ↦
        Finset.univ.filter fun p : Fin r ↦ M p = i' ∧ O (u p) ≤ j := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Iic,
      ← M_le_iff_lt_sum_Iic]
    exact ⟨fun ⟨hM, hO⟩ ↦ ⟨M p, hM, rfl, hO⟩, fun ⟨i', hi', hMp, hO⟩ ↦ ⟨hMp ▸ hi', hO⟩⟩
  rw [rankCut, hfilt, Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)), prefixSum_apply]
  exact Finset.sum_congr rfl fun i' _ ↦ card_filter_row_col_le M O u i' j

private lemma rankCut_eq_min_of_strictMono_on_Ico (u : Equiv.Perm (Fin r))
    {A₀ A A₁ : ℕ} (hA₀ : A₀ ≤ A) (hA₁ : A ≤ A₁) (hA₁r : A₁ ≤ r)
    (hu : ∀ p₁ p₂ : Fin r, A₀ ≤ p₁.val → p₂.val < A₁ → p₁ < p₂ → u p₁ < u p₂) (B : ℕ) :
    rankCut u A B = min (rankCut u A₀ B + (A - A₀)) (rankCut u A₁ B) := by
  have hsplit {X Y : ℕ} (hXY : X ≤ Y) (P : Fin r → Prop) [DecidablePred P] :
      (Finset.univ.filter fun p : Fin r ↦ p.val < Y ∧ P p).card =
        (Finset.univ.filter fun p : Fin r ↦ p.val < X ∧ P p).card +
          (Finset.univ.filter fun p : Fin r ↦ X ≤ p.val ∧ p.val < Y ∧ P p).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hY, hP⟩ ↦ (lt_or_ge p.val X).elim (fun hX ↦ Or.inl ⟨hX, hP⟩)
      (fun hX ↦ Or.inr ⟨hX, hY, hP⟩),
      fun h ↦ h.elim (fun ⟨hX, hP⟩ ↦ ⟨by omega, hP⟩) fun ⟨_, hY, hP⟩ ↦ ⟨hY, hP⟩⟩
  have hcard_lt {m : ℕ} (hm : m ≤ r) :
      (Finset.univ.filter fun p : Fin r ↦ p.val < m).card = m := by
    have hmap : ((Finset.univ.filter fun p : Fin r ↦ p.val < m).map
        ⟨Fin.val, Fin.val_injective⟩) = Finset.range m := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨_, hp, hxp⟩ ↦ hxp ▸ hp, fun hx ↦ ⟨⟨x, hx.trans_le hm⟩, hx, rfl⟩⟩
    simpa using congrArg Finset.card hmap
  have hIco : (Finset.univ.filter fun p : Fin r ↦ A₀ ≤ p.val ∧ p.val < A).card = A - A₀ := by
    have hs := hsplit hA₀ (fun _ ↦ True)
    simp only [and_true] at hs
    rw [hcard_lt (hA₁.trans hA₁r), hcard_lt (hA₀.trans (hA₁.trans hA₁r))] at hs; omega
  set S := Finset.univ.filter fun p : Fin r ↦ A₀ ≤ p.val ∧ p.val < A ∧ (u p).val < B
  set S₁ := Finset.univ.filter fun p : Fin r ↦ A₀ ≤ p.val ∧ p.val < A₁ ∧ (u p).val < B
  have hRA : rankCut u A B = rankCut u A₀ B + S.card := hsplit hA₀ (fun p ↦ (u p).val < B)
  have hRA₁ : rankCut u A₁ B = rankCut u A₀ B + S₁.card :=
    hsplit (hA₀.trans hA₁) (fun p ↦ (u p).val < B)
  have hSle : S.card ≤ A - A₀ := hIco ▸ Finset.card_le_card fun p hp ↦ by
    simp only [S, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hSS₁ : S.card ≤ S₁.card := Finset.card_le_card fun p hp ↦ by
    simp only [S, S₁, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1.trans_le hA₁, hp.2.2.2⟩
  by_cases hall : ∀ p : Fin r, A₀ ≤ p.val → p.val < A → (u p).val < B
  · have hSeq : S.card = A - A₀ := hIco ▸ congrArg Finset.card (by
      ext p; simp only [S, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, hall p h2 h3⟩⟩)
    omega
  · push Not at hall; obtain ⟨p₀, hp₀A₀, hp₀A, hp₀B⟩ := hall
    have hSeq : S = S₁ := by
      ext p; simp only [S, S₁, Finset.mem_filter]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.trans_le hA₁, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
      refine ⟨h1, h2, ?_, h4⟩; by_contra hge
      have hp₀le : p₀ ≤ p := Fin.le_def.mpr (by omega)
      rcases hp₀le.eq_or_lt with rfl | hlt
      · omega
      · have hult : (u p₀).val < (u p).val := hu p₀ p hp₀A₀ h3 hlt
        omega
    rw [← hSeq] at hRA₁; omega

private lemma block_bounds_of_pos (M : Fin r →o Fin n) {A : ℕ} (hA0 : 0 < A) (hAr : A ≤ r) :
    let i : Fin n := M ⟨A - 1, by omega⟩
    let A₀ : ℕ := ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i'
    let A₁ : ℕ := ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i'
    A₀ ≤ A ∧ A ≤ A₁ ∧ A₁ ≤ r ∧
      (∀ p : Fin r, A₀ ≤ p.val → p.val < A₁ → M p = i) ∧
      (A₀ = 0 ∨ ∃ i' : Fin n, A₀ = ∑ i'' ∈ Finset.Iic i', multisetMultiplicity M i'') := by
  dsimp only; set i : Fin n := M ⟨A - 1, by omega⟩
  have hlo : (∑ i' ∈ Finset.Iio i, multisetMultiplicity M i') ≤ A - 1 :=
    sum_Iio_le_val M ⟨A - 1, by omega⟩
  have hhi : (⟨A - 1, by omega⟩ : Fin r).val < ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i' :=
    (M_le_iff_lt_sum_Iic M ⟨A - 1, by omega⟩ i).mp le_rfl
  dsimp only at hhi
  refine ⟨by omega, by omega,
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_multisetMultiplicity M),
    fun p hp0 hp1 ↦ le_antisymm ((M_le_iff_lt_sum_Iic M p i).mpr hp1) ?_, ?_⟩
  · by_contra hnot
    have hlt : M p < i := lt_of_not_ge hnot
    have hp_lt := (M_le_iff_lt_sum_Iic M p (M p)).mp le_rfl
    have hsub : ∑ i' ∈ Finset.Iic (M p), multisetMultiplicity M i' ≤
        ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i' :=
      Finset.sum_le_sum_of_subset fun x hx ↦
        Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hx).trans_lt hlt)
    omega
  · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · exact Or.inl (Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_Iio, Fin.lt_def, hi0] at hx; omega)
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩,
        congrArg (Finset.sum · (multisetMultiplicity M))
          (by ext x; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega)⟩

/-- `(M, O)`-double-coset Bruhat order `v ≤ w` holds if and only if the upper-left cumulative
prefix-sum matrix of `w` is entrywise at most that of `v`. -/
theorem doubleCosetBruhatLE_iff_prefixSum_ge (M O : Fin r →o Fin n) (v w : Equiv.Perm (Fin r)) :
    DoubleCosetBruhatLE M O v w ↔
      ∀ i j : Fin n,
        prefixSum (expMatrixOfPerm M O 1 w) i j ≤ prefixSum (expMatrixOfPerm M O 1 v) i j := by
  set C := expMatrixOfPerm M O 1 v
  set D := expMatrixOfPerm M O 1 w
  have hC : HasMarginals M O C := hasMarginals_expMatrixOfPerm M O 1 v
  have hD : HasMarginals M O D := hasMarginals_expMatrixOfPerm M O 1 w
  set u₁ := permOfExpMatrix M O C hC
  set u₂ := permOfExpMatrix M O D hD
  have hmin_v : (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) v = u₁ :=
    eq_permOfExpMatrix_of_isMinimalDoubleCosetRep M O hC
      ((TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_minimalDoubleCosetRep _ _ v)
      (expMatrixOfPerm_eq_of_mem_moDoubleCoset M O
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset _ _ v))
  have hmin_w : (TauCeti.permCoxeterSystem r).minimalDoubleCosetRep
      (parabolicGenSet O) (parabolicGenSet M) w = u₂ :=
    eq_permOfExpMatrix_of_isMinimalDoubleCosetRep M O hD
      ((TauCeti.permCoxeterSystem r).isMinimalDoubleCosetRep_minimalDoubleCosetRep _ _ w)
      (expMatrixOfPerm_eq_of_mem_moDoubleCoset M O
        ((TauCeti.permCoxeterSystem r).minimalDoubleCosetRep_mem_doubleCoset _ _ w))
  rw [doubleCosetBruhatLE_iff, hmin_v, hmin_w, bruhatLE_iff_rankCut_ge]
  have hbdry (i j : Fin n) :
      rankCut u₁ (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i')
        (∑ j' ∈ Finset.Iic j, multisetMultiplicity O j') = prefixSum C i j ∧
      rankCut u₂ (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i')
        (∑ j' ∈ Finset.Iic j, multisetMultiplicity O j') = prefixSum D i j := by
    rw [rankCut_sum_Iic_eq_prefixSum, rankCut_sum_Iic_eq_prefixSum,
      expMatrixOfPerm_permOfExpMatrix M O C hC, expMatrixOfPerm_permOfExpMatrix M O D hD]
    exact ⟨rfl, rfl⟩
  refine ⟨fun h i j ↦ ?_, fun hCD A hAr B hBr ↦ ?_⟩
  · rw [← (hbdry i j).1, ← (hbdry i j).2]
    exact h _ ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
      (sum_multisetMultiplicity M)) _
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_multisetMultiplicity O))
  · have hrow_bdry (i : Fin n) (B' : ℕ) (hB'r : B' ≤ r) :
        rankCut u₂ (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i') B' ≤
          rankCut u₁ (∑ i' ∈ Finset.Iic i, multisetMultiplicity M i') B' := by
      rcases Nat.eq_zero_or_pos B' with rfl | hB'0
      · simp [rankCut]
      · obtain ⟨hB₀, hB₁, hB₁r, hOeq, hB₀_cases⟩ := block_bounds_of_pos O hB'0 hB'r
        set j : Fin n := O ⟨B' - 1, by omega⟩
        set B₀ : ℕ := ∑ j' ∈ Finset.Iio j, multisetMultiplicity O j'
        set B₁ : ℕ := ∑ j' ∈ Finset.Iic j, multisetMultiplicity O j'
        set A_i : ℕ := ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i'
        have hcol (q₁ q₂ : Fin r) (h1 : B₀ ≤ q₁.val) (h2 : q₂.val < B₁) (hlt : q₁ < q₂) :
            O q₁ = O q₂ := by
          have hltv : q₁.val < q₂.val := hlt
          exact (hOeq q₁ h1 (by omega)).trans (hOeq q₂ (by omega) h2).symm
        rw [← rankCut_symm u₂ A_i B', ← rankCut_symm u₁ A_i B',
          rankCut_eq_min_of_strictMono_on_Ico u₂.symm hB₀ hB₁ hB₁r (fun q₁ q₂ h1 h2 hlt ↦
            permOfExpMatrix_symm_strictMono_on_colBlock M O D hD hlt (hcol q₁ q₂ h1 h2 hlt)),
          rankCut_eq_min_of_strictMono_on_Ico u₁.symm hB₀ hB₁ hB₁r (fun q₁ q₂ h1 h2 hlt ↦
            permOfExpMatrix_symm_strictMono_on_colBlock M O C hC hlt (hcol q₁ q₂ h1 h2 hlt)),
          rankCut_symm u₂, rankCut_symm u₂, rankCut_symm u₁, rankCut_symm u₁]
        have h1 : rankCut u₂ A_i B₁ ≤ rankCut u₁ A_i B₁ := by
          rw [(hbdry i j).1, (hbdry i j).2]; exact hCD i j
        have h0 : rankCut u₂ A_i B₀ ≤ rankCut u₁ A_i B₀ := by
          rcases hB₀_cases with h0 | ⟨j', hj'⟩
          · simp [h0, rankCut]
          · rw [hj', (hbdry i j').1, (hbdry i j').2]; exact hCD i j'
        omega
    rcases Nat.eq_zero_or_pos A with rfl | hA0
    · simp [rankCut]
    · obtain ⟨hA₀, hA₁, hA₁r, hMeq, hA₀_cases⟩ := block_bounds_of_pos M hA0 hAr
      set i : Fin n := M ⟨A - 1, by omega⟩
      set A₀ : ℕ := ∑ i' ∈ Finset.Iio i, multisetMultiplicity M i'
      set A₁ : ℕ := ∑ i' ∈ Finset.Iic i, multisetMultiplicity M i'
      have hrow (p₁ p₂ : Fin r) (h1 : A₀ ≤ p₁.val) (h2 : p₂.val < A₁) (hlt : p₁ < p₂) :
          M p₁ = M p₂ := by
        have hltv : p₁.val < p₂.val := hlt
        exact (hMeq p₁ h1 (by omega)).trans (hMeq p₂ (by omega) h2).symm
      rw [rankCut_eq_min_of_strictMono_on_Ico u₂ hA₀ hA₁ hA₁r (fun p₁ p₂ h1 h2 hlt ↦
          permOfExpMatrix_strictMono_on_rowBlock M O D hD hlt (hrow p₁ p₂ h1 h2 hlt)),
        rankCut_eq_min_of_strictMono_on_Ico u₁ hA₀ hA₁ hA₁r (fun p₁ p₂ h1 h2 hlt ↦
          permOfExpMatrix_strictMono_on_rowBlock M O C hC hlt (hrow p₁ p₂ h1 h2 hlt))]
      have h1 : rankCut u₂ A₁ B ≤ rankCut u₁ A₁ B := hrow_bdry i B hBr
      have h0 : rankCut u₂ A₀ B ≤ rankCut u₁ A₀ B := by
        rcases hA₀_cases with h0 | ⟨i', hi'⟩
        · simp [h0, rankCut]
        · rw [hi']; exact hrow_bdry i' B hBr
      omega

/-- Explicit exponent-matrix characterization of `(M, O)`-double-coset Bruhat order: when
`(x_{M, O})^{1, v} = x^C` and `(x_{M, O})^{1, w} = x^D`, `(M, O)`-double-coset Bruhat order
`v ≤ w` holds if and only if `prefixSum D i j ≤ prefixSum C i j` for all `i, j`. -/
theorem doubleCosetBruhatLE_iff_prefixSum_ge_of_permMonomial_eq (M O : Fin r →o Fin n)
    {v w : Equiv.Perm (Fin r)} {C D : Matrix (Fin n) (Fin n) ℕ}
    (hv : permMonomial ℤ M O 1 v = expMonomial ℤ C)
    (hw : permMonomial ℤ M O 1 w = expMonomial ℤ D) :
    DoubleCosetBruhatLE M O v w ↔ ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j := by
  have hC : expMatrixOfPerm M O 1 v = C :=
    expMonomial_injective ℤ ((permMonomial_eq_expMonomial ℤ M O 1 v).symm.trans hv)
  have hD : expMatrixOfPerm M O 1 w = D :=
    expMonomial_injective ℤ ((permMonomial_eq_expMonomial ℤ M O 1 w).symm.trans hw)
  rw [← hC, ← hD]; exact doubleCosetBruhatLE_iff_prefixSum_ge M O v w

end Proposition23

end Papers.arxiv_2406_00963

