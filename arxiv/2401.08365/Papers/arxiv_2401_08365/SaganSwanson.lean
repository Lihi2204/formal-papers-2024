module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.TypeBFirstStats
import Mathlib.Data.Finset.Sort

/-!
# Sagan--Swanson Standard Form and Flag-Statistic Inversion Decomposition

Formalizes Section 5.2 of Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of
Stirling numbers of type $B$* (`arXiv:2401.08365`), under standard Lean axioms: Sagan--Swanson
standard form (`saSwStandardCycles`), full word (`saSwWord`), inversion statistic (`saSwInv`),
shortened form (`saSwShortWord`), subsets $A, B, C, D$ (`saSwA`–`saSwD`), repaired decomposition
(`saSwInv_eq_repaired`, `saSwInv_eq_disjoint`), and $B_9$/$B_2$ erratum witnesses.

## Source correspondence & errata

- `main.tex`, lines 1149–1261 (Definition `\label{def SaSw`
  `parameter}`, Example `\label{example SaSw inv part 1}`, Proposition L1217–1220, Remark L1258).
- Erratum (`arXiv:2401.08365v1`, lines 1217–1220): the printed formula
  $\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$ double-counts $C \subseteq D$
  (`saSwC_subset_saSwD`); repaired identity: $\mathrm{inv}(\pi) = 2(p_A + p_B) + p_D =
  2(p_A + p_B) + p_C + |D \setminus C|$ (`examSaSwErratumB2`: $1 \neq 2$; `examRG1NonSplitPerm`:
  $34 \neq 36$).
- Erratum (`arXiv:2401.08365v1`, line 1195): $|\sigma|$ misprints $|-4| = 4$ as $3$.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Sagan--Swanson standard form, full word, and inversion statistic -/

private def saSwCycleMinList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  let S := Finset.univ.filter (IsCycleMin σ); (List.finRange #S).map (S.orderEmbOfFin rfl)
private def saSwFirstHalf {n : ℕ} (π : SignedPerm n) (μ : Fin n) : List (pmSet n) :=
  (List.range (unsignedCycleLen π.perm μ)).map
    (fun r ↦ ((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ))
private def saSwFirstHalvesList {n : ℕ} (π : SignedPerm n) : List (pmSet n) :=
  (saSwCycleMinList π.perm).flatMap (saSwFirstHalf π)
private theorem saSwCycleMinList_pairwise_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (saSwCycleMinList σ).Pairwise (· < ·) := by
  let S := Finset.univ.filter (IsCycleMin σ); rw [saSwCycleMinList, List.pairwise_iff_getElem]
  intro i j hi hj hij; simp only [List.getElem_map, List.getElem_finRange]
  exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij)
private theorem mem_saSwCycleMinList_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n) :
    μ ∈ saSwCycleMinList σ ↔ IsCycleMin σ μ := by
  let S := Finset.univ.filter (IsCycleMin σ)
  simp only [saSwCycleMinList, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl u)).2,
    fun hμ ↦ ?_⟩
  rw [← Set.mem_range, Finset.range_orderEmbOfFin]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩
private theorem map_pmAbsFin_saSwFirstHalvesList_perm {n : ℕ} (π : SignedPerm n) :
    ((saSwFirstHalvesList π).map pmAbsFin).Perm (List.finRange n) := by
  have hmap : (saSwFirstHalvesList π).map pmAbsFin = (saSwCycleMinList π.perm).flatMap
      (fun μ ↦ (List.range (unsignedCycleLen π.perm μ)).map (fun r ↦ (π.perm ^ (r + 1)) μ)) := by
    simp only [saSwFirstHalvesList, List.map_flatMap, saSwFirstHalf, List.map_map]
    congr 1; funext μ; congr 1; funext r; simp [pmAbsFin_pow_signedPermToPmPerm]
  rw [hmap]
  have hnodup : ((saSwCycleMinList π.perm).flatMap (fun μ ↦ (List.range
      (unsignedCycleLen π.perm μ)).map (fun r ↦ (π.perm ^ (r + 1)) μ))).Nodup := by
    rw [List.nodup_flatMap]; refine ⟨fun μ _ ↦ ?_,
      (saSwCycleMinList_pairwise_lt π.perm).imp_of_mem fun {μ₁ μ₂} hμ₁ hμ₂ hlt ↦ ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]; intro a ha b hb hab
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply] at hab
      exact pow_injOn_range_unsignedCycleLen π.perm μ (List.mem_range.mp ha)
        (List.mem_range.mp hb) (π.perm.injective hab)
    · dsimp only [Function.onFun]; rw [List.disjoint_left]; intro j hj1 hj2
      rcases List.mem_map.mp hj1 with ⟨r₁, _, rfl⟩; rcases List.mem_map.mp hj2 with ⟨r₂, _, hr₂⟩
      exact hlt.ne (isCycleMin_unique ((mem_saSwCycleMinList_iff π.perm μ₁).mp hμ₁)
        ((mem_saSwCycleMinList_iff π.perm μ₂).mp hμ₂)
        (Equiv.Perm.SameCycle.trans ⟨((r₁ + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          (Equiv.Perm.SameCycle.symm ⟨((r₂ + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hr₂⟩)))
  rw [List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)]; intro i
  simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_map, List.mem_range]
  let μ := cycleMinOf π.perm i
  have hμmem := (mem_saSwCycleMinList_iff π.perm μ).mpr (isCycleMin_cycleMinOf π.perm i)
  have hspec := cycleLoc_spec (sameCycle_cycleMinOf π.perm i)
  rcases Nat.eq_zero_or_pos (cycleLoc π.perm μ i) with h0 | hpos
  · have hL := unsignedCycleLen_pos π.perm μ
    refine ⟨μ, hμmem, unsignedCycleLen π.perm μ - 1, Nat.sub_lt hL Nat.one_pos, ?_⟩
    rw [Nat.sub_add_cancel hL, pow_unsignedCycleLen_apply]; simpa [μ, h0] using hspec.2
  · refine ⟨μ, hμmem, cycleLoc π.perm μ i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hspec.1, ?_⟩
    dsimp only [μ]; rw [Nat.sub_add_cancel hpos]; exact hspec.2
private theorem length_saSwFirstHalvesList {n : ℕ} (π : SignedPerm n) :
    (saSwFirstHalvesList π).length = n := by
  simpa using (map_pmAbsFin_saSwFirstHalvesList_perm π).length_eq
private theorem pow_signedPermToPmPerm_pmNeg {n : ℕ} (π : SignedPerm n) (k : ℕ) (x : pmSet n) :
    ((signedPermToPmPerm π) ^ k) (pmNeg x) = pmNeg (((signedPermToPmPerm π) ^ k) x) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, signedPermToPmPerm_pmNeg, ← Equiv.Perm.mul_apply,
      ← pow_succ']
private theorem pow_unsignedCycleLen_negMemPmSet {n : ℕ} (π : SignedPerm n) (μ : Fin n) :
    ((signedPermToPmPerm π) ^ (unsignedCycleLen π.perm μ)) (negMemPmSet μ) =
      if IsNonSplitBaseAt π μ then posMemPmSet μ else negMemPmSet μ := by
  rw [← pmNeg_posMemPmSet, pow_signedPermToPmPerm_pmNeg, pow_signedPermToPmPerm_posMemPmSet,
    pow_unsignedCycleLen_apply]
  have hodd : Odd #{r ∈ Finset.range (unsignedCycleLen π.perm μ) |
      π.IsNegative ((π.perm ^ r) μ)} ↔ IsNonSplitBaseAt π μ := by
    rw [isNonSplitBaseAt_iff_odd_card_neg, ← image_range_unsignedCycleLen π.perm μ,
      Finset.filter_image, Finset.card_image_of_injOn]
    intro a ha b hb hab; exact pow_injOn_range_unsignedCycleLen π.perm μ
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  by_cases h : IsNonSplitBaseAt π μ
  · rw [ite_eq_left (hodd.mpr h), ite_eq_left h, pmNeg_negMemPmSet]
  · rw [ite_eq_right (mt hodd.mp h), ite_eq_right h, pmNeg_posMemPmSet]
private def saSwCyclesOfMin {n : ℕ} (π : SignedPerm n) (μ : Fin n) : List (List ℤ) :=
  let B := (saSwFirstHalf π μ).map Subtype.val
  if IsNonSplitBaseAt π μ then [B ++ B.map (-·)] else [B, B.map (-·)]

/-- The Sagan--Swanson standard-form cycle decomposition $\pi = c_1 \cdots c_k$ of `π`. -/
def saSwStandardCycles {n : ℕ} (π : SignedPerm n) : List (List ℤ) :=
  let S := Finset.univ.filter (IsCycleMin π.perm)
  ((List.finRange #S).map (S.orderEmbOfFin rfl)).flatMap fun μ ↦
    let B : List ℤ := (List.range (unsignedCycleLen π.perm μ)).map fun r ↦
      (((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ)).1
    if IsNonSplitBaseAt π μ then [B ++ B.map (-·)] else [B, B.map (-·)]
/-- Definitional unfolding of `saSwStandardCycles`. -/
theorem saSwStandardCycles_def {n : ℕ} (π : SignedPerm n) : saSwStandardCycles π =
    let S := Finset.univ.filter (IsCycleMin π.perm)
    ((List.finRange #S).map (S.orderEmbOfFin rfl)).flatMap fun μ ↦
      let B : List ℤ := (List.range (unsignedCycleLen π.perm μ)).map fun r ↦
        (((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ)).1
      if IsNonSplitBaseAt π μ then [B ++ B.map (-·)] else [B, B.map (-·)] := by rfl
private theorem saSwStandardCycles_eq_flatMap {n : ℕ} (π : SignedPerm n) :
    saSwStandardCycles π = (saSwCycleMinList π.perm).flatMap (saSwCyclesOfMin π) := by
  rw [saSwStandardCycles, saSwCycleMinList]; congr 1; funext μ
  simp only [saSwCyclesOfMin, saSwFirstHalf, List.map_map, Function.comp_def]
private def saSwFullPmList {n : ℕ} (π : SignedPerm n) : List (pmSet n) :=
  (saSwCycleMinList π.perm).flatMap (fun μ ↦ saSwFirstHalf π μ ++ (saSwFirstHalf π μ).map pmNeg)
private theorem length_saSwFullPmList {n : ℕ} (π : SignedPerm n) :
    (saSwFullPmList π).length = 2 * n := by
  have h1 : ∀ l : List (Fin n),
      (l.flatMap (fun μ ↦ saSwFirstHalf π μ ++ (saSwFirstHalf π μ).map pmNeg)).length =
        2 * (l.flatMap (saSwFirstHalf π)).length := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih]; omega
  have h2 := h1 (saSwCycleMinList π.perm)
  change (saSwFullPmList π).length = 2 * (saSwFirstHalvesList π).length at h2
  rw [h2, length_saSwFirstHalvesList]
/-- The full $2n$-letter Sagan--Swanson standard-form word list $w_1, \dots, w_{2n}$ of `π`. -/
def saSwFullList {n : ℕ} (π : SignedPerm n) : List ℤ := (saSwStandardCycles π).flatten
/-- Definitional unfolding of `saSwFullList`. -/
theorem saSwFullList_def {n : ℕ} (π : SignedPerm n) :
    saSwFullList π = (saSwStandardCycles π).flatten := by rfl
private theorem saSwFullList_eq_map_val {n : ℕ} (π : SignedPerm n) :
    saSwFullList π = (saSwFullPmList π).map Subtype.val := by
  rw [saSwFullList, saSwStandardCycles_eq_flatMap, saSwFullPmList]
  induction saSwCycleMinList π.perm with | nil => rfl | cons μ t ih =>
    simp only [List.flatMap_cons, List.flatten_append, ih, List.map_append, saSwCyclesOfMin]
    have hneg : ((saSwFirstHalf π μ).map pmNeg).map Subtype.val =
        ((saSwFirstHalf π μ).map Subtype.val).map (-·) := by
      simp [List.map_map, Function.comp_def, val_pmNeg]
    by_cases h : IsNonSplitBaseAt π μ
    · rw [ite_eq_left h]; simp [hneg]
    · rw [ite_eq_right h]; simp [hneg]
/-- Length of `saSwFullList π` equals `2 * n`. -/
theorem saSwFullList_length {n : ℕ} (π : SignedPerm n) : (saSwFullList π).length = 2 * n := by
  rw [saSwFullList_eq_map_val, List.length_map, length_saSwFullPmList]
/-- Minimum absolute value $\min_{x \in c} |x|$ of a cycle list `c : List ℤ` (`0` on `[]`). -/
def cycleMinNatAbs (c : List ℤ) : ℕ :=
  if h : (c.map Int.natAbs).toFinset.Nonempty then (c.map Int.natAbs).toFinset.min' h else 0
/-- Definitional unfolding of `cycleMinNatAbs`. -/
theorem cycleMinNatAbs_def (c : List ℤ) : cycleMinNatAbs c =
    if h : (c.map Int.natAbs).toFinset.Nonempty then (c.map Int.natAbs).toFinset.min' h
    else 0 := by rfl
private theorem cycleMinNatAbs_eq_iff {c : List ℤ} (hc : c ≠ []) {m : ℕ} :
    cycleMinNatAbs c = m ↔ (∀ x ∈ c, m ≤ x.natAbs) ∧ ((m : ℤ) ∈ c ∨ -(m : ℤ) ∈ c) := by
  have hne : (c.map Int.natAbs).toFinset.Nonempty := by
    cases c with | nil => contradiction | cons a _ => exact ⟨a.natAbs, by simp⟩
  rw [cycleMinNatAbs, dite_eq_left hne]; constructor
  · rintro rfl; refine ⟨fun x hx ↦
        Finset.min'_le _ _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)), ?_⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.min'_mem _ hne)) with ⟨x, hx, hxm⟩
    rcases Int.natAbs_eq x with h | h <;>
      [exact Or.inl (by rw [← hxm, ← h]; exact hx); exact Or.inr (by rw [← hxm, ← h]; exact hx)]
  · rintro ⟨hle, hmem⟩; refine le_antisymm ?_ ?_
    · apply Finset.min'_le; rw [List.mem_toFinset, List.mem_map]
      rcases hmem with h | h <;> [exact ⟨(m : ℤ), h, Int.natAbs_natCast m⟩;
        exact ⟨-(m : ℤ), h, by simp⟩]
    · apply Finset.le_min'; intro a ha
      rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨x, hx, rfl⟩; exact hle x hx
private theorem mem_saSwFirstHalf_abs {n : ℕ} {π : SignedPerm n} {μ : Fin n} {x : pmSet n}
    (hμ : IsCycleMin π.perm μ) (hx : x ∈ saSwFirstHalf π μ) : μ.val + 1 ≤ x.1.natAbs := by
  rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
  have hle : μ ≤ (π.perm ^ (r + 1)) μ :=
    (isCycleMin_iff.mp hμ) _ ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
  have habs := val_pmAbsFin_add_one (((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ))
  rw [pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_negMemPmSet] at habs
  have : μ.val ≤ ((π.perm ^ (r + 1)) μ).val := hle; omega
private theorem saSwFirstHalf_last {n : ℕ} (π : SignedPerm n) (μ : Fin n) :
    ∃ hne : saSwFirstHalf π μ ≠ [], (saSwFirstHalf π μ).getLast hne =
      if IsNonSplitBaseAt π μ then posMemPmSet μ else negMemPmSet μ := by
  have hL := unsignedCycleLen_pos π.perm μ
  have hne : saSwFirstHalf π μ ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp [saSwFirstHalf] at this; omega
  refine ⟨hne, ?_⟩; rw [List.getLast_eq_getElem]
  simp_rw [show (saSwFirstHalf π μ).length = unsignedCycleLen π.perm μ by simp [saSwFirstHalf]]
  simp only [saSwFirstHalf, List.getElem_map, List.getElem_range]
  have hpow := pow_unsignedCycleLen_negMemPmSet π μ; rwa [← Nat.sub_add_cancel hL] at hpow
private theorem saSwCyclesOfMin_spec {n : ℕ} (π : SignedPerm n) {μ : Fin n}
    (hμ : IsCycleMin π.perm μ) :
    (∀ c ∈ saSwCyclesOfMin π μ, c ≠ [] ∧ cycleMinNatAbs c = μ.val + 1) ∧
    (saSwCyclesOfMin π μ).Pairwise (fun c₁ c₂ ↦
      cycleMinNatAbs c₁ = μ.val + 1 ∧ cycleMinNatAbs c₂ = μ.val + 1 ∧
      -((μ.val + 1 : ℕ) : ℤ) ∈ c₁ ∧ ((μ.val + 1 : ℕ) : ℤ) ∈ c₂) ∧
    (∀ c ∈ saSwCyclesOfMin π μ, ∀ hc : c ≠ [],
      (c.getLast hc = ((μ.val + 1 : ℕ) : ℤ) ∨ c.getLast hc = -((μ.val + 1 : ℕ) : ℤ)) ∧
      ((∃ x ∈ c, -x ∈ c) → c.getLast hc = -((μ.val + 1 : ℕ) : ℤ))) := by
  let B := (saSwFirstHalf π μ).map Subtype.val; obtain ⟨hneB, hlastB⟩ := saSwFirstHalf_last π μ
  have hBne : B ≠ [] := mt List.map_eq_nil_iff.mp hneB
  have hB'ne : B.map (-·) ≠ [] := mt List.map_eq_nil_iff.mp hBne
  have hBlast := List.getLast_mem hneB
  have hminB : cycleMinNatAbs B = μ.val + 1 := by
    rw [cycleMinNatAbs_eq_iff hBne]; refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact mem_saSwFirstHalf_abs hμ hy
    · by_cases hns : IsNonSplitBaseAt π μ
      · rw [ite_eq_left hns] at hlastB
        exact Or.inl (List.mem_map.mpr ⟨_, hBlast, by rw [hlastB, val_posMemPmSet]; norm_cast⟩)
      · rw [ite_eq_right hns] at hlastB
        exact Or.inr (List.mem_map.mpr
          ⟨_, hBlast, by rw [hlastB, val_negMemPmSet]; push_cast; rfl⟩)
  have h1 := (cycleMinNatAbs_eq_iff hBne).mp hminB
  have hminB' : cycleMinNatAbs (B.map (-·)) = μ.val + 1 := by
    rw [cycleMinNatAbs_eq_iff hB'ne]
    refine ⟨fun x hx ↦ ?_, h1.2.elim (fun hm ↦ Or.inr (List.mem_map.mpr ⟨_, hm, rfl⟩))
        (fun hm ↦ Or.inl (List.mem_map.mpr ⟨_, hm, neg_neg _⟩))⟩
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; simpa using h1.1 y hy
  have hdisj : ∀ x ∈ B, -x ∉ B := fun x hx hneg ↦ by
    rcases List.mem_map.mp hx with ⟨_, hy₁, rfl⟩; rcases List.mem_map.mp hneg with ⟨_, hy₂, hne⟩
    rcases List.mem_map.mp hy₁ with ⟨r₁, hr₁, rfl⟩; rcases List.mem_map.mp hy₂ with ⟨r₂, hr₂, rfl⟩
    have heq : (π.perm ^ (r₁ + 1)) μ = (π.perm ^ (r₂ + 1)) μ := Fin.ext (by
      have hnat := congrArg Int.natAbs hne; simp only [Int.natAbs_neg] at hnat
      have ha1 := val_pmAbsFin_add_one (((signedPermToPmPerm π) ^ (r₁ + 1)) (negMemPmSet μ))
      have ha2 := val_pmAbsFin_add_one (((signedPermToPmPerm π) ^ (r₂ + 1)) (negMemPmSet μ))
      rw [pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_negMemPmSet] at ha1 ha2; omega)
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply] at heq
    have hr := pow_injOn_range_unsignedCycleLen π.perm μ (List.mem_range.mp hr₁)
      (List.mem_range.mp hr₂) (π.perm.injective heq); subst hr
    have hnz := (mem_pmSet.mp (((signedPermToPmPerm π) ^ (r₁ + 1)) (negMemPmSet μ)).2).1; omega
  by_cases hns : IsNonSplitBaseAt π μ
  · dsimp only [saSwCyclesOfMin]; rw [ite_eq_left hns]
    refine ⟨fun c hc ↦ ?_, List.pairwise_singleton _ _, fun c hc hcne ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.append_ne_nil_of_left_ne_nil hBne _,
        (cycleMinNatAbs_eq_iff (List.append_ne_nil_of_left_ne_nil hBne _)).mpr ⟨fun x hx ↦ ?_,
          h1.2.elim (fun hm ↦ Or.inl (List.mem_append_left _ hm))
            (fun hm ↦ Or.inr (List.mem_append_left _ hm))⟩⟩
      rcases List.mem_append.mp hx with hxB | hxB'
      exacts [h1.1 x hxB, ((cycleMinNatAbs_eq_iff hB'ne).mp hminB').1 x hxB']
    · obtain rfl := List.mem_singleton.mp hc
      have hl : (B ++ B.map (-·)).getLast hcne = -((μ.val + 1 : ℕ) : ℤ) := by
        rw [List.getLast_append_of_ne_nil _ hB'ne]; dsimp only [B]
        rw [List.getLast_map, List.getLast_map, hlastB, ite_eq_left hns, val_posMemPmSet]
        push_cast; rfl
      exact ⟨Or.inr hl, fun _ ↦ hl⟩
  · dsimp only [saSwCyclesOfMin]; rw [ite_eq_right hns]
    have hB_last : B.getLast hBne = -((μ.val + 1 : ℕ) : ℤ) := by
      dsimp only [B]; rw [List.getLast_map, hlastB, ite_eq_right hns, val_negMemPmSet]
      push_cast; rfl
    have hB'_last : (B.map (-·)).getLast hB'ne = ((μ.val + 1 : ℕ) : ℤ) := by
      rw [List.getLast_map, hB_last]; simp
    refine ⟨fun c hc ↦ ?_, List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, List.pairwise_singleton _ _⟩,
        fun c hc hcne ↦ ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      exacts [⟨hBne, hminB⟩, (List.mem_singleton.mp hc') ▸ ⟨hB'ne, hminB'⟩]
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨hminB, hminB', hB_last ▸ List.getLast_mem hBne, hB'_last ▸ List.getLast_mem hB'ne⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨Or.inr hB_last, fun _ ↦ hB_last⟩
      · obtain rfl := List.mem_singleton.mp hc'
        refine ⟨Or.inl hB'_last, fun ⟨x, hx, hnegx⟩ ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hnegx with ⟨b, hb, _⟩
        exact absurd (show b = -a by omega ▸ hb) (hdisj a ha)
/-- Sagan--Swanson standard-form conditions (1)–(3) on `saSwStandardCycles π`. -/
theorem saSwStandardCycles_spec {n : ℕ} (π : SignedPerm n) :
    (saSwStandardCycles π).Pairwise (fun c₁ c₂ ↦ cycleMinNatAbs c₁ ≤ cycleMinNatAbs c₂ ∧
      (cycleMinNatAbs c₁ = cycleMinNatAbs c₂ →
        -(cycleMinNatAbs c₁ : ℤ) ∈ c₁ ∧ (cycleMinNatAbs c₁ : ℤ) ∈ c₂)) ∧
    (∀ c ∈ saSwStandardCycles π, c ≠ [] ∧ ∀ hc : c ≠ [],
      let m := cycleMinNatAbs c
      (c.getLast hc = (m : ℤ) ∨ c.getLast hc = -(m : ℤ)) ∧
      ((∃ x ∈ c, -x ∈ c) → c.getLast hc = -(m : ℤ))) := by
  rw [saSwStandardCycles_eq_flatMap]; refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun μ hμ ↦ ((saSwCyclesOfMin_spec π ((mem_saSwCycleMinList_iff π.perm μ).mp
        hμ)).2.1).imp fun h ↦
        ⟨by rw [h.1, h.2.1], fun _ ↦ ⟨by rw [h.1]; exact h.2.2.1, by rw [h.1]; exact h.2.2.2⟩⟩,
      ?_⟩
    refine (saSwCycleMinList_pairwise_lt π.perm).imp_of_mem
      fun {μ₁ μ₂} hμ₁ hμ₂ hlt c₁ hc₁ c₂ hc₂ ↦ ?_
    have hm1 := (saSwCyclesOfMin_spec π ((mem_saSwCycleMinList_iff π.perm μ₁).mp hμ₁)).1 c₁ hc₁
    have hm2 := (saSwCyclesOfMin_spec π ((mem_saSwCycleMinList_iff π.perm μ₂).mp hμ₂)).1 c₂ hc₂
    have hlt' : cycleMinNatAbs c₁ < cycleMinNatAbs c₂ := by rw [hm1.2, hm2.2]; omega
    exact ⟨le_of_lt hlt', fun heq ↦ absurd heq (ne_of_lt hlt')⟩
  · rcases List.mem_flatMap.mp hc with ⟨μ, hμ, hcμ⟩
    have hb := saSwCyclesOfMin_spec π ((mem_saSwCycleMinList_iff π.perm μ).mp hμ)
    obtain ⟨hcne, hm⟩ := hb.1 c hcμ
    exact ⟨hcne, fun hcne' ↦ by simpa [hm] using hb.2.2 c hcμ hcne'⟩
/-- Full $2n$-letter Sagan--Swanson standard-form word $w : \mathrm{Fin}\,(2n) \to \mathbb{Z}$.
-/
def saSwWord {n : ℕ} (π : SignedPerm n) : Fin (2 * n) → ℤ :=
  fun k ↦ (saSwFullList π)[k.val]'(by rw [saSwFullList_length]; exact k.isLt)
/-- Definitional unfolding of `saSwWord`. -/
theorem saSwWord_def {n : ℕ} (π : SignedPerm n) : saSwWord π =
    fun k ↦ (saSwFullList π)[k.val]'(by rw [saSwFullList_length]; exact k.isLt) := by rfl
/-- Sagan--Swanson inversion set
$\mathrm{Inv}(\pi) = \{(i, j) \mid i < j \wedge |w_j| < w_i\}$. -/
def saSwInvSet {n : ℕ} (π : SignedPerm n) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ((saSwWord π p.2).natAbs : ℤ) < saSwWord π p.1
/-- Definitional unfolding of `saSwInvSet`. -/
theorem saSwInvSet_def {n : ℕ} (π : SignedPerm n) : saSwInvSet π = Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ ((saSwWord π p.2).natAbs : ℤ) < saSwWord π p.1 := by rfl
/-- Membership characterization for `saSwInvSet`. -/
@[simp] theorem mem_saSwInvSet {n : ℕ} {π : SignedPerm n} {p : Fin (2 * n) × Fin (2 * n)} :
    p ∈ saSwInvSet π ↔ p.1 < p.2 ∧ ((saSwWord π p.2).natAbs : ℤ) < saSwWord π p.1 := by
  simp [saSwInvSet_def]
/-- Sagan--Swanson inversion number $\mathrm{inv}(\pi) = \#\mathrm{Inv}(\pi)$. -/
def saSwInv {n : ℕ} (π : SignedPerm n) : ℕ := #(saSwInvSet π)
/-- Definitional unfolding of `saSwInv`. -/
theorem saSwInv_def {n : ℕ} (π : SignedPerm n) : saSwInv π = #(saSwInvSet π) := by rfl

/-! ### Shortened form $\sigma$, subsets $A, B, C, D$, and repaired decomposition -/

/-- The shortened Sagan--Swanson word list $\sigma_1, \dots, \sigma_n$ of `π`. -/
def saSwShortList {n : ℕ} (π : SignedPerm n) : List ℤ :=
  let S := Finset.univ.filter (IsCycleMin π.perm)
  ((List.finRange #S).map (S.orderEmbOfFin rfl)).flatMap fun μ ↦
    (List.range (unsignedCycleLen π.perm μ)).map fun r ↦
      (((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ)).1
/-- Definitional unfolding of `saSwShortList`. -/
theorem saSwShortList_def {n : ℕ} (π : SignedPerm n) : saSwShortList π =
    let S := Finset.univ.filter (IsCycleMin π.perm)
    ((List.finRange #S).map (S.orderEmbOfFin rfl)).flatMap fun μ ↦
      (List.range (unsignedCycleLen π.perm μ)).map fun r ↦
        (((signedPermToPmPerm π) ^ (r + 1)) (negMemPmSet μ)).1 := by rfl
private theorem saSwShortList_eq_map_val {n : ℕ} (π : SignedPerm n) :
    saSwShortList π = (saSwFirstHalvesList π).map Subtype.val := by
  rw [saSwShortList, saSwFirstHalvesList, saSwCycleMinList, List.map_flatMap]
  congr 1; funext μ; simp [saSwFirstHalf, List.map_map]
/-- Length of `saSwShortList π` equals `n`. -/
theorem saSwShortList_length {n : ℕ} (π : SignedPerm n) : (saSwShortList π).length = n := by
  rw [saSwShortList_eq_map_val, List.length_map, length_saSwFirstHalvesList]
private def saSwShortPm {n : ℕ} (π : SignedPerm n) (i : Fin n) : pmSet n :=
  (saSwFirstHalvesList π)[i.val]'(by rw [length_saSwFirstHalvesList]; exact i.isLt)
/-- The shortened form $\sigma : \mathrm{Fin}\,n \to \mathbb{Z}$ of `π`. -/
def saSwShortWord {n : ℕ} (π : SignedPerm n) : Fin n → ℤ :=
  fun i ↦ (saSwShortList π)[i.val]'(by rw [saSwShortList_length]; exact i.isLt)
/-- Definitional unfolding of `saSwShortWord`. -/
theorem saSwShortWord_def {n : ℕ} (π : SignedPerm n) : saSwShortWord π =
    fun i ↦ (saSwShortList π)[i.val]'(by rw [saSwShortList_length]; exact i.isLt) := by rfl
private theorem saSwShortWord_eq_val_pm {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    saSwShortWord π i = (saSwShortPm π i).1 := by
  simp only [saSwShortWord, saSwShortPm]
  have h := saSwShortList_eq_map_val π; simp_rw [h]; rw [List.getElem_map]
/-- Every entry of `saSwShortWord π` is nonzero. -/
theorem saSwShortWord_ne_zero {n : ℕ} (π : SignedPerm n) (i : Fin n) : saSwShortWord π i ≠ 0 := by
  rw [saSwShortWord_eq_val_pm]; exact (mem_pmSet.mp (saSwShortPm π i).2).1
/-- Every entry of `saSwShortWord π` has absolute value at most `n`. -/
theorem saSwShortWord_natAbs_le {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    (saSwShortWord π i).natAbs ≤ n := by
  rw [saSwShortWord_eq_val_pm]; exact (mem_pmSet.mp (saSwShortPm π i).2).2
/-- The unsigned permutation $|\sigma| \in S_n$ formed from `saSwShortWord π`. -/
def saSwShortIdxPerm {n : ℕ} (π : SignedPerm n) : Equiv.Perm (Fin n) :=
  permOfInj (fun k ↦ pmAbsFin (saSwShortPm π k)) (fun k₁ k₂ hk ↦ Fin.ext (by
    have hnd := (map_pmAbsFin_saSwFirstHalvesList_perm π).nodup_iff.mpr (List.nodup_finRange n)
    have hk' : ((saSwFirstHalvesList π).map pmAbsFin)[k₁.val]'(by
        simp [length_saSwFirstHalvesList]) =
        ((saSwFirstHalvesList π).map pmAbsFin)[k₂.val]'(by
        simp [length_saSwFirstHalvesList]) := by
      simpa [saSwShortPm, List.getElem_map] using hk
    exact hnd.getElem_inj_iff.mp hk'))
private theorem saSwShortIdxPerm_apply_pmAbsFin {n : ℕ} (π : SignedPerm n) (k : Fin n) :
    saSwShortIdxPerm π k = pmAbsFin (saSwShortPm π k) := permOfInj_apply _ _ k
/-- Relation `(saSwShortWord π k).natAbs = (saSwShortIdxPerm π k).val + 1`. -/
theorem natAbs_saSwShortWord {n : ℕ} (π : SignedPerm n) (k : Fin n) :
    (saSwShortWord π k).natAbs = (saSwShortIdxPerm π k).val + 1 := by
  rw [saSwShortIdxPerm_apply_pmAbsFin, saSwShortWord_eq_val_pm, val_pmAbsFin_add_one]
/-- Zero-based index `(saSwShortIdxPerm π k).val = (saSwShortWord π k).natAbs - 1`. -/
theorem val_saSwShortIdxPerm {n : ℕ} (π : SignedPerm n) (k : Fin n) :
    (saSwShortIdxPerm π k).val = (saSwShortWord π k).natAbs - 1 := by
  have := natAbs_saSwShortWord π k; omega
/-- Predicate asserting that $\sigma(i)$ and $\sigma(j)$ lie in the same cycle of $\pi$. -/
def saSwSameCycle {n : ℕ} (π : SignedPerm n) (i j : Fin n) : Prop :=
  π.perm.SameCycle (saSwShortIdxPerm π i) (saSwShortIdxPerm π j)
/-- Definitional characterization of `saSwSameCycle`. -/
theorem saSwSameCycle_iff {n : ℕ} {π : SignedPerm n} {i j : Fin n} :
    saSwSameCycle π i j ↔ π.perm.SameCycle (saSwShortIdxPerm π i) (saSwShortIdxPerm π j) := by
  rfl
/-- Decidability of `saSwSameCycle`. -/
instance instDecidableRelSaSwSameCycle {n : ℕ} (π : SignedPerm n) :
    DecidableRel (saSwSameCycle π) := fun i j ↦ decidable_of_iff
  (π.perm.SameCycle (saSwShortIdxPerm π i) (saSwShortIdxPerm π j)) saSwSameCycle_iff.symm
private theorem saSwSameCycle_iff_cycleMinOf {n : ℕ} (π : SignedPerm n) (i j : Fin n) :
    saSwSameCycle π i j ↔
      cycleMinOf π.perm (saSwShortIdxPerm π i) = cycleMinOf π.perm (saSwShortIdxPerm π j) :=
  ⟨fun h ↦ cycleMinOf_eq_of_sameCycle (saSwSameCycle_iff.mp h), fun heq ↦
    saSwSameCycle_iff.mpr ((sameCycle_cycleMinOf π.perm (saSwShortIdxPerm π i)).symm.trans
      (heq ▸ sameCycle_cycleMinOf π.perm (saSwShortIdxPerm π j)))⟩
/-- Subset $A$: $i < j$, $|\sigma(j)| < |\sigma(i)|$, different cycles. -/
def saSwA {n : ℕ} (π : SignedPerm n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
    ¬ saSwSameCycle π p.1 p.2
/-- Definitional unfolding of `saSwA`. -/
theorem saSwA_def {n : ℕ} (π : SignedPerm n) : saSwA π = Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      ¬ saSwSameCycle π p.1 p.2 := by rfl
/-- Membership characterization for `saSwA`. -/
@[simp] theorem mem_saSwA {n : ℕ} {π : SignedPerm n} {p : Fin n × Fin n} : p ∈ saSwA π ↔
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      ¬ saSwSameCycle π p.1 p.2 := by simp [saSwA_def]
/-- Subset $B$: $i < j$, $|\sigma(j)| < |\sigma(i)|$, same cycle, $\sigma(i) > 0$. -/
def saSwB {n : ℕ} (π : SignedPerm n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
    saSwSameCycle π p.1 p.2 ∧ 0 < saSwShortWord π p.1
/-- Definitional unfolding of `saSwB`. -/
theorem saSwB_def {n : ℕ} (π : SignedPerm n) : saSwB π = Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      saSwSameCycle π p.1 p.2 ∧ 0 < saSwShortWord π p.1 := by rfl
/-- Membership characterization for `saSwB`. -/
@[simp] theorem mem_saSwB {n : ℕ} {π : SignedPerm n} {p : Fin n × Fin n} : p ∈ saSwB π ↔
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      saSwSameCycle π p.1 p.2 ∧ 0 < saSwShortWord π p.1 := by simp [saSwB_def]
/-- Subset $C$: $i < j$, $|\sigma(j)| < |\sigma(i)|$, same cycle, $\sigma(i) < 0$. -/
def saSwC {n : ℕ} (π : SignedPerm n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
    saSwSameCycle π p.1 p.2 ∧ saSwShortWord π p.1 < 0
/-- Definitional unfolding of `saSwC`. -/
theorem saSwC_def {n : ℕ} (π : SignedPerm n) : saSwC π = Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      saSwSameCycle π p.1 p.2 ∧ saSwShortWord π p.1 < 0 := by rfl
/-- Membership characterization for `saSwC`. -/
@[simp] theorem mem_saSwC {n : ℕ} {π : SignedPerm n} {p : Fin n × Fin n} : p ∈ saSwC π ↔
    p.1 < p.2 ∧ (saSwShortWord π p.2).natAbs < (saSwShortWord π p.1).natAbs ∧
      saSwSameCycle π p.1 p.2 ∧ saSwShortWord π p.1 < 0 := by simp [saSwC_def]
/-- Subset $D$: $i < j$, $\sigma(i) < \sigma(j)$, same cycle. -/
def saSwD {n : ℕ} (π : SignedPerm n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  p.1 < p.2 ∧ saSwShortWord π p.1 < saSwShortWord π p.2 ∧ saSwSameCycle π p.1 p.2
/-- Definitional unfolding of `saSwD`. -/
theorem saSwD_def {n : ℕ} (π : SignedPerm n) : saSwD π = Finset.univ.filter fun p ↦
    p.1 < p.2 ∧ saSwShortWord π p.1 < saSwShortWord π p.2 ∧ saSwSameCycle π p.1 p.2 := by rfl
/-- Membership characterization for `saSwD`. -/
@[simp] theorem mem_saSwD {n : ℕ} {π : SignedPerm n} {p : Fin n × Fin n} : p ∈ saSwD π ↔
    p.1 < p.2 ∧ saSwShortWord π p.1 < saSwShortWord π p.2 ∧ saSwSameCycle π p.1 p.2 := by
  simp [saSwD_def]
/-- Cardinality $p_A(\pi) = |A|$. -/
def pA {n : ℕ} (π : SignedPerm n) : ℕ := #(saSwA π)
/-- Definitional unfolding of `pA`. -/
theorem pA_def {n : ℕ} (π : SignedPerm n) : pA π = #(saSwA π) := by rfl
/-- Cardinality $p_B(\pi) = |B|$. -/
def pB {n : ℕ} (π : SignedPerm n) : ℕ := #(saSwB π)
/-- Definitional unfolding of `pB`. -/
theorem pB_def {n : ℕ} (π : SignedPerm n) : pB π = #(saSwB π) := by rfl
/-- Cardinality $p_C(\pi) = |C|$. -/
def pC {n : ℕ} (π : SignedPerm n) : ℕ := #(saSwC π)
/-- Definitional unfolding of `pC`. -/
theorem pC_def {n : ℕ} (π : SignedPerm n) : pC π = #(saSwC π) := by rfl
/-- Cardinality $p_D(\pi) = |D|$. -/
def pD {n : ℕ} (π : SignedPerm n) : ℕ := #(saSwD π)
/-- Definitional unfolding of `pD`. -/
theorem pD_def {n : ℕ} (π : SignedPerm n) : pD π = #(saSwD π) := by rfl
/-- Every pair in $C$ also belongs to $D$. -/
theorem saSwC_subset_saSwD {n : ℕ} (π : SignedPerm n) : saSwC π ⊆ saSwD π := fun _ hp ↦ by
  rcases mem_saSwC.mp hp with ⟨hlt, hmag, hsc, hneg⟩; exact mem_saSwD.mpr ⟨hlt, by omega, hsc⟩
private def saSwShortIdx {n : ℕ} (π : SignedPerm n) (x : pmSet n) : Fin n :=
  (saSwShortIdxPerm π).symm (pmAbsFin x)
private theorem saSwShortIdx_saSwShortPm {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    saSwShortIdx π (saSwShortPm π i) = i := by
  rw [saSwShortIdx, ← saSwShortIdxPerm_apply_pmAbsFin π i, Equiv.symm_apply_apply]
private theorem saSwShortIdx_pmNeg {n : ℕ} (π : SignedPerm n) (x : pmSet n) :
    saSwShortIdx π (pmNeg x) = saSwShortIdx π x := by simp [saSwShortIdx]
private def toSaSwTag {n : ℕ} (π : SignedPerm n) (x : pmSet n) : Fin n × Bool :=
  let i := saSwShortIdx π x; (i, decide (x ≠ saSwShortPm π i))
private theorem toSaSwTag_val {n : ℕ} (π : SignedPerm n) (x : pmSet n) :
    x.1 = if (toSaSwTag π x).2 then -(saSwShortWord π (toSaSwTag π x).1)
      else saSwShortWord π (toSaSwTag π x).1 := by
  have habs : pmAbsFin x = pmAbsFin (saSwShortPm π (saSwShortIdx π x)) := by
    rw [← saSwShortIdxPerm_apply_pmAbsFin]; exact ((saSwShortIdxPerm π).apply_symm_apply _).symm
  have hv : x.1.natAbs = (saSwShortPm π (saSwShortIdx π x)).1.natAbs := by
    have h1 := val_pmAbsFin_add_one x
    have h2 := val_pmAbsFin_add_one (saSwShortPm π (saSwShortIdx π x))
    have h3 := congrArg Fin.val habs; omega
  rw [saSwShortWord_eq_val_pm]
  by_cases hxy : x = saSwShortPm π (saSwShortIdx π x)
  · have htag : toSaSwTag π x = (saSwShortIdx π x, false) :=
      Prod.ext rfl (decide_eq_false (not_not.mpr hxy))
    rw [htag, ite_eq_right_iff.mpr (by intro h; simp at h)]; exact congrArg Subtype.val hxy
  · have htag : toSaSwTag π x = (saSwShortIdx π x, true) := Prod.ext rfl (decide_eq_true hxy)
    rw [htag, ite_eq_left rfl]; dsimp only
    rcases Int.natAbs_eq x.1 with hx | hx <;>
      rcases Int.natAbs_eq (saSwShortPm π (saSwShortIdx π x)).1 with hy | hy
    exacts [absurd (Subtype.ext (by omega)) hxy, by omega, by omega,
      absurd (Subtype.ext (by omega)) hxy]
private theorem toSaSwTag_of_mem_firstHalves {n : ℕ} {π : SignedPerm n} {x : pmSet n}
    (hx : x ∈ saSwFirstHalvesList π) : (toSaSwTag π x).2 = false := by
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  have hk' : k < n := by rwa [length_saSwFirstHalvesList] at hk
  change (toSaSwTag π (saSwShortPm π ⟨k, hk'⟩)).2 = false
  simp [toSaSwTag, saSwShortIdx_saSwShortPm]
private theorem toSaSwTag_pmNeg_of_mem_firstHalves {n : ℕ} {π : SignedPerm n} {x : pmSet n}
    (hx : x ∈ saSwFirstHalvesList π) : toSaSwTag π (pmNeg x) = (saSwShortIdx π x, true) := by
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  have hk' : k < n := by rwa [length_saSwFirstHalvesList] at hk
  have hEq : (saSwFirstHalvesList π)[k]'hk = saSwShortPm π ⟨k, hk'⟩ := rfl
  rw [hEq]; simp [toSaSwTag, saSwShortIdx_pmNeg, saSwShortIdx_saSwShortPm, pmNeg_ne_self]
private def saSwPosLT {n : ℕ} (π : SignedPerm n) (p q : Fin n × Bool) : Prop :=
  let μ₁ := cycleMinOf π.perm (saSwShortIdxPerm π p.1)
  let μ₂ := cycleMinOf π.perm (saSwShortIdxPerm π q.1)
  μ₁ < μ₂ ∨ (μ₁ = μ₂ ∧ ((p.2 = false ∧ q.2 = true) ∨ (p.2 = q.2 ∧ p.1 < q.1)))
private instance instDecidableRelSaSwPosLT {n : ℕ} (π : SignedPerm n) :
    DecidableRel (saSwPosLT π) := fun _ _ ↦ by dsimp only [saSwPosLT]; infer_instance
private theorem saSwPosLT_irrefl {n : ℕ} (π : SignedPerm n) (p : Fin n × Bool) :
    ¬ saSwPosLT π p p := by
  rintro (h | ⟨_, ⟨h1, h2⟩ | ⟨_, h⟩⟩)
  exacts [h.false, Bool.false_ne_true (h1.symm.trans h2), h.false]
private theorem saSwPosLT_asym {n : ℕ} (π : SignedPerm n) {p q : Fin n × Bool}
    (hpq : saSwPosLT π p q) (hqp : saSwPosLT π q p) : False := by
  rcases hpq with h1 | ⟨h1, ⟨hp, hq⟩ | ⟨hb1, hl1⟩⟩ <;>
    rcases hqp with h2 | ⟨h2, ⟨hq', hr⟩ | ⟨hb2, hl2⟩⟩
  exacts [(lt_trans h1 h2).false, (h2 ▸ h1).false, (h2 ▸ h1).false, (h1 ▸ h2).false,
    Bool.false_ne_true (hq'.symm.trans hq),
    Bool.false_ne_true (hp.symm.trans (hb2.symm.trans hq)), (h1 ▸ h2).false,
    Bool.false_ne_true (hq'.symm.trans (hb1.symm.trans hr)), (lt_trans hl1 hl2).false]
private theorem cycleMinOf_saSwShortIdx {n : ℕ} {π : SignedPerm n} {μ : Fin n}
    (hμ : IsCycleMin π.perm μ) {x : pmSet n} (hx : x ∈ saSwFirstHalf π μ) :
    cycleMinOf π.perm (saSwShortIdxPerm π (saSwShortIdx π x)) = μ := by
  rw [saSwShortIdx, Equiv.apply_symm_apply]; rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
  rw [pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_negMemPmSet]; exact cycleMinOf_pow hμ (r + 1)
private theorem saSwCycleMin_mono {n : ℕ} (π : SignedPerm n) {i j : Fin n} (hij : i < j) :
    cycleMinOf π.perm (saSwShortIdxPerm π i) ≤ cycleMinOf π.perm (saSwShortIdxPerm π j) := by
  have hc {μ} (hμ : IsCycleMin π.perm μ) {z} (hz : z ∈ saSwFirstHalf π μ) :
      cycleMinOf π.perm (pmAbsFin z) = μ := by
    simpa [saSwShortIdx, Equiv.apply_symm_apply] using cycleMinOf_saSwShortIdx hμ hz
  have hpw : (saSwFirstHalvesList π).Pairwise
      (fun x y ↦ cycleMinOf π.perm (pmAbsFin x) ≤ cycleMinOf π.perm (pmAbsFin y)) := by
    rw [saSwFirstHalvesList, List.pairwise_flatMap]; refine ⟨fun μ hμ ↦ ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]; intro a b ha hb _
      have hm := (mem_saSwCycleMinList_iff π.perm μ).mp hμ
      rw [hc hm (List.getElem_mem ha), hc hm (List.getElem_mem hb)]
    · refine (saSwCycleMinList_pairwise_lt π.perm).imp_of_mem
          fun {μ₁ μ₂} hμ₁ hμ₂ hlt x hx y hy ↦ ?_
      rw [hc ((mem_saSwCycleMinList_iff π.perm μ₁).mp hμ₁) hx,
        hc ((mem_saSwCycleMinList_iff π.perm μ₂).mp hμ₂) hy]; exact le_of_lt hlt
  have hg := List.pairwise_iff_getElem.mp hpw i.val j.val
    (by rw [length_saSwFirstHalvesList]; exact i.isLt)
    (by rw [length_saSwFirstHalvesList]; exact j.isLt) hij
  simp [saSwShortIdxPerm_apply_pmAbsFin, saSwShortPm, hg]
private theorem saSwFullPmList_pairwise_saSwPosLT {n : ℕ} (π : SignedPerm n) :
    (saSwFullPmList π).Pairwise (fun x y ↦ saSwPosLT π (toSaSwTag π x) (toSaSwTag π y)) := by
  have hidx_pw : (saSwFirstHalvesList π).Pairwise
      (fun x y ↦ saSwShortIdx π x < saSwShortIdx π y) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hi' : i < n := by rwa [length_saSwFirstHalvesList] at hi
    have hj' : j < n := by rwa [length_saSwFirstHalvesList] at hj
    change saSwShortIdx π (saSwShortPm π ⟨i, hi'⟩) < saSwShortIdx π (saSwShortPm π ⟨j, hj'⟩)
    rw [saSwShortIdx_saSwShortPm, saSwShortIdx_saSwShortPm]; exact hij
  have hhalf_pw := (List.pairwise_flatMap.mp hidx_pw).1
  rw [saSwFullPmList, List.pairwise_flatMap]; refine ⟨fun μ hμ ↦ ?_, ?_⟩
  · have hμmin := (mem_saSwCycleMinList_iff π.perm μ).mp hμ
    have hc {x} (hx : x ∈ saSwFirstHalf π μ) := cycleMinOf_saSwShortIdx hμmin hx
    have htag0 {x} (hx : x ∈ saSwFirstHalf π μ) : (toSaSwTag π x).2 = false :=
      toSaSwTag_of_mem_firstHalves (List.mem_flatMap.mpr ⟨μ, hμ, hx⟩)
    have htag1 {x} (hx : x ∈ saSwFirstHalf π μ) :
        toSaSwTag π (pmNeg x) = (saSwShortIdx π x, true) :=
      toSaSwTag_pmNeg_of_mem_firstHalves (List.mem_flatMap.mpr ⟨μ, hμ, hx⟩)
    rw [List.pairwise_append]; refine ⟨?_, ?_, fun x hx y hy ↦ ?_⟩
    · refine (hhalf_pw μ hμ).imp_of_mem fun {x y} hx hy hlt ↦ Or.inr ⟨by
          simp only [toSaSwTag]; rw [hc hx, hc hy], Or.inr ⟨by rw [htag0 hx, htag0 hy], hlt⟩⟩
    · rw [List.pairwise_map]; refine (hhalf_pw μ hμ).imp_of_mem fun {x y} hx hy hlt ↦ ?_
      rw [htag1 hx, htag1 hy]; exact Or.inr ⟨by rw [hc hx, hc hy], Or.inr ⟨rfl, hlt⟩⟩
    · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; rw [htag1 hz]
      exact Or.inr ⟨by simp only [toSaSwTag]; rw [hc hx, hc hz], Or.inl ⟨htag0 hx, rfl⟩⟩
  · refine (saSwCycleMinList_pairwise_lt π.perm).imp_of_mem fun {μ₁ μ₂} hμ₁ hμ₂ hlt x hx y hy ↦ ?_
    have hc {μ} (hμ : IsCycleMin π.perm μ) {z}
        (hz : z ∈ saSwFirstHalf π μ ++ (saSwFirstHalf π μ).map pmNeg) :
        cycleMinOf π.perm (saSwShortIdxPerm π (toSaSwTag π z).1) = μ := by
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact cycleMinOf_saSwShortIdx hμ hz1
      · rcases List.mem_map.mp hz2 with ⟨w, hw, rfl⟩
        simpa [toSaSwTag, saSwShortIdx_pmNeg] using cycleMinOf_saSwShortIdx hμ hw
    exact Or.inl (by rw [hc ((mem_saSwCycleMinList_iff π.perm μ₁).mp hμ₁) hx,
      hc ((mem_saSwCycleMinList_iff π.perm μ₂).mp hμ₂) hy]; exact hlt)
private noncomputable def saSwPosEquiv {n : ℕ} (π : SignedPerm n) : Fin (2 * n) ≃ Fin n × Bool :=
  let f : Fin (2 * n) → Fin n × Bool := fun k ↦
    toSaSwTag π ((saSwFullPmList π)[k.val]'(by rw [length_saSwFullPmList]; exact k.isLt))
  have hpw := List.pairwise_iff_getElem.mp (saSwFullPmList_pairwise_saSwPosLT π)
  have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
    dsimp only [f] at heq; rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    exacts [absurd (heq ▸ hpw k₁.val k₂.val _ _ hlt) (saSwPosLT_irrefl π _), rfl,
      absurd (heq ▸ hpw k₂.val k₁.val _ _ hgt) (saSwPosLT_irrefl π _)]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]⟩)
private theorem saSwPosEquiv_lt_iff {n : ℕ} (π : SignedPerm n) (k₁ k₂ : Fin (2 * n)) :
    k₁ < k₂ ↔ saSwPosLT π (saSwPosEquiv π k₁) (saSwPosEquiv π k₂) :=
  have hpw := List.pairwise_iff_getElem.mp (saSwFullPmList_pairwise_saSwPosLT π)
  ⟨fun hlt ↦ hpw k₁.val k₂.val _ _ hlt, fun hp ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    exacts [hlt, absurd hp (saSwPosLT_irrefl π _),
      absurd hp (fun h ↦ saSwPosLT_asym π h (hpw k₂.val k₁.val _ _ hgt))]⟩
private theorem saSwWord_eq_saSwPosEquiv {n : ℕ} (π : SignedPerm n) (k : Fin (2 * n)) :
    saSwWord π k = if (saSwPosEquiv π k).2 then -(saSwShortWord π (saSwPosEquiv π k).1)
      else saSwShortWord π (saSwPosEquiv π k).1 := by
  have h2 : saSwWord π k =
      ((saSwFullPmList π)[k.val]'(by rw [length_saSwFullPmList]; exact k.isLt)).1 := by
    simp only [saSwWord]; have hfl := saSwFullList_eq_map_val π
    simp_rw [hfl]; rw [List.getElem_map]
  rw [h2]; exact toSaSwTag_val π _
private theorem saSwPosLT_pair_iff {n : ℕ} (π : SignedPerm n) {i j : Fin n} (hij : i < j)
    (b₁ b₂ : Bool) :
    (saSwPosLT π (i, b₁) (j, b₂) ↔
      ¬ saSwSameCycle π i j ∨ (b₁ = false ∧ b₂ = true) ∨ b₁ = b₂) ∧
    (saSwPosLT π (j, b₁) (i, b₂) ↔ saSwSameCycle π i j ∧ b₁ = false ∧ b₂ = true) := by
  have hμle := saSwCycleMin_mono π hij
  by_cases hsc : saSwSameCycle π i j
  · have hμeq := (saSwSameCycle_iff_cycleMinOf π i j).mp hsc
    simp only [saSwPosLT, hμeq, lt_self_iff_false, false_or, true_and, hsc, not_true_eq_false]
    constructor <;> cases b₁ <;> cases b₂ <;> simp [hij, hij.not_gt]
  · have hμlt : cycleMinOf π.perm (saSwShortIdxPerm π i) <
        cycleMinOf π.perm (saSwShortIdxPerm π j) :=
      lt_of_le_of_ne hμle (mt (saSwSameCycle_iff_cycleMinOf π i j).mpr hsc)
    simp only [saSwPosLT, hμlt, hμlt.not_gt, hsc, not_false_eq_true, false_and, true_or,
      false_or, iff_self, true_and]
    exact ⟨fun ⟨h, _⟩ ↦ hμlt.ne h.symm, False.elim⟩
private theorem saSw_fiber_arith (a b : ℤ) (sc : Prop) [Decidable sc]
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : |a| ≠ |b|) :
    ((if |b| < -a then 1 else 0) + (if ¬sc ∧ |b| < -a then 1 else 0) +
      ((if |b| < a then 1 else 0) + (if |b| < a then 1 else 0))) +
      (if sc ∧ |a| < b then 1 else 0) =
    (if |b| < |a| ∧ ¬sc then 2 else 0) + (if |b| < |a| ∧ sc ∧ 0 < a then 2 else 0) +
      if a < b ∧ sc then 1 else 0 := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    first | rw [abs_of_neg ha', abs_of_neg hb'] at hne ⊢
          | rw [abs_of_neg ha', abs_of_pos hb'] at hne ⊢
          | rw [abs_of_pos ha', abs_of_neg hb'] at hne ⊢
          | rw [abs_of_pos ha', abs_of_pos hb'] at hne ⊢
  all_goals by_cases hsc : sc <;> simp [hsc] <;> split_ifs <;> omega
private theorem saSwPosEquiv_bij_card {n : ℕ} (π : SignedPerm n) :
    saSwInv π = #(Finset.univ.filter fun q : (Fin n × Bool) × (Fin n × Bool) ↦
      saSwPosLT π q.1 q.2 ∧
        (((if q.2.2 then -(saSwShortWord π q.2.1) else saSwShortWord π q.2.1).natAbs : ℤ) <
          (if q.1.2 then -(saSwShortWord π q.1.1) else saSwShortWord π q.1.1))) := by
  let e := saSwPosEquiv π; rw [saSwInv_def]
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp; rcases mem_saSwInvSet.mp hp with ⟨hlt, hinv⟩
    rw [saSwWord_eq_saSwPosEquiv, saSwWord_eq_saSwPosEquiv] at hinv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (saSwPosEquiv_lt_iff π p.1 p.2).mp hlt, hinv⟩
  · intro _ _ _ _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext (e.injective h.1) (e.injective h.2)
  · intro q hq; rcases Finset.mem_filter.mp hq with ⟨_, hlt, hinv⟩
    refine ⟨(e.symm q.1, e.symm q.2), mem_saSwInvSet.mpr ⟨?_, ?_⟩, by simp⟩
    · dsimp only [e]; rw [saSwPosEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hlt
    · dsimp only [e]; rw [saSwWord_eq_saSwPosEquiv, saSwWord_eq_saSwPosEquiv,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hinv
/-- Repaired flag-statistic decomposition (Proposition, lines 1217–1220):
$\mathrm{inv}(\pi) = 2(p_A + p_B) + p_D$. -/
theorem saSwInv_eq_repaired {n : ℕ} (π : SignedPerm n) :
    saSwInv π = 2 * (pA π + pB π) + pD π := by
  let valFn : Fin n × Bool → ℤ := fun q ↦
    if q.2 then -(saSwShortWord π q.1) else saSwShortWord π q.1
  let f : Fin n → Fin n → ℕ := fun i j ↦ ∑ b₁ : Bool, ∑ b₂ : Bool,
    if saSwPosLT π (i, b₁) (j, b₂) ∧ ((valFn (j, b₂)).natAbs : ℤ) < valFn (i, b₁) then 1 else 0
  have hdiag : ∀ i : Fin n, f i i = 0 := fun i ↦ Finset.sum_eq_zero fun b₁ _ ↦
    Finset.sum_eq_zero fun b₂ _ ↦ ite_eq_right_iff.mpr fun ⟨_, hinv⟩ ↦ by
      have h1 : (valFn (i, b₂)).natAbs = (saSwShortWord π i).natAbs := by
        dsimp only [valFn]; cases b₂ <;> simp
      rw [h1] at hinv; dsimp only [valFn] at hinv
      cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinv <;> omega
  have hcard : saSwInv π = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    rw [saSwPosEquiv_bij_card π, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, f, valFn]; rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ p : Fin n × Fin n, if p.1 < p.2 then f p.1 p.2 + f p.2 p.1 else 0 := by
    have hpt : ∀ i j : Fin n,
        f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
      · rw [ite_eq_right (lt_irrefl i), hdiag i, zero_add]
      · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]
    calc ∑ i : Fin n, ∑ j : Fin n, f i j
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
            (∑ j : Fin n, ∑ i : Fin n, if j < i then f i j else 0) := by
          simp_rw [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
      _ = ∑ p : Fin n × Fin n, if p.1 < p.2 then f p.1 p.2 + f p.2 p.1 else 0 := by
          rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i < j
          · rw [ite_eq_left hij]; dsimp only; rw [ite_eq_left hij, ite_eq_left hij]
          · rw [ite_eq_right hij]; dsimp only; rw [ite_eq_right hij, ite_eq_right hij]
  have hpair : ∀ i j : Fin n, (if i < j then f i j + f j i else 0) =
      (if (i, j) ∈ saSwA π then 2 else 0) + (if (i, j) ∈ saSwB π then 2 else 0) +
        (if (i, j) ∈ saSwD π then 1 else 0) := fun i j ↦ by
    by_cases hij : i < j
    · rw [ite_eq_left hij]; dsimp only [f]; simp_rw [Fintype.sum_bool]
      have hne := ne_of_lt hij
      have hsi_nz := saSwShortWord_ne_zero π i; have hsj_nz := saSwShortWord_ne_zero π j
      have hab_abs_ne : |saSwShortWord π i| ≠ |saSwShortWord π j| := fun h ↦ by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
        have hnat := Int.ofNat.inj h; rw [natAbs_saSwShortWord, natAbs_saSwShortWord] at hnat
        exact hne ((saSwShortIdxPerm π).injective (Fin.ext (by omega)))
      have hmg_iff : (saSwShortWord π j).natAbs < (saSwShortWord π i).natAbs ↔
          |saSwShortWord π j| < |saSwShortWord π i| := by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.ofNat_lt]
      have hp_ij := fun b₁ b₂ ↦ (saSwPosLT_pair_iff π hij b₁ b₂).1
      have hp_ji := fun b₁ b₂ ↦ (saSwPosLT_pair_iff π hij b₁ b₂).2
      simp only [hp_ij, hp_ji, valFn, Int.natAbs_neg, Int.natCast_natAbs, mem_saSwA, mem_saSwB,
        mem_saSwD, hij, hmg_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and,
        and_true, false_and, and_false, or_false, or_true, and_self, add_zero, zero_add]
      exact saSw_fiber_arith (saSwShortWord π i) (saSwShortWord π j) (saSwSameCycle π i j)
        hsi_nz hsj_nz hab_abs_ne
    · rw [ite_eq_right hij, ite_eq_right (mt (fun h ↦ (mem_saSwA.mp h).1) hij),
        ite_eq_right (mt (fun h ↦ (mem_saSwB.mp h).1) hij),
        ite_eq_right (mt (fun h ↦ (mem_saSwD.mp h).1) hij)]
  rw [hcard, hsplit]; simp_rw [hpair, Finset.sum_add_distrib]
  have hsum : ∀ (S : Finset (Fin n × Fin n)) (c : ℕ),
      ∑ p : Fin n × Fin n, (if p ∈ S then c else 0) = c * #S := fun S c ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hsum (saSwA π) 2, hsum (saSwB π) 2, hsum (saSwD π) 1, one_mul, pA_def, pB_def, pD_def]
  omega
/-- Disjoint decomposition form of the repaired identity:
$\mathrm{inv}(\pi) = 2(p_A + p_B) + p_C + |D \setminus C|$. -/
theorem saSwInv_eq_disjoint {n : ℕ} (π : SignedPerm n) :
    saSwInv π = 2 * (pA π + pB π) + pC π + #(saSwD π \ saSwC π) := by
  have h := Finset.card_sdiff_add_card_eq_card (saSwC_subset_saSwD π)
  rw [saSwInv_eq_repaired, pC_def, pD_def]; omega

/-! ### Worked $B_9$ example, Remark 5.8 comparison, and $B_2$ / $B_9$ erratum witnesses -/

private theorem pairwise_lt_eq_of_forall_mem {n : ℕ} :
    ∀ {l₁ l₂ : List (Fin n)}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl | [], b :: _, _, _, h => by simpa using (h b).mpr (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).mp (by simp)
  | a :: _, b :: _, hp₁, hp₂, h => by
    have hab : a = b := by
      rcases (by simpa using (h a).mp (by simp) : a = b ∨ a ∈ _) with rfl | ha2; · rfl
      rcases (by simpa using (h b).mpr (by simp) : b = a ∨ b ∈ _) with rfl | hb1; · rfl
      exact absurd (lt_trans ((List.pairwise_cons.mp hp₁).1 b hb1)
        ((List.pairwise_cons.mp hp₂).1 a ha2)) (lt_irrefl a)
    subst hab; congr 1
    refine pairwise_lt_eq_of_forall_mem (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 fun x ↦ ?_
    have hx := h x; simp only [List.mem_cons] at hx
    exact ⟨fun hm ↦ (hx.mp (Or.inr hm)).resolve_left
        (ne_of_gt ((List.pairwise_cons.mp hp₁).1 _ hm)),
      fun hm ↦ (hx.mpr (Or.inr hm)).resolve_left
        (ne_of_gt ((List.pairwise_cons.mp hp₂).1 _ hm))⟩
private theorem signedPermPow_negMemPmSet_val_of_phiB {n : ℕ} (π : SignedPerm n)
    (μ j : Fin n) (k : ℕ) (hμj : cycleMinOf π.perm j = μ) (hloc : (phiB π j).2.natAbs = k + 1) :
    (((signedPermToPmPerm π) ^ k) (negMemPmSet μ)).1 =
      if 0 < (phiB π j).2 then -((j.val : ℤ) + 1) else (j.val : ℤ) + 1 := by
  have hloc' : cycleLoc π.perm μ j = k := by have h := phiB_natAbs_snd π j; rw [hμj] at h; omega
  have hspec := cycleLoc_spec (sameCycle_cycleMinOf π.perm j); rw [hμj, hloc'] at hspec
  let x := ((signedPermToPmPerm π) ^ k) (posMemPmSet μ)
  have hxabs : pmAbsFin x = j := by
    dsimp only [x]; rw [pmAbsFin_pow_signedPermToPmPerm, pmAbsFin_posMemPmSet, hspec.2]
  have hneg : ((signedPermToPmPerm π) ^ k) (negMemPmSet μ) = pmNeg x := by
    rw [← pmNeg_posMemPmSet, pow_signedPermToPmPerm_pmNeg]
  have hphi2 : (phiB π j).2 = (if 0 < x.1 then (1 : ℤ) else -1) * ((k : ℤ) + 1) := by
    rw [phiB_apply]; dsimp only; rw [hμj, hloc']
  have hxz : x.1 ≠ 0 := (mem_pmSet.mp x.2).1
  have hxval := val_pmAbsFin_add_one x; rw [hxabs] at hxval; rw [hneg, val_pmNeg, hphi2]
  by_cases hp : 0 < x.1
  · rw [ite_eq_left hp, ite_eq_left (by omega : 0 < (1 : ℤ) * ((k : ℤ) + 1))]; omega
  · rw [ite_eq_right hp, ite_eq_right (by omega : ¬ 0 < (-1 : ℤ) * ((k : ℤ) + 1))]; omega
private theorem list_getElem_funext {m : ℕ} {f : Fin m → ℤ} {l : List ℤ} {v : Fin m → ℤ}
    (hf : ∀ i : Fin m, ∃ hl : l.length = m, f i = l[i.val]'(hl ▸ i.isLt))
    (hl : l.length = m) (hvec : ∀ i : Fin m, l[i.val]'(hl ▸ i.isLt) = v i) : f = v := by
  funext i; exact (hf i).2.trans (hvec i)
private theorem examRG1_isCycleMin_iff (i : Fin 9) :
    IsCycleMin examRG1NonSplitPerm.perm i ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 := by
  rw [← phiB_snd_eq_one_iff, phiB_examRG1NonSplitPerm]; fin_cases i <;> decide
private theorem examRG1_cycleMinOf (i : Fin 9) :
    cycleMinOf examRG1NonSplitPerm.perm i = ![0, 1, 2, 1, 1, 5, 0, 2, 1] i := by
  have hrk : ∀ μ : Fin 9, (μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 5) →
      cycleMinRank examRG1NonSplitPerm.perm μ =
        if μ = 0 then 1 else if μ = 1 then 2 else if μ = 2 then 3 else 4 := fun μ hμ ↦ by
    rw [cycleMinRank_def]
    have hcard : ∀ a : Fin 9, #{ν : Fin 9 | IsCycleMin examRG1NonSplitPerm.perm ν ∧ ν < a} =
        #{ν : Fin 9 | (ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 5) ∧ ν < a} := fun a ↦ by
      congr 1; ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        examRG1_isCycleMin_iff]
    rw [hcard]; rcases hμ with rfl | rfl | rfl | rfl <;> decide
  have hmem := (examRG1_isCycleMin_iff _).mp (isCycleMin_cycleMinOf examRG1NonSplitPerm.perm i)
  have habs := phiB_natAbs_fst examRG1NonSplitPerm i; rw [phiB_examRG1NonSplitPerm] at habs
  rcases hmem with h | h | h | h <;> rw [h, hrk _ (by simp)] at habs <;> fin_cases i <;> simp_all
private theorem examRG1_data :
    saSwCycleMinList examRG1NonSplitPerm.perm = [0, 1, 2, 5] ∧
    (unsignedCycleLen examRG1NonSplitPerm.perm 0 = 2 ∧
      unsignedCycleLen examRG1NonSplitPerm.perm 1 = 4 ∧
      unsignedCycleLen examRG1NonSplitPerm.perm 2 = 2 ∧
      unsignedCycleLen examRG1NonSplitPerm.perm 5 = 1) ∧
    (¬ IsNonSplitBaseAt examRG1NonSplitPerm 0 ∧ IsNonSplitBaseAt examRG1NonSplitPerm 1 ∧
      IsNonSplitBaseAt examRG1NonSplitPerm 2 ∧ IsNonSplitBaseAt examRG1NonSplitPerm 5) := by
  have hmins : saSwCycleMinList examRG1NonSplitPerm.perm = [0, 1, 2, 5] :=
    pairwise_lt_eq_of_forall_mem (saSwCycleMinList_pairwise_lt _) (by decide) fun x ↦ by
      rw [mem_saSwCycleMinList_iff, examRG1_isCycleMin_iff]; simp
  have hcard : ∀ μ : Fin 9, IsCycleMin examRG1NonSplitPerm.perm μ →
      unsignedCycleLen examRG1NonSplitPerm.perm μ =
        #{j : Fin 9 | cycleMinOf examRG1NonSplitPerm.perm j = μ} := fun μ hμ ↦ by
    rw [unsignedCycleLen_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleMinOf_eq_iff, hμ]
  have hiff : ∀ μ : Fin 9, IsCycleMin examRG1NonSplitPerm.perm μ →
      (IsNonSplitBaseAt examRG1NonSplitPerm μ ↔ (phiB examRG1NonSplitPerm μ).1 < 0) :=
    fun μ hμ ↦ by rw [phiB_fst_lt_zero_iff, cycleMinOf_self hμ]
  have hm : IsCycleMin examRG1NonSplitPerm.perm 0 ∧ IsCycleMin examRG1NonSplitPerm.perm 1 ∧
      IsCycleMin examRG1NonSplitPerm.perm 2 ∧ IsCycleMin examRG1NonSplitPerm.perm 5 := by
    simp only [examRG1_isCycleMin_iff]; decide
  refine ⟨hmins, ?_, ?_⟩
  · rw [hcard 0 hm.1, hcard 1 hm.2.1, hcard 2 hm.2.2.1, hcard 5 hm.2.2.2]
    simp_rw [examRG1_cycleMinOf]; decide
  · rw [hiff 0 hm.1, hiff 1 hm.2.1, hiff 2 hm.2.2.1, hiff 5 hm.2.2.2, phiB_examRG1NonSplitPerm]
    decide
private theorem examRG1_firstHalf_vals :
    (saSwFirstHalf examRG1NonSplitPerm 0).map Subtype.val = [7, -1] ∧
      (saSwFirstHalf examRG1NonSplitPerm 1).map Subtype.val = [5, -4, 9, 2] ∧
      (saSwFirstHalf examRG1NonSplitPerm 2).map Subtype.val = [-8, 3] ∧
      (saSwFirstHalf examRG1NonSplitPerm 5).map Subtype.val = [6] := by
  have hs := signedPermPow_negMemPmSet_val_of_phiB examRG1NonSplitPerm
  have hp := phiB_examRG1NonSplitPerm
  obtain ⟨_, ⟨hL0, hL1, hL2, hL5⟩, ⟨hN0, hN1, hN2, hN5⟩⟩ := examRG1_data
  have h01 := pow_unsignedCycleLen_negMemPmSet examRG1NonSplitPerm 0
  have h13 := pow_unsignedCycleLen_negMemPmSet examRG1NonSplitPerm 1
  have h21 := pow_unsignedCycleLen_negMemPmSet examRG1NonSplitPerm 2
  have h50 := pow_unsignedCycleLen_negMemPmSet examRG1NonSplitPerm 5
  rw [hL0, ite_eq_right hN0] at h01; rw [hL1, ite_eq_left hN1] at h13
  rw [hL2, ite_eq_left hN2] at h21; rw [hL5, ite_eq_left hN5, pow_one] at h50
  simp only [saSwFirstHalf, hL0, hL1, hL2, hL5, List.range_succ, List.range_zero,
    List.nil_append, List.map_append, List.map_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using And.intro
      (by rw [← pow_one (signedPermToPmPerm examRG1NonSplitPerm),
        hs 0 6 1 (examRG1_cycleMinOf 6) (by rw [hp]; decide), hp]; decide)
      (by rw [h01, val_negMemPmSet]; norm_num)
  · simpa [List.append_assoc] using ⟨
      by rw [← pow_one (signedPermToPmPerm examRG1NonSplitPerm),
        hs 1 4 1 (examRG1_cycleMinOf 4) (by rw [hp]; decide), hp]; decide,
      by rw [hs 1 3 2 (examRG1_cycleMinOf 3) (by rw [hp]; decide), hp]; decide,
      by rw [hs 1 8 3 (examRG1_cycleMinOf 8) (by rw [hp]; decide), hp]; decide,
      by rw [h13, val_posMemPmSet]; norm_num⟩
  · simpa [List.append_assoc] using And.intro
      (by rw [← pow_one (signedPermToPmPerm examRG1NonSplitPerm),
        hs 2 7 1 (examRG1_cycleMinOf 7) (by rw [hp]; decide), hp]; decide)
      (by rw [h21, val_posMemPmSet]; norm_num)
  · simpa using by rw [h50, val_posMemPmSet]; norm_num
/-- Shortened Sagan--Swanson word $\sigma = 7, -1, 5, -4, 9, 2, -8, 3, 6$ on `examRG1NonSplitPerm`
(Example `\ref{example SaSw inv part 1}`). -/
theorem saSwShortWord_examRG1NonSplitPerm :
    saSwShortWord examRG1NonSplitPerm = ![7, -1, 5, -4, 9, 2, -8, 3, 6] := by
  have hl : saSwShortList examRG1NonSplitPerm = [7, -1, 5, -4, 9, 2, -8, 3, 6] := by
    rw [saSwShortList_eq_map_val, saSwFirstHalvesList, examRG1_data.1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      examRG1_firstHalf_vals.1, examRG1_firstHalf_vals.2.1,
      examRG1_firstHalf_vals.2.2.1, examRG1_firstHalf_vals.2.2.2]; rfl
  refine list_getElem_funext (fun i ↦ ⟨saSwShortList_length _, rfl⟩) (by rw [hl]; rfl) ?_
  intro i; simp_rw [hl]; fin_cases i <;> rfl
/-- Standard-form cycle list on `examRG1NonSplitPerm` (Example `\ref{example SaSw inv part 1}`).
-/
theorem saSwStandardCycles_examRG1NonSplitPerm :
    saSwStandardCycles examRG1NonSplitPerm =
      [[7, -1], [-7, 1], [5, -4, 9, 2, -5, 4, -9, -2], [-8, 3, 8, -3], [6, -6]] := by
  obtain ⟨hmins, _, hN0, hN1, hN2, hN5⟩ := examRG1_data; rw [saSwStandardCycles_eq_flatMap, hmins]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, saSwCyclesOfMin,
    ite_eq_right hN0, ite_eq_left hN1, ite_eq_left hN2, ite_eq_left hN5, examRG1_firstHalf_vals.1,
    examRG1_firstHalf_vals.2.1, examRG1_firstHalf_vals.2.2.1, examRG1_firstHalf_vals.2.2.2]
  decide
/-- Full $18$-letter Sagan--Swanson word $w$ on `examRG1NonSplitPerm`. -/
theorem saSwWord_examRG1NonSplitPerm : saSwWord examRG1NonSplitPerm =
    ![7, -1, -7, 1, 5, -4, 9, 2, -5, 4, -9, -2, -8, 3, 8, -3, 6, -6] := by
  have hl : saSwFullList examRG1NonSplitPerm =
      [7, -1, -7, 1, 5, -4, 9, 2, -5, 4, -9, -2, -8, 3, 8, -3, 6, -6] := by
    rw [saSwFullList_def, saSwStandardCycles_examRG1NonSplitPerm]; rfl
  refine list_getElem_funext (fun k ↦ ⟨saSwFullList_length _, rfl⟩) (by rw [hl]; rfl) ?_
  intro k; simp_rw [hl]; fin_cases k <;> rfl
/-- Verification of $\mathrm{inv}(\pi) = 34$ on `examRG1NonSplitPerm`. -/
theorem saSwInv_examRG1NonSplitPerm : saSwInv examRG1NonSplitPerm = 34 := by
  rw [saSwInv_def, saSwInvSet_def]; simp only [saSwWord_examRG1NonSplitPerm]; decide
private theorem saSwSameCycle_examRG1NonSplitPerm (i j : Fin 9) :
    saSwSameCycle examRG1NonSplitPerm i j ↔
      (![(0 : ℕ), 0, 1, 1, 1, 1, 2, 2, 5] i = ![(0 : ℕ), 0, 1, 1, 1, 1, 2, 2, 5] j) := by
  rw [saSwSameCycle_iff_cycleMinOf]
  have hidx : ∀ k : Fin 9,
      saSwShortIdxPerm examRG1NonSplitPerm k = ![6, 0, 4, 3, 8, 1, 7, 2, 5] k := fun k ↦ by
    have hv := val_saSwShortIdxPerm examRG1NonSplitPerm k
    rw [saSwShortWord_examRG1NonSplitPerm] at hv
    fin_cases k <;> exact Fin.ext (by simp at hv ⊢; omega)
  rw [hidx i, hidx j, examRG1_cycleMinOf, examRG1_cycleMinOf]
  fin_cases i <;> fin_cases j <;> decide
/-- Verification of $p_A = 11$, $p_B = 4$, $p_C = 2$, $p_D = 4$ on `examRG1NonSplitPerm`. -/
theorem saSwParams_examRG1NonSplitPerm : pA examRG1NonSplitPerm = 11 ∧
    pB examRG1NonSplitPerm = 4 ∧ pC examRG1NonSplitPerm = 2 ∧ pD examRG1NonSplitPerm = 4 := by
  simp only [pA_def, pB_def, pC_def, pD_def, saSwA_def, saSwB_def, saSwC_def, saSwD_def,
    saSwShortWord_examRG1NonSplitPerm, saSwSameCycle_examRG1NonSplitPerm]; decide
/-- Erratum counterexample in $B_9$: `examRG1NonSplitPerm` gives $34 \neq 36$. -/
theorem saSwInv_examRG1NonSplitPerm_erratum : saSwInv examRG1NonSplitPerm ≠
    2 * (pA examRG1NonSplitPerm + pB examRG1NonSplitPerm) +
      (pC examRG1NonSplitPerm + pD examRG1NonSplitPerm) := by
  rw [saSwInv_examRG1NonSplitPerm, saSwParams_examRG1NonSplitPerm.1,
    saSwParams_examRG1NonSplitPerm.2.1, saSwParams_examRG1NonSplitPerm.2.2.1,
    saSwParams_examRG1NonSplitPerm.2.2.2]; decide
/-- Remark 5.8 comparison on `examRG1NonSplitPerm`: $\mathrm{inv}(\pi) = 34 \neq 27$. -/
theorem saSwInv_examRG1NonSplitPerm_ne_finv :
    saSwInv examRG1NonSplitPerm ≠ finv (phiB examRG1NonSplitPerm) := by
  rw [saSwInv_examRG1NonSplitPerm, stats_examRG1NonSplitPerm.2.2.1]; decide
/-- Minimal counterexample $(1, 2)(-1, -2) \in B_2$ disproving the literal proposition
$\mathrm{inv}(\pi) = 2(p_A + p_B) + (p_C + p_D)$. -/
def examSaSwErratumB2 : SignedPerm 2 where perm := Equiv.swap 0 1; sign := fun _ ↦ false
private theorem examSaSwErratumB2_cycle :
    (∀ i : Fin 2, IsCycleMin examSaSwErratumB2.perm i ↔ i = 0) ∧
      unsignedCycleLen examSaSwErratumB2.perm 0 = 2 ∧ ¬ IsNonSplitBaseAt examSaSwErratumB2 0 :=
  ⟨fun i ↦ by rw [isCycleMin_iff]; fin_cases i <;> decide,
   by rw [unsignedCycleLen_def]; decide, by rw [isNonSplitBaseAt_iff_odd_card_neg]; decide⟩
/-- Verification of the shortened word, full word, and parameters on `examSaSwErratumB2`. -/
theorem saSwParams_examSaSwErratumB2 :
    saSwShortWord examSaSwErratumB2 = ![-2, -1] ∧ saSwWord examSaSwErratumB2 = ![-2, -1, 2, 1] ∧
      saSwInv examSaSwErratumB2 = 1 ∧ pA examSaSwErratumB2 = 0 ∧ pB examSaSwErratumB2 = 0 ∧
      pC examSaSwErratumB2 = 1 ∧ pD examSaSwErratumB2 = 1 := by
  have hmins : saSwCycleMinList examSaSwErratumB2.perm = [0] :=
    pairwise_lt_eq_of_forall_mem (saSwCycleMinList_pairwise_lt _) (by decide) fun x ↦ by
      rw [mem_saSwCycleMinList_iff, examSaSwErratumB2_cycle.1]; simp
  have h1 : (((signedPermToPmPerm examSaSwErratumB2) ^ 1) (negMemPmSet 0)).1 = -2 := by
    rw [pow_one, ← pmNeg_posMemPmSet, signedPermToPmPerm_pmNeg, val_pmNeg,
      val_signedPermToPmPerm_posMemPmSet]; simp [examSaSwErratumB2, SignedPerm.signedVal_def]
  have h2 : (((signedPermToPmPerm examSaSwErratumB2) ^ 2) (negMemPmSet 0)).1 = -1 := by
    have h := pow_unsignedCycleLen_negMemPmSet examSaSwErratumB2 0
    rw [examSaSwErratumB2_cycle.2.1, ite_eq_right examSaSwErratumB2_cycle.2.2] at h
    rw [h, val_negMemPmSet]; norm_num
  have hhalf : (saSwFirstHalf examSaSwErratumB2 0).map Subtype.val = [-2, -1] := by
    simp only [saSwFirstHalf, examSaSwErratumB2_cycle.2.1, List.range_succ, List.range_zero,
      List.nil_append, List.map_append, List.map_singleton]
    simpa [List.append_assoc] using And.intro h1 h2
  have hshort : saSwShortWord examSaSwErratumB2 = ![-2, -1] := by
    have hl : saSwShortList examSaSwErratumB2 = [-2, -1] := by
      rw [saSwShortList_eq_map_val, saSwFirstHalvesList, hmins]; simpa using hhalf
    refine list_getElem_funext (fun i ↦ ⟨saSwShortList_length _, rfl⟩) (by rw [hl]; rfl) ?_
    intro i; simp_rw [hl]; fin_cases i <;> rfl
  have hfull : saSwWord examSaSwErratumB2 = ![-2, -1, 2, 1] := by
    have hl : saSwFullList examSaSwErratumB2 = [-2, -1, 2, 1] := by
      rw [saSwFullList_def, saSwStandardCycles_eq_flatMap, hmins]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, saSwCyclesOfMin,
        ite_eq_right examSaSwErratumB2_cycle.2.2, hhalf]; decide
    refine list_getElem_funext (fun k ↦ ⟨saSwFullList_length _, rfl⟩) (by rw [hl]; rfl) ?_
    intro k; simp_rw [hl]; fin_cases k <;> rfl
  have hsc : ∀ i j : Fin 2, saSwSameCycle examSaSwErratumB2 i j ↔ True := fun i j ↦ by
    have hm : ∀ k : Fin 2, cycleMinOf examSaSwErratumB2.perm k = 0 := fun k ↦
      cycleMinOf_eq_iff.mpr ⟨(examSaSwErratumB2_cycle.1 0).mpr rfl,
        by fin_cases k <;> [exact Equiv.Perm.SameCycle.refl _ _; exact ⟨1, by decide⟩]⟩
    rw [saSwSameCycle_iff_cycleMinOf, hm, hm]; simp
  refine ⟨hshort, hfull, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saSwInv_def, saSwInvSet_def]; simp only [hfull]; decide
  · simp only [pA_def, saSwA_def, hshort, hsc]; decide
  · simp only [pB_def, saSwB_def, hshort, hsc]; decide
  · simp only [pC_def, saSwC_def, hshort, hsc]; decide
  · simp only [pD_def, saSwD_def, hshort, hsc]; decide
/-- Erratum counterexample in $B_2$: `examSaSwErratumB2` gives $1 \neq 2$. -/
theorem saSwInv_examSaSwErratumB2_erratum : saSwInv examSaSwErratumB2 ≠
    2 * (pA examSaSwErratumB2 + pB examSaSwErratumB2) +
      (pC examSaSwErratumB2 + pD examSaSwErratumB2) := by
  obtain ⟨_, _, hi, ha, hb, hc, hd⟩ := saSwParams_examSaSwErratumB2
  rw [hi, ha, hb, hc, hd]; decide

end Papers.arxiv_2401_08365
