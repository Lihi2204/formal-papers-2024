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

public import Papers.arxiv_2406_12610.ModifiedAscent

/-!
# Statistics Preserved by $d$-Hat, Modified Inversion Sequences, and Maximal $d$-Hat

This module formalizes Sections 4.2, 5, and 5.1 of Giulio Cerbai, Anders Claesson, and Bruce E.
Sagan, *Modified difference ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 1666–2007), under standard Lean axioms.

## Main declarations

- Section 4.2 (`mda.tex:1666–1792`): `IsWeakDescentAt`, `wDesSet`, `wDesCount`,
  `wDesSet_disjoint_dAscSet_zero`, `wDesSet_union_dAscSet_zero`, `IsRLMinAt`, `rlMinPairs`,
  `rlMinCutoffLen`, `rlMinPairs_snocSeq`, `props_of_hatSet`: weak descents, right-left minima
  pairs, and preservation of
  $\mathrm{Asc}_0$, $\mathrm{wDes}$, and $\mathrm{rlMinP}$ on every $H(\alpha)$.
- Section 5 (`mda.tex:1795–1898`): `IsModInversionSeq`, `ModInversionSeq`,
  `isModInversionSeq_iff_mem_hatSet`, `modInversion_eq_iUnion_hatSet`,
  `modInversionEquivSigmaHatSet` ($\hat{\mathcal{I}}_n = \biguplus_{\alpha} H(\alpha)$),
  `unliftGt`, `hatInvSeq`, `hatInv`, `hatInv_eq_iff_mem_hatSet`, `hatInv_dHat_eq`,
  `hatInv_surjective`, `hatInv_not_injective_two`, `dAscSet_zero_subset_nub_of_isModInversionSeq`,
  `avoidsAscNotNubMesh_of_isModInversionSeq`.
- Section 5.1 (`mda.tex:1900–2007`): `maxHatSeq`, `maxHat`, `dHat_inv_eq_maxHat`,
  `maxHat_snocSeq`, `maxVal_maxHat`, `maxHatPerm`, `maxHatPermEquiv`, `HasFlatStep`,
  `ContainsFlatMeshPerm`, `AvoidsFlatMeshPerm`,
  `hasFlatStep_iff_containsFlatMeshPerm`, `maxHatFlatFreeEquiv`, and
  concrete witnesses (`maxHatPerm_example_seven`, `hatInvSeq_example_seven`,
  `card_modInversionSeq_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Weak descents and complementation with `0`-ascents -/

/-- Position `i : Fin n` is a weak descent of `α : Fin n → ℕ` if `0 < i.val` and
`α i ≤ α (i - 1)` (corresponding to 1-indexed $i \ge 2$ with $a_i \le a_{i-1}$). -/
def IsWeakDescentAt {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : Prop :=
  ∃ h : 0 < i.val, α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩

theorem isWeakDescentAt_def {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    IsWeakDescentAt α i ↔
      ∃ h : 0 < i.val, α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ := by rfl

/-- Computable decidability of `IsWeakDescentAt`. -/
instance instDecidableIsWeakDescentAt {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    Decidable (IsWeakDescentAt α i) :=
  if h : 0 < i.val then
    decidable_of_iff (α i ≤ α ⟨i.val - 1, (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩)
      ⟨fun hle ↦ (isWeakDescentAt_def α i).mpr ⟨h, hle⟩,
       fun hi ↦ ((isWeakDescentAt_def α i).mp hi).2⟩
  else
    isFalse fun hi ↦ h ((isWeakDescentAt_def α i).mp hi).1

@[simp] theorem not_isWeakDescentAt_zero {n : ℕ} (α : Fin (n + 1) → ℕ) :
    ¬ IsWeakDescentAt α 0 := by
  rintro ⟨h, _⟩; exact Nat.lt_irrefl 0 h

/-- Characterization of `IsWeakDescentAt` at a successor index `j.succ`. -/
@[simp, grind =] theorem isWeakDescentAt_succ {n : ℕ} {α : Fin (n + 1) → ℕ} (j : Fin n) :
    IsWeakDescentAt α j.succ ↔ α j.succ ≤ α j.castSucc := by
  rw [isWeakDescentAt_def]
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨Nat.succ_pos j.val, hle⟩⟩

@[simp] theorem isWeakDescentAt_snocSeq_castSucc {n : ℕ} (β : Fin n → ℕ) (a : ℕ) (i : Fin n) :
    IsWeakDescentAt (snocSeq β a) i.castSucc ↔ IsWeakDescentAt β i := by
  rw [isWeakDescentAt_def, isWeakDescentAt_def]
  constructor <;> rintro ⟨hp, hle⟩ <;> refine ⟨hp, ?_⟩ <;>
    simpa only [show (⟨i.castSucc.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.castSucc.isLt⟩ :
        Fin (n + 1)) = (⟨i.val - 1, (Nat.sub_lt hp Nat.one_pos).trans i.isLt⟩ :
          Fin n).castSucc from rfl, snocSeq_castSucc] using hle

@[simp] theorem isWeakDescentAt_snocSeq_last_succ {m : ℕ} (β : Fin (m + 1) → ℕ) (a : ℕ) :
    IsWeakDescentAt (snocSeq β a) (Fin.last (m + 1)) ↔ a ≤ β (Fin.last m) := by
  change IsWeakDescentAt (snocSeq β a) (Fin.last m).succ ↔ _
  rw [isWeakDescentAt_succ, snocSeq_castSucc, Fin.succ_last, snocSeq_last]

/-- Position `i` is a weak descent of `α` if and only if it is not a `0`-ascent. -/
theorem isWeakDescentAt_iff_not_isDAscentAt_zero {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    IsWeakDescentAt α i ↔ ¬ IsDAscentAt 0 α i := by
  rw [isWeakDescentAt_def, isDAscentAt_def]
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · have hp : 0 < i.val := Nat.pos_of_ne_zero hi0
    simp only [hi0, false_or, hp, exists_true_left, Nat.add_zero, not_lt]

/-- The finset $\mathrm{wDes}(\alpha)$ of weak-descent positions of `α : Fin n → ℕ`. -/
def wDesSet {n : ℕ} (α : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter (IsWeakDescentAt α)

theorem wDesSet_def {n : ℕ} (α : Fin n → ℕ) :
    wDesSet α = Finset.univ.filter (IsWeakDescentAt α) := by rfl

@[simp, grind =] theorem mem_wDesSet_iff {n : ℕ} {α : Fin n → ℕ} {i : Fin n} :
    i ∈ wDesSet α ↔ IsWeakDescentAt α i := by simp [wDesSet_def]

@[simp] theorem wDesSet_zero_len (α : Fin 0 → ℕ) : wDesSet α = ∅ := Finset.eq_empty_of_isEmpty _

@[simp] theorem wDesSet_one_len (α : Fin 1 → ℕ) : wDesSet α = ∅ := by
  ext i; fin_cases i; simp

/-- Weak-descent count $\mathrm{wdes}(\alpha) = |\mathrm{wDes}(\alpha)|$. -/
def wDesCount {n : ℕ} (α : Fin n → ℕ) : ℕ := (wDesSet α).card

theorem wDesCount_def {n : ℕ} (α : Fin n → ℕ) : wDesCount α = (wDesSet α).card := by rfl

@[simp] theorem wDesCount_zero (α : Fin 0 → ℕ) : wDesCount α = 0 := by simp [wDesCount_def]
@[simp] theorem wDesCount_one (α : Fin 1 → ℕ) : wDesCount α = 0 := by simp [wDesCount_def]

/-- Weak descents and `0`-ascents of `α : Fin n → ℕ` are disjoint. -/
theorem wDesSet_disjoint_dAscSet_zero {n : ℕ} (α : Fin n → ℕ) :
    Disjoint (wDesSet α) (dAscSet 0 α) := Finset.disjoint_left.mpr fun i hi hd ↦
  (isWeakDescentAt_iff_not_isDAscentAt_zero α i).mp
    (mem_wDesSet_iff.mp hi) (mem_dAscSet_iff.mp hd)

/-- Weak descents and `0`-ascents partition all positions `Fin n`. -/
theorem wDesSet_union_dAscSet_zero {n : ℕ} (α : Fin n → ℕ) :
    wDesSet α ∪ dAscSet 0 α = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_wDesSet_iff, mem_dAscSet_iff, Finset.mem_univ, iff_true,
    isWeakDescentAt_iff_not_isDAscentAt_zero]
  exact em' (IsDAscentAt 0 α i)

/-- The weak-descent set is the complement of the `0`-ascent set in `Finset.univ`. -/
theorem wDesSet_eq_sdiff_dAscSet_zero {n : ℕ} (α : Fin n → ℕ) :
    wDesSet α = Finset.univ \ dAscSet 0 α := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_wDesSet_iff, mem_dAscSet_iff,
    isWeakDescentAt_iff_not_isDAscentAt_zero]

/-- Sum identity $\mathrm{wdes}(\alpha) + \mathrm{asc}_0(\alpha) = n$. -/
theorem wDesCount_add_dAscCount_zero {n : ℕ} (α : Fin n → ℕ) :
    wDesCount α + dAscCount 0 α = n := by
  rw [wDesCount_def, dAscCount_def,
    ← Finset.card_union_of_disjoint (wDesSet_disjoint_dAscSet_zero α),
    wDesSet_union_dAscSet_zero, Finset.card_univ, Fintype.card_fin]

/-- The `d`-hat operator preserves the weak-descent set for every `d` and `α`. -/
@[simp] theorem wDesSet_dHatSeq (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    wDesSet (dHatSeq d α) = wDesSet α := by
  rw [wDesSet_eq_sdiff_dAscSet_zero, dAscSet_zero_dHatSeq, ← wDesSet_eq_sdiff_dAscSet_zero]

/-! ### Right-left minima pairs and statistics preserved by $d$-hat -/

/-- Position `i : Fin n` is a right-left minimum index of `α : Fin n → ℕ` if `α i < α j` for
all `j > i`. -/
def IsRLMinAt {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j : Fin n, i < j → α i < α j

theorem isRLMinAt_def {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    IsRLMinAt α i ↔ ∀ j : Fin n, i < j → α i < α j := by rfl

/-- Computable decidability of `IsRLMinAt`. -/
instance instDecidableIsRLMinAt {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    Decidable (IsRLMinAt α i) :=
  decidable_of_iff (∀ j : Fin n, i < j → α i < α j) (isRLMinAt_def α i).symm

@[simp] theorem isRLMinAt_last {m : ℕ} (α : Fin (m + 1) → ℕ) : IsRLMinAt α (Fin.last m) :=
  fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j))

@[simp, grind =] theorem isRLMinAt_snocSeq_castSucc {m : ℕ} (β : Fin m → ℕ) (a : ℕ) (i : Fin m) :
    IsRLMinAt (snocSeq β a) i.castSucc ↔ IsRLMinAt β i ∧ β i < a := by
  rw [isRLMinAt_def, isRLMinAt_def]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨hβ, ha⟩ j ↦ ?_⟩
  · simpa only [snocSeq_castSucc] using h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · simpa only [snocSeq_castSucc, snocSeq_last] using h (Fin.last m) (Fin.castSucc_lt_last i)
  · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h' ↦ ?_) j
    · simpa only [snocSeq_castSucc, snocSeq_last] using ha
    · simpa only [snocSeq_castSucc] using hβ j' (Fin.castSucc_lt_castSucc_iff.mp h')

@[simp] theorem isRLMinAt_liftGe (a : ℕ) {n : ℕ} (β : Fin n → ℕ) (i : Fin n) :
    IsRLMinAt (liftGe a β) i ↔ IsRLMinAt β i := by
  simp only [isRLMinAt_def, liftGe_lt_iff]

/-- The finset $\mathrm{rlMinP}(\alpha) = \{(i, a_i) \mid i \text{ is a right-left minimum}\}$ of
right-left minima pairs of `α : Fin n → ℕ`. -/
def rlMinPairs {n : ℕ} (α : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ.filter (IsRLMinAt α)).image fun i ↦ (i, α i)

theorem rlMinPairs_def {n : ℕ} (α : Fin n → ℕ) :
    rlMinPairs α = (Finset.univ.filter (IsRLMinAt α)).image fun i ↦ (i, α i) := by rfl

@[simp, grind =] theorem mem_rlMinPairs_iff {n : ℕ} {α : Fin n → ℕ} {p : Fin n × ℕ} :
    p ∈ rlMinPairs α ↔ IsRLMinAt α p.1 ∧ α p.1 = p.2 := by
  simp only [rlMinPairs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hp⟩ ↦ hp ▸ ⟨hi, rfl⟩, fun ⟨hi, hp⟩ ↦ ⟨p.1, hi, Prod.ext rfl hp⟩⟩

@[simp] theorem rlMinPairs_zero_len (α : Fin 0 → ℕ) : rlMinPairs α = ∅ :=
  Finset.eq_empty_of_isEmpty _

theorem rlMinPairs_one_len (α : Fin 1 → ℕ) : rlMinPairs α = {(0, α 0)} := by
  ext ⟨i, x⟩
  fin_cases i
  have h0 : IsRLMinAt α 0 := isRLMinAt_last α
  simp [h0, eq_comm]

private def castSuccProdEmb (m : ℕ) : Fin m × ℕ ↪ Fin (m + 1) × ℕ :=
  ⟨fun p ↦ (p.1.castSucc, p.2), fun _ _ h ↦
    Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩

private theorem castSuccProdEmb_apply (m : ℕ) (p : Fin m × ℕ) :
    castSuccProdEmb m p = (p.1.castSucc, p.2) := rfl

private theorem rlMinPairs_snocSeq_filter {m : ℕ} (β : Fin m → ℕ) (a : ℕ) :
    rlMinPairs (snocSeq β a) =
      insert (Fin.last m, a)
        (((rlMinPairs β).filter fun p ↦ p.2 < a).map (castSuccProdEmb m)) := by
  ext ⟨i, x⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, mem_rlMinPairs_iff,
      castSuccProdEmb_apply, Prod.mk.injEq, Fin.castSucc_ne_last, false_and, and_false,
      exists_false, or_false, snocSeq_last, isRLMinAt_last, true_and]
    exact eq_comm
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, mem_rlMinPairs_iff,
      castSuccProdEmb_apply, Prod.exists, Prod.mk.injEq, Fin.castSucc_ne_last, false_and,
      false_or, isRLMinAt_snocSeq_castSucc, snocSeq_castSucc, Fin.castSucc_inj]
    exact ⟨fun ⟨⟨hj, hlt⟩, hval⟩ ↦ ⟨j, β j, ⟨⟨hj, rfl⟩, hval ▸ hlt⟩, rfl, hval⟩,
      fun ⟨j', y, ⟨⟨hj', hy⟩, hlt⟩, heq, hxy⟩ ↦ by subst heq hxy; exact ⟨⟨hj', hy ▸ hlt⟩, hy⟩⟩

/-- Prefix length `k ≤ m` appearing in the snoc recursion for `rlMinPairs`: one plus the largest
right-left minimum index of `β` with value strictly less than `a`, or `0` if none exists. -/
def rlMinCutoffLen {m : ℕ} (β : Fin m → ℕ) (a : ℕ) : ℕ :=
  let S := Finset.univ.filter fun i : Fin m ↦ IsRLMinAt β i ∧ β i < a
  if h : S.Nonempty then (S.max' h).val + 1 else 0

theorem rlMinCutoffLen_def {m : ℕ} (β : Fin m → ℕ) (a : ℕ) :
    rlMinCutoffLen β a =
      let S := Finset.univ.filter fun i : Fin m ↦ IsRLMinAt β i ∧ β i < a
      if h : S.Nonempty then (S.max' h).val + 1 else 0 := by rfl

/-- The cutoff length `rlMinCutoffLen β a` never exceeds `m`. -/
theorem rlMinCutoffLen_le {m : ℕ} (β : Fin m → ℕ) (a : ℕ) : rlMinCutoffLen β a ≤ m := by
  rw [rlMinCutoffLen_def]; dsimp only
  split_ifs with h
  · exact (Finset.max' _ h).isLt
  · exact Nat.zero_le m

theorem rlMinCutoffLen_eq_zero_iff {m : ℕ} (β : Fin m → ℕ) (a : ℕ) :
    rlMinCutoffLen β a = 0 ↔ ∀ i : Fin m, IsRLMinAt β i → a ≤ β i := by
  rw [rlMinCutoffLen_def]; dsimp only
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    rcases h with ⟨i, hi⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2.1, hi.2.2⟩
  · exact iff_of_true rfl fun i hi ↦ by
      by_contra hlt
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, not_le.mp hlt⟩⟩

private theorem isRLMinAt_prefixSeq_rlMinCutoffLen_iff {m : ℕ} (β : Fin m → ℕ) (a : ℕ)
    (j : Fin (rlMinCutoffLen β a)) :
    IsRLMinAt (prefixSeq (rlMinCutoffLen β a) (rlMinCutoffLen_le β a) β) j ↔
      IsRLMinAt β ⟨j.val, lt_of_lt_of_le j.isLt (rlMinCutoffLen_le β a)⟩ ∧
        β ⟨j.val, lt_of_lt_of_le j.isLt (rlMinCutoffLen_le β a)⟩ < a := by
  let S := Finset.univ.filter fun i : Fin m ↦ IsRLMinAt β i ∧ β i < a
  by_cases hS : S.Nonempty
  · let iMax := S.max' hS
    have hiMax_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hlen : rlMinCutoffLen β a = iMax.val + 1 := by
      rw [rlMinCutoffLen_def]; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
    have hj_le : j.val ≤ iMax.val := by have := j.isLt; omega
    let j' : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt (rlMinCutoffLen_le β a)⟩
    have hj_max_lt : j.val < iMax.val →
        IsRLMinAt (prefixSeq (rlMinCutoffLen β a) (rlMinCutoffLen_le β a) β) j →
        β j' < β iMax := fun hlt hj ↦ by
      simpa only [prefixSeq_apply] using hj ⟨iMax.val, by omega⟩ (Fin.lt_def.mpr hlt)
    constructor
    · intro hj
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · by_cases hti : t.val ≤ iMax.val
        · have hstep := hj ⟨t.val, by omega⟩ (Fin.lt_def.mpr (Fin.lt_def.mp ht))
          rwa [prefixSeq_apply, prefixSeq_apply] at hstep
        · have hit : iMax < t := Fin.lt_def.mpr (by omega)
          rcases eq_or_lt_of_le hj_le with heq | hlt
          · change β j' < β t; rw [show j' = iMax from Fin.ext heq]; exact hiMax_mem.2.1 t hit
          · exact (hj_max_lt hlt hj).trans (hiMax_mem.2.1 t hit)
      · rcases eq_or_lt_of_le hj_le with heq | hlt
        · change β j' < a; rw [show j' = iMax from Fin.ext heq]; exact hiMax_mem.2.2
        · exact (hj_max_lt hlt hj).trans hiMax_mem.2.2
    · rintro ⟨hj_min, _⟩ t ht
      rw [prefixSeq_apply, prefixSeq_apply]
      exact hj_min ⟨t.val, lt_of_lt_of_le t.isLt (rlMinCutoffLen_le β a)⟩ (Fin.lt_def.mp ht)
  · have hlen : rlMinCutoffLen β a = 0 := by
      rw [rlMinCutoffLen_def]; dsimp only; exact dite_eq_right_of_eq_false (eq_false hS)
    have hj0 : j.val < 0 := hlen ▸ j.isLt
    exact absurd hj0 (Nat.not_lt_zero _)

/-- Snoc recursion for right-left minima pairs: $\mathrm{rlMinP}(\beta a_n) =
\mathrm{rlMinP}(b_1 \dots b_k) \uplus \{(n, a_n)\}$, where `k` is the largest right-left minimum
index of `β` with `β k < a` (or `0` if none exists). -/
theorem rlMinPairs_snocSeq {m : ℕ} (β : Fin m → ℕ) (a : ℕ) :
    rlMinPairs (snocSeq β a) =
      insert (Fin.last m, a)
        ((rlMinPairs (prefixSeq (rlMinCutoffLen β a) (rlMinCutoffLen_le β a) β)).map
          ⟨fun p ↦ (Fin.castLE (Nat.le_succ_of_le (rlMinCutoffLen_le β a)) p.1, p.2),
            fun _ _ h ↦
              Prod.ext (Fin.castLE_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩) := by
  rw [rlMinPairs_snocSeq_filter]
  congr 1
  ext ⟨i, x⟩
  simp only [Finset.mem_map, Finset.mem_filter, mem_rlMinPairs_iff, castSuccProdEmb_apply,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨j, y, ⟨⟨hj_min, rfl⟩, hj_lt⟩, hij, hxy⟩
    let S := Finset.univ.filter fun t : Fin m ↦ IsRLMinAt β t ∧ β t < a
    have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_min, hj_lt⟩⟩
    have hj_le := Fin.le_def.mp (Finset.le_max' S j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_min, hj_lt⟩))
    have hlen : rlMinCutoffLen β a = (S.max' hS).val + 1 := by
      rw [rlMinCutoffLen_def]; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
    let j' : Fin (rlMinCutoffLen β a) := ⟨j.val, by omega⟩
    exact ⟨j', β j, ⟨(isRLMinAt_prefixSeq_rlMinCutoffLen_iff β a j').mpr ⟨hj_min, hj_lt⟩,
      by rw [prefixSeq_apply]⟩, Prod.ext (Fin.ext (congrArg Fin.val hij)) hxy⟩
  · rintro ⟨j', y, ⟨hj', hjy⟩, hpair⟩
    obtain ⟨hj_min, hj_lt⟩ := (isRLMinAt_prefixSeq_rlMinCutoffLen_iff β a j').mp hj'
    let j : Fin m := ⟨j'.val, lt_of_lt_of_le j'.isLt (rlMinCutoffLen_le β a)⟩
    have hij : j.castSucc = i := Fin.ext (congrArg Fin.val (Prod.mk.inj hpair).1)
    have hxy : β j = x := by rw [← (Prod.mk.inj hpair).2, ← hjy, prefixSeq_apply]
    exact ⟨j, β j, ⟨⟨hj_min, rfl⟩, hj_lt⟩, hij, hxy⟩

/-- Disjointness of `(Fin.last m, a)` from the mapped prefix pairs in `rlMinPairs_snocSeq`. -/
theorem rlMinPairs_snocSeq_disjoint {m : ℕ} (β : Fin m → ℕ) (a : ℕ) :
    (Fin.last m, a) ∉
      ((rlMinPairs (prefixSeq (rlMinCutoffLen β a) (rlMinCutoffLen_le β a) β)).map
        ⟨fun p ↦ (Fin.castLE (Nat.le_succ_of_le (rlMinCutoffLen_le β a)) p.1, p.2),
          fun _ _ h ↦
            Prod.ext (Fin.castLE_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩) := by
  simp only [Finset.mem_map, Prod.exists, not_exists, not_and]
  intro j x _ heq
  have hval := congrArg Fin.val (Prod.mk.inj heq).1
  simp only [Fin.val_castLE, Fin.val_last] at hval
  have hlt := lt_of_lt_of_le j.isLt (rlMinCutoffLen_le β a)
  omega

/-- The `d`-hat operator preserves right-left minima pairs for every `d` and `α`. -/
@[simp] theorem rlMinPairs_dHatSeq (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    rlMinPairs (dHatSeq d α) = rlMinPairs α := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · conv_lhs => rw [← snocSeq_initSeq_last α]
      rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last]
    · conv_lhs => rw [← snocSeq_initSeq_last α]
      conv_rhs => rw [← snocSeq_initSeq_last α]
      set β := initSeq α
      set a := α (Fin.last (r + 1))
      rw [dHatSeq_snocSeq_succ]
      split_ifs with hlt
      · rw [rlMinPairs_snocSeq_filter, rlMinPairs_snocSeq_filter]
        congr 1; congr 1; ext ⟨i, x⟩
        simp only [Finset.mem_filter, mem_rlMinPairs_iff, isRLMinAt_liftGe, liftGe_apply]
        constructor
        · rintro ⟨⟨hi, hix⟩, hxa⟩
          have hnot : ¬ a ≤ dHatSeq d β i := by split_ifs at hix with ha <;> omega
          rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hnot), Nat.add_zero] at hix
          have heq : (i, x) ∈ rlMinPairs (dHatSeq d β) := mem_rlMinPairs_iff.mpr ⟨hi, hix⟩
          exact ⟨mem_rlMinPairs_iff.mp (ih β ▸ heq), hxa⟩
        · rintro ⟨⟨hi, hix⟩, hxa⟩
          have heq : (i, x) ∈ rlMinPairs β := mem_rlMinPairs_iff.mpr ⟨hi, hix⟩
          obtain ⟨hi', hix'⟩ := mem_rlMinPairs_iff.mp ((ih β).symm ▸ heq)
          have hnot : ¬ a ≤ dHatSeq d β i := by rw [hix']; exact not_le_of_gt hxa
          exact ⟨⟨hi', by
            rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hnot), Nat.add_zero, hix']⟩, hxa⟩
      · rw [rlMinPairs_snocSeq_filter, rlMinPairs_snocSeq_filter, ih β]

/-- Every element `γ ∈ hatSet α` of an inversion sequence `α` has the exact same `0`-ascent set,
weak-descent set, and right-left minima pairs as `α`. -/
theorem props_of_hatSet {n : ℕ} (α : Combinatorics.InversionSequence n)
    {γ : Combinatorics.CayleyPerm n} (hγ : γ ∈ hatSet α) :
    dAscSet 0 (endToNatSeq γ) = dAscSet 0 (invToNatSeq α) ∧
      wDesSet (endToNatSeq γ) = wDesSet (invToNatSeq α) ∧
      rlMinPairs (endToNatSeq γ) = rlMinPairs (invToNatSeq α) := by
  rcases mem_hatSet_iff.mp hγ with ⟨d, hd, rfl⟩
  rw [endToNatSeq_dHat, toNatSeq_invToDAscentSeq]
  exact ⟨dAscSet_zero_dHatSeq d _, wDesSet_dHatSeq d _, rlMinPairs_dHatSeq d _⟩

/-! ### Modified inversion sequences and the recursive inverse map $h$ -/

/-- A Cayley permutation `γ : CayleyPerm n` is a modified inversion sequence when `γ = dHat d α`
for some `d : ℕ` and `d`-ascent sequence `α`. -/
def IsModInversionSeq {n : ℕ} (γ : Combinatorics.CayleyPerm n) : Prop :=
  ∃ d : ℕ, IsModDAscentSeq d γ

theorem isModInversionSeq_def {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModInversionSeq γ ↔ ∃ d : ℕ, IsModDAscentSeq d γ := by rfl

@[simp, grind =] theorem isModInversionSeq_iff {n : ℕ} {γ : Combinatorics.CayleyPerm n} :
    IsModInversionSeq γ ↔ ∃ d : ℕ, IsModDAscentSeq d γ := by rfl

/-- Characterization of modified inversion sequences as the union
$\bigcup_{\alpha \in \mathcal{I}_n} H(\alpha)$. -/
theorem isModInversionSeq_iff_mem_hatSet {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModInversionSeq γ ↔ ∃ α : Combinatorics.InversionSequence n, γ ∈ hatSet α := by
  refine ⟨?_, fun ⟨α, hmem⟩ ↦ ?_⟩
  · rintro ⟨d, hd⟩; rcases isModDAscentSeq_iff.mp hd with ⟨α, rfl⟩
    exact ⟨α.toInversionSeq, dHat_mem_hatSet d α⟩
  · rcases mem_hatSet_iff.mp hmem with ⟨d, hd, rfl⟩
    exact ⟨d, isModDAscentSeq_dHat d (invToDAscentSeq α hd)⟩

/-- Bounded-parameter characterization `∃ k : Fin (n + 1), IsModDAscentSeq k.val γ`. -/
theorem isModInversionSeq_iff_exists_le {n : ℕ} (γ : Combinatorics.CayleyPerm n) :
    IsModInversionSeq γ ↔ ∃ k : Fin (n + 1), IsModDAscentSeq k.val γ := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k.val, hk⟩⟩
  rcases (isModInversionSeq_iff_mem_hatSet γ).mp h with ⟨α, hγ⟩
  rw [hatSet_eq_image_Icc] at hγ
  simp only [Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_range,
    Subtype.exists, Finset.mem_Icc] at hγ
  rcases hγ with ⟨k, ⟨hkmin, hkn⟩, rfl⟩
  exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, isModDAscentSeq_dHat k (invToDAscentSeq α hkmin)⟩

/-- Computable decidability of `IsModInversionSeq`. -/
instance instDecidablePredIsModInversionSeq {n : ℕ} :
    DecidablePred (IsModInversionSeq (n := n)) :=
  fun γ ↦ decidable_of_iff (∃ k : Fin (n + 1), IsModDAscentSeq k.val γ)
    (isModInversionSeq_iff_exists_le γ).symm

theorem isModInversionSeq_dHat (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    IsModInversionSeq (dHat d α) := ⟨d, isModDAscentSeq_dHat d α⟩

/-- The carrier $\hat{\mathcal{I}}_n = \bigcup_{d \ge 0} \hat{\mathcal{A}}_{d, n}$ of modified
inversion sequences of length `n`. -/
@[expose] def ModInversionSeq (n : ℕ) : Type :=
  {γ : Combinatorics.CayleyPerm n // IsModInversionSeq γ}

/-- Finite enumeration of `ModInversionSeq n`. -/
instance instFintypeModInversionSeq (n : ℕ) : Fintype (ModInversionSeq n) :=
  inferInstanceAs (Fintype {γ : Combinatorics.CayleyPerm n // IsModInversionSeq γ})

/-- Computable decidable equality on `ModInversionSeq n`. -/
instance instDecidableEqModInversionSeq (n : ℕ) : DecidableEq (ModInversionSeq n) :=
  inferInstanceAs (DecidableEq {γ : Combinatorics.CayleyPerm n // IsModInversionSeq γ})

namespace ModInversionSeq

/-- Underlying Cayley permutation of `γ : ModInversionSeq n`. -/
def toCayleyPerm {n : ℕ} (γ : ModInversionSeq n) : Combinatorics.CayleyPerm n := γ.1

theorem toCayleyPerm_def {n : ℕ} (γ : ModInversionSeq n) : γ.toCayleyPerm = γ.1 := by rfl

@[simp, grind =] theorem coe_toCayleyPerm {n : ℕ} (γ : ModInversionSeq n) (i : Fin n) :
    γ.toCayleyPerm i = γ.1 i := by rfl

/-- Extensionality of `ModInversionSeq n` via its underlying Cayley permutation. -/
@[ext] theorem ext {n : ℕ} {γ₁ γ₂ : ModInversionSeq n} (h : γ₁.1 = γ₂.1) : γ₁ = γ₂ :=
  Subtype.ext h

end ModInversionSeq

/-- Set-theoretic union identity $\hat{\mathcal{I}}_n = \bigcup_{\alpha \in \mathcal{I}_n}
H(\alpha)$ inside `CayleyPerm n`. -/
theorem modInversion_eq_iUnion_hatSet (n : ℕ) :
    {γ : Combinatorics.CayleyPerm n | IsModInversionSeq γ} =
      ⋃ α : Combinatorics.InversionSequence n, hatSet α := by
  ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact isModInversionSeq_iff_mem_hatSet γ

/-- Threshold-decrement operator $\delta^-$ subtracting `1` from every entry of `δ` strictly
greater than `a` (left inverse to `liftGe a`). -/
def unliftGt (a : ℕ) {n : ℕ} (δ : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ if a < δ i then δ i - 1 else δ i

theorem unliftGt_def (a : ℕ) {n : ℕ} (δ : Fin n → ℕ) :
    unliftGt a δ = fun i ↦ if a < δ i then δ i - 1 else δ i := by rfl

@[simp, grind =] theorem unliftGt_apply (a : ℕ) {n : ℕ} (δ : Fin n → ℕ) (i : Fin n) :
    unliftGt a δ i = if a < δ i then δ i - 1 else δ i := by rfl

/-- Applying `unliftGt a` after `liftGe a` recovers the original sequence identically. -/
@[simp] theorem unliftGt_liftGe (a : ℕ) {n : ℕ} (β : Fin n → ℕ) :
    unliftGt a (liftGe a β) = β := by
  funext i; rw [unliftGt_apply, liftGe_apply]; split_ifs <;> omega

/-- Recursive inverse map $h$ on sequences: when the last entry `a` does not occur in the prefix
`δ = initSeq γ` (i.e. the final position lies in `nub`), replace `δ` with `unliftGt a δ` before
recursing; otherwise recurse on `δ` unchanged. -/
def hatInvSeq : ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℕ)
  | 0, γ => γ
  | 1, γ => γ
  | m + 2, γ =>
    let δ := initSeq γ
    let a := γ (Fin.last (m + 1))
    if ∀ i : Fin (m + 1), δ i ≠ a then snocSeq (hatInvSeq (unliftGt a δ)) a
    else snocSeq (hatInvSeq δ) a

@[simp] theorem hatInvSeq_zero_len (γ : Fin 0 → ℕ) : hatInvSeq γ = γ := by rfl
@[simp] theorem hatInvSeq_one_len (γ : Fin 1 → ℕ) : hatInvSeq γ = γ := by rfl

theorem hatInvSeq_succ_succ {m : ℕ} (γ : Fin (m + 2) → ℕ) :
    hatInvSeq γ =
      let δ := initSeq γ
      let a := γ (Fin.last (m + 1))
      if ∀ i : Fin (m + 1), δ i ≠ a then snocSeq (hatInvSeq (unliftGt a δ)) a
      else snocSeq (hatInvSeq δ) a := by rfl

/-- Left-inverse property at the sequence level: `hatInvSeq (dHatSeq d α) = α` for every
`d`-ascent sequence `α`. -/
theorem hatInvSeq_dHatSeq {d n : ℕ} {α : Fin n → ℕ} (hα : IsDAscentSeq d α) :
    hatInvSeq (dHatSeq d α) = α := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rcases m with _ | r
    · conv_lhs => rw [← snocSeq_initSeq_last α]
      rw [dHatSeq_snocSeq_zero, snocSeq_initSeq_last, hatInvSeq_one_len]
    · have hsnoc := snocSeq_initSeq_last α
      rcases isDAscentSeq_snocSeq_iff.mp (hsnoc.symm ▸ hα) with ⟨hβ, ha⟩
      set β := initSeq α
      set a := α (Fin.last (r + 1))
      rw [← hsnoc, dHatSeq_snocSeq_succ]
      split_ifs with hlt
      · rw [hatInvSeq_succ_succ]; dsimp only; rw [initSeq_snocSeq, snocSeq_last]
        have hne : ∀ i : Fin (r + 1), liftGe a (dHatSeq d β) i ≠ a := liftGe_ne a (dHatSeq d β)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), unliftGt_liftGe, ih hβ]
      · rw [hatInvSeq_succ_succ]; dsimp only; rw [initSeq_snocSeq, snocSeq_last]
        have hb : β (Fin.last r) < dAscCount d β := by
          rw [← dHatSeq_last d β]; exact dHatSeq_lt_dAscCount hβ (Fin.last r)
        rcases exists_dHatSeq_eq_of_lt_dAscCount hβ (by omega : a < dAscCount d β) with ⟨i₀, hi₀⟩
        have hnot : ¬ ∀ i : Fin (r + 1), dHatSeq d β i ≠ a := fun h ↦ h i₀ hi₀
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ih hβ]

/-- Applying `hatInvSeq` to any modified inversion sequence yields a subdiagonal sequence. -/
theorem isInversionSeq_hatInvSeq_of_isModInversionSeq {n : ℕ} {γ : Combinatorics.CayleyPerm n}
    (hγ : IsModInversionSeq γ) : IsInversionSeq (hatInvSeq (endToNatSeq γ)) := by
  rcases hγ with ⟨d, hd⟩
  rcases isModDAscentSeq_iff.mp hd with ⟨α, rfl⟩
  rw [endToNatSeq_dHat, hatInvSeq_dHatSeq (isDAscentSeq_toNatSeq α)]
  exact (isDAscentSeq_toNatSeq α).isInversionSeq

/-- The explicit inverse map $h : \hat{\mathcal{I}}_n \to \mathcal{I}_n$, sending a modified
inversion sequence `γ` to the unique inversion sequence `α` with `γ ∈ H(α)`. -/
def hatInv {n : ℕ} (γ : ModInversionSeq n) : Combinatorics.InversionSequence n :=
  Combinatorics.InversionSequence.ofBound (hatInvSeq (endToNatSeq γ.1))
    (isInversionSeq_iff.mp (isInversionSeq_hatInvSeq_of_isModInversionSeq γ.2))

theorem hatInv_def {n : ℕ} (γ : ModInversionSeq n) :
    hatInv γ = Combinatorics.InversionSequence.ofBound (hatInvSeq (endToNatSeq γ.1))
      (isInversionSeq_iff.mp (isInversionSeq_hatInvSeq_of_isModInversionSeq γ.2)) := by rfl

@[simp, grind =] theorem val_hatInv_apply {n : ℕ} (γ : ModInversionSeq n) (i : Fin n) :
    (hatInv γ i : ℕ) = hatInvSeq (endToNatSeq γ.1) i := by rfl

private theorem hatInv_eq_of_mem_hatSet {n : ℕ} {γ : ModInversionSeq n}
    {α : Combinatorics.InversionSequence n} (hmem : γ.1 ∈ hatSet α) : hatInv γ = α := by
  rcases mem_hatSet_iff.mp hmem with ⟨d, _, hγ⟩
  refine invToNatSeq_injective (funext fun i ↦ ?_)
  rw [invToNatSeq_apply, val_hatInv_apply, ← hγ, endToNatSeq_dHat,
    hatInvSeq_dHatSeq (isDAscentSeq_toNatSeq _), toNatSeq_invToDAscentSeq, invToNatSeq_apply]

/-- `hatInv γ = α` if and only if `γ` belongs to the hat set `hatSet α`. -/
theorem hatInv_eq_iff_mem_hatSet {n : ℕ} {γ : ModInversionSeq n}
    {α : Combinatorics.InversionSequence n} : hatInv γ = α ↔ γ.1 ∈ hatSet α := by
  refine ⟨fun h ↦ ?_, hatInv_eq_of_mem_hatSet⟩
  rcases (isModInversionSeq_iff_mem_hatSet γ.1).mp γ.2 with ⟨β, hβ⟩
  exact (h.symm.trans (hatInv_eq_of_mem_hatSet hβ)) ▸ hβ

/-- Every modified inversion sequence `γ` belongs to the hat set of `hatInv γ`. -/
theorem hatInv_mem_hatSet {n : ℕ} (γ : ModInversionSeq n) : γ.1 ∈ hatSet (hatInv γ) :=
  hatInv_eq_iff_mem_hatSet.mp rfl

/-- Left inverse identity $h \circ \hat{\phantom{a}}_d = \mathrm{id}$ on `DAscentSeq d n`. -/
theorem hatInv_dHat_eq (d : ℕ) {n : ℕ} (α : DAscentSeq d n) :
    hatInv ⟨dHat d α, isModInversionSeq_dHat d α⟩ = α.toInversionSeq :=
  hatInv_eq_iff_mem_hatSet.mpr (dHat_mem_hatSet d α)

/-- The map $h : \hat{\mathcal{I}}_n \to \mathcal{I}_n$ is surjective for all `n`. -/
theorem hatInv_surjective (n : ℕ) : Function.Surjective (hatInv (n := n)) := by
  intro α
  let α' := invToDAscentSeq α (dmin_le α)
  exact ⟨⟨dHat n α', isModInversionSeq_dHat n α'⟩,
    by rw [hatInv_dHat_eq, toInversionSeq_invToDAscentSeq]⟩

/-- The map $h : \hat{\mathcal{I}}_2 \to \mathcal{I}_2$ is not injective (witnessed by `11` and
`21`, both mapping to `11`). -/
theorem hatInv_not_injective_two : ¬ Function.Injective (hatInv (n := 2)) := by
  intro hinj
  let α₀ : DAscentSeq 0 2 := ⟨invToEndSeq (⊥ : Combinatorics.InversionSequence 2), by
    rw [endToNatSeq_invToEndSeq]; exact (isInversionSeq_invToNatSeq _).isDAscentSeq_of_le le_rfl⟩
  let α₁ : DAscentSeq 1 2 := ⟨invToEndSeq (⊥ : Combinatorics.InversionSequence 2), by
    rw [endToNatSeq_invToEndSeq]
    exact (isInversionSeq_invToNatSeq _).isDAscentSeq_of_le (by omega)⟩
  have heq : hatInv ⟨dHat 0 α₀, isModInversionSeq_dHat 0 α₀⟩ =
      hatInv ⟨dHat 1 α₁, isModInversionSeq_dHat 1 α₁⟩ := by
    rw [hatInv_dHat_eq, hatInv_dHat_eq]
    exact funext fun i ↦ Fin.ext (by
      rw [DAscentSeq.val_toInversionSeq_apply, DAscentSeq.val_toInversionSeq_apply])
  have hγ := congrArg (fun γ : ModInversionSeq 2 ↦ (γ.1 (Fin.last 0).castSucc : ℕ)) (hinj heq)
  have ha : ∀ {d : ℕ} (α : DAscentSeq d 2),
      α.1 = invToEndSeq ⊥ → ∀ j : Fin 2, α.toNatSeq j = 0 :=
    fun α h j ↦ by rw [DAscentSeq.toNatSeq_apply, h, val_invToEndSeq_apply]; rfl
  have hv0 : (dHat 0 α₀ (Fin.last 0).castSucc : ℕ) = 0 := by
    have h := (Prod.mk.inj (dHat_last_two 0 α₀)).1
    rw [ha α₀ rfl, ha α₀ rfl] at h; exact h
  have hv1 : (dHat 1 α₁ (Fin.last 0).castSucc : ℕ) = 1 := by
    have h := (Prod.mk.inj (dHat_last_two 1 α₁)).1
    rw [ha α₁ rfl, ha α₁ rfl] at h; exact h
  dsimp only at hγ; omega

/-- Disjoint-union bijection $\hat{\mathcal{I}}_n \simeq \biguplus_{\alpha \in \mathcal{I}_n}
H(\alpha)$ (together with `pairwiseDisjoint_hatSet`). -/
def modInversionEquivSigmaHatSet (n : ℕ) :
    ModInversionSeq n ≃
      Σ α : Combinatorics.InversionSequence n,
        {γ : Combinatorics.CayleyPerm n // γ ∈ hatSet α} where
  toFun γ := ⟨hatInv γ, γ.1, hatInv_mem_hatSet γ⟩
  invFun p := ⟨p.2.1, (isModInversionSeq_iff_mem_hatSet p.2.1).mpr ⟨p.1, p.2.2⟩⟩
  left_inv _ := ModInversionSeq.ext rfl
  right_inv p := by
    rcases p with ⟨α, ⟨γ, hmem⟩⟩
    have hα : hatInv ⟨γ, (isModInversionSeq_iff_mem_hatSet γ).mpr ⟨α, hmem⟩⟩ = α :=
      hatInv_eq_iff_mem_hatSet.mpr hmem
    refine Sigma.ext hα ?_
    dsimp only; exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hα])).mpr rfl

/-- Cardinality decomposition $|\hat{\mathcal{I}}_n| = \sum_{\alpha \in \mathcal{I}_n}
|H(\alpha)|$. -/
theorem card_modInversionSeq_eq_sum (n : ℕ) :
    Fintype.card (ModInversionSeq n) =
      ∑ α : Combinatorics.InversionSequence n,
        Nat.card {γ : Combinatorics.CayleyPerm n // γ ∈ hatSet α} := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (modInversionEquivSigmaHatSet n),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm

/-- Every modified inversion sequence `γ` satisfies $\mathrm{Asc}_0(\gamma) \subseteq
\mathrm{nub}(\gamma)$. -/
theorem dAscSet_zero_subset_nub_of_isModInversionSeq {n : ℕ} {γ : Combinatorics.CayleyPerm n}
    (hγ : IsModInversionSeq γ) : dAscSet 0 (endToNatSeq γ) ⊆ γ.nub :=
  let ⟨d, hd⟩ := hγ
  (dAscSet_mono (Nat.zero_le d)).trans (dAscSet_subset_nub_of_isModDAscentSeq hd)

/-- Every modified inversion sequence avoids the `212`-type Cayley-mesh pattern of an ascent that
is not a leftmost copy. -/
theorem avoidsAscNotNubMesh_of_isModInversionSeq {n : ℕ} {γ : Combinatorics.CayleyPerm n}
    (hγ : IsModInversionSeq γ) : AvoidsAscNotNubMesh γ :=
  (avoidsAscNotNubMesh_iff_dAscSet_zero_subset_nub γ).mpr
    (dAscSet_zero_subset_nub_of_isModInversionSeq hγ)

/-! ### Maximal $d$-hat, bijection to permutations, and flat steps -/

/-- Sequence-level maximal $d$-hat $\hat{\phantom{a}}_{\max}(\alpha) =
\hat{\phantom{a}}_{n-1}(\alpha)$. -/
def maxHatSeq {n : ℕ} (α : Fin n → ℕ) : Fin n → ℕ := dHatSeq (n - 1) α

theorem maxHatSeq_def {n : ℕ} (α : Fin n → ℕ) : maxHatSeq α = dHatSeq (n - 1) α := by rfl

@[simp] theorem maxHatSeq_zero_len (α : Fin 0 → ℕ) : maxHatSeq α = α := dHatSeq_zero_len 0 α

@[simp] theorem maxHatSeq_one_len (α : Fin 1 → ℕ) : maxHatSeq α = α := by
  conv_lhs => rw [← snocSeq_initSeq_last α]
  rw [maxHatSeq_def, dHatSeq_snocSeq_zero, snocSeq_initSeq_last]

/-- For any inversion sequence `α : Fin n → ℕ`, `maxHatSeq α = dHatSeq d α` whenever `n - 1 ≤ d`.
-/
theorem maxHatSeq_eq_dHatSeq {d n : ℕ} {α : Fin n → ℕ} (hα : IsInversionSeq α) (hd : n - 1 ≤ d) :
    maxHatSeq α = dHatSeq d α := by
  have hlist : ∀ k : ℕ, n ≤ k + 1 → dAscList k α = List.finRange n := fun k hk ↦ by
    have hset := dAscSet_eq_univ_of_isInversionSeq hα hk
    rw [dAscList_def]
    exact List.filter_eq_self.mpr fun i _ ↦
      decide_eq_true (mem_dAscSet_iff.mp (hset ▸ Finset.mem_univ i))
  rw [maxHatSeq_def, dHatSeq_def, dHatSeq_def, hlist (n - 1) (by omega), hlist d (by omega)]

@[simp] theorem maxHatSeq_last {m : ℕ} (α : Fin (m + 1) → ℕ) :
    maxHatSeq α (Fin.last m) = α (Fin.last m) := dHatSeq_last _ α

/-- Snoc recursion for `maxHatSeq`: appending `a` to an inversion sequence `β` yields
`snocSeq (liftGe a (maxHatSeq β)) a`. -/
theorem maxHatSeq_snocSeq {m : ℕ} {β : Fin m → ℕ} (hβ : IsInversionSeq β) (a : ℕ) :
    maxHatSeq (snocSeq β a) = snocSeq (liftGe a (maxHatSeq β)) a := by
  rcases m with _ | r
  · rw [maxHatSeq_def, Nat.add_sub_cancel, dHatSeq_snocSeq_zero]
    exact funext (Fin.lastCases (by rw [snocSeq_last, snocSeq_last]) (fun i ↦ i.elim0))
  · rw [maxHatSeq_def, Nat.add_sub_cancel, dHatSeq_snocSeq_succ]
    have hlast : β (Fin.last r) < a + (r + 1) := by
      have hle := isInversionSeq_iff.mp hβ (Fin.last r); rw [Fin.val_last] at hle; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h),
      ← maxHatSeq_eq_dHatSeq hβ (Nat.sub_le (r + 1) 1)]

/-- Maximal $d$-hat operator $\hat{\phantom{a}}_{\max} : \mathcal{I}_n \to \mathrm{Cay}_n$,
defined by $\hat{\phantom{a}}_{n - 1}(\alpha)$. -/
def maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) : Combinatorics.CayleyPerm n :=
  dHat (n - 1) (invToDAscentSeq α (dmin_le_sub_one α))

theorem maxHat_def {n : ℕ} (α : Combinatorics.InversionSequence n) :
    maxHat α = dHat (n - 1) (invToDAscentSeq α (dmin_le_sub_one α)) := by rfl

@[simp, grind =] theorem val_maxHat_apply {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) : (maxHat α i : ℕ) = maxHatSeq (invToNatSeq α) i := by
  rw [maxHat_def, val_dHat_apply, toNatSeq_invToDAscentSeq, maxHatSeq_def]

@[simp, grind =] theorem endToNatSeq_maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) :
    endToNatSeq (maxHat α) = maxHatSeq (invToNatSeq α) :=
  funext fun i ↦ by rw [endToNatSeq_apply, val_maxHat_apply]

/-- For every `d ≥ n - 1`, `dHat d` on `α : InversionSequence n` coincides with `maxHat α`. -/
theorem dHat_inv_eq_maxHat {d n : ℕ} (α : Combinatorics.InversionSequence n) (hd : n - 1 ≤ d)
    (hdmin : dmin α ≤ d) : dHat d (invToDAscentSeq α hdmin) = maxHat α :=
  CayleyPerm.ext_apply fun i ↦ Fin.ext (by
    rw [val_dHat_apply, val_maxHat_apply, toNatSeq_invToDAscentSeq]
    exact congrFun (maxHatSeq_eq_dHatSeq (isInversionSeq_invToNatSeq α) hd).symm i)

theorem maxHat_mem_hatSet {n : ℕ} (α : Combinatorics.InversionSequence n) :
    maxHat α ∈ hatSet α := by
  rw [maxHat_def]
  simpa only [toInversionSeq_invToDAscentSeq] using
    dHat_mem_hatSet (n - 1) (invToDAscentSeq α (dmin_le_sub_one α))

theorem isModInversionSeq_maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) :
    IsModInversionSeq (maxHat α) := isModInversionSeq_dHat (n - 1) _

/-- The maximal $d$-hat map `maxHat` is injective on `InversionSequence n`. -/
theorem maxHat_injective (n : ℕ) : Function.Injective (maxHat (n := n)) := fun α₁ α₂ h ↦
  eq_of_hatSet_inter_nonempty ⟨maxHat α₁, maxHat_mem_hatSet α₁, h ▸ maxHat_mem_hatSet α₂⟩

theorem hatInv_maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) :
    hatInv ⟨maxHat α, isModInversionSeq_maxHat α⟩ = α :=
  hatInv_eq_iff_mem_hatSet.mpr (maxHat_mem_hatSet α)

/-- Snoc recursion for `maxHat`: if `α = snocSeq β a`, then
$\hat{\phantom{a}}_{\max}(\alpha) = \hat{\phantom{a}}_{\max}(\beta)^+ a$. -/
theorem maxHat_snocSeq {m : ℕ} (α : Combinatorics.InversionSequence (m + 1))
    (β : Combinatorics.InversionSequence m) (a : ℕ)
    (hα : invToNatSeq α = snocSeq (invToNatSeq β) a) :
    endToNatSeq (maxHat α) = snocSeq (liftGe a (endToNatSeq (maxHat β))) a := by
  rw [endToNatSeq_maxHat, endToNatSeq_maxHat, hα]
  exact maxHatSeq_snocSeq (isInversionSeq_invToNatSeq β) a

/-- The maximum distinct-value count of `maxHat α` equals the length `n`. -/
@[simp, grind =] theorem maxVal_maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) :
    (maxHat α).maxVal = n := by
  rw [maxHat_def, maxVal_dHat, toNatSeq_invToDAscentSeq,
    dAscCount_eq_of_isInversionSeq (isInversionSeq_invToNatSeq α) (by omega)]

/-- Every maximal $d$-hat Cayley permutation arises from a classical permutation. -/
theorem exists_ofPerm_maxHat {n : ℕ} (α : Combinatorics.InversionSequence n) :
    ∃ π : Equiv.Perm (Fin n), CayleyPerm.ofPerm π = maxHat α :=
  CayleyPerm.exists_ofPerm_iff_maxVal_eq.mpr (maxVal_maxHat α)

private theorem maxHat_surjective {n : ℕ} (α : Combinatorics.InversionSequence n) :
    Function.Surjective (maxHat α) := fun y ↦
  CayleyPerm.mem_range_iff_lt_maxVal.mpr (by rw [maxVal_maxHat]; exact y.isLt)

private theorem maxHat_injective_apply {n : ℕ} (α : Combinatorics.InversionSequence n) :
    Function.Injective (maxHat α) := Finite.injective_iff_surjective.mpr (maxHat_surjective α)

private theorem maxHat_filter_length_pos {n : ℕ} (α : Combinatorics.InversionSequence n)
    (y : Fin n) :
    0 < ((List.finRange n).filter (fun i ↦ decide (maxHat α i = y))).length := by
  refine List.length_pos_of_ne_nil fun hnil ↦ ?_
  rcases maxHat_surjective α y with ⟨i, hi⟩
  have hmem : i ∈ (List.finRange n).filter (fun j ↦ decide (maxHat α j = y)) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- Computable permutation $\hat{\phantom{a}}_{\max}(\alpha) \in \mathfrak{S}_n$ associated to an
inversion sequence `α : InversionSequence n`. -/
def maxHatPerm {n : ℕ} (α : Combinatorics.InversionSequence n) : Equiv.Perm (Fin n) where
  toFun := maxHat α
  invFun y :=
    ((List.finRange n).filter (fun i ↦ decide (maxHat α i = y)))[0]'(maxHat_filter_length_pos α y)
  left_inv i := maxHat_injective_apply α
    (by have h := List.getElem_mem (maxHat_filter_length_pos α (maxHat α i))
        rw [List.mem_filter, decide_eq_true_eq] at h; exact h.2)
  right_inv y := by
    have h := List.getElem_mem (maxHat_filter_length_pos α y)
    rw [List.mem_filter, decide_eq_true_eq] at h; exact h.2

@[simp, grind =] theorem maxHatPerm_apply {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) : maxHatPerm α i = maxHat α i := by rfl

theorem val_maxHatPerm_apply {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) : (maxHatPerm α i : ℕ) = maxHatSeq (invToNatSeq α) i := by
  rw [maxHatPerm_apply, val_maxHat_apply]

@[simp] theorem ofPerm_maxHatPerm {n : ℕ} (α : Combinatorics.InversionSequence n) :
    CayleyPerm.ofPerm (maxHatPerm α) = maxHat α := CayleyPerm.ext_apply fun _ ↦ rfl

/-- `maxHatPerm` is injective on `InversionSequence n`. -/
theorem maxHatPerm_injective (n : ℕ) : Function.Injective (maxHatPerm (n := n)) :=
  fun α₁ α₂ h ↦ maxHat_injective n (by rw [← ofPerm_maxHatPerm α₁, ← ofPerm_maxHatPerm α₂, h])

/-- `maxHatPerm` is bijective between `InversionSequence n` and `Equiv.Perm (Fin n)`. -/
theorem maxHatPerm_bijective (n : ℕ) : Function.Bijective (maxHatPerm (n := n)) :=
  (Fintype.bijective_iff_injective_and_card (maxHatPerm (n := n))).mpr
    ⟨maxHatPerm_injective n, by
      rw [Combinatorics.InversionSequence.card n, Fintype.card_perm, Fintype.card_fin]⟩

private theorem existsUnique_maxHatPerm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃! α : Combinatorics.InversionSequence n, maxHatPerm α = π :=
  (maxHatPerm_bijective n).existsUnique π

/-- Size-preserving bijection $\hat{\phantom{a}}_{\max} : \mathcal{I}_n \simeq \mathfrak{S}_n$
between inversion sequences and permutations of length `n`. -/
def maxHatPermEquiv (n : ℕ) : Combinatorics.InversionSequence n ≃ Equiv.Perm (Fin n) where
  toFun := maxHatPerm
  invFun π :=
    Fintype.choose (fun α : Combinatorics.InversionSequence n ↦ maxHatPerm α = π)
      (existsUnique_maxHatPerm_eq π)
  left_inv α := maxHatPerm_injective n
    (Fintype.choose_spec
      (fun α' : Combinatorics.InversionSequence n ↦ maxHatPerm α' = maxHatPerm α)
      (existsUnique_maxHatPerm_eq (maxHatPerm α)))
  right_inv π :=
    Fintype.choose_spec (fun α : Combinatorics.InversionSequence n ↦ maxHatPerm α = π)
      (existsUnique_maxHatPerm_eq π)

@[simp, grind =] theorem maxHatPermEquiv_apply (n : ℕ) (α : Combinatorics.InversionSequence n) :
    maxHatPermEquiv n α = maxHatPerm α := by rfl

@[simp, grind =] theorem maxHatPerm_maxHatPermEquiv_symm (n : ℕ) (π : Equiv.Perm (Fin n)) :
    maxHatPerm ((maxHatPermEquiv n).symm π) = π :=
  Fintype.choose_spec (fun α : Combinatorics.InversionSequence n ↦ maxHatPerm α = π)
    (existsUnique_maxHatPerm_eq π)

@[simp] theorem maxHatPermEquiv_symm_maxHatPerm (n : ℕ) (α : Combinatorics.InversionSequence n) :
    (maxHatPermEquiv n).symm (maxHatPerm α) = α :=
  (maxHatPermEquiv n).left_inv α

/-! ### Flat steps and the mesh pattern $\mathfrak{a}$ -/

/-- A sequence `α : Fin n → ℕ` has a flat step if two consecutive entries are equal
(`α i = α (i + 1)`). -/
def HasFlatStep {n : ℕ} (α : Fin n → ℕ) : Prop :=
  ∃ (i : Fin n) (h : i.val + 1 < n), α i = α ⟨i.val + 1, h⟩

theorem hasFlatStep_def {n : ℕ} (α : Fin n → ℕ) :
    HasFlatStep α ↔ ∃ (i : Fin n) (h : i.val + 1 < n), α i = α ⟨i.val + 1, h⟩ := by rfl

/-- Computable decidability of `HasFlatStep`. -/
instance instDecidableHasFlatStep {n : ℕ} (α : Fin n → ℕ) : Decidable (HasFlatStep α) :=
  decidable_of_iff (∃ i : Fin n, ∃ h : i.val + 1 < n, α i = α ⟨i.val + 1, h⟩)
    (hasFlatStep_def α).symm

@[simp] theorem not_hasFlatStep_zero (α : Fin 0 → ℕ) : ¬ HasFlatStep α := by
  rintro ⟨i, _⟩; exact i.elim0

@[simp] theorem not_hasFlatStep_one (α : Fin 1 → ℕ) : ¬ HasFlatStep α := by
  rintro ⟨i, h, _⟩; fin_cases i; omega

/-- Occurrence of the mesh pattern $\mathfrak{a}$ in a permutation `π : Equiv.Perm (Fin n)`:
an adjacent descent `π (i + 1) < π i` with no earlier value `π j` (`j < i`) strictly between
`π (i + 1)` and `π i`. -/
def ContainsFlatMeshPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (i : Fin n) (h : i.val + 1 < n),
    π ⟨i.val + 1, h⟩ < π i ∧ ∀ j : Fin n, j < i → ¬ (π ⟨i.val + 1, h⟩ < π j ∧ π j < π i)

theorem containsFlatMeshPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContainsFlatMeshPerm π ↔
      ∃ (i : Fin n) (h : i.val + 1 < n),
        π ⟨i.val + 1, h⟩ < π i ∧
          ∀ j : Fin n, j < i → ¬ (π ⟨i.val + 1, h⟩ < π j ∧ π j < π i) := by rfl

/-- Computable decidability of `ContainsFlatMeshPerm`. -/
instance instDecidableContainsFlatMeshPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (ContainsFlatMeshPerm π) :=
  decidable_of_iff
    (∃ i : Fin n, ∃ h : i.val + 1 < n,
      π ⟨i.val + 1, h⟩ < π i ∧ ∀ j : Fin n, j < i → ¬ (π ⟨i.val + 1, h⟩ < π j ∧ π j < π i))
    (containsFlatMeshPerm_def π).symm

/-- Avoidance of the mesh pattern $\mathfrak{a}$ in `Equiv.Perm (Fin n)`. -/
def AvoidsFlatMeshPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := ¬ ContainsFlatMeshPerm π

theorem avoidsFlatMeshPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsFlatMeshPerm π ↔ ¬ ContainsFlatMeshPerm π := by rfl

@[simp, grind =] theorem avoidsFlatMeshPerm_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsFlatMeshPerm π ↔ ¬ ContainsFlatMeshPerm π := by rfl

/-- Computable decidability of `AvoidsFlatMeshPerm`. -/
instance instDecidableAvoidsFlatMeshPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (AvoidsFlatMeshPerm π) :=
  decidable_of_iff (¬ ContainsFlatMeshPerm π) (avoidsFlatMeshPerm_def π).symm

private theorem maxHatSeq_prefix_lt_iff {n k : ℕ} (hk : k ≤ n) {α : Fin n → ℕ}
    (hα : IsInversionSeq α) (u v : Fin k) :
    maxHatSeq α ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ <
        maxHatSeq α ⟨v.val, lt_of_lt_of_le v.isLt hk⟩ ↔
      maxHatSeq (prefixSeq k hk α) u < maxHatSeq (prefixSeq k hk α) v := by
  induction n with
  | zero => exact absurd (Nat.lt_of_lt_of_le u.isLt hk) (Nat.not_lt_zero _)
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hkm
    · rw [show prefixSeq (m + 1) le_rfl α = α from funext fun i ↦ prefixSeq_apply _ _ _ i]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hkm
      let β := initSeq α
      have hβ : IsInversionSeq β := isInversionSeq_iff.mpr fun i ↦ by
        dsimp only [β]; rw [initSeq_apply]; exact isInversionSeq_iff.mp hα i.castSucc
      have heq_seq : maxHatSeq α = snocSeq (liftGe (α (Fin.last m)) (maxHatSeq β))
          (α (Fin.last m)) := by
        conv_lhs => rw [← snocSeq_initSeq_last α]
        exact maxHatSeq_snocSeq hβ (α (Fin.last m))
      let u' : Fin m := ⟨u.val, lt_of_lt_of_le u.isLt hkm'⟩
      let v' : Fin m := ⟨v.val, lt_of_lt_of_le v.isLt hkm'⟩
      have hpref : prefixSeq k hkm' β = prefixSeq k hk α := funext fun t ↦ by
        dsimp only [β]; rw [prefixSeq_apply, prefixSeq_apply, initSeq_apply]; rfl
      change maxHatSeq α u'.castSucc < maxHatSeq α v'.castSucc ↔ _
      rw [heq_seq, snocSeq_castSucc, snocSeq_castSucc, liftGe_lt_iff, ← hpref]
      exact ih hkm' hβ

private theorem maxHatPerm_lt_prefix_iff {n k : ℕ} (hk : k ≤ n)
    (α : Combinatorics.InversionSequence n) (u v : Fin k) :
    maxHatPerm α ⟨u.val, lt_of_lt_of_le u.isLt hk⟩ <
        maxHatPerm α ⟨v.val, lt_of_lt_of_le v.isLt hk⟩ ↔
      maxHatSeq (prefixSeq k hk (invToNatSeq α)) u <
        maxHatSeq (prefixSeq k hk (invToNatSeq α)) v := by
  rw [Fin.lt_def, val_maxHatPerm_apply, val_maxHatPerm_apply]
  exact maxHatSeq_prefix_lt_iff hk (isInversionSeq_invToNatSeq α) u v

private theorem flatStep_at_iff_flatMesh_at {n : ℕ} (α : Combinatorics.InversionSequence n)
    (i : Fin n) (h : i.val + 1 < n) :
    invToNatSeq α i = invToNatSeq α ⟨i.val + 1, h⟩ ↔
      maxHatPerm α ⟨i.val + 1, h⟩ < maxHatPerm α i ∧
        ∀ j : Fin n, j < i →
          ¬ (maxHatPerm α ⟨i.val + 1, h⟩ < maxHatPerm α j ∧ maxHatPerm α j < maxHatPerm α i) := by
  have hk : i.val + 2 ≤ n := h
  let γ := prefixSeq (i.val + 2) hk (invToNatSeq α)
  let β := prefixSeq (i.val + 1) (by omega) (invToNatSeq α)
  have hβ : IsInversionSeq β := (isInversionSeq_invToNatSeq α).prefixSeq (by omega)
  have hγ_snoc : γ = snocSeq β (invToNatSeq α ⟨i.val + 1, h⟩) := funext fun t ↦
    Fin.lastCases (by dsimp only [γ]; rw [snocSeq_last, prefixSeq_apply]; rfl)
      (fun s ↦ by
        dsimp only [γ, β]; rw [snocSeq_castSucc, prefixSeq_apply, prefixSeq_apply]; rfl) t
  have hγ_hat : maxHatSeq γ = snocSeq (liftGe (invToNatSeq α ⟨i.val + 1, h⟩) (maxHatSeq β))
      (invToNatSeq α ⟨i.val + 1, h⟩) :=
    hγ_snoc ▸ maxHatSeq_snocSeq hβ (invToNatSeq α ⟨i.val + 1, h⟩)
  let u₀ : Fin (i.val + 2) := (Fin.last i.val).castSucc
  let u₁ : Fin (i.val + 2) := Fin.last (i.val + 1)
  have hβ_last : maxHatSeq β (Fin.last i.val) = invToNatSeq α i := by
    dsimp only [β]; rw [maxHatSeq_last, prefixSeq_apply]; rfl
  have hγ_u₀ : maxHatSeq γ u₀ =
      invToNatSeq α i + if invToNatSeq α ⟨i.val + 1, h⟩ ≤ invToNatSeq α i then 1 else 0 := by
    rw [hγ_hat, snocSeq_castSucc, liftGe_apply, hβ_last]
  have hγ_u₁ : maxHatSeq γ u₁ = invToNatSeq α ⟨i.val + 1, h⟩ := by
    rw [hγ_hat, snocSeq_last]
  have hlt_u : maxHatPerm α ⟨i.val + 1, h⟩ < maxHatPerm α i ↔
      maxHatSeq γ u₁ < maxHatSeq γ u₀ :=
    maxHatPerm_lt_prefix_iff hk α u₁ u₀
  have hmid_iff : (∀ j : Fin n, j < i →
        ¬ (maxHatPerm α ⟨i.val + 1, h⟩ < maxHatPerm α j ∧ maxHatPerm α j < maxHatPerm α i)) ↔
      ∀ s : Fin (i.val + 1), s < Fin.last i.val →
        ¬ (maxHatSeq γ u₁ < maxHatSeq γ s.castSucc ∧
            maxHatSeq γ s.castSucc < maxHatSeq γ u₀) := by
    refine ⟨fun hall s hs ⟨h1, h2⟩ ↦ ?_, fun hall j hj ⟨h1, h2⟩ ↦ ?_⟩
    · let j : Fin n := ⟨s.val, lt_trans (Fin.lt_def.mp hs) (Nat.lt_of_succ_lt h)⟩
      exact hall j (Fin.lt_def.mpr (Fin.lt_def.mp hs))
        ⟨(maxHatPerm_lt_prefix_iff hk α u₁ s.castSucc).mpr h1,
          (maxHatPerm_lt_prefix_iff hk α s.castSucc u₀).mpr h2⟩
    · let s : Fin (i.val + 1) := ⟨j.val, Nat.lt_succ_of_lt (Fin.lt_def.mp hj)⟩
      exact hall s (Fin.lt_def.mpr (Fin.lt_def.mp hj))
        ⟨(maxHatPerm_lt_prefix_iff hk α u₁ s.castSucc).mp h1,
          (maxHatPerm_lt_prefix_iff hk α s.castSucc u₀).mp h2⟩
  rw [hlt_u, hmid_iff]
  rcases lt_trichotomy (invToNatSeq α ⟨i.val + 1, h⟩) (invToNatSeq α i) with hlt | heq | hgt
  · refine ⟨fun heq' ↦ absurd heq'.symm (ne_of_lt hlt), ?_⟩
    rintro ⟨_, hno⟩
    let βInv : Combinatorics.InversionSequence (i.val + 1) :=
      Combinatorics.InversionSequence.ofBound β (isInversionSeq_iff.mp hβ)
    have hβ_eq : invToNatSeq βInv = β := funext fun t ↦ by
      rw [invToNatSeq_apply, Combinatorics.InversionSequence.val_ofBound]
    have hval_lt : invToNatSeq α ⟨i.val + 1, h⟩ < (maxHat βInv).maxVal := by
      rw [maxVal_maxHat]
      have hi_le := isInversionSeq_iff.mp (isInversionSeq_invToNatSeq α) i
      omega
    rcases CayleyPerm.mem_range_iff_lt_maxVal.mpr
        (show (⟨invToNatSeq α ⟨i.val + 1, h⟩, hval_lt.trans_le (maxHat βInv).maxVal_le⟩ :
          Fin (i.val + 1)).val < (maxHat βInv).maxVal from hval_lt) with ⟨s, hs⟩
    have hs_eq : maxHatSeq β s = invToNatSeq α ⟨i.val + 1, h⟩ := by
      have hv : (maxHat βInv s : ℕ) = invToNatSeq α ⟨i.val + 1, h⟩ := congrArg Fin.val hs
      rwa [val_maxHat_apply, hβ_eq] at hv
    have hs_ne : s ≠ Fin.last i.val := fun hlast ↦ by
      rw [hlast, hβ_last] at hs_eq; exact (ne_of_lt hlt) hs_eq.symm
    have hγ_s : maxHatSeq γ s.castSucc = invToNatSeq α ⟨i.val + 1, h⟩ + 1 := by
      rw [hγ_hat, snocSeq_castSucc, liftGe_apply, hs_eq,
        ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)]
    refine absurd ⟨?_, ?_⟩ (hno s (lt_of_le_of_ne (Fin.le_last s) hs_ne))
    · rw [hγ_u₁, hγ_s]; omega
    · rw [hγ_s, hγ_u₀, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt.le hn)]; omega
  · refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ heq.symm⟩
    · rw [hγ_u₁, hγ_u₀, heq, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)]; omega
    · intro s _ ⟨h1, h2⟩
      rw [hγ_u₁] at h1
      rw [hγ_u₀, heq, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)] at h2
      omega
  · refine ⟨fun heq' ↦ absurd heq' (ne_of_lt hgt), ?_⟩
    rintro ⟨hlt_u', _⟩
    have hnotle : ¬ invToNatSeq α ⟨i.val + 1, h⟩ ≤ invToNatSeq α i := not_le_of_gt hgt
    have hγ_u₀' : maxHatSeq γ u₀ = invToNatSeq α i := by
      rw [hγ_u₀, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hnotle), Nat.add_zero]
    rw [hγ_u₁, hγ_u₀'] at hlt_u'
    omega

/-- An inversion sequence `α` has a flat step if and only if `maxHatPerm α` contains the mesh
pattern $\mathfrak{a}$. -/
theorem hasFlatStep_iff_containsFlatMeshPerm {n : ℕ} (α : Combinatorics.InversionSequence n) :
    HasFlatStep (invToNatSeq α) ↔ ContainsFlatMeshPerm (maxHatPerm α) := by
  rw [hasFlatStep_def, containsFlatMeshPerm_def]
  exact exists_congr fun i ↦ exists_congr fun h ↦ flatStep_at_iff_flatMesh_at α i h

/-- An inversion sequence `α` has no flat steps if and only if `maxHatPerm α` avoids the mesh
pattern $\mathfrak{a}$. -/
theorem not_hasFlatStep_iff_avoidsFlatMeshPerm {n : ℕ} (α : Combinatorics.InversionSequence n) :
    ¬ HasFlatStep (invToNatSeq α) ↔ AvoidsFlatMeshPerm (maxHatPerm α) := by
  rw [avoidsFlatMeshPerm_iff, hasFlatStep_iff_containsFlatMeshPerm]

/-- Bijection between inversion sequences of length `n` with no flat steps and permutations
avoiding the mesh pattern $\mathfrak{a}$, obtained by restricting `maxHatPerm`. -/
def maxHatFlatFreeEquiv (n : ℕ) :
    {α : Combinatorics.InversionSequence n // ¬ HasFlatStep (invToNatSeq α)} ≃
      {π : Equiv.Perm (Fin n) // AvoidsFlatMeshPerm π} where
  toFun α := ⟨maxHatPerm α.1, (not_hasFlatStep_iff_avoidsFlatMeshPerm α.1).mp α.2⟩
  invFun π :=
    ⟨(maxHatPermEquiv n).symm π.1,
      (not_hasFlatStep_iff_avoidsFlatMeshPerm ((maxHatPermEquiv n).symm π.1)).mpr (by
        rw [maxHatPerm_maxHatPermEquiv_symm]; exact π.2)⟩
  left_inv α := Subtype.ext (maxHatPermEquiv_symm_maxHatPerm n α.1)
  right_inv π := Subtype.ext (maxHatPerm_maxHatPermEquiv_symm n π.1)

@[simp, grind =] theorem coe_maxHatFlatFreeEquiv_apply (n : ℕ)
    (α : {α : Combinatorics.InversionSequence n // ¬ HasFlatStep (invToNatSeq α)}) :
    (maxHatFlatFreeEquiv n α).1 = maxHatPerm α.1 := by rfl

/-- Equinumerosity between flat-step-free inversion sequences and $\mathfrak{a}$-avoiding
permutations of length `n`. -/
theorem card_flatFreeInversion_eq_avoidsFlatMeshPerm (n : ℕ) :
    Fintype.card {α : Combinatorics.InversionSequence n // ¬ HasFlatStep (invToNatSeq α)} =
      Fintype.card {π : Equiv.Perm (Fin n) // AvoidsFlatMeshPerm π} :=
  Fintype.card_congr (maxHatFlatFreeEquiv n)

/-! ### Concrete witnesses and non-vacuity examples -/

private def maxHatEval : ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℕ)
  | 0, α => α
  | m + 1, α =>
    let prev := maxHatEval (fun i : Fin m ↦ α i.castSucc)
    let a := α (Fin.last m)
    Fin.snoc (fun i ↦ prev i + if a ≤ prev i then 1 else 0) a

private theorem maxHatEval_eq_maxHatSeq {n : ℕ} {α : Fin n → ℕ} (hα : IsInversionSeq α) :
    maxHatEval α = maxHatSeq α := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    let β := initSeq α
    have hβ : IsInversionSeq β := isInversionSeq_iff.mpr fun i ↦ by
      dsimp only [β]; rw [initSeq_apply]; exact isInversionSeq_iff.mp hα i.castSucc
    have hrec := maxHatSeq_snocSeq hβ (α (Fin.last m))
    rw [snocSeq_initSeq_last α] at hrec
    rw [maxHatEval, show (fun i : Fin m ↦ α i.castSucc) = β from
      funext fun i ↦ (initSeq_apply α i).symm, ih hβ, hrec, snocSeq_def, liftGe_def]

private def hatInvEval : ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℕ)
  | 0, γ => γ
  | 1, γ => γ
  | m + 2, γ =>
    let δ := fun i : Fin (m + 1) ↦ γ i.castSucc
    let a := γ (Fin.last (m + 1))
    if ∀ i : Fin (m + 1), δ i ≠ a then
      Fin.snoc (hatInvEval (fun i ↦ if a < δ i then δ i - 1 else δ i)) a
    else Fin.snoc (hatInvEval δ) a

private theorem hatInvEval_eq_hatInvSeq {n : ℕ} (γ : Fin n → ℕ) :
    hatInvEval γ = hatInvSeq γ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | r
    · rfl
    · rw [hatInvEval, hatInvSeq_succ_succ,
        show (fun i : Fin (r + 1) ↦ γ i.castSucc) = initSeq γ from
          funext fun i ↦ (initSeq_apply γ i).symm]
      dsimp only; split_ifs <;> simp only [snocSeq_def, unliftGt_def] <;> rw [ih]

/-- Step-by-step example from the paper: `maxHatPerm` maps `1224315` (`![0, 1, 1, 3, 2, 0, 4]`)
to `2637415` (`![1, 5, 2, 6, 3, 0, 4]`). -/
theorem maxHatPerm_example_seven :
    let α : Combinatorics.InversionSequence 7 :=
      Combinatorics.InversionSequence.ofBound ![0, 1, 1, 3, 2, 0, 4] (by decide)
    ∀ i : Fin 7, (maxHatPerm α i : ℕ) = (![1, 5, 2, 6, 3, 0, 4] : Fin 7 → ℕ) i := by
  intro α i
  rw [val_maxHatPerm_apply, ← maxHatEval_eq_maxHatSeq (isInversionSeq_invToNatSeq α),
    show invToNatSeq α = ![0, 1, 1, 3, 2, 0, 4] from funext fun j ↦ by
      rw [invToNatSeq_apply, Combinatorics.InversionSequence.val_ofBound]]
  revert i; decide

/-- The recursive inverse `hatInvSeq` maps `2637415` (`![1, 5, 2, 6, 3, 0, 4]`) back to
`1224315` (`![0, 1, 1, 3, 2, 0, 4]`). -/
theorem hatInvSeq_example_seven :
    ∀ i : Fin 7,
      hatInvSeq (![1, 5, 2, 6, 3, 0, 4] : Fin 7 → ℕ) i =
        (![0, 1, 1, 3, 2, 0, 4] : Fin 7 → ℕ) i := by
  intro i; rw [← hatInvEval_eq_hatInvSeq]; revert i; decide

/-- Positive and negative witnesses for flat steps and mesh pattern $\mathfrak{a}$: `1224315` has
a flat step and its `maxHatPerm` (`2637415`) contains $\mathfrak{a}$, while `123` (`![0, 1, 2]`)
has no flat steps and its `maxHatPerm` avoids $\mathfrak{a}$. -/
theorem flatStep_and_flatMesh_witnesses :
    let α₁ : Combinatorics.InversionSequence 7 :=
      Combinatorics.InversionSequence.ofBound ![0, 1, 1, 3, 2, 0, 4] (by decide)
    let α₂ : Combinatorics.InversionSequence 3 :=
      Combinatorics.InversionSequence.ofBound ![0, 1, 2] (by decide)
    HasFlatStep (invToNatSeq α₁) ∧ ContainsFlatMeshPerm (maxHatPerm α₁) ∧
      ¬ HasFlatStep (invToNatSeq α₂) ∧ AvoidsFlatMeshPerm (maxHatPerm α₂) := by
  intro α₁ α₂
  have hflat1 : HasFlatStep (invToNatSeq α₁) := by
    refine ⟨1, by decide, ?_⟩
    rw [invToNatSeq_apply, invToNatSeq_apply,
      Combinatorics.InversionSequence.val_ofBound,
      Combinatorics.InversionSequence.val_ofBound]; rfl
  have hflat2 : ¬ HasFlatStep (invToNatSeq α₂) := by
    rintro ⟨i, hi, heq⟩
    rw [invToNatSeq_apply, invToNatSeq_apply,
      Combinatorics.InversionSequence.val_ofBound,
      Combinatorics.InversionSequence.val_ofBound] at heq
    fin_cases i <;> simp at hi heq
  exact ⟨hflat1, (hasFlatStep_iff_containsFlatMeshPerm α₁).mp hflat1, hflat2,
    (not_hasFlatStep_iff_avoidsFlatMeshPerm α₂).mp hflat2⟩

/-- Every Cayley permutation of length `2` is a modified inversion sequence, so
`|\hat{\mathcal{I}}_2| = 3` (strictly exceeding `|\mathcal{I}_2| = 2`). -/
theorem card_modInversionSeq_two : Fintype.card (ModInversionSeq 2) = 3 := by
  have hall : ∀ γ : Combinatorics.CayleyPerm 2, IsModInversionSeq γ := by
    intro γ
    let inv0 : Combinatorics.InversionSequence 2 := ⊥
    let inv1 : Combinatorics.InversionSequence 2 :=
      Combinatorics.InversionSequence.ofBound ![0, 1] (by decide)
    let α₀₀ : DAscentSeq 0 2 := ⟨invToEndSeq inv0, by
      rw [endToNatSeq_invToEndSeq]
      exact (isInversionSeq_invToNatSeq _).isDAscentSeq_of_le le_rfl⟩
    let α₁₀ : DAscentSeq 1 2 := ⟨invToEndSeq inv0, by
      rw [endToNatSeq_invToEndSeq]
      exact (isInversionSeq_invToNatSeq _).isDAscentSeq_of_le (by omega)⟩
    let α₀₁ : DAscentSeq 0 2 := ⟨invToEndSeq inv1, by
      rw [endToNatSeq_invToEndSeq]
      exact (isInversionSeq_invToNatSeq _).isDAscentSeq_of_le le_rfl⟩
    have ha0 : ∀ {d : ℕ} (α : DAscentSeq d 2),
        α.1 = invToEndSeq inv0 → ∀ j : Fin 2, α.toNatSeq j = 0 :=
      fun α h j ↦ by rw [DAscentSeq.toNatSeq_apply, h, val_invToEndSeq_apply]; rfl
    have ha1_0 : α₀₁.toNatSeq (Fin.last 0).castSucc = 0 := by
      rw [DAscentSeq.toNatSeq_apply, val_invToEndSeq_apply,
        Combinatorics.InversionSequence.val_ofBound]; rfl
    have ha1_1 : α₀₁.toNatSeq (Fin.last 1) = 1 := by
      rw [DAscentSeq.toNatSeq_apply, val_invToEndSeq_apply,
        Combinatorics.InversionSequence.val_ofBound]; rfl
    have hd00 : (dHat 0 α₀₀ (Fin.last 0).castSucc : ℕ) = 0 ∧
        (dHat 0 α₀₀ (Fin.last 1) : ℕ) = 0 := by
      have h := Prod.mk.inj (dHat_last_two 0 α₀₀); rw [ha0 α₀₀ rfl, ha0 α₀₀ rfl] at h; exact h
    have hd10 : (dHat 1 α₁₀ (Fin.last 0).castSucc : ℕ) = 1 ∧
        (dHat 1 α₁₀ (Fin.last 1) : ℕ) = 0 := by
      have h := Prod.mk.inj (dHat_last_two 1 α₁₀); rw [ha0 α₁₀ rfl, ha0 α₁₀ rfl] at h; exact h
    have hd01 : (dHat 0 α₀₁ (Fin.last 0).castSucc : ℕ) = 0 ∧
        (dHat 0 α₀₁ (Fin.last 1) : ℕ) = 1 := by
      have h := Prod.mk.inj (dHat_last_two 0 α₀₁); rw [ha1_0, ha1_1] at h; exact h
    have hpos : ((0 : Fin 2) : ℕ) < γ.maxVal := γ.maxVal_pos (by decide)
    rcases CayleyPerm.mem_range_iff_lt_maxVal.mpr hpos with ⟨k, hk⟩
    have h0lt := (γ 0).isLt
    have h1lt := (γ 1).isLt
    have match_dHat : ∀ {d : ℕ} {α : DAscentSeq d 2} {a b : ℕ},
        (γ 0 : ℕ) = a → (γ 1 : ℕ) = b →
        (dHat d α (Fin.last 0).castSucc : ℕ) = a → (dHat d α (Fin.last 1) : ℕ) = b →
        IsModInversionSeq γ := fun {d α a b} hga hgb hda hdb ↦ by
      have heq : γ = dHat d α := CayleyPerm.ext_apply fun i ↦ Fin.ext (by
        fin_cases i; exacts [hga.trans hda.symm, hgb.trans hdb.symm])
      exact heq ▸ isModInversionSeq_dHat d α
    by_cases h0 : (γ 0 : ℕ) = 0
    · by_cases h1 : (γ 1 : ℕ) = 0
      · exact match_dHat h0 h1 hd00.1 hd00.2
      · exact match_dHat h0 (by omega) hd01.1 hd01.2
    · have h1' : (γ 1 : ℕ) = 0 := by
        fin_cases k
        · have := congrArg Fin.val hk; change (γ 0 : ℕ) = 0 at this; omega
        · exact congrArg Fin.val hk
      exact match_dHat (by omega) h1' hd10.1 hd10.2
  exact (Fintype.card_congr
    ⟨Subtype.val, fun γ ↦ ⟨γ, hall γ⟩, fun _ ↦ ModInversionSeq.ext rfl, fun _ ↦ rfl⟩).trans
    CayleyPerm.card_cayleyPerm_two

end Papers.arxiv_2406_12610
