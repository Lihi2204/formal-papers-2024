module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteBoxTuran
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2411_03451.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of Non-Redundancy and Chain Length

Formalization of the structural applications in §6 of `arXiv:2411.03451v2` (*Redundancy Is All You
Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under standard
Lean axioms.

## Source correspondence (`arxiv-v2.tex`)

- §6.1 & §6.5.1 (`thm:group-sparsifier` / Theorem 6.1 & Theorem 6.8, lines 1502–1520 & 1591–1608):
  non-Abelian group codes `groupSupportCodeword`, `groupSupportCode`, `groupHammingWeight`,
  `groupWeightedVal`, `IsGroupCodeSparsifier`, `IsWeightedGroupCodeSparsifier`, their equivalences
  with Boolean code sparsifiers, and logarithmic bounds `two_pow_clCode_groupSupportCode_le`,
  `clCode_groupSupportCode_le_clog`, `clCode_groupSupportCode_le_log`, and
  `nrdCode_groupSupportCode_le_log`.
- §6.2 & §6.5.2 (`thm:carbonnel` / Theorem 6.2 & `thm:carbonnel-cl` / Theorem 6.9,
  lines 1524–1542 & 1610–1631): Boolean subcube criterion `HasTwoCubeCopy` (with cardinality and
  Boolean-cube characterizations) and Carbonnel's maximum-size dichotomies
  `nrdCSP_dichotomy_carbonnel` and `clCSP_dichotomy_carbonnel`, proved via
  `TauCeti.UniformHypergraph.exists_card_le_of_not_containsPartiteBox_last`.
- §6.3 & §6.5.3 (`thm:maltsev-nrd` / Theorem 6.4 & `thm:maltsev-cl` / Theorem 6.11,
  lines 1544–1560 & 1633–1645): Mal'tsev operations and predicates `IsMaltsevOp`,
  `IsMaltsevPred`, the group Mal'tsev operation `groupMaltsevOp` (with subgroup and coset
  instances), the Bulatov–Dalmau signature lemma `eq_of_subset_of_maltsevSig_eq`, and linear
  bounds `clCSP_le_of_isMaltsevPred`, `nrdCSP_le_of_isMaltsevPred`, `clCSP_maltsev_isBigO`, and
  `nrdCSP_maltsev_isBigO`.
- §6.4 (`thm:nrd-gadget` / Theorem 6.6, lines 1562–1583): gadget reductions for non-redundancy
  covering contravariant minors (`nrdCSP_minor_le`), surjective and bijective direct-image
  projections (`nrdCSP_proj_surjective_le`, `nrdCSP_proj_surjective_isBigO`,
  `nrdCSP_proj_bijective_eq`), domain restrictions (`nrdCSP_domainRestrict_le_mul`,
  `nrdCSP_domainRestrict_le`, `nrdCSP_domainRestrict_isBigO`), and conjunctions
  (`nrdCSP_inter_le`).
- Source note on §6.4 (`thm:nrd-gadget`, item 1): the direct-image projection
  `R = {a ∘ π | a ∈ P}` does not in general satisfy `\mathrm{NRD}(R, n) = O(\mathrm{NRD}(P, n))`
  when `π : Fin s → Fin r` is non-surjective (existential quantification can increase
  non-redundancy from `O(n)` to `Ω(n²)`, witnessed by
  `exists_counterexample_nrd_gadget_non_surjective`), whereas both the contravariant minor
  `{b | b ∘ τ ∈ P}` and surjective direct-image projections (for `P ≠ Set.univ`) satisfy the
  monotonicity bound.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset Filter Asymptotics
open scoped BigOperators

/-! ### Section 1: Non-Abelian Group Codes -/

section GroupCodes
variable {ι G : Type*}

/-- Binary support indicator codeword `i ↦ 1[h i ≠ 1]` of a group-valued word `h : ι → G`. -/
noncomputable def groupSupportCodeword [One G] (h : ι → G) : ι → Bool :=
  fun i ↦ by classical exact decide (h i ≠ 1)
theorem groupSupportCodeword_def [One G] (h : ι → G) [DecidablePred fun i ↦ h i ≠ 1] :
    groupSupportCodeword h = fun i ↦ decide (h i ≠ 1) := by
  ext i; unfold groupSupportCodeword; by_cases hi : h i ≠ 1 <;> simp [hi]
@[simp, grind =] theorem groupSupportCodeword_apply_eq_true [One G] {h : ι → G} {i : ι} :
    groupSupportCodeword h i = true ↔ h i ≠ 1 := by
  classical rw [groupSupportCodeword_def]; simp
@[simp, grind =] theorem groupSupportCodeword_apply_eq_false [One G] {h : ι → G} {i : ι} :
    groupSupportCodeword h i = false ↔ h i = 1 := by
  classical rw [groupSupportCodeword_def]; simp

/-- Binary support code `C_H = {(1[h i ≠ 1])_i : h ∈ H}` associated to a subgroup `H ≤ G^ι`. -/
noncomputable def groupSupportCode [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) : Finset (ι → Bool) := by
  classical exact (Finset.univ.filter (· ∈ H)).image groupSupportCodeword
theorem groupSupportCode_def [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (H : Subgroup (ι → G)) [DecidablePred (· ∈ H)] :
    groupSupportCode H = (Finset.univ.filter (· ∈ H)).image groupSupportCodeword := by
  unfold groupSupportCode; ext c; simp
@[simp, grind =] theorem mem_groupSupportCode [Group G] [Fintype G] [Fintype ι]
    {H : Subgroup (ι → G)} {c : ι → Bool} :
    c ∈ groupSupportCode H ↔ ∃ h ∈ H, groupSupportCodeword h = c := by
  classical rw [groupSupportCode_def]; simp

/-- Hamming weight (number of non-identity coordinates) of a group word `h : ι → G`. -/
noncomputable def groupHammingWeight [One G] [Fintype ι] (h : ι → G) : ℕ := by
  classical exact #(Finset.univ.filter fun i ↦ h i ≠ 1)
theorem groupHammingWeight_def [One G] [Fintype ι] (h : ι → G) [DecidablePred fun i ↦ h i ≠ 1] :
    groupHammingWeight h = #(Finset.univ.filter fun i ↦ h i ≠ 1) := by
  unfold groupHammingWeight; congr 1; ext i; simp
@[simp] theorem groupHammingWeight_eq_hammingWeight [One G] [Fintype ι] (h : ι → G) :
    groupHammingWeight h = hammingWeight (groupSupportCodeword h) := by
  classical simp [groupHammingWeight_def, hammingWeight_def]

/-- Weighted sum `∑_{i : h i ≠ 1} w i` of non-identity coordinates of a group word `h : ι → G`. -/
noncomputable def groupWeightedVal [One G] [Fintype ι] (w : ι → ℝ) (h : ι → G) : ℝ := by
  classical exact ∑ i : ι, if h i ≠ 1 then w i else 0
theorem groupWeightedVal_def [One G] [Fintype ι] (w : ι → ℝ) (h : ι → G)
    [DecidablePred fun i ↦ h i ≠ 1] :
    groupWeightedVal w h = ∑ i : ι, if h i ≠ 1 then w i else 0 := by
  unfold groupWeightedVal; exact sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem groupWeightedVal_eq_codeInner [One G] [Fintype ι] (w : ι → ℝ) (h : ι → G) :
    groupWeightedVal w h = codeInner w (groupSupportCodeword h) := by
  classical
  rw [groupWeightedVal_def, codeInner_def]
  exact sum_congr rfl fun i _ ↦ by by_cases hi : h i ≠ 1 <;> simp [hi]

/-- `w : ι → ℝ` is an `ε`-sparsifier of the group code `H ≤ G^ι`. -/
@[expose] def IsGroupCodeSparsifier [Group G] [Fintype ι] (H : Subgroup (ι → G)) (ε : ℝ)
    (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ h ∈ H,
    (1 - ε) * (groupHammingWeight h : ℝ) ≤ groupWeightedVal w h ∧
      groupWeightedVal w h ≤ (1 + ε) * (groupHammingWeight h : ℝ)
theorem isGroupCodeSparsifier_def [Group G] [Fintype ι] (H : Subgroup (ι → G)) (ε : ℝ)
    (w : ι → ℝ) :
    IsGroupCodeSparsifier H ε w = ((∀ i, 0 ≤ w i) ∧ ∀ h ∈ H,
      (1 - ε) * (groupHammingWeight h : ℝ) ≤ groupWeightedVal w h ∧
        groupWeightedVal w h ≤ (1 + ε) * (groupHammingWeight h : ℝ)) := rfl

/-- `w : ι → ℝ` is a `(w₀, ε)`-sparsifier of the group code `H ≤ G^ι`. -/
@[expose] def IsWeightedGroupCodeSparsifier [Group G] [Fintype ι] (H : Subgroup (ι → G))
    (w₀ : ι → ℝ) (ε : ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ h ∈ H,
    (1 - ε) * groupWeightedVal w₀ h ≤ groupWeightedVal w h ∧
      groupWeightedVal w h ≤ (1 + ε) * groupWeightedVal w₀ h
theorem isWeightedGroupCodeSparsifier_def [Group G] [Fintype ι] (H : Subgroup (ι → G))
    (w₀ : ι → ℝ) (ε : ℝ) (w : ι → ℝ) :
    IsWeightedGroupCodeSparsifier H w₀ ε w = ((∀ i, 0 ≤ w i) ∧ ∀ h ∈ H,
      (1 - ε) * groupWeightedVal w₀ h ≤ groupWeightedVal w h ∧
        groupWeightedVal w h ≤ (1 + ε) * groupWeightedVal w₀ h) := rfl

/-- Sparsifiers of a group code `H ≤ G^ι` coincide with sparsifiers of its support code `C_H`. -/
@[simp] theorem isGroupCodeSparsifier_iff_isCodeSparsifier [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) (ε : ℝ) (w : ι → ℝ) :
    IsGroupCodeSparsifier H ε w ↔ IsCodeSparsifier (groupSupportCode H) ε w := by
  rw [isGroupCodeSparsifier_def, isCodeSparsifier_def]; simp only [mem_groupSupportCode]
  exact ⟨fun ⟨hw, hH⟩ ↦ ⟨hw, fun _ ⟨h, hh, hEq⟩ ↦ hEq ▸ by simpa using hH h hh⟩,
    fun ⟨hw, hC⟩ ↦ ⟨hw, fun h hh ↦ by simpa using hC _ ⟨h, hh, rfl⟩⟩⟩

/-- Weighted sparsifiers of `H ≤ G^ι` coincide with weighted sparsifiers of `C_H`. -/
@[simp] theorem isWeightedGroupCodeSparsifier_iff_isWeightedCodeSparsifier [Group G] [Fintype G]
    [Fintype ι] (H : Subgroup (ι → G)) (w₀ : ι → ℝ) (ε : ℝ) (w : ι → ℝ) :
    IsWeightedGroupCodeSparsifier H w₀ ε w ↔
      IsWeightedCodeSparsifier (groupSupportCode H) w₀ ε w := by
  rw [isWeightedGroupCodeSparsifier_def, isWeightedCodeSparsifier_def]
  simp only [mem_groupSupportCode]
  exact ⟨fun ⟨hw, hH⟩ ↦ ⟨hw, fun _ ⟨h, hh, hEq⟩ ↦ hEq ▸ by simpa using hH h hh⟩,
    fun ⟨hw, hC⟩ ↦ ⟨hw, fun h hh ↦ by simpa using hC _ ⟨h, hh, rfl⟩⟩⟩

private lemma list_prod_eval_eq_one [Group G] {L : List (ι → G)} {x : ι}
    (hL : ∀ g ∈ L, g x = 1) : L.prod x = 1 := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    simp only [List.prod_cons, Pi.mul_apply]
    rw [hL g List.mem_cons_self, ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg'), one_mul]

private lemma two_pow_le_card_of_isCodeChain_groupSupportCode [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] {ℓ : ℕ} {a : Fin ℓ → ι} {c : Fin ℓ → ι → Bool}
    (hch : IsCodeChain (groupSupportCode H) ℓ a c) : 2 ^ ℓ ≤ Fintype.card H := by
  classical
  choose hval hh_mem hh_eq using fun k : Fin ℓ ↦ mem_groupSupportCode.mp (hch.2.2.1 k)
  let h : Fin ℓ → H := fun k ↦ ⟨hval k, hh_mem k⟩
  let factor : (Fin ℓ → Bool) → Fin ℓ → H := fun b k ↦ if b k then h k else 1
  let prodWord : (Fin ℓ → Bool) → H := fun b ↦ (List.ofFn (factor b)).prod
  have hinj : Function.Injective prodWord := fun b b' hEq ↦ by
    by_contra hne
    have hdiff : (Finset.univ.filter fun k : Fin ℓ ↦ b k ≠ b' k).Nonempty :=
      let ⟨k, hk⟩ := Function.ne_iff.mp hne; ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
    let j : Fin ℓ := (Finset.univ.filter fun k : Fin ℓ ↦ b k ≠ b' k).min' hdiff
    have hj_ne : b j ≠ b' j := (mem_filter.mp (min'_mem _ hdiff)).2
    have hj_min : ∀ k : Fin ℓ, k < j → b k = b' k := fun k hk ↦ by
      by_contra hbk
      exact absurd (min'_le _ k (mem_filter.mpr ⟨mem_univ k, hbk⟩)) (not_le.mpr hk)
    let Lb := List.ofFn (factor b); let Lb' := List.ofFn (factor b')
    have htake : Lb.take j.1 = Lb'.take j.1 := by
      refine List.ext_getElem (by simp [Lb, Lb']) fun t ht₁ _ ↦ ?_
      have ht_lt : t < j.1 := by simpa [Lb] using (List.length_take_le j.1 Lb).trans_lt' ht₁
      simp only [List.getElem_take, Lb, Lb', List.getElem_ofFn, factor]
      rw [hj_min ⟨t, lt_trans ht_lt j.2⟩ (Fin.mk_lt_mk.mpr ht_lt)]
    have hsplit : (Lb.take j.1).prod * (Lb.drop j.1).prod =
        (Lb'.take j.1).prod * (Lb'.drop j.1).prod := by
      simpa [← List.prod_append, List.take_append_drop] using hEq
    rw [htake] at hsplit; have hdrop := mul_left_cancel hsplit
    rw [List.drop_eq_getElem_cons (show j.1 < Lb.length by simp [Lb]),
      List.drop_eq_getElem_cons (show j.1 < Lb'.length by simp [Lb']),
      List.prod_cons, List.prod_cons] at hdrop
    have heval := congr_fun (congr_arg Subtype.val hdrop) (a j)
    simp only [Subgroup.coe_mul, Pi.mul_apply] at heval
    have htail : ∀ d : Fin ℓ → Bool,
        (((List.ofFn (factor d)).drop (j.1 + 1)).prod : ι → G) (a j) = 1 := fun d ↦ by
      rw [show (((List.ofFn (factor d)).drop (j.1 + 1)).prod : ι → G) =
        (((List.ofFn (factor d)).drop (j.1 + 1)).map Subtype.val).prod by simp]
      refine list_prod_eval_eq_one fun g hg ↦ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have ht_lt : j.1 + 1 + t < ℓ := by
        have : ((List.ofFn (factor d)).drop (j.1 + 1)).length = ℓ - (j.1 + 1) := by simp
        omega
      simp only [List.getElem_drop, List.getElem_ofFn, factor]
      split_ifs with hdt
      · exact groupSupportCodeword_apply_eq_false.mp (hh_eq _ ▸ hch.2.2.2.2 j
          ⟨j.1 + 1 + t, ht_lt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Nat.le_add_right _ _))))
      · rfl
    rw [htail b, htail b', mul_one, mul_one] at heval
    simp only [Lb, Lb', List.getElem_ofFn, factor] at heval
    have hdiag : hval j (a j) ≠ 1 :=
      groupSupportCodeword_apply_eq_true.mp (hh_eq j ▸ hch.2.2.2.1 j)
    cases hbj : b j <;> cases hbj' : b' j
    · exact hj_ne (hbj.trans hbj'.symm)
    · exact hdiag (by simpa [hbj, hbj', h] using heval.symm)
    · exact hdiag (by simpa [hbj, hbj', h] using heval)
    · exact hj_ne (hbj.trans hbj'.symm)
  simpa using Fintype.card_le_of_injective prodWord hinj

/-- Every chain of length `ℓ` in the support code of a finite group code `H ≤ G^ι` satisfies
`2 ^ ℓ ≤ |H|`. -/
theorem two_pow_clCode_groupSupportCode_le [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] : 2 ^ clCode (groupSupportCode H) ≤ Fintype.card H :=
  let ⟨_, _, hch⟩ := exists_isCodeChain_clCode (groupSupportCode H)
  two_pow_le_card_of_isCodeChain_groupSupportCode H hch

/-- Chain length of a finite group support code is at most `⌈log₂ |H|⌉`. -/
theorem clCode_groupSupportCode_le_clog [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] :
    clCode (groupSupportCode H) ≤ Nat.clog 2 (Fintype.card H) :=
  (Nat.le_log_of_pow_le (by omega) (two_pow_clCode_groupSupportCode_le H)).trans
    (Nat.log_le_clog 2 (Fintype.card H))

/-- Chain length of a finite group support code is at most `log₂ |H|`. -/
theorem clCode_groupSupportCode_le_log [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] :
    (clCode (groupSupportCode H) : ℝ) ≤ Real.logb 2 (Fintype.card H) := by
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hH_pos, Real.rpow_natCast]
  exact_mod_cast two_pow_clCode_groupSupportCode_le H

/-- Non-redundancy of a finite group support code is at most `log₂ |H|`. -/
theorem nrdCode_groupSupportCode_le_log [Group G] [Fintype G] [Fintype ι]
    (H : Subgroup (ι → G)) [Fintype H] :
    (nrdCode (groupSupportCode H) : ℝ) ≤ Real.logb 2 (Fintype.card H) :=
  le_trans (Nat.cast_le.mpr (nrdCode_le_clCode (groupSupportCode H)))
    (clCode_groupSupportCode_le_log H)

end GroupCodes

/-! ### Section 2: Carbonnel's Maximum-Size Dichotomy -/

section Carbonnel
variable {r : ℕ} {D : Type*}

/-- CSP chain length strictly exceeds CSP non-redundancy:
`\mathrm{NRD}(R, n) + 1 ≤ \mathrm{CL}(R, n)`. -/
theorem nrdCSP_add_one_le_clCSP (R : Set (Fin r → D)) (n : ℕ) :
    nrdCSP R n + 1 ≤ clCSP R n := by
  obtain ⟨Ψ, hnr, hcard⟩ := le_nrdCSP_iff.mp (le_refl (nrdCSP R n))
  have hEq : #Ψ = nrdCSP R n := le_antisymm (nrdCSP_le_iff.mp le_rfl Ψ hnr) hcard
  rw [← hEq, add_one_le_clCSP_iff R (Fintype.card_fin n)]
  let e : Fin #Ψ ≃ Ψ := (Fintype.equivFinOfCardEq (Fintype.card_coe Ψ)).symm
  choose σ hσ_not hσ_all using fun y : Ψ ↦ hnr y.1 y.2
  exact ⟨fun i ↦ σ (e i), fun i ↦ (e i).1, fun i ↦ ⟨fun j hji ↦
    hσ_all (e i) (e j).1 (e j).2 fun hsub ↦ hji.ne (e.injective (Subtype.ext hsub)), hσ_not (e i)⟩⟩

/-- CSP non-redundancy is bounded above by CSP chain length. -/
theorem nrdCSP_le_clCSP (R : Set (Fin r → D)) (n : ℕ) : nrdCSP R n ≤ clCSP R n :=
  Nat.le_of_succ_le (nrdCSP_add_one_le_clCSP R n)

/-- Predicate `R ⊆ D^r` contains a Boolean `2`-cube copy (`OR_r`-type subcube) if there exist
`2`-element subsets `D_0, …, D_{r-1} ⊆ D` whose Cartesian product misses a unique tuple of `R`. -/
@[expose] def HasTwoCubeCopy (R : Set (Fin r → D)) : Prop :=
  ∃ (D_sub : Fin r → Finset D), (∀ i, #(D_sub i) = 2) ∧
    ∃ t₀ : Fin r → D, (∀ i, t₀ i ∈ D_sub i) ∧ t₀ ∉ R ∧
      ∀ t : Fin r → D, (∀ i, t i ∈ D_sub i) → t ≠ t₀ → t ∈ R
theorem hasTwoCubeCopy_def (R : Set (Fin r → D)) :
    HasTwoCubeCopy R = (∃ (D_sub : Fin r → Finset D), (∀ i, #(D_sub i) = 2) ∧
      ∃ t₀ : Fin r → D, (∀ i, t₀ i ∈ D_sub i) ∧ t₀ ∉ R ∧
        ∀ t : Fin r → D, (∀ i, t i ∈ D_sub i) → t ≠ t₀ → t ∈ R) := rfl

/-- Cardinality characterization of `HasTwoCubeCopy` on `Fintype.piFinset D_sub`. -/
theorem hasTwoCubeCopy_iff_card (R : Set (Fin r → D)) [DecidablePred (· ∈ R)] :
    HasTwoCubeCopy R ↔
      ∃ D_sub : Fin r → Finset D, (∀ i, #(D_sub i) = 2) ∧
        #((Fintype.piFinset D_sub).filter fun t ↦ t ∈ R) = 2 ^ r - 1 := by
  classical
  constructor
  · rintro ⟨D_sub, hcard, t₀, ht₀_mem, ht₀_not, hall⟩; refine ⟨D_sub, hcard, ?_⟩
    have hfilt : (Fintype.piFinset D_sub).filter (fun t ↦ t ∈ R) =
        (Fintype.piFinset D_sub).erase t₀ := by
      ext t; simp only [mem_filter, Fintype.mem_piFinset, mem_erase]
      exact ⟨fun ⟨ht, htR⟩ ↦ ⟨fun hEq ↦ ht₀_not (hEq ▸ htR), ht⟩,
        fun ⟨hne, ht⟩ ↦ ⟨ht, hall t ht hne⟩⟩
    rw [hfilt, card_erase_of_mem (Fintype.mem_piFinset.mpr ht₀_mem), Fintype.card_piFinset]
    simp [hcard]
  · rintro ⟨D_sub, hcard, hfilt⟩; refine ⟨D_sub, hcard, ?_⟩
    let B := Fintype.piFinset D_sub; let A := B.filter fun t ↦ t ∈ R
    have hA : #A = 2 ^ r - 1 := hfilt
    have hB : #B = 2 ^ r := by simp [B, Fintype.card_piFinset, hcard]
    have hsdiff : #(B \ A) = 1 := by
      have hadd := card_sdiff_add_card_eq_card (show A ⊆ B from filter_subset _ _)
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega); omega
    obtain ⟨t₀, ht₀_eq⟩ := card_eq_one.mp hsdiff
    obtain ⟨ht₀B, ht₀A⟩ := mem_sdiff.mp (ht₀_eq ▸ mem_singleton_self t₀)
    refine ⟨t₀, Fintype.mem_piFinset.mp ht₀B, fun hR ↦ ht₀A (mem_filter.mpr ⟨ht₀B, hR⟩),
      fun t ht hne ↦ by_contra fun htR ↦ hne (mem_singleton.mp (ht₀_eq ▸ mem_sdiff.mpr
        ⟨Fintype.mem_piFinset.mpr ht, fun hA' ↦ htR (mem_filter.mp hA').2⟩))⟩

/-- Cardinality characterization of `HasTwoCubeCopy` over `Finset.univ` on a finite domain `D`. -/
theorem hasTwoCubeCopy_iff_card_univ [Fintype D] [DecidableEq D] (R : Set (Fin r → D))
    [DecidablePred (· ∈ R)] :
    HasTwoCubeCopy R ↔
      ∃ D_sub : Fin r → Finset D, (∀ i, #(D_sub i) = 2) ∧
        #(Finset.univ.filter fun t : Fin r → D ↦ (∀ i, t i ∈ D_sub i) ∧ t ∈ R) = 2 ^ r - 1 := by
  rw [hasTwoCubeCopy_iff_card R]; refine exists_congr fun D_sub ↦ and_congr_right fun _ ↦ ?_
  have hEq : (Fintype.piFinset D_sub).filter (fun t ↦ t ∈ R) =
      Finset.univ.filter (fun t : Fin r → D ↦ (∀ i, t i ∈ D_sub i) ∧ t ∈ R) := by
    ext t; simp [Fintype.mem_piFinset]
  rw [hEq]

/-- Boolean-cube parametrization of `HasTwoCubeCopy`. -/
theorem hasTwoCubeCopy_iff_bool (R : Set (Fin r → D)) :
    HasTwoCubeCopy R ↔
      ∃ (b₀ b₁ : Fin r → D), (∀ i, b₀ i ≠ b₁ i) ∧
        ∃ s_bad : Fin r → Bool, ∀ s : Fin r → Bool,
          (fun i ↦ if s i then b₁ i else b₀ i) ∈ R ↔ s ≠ s_bad := by
  classical
  constructor
  · rintro ⟨D_sub, hcard, t₀, ht₀_mem, ht₀_not, hall⟩
    have hex : ∀ i : Fin r, ∃ x ∈ D_sub i, x ≠ t₀ i := fun i ↦ by
      have h1 : #((D_sub i).erase (t₀ i)) = 1 := by rw [card_erase_of_mem (ht₀_mem i), hcard i]
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #((D_sub i).erase (t₀ i)))
      exact ⟨x, (mem_erase.mp hx).2, (mem_erase.mp hx).1⟩
    choose b₁ hb₁_mem hb₁_ne using hex
    refine ⟨t₀, b₁, fun i ↦ (hb₁_ne i).symm, fun _ ↦ false, fun s ↦ ?_⟩
    have hmem : ∀ i, (if s i then b₁ i else t₀ i) ∈ D_sub i := fun i ↦ by
      cases s i <;> simp [ht₀_mem i, hb₁_mem i]
    refine ⟨fun hR hEq ↦ ht₀_not ((funext fun i ↦ by simp [hEq] :
        (fun i ↦ if s i then b₁ i else t₀ i) = t₀) ▸ hR),
      fun hne ↦ hall _ hmem fun hEq ↦ hne (funext fun i ↦ ?_)⟩
    have hi := congr_fun hEq i
    cases hsi : s i
    · rfl
    · exact absurd (by simpa [hsi] using hi) (hb₁_ne i)
  · rintro ⟨b₀, b₁, hne, s_bad, hs⟩
    let D_sub : Fin r → Finset D := fun i ↦ {b₀ i, b₁ i}
    refine ⟨D_sub, fun i ↦ card_pair (hne i), fun i ↦ if s_bad i then b₁ i else b₀ i,
      fun i ↦ by cases hbi : s_bad i <;> simp [D_sub, hbi],
      fun hR ↦ ((hs s_bad).mp hR) rfl, fun t ht ht_ne ↦ ?_⟩
    let s : Fin r → Bool := fun i ↦ decide (t i = b₁ i)
    have hteq : (fun i ↦ if s i then b₁ i else b₀ i) = t := funext fun i ↦ by
      rcases (by simpa [D_sub] using ht i : t i = b₀ i ∨ t i = b₁ i) with h | h <;>
        simp [s, h, hne i]
    rw [← hteq, hs s]; exact fun hEq ↦ ht_ne (hteq.symm.trans (by simp [hEq]))

/-- Explicit `Ω(n^r)` lower bound on `\mathrm{NRD}(R, n)` when `HasTwoCubeCopy R` holds. -/
theorem div_pow_le_nrdCSP_of_hasTwoCubeCopy {R : Set (Fin r → D)} (hr : 1 ≤ r)
    (h : HasTwoCubeCopy R) (n : ℕ) : (n / r) ^ r ≤ nrdCSP R n := by
  classical
  obtain ⟨b₀, b₁, _, s_bad, hs⟩ := (hasTwoCubeCopy_iff_bool R).mp h
  let a₀ : Fin r → D := fun i ↦ if s_bad i then b₁ i else b₀ i
  let a₁ : Fin r → D := fun i ↦ if s_bad i then b₀ i else b₁ i
  have ha_iff : ∀ s : Fin r → Bool,
      (fun i ↦ if s i then a₁ i else a₀ i) ∈ R ↔ s ≠ (fun _ ↦ false) := fun s ↦ by
    have hrew : (fun i ↦ if s i then a₁ i else a₀ i) =
        fun i ↦ if xor (s i) (s_bad i) then b₁ i else b₀ i := funext fun i ↦ by
      cases s i <;> cases hbi : s_bad i <;> simp [a₀, a₁, hbi]
    rw [hrew, hs]
    refine ⟨fun hne' hEq ↦ hne' (funext fun i ↦ by simp [hEq]),
      fun hne' hEq ↦ hne' (funext fun i ↦ ?_)⟩
    have hi := congr_fun hEq i
    cases hsi : s i <;> cases hbi : s_bad i <;> simp [hsi, hbi] at hi ⊢
  set k := n / r
  let varIdx : Fin r → Fin k → Fin n := fun i j ↦ ⟨i.1 * k + j.1, by
    have h1 : (i.1 + 1) * k ≤ r * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.2)
    have h2 : r * k ≤ n := Nat.mul_div_le n r
    have h3 : i.1 * k + j.1 < (i.1 + 1) * k := by rw [Nat.add_mul, one_mul]; omega
    omega⟩
  let Ψ : Finset (Fin r → Fin n) :=
    Finset.univ.image fun u : Fin r → Fin k ↦ fun i ↦ varIdx i (u i)
  have hΨ_inj : Function.Injective (fun u : Fin r → Fin k ↦ fun i ↦ varIdx i (u i)) :=
    fun _ _ hEq ↦ funext fun i ↦ Fin.ext (by
      have hi := congr_arg Fin.val (congr_fun hEq i); simp only [varIdx] at hi; omega)
  have hΨ_card : #Ψ = k ^ r := by rw [card_image_of_injective _ hΨ_inj]; simp
  have hΨ_nr : IsNonRedundantCSP R Ψ := fun y hy ↦ by
    obtain ⟨u, -, rfl⟩ := mem_image.mp hy
    have hk_pos : 0 < k := by have := (u ⟨0, hr⟩).2; omega
    let σ : Fin n → D := fun x ↦
      if hx : x.1 / k < r then
        if x = varIdx ⟨x.1 / k, hx⟩ (u ⟨x.1 / k, hx⟩) then a₀ ⟨x.1 / k, hx⟩ else a₁ ⟨x.1 / k, hx⟩
      else a₀ ⟨0, hr⟩
    have hσ_eval : ∀ (i : Fin r) (j : Fin k),
        σ (varIdx i j) = if decide (j ≠ u i) then a₁ i else a₀ i := fun i j ↦ by
      have hdiv : (i.1 * k + j.1) / k = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.2, add_zero]
      have hlt : (varIdx i j).1 / k < r := by simp [varIdx, hdiv]
      simp only [σ, hlt, ↓reduceDIte]
      rw [show (⟨(varIdx i j).1 / k, hlt⟩ : Fin r) = i from Fin.ext (by simp [varIdx, hdiv])]
      have hveq : varIdx i j = varIdx i (u i) ↔ j = u i :=
        ⟨fun hve ↦ Fin.ext (by have := congr_arg Fin.val hve; simp [varIdx] at this; omega),
         fun hje ↦ hje ▸ rfl⟩
      by_cases hju : j = u i <;> simp [hveq, hju]
    refine ⟨σ, ?_, fun y' hy' hne' ↦ ?_⟩
    · have hcomp : (σ ∘ fun i ↦ varIdx i (u i)) =
          fun i ↦ if (fun _ ↦ false) i then a₁ i else a₀ i := funext fun i ↦ by simp [hσ_eval]
      rw [hcomp, ha_iff]; exact not_not.mpr rfl
    · obtain ⟨u', -, rfl⟩ := mem_image.mp hy'
      have hu_ne : u' ≠ u := fun hEq ↦ hne' (hEq ▸ rfl)
      have hcomp : (σ ∘ fun i ↦ varIdx i (u' i)) =
          fun i ↦ if decide (u' i ≠ u i) then a₁ i else a₀ i := funext fun i ↦ by simp [hσ_eval]
      rw [hcomp, ha_iff]
      exact fun hs0 ↦ hu_ne (funext fun i ↦ by have hi := congr_fun hs0 i; simpa using hi)
  exact hΨ_card ▸ le_nrdCSP_iff.mpr ⟨Ψ, hΨ_nr, le_rfl⟩

/-- Erdős–Kővári–Sós–Turán upper bound on `\mathrm{CL}(R, n)` when `¬ HasTwoCubeCopy R`. -/
theorem clCSP_le_of_not_hasTwoCubeCopy {R : Set (Fin r → D)} (hr : 1 ≤ r)
    (hnot : ¬ HasTwoCubeCopy R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (clCSP R n : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) + 1 := by
  classical
  obtain ⟨C, hC0, hTuran⟩ :=
    TauCeti.UniformHypergraph.exists_card_le_of_not_containsPartiteBox_last hr
      (fun _ : Fin r ↦ 2) (fun _ ↦ by omega)
  refine ⟨C, hC0, fun n ↦ ?_⟩
  set ℓ := clCSP R n - 1; have h1 : 1 ≤ clCSP R n := one_le_clCSP R n
  rw [show (clCSP R n : ℝ) = (ℓ : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel h1).symm]
  obtain ⟨σ, y, hsep⟩ :=
    (add_one_le_clCSP_iff R (Fintype.card_fin n)).mp (show ℓ + 1 ≤ clCSP R n by omega)
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hij ▸ (hsep j).1 i hlt) (hsep j).2
    · rfl
    · exact absurd (hij.symm ▸ (hsep i).1 j hgt) (hsep i).2
  let Y : Finset (Fin r → Fin n) := Finset.univ.image y
  have hY_card : #Y = ℓ := by rw [card_image_of_injective _ hy_inj]; simp
  have hfree : ¬ TauCeti.UniformHypergraph.ContainsPartiteBox
      (Y : Set (Fin r → Fin n)) (fun _ ↦ 2) := by
    rw [TauCeti.UniformHypergraph.containsPartiteBox_iff]; rintro ⟨A, hAcard, hAmem⟩
    let B : Finset (Fin r → Fin n) := Fintype.piFinset A
    have hB_sub : ∀ g ∈ B, g ∈ Y := fun g hg ↦ hAmem g (Fintype.mem_piFinset.mp hg)
    have hB_ne : B.Nonempty := card_pos.mp (by simp [B, Fintype.card_piFinset, hAcard])
    let I : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ y i ∈ B
    have hI_ne : I.Nonempty := by
      obtain ⟨g, hgB⟩ := hB_ne; obtain ⟨i, -, rfl⟩ := mem_image.mp (hB_sub g hgB)
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hgB⟩⟩
    let i₀ : Fin ℓ := I.max' hI_ne
    have hi₀_B : y i₀ ∈ B := (mem_filter.mp (max'_mem I hI_ne)).2
    have hother : ∀ g ∈ B, g ≠ y i₀ → (σ i₀ ∘ g) ∈ R := fun g hgB hne ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp (hB_sub g hgB)
      exact (hsep i₀).1 j (lt_of_le_of_ne
        (le_max' I j (mem_filter.mpr ⟨mem_univ j, hgB⟩)) fun hEq ↦ hne (hEq ▸ rfl))
    let D_sub : Fin r → Finset D := fun k ↦ (A k).image (σ i₀)
    have hD_card : ∀ k : Fin r, #(D_sub k) = 2 := fun k ↦ by
      have hinj_k : Set.InjOn (σ i₀) (A k : Set (Fin n)) := fun u hu v hv hEq ↦ by
        by_contra huv
        have hyk : y i₀ k ∈ A k := (Fintype.mem_piFinset.mp hi₀_B) k
        have hw : ∃ w ∈ A k, w ≠ y i₀ k ∧ σ i₀ w = σ i₀ (y i₀ k) := by
          by_cases hu0 : u = y i₀ k
          · exact ⟨v, hv, fun h ↦ huv (hu0.trans h.symm), hEq.symm.trans (hu0 ▸ rfl)⟩
          · by_cases hv0 : v = y i₀ k
            · exact ⟨u, hu, hu0, hEq.trans (hv0 ▸ rfl)⟩
            · obtain ⟨x₁, x₂, _, hxEq⟩ := card_eq_two.mp (hAcard k)
              simp only [Finset.mem_coe, hxEq, mem_insert, mem_singleton] at hu hv hyk
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · rcases hyk with h1 | h2 <;> [exact absurd h1.symm hu0; exact absurd h2.symm hv0]
              · rcases hyk with h1 | h2 <;> [exact absurd h1.symm hv0; exact absurd h2.symm hu0]
              · exact absurd rfl huv
        obtain ⟨w, hwA, hw_ne, hw_eq⟩ := hw
        let g : Fin r → Fin n := Function.update (y i₀) k w
        have hgB : g ∈ B := Fintype.mem_piFinset.mpr fun m ↦ by
          by_cases hmk : m = k
          · subst hmk; simpa [g] using hwA
          · simp [g, hmk, (Fintype.mem_piFinset.mp hi₀_B) m]
        have hg_ne : g ≠ y i₀ := fun hEq' ↦ hw_ne (by simpa [g] using congr_fun hEq' k)
        have hcomp : σ i₀ ∘ g = σ i₀ ∘ y i₀ := funext fun m ↦ by
          by_cases hmk : m = k <;> simp [g, hmk, hw_eq]
        exact (hsep i₀).2 (hcomp ▸ hother g hgB hg_ne)
      rw [card_image_of_injOn hinj_k, hAcard k]
    refine hnot ⟨D_sub, hD_card, σ i₀ ∘ y i₀,
      fun k ↦ mem_image_of_mem (σ i₀) ((Fintype.mem_piFinset.mp hi₀_B) k),
      (hsep i₀).2, fun t ht ht_ne ↦ ?_⟩
    choose g hgA hgt using fun k : Fin r ↦ mem_image.mp (ht k)
    exact (funext hgt : σ i₀ ∘ g = t) ▸ hother g (Fintype.mem_piFinset.mpr hgA) fun hEq ↦
      ht_ne ((funext hgt : σ i₀ ∘ g = t).symm.trans (hEq ▸ rfl))
  have hbound := hTuran n (fun _ ↦ Fin n) (fun _ ↦ Fintype.card_fin n) Y hfree
  simp only [Nat.cast_ofNat] at hbound
  have hexp : (1 : ℝ) / (∏ _i : Fin (r - 1), (2 : ℝ)) = (2 : ℝ) ^ (1 - (r : ℝ)) := by
    simp only [prod_const, card_univ, Fintype.card_fin, one_div]
    rw [← Real.rpow_natCast (2 : ℝ) (r - 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; rw [Nat.cast_sub hr, Nat.cast_one]; ring
  rw [hY_card, hexp] at hbound; linarith

private lemma not_isBigO_rpow_of_lt {r : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - δ)) := by
  intro hO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO; obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (max C 0))
  let n := max (max N M) 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := hN n (le_trans (le_max_left N M) (le_max_left _ 1))
  have h2 := hM n (le_trans (le_max_right N M) (le_max_left _ 1))
  rw [Real.norm_of_nonneg (pow_nonneg hn_pos.le r),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h1
  rw [show (n : ℝ) ^ r = (n : ℝ) ^ δ * (n : ℝ) ^ ((r : ℝ) - δ) by
    rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]] at h1
  have hle := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hn_pos _)
  linarith [le_max_left C 0]

private lemma pow_isBigO_of_div_pow_le {r : ℕ} (hr : 1 ≤ r) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, (n / r) ^ r ≤ f n) :
    (fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n : ℕ ↦ (f n : ℝ) := by
  refine IsBigO.of_bound ((2 * (r : ℝ)) ^ r) (eventually_atTop.mpr ⟨r, fun n hn ↦ ?_⟩)
  have hdiv : 1 ≤ n / r := Nat.div_pos hn hr
  have hn_le : n ≤ 2 * r * (n / r) := by
    have := Nat.lt_mul_div_succ n (by omega : 0 < r); nlinarith
  have hn_real : (n : ℝ) ≤ (2 * (r : ℝ)) * ((n / r : ℕ) : ℝ) := by exact_mod_cast hn_le
  have hpow_le : (n : ℝ) ^ r ≤ (2 * (r : ℝ)) ^ r * (((n / r : ℕ) : ℝ) ^ r) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn_real r
  have hf_real : (((n / r : ℕ) : ℝ) ^ r) ≤ (f n : ℝ) := by exact_mod_cast hf n
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) r),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hf_real (by positivity))

/-- Carbonnel's maximum-size dichotomy for CSP chain length `\mathrm{CL}(R, n)`. -/
theorem clCSP_dichotomy_carbonnel {R : Set (Fin r → D)} (hr : 1 ≤ r) :
    (((fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n ↦ (clCSP R n : ℝ)) ↔ HasTwoCubeCopy R) ∧
      (¬ HasTwoCubeCopy R →
        (fun n : ℕ ↦ (clCSP R n : ℝ)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ)))) := by
  have hupper : ¬ HasTwoCubeCopy R →
      (fun n : ℕ ↦ (clCSP R n : ℝ)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) := fun hnot ↦ by
    obtain ⟨C, _, hle⟩ := clCSP_le_of_not_hasTwoCubeCopy hr hnot
    refine IsBigO.of_bound (C + 1) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hδ_le : (2 : ℝ) ^ (1 - (r : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ))) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    linarith [hle n]
  refine ⟨⟨fun hO ↦ by_contra fun hnot ↦
      not_isBigO_rpow_of_lt (r := r) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
        (hO.trans (hupper hnot)),
    fun hcube ↦ pow_isBigO_of_div_pow_le hr fun n ↦
      (div_pow_le_nrdCSP_of_hasTwoCubeCopy hr hcube n).trans (nrdCSP_le_clCSP R n)⟩, hupper⟩

/-- Carbonnel's maximum-size dichotomy for CSP non-redundancy `\mathrm{NRD}(R, n)`. -/
theorem nrdCSP_dichotomy_carbonnel {R : Set (Fin r → D)} (hr : 1 ≤ r) :
    (((fun n : ℕ ↦ (n : ℝ) ^ r) =O[atTop] fun n ↦ (nrdCSP R n : ℝ)) ↔ HasTwoCubeCopy R) ∧
      (¬ HasTwoCubeCopy R →
        (fun n : ℕ ↦ (nrdCSP R n : ℝ)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - (2 : ℝ) ^ (1 - (r : ℝ)))) := by
  have hnrd_O_cl : (fun n : ℕ ↦ (nrdCSP R n : ℝ)) =O[atTop] fun n ↦ (clCSP R n : ℝ) :=
    IsBigO.of_bound 1 (eventually_atTop.mpr ⟨0, fun n _ ↦ by
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast nrdCSP_le_clCSP R n⟩)
  exact ⟨⟨fun hO ↦ ((clCSP_dichotomy_carbonnel hr).1).mp (hO.trans hnrd_O_cl),
      fun hcube ↦ pow_isBigO_of_div_pow_le hr (div_pow_le_nrdCSP_of_hasTwoCubeCopy hr hcube)⟩,
    fun hnot ↦ hnrd_O_cl.trans ((clCSP_dichotomy_carbonnel hr).2 hnot)⟩

end Carbonnel

/-! ### Section 3: Mal'tsev Predicates and Bulatov–Dalmau Signatures -/

section Maltsev
variable {r : ℕ} {D G : Type*}

/-- A ternary operation `φ : D³ → D` is a Mal'tsev operation if `φ x y y = x` and `φ y y x = x`. -/
@[expose] def IsMaltsevOp (φ : D → D → D → D) : Prop := ∀ x y : D, φ x y y = x ∧ φ y y x = x
theorem isMaltsevOp_def (φ : D → D → D → D) :
    IsMaltsevOp φ = (∀ x y : D, φ x y y = x ∧ φ y y x = x) := rfl

/-- Predicate `R ⊆ D^r` is a Mal'tsev predicate with respect to `φ` if `φ` is a Mal'tsev operation
preserving `R` coordinatewise. -/
@[expose] def IsMaltsevPred (φ : D → D → D → D) (R : Set (Fin r → D)) : Prop :=
  IsMaltsevOp φ ∧ ∀ a b c : Fin r → D, a ∈ R → b ∈ R → c ∈ R → (fun i ↦ φ (a i) (b i) (c i)) ∈ R
theorem isMaltsevPred_def (φ : D → D → D → D) (R : Set (Fin r → D)) :
    IsMaltsevPred φ R = (IsMaltsevOp φ ∧
      ∀ a b c : Fin r → D, a ∈ R → b ∈ R → c ∈ R → (fun i ↦ φ (a i) (b i) (c i)) ∈ R) := rfl

/-- Canonical Mal'tsev operation `(x, y, z) ↦ x * y⁻¹ * z` on any group `G`. -/
@[expose] def groupMaltsevOp (G : Type*) [Group G] (x y z : G) : G := x * y⁻¹ * z
theorem groupMaltsevOp_def [Group G] (x y z : G) : groupMaltsevOp G x y z = x * y⁻¹ * z := rfl
/-- `groupMaltsevOp G` satisfies the Mal'tsev identities on every group `G`. -/
theorem isMaltsevOp_groupMaltsevOp (G : Type*) [Group G] : IsMaltsevOp (groupMaltsevOp G) :=
  fun _ _ ↦ ⟨by simp [groupMaltsevOp], by simp [groupMaltsevOp]⟩
/-- Every subgroup `H ≤ G^r` is a Mal'tsev predicate for `groupMaltsevOp G`. -/
theorem isMaltsevPred_subgroup [Group G] (H : Subgroup (Fin r → G)) :
    IsMaltsevPred (groupMaltsevOp G) (H : Set (Fin r → G)) :=
  ⟨isMaltsevOp_groupMaltsevOp G, fun _ _ _ ha hb hc ↦ H.mul_mem (H.mul_mem ha (H.inv_mem hb)) hc⟩
/-- Every left coset `g · H ⊆ G^r` is a Mal'tsev predicate for `groupMaltsevOp G`. -/
theorem isMaltsevPred_leftCoset [Group G] (g : Fin r → G) (H : Subgroup (Fin r → G)) :
    IsMaltsevPred (groupMaltsevOp G) ((fun h ↦ g * h) '' (H : Set (Fin r → G))) := by
  refine ⟨isMaltsevOp_groupMaltsevOp G, ?_⟩
  rintro _ _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩ ⟨h₃, hh₃, rfl⟩
  exact ⟨h₁ * h₂⁻¹ * h₃, H.mul_mem (H.mul_mem hh₁ (H.inv_mem hh₂)) hh₃,
    funext fun _ ↦ by simp [groupMaltsevOp, mul_assoc]⟩

/-- Bulatov–Dalmau signature of a subset `S ⊆ D^n`: triples `(i, a, b)` with `a ≠ b` witnessed by
tuples `u, v ∈ S` agreeing on all coordinates `< i` and taking values `a, b` at coordinate `i`. -/
noncomputable def maltsevSig {n : ℕ} [Fintype D] (S : Finset (Fin n → D)) :
    Finset (Fin n × D × D) := by
  classical
  exact Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2 ∧
    ∃ u ∈ S, ∃ v ∈ S, (∀ j : Fin n, j < p.1 → u j = v j) ∧ u p.1 = p.2.1 ∧ v p.1 = p.2.2
theorem maltsevSig_def {n : ℕ} [Fintype D] (S : Finset (Fin n → D))
    [DecidablePred fun p : Fin n × D × D ↦ p.2.1 ≠ p.2.2 ∧
      ∃ u ∈ S, ∃ v ∈ S, (∀ j : Fin n, j < p.1 → u j = v j) ∧ u p.1 = p.2.1 ∧ v p.1 = p.2.2] :
    maltsevSig S = Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2 ∧
      ∃ u ∈ S, ∃ v ∈ S, (∀ j : Fin n, j < p.1 → u j = v j) ∧ u p.1 = p.2.1 ∧ v p.1 = p.2.2 := by
  unfold maltsevSig; ext p; simp
@[simp, grind =] theorem mem_maltsevSig {n : ℕ} [Fintype D] {S : Finset (Fin n → D)}
    {p : Fin n × D × D} :
    p ∈ maltsevSig S ↔ p.2.1 ≠ p.2.2 ∧ ∃ u ∈ S, ∃ v ∈ S,
      (∀ j : Fin n, j < p.1 → u j = v j) ∧ u p.1 = p.2.1 ∧ v p.1 = p.2.2 := by
  classical rw [maltsevSig_def]; simp
/-- Bulatov–Dalmau signatures are monotone under inclusion. -/
theorem maltsevSig_mono {n : ℕ} [Fintype D] {S₁ S₂ : Finset (Fin n → D)} (h : S₁ ⊆ S₂) :
    maltsevSig S₁ ⊆ maltsevSig S₂ := fun _ hp ↦
  let ⟨hne, u, hu, v, hv, hag, hua, hvb⟩ := mem_maltsevSig.mp hp
  mem_maltsevSig.mpr ⟨hne, u, h hu, v, h hv, hag, hua, hvb⟩

/-- Cardinality bound `#(maltsevSig S) ≤ |D| * (|D| - 1) * n`. -/
theorem card_maltsevSig_le {n : ℕ} [Fintype D] (S : Finset (Fin n → D)) :
    #(maltsevSig S) ≤ Fintype.card D * (Fintype.card D - 1) * n := by
  classical
  have hsub : maltsevSig S ⊆
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset D).offDiag := fun p hp ↦
    mem_product.mpr ⟨mem_univ p.1, mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
      (mem_maltsevSig.mp hp).1⟩⟩
  have hle := card_le_card hsub
  rw [card_product, card_univ, Fintype.card_fin, offDiag_card, card_univ] at hle
  have hmul : Fintype.card D * Fintype.card D - Fintype.card D =
      Fintype.card D * (Fintype.card D - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rwa [hmul, mul_comm] at hle

/-- Bulatov–Dalmau signature lemma: a nonempty Mal'tsev-closed subset `S₁ ⊆ S₂` having the same
signature as `S₂` must equal `S₂`. -/
theorem eq_of_subset_of_maltsevSig_eq {n : ℕ} [Fintype D] {φ : D → D → D → D}
    (hφ : IsMaltsevOp φ) {S₁ S₂ : Finset (Fin n → D)}
    (hclosed : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, (fun i ↦ φ (a i) (b i) (c i)) ∈ S₁)
    (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty) (hsig : maltsevSig S₁ = maltsevSig S₂) :
    S₁ = S₂ := by
  refine Subset.antisymm hsub fun w hw ↦ ?_; obtain ⟨u₀, hu₀⟩ := hne
  have hstep : ∀ k : ℕ, k ≤ n → ∃ u ∈ S₁, ∀ j : Fin n, j.1 < k → u j = w j := fun k hk ↦ by
    induction k with
    | zero => exact ⟨u₀, hu₀, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨u, huS₁, hu_ag⟩ := ih (Nat.le_of_succ_le hk); let idx : Fin n := ⟨k, hk⟩
      by_cases hEq : u idx = w idx
      · refine ⟨u, huS₁, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hu_ag j hlt
        · exact (Fin.ext heq : j = idx) ▸ hEq
      · have hp2 : (idx, u idx, w idx) ∈ maltsevSig S₂ :=
          mem_maltsevSig.mpr ⟨hEq, u, hsub huS₁, w, hw, fun j hj ↦ hu_ag j hj, rfl, rfl⟩
        rw [← hsig] at hp2
        obtain ⟨-, p, hpS₁, q, hqS₁, hpq, hp_idx, hq_idx⟩ := mem_maltsevSig.mp hp2
        dsimp only at hpq hp_idx hq_idx
        refine ⟨fun j ↦ φ (u j) (p j) (q j), hclosed u huS₁ p hpS₁ q hqS₁, fun j hj ↦ ?_⟩
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [hpq j (Fin.mk_lt_mk.mpr hlt), (hφ (u j) (q j)).1, hu_ag j hlt]
        · rw [show j = idx from Fin.ext heq, hp_idx, (hφ (q idx) (u idx)).2, hq_idx]
  obtain ⟨u, huS₁, hu_all⟩ := hstep n le_rfl
  exact (funext fun j ↦ hu_all j j.2) ▸ huS₁

/-- Linear upper bound on CSP chain length for every Mal'tsev predicate on a finite domain `D`. -/
theorem clCSP_le_of_isMaltsevPred [Fintype D] {φ : D → D → D → D} {R : Set (Fin r → D)}
    (hR : IsMaltsevPred φ R) (n : ℕ) :
    clCSP R n ≤ Fintype.card D * (Fintype.card D - 1) * n + 2 := by
  classical
  refine clCSP_le_iff.mpr fun ℓ Ψ hch ↦ ?_
  by_cases hℓ : ℓ ≤ 2
  · omega
  · let S : Fin ℓ → Finset (Fin n → D) := fun t ↦ (satCSP R (Ψ t)).toFinset
    have hS_closed : ∀ (t : Fin ℓ), ∀ a ∈ S t, ∀ b ∈ S t, ∀ c ∈ S t,
        (fun i ↦ φ (a i) (b i) (c i)) ∈ S t := fun t a ha b hb c hc ↦ by
      simp only [S, Set.mem_toFinset, mem_satCSP] at ha hb hc ⊢
      exact fun y hy ↦ hR.2 (a ∘ y) (b ∘ y) (c ∘ y) (ha y hy) (hb y hy) (hc y hy)
    let f : Fin (ℓ - 1) → ℕ := fun k ↦ #(maltsevSig (S ⟨k.1 + 1, by omega⟩))
    have hf_strict : StrictMono f := fun k₁ k₂ hk ↦ by
      have hss := hch ⟨k₁.1 + 1, by omega⟩ ⟨k₂.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hsub : S ⟨k₁.1 + 1, by omega⟩ ⊆ S ⟨k₂.1 + 1, by omega⟩ := fun _ hσ ↦
        Set.mem_toFinset.mpr (hss.subset (Set.mem_toFinset.mp hσ))
      have hne_eq : S ⟨k₁.1 + 1, by omega⟩ ≠ S ⟨k₂.1 + 1, by omega⟩ := fun hEq ↦
        hss.ne (Set.ext fun σ ↦ by simpa [S, Set.mem_toFinset] using Finset.ext_iff.mp hEq σ)
      have hne1 : (S ⟨k₁.1 + 1, by omega⟩).Nonempty :=
        let ⟨σ, hσ, _⟩ := Set.exists_of_ssubset
          (hch ⟨0, by omega⟩ ⟨k₁.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
        ⟨σ, Set.mem_toFinset.mpr hσ⟩
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨maltsevSig_mono hsub, fun hEq ↦
        hne_eq (eq_of_subset_of_maltsevSig_eq hR.1 (hS_closed _) hsub hne1 hEq)⟩)
    have hf_ge : ∀ m (hm : m < ℓ - 1), m ≤ f ⟨m, hm⟩ := fun m hm ↦ by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have := hf_strict (a := ⟨m, by omega⟩) (b := ⟨m + 1, hm⟩) (Fin.mk_lt_mk.mpr (by omega))
        have := ih (by omega); omega
    have hlast := hf_ge (ℓ - 2) (by omega)
    have hmax := card_maltsevSig_le (S ⟨(ℓ - 2) + 1, by omega⟩)
    dsimp only [f] at hlast; omega

/-- Linear upper bound on CSP non-redundancy for every Mal'tsev predicate on a finite domain `D`. -/
theorem nrdCSP_le_of_isMaltsevPred [Fintype D] {φ : D → D → D → D} {R : Set (Fin r → D)}
    (hR : IsMaltsevPred φ R) (n : ℕ) :
    nrdCSP R n ≤ Fintype.card D * (Fintype.card D - 1) * n + 1 := by
  have := nrdCSP_add_one_le_clCSP R n; have := clCSP_le_of_isMaltsevPred hR n; omega

/-- Asymptotic linear bound `\mathrm{CL}(R, n) = O_D(n)` for Mal'tsev predicates. -/
theorem clCSP_maltsev_isBigO [Finite D] {φ : D → D → D → D} {R : Set (Fin r → D)}
    (hR : IsMaltsevPred φ R) :
    (fun n : ℕ ↦ (clCSP R n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  cases nonempty_fintype D
  refine IsBigO.of_bound ((Fintype.card D * (Fintype.card D - 1) + 2 : ℕ) : ℝ)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have := clCSP_le_of_isMaltsevPred hR n
  exact_mod_cast (by nlinarith : clCSP R n ≤ (Fintype.card D * (Fintype.card D - 1) + 2) * n)

/-- Asymptotic linear bound `\mathrm{NRD}(R, n) = O_D(n)` for Mal'tsev predicates. -/
theorem nrdCSP_maltsev_isBigO [Finite D] {φ : D → D → D → D} {R : Set (Fin r → D)}
    (hR : IsMaltsevPred φ R) :
    (fun n : ℕ ↦ (nrdCSP R n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  cases nonempty_fintype D
  refine IsBigO.of_bound ((Fintype.card D * (Fintype.card D - 1) + 1 : ℕ) : ℝ)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have := nrdCSP_le_of_isMaltsevPred hR n
  exact_mod_cast (by nlinarith : nrdCSP R n ≤ (Fintype.card D * (Fintype.card D - 1) + 1) * n)

end Maltsev

/-! ### Section 4: Gadget Reductions and Non-Surjective Projection Counterexample -/

section ForestHelper

private def edgeAdj {V : Type*} (E : Finset (V × V)) (u v : V) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E
private def edgeReach {V : Type*} (E : Finset (V × V)) : V → V → Prop := Relation.EqvGen (edgeAdj E)

private lemma edgeReach_mono {V : Type*} {E₁ E₂ : Finset (V × V)} (h : E₁ ⊆ E₂) {u v : V}
    (hr : edgeReach E₁ u v) : edgeReach E₂ u v :=
  hr.rec (fun x y hxy ↦ Relation.EqvGen.rel x y (hxy.imp (fun hx ↦ h hx) (fun hy ↦ h hy)))
    Relation.EqvGen.refl (fun _ _ _ ih ↦ Relation.EqvGen.symm _ _ ih)
    (fun _ _ _ _ _ ih₁ ih₂ ↦ Relation.EqvGen.trans _ _ _ ih₁ ih₂)

private def edgeReachSetoid {V : Type*} (E : Finset (V × V)) : Setoid V :=
  ⟨edgeReach E, Relation.EqvGen.is_equivalence _⟩

private lemma card_add_one_le_of_surj_not_inj {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Fintype.card β + 1 ≤ Fintype.card α := by
  classical
  have ⟨a₁, a₂, hfa, hne⟩ : ∃ a₁ a₂ : α, f a₁ = f a₂ ∧ a₁ ≠ a₂ := by
    by_contra hall; push Not at hall; exact hninj fun a₁ a₂ h ↦ hall a₁ a₂ h
  have hsub : (Finset.univ : Finset β) ⊆ (Finset.univ.erase a₁).image f := fun b _ ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    by_cases ha : a = a₁
    · subst ha; exact mem_image.mpr ⟨a₂, mem_erase.mpr ⟨hne.symm, mem_univ a₂⟩, hfa.symm⟩
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, rfl⟩
  have hle := (card_le_card hsub).trans card_image_le
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₁⟩
  rw [card_erase_of_mem (mem_univ a₁), card_univ, card_univ] at hle; omega

private lemma bridge_edge_card_add_comp_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hbridge : ∀ e ∈ E, ¬ edgeReach (E.erase e) e.1 e.2) :
    ∀ [Fintype (Quotient (edgeReachSetoid E))],
      #E + Fintype.card (Quotient (edgeReachSetoid E)) ≤ Fintype.card V := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro _
    have hbij : Function.Bijective (Quotient.mk (edgeReachSetoid (∅ : Finset (V × V)))) := by
      refine ⟨fun x y hxy ↦ ?_, Quotient.exists_rep⟩
      have hrel : edgeReach (∅ : Finset (V × V)) x y := Quotient.exact hxy
      exact hrel.rec (fun _ _ h ↦ by simp [edgeAdj] at h) (fun _ ↦ rfl)
        (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    rw [card_empty, zero_add, Fintype.card_of_bijective hbij]
  | @insert e E' he ih =>
    intro _
    have hih := ih fun e' he' hreach ↦ hbridge e' (mem_insert_of_mem he')
      (edgeReach_mono (fun _ hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_insert_of_mem (mem_erase.mp hx).2⟩) hreach)
    let q : Quotient (edgeReachSetoid E') → Quotient (edgeReachSetoid (insert e E')) :=
      Quotient.map id fun _ _ hr ↦ edgeReach_mono (subset_insert e E') hr
    have hsurj : Function.Surjective q := fun y ↦
      let ⟨v, hv⟩ := Quotient.exists_rep y; ⟨Quotient.mk _ v, hv⟩
    have hninj : ¬ Function.Injective q := fun hinj ↦ hbridge e (mem_insert_self e E')
      ((erase_insert he).symm ▸ Quotient.exact (hinj (Quotient.sound
        (s := edgeReachSetoid (insert e E'))
        (Relation.EqvGen.rel e.1 e.2 (Or.inl (mem_insert_self e E'))))))
    have hdrop := card_add_one_le_of_surj_not_inj hsurj hninj
    rw [card_insert_of_notMem he]; omega

private lemma card_le_sub_one_of_bridge_edges {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hbridge : ∀ e ∈ E, ¬ edgeReach (E.erase e) e.1 e.2) :
    #E ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · have : IsEmpty (V × V) := ⟨fun p ↦ hE.false p.1⟩
    rw [Finset.eq_empty_of_isEmpty E, card_empty]; exact Nat.zero_le _
  · have hcomp : 1 ≤ Fintype.card (Quotient (edgeReachSetoid E)) :=
      Fintype.card_pos_iff.mpr ⟨Quotient.mk (edgeReachSetoid E) v₀⟩
    have hle := bridge_edge_card_add_comp_le E hbridge; omega

private lemma exists_incident_of_edgeReach_ne {V : Type*} {E : Finset (V × V)} {u v : V}
    (hr : edgeReach E u v) (hne : u ≠ v) :
    (∃ w, edgeAdj E u w) ∧ (∃ w, edgeAdj E v w) := by
  induction hr with
  | rel x y hxy => exact ⟨⟨y, hxy⟩, ⟨x, hxy.symm⟩⟩
  | refl _ => exact absurd rfl hne
  | symm _ _ _ ih => exact (ih hne.symm).symm
  | trans x y z _ _ ih1 ih2 =>
    by_cases hxy : x = y
    · subst hxy; exact ih2 hne
    · by_cases hyz : y = z
      · subst hyz; exact ih1 hne
      · exact ⟨(ih1 hxy).1, (ih2 hyz).2⟩

private lemma edgeReach_preserve {V α : Type*} {E : Finset (V × V)} (f : V → α)
    (hstep : ∀ e ∈ E, f e.1 = f e.2) {u v : V} (hr : edgeReach E u v) : f u = f v :=
  hr.rec (fun x y hxy ↦ hxy.elim (fun h ↦ hstep (x, y) h) (fun h ↦ (hstep (y, x) h).symm))
    (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

end ForestHelper

section GadgetReductions
variable {r s : ℕ} {D E : Type*}

/-- Gadget reduction (minor): contravariant coordinate substitution `R = {b | b ∘ τ ∈ P}` never
increases non-redundancy. -/
theorem nrdCSP_minor_le (P : Set (Fin r → D)) (τ : Fin r → Fin s) (n : ℕ) :
    nrdCSP {b : Fin s → D | b ∘ τ ∈ P} n ≤ nrdCSP P n := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let Φ : Finset (Fin r → Fin n) := Ψ.image fun y ↦ y ∘ τ
  have hinj : Set.InjOn (fun y : Fin s → Fin n ↦ y ∘ τ) (Ψ : Set (Fin s → Fin n)) :=
    fun y₁ hy₁ y₂ hy₂ hEq ↦ by
      dsimp only at hEq; by_contra hne
      obtain ⟨σ, hnot, hall⟩ := hnr y₁ hy₁
      have hsat : (σ ∘ y₂) ∘ τ ∈ P := hall y₂ hy₂ (Ne.symm hne)
      have hcomp : (σ ∘ y₁) ∘ τ = (σ ∘ y₂) ∘ τ := by
        rw [Function.comp_assoc, hEq, ← Function.comp_assoc]
      exact hnot (show (σ ∘ y₁) ∘ τ ∈ P from hcomp.symm ▸ hsat)
  have hΦ_nr : IsNonRedundantCSP P Φ := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hnot, hall⟩ := hnr y hy
    refine ⟨σ, by simpa [Function.comp_def] using hnot, fun z' hz' hne ↦ ?_⟩
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    simpa [Function.comp_def] using hall y' hy' (fun hEq ↦ hne (hEq ▸ rfl))
  rw [← card_image_of_injOn hinj]; exact le_nrdCSP_iff.mpr ⟨Φ, hΦ_nr, le_rfl⟩

/-- Gadget reduction (conjunction):
`\mathrm{NRD}(P ∩ Q, n) ≤ \mathrm{NRD}(P, n) + \mathrm{NRD}(Q, n)`. -/
theorem nrdCSP_inter_le (P Q : Set (Fin r → D)) (n : ℕ) :
    nrdCSP (P ∩ Q) n ≤ nrdCSP P n + nrdCSP Q n := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let ΨP : Finset (Fin r → Fin n) := Ψ.filter fun y ↦
    ∃ σ : Fin n → D, (σ ∘ y) ∉ P ∧ ∀ y' ∈ Ψ, y' ≠ y → (σ ∘ y') ∈ P ∩ Q
  have hP_nr : IsNonRedundantCSP P ΨP := fun y hy ↦ by
    obtain ⟨-, σ, hnotP, hall⟩ := mem_filter.mp hy
    exact ⟨σ, hnotP, fun y' hy' hne ↦ (hall y' (mem_of_mem_filter y' hy') hne).1⟩
  have hQ_nr : IsNonRedundantCSP Q (Ψ \ ΨP) := fun y hy ↦ by
    obtain ⟨hyΨ, hyNot⟩ := mem_sdiff.mp hy; obtain ⟨σ, hnotPQ, hall⟩ := hnr y hyΨ
    have hnotQ : (σ ∘ y) ∉ Q := fun hQ ↦
      hyNot (mem_filter.mpr ⟨hyΨ, σ, fun hP ↦ hnotPQ ⟨hP, hQ⟩, hall⟩)
    exact ⟨σ, hnotQ, fun y' hy' hne ↦ (hall y' (mem_sdiff.mp hy').1 hne).2⟩
  rw [(card_sdiff_add_card_eq_card (filter_subset _ Ψ : ΨP ⊆ Ψ)).symm, add_comm]
  exact Nat.add_le_add (le_nrdCSP_iff.mpr ⟨ΨP, hP_nr, le_rfl⟩)
    (le_nrdCSP_iff.mpr ⟨Ψ \ ΨP, hQ_nr, le_rfl⟩)

/-- Bijective coordinate reindexing preserves `\mathrm{NRD}` exactly. -/
theorem nrdCSP_proj_bijective_eq (P : Set (Fin r → D)) {π : Fin s → Fin r}
    (hπ : Function.Bijective π) (n : ℕ) :
    nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n = nrdCSP P n := by
  let e : Fin s ≃ Fin r := Equiv.ofBijective π hπ
  have hR : {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} = {b : Fin s → D | b ∘ e.symm ∈ P} := by
    ext b; constructor
    · rintro ⟨a, ha, rfl⟩
      have hcomp : (a ∘ π) ∘ e.symm = a := funext fun k ↦ congr_arg a (e.apply_symm_apply k)
      change (a ∘ π) ∘ e.symm ∈ P; rwa [hcomp]
    · intro hb; exact ⟨b ∘ e.symm, hb, funext fun i ↦ (congr_arg b (e.symm_apply_apply i)).symm⟩
  have hP : P = {a : Fin r → D | a ∘ e ∈ {b : Fin s → D | b ∘ e.symm ∈ P}} := by
    ext a; have hcomp : (a ∘ e) ∘ e.symm = a := funext fun k ↦ congr_arg a (e.apply_symm_apply k)
    change a ∈ P ↔ (a ∘ e) ∘ e.symm ∈ P; rw [hcomp]
  rw [hR]; refine le_antisymm (nrdCSP_minor_le P e.symm n) ?_
  conv_lhs => rw [hP]
  exact nrdCSP_minor_le _ e n

private lemma nrdCSP_eqPred_le (π : Fin s → Fin r) (n : ℕ) :
    nrdCSP {b : Fin s → D | ∀ i j : Fin s, π i = π j → b i = b j} n ≤ n - 1 := by
  classical
  let Qeq : Set (Fin s → D) := {b | ∀ i j : Fin s, π i = π j → b i = b j}
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  have hex : ∀ y : Ψ, ∃ (σ : Fin n → D) (i j : Fin s),
      π i = π j ∧ σ (y.1 i) ≠ σ (y.1 j) ∧ ∀ y' ∈ Ψ, y' ≠ y.1 → (σ ∘ y') ∈ Qeq := fun y ↦ by
    obtain ⟨σ, hnot, hall⟩ := hnr y.1 y.2
    change ¬ (∀ i j : Fin s, π i = π j → σ (y.1 i) = σ (y.1 j)) at hnot
    push Not at hnot; obtain ⟨i, j, hij, hne⟩ := hnot; exact ⟨σ, i, j, hij, hne, hall⟩
  choose σ idx₁ idx₂ hπ_eq hσ_ne hσ_all using hex
  let edgeOf : Ψ → Fin n × Fin n := fun y ↦ (y.1 (idx₁ y), y.1 (idx₂ y))
  have hinj : Function.Injective edgeOf := fun y₁ y₂ hEq ↦ by
    by_contra hne
    have hsat := hσ_all y₁ y₂.1 y₂.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne)) (idx₁ y₂) (idx₂ y₂)
      (hπ_eq y₂)
    have he1 : y₁.1 (idx₁ y₁) = y₂.1 (idx₁ y₂) := congr_arg Prod.fst hEq
    have he2 : y₁.1 (idx₂ y₁) = y₂.1 (idx₂ y₂) := congr_arg Prod.snd hEq
    exact hσ_ne y₁ (by simpa [Function.comp_def, he1, he2] using hsat)
  let E : Finset (Fin n × Fin n) := Finset.univ.image edgeOf
  have hE_card : #E = #Ψ := by rw [card_image_of_injective _ hinj]; simp
  have hbridge : ∀ e ∈ E, ¬ edgeReach (E.erase e) e.1 e.2 := fun e he hreach ↦ by
    obtain ⟨y, -, rfl⟩ := mem_image.mp he
    refine hσ_ne y (edgeReach_preserve (σ y) (fun e' he' ↦ ?_) hreach)
    obtain ⟨hne', he'E⟩ := mem_erase.mp he'; obtain ⟨y', -, rfl⟩ := mem_image.mp he'E
    exact hσ_all y y'.1 y'.2 (Subtype.coe_ne_coe.mpr fun hEq ↦ hne' (hEq ▸ rfl))
      (idx₁ y') (idx₂ y') (hπ_eq y')
  simpa [hE_card] using card_le_sub_one_of_bridge_edges E hbridge

/-- Gadget reduction (surjective projection): for surjective `π : Fin s → Fin r`, the direct-image
projection `R = {a ∘ π | a ∈ P}` satisfies `\mathrm{NRD}(R, n) ≤ \mathrm{NRD}(P, n) + (n - 1)`. -/
theorem nrdCSP_proj_surjective_le (P : Set (Fin r → D)) {π : Fin s → Fin r}
    (hπ : Function.Surjective π) (n : ℕ) :
    nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n ≤ nrdCSP P n + (n - 1) := by
  choose π_inv hπ_inv using hπ
  have hEq : {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} =
      {b : Fin s → D | b ∘ π_inv ∈ P} ∩
        {b : Fin s → D | ∀ i j : Fin s, π i = π j → b i = b j} := by
    ext b; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, fun i j hij ↦ by simp [hij]⟩
      have hcomp : (a ∘ π) ∘ π_inv = a := funext fun k ↦ congr_arg a (hπ_inv k)
      change (a ∘ π) ∘ π_inv ∈ P; rwa [hcomp]
    · rintro ⟨hbP, hbeq⟩
      exact ⟨b ∘ π_inv, hbP, funext fun i ↦ (hbeq (π_inv (π i)) i (hπ_inv (π i))).symm⟩
  rw [hEq]
  exact (nrdCSP_inter_le _ _ n).trans (Nat.add_le_add (nrdCSP_minor_le P π_inv n)
    (nrdCSP_eqPred_le π n))

private lemma exists_adjacent_diff_of_nonempty_ne_univ {P : Set (Fin r → D)}
    (hne : P.Nonempty) (hnu : P ≠ Set.univ) :
    ∃ (u v : Fin r → D) (k : Fin r), u ∈ P ∧ v ∉ P ∧ ∀ j : Fin r, j ≠ k → u j = v j := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ P := by
    by_contra hall; push Not at hall; exact hnu (Set.eq_univ_of_forall hall)
  let hyb : ℕ → Fin r → D := fun m i ↦ if i.1 < m then b i else a i
  have h0 : hyb 0 ∈ P := by simpa [hyb] using ha
  have hr : hyb r ∉ P := (funext fun i ↦ by simp [hyb, i.2] : hyb r = b) ▸ hb
  have hex : ∃ m < r, hyb m ∈ P ∧ hyb (m + 1) ∉ P := by
    by_contra hall; push Not at hall
    have hind : ∀ m ≤ r, hyb m ∈ P := fun m hm ↦ by
      induction m with | zero => exact h0 | succ m ih => exact hall m hm (ih (Nat.le_of_succ_le hm))
    exact hr (hind r le_rfl)
  obtain ⟨m, hmr, hmP, hm1⟩ := hex
  refine ⟨hyb m, hyb (m + 1), ⟨m, hmr⟩, hmP, hm1, fun j hne ↦ ?_⟩
  have hne' : j.1 ≠ m := fun h ↦ hne (Fin.ext h)
  simp only [hyb]
  by_cases hj : j.1 < m
  · simp [hj, Nat.lt_succ_of_lt hj]
  · simp [hj, show ¬ j.1 < m + 1 by omega]

private lemma sub_le_nrdCSP_of_nonempty_ne_univ {P : Set (Fin r → D)}
    (hne : P.Nonempty) (hnu : P ≠ Set.univ) (n : ℕ) : n - (r - 1) ≤ nrdCSP P n := by
  classical
  obtain ⟨u, v, k, hu, hv, huv⟩ := exists_adjacent_diff_of_nonempty_ne_univ hne hnu
  by_cases hnr : n < r
  · exact (show n - (r - 1) = 0 by omega) ▸ Nat.zero_le _
  · push Not at hnr
    let fixIdx : ∀ j : Fin r, j ≠ k → Fin (r - 1) := fun j hjk ↦
      if hj : j < k then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
        have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); have : ¬ j.1 < k.1 := hj; omega⟩
    let clause : Fin (n - (r - 1)) → Fin r → Fin n := fun x j ↦
      if hjk : j = k then ⟨(r - 1) + x.1, by omega⟩ else ⟨(fixIdx j hjk).1, by omega⟩
    have hcl_inj : Function.Injective clause := fun _ _ hEq ↦ Fin.ext (by
      have hk := congr_arg Fin.val (congr_fun hEq k); simp only [clause, ↓reduceDIte] at hk; omega)
    let Ψ : Finset (Fin r → Fin n) := Finset.univ.image clause
    have hΨ_card : #Ψ = n - (r - 1) := by rw [card_image_of_injective _ hcl_inj]; simp
    have hΨ_nr : IsNonRedundantCSP P Ψ := fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      let σ : Fin n → D := fun z ↦
        if hz : z.1 < r - 1 then
          if hz' : z.1 < k.1 then u ⟨z.1, by omega⟩ else u ⟨z.1 + 1, by omega⟩
        else if z = ⟨(r - 1) + x.1, by omega⟩ then v k else u k
      have hσ_fix : ∀ (j : Fin r) (hjk : j ≠ k),
          σ ⟨(fixIdx j hjk).1, by omega⟩ = u j := fun j hjk ↦ by
        simp only [σ, (fixIdx j hjk).2, ↓reduceDIte]
        by_cases hjk' : j < k
        · have hlt' : j.1 < k.1 := hjk'; simp [fixIdx, hjk', hlt']
        · have : k.1 < j.1 := by
            have : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); have : ¬ j.1 < k.1 := hjk'; omega
          simp [fixIdx, hjk', show ¬ j.1 - 1 < k.1 by omega, show j.1 - 1 + 1 = j.1 by omega]
      refine ⟨σ, ?_, fun y' hy' hne' ↦ ?_⟩
      · have hcomp : σ ∘ clause x = v := funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [clause, σ]
          · simp only [Function.comp_apply, clause, hjk, ↓reduceDIte]; rw [hσ_fix j hjk, huv j hjk]
        exact hcomp.symm ▸ hv
      · obtain ⟨x', -, rfl⟩ := mem_image.mp hy'
        have hxne : x' ≠ x := fun hEq ↦ hne' (hEq ▸ rfl)
        have hcomp : σ ∘ clause x' = u := funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk
            have hne_fin : (⟨(r - 1) + x'.1, by omega⟩ : Fin n) ≠ ⟨(r - 1) + x.1, by omega⟩ :=
              fun hEq ↦ hxne (Fin.ext (by have := congr_arg Fin.val hEq; dsimp at this; omega))
            simp [clause, σ, hne_fin]
          · simp only [Function.comp_apply, clause, hjk, ↓reduceDIte]; exact hσ_fix j hjk
        exact hcomp.symm ▸ hu
    exact hΨ_card ▸ le_nrdCSP_iff.mpr ⟨Ψ, hΨ_nr, le_rfl⟩

/-- Asymptotic monotonicity `\mathrm{NRD}(R, n) = O(\mathrm{NRD}(P, n))` for surjective
direct-image projections of any non-trivial predicate `P ≠ Set.univ`. -/
theorem nrdCSP_proj_surjective_isBigO {P : Set (Fin r → D)} (hnu : P ≠ Set.univ)
    {π : Fin s → Fin r} (hπ : Function.Surjective π) :
    (fun n : ℕ ↦ (nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (nrdCSP P n : ℝ) := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [show {b : Fin s → D | ∃ a ∈ (∅ : Set (Fin r → D)), b = a ∘ π} = ∅ by ext; simp, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine Nat.cast_le.mpr (nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_)
    rcases Ψ.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact Nat.zero_le _
    · obtain ⟨σ, _, hall⟩ := hnr y hy
      have hcard1 : #Ψ ≤ 1 := by_contra fun hgt ↦
        let ⟨y', hy', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < #Ψ) y
        Set.notMem_empty _ (hall y' hy' hne')
      have hP1 : 1 ≤ nrdCSP (∅ : Set (Fin r → D)) n :=
        le_nrdCSP_iff.mpr ⟨{fun _ ↦ ⟨0, hn⟩}, fun z hz ↦ (mem_singleton.mp hz) ▸
          ⟨σ, Set.notMem_empty _, fun _ hz' hne' ↦ absurd (mem_singleton.mp hz') hne'⟩, by simp⟩
      omega
  · refine IsBigO.of_bound 3 (eventually_atTop.mpr ⟨2 * r, fun n hn ↦ ?_⟩)
    have hle := nrdCSP_proj_surjective_le P hπ n
    have hlb := sub_le_nrdCSP_of_nonempty_ne_univ hne hnu n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : nrdCSP {b : Fin s → D | ∃ a ∈ P, b = a ∘ π} n ≤ 3 * nrdCSP P n)

/-- Gadget reduction (domain restriction, variable-blowing bound):
`\mathrm{NRD}(R, n) ≤ \mathrm{NRD}(P, r * n)`. -/
theorem nrdCSP_domainRestrict_le_mul (P : Set (Fin r → D)) (f : Fin r → E → D) (n : ℕ) :
    nrdCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P} n ≤ nrdCSP P (r * n) := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let lift : (Fin r → Fin n) → (Fin r → Fin r × Fin n) := fun y i ↦ (i, y i)
  have hlift_inj : Function.Injective lift := fun _ _ hEq ↦ funext fun i ↦
    congr_arg Prod.snd (congr_fun hEq i)
  let Φ : Finset (Fin r → Fin r × Fin n) := Ψ.image lift
  have hΦ_nr : IsNonRedundantCSP P Φ := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hnot, hall⟩ := hnr y hy
    refine ⟨fun p ↦ f p.1 (σ p.2), hnot, fun z' hz' hne ↦ ?_⟩
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'; exact hall y' hy' fun hEq ↦ hne (hEq ▸ rfl)
  have hcard := hΦ_nr.card_le_nrdCSP
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_image_of_injective _ hlift_inj] at hcard; exact hcard

private lemma nrdCSP_mono_vars (P : Set (Fin r → D)) (hr : 1 ≤ r) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    nrdCSP P m₁ ≤ nrdCSP P m₂ := by
  classical
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have : IsEmpty (Fin r → Fin 0) := ⟨fun y ↦ (y ⟨0, hr⟩).elim0⟩
    have h0 : nrdCSP P 0 = 0 := by
      rw [← Nat.le_zero, nrdCSP_le_iff]; intro Ψ _; rw [Finset.eq_empty_of_isEmpty Ψ, card_empty]
    omega
  · refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
    let emb : Fin m₁ → Fin m₂ := Fin.castLE h
    let Φ : Finset (Fin r → Fin m₂) := Ψ.image fun y ↦ emb ∘ y
    have hΦ_card : #Φ = #Ψ := card_image_of_injective Ψ fun _ _ hEq ↦ funext fun i ↦
      Fin.castLE_injective h (congr_fun hEq i)
    have hΦ_nr : IsNonRedundantCSP P Φ := fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hnot, hall⟩ := hnr y hy
      let τ : Fin m₂ → D := fun x ↦ if hx : x.1 < m₁ then σ ⟨x.1, hx⟩ else σ ⟨0, hm₁⟩
      have hτ : ∀ w : Fin r → Fin m₁, τ ∘ (emb ∘ w) = σ ∘ w := fun w ↦
        funext fun i ↦ by simp [τ, emb, (w i).2]
      refine ⟨τ, hτ y ▸ hnot, fun z' hz' hne ↦ ?_⟩
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'; exact hτ y' ▸ hall y' hy' fun hEq ↦ hne (hEq ▸ rfl)
    exact hΦ_card ▸ le_nrdCSP_iff.mpr ⟨Φ, hΦ_nr, le_rfl⟩

/-- Variable-scaling bound for CSP non-redundancy:
`\mathrm{NRD}(P, k * n) ≤ (2 * k * r)^r * \mathrm{NRD}(P, n)` for `1 ≤ r`, `r ≤ n`. -/
theorem nrdCSP_mul_le (P : Set (Fin r → D)) (hr : 1 ≤ r) (k : ℕ) {n : ℕ} (hn : r ≤ n) :
    nrdCSP P (k * n) ≤ (2 * k * r) ^ r * nrdCSP P n := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  set b := n / r; have hb_pos : 1 ≤ b := Nat.div_pos hn hr; set q := 2 * k * r
  have hkn_le : k * n ≤ b * q := by
    have hlt : n < r * (b + 1) := Nat.lt_mul_div_succ n (by omega : 0 < r)
    have h2 : n ≤ 2 * r * b := by nlinarith
    rw [show b * q = k * (2 * r * b) by dsimp [q]; ring]; exact Nat.mul_le_mul_left k h2
  let block : Fin q → Finset (Fin (k * n)) := fun t ↦ Finset.univ.filter fun x ↦ x.1 / b = t.1
  have hblock_card : ∀ t : Fin q, #(block t) ≤ b := fun t ↦ by
    have hinj : Set.InjOn (fun x : Fin (k * n) ↦ (⟨x.1 % b, Nat.mod_lt x.1 hb_pos⟩ : Fin b))
        (block t : Set (Fin (k * n))) := fun x hx y hy hEq ↦ Fin.ext (by
      have hmx : x.1 % b = y.1 % b := congr_arg Fin.val hEq
      rw [← Nat.div_add_mod x.1 b, ← Nat.div_add_mod y.1 b, (mem_filter.mp hx).2,
        (mem_filter.mp hy).2, hmx])
    simpa using card_le_card_of_injOn
      (fun x : Fin (k * n) ↦ (⟨x.1 % b, Nat.mod_lt x.1 hb_pos⟩ : Fin b))
      (fun _ _ ↦ mem_univ _) hinj
  let Ψpart : (Fin r → Fin q) → Finset (Fin r → Fin (k * n)) := fun t ↦
    Ψ.filter fun y ↦ ∀ i : Fin r, y i ∈ block (t i)
  have hcover : Ψ ⊆ Finset.univ.biUnion Ψpart := fun y hy ↦ by
    let t : Fin r → Fin q := fun i ↦
      ⟨(y i).1 / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le (y i).2 hkn_le)⟩
    exact mem_biUnion.mpr ⟨t, mem_univ t,
      mem_filter.mpr ⟨hy, fun _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
  have hpart_le : ∀ t : Fin r → Fin q, #(Ψpart t) ≤ nrdCSP P n := fun t ↦ by
    let U : Finset (Fin (k * n)) := Finset.univ.biUnion fun i : Fin r ↦ block (t i)
    have hU_card : #U ≤ n := calc
      #U ≤ ∑ i : Fin r, #(block (t i)) := card_biUnion_le
      _ ≤ ∑ _i : Fin r, b := sum_le_sum fun i _ ↦ hblock_card (t i)
      _ = r * b := by simp
      _ ≤ n := Nat.mul_div_le n r
    let rc : Ψpart t → (Fin r → U) := fun y i ↦
      ⟨y.1 i, mem_biUnion.mpr ⟨i, mem_univ i, (mem_filter.mp y.2).2 i⟩⟩
    have hrc_inj : Function.Injective rc := fun _ _ hEq ↦
      Subtype.ext (funext fun i ↦ congr_arg Subtype.val (congr_fun hEq i))
    let Φ : Finset (Fin r → U) := Finset.univ.image rc
    have hΦ_nr : IsNonRedundantCSP P Φ := fun z hz ↦ by
      obtain ⟨y, -, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hnot, hall⟩ := hnr y.1 (mem_filter.mp y.2).1
      refine ⟨fun u ↦ σ u.1, hnot, fun z' hz' hne ↦ ?_⟩
      obtain ⟨y', -, rfl⟩ := mem_image.mp hz'
      exact hall y'.1 (mem_filter.mp y'.2).1 fun hEq ↦ hne (by rw [Subtype.ext hEq])
    have hU_nrd := hΦ_nr.card_le_nrdCSP
    rw [Fintype.card_coe, card_image_of_injective _ hrc_inj, card_univ, Fintype.card_coe] at hU_nrd
    exact hU_nrd.trans (nrdCSP_mono_vars P hr hU_card)
  calc #Ψ ≤ #(Finset.univ.biUnion Ψpart) := card_le_card hcover
    _ ≤ ∑ t : Fin r → Fin q, #(Ψpart t) := card_biUnion_le
    _ ≤ ∑ _t : Fin r → Fin q, nrdCSP P n := sum_le_sum fun t _ ↦ hpart_le t
    _ = q ^ r * nrdCSP P n := by simp

/-- Gadget reduction (domain restriction, explicit bound):
`\mathrm{NRD}(R, n) ≤ (2 * r²)^r * \mathrm{NRD}(P, n)` for `1 ≤ r ≤ n`. -/
theorem nrdCSP_domainRestrict_le (P : Set (Fin r → D)) (f : Fin r → E → D) {n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) :
    nrdCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P} n ≤ (2 * r ^ 2) ^ r * nrdCSP P n := by
  have h2 := nrdCSP_mul_le P hr r hn; rw [show 2 * r * r = 2 * r ^ 2 by ring] at h2
  exact (nrdCSP_domainRestrict_le_mul P f n).trans h2

/-- Gadget reduction (domain restriction, asymptotic bound):
`\mathrm{NRD}(R, n) = O_r(\mathrm{NRD}(P, n))` for `1 ≤ r`. -/
theorem nrdCSP_domainRestrict_isBigO (P : Set (Fin r → D)) (f : Fin r → E → D) (hr : 1 ≤ r) :
    (fun n : ℕ ↦ (nrdCSP {a : Fin r → E | (fun i ↦ f i (a i)) ∈ P} n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (nrdCSP P n : ℝ) :=
  IsBigO.of_bound (((2 * r ^ 2) ^ r : ℕ) : ℝ) (eventually_atTop.mpr ⟨r, fun n hn ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast nrdCSP_domainRestrict_le P f hr hn⟩)

private lemma mem_P_ce_iff (b : Fin 3 → Fin 3) :
    b ∈ ({![0, 1, 0], ![1, 0, 1], ![1, 1, 2]} : Set (Fin 3 → Fin 3)) ↔
      (b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 0) ∨ (b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 1) ∨
        (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2) := by
  refine ⟨fun hb ↦ by rcases hb with rfl | rfl | rfl <;> decide, fun hb ↦ ?_⟩
  rcases hb with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
  · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))

private lemma nrdCSP_biclique_le (d : Fin 3) (n : ℕ) :
    nrdCSP {a : Fin 2 → Fin 3 | (a 0 = 0 ∧ a 1 = d) ∨ (a 0 = 1 ∧ a 1 ≠ d)} n ≤ 2 * n := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let edgeOf : (Fin 2 → Fin n) → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) :=
    fun y ↦ (Sum.inl (y 0), Sum.inr (y 1))
  have hinj : Function.Injective edgeOf := fun _ _ hEq ↦ funext fun i ↦ by
    fin_cases i
    · exact Sum.inl.inj (congr_arg Prod.fst hEq)
    · exact Sum.inr.inj (congr_arg Prod.snd hEq)
  let E := Ψ.image edgeOf
  have hbridge : ∀ e ∈ E, ¬ edgeReach (E.erase e) e.1 e.2 := fun e he hreach ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he; obtain ⟨σ, hnot, hall⟩ := hnr y hy
    let col : Fin n ⊕ Fin n → Bool :=
      Sum.elim (fun x ↦ decide (σ x = 0)) (fun x ↦ decide (σ x = d))
    have hcol : ∀ e' ∈ E.erase (edgeOf y), col e'.1 = col e'.2 := fun e' he' ↦ by
      obtain ⟨hne', he'E⟩ := mem_erase.mp he'; obtain ⟨y', hy', rfl⟩ := mem_image.mp he'E
      have hsat : (σ (y' 0) = 0 ∧ σ (y' 1) = d) ∨ (σ (y' 0) = 1 ∧ σ (y' 1) ≠ d) :=
        hall y' hy' fun hEq ↦ hne' (hEq ▸ rfl)
      rcases hsat with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [col, edgeOf, h0, h1]
    have hceq := edgeReach_preserve col hcol hreach
    have ⟨⟨w, hadj⟩, _⟩ := exists_incident_of_edgeReach_ne hreach (by simp [edgeOf])
    have hσy0_ne2 : σ (y 0) ≠ 2 := by
      rcases hadj with hm | hm
      · obtain ⟨hne', hmE⟩ := mem_erase.mp hm; obtain ⟨y', hy', hy'eq⟩ := mem_image.mp hmE
        have hsat : (σ (y' 0) = 0 ∧ σ (y' 1) = d) ∨ (σ (y' 0) = 1 ∧ σ (y' 1) ≠ d) :=
          hall y' hy' fun hEq ↦ hne' (hEq ▸ hy'eq.symm)
        rw [Sum.inl.inj (congr_arg Prod.fst hy'eq)] at hsat
        rcases hsat with ⟨h0, _⟩ | ⟨h0, _⟩ <;> (rw [h0]; decide)
      · obtain ⟨_, hmE⟩ := mem_erase.mp hm; obtain ⟨_, _, hy'eq⟩ := mem_image.mp hmE
        exact absurd (congr_arg Prod.snd hy'eq) (by simp [edgeOf])
    apply hnot; change (σ (y 0) = 0 ∧ σ (y 1) = d) ∨ (σ (y 0) = 1 ∧ σ (y 1) ≠ d)
    simp only [col, edgeOf, Sum.elim_inl, Sum.elim_inr] at hceq
    have h0 : σ (y 0) = 0 ∨ σ (y 0) = 1 ∨ σ (y 0) = 2 := by omega
    rcases h0 with h0 | h0 | h0
    · exact Or.inl ⟨h0, by simpa [h0] using hceq⟩
    · exact Or.inr ⟨h0, by simpa [h0] using hceq⟩
    · exact absurd h0 hσy0_ne2
  have hle := card_le_sub_one_of_bridge_edges E hbridge
  rw [card_image_of_injective Ψ hinj, Fintype.card_sum, Fintype.card_fin] at hle; omega

/-- Counterexample showing that non-surjective direct-image projection `R = {a ∘ π | a ∈ P}`
does not preserve non-redundancy up to a constant factor: on `D = Fin 3`, `r = 3`, `s = 2`,
`π = ![0, 1]`, the predicate `P = {(0,1,0), (1,0,1), (1,1,2)}` has `\mathrm{NRD}(P, n) ≤ 4n`
while its projection `R = {(0,1), (1,0), (1,1)}` has `\mathrm{NRD}(R, n) ≥ ⌊n/2⌋²`. -/
theorem exists_counterexample_nrd_gadget_non_surjective :
    ∃ (P : Set (Fin 3 → Fin 3)) (π : Fin 2 → Fin 3),
      P.Nonempty ∧ P ≠ Set.univ ∧ ¬ Function.Surjective π ∧
        (∀ n : ℕ, nrdCSP P n ≤ 4 * n) ∧
        (∀ n : ℕ, (n / 2) ^ 2 ≤ nrdCSP {b : Fin 2 → Fin 3 | ∃ a ∈ P, b = a ∘ π} n) ∧
        ¬ ((fun n : ℕ ↦ (nrdCSP {b : Fin 2 → Fin 3 | ∃ a ∈ P, b = a ∘ π} n : ℝ)) =O[atTop]
          fun n : ℕ ↦ (nrdCSP P n : ℝ)) := by
  classical
  let P : Set (Fin 3 → Fin 3) := {![0, 1, 0], ![1, 0, 1], ![1, 1, 2]}
  let π : Fin 2 → Fin 3 := ![0, 1]
  let Q : Fin 3 → Set (Fin 2 → Fin 3) := fun d ↦ {a | (a 0 = 0 ∧ a 1 = d) ∨ (a 0 = 1 ∧ a 1 ≠ d)}
  have hP_eq : P = {b : Fin 3 → Fin 3 | b ∘ ![0, 2] ∈ Q 0} ∩
      {b : Fin 3 → Fin 3 | b ∘ ![1, 2] ∈ Q 1} := by
    ext b; rw [mem_P_ce_iff]
    change _ ↔ ((b 0 = 0 ∧ b 2 = 0) ∨ (b 0 = 1 ∧ b 2 ≠ 0)) ∧
      ((b 1 = 0 ∧ b 2 = 1) ∨ (b 1 = 1 ∧ b 2 ≠ 1))
    have h0 : b 0 = 0 ∨ b 0 = 1 ∨ b 0 = 2 := by omega
    have h1 : b 1 = 0 ∨ b 1 = 1 ∨ b 1 = 2 := by omega
    have h2 : b 2 = 0 ∨ b 2 = 1 ∨ b 2 = 2 := by omega
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      simp [h0, h1, h2]
  have hP_le : ∀ n : ℕ, nrdCSP P n ≤ 4 * n := fun n ↦ by
    rw [hP_eq]
    have h1 := (nrdCSP_inter_le _ _ n).trans (Nat.add_le_add
      ((nrdCSP_minor_le (Q 0) (![0, 2] : Fin 2 → Fin 3) n).trans (nrdCSP_biclique_le 0 n))
      ((nrdCSP_minor_le (Q 1) (![1, 2] : Fin 2 → Fin 3) n).trans (nrdCSP_biclique_le 1 n)))
    omega
  let R : Set (Fin 2 → Fin 3) := {b : Fin 2 → Fin 3 | ∃ a ∈ P, b = a ∘ π}
  have hR_cube : HasTwoCubeCopy R := by
    rw [hasTwoCubeCopy_iff_bool]
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ (by decide : (0 : Fin 3) ≠ 1), fun _ ↦ false, fun s ↦ ?_⟩
    cases hs0 : s 0 <;> cases hs1 : s 1
    · refine ⟨?_, fun hne ↦ absurd (funext fun i ↦ by fin_cases i <;> simp [hs0, hs1]) hne⟩
      rintro ⟨a, ha, hEq⟩
      have h0 := congr_fun hEq 0; have h1 := congr_fun hEq 1
      simp only [hs0, hs1, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, π,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rcases (mem_P_ce_iff a).mp ha with ⟨ha0, ha1, _⟩ | ⟨ha0, ha1, _⟩ | ⟨ha0, ha1, _⟩ <;>
        simp [ha0, ha1] at h0 h1
    · refine ⟨fun _ hEq ↦ by have := congr_fun hEq 1; simp [hs1] at this, fun _ ↦
        ⟨![0, 1, 0], by simp [P], funext fun i ↦ by fin_cases i <;> simp [hs0, hs1, π]⟩⟩
    · refine ⟨fun _ hEq ↦ by have := congr_fun hEq 0; simp [hs0] at this, fun _ ↦
        ⟨![1, 0, 1], by simp [P], funext fun i ↦ by fin_cases i <;> simp [hs0, hs1, π]⟩⟩
    · refine ⟨fun _ hEq ↦ by have := congr_fun hEq 0; simp [hs0] at this, fun _ ↦
        ⟨![1, 1, 2], by simp [P], funext fun i ↦ by fin_cases i <;> simp [hs0, hs1, π]⟩⟩
  have hR_lb : ∀ n : ℕ, (n / 2) ^ 2 ≤ nrdCSP R n := fun n ↦
    div_pow_le_nrdCSP_of_hasTwoCubeCopy (by omega) hR_cube n
  refine ⟨P, π, ⟨![0, 1, 0], by simp [P]⟩, fun hEq ↦ ?_, fun hsurj ↦ ?_, hP_le, hR_lb, fun hO ↦ ?_⟩
  · have hmem : (![0, 0, 0] : Fin 3 → Fin 3) ∈ P := hEq ▸ Set.mem_univ _
    have := (mem_P_ce_iff ![0, 0, 0]).mp hmem; simp at this
  · obtain ⟨i, hi⟩ := hsurj 2; fin_cases i <;> simp [π] at hi
  · obtain ⟨C, hC⟩ := isBigO_iff.mp hO; obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    obtain ⟨M, hM⟩ := exists_nat_gt (max C 0)
    let k := max N (16 * M + 1); let n := 2 * k
    have h1 := hN n (by omega)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    have hlb_n : (k : ℝ) ^ 2 ≤ (nrdCSP R n : ℝ) := by
      exact_mod_cast ((show n / 2 = k by omega) ▸ hR_lb n)
    have hub_n : (nrdCSP P n : ℝ) ≤ 8 * (k : ℝ) := by
      exact_mod_cast (by have := hP_le n; omega : nrdCSP P n ≤ 8 * k)
    have h2 : (k : ℝ) ^ 2 ≤ (M : ℝ) * (8 * (k : ℝ)) :=
      hlb_n.trans (h1.trans ((mul_le_mul_of_nonneg_right (le_trans (le_max_left C 0) hM.le)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hub_n (Nat.cast_nonneg M))))
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (8 * (M : ℝ)) < (k : ℝ) := by exact_mod_cast (by omega : 8 * M < k)
    nlinarith

end GadgetReductions

end Papers.arxiv_2411_03451
