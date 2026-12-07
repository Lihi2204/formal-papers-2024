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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SawinCalculus
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2411_03451.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OR-Closure, VC Dimension, and Sawin's Supporting-Line Lemma (§4.1–§4.2)

Formalization of §4.1 (`subsec:vc-prelim`) and Sawin's supporting-line lemma (Lemma S2 in §4.2) of
`arXiv:2411.03451v2` (*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek
and Venkatesan Guruswami), proved under standard Lean axioms.

## Main declarations

- §4.1 (`subsec:vc-prelim`): `bitwiseOr`, `bitwiseOrFinset`, `bitwiseOrFin`, `orSpan`,
  `IsOrClosed`, `codeToSetFamily`, `vcCode`, `nrdCode_eq_vcCode_orSpan` (`prop:nrd-vc`),
  `card_le_sum_choose_vcCode_and_pow` (`lem:sauer-shelah`), `card_orSpan_le_pow`
  (`cor:spor-bound`), `binEntropy2`, `entropy2PMF`, `coordExpect`, `puncturePMF`,
  `uniformFinsetPMF`, `entropy2PMF_le_logb_card_of_support_subset`,
  `entropy2PMF_le_nrdCode_mul_logb` (`prop:entropy-bound`).
- Polynomial and Bernstein helpers: `PolyZ`, `evalZ`, `bernsteinSumZ`,
  `nonneg_of_bernsteinSumZ_eq`.
- Sawin supporting line (Lemma S2): `sawinRatio`, `sawinRatio_supporting_line`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: OR-Closure, VC Dimension, Sauer–Shelah, and Base-2 Entropy (§4.1) -/

section OrClosureAndVC

variable {ι ι' : Type*}

/-- Coordinatewise bitwise OR `a ∨ b` of two Boolean words `a, b : ι → Bool`. -/
@[expose] def bitwiseOr (a b : ι → Bool) : ι → Bool := fun i ↦ a i || b i
theorem bitwiseOr_def (a b : ι → Bool) : bitwiseOr a b = fun i ↦ a i || b i := rfl
@[simp, grind =] theorem bitwiseOr_apply (a b : ι → Bool) (i : ι) :
    bitwiseOr a b i = (a i || b i) := rfl
@[simp] theorem bitwiseOr_zero_left (a : ι → Bool) : bitwiseOr (fun _ ↦ false) a = a := by
  ext i; simp
@[simp] theorem bitwiseOr_zero_right (a : ι → Bool) : bitwiseOr a (fun _ ↦ false) = a := by
  ext i; simp
theorem bitwiseOr_comm (a b : ι → Bool) : bitwiseOr a b = bitwiseOr b a := by
  ext i; simp [Bool.or_comm]
theorem bitwiseOr_assoc (a b c : ι → Bool) :
    bitwiseOr (bitwiseOr a b) c = bitwiseOr a (bitwiseOr b c) := by
  ext i; simp [Bool.or_assoc]

/-- Collective bitwise OR `⋁_{c ∈ S} c` over a finset `S : Finset (ι → Bool)`. -/
noncomputable def bitwiseOrFinset (S : Finset (ι → Bool)) : ι → Bool := by
  classical exact fun i ↦ decide (∃ c ∈ S, c i = true)
theorem bitwiseOrFinset_def (S : Finset (ι → Bool))
    [DecidablePred fun i ↦ ∃ c ∈ S, c i = true] :
    bitwiseOrFinset S = fun i ↦ decide (∃ c ∈ S, c i = true) := by
  unfold bitwiseOrFinset; ext i; simp
@[simp, grind =] theorem bitwiseOrFinset_apply (S : Finset (ι → Bool)) (i : ι) :
    bitwiseOrFinset S i = true ↔ ∃ c ∈ S, c i = true := by
  classical simp [bitwiseOrFinset]
@[simp] theorem bitwiseOrFinset_empty :
    bitwiseOrFinset (∅ : Finset (ι → Bool)) = fun _ ↦ false := by
  ext i; cases h : bitwiseOrFinset (∅ : Finset (ι → Bool)) i <;> simp_all
@[simp] theorem bitwiseOrFinset_singleton (c : ι → Bool) : bitwiseOrFinset {c} = c := by
  ext i; rw [Bool.eq_iff_iff, bitwiseOrFinset_apply]; simp
theorem bitwiseOrFinset_insert [DecidableEq (ι → Bool)] (c : ι → Bool)
    (S : Finset (ι → Bool)) :
    bitwiseOrFinset (insert c S) = bitwiseOr c (bitwiseOrFinset S) := by
  ext i; rw [Bool.eq_iff_iff, bitwiseOrFinset_apply, bitwiseOr_apply, Bool.or_eq_true,
    bitwiseOrFinset_apply]; simp
theorem bitwiseOrFinset_union [DecidableEq (ι → Bool)] (S T : Finset (ι → Bool)) :
    bitwiseOrFinset (S ∪ T) = bitwiseOr (bitwiseOrFinset S) (bitwiseOrFinset T) := by
  ext i; rw [Bool.eq_iff_iff, bitwiseOrFinset_apply, bitwiseOr_apply, Bool.or_eq_true,
    bitwiseOrFinset_apply, bitwiseOrFinset_apply]; simp [or_and_right, exists_or]

/-- Collective bitwise OR `⋁_{j : Fin k} f j` of a `k`-tuple of Boolean words. -/
@[expose] def bitwiseOrFin {k : ℕ} (f : Fin k → ι → Bool) : ι → Bool :=
  fun i ↦ decide (∃ j : Fin k, f j i = true)
theorem bitwiseOrFin_def {k : ℕ} (f : Fin k → ι → Bool) :
    bitwiseOrFin f = fun i ↦ decide (∃ j : Fin k, f j i = true) := rfl
@[simp, grind =] theorem bitwiseOrFin_apply {k : ℕ} (f : Fin k → ι → Bool) (i : ι) :
    bitwiseOrFin f i = true ↔ ∃ j : Fin k, f j i = true := by
  simp [bitwiseOrFin]

/-- OR-closure `\mathrm{OR}(C)` of all finite bitwise ORs of codewords in `C` (empty OR is `0`). -/
noncomputable def orSpan (C : Finset (ι → Bool)) : Finset (ι → Bool) := by
  classical exact C.powerset.image bitwiseOrFinset
theorem orSpan_def [DecidableEq (ι → Bool)] (C : Finset (ι → Bool)) :
    orSpan C = C.powerset.image bitwiseOrFinset := by unfold orSpan; ext; simp
@[simp, grind =] theorem mem_orSpan {C : Finset (ι → Bool)} {x : ι → Bool} :
    x ∈ orSpan C ↔ ∃ S ⊆ C, bitwiseOrFinset S = x := by
  classical rw [orSpan_def, Finset.mem_image]; simp_rw [mem_powerset]

theorem zero_mem_orSpan (C : Finset (ι → Bool)) : (fun _ : ι ↦ false) ∈ orSpan C :=
  mem_orSpan.mpr ⟨∅, empty_subset C, bitwiseOrFinset_empty⟩
theorem subset_orSpan (C : Finset (ι → Bool)) : C ⊆ orSpan C := fun c hc ↦
  mem_orSpan.mpr ⟨{c}, singleton_subset_iff.mpr hc, bitwiseOrFinset_singleton c⟩
theorem bitwiseOr_mem_orSpan {C : Finset (ι → Bool)} {a b : ι → Bool}
    (ha : a ∈ orSpan C) (hb : b ∈ orSpan C) : bitwiseOr a b ∈ orSpan C := by
  classical
  obtain ⟨S, hS, rfl⟩ := mem_orSpan.mp ha; obtain ⟨T, hT, rfl⟩ := mem_orSpan.mp hb
  exact mem_orSpan.mpr ⟨S ∪ T, union_subset hS hT, bitwiseOrFinset_union S T⟩
theorem bitwiseOrFin_mem_orSpan {C : Finset (ι → Bool)} {k : ℕ} {f : Fin k → ι → Bool}
    (hf : ∀ j, f j ∈ C) : bitwiseOrFin f ∈ orSpan C := by
  classical
  refine mem_orSpan.mpr ⟨Finset.univ.image f, image_subset_iff.mpr fun j _ ↦ hf j, ?_⟩
  ext i; rw [Bool.eq_iff_iff, bitwiseOrFinset_apply, bitwiseOrFin_apply]; simp
theorem mem_orSpan_iff_exists_fin {C : Finset (ι → Bool)} {x : ι → Bool} :
    x ∈ orSpan C ↔ ∃ (k : ℕ) (f : Fin k → ι → Bool), (∀ j, f j ∈ C) ∧ bitwiseOrFin f = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, f, hf, hx⟩ ↦ hx ▸ bitwiseOrFin_mem_orSpan hf⟩
  obtain ⟨S, hS, rfl⟩ := mem_orSpan.mp hx
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨#S, fun j ↦ (e j).1, fun j ↦ hS (e j).2, ?_⟩
  ext i; rw [Bool.eq_iff_iff, bitwiseOrFin_apply, bitwiseOrFinset_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(e j).1, (e j).2, hj⟩,
    fun ⟨c, hc, hci⟩ ↦ ⟨e.symm ⟨c, hc⟩, by simpa using hci⟩⟩

@[simp] theorem orSpan_idem (C : Finset (ι → Bool)) : orSpan (orSpan C) = orSpan C := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_orSpan (orSpan C))
  obtain ⟨S, hS, rfl⟩ := mem_orSpan.mp hx
  have aux : ∀ T : Finset (ι → Bool), T ⊆ orSpan C → bitwiseOrFinset T ∈ orSpan C := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _; simpa using zero_mem_orSpan C
    · intro c T _ ih hT
      rw [bitwiseOrFinset_insert]
      exact bitwiseOr_mem_orSpan (hT (mem_insert_self c T))
        (ih fun y hy ↦ hT (mem_insert_of_mem hy))
  exact aux S hS

theorem punctureCode_orSpan (I : Finset ι) (C : Finset (ι → Bool)) :
    punctureCode I (orSpan C) = orSpan (punctureCode I C) := by
  classical
  ext c'; simp only [mem_punctureCode, mem_orSpan]; constructor
  · rintro ⟨x, ⟨S, hSC, rfl⟩, rfl⟩
    refine ⟨S.image (punctureWord I), image_subset_iff.mpr fun y hy ↦
      mem_punctureCode.mpr ⟨y, hSC hy, rfl⟩, ?_⟩
    ext ⟨i, hi⟩
    rw [Bool.eq_iff_iff, punctureWord_apply, bitwiseOrFinset_apply, bitwiseOrFinset_apply]
    constructor
    · rintro ⟨_, hmem, hyi⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨y, hy, rfl⟩ := hmem
      exact ⟨y, hy, hyi⟩
    · rintro ⟨y, hy, hyi⟩
      exact ⟨punctureWord I y, mem_image_of_mem _ hy, hyi⟩
  · rintro ⟨T, hTC, rfl⟩
    have hch : ∀ t ∈ T, ∃ c ∈ C, punctureWord I c = t := fun t ht ↦ mem_punctureCode.mp (hTC ht)
    choose cw hcw_mem hcw_eq using fun t : T ↦ hch t.1 t.2
    let S : Finset (ι → Bool) := T.attach.image cw
    refine ⟨bitwiseOrFinset S, ⟨S, fun x hx ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨t, _, rfl⟩ := mem_image.mp hx; exact hcw_mem t
    · ext ⟨i, hi⟩
      rw [Bool.eq_iff_iff, punctureWord_apply, bitwiseOrFinset_apply, bitwiseOrFinset_apply]
      constructor
      · rintro ⟨_, hmem, hti⟩
        rw [Finset.mem_image] at hmem
        obtain ⟨t, _, rfl⟩ := hmem
        refine ⟨t.1, t.2, ?_⟩
        rw [← hcw_eq t, punctureWord_apply]; exact hti
      · rintro ⟨t, ht, hti⟩
        refine ⟨cw ⟨t, ht⟩, mem_image_of_mem _ (mem_attach T ⟨t, ht⟩), ?_⟩
        have hcw := congr_fun (hcw_eq ⟨t, ht⟩) ⟨i, hi⟩
        rw [punctureWord_apply] at hcw
        rwa [hcw]

/-- Predicate stating that `C` is closed under finite (including empty) bitwise ORs. -/
@[expose] def IsOrClosed (C : Finset (ι → Bool)) : Prop := orSpan C = C
theorem isOrClosed_def (C : Finset (ι → Bool)) : IsOrClosed C = (orSpan C = C) := rfl
@[simp] theorem isOrClosed_orSpan (C : Finset (ι → Bool)) : IsOrClosed (orSpan C) :=
  orSpan_idem C
theorem isOrClosed_iff_zero_mem_and_bitwiseOr {C : Finset (ι → Bool)} :
    IsOrClosed C ↔ (fun _ : ι ↦ false) ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, bitwiseOr a b ∈ C := by
  classical
  refine ⟨fun h ↦ ⟨h ▸ zero_mem_orSpan C, fun a ha b hb ↦
    h ▸ bitwiseOr_mem_orSpan (subset_orSpan C ha) (subset_orSpan C hb)⟩, fun ⟨h0, hor⟩ ↦ ?_⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_orSpan C)
  obtain ⟨S, hSC, rfl⟩ := mem_orSpan.mp hx
  have aux : ∀ T : Finset (ι → Bool), T ⊆ C → bitwiseOrFinset T ∈ C := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _; simpa using h0
    · intro c U _ ih hUC
      rw [bitwiseOrFinset_insert]
      exact hor c (hUC (mem_insert_self c U)) _ (ih fun y hy ↦ hUC (mem_insert_of_mem hy))
  exact aux S hSC
theorem IsOrClosed.zero_mem {C : Finset (ι → Bool)} (h : IsOrClosed C) :
    (fun _ : ι ↦ false) ∈ C := (isOrClosed_iff_zero_mem_and_bitwiseOr.mp h).1
theorem IsOrClosed.bitwiseOr_mem {C : Finset (ι → Bool)} (h : IsOrClosed C) {a b : ι → Bool}
    (ha : a ∈ C) (hb : b ∈ C) : bitwiseOr a b ∈ C :=
  (isOrClosed_iff_zero_mem_and_bitwiseOr.mp h).2 a ha b hb

/-- View a Boolean code `C : Finset (ι → Bool)` as a `Finset (Finset ι)` via support sets. -/
noncomputable def codeToSetFamily [Fintype ι] (C : Finset (ι → Bool)) : Finset (Finset ι) := by
  classical exact C.image codewordSupp
theorem codeToSetFamily_def [Fintype ι] [DecidableEq ι] (C : Finset (ι → Bool)) :
    codeToSetFamily C = C.image codewordSupp := by unfold codeToSetFamily; ext; simp
@[simp, grind =] theorem mem_codeToSetFamily [Fintype ι] {C : Finset (ι → Bool)} {s : Finset ι} :
    s ∈ codeToSetFamily C ↔ ∃ c ∈ C, codewordSupp c = s := by
  classical rw [codeToSetFamily_def, Finset.mem_image]
@[simp] theorem card_codeToSetFamily [Fintype ι] (C : Finset (ι → Bool)) :
    #(codeToSetFamily C) = #C := by
  classical
  rw [codeToSetFamily_def]
  exact card_image_of_injective C fun c₁ c₂ h ↦ funext fun i ↦ by
    rw [Bool.eq_iff_iff, ← mem_codewordSupp, ← mem_codewordSupp, h]

/-- VC dimension `\mathrm{VC}(C)` of a Boolean code `C : Finset (ι → Bool)`. -/
noncomputable def vcCode [Fintype ι] (C : Finset (ι → Bool)) : ℕ := by
  classical exact (codeToSetFamily C).vcDim
theorem vcCode_def [Fintype ι] [DecidableEq ι] (C : Finset (ι → Bool)) :
    vcCode C = (codeToSetFamily C).vcDim := by unfold vcCode; congr 1

private lemma shatters_codeToSetFamily_iff [Fintype ι] [DecidableEq ι] {C : Finset (ι → Bool)}
    {I : Finset ι} :
    (codeToSetFamily C).Shatters I ↔ #(punctureCode I C) = 2 ^ #I := by
  classical
  have hcard : #(punctureCode I C) ≤ 2 ^ #I := by
    calc #(punctureCode I C) ≤ Fintype.card (I → Bool) := card_le_univ _
      _ = 2 ^ #I := by simp
  refine ⟨fun h ↦ le_antisymm hcard ?_, fun hfull t ht ↦ ?_⟩
  · have huniv : (Finset.univ : Finset (I → Bool)) ⊆ punctureCode I C := fun c' _ ↦ by
      obtain ⟨u, hu, hIu⟩ := h (t := I.filter fun i ↦ ∃ hi : i ∈ I, c' ⟨i, hi⟩ = true)
        (filter_subset _ _)
      obtain ⟨c, hc, rfl⟩ := mem_codeToSetFamily.mp hu
      refine mem_punctureCode.mpr ⟨c, hc, funext fun ⟨i, hi⟩ ↦ ?_⟩
      have hmem := congr_arg (i ∈ ·) hIu
      simp only [Finset.mem_inter, mem_codewordSupp, Finset.mem_filter, eq_iff_iff] at hmem
      rw [Bool.eq_iff_iff, punctureWord_apply]
      simpa [hi] using hmem
    simpa [Fintype.card_bool] using Finset.card_le_card huniv
  · have heq : punctureCode I C = Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa [Fintype.card_bool] using hfull.ge)
    let c' : I → Bool := fun i ↦ decide (i.1 ∈ t)
    obtain ⟨c, hc, hce⟩ := mem_punctureCode.mp (heq ▸ Finset.mem_univ c')
    refine ⟨codewordSupp c, mem_codeToSetFamily.mpr ⟨c, hc, rfl⟩, ?_⟩
    ext i; simp only [Finset.mem_inter, mem_codewordSupp]
    constructor
    · rintro ⟨hiI, hci⟩
      have hc' : c' ⟨i, hiI⟩ = true := by
        rw [← congr_fun hce ⟨i, hiI⟩, punctureWord_apply]; exact hci
      simpa [c'] using hc'
    · intro hit
      have hiI : i ∈ I := ht hit
      refine ⟨hiI, ?_⟩
      have hc' : c' ⟨i, hiI⟩ = true := by simp [c', hit]
      rw [← punctureWord_apply I c ⟨i, hiI⟩, congr_fun hce ⟨i, hiI⟩]; exact hc'

theorem le_vcCode_iff [Fintype ι] {C : Finset (ι → Bool)} {k : ℕ} :
    k ≤ vcCode C ↔ k = 0 ∨ ∃ I : Finset ι, #(punctureCode I C) = 2 ^ #I ∧ k ≤ #I := by
  classical
  rw [vcCode_def, Finset.vcDim]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_cases hk0 : k = 0
    · exact Or.inl hk0
    · have hne : (codeToSetFamily C).shatterer.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, sup_empty] at hk
        simp only [Nat.bot_eq_zero, Nat.le_zero] at hk
        exact hk0 hk
      obtain ⟨I, hI, hkI⟩ := exists_mem_eq_sup _ hne Finset.card
      exact Or.inr ⟨I, shatters_codeToSetFamily_iff.mp (Finset.mem_shatterer.mp hI), hkI ▸ hk⟩
  · rintro (rfl | ⟨I, hfull, hk⟩)
    · exact Nat.zero_le _
    · exact hk.trans (Finset.le_sup (Finset.mem_shatterer.mpr
        (shatters_codeToSetFamily_iff.mpr hfull)))

theorem vcCode_eq_zero_of_card_le_one [Fintype ι] {C : Finset (ι → Bool)} (hC : #C ≤ 1) :
    vcCode C = 0 := by
  rw [← Nat.le_zero]; by_contra hgt
  obtain h0 | ⟨I, hfull, hI1⟩ := le_vcCode_iff.mp (show 1 ≤ vcCode C by omega)
  · omega
  · have hle := card_punctureCode_le I C
    have h2 : 2 ≤ 2 ^ #I := Nat.le_self_pow (by omega) 2
    omega

/-- Proposition 4.3 (`prop:nrd-vc`): `\mathrm{NRD}(C) = \mathrm{VC}(\mathrm{OR}(C))`. -/
theorem nrdCode_eq_vcCode_orSpan [Fintype ι] (C : Finset (ι → Bool)) :
    nrdCode C = vcCode (orSpan C) := by
  classical
  have hiff : ∀ I : Finset ι, IsNonRedundantCode C I ↔ #(punctureCode I (orSpan C)) = 2 ^ #I := by
    intro I; rw [punctureCode_orSpan]
    refine ⟨fun hnr ↦ le_antisymm (by simpa using card_le_univ (orSpan (punctureCode I C))) ?_,
      fun hfull i hi ↦ ?_⟩
    · have huniv : (Finset.univ : Finset (I → Bool)) ⊆ orSpan (punctureCode I C) := fun c' _ ↦ by
        choose cw hcw_mem hcw_iff using fun j : I ↦ hnr j.1 j.2
        let S : Finset (I → Bool) := (Finset.univ.filter fun j : I ↦ c' j = true).image
          fun j ↦ punctureWord I (cw j)
        refine mem_orSpan.mpr ⟨S, image_subset_iff.mpr fun j _ ↦
          mem_punctureCode.mpr ⟨cw j, hcw_mem j, rfl⟩, ?_⟩
        ext j
        cases hj : c' j
        · rw [Bool.eq_false_iff]; intro htr
          obtain ⟨c₀, hc₀, hkj⟩ := (bitwiseOrFinset_apply S j).mp htr
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc₀
          rw [Finset.mem_filter] at hk
          rw [punctureWord_apply, hcw_iff k j.1 j.2, ← Subtype.ext_iff] at hkj
          rw [← hkj, hj] at hk; exact absurd hk.2 (by decide)
        · exact (bitwiseOrFinset_apply S j).mpr ⟨punctureWord I (cw j),
            Finset.mem_image.mpr ⟨j, mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩,
            by rw [punctureWord_apply, hcw_iff j j.1 j.2]⟩
      simpa [Fintype.card_bool] using Finset.card_le_card huniv
    · have heq : orSpan (punctureCode I C) = Finset.univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simpa [Fintype.card_bool] using hfull.ge)
      let e_i : I → Bool := fun j ↦ decide (j.1 = i)
      obtain ⟨S, hSC, hSe⟩ := mem_orSpan.mp (heq ▸ Finset.mem_univ e_i)
      have htrue : bitwiseOrFinset S ⟨i, hi⟩ = true := by simpa [e_i] using congr_fun hSe ⟨i, hi⟩
      obtain ⟨c', hc'S, hc'i⟩ := (bitwiseOrFinset_apply S ⟨i, hi⟩).mp htrue
      obtain ⟨c, hcC, rfl⟩ := mem_punctureCode.mp (hSC hc'S)
      refine ⟨c, hcC, fun i' hi' ↦ ⟨fun hci' ↦ ?_, fun heq' ↦ heq' ▸ hc'i⟩⟩
      by_contra hne
      have hfalse : bitwiseOrFinset S ⟨i', hi'⟩ = false := by
        simpa [e_i, hne] using congr_fun hSe ⟨i', hi'⟩
      have hmem : bitwiseOrFinset S ⟨i', hi'⟩ = true :=
        (bitwiseOrFinset_apply S ⟨i', hi'⟩).mpr ⟨_, hc'S, by simpa [punctureWord_apply] using hci'⟩
      rw [hfalse] at hmem; cases hmem
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hnr, hcard⟩ := exists_isNonRedundantCode_card_eq_nrdCode C
    rw [← hcard]; exact le_vcCode_iff.mpr (Or.inr ⟨I, (hiff I).mp hnr, le_rfl⟩)
  · by_cases h0 : vcCode (orSpan C) = 0
    · omega
    · obtain hvc0 | ⟨I, hfull, hle⟩ := le_vcCode_iff.mp (le_refl (vcCode (orSpan C)))
      · exact absurd hvc0 h0
      · exact hle.trans ((hiff I).mpr hfull).card_le_nrdCode

private lemma sum_choose_le_pow_add_one (m d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), m.choose i ≤ (m + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hchoose : m.choose (d + 1) ≤ m * m.choose d := by
      have h1 : m.choose (d + 1) ≤ m.choose (d + 1) * (d + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      have h2 := Nat.choose_succ_right_eq m d
      have h3 : m.choose d * (m - d) ≤ m * m.choose d := by
        rw [Nat.mul_comm (m.choose d)]; exact Nat.mul_le_mul_right _ (Nat.sub_le m d)
      exact h1.trans (h2 ▸ h3)
    have hmem : m.choose d ≤ ∑ i ∈ Finset.range (d + 1), m.choose i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self d))
    calc ∑ i ∈ Finset.range (d + 1), m.choose i + m.choose (d + 1)
      _ ≤ ∑ i ∈ Finset.range (d + 1), m.choose i + m * ∑ i ∈ Finset.range (d + 1), m.choose i :=
          Nat.add_le_add_left (hchoose.trans (Nat.mul_le_mul_left m hmem)) _
      _ = (m + 1) * ∑ i ∈ Finset.range (d + 1), m.choose i := by ring
      _ ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_left (m + 1) ih

/-- Lemma 4.4 (`lem:sauer-shelah`): Sauer–Shelah–Peres bound
`|C| ≤ ∑_{i=0}^{VC(C)} \binom{m}{i} ≤ (m + 1)^{VC(C)}`. -/
theorem card_le_sum_choose_vcCode_and_pow [Fintype ι] (C : Finset (ι → Bool)) :
    #C ≤ ∑ i ∈ Finset.range (vcCode C + 1), (Fintype.card ι).choose i ∧
      ∑ i ∈ Finset.range (vcCode C + 1), (Fintype.card ι).choose i ≤
        (Fintype.card ι + 1) ^ vcCode C := by
  classical
  have hrange : Finset.Iic (codeToSetFamily C).vcDim = Finset.range (vcCode C + 1) := by
    ext i; simp [vcCode_def]
  refine ⟨?_, sum_choose_le_pow_add_one (Fintype.card ι) (vcCode C)⟩
  calc #C = #(codeToSetFamily C) := (card_codeToSetFamily C).symm
    _ ≤ #(codeToSetFamily C).shatterer := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic (codeToSetFamily C).vcDim, (Fintype.card ι).choose k :=
        Finset.card_shatterer_le_sum_vcDim
    _ = ∑ i ∈ Finset.range (vcCode C + 1), (Fintype.card ι).choose i := by rw [hrange]

/-- Corollary 4.5 (`cor:spor-bound`): `|\mathrm{OR}(C)| ≤ (m + 1)^{\mathrm{NRD}(C)}`. -/
theorem card_orSpan_le_pow [Fintype ι] (C : Finset (ι → Bool)) :
    #(orSpan C) ≤ (Fintype.card ι + 1) ^ nrdCode C := by
  have h := card_le_sum_choose_vcCode_and_pow (orSpan C)
  rw [← nrdCode_eq_vcCode_orSpan C] at h
  exact h.1.trans h.2

/-- Base-2 binary Shannon entropy `h(x) = \mathrm{binEntropy}(x) / \log 2`. -/
@[expose] noncomputable def binEntropy2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2
theorem binEntropy2_def (x : ℝ) : binEntropy2 x = Real.binEntropy x / Real.log 2 := rfl
@[simp] theorem binEntropy2_zero : binEntropy2 0 = 0 := by simp [binEntropy2_def]
@[simp] theorem binEntropy2_one : binEntropy2 1 = 0 := by simp [binEntropy2_def]
@[simp] theorem binEntropy2_two_inv : binEntropy2 (2⁻¹ : ℝ) = 1 := by
  rw [binEntropy2_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
@[simp] theorem binEntropy2_one_sub (x : ℝ) : binEntropy2 (1 - x) = binEntropy2 x := by
  simp [binEntropy2_def]
theorem binEntropy2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropy2 x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg (by norm_num))
theorem binEntropy2_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binEntropy2 x :=
  div_pos (Real.binEntropy_pos hx0 hx1) (Real.log_pos (by norm_num))

/-- Base-2 Shannon entropy `H(D) = H_{\mathbb{R}}(D) / \log 2` of a `PMF` on a finite type. -/
@[expose] noncomputable def entropy2PMF {α : Type*} [Fintype α] (D : PMF α) : ℝ :=
  InformationTheory.pmfShannonEntropyReal D / Real.log 2
theorem entropy2PMF_def {α : Type*} [Fintype α] (D : PMF α) :
    entropy2PMF D = InformationTheory.pmfShannonEntropyReal D / Real.log 2 := rfl
theorem entropy2PMF_nonneg {α : Type*} [Fintype α] (D : PMF α) : 0 ≤ entropy2PMF D :=
  div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg D) (Real.log_nonneg (by norm_num))
theorem entropy2PMF_map_le {α β : Type*} [Fintype α] [Fintype β] (D : PMF α) (f : α → β) :
    entropy2PMF (D.map f) ≤ entropy2PMF D :=
  div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_map_le D f)
    (Real.log_nonneg (by norm_num))
theorem entropy2PMF_map_of_injective {α β : Type*} [Fintype α] [Fintype β] (D : PMF α)
    {f : α → β} (hf : Function.Injective f) : entropy2PMF (D.map f) = entropy2PMF D := by
  simp [entropy2PMF_def, InformationTheory.pmfShannonEntropyReal_map_of_injective D hf]

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  have hsum : ∑ a : α, D a = 1 := by rw [← D.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun a _ ↦ D.apply_ne_top a), hsum, ENNReal.toReal_one]

/-- Coordinate expectation `\mathbb{E}[D]_i = \Pr_{c \sim D}[c_i = 1]`. -/
@[expose] noncomputable def coordExpect [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool))
    (i : ι) : ℝ :=
  ∑ c : ι → Bool, if c i then (D c).toReal else 0
theorem coordExpect_def [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) (i : ι) :
    coordExpect D i = ∑ c : ι → Bool, if c i then (D c).toReal else 0 := rfl
theorem coordExpect_nonneg [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) (i : ι) :
    0 ≤ coordExpect D i := by
  rw [coordExpect_def]
  exact sum_nonneg fun c _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
theorem coordExpect_le_one [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) (i : ι) :
    coordExpect D i ≤ 1 := by
  rw [coordExpect_def, ← sum_pmf_toReal_eq_one D]
  exact sum_le_sum fun c _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
theorem one_sub_coordExpect_eq [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) (i : ι) :
    1 - coordExpect D i = ∑ c : ι → Bool, if c i = false then (D c).toReal else 0 := by
  rw [coordExpect_def, ← sum_pmf_toReal_eq_one D, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  cases c i <;> simp

/-- Punctured distribution `D|_I` on `I → Bool`. -/
@[expose] noncomputable def puncturePMF (I : Finset ι) (D : PMF (ι → Bool)) : PMF (I → Bool) :=
  D.map (punctureWord I)
theorem puncturePMF_def (I : Finset ι) (D : PMF (ι → Bool)) :
    puncturePMF I D = D.map (punctureWord I) := rfl
@[simp] theorem puncturePMF_apply [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (D : PMF (ι → Bool)) (c : I → Bool) :
    puncturePMF I D c = ∑ c' : ι → Bool, if c = punctureWord I c' then D c' else 0 := by
  classical
  rw [puncturePMF_def, PMF.map_apply, tsum_fintype]
  exact sum_congr rfl fun c' _ ↦ by convert rfl

/-- Uniform distribution on a nonempty `Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} (C : Finset α) (hC : C.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun c ↦ if c ∈ C then (#C : ℝ≥0∞)⁻¹ else 0) C
    (by
      rw [sum_congr rfl fun c hc ↦ ite_eq_left_iff.mpr fun h ↦ absurd hc h,
        sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_pos.mpr hC).ne')
        (ENNReal.natCast_ne_top _))
    (fun c hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hc)
theorem uniformFinsetPMF_apply {α : Type*} (C : Finset α) (hC : C.Nonempty) [DecidablePred (· ∈ C)]
    (c : α) : uniformFinsetPMF C hC c = if c ∈ C then (#C : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformFinsetPMF; simp
theorem support_uniformFinsetPMF {α : Type*} (C : Finset α) (hC : C.Nonempty) :
    (uniformFinsetPMF C hC).support = (C : Set α) := by
  classical
  ext c; simp only [PMF.mem_support_iff, uniformFinsetPMF_apply, mem_coe]
  split_ifs with hc
  · simp [hc, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  · simp [hc]
theorem entropy2PMF_uniformFinsetPMF {α : Type*} [Fintype α] (C : Finset α) (hC : C.Nonempty) :
    entropy2PMF (uniformFinsetPMF C hC) = Real.logb 2 (#C : ℝ) := by
  classical
  have hcard : 0 < (#C : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hC)
  have h1 : InformationTheory.pmfShannonEntropyReal (uniformFinsetPMF C hC) =
      Real.log (#C : ℝ) := by
    rw [InformationTheory.pmfShannonEntropyReal_def,
      ← sum_subset (subset_univ C) fun c _ hc ↦ by simp [uniformFinsetPMF_apply, hc]]
    have hterm : ∀ c ∈ C, Real.negMulLog (uniformFinsetPMF C hC c).toReal =
        (#C : ℝ)⁻¹ * Real.log (#C : ℝ) := fun c hc ↦ by
      rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Real.negMulLog, Real.log_inv]; ring
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul]
  rw [entropy2PMF_def, h1, Real.logb]

theorem entropy2PMF_le_logb_card_of_support_subset {α : Type*} [Fintype α] (D : PMF α)
    {S : Finset α} (hsub : D.support ⊆ (S : Set α)) :
    entropy2PMF D ≤ Real.logb 2 (#S : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := D.support_nonempty
  let _ : Nonempty {x : α // x ∈ S} := ⟨⟨a₀, hsub ha₀⟩⟩
  let q : PMF {x : α // x ∈ S} := PMF.ofFintype (fun z ↦ D z.1) (by
    rw [← D.tsum_coe, tsum_fintype, sum_coe_sort S D]
    exact sum_subset (subset_univ S) fun x _ hxS ↦
      (D.apply_eq_zero_iff x).2 fun hxD ↦ hxS (hsub hxD))
  have hEnt : InformationTheory.pmfShannonEntropyReal D =
      InformationTheory.pmfShannonEntropyReal q := by
    rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      show (∑ z : {x : α // x ∈ S}, Real.negMulLog (q z).toReal) =
        ∑ x ∈ S, Real.negMulLog (D x).toReal from
        sum_coe_sort S fun x ↦ Real.negMulLog (D x).toReal]
    exact (sum_subset (subset_univ S) fun x _ hxS ↦ by
      simp [(D.apply_eq_zero_iff x).2 fun hxD ↦ hxS (hsub hxD)]).symm
  have hle : InformationTheory.pmfShannonEntropyReal D ≤ Real.log (#S : ℝ) := by
    rw [hEnt]
    simpa [Fintype.card_coe] using InformationTheory.pmfShannonEntropyReal_le_log_card q
  rw [entropy2PMF_def, Real.logb]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

/-- Proposition 4.6 (`prop:entropy-bound`): for any `D` supported on `orSpan C`,
`H(D) ≤ \mathrm{NRD}(C) \cdot \log_2(m + 1)`. -/
theorem entropy2PMF_le_nrdCode_mul_logb [Fintype ι] [DecidableEq ι] {C : Finset (ι → Bool)}
    {D : PMF (ι → Bool)} (hsupp : D.support ⊆ (orSpan C : Set (ι → Bool))) :
    entropy2PMF D ≤ (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1) := by
  refine (entropy2PMF_le_logb_card_of_support_subset D hsupp).trans ?_
  have hcard : (#(orSpan C) : ℝ) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ nrdCode C := by
    exact_mod_cast card_orSpan_le_pow C
  have hlog : Real.logb 2 (#(orSpan C) : ℝ) ≤
      Real.logb 2 (((Fintype.card ι + 1 : ℕ) : ℝ) ^ nrdCode C) := by
    rw [Real.logb, Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    exact Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_, zero_mem_orSpan C⟩)) hcard
  simpa [Real.logb_pow] using hlog

end OrClosureAndVC

/-! ### Section 2: Polynomial and Bernstein Nonnegativity Helpers -/

section PolynomialCertificates

/-- Integer coefficient list representing a univariate polynomial `∑ c_i x^i`. -/
abbrev PolyZ := List ℤ

/-- Horner evaluation of an integer polynomial `p : PolyZ` at `x : ℝ`. -/
@[expose] def evalZ : PolyZ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalZ cs x

@[simp] theorem evalZ_nil (x : ℝ) : evalZ [] x = 0 := rfl
@[simp] theorem evalZ_cons (c : ℤ) (cs : PolyZ) (x : ℝ) :
    evalZ (c :: cs) x = (c : ℝ) + x * evalZ cs x := rfl

/-- Unnormalized Bernstein sum `∑_{k=0}^d b_k u^k v^{d-k}`. -/
@[expose] def bernsteinSumZ : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | b :: bs, u, v => (b : ℝ) * v ^ bs.length + u * bernsteinSumZ bs u v

theorem bernsteinSumZ_nonneg :
    ∀ (bs : List ℤ) {u v : ℝ}, (∀ b ∈ bs, (0 : ℤ) ≤ b) → 0 ≤ u → 0 ≤ v →
      0 ≤ bernsteinSumZ bs u v
  | [], _, _, _, _, _ => le_rfl
  | b :: bs, u, v, hb, hu, hv => by
    have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast hb b List.mem_cons_self
    have ih := bernsteinSumZ_nonneg bs (fun x hx ↦ hb x (List.mem_cons_of_mem b hx)) hu hv
    rw [bernsteinSumZ]; positivity

theorem nonneg_of_bernsteinSumZ_eq {p bs : PolyZ} {r q : ℤ} {M x : ℝ}
    (hM : 0 < M) (hbs : bs.all (0 ≤ ·) = true)
    (heq : bernsteinSumZ bs ((q : ℝ) * x) ((r : ℝ) - (q : ℝ) * x) = M * evalZ p x)
    (hx0 : 0 ≤ x) (hq0 : 0 ≤ q) (hxr : (q : ℝ) * x ≤ (r : ℝ)) : 0 ≤ evalZ p x := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hbs
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hnn := bernsteinSumZ_nonneg bs hbs (mul_nonneg hq' hx0) (sub_nonneg.mpr hxr)
  rw [heq] at hnn
  exact nonneg_of_mul_nonneg_right hnn hM

end PolynomialCertificates

/-! ### Section 3: Supporting Line for `R(z) = binEntropy (z ^ 2) / binEntropy z` (Lemma S2) -/

section SawinSupportingLine

/-- Ratio `R(z) = binEntropy (z ^ 2) / binEntropy z`, extended by `0` on `z ≤ 0` and `2` on
`1 ≤ z`. -/
@[expose] noncomputable def sawinRatio (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if 1 ≤ z then 2 else Real.binEntropy (z ^ 2) / Real.binEntropy z

theorem sawinRatio_of_pos_of_lt_one {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    sawinRatio z = Real.binEntropy (z ^ 2) / Real.binEntropy z := by
  simp [sawinRatio, hz0.not_ge, hz1.not_ge]

private lemma binEntropy_eq_log_terms (u : ℝ) :
    Real.binEntropy u = u * (-Real.log u) + (1 - u) * (-Real.log (1 - u)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring

theorem binEntropy_sq_eq_log_terms {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.binEntropy (u ^ 2) =
      2 * u ^ 2 * (-Real.log u) + (1 - u ^ 2) * (-Real.log (1 - u) - Real.log (1 + u)) := by
  have hlog1 : Real.log (1 - u ^ 2) = Real.log (1 + u) - (-Real.log (1 - u)) := by
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h1pu : 1 + u ≠ 0 := by linarith
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.log_mul h1u h1pu]; ring
  have hlog2 : Real.log (u ^ 2) = -2 * (-Real.log u) := by rw [Real.log_pow]; ring
  rw [binEntropy_eq_log_terms, hlog1, hlog2]; ring

private lemma hasDerivAt_sawinRatio {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let X := -Real.log u; let Y := -Real.log (1 - u); let Z := Real.log (1 + u)
    let H := u * X + (1 - u) * Y; let H2 := 2 * u ^ 2 * X + (1 - u ^ 2) * (Y - Z)
    HasDerivAt (fun y ↦ Real.binEntropy (y ^ 2) / Real.binEntropy y)
      ((2 * u * (2 * X + Z - Y) * H - H2 * (X - Y)) / H ^ 2) u := by
  intro X Y Z H H2
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1pu : 0 < 1 + u := by linarith
  have hlog1 : Real.log (1 - u ^ 2) = Z - Y := by
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.log_mul h1u.ne' h1pu.ne']
    dsimp only [Y, Z]; ring
  have hlog2 : Real.log (u ^ 2) = -2 * X := by rw [Real.log_pow]; dsimp only [X]; ring
  have hH : Real.binEntropy u = H := binEntropy_eq_log_terms u
  have hH2 : Real.binEntropy (u ^ 2) = H2 := binEntropy_sq_eq_log_terms hu0.le hu1
  have hN : HasDerivAt (fun y ↦ Real.binEntropy (y ^ 2)) (2 * u * (2 * X + Z - Y)) u := by
    have hcomp := HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) u
      (Real.hasDerivAt_binEntropy (sq_pos_of_pos hu0).ne' (by nlinarith : u ^ 2 ≠ 1))
      (hasDerivAt_pow 2 u)
    exact hcomp.congr_deriv (by rw [hlog1, hlog2]; dsimp only [X, Y, Z]; ring)
  have hD : HasDerivAt Real.binEntropy (X - Y) u :=
    (Real.hasDerivAt_binEntropy hu0.ne' hu1.ne).congr_deriv (by dsimp only [X, Y]; ring)
  refine (hN.fun_div hD (Real.binEntropy_pos hu0 hu1).ne').congr_deriv ?_
  rw [hH, hH2]

private lemma hasDerivAt_sawinRatio_deriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let X := -Real.log u; let Y := -Real.log (1 - u); let Z := Real.log (1 + u)
    let t := 1 - u; let H := u * X + (1 - u) * Y
    let B2 := Z * (4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2) +
      X * (2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t))
    let C2 := -(1 - t) * (2 - t) ^ 2 * X * Z - 2 * (1 - t) ^ 3 * X ^ 2 -
      2 * (1 - t) * (2 - t) * X ^ 2 * Z
    HasDerivAt (fun y ↦
        (2 * y * (2 * (-Real.log y) + Real.log (1 + y) - (-Real.log (1 - y))) *
          Real.binEntropy y - Real.binEntropy (y ^ 2) *
          (-Real.log y - (-Real.log (1 - y)))) / (Real.binEntropy y) ^ 2)
      ((t ^ 3 * Y ^ 2 + B2 * Y + C2) / (u * (1 + u) * H ^ 3)) u := by
  intro X Y Z t H B2 C2
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1pu : 0 < 1 + u := by linarith
  have hH : Real.binEntropy u = H := binEntropy_eq_log_terms u
  have hH2 : Real.binEntropy (u ^ 2) = 2 * u ^ 2 * X + (1 - u ^ 2) * (Y - Z) :=
    binEntropy_sq_eq_log_terms hu0.le hu1
  have hdX : HasDerivAt (fun y ↦ -Real.log y) (-u⁻¹) u := (Real.hasDerivAt_log hu0.ne').neg
  have hdY : HasDerivAt (fun y ↦ -Real.log (1 - y)) ((1 - u)⁻¹) u :=
    (((hasDerivAt_id' u).const_sub 1).log h1u.ne').neg.congr_deriv (by ring)
  have hdZ : HasDerivAt (fun y ↦ Real.log (1 + y)) ((1 + u)⁻¹) u :=
    (((hasDerivAt_id' u).const_add 1).log h1pu.ne').congr_deriv (by ring)
  have hdH : HasDerivAt Real.binEntropy (X - Y) u :=
    (Real.hasDerivAt_binEntropy hu0.ne' hu1.ne).congr_deriv (by dsimp only [X, Y]; ring)
  have hdH2 : HasDerivAt (fun y ↦ Real.binEntropy (y ^ 2)) (2 * u * (2 * X + Z - Y)) u := by
    have hlog1 : Real.log (1 - u ^ 2) = Z - Y := by
      rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.log_mul h1u.ne' h1pu.ne']
      dsimp only [Y, Z]; ring
    have hlog2 : Real.log (u ^ 2) = -2 * X := by rw [Real.log_pow]; dsimp only [X]; ring
    have hcomp := HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) u
      (Real.hasDerivAt_binEntropy (sq_pos_of_pos hu0).ne' (by nlinarith : u ^ 2 ≠ 1))
      (hasDerivAt_pow 2 u)
    exact hcomp.congr_deriv (by rw [hlog1, hlog2]; dsimp only [X, Y, Z]; ring)
  have hd_g : HasDerivAt (fun y ↦ 2 * y * (2 * (-Real.log y) + Real.log (1 + y) -
      (-Real.log (1 - y))))
      (2 * (2 * X + Z - Y) + 2 * u * (-2 * u⁻¹ + (1 + u)⁻¹ - (1 - u)⁻¹)) u := by
    have h1 := ((hasDerivAt_id' u).const_mul 2).fun_mul
      (((hdX.const_mul 2).fun_add hdZ).fun_sub hdY)
    exact h1.congr_deriv (by dsimp only [X, Y, Z]; ring)
  have hdN : HasDerivAt (fun y ↦
      2 * y * (2 * (-Real.log y) + Real.log (1 + y) - (-Real.log (1 - y))) * Real.binEntropy y -
      Real.binEntropy (y ^ 2) * (-Real.log y - (-Real.log (1 - y))))
      (((2 * (2 * X + Z - Y) + 2 * u * (-2 * u⁻¹ + (1 + u)⁻¹ - (1 - u)⁻¹)) * H +
        2 * u * (2 * X + Z - Y) * (X - Y)) -
        (2 * u * (2 * X + Z - Y) * (X - Y) +
          (2 * u ^ 2 * X + (1 - u ^ 2) * (Y - Z)) * (-u⁻¹ - (1 - u)⁻¹))) u := by
    have hA := hd_g.fun_mul hdH
    have hB := hdH2.fun_mul (hdX.fun_sub hdY)
    exact (hA.fun_sub hB).congr_deriv (by rw [hH, hH2])
  have hdD : HasDerivAt (fun y ↦ (Real.binEntropy y) ^ 2) (2 * H * (X - Y)) u :=
    (hdH.fun_pow 2).congr_deriv (by rw [hH]; ring)
  have hH_pos : 0 < H := hH ▸ Real.binEntropy_pos hu0 hu1
  refine (hdN.fun_div hdD (pow_ne_zero 2 (Real.binEntropy_pos hu0 hu1).ne')).congr_deriv ?_
  rw [hH, hH2]
  have hH_ne : u * X + (1 - u) * Y ≠ 0 := hH_pos.ne'
  dsimp only [B2, C2, H, t]
  field_simp [hu0.ne', h1u.ne', h1pu.ne', hH_ne]
  ring

private def csMPure : PolyZ :=
  [944, -672, -3776, 1184, 8496, -3968, -7100, 3592, 2325, -798, 3, -220, -189, 98, 45, -8, -4]

private def bs_csMPure : List ℤ :=
  [265712378014859264, 4133178558019272704, 29697017417857761280, 130654790806761635840,
   393448311796038369280, 858756819008935165952, 1403283534373246205952, 1748320923539587727360,
   1674963477893669191680, 1234776438740363509760, 695495017691643379712, 294455718738075451392,
   90968319455782318080, 19462774932258083840, 2612208885778012480, 175080641480201024,
   2124463099387644]

private lemma csMPure_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv58 : v ≤ 5 / 8) :
    0 ≤ evalZ csMPure v := by
  refine nonneg_of_bernsteinSumZ_eq (p := csMPure) (bs := bs_csMPure) (r := 5) (q := 8)
    (M := (40 : ℝ) ^ 16) (by positivity) (by decide) ?_ hv0 (by decide) (by norm_num; linarith)
  dsimp only [bs_csMPure, csMPure]
  simp only [bernsteinSumZ, evalZ, List.length]
  ring

private lemma sawinRatio_deriv2_num_nonneg_alg (v t : ℝ) (hv2 : v ^ 2 = t)
    (hv1 : 1 + v ≠ 0) (ht3 : 3 - t ≠ 0) (ht2 : 2 - t ≠ 0) (ht1 : 1 - t ≠ 0)
    (ht5 : 5 - 2 * t ≠ 0) :
    let X_lb := 2 * t / (2 - t); let X_ub := t * (2 - t) / (2 * (1 - t))
    let Z_lb := 2 * (1 - t) / (3 - t); let Z_ub := (1 - t) * (7 - t) / (2 * (5 - 2 * t))
    let Y_lb := 4 * (1 - v) / (1 + v)
    let B2_lb := Z_lb * (4 * (2 - t) * (1 - t) * X_lb - t * (2 - t) ^ 2) +
      X_lb * (2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t))
    let C2_lb := -(1 - t) * (2 - t) ^ 2 * X_ub * Z_ub - 2 * (1 - t) ^ 3 * X_ub ^ 2 -
      2 * (1 - t) * (2 - t) * X_ub ^ 2 * Z_ub
    (t ^ 3 * Y_lb ^ 2 + B2_lb * Y_lb + C2_lb) *
        ((1 + v) ^ 2 * (3 - t) * (2 - t) * 8 * (5 - 2 * t)) =
      2 * v ^ 2 * evalZ csMPure v := by
  dsimp only
  rw [← hv2] at ht3 ht2 ht1 ht5 ⊢
  have ht5' : 5 - v ^ 2 * 2 ≠ 0 := by rwa [mul_comm (v ^ 2) 2]
  field_simp [hv1, ht3, ht2, ht1, ht5, ht5']
  simp only [evalZ, csMPure]
  ring

private lemma sawinRatio_deriv2_num_nonneg {u : ℝ} (hu0 : (Real.sqrt 5 - 1) / 2 ≤ u) (hu1 : u < 1) :
    let X := -Real.log u; let Y := -Real.log (1 - u); let Z := Real.log (1 + u)
    let t := 1 - u
    let B2 := Z * (4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2) +
      X * (2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t))
    let C2 := -(1 - t) * (2 - t) ^ 2 * X * Z - 2 * (1 - t) ^ 3 * X ^ 2 -
      2 * (1 - t) * (2 - t) * X ^ 2 * Z
    0 ≤ t ^ 3 * Y ^ 2 + B2 * Y + C2 := by
  intro X Y Z t B2 C2
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    have : ((2236 : ℝ) / 1000) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [hs5_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) this
  have ht0 : 0 < t := sub_pos.mpr hu1
  have ht_ub : t ≤ 25 / 64 := by dsimp only [t]; linarith
  set v := Real.sqrt t
  have hv0 : 0 < v := Real.sqrt_pos.mpr ht0
  have hv2 : v ^ 2 = t := Real.sq_sqrt ht0.le
  have hv58 : v ≤ 5 / 8 :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) (by rw [hv2]; linarith)
  have hvinv : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr (by linarith)
  have huinv : 1 ≤ u⁻¹ := (one_le_inv₀ (by linarith)).mpr hu1.le
  have h1t : 0 < 1 - t := by dsimp only [t]; linarith
  have hX_lb : 2 * t / (2 - t) ≤ X := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add huinv
    rw [Real.log_inv] at h
    have heq : 2 * (u⁻¹ - 1) / (u⁻¹ + 1) = 2 * t / (2 - t) := by
      have hu_ne : u ≠ 0 := by linarith
      dsimp only [t]; field_simp; ring
    dsimp only [X]; linarith
  have hX_ub : X ≤ t * (2 - t) / (2 * (1 - t)) := by
    have h := InformationTheory.log_le_sq_sub_div_two huinv
    rw [Real.log_inv] at h
    have heq : ((u⁻¹) ^ 2 - 1) / (2 * u⁻¹) = t * (2 - t) / (2 * (1 - t)) := by
      have hu_ne : u ≠ 0 := by linarith
      dsimp only [t]; field_simp [hu_ne]; ring
    dsimp only [X]; linarith
  have hZ_lb : 2 * (1 - t) / (3 - t) ≤ Z := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add (by linarith : 1 ≤ 1 + u)
    have heq : 2 * ((1 + u) - 1) / ((1 + u) + 1) = 2 * (1 - t) / (3 - t) := by
      dsimp only [t]; ring_nf
    dsimp only [Z]; linarith
  have hZ_ub : Z ≤ (1 - t) * (7 - t) / (2 * (5 - 2 * t)) := by
    have h := InformationTheory.log_one_add_le_pade (by linarith : 0 ≤ u)
    have heq : u * (6 + u) / (6 + 4 * u) = (1 - t) * (7 - t) / (2 * (5 - 2 * t)) := by
      dsimp only [t]; ring_nf
    dsimp only [Z]; linarith
  have hY_lb : 4 * (1 - v) / (1 + v) ≤ Y := by
    have h := InformationTheory.log_ge_two_mul_sub_div_add hvinv
    have hY_eq : Y = 2 * Real.log v⁻¹ := by
      rw [show Y = -Real.log (v ^ 2) by simp [Y, t, hv2], Real.log_pow, Real.log_inv]; ring
    have heq : 2 * (2 * (v⁻¹ - 1) / (v⁻¹ + 1)) = 4 * (1 - v) / (1 + v) := by
      have hv_ne : v ≠ 0 := hv0.ne'; field_simp; ring
    linarith
  set X_lb := 2 * t / (2 - t); set X_ub := t * (2 - t) / (2 * (1 - t))
  set Z_lb := 2 * (1 - t) / (3 - t); set Z_ub := (1 - t) * (7 - t) / (2 * (5 - 2 * t))
  set Y_lb := 4 * (1 - v) / (1 + v)
  have hX_lb_nn : 0 ≤ X_lb := div_nonneg (by positivity) (by linarith)
  have hZ_lb_nn : 0 ≤ Z_lb := div_nonneg (by positivity) (by linarith)
  have hY_lb_nn : 0 ≤ Y_lb := div_nonneg (by linarith) (by positivity)
  have hB_Z : 0 ≤ 4 * (2 - t) * (1 - t) * X_lb - t * (2 - t) ^ 2 := by
    have heq : 4 * (2 - t) * (1 - t) * X_lb - t * (2 - t) ^ 2 =
        t * (4 - 4 * t - t ^ 2) := by
      dsimp only [X_lb]; field_simp [show 2 - t ≠ 0 by linarith]; ring
    rw [heq]; exact mul_nonneg ht0.le (by nlinarith)
  have hB_Z' : 0 ≤ 4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2 := by nlinarith [hX_lb]
  have hB_X : 0 ≤ 2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t) := by
    have heq : 2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t) =
        t * (1 - t) * (2 + 3 * t) := by
      dsimp only [X_lb]; field_simp [show 2 - t ≠ 0 by linarith]; ring
    rw [heq]; positivity
  set B2_lb := Z_lb * (4 * (2 - t) * (1 - t) * X_lb - t * (2 - t) ^ 2) +
    X_lb * (2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t))
  have hB2_lb : B2_lb ≤ B2 := by
    have h2t1t : 0 ≤ (2 - t) * (1 - t) := mul_nonneg (by linarith) h1t.le
    have h1a : Z_lb * (4 * (2 - t) * (1 - t) * X_lb - t * (2 - t) ^ 2) ≤
        Z_lb * (4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hZ_lb_nn
      nlinarith [mul_le_mul_of_nonneg_left hX_lb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h2t1t)]
    have h1b : X_lb * (2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t)) ≤
        X * (2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t)) := by
      have hX_nn : 0 ≤ X := hX_lb_nn.trans hX_lb
      have hmid : 2 * (2 - t) * (1 - t) * X_lb - t * (1 - t) * (2 - 3 * t) ≤
          2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t) := by
        nlinarith [mul_le_mul_of_nonneg_left hX_lb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2t1t)]
      exact mul_le_mul hX_lb hmid hB_X hX_nn
    have h2 : Z_lb * (4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2) +
        X * (2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t)) ≤ B2 := by
      dsimp only [B2]
      exact add_le_add (mul_le_mul_of_nonneg_right hZ_lb hB_Z') le_rfl
    exact (add_le_add h1a h1b).trans h2
  have hB2_lb_nn : 0 ≤ B2_lb := by
    dsimp only [B2_lb]; exact add_nonneg (mul_nonneg hZ_lb_nn hB_Z) (mul_nonneg hX_lb_nn hB_X)
  set C2_lb := -(1 - t) * (2 - t) ^ 2 * X_ub * Z_ub - 2 * (1 - t) ^ 3 * X_ub ^ 2 -
    2 * (1 - t) * (2 - t) * X_ub ^ 2 * Z_ub
  have hC2_lb : C2_lb ≤ C2 := by
    have hX_nn : 0 ≤ X := hX_lb_nn.trans hX_lb
    have hZ_nn : 0 ≤ Z := hZ_lb_nn.trans hZ_lb
    have hXZ : X * Z ≤ X_ub * Z_ub := mul_le_mul hX_ub hZ_ub hZ_nn (hX_nn.trans hX_ub)
    have hX2 : X ^ 2 ≤ X_ub ^ 2 := pow_le_pow_left₀ hX_nn hX_ub 2
    have hX2Z : X ^ 2 * Z ≤ X_ub ^ 2 * Z_ub := mul_le_mul hX2 hZ_ub hZ_nn (sq_nonneg X_ub)
    have h2t : 0 ≤ 2 - t := by linarith
    have k1 : 0 ≤ (1 - t) * (2 - t) ^ 2 := by positivity
    have k2 : 0 ≤ 2 * (1 - t) ^ 3 := by positivity
    have k3 : 0 ≤ 2 * (1 - t) * (2 - t) := by positivity
    have m1 := mul_le_mul_of_nonneg_left hXZ k1
    have m2 := mul_le_mul_of_nonneg_left hX2 k2
    have m3 := mul_le_mul_of_nonneg_left hX2Z k3
    dsimp only [C2, C2_lb]; linarith
  have hquad_step : t ^ 3 * Y_lb ^ 2 + B2_lb * Y_lb + C2_lb ≤ t ^ 3 * Y ^ 2 + B2 * Y + C2 := by
    have hY_sq : Y_lb ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY_lb_nn hY_lb 2
    have hBY : B2_lb * Y_lb ≤ B2 * Y :=
      mul_le_mul hB2_lb hY_lb hY_lb_nn (hB2_lb_nn.trans hB2_lb)
    nlinarith [pow_nonneg ht0.le 3]
  have ht3 : 0 < 3 - t := by linarith
  have ht2 : 0 < 2 - t := by linarith
  have ht5 : 0 < 5 - 2 * t := by linarith
  have hden_pos : 0 < (1 + v) ^ 2 * (3 - t) * (2 - t) * 8 * (5 - 2 * t) := by positivity
  have hid := sawinRatio_deriv2_num_nonneg_alg v t hv2 (by linarith) ht3.ne' ht2.ne' h1t.ne' ht5.ne'
  exact (nonneg_of_mul_nonneg_left (hid ▸ mul_nonneg (by positivity) (csMPure_nonneg hv0.le hv58))
    hden_pos).trans hquad_step

private lemma convexOn_sawinRatio :
    ConvexOn ℝ (Set.Ico ((Real.sqrt 5 - 1) / 2) 1) sawinRatio := by
  set a := (Real.sqrt 5 - 1) / 2
  have ha0 : 0 < a := by
    have hs5 : (1 : ℝ) < Real.sqrt 5 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    dsimp only [a]; linarith
  refine ConvexOn.congr ?_ fun y hy ↦ (sawinRatio_of_pos_of_lt_one (ha0.trans_le hy.1) hy.2).symm
  let f : ℝ → ℝ := fun y ↦ Real.binEntropy (y ^ 2) / Real.binEntropy y
  let f' : ℝ → ℝ := fun y ↦
    (2 * y * (2 * (-Real.log y) + Real.log (1 + y) - (-Real.log (1 - y))) * Real.binEntropy y -
      Real.binEntropy (y ^ 2) * (-Real.log y - (-Real.log (1 - y)))) / (Real.binEntropy y) ^ 2
  let f'' : ℝ → ℝ := fun y ↦
    let X := -Real.log y; let Y := -Real.log (1 - y); let Z := Real.log (1 + y)
    let t := 1 - y; let H := y * X + (1 - y) * Y
    let B2 := Z * (4 * (2 - t) * (1 - t) * X - t * (2 - t) ^ 2) +
      X * (2 * (2 - t) * (1 - t) * X - t * (1 - t) * (2 - 3 * t))
    let C2 := -(1 - t) * (2 - t) ^ 2 * X * Z - 2 * (1 - t) ^ 3 * X ^ 2 -
      2 * (1 - t) * (2 - t) * X ^ 2 * Z
    (t ^ 3 * Y ^ 2 + B2 * Y + C2) / (y * (1 + y) * H ^ 3)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico a 1) (f := f) (f' := f') (f'' := f'')
    ?_ ?_ ?_ ?_
  · exact ContinuousOn.div (Real.binEntropy_continuous.comp (continuous_pow 2)).continuousOn
      Real.binEntropy_continuous.continuousOn fun x hx ↦
      (Real.binEntropy_pos (ha0.trans_le hx.1) hx.2).ne'
  · intro x hx; rw [interior_Ico] at hx
    exact ((hasDerivAt_sawinRatio (ha0.trans hx.1) hx.2).congr_deriv (by
      dsimp only [f']
      rw [binEntropy_eq_log_terms x,
        binEntropy_sq_eq_log_terms (ha0.trans hx.1).le hx.2])).hasDerivWithinAt
  · intro x hx; rw [interior_Ico] at hx
    exact (hasDerivAt_sawinRatio_deriv (ha0.trans hx.1) hx.2).hasDerivWithinAt
  · intro x hx; rw [interior_Ico] at hx
    have hx0 : 0 < x := ha0.trans hx.1
    have hH : 0 < Real.binEntropy x := Real.binEntropy_pos hx0 hx.2
    dsimp only [f'']; rw [← binEntropy_eq_log_terms x]
    exact div_nonneg (sawinRatio_deriv2_num_nonneg hx.1.le hx.2) (by positivity)

/-- Lemma S2 of Sawin: for every `u₀ ∈ [(√5 - 1) / 2, 1)` and `v ∈ [0, 1]`, the tangent line to
`z ↦ binEntropy (z ^ 2) / binEntropy z` at `u₀` lies below `sawinRatio v`. -/
theorem sawinRatio_supporting_line {u₀ v : ℝ} (hu₀_ge : (Real.sqrt 5 - 1) / 2 ≤ u₀)
    (hu₀_lt : u₀ < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let X := -Real.log u₀; let Y := -Real.log (1 - u₀); let Z := Real.log (1 + u₀)
    let R0 := Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀
    let Rp0 := (2 * u₀ * (2 * X + Z - Y) * Real.binEntropy u₀ -
      Real.binEntropy (u₀ ^ 2) * (X - Y)) / (Real.binEntropy u₀) ^ 2
    R0 + Rp0 * (v - u₀) ≤ sawinRatio v := by
  intro X Y Z R0 Rp0
  set a := (Real.sqrt 5 - 1) / 2
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := by
    have hs5 : (1 : ℝ) < Real.sqrt 5 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [hs5_sq]; norm_num)
    dsimp only [a]; linarith
  have ha1 : a < 1 := by
    have hs5 : Real.sqrt 5 < 3 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hs5_sq]; norm_num)
    dsimp only [a]; linarith
  have hu₀_pos : 0 < u₀ := ha0.trans_le hu₀_ge
  have hH0 : 0 < Real.binEntropy u₀ := Real.binEntropy_pos hu₀_pos hu₀_lt
  have hd_u₀ : HasDerivAt sawinRatio Rp0 u₀ := by
    have hev : ∀ᶠ y in nhds u₀, sawinRatio y = Real.binEntropy (y ^ 2) / Real.binEntropy y := by
      filter_upwards [Ioo_mem_nhds hu₀_pos hu₀_lt] with y hy
      exact sawinRatio_of_pos_of_lt_one hy.1 hy.2
    refine ((hasDerivAt_sawinRatio hu₀_pos hu₀_lt).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Rp0]
    rw [binEntropy_eq_log_terms u₀, binEntropy_sq_eq_log_terms hu₀_pos.le hu₀_lt]
  have hR0 : sawinRatio u₀ = R0 := sawinRatio_of_pos_of_lt_one hu₀_pos hu₀_lt
  have hconv := convexOn_sawinRatio
  have htan_Ico : ∀ w ∈ Set.Ico a 1, R0 + Rp0 * (w - u₀) ≤ sawinRatio w := fun w hw ↦ by
    rcases lt_trichotomy w u₀ with hlt | rfl | hgt
    · have hs := hconv.slope_le_of_hasDerivAt hw ⟨hu₀_ge, hu₀_lt⟩ hlt hd_u₀
      rw [slope_def_field, hR0] at hs
      have hsub : 0 < u₀ - w := sub_pos.mpr hlt
      rw [div_le_iff₀ hsub] at hs; linarith
    · simp [hR0]
    · have hs := hconv.le_slope_of_hasDerivAt ⟨hu₀_ge, hu₀_lt⟩ hw hgt hd_u₀
      rw [slope_def_field, hR0] at hs
      have hsub : 0 < w - u₀ := sub_pos.mpr hgt
      rw [le_div_iff₀ hsub] at hs; linarith
  have hRp0_ge : R0 / u₀ ≤ Rp0 := by
    have hnum := InformationTheory.sawin_deriv_num_nonneg hu₀_ge hu₀_lt
    have hH_eq := binEntropy_eq_log_terms u₀
    have hH2_eq := binEntropy_sq_eq_log_terms hu₀_pos.le hu₀_lt
    have hid : Rp0 - R0 / u₀ =
        (2 * u₀ * X * (Z - (1 - u₀) * Y) + (1 - u₀) ^ 2 * Y * (Z - Y)) /
          (u₀ * (Real.binEntropy u₀) ^ 2) := by
      dsimp only [Rp0, R0]
      have hH_ne : Real.binEntropy u₀ ≠ 0 := hH0.ne'
      have hu_ne : u₀ ≠ 0 := hu₀_pos.ne'
      field_simp [hH_ne, hu_ne]
      rw [hH2_eq, hH_eq]
      ring
    rw [← sub_nonneg, hid]; exact div_nonneg hnum (by positivity)
  have hintercept : R0 - Rp0 * u₀ ≤ 0 := by linarith [(div_le_iff₀ hu₀_pos).mp hRp0_ge]
  rcases eq_or_lt_of_le hv1 with rfl | hv_lt1
  · have htend_seq : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hlim_tan : Filter.Tendsto (fun n : ℕ ↦ R0 + Rp0 * ((1 - 1 / ((n : ℝ) + 2)) - u₀))
        Filter.atTop (nhds (R0 + Rp0 * (1 - u₀))) :=
      Filter.Tendsto.add tendsto_const_nhds
        (Filter.Tendsto.mul tendsto_const_nhds (htend_seq.sub tendsto_const_nhds))
    have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
        R0 + Rp0 * ((1 - 1 / ((n : ℝ) + 2)) - u₀) ≤ 2 := by
      filter_upwards [htend_seq.eventually (Ioi_mem_nhds ha1)] with n hn
      set w := 1 - 1 / ((n : ℝ) + 2)
      have hw0 : 0 < w := ha0.trans hn
      have hw1 : w < 1 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp only [w]; linarith
      have hsaw_le2 : sawinRatio w ≤ 2 := by
        rw [sawinRatio_of_pos_of_lt_one hw0 hw1, div_le_iff₀ (Real.binEntropy_pos hw0 hw1)]
        have h1w : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
        rw [binEntropy_eq_log_terms w, binEntropy_eq_log_terms (w ^ 2), Real.log_pow, h1w,
          Real.log_mul (sub_pos.mpr hw1).ne' (by linarith)]
        push_cast
        have hlogw : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1.le
        have hlog1w : Real.log (1 - w) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        have hlog1pw : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
        have hdiff : 2 * (w * -Real.log w + (1 - w) * -Real.log (1 - w)) -
            (w ^ 2 * -(2 * Real.log w) +
              (1 - w) * (1 + w) * -(Real.log (1 - w) + Real.log (1 + w))) =
            2 * w * (1 - w) * (-Real.log w) + (1 - w) ^ 2 * (-Real.log (1 - w)) +
              (1 - w) * (1 + w) * Real.log (1 + w) := by ring
        have hnn : 0 ≤ 2 * w * (1 - w) * (-Real.log w) + (1 - w) ^ 2 * (-Real.log (1 - w)) +
            (1 - w) * (1 + w) * Real.log (1 + w) := by
          have hw1' : 0 ≤ 1 - w := sub_nonneg.mpr hw1.le
          have h1 : 0 ≤ -Real.log w := neg_nonneg.mpr hlogw
          have h2 : 0 ≤ -Real.log (1 - w) := neg_nonneg.mpr hlog1w
          positivity
        linarith
      exact (htan_Ico w ⟨hn.le, hw1⟩).trans hsaw_le2
    have hle2 := le_of_tendsto hlim_tan h_ev
    simpa only [sawinRatio, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, le_rfl] using hle2
  · by_cases hv_ge : a ≤ v
    · exact htan_Ico v ⟨hv_ge, hv_lt1⟩
    · have hv_lt_a : v < a := lt_of_not_ge hv_ge
      rcases eq_or_lt_of_le hv0 with rfl | hv_pos
      · simpa [sawinRatio] using hintercept
      · let φ := (1 + Real.sqrt 5) / 2
        have hgold := InformationTheory.binEntropy_sq_ge_goldenRatio_mul_binEntropy hv0 hv1
        have hRv : φ * v ≤ sawinRatio v := by
          rw [sawinRatio_of_pos_of_lt_one hv_pos hv_lt1,
            le_div_iff₀ (Real.binEntropy_pos hv_pos hv_lt1)]
          dsimp only [φ]; linarith
        have hφ_a : φ * a = 1 := by
          dsimp only [φ, a]
          calc ((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2)
              = 1 + 1 / 4 * ((Real.sqrt 5) ^ 2 - 5) := by ring
            _ = 1 := by rw [hs5_sq]; ring
        have ha_sq : a ^ 2 = 1 - a := by
          dsimp only [a]
          calc ((Real.sqrt 5 - 1) / 2) ^ 2
              = 1 - (Real.sqrt 5 - 1) / 2 + 1 / 4 * ((Real.sqrt 5) ^ 2 - 5) := by ring
            _ = 1 - (Real.sqrt 5 - 1) / 2 := by rw [hs5_sq]; ring
        have hRa : sawinRatio a = φ * a := by
          rw [sawinRatio_of_pos_of_lt_one ha0 ha1, ha_sq, Real.binEntropy_one_sub,
            div_self (Real.binEntropy_pos ha0 ha1).ne', hφ_a]
        have htan_a : R0 + Rp0 * (a - u₀) ≤ φ * a := hRa ▸ htan_Ico a ⟨le_rfl, ha1⟩
        have hw : 0 ≤ v / a ∧ v / a ≤ 1 := ⟨div_nonneg hv0 ha0.le, (div_le_one ha0).mpr hv_lt_a.le⟩
        have hid_lhs : R0 + Rp0 * (v - u₀) =
            (1 - v / a) * (R0 - Rp0 * u₀) + (v / a) * (R0 + Rp0 * (a - u₀)) := by
          field_simp [ha0.ne']; ring
        have hid_rhs : φ * v = (1 - v / a) * 0 + (v / a) * (φ * a) := by
          field_simp [ha0.ne']; ring
        have hlin : R0 + Rp0 * (v - u₀) ≤ φ * v := by
          rw [hid_lhs, hid_rhs]
          exact add_le_add (mul_le_mul_of_nonneg_left hintercept (by linarith [hw.2]))
            (mul_le_mul_of_nonneg_left htan_a hw.1)
        exact hlin.trans hRv

end SawinSupportingLine

end Papers.arxiv_2411_03451
