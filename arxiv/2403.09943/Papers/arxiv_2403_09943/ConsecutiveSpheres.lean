module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of a Ball in a
   Hypercube", arXiv:2403.09943, https://arxiv.org/abs/2403.09943v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09943.LayerCriterion

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive-Sphere Subposets, Sphere-Width Monotonicity, and Even-Sphere Width Bounds

This module formalizes the consecutive-sphere KLYM structure, sphere-width monotonicity below the
midpoint, and the ball-width upper bounds from Sections 2–3 of Kada Williams, *"The Width of a Ball
in a Hypercube"* (`arXiv:2403.09943`), under standard Lean axioms:

1. **Consecutive-sphere subposet `twoSpheres p q r = sphere p q r ∪ sphere p q (r - 1)`**: exact
   strict point height `strictPointHeight x = x.1.card - max (p - r) (r - 1 - p)`, parity
   separation of sublayers across `S_r[p,q]` and `S_{r-1}[p,q]`, the KLYM property
   `IsKlymPoset ↥(twoSpheres p q r)`, and the exact width identity
   `antichainWidth ↥(twoSpheres p q r) = max (antichainWidth ↥(sphere p q r))
   (antichainWidth ↥(sphere p q (r - 1)))`.
2. **Peak-index bounds and monotonicity of sphere width for `2 * r ≤ p + q`**: half-range bounds
   `2 * spherePeakJ p q r ≤ q + 1` and `2 * spherePeakI p q r ≤ p`, one-step and multi-step
   monotonicity of `antichainWidth ↥(sphere p q r)` up to `(p + q) / 2`, and the collapse
   `antichainWidth ↥(twoSpheres p q r) = antichainWidth ↥(sphere p q r)`.
3. **Ball-width upper bounds for `2 * r ≤ p + q`**: both the tighter step-2 bound
   `w(B_r[p,q]) ≤ ∑_{t=0}^{⌊r/2⌋} w(S_{r-2t}[p,q])` obtained directly by inducting by `2` on
   `B_r = B_{r-2} ∪ (S_r ∪ S_{r-1})`, and — via complement symmetry `w(S_{p+q-k}) = w(S_k)` and
   midpoint comparisons at `2 * r = p + q` — the literal displayed even-sphere sum bound
   `w(B_r[p,q]) ≤ ∑_{m=0}^r w(S_{2m}[p,q])`.

## Main declarations

- `Papers.arxiv_2403_09943.twoSpheres`,
  `Papers.arxiv_2403_09943.strictPointHeight_twoSpheres_eq`,
  `Papers.arxiv_2403_09943.instIsKlymPosetTwoSpheres`,
  `Papers.arxiv_2403_09943.antichainWidth_twoSpheres_eq_max`: consecutive-sphere subposet, exact
  point height, KLYM instance, and exact antichain width.
- `Papers.arxiv_2403_09943.two_mul_spherePeakJ_le`,
  `Papers.arxiv_2403_09943.two_mul_spherePeakI_le`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_le_succ`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_mono`,
  `Papers.arxiv_2403_09943.antichainWidth_twoSpheres_eq`: peak-index half-bounds, sphere-width
  monotonicity below `(p + q) / 2`, and consecutive-sphere width collapse.
- `Papers.arxiv_2403_09943.sphereComplOrderIso`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_symm`,
  `Papers.arxiv_2403_09943.antichainWidth_ball_le_sum_step2`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_midpoint_one_le`,
  `Papers.arxiv_2403_09943.antichainWidth_sphere_midpoint_add_le`,
  `Papers.arxiv_2403_09943.sum_antichainWidth_sphere_step2_le_evenSpheres`,
  `Papers.arxiv_2403_09943.antichainWidth_ball_le_sum_evenSpheres`: sphere complement symmetry,
  step-2 ball-width bound, midpoint sphere inequalities, and literal even-sphere ball-width bound.

## Source correspondence

- `main.tex` (`arXiv:2403.09943`):
  - Section 2 monotonicity remark (`main.tex:175`) and Theorem proof (`main.tex:186-188`):
    `two_mul_spherePeakJ_le`, `two_mul_spherePeakI_le`, `antichainWidth_sphere_le_succ`,
    `antichainWidth_sphere_mono`, `twoSpheres`, `strictPointHeight_twoSpheres_eq`,
    `instIsKlymPosetTwoSpheres`, `antichainWidth_twoSpheres_eq_max`,
    `antichainWidth_twoSpheres_eq`.
  - Theorem first statement and proof (`main.tex:179-181`, `186-188`):
    `antichainWidth_ball_le_sum_step2`, `antichainWidth_sphere_symm`,
    `antichainWidth_sphere_midpoint_one_le`, `antichainWidth_sphere_midpoint_add_le`,
    `sum_antichainWidth_sphere_step2_le_evenSpheres`, `antichainWidth_ball_le_sum_evenSpheres`.

## Formalization Notes

- In the Theorem (`main.tex:180-181`), the displayed upper bound writes
  $w(B_r) \le w(S_{2r}) + w(S_{2r-2}) + w(S_{2r-4}) + \dots$, whereas inducting by `2` on
  $B_r = B_{r-2} \cup (S_r \cup S_{r-1})$ in the proof (`main.tex:188`) directly yields the tighter
  step-2 sum $w(B_r) \le w(S_r) + w(S_{r-2}) + w(S_{r-4}) + \dots$
  (`antichainWidth_ball_le_sum_step2`). Using complement symmetry $w(S_{p+q-k}) = w(S_k)$ and
  midpoint binomial bounds when $2r = p + q$, the literal displayed even-sphere sum also holds for
  all $2r \le p + q$ (`antichainWidth_ball_le_sum_evenSpheres`).
-/

public section

namespace Papers.arxiv_2403_09943

open Finset Order

/-! ### Consecutive-sphere subposet `twoSpheres p q r` and its KLYM property -/

section TwoSpheresKlym

/-- The union $S_r[p, q] \cup S_{r-1}[p, q]$ of two consecutive spheres centered at `[p]` in
`Finset (Fin p ⊕ Fin q)` (coinciding with `sphere p q 0` when `r = 0`). -/
def twoSpheres (p q r : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  sphere p q r ∪ sphere p q (r - 1)

/-- Definitional characterization of `twoSpheres`. -/
theorem twoSpheres_def (p q r : ℕ) :
    twoSpheres p q r = sphere p q r ∪ sphere p q (r - 1) := by
  unfold twoSpheres; rfl

/-- Membership characterization for `twoSpheres p q r` in terms of `removedCount + addedCount`. -/
@[simp, grind =] theorem mem_twoSpheres_iff {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)} :
    s ∈ twoSpheres p q r ↔
      removedCount p q s + addedCount p q s = r ∨
        removedCount p q s + addedCount p q s = r - 1 := by
  simp [twoSpheres_def]

/-- At radius `0`, `twoSpheres p q 0` coincides with `sphere p q 0`. -/
@[simp] theorem twoSpheres_zero (p q : ℕ) : twoSpheres p q 0 = sphere p q 0 := by
  simp [twoSpheres_def]

/-- Two-step decomposition of `ball p q (r + 2)` in terms of `twoSpheres p q (r + 2)`. -/
theorem ball_add_two_eq_union_twoSpheres (p q r : ℕ) :
    ball p q (r + 2) = ball p q r ∪ twoSpheres p q (r + 2) := by
  rw [twoSpheres_def]
  exact ball_add_two_eq_union p q r

/-- `twoSpheres p q r` is invariant under `permAct σ`. -/
theorem permAct_mem_twoSpheres_iff {p q r : ℕ}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {s : Finset (Fin p ⊕ Fin q)} :
    permAct σ s ∈ twoSpheres p q r ↔ s ∈ twoSpheres p q r := by
  simp

private lemma minCard_le_of_mem_twoSpheres {p q r : ℕ} {s : Finset (Fin p ⊕ Fin q)}
    (hs : s ∈ twoSpheres p q r) :
    max (p - r) (r - 1 - p) ≤ s.card := by
  have hsm := mem_twoSpheres_iff.mp hs
  have hrc := removedCount_le p q s
  rw [card_eq_sub_add p q s]
  omega

/-- Exact formula for `Order.strictPointHeight` in `↥(twoSpheres p q r)`:
`strictPointHeight x = x.1.card - max (p - r) (r - 1 - p)`. -/
theorem strictPointHeight_twoSpheres_eq {p q r : ℕ} (x : ↥(twoSpheres p q r)) :
    strictPointHeight x = x.1.card - max (p - r) (r - 1 - p) := by
  let m := max (p - r) (r - 1 - p)
  let d : ↥(twoSpheres p q r) → ℕ := fun y ↦ y.1.card - m
  have hd_lt : ∀ {u v : ↥(twoSpheres p q r)}, u < v → d u < d v := fun {u v} huv ↦ by
    have hcard : u.1.card < v.1.card := Finset.card_lt_card huv
    have hmu : m ≤ u.1.card := minCard_le_of_mem_twoSpheres u.2
    dsimp only [d]
    omega
  apply le_antisymm
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    let g : Fin (strictPointHeight x) → Fin (d x) := fun i ↦ ⟨d (f i), hd_lt (hlt i)⟩
    have hg : StrictMono g := fun _ _ hij ↦ hd_lt (hf hij)
    simpa [d, m] using Fintype.card_le_of_injective g hg.injective
  · suffices hgen : ∀ n : ℕ, ∀ y : ↥(twoSpheres p q r), n ≤ d y → n ≤ strictPointHeight y from
      hgen _ x le_rfl
    intro n
    induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro y hy
      have hym := mem_twoSpheres_iff.mp y.2
      have hyp := removedCount_le p q y.1
      have hy_card := card_eq_sub_add p q y.1
      rcases hym with hr_eq | hr1_eq
      · have had_pos : 0 < addedCount p q y.1 := by
          dsimp only [d, m] at hy
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (addedCount_def p q y.1 ▸ had_pos)
        have hb_mem : Sum.inr b ∈ y.1 := mem_addedElems_iff.mp hb
        let zS : Finset (Fin p ⊕ Fin q) := y.1.erase (Sum.inr b)
        have hz_rem : removedElems p q zS = removedElems p q y.1 := by
          ext a; simp [zS]
        have hz_add : addedElems p q zS = (addedElems p q y.1).erase b := by
          ext b'; simp [zS, Finset.mem_erase]
        have hz_rc : removedCount p q zS = removedCount p q y.1 := by
          rw [removedCount_def, removedCount_def, hz_rem]
        have hz_ac : addedCount p q zS = addedCount p q y.1 - 1 := by
          rw [addedCount_def, addedCount_def, hz_add, Finset.card_erase_of_mem hb]
        have hz_mem : zS ∈ twoSpheres p q r := mem_twoSpheres_iff.mpr (Or.inr (by omega))
        let z : ↥(twoSpheres p q r) := ⟨zS, hz_mem⟩
        have hzy : z < y := Finset.erase_ssubset hb_mem
        have hz_card : zS.card = y.1.card - 1 := Finset.card_erase_of_mem hb_mem
        have hdz : n ≤ d z := by
          dsimp only [d, z] at hy ⊢
          omega
        have hih := ih z hdz
        have hst := strictPointHeight_strict_mono hzy
        omega
      · have hrm_lt : removedCount p q y.1 < p := by
          dsimp only [d, m] at hy
          omega
        have hcomp_pos : 0 < (Finset.univ \ removedElems p q y.1).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, ← removedCount_def]
          omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hcomp_pos
        have ha_not : a ∉ removedElems p q y.1 := (Finset.mem_sdiff.mp ha).2
        have ha_mem : Sum.inl a ∈ y.1 := by
          by_contra hna
          exact ha_not (mem_removedElems_iff.mpr hna)
        let zS : Finset (Fin p ⊕ Fin q) := y.1.erase (Sum.inl a)
        have hz_rem : removedElems p q zS = insert a (removedElems p q y.1) := by
          ext a'
          simp only [mem_removedElems_iff, zS, Finset.mem_erase, Sum.inl.injEq, ne_eq,
            Finset.mem_insert, not_and]
          by_cases haa' : a' = a
          · subst haa'; simp
          · simp [haa']
        have hz_add : addedElems p q zS = addedElems p q y.1 := by
          ext b; simp [zS]
        have hz_rc : removedCount p q zS = removedCount p q y.1 + 1 := by
          rw [removedCount_def, removedCount_def, hz_rem, Finset.card_insert_of_notMem ha_not]
        have hz_ac : addedCount p q zS = addedCount p q y.1 := by
          rw [addedCount_def, addedCount_def, hz_add]
        have hr_pos : 1 ≤ r := by
          dsimp only [d, m] at hy
          omega
        have hz_mem : zS ∈ twoSpheres p q r := mem_twoSpheres_iff.mpr (Or.inl (by omega))
        let z : ↥(twoSpheres p q r) := ⟨zS, hz_mem⟩
        have hzy : z < y := Finset.erase_ssubset ha_mem
        have hz_card : zS.card = y.1.card - 1 := Finset.card_erase_of_mem ha_mem
        have hdz : n ≤ d z := by
          dsimp only [d, z] at hy ⊢
          omega
        have hih := ih z hdz
        have hst := strictPointHeight_strict_mono hzy
        omega

private lemma same_sublayer_of_heightLayer_twoSpheres {p q r h : ℕ}
    {x y : ↥(twoSpheres p q r)} (hx : x ∈ heightLayer ↥(twoSpheres p q r) h)
    (hy : y ∈ heightLayer ↥(twoSpheres p q r) h) :
    removedCount p q x.1 = removedCount p q y.1 ∧
      addedCount p q x.1 = addedCount p q y.1 := by
  have hxh := mem_heightLayer_iff.mp hx
  have hyh := mem_heightLayer_iff.mp hy
  rw [strictPointHeight_twoSpheres_eq] at hxh hyh
  have hmx := minCard_le_of_mem_twoSpheres x.2
  have hmy := minCard_le_of_mem_twoSpheres y.2
  have hcard : x.1.card = y.1.card := by omega
  rw [card_eq_sub_add p q x.1, card_eq_sub_add p q y.1] at hcard
  have hxm := mem_twoSpheres_iff.mp x.2
  have hym := mem_twoSpheres_iff.mp y.2
  have hxp := removedCount_le p q x.1
  have hyp := removedCount_le p q y.1
  omega

private lemma exists_fullHeight_chain {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (huniv : (Finset.univ : Finset P).Nonempty) :
    ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧
      ∀ h, (heightLayer P h).Nonempty → (C ∩ heightLayer P h).Nonempty := by
  obtain ⟨yTop, _, hyTop_max⟩ := Finset.exists_max_image Finset.univ strictPointHeight huniv
  let H := strictPointHeight yTop
  obtain ⟨f, hlt_top, hf_mono⟩ := exists_strictMono_lt_strictPointHeight yTop
  have hf_low : ∀ k : Fin H, k.1 ≤ strictPointHeight (f k) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < H := Nat.lt_of_succ_lt hk
      have hstep := strictPointHeight_strict_mono
        (hf_mono (show (⟨k, hk'⟩ : Fin H) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k))
      have hprev := ih hk'
      dsimp only [Fin.val_mk] at hprev ⊢
      omega
  have hf_up : ∀ d : ℕ, ∀ k : Fin H, k.1 + d < H →
      strictPointHeight (f k) + d + 1 ≤ H := by
    intro d
    induction d with
    | zero =>
      intro k _
      have hstep := strictPointHeight_strict_mono (hlt_top k)
      omega
    | succ d ih =>
      intro k hkd
      let k1 : Fin H := ⟨k.1 + 1, by omega⟩
      have hstep := strictPointHeight_strict_mono
        (hf_mono (show k < k1 from Nat.lt_succ_self k.1))
      have hnext := ih k1 (by dsimp [k1]; omega)
      omega
  have hf_ht : ∀ k : Fin H, strictPointHeight (f k) = k.1 := fun k ↦ by
    have h1 := hf_low k
    have h2 := hf_up (H - 1 - k.1) k (by omega)
    omega
  let C : Finset P := insert yTop (Finset.univ.image f)
  refine ⟨C, ?_, ?_⟩
  · intro u hu v hv hne
    simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hu hv
    rcases hu with rfl | ⟨a, rfl⟩ <;> rcases hv with rfl | ⟨b, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inr (hlt_top b).le
    · exact Or.inl (hlt_top a).le
    · rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (hf_mono hab).le
      · exact (hne rfl).elim
      · exact Or.inr (hf_mono hba).le
  · intro h ⟨z, hz⟩
    have hz_ht : strictPointHeight z = h := mem_heightLayer_iff.mp hz
    have hh_le : h ≤ H := hz_ht ▸ hyTop_max z (Finset.mem_univ z)
    rcases eq_or_lt_of_le hh_le with rfl | hh_lt
    · exact ⟨yTop, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, mem_heightLayer_iff.mpr rfl⟩⟩
    · refine ⟨f ⟨h, hh_lt⟩, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨h, hh_lt⟩, Finset.mem_univ _, rfl⟩),
        mem_heightLayer_iff.mpr (hf_ht ⟨h, hh_lt⟩)⟩⟩

private def permActOrderIso {p q : ℕ} {S : Finset (Finset (Fin p ⊕ Fin q))}
    (σ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (hinv : ∀ s, permAct σ s ∈ S ↔ s ∈ S) : ↥S ≃o ↥S where
  toEquiv := (permAct σ).toEquiv.subtypeEquiv fun s ↦ (hinv s).symm
  map_rel_iff' := (permAct σ).map_rel_iff

/-- Every consecutive-sphere union `↥(twoSpheres p q r)` has the KLYM property. -/
instance instIsKlymPosetTwoSpheres (p q r : ℕ) : IsKlymPoset ↥(twoSpheres p q r) := by
  refine isKlymPoset_of_exists_chain_of_forall_exists_orderIso exists_fullHeight_chain
    fun h x hx y hy ↦ ?_
  obtain ⟨hrc, hac⟩ := same_sublayer_of_heightLayer_twoSpheres hx hy
  have hxS : x.1 ∈ sublayer p q (removedCount p q x.1) (addedCount p q x.1) :=
    mem_sublayer_iff.mpr ⟨rfl, rfl⟩
  have hyS : y.1 ∈ sublayer p q (removedCount p q x.1) (addedCount p q x.1) :=
    mem_sublayer_iff.mpr ⟨hrc.symm, hac.symm⟩
  obtain ⟨σ, hσ⟩ := exists_permAct_eq hxS hyS
  exact ⟨permActOrderIso σ (fun _ ↦ permAct_mem_twoSpheres_iff σ), Subtype.ext hσ⟩

/-- Every consecutive-sphere union `↥(twoSpheres p q r)` satisfies
`antichainWidth = maxHeightLayerCard`. -/
theorem antichainWidth_twoSpheres_eq_maxHeightLayerCard (p q r : ℕ) :
    antichainWidth ↥(twoSpheres p q r) = maxHeightLayerCard ↥(twoSpheres p q r) :=
  antichainWidth_eq_maxHeightLayerCard_of_isKlymPoset

private lemma antichainWidth_subtype_mono {P : Type*} [PartialOrder P] {s t : Finset P}
    (hst : s ⊆ t) : antichainWidth ↥s ≤ antichainWidth ↥t := by
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth ↥s
  let emb : ↥s ↪ ↥t :=
    ⟨fun x ↦ ⟨x.1, hst x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hB : IsAntichain (· ≤ ·) ((A.map emb : Finset ↥t) : Set ↥t) := by
    rintro _ hx _ hy hne hle
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hA ha hb (fun h ↦ hne (congrArg emb h)) hle
  rw [← hcard, ← Finset.card_map emb]
  exact card_le_antichainWidth hB

private lemma card_sublayer_le_antichainWidth_sphere (p q i j : ℕ) :
    (sublayer p q i j).card ≤ antichainWidth ↥(sphere p q (i + j)) := by
  rcases le_or_gt (i + j) (p + q) with hle | hgt
  · rw [antichainWidth_sphere_eq_sublayer p q (i + j) hle]
    exact card_sublayer_le_spherePeak p q (i + j) i j hle rfl
  · have hemp : sublayer p q i j = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, sublayer_nonempty_iff]
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- For all `p, q, r : ℕ`, the antichain width of `↥(twoSpheres p q r)` equals the maximum of the
antichain widths of `↥(sphere p q r)` and `↥(sphere p q (r - 1))`. -/
theorem antichainWidth_twoSpheres_eq_max (p q r : ℕ) :
    antichainWidth ↥(twoSpheres p q r) =
      max (antichainWidth ↥(sphere p q r)) (antichainWidth ↥(sphere p q (r - 1))) := by
  apply le_antisymm
  · rw [antichainWidth_twoSpheres_eq_maxHeightLayerCard]
    obtain ⟨h, _, hcard⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(twoSpheres p q r)
    rw [← hcard]
    rcases (heightLayer ↥(twoSpheres p q r) h).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · let i := removedCount p q x₀.1
      let j := addedCount p q x₀.1
      have hsub_card : (heightLayer ↥(twoSpheres p q r) h).card ≤ (sublayer p q i j).card := by
        have himg : (heightLayer ↥(twoSpheres p q r) h).image Subtype.val ⊆ sublayer p q i j := by
          intro s hs
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hrc, hac⟩ := same_sublayer_of_heightLayer_twoSpheres hx hx₀
          exact mem_sublayer_iff.mpr ⟨hrc, hac⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card himg
      have hle_sph := hsub_card.trans (card_sublayer_le_antichainWidth_sphere p q i j)
      rcases mem_twoSpheres_iff.mp x₀.2 with hij | hij
      · exact hle_sph.trans (hij ▸ le_max_left _ _)
      · exact hle_sph.trans (hij ▸ le_max_right _ _)
  · rw [twoSpheres_def]
    exact max_le (antichainWidth_subtype_mono Finset.subset_union_left)
      (antichainWidth_subtype_mono Finset.subset_union_right)

end TwoSpheresKlym

/-! ### Peak-index bounds and monotonicity of sphere width up to the midpoint -/

section SphereWidthMonotonicity

/-- When `2 * r ≤ p + q`, the peak `addedCount` index satisfies `2 * spherePeakJ p q r ≤ q + 1`. -/
theorem two_mul_spherePeakJ_le (p q r : ℕ) (hr : 2 * r ≤ p + q) :
    2 * spherePeakJ p q r ≤ q + 1 := by
  let j₀ := spherePeakJ p q r
  have hmul : j₀ * (p + q + 2) ≤ (q + 1) * (r + 1) := by
    dsimp only [j₀]
    rw [spherePeakJ_def]
    exact Nat.div_mul_le_self _ _
  have h2 : (2 * j₀) * (p + q + 2) ≤ (q + 1) * (p + q + 2) := by
    calc
      (2 * j₀) * (p + q + 2) = 2 * (j₀ * (p + q + 2)) := by ring
      _ ≤ 2 * ((q + 1) * (r + 1)) := Nat.mul_le_mul_left 2 hmul
      _ = (q + 1) * (2 * r + 2) := by ring
      _ ≤ (q + 1) * (p + q + 2) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- When `2 * r ≤ p + q`, the peak `removedCount` index satisfies `2 * spherePeakI p q r ≤ p`. -/
theorem two_mul_spherePeakI_le (p q r : ℕ) (hr : 2 * r ≤ p + q) :
    2 * spherePeakI p q r ≤ p := by
  let j₀ := spherePeakJ p q r
  let i₀ := spherePeakI p q r
  have hij : i₀ + j₀ = r := spherePeakI_add_spherePeakJ p q r
  have hlt_mul : (q + 1) * (r + 1) < (p + q + 2) * (j₀ + 1) := by
    have hdiv := Nat.div_add_mod ((q + 1) * (r + 1)) (p + q + 2)
    have hmod := Nat.mod_lt ((q + 1) * (r + 1)) (by omega : 0 < p + q + 2)
    have hj₀_eq : ((q + 1) * (r + 1)) / (p + q + 2) = j₀ := (spherePeakJ_def p q r).symm
    rw [hj₀_eq] at hdiv
    nlinarith
  have hi_lt : (p + q + 2) * i₀ < (p + 1) * (r + 1) := by nlinarith
  have h2 : (p + q + 2) * (2 * i₀) < (p + q + 2) * (p + 1) := by
    calc
      (p + q + 2) * (2 * i₀) = 2 * ((p + q + 2) * i₀) := by ring
      _ < 2 * ((p + 1) * (r + 1)) := by omega
      _ = (p + 1) * (2 * r + 2) := by ring
      _ ≤ (p + 1) * (p + q + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (p + q + 2) * (p + 1) := mul_comm _ _
  have hlt_p1 : 2 * i₀ < p + 1 := Nat.lt_of_mul_lt_mul_left h2
  omega

private lemma choose_le_choose_succ_of_two_mul_lt {n a : ℕ} (ha : 2 * a < n) :
    n.choose a ≤ n.choose (a + 1) := by
  have hmul : n.choose a * (a + 1) ≤ n.choose (a + 1) * (a + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos a)

/-- One-step monotonicity of sphere width below the midpoint: when `2 * k < p + q`,
`antichainWidth ↥(sphere p q k) ≤ antichainWidth ↥(sphere p q (k + 1))`. -/
theorem antichainWidth_sphere_le_succ {p q k : ℕ} (hk : 2 * k < p + q) :
    antichainWidth ↥(sphere p q k) ≤ antichainWidth ↥(sphere p q (k + 1)) := by
  let i := spherePeakI p q k
  let j := spherePeakJ p q k
  have hij : i + j = k := spherePeakI_add_spherePeakJ p q k
  rw [antichainWidth_sphere_eq_sublayer p q k (by omega),
    antichainWidth_sphere_eq_sublayer p q (k + 1) (by omega)]
  have hhalf : 2 * i < p ∨ 2 * j < q := by omega
  rcases hhalf with hip | hjq
  · calc
      (sublayer p q i j).card = p.choose i * q.choose j := card_sublayer p q i j
      _ ≤ p.choose (i + 1) * q.choose j :=
          Nat.mul_le_mul_right _ (choose_le_choose_succ_of_two_mul_lt hip)
      _ = (sublayer p q (i + 1) j).card := (card_sublayer p q (i + 1) j).symm
      _ ≤ (sublayer p q (spherePeakI p q (k + 1)) (spherePeakJ p q (k + 1))).card :=
          card_sublayer_le_spherePeak p q (k + 1) (i + 1) j (by omega) (by omega)
  · calc
      (sublayer p q i j).card = p.choose i * q.choose j := card_sublayer p q i j
      _ ≤ p.choose i * q.choose (j + 1) :=
          Nat.mul_le_mul_left _ (choose_le_choose_succ_of_two_mul_lt hjq)
      _ = (sublayer p q i (j + 1)).card := (card_sublayer p q i (j + 1)).symm
      _ ≤ (sublayer p q (spherePeakI p q (k + 1)) (spherePeakJ p q (k + 1))).card :=
          card_sublayer_le_spherePeak p q (k + 1) i (j + 1) (by omega) (by omega)

/-- Monotonicity of sphere width up to the midpoint: for `r₁ ≤ r₂` and `2 * r₂ ≤ p + q`,
`antichainWidth ↥(sphere p q r₁) ≤ antichainWidth ↥(sphere p q r₂)`. -/
theorem antichainWidth_sphere_mono {p q r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : 2 * r₂ ≤ p + q) :
    antichainWidth ↥(sphere p q r₁) ≤ antichainWidth ↥(sphere p q r₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (Nat.le_add_right _ _) (by omega)).trans (antichainWidth_sphere_le_succ (by omega))

/-- When `2 * r ≤ p + q`, `↥(twoSpheres p q r)` has the same antichain width as
`↥(sphere p q r)`. -/
theorem antichainWidth_twoSpheres_eq {p q r : ℕ} (hr : 2 * r ≤ p + q) :
    antichainWidth ↥(twoSpheres p q r) = antichainWidth ↥(sphere p q r) := by
  rw [antichainWidth_twoSpheres_eq_max,
    max_eq_left (antichainWidth_sphere_mono (Nat.sub_le r 1) hr)]

end SphereWidthMonotonicity

/-! ### Sphere complement symmetry and ball-width upper bounds -/

section BallWidthBounds

private lemma removedCount_compl (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    removedCount p q sᶜ = p - removedCount p q s := by
  have hpart : removedElems p q sᶜ = Finset.univ \ removedElems p q s := by
    ext a
    simp
  rw [removedCount_def, hpart, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, ← removedCount_def]

private lemma addedCount_compl (p q : ℕ) (s : Finset (Fin p ⊕ Fin q)) :
    addedCount p q sᶜ = q - addedCount p q s := by
  have hpart : addedElems p q sᶜ = Finset.univ \ addedElems p q s := by
    ext b
    simp
  rw [addedCount_def, hpart, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, ← addedCount_def]

private lemma compl_mem_sphere_iff {p q k : ℕ} (hk : k ≤ p + q)
    {s : Finset (Fin p ⊕ Fin q)} :
    sᶜ ∈ sphere p q (p + q - k) ↔ s ∈ sphere p q k := by
  rw [mem_sphere_iff, mem_sphere_iff, removedCount_compl, addedCount_compl]
  have hrc := removedCount_le p q s
  have hac := addedCount_le p q s
  omega

/-- Order isomorphism `(↥(sphere p q k))ᵒᵈ ≃o ↥(sphere p q (p + q - k))` induced by set
complementation `s ↦ sᶜ` when `k ≤ p + q`. -/
def sphereComplOrderIso {p q k : ℕ} (hk : k ≤ p + q) :
    (↥(sphere p q k))ᵒᵈ ≃o ↥(sphere p q (p + q - k)) where
  toFun x := ⟨(OrderDual.ofDual x).1ᶜ, (compl_mem_sphere_iff hk).mpr (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨y.1ᶜ, by
    have hsub : p + q - (p + q - k) = k := by omega
    have hm := (compl_mem_sphere_iff (Nat.sub_le (p + q) k)).mpr y.2
    rwa [hsub] at hm⟩
  left_inv x := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (compl_compl _)
  right_inv y := Subtype.ext (compl_compl _)
  map_rel_iff' := fun {x y} ↦ by
    change (OrderDual.ofDual x).1ᶜ ⊆ (OrderDual.ofDual y).1ᶜ ↔
      (OrderDual.ofDual y).1 ⊆ (OrderDual.ofDual x).1
    exact Finset.compl_subset_compl

/-- Applying `sphereComplOrderIso hk` takes the set complement of the underlying subset. -/
@[simp, grind =] theorem sphereComplOrderIso_apply_coe {p q k : ℕ} (hk : k ≤ p + q)
    (x : (↥(sphere p q k))ᵒᵈ) :
    ((sphereComplOrderIso hk x).1 : Finset (Fin p ⊕ Fin q)) = (OrderDual.ofDual x).1ᶜ := by
  unfold sphereComplOrderIso; rfl

/-- Complement symmetry of sphere width: for `k ≤ p + q`,
`antichainWidth ↥(sphere p q (p + q - k)) = antichainWidth ↥(sphere p q k)`. -/
theorem antichainWidth_sphere_symm {p q k : ℕ} (hk : k ≤ p + q) :
    antichainWidth ↥(sphere p q (p + q - k)) = antichainWidth ↥(sphere p q k) :=
  ((antichainWidth_orderDual ↥(sphere p q k)).symm.trans
    (sphereComplOrderIso hk).antichainWidth_eq).symm

/-- Every radius-`0` sphere `↥(sphere p q 0)` has antichain width `1`. -/
@[simp] theorem antichainWidth_sphere_zero (p q : ℕ) :
    antichainWidth ↥(sphere p q 0) = 1 := by
  rw [antichainWidth_sphere_eq_choose p q 0 (Nat.zero_le _)]
  have hj0 : spherePeakJ p q 0 = 0 := by
    rw [spherePeakJ_def]
    exact Nat.div_eq_of_lt (by omega)
  have hi0 : spherePeakI p q 0 = 0 := by
    rw [spherePeakI_def, hj0]
  rw [hi0, hj0, Nat.choose_zero_right, Nat.choose_zero_right, mul_one]

/-- Step-2 sphere-width upper bound on `antichainWidth ↥(ball p q r)` when `2 * r ≤ p + q`:
`w(B_r[p, q]) ≤ ∑_{t=0}^{⌊r/2⌋} w(S_{r - 2t}[p, q])`. -/
theorem antichainWidth_ball_le_sum_step2 {p q r : ℕ} (hr : 2 * r ≤ p + q) :
    antichainWidth ↥(ball p q r) ≤
      ∑ t ∈ Finset.range (r / 2 + 1), antichainWidth ↥(sphere p q (r - 2 * t)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases r with _ | _ | r'
    · have h0 : ball p q 0 = sphere p q 0 := by ext s; simp
      rw [h0]
      simp
    · have h1 : ball p q 1 = twoSpheres p q 1 := by
        ext s
        simp only [mem_ball_iff, mem_twoSpheres_iff]
        omega
      rw [h1, antichainWidth_twoSpheres_eq hr]
      simp
    · change antichainWidth ↥(ball p q (r' + 2)) ≤
        ∑ t ∈ Finset.range ((r' + 2) / 2 + 1), antichainWidth ↥(sphere p q (r' + 2 - 2 * t))
      have hstep : antichainWidth ↥(ball p q (r' + 2)) ≤
          antichainWidth ↥(ball p q r') + antichainWidth ↥(twoSpheres p q (r' + 2)) :=
        Order.antichainWidth_subtype_le_add (ball_add_two_eq_union_twoSpheres p q r').subset
      rw [antichainWidth_twoSpheres_eq (r := r' + 2) (by omega)] at hstep
      have hih := ih r' (by omega) (by omega)
      have hdiv : (r' + 2) / 2 + 1 = (r' / 2 + 1) + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      have hsum_eq :
          (∑ k ∈ Finset.range (r' / 2 + 1),
            antichainWidth ↥(sphere p q (r' + 2 - 2 * (k + 1)))) =
          ∑ t ∈ Finset.range (r' / 2 + 1),
            antichainWidth ↥(sphere p q (r' - 2 * t)) :=
        Finset.sum_congr rfl fun t _ ↦ by
          have hsub : r' + 2 - 2 * (t + 1) = r' - 2 * t := by omega
          rw [hsub]
      rw [hsum_eq, Nat.mul_zero, Nat.sub_zero]
      omega

/-- Base midpoint bound at `r = 1` (`p + q = 2`):
`antichainWidth ↥(sphere p q 1) ≤ 2 * antichainWidth ↥(sphere p q 0)`. -/
theorem antichainWidth_sphere_midpoint_one_le {p q : ℕ} (hmid : p + q = 2) :
    antichainWidth ↥(sphere p q 1) ≤ 2 * antichainWidth ↥(sphere p q 0) := by
  rw [antichainWidth_sphere_zero, mul_one, antichainWidth_sphere_eq_choose p q 1 (by omega)]
  have hij := spherePeakI_add_spherePeakJ p q 1
  rcases eq_or_ne (spherePeakI p q 1) 0 with hi0 | hi1
  · have hj1 : spherePeakJ p q 1 = 1 := by omega
    rw [hi0, hj1, Nat.choose_zero_right, one_mul, Nat.choose_one_right]
    omega
  · have hi_eq : spherePeakI p q 1 = 1 := by omega
    have hj_eq : spherePeakJ p q 1 = 0 := by omega
    rw [hi_eq, hj_eq, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
    omega

private lemma mul_antichainWidth_sphere_pred_two_le {p q r : ℕ} (hr2 : 2 ≤ r)
    (hmid : 2 * r = p + q) :
    (r + 2) * antichainWidth ↥(sphere p q (r - 2)) ≤
      r * antichainWidth ↥(sphere p q (r - 1)) := by
  let u := spherePeakI p q (r - 2)
  let v := spherePeakJ p q (r - 2)
  have huv : u + v = r - 2 := spherePeakI_add_spherePeakJ p q (r - 2)
  have hup : u ≤ p := spherePeakI_le_p p q (r - 2) (by omega)
  have hvq : v ≤ q := spherePeakJ_le_q p q (r - 2) (by omega)
  let W₁ := antichainWidth ↥(sphere p q (r - 1))
  have hW₁_eq : W₁ = (sublayer p q (spherePeakI p q (r - 1)) (spherePeakJ p q (r - 1))).card :=
    antichainWidth_sphere_eq_sublayer p q (r - 1) (by omega)
  have hu_step : (p - u) * (sublayer p q u v).card ≤ (u + 1) * W₁ := by
    have hchoose := Nat.choose_succ_right_eq p u
    have hident : (p - u) * (sublayer p q u v).card = (u + 1) * (sublayer p q (u + 1) v).card := by
      rw [card_sublayer, card_sublayer]
      calc
        (p - u) * (p.choose u * q.choose v) = (p.choose u * (p - u)) * q.choose v := by ring
        _ = (p.choose (u + 1) * (u + 1)) * q.choose v := by rw [← hchoose]
        _ = (u + 1) * (p.choose (u + 1) * q.choose v) := by ring
    rw [hident, hW₁_eq]
    exact Nat.mul_le_mul_left _ (card_sublayer_le_spherePeak p q (r - 1) (u + 1) v (by omega)
      (by omega))
  have hv_step : (q - v) * (sublayer p q u v).card ≤ (v + 1) * W₁ := by
    have hchoose := Nat.choose_succ_right_eq q v
    have hident : (q - v) * (sublayer p q u v).card = (v + 1) * (sublayer p q u (v + 1)).card := by
      rw [card_sublayer, card_sublayer]
      calc
        (q - v) * (p.choose u * q.choose v) = p.choose u * (q.choose v * (q - v)) := by ring
        _ = p.choose u * (q.choose (v + 1) * (v + 1)) := by rw [← hchoose]
        _ = (v + 1) * (p.choose u * q.choose (v + 1)) := by ring
    rw [hident, hW₁_eq]
    exact Nat.mul_le_mul_left _ (card_sublayer_le_spherePeak p q (r - 1) u (v + 1) (by omega)
      (by omega))
  rw [antichainWidth_sphere_eq_sublayer p q (r - 2) (by omega)]
  have hsum_pq : (p - u) + (q - v) = r + 2 := by omega
  have hsum_uv : (u + 1) + (v + 1) = r := by omega
  calc
    (r + 2) * (sublayer p q u v).card
      = (p - u) * (sublayer p q u v).card + (q - v) * (sublayer p q u v).card := by
          rw [← hsum_pq, add_mul]
    _ ≤ (u + 1) * W₁ + (v + 1) * W₁ := Nat.add_le_add hu_step hv_step
    _ = r * W₁ := by rw [← add_mul, hsum_uv]

private lemma midpoint_add_le_of_odd_dims {a b r : ℕ} (hr2 : 2 ≤ r)
    (hmid : 2 * r = (2 * a + 1) + (2 * b + 1)) :
    antichainWidth ↥(sphere (2 * a + 1) (2 * b + 1) r) +
      antichainWidth ↥(sphere (2 * a + 1) (2 * b + 1) (r - 2)) ≤
        2 * antichainWidth ↥(sphere (2 * a + 1) (2 * b + 1) (r - 1)) := by
  let p := 2 * a + 1
  let q := 2 * b + 1
  have hr_eq : r = a + b + 1 := by omega
  have hj₀ : spherePeakJ p q r = b + 1 := by
    rw [spherePeakJ_def]
    have hnum : (q + 1) * (r + 1) = (b + 1) * (p + q + 2) := by
      dsimp only [p, q]; nlinarith
    rw [hnum, Nat.mul_div_cancel _ (by omega)]
  have hi₀ : spherePeakI p q r = a := by
    rw [spherePeakI_def, hj₀]
    omega
  have hwr_le : antichainWidth ↥(sphere p q r) ≤ antichainWidth ↥(sphere p q (r - 1)) := by
    rw [antichainWidth_sphere_eq_choose p q r (by omega), hi₀, hj₀,
      antichainWidth_sphere_eq_sublayer p q (r - 1) (by omega)]
    have hsymm : q.choose (b + 1) = q.choose b := by
      have hqb : q - b = b + 1 := by dsimp only [q]; omega
      rw [← hqb]
      exact Nat.choose_symm (by dsimp only [q]; omega)
    rw [hsymm, ← card_sublayer p q a b]
    exact card_sublayer_le_spherePeak p q (r - 1) a b (by omega) (by omega)
  have hwr2_le : antichainWidth ↥(sphere p q (r - 2)) ≤ antichainWidth ↥(sphere p q (r - 1)) := by
    have hsub : r - 2 + 1 = r - 1 := by omega
    rw [← hsub]
    exact antichainWidth_sphere_le_succ (by omega)
  dsimp only [p, q] at hwr_le hwr2_le
  omega

private lemma midpoint_add_le_of_even_lt {a b r : ℕ} (hr2 : 2 ≤ r) (hab : a < b)
    (hmid : 2 * r = 2 * a + 2 * b) :
    antichainWidth ↥(sphere (2 * a) (2 * b) r) +
      antichainWidth ↥(sphere (2 * a) (2 * b) (r - 2)) ≤
        2 * antichainWidth ↥(sphere (2 * a) (2 * b) (r - 1)) := by
  let p := 2 * a
  let q := 2 * b
  have hr_eq : r = a + b := by omega
  let W₁ := antichainWidth ↥(sphere p q (r - 1))
  have hW₁_sub : ∀ i j, i + j = r - 1 → (sublayer p q i j).card ≤ W₁ := fun i j hij ↦ by
    dsimp only [W₁]
    rw [antichainWidth_sphere_eq_sublayer p q (r - 1) (by omega)]
    exact card_sublayer_le_spherePeak p q (r - 1) i j (by omega) hij
  have hj₀ : spherePeakJ p q r = b := by
    rw [spherePeakJ_def]
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp only [p, q]; nlinarith))
    · rw [Nat.le_div_iff_mul_le (by omega)]
      dsimp only [p, q]
      nlinarith
  have hi₀ : spherePeakI p q r = a := by
    rw [spherePeakI_def, hj₀]
    omega
  have hb_wr : b * antichainWidth ↥(sphere p q r) ≤ (b + 1) * W₁ := by
    rw [antichainWidth_sphere_eq_sublayer p q r (by omega), hi₀, hj₀]
    have hchoose := Nat.choose_succ_right_eq (2 * b) (b - 1)
    have hb1 : b - 1 + 1 = b := by omega
    have hb2 : 2 * b - (b - 1) = b + 1 := by omega
    rw [hb1, hb2] at hchoose
    have hident : b * (sublayer p q a b).card = (b + 1) * (sublayer p q a (b - 1)).card := by
      rw [card_sublayer, card_sublayer]
      dsimp only [q]
      calc
        b * (p.choose a * (2 * b).choose b) = p.choose a * ((2 * b).choose b * b) := by ring
        _ = p.choose a * ((2 * b).choose (b - 1) * (b + 1)) := by rw [hchoose]
        _ = (b + 1) * (p.choose a * (2 * b).choose (b - 1)) := by ring
    rw [hident]
    exact Nat.mul_le_mul_left _ (hW₁_sub a (b - 1) (by omega))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hab2
  · have ha_pos : 1 ≤ a := by omega
    have hj₂ : spherePeakJ p q (r - 2) = a := by
      have hr_sub : r - 2 + 1 = 2 * a := by omega
      have hsucc : a.succ = a + 1 := rfl
      rw [spherePeakJ_def, hr_sub]
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by dsimp only [p, q]; rw [hsucc]; nlinarith))
      · rw [Nat.le_div_iff_mul_le (by omega)]
        dsimp only [p, q]
        rw [hsucc]
        nlinarith
    have hi₂ : spherePeakI p q (r - 2) = a - 1 := by
      rw [spherePeakI_def, hj₂]
      omega
    have ha_wr2 : (a + 1) * antichainWidth ↥(sphere p q (r - 2)) ≤ a * W₁ := by
      rw [antichainWidth_sphere_eq_sublayer p q (r - 2) (by omega), hi₂, hj₂]
      have hchoose := Nat.choose_succ_right_eq (2 * a) (a - 1)
      have ha1 : a - 1 + 1 = a := by omega
      have ha2 : 2 * a - (a - 1) = a + 1 := by omega
      rw [ha1, ha2] at hchoose
      have hident : (a + 1) * (sublayer p q (a - 1) a).card = a * (sublayer p q a a).card := by
        rw [card_sublayer, card_sublayer]
        dsimp only [p]
        calc
          (a + 1) * ((2 * a).choose (a - 1) * q.choose a)
            = ((2 * a).choose (a - 1) * (a + 1)) * q.choose a := by ring
          _ = ((2 * a).choose a * a) * q.choose a := by rw [← hchoose]
          _ = a * ((2 * a).choose a * q.choose a) := by ring
      rw [hident]
      exact Nat.mul_le_mul_left _ (hW₁_sub a a (by omega))
    have hsucc : a.succ = a + 1 := rfl
    rw [hsucc] at hb_wr
    have hcomb : (a + 1) *
        (antichainWidth ↥(sphere p q r) + antichainWidth ↥(sphere p q (r - 2))) ≤
        (a + 1) * (2 * W₁) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)
  · have hlow :=
      mul_antichainWidth_sphere_pred_two_le (p := p) (q := q) hr2 (by dsimp [p, q]; omega)
    change (r + 2) * antichainWidth ↥(sphere p q (r - 2)) ≤ r * W₁ at hlow
    have hcoeff : (b + 1) * (r + 2) + b * r ≤ 2 * b * (r + 2) := by nlinarith
    have hcomb : (b * (r + 2)) *
        (antichainWidth ↥(sphere p q r) + antichainWidth ↥(sphere p q (r - 2))) ≤
        (b * (r + 2)) * (2 * W₁) := by
      calc
        (b * (r + 2)) * (antichainWidth ↥(sphere p q r) + antichainWidth ↥(sphere p q (r - 2)))
          = (r + 2) * (b * antichainWidth ↥(sphere p q r)) +
              b * ((r + 2) * antichainWidth ↥(sphere p q (r - 2))) := by ring
        _ ≤ (r + 2) * ((b + 1) * W₁) + b * (r * W₁) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hb_wr) (Nat.mul_le_mul_left _ hlow)
        _ = ((b + 1) * (r + 2) + b * r) * W₁ := by ring
        _ ≤ (2 * b * (r + 2)) * W₁ := Nat.mul_le_mul_right _ hcoeff
        _ = (b * (r + 2)) * (2 * W₁) := by ring
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by omega) (by omega))

/-- Midpoint two-step sphere-width bound when `2 ≤ r`, `2 * r = p + q`, and `p ≠ q ∨ Odd r`:
`w(S_r[p, q]) + w(S_{r-2}[p, q]) ≤ 2 * w(S_{r-1}[p, q])`. -/
theorem antichainWidth_sphere_midpoint_add_le {p q r : ℕ} (hr2 : 2 ≤ r)
    (hmid : 2 * r = p + q) (h : p ≠ q ∨ Odd r) :
    antichainWidth ↥(sphere p q r) + antichainWidth ↥(sphere p q (r - 2)) ≤
      2 * antichainWidth ↥(sphere p q (r - 1)) := by
  rcases Nat.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hq_even : Even q := by
      rcases Nat.even_or_odd q with hqe | ⟨b, rfl⟩
      · exact hqe
      · omega
    obtain ⟨b, rfl⟩ := hq_even
    have hp_eq : a + a = 2 * a := (two_mul a).symm
    have hq_eq : b + b = 2 * b := (two_mul b).symm
    rw [hp_eq, hq_eq] at hmid h ⊢
    have hab_ne : a ≠ b := by
      intro hab_eq
      subst hab_eq
      rcases h with hne | ⟨m, hm⟩
      · exact hne rfl
      · omega
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · exact midpoint_add_le_of_even_lt hr2 hab hmid
    · rw [antichainWidth_sphere_comm (2 * a) (2 * b) r,
        antichainWidth_sphere_comm (2 * a) (2 * b) (r - 2),
        antichainWidth_sphere_comm (2 * a) (2 * b) (r - 1)]
      exact midpoint_add_le_of_even_lt hr2 hba (by omega)
  · have hq_odd : Odd q := by
      rcases Nat.even_or_odd q with ⟨b, rfl⟩ | hqo
      · omega
      · exact hqo
    obtain ⟨b, rfl⟩ := hq_odd
    exact midpoint_add_le_of_odd_dims hr2 hmid

private lemma sum_range_sub (f : ℕ → ℕ) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), f (k - t) = ∑ m ∈ Finset.range (k + 1), f m := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (k + 1)

/-- When `2 * r ≤ p + q`, the step-2 sphere-width sum `∑_{t=0}^{⌊r/2⌋} w(S_{r-2t}[p,q])` is bounded
above by the even-sphere sum `∑_{m=0}^r w(S_{2m}[p,q])`. -/
theorem sum_antichainWidth_sphere_step2_le_evenSpheres {p q r : ℕ} (hr : 2 * r ≤ p + q) :
    ∑ t ∈ Finset.range (r / 2 + 1), antichainWidth ↥(sphere p q (r - 2 * t)) ≤
      ∑ m ∈ Finset.range (r + 1), antichainWidth ↥(sphere p q (2 * m)) := by
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk2 : (k + k) / 2 = k := by omega
    rw [hk2]
    have href :
        (∑ t ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (k + k - 2 * t))) =
          ∑ t ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (k - t))) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hlt := Finset.mem_range.mp ht
        have heq : k + k - 2 * t = 2 * (k - t) := by omega
        rw [heq]
    rw [href, sum_range_sub (fun m ↦ antichainWidth ↥(sphere p q (2 * m))) k]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · have hk2 : (2 * k + 1) / 2 = k := by omega
    rw [hk2]
    have href :
        (∑ t ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * k + 1 - 2 * t))) =
          ∑ t ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (k - t) + 1)) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hlt := Finset.mem_range.mp ht
        have heq : 2 * k + 1 - 2 * t = 2 * (k - t) + 1 := by omega
        rw [heq]
    rw [href, sum_range_sub (fun a ↦ antichainWidth ↥(sphere p q (2 * a + 1))) k]
    rcases lt_or_eq_of_le hr with hlt_pq | heq_pq
    · have hstep :
          (∑ a ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * a + 1))) ≤
            ∑ a ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (a + 1))) :=
        Finset.sum_le_sum fun a ha ↦ by
          have ha_lt := Finset.mem_range.mp ha
          have h2a : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
          rw [← h2a]
          exact antichainWidth_sphere_le_succ (by omega)
      let shift : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
      have hsub : (Finset.range (k + 1)).map shift ⊆ Finset.range (2 * k + 1 + 1) := by
        intro m hm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm
        have ha_lt := Finset.mem_range.mp ha
        exact Finset.mem_range.mpr (by dsimp [shift]; omega)
      calc
        ∑ a ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * a + 1))
          ≤ ∑ a ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (a + 1))) := hstep
        _ = ∑ m ∈ (Finset.range (k + 1)).map shift, antichainWidth ↥(sphere p q (2 * m)) :=
            (Finset.sum_map _ shift (fun m ↦ antichainWidth ↥(sphere p q (2 * m)))).symm
        _ ≤ ∑ m ∈ Finset.range (2 * k + 1 + 1), antichainWidth ↥(sphere p q (2 * m)) :=
            Finset.sum_le_sum_of_subset hsub
    · have hrhs_double :
          (∑ m ∈ Finset.range (2 * k + 1 + 1), antichainWidth ↥(sphere p q (2 * m))) =
            2 * ∑ m ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * m)) := by
        have hlen : 2 * k + 1 + 1 = (k + 1) + (k + 1) := by omega
        rw [hlen, Finset.sum_range_add]
        have htail :
            (∑ j ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (k + 1 + j)))) =
              ∑ j ∈ Finset.range (k + 1), antichainWidth ↥(sphere p q (2 * (k - j))) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj_lt := Finset.mem_range.mp hj
            have hsym := antichainWidth_sphere_symm (p := p) (q := q) (k := 2 * (k + 1 + j))
              (by omega)
            have hsub : p + q - 2 * (k + 1 + j) = 2 * (k - j) := by omega
            rw [hsub] at hsym
            exact hsym.symm
        rw [htail, sum_range_sub (fun m ↦ antichainWidth ↥(sphere p q (2 * m))) k,
          two_mul]
      rw [hrhs_double]
      rcases k with _ | k'
      · simp only [Finset.sum_range_one, Nat.mul_zero, Nat.zero_add]
        exact antichainWidth_sphere_midpoint_one_le (by omega)
      · rw [Finset.sum_range_succ (fun a ↦ antichainWidth ↥(sphere p q (2 * a + 1))) (k' + 1),
          Finset.sum_range_succ (fun a ↦ antichainWidth ↥(sphere p q (2 * a + 1))) k',
          Finset.sum_range_succ (fun m ↦ antichainWidth ↥(sphere p q (2 * m))) (k' + 1)]
        have htop :
            antichainWidth ↥(sphere p q (2 * k' + 1)) +
              antichainWidth ↥(sphere p q (2 * (k' + 1) + 1)) ≤
              2 * antichainWidth ↥(sphere p q (2 * (k' + 1))) := by
          have hmid_top := antichainWidth_sphere_midpoint_add_le (p := p) (q := q)
            (r := 2 * (k' + 1) + 1) (by omega) heq_pq (Or.inr ⟨k' + 1, rfl⟩)
          have hr2_eq : 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 := by omega
          have hr1_eq : 2 * (k' + 1) + 1 - 1 = 2 * (k' + 1) := by omega
          rw [hr2_eq, hr1_eq] at hmid_top
          omega
        have hlow_sum :
            (∑ a ∈ Finset.range k', antichainWidth ↥(sphere p q (2 * a + 1))) ≤
              ∑ m ∈ Finset.range (k' + 1), antichainWidth ↥(sphere p q (2 * m)) := by
          have hstep :
              (∑ a ∈ Finset.range k', antichainWidth ↥(sphere p q (2 * a + 1))) ≤
                ∑ a ∈ Finset.range k', antichainWidth ↥(sphere p q (2 * (a + 1))) :=
            Finset.sum_le_sum fun a ha ↦ by
              have ha_lt := Finset.mem_range.mp ha
              have h2a : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
              rw [← h2a]
              exact antichainWidth_sphere_le_succ (by omega)
          let shift : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
          have hsub : (Finset.range k').map shift ⊆ Finset.range (k' + 1) := by
            intro m hm
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm
            have ha_lt := Finset.mem_range.mp ha
            exact Finset.mem_range.mpr (by dsimp [shift]; omega)
          calc
            ∑ a ∈ Finset.range k', antichainWidth ↥(sphere p q (2 * a + 1))
              ≤ ∑ a ∈ Finset.range k', antichainWidth ↥(sphere p q (2 * (a + 1))) := hstep
            _ = ∑ m ∈ (Finset.range k').map shift, antichainWidth ↥(sphere p q (2 * m)) :=
                (Finset.sum_map _ shift (fun m ↦ antichainWidth ↥(sphere p q (2 * m)))).symm
            _ ≤ ∑ m ∈ Finset.range (k' + 1), antichainWidth ↥(sphere p q (2 * m)) :=
                Finset.sum_le_sum_of_subset hsub
        omega

/-- Displayed even-sphere upper bound on `antichainWidth ↥(ball p q r)` when `2 * r ≤ p + q`:
`w(B_r[p, q]) ≤ ∑_{m=0}^r w(S_{2m}[p, q])`. -/
theorem antichainWidth_ball_le_sum_evenSpheres {p q r : ℕ} (hr : 2 * r ≤ p + q) :
    antichainWidth ↥(ball p q r) ≤
      ∑ m ∈ Finset.range (r + 1), antichainWidth ↥(sphere p q (2 * m)) :=
  (antichainWidth_ball_le_sum_step2 hr).trans (sum_antichainWidth_sphere_step2_le_evenSpheres hr)

end BallWidthBounds

end Papers.arxiv_2403_09943
