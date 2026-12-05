module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengning Zhang, "On the Elementary Proof
   of the Inverse Erd\H{o}s-Heilbronn Problem", arXiv:2408.13755,
   https://arxiv.org/abs/2408.13755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13755.Defs

import Papers.arxiv_2408_13755.IntInverse
import Mathlib.Tactic.Ring

/-!
# Inverse Erdős–Heilbronn Theorem in the Non-Wraparound Regime of `ℤ/pℤ`

This module formalizes Theorem 5 of Shengning Zhang's paper (`arXiv:2408.13755`), establishing the
full inverse Erdős–Heilbronn characterization in `ZMod p` when `a_m + b_n < p` by lifting sets
from `{0, 1, ..., p - 1} ⊆ ℤ/pℤ` to `ℤ` and applying the integer classification, all proved in
Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.liftZMod`: canonical lift `A.image (fun x ↦ (x.val : ℤ))` of a finite
  subset `A ⊆ ZMod p` to `ℤ`, with membership, cardinality, nonemptiness, and injectivity lemmas.
- `Papers.arxiv_2408_13755.card_add_sub_two_lt_of_max_add_lt`: proves `#A + #B - 2 < p` directly
  from the non-wraparound bound `a_m + b_n < p`.
- `Papers.arxiv_2408_13755.card_restrictedAdd_eq_card_liftZMod_of_max_add_lt`: proves
  `#(A.restrictedAdd B) = #((liftZMod A).restrictedAdd (liftZMod B))` when `a_m + b_n < p`.
- `Papers.arxiv_2408_13755.card_restrictedAdd_zmod_eq_iff_of_max_add_lt`: inverse
  Erdős–Heilbronn classification in `ZMod p` under the non-wraparound bound `a_m + b_n < p`
  (generalizing Theorem 5 to any modulus `p`, including all primes `p`).
- `Papers.arxiv_2408_13755.isCriticalPair_zmod_iff_of_max_add_lt`: `IsCriticalPair` variant of
  Theorem 5 in `ZMod p`.
- Concrete witnesses (`example_zmod11_nonAP_four_critical`, `example_zmod17_five_ap_critical`,
  `example_zmod11_unequal_five_not_critical`, `example_zmod6_unequal_critical_wraparound`).

## Source correspondence

- Section 5, Theorem 5 (`main.tex`, lines 346–361): formalized by
  `card_restrictedAdd_zmod_eq_iff_of_max_add_lt` and `isCriticalPair_zmod_iff_of_max_add_lt`,
  using `card_add_sub_two_lt_of_max_add_lt` and
  `card_restrictedAdd_eq_card_liftZMod_of_max_add_lt`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_13755

/-! ### Integer lifting of subsets of `ZMod p` -/

section Lift

/-- Canonical integer lift of `A : Finset (ZMod p)` into `{0, 1, ..., p - 1} ⊆ ℤ` via
`ZMod.val`. -/
@[expose] def liftZMod {p : ℕ} (A : Finset (ZMod p)) : Finset ℤ :=
  A.image (fun x ↦ (x.val : ℤ))

/-- Definitional unfolding of `liftZMod`. -/
lemma liftZMod_def {p : ℕ} (A : Finset (ZMod p)) :
    liftZMod A = A.image (fun x ↦ (x.val : ℤ)) := rfl

/-- Membership characterization for `liftZMod`. -/
@[simp, grind =]
lemma mem_liftZMod {p : ℕ} {A : Finset (ZMod p)} {z : ℤ} :
    z ∈ liftZMod A ↔ ∃ x ∈ A, (x.val : ℤ) = z := by
  simp only [liftZMod, Finset.mem_image]

/-- When `NeZero p`, `liftZMod` preserves cardinality. -/
lemma card_liftZMod {p : ℕ} [NeZero p] (A : Finset (ZMod p)) : #(liftZMod A) = #A :=
  Finset.card_image_of_injective A fun _ _ h ↦ ZMod.val_injective p (Int.ofNat.inj h)

/-- `liftZMod` preserves nonemptiness. -/
lemma nonempty_liftZMod {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty) : (liftZMod A).Nonempty :=
  hA.image _

/-- When `NeZero p`, `liftZMod` is injective on `Finset (ZMod p)`. -/
lemma liftZMod_inj {p : ℕ} [NeZero p] {A B : Finset (ZMod p)} :
    liftZMod A = liftZMod B ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x
  have hx : (x.val : ℤ) ∈ liftZMod A ↔ (x.val : ℤ) ∈ liftZMod B := by rw [h]
  simp only [mem_liftZMod] at hx
  exact ⟨fun hxA ↦ by
    obtain ⟨y, hyB, hyx⟩ := hx.mp ⟨x, hxA, rfl⟩
    rwa [← ZMod.val_injective p (Int.ofNat.inj hyx)],
    fun hxB ↦ by
    obtain ⟨y, hyA, hyx⟩ := hx.mpr ⟨x, hxB, rfl⟩
    rwa [← ZMod.val_injective p (Int.ofNat.inj hyx)]⟩

/-- Projecting `liftZMod A` back to `ZMod p` via `Int.cast` recovers `A` when `NeZero p`. -/
lemma liftZMod_image_intCast {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    (liftZMod A).image (Int.cast : ℤ → ZMod p) = A := by
  ext x
  simp only [Finset.mem_image, mem_liftZMod]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hy
  · intro hx
    exact ⟨(x.val : ℤ), ⟨x, hx, rfl⟩, by simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private lemma neZero_of_max_add_lt {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum : (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < p) :
    NeZero p :=
  ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hsum)⟩

private lemma val_le_max_of_mem {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty) {a : ZMod p}
    (ha : a ∈ A) : a.val ≤ (A.image ZMod.val).max' (hA.image _) :=
  Finset.le_max' _ a.val (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

/-- The non-wraparound hypothesis `a_m + b_n < p` automatically implies `#A + #B - 2 < p`
(and hence `#A + #B - 2 ≤ p`). -/
theorem card_add_sub_two_lt_of_max_add_lt {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum :
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < p) :
    #A + #B - 2 < p := by
  have : NeZero p := neZero_of_max_add_lt hA hB hsum
  let mA : ℕ := (A.image ZMod.val).max' (hA.image _)
  let mB : ℕ := (B.image ZMod.val).max' (hB.image _)
  have hA_sub : A.image ZMod.val ⊆ Finset.range (mA + 1) := fun k hk ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_max' _ k hk)
  have hB_sub : B.image ZMod.val ⊆ Finset.range (mB + 1) := fun k hk ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_max' _ k hk)
  have hcardA : #A ≤ mA + 1 := by
    calc
      #A = #(A.image ZMod.val) := (Finset.card_image_of_injective A (ZMod.val_injective p)).symm
      _ ≤ #(Finset.range (mA + 1)) := Finset.card_le_card hA_sub
      _ = mA + 1 := Finset.card_range _
  have hcardB : #B ≤ mB + 1 := by
    calc
      #B = #(B.image ZMod.val) := (Finset.card_image_of_injective B (ZMod.val_injective p)).symm
      _ ≤ #(Finset.range (mB + 1)) := Finset.card_le_card hB_sub
      _ = mB + 1 := Finset.card_range _
  change mA + mB < p at hsum
  omega

/-- Under `a_m + b_n < p`, projecting `(liftZMod A).restrictedAdd (liftZMod B)` via `Int.cast`
yields `A.restrictedAdd B` bijectively, so their cardinalities coincide. -/
theorem card_restrictedAdd_eq_card_liftZMod_of_max_add_lt {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum :
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < p) :
    #(A.restrictedAdd B) = #((liftZMod A).restrictedAdd (liftZMod B)) := by
  have : NeZero p := neZero_of_max_add_lt hA hB hsum
  have himg :
      ((liftZMod A).restrictedAdd (liftZMod B)).image (Int.cast : ℤ → ZMod p) =
        A.restrictedAdd B := by
    ext w
    simp only [Finset.mem_image, Finset.mem_restrictedAdd, mem_liftZMod]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, rfl⟩, rfl⟩
      refine ⟨a, ha, b, hb, fun hab ↦ hne (by rw [hab]), ?_⟩
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rintro ⟨a, ha, b, hb, hne, rfl⟩
      refine ⟨(a.val : ℤ) + (b.val : ℤ),
        ⟨(a.val : ℤ), ⟨a, ha, rfl⟩, (b.val : ℤ), ⟨b, hb, rfl⟩,
          fun h ↦ hne (ZMod.val_injective p (Int.ofNat.inj h)), rfl⟩, ?_⟩
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod p)
      ((liftZMod A).restrictedAdd (liftZMod B) : Set ℤ) := by
    have hbounds : ∀ z ∈ (liftZMod A).restrictedAdd (liftZMod B), 0 ≤ z ∧ z < (p : ℤ) := by
      intro z hz
      rcases Finset.mem_restrictedAdd.mp hz with ⟨_, hu, _, hv, _, rfl⟩
      rcases mem_liftZMod.mp hu with ⟨a, ha, rfl⟩
      rcases mem_liftZMod.mp hv with ⟨b, hb, rfl⟩
      have ha_le := val_le_max_of_mem hA ha
      have hb_le := val_le_max_of_mem hB hb
      omega
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨h1_ge, h1_lt⟩ := hbounds z₁ (Finset.mem_coe.mp hz₁)
    obtain ⟨h2_ge, h2_lt⟩ := hbounds z₂ (Finset.mem_coe.mp hz₂)
    have hdvd : p ∣ (z₂ - z₁).natAbs :=
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub z₁ z₂ p).mp heq)
    have hzero : (z₂ - z₁).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rw [← himg, Finset.card_image_of_injOn hinj]

end Lift

/-! ### Bridging four-term forms and arithmetic progressions under `2 * a_m < p` -/

section StructureBridge

private lemma exists_four_term_form_liftZMod_iff {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty)
    (h2max : 2 * (A.image ZMod.val).max' (hA.image _) < p) :
    (∃ a c d : ℤ, liftZMod A = {a, a + d, c, c + d}) ↔
      (∃ a c d : ZMod p, A = {a, a + d, c, c + d}) := by
  have : NeZero p := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h2max)⟩
  constructor
  · rintro ⟨a, c, d, hlift⟩
    refine ⟨(a : ZMod p), (c : ZMod p), (d : ZMod p), ?_⟩
    rw [← liftZMod_image_intCast A, hlift]
    simp only [Finset.image_insert, Finset.image_singleton, Int.cast_add]
  · rintro ⟨a, c, d, hA_eq⟩
    have ha_mem : a ∈ A := by rw [hA_eq]; simp
    have had_mem : a + d ∈ A := by rw [hA_eq]; simp
    have hc_mem : c ∈ A := by rw [hA_eq]; simp
    have hcd_mem : c + d ∈ A := by rw [hA_eq]; simp
    have ha_le := val_le_max_of_mem hA ha_mem
    have had_le := val_le_max_of_mem hA had_mem
    have hc_le := val_le_max_of_mem hA hc_mem
    have hcd_le := val_le_max_of_mem hA hcd_mem
    have hmod_eq : ((a + d).val : ZMod p) + (c.val : ZMod p) =
        (a.val : ZMod p) + ((c + d).val : ZMod p) := by
      simp only [ZMod.natCast_zmod_val]
      ring
    have hdvd : (p : ℤ) ∣ (((a + d).val : ℤ) + (c.val : ℤ)) -
        ((a.val : ℤ) + ((c + d).val : ℤ)) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa only [Int.cast_add, Int.cast_natCast] using hmod_eq.symm
    have hnat_diff : (((a + d).val : ℤ) + (c.val : ℤ)) -
        ((a.val : ℤ) + ((c + d).val : ℤ)) = 0 := by
      have habs_dvd : p ∣ ((((a + d).val : ℤ) + (c.val : ℤ)) -
          ((a.val : ℤ) + ((c + d).val : ℤ))).natAbs :=
        Int.natAbs_dvd_natAbs.mpr hdvd
      have hzero := Nat.eq_zero_of_dvd_of_lt habs_dvd (by omega)
      omega
    let d' : ℤ := ((a + d).val : ℤ) - (a.val : ℤ)
    refine ⟨(a.val : ℤ), (c.val : ℤ), d', ?_⟩
    have had' : (a.val : ℤ) + d' = ((a + d).val : ℤ) := by omega
    have hcd' : (c.val : ℤ) + d' = ((c + d).val : ℤ) := by omega
    rw [had', hcd', liftZMod_def, hA_eq]
    simp only [Finset.image_insert, Finset.image_singleton]

private lemma isStandardSet_liftZMod_iff {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty)
    (h2max : 2 * (A.image ZMod.val).max' (hA.image _) < p) :
    IsStandardSet (liftZMod A) ↔ IsStandardSet A := by
  have : NeZero p := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h2max)⟩
  constructor
  · intro hstd
    obtain ⟨hcard, τ, d, hd_pos, hlift⟩ := isStandardSet_int_iff_pos_step.mp hstd
    rw [card_liftZMod] at hcard
    rw [card_liftZMod] at hlift
    have h0_mem : τ ∈ liftZMod A := by
      rw [hlift]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have h1_mem : τ + d ∈ liftZMod A := by
      rw [hlift]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
    rcases mem_liftZMod.mp h0_mem with ⟨a₀, ha₀, hτ_eq⟩
    rcases mem_liftZMod.mp h1_mem with ⟨a₁, ha₁, hτd_eq⟩
    have ha₀_le := val_le_max_of_mem hA ha₀
    have ha₁_le := val_le_max_of_mem hA ha₁
    have hτ_ge : 0 ≤ τ := hτ_eq ▸ Int.natCast_nonneg _
    have hτd_le : τ + d ≤ ((A.image ZMod.val).max' (hA.image _) : ℤ) := by
      rw [← hτd_eq]; exact Int.ofNat_le.mpr ha₁_le
    have hd_lt_p : 0 < d ∧ d < (p : ℤ) := by omega
    have hd_zmod_ne : (d : ZMod p) ≠ 0 := by
      intro hzero
      have hdvd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hzero
      have hle := Int.le_of_dvd hd_pos hdvd
      omega
    refine isStandardSet_iff.mpr ⟨hcard, (τ : ZMod p), (d : ZMod p), hd_zmod_ne, ?_⟩
    nth_rw 1 [← liftZMod_image_intCast A]
    rw [hlift, Finset.image_image]
    congr 1; ext i; simp [nsmul_eq_mul]
  · intro hstd
    obtain ⟨hcard, τ, d, hd_ne, hA_eq⟩ := isStandardSet_iff.mp hstd
    rw [← card_liftZMod A] at hcard
    let x : ℕ → ℤ := fun i ↦ ((τ + i • d).val : ℤ)
    have hx_le : ∀ i < #A, 0 ≤ x i ∧ x i ≤ ((A.image ZMod.val).max' (hA.image _) : ℤ) := by
      intro i hi
      have hmem : τ + i • d ∈ A := by
        rw [hA_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      have hle := val_le_max_of_mem hA hmem
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle⟩
    have hstep_mod : ∀ i : ℕ, ((x (i + 1) - x i : ℤ) : ZMod p) = d := fun i ↦ by
      simp only [x, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_nsmul, one_nsmul]
      ring
    let d' : ℤ := x 1 - x 0
    have hstep_eq : ∀ i : ℕ, i + 1 < #A → x (i + 1) - x i = d' := by
      intro i hi
      have heq_cast : ((x (i + 1) - x i : ℤ) : ZMod p) = (d' : ZMod p) := by
        rw [hstep_mod i, hstep_mod 0]
      have hdvd : (p : ℤ) ∣ (x (i + 1) - x i) - d' :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub d' (x (i + 1) - x i) p).mp heq_cast.symm
      have hi0 := hx_le i (by omega)
      have hi1 := hx_le (i + 1) hi
      have h00 := hx_le 0 (by omega)
      have h01 := hx_le 1 (by omega)
      have hnat_dvd : p ∣ ((x (i + 1) - x i) - d').natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hzero := Nat.eq_zero_of_dvd_of_lt hnat_dvd (by omega)
      omega
    have hx_formula : ∀ i : ℕ, i < #A → x i = x 0 + (i : ℤ) * d' := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hih := ih (by omega)
        have hstep := hstep_eq i hi
        calc
          x (i + 1) = (x (i + 1) - x i) + x i := by ring
          _ = d' + (x 0 + (i : ℤ) * d') := by rw [hstep, hih]
          _ = x 0 + ((i + 1 : ℕ) : ℤ) * d' := by push_cast; ring
    have hd'_ne : d' ≠ 0 := by
      intro hzero
      have hcast := hstep_mod 0
      change (d' : ZMod p) = d at hcast
      rw [hzero, Int.cast_zero] at hcast
      exact hd_ne hcast.symm
    refine isStandardSet_iff.mpr ⟨hcard, x 0, d', hd'_ne, ?_⟩
    rw [card_liftZMod]
    nth_rw 1 [liftZMod_def, hA_eq]
    rw [Finset.image_image]
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      simpa only [x, nsmul_eq_mul] using (hx_formula i hi).symm
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      simpa only [x, nsmul_eq_mul] using hx_formula i hi

end StructureBridge

/-! ### Theorem 5: Inverse Erdős–Heilbronn in `ℤ/pℤ` under `a_m + b_n < p` -/

section MainTheorem

/-- **Inverse Erdős–Heilbronn theorem in `ℤ/pℤ` in the non-wraparound regime** (Theorem 5 of
`arXiv:2408.13755`, valid for every modulus `p` and in particular every prime `p`): for nonempty
finite subsets `A, B ⊆ ZMod p` satisfying `a_m + b_n < p` (which automatically forces
`#A + #B - 2 < p`), `#(A.restrictedAdd B) = #A + #B - 3` if and only if `A = B` and either
`#A ∈ {2, 3}`, `#A = 4` with `A = {a, a + d, c, c + d}`, or `5 ≤ #A` with `IsStandardSet A`. -/
theorem card_restrictedAdd_zmod_eq_iff_of_max_add_lt {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum :
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < p) :
    (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 ↔
      A = B ∧ ((#A = 2 ∨ #A = 3) ∨
        (#A = 4 ∧ ∃ a c d : ZMod p, A = {a, a + d, c, c + d}) ∨
        (5 ≤ #A ∧ IsStandardSet A)) := by
  have : NeZero p := neZero_of_max_add_lt hA hB hsum
  rw [card_restrictedAdd_eq_card_liftZMod_of_max_add_lt hA hB hsum,
    ← card_liftZMod A, ← card_liftZMod B,
    card_restrictedAdd_int_eq_iff (nonempty_liftZMod hA) (nonempty_liftZMod hB),
    liftZMod_inj]
  refine and_congr_right ?_
  rintro rfl
  have h2max : 2 * (A.image ZMod.val).max' (hA.image _) < p := by omega
  rw [card_liftZMod, exists_four_term_form_liftZMod_iff hA h2max,
    isStandardSet_liftZMod_iff hA h2max]

/-- Critical-pair formulation of Theorem 5 in `ZMod p` under `a_m + b_n < p`. -/
theorem isCriticalPair_zmod_iff_of_max_add_lt {p : ℕ} {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum :
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < p) :
    IsCriticalPair A B ↔
      A = B ∧ ((#A = 2 ∨ #A = 3) ∨
        (#A = 4 ∧ ∃ a c d : ZMod p, A = {a, a + d, c, c + d}) ∨
        (5 ≤ #A ∧ IsStandardSet A)) := by
  rw [isCriticalPair_iff_card_eq_of_nonempty hA hB]
  exact card_restrictedAdd_zmod_eq_iff_of_max_add_lt hA hB hsum

end MainTheorem

/-! ### Concrete non-vacuity and sharpness witnesses in `ZMod p` -/

section Witnesses

/-- Non-vacuity witness in `ZMod 11`: `A = B = {0, 1, 3, 4}` satisfies `a_m + b_n = 8 < 11`,
`#A + #B - 2 = 6 ≤ 11`, and `#(A.restrictedAdd B) = 5`, while `A` is not a standard set. -/
theorem example_zmod11_nonAP_four_critical :
    let A : Finset (ZMod 11) := {0, 1, 3, 4}
    ∃ (hA : A.Nonempty),
      Nat.Prime 11 ∧ #A + #A - 2 ≤ 11 ∧
        (A.image ZMod.val).max' (hA.image _) + (A.image ZMod.val).max' (hA.image _) < 11 ∧
        IsCriticalPair A A ∧ #(A.restrictedAdd A) = 5 ∧ ¬ IsStandardSet A := by
  let A : Finset (ZMod 11) := {0, 1, 3, 4}
  have hA : A.Nonempty := by decide
  have hsum :
      (A.image ZMod.val).max' (hA.image _) + (A.image ZMod.val).max' (hA.image _) < 11 := by
    have hclosed :
        (({0, 1, 3, 4} : Finset (ZMod 11)).image ZMod.val).max' (by decide) +
          (({0, 1, 3, 4} : Finset (ZMod 11)).image ZMod.val).max' (by decide) < 11 := by
      decide
    exact hclosed
  have hcrit : IsCriticalPair A A := by
    rw [isCriticalPair_zmod_iff_of_max_add_lt hA hA hsum]
    refine ⟨rfl, Or.inr (Or.inl ⟨by decide, 0, 3, 1, by decide⟩)⟩
  have hcard5 : #(A.restrictedAdd A) = 5 := by
    rw [Finset.restrictedAdd_def]; decide
  have hnot_std : ¬ IsStandardSet A := by
    intro hstd
    rcases isStandardSet_iff.mp hstd with ⟨_, τ, d, hd_ne, hA_eq⟩
    have h4 : #A = 4 := by decide
    rw [h4] at hA_eq
    have hsub : ∀ i ∈ Finset.range 4, τ + i • d ∈ A := fun i hi ↦ by
      rw [hA_eq]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have h0 := hsub 0 (by decide); have h1 := hsub 1 (by decide)
    have h2 := hsub 2 (by decide); have h3 := hsub 3 (by decide)
    have hno : ∀ τ d : ZMod 11, d ≠ 0 →
        τ + (0 : ℕ) • d ∈ ({0, 1, 3, 4} : Finset (ZMod 11)) →
        τ + (1 : ℕ) • d ∈ ({0, 1, 3, 4} : Finset (ZMod 11)) →
        τ + (2 : ℕ) • d ∈ ({0, 1, 3, 4} : Finset (ZMod 11)) →
        τ + (3 : ℕ) • d ∈ ({0, 1, 3, 4} : Finset (ZMod 11)) → False := by
      decide
    exact hno τ d hd_ne h0 h1 h2 h3
  exact ⟨hA, by decide, by decide, hsum, hcrit, hcard5, hnot_std⟩

/-- Non-vacuity witness in `ZMod 17`: `A = B = {0, 2, 4, 6, 8}` is a five-element arithmetic
progression satisfying `a_m + b_n = 16 < 17`, `#A + #B - 2 = 8 ≤ 17`, and
`#(A.restrictedAdd B) = 7`. -/
theorem example_zmod17_five_ap_critical :
    let A : Finset (ZMod 17) := {0, 2, 4, 6, 8}
    ∃ (hA : A.Nonempty),
      Nat.Prime 17 ∧ #A + #A - 2 ≤ 17 ∧
        (A.image ZMod.val).max' (hA.image _) + (A.image ZMod.val).max' (hA.image _) < 17 ∧
        IsStandardSet A ∧ IsCriticalPair A A ∧ #(A.restrictedAdd A) = 7 := by
  let A : Finset (ZMod 17) := {0, 2, 4, 6, 8}
  have hA : A.Nonempty := by decide
  have hsum :
      (A.image ZMod.val).max' (hA.image _) + (A.image ZMod.val).max' (hA.image _) < 17 := by
    have hclosed :
        (({0, 2, 4, 6, 8} : Finset (ZMod 17)).image ZMod.val).max' (by decide) +
          (({0, 2, 4, 6, 8} : Finset (ZMod 17)).image ZMod.val).max' (by decide) < 17 := by
      decide
    exact hclosed
  have hstd : IsStandardSet A := by
    rw [isStandardSet_iff]
    exact ⟨by decide, 0, 2, by decide, by decide⟩
  have hcrit : IsCriticalPair A A := by
    rw [isCriticalPair_zmod_iff_of_max_add_lt hA hA hsum]
    exact ⟨rfl, Or.inr (Or.inr ⟨by decide, hstd⟩)⟩
  have hcard7 : #(A.restrictedAdd A) = 7 := by
    rw [Finset.restrictedAdd_def]; decide
  exact ⟨hA, by decide, by decide, hsum, hstd, hcrit, hcard7⟩

/-- Negative witness in `ZMod 11`: distinct sets `A = {0, 1, 2, 3, 4}` and `B = {0, 1, 2, 3}`
satisfy `a_m + b_n = 7 < 11` and fail criticality (`#(A.restrictedAdd B) = 7 ≠ 6`). -/
theorem example_zmod11_unequal_five_not_critical :
    let A : Finset (ZMod 11) := {0, 1, 2, 3, 4}
    let B : Finset (ZMod 11) := {0, 1, 2, 3}
    ∃ (hA : A.Nonempty) (hB : B.Nonempty),
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < 11 ∧
        A ≠ B ∧ ¬ IsCriticalPair A B ∧ #(A.restrictedAdd B) = 7 := by
  let A : Finset (ZMod 11) := {0, 1, 2, 3, 4}
  let B : Finset (ZMod 11) := {0, 1, 2, 3}
  have hA : A.Nonempty := by decide
  have hB : B.Nonempty := by decide
  have hsum :
      (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) < 11 := by
    have hclosed :
        (({0, 1, 2, 3, 4} : Finset (ZMod 11)).image ZMod.val).max' (by decide) +
          (({0, 1, 2, 3} : Finset (ZMod 11)).image ZMod.val).max' (by decide) < 11 := by
      decide
    exact hclosed
  have hne : A ≠ B := by decide
  have hnot_crit : ¬ IsCriticalPair A B := by
    rw [isCriticalPair_zmod_iff_of_max_add_lt hA hB hsum]
    exact fun h ↦ hne h.1
  have hcard7 : #(A.restrictedAdd B) = 7 := by
    rw [Finset.restrictedAdd_def]; decide
  exact ⟨hA, hB, hsum, hne, hnot_crit, hcard7⟩

/-- Sharpness witness for composite modulus `p = 6`: the cosets `A = {0, 2, 4}` and
`B = {1, 3, 5}` in `ZMod 6` satisfy `#A + #B - 2 = 4 ≤ 6` and `#(A.restrictedAdd B) = 3`,
even though `A ≠ B`; here the non-wraparound condition fails (`4 + 5 = 9 ≥ 6`). -/
theorem example_zmod6_unequal_critical_wraparound :
    let A : Finset (ZMod 6) := {0, 2, 4}
    let B : Finset (ZMod 6) := {1, 3, 5}
    ∃ (hA : A.Nonempty) (hB : B.Nonempty),
      #A + #B - 2 ≤ 6 ∧ IsCriticalPair A B ∧ A ≠ B ∧
        6 ≤ (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) := by
  let A : Finset (ZMod 6) := {0, 2, 4}
  let B : Finset (ZMod 6) := {1, 3, 5}
  have hA : A.Nonempty := by decide
  have hB : B.Nonempty := by decide
  have hcrit : IsCriticalPair A B := by
    rw [isCriticalPair_iff, Finset.restrictedAdd_def]; decide
  have hsum_ge :
      6 ≤ (A.image ZMod.val).max' (hA.image _) + (B.image ZMod.val).max' (hB.image _) := by
    have hclosed :
        6 ≤ (({0, 2, 4} : Finset (ZMod 6)).image ZMod.val).max' (by decide) +
          (({1, 3, 5} : Finset (ZMod 6)).image ZMod.val).max' (by decide) := by
      decide
    exact hclosed
  exact ⟨hA, hB, by decide, hcrit, by decide, hsum_ge⟩

end Witnesses

end Papers.arxiv_2408_13755
