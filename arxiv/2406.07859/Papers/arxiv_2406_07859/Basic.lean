module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Defs
import CslibFrontier.Computability.QueryComplexity.Relations

/-!
# Basic Properties, Reindexing Invariance, and Non-Monotonicity Lemmas

This module proves the foundational inequalities, coordinate-reindexing invariances, iterated
composition associativity equivalences, and non-monotonicity characterizations used across the
formalization of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`).

## Main results

* Monotone chain `ms(f) ≤ mbs(f) ≤ fmbs(f) ≤ MCC(f)` and comparison with classical measures.
* Exact agreement `mM(f, 0^n) = M(f, 0^n)` at the all-zero input and output-negation identities.
* Coordinate-equivalence invariance of `mbs`, `fmbs`, `MCC`, `spar`, and `IsMonotoneBool`.
* Associativity equivalences `iterComp f (a + b) ≃ blockCompose (iterComp f a) (iterComp f b)`
  and `iterComp (iterComp f a) b ≃ iterComp f (a * b)`.
* Adjacent-edge characterization of non-monotone functions and `2 ≤ bs(f)` for non-monotone `f`.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Basic inequalities and one-sided lemmas for monotone measures -/

/-- `mbs(f) = max(mbs^0(f), mbs^1(f))`. -/
theorem monotoneBlockSensitivity_eq_max {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f =
      max (monotoneBlockSensitivityFor f false) (monotoneBlockSensitivityFor f true) := by
  refine le_antisymm (monotoneBlockSensitivity_le_iff.mpr fun x ↦ ?_) (max_le
    (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity f false)
    (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity f true))
  cases hx : f x
  · exact le_max_of_le_left (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hx)
  · exact le_max_of_le_right (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hx)

/-- `fmbs(f) = max(fmbs^0(f), fmbs^1(f))`. -/
theorem fractionalMonotoneBlockSensitivity_eq_max {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f =
      max (fractionalMonotoneBlockSensitivityFor f false)
        (fractionalMonotoneBlockSensitivityFor f true) := by
  refine le_antisymm (fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦ ?_) (max_le
    (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity f false)
    (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity f true))
  cases hx : f x
  · exact le_max_of_le_left
      (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hx)
  · exact le_max_of_le_right
      (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hx)

/-- Pointwise chain: `ms(f, x) ≤ mbs(f, x)`. -/
theorem monotoneSensitivityAt_le_monotoneBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt f x ≤ monotoneBlockSensitivityAt f x := by
  rw [monotoneSensitivityAt_eq_sensitivityAt_restrict,
    monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict]
  exact sensitivityAt_le_blockSensitivityAt _ _

/-- Pointwise chain: `mbs(f, x) ≤ fmbs(f, x)`. -/
theorem monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    (monotoneBlockSensitivityAt f x : ℝ) ≤ fractionalMonotoneBlockSensitivityAt f x := by
  rw [monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict,
    fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict]
  exact blockSensitivityAt_le_fractionalBlockSensitivityAt _ _

/-- Pointwise chain: `fmbs(f, x) ≤ MCC(f, x)`. -/
theorem fractionalMonotoneBlockSensitivityAt_le_monotoneCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ (monotoneCertificateAt f x : ℝ) := by
  rw [fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict,
    monotoneCertificateAt_eq_certificateComplexityAt_restrict]
  exact fractionalBlockSensitivityAt_le_certificateComplexityAt _ _

/-- Pointwise chain: `mbs(f, x) ≤ MCC(f, x)`. -/
theorem monotoneBlockSensitivityAt_le_monotoneCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneBlockSensitivityAt f x ≤ monotoneCertificateAt f x := by
  rw [monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict,
    monotoneCertificateAt_eq_certificateComplexityAt_restrict]
  exact blockSensitivityAt_le_certificateComplexityAt _ _

/-- Global monotone chain: `ms(f) ≤ mbs(f)`. -/
theorem monotoneSensitivity_le_monotoneBlockSensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity f ≤ monotoneBlockSensitivity f :=
  monotoneSensitivity_le_iff.mpr fun x ↦
    (monotoneSensitivityAt_le_monotoneBlockSensitivityAt f x).trans
      (monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f x)

/-- Global monotone chain: `mbs(f) ≤ fmbs(f)`. -/
theorem monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤ fractionalMonotoneBlockSensitivity f := by
  obtain ⟨x, hx⟩ := exists_monotoneBlockSensitivityAt_eq f
  rw [← hx]
  exact (monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt f x).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f x)

/-- Global monotone chain: `fmbs(f) ≤ MCC(f)`. -/
theorem fractionalMonotoneBlockSensitivity_le_monotoneCertificate {n : ℕ}
    (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ (monotoneCertificate f : ℝ) :=
  fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦
    (fractionalMonotoneBlockSensitivityAt_le_monotoneCertificateAt f x).trans
      (by exact_mod_cast monotoneCertificateAt_le_monotoneCertificate f x)

/-- Global monotone chain: `mbs(f) ≤ MCC(f)`. -/
theorem monotoneBlockSensitivity_le_monotoneCertificate {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ monotoneCertificate f :=
  monotoneBlockSensitivity_le_iff.mpr fun x ↦
    (monotoneBlockSensitivityAt_le_monotoneCertificateAt f x).trans
      (monotoneCertificateAt_le_monotoneCertificate f x)

/-- One-sided chain: `mbs^z(f) ≤ fmbs^z(f)`. -/
theorem monotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivityFor {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    (monotoneBlockSensitivityFor f z : ℝ) ≤ fractionalMonotoneBlockSensitivityFor f z := by
  by_cases hz : ∃ x, f x = z
  · obtain ⟨x, hx, hxeq⟩ := exists_monotoneBlockSensitivityFor_eq hz
    rw [← hxeq]
    exact (monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt f x).trans
      (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hx)
  · push Not at hz
    rw [monotoneBlockSensitivityFor_eq_zero_of_forall_ne hz,
      fractionalMonotoneBlockSensitivityFor_eq_zero_of_forall_ne hz]
    simp

/-- Every monotone measure is bounded above by its classical analogue. -/
theorem monotoneSensitivityAt_le_sensitivityAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt f x ≤ sensitivityAt f x := by
  rw [monotoneSensitivityAt_eq_card]
  apply card_le_sensitivityAt
  intro i hi
  rw [Finset.mem_filter] at hi
  simpa [isSensitiveCoord_iff, hi.2.1] using hi.2.2

theorem monotoneSensitivity_le_sensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity f ≤ sensitivity f :=
  monotoneSensitivity_le_iff.mpr fun x ↦
    (monotoneSensitivityAt_le_sensitivityAt f x).trans (sensitivityAt_le_sensitivity f x)

theorem monotoneBlockSensitivityAt_le_blockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneBlockSensitivityAt f x ≤ blockSensitivityAt f x := by
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq f x
  rw [← hFcard]
  exact card_le_blockSensitivityAt ⟨fun B hB ↦ (hF.1 B hB).2, hF.2⟩

theorem monotoneBlockSensitivity_le_blockSensitivity {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ blockSensitivity f :=
  monotoneBlockSensitivity_le_iff.mpr fun x ↦
    (monotoneBlockSensitivityAt_le_blockSensitivityAt f x).trans
      (blockSensitivityAt_le_blockSensitivity f x)

theorem fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ fractionalBlockSensitivityAt f x := by
  obtain ⟨b, hb, hopt⟩ := exists_optimal_fractionalMonotoneBlockWeight f x
  rw [← hopt]
  refine sum_le_fractionalBlockSensitivityAt ⟨hb.1, hb.2.1, fun B hB ↦ ?_, hb.2.2.2⟩
  exact hb.2.2.1 B fun hmon ↦ hB hmon.2

theorem fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ fractionalBlockSensitivity f :=
  fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦
    (fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
      (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

theorem monotoneCertificateAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneCertificateAt f x ≤ certificateComplexityAt f x := by
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  let S' := S.filter fun i ↦ x i = false
  have hS' : IsMonotoneCertificate f x S' := by
    refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2, fun y hxy hy ↦ hS y fun i hi ↦ ?_⟩
    cases hxi : x i
    · exact hy i (Finset.mem_filter.mpr ⟨hi, hxi⟩)
    · cases hyi : y i
      · have h := hxy i; rw [hxi, hyi] at h; exact absurd h (show ¬(true ≤ false) by decide)
      · rfl
  exact (monotoneCertificateAt_le hS').trans
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hScard)

theorem monotoneCertificate_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    monotoneCertificate f ≤ certificateComplexity f :=
  monotoneCertificate_le_iff.mpr fun x ↦
    (monotoneCertificateAt_le_certificateComplexityAt f x).trans
      (certificateComplexityAt_le_certificateComplexity f x)

/-- At the all-zero input `0^n`, every monotone measure coincides with its classical analogue. -/
theorem monotoneSensitivityAt_false {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivityAt f (fun _ ↦ false) = sensitivityAt f (fun _ ↦ false) := by
  rw [monotoneSensitivityAt_eq_card, sensitivityAt_eq_card_sensitiveCoords,
    sensitiveCoords_eq_filter]
  apply congrArg Finset.card
  ext i
  simp [isSensitiveCoord_iff]

theorem monotoneBlockSensitivityAt_false {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivityAt f (fun _ ↦ false) = blockSensitivityAt f (fun _ ↦ false) := by
  refine le_antisymm (monotoneBlockSensitivityAt_le_blockSensitivityAt f _) ?_
  classical
  have hne : (sensitiveFamilies f (fun _ ↦ false)).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hF := mem_sensitiveFamilies.mp hFmem
  have hbs : blockSensitivityAt f (fun _ ↦ false) = F.card := hFcard
  rw [hbs]
  exact card_le_monotoneBlockSensitivityAt ⟨fun B hB ↦ ⟨fun _ _ ↦ rfl, hF.1 B hB⟩, hF.2⟩

theorem fractionalMonotoneBlockSensitivityAt_false {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivityAt f (fun _ ↦ false) =
      fractionalBlockSensitivityAt f (fun _ ↦ false) := by
  refine le_antisymm (fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt f _) ?_
  obtain ⟨b, hb, hopt⟩ := exists_optimal_fractionalBlockWeight f (fun _ ↦ false)
  rw [← hopt]
  refine sum_le_fractionalMonotoneBlockSensitivityAt ⟨hb.1, hb.2.1, fun B hB ↦ ?_, hb.2.2.2⟩
  exact hb.2.2.1 B fun hs ↦ hB ⟨fun _ _ ↦ rfl, hs⟩

theorem monotoneCertificateAt_false {n : ℕ} (f : BooleanFunction n) :
    monotoneCertificateAt f (fun _ ↦ false) = certificateComplexityAt f (fun _ ↦ false) := by
  refine le_antisymm (monotoneCertificateAt_le_certificateComplexityAt f _) ?_
  obtain ⟨S, hS, hScard⟩ := exists_isMonotoneCertificate_card_eq f (fun _ ↦ false)
  rw [← hScard]
  exact certificateComplexityAt_le fun y hy ↦ hS.2 y (fun _ ↦ Bool.false_le _) hy

/-- Negating the output commutes with `restrictOnSupport`. -/
theorem restrictOnSupport_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    restrictOnSupport (fun y ↦ !f y) x = fun u ↦ !restrictOnSupport f x u := by
  funext u
  rw [restrictOnSupport_apply, restrictOnSupport_apply]

theorem monotoneSensitivityAt_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt (fun y ↦ !f y) x = monotoneSensitivityAt f x := by
  rw [monotoneSensitivityAt_eq_sensitivityAt_restrict, restrictOnSupport_not, sensitivityAt_not,
    ← monotoneSensitivityAt_eq_sensitivityAt_restrict]

theorem monotoneBlockSensitivityAt_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneBlockSensitivityAt (fun y ↦ !f y) x = monotoneBlockSensitivityAt f x := by
  rw [monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict, restrictOnSupport_not,
    blockSensitivityAt_not, ← monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict]

theorem fractionalMonotoneBlockSensitivityAt_not {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt (fun y ↦ !f y) x =
      fractionalMonotoneBlockSensitivityAt f x := by
  rw [fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict,
    restrictOnSupport_not, fractionalBlockSensitivityAt_not,
    ← fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict]

theorem monotoneCertificateAt_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneCertificateAt (fun y ↦ !f y) x = monotoneCertificateAt f x := by
  rw [monotoneCertificateAt_eq_certificateComplexityAt_restrict, restrictOnSupport_not,
    certificateComplexityAt_not, ← monotoneCertificateAt_eq_certificateComplexityAt_restrict]

theorem monotoneSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    monotoneSensitivity (fun y ↦ !f y) = monotoneSensitivity f :=
  le_antisymm
    (monotoneSensitivity_le_iff.mpr fun x ↦ by
      rw [monotoneSensitivityAt_not]; exact monotoneSensitivityAt_le_monotoneSensitivity f x)
    (monotoneSensitivity_le_iff.mpr fun x ↦ by
      rw [← monotoneSensitivityAt_not f x]; exact monotoneSensitivityAt_le_monotoneSensitivity _ x)

theorem monotoneBlockSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity (fun y ↦ !f y) = monotoneBlockSensitivity f :=
  le_antisymm
    (monotoneBlockSensitivity_le_iff.mpr fun x ↦ by
      rw [monotoneBlockSensitivityAt_not]
      exact monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f x)
    (monotoneBlockSensitivity_le_iff.mpr fun x ↦ by
      rw [← monotoneBlockSensitivityAt_not f x]
      exact monotoneBlockSensitivityAt_le_monotoneBlockSensitivity _ x)

theorem fractionalMonotoneBlockSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity (fun y ↦ !f y) = fractionalMonotoneBlockSensitivity f :=
  le_antisymm
    (fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦ by
      rw [fractionalMonotoneBlockSensitivityAt_not]
      exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f x)
    (fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦ by
      rw [← fractionalMonotoneBlockSensitivityAt_not f x]
      exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity _ x)

theorem fractionalMonotoneBlockSensitivityFor_not {n : ℕ} (f : BooleanFunction n) (z : Bool) :
    fractionalMonotoneBlockSensitivityFor (fun y ↦ !f y) z =
      fractionalMonotoneBlockSensitivityFor f (!z) := by
  refine le_antisymm
    (fractionalMonotoneBlockSensitivityFor_le_of_nonneg
      (fractionalMonotoneBlockSensitivityFor_nonneg f (!z)) fun x hx ↦ ?_)
    (fractionalMonotoneBlockSensitivityFor_le_of_nonneg
      (fractionalMonotoneBlockSensitivityFor_nonneg (fun y ↦ !f y) z) fun x hx ↦ ?_)
  · rw [fractionalMonotoneBlockSensitivityAt_not]
    exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor
      (by cases h : f x <;> cases z <;> simp_all)
  · rw [← fractionalMonotoneBlockSensitivityAt_not f x]
    exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor
      (by cases h : f x <;> cases z <;> simp_all)

theorem monotoneCertificate_not {n : ℕ} (f : BooleanFunction n) :
    monotoneCertificate (fun y ↦ !f y) = monotoneCertificate f :=
  le_antisymm
    (monotoneCertificate_le_iff.mpr fun x ↦ by
      rw [monotoneCertificateAt_not]; exact monotoneCertificateAt_le_monotoneCertificate f x)
    (monotoneCertificate_le_iff.mpr fun x ↦ by
      rw [← monotoneCertificateAt_not f x]; exact monotoneCertificateAt_le_monotoneCertificate _ x)

/-- Constant functions have `MCC = 0`. -/
theorem monotoneCertificate_const {n : ℕ} (b : Bool) :
    monotoneCertificate (fun _ : BitString n ↦ b) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine monotoneCertificate_le_iff.mpr fun x ↦ ?_
  have h0 : IsMonotoneCertificate (fun _ : BitString n ↦ b) x ∅ :=
    ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ _ ↦ rfl⟩
  exact (monotoneCertificateAt_le h0).trans_eq Finset.card_empty

theorem monotoneBlockSensitivity_eq_zero_iff {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0 x y
    have hall : ∀ z : BitString n, f z = f (fun _ ↦ false) := fun z ↦ by
      by_contra hne
      have hB : IsMonotoneSensitiveBlock f (fun _ ↦ false) (suppCoords z) := by
        refine ⟨fun _ _ ↦ rfl, ?_⟩
        have hflip : flipBlock (suppCoords z) (fun _ ↦ false) = z := by
          funext i
          cases hz : z i
          · rw [flipBlock_apply_of_notMem (by simp [hz])]
          · rw [flipBlock_apply_of_mem (by simp [hz])]; rfl
        rw [isSensitiveBlock_iff, hflip]
        exact hne
      have h1 : 1 ≤ monotoneBlockSensitivity f :=
        (card_le_monotoneBlockSensitivityAt (F := {suppCoords z})
          ⟨fun B hB ↦ by rwa [Finset.mem_singleton.mp hB], by simp⟩).trans
          (monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f _)
      omega
    rw [hall x, hall y]
  · intro hconst
    have hf : f = fun _ ↦ f (fun _ ↦ false) := funext fun x ↦ hconst x _
    rw [hf]
    exact Nat.eq_zero_of_le_zero ((monotoneBlockSensitivity_le_monotoneCertificate _).trans_eq
      (monotoneCertificate_const _))

/-- Restriction on `supp(x)` never increases `mbs`. -/
theorem monotoneBlockSensitivity_restrictOnSupport_le {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    monotoneBlockSensitivity (restrictOnSupport f x) ≤ monotoneBlockSensitivity f := by
  refine monotoneBlockSensitivity_le_iff.mpr fun u ↦ ?_
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq (restrictOnSupport f x) u
  let mapEmb : Block (n - weight x) ↪ Block n :=
    ⟨fun B ↦ B.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩
  have hF' : IsMonotoneSensitiveFamily f (embedZero x u) (F.map mapEmb) := by
    constructor
    · intro B hB
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      have hB'mon := hF.1 B' hB'
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
        rw [embedZero_apply_zeroEmb]
        exact hB'mon.1 k hk
      · have hflip : flipBlock (B'.map (zeroEmb x)) (embedZero x u) =
            embedZero x (flipBlock B' u) := by
          funext i
          cases hi : x i
          · rw [embedZero_apply_of_false x _ hi]
            set k := (zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩
            have hk : zeroEmb x k = i := by simp [k]
            by_cases hmem : k ∈ B'
            · have hmem' : i ∈ B'.map (zeroEmb x) := Finset.mem_map.mpr ⟨k, hmem, hk⟩
              rw [flipBlock_apply_of_mem hmem, flipBlock_apply_of_mem hmem',
                embedZero_apply_of_false x u hi]
            · have hmem' : i ∉ B'.map (zeroEmb x) := by
                rw [Finset.mem_map]
                rintro ⟨k', hk', heq⟩
                exact hmem (((zeroEmb x).injective (heq.trans hk.symm)) ▸ hk')
              rw [flipBlock_apply_of_notMem hmem, flipBlock_apply_of_notMem hmem',
                embedZero_apply_of_false x u hi]
          · have hnot : i ∉ B'.map (zeroEmb x) := by
              rw [Finset.mem_map]
              rintro ⟨k, -, rfl⟩
              exact Bool.false_ne_true ((zeroEmb_apply_false x k).symm.trans hi)
            rw [flipBlock_apply_of_notMem hnot, embedZero_apply_of_true x _ hi,
              embedZero_apply_of_true x _ hi]
        change f (flipBlock (B'.map (zeroEmb x)) (embedZero x u)) ≠ f (embedZero x u)
        rw [hflip]
        simpa [isSensitiveBlock_iff, restrictOnSupport_apply] using hB'mon.2
    · intro A hA B hB hneAB
      obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      have hne' : A' ≠ B' := fun h ↦ hneAB (congrArg mapEmb h)
      change Disjoint (mapEmb A') (mapEmb B')
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_map.mp hiA
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_map.mp hiB
      exact Finset.disjoint_left.mp (hF.2 hA' hB' hne') hk1 ((zeroEmb x).injective heq ▸ hk2)
  rw [← hFcard, ← Finset.card_map mapEmb]
  exact (card_le_monotoneBlockSensitivityAt hF').trans
    (monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f _)

/-! ### Invariance under coordinate equivalences `e : Fin m ≃ Fin n` -/

theorem flipBlock_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (x : BitString m) (B : Block m) :
    (fun i : Fin n ↦ flipBlock B x (e.symm i)) =
      flipBlock (B.map e.toEmbedding) (fun i ↦ x (e.symm i)) := by
  funext i
  by_cases h : e.symm i ∈ B
  · have h' : i ∈ B.map e.toEmbedding := by
      rw [Finset.mem_map]; exact ⟨e.symm i, h, by simp⟩
    rw [flipBlock_apply_of_mem h, flipBlock_apply_of_mem h']
  · have h' : i ∉ B.map e.toEmbedding := by
      rw [Finset.mem_map]; rintro ⟨j, hj, rfl⟩; exact h (by simpa using hj)
    rw [flipBlock_apply_of_notMem h, flipBlock_apply_of_notMem h']

theorem isSensitiveBlock_reindexFun_iff {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n)
    (x : BitString m) (B : Block m) :
    IsSensitiveBlock (reindexFun e f) x B ↔
      IsSensitiveBlock f (fun i ↦ x (e.symm i)) (B.map e.toEmbedding) := by
  simp only [isSensitiveBlock_iff, reindexFun_apply, flipBlock_reindex]

theorem isMonotoneSensitiveBlock_reindexFun_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (x : BitString m) (B : Block m) :
    IsMonotoneSensitiveBlock (reindexFun e f) x B ↔
      IsMonotoneSensitiveBlock f (fun i ↦ x (e.symm i)) (B.map e.toEmbedding) := by
  simp only [isMonotoneSensitiveBlock_iff, isSensitiveBlock_reindexFun_iff]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨fun i hi ↦ ?_, hs⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa using h0 j hj
  · rintro ⟨h0, hs⟩
    refine ⟨fun j hj ↦ ?_, hs⟩
    simpa using h0 (e j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)

theorem monotoneBlockSensitivityAt_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (x : BitString m) :
    monotoneBlockSensitivityAt (reindexFun e f) x =
      monotoneBlockSensitivityAt f (fun i ↦ x (e.symm i)) := by
  let mapEmb : Block m ↪ Block n :=
    ⟨fun B ↦ B.map e.toEmbedding, fun _ _ h ↦ Finset.map_injective _ h⟩
  let mapEmb' : Block n ↪ Block m :=
    ⟨fun B ↦ B.map e.symm.toEmbedding, fun _ _ h ↦ Finset.map_injective _ h⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq (reindexFun e f) x
    rw [← hFcard, ← Finset.card_map mapEmb]
    refine card_le_monotoneBlockSensitivityAt ⟨fun B hB ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact (isMonotoneSensitiveBlock_reindexFun_iff e f x A).mp (hF.1 A hA)
    · obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      change Disjoint (mapEmb A') (mapEmb B')
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hiA
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hiB
      exact Finset.disjoint_left.mp (hF.2 hA' hB' fun h ↦ hne (congrArg mapEmb h))
        ha (e.injective heq ▸ hb)
  · obtain ⟨F, hF, hFcard⟩ :=
      exists_isMonotoneSensitiveFamily_card_eq f (fun i ↦ x (e.symm i))
    rw [← hFcard, ← Finset.card_map mapEmb']
    refine card_le_monotoneBlockSensitivityAt ⟨fun B hB ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      rw [isMonotoneSensitiveBlock_reindexFun_iff]
      have hmap : (A.map e.symm.toEmbedding).map e.toEmbedding = A := by ext i; simp
      change IsMonotoneSensitiveBlock f (fun i ↦ x (e.symm i))
        ((A.map e.symm.toEmbedding).map e.toEmbedding)
      rw [hmap]
      exact hF.1 A hA
    · obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      change Disjoint (mapEmb' A') (mapEmb' B')
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hiA
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hiB
      exact Finset.disjoint_left.mp (hF.2 hA' hB' fun h ↦ hne (congrArg mapEmb' h))
        ha (e.symm.injective heq ▸ hb)

theorem monotoneBlockSensitivity_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) :
    monotoneBlockSensitivity (reindexFun e f) = monotoneBlockSensitivity f := by
  refine le_antisymm (monotoneBlockSensitivity_le_iff.mpr fun x ↦ ?_)
    (monotoneBlockSensitivity_le_iff.mpr fun y ↦ ?_)
  · rw [monotoneBlockSensitivityAt_reindexFun]
    exact monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f _
  · have h := monotoneBlockSensitivityAt_reindexFun e f (fun j ↦ y (e j))
    have hfun : (fun i ↦ y (e (e.symm i))) = y := funext fun i ↦ by simp
    rw [hfun] at h
    rw [← h]
    exact monotoneBlockSensitivityAt_le_monotoneBlockSensitivity _ _

theorem monotoneBlockSensitivityFor_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (z : Bool) :
    monotoneBlockSensitivityFor (reindexFun e f) z = monotoneBlockSensitivityFor f z := by
  refine le_antisymm (monotoneBlockSensitivityFor_le_iff.mpr fun x hx ↦ ?_)
    (monotoneBlockSensitivityFor_le_iff.mpr fun y hy ↦ ?_)
  · rw [monotoneBlockSensitivityAt_reindexFun]
    exact monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor
      (by simpa [reindexFun_apply] using hx)
  · have h := monotoneBlockSensitivityAt_reindexFun e f (fun j ↦ y (e j))
    have hfun : (fun i ↦ y (e (e.symm i))) = y := funext fun i ↦ by simp
    rw [hfun] at h
    rw [← h]
    refine monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor ?_
    simpa [reindexFun_apply, hfun] using hy

theorem fractionalMonotoneBlockSensitivityAt_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (x : BitString m) :
    fractionalMonotoneBlockSensitivityAt (reindexFun e f) x =
      fractionalMonotoneBlockSensitivityAt f (fun i ↦ x (e.symm i)) := by
  classical
  let mapB : Block m ≃ Block n :=
    ⟨fun B ↦ B.map e.toEmbedding, fun B ↦ B.map e.symm.toEmbedding,
      fun B ↦ by ext j; simp, fun B ↦ by ext i; simp⟩
  have hmap_apply : ∀ B : Block m, mapB B = B.map e.toEmbedding := fun _ ↦ rfl
  have hmap_symm : ∀ B : Block n, (mapB.symm B).map e.toEmbedding = B := fun B ↦
    mapB.apply_symm_apply B
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hopt⟩ := exists_optimal_fractionalMonotoneBlockWeight (reindexFun e f) x
    rw [← hopt]
    let b' : Block n → ℝ := fun B ↦ b (mapB.symm B)
    have hsum : ∑ B : Block m, b B = ∑ B : Block n, b' B := by
      rw [← Equiv.sum_comp mapB b']
      simp [b']
    rw [hsum]
    refine sum_le_fractionalMonotoneBlockSensitivityAt ⟨fun _ ↦ hb.1 _, fun _ ↦ hb.2.1 _, ?_, ?_⟩
    · intro B hB
      apply hb.2.2.1
      rw [isMonotoneSensitiveBlock_reindexFun_iff, hmap_symm]
      exact hB
    · intro i
      have hcap := hb.2.2.2 (e.symm i)
      refine le_trans ?_ hcap
      apply le_of_eq
      refine Finset.sum_bij (fun B _ ↦ mapB.symm B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hB.2, rfl⟩⟩
      · intro _ _ _ _ h; exact mapB.symm.injective h
      · intro B hB
        rw [Finset.mem_filter] at hB
        refine ⟨mapB B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mapB.symm_apply_apply B⟩
        exact Finset.mem_map.mpr ⟨e.symm i, hB.2, by simp⟩
      · intro _ _; rfl
  · obtain ⟨b, hb, hopt⟩ :=
      exists_optimal_fractionalMonotoneBlockWeight f (fun i ↦ x (e.symm i))
    rw [← hopt]
    let b' : Block m → ℝ := fun B ↦ b (mapB B)
    have hsum : ∑ B : Block n, b B = ∑ B : Block m, b' B :=
      (Equiv.sum_comp mapB b).symm
    rw [hsum]
    refine sum_le_fractionalMonotoneBlockSensitivityAt ⟨fun _ ↦ hb.1 _, fun _ ↦ hb.2.1 _, ?_, ?_⟩
    · intro B hB
      apply hb.2.2.1
      rw [hmap_apply, ← isMonotoneSensitiveBlock_reindexFun_iff]
      exact hB
    · intro j
      have hcap := hb.2.2.2 (e j)
      refine le_trans ?_ hcap
      apply le_of_eq
      refine Finset.sum_bij (fun B _ ↦ mapB B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨j, hB.2, rfl⟩⟩
      · intro _ _ _ _ h; exact mapB.injective h
      · intro B hB
        rw [Finset.mem_filter] at hB
        refine ⟨mapB.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          mapB.apply_symm_apply B⟩
        exact Finset.mem_map.mpr ⟨e j, hB.2, by simp⟩
      · intro _ _; rfl

theorem fractionalMonotoneBlockSensitivity_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity (reindexFun e f) =
      fractionalMonotoneBlockSensitivity f := by
  refine le_antisymm (fractionalMonotoneBlockSensitivity_le_iff.mpr fun x ↦ ?_)
    (fractionalMonotoneBlockSensitivity_le_iff.mpr fun y ↦ ?_)
  · rw [fractionalMonotoneBlockSensitivityAt_reindexFun]
    exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f _
  · have h := fractionalMonotoneBlockSensitivityAt_reindexFun e f (fun j ↦ y (e j))
    have hfun : (fun i ↦ y (e (e.symm i))) = y := funext fun i ↦ by simp
    rw [hfun] at h
    rw [← h]
    exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity _ _

theorem fractionalMonotoneBlockSensitivityFor_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (z : Bool) :
    fractionalMonotoneBlockSensitivityFor (reindexFun e f) z =
      fractionalMonotoneBlockSensitivityFor f z := by
  refine le_antisymm
    (fractionalMonotoneBlockSensitivityFor_le_of_nonneg
      (fractionalMonotoneBlockSensitivityFor_nonneg f z) fun x hx ↦ ?_)
    (fractionalMonotoneBlockSensitivityFor_le_of_nonneg
      (fractionalMonotoneBlockSensitivityFor_nonneg (reindexFun e f) z) fun y hy ↦ ?_)
  · rw [fractionalMonotoneBlockSensitivityAt_reindexFun]
    exact fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor
      (by simpa [reindexFun_apply] using hx)
  · have h := fractionalMonotoneBlockSensitivityAt_reindexFun e f (fun j ↦ y (e j))
    have hfun : (fun i ↦ y (e (e.symm i))) = y := funext fun i ↦ by simp
    rw [hfun] at h
    rw [← h]
    refine fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor ?_
    simpa [reindexFun_apply, hfun] using hy

theorem isMonotoneBool_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    IsMonotoneBool (reindexFun e f) ↔ IsMonotoneBool f := by
  constructor
  · rintro (h | h)
    · left
      intro x y hxy
      have := h (a := fun j ↦ x (e j)) (b := fun j ↦ y (e j)) (fun j ↦ hxy (e j))
      simpa [reindexFun_apply] using this
    · right
      intro x y hxy
      have := h (a := fun j ↦ x (e j)) (b := fun j ↦ y (e j)) (fun j ↦ hxy (e j))
      simpa [reindexFun_apply] using this
  · rintro (h | h)
    · left
      intro x y hxy
      simpa [reindexFun_apply] using h fun i ↦ hxy (e.symm i)
    · right
      intro x y hxy
      simpa [reindexFun_apply] using h fun i ↦ hxy (e.symm i)

theorem isNonMonotoneBool_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    IsNonMonotoneBool (reindexFun e f) ↔ IsNonMonotoneBool f := by
  rw [isNonMonotoneBool_iff_not_isMonotoneBool, isNonMonotoneBool_iff_not_isMonotoneBool,
    isMonotoneBool_reindexFun]

theorem monomialCoeff_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n)
    (S : Finset (Fin m)) :
    monomialCoeff (reindexFun e f) S = monomialCoeff f (S.map e.toEmbedding) := by
  let mapB : Finset (Fin m) ≃ Finset (Fin n) :=
    ⟨fun U ↦ U.map e.toEmbedding, fun U ↦ U.map e.symm.toEmbedding,
      fun U ↦ by ext j; simp, fun U ↦ by ext i; simp⟩
  apply monomialCoeff_eq_of_eq_sum (reindexFun e f) (fun U ↦ monomialCoeff f (mapB U))
  intro x
  rw [reindexFun_apply, bitVal_eq_sum_monomialCoeff]
  rw [← Equiv.sum_comp mapB]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  congr 1
  change monomial ℝ (U.map e.toEmbedding) (fun i ↦ x (e.symm i)) = monomial ℝ U x
  simp [monomial]

theorem sparsity_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    sparsity (reindexFun e f) = sparsity f := by
  let mapB : Finset (Fin m) ≃ Finset (Fin n) :=
    ⟨fun U ↦ U.map e.toEmbedding, fun U ↦ U.map e.symm.toEmbedding,
      fun U ↦ by ext j; simp, fun U ↦ by ext i; simp⟩
  rw [sparsity_eq_card_monomialSupport, sparsity_eq_card_monomialSupport]
  refine Finset.card_bij (fun U _ ↦ mapB U) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hne, hnz⟩ := mem_monomialSupport.mp hU
    rw [mem_monomialSupport]
    refine ⟨hne.map, ?_⟩
    simpa [mapB, monomialCoeff_reindexFun] using hnz
  · intro _ _ _ _ h; exact mapB.injective h
  · intro V hV
    obtain ⟨hne, hnz⟩ := mem_monomialSupport.mp hV
    refine ⟨mapB.symm V, mem_monomialSupport.mpr ⟨hne.map, ?_⟩, mapB.apply_symm_apply V⟩
    rw [monomialCoeff_reindexFun]
    have hback : (mapB.symm V).map e.toEmbedding = V := mapB.apply_symm_apply V
    rw [hback]
    exact hnz

theorem monotoneCertificateAt_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) (x : BitString m) :
    monotoneCertificateAt (reindexFun e f) x =
      monotoneCertificateAt f (fun i ↦ x (e.symm i)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hScard⟩ := exists_isMonotoneCertificate_card_eq f (fun i ↦ x (e.symm i))
    rw [← hScard]
    refine (monotoneCertificateAt_le (S := S.map e.symm.toEmbedding) ⟨?_, ?_⟩).trans_eq
      (Finset.card_map _)
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact hS.1 i hi
    · intro y hxy hy
      rw [reindexFun_apply, reindexFun_apply]
      apply hS.2 (fun i ↦ y (e.symm i)) (fun i ↦ hxy (e.symm i))
      intro i hi
      exact hy (e.symm i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  · obtain ⟨S, hS, hScard⟩ := exists_isMonotoneCertificate_card_eq (reindexFun e f) x
    rw [← hScard]
    refine (monotoneCertificateAt_le (S := S.map e.toEmbedding) ⟨?_, ?_⟩).trans_eq
      (Finset.card_map _)
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      simpa using hS.1 j hj
    · intro y hxy hy
      have h := hS.2 (fun j ↦ y (e j)) (fun j ↦ by simpa using hxy (e j))
        (fun j hj ↦ hy (e j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
      simpa [reindexFun_apply] using h

theorem monotoneCertificate_reindexFun {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : BooleanFunction n) :
    monotoneCertificate (reindexFun e f) = monotoneCertificate f := by
  refine le_antisymm (monotoneCertificate_le_iff.mpr fun x ↦ ?_)
    (monotoneCertificate_le_iff.mpr fun y ↦ ?_)
  · rw [monotoneCertificateAt_reindexFun]
    exact monotoneCertificateAt_le_monotoneCertificate f _
  · have h := monotoneCertificateAt_reindexFun e f (fun j ↦ y (e j))
    have hfun : (fun i ↦ y (e (e.symm i))) = y := funext fun i ↦ by simp
    rw [hfun] at h
    rw [← h]
    exact monotoneCertificateAt_le_monotoneCertificate _ _

/-! ### Associativity equivalences for `iterComp` -/

/-- Associativity equivalence: `iterComp f (a + b)` equals `blockCompose (iterComp f a)
(iterComp f b)` up to a coordinate bijection `Fin (n ^ (a + b)) ≃ Fin (n ^ a * n ^ b)`. -/
theorem exists_equiv_iterComp_add {n : ℕ} (f : BooleanFunction n) (a b : ℕ) :
    ∃ e : Fin (n ^ (a + b)) ≃ Fin (n ^ a * n ^ b),
      iterComp f (a + b) = reindexFun e (blockCompose (iterComp f a) (iterComp f b)) := by
  induction a with
  | zero =>
    refine ⟨finCongr (by simp), ?_⟩
    funext x
    rw [iterComp_congr f (Nat.zero_add b), reindexFun_apply, reindexFun_apply,
      blockCompose_apply, iterComp_zero]
    congr 1
    funext j
    rw [unpackBlocks_apply]
    congr 1
  | succ a ih =>
    obtain ⟨e, he⟩ := ih
    have hstep : a + 1 + b = (a + b) + 1 := by omega
    let e0 : Fin (n ^ (a + 1 + b)) ≃ Fin (n ^ ((a + b) + 1)) := finCongr (by rw [hstep])
    let e1 : Fin (n ^ ((a + b) + 1)) ≃ Fin (n * n ^ (a + b)) :=
      finCongr (by rw [pow_succ, Nat.mul_comm])
    let e2 : Fin (n * n ^ (a + b)) ≃ Fin n × Fin (n ^ (a + b)) := finProdFinEquiv.symm
    let e3 : Fin n × Fin (n ^ (a + b)) ≃ Fin n × (Fin (n ^ a) × Fin (n ^ b)) :=
      Equiv.prodCongr (Equiv.refl _) (e.trans finProdFinEquiv.symm)
    let e4 : Fin n × (Fin (n ^ a) × Fin (n ^ b)) ≃ (Fin n × Fin (n ^ a)) × Fin (n ^ b) :=
      (Equiv.prodAssoc _ _ _).symm
    let e5 : (Fin n × Fin (n ^ a)) × Fin (n ^ b) ≃ Fin (n ^ (a + 1)) × Fin (n ^ b) :=
      Equiv.prodCongr
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))) (Equiv.refl _)
    let eFinal : Fin (n ^ (a + 1 + b)) ≃ Fin (n ^ (a + 1) * n ^ b) :=
      e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans finProdFinEquiv)))))
    refine ⟨eFinal, ?_⟩
    funext x
    rw [iterComp_congr f hstep, reindexFun_apply, iterComp_succ_eq_reindex, reindexFun_apply,
      blockCompose_apply, reindexFun_apply, blockCompose_apply, iterComp_succ_eq_reindex,
      reindexFun_apply, blockCompose_apply]
    congr 1
    funext i
    rw [he, reindexFun_apply, blockCompose_apply]
    congr 1
    funext j
    rw [unpackBlocks_apply]
    congr 1
    funext k
    rw [unpackBlocks_apply, unpackBlocks_apply, unpackBlocks_apply]
    congr 1
    apply eFinal.injective
    simp only [Equiv.apply_symm_apply]
    dsimp [eFinal, e0, e1, e2, e3, e4, e5]
    simp

/-- `iterComp (iterComp f a) b` equals `iterComp f (a * b)` up to a coordinate bijection. -/
theorem exists_equiv_iterComp_mul {n : ℕ} (f : BooleanFunction n) (a b : ℕ) :
    ∃ e : Fin ((n ^ a) ^ b) ≃ Fin (n ^ (a * b)),
      iterComp (iterComp f a) b = reindexFun e (iterComp f (a * b)) := by
  induction b with
  | zero =>
    refine ⟨finCongr (by simp), ?_⟩
    funext x
    rw [iterComp_zero, reindexFun_apply, iterComp_congr f (Nat.mul_zero a), reindexFun_apply,
      iterComp_zero]
    congr 1
  | succ b ih =>
    obtain ⟨eb, heb⟩ := ih
    obtain ⟨eadd, headd⟩ := exists_equiv_iterComp_add f a (a * b)
    have hmul : a * (b + 1) = a + a * b := by ring
    let e1 : Fin ((n ^ a) ^ (b + 1)) ≃ Fin (n ^ a * (n ^ a) ^ b) :=
      finCongr (by rw [pow_succ, Nat.mul_comm])
    let e2 : Fin (n ^ a * (n ^ a) ^ b) ≃ Fin (n ^ a * n ^ (a * b)) :=
      finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) eb).trans finProdFinEquiv)
    let eFinal : Fin ((n ^ a) ^ (b + 1)) ≃ Fin (n ^ (a * (b + 1))) :=
      e1.trans (e2.trans (eadd.symm.trans (finCongr (by rw [hmul]))))
    refine ⟨eFinal, ?_⟩
    funext x
    rw [iterComp_succ_eq_reindex, reindexFun_apply, blockCompose_apply,
      reindexFun_apply, iterComp_congr f hmul, reindexFun_apply, headd, reindexFun_apply,
      blockCompose_apply]
    congr 1
    funext i
    rw [heb, reindexFun_apply]
    congr 1
    funext j
    rw [unpackBlocks_apply, unpackBlocks_apply]
    congr 1
    apply eFinal.injective
    simp only [Equiv.apply_symm_apply]
    dsimp [eFinal, e1, e2]
    simp

/-! ### Non-monotonicity edge characterizations and `bs(f) ≥ 2` -/

/-- If `x ≤ y` and `f x ≠ f y`, there is a Hamming-distance-1 upward edge `(u, u ⊕ i)` between
`x` and `y` on which `f` changes in the same direction. -/
theorem exists_step_of_le_ne {n : ℕ} (f : BooleanFunction n) {x y : BitString n}
    (hxy : x ≤ y) (hne : f x ≠ f y) :
    ∃ (u : BitString n) (i : Fin n),
      u i = false ∧ f u = f x ∧ f (Function.update u i true) = f y := by
  classical
  suffices h : ∀ d : ℕ, ∀ u v : BitString n, u ≤ v → weight v - weight u = d → f u ≠ f v →
      ∃ (w : BitString n) (i : Fin n),
        w i = false ∧ f w = f u ∧ f (Function.update w i true) = f v from
    h (weight y - weight x) x y hxy rfl hne
  intro d
  induction d with
  | zero =>
    intro u v huv hd hne
    exfalso
    have hweq : weight u = weight v := le_antisymm (monotone_weight huv) (by omega)
    have hsub : suppCoords u ⊆ suppCoords v := fun i hi ↦ by
      rw [mem_suppCoords] at hi ⊢
      cases hvi : v i
      · have h := huv i; rw [hi, hvi] at h; exact absurd h (show ¬(true ≤ false) by decide)
      · rfl
    have hcard : (suppCoords u).card = (suppCoords v).card := by
      rw [card_suppCoords, card_suppCoords, hweq]
    have heq : suppCoords u = suppCoords v :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have huv_eq : u = v := by
      funext i
      have hmem : i ∈ suppCoords u ↔ i ∈ suppCoords v := by rw [heq]
      simp only [mem_suppCoords] at hmem
      cases hu : u i <;> cases hv : v i <;> simp_all
    exact hne (congrArg f huv_eq)
  | succ d ih =>
    intro u v huv hd hne
    have hdiff : ∃ i : Fin n, u i = false ∧ v i = true := by
      by_contra hall
      push Not at hall
      have hvu : v ≤ u := fun i ↦ by
        cases hui : u i
        · cases hvi : v i
          · exact le_rfl
          · exact absurd hvi (hall i hui)
        · exact Bool.le_true _
      exact hne (congrArg f (le_antisymm huv hvu))
    obtain ⟨i, hui, hvi⟩ := hdiff
    let u' := Function.update u i true
    have hu'v : u' ≤ v := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [u', hvi]
      · simp [u', hj, huv j]
    have hwu' : weight u' = weight u + 1 := weight_update_true hui
    have hwu_le : weight u' ≤ weight v := monotone_weight hu'v
    by_cases hfu' : f u' = f v
    · exact ⟨u, i, hui, rfl, hfu'⟩
    · have hfu'u : f u' = f u := by
        cases h1 : f u <;> cases h2 : f v <;> cases h3 : f u' <;> simp_all
      obtain ⟨w, j, hwj, hfw, hfw'⟩ := ih u' v hu'v (by omega) hfu'
      exact ⟨w, j, hwj, hfw.trans hfu'u, hfw'⟩

/-- Characterization of non-monotone Boolean functions via adjacent upward edges in both
directions. -/
theorem isNonMonotoneBool_iff_exists_edges {n : ℕ} (f : BooleanFunction n) :
    IsNonMonotoneBool f ↔
      (∃ (x : BitString n) (i : Fin n),
        x i = false ∧ f x = false ∧ f (Function.update x i true) = true) ∧
      (∃ (y : BitString n) (j : Fin n),
        y j = false ∧ f y = true ∧ f (Function.update y j true) = false) := by
  constructor
  · rintro ⟨hnotMono, hnotAnti⟩
    constructor
    · have hex : ∃ u v : BitString n, u ≤ v ∧ f u = false ∧ f v = true := by
        by_contra h
        push Not at h
        apply hnotAnti
        intro u v huv
        cases hu : f u <;> cases hv : f v
        · exact le_rfl
        · exact absurd hv (h u v huv hu)
        · exact Bool.false_le _
        · exact le_rfl
      obtain ⟨u, v, huv, hu, hv⟩ := hex
      obtain ⟨x, i, hxi, hfx, hfx'⟩ :=
        exists_step_of_le_ne f huv (by rw [hu, hv]; decide)
      exact ⟨x, i, hxi, hfx.trans hu, hfx'.trans hv⟩
    · have hex : ∃ u v : BitString n, u ≤ v ∧ f u = true ∧ f v = false := by
        by_contra h
        push Not at h
        apply hnotMono
        intro u v huv
        cases hu : f u <;> cases hv : f v
        · exact le_rfl
        · exact Bool.false_le _
        · exact absurd hv (h u v huv hu)
        · exact le_rfl
      obtain ⟨u, v, huv, hu, hv⟩ := hex
      obtain ⟨y, j, hyj, hfy, hfy'⟩ :=
        exists_step_of_le_ne f huv (by rw [hu, hv]; decide)
      exact ⟨y, j, hyj, hfy.trans hu, hfy'.trans hv⟩
  · rintro ⟨⟨x, i, hxi, hfx, hfx'⟩, ⟨y, j, hyj, hfy, hfy'⟩⟩
    refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
    · have hle : y ≤ Function.update y j true := fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      have h := hmono hle
      rw [hfy, hfy'] at h
      exact absurd h (show ¬(true ≤ false) by decide)
    · have hle : x ≤ Function.update x i true := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      have h := hanti hle
      rw [hfx, hfx'] at h
      exact absurd h (show ¬(true ≤ false) by decide)

/-- Every non-monotone Boolean function has `1 ≤ mbs^z(f)` for both `z ∈ {false, true}`. -/
theorem one_le_monotoneBlockSensitivityFor_of_nonMonotone {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (z : Bool) : 1 ≤ monotoneBlockSensitivityFor f z := by
  obtain ⟨⟨x, i, hxi, hfx, hfx'⟩, ⟨y, j, hyj, hfy, hfy'⟩⟩ :=
    (isNonMonotoneBool_iff_exists_edges f).mp hf
  cases z
  · have h1 : 1 ≤ monotoneSensitivityAt f x := by
      simpa using card_le_monotoneSensitivityAt (S := {i}) fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]
        exact ⟨hxi, by simp [isSensitiveCoord_iff, hxi, hfx, hfx']⟩
    exact h1.trans ((monotoneSensitivityAt_le_monotoneBlockSensitivityAt f x).trans
      (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hfx))
  · have h1 : 1 ≤ monotoneSensitivityAt f y := by
      simpa using card_le_monotoneSensitivityAt (S := {j}) fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]
        exact ⟨hyj, by simp [isSensitiveCoord_iff, hyj, hfy, hfy']⟩
    exact h1.trans ((monotoneSensitivityAt_le_monotoneBlockSensitivityAt f y).trans
      (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hfy))

/-- Every non-monotone Boolean function is surjective onto `Bool`. -/
theorem exists_eq_of_isNonMonotoneBool {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (z : Bool) : ∃ x : BitString n, f x = z := by
  obtain ⟨⟨x, -, -, hfx, _⟩, ⟨y, -, -, hfy, _⟩⟩ :=
    (isNonMonotoneBool_iff_exists_edges f).mp hf
  cases z
  · exact ⟨x, hfx⟩
  · exact ⟨y, hfy⟩

/-- Every non-monotone Boolean function has classical block sensitivity at least `2`. -/
theorem two_le_blockSensitivity_of_isNonMonotoneBool {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) : 2 ≤ blockSensitivity f := by
  obtain ⟨-, ⟨y, j, hyj, hfy, hfy'⟩⟩ := (isNonMonotoneBool_iff_exists_edges f).mp hf
  by_cases h0 : ∃ z : BitString n, z j = false ∧ f z = false
  · obtain ⟨z, hzj, hfz⟩ := h0
    let B : Block n := Finset.univ.filter fun k ↦ z k ≠ y k
    have hjB : j ∉ B := by simp [B, hzj, hyj]
    have hBsens : IsSensitiveBlock f y B := by
      rw [isSensitiveBlock_iff, flipBlock_filter_ne, hfz, hfy]; decide
    have hjsens : IsSensitiveBlock f y {j} := by
      rw [isSensitiveBlock_singleton, isSensitiveCoord_iff, hyj, Bool.not_false, hfy', hfy]; decide
    have hdisj : Disjoint B {j} := Finset.disjoint_singleton_right.mpr hjB
    have hne : B ≠ {j} := fun h ↦ hjB (h ▸ Finset.mem_singleton_self j)
    have hfam : IsSensitiveFamily f y {B, {j}} := by
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hC with rfl | hC
        · exact hBsens
        · rw [Finset.mem_singleton.mp hC]; exact hjsens
      · intro P hP Q hQ hPQ
        rcases Finset.mem_insert.mp hP with rfl | hP <;>
          rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact absurd rfl hPQ
        · rw [Finset.mem_singleton.mp hQ]; exact hdisj
        · rw [Finset.mem_singleton.mp hP]; exact hdisj.symm
        · rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hQ] at hPQ
          exact absurd rfl hPQ
    have hcard : ({B, {j}} : Finset (Block n)).card = 2 := Finset.card_pair hne
    rw [← hcard]
    exact card_le_blockSensitivity hfam
  · push Not at h0
    have h1 : ∃ z : BitString n, z j = true ∧ f z = true := by
      by_contra hall
      push Not at hall
      apply hf.2
      intro u v huv
      cases huj : u j <;> cases hvj : v j
      · have hfu : f u = true := by cases hu : f u; exacts [absurd hu (h0 u huj), rfl]
        have hfv : f v = true := by cases hv : f v; exacts [absurd hv (h0 v hvj), rfl]
        rw [hfu, hfv]
      · have hfu : f u = true := by cases hu : f u; exacts [absurd hu (h0 u huj), rfl]
        have hfv : f v = false := by cases hv : f v; exacts [rfl, absurd hv (hall v hvj)]
        rw [hfu, hfv]; exact Bool.false_le _
      · have h := huv j; rw [huj, hvj] at h; exact absurd h (show ¬(true ≤ false) by decide)
      · have hfu : f u = false := by cases hu : f u; exacts [rfl, absurd hu (hall u huj)]
        have hfv : f v = false := by cases hv : f v; exacts [rfl, absurd hv (hall v hvj)]
        rw [hfu, hfv]
    obtain ⟨z, hzj, hfz⟩ := h1
    let y' := Function.update y j true
    have hy'j : y' j = true := by simp [y']
    let B : Block n := Finset.univ.filter fun k ↦ z k ≠ y' k
    have hjB : j ∉ B := by simp [B, hzj, hy'j]
    have hBsens : IsSensitiveBlock f y' B := by
      rw [isSensitiveBlock_iff, flipBlock_filter_ne, hfz, hfy']; decide
    have hjsens : IsSensitiveBlock f y' {j} := by
      rw [isSensitiveBlock_singleton, isSensitiveCoord_iff, hy'j, Bool.not_true]
      have hback : Function.update y' j false = y := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hyj]
        · simp [y', hk]
      rw [hback, hfy, hfy']; decide
    have hdisj : Disjoint B {j} := Finset.disjoint_singleton_right.mpr hjB
    have hne : B ≠ {j} := fun h ↦ hjB (h ▸ Finset.mem_singleton_self j)
    have hfam : IsSensitiveFamily f y' {B, {j}} := by
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hC with rfl | hC
        · exact hBsens
        · rw [Finset.mem_singleton.mp hC]; exact hjsens
      · intro P hP Q hQ hPQ
        rcases Finset.mem_insert.mp hP with rfl | hP <;>
          rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact absurd rfl hPQ
        · rw [Finset.mem_singleton.mp hQ]; exact hdisj
        · rw [Finset.mem_singleton.mp hP]; exact hdisj.symm
        · rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hQ] at hPQ
          exact absurd rfl hPQ
    have hcard : ({B, {j}} : Finset (Block n)).card = 2 := Finset.card_pair hne
    rw [← hcard]
    exact card_le_blockSensitivity hfam

/-- Block composition of two monotone functions is monotone. -/
theorem isMonotoneBool_blockCompose {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : IsMonotoneBool f) (hg : IsMonotoneBool g) :
    IsMonotoneBool (blockCompose f g) := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · left; intro x y hxy; rw [blockCompose_apply, blockCompose_apply]
    exact hf fun i ↦ hg fun j ↦ by rw [unpackBlocks_apply, unpackBlocks_apply]; exact hxy _
  · right; intro x y hxy; rw [blockCompose_apply, blockCompose_apply]
    exact hf fun i ↦ hg fun j ↦ by rw [unpackBlocks_apply, unpackBlocks_apply]; exact hxy _
  · right; intro x y hxy; rw [blockCompose_apply, blockCompose_apply]
    exact hf fun i ↦ hg fun j ↦ by rw [unpackBlocks_apply, unpackBlocks_apply]; exact hxy _
  · left; intro x y hxy; rw [blockCompose_apply, blockCompose_apply]
    exact hf fun i ↦ hg fun j ↦ by rw [unpackBlocks_apply, unpackBlocks_apply]; exact hxy _

/-- Iterated composition of a monotone function is monotone for all `l`. -/
theorem isMonotoneBool_iterComp {n : ℕ} {f : BooleanFunction n} (hf : IsMonotoneBool f) (l : ℕ) :
    IsMonotoneBool (iterComp f l) := by
  induction l with
  | zero =>
    left
    intro x y hxy
    rw [iterComp_zero, iterComp_zero]
    exact hxy _
  | succ l ih =>
    rw [iterComp_succ_eq_reindex, isMonotoneBool_reindexFun]
    exact isMonotoneBool_blockCompose hf ih

/-- Block composition `f ∘ g` of a non-monotone `f` with any nonconstant `g` is non-monotone. -/
theorem isNonMonotoneBool_blockCompose {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : IsNonMonotoneBool f) (hg0 : ∃ u, g u = false) (hg1 : ∃ v, g v = true) :
    IsNonMonotoneBool (blockCompose f g) := by
  obtain ⟨u, hu⟩ := hg0
  obtain ⟨v, hv⟩ := hg1
  obtain ⟨⟨x, i, hxi, hfx, hfx'⟩, ⟨y, j, hyj, hfy, hfy'⟩⟩ :=
    (isNonMonotoneBool_iff_exists_edges f).mp hf
  have hex_g : ∃ a b : BitString m, a ≤ b ∧ g a ≠ g b := by
    by_cases h0 : g (fun _ ↦ false) = false
    · exact ⟨fun _ ↦ false, v, fun _ ↦ Bool.false_le _, by rw [h0, hv]; decide⟩
    · have h0t : g (fun _ ↦ false) = true := by cases h : g (fun _ ↦ false) <;> simp_all
      exact ⟨fun _ ↦ false, u, fun _ ↦ Bool.false_le _, by rw [h0t, hu]; decide⟩
  obtain ⟨a, b, hab, hgab⟩ := hex_g
  have hnotMono : ¬Monotone (blockCompose f g) := by
    intro hmono
    cases ha : g a <;> cases hb : g b
    · exact hgab (ha.trans hb.symm)
    · let p1 := packBlocks fun k ↦ if y k then b else a
      let q1 := packBlocks fun k ↦ if k = j then b else if y k then b else a
      have hpq : p1 ≤ q1 := fun idx ↦ by
        simp only [p1, q1, packBlocks_apply]
        by_cases h1 : (finProdFinEquiv.symm idx).1 = j
        · simp only [h1, ↓reduceIte, hyj, Bool.false_eq_true]
          exact hab _
        · simp only [h1, ↓reduceIte]
          exact le_rfl
      have hfp1 : blockCompose f g p1 = true := by
        rw [blockCompose_packBlocks]; convert hfy using 2
        funext k; cases y k <;> simp [ha, hb]
      have hfq1 : blockCompose f g q1 = false := by
        rw [blockCompose_packBlocks]; convert hfy' using 2
        funext k; by_cases hk : k = j
        · subst hk; simp [hb]
        · simp [hk]; cases y k <;> simp [ha, hb]
      have h := hmono hpq; rw [hfp1, hfq1] at h; exact absurd h (show ¬(true ≤ false) by decide)
    · let p1 := packBlocks fun k ↦ if k = i then a else if x k then a else b
      let q1 := packBlocks fun k ↦ if k = i then b else if x k then a else b
      have hpq : p1 ≤ q1 := fun idx ↦ by
        simp only [p1, q1, packBlocks_apply]
        split_ifs <;> first | exact hab _ | exact le_rfl
      have hfp1 : blockCompose f g p1 = true := by
        rw [blockCompose_packBlocks]; convert hfx' using 2
        funext k; by_cases hk : k = i
        · subst hk; simp [ha]
        · simp [hk]; cases x k <;> simp [ha, hb]
      have hfq1 : blockCompose f g q1 = false := by
        rw [blockCompose_packBlocks]; convert hfx using 2
        funext k; by_cases hk : k = i
        · subst hk; simp [hb, hxi]
        · simp [hk]; cases x k <;> simp [ha, hb]
      have h := hmono hpq; rw [hfp1, hfq1] at h; exact absurd h (show ¬(true ≤ false) by decide)
    · exact hgab (ha.trans hb.symm)
  have hnotAnti : ¬Antitone (blockCompose f g) := by
    intro hanti
    cases ha : g a <;> cases hb : g b
    · exact hgab (ha.trans hb.symm)
    · let p1 := packBlocks fun k ↦ if x k then b else a
      let q1 := packBlocks fun k ↦ if k = i then b else if x k then b else a
      have hpq : p1 ≤ q1 := fun idx ↦ by
        simp only [p1, q1, packBlocks_apply]
        by_cases h1 : (finProdFinEquiv.symm idx).1 = i
        · simp only [h1, ↓reduceIte, hxi, Bool.false_eq_true]
          exact hab _
        · simp only [h1, ↓reduceIte]
          exact le_rfl
      have hfp1 : blockCompose f g p1 = false := by
        rw [blockCompose_packBlocks]; convert hfx using 2
        funext k; cases x k <;> simp [ha, hb]
      have hfq1 : blockCompose f g q1 = true := by
        rw [blockCompose_packBlocks]; convert hfx' using 2
        funext k; by_cases hk : k = i
        · subst hk; simp [hb]
        · simp [hk]; cases x k <;> simp [ha, hb]
      have h := hanti hpq; rw [hfp1, hfq1] at h; exact absurd h (show ¬(true ≤ false) by decide)
    · let p1 := packBlocks fun k ↦ if k = j then a else if y k then a else b
      let q1 := packBlocks fun k ↦ if k = j then b else if y k then a else b
      have hpq : p1 ≤ q1 := fun idx ↦ by
        simp only [p1, q1, packBlocks_apply]
        split_ifs <;> first | exact hab _ | exact le_rfl
      have hfp1 : blockCompose f g p1 = false := by
        rw [blockCompose_packBlocks]; convert hfy' using 2
        funext k; by_cases hk : k = j
        · subst hk; simp [ha]
        · simp [hk]; cases y k <;> simp [ha, hb]
      have hfq1 : blockCompose f g q1 = true := by
        rw [blockCompose_packBlocks]; convert hfy using 2
        funext k; by_cases hk : k = j
        · subst hk; simp [hb, hyj]
        · simp [hk]; cases y k <;> simp [ha, hb]
      have h := hanti hpq; rw [hfp1, hfq1] at h; exact absurd h (show ¬(true ≤ false) by decide)
    · exact hgab (ha.trans hb.symm)
  exact ⟨hnotMono, hnotAnti⟩

/-- Iterated composition of a non-monotone Boolean function is non-monotone for all `l ≥ 1`. -/
theorem isNonMonotoneBool_iterComp {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) {l : ℕ} (hl : 1 ≤ l) :
    IsNonMonotoneBool (iterComp f l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero =>
      rw [iterComp_one_eq_reindex, isNonMonotoneBool_reindexFun]
      exact hf
    | succ l =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le l))
      rw [iterComp_succ_eq_reindex, isNonMonotoneBool_reindexFun]
      exact isNonMonotoneBool_blockCompose hf
        (exists_eq_of_isNonMonotoneBool hprev false)
        (exists_eq_of_isNonMonotoneBool hprev true)

end Papers.arxiv_2406_07859
