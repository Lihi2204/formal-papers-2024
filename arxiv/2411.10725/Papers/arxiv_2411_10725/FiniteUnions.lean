module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_10725.Defs
public import Papers.arxiv_2411_10725.PrimeAvoidance
public import Papers.arxiv_2411_10725.RingoidIdeals
public import Papers.arxiv_2411_10725.SemiringIdeals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Finite Unions of Subtractive Ideals

This module formalizes Section 4 (`\label{sec:finiteunions}`, lines 564–614) of Peyman Nasehpour's
paper *"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`), generalizing McCoy's
finite-union intersection lemma and power-inclusion theorem, McAdam's radical ideal avoidance,
McCoy's semiprime ideal avoidance, and Pathak–Goswami's `T`-semiprime `2`-absorbing ideal
avoidance to subtractive commutative semirings. All results are proved under standard Lean axioms.

## Main declarations

* `IsEfficientCovering`, `isEfficientCovering_def`, `isEfficientCovering_iff`: efficient finite
  coverings `I ⊆ ⋃ i, A i` of an ideal by a finite family of ideals in a commutative semiring.
* `coe_eq_iUnion_inf_of_subset`, `isEfficientCovering_inf_left`: reduction of an efficient
  covering `I ⊆ ⋃ i, A i` to the equality covering `I = ⋃ i, (I ⊓ A i)`.
* `mccoy_finite_intersection_eq`, `mccoy_finite_intersection_inf`: repaired equality and
  relativized-intersection forms of McCoy's finite-intersection lemma for subtractive ideals.
* `finiteintersectionmccoy_literal_false`, `finiteintersectionmccoy_literal_neg`: counterexample
  to the literal statement of McCoy's finite-intersection lemma when `I ⊂ ⋃ i, A i`, constructed
  on the `16`-element commutative ring `TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)`.
* `mccoy_finite_intersection_thm`, `mccoy_finite_intersection_thm_witness`: McCoy's theorem
  (`∃ k > 0, I ^ k ≤ ⨅ i, A i`) for efficient coverings in a subtractive commutative semiring,
  together with a non-vacuous `n = 3` witness requiring `k ≥ 2`.
* `mcadam_radical_ideal_avoidance`, `mcadam_radical_ideal_avoidance_of_ge_two`,
  `mcadam_radical_ideal_avoidance_of_forall`: McAdam's radical ideal avoidance for subtractive
  commutative semirings (with at most two non-radical ideals).
* `mccoy_semiprime_avoidance`, `mccoy_semiprime_avoidance_of_ge_two`,
  `mccoy_semiprime_avoidance_of_forall`: McCoy's semiprime ideal avoidance for subtractive
  commutative semirings (with at most two non-semiprime ideals).
* `semiprime_avoidance_twoAbsorbing_colon`, `semiprime_avoidance_twoAbsorbing`,
  `semiprime_avoidance_twoAbsorbing_span_mul`: avoidance of finite unions of `T`-semiprime
  `2`-absorbing ideals in subtractive commutative semirings.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`), Introduction (line 112) and
  Section 4 (`\label{sec:finiteunions}`, lines 564–614):
  * Line 112 & line 569: `IsEfficientCovering`.
  * Lemma `\label{finiteintersectionmccoy}` (lines 568–574): `mccoy_finite_intersection_eq`,
    `mccoy_finite_intersection_inf`, `finiteintersectionmccoy_literal_false`,
    `finiteintersectionmccoy_literal_neg`.
  * Theorem `\label{finiteintersectionmccoythm}` (lines 578–589): `mccoy_finite_intersection_thm`,
    `mccoy_finite_intersection_thm_witness`.
  * Corollary `\label{mcadamradicalidealavoidancelemma}` (lines 593–598):
    `mcadam_radical_ideal_avoidance`, `mcadam_radical_ideal_avoidance_of_ge_two`.
  * Corollary `\label{mccoysemiprimeavoidancelemma}` (lines 602–603):
    `mccoy_semiprime_avoidance`, `mccoy_semiprime_avoidance_of_ge_two`.
  * Theorem `\label{semiprimeavoidance2absorbing}` (lines 607–613):
    `semiprime_avoidance_twoAbsorbing`, `semiprime_avoidance_twoAbsorbing_span_mul`,
    `semiprime_avoidance_twoAbsorbing_colon`.

## Formalization Notes formalized with counterexamples

1. **Lemma (`\label{finiteintersectionmccoy}`, line 569)**: states that for `n ≥ 3` and subtractive
   ideals `I` and `A₁, …, Aₙ` such that `I ⊆ ⋃ᵢ Aᵢ` is efficient, the intersection of any `n - 1`
   of the ideals `Aᵢ` equals `⋂ᵢ Aᵢ`. In the proof (line 573), the author reduces to `I = ⋃ᵢ Aᵢ`
   by replacing `Aᵢ` with `I ∩ Aᵢ`, and then asserts that `x + aₙ ∈ I` for an arbitrary
   `x ∈ ⋂_{i=1}^{n-1} Aᵢ`; when `I ⊂ ⋃ᵢ Aᵢ`, an element `x ∈ ⋂_{i=1}^{n-1} Aᵢ` outside `I` need
   not lie in `Aₙ`. Formalized with both repaired forms — `mccoy_finite_intersection_eq` (under
   `(I : Set S) = ⋃ i, A i`) and `mccoy_finite_intersection_inf` (giving
   `I ⊓ ⨅_{i ≠ j} A i = I ⊓ ⨅_i A i` under `IsEfficientCovering I A`) — together with the
   counterexample `finiteintersectionmccoy_literal_false` on
   `TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)`.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Efficient coverings of ideals -/

/-- A finite covering `I ⊆ ⋃ i, A i` of an ideal `I` by ideals `A : Fin n → Ideal S` of a
commutative semiring `S` is efficient if `I` is not contained in the union of any `n - 1` of the
ideals `A i`. -/
def IsEfficientCovering {S : Type*} [CommSemiring S] {n : ℕ} (I : Ideal S)
    (A : Fin n → Ideal S) : Prop :=
  (I : Set S) ⊆ (⋃ i : Fin n, (A i : Set S)) ∧
    ∀ j : Fin n, ¬ (I : Set S) ⊆ ⋃ (i : Fin n) (_ : i ≠ j), (A i : Set S)

/-- Unfolding lemma for `IsEfficientCovering`. -/
theorem isEfficientCovering_def {S : Type*} [CommSemiring S] {n : ℕ} (I : Ideal S)
    (A : Fin n → Ideal S) :
    IsEfficientCovering I A =
      ((I : Set S) ⊆ (⋃ i : Fin n, (A i : Set S)) ∧
        ∀ j : Fin n, ¬ (I : Set S) ⊆ ⋃ (i : Fin n) (_ : i ≠ j), (A i : Set S)) :=
  (rfl)

/-- Characterization of `IsEfficientCovering`. -/
@[simp, grind =]
theorem isEfficientCovering_iff {S : Type*} [CommSemiring S] {n : ℕ} {I : Ideal S}
    {A : Fin n → Ideal S} :
    IsEfficientCovering I A ↔
      (I : Set S) ⊆ (⋃ i : Fin n, (A i : Set S)) ∧
        ∀ j : Fin n, ¬ (I : Set S) ⊆ ⋃ (i : Fin n) (_ : i ≠ j), (A i : Set S) :=
  Iff.rfl

/-- Every ideal of a subtractive commutative semiring is subtractive. -/
theorem IsSubtractiveSemiring.isSubtractive {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) (I : Ideal S) : I.IsSubtractive :=
  isSubtractiveSemiring_iff.mp hsub I inferInstance

/-- Every commutative ring is a subtractive commutative semiring. -/
theorem isSubtractiveSemiring_of_commRing (R : Type*) [CommRing R] :
    IsSubtractiveSemiring R :=
  isSubtractiveSemiring_iff.mpr fun _ _ ↦ inferInstance

/-- If `I ⊆ ⋃ i, A i`, then `I` equals the union `⋃ i, (I ⊓ A i)` as sets. -/
theorem coe_eq_iUnion_inf_of_subset {S : Type*} [CommSemiring S] {n : ℕ} {I : Ideal S}
    {A : Fin n → Ideal S} (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (A i : Set S)) :
    (I : Set S) = ⋃ i : Fin n, ((I ⊓ A i : Ideal S) : Set S) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, ⟨hx, hxi⟩⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact hxi.1

/-- Intersecting each covering ideal with `I` preserves efficiency of the covering. -/
theorem isEfficientCovering_inf_left {S : Type*} [CommSemiring S] {n : ℕ} {I : Ideal S}
    {A : Fin n → Ideal S} (heff : IsEfficientCovering I A) :
    IsEfficientCovering I (fun i ↦ I ⊓ A i) := by
  rw [isEfficientCovering_iff] at heff ⊢
  refine ⟨(coe_eq_iUnion_inf_of_subset heff.1).subset, fun j hsub ↦ heff.2 j ?_⟩
  refine hsub.trans ?_
  intro x hx
  simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_inf] at hx ⊢
  obtain ⟨i, hij, _, hxi⟩ := hx
  exact ⟨i, hij, hxi⟩

private theorem avoidance_two_ideals_of_subtractive {S : Type*} [CommSemiring S]
    {I A B : Ideal S} (hcov : (I : Set S) ⊆ (A : Set S) ∪ (B : Set S))
    (hA : A.IsSubtractive) (hB : B.IsSubtractive) : I ≤ A ∨ I ≤ B := by
  have hcov' :
      (idealToRingoidIdeal I : Set S) ⊆
        (idealToRingoidIdeal A : Set S) ∪ (idealToRingoidIdeal B : Set S) := by
    rwa [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal, coe_idealToRingoidIdeal]
  rcases avoidance_of_subtractive_ideals hcov'
      (idealToRingoidIdeal_isSubtractive_iff.mpr hA)
      (idealToRingoidIdeal_isSubtractive_iff.mpr hB) with hle | hle
  · rw [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal] at hle
    exact Or.inl hle
  · rw [coe_idealToRingoidIdeal, coe_idealToRingoidIdeal] at hle
    exact Or.inr hle

private theorem exists_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ i : Fin n, i ≠ j := by
  by_cases hj : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩

/-! ### McCoy's finite-intersection lemma and counterexample to the literal statement -/

/-- Equality form of McCoy's finite-intersection lemma for subtractive ideals: if `n ≥ 3`,
`A₀, …, Aₙ₋₁` are subtractive ideals of a commutative semiring `S` whose union equals `I`, and no
`n - 1` of the `A i` cover `I`, then the intersection of any `n - 1` of the ideals `A i` coincides
with `⨅ i, A i`. -/
theorem mccoy_finite_intersection_eq {S : Type*} [CommSemiring S] {n : ℕ} (hn : 3 ≤ n)
    (I : Ideal S) (A : Fin n → Ideal S) (hA : ∀ i : Fin n, (A i).IsSubtractive)
    (hcov : (I : Set S) = ⋃ i : Fin n, (A i : Set S))
    (heff : ∀ j : Fin n, ¬ (I : Set S) ⊆ ⋃ (i : Fin n) (_ : i ≠ j), (A i : Set S))
    (j : Fin n) :
    (⨅ (i : Fin n) (_ : i ≠ j), A i) = ⨅ i : Fin n, A i := by
  refine le_antisymm ?_ ?_
  · intro x hx
    simp only [Submodule.mem_iInf] at hx ⊢
    intro k
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨i₀, hi₀⟩ := exists_ne_of_three_le hn k
      have hxI : x ∈ I := by
        have hxU : x ∈ ⋃ i : Fin n, (A i : Set S) := Set.mem_iUnion.mpr ⟨i₀, hx i₀ hi₀⟩
        rwa [← hcov] at hxU
      obtain ⟨a, haI, hanot⟩ := Set.not_subset.mp (heff k)
      have hanot' : ∀ i : Fin n, i ≠ k → a ∉ A i := fun i hik hai ↦
        hanot (Set.mem_iUnion₂.mpr ⟨i, hik, hai⟩)
      have hak : a ∈ A k := by
        have haU : a ∈ ⋃ i : Fin n, (A i : Set S) := hcov ▸ haI
        obtain ⟨m, ham⟩ := Set.mem_iUnion.mp haU
        by_cases hmk : m = k
        · exact hmk ▸ ham
        · exact absurd ham (hanot' m hmk)
      have hsumU : x + a ∈ ⋃ i : Fin n, (A i : Set S) := hcov ▸ I.add_mem hxI haI
      obtain ⟨m, hsum_m⟩ := Set.mem_iUnion.mp hsumU
      by_cases hmk : m = k
      · subst hmk
        have := hA m
        exact Ideal.mem_of_add_mem_right hsum_m hak
      · have := hA m
        exact absurd (Ideal.mem_of_add_mem_left hsum_m (hx m hmk)) (hanot' m hmk)
    · exact hx k hkj
  · intro x hx
    simp only [Submodule.mem_iInf] at hx ⊢
    exact fun i _ ↦ hx i

/-- Relativized-intersection (inclusion) form of McCoy's finite-intersection lemma: if `n ≥ 3` and
`I` and `A₀, …, Aₙ₋₁` are subtractive ideals of a commutative semiring `S` such that
`IsEfficientCovering I A` holds, then intersecting `I` with any `n - 1` of the `A i` coincides with
`I ⊓ ⨅ i, A i`. -/
theorem mccoy_finite_intersection_inf {S : Type*} [CommSemiring S] {n : ℕ} (hn : 3 ≤ n)
    (I : Ideal S) (hI : I.IsSubtractive) (A : Fin n → Ideal S)
    (hA : ∀ i : Fin n, (A i).IsSubtractive) (heff : IsEfficientCovering I A) (j : Fin n) :
    I ⊓ (⨅ (i : Fin n) (_ : i ≠ j), A i) = I ⊓ (⨅ i : Fin n, A i) := by
  let A' : Fin n → Ideal S := fun i ↦ I ⊓ A i
  have hA' : ∀ i : Fin n, (A' i).IsSubtractive := fun i ↦ by
    have := hI
    have := hA i
    infer_instance
  have heff' := isEfficientCovering_inf_left heff
  have hcov' : (I : Set S) = ⋃ i : Fin n, (A' i : Set S) :=
    coe_eq_iUnion_inf_of_subset (isEfficientCovering_iff.mp heff).1
  have heq := mccoy_finite_intersection_eq hn I A' hA' hcov'
    (isEfficientCovering_iff.mp heff').2 j
  have hleft : I ⊓ (⨅ (i : Fin n) (_ : i ≠ j), A i) = ⨅ (i : Fin n) (_ : i ≠ j), A' i := by
    obtain ⟨i₀, hi₀⟩ := exists_ne_of_three_le hn j
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, A']
    exact ⟨fun ⟨hxI, hxA⟩ i _ ↦ ⟨hxI, hxA i ‹_›⟩,
      fun h ↦ ⟨(h i₀ hi₀).1, fun i hij ↦ (h i hij).2⟩⟩
  have hright : I ⊓ (⨅ i : Fin n, A i) = ⨅ i : Fin n, A' i := by
    let i₀ : Fin n := ⟨0, by omega⟩
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, A']
    exact ⟨fun ⟨hxI, hxA⟩ i ↦ ⟨hxI, hxA i⟩, fun h ↦ ⟨(h i₀).1, fun i ↦ (h i).2⟩⟩
  rw [hleft, hright, heq]

section LiteralCounterexample

private abbrev CounterexampleRing : Type :=
  TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcast : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  match hv : x.val with
  | 0 => left; rw [← hcast, hv]; rfl
  | 1 => right; rw [← hcast, hv]; rfl
  | _ + 2 => omega

private theorem tsze_mul_eq_inr_smul (r z : CounterexampleRing) (hz : z.fst = 0) :
    r * z = TrivSqZeroExt.inr (r.fst • z.snd) := by
  have hz_eq : z = TrivSqZeroExt.inr z.snd :=
    TrivSqZeroExt.ext (by simp [hz]) (by simp)
  have hr_eq : r = TrivSqZeroExt.inl r.fst + TrivSqZeroExt.inr r.snd :=
    TrivSqZeroExt.ext (by simp) (by simp)
  conv_lhs => rw [hr_eq, hz_eq]
  rw [add_mul, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inr, add_zero]

private theorem tsze_span_fst_and_coord_zero {X : Set CounterexampleRing} (k : Fin 3)
    (hX : ∀ x ∈ X, x.fst = 0 ∧ x.snd k = 0) {z : CounterexampleRing} (hz : z ∈ Ideal.span X) :
    z.fst = 0 ∧ z.snd k = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => simp
  | add x y _ _ hx hy =>
    simp [hx.1, hy.1, hx.2, hy.2]
  | smul r x _ hx =>
    rw [smul_eq_mul, tsze_mul_eq_inr_smul r x hx.1]
    simp [hx.2]

private theorem tsze_span_eq_coords {X : Set CounterexampleRing}
    (hX : ∀ x ∈ X, x.fst = 0 ∧ x.snd 0 = x.snd 1 ∧ x.snd 2 = 0) {z : CounterexampleRing}
    (hz : z ∈ Ideal.span X) : z.fst = 0 ∧ z.snd 0 = z.snd 1 ∧ z.snd 2 = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => simp
  | add x y _ _ hx hy =>
    simp [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
  | smul r x _ hx =>
    rw [smul_eq_mul, tsze_mul_eq_inr_smul r x hx.1]
    simp [hx.2.1, hx.2.2]

/-- Counterexample refuting the literal statement of McCoy's finite-intersection lemma when
`I ⊂ ⋃ i, A i`: in the `16`-element commutative ring `TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)`
(where every ideal is subtractive), `I = (e₀, e₁)` is efficiently covered by `A 0 = (e₀, e₂)`,
`A 1 = (e₁, e₂)`, and `A 2 = (e₀ + e₁)`, yet `e₂ ∈ A 0 ⊓ A 1` while `e₂ ∉ A 2`, so
`⨅_{i ≠ 2} A i ≠ ⨅_i A i`. -/
theorem finiteintersectionmccoy_literal_false :
    let e₀ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 0 1)
    let e₁ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 1 1)
    let e₂ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 2 1)
    let I : Ideal (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) := Ideal.span {e₀, e₁}
    let A : Fin 3 → Ideal (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) :=
      ![Ideal.span {e₀, e₂}, Ideal.span {e₁, e₂}, Ideal.span {e₀ + e₁}]
    IsSubtractiveSemiring (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) ∧
      I.IsSubtractive ∧ (∀ i : Fin 3, (A i).IsSubtractive) ∧
      IsEfficientCovering I A ∧
      e₂ ∈ (⨅ (i : Fin 3) (_ : i ≠ 2), A i) ∧
      e₂ ∉ (⨅ i : Fin 3, A i) ∧
      (⨅ (i : Fin 3) (_ : i ≠ 2), A i) ≠ ⨅ i : Fin 3, A i := by
  let e₀ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 0 1)
  let e₁ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 1 1)
  let e₂ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 2 1)
  let I : Ideal CounterexampleRing := Ideal.span {e₀, e₁}
  let A : Fin 3 → Ideal CounterexampleRing :=
    ![Ideal.span {e₀, e₂}, Ideal.span {e₁, e₂}, Ideal.span {e₀ + e₁}]
  have hA0_mem : ∀ z ∈ A 0, z.fst = 0 ∧ z.snd 1 = 0 := fun _ hz ↦
    tsze_span_fst_and_coord_zero 1 (by rintro x (rfl | rfl) <;> simp [e₀, e₂]) hz
  have hA1_mem : ∀ z ∈ A 1, z.fst = 0 ∧ z.snd 0 = 0 := fun _ hz ↦
    tsze_span_fst_and_coord_zero 0 (by rintro x (rfl | rfl) <;> simp [e₁, e₂]) hz
  have hA2_mem : ∀ z ∈ A 2, z.fst = 0 ∧ z.snd 0 = z.snd 1 ∧ z.snd 2 = 0 := fun _ hz ↦
    tsze_span_eq_coords (by rintro x rfl; simp [e₀, e₁]) hz
  have hI_mem : ∀ z ∈ I, z.fst = 0 ∧ z.snd 2 = 0 := fun _ hz ↦
    tsze_span_fst_and_coord_zero 2 (by rintro x (rfl | rfl) <;> simp [e₀, e₁]) hz
  have hcov : (I : Set CounterexampleRing) ⊆ ⋃ i : Fin 3, (A i : Set CounterexampleRing) := by
    intro z hz
    obtain ⟨hzfst, hzsnd2⟩ := hI_mem z hz
    rcases zmod2_eq_zero_or_one (z.snd 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (z.snd 1) with h1 | h1
    · have hz0 : z = 0 := TrivSqZeroExt.ext hzfst (funext fun i ↦ by
        fin_cases i <;> simp [h0, h1, hzsnd2])
      exact Set.mem_iUnion.mpr ⟨0, hz0 ▸ (A 0).zero_mem⟩
    · have hze1 : z = e₁ := TrivSqZeroExt.ext hzfst (funext fun i ↦ by
        fin_cases i <;> simp [e₁, h0, h1, hzsnd2])
      exact Set.mem_iUnion.mpr ⟨1, hze1 ▸ Ideal.subset_span (Set.mem_insert e₁ {e₂})⟩
    · have hze0 : z = e₀ := TrivSqZeroExt.ext hzfst (funext fun i ↦ by
        fin_cases i <;> simp [e₀, h0, h1, hzsnd2])
      exact Set.mem_iUnion.mpr ⟨0, hze0 ▸ Ideal.subset_span (Set.mem_insert e₀ {e₂})⟩
    · have hze01 : z = e₀ + e₁ := TrivSqZeroExt.ext (by simp [hzfst, e₀, e₁]) (funext fun i ↦ by
        fin_cases i <;> simp [e₀, e₁, h0, h1, hzsnd2])
      exact Set.mem_iUnion.mpr ⟨2, hze01 ▸ Ideal.subset_span (Set.mem_singleton _)⟩
  have heff : IsEfficientCovering I A := by
    rw [isEfficientCovering_iff]
    refine ⟨hcov, fun j hsub ↦ ?_⟩
    fin_cases j
    · obtain ⟨i, hi, he0Ai⟩ :=
        Set.mem_iUnion₂.mp (hsub (Ideal.subset_span (Set.mem_insert e₀ {e₁})))
      fin_cases i
      · exact hi rfl
      · have h := (hA1_mem e₀ he0Ai).2; simp [e₀] at h
      · have h := (hA2_mem e₀ he0Ai).2.1; simp [e₀] at h
    · obtain ⟨i, hi, he1Ai⟩ :=
        Set.mem_iUnion₂.mp (hsub (Ideal.subset_span (Set.mem_insert_of_mem e₀ rfl)))
      fin_cases i
      · have h := (hA0_mem e₁ he1Ai).2; simp [e₁] at h
      · exact hi rfl
      · have h := (hA2_mem e₁ he1Ai).2.1; simp [e₁] at h
    · have he01I : e₀ + e₁ ∈ I := I.add_mem (Ideal.subset_span (Set.mem_insert e₀ {e₁}))
        (Ideal.subset_span (Set.mem_insert_of_mem e₀ rfl))
      obtain ⟨i, hi, he01Ai⟩ := Set.mem_iUnion₂.mp (hsub he01I)
      fin_cases i
      · have h := (hA0_mem (e₀ + e₁) he01Ai).2; simp [e₀, e₁] at h
      · have h := (hA1_mem (e₀ + e₁) he01Ai).2; simp [e₀, e₁] at h
      · exact hi rfl
  have he2_in : e₂ ∈ (⨅ (i : Fin 3) (_ : i ≠ 2), A i) := by
    simp only [Submodule.mem_iInf]
    intro i hi
    fin_cases i
    · exact Ideal.subset_span (Set.mem_insert_of_mem e₀ rfl)
    · exact Ideal.subset_span (Set.mem_insert_of_mem e₁ rfl)
    · exact absurd rfl hi
  have he2_not : e₂ ∉ (⨅ i : Fin 3, A i) := fun hmem ↦ by
    have h := (hA2_mem e₂ ((Submodule.mem_iInf A).mp hmem 2)).2.2
    simp [e₂] at h
  exact ⟨isSubtractiveSemiring_of_commRing CounterexampleRing, inferInstance,
    fun _ ↦ inferInstance, heff, he2_in, he2_not, fun heq ↦ he2_not (heq ▸ he2_in)⟩

/-- Direct refutation of the literal universally quantified statement of McCoy's
finite-intersection lemma without either `(I : Set S) = ⋃ i, A i` or intersecting with `I`. -/
theorem finiteintersectionmccoy_literal_neg :
    ¬ ∀ (S : Type) [CommSemiring S] (n : ℕ), 3 ≤ n →
      ∀ (I : Ideal S) (A : Fin n → Ideal S),
        I.IsSubtractive → (∀ i : Fin n, (A i).IsSubtractive) →
        IsEfficientCovering I A →
        ∀ j : Fin n, (⨅ (i : Fin n) (_ : i ≠ j), A i) = ⨅ i : Fin n, A i := by
  intro hall
  obtain ⟨_, hI, hA, heff, _, _, hne⟩ := finiteintersectionmccoy_literal_false
  exact hne (hall (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) 3 (le_refl 3) _ _ hI hA heff 2)

end LiteralCounterexample

/-! ### McCoy's finite-union theorem for subtractive commutative semirings -/

section McCoyTheorem

private theorem exists_minimal_finset_cover {X α : Type*} (s : Set X) (B : α → Set X)
    (F₀ : Finset α) (hcov : s ⊆ ⋃ r ∈ F₀, B r) :
    ∃ F ⊆ F₀, (s ⊆ ⋃ r ∈ F, B r) ∧ ∀ r ∈ F, ¬ s ⊆ ⋃ (q ∈ F) (_ : q ≠ r), B q := by
  classical
  generalize hd : F₀.card = d
  induction d using Nat.strong_induction_on generalizing F₀ with
  | ind d ih =>
    by_cases hmin : ∀ r ∈ F₀, ¬ s ⊆ ⋃ (q ∈ F₀) (_ : q ≠ r), B q
    · exact ⟨F₀, Finset.Subset.rfl, hcov, hmin⟩
    · push Not at hmin
      obtain ⟨r, hr, hcov'⟩ := hmin
      have hcov_erase : s ⊆ ⋃ q ∈ F₀.erase r, B q := fun x hx ↦ by
        simp only [Set.mem_iUnion, exists_prop]
        obtain ⟨q, hqF, hqr, hxq⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcov' hx
        exact ⟨q, Finset.mem_erase.mpr ⟨hqr, hqF⟩, hxq⟩
      obtain ⟨F, hFsub, hFcov, hFmin⟩ :=
        ih (F₀.erase r).card (hd ▸ Finset.card_erase_lt_of_mem hr) (F₀.erase r) hcov_erase rfl
      exact ⟨F, hFsub.trans (Finset.erase_subset r F₀), hFcov, hFmin⟩

private theorem exists_le_of_finset_card_two {S α : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {I : Ideal S} {B : α → Ideal S} {F : Finset α}
    (hm2 : F.card = 2) (hFcov : (I : Set S) ⊆ ⋃ r ∈ F, (B r : Set S)) :
    ∃ x ∈ F, I ≤ B x ∧ ∃ y ∈ F, y ≠ x := by
  classical
  obtain ⟨x, y, hxy, hFxy⟩ := Finset.card_eq_two.mp hm2
  have hxF : x ∈ F := by rw [hFxy]; exact Finset.mem_insert_self x {y}
  have hyF : y ∈ F := by rw [hFxy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hcov2 : (I : Set S) ⊆ (B x : Set S) ∪ (B y : Set S) := fun z hz ↦ by
    have hz' := hFcov hz
    rw [hFxy] at hz'
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, SetLike.mem_coe,
      exists_prop] at hz'
    rcases hz' with ⟨_, rfl | rfl, hzw⟩
    · exact Or.inl hzw
    · exact Or.inr hzw
  rcases avoidance_two_ideals_of_subtractive hcov2
      (hsub.isSubtractive (B x)) (hsub.isSubtractive (B y)) with hle | hle
  · exact ⟨x, hxF, hle, y, hyF, hxy.symm⟩
  · exact ⟨y, hyF, hle, x, hxF, hxy⟩

private theorem isEfficientCovering_of_minimal_finset {S α : Type*} [CommSemiring S]
    {I : Ideal S} {B : α → Ideal S} {F : Finset α}
    (hFcov : (I : Set S) ⊆ ⋃ r ∈ F, (B r : Set S))
    (hFmin : ∀ r ∈ F, ¬ (I : Set S) ⊆ ⋃ (q ∈ F) (_ : q ≠ r), (B q : Set S))
    (e : Fin F.card ≃ F) :
    IsEfficientCovering I (fun idx ↦ B (e idx).1) := by
  rw [isEfficientCovering_iff]
  refine ⟨fun z hz ↦ ?_, fun j hj_sub ↦ ?_⟩
  · obtain ⟨r, hrF, hzr⟩ := Set.mem_iUnion₂.mp (hFcov hz)
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨r, hrF⟩, by simpa using hzr⟩
  · refine hFmin (e j).1 (e j).2 fun z hz ↦ ?_
    obtain ⟨idx, hidx, hzB⟩ := Set.mem_iUnion₂.mp (hj_sub hz)
    have hne_val : (e idx).1 ≠ (e j).1 := fun heq ↦ hidx (e.injective (Subtype.ext heq))
    exact Set.mem_iUnion₂.mpr ⟨(e idx).1, (e idx).2, Set.mem_iUnion.mpr ⟨hne_val, hzB⟩⟩

private theorem ideal_prod_mono {S α : Type*} [CommSemiring S] {s : Finset α}
    {f g : α → Ideal S} (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (hfg a (Finset.mem_insert_self a s'))
      (ih fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))

private theorem ideal_sum_le {S α : Type*} [CommSemiring S] {s : Finset α}
    {f : α → Ideal S} {K : Ideal S} (hf : ∀ x ∈ s, f x ≤ K) :
    (∑ x ∈ s, f x) ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hf a (Finset.mem_insert_self a s'))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem ideal_prod_le_mem {S α : Type*} [CommSemiring S] {s : Finset α}
    (f : α → Ideal S) {x : α} (hx : x ∈ s) :
    (∏ y ∈ s, f y) ≤ f x :=
  Ideal.prod_le_inf.trans (Finset.inf_le hx)

private theorem prod_sup_pairs_le_iInf {S : Type*} [CommSemiring S] {n : ℕ} (hn : 3 ≤ n)
    (I : Ideal S) (A' : Fin n → Ideal S) (hA' : ∀ i : Fin n, (A' i).IsSubtractive)
    (hcov : (I : Set S) = ⋃ i : Fin n, (A' i : Set S))
    (heff : ∀ j : Fin n, ¬ (I : Set S) ⊆ ⋃ (i : Fin n) (_ : i ≠ j), (A' i : Set S)) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (A' p.1 ⊔ A' p.2)) ≤
      ⨅ i : Fin n, A' i := by
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hrew : (∏ p ∈ pairs, (A' p.1 ⊔ A' p.2)) = ∏ p ∈ pairs, (A' p.1 + A' p.2) :=
    Finset.prod_congr rfl fun p _ ↦ (Submodule.add_eq_sup (A' p.1) (A' p.2)).symm
  rw [hrew, Finset.prod_add]
  refine ideal_sum_le fun t _ ↦ ?_
  let T : Ideal S := (∏ p ∈ t, A' p.1) * ∏ p ∈ pairs \ t, A' p.2
  have hpair : ∀ a b : Fin n, a < b → T ≤ A' a ∨ T ≤ A' b := fun a b hab ↦ by
    have hp : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    by_cases hpt : (a, b) ∈ t
    · exact Or.inl (Ideal.mul_le_left.trans (ideal_prod_le_mem (fun p ↦ A' p.1) hpt))
    · exact Or.inr (Ideal.mul_le_right.trans
        (ideal_prod_le_mem (fun p ↦ A' p.2) (Finset.mem_sdiff.mpr ⟨hp, hpt⟩)))
  by_cases hex : ∃ j : Fin n, ¬ T ≤ A' j
  · obtain ⟨j, hj⟩ := hex
    have hle_others : T ≤ ⨅ (i : Fin n) (_ : i ≠ j), A' i := le_iInf₂ fun i hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hpair i j hlt).resolve_right hj
      · exact (hpair j i hgt).resolve_left hj
    rwa [mccoy_finite_intersection_eq hn I A' hA' hcov heff j] at hle_others
  · push Not at hex
    exact le_iInf hex

/-- McCoy's theorem for subtractive commutative semirings: if `n ≥ 3` and `I` and `A₀, …, Aₙ₋₁`
are ideals of a subtractive commutative semiring `S` such that `IsEfficientCovering I A` holds,
then `I ^ k ≤ ⨅ i, A i` for some positive integer `k`. -/
theorem mccoy_finite_intersection_thm {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (hn : 3 ≤ n) (I : Ideal S)
    (A : Fin n → Ideal S) (heff : IsEfficientCovering I A) :
    ∃ k : ℕ, 0 < k ∧ I ^ k ≤ ⨅ i : Fin n, A i := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let A' : Fin n → Ideal S := fun i ↦ I ⊓ A i
    have heff' : IsEfficientCovering I A' := isEfficientCovering_inf_left heff
    have hcov' : (I : Set S) = ⋃ i : Fin n, (A' i : Set S) :=
      coe_eq_iUnion_inf_of_subset (isEfficientCovering_iff.mp heff).1
    have hpair_pow : ∀ p : Fin n × Fin n,
        ∃ k : ℕ, 0 < k ∧ (p.1 < p.2 → I ^ k ≤ A' p.1 ⊔ A' p.2) := fun p ↦ by
      by_cases hab : p.1 < p.2
      · let a := p.1
        let b := p.2
        let R_rest : Finset (Fin n) := (Finset.univ.erase a).erase b
        let F₀ : Finset (Option (Fin n)) :=
          insert none (R_rest.map ⟨some, Option.some_injective (Fin n)⟩)
        let B : Option (Fin n) → Ideal S := fun o ↦ o.elim (A' a ⊔ A' b) A'
        have hF₀_card : F₀.card = n - 1 := by
          have hnone : none ∉ R_rest.map ⟨some, Option.some_injective (Fin n)⟩ := by simp
          have hb_mem : b ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩
          rw [Finset.card_insert_of_notMem hnone, Finset.card_map,
            Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_fin]
          omega
        have hcovF₀ : (I : Set S) ⊆ ⋃ o ∈ F₀, (B o : Set S) := fun x hx ↦ by
          obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp (hcov' ▸ hx)
          by_cases hra : r = a
          · exact Set.mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _,
              Submodule.mem_sup_left (hra ▸ hxr)⟩
          · by_cases hrb : r = b
            · exact Set.mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _,
                Submodule.mem_sup_right (hrb ▸ hxr)⟩
            · have hr_mem : r ∈ R_rest :=
                Finset.mem_erase.mpr ⟨hrb, Finset.mem_erase.mpr ⟨hra, Finset.mem_univ r⟩⟩
              exact Set.mem_iUnion₂.mpr ⟨some r, Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨r, hr_mem, rfl⟩), hxr⟩
        obtain ⟨F, hFF₀, hFcov, hFmin⟩ :=
          exists_minimal_finset_cover (I : Set S) (fun o ↦ (B o : Set S)) F₀ hcovF₀
        have hnoneF : none ∈ F := by
          by_contra hnone_not
          refine (isEfficientCovering_iff.mp heff').2 a fun x hx ↦ ?_
          obtain ⟨o, hoF, hxo⟩ := Set.mem_iUnion₂.mp (hFcov hx)
          rcases Finset.mem_insert.mp (hFF₀ hoF) with rfl | ho_map
          · exact absurd hoF hnone_not
          · obtain ⟨r, hr_rest, rfl⟩ := Finset.mem_map.mp ho_map
            exact Set.mem_iUnion₂.mpr
              ⟨r, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr_rest)).1, hxo⟩
        have hm_pos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨none, hnoneF⟩
        have hm_le : F.card ≤ n - 1 := hF₀_card ▸ Finset.card_le_card hFF₀
        by_cases hm1 : F.card = 1
        · obtain ⟨o, hFo⟩ := Finset.card_eq_one.mp hm1
          have honone : o = none := (Finset.mem_singleton.mp (by rwa [hFo] at hnoneF)).symm
          subst honone
          refine ⟨1, Nat.zero_lt_one, fun _ x hx ↦ ?_⟩
          have hx' := hFcov (pow_one I ▸ hx)
          rw [hFo] at hx'
          simpa [B] using hx'
        · by_cases hm2 : F.card = 2
          · obtain ⟨x, hxF, hle, y, hyF, hyx⟩ := exists_le_of_finset_card_two hsub hm2 hFcov
            exact False.elim (hFmin y hyF fun z hz ↦
              Set.mem_iUnion₂.mpr ⟨x, hxF, Set.mem_iUnion.mpr ⟨hyx.symm, hle hz⟩⟩)
          · let e : Fin F.card ≃ F := F.equivFin.symm
            obtain ⟨k, hk_pos, hk_le⟩ := ih F.card (by omega) (by omega)
              (fun idx ↦ B (e idx).1) (isEfficientCovering_of_minimal_finset hFcov hFmin e)
            refine ⟨k, hk_pos, fun _ ↦ hk_le.trans ?_⟩
            have hle_idx := iInf_le (fun idx : Fin F.card ↦ B (e idx).1) (e.symm ⟨none, hnoneF⟩)
            simpa [B, a, b] using hle_idx
      · exact ⟨1, Nat.zero_lt_one, fun h ↦ absurd h hab⟩
    choose k hk_pos hk_le using hpair_pow
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hpairs_ne : pairs.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (0 : ℕ) < 1; omega⟩⟩
    refine ⟨∑ p ∈ pairs, k p, Finset.sum_pos (fun p _ ↦ hk_pos p) hpairs_ne, ?_⟩
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (ideal_prod_mono fun p hp ↦ hk_le p (Finset.mem_filter.mp hp).2).trans <|
      (prod_sup_pairs_le_iInf hn I A' (fun i ↦ hsub.isSubtractive (A' i)) hcov'
        (isEfficientCovering_iff.mp heff').2).trans (iInf_mono fun _ ↦ inf_le_right)

/-- Non-vacuity and sharpness witness for `mccoy_finite_intersection_thm` at `n = 3`: in
`TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)`, the efficient covering of `I = (e₀, e₁)` by
`A 0 = (e₀, e₂)`, `A 1 = (e₁, e₂)`, and `A 2 = (e₀ + e₁)` satisfies `¬ I ^ 1 ≤ ⨅ i, A i` while
`I ^ 2 ≤ ⨅ i, A i`. -/
theorem mccoy_finite_intersection_thm_witness :
    let e₀ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 0 1)
    let e₁ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 1 1)
    let e₂ : TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2) := TrivSqZeroExt.inr (Pi.single 2 1)
    let I : Ideal (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) := Ideal.span {e₀, e₁}
    let A : Fin 3 → Ideal (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) :=
      ![Ideal.span {e₀, e₂}, Ideal.span {e₁, e₂}, Ideal.span {e₀ + e₁}]
    IsSubtractiveSemiring (TrivSqZeroExt (ZMod 2) (Fin 3 → ZMod 2)) ∧
      IsEfficientCovering I A ∧
      ¬ I ^ 1 ≤ (⨅ i : Fin 3, A i) ∧
      I ^ 2 ≤ ⨅ i : Fin 3, A i := by
  let e₀ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 0 1)
  let e₁ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 1 1)
  let e₂ : CounterexampleRing := TrivSqZeroExt.inr (Pi.single 2 1)
  let I : Ideal CounterexampleRing := Ideal.span {e₀, e₁}
  let A : Fin 3 → Ideal CounterexampleRing :=
    ![Ideal.span {e₀, e₂}, Ideal.span {e₁, e₂}, Ideal.span {e₀ + e₁}]
  have hI_mem : ∀ z ∈ I, z.fst = 0 ∧ z.snd 2 = 0 := fun _ hz ↦
    tsze_span_fst_and_coord_zero 2 (by
      rintro w (rfl | rfl)
      · simp [e₀]
      · simp [e₁]) hz
  obtain ⟨hsub, _, _, heff, _, _, _⟩ := finiteintersectionmccoy_literal_false
  refine ⟨hsub, heff, fun hle ↦ ?_, ?_⟩
  · have he0A1 : e₀ ∈ A 1 :=
      (Submodule.mem_iInf A).mp ((pow_one I ▸ hle) (Ideal.subset_span (Set.mem_insert e₀ {e₁}))) 1
    have hA1 : ∀ w ∈ ({e₁, e₂} : Set CounterexampleRing), w.fst = 0 ∧ w.snd 0 = 0 := by
      rintro w (rfl | rfl)
      · simp [e₁]
      · simp [e₂]
    have h : e₀.snd 0 = 0 := (tsze_span_fst_and_coord_zero 0 hA1 he0A1).2
    simp [e₀] at h
  · rw [sq, Ideal.mul_le]
    intro x hx y hy
    rw [tsze_mul_eq_inr_smul x y (hI_mem y hy).1, (hI_mem x hx).1, zero_smul,
      TrivSqZeroExt.inr_zero]
    exact (⨅ i : Fin 3, A i).zero_mem

end McCoyTheorem

/-! ### McAdam's radical ideal avoidance and McCoy's semiprime avoidance -/

section RadicalAndSemiprimeAvoidance

/-- McAdam's radical ideal avoidance for subtractive commutative semirings: if `I` is contained in
a finite union of ideals `J₀, …, Jₙ₋₁` of a subtractive commutative semiring `S` and at most two
of the ideals fail to be radical, then `I ≤ J i` for some `i`. -/
theorem mcadam_radical_ideal_avoidance {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (J : Fin n → Ideal S)
    (hrad : ∃ t : Finset (Fin n), t.card ≤ 2 ∧ ∀ i : Fin n, i ∉ t → (J i).IsRadical)
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (J i : Set S)) :
    ∃ i : Fin n, I ≤ J i := by
  classical
  obtain ⟨F, _, hFcov, hFmin⟩ := exists_minimal_finset_cover (I : Set S)
    (fun i ↦ (J i : Set S)) Finset.univ (by simpa using hcov)
  by_cases hm0 : F.card = 0
  · rw [Finset.card_eq_zero.mp hm0] at hFcov
    exact False.elim (by have h0 := hFcov I.zero_mem; simp at h0)
  · by_cases hm1 : F.card = 1
    · obtain ⟨i, hFi⟩ := Finset.card_eq_one.mp hm1
      exact ⟨i, fun x hx ↦ by have hx' := hFcov hx; rw [hFi] at hx'; simpa using hx'⟩
    · by_cases hm2 : F.card = 2
      · obtain ⟨i, _, hle, _⟩ := exists_le_of_finset_card_two hsub hm2 hFcov
        exact ⟨i, hle⟩
      · let e : Fin F.card ≃ F := F.equivFin.symm
        obtain ⟨k, _, hk_le⟩ := mccoy_finite_intersection_thm hsub (by omega) I
          (fun idx ↦ J (e idx).1) (isEfficientCovering_of_minimal_finset hFcov hFmin e)
        obtain ⟨t, ht_card, ht_rad⟩ := hrad
        have hnot_sub : ¬ F ⊆ t := fun hFt ↦ by have := Finset.card_le_card hFt; omega
        obtain ⟨i₀, hi₀F, hi₀t⟩ := Finset.not_subset.mp hnot_sub
        have hIk_le : I ^ k ≤ J i₀ := hk_le.trans <| by
          simpa using iInf_le (fun idx : Fin F.card ↦ J (e idx).1) (e.symm ⟨i₀, hi₀F⟩)
        exact ⟨i₀, fun x hx ↦ ht_rad i₀ hi₀t ⟨k, hIk_le (Ideal.pow_mem_pow hx k)⟩⟩

private theorem exists_finset_card_le_two_of_ge_two {n : ℕ} {P : Fin n → Prop}
    (hP : ∀ i : Fin n, 2 ≤ i.val → P i) :
    ∃ t : Finset (Fin n), t.card ≤ 2 ∧ ∀ i : Fin n, i ∉ t → P i := by
  refine ⟨Finset.univ.filter fun i : Fin n ↦ i.val < 2, ?_, fun i hi ↦ ?_⟩
  · calc (Finset.univ.filter fun i : Fin n ↦ i.val < 2).card
      _ ≤ (Finset.range 2).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hi ⊢
          exact hi
      _ = 2 := by simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hP i hi

/-- Index-threshold form of McAdam's radical ideal avoidance: if `(J i).IsRadical` holds for all
`i` with `2 ≤ i.val` and `I ⊆ ⋃ i, J i` in a subtractive commutative semiring, then `I ≤ J i` for
some `i`. -/
theorem mcadam_radical_ideal_avoidance_of_ge_two {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (J : Fin n → Ideal S)
    (hrad : ∀ i : Fin n, 2 ≤ i.val → (J i).IsRadical)
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (J i : Set S)) :
    ∃ i : Fin n, I ≤ J i :=
  mcadam_radical_ideal_avoidance hsub I J (exists_finset_card_le_two_of_ge_two hrad) hcov

/-- All-radical specialization of McAdam's radical ideal avoidance for subtractive commutative
semirings. -/
theorem mcadam_radical_ideal_avoidance_of_forall {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (J : Fin n → Ideal S)
    (hrad : ∀ i : Fin n, (J i).IsRadical)
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (J i : Set S)) :
    ∃ i : Fin n, I ≤ J i :=
  mcadam_radical_ideal_avoidance hsub I J ⟨∅, by simp, fun i _ ↦ hrad i⟩ hcov

/-- McCoy's semiprime ideal avoidance for subtractive commutative semirings: if `I` is contained
in a finite union of ideals `P₀, …, Pₙ₋₁` of a subtractive commutative semiring `S` and at most
two of the ideals fail to be semiprime, then `I ≤ P i` for some `i`. -/
theorem mccoy_semiprime_avoidance {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (P : Fin n → Ideal S)
    (hsemi : ∃ t : Finset (Fin n), t.card ≤ 2 ∧ ∀ i : Fin n, i ∉ t → IsSemiprimeIdeal (P i))
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ i : Fin n, I ≤ P i := by
  obtain ⟨t, ht_card, ht_semi⟩ := hsemi
  exact mcadam_radical_ideal_avoidance hsub I P
    ⟨t, ht_card, fun i hit ↦ (isSemiprimeIdeal_iff_ne_top_and_isRadical.mp (ht_semi i hit)).2⟩
    hcov

/-- Index-threshold form of McCoy's semiprime ideal avoidance: if `IsSemiprimeIdeal (P i)` holds
for all `i` with `2 ≤ i.val` and `I ⊆ ⋃ i, P i` in a subtractive commutative semiring, then
`I ≤ P i` for some `i`. -/
theorem mccoy_semiprime_avoidance_of_ge_two {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (P : Fin n → Ideal S)
    (hsemi : ∀ i : Fin n, 2 ≤ i.val → IsSemiprimeIdeal (P i))
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ i : Fin n, I ≤ P i :=
  mccoy_semiprime_avoidance hsub I P (exists_finset_card_le_two_of_ge_two hsemi) hcov

/-- All-semiprime specialization of McCoy's semiprime ideal avoidance for subtractive commutative
semirings. -/
theorem mccoy_semiprime_avoidance_of_forall {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) {n : ℕ} (I : Ideal S) (P : Fin n → Ideal S)
    (hsemi : ∀ i : Fin n, IsSemiprimeIdeal (P i))
    (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ i : Fin n, I ≤ P i :=
  mccoy_semiprime_avoidance hsub I P ⟨∅, by simp, fun i _ ↦ hsemi i⟩ hcov

end RadicalAndSemiprimeAvoidance

/-! ### Avoidance of finite unions of `T`-semiprime `2`-absorbing ideals -/

section TSemiprimeTwoAbsorbingAvoidance

/-- Equivalence between `I ≤ [P : t]`, elementwise containment `∀ a ∈ I, t * a ∈ P`, and ideal
product containment `(t) * I ≤ P` in a commutative semiring. -/
theorem le_colon_singleton_iff_span_mul_le {S : Type*} [CommSemiring S]
    {I P : Ideal S} {t : S} :
    I ≤ Submodule.colon P {t} ↔ Ideal.span ({t} : Set S) * I ≤ P := by
  rw [Ideal.mul_le]
  constructor
  · intro hle r hr a ha
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hr
    have hat : a * t ∈ P := by
      simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hle ha
    rw [smul_eq_mul, mul_assoc, mul_comm t a]
    exact P.mul_mem_left u hat
  · intro hmul a ha
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hmul t (Ideal.subset_span (Set.mem_singleton t)) a ha

/-- Residual-quotient form of `T`-semiprime `2`-absorbing ideal avoidance: if `P₀, …, Pₙ₋₁` are
`T`-semiprime `2`-absorbing ideals of a subtractive commutative semiring `S` and `I ⊆ ⋃ i, P i`,
then `I ≤ Submodule.colon (P i) {t}` for some `t ∈ T` and `i : Fin n`. -/
theorem semiprime_avoidance_twoAbsorbing_colon {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) (T : Submonoid S) {n : ℕ} (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, IsTSemiprime T (P i) ∧ (P i).IsTwoAbsorbing)
    (I : Ideal S) (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ t ∈ T, ∃ i : Fin n, I ≤ Submodule.colon (P i) {t} := by
  have hex : ∀ i : Fin n, ∃ t ∈ T, IsSemiprimeIdeal (Submodule.colon (P i) {t}) := fun i ↦
    (isTSemiprime_iff_exists_colon_isSemiprimeIdeal (hP i).2
      (isTSemiprime_iff.mp (hP i).1).1).mp (hP i).1
  classical
  choose t htT htSemi using hex
  have hP_le_colon : ∀ i : Fin n, P i ≤ Submodule.colon (P i) {t i} := fun i x hx ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (P i).mul_mem_right (t i) hx
  have hcov_colon :
      (I : Set S) ⊆ ⋃ i : Fin n, (Submodule.colon (P i) {t i} : Set S) := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, hP_le_colon i hxi⟩
  obtain ⟨i, hle⟩ :=
    mccoy_semiprime_avoidance_of_forall hsub I (fun j ↦ Submodule.colon (P j) {t j})
      htSemi hcov_colon
  exact ⟨t i, htT i, i, hle⟩

/-- Avoidance of finite unions of `T`-semiprime `2`-absorbing ideals in a subtractive commutative
semiring: if `T` is a multiplicatively closed subset of `S`, `P₀, …, Pₙ₋₁` are `T`-semiprime
`2`-absorbing ideals of `S`, and `I ⊆ ⋃ i, P i`, then `t * a ∈ P i` for all `a ∈ I`, for some
`t ∈ T` and `i : Fin n`. -/
theorem semiprime_avoidance_twoAbsorbing {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) (T : Submonoid S) {n : ℕ} (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, IsTSemiprime T (P i) ∧ (P i).IsTwoAbsorbing)
    (I : Ideal S) (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ t ∈ T, ∃ i : Fin n, ∀ a ∈ I, t * a ∈ P i := by
  obtain ⟨t, htT, i, hle⟩ := semiprime_avoidance_twoAbsorbing_colon hsub T P hP I hcov
  refine ⟨t, htT, i, fun a ha ↦ ?_⟩
  have hat : a * t ∈ P i := by
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hle ha
  rwa [mul_comm] at hat

/-- Principal-ideal product form of `T`-semiprime `2`-absorbing ideal avoidance: under the same
hypotheses, `Ideal.span {t} * I ≤ P i` for some `t ∈ T` and `i : Fin n`. -/
theorem semiprime_avoidance_twoAbsorbing_span_mul {S : Type*} [CommSemiring S]
    (hsub : IsSubtractiveSemiring S) (T : Submonoid S) {n : ℕ} (P : Fin n → Ideal S)
    (hP : ∀ i : Fin n, IsTSemiprime T (P i) ∧ (P i).IsTwoAbsorbing)
    (I : Ideal S) (hcov : (I : Set S) ⊆ ⋃ i : Fin n, (P i : Set S)) :
    ∃ t ∈ T, ∃ i : Fin n, Ideal.span ({t} : Set S) * I ≤ P i := by
  obtain ⟨t, htT, i, hle⟩ := semiprime_avoidance_twoAbsorbing_colon hsub T P hP I hcov
  exact ⟨t, htT, i, le_colon_singleton_iff_span_mul_le.mp hle⟩

end TSemiprimeTwoAbsorbingAvoidance

end Papers.arxiv_2411_10725
