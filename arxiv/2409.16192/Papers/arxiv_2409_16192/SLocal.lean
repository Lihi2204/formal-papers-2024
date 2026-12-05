module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On semisubtractive ideals
   of semirings", arXiv:2409.16192 (v1), https://arxiv.org/abs/2409.16192. Original paper
   copyright (c) 2024 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.Defs
public import Papers.arxiv_2409_16192.GolanClosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semisubtractive Ideals in `s`-Local Semirings and Localizations

This module formalizes Section 2.3 ("`s`-local semirings") of Amartya Goswami,
"On semisubtractive ideals of semirings" (`arXiv:2409.16192v1`), under standard Lean axioms.

A commutative semiring `S` is *`s`-local* (`IsSLocal S`) if it possesses a unique maximal
semisubtractive ideal, and a nonzero element `x : S` is a *semi-unit* (`IsSemiUnit x`) if
`1 + s * x = t * x` for some `s, t : S`. We establish the explicit structure of the Golan closure
of a principal ideal, prove the unconditional directions and sharp repaired forms of the
semi-unit and `s`-locality characterizations, construct concrete subsemiring counterexamples for
the unguarded directions, and prove preservation of semisubtractivity and `s`-locality under
localization at multiplicatively cancellable elements.

## Main declarations

- `Papers.arxiv_2409_16192.IsSLocal`, `Papers.arxiv_2409_16192.IsSemiUnit`: `s`-local
  commutative semirings and semi-units.
- `Papers.arxiv_2409_16192.mem_golanClosure_span_singleton_iff`,
  `Papers.arxiv_2409_16192.golanClosure_span_singleton_eq_top_iff`: explicit elementwise and
  unit-ideal characterizations of `golanClosure (Ideal.span {x})`.
- `Papers.arxiv_2409_16192.isSemiUnit_of_forall_notMem_maximal`,
  `Papers.arxiv_2409_16192.forall_notMem_maximal_iff_golanClosure_span_eq_top`,
  `Papers.arxiv_2409_16192.isSemiUnit_iff_forall_notMem_maximal_of_isSubtractive`: unconditional
  outside-maximal-implies-semi-unit theorem and sharp characterizations.
- `Papers.arxiv_2409_16192.isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal`,
  `Papers.arxiv_2409_16192.isSLocal_iff_nonSemiUnits_ideal_of_maximal_isSubtractive`:
  characterizations of `s`-local semirings via Golan closures and via non-semi-units.
- `Papers.arxiv_2409_16192.mulCancelSubmonoid`,
  `Papers.arxiv_2409_16192.CancelLocalization`,
  `Papers.arxiv_2409_16192.extendedCancelIdeal`,
  `Papers.arxiv_2409_16192.SemisubtractiveIdeal.extendedCancel`: localization `S_X` at the
  submonoid `X` of multiplicatively cancellable elements and ideal extension.
- `Papers.arxiv_2409_16192.IsSemisubtractive.map_isLocalization`,
  `Papers.arxiv_2409_16192.IsSemisubtractive.extendedCancelIdeal`: preservation of
  semisubtractive ideals under localization.
- `Papers.arxiv_2409_16192.isSLocal_isLocalization_of_disjoint`,
  `Papers.arxiv_2409_16192.isSLocal_cancelLocalization_of_disjoint`,
  `Papers.arxiv_2409_16192.exists_nonRing_isSLocal_disjoint_mulCancelSubmonoid`: preservation of
  `s`-locality under localization at a submonoid disjoint from the unique maximal semisubtractive
  ideal, together with a non-ring intended-domain witness.

## Source correspondence

- Section 2.3 definitions: `IsSLocal`, `isSLocal_def`, `IsSemiUnit`, `isSemiUnit_def`,
  `not_isSemiUnit_zero`, `isSemiUnit_one`.
- Lemma 2.10: `exists_isSemiUnit_mem_semisubtractive_ne_top`,
  `eq_top_of_isSemiUnit_mem_of_isSubtractive`, `eq_top_of_mem_of_exists_mul_mem_addInvSet`.
- Lemma 2.11: `isSemiUnit_of_forall_notMem_maximal`,
  `exists_isSemiUnit_mem_maximal_semisubtractiveIdeal`,
  `forall_notMem_maximal_iff_golanClosure_span_eq_top`,
  `isSemiUnit_iff_forall_notMem_maximal_of_isSubtractive`.
- Theorem 2.12: `exists_isSLocal_not_exists_ideal_nonSemiUnits`,
  `isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal`,
  `isSLocal_iff_nonSemiUnits_ideal_of_maximal_isSubtractive`.
- Lemma 2.13: `IsSemisubtractive.map_isLocalization`,
  `IsSemisubtractive.extendedCancelIdeal`, `SemisubtractiveIdeal.extendedCancel`.
- Proposition 2.14: `univ_inter_ideal_ne_empty`, `isSLocal_isLocalization_of_disjoint`,
  `isSLocal_cancelLocalization_of_disjoint`,
  `exists_nonRing_isSLocal_disjoint_mulCancelSubmonoid`.

## Formalization Notes

Four items in Section 2.3 of `arXiv:2409.16192v1` require clarification or additional hypotheses:

1. **Lemma 2.10**: in `1 + s * x = t * x`, `s * x ∈ I` need not belong to
   `addInvSet S`, so a proper semisubtractive ideal can contain a semi-unit
   (`exists_isSemiUnit_mem_semisubtractive_ne_top`); repaired under `I.IsSubtractive` in
   `eq_top_of_isSemiUnit_mem_of_isSubtractive` and under `s * x ∈ addInvSet S` in
   `eq_top_of_mem_of_exists_mul_mem_addInvSet`.
2. **Lemma 2.11**: the `⇐` direction holds unconditionally for every nontrivial
   commutative semiring (`isSemiUnit_of_forall_notMem_maximal`), whereas the `⇒` direction fails in
   general (`exists_isSemiUnit_mem_maximal_semisubtractiveIdeal`); repaired via Golan closures in
   `forall_notMem_maximal_iff_golanClosure_span_eq_top` and under subtractive maximal ideals in
   `isSemiUnit_iff_forall_notMem_maximal_of_isSubtractive`.
3. **Theorem 2.12**: in an `s`-local commutative semiring, the set of
   non-semi-units need not be closed under addition
   (`exists_isSLocal_not_exists_ideal_nonSemiUnits`); repaired via
   `{x | golanClosure (Ideal.span {x}) ≠ ⊤}` in `isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal`
   and under subtractive maximal ideals in
   `isSLocal_iff_nonSemiUnits_ideal_of_maximal_isSubtractive`.
4. **Proposition 2.14**: the printed hypothesis `S ∩ m = ∅` is a typographical slip for
   `X ∩ m = ∅` (`univ_inter_ideal_ne_empty`), and although the source proof invokes Lemma 2.11 and
   Theorem 2.12, the proposition itself holds unconditionally for every commutative semiring under
   `Disjoint (mulCancelSubmonoid S : Set S) (M : Set S)`
   (`isSLocal_cancelLocalization_of_disjoint`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Section 2.3 definitions: `s`-local semirings and semi-units -/

/-- A commutative semiring `S` is *`s`-local* if it has a unique maximal semisubtractive ideal. -/
def IsSLocal (S : Type*) [CommSemiring S] : Prop :=
  ∃! M : SemisubtractiveIdeal S, IsCoatom M

/-- Unfolding characterization of `IsSLocal S`. -/
theorem isSLocal_def (S : Type*) [CommSemiring S] :
    IsSLocal S ↔ ∃! M : SemisubtractiveIdeal S, IsCoatom M :=
  Iff.rfl

/-- Every `s`-local commutative semiring is nontrivial (`0 ≠ 1`), since its maximal semisubtractive
ideal is proper. -/
theorem IsSLocal.nontrivial {S : Type*} [CommSemiring S] (h : IsSLocal S) : Nontrivial S := by
  rw [isSLocal_def] at h
  obtain ⟨M, hM, _⟩ := h
  rw [isCoatom_semisubtractiveIdeal_iff] at hM
  refine ⟨⟨0, 1, fun h01 ↦ hM.1 (SemisubtractiveIdeal.ext ?_)⟩⟩
  rw [toIdeal_top, Ideal.eq_top_iff_one, ← h01]
  exact M.toIdeal.zero_mem

/-- In an `s`-local commutative semiring with unique maximal semisubtractive ideal `M`, every
proper semisubtractive ideal `A ≠ ⊤` is contained in `M`. -/
theorem le_of_ne_top_of_unique_maximal {S : Type*} [CommSemiring S]
    {M : SemisubtractiveIdeal S} (huniq : ∀ N : SemisubtractiveIdeal S, IsCoatom N → N = M)
    {A : SemisubtractiveIdeal S} (hA : A ≠ ⊤) : A ≤ M := by
  obtain ⟨N, hN, hAN⟩ := exists_maximal_semisubtractiveIdeal_le hA
  exact huniq N hN ▸ hAN

/-- If `M ≠ ⊤` is a proper semisubtractive ideal containing every proper semisubtractive ideal of
`S`, then `S` is `s`-local and `M` is its unique maximal semisubtractive ideal. -/
theorem isSLocal_of_forall_ne_top_le {S : Type*} [CommSemiring S] {M : SemisubtractiveIdeal S}
    (hM : M ≠ ⊤) (hle : ∀ A : SemisubtractiveIdeal S, A ≠ ⊤ → A ≤ M) :
    IsSLocal S ∧ IsCoatom M ∧ ∀ N : SemisubtractiveIdeal S, IsCoatom N → N = M := by
  have hcoatom : IsCoatom M := by
    rw [isCoatom_semisubtractiveIdeal_iff]
    exact ⟨hM, fun B hMB ↦ by_contra fun hB ↦ hMB.not_ge (hle B hB)⟩
  have huniq : ∀ N : SemisubtractiveIdeal S, IsCoatom N → N = M := by
    intro N hN
    rw [isCoatom_semisubtractiveIdeal_iff] at hN
    have hNM : N ≤ M := hle N hN.1
    exact eq_of_le_of_not_lt hNM fun hlt ↦ hM (hN.2 M hlt)
  rw [isSLocal_def]
  exact ⟨⟨M, hcoatom, huniq⟩, hcoatom, huniq⟩

/-- A nonzero element `x` of a commutative semiring `S` is a *semi-unit* if `1 + s * x = t * x`
holds for some `s, t : S`. -/
def IsSemiUnit {S : Type*} [CommSemiring S] (x : S) : Prop :=
  x ≠ 0 ∧ ∃ s t : S, 1 + s * x = t * x

/-- Unfolding characterization of `IsSemiUnit x`. -/
theorem isSemiUnit_def {S : Type*} [CommSemiring S] (x : S) :
    IsSemiUnit x ↔ x ≠ 0 ∧ ∃ s t : S, 1 + s * x = t * x :=
  Iff.rfl

/-- Every semi-unit of a commutative semiring is nonzero. -/
theorem IsSemiUnit.ne_zero {S : Type*} [CommSemiring S] {x : S} (hx : IsSemiUnit x) : x ≠ 0 :=
  hx.1

/-- Zero is never a semi-unit of a commutative semiring. -/
@[simp]
theorem not_isSemiUnit_zero {S : Type*} [CommSemiring S] : ¬ IsSemiUnit (0 : S) :=
  fun h ↦ h.1 rfl

/-- In a nontrivial commutative semiring, `1` is a semi-unit (`1 + 0 * 1 = 1 * 1`). -/
theorem isSemiUnit_one {S : Type*} [CommSemiring S] [Nontrivial S] : IsSemiUnit (1 : S) :=
  ⟨one_ne_zero, 0, 1, by simp⟩

/-- In a nontrivial commutative semiring, every multiplicative unit is a semi-unit. -/
theorem IsUnit.isSemiUnit {S : Type*} [CommSemiring S] [Nontrivial S] {u : S} (hu : IsUnit u) :
    IsSemiUnit u := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  exact ⟨hu.ne_zero, 0, v, by rw [ zero_mul, add_zero, hv]⟩

/-- When `addInvSet S = Set.univ` (i.e., `S` is a ring), semi-units of a nontrivial semiring `S`
coincide with multiplicative units. -/
theorem isSemiUnit_iff_isUnit_of_addInvSet_eq_univ {S : Type*} [CommSemiring S] [Nontrivial S]
    (hV : addInvSet S = Set.univ) {x : S} : IsSemiUnit x ↔ IsUnit x := by
  refine ⟨fun hx ↦ ?_, IsUnit.isSemiUnit⟩
  rw [isSemiUnit_def] at hx
  obtain ⟨_, s, t, hst⟩ := hx
  have hsV : s ∈ addInvSet S := hV ▸ Set.mem_univ s
  refine isUnit_iff_exists_inv'.mpr ⟨t + addInv hsV, ?_⟩
  calc
    (t + addInv hsV) * x = t * x + addInv hsV * x := by rw [add_mul]
    _ = (1 + s * x) + addInv hsV * x := by rw [← hst]
    _ = 1 + (s + addInv hsV) * x := by rw [add_assoc, ← add_mul]
    _ = 1 := by rw [add_addInv hsV, zero_mul, add_zero]

/-! ### Explicit Golan closure of a principal ideal and unconditional Lemma 2.11 (`⇐`) -/

/-- Auxiliary semisubtractive ideal explicitly realizing `golanClosure (Ideal.span {x})`. -/
private def principalGolanIdeal {S : Type*} [CommSemiring S] (x : S) : Ideal S where
  carrier := {y : S | ∃ s t v : S, s * x + v = 0 ∧ y = t * x + v}
  zero_mem' := ⟨0, 0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s₁, t₁, v₁, h₁, rfl⟩ ⟨s₂, t₂, v₂, h₂, rfl⟩
    refine ⟨s₁ + s₂, t₁ + t₂, v₁ + v₂, ?_, by ring⟩
    calc
      (s₁ + s₂) * x + (v₁ + v₂) = (s₁ * x + v₁) + (s₂ * x + v₂) := by ring
      _ = 0 := by rw [h₁, h₂, add_zero]
  smul_mem' := by
    rintro c _ ⟨s, t, v, hsv, rfl⟩
    refine ⟨c * s, c * t, c * v, ?_, by rw [smul_eq_mul]; ring⟩
    calc
      (c * s) * x + c * v = c * (s * x + v) := by ring
      _ = 0 := by rw [hsv, mul_zero]

private theorem isSemisubtractive_principalGolanIdeal {S : Type*} [CommSemiring S] (x : S) :
    IsSemisubtractive (principalGolanIdeal x) := by
  rw [isSemisubtractive_def]
  rintro _ z hyz ⟨s, t, v, hsv, rfl⟩
  refine ⟨t, s, v + z, ?_, ?_⟩
  · rwa [← add_assoc]
  · calc
      z = 0 + z := (zero_add z).symm
      _ = (s * x + v) + z := by rw [← hsv]
      _ = s * x + (v + z) := by rw [add_assoc]

/-- Explicit elementwise characterization of the Golan closure of a principal ideal:
`y ∈ golanClosure (Ideal.span {x})` if and only if `y = t * x + v` for some `s, t, v : S` with
`s * x + v = 0`. -/
theorem mem_golanClosure_span_singleton_iff {S : Type*} [CommSemiring S] {x y : S} :
    y ∈ golanClosure (Ideal.span ({x} : Set S)) ↔
      ∃ s t v : S, s * x + v = 0 ∧ y = t * x + v := by
  have hx_mem : x ∈ principalGolanIdeal x := ⟨0, 1, 0, by simp, by simp⟩
  have hle₁ : golanClosure (Ideal.span ({x} : Set S)) ≤ principalGolanIdeal x :=
    golanClosure_minimal ((Ideal.span_singleton_le_iff_mem _).mpr hx_mem)
      (isSemisubtractive_principalGolanIdeal x)
  have hle₂ : principalGolanIdeal x ≤ golanClosure (Ideal.span ({x} : Set S)) := by
    rintro _ ⟨s, t, v, hsv, rfl⟩
    let G := golanClosure (Ideal.span ({x} : Set S))
    have hxG : x ∈ G := le_golanClosure _ (Ideal.subset_span (Set.mem_singleton x))
    have hvG : v ∈ G :=
      (isSemisubtractive_def G).mp (isSemisubtractive_golanClosure _) hsv (G.mul_mem_left s hxG)
    exact G.add_mem (G.mul_mem_left t hxG) hvG
  have heq : golanClosure (Ideal.span ({x} : Set S)) = principalGolanIdeal x :=
    le_antisymm hle₁ hle₂
  rw [heq]
  rfl

/-- The Golan closure of `Ideal.span {x}` equals `⊤` if and only if there exist `s, t : S` such
that `s * x ∈ addInvSet S` and `1 + s * x = t * x`. -/
theorem golanClosure_span_singleton_eq_top_iff {S : Type*} [CommSemiring S] {x : S} :
    golanClosure (Ideal.span ({x} : Set S)) = ⊤ ↔
      ∃ s t : S, s * x ∈ addInvSet S ∧ 1 + s * x = t * x := by
  rw [Ideal.eq_top_iff_one, mem_golanClosure_span_singleton_iff]
  constructor
  · rintro ⟨s, t, v, hsv, h1⟩
    refine ⟨s, t, mem_addInvSet.mpr ⟨v, hsv⟩, ?_⟩
    calc
      1 + s * x = (t * x + v) + s * x := by rw [← h1]
      _ = t * x + (s * x + v) := by rw [add_assoc, add_comm v (s * x)]
      _ = t * x := by rw [hsv, add_zero]
  · rintro ⟨s, t, hsV, hst⟩
    refine ⟨s, t, addInv hsV, add_addInv hsV, ?_⟩
    calc
      1 = 1 + (s * x + addInv hsV) := by rw [add_addInv hsV, add_zero]
      _ = (1 + s * x) + addInv hsV := by rw [← add_assoc]
      _ = t * x + addInv hsV := by rw [hst]

/-- For every commutative semiring `S` and `x : S`, `x` lies outside every maximal semisubtractive
ideal of `S` if and only if `golanClosure (Ideal.span {x}) = ⊤`. -/
theorem forall_notMem_maximal_iff_golanClosure_span_eq_top {S : Type*} [CommSemiring S] {x : S} :
    (∀ M : SemisubtractiveIdeal S, IsCoatom M → x ∉ M) ↔
      golanClosure (Ideal.span ({x} : Set S)) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have hA_ne : golanClosureSemisubtractive (Ideal.span ({x} : Set S)) ≠ ⊤ :=
      fun htop ↦ hne (by simpa using congrArg SemisubtractiveIdeal.toIdeal htop)
    obtain ⟨M, hM, hAM⟩ := exists_maximal_semisubtractiveIdeal_le hA_ne
    have hxA : x ∈ golanClosureSemisubtractive (Ideal.span ({x} : Set S)) :=
      le_golanClosure _ (Ideal.subset_span (Set.mem_singleton x))
    exact h M hM (hAM hxA)
  · intro htop M hM hxM
    have hle : golanClosure (Ideal.span ({x} : Set S)) ≤ M.toIdeal :=
      golanClosure_minimal ((Ideal.span_singleton_le_iff_mem _).mpr hxM) M.isSemisubtractive
    rw [htop, top_le_iff] at hle
    exact (isCoatom_semisubtractiveIdeal_iff.mp hM).1 (SemisubtractiveIdeal.ext hle)

/-- Unconditional converse of the semi-unit characterization: in any nontrivial commutative
semiring `S`, if `x` lies outside every maximal semisubtractive ideal of `S`, then `x` is a
semi-unit of `S`. -/
theorem isSemiUnit_of_forall_notMem_maximal {S : Type*} [CommSemiring S] [Nontrivial S] {x : S}
    (h : ∀ M : SemisubtractiveIdeal S, IsCoatom M → x ∉ M) : IsSemiUnit x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨M, hM, _⟩ := exists_maximal_semisubtractiveIdeal_le (bot_ne_top (α :=
      SemisubtractiveIdeal S))
    exact h M hM M.toIdeal.zero_mem
  have htop : golanClosure (Ideal.span ({x} : Set S)) = ⊤ :=
    forall_notMem_maximal_iff_golanClosure_span_eq_top.mp h
  obtain ⟨s, t, _, hst⟩ := golanClosure_span_singleton_eq_top_iff.mp htop
  exact (isSemiUnit_def x).mpr ⟨hx0, s, t, hst⟩

/-! ### Counterexamples via the dyadic subsemiring `{0, 1} ∪ ([2, ∞) ∩ ℤ[1/2])` -/

private theorem mem_dyadicCarrier_iff {q : ℚ} :
    (q = 0 ∨ q = 1 ∨ (2 ≤ q ∧ ∃ k : ℕ, ∃ m : ℤ, q * (2 : ℚ) ^ k = m)) ↔
      (q = 0 ∨ q = 1 ∨ 2 ≤ q) ∧ ∃ k : ℕ, ∃ m : ℤ, q * (2 : ℚ) ^ k = m := by
  constructor
  · rintro (rfl | rfl | ⟨hq, hk⟩)
    · exact ⟨Or.inl rfl, 0, 0, by norm_num⟩
    · exact ⟨Or.inr (Or.inl rfl), 0, 1, by norm_num⟩
    · exact ⟨Or.inr (Or.inr hq), hk⟩
  · rintro ⟨rfl | rfl | hq, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hq, hk⟩)

/-- Subsemiring `{0, 1} ∪ ([2, ∞) ∩ ℤ[1/2])` of `ℚ`, which is an `s`-local zerosumfree commutative
semiring whose unique maximal semisubtractive ideal `{x | (x : ℚ) ≠ 1}` contains the semi-unit `2`,
while the non-semi-units `3` and `5` sum to the semi-unit `8`. -/
private def DyadicLocalSemiring : Subsemiring ℚ where
  carrier := {q : ℚ | q = 0 ∨ q = 1 ∨ (2 ≤ q ∧ ∃ k : ℕ, ∃ m : ℤ, q * (2 : ℚ) ^ k = m)}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (Or.inl rfl)
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_dyadicCarrier_iff] at ha hb ⊢
    obtain ⟨ha_ord, ka, ma, hma⟩ := ha
    obtain ⟨hb_ord, kb, mb, hmb⟩ := hb
    refine ⟨?_, ka + kb, ma * (2 : ℤ) ^ kb + mb * (2 : ℤ) ^ ka, ?_⟩
    · rcases ha_ord with rfl | rfl | ha2 <;> rcases hb_ord with rfl | rfl | hb2
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (by norm_num))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · push_cast
      calc
        (a + b) * (2 : ℚ) ^ (ka + kb) =
            (a * (2 : ℚ) ^ ka) * (2 : ℚ) ^ kb + (b * (2 : ℚ) ^ kb) * (2 : ℚ) ^ ka := by
          rw [pow_add]; ring
        _ = (ma : ℚ) * (2 : ℚ) ^ kb + (mb : ℚ) * (2 : ℚ) ^ ka := by rw [hma, hmb]
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, mem_dyadicCarrier_iff] at ha hb ⊢
    obtain ⟨ha_ord, ka, ma, hma⟩ := ha
    obtain ⟨hb_ord, kb, mb, hmb⟩ := hb
    refine ⟨?_, ka + kb, ma * mb, ?_⟩
    · rcases ha_ord with rfl | rfl | ha2 <;> rcases hb_ord with rfl | rfl | hb2
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by nlinarith))
    · push_cast
      calc
        (a * b) * (2 : ℚ) ^ (ka + kb) =
            (a * (2 : ℚ) ^ ka) * (b * (2 : ℚ) ^ kb) := by rw [pow_add]; ring
        _ = (ma : ℚ) * (mb : ℚ) := by rw [hma, hmb]

private theorem dyadic_val_ord (x : DyadicLocalSemiring) :
    (x : ℚ) = 0 ∨ (x : ℚ) = 1 ∨ 2 ≤ (x : ℚ) :=
  (mem_dyadicCarrier_iff.mp x.2).1

private theorem dyadic_val_nonneg (x : DyadicLocalSemiring) : 0 ≤ (x : ℚ) := by
  rcases dyadic_val_ord x with h | h | h <;> linarith

private theorem dyadic_exists_pow_two (x : DyadicLocalSemiring) :
    ∃ k : ℕ, ∃ m : ℤ, (x : ℚ) * (2 : ℚ) ^ k = m :=
  (mem_dyadicCarrier_iff.mp x.2).2

private theorem addInvSet_dyadicLocalSemiring : addInvSet DyadicLocalSemiring = {0} := by
  ext x
  rw [mem_addInvSet, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hxy⟩ ↦ Subtype.ext ?_, ?_⟩
  · change (x : ℚ) = 0
    have hsum : (x : ℚ) + (y : ℚ) = 0 := congrArg Subtype.val hxy
    linarith [dyadic_val_nonneg x, dyadic_val_nonneg y]
  · rintro rfl
    exact ⟨0, add_zero 0⟩

private def dyadicNeOneIdeal : Ideal DyadicLocalSemiring where
  carrier := {x : DyadicLocalSemiring | (x : ℚ) ≠ 1}
  zero_mem' := by change (0 : ℚ) ≠ 1; norm_num
  add_mem' := by
    intro x y hx hy
    change (x : ℚ) ≠ 1 at hx
    change (y : ℚ) ≠ 1 at hy
    change (x : ℚ) + (y : ℚ) ≠ 1
    rcases dyadic_val_ord x with hx0 | hx1 | hx2
    · simpa [hx0] using hy
    · exact absurd hx1 hx
    · linarith [dyadic_val_nonneg y]
  smul_mem' := by
    intro r x hx
    change (x : ℚ) ≠ 1 at hx
    change (r : ℚ) * (x : ℚ) ≠ 1
    rcases dyadic_val_ord x with hx0 | hx1 | hx2
    · simp [hx0]
    · exact absurd hx1 hx
    · rcases dyadic_val_ord r with hr0 | hr1 | hr2
      · simp [hr0]
      · rw [hr1, one_mul]
        linarith
      · nlinarith

private def dyadicMaximal : SemisubtractiveIdeal DyadicLocalSemiring :=
  ⟨dyadicNeOneIdeal, isSemisubtractive_of_addInvSet_eq_zero addInvSet_dyadicLocalSemiring _⟩

private theorem isSLocal_dyadicLocalSemiring :
    IsSLocal DyadicLocalSemiring ∧ IsCoatom dyadicMaximal ∧
      ∀ N : SemisubtractiveIdeal DyadicLocalSemiring, IsCoatom N → N = dyadicMaximal := by
  refine isSLocal_of_forall_ne_top_le ?_ ?_
  · intro htop
    have h1 : (1 : DyadicLocalSemiring) ∈ dyadicMaximal := by rw [htop]; trivial
    exact h1 rfl
  · intro A hA x hxA
    change (x : ℚ) ≠ 1
    intro hx1
    have hx_eq : x = 1 := Subtype.ext hx1
    apply hA
    apply SemisubtractiveIdeal.ext
    rw [toIdeal_top, Ideal.eq_top_iff_one, ← hx_eq]
    exact hxA

private def dyadicTwo : DyadicLocalSemiring :=
  ⟨2, Or.inr (Or.inr ⟨by norm_num, 0, 2, by norm_num⟩)⟩

private theorem isSemiUnit_dyadicTwo : IsSemiUnit dyadicTwo := by
  rw [isSemiUnit_def]
  refine ⟨fun h ↦ by have hv := congrArg Subtype.val h; norm_num [dyadicTwo] at hv, dyadicTwo,
    ⟨5 / 2, Or.inr (Or.inr ⟨by norm_num, 1, 5, by norm_num⟩)⟩, ?_⟩
  ext
  norm_num [dyadicTwo]

private theorem two_pow_mod_three_ne_zero (n : ℕ) : (2 : ℤ) ^ n % 3 ≠ 0 := by
  suffices (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 by
    rcases this with h | h <;> omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem two_pow_mod_five_ne_zero (n : ℕ) : (2 : ℤ) ^ n % 5 ≠ 0 := by
  suffices (2 : ℤ) ^ n % 5 = 1 ∨ (2 : ℤ) ^ n % 5 = 2 ∨
      (2 : ℤ) ^ n % 5 = 4 ∨ (2 : ℤ) ^ n % 5 = 3 by
    rcases this with h | h | h | h <;> omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private theorem not_isSemiUnit_dyadic_of_pow_two_mod {p : ℤ}
    (hmod : ∀ n : ℕ, (2 : ℤ) ^ n % p ≠ 0) (u : DyadicLocalSemiring) (hu : (u : ℚ) = p) :
    ¬ IsSemiUnit u := by
  intro hsu
  rw [isSemiUnit_def] at hsu
  obtain ⟨_, s, t, hst⟩ := hsu
  have hst_q : (1 : ℚ) + (s : ℚ) * p = (t : ℚ) * p := by
    have hval := congrArg Subtype.val hst
    simpa [hu] using hval
  obtain ⟨ks, ms, hms⟩ := dyadic_exists_pow_two s
  obtain ⟨kt, mt, hmt⟩ := dyadic_exists_pow_two t
  have hcast : (((mt * (2 : ℤ) ^ ks - ms * (2 : ℤ) ^ kt) * p : ℤ) : ℚ) =
      (((2 : ℤ) ^ (ks + kt) : ℤ) : ℚ) := by
    push_cast
    calc
      (mt * (2 : ℚ) ^ ks - ms * (2 : ℚ) ^ kt) * (p : ℚ) =
          ((t : ℚ) * (2 : ℚ) ^ kt * (2 : ℚ) ^ ks - (s : ℚ) * (2 : ℚ) ^ ks * (2 : ℚ) ^ kt) *
            (p : ℚ) := by rw [← hmt, ← hms]
      _ = ((t : ℚ) * (p : ℚ) - (s : ℚ) * (p : ℚ)) * (2 : ℚ) ^ (ks + kt) := by rw [pow_add]; ring
      _ = (2 : ℚ) ^ (ks + kt) := by
        have hdiff : (t : ℚ) * (p : ℚ) - (s : ℚ) * (p : ℚ) = 1 := by linarith
        rw [hdiff, one_mul]
  have hint : (mt * (2 : ℤ) ^ ks - ms * (2 : ℤ) ^ kt) * p = (2 : ℤ) ^ (ks + kt) :=
    Int.cast_injective hcast
  apply hmod (ks + kt)
  rw [← hint, Int.mul_emod_left]

/-- Counterexample showing that a proper semisubtractive ideal of a nontrivial commutative semiring
can contain a semi-unit. -/
theorem exists_isSemiUnit_mem_semisubtractive_ne_top :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I : Ideal S) (x : S),
      IsSemisubtractive I ∧ I ≠ ⊤ ∧ IsSemiUnit x ∧ x ∈ I := by
  obtain ⟨_, hcoatom, _⟩ := isSLocal_dyadicLocalSemiring
  refine ⟨DyadicLocalSemiring, inferInstance, inferInstance, dyadicMaximal.toIdeal, dyadicTwo,
    dyadicMaximal.isSemisubtractive, ?_, isSemiUnit_dyadicTwo, ?_⟩
  · intro htop
    exact (isCoatom_semisubtractiveIdeal_iff.mp hcoatom).1 (SemisubtractiveIdeal.ext htop)
  · change (2 : ℚ) ≠ 1
    norm_num

/-- Counterexample showing that a maximal semisubtractive ideal (even in an `s`-local commutative
semiring) can contain a semi-unit. -/
theorem exists_isSemiUnit_mem_maximal_semisubtractiveIdeal :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (M : SemisubtractiveIdeal S) (x : S),
      IsSLocal S ∧ IsCoatom M ∧ IsSemiUnit x ∧ x ∈ M := by
  obtain ⟨hsloc, hcoatom, _⟩ := isSLocal_dyadicLocalSemiring
  refine ⟨DyadicLocalSemiring, inferInstance, inferInstance, dyadicMaximal, dyadicTwo,
    hsloc, hcoatom, isSemiUnit_dyadicTwo, ?_⟩
  change (2 : ℚ) ≠ 1
  norm_num

/-- Counterexample showing that in an `s`-local nontrivial commutative semiring, the set of
non-semi-units `{x : S | ¬ IsSemiUnit x}` need not form an ideal (it need not even be closed under
addition). -/
theorem exists_isSLocal_not_exists_ideal_nonSemiUnits :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      IsSLocal S ∧ ¬ ∃ I : Ideal S, (I : Set S) = {x : S | ¬ IsSemiUnit x} := by
  let u : DyadicLocalSemiring := ⟨3, Or.inr (Or.inr ⟨by norm_num, 0, 3, by norm_num⟩)⟩
  let v : DyadicLocalSemiring := ⟨5, Or.inr (Or.inr ⟨by norm_num, 0, 5, by norm_num⟩)⟩
  have hu : ¬ IsSemiUnit u :=
    not_isSemiUnit_dyadic_of_pow_two_mod two_pow_mod_three_ne_zero u (by norm_num [u])
  have hv : ¬ IsSemiUnit v :=
    not_isSemiUnit_dyadic_of_pow_two_mod two_pow_mod_five_ne_zero v (by norm_num [v])
  have huv : IsSemiUnit (u + v) := by
    rw [isSemiUnit_def]
    refine ⟨fun h ↦ by have hv0 := congrArg Subtype.val h; norm_num [u, v] at hv0, dyadicTwo,
      ⟨17 / 8, Or.inr (Or.inr ⟨by norm_num, 3, 17, by norm_num⟩)⟩, ?_⟩
    ext
    norm_num [u, v, dyadicTwo]
  refine ⟨DyadicLocalSemiring, inferInstance, inferInstance, isSLocal_dyadicLocalSemiring.1, ?_⟩
  rintro ⟨I, hI⟩
  have hmem : ∀ z : DyadicLocalSemiring, z ∈ I ↔ ¬ IsSemiUnit z := fun z ↦ by
    have hz := Set.ext_iff.mp hI z
    rwa [SetLike.mem_coe, Set.mem_ofPred_eq] at hz
  exact (hmem (u + v)).mp (I.add_mem ((hmem u).mpr hu) ((hmem v).mpr hv)) huv

/-! ### Sharp repaired theorems for semi-units and `s`-local semirings -/

/-- If `I` is a subtractive ideal (`k`-ideal) of a commutative semiring `S` containing a semi-unit
`x`, then `I = ⊤`. -/
theorem eq_top_of_isSemiUnit_mem_of_isSubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : I.IsSubtractive) {x : S} (hx : IsSemiUnit x) (hxI : x ∈ I) : I = ⊤ := by
  rw [isSemiUnit_def] at hx
  obtain ⟨_, s, t, hst⟩ := hx
  rw [Ideal.eq_top_iff_one]
  exact hI.mem_of_add_mem (hst.symm ▸ I.mul_mem_left t hxI) (I.mul_mem_left s hxI)

/-- If `I` is a semisubtractive ideal containing `x` and `1 + s * x = t * x` holds for some
`s, t : S` with `s * x ∈ addInvSet S`, then `I = ⊤`. -/
theorem eq_top_of_mem_of_exists_mul_mem_addInvSet {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) {x : S} (hxI : x ∈ I)
    (h : ∃ s t : S, s * x ∈ addInvSet S ∧ 1 + s * x = t * x) : I = ⊤ := by
  have htop : golanClosure (Ideal.span ({x} : Set S)) = ⊤ :=
    golanClosure_span_singleton_eq_top_iff.mpr h
  have hle : golanClosure (Ideal.span ({x} : Set S)) ≤ I :=
    golanClosure_minimal ((Ideal.span_singleton_le_iff_mem _).mpr hxI) hI
  rwa [htop, top_le_iff] at hle

/-- In a nontrivial commutative semiring `S` whose maximal semisubtractive ideals are subtractive,
`x` is a semi-unit if and only if `x` lies outside every maximal semisubtractive ideal of `S`. -/
theorem isSemiUnit_iff_forall_notMem_maximal_of_isSubtractive {S : Type*} [CommSemiring S]
    [Nontrivial S] (hsub : ∀ M : SemisubtractiveIdeal S, IsCoatom M → M.toIdeal.IsSubtractive)
    {x : S} :
    IsSemiUnit x ↔ ∀ M : SemisubtractiveIdeal S, IsCoatom M → x ∉ M := by
  refine ⟨fun hx M hM hxM ↦ ?_, isSemiUnit_of_forall_notMem_maximal⟩
  have htop : M.toIdeal = ⊤ := eq_top_of_isSemiUnit_mem_of_isSubtractive (hsub M hM) hx hxM
  exact (isCoatom_semisubtractiveIdeal_iff.mp hM).1 (SemisubtractiveIdeal.ext htop)

/-- When `addInvSet S = Set.univ`, `x` is a semi-unit of a nontrivial semiring `S` if and only if
`x` lies outside every maximal semisubtractive ideal of `S`. -/
theorem isSemiUnit_iff_forall_notMem_maximal_of_addInvSet_eq_univ {S : Type*} [CommSemiring S]
    [Nontrivial S] (hV : addInvSet S = Set.univ) {x : S} :
    IsSemiUnit x ↔ ∀ M : SemisubtractiveIdeal S, IsCoatom M → x ∉ M := by
  refine ⟨fun hx M hM hxM ↦ ?_, isSemiUnit_of_forall_notMem_maximal⟩
  rw [isSemiUnit_def] at hx
  obtain ⟨_, s, t, hst⟩ := hx
  have htop : M.toIdeal = ⊤ :=
    eq_top_of_mem_of_exists_mul_mem_addInvSet M.isSemisubtractive hxM
      ⟨s, t, hV ▸ Set.mem_univ (s * x), hst⟩
  exact (isCoatom_semisubtractiveIdeal_iff.mp hM).1 (SemisubtractiveIdeal.ext htop)

/-- Exact Golan-closure characterization of `s`-local commutative semirings: `S` is `s`-local if
and only if `{x : S | golanClosure (Ideal.span {x}) ≠ ⊤}` is the underlying set of a
semisubtractive ideal of `S`. -/
theorem isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal {S : Type*} [CommSemiring S] :
    IsSLocal S ↔
      ∃ I : Ideal S, IsSemisubtractive I ∧
        (I : Set S) = {x : S | golanClosure (Ideal.span ({x} : Set S)) ≠ ⊤} := by
  constructor
  · intro h
    rw [isSLocal_def] at h
    obtain ⟨M, hM, huniq⟩ := h
    refine ⟨M.toIdeal, M.isSemisubtractive, Set.ext fun x ↦ ?_⟩
    rw [SetLike.mem_coe, mem_toIdeal, Set.mem_ofPred_eq, ne_eq,
      ← forall_notMem_maximal_iff_golanClosure_span_eq_top]
    push Not
    exact ⟨fun hxM ↦ ⟨M, hM, hxM⟩, fun ⟨N, hN, hxN⟩ ↦ huniq N hN ▸ hxN⟩
  · rintro ⟨I, hI, hset⟩
    let M : SemisubtractiveIdeal S := ⟨I, hI⟩
    have hmem : ∀ z : S, z ∈ I ↔ golanClosure (Ideal.span ({z} : Set S)) ≠ ⊤ := fun z ↦ by
      have hz := Set.ext_iff.mp hset z
      rwa [SetLike.mem_coe, Set.mem_ofPred_eq] at hz
    have hM_ne : M ≠ ⊤ := by
      intro htop
      have hItop : I = ⊤ := congrArg SemisubtractiveIdeal.toIdeal htop
      have h1I : (1 : S) ∈ I := hItop.symm ▸ Submodule.mem_top
      have h1_ne := (hmem 1).mp h1I
      rw [Ideal.span_singleton_one, golanClosure_top] at h1_ne
      exact h1_ne rfl
    refine (isSLocal_of_forall_ne_top_le hM_ne fun B hB x hxB ↦ ?_).1
    refine (hmem x).mpr fun htop ↦ ?_
    have hle : golanClosure (Ideal.span ({x} : Set S)) ≤ B.toIdeal :=
      golanClosure_minimal ((Ideal.span_singleton_le_iff_mem _).mpr hxB) B.isSemisubtractive
    rw [htop, top_le_iff] at hle
    exact hB (SemisubtractiveIdeal.ext hle)

/-- In a nontrivial commutative semiring `S` whose maximal semisubtractive ideals are subtractive,
`S` is `s`-local if and only if the set of non-semi-units `{x : S | ¬ IsSemiUnit x}` forms a
semisubtractive ideal of `S`. -/
theorem isSLocal_iff_nonSemiUnits_ideal_of_maximal_isSubtractive {S : Type*} [CommSemiring S]
    [Nontrivial S] (hsub : ∀ M : SemisubtractiveIdeal S, IsCoatom M → M.toIdeal.IsSubtractive) :
    IsSLocal S ↔
      ∃ I : Ideal S, IsSemisubtractive I ∧ (I : Set S) = {x : S | ¬ IsSemiUnit x} := by
  have hset_eq : ({x : S | golanClosure (Ideal.span ({x} : Set S)) ≠ ⊤} : Set S) =
      {x : S | ¬ IsSemiUnit x} := by
    ext x
    simp only [Set.mem_ofPred_eq, isSemiUnit_iff_forall_notMem_maximal_of_isSubtractive hsub,
      forall_notMem_maximal_iff_golanClosure_span_eq_top]
  rw [isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal, hset_eq]

/-- When `addInvSet S = Set.univ`, a nontrivial semiring `S` is `s`-local if and only if the set
of non-semi-units `{x : S | ¬ IsSemiUnit x}` forms a semisubtractive ideal of `S`
(`SSI.tex:378–389`, Theorem 2.12). -/
theorem isSLocal_iff_nonSemiUnits_ideal_of_addInvSet_eq_univ {S : Type*} [CommSemiring S]
    [Nontrivial S] (hV : addInvSet S = Set.univ) :
    IsSLocal S ↔
      ∃ I : Ideal S, IsSemisubtractive I ∧ (I : Set S) = {x : S | ¬ IsSemiUnit x} := by
  have hset_eq : ({x : S | golanClosure (Ideal.span ({x} : Set S)) ≠ ⊤} : Set S) =
      {x : S | ¬ IsSemiUnit x} := by
    ext x
    simp only [Set.mem_ofPred_eq, isSemiUnit_iff_forall_notMem_maximal_of_addInvSet_eq_univ hV,
      forall_notMem_maximal_iff_golanClosure_span_eq_top]
  rw [isSLocal_iff_golanNonUnits_isSemisubtractiveIdeal, hset_eq]

/-! ### Localization `S_X` at multiplicatively cancellable elements -/

/-- The multiplicative submonoid `X` of all multiplicatively cancellable (`IsRegular`) elements of
a commutative semiring `S`. -/
def mulCancelSubmonoid (S : Type*) [CommSemiring S] : Submonoid S where
  carrier := {s : S | IsRegular s}
  one_mem' := by exact isRegular_one
  mul_mem' := by intro _ _ ha hb; exact ha.mul hb

/-- Definitional expansion of the carrier of `mulCancelSubmonoid S`. -/
theorem mulCancelSubmonoid_def (S : Type*) [CommSemiring S] :
    (mulCancelSubmonoid S : Set S) = {s : S | IsRegular s} :=
  rfl

/-- An element `s : S` belongs to `mulCancelSubmonoid S` if and only if `IsRegular s`. -/
@[simp, grind =]
theorem mem_mulCancelSubmonoid {S : Type*} [CommSemiring S] {s : S} :
    s ∈ mulCancelSubmonoid S ↔ IsRegular s :=
  Iff.rfl

/-- In a commutative semiring `S`, `s ∈ mulCancelSubmonoid S` is equivalent to left multiplicative
cancellability `∀ a b : S, s * a = s * b → a = b`. -/
theorem mem_mulCancelSubmonoid_iff_mul_left_cancel {S : Type*} [CommSemiring S] {s : S} :
    s ∈ mulCancelSubmonoid S ↔ ∀ a b : S, s * a = s * b → a = b := by
  rw [mem_mulCancelSubmonoid, Commute.isRegular_iff (fun b ↦ mul_comm s b)]
  rfl

/-- The localization `S_X` of a commutative semiring `S` at its submonoid `mulCancelSubmonoid S` of
multiplicatively cancellable elements. -/
abbrev CancelLocalization (S : Type*) [CommSemiring S] : Type _ :=
  Localization (mulCancelSubmonoid S)

/-- The canonical localization map `S →+* CancelLocalization S` is injective because every element
of `mulCancelSubmonoid S` is multiplicatively regular. -/
theorem algebraMap_cancelLocalization_injective (S : Type*) [CommSemiring S] :
    Function.Injective (algebraMap S (CancelLocalization S)) :=
  IsLocalization.injectiveₛ (M := mulCancelSubmonoid S) (CancelLocalization S) fun _ hs ↦
    mem_mulCancelSubmonoid.mp hs

/-- The extension `I S_X` of an ideal `I` of `S` in `CancelLocalization S`. -/
noncomputable def extendedCancelIdeal {S : Type*} [CommSemiring S] (I : Ideal S) :
    Ideal (CancelLocalization S) :=
  Ideal.map (algebraMap S (CancelLocalization S)) I

/-- Definitional expansion of `extendedCancelIdeal I`. -/
theorem extendedCancelIdeal_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    extendedCancelIdeal I = Ideal.map (algebraMap S (CancelLocalization S)) I :=
  rfl

private theorem mem_map_algebraMap_iff_exists_mk' {S : Type*} [CommSemiring S]
    (W : Submonoid S) (L : Type*) [CommSemiring L] [Algebra S L] [IsLocalization W L]
    {I : Ideal S} {z : L} :
    z ∈ Ideal.map (algebraMap S L) I ↔ ∃ a ∈ I, ∃ w : W, z = IsLocalization.mk' L a w := by
  constructor
  · intro hz
    rw [Ideal.map] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, 1, (IsLocalization.mk'_one L a).symm⟩
    · exact ⟨0, I.zero_mem, 1, (IsLocalization.mk'_zero 1).symm⟩
    · rintro _ _ _ _ ⟨a₁, ha₁, w₁, rfl⟩ ⟨a₂, ha₂, w₂, rfl⟩
      exact ⟨a₁ * (w₂ : S) + a₂ * (w₁ : S),
        I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_right _ ha₂),
        w₁ * w₂, (IsLocalization.mk'_add a₁ a₂ w₁ w₂).symm⟩
    · rintro r _ _ ⟨a, ha, w, rfl⟩
      obtain ⟨b, v, rfl⟩ := IsLocalization.exists_mk'_eq W r
      rw [smul_eq_mul]
      exact ⟨b * a, I.mul_mem_left b ha, v * w, (IsLocalization.mk'_mul L b a v w).symm⟩
  · rintro ⟨a, ha, w, rfl⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact (Ideal.map (algebraMap S L) I).mul_mem_right _ (Ideal.mem_map_of_mem _ ha)

/-- Extension along any localization `IsLocalization W L` of a commutative semiring `S` preserves
semisubtractive ideals. -/
theorem IsSemisubtractive.map_isLocalization {S : Type*} [CommSemiring S] (W : Submonoid S)
    (L : Type*) [CommSemiring L] [Algebra S L] [IsLocalization W L] {I : Ideal S}
    (hI : IsSemisubtractive I) : IsSemisubtractive (Ideal.map (algebraMap S L) I) := by
  rw [isSemisubtractive_def]
  intro z u hzu hz
  obtain ⟨a, haI, w, rfl⟩ := (mem_map_algebraMap_iff_exists_mk' W L).mp hz
  obtain ⟨b, v, rfl⟩ := IsLocalization.exists_mk'_eq W u
  rw [← IsLocalization.mk'_add] at hzu
  obtain ⟨c, hc⟩ := (IsLocalization.mk'_eq_zero_iff (S := L) _ _).mp hzu
  rw [mul_add] at hc
  have hca : (c : S) * (a * (v : S)) ∈ I := I.mul_mem_left _ (I.mul_mem_right _ haI)
  have hcb : (c : S) * (b * (w : S)) ∈ I := (isSemisubtractive_def I).mp hI hc hca
  have hbwc : b * ((w * c : W) : S) ∈ I := by
    have heq : b * ((w * c : W) : S) = (c : S) * (b * (w : S)) := by
      simp only [Submonoid.coe_mul]
      ring
    exact heq ▸ hcb
  exact (mem_map_algebraMap_iff_exists_mk' W L).mpr
    ⟨b * ((w * c : W) : S), hbwc, v * (w * c), (IsLocalization.mk'_cancel b v (w * c)).symm⟩

/-- If `I` is a semisubtractive ideal of `S`, then its extension `extendedCancelIdeal I` in
`CancelLocalization S` is semisubtractive. -/
theorem IsSemisubtractive.extendedCancelIdeal {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) : IsSemisubtractive (extendedCancelIdeal I) := by
  rw [extendedCancelIdeal_def]
  exact hI.map_isLocalization (mulCancelSubmonoid S) (CancelLocalization S)

/-- Bundled extension `A S_X` of a `SemisubtractiveIdeal S` to `CancelLocalization S`. -/
noncomputable def SemisubtractiveIdeal.extendedCancel {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) : SemisubtractiveIdeal (CancelLocalization S) :=
  ⟨extendedCancelIdeal A.toIdeal, by exact A.isSemisubtractive.extendedCancelIdeal⟩

/-- Underlying ideal of `SemisubtractiveIdeal.extendedCancel A`. -/
@[simp]
theorem toIdeal_extendedCancel {S : Type*} [CommSemiring S] (A : SemisubtractiveIdeal S) :
    A.extendedCancel.toIdeal = extendedCancelIdeal A.toIdeal :=
  rfl

/-! ### Preservation of `s`-locality under localization and non-vacuity witness -/

/-- For every ideal `I` of a commutative semiring `S`, `(Set.univ : Set S) ∩ I` contains `0` and is
therefore never empty (showing that `S ∩ m = ∅` in the source is a typographical slip for
`X ∩ m = ∅`). -/
theorem univ_inter_ideal_ne_empty {S : Type*} [CommSemiring S] (I : Ideal S) :
    (Set.univ : Set S) ∩ (I : Set S) ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨0, Set.mem_univ 0, I.zero_mem⟩

/-- An extended ideal `Ideal.map (algebraMap S L) I` in a localization `IsLocalization W L` is
proper (`≠ ⊤`) if and only if `W` and `I` are disjoint as subsets of `S`. -/
theorem map_isLocalization_ne_top_iff_disjoint {S : Type*} [CommSemiring S] (W : Submonoid S)
    (L : Type*) [CommSemiring L] [Algebra S L] [IsLocalization W L] (I : Ideal S) :
    Ideal.map (algebraMap S L) I ≠ ⊤ ↔ Disjoint (W : Set S) (I : Set S) := by
  rw [ne_eq, Ideal.eq_top_iff_one, mem_map_algebraMap_iff_exists_mk' W L, Set.disjoint_left]
  push Not
  constructor
  · intro h x hxW hxI
    exact h x hxI ⟨x, hxW⟩ (IsLocalization.mk'_self' L (x := ⟨x, hxW⟩)).symm
  · intro h a haI w h1
    have hmk : IsLocalization.mk' L (w : S) w = IsLocalization.mk' L a w := by
      rw [IsLocalization.mk'_self', h1]
    obtain ⟨c, hc⟩ := IsLocalization.eq.mp hmk
    have hcw_mem : ((c * (w * w) : W) : S) ∈ (W : Set S) := (c * (w * w)).2
    have hcw_I : ((c * (w * w) : W) : S) ∈ (I : Set S) := by
      change (c : S) * ((w : S) * (w : S)) ∈ I
      rw [hc]
      exact I.mul_mem_left _ (I.mul_mem_left _ haI)
    exact h hcw_mem hcw_I

/-- For a bundled semisubtractive ideal `A` of `S`, its extension `A.extendedCancel` in
`CancelLocalization S` is proper (`≠ ⊤`) if and only if `mulCancelSubmonoid S` is disjoint from
`A`. -/
theorem extendedCancel_ne_top_iff_disjoint {S : Type*} [CommSemiring S]
    (A : SemisubtractiveIdeal S) :
    A.extendedCancel ≠ ⊤ ↔ Disjoint (mulCancelSubmonoid S : Set S) (A : Set S) := by
  rw [ne_eq, ← toIdeal_injective.eq_iff, toIdeal_extendedCancel, toIdeal_top,
    extendedCancelIdeal_def]
  exact map_isLocalization_ne_top_iff_disjoint (mulCancelSubmonoid S) (CancelLocalization S)
    A.toIdeal

/-- General localization theorem for `s`-local semirings: if `S` is `s`-local with maximal
semisubtractive ideal `M` and `W : Submonoid S` is disjoint from `M`, then any localization `L` of
`S` at `W` is `s`-local with unique maximal semisubtractive ideal
`Ideal.map (algebraMap S L) M.toIdeal`. -/
theorem isSLocal_isLocalization_of_disjoint {S : Type*} [CommSemiring S] (W : Submonoid S)
    (L : Type*) [CommSemiring L] [Algebra S L] [IsLocalization W L] (hS : IsSLocal S)
    {M : SemisubtractiveIdeal S} (hM : IsCoatom M) (hdisj : Disjoint (W : Set S) (M : Set S)) :
    let ML : SemisubtractiveIdeal L :=
      ⟨Ideal.map (algebraMap S L) M.toIdeal, M.isSemisubtractive.map_isLocalization W L⟩
    IsSLocal L ∧ IsCoatom ML ∧ ∀ K : SemisubtractiveIdeal L, IsCoatom K → K = ML := by
  intro ML
  obtain ⟨M₀, _, hM₀_uniq⟩ := (isSLocal_def S).mp hS
  have hMM₀ : M = M₀ := hM₀_uniq M hM
  have huniq : ∀ N : SemisubtractiveIdeal S, IsCoatom N → N = M :=
    fun N hN ↦ (hM₀_uniq N hN).trans hMM₀.symm
  have hML_ne : ML ≠ ⊤ := by
    intro htop
    have hmap_top : Ideal.map (algebraMap S L) M.toIdeal = ⊤ :=
      congrArg SemisubtractiveIdeal.toIdeal htop
    exact (map_isLocalization_ne_top_iff_disjoint W L M.toIdeal).mpr hdisj hmap_top
  refine isSLocal_of_forall_ne_top_le hML_ne fun J hJ z hzJ ↦ ?_
  have hcomap_ne : SemisubtractiveIdeal.comap (algebraMap S L) J ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ SemisubtractiveIdeal.comap (algebraMap S L) J := by
      rw [htop]
      trivial
    rw [mem_comap, map_one] at h1
    apply hJ
    apply SemisubtractiveIdeal.ext
    rw [toIdeal_top, Ideal.eq_top_iff_one]
    exact h1
  have hcomap_le : SemisubtractiveIdeal.comap (algebraMap S L) J ≤ M :=
    le_of_ne_top_of_unique_maximal huniq hcomap_ne
  obtain ⟨a, w, rfl⟩ := IsLocalization.exists_mk'_eq W z
  have ha_mem : algebraMap S L a ∈ J.toIdeal := by
    rw [← IsLocalization.mk'_spec L a w]
    exact J.toIdeal.mul_mem_right _ hzJ
  have haM : a ∈ M.toIdeal := hcomap_le (mem_comap.mpr ha_mem)
  exact (mem_map_algebraMap_iff_exists_mk' W L).mpr ⟨a, haM, w, rfl⟩

/-- If `S` is an `s`-local commutative semiring with maximal semisubtractive ideal `M` disjoint
from `mulCancelSubmonoid S`, then `CancelLocalization S` is an `s`-local semiring with unique
maximal semisubtractive ideal `M.extendedCancel`. -/
theorem isSLocal_cancelLocalization_of_disjoint {S : Type*} [CommSemiring S] (hS : IsSLocal S)
    {M : SemisubtractiveIdeal S} (hM : IsCoatom M)
    (hdisj : Disjoint (mulCancelSubmonoid S : Set S) (M : Set S)) :
    IsSLocal (CancelLocalization S) ∧ IsCoatom M.extendedCancel ∧
      ∀ K : SemisubtractiveIdeal (CancelLocalization S), IsCoatom K → K = M.extendedCancel :=
  isSLocal_isLocalization_of_disjoint (mulCancelSubmonoid S) (CancelLocalization S) hS hM hdisj

/-- Auxiliary non-ring dual-number commutative semiring `{(c₀, d) ∈ ℚ × ℚ | 0 ≤ c₀}` with
`(c₀, d) * (c₀', d') = (c₀ c₀', c₀ d' + d c₀')`. -/
@[ext]
private structure DualNonnegRat where
  c0 : ℚ
  d : ℚ
  c0_nonneg : 0 ≤ c0

private instance : Zero DualNonnegRat := ⟨⟨0, 0, le_rfl⟩⟩
private instance : One DualNonnegRat := ⟨⟨1, 0, zero_le_one⟩⟩
private instance : Add DualNonnegRat :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.d + y.d, add_nonneg x.c0_nonneg y.c0_nonneg⟩⟩
private instance : Mul DualNonnegRat :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.d + x.d * y.c0, mul_nonneg x.c0_nonneg y.c0_nonneg⟩⟩

@[simp] private theorem dnr_zero_c0 : (0 : DualNonnegRat).c0 = 0 := rfl
@[simp] private theorem dnr_zero_d : (0 : DualNonnegRat).d = 0 := rfl
@[simp] private theorem dnr_one_c0 : (1 : DualNonnegRat).c0 = 1 := rfl
@[simp] private theorem dnr_one_d : (1 : DualNonnegRat).d = 0 := rfl
@[simp] private theorem dnr_add_c0 (x y : DualNonnegRat) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem dnr_add_d (x y : DualNonnegRat) : (x + y).d = x.d + y.d := rfl
@[simp] private theorem dnr_mul_c0 (x y : DualNonnegRat) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem dnr_mul_d (x y : DualNonnegRat) :
    (x * y).d = x.c0 * y.d + x.d * y.c0 := rfl

private instance : CommSemiring DualNonnegRat where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial DualNonnegRat :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg DualNonnegRat.c0 h)⟩⟩

/-- Intended-domain non-vacuity witness for `isSLocal_cancelLocalization_of_disjoint`: there exists
a nontrivial commutative semiring `S` that is neither a ring (`addInvSet S ≠ Set.univ`) nor
zerosumfree (`addInvSet S ≠ {0}`) and is `s`-local with a nonzero unique maximal semisubtractive
ideal `M` disjoint from `mulCancelSubmonoid S`. -/
theorem exists_nonRing_isSLocal_disjoint_mulCancelSubmonoid :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (M : SemisubtractiveIdeal S),
      addInvSet S ≠ Set.univ ∧ addInvSet S ≠ {0} ∧ IsSLocal S ∧ M ≠ ⊥ ∧ IsCoatom M ∧
        (∀ N : SemisubtractiveIdeal S, IsCoatom N → N = M) ∧
        Disjoint (mulCancelSubmonoid S : Set S) (M : Set S) := by
  let M_id : Ideal DualNonnegRat :=
    { carrier := {x : DualNonnegRat | x.c0 = 0}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy ↦ by change x.c0 + y.c0 = 0; rw [hx, hy, add_zero]
      smul_mem' := fun r x hx ↦ by change r.c0 * x.c0 = 0; rw [hx, mul_zero] }
  have hM_semi : IsSemisubtractive M_id := by
    rw [isSemisubtractive_def]
    intro x y hxy hx
    change y.c0 = 0
    have hc0 : x.c0 + y.c0 = 0 := congrArg DualNonnegRat.c0 hxy
    change x.c0 = 0 at hx
    linarith
  let M : SemisubtractiveIdeal DualNonnegRat := ⟨M_id, hM_semi⟩
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : DualNonnegRat) ∈ M := by rw [htop]; trivial
    exact one_ne_zero (α := ℚ) h1
  have hle_M : ∀ A : SemisubtractiveIdeal DualNonnegRat, A ≠ ⊤ → A ≤ M := by
    intro A hA x hxA
    change x.c0 = 0
    by_contra hx0
    let inv_x : DualNonnegRat :=
      ⟨x.c0⁻¹, -(x.d * x.c0⁻¹ * x.c0⁻¹), inv_nonneg.mpr x.c0_nonneg⟩
    have hprod : x * inv_x = 1 := by
      ext
      · exact mul_inv_cancel₀ hx0
      · dsimp [inv_x]
        calc
          x.c0 * -(x.d * x.c0⁻¹ * x.c0⁻¹) + x.d * x.c0⁻¹ =
              -(x.c0 * x.c0⁻¹) * (x.d * x.c0⁻¹) + x.d * x.c0⁻¹ := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hx0]; ring
    apply hA
    apply SemisubtractiveIdeal.ext
    rw [toIdeal_top, Ideal.eq_top_iff_one, ← hprod]
    exact A.toIdeal.mul_mem_right inv_x hxA
  obtain ⟨hsloc, hcoatom, huniq⟩ := isSLocal_of_forall_ne_top_le hM_ne_top hle_M
  let eps : DualNonnegRat := ⟨0, 1, le_rfl⟩
  have heps_ne : eps ≠ 0 := fun h ↦ one_ne_zero (congrArg DualNonnegRat.d h)
  refine ⟨DualNonnegRat, inferInstance, inferInstance, M, ?_, ?_, hsloc, ?_, hcoatom, huniq, ?_⟩
  · intro huniv
    have h1V : (1 : DualNonnegRat) ∈ addInvSet DualNonnegRat := huniv ▸ Set.mem_univ 1
    obtain ⟨y, hy⟩ := mem_addInvSet.mp h1V
    have hc0 : (1 : ℚ) + y.c0 = 0 := congrArg DualNonnegRat.c0 hy
    linarith [y.c0_nonneg]
  · intro hzero
    have hepsV : eps ∈ addInvSet DualNonnegRat :=
      mem_addInvSet.mpr ⟨⟨0, -1, le_rfl⟩, by ext <;> simp [eps]⟩
    rw [hzero, Set.mem_singleton_iff] at hepsV
    exact heps_ne hepsV
  · intro hbot
    have hepsM : eps ∈ M := rfl
    rw [hbot, ← mem_toIdeal, toIdeal_bot, Submodule.mem_bot] at hepsM
    exact heps_ne hepsM
  · rw [Set.disjoint_left]
    intro x hxReg hxM
    rw [SetLike.mem_coe, mem_mulCancelSubmonoid] at hxReg
    change x.c0 = 0 at hxM
    have hmul : x * eps = x * 0 := by
      ext <;> simp [eps, hxM]
    exact heps_ne (hxReg.left hmul)

end Papers.arxiv_2409_16192
