module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Tim Stokes, "D-inverse
   constellations", arXiv:2403.17282, https://arxiv.org/abs/2403.17282. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Star.PartialIsometry
public import Papers.arxiv_2403_17282.Nambooripad

/-!
# Pre-Reduced Corollary and Lawson's Partial Isometries

Formalization of the second part of Section 5 of Gould and Stokes
(`arXiv:2403.17282`), covering Corollary 5.3, its counterexamples and sharp
repaired characterization, the failure of `(s · t)' = t' · s'` in general, and Lawson's
D-inverse constellation and ordered groupoid of partial isometries $I^*(S)$ in an involuted
semigroup `[Semigroup S] [StarMul S]`, formalized under standard Lean axioms under left-to-right
composition (`x · y` means "first `x`, then `y`").

## Main declarations
- **Corollary 5.3, counterexamples, and repaired characterization**:
  `uniqueEInv`, `tTruncMul?`, `zmod3_counterexample_uniqueEInv_not_mem`,
  `zmod4_counterexample_tTruncMul?_fails_const2`, `tEquivIEPairs`,
  `isIEProductClosed_of_tProductClosed`, `tNormDInverseConstellation`,
  `tNormConstellationIsoIEPairs`, `eRegularDInverseConstellation`,
  `tNormDInverseConstellation_isEInverseOf_mul`, and `tNorm_inv_mul_not_comp_matrix2`.
- **Lawson's partial isometries $I^*(S)$ on involuted semigroups**:
  `starProjections`, `partialIsometries`, `starProjections_eq_mul_star_self`,
  `isReducedIdempotentSet_starProjections`, `isTNormal_starProjections_partialIsometries`,
  `lawsonDInverseConstellation`, `lawsonDInverseConstellation_comp_iff`,
  `lawsonOrderedGroupoid`, explicit domain/range/composition/order/restriction/corestriction
  formulas matching Lawson's construction, and a non-inverse intended-domain benchmark on
  `Matrix (Fin 2) (Fin 2) ℤ` (`matrix2_int_lawson_noninverse_benchmark`).

## Source correspondence
`invconst_resub.tex`, Section 5 (`\label{sec:construct}`,
lines 538–556 and 594–608): Corollary 5.3, Lawson's partial-isometry
construction $I^*(S)$, and the concluding remark on non-existence of $t' \cdot s'$.

## Formalization Notes
- **Corollary 5.3: missing $E$-inverse closure and product closure on $T$**:
  For $E \subseteq T \subseteq R_E(S)$ with $E$ pre-reduced and $T$-normal, every $s \in T$ has a
  unique $E$-inverse $s' \in S$, which need not lie in $T$: on `Multiplicative (ZMod 3)` with
  $E = \{1\}$ and $T = \{1, \overline{1}\}$, all stated hypotheses hold yet
  $(\overline{1})' = \overline{2} \notin T$ (`zmod3_counterexample_uniqueEInv_not_mem`). Even when
  $T$ is closed under $E$-inverses (as in `Multiplicative (ZMod 4)` with $E = \{1\}$ and
  $T = \{1, \overline{1}, \overline{3}\}$), composable pairs in $T$ need not have product in $T$,
  and truncating the partial product to $T$ violates `(Const2)`
  (`zmod4_counterexample_tTruncMul?_fails_const2`). Adding closure of $T$ under `uniqueEInv E` and
  under composable products makes Corollary 5.3 valid (`tNormDInverseConstellation`,
  `tNormConstellationIsoIEPairs`), and both closure properties hold unconditionally for
  $T = R_E(S)$ (`eRegularDInverseConstellation`) and for Lawson's $T = I^*(S)$
  (`lawsonDInverseConstellation`).
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u

/-! ### 1. Corollary 5.3: Pre-Reduced $E$, Counterexamples on $T$, and Repaired Formulation -/

section Corollary53
variable {S : Type u} [Semigroup S]

/-- Noncomputable unique $E$-inverse function `uniqueEInv E s` when `E` is pre-reduced and `s` is
$E$-regular (returning `s'` satisfying `IsEInverseOf E s s'`). -/
noncomputable def uniqueEInv (E : Set S) (s : S) : S := by
  classical
  exact if h : IsERegular E s then Classical.choose (isERegular_iff_exists_isEInverseOf.mp h) else s

/-- For any $E$-regular element `s`, `uniqueEInv E s` is an $E$-inverse of `s`. -/
theorem isEInverseOf_uniqueEInv {E : Set S} {s : S} (hs : IsERegular E s) :
    IsEInverseOf E s (uniqueEInv E s) := by
  classical
  change IsEInverseOf E s
    (if h : IsERegular E s then Classical.choose (isERegular_iff_exists_isEInverseOf.mp h) else s)
  simp only [hs, ↓reduceDIte]
  exact Classical.choose_spec (isERegular_iff_exists_isEInverseOf.mp hs)

/-- When `E ⊆ E(S)` is pre-reduced, `uniqueEInv E s` coincides with every $E$-inverse `u` of `s`. -/
theorem uniqueEInv_eq_of_isEInverseOf {E : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hPre : IsPreReducedIdempotentSet E) {s u : S} (hu : IsEInverseOf E s u) :
    uniqueEInv E s = u := by
  have hs : IsERegular E s := isERegular_iff_exists_isEInverseOf.mpr ⟨u, hu⟩
  exact ((forall_unique_isEInverseOf_iff_isPreReducedIdempotentSet hE).mpr hPre)
    s _ _ (isEInverseOf_uniqueEInv hs) hu

/-- When `E ⊆ E(S)` is pre-reduced, `uniqueEInv E` is involutive on $E$-regular elements. -/
@[grind =]
theorem uniqueEInv_uniqueEInv {E : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hPre : IsPreReducedIdempotentSet E) {s : S} (hs : IsERegular E s) :
    uniqueEInv E (uniqueEInv E s) = s :=
  uniqueEInv_eq_of_isEInverseOf hE hPre (isEInverseOf_uniqueEInv hs).symm

/-- When `E ⊆ E(S)` is pre-reduced, every `e ∈ E` is its own unique $E$-inverse. -/
@[grind =]
theorem uniqueEInv_of_mem {E : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hPre : IsPreReducedIdempotentSet E) {e : S} (he : e ∈ E) :
    uniqueEInv E e = e :=
  uniqueEInv_eq_of_isEInverseOf hE hPre (isEInverseOf_self_of_mem hE he)

/-- Truncated partial product on `T : Set S`: for `s, t ∈ T`, `s · t = s * t` when
`s = s * t * uniqueEInv E t`, `t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s`, and
`s * t ∈ T`. -/
noncomputable def tTruncMul? (E T : Set S) (s t : T) : Option T := by
  classical
  exact if h : s.1 = s.1 * t.1 * uniqueEInv E t.1 ∧
      t.1 * uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E s.1 ∧ s.1 * t.1 ∈ T
    then some ⟨s.1 * t.1, h.2.2⟩ else none

lemma tTruncMul?_def (E T : Set S) (s t : T) :
    tTruncMul? E T s t = by
      classical
      exact if h : s.1 = s.1 * t.1 * uniqueEInv E t.1 ∧
          t.1 * uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E s.1 ∧ s.1 * t.1 ∈ T
        then some ⟨s.1 * t.1, h.2.2⟩ else none := rfl

@[simp, grind =]
theorem tTruncMul?_isSome_iff {E T : Set S} {s t : T} :
    (tTruncMul? E T s t).isSome ↔
      s.1 = s.1 * t.1 * uniqueEInv E t.1 ∧
        t.1 * uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E s.1 ∧ s.1 * t.1 ∈ T := by
  classical
  rw [tTruncMul?_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem tTruncMul?_eq_some_iff {E T : Set S} {s t r : T} :
    tTruncMul? E T s t = some r ↔
      s.1 = s.1 * t.1 * uniqueEInv E t.1 ∧
        t.1 * uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E s.1 ∧ r.1 = s.1 * t.1 := by
  classical
  rw [tTruncMul?_def]
  split_ifs with h
  · constructor
    · intro hr
      exact ⟨h.1, h.2.1, (congrArg Subtype.val (Option.some.inj hr)).symm⟩
    · rintro ⟨_, _, hr⟩
      exact congrArg some (Subtype.ext hr.symm)
  · constructor
    · intro hr; simp at hr
    · rintro ⟨h1, h2, hr⟩
      exfalso
      apply h
      refine ⟨h1, h2, ?_⟩
      rw [← hr]
      exact r.2

/-- Counterexample showing necessity of $E$-inverse closure of `T`: in `Multiplicative (ZMod 3)`
with `E = {1}` and `T = {1, of 1}`, `E` is reduced (hence pre-reduced), `E ⊆ T ⊆ R_E(S)`, and `E`
is `T`-normal, yet `uniqueEInv E (of 1) = of 2 ∉ T` and `T` admits no `DInverseConstellation`
structure with `inv = uniqueEInv E`. -/
theorem zmod3_counterexample_uniqueEInv_not_mem :
    let S := Multiplicative (ZMod 3)
    let E : Set S := {1}
    let T : Set S := {1, Multiplicative.ofAdd (1 : ZMod 3)}
    E ⊆ InverseSemigroup.idempotents S ∧ IsPreReducedIdempotentSet E ∧
      E ⊆ T ∧ T ⊆ eRegularSet E ∧ IsTNormal E T ∧
      uniqueEInv E (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3) ∧
      Multiplicative.ofAdd (2 : ZMod 3) ∉ T ∧
      ¬ (∃ 𝒬 : DInverseConstellation T,
          𝒬.mul? = tTruncMul? E T ∧ ∀ s : T, (𝒬.inv s).1 = uniqueEInv E s.1) := by
  intro S E T
  have hE : E ⊆ InverseSemigroup.idempotents S := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx, InverseSemigroup.mem_idempotents_iff, mul_one]
  have hPre : IsPreReducedIdempotentSet E := by
    intro e f he hf
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp hf]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hET : E ⊆ T := by
    intro x hx; exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx))
  have hTR : T ⊆ eRegularSet E := by
    intro x hx
    rcases hx with rfl | rfl
    · exact isERegular_of_mem hE rfl
    · exact mem_eRegularSet_iff_exists_isEInverseOf.mpr
        ⟨Multiplicative.ofAdd 2, by decide, by decide, by decide, by decide⟩
  have hNorm : IsTNormal E T := by
    intro e s s' he _ _ hss' _ _
    rcases Set.mem_singleton_iff.mp he with rfl
    simpa only [mul_one] using hss'.2.2.2
  have hInv1 : uniqueEInv E (Multiplicative.ofAdd (1 : ZMod 3)) =
      Multiplicative.ofAdd (2 : ZMod 3) :=
    uniqueEInv_eq_of_isEInverseOf hE hPre ⟨by decide, by decide, by decide, by decide⟩
  have hNotMem : Multiplicative.ofAdd (2 : ZMod 3) ∉ T := by
    intro hm
    rcases hm with h_eq | h_eq <;> cases h_eq
  have hNoConst : ¬ (∃ 𝒬 : DInverseConstellation T,
      𝒬.mul? = tTruncMul? E T ∧ ∀ s : T, (𝒬.inv s).1 = uniqueEInv E s.1) := by
    rintro ⟨𝒬, _, hinv⟩
    have h1 := hinv ⟨Multiplicative.ofAdd (1 : ZMod 3), Or.inr rfl⟩
    rw [hInv1] at h1
    exact hNotMem (h1 ▸ (𝒬.inv ⟨Multiplicative.ofAdd (1 : ZMod 3), Or.inr rfl⟩).2)
  exact ⟨hE, hPre, hET, hTR, hNorm, hInv1, hNotMem, hNoConst⟩

/-- Counterexample showing necessity of composable-product closure of `T`: even when `E` is reduced
(hence pre-reduced), `E ⊆ T ⊆ R_E(S)`, `E` is `T`-normal, and `T` is closed under `uniqueEInv E`
(as in `Multiplicative (ZMod 4)` with `E = {1}` and `T = {1, of 1, of 3}`), the truncated partial
product `tTruncMul? E T` fails `(Const2)` (`(p · 1)` and `(1 · p)` exist, while `(p · p)` fails
membership in `T`), and `T` admits no `DInverseConstellation` structure under `tTruncMul? E T`. -/
theorem zmod4_counterexample_tTruncMul?_fails_const2 :
    let S := Multiplicative (ZMod 4)
    let E : Set S := {1}
    let T : Set S := {1, Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}
    let p : T := ⟨Multiplicative.ofAdd (1 : ZMod 4), Or.inr (Or.inl rfl)⟩
    let d1 : T := ⟨1, Or.inl rfl⟩
    E ⊆ InverseSemigroup.idempotents S ∧ IsPreReducedIdempotentSet E ∧
      E ⊆ T ∧ T ⊆ eRegularSet E ∧ IsTNormal E T ∧
      (∀ s ∈ T, uniqueEInv E s ∈ T) ∧
      ((tTruncMul? E T p d1).isSome ∧ (tTruncMul? E T d1 p).isSome ∧
        ¬ ((tTruncMul? E T d1 p).bind (tTruncMul? E T p ·)).isSome) ∧
      ¬ (∃ 𝒬 : DInverseConstellation T, 𝒬.mul? = tTruncMul? E T) := by
  intro S E T p d1
  have hE : E ⊆ InverseSemigroup.idempotents S := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx, InverseSemigroup.mem_idempotents_iff, mul_one]
  have hPre : IsPreReducedIdempotentSet E := by
    intro e f he hf
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp hf]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hET : E ⊆ T := by
    intro x hx; exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx))
  have hTR : T ⊆ eRegularSet E := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact isERegular_of_mem hE rfl
    · exact mem_eRegularSet_iff_exists_isEInverseOf.mpr
        ⟨Multiplicative.ofAdd 3, by decide, by decide, by decide, by decide⟩
    · exact mem_eRegularSet_iff_exists_isEInverseOf.mpr
        ⟨Multiplicative.ofAdd 1, by decide, by decide, by decide, by decide⟩
  have hNorm : IsTNormal E T := by
    intro e s s' he _ _ hss' _ _
    rcases Set.mem_singleton_iff.mp he with rfl
    simpa only [mul_one] using hss'.2.2.2
  have hInv1 : uniqueEInv E (Multiplicative.ofAdd (1 : ZMod 4)) =
      Multiplicative.ofAdd (3 : ZMod 4) :=
    uniqueEInv_eq_of_isEInverseOf hE hPre ⟨by decide, by decide, by decide, by decide⟩
  have hInv3 : uniqueEInv E (Multiplicative.ofAdd (3 : ZMod 4)) =
      Multiplicative.ofAdd (1 : ZMod 4) :=
    uniqueEInv_eq_of_isEInverseOf hE hPre ⟨by decide, by decide, by decide, by decide⟩
  have hInvCl : ∀ s ∈ T, uniqueEInv E s ∈ T := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [uniqueEInv_of_mem hE hPre rfl]; exact Or.inl rfl
    · rw [hInv1]; exact Or.inr (Or.inr rfl)
    · rw [hInv3]; exact Or.inr (Or.inl rfl)
  have h_pd1 : (tTruncMul? E T p d1).isSome := by
    rw [tTruncMul?_isSome_iff, uniqueEInv_of_mem hE hPre rfl]
    exact ⟨by simp [p, d1], by simp [p, d1], by simp [p, d1, T]⟩
  have h_d1p : (tTruncMul? E T d1 p).isSome := by
    rw [tTruncMul?_isSome_iff, uniqueEInv_of_mem hE hPre rfl, hInv1]
    exact ⟨by decide, by decide, by simp [p, d1, T]⟩
  have h_no_assoc : ¬ ((tTruncMul? E T d1 p).bind (tTruncMul? E T p ·)).isSome := by
    have h_d1p_eq : tTruncMul? E T d1 p = some p := by
      rw [tTruncMul?_eq_some_iff, uniqueEInv_of_mem hE hPre rfl, hInv1]
      exact ⟨by decide, by decide, by simp [p, d1]⟩
    rw [h_d1p_eq, Option.bind_some, tTruncMul?_isSome_iff]
    intro ⟨_, _, hmem⟩
    have h2 : p.1 * p.1 = Multiplicative.ofAdd (2 : ZMod 4) := by decide
    rw [h2] at hmem
    rcases hmem with h_eq | h_eq | h_eq <;> cases h_eq
  have hNoConst : ¬ (∃ 𝒬 : DInverseConstellation T, 𝒬.mul? = tTruncMul? E T) := by
    rintro ⟨𝒬, hmul⟩
    have h1 : (𝒬.mul? p d1).isSome := by rw [hmul]; exact h_pd1
    have h2 : (𝒬.mul? d1 p).isSome := by rw [hmul]; exact h_d1p
    have ha := 𝒬.comp_assoc h1 h2
    rw [hmul] at ha
    exact h_no_assoc ha
  exact ⟨hE, hPre, hET, hTR, hNorm, hInvCl, ⟨h_pd1, h_d1p, h_no_assoc⟩, hNoConst⟩

/-- Bijection `s ↦ (s, uniqueEInv E s)` between `T` and `iePairs E T` when `E ⊆ E(S)` is
pre-reduced, `T ⊆ R_E(S)`, and `T` is closed under `uniqueEInv E`. -/
noncomputable def tEquivIEPairs {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hPre : IsPreReducedIdempotentSet E) (hTR : T ⊆ eRegularSet E)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T) :
    T ≃ iePairs E T where
  toFun s := ⟨(s.1, uniqueEInv E s.1), s.2, hInvCl s.2, isEInverseOf_uniqueEInv (hTR s.2)⟩
  invFun p := ⟨p.1.1, p.2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    ext
    · rfl
    · exact uniqueEInv_eq_of_isEInverseOf hE hPre p.2.2.2

/-- Under pre-reducedness, `T`-normality, and `uniqueEInv`-closure, closure of `T` under composable
products implies `IsIEProductClosed E T`. -/
theorem isIEProductClosed_of_tProductClosed {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hPre : IsPreReducedIdempotentSet E)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T) (hNorm : IsTNormal E T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) :
    IsIEProductClosed E T := by
  intro s s' t t' hp hq h1 h2
  have hs' : s' = uniqueEInv E s := (uniqueEInv_eq_of_isEInverseOf hE hPre hp.2.2).symm
  have ht' : t' = uniqueEInv E t := (uniqueEInv_eq_of_isEInverseOf hE hPre hq.2.2).symm
  subst hs'
  subst ht'
  have hstT : s * t ∈ T := hProdCl hp.1 hq.1 h1 h2
  have hmul : IsEInverseOf E (s * t) (uniqueEInv E t * uniqueEInv E s) :=
    isEInverseOf_mul_of_isTNormal hNorm hp hq h1 h2
  have ht's' : uniqueEInv E t * uniqueEInv E s = uniqueEInv E (s * t) :=
    (uniqueEInv_eq_of_isEInverseOf hE hPre hmul).symm
  rw [ht's']
  exact ⟨hstT, hInvCl hstT⟩

/-- When `E ⊆ E(S)` is pre-reduced, `E ⊆ T ⊆ R_E(S)`, `E` is `T`-normal, and `T` is closed under
`uniqueEInv E` and composable products, `T` forms a `DInverseConstellation` under `tTruncMul? E T`
with `dom s = s * uniqueEInv E s` and `inv s = uniqueEInv E s`. -/
@[no_expose] noncomputable def tNormDInverseConstellation {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) :
    DInverseConstellation T := by
  let e := tEquivIEPairs hE hPre hTR hInvCl
  let hClosed := isIEProductClosed_of_tProductClosed hE hPre hInvCl hNorm hProdCl
  let 𝒬 := ieDInverseConstellation hE hET hNorm hClosed
  have hmul_eq : ∀ s t : T, tTruncMul? E T s t = (𝒬.mul? (e s) (e t)).map e.symm := by
    intro s t
    rcases hst : tTruncMul? E T s t with _ | r
    · symm
      rw [Option.map_eq_none_iff, Constellation.mul?_eq_none_iff]
      intro hc
      obtain ⟨h1, h2⟩ := (ieDInverseConstellation_comp_iff hE hET hNorm hClosed (e s) (e t)).mp hc
      have hbad : (tTruncMul? E T s t).isSome :=
        tTruncMul?_isSome_iff.mpr ⟨h1, h2, hProdCl s.2 t.2 h1 h2⟩
      rw [hst] at hbad
      simp at hbad
    · obtain ⟨h1, h2, hr⟩ := tTruncMul?_eq_some_iff.mp hst
      have hcomp : 𝒬.Comp (e s) (e t) :=
        (ieDInverseConstellation_comp_iff hE hET hNorm hClosed (e s) (e t)).mpr ⟨h1, h2⟩
      have hq : 𝒬.mul? (e s) (e t) = some (𝒬.mul (e s) (e t) hcomp) := 𝒬.mul?_eq_some hcomp
      rw [hq, Option.map_some]
      congr 1
      apply Subtype.ext
      rw [hr]
      change s.1 * t.1 = (𝒬.mul (e s) (e t) hcomp).1.1
      rw [ieDInverseConstellation_mul]
      rfl
  let 𝒬T : Constellation T :=
    { mul? := tTruncMul? E T
      mul?_assoc_of_right := fun {x y z w} hw ↦ by
        simp only [hmul_eq] at hw ⊢
        rcases hyz : 𝒬.mul? (e y) (e z) with _ | yz
        · simp [hyz] at hw
        · rw [hyz, Option.map_some, Option.bind_some, e.apply_symm_apply] at hw
          rcases hxw : 𝒬.mul? (e x) yz with _ | w'
          · simp [hxw] at hw
          · rw [hxw, Option.map_some] at hw
            obtain rfl := Option.some.inj hw
            have hright : ((𝒬.mul? (e y) (e z)).bind (𝒬.mul? (e x) ·)) = some w' := by
              rw [hyz, Option.bind_some, hxw]
            have hleft := 𝒬.mul?_assoc_of_right hright
            rcases hxy : 𝒬.mul? (e x) (e y) with _ | xy
            · simp [hxy] at hleft
            · rw [Option.map_some, Option.bind_some, e.apply_symm_apply]
              rw [hxy, Option.bind_some] at hleft
              simp [hleft]
      comp_assoc := fun {x y z} hxy hyz ↦ by
        simp only [hmul_eq, Option.isSome_map] at hxy hyz ⊢
        have ha := 𝒬.comp_assoc hxy hyz
        rcases hyz_opt : 𝒬.mul? (e y) (e z) with _ | yz
        · simp [hyz_opt] at ha
        · rw [Option.map_some, Option.bind_some, Option.isSome_map, e.apply_symm_apply]
          rw [hyz_opt, Option.bind_some] at ha
          exact ha
      existsUnique_dom := fun x ↦ by
        obtain ⟨d, ⟨hd_ri, hdx⟩, hd_uniq⟩ := 𝒬.existsUnique_dom (e x)
        refine ⟨e.symm d, ⟨fun a ha ↦ ?_, ?_⟩, fun d' ⟨hd'_ri, hd'x⟩ ↦ ?_⟩
        · simp only [hmul_eq, Option.isSome_map, e.apply_symm_apply] at ha ⊢
          rw [hd_ri (e a) ha, Option.map_some, e.symm_apply_apply]
        · simp only [hmul_eq, e.apply_symm_apply, hdx, Option.map_some, e.symm_apply_apply]
        · rw [← e.symm_apply_apply d']
          congr 1
          refine hd_uniq (e d') ⟨fun a ha ↦ ?_, ?_⟩
          · have h := hd'_ri (e.symm a) (by
              simp only [hmul_eq, Option.isSome_map, e.apply_symm_apply]; exact ha)
            simp only [hmul_eq, e.apply_symm_apply, Option.map_eq_some_iff] at h
            rcases h with ⟨b, hb, hba⟩
            have hb_eq : b = a := e.symm.injective hba
            rwa [hb_eq] at hb
          · simp only [hmul_eq, Option.map_eq_some_iff] at hd'x
            rcases hd'x with ⟨b, hb, hbx⟩
            have hb_eq : b = e x := e.symm.injective (hbx.trans (e.symm_apply_apply x).symm)
            rwa [hb_eq] at hb }
  have hdomT : ∀ x : T, 𝒬T.dom x = e.symm (𝒬.dom (e x)) := fun x ↦ by
    symm
    refine 𝒬T.dom_unique (fun a ha ↦ ?_) ?_
    · change (tTruncMul? E T a (e.symm (𝒬.dom (e x)))).isSome at ha
      rw [hmul_eq, Option.isSome_map, e.apply_symm_apply] at ha
      change tTruncMul? E T a (e.symm (𝒬.dom (e x))) = some a
      rw [hmul_eq, e.apply_symm_apply, 𝒬.isRightIdentity_dom (e x) (e a) ha, Option.map_some,
        e.symm_apply_apply]
    · change tTruncMul? E T (e.symm (𝒬.dom (e x))) x = some x
      rw [hmul_eq, e.apply_symm_apply, 𝒬.mul?_dom_self (e x), Option.map_some, e.symm_apply_apply]
  have hswap : ∀ x : T, 𝒬T.IsDInverseOf x ⟨uniqueEInv E x.1, hInvCl x.2⟩ := fun x ↦ by
    have hx_inv : e ⟨uniqueEInv E x.1, hInvCl x.2⟩ = 𝒬.inv (e x) := by
      apply Subtype.ext
      rw [ieDInverseConstellation_inv]
      change (uniqueEInv E x.1, uniqueEInv E (uniqueEInv E x.1)) = (uniqueEInv E x.1, x.1)
      rw [uniqueEInv_uniqueEInv hE hPre (hTR x.2)]
    refine ⟨?_, ?_⟩
    · change tTruncMul? E T x ⟨uniqueEInv E x.1, hInvCl x.2⟩ = some (𝒬T.dom x)
      rw [hmul_eq, hx_inv, 𝒬.mul?_self_inv (e x), Option.map_some, hdomT x]
    · change tTruncMul? E T ⟨uniqueEInv E x.1, hInvCl x.2⟩ x =
        some (𝒬T.dom ⟨uniqueEInv E x.1, hInvCl x.2⟩)
      rw [hmul_eq, hx_inv, 𝒬.mul?_inv_self (e x), Option.map_some, hdomT, hx_inv]
  have hN : 𝒬T.IsNormal := by
    rintro d₁ d₂ ⟨x, rfl⟩ ⟨y, rfl⟩ hd₁₂ hd₂₁
    rw [hdomT x, hdomT y] at hd₁₂ hd₂₁ ⊢
    change (tTruncMul? E T (e.symm (𝒬.dom (e x))) (e.symm (𝒬.dom (e y)))).isSome at hd₁₂
    change (tTruncMul? E T (e.symm (𝒬.dom (e y))) (e.symm (𝒬.dom (e x)))).isSome at hd₂₁
    rw [hmul_eq, Option.isSome_map, e.apply_symm_apply, e.apply_symm_apply] at hd₁₂ hd₂₁
    congr 1
    exact 𝒬.isNormal (𝒬.dom_mem_projections _) (𝒬.dom_mem_projections _) hd₁₂ hd₂₁
  exact
    { toConstellation := 𝒬T
      inv := fun x ↦ ⟨uniqueEInv E x.1, hInvCl x.2⟩
      mul?_self_inv := fun x ↦ (hswap x).1
      mul?_inv_self := fun x ↦ (hswap x).2
      inv_unique := fun {x y} hxy ↦
        𝒬T.forall_unique_isDInverseOf_iff_isNormal.mpr hN x y _ hxy (hswap x) }

@[simp, grind =]
theorem tNormDInverseConstellation_mul? {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) (s t : T) :
    (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).mul? s t =
      tTruncMul? E T s t := by
  dsimp only [tNormDInverseConstellation]

@[simp, grind =]
theorem tNormDInverseConstellation_comp_iff {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) (s t : T) :
    (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).Comp s t ↔
      s.1 = s.1 * t.1 * uniqueEInv E t.1 ∧
        t.1 * uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E s.1 := by
  change ((tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).mul? s t).isSome ↔ _
  rw [tNormDInverseConstellation_mul?, tTruncMul?_isSome_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hProdCl s.2 t.2 h1 h2⟩⟩

@[simp, grind =]
theorem tNormDInverseConstellation_mul {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) {s t : T}
    (h : (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).Comp s t) :
    ((tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).mul s t h).1 =
      s.1 * t.1 := by
  obtain ⟨h1, h2⟩ :=
    (tNormDInverseConstellation_comp_iff hE hPre hET hTR hNorm hInvCl hProdCl s t).mp h
  have hm : (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).mul? s t =
      some ⟨s.1 * t.1, hProdCl s.2 t.2 h1 h2⟩ := by
    rw [tNormDInverseConstellation_mul?]
    exact tTruncMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩
  exact congrArg Subtype.val
    ((tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).mul_eq_of_mul?_eq_some hm h)

@[simp, grind =]
theorem tNormDInverseConstellation_inv {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) (s : T) :
    ((tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).inv s).1 =
      uniqueEInv E s.1 := by
  dsimp only [tNormDInverseConstellation]

@[simp, grind =]
theorem tNormDInverseConstellation_dom {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) (s : T) :
    ((tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).dom s).1 =
      s.1 * uniqueEInv E s.1 := by
  let 𝒬T := tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl
  have hmul := 𝒬T.mul?_self_inv s
  rw [tNormDInverseConstellation_mul?, tTruncMul?_eq_some_iff,
    tNormDInverseConstellation_inv] at hmul
  exact hmul.2.2

/-- Explicit constellation isomorphism `T ≅ I_E(T)` via `s ↦ (s, uniqueEInv E s)`. -/
noncomputable def tNormConstellationIsoIEPairs {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) :
    ConstellationIso
      (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).toConstellation
      (ieDInverseConstellation hE hET hNorm
        (isIEProductClosed_of_tProductClosed hE hPre hInvCl hNorm hProdCl)).toConstellation := by
  let e := tEquivIEPairs hE hPre hTR hInvCl
  let hClosed := isIEProductClosed_of_tProductClosed hE hPre hInvCl hNorm hProdCl
  let 𝒬T := tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl
  let 𝒬I := ieDInverseConstellation hE hET hNorm hClosed
  have hrad : IsRadiant 𝒬T.toConstellation 𝒬I.toConstellation e := by
    refine ⟨fun s t hst ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨h1, h2⟩ :=
        (tNormDInverseConstellation_comp_iff hE hPre hET hTR hNorm hInvCl hProdCl s t).mp hst
      have hI : 𝒬I.Comp (e s) (e t) :=
        (ieDInverseConstellation_comp_iff hE hET hNorm hClosed (e s) (e t)).mpr ⟨h1, h2⟩
      rw [𝒬I.mul?_eq_some hI, 𝒬T.mul?_eq_some hst, Option.map_some]
      congr 1
      apply Subtype.ext
      ext
      · change (𝒬I.mul (e s) (e t) hI).1.1 = (𝒬T.mul s t hst).1
        rw [ieDInverseConstellation_mul, tNormDInverseConstellation_mul]
        rfl
      · change (𝒬I.mul (e s) (e t) hI).1.2 = uniqueEInv E (𝒬T.mul s t hst).1
        rw [ieDInverseConstellation_mul, tNormDInverseConstellation_mul]
        have hm : IsEInverseOf E (s.1 * t.1) (uniqueEInv E t.1 * uniqueEInv E s.1) :=
          isEInverseOf_mul_of_isTNormal hNorm (e s).2 (e t).2 h1 h2
        exact (uniqueEInv_eq_of_isEInverseOf hE hPre hm).symm
    · apply Subtype.ext
      have hdom_eq : ((𝒬I.dom (e s)).1) = (s.1 * uniqueEInv E s.1, s.1 * uniqueEInv E s.1) :=
        ieDInverseConstellation_dom hE hET hNorm hClosed (e s)
      have hdomT_eq : (𝒬T.dom s).1 = s.1 * uniqueEInv E s.1 :=
        tNormDInverseConstellation_dom hE hPre hET hTR hNorm hInvCl hProdCl s
      have hss'_mem : s.1 * uniqueEInv E s.1 ∈ E := (isEInverseOf_uniqueEInv (hTR s.2)).2.2.1
      ext
      · exact (congrArg Prod.fst hdom_eq).trans hdomT_eq.symm
      · refine (congrArg Prod.snd hdom_eq).trans ?_
        change s.1 * uniqueEInv E s.1 = uniqueEInv E (𝒬T.dom s).1
        rw [hdomT_eq, uniqueEInv_of_mem hE hPre hss'_mem]
  have hcomp_iff : ∀ s t : T, 𝒬I.Comp (e s) (e t) ↔ 𝒬T.Comp s t := fun s t ↦ by
    rw [tNormDInverseConstellation_comp_iff, ieDInverseConstellation_comp_iff]
    rfl
  have hrad_inv : IsRadiant 𝒬I.toConstellation 𝒬T.toConstellation e.symm := by
    refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
    · have hc : 𝒬T.Comp (e.symm p) (e.symm q) := by
        rw [← hcomp_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact hpq
      have hf := hrad.1 hc
      rw [e.apply_symm_apply, e.apply_symm_apply] at hf
      rw [hf, Option.map_map]
      simp [Function.comp_def]
    · have hd := hrad.2 (e.symm p)
      rw [e.apply_symm_apply] at hd
      exact ((congrArg e.symm hd).trans (e.symm_apply_apply _)).symm
  exact
    { toEquiv := e
      isRadiant_toFun := hrad
      isRadiant_invFun := hrad_inv }

/-- When `E ⊆ E(S)` is pre-reduced and `eRegularSet E`-normal, `eRegularSet E` itself carries a
`DInverseConstellation` structure with multiplication `tTruncMul? E (eRegularSet E)` and
D-inversion `uniqueEInv E`, without any additional closure hypotheses. -/
@[no_expose] noncomputable def eRegularDInverseConstellation {E : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hNorm : IsTNormal E (eRegularSet E)) :
    DInverseConstellation (eRegularSet E) :=
  tNormDInverseConstellation hE hPre (fun _ he ↦ isERegular_of_mem hE he) Set.Subset.rfl hNorm
    (fun _ hs ↦ mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨_, (isEInverseOf_uniqueEInv hs).symm⟩)
    (fun _ _ hs ht h1 h2 ↦ (isIEProductClosed_eRegularSet hNorm
      ⟨hs, mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨_, (isEInverseOf_uniqueEInv hs).symm⟩,
        isEInverseOf_uniqueEInv hs⟩
      ⟨ht, mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨_, (isEInverseOf_uniqueEInv ht).symm⟩,
        isEInverseOf_uniqueEInv ht⟩ h1 h2).1)

/-- Whenever `s · t` exists in `tNormDInverseConstellation`, the semigroup product `s * t ∈ T` has
unique $E$-inverse `uniqueEInv E t * uniqueEInv E s ∈ T` (even though `t' · s'` may fail to exist
in the constellation `T`, as witnessed in `tNorm_inv_mul_not_comp_matrix2`). -/
theorem tNormDInverseConstellation_isEInverseOf_mul {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hPre : IsPreReducedIdempotentSet E)
    (hET : E ⊆ T) (hTR : T ⊆ eRegularSet E) (hNorm : IsTNormal E T)
    (hInvCl : ∀ ⦃s : S⦄, s ∈ T → uniqueEInv E s ∈ T)
    (hProdCl : ∀ ⦃s t : S⦄, s ∈ T → t ∈ T →
      s = s * t * uniqueEInv E t → t * uniqueEInv E t * uniqueEInv E s = uniqueEInv E s →
        s * t ∈ T) {s t : T}
    (h : (tNormDInverseConstellation hE hPre hET hTR hNorm hInvCl hProdCl).Comp s t) :
    s.1 * t.1 ∈ T ∧ uniqueEInv E t.1 * uniqueEInv E s.1 ∈ T ∧
      IsEInverseOf E (s.1 * t.1) (uniqueEInv E t.1 * uniqueEInv E s.1) := by
  obtain ⟨h1, h2⟩ :=
    (tNormDInverseConstellation_comp_iff hE hPre hET hTR hNorm hInvCl hProdCl s t).mp h
  have hstT : s.1 * t.1 ∈ T := hProdCl s.2 t.2 h1 h2
  have hmul : IsEInverseOf E (s.1 * t.1) (uniqueEInv E t.1 * uniqueEInv E s.1) :=
    isEInverseOf_mul_of_isTNormal hNorm ⟨s.2, hInvCl s.2, isEInverseOf_uniqueEInv (hTR s.2)⟩
      ⟨t.2, hInvCl t.2, isEInverseOf_uniqueEInv (hTR t.2)⟩ h1 h2
  have ht's' : uniqueEInv E t.1 * uniqueEInv E s.1 = uniqueEInv E (s.1 * t.1) :=
    (uniqueEInv_eq_of_isEInverseOf hE hPre hmul).symm
  exact ⟨hstT, ht's' ▸ hInvCl hstT, hmul⟩

end Corollary53

/-! ### 2. Lawson's Partial Isometries $I^*(S)$ on Involuted Semigroups -/

section LawsonPartialIsometries

/-- The set $E^*(S) = \{e \in S \mid e^* = e = e^2\}$ of star-projections of an involuted semigroup
`S`, expressed via canonical Mathlib `IsStarProjection`. -/
def starProjections (S : Type u) [Semigroup S] [StarMul S] : Set S :=
  {e : S | IsStarProjection e}

lemma starProjections_def (S : Type u) [Semigroup S] [StarMul S] :
    starProjections S = {e : S | IsStarProjection e} := rfl

@[simp, grind =]
theorem mem_starProjections_iff {S : Type u} [Semigroup S] [StarMul S] {e : S} :
    e ∈ starProjections S ↔ e * e = e ∧ star e = e :=
  isStarProjection_iff'

/-- The set $I^*(S) = \{s \in S \mid s s^* s = s\}$ of partial isometries of an involuted semigroup
`S`, expressed via canonical `TauCeti.IsPartialIsometry`. -/
def partialIsometries (S : Type u) [Semigroup S] [StarMul S] : Set S :=
  {s : S | TauCeti.IsPartialIsometry s}

lemma partialIsometries_def (S : Type u) [Semigroup S] [StarMul S] :
    partialIsometries S = {s : S | TauCeti.IsPartialIsometry s} := rfl

@[simp, grind =]
theorem mem_partialIsometries_iff {S : Type u} [Semigroup S] [StarMul S] {s : S} :
    s ∈ partialIsometries S ↔ s * star s * s = s :=
  TauCeti.isPartialIsometry_iff

/-- Every star-projection is an idempotent: $E^*(S) \subseteq E(S)$. -/
theorem starProjections_subset_idempotents {S : Type u} [Semigroup S] [StarMul S] :
    starProjections S ⊆ InverseSemigroup.idempotents S := fun _ he ↦
  InverseSemigroup.mem_idempotents_iff.mpr (mem_starProjections_iff.mp he).1

/-- Every star-projection is a partial isometry: $E^*(S) \subseteq I^*(S)$. -/
theorem starProjections_subset_partialIsometries {S : Type u} [Semigroup S] [StarMul S] :
    starProjections S ⊆ partialIsometries S := fun _ he ↦
  IsStarProjection.isPartialIsometry he

/-- For every partial isometry $s \in I^*(S)$, its involution $s^*$ is an $E^*(S)$-inverse of
$s$. -/
theorem isEInverseOf_star_of_mem_partialIsometries {S : Type u} [Semigroup S] [StarMul S] {s : S}
    (hs : s ∈ partialIsometries S) :
    IsEInverseOf (starProjections S) s (star s) := by
  have hp : TauCeti.IsPartialIsometry s := hs
  exact ⟨hp.mul_star_mul_self, by simpa only [star_star] using hp.star.mul_star_mul_self,
    hp.isStarProjection_mul_star_self, hp.isStarProjection_star_mul_self⟩

/-- Every partial isometry is $E^*(S)$-regular: $I^*(S) \subseteq R_{E^*(S)}(S)$. -/
theorem partialIsometries_subset_eRegularSet {S : Type u} [Semigroup S] [StarMul S] :
    partialIsometries S ⊆ eRegularSet (starProjections S) := fun _ hs ↦
  mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨_, isEInverseOf_star_of_mem_partialIsometries hs⟩

/-- Characterization of projections from partial isometries: $E^*(S) = \{s s^* \mid s \in
I^*(S)\}$. -/
theorem starProjections_eq_mul_star_self {S : Type u} [Semigroup S] [StarMul S] :
    starProjections S = {e : S | ∃ s ∈ partialIsometries S, e = s * star s} := by
  ext e
  refine ⟨fun he ↦ ⟨e, starProjections_subset_partialIsometries he, ?_⟩, ?_⟩
  · rcases mem_starProjections_iff.mp he with ⟨hee, hstar⟩
    rw [hstar, hee]
  · rintro ⟨s, hs, rfl⟩
    exact (isEInverseOf_star_of_mem_partialIsometries hs).2.2.1

/-- In any involuted semigroup, the set of star-projections $E^*(S)$ is reduced: for
$e, f \in E^*(S)$, $ef = f \iff fe = f$. -/
theorem isReducedIdempotentSet_starProjections {S : Type u} [Semigroup S] [StarMul S] :
    IsReducedIdempotentSet (starProjections S) := by
  intro e f he hf
  have he_star : star e = e := (mem_starProjections_iff.mp he).2
  have hf_star : star f = f := (mem_starProjections_iff.mp hf).2
  constructor
  · intro hef
    calc f * e = star f * star e := by rw [he_star, hf_star]
      _ = star (e * f) := (star_mul e f).symm
      _ = star f := by rw [hef]
      _ = f := hf_star
  · intro hfe
    calc e * f = star e * star f := by rw [he_star, hf_star]
      _ = star (f * e) := (star_mul f e).symm
      _ = star f := by rw [hfe]
      _ = f := hf_star

/-- In any involuted semigroup, $E^*(S)$ is pre-reduced. -/
theorem isPreReducedIdempotentSet_starProjections {S : Type u} [Semigroup S] [StarMul S] :
    IsPreReducedIdempotentSet (starProjections S) :=
  isReducedIdempotentSet_starProjections.isPreReducedIdempotentSet

/-- For every partial isometry $s \in I^*(S)$, `star s` is the unique $E^*(S)$-inverse of `s`. -/
@[simp, grind =]
theorem uniqueEInv_starProjections_eq_star {S : Type u} [Semigroup S] [StarMul S] {s : S}
    (hs : s ∈ partialIsometries S) :
    uniqueEInv (starProjections S) s = star s :=
  uniqueEInv_eq_of_isEInverseOf starProjections_subset_idempotents
    isPreReducedIdempotentSet_starProjections (isEInverseOf_star_of_mem_partialIsometries hs)

/-- Closure of $I^*(S)$ under `star` (hence under `uniqueEInv (starProjections S)`). -/
theorem star_mem_partialIsometries {S : Type u} [Semigroup S] [StarMul S] {s : S}
    (hs : s ∈ partialIsometries S) :
    star s ∈ partialIsometries S :=
  TauCeti.IsPartialIsometry.star hs

/-- In any involuted semigroup, $E^*(S)$ is $I^*(S)$-normal (`IsTNormal (starProjections S)
(partialIsometries S)`). -/
theorem isTNormal_starProjections_partialIsometries {S : Type u} [Semigroup S] [StarMul S] :
    IsTNormal (starProjections S) (partialIsometries S) := by
  intro e s s' he hs _ hss' _ he2
  have hs'_eq : s' = star s :=
    ((forall_unique_isEInverseOf_iff_isPreReducedIdempotentSet
      starProjections_subset_idempotents).mpr isPreReducedIdempotentSet_starProjections)
      s s' (star s) hss' (isEInverseOf_star_of_mem_partialIsometries hs)
  subst hs'_eq
  rcases mem_starProjections_iff.mp he with ⟨hee, he_star⟩
  rw [mem_starProjections_iff]
  refine ⟨?_, ?_⟩
  · calc (star s * e * s) * (star s * e * s)
        = star s * e * ((s * star s) * e) * s := by simp only [mul_assoc]
      _ = star s * e * e * s := by rw [← he2]
      _ = star s * (e * e) * s := by simp only [mul_assoc]
      _ = star s * e * s := by rw [hee]
  · simp only [star_mul, star_star, he_star, mul_assoc]

/-- For partial isometries $s, t \in I^*(S)$, the single equation $s = s t t^*$ automatically
implies $t t^* s^* = s^*$ and $s t \in I^*(S)$. -/
theorem mul_mem_partialIsometries_of_mul_star_eq {S : Type u} [Semigroup S] [StarMul S] {s t : S}
    (hs : s ∈ partialIsometries S) (h1 : s = s * t * star t) : s * t ∈ partialIsometries S := by
  rw [mem_partialIsometries_iff] at hs ⊢
  calc (s * t) * star (s * t) * (s * t)
      = (s * t) * (star t * star s) * (s * t) := by rw [star_mul]
    _ = (s * t * star t) * (star s * s) * t := by simp only [mul_assoc]
    _ = s * (star s * s) * t := by rw [← h1]
    _ = (s * star s * s) * t := by simp only [mul_assoc]
    _ = s * t := by rw [hs]

/-- For partial isometries $s, t \in I^*(S)$, $s = s t t^*$ implies $t t^* s^* = s^*$. -/
theorem star_eq_of_mul_star_eq {S : Type u} [Semigroup S] [StarMul S] {s t : S}
    (h1 : s = s * t * star t) :
    t * star t * star s = star s := by
  calc t * star t * star s = star (star t) * star t * star s := by rw [star_star]
    _ = star (s * t * star t) := by simp only [star_mul, mul_assoc]
    _ = star s := by rw [← h1]

/-- Lawson's D-inverse constellation on the partial isometries $I^*(S)$ of an involuted semigroup
`S`, obtained directly from `tNormDInverseConstellation`. -/
@[no_expose] noncomputable def lawsonDInverseConstellation (S : Type u) [Semigroup S] [StarMul S] :
    DInverseConstellation (partialIsometries S) :=
  tNormDInverseConstellation starProjections_subset_idempotents
    isPreReducedIdempotentSet_starProjections starProjections_subset_partialIsometries
    partialIsometries_subset_eRegularSet isTNormal_starProjections_partialIsometries
    (fun s hs ↦ by rw [uniqueEInv_starProjections_eq_star hs]; exact star_mem_partialIsometries hs)
    (fun s t hs ht h1 _ ↦ by
      rw [uniqueEInv_starProjections_eq_star ht] at h1
      exact mul_mem_partialIsometries_of_mul_star_eq hs h1)

@[simp, grind =]
theorem lawsonDInverseConstellation_comp_iff {S : Type u} [Semigroup S] [StarMul S]
    (s t : partialIsometries S) :
    (lawsonDInverseConstellation S).Comp s t ↔ s.1 = s.1 * t.1 * star t.1 := by
  dsimp only [lawsonDInverseConstellation]
  rw [tNormDInverseConstellation_comp_iff, uniqueEInv_starProjections_eq_star s.2,
    uniqueEInv_starProjections_eq_star t.2]
  exact ⟨And.left, fun h1 ↦ ⟨h1, star_eq_of_mul_star_eq h1⟩⟩

@[simp, grind =]
theorem lawsonDInverseConstellation_mul {S : Type u} [Semigroup S] [StarMul S]
    {s t : partialIsometries S} (h : (lawsonDInverseConstellation S).Comp s t) :
    ((lawsonDInverseConstellation S).mul s t h).1 = s.1 * t.1 := by
  dsimp only [lawsonDInverseConstellation]
  exact tNormDInverseConstellation_mul _ _ _ _ _ _ _ h

@[simp, grind =]
theorem lawsonDInverseConstellation_dom {S : Type u} [Semigroup S] [StarMul S]
    (s : partialIsometries S) :
    ((lawsonDInverseConstellation S).dom s).1 = s.1 * star s.1 := by
  dsimp only [lawsonDInverseConstellation]
  rw [tNormDInverseConstellation_dom, uniqueEInv_starProjections_eq_star s.2]

@[simp, grind =]
theorem lawsonDInverseConstellation_inv {S : Type u} [Semigroup S] [StarMul S]
    (s : partialIsometries S) :
    ((lawsonDInverseConstellation S).inv s).1 = star s.1 := by
  dsimp only [lawsonDInverseConstellation]
  rw [tNormDInverseConstellation_inv, uniqueEInv_starProjections_eq_star s.2]

@[simp, grind =]
theorem lawsonDInverseConstellation_projections {S : Type u} [Semigroup S] [StarMul S] :
    (lawsonDInverseConstellation S).projections =
      {e : partialIsometries S | e.1 ∈ starProjections S} := by
  ext e
  simp only [Constellation.mem_projections_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun he ↦ ⟨e, Subtype.ext ?_⟩⟩
  · have hval : e.1 = s.1 * star s.1 := by
      rw [← hs, lawsonDInverseConstellation_dom]
    rw [hval]
    exact (isEInverseOf_star_of_mem_partialIsometries s.2).2.2.1
  · rw [lawsonDInverseConstellation_dom]
    rcases mem_starProjections_iff.mp he with ⟨hee, hstar⟩
    rw [hstar, hee]

/-- Lawson's ordered groupoid of partial isometries $I^*(S)$ of an involuted semigroup `S`,
obtained directly from `lawsonDInverseConstellation S` via
`DInverseConstellation.toOrderedGroupoid`. -/
noncomputable def lawsonOrderedGroupoid (S : Type u) [Semigroup S] [StarMul S] :
    OrderedGroupoid (partialIsometries S) :=
  (lawsonDInverseConstellation S).toOrderedGroupoid

@[simp, grind =]
theorem lawsonOrderedGroupoid_dom {S : Type u} [Semigroup S] [StarMul S]
    (s : partialIsometries S) :
    ((lawsonOrderedGroupoid S).dom s).1 = s.1 * star s.1 := by
  rw [lawsonOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_dom,
    lawsonDInverseConstellation_dom]

@[simp, grind =]
theorem lawsonOrderedGroupoid_ran {S : Type u} [Semigroup S] [StarMul S]
    (s : partialIsometries S) :
    ((lawsonOrderedGroupoid S).ran s).1 = star s.1 * s.1 := by
  rw [lawsonOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_ran,
    lawsonDInverseConstellation_dom, lawsonDInverseConstellation_inv, star_star]

@[simp, grind =]
theorem lawsonOrderedGroupoid_inv {S : Type u} [Semigroup S] [StarMul S]
    (s : partialIsometries S) :
    ((lawsonOrderedGroupoid S).inv s).1 = star s.1 := by
  rw [lawsonOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_inv,
    lawsonDInverseConstellation_inv]

@[simp, grind =]
theorem lawsonOrderedGroupoid_isIdentity_iff {S : Type u} [Semigroup S] [StarMul S]
    (e : partialIsometries S) :
    (lawsonOrderedGroupoid S).IsIdentity e ↔ e.1 ∈ starProjections S := by
  rw [lawsonOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_isIdentity_iff,
    lawsonDInverseConstellation_projections, Set.mem_ofPred_eq]

@[simp, grind =]
theorem lawsonOrderedGroupoid_comp_iff {S : Type u} [Semigroup S] [StarMul S]
    (s t : partialIsometries S) :
    (lawsonOrderedGroupoid S).Comp s t ↔ star s.1 * s.1 = t.1 * star t.1 := by
  rw [lawsonOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_comp_iff, Subtype.ext_iff,
    lawsonDInverseConstellation_dom, lawsonDInverseConstellation_dom,
    lawsonDInverseConstellation_inv, star_star]

@[simp, grind =]
theorem lawsonOrderedGroupoid_comp {S : Type u} [Semigroup S] [StarMul S]
    {s t : partialIsometries S} (h : (lawsonOrderedGroupoid S).Comp s t) :
    ((lawsonOrderedGroupoid S).comp s t h).1 = s.1 * t.1 := by
  have heq : star s.1 * s.1 = t.1 * star t.1 := (lawsonOrderedGroupoid_comp_iff s t).mp h
  have hc : (lawsonDInverseConstellation S).Comp s t := by
    rw [lawsonDInverseConstellation_comp_iff]
    calc s.1 = s.1 * star s.1 * s.1 := (mem_partialIsometries_iff.mp s.2).symm
      _ = s.1 * (star s.1 * s.1) := mul_assoc _ _ _
      _ = s.1 * (t.1 * star t.1) := by rw [heq]
      _ = s.1 * t.1 * star t.1 := (mul_assoc _ _ _).symm
  change ((lawsonDInverseConstellation S).toOrderedGroupoid.comp s t h).1 = _
  rw [(lawsonDInverseConstellation S).toOrderedGroupoid_comp_eq_mul h hc]
  exact lawsonDInverseConstellation_mul hc

/-- Order characterization on Lawson's ordered groupoid $I^*(S)$: $s \leq t$ if and only if
$s = (s s^*) t$ and $s s^* = (s s^*)(t t^*)$ (i.e. $D(s) \leq D(t)$ in $E^*(S)$). -/
theorem lawsonOrderedGroupoid_le_iff {S : Type u} [Semigroup S] [StarMul S]
    (s t : partialIsometries S) :
    (lawsonOrderedGroupoid S).le s t ↔
      s.1 = (s.1 * star s.1) * t.1 ∧ s.1 * star s.1 = (s.1 * star s.1) * (t.1 * star t.1) := by
  change (lawsonDInverseConstellation S).toOrderedGroupoid.le s t ↔ _
  rw [DInverseConstellation.toOrderedGroupoid_le_iff, Constellation.natLE_iff_mul?_dom]
  constructor
  · intro h
    have hc : (lawsonDInverseConstellation S).Comp ((lawsonDInverseConstellation S).dom s) t := by
      rw [Constellation.comp_iff_isSome, h]; rfl
    have hmul : ((lawsonDInverseConstellation S).mul
        ((lawsonDInverseConstellation S).dom s) t hc).1 = s.1 :=
      congrArg Subtype.val ((lawsonDInverseConstellation S).mul_eq_of_mul?_eq_some h hc)
    rw [lawsonDInverseConstellation_mul, lawsonDInverseConstellation_dom] at hmul
    have hcomp := (lawsonDInverseConstellation_comp_iff _ t).mp hc
    rw [lawsonDInverseConstellation_dom] at hcomp
    exact ⟨hmul.symm, hcomp.trans (mul_assoc _ _ _)⟩
  · rintro ⟨h1, h2⟩
    have hc : (lawsonDInverseConstellation S).Comp ((lawsonDInverseConstellation S).dom s) t := by
      rw [lawsonDInverseConstellation_comp_iff, lawsonDInverseConstellation_dom]
      exact h2.trans (mul_assoc _ _ _).symm
    rw [(lawsonDInverseConstellation S).mul?_eq_some hc]
    congr 1
    apply Subtype.ext
    rw [lawsonDInverseConstellation_mul, lawsonDInverseConstellation_dom]
    exact h1.symm

/-- Order on projections $E^*(S)$ in `lawsonOrderedGroupoid S`: for $e, f \in E^*(S)$,
$e \leq f \iff e = e f$ (equivalently $e = f e$). -/
theorem lawsonOrderedGroupoid_le_projections_iff {S : Type u} [Semigroup S] [StarMul S]
    {e f : partialIsometries S} (he : e.1 ∈ starProjections S) (hf : f.1 ∈ starProjections S) :
    (lawsonOrderedGroupoid S).le e f ↔ e.1 = e.1 * f.1 := by
  rcases mem_starProjections_iff.mp he with ⟨hee, he_star⟩
  rcases mem_starProjections_iff.mp hf with ⟨hff, hf_star⟩
  rw [lawsonOrderedGroupoid_le_iff]
  simp only [he_star, hf_star, hee, hff, and_self]

/-- Restriction formula in `lawsonOrderedGroupoid S`: for a projection $e \in E^*(S)$ with
$e \leq D(s)$, the restriction satisfies $(e \mid s) = e s$. -/
@[simp, grind =]
theorem lawsonOrderedGroupoid_restrict {S : Type u} [Semigroup S] [StarMul S]
    {e s : partialIsometries S} (he : (lawsonOrderedGroupoid S).IsIdentity e)
    (hle : (lawsonOrderedGroupoid S).le e ((lawsonOrderedGroupoid S).dom s)) :
    ((lawsonOrderedGroupoid S).restrict e s he hle).1 = e.1 * s.1 := by
  have he_proj : e.1 ∈ starProjections S := (lawsonOrderedGroupoid_isIdentity_iff e).mp he
  have hdom_proj : ((lawsonOrderedGroupoid S).dom s).1 ∈ starProjections S := by
    rw [lawsonOrderedGroupoid_dom]
    exact (isEInverseOf_star_of_mem_partialIsometries s.2).2.2.1
  have he_mul : e.1 = e.1 * (s.1 * star s.1) := by
    have h := (lawsonOrderedGroupoid_le_projections_iff he_proj hdom_proj).mp hle
    rwa [lawsonOrderedGroupoid_dom] at h
  have hc : (lawsonDInverseConstellation S).Comp e s := by
    rw [lawsonDInverseConstellation_comp_iff]
    exact he_mul.trans (mul_assoc _ _ _).symm
  have hres : (lawsonOrderedGroupoid S).restrict e s he hle =
      (lawsonDInverseConstellation S).mul e s hc :=
    ConstellationWithRange.toOrderedCatWithRestrictions_restrict_eq
      (lawsonDInverseConstellation S).toConstellationWithRange e s he hle hc
  rw [hres, lawsonDInverseConstellation_mul]

/-- Corestriction formula in `lawsonOrderedGroupoid S`: for a projection $e \in E^*(S)$ with
$e \leq R(s)$, the corestriction satisfies $(s \mid e) = s e$. -/
@[simp, grind =]
theorem lawsonOrderedGroupoid_corestrict {S : Type u} [Semigroup S] [StarMul S]
    {s e : partialIsometries S} (he : (lawsonOrderedGroupoid S).IsIdentity e)
    (hle : (lawsonOrderedGroupoid S).le e ((lawsonOrderedGroupoid S).ran s)) :
    ((lawsonOrderedGroupoid S).corestrict s e he hle).1 = s.1 * e.1 := by
  have he_star : star e.1 = e.1 :=
    (mem_starProjections_iff.mp ((lawsonOrderedGroupoid_isIdentity_iff e).mp he)).2
  rw [OrderedGroupoid.corestrict_def, lawsonOrderedGroupoid_inv, lawsonOrderedGroupoid_restrict,
    lawsonOrderedGroupoid_inv, star_mul, star_star, he_star]

end LawsonPartialIsometries

/-! ### 3. Non-Inverse Intended-Domain Benchmark for Lawson's $I^*(S)$ -/

section MatrixBenchmark

/-- Concrete non-inverse involuted semigroup witness on `Matrix (Fin 2) (Fin 2) ℤ` (with transpose
involution `star`):
- `Matrix (Fin 2) (Fin 2) ℤ` has non-commuting idempotents (so it is not an inverse semigroup);
- `E₁₁` is a star-projection (`∈ starProjections`), `E₁₂` is a partial isometry not in
  `starProjections`, and `2 • 1` is not in `partialIsometries` (strict inclusions
  $E^*(S) \subsetneq I^*(S) \subsetneq S$);
- `E₁₂` and `E₂₁` are composable in `lawsonOrderedGroupoid (Matrix (Fin 2) (Fin 2) ℤ)` with
  product `E₁₁`, while `E₁₂` is not composable with itself. -/
theorem matrix2_int_lawson_noninverse_benchmark :
    let M := Matrix (Fin 2) (Fin 2) ℤ
    let e11 : M := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let e12 : M := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let e21 : M := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let idem : M := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (e11 * e11 = e11 ∧ idem * idem = idem ∧ e11 * idem ≠ idem * e11) ∧
    (e11 ∈ starProjections M ∧ e12 ∈ partialIsometries M ∧ e12 ∉ starProjections M ∧
      (2 : M) ∉ partialIsometries M) ∧
    ∃ (p12 p21 : partialIsometries M) (h : (lawsonOrderedGroupoid M).Comp p12 p21),
      p12.1 = e12 ∧ p21.1 = e21 ∧
      ((lawsonOrderedGroupoid M).comp p12 p21 h).1 = e11 ∧
      ¬ (lawsonOrderedGroupoid M).Comp p12 p12 := by
  intro M e11 e12 e21 idem
  have he11_idem : e11 * e11 = e11 := by decide
  have hidem_idem : idem * idem = idem := by decide
  have hnoncomm : e11 * idem ≠ idem * e11 := by decide
  have he11_proj : e11 ∈ starProjections M := by
    rw [mem_starProjections_iff]
    exact ⟨he11_idem, by decide⟩
  have he12_star : star e12 = e21 := by decide
  have he21_star : star e21 = e12 := by decide
  have he12_e21 : e12 * e21 = e11 := by decide
  have he12_pi : e12 ∈ partialIsometries M := by
    rw [mem_partialIsometries_iff]
    decide
  have he21_pi : e21 ∈ partialIsometries M := by
    rw [← he12_star]
    exact star_mem_partialIsometries he12_pi
  have he12_not_proj : e12 ∉ starProjections M := by
    rw [mem_starProjections_iff]
    decide
  have htwo_not_pi : (2 : M) ∉ partialIsometries M := by
    rw [mem_partialIsometries_iff]
    decide
  let p12 : partialIsometries M := ⟨e12, he12_pi⟩
  let p21 : partialIsometries M := ⟨e21, he21_pi⟩
  have hcomp : (lawsonOrderedGroupoid M).Comp p12 p21 := by
    rw [lawsonOrderedGroupoid_comp_iff]
    change star e12 * e12 = e21 * star e21
    rw [he12_star, he21_star]
  have hnotcomp : ¬ (lawsonOrderedGroupoid M).Comp p12 p12 := by
    rw [lawsonOrderedGroupoid_comp_iff]
    change ¬ (star e12 * e12 = e12 * star e12)
    decide
  refine ⟨⟨he11_idem, hidem_idem, hnoncomm⟩,
    ⟨he11_proj, he12_pi, he12_not_proj, htwo_not_pi⟩,
    p12, p21, hcomp, rfl, rfl, ?_, hnotcomp⟩
  rw [lawsonOrderedGroupoid_comp]
  exact he12_e21

/-- Witness in `lawsonDInverseConstellation (Matrix (Fin 2) (Fin 2) ℤ)` (an explicit instance of
`tNormDInverseConstellation` with `E = starProjections M` and `T = partialIsometries M`): taking
`s = E₁₁` and `t = 1`, `s · t` exists in the constellation, `s * t ∈ T` has unique $E$-inverse
`uniqueEInv E t * uniqueEInv E s ∈ T`, yet `inv t · inv s` is not defined in the constellation, so
the law `(s · t)' = t' · s'` fails in general. -/
theorem tNorm_inv_mul_not_comp_matrix2 :
    let M := Matrix (Fin 2) (Fin 2) ℤ
    let E := starProjections M
    let T := partialIsometries M
    let 𝒬 := lawsonDInverseConstellation M
    ∃ s t : T,
      𝒬.Comp s t ∧
      s.1 * t.1 ∈ T ∧
      uniqueEInv E t.1 * uniqueEInv E s.1 ∈ T ∧
      IsEInverseOf E (s.1 * t.1) (uniqueEInv E t.1 * uniqueEInv E s.1) ∧
      ¬ 𝒬.Comp (𝒬.inv t) (𝒬.inv s) := by
  intro M E T 𝒬
  let e11 : M := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have he11_pi : e11 ∈ T := by
    rw [mem_partialIsometries_iff]
    decide
  have hone_pi : (1 : M) ∈ T := by
    rw [mem_partialIsometries_iff]
    decide
  let s : T := ⟨e11, he11_pi⟩
  let t : T := ⟨1, hone_pi⟩
  have hst : 𝒬.Comp s t := by
    rw [lawsonDInverseConstellation_comp_iff]
    change e11 = e11 * 1 * star (1 : M)
    decide
  have hinv_props :=
    tNormDInverseConstellation_isEInverseOf_mul (starProjections_subset_idempotents (S := M))
      (isPreReducedIdempotentSet_starProjections (S := M))
      (starProjections_subset_partialIsometries (S := M))
      (partialIsometries_subset_eRegularSet (S := M))
      (isTNormal_starProjections_partialIsometries (S := M))
      (fun u hu ↦ by
        rw [uniqueEInv_starProjections_eq_star hu]
        exact star_mem_partialIsometries hu)
      (fun u v hu hv h1 _ ↦ by
        rw [uniqueEInv_starProjections_eq_star hv] at h1
        exact mul_mem_partialIsometries_of_mul_star_eq hu h1)
      hst
  have hnotcomp : ¬ 𝒬.Comp (𝒬.inv t) (𝒬.inv s) := by
    rw [lawsonDInverseConstellation_comp_iff, lawsonDInverseConstellation_inv,
      lawsonDInverseConstellation_inv]
    change ¬ (star (1 : M) = star (1 : M) * star e11 * star (star e11))
    decide
  exact ⟨s, t, hst, hinv_props.1, hinv_props.2.1, hinv_props.2.2, hnotcomp⟩

end MatrixBenchmark

end Papers.arxiv_2403_17282
