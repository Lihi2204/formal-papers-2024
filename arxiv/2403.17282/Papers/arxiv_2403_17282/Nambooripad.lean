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
public import Papers.arxiv_2403_17282.OrderedGroupoidEquiv

/-!
# E-Regular Constellations and Nambooripad's Construction

Formalization of Section 5 (`\label{sec:construct}`, first part) of Gould and Stokes
(`arXiv:2403.17282`), constructing D-inverse constellations from $E$-regular subsets
$T \subseteq R_E(S)$ in a semigroup $S$ and recovering Nambooripad's ordered groupoid of a
regular semigroup, formalized under standard Lean axioms under left-to-right composition
(`x · y` means "first `x`, then `y`").

## Main declarations
- **$E$-regularity, $E$-inverses, $T$-normality, and reduced / pre-reduced idempotents**:
  `IsERegular`, `IsEInverseOf`, `eRegularSet`, `iePairs`, `nonempty_iePairs_of_nonempty`,
  `IsTNormal`, `IsReducedIdempotentSet`, `IsPreReducedIdempotentSet`,
  `forall_unique_isEInverseOf_iff_isPreReducedIdempotentSet`.
- **Theorem 5.1, counterexample, and repaired characterization**:
  `ieRawMul?`, `ieTruncMul?`, `IsIEProductClosed`, `isEInverseOf_mul_of_isTNormal`,
  `iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed`,
  `ieDInverseConstellation`, `exists_dInverseConstellation_ieTruncMul?_iff`,
  `isIEProductClosed_eRegularSet`, `ieRegularDInverseConstellation`,
  `exists_dInverseConstellation_ieTruncMul?_eRegularSet_iff`, and counterexample
  `iePairs_zmod4_not_closed_and_fails_const2` on `Multiplicative (ZMod 4)`.
- **Corollary 5.2 and Nambooripad's ordered groupoid**:
  `isTNormal_idempotents`, `isTNormal_idempotents_eRegularSet`, `regularElements`,
  `regularElements_eq_univ_iff_isRegular`, `regSemigroupDInverseConstellation`,
  `nambooripadOrderedGroupoid`, `regularInversePairsEquiv`, `nambooripadOrderedGroupoidOfPairs`,
  and explicit formulas for domain, range, composition, and order matching Nambooripad's definition.

## Source correspondence
`invconst_resub.tex`, Section 5 (`\label{sec:construct}`,
lines 530–595): Theorem 5.1 and Corollary 5.2 (Nambooripad's
construction).

## Formalization Notes
- **Theorem 5.1: missing product-closure hypothesis on $T$**:
  For $E \subseteq T \subseteq R_E(S)$, $T$-normality ensures that whenever
  $(s, s'), (t, t') \in I_E(T)$ satisfy $s = s t t'$ and $t t' s' = s'$, the product
  $t' s'$ is an $E$-inverse of $s t$, so $s t, t' s' \in R_E(S)$; however, it does not
  ensure $s t, t' s' \in T$ when $T \subsetneq R_E(S)$. On `Multiplicative (ZMod 4)` with
  $E = \{1\}$ and $T = \{1, \overline{1}, \overline{3}\}$, all hypotheses of Theorem 5.1 hold
  (and $T$ is closed under $E$-inverses), yet $(\overline{1}, \overline{3}) \cdot
  (\overline{1}, \overline{3}) = (\overline{2}, \overline{2}) \notin I_E(T)$ and the
  truncated partial product violates `(Const2)` (`iePairs_zmod4_not_closed_and_fails_const2`).
  Closure holds unconditionally for $T = R_E(S)$ (`isIEProductClosed_eRegularSet`), and adding
  `IsIEProductClosed E T` makes Theorem 5.1 an exact iff characterization for general $T$.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u v

/-! ### 1. $E$-Regularity, $E$-Inverses, $I_E(T)$, $T$-Normality, and Pre-Reduced Idempotents -/

section ERegularity
variable {S : Type u} [Semigroup S]

/-- An element `s : S` is $E$-regular with respect to `E : Set S` if there exists `t : S` such
that `s * t * s = s` with `s * t ∈ E` and `t * s ∈ E`. -/
def IsERegular (E : Set S) (s : S) : Prop :=
  ∃ t : S, s * t * s = s ∧ s * t ∈ E ∧ t * s ∈ E

lemma isERegular_def (E : Set S) (s : S) :
    IsERegular E s = (∃ t : S, s * t * s = s ∧ s * t ∈ E ∧ t * s ∈ E) := rfl

@[simp, grind =]
theorem isERegular_iff {E : Set S} {s : S} :
    IsERegular E s ↔ ∃ t : S, s * t * s = s ∧ s * t ∈ E ∧ t * s ∈ E := Iff.rfl

/-- Element `u : S` is an $E$-inverse of `s : S` if `s` and `u` are mutual semigroup inverses with
`s * u ∈ E` and `u * s ∈ E`. -/
def IsEInverseOf (E : Set S) (s u : S) : Prop :=
  s * u * s = s ∧ u * s * u = u ∧ s * u ∈ E ∧ u * s ∈ E

lemma isEInverseOf_def (E : Set S) (s u : S) :
    IsEInverseOf E s u = (s * u * s = s ∧ u * s * u = u ∧ s * u ∈ E ∧ u * s ∈ E) := rfl

@[simp, grind =]
theorem isEInverseOf_iff {E : Set S} {s u : S} :
    IsEInverseOf E s u ↔ s * u * s = s ∧ u * s * u = u ∧ s * u ∈ E ∧ u * s ∈ E := Iff.rfl

/-- Symmetry of the $E$-inverse relation. -/
@[symm]
theorem IsEInverseOf.symm {E : Set S} {s u : S} (h : IsEInverseOf E s u) :
    IsEInverseOf E u s :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem isEInverseOf_comm {E : Set S} {s u : S} :
    IsEInverseOf E s u ↔ IsEInverseOf E u s :=
  ⟨IsEInverseOf.symm, IsEInverseOf.symm⟩

/-- An element `s` is $E$-regular if and only if it admits an $E$-inverse `u` (passing from a
weak witness `t` to `u = t * s * t`). -/
theorem isERegular_iff_exists_isEInverseOf {E : Set S} {s : S} :
    IsERegular E s ↔ ∃ u : S, IsEInverseOf E s u := by
  refine ⟨fun ⟨t, hsts, hstE, htsE⟩ ↦ ⟨t * s * t, ?_, ?_, ?_, ?_⟩,
    fun ⟨u, hsus, _, hsuE, husE⟩ ↦ ⟨u, hsus, hsuE, husE⟩⟩
  · calc s * (t * s * t) * s = (s * t * s) * (t * s) := by simp only [mul_assoc]
      _ = s * (t * s) := by rw [hsts]
      _ = s * t * s := (mul_assoc s t s).symm
      _ = s := hsts
  · calc (t * s * t) * s * (t * s * t) = t * (s * t * s) * (t * s * t) := by
          simp only [mul_assoc]
      _ = t * s * (t * s * t) := by rw [hsts]
      _ = t * (s * t * s) * t := by simp only [mul_assoc]
      _ = t * s * t := by rw [hsts]
  · have h1 : s * (t * s * t) = s * t := by
      calc s * (t * s * t) = (s * t * s) * t := by simp only [mul_assoc]
        _ = s * t := by rw [hsts]
    rwa [h1]
  · have h2 : (t * s * t) * s = t * s := by
      calc (t * s * t) * s = t * (s * t * s) := by simp only [mul_assoc]
        _ = t * s := by rw [hsts]
    rwa [h2]

/-- Every idempotent `e ∈ E ⊆ E(S)` is an $E$-inverse of itself. -/
theorem isEInverseOf_self_of_mem {E : Set S} (hE : E ⊆ InverseSemigroup.idempotents S) {e : S}
    (he : e ∈ E) : IsEInverseOf E e e := by
  have hee : e * e = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
  refine ⟨by rw [hee, hee], by rw [hee, hee], by rw [hee]; exact he, by rw [hee]; exact he⟩

/-- Every idempotent `e ∈ E ⊆ E(S)` is $E$-regular. -/
theorem isERegular_of_mem {E : Set S} (hE : E ⊆ InverseSemigroup.idempotents S) {e : S}
    (he : e ∈ E) : IsERegular E e :=
  isERegular_iff_exists_isEInverseOf.mpr ⟨e, isEInverseOf_self_of_mem hE he⟩

/-- The set $R_E(S)$ of $E$-regular elements of `S`. -/
def eRegularSet (E : Set S) : Set S := {s : S | IsERegular E s}

lemma eRegularSet_def (E : Set S) : eRegularSet E = {s : S | IsERegular E s} := rfl

@[simp, grind =]
theorem mem_eRegularSet_iff {E : Set S} {s : S} : s ∈ eRegularSet E ↔ IsERegular E s := Iff.rfl

/-- An element belongs to $R_E(S)$ if and only if it has an $E$-inverse. -/
theorem mem_eRegularSet_iff_exists_isEInverseOf {E : Set S} {s : S} :
    s ∈ eRegularSet E ↔ ∃ u : S, IsEInverseOf E s u :=
  isERegular_iff_exists_isEInverseOf

/-- The set $I_E(T) = \{(s, s') \mid s, s' \in T,\ s' \text{ is an } E\text{-inverse of } s\}$. -/
def iePairs (E T : Set S) : Set (S × S) :=
  {p : S × S | p.1 ∈ T ∧ p.2 ∈ T ∧ IsEInverseOf E p.1 p.2}

lemma iePairs_def (E T : Set S) :
    iePairs E T = {p : S × S | p.1 ∈ T ∧ p.2 ∈ T ∧ IsEInverseOf E p.1 p.2} := rfl

@[simp, grind =]
theorem mem_iePairs_iff {E T : Set S} {p : S × S} :
    p ∈ iePairs E T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ IsEInverseOf E p.1 p.2 := Iff.rfl

/-- When $E \subseteq E(S)$ is nonempty and $E \subseteq T$, the pair set $I_E(T)$ is
nonempty. -/
theorem nonempty_iePairs_of_nonempty {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hE_ne : E.Nonempty) (hET : E ⊆ T) : Nonempty (iePairs E T) :=
  let ⟨e, he⟩ := hE_ne
  ⟨⟨(e, e), hET he, hET he, isEInverseOf_self_of_mem hE he⟩⟩

/-- $E$ is $T$-normal if for all $e \in E$, $s, s' \in T$ with $s'$ an $E$-inverse of $s$,
$e = e(s s')$ and $e = (s s') e$ imply $s' e s \in E$. -/
def IsTNormal (E T : Set S) : Prop :=
  ∀ ⦃e s s' : S⦄, e ∈ E → s ∈ T → s' ∈ T → IsEInverseOf E s s' →
    e = e * (s * s') → e = (s * s') * e → s' * e * s ∈ E

lemma isTNormal_def (E T : Set S) :
    IsTNormal E T =
      (∀ ⦃e s s' : S⦄, e ∈ E → s ∈ T → s' ∈ T → IsEInverseOf E s s' →
        e = e * (s * s') → e = (s * s') * e → s' * e * s ∈ E) := rfl

@[simp, grind =]
theorem isTNormal_iff {E T : Set S} :
    IsTNormal E T ↔
      ∀ ⦃e s s' : S⦄, e ∈ E → s ∈ T → s' ∈ T → IsEInverseOf E s s' →
        e = e * (s * s') → e = (s * s') * e → s' * e * s ∈ E := Iff.rfl

/-- A set of idempotents $E \subseteq E(S)$ is reduced if $ef = f \iff fe = f$ for all
$e, f \in E$. -/
def IsReducedIdempotentSet (E : Set S) : Prop :=
  ∀ ⦃e f : S⦄, e ∈ E → f ∈ E → (e * f = f ↔ f * e = f)

lemma isReducedIdempotentSet_def (E : Set S) :
    IsReducedIdempotentSet E = (∀ ⦃e f : S⦄, e ∈ E → f ∈ E → (e * f = f ↔ f * e = f)) := rfl

@[simp, grind =]
theorem isReducedIdempotentSet_iff {E : Set S} :
    IsReducedIdempotentSet E ↔ ∀ ⦃e f : S⦄, e ∈ E → f ∈ E → (e * f = f ↔ f * e = f) := Iff.rfl

/-- A set of idempotents $E \subseteq E(S)$ is pre-reduced if for all $e, f \in E$, both
($ef = f \land fe = e$) and ($ef = e \land fe = f$) imply $e = f$. -/
def IsPreReducedIdempotentSet (E : Set S) : Prop :=
  ∀ ⦃e f : S⦄, e ∈ E → f ∈ E → (e * f = f ∧ f * e = e → e = f) ∧ (e * f = e ∧ f * e = f → e = f)

lemma isPreReducedIdempotentSet_def (E : Set S) :
    IsPreReducedIdempotentSet E =
      (∀ ⦃e f : S⦄, e ∈ E → f ∈ E →
        (e * f = f ∧ f * e = e → e = f) ∧ (e * f = e ∧ f * e = f → e = f)) := rfl

@[simp, grind =]
theorem isPreReducedIdempotentSet_iff {E : Set S} :
    IsPreReducedIdempotentSet E ↔
      ∀ ⦃e f : S⦄, e ∈ E → f ∈ E →
        (e * f = f ∧ f * e = e → e = f) ∧ (e * f = e ∧ f * e = f → e = f) := Iff.rfl

/-- Every reduced set of idempotents is pre-reduced. -/
theorem IsReducedIdempotentSet.isPreReducedIdempotentSet {E : Set S}
    (hRed : IsReducedIdempotentSet E) : IsPreReducedIdempotentSet E := by
  intro e f he hf
  refine ⟨fun ⟨hef, hfe⟩ ↦ ?_, fun ⟨hef, hfe⟩ ↦ ?_⟩
  · have hfe_f : f * e = f := (hRed he hf).mp hef
    exact hfe.symm.trans hfe_f
  · exact hef.symm.trans ((hRed he hf).mpr hfe)

/-- Stokes' uniqueness characterization: for $E \subseteq E(S)$, $E$-inverses are unique whenever
they exist if and only if $E$ is pre-reduced. -/
theorem forall_unique_isEInverseOf_iff_isPreReducedIdempotentSet {E : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) :
    (∀ s u₁ u₂ : S, IsEInverseOf E s u₁ → IsEInverseOf E s u₂ → u₁ = u₂) ↔
      IsPreReducedIdempotentSet E := by
  refine ⟨fun huniq e f he hf ↦ ⟨fun ⟨hef, hfe⟩ ↦ ?_, fun ⟨hef, hfe⟩ ↦ ?_⟩,
    fun hPre s u₁ u₂ h₁ h₂ ↦ ?_⟩
  · have h_ef : IsEInverseOf E e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc e * f * e = f * e := by rw [hef]
          _ = e := hfe
      · calc f * e * f = e * f := by rw [hfe]
          _ = f := hef
      · rwa [hef]
      · rwa [hfe]
    exact huniq e e f (isEInverseOf_self_of_mem hE he) h_ef
  · have h_ef : IsEInverseOf E e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc e * f * e = e * e := by rw [hef]
          _ = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
      · calc f * e * f = f * f := by rw [hfe]
          _ = f := InverseSemigroup.mem_idempotents_iff.mp (hE hf)
      · rwa [hef]
      · rwa [hfe]
    exact huniq e e f (isEInverseOf_self_of_mem hE he) h_ef
  · have hsu₁ : s * u₁ ∈ E := h₁.2.2.1
    have hsu₂ : s * u₂ ∈ E := h₂.2.2.1
    have hu₁s : u₁ * s ∈ E := h₁.2.2.2
    have hu₂s : u₂ * s ∈ E := h₂.2.2.2
    have hl₁ : (s * u₁) * (s * u₂) = s * u₂ := by
      calc (s * u₁) * (s * u₂) = (s * u₁ * s) * u₂ := by simp only [mul_assoc]
        _ = s * u₂ := by rw [h₁.1]
    have hl₂ : (s * u₂) * (s * u₁) = s * u₁ := by
      calc (s * u₂) * (s * u₁) = (s * u₂ * s) * u₁ := by simp only [mul_assoc]
        _ = s * u₁ := by rw [h₂.1]
    have hsu_eq : s * u₁ = s * u₂ := (hPre hsu₁ hsu₂).1 ⟨hl₁, hl₂⟩
    have hr₁ : (u₁ * s) * (u₂ * s) = u₁ * s := by
      calc (u₁ * s) * (u₂ * s) = u₁ * (s * u₂ * s) := by simp only [mul_assoc]
        _ = u₁ * s := by rw [h₂.1]
    have hr₂ : (u₂ * s) * (u₁ * s) = u₂ * s := by
      calc (u₂ * s) * (u₁ * s) = u₂ * (s * u₁ * s) := by simp only [mul_assoc]
        _ = u₂ * s := by rw [h₁.1]
    have hus_eq : u₁ * s = u₂ * s := (hPre hu₁s hu₂s).2 ⟨hr₁, hr₂⟩
    calc u₁ = u₁ * (s * u₁) := by rw [← mul_assoc, h₁.2.1]
      _ = u₁ * (s * u₂) := by rw [hsu_eq]
      _ = (u₁ * s) * u₂ := (mul_assoc u₁ s u₂).symm
      _ = (u₂ * s) * u₂ := by rw [hus_eq]
      _ = u₂ := h₂.2.1

end ERegularity

/-! ### 2. Partial Products on $I_E(T)$, Theorem 5.1, and Repaired General-$T$ Characterization -/

section IETConstellation
variable {S : Type u} [Semigroup S]

/-- Untruncated partial binary operation on `S × S`: `(s, s') · (t, t') = (s * t, t' * s')` when
`s = s * t * t'` and `t * t' * s' = s'`, and `none` otherwise. -/
noncomputable def ieRawMul? (p q : S × S) : Option (S × S) := by
  classical
  exact if p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 then some (p.1 * q.1, q.2 * p.2)
    else none

lemma ieRawMul?_def (p q : S × S) :
    ieRawMul? p q = by
      classical
      exact if p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 then some (p.1 * q.1, q.2 * p.2)
        else none := rfl

@[simp, grind =]
theorem ieRawMul?_isSome_iff {p q : S × S} :
    (ieRawMul? p q).isSome ↔ p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 := by
  classical
  change (if p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 then some (p.1 * q.1, q.2 * p.2)
    else none).isSome = true ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem ieRawMul?_eq_some_iff {p q r : S × S} :
    ieRawMul? p q = some r ↔
      p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 ∧ r = (p.1 * q.1, q.2 * p.2) := by
  classical
  change (if p.1 = p.1 * q.1 * q.2 ∧ q.1 * q.2 * p.2 = p.2 then some (p.1 * q.1, q.2 * p.2)
    else none) = some r ↔ _
  split_ifs with h
  · exact ⟨fun hr ↦ ⟨h.1, h.2, (Option.some.inj hr).symm⟩,
      fun ⟨_, _, hr⟩ ↦ congrArg some hr.symm⟩
  · exact ⟨fun hr ↦ by simp at hr, fun ⟨h1, h2, _⟩ ↦ False.elim (h ⟨h1, h2⟩)⟩

/-- Truncated partial binary operation on the subtype `iePairs E T` returning `(s * t, t' * s')`
when the composability conditions hold AND `(s * t, t' * s') ∈ iePairs E T`. -/
noncomputable def ieTruncMul? (E T : Set S) (p q : iePairs E T) : Option (iePairs E T) := by
  classical
  exact if h : p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 ∧
      (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T
    then some ⟨(p.1.1 * q.1.1, q.1.2 * p.1.2), h.2.2⟩ else none

lemma ieTruncMul?_def (E T : Set S) (p q : iePairs E T) :
    ieTruncMul? E T p q = by
      classical
      exact if h : p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 ∧
          (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T
        then some ⟨(p.1.1 * q.1.1, q.1.2 * p.1.2), h.2.2⟩ else none := rfl

@[simp, grind =]
theorem ieTruncMul?_isSome_iff {E T : Set S} {p q : iePairs E T} :
    (ieTruncMul? E T p q).isSome ↔
      p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 ∧
        (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T := by
  classical
  rw [ieTruncMul?_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem ieTruncMul?_eq_some_iff {E T : Set S} {p q r : iePairs E T} :
    ieTruncMul? E T p q = some r ↔
      p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 ∧
        r.1 = (p.1.1 * q.1.1, q.1.2 * p.1.2) := by
  classical
  rw [ieTruncMul?_def]
  split_ifs with h
  · constructor
    · intro hr
      have hv := congrArg Subtype.val (Option.some.inj hr)
      exact ⟨h.1, h.2.1, hv.symm⟩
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

/-- Closure of `T` under composable products from `iePairs E T`: whenever `(s, s'), (t, t') ∈
I_E(T)` satisfy `s = s * t * t'` and `t * t' * s' = s'`, both `s * t ∈ T` and `t' * s' ∈ T`. -/
def IsIEProductClosed (E T : Set S) : Prop :=
  ∀ ⦃s s' t t' : S⦄, (s, s') ∈ iePairs E T → (t, t') ∈ iePairs E T →
    s = s * t * t' → t * t' * s' = s' → s * t ∈ T ∧ t' * s' ∈ T

lemma isIEProductClosed_def (E T : Set S) :
    IsIEProductClosed E T =
      (∀ ⦃s s' t t' : S⦄, (s, s') ∈ iePairs E T → (t, t') ∈ iePairs E T →
        s = s * t * t' → t * t' * s' = s' → s * t ∈ T ∧ t' * s' ∈ T) := rfl

@[simp, grind =]
theorem isIEProductClosed_iff {E T : Set S} :
    IsIEProductClosed E T ↔
      ∀ ⦃s s' t t' : S⦄, (s, s') ∈ iePairs E T → (t, t') ∈ iePairs E T →
        s = s * t * t' → t * t' * s' = s' → s * t ∈ T ∧ t' * s' ∈ T := Iff.rfl

/-- Under $T$-normality of $E$, composable pairs `(s, s')` and `(t, t')` in `iePairs E T` have
product `s * t` with $E$-inverse `t' * s'`. -/
theorem isEInverseOf_mul_of_isTNormal {E T : Set S} (hNorm : IsTNormal E T)
    {s s' t t' : S} (hp : (s, s') ∈ iePairs E T) (hq : (t, t') ∈ iePairs E T)
    (h1 : s = s * t * t') (h2 : t * t' * s' = s') :
    IsEInverseOf E (s * t) (t' * s') := by
  rcases hp with ⟨_, _, hss'⟩
  rcases hq with ⟨htT, ht'T, htt'⟩
  have hm1 : (s * t) * (t' * s') * (s * t) = s * t := by
    calc (s * t) * (t' * s') * (s * t)
        = (s * t * t') * (s' * s) * t := by simp only [mul_assoc]
      _ = s * (s' * s) * t := by rw [← h1]
      _ = (s * s' * s) * t := by simp only [mul_assoc]
      _ = s * t := by rw [hss'.1]
  have hm2 : (t' * s') * (s * t) * (t' * s') = t' * s' := by
    calc (t' * s') * (s * t) * (t' * s')
        = t' * (s' * s) * (t * t' * s') := by simp only [mul_assoc]
      _ = t' * (s' * s) * s' := by rw [h2]
      _ = t' * (s' * s * s') := by simp only [mul_assoc]
      _ = t' * s' := by rw [hss'.2.1]
  have hm3 : (s * t) * (t' * s') ∈ E := by
    have heq : (s * t) * (t' * s') = s * s' := by
      calc (s * t) * (t' * s') = (s * t * t') * s' := by simp only [mul_assoc]
        _ = s * s' := by rw [← h1]
    rw [heq]
    exact hss'.2.2.1
  have hnorm_e1 : s' * s = (s' * s) * (t * t') := by
    calc s' * s = s' * (s * t * t') := by rw [← h1]
      _ = (s' * s) * (t * t') := by simp only [mul_assoc]
  have hnorm_e2 : s' * s = (t * t') * (s' * s) := by
    calc s' * s = (t * t' * s') * s := by rw [h2]
      _ = (t * t') * (s' * s) := by simp only [mul_assoc]
  have hm4 : (t' * s') * (s * t) ∈ E := by
    simpa only [mul_assoc] using hNorm hss'.2.2.2 htT ht'T htt' hnorm_e1 hnorm_e2
  exact ⟨hm1, hm2, hm3, hm4⟩

/-- Characterization of closure of `iePairs E T` under `ieRawMul?` in terms of `IsTNormal E T`
and `IsIEProductClosed E T`. -/
theorem iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T) :
    (∀ p ∈ iePairs E T, ∀ q ∈ iePairs E T, ∀ r, ieRawMul? p q = some r → r ∈ iePairs E T) ↔
      IsTNormal E T ∧ IsIEProductClosed E T := by
  refine ⟨fun hcl ↦ ⟨?_, ?_⟩, fun ⟨hNorm, hClosed⟩ p hp q hq r hr ↦ ?_⟩
  · intro e s s' he hs hs' hss' he1 he2
    have hpe : (e, e) ∈ iePairs E T := ⟨hET he, hET he, isEInverseOf_self_of_mem hE he⟩
    have hps : (s, s') ∈ iePairs E T := ⟨hs, hs', hss'⟩
    have h1 : (e, e).1 = (e, e).1 * (s, s').1 * (s, s').2 :=
      he1.trans (mul_assoc e s s').symm
    have h2 : (s, s').1 * (s, s').2 * (e, e).2 = (e, e).2 := he2.symm
    have hmul : ieRawMul? (e, e) (s, s') = some (e * s, s' * e) :=
      ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩
    have hres := hcl (e, e) hpe (s, s') hps (e * s, s' * e) hmul
    have h_inE : (s' * e) * (e * s) ∈ E := hres.2.2.2.2.2
    have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
    have h_eq : (s' * e) * (e * s) = s' * e * s := by
      calc (s' * e) * (e * s) = s' * (e * e) * s := by simp only [mul_assoc]
        _ = s' * e * s := by rw [he_idem]
    rwa [h_eq] at h_inE
  · intro s s' t t' hp hq h1 h2
    have hmul : ieRawMul? (s, s') (t, t') = some (s * t, t' * s') :=
      ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩
    have hres := hcl (s, s') hp (t, t') hq (s * t, t' * s') hmul
    exact ⟨hres.1, hres.2.1⟩
  · obtain ⟨h1, h2, rfl⟩ := ieRawMul?_eq_some_iff.mp hr
    obtain ⟨hstT, ht's'T⟩ := hClosed hp hq h1 h2
    exact ⟨hstT, ht's'T, isEInverseOf_mul_of_isTNormal hNorm hp hq h1 h2⟩

private lemma ie_mul?_assoc_of_right {E T : Set S}
    {x y z w : iePairs E T}
    (hclosed : ∀ p q : iePairs E T,
      p.1.1 = p.1.1 * q.1.1 * q.1.2 → q.1.1 * q.1.2 * p.1.2 = p.1.2 →
        (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T)
    (hw : ((ieTruncMul? E T y z).bind (ieTruncMul? E T x ·)) = some w) :
    ((ieTruncMul? E T x y).bind (ieTruncMul? E T · z)) = some w := by
  rcases hyz_opt : ieTruncMul? E T y z with _ | yz
  · simp [hyz_opt] at hw
  · rw [hyz_opt, Option.bind_some] at hw
    obtain ⟨hyz1, hyz2, hyz_val⟩ := ieTruncMul?_eq_some_iff.mp hyz_opt
    obtain ⟨hx_yz1, hx_yz2, hx_yz_val⟩ := ieTruncMul?_eq_some_iff.mp hw
    have hx_yz1' : x.1.1 = x.1.1 * (y.1.1 * z.1.1) * (z.1.2 * y.1.2) := by
      simpa only [hyz_val] using hx_yz1
    have hx_yz2' : (y.1.1 * z.1.1) * (z.1.2 * y.1.2) * x.1.2 = x.1.2 := by
      simpa only [hyz_val] using hx_yz2
    have hxy1 : x.1.1 = x.1.1 * y.1.1 * y.1.2 := by
      calc x.1.1 = x.1.1 * (y.1.1 * z.1.1) * (z.1.2 * y.1.2) := hx_yz1'
        _ = (x.1.1 * y.1.1) * (z.1.1 * z.1.2) * y.1.2 := by simp only [mul_assoc]
        _ = x.1.1 * ((y.1.1 * z.1.1 * z.1.2) * y.1.2) := by simp only [mul_assoc]
        _ = x.1.1 * (y.1.1 * y.1.2) := by rw [← hyz1]
        _ = x.1.1 * y.1.1 * y.1.2 := (mul_assoc _ _ _).symm
    have hxy2 : y.1.1 * y.1.2 * x.1.2 = x.1.2 := by
      calc y.1.1 * y.1.2 * x.1.2
          = y.1.1 * (z.1.1 * z.1.2 * y.1.2) * x.1.2 := by rw [hyz2]
        _ = (y.1.1 * z.1.1) * (z.1.2 * y.1.2) * x.1.2 := by simp only [mul_assoc]
        _ = x.1.2 := hx_yz2'
    have hxy_mem : (x.1.1 * y.1.1, y.1.2 * x.1.2) ∈ iePairs E T := hclosed x y hxy1 hxy2
    let xy : iePairs E T := ⟨(x.1.1 * y.1.1, y.1.2 * x.1.2), hxy_mem⟩
    have hxy_opt : ieTruncMul? E T x y = some xy :=
      ieTruncMul?_eq_some_iff.mpr ⟨hxy1, hxy2, rfl⟩
    have hxy_z1 : xy.1.1 = xy.1.1 * z.1.1 * z.1.2 := by
      dsimp [xy]
      calc x.1.1 * y.1.1 = x.1.1 * (y.1.1 * z.1.1 * z.1.2) := by rw [← hyz1]
        _ = (x.1.1 * y.1.1) * z.1.1 * z.1.2 := by simp only [mul_assoc]
    have hxy_z2 : z.1.1 * z.1.2 * xy.1.2 = xy.1.2 := by
      dsimp [xy]
      calc z.1.1 * z.1.2 * (y.1.2 * x.1.2) = (z.1.1 * z.1.2 * y.1.2) * x.1.2 := by
            simp only [mul_assoc]
        _ = y.1.2 * x.1.2 := by rw [hyz2]
    have hxy_z_opt : ieTruncMul? E T xy z = some w := by
      refine ieTruncMul?_eq_some_iff.mpr ⟨hxy_z1, hxy_z2, ?_⟩
      rw [hx_yz_val, hyz_val]
      simp only [xy, mul_assoc]
    rw [hxy_opt, Option.bind_some, hxy_z_opt]

private lemma ie_comp_assoc {E T : Set S}
    {x y z : iePairs E T}
    (hclosed : ∀ p q : iePairs E T,
      p.1.1 = p.1.1 * q.1.1 * q.1.2 → q.1.1 * q.1.2 * p.1.2 = p.1.2 →
        (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T)
    (hxy : (ieTruncMul? E T x y).isSome) (hyz : (ieTruncMul? E T y z).isSome) :
    ((ieTruncMul? E T y z).bind (ieTruncMul? E T x ·)).isSome := by
  obtain ⟨hxy1, hxy2, _⟩ := ieTruncMul?_isSome_iff.mp hxy
  obtain ⟨hyz1, hyz2, hyz_mem⟩ := ieTruncMul?_isSome_iff.mp hyz
  let yz : iePairs E T := ⟨(y.1.1 * z.1.1, z.1.2 * y.1.2), hyz_mem⟩
  have hyz_opt : ieTruncMul? E T y z = some yz :=
    ieTruncMul?_eq_some_iff.mpr ⟨hyz1, hyz2, rfl⟩
  rw [hyz_opt, Option.bind_some]
  have hx_yz1 : x.1.1 = x.1.1 * yz.1.1 * yz.1.2 := by
    dsimp [yz]
    calc x.1.1 = x.1.1 * y.1.1 * y.1.2 := hxy1
      _ = x.1.1 * (y.1.1 * y.1.2) := mul_assoc _ _ _
      _ = x.1.1 * ((y.1.1 * z.1.1 * z.1.2) * y.1.2) := by rw [← hyz1]
      _ = x.1.1 * (y.1.1 * z.1.1) * (z.1.2 * y.1.2) := by simp only [mul_assoc]
  have hx_yz2 : yz.1.1 * yz.1.2 * x.1.2 = x.1.2 := by
    dsimp [yz]
    calc (y.1.1 * z.1.1) * (z.1.2 * y.1.2) * x.1.2
        = y.1.1 * (z.1.1 * z.1.2 * y.1.2) * x.1.2 := by simp only [mul_assoc]
      _ = y.1.1 * y.1.2 * x.1.2 := by rw [hyz2]
      _ = x.1.2 := hxy2
  exact ieTruncMul?_isSome_iff.mpr ⟨hx_yz1, hx_yz2, hclosed x yz hx_yz1 hx_yz2⟩

private lemma ie_isRightIdentity_diag {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hET : E ⊆ T) {e : S} (he : e ∈ E) :
    IsRightIdentity (ieTruncMul? E T)
      ⟨(e, e), hET he, hET he, isEInverseOf_self_of_mem hE he⟩ := by
  intro a ha
  obtain ⟨ha1, ha2, _⟩ := ieTruncMul?_isSome_iff.mp ha
  have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
  have hae1 : a.1.1 = a.1.1 * e := by
    calc a.1.1 = a.1.1 * e * e := ha1
      _ = a.1.1 * (e * e) := mul_assoc _ _ _
      _ = a.1.1 * e := by rw [he_idem]
  have hae2 : e * a.1.2 = a.1.2 := by
    calc e * a.1.2 = (e * e) * a.1.2 := by rw [he_idem]
      _ = e * e * a.1.2 := rfl
      _ = a.1.2 := ha2
  exact ieTruncMul?_eq_some_iff.mpr ⟨ha1, ha2, by simp [← hae1, hae2]⟩

private lemma ie_mul_diag_self {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hET : E ⊆ T) (x : iePairs E T) :
    ieTruncMul? E T
      ⟨(x.1.1 * x.1.2, x.1.1 * x.1.2), hET x.2.2.2.2.2.1, hET x.2.2.2.2.2.1,
        isEInverseOf_self_of_mem hE x.2.2.2.2.2.1⟩ x = some x := by
  refine ieTruncMul?_eq_some_iff.mpr ⟨?_, ?_, ?_⟩
  · calc x.1.1 * x.1.2 = (x.1.1 * x.1.2 * x.1.1) * x.1.2 := by rw [x.2.2.2.1]
      _ = (x.1.1 * x.1.2) * x.1.1 * x.1.2 := rfl
  · calc x.1.1 * x.1.2 * (x.1.1 * x.1.2) = x.1.1 * (x.1.2 * x.1.1 * x.1.2) := by
          simp only [mul_assoc]
      _ = x.1.1 * x.1.2 := by rw [x.2.2.2.2.1]
  · simp only [Prod.ext_iff, x.2.2.2.1]
    refine ⟨trivial, ?_⟩
    calc x.1.2 = x.1.2 * x.1.1 * x.1.2 := x.2.2.2.2.1.symm
      _ = x.1.2 * (x.1.1 * x.1.2) := mul_assoc _ _ _

private lemma ie_existsUnique_dom {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hET : E ⊆ T) (x : iePairs E T) :
    ∃! d : iePairs E T, IsRightIdentity (ieTruncMul? E T) d ∧ ieTruncMul? E T d x = some x := by
  have hxx' : x.1.1 * x.1.2 ∈ E := x.2.2.2.2.2.1
  let dx : iePairs E T :=
    ⟨(x.1.1 * x.1.2, x.1.1 * x.1.2), hET hxx', hET hxx', isEInverseOf_self_of_mem hE hxx'⟩
  refine ⟨dx, ⟨ie_isRightIdentity_diag hE hET hxx', ie_mul_diag_self hE hET x⟩,
    fun d ⟨hd_ri, hdx⟩ ↦ Subtype.ext ?_⟩
  have hd_inv_mem : (d.1.2, d.1.1) ∈ iePairs E T := ⟨d.2.2.1, d.2.1, d.2.2.2.symm⟩
  let d_inv : iePairs E T := ⟨(d.1.2, d.1.1), hd_inv_mem⟩
  let d_ran : iePairs E T :=
    ⟨(d.1.2 * d.1.1, d.1.2 * d.1.1),
      hET d.2.2.2.2.2.2, hET d.2.2.2.2.2.2, isEInverseOf_self_of_mem hE d.2.2.2.2.2.2⟩
  have hmul_inv : ieTruncMul? E T d_inv d = some d_ran :=
    ieTruncMul?_eq_some_iff.mpr ⟨d.2.2.2.2.1.symm, d.2.2.2.1, rfl⟩
  have hri_val : ieTruncMul? E T d_inv d = some d_inv := hd_ri d_inv (by simp [hmul_inv])
  have hd_inv_eq : d_inv.1 = d_ran.1 :=
    congrArg Subtype.val (Option.some.inj (hri_val.symm.trans hmul_inv))
  have hd_eq : d.1.1 = d.1.2 :=
    (congrArg Prod.snd hd_inv_eq).trans (congrArg Prod.fst hd_inv_eq).symm
  have hdE : d.1.1 ∈ E := by
    have h : d.1.2 = d.1.2 * d.1.1 := congrArg Prod.fst hd_inv_eq
    have h_inE : d.1.2 * d.1.1 ∈ E := d.2.2.2.2.2.2
    rw [← h, ← hd_eq] at h_inE
    exact h_inE
  obtain ⟨hd1, _, hx_val⟩ := ieTruncMul?_eq_some_iff.mp hdx
  have hx1 : x.1.1 = d.1.1 * x.1.1 := congrArg Prod.fst hx_val
  have hx2 : x.1.2 = x.1.2 * d.1.2 := congrArg Prod.snd hx_val
  have hd_idem : d.1.1 * d.1.1 = d.1.1 := InverseSemigroup.mem_idempotents_iff.mp (hE hdE)
  have h_ss'_d : x.1.1 * x.1.2 = d.1.1 := by
    calc x.1.1 * x.1.2 = (d.1.1 * x.1.1) * (x.1.2 * d.1.2) := by rw [← hx1, ← hx2]
      _ = (d.1.1 * x.1.1 * x.1.2) * d.1.2 := by simp only [mul_assoc]
      _ = d.1.1 * d.1.2 := by rw [← hd1]
      _ = d.1.1 * d.1.1 := by rw [hd_eq]
      _ = d.1.1 := hd_idem
  ext <;> simp [dx, h_ss'_d, ← hd_eq]

private lemma ie_isNormal_aux {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hET : E ⊆ T) (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) :
    let hmem : ∀ p q : iePairs E T,
        p.1.1 = p.1.1 * q.1.1 * q.1.2 → q.1.1 * q.1.2 * p.1.2 = p.1.2 →
          (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T := fun p q h1 h2 ↦
      (iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed hE hET).mpr
        ⟨hNorm, hClosed⟩ p.1 p.2 q.1 q.2 (p.1.1 * q.1.1, q.1.2 * p.1.2)
        (ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩)
    let 𝒬 : Constellation (iePairs E T) :=
      { mul? := ieTruncMul? E T
        mul?_assoc_of_right := fun {_ _ _ _} hw ↦ ie_mul?_assoc_of_right hmem hw
        comp_assoc := fun {_ _ _} hxy hyz ↦ ie_comp_assoc hmem hxy hyz
        existsUnique_dom := ie_existsUnique_dom hE hET }
    𝒬.IsNormal := by
  intro hmem 𝒬 d₁ d₂ ⟨p, hp⟩ ⟨q, hq⟩ hpq hqp
  have hdom : ∀ x : iePairs E T, 𝒬.dom x =
      ⟨(x.1.1 * x.1.2, x.1.1 * x.1.2), hET x.2.2.2.2.2.1, hET x.2.2.2.2.2.1,
        isEInverseOf_self_of_mem hE x.2.2.2.2.2.1⟩ := fun x ↦ by
    symm
    exact 𝒬.dom_unique (ie_isRightIdentity_diag hE hET x.2.2.2.2.2.1) (ie_mul_diag_self hE hET x)
  rw [← hp, ← hq, hdom p, hdom q] at hpq hqp ⊢
  obtain ⟨hpq1, _, _⟩ := ieTruncMul?_isSome_iff.mp hpq
  obtain ⟨_, hqp2, _⟩ := ieTruncMul?_isSome_iff.mp hqp
  dsimp only at hpq1 hqp2
  have hp_idem : (p.1.1 * p.1.2) * (p.1.1 * p.1.2) = p.1.1 * p.1.2 :=
    InverseSemigroup.mem_idempotents_iff.mp (hE p.2.2.2.2.2.1)
  have hq_idem : (q.1.1 * q.1.2) * (q.1.1 * q.1.2) = q.1.1 * q.1.2 :=
    InverseSemigroup.mem_idempotents_iff.mp (hE q.2.2.2.2.2.1)
  have heq : p.1.1 * p.1.2 = q.1.1 * q.1.2 := by
    calc p.1.1 * p.1.2 = (p.1.1 * p.1.2) * (q.1.1 * q.1.2) * (q.1.1 * q.1.2) := hpq1
      _ = (p.1.1 * p.1.2) * ((q.1.1 * q.1.2) * (q.1.1 * q.1.2)) := mul_assoc _ _ _
      _ = (p.1.1 * p.1.2) * (q.1.1 * q.1.2) := by rw [hq_idem]
      _ = ((p.1.1 * p.1.2) * (p.1.1 * p.1.2)) * (q.1.1 * q.1.2) := by rw [hp_idem]
      _ = (p.1.1 * p.1.2) * (p.1.1 * p.1.2) * (q.1.1 * q.1.2) := rfl
      _ = q.1.1 * q.1.2 := hqp2
  ext <;> simp [heq]

private lemma ie_isDInverseOf_swap_aux {E T : Set S} (hE : E ⊆ InverseSemigroup.idempotents S)
    (hET : E ⊆ T) (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) (p : iePairs E T) :
    let hmem : ∀ p q : iePairs E T,
        p.1.1 = p.1.1 * q.1.1 * q.1.2 → q.1.1 * q.1.2 * p.1.2 = p.1.2 →
          (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T := fun p q h1 h2 ↦
      (iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed hE hET).mpr
        ⟨hNorm, hClosed⟩ p.1 p.2 q.1 q.2 (p.1.1 * q.1.1, q.1.2 * p.1.2)
        (ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩)
    let 𝒬 : Constellation (iePairs E T) :=
      { mul? := ieTruncMul? E T
        mul?_assoc_of_right := fun {_ _ _ _} hw ↦ ie_mul?_assoc_of_right hmem hw
        comp_assoc := fun {_ _ _} hxy hyz ↦ ie_comp_assoc hmem hxy hyz
        existsUnique_dom := ie_existsUnique_dom hE hET }
    𝒬.IsDInverseOf p ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩ := by
  intro hmem 𝒬
  have hdom : ∀ x : iePairs E T, 𝒬.dom x =
      ⟨(x.1.1 * x.1.2, x.1.1 * x.1.2), hET x.2.2.2.2.2.1, hET x.2.2.2.2.2.1,
        isEInverseOf_self_of_mem hE x.2.2.2.2.2.1⟩ := fun x ↦ by
    symm
    exact 𝒬.dom_unique (ie_isRightIdentity_diag hE hET x.2.2.2.2.2.1) (ie_mul_diag_self hE hET x)
  refine ⟨?_, ?_⟩ <;> rw [hdom] <;>
    exact ieTruncMul?_eq_some_iff.mpr ⟨by simp [p.2.2.2.1, p.2.2.2.2.1],
      by simp [p.2.2.2.1, p.2.2.2.2.1], rfl⟩

/-- For `E ⊆ E(S)` and `E ⊆ T` such that `E` is `T`-normal and `iePairs E T` is closed under
composable products (`IsIEProductClosed E T`), `iePairs E T` forms a D-inverse constellation under
`ieTruncMul? E T` with `inv (s, s') = (s', s)` and `dom (s, s') = (s * s', s * s')`. -/
@[no_expose] noncomputable def ieDInverseConstellation {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) :
    DInverseConstellation (iePairs E T) :=
  let hmem : ∀ p q : iePairs E T,
      p.1.1 = p.1.1 * q.1.1 * q.1.2 → q.1.1 * q.1.2 * p.1.2 = p.1.2 →
        (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T := fun p q h1 h2 ↦
    (iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed hE hET).mpr
      ⟨hNorm, hClosed⟩ p.1 p.2 q.1 q.2 (p.1.1 * q.1.1, q.1.2 * p.1.2)
      (ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩)
  let 𝒬 : Constellation (iePairs E T) :=
    { mul? := ieTruncMul? E T
      mul?_assoc_of_right := fun {_ _ _ _} hw ↦ ie_mul?_assoc_of_right hmem hw
      comp_assoc := fun {_ _ _} hxy hyz ↦ ie_comp_assoc hmem hxy hyz
      existsUnique_dom := ie_existsUnique_dom hE hET }
  { toConstellation := 𝒬
    inv := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩
    mul?_self_inv := fun p ↦ (ie_isDInverseOf_swap_aux hE hET hNorm hClosed p).1
    mul?_inv_self := fun p ↦ (ie_isDInverseOf_swap_aux hE hET hNorm hClosed p).2
    inv_unique := fun {p q} hpq ↦
      𝒬.forall_unique_isDInverseOf_iff_isNormal.mpr
        (ie_isNormal_aux hE hET hNorm hClosed) p q _ hpq
        (ie_isDInverseOf_swap_aux hE hET hNorm hClosed p) }

@[simp, grind =]
theorem ieDInverseConstellation_mul? {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) (p q : iePairs E T) :
    (ieDInverseConstellation hE hET hNorm hClosed).mul? p q = ieTruncMul? E T p q := by
  dsimp only [ieDInverseConstellation]

@[simp, grind =]
theorem ieDInverseConstellation_comp_iff {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) (p q : iePairs E T) :
    (ieDInverseConstellation hE hET hNorm hClosed).Comp p q ↔
      p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 := by
  change ((ieDInverseConstellation hE hET hNorm hClosed).mul? p q).isSome = true ↔ _
  rw [ieDInverseConstellation_mul?, ieTruncMul?_isSome_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  have hmul := (iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed hE hET).mpr
    ⟨hNorm, hClosed⟩ p.1 p.2 q.1 q.2 (p.1.1 * q.1.1, q.1.2 * p.1.2)
    (ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩)
  exact hmul

@[simp, grind =]
theorem ieDInverseConstellation_mul {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) {p q : iePairs E T}
    (h : (ieDInverseConstellation hE hET hNorm hClosed).Comp p q) :
    ((ieDInverseConstellation hE hET hNorm hClosed).mul p q h).1 =
      (p.1.1 * q.1.1, q.1.2 * p.1.2) := by
  obtain ⟨h1, h2⟩ := (ieDInverseConstellation_comp_iff hE hET hNorm hClosed p q).mp h
  have hmem : (p.1.1 * q.1.1, q.1.2 * p.1.2) ∈ iePairs E T :=
    (iePairs_closed_ieRawMul?_iff_isTNormal_and_isIEProductClosed hE hET).mpr
      ⟨hNorm, hClosed⟩ p.1 p.2 q.1 q.2 _ (ieRawMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩)
  have hm : (ieDInverseConstellation hE hET hNorm hClosed).mul? p q =
      some ⟨(p.1.1 * q.1.1, q.1.2 * p.1.2), hmem⟩ := by
    rw [ieDInverseConstellation_mul?]
    exact ieTruncMul?_eq_some_iff.mpr ⟨h1, h2, rfl⟩
  exact congrArg Subtype.val
    ((ieDInverseConstellation hE hET hNorm hClosed).mul_eq_of_mul?_eq_some hm h)

@[simp, grind =]
theorem ieDInverseConstellation_dom {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) (p : iePairs E T) :
    ((ieDInverseConstellation hE hET hNorm hClosed).dom p).1 =
      (p.1.1 * p.1.2, p.1.1 * p.1.2) := by
  have heq : (ieDInverseConstellation hE hET hNorm hClosed).dom p =
      ⟨(p.1.1 * p.1.2, p.1.1 * p.1.2), hET p.2.2.2.2.2.1, hET p.2.2.2.2.2.1,
        isEInverseOf_self_of_mem hE p.2.2.2.2.2.1⟩ := by
    symm
    refine (ieDInverseConstellation hE hET hNorm hClosed).dom_unique ?_ ?_
    · intro a ha
      rw [ieDInverseConstellation_mul?] at ha ⊢
      exact ie_isRightIdentity_diag hE hET p.2.2.2.2.2.1 a ha
    · rw [ieDInverseConstellation_mul?]
      exact ie_mul_diag_self hE hET p
  exact congrArg Subtype.val heq

@[simp, grind =]
theorem ieDInverseConstellation_projections {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) :
    (ieDInverseConstellation hE hET hNorm hClosed).projections =
      {d : iePairs E T | ∃ e ∈ E, d.1 = (e, e)} := by
  ext d
  simp only [Constellation.mem_projections_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1.1 * p.1.2, p.2.2.2.2.2.1, ?_⟩, fun ⟨e, he, hd⟩ ↦ ?_⟩
  · rw [← hp]; exact ieDInverseConstellation_dom hE hET hNorm hClosed p
  · refine ⟨⟨(e, e), hET he, hET he, isEInverseOf_self_of_mem hE he⟩, Subtype.ext ?_⟩
    rw [ieDInverseConstellation_dom, hd]
    have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
    simp [he_idem]

@[simp, grind =]
theorem ieDInverseConstellation_inv {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T)
    (hNorm : IsTNormal E T) (hClosed : IsIEProductClosed E T) (p : iePairs E T) :
    ((ieDInverseConstellation hE hET hNorm hClosed).inv p).1 = (p.1.2, p.1.1) := by
  dsimp only [ieDInverseConstellation]

/-- For `E ⊆ E(S)` and `E ⊆ T`, the truncated partial product `ieTruncMul? E T` gives `iePairs E T`
a `DInverseConstellation` structure with D-inversion `(s, s') ↦ (s', s)` if and only if `E` is
`T`-normal and `iePairs E T` is closed under composable products. -/
theorem exists_dInverseConstellation_ieTruncMul?_iff {E T : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hET : E ⊆ T) :
    (∃ 𝒬 : DInverseConstellation (iePairs E T),
        𝒬.mul? = ieTruncMul? E T ∧ ∀ p : iePairs E T, (𝒬.inv p).1 = (p.1.2, p.1.1)) ↔
      IsTNormal E T ∧ IsIEProductClosed E T := by
  refine ⟨fun ⟨𝒬, hmul, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨hNorm, hClosed⟩ ↦
    ⟨ieDInverseConstellation hE hET hNorm hClosed,
      funext₂ fun p q ↦ ieDInverseConstellation_mul? hE hET hNorm hClosed p q,
      fun p ↦ ieDInverseConstellation_inv hE hET hNorm hClosed p⟩⟩
  · intro e s s' he hs hs' hss' he1 he2
    let pe : iePairs E T := ⟨(e, e), hET he, hET he, isEInverseOf_self_of_mem hE he⟩
    let ps : iePairs E T := ⟨(s, s'), hs, hs', hss'⟩
    let pm : iePairs E T :=
      ⟨(s * s', s * s'), hET hss'.2.2.1, hET hss'.2.2.1, isEInverseOf_self_of_mem hE hss'.2.2.1⟩
    have hpe_pm : (𝒬.mul? pe pm).isSome := by
      rw [hmul, ieTruncMul?_isSome_iff]
      have hss_idem : (s * s') * (s * s') = s * s' :=
        InverseSemigroup.mem_idempotents_iff.mp (hE hss'.2.2.1)
      have hes_eq : e * (s * s') = e := he1.symm
      have hse_eq : (s * s') * e = e := he2.symm
      refine ⟨?_, ?_, ?_⟩
      · dsimp [pe, pm]
        calc e = e * (s * s') := he1
          _ = e * ((s * s') * (s * s')) := by rw [hss_idem]
          _ = e * (s * s') * (s * s') := (mul_assoc _ _ _).symm
      · dsimp [pe, pm]
        calc (s * s') * (s * s') * e = (s * s') * e := by rw [hss_idem]
          _ = e := he2.symm
      · dsimp [pe, pm]
        rw [hes_eq, hse_eq]
        exact pe.2
    have hpm_ps : (𝒬.mul? pm ps).isSome := by
      rw [hmul, ieTruncMul?_isSome_iff]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [pm, ps]
        rw [hss'.1]
      · dsimp [pm, ps]
        calc s * s' * (s * s') = s * (s' * s * s') := by simp only [mul_assoc]
          _ = s * s' := by rw [hss'.2.1]
      · dsimp [pm, ps]
        have h1 : (s * s') * s = s := hss'.1
        have h2 : s' * (s * s') = s' := (mul_assoc _ _ _).symm.trans hss'.2.1
        rw [h1, h2]
        exact ps.2
    have hpe_ps_some := 𝒬.comp_assoc hpe_pm hpm_ps
    have hpm_ps_eq : 𝒬.mul? pm ps = some ps := by
      rw [hmul]
      refine ieTruncMul?_eq_some_iff.mpr ⟨by dsimp [pm, ps]; rw [hss'.1], ?_, ?_⟩
      · dsimp [pm, ps]
        calc s * s' * (s * s') = s * (s' * s * s') := by simp only [mul_assoc]
          _ = s * s' := by rw [hss'.2.1]
      · simp only [pm, ps, Prod.ext_iff, hss'.1]
        refine ⟨trivial, ?_⟩
        calc s' = s' * s * s' := hss'.2.1.symm
          _ = s' * (s * s') := mul_assoc _ _ _
    rw [hpm_ps_eq, Option.bind_some, hmul, ieTruncMul?_isSome_iff] at hpe_ps_some
    have h_inE : (s' * e) * (e * s) ∈ E := by
      simpa only [pe, ps] using hpe_ps_some.2.2.2.2.2.2.2
    have he_idem : e * e = e := InverseSemigroup.mem_idempotents_iff.mp (hE he)
    have h_eq : (s' * e) * (e * s) = s' * e * s := by
      calc (s' * e) * (e * s) = s' * (e * e) * s := by simp only [mul_assoc]
        _ = s' * e * s := by rw [he_idem]
    rwa [h_eq] at h_inE
  · intro s s' t t' hp hq h1 h2
    let p : iePairs E T := ⟨(s, s'), hp⟩
    let q : iePairs E T := ⟨(t, t'), hq⟩
    let m : iePairs E T :=
      ⟨(t * t', t * t'), hET hq.2.2.2.2.1, hET hq.2.2.2.2.1,
        isEInverseOf_self_of_mem hE hq.2.2.2.2.1⟩
    have hpm : (𝒬.mul? p m).isSome := by
      rw [hmul, ieTruncMul?_isSome_iff]
      have ht_idem : (t * t') * (t * t') = t * t' :=
        InverseSemigroup.mem_idempotents_iff.mp (hE hq.2.2.2.2.1)
      have h1' : s = s * (t * t') := by
        calc s = s * t * t' := h1
          _ = s * (t * t') := mul_assoc _ _ _
      refine ⟨by dsimp [p, m]; rw [mul_assoc s, ht_idem, ← h1'],
        by dsimp [p, m]; rw [ht_idem]; exact h2, ?_⟩
      dsimp [p, m]
      rw [← h1', h2]
      exact hp
    have hmq : (𝒬.mul? m q).isSome := by
      rw [hmul, ieTruncMul?_isSome_iff]
      refine ⟨by dsimp [m, q]; rw [hq.2.2.1],
        by dsimp [m, q]; rw [mul_assoc t, ← mul_assoc t', hq.2.2.2.1], ?_⟩
      dsimp [m, q]
      have hmq1 : (t * t') * t = t := hq.2.2.1
      have hmq2 : t' * (t * t') = t' := (mul_assoc t' t t').symm.trans hq.2.2.2.1
      rw [hmq1, hmq2]
      exact hq
    have hmq_eq : 𝒬.mul? m q = some q := by
      rw [hmul]
      refine ieTruncMul?_eq_some_iff.mpr ⟨by rw [hq.2.2.1],
        by rw [mul_assoc t, ← mul_assoc t', hq.2.2.2.1], ?_⟩
      simp only [m, q, Prod.ext_iff, hq.2.2.1]
      refine ⟨trivial, ?_⟩
      calc t' = t' * t * t' := hq.2.2.2.1.symm
        _ = t' * (t * t') := mul_assoc _ _ _
    have hpq_some := 𝒬.comp_assoc hpm hmq
    rw [hmq_eq, Option.bind_some, hmul, ieTruncMul?_isSome_iff] at hpq_some
    exact ⟨hpq_some.2.2.1, hpq_some.2.2.2.1⟩

/-- When $T = R_E(S)$ is the full set of $E$-regular elements, $T$-normality automatically implies
`IsIEProductClosed E (eRegularSet E)`. -/
theorem isIEProductClosed_eRegularSet {E : Set S} (hNorm : IsTNormal E (eRegularSet E)) :
    IsIEProductClosed E (eRegularSet E) := by
  intro s s' t t' hp hq h1 h2
  have hmul : IsEInverseOf E (s * t) (t' * s') := isEInverseOf_mul_of_isTNormal hNorm hp hq h1 h2
  exact ⟨mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨t' * s', hmul⟩,
    mem_eRegularSet_iff_exists_isEInverseOf.mpr ⟨s * t, hmul.symm⟩⟩

/-- When $E \subseteq E(S)$ is $R_E(S)$-normal, the full set of $E$-inverse pairs
$I_E(R_E(S))$ forms a D-inverse constellation without any additional product-closure assumption. -/
noncomputable def ieRegularDInverseConstellation {E : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) (hNorm : IsTNormal E (eRegularSet E)) :
    DInverseConstellation (iePairs E (eRegularSet E)) :=
  ieDInverseConstellation hE (fun _ he ↦ isERegular_of_mem hE he) hNorm
    (isIEProductClosed_eRegularSet hNorm)

/-- For `E ⊆ E(S)`, the truncated partial product `ieTruncMul? E (eRegularSet E)` makes
`iePairs E (eRegularSet E)` a D-inverse constellation with `(s, s')' = (s', s)` if and only if
`E` is `eRegularSet E`-normal. -/
theorem exists_dInverseConstellation_ieTruncMul?_eRegularSet_iff {E : Set S}
    (hE : E ⊆ InverseSemigroup.idempotents S) :
    (∃ 𝒬 : DInverseConstellation (iePairs E (eRegularSet E)),
        𝒬.mul? = ieTruncMul? E (eRegularSet E) ∧
          ∀ p : iePairs E (eRegularSet E), (𝒬.inv p).1 = (p.1.2, p.1.1)) ↔
      IsTNormal E (eRegularSet E) := by
  have hET : E ⊆ eRegularSet E := fun _ he ↦ isERegular_of_mem hE he
  rw [exists_dInverseConstellation_ieTruncMul?_iff hE hET]
  exact ⟨And.left, fun hNorm ↦ ⟨hNorm, isIEProductClosed_eRegularSet hNorm⟩⟩

end IETConstellation

/-! ### 3. Counterexample to Unrepaired Theorem 5.1 (Missing Product Closure on $T$) -/

section Theorem51Counterexample

/-- In `S = Multiplicative (ZMod 4)` with `E = {1}` and `T = {1, of 1, of 3}`:
- `E ⊆ E(S)` and `E ⊆ T` and `T ⊆ eRegularSet E`;
- `E` is `T`-normal (`IsTNormal E T`) and even `eRegularSet E`-normal;
- `T` is closed under $E$-inverses (`of 1` and `of 3` are mutual inverses, `1` is self-inverse);
- yet `(of 1, of 3), (of 1, of 3) ∈ iePairs E T` are composable in `ieRawMul?` with raw product
  `(of 2, of 2) ∉ iePairs E T`, and the truncated product `ieTruncMul? E T` fails `(Const2)`
  (and admits no `DInverseConstellation` structure with swap inversion). -/
theorem iePairs_zmod4_not_closed_and_fails_const2 :
    let S := Multiplicative (ZMod 4)
    let E : Set S := {1}
    let T : Set S := {1, Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}
    let p : iePairs E T := ⟨(Multiplicative.ofAdd (1 : ZMod 4),
      Multiplicative.ofAdd (3 : ZMod 4)), by
        simp only [mem_iePairs_iff, isEInverseOf_iff]
        refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_, ?_, ?_, ?_⟩ <;> decide⟩
    let d1 : iePairs E T := ⟨(1, 1), by
        simp only [mem_iePairs_iff, isEInverseOf_iff]
        refine ⟨Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> decide⟩
    E ⊆ InverseSemigroup.idempotents S ∧ E ⊆ T ∧ T ⊆ eRegularSet E ∧
      IsTNormal E T ∧ (∀ s ∈ T, ∀ s', IsEInverseOf E s s' → s' ∈ T) ∧
      ¬ IsIEProductClosed E T ∧
      (ieRawMul? p.1 p.1 = some (Multiplicative.ofAdd (2 : ZMod 4),
        Multiplicative.ofAdd (2 : ZMod 4)) ∧
        (Multiplicative.ofAdd (2 : ZMod 4), Multiplicative.ofAdd (2 : ZMod 4)) ∉ iePairs E T) ∧
      ((ieTruncMul? E T p d1).isSome ∧ (ieTruncMul? E T d1 p).isSome ∧
        ¬ ((ieTruncMul? E T d1 p).bind (ieTruncMul? E T p ·)).isSome) ∧
      ¬ (∃ 𝒬 : DInverseConstellation (iePairs E T),
          𝒬.mul? = ieTruncMul? E T ∧ ∀ q : iePairs E T, (𝒬.inv q).1 = (q.1.2, q.1.1)) := by
  intro S E T p d1
  have hE : E ⊆ InverseSemigroup.idempotents S := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, InverseSemigroup.mem_idempotents_iff, mul_one]
  have hET : E ⊆ T := by
    intro x hx
    exact Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx))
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
  have hInvCl : ∀ s ∈ T, ∀ s', IsEInverseOf E s s' → s' ∈ T := by
    intro s hs s' hss'
    rcases hss' with ⟨_, _, hsu, _⟩
    have hsu1 : s * s' = 1 := Set.mem_singleton_iff.mp hsu
    rcases hs with rfl | rfl | rfl
    · rw [one_mul] at hsu1; simp [hsu1, T]
    · have h31 : Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) = 1 := by
        decide
      have hs' : s' = Multiplicative.ofAdd 3 := by
        calc s' = 1 * s' := (one_mul _).symm
          _ = (Multiplicative.ofAdd 3 * Multiplicative.ofAdd 1) * s' := by rw [h31]
          _ = Multiplicative.ofAdd 3 * (Multiplicative.ofAdd 1 * s') := mul_assoc _ _ _
          _ = Multiplicative.ofAdd 3 * 1 := by rw [hsu1]
          _ = Multiplicative.ofAdd 3 := mul_one _
      simp [hs', T]
    · have h13 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (3 : ZMod 4) = 1 := by
        decide
      have hs' : s' = Multiplicative.ofAdd 1 := by
        calc s' = 1 * s' := (one_mul _).symm
          _ = (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 3) * s' := by rw [h13]
          _ = Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 3 * s') := mul_assoc _ _ _
          _ = Multiplicative.ofAdd 1 * 1 := by rw [hsu1]
          _ = Multiplicative.ofAdd 1 := mul_one _
      simp [hs', T]
  have hNotCl : ¬ IsIEProductClosed E T := by
    intro hCl
    have hp_mem : p.1 ∈ iePairs E T := p.2
    have hmul := hCl hp_mem hp_mem (by decide) (by decide)
    have h2 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) =
        Multiplicative.ofAdd (2 : ZMod 4) := by decide
    rw [h2] at hmul
    rcases hmul.1 with h_eq | h_eq | h_eq <;> cases h_eq
  have hRaw : ieRawMul? p.1 p.1 =
      some (Multiplicative.ofAdd (2 : ZMod 4), Multiplicative.ofAdd (2 : ZMod 4)) := by
    refine ieRawMul?_eq_some_iff.mpr ⟨by decide, by decide, by decide⟩
  have hNotMem : (Multiplicative.ofAdd (2 : ZMod 4),
      Multiplicative.ofAdd (2 : ZMod 4)) ∉ iePairs E T := by
    intro hm
    rcases hm.1 with h_eq | h_eq | h_eq <;> cases h_eq
  have h_pd1 : (ieTruncMul? E T p d1).isSome := by
    rw [ieTruncMul?_isSome_iff]
    refine ⟨by decide, by decide, ?_⟩
    have heq : (p.1.1 * d1.1.1, d1.1.2 * p.1.2) = p.1 := by
      simp [p, d1]
    rw [heq]
    exact p.2
  have h_d1p : (ieTruncMul? E T d1 p).isSome := by
    rw [ieTruncMul?_isSome_iff]
    refine ⟨by decide, by decide, ?_⟩
    have heq : (d1.1.1 * p.1.1, p.1.2 * d1.1.2) = p.1 := by
      simp [p, d1]
    rw [heq]
    exact p.2
  have h_no_assoc : ¬ ((ieTruncMul? E T d1 p).bind (ieTruncMul? E T p ·)).isSome := by
    have h_d1p_eq : ieTruncMul? E T d1 p = some p := by
      refine ieTruncMul?_eq_some_iff.mpr ⟨by decide, by decide, ?_⟩
      simp [p, d1]
    rw [h_d1p_eq, Option.bind_some, ieTruncMul?_isSome_iff]
    intro ⟨_, _, hmem⟩
    have h2 : (p.1.1 * p.1.1, p.1.2 * p.1.2) =
        (Multiplicative.ofAdd (2 : ZMod 4), Multiplicative.ofAdd (2 : ZMod 4)) := by
      decide
    rw [h2] at hmem
    exact hNotMem hmem
  have hNoConst : ¬ (∃ 𝒬 : DInverseConstellation (iePairs E T),
      𝒬.mul? = ieTruncMul? E T ∧ ∀ q : iePairs E T, (𝒬.inv q).1 = (q.1.2, q.1.1)) := by
    rw [exists_dInverseConstellation_ieTruncMul?_iff hE hET]
    exact fun ⟨_, hCl⟩ ↦ hNotCl hCl
  exact ⟨hE, hET, hTR, hNorm, hInvCl, hNotCl, ⟨hRaw, hNotMem⟩,
    ⟨h_pd1, h_d1p, h_no_assoc⟩, hNoConst⟩

end Theorem51Counterexample

/-! ### 4. Corollary 5.2 and Nambooripad's Ordered Groupoid of a Regular Semigroup -/

section Nambooripad
variable {S : Type u} [Semigroup S]

/-- For ANY semigroup `S` and any subset `T ⊆ S`, the full idempotent set `E = E(S)` is
`T`-normal (`IsTNormal (InverseSemigroup.idempotents S) T`), since for any `e ∈ E(S)` and
inverse pair `(s, s')`, `(s' e s)^2 = s' e (s s') e s = s' e s`. -/
theorem isTNormal_idempotents (T : Set S) :
    IsTNormal (InverseSemigroup.idempotents S) T := by
  intro e s s' he _ _ hss' _ he2
  rw [InverseSemigroup.mem_idempotents_iff] at he ⊢
  calc (s' * e * s) * (s' * e * s) = s' * e * ((s * s') * e) * s := by simp only [mul_assoc]
    _ = s' * e * e * s := by rw [← he2]
    _ = s' * (e * e) * s := by simp only [mul_assoc]
    _ = s' * e * s := by rw [he]

theorem isTNormal_idempotents_eRegularSet :
    IsTNormal (InverseSemigroup.idempotents S) (eRegularSet (InverseSemigroup.idempotents S)) :=
  isTNormal_idempotents _

end Nambooripad

section NambooripadExplicit

/-- The regular elements of `S`: elements with an `E(S)`-inverse (equivalently a semigroup
inverse). -/
def regularElements (S : Type u) [Semigroup S] : Set S :=
  eRegularSet (InverseSemigroup.idempotents S)

lemma regularElements_def (S : Type u) [Semigroup S] :
    regularElements S = eRegularSet (InverseSemigroup.idempotents S) := rfl

@[simp, grind =]
theorem mem_regularElements_iff {S : Type u} [Semigroup S] {s : S} :
    s ∈ regularElements S ↔ ∃ u : S, s * u * s = s ∧ u * s * u = u := by
  rw [regularElements_def, mem_eRegularSet_iff, isERegular_iff_exists_isEInverseOf]
  refine ⟨fun ⟨u, h1, h2, _, _⟩ ↦ ⟨u, h1, h2⟩, fun ⟨u, h1, h2⟩ ↦ ⟨u, h1, h2, ?_, ?_⟩⟩
  · rw [InverseSemigroup.mem_idempotents_iff]
    calc (s * u) * (s * u) = (s * u * s) * u := by simp only [mul_assoc]
      _ = s * u := by rw [h1]
  · rw [InverseSemigroup.mem_idempotents_iff]
    calc (u * s) * (u * s) = (u * s * u) * s := by simp only [mul_assoc]
      _ = u * s := by rw [h2]

/-- A semigroup `S` is regular (`Semigroup.IsRegular S`) if and only if every element belongs to
`regularElements S`. -/
theorem regularElements_eq_univ_iff_isRegular {S : Type u} [Semigroup S] :
    regularElements S = Set.univ ↔ Semigroup.IsRegular S := by
  rw [Set.eq_univ_iff_forall, Semigroup.isRegular_iff]
  refine forall_congr' fun s ↦ ?_
  rw [mem_regularElements_iff, isVonNeumannRegularElem_iff_exists_isSemigroupInverse]
  exact exists_congr fun _ ↦ isSemigroupInverse_iff.symm

/-- In a regular semigroup `S`, every element belongs to `regularElements S`. -/
theorem regularElements_eq_univ_of_isRegular {S : Type u} [Semigroup S]
    (hReg : Semigroup.IsRegular S) : regularElements S = Set.univ :=
  regularElements_eq_univ_iff_isRegular.mpr hReg

/-- For any semigroup `S`, the set of all mutual inverse pairs
`iePairs (idempotents S) (regularElements S)` forms a D-inverse constellation. -/
noncomputable def regSemigroupDInverseConstellation (S : Type u) [Semigroup S] :
    DInverseConstellation (iePairs (InverseSemigroup.idempotents S) (regularElements S)) :=
  ieRegularDInverseConstellation Set.Subset.rfl isTNormal_idempotents_eRegularSet

@[simp, grind =]
theorem regSemigroupDInverseConstellation_mul? {S : Type u} [Semigroup S]
    (p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    (regSemigroupDInverseConstellation S).mul? p q =
      ieTruncMul? (InverseSemigroup.idempotents S) (regularElements S) p q :=
  ieDInverseConstellation_mul? Set.Subset.rfl
    (fun _ he ↦ isERegular_of_mem Set.Subset.rfl he)
    isTNormal_idempotents_eRegularSet
    (isIEProductClosed_eRegularSet isTNormal_idempotents_eRegularSet) p q

@[simp, grind =]
theorem regSemigroupDInverseConstellation_comp_iff {S : Type u} [Semigroup S]
    (p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    (regSemigroupDInverseConstellation S).Comp p q ↔
      p.1.1 = p.1.1 * q.1.1 * q.1.2 ∧ q.1.1 * q.1.2 * p.1.2 = p.1.2 :=
  ieDInverseConstellation_comp_iff Set.Subset.rfl
    (fun _ he ↦ isERegular_of_mem Set.Subset.rfl he)
    isTNormal_idempotents_eRegularSet
    (isIEProductClosed_eRegularSet isTNormal_idempotents_eRegularSet) p q

@[simp, grind =]
theorem regSemigroupDInverseConstellation_mul {S : Type u} [Semigroup S]
    {p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)}
    (h : (regSemigroupDInverseConstellation S).Comp p q) :
    ((regSemigroupDInverseConstellation S).mul p q h).1 = (p.1.1 * q.1.1, q.1.2 * p.1.2) :=
  ieDInverseConstellation_mul Set.Subset.rfl
    (fun _ he ↦ isERegular_of_mem Set.Subset.rfl he)
    isTNormal_idempotents_eRegularSet
    (isIEProductClosed_eRegularSet isTNormal_idempotents_eRegularSet) h

@[simp, grind =]
theorem regSemigroupDInverseConstellation_dom {S : Type u} [Semigroup S]
    (p : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    ((regSemigroupDInverseConstellation S).dom p).1 = (p.1.1 * p.1.2, p.1.1 * p.1.2) :=
  ieDInverseConstellation_dom Set.Subset.rfl
    (fun _ he ↦ isERegular_of_mem Set.Subset.rfl he)
    isTNormal_idempotents_eRegularSet
    (isIEProductClosed_eRegularSet isTNormal_idempotents_eRegularSet) p

@[simp, grind =]
theorem regSemigroupDInverseConstellation_inv {S : Type u} [Semigroup S]
    (p : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    ((regSemigroupDInverseConstellation S).inv p).1 = (p.1.2, p.1.1) :=
  ieDInverseConstellation_inv Set.Subset.rfl
    (fun _ he ↦ isERegular_of_mem Set.Subset.rfl he)
    isTNormal_idempotents_eRegularSet
    (isIEProductClosed_eRegularSet isTNormal_idempotents_eRegularSet) p

/-- Nambooripad's ordered groupoid of a semigroup `S` (restricted to `regularElements S`),
obtained directly via `DInverseConstellation.toOrderedGroupoid` from
`regSemigroupDInverseConstellation S`. -/
noncomputable def nambooripadOrderedGroupoid (S : Type u) [Semigroup S] :
    OrderedGroupoid (iePairs (InverseSemigroup.idempotents S) (regularElements S)) :=
  (regSemigroupDInverseConstellation S).toOrderedGroupoid

/-- For any semigroup `S`, the carrier `iePairs (idempotents S) (regularElements S)` of
`nambooripadOrderedGroupoid S` is naturally equivalent to the set of all mutual semigroup inverse
pairs `{p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2}`. -/
def regularInversePairsEquiv (S : Type u) [Semigroup S] :
    iePairs (InverseSemigroup.idempotents S) (regularElements S) ≃
      {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} where
  toFun p := ⟨p.1, p.2.2.2.1, p.2.2.2.2.1⟩
  invFun p := ⟨p.1, mem_regularElements_iff.mpr ⟨p.1.2, p.2⟩,
    mem_regularElements_iff.mpr ⟨p.1.1, p.2.2, p.2.1⟩, p.2.1, p.2.2,
    InverseSemigroup.mem_idempotents_iff.mpr (by
      calc (p.1.1 * p.1.2) * (p.1.1 * p.1.2) = (p.1.1 * p.1.2 * p.1.1) * p.1.2 := by
            simp only [mul_assoc]
        _ = p.1.1 * p.1.2 := by rw [p.2.1]),
    InverseSemigroup.mem_idempotents_iff.mpr (by
      calc (p.1.2 * p.1.1) * (p.1.2 * p.1.1) = (p.1.2 * p.1.1 * p.1.2) * p.1.1 := by
            simp only [mul_assoc]
        _ = p.1.2 * p.1.1 := by rw [p.2.2])⟩
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Nambooripad's ordered groupoid of a semigroup `S` on the canonical set of all mutual inverse
pairs `{p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2}`, transported from
`nambooripadOrderedGroupoid S` along `regularInversePairsEquiv S`. -/
noncomputable def nambooripadOrderedGroupoidOfPairs (S : Type u) [Semigroup S] :
    OrderedGroupoid {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} :=
  let e := regularInversePairsEquiv S
  let 𝒢 := nambooripadOrderedGroupoid S
  let compFn :
      {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} →
      {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} →
      Option {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} :=
    fun x y ↦ (𝒢.comp? (e.symm x) (e.symm y)).map e
  let 𝒞 : ObjFreeCategory {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} :=
    { comp? := compFn
      comp?_assoc := fun x y z ↦ by
        dsimp only [compFn]
        rcases hyz : 𝒢.comp? (e.symm y) (e.symm z) with _ | yz <;>
          rcases hxy : 𝒢.comp? (e.symm x) (e.symm y) with _ | xy
        · simp
        · rw [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
            e.symm_apply_apply]
          have ha := 𝒢.comp?_assoc (e.symm x) (e.symm y) (e.symm z)
          rw [hyz, hxy, Option.bind_none, Option.bind_some] at ha
          rw [← ha, Option.map_none]
        · rw [Option.map_some, Option.map_none, Option.bind_some, Option.bind_none,
            e.symm_apply_apply]
          have ha := 𝒢.comp?_assoc (e.symm x) (e.symm y) (e.symm z)
          rw [hyz, hxy, Option.bind_some, Option.bind_none] at ha
          rw [ha, Option.map_none]
        · rw [Option.map_some, Option.map_some, Option.bind_some, Option.bind_some,
            e.symm_apply_apply, e.symm_apply_apply]
          have ha := 𝒢.comp?_assoc (e.symm x) (e.symm y) (e.symm z)
          rw [hyz, hxy, Option.bind_some, Option.bind_some] at ha
          rw [ha]
      comp_assoc := fun x y z hxy hyz ↦ by
        dsimp only [compFn] at hxy hyz ⊢
        simp only [Option.isSome_map] at hxy hyz
        have ha := 𝒢.comp_assoc (e.symm x) (e.symm y) (e.symm z) hxy hyz
        rcases hm : 𝒢.comp? (e.symm y) (e.symm z) with _ | yz
        · simp [hm] at ha
        · rw [Option.map_some, Option.bind_some, Option.isSome_map, e.symm_apply_apply]
          rw [hm, Option.bind_some] at ha
          exact ha
      exists_id := fun x ↦ by
        have hdom_i : IsTwoSidedIdentity compFn (e (𝒢.dom (e.symm x))) := by
          refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
          · dsimp only [compFn] at ha ⊢
            rw [Option.isSome_map, e.symm_apply_apply] at ha
            rw [e.symm_apply_apply, (𝒢.isIdentity_dom (e.symm x)).1 (e.symm a) ha,
              Option.map_some, e.apply_symm_apply]
          · dsimp only [compFn] at ha ⊢
            rw [Option.isSome_map, e.symm_apply_apply] at ha
            rw [e.symm_apply_apply, (𝒢.isIdentity_dom (e.symm x)).2 (e.symm a) ha,
              Option.map_some, e.apply_symm_apply]
        have hran_i : IsTwoSidedIdentity compFn (e (𝒢.ran (e.symm x))) := by
          refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
          · dsimp only [compFn] at ha ⊢
            rw [Option.isSome_map, e.symm_apply_apply] at ha
            rw [e.symm_apply_apply, (𝒢.isIdentity_ran (e.symm x)).1 (e.symm a) ha,
              Option.map_some, e.apply_symm_apply]
          · dsimp only [compFn] at ha ⊢
            rw [Option.isSome_map, e.symm_apply_apply] at ha
            rw [e.symm_apply_apply, (𝒢.isIdentity_ran (e.symm x)).2 (e.symm a) ha,
              Option.map_some, e.apply_symm_apply]
        refine ⟨⟨e (𝒢.dom (e.symm x)), hdom_i, ?_⟩, ⟨e (𝒢.ran (e.symm x)), hran_i, ?_⟩⟩
        · dsimp only [compFn]
          rw [e.symm_apply_apply, 𝒢.comp?_dom_self (e.symm x), Option.map_some]; rfl
        · dsimp only [compFn]
          rw [e.symm_apply_apply, 𝒢.comp?_self_ran (e.symm x), Option.map_some]; rfl }
  have hdom : ∀ x, 𝒞.dom x = e (𝒢.dom (e.symm x)) := fun x ↦ by
    symm
    refine 𝒞.dom_unique ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ ?_
    · dsimp only [𝒞, compFn] at ha ⊢
      rw [Option.isSome_map, e.symm_apply_apply] at ha
      rw [e.symm_apply_apply, (𝒢.isIdentity_dom (e.symm x)).1 (e.symm a) ha,
        Option.map_some, e.apply_symm_apply]
    · dsimp only [𝒞, compFn] at ha ⊢
      rw [Option.isSome_map, e.symm_apply_apply] at ha
      rw [e.symm_apply_apply, (𝒢.isIdentity_dom (e.symm x)).2 (e.symm a) ha,
        Option.map_some, e.apply_symm_apply]
    · rw [𝒞.comp_iff_isSome]
      dsimp only [𝒞, compFn]
      rw [e.symm_apply_apply, 𝒢.comp?_dom_self (e.symm x), Option.map_some]; rfl
  have hran : ∀ x, 𝒞.ran x = e (𝒢.ran (e.symm x)) := fun x ↦ by
    symm
    refine 𝒞.ran_unique ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ ?_
    · dsimp only [𝒞, compFn] at ha ⊢
      rw [Option.isSome_map, e.symm_apply_apply] at ha
      rw [e.symm_apply_apply, (𝒢.isIdentity_ran (e.symm x)).1 (e.symm a) ha,
        Option.map_some, e.apply_symm_apply]
    · dsimp only [𝒞, compFn] at ha ⊢
      rw [Option.isSome_map, e.symm_apply_apply] at ha
      rw [e.symm_apply_apply, (𝒢.isIdentity_ran (e.symm x)).2 (e.symm a) ha,
        Option.map_some, e.apply_symm_apply]
    · rw [𝒞.comp_iff_isSome]
      dsimp only [𝒞, compFn]
      rw [e.symm_apply_apply, 𝒢.comp?_self_ran (e.symm x), Option.map_some]; rfl
  have hid_iff : ∀ d, 𝒞.IsIdentity d ↔ 𝒢.IsIdentity (e.symm d) := fun d ↦
    ⟨fun hd ↦ by
      have hde := 𝒞.dom_eq_of_isIdentity hd
      rw [hdom] at hde
      have hde' : 𝒢.dom (e.symm d) = e.symm d := by
        simpa only [e.symm_apply_apply] using congrArg e.symm hde
      exact hde' ▸ 𝒢.isIdentity_dom (e.symm d),
     fun hd ↦ by
      have hde : d = e (𝒢.dom (e.symm d)) := by
        rw [𝒢.dom_eq_of_isIdentity hd, e.apply_symm_apply]
      rw [hde, ← hdom]
      exact 𝒞.isIdentity_dom d⟩
  let 𝒢' : ObjFreeGroupoid {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} :=
    { toObjFreeCategory := 𝒞
      inv := fun x ↦ e (𝒢.inv (e.symm x))
      comp?_self_inv := fun x ↦ by
        dsimp only [𝒞, compFn]
        simp only [e.symm_apply_apply, 𝒢.comp?_self_inv (e.symm x), Option.map_some]
        exact congrArg some (hdom x).symm
      comp?_inv_self := fun x ↦ by
        dsimp only [𝒞, compFn]
        simp only [e.symm_apply_apply, 𝒢.comp?_inv_self (e.symm x), Option.map_some]
        exact congrArg some (hran x).symm }
  let po : PartialOrder {p : S × S // p.1 * p.2 * p.1 = p.1 ∧ p.2 * p.1 * p.2 = p.2} :=
    @PartialOrder.lift _ _ 𝒢.toPartialOrder e.symm e.symm.injective
  { toObjFreeGroupoid := 𝒢'
    toPartialOrder := po
    inv_mono := fun x y hxy ↦ by
      change 𝒢.le (e.symm (e (𝒢.inv (e.symm x)))) (e.symm (e (𝒢.inv (e.symm y))))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact 𝒢.inv_mono hxy
    comp_mono := fun x₁ x₂ y₁ y₂ h₁ h₂ hx hy ↦ by
      change 𝒢.le (e.symm (𝒞.comp x₁ y₁ h₁)) (e.symm (𝒞.comp x₂ y₂ h₂))
      have hc₁ : 𝒢.Comp (e.symm x₁) (e.symm y₁) := by
        have h₁' : (compFn x₁ y₁).isSome := h₁
        exact 𝒢.comp_iff_isSome.mpr (by simpa only [compFn, Option.isSome_map] using h₁')
      have hc₂ : 𝒢.Comp (e.symm x₂) (e.symm y₂) := by
        have h₂' : (compFn x₂ y₂).isSome := h₂
        exact 𝒢.comp_iff_isSome.mpr (by simpa only [compFn, Option.isSome_map] using h₂')
      have heq₁ : 𝒞.comp x₁ y₁ h₁ = e (𝒢.comp (e.symm x₁) (e.symm y₁) hc₁) := by
        refine 𝒞.comp_eq_of_comp?_eq_some ?_ h₁
        dsimp only [𝒞, compFn]
        rw [𝒢.comp?_eq_some hc₁, Option.map_some]
      have heq₂ : 𝒞.comp x₂ y₂ h₂ = e (𝒢.comp (e.symm x₂) (e.symm y₂) hc₂) := by
        refine 𝒞.comp_eq_of_comp?_eq_some ?_ h₂
        dsimp only [𝒞, compFn]
        rw [𝒢.comp?_eq_some hc₂, Option.map_some]
      rw [heq₁, heq₂, e.symm_apply_apply, e.symm_apply_apply]
      exact 𝒢.comp_mono hc₁ hc₂ hx hy
    existsUnique_restrict := fun d x hd hle ↦ by
      have hd' : 𝒢.IsIdentity (e.symm d) := (hid_iff d).mp hd
      have hle' : 𝒢.le (e.symm d) (𝒢.dom (e.symm x)) := by
        change 𝒢.le (e.symm d) (e.symm (𝒞.dom x)) at hle
        rwa [hdom x, e.symm_apply_apply] at hle
      obtain ⟨y, ⟨hyx, hyd⟩, hy_uniq⟩ := 𝒢.existsUnique_restrict (e.symm d) (e.symm x) hd' hle'
      refine ⟨e y, ⟨?_, ?_⟩, fun z ⟨hzx, hzd⟩ ↦ ?_⟩
      · change 𝒢.le (e.symm (e y)) (e.symm x)
        rwa [e.symm_apply_apply]
      · change 𝒞.dom (e y) = d
        rw [hdom, e.symm_apply_apply, hyd, e.apply_symm_apply]
      · rw [← e.apply_symm_apply z]
        congr 1
        refine hy_uniq (e.symm z) ⟨hzx, ?_⟩
        have hzd' : e (𝒢.dom (e.symm z)) = d := (hdom z).symm.trans hzd
        exact e.injective (hzd'.trans (e.apply_symm_apply d).symm) }

@[simp, grind =]
theorem nambooripadOrderedGroupoid_dom {S : Type u} [Semigroup S]
    (p : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    ((nambooripadOrderedGroupoid S).dom p).1 = (p.1.1 * p.1.2, p.1.1 * p.1.2) := by
  rw [nambooripadOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_dom,
    regSemigroupDInverseConstellation_dom]

@[simp, grind =]
theorem nambooripadOrderedGroupoid_ran {S : Type u} [Semigroup S]
    (p : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    ((nambooripadOrderedGroupoid S).ran p).1 = (p.1.2 * p.1.1, p.1.2 * p.1.1) := by
  rw [nambooripadOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_ran,
    regSemigroupDInverseConstellation_dom, regSemigroupDInverseConstellation_inv]

@[simp, grind =]
theorem nambooripadOrderedGroupoid_inv {S : Type u} [Semigroup S]
    (p : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    ((nambooripadOrderedGroupoid S).inv p).1 = (p.1.2, p.1.1) := by
  rw [nambooripadOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_inv,
    regSemigroupDInverseConstellation_inv]

@[simp, grind =]
theorem nambooripadOrderedGroupoid_comp_iff {S : Type u} [Semigroup S]
    (p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    (nambooripadOrderedGroupoid S).Comp p q ↔ p.1.2 * p.1.1 = q.1.1 * q.1.2 := by
  rw [nambooripadOrderedGroupoid, DInverseConstellation.toOrderedGroupoid_comp_iff, Subtype.ext_iff,
    regSemigroupDInverseConstellation_dom, regSemigroupDInverseConstellation_dom,
    regSemigroupDInverseConstellation_inv, Prod.mk.injEq, and_self]

@[simp, grind =]
theorem nambooripadOrderedGroupoid_comp {S : Type u} [Semigroup S]
    {p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)}
    (h : (nambooripadOrderedGroupoid S).Comp p q) :
    ((nambooripadOrderedGroupoid S).comp p q h).1 = (p.1.1 * q.1.1, q.1.2 * p.1.2) := by
  have heq : p.1.2 * p.1.1 = q.1.1 * q.1.2 := (nambooripadOrderedGroupoid_comp_iff p q).mp h
  have hc : (regSemigroupDInverseConstellation S).Comp p q := by
    rw [regSemigroupDInverseConstellation_comp_iff]
    refine ⟨?_, ?_⟩
    · calc p.1.1 = p.1.1 * p.1.2 * p.1.1 := p.2.2.2.1.symm
        _ = p.1.1 * (p.1.2 * p.1.1) := mul_assoc _ _ _
        _ = p.1.1 * (q.1.1 * q.1.2) := by rw [heq]
        _ = p.1.1 * q.1.1 * q.1.2 := (mul_assoc _ _ _).symm
    · calc q.1.1 * q.1.2 * p.1.2 = (p.1.2 * p.1.1) * p.1.2 := by rw [← heq]
        _ = p.1.2 := p.2.2.2.2.1
  change ((regSemigroupDInverseConstellation S).toOrderedGroupoid.comp p q h).1 = _
  rw [(regSemigroupDInverseConstellation S).toOrderedGroupoid_comp_eq_mul h hc]
  exact regSemigroupDInverseConstellation_mul hc

/-- Nambooripad's order characterization: `(s, s') ≤ (t, t')` in `nambooripadOrderedGroupoid S`
if and only if `s = s * s' * t`, `s' = t' * s * s'`, `s * s' = s * s' * (t * t')`, and
`s * s' = (t * t') * (s * s')`. -/
theorem nambooripadOrderedGroupoid_le_iff {S : Type u} [Semigroup S]
    (p q : iePairs (InverseSemigroup.idempotents S) (regularElements S)) :
    (nambooripadOrderedGroupoid S).le p q ↔
      p.1.1 = p.1.1 * p.1.2 * q.1.1 ∧ p.1.2 = q.1.2 * p.1.1 * p.1.2 ∧
        p.1.1 * p.1.2 = (p.1.1 * p.1.2) * (q.1.1 * q.1.2) ∧
        p.1.1 * p.1.2 = (q.1.1 * q.1.2) * (p.1.1 * p.1.2) := by
  change (regSemigroupDInverseConstellation S).toOrderedGroupoid.le p q ↔ _
  rw [DInverseConstellation.toOrderedGroupoid_le_iff, Constellation.natLE_iff_mul?_dom,
    regSemigroupDInverseConstellation_mul?, ieTruncMul?_eq_some_iff,
    regSemigroupDInverseConstellation_dom]
  dsimp only
  simp only [Prod.ext_iff, mul_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, h4, h1, h2.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, h4.symm, h1, h2⟩

end NambooripadExplicit

end Papers.arxiv_2403_17282
