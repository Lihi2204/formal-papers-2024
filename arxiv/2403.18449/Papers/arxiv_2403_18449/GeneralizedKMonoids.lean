module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Lawson, A. Vdovina, "Generalizations
   of free monoids", arXiv:2403.18449, https://arxiv.org/abs/2403.18449. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Equidivisible
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Papers.arxiv_2403_18449.Defs
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic

import Papers.arxiv_2403_18449.KMonoidBasics

/-!
# Generalized $1$-Monoids and Self-Similar Factorizations

Formalizes Section 5 of Lawson and Vdovina, *Generalizations of free monoids* (`arXiv:2403.18449`):

- 1-dimensional size maps (`multiplicativeFinOneEquiv`, `sizeMap1Hom`), generalized $1$-monoids
  (`IsGeneralizedOneMonoid`), and the relation to $k$-monoids (`isGeneralizedKMonoid_of_isKMonoid`,
  `isKMonoid_iff_isGeneralizedKMonoid_and_isConical`).
- Unlabelled Proposition (`GenFree2.tex:1019`): characterization of generalized $1$-monoids via
  equidivisibility and atoms coinciding with size-$1$ elements (`generalizedOneMonoid_iff`),
  proving `[Lawson2015, Lemma 2.11(2)]` directly inside the proof.
- Unlabelled Lemma (`GenFree2.tex:1104`): for a left cancellative generalized $1$-monoid with
  surjective size map and a transversal $X$ of the $\mathscr{R}$-classes of the atoms, $X^*$ is a
  free monoid on $X$ and every element factors uniquely in $X^* \cdot G$
  (`freeMonoidMulEquivClosure`, `unique_zappaSzep_factorization`,
  `leftCancel_generalizedOneMonoid_zappaSzep`).
- Concrete witnesses on `FreeMonoid Bool × ℤˣ` and `Multiplicative ℕ × Multiplicative ℕ`.

## Source correspondence

- `GenFree2.tex` (Section 5, lines 1000–1163):
  - Observation (`GenFree2.tex:1016`): `isGeneralizedKMonoid_of_isKMonoid`,
    `isKMonoid_iff_isGeneralizedKMonoid_and_isConical`, `isGeneralizedOneMonoid_of_hasOneUFP`
  - Unlabelled Proposition (`GenFree2.tex:1019–1099`): `generalizedOneMonoid_iff`
  - Unlabelled Lemma (`GenFree2.tex:1104–1153`): `irreducible_mul_unit`,
    `irreducible_unit_mul`, `greenR_iff_exists_unit_right`, `freeMonoidMulEquivClosure`,
    `hasOneUFP_closure`, `isFreeMonoid_closure`, `unique_zappaSzep_factorization`,
    `leftCancel_generalizedOneMonoid_zappaSzep`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18449

open PaperLib

/-! ### 1. 1-Dimensional Size Maps and Generalized $k$- / $1$-Monoids -/

section OneDimSizeAndGeneralized

/-- Canonical monoid isomorphism `Multiplicative ℕ ≃* Multiplicative (Fin 1 → ℕ)`. -/
@[expose] def multiplicativeFinOneEquiv :
    Multiplicative ℕ ≃* Multiplicative (Fin 1 → ℕ) where
  toFun n := Multiplicative.ofAdd (fun _ ↦ Multiplicative.toAdd n)
  invFun f := Multiplicative.ofAdd (Multiplicative.toAdd f 0)
  left_inv _ := rfl
  right_inv f := Multiplicative.toAdd.injective <| funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
  map_mul' _ _ := Multiplicative.toAdd.injective <| by ext i; simp

lemma multiplicativeFinOneEquiv_def (n : Multiplicative ℕ) :
    multiplicativeFinOneEquiv n =
      Multiplicative.ofAdd (fun _ : Fin 1 ↦ Multiplicative.toAdd n) := rfl

@[simp, grind =]
theorem multiplicativeFinOneEquiv_apply (n : Multiplicative ℕ) (i : Fin 1) :
    Multiplicative.toAdd (multiplicativeFinOneEquiv n) i = Multiplicative.toAdd n := rfl

@[simp, grind =]
theorem multiplicativeFinOneEquiv_symm_apply (f : Multiplicative (Fin 1 → ℕ)) :
    Multiplicative.toAdd (multiplicativeFinOneEquiv.symm f) = Multiplicative.toAdd f 0 := rfl

/-- View `lam : S →* Multiplicative ℕ` as `S →* Multiplicative (Fin 1 → ℕ)`. -/
@[expose] def sizeMap1Hom {S : Type*} [Monoid S]
    (lam : S →* Multiplicative ℕ) : S →* Multiplicative (Fin 1 → ℕ) :=
  multiplicativeFinOneEquiv.toMonoidHom.comp lam

lemma sizeMap1Hom_def {S : Type*} [Monoid S] (lam : S →* Multiplicative ℕ) (x : S) :
    sizeMap1Hom lam x = multiplicativeFinOneEquiv (lam x) := rfl

@[simp, grind =]
theorem size_sizeMap1Hom {S : Type*} [Monoid S]
    (lam : S →* Multiplicative ℕ) (x : S) (i : Fin 1) :
    size (sizeMap1Hom lam) x i = Multiplicative.toAdd (lam x) := rfl

/-- Characterization of `IsSizeMap (sizeMap1Hom lam)` in `ℕ`. -/
theorem isSizeMap_sizeMap1Hom_iff {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ} :
    IsSizeMap (sizeMap1Hom lam) ↔
      ∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x := by
  rw [isSizeMap_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ (h x).mp (by ext i; simpa using hx),
    fun hx ↦ congrFun ((h x).mpr hx) 0⟩, fun h x ↦
    ⟨fun hx ↦ (h x).mp (congrFun hx 0), fun hx ↦ by ext i; simpa using (h x).mpr hx⟩⟩

/-- A monoid $S$ with `lam : S →* Multiplicative ℕ` is a *generalized $1$-monoid* if
`sizeMap1Hom lam` satisfies `IsGeneralizedKMonoid`. -/
@[expose] def IsGeneralizedOneMonoid {S : Type*} [Monoid S]
    (lam : S →* Multiplicative ℕ) : Prop :=
  IsGeneralizedKMonoid (sizeMap1Hom lam)

lemma isGeneralizedOneMonoid_def {S : Type*} [Monoid S] (lam : S →* Multiplicative ℕ) :
    IsGeneralizedOneMonoid lam = IsGeneralizedKMonoid (sizeMap1Hom lam) := rfl

/-- Characterization of `IsGeneralizedOneMonoid` directly in terms of `ℕ`. -/
@[simp, grind =]
theorem isGeneralizedOneMonoid_iff {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ} :
    IsGeneralizedOneMonoid lam ↔
      (∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x) ∧
        ∀ x : S, ∀ m n : ℕ, Multiplicative.toAdd (lam x) = m + n →
          ∃ x₁ x₂ : S, x = x₁ * x₂ ∧
            Multiplicative.toAdd (lam x₁) = m ∧ Multiplicative.toAdd (lam x₂) = n ∧
            ∀ x₁' x₂' : S, x = x₁' * x₂' →
              Multiplicative.toAdd (lam x₁') = m → Multiplicative.toAdd (lam x₂') = n →
                ∃ g : Sˣ, x₁' = x₁ * (g : S) ∧ x₂' = (g⁻¹ : Sˣ) * x₂ := by
  rw [isGeneralizedOneMonoid_def, isGeneralizedKMonoid_iff, isSizeMap_sizeMap1Hom_iff]
  refine ⟨fun ⟨hs, hw⟩ ↦ ⟨hs, fun x m n hsum ↦ ?_⟩, fun ⟨hs, hw⟩ ↦ ⟨hs, fun x m n hsum ↦ ?_⟩⟩
  · obtain ⟨x₁, x₂, hx, hx₁, hx₂, huniq⟩ := hw x (fun _ ↦ m) (fun _ ↦ n) (by ext; simp [hsum])
    exact ⟨x₁, x₂, hx, congrFun hx₁ 0, congrFun hx₂ 0, fun x₁' x₂' hx' hm' hn' ↦
      huniq x₁' x₂' hx' (by ext i; simpa using hm') (by ext i; simpa using hn')⟩
  · obtain ⟨x₁, x₂, hx, hx₁, hx₂, huniq⟩ := hw x (m 0) (n 0) (congrFun hsum 0)
    refine ⟨x₁, x₂, hx, ?_, ?_, fun x₁' x₂' hx' hm' hn' ↦
      huniq x₁' x₂' hx' (congrFun hm' 0) (congrFun hn' 0)⟩ <;>
      · ext i; rw [Subsingleton.elim i 0]; simpa using ‹_›

private lemma size1_mul {S : Type*} [Monoid S] (lam : S →* Multiplicative ℕ) (x y : S) :
    Multiplicative.toAdd (lam (x * y)) =
      Multiplicative.toAdd (lam x) + Multiplicative.toAdd (lam y) := by simp [map_mul]

private lemma size1_unit {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ}
    (hlam : ∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x) (g : Sˣ) :
    Multiplicative.toAdd (lam (g : S)) = 0 := (hlam (g : S)).mpr g.isUnit

/-- The size map property extracted from `IsGeneralizedOneMonoid`. -/
theorem IsGeneralizedOneMonoid.isSizeMap {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) :
    IsSizeMap (sizeMap1Hom lam) :=
  isSizeMap_sizeMap1Hom_iff.mpr (isGeneralizedOneMonoid_iff.mp hG).1

/-- Existence part of the weak factorization property for a generalized $1$-monoid. -/
theorem IsGeneralizedOneMonoid.exists_mul {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam)
    {x : S} {m n : ℕ} (h : Multiplicative.toAdd (lam x) = m + n) :
    ∃ x₁ x₂ : S, x = x₁ * x₂ ∧
      Multiplicative.toAdd (lam x₁) = m ∧ Multiplicative.toAdd (lam x₂) = n :=
  let ⟨x₁, x₂, hx, hx₁, hx₂, _⟩ := (isGeneralizedOneMonoid_iff.mp hG).2 x m n h
  ⟨x₁, x₂, hx, hx₁, hx₂⟩

/-- In a generalized $1$-monoid, two factorizations of the same product with equal
component sizes differ by a unit in the middle. -/
theorem IsGeneralizedOneMonoid.exists_unit_mul_of_mul_eq {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam)
    {b₁ c₁ b₂ c₂ : S} (hmul : b₁ * c₁ = b₂ * c₂)
    (hb : Multiplicative.toAdd (lam b₁) = Multiplicative.toAdd (lam b₂))
    (hc : Multiplicative.toAdd (lam c₁) = Multiplicative.toAdd (lam c₂)) :
    ∃ g : Sˣ, b₁ = b₂ * (g : S) ∧ c₂ = (g : S) * c₁ := by
  have hsum : Multiplicative.toAdd (lam (b₁ * c₁)) =
      Multiplicative.toAdd (lam b₂) + Multiplicative.toAdd (lam c₂) := by rw [size1_mul, hb, hc]
  obtain ⟨_, _, _, _, _, huniq⟩ := (isGeneralizedOneMonoid_iff.mp hG).2 (b₁ * c₁)
    (Multiplicative.toAdd (lam b₂)) (Multiplicative.toAdd (lam c₂)) hsum
  obtain ⟨g₁, hb₁, hc₁⟩ := huniq b₁ c₁ rfl hb hc
  obtain ⟨g₂, hb₂, hc₂⟩ := huniq b₂ c₂ hmul rfl rfl
  exact ⟨g₂⁻¹ * g₁,
    by rw [hb₁, hb₂, Units.val_mul, mul_assoc, ← mul_assoc (g₂ : S), Units.mul_inv, one_mul],
    by rw [hc₂, hc₁, Units.val_mul, mul_assoc, ← mul_assoc (g₁ : S), Units.mul_inv, one_mul]⟩

/-- Every $k$-monoid is a generalized $k$-monoid. -/
theorem isGeneralizedKMonoid_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) : IsGeneralizedKMonoid δ := by
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun x m n hsum ↦ ?_⟩
  · rw [(size_eq_zero_iff_of_isKMonoid hδ).mp hx]; exact isUnit_one
  · rw [(Monoid.isConical_iff_isUnit_eq_one S).mp (isConical_of_isKMonoid hδ) x hx, size_one]
  · obtain ⟨x₁, x₂, hx, hx₁, hx₂, huniq⟩ := hδ x m n hsum
    exact ⟨x₁, x₂, hx, hx₁, hx₂, fun x₁' x₂' hx' hm' hn' ↦
      ⟨1, by simpa using huniq x₁' x₂' hx' hm' hn'⟩⟩

/-- Observation (`GenFree2.tex:1016`): $k$-monoids are precisely the generalized
$k$-monoids whose group of units is trivial. -/
theorem isKMonoid_iff_isGeneralizedKMonoid_and_isConical {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} :
    IsKMonoid δ ↔ IsGeneralizedKMonoid δ ∧ Monoid.IsConical S := by
  refine ⟨fun hδ ↦ ⟨isGeneralizedKMonoid_of_isKMonoid hδ, isConical_of_isKMonoid hδ⟩,
    fun ⟨hG, hcon⟩ x m n hsum ↦ ?_⟩
  obtain ⟨x₁, x₂, hx, hx₁, hx₂, huniq⟩ := (isGeneralizedKMonoid_iff.mp hG).2 x m n hsum
  refine ⟨x₁, x₂, hx, hx₁, hx₂, fun x₁' x₂' hx' hm' hn' ↦ ?_⟩
  obtain ⟨g, hg₁, hg₂⟩ := huniq x₁' x₂' hx' hm' hn'
  have hg : g = 1 := (Monoid.isConical_iff S).mp hcon |>.elim g 1
  subst hg; simpa using And.intro hg₁ hg₂

/-- Every $1$-monoid (monoid satisfying `HasOneUFP`) is a generalized $1$-monoid. -/
theorem isGeneralizedOneMonoid_of_hasOneUFP {S : Type*} [Monoid S]
    {θ : S →* Multiplicative ℕ} (hθ : HasOneUFP θ) : IsGeneralizedOneMonoid θ := by
  rw [isGeneralizedOneMonoid_iff]
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩, fun x m n hsum ↦ ?_⟩
  · have hx1 := eq_one_of_hasOneUFP hθ (Multiplicative.toAdd.injective (by simpa using hx))
    rw [hx1]; exact isUnit_one
  · have hmul : Multiplicative.toAdd (θ ((u : S) * (u⁻¹ : Sˣ))) = 0 := by
      rw [Units.mul_inv, map_one]; rfl
    rw [size1_mul, hu] at hmul; omega
  · obtain ⟨x₁, x₂, hx, hx₁, hx₂, huniq⟩ := hθ x m n hsum
    exact ⟨x₁, x₂, hx, hx₁, hx₂, fun x₁' x₂' hx' hm' hn' ↦
      ⟨1, by simpa using huniq x₁' x₂' hx' hm' hn'⟩⟩

end OneDimSizeAndGeneralized

/-! ### 2. Characterization of Generalized $1$-Monoids (Proposition at `GenFree2.tex:1019`) -/

section GeneralizedOneCharacterization

private lemma equidivisible_step_of_le {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam)
    {x y u v : S} (hxy : x * y = u * v)
    (hle : Multiplicative.toAdd (lam u) ≤ Multiplicative.toAdd (lam x)) :
    ∃ t : S, x = u * t ∧ v = t * y := by
  obtain ⟨x₁, x₂, hx_eq, hx₁, hx₂⟩ := hG.exists_mul
    (show Multiplicative.toAdd (lam x) = Multiplicative.toAdd (lam u) +
      (Multiplicative.toAdd (lam x) - Multiplicative.toAdd (lam u)) by omega)
  have hx₂y : Multiplicative.toAdd (lam (x₂ * y)) = Multiplicative.toAdd (lam v) := by
    have hlen := congrArg (Multiplicative.toAdd ∘ lam) hxy
    simp only [Function.comp_apply, size1_mul] at hlen; rw [size1_mul, hx₂]; omega
  obtain ⟨g, hxg, hvg⟩ := hG.exists_unit_mul_of_mul_eq
    (by rw [← mul_assoc, ← hx_eq, hxy] : x₁ * (x₂ * y) = u * v) hx₁ hx₂y
  exact ⟨(g : S) * x₂, by rw [hx_eq, hxg, mul_assoc], by rw [hvg, mul_assoc]⟩

private lemma isEquidivisible_of_isGeneralizedOneMonoid {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) :
    Monoid.IsEquidivisible S := fun x y u v hxy ↦ by
  rcases le_total (Multiplicative.toAdd (lam x)) (Multiplicative.toAdd (lam u)) with hle | hle
  · exact let ⟨t, h1, h2⟩ := equidivisible_step_of_le hG hxy.symm hle; ⟨t, Or.inl ⟨h1, h2⟩⟩
  · exact let ⟨t, h1, h2⟩ := equidivisible_step_of_le hG hxy hle; ⟨t, Or.inr ⟨h1, h2⟩⟩

private lemma irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) (a : S) :
    Irreducible a ↔ Multiplicative.toAdd (lam a) = 1 := by
  have hlam := (isGeneralizedOneMonoid_iff.mp hG).1
  refine ⟨fun ha ↦ ?_, fun ha1 ↦ ⟨fun hu ↦ by have := (hlam a).mpr hu; omega, fun b c hbc ↦ ?_⟩⟩
  · have hne0 : Multiplicative.toAdd (lam a) ≠ 0 := fun h0 ↦ ha.not_isUnit ((hlam a).mp h0)
    by_contra hne1
    obtain ⟨a₁, a₂, ha_eq, ha₁, ha₂⟩ := hG.exists_mul
      (show Multiplicative.toAdd (lam a) = 1 + (Multiplicative.toAdd (lam a) - 1) by omega)
    rcases ha.isUnit_or_isUnit ha_eq with h1 | h2 <;>
      [have := (hlam a₁).mpr h1; have := (hlam a₂).mpr h2] <;> omega
  · have hsum : Multiplicative.toAdd (lam b) + Multiplicative.toAdd (lam c) = 1 := by
      rw [← size1_mul, ← hbc, ha1]
    rcases Nat.eq_zero_or_pos (Multiplicative.toAdd (lam b)) with hb0 | hbpos
    · exact Or.inl ((hlam b).mp hb0)
    · exact Or.inr ((hlam c).mp (by omega))

private lemma list_prod_size_eq_length {S : Type*} [Monoid S]
    (lam : S →* Multiplicative ℕ) (l : List S)
    (hl : ∀ a ∈ l, Multiplicative.toAdd (lam a) = 1) :
    Multiplicative.toAdd (lam l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, size1_mul, hl a (by simp), ih fun x hx ↦ hl x (by simp [hx]),
      List.length_cons, Nat.add_comm]

private lemma exists_atom_list_prod {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ}
    (hlam : ∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x)
    (hAtom : ∀ a : S, Irreducible a ↔ Multiplicative.toAdd (lam a) = 1) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : S, Multiplicative.toAdd (lam x) = n →
      ∃ l : List S, l.length = n ∧ (∀ a ∈ l, Multiplicative.toAdd (lam a) = 1) ∧ l.prod = x := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro hn x hx
    rcases eq_or_lt_of_le hn with rfl | hgt1
    · exact ⟨[x], rfl, fun a ha ↦ by rcases List.mem_singleton.mp ha with rfl; exact hx, by simp⟩
    · have hnotU : ¬ IsUnit x := fun hu ↦ by have := (hlam x).mpr hu; omega
      have hnotIrr : ¬ Irreducible x := fun hirr ↦ by have := (hAtom x).mp hirr; omega
      rcases irreducible_or_factor hnotU with hirr | ⟨b, c, hbU, hcU, rfl⟩
      · exact absurd hirr hnotIrr
      · have hbp : 1 ≤ Multiplicative.toAdd (lam b) :=
          Nat.pos_of_ne_zero fun hb0 ↦ hbU ((hlam b).mp hb0)
        have hcp : 1 ≤ Multiplicative.toAdd (lam c) :=
          Nat.pos_of_ne_zero fun hc0 ↦ hcU ((hlam c).mp hc0)
        have hadd : Multiplicative.toAdd (lam b) + Multiplicative.toAdd (lam c) = n := by
          rw [← size1_mul, hx]
        obtain ⟨lb, hlb1, hlb2, hlb3⟩ := ih _ (by omega) hbp b rfl
        obtain ⟨lc, hlc1, hlc2, hlc3⟩ := ih _ (by omega) hcp c rfl
        exact ⟨lb ++ lc, by simp [hlb1, hlc1, hadd], fun a ha ↦ by
          rcases List.mem_append.mp ha with ha | ha <;> [exact hlb2 a ha; exact hlc2 a ha],
          by simp [List.prod_append, hlb3, hlc3]⟩

private lemma mul_head_unit_spec {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ}
    (hlam : ∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x) (g₀ : Sˣ) {k : ℕ}
    (l : List S) (hl : l.length = k + 1) (hatom : ∀ u ∈ l, Multiplicative.toAdd (lam u) = 1) :
    ∃ l' : List S, l'.length = k + 1 ∧
      (∀ u ∈ l', Multiplicative.toAdd (lam u) = 1) ∧ l'.prod = (g₀ : S) * l.prod := by
  rcases l with _ | ⟨x, xs⟩; · simp at hl
  refine ⟨((g₀ : S) * x) :: xs, by simpa using hl, fun u hu ↦ ?_, by simp [mul_assoc]⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [size1_mul, size1_unit hlam g₀, hatom x (by simp), zero_add]
  · exact hatom u (by simp [hu])

private lemma list_prod_mul_eq_prod_mul_units {S : Type*} [Monoid S] {lam : S →* Multiplicative ℕ}
    (hlam : ∀ x : S, Multiplicative.toAdd (lam x) = 0 ↔ IsUnit x)
    (hEq : Monoid.IsEquidivisible S)
    (hAtom : ∀ a : S, Irreducible a ↔ Multiplicative.toAdd (lam a) = 1) :
    ∀ (m : ℕ) (as ds : List S) (c e : S), as.length = m → ds.length = m →
      (∀ a ∈ as, Multiplicative.toAdd (lam a) = 1) →
      (∀ d ∈ ds, Multiplicative.toAdd (lam d) = 1) →
      as.prod * c = ds.prod * e → ∃ g : Sˣ, ds.prod = as.prod * (g : S) ∧ e = (g⁻¹ : Sˣ) * c := by
  intro m; induction m with
  | zero =>
    intro as ds c e has hds _ _ heq
    obtain rfl : as = [] := List.length_eq_zero_iff.mp has
    obtain rfl : ds = [] := List.length_eq_zero_iff.mp hds
    simp only [List.prod_nil, one_mul] at heq
    exact ⟨1, by simp, by simp [heq]⟩
  | succ k ih =>
    intro as ds c e has hds has_at hds_at heq
    rcases as with _ | ⟨a, as'⟩; · simp at has
    rcases ds with _ | ⟨d, ds'⟩; · simp at hds
    have has'_l : as'.length = k := by simpa using has
    have hds'_l : ds'.length = k := by simpa using hds
    have ha_at : Irreducible a := (hAtom a).mpr (has_at a (by simp))
    have hd_at : Irreducible d := (hAtom d).mpr (hds_at d (by simp))
    have has'_at : ∀ u ∈ as', Multiplicative.toAdd (lam u) = 1 := fun u hu ↦ has_at u (by simp [hu])
    have hds'_at : ∀ u ∈ ds', Multiplicative.toAdd (lam u) = 1 := fun u hu ↦ hds_at u (by simp [hu])
    obtain ⟨t, ⟨hdt, hct⟩ | ⟨hat, het⟩⟩ := hEq a (as'.prod * c) d (ds'.prod * e)
      (by simpa only [List.prod_cons, mul_assoc] using heq)
    · obtain ⟨g₀, rfl⟩ := (hd_at.isUnit_or_isUnit hdt).resolve_left ha_at.not_isUnit
      cases k with
      | zero =>
        obtain rfl : as' = [] := List.length_eq_zero_iff.mp has'_l
        obtain rfl : ds' = [] := List.length_eq_zero_iff.mp hds'_l
        simp only [List.prod_nil, one_mul] at hct
        exact ⟨g₀, by simp [hdt], by rw [hct, ← mul_assoc, Units.inv_mul, one_mul]⟩
      | succ k' =>
        obtain ⟨ds'', h1, h2, h3⟩ := mul_head_unit_spec hlam g₀ ds' hds'_l hds'_at
        obtain ⟨g, hrec, herec⟩ :=
          ih as' ds'' c e has'_l h1 has'_at h2 (by rw [h3, mul_assoc, ← hct])
        exact ⟨g, by rw [List.prod_cons, hdt, mul_assoc, ← h3, hrec, List.prod_cons, mul_assoc],
          herec⟩
    · obtain ⟨g₀, rfl⟩ := (ha_at.isUnit_or_isUnit hat).resolve_left hd_at.not_isUnit
      cases k with
      | zero =>
        obtain rfl : as' = [] := List.length_eq_zero_iff.mp has'_l
        obtain rfl : ds' = [] := List.length_eq_zero_iff.mp hds'_l
        simp only [List.prod_nil, one_mul] at het
        exact ⟨g₀⁻¹, by simp [hat, mul_assoc], by simp [het]⟩
      | succ k' =>
        obtain ⟨as'', h1, h2, h3⟩ := mul_head_unit_spec hlam g₀ as' has'_l has'_at
        obtain ⟨h, hrec, hcrec⟩ :=
          ih ds' as'' e c hds'_l h1 hds'_at h2 (by rw [h3, mul_assoc, ← het])
        refine ⟨h⁻¹, ?_, by rw [inv_inv, hcrec, ← mul_assoc, Units.mul_inv, one_mul]⟩
        calc (d :: ds').prod = d * (as''.prod * ((h⁻¹ : Sˣ) : S)) := by
              rw [List.prod_cons, hrec, mul_assoc, Units.mul_inv, mul_one]
          _ = (d * (g₀ : S)) * as'.prod * ((h⁻¹ : Sˣ) : S) := by simp only [h3, mul_assoc]
          _ = (a :: as').prod * ((h⁻¹ : Sˣ) : S) := by rw [← hat, List.prod_cons]

/-- **Unlabelled Proposition (`GenFree2.tex:1019`)**: Let $S$ be a monoid equipped with a size
map $\lambda \colon S \to \mathbb{N}$. Then $S$ is a generalized $1$-monoid with respect to
$\lambda$ if and only if $S$ is equidivisible and the atoms of $S$ are precisely the elements
of size $1$. -/
theorem generalizedOneMonoid_iff {S : Type*} [Monoid S]
    {lam : S →* Multiplicative ℕ} (hlam : IsSizeMap (sizeMap1Hom lam)) :
    IsGeneralizedOneMonoid lam ↔
      Monoid.IsEquidivisible S ∧ ∀ a : S, Irreducible a ↔ Multiplicative.toAdd (lam a) = 1 := by
  have hlam' := isSizeMap_sizeMap1Hom_iff.mp hlam
  refine ⟨fun hG ↦ ⟨isEquidivisible_of_isGeneralizedOneMonoid hG,
      irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG⟩, fun ⟨hEq, hAtom⟩ ↦ ?_⟩
  rw [isGeneralizedOneMonoid_iff]
  refine ⟨hlam', fun x m n hsum ↦ ?_⟩
  cases m with
  | zero =>
    refine ⟨1, x, (one_mul x).symm, by simp, by simpa using hsum, fun x₁' x₂' hx' hm' _ ↦ ?_⟩
    obtain ⟨g, hg⟩ := (hlam' x₁').mp hm'
    exact ⟨g, by rw [one_mul, hg], by rw [hx', ← hg, ← mul_assoc, Units.inv_mul, one_mul]⟩
  | succ m' =>
    obtain ⟨xs, hxs_l, hxs_m, hxs_p⟩ :=
      exists_atom_list_prod hlam' hAtom (m' + 1 + n) (by omega) x hsum
    let b : S := (xs.take (m' + 1)).prod
    let c : S := (xs.drop (m' + 1)).prod
    have hbc : x = b * c := by rw [← hxs_p, ← List.prod_append, List.take_append_drop]
    have hbl : (xs.take (m' + 1)).length = m' + 1 := by simp [List.length_take, hxs_l]
    have hcl : (xs.drop (m' + 1)).length = n := by simp [List.length_drop, hxs_l]
    refine ⟨b, c, hbc,
      hbl ▸ list_prod_size_eq_length lam _ (fun u hu ↦ hxs_m u (List.mem_of_mem_take hu)),
      hcl ▸ list_prod_size_eq_length lam _ (fun u hu ↦ hxs_m u (List.mem_of_mem_drop hu)),
      fun d e hde hdm _ ↦ ?_⟩
    obtain ⟨ds, hds_l, hds_m, hds_p⟩ :=
      exists_atom_list_prod hlam' hAtom (m' + 1) (by omega) d hdm
    obtain ⟨g, hg1, hg2⟩ := list_prod_mul_eq_prod_mul_units hlam' hEq hAtom (m' + 1)
      (xs.take (m' + 1)) ds c e hbl hds_l (fun u hu ↦ hxs_m u (List.mem_of_mem_take hu)) hds_m
      (by change b * c = ds.prod * e; rw [← hbc, hde, hds_p])
    exact ⟨g, by rw [← hds_p, hg1], hg2⟩

end GeneralizedOneCharacterization

/-! ### 3. Left Cancellative Generalized $1$-Monoids and Zappa–Szép Factorization -/

section ZappaSzepFactorization

/-- Right multiplication by a unit preserves irreducibility (atoms) in any monoid. -/
theorem irreducible_mul_unit {S : Type*} [Monoid S] {a g : S}
    (ha : Irreducible a) (hg : IsUnit g) : Irreducible (a * g) := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨fun hU ↦ ha.not_isUnit ?_, fun b c hbc ↦ ?_⟩
  · exact (show a = (a * (u : S)) * ((u⁻¹ : Sˣ) : S) by
      rw [mul_assoc, Units.mul_inv, mul_one]) ▸ hU.mul u⁻¹.isUnit
  · rcases ha.isUnit_or_isUnit (show a = b * (c * ((u⁻¹ : Sˣ) : S)) by
        rw [← mul_assoc, ← hbc, mul_assoc, Units.mul_inv, mul_one]) with hb | hcu
    · exact Or.inl hb
    · exact Or.inr ((show c = (c * ((u⁻¹ : Sˣ) : S)) * (u : S) by
        rw [mul_assoc, Units.inv_mul, mul_one]) ▸ hcu.mul u.isUnit)

/-- Left multiplication by a unit preserves irreducibility (atoms) in any monoid. -/
theorem irreducible_unit_mul {S : Type*} [Monoid S] {a g : S}
    (ha : Irreducible a) (hg : IsUnit g) : Irreducible (g * a) := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨fun hU ↦ ha.not_isUnit ?_, fun b c hbc ↦ ?_⟩
  · exact (show a = ((u⁻¹ : Sˣ) : S) * ((u : S) * a) by
      rw [← mul_assoc, Units.inv_mul, one_mul]) ▸ u⁻¹.isUnit.mul hU
  · rcases ha.isUnit_or_isUnit (show a = (((u⁻¹ : Sˣ) : S) * b) * c by
        rw [mul_assoc, ← hbc, ← mul_assoc, Units.inv_mul, one_mul]) with hbu | hc
    · exact Or.inl ((show b = (u : S) * (((u⁻¹ : Sˣ) : S) * b) by
        rw [← mul_assoc, Units.mul_inv, one_mul]) ▸ u.isUnit.mul hbu)
    · exact Or.inr hc

/-- In a left cancellative monoid $S$, $a \mathrel{\mathscr{R}} b$ if and only if
$a = b g$ for some unit $g \in S^\times$. -/
theorem greenR_iff_exists_unit_right {S : Type*} [Monoid S] [IsLeftCancelMul S] {a b : S} :
    Semigroup.GreenR a b ↔ ∃ g : Sˣ, a = b * (g : S) := by
  rw [Semigroup.greenR_monoid_iff]
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have huv : u * v = 1 := mul_left_cancel (a := b) (by rw [← mul_assoc, hu, hv, mul_one])
    have hvu : v * u = 1 := mul_left_cancel (a := a) (by rw [← mul_assoc, hv, hu, mul_one])
    exact ⟨⟨u, v, huv, hvu⟩, hu.symm⟩
  · exact ⟨⟨(g : S), hg.symm⟩, ⟨((g⁻¹ : Sˣ) : S), by rw [hg, mul_assoc, Units.mul_inv, mul_one]⟩⟩

private lemma closureLift_coe {S : Type*} [Monoid S] (X : Set S) (w : FreeMonoid X) :
    ((FreeMonoid.lift (fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X)) w :
        Submonoid.closure X) : S) = (w.toList.map Subtype.val).prod := by
  change (Submonoid.closure X).subtype (FreeMonoid.lift
    (fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X)) w) = _
  rw [FreeMonoid.hom_map_lift, FreeMonoid.lift_apply]; rfl

/-- The canonical homomorphism `FreeMonoid X →* Submonoid.closure X` is surjective. -/
lemma closureLift_surjective {S : Type*} [Monoid S] (X : Set S) :
    Function.Surjective (FreeMonoid.lift
      (fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X))) := by
  rintro ⟨s, hs⟩
  induction hs using Submonoid.closure_induction with
  | mem x hx => exact ⟨FreeMonoid.of ⟨x, hx⟩, Subtype.ext rfl⟩
  | one => exact ⟨1, Subtype.ext rfl⟩
  | mul _ _ _ _ iha ihb =>
    obtain ⟨wa, hwa⟩ := iha; obtain ⟨wb, hwb⟩ := ihb
    exact ⟨wa * wb, Subtype.ext (by
      rw [map_mul, Submonoid.coe_mul, congrArg Subtype.val hwa, congrArg Subtype.val hwb])⟩

private lemma list_prod_mul_unit_eq_list_prod {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    ∀ (l₁ l₂ : List X) (g : Sˣ),
      (l₁.map Subtype.val).prod * (g : S) = (l₂.map Subtype.val).prod → l₁ = l₂ ∧ g = 1 := by
  have hlam := (isGeneralizedOneMonoid_iff.mp hG).1
  have hX_size : ∀ x : X, Multiplicative.toAdd (lam x.1) = 1 := fun x ↦
    (irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG x.1).mp (hX_atom x.1 x.2)
  have hlen_prod : ∀ l : List X,
      Multiplicative.toAdd (lam (l.map Subtype.val).prod) = l.length := fun l ↦ by
    rw [list_prod_size_eq_length lam (l.map Subtype.val)
      (fun a ha ↦ by rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; exact hX_size x),
      List.length_map]
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ g heq
    have hg0 := size1_unit hlam g
    have hl2_len : l₂.length = 0 := by
      have hm := congrArg (fun z ↦ Multiplicative.toAdd (lam z)) heq
      simp only [List.map_nil, List.prod_nil, one_mul, hlen_prod] at hm; omega
    obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp hl2_len
    simp only [List.map_nil, List.prod_nil, one_mul] at heq; exact ⟨rfl, Units.ext heq⟩
  | cons x xs ih =>
    intro l₂ g heq
    have hg0 := size1_unit hlam g
    have hl_len : xs.length + 1 = l₂.length := by
      have hm := congrArg (fun z ↦ Multiplicative.toAdd (lam z)) heq
      rw [size1_mul, hlen_prod, hlen_prod, List.length_cons] at hm; omega
    rcases l₂ with _ | ⟨y, ys⟩; · simp at hl_len
    have heq' : x.1 * ((xs.map Subtype.val).prod * (g : S)) = y.1 * (ys.map Subtype.val).prod := by
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using heq
    have hxs_sz : Multiplicative.toAdd (lam ((xs.map Subtype.val).prod * (g : S))) =
        Multiplicative.toAdd (lam (ys.map Subtype.val).prod) := by
      rw [size1_mul, hlen_prod, hlen_prod, hg0, add_zero]; simpa [List.length_cons] using hl_len
    obtain ⟨h, hxh, hyh⟩ := hG.exists_unit_mul_of_mul_eq heq' (by rw [hX_size x, hX_size y]) hxs_sz
    have hxy : x = y := Subtype.ext
      (hX_uniq x.1 x.2 y.1 y.2 (greenR_iff_exists_unit_right.mpr ⟨h, hxh⟩))
    have hh1 : (h : S) = 1 := mul_left_cancel (a := y.1)
      (by calc y.1 * (h : S) = x.1 := hxh.symm
        _ = y.1 * 1 := by rw [congrArg Subtype.val hxy, mul_one])
    rw [hh1, one_mul] at hyh
    obtain ⟨hxs_eq, hg1⟩ := ih ys g hyh.symm
    exact ⟨by rw [hxy, hxs_eq], hg1⟩

/-- Injectivity of `FreeMonoid X →* Submonoid.closure X` for an atom transversal $X$. -/
lemma closureLift_injective {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    Function.Injective (FreeMonoid.lift
      (fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X))) := by
  intro w₁ w₂ hw
  have heq : (w₁.toList.map Subtype.val).prod * ((1 : Sˣ) : S) =
      (w₂.toList.map Subtype.val).prod := by
    rw [Units.val_one, mul_one, ← closureLift_coe, ← closureLift_coe, hw]
  exact FreeMonoid.ext
    (list_prod_mul_unit_eq_list_prod hG hX_atom hX_uniq w₁.toList w₂.toList 1 heq).1

/-- Canonical monoid isomorphism `FreeMonoid X ≃* Submonoid.closure X` for a transversal $X$
of the $\mathscr{R}$-classes of the atoms in a left cancellative generalized $1$-monoid. -/
@[expose] noncomputable def freeMonoidMulEquivClosure {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    FreeMonoid X ≃* Submonoid.closure X :=
  MulEquiv.ofBijective
    (FreeMonoid.lift fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X))
    ⟨closureLift_injective hG hX_atom hX_uniq, closureLift_surjective X⟩

@[simp, grind =]
theorem coe_freeMonoidMulEquivClosure_of {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) (x : X) :
    ((freeMonoidMulEquivClosure hG hX_atom hX_uniq (FreeMonoid.of x) :
        Submonoid.closure X) : S) = x.1 := rfl

/-- Restricting $\lambda$ to $X^*$ satisfies `HasOneUFP` (`GenFree2.tex:1117`). -/
theorem hasOneUFP_closure {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    HasOneUFP (lam.comp (Submonoid.closure X).subtype) := by
  let e := freeMonoidMulEquivClosure hG hX_atom hX_uniq
  have hlen : ∀ w : FreeMonoid X,
      Multiplicative.toAdd (lam ((e w : Submonoid.closure X) : S)) = w.toList.length := fun w ↦ by
    change Multiplicative.toAdd (lam ((FreeMonoid.lift
      (fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X)) w :
        Submonoid.closure X) : S)) = w.toList.length
    rw [closureLift_coe, list_prod_size_eq_length lam (w.toList.map Subtype.val)
      (fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
        exact (irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG x.1).mp
          (hX_atom x.1 x.2)), List.length_map]
  intro a m n hsum
  let w := e.symm a
  have hwl : w.toList.length = m + n := by
    have ha' := congrArg (fun y : Submonoid.closure X ↦ Multiplicative.toAdd (lam y.1))
      (e.apply_symm_apply a)
    change Multiplicative.toAdd (lam ((e w : Submonoid.closure X) : S)) =
      Multiplicative.toAdd (lam (a : S)) at ha'
    rw [hlen w] at ha'; exact ha'.trans hsum
  refine ⟨e (FreeMonoid.ofList (w.toList.take m)), e (FreeMonoid.ofList (w.toList.drop m)),
    by rw [← map_mul, ← FreeMonoid.ofList_append, List.take_append_drop,
      FreeMonoid.ofList_toList, e.apply_symm_apply],
    by change Multiplicative.toAdd (lam ((e _ : Submonoid.closure X) : S)) = m
       rw [hlen, FreeMonoid.toList_ofList, List.length_take]; omega,
    by change Multiplicative.toAdd (lam ((e _ : Submonoid.closure X) : S)) = n
       rw [hlen, FreeMonoid.toList_ofList, List.length_drop]; omega,
    fun b c hab hb _ ↦ ?_⟩
  have hmul : w = e.symm b * e.symm c := by dsimp [w]; rw [hab, map_mul]
  have hl : w.toList = (e.symm b).toList ++ (e.symm c).toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul
  have hbl : (e.symm b).toList.length = m := by
    have hb' := hlen (e.symm b); rw [e.apply_symm_apply] at hb'; exact hb'.symm.trans hb
  exact ⟨e.symm.injective (by
      rw [e.symm_apply_apply]; ext1; simpa [hl] using (List.take_left' hbl).symm),
    e.symm.injective (by
      rw [e.symm_apply_apply]; ext1; simpa [hl] using (List.drop_left' hbl).symm)⟩

/-- `Submonoid.closure X` is a free monoid (`Monoid.IsFreeMonoid`). -/
theorem isFreeMonoid_closure {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    Monoid.IsFreeMonoid (Submonoid.closure X) :=
  ⟨X, ⟨(freeMonoidMulEquivClosure hG hX_atom hX_uniq).symm⟩⟩

private lemma exists_closure_mul_unit {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_rep : ∀ a : S, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x) :
    ∀ n : ℕ, ∀ s : S, Multiplicative.toAdd (lam s) = n →
      ∃ (x : Submonoid.closure X) (g : Sˣ), (x : S) * (g : S) = s := by
  have hlam := (isGeneralizedOneMonoid_iff.mp hG).1
  intro n; induction n with
  | zero => intro s hs; obtain ⟨g, hg⟩ := (hlam s).mp hs; exact ⟨1, g, by simp [hg]⟩
  | succ k ih =>
    intro s hs
    obtain ⟨a, r, hs_eq, ha1, hrk⟩ :=
      hG.exists_mul (show Multiplicative.toAdd (lam s) = 1 + k by omega)
    obtain ⟨x₀, hx₀, hR⟩ :=
      hX_rep a ((irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG a).mpr ha1)
    obtain ⟨g₀, hg₀⟩ := greenR_iff_exists_unit_right.mp hR
    obtain ⟨x', g, hxg⟩ := ih ((g₀ : S) * r) (by rw [size1_mul, size1_unit hlam g₀, zero_add, hrk])
    refine ⟨⟨x₀, Submonoid.subset_closure hx₀⟩ * x', g, ?_⟩
    calc ((⟨x₀, Submonoid.subset_closure hx₀⟩ * x' : Submonoid.closure X) : S) * (g : S)
        = x₀ * ((x' : S) * (g : S)) := by simp [mul_assoc]
      _ = a * r := by rw [hxg, ← mul_assoc, ← hg₀]
      _ = s := hs_eq.symm

/-- Every element of a left cancellative generalized $1$-monoid $S$ writes uniquely as a product
of an element of $X^*$ and an element of $S^\times$. -/
theorem unique_zappaSzep_factorization {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_rep : ∀ a : S, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    ∀ s : S, ∃! p : Submonoid.closure X × Sˣ, (p.1 : S) * (p.2 : S) = s := by
  intro s
  obtain ⟨x, g, hxg⟩ := exists_closure_mul_unit hG hX_rep (Multiplicative.toAdd (lam s)) s rfl
  refine ⟨(x, g), hxg, fun ⟨x', g'⟩ hxg' ↦ ?_⟩
  obtain ⟨w, rfl⟩ := closureLift_surjective X x
  obtain ⟨w', rfl⟩ := closureLift_surjective X x'
  have heq : (w'.toList.map Subtype.val).prod * ((g' * g⁻¹ : Sˣ) : S) =
      (w.toList.map Subtype.val).prod := by
    rw [Units.val_mul, ← mul_assoc, ← closureLift_coe, ← closureLift_coe, hxg', ← hxg,
      mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨hl, hg_eq⟩ := list_prod_mul_unit_eq_list_prod hG hX_atom hX_uniq w'.toList w.toList
    (g' * g⁻¹) heq
  exact Prod.ext (congrArg
    (FreeMonoid.lift fun x : X ↦ (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure X))
    (FreeMonoid.ext hl)) (mul_inv_eq_one.mp hg_eq)

/-- Bijection `Submonoid.closure X × Sˣ ≃ S` given by multiplication `(x, g) ↦ x * g`. -/
@[expose] noncomputable def zappaSzepEquiv {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_rep : ∀ a : S, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    Submonoid.closure X × Sˣ ≃ S where
  toFun p := (p.1 : S) * (p.2 : S)
  invFun s := Classical.choose (unique_zappaSzep_factorization hG hX_atom hX_rep hX_uniq s).exists
  left_inv p := (unique_zappaSzep_factorization hG hX_atom hX_rep hX_uniq
    ((p.1 : S) * (p.2 : S))).unique
      (Classical.choose_spec (unique_zappaSzep_factorization hG hX_atom hX_rep hX_uniq
        ((p.1 : S) * (p.2 : S))).exists) rfl
  right_inv s := Classical.choose_spec
    (unique_zappaSzep_factorization hG hX_atom hX_rep hX_uniq s).exists

@[simp, grind =]
theorem zappaSzepEquiv_apply {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_rep : ∀ a : S, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y)
    (p : Submonoid.closure X × Sˣ) :
    zappaSzepEquiv hG hX_atom hX_rep hX_uniq p = (p.1 : S) * (p.2 : S) := rfl

/-- **Unlabelled Lemma (`GenFree2.tex:1104`)**: Let $S$ be a left cancellative generalized
$1$-monoid with surjective size map $\lambda \colon S \to \mathbb{N}$, and let $X$ be a
transversal of the $\mathscr{R}$-classes of the atoms of $S$. Then $X$ is nonempty,
$X^* = \mathrm{closure}(X)$ is a free monoid isomorphic to `FreeMonoid X`, and every element
of $S$ factors uniquely as a product $x \cdot g$ with $x \in X^*$ and $g \in S^\times$. -/
theorem leftCancel_generalizedOneMonoid_zappaSzep {S : Type*} [Monoid S] [IsLeftCancelMul S]
    {lam : S →* Multiplicative ℕ} (hG : IsGeneralizedOneMonoid lam)
    (hsurj : Function.Surjective lam) {X : Set S}
    (hX_atom : ∀ x ∈ X, Irreducible x)
    (hX_rep : ∀ a : S, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x)
    (hX_uniq : ∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) :
    X.Nonempty ∧
      Monoid.IsFreeMonoid (Submonoid.closure X) ∧
        Nonempty (FreeMonoid X ≃* Submonoid.closure X) ∧
          ∀ s : S, ∃! p : Submonoid.closure X × Sˣ, (p.1 : S) * (p.2 : S) = s := by
  obtain ⟨a, ha⟩ := hsurj (Multiplicative.ofAdd 1)
  obtain ⟨x, hx, _⟩ := hX_rep a
    ((irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG a).mpr
      (congrArg Multiplicative.toAdd ha))
  exact ⟨⟨x, hx⟩, isFreeMonoid_closure hG hX_atom hX_uniq,
    ⟨freeMonoidMulEquivClosure hG hX_atom hX_uniq⟩,
    unique_zappaSzep_factorization hG hX_atom hX_rep hX_uniq⟩

end ZappaSzepFactorization

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Negative benchmark for `generalizedOneMonoid_iff`: on `Multiplicative ℕ × Multiplicative ℕ`,
the total-length homomorphism `(x, y) ↦ x + y` is a size map, yet fails to be a generalized
$1$-monoid because it is not equidivisible. -/
theorem not_isGeneralizedOneMonoid_prod_multiplicative_nat :
    let lam : Multiplicative ℕ × Multiplicative ℕ →* Multiplicative ℕ :=
      { toFun := fun p ↦ p.1 * p.2
        map_one' := rfl
        map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective <| by
          simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]; omega }
    IsSizeMap (sizeMap1Hom lam) ∧ ¬ IsGeneralizedOneMonoid lam := by
  intro lam
  have hlam : IsSizeMap (sizeMap1Hom lam) := by
    rw [isSizeMap_sizeMap1Hom_iff]; rintro ⟨a, b⟩
    change Multiplicative.toAdd a + Multiplicative.toAdd b = 0 ↔ IsUnit (a, b)
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have ha : a = 1 := Multiplicative.toAdd.injective (by change _ = 0; omega)
      have hb : b = 1 := Multiplicative.toAdd.injective (by change _ = 0; omega)
      rw [ha, hb]; exact isUnit_one
    · have h1 := congrArg (fun p : Multiplicative ℕ × Multiplicative ℕ ↦
        Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2) u.val_inv
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one,
        toAdd_mul, toAdd_one, add_zero, hu] at h1
      omega
  exact ⟨hlam, fun hG ↦ Monoid.not_isEquidivisible_prod_multiplicative_nat
    ((generalizedOneMonoid_iff hlam).mp hG).1⟩

/-- Positive non-conical witness for `leftCancel_generalizedOneMonoid_zappaSzep`:
`FreeMonoid Bool × ℤˣ` with word-length size map and transversal `{(of b, 1) | b : Bool}`. -/
theorem witness_leftCancel_generalizedOneMonoid_zappaSzep :
    let lam : FreeMonoid Bool × ℤˣ →* Multiplicative ℕ :=
      (FreeMonoid.lengthHom Bool).comp (MonoidHom.fst _ _)
    let X : Set (FreeMonoid Bool × ℤˣ) := Set.range fun b : Bool ↦ (FreeMonoid.of b, (1 : ℤˣ))
    Nontrivial (FreeMonoid Bool × ℤˣ)ˣ ∧ IsGeneralizedOneMonoid lam ∧ Function.Surjective lam ∧
      (∀ x ∈ X, Irreducible x) ∧
      (∀ a : FreeMonoid Bool × ℤˣ, Irreducible a → ∃ x ∈ X, Semigroup.GreenR a x) ∧
      (∀ x ∈ X, ∀ y ∈ X, Semigroup.GreenR x y → x = y) := by
  intro lam X
  let mkU : ℤˣ → (FreeMonoid Bool × ℤˣ)ˣ := fun u ↦
    ⟨(1, u), (1, u⁻¹), Prod.ext (one_mul 1) (mul_inv_cancel u),
      Prod.ext (one_mul 1) (inv_mul_cancel u)⟩
  have hnt : Nontrivial (FreeMonoid Bool × ℤˣ)ˣ := ⟨⟨mkU 1, mkU (-1), fun h ↦ by
    have h2 : (1 : ℤ) = -1 := congrArg (fun u : (FreeMonoid Bool × ℤˣ)ˣ ↦ (u.1.2 : ℤ)) h; omega⟩⟩
  have hG : IsGeneralizedOneMonoid lam := by
    rw [isGeneralizedOneMonoid_iff]
    refine ⟨fun ⟨w, u⟩ ↦ ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩, fun ⟨w, u⟩ m n hsum ↦ ?_⟩
    · have hw0 : w.toList.length = 0 := hw
      rw [FreeMonoid.ext (List.length_eq_zero_iff.mp hw0)]; exact ⟨mkU u, rfl⟩
    · have h1 := congrArg (fun p : FreeMonoid Bool × ℤˣ ↦ p.1.toList.length) v.val_inv
      simp only [Prod.fst_mul, Prod.fst_one, FreeMonoid.toList_mul,
        FreeMonoid.toList_one, List.length_append, List.length_nil, hv] at h1
      change w.toList.length = 0; omega
    · have hwl : w.toList.length = m + n := hsum
      refine ⟨(FreeMonoid.ofList (w.toList.take m), 1), (FreeMonoid.ofList (w.toList.drop m), u),
        Prod.ext (FreeMonoid.ext (List.take_append_drop m w.toList).symm) (one_mul u).symm,
        by change (w.toList.take m).length = m; simp [List.length_take, hwl],
        by change (w.toList.drop m).length = n; simp [List.length_drop, hwl],
        fun ⟨w₁', u₁'⟩ ⟨w₂', u₂'⟩ hmul hm' _ ↦ ?_⟩
      have hw1l : w₁'.toList.length = m := hm'
      have hwl' : w.toList = w₁'.toList ++ w₂'.toList := by
        simpa [Prod.fst_mul, FreeMonoid.toList_mul] using
          congrArg (fun p : FreeMonoid Bool × ℤˣ ↦ p.1.toList) hmul
      have hu' : u = u₁' * u₂' := by simpa using congrArg Prod.snd hmul
      refine ⟨mkU u₁', Prod.ext (FreeMonoid.ext ?_) (one_mul u₁').symm,
        Prod.ext (FreeMonoid.ext ?_) (by change u₂' = u₁'⁻¹ * u; rw [hu', inv_mul_cancel_left])⟩
      · change w₁'.toList = w.toList.take m ++ []; simpa [hwl'] using (List.take_left' hw1l).symm
      · change w₂'.toList = [] ++ w.toList.drop m; simpa [hwl'] using (List.drop_left' hw1l).symm
  refine ⟨hnt, hG, fun v ↦ ⟨(FreeMonoid.ofList (List.replicate (Multiplicative.toAdd v) true), 1),
      by apply Multiplicative.toAdd.injective; exact List.length_replicate⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact (irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG _).mpr rfl
  · rintro ⟨w, u⟩ ha
    have hw1 : w.toList.length = 1 :=
      (irreducible_iff_size_eq_one_of_isGeneralizedOneMonoid hG (w, u)).mp ha
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hw1
    refine ⟨(FreeMonoid.of b, 1), ⟨b, rfl⟩, greenR_iff_exists_unit_right.mpr ⟨mkU u, ?_⟩⟩
    exact Prod.ext (by rw [FreeMonoid.ext hb]; exact (mul_one _).symm) (one_mul u).symm
  · rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ hR
    obtain ⟨g, hg⟩ := greenR_iff_exists_unit_right.mp hR
    have hlen := congrArg (fun p : FreeMonoid Bool × ℤˣ ↦ p.1.toList.length) hg
    simp only [Prod.fst_mul, FreeMonoid.toList_mul, List.length_append,
      FreeMonoid.toList_of, List.length_singleton] at hlen
    have hg1 : (g : FreeMonoid Bool × ℤˣ).1 = 1 :=
      FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl := FreeMonoid.of_injective (by simpa [hg1] using congrArg Prod.fst hg)
    rfl

end Witnesses

end Papers.arxiv_2403_18449
