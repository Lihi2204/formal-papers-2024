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

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Papers.arxiv_2403_18449.KMonoidBasics

/-!
# Right-Ideal Inverse Monoids and Thompson-Type Groups $\mathscr{G}(S)$ and $\mathscr{G}'(S)$

Formalizes Section 4 of Lawson and Vdovina, *Generalizations of free monoids* (`arXiv:2403.18449`):
- Decomposition of intersections of principal right ideals (`lem:nelson`).
- Finitely generated right ideals, right-ideal morphisms, $\mathsf{R}(S)$ (`RightIdealIso`,
  `lem:king`), essential elements ($T^e$, `EssentialPart T`), essential idempotents of
  $\mathsf{R}(S)$ (L840–845), and $\mathscr{G}(S)$ (`ThompsonGroupR`).
- Finite generalized prefix code bases (`lem:grimm`, `lem:intersection-projective`), projective
  right ideals, $\mathsf{P}(S)$ (`ProjRightIdealIso`), and $\mathscr{G}'(S)$ (`ThompsonGroupP`).

## Source correspondence

- `GenFree2.tex`:
  - `lem:nelson`: `exists_join_size_factor_of_mem_inter`, `rightPrincipal_inter_eq_biUnion`
  - `lem:king`: `instInverseMonoidRightIdealIso`
  - Unlabelled Lemma (L840–845): `isEssentialIdempotent_partialId_rightIdeal_iff`,
    `isEssentialIdempotent_partialId_finset_iff`
  - $\mathscr{G}(S)$: `ThompsonGroupR`, `instGroupThompsonGroupR`
  - `lem:grimm`: `exists_finset_gpc_inter_principal`
  - `lem:intersection-projective`: `exists_finset_gpc_inter`
  - $\mathsf{P}(S)$ and $\mathscr{G}'(S)$: `ProjRightIdealIso`,
    `instInverseMonoidProjRightIdealIso`, `ThompsonGroupP`, `instGroupThompsonGroupP`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18449

open InverseSemigroup

/-! ### 1. Intersection of Principal Right Ideals (`lem:nelson`) -/

section Nelson

/-- **Lemma `lem:nelson` (factorization part)**: in a $k$-monoid `(S, δ)`, every element
`c ∈ a S ∩ b S` factors as `c = d * t` with `d ∈ a S ∩ b S` and `size δ d = size δ a ⊔ size δ b`.
-/
theorem exists_join_size_factor_of_mem_inter {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {a b c : S} (hc : c ∈ rightPrincipal S a ∩ rightPrincipal S b) :
    ∃ d t : S, c = d * t ∧ d ∈ rightPrincipal S a ∩ rightPrincipal S b ∧
      size δ d = size δ a ⊔ size δ b := by
  rcases hc with ⟨⟨x, hcx⟩, ⟨y, hcy⟩⟩
  have hle_a : size δ a ≤ size δ c := fun i ↦ by rw [hcx, size_mul]; exact Nat.le_add_right _ _
  have hle_b : size δ b ≤ size δ c := fun i ↦ by rw [hcy, size_mul]; exact Nat.le_add_right _ _
  have hsum : size δ c = (size δ a ⊔ size δ b) + (size δ c - (size δ a ⊔ size δ b)) := by
    ext i; exact (Nat.add_sub_of_le (sup_le hle_a hle_b i)).symm
  obtain ⟨d, t, hcdt, hd, _⟩ := hδ.exists_mul hsum
  obtain ⟨u, hdu, _⟩ := levi_factor_of_isKMonoid hδ (hcdt.symm.trans hcx) (hd ▸ le_sup_left)
  obtain ⟨v, hdv, _⟩ := levi_factor_of_isKMonoid hδ (hcdt.symm.trans hcy) (hd ▸ le_sup_right)
  exact ⟨d, t, hcdt, ⟨⟨u, hdu⟩, ⟨v, hdv⟩⟩, hd⟩

/-- **Lemma `lem:nelson` (ideal decomposition)**: `a S ∩ b S` equals the union of `d S` over
`d ∈ a S ∩ b S` with `size δ d = size δ a ⊔ size δ b`. -/
theorem rightPrincipal_inter_eq_biUnion {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (a b : S) :
    rightPrincipal S a ∩ rightPrincipal S b =
      ⋃ d ∈ {d : S | d ∈ rightPrincipal S a ∩ rightPrincipal S b ∧
        size δ d = size δ a ⊔ size δ b}, rightPrincipal S d := by
  ext c; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hc ↦ ?_, fun ⟨d, ⟨hd, _⟩, hc⟩ ↦
    ⟨rightPrincipal_subset_of_mem hd.1 hc, rightPrincipal_subset_of_mem hd.2 hc⟩⟩
  obtain ⟨d, t, rfl, hd, hsz⟩ := exists_join_size_factor_of_mem_inter hδ hc
  exact ⟨d, ⟨hd, hsz⟩, ⟨t, rfl⟩⟩

end Nelson

/-! ### 2. Finitely Generated Right Ideals and the Inverse Monoid $\mathsf{R}(S)$ (`lem:king`) -/

section RightIdealIsoSection

/-- A subset $R \subseteq S$ is a *finitely generated right ideal* if $R = X S$ for some finite
$X \subseteq S$. -/
@[expose] def IsFinGenRightIdeal (S : Type*) [Monoid S] (R : Set S) : Prop :=
  ∃ X : Finset S, R = rightIdealSet S (X : Set S)

@[simp, grind =] theorem isFinGenRightIdeal_iff {S : Type*} [Monoid S] {R : Set S} :
    IsFinGenRightIdeal S R ↔ ∃ X : Finset S, R = rightIdealSet S (X : Set S) := Iff.rfl

theorem isFinGenRightIdeal_empty (S : Type*) [Monoid S] : IsFinGenRightIdeal S ∅ := ⟨∅, by simp⟩

theorem isFinGenRightIdeal_univ (S : Type*) [Monoid S] : IsFinGenRightIdeal S Set.univ :=
  ⟨{1}, by ext x; simp only [Finset.coe_singleton, rightIdealSet_singleton,
    mem_rightPrincipal_iff, Set.mem_univ, true_iff]; exact ⟨x, (one_mul x).symm⟩⟩

theorem isFinGenRightIdeal_rightPrincipal (S : Type*) [Monoid S] (a : S) :
    IsFinGenRightIdeal S (rightPrincipal S a) := ⟨{a}, by simp⟩

theorem IsFinGenRightIdeal.mul_mem {S : Type*} [Monoid S] {R : Set S}
    (hR : IsFinGenRightIdeal S R) {x : S} (hx : x ∈ R) (s : S) : x * s ∈ R := by
  obtain ⟨X, rfl⟩ := hR; exact mul_mem_rightIdealSet hx s

theorem IsFinGenRightIdeal.rightPrincipal_subset {S : Type*} [Monoid S] {R : Set S}
    (hR : IsFinGenRightIdeal S R) {x : S} (hx : x ∈ R) : rightPrincipal S x ⊆ R :=
  fun _ ⟨s, hs⟩ ↦ hs ▸ hR.mul_mem hx s

theorem IsFinGenRightIdeal.inter {S : Type*} [Monoid S] (hS : IsFinitelyAligned S)
    {R₁ R₂ : Set S} (h₁ : IsFinGenRightIdeal S R₁) (h₂ : IsFinGenRightIdeal S R₂) :
    IsFinGenRightIdeal S (R₁ ∩ R₂) := by
  classical
  obtain ⟨X, rfl⟩ := h₁; obtain ⟨Y, rfl⟩ := h₂
  have hpair : ∀ p : S × S, ∃ Z : Finset S,
      rightPrincipal S p.1 ∩ rightPrincipal S p.2 = rightIdealSet S (Z : Set S) := fun p ↦
    (hS p.1 p.2).elim (fun h0 ↦ ⟨∅, by simpa using h0⟩) id
  choose Z hZ using hpair
  refine ⟨(X ×ˢ Y).biUnion Z, Set.ext fun w ↦ ?_⟩
  simp only [Set.mem_inter_iff, mem_rightIdealSet_iff, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_product]
  constructor
  · rintro ⟨⟨x, hx, s, rfl⟩, ⟨y, hy, t, hyt⟩⟩
    obtain ⟨z, hz, r, hzr⟩ := (hZ (x, y)).subset ⟨⟨s, rfl⟩, ⟨t, hyt⟩⟩
    exact ⟨z, ⟨(x, y), ⟨hx, hy⟩, hz⟩, r, hzr⟩
  · rintro ⟨z, ⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩, r, rfl⟩
    have hw := (hZ (x, y)).superset ⟨z, hz, r, rfl⟩
    exact ⟨⟨x, hx, hw.1.choose, hw.1.choose_spec⟩, ⟨y, hy, hw.2.choose, hw.2.choose_spec⟩⟩

/-- A partial bijection `f : PartialPerm S` is a *right-ideal morphism* if its domain and range
are finitely generated right ideals and $f(a s) = f(a) s$ on `f.dom`. -/
@[expose] def IsRightIdealMorphism {S : Type*} [Monoid S] (f : PartialPerm S) : Prop :=
  IsFinGenRightIdeal S f.dom ∧ IsFinGenRightIdeal S f.ran ∧
    ∀ a ∈ f.dom, ∀ b ∈ f.toPEquiv a, ∀ s : S, a * s ∈ f.dom ∧ b * s ∈ f.toPEquiv (a * s)

@[simp, grind =] theorem isRightIdealMorphism_iff {S : Type*} [Monoid S] {f : PartialPerm S} :
    IsRightIdealMorphism f ↔
      IsFinGenRightIdeal S f.dom ∧ IsFinGenRightIdeal S f.ran ∧
        ∀ a ∈ f.dom, ∀ b ∈ f.toPEquiv a, ∀ s : S,
          a * s ∈ f.dom ∧ b * s ∈ f.toPEquiv (a * s) := Iff.rfl

theorem isRightIdealMorphism_partialId {S : Type*} [Monoid S] {R : Set S}
    (hR : IsFinGenRightIdeal S R) : IsRightIdealMorphism (PartialPerm.partialId R) := by
  refine ⟨by simpa [PartialPerm.dom_partialId] using hR,
    by simpa [PartialPerm.ran_partialId] using hR, fun a _ b hab s ↦ ?_⟩
  rcases PartialPerm.mem_toPEquiv_partialId_iff.mp hab with ⟨haR, rfl⟩
  have has := hR.mul_mem haR s
  exact ⟨by simpa [PartialPerm.dom_partialId] using has,
    PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨has, rfl⟩⟩

theorem isRightIdealMorphism_star {S : Type*} [Monoid S] {f : PartialPerm S}
    (hf : IsRightIdealMorphism f) : IsRightIdealMorphism (star f) := by
  refine ⟨by simpa [PartialPerm.dom_star] using hf.2.1,
    by simpa [PartialPerm.ran_star] using hf.1, fun b _ a hab s ↦ ?_⟩
  rw [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem] at hab
  have hbas := (hf.2.2 a (PartialPerm.mem_dom_iff.mpr ⟨b, hab⟩) b hab s).2
  exact ⟨PartialPerm.mem_dom_iff.mpr ⟨a * s, (PEquiv.mem_iff_mem f.toPEquiv).mpr hbas⟩,
    (PEquiv.mem_iff_mem f.toPEquiv).mpr hbas⟩

private noncomputable def optionToFinset {α : Type*} : Option α → Finset α
  | none => ∅
  | some a => {a}

private lemma mem_optionToFinset {α : Type*} {o : Option α} {a : α} :
    a ∈ optionToFinset o ↔ a ∈ o := by cases o <;> simp [optionToFinset, eq_comm]

/-- Image of `X S` (`X ⊆ f.dom`) under a right-ideal morphism `f` is generated by `f(X)`
(`θ(X S) = θ(X) S`, `GenFree2.tex` L808), preserving generalized prefix codes. -/
theorem isRightIdealMorphism_image_finset {S : Type*} [Monoid S]
    {f : PartialPerm S} (hf : IsRightIdealMorphism f)
    {X : Finset S} (hXsub : (X : Set S) ⊆ f.dom) :
    ∃ Y : Finset S,
      (IsGeneralizedPrefixCode (X : Set S) → IsGeneralizedPrefixCode (Y : Set S)) ∧
      {z : S | ∃ x ∈ rightIdealSet S (X : Set S), z ∈ f.toPEquiv x} =
        rightIdealSet S (Y : Set S) := by
  classical
  let Y : Finset S := X.biUnion (fun x ↦ optionToFinset (f.toPEquiv x))
  have hYmem : ∀ {y : S}, y ∈ Y ↔ ∃ x ∈ X, y ∈ f.toPEquiv x := fun {y} ↦ by
    simp only [Y, Finset.mem_biUnion, mem_optionToFinset]
  refine ⟨Y, fun hXgpc y₁ hy₁ y₂ hy₂ hne hcomp ↦ ?_, Set.ext fun z ↦ ?_⟩
  · obtain ⟨x₁, hx₁, hy₁x₁⟩ := hYmem.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨x₂, hx₂, hy₂x₂⟩ := hYmem.mp (Finset.mem_coe.mp hy₂)
    obtain ⟨s₁, s₂, hs⟩ := isComparable_iff.mp hcomp
    have hs₁ := (hf.2.2 x₁ (hXsub hx₁) y₁ hy₁x₁ s₁).2
    have hs₂ := (hf.2.2 x₂ (hXsub hx₂) y₂ hy₂x₂ s₂).2
    obtain rfl := isGeneralizedPrefixCode_iff.mp hXgpc x₁ hx₁ x₂ hx₂
      (isComparable_iff.mpr ⟨s₁, s₂, f.toPEquiv.inj hs₁ (hs ▸ hs₂)⟩)
    exact hne (Option.some.inj ((Option.mem_def.mp hy₁x₁).symm.trans (Option.mem_def.mp hy₂x₂)))
  · simp only [Set.mem_ofPred_eq, mem_rightIdealSet_iff, Finset.mem_coe, hYmem]
    constructor
    · rintro ⟨_, ⟨x, hx, s, rfl⟩, hzw⟩
      obtain ⟨b, hbx⟩ := PartialPerm.mem_dom_iff.mp (hXsub hx)
      exact ⟨b, ⟨x, hx, hbx⟩, s, Option.some.inj ((Option.mem_def.mp hzw).symm.trans
        (Option.mem_def.mp (hf.2.2 x (hXsub hx) b hbx s).2))⟩
    · rintro ⟨b, ⟨x, hx, hbx⟩, s, rfl⟩
      exact ⟨x * s, ⟨x, hx, s, rfl⟩, (hf.2.2 x (hXsub hx) b hbx s).2⟩

private lemma dom_mul_eq_image_star {S : Type*} (f g : PartialPerm S) :
    (f * g).dom = {x : S | ∃ y ∈ f.ran ∩ g.dom, x ∈ (star f).toPEquiv y} := by
  ext x; simp only [PartialPerm.mem_dom_mul_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
    PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem]
  exact ⟨fun ⟨y, hyx, hy⟩ ↦ ⟨y, ⟨PartialPerm.mem_ran_iff.mpr ⟨x, hyx⟩, hy⟩, hyx⟩,
    fun ⟨y, ⟨_, hy⟩, hyx⟩ ↦ ⟨y, hyx, hy⟩⟩

private lemma isFinGenRightIdeal_dom_mul {S : Type*} [Monoid S] (hS : IsFinitelyAligned S)
    {f g : PartialPerm S} (hf : IsRightIdealMorphism f) (hg : IsRightIdealMorphism g) :
    IsFinGenRightIdeal S (f * g).dom := by
  obtain ⟨Z, hZ⟩ := hf.2.1.inter hS hg.1
  obtain ⟨W, _, hW⟩ := isRightIdealMorphism_image_finset (isRightIdealMorphism_star hf)
    (fun z hz ↦ by rw [PartialPerm.dom_star]; exact (hZ ▸ subset_rightIdealSet hz).1)
  exact ⟨W, by rw [dom_mul_eq_image_star, hZ, hW]⟩

theorem isRightIdealMorphism_mul {S : Type*} [Monoid S] (hS : IsFinitelyAligned S)
    {f g : PartialPerm S} (hf : IsRightIdealMorphism f) (hg : IsRightIdealMorphism g) :
    IsRightIdealMorphism (f * g) := by
  refine ⟨isFinGenRightIdeal_dom_mul hS hf hg, ?_, fun a _ c hac s ↦ ?_⟩
  · have hran : (f * g).ran = PartialPerm.dom (star g * star f) := by
      rw [← PartialPerm.dom_star, star_mul]
    rw [hran]
    exact isFinGenRightIdeal_dom_mul hS (isRightIdealMorphism_star hg)
      (isRightIdealMorphism_star hf)
  · rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hac; obtain ⟨b, hab, hbc⟩ := hac
    have hcomp : c * s ∈ (f * g).toPEquiv (a * s) := (PEquiv.mem_trans _ _ _ _).mpr
      ⟨b * s, (hf.2.2 a (PartialPerm.mem_dom_iff.mpr ⟨b, hab⟩) b hab s).2,
        (hg.2.2 b (PartialPerm.mem_dom_iff.mpr ⟨c, hbc⟩) c hbc s).2⟩
    exact ⟨PartialPerm.mem_dom_iff.mpr ⟨c * s, hcomp⟩, hcomp⟩

/-- The inverse monoid $\mathsf{R}(S)$ of isomorphisms between finitely generated right ideals of
a finitely aligned monoid $S$. -/
@[ext] structure RightIdealIso (S : Type*) [Monoid S] (_hS : IsFinitelyAligned S) where
  /-- The underlying partial bijection on `S`. -/
  toPartialPerm : PartialPerm S
  /-- Proof that `toPartialPerm` is a right-ideal morphism. -/
  isRightIdealMorphism : IsRightIdealMorphism toPartialPerm

section RightIdealIsoAPI
variable {S : Type*} [Monoid S] {hS : IsFinitelyAligned S}

instance instCoeOutRightIdealIso : CoeOut (RightIdealIso S hS) (PartialPerm S) :=
  ⟨RightIdealIso.toPartialPerm⟩
instance instMulRightIdealIso : Mul (RightIdealIso S hS) :=
  ⟨fun f g ↦ ⟨f.1 * g.1, isRightIdealMorphism_mul hS f.2 g.2⟩⟩
noncomputable instance instOneRightIdealIso : One (RightIdealIso S hS) :=
  ⟨⟨PartialPerm.partialId Set.univ, isRightIdealMorphism_partialId (isFinGenRightIdeal_univ S)⟩⟩
noncomputable instance instZeroRightIdealIso : Zero (RightIdealIso S hS) :=
  ⟨⟨PartialPerm.partialId ∅, isRightIdealMorphism_partialId (isFinGenRightIdeal_empty S)⟩⟩
instance instStarRightIdealIso : Star (RightIdealIso S hS) :=
  ⟨fun f ↦ ⟨star f.1, isRightIdealMorphism_star f.2⟩⟩

@[simp, grind =] lemma RightIdealIso.toPartialPerm_mul (f g : RightIdealIso S hS) :
    (f * g).toPartialPerm = f.toPartialPerm * g.toPartialPerm := rfl
@[simp, grind =] lemma RightIdealIso.toPartialPerm_one :
    (1 : RightIdealIso S hS).toPartialPerm = PartialPerm.partialId Set.univ := rfl
@[simp, grind =] lemma RightIdealIso.toPartialPerm_zero :
    (0 : RightIdealIso S hS).toPartialPerm = PartialPerm.partialId ∅ := rfl
@[simp, grind =] lemma RightIdealIso.toPartialPerm_star (f : RightIdealIso S hS) :
    (star f).toPartialPerm = star f.toPartialPerm := rfl

lemma partialId_univ_mul_partialPerm {X : Type*} (f : PartialPerm X) :
    PartialPerm.partialId Set.univ * f = f := PartialPerm.ext_mem_iff fun _ _ ↦ by
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_univ, true_and]; exact ⟨fun ⟨_, hz, hy⟩ ↦ hz ▸ hy, fun hy ↦ ⟨_, rfl, hy⟩⟩

lemma partialPerm_mul_partialId_univ {X : Type*} (f : PartialPerm X) :
    f * PartialPerm.partialId Set.univ = f := PartialPerm.ext_mem_iff fun _ _ ↦ by
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_univ, true_and]; exact ⟨fun ⟨_, hz, hy⟩ ↦ hy ▸ hz, fun hy ↦ ⟨_, hy, rfl⟩⟩

lemma partialId_empty_mul_partialPerm {X : Type*} (f : PartialPerm X) :
    PartialPerm.partialId ∅ * f = PartialPerm.partialId ∅ := PartialPerm.ext_mem_iff fun _ _ ↦ by
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_empty_iff_false, false_and, exists_false]

lemma partialPerm_mul_partialId_empty {X : Type*} (f : PartialPerm X) :
    f * PartialPerm.partialId ∅ = PartialPerm.partialId ∅ := PartialPerm.ext_mem_iff fun _ _ ↦ by
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.mem_toPEquiv_partialId_iff,
    Set.mem_empty_iff_false, false_and, and_false, exists_false]

/-- **Lemma `lem:king`**: $\mathsf{R}(S)$ (`RightIdealIso S hS`) is an inverse monoid. -/
noncomputable instance instInverseMonoidRightIdealIso : InverseMonoid (RightIdealIso S hS) where
  mul_assoc a b c := RightIdealIso.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := RightIdealIso.ext (partialId_univ_mul_partialPerm a.1)
  mul_one a := RightIdealIso.ext (partialPerm_mul_partialId_univ a.1)
  star_involutive a := RightIdealIso.ext (star_star a.1)
  star_mul a b := RightIdealIso.ext (star_mul a.1 b.1)
  mul_star_mul_self a := RightIdealIso.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent {e f} he hf := RightIdealIso.ext (InverseSemigroup.comm_of_idempotent
    (congrArg RightIdealIso.toPartialPerm he) (congrArg RightIdealIso.toPartialPerm hf))

/-- Partial identity element of `RightIdealIso S hS` supported on `R`. -/
@[expose] noncomputable def partialIdRightIdeal (hS : IsFinitelyAligned S) {R : Set S}
    (hR : IsFinGenRightIdeal S R) : RightIdealIso S hS :=
  ⟨PartialPerm.partialId R, isRightIdealMorphism_partialId hR⟩

@[simp, grind =] lemma toPartialPerm_partialIdRightIdeal (hS : IsFinitelyAligned S) {R : Set S}
    (hR : IsFinGenRightIdeal S R) :
    (partialIdRightIdeal hS hR).toPartialPerm = PartialPerm.partialId R := rfl

lemma mem_idempotents_rightIdealIso_iff {e : RightIdealIso S hS} :
    e ∈ InverseSemigroup.idempotents (RightIdealIso S hS) ↔
      e.toPartialPerm = PartialPerm.partialId e.toPartialPerm.dom := by
  rw [InverseSemigroup.mem_idempotents_iff, RightIdealIso.ext_iff,
    RightIdealIso.toPartialPerm_mul, ← InverseSemigroup.mem_idempotents_iff,
    PartialPerm.mem_idempotents_iff_eq_partialId]

lemma partialIdRightIdeal_mem_idempotents {R : Set S} (hR : IsFinGenRightIdeal S R) :
    partialIdRightIdeal hS hR ∈ InverseSemigroup.idempotents (RightIdealIso S hS) :=
  mem_idempotents_rightIdealIso_iff.mpr (by simp [PartialPerm.dom_partialId])

end RightIdealIsoAPI
end RightIdealIsoSection

/-! ### 3. Essential Idempotents, Essential Part $T^e$, and $\mathscr{G}(S)$ -/

section EssentialPartSection

/-- A monoid with `0` has an *absorbing zero* if `0 * a = 0` and `a * 0 = 0` for all `a`. -/
class HasAbsorbingZero (T : Type*) [Mul T] [Zero T] : Prop where
  /-- Left absorption by zero. -/
  zero_mul : ∀ a : T, 0 * a = 0
  /-- Right absorption by zero. -/
  mul_zero : ∀ a : T, a * 0 = 0

theorem star_zero_of_hasAbsorbingZero {T : Type*} [InverseSemigroup T] [Zero T]
    [HasAbsorbingZero T] : star (0 : T) = 0 := by
  calc star (0 : T) = star (0 : T) * star (star (0 : T)) * star (0 : T) :=
        (InverseSemigroup.mul_star_mul_self (star (0 : T))).symm
    _ = 0 := by rw [star_star, HasAbsorbingZero.mul_zero, HasAbsorbingZero.zero_mul]

theorem one_ne_zero_of_nontrivial {T : Type*} [Monoid T] [Zero T] [HasAbsorbingZero T]
    [Nontrivial T] : (1 : T) ≠ 0 := fun h10 ↦ by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact hab (by rw [← one_mul a, h10, HasAbsorbingZero.zero_mul, ← one_mul b, h10,
    HasAbsorbingZero.zero_mul])

instance instHasAbsorbingZeroRightIdealIso {S : Type*} [Monoid S]
    {hS : IsFinitelyAligned S} : HasAbsorbingZero (RightIdealIso S hS) where
  zero_mul a := RightIdealIso.ext (partialId_empty_mul_partialPerm a.1)
  mul_zero a := RightIdealIso.ext (partialPerm_mul_partialId_empty a.1)

instance instNontrivialRightIdealIso {S : Type*} [Monoid S]
    {hS : IsFinitelyAligned S} : Nontrivial (RightIdealIso S hS) :=
  ⟨⟨1, 0, fun h ↦ by
    have := congrArg (fun x : RightIdealIso S hS ↦ x.toPartialPerm.dom) h
    simp [PartialPerm.dom_partialId] at this⟩⟩

/-- A nonzero idempotent $e$ is *essential* if $e f \neq 0$ for every nonzero idempotent $f$. -/
@[expose] def IsEssentialIdempotent {T : Type*} [InverseSemigroup T] [Zero T] (e : T) : Prop :=
  e ∈ idempotents T ∧ e ≠ 0 ∧ ∀ f ∈ idempotents T, f ≠ 0 → e * f ≠ 0

@[simp, grind =] theorem isEssentialIdempotent_iff {T : Type*} [InverseSemigroup T] [Zero T]
    {e : T} : IsEssentialIdempotent e ↔
      e ∈ idempotents T ∧ e ≠ 0 ∧ ∀ f ∈ idempotents T, f ≠ 0 → e * f ≠ 0 := Iff.rfl

/-- An element $a$ is *essential* if both $a^* a$ and $a a^*$ are essential idempotents. -/
@[expose] def IsEssentialElement {T : Type*} [InverseSemigroup T] [Zero T] (a : T) : Prop :=
  IsEssentialIdempotent (star a * a) ∧ IsEssentialIdempotent (a * star a)

@[simp, grind =] theorem isEssentialElement_iff {T : Type*} [InverseSemigroup T] [Zero T]
    {a : T} : IsEssentialElement a ↔
      IsEssentialIdempotent (star a * a) ∧ IsEssentialIdempotent (a * star a) := Iff.rfl

private theorem isEssentialIdempotent_conj {T : Type*} [InverseSemigroup T] [Zero T]
    [HasAbsorbingZero T] {e c : T} (he : IsEssentialIdempotent e) (hc : IsEssentialElement c) :
    IsEssentialIdempotent (star c * e * c) := by
  have hc_idem := mul_star_self_mem_idempotents c
  have hsc_idem := star_mul_self_mem_idempotents c
  have hcomm1 := InverseSemigroup.comm_of_idempotent he.1 hc_idem
  refine ⟨InverseSemigroup.conj_mem_idempotents c he.1, fun h0 ↦ ?_, fun f hf hf0 h0 ↦ ?_⟩
  · exact he.2.2 (c * star c) hc_idem hc.2.2.1 <| by
      calc e * (c * star c) = e * (c * star c * (c * star c)) := by
            rw [mem_idempotents_iff.mp hc_idem]
        _ = c * (star c * e * c) * star c := by rw [← mul_assoc, hcomm1]; simp only [mul_assoc]
        _ = 0 := by rw [h0, HasAbsorbingZero.mul_zero, HasAbsorbingZero.zero_mul]
  · have hcf0 : c * f * star c ≠ 0 := fun h0' ↦ hc.1.2.2 f hf hf0 <| by
      calc (star c * c) * f = (star c * c) * (star c * c) * f := by
            rw [mem_idempotents_iff.mp hsc_idem]
        _ = star c * (c * f * star c) * c := by
            rw [mul_assoc, InverseSemigroup.comm_of_idempotent hsc_idem hf]; simp only [mul_assoc]
        _ = 0 := by rw [h0', HasAbsorbingZero.mul_zero, HasAbsorbingZero.zero_mul]
    have hcf_idem : c * f * star c ∈ idempotents T := by
      simpa only [star_star] using InverseSemigroup.conj_mem_idempotents (star c) hf
    exact he.2.2 (c * f * star c) hcf_idem hcf0 <| by
      calc e * (c * f * star c) = e * ((c * star c) * (c * f * star c)) := by
            simp only [← mul_assoc, InverseSemigroup.mul_star_mul_self c]
        _ = c * ((star c * e * c) * f) * star c := by
            rw [← mul_assoc, hcomm1]; simp only [mul_assoc]
        _ = 0 := by rw [h0, HasAbsorbingZero.mul_zero, HasAbsorbingZero.zero_mul]

theorem isEssentialElement_star {T : Type*} [InverseSemigroup T] [Zero T] {a : T}
    (ha : IsEssentialElement a) : IsEssentialElement (star a) := by
  simpa only [IsEssentialElement, star_star, and_comm] using ha

theorem isEssentialElement_mul {T : Type*} [InverseSemigroup T] [Zero T] [HasAbsorbingZero T]
    {a b : T} (ha : IsEssentialElement a) (hb : IsEssentialElement b) :
    IsEssentialElement (a * b) :=
  ⟨by simpa [star_mul, mul_assoc] using isEssentialIdempotent_conj ha.1 hb,
   by simpa [star_mul, mul_assoc] using
     isEssentialIdempotent_conj hb.2 (isEssentialElement_star ha)⟩

theorem isEssentialElement_one {T : Type*} [InverseMonoid T] [Zero T] [HasAbsorbingZero T]
    [Nontrivial T] : IsEssentialElement (1 : T) := by
  have h1 : IsEssentialIdempotent (1 : T) :=
    ⟨mul_one (1 : T), one_ne_zero_of_nontrivial, fun f _ hf0 ↦ by simpa using hf0⟩
  have hs1 : star (1 : T) = 1 := star_eq_self_of_mem_idempotents (mul_one (1 : T))
  exact ⟨by simpa [hs1] using h1, by simpa [hs1] using h1⟩

/-- The *essential part* $T^e$ of an inverse monoid $T$ with zero. -/
@[expose] def EssentialPart (T : Type*) [InverseMonoid T] [Zero T] : Type _ :=
  {a : T // IsEssentialElement a}

section EssentialPartAPI
variable {T : Type*} [InverseMonoid T] [Zero T]

instance instCoeOutEssentialPart : CoeOut (EssentialPart T) T := ⟨Subtype.val⟩
@[ext] theorem EssentialPart.ext {a b : EssentialPart T} (h : (a : T) = (b : T)) : a = b :=
  Subtype.ext h
lemma EssentialPart.coe_mk (a : T) (ha : IsEssentialElement a) :
    ((⟨a, ha⟩ : EssentialPart T) : T) = a := rfl
instance instStarEssentialPart : Star (EssentialPart T) :=
  ⟨fun a ↦ ⟨star a.1, isEssentialElement_star a.2⟩⟩
@[simp, grind =] lemma EssentialPart.coe_star (a : EssentialPart T) :
    ((star a : EssentialPart T) : T) = star (a : T) := rfl

section WithAbsorbingZero
variable [HasAbsorbingZero T]

instance instMulEssentialPart : Mul (EssentialPart T) :=
  ⟨fun a b ↦ ⟨a.1 * b.1, isEssentialElement_mul a.2 b.2⟩⟩
@[simp, grind =] lemma EssentialPart.coe_mul (a b : EssentialPart T) :
    ((a * b : EssentialPart T) : T) = (a : T) * (b : T) := rfl
instance instInverseSemigroupEssentialPart : InverseSemigroup (EssentialPart T) where
  mul_assoc a b c := EssentialPart.ext (mul_assoc a.1 b.1 c.1)
  star_involutive a := EssentialPart.ext (star_star a.1)
  star_mul a b := EssentialPart.ext (star_mul a.1 b.1)
  mul_star_mul_self a := EssentialPart.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent he hf := EssentialPart.ext (InverseSemigroup.comm_of_idempotent
    (congrArg Subtype.val he) (congrArg Subtype.val hf))

lemma mem_idempotents_essentialPart_iff {e : EssentialPart T} :
    e ∈ idempotents (EssentialPart T) ↔ (e : T) ∈ idempotents T := by
  rw [mem_idempotents_iff, mem_idempotents_iff, EssentialPart.ext_iff, EssentialPart.coe_mul]

section WithNontrivial
variable [Nontrivial T]

instance instOneEssentialPart : One (EssentialPart T) := ⟨⟨1, isEssentialElement_one⟩⟩
@[simp, grind =] lemma EssentialPart.coe_one : ((1 : EssentialPart T) : T) = 1 := rfl
instance instInverseMonoidEssentialPart : InverseMonoid (EssentialPart T) where
  one_mul a := EssentialPart.ext (one_mul a.1)
  mul_one a := EssentialPart.ext (mul_one a.1)
instance instNonemptyEssentialPart : Nonempty (EssentialPart T) := ⟨1⟩

end WithNontrivial
end WithAbsorbingZero
end EssentialPartAPI

/-- **Unlabelled Lemma (`GenFree2.tex` L840–845)**: `partialId R` is an essential idempotent of
$\mathsf{R}(S)$ if and only if `R` is an essential right ideal. -/
theorem isEssentialIdempotent_partialId_rightIdeal_iff {S : Type*} [Monoid S]
    (hS : IsFinitelyAligned S) {R : Set S} (hR : IsFinGenRightIdeal S R) :
    IsEssentialIdempotent (partialIdRightIdeal hS hR) ↔ IsEssentialRightIdeal R := by
  rw [isEssentialIdempotent_iff, isEssentialRightIdeal_iff]
  refine ⟨fun ⟨_, _, hmul⟩ ↦ ⟨fun x hx s ↦ hR.mul_mem hx s, fun a ↦ ?_⟩, fun ⟨_, hess⟩ ↦ ?_⟩
  · let fa := partialIdRightIdeal hS (isFinGenRightIdeal_rightPrincipal S a)
    have hfa_ne : fa ≠ 0 := fun h0 ↦ by
      have hdom := congrArg (fun x : RightIdealIso S hS ↦ x.toPartialPerm.dom) h0
      simp only [fa, toPartialPerm_partialIdRightIdeal, RightIdealIso.toPartialPerm_zero,
        PartialPerm.dom_partialId] at hdom
      exact (hdom ▸ self_mem_rightPrincipal S a : a ∈ (∅ : Set S))
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hmul fa (partialIdRightIdeal_mem_idempotents _) hfa_ne (RightIdealIso.ext ?_)
    have hfa_p : fa.toPartialPerm = PartialPerm.partialId (rightPrincipal S a) := rfl
    rw [RightIdealIso.toPartialPerm_mul, toPartialPerm_partialIdRightIdeal, hfa_p,
      RightIdealIso.toPartialPerm_zero, PartialPerm.partialId_mul_partialId, Set.inter_comm, hemp]
  · refine ⟨partialIdRightIdeal_mem_idempotents hR, fun h0 ↦ ?_, fun f hf hf0 h0 ↦ ?_⟩
    · have hdom := congrArg (fun x : RightIdealIso S hS ↦ x.toPartialPerm.dom) h0
      simp only [toPartialPerm_partialIdRightIdeal, RightIdealIso.toPartialPerm_zero,
        PartialPerm.dom_partialId] at hdom
      obtain ⟨z, hz⟩ := hess 1; rw [hdom] at hz; exact hz.2
    · have hfdom_ne : f.toPartialPerm.dom.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hf0 (RightIdealIso.ext (by rw [mem_idempotents_rightIdealIso_iff.mp hf, hemp]; rfl))
      obtain ⟨a, ha⟩ := hfdom_ne; obtain ⟨z, hz⟩ := hess a
      have hdom := congrArg (fun x : RightIdealIso S hS ↦ x.toPartialPerm.dom) h0
      rw [RightIdealIso.toPartialPerm_mul, toPartialPerm_partialIdRightIdeal,
        mem_idempotents_rightIdealIso_iff.mp hf, PartialPerm.partialId_mul_partialId,
        RightIdealIso.toPartialPerm_zero, PartialPerm.dom_partialId,
        PartialPerm.dom_partialId] at hdom
      exact (hdom ▸ (⟨hz.2, f.2.1.rightPrincipal_subset ha hz.1⟩ :
        z ∈ R ∩ f.toPartialPerm.dom) : z ∈ (∅ : Set S))

/-- **Unlabelled Lemma (`GenFree2.tex` L840–845, Finset form)**: `partialId (X S)` is an
essential idempotent of $\mathsf{R}(S)$ iff every element of $S$ is dependent on `X`. -/
theorem isEssentialIdempotent_partialId_finset_iff {S : Type*} [Monoid S]
    (hS : IsFinitelyAligned S) (X : Finset S) :
    IsEssentialIdempotent (partialIdRightIdeal hS ⟨X, rfl⟩) ↔
      ∀ a : S, IsDependentOn a (X : Set S) :=
  (isEssentialIdempotent_partialId_rightIdeal_iff hS ⟨X, rfl⟩).trans
    isEssentialRightIdeal_rightIdealSet_iff

theorem isEssentialElement_rightIdealIso_iff {S : Type*} [Monoid S]
    {hS : IsFinitelyAligned S} {f : RightIdealIso S hS} :
    IsEssentialElement f ↔
      IsEssentialRightIdeal f.toPartialPerm.dom ∧ IsEssentialRightIdeal f.toPartialPerm.ran := by
  have hran : star f * f = partialIdRightIdeal hS f.2.2.1 :=
    RightIdealIso.ext (PartialPerm.star_mul_self_eq_partialId_ran f.1)
  have hdom : f * star f = partialIdRightIdeal hS f.2.1 :=
    RightIdealIso.ext (PartialPerm.mul_star_self_eq_partialId_dom f.1)
  rw [isEssentialElement_iff, hran, hdom,
    isEssentialIdempotent_partialId_rightIdeal_iff hS f.2.2.1,
    isEssentialIdempotent_partialId_rightIdeal_iff hS f.2.1, and_comm]

/-- The Thompson-type group $\mathscr{G}(S) = \mathsf{R}(S)^e / \sigma$. -/
@[expose] def ThompsonGroupR (S : Type*) [Monoid S] (hS : IsFinitelyAligned S) : Type _ :=
  MaxGroupQuotient (EssentialPart (RightIdealIso S hS))

noncomputable instance instGroupThompsonGroupR (S : Type*) [Monoid S]
    (hS : IsFinitelyAligned S) : Group (ThompsonGroupR S hS) :=
  inferInstanceAs (Group (MaxGroupQuotient (EssentialPart (RightIdealIso S hS))))

end EssentialPartSection

/-! ### 4. Generalized Prefix Code Intersections (`lem:grimm`, `lem:intersection-projective`) -/

section GrimmAndProjectiveIntersections

/-- **Lemma `lem:grimm`**: in a finitely aligned $k$-monoid `(S, δ)`, any nonempty intersection
`a S ∩ b S` is generated by a finite generalized prefix code `D` of uniform size
`size δ a ⊔ size δ b`. -/
theorem exists_finset_gpc_inter_principal {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {a b : S} (hne : (rightPrincipal S a ∩ rightPrincipal S b).Nonempty) :
    ∃ D : Finset S, IsGeneralizedPrefixCode (D : Set S) ∧
      rightPrincipal S a ∩ rightPrincipal S b = rightIdealSet S (D : Set S) ∧
      ∀ d ∈ D, size δ d = size δ a ⊔ size δ b := by
  classical
  obtain ⟨X, hX⟩ := (hS a b).resolve_left (fun hemp ↦ hne.ne_empty hemp)
  have hmem : ∀ x ∈ X, ∃ d t : S, x = d * t ∧
      d ∈ rightPrincipal S a ∩ rightPrincipal S b ∧ size δ d = size δ a ⊔ size δ b :=
    fun x hx ↦ exists_join_size_factor_of_mem_inter hδ (hX ▸ subset_rightIdealSet hx)
  let dx : S → S := fun x ↦ if h : x ∈ X then Classical.choose (hmem x h) else a
  let D : Finset S := X.image dx
  have hDspec : ∀ d ∈ D, d ∈ rightPrincipal S a ∩ rightPrincipal S b ∧
      size δ d = size δ a ⊔ size δ b := fun d hd ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    simpa [dx, hx] using (Classical.choose_spec (hmem x hx)).choose_spec.2
  refine ⟨D, isGeneralizedPrefixCode_iff.mpr fun d₁ hd₁ d₂ hd₂ hcomp ↦ ?_,
    Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, fun d hd ↦ (hDspec d hd).2⟩
  · obtain ⟨_, _, huv⟩ := isComparable_iff.mp hcomp
    exact (eq_of_mul_eq_of_size_eq hδ huv ((hDspec d₁ hd₁).2.trans (hDspec d₂ hd₂).2.symm)).1
  · rw [hX, mem_rightIdealSet_iff] at hz; obtain ⟨x, hx, s, rfl⟩ := hz
    have hspec := Classical.choose_spec (hmem x hx); have hx' : x ∈ X := Finset.mem_coe.mp hx
    refine ⟨dx x, Finset.mem_coe.mpr (Finset.mem_image_of_mem dx hx'),
      Classical.choose hspec * s, ?_⟩
    rw [← mul_assoc]; simp only [dx, hx', ↓reduceDIte]; rw [← (Classical.choose_spec hspec).1]
  · obtain ⟨d, hd, s, rfl⟩ := hz; obtain ⟨hda, hdb⟩ := (hDspec d (Finset.mem_coe.mp hd)).1
    exact ⟨rightPrincipal_subset_of_mem hda (mul_mem_rightPrincipal S d s),
      rightPrincipal_subset_of_mem hdb (mul_mem_rightPrincipal S d s)⟩

/-- **Lemma `lem:intersection-projective`**: in a finitely aligned $k$-monoid `(S, δ)`, the
intersection of two right ideals generated by finite generalized prefix codes is generated by a
finite generalized prefix code. -/
theorem exists_finset_gpc_inter {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {X Y : Finset S} (hX : IsGeneralizedPrefixCode (X : Set S))
    (hY : IsGeneralizedPrefixCode (Y : Set S)) :
    ∃ Z : Finset S, IsGeneralizedPrefixCode (Z : Set S) ∧
      rightIdealSet S (X : Set S) ∩ rightIdealSet S (Y : Set S) =
        rightIdealSet S (Z : Set S) := by
  classical
  let joinSet : S × S → Finset S := fun p ↦
    if h : (rightPrincipal S p.1 ∩ rightPrincipal S p.2).Nonempty then
      Classical.choose (exists_finset_gpc_inter_principal hδ hS h) else ∅
  have hjoinSet_gpc : ∀ p : S × S, IsGeneralizedPrefixCode (joinSet p : Set S) := fun p ↦ by
    dsimp only [joinSet]; split_ifs with h
    · exact (Classical.choose_spec (exists_finset_gpc_inter_principal hδ hS h)).1
    · intro _ hx; simp at hx
  have hjoinSet_eq : ∀ p : S × S,
      rightPrincipal S p.1 ∩ rightPrincipal S p.2 = rightIdealSet S (joinSet p : Set S) :=
    fun p ↦ by
      dsimp only [joinSet]; split_ifs with h
      · exact (Classical.choose_spec (exists_finset_gpc_inter_principal hδ hS h)).2.1
      · rw [Finset.coe_empty, rightIdealSet_empty]; exact Set.not_nonempty_iff_eq_empty.mp h
  let Z : Finset S := (X ×ˢ Y).biUnion joinSet
  refine ⟨Z, isGeneralizedPrefixCode_iff.mpr fun z₁ hz₁ z₂ hz₂ hcomp ↦ ?_, Set.ext fun w ↦ ?_⟩
  · simp only [Z, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_product] at hz₁ hz₂
    obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, hz₁'⟩ := hz₁; obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hz₂'⟩ := hz₂
    have hz₁_mem := (hjoinSet_eq (x₁, y₁)).superset (subset_rightIdealSet (Finset.mem_coe.mpr hz₁'))
    have hz₂_mem := (hjoinSet_eq (x₂, y₂)).superset (subset_rightIdealSet (Finset.mem_coe.mpr hz₂'))
    obtain ⟨u₁, u₂, huv⟩ := isComparable_iff.mp hcomp
    obtain ⟨s₁, hs₁⟩ := hz₁_mem.1; obtain ⟨s₂, hs₂⟩ := hz₂_mem.1
    obtain ⟨t₁, ht₁⟩ := hz₁_mem.2; obtain ⟨t₂, ht₂⟩ := hz₂_mem.2
    obtain rfl := isGeneralizedPrefixCode_iff.mp hX x₁ hx₁ x₂ hx₂
      (isComparable_iff.mpr ⟨s₁ * u₁, s₂ * u₂, by rw [← mul_assoc, ← hs₁, ← mul_assoc, ← hs₂, huv]⟩)
    obtain rfl := isGeneralizedPrefixCode_iff.mp hY y₁ hy₁ y₂ hy₂
      (isComparable_iff.mpr ⟨t₁ * u₁, t₂ * u₂, by rw [← mul_assoc, ← ht₁, ← mul_assoc, ← ht₂, huv]⟩)
    exact isGeneralizedPrefixCode_iff.mp (hjoinSet_gpc (x₁, y₁)) z₁ hz₁' z₂ hz₂' hcomp
  · simp only [Set.mem_inter_iff, mem_rightIdealSet_iff, Finset.mem_coe, Z, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨x, hx, s, rfl⟩, ⟨y, hy, t, hyt⟩⟩
      obtain ⟨z, hz, r, hzr⟩ := (hjoinSet_eq (x, y)).subset ⟨⟨s, rfl⟩, ⟨t, hyt⟩⟩
      exact ⟨z, ⟨(x, y), ⟨hx, hy⟩, hz⟩, r, hzr⟩
    · rintro ⟨z, ⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩, r, rfl⟩
      have hw := (hjoinSet_eq (x, y)).superset ⟨z, hz, r, rfl⟩
      exact ⟨⟨x, hx, hw.1.choose, hw.1.choose_spec⟩, ⟨y, hy, hw.2.choose, hw.2.choose_spec⟩⟩

end GrimmAndProjectiveIntersections

/-! ### 5. Projective Right Ideals, $\mathsf{P}(S)$, and $\mathscr{G}'(S)$ -/

section ProjRightIdealIsoSection

/-- A subset $R \subseteq S$ is a *projective right ideal* if $R = X S$ for some finite generalized
prefix code $X \subseteq S$. -/
@[expose] def IsProjRightIdeal (S : Type*) [Monoid S] (R : Set S) : Prop :=
  ∃ X : Finset S, IsGeneralizedPrefixCode (X : Set S) ∧ R = rightIdealSet S (X : Set S)

@[simp, grind =] theorem isProjRightIdeal_iff {S : Type*} [Monoid S] {R : Set S} :
    IsProjRightIdeal S R ↔
      ∃ X : Finset S, IsGeneralizedPrefixCode (X : Set S) ∧ R = rightIdealSet S (X : Set S) :=
  Iff.rfl

theorem IsProjRightIdeal.isFinGenRightIdeal {S : Type*} [Monoid S] {R : Set S}
    (hR : IsProjRightIdeal S R) : IsFinGenRightIdeal S R := ⟨hR.choose, hR.choose_spec.2⟩

theorem isProjRightIdeal_empty (S : Type*) [Monoid S] : IsProjRightIdeal S ∅ :=
  ⟨∅, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), by simp⟩

theorem isProjRightIdeal_univ (S : Type*) [Monoid S] : IsProjRightIdeal S Set.univ :=
  ⟨{1}, fun x hx y hy hne _ ↦ hne (by simp_all), by
    ext x; simp only [Finset.coe_singleton, rightIdealSet_singleton, mem_rightPrincipal_iff,
      Set.mem_univ, true_iff]; exact ⟨x, (one_mul x).symm⟩⟩

theorem isProjRightIdeal_rightPrincipal (S : Type*) [Monoid S] (a : S) :
    IsProjRightIdeal S (rightPrincipal S a) :=
  ⟨{a}, fun x hx y hy hne _ ↦ hne (by simp_all), by simp⟩

theorem IsProjRightIdeal.inter {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {R₁ R₂ : Set S} (h₁ : IsProjRightIdeal S R₁) (h₂ : IsProjRightIdeal S R₂) :
    IsProjRightIdeal S (R₁ ∩ R₂) := by
  obtain ⟨X, hXgpc, rfl⟩ := h₁; obtain ⟨Y, hYgpc, rfl⟩ := h₂
  exact exists_finset_gpc_inter hδ hS hXgpc hYgpc

/-- A partial bijection `f : PartialPerm S` is a *projective right-ideal morphism* if its domain
and range are projective right ideals and $f(a s) = f(a) s$ on `f.dom`. -/
@[expose] def IsProjRightIdealMorphism {S : Type*} [Monoid S] (f : PartialPerm S) : Prop :=
  IsProjRightIdeal S f.dom ∧ IsProjRightIdeal S f.ran ∧
    ∀ a ∈ f.dom, ∀ b ∈ f.toPEquiv a, ∀ s : S, a * s ∈ f.dom ∧ b * s ∈ f.toPEquiv (a * s)

@[simp, grind =] theorem isProjRightIdealMorphism_iff {S : Type*} [Monoid S]
    {f : PartialPerm S} :
    IsProjRightIdealMorphism f ↔
      IsProjRightIdeal S f.dom ∧ IsProjRightIdeal S f.ran ∧
        ∀ a ∈ f.dom, ∀ b ∈ f.toPEquiv a, ∀ s : S,
          a * s ∈ f.dom ∧ b * s ∈ f.toPEquiv (a * s) := Iff.rfl

theorem IsProjRightIdealMorphism.isRightIdealMorphism {S : Type*} [Monoid S]
    {f : PartialPerm S} (hf : IsProjRightIdealMorphism f) : IsRightIdealMorphism f :=
  ⟨hf.1.isFinGenRightIdeal, hf.2.1.isFinGenRightIdeal, hf.2.2⟩

theorem isProjRightIdealMorphism_partialId {S : Type*} [Monoid S] {R : Set S}
    (hR : IsProjRightIdeal S R) : IsProjRightIdealMorphism (PartialPerm.partialId R) :=
  ⟨by simpa [PartialPerm.dom_partialId] using hR,
   by simpa [PartialPerm.ran_partialId] using hR,
   (isRightIdealMorphism_partialId hR.isFinGenRightIdeal).2.2⟩

theorem isProjRightIdealMorphism_star {S : Type*} [Monoid S] {f : PartialPerm S}
    (hf : IsProjRightIdealMorphism f) : IsProjRightIdealMorphism (star f) :=
  ⟨by simpa [PartialPerm.dom_star] using hf.2.1, by simpa [PartialPerm.ran_star] using hf.1,
   (isRightIdealMorphism_star hf.isRightIdealMorphism).2.2⟩

private lemma isProjRightIdeal_dom_mul {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {f g : PartialPerm S} (hf : IsProjRightIdealMorphism f) (hg : IsProjRightIdealMorphism g) :
    IsProjRightIdeal S (f * g).dom := by
  obtain ⟨Z, hZgpc, hZ⟩ := hf.2.1.inter hδ hS hg.1
  obtain ⟨W, hWgpc, hW⟩ := isRightIdealMorphism_image_finset
    (isRightIdealMorphism_star hf.isRightIdealMorphism)
    (fun z hz ↦ by rw [PartialPerm.dom_star]; exact (hZ ▸ subset_rightIdealSet hz).1)
  exact ⟨W, hWgpc hZgpc, by rw [dom_mul_eq_image_star, hZ, hW]⟩

theorem isProjRightIdealMorphism_mul {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {f g : PartialPerm S} (hf : IsProjRightIdealMorphism f) (hg : IsProjRightIdealMorphism g) :
    IsProjRightIdealMorphism (f * g) := by
  have hm := isRightIdealMorphism_mul hS hf.isRightIdealMorphism hg.isRightIdealMorphism
  refine ⟨isProjRightIdeal_dom_mul hδ hS hf hg, ?_, hm.2.2⟩
  rw [show (f * g).ran = PartialPerm.dom (star g * star f) by rw [← PartialPerm.dom_star, star_mul]]
  exact isProjRightIdeal_dom_mul hδ hS (isProjRightIdealMorphism_star hg)
    (isProjRightIdealMorphism_star hf)

/-- The inverse monoid $\mathsf{P}(S)$ of isomorphisms between projective right ideals of a
finitely aligned $k$-monoid $(S, \delta)$. -/
@[ext] structure ProjRightIdealIso {k : ℕ} (S : Type*) [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (_hδ : IsKMonoid δ) (_hS : IsFinitelyAligned S) where
  /-- The underlying partial bijection on `S`. -/
  toPartialPerm : PartialPerm S
  /-- Proof that `toPartialPerm` is a projective right-ideal morphism. -/
  isProjRightIdealMorphism : IsProjRightIdealMorphism toPartialPerm

section ProjRightIdealIsoAPI
variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}
  {hδ : IsKMonoid δ} {hS : IsFinitelyAligned S}

instance instCoeOutProjRightIdealIso : CoeOut (ProjRightIdealIso S hδ hS) (PartialPerm S) :=
  ⟨ProjRightIdealIso.toPartialPerm⟩
instance instMulProjRightIdealIso : Mul (ProjRightIdealIso S hδ hS) :=
  ⟨fun f g ↦ ⟨f.1 * g.1, isProjRightIdealMorphism_mul hδ hS f.2 g.2⟩⟩
noncomputable instance instOneProjRightIdealIso : One (ProjRightIdealIso S hδ hS) :=
  ⟨⟨PartialPerm.partialId Set.univ, isProjRightIdealMorphism_partialId (isProjRightIdeal_univ S)⟩⟩
noncomputable instance instZeroProjRightIdealIso : Zero (ProjRightIdealIso S hδ hS) :=
  ⟨⟨PartialPerm.partialId ∅, isProjRightIdealMorphism_partialId (isProjRightIdeal_empty S)⟩⟩
instance instStarProjRightIdealIso : Star (ProjRightIdealIso S hδ hS) :=
  ⟨fun f ↦ ⟨star f.1, isProjRightIdealMorphism_star f.2⟩⟩

@[simp, grind =] lemma ProjRightIdealIso.toPartialPerm_mul (f g : ProjRightIdealIso S hδ hS) :
    (f * g).toPartialPerm = f.toPartialPerm * g.toPartialPerm := rfl
@[simp, grind =] lemma ProjRightIdealIso.toPartialPerm_one :
    (1 : ProjRightIdealIso S hδ hS).toPartialPerm = PartialPerm.partialId Set.univ := rfl
@[simp, grind =] lemma ProjRightIdealIso.toPartialPerm_zero :
    (0 : ProjRightIdealIso S hδ hS).toPartialPerm = PartialPerm.partialId ∅ := rfl
@[simp, grind =] lemma ProjRightIdealIso.toPartialPerm_star (f : ProjRightIdealIso S hδ hS) :
    (star f).toPartialPerm = star f.toPartialPerm := rfl

noncomputable instance instInverseMonoidProjRightIdealIso :
    InverseMonoid (ProjRightIdealIso S hδ hS) where
  mul_assoc a b c := ProjRightIdealIso.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := ProjRightIdealIso.ext (partialId_univ_mul_partialPerm a.1)
  mul_one a := ProjRightIdealIso.ext (partialPerm_mul_partialId_univ a.1)
  star_involutive a := ProjRightIdealIso.ext (star_star a.1)
  star_mul a b := ProjRightIdealIso.ext (star_mul a.1 b.1)
  mul_star_mul_self a := ProjRightIdealIso.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent {e f} he hf := ProjRightIdealIso.ext (InverseSemigroup.comm_of_idempotent
    (congrArg ProjRightIdealIso.toPartialPerm he) (congrArg ProjRightIdealIso.toPartialPerm hf))

instance instHasAbsorbingZeroProjRightIdealIso :
    HasAbsorbingZero (ProjRightIdealIso S hδ hS) where
  zero_mul a := ProjRightIdealIso.ext (partialId_empty_mul_partialPerm a.1)
  mul_zero a := ProjRightIdealIso.ext (partialPerm_mul_partialId_empty a.1)

instance instNontrivialProjRightIdealIso : Nontrivial (ProjRightIdealIso S hδ hS) :=
  ⟨⟨1, 0, fun h ↦ by
    have := congrArg (fun x : ProjRightIdealIso S hδ hS ↦ x.toPartialPerm.dom) h
    simp [PartialPerm.dom_partialId] at this⟩⟩

/-- Partial identity element of `ProjRightIdealIso S hδ hS` on a projective right ideal `R`. -/
@[expose] noncomputable def partialIdProjRightIdeal (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S)
    {R : Set S} (hR : IsProjRightIdeal S R) : ProjRightIdealIso S hδ hS :=
  ⟨PartialPerm.partialId R, isProjRightIdealMorphism_partialId hR⟩

@[simp, grind =] lemma toPartialPerm_partialIdProjRightIdeal {R : Set S}
    (hR : IsProjRightIdeal S R) :
    (partialIdProjRightIdeal hδ hS hR).toPartialPerm = PartialPerm.partialId R := rfl

lemma mem_idempotents_projRightIdealIso_iff {e : ProjRightIdealIso S hδ hS} :
    e ∈ InverseSemigroup.idempotents (ProjRightIdealIso S hδ hS) ↔
      e.toPartialPerm = PartialPerm.partialId e.toPartialPerm.dom := by
  rw [InverseSemigroup.mem_idempotents_iff, ProjRightIdealIso.ext_iff,
    ProjRightIdealIso.toPartialPerm_mul, ← InverseSemigroup.mem_idempotents_iff,
    PartialPerm.mem_idempotents_iff_eq_partialId]

lemma partialIdProjRightIdeal_mem_idempotents {R : Set S} (hR : IsProjRightIdeal S R) :
    partialIdProjRightIdeal hδ hS hR ∈ InverseSemigroup.idempotents (ProjRightIdealIso S hδ hS) :=
  mem_idempotents_projRightIdealIso_iff.mpr (by simp [PartialPerm.dom_partialId])

end ProjRightIdealIsoAPI

/-- Canonical injective monoid embedding $\mathsf{P}(S) \hookrightarrow \mathsf{R}(S)$. -/
@[expose] def projToRightHom {k : ℕ} (S : Type*) [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S) :
    ProjRightIdealIso S hδ hS →* RightIdealIso S hS where
  toFun f := ⟨f.1, f.2.isRightIdealMorphism⟩
  map_one' := rfl
  map_mul' _ _ := rfl

section ProjToRightAPI
variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}
  {hδ : IsKMonoid δ} {hS : IsFinitelyAligned S}

@[simp, grind =] lemma toPartialPerm_projToRightHom (f : ProjRightIdealIso S hδ hS) :
    (projToRightHom S hδ hS f).toPartialPerm = f.toPartialPerm := rfl

theorem projToRightHom_injective : Function.Injective (projToRightHom S hδ hS) :=
  fun _ _ h ↦ ProjRightIdealIso.ext (congrArg RightIdealIso.toPartialPerm h)

theorem isEssentialIdempotent_partialId_proj_iff {R : Set S} (hR : IsProjRightIdeal S R) :
    IsEssentialIdempotent (partialIdProjRightIdeal hδ hS hR) ↔ IsEssentialRightIdeal R := by
  refine ⟨fun h ↦ isEssentialRightIdeal_iff.mpr ⟨fun x hx s ↦
      hR.isFinGenRightIdeal.mul_mem hx s, fun a ↦ ?_⟩, fun h ↦ ?_⟩
  · let fa := partialIdProjRightIdeal hδ hS (isProjRightIdeal_rightPrincipal S a)
    have hfa_ne : fa ≠ 0 := fun h0 ↦ by
      have hdom := congrArg (fun x : ProjRightIdealIso S hδ hS ↦ x.toPartialPerm.dom) h0
      simp only [fa, toPartialPerm_partialIdProjRightIdeal, ProjRightIdealIso.toPartialPerm_zero,
        PartialPerm.dom_partialId] at hdom
      exact (hdom ▸ self_mem_rightPrincipal S a : a ∈ (∅ : Set S))
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine h.2.2 fa (partialIdProjRightIdeal_mem_idempotents _) hfa_ne (ProjRightIdealIso.ext ?_)
    have hfa_p : fa.toPartialPerm = PartialPerm.partialId (rightPrincipal S a) := rfl
    rw [ProjRightIdealIso.toPartialPerm_mul, toPartialPerm_partialIdProjRightIdeal, hfa_p,
      ProjRightIdealIso.toPartialPerm_zero, PartialPerm.partialId_mul_partialId,
      Set.inter_comm, hemp]
  · have hR' := (isEssentialIdempotent_partialId_rightIdeal_iff hS hR.isFinGenRightIdeal).mpr h
    refine ⟨partialIdProjRightIdeal_mem_idempotents _, fun h0 ↦ hR'.2.1 (RightIdealIso.ext <| by
        simpa using congrArg (fun x : ProjRightIdealIso S hδ hS ↦ x.toPartialPerm) h0),
      fun f hf hf0 h0 ↦ hR'.2.2 (projToRightHom S hδ hS f) ?_ ?_ ?_⟩
    · rw [mem_idempotents_iff] at hf ⊢; rw [← map_mul, hf]
    · exact fun h' ↦ hf0 (projToRightHom_injective h')
    · exact RightIdealIso.ext (congrArg (fun x : ProjRightIdealIso S hδ hS ↦ x.toPartialPerm) h0)

theorem isEssentialElement_projRightIdealIso_iff {f : ProjRightIdealIso S hδ hS} :
    IsEssentialElement f ↔
      IsEssentialRightIdeal f.toPartialPerm.dom ∧ IsEssentialRightIdeal f.toPartialPerm.ran := by
  have hran : star f * f = partialIdProjRightIdeal hδ hS f.2.2.1 :=
    ProjRightIdealIso.ext (PartialPerm.star_mul_self_eq_partialId_ran f.1)
  have hdom : f * star f = partialIdProjRightIdeal hδ hS f.2.1 :=
    ProjRightIdealIso.ext (PartialPerm.mul_star_self_eq_partialId_dom f.1)
  rw [isEssentialElement_iff, hran, hdom,
    isEssentialIdempotent_partialId_proj_iff f.2.2.1,
    isEssentialIdempotent_partialId_proj_iff f.2.1, and_comm]

end ProjToRightAPI

/-- Canonical injective monoid embedding $\mathsf{P}(S)^e \hookrightarrow \mathsf{R}(S)^e$. -/
@[expose] def essentialProjToRightHom {k : ℕ} (S : Type*) [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S) :
    EssentialPart (ProjRightIdealIso S hδ hS) →* EssentialPart (RightIdealIso S hS) where
  toFun f := ⟨projToRightHom S hδ hS f.1,
    isEssentialElement_rightIdealIso_iff.mpr (isEssentialElement_projRightIdealIso_iff.mp f.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

section EssentialProjToRightAPI
variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}
  {hδ : IsKMonoid δ} {hS : IsFinitelyAligned S}

@[simp, grind =] lemma coe_essentialProjToRightHom
    (f : EssentialPart (ProjRightIdealIso S hδ hS)) :
    ((essentialProjToRightHom S hδ hS f : RightIdealIso S hS).toPartialPerm) =
      (f : ProjRightIdealIso S hδ hS).toPartialPerm := rfl

theorem essentialProjToRightHom_injective :
    Function.Injective (essentialProjToRightHom S hδ hS) :=
  fun _ _ h ↦ EssentialPart.ext (projToRightHom_injective (congrArg Subtype.val h))

end EssentialProjToRightAPI

/-- The second Thompson-type group $\mathscr{G}'(S) = \mathsf{P}(S)^e / \sigma$. -/
@[expose] def ThompsonGroupP {k : ℕ} (S : Type*) [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S) :
    Type _ :=
  MaxGroupQuotient (EssentialPart (ProjRightIdealIso S hδ hS))

noncomputable instance instGroupThompsonGroupP {k : ℕ} (S : Type*) [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ) (hS : IsFinitelyAligned S) :
    Group (ThompsonGroupP S hδ hS) :=
  inferInstanceAs (Group (MaxGroupQuotient (EssentialPart (ProjRightIdealIso S hδ hS))))

end ProjRightIdealIsoSection

end Papers.arxiv_2403_18449
