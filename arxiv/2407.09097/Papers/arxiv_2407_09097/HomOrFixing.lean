module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.HomOrTractable

/-!
# Tractable OR-Construction: Local Fixing Implies Component Solution (Lemma 3.14)

This module proves **Lemma 3.14 (`lem:integerSolutionWithLocalFixingSolvesBi`)**: restricting a
width-`(k + 1)` solution `Φ` of `OR_T[A₁, A₂]` on `OR[B₁, B₂]` whose variable `x_{Z, Z ↦ c_i}` is
zero yields a width-`k` solution on `B_i`, preserving integrality and `p`-solutions.
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

private theorem eqRec_partialHom_apply_fix {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {X Y : Finset B} (h : X = Y)
    (f : PartialHom L (B := B) (A := A) X) (x : B) (hxY : x ∈ Y) :
    (h ▸ f : PartialHom L (B := B) (A := A) Y) ⟨x, hxY⟩ = f ⟨x, h ▸ hxY⟩ := by
  subst h; rfl

/-- Restriction of a width-`(k + 1)` assignment `Φ` on `OR[B₁, B₂]` to `B₁` (width `k`). -/
def orRestrictSolLeft {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ) :
    CSPVar L₁ B₁ A₁ k → ℚ := fun v ↦
  Φ ⟨⟨orEmbedLeft v.1.1, by have := v.1.2; simpa using (by omega : #v.1.1 ≤ k + 1)⟩,
    orEmbedPartialLeft ∅ ∅ v.2⟩

/-- Restriction of a width-`(k + 1)` assignment `Φ` on `OR[B₁, B₂]` to `B₂` (width `k`). -/
def orRestrictSolRight {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ) :
    CSPVar L₂ B₂ A₂ k → ℚ := fun v ↦
  Φ ⟨⟨orEmbedRight v.1.1, by have := v.1.2; simpa using (by omega : #v.1.1 ≤ k + 1)⟩,
    orEmbedPartialRight ∅ ∅ v.2⟩

/-- **Lemma 3.14 (`lem:integerSolutionWithLocalFixingSolvesBi`, left side)**: If `k ≥ 2` and a
width-`(k + 1)` solution `Φ` for `OR_T[A₁, A₂]` on `OR[B₁, B₂]` satisfies `Φ(x_{Z, Z ↦ c₁}) = 0`
for some `Z ⊆ B₁` (`|Z| ≤ k`), then `orRestrictSolLeft k Φ` is a width-`k` solution for `A₁` on
`B₁` (preserving integrality and `p`-solutions). -/
theorem lem_integerSolutionWithLocalFixingSolvesBi_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₂]
    {k : ℕ} (hk : 2 ≤ k)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (Z : Finset B₁) (hZ : #Z ≤ k)
    (hZ_zero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      Φ ⟨⟨orEmbedLeft Z, by simpa using (by omega : #Z ≤ k + 1)⟩,
        orConstLeft ∅ ∅ Z⟩ = 0) :
    IsWidthKSolution k (orRestrictSolLeft k Φ) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) → ∀ v, ∃ z : ℤ, orRestrictSolLeft k Φ v = (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orRestrictSolLeft k Φ v = 0 ∨ ∃ i : ℤ, orRestrictSolLeft k Φ v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  have hΦ2 : Φ ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ = 1 := by
    have h2 := (isWidthKSolution_iff.mp hΦ).2
    rwa [sum_partialHomFinset_empty] at h2
  have hZ_ne : Z.Nonempty := by
    by_contra hne
    have hZ_emp : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hZ_emp
    have hvar : (⟨⟨orEmbedLeft (∅ : Finset B₁),
          by simp⟩,
          orConstLeft ∅ ∅ ∅⟩ : CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1)) =
        ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ := by
      have hEq : orEmbedLeft (B₂ := B₂) (∅ : Finset B₁) = ∅ := by simp
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂)
        (A := OrElem A₁ A₂)) hEq) (Subsingleton.elim _ _)
    rw [hvar, hΦ2] at hZ_zero
    exact one_ne_zero hZ_zero
  have hZ_all : ∀ f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
      (orEmbedLeft Z), (∃ z, f z = .c1) →
      Φ ⟨⟨orEmbedLeft Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0 := by
    intro f ⟨z₁, hz₁⟩
    by_cases hconst : f = orConstLeft ∅ ∅ Z
    · subst hconst; exact hZ_zero
    · have hex : ∃ z₂, f z₂ ≠ .c1 := by
        by_contra hall; push Not at hall
        exact hconst (by ext z; exact (hall z).trans (orConstLeft_apply ∅ ∅ Z z).symm)
      obtain ⟨z₂, hz₂⟩ := hex
      cases hval : f z₂ with
      | inl a₁ =>
        exact clm_fixingIntegerSolutionInOr_A_left k Φ hΦ Z hZ f ⟨z₂, a₁, hval⟩
          ⟨z₁, fun a h ↦ by cases hz₁.symm.trans h⟩
      | inr a₂ =>
        exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ Z hZ f ⟨z₂, Or.inr ⟨a₂, hval⟩⟩
      | c1 => exact absurd hval hz₂
      | c2 =>
        exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ Z hZ f ⟨z₂, Or.inl hval⟩
  have hfix := lem_fixingIntegerSolutionInOr_left hk Φ hΦ Z hZ_ne hZ hZ_all
  refine ⟨?_, fun hint v ↦ hint _, fun p hp v ↦ hp _⟩
  rw [isWidthKSolution_iff]
  constructor
  · intro X hX b _hb
    dsimp only
    intro g
    let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
    let _ : DecidableEq B₁ := Classical.decEq _
    have hsub : orEmbedLeft (B₂ := B₂) (X.erase b) ⊆ orEmbedLeft X := fun x hx ↦ by
      obtain ⟨b', hb', rfl⟩ := mem_orEmbedLeft.mp hx
      exact mem_orEmbedLeft.mpr ⟨b', Finset.erase_subset b X hb', rfl⟩
    have hΦ_eq := lem_csp_iso_subsets hΦ
      (by simpa using (by omega : #X ≤ k + 1) : #(orEmbedLeft (B₂ := B₂) X) ≤ k + 1)
      hsub (orEmbedPartialLeft ∅ ∅ g)
    dsimp only [orRestrictSolLeft]
    rw [← hΦ_eq]
    have hsub_img :
        ((partialHomFinset (L := L₁) (B := B₁) (A := A₁) X).filter
          (fun f₁ ↦ f₁.restrict (Finset.erase_subset b X) = g)).image
          (orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) ∅ ∅) ⊆
        (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
          (orEmbedLeft X)).filter
          (fun f ↦ f.restrict hsub = orEmbedPartialLeft ∅ ∅ g) := by
      intro f hf
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
      ext ⟨x, hx⟩
      obtain ⟨b', hb', rfl⟩ := mem_orEmbedLeft.mp hx
      have hb'X : b' ∈ X := Finset.erase_subset b X hb'
      change orEmbedPartialLeft ∅ ∅ f₁ _ = orEmbedPartialLeft ∅ ∅ g _
      rw [orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ f₁ b' hb'X,
        orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ g b' hb']
      have hres := congrArg (fun p : PartialHom L₁ (B := B₁) (A := A₁) (X.erase b) ↦ p ⟨b', hb'⟩)
        (Finset.mem_filter.mp hf₁).2
      exact congrArg OrElem.inl hres
    have hzero : ∀ f ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
          (orEmbedLeft X)).filter
          (fun f ↦ f.restrict hsub = orEmbedPartialLeft ∅ ∅ g),
        f ∉ ((partialHomFinset (L := L₁) (B := B₁) (A := A₁) X).filter
          (fun f₁ ↦ f₁.restrict (Finset.erase_subset b X) = g)).image
          (orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) ∅ ∅) →
        Φ ⟨⟨orEmbedLeft X, by simpa using (by omega : #X ≤ k + 1)⟩, f⟩ = 0 := by
      intro f hf hnot
      by_cases hall : ∀ x : orEmbedLeft (B₂ := B₂) X, ∃ a₁ : A₁, f x = .inl a₁
      · exfalso; apply hnot
        have hL : ∀ b' (hb' : b' ∈ orLeftProj (orEmbedLeft (B₂ := B₂) X)),
            ∃ a₁, f ⟨Sum.inl b', mem_orLeftProj.mp hb'⟩ = .inl a₁ :=
          fun b' hb' ↦ hall ⟨Sum.inl b', mem_orLeftProj.mp hb'⟩
        have hproj : orLeftProj (orEmbedLeft (B₂ := B₂) X) = X := by
          ext b'; simp [mem_orLeftProj, mem_orEmbedLeft]
        let f₁ : PartialHom L₁ (B := B₁) (A := A₁) X := hproj ▸ orExtractLeft f hL
        have hf₁_spec : ∀ b' (hb' : b' ∈ X),
            OrElem.inl (f₁ ⟨b', hb'⟩) = f ⟨Sum.inl b', mem_orEmbedLeft.mpr ⟨b', hb', rfl⟩⟩ := by
          intro b' hb'
          have h1 := eqRec_partialHom_apply_fix hproj (orExtractLeft f hL) b' hb'
          change OrElem.inl (f₁ ⟨b', hb'⟩) = _
          rw [h1, orExtractLeft_spec]
        refine Finset.mem_image.mpr ⟨f₁, Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩, ?_⟩
        · ext ⟨b', hb'⟩
          apply OrElem.inl.inj (A₂ := A₂)
          change OrElem.inl (f₁ _) = OrElem.inl (g _)
          rw [hf₁_spec b' (Finset.erase_subset b X hb')]
          have hx' : (Sum.inl b' : B₁ ⊕ B₂) ∈ orEmbedLeft (X.erase b) :=
            mem_orEmbedLeft.mpr ⟨b', hb', rfl⟩
          have hres := congrArg
            (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (orEmbedLeft (X.erase b)) ↦ p ⟨Sum.inl b', hx'⟩)
            (Finset.mem_filter.mp hf).2
          change f ⟨Sum.inl b', _⟩ = orEmbedPartialLeft ∅ ∅ g ⟨Sum.inl b', hx'⟩ at hres
          rw [hres, orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ g b' hb']
        · ext ⟨x, hx⟩
          obtain ⟨b', hb', rfl⟩ := mem_orEmbedLeft.mp hx
          change orEmbedPartialLeft ∅ ∅ f₁ ⟨Sum.inl b', hx⟩ = f ⟨Sum.inl b', hx⟩
          rw [orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ f₁ b' hb', hf₁_spec b' hb']
      · push Not at hall
        obtain ⟨x, hx⟩ := hall
        cases hval : f x with
        | inl a₁ => exact absurd hval (hx a₁)
        | c1 => exact hfix X hX f ⟨x, hval⟩
        | c2 => exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ X hX f ⟨x, Or.inl hval⟩
        | inr a₂ =>
          exact clm_fixingIntegerSolutionInOr_B_left k Φ hΦ X hX f ⟨x, Or.inr ⟨a₂, hval⟩⟩
    symm
    have hstep := (Finset.sum_subset hsub_img hzero).symm.trans (Finset.sum_image (by
      intro f₁ _ f₁' _ hEq
      ext ⟨b', hb'⟩
      apply OrElem.inl.inj (A₂ := A₂)
      have := congrArg
        (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X) ↦
          p ⟨Sum.inl b', mem_orEmbedLeft.mpr ⟨b', hb', rfl⟩⟩) hEq
      rw [orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ f₁ b' hb',
        orEmbedPartialLeft_apply (L₂ := L₂) ∅ ∅ f₁' b' hb'] at this
      exact this))
    convert hstep
  · rw [sum_partialHomFinset_empty]
    dsimp only [orRestrictSolLeft]
    have hvar : (⟨⟨orEmbedLeft (∅ : Finset B₁),
          by simp⟩,
          orEmbedPartialLeft ∅ ∅ PartialHom.empty⟩ :
          CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1)) =
        ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ := by
      have hEq : orEmbedLeft (B₂ := B₂) (∅ : Finset B₁) = ∅ := by simp
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂)
        (A := OrElem A₁ A₂)) hEq) (Subsingleton.elim _ _)
    rw [hvar]; exact hΦ2

/-- **Lemma 3.14 (`lem:integerSolutionWithLocalFixingSolvesBi`, right side)**. -/
theorem lem_integerSolutionWithLocalFixingSolvesBi_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁]
    {k : ℕ} (hk : 2 ≤ k)
    (Φ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1) → ℚ)
    (hΦ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          IsWidthKSolution (k + 1) Φ)
    (Z : Finset B₂) (hZ : #Z ≤ k)
    (hZ_zero :
      let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
      let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
      Φ ⟨⟨orEmbedRight Z, by simpa using (by omega : #Z ≤ k + 1)⟩,
        orConstRight ∅ ∅ Z⟩ = 0) :
    IsWidthKSolution k (orRestrictSolRight k Φ) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) → ∀ v, ∃ z : ℤ, orRestrictSolRight k Φ v = (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orRestrictSolRight k Φ v = 0 ∨ ∃ i : ℤ, orRestrictSolRight k Φ v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  have hΦ2 : Φ ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ = 1 := by
    have h2 := (isWidthKSolution_iff.mp hΦ).2
    rwa [sum_partialHomFinset_empty] at h2
  have hZ_ne : Z.Nonempty := by
    by_contra hne
    have hZ_emp : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hZ_emp
    have hvar : (⟨⟨orEmbedRight (∅ : Finset B₂),
          by simp⟩,
          orConstRight ∅ ∅ ∅⟩ : CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1)) =
        ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ := by
      have hEq : orEmbedRight (B₁ := B₁) (∅ : Finset B₂) = ∅ := by simp
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂)
        (A := OrElem A₁ A₂)) hEq) (Subsingleton.elim _ _)
    rw [hvar, hΦ2] at hZ_zero
    exact one_ne_zero hZ_zero
  have hZ_all : ∀ f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
      (orEmbedRight Z), (∃ z, f z = .c2) →
      Φ ⟨⟨orEmbedRight Z, by simpa using (by omega : #Z ≤ k + 1)⟩, f⟩ = 0 := by
    intro f ⟨z₁, hz₁⟩
    by_cases hconst : f = orConstRight ∅ ∅ Z
    · subst hconst; exact hZ_zero
    · have hex : ∃ z₂, f z₂ ≠ .c2 := by
        by_contra hall; push Not at hall
        exact hconst (by ext z; exact (hall z).trans (orConstRight_apply ∅ ∅ Z z).symm)
      obtain ⟨z₂, hz₂⟩ := hex
      cases hval : f z₂ with
      | inr a₂ =>
        exact clm_fixingIntegerSolutionInOr_A_right k Φ hΦ Z hZ f ⟨z₂, a₂, hval⟩
          ⟨z₁, fun a h ↦ by cases hz₁.symm.trans h⟩
      | inl a₁ =>
        exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ Z hZ f ⟨z₂, Or.inr ⟨a₁, hval⟩⟩
      | c2 => exact absurd hval hz₂
      | c1 =>
        exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ Z hZ f ⟨z₂, Or.inl hval⟩
  have hfix := lem_fixingIntegerSolutionInOr_right hk Φ hΦ Z hZ_ne hZ hZ_all
  refine ⟨?_, fun hint v ↦ hint _, fun p hp v ↦ hp _⟩
  rw [isWidthKSolution_iff]
  constructor
  · intro X hX b _hb
    dsimp only
    intro g
    let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
    let _ : DecidableEq B₂ := Classical.decEq _
    have hsub : orEmbedRight (B₁ := B₁) (X.erase b) ⊆ orEmbedRight X := fun x hx ↦ by
      obtain ⟨b', hb', rfl⟩ := mem_orEmbedRight.mp hx
      exact mem_orEmbedRight.mpr ⟨b', Finset.erase_subset b X hb', rfl⟩
    have hΦ_eq := lem_csp_iso_subsets hΦ
      (by simpa using (by omega : #X ≤ k + 1) : #(orEmbedRight (B₁ := B₁) X) ≤ k + 1)
      hsub (orEmbedPartialRight ∅ ∅ g)
    dsimp only [orRestrictSolRight]
    rw [← hΦ_eq]
    have hsub_img :
        ((partialHomFinset (L := L₂) (B := B₂) (A := A₂) X).filter
          (fun f₂ ↦ f₂.restrict (Finset.erase_subset b X) = g)).image
          (orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) ∅ ∅) ⊆
        (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
          (orEmbedRight X)).filter
          (fun f ↦ f.restrict hsub = orEmbedPartialRight ∅ ∅ g) := by
      intro f hf
      obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hf
      refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
      ext ⟨x, hx⟩
      obtain ⟨b', hb', rfl⟩ := mem_orEmbedRight.mp hx
      have hb'X : b' ∈ X := Finset.erase_subset b X hb'
      change orEmbedPartialRight ∅ ∅ f₂ _ = orEmbedPartialRight ∅ ∅ g _
      rw [orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ f₂ b' hb'X,
        orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ g b' hb']
      have hres := congrArg (fun p : PartialHom L₂ (B := B₂) (A := A₂) (X.erase b) ↦ p ⟨b', hb'⟩)
        (Finset.mem_filter.mp hf₂).2
      exact congrArg OrElem.inr hres
    have hzero : ∀ f ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
          (orEmbedRight X)).filter
          (fun f ↦ f.restrict hsub = orEmbedPartialRight ∅ ∅ g),
        f ∉ ((partialHomFinset (L := L₂) (B := B₂) (A := A₂) X).filter
          (fun f₂ ↦ f₂.restrict (Finset.erase_subset b X) = g)).image
          (orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) ∅ ∅) →
        Φ ⟨⟨orEmbedRight X, by simpa using (by omega : #X ≤ k + 1)⟩, f⟩ = 0 := by
      intro f hf hnot
      by_cases hall : ∀ x : orEmbedRight (B₁ := B₁) X, ∃ a₂ : A₂, f x = .inr a₂
      · exfalso; apply hnot
        have hR : ∀ b' (hb' : b' ∈ orRightProj (orEmbedRight (B₁ := B₁) X)),
            ∃ a₂, f ⟨Sum.inr b', mem_orRightProj.mp hb'⟩ = .inr a₂ :=
          fun b' hb' ↦ hall ⟨Sum.inr b', mem_orRightProj.mp hb'⟩
        have hproj : orRightProj (orEmbedRight (B₁ := B₁) X) = X := by
          ext b'; simp [mem_orRightProj, mem_orEmbedRight]
        let f₂ : PartialHom L₂ (B := B₂) (A := A₂) X := hproj ▸ orExtractRight f hR
        have hf₂_spec : ∀ b' (hb' : b' ∈ X),
            OrElem.inr (f₂ ⟨b', hb'⟩) = f ⟨Sum.inr b', mem_orEmbedRight.mpr ⟨b', hb', rfl⟩⟩ := by
          intro b' hb'
          have h1 := eqRec_partialHom_apply_fix hproj (orExtractRight f hR) b' hb'
          change OrElem.inr (f₂ ⟨b', hb'⟩) = _
          rw [h1, orExtractRight_spec]
        refine Finset.mem_image.mpr ⟨f₂, Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩, ?_⟩
        · ext ⟨b', hb'⟩
          apply OrElem.inr.inj (A₁ := A₁)
          change OrElem.inr (f₂ _) = OrElem.inr (g _)
          rw [hf₂_spec b' (Finset.erase_subset b X hb')]
          have hx' : (Sum.inr b' : B₁ ⊕ B₂) ∈ orEmbedRight (X.erase b) :=
            mem_orEmbedRight.mpr ⟨b', hb', rfl⟩
          have hres := congrArg
            (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (orEmbedRight (X.erase b)) ↦ p ⟨Sum.inr b', hx'⟩)
            (Finset.mem_filter.mp hf).2
          change f ⟨Sum.inr b', _⟩ = orEmbedPartialRight ∅ ∅ g ⟨Sum.inr b', hx'⟩ at hres
          rw [hres, orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ g b' hb']
        · ext ⟨x, hx⟩
          obtain ⟨b', hb', rfl⟩ := mem_orEmbedRight.mp hx
          change orEmbedPartialRight ∅ ∅ f₂ ⟨Sum.inr b', hx⟩ = f ⟨Sum.inr b', hx⟩
          rw [orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ f₂ b' hb', hf₂_spec b' hb']
      · push Not at hall
        obtain ⟨x, hx⟩ := hall
        cases hval : f x with
        | inr a₂ => exact absurd hval (hx a₂)
        | c2 => exact hfix X hX f ⟨x, hval⟩
        | c1 => exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ X hX f ⟨x, Or.inl hval⟩
        | inl a₁ =>
          exact clm_fixingIntegerSolutionInOr_B_right k Φ hΦ X hX f ⟨x, Or.inr ⟨a₁, hval⟩⟩
    symm
    have hstep := (Finset.sum_subset hsub_img hzero).symm.trans (Finset.sum_image (by
      intro f₂ _ f₂' _ hEq
      ext ⟨b', hb'⟩
      apply OrElem.inr.inj (A₁ := A₁)
      have := congrArg
        (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X) ↦
          p ⟨Sum.inr b', mem_orEmbedRight.mpr ⟨b', hb', rfl⟩⟩) hEq
      rw [orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ f₂ b' hb',
        orEmbedPartialRight_apply (L₁ := L₁) ∅ ∅ f₂' b' hb'] at this
      exact this))
    convert hstep
  · rw [sum_partialHomFinset_empty]
    dsimp only [orRestrictSolRight]
    have hvar : (⟨⟨orEmbedRight (∅ : Finset B₂),
          by simp⟩,
          orEmbedPartialRight ∅ ∅ PartialHom.empty⟩ :
          CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) (k + 1)) =
        ⟨⟨∅, Nat.zero_le (k + 1)⟩, PartialHom.empty⟩ := by
      have hEq : orEmbedRight (B₁ := B₁) (∅ : Finset B₂) = ∅ := by simp
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂)
        (A := OrElem A₁ A₂)) hEq) (Subsingleton.elim _ _)
    rw [hvar]; exact hΦ2

end Papers.arxiv_2407_09097
