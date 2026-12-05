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

public import Papers.arxiv_2407_09097.HomOrLift

/-!
# Intractable OR-Construction: Lifting Lemmas (Section 3.2, Lemmas 3.15–3.17)

This module proves the lifting corollaries for the intractable OR-construction
`OR_NPC[A₁, A₂] := OR[A₁, A₂, A₁, A₂]`:
- **Lemma 3.15 (`lem:hom-or-intractable-compose`)**: composing any partial homomorphisms on
  `X₁ ⊆ B₁` and `X₂ ⊆ B₂` yields a partial homomorphism into `OR_NPC[A₁, A₂]`.
- **Lemma 3.16 (`lem:hom-or-intractable-k-consistency`)**: `k`-consistency lifting for
  `OR_NPC[A₁, A₂]`.
- **Lemma 3.17 (`lem:hom-or-intractable-solution`)**: lifting a width-`k` solution `Φ` on `B_i`
  while fixing any partial homomorphism `h` on `Y ⊆ B_{3-i}`.
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

/-! ### Lemma 3.15 (`lem:hom-or-intractable-compose`) -/

/-- **Lemma 3.15 (`lem:hom-or-intractable-compose`)**: For `A = OR_NPC[A₁, A₂]`, any partial
homomorphisms `f₁ : B₁[X₁] → A₁` and `f₂ : B₂[X₂] → A₂` combine into a partial homomorphism on
`X₁ ∪ X₂` into `OR_NPC[A₁, A₂]`. -/
def lem_hom_or_intractable_compose {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    {X₁ : Finset B₁} {X₂ : Finset B₂}
    (f₁ : PartialHom L₁ (B := B₁) (A := A₁) X₁)
    (f₂ : PartialHom L₂ (B := B₂) (A := A₂) X₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
      (orEmbedLeft X₁ ∪ orEmbedRight X₂) :=
  let e₁ := orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) Set.univ Set.univ f₁
  let e₂ := orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) Set.univ Set.univ f₂
  have he₁ : ∀ x, ∃ a₁, e₁ x = .inl a₁ := fun x ↦ by
    obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
    have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
    rw [hx, orEmbedPartialLeft_apply (L₂ := L₂) Set.univ Set.univ f₁ b₁ hb₁]
    exact ⟨f₁ ⟨b₁, hb₁⟩, rfl⟩
  have he₂ : ∀ y, e₂ y = .c2 ∨ ∃ a₂ ∈ (Set.univ : Set A₂), e₂ y = .inr a₂ := fun y ↦ by
    obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp y.2
    have hy : y = ⟨Sum.inr b₂, hEq ▸ y.2⟩ := Subtype.ext hEq
    rw [hy, orEmbedPartialRight_apply (L₁ := L₁) Set.univ Set.univ f₂ b₂ hb₂]
    exact Or.inr ⟨f₂ ⟨b₂, hb₂⟩, trivial, rfl⟩
  orCompose Set.univ Set.univ e₁ e₂ (Or.inl ⟨he₁, he₂⟩)

/-! ### Lemma 3.16 (`lem:hom-or-intractable-k-consistency`) -/

/-- **Lemma 3.16 (`lem:hom-or-intractable-k-consistency`, left side)**: For `A = OR_NPC[A₁, A₂]`,
if `f` maps `X ∩ B₁` into `A₁` (surviving `k`-consistency) and `X ∩ B₂` into `A₂ ∪ {c₂}`, then `f`
survives `k`-consistency for `(OR[B₁, B₂], OR_NPC[A₁, A₂])`. -/
theorem lem_hom_or_intractable_k_consistency_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
      ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)
    (hkc : orExtractLeft f hL ∈
      kConsistency L₁ B₁ A₁ k ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
      f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2 ∨
        ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X :=
  lem_hom_or_k_consistency Set.univ Set.univ k X f
    (Or.inl ⟨hL, hkc, fun b₂ hb ↦ by
      rcases hR b₂ hb with hc | ⟨a₂, ha₂⟩
      · exact Or.inl hc
      · exact Or.inr ⟨a₂, trivial, ha₂⟩⟩)

/-- **Lemma 3.16 (`lem:hom-or-intractable-k-consistency`, right side)**. -/
theorem lem_hom_or_intractable_k_consistency_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
      ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂)
    (hkc : orExtractRight f hR ∈
      kConsistency L₂ B₂ A₂ k ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
      f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1 ∨
        ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X :=
  lem_hom_or_k_consistency Set.univ Set.univ k X f
    (Or.inr ⟨hR, hkc, fun b₁ hb ↦ by
      rcases hL b₁ hb with hc | ⟨a₁, ha₁⟩
      · exact Or.inl hc
      · exact Or.inr ⟨a₁, trivial, ha₁⟩⟩)

/-! ### Lemma 3.17 (`lem:hom-or-intractable-solution`) -/

/-- **Lemma 3.17 (`lem:hom-or-intractable-solution`, left side)**: Given a width-`k` solution `Φ`
for `(B₁, A₁)` and a partial homomorphism `h : B₂[Y] → A₂`, extending `h` by `c₂` outside `Y` and
lifting via Lemma 3.7 gives a width-`k` solution `Ψ` for `(OR[B₁, B₂], OR_NPC[A₁, A₂])` that puts
weight `1` on `(Y, h)` (when `#Y ≤ k`), matches `Φ` on its support, and preserves integrality and
`p`-solutions. -/
theorem lem_hom_or_intractable_solution_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (hΦ : IsWidthKSolution k Φ)
    (Y : Finset B₂) (h : PartialHom L₂ (B := B₂) (A := A₂) Y) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∃ Ψ : CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k → ℚ,
      IsWidthKSolution k Ψ ∧
      (∀ (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
         (f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1),
        Ψ ⟨X, f⟩ ≠ 0 →
          ∃ hL : (∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
            ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁),
            Ψ ⟨X, f⟩ = Φ ⟨⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩,
              orExtractLeft f hL⟩ ∧
            ∀ (b₂ : B₂) (hbX : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ X.1) (hbY : b₂ ∈ Y),
              f ⟨Sum.inr b₂, hbX⟩ = OrElem.inr (h ⟨b₂, hbY⟩)) ∧
      (∀ (hY : #Y ≤ k),
        Ψ ⟨⟨orEmbedRight Y, by simpa using hY⟩,
          orEmbedPartialRight Set.univ Set.univ h⟩ = 1) ∧
      ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) → ∀ v, ∃ z : ℤ, Ψ v = (z : ℚ)) ∧
      (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
        ∀ v, Ψ v = 0 ∨ ∃ i : ℤ, Ψ v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let hExt : B₂ → OrElem A₁ A₂ := fun b₂ ↦ if hb : b₂ ∈ Y then .inr (h ⟨b₂, hb⟩) else .c2
  have hh_img : ∀ b₂ : B₂, hExt b₂ = .c2 ∨ ∃ a₂ ∈ (Set.univ : Set A₂), hExt b₂ = .inr a₂ := by
    intro b₂
    dsimp only [hExt]
    split_ifs with hb
    · exact Or.inr ⟨h ⟨b₂, hb⟩, trivial, rfl⟩
    · exact Or.inl rfl
  have hh_hom : ∀ {r} (R₂ : L₂.Relations r) (u : Fin r → B₂),
      RelMap R₂ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) (Set.univ : Set A₁)
        (Set.univ : Set A₂)).RelMap (.right R₂) (hExt ∘ u) := by
    intro r R₂ u hru
    by_cases hall : ∀ j, u j ∈ Y
    · left
      refine ⟨fun j ↦ h ⟨u j, hall j⟩, funext fun j ↦ ?_,
        h.map_rel R₂ (fun j ↦ ⟨u j, hall j⟩) hru⟩
      dsimp only [Function.comp_apply, hExt]
      exact dite_eq_left_of_eq_true (eq_true (hall j))
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      by_cases hallc : ∀ j, hExt (u j) = .c2
      · exact Or.inr (Or.inl hallc)
      · push Not at hallc
        obtain ⟨j₁, hj₁⟩ := hallc
        right; right
        refine ⟨fun m ↦ ?_, ⟨j₁, ?_⟩, ⟨j₀, dite_eq_right_of_eq_false (eq_false hj₀)⟩⟩
        · dsimp only [Function.comp_apply, hExt]
          split_ifs with hm
          · exact Or.inr ⟨h ⟨u m, hm⟩, rfl⟩
          · exact Or.inl rfl
        · dsimp only [Function.comp_apply, hExt] at hj₁ ⊢
          by_cases hm : u j₁ ∈ Y
          · rw [dite_eq_left_of_eq_true (eq_true hm)]
            exact ⟨h ⟨u j₁, hm⟩, trivial, rfl⟩
          · exact absurd (dite_eq_right_of_eq_false (eq_false hm)) hj₁
  obtain ⟨hsol, hint, hpsol⟩ := lem_hom_or_solution_left Set.univ Set.univ k Φ hΦ hExt hh_img hh_hom
  refine ⟨orLiftSolLeft Set.univ Set.univ k Φ hExt, hsol, ?_, ?_, hint, hpsol⟩
  · intro X f hnz
    by_cases hcond :
        (∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
          ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
        (∀ b₂ (hb : b₂ ∈ orRightProj X.1),
          f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = hExt b₂)
    · refine ⟨hcond.1, orLiftSolLeft_apply_pos Set.univ Set.univ k Φ hExt ⟨X, f⟩ hcond.1 hcond.2,
        fun b₂ hbX hbY ↦ ?_⟩
      rw [hcond.2 b₂ (mem_orRightProj.mpr hbX)]
      dsimp only [hExt]
      exact dite_eq_left_of_eq_true (eq_true hbY)
    · exact absurd (orLiftSolLeft_apply_neg Set.univ Set.univ k Φ hExt ⟨X, f⟩ hcond) hnz
  · intro hY
    have hL : ∀ b₁ (hb : b₁ ∈ orLeftProj (orEmbedRight (B₁ := B₁) Y)),
        ∃ a₁, orEmbedPartialRight (L₁ := L₁) (A₁ := A₁) (B₁ := B₁) Set.univ Set.univ h
          ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁ := fun b₁ hb ↦ by
      obtain ⟨_, _, hEq⟩ := mem_orEmbedRight.mp (mem_orLeftProj.mp hb)
      cases hEq
    have hR : ∀ b₂ (hb : b₂ ∈ orRightProj (orEmbedRight (B₁ := B₁) Y)),
        orEmbedPartialRight (L₁ := L₁) (A₁ := A₁) (B₁ := B₁) Set.univ Set.univ h
          ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = hExt b₂ := fun b₂ hb ↦ by
      have hbY : b₂ ∈ Y := by
        obtain ⟨b', hb', hEq⟩ := mem_orEmbedRight.mp (mem_orRightProj.mp hb)
        exact Sum.inr.inj hEq ▸ hb'
      rw [orEmbedPartialRight_apply (L₁ := L₁) Set.univ Set.univ h b₂ hbY]
      dsimp only [hExt]
      rw [dite_eq_left_of_eq_true (eq_true hbY)]
    rw [orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) Set.univ Set.univ k Φ hExt
      ⟨⟨orEmbedRight Y, by simpa using hY⟩,
        orEmbedPartialRight Set.univ Set.univ h⟩ hL hR]
    have hvar : (⟨⟨orLeftProj (orEmbedRight (B₁ := B₁) Y),
          (card_orLeftProj_le _).trans (by simpa using hY)⟩,
          orExtractLeft (orEmbedPartialRight Set.univ Set.univ h) hL⟩ : CSPVar L₁ B₁ A₁ k) =
        ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ := by
      have hEq : orLeftProj (orEmbedRight (B₁ := B₁) Y) = ∅ := by
        ext b₁; simp only [mem_orLeftProj, mem_orEmbedRight, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hEq⟩; cases hEq
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom L₁ (B := B₁) (A := A₁)) hEq)
        (Subsingleton.elim _ _)
    rw [hvar]
    have h2 := (isWidthKSolution_iff.mp hΦ).2
    rwa [sum_partialHomFinset_empty] at h2

/-- **Lemma 3.17 (`lem:hom-or-intractable-solution`, right side)**. -/
theorem lem_hom_or_intractable_solution_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (hΦ : IsWidthKSolution k Φ)
    (Y : Finset B₁) (h : PartialHom L₁ (B := B₁) (A := A₁) Y) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∃ Ψ : CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k → ℚ,
      IsWidthKSolution k Ψ ∧
      (∀ (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
         (f : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1),
        Ψ ⟨X, f⟩ ≠ 0 →
          ∃ hR : (∀ b₂ (hb : b₂ ∈ orRightProj X.1),
            ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂),
            Ψ ⟨X, f⟩ = Φ ⟨⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩,
              orExtractRight f hR⟩ ∧
            ∀ (b₁ : B₁) (hbX : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ X.1) (hbY : b₁ ∈ Y),
              f ⟨Sum.inl b₁, hbX⟩ = OrElem.inl (h ⟨b₁, hbY⟩)) ∧
      (∀ (hY : #Y ≤ k),
        Ψ ⟨⟨orEmbedLeft Y, by simpa using hY⟩,
          orEmbedPartialLeft Set.univ Set.univ h⟩ = 1) ∧
      ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) → ∀ v, ∃ z : ℤ, Ψ v = (z : ℚ)) ∧
      (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
        ∀ v, Ψ v = 0 ∨ ∃ i : ℤ, Ψ v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let hExt : B₁ → OrElem A₁ A₂ := fun b₁ ↦ if hb : b₁ ∈ Y then .inl (h ⟨b₁, hb⟩) else .c1
  have hh_img : ∀ b₁ : B₁, hExt b₁ = .c1 ∨ ∃ a₁ ∈ (Set.univ : Set A₁), hExt b₁ = .inl a₁ := by
    intro b₁
    dsimp only [hExt]
    split_ifs with hb
    · exact Or.inr ⟨h ⟨b₁, hb⟩, trivial, rfl⟩
    · exact Or.inl rfl
  have hh_hom : ∀ {r} (R₁ : L₁.Relations r) (u : Fin r → B₁),
      RelMap R₁ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) (Set.univ : Set A₁)
        (Set.univ : Set A₂)).RelMap (.left R₁) (hExt ∘ u) := by
    intro r R₁ u hru
    by_cases hall : ∀ j, u j ∈ Y
    · left
      refine ⟨fun j ↦ h ⟨u j, hall j⟩, funext fun j ↦ ?_,
        h.map_rel R₁ (fun j ↦ ⟨u j, hall j⟩) hru⟩
      dsimp only [Function.comp_apply, hExt]
      exact dite_eq_left_of_eq_true (eq_true (hall j))
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      by_cases hallc : ∀ j, hExt (u j) = .c1
      · exact Or.inr (Or.inl hallc)
      · push Not at hallc
        obtain ⟨j₁, hj₁⟩ := hallc
        right; right
        refine ⟨fun m ↦ ?_, ⟨j₁, ?_⟩, ⟨j₀, dite_eq_right_of_eq_false (eq_false hj₀)⟩⟩
        · dsimp only [Function.comp_apply, hExt]
          split_ifs with hm
          · exact Or.inr ⟨h ⟨u m, hm⟩, rfl⟩
          · exact Or.inl rfl
        · dsimp only [Function.comp_apply, hExt] at hj₁ ⊢
          by_cases hm : u j₁ ∈ Y
          · rw [dite_eq_left_of_eq_true (eq_true hm)]
            exact ⟨h ⟨u j₁, hm⟩, trivial, rfl⟩
          · exact absurd (dite_eq_right_of_eq_false (eq_false hm)) hj₁
  obtain ⟨hsol, hint, hpsol⟩ :=
    lem_hom_or_solution_right Set.univ Set.univ k Φ hΦ hExt hh_img hh_hom
  refine ⟨orLiftSolRight Set.univ Set.univ k Φ hExt, hsol, ?_, ?_, hint, hpsol⟩
  · intro X f hnz
    by_cases hcond :
        (∀ b₂ (hb : b₂ ∈ orRightProj X.1),
          ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
        (∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
          f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = hExt b₁)
    · refine ⟨hcond.1, orLiftSolRight_apply_pos Set.univ Set.univ k Φ hExt ⟨X, f⟩ hcond.1 hcond.2,
        fun b₁ hbX hbY ↦ ?_⟩
      rw [hcond.2 b₁ (mem_orLeftProj.mpr hbX)]
      dsimp only [hExt]
      exact dite_eq_left_of_eq_true (eq_true hbY)
    · exact absurd (orLiftSolRight_apply_neg Set.univ Set.univ k Φ hExt ⟨X, f⟩ hcond) hnz
  · intro hY
    have hR : ∀ b₂ (hb : b₂ ∈ orRightProj (orEmbedLeft (B₂ := B₂) Y)),
        ∃ a₂, orEmbedPartialLeft (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) Set.univ Set.univ h
          ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂ := fun b₂ hb ↦ by
      obtain ⟨_, _, hEq⟩ := mem_orEmbedLeft.mp (mem_orRightProj.mp hb)
      cases hEq
    have hL : ∀ b₁ (hb : b₁ ∈ orLeftProj (orEmbedLeft (B₂ := B₂) Y)),
        orEmbedPartialLeft (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) Set.univ Set.univ h
          ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = hExt b₁ := fun b₁ hb ↦ by
      have hbY : b₁ ∈ Y := by
        obtain ⟨b', hb', hEq⟩ := mem_orEmbedLeft.mp (mem_orLeftProj.mp hb)
        exact Sum.inl.inj hEq ▸ hb'
      rw [orEmbedPartialLeft_apply (L₂ := L₂) Set.univ Set.univ h b₁ hbY]
      dsimp only [hExt]
      rw [dite_eq_left_of_eq_true (eq_true hbY)]
    rw [orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) Set.univ Set.univ k Φ hExt
      ⟨⟨orEmbedLeft Y, by simpa using hY⟩,
        orEmbedPartialLeft Set.univ Set.univ h⟩ hR hL]
    have hvar : (⟨⟨orRightProj (orEmbedLeft (B₂ := B₂) Y),
          (card_orRightProj_le _).trans (by simpa using hY)⟩,
          orExtractRight (orEmbedPartialLeft Set.univ Set.univ h) hR⟩ : CSPVar L₂ B₂ A₂ k) =
        ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ := by
      have hEq : orRightProj (orEmbedLeft (B₂ := B₂) Y) = ∅ := by
        ext b₂; simp only [mem_orRightProj, mem_orEmbedLeft, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hEq⟩; cases hEq
      refine Sigma.ext (Subtype.ext hEq) ?_
      exact heq_of_eqRec_eq (congrArg (PartialHom L₂ (B := B₂) (A := A₂)) hEq)
        (Subsingleton.elim _ _)
    rw [hvar]
    have h2 := (isWidthKSolution_iff.mp hΦ).2
    rwa [sum_partialHomFinset_empty] at h2

end Papers.arxiv_2407_09097
