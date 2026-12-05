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

public import Papers.arxiv_2407_09097.HomOr
import Mathlib.Tactic.FinCases

/-!
# Homomorphism OR-Construction: Solution Lifting and Tractable Corollaries (Lemmas 3.7–3.10)

This module proves:
- **Lemma 3.7 (`lem:hom-or-solution`)**: lifting width-`k` solutions `Φ` (including integral and
  `p`-solutions) from `B_i` to `OR[B₁, B₂]` against `OR[A₁, A₂, W₁, W₂]`.
- **Lemma 3.8 (`lem:hom-or-tractable-k-consistency`)**: `k`-consistency lifting for `OR_T[A₁, A₂]`.
- **Lemma 3.9 (`lem:hom-or-tractable-solution`)**: solution lifting for `OR_T[A₁, A₂]`.
- **Lemma 3.10 (`lem:maltsevForOrConstruction`)**: `OR_T[A₁, A₂]` preserves Maltsev polymorphisms.
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

private theorem eqRec_partialHom_apply_lift {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {X Y : Finset B} (h : X = Y)
    (f : PartialHom L (B := B) (A := A) X) (x : B) (hxY : x ∈ Y) :
    (h ▸ f : PartialHom L (B := B) (A := A) Y) ⟨x, hxY⟩ = f ⟨x, h ▸ hxY⟩ := by
  subst h; rfl

/-! ### Lemma 3.7 (`lem:hom-or-solution`) -/

/-- Helper: restrict a right-side map `h : B₂ → W₂ ∪ {c₂}` to a partial hom on `orEmbedRight X₂`. -/
private def orRestrictMapRight {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (h : B₂ → OrElem A₁ A₂)
    (hh_hom : ∀ {r} (R₂ : L₂.Relations r) (u : Fin r → B₂),
      RelMap R₂ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂).RelMap (.right R₂) (h ∘ u))
    (X₂ : Finset B₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun x ↦
      match hx : x.1 with
      | Sum.inr b₂ => h b₂
      | Sum.inl _ => False.elim (by
          obtain ⟨_, _, heq⟩ := mem_orEmbedRight.mp (hx ▸ x.2); cases heq)
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
          cases h'
      | right R₂ =>
        obtain ⟨u, hu, hru⟩ := ht
        have heq_f : (fun j ↦ match hx : (t j).1 with
              | Sum.inr b₂ => h b₂
              | Sum.inl _ => False.elim (by
                  obtain ⟨_, _, heq⟩ := mem_orEmbedRight.mp (hx ▸ (t j).2); cases heq)) =
            h ∘ u := by
          funext j
          have hj := congrFun hu j
          dsimp only [Function.comp_apply] at hj ⊢
          split
          · rename_i b₂ hb₂; exact congrArg h (Sum.inr.inj (hb₂.symm.trans hj))
          · rename_i b₁ hb₁; cases hb₁.symm.trans hj
        rw [heq_f]
        exact hh_hom R₂ u hru
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, _⟩ := ht
        dsimp only at hb₁
        have hmem := (t 0).2
        rw [hb₁] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
        cases h' }

/-- Helper: restrict a left-side map `h : B₁ → W₁ ∪ {c₁}` to a partial hom on `orEmbedLeft X₁`. -/
private def orRestrictMapLeft {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (h : B₁ → OrElem A₁ A₂)
    (hh_hom : ∀ {r} (R₁ : L₁.Relations r) (u : Fin r → B₁),
      RelMap R₁ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂).RelMap (.left R₁) (h ∘ u))
    (X₁ : Finset B₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun x ↦
      match hx : x.1 with
      | Sum.inl b₁ => h b₁
      | Sum.inr _ => False.elim (by
          obtain ⟨_, _, heq⟩ := mem_orEmbedLeft.mp (hx ▸ x.2); cases heq)
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, hru⟩ := ht
        have heq_f : (fun j ↦ match hx : (t j).1 with
              | Sum.inl b₁ => h b₁
              | Sum.inr _ => False.elim (by
                  obtain ⟨_, _, heq⟩ := mem_orEmbedLeft.mp (hx ▸ (t j).2); cases heq)) =
            h ∘ u := by
          funext j
          have hj := congrFun hu j
          dsimp only [Function.comp_apply] at hj ⊢
          split
          · rename_i b₁ hb₁; exact congrArg h (Sum.inl.inj (hb₁.symm.trans hj))
          · rename_i b₂ hb₂; cases hb₂.symm.trans hj
        rw [heq_f]
        exact hh_hom R₁ u hru
      | right R₂ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
          cases h'
      | sep =>
        obtain ⟨_, ⟨b₂, hb₂⟩⟩ := ht
        dsimp only at hb₂
        have hmem := (t 1).2
        rw [hb₂] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
        cases h' }

/-- **Lemma 3.7 (`lem:hom-or-solution`, left side)**: Lifting a width-`k` solution `Φ` on `B₁` via
a homomorphism `h : B₂ → A[W₂ ∪ {c₂}]` yields a width-`k` solution `orLiftSolLeft W₁ W₂ k Φ h` on
`OR[B₁, B₂]`, preserving integrality and `p`-solutions. -/
theorem lem_hom_or_solution_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (hΦ : IsWidthKSolution k Φ)
    (h : B₂ → OrElem A₁ A₂)
    (hh_img : ∀ b₂ : B₂, h b₂ = .c2 ∨ ∃ a₂ ∈ W₂, h b₂ = .inr a₂)
    (hh_hom : ∀ {r} (R₂ : L₂.Relations r) (u : Fin r → B₂),
      RelMap R₂ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂).RelMap (.right R₂) (h ∘ u)) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    IsWidthKSolution k (orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) →
      ∀ v, ∃ z : ℤ, orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = 0 ∨
        ∃ i : ℤ, orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let Ψ := orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
  refine ⟨?_, ?_, ?_⟩
  · rw [isWidthKSolution_iff]
    constructor
    · intro X hX b hb
      dsimp only
      intro g
      let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
      let _ : DecidableEq B₁ := Classical.decEq _
      let _ : DecidableEq B₂ := Classical.decEq _
      by_cases hcond :
          (∀ b₁ (hb₁ : b₁ ∈ orLeftProj (X.erase b)),
            ∃ a₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = .inl a₁) ∧
          (∀ b₂ (hb₂ : b₂ ∈ orRightProj (X.erase b)),
            g ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = h b₂)
      · obtain ⟨hL, hR⟩ := hcond
        -- Helper: build `f : PartialHom _ X` from `f₁ : PartialHom L₁ (orLeftProj X)` and `h`.
        let mkF_raw (f₁ : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X)) :=
          let e₁ := orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) W₁ W₂ f₁
          let e₂ := orRestrictMapRight (L₁ := L₁) (B₁ := B₁) W₁ W₂ h hh_hom (orRightProj X)
          have he₁ : ∀ x, ∃ a₁, e₁ x = .inl a₁ := fun x ↦ by
            obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
            have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
            rw [hx, orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ f₁ b₁ hb₁]
            exact ⟨f₁ ⟨b₁, hb₁⟩, rfl⟩
          have he₂ : ∀ y, e₂ y = .c2 ∨ ∃ a₂ ∈ W₂, e₂ y = .inr a₂ := fun y ↦ by
            obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp y.2
            have hy : y = ⟨Sum.inr b₂, hEq ▸ y.2⟩ := Subtype.ext hEq
            rw [hy]; exact hh_img b₂
          orCompose W₁ W₂ e₁ e₂ (Or.inl ⟨he₁, he₂⟩)
        let mkF : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X) →
            PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X := fun f₁ ↦
          (orEmbed_proj_union X) ▸ mkF_raw f₁
        have hmkF_inl : ∀ (f₁ : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X))
            (b₁ : B₁) (hb₁ : b₁ ∈ orLeftProj X),
            mkF f₁ ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = OrElem.inl (f₁ ⟨b₁, hb₁⟩) := by
          intro f₁ b₁ hb₁
          have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (orLeftProj X) :=
            mem_orEmbedLeft.mpr ⟨b₁, hb₁, rfl⟩
          have hcast := eqRec_partialHom_apply_lift (orEmbed_proj_union X) (mkF_raw f₁) (Sum.inl b₁)
            (mem_orLeftProj.mp hb₁)
          change ((orEmbed_proj_union X) ▸ mkF_raw f₁) _ = _
          rw [hcast, orCompose_left W₁ W₂ _ _ _ ⟨Sum.inl b₁, hmem⟩]
          exact orEmbedPartialLeft_apply (L₂ := L₂) (B₂ := B₂) W₁ W₂ f₁ b₁ hb₁ hmem
        have hmkF_inr : ∀ (f₁ : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X))
            (b₂ : B₂) (hb₂ : b₂ ∈ orRightProj X),
            mkF f₁ ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = h b₂ := by
          intro f₁ b₂ hb₂
          have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (orRightProj X) :=
            mem_orEmbedRight.mpr ⟨b₂, hb₂, rfl⟩
          have hcast := eqRec_partialHom_apply_lift (orEmbed_proj_union X) (mkF_raw f₁) (Sum.inr b₂)
            (mem_orRightProj.mp hb₂)
          change ((orEmbed_proj_union X) ▸ mkF_raw f₁) _ = _
          rw [hcast, orCompose_right W₁ W₂ _ _ _ ⟨Sum.inr b₂, hmem⟩]
          rfl
        cases b with
        | inr b₂ =>
          have hLp : orLeftProj (X.erase (Sum.inr b₂)) = orLeftProj X := by
            ext b₁; simp [mem_orLeftProj, Finset.mem_erase]
          let f₁ : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X) :=
            hLp ▸ orExtractLeft g hL
          have hf₁_spec : ∀ b₁ (hb₁ : b₁ ∈ orLeftProj X),
              OrElem.inl (f₁ ⟨b₁, hb₁⟩) = g ⟨Sum.inl b₁, mem_orLeftProj.mp (hLp.symm ▸ hb₁)⟩ := by
            intro b₁ hb₁
            have h1 := eqRec_partialHom_apply_lift hLp (orExtractLeft g hL) b₁ hb₁
            change OrElem.inl (f₁ ⟨b₁, hb₁⟩) = _
            rw [h1, orExtractLeft_spec]
          let f' := mkF f₁
          have hf'_mem : f' ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂)
              (A := OrElem A₁ A₂) X).filter
              (fun f ↦ f.restrict (Finset.erase_subset (Sum.inr b₂) X) = g) := by
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            cases x with
            | inl b₁ =>
              have hb₁ : b₁ ∈ orLeftProj X := mem_orLeftProj.mpr (Finset.erase_subset _ _ hx)
              change mkF f₁ ⟨Sum.inl b₁, Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inl b₁, hx⟩
              rw [hmkF_inl f₁ b₁ hb₁, hf₁_spec b₁ hb₁]
            | inr b₂' =>
              have hb₂'e : b₂' ∈ orRightProj (X.erase (Sum.inr b₂)) := mem_orRightProj.mpr hx
              have hb₂' : b₂' ∈ orRightProj X := mem_orRightProj.mpr (Finset.erase_subset _ _ hx)
              change mkF f₁ ⟨Sum.inr b₂', Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inr b₂', hx⟩
              rw [hmkF_inr f₁ b₂' hb₂', hR b₂' hb₂'e]
          rw [Finset.sum_eq_single f']
          · have hL' : ∀ b₁ (hb₁ : b₁ ∈ orLeftProj X),
                ∃ a₁, f' ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = .inl a₁ :=
              fun b₁ hb₁ ↦ ⟨f₁ ⟨b₁, hb₁⟩, hmkF_inl f₁ b₁ hb₁⟩
            have hR' : ∀ b₂' (hb₂' : b₂' ∈ orRightProj X),
                f' ⟨Sum.inr b₂', mem_orRightProj.mp hb₂'⟩ = h b₂' :=
              fun b₂' hb₂' ↦ hmkF_inr f₁ b₂' hb₂'
            rw [orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f'⟩ hL' hR',
              orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
                ⟨⟨X.erase (Sum.inr b₂), Finset.card_erase_le.trans hX⟩, g⟩ hL hR]
            congr 1
            refine Sigma.ext (Subtype.ext hLp.symm) ?_
            have heq_ext : orExtractLeft f' hL' = f₁ := by
              ext b
              apply OrElem.inl.inj (A₂ := A₂)
              change OrElem.inl (orExtractLeft f' hL' b) = OrElem.inl (f₁ b)
              rw [orExtractLeft_spec, hmkF_inl f₁ b.1 b.2]
            rw [heq_ext]
            exact (eqRec_heq hLp (orExtractLeft g hL))
          · intro f hf hne
            by_contra hnz
            by_cases hcf :
                (∀ b₁ (hb₁ : b₁ ∈ orLeftProj X),
                  ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = .inl a₁) ∧
                (∀ b₂' (hb₂' : b₂' ∈ orRightProj X),
                  f ⟨Sum.inr b₂', mem_orRightProj.mp hb₂'⟩ = h b₂')
            · apply hne
              ext ⟨x, hx⟩
              cases x with
              | inl b₁ =>
                have hx_e : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ X.erase (Sum.inr b₂) :=
                  Finset.mem_erase.mpr ⟨by simp, hx⟩
                have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
                    (X.erase (Sum.inr b₂)) ↦ p ⟨Sum.inl b₁, hx_e⟩) (Finset.mem_filter.mp hf).2
                change f ⟨Sum.inl b₁, hx⟩ = g ⟨Sum.inl b₁, hx_e⟩ at hres
                change f ⟨Sum.inl b₁, hx⟩ = mkF f₁ ⟨Sum.inl b₁, hx⟩
                rw [hres, hmkF_inl f₁ b₁ (mem_orLeftProj.mpr hx),
                  hf₁_spec b₁ (mem_orLeftProj.mpr hx)]
              | inr b₂' =>
                change f ⟨Sum.inr b₂', hx⟩ = mkF f₁ ⟨Sum.inr b₂', hx⟩
                rw [hcf.2 b₂' (mem_orRightProj.mpr hx), hmkF_inr f₁ b₂' (mem_orRightProj.mpr hx)]
            · exact hnz (orLiftSolLeft_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
                ⟨⟨X, hX⟩, f⟩ hcf)
          · intro hnot; exact absurd hf'_mem hnot
        | inl b₁ =>
          have hLp : orLeftProj (X.erase (Sum.inl b₁)) = (orLeftProj X).erase b₁ := by
            ext b'; simp [mem_orLeftProj, Finset.mem_erase]
          have hRp : orRightProj (X.erase (Sum.inl b₁)) = orRightProj X := by
            ext b₂; simp [mem_orRightProj, Finset.mem_erase]
          let g₁ : PartialHom L₁ (B := B₁) (A := A₁) ((orLeftProj X).erase b₁) :=
            hLp ▸ orExtractLeft g hL
          have hg₁_spec : ∀ b' (hb' : b' ∈ (orLeftProj X).erase b₁),
              OrElem.inl (g₁ ⟨b', hb'⟩) =
                g ⟨Sum.inl b', mem_orLeftProj.mp (hLp.symm ▸ hb')⟩ := by
            intro b' hb'
            have h1 := eqRec_partialHom_apply_lift hLp (orExtractLeft g hL) b' hb'
            change OrElem.inl (g₁ ⟨b', hb'⟩) = _
            rw [h1, orExtractLeft_spec]
          have hΦ_eq := lem_csp_iso_subsets hΦ ((card_orLeftProj_le X).trans hX)
            (Finset.erase_subset b₁ (orLeftProj X)) g₁
          have hrhs : Ψ ⟨⟨X.erase (Sum.inl b₁), Finset.card_erase_le.trans hX⟩, g⟩ =
              Φ ⟨⟨(orLeftProj X).erase b₁,
                Finset.card_erase_le.trans ((card_orLeftProj_le X).trans hX)⟩, g₁⟩ := by
            change orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = _
            rw [orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
              ⟨⟨X.erase (Sum.inl b₁), Finset.card_erase_le.trans hX⟩, g⟩ hL hR]
            congr 1
            refine Sigma.ext (Subtype.ext hLp) ?_
            exact (eqRec_heq hLp (orExtractLeft g hL)).symm
          change _ = Ψ _
          rw [hrhs, ← hΦ_eq]
          let S₁ := @Finset.filter (PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X))
            (fun f₁ ↦ f₁.restrict (Finset.erase_subset b₁ (orLeftProj X)) = g₁)
            (Classical.decPred _)
            (partialHomFinset (L := L₁) (B := B₁) (A := A₁) (orLeftProj X))
          let S := (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂)
              (A := OrElem A₁ A₂) X).filter
            (fun f ↦ f.restrict (Finset.erase_subset (Sum.inl b₁) X) = g)
          have hsub_img : S₁.image mkF ⊆ S := by
            intro f hf
            obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hf
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            cases x with
            | inl b' =>
              have hb'e : b' ∈ (orLeftProj X).erase b₁ := hLp ▸ mem_orLeftProj.mpr hx
              have hb'X : b' ∈ orLeftProj X := Finset.erase_subset b₁ _ hb'e
              change mkF f₁ ⟨Sum.inl b', Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inl b', hx⟩
              rw [hmkF_inl f₁ b' hb'X]
              have hres := congrArg (fun p : PartialHom L₁ (B := B₁) (A := A₁)
                  ((orLeftProj X).erase b₁) ↦ p ⟨b', hb'e⟩)
                ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₁).2
              change f₁ ⟨b', hb'X⟩ = g₁ ⟨b', hb'e⟩ at hres
              rw [hres, hg₁_spec b' hb'e]
            | inr b₂ =>
              have hb₂e : b₂ ∈ orRightProj (X.erase (Sum.inl b₁)) := mem_orRightProj.mpr hx
              have hb₂X : b₂ ∈ orRightProj X := hRp ▸ hb₂e
              change mkF f₁ ⟨Sum.inr b₂, Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inr b₂, hx⟩
              rw [hmkF_inr f₁ b₂ hb₂X, hR b₂ hb₂e]
          have hzero : ∀ f ∈ S, f ∉ S₁.image mkF → Ψ ⟨⟨X, hX⟩, f⟩ = 0 := by
            intro f hf hnot
            change orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = 0
            by_cases hcf :
                (∀ b' (hb' : b' ∈ orLeftProj X),
                  ∃ a₁, f ⟨Sum.inl b', mem_orLeftProj.mp hb'⟩ = .inl a₁) ∧
                (∀ b₂ (hb₂ : b₂ ∈ orRightProj X),
                  f ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = h b₂)
            · exfalso; apply hnot
              let f₁ := orExtractLeft f hcf.1
              refine Finset.mem_image.mpr ⟨f₁,
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_partialHomFinset _, ?_⟩,
                ?_⟩
              · ext ⟨b', hb'⟩
                apply OrElem.inl.inj (A₂ := A₂)
                change OrElem.inl (orExtractLeft f hcf.1 _) = OrElem.inl (g₁ ⟨b', hb'⟩)
                rw [orExtractLeft_spec, hg₁_spec b' hb']
                have hx_e : (Sum.inl b' : B₁ ⊕ B₂) ∈ X.erase (Sum.inl b₁) :=
                  mem_orLeftProj.mp (hLp.symm ▸ hb')
                have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
                    (X.erase (Sum.inl b₁)) ↦ p ⟨Sum.inl b', hx_e⟩) (Finset.mem_filter.mp hf).2
                exact hres
              · ext ⟨x, hx⟩
                cases x with
                | inl b' =>
                  change mkF f₁ ⟨Sum.inl b', hx⟩ = f ⟨Sum.inl b', hx⟩
                  rw [hmkF_inl f₁ b' (mem_orLeftProj.mpr hx)]
                  exact orExtractLeft_spec f hcf.1 ⟨b', mem_orLeftProj.mpr hx⟩
                | inr b₂ =>
                  change mkF f₁ ⟨Sum.inr b₂, hx⟩ = f ⟨Sum.inr b₂, hx⟩
                  rw [hmkF_inr f₁ b₂ (mem_orRightProj.mpr hx), hcf.2 b₂ (mem_orRightProj.mpr hx)]
            · exact orLiftSolLeft_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f⟩ hcf
          have hinj : Set.InjOn mkF (S₁ : Set _) := by
            intro f₁ _ f₁' _ hEq
            ext ⟨b', hb'⟩
            apply OrElem.inl.inj (A₂ := A₂)
            have := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X ↦
              p ⟨Sum.inl b', mem_orLeftProj.mp hb'⟩) hEq
            rw [hmkF_inl f₁ b' hb', hmkF_inl f₁' b' hb'] at this
            exact this
          have hsum1 := (Finset.sum_subset hsub_img hzero).symm.trans (Finset.sum_image hinj)
          change ∑ f ∈ S, Ψ ⟨⟨X, hX⟩, f⟩ = _
          rw [hsum1]
          refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
          have hL' : ∀ b' (hb' : b' ∈ orLeftProj X),
              ∃ a₁, mkF f₁ ⟨Sum.inl b', mem_orLeftProj.mp hb'⟩ = .inl a₁ :=
            fun b' hb' ↦ ⟨f₁ ⟨b', hb'⟩, hmkF_inl f₁ b' hb'⟩
          have hR' : ∀ b₂ (hb₂ : b₂ ∈ orRightProj X),
              mkF f₁ ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = h b₂ :=
            fun b₂ hb₂ ↦ hmkF_inr f₁ b₂ hb₂
          change orLiftSolLeft (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = _
          rw [orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, mkF f₁⟩ hL' hR']
          congr 2
          ext ⟨b', hb'⟩
          apply OrElem.inl.inj (A₂ := A₂)
          change OrElem.inl (orExtractLeft (mkF f₁) hL' ⟨b', hb'⟩) = OrElem.inl (f₁ ⟨b', hb'⟩)
          rw [orExtractLeft_spec, hmkF_inl f₁ b' hb']
      · rw [orLiftSolLeft_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
          ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ hcond]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        apply orLiftSolLeft_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f⟩
        intro ⟨hL, hR⟩
        apply hcond
        refine ⟨fun b₁ hb₁ ↦ ?_, fun b₂ hb₂ ↦ ?_⟩
        · have hx : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ X.erase b := mem_orLeftProj.mp hb₁
          have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (X.erase b) ↦ p ⟨Sum.inl b₁, hx⟩) (Finset.mem_filter.mp hf).2
          rw [← hres]
          exact hL b₁ (orLeftProj_mono (Finset.erase_subset b X) hb₁)
        · have hx : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ X.erase b := mem_orRightProj.mp hb₂
          have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (X.erase b) ↦ p ⟨Sum.inr b₂, hx⟩) (Finset.mem_filter.mp hf).2
          rw [← hres]
          exact hR b₂ (orRightProj_mono (Finset.erase_subset b X) hb₂)
    · rw [sum_partialHomFinset_empty]
      have hL : ∀ b₁ (hb₁ : b₁ ∈ orLeftProj (∅ : Finset (B₁ ⊕ B₂))),
          ∃ a₁, (PartialHom.empty (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂))
            ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = .inl a₁ :=
        fun _ hb₁ ↦ False.elim (by simp [mem_orLeftProj] at hb₁)
      have hR : ∀ b₂ (hb₂ : b₂ ∈ orRightProj (∅ : Finset (B₁ ⊕ B₂))),
          (PartialHom.empty (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂))
            ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = h b₂ :=
        fun _ hb₂ ↦ False.elim (by simp [mem_orRightProj] at hb₂)
      rw [orLiftSolLeft_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
        ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ hL hR]
      have hvar : (⟨⟨orLeftProj (∅ : Finset (B₁ ⊕ B₂)),
            (card_orLeftProj_le ∅).trans (Nat.zero_le k)⟩,
            orExtractLeft PartialHom.empty hL⟩ : CSPVar L₁ B₁ A₁ k) =
          ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ := by
        have hEq : orLeftProj (∅ : Finset (B₁ ⊕ B₂)) = ∅ := by ext b; simp [mem_orLeftProj]
        refine Sigma.ext (Subtype.ext hEq) ?_
        exact heq_of_eqRec_eq (congrArg (PartialHom L₁ (B := B₁) (A := A₁)) hEq)
          (Subsingleton.elim _ _)
      rw [hvar]
      have h2 := (isWidthKSolution_iff.mp hΦ).2
      rwa [sum_partialHomFinset_empty] at h2
  · intro hint v
    by_cases hcond :
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          ∃ a₁, v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = h b₂)
    · rw [orLiftSolLeft_apply_pos W₁ W₂ k Φ h v hcond.1 hcond.2]; exact hint _
    · rw [orLiftSolLeft_apply_neg W₁ W₂ k Φ h v hcond]; exact ⟨0, by simp⟩
  · intro p hp v
    by_cases hcond :
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          ∃ a₁, v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = h b₂)
    · rw [orLiftSolLeft_apply_pos W₁ W₂ k Φ h v hcond.1 hcond.2]; exact hp _
    · rw [orLiftSolLeft_apply_neg W₁ W₂ k Φ h v hcond]; exact Or.inl rfl

/-- **Lemma 3.7 (`lem:hom-or-solution`, right side)**: Symmetric lifting of a width-`k` solution
`Φ` on `B₂` via `h : B₁ → A[W₁ ∪ {c₁}]`. -/
theorem lem_hom_or_solution_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (hΦ : IsWidthKSolution k Φ)
    (h : B₁ → OrElem A₁ A₂)
    (hh_img : ∀ b₁ : B₁, h b₁ = .c1 ∨ ∃ a₁ ∈ W₁, h b₁ = .inl a₁)
    (hh_hom : ∀ {r} (R₁ : L₁.Relations r) (u : Fin r → B₁),
      RelMap R₁ u → (orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂).RelMap (.left R₁) (h ∘ u)) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    IsWidthKSolution k (orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) →
      ∀ v, ∃ z : ℤ, orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = 0 ∨
        ∃ i : ℤ, orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h v = (p : ℚ) ^ i) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let Ψ := orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
  refine ⟨?_, ?_, ?_⟩
  · rw [isWidthKSolution_iff]
    constructor
    · intro X hX b hb
      dsimp only
      intro g
      let _ : DecidableEq (B₁ ⊕ B₂) := Classical.decEq _
      let _ : DecidableEq B₁ := Classical.decEq _
      let _ : DecidableEq B₂ := Classical.decEq _
      by_cases hcond :
          (∀ b₂ (hb₂ : b₂ ∈ orRightProj (X.erase b)),
            ∃ a₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = .inr a₂) ∧
          (∀ b₁ (hb₁ : b₁ ∈ orLeftProj (X.erase b)),
            g ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = h b₁)
      · obtain ⟨hR, hL⟩ := hcond
        let mkF_raw (f₂ : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X)) :=
          let e₁ := orRestrictMapLeft (L₂ := L₂) (B₂ := B₂) W₁ W₂ h hh_hom (orLeftProj X)
          let e₂ := orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) W₁ W₂ f₂
          have he₂ : ∀ y, ∃ a₂, e₂ y = .inr a₂ := fun y ↦ by
            obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp y.2
            have hy : y = ⟨Sum.inr b₂, hEq ▸ y.2⟩ := Subtype.ext hEq
            rw [hy, orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ f₂ b₂ hb₂]
            exact ⟨f₂ ⟨b₂, hb₂⟩, rfl⟩
          have he₁ : ∀ x, e₁ x = .c1 ∨ ∃ a₁ ∈ W₁, e₁ x = .inl a₁ := fun x ↦ by
            obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
            have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
            rw [hx]; exact hh_img b₁
          orCompose W₁ W₂ e₁ e₂ (Or.inr ⟨he₂, he₁⟩)
        let mkF : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X) →
            PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X := fun f₂ ↦
          (orEmbed_proj_union X) ▸ mkF_raw f₂
        have hmkF_inr : ∀ (f₂ : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X))
            (b₂ : B₂) (hb₂ : b₂ ∈ orRightProj X),
            mkF f₂ ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = OrElem.inr (f₂ ⟨b₂, hb₂⟩) := by
          intro f₂ b₂ hb₂
          have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (orRightProj X) :=
            mem_orEmbedRight.mpr ⟨b₂, hb₂, rfl⟩
          have hcast := eqRec_partialHom_apply_lift (orEmbed_proj_union X) (mkF_raw f₂) (Sum.inr b₂)
            (mem_orRightProj.mp hb₂)
          change ((orEmbed_proj_union X) ▸ mkF_raw f₂) _ = _
          rw [hcast, orCompose_right W₁ W₂ _ _ _ ⟨Sum.inr b₂, hmem⟩]
          exact orEmbedPartialRight_apply (L₁ := L₁) (B₁ := B₁) W₁ W₂ f₂ b₂ hb₂ hmem
        have hmkF_inl : ∀ (f₂ : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X))
            (b₁ : B₁) (hb₁ : b₁ ∈ orLeftProj X),
            mkF f₂ ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = h b₁ := by
          intro f₂ b₁ hb₁
          have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (orLeftProj X) :=
            mem_orEmbedLeft.mpr ⟨b₁, hb₁, rfl⟩
          have hcast := eqRec_partialHom_apply_lift (orEmbed_proj_union X) (mkF_raw f₂) (Sum.inl b₁)
            (mem_orLeftProj.mp hb₁)
          change ((orEmbed_proj_union X) ▸ mkF_raw f₂) _ = _
          rw [hcast, orCompose_left W₁ W₂ _ _ _ ⟨Sum.inl b₁, hmem⟩]
          rfl
        cases b with
        | inl b₁ =>
          have hRp : orRightProj (X.erase (Sum.inl b₁)) = orRightProj X := by
            ext b₂; simp [mem_orRightProj, Finset.mem_erase]
          let f₂ : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X) :=
            hRp ▸ orExtractRight g hR
          have hf₂_spec : ∀ b₂ (hb₂ : b₂ ∈ orRightProj X),
              OrElem.inr (f₂ ⟨b₂, hb₂⟩) = g ⟨Sum.inr b₂, mem_orRightProj.mp (hRp.symm ▸ hb₂)⟩ := by
            intro b₂ hb₂
            have h1 := eqRec_partialHom_apply_lift hRp (orExtractRight g hR) b₂ hb₂
            change OrElem.inr (f₂ ⟨b₂, hb₂⟩) = _
            rw [h1, orExtractRight_spec]
          let f' := mkF f₂
          have hf'_mem : f' ∈ (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂)
              (A := OrElem A₁ A₂) X).filter
              (fun f ↦ f.restrict (Finset.erase_subset (Sum.inl b₁) X) = g) := by
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            cases x with
            | inr b₂ =>
              have hb₂ : b₂ ∈ orRightProj X := mem_orRightProj.mpr (Finset.erase_subset _ _ hx)
              change mkF f₂ ⟨Sum.inr b₂, Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inr b₂, hx⟩
              rw [hmkF_inr f₂ b₂ hb₂, hf₂_spec b₂ hb₂]
            | inl b₁' =>
              have hb₁'e : b₁' ∈ orLeftProj (X.erase (Sum.inl b₁)) := mem_orLeftProj.mpr hx
              have hb₁' : b₁' ∈ orLeftProj X := mem_orLeftProj.mpr (Finset.erase_subset _ _ hx)
              change mkF f₂ ⟨Sum.inl b₁', Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inl b₁', hx⟩
              rw [hmkF_inl f₂ b₁' hb₁', hL b₁' hb₁'e]
          rw [Finset.sum_eq_single f']
          · have hR' : ∀ b₂ (hb₂ : b₂ ∈ orRightProj X),
                ∃ a₂, f' ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = .inr a₂ :=
              fun b₂ hb₂ ↦ ⟨f₂ ⟨b₂, hb₂⟩, hmkF_inr f₂ b₂ hb₂⟩
            have hL' : ∀ b₁' (hb₁' : b₁' ∈ orLeftProj X),
                f' ⟨Sum.inl b₁', mem_orLeftProj.mp hb₁'⟩ = h b₁' :=
              fun b₁' hb₁' ↦ hmkF_inl f₂ b₁' hb₁'
            rw [orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f'⟩ hR' hL',
              orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
                ⟨⟨X.erase (Sum.inl b₁), Finset.card_erase_le.trans hX⟩, g⟩ hR hL]
            congr 1
            refine Sigma.ext (Subtype.ext hRp.symm) ?_
            have heq_ext : orExtractRight f' hR' = f₂ := by
              ext b
              apply OrElem.inr.inj (A₁ := A₁)
              change OrElem.inr (orExtractRight f' hR' b) = OrElem.inr (f₂ b)
              rw [orExtractRight_spec, hmkF_inr f₂ b.1 b.2]
            rw [heq_ext]
            exact (eqRec_heq hRp (orExtractRight g hR))
          · intro f hf hne
            by_contra hnz
            by_cases hcf :
                (∀ b₂ (hb₂ : b₂ ∈ orRightProj X),
                  ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = .inr a₂) ∧
                (∀ b₁' (hb₁' : b₁' ∈ orLeftProj X),
                  f ⟨Sum.inl b₁', mem_orLeftProj.mp hb₁'⟩ = h b₁')
            · apply hne
              ext ⟨x, hx⟩
              cases x with
              | inr b₂ =>
                have hx_e : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ X.erase (Sum.inl b₁) :=
                  Finset.mem_erase.mpr ⟨by simp, hx⟩
                have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
                    (X.erase (Sum.inl b₁)) ↦ p ⟨Sum.inr b₂, hx_e⟩) (Finset.mem_filter.mp hf).2
                change f ⟨Sum.inr b₂, hx⟩ = g ⟨Sum.inr b₂, hx_e⟩ at hres
                change f ⟨Sum.inr b₂, hx⟩ = mkF f₂ ⟨Sum.inr b₂, hx⟩
                rw [hres, hmkF_inr f₂ b₂ (mem_orRightProj.mpr hx),
                  hf₂_spec b₂ (mem_orRightProj.mpr hx)]
              | inl b₁' =>
                change f ⟨Sum.inl b₁', hx⟩ = mkF f₂ ⟨Sum.inl b₁', hx⟩
                rw [hcf.2 b₁' (mem_orLeftProj.mpr hx), hmkF_inl f₂ b₁' (mem_orLeftProj.mpr hx)]
            · exact hnz (orLiftSolRight_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
                ⟨⟨X, hX⟩, f⟩ hcf)
          · intro hnot; exact absurd hf'_mem hnot
        | inr b₂ =>
          have hRp : orRightProj (X.erase (Sum.inr b₂)) = (orRightProj X).erase b₂ := by
            ext b'; simp [mem_orRightProj, Finset.mem_erase]
          have hLp : orLeftProj (X.erase (Sum.inr b₂)) = orLeftProj X := by
            ext b₁; simp [mem_orLeftProj, Finset.mem_erase]
          let g₂ : PartialHom L₂ (B := B₂) (A := A₂) ((orRightProj X).erase b₂) :=
            hRp ▸ orExtractRight g hR
          have hg₂_spec : ∀ b' (hb' : b' ∈ (orRightProj X).erase b₂),
              OrElem.inr (g₂ ⟨b', hb'⟩) =
                g ⟨Sum.inr b', mem_orRightProj.mp (hRp.symm ▸ hb')⟩ := by
            intro b' hb'
            have h1 := eqRec_partialHom_apply_lift hRp (orExtractRight g hR) b' hb'
            change OrElem.inr (g₂ ⟨b', hb'⟩) = _
            rw [h1, orExtractRight_spec]
          have hΦ_eq := lem_csp_iso_subsets hΦ ((card_orRightProj_le X).trans hX)
            (Finset.erase_subset b₂ (orRightProj X)) g₂
          have hrhs : Ψ ⟨⟨X.erase (Sum.inr b₂), Finset.card_erase_le.trans hX⟩, g⟩ =
              Φ ⟨⟨(orRightProj X).erase b₂,
                Finset.card_erase_le.trans ((card_orRightProj_le X).trans hX)⟩, g₂⟩ := by
            change orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = _
            rw [orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
              ⟨⟨X.erase (Sum.inr b₂), Finset.card_erase_le.trans hX⟩, g⟩ hR hL]
            congr 1
            refine Sigma.ext (Subtype.ext hRp) ?_
            exact (eqRec_heq hRp (orExtractRight g hR)).symm
          change _ = Ψ _
          rw [hrhs, ← hΦ_eq]
          let S₂ := @Finset.filter (PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X))
            (fun f₂ ↦ f₂.restrict (Finset.erase_subset b₂ (orRightProj X)) = g₂)
            (Classical.decPred _)
            (partialHomFinset (L := L₂) (B := B₂) (A := A₂) (orRightProj X))
          let S := (partialHomFinset (L := orLang L₁ L₂) (B := B₁ ⊕ B₂)
              (A := OrElem A₁ A₂) X).filter
            (fun f ↦ f.restrict (Finset.erase_subset (Sum.inr b₂) X) = g)
          have hsub_img : S₂.image mkF ⊆ S := by
            intro f hf
            obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hf
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            cases x with
            | inr b' =>
              have hb'e : b' ∈ (orRightProj X).erase b₂ := hRp ▸ mem_orRightProj.mpr hx
              have hb'X : b' ∈ orRightProj X := Finset.erase_subset b₂ _ hb'e
              change mkF f₂ ⟨Sum.inr b', Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inr b', hx⟩
              rw [hmkF_inr f₂ b' hb'X]
              have hres := congrArg (fun p : PartialHom L₂ (B := B₂) (A := A₂)
                  ((orRightProj X).erase b₂) ↦ p ⟨b', hb'e⟩)
                ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₂).2
              change f₂ ⟨b', hb'X⟩ = g₂ ⟨b', hb'e⟩ at hres
              rw [hres, hg₂_spec b' hb'e]
            | inl b₁ =>
              have hb₁e : b₁ ∈ orLeftProj (X.erase (Sum.inr b₂)) := mem_orLeftProj.mpr hx
              have hb₁X : b₁ ∈ orLeftProj X := hLp ▸ hb₁e
              change mkF f₂ ⟨Sum.inl b₁, Finset.erase_subset _ _ hx⟩ = g ⟨Sum.inl b₁, hx⟩
              rw [hmkF_inl f₂ b₁ hb₁X, hL b₁ hb₁e]
          have hzero : ∀ f ∈ S, f ∉ S₂.image mkF → Ψ ⟨⟨X, hX⟩, f⟩ = 0 := by
            intro f hf hnot
            change orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = 0
            by_cases hcf :
                (∀ b' (hb' : b' ∈ orRightProj X),
                  ∃ a₂, f ⟨Sum.inr b', mem_orRightProj.mp hb'⟩ = .inr a₂) ∧
                (∀ b₁ (hb₁ : b₁ ∈ orLeftProj X),
                  f ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = h b₁)
            · exfalso; apply hnot
              let f₂ := orExtractRight f hcf.1
              refine Finset.mem_image.mpr ⟨f₂,
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_partialHomFinset _, ?_⟩,
                ?_⟩
              · ext ⟨b', hb'⟩
                apply OrElem.inr.inj (A₁ := A₁)
                change OrElem.inr (orExtractRight f hcf.1 _) = OrElem.inr (g₂ ⟨b', hb'⟩)
                rw [orExtractRight_spec, hg₂_spec b' hb']
                have hx_e : (Sum.inr b' : B₁ ⊕ B₂) ∈ X.erase (Sum.inr b₂) :=
                  mem_orRightProj.mp (hRp.symm ▸ hb')
                have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
                    (X.erase (Sum.inr b₂)) ↦ p ⟨Sum.inr b', hx_e⟩) (Finset.mem_filter.mp hf).2
                exact hres
              · ext ⟨x, hx⟩
                cases x with
                | inr b' =>
                  change mkF f₂ ⟨Sum.inr b', hx⟩ = f ⟨Sum.inr b', hx⟩
                  rw [hmkF_inr f₂ b' (mem_orRightProj.mpr hx)]
                  exact orExtractRight_spec f hcf.1 ⟨b', mem_orRightProj.mpr hx⟩
                | inl b₁ =>
                  change mkF f₂ ⟨Sum.inl b₁, hx⟩ = f ⟨Sum.inl b₁, hx⟩
                  rw [hmkF_inl f₂ b₁ (mem_orLeftProj.mpr hx), hcf.2 b₁ (mem_orLeftProj.mpr hx)]
            · exact orLiftSolRight_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f⟩ hcf
          have hinj : Set.InjOn mkF (S₂ : Set _) := by
            intro f₂ _ f₂' _ hEq
            ext ⟨b', hb'⟩
            apply OrElem.inr.inj (A₁ := A₁)
            have := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X ↦
              p ⟨Sum.inr b', mem_orRightProj.mp hb'⟩) hEq
            rw [hmkF_inr f₂ b' hb', hmkF_inr f₂' b' hb'] at this
            exact this
          have hsum1 := (Finset.sum_subset hsub_img hzero).symm.trans (Finset.sum_image hinj)
          change ∑ f ∈ S, Ψ ⟨⟨X, hX⟩, f⟩ = _
          rw [hsum1]
          refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
          have hR' : ∀ b' (hb' : b' ∈ orRightProj X),
              ∃ a₂, mkF f₂ ⟨Sum.inr b', mem_orRightProj.mp hb'⟩ = .inr a₂ :=
            fun b' hb' ↦ ⟨f₂ ⟨b', hb'⟩, hmkF_inr f₂ b' hb'⟩
          have hL' : ∀ b₁ (hb₁ : b₁ ∈ orLeftProj X),
              mkF f₂ ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = h b₁ :=
            fun b₁ hb₁ ↦ hmkF_inl f₂ b₁ hb₁
          change orLiftSolRight (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h _ = _
          rw [orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, mkF f₂⟩ hR' hL']
          congr 2
          ext ⟨b', hb'⟩
          apply OrElem.inr.inj (A₁ := A₁)
          change OrElem.inr (orExtractRight (mkF f₂) hR' ⟨b', hb'⟩) = OrElem.inr (f₂ ⟨b', hb'⟩)
          rw [orExtractRight_spec, hmkF_inr f₂ b' hb']
      · rw [orLiftSolRight_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
          ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ hcond]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        apply orLiftSolRight_apply_neg (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h ⟨⟨X, hX⟩, f⟩
        intro ⟨hR, hL⟩
        apply hcond
        refine ⟨fun b₂ hb₂ ↦ ?_, fun b₁ hb₁ ↦ ?_⟩
        · have hx : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ X.erase b := mem_orRightProj.mp hb₂
          have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (X.erase b) ↦ p ⟨Sum.inr b₂, hx⟩) (Finset.mem_filter.mp hf).2
          rw [← hres]
          exact hR b₂ (orRightProj_mono (Finset.erase_subset b X) hb₂)
        · have hx : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ X.erase b := mem_orLeftProj.mp hb₁
          have hres := congrArg (fun p : PartialHom _ (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
              (X.erase b) ↦ p ⟨Sum.inl b₁, hx⟩) (Finset.mem_filter.mp hf).2
          rw [← hres]
          exact hL b₁ (orLeftProj_mono (Finset.erase_subset b X) hb₁)
    · rw [sum_partialHomFinset_empty]
      have hR : ∀ b₂ (hb₂ : b₂ ∈ orRightProj (∅ : Finset (B₁ ⊕ B₂))),
          ∃ a₂, (PartialHom.empty (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂))
            ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ = .inr a₂ :=
        fun _ hb₂ ↦ False.elim (by simp [mem_orRightProj] at hb₂)
      have hL : ∀ b₁ (hb₁ : b₁ ∈ orLeftProj (∅ : Finset (B₁ ⊕ B₂))),
          (PartialHom.empty (L := orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂))
            ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ = h b₁ :=
        fun _ hb₁ ↦ False.elim (by simp [mem_orLeftProj] at hb₁)
      rw [orLiftSolRight_apply_pos (L₁ := L₁) (L₂ := L₂) W₁ W₂ k Φ h
        ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ hR hL]
      have hvar : (⟨⟨orRightProj (∅ : Finset (B₁ ⊕ B₂)),
            (card_orRightProj_le ∅).trans (Nat.zero_le k)⟩,
            orExtractRight PartialHom.empty hR⟩ : CSPVar L₂ B₂ A₂ k) =
          ⟨⟨∅, Nat.zero_le k⟩, PartialHom.empty⟩ := by
        have hEq : orRightProj (∅ : Finset (B₁ ⊕ B₂)) = ∅ := by ext b; simp [mem_orRightProj]
        refine Sigma.ext (Subtype.ext hEq) ?_
        exact heq_of_eqRec_eq (congrArg (PartialHom L₂ (B := B₂) (A := A₂)) hEq)
          (Subsingleton.elim _ _)
      rw [hvar]
      have h2 := (isWidthKSolution_iff.mp hΦ).2
      rwa [sum_partialHomFinset_empty] at h2
  · intro hint v
    by_cases hcond :
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          ∃ a₂, v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = h b₁)
    · rw [orLiftSolRight_apply_pos W₁ W₂ k Φ h v hcond.1 hcond.2]; exact hint _
    · rw [orLiftSolRight_apply_neg W₁ W₂ k Φ h v hcond]; exact ⟨0, by simp⟩
  · intro p hp v
    by_cases hcond :
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          ∃ a₂, v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = h b₁)
    · rw [orLiftSolRight_apply_pos W₁ W₂ k Φ h v hcond.1 hcond.2]; exact hp _
    · rw [orLiftSolRight_apply_neg W₁ W₂ k Φ h v hcond]; exact Or.inl rfl

/-! ### Lemma 3.8 (`lem:hom-or-tractable-k-consistency`) -/

/-- **Lemma 3.8 (`lem:hom-or-tractable-k-consistency`, left side)**: If `f` sends `X ∩ B₂` to `c₂`
and `f|_{X ∩ B₁}` survives `k`-consistency for `(B₁, A₁)`, then `f` survives `k`-consistency for
`(OR[B₁, B₂], OR_T[A₁, A₂])`. -/
theorem lem_hom_or_tractable_k_consistency_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
      ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)
    (hkc : orExtractLeft f hL ∈
      kConsistency L₁ B₁ A₁ k ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
      f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X :=
  lem_hom_or_k_consistency ∅ ∅ k X f (Or.inl ⟨hL, hkc, fun b₂ hb ↦ Or.inl (hR b₂ hb)⟩)

/-- **Lemma 3.8 (`lem:hom-or-tractable-k-consistency`, right side)**. -/
theorem lem_hom_or_tractable_k_consistency_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (X : { S : Finset (B₁ ⊕ B₂) // #S ≤ k })
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
      ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂)
    (hkc : orExtractRight f hR ∈
      kConsistency L₂ B₂ A₂ k ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
      f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X :=
  lem_hom_or_k_consistency ∅ ∅ k X f (Or.inr ⟨hR, hkc, fun b₁ hb ↦ Or.inl (hL b₁ hb)⟩)

/-! ### Lemma 3.9 (`lem:hom-or-tractable-solution`) -/

/-- **Lemma 3.9 (`lem:hom-or-tractable-solution`, left side)**: Every width-`k` solution `Φ` for
`(B₁, A₁)` lifts to a width-`k` solution for `(OR[B₁, B₂], OR_T[A₁, A₂])` sending `B₂` to `c₂`,
preserving integrality and `p`-solutions. -/
theorem lem_hom_or_tractable_solution_left {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (hΦ : IsWidthKSolution k Φ) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    IsWidthKSolution k (orLiftSolLeft (L₁ := L₁) (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) ∅ ∅ k Φ
      (fun _ ↦ .c2)) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) →
      ∀ v, ∃ z : ℤ,
        orLiftSolLeft (L₁ := L₁) (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) ∅ ∅ k Φ (fun _ ↦ .c2) v =
          (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orLiftSolLeft (L₁ := L₁) (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) ∅ ∅ k Φ (fun _ ↦ .c2) v = 0 ∨
        ∃ i : ℤ,
          orLiftSolLeft (L₁ := L₁) (L₂ := L₂) (A₂ := A₂) (B₂ := B₂) ∅ ∅ k Φ (fun _ ↦ .c2) v =
            (p : ℚ) ^ i) :=
  lem_hom_or_solution_left (L₁ := L₁) (L₂ := L₂) ∅ ∅ k Φ hΦ (fun _ ↦ .c2) (fun _ ↦ Or.inl rfl)
    (fun _ _ _ ↦ Or.inr (Or.inl fun _ ↦ rfl))

/-- **Lemma 3.9 (`lem:hom-or-tractable-solution`, right side)**. -/
theorem lem_hom_or_tractable_solution_right {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (k : ℕ) (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (hΦ : IsWidthKSolution k Φ) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    IsWidthKSolution k (orLiftSolRight (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) (B₁ := B₁) ∅ ∅ k Φ
      (fun _ ↦ .c1)) ∧
    ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) →
      ∀ v, ∃ z : ℤ,
        orLiftSolRight (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) (B₁ := B₁) ∅ ∅ k Φ (fun _ ↦ .c1) v =
          (z : ℚ)) ∧
    (∀ p : ℕ, (∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) →
      ∀ v, orLiftSolRight (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) (B₁ := B₁) ∅ ∅ k Φ (fun _ ↦ .c1) v = 0 ∨
        ∃ i : ℤ,
          orLiftSolRight (L₁ := L₁) (L₂ := L₂) (A₁ := A₁) (B₁ := B₁) ∅ ∅ k Φ (fun _ ↦ .c1) v =
            (p : ℚ) ^ i) :=
  lem_hom_or_solution_right (L₁ := L₁) (L₂ := L₂) ∅ ∅ k Φ hΦ (fun _ ↦ .c1) (fun _ ↦ Or.inl rfl)
    (fun _ _ _ ↦ Or.inr (Or.inl fun _ ↦ rfl))

/-! ### Lemma 3.10 (`lem:maltsevForOrConstruction`) -/

/-- The ternary Maltsev operation on `OrElem A₁ A₂` induced by ternary operations `f₁` on `A₁`
and `f₂` on `A₂` (Lemma 3.10). -/
noncomputable def orMaltsevOp {A₁ A₂ : Type*}
    (f₁ : (Fin 3 → A₁) → A₁) (f₂ : (Fin 3 → A₂) → A₂) :
    (Fin 3 → OrElem A₁ A₂) → OrElem A₁ A₂ :=
  let _ : DecidableEq A₁ := Classical.decEq A₁
  let _ : DecidableEq A₂ := Classical.decEq A₂
  fun t ↦
    match t 0, t 1, t 2 with
    | .inl a, .inl b, .inl c => .inl (f₁ ![a, b, c])
    | .inr a, .inr b, .inr c => .inr (f₂ ![a, b, c])
    | .c1, .inl _, .inl _ => .c1
    | .inl _, .c1, .inl _ => .c1
    | .inl _, .inl _, .c1 => .c1
    | .c1, .c1, .c1 => .c1
    | .c2, .inr _, .inr _ => .c2
    | .inr _, .c2, .inr _ => .c2
    | .inr _, .inr _, .c2 => .c2
    | .c2, .c2, .c2 => .c2
    | x, y, z => if x = y then z else if x = z then y else x

/-- **Lemma 3.10 (`lem:maltsevForOrConstruction`)**: If `A₁` and `A₂` each admit a Maltsev
polymorphism, then `OR_T[A₁, A₂]` admits a Maltsev polymorphism. -/
theorem lem_maltsevForOrConstruction {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    (h₁ : HasMaltsevPolymorphism L₁ A₁) (h₂ : HasMaltsevPolymorphism L₂ A₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    HasMaltsevPolymorphism (orLang L₁ L₂) (OrElem A₁ A₂) := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  obtain ⟨f₁, hf₁_mal, hf₁_poly⟩ := hasMaltsevPolymorphism_iff.mp h₁
  obtain ⟨f₂, hf₂_mal, hf₂_poly⟩ := hasMaltsevPolymorphism_iff.mp h₂
  rw [hasMaltsevPolymorphism_iff]
  refine ⟨orMaltsevOp f₁ f₂, ?_, ?_⟩
  · rw [isMaltsev_iff]
    have h1 := isMaltsev_iff.mp hf₁_mal
    have h2 := isMaltsev_iff.mp hf₂_mal
    constructor <;> intro x y
    · cases x <;> cases y <;>
        simp only [orMaltsevOp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ↓reduceIte]
      · exact congrArg OrElem.inl (h1.1 _ _)
      · exact congrArg OrElem.inr (h2.1 _ _)
    · cases x <;> cases y <;>
        simp only [orMaltsevOp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          reduceCtorEq, ↓reduceIte]
      · exact congrArg OrElem.inl (h1.2 _ _)
      · exact congrArg OrElem.inr (h2.2 _ _)
  · rw [isStructurePolymorphism_iff]
    intro r R M hM
    cases R with
    | left R₁ =>
      have hrow : ∀ i : Fin 3, (∃ u : Fin r → A₁, M i = OrElem.inl ∘ u ∧ RelMap R₁ u) ∨
          (∀ j : Fin r, M i j = .c1) := by
        intro i
        rcases hM i with h | h | ⟨_, ⟨_, _, hEmpty, _⟩, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim hEmpty
      rcases hrow 0 with ⟨u₀, hu₀, hru₀⟩ | hc₀ <;>
        rcases hrow 1 with ⟨u₁, hu₁, hru₁⟩ | hc₁ <;>
        rcases hrow 2 with ⟨u₂, hu₂, hru₂⟩ | hc₂
      · left
        refine ⟨fun j ↦ f₁ ![u₀ j, u₁ j, u₂ j], funext fun j ↦ ?_, ?_⟩
        · change orMaltsevOp f₁ f₂ (fun i ↦ M i j) = OrElem.inl (f₁ ![u₀ j, u₁ j, u₂ j])
          have h0 : M 0 j = .inl (u₀ j) := congrFun hu₀ j
          have h1 : M 1 j = .inl (u₁ j) := congrFun hu₁ j
          have h2 : M 2 j = .inl (u₂ j) := congrFun hu₂ j
          simp only [orMaltsevOp, h0, h1, h2]
        · have hpol := (isStructurePolymorphism_iff.mp hf₁_poly) R₁ ![u₀, u₁, u₂] (by
            intro i; fin_cases i <;> assumption)
          have hfun : (fun i ↦ f₁ fun j ↦ ![u₀, u₁, u₂] j i) =
              (fun j ↦ f₁ ![u₀ j, u₁ j, u₂ j]) :=
            funext fun j ↦ congrArg f₁ (funext fun i ↦ by fin_cases i <;> rfl)
          exact hfun ▸ hpol
      · right; left; intro j
        have h0 : M 0 j = .inl (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .inl (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .c1 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · right; left; intro j
        have h0 : M 0 j = .inl (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .c1 := hc₁ j
        have h2 : M 2 j = .inl (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · left
        refine ⟨u₀, funext fun j ↦ ?_, hru₀⟩
        have h0 : M 0 j = .inl (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .c1 := hc₁ j
        have h2 : M 2 j = .c1 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2, reduceCtorEq, ↓reduceIte, Function.comp_apply]
      · right; left; intro j
        have h0 : M 0 j = .c1 := hc₀ j
        have h1 : M 1 j = .inl (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .inl (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · left
        refine ⟨u₁, funext fun j ↦ ?_, hru₁⟩
        have h0 : M 0 j = .c1 := hc₀ j
        have h1 : M 1 j = .inl (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .c1 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2, reduceCtorEq, ↓reduceIte, Function.comp_apply]
      · left
        refine ⟨u₂, funext fun j ↦ ?_, hru₂⟩
        have h0 : M 0 j = .c1 := hc₀ j
        have h1 : M 1 j = .c1 := hc₁ j
        have h2 : M 2 j = .inl (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2, ↓reduceIte, Function.comp_apply]
      · right; left; intro j
        have h0 : M 0 j = .c1 := hc₀ j
        have h1 : M 1 j = .c1 := hc₁ j
        have h2 : M 2 j = .c1 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2]
    | right R₂ =>
      have hrow : ∀ i : Fin 3, (∃ u : Fin r → A₂, M i = OrElem.inr ∘ u ∧ RelMap R₂ u) ∨
          (∀ j : Fin r, M i j = .c2) := by
        intro i
        rcases hM i with h | h | ⟨_, ⟨_, _, hEmpty, _⟩, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim hEmpty
      rcases hrow 0 with ⟨u₀, hu₀, hru₀⟩ | hc₀ <;>
        rcases hrow 1 with ⟨u₁, hu₁, hru₁⟩ | hc₁ <;>
        rcases hrow 2 with ⟨u₂, hu₂, hru₂⟩ | hc₂
      · left
        refine ⟨fun j ↦ f₂ ![u₀ j, u₁ j, u₂ j], funext fun j ↦ ?_, ?_⟩
        · change orMaltsevOp f₁ f₂ (fun i ↦ M i j) = OrElem.inr (f₂ ![u₀ j, u₁ j, u₂ j])
          have h0 : M 0 j = .inr (u₀ j) := congrFun hu₀ j
          have h1 : M 1 j = .inr (u₁ j) := congrFun hu₁ j
          have h2 : M 2 j = .inr (u₂ j) := congrFun hu₂ j
          simp only [orMaltsevOp, h0, h1, h2]
        · have hpol := (isStructurePolymorphism_iff.mp hf₂_poly) R₂ ![u₀, u₁, u₂] (by
            intro i; fin_cases i <;> assumption)
          have hfun : (fun i ↦ f₂ fun j ↦ ![u₀, u₁, u₂] j i) =
              (fun j ↦ f₂ ![u₀ j, u₁ j, u₂ j]) :=
            funext fun j ↦ congrArg f₂ (funext fun i ↦ by fin_cases i <;> rfl)
          exact hfun ▸ hpol
      · right; left; intro j
        have h0 : M 0 j = .inr (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .inr (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .c2 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · right; left; intro j
        have h0 : M 0 j = .inr (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .c2 := hc₁ j
        have h2 : M 2 j = .inr (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · left
        refine ⟨u₀, funext fun j ↦ ?_, hru₀⟩
        have h0 : M 0 j = .inr (u₀ j) := congrFun hu₀ j
        have h1 : M 1 j = .c2 := hc₁ j
        have h2 : M 2 j = .c2 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2, reduceCtorEq, ↓reduceIte, Function.comp_apply]
      · right; left; intro j
        have h0 : M 0 j = .c2 := hc₀ j
        have h1 : M 1 j = .inr (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .inr (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2]
      · left
        refine ⟨u₁, funext fun j ↦ ?_, hru₁⟩
        have h0 : M 0 j = .c2 := hc₀ j
        have h1 : M 1 j = .inr (u₁ j) := congrFun hu₁ j
        have h2 : M 2 j = .c2 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2, reduceCtorEq, ↓reduceIte, Function.comp_apply]
      · left
        refine ⟨u₂, funext fun j ↦ ?_, hru₂⟩
        have h0 : M 0 j = .c2 := hc₀ j
        have h1 : M 1 j = .c2 := hc₁ j
        have h2 : M 2 j = .inr (u₂ j) := congrFun hu₂ j
        simp only [orMaltsevOp, h0, h1, h2, ↓reduceIte, Function.comp_apply]
      · right; left; intro j
        have h0 : M 0 j = .c2 := hc₀ j
        have h1 : M 1 j = .c2 := hc₁ j
        have h2 : M 2 j = .c2 := hc₂ j
        simp only [orMaltsevOp, h0, h1, h2]
    | sep =>
      have hrow : ∀ i : Fin 3, (∃ a₁ : A₁, M i 0 = .inl a₁ ∧ M i 1 = .c2) ∨
          (∃ a₂ : A₂, M i 0 = .c1 ∧ M i 1 = .inr a₂) := by
        intro i
        rcases hM i with ⟨⟨a₁, ha₁⟩, hc | ⟨_, hE, _⟩⟩ | ⟨hc | ⟨_, hE, _⟩, ⟨a₂, ha₂⟩⟩
        · exact Or.inl ⟨a₁, ha₁, hc⟩
        · exact False.elim hE
        · exact Or.inr ⟨a₂, hc, ha₂⟩
        · exact False.elim hE
      rcases hrow 0 with ⟨a₀, h00, h01⟩ | ⟨b₀, h00, h01⟩ <;>
        rcases hrow 1 with ⟨a₁, h10, h11⟩ | ⟨b₁, h10, h11⟩ <;>
        rcases hrow 2 with ⟨a₂, h20, h21⟩ | ⟨b₂, h20, h21⟩
      · exact Or.inl ⟨⟨f₁ ![a₀, a₁, a₂], by simp only [orMaltsevOp, h00, h10, h20]⟩,
          Or.inl (by simp only [orMaltsevOp, h01, h11, h21])⟩
      · exact Or.inr ⟨Or.inl (by simp only [orMaltsevOp, h00, h10, h20]),
          ⟨b₂, by simp only [orMaltsevOp, h01, h11, h21, ↓reduceIte]⟩⟩
      · exact Or.inr ⟨Or.inl (by simp only [orMaltsevOp, h00, h10, h20]),
          ⟨b₁, by simp only [orMaltsevOp, h01, h11, h21, reduceCtorEq, ↓reduceIte]⟩⟩
      · exact Or.inl ⟨⟨a₀, by simp only [orMaltsevOp, h00, h10, h20, reduceCtorEq, ↓reduceIte]⟩,
          Or.inl (by simp only [orMaltsevOp, h01, h11, h21])⟩
      · exact Or.inr ⟨Or.inl (by simp only [orMaltsevOp, h00, h10, h20]),
          ⟨b₀, by simp only [orMaltsevOp, h01, h11, h21, reduceCtorEq, ↓reduceIte]⟩⟩
      · exact Or.inl ⟨⟨a₁, by simp only [orMaltsevOp, h00, h10, h20, reduceCtorEq, ↓reduceIte]⟩,
          Or.inl (by simp only [orMaltsevOp, h01, h11, h21])⟩
      · exact Or.inl ⟨⟨a₂, by simp only [orMaltsevOp, h00, h10, h20, ↓reduceIte]⟩,
          Or.inl (by simp only [orMaltsevOp, h01, h11, h21])⟩
      · exact Or.inr ⟨Or.inl (by simp only [orMaltsevOp, h00, h10, h20]),
          ⟨f₂ ![b₀, b₁, b₂], by simp only [orMaltsevOp, h01, h11, h21]⟩⟩

end Papers.arxiv_2407_09097
