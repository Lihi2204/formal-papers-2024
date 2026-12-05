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


public import Papers.arxiv_2407_09097.CohomologyPositive
public import Papers.arxiv_2407_09097.HomOrNPC
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# `NP`-Completeness of `OR_NPC` and Refutation of Theorem 5.9 on `OR_NPC`

This module proves:
- **`orNPC_Z2_Z3_npComplete`**: `CSP(OR_NPC[ℤ_2^[3], ℤ_3^[3]])` is `NP`-complete via explicit
  `3`-element inclusion-wise minimal no-instances (`journalVersion.tex:2470-2478`).
- **Refutation of Theorem 5.9's `OR_NPC` construction (`not_cohomAccepts_orNPC_of_abelian`)**:
  for any finite Abelian `Γ₁, Γ₂`, `k ≥ max 2 (max r₁ r₂ + 1)`, and nonempty unsatisfiable
  `B₁, B₂`, cohomological `k`-consistency rejects `OR[B₁, B₂]` against `OR_NPC[Γ₁^[r₁], Γ₂^[r₂]]`
  (`journalVersion.tex:2339,2427-2478`).
- Unconditional non-degenerate joint-hypothesis witnesses for both the refutation and Theorem 5.8.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Cslib.Complexity

/-! ### Minimal No-Instances, `NP`-Completeness of `OR_NPC`, and Refutation of Theorem 5.9 -/

private theorem finite_cosetLang_rels (Γ : Type) [Finite Γ] [Group Γ] (r : ℕ) :
    Finite (Σ k, (CosetLang Γ r).Relations k) := by
  classical
  let f : (Σ k, (CosetLang Γ r).Relations k) →
      (Σ k : Fin (r + 1), Set (Fin k.1 → Γ)) :=
    fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
  exact Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ by
    have hk : k₁ = k₂ := congrArg (fun s ↦ s.1.1) h
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))

/-- Vocabulary enumerating the finite relational signature `CosetLang Γ r`. -/
noncomputable def cosetVocab (Γ : Type) [Fintype Γ] [Group Γ] (r : ℕ) :
    Vocabulary (CosetLang Γ r) :=
  let _ : Finite (Σ k, (CosetLang Γ r).Relations k) := finite_cosetLang_rels Γ r
  let _ : Fintype (Σ k, (CosetLang Γ r).Relations k) :=
    Fintype.ofFinite (Σ k, (CosetLang Γ r).Relations k)
  { count := Fintype.card (Σ k, (CosetLang Γ r).Relations k)
    symbol := (Fintype.equivFin (Σ k, (CosetLang Γ r).Relations k)).symm }

private theorem isRightCoset_sumEq (p : ℕ) (b : ZMod p) :
    IsRightCoset (Γ := Multiplicative (ZMod p)) (r := 3)
      {a | Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
        Multiplicative.toAdd (a 2) = b} := by
  let H : Subgroup (Fin 3 → Multiplicative (ZMod p)) :=
    { carrier := {a | Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
        Multiplicative.toAdd (a 2) = 0}
      mul_mem' := fun {a c} ha hc ↦ by
        change Multiplicative.toAdd (a 0 * c 0) + Multiplicative.toAdd (a 1 * c 1) +
          Multiplicative.toAdd (a 2 * c 2) = 0
        simp only [toAdd_mul]
        calc Multiplicative.toAdd (a 0) + Multiplicative.toAdd (c 0) +
              (Multiplicative.toAdd (a 1) + Multiplicative.toAdd (c 1)) +
              (Multiplicative.toAdd (a 2) + Multiplicative.toAdd (c 2))
            = (Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
                Multiplicative.toAdd (a 2)) +
              (Multiplicative.toAdd (c 0) + Multiplicative.toAdd (c 1) +
                Multiplicative.toAdd (c 2)) := by ring
          _ = 0 + 0 := by rw [ha, hc]
          _ = 0 := add_zero 0
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        change Multiplicative.toAdd (a 0)⁻¹ + Multiplicative.toAdd (a 1)⁻¹ +
          Multiplicative.toAdd (a 2)⁻¹ = 0
        simp only [toAdd_inv]
        calc -(Multiplicative.toAdd (a 0)) + -(Multiplicative.toAdd (a 1)) +
              -(Multiplicative.toAdd (a 2))
            = -(Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
                Multiplicative.toAdd (a 2)) := by ring
          _ = -0 := by rw [ha]
          _ = 0 := neg_zero }
  let g : Fin 3 → Multiplicative (ZMod p) := ![Multiplicative.ofAdd b, 1, 1]
  refine isRightCoset_iff.mpr ⟨H, g, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro ha
    refine ⟨a * g⁻¹, ?_, by group⟩
    change Multiplicative.toAdd (a 0 * (g 0)⁻¹) + Multiplicative.toAdd (a 1 * (g 1)⁻¹) +
      Multiplicative.toAdd (a 2 * (g 2)⁻¹) = 0
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inv_one, mul_one, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    calc Multiplicative.toAdd (a 0) + -b + Multiplicative.toAdd (a 1) +
          Multiplicative.toAdd (a 2)
        = (Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
            Multiplicative.toAdd (a 2)) - b := by ring
      _ = 0 := sub_eq_zero.mpr ha
  · rintro ⟨h, hh, rfl⟩
    have hh' : Multiplicative.toAdd (h 0) + Multiplicative.toAdd (h 1) +
        Multiplicative.toAdd (h 2) = 0 := hh
    change Multiplicative.toAdd (h 0 * g 0) + Multiplicative.toAdd (h 1 * g 1) +
      Multiplicative.toAdd (h 2 * g 2) = b
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, toAdd_mul, toAdd_ofAdd]
    calc Multiplicative.toAdd (h 0) + b + Multiplicative.toAdd (h 1) +
          Multiplicative.toAdd (h 2)
        = (Multiplicative.toAdd (h 0) + Multiplicative.toAdd (h 1) +
            Multiplicative.toAdd (h 2)) + b := by ring
      _ = 0 + b := by rw [hh']
      _ = b := zero_add b

/-- The `3`-element ternary `ℤ_p`-coset CSP instance consisting of the two contradictory
equations `x₀ + x₁ + x₂ = 0` and `x₀ + x₁ + x₂ = 1` (`journalVersion.tex:2474-2476`). -/
@[instance_reducible]
def minNoInstZMod (p : ℕ) :
    (CosetLang (Multiplicative (ZMod p)) 3).Structure (Fin 3) where
  funMap fn := isEmptyElim fn
  RelMap {r} R t :=
    ∃ (hr : r = 3),
      (t = fun i ↦ Fin.cast hr i) ∧
      (R.1 = {a | Multiplicative.toAdd (a (Fin.cast hr.symm 0)) +
          Multiplicative.toAdd (a (Fin.cast hr.symm 1)) +
          Multiplicative.toAdd (a (Fin.cast hr.symm 2)) = 0} ∨
       R.1 = {a | Multiplicative.toAdd (a (Fin.cast hr.symm 0)) +
          Multiplicative.toAdd (a (Fin.cast hr.symm 1)) +
          Multiplicative.toAdd (a (Fin.cast hr.symm 2)) = 1})

/-- `minNoInstZMod p` is an inclusion-wise minimal no-instance of `CSP(ℤ_p^[3])` whenever
`2 ≤ p` (`journalVersion.tex:2474-2477`). -/
theorem isMinimalNoInstance_minNoInstZMod (p : ℕ) (hp : 2 ≤ p) :
    let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure (Multiplicative (ZMod p)) :=
      cosetTemplate (Multiplicative (ZMod p)) 3
    let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure (Fin 3) := minNoInstZMod p
    IsMinimalNoInstance (CosetLang (Multiplicative (ZMod p)) 3)
      (Multiplicative (ZMod p)) (Fin 3) := by
  let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure (Multiplicative (ZMod p)) :=
    cosetTemplate (Multiplicative (ZMod p)) 3
  let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure (Fin 3) := minNoInstZMod p
  have h10 : (1 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    exact one_ne_zero hv
  let R0 : (CosetLang (Multiplicative (ZMod p)) 3).Relations 3 :=
    ⟨{a | Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
        Multiplicative.toAdd (a 2) = 0},
      by omega, le_rfl, isRightCoset_sumEq p 0⟩
  let R1 : (CosetLang (Multiplicative (ZMod p)) 3).Relations 3 :=
    ⟨{a | Multiplicative.toAdd (a 0) + Multiplicative.toAdd (a 1) +
        Multiplicative.toAdd (a 2) = 1},
      by omega, le_rfl, isRightCoset_sumEq p 1⟩
  rw [isMinimalNoInstance_iff]
  refine ⟨fun hCSP ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨h⟩ := inCSP_iff.mp hCSP
    have h0 : Multiplicative.toAdd (h 0) + Multiplicative.toAdd (h 1) +
        Multiplicative.toAdd (h 2) = 0 :=
      h.map_rel' R0 id ⟨rfl, rfl, Or.inl rfl⟩
    have h1 : Multiplicative.toAdd (h 0) + Multiplicative.toAdd (h 1) +
        Multiplicative.toAdd (h 2) = 1 :=
      h.map_rel' R1 id ⟨rfl, rfl, Or.inr rfl⟩
    exact h10 (h1.symm.trans h0)
  · let _ := inducedSubStruct (L := CosetLang (Multiplicative (ZMod p)) 3) S
    have hex : ∃ i : Fin 3, i ∉ S := by
      by_contra hall; push Not at hall
      exact hS (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine inCSP_iff.mpr ⟨{ toFun := fun _ ↦ 1
                            map_fun' := fun fn ↦ isEmptyElim fn
                            map_rel' := fun {r} R t ht ↦ ?_ }⟩
    obtain ⟨rfl, ht_eq, _⟩ := ht
    have hmem : i₀ ∈ S := by
      have h1 : (t i₀).1 = i₀ := congrFun ht_eq i₀
      rw [← h1]; exact (t i₀).2
    exact False.elim (hi₀ hmem)

/-- The valid `NP`-completeness half of Theorem 5.9 (`journalVersion.tex:2470-2478`):
`CSP(OR_NPC[ℤ_2^[3], ℤ_3^[3]])` is `NP`-complete. -/
theorem orNPC_Z2_Z3_npComplete :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orNPCStruct
    NPComplete encStructure
      ((cspOrderedQuery Z2Z3OrLang Z2Z3OrElem).encodedLanguage
        (orVocabulary (cosetVocab (Multiplicative (ZMod 2)) 3)
          (cosetVocab (Multiplicative (ZMod 3)) 3))) := by
  let _ := cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ := cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ := minNoInstZMod 2; let _ := minNoInstZMod 3
  exact cor_intractable_or_NPC_complete
    (cosetVocab (Multiplicative (ZMod 2)) 3) (cosetVocab (Multiplicative (ZMod 3)) 3)
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) (Fin 3) (Fin 3)
    (isMinimalNoInstance_minNoInstZMod 2 (by omega)) (by simp)
    (isMinimalNoInstance_minNoInstZMod 3 (by omega)) (by simp)

private theorem orNPC_step1_no_c1 {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] {r₁ r₂ k : ℕ} (hk₂ : r₂ + 1 ≤ k) (hk2 : 2 ≤ k)
    {B₁ B₂ : Type} [Finite B₂]
    [(CosetLang Γ₁ r₁).Structure B₁] [(CosetLang Γ₂ r₂).Structure B₂]
    (hnot₂ : let _ := cosetTemplate Γ₂ r₂; ¬ InCSP (CosetLang Γ₂ r₂) Γ₂ B₂)
    (H :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      KConsistencyFamily (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
        (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k)
    (hkc :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      IsKConsistent H)
    (b₁ : B₁)
    (p₀ :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
        (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl b₁})
    (z :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      CSPVar (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k → ℤ)
    (hz :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      IsZAffineSolution H z)
    (hz1 : z ⟨⟨{Sum.inl b₁}, by simp; omega⟩, p₀⟩ = 1)
    (hp₀_c1 : p₀ ⟨Sum.inl b₁, Finset.mem_singleton_self _⟩ = .c1) : False := by
  classical
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orNPCStruct
  let _ : L.Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : Fintype B₂ := Fintype.ofFinite B₂
  apply hnot₂
  apply ((aipSolves_iff.mp (thm_abelianSolvedByAIP Γ₂ r₂)) B₂).mp
  rw [aipAccepts_iff]
  let Φ : IPVar L₂ B₂ Γ₂ 1 → ℚ := fun
    | .lam X f =>
      if X.1 = ∅ then 1
      else if h1 : ∃ u : B₂, X.1 = {u} then
        let u := h1.choose
        let a₂ := f ⟨u, h1.choose_spec ▸ Finset.mem_singleton_self u⟩
        let Xu : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
          ⟨{Sum.inl b₁, Sum.inr u}, Finset.card_le_two.trans hk2⟩
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1,
            p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧ p ⟨Sum.inr u, by simp [Xu]⟩ = .inr a₂ then
          (z ⟨Xu, hp.choose⟩ : ℚ)
        else 0
      else 0
    | .mu R₂ b a =>
      let Xb : Finset (B₁ ⊕ B₂) := insert (Sum.inl b₁) (orEmbedRight (Finset.univ.image b.1))
      have hXb : Xb.card ≤ k := by
        have h1 : Xb.card ≤ (orEmbedRight (B₁ := B₁) (Finset.univ.image b.1)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (orEmbedRight (B₁ := B₁) (Finset.univ.image b.1)).card ≤ r₂ := by
          simpa using Finset.card_image_le.trans (by simpa using R₂.2.2.1)
        omega
      if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb,
          p ⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩ = .c1 ∧
          ∀ j, p ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem
            (mem_orEmbedRight.mpr ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩
            = .inr (a.1 j) then
        (z ⟨⟨Xb, hXb⟩, hp.choose⟩ : ℚ)
      else 0
  have hlam_sing : ∀ (X : {Z : Finset B₂ // Z.card ≤ 1}) (u : B₂) (hu : X.1 = {u})
      (f : X.1 → Γ₂),
      Φ (.lam X f) =
        let Xu : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
          ⟨{Sum.inl b₁, Sum.inr u}, Finset.card_le_two.trans hk2⟩
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1,
            p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧
            p ⟨Sum.inr u, by simp [Xu]⟩ = .inr (f ⟨u, hu ▸ Finset.mem_singleton_self u⟩) then
          (z ⟨Xu, hp.choose⟩ : ℚ)
        else 0 := by
    intro X u hu f
    have hne_X : X.1 ≠ ∅ := by rw [hu]; simp
    have hex : ∃ u' : B₂, X.1 = {u'} := ⟨u, hu⟩
    simp only [Φ, hne_X, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
    have hueq : hex.choose = u := Finset.singleton_injective (hex.choose_spec.symm.trans hu)
    cases hueq
    rfl
  have hB1_sing : ∀ u : B₂,
      (∑ a₂ : Γ₂,
        let Xu : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
          ⟨{Sum.inl b₁, Sum.inr u}, Finset.card_le_two.trans hk2⟩
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1,
            p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧ p ⟨Sum.inr u, by simp [Xu]⟩ = .inr a₂ then
          (z ⟨Xu, hp.choose⟩ : ℚ)
        else 0) = 1 := by
    intro u
    let Xu : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
      ⟨{Sum.inl b₁, Sum.inr u}, Finset.card_le_two.trans hk2⟩
    have hsub : ({Sum.inl b₁} : Finset (B₁ ⊕ B₂)) ⊆ Xu.1 :=
      Finset.singleton_subset_iff.mpr (by simp [Xu])
    let Sp0 : Finset (PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1) :=
      (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1).filter
        (fun p ↦ p.restrict hsub = p₀)
    have hmarg : (∑ p ∈ Sp0, (z ⟨Xu, p⟩ : ℚ)) = 1 := by
      have hm := zAffine_marginal_all hkc hz Xu ⟨{Sum.inl b₁}, by simp; omega⟩ hsub p₀
      rw [hz1] at hm
      exact_mod_cast hm
    rw [← hmarg]
    symm
    have hsep_u : ∀ p ∈ Sp0,
        p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧
        ∃ a₂ : Γ₂, p ⟨Sum.inr u, by simp [Xu]⟩ = .inr a₂ := by
      intro p hp
      have hres := (Finset.mem_filter.mp hp).2
      have hpb1 : p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 := by
        have h1 := congrArg (fun q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂)
          {Sum.inl b₁} ↦ q ⟨Sum.inl b₁, Finset.mem_singleton_self _⟩) hres
        exact h1.trans hp₀_c1
      refine ⟨hpb1, ?_⟩
      let pair : Fin 2 → Xu.1 := ![⟨Sum.inl b₁, by simp [Xu]⟩, ⟨Sum.inr u, by simp [Xu]⟩]
      rcases p.map_rel .sep pair ⟨⟨b₁, rfl⟩, ⟨u, rfl⟩⟩ with
        ⟨⟨_, h1⟩, _⟩ | ⟨_, ⟨a₂, ha₂⟩⟩
      · change p ⟨Sum.inl b₁, by simp [Xu]⟩ = .inl _ at h1
        cases hpb1.symm.trans h1
      · exact ⟨a₂, ha₂⟩
    refine Finset.sum_of_injOn (fun p ↦ (match p ⟨Sum.inr u, by simp [Xu]⟩ with
        | .inr a₂ => a₂ | _ => 1)) ?_ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨h1c, ⟨a₁, ha₁⟩⟩ := hsep_u p₁ (Finset.mem_coe.mp hp₁)
      obtain ⟨h2c, ⟨a₂, ha₂⟩⟩ := hsep_u p₂ (Finset.mem_coe.mp hp₂)
      simp only [ha₁, ha₂] at hEq
      ext ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1c.trans h2c.symm
      · have hx'' := Finset.mem_singleton.mp hx'
        subst hx''
        exact ha₁.trans (congrArg OrElem.inr hEq |>.trans ha₂.symm)
    · intro a₂ _ hnot
      dsimp only
      split_ifs with hp
      · exfalso; apply hnot
        have hp_in : hp.choose ∈ Sp0 := by
          refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
          ext ⟨x, hx⟩
          have hx' : x = Sum.inl b₁ := Finset.mem_singleton.mp hx
          subst hx'
          exact hp.choose_spec.1.trans hp₀_c1.symm
        exact ⟨hp.choose, Finset.mem_coe.mpr hp_in, by simp [hp.choose_spec.2]⟩
      · rfl
    · intro p hp
      obtain ⟨hc, ⟨a₂, ha₂⟩⟩ := hsep_u p hp
      dsimp only
      simp only [ha₂]
      have hex : ∃ q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1,
          q ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧ q ⟨Sum.inr u, by simp [Xu]⟩ = .inr a₂ :=
        ⟨p, hc, ha₂⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have huniq : hex.choose = p := by
        ext ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hex.choose_spec.1.trans hc.symm
        · have hx'' := Finset.mem_singleton.mp hx'
          subst hx''
          exact hex.choose_spec.2.trans ha₂.symm
      rw [huniq]
  have hB1 : ∀ X : {Z : Finset B₂ // Z.card ≤ 1}, ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1 := by
    intro X
    by_cases h0 : X.1 = ∅
    · let f₀ : X.1 → Γ₂ := fun x ↦ False.elim (Finset.notMem_empty x.1 (by simpa [h0] using x.2))
      have hset : mapFinset (A := Γ₂) X.1 = {f₀} := by
        ext f; simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
        funext x; exact False.elim (Finset.notMem_empty x.1 (by simpa [h0] using x.2))
      rw [hset, Finset.sum_singleton]; simp [Φ, h0]
    · obtain ⟨u, hu_mem⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hu : X.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu_mem, fun y hy ↦ Finset.card_le_one.mp X.2 y hy u hu_mem⟩
      let e : (X.1 → Γ₂) ≃ Γ₂ :=
        { toFun := fun f ↦ f ⟨u, hu ▸ Finset.mem_singleton_self u⟩
          invFun := fun a₂ _ ↦ a₂
          left_inv := fun f ↦ funext fun x ↦ congrArg f
            (Subtype.ext (Finset.mem_singleton.mp (by simpa [hu] using x.2)).symm)
          right_inv := fun _ ↦ rfl }
      rw [← hB1_sing u]
      refine Finset.sum_equiv e (fun _ ↦ by simp) (fun f _ ↦ ?_)
      exact hlam_sing X u hu f
  refine ⟨Φ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨hB1, ?_, ?_⟩, fun x ↦ ?_⟩⟩
  · intro X Y hYX g
    dsimp only
    by_cases hY0 : Y.1 = ∅
    · refine (Finset.sum_congr (s₂ := mapFinset X.1) (by
          ext f; simp only [Finset.mem_filter, mem_mapFinset, true_and, iff_true]
          funext y; exact False.elim (Finset.notMem_empty y.1 (by simpa [hY0] using y.2)))
        (fun _ _ ↦ rfl)).trans ?_
      rw [hB1 X]; simp [Φ, hY0]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYeq : Y.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun y hy ↦ Finset.card_le_one.mp Y.2 y hy u hu⟩
      have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYeq, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
  · intro r R₂ b idx f
    dsimp only
    let u₀ : B₂ := b.1 (idx 0)
    have hu₀_eq : (tupleImage b.1 idx).1 = {u₀} := by
      ext x; rw [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    let a₀ : Γ₂ := f ⟨u₀, hu₀_eq ▸ Finset.mem_singleton_self u₀⟩
    rw [hlam_sing (tupleImage b.1 idx) u₀ hu₀_eq f]
    let Xu : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
      ⟨{Sum.inl b₁, Sum.inr u₀}, Finset.card_le_two.trans hk2⟩
    let Xb : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
      ⟨insert (Sum.inl b₁) (orEmbedRight (Finset.univ.image b.1)), by
        have h1 : (insert (Sum.inl b₁)
            (orEmbedRight (B₁ := B₁) (Finset.univ.image b.1))).card ≤
            (orEmbedRight (B₁ := B₁) (Finset.univ.image b.1)).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (orEmbedRight (B₁ := B₁) (Finset.univ.image b.1)).card ≤ r₂ := by
          simpa using Finset.card_image_le.trans (by simpa using R₂.2.2.1)
        omega⟩
    have hsu : Xu.1 ⊆ Xb.1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_insert_of_mem
          (mem_orEmbedRight.mpr ⟨u₀, Finset.mem_image_of_mem b.1 (Finset.mem_univ (idx 0)), rfl⟩)
    dsimp only
    by_cases hp_u : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1,
        p ⟨Sum.inl b₁, by simp [Xu]⟩ = .c1 ∧ p ⟨Sum.inr u₀, by simp [Xu]⟩ = .inr a₀
    · rw [dite_eq_left_of_eq_true (eq_true hp_u)]
      let Sp : Finset (PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1) :=
        (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1).filter
          (fun p ↦ p.restrict hsu = hp_u.choose)
      have hmarg := zAffine_marginal_all hkc hz Xb Xu hsu hp_u.choose
      have hmarg_q : (z ⟨Xu, hp_u.choose⟩ : ℚ) = ∑ p ∈ Sp, (z ⟨Xb, p⟩ : ℚ) := by
        exact_mod_cast hmarg.symm
      rw [hmarg_q]
      symm
      have hmem_a : ∀ p ∈ Sp,
          p ⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩ = .c1 ∧
          ∃ a : {t : Fin r → Γ₂ // RelMap R₂ t},
            (∀ j, p ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem (mem_orEmbedRight.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩ = .inr (a.1 j)) ∧
            (∀ j : Fin 1, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) := by
        intro p hp
        have hres := (Finset.mem_filter.mp hp).2
        have hpb1 : p ⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩ = .c1 := by
          have h1 := congrArg (fun q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1 ↦
            q ⟨Sum.inl b₁, by simp [Xu]⟩) hres
          exact h1.trans hp_u.choose_spec.1
        have hpu0 : p ⟨Sum.inr u₀, hsu (by simp [Xu])⟩ = .inr a₀ := by
          have h1 := congrArg (fun q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xu.1 ↦
            q ⟨Sum.inr u₀, by simp [Xu]⟩) hres
          exact h1.trans hp_u.choose_spec.2
        have hall_inr : ∀ j : Fin r, ∃ a_j : Γ₂,
            p ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem (mem_orEmbedRight.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩ = .inr a_j := by
          intro j
          let pair : Fin 2 → Xb.1 :=
            ![⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩,
              ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem (mem_orEmbedRight.mpr
                ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩]
          rcases p.map_rel .sep pair ⟨⟨b₁, rfl⟩, ⟨b.1 j, rfl⟩⟩ with
            ⟨⟨_, h1⟩, _⟩ | ⟨_, ⟨a_j, ha_j⟩⟩
          · change p ⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩ = .inl _ at h1
            cases hpb1.symm.trans h1
          · exact ⟨a_j, ha_j⟩
        refine ⟨hpb1, ?_⟩
        rcases p.map_rel (.right R₂)
            (fun j ↦ ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem (mem_orEmbedRight.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩)
            ⟨b.1, rfl, b.2⟩ with
          ⟨a, ha, hRa⟩ | hc | ⟨_, _, ⟨j, hj⟩⟩
        · refine ⟨⟨a, hRa⟩, fun j ↦ congrFun ha j, fun j ↦ ?_⟩
          rw [Fin.eq_zero j]
          exact OrElem.inr.inj ((congrFun ha (idx 0)).symm.trans hpu0)
        · obtain ⟨a_j, ha_j⟩ := hall_inr ⟨0, R₂.2.1⟩
          exact False.elim (by cases (hc ⟨0, R₂.2.1⟩).symm.trans ha_j)
        · obtain ⟨a_j, ha_j⟩ := hall_inr j
          exact False.elim (by cases hj.symm.trans ha_j)
      obtain ⟨Δ, δ, hΔδ⟩ := isRightCoset_iff.mp R₂.2.2.2
      let defA : {t : Fin r → Γ₂ // RelMap R₂ t} :=
        ⟨δ, by rw [cosetTemplate_relMap, hΔδ]; exact ⟨1, Δ.one_mem, one_mul δ⟩⟩
      let toA (p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1) :
          {t : Fin r → Γ₂ // RelMap R₂ t} :=
        if hp : p ∈ Sp then (hmem_a p hp).2.choose else defA
      refine Finset.sum_of_injOn toA ?_ ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hp₁' : p₁ ∈ Sp := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ Sp := Finset.mem_coe.mp hp₂
        have h1c := (hmem_a p₁ hp₁').1
        have h2c := (hmem_a p₂ hp₂').1
        have h1 := (hmem_a p₁ hp₁').2.choose_spec.1
        have h2 := (hmem_a p₂ hp₂').2.choose_spec.1
        have hto : (hmem_a p₁ hp₁').2.choose = (hmem_a p₂ hp₂').2.choose := by
          simpa [toA, dite_eq_left_of_eq_true (eq_true hp₁'),
            dite_eq_left_of_eq_true (eq_true hp₂')] using hEq
        ext ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1c.trans h2c.symm
        · obtain ⟨y, hy, rfl⟩ := mem_orEmbedRight.mp hx'
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact (h1 j).trans (by rw [hto]; exact (h2 j).symm)
      · intro p hp
        have hp' : p ∈ Sp := Finset.mem_coe.mp hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_relTupleFinset, true_and, toA,
          dite_eq_left_of_eq_true (eq_true hp')]
        exact (hmem_a p hp').2.choose_spec.2
      · intro a ha hnot
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
        simp only [Φ]
        split_ifs with hp
        · exfalso; apply hnot
          have hp_in : hp.choose ∈ Sp := by
            refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_⟩
            ext ⟨x, hx⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hp.choose_spec.1.trans hp_u.choose_spec.1.symm
            · have hx'' := Finset.mem_singleton.mp hx'
              subst hx''
              have h1 := hp.choose_spec.2 (idx 0)
              have h2 := ha 0
              change hp.choose ⟨Sum.inr (b.1 (idx 0)), _⟩ = hp_u.choose ⟨Sum.inr u₀, _⟩
              rw [h1, hp_u.choose_spec.2]
              exact congrArg OrElem.inr h2
          refine ⟨hp.choose, Finset.mem_coe.mpr hp_in, ?_⟩
          simp only [toA, dite_eq_left_of_eq_true (eq_true hp_in)]
          apply Subtype.ext; funext j
          exact OrElem.inr.inj (((hmem_a hp.choose hp_in).2.choose_spec.1 j).symm.trans
            (hp.choose_spec.2 j))
        · rfl
      · intro p hp
        have h1c := (hmem_a p hp).1
        have hspec := (hmem_a p hp).2.choose_spec.1
        simp only [toA, dite_eq_left_of_eq_true (eq_true hp), Φ]
        have hex : ∃ q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1,
            q ⟨Sum.inl b₁, Finset.mem_insert_self _ _⟩ = .c1 ∧
            ∀ j, q ⟨Sum.inr (b.1 j), Finset.mem_insert_of_mem (mem_orEmbedRight.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)⟩ =
              .inr ((hmem_a p hp).2.choose.1 j) := ⟨p, h1c, hspec⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have huniq : hex.choose = p := by
          ext ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hex.choose_spec.1.trans h1c.symm
          · obtain ⟨y, hy, rfl⟩ := mem_orEmbedRight.mp hx'
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact (hex.choose_spec.2 j).trans (hspec j).symm
        rw [huniq]
    · rw [dite_eq_right_of_eq_false (eq_false hp_u)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
      simp only [Φ]
      split_ifs with hp
      · exfalso; apply hp_u
        refine ⟨hp.choose.restrict hsu, hp.choose_spec.1, ?_⟩
        change hp.choose ⟨Sum.inr (b.1 (idx 0)), _⟩ = .inr a₀
        rw [hp.choose_spec.2 (idx 0)]
        exact congrArg OrElem.inr (ha 0)
      · rfl
  · cases x with
    | lam X f =>
      simp only [Φ]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    | mu R₂ b a =>
      simp only [Φ]
      split_ifs
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩

private theorem orNPC_step3_inCSP {Γ₁ Γ₂ : Type} [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] {r₁ r₂ k : ℕ} (hk₁ : r₁ + 1 ≤ k) (hk2 : 2 ≤ k)
    {B₁ B₂ : Type} [Finite B₁]
    [(CosetLang Γ₁ r₁).Structure B₁] [(CosetLang Γ₂ r₂).Structure B₂]
    (H :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      KConsistencyFamily (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
        (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k)
    (hkc :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      IsKConsistent H)
    (z :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      CSPVar (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k → ℤ)
    (hz :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      IsZAffineSolution H z)
    (hall_inl :
      let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
      let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
      let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
      ∀ (u : B₁) (p : PartialHom (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂))
          (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u}),
        p ∈ H ⟨{Sum.inl u}, by simp; omega⟩ →
        ∃ a₁ : Γ₁, p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁) :
    let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
    InCSP (CosetLang Γ₁ r₁) Γ₁ B₁ := by
  classical
  dsimp only
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orNPCStruct
  let _ : L.Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : Fintype B₁ := Fintype.ofFinite B₁
  obtain ⟨hz_supp, hz_sum, _⟩ := isZAffineSolution_iff.mp hz
  have hkc_down := (isKConsistent_iff.mp hkc).2
  apply ((aipSolves_iff.mp (thm_abelianSolvedByAIP Γ₁ r₁)) B₁).mp
  rw [aipAccepts_iff]
  let Φ : IPVar L₁ B₁ Γ₁ 1 → ℚ := fun
    | .lam X f =>
      if X.1 = ∅ then 1
      else if h1 : ∃ u : B₁, X.1 = {u} then
        let u := h1.choose
        let a₁ := f ⟨u, h1.choose_spec ▸ Finset.mem_singleton_self u⟩
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
            p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁ then
          (z ⟨⟨{Sum.inl u}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0
      else 0
    | .mu R₁ b a =>
      let Xb : Finset (B₁ ⊕ B₂) := orEmbedLeft (Finset.univ.image b.1)
      have hXb : Xb.card ≤ k := by
        simpa [Xb] using
          Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))
      if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb,
          ∀ j, p ⟨Sum.inl (b.1 j), mem_orEmbedLeft.mpr
            ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩⟩ = .inl (a.1 j) then
        (z ⟨⟨Xb, hXb⟩, hp.choose⟩ : ℚ)
      else 0
  have hlam_sing : ∀ (X : {Z : Finset B₁ // Z.card ≤ 1}) (u : B₁) (hu : X.1 = {u})
      (f : X.1 → Γ₁),
      Φ (.lam X f) =
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
            p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ =
              .inl (f ⟨u, hu ▸ Finset.mem_singleton_self u⟩) then
          (z ⟨⟨{Sum.inl u}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0 := by
    intro X u hu f
    have hne_X : X.1 ≠ ∅ := by rw [hu]; simp
    have hex : ∃ u' : B₁, X.1 = {u'} := ⟨u, hu⟩
    simp only [Φ, hne_X, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
    have hueq : hex.choose = u := Finset.singleton_injective (hex.choose_spec.symm.trans hu)
    cases hueq
    rfl
  have hB1_sing : ∀ u : B₁,
      (∑ a₁ : Γ₁,
        if hp : ∃ p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
            p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁ then
          (z ⟨⟨{Sum.inl u}, by simp; omega⟩, hp.choose⟩ : ℚ)
        else 0) = 1 := by
    intro u
    have htot_q : (∑ p ∈ partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
        (z ⟨⟨{Sum.inl u}, by simp; omega⟩, p⟩ : ℚ)) = 1 := by
      exact_mod_cast hz_sum ⟨{Sum.inl u}, by simp; omega⟩
    rw [← htot_q]
    symm
    have hsum_inl :
        ∑ p ∈ partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
          (z ⟨⟨{Sum.inl u}, by simp; omega⟩, p⟩ : ℚ) =
        ∑ p ∈ (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u}).filter
          (fun p ↦ ∃ a₁ : Γ₁, p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁),
          (z ⟨⟨{Sum.inl u}, by simp; omega⟩, p⟩ : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hnot ↦ ?_)
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hnot
      exact_mod_cast hz_supp ⟨{Sum.inl u}, by simp; omega⟩ p (fun hpH ↦ hnot (hall_inl u p hpH))
    rw [hsum_inl]
    refine Finset.sum_of_injOn (fun p ↦ (match p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ with
        | .inl a₁ => a₁ | _ => 1)) ?_ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and] at hp₁ hp₂
      obtain ⟨a₁, ha₁⟩ := hp₁; obtain ⟨a₂, ha₂⟩ := hp₂
      simp only [ha₁, ha₂] at hEq
      ext ⟨x, hx⟩
      have hx' : x = Sum.inl u := Finset.mem_singleton.mp hx
      subst hx'
      exact ha₁.trans (congrArg OrElem.inl hEq |>.trans ha₂.symm)
    · intro a₁ _ hnot
      split_ifs with hp
      · exfalso; apply hnot
        exact ⟨hp.choose, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨mem_partialHomFinset _, ⟨a₁, hp.choose_spec⟩⟩), by simp [hp.choose_spec]⟩
      · rfl
    · intro p hp
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp
      obtain ⟨a₁, ha₁⟩ := hp
      simp only [ha₁]
      have hex : ∃ q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u},
          q ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁ := ⟨p, ha₁⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have huniq : hex.choose = p := by
        ext ⟨x, hx⟩; have hx' : x = Sum.inl u := Finset.mem_singleton.mp hx; subst hx'
        exact hex.choose_spec.trans ha₁.symm
      rw [huniq]
  have hB1 : ∀ X : {Z : Finset B₁ // Z.card ≤ 1}, ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1 := by
    intro X
    by_cases h0 : X.1 = ∅
    · let f₀ : X.1 → Γ₁ := fun x ↦ False.elim (Finset.notMem_empty x.1 (by simpa [h0] using x.2))
      have hset : mapFinset (A := Γ₁) X.1 = {f₀} := by
        ext f; simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
        funext x; exact False.elim (Finset.notMem_empty x.1 (by simpa [h0] using x.2))
      rw [hset, Finset.sum_singleton]; simp [Φ, h0]
    · obtain ⟨u, hu_mem⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hu : X.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu_mem, fun y hy ↦ Finset.card_le_one.mp X.2 y hy u hu_mem⟩
      let e : (X.1 → Γ₁) ≃ Γ₁ :=
        { toFun := fun f ↦ f ⟨u, hu ▸ Finset.mem_singleton_self u⟩
          invFun := fun a₁ _ ↦ a₁
          left_inv := fun f ↦ funext fun x ↦ congrArg f
            (Subtype.ext (Finset.mem_singleton.mp (by simpa [hu] using x.2)).symm)
          right_inv := fun _ ↦ rfl }
      rw [← hB1_sing u]
      refine Finset.sum_equiv e (fun _ ↦ by simp) (fun f _ ↦ ?_)
      exact hlam_sing X u hu f
  refine ⟨Φ, isAIPSolution_iff.mpr ⟨isIPSolution_iff.mpr ⟨hB1, ?_, ?_⟩, fun x ↦ ?_⟩⟩
  · intro X Y hYX g
    dsimp only
    by_cases hY0 : Y.1 = ∅
    · refine (Finset.sum_congr (s₂ := mapFinset X.1) (by
          ext f; simp only [Finset.mem_filter, mem_mapFinset, true_and, iff_true]
          funext y; exact False.elim (Finset.notMem_empty y.1 (by simpa [hY0] using y.2)))
        (fun _ _ ↦ rfl)).trans ?_
      rw [hB1 X]; simp [Φ, hY0]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
      have hYeq : Y.1 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hu, fun y hy ↦ Finset.card_le_one.mp Y.2 y hy u hu⟩
      have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYeq, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
  · intro r R₁ b idx f
    dsimp only
    let u₀ : B₁ := b.1 (idx 0)
    have hu₀_eq : (tupleImage b.1 idx).1 = {u₀} := by
      ext x; rw [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    let a₀ : Γ₁ := f ⟨u₀, hu₀_eq ▸ Finset.mem_singleton_self u₀⟩
    rw [hlam_sing (tupleImage b.1 idx) u₀ hu₀_eq f]
    let Xb : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
      ⟨orEmbedLeft (Finset.univ.image b.1), by
        simpa using
          Finset.card_image_le.trans (by simpa using R₁.2.2.1.trans (by omega))⟩
    have hsu : ({Sum.inl u₀} : Finset (B₁ ⊕ B₂)) ⊆ Xb.1 :=
      Finset.singleton_subset_iff.mpr
        (mem_orEmbedLeft.mpr ⟨u₀, Finset.mem_image_of_mem b.1 (Finset.mem_univ (idx 0)), rfl⟩)
    by_cases hp0 : ∃ p₀ : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u₀},
        p₀ ⟨Sum.inl u₀, Finset.mem_singleton_self _⟩ = .inl a₀
    · rw [dite_eq_left_of_eq_true (eq_true hp0)]
      have hmarg := zAffine_marginal_all hkc hz Xb ⟨{Sum.inl u₀}, by simp; omega⟩ hsu hp0.choose
      have hmarg_q : (z ⟨⟨{Sum.inl u₀}, by simp; omega⟩, hp0.choose⟩ : ℚ) =
          ∑ p ∈ (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1).filter
            (fun p ↦ p.restrict hsu = hp0.choose), (z ⟨Xb, p⟩ : ℚ) := by
        exact_mod_cast hmarg.symm
      rw [hmarg_q]
      let Sp : Finset (PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1) :=
        (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1).filter
          (fun p ↦ p.restrict hsu = hp0.choose ∧ p ∈ H Xb)
      have hsum_H :
          ∑ p ∈ (partialHomFinset (L := L) (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1).filter
            (fun p ↦ p.restrict hsu = hp0.choose), (z ⟨Xb, p⟩ : ℚ) =
          ∑ p ∈ Sp, (z ⟨Xb, p⟩ : ℚ) := by
        symm
        refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
        · simp only [Sp, Finset.mem_filter, mem_partialHomFinset, true_and] at hp ⊢; exact hp.1
        · simp only [Sp, Finset.mem_filter, mem_partialHomFinset, true_and] at hp hnot
          exact_mod_cast hz_supp Xb p (fun hpH ↦ hnot ⟨hp, hpH⟩)
      rw [hsum_H]
      symm
      have hmem_a : ∀ p ∈ Sp,
          ∃ a : {t : Fin r → Γ₁ // RelMap R₁ t},
            (∀ j, p ⟨Sum.inl (b.1 j), mem_orEmbedLeft.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩⟩ = .inl (a.1 j)) ∧
            (∀ j : Fin 1, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) := by
        intro p hp
        obtain ⟨hres, hpH⟩ := (Finset.mem_filter.mp hp).2
        have hpu0 : p ⟨Sum.inl u₀, hsu (Finset.mem_singleton_self _)⟩ = .inl a₀ := by
          have h1 := congrArg (fun q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂)
            {Sum.inl u₀} ↦ q ⟨Sum.inl u₀, Finset.mem_singleton_self _⟩) hres
          exact h1.trans hp0.choose_spec
        have hall_j : ∀ j : Fin r, ∃ a_j : Γ₁,
            p ⟨Sum.inl (b.1 j), mem_orEmbedLeft.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩⟩ = .inl a_j := by
          intro j
          have hsj : ({Sum.inl (b.1 j)} : Finset (B₁ ⊕ B₂)) ⊆ Xb.1 :=
            Finset.singleton_subset_iff.mpr (mem_orEmbedLeft.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩)
          have hresH := hkc_down Xb ⟨{Sum.inl (b.1 j)}, by simp; omega⟩ hsj p hpH
          exact hall_inl (b.1 j) (p.restrict hsj) hresH
        rcases p.map_rel (.left R₁)
            (fun j ↦ ⟨Sum.inl (b.1 j), mem_orEmbedLeft.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩⟩)
            ⟨b.1, rfl, b.2⟩ with
          ⟨a, ha, hRa⟩ | hc | ⟨_, _, ⟨j, hj⟩⟩
        · refine ⟨⟨a, hRa⟩, fun j ↦ congrFun ha j, fun j ↦ ?_⟩
          rw [Fin.eq_zero j]
          exact OrElem.inl.inj ((congrFun ha (idx 0)).symm.trans hpu0)
        · obtain ⟨a_j, ha_j⟩ := hall_j ⟨0, R₁.2.1⟩
          exact False.elim (by cases (hc ⟨0, R₁.2.1⟩).symm.trans ha_j)
        · obtain ⟨a_j, ha_j⟩ := hall_j j
          exact False.elim (by cases hj.symm.trans ha_j)
      obtain ⟨Δ, δ, hΔδ⟩ := isRightCoset_iff.mp R₁.2.2.2
      let defA : {t : Fin r → Γ₁ // RelMap R₁ t} :=
        ⟨δ, by rw [cosetTemplate_relMap, hΔδ]; exact ⟨1, Δ.one_mem, one_mul δ⟩⟩
      let toA (p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1) :
          {t : Fin r → Γ₁ // RelMap R₁ t} :=
        if hp : p ∈ Sp then (hmem_a p hp).choose else defA
      refine Finset.sum_of_injOn toA ?_ ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hp₁' : p₁ ∈ Sp := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ Sp := Finset.mem_coe.mp hp₂
        have h1 := (hmem_a p₁ hp₁').choose_spec.1
        have h2 := (hmem_a p₂ hp₂').choose_spec.1
        have hto : (hmem_a p₁ hp₁').choose = (hmem_a p₂ hp₂').choose := by
          simpa [toA, dite_eq_left_of_eq_true (eq_true hp₁'),
            dite_eq_left_of_eq_true (eq_true hp₂')] using hEq
        ext ⟨x, hx⟩
        obtain ⟨y, hy, rfl⟩ := mem_orEmbedLeft.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact (h1 j).trans (by rw [hto]; exact (h2 j).symm)
      · intro p hp
        have hp' : p ∈ Sp := Finset.mem_coe.mp hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_relTupleFinset, true_and, toA,
          dite_eq_left_of_eq_true (eq_true hp')]
        exact (hmem_a p hp').choose_spec.2
      · intro a ha hnot
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
        simp only [Φ]
        split_ifs with hp
        · by_cases hpH : hp.choose ∈ H Xb
          · exfalso; apply hnot
            have hp_in : hp.choose ∈ Sp := by
              refine Finset.mem_filter.mpr ⟨mem_partialHomFinset _, ?_, hpH⟩
              ext ⟨x, hx⟩
              have hx' : x = Sum.inl u₀ := Finset.mem_singleton.mp hx
              subst hx'
              have h1 := hp.choose_spec (idx 0)
              have h2 := ha 0
              change hp.choose ⟨Sum.inl (b.1 (idx 0)), _⟩ = hp0.choose ⟨Sum.inl u₀, _⟩
              rw [h1, hp0.choose_spec]
              exact congrArg OrElem.inl h2
            refine ⟨hp.choose, Finset.mem_coe.mpr hp_in, ?_⟩
            simp only [toA, dite_eq_left_of_eq_true (eq_true hp_in)]
            apply Subtype.ext; funext j
            exact OrElem.inl.inj (((hmem_a hp.choose hp_in).choose_spec.1 j).symm.trans
              (hp.choose_spec j))
          · exact_mod_cast hz_supp Xb hp.choose hpH
        · rfl
      · intro p hp
        have hspec := (hmem_a p hp).choose_spec.1
        simp only [toA, dite_eq_left_of_eq_true (eq_true hp), Φ]
        have hex : ∃ q : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) Xb.1,
            ∀ j, q ⟨Sum.inl (b.1 j), mem_orEmbedLeft.mpr
              ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j), rfl⟩⟩ =
              .inl ((hmem_a p hp).choose.1 j) := ⟨p, hspec⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have huniq : hex.choose = p := by
          ext ⟨x, hx⟩
          obtain ⟨y, hy, rfl⟩ := mem_orEmbedLeft.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact (hex.choose_spec j).trans (hspec j).symm
        rw [huniq]
    · rw [dite_eq_right_of_eq_false (eq_false hp0)]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
      simp only [Φ]
      split_ifs with hp
      · exfalso; apply hp0
        refine ⟨hp.choose.restrict hsu, ?_⟩
        change hp.choose ⟨Sum.inl (b.1 (idx 0)), _⟩ = .inl a₀
        rw [hp.choose_spec (idx 0)]
        exact congrArg OrElem.inl (ha 0)
      · rfl
  · cases x with
    | lam X f =>
      simp only [Φ]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    | mu R₁ b a =>
      simp only [Φ]
      split_ifs
      · exact ⟨z _, rfl⟩
      · exact ⟨0, by simp⟩

/-- **Refutation of Theorem 5.9's `OR_NPC` construction (`journalVersion.tex:2339,2427-2478`,
`arXiv:2407.09097`)**: For any finite Abelian groups `Γ₁, Γ₂`, arities `r₁, r₂ : ℕ`, width
`k ≥ max 2 (max r₁ r₂ + 1)`, and finite nonempty unsatisfiable instances `B₁ ∉ CSP(Γ₁^[r₁])` and
`B₂ ∉ CSP(Γ₂^[r₂])`, cohomological `k`-consistency **rejects** `OR[B₁, B₂]` against
`OR_NPC[Γ₁^[r₁], Γ₂^[r₂]]`.

In Round 1, fixing any `b₁ ∈ B₁` to `c₁` forces every `b₂ ∈ B₂` (via `S`) strictly into `Γ₂`
(never `c₂`), so any integral solution with `z({b₁}, c₁) = 1` marginalizes to an `AIP` solution
of `(B₂, Γ₂^[r₂])`, contradicting `B₂ ∉ CSP(Γ₂^[r₂])`. Hence no `f ∈ H*({b₁})` maps `b₁ ↦ c₁`;
combined with `S`-edges to `B₂`, every `f ∈ H*({b₁})` maps `b₁` strictly into `Γ₁`, so any
integral solution supported on `H*` restricts directly to an `AIP` solution of `(B₁, Γ₁^[r₁])`,
contradicting `B₁ ∉ CSP(Γ₁^[r₁])`. -/
theorem not_cohomAccepts_orNPC_of_abelian (Γ₁ Γ₂ : Type) [Fintype Γ₁] [Fintype Γ₂]
    [CommGroup Γ₁] [CommGroup Γ₂] (r₁ r₂ k : ℕ)
    (hk₁ : r₁ + 1 ≤ k) (hk₂ : r₂ + 1 ≤ k) (hk2 : 2 ≤ k)
    (B₁ B₂ : Type) [Finite B₁] [Finite B₂]
    [(CosetLang Γ₁ r₁).Structure B₁] [(CosetLang Γ₂ r₂).Structure B₂]
    [Nonempty B₂]
    (hnot₁ : let _ := cosetTemplate Γ₁ r₁; ¬ InCSP (CosetLang Γ₁ r₁) Γ₁ B₁)
    (hnot₂ : let _ := cosetTemplate Γ₂ r₂; ¬ InCSP (CosetLang Γ₂ r₂) Γ₂ B₂) :
    let _ : (CosetLang Γ₁ r₁).Structure Γ₁ := cosetTemplate Γ₁ r₁
    let _ : (CosetLang Γ₂ r₂).Structure Γ₂ := cosetTemplate Γ₂ r₂
    let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (OrElem Γ₁ Γ₂) := orNPCStruct
    let _ : (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ¬ CohomAccepts (orLang (CosetLang Γ₁ r₁) (CosetLang Γ₂ r₂)) (OrElem Γ₁ Γ₂) (B₁ ⊕ B₂) k := by
  classical
  dsimp only
  let _ := cosetTemplate Γ₁ r₁; let _ := cosetTemplate Γ₂ r₂
  let L₁ := CosetLang Γ₁ r₁; let L₂ := CosetLang Γ₂ r₂; let L := orLang L₁ L₂
  let _ : L.Structure (OrElem Γ₁ Γ₂) := orNPCStruct
  let _ : L.Structure (B₁ ⊕ B₂) := orInstanceStruct
  intro hacc
  let H := cohomKConsistency L (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k
  have hH := isCohomStable_iff.mp (isCohomStable_cohomKConsistency L (B₁ ⊕ B₂) (OrElem Γ₁ Γ₂) k)
  have hkc := isKConsistent_iff.mp hH.1
  have hne : ∀ X : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k}, (H X).Nonempty :=
    cohomAccepts_iff.mp hacc
  have hno_c1 : ∀ (b₁ : B₁) (p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl b₁}),
      p ∈ H ⟨{Sum.inl b₁}, by simp; omega⟩ →
      p ⟨Sum.inl b₁, Finset.mem_singleton_self _⟩ ≠ .c1 := by
    intro b₁ p₀ hp₀ hp₀_c1
    obtain ⟨z, hz, hz1, _⟩ := hH.2 ⟨{Sum.inl b₁}, by simp; omega⟩ p₀ hp₀
    exact orNPC_step1_no_c1 hk₂ hk2 hnot₂ H hH.1 b₁ p₀ z hz hz1 hp₀_c1
  obtain ⟨b₂⟩ := ‹Nonempty B₂›
  have hall_inl : ∀ (u : B₁) (p : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u}),
      p ∈ H ⟨{Sum.inl u}, by simp; omega⟩ →
      ∃ a₁ : Γ₁, p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ = .inl a₁ := by
    intro u p hp
    let X : {Z : Finset (B₁ ⊕ B₂) // Z.card ≤ k} :=
      ⟨{Sum.inl u, Sum.inr b₂}, Finset.card_le_two.trans hk2⟩
    have hsub : ({Sum.inl u} : Finset (B₁ ⊕ B₂)) ⊆ X.1 :=
      Finset.singleton_subset_iff.mpr (by simp [X])
    obtain ⟨q, _, hq_res⟩ := hkc.1 X ⟨{Sum.inl u}, by simp; omega⟩ hsub p hp
    have hqu : q ⟨Sum.inl u, by simp [X]⟩ = p ⟨Sum.inl u, Finset.mem_singleton_self _⟩ :=
      congrArg (fun f : PartialHom L (B := B₁ ⊕ B₂) (A := OrElem Γ₁ Γ₂) {Sum.inl u} ↦
        f ⟨Sum.inl u, Finset.mem_singleton_self _⟩) hq_res
    let pair : Fin 2 → X.1 := ![⟨Sum.inl u, by simp [X]⟩, ⟨Sum.inr b₂, by simp [X]⟩]
    rcases q.map_rel .sep pair ⟨⟨u, rfl⟩, ⟨b₂, rfl⟩⟩ with
      ⟨⟨a₁, ha₁⟩, _⟩ | ⟨hc1 | ⟨a₁, _, ha₁⟩, _⟩
    · exact ⟨a₁, hqu.symm.trans ha₁⟩
    · exact False.elim (hno_c1 u p hp (hqu.symm.trans hc1))
    · exact ⟨a₁, hqu.symm.trans ha₁⟩
  obtain ⟨f₀, hf₀⟩ := hne ⟨∅, Nat.zero_le k⟩
  obtain ⟨z, hz, _, _⟩ := hH.2 ⟨∅, Nat.zero_le k⟩ f₀ hf₀
  exact hnot₁ (orNPC_step3_inCSP hk₁ hk2 H hH.1 z hz hall_inl)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness for `not_cohomAccepts_orNPC_of_abelian`
using `ℤ_2^[3]`, `ℤ_3^[3]`, `k = 4`, and the `3`-element minimal no-instances `minNoInstZMod 2`
and `minNoInstZMod 3`. -/
theorem not_cohomAccepts_orNPC_of_abelian_nonvacuous :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Fin 3) := minNoInstZMod 2
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Fin 3) := minNoInstZMod 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orNPCStruct
    let _ : Z2Z3OrLang.Structure (Fin 3 ⊕ Fin 3) := orInstanceStruct
    ¬ InCSP (CosetLang (Multiplicative (ZMod 2)) 3) (Multiplicative (ZMod 2)) (Fin 3) ∧
    ¬ InCSP (CosetLang (Multiplicative (ZMod 3)) 3) (Multiplicative (ZMod 3)) (Fin 3) ∧
    ¬ CohomAccepts Z2Z3OrLang Z2Z3OrElem (Fin 3 ⊕ Fin 3) 4 := by
  dsimp only
  let _ := cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ := cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ := minNoInstZMod 2; let _ := minNoInstZMod 3
  have h2 := (isMinimalNoInstance_iff.mp (isMinimalNoInstance_minNoInstZMod 2 (by omega))).1
  have h3 := (isMinimalNoInstance_iff.mp (isMinimalNoInstance_minNoInstZMod 3 (by omega))).1
  exact ⟨h2, h3, not_cohomAccepts_orNPC_of_abelian
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) 3 3 4 (by omega) (by omega) (by omega)
    (Fin 3) (Fin 3) h2 h3⟩

/-- Unconditional non-degenerate witness for `thm_cohomologySolvesCounterexample` at `k = 4`
on `OR_T[ℤ_2^[3], ℤ_3^[3]]`, together with its concrete rejection of `OR[minNoInstZMod 2,
minNoInstZMod 3]`. -/
theorem thm_cohomologySolvesCounterexample_nonvacuous :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Fin 3) := minNoInstZMod 2
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Fin 3) := minNoInstZMod 3
    let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
    let _ : Z2Z3OrLang.Structure (Fin 3 ⊕ Fin 3) := orInstanceStruct
    CohomSolves Z2Z3OrLang Z2Z3OrElem (fun _ ↦ 4) ∧
    ¬ CohomAccepts Z2Z3OrLang Z2Z3OrElem (Fin 3 ⊕ Fin 3) 4 := by
  dsimp only
  let _ := cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ := cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ := minNoInstZMod 2; let _ := minNoInstZMod 3
  let _ : Z2Z3OrLang.Structure Z2Z3OrElem := orTractableStruct
  let _ : Z2Z3OrLang.Structure (Fin 3 ⊕ Fin 3) := orInstanceStruct
  have hsol : CohomSolves Z2Z3OrLang Z2Z3OrElem (fun _ ↦ 4) :=
    thm_mainPowerOfCohomology_part1 4 le_rfl
  refine ⟨hsol, fun hacc ↦ ?_⟩
  have hCSP : InCSP Z2Z3OrLang Z2Z3OrElem (Fin 3 ⊕ Fin 3) :=
    (cohomSolves_iff.mp hsol (Fin 3 ⊕ Fin 3)).mp hacc
  rcases (lem_hom_or_construction_correct ∅ ∅).mp hCSP with h2 | h3
  · exact (isMinimalNoInstance_iff.mp (isMinimalNoInstance_minNoInstZMod 2 (by omega))).1 h2
  · exact (isMinimalNoInstance_iff.mp (isMinimalNoInstance_minNoInstZMod 3 (by omega))).1 h3

end Papers.arxiv_2407_09097
