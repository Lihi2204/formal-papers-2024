module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17698.EMagmas
public import Papers.arxiv_2407_17698.FullAndSplit
public import Papers.arxiv_2407_17698.PresentationReductions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Equidecomposable Presentation Invariance, Theorem 8.2, Example 8.3, and Direct Products

Formalization under standard Lean axioms of Remark 7.8 (`equi.tex:905–906`), Theorem 8.2
(`\label{TheoremCharactFPmagmas}`, lines 996–1028), Example 8.3 (lines 1000–1014), and Remark 8.6
(lines 1050–1052) of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020),
`arXiv:2407.17698v1` (`equi.tex`).

## Main declarations

- **Ordinary magma presentations and Remark 7.8**: `FinPres.ordCon`, `FinPres.ordMagma`,
  `FinPres.StepIV.ordMagma_nonempty_equiv`, `FinPres.StepV.ordMagma_nonempty_equiv`,
  `FinPres.StepVI.ordMagma_nonempty_equiv`, `FinPres.StepVII.ordMagma_nonempty_equiv`,
  `FinPres.Step₂.ordMagma_nonempty_equiv`, `FinPres.StepI.not_forall_ordMagma_equiv`,
  `FinPres.StepII.not_forall_ordMagma_equiv`, `FinPres.StepIII.not_forall_ordMagma_equiv`.
- **Characterization of finitely presented equidecomposable magmas (Theorem 8.2)**:
  `AddMagma.EMagma.isEquidec`, `AddMagma.IsFinitelyPresentedEquidec.exists_isEForm_emagma`,
  `AddMagma.EMagma.isFinitelyPresentedEquidec`.
- **Worked reduction example (Example 8.3)**: `ex83Rel`, `ex83Pres`, `ex83Phi`, `isEForm_ex83Phi`,
  `ex83PresEquivEMagma`, `ex83EMagmaEquivFreeProd`, `ex83PresEquivFreeProd`.
- **Direct products of $\mathbb{E}$-magmas and non-finite-generation obstruction (Remark 8.6)**:
  `AddMagma.EMagma.punitProdEquiv`, `AddMagma.EMagma.prodPUnitEquiv`,
  `AddMagma.EMagma.prodOfIdNonemptyEquiv`, `AddMagma.EMagma.prod_of_unit_equiv_of_nat`,
  `AddMagma.IsFinitelyPresentedEquidec.exists_finite_closure_eq_top`,
  `AddMagma.EMagma.exists_finite_closure_eq_top`,
  `AddMagma.EMagma.not_isFinitelyPresentedEquidec_prod_of_unit`,
  `AddMagma.EMagma.not_exists_finite_emagma_equiv_prod_self`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 7, Remark 7.8 (lines 905–906): ordinary magma invariance of `(IV)`–`(VII)` and
  non-invariance of `(I)`–`(III)` on `FinPres.ordMagma`.
- Section 8, Theorem 8.2 (`\label{TheoremCharactFPmagmas}`, lines 996–1028):
  `AddMagma.EMagma.isEquidec` and repaired normalization proof of
  `AddMagma.IsFinitelyPresentedEquidec.exists_isEForm_emagma` bypassing Lemma 7.10.
- Section 8, Example 8.3 (lines 1000–1014): `ex83Pres`, `ex83Phi`, `ex83PresEquivEMagma`,
  `ex83EMagmaEquivFreeProd`, `ex83PresEquivFreeProd`.
- Section 8, Remark 8.6 (lines 1050–1052): `AddMagma.EMagma.punitProdEquiv`,
  `AddMagma.EMagma.prodOfIdNonemptyEquiv`, `AddMagma.EMagma.prod_of_unit_equiv_of_nat`,
  `AddMagma.EMagma.not_exists_finite_emagma_equiv_prod_self`.

## Formalization Notes

- **`arXiv:2407.17698v1`, Section 8, Theorem 8.2 proof (lines 1018–1026)**:
  The paper's proof derives the E-form mapping for a finite presentation by reducing via
  Lemma 7.10 (`LemaIrred2`) to an irreducible presentation and claiming its relations form a
  partial function; both Lemma 7.10 and the partial-function claim fail in general (see
  `PresentationReductions.lean`). Here `AddMagma.IsFinitelyPresentedEquidec.exists_isEForm_emagma`
  establishes Theorem 8.2 cleanly by interleaved well-founded normalization on `(gens.card, m82)`.
-/

public section

namespace Papers.arxiv_2407_17698

universe u v

private def addEquivOfHom {M N : Type*} [Add M] [Add N] (f : M →ₙ+ N) (g : N →ₙ+ M)
    (hl : g.comp f = AddHom.id M) (hr : f.comp g = AddHom.id N) : M ≃+ N :=
  { toFun := f, invFun := g, left_inv := DFunLike.congr_fun hl,
    right_inv := DFunLike.congr_fun hr, map_add' := map_add f }

private def addEquivProdCongr {M₁ M₂ N₁ N₂ : Type*} [Add M₁] [Add M₂] [Add N₁] [Add N₂]
    (e₁ : M₁ ≃+ N₁) (e₂ : M₂ ≃+ N₂) : M₁ × M₂ ≃+ N₁ × N₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)

private lemma freeAddMagma_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (_root_.FreeAddMagma.map f) := by
  intro x y h; induction x generalizing y with
  | ih1 a => induction y with
    | ih1 _ => exact congrArg _root_.FreeAddMagma.of (hf (FreeAddMagma.of_injective h))
    | ih2 _ _ _ _ => exact (FreeAddMagma.of_ne_add (f a) _ _ h).elim
  | ih2 _ _ i1 i2 => induction y with
    | ih1 b => exact (FreeAddMagma.add_ne_of _ _ (f b) h).elim
    | ih2 _ _ _ _ =>
      simp only [map_add, FreeAddMagma.add_eq_add_iff] at h
      exact congrArg₂ (· + ·) (i1 h.1) (i2 h.2)

/-! ### 1. Ordinary Magma Presentations and Remark 7.8 -/

namespace FinPres
section OrdinaryMagma
variable {α : Type u}

/-- Ordinary additive congruence generated by `P.subtypeRels` (without closedness). -/
@[expose] def ordCon (P : FinPres α) : AddCon (FreeAddMagma {x : α // x ∈ P.gens}) :=
  _root_.addConGen fun x y ↦ (x, y) ∈ P.subtypeRels

lemma ordCon_def (P : FinPres α) :
    P.ordCon = _root_.addConGen fun x y ↦ (x, y) ∈ P.subtypeRels := by rfl

/-- Ordinary magma $\langle A \mid R \rangle_{\mathrm{mag}} = \mathbb{M}_A / \Theta(R)$
associated to a finite presentation `P : FinPres α`. -/
@[expose] def ordMagma (P : FinPres α) : Type u := P.ordCon.Quotient

/-- Magma addition on `P.ordMagma`. -/
instance instAddOrdMagma (P : FinPres α) : Add P.ordMagma :=
  inferInstanceAs (Add P.ordCon.Quotient)

/-- Canonical surjective homomorphism `FreeAddMagma {x : α // x ∈ P.gens} →ₙ+ P.ordMagma`. -/
def ordMk (P : FinPres α) : FreeAddMagma {x : α // x ∈ P.gens} →ₙ+ P.ordMagma :=
  P.ordCon.mkAddHom

lemma ordMk_def (P : FinPres α) : P.ordMk = P.ordCon.mkAddHom := by rfl

/-- Canonical generator map `{x : α // x ∈ P.gens} → P.ordMagma`. -/
def ordOf (P : FinPres α) (a : {x : α // x ∈ P.gens}) : P.ordMagma :=
  P.ordMk (_root_.FreeAddMagma.of a)

lemma ordOf_def (P : FinPres α) (a : {x : α // x ∈ P.gens}) :
    P.ordOf a = P.ordMk (_root_.FreeAddMagma.of a) := by rfl

/-- `P.ordMk` is surjective onto `P.ordMagma`. -/
theorem ordMk_surjective (P : FinPres α) : Function.Surjective P.ordMk := by
  rw [ordMk_def]; exact Quotient.mk''_surjective

theorem ordMk_eq_ordMk_iff (P : FinPres α) {u v : FreeAddMagma {x : α // x ∈ P.gens}} :
    P.ordMk u = P.ordMk v ↔ P.ordCon u v := by
  rw [ordMk_def]; exact P.ordCon.eq

/-- Every defining relation `(u, v) ∈ P.subtypeRels` holds in `P.ordMagma`. -/
theorem ordMk_eq_of_mem (P : FinPres α) {u v : FreeAddMagma {x : α // x ∈ P.gens}}
    (h : (u, v) ∈ P.subtypeRels) : P.ordMk u = P.ordMk v :=
  (P.ordMk_eq_ordMk_iff).mpr (by rw [ordCon_def]; exact _root_.AddConGen.Rel.of u v h)

/-- Homomorphisms out of `P.ordMagma` are determined by values on generators. -/
theorem ord_hom_ext (P : FinPres α) {N : Type*} [Add N] {g₁ g₂ : P.ordMagma →ₙ+ N}
    (h : ∀ a : {x : α // x ∈ P.gens}, g₁ (P.ordOf a) = g₂ (P.ordOf a)) : g₁ = g₂ :=
  AddCon.quotient_hom_ext (c := P.ordCon) (by
    ext a; exact (congrArg g₁ (P.ordOf_def a).symm).trans
      ((h a).trans (congrArg g₂ (P.ordOf_def a))))

/-- Universal property of the ordinary magma presentation `P.ordMagma` into any magma `N`. -/
def ordLift (P : FinPres α) {N : Type*} [Add N] (f : {x : α // x ∈ P.gens} → N)
    (hf : ∀ p ∈ P.subtypeRels,
      _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2) :
    P.ordMagma →ₙ+ N :=
  AddCon.liftAddHom P.ordCon (_root_.FreeAddMagma.lift f) <| by
    rw [ordCon_def]
    exact _root_.AddCon.addConGen_le.mpr fun x y hxy ↦ (_root_.AddCon.ker_rel _).mpr (hf (x, y) hxy)

lemma ordLift_def (P : FinPres α) {N : Type*} [Add N] (f : {x : α // x ∈ P.gens} → N)
    (hf : ∀ p ∈ P.subtypeRels,
      _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2) :
    P.ordLift f hf = AddCon.liftAddHom P.ordCon (_root_.FreeAddMagma.lift f) (by
      rw [ordCon_def]
      exact _root_.AddCon.addConGen_le.mpr fun x y hxy ↦
        (_root_.AddCon.ker_rel _).mpr (hf (x, y) hxy)) := by rfl

@[simp, grind =] theorem ordLift_ordMk (P : FinPres α) {N : Type*} [Add N]
    (f : {x : α // x ∈ P.gens} → N)
    (hf : ∀ p ∈ P.subtypeRels, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2)
    (w : FreeAddMagma {x : α // x ∈ P.gens}) :
    P.ordLift f hf (P.ordMk w) = _root_.FreeAddMagma.lift f w := by
  dsimp only [ordLift, ordMk]
  exact AddCon.liftAddHom_coe _ _ _ w

@[simp, grind =] theorem ordLift_ordOf (P : FinPres α) {N : Type*} [Add N]
    (f : {x : α // x ∈ P.gens} → N)
    (hf : ∀ p ∈ P.subtypeRels, _root_.FreeAddMagma.lift f p.1 = _root_.FreeAddMagma.lift f p.2)
    (a : {x : α // x ∈ P.gens}) :
    P.ordLift f hf (P.ordOf a) = f a := by
  rw [ordOf_def, ordLift_ordMk, _root_.FreeAddMagma.lift_of]

/-- Changing relations on the same generator set without changing the generated ordinary congruence
preserves `P.ordMagma` up to isomorphism. -/
theorem nonempty_ordEquiv_same_gens (P : FinPres α)
    {r' : Finset (FreeAddMagma α × FreeAddMagma α)} {hv'}
    (h12 : ∀ p ∈ P.subtypeRels, (⟨P.gens, r', hv'⟩ : FinPres α).ordCon p.1 p.2)
    (h21 : ∀ q ∈ (⟨P.gens, r', hv'⟩ : FinPres α).subtypeRels, P.ordCon q.1 q.2) :
    Nonempty (P.ordMagma ≃+ (⟨P.gens, r', hv'⟩ : FinPres α).ordMagma) := by
  refine ⟨_root_.AddCon.congr (AddEquiv.refl _) (le_antisymm ?_ ?_)⟩
  · change P.ordCon ≤ (⟨P.gens, r', hv'⟩ : FinPres α).ordCon
    rw [ordCon_def]
    exact _root_.AddCon.addConGen_le.mpr fun _ _ h ↦ h12 (_, _) h
  · change (⟨P.gens, r', hv'⟩ : FinPres α).ordCon ≤ P.ordCon
    rw [ordCon_def]
    exact _root_.AddCon.addConGen_le.mpr fun _ _ h ↦ h21 (_, _) h

private noncomputable def liftPairOrd (P : FinPres α) (p : FreeAddMagma α × FreeAddMagma α)
    (hp : p ∈ P.rels) :
    FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens} :=
  (P.liftToGens p.1 (fun x hx ↦ P.varSet_subset p hp x (Or.inl hx)),
    P.liftToGens p.2 (fun x hx ↦ P.varSet_subset p hp x (Or.inr hx)))

private lemma map_val_liftPairOrd (P : FinPres α) {p : FreeAddMagma α × FreeAddMagma α}
    (hp : p ∈ P.rels) :
    (_root_.FreeAddMagma.map Subtype.val (P.liftPairOrd p hp).1,
      _root_.FreeAddMagma.map Subtype.val (P.liftPairOrd p hp).2) = p := by
  simp [liftPairOrd]

private lemma liftPairOrd_mem_subtypeRels (P : FinPres α) {p : FreeAddMagma α × FreeAddMagma α}
    (hp : p ∈ P.rels) : P.liftPairOrd p hp ∈ P.subtypeRels := by
  rw [mem_subtypeRels, P.map_val_liftPairOrd hp]; exact hp

private lemma mapValProdOrd_injective (P : FinPres α) :
    Function.Injective (Prod.map (_root_.FreeAddMagma.map (Subtype.val : {x // x ∈ P.gens} → α))
      (_root_.FreeAddMagma.map (Subtype.val : {x // x ∈ P.gens} → α))) :=
  (freeAddMagma_map_injective Subtype.val_injective).prodMap
    (freeAddMagma_map_injective Subtype.val_injective)

/-- Step `(IV)` preserves the ordinary magma `P.ordMagma` up to isomorphism. -/
theorem StepIV.ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepIV P P') :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  rw [stepIV_iff] at h
  obtain ⟨p, hp, -, hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  let p₀ := P.liftPairOrd p hp
  refine nonempty_ordEquiv_same_gens P (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · by_cases hEq : q = p₀
    · refine hEq ▸ ((⟨P.gens, insert (p.2, p.1) (P.rels.erase p), hv'⟩ : FinPres α).ordCon).symm
        (_root_.AddConGen.Rel.of p₀.2 p₀.1 ?_)
      rw [mem_subtypeRels]; simp only [p₀, liftPairOrd, P.map_val_liftToGens]
      exact Finset.mem_insert_self _ _
    · rw [mem_subtypeRels] at hq
      refine _root_.AddConGen.Rel.of q.1 q.2 ?_
      rw [mem_subtypeRels]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hq⟩)
      intro he
      exact hEq (P.mapValProdOrd_injective (he.trans (P.map_val_liftPairOrd hp).symm))
  · rw [mem_subtypeRels] at hq
    rcases Finset.mem_insert.mp hq with hEq | hq
    · have hsw : q = (p₀.2, p₀.1) := P.mapValProdOrd_injective <| by
        simp only [Prod.map_apply, p₀, liftPairOrd, P.map_val_liftToGens]; exact hEq
      exact hsw ▸ (P.ordCon).symm (_root_.AddConGen.Rel.of p₀.1 p₀.2
        (P.liftPairOrd_mem_subtypeRels hp))
    · refine _root_.AddConGen.Rel.of q.1 q.2 ?_
      rw [mem_subtypeRels]; exact Finset.mem_of_mem_erase hq

/-- Step `(V)` preserves the ordinary magma `P.ordMagma` up to isomorphism. -/
theorem StepV.ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepV P P') :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  rw [stepV_iff] at h
  obtain ⟨a, ha, -, -, hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  refine nonempty_ordEquiv_same_gens P (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rw [mem_subtypeRels] at hq
    refine _root_.AddConGen.Rel.of q.1 q.2 ?_
    rw [mem_subtypeRels]; exact Finset.mem_insert_of_mem hq
  · rw [mem_subtypeRels] at hq
    rcases Finset.mem_insert.mp hq with hEq | hq
    · rw [freeAddMagma_map_injective Subtype.val_injective
        ((Prod.mk.inj hEq).1.trans (Prod.mk.inj hEq).2.symm)]
      exact P.ordCon.refl _
    · exact _root_.AddConGen.Rel.of q.1 q.2 ((mem_subtypeRels _).mpr hq)

/-- Eliminating a redundant generator `a` using a relation `a ≈ y` (`a ∉ varSet y`) preserves the
ordinary magma `P.ordMagma` up to isomorphism. -/
theorem nonempty_ordEquiv_elimGen [DecidableEq α] (P P' : FinPres α) (a : α) (ha : a ∈ P.gens)
    (y : FreeAddMagma α) (hya : a ∉ FreeAddMagma.varSet y)
    (hy : ∀ x ∈ FreeAddMagma.varSet y, x ∈ P.gens)
    (hrel : P.ordCon (_root_.FreeAddMagma.of ⟨a, ha⟩) (P.liftToGens y hy))
    (hgens : P'.gens = P.gens.erase a)
    (hrels : P'.rels = P.rels.image (FreeAddMagma.substGenProd a y)) :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  classical
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  let P'' : FinPres α := ⟨P.gens.erase a, P.rels.image (FreeAddMagma.substGenProd a y), hv'⟩
  have hy_er : ∀ x ∈ FreeAddMagma.varSet y, x ∈ P''.gens := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hya (h ▸ hx), hy x hx⟩
  let y'' : FreeAddMagma {x : α // x ∈ P''.gens} := P''.liftToGens y hy_er
  let π : FreeAddMagma {x : α // x ∈ P.gens} →ₙ+ FreeAddMagma {x : α // x ∈ P''.gens} :=
    _root_.FreeAddMagma.lift fun z ↦
      if hz : z.1 = a then y'' else _root_.FreeAddMagma.of ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩
  let ι : FreeAddMagma {x : α // x ∈ P''.gens} →ₙ+ FreeAddMagma {x : α // x ∈ P.gens} :=
    _root_.FreeAddMagma.map fun z ↦ ⟨z.1, (Finset.mem_erase.mp z.2).2⟩
  have hmap_π (w : FreeAddMagma {x : α // x ∈ P.gens}) :
      _root_.FreeAddMagma.map Subtype.val (π w) =
        FreeAddMagma.substGen a y (_root_.FreeAddMagma.map Subtype.val w) := by
    induction w with
    | ih1 z =>
      by_cases hz : z.1 = a
      · simp [π, hz, y'']
      · simp [π, hz]
    | ih2 u v ihu ihv =>
      rw [map_add, map_add, map_add, FreeAddMagma.substGen_add, ihu, ihv]
  have hmap_ι (w : FreeAddMagma {x : α // x ∈ P''.gens}) :
      _root_.FreeAddMagma.map Subtype.val (ι w) = _root_.FreeAddMagma.map Subtype.val w := by
    induction w with | ih1 _ => rfl | ih2 _ _ i1 i2 => simp only [map_add, i1, i2]
  have hπ_ι : π.comp ι = AddHom.id _ := by
    ext z
    have hne : z.1 ≠ a := (Finset.mem_erase.mp z.2).1
    change π (_root_.FreeAddMagma.of ⟨z.1, (Finset.mem_erase.mp z.2).2⟩) = _root_.FreeAddMagma.of z
    simp [π, hne]
  have hι_π (w : FreeAddMagma {x : α // x ∈ P.gens}) : P.ordCon (ι (π w)) w := by
    induction w with
    | ih1 z =>
      by_cases hz : z.1 = a
      · have hz_eq : z = ⟨a, ha⟩ := Subtype.ext hz
        have hy_eq : ι y'' = P.liftToGens y hy := freeAddMagma_map_injective Subtype.val_injective
          (by rw [hmap_ι]; simp [y''])
        change P.ordCon (ι (_root_.FreeAddMagma.lift _ (_root_.FreeAddMagma.of z))) _
        rw [_root_.FreeAddMagma.lift_of, dite_eq_left hz, hy_eq]
        exact hz_eq ▸ P.ordCon.symm hrel
      · change P.ordCon (ι (_root_.FreeAddMagma.lift _ (_root_.FreeAddMagma.of z))) _
        rw [_root_.FreeAddMagma.lift_of, dite_eq_right hz]
        exact P.ordCon.refl _
    | ih2 _ _ ihu ihv => rw [map_add, map_add]; exact P.ordCon.add ihu ihv
  let toHom : P.ordMagma →ₙ+ P''.ordMagma :=
    AddCon.liftAddHom P.ordCon (P''.ordMk.comp π) <| by
      rw [ordCon_def]
      exact _root_.AddCon.addConGen_le.mpr fun u v huv ↦ by
        rw [_root_.AddCon.ker_rel]; apply P''.ordMk_eq_of_mem
        rw [mem_subtypeRels] at huv ⊢
        change (_root_.FreeAddMagma.map Subtype.val (π u),
          _root_.FreeAddMagma.map Subtype.val (π v)) ∈ P.rels.image (FreeAddMagma.substGenProd a y)
        rw [hmap_π u, hmap_π v]
        exact Finset.mem_image.mpr ⟨(_, _), huv, by simp only [FreeAddMagma.substGenProd_mk]⟩
  let invHom : P''.ordMagma →ₙ+ P.ordMagma :=
    AddCon.liftAddHom P''.ordCon (P.ordMk.comp ι) <| by
      rw [ordCon_def]
      exact _root_.AddCon.addConGen_le.mpr fun u v huv ↦ by
        rw [_root_.AddCon.ker_rel]
        dsimp only [AddHom.comp_apply]
        rw [P.ordMk_eq_ordMk_iff]
        rw [mem_subtypeRels] at huv
        change (_, _) ∈ P.rels.image (FreeAddMagma.substGenProd a y) at huv
        obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp huv
        let p₀ := P.liftPairOrd p hp
        have hsp : FreeAddMagma.substGenProd a y p =
            (FreeAddMagma.substGen a y p.1, FreeAddMagma.substGen a y p.2) :=
          FreeAddMagma.substGenProd_mk a y p.1 p.2
        have h1 : ι u = ι (π p₀.1) := freeAddMagma_map_injective Subtype.val_injective <| by
          calc _root_.FreeAddMagma.map Subtype.val (ι u)
            _ = _root_.FreeAddMagma.map Subtype.val u := hmap_ι u
            _ = FreeAddMagma.substGen a y p.1 := (Prod.mk.inj (hsp ▸ hEq)).1.symm
            _ = _root_.FreeAddMagma.map Subtype.val (π p₀.1) := by
                rw [hmap_π p₀.1]; simp [p₀, liftPairOrd]
            _ = _root_.FreeAddMagma.map Subtype.val (ι (π p₀.1)) := (hmap_ι (π p₀.1)).symm
        have h2 : ι v = ι (π p₀.2) := freeAddMagma_map_injective Subtype.val_injective <| by
          calc _root_.FreeAddMagma.map Subtype.val (ι v)
            _ = _root_.FreeAddMagma.map Subtype.val v := hmap_ι v
            _ = FreeAddMagma.substGen a y p.2 := (Prod.mk.inj (hsp ▸ hEq)).2.symm
            _ = _root_.FreeAddMagma.map Subtype.val (π p₀.2) := by
                rw [hmap_π p₀.2]; simp [p₀, liftPairOrd]
            _ = _root_.FreeAddMagma.map Subtype.val (ι (π p₀.2)) := (hmap_ι (π p₀.2)).symm
        rw [h1, h2]
        have h12 : P.ordCon p₀.1 p₀.2 := by
          rw [ordCon_def]
          exact _root_.AddConGen.Rel.of p₀.1 p₀.2 (P.liftPairOrd_mem_subtypeRels hp)
        exact (hι_π p₀.1).trans (h12.trans (P.ordCon.symm (hι_π p₀.2)))
  have hleft : invHom.comp toHom = AddHom.id _ := P.ord_hom_ext fun z ↦ by
    change invHom (toHom (P.ordMk (_root_.FreeAddMagma.of z))) = P.ordMk (_root_.FreeAddMagma.of z)
    have h1 : toHom (P.ordMk (_root_.FreeAddMagma.of z)) =
        P''.ordMk (π (_root_.FreeAddMagma.of z)) :=
      AddCon.liftAddHom_coe P.ordCon (P''.ordMk.comp π) _ (_root_.FreeAddMagma.of z)
    have h2 : invHom (P''.ordMk (π (_root_.FreeAddMagma.of z))) =
        P.ordMk (ι (π (_root_.FreeAddMagma.of z))) :=
      AddCon.liftAddHom_coe P''.ordCon (P.ordMk.comp ι) _ (π (_root_.FreeAddMagma.of z))
    rw [h1, h2]
    exact (P.ordMk_eq_ordMk_iff).mpr (hι_π (_root_.FreeAddMagma.of z))
  have hright : toHom.comp invHom = AddHom.id _ := P''.ord_hom_ext fun z ↦ by
    change toHom (invHom (P''.ordMk (_root_.FreeAddMagma.of z))) =
      P''.ordMk (_root_.FreeAddMagma.of z)
    have h1 : invHom (P''.ordMk (_root_.FreeAddMagma.of z)) =
        P.ordMk (ι (_root_.FreeAddMagma.of z)) :=
      AddCon.liftAddHom_coe P''.ordCon (P.ordMk.comp ι) _ (_root_.FreeAddMagma.of z)
    have h2 : toHom (P.ordMk (ι (_root_.FreeAddMagma.of z))) =
        P''.ordMk (π (ι (_root_.FreeAddMagma.of z))) :=
      AddCon.liftAddHom_coe P.ordCon (P''.ordMk.comp π) _ (ι (_root_.FreeAddMagma.of z))
    rw [h1, h2]
    change P''.ordMk ((π.comp ι) (_root_.FreeAddMagma.of z)) = _
    rw [hπ_ι]; rfl
  exact ⟨addEquivOfHom toHom invHom hleft hright⟩

/-- Step `(VI)` preserves the ordinary magma `P.ordMagma` up to isomorphism. -/
theorem StepVI.ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepVI P P') :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  rw [stepVI_iff] at h
  obtain ⟨a, a', y, hne, ha, ha', hgens, hrels⟩ := h
  have ha_mem : a ∈ P.gens := P.varSet_subset _ ha a (Or.inl rfl)
  have ha'_mem : a' ∈ P.gens := P.varSet_subset _ ha' a' (Or.inl rfl)
  have ha_sub : ∀ x ∈ FreeAddMagma.varSet (.of a), x ∈ P.gens := fun x hx ↦ by
    simp only [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hx; exact hx ▸ ha_mem
  have hy_sub : ∀ x ∈ FreeAddMagma.varSet y, x ∈ P.gens :=
    fun x hx ↦ P.varSet_subset _ ha x (Or.inr hx)
  have hmem1 : (_root_.FreeAddMagma.of ⟨a', ha'_mem⟩, P.liftToGens y hy_sub) ∈ P.subtypeRels :=
    (mem_subtypeRels P).mpr (by simpa using ha')
  have hmem2 : (_root_.FreeAddMagma.of ⟨a, ha_mem⟩, P.liftToGens y hy_sub) ∈ P.subtypeRels :=
    (mem_subtypeRels P).mpr (by simpa using ha)
  have hof : P.liftToGens (.of a) ha_sub = _root_.FreeAddMagma.of ⟨a, ha_mem⟩ :=
    freeAddMagma_map_injective Subtype.val_injective (by simp)
  have hcon1 : P.ordCon (_root_.FreeAddMagma.of ⟨a', ha'_mem⟩) (P.liftToGens y hy_sub) := by
    rw [ordCon_def]; exact _root_.AddConGen.Rel.of _ _ hmem1
  have hcon2 : P.ordCon (P.liftToGens y hy_sub) (P.liftToGens (.of a) ha_sub) := by
    rw [hof, ordCon_def]
    exact (_root_.addConGen _).symm (_root_.AddConGen.Rel.of _ _ hmem2)
  exact nonempty_ordEquiv_elimGen P P' a' ha'_mem (.of a) (by simp [hne.symm]) ha_sub
    (hcon1.trans hcon2) hgens (hrels.trans (image_substGenProd_erase hne ha))

/-- Step `(VII)` preserves the ordinary magma `P.ordMagma` up to isomorphism. -/
theorem StepVII.ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepVII P P') :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  rw [stepVII_iff] at h
  obtain ⟨a, y, hya, hy, -, hgens, hrels⟩ := h
  refine nonempty_ordEquiv_elimGen P P' a (P.varSet_subset _ hy a (Or.inl rfl)) y hya
    (fun x hx ↦ P.varSet_subset _ hy x (Or.inr hx)) ?_ hgens hrels
  rw [ordCon_def]
  exact _root_.AddConGen.Rel.of _ _ ((mem_subtypeRels P).mpr (by simpa using hy))

/-- Remark 7.8: every second-phase transformation `(IV)`–`(VII)` preserves the ordinary magma
`P.ordMagma` up to isomorphism. -/
theorem Step₂.ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : Step₂ P P') :
    Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  rw [step₂_iff] at h
  rcases h with h | h | h | h
  exacts [h.ordMagma_nonempty_equiv, h.ordMagma_nonempty_equiv,
    h.ordMagma_nonempty_equiv, h.ordMagma_nonempty_equiv]

/-- Iterated `Step₂` sequences preserve `P.ordMagma` up to isomorphism. -/
theorem refTransGen_step2_ordMagma_nonempty_equiv [DecidableEq α] {P P' : FinPres α}
    (h : Relation.ReflTransGen Step₂ P P') : Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  induction h with
  | refl => exact ⟨AddEquiv.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨e₁⟩ := ih; obtain ⟨e₂⟩ := hstep.ordMagma_nonempty_equiv; exact ⟨e₁.trans e₂⟩

@[instance_reducible] private def ordFin3ConstAdd : Add (Fin 3) := ⟨fun _ _ ↦ 2⟩

/-- Remark 7.8: transformation `(I)` need not preserve the ordinary magma `P.ordMagma`. -/
theorem StepI.not_forall_ordMagma_equiv :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β),
      StepI P P' → Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  intro H
  let r₀ : FreeAddMagma (Fin 2) × FreeAddMagma (Fin 2) := (.of 0 + .of 0, .of 1 + .of 1)
  let P : FinPres (Fin 2) := ⟨Finset.univ, {r₀}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  let P' : FinPres (Fin 2) := P.mkStepI
  have hstep : StepI P P' := StepI.mk ⟨r₀, by simp [P], by
    rw [FreeAddMagma.indecSet_prod]; rintro (⟨⟨_, _⟩, -⟩ | ⟨-, ⟨_, _⟩⟩) <;> simp [r₀] at *⟩
    (mkStepI_gens P) (mkStepI_rels P)
  obtain ⟨e⟩ := H P P' hstep
  let _ : Add (Fin 3) := ordFin3ConstAdd
  let f3 : P.ordMagma →ₙ+ Fin 3 :=
    P.ordLift (fun x ↦ if x.1 = 0 then (0 : Fin 3) else 1) fun p hp ↦ by
      rw [mem_subtypeRels, Finset.mem_singleton] at hp
      have hp1 : _root_.FreeAddMagma.map Subtype.val p.1 = .of 0 + .of 0 := (Prod.mk.inj hp).1
      have hp2 : _root_.FreeAddMagma.map Subtype.val p.2 = .of 1 + .of 1 := (Prod.mk.inj hp).2
      have hL : ∀ w : FreeAddMagma {x : Fin 2 // x ∈ P.gens},
          _root_.FreeAddMagma.map Subtype.val w = .of 0 + .of 0 →
            _root_.FreeAddMagma.lift (fun x ↦ if x.1 = 0 then (0 : Fin 3) else 1) w = 2 := by
        intro w hw
        rcases w with a | ⟨u, v⟩
        · exact (FreeAddMagma.of_ne_add _ _ _ hw).elim
        · rfl
      have hR : ∀ w : FreeAddMagma {x : Fin 2 // x ∈ P.gens},
          _root_.FreeAddMagma.map Subtype.val w = .of 1 + .of 1 →
            _root_.FreeAddMagma.lift (fun x ↦ if x.1 = 0 then (0 : Fin 3) else 1) w = 2 := by
        intro w hw
        rcases w with a | ⟨u, v⟩
        · exact (FreeAddMagma.of_ne_add _ _ _ hw).elim
        · rfl
      exact (hL p.1 hp1).trans (hR p.2 hp2).symm
  let flen : P.ordMagma →ₙ+ ℕ+ :=
    P.ordLift (fun _ ↦ (1 : ℕ+)) fun p hp ↦ by
      rw [mem_subtypeRels, Finset.mem_singleton] at hp
      have hmap : ∀ w : FreeAddMagma {x : Fin 2 // x ∈ P.gens},
          _root_.FreeAddMagma.lift (fun _ ↦ (1 : ℕ+)) w =
            FreeAddMagma.pnatLength (_root_.FreeAddMagma.map Subtype.val w) := by
        intro w; induction w with
        | ih1 _ => rfl
        | ih2 u v ihu ihv => simp only [map_add, ihu, ihv]
      rw [hmap p.1, hmap p.2, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2]; rfl
  have hind : ∀ i : Fin 2, P.ordOf ⟨i, Finset.mem_univ i⟩ ∈ AddMagma.indecSet P.ordMagma := by
    intro i ⟨a, b, hab⟩
    have h1 := congrArg flen hab
    rw [map_add] at h1
    have ha := (one_le : (1 : ℕ+) ≤ flen a)
    have hl : flen (P.ordOf ⟨i, Finset.mem_univ i⟩) = 1 := rfl
    rw [hl] at h1
    exact ((ha.trans_lt (PNat.lt_add_right _ _)).ne h1).elim
  have hne01 : P.ordOf ⟨0, Finset.mem_univ 0⟩ ≠ P.ordOf ⟨1, Finset.mem_univ 1⟩ := fun hEq ↦ by
    have hval := congrArg f3 hEq
    change (0 : Fin 3) = (1 : Fin 3) at hval
    exact absurd hval (by decide)
  have hsub : Subsingleton (AddMagma.indecSet P'.ordMagma) := by
    let p0 : {x : Fin 2 // x ∈ P'.gens} := ⟨(0 : Fin 2), (mkStepI_gens P).symm ▸ Finset.mem_univ 0⟩
    let p1 : {x : Fin 2 // x ∈ P'.gens} := ⟨(1 : Fin 2), (mkStepI_gens P).symm ▸ Finset.mem_univ 1⟩
    have hrel01 : P'.ordOf p0 = P'.ordOf p1 := P'.ordMk_eq_of_mem <| by
      rw [mem_subtypeRels]
      change (_root_.FreeAddMagma.of (0 : Fin 2), _root_.FreeAddMagma.of (1 : Fin 2)) ∈ P'.rels
      rw [mkStepI_rels]; simp [P, r₀]
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have huniq : ∀ q ∈ AddMagma.indecSet P'.ordMagma, q = P'.ordOf p0 := fun q hq ↦ by
      obtain ⟨w, rfl⟩ := P'.ordMk_surjective q
      rcases w with ⟨a, ha⟩ | ⟨u, v⟩
      · fin_cases a
        · rfl
        · exact hrel01.symm
      · exact (AddMagma.not_isIndecomposable_add (P'.ordMk u) (P'.ordMk v) hq).elim
    exact (huniq x.1 x.2).trans (huniq y.1 y.2).symm
  have he0 := congrArg Subtype.val
    (Subsingleton.elim (α := AddMagma.indecSet P'.ordMagma)
      ⟨e (P.ordOf ⟨0, Finset.mem_univ 0⟩),
        (AddEquiv.isIndecomposable_iff e).mpr (hind 0)⟩
      ⟨e (P.ordOf ⟨1, Finset.mem_univ 1⟩),
        (AddEquiv.isIndecomposable_iff e).mpr (hind 1)⟩)
  exact hne01 (e.injective he0)

@[instance_reducible] private def ordBoolTrueAdd : Add Bool := ⟨fun _ _ ↦ true⟩

/-- Remark 7.8: transformation `(II)` need not preserve the ordinary magma `P.ordMagma`. -/
theorem StepII.not_forall_ordMagma_equiv :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β),
      StepII P P' → Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  intro H
  let y : FreeAddMagma (Fin 2) := .of 0 + .of 0
  let y' : FreeAddMagma (Fin 2) := .of 1 + .of 1
  let P : FinPres (Fin 2) :=
    ⟨Finset.univ, {(.of 0, y), (.of 0, y')}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  let P' : FinPres (Fin 2) := P.mkStepII 0 y y' (by simp [P]) (by simp [P])
  have hy_ne : y ≠ y' := fun h ↦ by
    have h0 := (FreeAddMagma.add_eq_add_iff.mp h).1
    exact absurd (FreeAddMagma.of_injective h0) (by decide)
  have hstep : StepII P P' := StepII.mk 0 (Finset.mem_univ 0) y y'
    (by simp [y, FreeAddMagma.length]) (by simp [y', FreeAddMagma.length]) hy_ne
    (by simp [P]) (by simp [P]) (mkStepII_gens P _ _ _ _ _) (mkStepII_rels P _ _ _ _ _)
  obtain ⟨e⟩ := H P P' hstep
  have hfull' : AddMagma.IsFull P'.ordMagma := by
    let p0 : {x : Fin 2 // x ∈ P'.gens} :=
      ⟨(0 : Fin 2), (mkStepII_gens P _ _ _ _ _).symm ▸ Finset.mem_univ 0⟩
    let p1 : {x : Fin 2 // x ∈ P'.gens} :=
      ⟨(1 : Fin 2), (mkStepII_gens P _ _ _ _ _).symm ▸ Finset.mem_univ 1⟩
    have h0 : P'.ordOf p0 = P'.ordOf p0 + P'.ordOf p0 := by
      rw [ordOf_def, ← map_add]
      refine P'.ordMk_eq_of_mem ?_
      rw [mem_subtypeRels, mkStepII_rels]
      change (_root_.FreeAddMagma.of (0 : Fin 2), y) ∈ _
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hy_ne (Prod.mk.inj h).2, Finset.mem_insert_self _ _⟩)
    have h01 : P'.ordOf p0 = P'.ordOf p1 := by
      simp only [ordOf_def]
      refine P'.ordMk_eq_of_mem ?_
      rw [mem_subtypeRels, mkStepII_rels]
      refine Finset.mem_union_right _ (FreeAddMagma.mem_pairSupportFinset.mpr ?_)
      change (_root_.FreeAddMagma.of (0 : Fin 2), _root_.FreeAddMagma.of (1 : Fin 2)) ∈
        FreeAddMagma.pairSupport (y, y')
      simp [y, y', FreeAddMagma.pairSupport_add_add]
    refine (AddMagma.isFull_def P'.ordMagma).mpr fun q ↦ ?_
    obtain ⟨w, rfl⟩ := P'.ordMk_surjective q
    rcases w with ⟨a, ha⟩ | ⟨u, v⟩
    · fin_cases a
      · exact ⟨P'.ordOf p0, P'.ordOf p0, h0⟩
      · exact ⟨P'.ordOf p0, P'.ordOf p0, h01.symm.trans h0⟩
    · exact ⟨P'.ordMk u, P'.ordMk v, rfl⟩
  have hfull : AddMagma.IsFull P.ordMagma := (AddEquiv.isFull_iff e).mpr hfull'
  let _ : Add Bool := ordBoolTrueAdd
  let f2 : P.ordMagma →ₙ+ Bool :=
    P.ordLift (fun x ↦ if x.1 = 0 then true else false) fun p hp ↦ by
      rw [mem_subtypeRels, Finset.mem_insert, Finset.mem_singleton] at hp
      have lift_eq_true_of_add : ∀ w : FreeAddMagma {x : Fin 2 // x ∈ P.gens},
          (∃ u v, _root_.FreeAddMagma.map Subtype.val w = u + v) →
            _root_.FreeAddMagma.lift (fun x ↦ if x.1 = 0 then true else false) w = true := by
        rintro w ⟨u, v, hw⟩
        rcases w with a | ⟨w₁, w₂⟩
        · exact (FreeAddMagma.of_ne_add _ _ _ hw).elim
        · rfl
      rcases hp with hp | hp
      · have h1 : _root_.FreeAddMagma.map Subtype.val p.1 = .of 0 := (Prod.mk.inj hp).1
        have h2 : _root_.FreeAddMagma.map Subtype.val p.2 = y := (Prod.mk.inj hp).2
        rcases p with ⟨a | ⟨_, _⟩, p₂⟩
        · have ha0 : a.1 = 0 := FreeAddMagma.of_injective h1
          rw [_root_.FreeAddMagma.lift_of, ite_eq_left ha0]
          exact (lift_eq_true_of_add p₂ ⟨.of 0, .of 0, h2⟩).symm
        · exact (FreeAddMagma.add_ne_of _ _ _ h1).elim
      · have h1 : _root_.FreeAddMagma.map Subtype.val p.1 = .of 0 := (Prod.mk.inj hp).1
        have h2 : _root_.FreeAddMagma.map Subtype.val p.2 = y' := (Prod.mk.inj hp).2
        rcases p with ⟨a | ⟨_, _⟩, p₂⟩
        · have ha0 : a.1 = 0 := FreeAddMagma.of_injective h1
          rw [_root_.FreeAddMagma.lift_of, ite_eq_left ha0]
          exact (lift_eq_true_of_add p₂ ⟨.of 1, .of 1, h2⟩).symm
        · exact (FreeAddMagma.add_ne_of _ _ _ h1).elim
  obtain ⟨u, v, huv⟩ := hfull.isDecomposable (P.ordOf ⟨1, Finset.mem_univ 1⟩)
  have hfalse : f2 (P.ordOf ⟨1, Finset.mem_univ 1⟩) = true := by
    rw [huv, map_add]; rfl
  exact absurd hfalse (by simp only [f2, ordLift_ordOf]; decide)

/-- Remark 7.8: transformation `(III)` need not preserve the ordinary magma `P.ordMagma`. -/
theorem StepIII.not_forall_ordMagma_equiv :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β),
      StepIII P P' → Nonempty (P.ordMagma ≃+ P'.ordMagma) := by
  intro H
  let x : FreeAddMagma (Fin 2) := .of 0 + .of 0
  let x' : FreeAddMagma (Fin 2) := .of 1 + .of 1
  let P : FinPres (Fin 2) :=
    ⟨Finset.univ, {(x, .of 0), (x', .of 0)}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  let P' : FinPres (Fin 2) := P.mkStepIII 0 x x' (by simp [P]) (by simp [P])
  have hx_ne : x ≠ x' := fun h ↦ by
    have h0 := (FreeAddMagma.add_eq_add_iff.mp h).1
    exact absurd (FreeAddMagma.of_injective h0) (by decide)
  have hstep : StepIII P P' := StepIII.mk 0 (Finset.mem_univ 0) x x'
    (by simp [x, FreeAddMagma.length]) (by simp [x', FreeAddMagma.length]) hx_ne
    (by simp [P]) (by simp [P]) (mkStepIII_gens P _ _ _ _ _) (mkStepIII_rels P _ _ _ _ _)
  obtain ⟨e⟩ := H P P' hstep
  have hfull' : AddMagma.IsFull P'.ordMagma := by
    let p0 : {x : Fin 2 // x ∈ P'.gens} :=
      ⟨(0 : Fin 2), (mkStepIII_gens P _ _ _ _ _).symm ▸ Finset.mem_univ 0⟩
    let p1 : {x : Fin 2 // x ∈ P'.gens} :=
      ⟨(1 : Fin 2), (mkStepIII_gens P _ _ _ _ _).symm ▸ Finset.mem_univ 1⟩
    have h0 : P'.ordOf p0 = P'.ordOf p0 + P'.ordOf p0 := by
      rw [ordOf_def, ← map_add]
      refine (P'.ordMk_eq_of_mem ?_).symm
      rw [mem_subtypeRels, mkStepIII_rels]
      change (x, _root_.FreeAddMagma.of (0 : Fin 2)) ∈ _
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hx_ne (Prod.mk.inj h).1, Finset.mem_insert_self _ _⟩)
    have h01 : P'.ordOf p0 = P'.ordOf p1 := by
      simp only [ordOf_def]
      refine P'.ordMk_eq_of_mem ?_
      rw [mem_subtypeRels, mkStepIII_rels]
      refine Finset.mem_union_right _ (FreeAddMagma.mem_pairSupportFinset.mpr ?_)
      change (_root_.FreeAddMagma.of (0 : Fin 2), _root_.FreeAddMagma.of (1 : Fin 2)) ∈
        FreeAddMagma.pairSupport (x, x')
      simp [x, x', FreeAddMagma.pairSupport_add_add]
    refine (AddMagma.isFull_def P'.ordMagma).mpr fun q ↦ ?_
    obtain ⟨w, rfl⟩ := P'.ordMk_surjective q
    rcases w with ⟨b, hb⟩ | ⟨u, v⟩
    · fin_cases b
      · exact ⟨P'.ordOf p0, P'.ordOf p0, h0⟩
      · exact ⟨P'.ordOf p0, P'.ordOf p0, h01.symm.trans h0⟩
    · exact ⟨P'.ordMk u, P'.ordMk v, rfl⟩
  have hfull : AddMagma.IsFull P.ordMagma := (AddEquiv.isFull_iff e).mpr hfull'
  let _ : Add Bool := ordBoolTrueAdd
  let f2 : P.ordMagma →ₙ+ Bool :=
    P.ordLift (fun a ↦ if a.1 = 0 then true else false) fun p hp ↦ by
      rw [mem_subtypeRels, Finset.mem_insert, Finset.mem_singleton] at hp
      have lift_eq_true_of_add : ∀ w : FreeAddMagma {x : Fin 2 // x ∈ P.gens},
          (∃ u v, _root_.FreeAddMagma.map Subtype.val w = u + v) →
            _root_.FreeAddMagma.lift (fun a ↦ if a.1 = 0 then true else false) w = true := by
        rintro w ⟨u, v, hw⟩
        rcases w with a | ⟨w₁, w₂⟩
        · exact (FreeAddMagma.of_ne_add _ _ _ hw).elim
        · rfl
      rcases hp with hp | hp
      · have h1 : _root_.FreeAddMagma.map Subtype.val p.1 = x := (Prod.mk.inj hp).1
        have h2 : _root_.FreeAddMagma.map Subtype.val p.2 = .of 0 := (Prod.mk.inj hp).2
        rcases p with ⟨p₁, b | ⟨_, _⟩⟩
        · have hb0 : b.1 = 0 := FreeAddMagma.of_injective h2
          rw [_root_.FreeAddMagma.lift_of, ite_eq_left hb0]
          exact lift_eq_true_of_add p₁ ⟨.of 0, .of 0, h1⟩
        · exact (FreeAddMagma.add_ne_of _ _ _ h2).elim
      · have h1 : _root_.FreeAddMagma.map Subtype.val p.1 = x' := (Prod.mk.inj hp).1
        have h2 : _root_.FreeAddMagma.map Subtype.val p.2 = .of 0 := (Prod.mk.inj hp).2
        rcases p with ⟨p₁, b | ⟨_, _⟩⟩
        · have hb0 : b.1 = 0 := FreeAddMagma.of_injective h2
          rw [_root_.FreeAddMagma.lift_of, ite_eq_left hb0]
          exact lift_eq_true_of_add p₁ ⟨.of 1, .of 1, h1⟩
        · exact (FreeAddMagma.add_ne_of _ _ _ h2).elim
  obtain ⟨u, v, huv⟩ := hfull.isDecomposable (P.ordOf ⟨1, Finset.mem_univ 1⟩)
  have hfalse : f2 (P.ordOf ⟨1, Finset.mem_univ 1⟩) = true := by
    rw [huv, map_add]; rfl
  exact absurd hfalse (by simp only [f2, ordLift_ordOf]; decide)

end OrdinaryMagma
end FinPres

/-! ### 2. Characterization of Finitely Presented Equidecomposable Magmas (Theorem 8.2) -/

namespace AddMagma

/-- Every $\mathbb{E}$-magma is equidecomposable. -/
theorem EMagma.isEquidec {A : Type u} (φ : A → FreeAddMagma A) :
    IsEquidecAddMagma (EMagma φ) := inferInstance

/-- Every $\mathbb{E}$-magma on a finite generator type `B` is finitely presented. -/
theorem EMagma.isFinitelyPresentedEquidec {B : Type u} [Finite B] (φ : B → FreeAddMagma B) :
    IsFinitelyPresentedEquidec (EMagma φ) :=
  ⟨B, inferInstance, Set.range fun b : B ↦ (_root_.FreeAddMagma.of b, φ b),
    Set.finite_range _, ⟨AddEquiv.refl _⟩⟩

section Theorem82
variable {α : Type u}

private lemma nonempty_equiv_erase_diag [DecidableEq α] (P : FinPres α)
    (p : FreeAddMagma α × FreeAddMagma α) (hdiag : p.1 = p.2) :
    Nonempty (P.magma ≃+ (⟨P.gens, P.rels.erase p, fun q hq ↦
      P.varSet_subset q (Finset.mem_of_mem_erase hq)⟩ : FinPres α).magma) := by
  refine FinPres.nonempty_equiv_same_gens P (fun q hq ↦ ?_) fun q hq ↦ by
    rw [FinPres.mem_subtypeRels] at hq
    exact mem_closedAddConGen_of_mem ((FinPres.mem_subtypeRels _).mpr (Finset.mem_of_mem_erase hq))
  rw [FinPres.mem_subtypeRels] at hq
  by_cases hp : (_root_.FreeAddMagma.map Subtype.val q.1,
      _root_.FreeAddMagma.map Subtype.val q.2) = p
  · rw [freeAddMagma_map_injective Subtype.val_injective
      ((Prod.mk.inj hp).1.trans (hdiag ▸ (Prod.mk.inj hp).2.symm))]
    exact (closedAddConGen _).refl _
  · exact mem_closedAddConGen_of_mem
      ((FinPres.mem_subtypeRels _).mpr (Finset.mem_erase.mpr ⟨hp, hq⟩))

private lemma one_lt_length_of_var_ne {β : Type*} {a : β} {y : FreeAddMagma β}
    (hvar : a ∈ FreeAddMagma.varSet y) (hne : _root_.FreeAddMagma.of a ≠ y) : 1 < y.length := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt y.length_pos) with h | h
  · obtain ⟨b, hb⟩ := FreeAddMagma.length_eq_one_iff.mp h.symm
    have hab : a ∈ FreeAddMagma.varSet (_root_.FreeAddMagma.of b) := hb ▸ hvar
    simp only [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hab
    exact absurd (hab ▸ hb.symm) hne
  · exact h

private lemma finPres_normal_to_eform (P : FinPres α)
    (h1 : ∀ p ∈ P.rels, p.1.length = 1) (h2 : ∀ a ∈ P.gens, ∃ y, (.of a, y) ∈ P.rels)
    (h3 : ∀ a y₁ y₂, (.of a, y₁) ∈ P.rels → (.of a, y₂) ∈ P.rels → y₁ = y₂)
    (h4 : ∀ a a' y, (.of a, y) ∈ P.rels → (.of a', y) ∈ P.rels → a = a')
    (h5 : ∀ a y, (.of a, y) ∈ P.rels → a ∈ FreeAddMagma.varSet y) :
    ∃ φ : {x : α // x ∈ P.gens} → FreeAddMagma {x : α // x ∈ P.gens},
      FreeAddMagma.IsEForm φ ∧ Nonempty (P.magma ≃+ EMagma φ) := by
  classical
  let yOf : {x : α // x ∈ P.gens} → FreeAddMagma α := fun b ↦ Classical.choose (h2 b.1 b.2)
  have hyOf (b) : (_root_.FreeAddMagma.of b.1, yOf b) ∈ P.rels :=
    Classical.choose_spec (h2 b.1 b.2)
  let φ : {x : α // x ∈ P.gens} → FreeAddMagma {x : α // x ∈ P.gens} :=
    fun b ↦ P.liftToGens (yOf b) (fun x hx ↦ P.varSet_subset _ (hyOf b) x (Or.inr hx))
  have hmap (b) : _root_.FreeAddMagma.map Subtype.val (φ b) = yOf b := P.map_val_liftToGens _ _
  refine ⟨φ, (FreeAddMagma.isEForm_def φ).mpr ⟨fun b₁ b₂ hEq ↦ Subtype.ext ?_, fun b ↦ ?_⟩, ?_⟩
  · have hyeq : yOf b₁ = yOf b₂ := by
      simpa [hmap] using congrArg (_root_.FreeAddMagma.map Subtype.val) hEq
    exact h4 b₁.1 b₂.1 (yOf b₁) (hyOf b₁) (hyeq ▸ hyOf b₂)
  · have hvar : b.1 ∈ FreeAddMagma.varSet (_root_.FreeAddMagma.map Subtype.val (φ b)) :=
      (hmap b).symm ▸ h5 b.1 (yOf b) (hyOf b)
    rw [FreeAddMagma.varSet_map] at hvar; obtain ⟨c, hc, hcb⟩ := hvar; exact (Subtype.ext hcb) ▸ hc
  · have hrel_eq : P.subtypeRels = Set.range fun b ↦ (_root_.FreeAddMagma.of b, φ b) := by
      ext ⟨q₁, q₂⟩; rw [FinPres.mem_subtypeRels, Set.mem_range]; constructor
      · intro hq; obtain ⟨a, ha⟩ := FreeAddMagma.length_eq_one_iff.mp (h1 _ hq)
        have ha_mem : a ∈ P.gens := P.varSet_subset _ hq a (Or.inl (by rw [ha]; rfl))
        exact ⟨⟨a, ha_mem⟩, Prod.ext
          (freeAddMagma_map_injective Subtype.val_injective (by simpa using ha)).symm
          (freeAddMagma_map_injective Subtype.val_injective
            ((h3 a _ _ (ha ▸ hq) (hyOf ⟨a, ha_mem⟩)).trans (hmap _).symm)).symm⟩
      · rintro ⟨b, hEq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simpa [hmap] using hyOf b
    exact ⟨P.magmaEquiv.trans (_root_.AddCon.congr (AddEquiv.refl _) (by rw [hrel_eq]; rfl))⟩

private lemma finPres_fillUncovered (P : FinPres α)
    (h0 : ∀ p ∈ P.rels, p.1 ≠ p.2) (h1 : ∀ p ∈ P.rels, p.1.length = 1)
    (h3 : ∀ a y₁ y₂, (.of a, y₁) ∈ P.rels → (.of a, y₂) ∈ P.rels → y₁ = y₂)
    (h4 : ∀ a a' y, (.of a, y) ∈ P.rels → (.of a', y) ∈ P.rels → a = a')
    (h5 : ∀ a y, (.of a, y) ∈ P.rels → a ∈ FreeAddMagma.varSet y) :
    ∃ φ : {x : α // x ∈ P.gens} → FreeAddMagma {x : α // x ∈ P.gens},
      FreeAddMagma.IsEForm φ ∧ Nonempty (P.magma ≃+ EMagma φ) := by
  classical
  let diag := (P.gens.filter fun a ↦ _root_.FreeAddMagma.of a ∉ P.rels.image Prod.fst).image
    fun a ↦ (_root_.FreeAddMagma.of a, _root_.FreeAddMagma.of a)
  let P' : FinPres α := ⟨P.gens, P.rels ∪ diag, fun q hq x hx ↦
    (Finset.mem_union.mp hq).elim (fun h ↦ P.varSet_subset q h x hx) fun h ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      simp only [FreeAddMagma.varSet_of, Set.union_self, Set.mem_singleton_iff] at hx
      exact hx ▸ (Finset.mem_filter.mp ha).1⟩
  have hdiag : ∀ {a y}, (_root_.FreeAddMagma.of a, y) ∈ diag →
      y = .of a ∧ ∀ z, (.of a, z) ∉ P.rels := fun {a y} h ↦ by
    obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h
    obtain rfl := FreeAddMagma.of_injective (Prod.mk.inj hEq).1
    exact ⟨(Prod.mk.inj hEq).2.symm, fun z hz ↦
      (Finset.mem_filter.mp hc).2 (Finset.mem_image.mpr ⟨(.of c, z), hz, rfl⟩)⟩
  have heqv : Nonempty (P.magma ≃+ P'.magma) := FinPres.nonempty_equiv_same_gens P
    (fun q hq ↦ by
      rw [FinPres.mem_subtypeRels] at hq
      exact mem_closedAddConGen_of_mem
        ((FinPres.mem_subtypeRels _).mpr (Finset.mem_union_left _ hq)))
    (fun q hq ↦ by
      rw [FinPres.mem_subtypeRels] at hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact mem_closedAddConGen_of_mem ((FinPres.mem_subtypeRels _).mpr hq)
      · obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp hq
        rw [freeAddMagma_map_injective Subtype.val_injective
          ((Prod.mk.inj hEq).1.symm.trans (Prod.mk.inj hEq).2)]
        exact (closedAddConGen _).refl _)
  obtain ⟨φ, hE, ⟨e⟩⟩ := finPres_normal_to_eform P'
    (fun p hp ↦ (Finset.mem_union.mp hp).elim (h1 p)
      fun h ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h; rfl)
    (fun a ha ↦ by
      by_cases hcov : _root_.FreeAddMagma.of a ∈ P.rels.image Prod.fst
      · obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hcov
        exact ⟨p.2, Finset.mem_union_left _ (hp1 ▸ hp)⟩
      · exact ⟨.of a, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hcov⟩, rfl⟩)⟩)
    (fun a y₁ y₂ hy₁ hy₂ ↦ by
      rcases Finset.mem_union.mp hy₁ with hy₁ | hy₁ <;>
        rcases Finset.mem_union.mp hy₂ with hy₂ | hy₂
      exacts [h3 a y₁ y₂ hy₁ hy₂, absurd hy₁ ((hdiag hy₂).2 y₁),
        absurd hy₂ ((hdiag hy₁).2 y₂), (hdiag hy₁).1.trans (hdiag hy₂).1.symm])
    (fun a a' y hy₁ hy₂ ↦ by
      rcases Finset.mem_union.mp hy₁ with hy₁ | hy₁ <;>
        rcases Finset.mem_union.mp hy₂ with hy₂ | hy₂
      · exact h4 a a' y hy₁ hy₂
      · have := one_lt_length_of_var_ne (h5 a y hy₁) (h0 _ hy₁)
        rw [(hdiag hy₂).1] at this; simp [FreeAddMagma.length] at this
      · have := one_lt_length_of_var_ne (h5 a' y hy₂) (h0 _ hy₂)
        rw [(hdiag hy₁).1] at this; simp [FreeAddMagma.length] at this
      · exact FreeAddMagma.of_injective ((hdiag hy₁).1.symm.trans (hdiag hy₂).1))
    (fun a y hy ↦ (Finset.mem_union.mp hy).elim (h5 a y) fun h ↦ by rw [(hdiag h).1]; rfl)
  exact ⟨φ, hE, ⟨heqv.some.trans e⟩⟩

private lemma measure82_lt_of_weight_lt {M : ℕ} {R R' : FinPres α}
    (hW : FinPres.weight₁ M R' < FinPres.weight₁ M R) :
    FinPres.weight₁ M R' * (FinPres.weight₁ M R' + 1) +
        (R'.rels.filter fun p ↦ 1 < p.1.length).card <
      FinPres.weight₁ M R * (FinPres.weight₁ M R + 1) +
        (R.rels.filter fun p ↦ 1 < p.1.length).card := by
  classical
  have hk_le : (R'.rels.filter fun p ↦ 1 < p.1.length).card ≤ FinPres.weight₁ M R' :=
    (Finset.card_filter_le _ _).trans <| by
      rw [FinPres.weight₁_def, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun p _ ↦
        Nat.one_le_pow (FreeAddMagma.pairMaxLength p) (M + 2) (by omega)
  have hmul : FinPres.weight₁ M R' * (FinPres.weight₁ M R' + 1) + FinPres.weight₁ M R' <
      (FinPres.weight₁ M R' + 1) * (FinPres.weight₁ M R' + 2) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hmono : (FinPres.weight₁ M R' + 1) * (FinPres.weight₁ M R' + 2) ≤
      FinPres.weight₁ M R * (FinPres.weight₁ M R + 1) := Nat.mul_le_mul hW (Nat.succ_le_succ hW)
  omega

private lemma finPres_exists_isEForm (P : FinPres α) :
    ∃ (B : Type u) (_ : Finite B) (φ : B → FreeAddMagma B),
      FreeAddMagma.IsEForm φ ∧ Nonempty (P.magma ≃+ EMagma φ) := by
  classical
  have hmain : ∀ n : ℕ, ∀ Q : FinPres α, Q.gens.card = n →
      ∃ (B : Type u) (_ : Finite B) (φ : B → FreeAddMagma B),
        FreeAddMagma.IsEForm φ ∧ Nonempty (Q.magma ≃+ EMagma φ) := by
    intro n; refine Nat.strong_induction_on n fun n ihn Q₀ hQn ↦ ?_
    let M := Q₀.alpha
    let m82 (R : FinPres α) : ℕ := FinPres.weight₁ M R * (FinPres.weight₁ M R + 1) +
      (R.rels.filter fun p ↦ 1 < p.1.length).card
    have hinner : ∀ w : ℕ, ∀ R : FinPres α, R.gens.card = n → R.alpha ≤ M → m82 R = w →
        ∃ (B : Type u) (_ : Finite B) (φ : B → FreeAddMagma B),
          FreeAddMagma.IsEForm φ ∧ Nonempty (R.magma ≃+ EMagma φ) := by
      intro w; refine Nat.strong_induction_on w fun w ihw R hRn hRM hRw ↦ ?_
      have goW (R' : FinPres α) (he : Nonempty (R.magma ≃+ R'.magma)) (hRn' : R'.gens.card = n)
          (hRa : R'.alpha ≤ M) (hW : FinPres.weight₁ M R' < FinPres.weight₁ M R) :
          ∃ (B : Type u) (_ : Finite B) (φ : B → FreeAddMagma B),
            FreeAddMagma.IsEForm φ ∧ Nonempty (R.magma ≃+ EMagma φ) :=
        let ⟨B, hB, φ, hE, ⟨e'⟩⟩ := ihw _ (hRw ▸ measure82_lt_of_weight_lt hW) R' hRn' hRa rfl
        ⟨B, hB, φ, hE, ⟨he.some.trans e'⟩⟩
      by_cases h0 : ∀ p ∈ R.rels, p.1 ≠ p.2
      · by_cases hI : ∀ p ∈ R.rels, p ∈ indecSet (FreeAddMagma α × FreeAddMagma α)
        · by_cases h1 : ∀ p ∈ R.rels, p.1.length = 1
          · by_cases h5 : ∀ a y, (.of a, y) ∈ R.rels → a ∈ FreeAddMagma.varSet y
            · by_cases h3 : ∀ a y₁ y₂,
                  (.of a, y₁) ∈ R.rels → (.of a, y₂) ∈ R.rels → y₁ = y₂
              · by_cases h4 : ∀ a a' y,
                    (.of a, y) ∈ R.rels → (.of a', y) ∈ R.rels → a = a'
                · obtain ⟨φ, hE, ⟨e⟩⟩ := finPres_fillUncovered R h0 h1 h3 h4 h5
                  exact ⟨{x : α // x ∈ R.gens}, R.gens.finite_toSet.to_subtype, φ, hE, ⟨e⟩⟩
                · push Not at h4; obtain ⟨a, a', y, h₁, h₂, hne⟩ := h4
                  have ha' : a' ∈ R.gens := R.varSet_subset _ h₂ a' (Or.inl rfl)
                  let R' := FinPres.mkElimGen R a' (.of a) (by simp [hne.symm]) (fun x hx ↦ by
                    simp only [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hx
                    exact hx ▸ R.varSet_subset _ h₁ a (Or.inl rfl))
                  obtain ⟨e⟩ := FinPres.StepVI.nonempty_equiv (FinPres.StepVI.mk a a' y hne h₁ h₂
                    (FinPres.mkElimGen_gens R _ _ _ _)
                    ((FinPres.mkElimGen_rels R _ _ _ _).trans
                      (FinPres.image_substGenProd_erase hne h₁).symm))
                  obtain ⟨B, hB, φ, hE, ⟨e'⟩⟩ := ihn R'.gens.card
                    (by rw [FinPres.mkElimGen_gens, ← hRn]; exact Finset.card_erase_lt_of_mem ha')
                    R' rfl
                  exact ⟨B, hB, φ, hE, ⟨e.trans e'⟩⟩
              · push Not at h3; obtain ⟨a, y₁, y₂, hy₁, hy₂, hne⟩ := h3
                have goII {y y'} (hy : (.of a, y) ∈ R.rels) (hy' : (.of a, y') ∈ R.rels)
                    (hne' : y ≠ y') (hle : y.length ≤ y'.length) :=
                  let hyl := one_lt_length_of_var_ne (h5 a y hy) (h0 _ hy)
                  let hy'l := one_lt_length_of_var_ne (h5 a y' hy') (h0 _ hy')
                  let ⟨hRa, hRw'⟩ := FinPres.mkStepII_decreases hRM hy hy' hyl hy'l hle
                  goW (FinPres.mkStepII R a y y' hy hy') (FinPres.StepII.nonempty_equiv
                    (FinPres.StepII.mk a (R.varSet_subset _ hy a (Or.inl rfl)) y y' hyl hy'l hne'
                      hy hy' (FinPres.mkStepII_gens R _ _ _ _ _)
                      (FinPres.mkStepII_rels R _ _ _ _ _)))
                    (by rw [FinPres.mkStepII_gens, hRn]) hRa hRw'
                exact (le_total y₁.length y₂.length).elim
                  (goII hy₁ hy₂ hne) (goII hy₂ hy₁ (Ne.symm hne))
            · push Not at h5; obtain ⟨a, y, hy, hnotin⟩ := h5
              have ha : a ∈ R.gens := R.varSet_subset _ hy a (Or.inl rfl)
              let R' := FinPres.mkElimGen R a y hnotin
                (fun x hx ↦ R.varSet_subset _ hy x (Or.inr hx))
              have hmem : (_root_.FreeAddMagma.of ⟨a, ha⟩, R.liftToGens y
                  (fun x hx ↦ R.varSet_subset _ hy x (Or.inr hx))) ∈ R.subtypeRels := by
                rw [FinPres.mem_subtypeRels, _root_.FreeAddMagma.map_of, R.map_val_liftToGens]
                exact hy
              obtain ⟨e⟩ := FinPres.nonempty_equiv_elimGen R R' a ha y hnotin
                (fun x hx ↦ R.varSet_subset _ hy x (Or.inr hx))
                (mem_closedAddConGen_of_mem hmem)
                (FinPres.mkElimGen_gens R _ _ _ _) (FinPres.mkElimGen_rels R _ _ _ _)
              obtain ⟨B, hB, φ, hE, ⟨e'⟩⟩ := ihn R'.gens.card
                (by rw [FinPres.mkElimGen_gens, ← hRn]; exact Finset.card_erase_lt_of_mem ha)
                R' rfl
              exact ⟨B, hB, φ, hE, ⟨e.trans e'⟩⟩
          · push Not at h1; obtain ⟨p, hp, hne1⟩ := h1
            have hlt : 1 < p.1.length := by have := p.1.length_pos; omega
            have hp2 : p.2.length = 1 := by
              have hm := hI p hp; rw [FreeAddMagma.indecSet_prod] at hm
              rcases hm with ⟨⟨_, ha⟩, -⟩ | ⟨-, ⟨_, hb⟩⟩
              · have := congrArg FreeAddMagma.length ha; simp [FreeAddMagma.length] at this; omega
              · simp [← hb, FreeAddMagma.length]
            let R' := FinPres.mkStepIV R p hp
            have hRn' : R'.gens.card = n := by rw [FinPres.mkStepIV_gens, hRn]
            have heq := FinPres.StepIV.nonempty_equiv
              (FinPres.StepIV.mk p hp hlt (FinPres.mkStepIV_gens R p hp)
                (FinPres.mkStepIV_rels R p hp))
            have hsw : FreeAddMagma.pairMaxLength (p.2, p.1) = FreeAddMagma.pairMaxLength p := by
              simp [FreeAddMagma.pairMaxLength_def, max_comm]
            have hRa : R'.alpha ≤ M := by
              rw [FinPres.alpha_def, FinPres.mkStepIV_rels]
              rw [FinPres.alpha_def] at hRM
              exact Finset.sup_le fun q hq ↦ (Finset.mem_insert.mp hq).elim
                (fun h ↦ h ▸ hsw ▸ (Finset.le_sup (f := FreeAddMagma.pairMaxLength) hp).trans hRM)
                fun h ↦ (Finset.le_sup (f := FreeAddMagma.pairMaxLength)
                  (Finset.mem_of_mem_erase h)).trans hRM
            by_cases hmem : (p.2, p.1) ∈ R.rels
            · have hne : (p.2, p.1) ≠ p := fun h ↦ by
                have hlen := congrArg (fun q : FreeAddMagma α × FreeAddMagma α ↦ q.1.length) h
                dsimp only at hlen; omega
              refine goW R' heq hRn' hRa ?_
              rw [FinPres.weight₁_def, FinPres.weight₁_def, show R'.rels = R.rels.erase p from
                (FinPres.mkStepIV_rels R p hp).trans
                  (Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hne, hmem⟩)),
                ← Finset.add_sum_erase _ _ hp]
              exact Nat.lt_add_of_pos_left (Nat.pow_pos (by omega))
            · have hW : FinPres.weight₁ M R' = FinPres.weight₁ M R := by
                rw [FinPres.weight₁_def, FinPres.weight₁_def, FinPres.mkStepIV_rels]
                rw [Finset.sum_insert (fun h ↦ hmem (Finset.mem_of_mem_erase h)), hsw]
                exact Finset.add_sum_erase R.rels
                  (fun q ↦ (M + 2) ^ FreeAddMagma.pairMaxLength q) hp
              have hRk : (R'.rels.filter fun q ↦ 1 < q.1.length).card <
                  (R.rels.filter fun q ↦ 1 < q.1.length).card := by
                have hflt : (R'.rels.filter fun q ↦ 1 < q.1.length) =
                    (R.rels.filter fun q ↦ 1 < q.1.length).erase p := by
                  ext q; simp only [R', FinPres.mkStepIV_rels, Finset.mem_filter, Finset.mem_insert,
                    Finset.mem_erase]
                  exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hr ↦ by subst hr; dsimp at h2; omega)
                    fun ⟨a, b⟩ ↦ ⟨a, b, h2⟩, fun ⟨a, b, h2⟩ ↦ ⟨Or.inr ⟨a, b⟩, h2⟩⟩
                rw [hflt]; exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hp, hlt⟩)
              obtain ⟨B, hB, φ, hE, ⟨e'⟩⟩ := ihw (m82 R')
                (by dsimp only [m82] at hRw ⊢; rw [hW, ← hRw]; omega) R' hRn' hRa rfl
              exact ⟨B, hB, φ, hE, ⟨heq.some.trans e'⟩⟩
        · push Not at hI; obtain ⟨p, hp, hnot⟩ := hI
          let ⟨hRa, hRw'⟩ := FinPres.mkStepI_decreases hRM hp hnot
          exact goW (FinPres.mkStepI R)
            (FinPres.StepI.nonempty_equiv (FinPres.StepI.mk ⟨p, hp, hnot⟩
              (FinPres.mkStepI_gens R) (FinPres.mkStepI_rels R)))
            (by rw [FinPres.mkStepI_gens, hRn]) hRa hRw'
      · push Not at h0; obtain ⟨p, hp, hdiag⟩ := h0
        refine goW ⟨R.gens, R.rels.erase p, fun q hq ↦ R.varSet_subset q
          (Finset.mem_of_mem_erase hq)⟩ (nonempty_equiv_erase_diag R p hdiag) hRn ?_ ?_
        · rw [FinPres.alpha_def] at hRM ⊢
          exact (Finset.sup_mono (Finset.erase_subset p R.rels)).trans hRM
        · rw [FinPres.weight₁_def, FinPres.weight₁_def, ← Finset.add_sum_erase _ _ hp]
          exact Nat.lt_add_of_pos_left (Nat.pow_pos (by omega))
    exact hinner (m82 Q₀) Q₀ hQn le_rfl rfl
  exact hmain P.gens.card P rfl

/-- Theorem 8.2 (repaired proof): every finitely presented equidecomposable magma is isomorphic to
`AddMagma.EMagma φ` for some E-form mapping `φ : B → FreeAddMagma B` on a finite type `B`. -/
theorem IsFinitelyPresentedEquidec.exists_isEForm_emagma {M : Type u} [Add M]
    (hM : IsFinitelyPresentedEquidec M) :
    ∃ (B : Type u) (_ : Finite B) (φ : B → FreeAddMagma B),
      FreeAddMagma.IsEForm φ ∧ Nonempty (M ≃+ EMagma φ) := by
  classical
  obtain ⟨P, ⟨e₁⟩⟩ := (isFinitelyPresentedEquidec_iff_exists_finPres M).mp hM
  obtain ⟨B, hB, φ, hE, ⟨e₂⟩⟩ := finPres_exists_isEForm P
  exact ⟨B, hB, φ, hE, ⟨e₁.trans e₂⟩⟩

end Theorem82
end AddMagma

/-! ### 3. Example 8.3: Worked Reduction to $\mathbb{E}(\varphi) \cong \mathcal{I} * \mathbb{M}$ -/

section Example83

/-- Defining relation $((c + d) + (a + c), (a + a) + a)$ on `Fin 4` (`a=0, b=1, c=2, d=3`). -/
def ex83Rel : FreeAddMagma (Fin 4) × FreeAddMagma (Fin 4) :=
  ((FreeAddMagma.of 2 + FreeAddMagma.of 3) + (FreeAddMagma.of 0 + FreeAddMagma.of 2),
    (FreeAddMagma.of 0 + FreeAddMagma.of 0) + FreeAddMagma.of 0)

/-- Concrete presentation $\langle a, b, c, d \mid (c + d) + (a + c) \approx (a + a) + a \rangle$
of Example 8.3. -/
def ex83Pres : Type := AddMagma.PresentedEquidec (Fin 4) {ex83Rel}

/-- Magma addition on `ex83Pres`. -/
instance instAddEx83Pres : Add ex83Pres :=
  inferInstanceAs (Add (AddMagma.PresentedEquidec (Fin 4) {ex83Rel}))

/-- `ex83Pres` is equidecomposable. -/
instance instIsEquidecAddMagmaEx83Pres : IsEquidecAddMagma ex83Pres :=
  inferInstanceAs (IsEquidecAddMagma (AddMagma.PresentedEquidec (Fin 4) {ex83Rel}))

/-- Canonical equivalence identifying `ex83Pres` with `PresentedEquidec (Fin 4) {ex83Rel}`. -/
def ex83PresEquiv : ex83Pres ≃+ AddMagma.PresentedEquidec (Fin 4) {ex83Rel} := AddEquiv.refl _

/-- Reduced E-form mapping `Bool → FreeAddMagma Bool` from Example 8.3. -/
def ex83Phi : Bool → FreeAddMagma Bool
  | false => FreeAddMagma.of false + FreeAddMagma.of false
  | true => FreeAddMagma.of true

lemma ex83Phi_def (b : Bool) : ex83Phi b = match b with
    | false => FreeAddMagma.of false + FreeAddMagma.of false
    | true => FreeAddMagma.of true := by rfl

@[simp, grind =] theorem ex83Phi_false :
    ex83Phi false = FreeAddMagma.of false + FreeAddMagma.of false := by rfl

@[simp, grind =] theorem ex83Phi_true : ex83Phi true = FreeAddMagma.of true := by rfl

/-- `ex83Phi` is in E-form. -/
theorem isEForm_ex83Phi : FreeAddMagma.IsEForm ex83Phi := by
  rw [FreeAddMagma.isEForm_def]; refine ⟨fun b₁ b₂ h ↦ ?_, fun b ↦ by cases b <;> simp⟩
  cases b₁ <;> cases b₂ <;> first | rfl | exact (FreeAddMagma.add_ne_of _ _ _ h).elim |
    exact (FreeAddMagma.of_ne_add _ _ _ h).elim

/-- Isomorphism between `ex83Pres` and `AddMagma.EMagma ex83Phi` from Example 8.3. -/
def ex83PresEquivEMagma : ex83Pres ≃+ AddMagma.EMagma ex83Phi :=
  let g0 := AddMagma.EMagma.gen ex83Phi false; let g1 := AddMagma.EMagma.gen ex83Phi true
  have hg0 : g0 = g0 + g0 := by
    have h := AddMagma.EMagma.gen_eq_proj_apply ex83Phi false
    rwa [ex83Phi_false, map_add, AddMagma.EMagma.proj_of] at h
  let toHom := AddMagma.PresentedEquidec.lift {ex83Rel}
      (fun i : Fin 4 ↦ if i = 1 then g1 else g0) fun p hp ↦ by
    rw [Set.mem_singleton_iff] at hp; subst hp
    simp only [ex83Rel, map_add, FreeAddMagma.lift_of]
    change (g0 + g0) + (g0 + g0) = (g0 + g0) + g0; rw [← hg0]
  let gen := AddMagma.PresentedEquidec.of {ex83Rel}
  have hrel : (gen 2 + gen 3) + (gen 0 + gen 2) = (gen 0 + gen 0) + gen 0 :=
    AddMagma.PresentedEquidec.mk_eq_of_mem rfl
  have hcd := IsEquidecAddMagma.left hrel
  have hca := IsEquidecAddMagma.left hcd; have hda := IsEquidecAddMagma.right hcd
  let invHom := AddMagma.EMagma.lift ex83Phi (fun b ↦ if b then gen 1 else gen 0) fun b ↦ by
    cases b <;> [exact (IsEquidecAddMagma.right hrel).symm.trans (congrArg (gen 0 + ·) hca); rfl]
  ex83PresEquiv.trans (addEquivOfHom toHom invHom
    (AddMagma.PresentedEquidec.hom_ext fun i ↦ by
      fin_cases i <;> [rfl; rfl; exact hca.symm; exact hda.symm])
    (AddMagma.EMagma.hom_ext fun b ↦ by cases b <;> rfl))

/-- Isomorphism `AddMagma.EMagma ex83Phi ≃+ AddMagma.EquidecFreeProd PUnit CyclicFreeAddMagma`
from Example 8.3 ($\mathbb{E}(\varphi) \cong \mathcal{I} * \mathbb{M}$). -/
def ex83EMagmaEquivFreeProd :
    AddMagma.EMagma ex83Phi ≃+ AddMagma.EquidecFreeProd PUnit CyclicFreeAddMagma :=
  let eSum : Bool ≃ Unit ⊕ Unit :=
    ⟨fun b ↦ if b then Sum.inr () else Sum.inl (), Sum.elim (fun _ ↦ false) (fun _ ↦ true),
      fun b ↦ by cases b <;> rfl, fun s ↦ by rcases s with ⟨⟩ | ⟨⟩ <;> rfl⟩
  (AddMagma.EMagma.equivOfConjugation eSum fun b ↦ by cases b <;> rfl).trans <|
    (AddMagma.EMagma.freeProdEquiv (fun _ : Unit ↦ CyclicFreeAddMagma.two)
      (fun _ : Unit ↦ CyclicFreeAddMagma.gen)).symm.trans
      (AddMagma.EquidecFreeProd.congr AddMagma.CyclicEquidecMagma.twoEquivPUnit
        AddMagma.CyclicEquidecMagma.oneEquivCyclicFree)

/-- Composite isomorphism `ex83Pres ≃+ AddMagma.EquidecFreeProd PUnit CyclicFreeAddMagma`. -/
def ex83PresEquivFreeProd : ex83Pres ≃+ AddMagma.EquidecFreeProd PUnit CyclicFreeAddMagma :=
  ex83PresEquivEMagma.trans ex83EMagmaEquivFreeProd

end Example83

/-! ### 4. Direct Products of $\mathbb{E}$-Magmas and Non-Finite-Generation Obstruction (Remark 8.6)
-/

namespace AddMagma

/-- Every finitely presented equidecomposable magma is finitely generated. -/
theorem IsFinitelyPresentedEquidec.exists_finite_closure_eq_top {M : Type u} [Add M]
    (hM : IsFinitelyPresentedEquidec M) :
    ∃ S : Finset M, AddSubsemigroup.closure (S : Set M) = ⊤ := by
  classical
  obtain ⟨A, hA, R, -, ⟨e⟩⟩ := hM
  have : Fintype A := Fintype.ofFinite A
  refine ⟨Finset.univ.image (fun a ↦ e.symm (PresentedEquidec.of R a)),
    top_le_iff.mp fun x _ ↦ ?_⟩
  obtain ⟨t, ht⟩ := PresentedEquidec.mk_surjective R (e x)
  have hx : e.symm (PresentedEquidec.mk R t) = x := by rw [ht, e.symm_apply_apply]
  rw [← hx]
  clear ht hx
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 a =>
    exact AddSubsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)))
  | ih2 u v ihu ihv =>
    change e.symm (PresentedEquidec.mk R u + PresentedEquidec.mk R v) ∈ _
    rw [map_add]
    exact add_mem ihu ihv

namespace EMagma

/-- Trivial left-unit direct product case of Remark 8.6: `PUnit × EMagma ψ ≃+ EMagma ψ`. -/
def punitProdEquiv {B : Type u} (ψ : B → FreeAddMagma B) :
    PUnit.{v + 1} × EMagma ψ ≃+ EMagma ψ where
  toFun p := p.2
  invFun y := (PUnit.unit, y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Trivial right-unit direct product case of Remark 8.6: `EMagma φ × PUnit ≃+ EMagma φ`. -/
def prodPUnitEquiv {A : Type u} (φ : A → FreeAddMagma A) :
    EMagma φ × PUnit.{v + 1} ≃+ EMagma φ where
  toFun p := p.1
  invFun x := (x, PUnit.unit)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- When `φ` and `ψ` are both identity maps (`FreeAddMagma.of`), the direct product
`EMagma φ × EMagma ψ` is again a free $\mathbb{E}$-magma on an explicit generator set. -/
theorem prodOfIdNonemptyEquiv (A : Type u) (B : Type v) :
    ∃ (C : Type (max u v)), Nonempty
      (EMagma (@FreeAddMagma.of A) × EMagma (@FreeAddMagma.of B) ≃+
        EMagma (@FreeAddMagma.of C)) := by
  refine ⟨_, ⟨(addEquivProdCongr (equivFreeOfId A) (equivFreeOfId B)).trans
    ((FreeAddMagma.prodFreeEquiv A B).trans (equivFreeOfId _).symm)⟩⟩

/-- Concrete free-product-square case of Remark 8.6: the direct square of `EMagma (@FreeAddMagma.of
Unit)` (`≃+ 𝕄 × 𝕄`) is isomorphic to the infinitely-generated `EMagma (@FreeAddMagma.of ℕ)`. -/
theorem prod_of_unit_equiv_of_nat :
    Nonempty (EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit) ≃+
      EMagma (@FreeAddMagma.of ℕ)) := by
  obtain ⟨e₂⟩ := CyclicFreeAddMagma.nonempty_prod_self_addEquiv_nat
  exact ⟨(addEquivProdCongr (equivFreeOfId Unit) (equivFreeOfId Unit)).trans
    (e₂.trans (equivFreeOfId ℕ).symm)⟩

/-- Every $\mathbb{E}$-magma on a finite generator type `B` is finitely generated. -/
theorem exists_finite_closure_eq_top {B : Type u} [Finite B] (φ : B → FreeAddMagma B) :
    ∃ S : Finset (EMagma φ), AddSubsemigroup.closure (S : Set (EMagma φ)) = ⊤ :=
  (isFinitelyPresentedEquidec φ).exists_finite_closure_eq_top

private lemma not_exists_finset_closure_eq_top_freeNat :
    ¬ ∃ S : Finset (FreeAddMagma ℕ), AddSubsemigroup.closure (S : Set (FreeAddMagma ℕ)) = ⊤ := by
  rintro ⟨S, hS⟩
  have hsub : Set.range (@_root_.FreeAddMagma.of ℕ) ⊆ (S : Set (FreeAddMagma ℕ)) := by
    rw [← FreeAddMagma.indecSet_eq_range_of]
    intro x hx
    exact (indecSet_subset_of_closure_eq_top hS) hx
  exact Set.infinite_range_of_injective FreeAddMagma.of_injective (S.finite_toSet.subset hsub)

/-- Remark 8.6 obstruction: `EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit)` is
not finitely generated and therefore not finitely presented equidecomposable. -/
theorem not_isFinitelyPresentedEquidec_prod_of_unit :
    ¬ IsFinitelyPresentedEquidec
      (EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit)) := by
  intro hfp
  obtain ⟨S, hS⟩ := hfp.exists_finite_closure_eq_top
  obtain ⟨e⟩ := prod_of_unit_equiv_of_nat
  let f : EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit) ≃+ FreeAddMagma ℕ :=
    e.trans (equivFreeOfId ℕ)
  refine not_exists_finset_closure_eq_top_freeNat ⟨S.image (⇑f), top_le_iff.mp fun y _ ↦ ?_⟩
  have hcl (z) (hz : z ∈ AddSubsemigroup.closure (S : Set _)) :
      f z ∈ AddSubsemigroup.closure (↑(S.image (⇑f)) : Set (FreeAddMagma ℕ)) := by
    induction hz using AddSubsemigroup.closure_induction with
    | mem x hx =>
      exact AddSubsemigroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)))
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  rw [← f.apply_symm_apply y]
  exact hcl (f.symm y) (hS.symm ▸ trivial)

/-- Remark 8.6 obstruction: `EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit)` is
not isomorphic to `EMagma φ` for any mapping `φ : B → FreeAddMagma B` over a finite type `B`. -/
theorem not_exists_finite_emagma_equiv_prod_self :
    ¬ ∃ (B : Type) (_ : Finite B) (φ : B → FreeAddMagma B),
      Nonempty (EMagma (@FreeAddMagma.of Unit) × EMagma (@FreeAddMagma.of Unit) ≃+ EMagma φ) := by
  rintro ⟨B, hB, φ, ⟨e⟩⟩
  exact not_isFinitelyPresentedEquidec_prod_of_unit
    ((AddEquiv.isFinitelyPresentedEquidec_iff e).mpr (isFinitelyPresentedEquidec φ))

end EMagma
end AddMagma

end Papers.arxiv_2407_17698
