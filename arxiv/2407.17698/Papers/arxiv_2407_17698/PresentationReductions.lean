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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2407_17698.InitialAndGraded
public import Papers.arxiv_2407_17698.PresentationsAndReductions

import Mathlib.Tactic.FinCases

/-!
# Finite Presentation Reductions and Normalization Bounds

Formalization under standard Lean axioms of Definition 7.6, Lemma 7.7, Lemma 7.9, and Lemma 7.10
of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020),
`arXiv:2407.17698v1` (`equi.tex`), including errata disproofs for
Lemma 7.9's measure claim, Lemma 7.10, and the partial-function claim, together with the repaired
normalizing proof of Lemma 7.9.

## Main declarations

- **Computable finite presentations and pair support**: `FreeAddMagma.pairSupportFinset`,
  `FreeAddMagma.card_pairSupportFinset_le`, `FinPres`, `FinPres.magma`,
  `AddMagma.isFinitelyPresentedEquidec_iff_exists_finPres`.
- **Reduction steps `(I)`–`(VII)` and isomorphism invariance (Def 7.6, Lemma 7.7)**:
  `FinPres.StepI`..`FinPres.StepVII`, `FinPres.Step₁`, `FinPres.Step₂`, `FinPres.Step`,
  `FinPres.IsFirstlyIrreducible`, `FinPres.IsSecondlyIrreducible`, `FinPres.IsIrreducible`,
  `FinPres.isFirstlyIrreducible_iff`, `FinPres.isSecondlyIrreducible_iff`,
  `FinPres.Step.nonempty_equiv`, `FinPres.refTransGen_step_nonempty_equiv`.
- **First-phase normalization and measure errata (Lemma 7.9)**: `FinPres.alpha`,
  `FinPres.not_alpha_lt_of_stepI`, `FinPres.not_alpha_lt_of_stepII`, `FinPres.weight₁`,
  `FinPres.mkStepI_decreases`, `FinPres.mkStepII_decreases`, `FinPres.mkStepIII_decreases`,
  `FinPres.exists_refTransGen_step1_isFirstlyIrreducible`.
- **Irreparable refutation of Lemma 7.10**: `FinPres.beta1`..`FinPres.beta4`, `FinPres.beta`,
  `FinPres.not_beta_lt_of_stepV`, `FinPres.erratum710Witness`,
  `FinPres.exists_firstlyIrreducible_forall_step2_not_isIrreducible`,
  `FinPres.not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible`,
  `FinPres.exists_nonvacuous_firstlyIrreducible_step2_isIrreducible`,
  `FinPres.erratumIsGraphWitness`, `FinPres.not_isGraph_of_isIrreducible`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`), Section 7
(`\label{Presentations}`, lines 828–981):
- Definition 7.6 (`\label{DefiReduction}`, lines 828–874): `FinPres`, `FinPres.StepI`–`StepVII`,
  `FinPres.Step₁`, `FinPres.Step₂`, `FinPres.Step`, `FinPres.IsIrreducible`.
- Lemma 7.7 (lines 876–903): `FinPres.StepI.nonempty_equiv`–`StepVII.nonempty_equiv`,
  `FinPres.Step.nonempty_equiv`, `FinPres.refTransGen_step_nonempty_equiv`.
- Lemma 7.9 (`\label{LemaIrred1}`, lines 908–946):
  - Measure $\alpha$ counterexamples (lines 918–944): `FinPres.not_alpha_lt_of_stepI`,
    `FinPres.not_alpha_lt_of_stepII`.
  - Repaired termination and existence of a firstly irreducible form:
    `FinPres.exists_refTransGen_step1_isFirstlyIrreducible`.
- Lemma 7.10 (`\label{LemaIrred2}`, lines 948–981):
  - Measure $\beta$ counterexample (lines 954–971): `FinPres.not_beta_lt_of_stepV`.
  - Preservation of first irreducibility under $\leadsto_2$ and existence of an irreducible
    reduction (`\label{LemaIrred2}`, lines 948–981):
    `FinPres.exists_firstlyIrreducible_forall_step2_not_isIrreducible`,
    `FinPres.not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible`,
    `FinPres.exists_nonvacuous_firstlyIrreducible_step2_isIrreducible`.
  - Partial-function claim on irreducible presentations (Theorem 8.2 proof lines 1020–1026):
    `FinPres.not_isGraph_of_isIrreducible`.

## Formalization Notes

- **`arXiv:2407.17698v1`, Section 7, Lemma 7.9 (`\label{LemaIrred1}`, lines 908–946)**:
  The normalization statement holds (`FinPres.exists_refTransGen_step1_isFirstlyIrreducible`), but
  the proof's claim that $\alpha(R') < \alpha(R)$ under steps `(I)` and `(II)` (and symmetrically
  `(III)`) is false (`FinPres.not_alpha_lt_of_stepI`, `FinPres.not_alpha_lt_of_stepII`). Repaired
  via exponential pair-length weight `FinPres.weight₁`.
- **`arXiv:2407.17698v1`, Section 7, Lemma 7.10 (`\label{LemaIrred2}`, lines 948–981)**:
  Irreparably false: `FinPres.not_beta_lt_of_stepV` refutes $\beta(P') < \beta(P)$, and
  `FinPres.not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible` (via
  `FinPres.erratum710Witness`) refutes the claim that every firstly irreducible presentation
  reduces via $\leadsto_2$ to an irreducible presentation (`Step` `(VII)` can reintroduce sums on
  both sides of a relation). Standing-hypothesis non-vacuity is witnessed by
  `FinPres.exists_nonvacuous_firstlyIrreducible_step2_isIrreducible`. In addition, irreducibility
  alone does not imply that $R$ is a partial function on $A$
  (`FinPres.not_isGraph_of_isIrreducible`).
-/

public section

namespace Papers.arxiv_2407_17698

universe u

private def addEquivOfHom {M N : Type*} [Add M] [Add N] (f : M →ₙ+ N) (g : N →ₙ+ M)
    (hl : g.comp f = AddHom.id M) (hr : f.comp g = AddHom.id N) : M ≃+ N :=
  { toFun := f, invFun := g, left_inv := DFunLike.congr_fun hl,
    right_inv := DFunLike.congr_fun hr, map_add' := map_add f }

private lemma freeAddMagma_map_comp {β γ δ : Type*} (f : β → γ) (g : γ → δ)
    (x : FreeAddMagma β) :
    _root_.FreeAddMagma.map g (_root_.FreeAddMagma.map f x) =
      _root_.FreeAddMagma.map (g ∘ f) x := by
  induction x with | ih1 _ => rfl | ih2 _ _ i1 i2 => simp only [map_add, i1, i2]

/-! ### 1. Finite Presentations and Computable Pair Support -/

namespace FreeAddMagma
open _root_.FreeAddMagma
section PairSupportFinset
variable {α : Type u}

private def pairSupportFinsetAux [DecidableEq α] :
    FreeAddMagma α → FreeAddMagma α → Finset (FreeAddMagma α × FreeAddMagma α)
  | of a, y => {(of a, y)}
  | x₁ + x₂, of b => {(x₁ + x₂, of b)}
  | x₁ + x₂, y₁ + y₂ => pairSupportFinsetAux x₁ y₁ ∪ pairSupportFinsetAux x₂ y₂

/-- Computable finite set of pair support generators $\mathbf{g}(p)$ for `p`. -/
def pairSupportFinset [DecidableEq α] (p : FreeAddMagma α × FreeAddMagma α) :
    Finset (FreeAddMagma α × FreeAddMagma α) := pairSupportFinsetAux p.1 p.2

@[simp, grind =] theorem pairSupportFinset_of_left [DecidableEq α] (a : α) (y : FreeAddMagma α) :
    pairSupportFinset (of a, y) = {(of a, y)} := by rfl
@[simp, grind =] theorem pairSupportFinset_of_right [DecidableEq α] (x : FreeAddMagma α)
    (b : α) : pairSupportFinset (x, of b) = {(x, of b)} := by induction x <;> rfl
@[simp, grind =] theorem pairSupportFinset_add_add [DecidableEq α]
    (x₁ x₂ y₁ y₂ : FreeAddMagma α) : pairSupportFinset (x₁ + x₂, y₁ + y₂) =
      pairSupportFinset (x₁, y₁) ∪ pairSupportFinset (x₂, y₂) := by rfl

@[simp, norm_cast] theorem coe_pairSupportFinset [DecidableEq α]
    (p : FreeAddMagma α × FreeAddMagma α) :
    (pairSupportFinset p : Set (FreeAddMagma α × FreeAddMagma α)) = pairSupport p := by
  rcases p with ⟨x, y⟩; induction x generalizing y with
  | ih1 _ => simp
  | ih2 _ _ ih₁ ih₂ => induction y with
    | ih1 _ => simp
    | ih2 y₁ y₂ _ _ => simp [Finset.coe_union, ih₁ y₁, ih₂ y₂]

@[simp, grind =] theorem mem_pairSupportFinset [DecidableEq α]
    {p q : FreeAddMagma α × FreeAddMagma α} : q ∈ pairSupportFinset p ↔ q ∈ pairSupport p := by
  rw [← Finset.mem_coe, coe_pairSupportFinset]

/-- Cardinality of `pairSupportFinset p` is bounded by both coordinate lengths of `p`. -/
theorem card_pairSupportFinset_le [DecidableEq α] (p : FreeAddMagma α × FreeAddMagma α) :
    (pairSupportFinset p).card ≤ p.1.length ∧ (pairSupportFinset p).card ≤ p.2.length := by
  rcases p with ⟨x, y⟩; induction x generalizing y with
  | ih1 _ => simpa [pairSupportFinset_of_left] using Nat.succ_le_of_lt y.length_pos
  | ih2 x₁ x₂ ih₁ ih₂ => induction y with
    | ih1 _ => simpa [pairSupportFinset_of_right] using Nat.succ_le_of_lt (x₁ + x₂).length_pos
    | ih2 y₁ y₂ _ _ =>
      rw [pairSupportFinset_add_add]
      have hu := Finset.card_union_le (pairSupportFinset (x₁, y₁)) (pairSupportFinset (x₂, y₂))
      exact ⟨hu.trans (Nat.add_le_add (ih₁ y₁).1 (ih₂ y₂).1),
        hu.trans (Nat.add_le_add (ih₁ y₁).2 (ih₂ y₂).2)⟩

/-- Every pair in `pairSupport p` uses only variables occurring in `p`. -/
theorem varSet_subset_of_mem_pairSupport {p q : FreeAddMagma α × FreeAddMagma α}
    (hq : q ∈ pairSupport p) : varSet q.1 ∪ varSet q.2 ⊆ varSet p.1 ∪ varSet p.2 := by
  rcases p with ⟨x, y⟩; induction x generalizing y with
  | ih1 _ => rw [pairSupport_of_left, Set.mem_singleton_iff] at hq; rw [hq]
  | ih2 _ _ ih₁ ih₂ => induction y with
    | ih1 _ => rw [pairSupport_of_right, Set.mem_singleton_iff] at hq; rw [hq]
    | ih2 y₁ y₂ _ _ =>
      rw [pairSupport_add_add, Set.mem_union] at hq
      exact hq.elim (fun h ↦ (ih₁ y₁ h).trans (Set.union_subset_union
        Set.subset_union_left Set.subset_union_left)) fun h ↦ (ih₂ y₂ h).trans
          (Set.union_subset_union Set.subset_union_right Set.subset_union_right)

private lemma pairSupport_map {β : Type*} (f : α → β) (x y : FreeAddMagma α) :
    pairSupport (map f x, map f y) = Prod.map (map f) (map f) '' pairSupport (x, y) := by
  induction x generalizing y with
  | ih1 _ => simp [pairSupport_of_left]
  | ih2 _ _ ih₁ ih₂ => induction y with
    | ih1 _ => simp [pairSupport_of_right]
    | ih2 y₁ y₂ _ _ => simp only [map_add, pairSupport_add_add, Set.image_union, ih₁ y₁, ih₂ y₂]

private lemma varSet_substGen_subset {a : α} {y w : FreeAddMagma α} :
    varSet (substGen a y w) ⊆ (varSet w \ {a}) ∪ varSet y := by
  classical
  induction w with
  | ih1 x => by_cases hx : x = a <;> simp [hx, Set.mem_sdiff]
  | ih2 _ _ ihu ihv =>
    rw [substGen_add, varSet_add, varSet_add, Set.union_sdiff_distrib]
    exact Set.union_subset (ihu.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ihv.trans (Set.union_subset_union_left _ Set.subset_union_right))

end PairSupportFinset
end FreeAddMagma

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

/-- Finite equidecomposable presentation $(A \mid R)$ embedded in a carrier type `α`. -/
@[ext] structure FinPres (α : Type u) where
  /-- Finite set of generators $A$. -/
  gens : Finset α
  /-- Finite set of defining relations $R \subseteq \mathbb{M}_A^2$. -/
  rels : Finset (FreeAddMagma α × FreeAddMagma α)
  /-- Every variable appearing in a relation lies in `gens`. -/
  varSet_subset :
    ∀ p ∈ rels, ∀ x ∈ FreeAddMagma.varSet p.1 ∪ FreeAddMagma.varSet p.2, x ∈ gens

namespace FinPres
section Carrier
variable {α : Type u}

/-- Lift a term `w : FreeAddMagma α` with `varSet w ⊆ P.gens` to the generator subtype. -/
def liftToGens (P : FinPres α) :
    (w : FreeAddMagma α) → (∀ x ∈ FreeAddMagma.varSet w, x ∈ P.gens) →
      FreeAddMagma {x : α // x ∈ P.gens}
  | .of x, hw => .of ⟨x, hw x rfl⟩
  | u + v, hw => liftToGens P u (fun x hx ↦ hw x (Set.mem_union_left _ hx)) +
      liftToGens P v (fun x hx ↦ hw x (Set.mem_union_right _ hx))

@[simp, grind =] theorem map_val_liftToGens (P : FinPres α) (w : FreeAddMagma α)
    (hw : ∀ x ∈ FreeAddMagma.varSet w, x ∈ P.gens) :
    _root_.FreeAddMagma.map Subtype.val (P.liftToGens w hw) = w := by
  induction w with
  | ih1 _ => rfl
  | ih2 u v ihu ihv =>
    change _root_.FreeAddMagma.map Subtype.val (P.liftToGens u _ + P.liftToGens v _) = u + v
    rw [map_add, ihu, ihv]

private def mapValProd (P : FinPres α) :
    FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens} →
      FreeAddMagma α × FreeAddMagma α :=
  Prod.map (_root_.FreeAddMagma.map Subtype.val) (_root_.FreeAddMagma.map Subtype.val)

private lemma mapValProd_injective (P : FinPres α) : Function.Injective P.mapValProd :=
  (freeAddMagma_map_injective Subtype.val_injective).prodMap
    (freeAddMagma_map_injective Subtype.val_injective)

/-- Relation set of `P` lifted to `FreeAddMagma {x : α // x ∈ P.gens}`. -/
def subtypeRels (P : FinPres α) :
    Set (FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens}) :=
  {q | (_root_.FreeAddMagma.map Subtype.val q.1, _root_.FreeAddMagma.map Subtype.val q.2) ∈
    P.rels}

lemma subtypeRels_def (P : FinPres α) : subtypeRels P =
    {q | (_root_.FreeAddMagma.map Subtype.val q.1, _root_.FreeAddMagma.map Subtype.val q.2) ∈
      P.rels} := by rfl

@[simp, grind =] theorem mem_subtypeRels (P : FinPres α)
    {q : FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens}} :
    q ∈ P.subtypeRels ↔ (_root_.FreeAddMagma.map Subtype.val q.1,
      _root_.FreeAddMagma.map Subtype.val q.2) ∈ P.rels := Iff.rfl

private noncomputable def liftPair (P : FinPres α) (p : FreeAddMagma α × FreeAddMagma α)
    (hp : p ∈ P.rels) :
    FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens} :=
  (P.liftToGens p.1 (fun x hx ↦ P.varSet_subset p hp x (Or.inl hx)),
    P.liftToGens p.2 (fun x hx ↦ P.varSet_subset p hp x (Or.inr hx)))

private lemma mapValProd_liftPair (P : FinPres α) {p : FreeAddMagma α × FreeAddMagma α}
    (hp : p ∈ P.rels) : P.mapValProd (P.liftPair p hp) = p := by simp [mapValProd, liftPair]

private lemma liftPair_mem_subtypeRels (P : FinPres α) {p : FreeAddMagma α × FreeAddMagma α}
    (hp : p ∈ P.rels) : P.liftPair p hp ∈ P.subtypeRels := by
  change P.mapValProd (P.liftPair p hp) ∈ P.rels; rw [mapValProd_liftPair]; exact hp

/-- Equidecomposable magma $\langle A \mid R \rangle_\boxminus$ associated to `P : FinPres α`. -/
def magma (P : FinPres α) : Type u :=
  AddMagma.PresentedEquidec {x : α // x ∈ P.gens} P.subtypeRels
/-- Magma addition on `P.magma`. -/
instance instAddMagma (P : FinPres α) : Add P.magma :=
  inferInstanceAs (Add (AddMagma.PresentedEquidec {x : α // x ∈ P.gens} P.subtypeRels))
/-- Every `P.magma` is equidecomposable. -/
instance instIsEquidecAddMagma (P : FinPres α) : IsEquidecAddMagma P.magma :=
  inferInstanceAs
    (IsEquidecAddMagma (AddMagma.PresentedEquidec {x : α // x ∈ P.gens} P.subtypeRels))
/-- Canonical isomorphism identifying `P.magma` with `PresentedEquidec`. -/
def magmaEquiv (P : FinPres α) :
    P.magma ≃+ AddMagma.PresentedEquidec {x : α // x ∈ P.gens} P.subtypeRels :=
  AddEquiv.refl _

end Carrier
end FinPres

namespace AddMagma

/-- Characterization of `IsFinitelyPresentedEquidec M` via `FinPres M`. -/
theorem isFinitelyPresentedEquidec_iff_exists_finPres (M : Type u) [Add M] :
    IsFinitelyPresentedEquidec M ↔ ∃ P : FinPres M, Nonempty (M ≃+ P.magma) := by
  classical
  refine ⟨fun ⟨A, _, R, hRfin, ⟨e⟩⟩ ↦ ?_, fun ⟨P, ⟨e⟩⟩ ↦ ⟨{x : M // x ∈ P.gens},
    P.gens.finite_toSet.to_subtype, P.subtypeRels,
    P.rels.finite_toSet.preimage P.mapValProd_injective.injOn, ⟨e.trans P.magmaEquiv⟩⟩⟩
  have : Fintype A := Fintype.ofFinite A
  let f : A → M := fun a ↦ e.symm (PresentedEquidec.of R a)
  let P : FinPres M := ⟨Finset.univ.image f,
    hRfin.toFinset.image (Prod.map (_root_.FreeAddMagma.map f) (_root_.FreeAddMagma.map f)),
    fun p hp x hx ↦ by
      rw [Finset.mem_image] at hp; obtain ⟨⟨u, v⟩, -, rfl⟩ := hp
      simp only [Set.mem_union, Prod.map_apply, FreeAddMagma.varSet_map, Set.mem_image] at hx
      rcases hx with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact Finset.mem_image_of_mem f (by simp)⟩
  let π : A → {m : M // m ∈ P.gens} := fun a ↦ ⟨f a, Finset.mem_image_of_mem f (by simp)⟩
  let g : {m : M // m ∈ P.gens} → A := fun m ↦ Classical.choose (Finset.mem_image.mp m.2)
  have hg (m) : f (g m) = m.1 := (Classical.choose_spec (Finset.mem_image.mp m.2)).2
  have hmk (w : FreeAddMagma {m : M // m ∈ P.gens}) (t : FreeAddMagma A)
      (ht : _root_.FreeAddMagma.map f t = _root_.FreeAddMagma.map Subtype.val w) :
      PresentedEquidec.mk R (_root_.FreeAddMagma.map g w) = PresentedEquidec.mk R t :=
    e.symm.injective <| by
      have h1 : e.symm.toAddHom.comp ((PresentedEquidec.mk R).comp (_root_.FreeAddMagma.map g)) =
          (_root_.FreeAddMagma.lift id).comp (_root_.FreeAddMagma.map Subtype.val) :=
        _root_.FreeAddMagma.hom_ext (funext hg)
      have h2 : e.symm.toAddHom.comp (PresentedEquidec.mk R) =
          (_root_.FreeAddMagma.lift id).comp (_root_.FreeAddMagma.map f) :=
        _root_.FreeAddMagma.hom_ext (funext fun _ ↦ rfl)
      have hL := DFunLike.congr_fun h1 w; have hR := DFunLike.congr_fun h2 t
      simp only [AddHom.comp_apply, AddEquiv.coe_toAddHom] at hL hR; rw [hL, hR, ht]
  let toHom : PresentedEquidec A R →ₙ+ PresentedEquidec {m : M // m ∈ P.gens} P.subtypeRels :=
    PresentedEquidec.lift R (PresentedEquidec.of P.subtypeRels ∘ π) fun ⟨u, v⟩ huv ↦ by
      have hc : _root_.FreeAddMagma.lift (PresentedEquidec.of P.subtypeRels ∘ π) =
          (PresentedEquidec.mk P.subtypeRels).comp (_root_.FreeAddMagma.map π) :=
        _root_.FreeAddMagma.hom_ext (funext fun _ ↦ rfl)
      rw [DFunLike.congr_fun hc u, DFunLike.congr_fun hc v]
      refine PresentedEquidec.mk_eq_of_mem ?_
      rw [FinPres.mem_subtypeRels, freeAddMagma_map_comp, freeAddMagma_map_comp]
      exact Finset.mem_image.mpr ⟨(u, v), (Set.Finite.mem_toFinset _).mpr huv, rfl⟩
  let invHom : PresentedEquidec {m : M // m ∈ P.gens} P.subtypeRels →ₙ+ PresentedEquidec A R :=
    PresentedEquidec.lift P.subtypeRels (PresentedEquidec.of R ∘ g) fun q hq ↦ by
      rw [FinPres.mem_subtypeRels, Finset.mem_image] at hq; obtain ⟨⟨u, v⟩, huv, hEq⟩ := hq
      have hl : _root_.FreeAddMagma.lift (PresentedEquidec.of R ∘ g) =
          (PresentedEquidec.mk R).comp (_root_.FreeAddMagma.map g) :=
        _root_.FreeAddMagma.hom_ext (funext fun _ ↦ rfl)
      rw [DFunLike.congr_fun hl q.1, DFunLike.congr_fun hl q.2]; dsimp only [AddHom.comp_apply]
      rw [hmk q.1 u (Prod.mk.inj hEq).1, hmk q.2 v (Prod.mk.inj hEq).2]
      exact PresentedEquidec.mk_eq_of_mem ((Set.Finite.mem_toFinset _).mp huv)
  have hleft : invHom.comp toHom = AddHom.id _ :=
    PresentedEquidec.hom_ext fun a ↦ e.symm.injective (hg (π a))
  have hright : toHom.comp invHom = AddHom.id _ := PresentedEquidec.hom_ext fun m ↦
    congrArg (PresentedEquidec.of P.subtypeRels) (Subtype.ext (hg m))
  exact ⟨P, ⟨(e.trans (addEquivOfHom toHom invHom hleft hright)).trans P.magmaEquiv.symm⟩⟩

end AddMagma

/-! ### 2. Reduction Steps (Definition 7.6) and Isomorphism Invariance (Lemma 7.7) -/

namespace FinPres
section ReductionDefs
variable {α : Type u} [DecidableEq α]

/-- Step `(I)`: replace `P.rels` by `P.rels.biUnion pairSupportFinset`. -/
def StepI (P P' : FinPres α) : Prop :=
  (∃ p ∈ P.rels, p ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α)) ∧
    P'.gens = P.gens ∧ P'.rels = P.rels.biUnion FreeAddMagma.pairSupportFinset
/-- Step `(II)`: replace `(.of a, y')` by `pairSupportFinset (y, y')` given `(.of a, y)`. -/
def StepII (P P' : FinPres α) : Prop :=
  ∃ (a : α) (_ : a ∈ P.gens) (y y' : FreeAddMagma α),
    1 < y.length ∧ 1 < y'.length ∧ y ≠ y' ∧ (.of a, y) ∈ P.rels ∧ (.of a, y') ∈ P.rels ∧
      P'.gens = P.gens ∧
      P'.rels = P.rels.erase (.of a, y') ∪ FreeAddMagma.pairSupportFinset (y, y')
/-- Step `(III)`: symmetric to `(II)` on the right coordinate. -/
def StepIII (P P' : FinPres α) : Prop :=
  ∃ (b : α) (_ : b ∈ P.gens) (x x' : FreeAddMagma α),
    1 < x.length ∧ 1 < x'.length ∧ x ≠ x' ∧ (x, .of b) ∈ P.rels ∧ (x', .of b) ∈ P.rels ∧
      P'.gens = P.gens ∧
      P'.rels = P.rels.erase (x', .of b) ∪ FreeAddMagma.pairSupportFinset (x, x')
/-- Step `(IV)`: invert a relation `(x, y) ∈ P.rels` with `1 < x.length`. -/
def StepIV (P P' : FinPres α) : Prop :=
  ∃ p ∈ P.rels, 1 < p.1.length ∧
    P'.gens = P.gens ∧ P'.rels = insert (p.2, p.1) (P.rels.erase p)
/-- Step `(V)`: adjoin `(.of a, .of a)` for `a ∈ P.gens` having no `(.of a, y) ∈ P.rels`. -/
def StepV (P P' : FinPres α) : Prop :=
  ∃ a ∈ P.gens, (∀ y, (.of a, y) ∉ P.rels) ∧ (.of a, .of a) ∉ P.rels ∧
    P'.gens = P.gens ∧ P'.rels = insert (.of a, .of a) P.rels
/-- Step `(VI)`: eliminate redundant `a'` when `(.of a, y), (.of a', y) ∈ P.rels` (`a ≠ a'`). -/
def StepVI (P P' : FinPres α) : Prop :=
  ∃ a a' y, a ≠ a' ∧ (.of a, y) ∈ P.rels ∧ (.of a', y) ∈ P.rels ∧
    P'.gens = P.gens.erase a' ∧
    P'.rels = (P.rels.erase (.of a', y)).image (FreeAddMagma.substGenProd a' (.of a))
/-- Step `(VII)`: eliminate `a` via unique `(.of a, y) ∈ P.rels` when `a ∉ varSet y`. -/
def StepVII (P P' : FinPres α) : Prop :=
  ∃ a y, a ∉ FreeAddMagma.varSet y ∧ (.of a, y) ∈ P.rels ∧
    (∀ y', (.of a, y') ∈ P.rels → y' = y) ∧
    P'.gens = P.gens.erase a ∧ P'.rels = P.rels.image (FreeAddMagma.substGenProd a y)

/-- First-phase reduction $\leadsto_1$ (steps `(I)`–`(III)`). -/
def Step₁ (P P' : FinPres α) : Prop := StepI P P' ∨ StepII P P' ∨ StepIII P P'
/-- Second-phase reduction $\leadsto_2$ (steps `(IV)`–`(VII)`). -/
def Step₂ (P P' : FinPres α) : Prop := StepIV P P' ∨ StepV P P' ∨ StepVI P P' ∨ StepVII P P'
/-- Combined reduction $\leadsto$ (steps `(I)`–`(VII)`). -/
def Step (P P' : FinPres α) : Prop := Step₁ P P' ∨ Step₂ P P'
/-- A finite presentation is firstly irreducible iff no `(I)`–`(III)` step applies. -/
def IsFirstlyIrreducible (P : FinPres α) : Prop := ∀ P', ¬ Step₁ P P'
/-- A finite presentation is secondly irreducible iff no `(IV)`–`(VII)` step applies. -/
def IsSecondlyIrreducible (P : FinPres α) : Prop := ∀ P', ¬ Step₂ P P'
/-- A finite presentation is irreducible iff it is firstly and secondly irreducible. -/
def IsIrreducible (P : FinPres α) : Prop := IsFirstlyIrreducible P ∧ IsSecondlyIrreducible P

private lemma varSet_substGen_erase {a : α} {y w : FreeAddMagma α} {g : Finset α}
    (hya : a ∉ FreeAddMagma.varSet y) (hy : ∀ x ∈ FreeAddMagma.varSet y, x ∈ g)
    (hw : ∀ x ∈ FreeAddMagma.varSet w, x ∈ g) :
    ∀ x ∈ FreeAddMagma.varSet (FreeAddMagma.substGen a y w), x ∈ g.erase a := fun x hx ↦
  (FreeAddMagma.varSet_substGen_subset hx).elim
    (fun h ↦ Finset.mem_erase.mpr ⟨h.2, hw x h.1⟩)
    (fun h ↦ Finset.mem_erase.mpr ⟨fun e ↦ hya (e ▸ h), hy x h⟩)

/-- Removing `(.of a', y)` before substituting `a' ↦ .of a` leaves the image unchanged when
`(.of a, y) ∈ R` and `a ≠ a'`. -/
theorem image_substGenProd_erase {R : Finset (FreeAddMagma α × FreeAddMagma α)}
    {a a' : α} {y : FreeAddMagma α} (hne : a ≠ a') (ha : (.of a, y) ∈ R) :
    (R.erase (.of a', y)).image (FreeAddMagma.substGenProd a' (.of a)) =
      R.image (FreeAddMagma.substGenProd a' (.of a)) := by
  ext q; simp only [Finset.mem_image, Finset.mem_erase]
  refine ⟨fun ⟨p, ⟨_, hp⟩, hq⟩ ↦ ⟨p, hp, hq⟩, fun ⟨p, hp, hq⟩ ↦ ?_⟩
  by_cases hEq : p = (.of a', y)
  · subst hEq; exact ⟨(.of a, y),
      ⟨fun h ↦ hne (FreeAddMagma.of_injective (Prod.mk.inj h).1), ha⟩, by simpa [hne] using hq⟩
  · exact ⟨p, ⟨hEq, hp⟩, hq⟩

private lemma varSet_pairSupportFinset_subset {P : FinPres α} {x y : FreeAddMagma α}
    (hx : ∀ z ∈ FreeAddMagma.varSet x, z ∈ P.gens)
    (hy : ∀ z ∈ FreeAddMagma.varSet y, z ∈ P.gens)
    {q : FreeAddMagma α × FreeAddMagma α} (hq : q ∈ FreeAddMagma.pairSupportFinset (x, y)) :
    ∀ z ∈ FreeAddMagma.varSet q.1 ∪ FreeAddMagma.varSet q.2, z ∈ P.gens := fun z hz ↦
  (FreeAddMagma.varSet_subset_of_mem_pairSupport
    (FreeAddMagma.mem_pairSupportFinset.mp hq) hz).elim (hx z) (hy z)

/-- Constructive presentation resulting from Step `(I)`. -/
def mkStepI (P : FinPres α) : FinPres α :=
  ⟨P.gens, P.rels.biUnion FreeAddMagma.pairSupportFinset, fun _ hq z hz ↦ by
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact varSet_pairSupportFinset_subset (fun w hw ↦ P.varSet_subset p hp w (Or.inl hw))
      (fun w hw ↦ P.varSet_subset p hp w (Or.inr hw)) hqp z hz⟩

/-- Constructive presentation resulting from Step `(II)`. -/
def mkStepII (P : FinPres α) (a : α) (y y' : FreeAddMagma α)
    (hy : (.of a, y) ∈ P.rels) (hy' : (.of a, y') ∈ P.rels) : FinPres α :=
  ⟨P.gens, P.rels.erase (.of a, y') ∪ FreeAddMagma.pairSupportFinset (y, y'), fun q hq z hz ↦
    (Finset.mem_union.mp hq).elim (fun h ↦ P.varSet_subset q (Finset.mem_of_mem_erase h) z hz)
      (fun h ↦ varSet_pairSupportFinset_subset (fun w hw ↦ P.varSet_subset _ hy w (Or.inr hw))
        (fun w hw ↦ P.varSet_subset _ hy' w (Or.inr hw)) h z hz)⟩

/-- Constructive presentation resulting from Step `(III)`. -/
def mkStepIII (P : FinPres α) (b : α) (x x' : FreeAddMagma α)
    (hx : (x, .of b) ∈ P.rels) (hx' : (x', .of b) ∈ P.rels) : FinPres α :=
  ⟨P.gens, P.rels.erase (x', .of b) ∪ FreeAddMagma.pairSupportFinset (x, x'), fun q hq z hz ↦
    (Finset.mem_union.mp hq).elim (fun h ↦ P.varSet_subset q (Finset.mem_of_mem_erase h) z hz)
      (fun h ↦ varSet_pairSupportFinset_subset (fun w hw ↦ P.varSet_subset _ hx w (Or.inl hw))
        (fun w hw ↦ P.varSet_subset _ hx' w (Or.inl hw)) h z hz)⟩

/-- Constructive presentation resulting from Step `(IV)`. -/
def mkStepIV (P : FinPres α) (p : FreeAddMagma α × FreeAddMagma α) (hp : p ∈ P.rels) :
    FinPres α :=
  ⟨P.gens, insert (p.2, p.1) (P.rels.erase p), fun q hq z hz ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ by subst h; exact P.varSet_subset p hp z hz.symm)
      (fun h ↦ P.varSet_subset q (Finset.mem_of_mem_erase h) z hz)⟩

/-- Constructive presentation resulting from Step `(V)`. -/
def mkStepV (P : FinPres α) (a : α) (ha : a ∈ P.gens) : FinPres α :=
  ⟨P.gens, insert (.of a, .of a) P.rels, fun q hq z hz ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ by
      subst h; simp only [FreeAddMagma.varSet_of, Set.union_self, Set.mem_singleton_iff] at hz
      exact hz ▸ ha) (fun h ↦ P.varSet_subset q h z hz)⟩

/-- Constructive presentation resulting from eliminating generator `a` via `y`. -/
noncomputable def mkElimGen (P : FinPres α) (a : α) (y : FreeAddMagma α)
    (hya : a ∉ FreeAddMagma.varSet y)
    (hy : ∀ x ∈ FreeAddMagma.varSet y, x ∈ P.gens) : FinPres α :=
  ⟨P.gens.erase a, P.rels.image (FreeAddMagma.substGenProd a y), fun _ hq z hz ↦ by
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [FreeAddMagma.substGenProd_mk] at hz
    exact hz.elim
      (varSet_substGen_erase (w := u) hya hy (fun x hx ↦ P.varSet_subset (u, v) hp x (Or.inl hx))
        z)
      (varSet_substGen_erase (w := v) hya hy (fun x hx ↦ P.varSet_subset (u, v) hp x (Or.inr hx))
        z)⟩

@[simp] theorem mkStepI_gens (P : FinPres α) : (mkStepI P).gens = P.gens := by rfl
@[simp] theorem mkStepI_rels (P : FinPres α) :
    (mkStepI P).rels = P.rels.biUnion FreeAddMagma.pairSupportFinset := by rfl
@[simp] theorem mkStepII_gens (P : FinPres α) (a : α) (y y' : FreeAddMagma α) (hy hy') :
    (mkStepII P a y y' hy hy').gens = P.gens := by rfl
@[simp] theorem mkStepII_rels (P : FinPres α) (a : α) (y y' : FreeAddMagma α) (hy hy') :
    (mkStepII P a y y' hy hy').rels =
      P.rels.erase (.of a, y') ∪ FreeAddMagma.pairSupportFinset (y, y') := by rfl
@[simp] theorem mkStepIII_gens (P : FinPres α) (b : α) (x x' : FreeAddMagma α) (hx hx') :
    (mkStepIII P b x x' hx hx').gens = P.gens := by rfl
@[simp] theorem mkStepIII_rels (P : FinPres α) (b : α) (x x' : FreeAddMagma α) (hx hx') :
    (mkStepIII P b x x' hx hx').rels =
      P.rels.erase (x', .of b) ∪ FreeAddMagma.pairSupportFinset (x, x') := by rfl
@[simp] theorem mkStepIV_gens (P : FinPres α) (p : FreeAddMagma α × FreeAddMagma α) (hp) :
    (mkStepIV P p hp).gens = P.gens := by rfl
@[simp] theorem mkStepIV_rels (P : FinPres α) (p : FreeAddMagma α × FreeAddMagma α) (hp) :
    (mkStepIV P p hp).rels = insert (p.2, p.1) (P.rels.erase p) := by rfl
@[simp] theorem mkStepV_gens (P : FinPres α) (a : α) (ha) :
    (mkStepV P a ha).gens = P.gens := by rfl
@[simp] theorem mkStepV_rels (P : FinPres α) (a : α) (ha) :
    (mkStepV P a ha).rels = insert (.of a, .of a) P.rels := by rfl
@[simp] theorem mkElimGen_gens (P : FinPres α) (a : α) (y : FreeAddMagma α) (hya hy) :
    (mkElimGen P a y hya hy).gens = P.gens.erase a := by rfl
@[simp] theorem mkElimGen_rels (P : FinPres α) (a : α) (y : FreeAddMagma α) (hya hy) :
    (mkElimGen P a y hya hy).rels = P.rels.image (FreeAddMagma.substGenProd a y) := by rfl

theorem StepI.mk {P P' : FinPres α}
    (hp : ∃ p ∈ P.rels, p ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α))
    (hg : P'.gens = P.gens) (hr : P'.rels = P.rels.biUnion FreeAddMagma.pairSupportFinset) :
    StepI P P' := ⟨hp, hg, hr⟩

theorem StepII.mk {P P' : FinPres α} (a : α) (ha : a ∈ P.gens) (y y' : FreeAddMagma α)
    (hy : 1 < y.length) (hy' : 1 < y'.length) (hne : y ≠ y') (h1 : (.of a, y) ∈ P.rels)
    (h2 : (.of a, y') ∈ P.rels) (hg : P'.gens = P.gens)
    (hr : P'.rels = P.rels.erase (.of a, y') ∪ FreeAddMagma.pairSupportFinset (y, y')) :
    StepII P P' := ⟨a, ha, y, y', hy, hy', hne, h1, h2, hg, hr⟩

theorem StepIII.mk {P P' : FinPres α} (b : α) (hb : b ∈ P.gens) (x x' : FreeAddMagma α)
    (hx : 1 < x.length) (hx' : 1 < x'.length) (hne : x ≠ x') (h1 : (x, .of b) ∈ P.rels)
    (h2 : (x', .of b) ∈ P.rels) (hg : P'.gens = P.gens)
    (hr : P'.rels = P.rels.erase (x', .of b) ∪ FreeAddMagma.pairSupportFinset (x, x')) :
    StepIII P P' := ⟨b, hb, x, x', hx, hx', hne, h1, h2, hg, hr⟩

theorem StepIV.mk {P P' : FinPres α} (p : FreeAddMagma α × FreeAddMagma α) (hp : p ∈ P.rels)
    (hlt : 1 < p.1.length) (hg : P'.gens = P.gens)
    (hr : P'.rels = insert (p.2, p.1) (P.rels.erase p)) : StepIV P P' := ⟨p, hp, hlt, hg, hr⟩

theorem StepVI.mk {P P' : FinPres α} (a a' : α) (y : FreeAddMagma α) (hne : a ≠ a')
    (ha : (.of a, y) ∈ P.rels) (ha' : (.of a', y) ∈ P.rels) (hg : P'.gens = P.gens.erase a')
    (hr : P'.rels = (P.rels.erase (.of a', y)).image (FreeAddMagma.substGenProd a' (.of a))) :
    StepVI P P' := ⟨a, a', y, hne, ha, ha', hg, hr⟩

theorem stepI_iff {P P' : FinPres α} : StepI P P' ↔
    (∃ p ∈ P.rels, p ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α)) ∧
      P'.gens = P.gens ∧ P'.rels = P.rels.biUnion FreeAddMagma.pairSupportFinset := by rfl

theorem stepII_iff {P P' : FinPres α} : StepII P P' ↔
    ∃ (a : α) (_ : a ∈ P.gens) (y y' : FreeAddMagma α),
      1 < y.length ∧ 1 < y'.length ∧ y ≠ y' ∧ (.of a, y) ∈ P.rels ∧ (.of a, y') ∈ P.rels ∧
        P'.gens = P.gens ∧
        P'.rels = P.rels.erase (.of a, y') ∪ FreeAddMagma.pairSupportFinset (y, y') := by rfl

theorem stepIII_iff {P P' : FinPres α} : StepIII P P' ↔
    ∃ (b : α) (_ : b ∈ P.gens) (x x' : FreeAddMagma α),
      1 < x.length ∧ 1 < x'.length ∧ x ≠ x' ∧ (x, .of b) ∈ P.rels ∧ (x', .of b) ∈ P.rels ∧
        P'.gens = P.gens ∧
        P'.rels = P.rels.erase (x', .of b) ∪ FreeAddMagma.pairSupportFinset (x, x') := by rfl

theorem stepIV_iff {P P' : FinPres α} : StepIV P P' ↔
    ∃ p ∈ P.rels, 1 < p.1.length ∧
      P'.gens = P.gens ∧ P'.rels = insert (p.2, p.1) (P.rels.erase p) := by rfl

theorem stepV_iff {P P' : FinPres α} : StepV P P' ↔
    ∃ a ∈ P.gens, (∀ y, (.of a, y) ∉ P.rels) ∧ (.of a, .of a) ∉ P.rels ∧
      P'.gens = P.gens ∧ P'.rels = insert (.of a, .of a) P.rels := by rfl

theorem stepVI_iff {P P' : FinPres α} : StepVI P P' ↔
    ∃ a a' y, a ≠ a' ∧ (.of a, y) ∈ P.rels ∧ (.of a', y) ∈ P.rels ∧
      P'.gens = P.gens.erase a' ∧
      P'.rels = (P.rels.erase (.of a', y)).image (FreeAddMagma.substGenProd a' (.of a)) := by rfl

theorem stepVII_iff {P P' : FinPres α} : StepVII P P' ↔
    ∃ a y, a ∉ FreeAddMagma.varSet y ∧ (.of a, y) ∈ P.rels ∧
      (∀ y', (.of a, y') ∈ P.rels → y' = y) ∧
      P'.gens = P.gens.erase a ∧ P'.rels = P.rels.image (FreeAddMagma.substGenProd a y) := by rfl

theorem step₁_iff {P P' : FinPres α} :
    Step₁ P P' ↔ StepI P P' ∨ StepII P P' ∨ StepIII P P' := by rfl

theorem step₂_iff {P P' : FinPres α} :
    Step₂ P P' ↔ StepIV P P' ∨ StepV P P' ∨ StepVI P P' ∨ StepVII P P' := by rfl

theorem step_iff {P P' : FinPres α} : Step P P' ↔ Step₁ P P' ∨ Step₂ P P' := by rfl

/-- Characterization of `IsFirstlyIrreducible P` in terms of `P.rels`. -/
theorem isFirstlyIrreducible_iff (P : FinPres α) :
    P.IsFirstlyIrreducible ↔
      (∀ p ∈ P.rels, p ∈ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α)) ∧
        (∀ a y y', 1 < y.length → 1 < y'.length →
          (.of a, y) ∈ P.rels → (.of a, y') ∈ P.rels → y = y') ∧
        (∀ b x x', 1 < x.length → 1 < x'.length →
          (x, .of b) ∈ P.rels → (x', .of b) ∈ P.rels → x = x') := by
  refine ⟨fun h ↦ ⟨fun p hp ↦ Classical.byContradiction fun hn ↦
      h (mkStepI P) (Or.inl ⟨⟨p, hp, hn⟩, rfl, rfl⟩),
      fun a y y' hy hy' h₁ h₂ ↦ Classical.byContradiction fun hne ↦ h (mkStepII P a y y' h₁ h₂)
        (Or.inr (Or.inl ⟨a, P.varSet_subset _ h₁ a (Or.inl rfl), y, y', hy, hy', hne, h₁, h₂,
          rfl, rfl⟩)),
      fun b x x' hx hx' h₁ h₂ ↦ Classical.byContradiction fun hne ↦ h (mkStepIII P b x x' h₁ h₂)
        (Or.inr (Or.inr ⟨b, P.varSet_subset _ h₁ b (Or.inr rfl), x, x', hx, hx', hne, h₁, h₂,
          rfl, rfl⟩))⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ P' (⟨⟨p, hp, hn⟩, -⟩ |
    ⟨a, -, y, y', hy, hy', hne, h₁, h₂, -⟩ | ⟨b, -, x, x', hx, hx', hne, h₁, h₂, -⟩)
  exacts [hn (h1 p hp), hne (h2 a y y' hy hy' h₁ h₂), hne (h3 b x x' hx hx' h₁ h₂)]

/-- Characterization of `IsSecondlyIrreducible P` in terms of `P.gens` and `P.rels`. -/
theorem isSecondlyIrreducible_iff (P : FinPres α) :
    P.IsSecondlyIrreducible ↔
      (∀ p ∈ P.rels, p.1.length = 1) ∧
        (∀ a ∈ P.gens, ∃ y, (.of a, y) ∈ P.rels) ∧
        (∀ a a' y, (.of a, y) ∈ P.rels → (.of a', y) ∈ P.rels → a = a') ∧
        (∀ a y, (.of a, y) ∈ P.rels → (∀ y', (.of a, y') ∈ P.rels → y' = y) →
          a ∈ FreeAddMagma.varSet y) := by
  refine ⟨fun h ↦ ⟨fun p hp ↦ by
      have : ¬ (1 < p.1.length) := fun hlt ↦ h (mkStepIV P p hp) (Or.inl ⟨p, hp, hlt, rfl, rfl⟩)
      have := p.1.length_pos; omega,
    fun a ha ↦ Classical.byContradiction fun hno ↦ by
      push Not at hno
      exact h (mkStepV P a ha) (Or.inr (Or.inl ⟨a, ha, hno, hno (.of a), rfl, rfl⟩)),
    fun a a' y h₁ h₂ ↦ Classical.byContradiction fun hne ↦ h
      (mkElimGen P a' (.of a) (by simp [Ne.symm hne]) fun x hx ↦ by
        simp only [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hx
        exact hx ▸ P.varSet_subset _ h₁ a (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl ⟨a, a', y, hne, h₁, h₂, rfl,
        (image_substGenProd_erase hne h₁).symm⟩))),
    fun a y hy huniq ↦ Classical.byContradiction fun hnotin ↦
      h (mkElimGen P a y hnotin (fun x hx ↦ P.varSet_subset _ hy x (Or.inr hx)))
        (Or.inr (Or.inr (Or.inr ⟨a, y, hnotin, hy, huniq, rfl, rfl⟩)))⟩, ?_⟩
  rintro ⟨h4, h5, h6, h7⟩ P' (⟨p, hp, hlt, -⟩ | ⟨a, ha, hno, -, -⟩ |
    ⟨a, a', y, hne, h₁, h₂, -⟩ | ⟨a, y, hnotin, hy, huniq, -⟩)
  · have := h4 p hp; omega
  · obtain ⟨y, hy⟩ := h5 a ha; exact hno y hy
  · exact hne (h6 a a' y h₁ h₂)
  · exact hnotin (h7 a y hy huniq)

end ReductionDefs

section Soundness
variable {α : Type u}

private lemma closedAddConGen_trans {β : Type*} [Add β] {R : Set (β × β)} {x y z : β}
    (h₁ : AddMagma.closedAddConGen R x y) (h₂ : AddMagma.closedAddConGen R y z) :
    AddMagma.closedAddConGen R x z := (AddMagma.closedAddConGen R).trans h₁ h₂

private lemma closedAddConGen_symm {β : Type*} [Add β] {R : Set (β × β)} {x y : β}
    (h : AddMagma.closedAddConGen R x y) : AddMagma.closedAddConGen R y x :=
  (AddMagma.closedAddConGen R).symm h

/-- Changing defining relations on the same generator set without altering the generated closed
congruence preserves `P.magma` up to isomorphism. -/
theorem nonempty_equiv_same_gens (P : FinPres α)
    {r' : Finset (FreeAddMagma α × FreeAddMagma α)} {hv'}
    (h12 : ∀ p ∈ P.subtypeRels,
      AddMagma.closedAddConGen (⟨P.gens, r', hv'⟩ : FinPres α).subtypeRels p.1 p.2)
    (h21 : ∀ q ∈ (⟨P.gens, r', hv'⟩ : FinPres α).subtypeRels,
      AddMagma.closedAddConGen P.subtypeRels q.1 q.2) :
    Nonempty (P.magma ≃+ (⟨P.gens, r', hv'⟩ : FinPres α).magma) :=
  ⟨AddCon.congr (AddEquiv.refl _) (le_antisymm
    ((AddMagma.closedAddConGen_le_iff (AddMagma.closedAddConGen_isClosed _)).mpr h12)
    ((AddMagma.closedAddConGen_le_iff (AddMagma.closedAddConGen_isClosed _)).mpr h21))⟩

private lemma mapValProd_mem_pairSupport_iff (P : FinPres α)
    (q u_v : FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens}) :
    P.mapValProd q ∈ FreeAddMagma.pairSupport (P.mapValProd u_v) ↔
      q ∈ FreeAddMagma.pairSupport u_v := by
  rw [FinPres.mapValProd, Prod.map_apply, FreeAddMagma.pairSupport_map]
  exact ⟨fun ⟨_, hr, hEq⟩ ↦ P.mapValProd_injective hEq ▸ hr, fun hq ↦ ⟨q, hq, rfl⟩⟩

private lemma closedAddConGen_of_pairSupportFinset_sub [DecidableEq α] {P : FinPres α}
    {r' : Finset (FreeAddMagma α × FreeAddMagma α)} {hv'}
    (q₀ : FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens})
    (hsub : FreeAddMagma.pairSupportFinset (P.mapValProd q₀) ⊆ r') :
    AddMagma.closedAddConGen (⟨P.gens, r', hv'⟩ : FinPres α).subtypeRels q₀.1 q₀.2 :=
  (FreeAddMagma.closedAddConGen_iff_forall_pairSupport _ q₀).mpr fun q hq ↦
    AddMagma.mem_closedAddConGen_of_mem <| by
      rw [mem_subtypeRels]; change P.mapValProd q ∈ r'
      exact hsub (FreeAddMagma.mem_pairSupportFinset.mpr
        ((P.mapValProd_mem_pairSupport_iff q q₀).mpr hq))

private lemma nonempty_equiv_replace_pair_same [DecidableEq α] (P : FinPres α)
    {r' : Finset (FreeAddMagma α × FreeAddMagma α)} {hv'}
    (p₀ q₀ : FreeAddMagma {x : α // x ∈ P.gens} × FreeAddMagma {x : α // x ∈ P.gens})
    (hr' : r' = P.rels.erase (P.mapValProd p₀) ∪ FreeAddMagma.pairSupportFinset (P.mapValProd q₀))
    (hq : AddMagma.closedAddConGen P.subtypeRels q₀.1 q₀.2)
    (hp : AddMagma.closedAddConGen (⟨P.gens, r', hv'⟩ : FinPres α).subtypeRels p₀.1 p₀.2) :
    Nonempty (P.magma ≃+ (⟨P.gens, r', hv'⟩ : FinPres α).magma) := by
  refine nonempty_equiv_same_gens P (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · by_cases hEq : x = p₀
    · exact hEq ▸ hp
    · refine AddMagma.mem_closedAddConGen_of_mem ?_
      rw [mem_subtypeRels]; change P.mapValProd x ∈ r'; rw [hr']
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨fun h ↦ hEq (P.mapValProd_injective h), hx⟩)
  · rw [mem_subtypeRels] at hy; change P.mapValProd y ∈ r' at hy; rw [hr', Finset.mem_union] at hy
    exact hy.elim (fun h ↦ AddMagma.mem_closedAddConGen_of_mem (Finset.mem_of_mem_erase h))
      fun h ↦ (FreeAddMagma.closedAddConGen_iff_forall_pairSupport _ q₀).mp hq y
        ((P.mapValProd_mem_pairSupport_iff y q₀).mp (FreeAddMagma.mem_pairSupportFinset.mp h))

/-- Step `(I)` preserves `P.magma` up to isomorphism. -/
theorem StepI.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepI P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨-, hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  have hset : (⟨P.gens, P.rels.biUnion FreeAddMagma.pairSupportFinset, hv'⟩ :
      FinPres α).subtypeRels = FreeAddMagma.pairSupportSet P.subtypeRels := by
    ext q; rw [mem_subtypeRels]
    change P.mapValProd q ∈ P.rels.biUnion FreeAddMagma.pairSupportFinset ↔ _
    rw [Finset.mem_biUnion, FreeAddMagma.pairSupportSet_def, Set.mem_iUnion₂]
    refine ⟨fun ⟨p, hp, hqp⟩ ↦ ⟨P.liftPair p hp, P.liftPair_mem_subtypeRels hp,
        (P.mapValProd_mem_pairSupport_iff q (P.liftPair p hp)).mp <| by
          rw [P.mapValProd_liftPair hp]; exact FreeAddMagma.mem_pairSupportFinset.mp hqp⟩,
      fun ⟨q₀, hp, hqp⟩ ↦ ⟨P.mapValProd q₀, hp,
        FreeAddMagma.mem_pairSupportFinset.mpr ((P.mapValProd_mem_pairSupport_iff q q₀).mpr hqp)⟩⟩
  exact ⟨AddCon.congr (AddEquiv.refl _) <| by
    rw [hset, FreeAddMagma.closedAddConGen_pairSupportSet]; exact AddCon.ext fun _ _ ↦ Iff.rfl⟩

/-- Step `(II)` preserves `P.magma` up to isomorphism. -/
theorem StepII.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepII P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨a, ha, y, y', -, -, hne, hy, hy', hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens
  let P'' : FinPres α := ⟨P.gens, r', hv'⟩
  let p₁ := P.liftPair (.of a, y) hy; let p₂ := P.liftPair (.of a, y') hy'
  have hp1_eq : p₁.1 = p₂.1 := rfl
  have hp1_mem : p₁ ∈ P''.subtypeRels := by
    rw [mem_subtypeRels]; change P.mapValProd p₁ ∈ r'; rw [P.mapValProd_liftPair hy, hrels]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hne (Prod.mk.inj h).2, hy⟩)
  have hmp : P.mapValProd (p₁.2, p₂.2) = (y, y') := by simp [mapValProd, p₁, p₂, liftPair]
  have hq₁ : AddMagma.closedAddConGen P.subtypeRels p₁.1 p₁.2 :=
    AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hy)
  have hq₂ : AddMagma.closedAddConGen P.subtypeRels p₂.1 p₂.2 :=
    AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hy')
  have hp₁ : AddMagma.closedAddConGen P''.subtypeRels p₁.1 p₁.2 :=
    AddMagma.mem_closedAddConGen_of_mem hp1_mem
  have hp₂ := closedAddConGen_of_pairSupportFinset_sub (hv' := hv') (p₁.2, p₂.2)
    (hmp ▸ hrels ▸ Finset.subset_union_right)
  exact nonempty_equiv_replace_pair_same P p₂ (p₁.2, p₂.2)
    (by rw [hmp, P.mapValProd_liftPair hy', hrels])
    (closedAddConGen_trans (closedAddConGen_symm hq₁) (hp1_eq ▸ hq₂))
    (closedAddConGen_trans (hp1_eq ▸ hp₁) hp₂)

/-- Step `(III)` preserves `P.magma` up to isomorphism. -/
theorem StepIII.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepIII P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨b, hb, x, x', -, -, hne, hx, hx', hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens
  let P'' : FinPres α := ⟨P.gens, r', hv'⟩
  let p₁ := P.liftPair (x, .of b) hx; let p₂ := P.liftPair (x', .of b) hx'
  have hp2_eq : p₁.2 = p₂.2 := rfl
  have hp1_mem : p₁ ∈ P''.subtypeRels := by
    rw [mem_subtypeRels]; change P.mapValProd p₁ ∈ r'; rw [P.mapValProd_liftPair hx, hrels]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hne (Prod.mk.inj h).1, hx⟩)
  have hmp : P.mapValProd (p₁.1, p₂.1) = (x, x') := by simp [mapValProd, p₁, p₂, liftPair]
  have hq₁ : AddMagma.closedAddConGen P.subtypeRels p₁.1 p₁.2 :=
    AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hx)
  have hq₂ : AddMagma.closedAddConGen P.subtypeRels p₂.1 p₂.2 :=
    AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hx')
  have hp₁ : AddMagma.closedAddConGen P''.subtypeRels p₁.1 p₁.2 :=
    AddMagma.mem_closedAddConGen_of_mem hp1_mem
  have hp₂ := closedAddConGen_of_pairSupportFinset_sub (hv' := hv') (p₁.1, p₂.1)
    (hmp ▸ hrels ▸ Finset.subset_union_right)
  exact nonempty_equiv_replace_pair_same P p₂ (p₁.1, p₂.1)
    (by rw [hmp, P.mapValProd_liftPair hx', hrels])
    (closedAddConGen_trans hq₁ (hp2_eq ▸ closedAddConGen_symm hq₂))
    (closedAddConGen_trans (closedAddConGen_symm hp₂) (hp2_eq ▸ hp₁))

/-- Step `(IV)` preserves `P.magma` up to isomorphism. -/
theorem StepIV.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepIV P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨p, hp, -, hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  let p₀ := P.liftPair p hp
  refine nonempty_equiv_same_gens P (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · by_cases hEq : q = p₀
    · refine hEq ▸ closedAddConGen_symm
        (AddMagma.mem_closedAddConGen_of_mem (p := (p₀.2, p₀.1)) ?_)
      rw [mem_subtypeRels]
      change P.mapValProd (p₀.2, p₀.1) ∈ insert (p.2, p.1) (P.rels.erase p)
      simp only [mapValProd, Prod.map_apply, p₀, liftPair, P.map_val_liftToGens]
      exact Finset.mem_insert_self _ _
    · exact AddMagma.mem_closedAddConGen_of_mem <| Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ hEq (P.mapValProd_injective (h.trans (P.mapValProd_liftPair hp).symm)), hq⟩)
  · rw [mem_subtypeRels] at hq
    rcases Finset.mem_insert.mp hq with hEq | hq
    · have hsw : q = (p₀.2, p₀.1) := P.mapValProd_injective <| by
        simp only [mapValProd, Prod.map_apply, p₀, liftPair, P.map_val_liftToGens]; exact hEq
      exact hsw ▸ closedAddConGen_symm
        (AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hp))
    · exact AddMagma.mem_closedAddConGen_of_mem (Finset.mem_of_mem_erase hq)

/-- Step `(V)` preserves `P.magma` up to isomorphism. -/
theorem StepV.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepV P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨a, ha, -, -, hgens, hrels⟩ := h
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  refine nonempty_equiv_same_gens P (fun _ hq ↦
    AddMagma.mem_closedAddConGen_of_mem (Finset.mem_insert_of_mem hq)) fun q hq ↦ ?_
  rw [mem_subtypeRels] at hq
  rcases Finset.mem_insert.mp hq with hEq | hq
  · rw [freeAddMagma_map_injective Subtype.val_injective
      ((Prod.mk.inj hEq).1.trans (Prod.mk.inj hEq).2.symm)]
    exact (AddMagma.closedAddConGen _).refl _
  · exact AddMagma.mem_closedAddConGen_of_mem hq

private lemma mapEquiv_apply_eq {β γ : Type*} (e : β ≃ γ) (x : FreeAddMagma β) :
    FreeAddMagma.mapEquiv e x = _root_.FreeAddMagma.map e x := rfl

/-- Eliminating a redundant generator `a` using a relation `a ≈ y` (`a ∉ varSet y`) preserves
`P.magma` up to isomorphism. -/
theorem nonempty_equiv_elimGen [DecidableEq α] (P P' : FinPres α) (a : α) (ha : a ∈ P.gens)
    (y : FreeAddMagma α) (hya : a ∉ FreeAddMagma.varSet y)
    (hy : ∀ x ∈ FreeAddMagma.varSet y, x ∈ P.gens)
    (hrel : AddMagma.closedAddConGen P.subtypeRels (_root_.FreeAddMagma.of ⟨a, ha⟩)
      (P.liftToGens y hy)) (hgens : P'.gens = P.gens.erase a)
    (hrels : P'.rels = P.rels.image (FreeAddMagma.substGenProd a y)) :
    Nonempty (P.magma ≃+ P'.magma) := by
  rcases P' with ⟨g', r', hv'⟩; dsimp only at hgens hrels; subst hgens; subst hrels
  let P'' : FinPres α := ⟨P.gens.erase a, P.rels.image (FreeAddMagma.substGenProd a y), hv'⟩
  let a₀ : {x : α // x ∈ P.gens} := ⟨a, ha⟩
  let eSub : {z : {x : α // x ∈ P.gens} // z ≠ a₀} ≃ {x : α // x ∈ P''.gens} :=
    { toFun := fun z ↦ ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h ↦ z.2 (Subtype.ext h), z.1.2⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, (Finset.mem_erase.mp z.2).2⟩,
        fun h ↦ (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have ha₀_notin : a₀ ∉ FreeAddMagma.varSet (P.liftToGens y hy) := fun hm ↦ hya <| by
    rw [← P.map_val_liftToGens y hy, FreeAddMagma.varSet_map]; exact ⟨a₀, hm, rfl⟩
  let y₀ := FreeAddMagma.liftNotMemVarSet (P.liftToGens y hy) ha₀_notin
  let f := FreeAddMagma.elimGenHom a₀ y₀
  let e₁ := AddMagma.PresentedEquidec.elimGenEquiv P.subtypeRels a₀ y₀ (by simpa [y₀] using hrel)
  let e₂ := AddMagma.closedAddConGenQuotientEquiv (FreeAddMagma.mapEquiv eSub)
    (Prod.map f f '' P.subtypeRels)
  have hmap_elim (w : FreeAddMagma {x : α // x ∈ P.gens}) :
      _root_.FreeAddMagma.map Subtype.val (FreeAddMagma.mapEquiv eSub (f w)) =
        FreeAddMagma.substGen a y (_root_.FreeAddMagma.map Subtype.val w) := by
    induction w with
    | ih1 z =>
      by_cases hz : z = a₀
      · subst hz; rw [FreeAddMagma.elimGenHom_of_self, mapEquiv_apply_eq, freeAddMagma_map_comp]
        change _root_.FreeAddMagma.map (Subtype.val ∘ Subtype.val) y₀ = _
        rw [← freeAddMagma_map_comp, FreeAddMagma.map_val_liftNotMemVarSet, P.map_val_liftToGens,
          FreeAddMagma.map_of, FreeAddMagma.substGen_of_self]
      · rw [FreeAddMagma.elimGenHom_of_ne y₀ hz, mapEquiv_apply_eq, FreeAddMagma.map_of,
          FreeAddMagma.map_of, FreeAddMagma.map_of,
          FreeAddMagma.substGen_of_ne y (fun h ↦ hz (Subtype.ext h))]; rfl
    | ih2 _ _ i1 i2 => simp only [map_add, i1, i2]
  have hR_eq : Prod.map (FreeAddMagma.mapEquiv eSub) (FreeAddMagma.mapEquiv eSub) ''
      (Prod.map f f '' P.subtypeRels) = P''.subtypeRels := by
    ext q; rw [Set.mem_image, mem_subtypeRels]; change _ ↔ P''.mapValProd q ∈ P''.rels
    have hP''rels : P''.rels = P.rels.image (FreeAddMagma.substGenProd a y) := rfl
    rw [hP''rels, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, rfl⟩
      refine ⟨P.mapValProd (u, v), huv, ?_⟩
      simp only [FinPres.mapValProd, Prod.map_apply, FreeAddMagma.substGenProd_mk]
      rw [hmap_elim u, hmap_elim v]
    · rintro ⟨p, hp, hEq⟩
      refine ⟨(f (P.liftPair p hp).1, f (P.liftPair p hp).2),
        ⟨P.liftPair p hp, P.liftPair_mem_subtypeRels hp, rfl⟩, P''.mapValProd_injective ?_⟩
      rw [← hEq, FreeAddMagma.substGenProd_mk]; simp only [FinPres.mapValProd, Prod.map_apply]
      rw [hmap_elim, hmap_elim]; simp [liftPair]
  exact ⟨P.magmaEquiv.trans (e₁.trans (e₂.trans
    ((AddCon.congr (AddEquiv.refl _) (congrArg AddMagma.closedAddConGen hR_eq)).trans
      P''.magmaEquiv.symm)))⟩

/-- Step `(VI)` preserves `P.magma` up to isomorphism. -/
theorem StepVI.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepVI P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨a, a', y, hne, ha, ha', hgens, hrels⟩ := h
  have ha_mem : a ∈ P.gens := P.varSet_subset _ ha a (Or.inl rfl)
  have ha'_mem : a' ∈ P.gens := P.varSet_subset _ ha' a' (Or.inl rfl)
  have ha_sub : ∀ x ∈ FreeAddMagma.varSet (.of a), x ∈ P.gens := fun x hx ↦ by
    simp only [FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hx; exact hx ▸ ha_mem
  exact nonempty_equiv_elimGen P P' a' ha'_mem (.of a) (by simp [hne.symm]) ha_sub
    (closedAddConGen_trans (AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels ha'))
      (closedAddConGen_symm (AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels ha))))
    hgens (hrels.trans (image_substGenProd_erase hne ha))

/-- Step `(VII)` preserves `P.magma` up to isomorphism. -/
theorem StepVII.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : StepVII P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  obtain ⟨a, y, hya, hy, -, hgens, hrels⟩ := h
  exact nonempty_equiv_elimGen P P' a (P.varSet_subset _ hy a (Or.inl rfl)) y hya
    (fun x hx ↦ P.varSet_subset _ hy x (Or.inr hx))
    (AddMagma.mem_closedAddConGen_of_mem (P.liftPair_mem_subtypeRels hy)) hgens hrels

/-- Lemma 7.7: every reduction step `(I)`–`(VII)` preserves `P.magma` up to isomorphism. -/
theorem Step.nonempty_equiv [DecidableEq α] {P P' : FinPres α} (h : Step P P') :
    Nonempty (P.magma ≃+ P'.magma) := by
  rcases h with (h | h | h) | (h | h | h | h)
  exacts [h.nonempty_equiv, h.nonempty_equiv, h.nonempty_equiv,
    h.nonempty_equiv, h.nonempty_equiv, h.nonempty_equiv, h.nonempty_equiv]

/-- Iterated reduction sequences preserve `P.magma` up to isomorphism. -/
theorem refTransGen_step_nonempty_equiv [DecidableEq α] {P P' : FinPres α}
    (h : Relation.ReflTransGen Step P P') : Nonempty (P.magma ≃+ P'.magma) := by
  induction h with
  | refl => exact ⟨AddEquiv.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨e₁⟩ := ih; obtain ⟨e₂⟩ := Step.nonempty_equiv hstep; exact ⟨e₁.trans e₂⟩

end Soundness

/-! ### 3. First Irreducibility Reduction and Measure Errata (Lemma 7.9) -/

section Lemma79
variable {α : Type u}

/-- Maximum relation coordinate length $\alpha(P) = \max_{(x,y)\in R} \max\{\ell(x), \ell(y)\}$. -/
def alpha (P : FinPres α) : ℕ := P.rels.sup FreeAddMagma.pairMaxLength
lemma alpha_def (P : FinPres α) : alpha P = P.rels.sup FreeAddMagma.pairMaxLength := by rfl

/-- Erratum witness for Lemma 7.9(I): step `(I)` need not strictly decrease `alpha`. -/
theorem not_alpha_lt_of_stepI :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β), StepI P P' → P'.alpha < P.alpha := by
  intro H
  let r₁ : FreeAddMagma (Fin 3) × FreeAddMagma (Fin 3) := (.of 0 + .of 0, .of 1 + .of 1)
  let r₂ : FreeAddMagma (Fin 3) × FreeAddMagma (Fin 3) := (.of 2, (.of 2 + .of 2) + .of 2)
  let P : FinPres (Fin 3) := ⟨Finset.univ, {r₁, r₂}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  have hlt := H P (mkStepI P) ⟨⟨r₁, by simp [P], by
    rw [FreeAddMagma.indecSet_prod]; rintro (⟨⟨_, _⟩, -⟩ | ⟨-, ⟨_, _⟩⟩) <;> simp [r₁] at *⟩,
    rfl, rfl⟩
  have h3 : 3 ≤ (mkStepI P).alpha := le_trans (by simp [r₂, FreeAddMagma.length]) <|
    Finset.le_sup (f := FreeAddMagma.pairMaxLength) (b := r₂) <| Finset.mem_biUnion.mpr
      ⟨r₂, by simp [P], by rw [FreeAddMagma.mem_pairSupportFinset]; simp [r₂]⟩
  have hle : P.alpha ≤ 3 := Finset.sup_le fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp [r₁, FreeAddMagma.length]
    · rw [Finset.mem_singleton.mp hp]; simp [r₂, FreeAddMagma.length]
  omega

/-- Erratum witness for Lemma 7.9(II): step `(II)` need not strictly decrease `alpha`. -/
theorem not_alpha_lt_of_stepII :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β), StepII P P' → P'.alpha < P.alpha := by
  intro H
  let y : FreeAddMagma (Fin 2) := (.of 1 + .of 1) + .of 1
  let y' : FreeAddMagma (Fin 2) := .of 1 + .of 1
  let P : FinPres (Fin 2) :=
    ⟨Finset.univ, {(.of 0, y), (.of 0, y')}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
  have hy_ne : y ≠ y' := fun h ↦ by
    have := congrArg FreeAddMagma.length h; simp [y, y', FreeAddMagma.length] at this
  have hlt := H P (mkStepII P 0 y y' (by simp [P]) (by simp [P])) ⟨0, Finset.mem_univ 0, y, y',
    by simp [y, FreeAddMagma.length], by simp [y', FreeAddMagma.length], hy_ne,
    by simp [P], by simp [P], rfl, rfl⟩
  have h3 : 3 ≤ (mkStepII P 0 y y' (by simp [P]) (by simp [P])).alpha :=
    le_trans (by simp [y, FreeAddMagma.length]) <|
      Finset.le_sup (f := FreeAddMagma.pairMaxLength) (b := (.of (0 : Fin 2), y)) <|
        Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (Prod.mk.inj h).2, by simp [P]⟩)
  have hle : P.alpha ≤ 3 := Finset.sup_le fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp [y, FreeAddMagma.length]
    · rw [Finset.mem_singleton.mp hp]; simp [y', FreeAddMagma.length]
  omega

/-- Exponential pair-length weight used to prove termination of `Step₁`. -/
def weight₁ {α : Type u} (M : ℕ) (P : FinPres α) : ℕ :=
  ∑ p ∈ P.rels, (M + 2) ^ FreeAddMagma.pairMaxLength p
lemma weight₁_def {α : Type u} (M : ℕ) (P : FinPres α) :
    weight₁ M P = ∑ p ∈ P.rels, (M + 2) ^ FreeAddMagma.pairMaxLength p := by rfl

private lemma sum_union_le_nat {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f); omega

private lemma sum_pairSupportFinset_lt [DecidableEq α] {M : ℕ}
    {p : FreeAddMagma α × FreeAddMagma α}
    (hp : p ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α))
    (hle : FreeAddMagma.pairMaxLength p ≤ M) :
    ∑ q ∈ FreeAddMagma.pairSupportFinset p, (M + 2) ^ FreeAddMagma.pairMaxLength q <
      (M + 2) ^ FreeAddMagma.pairMaxLength p := by
  have hp_ge2 : 2 ≤ FreeAddMagma.pairMaxLength p := by
    rw [FreeAddMagma.indecSet_prod] at hp
    have h1 : 1 < p.1.length := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt p.1.length_pos) with h | h
      · obtain ⟨a, ha⟩ := FreeAddMagma.length_eq_one_iff.mp h.symm
        exact (hp (Or.inl ⟨⟨a, ha.symm⟩, trivial⟩)).elim
      · exact h
    simp only [FreeAddMagma.pairMaxLength_def]; exact le_max_of_le_left h1
  let k := FreeAddMagma.pairMaxLength p - 1
  have hk : FreeAddMagma.pairMaxLength p = k + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hq_le (q) (hq : q ∈ FreeAddMagma.pairSupportFinset p) :
      (M + 2) ^ FreeAddMagma.pairMaxLength q ≤ (M + 2) ^ k :=
    Nat.pow_le_pow_right (by omega) <| by
      have := FreeAddMagma.pairMaxLength_lt_of_notMem_indecSet hp
        (FreeAddMagma.mem_pairSupportFinset.mp hq); omega
  have hsum_le : ∑ q ∈ FreeAddMagma.pairSupportFinset p, (M + 2) ^ FreeAddMagma.pairMaxLength q ≤
      (FreeAddMagma.pairSupportFinset p).card * (M + 2) ^ k :=
    (Finset.sum_le_sum hq_le).trans (by simp [Finset.sum_const, smul_eq_mul])
  have hcard : (FreeAddMagma.pairSupportFinset p).card ≤ M :=
    (FreeAddMagma.card_pairSupportFinset_le p).1.trans
      ((le_max_left _ _).trans (by simpa [FreeAddMagma.pairMaxLength_def] using hle))
  refine hsum_le.trans_lt ((Nat.mul_le_mul_right _ hcard).trans_lt ?_)
  rw [hk, pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

private lemma sum_biUnion_le {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (f : ι → Finset κ)
    (g : κ → ℕ) : ∑ x ∈ S.biUnion f, g x ≤ ∑ i ∈ S, ∑ x ∈ f i, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert _ _ has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (sum_union_le_nat _ _ g).trans (Nat.add_le_add_left ih _)

/-- Step `(I)` preserves the length bound `P.alpha ≤ M` and strictly decreases `weight₁ M P`. -/
theorem mkStepI_decreases [DecidableEq α] {P : FinPres α} {M : ℕ} (hM : P.alpha ≤ M)
    {p : FreeAddMagma α × FreeAddMagma α} (hp : p ∈ P.rels)
    (hnot : p ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α)) :
    (mkStepI P).alpha ≤ M ∧ weight₁ M (mkStepI P) < weight₁ M P := by
  refine ⟨Finset.sup_le fun q hq ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
    exact (FreeAddMagma.pairMaxLength_le_of_mem_pairSupport
      (FreeAddMagma.mem_pairSupportFinset.mp hqr)).trans
      ((Finset.le_sup (f := FreeAddMagma.pairMaxLength) hr).trans hM)
  · have hle_all (r) (hr : r ∈ P.rels) :
        ∑ q ∈ FreeAddMagma.pairSupportFinset r, (M + 2) ^ FreeAddMagma.pairMaxLength q ≤
          (M + 2) ^ FreeAddMagma.pairMaxLength r := by
      by_cases hri : r ∈ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α)
      · have hs : FreeAddMagma.pairSupportFinset r = {r} := by
          rw [← Finset.coe_inj, FreeAddMagma.coe_pairSupportFinset, Finset.coe_singleton]
          exact FreeAddMagma.pairSupport_eq_singleton_of_mem_indecSet hri
        rw [hs, Finset.sum_singleton]
      · exact (sum_pairSupportFinset_lt hri
          ((Finset.le_sup (f := FreeAddMagma.pairMaxLength) hr).trans hM)).le
    refine (sum_biUnion_le P.rels FreeAddMagma.pairSupportFinset _).trans_lt ?_
    rw [weight₁, ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
    exact Nat.add_lt_add_of_lt_of_le
      (sum_pairSupportFinset_lt hnot
        ((Finset.le_sup (f := FreeAddMagma.pairMaxLength) hp).trans hM))
      (Finset.sum_le_sum fun r hr ↦ hle_all r (Finset.mem_of_mem_erase hr))

private lemma mkStep_replace_decreases [DecidableEq α] {P Q : FinPres α} {M : ℕ} (hM : P.alpha ≤ M)
    {p r : FreeAddMagma α × FreeAddMagma α} (hp : p ∈ P.rels)
    (hr : r ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α))
    (hmax : FreeAddMagma.pairMaxLength r = FreeAddMagma.pairMaxLength p)
    (hrels : Q.rels = P.rels.erase p ∪ FreeAddMagma.pairSupportFinset r) :
    Q.alpha ≤ M ∧ weight₁ M Q < weight₁ M P := by
  have hle_r : FreeAddMagma.pairMaxLength r ≤ M :=
    hmax ▸ (Finset.le_sup (f := FreeAddMagma.pairMaxLength) hp).trans hM
  refine ⟨Finset.sup_le fun q hq ↦ (Finset.mem_union.mp (hrels ▸ hq)).elim
      (fun h ↦ (Finset.le_sup (f := FreeAddMagma.pairMaxLength)
        (Finset.mem_of_mem_erase h)).trans hM)
      (fun h ↦ (FreeAddMagma.pairMaxLength_le_of_mem_pairSupport
        (FreeAddMagma.mem_pairSupportFinset.mp h)).trans hle_r), ?_⟩
  have hlt := sum_pairSupportFinset_lt hr hle_r; rw [hmax] at hlt
  rw [weight₁, weight₁, hrels]
  refine (sum_union_le_nat _ _ _).trans_lt (lt_of_lt_of_le (Nat.add_lt_add_left hlt _) ?_)
  rw [Nat.add_comm]
  exact (Finset.add_sum_erase P.rels (fun q ↦ (M + 2) ^ FreeAddMagma.pairMaxLength q) hp).le

private lemma notMem_indecSet_of_lengths {x y : FreeAddMagma α} (hx : 1 < x.length)
    (hy : 1 < y.length) : (x, y) ∉ AddMagma.indecSet (FreeAddMagma α × FreeAddMagma α) := by
  rw [FreeAddMagma.indecSet_prod]; rintro (⟨⟨_, hc⟩, -⟩ | ⟨-, ⟨_, hc⟩⟩) <;>
    (have := congrArg FreeAddMagma.length hc; simp [FreeAddMagma.length] at this; omega)

/-- Step `(II)` preserves `P.alpha ≤ M` and strictly decreases `weight₁ M P` when
`y.length ≤ y'.length`. -/
theorem mkStepII_decreases [DecidableEq α] {P : FinPres α} {M : ℕ} (hM : P.alpha ≤ M)
    {a : α} {y y' : FreeAddMagma α} (hy : (.of a, y) ∈ P.rels) (hy' : (.of a, y') ∈ P.rels)
    (hyl : 1 < y.length) (hy'l : 1 < y'.length) (hley : y.length ≤ y'.length) :
    (mkStepII P a y y' hy hy').alpha ≤ M ∧
      weight₁ M (mkStepII P a y y' hy hy') < weight₁ M P :=
  mkStep_replace_decreases hM hy' (notMem_indecSet_of_lengths hyl hy'l)
    (by simp only [FreeAddMagma.pairMaxLength_mk, FreeAddMagma.length]; omega) rfl

/-- Step `(III)` preserves `P.alpha ≤ M` and strictly decreases `weight₁ M P` when
`x.length ≤ x'.length`. -/
theorem mkStepIII_decreases [DecidableEq α] {P : FinPres α} {M : ℕ} (hM : P.alpha ≤ M)
    {b : α} {x x' : FreeAddMagma α} (hx : (x, .of b) ∈ P.rels) (hx' : (x', .of b) ∈ P.rels)
    (hxl : 1 < x.length) (hx'l : 1 < x'.length) (hlex : x.length ≤ x'.length) :
    (mkStepIII P b x x' hx hx').alpha ≤ M ∧
      weight₁ M (mkStepIII P b x x' hx hx') < weight₁ M P :=
  mkStep_replace_decreases hM hx' (notMem_indecSet_of_lengths hxl hx'l)
    (by simp only [FreeAddMagma.pairMaxLength_mk, FreeAddMagma.length]; omega) rfl

/-- Lemma 7.9 (repaired proof): every finite presentation reduces under `Step₁` to a firstly
irreducible finite presentation. -/
theorem exists_refTransGen_step1_isFirstlyIrreducible [DecidableEq α] (P : FinPres α) :
    ∃ P' : FinPres α, Relation.ReflTransGen Step₁ P P' ∧ P'.IsFirstlyIrreducible := by
  classical
  let M := P.alpha
  have hmain (w : ℕ) : ∀ Q : FinPres α, Q.alpha ≤ M → weight₁ M Q = w →
      ∃ P' : FinPres α, Relation.ReflTransGen Step₁ Q P' ∧ P'.IsFirstlyIrreducible := by
    refine Nat.strong_induction_on w fun w ih Q hQM hQw ↦ ?_
    by_cases hirr : Q.IsFirstlyIrreducible
    · exact ⟨Q, .refl, hirr⟩
    · rw [isFirstlyIrreducible_iff] at hirr; simp only [not_and_or, not_forall] at hirr
      have go (Q' : FinPres α) (hs : Step₁ Q Q') (hd : Q'.alpha ≤ M ∧ weight₁ M Q' < weight₁ M Q) :
          ∃ P', Relation.ReflTransGen Step₁ Q P' ∧ P'.IsFirstlyIrreducible :=
        let ⟨P', hp, hi⟩ := ih _ (hQw ▸ hd.2) _ hd.1 rfl; ⟨P', .head hs hp, hi⟩
      rcases hirr with ⟨p, hp, hnot⟩ | ⟨a, y, y', hyl, hy'l, hy, hy', hne⟩ |
          ⟨b, x, x', hxl, hx'l, hx, hx', hne⟩
      · exact go (mkStepI Q) (Or.inl ⟨⟨p, hp, hnot⟩, rfl, rfl⟩) (mkStepI_decreases hQM hp hnot)
      · have goII {u u'} (hu : (.of a, u) ∈ Q.rels) (hu' : (.of a, u') ∈ Q.rels)
            (hul : 1 < u.length) (hu'l : 1 < u'.length) (hne' : u ≠ u')
            (hle : u.length ≤ u'.length) :=
          go (mkStepII Q a u u' hu hu') (Or.inr (Or.inl ⟨a, Q.varSet_subset (.of a, u) hu a
            (Or.inl rfl), u, u', hul, hu'l, hne', hu, hu', rfl, rfl⟩))
            (mkStepII_decreases hQM hu hu' hul hu'l hle)
        exact (le_total y.length y'.length).elim
          (goII hy hy' hyl hy'l hne) (goII hy' hy hy'l hyl (Ne.symm hne))
      · have goIII {u u'} (hu : (u, .of b) ∈ Q.rels) (hu' : (u', .of b) ∈ Q.rels)
            (hul : 1 < u.length) (hu'l : 1 < u'.length) (hne' : u ≠ u')
            (hle : u.length ≤ u'.length) :=
          go (mkStepIII Q b u u' hu hu') (Or.inr (Or.inr ⟨b, Q.varSet_subset (u, .of b) hu b
            (Or.inr rfl), u, u', hul, hu'l, hne', hu, hu', rfl, rfl⟩))
            (mkStepIII_decreases hQM hu hu' hul hu'l hle)
        exact (le_total x.length x'.length).elim
          (goIII hx hx' hxl hx'l hne) (goIII hx' hx hx'l hxl (Ne.symm hne))
  exact hmain (weight₁ M P) P le_rfl rfl

end Lemma79

/-! ### 4. Irreparable Source Erratum: Disproof of Lemma 7.10 -/

section Lemma710
variable {α : Type u}

/-- $\beta_1(P) = |A|$ in the termination argument of Lemma 7.10. -/
def beta1 (P : FinPres α) : ℕ := P.gens.card
/-- $\beta_2(P) = |R|$ in the termination argument of Lemma 7.10. -/
def beta2 (P : FinPres α) : ℕ := P.rels.card
/-- $\beta_3(P) = |R \cap (\mathbb{M}_A \times A)|$ in Lemma 7.10. -/
def beta3 [DecidableEq α] (P : FinPres α) : ℕ :=
  (P.rels.filter fun p ↦ p.2 ∈ P.gens.image _root_.FreeAddMagma.of).card
/-- $\beta_4(P) = |\Delta(A) \setminus (\Delta(A) \cap R)|$ in Lemma 7.10. -/
def beta4 [DecidableEq α] (P : FinPres α) : ℕ :=
  ((P.gens.image fun a ↦ (_root_.FreeAddMagma.of a, _root_.FreeAddMagma.of a)) \ P.rels).card
/-- Combined termination measure $\beta(P) = \beta_1 + \beta_2 + \beta_3 + \beta_4$. -/
def beta [DecidableEq α] (P : FinPres α) : ℕ := P.beta1 + P.beta2 + P.beta3 + P.beta4

lemma beta1_def (P : FinPres α) : beta1 P = P.gens.card := by rfl
lemma beta2_def (P : FinPres α) : beta2 P = P.rels.card := by rfl
lemma beta3_def [DecidableEq α] (P : FinPres α) :
    beta3 P = (P.rels.filter fun p ↦ p.2 ∈ P.gens.image _root_.FreeAddMagma.of).card := by rfl
lemma beta4_def [DecidableEq α] (P : FinPres α) : beta4 P =
    ((P.gens.image fun a ↦ (_root_.FreeAddMagma.of a, _root_.FreeAddMagma.of a)) \ P.rels).card :=
  by rfl
lemma beta_def [DecidableEq α] (P : FinPres α) :
    beta P = P.beta1 + P.beta2 + P.beta3 + P.beta4 := by rfl

/-- Refutation of Lemma 7.10's measure claim: step `(V)` can strictly increase `beta`. -/
theorem not_beta_lt_of_stepV :
    ¬ ∀ {β : Type} [DecidableEq β] (P P' : FinPres β), StepV P P' → P'.beta < P.beta := by
  intro H
  let P : FinPres (Fin 1) := ⟨{0}, ∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  have hlt := H P (mkStepV P 0 (by simp [P])) ⟨0, by simp [P], fun _ ↦ Finset.notMem_empty _,
    Finset.notMem_empty _, rfl, rfl⟩
  have hb : P.beta = 2 := by simp [beta, beta1, beta2, beta3, beta4, P]
  have hb' : (mkStepV P 0 (by simp [P])).beta = 3 := by
    simp [beta, beta1, beta2, beta3, beta4, mkStepV, P, Finset.filter_singleton]
  omega

/-- Two-generator presentation $\langle 0, 1 \mid 0 \approx 1 + 1 \rangle$ refuting Lemma 7.10. -/
def erratum710Witness : FinPres (Fin 2) :=
  ⟨Finset.univ, {(.of 0, .of 1 + .of 1)}, fun _ _ _ _ ↦ Finset.mem_univ _⟩

/-- `erratum710Witness` is firstly irreducible. -/
theorem isFirstlyIrreducible_erratum710Witness : erratum710Witness.IsFirstlyIrreducible := by
  rw [isFirstlyIrreducible_iff]
  refine ⟨fun p hp ↦ ?_, fun a y y' _ _ h₁ h₂ ↦ ?_, fun b x x' _ _ h₁ _ ↦ ?_⟩
  · rw [erratum710Witness, Finset.mem_singleton] at hp; subst hp
    rw [FreeAddMagma.indecSet_prod]; exact Or.inl ⟨⟨0, rfl⟩, trivial⟩
  · simp only [erratum710Witness, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · simp only [erratum710Witness, Finset.mem_singleton, Prod.mk.injEq] at h₁
    exact (FreeAddMagma.of_ne_add _ _ _ h₁.2).elim

private def errQ1 : FinPres (Fin 2) :=
  ⟨Finset.univ, {(.of 0, .of 1 + .of 1), (.of 1, .of 1)}, fun _ _ _ _ ↦ Finset.mem_univ _⟩
private def errQ2 : FinPres (Fin 2) :=
  ⟨{1}, {(.of 1 + .of 1, .of 1 + .of 1)}, fun p hp x hx ↦ by
    rw [Finset.mem_singleton] at hp; subst hp; simp [FreeAddMagma.varSet_of] at hx; simp [hx]⟩
private def errQ3 : FinPres (Fin 2) :=
  ⟨{1}, {(.of 1 + .of 1, .of 1 + .of 1), (.of 1, .of 1)}, fun p hp x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [FreeAddMagma.varSet_of] at hx <;> simp [hx]⟩

/-- `erratum710Witness` admits a `Step₂` step (non-vacuity). -/
theorem exists_step2_erratum710Witness : ∃ P₁ : FinPres (Fin 2), Step₂ erratum710Witness P₁ := by
  refine ⟨mkStepV erratum710Witness 1 (Finset.mem_univ 1),
    Or.inr (Or.inl ⟨1, Finset.mem_univ 1, fun y hy ↦ ?_, fun hy ↦ ?_, rfl, rfl⟩)⟩ <;>
    (simp only [erratum710Witness, Finset.mem_singleton, Prod.mk.injEq] at hy
     exact absurd (FreeAddMagma.of_injective hy.1) (by decide))

private lemma substGen_fin2_011 :
    FreeAddMagma.substGen (0 : Fin 2) (.of 1 + .of 1) (.of 1 + .of 1) = .of 1 + .of 1 := by
  simp [FreeAddMagma.substGen_add, FreeAddMagma.substGen_of_ne]

private lemma errQ_not_stepVI {P P' : FinPres (Fin 2)}
    (hsub : ∀ p ∈ P.rels, p = (.of 0, .of 1 + .of 1) ∨ p = (.of 1, .of 1) ∨
      p = (.of 1 + .of 1, .of 1 + .of 1)) : ¬ StepVI P P' := by
  rintro ⟨a, a', y, hne, h1, h2, -⟩
  rcases hsub _ h1 with h1' | h1' | h1' <;> rcases hsub _ h2 with h2' | h2' | h2' <;>
    simp only [Prod.mk.injEq] at h1' h2' <;>
    first | exact hne (FreeAddMagma.of_injective (h1'.1.trans h2'.1.symm)) |
      exact FreeAddMagma.add_ne_of _ _ _ (h1'.2.symm.trans h2'.2) |
      exact FreeAddMagma.of_ne_add _ _ _ (h1'.2.symm.trans h2'.2) |
      exact FreeAddMagma.of_ne_add _ _ _ h1'.1 | exact FreeAddMagma.of_ne_add _ _ _ h2'.1

private lemma step2_errQ_closed {P P' : FinPres (Fin 2)}
    (hP : P = erratum710Witness ∨ P = errQ1 ∨ P = errQ2 ∨ P = errQ3) (hstep : Step₂ P P') :
    P' = erratum710Witness ∨ P' = errQ1 ∨ P' = errQ2 ∨ P' = errQ3 := by
  have hsub : ∀ p ∈ P.rels, p = (.of 0, .of 1 + .of 1) ∨ p = (.of 1, .of 1) ∨
      p = (.of 1 + .of 1, .of 1 + .of 1) := fun p hp ↦ by
    rcases hP with rfl | rfl | rfl | rfl <;>
      simp only [erratum710Witness, errQ1, errQ2, errQ3, Finset.mem_insert,
        Finset.mem_singleton] at hp <;> tauto
  rcases hstep with ⟨p, hp, hlt, hgens, hrels⟩ | ⟨a, ha, hno, -, hgens, hrels⟩ | hVI |
      ⟨a, y, hya, hy, _, hgens, hrels⟩
  · rcases hsub p hp with rfl | rfl | rfl
    · simp [FreeAddMagma.length] at hlt
    · simp [FreeAddMagma.length] at hlt
    · have hEq : P' = P := FinPres.ext hgens (hrels.trans (Finset.insert_erase hp))
      exact hEq ▸ hP
  · rcases hP with rfl | rfl | rfl | rfl <;> fin_cases a
    · exact (hno (.of 1 + .of 1) (by simp [erratum710Witness])).elim
    · exact Or.inr (Or.inl (FinPres.ext hgens (hrels.trans (Finset.pair_comm _ _))))
    · exact (hno (.of 1 + .of 1) (by simp [errQ1])).elim
    · exact (hno (.of 1) (by simp [errQ1])).elim
    · exact absurd ha (by decide)
    · exact Or.inr (Or.inr (Or.inr (FinPres.ext hgens (hrels.trans (Finset.pair_comm _ _)))))
    · exact absurd ha (by decide)
    · exact (hno (.of 1) (by simp [errQ3])).elim
  · exact (errQ_not_stepVI hsub hVI).elim
  · rcases hP with rfl | rfl | rfl | rfl
    · simp only [erratum710Witness, Finset.mem_singleton, Prod.mk.injEq] at hy
      obtain rfl := FreeAddMagma.of_injective hy.1; obtain ⟨-, rfl⟩ := hy
      refine Or.inr (Or.inr (Or.inl (FinPres.ext ?_ ?_)))
      · rw [hgens]; ext x; fin_cases x <;> decide
      · rw [hrels, erratum710Witness, errQ2, Finset.image_singleton,
          FreeAddMagma.substGenProd_mk, FreeAddMagma.substGen_of_self, substGen_fin2_011]
    · simp only [errQ1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
      rcases hy with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> obtain rfl := FreeAddMagma.of_injective h1
      · refine Or.inr (Or.inr (Or.inr (FinPres.ext ?_ ?_)))
        · rw [hgens]; ext x; fin_cases x <;> decide
        · rw [hrels, errQ1, errQ3, Finset.image_insert, Finset.image_singleton,
            FreeAddMagma.substGenProd_mk, FreeAddMagma.substGenProd_mk,
            FreeAddMagma.substGen_of_self, substGen_fin2_011,
            FreeAddMagma.substGen_of_ne _ (by decide)]
      · simp [FreeAddMagma.varSet_of] at hya
    · simp only [errQ2, Finset.mem_singleton, Prod.mk.injEq] at hy
      exact (FreeAddMagma.of_ne_add _ _ _ hy.1).elim
    · simp only [errQ3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
      rcases hy with ⟨h1, -⟩ | ⟨h1, rfl⟩
      · exact (FreeAddMagma.of_ne_add _ _ _ h1).elim
      · obtain rfl := FreeAddMagma.of_injective h1; simp [FreeAddMagma.varSet_of] at hya

private lemma not_isIrreducible_errQ {P : FinPres (Fin 2)}
    (hP : P = erratum710Witness ∨ P = errQ1 ∨ P = errQ2 ∨ P = errQ3) : ¬ P.IsIrreducible := by
  intro ⟨h1, h2⟩
  rcases hP with rfl | rfl | rfl | rfl
  · obtain ⟨P₁, hstep⟩ := exists_step2_erratum710Witness; exact h2 P₁ hstep
  · refine h2 errQ3 (Or.inr (Or.inr (Or.inr ⟨0, .of 1 + .of 1, by simp [FreeAddMagma.varSet_of],
      by simp [errQ1], fun y' hy' ↦ ?_, by ext a; fin_cases a <;> simp [errQ1, errQ3], ?_⟩)))
    · simp only [errQ1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy'
      rcases hy' with ⟨_, rfl⟩ | ⟨h01, _⟩
      exacts [rfl, absurd (FreeAddMagma.of_injective h01) (by decide)]
    · rw [errQ1, errQ3, Finset.image_insert, Finset.image_singleton, FreeAddMagma.substGenProd_mk,
        FreeAddMagma.substGenProd_mk, FreeAddMagma.substGen_of_self, substGen_fin2_011,
        FreeAddMagma.substGen_of_ne _ (by decide)]
  · have h := ((isFirstlyIrreducible_iff errQ2).mp h1).1 (.of 1 + .of 1, .of 1 + .of 1)
      (by simp [errQ2])
    rw [FreeAddMagma.indecSet_prod] at h
    rcases h with ⟨⟨_, h'⟩, -⟩ | ⟨-, ⟨_, h'⟩⟩ <;> exact FreeAddMagma.of_ne_add _ _ _ h'
  · have h := ((isFirstlyIrreducible_iff errQ3).mp h1).1 (.of 1 + .of 1, .of 1 + .of 1)
      (by simp [errQ3])
    rw [FreeAddMagma.indecSet_prod] at h
    rcases h with ⟨⟨_, h'⟩, -⟩ | ⟨-, ⟨_, h'⟩⟩ <;> exact FreeAddMagma.of_ne_add _ _ _ h'

/-- Irreparable refutation of Lemma 7.10: `erratum710Witness` is firstly irreducible, admits a
`Step₂` transition, yet no presentation reachable from it via `Step₂` is irreducible. -/
theorem exists_firstlyIrreducible_forall_step2_not_isIrreducible :
    ∃ P₀ : FinPres (Fin 2), P₀.IsFirstlyIrreducible ∧ (∃ P₁, Step₂ P₀ P₁) ∧
      ∀ P', Relation.ReflTransGen Step₂ P₀ P' → ¬ P'.IsIrreducible := by
  refine ⟨erratum710Witness, isFirstlyIrreducible_erratum710Witness,
    exists_step2_erratum710Witness, fun P' hpath ↦ not_isIrreducible_errQ ?_⟩
  induction hpath with
  | refl => exact Or.inl rfl | tail _ hstep ih => exact step2_errQ_closed ih hstep

/-- Direct universal refutation of Lemma 7.10: not every firstly irreducible finite presentation is
secondly irreducible or reduces via `Step₂` to an irreducible presentation. -/
theorem not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible :
    ¬ ∀ {β : Type} [DecidableEq β] (P : FinPres β),
      P.IsFirstlyIrreducible → P.IsSecondlyIrreducible ∨
        ∃ P', Relation.ReflTransGen Step₂ P P' ∧ P'.IsIrreducible := by
  intro H
  obtain ⟨P₀, h1, ⟨P₁, hstep⟩, hno⟩ := exists_firstlyIrreducible_forall_step2_not_isIrreducible
  rcases H P₀ h1 with h2 | ⟨P', hpath, hirr⟩
  · exact h2 P₁ hstep
  · exact hno P' hpath hirr

/-- Standing-hypothesis non-vacuity of Lemma 7.10: the firstly irreducible presentation
`⟨{0} | ∅⟩` on `Fin 1` reduces in one `Step₂` (`StepV`) transition to the irreducible presentation
`⟨{0} | {(0, 0)}⟩`. -/
theorem exists_nonvacuous_firstlyIrreducible_step2_isIrreducible :
    ∃ P P' : FinPres (Fin 1),
      P.IsFirstlyIrreducible ∧ Relation.ReflTransGen Step₂ P P' ∧ P'.IsIrreducible := by
  let P : FinPres (Fin 1) := ⟨{0}, ∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  let P' : FinPres (Fin 1) := mkStepV P 0 (Finset.mem_singleton_self 0)
  have h1 : P.IsFirstlyIrreducible := (isFirstlyIrreducible_iff P).mpr
    ⟨fun _ hp ↦ (Finset.notMem_empty _ hp).elim,
      fun _ _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
  have hstep : Step₂ P P' := Or.inr (Or.inl ⟨0, Finset.mem_singleton_self 0,
    fun _ hp ↦ Finset.notMem_empty _ hp, Finset.notMem_empty _, rfl, rfl⟩)
  have h1' : P'.IsFirstlyIrreducible := (isFirstlyIrreducible_iff P').mpr
    ⟨fun p hp ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at hp
      subst hp; rw [FreeAddMagma.indecSet_prod]; exact Or.inl ⟨⟨0, rfl⟩, trivial⟩,
    fun a y y' hy _ h₁ _ ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at h₁
      have := congrArg FreeAddMagma.length (Prod.mk.inj h₁).2
      simp [FreeAddMagma.length] at this; omega,
    fun b x x' hx _ h₁ _ ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at h₁
      have := congrArg FreeAddMagma.length (Prod.mk.inj h₁).1
      simp [FreeAddMagma.length] at this; omega⟩
  have h2' : P'.IsSecondlyIrreducible := (isSecondlyIrreducible_iff P').mpr
    ⟨fun p hp ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at hp
      subst hp; rfl,
    fun a ha ↦ by
      rw [show P'.gens = {0} from rfl, Finset.mem_singleton] at ha; subst ha
      exact ⟨.of 0, Finset.mem_singleton_self _⟩,
    fun a a' y h₁ h₂ ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at h₁ h₂
      exact FreeAddMagma.of_injective ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm),
    fun a y hy _ ↦ by
      rw [show P'.rels = {(.of 0, .of 0)} from rfl, Finset.mem_singleton] at hy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hy
      rw [FreeAddMagma.of_injective h1, h2]; exact Set.mem_singleton 0⟩
  exact ⟨P, P', h1, Relation.ReflTransGen.single hstep, ⟨h1', h2'⟩⟩

/-- Irreducible presentation whose relations fail to form a partial function on generators. -/
def erratumIsGraphWitness : FinPres (Fin 2) :=
  ⟨Finset.univ, {(.of 0, .of 1), (.of 0, .of 0 + .of 0), (.of 1, .of 1 + .of 1)},
    fun _ _ _ _ ↦ Finset.mem_univ _⟩

/-- `erratumIsGraphWitness` is irreducible yet contains two distinct pairs with left side `.of 0`.
-/
theorem not_isGraph_of_isIrreducible :
    ∃ (P : FinPres (Fin 2)) (a : Fin 2) (y y' : FreeAddMagma (Fin 2)),
      P.IsIrreducible ∧ (.of a, y) ∈ P.rels ∧ (.of a, y') ∈ P.rels ∧ y ≠ y' := by
  refine ⟨erratumIsGraphWitness, 0, .of 1, .of 0 + .of 0, ⟨?_, ?_⟩,
    by simp [erratumIsGraphWitness], by simp [erratumIsGraphWitness],
    FreeAddMagma.of_ne_add _ _ _⟩
  · rw [isFirstlyIrreducible_iff]
    refine ⟨fun p hp ↦ ?_, fun a y y' hy hy' h₁ h₂ ↦ ?_, fun b x x' _ _ h₁ _ ↦ ?_⟩
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [FreeAddMagma.indecSet_prod]
      rcases hp with rfl | rfl | rfl <;> exact Or.inl ⟨⟨_, rfl⟩, trivial⟩
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        rcases h₂ with ⟨_, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
        first | (simp only [FreeAddMagma.length] at hy; omega) |
          (simp only [FreeAddMagma.length] at hy'; omega) | rfl |
          exact absurd (FreeAddMagma.of_injective (h1.symm.trans h2)) (by decide)
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h₁
      rcases h₁ with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        (have := congrArg FreeAddMagma.length h1; simp [FreeAddMagma.length] at this; omega)
  · rw [isSecondlyIrreducible_iff]
    refine ⟨fun p hp ↦ ?_, fun a _ ↦ ?_, fun a a' y h₁ h₂ ↦ ?_, fun a y hy huniq ↦ ?_⟩
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    · fin_cases a <;>
        [exact ⟨.of 1, by simp [erratumIsGraphWitness]⟩;
          exact ⟨.of 1 + .of 1, by simp [erratumIsGraphWitness]⟩]
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
        rcases h₂ with ⟨ha', hEq⟩ | ⟨ha', hEq⟩ | ⟨ha', hEq⟩ <;>
        first | exact FreeAddMagma.of_injective (ha.trans ha'.symm) |
          exact (FreeAddMagma.of_ne_add _ _ _ hEq).elim |
          exact (FreeAddMagma.add_ne_of _ _ _ hEq).elim |
          exact absurd (FreeAddMagma.of_injective (FreeAddMagma.add_eq_add_iff.mp hEq).1)
            (by decide)
    · simp only [erratumIsGraphWitness, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hy
      rcases hy with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
        obtain rfl := FreeAddMagma.of_injective ha
      · exact absurd (huniq (.of 0 + .of 0) (by simp [erratumIsGraphWitness]))
          (FreeAddMagma.add_ne_of _ _ _)
      all_goals simp [FreeAddMagma.varSet_add]

end Lemma710
end FinPres

end Papers.arxiv_2407_17698

