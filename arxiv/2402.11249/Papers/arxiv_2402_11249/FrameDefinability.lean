module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Kozhemiachenko and Liubov
   Vashentseva, "Non-contingecy in a paraconsistent setting", arXiv:2402.11249 (v1),
   https://arxiv.org/abs/2402.11249 (DOI: https://doi.org/10.1093/jigpal/jzac081). Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11249.Defs

/-!
# Frame Definability in $\mathbf{K}^\blacktriangle_\mathbf{FDE}$

Formalization of frame distinguishability, modal correspondence, counterexamples, and
$\mathit{LET}_F$ comparisons for $\mathbf{K}^\blacktriangle_\mathbf{FDE}$
(Section 5 of `main.tex`).

## Main declarations

- `ParaconsistentModal.partialFunctional_distinguishable_uliftUnit`,
  `ParaconsistentModal.partialFunctional_distinguishable_fin2`,
  `ParaconsistentModal.partialFunctional_distinguishable`: distinguishability of partial-functional
  frames via $\blacktriangle p$.
- `ParaconsistentModal.validSequentOnFrame_tri_or_neg_of_isRefl`,
  `ParaconsistentModal.validSequentOnFrame_tri_to_tri_tri_of_isPreorder`,
  `ParaconsistentModal.validSequentOnFrame_nabla_to_tri_tri_of_isSymm_isTrans`,
  `ParaconsistentModal.validSequentOnFrame_nabla_to_tri_of_isPartialFunctional`,
  `ParaconsistentModal.validSequentOnFrame_or_neg_to_tri_of_isCoreflexive`: frame soundness for
  the defining sequents of $\mathbf{T}$, $\mathbf{S4}$, $\mathbf{S5}$, $\mathbf{F}$, and
  $\mathbf{1}$.
- `ParaconsistentModal.definesFrameClass_isRefl`,
  `ParaconsistentModal.definesFrameClass_isPreorder`,
  `ParaconsistentModal.definesFrameClass_isEquiv`,
  `ParaconsistentModal.definesFrameClass_isPartialFunctional`,
  `ParaconsistentModal.isEmpty_iff_validFormulaOnFrame_tri`,
  `ParaconsistentModal.definesFrameClass_isEmpty_twoVar`,
  `ParaconsistentModal.definesFrameClass_isEmpty_nat`,
  `ParaconsistentModal.not_definesFrameClass_isEmpty_of_subsingleton`,
  `ParaconsistentModal.definesFrameClass_isCoreflexive`,
  `ParaconsistentModal.afde_correspondence`,
  `ParaconsistentModal.afde_correspondence_formula_ver`: sequent-definability (and formula
  characterization of $\mathbf{Ver}$) for $\mathbf{T}$, $\mathbf{S4}$, $\mathbf{S5}$, $\mathbf{F}$,
  $\mathbf{Ver}$, and $\mathbf{1}$, plus impossibility when $|\alpha| \le 1$.
- `ParaconsistentModal.trans_counterexample_frame`,
  `ParaconsistentModal.not_defines_trans_tri_to_tri_tri`,
  `ParaconsistentModal.euclidean_counterexample_frame`,
  `ParaconsistentModal.not_defines_euclidean_nabla_to_tri_tri`: counterexamples showing that
  $\blacktriangle p \vdash \blacktriangle\blacktriangle p$ does not define transitivity and
  $\blacktriangledown p \vdash \blacktriangle\blacktriangle p$ does not define Euclideanness.
- `ParaconsistentModal.not_validFormulaOnFrame_of_isRefl`,
  `ParaconsistentModal.not_validSequentOnFrame_var_of_not_mem_vars_of_isRefl`,
  `ParaconsistentModal.not_validFormula_and_var_disjoint_uliftUnit_univ`,
  `ParaconsistentModal.not_validFormula_and_var_disjoint_uliftBool_le`,
  `ParaconsistentModal.not_exists_validFormula_partialOrder`,
  `ParaconsistentModal.not_validSequent_var_disjoint_partialOrder`: failure of valid formulas and
  variable-disjoint sequents $\varphi \vdash q$ on reflexive/partially ordered frames (vs
  $\mathit{LET}_F$).
- `ParaconsistentModal.int_le_isPreorder_nonvacuous`,
  `ParaconsistentModal.int_id_isEquiv_isPartialFunctional_isCoreflexive_nonvacuous`,
  `ParaconsistentModal.int_succ_empty_subid_nonvacuous`: non-vacuity on infinite frames over `ℤ`.

## Source correspondence

- `main.tex` (`\label{sec:framedefinability}`,
  `\label{fig:functionaldistinguishable}`): `partialFunctional_distinguishable_uliftUnit`,
  `partialFunctional_distinguishable_fin2`, `partialFunctional_distinguishable`.
- `main.tex` (`\label{conv:classesofframes}`,
  `\label{AFDEcorrespondence}`): `definesFrameClass_isRefl`, `definesFrameClass_isPreorder`,
  `definesFrameClass_isEquiv`, `definesFrameClass_isPartialFunctional`,
  `isEmpty_iff_validFormulaOnFrame_tri`, `definesFrameClass_isEmpty_twoVar`,
  `definesFrameClass_isEmpty_nat`, `not_definesFrameClass_isEmpty_of_subsingleton`,
  `definesFrameClass_isCoreflexive`, `afde_correspondence`, `afde_correspondence_formula_ver`.
- `main.tex` (`\label{fig:4counterexample}`,
  `\label{fig:5counterexample}`): `trans_counterexample_frame`,
  `not_defines_trans_tri_to_tri_tri`, `euclidean_counterexample_frame`,
  `not_defines_euclidean_nabla_to_tri_tri`.
- `main.tex` (`\label{rem:LETFcomparison2}`,
  `\label{fig:trivialisationcounterexample}`): `not_validFormulaOnFrame_of_isRefl`,
  `not_validSequentOnFrame_var_of_not_mem_vars_of_isRefl`,
  `not_exists_validFormula_partialOrder`, `not_validSequent_var_disjoint_partialOrder`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

namespace ParaconsistentModal

section PartialFunctionalDistinguishability
universe u w
variable {α : Type u}

private theorem validFormulaOnFrame_tri_empty {W : Type w} (φ : TriFormula α) :
    TriFormula.ValidFormulaOnFrame (∅ : SetRel W W) φ.tri := by
  simp only [TriFormula.validFormulaOnFrame_iff, TriFormula.sat_tri, t1_iff, t2_iff,
    Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_self]

private theorem isPartialFunctional_singleton {W : Type w} (a b : W) :
    IsPartialFunctional ({(a, b)} : SetRel W W) := by
  simp only [isPartialFunctional_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rintro _ _ _ ⟨rfl, rfl⟩ ⟨_, rfl⟩; rfl

/-- Two 1-world partial-functional frames `(ULift.{w} Unit, ∅)` and
`(ULift.{w} Unit, Set.univ)` are distinguished by $\blacktriangle p$. -/
theorem partialFunctional_distinguishable_uliftUnit (a : α) :
    IsPartialFunctional (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) ∧
    IsPartialFunctional (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) ∧
    TriFormula.ValidFormulaOnFrame (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) (.tri (.var a)) ∧
    ¬ TriFormula.ValidFormulaOnFrame (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
      (.tri (.var a)) := by
  refine ⟨by simp, by simp, validFormulaOnFrame_tri_empty (.var a), fun h ↦ ?_⟩
  have h0 := (TriFormula.sat_tri.mp (h (fun _ ↦ ∅) (fun _ ↦ ∅) (ULift.up ()))).2
  simp only [t2_iff, TriFormula.sat_var, TriFormula.fals_var, Set.mem_empty_iff_false,
    or_self] at h0
  exact h0 (Set.mem_univ (ULift.up (), ULift.up ()))

/-- Two partial-functional frames on `Fin 2` (`∅` and `{(0, 1)}`) are distinguished by
$\blacktriangle p$. -/
theorem partialFunctional_distinguishable_fin2 (a : α) :
    IsPartialFunctional (∅ : SetRel (Fin 2) (Fin 2)) ∧
    IsPartialFunctional ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2)) ∧
    TriFormula.ValidFormulaOnFrame (∅ : SetRel (Fin 2) (Fin 2)) (.tri (.var a)) ∧
    ¬ TriFormula.ValidFormulaOnFrame
      ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2)) (.tri (.var a)) := by
  refine ⟨by simp, isPartialFunctional_singleton (0 : Fin 2) 1,
    validFormulaOnFrame_tri_empty (.var a), fun h ↦ ?_⟩
  have h0 := (TriFormula.sat_tri.mp (h (fun _ ↦ ∅) (fun _ ↦ ∅) 0)).2
  simp only [t2_iff, TriFormula.sat_var, TriFormula.fals_var, Set.mem_empty_iff_false,
    or_self] at h0
  exact h0 (Set.mem_singleton ((0 : Fin 2), (1 : Fin 2)))

/-- There exist nontrivial partial-functional frames in `Type w` distinguished by
$\blacktriangle p$. -/
theorem partialFunctional_distinguishable (a : α) :
    ∃ (W₁ : Type w) (_ : Nontrivial W₁) (W₂ : Type w) (_ : Nontrivial W₂)
      (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂),
      IsPartialFunctional R₁ ∧ IsPartialFunctional R₂ ∧
      TriFormula.ValidFormulaOnFrame R₁ (.tri (.var a)) ∧
      ¬ TriFormula.ValidFormulaOnFrame R₂ (.tri (.var a)) := by
  let W := ULift.{w} (Fin 2)
  let R₂ : SetRel W W := {(ULift.up (0 : Fin 2), ULift.up (1 : Fin 2))}
  have hnt : Nontrivial W :=
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩
  refine ⟨W, hnt, W, hnt, ∅, R₂, by simp, isPartialFunctional_singleton _ _,
    validFormulaOnFrame_tri_empty (.var a), fun h ↦ ?_⟩
  have h0 := (TriFormula.sat_tri.mp (h (fun _ ↦ ∅) (fun _ ↦ ∅) (ULift.up 0))).2
  simp only [t2_iff, TriFormula.sat_var, TriFormula.fals_var, Set.mem_empty_iff_false,
    or_self] at h0
  exact h0 (Set.mem_singleton _)

end PartialFunctionalDistinguishability

section FrameCorrespondence
universe u w
variable {α : Type u}

/-- Soundness of $\blacktriangle(\varphi \lor \neg \varphi) \vdash \varphi \lor \neg \varphi$ on
any reflexive frame. -/
theorem validSequentOnFrame_tri_or_neg_of_isRefl {W : Type w} (R : SetRel W W) [R.IsRefl]
    (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame R ((φ.or φ.neg).tri) (φ.or φ.neg) := by
  intro vPlus vMinus w hsat
  rcases t2_iff.mp (TriFormula.sat_tri.mp hsat).2 (R.refl w) with hsat' | hfals'
  · exact hsat'
  · simp only [TriFormula.fals_or, TriFormula.fals_neg] at hfals'
    exact TriFormula.sat_or.mpr (.inl hfals'.2)

/-- Soundness of $\blacktriangle \varphi \vdash \blacktriangle\blacktriangle \varphi$ on any
preorder frame (reflexive and transitive). -/
theorem validSequentOnFrame_tri_to_tri_tri_of_isPreorder {W : Type w} (R : SetRel W W)
    [R.IsRefl] [R.IsTrans] (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame R φ.tri φ.tri.tri := by
  intro vPlus vMinus w hsat
  obtain ⟨ht1, ht2⟩ := TriFormula.sat_tri.mp hsat
  simp only [t1_iff, t2_iff] at ht1 ht2
  have hsat_succ : ∀ ⦃u : W⦄, (w, u) ∈ R → φ.tri.Sat R vPlus vMinus u := fun u hwu ↦
    TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun _ _ hu₁ hu₂ ↦ ht1 (R.trans hwu hu₁) (R.trans hwu hu₂),
      t2_iff.mpr fun _ hu₁ ↦ ht2 (R.trans hwu hu₁)⟩
  refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ hwu₁ hwu₂ ↦
    ⟨fun _ ↦ hsat_succ hwu₂, fun hf₁ ↦ ?_⟩, t2_iff.mpr fun u hwu ↦ .inl (hsat_succ hwu)⟩
  rcases TriFormula.fals_tri.mp hf₁ with hf | hf | hf
  · obtain ⟨a, b, ha, hb, hPa, hnPb⟩ := f1_iff.mp hf
    exact False.elim (hnPb ((ht1 (R.trans hwu₁ ha) (R.trans hwu₁ hb)).1 hPa))
  · obtain ⟨a, b, ha, hb, hQa, hnQb⟩ := f2_iff.mp hf
    exact False.elim (hnQb ((ht1 (R.trans hwu₁ ha) (R.trans hwu₁ hb)).2 hQa))
  · obtain ⟨a, b, ha, hb, hPa, hQb⟩ := f3_iff.mp hf
    exact TriFormula.fals_tri.mpr (.inr (.inr (f3_iff.mpr ⟨u₂, u₂, R.refl u₂, R.refl u₂,
      (ht1 (R.trans hwu₁ ha) hwu₂).1 hPa, (ht1 (R.trans hwu₁ hb) hwu₂).2 hQb⟩)))

/-- Soundness of $\blacktriangledown \varphi \vdash \blacktriangle\blacktriangle \varphi$ on any
symmetric transitive (hence on any equivalence) frame. -/
theorem validSequentOnFrame_nabla_to_tri_tri_of_isSymm_isTrans {W : Type w} (R : SetRel W W)
    [R.IsSymm] [R.IsTrans] (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame R φ.nabla φ.tri.tri := by
  intro vPlus vMinus w₀ hsat
  have hfals0 : φ.tri.Fals R vPlus vMinus w₀ := TriFormula.sat_nabla.mp hsat
  have hsucc : ∀ ⦃u x : W⦄, (w₀, u) ∈ R → ((w₀, x) ∈ R ↔ (u, x) ∈ R) := fun u x hwu ↦
    ⟨fun hwx ↦ R.trans (R.symm hwu) hwx, fun hux ↦ R.trans hwu hux⟩
  have hsat_iff : ∀ ⦃u : W⦄, (w₀, u) ∈ R →
      (φ.tri.Sat R vPlus vMinus u ↔ φ.tri.Sat R vPlus vMinus w₀) := fun u hwu ↦ by
    simp only [TriFormula.sat_tri, t1_iff, t2_iff]
    exact ⟨fun ⟨ht1, ht2⟩ ↦ ⟨fun a b ha hb ↦ ht1 ((hsucc hwu).mp ha) ((hsucc hwu).mp hb),
        fun a ha ↦ ht2 ((hsucc hwu).mp ha)⟩,
      fun ⟨ht1, ht2⟩ ↦ ⟨fun a b ha hb ↦ ht1 ((hsucc hwu).mpr ha) ((hsucc hwu).mpr hb),
        fun a ha ↦ ht2 ((hsucc hwu).mpr ha)⟩⟩
  have hpair : ∀ ⦃u : W⦄, (w₀, u) ∈ R → ∀ (P : W → W → Prop),
      (∃ a b, (u, a) ∈ R ∧ (u, b) ∈ R ∧ P a b) ↔ (∃ a b, (w₀, a) ∈ R ∧ (w₀, b) ∈ R ∧ P a b) :=
    fun u hwu P ↦ ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, (hsucc hwu).mpr ha, (hsucc hwu).mpr hb, h⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, (hsucc hwu).mp ha, (hsucc hwu).mp hb, h⟩⟩
  have hfals_iff : ∀ ⦃u : W⦄, (w₀, u) ∈ R →
      (φ.tri.Fals R vPlus vMinus u ↔ φ.tri.Fals R vPlus vMinus w₀) := fun u hwu ↦ by
    simp only [TriFormula.fals_tri, f1_iff, f2_iff, f3_iff]
    exact or_congr (hpair hwu _) (or_congr (hpair hwu _) (hpair hwu _))
  refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ⟨fun h ↦
      (hsat_iff hu₂).mpr ((hsat_iff hu₁).mp h), fun h ↦ (hfals_iff hu₂).mpr ((hfals_iff hu₁).mp h)⟩,
    t2_iff.mpr fun u hu ↦ .inr ((hfals_iff hu).mpr hfals0)⟩

/-- Soundness of $\blacktriangledown \varphi \vdash \blacktriangle \varphi$ on any
partial-functional frame. -/
theorem validSequentOnFrame_nabla_to_tri_of_isPartialFunctional {W : Type w} {R : SetRel W W}
    (hF : IsPartialFunctional R) (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame R φ.nabla φ.tri := by
  intro vPlus vMinus w hsat
  rcases TriFormula.fals_tri.mp (TriFormula.sat_nabla.mp hsat) with hf | hf | hf
  · obtain ⟨w₁, w₂, hw₁, hw₂, h1, hn2⟩ := f1_iff.mp hf
    exact False.elim (hn2 ((hF hw₁ hw₂) ▸ h1))
  · obtain ⟨w₁, w₂, hw₁, hw₂, h1, hn2⟩ := f2_iff.mp hf
    exact False.elim (hn2 ((hF hw₁ hw₂) ▸ h1))
  · obtain ⟨w₁, w₂, hw₁, hw₂, hP, hQ⟩ := f3_iff.mp hf
    refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ?_,
      t2_iff.mpr fun u hu ↦ .inl ((hF hw₁ hu) ▸ hP)⟩
    have heq : u₁ = u₂ := (hF hu₁ hw₁).trans (hF hw₁ hu₂)
    subst heq; exact ⟨id, id⟩

/-- Soundness of $\varphi \lor \neg \varphi \vdash \blacktriangle \varphi$ on any coreflexive
frame. -/
theorem validSequentOnFrame_or_neg_to_tri_of_isCoreflexive {W : Type w} {R : SetRel W W}
    (hC : IsCoreflexive R) (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame R (φ.or φ.neg) φ.tri := by
  intro vPlus vMinus w hsat
  have hmem : φ.Sat R vPlus vMinus w ∨ φ.Fals R vPlus vMinus w := by
    simpa only [TriFormula.sat_or, TriFormula.sat_neg] using hsat
  refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ?_,
    t2_iff.mpr fun u hu ↦ (hC hu) ▸ hmem⟩
  have heq : u₁ = u₂ := (hC hu₁).symm.trans (hC hu₂)
  subst heq; exact ⟨id, id⟩

/-- Frame correspondence for $\mathbf{T}$ (reflexive frames): $R$ is reflexive iff
$\blacktriangle(p \lor \neg p) \vdash p \lor \neg p$ is valid on $(W, R)$. -/
theorem definesFrameClass_isRefl (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl)
      {(((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} := by
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hR ↦ @validSequentOnFrame_tri_or_neg_of_isRefl α W R hR (TriFormula.var p),
    fun hval ↦ ⟨fun w ↦ by_contra fun hnw ↦ ?_⟩⟩
  let vPlus : α → Set W := fun _ ↦ {x | (w, x) ∈ R}
  have hpre : (((TriFormula.var p).or (TriFormula.var p).neg).tri).Sat R vPlus (fun _ ↦ ∅) w := by
    refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun w₁ w₂ hw₁ hw₂ ↦ ?_,
      t2_iff.mpr fun w₁ hw₁ ↦ .inl (TriFormula.sat_or.mpr (.inl hw₁))⟩
    simp only [TriFormula.sat_or, TriFormula.sat_var, TriFormula.sat_neg, TriFormula.fals_var,
      TriFormula.fals_or, TriFormula.fals_neg, vPlus, Set.mem_empty_iff_false,
      Set.mem_ofPred_eq, or_false, false_and]
    exact ⟨fun _ ↦ hw₂, False.elim⟩
  have hpost := hval vPlus (fun _ ↦ ∅) w hpre
  simp only [TriFormula.sat_or, TriFormula.sat_var, TriFormula.sat_neg, TriFormula.fals_var,
    vPlus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false] at hpost
  exact hnw hpost

private theorem sat_tri_var_rel_of_empty {W : Type w} (R : SetRel W W) (p : α) (w : W) :
    (TriFormula.var p).tri.Sat R (fun _ ↦ {x | (w, x) ∈ R}) (fun _ ↦ ∅) w := by
  refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ _ hu₂ ↦ ?_, t2_iff.mpr fun u hu ↦ .inl hu⟩
  simp only [TriFormula.sat_var, TriFormula.fals_var, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  exact ⟨fun _ ↦ hu₂, False.elim⟩

/-- Frame correspondence for $\mathbf{S4}$ (reflexive and transitive frames): $R$ is a preorder
iff $\blacktriangle p \vdash \blacktriangle\blacktriangle p$ and
$\blacktriangle(p \lor \neg p) \vdash p \lor \neg p$ are valid on $(W, R)$. -/
theorem definesFrameClass_isPreorder (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsTrans)
      {((TriFormula.var p).tri, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} := by
  have hrefl := definesFrameClass_iff.mp (definesFrameClass_isRefl.{u, w} p)
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hr, htr⟩
    exact ⟨@validSequentOnFrame_tri_to_tri_tri_of_isPreorder α W R hr htr (.var p),
      @validSequentOnFrame_tri_or_neg_of_isRefl α W R hr (.var p)⟩
  · rintro ⟨h4, hT⟩
    have hr : R.IsRefl := (hrefl W R).mpr (by simpa using hT)
    refine ⟨hr, ⟨fun w₀ w₁ w₂ hw₀₁ hw₁₂ ↦ ?_⟩⟩
    have hsat0 := sat_tri_var_rel_of_empty R p w₀
    have ht1_0 := (TriFormula.sat_tri.mp (h4 _ _ w₀ hsat0)).1
    have hsat1 := ((t1_iff.mp ht1_0) (hr.refl w₀) hw₀₁).1 hsat0
    exact (t2_iff.mp (TriFormula.sat_tri.mp hsat1).2 hw₁₂).elim id False.elim

/-- Frame correspondence for $\mathbf{S5}$ (equivalence frames): $R$ is reflexive, symmetric, and
transitive iff $\blacktriangledown p \vdash \blacktriangle\blacktriangle p$ and
$\blacktriangle(p \lor \neg p) \vdash p \lor \neg p$ are valid on $(W, R)$. -/
theorem definesFrameClass_isEquiv (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} := by
  have hrefl := definesFrameClass_iff.mp (definesFrameClass_isRefl.{u, w} p)
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rw [isEquiv_iff_isRefl_isEuclidean]
  constructor
  · intro heq
    have hfull := (isEquiv_iff_isRefl_isEuclidean R).mpr heq
    exact ⟨@validSequentOnFrame_nabla_to_tri_tri_of_isSymm_isTrans α W R
      hfull.2.1 hfull.2.2 (.var p),
      @validSequentOnFrame_tri_or_neg_of_isRefl α W R heq.1 (.var p)⟩
  · rintro ⟨h5, hT⟩
    have hr : R.IsRefl := (hrefl W R).mpr (by simpa using hT)
    refine ⟨hr, SetRel.isEuclidean_iff.mpr fun w₀ w₁ w₂ hw₀₁ hw₀₂ ↦ by_contra fun h12 ↦ ?_⟩
    have hnabla0 : (TriFormula.var p).nabla.Sat R (fun _ ↦ {w | (w₁, w) ∈ R}) (fun _ ↦ ∅) w₀ :=
      TriFormula.sat_nabla.mpr (TriFormula.fals_tri.mpr (.inl (f1_iff.mpr
        ⟨w₁, w₂, hw₀₁, hw₀₂, hr.refl w₁, h12⟩)))
    have ht1_0 := (TriFormula.sat_tri.mp (h5 _ _ w₀ hnabla0)).1
    have hsat0 := ((t1_iff.mp ht1_0) hw₀₁ (hr.refl w₀)).1 (sat_tri_var_rel_of_empty R p w₁)
    exact (t2_iff.mp (TriFormula.sat_tri.mp hsat0).2 hw₀₂).elim h12 id

/-- Frame correspondence for $\mathbf{F}$ (partial-functional frames): $R$ is partial-functional iff
$\blacktriangledown p \vdash \blacktriangle p$ is valid on $(W, R)$. -/
theorem definesFrameClass_isPartialFunctional (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsPartialFunctional R)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri)} := by
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hF ↦ validSequentOnFrame_nabla_to_tri_of_isPartialFunctional hF (.var p),
    fun hval ↦ isPartialFunctional_iff.mpr fun x y z hxy hxz ↦ ?_⟩
  have hnabla : (TriFormula.var p).nabla.Sat R (fun _ ↦ {y}) (fun _ ↦ {z}) x :=
    TriFormula.sat_nabla.mpr (TriFormula.fals_tri.mpr (.inr (.inr (f3_iff.mpr
      ⟨y, z, hxy, hxz, Set.mem_singleton y, Set.mem_singleton z⟩))))
  have ht1 := (TriFormula.sat_tri.mp (hval (fun _ ↦ {y}) (fun _ ↦ {z}) x hnabla)).1
  exact (((t1_iff.mp ht1) hxy hxz).1 (Set.mem_singleton y)).symm

/-- Formula correspondence for $\mathbf{Ver}$ (empty relation): $R = \varnothing$ iff
$\blacktriangle p$ is valid on $(W, R)$. -/
theorem isEmpty_iff_validFormulaOnFrame_tri {W : Type w} (R : SetRel W W) (p : α) :
    R = ∅ ↔ TriFormula.ValidFormulaOnFrame R (TriFormula.var p).tri := by
  refine ⟨fun hR ↦ hR ▸ validFormulaOnFrame_tri_empty (.var p), fun hval ↦ ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hxy
  exact (t2_iff.mp (TriFormula.sat_tri.mp (hval (fun _ ↦ ∅) (fun _ ↦ ∅) x)).2 hxy).elim id id

/-- Two-variable sequent definability of $\mathbf{Ver}$ ($R = \varnothing$): for $p \neq q$,
$\{q \vdash \blacktriangle p\}$ defines the class of empty-relation frames. -/
theorem definesFrameClass_isEmpty_twoVar {p q : α} (hpq : p ≠ q) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R = ∅)
      {(TriFormula.var q, (TriFormula.var p).tri)} := by
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hR ↦ hR ▸ fun _ _ _ _ ↦ validFormulaOnFrame_tri_empty (.var p) _ _ _,
    fun hval ↦ ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hxy
  have ht2 := (TriFormula.sat_tri.mp (hval (fun a ↦ { _u : W | a = q }) (fun _ ↦ ∅) x
    (TriFormula.sat_var.mpr rfl))).2
  exact (t2_iff.mp ht2 hxy).elim (fun h ↦ hpq (Set.mem_ofPred_eq.mp h)) id

/-- Unconditional $\mathbb{N}$-variable sequent definability of $\mathbf{Ver}$ ($R = \varnothing$).
-/
theorem definesFrameClass_isEmpty_nat :
    DefinesFrameClass.{0, w} (fun {W} _ (R : SetRel W W) ↦ R = ∅)
      {(TriFormula.var (1 : ℕ), (TriFormula.var (0 : ℕ)).tri)} :=
  definesFrameClass_isEmpty_twoVar (by decide : (0 : ℕ) ≠ 1)

private theorem false_of_triFormula_isEmpty [IsEmpty α] : TriFormula α → False
  | .var a => IsEmpty.false a
  | .neg φ | .tri φ => false_of_triFormula_isEmpty φ
  | .and φ _ | .or φ _ => false_of_triFormula_isEmpty φ

private theorem sat_and_fals_uliftUnit_univ_of_both {u₀ : ULift.{w} Unit}
    {vPlus vMinus : α → Set (ULift.{w} Unit)}
    (hboth : ∀ a : α, u₀ ∈ vPlus a ∧ u₀ ∈ vMinus a) (ψ : TriFormula α) :
    ψ.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ ∧
    ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ := by
  induction ψ with
  | var a => exact hboth a
  | neg _ ih => simp only [TriFormula.sat_neg, TriFormula.fals_neg]; exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, .inl ih₁.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨.inl ih₁.1, ⟨ih₁.2, ih₂.2⟩⟩
  | tri _ ih =>
    simp only [TriFormula.sat_tri, TriFormula.fals_tri, t1_iff, t2_iff, f3_iff]
    exact ⟨⟨fun u₁ u₂ _ _ ↦ by rw [Subsingleton.elim u₁ u₂]; exact ⟨id, id⟩,
        fun u₁ _ ↦ .inl (Subsingleton.elim u₁ u₀ ▸ ih.1)⟩,
      .inr (.inr ⟨u₀, u₀, trivial, trivial, ih.1, ih.2⟩)⟩

private theorem not_sat_and_not_fals_uliftUnit_univ_of_neither {u₀ : ULift.{w} Unit}
    {vPlus vMinus : α → Set (ULift.{w} Unit)}
    (hneither : ∀ a : α, u₀ ∉ vPlus a ∧ u₀ ∉ vMinus a) (ψ : TriFormula α) :
    ¬ ψ.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ ∧
    ¬ ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ := by
  induction ψ with
  | var a => exact hneither a
  | neg _ ih => simp only [TriFormula.sat_neg, TriFormula.fals_neg]; exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_and, TriFormula.fals_and, not_and, not_or]
    exact ⟨fun h _ ↦ ih₁.1 h, ⟨ih₁.2, ih₂.2⟩⟩
  | or _ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_or, TriFormula.fals_or, not_or, not_and]
    exact ⟨⟨ih₁.1, ih₂.1⟩, fun h _ ↦ ih₁.2 h⟩
  | tri _ ih =>
    simp only [TriFormula.sat_tri, TriFormula.fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
    refine ⟨fun ⟨_, ht2⟩ ↦ (ht2 (Set.mem_univ (u₀, u₀))).elim ih.1 ih.2, ?_⟩
    rintro (⟨w₁, _, _, _, h1, _⟩ | ⟨w₁, _, _, _, h1, _⟩ | ⟨w₁, _, _, _, h1, _⟩)
    exacts [ih.1 (Subsingleton.elim w₁ u₀ ▸ h1), ih.2 (Subsingleton.elim w₁ u₀ ▸ h1),
      ih.1 (Subsingleton.elim w₁ u₀ ▸ h1)]

private theorem sat_fals_uliftUnit_univ_iff_empty_of_classical {u₀ : ULift.{w} Unit}
    {vPlus vMinus : α → Set (ULift.{w} Unit)}
    (hclass : ∀ a : α, u₀ ∈ vPlus a ↔ u₀ ∉ vMinus a) (ψ : TriFormula α) :
    (ψ.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ ↔
      ¬ ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀) ∧
    (ψ.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ ↔
      ψ.Sat (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀) ∧
    (ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀ ↔
      ψ.Fals (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀) := by
  induction ψ with
  | var a => exact ⟨hclass a, Iff.rfl, Iff.rfl⟩
  | neg _ ih =>
    simp only [TriFormula.sat_neg, TriFormula.fals_neg]
    exact ⟨iff_not_comm.mp ih.1, ih.2.2, ih.2.1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_and, TriFormula.fals_and, not_or]
    exact ⟨and_congr ih₁.1 ih₂.1, and_congr ih₁.2.1 ih₂.2.1, or_congr ih₁.2.2 ih₂.2.2⟩
  | or ψ₁ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_or, TriFormula.fals_or, not_and]
    refine ⟨⟨fun h h1 h2 ↦ h.elim (ih₁.1.mp · h1) (ih₂.1.mp · h2), fun h ↦ ?_⟩,
      or_congr ih₁.2.1 ih₂.2.1, and_congr ih₁.2.2 ih₂.2.2⟩
    by_cases hf1 : ψ₁.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) vPlus vMinus u₀
    · exact .inr (ih₂.1.mpr (h hf1))
    · exact .inl (ih₁.1.mpr hf1)
  | tri ψ ih =>
    have hsat_univ : ψ.tri.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        vPlus vMinus u₀ := TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun w₁ w₂ _ _ ↦ by
          rw [Subsingleton.elim w₁ w₂]; exact ⟨id, id⟩,
        t2_iff.mpr fun w₁ _ ↦ by
          rw [Subsingleton.elim w₁ u₀]
          by_cases hf : ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
              vPlus vMinus u₀
          exacts [.inr hf, .inl (ih.1.mpr hf)]⟩
    have hfals_univ : ¬ ψ.tri.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        vPlus vMinus u₀ := by
      simp only [TriFormula.fals_tri, f1_iff, f2_iff, f3_iff]
      rintro (⟨w₁, w₂, _, _, h1, h2⟩ | ⟨w₁, w₂, _, _, h1, h2⟩ | ⟨w₁, w₂, _, _, h1, h2⟩)
      exacts [h2 (Subsingleton.elim w₁ w₂ ▸ h1), h2 (Subsingleton.elim w₁ w₂ ▸ h1),
        (ih.1.mp (Subsingleton.elim w₁ u₀ ▸ h1)) (Subsingleton.elim w₂ u₀ ▸ h2)]
    have hfals_empty : ¬ ψ.tri.Fals (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        vPlus vMinus u₀ := by
      simp only [TriFormula.fals_tri, f1_iff, f2_iff, f3_iff, Set.mem_empty_iff_false,
        false_and, exists_false, or_self, not_false_eq_true]
    exact ⟨iff_of_true hsat_univ hfals_univ,
      iff_of_true hsat_univ (validFormulaOnFrame_tri_empty ψ vPlus vMinus u₀),
      iff_of_false hfals_univ hfals_empty⟩

/-- When `|α| ≤ 1` (`[Subsingleton α]`), no set of sequents can define the class $\mathbf{Ver}$
($R = \varnothing$), because every sequent valid on `(ULift.{w} Unit, ∅)` is also valid on
`(ULift.{w} Unit, Set.univ)`. -/
theorem not_definesFrameClass_isEmpty_of_subsingleton [Subsingleton α]
    (S : Set (TriFormula α × TriFormula α)) :
    ¬ DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R = ∅) S := by
  intro hdef
  have hempty : ∀ s ∈ S,
      TriFormula.ValidSequentOnFrame (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) s.1 s.2 :=
    ((definesFrameClass_iff.mp hdef) (ULift.{w} Unit) ∅).mp rfl
  have huniv : ∀ s ∈ S,
      TriFormula.ValidSequentOnFrame (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        s.1 s.2 := by
    intro s hs vPlus vMinus u₀ hsat
    rcases isEmpty_or_nonempty α with hemp | hne
    · exact False.elim (false_of_triFormula_isEmpty s.1)
    · obtain ⟨a₀⟩ := hne
      by_cases hboth : u₀ ∈ vPlus a₀ ∧ u₀ ∈ vMinus a₀
      · exact (sat_and_fals_uliftUnit_univ_of_both (fun a ↦ Subsingleton.elim a a₀ ▸ hboth) s.2).1
      · by_cases hneither : u₀ ∉ vPlus a₀ ∧ u₀ ∉ vMinus a₀
        · exact False.elim ((not_sat_and_not_fals_uliftUnit_univ_of_neither
            (fun a ↦ Subsingleton.elim a a₀ ▸ hneither) s.1).1 hsat)
        · have hcl : ∀ a : α, u₀ ∈ vPlus a ↔ u₀ ∉ vMinus a := fun a ↦ by
            rw [Subsingleton.elim a a₀]
            exact ⟨fun h1 h2 ↦ hboth ⟨h1, h2⟩, fun hn2 ↦ by_contra fun hn1 ↦ hneither ⟨hn1, hn2⟩⟩
          exact (sat_fals_uliftUnit_univ_iff_empty_of_classical hcl s.2).2.1.mpr
            (hempty s hs vPlus vMinus u₀
              ((sat_fals_uliftUnit_univ_iff_empty_of_classical hcl s.1).2.1.mp hsat))
  have heq : (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)) = ∅ :=
    ((definesFrameClass_iff.mp hdef) (ULift.{w} Unit) Set.univ).mpr huniv
  exact (heq ▸ Set.mem_univ (ULift.up.{w} (), ULift.up.{w} ()) :
    (ULift.up.{w} (), ULift.up.{w} ()) ∈ (∅ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)))

/-- Frame correspondence for $\mathbf{1}$ (coreflexive frames): $R$ is coreflexive iff
$p \lor \neg p \vdash \blacktriangle p$ is valid on $(W, R)$. -/
theorem definesFrameClass_isCoreflexive (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsCoreflexive R)
      {((TriFormula.var p).or (TriFormula.var p).neg, (TriFormula.var p).tri)} := by
  rw [definesFrameClass_iff]
  intro W _ R
  simp only [Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hC ↦ validSequentOnFrame_or_neg_to_tri_of_isCoreflexive hC (.var p),
    fun hval ↦ isCoreflexive_iff.mpr fun x y hxy ↦ ?_⟩
  have hpre : ((TriFormula.var p).or (TriFormula.var p).neg).Sat R (fun _ ↦ {x}) (fun _ ↦ ∅) x :=
    TriFormula.sat_or.mpr (.inl (Set.mem_singleton x))
  have ht2 := (TriFormula.sat_tri.mp (hval (fun _ ↦ {x}) (fun _ ↦ ∅) x hpre)).2
  exact (t2_iff.mp ht2 hxy).elim Eq.symm False.elim

/-- Combined correspondence theorem: all six frame classes $\mathbf{T}$, $\mathbf{S4}$,
$\mathbf{S5}$, $\mathbf{F}$, $\mathbf{Ver}$, and $\mathbf{1}$ are sequent-definable in
$\mathbf{K}^\blacktriangle_\mathbf{FDE}$ whenever there are two distinct variables `p ≠ q`. -/
theorem afde_correspondence {p q : α} (hpq : p ≠ q) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl)
      {(((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsTrans)
      {((TriFormula.var p).tri, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsPartialFunctional R)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R = ∅)
      {(TriFormula.var q, (TriFormula.var p).tri)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsCoreflexive R)
      {((TriFormula.var p).or (TriFormula.var p).neg, (TriFormula.var p).tri)} :=
  ⟨definesFrameClass_isRefl p, definesFrameClass_isPreorder p, definesFrameClass_isEquiv p,
   definesFrameClass_isPartialFunctional p, definesFrameClass_isEmpty_twoVar hpq,
   definesFrameClass_isCoreflexive p⟩

/-- Combined correspondence theorem using a single propositional variable `p` (with $\mathbf{Ver}$
characterized by formula validity of $\blacktriangle p$). -/
theorem afde_correspondence_formula_ver (p : α) :
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl)
      {(((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsTrans)
      {((TriFormula.var p).tri, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri.tri),
       (((TriFormula.var p).or (TriFormula.var p).neg).tri,
        (TriFormula.var p).or (TriFormula.var p).neg)} ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsPartialFunctional R)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri)} ∧
    (∀ {W : Type w} [Nonempty W] (R : SetRel W W),
      R = ∅ ↔ TriFormula.ValidFormulaOnFrame R (TriFormula.var p).tri) ∧
    DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ IsCoreflexive R)
      {((TriFormula.var p).or (TriFormula.var p).neg, (TriFormula.var p).tri)} :=
  ⟨definesFrameClass_isRefl p, definesFrameClass_isPreorder p, definesFrameClass_isEquiv p,
   definesFrameClass_isPartialFunctional p, fun R ↦ isEmpty_iff_validFormulaOnFrame_tri R p,
   definesFrameClass_isCoreflexive p⟩

end FrameCorrespondence

section CounterexamplesAndLETFComparison
universe u w
variable {α : Type u}

/-- Explicit irreflexive transitive 3-world chain on `Fin 3` (`0 → 1`, `1 → 2`, `0 → 2`) on which
$\blacktriangle p \vdash \blacktriangle\blacktriangle p$ fails. -/
theorem trans_counterexample_frame (p : α) :
    SetRel.IsTrans ({q : Fin 3 × Fin 3 | q.1 < q.2} : SetRel (Fin 3) (Fin 3)) ∧
    ¬ SetRel.IsRefl ({q : Fin 3 × Fin 3 | q.1 < q.2} : SetRel (Fin 3) (Fin 3)) ∧
    ¬ TriFormula.ValidSequentOnFrame ({q : Fin 3 × Fin 3 | q.1 < q.2} : SetRel (Fin 3) (Fin 3))
      (TriFormula.var p).tri (TriFormula.var p).tri.tri := by
  let R : SetRel (Fin 3) (Fin 3) := {q | q.1 < q.2}
  refine ⟨⟨fun _ _ _ h₁ h₂ ↦ Set.mem_ofPred_eq.mpr
      (lt_trans (Set.mem_ofPred_eq.mp h₁) (Set.mem_ofPred_eq.mp h₂))⟩,
    fun hr ↦ lt_irrefl 0 (hr.refl 0), fun hval ↦ ?_⟩
  let vPlus : α → Set (Fin 3) := fun _ ↦ Set.univ
  let vMinus : α → Set (Fin 3) := fun _ ↦ Set.univ
  have hsat0 : (TriFormula.var p).tri.Sat R vPlus vMinus 0 :=
    TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun _ _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩,
      t2_iff.mpr fun _ _ ↦ .inl trivial⟩
  have hfals1 : (TriFormula.var p).tri.Fals R vPlus vMinus 1 :=
    TriFormula.fals_tri.mpr (.inr (.inr (f3_iff.mpr
      ⟨2, 2, by decide, by decide, trivial, trivial⟩)))
  have hnfals2 : ¬ (TriFormula.var p).tri.Fals R vPlus vMinus 2 := by
    simp only [TriFormula.fals_tri, f1_iff, f2_iff, f3_iff]
    rintro (⟨w₁, _, hw₁, _, _⟩ | ⟨w₁, _, hw₁, _, _⟩ | ⟨w₁, _, hw₁, _, _⟩) <;>
      exact absurd hw₁ (not_lt_of_ge (Fin.le_last w₁))
  have ht1_0 := (TriFormula.sat_tri.mp (hval vPlus vMinus 0 hsat0)).1
  exact hnfals2 (((t1_iff.mp ht1_0) (by decide) (by decide)).2 hfals1)

/-- $\blacktriangle p \vdash \blacktriangle\blacktriangle p$ alone does not define the class of
transitive frames. -/
theorem not_defines_trans_tri_to_tri_tri (p : α) :
    ¬ DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsTrans)
      {((TriFormula.var p).tri, (TriFormula.var p).tri.tri)} := fun hdef ↦ by
  let R₀ : SetRel (Fin 3) (Fin 3) := {q | q.1 < q.2}
  let R : SetRel (ULift.{w} (Fin 3)) (ULift.{w} (Fin 3)) := Prod.map ULift.down ULift.down ⁻¹' R₀
  have hval := ((definesFrameClass_iff.mp hdef) (ULift.{w} (Fin 3)) R).mp
    SetRel.isTrans_preimage ((TriFormula.var p).tri, (TriFormula.var p).tri.tri)
    (Set.mem_singleton _)
  exact (trans_counterexample_frame p).2.2 fun vPlus vMinus w hsat ↦
    (TriFormula.sat_ulift_iff.{u, 0, w} R₀ vPlus vMinus w (TriFormula.var p).tri.tri).mp
      (hval (fun a ↦ ULift.down ⁻¹' vPlus a) (fun a ↦ ULift.down ⁻¹' vMinus a) (ULift.up w)
        ((TriFormula.sat_ulift_iff.{u, 0, w} R₀ vPlus vMinus w (TriFormula.var p).tri).mpr hsat))

private theorem validSequentOnFrame_nabla_to_tri_tri_singleton {W : Type w} {a b : W} (hab : a ≠ b)
    (φ : TriFormula α) :
    TriFormula.ValidSequentOnFrame ({(a, b)} : SetRel W W) φ.nabla φ.tri.tri := by
  intro vPlus vMinus w _
  let R : SetRel W W := {(a, b)}
  have hsatb : φ.tri.Sat R vPlus vMinus b := by
    refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun _ _ hu _ ↦ ?_, t2_iff.mpr fun _ hu ↦ ?_⟩ <;>
      · simp only [R, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        exact absurd hu.1 hab.symm
  refine TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ?_,
    t2_iff.mpr fun u hu ↦ .inl ?_⟩
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂; rw [hu₁.2, hu₂.2]; exact ⟨id, id⟩
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hu; rw [show u = b from hu.2]; exact hsatb

/-- Explicit non-Euclidean 2-world frame (`0 → 1`) on which
$\blacktriangledown p \vdash \blacktriangle\blacktriangle p$ is valid. -/
theorem euclidean_counterexample_frame (p : α) :
    ¬ SetRel.IsEuclidean ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2)) ∧
    TriFormula.ValidSequentOnFrame ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2))
      (TriFormula.var p).nabla (TriFormula.var p).tri.tri := by
  refine ⟨fun heuc ↦ ?_, validSequentOnFrame_nabla_to_tri_tri_singleton (by decide) (.var p)⟩
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ ({((0 : Fin 2), (1 : Fin 2))} : SetRel (Fin 2) (Fin 2)) :=
    heuc (Set.mem_singleton _) (Set.mem_singleton _)
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h11; exact absurd h11.1 (by decide)

/-- $\blacktriangledown p \vdash \blacktriangle\blacktriangle p$ alone does not define the class of
Euclidean frames. -/
theorem not_defines_euclidean_nabla_to_tri_tri (p : α) :
    ¬ DefinesFrameClass.{u, w} (fun {W} _ (R : SetRel W W) ↦ R.IsEuclidean)
      {((TriFormula.var p).nabla, (TriFormula.var p).tri.tri)} := fun hdef ↦ by
  let R : SetRel (ULift.{w} (Fin 2)) (ULift.{w} (Fin 2)) := {(ULift.up 0, ULift.up 1)}
  have hval := validSequentOnFrame_nabla_to_tri_tri_singleton
    (fun h ↦ absurd (congrArg ULift.down h) (by decide) :
      ULift.up.{w} (0 : Fin 2) ≠ ULift.up.{w} (1 : Fin 2)) (TriFormula.var p)
  have heuc : R.IsEuclidean := ((definesFrameClass_iff.mp hdef) (ULift.{w} (Fin 2)) R).mpr
    fun s hs ↦ by rcases hs with rfl; exact hval
  have h11 : (ULift.up (1 : Fin 2), ULift.up (1 : Fin 2)) ∈ R :=
    heuc (Set.mem_singleton _) (Set.mem_singleton _)
  simp only [R, Set.mem_singleton_iff, Prod.mk.injEq] at h11
  exact absurd (congrArg ULift.down h11.1) (by decide)

private theorem not_sat_not_fals_empty_val_of_isRefl {W : Type w} (R : SetRel W W) [R.IsRefl]
    (φ : TriFormula α) (w : W) :
    ¬ φ.Sat R (fun _ ↦ ∅) (fun _ ↦ ∅) w ∧ ¬ φ.Fals R (fun _ ↦ ∅) (fun _ ↦ ∅) w := by
  induction φ generalizing w with
  | var _ => simp
  | neg _ ih => simp only [TriFormula.sat_neg, TriFormula.fals_neg]; exact ⟨(ih w).2, (ih w).1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_and, TriFormula.fals_and, not_and, not_or]
    exact ⟨fun h _ ↦ (ih₁ w).1 h, ⟨(ih₁ w).2, (ih₂ w).2⟩⟩
  | or _ _ ih₁ ih₂ =>
    simp only [TriFormula.sat_or, TriFormula.fals_or, not_or, not_and]
    exact ⟨⟨(ih₁ w).1, (ih₂ w).1⟩, fun h _ ↦ (ih₁ w).2 h⟩
  | tri _ ih =>
    simp only [TriFormula.sat_tri, TriFormula.fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
    refine ⟨fun ⟨_, ht2⟩ ↦ (ht2 (R.refl w)).elim (ih w).1 (ih w).2, ?_⟩
    rintro (⟨u, _, _, _, h, _⟩ | ⟨u, _, _, _, h, _⟩ | ⟨u, _, _, _, h, _⟩)
    exacts [(ih u).1 h, (ih u).2 h, (ih u).1 h]

/-- No formula $\varphi \in \mathcal{L}_\blacktriangle$ is valid on any nonempty reflexive frame
(and hence on any nonempty partially ordered frame). -/
theorem not_validFormulaOnFrame_of_isRefl {W : Type w} [Nonempty W] (R : SetRel W W) [R.IsRefl]
    (φ : TriFormula α) : ¬ TriFormula.ValidFormulaOnFrame R φ := fun hval ↦ by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact (not_sat_not_fals_empty_val_of_isRefl R φ w).1 (hval (fun _ ↦ ∅) (fun _ ↦ ∅) w)

private theorem sat_and_fals_avoid_var_of_isRefl {W : Type w} (R : SetRel W W) [R.IsRefl]
    (q : α) {φ : TriFormula α} (hq : q ∉ φ.vars) (w : W) :
    φ.Sat R (fun a ↦ { _u : W | a ≠ q }) (fun a ↦ { _u : W | a ≠ q }) w ∧
    φ.Fals R (fun a ↦ { _u : W | a ≠ q }) (fun a ↦ { _u : W | a ≠ q }) w := by
  induction φ generalizing w with
  | var a =>
    simp only [TriFormula.vars_var, Set.mem_singleton_iff] at hq
    exact ⟨Set.mem_ofPred_eq.mpr (Ne.symm hq), Set.mem_ofPred_eq.mpr (Ne.symm hq)⟩
  | neg _ ih =>
    simp only [TriFormula.vars_neg] at hq; simp only [TriFormula.sat_neg, TriFormula.fals_neg]
    exact ⟨(ih hq w).2, (ih hq w).1⟩
  | and _ _ ih₁ ih₂ =>
    simp only [TriFormula.vars_and, Set.mem_union, not_or] at hq
    simp only [TriFormula.sat_and, TriFormula.fals_and]
    exact ⟨⟨(ih₁ hq.1 w).1, (ih₂ hq.2 w).1⟩, .inl (ih₁ hq.1 w).2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [TriFormula.vars_or, Set.mem_union, not_or] at hq
    simp only [TriFormula.sat_or, TriFormula.fals_or]
    exact ⟨.inl (ih₁ hq.1 w).1, ⟨(ih₁ hq.1 w).2, (ih₂ hq.2 w).2⟩⟩
  | tri _ ih =>
    simp only [TriFormula.vars_tri] at hq
    simp only [TriFormula.sat_tri, TriFormula.fals_tri, t1_iff, t2_iff, f3_iff]
    exact ⟨⟨fun _ u₂ _ _ ↦ ⟨fun _ ↦ (ih hq u₂).1, fun _ ↦ (ih hq u₂).2⟩,
      fun u₁ _ ↦ .inl (ih hq u₁).1⟩, .inr (.inr ⟨w, w, R.refl w, R.refl w, ih hq w⟩)⟩

/-- On any nonempty reflexive frame (and hence on any nonempty partially ordered frame), no sequent
$\varphi \vdash q$ with $q \notin \mathsf{Var}(\varphi)$ is valid. -/
theorem not_validSequentOnFrame_var_of_not_mem_vars_of_isRefl {W : Type w} [Nonempty W]
    (R : SetRel W W) [R.IsRefl] {φ : TriFormula α} {q : α} (hq : q ∉ φ.vars) :
    ¬ TriFormula.ValidSequentOnFrame R φ (.var q) := fun hval ↦ by
  obtain ⟨w⟩ := ‹Nonempty W›
  exact Set.mem_ofPred_eq.mp (hval (fun a ↦ { _u : W | a ≠ q }) (fun a ↦ { _u : W | a ≠ q }) w
    (sat_and_fals_avoid_var_of_isRefl R q hq w).1) rfl

/-- `(ULift.{w} Unit, Set.univ)` is a partial order on which no $\mathcal{L}_\blacktriangle$
formula and no variable-disjoint sequent $\varphi \vdash q$ is valid. -/
theorem not_validFormula_and_var_disjoint_uliftUnit_univ :
    let R : SetRel (ULift.{w} Unit) (ULift.{w} Unit) := Set.univ
    (R.IsRefl ∧ (∀ ⦃x y : ULift.{w} Unit⦄, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧ R.IsTrans) ∧
    (∀ φ : TriFormula α, ¬ TriFormula.ValidFormulaOnFrame R φ) ∧
    (∀ (φ : TriFormula α) (q : α), q ∉ φ.vars → ¬ TriFormula.ValidSequentOnFrame R φ (.var q)) :=
  ⟨⟨inferInstance, fun x y _ _ ↦ Subsingleton.elim x y, inferInstance⟩,
   fun φ ↦ not_validFormulaOnFrame_of_isRefl Set.univ φ,
   fun _ _ hq ↦ not_validSequentOnFrame_var_of_not_mem_vars_of_isRefl Set.univ hq⟩

/-- `(ULift.{w} Bool, {(a, b) | a.down ≤ b.down})` is a nontrivial partial order on which no
$\mathcal{L}_\blacktriangle$ formula and no variable-disjoint sequent $\varphi \vdash q$ is valid.
-/
theorem not_validFormula_and_var_disjoint_uliftBool_le :
    let R : SetRel (ULift.{w} Bool) (ULift.{w} Bool) := {p | p.1.down ≤ p.2.down}
    Nontrivial (ULift.{w} Bool) ∧
    (R.IsRefl ∧ (∀ ⦃x y : ULift.{w} Bool⦄, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧ R.IsTrans) ∧
    (∀ φ : TriFormula α, ¬ TriFormula.ValidFormulaOnFrame R φ) ∧
    (∀ (φ : TriFormula α) (q : α), q ∉ φ.vars → ¬ TriFormula.ValidSequentOnFrame R φ (.var q)) := by
  let R : SetRel (ULift.{w} Bool) (ULift.{w} Bool) := {p | p.1.down ≤ p.2.down}
  have hr : R.IsRefl := ⟨fun x ↦ le_refl x.down⟩
  exact ⟨⟨⟨ULift.up false, ULift.up true, fun h ↦ absurd (congrArg ULift.down h) (by decide)⟩⟩,
    ⟨hr, fun _ _ h₁ h₂ ↦
        ULift.ext (le_antisymm (Set.mem_ofPred_eq.mp h₁) (Set.mem_ofPred_eq.mp h₂)),
      ⟨fun _ _ _ h₁ h₂ ↦ le_trans (Set.mem_ofPred_eq.mp h₁) (Set.mem_ofPred_eq.mp h₂)⟩⟩,
    fun φ ↦ @not_validFormulaOnFrame_of_isRefl α _ _ R hr φ,
    fun _ _ hq ↦ @not_validSequentOnFrame_var_of_not_mem_vars_of_isRefl α _ _ R hr _ _ hq⟩

/-- In contrast to $\mathit{LET}_F$, there is no $\mathcal{L}_\blacktriangle$ formula valid over
all partially ordered frames in `Type w`. -/
theorem not_exists_validFormula_partialOrder (φ : TriFormula α) :
    ¬ ∀ (W : Type w) [Nonempty W] (R : SetRel W W),
      (R.IsRefl ∧ (∀ ⦃x y : W⦄, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧ R.IsTrans) →
        TriFormula.ValidFormulaOnFrame R φ := fun h ↦
  let hunit := not_validFormula_and_var_disjoint_uliftUnit_univ.{u, w} (α := α)
  hunit.2.1 φ (h (ULift.{w} Unit) Set.univ hunit.1)

/-- In contrast to $\mathit{LET}_F$, no sequent $\varphi \vdash q$ with
$q \notin \mathsf{Var}(\varphi)$ is valid over all partially ordered frames in `Type w`. -/
theorem not_validSequent_var_disjoint_partialOrder {φ : TriFormula α} {q : α} (hq : q ∉ φ.vars) :
    ¬ ∀ (W : Type w) [Nonempty W] (R : SetRel W W),
      (R.IsRefl ∧ (∀ ⦃x y : W⦄, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧ R.IsTrans) →
        TriFormula.ValidSequentOnFrame R φ (.var q) := fun h ↦
  let hunit := not_validFormula_and_var_disjoint_uliftUnit_univ.{u, w} (α := α)
  hunit.2.2 φ q hq (h (ULift.{w} Unit) Set.univ hunit.1)

end CounterexamplesAndLETFComparison

section NonVacuity

/-- Non-vacuity witness on `(ℤ, ≤)`: an infinite `Nontrivial` partial order satisfying $\mathbf{T}$
and $\mathbf{S4}$ sequents while failing $\mathbf{S5}$, $\mathbf{F}$, $\mathbf{1}$, and
$\mathbf{Ver}$. -/
theorem int_le_isPreorder_nonvacuous (p : ℕ) :
    let R : SetRel ℤ ℤ := {q | q.1 ≤ q.2}
    Nontrivial ℤ ∧ R.IsRefl ∧ R.IsTrans ∧ (∀ ⦃x y : ℤ⦄, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧
    ¬ R.IsSymm ∧ ¬ IsPartialFunctional R ∧ ¬ IsCoreflexive R ∧ R ≠ ∅ ∧
    TriFormula.ValidSequentOnFrame R ((TriFormula.var p).tri) ((TriFormula.var p).tri.tri) ∧
    TriFormula.ValidSequentOnFrame R (((TriFormula.var p).or (TriFormula.var p).neg).tri)
      ((TriFormula.var p).or (TriFormula.var p).neg) := by
  let R : SetRel ℤ ℤ := {q | q.1 ≤ q.2}
  have hr : R.IsRefl := ⟨fun x ↦ Set.mem_ofPred_eq.mpr (le_refl x)⟩
  have ht : R.IsTrans := ⟨fun _ _ _ h₁ h₂ ↦
    Set.mem_ofPred_eq.mpr (le_trans (Set.mem_ofPred_eq.mp h₁) (Set.mem_ofPred_eq.mp h₂))⟩
  refine ⟨inferInstance, hr, ht, fun _ _ h₁ h₂ ↦ le_antisymm h₁ h₂, fun hsym ↦ by
      have h10 : (1 : ℤ) ≤ 0 :=
        Set.mem_ofPred_eq.mp (hsym.symm 0 1 (Set.mem_ofPred_eq.mpr (by omega)))
      omega,
    fun hF ↦ by
      have h01 : (0 : ℤ) = 1 := isPartialFunctional_iff.mp hF (x := (0 : ℤ))
        (Set.mem_ofPred_eq.mpr (by omega)) (Set.mem_ofPred_eq.mpr (by omega))
      omega,
    fun hC ↦ by
      have h01 : (0 : ℤ) = 1 :=
        isCoreflexive_iff.mp hC (x := 0) (y := 1) (Set.mem_ofPred_eq.mpr (by omega))
      omega,
    fun hemp ↦
      (hemp ▸ Set.mem_ofPred_eq.mpr (le_refl (0 : ℤ)) : ((0 : ℤ), (0 : ℤ)) ∈ (∅ : SetRel ℤ ℤ)),
    @validSequentOnFrame_tri_to_tri_tri_of_isPreorder ℕ ℤ R hr ht (.var p),
    @validSequentOnFrame_tri_or_neg_of_isRefl ℕ ℤ R hr (.var p)⟩

/-- Non-vacuity witness on `(ℤ, SetRel.id)`: an infinite `Nontrivial` frame satisfying
$\mathbf{T}$, $\mathbf{S4}$, $\mathbf{S5}$, $\mathbf{F}$, and $\mathbf{1}$ (and their defining
sequents) while not in $\mathbf{Ver}$. -/
theorem int_id_isEquiv_isPartialFunctional_isCoreflexive_nonvacuous (p : ℕ) :
    let R : SetRel ℤ ℤ := SetRel.id
    Nontrivial ℤ ∧ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans ∧ IsPartialFunctional R ∧ IsCoreflexive R ∧
    R ≠ ∅ ∧
    TriFormula.ValidSequentOnFrame R (TriFormula.var p).nabla (TriFormula.var p).tri.tri ∧
    TriFormula.ValidSequentOnFrame R (TriFormula.var p).nabla (TriFormula.var p).tri ∧
    TriFormula.ValidSequentOnFrame R ((TriFormula.var p).or (TriFormula.var p).neg)
      (TriFormula.var p).tri := by
  let R : SetRel ℤ ℤ := SetRel.id
  have hsym : R.IsSymm := ⟨fun _ _ h ↦ h.symm⟩
  have ht : R.IsTrans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have hF : IsPartialFunctional R := isPartialFunctional_iff.mpr fun _ _ _ h₁ h₂ ↦
    h₁.symm.trans h₂
  have hC : IsCoreflexive R := isCoreflexive_iff.mpr fun _ _ h ↦ h
  exact ⟨inferInstance, ⟨fun _ ↦ rfl⟩, hsym, ht, hF, hC,
    fun hemp ↦ (hemp ▸ rfl : ((0 : ℤ), (0 : ℤ)) ∈ (∅ : SetRel ℤ ℤ)),
    @validSequentOnFrame_nabla_to_tri_tri_of_isSymm_isTrans ℕ ℤ R hsym ht (.var p),
    validSequentOnFrame_nabla_to_tri_of_isPartialFunctional hF (.var p),
    validSequentOnFrame_or_neg_to_tri_of_isCoreflexive hC (.var p)⟩

/-- Non-vacuity witness on `(ℤ, +1)`, `(ℤ, ∅)`, and `(ℤ, id ≥ 0)`: separating $\mathbf{F}$,
$\mathbf{Ver}$, and $\mathbf{1}$ on infinite `Nontrivial` frames. -/
theorem int_succ_empty_subid_nonvacuous (p q : ℕ) (hpq : p ≠ q) :
    let R_succ : SetRel ℤ ℤ := {r | r.2 = r.1 + 1}
    let R_sub : SetRel ℤ ℤ := {r | r.1 = r.2 ∧ 0 ≤ r.1}
    (IsPartialFunctional R_succ ∧ ¬ R_succ.IsRefl ∧ ¬ IsCoreflexive R_succ ∧
      TriFormula.ValidSequentOnFrame R_succ (TriFormula.var p).nabla (TriFormula.var p).tri) ∧
    (TriFormula.ValidFormulaOnFrame (∅ : SetRel ℤ ℤ) (TriFormula.var p).tri ∧
      TriFormula.ValidSequentOnFrame (∅ : SetRel ℤ ℤ) (TriFormula.var q)
        (TriFormula.var p).tri) ∧
    (IsCoreflexive R_sub ∧ R_sub ≠ ∅ ∧ ¬ R_sub.IsRefl ∧
      TriFormula.ValidSequentOnFrame R_sub ((TriFormula.var p).or (TriFormula.var p).neg)
        (TriFormula.var p).tri) := by
  let R_succ : SetRel ℤ ℤ := {r | r.2 = r.1 + 1}
  let R_sub : SetRel ℤ ℤ := {r | r.1 = r.2 ∧ 0 ≤ r.1}
  have hF : IsPartialFunctional R_succ := isPartialFunctional_iff.mpr fun _ _ _ h₁ h₂ ↦ by
    simp only [R_succ, Set.mem_ofPred_eq] at h₁ h₂; omega
  have hC : IsCoreflexive R_sub := isCoreflexive_iff.mpr fun _ _ h ↦ h.1
  have hVer := (((definesFrameClass_iff.mp (definesFrameClass_isEmpty_twoVar.{0, 0} hpq))
    ℤ ∅).mp rfl) _ (Set.mem_singleton _)
  refine ⟨⟨hF, fun hr ↦ by have h0 := hr.refl 0; simp only [Set.mem_ofPred_eq] at h0; omega,
      fun hc ↦ by
        have h01 := isCoreflexive_iff.mp hc (x := (0 : ℤ)) (y := 1) rfl; omega,
      validSequentOnFrame_nabla_to_tri_of_isPartialFunctional hF (.var p)⟩,
    ⟨validFormulaOnFrame_tri_empty (.var p), hVer⟩,
    ⟨hC, fun hemp ↦ (hemp ▸ ⟨rfl, le_refl 0⟩ : ((0 : ℤ), (0 : ℤ)) ∈ (∅ : SetRel ℤ ℤ)),
      fun hr ↦ by have hm1 := hr.refl (-1); simp only [Set.mem_ofPred_eq] at hm1; omega,
      validSequentOnFrame_or_neg_to_tri_of_isCoreflexive hC (.var p)⟩⟩

end NonVacuity

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
