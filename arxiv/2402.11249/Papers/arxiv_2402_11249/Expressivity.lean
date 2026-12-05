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
# Expressivity Comparison between $\mathcal{L}_\blacktriangle$ and $\mathcal{L}_\Box$

Formalization of the mutual undefinability and expressivity comparison between the paraconsistent
non-contingency logic $\mathbf{K}^\blacktriangle_\mathbf{FDE}$ ($\mathcal{L}_\blacktriangle$) and
the Belnapian modal logic $\mathbf{K}_\mathbf{FDE}$ ($\mathcal{L}_\Box$).

## Main declarations

- `ParaconsistentModal.tri_sat_box_or_box_neg_of_sat`: truth-support preservation from
  $\blacktriangle a$ to $\Box a \lor \Box \neg a$.
- `ParaconsistentModal.not_boxDefinesTri_box_or_box_neg`,
  `ParaconsistentModal.not_boxDefinesTri_box_or_box_neg_all`,
  `ParaconsistentModal.not_boxDefinesTri_box_or_box_neg_isRefl`: failure of
  $\Box a \lor \Box \neg a$ to define $\blacktriangle a$.
- `ParaconsistentModal.not_exists_boxDefinesTri_of_mem`,
  `ParaconsistentModal.not_exists_boxDefinesTri_all`,
  `ParaconsistentModal.not_exists_boxDefinesTri_isRefl`,
  `ParaconsistentModal.not_exists_boxDefinesTri_isTrans`,
  `ParaconsistentModal.not_exists_boxDefinesTri_isSymm`,
  `ParaconsistentModal.not_exists_boxDefinesTri_isEuclidean`,
  `ParaconsistentModal.theorem_trianglenotdefinable`: undefinability of $\blacktriangle a$ in
  $\mathcal{L}_\Box$ over all, reflexive, transitive, symmetric, and Euclidean frames.
- `ParaconsistentModal.not_exists_triDefinesBox_of_mem`,
  `ParaconsistentModal.not_exists_triDefinesBox_all`,
  `ParaconsistentModal.not_exists_triDefinesBox_isRefl`,
  `ParaconsistentModal.not_exists_triDefinesBox_isTrans`,
  `ParaconsistentModal.not_exists_triDefinesBox_isSymm`,
  `ParaconsistentModal.not_exists_triDefinesBox_isEuclidean`,
  `ParaconsistentModal.theorem_boxnotdefinable`,
  `ParaconsistentModal.not_triDefinesBox_isRefl_var_and_tri`: undefinability of $\Box a$ in
  $\mathcal{L}_\blacktriangle$ over all, reflexive, symmetric, transitive, and Euclidean frames, and
  refutation of the classical reflexive definition $a \land \blacktriangle a$.

## Source correspondence

- `main.tex` (`\label{sec:expressivity}`,
  `\label{fig:trueandfalse}`): `tri_sat_box_or_box_neg_of_sat`,
  `not_boxDefinesTri_box_or_box_neg`, `not_boxDefinesTri_box_or_box_neg_all`,
  `not_boxDefinesTri_box_or_box_neg_isRefl`.
- `main.tex` (`\label{theorem:trianglenotdefinable}`,
  `\label{fig:S4counterexample}`): `not_exists_boxDefinesTri_of_mem`,
  `not_exists_boxDefinesTri_all`, `not_exists_boxDefinesTri_isRefl`,
  `not_exists_boxDefinesTri_isTrans`, `not_exists_boxDefinesTri_isSymm`,
  `not_exists_boxDefinesTri_isEuclidean`, `theorem_trianglenotdefinable`.
- `main.tex` (`\label{theorem:boxnotdefinable}`,
  `\label{fig:S5counterexample}`): `not_exists_triDefinesBox_of_mem`,
  `not_exists_triDefinesBox_all`, `not_exists_triDefinesBox_isRefl`,
  `not_exists_triDefinesBox_isTrans`, `not_exists_triDefinesBox_isSymm`,
  `not_exists_triDefinesBox_isEuclidean`, `theorem_boxnotdefinable`,
  `not_triDefinesBox_isRefl_var_and_tri`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

namespace ParaconsistentModal

section Expressivity
universe u w
variable {α : Type u}

/-- In every pointed model, truth support of $\blacktriangle a$ entails truth support of
$\Box a \lor \Box \neg a$. -/
theorem tri_sat_box_or_box_neg_of_sat {W : Type w} {R : SetRel W W}
    {vPlus vMinus : α → Set W} {w : W} {a : α}
    (h : (TriFormula.var a).tri.Sat R vPlus vMinus w) :
    ((BoxFormula.var a).box.or (BoxFormula.var a).neg.box).Sat R vPlus vMinus w := by
  classical
  simp only [TriFormula.sat_tri, t1_iff, t2_iff, TriFormula.sat_var, TriFormula.fals_var] at h
  rcases h with ⟨ht1, ht2⟩
  simp only [BoxFormula.sat_or, BoxFormula.sat_box, BoxFormula.sat_neg, BoxFormula.sat_var,
    BoxFormula.fals_var]
  by_cases hsucc : ∃ w₁ : W, (w, w₁) ∈ R
  · obtain ⟨w₁, hw₁⟩ := hsucc
    rcases ht2 hw₁ with hp | hm
    · exact Or.inl fun w₂ hw₂ ↦ (ht1 hw₁ hw₂).1 hp
    · exact Or.inr fun w₂ hw₂ ↦ (ht1 hw₁ hw₂).2 hm
  · exact Or.inl fun w₁ hw₁ ↦ False.elim (hsucc ⟨w₁, hw₁⟩)

/-- For any frame class containing `(ULift.{w} Bool, Set.univ)`, the formula
$\Box a \lor \Box \neg a$ does not define $\blacktriangle a$. -/
theorem not_boxDefinesTri_box_or_box_neg
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop}
    (hBool : C (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))) (a : α) :
    ¬ BoxDefinesTri C ((BoxFormula.var a).box.or (BoxFormula.var a).neg.box)
      (TriFormula.var a).tri := by
  intro hdef
  rw [boxDefinesTri_iff] at hdef
  have h := (hdef (ULift.{w} Bool) Set.univ hBool (fun _ ↦ Set.univ)
    (fun _ ↦ {u | u.down = true}) (ULift.up false)).1
  have hbox : ((BoxFormula.var a).box.or (BoxFormula.var a).neg.box).Sat
      (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
      (fun _ ↦ Set.univ) (fun _ ↦ {u | u.down = true}) (ULift.up false) := by
    simp only [BoxFormula.sat_or, BoxFormula.sat_box, BoxFormula.sat_var]
    exact Or.inl fun _ _ ↦ Set.mem_univ _
  have htri := h.mp hbox
  simp only [TriFormula.sat_tri, t1_iff, TriFormula.fals_var, Set.mem_ofPred_eq] at htri
  have hfalse : false = true :=
    (htri.1 (Set.mem_univ (ULift.up false, ULift.up true))
      (Set.mem_univ (ULift.up false, ULift.up false))).2 rfl
  exact Bool.false_ne_true hfalse

/-- Over the class of all frames, $\Box a \lor \Box \neg a$ does not define $\blacktriangle a$. -/
theorem not_boxDefinesTri_box_or_box_neg_all (a : α) :
    ¬ BoxDefinesTri.{u, w} (fun {_} _ _ ↦ True)
      ((BoxFormula.var a).box.or (BoxFormula.var a).neg.box) (TriFormula.var a).tri :=
  not_boxDefinesTri_box_or_box_neg trivial a

/-- Over the class of all reflexive frames, $\Box a \lor \Box \neg a$ does not define
$\blacktriangle a$. -/
theorem not_boxDefinesTri_box_or_box_neg_isRefl (a : α) :
    ¬ BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsRefl)
      ((BoxFormula.var a).box.or (BoxFormula.var a).neg.box) (TriFormula.var a).tri :=
  not_boxDefinesTri_box_or_box_neg SetRel.isRefl_univ a

private lemma box_countermodel_transfer (ψ : BoxFormula α) :
    (ψ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up true) →
      ψ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up false)) ∧
    (ψ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up true) →
      ψ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up false)) ∧
    (ψ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up false) →
      ψ.Sat (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        (fun _ ↦ Set.univ) (fun _ ↦ ∅) (ULift.up ())) ∧
    (ψ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up false) →
      ψ.Fals (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
        (fun _ ↦ Set.univ) (fun _ ↦ ∅) (ULift.up ())) := by
  induction ψ with
  | var b =>
    simp only [BoxFormula.sat_var, BoxFormula.fals_var]
    exact ⟨fun h ↦ False.elim (Bool.false_ne_true (Eq.symm h)),
      fun h ↦ False.elim h, fun _ ↦ Set.mem_univ _, fun h ↦ False.elim h⟩
  | neg ψ' ih =>
    simp only [BoxFormula.sat_neg, BoxFormula.fals_neg]
    exact ⟨ih.2.1, ih.1, ih.2.2.2, ih.2.2.1⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BoxFormula.sat_and, BoxFormula.fals_and]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.1 h₁, ih₂.1 h₂⟩,
      fun h ↦ h.elim (fun h₁ ↦ .inl (ih₁.2.1 h₁)) (fun h₂ ↦ .inr (ih₂.2.1 h₂)),
      fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.2.2.1 h₁, ih₂.2.2.1 h₂⟩,
      fun h ↦ h.elim (fun h₁ ↦ .inl (ih₁.2.2.2 h₁)) (fun h₂ ↦ .inr (ih₂.2.2.2 h₂))⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BoxFormula.sat_or, BoxFormula.fals_or]
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ .inl (ih₁.1 h₁)) (fun h₂ ↦ .inr (ih₂.1 h₂)),
      fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.2.1 h₁, ih₂.2.1 h₂⟩,
      fun h ↦ h.elim (fun h₁ ↦ .inl (ih₁.2.2.1 h₁)) (fun h₂ ↦ .inr (ih₂.2.2.1 h₂)),
      fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.2.2.2 h₁, ih₂.2.2.2 h₂⟩⟩
  | box ψ' ih =>
    simp only [BoxFormula.sat_box, BoxFormula.fals_box, Set.mem_univ, forall_true_left, true_and]
    refine ⟨id, id, fun h u ↦ ?_, fun ⟨⟨b⟩, hb⟩ ↦ ⟨ULift.up (), ?_⟩⟩
    · obtain ⟨⟨⟩⟩ := u
      exact ih.2.2.1 (h (ULift.up false))
    · cases b
      · exact ih.2.2.2 hb
      · exact ih.2.2.2 (ih.2.1 hb)

/-- For any frame class containing both `(ULift.{w} Unit, Set.univ)` and
`(ULift.{w} Bool, Set.univ)`, no $\mathcal{L}_\Box$ formula defines $\blacktriangle a$. -/
theorem not_exists_boxDefinesTri_of_mem
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop}
    (hUnit : C (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit)))
    (hBool : C (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))) (a : α) :
    ¬ ∃ φ : BoxFormula α, BoxDefinesTri C φ (TriFormula.var a).tri := by
  rintro ⟨φ, hdef⟩
  rw [boxDefinesTri_iff] at hdef
  have hBoolFals := (hdef (ULift.{w} Bool) Set.univ hBool (fun _ ↦ {u | u.down = false})
    (fun _ ↦ ∅) (ULift.up false)).2
  have hUnitFals := (hdef (ULift.{w} Unit) Set.univ hUnit (fun _ ↦ Set.univ)
    (fun _ ↦ ∅) (ULift.up ())).2
  have hTriBool : (TriFormula.var a).tri.Fals
      (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
      (fun _ ↦ {u | u.down = false}) (fun _ ↦ ∅) (ULift.up false) := by
    simp only [TriFormula.fals_tri, f1_iff, TriFormula.sat_var, Set.mem_ofPred_eq]
    exact Or.inl ⟨ULift.up false, ULift.up true, Set.mem_univ _, Set.mem_univ _, rfl,
      Bool.false_ne_true.symm⟩
  have hTriUnit : (TriFormula.var a).tri.Fals
      (Set.univ : SetRel (ULift.{w} Unit) (ULift.{w} Unit))
      (fun _ ↦ Set.univ) (fun _ ↦ ∅) (ULift.up ()) :=
    hUnitFals.mp ((box_countermodel_transfer φ).2.2.2 (hBoolFals.mpr hTriBool))
  simp only [TriFormula.fals_tri, f1_iff, f2_iff, f3_iff, TriFormula.sat_var, TriFormula.fals_var,
    Set.mem_univ, not_true_eq_false, and_false, exists_false, Set.mem_empty_iff_false, false_and,
    or_self] at hTriUnit

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the class of all frames. -/
theorem not_exists_boxDefinesTri_all (a : α) :
    ¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ _ ↦ True) φ (TriFormula.var a).tri :=
  not_exists_boxDefinesTri_of_mem trivial trivial a

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the class of all reflexive frames.
-/
theorem not_exists_boxDefinesTri_isRefl (a : α) :
    ¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsRefl) φ (TriFormula.var a).tri :=
  not_exists_boxDefinesTri_of_mem SetRel.isRefl_univ SetRel.isRefl_univ a

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the class of all transitive frames.
-/
theorem not_exists_boxDefinesTri_isTrans (a : α) :
    ¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsTrans) φ (TriFormula.var a).tri :=
  not_exists_boxDefinesTri_of_mem SetRel.isTrans_univ SetRel.isTrans_univ a

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the class of all symmetric frames.
-/
theorem not_exists_boxDefinesTri_isSymm (a : α) :
    ¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsSymm) φ (TriFormula.var a).tri :=
  not_exists_boxDefinesTri_of_mem SetRel.isSymm_univ SetRel.isSymm_univ a

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the class of all Euclidean frames.
-/
theorem not_exists_boxDefinesTri_isEuclidean (a : α) :
    ¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsEuclidean) φ (TriFormula.var a).tri :=
  not_exists_boxDefinesTri_of_mem
    (SetRel.isEuclidean_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _)
    (SetRel.isEuclidean_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _) a

/-- No $\mathcal{L}_\Box$ formula defines $\blacktriangle a$ on the classes of all frames,
reflexive frames, transitive frames, symmetric frames, or Euclidean frames. -/
theorem theorem_trianglenotdefinable (a : α) :
    (¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ _ ↦ True) φ (TriFormula.var a).tri) ∧
    (¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsRefl) φ (TriFormula.var a).tri) ∧
    (¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsTrans) φ (TriFormula.var a).tri) ∧
    (¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsSymm) φ (TriFormula.var a).tri) ∧
    (¬ ∃ φ : BoxFormula α,
      BoxDefinesTri.{u, w} (fun {_} _ R ↦ R.IsEuclidean) φ (TriFormula.var a).tri) :=
  ⟨not_exists_boxDefinesTri_all a, not_exists_boxDefinesTri_isRefl a,
    not_exists_boxDefinesTri_isTrans a, not_exists_boxDefinesTri_isSymm a,
    not_exists_boxDefinesTri_isEuclidean a⟩

private lemma tri_not_sat_and_fals_countermodel (φ : TriFormula α) :
    ¬ (φ.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ Set.univ) (fun _ ↦ {u | u.down = true}) (ULift.up false) ∧
      φ.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
        (fun _ ↦ Set.univ) (fun _ ↦ {u | u.down = true}) (ULift.up false)) := by
  induction φ with
  | var b =>
    simp only [TriFormula.sat_var, TriFormula.fals_var, Set.mem_univ, Set.mem_ofPred_eq, true_and]
    exact Bool.false_ne_true
  | neg ψ ih =>
    simp only [TriFormula.sat_neg, TriFormula.fals_neg]
    exact fun ⟨hf, hs⟩ ↦ ih ⟨hs, hf⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [TriFormula.sat_and, TriFormula.fals_and]
    rintro ⟨⟨hs₁, hs₂⟩, hf₁ | hf₂⟩
    · exact ih₁ ⟨hs₁, hf₁⟩
    · exact ih₂ ⟨hs₂, hf₂⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [TriFormula.sat_or, TriFormula.fals_or]
    rintro ⟨hs₁ | hs₂, ⟨hf₁, hf₂⟩⟩
    · exact ih₁ ⟨hs₁, hf₁⟩
    · exact ih₂ ⟨hs₂, hf₂⟩
  | tri ψ ih =>
    simp only [TriFormula.sat_tri, TriFormula.fals_tri, t1_iff, t2_iff, f1_iff, f2_iff, f3_iff]
    rintro ⟨⟨ht1, _⟩, hf⟩
    rcases hf with ⟨w₁, w₂, hw₁, hw₂, hs₁, hns₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hf₁, hnf₂⟩ |
        ⟨w₁, w₂, hw₁, hw₂, hs₁, hf₂⟩
    · exact hns₂ ((ht1 hw₁ hw₂).1 hs₁)
    · exact hnf₂ ((ht1 hw₁ hw₂).2 hf₁)
    · exact ih ⟨(ht1 hw₁ (Set.mem_univ _)).1 hs₁, (ht1 hw₂ (Set.mem_univ _)).2 hf₂⟩

/-- For any frame class containing `(ULift.{w} Bool, Set.univ)`, no $\mathcal{L}_\blacktriangle$
formula defines $\Box a$. -/
theorem not_exists_triDefinesBox_of_mem
    {C : ∀ {W : Type w} [Nonempty W], SetRel W W → Prop}
    (hBool : C (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))) (a : α) :
    ¬ ∃ φ : TriFormula α, TriDefinesBox C φ (BoxFormula.var a).box := by
  rintro ⟨φ, hdef⟩
  rw [triDefinesBox_iff] at hdef
  have h := hdef (ULift.{w} Bool) Set.univ hBool (fun _ ↦ Set.univ)
    (fun _ ↦ {u | u.down = true}) (ULift.up false)
  have hsat : (BoxFormula.var a).box.Sat (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
      (fun _ ↦ Set.univ) (fun _ ↦ {u | u.down = true}) (ULift.up false) := by
    simp only [BoxFormula.sat_box, BoxFormula.sat_var]
    intro _ _; exact Set.mem_univ _
  have hfals : (BoxFormula.var a).box.Fals (Set.univ : SetRel (ULift.{w} Bool) (ULift.{w} Bool))
      (fun _ ↦ Set.univ) (fun _ ↦ {u | u.down = true}) (ULift.up false) := by
    simp only [BoxFormula.fals_box, BoxFormula.fals_var]
    exact ⟨ULift.up true, Set.mem_univ _, rfl⟩
  exact tri_not_sat_and_fals_countermodel φ ⟨h.1.mpr hsat, h.2.mpr hfals⟩

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the class of all frames. -/
theorem not_exists_triDefinesBox_all (a : α) :
    ¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ _ ↦ True) φ (BoxFormula.var a).box :=
  not_exists_triDefinesBox_of_mem trivial a

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the class of all reflexive frames.
-/
theorem not_exists_triDefinesBox_isRefl (a : α) :
    ¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsRefl) φ (BoxFormula.var a).box :=
  not_exists_triDefinesBox_of_mem SetRel.isRefl_univ a

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the class of all symmetric frames.
-/
theorem not_exists_triDefinesBox_isSymm (a : α) :
    ¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsSymm) φ (BoxFormula.var a).box :=
  not_exists_triDefinesBox_of_mem SetRel.isSymm_univ a

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the class of all transitive frames.
-/
theorem not_exists_triDefinesBox_isTrans (a : α) :
    ¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsTrans) φ (BoxFormula.var a).box :=
  not_exists_triDefinesBox_of_mem SetRel.isTrans_univ a

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the class of all Euclidean frames.
-/
theorem not_exists_triDefinesBox_isEuclidean (a : α) :
    ¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsEuclidean) φ (BoxFormula.var a).box :=
  not_exists_triDefinesBox_of_mem (SetRel.isEuclidean_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _) a

/-- No $\mathcal{L}_\blacktriangle$ formula defines $\Box a$ on the classes of all frames,
reflexive frames, symmetric frames, transitive frames, or Euclidean frames. -/
theorem theorem_boxnotdefinable (a : α) :
    (¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ _ ↦ True) φ (BoxFormula.var a).box) ∧
    (¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsRefl) φ (BoxFormula.var a).box) ∧
    (¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsSymm) φ (BoxFormula.var a).box) ∧
    (¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsTrans) φ (BoxFormula.var a).box) ∧
    (¬ ∃ φ : TriFormula α,
      TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsEuclidean) φ (BoxFormula.var a).box) :=
  ⟨not_exists_triDefinesBox_all a, not_exists_triDefinesBox_isRefl a,
    not_exists_triDefinesBox_isSymm a, not_exists_triDefinesBox_isTrans a,
    not_exists_triDefinesBox_isEuclidean a⟩

/-- Over the class of all reflexive frames, $a \land \blacktriangle a$ does not define $\Box a$. -/
theorem not_triDefinesBox_isRefl_var_and_tri (a : α) :
    ¬ TriDefinesBox.{u, w} (fun {_} _ R ↦ R.IsRefl)
      ((TriFormula.var a).and (TriFormula.var a).tri) (BoxFormula.var a).box :=
  fun h ↦ not_exists_triDefinesBox_isRefl a ⟨_, h⟩

end Expressivity

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
