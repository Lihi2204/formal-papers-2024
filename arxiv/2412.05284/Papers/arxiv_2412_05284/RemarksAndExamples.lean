module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodyna A. Hosny, Naglaa M. Madbouly,
   Mostafa K. El-Bably, "Essential Corrigenda to "Generalized approximation spaces generation
   from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease"",
   arXiv:2412.05284 (v1), https://arxiv.org/abs/2412.05284v1, DOI:
   https://doi.org/10.29020/nybg.ejpam.v18i4.6358. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05284.Neighborhoods
public import Papers.arxiv_2412_05284.Approximations
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Examples, Remarks, and Source Discrepancy Witnesses

This module formalizes Examples `\label{e2}` and `\label{e3}`, all three items of Remark
`\label{rem3-2}`, the reflexive topological non-inclusion remark at lines 567–568, and formal
proofs documenting the three source-text errata (lines 488, 499, and the literal universal reading
of lines 567–568) from `arXiv:2412.05284v1`, proved completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_05284.ex2Rel`, `ex2Ideal`, `ex2Space`, `ex2_not_omega_subset_idealI`,
  `refute_converse_thm_t4_item1`: Example `\label{e2}` refuting the converse of Theorem
  `\label{t4}`(1) for every `j : NbhdType`.
* `Papers.arxiv_2412_05284.ex3Rel`, `ex3Ideal`, `ex3Space`, `ex3_isOpen_minAfter_eq_univ`,
  `ex3_isOpen_after_iff`, `ex3_isOpen_after_iff_mem_enum`, `ex3_not_minTop_subset_baseTop`,
  `refute_alShami2024_prop5_4_item5`: Example `\label{e3}` refuting Proposition 5.4(5) of
  Al-Shami and Hosny (2024), including the exact 12-set enumeration of $\tau^{\mathbb{I}_a^K}$.
* `Papers.arxiv_2412_05284.remark_3_2_item1`, `remark_3_2_item2`, `remark_3_2_item3`:
  all three universal non-implications of Remark `\label{rem3-2}` for every `j : NbhdType`.
* `Papers.arxiv_2412_05284.remark_reflexive_not_rhoTop_subset_idealITop`,
  `refute_alShami2024_prop5_4_item8`: failure of
  $\tau^{\rho_j^{\mathcal{K}}} \subseteq \tau^{\mathbb{I}_j^{\mathcal{K}}}$ for reflexive
  relations across all `j : NbhdType` (lines 567–568), refuting Proposition 5.4(8) of Al-Shami
  and Hosny (2024).
* `Papers.arxiv_2412_05284.errata_line488_nonempty_accuracy_denom_ne_zero`,
  `errata_line499_improvedUpperApprox_subset_univ`,
  `errata_line567_literal_universal_counterexample`, `refute_line567_literal_universal`:
  formal witnesses for the paper errata recorded in `README.md#formalization-notes`.

## Source correspondence

Corresponds to `main.tex` lines 386–392 (Remark `\label{rem3-2}`),
lines 476–479 (Example `\label{e2}`), lines 488 and 499 (table/proposition commentary errata),
lines 542–550 (Example `\label{e3}`), and lines 567–568 (reflexive topology remark and its
literal-universal-quantifier erratum).

## Formalization Notes

Documents and formally proves counterexamples to three textual slips in `arXiv:2412.05284v1`
(lines 488, 499, and the literal universal reading of lines 567–568); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_05284

universe u

section PrivateHelpers

private lemma mem_bot_ideal_iff {U : Type u} {A : Set U} :
    A ∈ (⊥ : Order.Ideal (Set U)) ↔ A = ∅ := by
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
    Set.subset_empty_iff]

private lemma bot_ideal_isProper {U : Type u} [Nonempty U] :
    (⊥ : Order.Ideal (Set U)).IsProper := by
  refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
  rw [mem_bot_ideal_iff]
  exact Set.univ_nonempty.ne_empty

private lemma fin4_eq_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  revert s; decide

private lemma mem_omegaNbhd_minAfter_of_refl {U : Type u} {R : U → U → Prop}
    (hRefl : Std.Refl R) {s t : U} :
    t ∈ omegaNbhd R (.min .after) s ↔ ∀ x, R x s → R x t :=
  ⟨fun h ↦ (mem_omegaNbhd_minAfter_iff.mp h).2,
    fun h ↦ mem_omegaNbhd_minAfter_iff.mpr ⟨⟨s, hRefl.refl s⟩, h⟩⟩

private lemma omegaNbhd_before_eq_after_of_symm {U : Type u} {R : U → U → Prop}
    (hSymm : Std.Symm R) (s : U) :
    omegaNbhd R (.base .before) s = omegaNbhd R (.base .after) s := by
  ext t
  simp only [mem_omegaNbhd_before_iff, mem_omegaNbhd_after_iff]
  exact ⟨fun h ↦ hSymm.symm _ _ h, fun h ↦ hSymm.symm _ _ h⟩

private lemma omegaNbhd_minBefore_eq_minAfter_of_symm {U : Type u} {R : U → U → Prop}
    (hSymm : Std.Symm R) (s : U) :
    omegaNbhd R (.min .before) s = omegaNbhd R (.min .after) s := by
  ext t
  simp only [mem_omegaNbhd_minBefore_iff, mem_omegaNbhd_minAfter_iff]
  constructor
  · rintro ⟨⟨x, hsx⟩, h⟩
    exact ⟨⟨x, hSymm.symm _ _ hsx⟩, fun y hys ↦ hSymm.symm _ _ (h y (hSymm.symm _ _ hys))⟩
  · rintro ⟨⟨x, hxs⟩, h⟩
    exact ⟨⟨x, hSymm.symm _ _ hxs⟩, fun y hsy ↦ hSymm.symm _ _ (h y (hSymm.symm _ _ hsy))⟩

private lemma idealINbhd_base_eq_after_of_symm {U : Type u} {R : U → U → Prop}
    (hSymm : Std.Symm R) (K : Order.Ideal (Set U)) (b : BaseNbhdType) (s : U) :
    idealINbhd R K (.base b) s = idealINbhd R K (.base .after) s := by
  have hbef : idealINbhd R K (.base .before) s = idealINbhd R K (.base .after) s := by
    ext t
    simp only [mem_idealINbhd_before_iff, mem_idealINbhd_after_iff,
      omegaNbhd_before_eq_after_of_symm hSymm]
  cases b with
  | after => rfl
  | before => exact hbef
  | inter => rw [idealINbhd_inter, hbef, Set.inter_self]
  | union => rw [idealINbhd_union, hbef, Set.union_self]

private lemma idealINbhd_min_eq_minAfter_of_symm {U : Type u} {R : U → U → Prop}
    (hSymm : Std.Symm R) (K : Order.Ideal (Set U)) (b : BaseNbhdType) (s : U) :
    idealINbhd R K (.min b) s = idealINbhd R K (.min .after) s := by
  have hbef : idealINbhd R K (.min .before) s = idealINbhd R K (.min .after) s := by
    ext t
    simp only [mem_idealINbhd_minBefore_iff, mem_idealINbhd_minAfter_iff,
      omegaNbhd_minBefore_eq_minAfter_of_symm hSymm]
  cases b with
  | after => rfl
  | before => exact hbef
  | inter => rw [idealINbhd_minInter, hbef, Set.inter_self]
  | union => rw [idealINbhd_minUnion, hbef, Set.union_self]

private lemma omegaNbhd_eq_singleton {U : Type u} (j : NbhdType) (x : U) :
    omegaNbhd (Eq : U → U → Prop) j x = {x} := by
  have ha : omegaNbhd (Eq : U → U → Prop) (.base .after) x = {x} := by
    ext t; simp [eq_comm]
  have hb : omegaNbhd (Eq : U → U → Prop) (.base .before) x = {x} := by
    ext t; simp
  have hma : omegaNbhd (Eq : U → U → Prop) (.min .after) x = {x} := by
    ext t
    simp only [mem_omegaNbhd_minAfter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ (h x rfl).symm, fun ht ↦ ⟨⟨x, rfl⟩, fun _ hy ↦ hy.trans ht.symm⟩⟩
  have hmb : omegaNbhd (Eq : U → U → Prop) (.min .before) x = {x} := by
    ext t
    simp only [mem_omegaNbhd_minBefore_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h x rfl, fun ht ↦ ⟨⟨x, rfl⟩, fun _ hy ↦ ht.trans hy⟩⟩
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

private lemma rhoNbhd_eq_singleton {U : Type u} (j : NbhdType) (x : U) :
    rhoNbhd (Eq : U → U → Prop) j x = {x} := by
  have ha : rhoNbhd (Eq : U → U → Prop) (.base .after) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton]
  have hb : rhoNbhd (Eq : U → U → Prop) (.base .before) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton]
  have hma : rhoNbhd (Eq : U → U → Prop) (.min .after) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton]
  have hmb : rhoNbhd (Eq : U → U → Prop) (.min .before) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton]
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

private lemma iNbhd_eq_singleton {U : Type u} (j : NbhdType) (x : U) :
    iNbhd (Eq : U → U → Prop) j x = {x} := by
  have haux : ∀ t : U, (({t} : Set U) ∩ {x}).Nonempty ↔ t = x := fun t ↦
    ⟨fun ⟨_, hzt, hzx⟩ ↦ (Set.mem_singleton_iff.mp hzt).symm.trans (Set.mem_singleton_iff.mp hzx),
      fun ht ↦ ⟨t, rfl, ht⟩⟩
  have ha : iNbhd (Eq : U → U → Prop) (.base .after) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton, haux]
  have hb : iNbhd (Eq : U → U → Prop) (.base .before) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton, haux]
  have hma : iNbhd (Eq : U → U → Prop) (.min .after) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton, haux]
  have hmb : iNbhd (Eq : U → U → Prop) (.min .before) x = {x} := by
    ext t; simp [omegaNbhd_eq_singleton, haux]
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

end PrivateHelpers

/-! ## Example `e2`: Disproof of the converse inclusion $\omega_j(s) \subseteq \mathbb{I}_j^K(s)$ -/

section ExampleE2

/-- The binary relation `{(3, 3)}` on `Fin 4` (encoding `{(t, t)}` on `{p, q, s, t}`). -/
def ex2Rel (x y : Fin 4) : Prop :=
  x = 3 ∧ y = 3

lemma ex2Rel_def : ex2Rel = fun x y : Fin 4 ↦ x = 3 ∧ y = 3 := by
  rfl

@[simp]
lemma ex2Rel_iff {x y : Fin 4} : ex2Rel x y ↔ x = 3 ∧ y = 3 := by
  rfl

/-- The principal set ideal `{∅, {3}}` on `Fin 4`. -/
def ex2Ideal : Order.Ideal (Set (Fin 4)) :=
  Order.Ideal.principal ({3} : Set (Fin 4))

lemma ex2Ideal_def : ex2Ideal = Order.Ideal.principal ({3} : Set (Fin 4)) := by
  rfl

@[simp]
lemma mem_ex2Ideal_iff {A : Set (Fin 4)} : A ∈ ex2Ideal ↔ A ⊆ ({3} : Set (Fin 4)) :=
  Order.Ideal.mem_principal

/-- The four-point $\mathbb{I}$-$G$ approximation space `(Fin 4, ex2Rel, ex2Ideal)`. -/
def ex2Space : IGApproxSpace (Fin 4) :=
  ⟨ex2Rel, ex2Ideal⟩

lemma ex2Space_rel : ex2Space.rel = ex2Rel := by
  rfl

lemma ex2Space_ideal : ex2Space.ideal = ex2Ideal := by
  rfl

/-- `ex2Rel` is symmetric. -/
theorem ex2Rel_symm : Std.Symm ex2Rel :=
  ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩

/-- `ex2Rel` is transitive. -/
theorem ex2Rel_trans : IsTrans (Fin 4) ex2Rel :=
  ⟨fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩⟩

/-- `ex2Ideal` is a proper ideal on `Fin 4`. -/
theorem ex2Ideal_isProper : ex2Ideal.IsProper := by
  refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
  rw [mem_ex2Ideal_iff]
  intro h
  have h0 : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := h trivial
  simp at h0

/-- For every neighborhood type `j`, the $\omega_j$-neighborhood of `3` under `ex2Rel` is `{3}`. -/
theorem ex2_omegaNbhd_three (j : NbhdType) : omegaNbhd ex2Rel j 3 = {3} := by
  have ha : omegaNbhd ex2Rel (.base .after) 3 = {3} := by ext x; simp
  have hb : omegaNbhd ex2Rel (.base .before) 3 = {3} := by
    rw [omegaNbhd_before_eq_after_of_symm ex2Rel_symm]; exact ha
  have hma : omegaNbhd ex2Rel (.min .after) 3 = {3} := by
    ext x
    simp only [mem_omegaNbhd_minAfter_iff, ex2Rel_iff, Set.mem_singleton_iff, and_true]
    exact ⟨fun ⟨_, h⟩ ↦ (h 3 rfl).2, fun hx ↦ ⟨⟨3, rfl⟩, fun _ hy ↦ ⟨hy, hx⟩⟩⟩
  have hmb : omegaNbhd ex2Rel (.min .before) 3 = {3} := by
    rw [omegaNbhd_minBefore_eq_minAfter_of_symm ex2Rel_symm]; exact hma
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

/-- The after-neighborhood $\omega_a(3)$ in `ex2Space` is `{3}`. -/
theorem ex2_omegaNbhd_after_three : omegaNbhd ex2Rel (.base .after) 3 = {3} :=
  ex2_omegaNbhd_three (.base .after)

/-- For every neighborhood type `j`, the ideal-based neighborhood $\mathbb{I}_j^{\mathcal{K}}(3)$
in `ex2Space` is empty. -/
theorem ex2_idealINbhd_three (j : NbhdType) : idealINbhd ex2Rel ex2Ideal j 3 = ∅ := by
  have ha : idealINbhd ex2Rel ex2Ideal (.base .after) 3 = ∅ := by
    ext x
    simp only [mem_idealINbhd_after_iff, ex2_omegaNbhd_three, mem_ex2Ideal_iff,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact Set.inter_subset_right
  have hma : idealINbhd ex2Rel ex2Ideal (.min .after) 3 = ∅ := by
    ext x
    simp only [mem_idealINbhd_minAfter_iff, ex2_omegaNbhd_three, mem_ex2Ideal_iff,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact Set.inter_subset_right
  cases j with
  | base b => rw [idealINbhd_base_eq_after_of_symm ex2Rel_symm, ha]
  | min b => rw [idealINbhd_min_eq_minAfter_of_symm ex2Rel_symm, hma]

/-- The ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(3)$ in `ex2Space` is empty. -/
theorem ex2_idealINbhd_after_three : idealINbhd ex2Rel ex2Ideal (.base .after) 3 = ∅ :=
  ex2_idealINbhd_three (.base .after)

/-- For every `j : NbhdType`, $\omega_j(3) \nsubseteq \mathbb{I}_j^{\mathcal{K}}(3)$ in
`ex2Space`. -/
theorem ex2_not_omega_subset_idealI :
    ∀ j : NbhdType, ¬ omegaNbhd ex2Rel j 3 ⊆ idealINbhd ex2Rel ex2Ideal j 3 := by
  intro j hsub
  rw [ex2_omegaNbhd_three, ex2_idealINbhd_three] at hsub
  exact hsub rfl

/-- Universal refutation of the converse inclusion $\omega_j(s) \subseteq
\mathbb{I}_j^{\mathcal{K}}(s)$ for symmetric transitive relations and proper set ideals. -/
theorem refute_converse_thm_t4_item1 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Symm R → IsTrans U R → K.IsProper →
          ∀ (j : NbhdType) (s : U), omegaNbhd R j s ⊆ idealINbhd R K j s) := by
  intro h
  exact ex2_not_omega_subset_idealI (.base .after)
    (h (Fin 4) ex2Rel ex2Ideal ex2Rel_symm ex2Rel_trans ex2Ideal_isProper (.base .after) 3)

end ExampleE2

/-! ## Example `e3`: Refutation of $\tau^{\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}} \subseteq
\tau^{\mathbb{I}_j^{\mathcal{K}}}$ for Reflexive Relations -/

section ExampleE3

/-- The reflexive relation `{(0,0), (0,2), (0,3), (1,1), (1,3), (2,2), (3,1), (3,3)}` on `Fin 4`
(encoding `{(p,p), (p,s), (p,t), (q,q), (q,t), (s,s), (t,q), (t,t)}`). -/
def ex3Rel (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) ∨
  (x = 1 ∧ (y = 1 ∨ y = 3)) ∨
  (x = 2 ∧ y = 2) ∨
  (x = 3 ∧ (y = 1 ∨ y = 3))

lemma ex3Rel_def :
    ex3Rel = fun x y : Fin 4 ↦
      (x = 0 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) ∨
      (x = 1 ∧ (y = 1 ∨ y = 3)) ∨
      (x = 2 ∧ y = 2) ∨
      (x = 3 ∧ (y = 1 ∨ y = 3)) := by
  rfl

@[simp]
lemma ex3Rel_iff {x y : Fin 4} :
    ex3Rel x y ↔
      (x = 0 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) ∨
      (x = 1 ∧ (y = 1 ∨ y = 3)) ∨
      (x = 2 ∧ y = 2) ∨
      (x = 3 ∧ (y = 1 ∨ y = 3)) := by
  rfl

private local instance instDecidableRelEx3Rel : DecidableRel ex3Rel :=
  fun _ _ ↦ decidable_of_iff _ ex3Rel_iff.symm

/-- The principal set ideal `{∅, {2}, {3}, {2, 3}}` on `Fin 4`. -/
def ex3Ideal : Order.Ideal (Set (Fin 4)) :=
  Order.Ideal.principal ({2, 3} : Set (Fin 4))

lemma ex3Ideal_def : ex3Ideal = Order.Ideal.principal ({2, 3} : Set (Fin 4)) := by
  rfl

@[simp]
lemma mem_ex3Ideal_iff {A : Set (Fin 4)} : A ∈ ex3Ideal ↔ A ⊆ ({2, 3} : Set (Fin 4)) :=
  Order.Ideal.mem_principal

/-- The four-point $\mathbb{I}$-$G$ approximation space `(Fin 4, ex3Rel, ex3Ideal)`. -/
def ex3Space : IGApproxSpace (Fin 4) :=
  ⟨ex3Rel, ex3Ideal⟩

lemma ex3Space_rel : ex3Space.rel = ex3Rel := by
  rfl

lemma ex3Space_ideal : ex3Space.ideal = ex3Ideal := by
  rfl

/-- `ex3Rel` is reflexive. -/
theorem ex3Rel_refl : Std.Refl ex3Rel :=
  ⟨fun x ↦ by simp only [ex3Rel_iff]; revert x; decide⟩

/-- `ex3Ideal` is a proper ideal on `Fin 4`. -/
theorem ex3Ideal_isProper : ex3Ideal.IsProper := by
  refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
  rw [mem_ex3Ideal_iff]
  intro h
  have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h trivial
  simp at h0

/-- In `ex3Space`, $\mathbb{I}_a^{\mathcal{K}}(0) = \{0\}$. -/
theorem ex3_idealINbhd_after_zero : idealINbhd ex3Rel ex3Ideal (.base .after) 0 = {0} := by
  ext t
  simp only [mem_idealINbhd_after_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, ex3Rel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_a^{\mathcal{K}}(1) = \{1, 3\}$. -/
theorem ex3_idealINbhd_after_one : idealINbhd ex3Rel ex3Ideal (.base .after) 1 = {1, 3} := by
  ext t
  simp only [mem_idealINbhd_after_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, ex3Rel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_a^{\mathcal{K}}(2) = \emptyset$. -/
theorem ex3_idealINbhd_after_two : idealINbhd ex3Rel ex3Ideal (.base .after) 2 = ∅ := by
  ext t
  simp only [mem_idealINbhd_after_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, ex3Rel_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_a^{\mathcal{K}}(3) = \{1, 3\}$. -/
theorem ex3_idealINbhd_after_three : idealINbhd ex3Rel ex3Ideal (.base .after) 3 = {1, 3} := by
  ext t
  simp only [mem_idealINbhd_after_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, ex3Rel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(0) = \{0\}$. -/
theorem ex3_idealINbhd_minAfter_zero : idealINbhd ex3Rel ex3Ideal (.min .after) 0 = {0} := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_minAfter_of_refl ex3Rel_refl, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(1) = \{1\}$. -/
theorem ex3_idealINbhd_minAfter_one : idealINbhd ex3Rel ex3Ideal (.min .after) 1 = {1} := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_minAfter_of_refl ex3Rel_refl, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(2) = \emptyset$. -/
theorem ex3_idealINbhd_minAfter_two : idealINbhd ex3Rel ex3Ideal (.min .after) 2 = ∅ := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_minAfter_of_refl ex3Rel_refl, Set.mem_empty_iff_false]
  revert t; decide

/-- In `ex3Space`, $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(3) = \emptyset$. -/
theorem ex3_idealINbhd_minAfter_three : idealINbhd ex3Rel ex3Ideal (.min .after) 3 = ∅ := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, mem_ex3Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_minAfter_of_refl ex3Rel_refl, Set.mem_empty_iff_false]
  revert t; decide

/-- Every subset of `Fin 4` is open in the minimal-after ideal topology of `ex3Space`. -/
theorem ex3_isOpen_minAfter_eq_univ :
    ∀ F : Set (Fin 4), (idealITopology ex3Rel ex3Ideal (.min .after)).IsOpen F := by
  intro F
  rw [idealITopology_eq, isOpen_idealNbhdTopology_iff]
  intro s hs
  rw [mem_ex3Ideal_iff]
  rcases fin4_eq_cases s with rfl | rfl | rfl | rfl
  · rw [ex3_idealINbhd_minAfter_zero]
    intro x hx; exact False.elim (hx.2 (by rwa [Set.mem_singleton_iff.mp hx.1]))
  · rw [ex3_idealINbhd_minAfter_one]
    intro x hx; exact False.elim (hx.2 (by rwa [Set.mem_singleton_iff.mp hx.1]))
  · rw [ex3_idealINbhd_minAfter_two, Set.empty_sdiff]; exact Set.empty_subset _
  · rw [ex3_idealINbhd_minAfter_three, Set.empty_sdiff]; exact Set.empty_subset _

/-- The minimal-after ideal topology on `ex3Space` is the discrete topology `⊥`. -/
theorem ex3_idealITopology_minAfter_eq_bot :
    idealITopology ex3Rel ex3Ideal (.min .after) = ⊥ := by
  refine TopologicalSpace.ext (funext fun F ↦ propext ?_)
  change (idealITopology ex3Rel ex3Ideal (.min .after)).IsOpen F ↔ True
  exact iff_true_intro (ex3_isOpen_minAfter_eq_univ F)

/-- A subset `F` of `Fin 4` is open in the after-ideal topology of `ex3Space` if and only if
`3 ∈ F → 1 ∈ F`. -/
theorem ex3_isOpen_after_iff :
    ∀ F : Set (Fin 4),
      (idealITopology ex3Rel ex3Ideal (.base .after)).IsOpen F ↔ (3 ∈ F → 1 ∈ F) := by
  intro F
  rw [idealITopology_eq, isOpen_idealNbhdTopology_iff]
  constructor
  · intro hOpen h3
    have hsub : idealINbhd ex3Rel ex3Ideal (.base .after) 3 \ F ⊆ ({2, 3} : Set (Fin 4)) :=
      mem_ex3Ideal_iff.mp (hOpen 3 h3)
    rw [ex3_idealINbhd_after_three] at hsub
    by_contra h1
    have hmem : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hsub ⟨by simp, h1⟩
    simp at hmem
  · intro h31 s hs
    rw [mem_ex3Ideal_iff]
    rcases fin4_eq_cases s with rfl | rfl | rfl | rfl
    · rw [ex3_idealINbhd_after_zero]
      intro x hx; exact False.elim (hx.2 (by rwa [Set.mem_singleton_iff.mp hx.1]))
    · rw [ex3_idealINbhd_after_one]
      intro x hx
      rcases hx.1 with rfl | rfl
      · exact False.elim (hx.2 hs)
      · exact Or.inr rfl
    · rw [ex3_idealINbhd_after_two, Set.empty_sdiff]; exact Set.empty_subset _
    · rw [ex3_idealINbhd_after_three]
      intro x hx
      rcases hx.1 with rfl | rfl
      · exact False.elim (hx.2 (h31 hs))
      · exact False.elim (hx.2 hs)

/-- Exact twelve-subset enumeration of the open sets in the after-ideal topology of `ex3Space`. -/
theorem ex3_isOpen_after_iff_mem_enum :
    ∀ F : Set (Fin 4),
      (idealITopology ex3Rel ex3Ideal (.base .after)).IsOpen F ↔
        F ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {1, 3},
              {0, 1, 2}, {0, 1, 3}, {1, 2, 3}, Set.univ} : Set (Set (Fin 4))) := by
  intro F
  rw [ex3_isOpen_after_iff]
  constructor
  · intro h31
    by_cases h0 : (0 : Fin 4) ∈ F <;> by_cases h1 : (1 : Fin 4) ∈ F <;>
      by_cases h2 : (2 : Fin 4) ∈ F <;> by_cases h3 : (3 : Fin 4) ∈ F
    · have hF : F = Set.univ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {0, 1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {0, 1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · exact False.elim (h1 (h31 h3))
    · have hF : F = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · exact False.elim (h1 (h31 h3))
    · have hF : F = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {1, 2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · have hF : F = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · exact False.elim (h1 (h31 h3))
    · have hF : F = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
    · exact False.elim (h1 (h31 h3))
    · have hF : F = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hF]
  · intro hF h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all

/-- The singleton `{3}` is open in the minimal-after ideal topology of `ex3Space` but not in the
after-ideal topology. -/
theorem ex3_not_minTop_subset_baseTop :
    ∃ F : Set (Fin 4),
      (idealITopology ex3Rel ex3Ideal (.min .after)).IsOpen F ∧
        ¬ (idealITopology ex3Rel ex3Ideal (.base .after)).IsOpen F := by
  refine ⟨{3}, ex3_isOpen_minAfter_eq_univ {3}, ?_⟩
  rw [ex3_isOpen_after_iff]
  intro h
  have h1 : (1 : Fin 4) ∈ ({3} : Set (Fin 4)) := h rfl
  simp at h1

/-- Universal refutation of the claimed reflexive topological inclusion
$\tau^{\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}} \subseteq
\tau^{\mathbb{I}_j^{\mathcal{K}}}$. -/
theorem refute_alShami2024_prop5_4_item5 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Refl R → K.IsProper →
          ∀ (j : BaseNbhdType) (F : Set U),
            (idealITopology R K (.min j)).IsOpen F → (idealITopology R K (.base j)).IsOpen F) := by
  intro h
  rcases ex3_not_minTop_subset_baseTop with ⟨F, hMin, hNotBase⟩
  exact hNotBase (h (Fin 4) ex3Rel ex3Ideal ex3Rel_refl ex3Ideal_isProper .after F hMin)

end ExampleE3

/-! ## Remark `rem3-2`: Universal Non-Implications for All Neighborhood Types -/

section Remark32

private def rem3BaseRel (x y : Fin 3) : Prop :=
  x = y ∨ x = 0 ∨ y = 0

private lemma rem3BaseRel_symm : Std.Symm rem3BaseRel :=
  ⟨fun x y ↦ by dsimp only [rem3BaseRel]; revert x y; decide⟩

private lemma rem3Base_idealINbhd_one :
    idealINbhd rem3BaseRel (Order.Ideal.principal ({0} : Set (Fin 3))) (.base .after) 1 =
      {0, 1} := by
  ext t
  simp only [mem_idealINbhd_after_iff, Order.Ideal.mem_principal, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, rem3BaseRel, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert t; decide

private lemma rem3Base_idealINbhd_two :
    idealINbhd rem3BaseRel (Order.Ideal.principal ({0} : Set (Fin 3))) (.base .after) 2 =
      {0, 2} := by
  ext t
  simp only [mem_idealINbhd_after_iff, Order.Ideal.mem_principal, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, rem3BaseRel, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert t; decide

private def rem3MinRel (x y : Fin 5) : Prop :=
  x = y ∨
  (x.val < 3 ∧ y.val < 3) ∨
  (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
  (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2)

private lemma rem3MinRel_iff (x y : Fin 5) :
    rem3MinRel x y ↔
      x = y ∨
      (x.val < 3 ∧ y.val < 3) ∨
      (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
      (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by
  rfl

private local instance instDecidableRelRem3MinRel : DecidableRel rem3MinRel :=
  fun x y ↦ decidable_of_iff _ (rem3MinRel_iff x y).symm

private lemma rem3MinRel_refl : Std.Refl rem3MinRel :=
  ⟨fun _ ↦ Or.inl rfl⟩

private lemma rem3MinRel_symm : Std.Symm rem3MinRel :=
  ⟨fun x y ↦ by dsimp only [rem3MinRel]; revert x y; decide⟩

private lemma rem3Min_idealINbhd_one :
    idealINbhd rem3MinRel (Order.Ideal.principal ({0} : Set (Fin 5))) (.min .after) 1 =
      {0, 1, 3} := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, Order.Ideal.mem_principal, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minAfter_of_refl rem3MinRel_refl,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

private lemma rem3Min_idealINbhd_two :
    idealINbhd rem3MinRel (Order.Ideal.principal ({0} : Set (Fin 5))) (.min .after) 2 =
      {0, 2, 4} := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, Order.Ideal.mem_principal, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minAfter_of_refl rem3MinRel_refl,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- For every neighborhood type `j`, there exists a finite equivalence (hence serial, reflexive,
symmetric, transitive, preorder, and similarity) relation and a proper set ideal for which
$\rho_j(x) \nsubseteq \mathbb{I}_j^{\mathcal{K}}(x)$ at some point `x`. -/
theorem remark_3_2_item1 :
    ∀ j : NbhdType,
      ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (R : U → U → Prop) (K : Order.Ideal (Set U)),
        IsEquiv U R ∧ IsSerial R ∧ K.IsProper ∧
          ∃ x : U, ¬ rhoNbhd R j x ⊆ idealINbhd R K j x := by
  intro j
  let K : Order.Ideal (Set (Fin 2)) := Order.Ideal.principal ({0} : Set (Fin 2))
  have hK : K.IsProper := by
    refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
    change ¬ (Set.univ ⊆ ({0} : Set (Fin 2)))
    intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h trivial
    simp at h1
  have hEquiv : IsEquiv (Fin 2) (Eq : Fin 2 → Fin 2 → Prop) :=
    { refl := fun _ ↦ rfl
      symm := fun _ _ h ↦ h.symm
      trans := fun _ _ _ h1 h2 ↦ h1.trans h2 }
  have hEmpty : idealINbhd (Eq : Fin 2 → Fin 2 → Prop) K j 0 = ∅ := by
    have ha : idealINbhd (Eq : Fin 2 → Fin 2 → Prop) K (.base .after) 0 = ∅ := by
      ext t
      simp only [mem_idealINbhd_after_iff, omegaNbhd_eq_singleton, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact Order.Ideal.mem_principal.mpr Set.inter_subset_right
    have hma : idealINbhd (Eq : Fin 2 → Fin 2 → Prop) K (.min .after) 0 = ∅ := by
      ext t
      simp only [mem_idealINbhd_minAfter_iff, omegaNbhd_eq_singleton, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact Order.Ideal.mem_principal.mpr Set.inter_subset_right
    cases j with
    | base b => rw [idealINbhd_base_eq_after_of_symm hEquiv.toSymm K b 0, ha]
    | min b => rw [idealINbhd_min_eq_minAfter_of_symm hEquiv.toSymm K b 0, hma]
  refine ⟨Fin 2, inferInstance, inferInstance, Eq, K, hEquiv, isSerial_of_refl hEquiv.toRefl,
    hK, 0, ?_⟩
  rw [hEmpty]
  intro hsub
  exact hsub (mem_rhoNbhd_self Eq j 0)

/-- For every neighborhood type `j`, nonemptiness of $\omega_j(x) \cap \omega_j(y)$ does not
imply $\omega_j(x) \cap \omega_j(y) \notin \mathcal{K}$ for a proper ideal $\mathcal{K}$. -/
theorem remark_3_2_item2 :
    ∀ j : NbhdType,
      ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (R : U → U → Prop) (K : Order.Ideal (Set U)),
        K.IsProper ∧
          ∃ x y : U,
            (omegaNbhd R j x ∩ omegaNbhd R j y).Nonempty ∧
              omegaNbhd R j x ∩ omegaNbhd R j y ∈ K := by
  intro j
  let K : Order.Ideal (Set (Fin 2)) := Order.Ideal.principal ({0} : Set (Fin 2))
  have hK : K.IsProper := by
    refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
    change ¬ (Set.univ ⊆ ({0} : Set (Fin 2)))
    intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h trivial
    simp at h1
  refine ⟨Fin 2, inferInstance, inferInstance, Eq, K, hK, 0, 0, ?_, ?_⟩
  · rw [omegaNbhd_eq_singleton, Set.inter_self]
    exact Set.singleton_nonempty 0
  · rw [omegaNbhd_eq_singleton, Set.inter_self]
    exact Order.Ideal.mem_principal.mpr (Set.Subset.refl _)

/-- For every neighborhood type `j`, nonemptiness of
$\mathbb{I}_j^{\mathcal{K}}(x) \cap \mathbb{I}_j^{\mathcal{K}}(y)$ does not imply
$\mathbb{I}_j^{\mathcal{K}}(x) \cap \mathbb{I}_j^{\mathcal{K}}(y) \notin \mathcal{K}$ for a
proper ideal $\mathcal{K}$. -/
theorem remark_3_2_item3 :
    ∀ j : NbhdType,
      ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (R : U → U → Prop) (K : Order.Ideal (Set U)),
        K.IsProper ∧
          ∃ x y : U,
            (idealINbhd R K j x ∩ idealINbhd R K j y).Nonempty ∧
              idealINbhd R K j x ∩ idealINbhd R K j y ∈ K := by
  intro j
  cases j with
  | base b =>
    let K : Order.Ideal (Set (Fin 3)) := Order.Ideal.principal ({0} : Set (Fin 3))
    have hK : K.IsProper := by
      refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
      change ¬ (Set.univ ⊆ ({0} : Set (Fin 3)))
      intro h
      have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h trivial
      simp at h1
    have hInter : idealINbhd rem3BaseRel K (.base b) 1 ∩ idealINbhd rem3BaseRel K (.base b) 2 =
        {0} := by
      rw [idealINbhd_base_eq_after_of_symm rem3BaseRel_symm K b 1,
        idealINbhd_base_eq_after_of_symm rem3BaseRel_symm K b 2,
        rem3Base_idealINbhd_one, rem3Base_idealINbhd_two]
      ext x; fin_cases x <;> simp
    refine ⟨Fin 3, inferInstance, inferInstance, rem3BaseRel, K, hK, 1, 2, ?_, ?_⟩
    · rw [hInter]; exact Set.singleton_nonempty 0
    · rw [hInter]; exact Order.Ideal.mem_principal.mpr (Set.Subset.refl _)
  | min b =>
    let K : Order.Ideal (Set (Fin 5)) := Order.Ideal.principal ({0} : Set (Fin 5))
    have hK : K.IsProper := by
      refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
      change ¬ (Set.univ ⊆ ({0} : Set (Fin 5)))
      intro h
      have h1 : (1 : Fin 5) ∈ ({0} : Set (Fin 5)) := h trivial
      simp at h1
    have hInter : idealINbhd rem3MinRel K (.min b) 1 ∩ idealINbhd rem3MinRel K (.min b) 2 =
        {0} := by
      rw [idealINbhd_min_eq_minAfter_of_symm rem3MinRel_symm K b 1,
        idealINbhd_min_eq_minAfter_of_symm rem3MinRel_symm K b 2,
        rem3Min_idealINbhd_one, rem3Min_idealINbhd_two]
      ext x; fin_cases x <;> simp
    refine ⟨Fin 5, inferInstance, inferInstance, rem3MinRel, K, hK, 1, 2, ?_, ?_⟩
    · rw [hInter]; exact Set.singleton_nonempty 0
    · rw [hInter]; exact Order.Ideal.mem_principal.mpr (Set.Subset.refl _)

end Remark32

/-! ## Reflexive Topological Non-Inclusion Remark (Lines 567–568) -/

section ReflexiveTopologyRemark

private lemma le_fin3_omega_minAfter (s : Fin 3) :
    omegaNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .after) s =
      omegaNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .after) s := by
  ext t
  simp only [mem_omegaNbhd_minAfter_iff, mem_omegaNbhd_after_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h s (le_refl s), fun hst ↦ ⟨⟨s, le_refl s⟩, fun _ hxs ↦ hxs.trans hst⟩⟩

private lemma le_fin3_omega_minBefore (s : Fin 3) :
    omegaNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .before) s =
      omegaNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .before) s := by
  ext t
  simp only [mem_omegaNbhd_minBefore_iff, mem_omegaNbhd_before_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h s (le_refl s), fun hts ↦ ⟨⟨s, le_refl s⟩, fun _ hsx ↦ hts.trans hsx⟩⟩

private lemma le_fin3_rhoNbhd (j : NbhdType) (s : Fin 3) :
    rhoNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) j s = {s} := by
  have ha : rhoNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .after) s = {s} := by
    ext t
    simp only [mem_rhoNbhd_after_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hst : s ≤ t := mem_omegaNbhd_after_iff.mp (h ▸ mem_omegaNbhd_after_iff.mpr (le_refl t))
    have hts : t ≤ s :=
      mem_omegaNbhd_after_iff.mp (h.symm ▸ mem_omegaNbhd_after_iff.mpr (le_refl s))
    exact le_antisymm hts hst
  have hb : rhoNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .before) s = {s} := by
    ext t
    simp only [mem_rhoNbhd_before_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hts : t ≤ s := mem_omegaNbhd_before_iff.mp (h ▸ mem_omegaNbhd_before_iff.mpr (le_refl t))
    have hst : s ≤ t :=
      mem_omegaNbhd_before_iff.mp (h.symm ▸ mem_omegaNbhd_before_iff.mpr (le_refl s))
    exact le_antisymm hts hst
  have hma : rhoNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .after) s = {s} := by
    ext t
    simp only [mem_rhoNbhd_minAfter_iff, le_fin3_omega_minAfter, ← mem_rhoNbhd_after_iff]
    exact Set.ext_iff.mp ha t
  have hmb : rhoNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .before) s = {s} := by
    ext t
    simp only [mem_rhoNbhd_minBefore_iff, le_fin3_omega_minBefore, ← mem_rhoNbhd_before_iff]
    exact Set.ext_iff.mp hb t
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

private lemma le_fin3_idealINbhd_bot_one (j : NbhdType) :
    idealINbhd (· ≤ · : Fin 3 → Fin 3 → Prop) ⊥ j 1 = Set.univ := by
  rw [idealINbhd_bot]
  have ha : iNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .after) 1 = Set.univ := by
    ext t
    simp only [mem_iNbhd_after_iff, Set.mem_univ, iff_true]
    exact ⟨2, mem_omegaNbhd_after_iff.mpr (Fin.le_last t),
      mem_omegaNbhd_after_iff.mpr (by decide)⟩
  have hb : iNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.base .before) 1 = Set.univ := by
    ext t
    simp only [mem_iNbhd_before_iff, Set.mem_univ, iff_true]
    exact ⟨0, mem_omegaNbhd_before_iff.mpr (Fin.zero_le t),
      mem_omegaNbhd_before_iff.mpr (Fin.zero_le 1)⟩
  have hma : iNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .after) 1 = Set.univ := by
    ext t
    simp only [mem_iNbhd_minAfter_iff, le_fin3_omega_minAfter, ← mem_iNbhd_after_iff]
    exact Set.ext_iff.mp ha t
  have hmb : iNbhd (· ≤ · : Fin 3 → Fin 3 → Prop) (.min .before) 1 = Set.univ := by
    ext t
    simp only [mem_iNbhd_minBefore_iff, le_fin3_omega_minBefore, ← mem_iNbhd_before_iff]
    exact Set.ext_iff.mp hb t
  cases j with
  | base b =>
    cases b with
    | after => exact ha | before => exact hb
    | inter => simp [ha, hb] | union => simp [ha, hb]
  | min b =>
    cases b with
    | after => exact hma | before => exact hmb
    | inter => simp [hma, hmb] | union => simp [hma, hmb]

/-- For every neighborhood type `j`, there exists a finite reflexive relation and a proper set
ideal such that the ideal adhesion topology $\tau^{\rho_j^{\mathcal{K}}}$ is not contained in
$\tau^{\mathbb{I}_j^{\mathcal{K}}}$. -/
theorem remark_reflexive_not_rhoTop_subset_idealITop :
    ∀ j : NbhdType,
      ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Refl R ∧ K.IsProper ∧
          ∃ F : Set U,
            (idealRhoTopology R K j).IsOpen F ∧ ¬ (idealITopology R K j).IsOpen F := by
  intro j
  refine ⟨Fin 3, inferInstance, inferInstance, (· ≤ ·), ⊥, ⟨fun _ ↦ le_refl _⟩,
    bot_ideal_isProper, {1}, ?_, ?_⟩
  · rw [idealRhoTopology_eq, isOpen_idealNbhdTopology_iff]
    intro s hs
    rw [le_fin3_rhoNbhd, Set.mem_singleton_iff.mp hs, Set.sdiff_self]
    exact (⊥ : Order.Ideal (Set (Fin 3))).bot_mem
  · rw [idealITopology_eq, isOpen_idealNbhdTopology_iff]
    intro hOpen
    have hmem : idealINbhd (· ≤ · : Fin 3 → Fin 3 → Prop) ⊥ j 1 \ {1} = ∅ :=
      mem_bot_ideal_iff.mp (hOpen 1 rfl)
    rw [le_fin3_idealINbhd_bot_one] at hmem
    have h0 : (0 : Fin 3) ∈ (Set.univ \ ({1} : Set (Fin 3))) := ⟨trivial, by simp⟩
    rw [hmem] at h0
    exact h0

/-- Universal refutation of the claimed reflexive topological inclusion
$\tau^{\rho_j^{\mathcal{K}}} \subseteq \tau^{\mathbb{I}_j^{\mathcal{K}}}$. -/
theorem refute_alShami2024_prop5_4_item8 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Refl R → K.IsProper →
          ∀ (j : NbhdType) (F : Set U),
            (idealRhoTopology R K j).IsOpen F → (idealITopology R K j).IsOpen F) := by
  intro h
  rcases remark_reflexive_not_rhoTop_subset_idealITop (.base .after) with
    ⟨U, hFin, hNe, R, K, hRefl, hK, F, hRho, hNotI⟩
  exact hNotI (h U R K hRefl hK (.base .after) F hRho)

end ReflexiveTopologyRemark

/-! ## Formal Witnesses for Source Discrepancies -/

section SourceErrata

/-- For any finite universe `U` and nonempty subset `F`, the denominator cardinality
`|improvedUpperApprox R K j F ∪ F|` of the improved accuracy measure is nonzero, so the accuracy
measure of a nonempty subset is never an indefinite `0/0` ratio. -/
theorem errata_line488_nonempty_accuracy_denom_ne_zero {U : Type u} [Finite U]
    (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType)
    {F : Set U} (hF : F.Nonempty) :
    (improvedUpperApprox R K j F ∪ F).ncard ≠ 0 := by
  rw [improvedUpperApprox_eq]
  exact (idealAccuracyApprox_denom_pos (idealINbhd R K j) K hF).ne'

/-- Specialization of `errata_line488_nonempty_accuracy_denom_ne_zero` to a singleton `{p}`. -/
theorem errata_line488_singleton_accuracy_denom_ne_zero {U : Type u} [Finite U]
    (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) (p : U) :
    (improvedUpperApprox R K j {p} ∪ {p}).ncard ≠ 0 :=
  errata_line488_nonempty_accuracy_denom_ne_zero R K j (Set.singleton_nonempty p)

/-- The improved upper approximation of the full universe `Set.univ` is always a subset of
`Set.univ`. -/
theorem errata_line499_improvedUpperApprox_subset_univ {U : Type u}
    (R : U → U → Prop) (K : Order.Ideal (Set U)) (j : NbhdType) :
    improvedUpperApprox R K j Set.univ ⊆ Set.univ :=
  Set.subset_univ _

/-- Counterexample on `(Fin 2, Eq, ⊥)` showing that for a reflexive relation and proper set ideal,
both $\rho_j(x) \subseteq \mathbb{I}_j^{\mathcal{K}}(x)$ and
$\tau^{\rho_j^{\mathcal{K}}} \subseteq \tau^{\mathbb{I}_j^{\mathcal{K}}}$ can hold for all
`j : NbhdType` and all points `x`. -/
theorem errata_line567_literal_universal_counterexample :
    Std.Refl (Eq : Fin 2 → Fin 2 → Prop) ∧
      (⊥ : Order.Ideal (Set (Fin 2))).IsProper ∧
      (∀ (j : NbhdType) (x : Fin 2),
        rhoNbhd (Eq : Fin 2 → Fin 2 → Prop) j x ⊆
          idealINbhd (Eq : Fin 2 → Fin 2 → Prop) ⊥ j x) ∧
      (∀ (j : NbhdType) (F : Set (Fin 2)),
        (idealRhoTopology (Eq : Fin 2 → Fin 2 → Prop) ⊥ j).IsOpen F →
          (idealITopology (Eq : Fin 2 → Fin 2 → Prop) ⊥ j).IsOpen F) := by
  refine ⟨⟨fun _ ↦ rfl⟩, bot_ideal_isProper, ?_, ?_⟩
  · intro j x
    rw [rhoNbhd_eq_singleton, idealINbhd_bot, iNbhd_eq_singleton]
  · intro j F hF
    rw [idealITopology_eq]
    rw [idealRhoTopology_eq] at hF
    refine isOpen_idealNbhdTopology_of_subset (fun s ↦ ?_) hF
    rw [idealINbhd_bot, iNbhd_eq_singleton, rhoNbhd_eq_singleton]

/-- Formal refutation of the literal universally-quantified reading of the reflexive remark
asserting that $\rho_j(x) \nsubseteq \mathbb{I}_j^{\mathcal{K}}(x)$ and
$\tau^{\rho_j^{\mathcal{K}}} \nsubseteq \tau^{\mathbb{I}_j^{\mathcal{K}}}$ hold for every
reflexive relation and proper ideal. -/
theorem refute_line567_literal_universal :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Refl R → K.IsProper →
          ∀ (j : NbhdType) (x : U), ¬ rhoNbhd R j x ⊆ idealINbhd R K j x) ∧
      ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
        Std.Refl R → K.IsProper →
          ∀ j : NbhdType,
            ¬ ∀ F : Set U,
              (idealRhoTopology R K j).IsOpen F → (idealITopology R K j).IsOpen F) := by
  rcases errata_line567_literal_universal_counterexample with ⟨hRefl, hK, hSub, hTop⟩
  exact ⟨fun h ↦ h (Fin 2) Eq ⊥ hRefl hK (.base .after) 0 (hSub (.base .after) 0),
    fun h ↦ h (Fin 2) Eq ⊥ hRefl hK (.base .after) (hTop (.base .after))⟩

end SourceErrata

end Papers.arxiv_2412_05284

end
