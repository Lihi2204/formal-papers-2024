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

/-!
# Counterexamples and Universal Refutations of Erroneous Claims

This module formalizes the four finite counterexample $\mathbb{I}$-$G$ approximation spaces from
Section 3 of `arXiv:2412.05284v1` (Examples `\label{e1}`, and
`\label{e5}`), verifies every neighborhood value reported in those examples, and proves the
resulting universal refutations of items (3), (4), and (5) of Theorem 3.4 and item (3) of
Proposition 4.3 of Al-Shami and Hosny (2024). All results are proved under standard Lean axioms.

Finite universes are modeled on Mathlib's canonical `Fin 4` (`0 = p`, `1 = q`, `2 = s`, `3 = t`)
and `Fin 3` (`0 = p`, `1 = q`, `2 = s`), with finite principal set ideals built via
`Order.Ideal.principal`.

## Main declarations

* `Papers.arxiv_2412_05284.ex1Rel`, `ex1Ideal`, `ex1Space`, `ex1Rel_refl`,
  `ex1_not_rho_subset_idealI`, `ex1_not_omega_subset_idealI`, `refute_alShami2024_thm3_4_item3`:
  reflexive counterexample space (`Example \label{e1}`), all 24 neighborhoods at `3`, and
  universal refutation of the claimed reflexive inclusion.
* `Papers.arxiv_2412_05284.ex18Rel`, `ex18Ideal`, `ex18Space`, `ex18Rel_serial`,
  `ex18_not_rho_subset_idealI`, `refute_alShami2024_thm3_4_item4`:
  serial counterexample space (`Example \label{e18}`), all 16 after-neighborhoods across `Fin 4`,
  and universal refutation of the claimed serial inclusion.
* `Papers.arxiv_2412_05284.ex4Rel`, `ex4Ideal`, `ex4Space`, `ex4Rel_trans`,
  `ex4_idealI_ne_min_before`, `refute_alShami2024_thm3_4_item5`,
  `ex4_errata_idealI_eq_min_inter`, `ex4_errata_idealI_eq_min_union_zero`:
  transitive counterexample space (`Example \label{e4}`), all 24 before/minimal-before
  neighborhoods across `Fin 4`, universal refutation of the claimed transitive inclusion, and
  witnesses documenting the unbound index `j` erratum in Example `\label{e4}`.
* `Papers.arxiv_2412_05284.ex5Rel`, `ex5Ideal`, `ex5Space`, `ex5Rel_isPreorder`,
  `ex5_not_omega_subset_idealI`, `ex5_not_rho_subset_idealI_two`,
  `ex5_improvedUpperApprox_univ`, `refute_alShami2024_prop4_3_item3`:
  preorder counterexample space (`Example \label{e5}`), all 9 after-neighborhoods across `Fin 3`,
  and universal refutation of the claimed upper-approximation inclusion for `Set.univ`.

## Source correspondence

Corresponds to `arXiv:2412.05284v1`, Section 3: Theorem `\label{t3}` (items 3–5), Examples
`\label{e1}`, and `\label{e5}`, together with the refutation of
Proposition 4.3(3) of Al-Shami and Hosny (2024) following Table 2.

## Formalization Notes

In the final sentence of Example `\label{e4}` (`arXiv:2412.05284v1`), the paper writes
$\mathbb{I}_j^{\mathcal{K}}(x) \neq \mathbb{I}_{\langle j \rangle}^{\mathcal{K}}(x)$ for all
$x \in U$ with an unbound index $j$ instead of $j = b$. While this holds for $j = b$
(`ex4_idealI_ne_min_before`), it fails for $j = i$ at every $x \in U$
(`ex4_errata_idealI_eq_min_inter`) and for $j = u$ at $x = p$
(`ex4_errata_idealI_eq_min_union_zero`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_05284

private lemma isProper_principal_singleton {U : Type*} {a b : U} (hab : a ≠ b) :
    (Order.Ideal.principal ({b} : Set U)).IsProper := by
  rw [Order.Ideal.isProper_principal_iff]
  intro h
  have ha : a ∈ ({b} : Set U) := h.symm ▸ Set.mem_univ a
  exact hab ha

/-! ### Reflexive counterexample space (`Fin 4`) -/

section ReflexiveCounterexample

/-- Reflexive relation on `Fin 4` (`0 = p`, `1 = q`, `2 = s`, `3 = t`) consisting of the diagonal
together with `(0, 2)`, `(0, 3)`, `(1, 3)`, and `(3, 1)`. -/
def ex1Rel (x y : Fin 4) : Prop :=
  x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)

lemma ex1Rel_iff (x y : Fin 4) :
    ex1Rel x y ↔
      x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by
  rfl

private local instance instDecidableRelEx1Rel : DecidableRel ex1Rel :=
  fun x y ↦ decidable_of_iff _ (ex1Rel_iff x y).symm

/-- Principal set ideal `{∅, {3}}` on `Fin 4` for the reflexive counterexample space. -/
def ex1Ideal : Order.Ideal (Set (Fin 4)) :=
  Order.Ideal.principal ({3} : Set (Fin 4))

lemma ex1Ideal_def : ex1Ideal = Order.Ideal.principal ({3} : Set (Fin 4)) := by rfl

@[simp]
lemma mem_ex1Ideal_iff {A : Set (Fin 4)} : A ∈ ex1Ideal ↔ A ⊆ {3} := by
  rw [ex1Ideal_def, Order.Ideal.mem_principal]

/-- The principal ideal `ex1Ideal` is a proper ideal on `Fin 4`. -/
theorem ex1Ideal_isProper : ex1Ideal.IsProper := by
  rw [ex1Ideal_def]
  exact isProper_principal_singleton (by decide : (0 : Fin 4) ≠ 3)

/-- The reflexive $\mathbb{I}$-$G$ approximation space `(Fin 4, ex1Rel, ex1Ideal)`. -/
def ex1Space : IGApproxSpace (Fin 4) := ⟨ex1Rel, ex1Ideal⟩

@[simp]
lemma ex1Space_rel : ex1Space.rel = ex1Rel := by rfl

@[simp]
lemma ex1Space_ideal : ex1Space.ideal = ex1Ideal := by rfl

/-- The relation `ex1Rel` is reflexive on `Fin 4`. -/
theorem ex1Rel_refl : Std.Refl ex1Rel :=
  ⟨fun x ↦ (ex1Rel_iff x x).mpr (Or.inl rfl)⟩

/-- After-neighborhood $\omega_a(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_after_three : omegaNbhd ex1Rel (.base .after) 3 = {1, 3} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Before-neighborhood $\omega_b(3) = \{0, 1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_before_three : omegaNbhd ex1Rel (.base .before) 3 = {0, 1, 3} := by
  ext t; simp only [mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Intersection-neighborhood $\omega_i(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_inter_three : omegaNbhd ex1Rel (.base .inter) 3 = {1, 3} := by
  rw [omegaNbhd_inter, ex1_omegaNbhd_after_three, ex1_omegaNbhd_before_three]
  ext t; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Union-neighborhood $\omega_u(3) = \{0, 1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_union_three : omegaNbhd ex1Rel (.base .union) 3 = {0, 1, 3} := by
  rw [omegaNbhd_union, ex1_omegaNbhd_after_three, ex1_omegaNbhd_before_three]
  ext t; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Minimal-after neighborhood $\omega_{\langle a \rangle}(3) = \{3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_minAfter_three : omegaNbhd ex1Rel (.min .after) 3 = {3} := by
  ext t; simp only [mem_omegaNbhd_minAfter_iff, Set.mem_singleton_iff]; revert t; decide

/-- Minimal-before neighborhood $\omega_{\langle b \rangle}(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_minBefore_three : omegaNbhd ex1Rel (.min .before) 3 = {1, 3} := by
  ext t; simp only [mem_omegaNbhd_minBefore_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Minimal-intersection neighborhood $\omega_{\langle i \rangle}(3) = \{3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_minInter_three : omegaNbhd ex1Rel (.min .inter) 3 = {3} := by
  rw [omegaNbhd_minInter, ex1_omegaNbhd_minAfter_three, ex1_omegaNbhd_minBefore_three]
  ext t; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Minimal-union neighborhood $\omega_{\langle u \rangle}(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_omegaNbhd_minUnion_three : omegaNbhd ex1Rel (.min .union) 3 = {1, 3} := by
  rw [omegaNbhd_minUnion, ex1_omegaNbhd_minAfter_three, ex1_omegaNbhd_minBefore_three]
  ext t; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_after_three : rhoNbhd ex1Rel (.base .after) 3 = {1, 3} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion before-neighborhood $\rho_b(3) = \{3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_before_three : rhoNbhd ex1Rel (.base .before) 3 = {3} := by
  ext t; simp only [mem_rhoNbhd_before_iff, Set.ext_iff, mem_omegaNbhd_before_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion intersection-neighborhood $\rho_i(3) = \{3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_inter_three : rhoNbhd ex1Rel (.base .inter) 3 = {3} := by
  rw [rhoNbhd_inter, ex1_rhoNbhd_after_three, ex1_rhoNbhd_before_three]
  ext t; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Adhesion union-neighborhood $\rho_u(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_union_three : rhoNbhd ex1Rel (.base .union) 3 = {1, 3} := by
  rw [rhoNbhd_union, ex1_rhoNbhd_after_three, ex1_rhoNbhd_before_three]
  ext t; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-after neighborhood $\rho_{\langle a \rangle}(3) = \{3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_minAfter_three : rhoNbhd ex1Rel (.min .after) 3 = {3} := by
  ext t; simp only [mem_rhoNbhd_minAfter_iff, Set.ext_iff, mem_omegaNbhd_minAfter_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-before neighborhood $\rho_{\langle b \rangle}(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_minBefore_three : rhoNbhd ex1Rel (.min .before) 3 = {1, 3} := by
  ext t; simp only [mem_rhoNbhd_minBefore_iff, Set.ext_iff, mem_omegaNbhd_minBefore_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-intersection neighborhood $\rho_{\langle i \rangle}(3) = \{3\}$ for
`ex1Rel`. -/
theorem ex1_rhoNbhd_minInter_three : rhoNbhd ex1Rel (.min .inter) 3 = {3} := by
  rw [rhoNbhd_minInter, ex1_rhoNbhd_minAfter_three, ex1_rhoNbhd_minBefore_three]
  ext t; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Adhesion minimal-union neighborhood $\rho_{\langle u \rangle}(3) = \{1, 3\}$ for `ex1Rel`. -/
theorem ex1_rhoNbhd_minUnion_three : rhoNbhd ex1Rel (.min .union) 3 = {1, 3} := by
  rw [rhoNbhd_minUnion, ex1_rhoNbhd_minAfter_three, ex1_rhoNbhd_minBefore_three]
  ext t; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(3) = \{1, 3\}$ for `ex1Space`. -/
theorem ex1_idealINbhd_after_three : idealINbhd ex1Rel ex1Ideal (.base .after) 3 = {1, 3} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex1Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based before-neighborhood $\mathbb{I}_b^{\mathcal{K}}(3) = U$ for `ex1Space`. -/
theorem ex1_idealINbhd_before_three :
    idealINbhd ex1Rel ex1Ideal (.base .before) 3 = Set.univ := by
  ext t; simp only [mem_idealINbhd_before_iff, mem_ex1Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_before_iff, Set.mem_singleton_iff, Set.mem_univ]
  revert t; decide

/-- Ideal-based intersection-neighborhood $\mathbb{I}_i^{\mathcal{K}}(3) = \{1, 3\}$ for
`ex1Space`. -/
theorem ex1_idealINbhd_inter_three : idealINbhd ex1Rel ex1Ideal (.base .inter) 3 = {1, 3} := by
  rw [idealINbhd_inter, ex1_idealINbhd_after_three, ex1_idealINbhd_before_three, Set.inter_univ]

/-- Ideal-based union-neighborhood $\mathbb{I}_u^{\mathcal{K}}(3) = U$ for `ex1Space`. -/
theorem ex1_idealINbhd_union_three : idealINbhd ex1Rel ex1Ideal (.base .union) 3 = Set.univ := by
  rw [idealINbhd_union, ex1_idealINbhd_after_three, ex1_idealINbhd_before_three, Set.union_univ]

/-- Ideal-based minimal-after neighborhood $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(3) =
\emptyset$ for `ex1Space`. -/
theorem ex1_idealINbhd_minAfter_three : idealINbhd ex1Rel ex1Ideal (.min .after) 3 = ∅ := by
  ext t; simp only [mem_idealINbhd_minAfter_iff, mem_ex1Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minAfter_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false]; revert t; decide

/-- Ideal-based minimal-before neighborhood $\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(3) =
\{1, 3\}$ for `ex1Space`. -/
theorem ex1_idealINbhd_minBefore_three :
    idealINbhd ex1Rel ex1Ideal (.min .before) 3 = {1, 3} := by
  ext t; simp only [mem_idealINbhd_minBefore_iff, mem_ex1Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minBefore_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based minimal-intersection neighborhood
$\mathbb{I}_{\langle i \rangle}^{\mathcal{K}}(3) = \emptyset$ for `ex1Space`. -/
theorem ex1_idealINbhd_minInter_three : idealINbhd ex1Rel ex1Ideal (.min .inter) 3 = ∅ := by
  rw [idealINbhd_minInter, ex1_idealINbhd_minAfter_three, Set.empty_inter]

/-- Ideal-based minimal-union neighborhood $\mathbb{I}_{\langle u \rangle}^{\mathcal{K}}(3) =
\{1, 3\}$ for `ex1Space`. -/
theorem ex1_idealINbhd_minUnion_three :
    idealINbhd ex1Rel ex1Ideal (.min .union) 3 = {1, 3} := by
  rw [idealINbhd_minUnion, ex1_idealINbhd_minAfter_three, ex1_idealINbhd_minBefore_three,
    Set.empty_union]

/-- In `ex1Space`, $\rho_j(3) \not\subseteq \mathbb{I}_j^{\mathcal{K}}(3)$ for both
`j = .min .after` and `j = .min .inter`. -/
theorem ex1_not_rho_subset_idealI (j : NbhdType) (hj : j = .min .after ∨ j = .min .inter) :
    ¬ rhoNbhd ex1Rel j 3 ⊆ idealINbhd ex1Rel ex1Ideal j 3 := by
  rcases hj with rfl | rfl
  · rw [ex1_rhoNbhd_minAfter_three, ex1_idealINbhd_minAfter_three]
    exact fun h ↦ h (Set.mem_singleton (3 : Fin 4))
  · rw [ex1_rhoNbhd_minInter_three, ex1_idealINbhd_minInter_three]
    exact fun h ↦ h (Set.mem_singleton (3 : Fin 4))

/-- In `ex1Space`, $\omega_j(3) \not\subseteq \mathbb{I}_j^{\mathcal{K}}(3)$ for both
`j = .min .after` and `j = .min .inter`. -/
theorem ex1_not_omega_subset_idealI (j : NbhdType) (hj : j = .min .after ∨ j = .min .inter) :
    ¬ omegaNbhd ex1Rel j 3 ⊆ idealINbhd ex1Rel ex1Ideal j 3 := by
  rcases hj with rfl | rfl
  · rw [ex1_omegaNbhd_minAfter_three, ex1_idealINbhd_minAfter_three]
    exact fun h ↦ h (Set.mem_singleton (3 : Fin 4))
  · rw [ex1_omegaNbhd_minInter_three, ex1_idealINbhd_minInter_three]
    exact fun h ↦ h (Set.mem_singleton (3 : Fin 4))

/-- Universal refutation of the claimed reflexive inclusion
$\rho_j(s) \cup \omega_j(s) \subseteq \mathbb{I}_j^{\mathcal{K}}(s)$ for all proper ideals and
neighborhood types. -/
theorem refute_alShami2024_thm3_4_item3 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
      Std.Refl R → K.IsProper →
      ∀ (j : NbhdType) (s : U), rhoNbhd R j s ∪ omegaNbhd R j s ⊆ idealINbhd R K j s) := by
  intro h
  have hsub := h (Fin 4) ex1Rel ex1Ideal ex1Rel_refl ex1Ideal_isProper (.min .after) 3
  exact ex1_not_rho_subset_idealI (.min .after) (Or.inl rfl) (Set.subset_union_left.trans hsub)

end ReflexiveCounterexample

/-! ### Serial counterexample space (`Fin 4`) -/

section SerialCounterexample

/-- Serial relation on `Fin 4` (`0 = p`, `1 = q`, `2 = s`, `3 = t`) given by
`{(0, 0), (2, 0), (3, 0), (1, 3), (3, 1), (3, 3)}`. -/
def ex18Rel (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = 3 ∧ y = 0) ∨
    (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 3)

lemma ex18Rel_iff (x y : Fin 4) :
    ex18Rel x y ↔
      (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0) ∨ (x = 3 ∧ y = 0) ∨
        (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 3) := by
  rfl

private local instance instDecidableRelEx18Rel : DecidableRel ex18Rel :=
  fun x y ↦ decidable_of_iff _ (ex18Rel_iff x y).symm

/-- Principal set ideal `{∅, {3}}` on `Fin 4` for the serial counterexample space. -/
def ex18Ideal : Order.Ideal (Set (Fin 4)) :=
  Order.Ideal.principal ({3} : Set (Fin 4))

lemma ex18Ideal_def : ex18Ideal = Order.Ideal.principal ({3} : Set (Fin 4)) := by rfl

@[simp]
lemma mem_ex18Ideal_iff {A : Set (Fin 4)} : A ∈ ex18Ideal ↔ A ⊆ {3} := by
  rw [ex18Ideal_def, Order.Ideal.mem_principal]

/-- The principal ideal `ex18Ideal` is a proper ideal on `Fin 4`. -/
theorem ex18Ideal_isProper : ex18Ideal.IsProper := by
  rw [ex18Ideal_def]
  exact isProper_principal_singleton (by decide : (0 : Fin 4) ≠ 3)

/-- The serial $\mathbb{I}$-$G$ approximation space `(Fin 4, ex18Rel, ex18Ideal)`. -/
def ex18Space : IGApproxSpace (Fin 4) := ⟨ex18Rel, ex18Ideal⟩

@[simp]
lemma ex18Space_rel : ex18Space.rel = ex18Rel := by rfl

@[simp]
lemma ex18Space_ideal : ex18Space.ideal = ex18Ideal := by rfl

/-- The relation `ex18Rel` is serial on `Fin 4`. -/
theorem ex18Rel_serial : IsSerial ex18Rel := by
  rw [isSerial_iff]; decide

/-- After-neighborhood $\omega_a(0) = \{0\}$ for `ex18Rel`. -/
theorem ex18_omegaNbhd_after_zero : omegaNbhd ex18Rel (.base .after) 0 = {0} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_singleton_iff]; revert t; decide

/-- After-neighborhood $\omega_a(1) = \{3\}$ for `ex18Rel`. -/
theorem ex18_omegaNbhd_after_one : omegaNbhd ex18Rel (.base .after) 1 = {3} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_singleton_iff]; revert t; decide

/-- After-neighborhood $\omega_a(2) = \{0\}$ for `ex18Rel`. -/
theorem ex18_omegaNbhd_after_two : omegaNbhd ex18Rel (.base .after) 2 = {0} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_singleton_iff]; revert t; decide

/-- After-neighborhood $\omega_a(3) = \{0, 1, 3\}$ for `ex18Rel`. -/
theorem ex18_omegaNbhd_after_three : omegaNbhd ex18Rel (.base .after) 3 = {0, 1, 3} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Adhesion after-neighborhood $\rho_a(0) = \{0, 2\}$ for `ex18Rel`. -/
theorem ex18_rhoNbhd_after_zero : rhoNbhd ex18Rel (.base .after) 0 = {0, 2} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(1) = \{1\}$ for `ex18Rel`. -/
theorem ex18_rhoNbhd_after_one : rhoNbhd ex18Rel (.base .after) 1 = {1} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(2) = \{0, 2\}$ for `ex18Rel`. -/
theorem ex18_rhoNbhd_after_two : rhoNbhd ex18Rel (.base .after) 2 = {0, 2} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(3) = \{3\}$ for `ex18Rel`. -/
theorem ex18_rhoNbhd_after_three : rhoNbhd ex18Rel (.base .after) 3 = {3} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Classical $\mathbb{I}_a$-neighborhood $\mathbb{I}_a(0) = \{0, 2, 3\}$ for `ex18Rel`. -/
theorem ex18_iNbhd_after_zero : iNbhd ex18Rel (.base .after) 0 = {0, 2, 3} := by
  ext t; simp only [mem_iNbhd_after_iff, Set.nonempty_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Classical $\mathbb{I}_a$-neighborhood $\mathbb{I}_a(1) = \{1, 3\}$ for `ex18Rel`. -/
theorem ex18_iNbhd_after_one : iNbhd ex18Rel (.base .after) 1 = {1, 3} := by
  ext t; simp only [mem_iNbhd_after_iff, Set.nonempty_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Classical $\mathbb{I}_a$-neighborhood $\mathbb{I}_a(2) = \{0, 2, 3\}$ for `ex18Rel`. -/
theorem ex18_iNbhd_after_two : iNbhd ex18Rel (.base .after) 2 = {0, 2, 3} := by
  ext t; simp only [mem_iNbhd_after_iff, Set.nonempty_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Classical $\mathbb{I}_a$-neighborhood $\mathbb{I}_a(3) = U$ for `ex18Rel`. -/
theorem ex18_iNbhd_after_three : iNbhd ex18Rel (.base .after) 3 = Set.univ := by
  ext t; simp only [mem_iNbhd_after_iff, Set.nonempty_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_univ]; revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(0) = \{0, 2, 3\}$ for
`ex18Space`. -/
theorem ex18_idealINbhd_after_zero :
    idealINbhd ex18Rel ex18Ideal (.base .after) 0 = {0, 2, 3} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex18Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(1) = \emptyset$ for `ex18Space`. -/
theorem ex18_idealINbhd_after_one : idealINbhd ex18Rel ex18Ideal (.base .after) 1 = ∅ := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex18Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(2) = \{0, 2, 3\}$ for
`ex18Space`. -/
theorem ex18_idealINbhd_after_two :
    idealINbhd ex18Rel ex18Ideal (.base .after) 2 = {0, 2, 3} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex18Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(3) = \{0, 2, 3\}$ for
`ex18Space`. -/
theorem ex18_idealINbhd_after_three :
    idealINbhd ex18Rel ex18Ideal (.base .after) 3 = {0, 2, 3} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex18Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- In `ex18Space`, $\rho_a(1) \not\subseteq \mathbb{I}_a^{\mathcal{K}}(1)$. -/
theorem ex18_not_rho_subset_idealI :
    ¬ rhoNbhd ex18Rel (.base .after) 1 ⊆ idealINbhd ex18Rel ex18Ideal (.base .after) 1 := by
  rw [ex18_rhoNbhd_after_one, ex18_idealINbhd_after_one]
  exact fun h ↦ h (Set.mem_singleton (1 : Fin 4))

/-- Universal refutation of the claimed serial inclusion
$\rho_j(s) \subseteq \mathbb{I}_j^{\mathcal{K}}(s)$ for all proper ideals and neighborhood
types. -/
theorem refute_alShami2024_thm3_4_item4 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
      IsSerial R → K.IsProper →
      ∀ (j : NbhdType) (s : U), rhoNbhd R j s ⊆ idealINbhd R K j s) := by
  intro h
  exact ex18_not_rho_subset_idealI
    (h (Fin 4) ex18Rel ex18Ideal ex18Rel_serial ex18Ideal_isProper (.base .after) 1)

end SerialCounterexample

/-! ### Transitive counterexample space (`Fin 4`) and unbound-index errata witnesses -/

section TransitiveCounterexample

/-- Transitive relation on `Fin 4` (`0 = p`, `1 = q`, `2 = s`, `3 = t`) given by
`{(0, 2), (0, 3), (0, 1), (3, 1), (3, 3)}`. -/
def ex4Rel (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 1) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 3)

lemma ex4Rel_iff (x y : Fin 4) :
    ex4Rel x y ↔
      (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 1) ∨
        (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 3) := by
  rfl

private local instance instDecidableRelEx4Rel : DecidableRel ex4Rel :=
  fun x y ↦ decidable_of_iff _ (ex4Rel_iff x y).symm

/-- Principal set ideal `{∅, {3}}` on `Fin 4` for the transitive counterexample space. -/
def ex4Ideal : Order.Ideal (Set (Fin 4)) :=
  Order.Ideal.principal ({3} : Set (Fin 4))

lemma ex4Ideal_def : ex4Ideal = Order.Ideal.principal ({3} : Set (Fin 4)) := by rfl

@[simp]
lemma mem_ex4Ideal_iff {A : Set (Fin 4)} : A ∈ ex4Ideal ↔ A ⊆ {3} := by
  rw [ex4Ideal_def, Order.Ideal.mem_principal]

/-- The principal ideal `ex4Ideal` is a proper ideal on `Fin 4`. -/
theorem ex4Ideal_isProper : ex4Ideal.IsProper := by
  rw [ex4Ideal_def]
  exact isProper_principal_singleton (by decide : (0 : Fin 4) ≠ 3)

/-- The transitive $\mathbb{I}$-$G$ approximation space `(Fin 4, ex4Rel, ex4Ideal)`. -/
def ex4Space : IGApproxSpace (Fin 4) := ⟨ex4Rel, ex4Ideal⟩

@[simp]
lemma ex4Space_rel : ex4Space.rel = ex4Rel := by rfl

@[simp]
lemma ex4Space_ideal : ex4Space.ideal = ex4Ideal := by rfl

/-- The relation `ex4Rel` is transitive on `Fin 4`. -/
theorem ex4Rel_trans : IsTrans (Fin 4) ex4Rel :=
  ⟨by decide⟩

/-- Before-neighborhood $\omega_b(0) = \emptyset$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_before_zero : omegaNbhd ex4Rel (.base .before) 0 = ∅ := by
  ext t; simp only [mem_omegaNbhd_before_iff, Set.mem_empty_iff_false]; revert t; decide

/-- Before-neighborhood $\omega_b(1) = \{0, 3\}$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_before_one : omegaNbhd ex4Rel (.base .before) 1 = {0, 3} := by
  ext t; simp only [mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Before-neighborhood $\omega_b(2) = \{0\}$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_before_two : omegaNbhd ex4Rel (.base .before) 2 = {0} := by
  ext t; simp only [mem_omegaNbhd_before_iff, Set.mem_singleton_iff]; revert t; decide

/-- Before-neighborhood $\omega_b(3) = \{0, 3\}$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_before_three : omegaNbhd ex4Rel (.base .before) 3 = {0, 3} := by
  ext t; simp only [mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Minimal-before neighborhood $\omega_{\langle b \rangle}(0) = \{0\}$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_minBefore_zero : omegaNbhd ex4Rel (.min .before) 0 = {0} := by
  ext t; simp only [mem_omegaNbhd_minBefore_iff, Set.mem_singleton_iff]; revert t; decide

/-- Minimal-before neighborhood $\omega_{\langle b \rangle}(1) = \emptyset$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_minBefore_one : omegaNbhd ex4Rel (.min .before) 1 = ∅ := by
  ext t; simp only [mem_omegaNbhd_minBefore_iff, Set.mem_empty_iff_false]; revert t; decide

/-- Minimal-before neighborhood $\omega_{\langle b \rangle}(2) = \emptyset$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_minBefore_two : omegaNbhd ex4Rel (.min .before) 2 = ∅ := by
  ext t; simp only [mem_omegaNbhd_minBefore_iff, Set.mem_empty_iff_false]; revert t; decide

/-- Minimal-before neighborhood $\omega_{\langle b \rangle}(3) = \{0, 3\}$ for `ex4Rel`. -/
theorem ex4_omegaNbhd_minBefore_three : omegaNbhd ex4Rel (.min .before) 3 = {0, 3} := by
  ext t; simp only [mem_omegaNbhd_minBefore_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Adhesion before-neighborhood $\rho_b(0) = \{0\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_before_zero : rhoNbhd ex4Rel (.base .before) 0 = {0} := by
  ext t; simp only [mem_rhoNbhd_before_iff, Set.ext_iff, mem_omegaNbhd_before_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion before-neighborhood $\rho_b(1) = \{1, 3\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_before_one : rhoNbhd ex4Rel (.base .before) 1 = {1, 3} := by
  ext t; simp only [mem_rhoNbhd_before_iff, Set.ext_iff, mem_omegaNbhd_before_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion before-neighborhood $\rho_b(2) = \{2\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_before_two : rhoNbhd ex4Rel (.base .before) 2 = {2} := by
  ext t; simp only [mem_rhoNbhd_before_iff, Set.ext_iff, mem_omegaNbhd_before_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion before-neighborhood $\rho_b(3) = \{1, 3\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_before_three : rhoNbhd ex4Rel (.base .before) 3 = {1, 3} := by
  ext t; simp only [mem_rhoNbhd_before_iff, Set.ext_iff, mem_omegaNbhd_before_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-before neighborhood $\rho_{\langle b \rangle}(0) = \{0\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_minBefore_zero : rhoNbhd ex4Rel (.min .before) 0 = {0} := by
  ext t; simp only [mem_rhoNbhd_minBefore_iff, Set.ext_iff, mem_omegaNbhd_minBefore_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-before neighborhood $\rho_{\langle b \rangle}(1) = \{1, 2\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_minBefore_one : rhoNbhd ex4Rel (.min .before) 1 = {1, 2} := by
  ext t; simp only [mem_rhoNbhd_minBefore_iff, Set.ext_iff, mem_omegaNbhd_minBefore_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-before neighborhood $\rho_{\langle b \rangle}(2) = \{1, 2\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_minBefore_two : rhoNbhd ex4Rel (.min .before) 2 = {1, 2} := by
  ext t; simp only [mem_rhoNbhd_minBefore_iff, Set.ext_iff, mem_omegaNbhd_minBefore_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion minimal-before neighborhood $\rho_{\langle b \rangle}(3) = \{3\}$ for `ex4Rel`. -/
theorem ex4_rhoNbhd_minBefore_three : rhoNbhd ex4Rel (.min .before) 3 = {3} := by
  ext t; simp only [mem_rhoNbhd_minBefore_iff, Set.ext_iff, mem_omegaNbhd_minBefore_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based before-neighborhood $\mathbb{I}_b^{\mathcal{K}}(0) = \emptyset$ for
`ex4Space`. -/
theorem ex4_idealINbhd_before_zero : idealINbhd ex4Rel ex4Ideal (.base .before) 0 = ∅ := by
  ext t; simp only [mem_idealINbhd_before_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_before_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  revert t; decide

/-- Ideal-based before-neighborhood $\mathbb{I}_b^{\mathcal{K}}(1) = \{1, 2, 3\}$ for
`ex4Space`. -/
theorem ex4_idealINbhd_before_one :
    idealINbhd ex4Rel ex4Ideal (.base .before) 1 = {1, 2, 3} := by
  ext t; simp only [mem_idealINbhd_before_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based before-neighborhood $\mathbb{I}_b^{\mathcal{K}}(2) = \{1, 2, 3\}$ for
`ex4Space`. -/
theorem ex4_idealINbhd_before_two :
    idealINbhd ex4Rel ex4Ideal (.base .before) 2 = {1, 2, 3} := by
  ext t; simp only [mem_idealINbhd_before_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based before-neighborhood $\mathbb{I}_b^{\mathcal{K}}(3) = \{1, 2, 3\}$ for
`ex4Space`. -/
theorem ex4_idealINbhd_before_three :
    idealINbhd ex4Rel ex4Ideal (.base .before) 3 = {1, 2, 3} := by
  ext t; simp only [mem_idealINbhd_before_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_before_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based minimal-before neighborhood $\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(0) =
\{0, 3\}$ for `ex4Space`. -/
theorem ex4_idealINbhd_minBefore_zero :
    idealINbhd ex4Rel ex4Ideal (.min .before) 0 = {0, 3} := by
  ext t; simp only [mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minBefore_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- Ideal-based minimal-before neighborhood $\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(1) =
\emptyset$ for `ex4Space`. -/
theorem ex4_idealINbhd_minBefore_one : idealINbhd ex4Rel ex4Ideal (.min .before) 1 = ∅ := by
  ext t; simp only [mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minBefore_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false]; revert t; decide

/-- Ideal-based minimal-before neighborhood $\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(2) =
\emptyset$ for `ex4Space`. -/
theorem ex4_idealINbhd_minBefore_two : idealINbhd ex4Rel ex4Ideal (.min .before) 2 = ∅ := by
  ext t; simp only [mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minBefore_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false]; revert t; decide

/-- Ideal-based minimal-before neighborhood $\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(3) =
\{0, 3\}$ for `ex4Space`. -/
theorem ex4_idealINbhd_minBefore_three :
    idealINbhd ex4Rel ex4Ideal (.min .before) 3 = {0, 3} := by
  ext t; simp only [mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def,
    Set.mem_inter_iff, mem_omegaNbhd_minBefore_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- For every point `x : Fin 4` in `ex4Space`,
$\mathbb{I}_b^{\mathcal{K}}(x) \neq \mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(x)$. -/
theorem ex4_idealI_ne_min_before :
    ∀ x : Fin 4,
      idealINbhd ex4Rel ex4Ideal (.base .before) x ≠
        idealINbhd ex4Rel ex4Ideal (.min .before) x := by
  rintro (x : Fin 4)
  match x with
  | 0 =>
    rw [ex4_idealINbhd_before_zero, ex4_idealINbhd_minBefore_zero]
    exact fun h ↦ (Set.ext_iff.mp h 0).mpr (Set.mem_insert (0 : Fin 4) _)
  | 1 =>
    rw [ex4_idealINbhd_before_one, ex4_idealINbhd_minBefore_one]
    exact fun h ↦ (Set.ext_iff.mp h 1).mp (Set.mem_insert (1 : Fin 4) _)
  | 2 =>
    rw [ex4_idealINbhd_before_two, ex4_idealINbhd_minBefore_two]
    exact fun h ↦ (Set.ext_iff.mp h 1).mp (Set.mem_insert (1 : Fin 4) _)
  | 3 =>
    rw [ex4_idealINbhd_before_three, ex4_idealINbhd_minBefore_three]
    intro h
    have h1 : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) :=
      (Set.ext_iff.mp h 1).mp (Set.mem_insert (1 : Fin 4) _)
    simp at h1

/-- Universal refutation of the claimed transitive inclusion
$\mathbb{I}_j^{\mathcal{K}}(s) \subseteq \mathbb{I}_{\langle j \rangle}^{\mathcal{K}}(s)$ for all
proper ideals and base neighborhood types. -/
theorem refute_alShami2024_thm3_4_item5 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
      IsTrans U R → K.IsProper →
      ∀ (j : BaseNbhdType) (s : U),
        idealINbhd R K (.base j) s ⊆ idealINbhd R K (.min j) s) := by
  intro h
  have hsub := h (Fin 4) ex4Rel ex4Ideal ex4Rel_trans ex4Ideal_isProper .before 1
  rw [ex4_idealINbhd_before_one, ex4_idealINbhd_minBefore_one] at hsub
  exact hsub (Set.mem_insert (1 : Fin 4) _)

/-- Source discrepancy witness: for the intersection index `.inter` in `ex4Space`,
$\mathbb{I}_i^{\mathcal{K}}(x) = \mathbb{I}_{\langle i \rangle}^{\mathcal{K}}(x)$ holds for every
`x : Fin 4`, showing that the concluding inequality for `ex4Space` requires `j = .before` rather
than an arbitrary base index `j`. -/
theorem ex4_errata_idealI_eq_min_inter :
    ∀ x : Fin 4,
      idealINbhd ex4Rel ex4Ideal (.base .inter) x =
        idealINbhd ex4Rel ex4Ideal (.min .inter) x := by
  intro x; ext t
  simp only [idealINbhd_inter, idealINbhd_minInter, Set.mem_inter_iff,
    mem_idealINbhd_after_iff, mem_idealINbhd_before_iff, mem_idealINbhd_minAfter_iff,
    mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def, Set.mem_singleton_iff,
    mem_omegaNbhd_after_iff, mem_omegaNbhd_before_iff, mem_omegaNbhd_minAfter_iff,
    mem_omegaNbhd_minBefore_iff]
  revert x t; decide

/-- Source discrepancy witness: for the union index `.union` at `0` (`p`) in `ex4Space`,
$\mathbb{I}_u^{\mathcal{K}}(0) = \mathbb{I}_{\langle u \rangle}^{\mathcal{K}}(0)$. -/
theorem ex4_errata_idealI_eq_min_union_zero :
    idealINbhd ex4Rel ex4Ideal (.base .union) 0 =
      idealINbhd ex4Rel ex4Ideal (.min .union) 0 := by
  ext t
  simp only [idealINbhd_union, idealINbhd_minUnion, Set.mem_union,
    mem_idealINbhd_after_iff, mem_idealINbhd_before_iff, mem_idealINbhd_minAfter_iff,
    mem_idealINbhd_minBefore_iff, mem_ex4Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    Set.mem_singleton_iff, mem_omegaNbhd_after_iff, mem_omegaNbhd_before_iff,
    mem_omegaNbhd_minAfter_iff, mem_omegaNbhd_minBefore_iff]
  revert t; decide

end TransitiveCounterexample

/-! ### Preorder counterexample space (`Fin 3`) and upper-approximation refutation -/

section PreorderCounterexample

/-- Preorder relation `(· ≤ ·)` on `Fin 3` (`0 = p`, `1 = q`, `2 = s`). -/
def ex5Rel (x y : Fin 3) : Prop := x ≤ y

lemma ex5Rel_iff (x y : Fin 3) : ex5Rel x y ↔ x ≤ y := by rfl

private local instance instDecidableRelEx5Rel : DecidableRel ex5Rel :=
  fun x y ↦ decidable_of_iff (x ≤ y) (ex5Rel_iff x y).symm

/-- Principal set ideal `{∅, {2}}` on `Fin 3` for the preorder counterexample space. -/
def ex5Ideal : Order.Ideal (Set (Fin 3)) :=
  Order.Ideal.principal ({2} : Set (Fin 3))

lemma ex5Ideal_def : ex5Ideal = Order.Ideal.principal ({2} : Set (Fin 3)) := by rfl

@[simp]
lemma mem_ex5Ideal_iff {A : Set (Fin 3)} : A ∈ ex5Ideal ↔ A ⊆ {2} := by
  rw [ex5Ideal_def, Order.Ideal.mem_principal]

/-- The principal ideal `ex5Ideal` is a proper ideal on `Fin 3`. -/
theorem ex5Ideal_isProper : ex5Ideal.IsProper := by
  rw [ex5Ideal_def]
  exact isProper_principal_singleton (by decide : (0 : Fin 3) ≠ 2)

/-- The preorder $\mathbb{I}$-$G$ approximation space `(Fin 3, ex5Rel, ex5Ideal)`. -/
def ex5Space : IGApproxSpace (Fin 3) := ⟨ex5Rel, ex5Ideal⟩

@[simp]
lemma ex5Space_rel : ex5Space.rel = ex5Rel := by rfl

@[simp]
lemma ex5Space_ideal : ex5Space.ideal = ex5Ideal := by rfl

/-- The relation `ex5Rel` is a preorder on `Fin 3`. -/
theorem ex5Rel_isPreorder : IsPreorder (Fin 3) ex5Rel :=
  { refl := fun x ↦ (ex5Rel_iff x x).mpr (le_refl x)
    trans := fun x y z hxy hyz ↦
      (ex5Rel_iff x z).mpr (le_trans ((ex5Rel_iff x y).mp hxy) ((ex5Rel_iff y z).mp hyz)) }

/-- After-neighborhood $\omega_a(0) = U$ for `ex5Rel`. -/
theorem ex5_omegaNbhd_after_zero : omegaNbhd ex5Rel (.base .after) 0 = Set.univ := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_univ]; revert t; decide

/-- After-neighborhood $\omega_a(1) = \{1, 2\}$ for `ex5Rel`. -/
theorem ex5_omegaNbhd_after_one : omegaNbhd ex5Rel (.base .after) 1 = {1, 2} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert t; decide

/-- After-neighborhood $\omega_a(2) = \{2\}$ for `ex5Rel`. -/
theorem ex5_omegaNbhd_after_two : omegaNbhd ex5Rel (.base .after) 2 = {2} := by
  ext t; simp only [mem_omegaNbhd_after_iff, Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(0) = \{0\}$ for `ex5Rel`. -/
theorem ex5_rhoNbhd_after_zero : rhoNbhd ex5Rel (.base .after) 0 = {0} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(1) = \{1\}$ for `ex5Rel`. -/
theorem ex5_rhoNbhd_after_one : rhoNbhd ex5Rel (.base .after) 1 = {1} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Adhesion after-neighborhood $\rho_a(2) = \{2\}$ for `ex5Rel`. -/
theorem ex5_rhoNbhd_after_two : rhoNbhd ex5Rel (.base .after) 2 = {2} := by
  ext t; simp only [mem_rhoNbhd_after_iff, Set.ext_iff, mem_omegaNbhd_after_iff,
    Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(0) = \{0, 1\}$ for `ex5Space`. -/
theorem ex5_idealINbhd_after_zero : idealINbhd ex5Rel ex5Ideal (.base .after) 0 = {0, 1} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex5Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(1) = \{0, 1\}$ for `ex5Space`. -/
theorem ex5_idealINbhd_after_one : idealINbhd ex5Rel ex5Ideal (.base .after) 1 = {0, 1} := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex5Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; revert t; decide

/-- Ideal-based after-neighborhood $\mathbb{I}_a^{\mathcal{K}}(2) = \emptyset$ for `ex5Space`. -/
theorem ex5_idealINbhd_after_two : idealINbhd ex5Rel ex5Ideal (.base .after) 2 = ∅ := by
  ext t; simp only [mem_idealINbhd_after_iff, mem_ex5Ideal_iff, Set.subset_def, Set.mem_inter_iff,
    mem_omegaNbhd_after_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]; revert t; decide

/-- For every `x : Fin 3` in `ex5Space`,
$\omega_a(x) \not\subseteq \mathbb{I}_a^{\mathcal{K}}(x)$. -/
theorem ex5_not_omega_subset_idealI :
    ∀ x : Fin 3,
      ¬ omegaNbhd ex5Rel (.base .after) x ⊆ idealINbhd ex5Rel ex5Ideal (.base .after) x := by
  intro x
  match x with
  | 0 =>
    rw [ex5_omegaNbhd_after_zero, ex5_idealINbhd_after_zero]
    intro h
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (Set.mem_univ (2 : Fin 3))
    simp at h2
  | 1 =>
    rw [ex5_omegaNbhd_after_one, ex5_idealINbhd_after_one]
    intro h
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      h (Set.mem_insert_of_mem _ (Set.mem_singleton (2 : Fin 3)))
    simp at h2
  | 2 =>
    rw [ex5_omegaNbhd_after_two, ex5_idealINbhd_after_two]
    exact fun h ↦ h (Set.mem_singleton (2 : Fin 3))

/-- In `ex5Space`, $\rho_a(2) \not\subseteq \mathbb{I}_a^{\mathcal{K}}(2)$. -/
theorem ex5_not_rho_subset_idealI_two :
    ¬ rhoNbhd ex5Rel (.base .after) 2 ⊆ idealINbhd ex5Rel ex5Ideal (.base .after) 2 := by
  rw [ex5_rhoNbhd_after_two, ex5_idealINbhd_after_two]
  exact fun h ↦ h (Set.mem_singleton (2 : Fin 3))

/-- In `ex5Space`, the improved upper approximation of the full universe is strictly smaller than
`Set.univ`: $R^{\star\mathbb{I}_a^{\mathcal{K}}}(U) = \{0, 1\}$. -/
theorem ex5_improvedUpperApprox_univ :
    improvedUpperApprox ex5Rel ex5Ideal (.base .after) Set.univ = {0, 1} := by
  ext s
  simp only [improvedUpperApprox_eq, mem_idealUpperApprox_iff, Set.inter_univ,
    mem_ex5Ideal_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  match s with
  | 0 =>
    rw [ex5_idealINbhd_after_zero]
    simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  | 1 =>
    rw [ex5_idealINbhd_after_one]
    simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  | 2 =>
    rw [ex5_idealINbhd_after_two]
    simp only [Set.empty_subset, not_true_eq_false]; decide

/-- Universal refutation of the claimed upper-approximation inclusion
$U \subseteq R^{\star\mathbb{I}_a^{\mathcal{K}}}(U)$ for proper ideals. -/
theorem refute_alShami2024_prop4_3_item3 :
    ¬ (∀ (U : Type) [Finite U] [Nonempty U] (R : U → U → Prop) (K : Order.Ideal (Set U)),
      K.IsProper → Set.univ ⊆ improvedUpperApprox R K (.base .after) Set.univ) := by
  intro h
  have hsub := h (Fin 3) ex5Rel ex5Ideal ex5Ideal_isProper
  rw [ex5_improvedUpperApprox_univ] at hsub
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub (Set.mem_univ (2 : Fin 3))
  simp at h2

end PreorderCounterexample

end Papers.arxiv_2412_05284

end
