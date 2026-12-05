module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The operator
   of relative complementation", arXiv:2409.12291, https://arxiv.org/abs/2409.12291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Order.ModularLattice
public import Papers.arxiv_2409_12291.Defs

/-!
# Complemented Lattices and Induced Relative Complements

This module formalizes Section 2 of Chajda and Länger on complemented lattices and the
construction of relative complements $(u \vee x) \wedge y$ and $(u \wedge y) \vee x$ in an
interval $[x, y]$ from global complements (or general elements $u$).

## Main declarations

- `Papers.arxiv_2409_12291.upperInduced_eq_lowerInduced_of_isModularLattice`: in any modular
  bounded lattice, $\overline{x}_{ab} = \widehat{x}_{ab}$ whenever $a \le b$.
- `Papers.arxiv_2409_12291.upperInduced_subset_relComplElem_of_isModularLattice`,
  `Papers.arxiv_2409_12291.lowerInduced_subset_relComplElem_of_isModularLattice`: in a modular
  bounded lattice, $\overline{x}_{ab} = \widehat{x}_{ab} \subseteq x^{ab}$ for every
  $x \in [a, b]$.
- `Papers.arxiv_2409_12291.IsModularLattice.isRelativelyComplemented_of_complementedLattice`:
  every modular complemented lattice is relatively complemented.
- `Papers.arxiv_2409_12291.mem_relComplElem_iff_of_induced_eq`: characterization of when
  $v := (u \vee x) \wedge y = (u \wedge y) \vee x$ belongs to $z^{xy}$ in an arbitrary lattice.
- `Papers.arxiv_2409_12291.IsModularLattice.mem_relComplElem_iff_induced`: specialized
  characterization $(d \vee a) \wedge b \in c^{ab} \iff (d \vee a) \wedge c = a \wedge
  (d \wedge b) \vee c = b$ in a modular lattice.
- `Papers.arxiv_2409_12291.Ex1Lattice`: the 10-element non-modular complemented lattice
  $\mathbf{N}_5 \times \mathbf{2}$, together with its 10 named elements and five interval
  analyses.

## Source correspondence

From `main.tex` (`arXiv:2409.12291`, Section 2, lines 94–208):

- Lemma 2.1 (lines 109–111): `upperInduced_eq_lowerInduced_of_isModularLattice`,
  `upperInduced_subset_relComplElem_of_isModularLattice`,
  `lowerInduced_subset_relComplElem_of_isModularLattice`,
  `IsModularLattice.isRelativelyComplemented_of_complementedLattice`.
- Proposition 2.2 (lines 115–124): `mem_relComplElem_iff_of_induced_eq`.
- Remark 2.3 (lines 140–142): `IsModularLattice.mem_relComplElem_iff_induced`.
- Example 2.4 (lines 146–207): `Ex1Lattice`, `ex1_0`–`ex1_1`,
  `ex1Lattice_not_isModularLattice`, `ex1Lattice_complementedLattice`, and the five cases
  `ex1_d_mem_relComplElem_g`, `ex1_e_notMem_relComplElem_f`, `ex1_g_mem_relComplElem_f`,
  `ex1_a_mem_relComplElem_b`, `ex1_c_mem_relComplElem_b`, `ex1_relComplElem_a_h_f` (note that
  line 200 of `main.tex` prints `=0\vee e=d=(b\wedge h)\vee e` as a typographical slip for
  `=0\vee e=e=(b\wedge h)\vee e`; both outer expressions equal $e$, formalized in `ex1_case2_b`).
-/

public section

namespace Papers.arxiv_2409_12291

section InducedRelativeComplements

/-- In an arbitrary lattice, if $x \le y$, $z \in [x, y]$, and $u$ satisfies
$(u \vee x) \wedge y = (u \wedge y) \vee x$, then $v := (u \vee x) \wedge y$ belongs to $z^{xy}$
if and only if $(u \vee x) \wedge z = x$ and $(u \wedge y) \vee z = y$. -/
theorem mem_relComplElem_iff_of_induced_eq
    {L : Type*} [Lattice L] {x y z u : L} (hxy : x ≤ y) (hz : z ∈ Set.Icc x y)
    (h1 : (u ⊔ x) ⊓ y = (u ⊓ y) ⊔ x) :
    (u ⊔ x) ⊓ y ∈ relComplElem x y z ↔ (u ⊔ x) ⊓ z = x ∧ (u ⊓ y) ⊔ z = y := by
  rw [mem_relComplElem_iff]
  have hv_mem : (u ⊔ x) ⊓ y ∈ Set.Icc x y := ⟨le_inf le_sup_right hxy, inf_le_right⟩
  constructor
  · rintro ⟨_, hsup, hinf⟩
    refine ⟨?_, ?_⟩
    · calc
        (u ⊔ x) ⊓ z = (u ⊔ x) ⊓ (z ⊓ y) := by rw [inf_of_le_left hz.2]
        _ = z ⊓ ((u ⊔ x) ⊓ y) := by rw [inf_comm z y, ← inf_assoc, inf_comm]
        _ = x := hinf
    · calc
        (u ⊓ y) ⊔ z = (u ⊓ y) ⊔ (x ⊔ z) := by rw [sup_of_le_right hz.1]
        _ = z ⊔ ((u ⊓ y) ⊔ x) := by ac_rfl
        _ = z ⊔ ((u ⊔ x) ⊓ y) := by rw [← h1]
        _ = y := hsup
  · rintro ⟨hinf', hsup'⟩
    refine ⟨hv_mem, ?_, ?_⟩
    · calc
        z ⊔ ((u ⊔ x) ⊓ y) = z ⊔ ((u ⊓ y) ⊔ x) := by rw [h1]
        _ = (u ⊓ y) ⊔ (x ⊔ z) := by ac_rfl
        _ = (u ⊓ y) ⊔ z := by rw [sup_of_le_right hz.1]
        _ = y := hsup'
    · calc
        z ⊓ ((u ⊔ x) ⊓ y) = (u ⊔ x) ⊓ (z ⊓ y) := by rw [inf_comm, inf_assoc, inf_comm y z]
        _ = (u ⊔ x) ⊓ z := by rw [inf_of_le_left hz.2]
        _ = x := hinf'

/-- In a modular lattice, for $a \le b$, $c \in [a, b]$, and any $d$, we have
$(d \vee a) \wedge b \in c^{ab}$ if and only if $(d \vee a) \wedge c = a$ and
$(d \wedge b) \vee c = b$. -/
theorem IsModularLattice.mem_relComplElem_iff_induced
    {L : Type*} [Lattice L] [IsModularLattice L] {a b c d : L}
    (hab : a ≤ b) (hc : c ∈ Set.Icc a b) :
    (d ⊔ a) ⊓ b ∈ relComplElem a b c ↔ (d ⊔ a) ⊓ c = a ∧ (d ⊓ b) ⊔ c = b := by
  have h1 : (d ⊔ a) ⊓ b = (d ⊓ b) ⊔ a := by
    rw [sup_comm d a, sup_inf_assoc_of_le d hab, sup_comm]
  exact mem_relComplElem_iff_of_induced_eq hab hc h1

/-- In a modular bounded lattice, the upper and lower induced complement sets coincide:
$\overline{x}_{ab} = \widehat{x}_{ab}$ whenever $a \le b$. -/
theorem upperInduced_eq_lowerInduced_of_isModularLattice
    {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {a b : L} (hab : a ≤ b) (x : L) :
    upperInduced a b x = lowerInduced a b x := by
  ext v
  simp only [mem_upperInduced_iff, mem_lowerInduced_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [sup_comm u a, sup_inf_assoc_of_le u hab, sup_comm]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [sup_comm u a, sup_inf_assoc_of_le u hab, sup_comm]

/-- In a modular bounded lattice, $\overline{x}_{ab} \subseteq x^{ab}$ for every $a \le b$ and
$x \in [a, b]$. -/
theorem upperInduced_subset_relComplElem_of_isModularLattice
    {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {a b : L} (hab : a ≤ b) {x : L} (hx : x ∈ Set.Icc a b) :
    upperInduced a b x ⊆ relComplElem a b x := by
  intro v hv
  rw [mem_upperInduced_iff] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rw [mem_complElem_iff] at hu
  rw [IsModularLattice.mem_relComplElem_iff_induced hab hx]
  refine ⟨?_, ?_⟩
  · calc
      (u ⊔ a) ⊓ x = (a ⊔ u) ⊓ x := by rw [sup_comm]
      _ = a ⊔ u ⊓ x := sup_inf_assoc_of_le u hx.1
      _ = a ⊔ x ⊓ u := by rw [inf_comm]
      _ = a := by rw [hu.2, sup_bot_eq]
  · calc
      (u ⊓ b) ⊔ x = b ⊓ u ⊔ x := by rw [inf_comm]
      _ = b ⊓ (u ⊔ x) := inf_sup_assoc_of_le u hx.2
      _ = b ⊓ (x ⊔ u) := by rw [sup_comm]
      _ = b := by rw [hu.1, inf_top_eq]

/-- In a modular bounded lattice, $\widehat{x}_{ab} \subseteq x^{ab}$ for every $a \le b$ and
$x \in [a, b]$. -/
theorem lowerInduced_subset_relComplElem_of_isModularLattice
    {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {a b : L} (hab : a ≤ b) {x : L} (hx : x ∈ Set.Icc a b) :
    lowerInduced a b x ⊆ relComplElem a b x := by
  rw [← upperInduced_eq_lowerInduced_of_isModularLattice hab x]
  exact upperInduced_subset_relComplElem_of_isModularLattice hab hx

/-- Every modular complemented lattice is relatively complemented. -/
theorem IsModularLattice.isRelativelyComplemented_of_complementedLattice
    {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L] :
    IsRelativelyComplemented L := by
  rw [isRelativelyComplemented_iff_forall_nonempty]
  intro a b hab x hx
  obtain ⟨u, hu⟩ := complementedLattice_iff_forall_complElem_nonempty.mp inferInstance x
  refine ⟨(u ⊔ a) ⊓ b, upperInduced_subset_relComplElem_of_isModularLattice hab hx ?_⟩
  rw [mem_upperInduced_iff]
  exact ⟨u, hu, rfl⟩

end InducedRelativeComplements

section NonModularCounterexample

/-- The 10-element non-modular complemented lattice $\mathbf{N}_5 \times \mathbf{2}$, consisting
of two parallel pentagons $\{0, a, b, c, d\}$ and $\{e, f, g, h, 1\}$ with $0 < b < d$,
$0 < a < c < d$, $e < g < 1$, $e < f < h < 1$, and $0 < e$, $a < f$, $b < g$, $c < h$,
$d < 1$. -/
abbrev Ex1Lattice := PentagonN5 × Bool

/-- Element $0$ of `Ex1Lattice`. -/
@[expose] def ex1_0 : Ex1Lattice := (.bot, false)

/-- Element $a$ of `Ex1Lattice`. -/
@[expose] def ex1_a : Ex1Lattice := (.a, false)

/-- Element $b$ of `Ex1Lattice`. -/
@[expose] def ex1_b : Ex1Lattice := (.c, false)

/-- Element $c$ of `Ex1Lattice`. -/
@[expose] def ex1_c : Ex1Lattice := (.b, false)

/-- Element $d$ of `Ex1Lattice`. -/
@[expose] def ex1_d : Ex1Lattice := (.top, false)

/-- Element $e$ of `Ex1Lattice`. -/
@[expose] def ex1_e : Ex1Lattice := (.bot, true)

/-- Element $f$ of `Ex1Lattice`. -/
@[expose] def ex1_f : Ex1Lattice := (.a, true)

/-- Element $g$ of `Ex1Lattice`. -/
@[expose] def ex1_g : Ex1Lattice := (.c, true)

/-- Element $h$ of `Ex1Lattice`. -/
@[expose] def ex1_h : Ex1Lattice := (.b, true)

/-- Element $1$ of `Ex1Lattice`. -/
@[expose] def ex1_1 : Ex1Lattice := (.top, true)

/-- Unfolding lemma for `ex1_0`. -/
lemma ex1_0_def : ex1_0 = ((.bot : PentagonN5), false) := rfl

/-- Unfolding lemma for `ex1_a`. -/
lemma ex1_a_def : ex1_a = ((.a : PentagonN5), false) := rfl

/-- Unfolding lemma for `ex1_b`. -/
lemma ex1_b_def : ex1_b = ((.c : PentagonN5), false) := rfl

/-- Unfolding lemma for `ex1_c`. -/
lemma ex1_c_def : ex1_c = ((.b : PentagonN5), false) := rfl

/-- Unfolding lemma for `ex1_d`. -/
lemma ex1_d_def : ex1_d = ((.top : PentagonN5), false) := rfl

/-- Unfolding lemma for `ex1_e`. -/
lemma ex1_e_def : ex1_e = ((.bot : PentagonN5), true) := rfl

/-- Unfolding lemma for `ex1_f`. -/
lemma ex1_f_def : ex1_f = ((.a : PentagonN5), true) := rfl

/-- Unfolding lemma for `ex1_g`. -/
lemma ex1_g_def : ex1_g = ((.c : PentagonN5), true) := rfl

/-- Unfolding lemma for `ex1_h`. -/
lemma ex1_h_def : ex1_h = ((.b : PentagonN5), true) := rfl

/-- Unfolding lemma for `ex1_1`. -/
lemma ex1_1_def : ex1_1 = ((.top : PentagonN5), true) := rfl

private instance instDecidableLEEx1Lattice : DecidableLE Ex1Lattice :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 ≤ y.1 ∧ x.2 ≤ y.2))

private instance instDecidableLTEx1Lattice : DecidableLT Ex1Lattice :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Ex1Lattice` has cardinality $10$. -/
theorem card_ex1Lattice : Fintype.card Ex1Lattice = 10 := by decide

/-- `ex1_0` is the bottom element $\bot$ of `Ex1Lattice`. -/
theorem ex1_0_eq_bot : ex1_0 = ⊥ := rfl

/-- `ex1_1` is the top element $\top$ of `Ex1Lattice`. -/
theorem ex1_1_eq_top : ex1_1 = ⊤ := rfl

/-- Exhaustive covering/order chains among the 10 elements of `Ex1Lattice`. -/
theorem ex1_order_relations :
    ex1_0 < ex1_b ∧ ex1_b < ex1_d ∧ ex1_0 < ex1_a ∧ ex1_a < ex1_c ∧ ex1_c < ex1_d ∧
    ex1_e < ex1_g ∧ ex1_g < ex1_1 ∧ ex1_e < ex1_f ∧ ex1_f < ex1_h ∧ ex1_h < ex1_1 ∧
    ex1_0 < ex1_e ∧ ex1_a < ex1_f ∧ ex1_b < ex1_g ∧ ex1_c < ex1_h ∧ ex1_d < ex1_1 := by
  decide

/-- `Ex1Lattice` is not modular: $a \le c$, yet $(a \vee b) \wedge c = c \ne a =
a \vee (b \wedge c)$. -/
theorem ex1Lattice_not_isModularLattice : ¬ IsModularLattice Ex1Lattice := by
  intro hMod
  have hac : ex1_a ≤ ex1_c := by decide
  have heq : (ex1_a ⊔ ex1_b) ⊓ ex1_c = ex1_a ⊔ (ex1_b ⊓ ex1_c) :=
    @sup_inf_assoc_of_le Ex1Lattice _ hMod ex1_a ex1_b ex1_c hac
  have hlhs : (ex1_a ⊔ ex1_b) ⊓ ex1_c = ex1_c := rfl
  have hrhs : ex1_a ⊔ (ex1_b ⊓ ex1_c) = ex1_a := rfl
  rw [hlhs, hrhs] at heq
  cases heq

/-- `Ex1Lattice` is a complemented lattice. -/
theorem ex1Lattice_complementedLattice : ComplementedLattice Ex1Lattice := by
  refine ⟨fun ⟨p, b⟩ ↦ ?_⟩
  cases p <;> cases b
  · exact ⟨ex1_1, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_d, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_g, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_b, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_g, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_b, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_h, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_c, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_e, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩
  · exact ⟨ex1_0, mem_complElem_iff.mpr ⟨by decide, by decide⟩⟩

/-- First case: $g \in [b, 1]$. -/
theorem ex1_g_mem_Icc_b_1 : ex1_g ∈ Set.Icc ex1_b ex1_1 := by decide

/-- First case: $g^+ = \{a, c\}$ in `Ex1Lattice`. -/
theorem ex1_complElem_g : complElem ex1_g = {ex1_a, ex1_c} := by
  ext ⟨p, b⟩
  rw [mem_complElem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases p <;> cases b <;> decide

/-- First case with $a \in g^+$: $(a \vee b) \wedge 1 = d = (a \wedge 1) \vee b$,
$(a \vee b) \wedge g = b$, and $(a \wedge 1) \vee g = 1$. -/
theorem ex1_case1_a :
    (ex1_a ⊔ ex1_b) ⊓ ex1_1 = ex1_d ∧ (ex1_a ⊓ ex1_1) ⊔ ex1_b = ex1_d ∧
    (ex1_a ⊔ ex1_b) ⊓ ex1_g = ex1_b ∧ (ex1_a ⊓ ex1_1) ⊔ ex1_g = ex1_1 := by
  decide

/-- First case with $c \in g^+$: $(c \vee b) \wedge 1 = d = (c \wedge 1) \vee b$,
$(c \vee b) \wedge g = b$, and $(c \wedge 1) \vee g = 1$. -/
theorem ex1_case1_c :
    (ex1_c ⊔ ex1_b) ⊓ ex1_1 = ex1_d ∧ (ex1_c ⊓ ex1_1) ⊔ ex1_b = ex1_d ∧
    (ex1_c ⊔ ex1_b) ⊓ ex1_g = ex1_b ∧ (ex1_c ⊓ ex1_1) ⊔ ex1_g = ex1_1 := by
  decide

/-- First case conclusion: $d \in g^{b1}$. -/
theorem ex1_d_mem_relComplElem_g : ex1_d ∈ relComplElem ex1_b ex1_1 ex1_g := by
  have hb1 : ex1_b ≤ ex1_1 := by decide
  obtain ⟨h1l, h1r, h2l, h2r⟩ := ex1_case1_a
  rw [← h1l]
  exact (mem_relComplElem_iff_of_induced_eq hb1 ex1_g_mem_Icc_b_1 (h1l.trans h1r.symm)).mpr
    ⟨h2l, h2r⟩

/-- Second case: $f \in [e, h]$. -/
theorem ex1_f_mem_Icc_e_h : ex1_f ∈ Set.Icc ex1_e ex1_h := by decide

/-- Second and third cases: $f^+ = \{b\}$ in `Ex1Lattice`. -/
theorem ex1_complElem_f : complElem ex1_f = {ex1_b} := by
  ext ⟨p, b⟩
  rw [mem_complElem_iff]
  simp only [Set.mem_singleton_iff]
  cases p <;> cases b <;> decide

/-- Second case with $b \in f^+$: $(b \vee e) \wedge h = e = (b \wedge h) \vee e$ and
$(b \vee e) \wedge f = e$, while $(b \wedge h) \vee f = f \ne h$. -/
theorem ex1_case2_b :
    (ex1_b ⊔ ex1_e) ⊓ ex1_h = ex1_e ∧ (ex1_b ⊓ ex1_h) ⊔ ex1_e = ex1_e ∧
    (ex1_b ⊔ ex1_e) ⊓ ex1_f = ex1_e ∧ (ex1_b ⊓ ex1_h) ⊔ ex1_f = ex1_f ∧ ex1_f ≠ ex1_h := by
  decide

/-- Second case conclusion: $e \notin f^{eh}$. -/
theorem ex1_e_notMem_relComplElem_f : ex1_e ∉ relComplElem ex1_e ex1_h ex1_f := by
  intro hmem
  have heh : ex1_e ≤ ex1_h := by decide
  obtain ⟨h1l, h1r, _, h2r, hne⟩ := ex1_case2_b
  conv_rhs at hmem => rw [← h1l]
  rw [mem_relComplElem_iff_of_induced_eq heh ex1_f_mem_Icc_e_h (h1l.trans h1r.symm)] at hmem
  exact hne (h2r.symm.trans hmem.2)

/-- Third case: $f \in [e, 1]$. -/
theorem ex1_f_mem_Icc_e_1 : ex1_f ∈ Set.Icc ex1_e ex1_1 := by decide

/-- Third case with $b \in f^+$: $(b \vee e) \wedge 1 = g = (b \wedge 1) \vee e$,
$(b \vee e) \wedge f = e$, and $(b \wedge 1) \vee f = 1$. -/
theorem ex1_case3_b :
    (ex1_b ⊔ ex1_e) ⊓ ex1_1 = ex1_g ∧ (ex1_b ⊓ ex1_1) ⊔ ex1_e = ex1_g ∧
    (ex1_b ⊔ ex1_e) ⊓ ex1_f = ex1_e ∧ (ex1_b ⊓ ex1_1) ⊔ ex1_f = ex1_1 := by
  decide

/-- Third case conclusion: $g \in f^{e1}$. -/
theorem ex1_g_mem_relComplElem_f : ex1_g ∈ relComplElem ex1_e ex1_1 ex1_f := by
  have he1 : ex1_e ≤ ex1_1 := by decide
  obtain ⟨h1l, h1r, h2l, h2r⟩ := ex1_case3_b
  rw [← h1l]
  exact (mem_relComplElem_iff_of_induced_eq he1 ex1_f_mem_Icc_e_1 (h1l.trans h1r.symm)).mpr
    ⟨h2l, h2r⟩

/-- Fourth case: $b \in [0, d]$. -/
theorem ex1_b_mem_Icc_0_d : ex1_b ∈ Set.Icc ex1_0 ex1_d := by decide

/-- Fourth case: $b^+ = \{f, h\}$ in `Ex1Lattice`. -/
theorem ex1_complElem_b : complElem ex1_b = {ex1_f, ex1_h} := by
  ext ⟨p, b⟩
  rw [mem_complElem_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  cases p <;> cases b <;> decide

/-- Fourth case with $f \in b^+$: $(f \vee 0) \wedge d = a = (f \wedge d) \vee 0$,
$(f \vee 0) \wedge b = 0$, and $(f \wedge d) \vee b = d$. -/
theorem ex1_case4_f :
    (ex1_f ⊔ ex1_0) ⊓ ex1_d = ex1_a ∧ (ex1_f ⊓ ex1_d) ⊔ ex1_0 = ex1_a ∧
    (ex1_f ⊔ ex1_0) ⊓ ex1_b = ex1_0 ∧ (ex1_f ⊓ ex1_d) ⊔ ex1_b = ex1_d := by
  decide

/-- Fourth case with $h \in b^+$: $(h \vee 0) \wedge d = c = (h \wedge d) \vee 0$,
$(h \vee 0) \wedge b = 0$, and $(h \wedge d) \vee b = d$. -/
theorem ex1_case4_h :
    (ex1_h ⊔ ex1_0) ⊓ ex1_d = ex1_c ∧ (ex1_h ⊓ ex1_d) ⊔ ex1_0 = ex1_c ∧
    (ex1_h ⊔ ex1_0) ⊓ ex1_b = ex1_0 ∧ (ex1_h ⊓ ex1_d) ⊔ ex1_b = ex1_d := by
  decide

/-- Fourth case first conclusion: $a \in b^{0d}$. -/
theorem ex1_a_mem_relComplElem_b : ex1_a ∈ relComplElem ex1_0 ex1_d ex1_b := by
  have h0d : ex1_0 ≤ ex1_d := by decide
  obtain ⟨h1l, h1r, h2l, h2r⟩ := ex1_case4_f
  rw [← h1l]
  exact (mem_relComplElem_iff_of_induced_eq h0d ex1_b_mem_Icc_0_d (h1l.trans h1r.symm)).mpr
    ⟨h2l, h2r⟩

/-- Fourth case second conclusion: $c \in b^{0d}$. -/
theorem ex1_c_mem_relComplElem_b : ex1_c ∈ relComplElem ex1_0 ex1_d ex1_b := by
  have h0d : ex1_0 ≤ ex1_d := by decide
  obtain ⟨h1l, h1r, h2l, h2r⟩ := ex1_case4_h
  rw [← h1l]
  exact (mem_relComplElem_iff_of_induced_eq h0d ex1_b_mem_Icc_0_d (h1l.trans h1r.symm)).mpr
    ⟨h2l, h2r⟩

/-- Fifth case: $f \in [a, h]$. -/
theorem ex1_f_mem_Icc_a_h : ex1_f ∈ Set.Icc ex1_a ex1_h := by decide

/-- Fifth case failure of condition (1) for $b \in f^+$:
$(b \vee a) \wedge h = c \ne a = (b \wedge h) \vee a$. -/
theorem ex1_case5_b :
    (ex1_b ⊔ ex1_a) ⊓ ex1_h = ex1_c ∧ (ex1_b ⊓ ex1_h) ⊔ ex1_a = ex1_a ∧ ex1_c ≠ ex1_a := by
  decide

/-- Fifth case conclusion: even though condition (1) fails for $b \in f^+$, $f^{ah} = \{c\}$. -/
theorem ex1_relComplElem_a_h_f : relComplElem ex1_a ex1_h ex1_f = {ex1_c} := by
  ext ⟨p, b⟩
  rw [mem_relComplElem_iff]
  simp only [Set.mem_singleton_iff]
  cases p <;> cases b <;> decide

end NonModularCounterexample

end Papers.arxiv_2409_12291
