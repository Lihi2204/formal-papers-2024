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

public import Papers.arxiv_2409_12291.Complemented
public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Modular Relatively Complemented Lattices

This module formalizes Theorem 4.1, Example 4.2, Theorem 4.3, and Example 4.4 of Section 4
("Modular relatively complemented lattices") of Chajda and Länger (`arXiv:2409.12291`),
characterizing when the double relative complementation operator $(x^{ab})^{ab}$ on a modular
interval $[a, b]$ is the identity, verifying this on the subspace lattice of $\mathbb{F}_2^3$,
and establishing invariance under Boolean algebras, height-two modular lattices $\mathbf M_n$,
and arbitrary direct products.

## Main declarations

- `Papers.arxiv_2409_12291.lowerInduced_eq_relComplElem_of_isModularLattice`: equality of
  $\widehat{c}_{ab}$ and $c^{ab}$ in complemented modular lattices.
- `Papers.arxiv_2409_12291.isModularLattice_Icc_relCompl_involutive_iff`: Theorem 4.1
  characterizing $(x^{ab})^{ab} = \{x\}$ on a modular interval $[a, b]$.
- `Papers.arxiv_2409_12291.FanoSubspaceLattice`,
  `Papers.arxiv_2409_12291.fanoSubspaceLattice_induced_eq`: Example 4.2 on the subspace lattice
  of $\mathbb{F}_2^3$.
- `Papers.arxiv_2409_12291.HasInvolutiveAndInducedRelCompl`,
  `Papers.arxiv_2409_12291.hasInvolutiveAndInducedRelCompl_booleanAlgebra_prod_pi_modularM`:
  Theorem 4.3 for direct products of a Boolean algebra and lattices $\mathbf M_n$.
- `Papers.arxiv_2409_12291.Ex4Lattice`,
  `Papers.arxiv_2409_12291.ex4Lattice_hasInvolutiveAndInducedRelCompl`: Example 4.4 on
  $\mathbf L_1 = \mathbf 2 \times \mathbf M_3$.

## Source correspondence

From `main.tex` (`arXiv:2409.12291`, Section 4, lines 302–530):

- Theorem 4.1 (`\label{th2}`, lines 310–316): `isModularLattice_Icc_relCompl_involutive_iff`.
- Example 4.2 (Fig. 2, lines 336–428): `FanoSubspaceLattice`, `fano_a`, `fano_b`, `fano_c`,
  `fano_h`, `fano_k`, `fano_l`, `fano_m`, `fano_n`, `fano_complElem_a`, `fano_upperInduced_a`,
  `fano_lowerInduced_a`, `fano_relComplElem_a`, `fano_relComplSet_relComplElem_a`,
  `fanoSubspaceLattice_induced_eq`.
- Theorem 4.3 (`\label{th1}`, Fig. 3, lines 465–471): `HasInvolutiveAndInducedRelCompl`,
  `hasInvolutiveAndInducedRelCompl_booleanAlgebra`, `hasInvolutiveAndInducedRelCompl_modularM`,
  `hasInvolutiveAndInducedRelCompl_modularM_fin`, `hasInvolutiveAndInducedRelCompl_pi`,
  `hasInvolutiveAndInducedRelCompl_prod`,
  `hasInvolutiveAndInducedRelCompl_booleanAlgebra_prod_pi_modularM`.
- Example 4.4 (Fig. 4, lines 479–530): `Ex4Lattice`,
  `ex4Lattice_hasInvolutiveAndInducedRelCompl`.

## Formalization Notes

None in this portion of Section 4 (note that Theorem 4.3 on line 466 writes "for possibly various
positive integers $n$", referring to the lattices $\mathbf M_n$ defined for $n \ge 3$ on
line 432).
-/

public section

namespace Papers.arxiv_2409_12291

/-! ### 1. General Modular Interval Characterization (Theorem 4.1) -/

section ModularIntervals

/-- In any complemented modular lattice, $\widehat{x}_{ab} = x^{ab}$ whenever $a \le b$ and
$x \in [a, b]$. -/
theorem lowerInduced_eq_relComplElem_of_isModularLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [ComplementedLattice L] {a b x : L} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    lowerInduced a b x = relComplElem a b x := by
  apply Set.Subset.antisymm (lowerInduced_subset_relComplElem_of_isModularLattice hab hx)
  rw [← upperInduced_eq_lowerInduced_of_isModularLattice hab x]
  intro v hv
  simp only [mem_upperInduced_iff, mem_relComplElem_iff, mem_complElem_iff, Set.mem_Icc] at hv ⊢
  obtain ⟨⟨hav, hvb⟩, hxv_sup, hxv_inf⟩ := hv
  obtain ⟨v', hxv', huv'⟩ := IsModularLattice.exists_inf_eq_and_sup_eq bot_le hav
  obtain ⟨w, hyw, huw⟩ := IsModularLattice.exists_inf_eq_and_sup_eq bot_le (le_top : b ≤ ⊤)
  have hv'y : v' ≤ b := le_sup_right.trans (huv' ▸ hvb)
  have hwy : (v' ⊔ w) ⊓ b = v' := by
    rw [sup_inf_assoc_of_le w hv'y, inf_comm w b, hyw, sup_bot_eq]
  refine ⟨v' ⊔ w, ⟨?_, ?_⟩, ?_⟩
  · have hxa : x ⊔ a = x := sup_eq_left.mpr hx.1
    rw [← hxa, sup_assoc x a (v' ⊔ w), ← sup_assoc a v' w, huv', ← sup_assoc, hxv_sup, huw]
  · rw [← inf_eq_left.mpr hx.2, inf_assoc x b (v' ⊔ w), inf_comm b (v' ⊔ w), hwy,
      ← inf_eq_right.mpr (le_sup_right : v' ≤ a ⊔ v'), huv', ← inf_assoc, hxv_inf, hxv']
  · rw [sup_right_comm, sup_comm v' a, huv', sup_inf_assoc_of_le w hvb, inf_comm w b, hyw,
      sup_bot_eq]

private lemma le_or_ge_of_relCompl_eq {L : Type*} [Lattice L] {a b x y z : L}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hz : z ∈ relComplElem a b y)
    [IsModularLattice (Set.Icc a b)]
    (hdisj : (x ⊔ y) ⊓ z = a ∨ (x ⊓ y) ⊔ z = b) : x ≤ y ∨ y ≤ x := by
  rw [mem_relComplElem_iff] at hz
  let x' : Set.Icc a b := ⟨x, hx⟩
  let y' : Set.Icc a b := ⟨y, hy⟩
  let z' : Set.Icc a b := ⟨z, hz.1⟩
  rcases hdisj with hsup | hinf
  · left
    have hmod := congr_arg Subtype.val
      (sup_inf_assoc_of_le z' (le_sup_right : y' ≤ x' ⊔ y'))
    change (y ⊔ z) ⊓ (x ⊔ y) = y ⊔ (z ⊓ (x ⊔ y)) at hmod
    rw [hz.2.1, inf_eq_right.mpr (sup_le hx.2 hy.2), inf_comm z, hsup,
      sup_eq_left.mpr hy.1] at hmod
    exact le_sup_left.trans hmod.le
  · right
    have hmod := congr_arg Subtype.val
      (sup_inf_assoc_of_le z' (inf_le_right : x' ⊓ y' ≤ y'))
    change ((x ⊓ y) ⊔ z) ⊓ y = (x ⊓ y) ⊔ (z ⊓ y) at hmod
    rw [hinf, inf_eq_right.mpr hy.2, inf_comm z, hz.2.2,
      sup_eq_left.mpr (le_inf hx.1 hy.1)] at hmod
    exact hmod.trans_le inf_le_left

private lemma self_mem_relComplSet_relComplElem {L : Type*} [Lattice L] {a b x : L}
    (hx : x ∈ Set.Icc a b) : x ∈ relComplSet a b (relComplElem a b x) := by
  rw [mem_relComplSet_iff]
  refine ⟨hx, fun u hu ↦ ?_⟩
  rw [mem_relComplElem_iff] at hu
  exact ⟨by rw [sup_comm]; exact hu.2.1, by rw [inf_comm]; exact hu.2.2⟩

private lemma eq_of_comparable_of_mem_relCompl {L : Type*} [Lattice L] {a b x y w : L}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hwx : w ∈ relComplElem a b x)
    (hwy : w ∈ relComplElem a b y) [IsModularLattice (Set.Icc a b)]
    (hcomp : x ≤ y ∨ y ≤ x) : y = x := by
  rw [mem_relComplElem_iff] at hwx hwy
  let x' : Set.Icc a b := ⟨x, hx⟩
  let y' : Set.Icc a b := ⟨y, hy⟩
  let w' : Set.Icc a b := ⟨w, hwx.1⟩
  rcases hcomp with hxy | hyx
  · have hle : x' ≤ y' := Subtype.mk_le_mk.mpr hxy
    have hmod := congr_arg Subtype.val (sup_inf_assoc_of_le w' hle)
    change (x ⊔ w) ⊓ y = x ⊔ (w ⊓ y) at hmod
    rw [hwx.2.1, inf_eq_right.mpr hy.2, inf_comm w y, hwy.2.2, sup_eq_left.mpr hx.1] at hmod
    exact hmod
  · have hle : y' ≤ x' := Subtype.mk_le_mk.mpr hyx
    have hmod := congr_arg Subtype.val (sup_inf_assoc_of_le w' hle)
    change (y ⊔ w) ⊓ x = y ⊔ (w ⊓ x) at hmod
    rw [hwy.2.1, inf_eq_right.mpr hx.2, inf_comm w x, hwx.2.2, sup_eq_left.mpr hy.1] at hmod
    exact hmod.symm

/-- **Theorem 4.1**: Let $L$ be a lattice, $a, b \in L$ with $a \le b$, and assume $[a, b]$ is
modular. Then $(x^{ab})^{ab} = \{x\}$ for all $x \in [a, b]$ if and only if for every
$x \in [a, b]$ and every $y \in (x^{ab})^{ab}$ there exists $z \in y^{ab}$ with
$(x \vee y) \wedge z = a$ or $(x \wedge y) \vee z = b$. -/
theorem isModularLattice_Icc_relCompl_involutive_iff {L : Type*} [Lattice L] {a b : L}
    (hab : a ≤ b) [IsModularLattice (Set.Icc a b)] :
    (∀ x ∈ Set.Icc a b, relComplSet a b (relComplElem a b x) = {x}) ↔
      (∀ x ∈ Set.Icc a b, ∀ y ∈ relComplSet a b (relComplElem a b x),
        ∃ z ∈ relComplElem a b y, (x ⊔ y) ⊓ z = a ∨ (x ⊓ y) ⊔ z = b) := by
  constructor
  · intro hinv x hx y hy
    rw [hinv x hx, Set.mem_singleton_iff] at hy
    subst y
    by_cases hne : (relComplElem a b x).Nonempty
    · obtain ⟨z, hz⟩ := hne
      refine ⟨z, hz, Or.inl ?_⟩
      rw [sup_idem]
      exact (mem_relComplElem_iff.mp hz).2.2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hIcc : Set.Icc a b = {x} := by simpa [hne] using hinv x hx
      have hax : a = x := Set.mem_singleton_iff.mp (hIcc ▸ ⟨le_rfl, hab⟩)
      have hbx : b = x := Set.mem_singleton_iff.mp (hIcc ▸ ⟨hab, le_rfl⟩)
      exfalso
      have hx_mem : x ∈ relComplElem a b x :=
        mem_relComplElem_iff.mpr ⟨hx, by rw [sup_idem, hbx], by rw [inf_idem, hax]⟩
      rw [hne] at hx_mem
      exact hx_mem
  · intro hcond x hx
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hx⟩
    obtain ⟨w, hw, _⟩ := hcond x hx x (self_mem_relComplSet_relComplElem hx)
    obtain ⟨z, hz, hdisj⟩ := hcond x hx y hy
    have hy_Icc : y ∈ Set.Icc a b := (mem_relComplSet_iff.mp hy).1
    obtain ⟨hwy_sup, hwy_inf⟩ := (mem_relComplSet_iff.mp hy).2 w hw
    have hwy : w ∈ relComplElem a b y :=
      mem_relComplElem_iff.mpr ⟨(mem_relComplElem_iff.mp hw).1,
        by rw [sup_comm]; exact hwy_sup, by rw [inf_comm]; exact hwy_inf⟩
    exact eq_of_comparable_of_mem_relCompl hx hy_Icc hw hwy
      (le_or_ge_of_relCompl_eq hx hy_Icc hz hdisj)

end ModularIntervals

/-! ### 2. Subspace Lattice of the Three-Dimensional Space over $\mathbb{F}_2$ (Example 4.2) -/

section FanoSubspaceExample

/-- The lattice of linear subspaces of $\mathbb{F}_2^3$. -/
abbrev FanoSubspaceLattice := Submodule (ZMod 2) (Fin 3 → ZMod 2)

private instance instComplementedFano : ComplementedLattice FanoSubspaceLattice :=
  ⟨fun p ↦ Submodule.exists_isCompl p⟩

/-- Atom $a = \langle (1, 0, 0) \rangle$ in `FanoSubspaceLattice`. -/
def fano_a : FanoSubspaceLattice := Submodule.span (ZMod 2) {![1, 0, 0]}

/-- Atom $b = \langle (0, 1, 0) \rangle$ in `FanoSubspaceLattice`. -/
def fano_b : FanoSubspaceLattice := Submodule.span (ZMod 2) {![0, 1, 0]}

/-- Atom $c = \langle (1, 1, 0) \rangle$ in `FanoSubspaceLattice`. -/
def fano_c : FanoSubspaceLattice := Submodule.span (ZMod 2) {![1, 1, 0]}

/-- Coatom $h = \langle (1, 0, 0), (0, 1, 0) \rangle$ in `FanoSubspaceLattice`. -/
def fano_h : FanoSubspaceLattice := Submodule.span (ZMod 2) {![1, 0, 0], ![0, 1, 0]}

/-- Coatom $k = \langle (0, 1, 0), (0, 0, 1) \rangle$ in `FanoSubspaceLattice`. -/
def fano_k : FanoSubspaceLattice := Submodule.span (ZMod 2) {![0, 1, 0], ![0, 0, 1]}

/-- Coatom $l = \langle (1, 1, 0), (0, 0, 1) \rangle$ in `FanoSubspaceLattice`. -/
def fano_l : FanoSubspaceLattice := Submodule.span (ZMod 2) {![1, 1, 0], ![0, 0, 1]}

/-- Coatom $m = \langle (0, 1, 0), (1, 0, 1) \rangle$ in `FanoSubspaceLattice`. -/
def fano_m : FanoSubspaceLattice := Submodule.span (ZMod 2) {![0, 1, 0], ![1, 0, 1]}

/-- Coatom $n = \langle (1, 1, 0), (1, 0, 1) \rangle$ in `FanoSubspaceLattice`. -/
def fano_n : FanoSubspaceLattice := Submodule.span (ZMod 2) {![1, 1, 0], ![1, 0, 1]}

private lemma zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fano_a_le_h : fano_a ≤ fano_h :=
  Submodule.span_mono (by simp)

private lemma fano_b_le_h : fano_b ≤ fano_h :=
  Submodule.span_mono (by simp)

private lemma fano_c_le_h : fano_c ≤ fano_h := by
  rw [fano_c, Submodule.span_singleton_le_iff_mem]
  have h1 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ fano_h := Submodule.subset_span (by simp)
  have h2 : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ fano_h := Submodule.subset_span (by simp)
  have hsum : (![1, 0, 0] : Fin 3 → ZMod 2) + ![0, 1, 0] = ![1, 1, 0] := by
    ext i; fin_cases i <;> decide
  exact hsum ▸ fano_h.add_mem h1 h2

private lemma mem_fano_a_sup_span_pair {u w : Fin 3 → ZMod 2} {c₀ c₁ c₂ : ZMod 2}
    {v : Fin 3 → ZMod 2}
    (hv : v = c₀ • (![1, 0, 0] : Fin 3 → ZMod 2) + (c₁ • u + c₂ • w)) :
    v ∈ fano_a ⊔ Submodule.span (ZMod 2) {u, w} := by
  rw [hv]
  refine Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) ?_
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma fano_k_mem_complElem_a : fano_k ∈ complElem fano_a := by
  rw [mem_complElem_iff]
  constructor
  · rw [eq_top_iff]
    intro v _
    refine mem_fano_a_sup_span_pair (c₀ := v 0) (c₁ := v 1) (c₂ := v 2) ?_
    ext i; fin_cases i <;> simp
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, fano_a, fano_k, Submodule.mem_span_singleton,
      Submodule.mem_span_pair] at hv
    obtain ⟨⟨r, rfl⟩, s, t, hst⟩ := hv
    have hr0 : r = 0 := by simpa [eq_comm] using congr_fun hst 0
    subst hr0; simp

private lemma fano_l_mem_complElem_a : fano_l ∈ complElem fano_a := by
  rw [mem_complElem_iff]
  constructor
  · rw [eq_top_iff]
    intro v _
    refine mem_fano_a_sup_span_pair (c₀ := v 0 + v 1) (c₁ := v 1) (c₂ := v 2) ?_
    ext i; fin_cases i
    · rcases zmod2_eq_zero_or_one (v 1) with h1 | h1
      · simp [h1]
      · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero, Matrix.smul_empty, Matrix.add_cons,
          Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add, Matrix.empty_add_empty,
          Pi.add_apply, Matrix.cons_val_zero, h1, add_assoc, h2]
    · rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;> simp [h1]
    · simp
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, fano_a, fano_l, Submodule.mem_span_singleton,
      Submodule.mem_span_pair] at hv
    obtain ⟨⟨r, rfl⟩, s, t, hst⟩ := hv
    have hs0 : s = 0 := by simpa [eq_comm] using congr_fun hst 1
    subst hs0
    have hr0 : r = 0 := by simpa [eq_comm] using congr_fun hst 0
    subst hr0; simp

private lemma fano_m_mem_complElem_a : fano_m ∈ complElem fano_a := by
  rw [mem_complElem_iff]
  constructor
  · rw [eq_top_iff]
    intro v _
    refine mem_fano_a_sup_span_pair (c₀ := v 0 + v 2) (c₁ := v 1) (c₂ := v 2) ?_
    ext i; fin_cases i
    · rcases zmod2_eq_zero_or_one (v 2) with h2 | h2
      · simp [h2]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [Fin.zero_eta, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero, Matrix.smul_empty, Matrix.add_cons,
          Matrix.head_cons, add_zero, Matrix.tail_cons, zero_add, Matrix.empty_add_empty,
          Pi.add_apply, Matrix.cons_val_zero, h2, add_assoc, h11]
    · simp
    · rcases zmod2_eq_zero_or_one (v 2) with h2 | h2 <;> simp [h2]
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, fano_a, fano_m, Submodule.mem_span_singleton,
      Submodule.mem_span_pair] at hv
    obtain ⟨⟨r, rfl⟩, s, t, hst⟩ := hv
    have ht0 : t = 0 := by simpa [eq_comm] using congr_fun hst 2
    subst ht0
    have hr0 : r = 0 := by simpa [eq_comm] using congr_fun hst 0
    subst hr0; simp

private lemma fano_n_mem_complElem_a : fano_n ∈ complElem fano_a := by
  rw [mem_complElem_iff]
  constructor
  · rw [eq_top_iff]
    intro v _
    refine mem_fano_a_sup_span_pair (c₀ := v 0 + v 1 + v 2) (c₁ := v 1) (c₂ := v 2) ?_
    ext i; fin_cases i
    · rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v 2) with h2 | h2
      · simp [h1, h2]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h1, h2, add_assoc, h11]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h1, h2, add_assoc, h11]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h1, h2, add_assoc, h11]
    · rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;> simp [h1]
    · rcases zmod2_eq_zero_or_one (v 2) with h2 | h2 <;> simp [h2]
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, fano_a, fano_n, Submodule.mem_span_singleton,
      Submodule.mem_span_pair] at hv
    obtain ⟨⟨r, rfl⟩, s, t, hst⟩ := hv
    have hs0 : s = 0 := by simpa [eq_comm] using congr_fun hst 1
    subst hs0
    have ht0 : t = 0 := by simpa [eq_comm] using congr_fun hst 2
    subst ht0
    have hr0 : r = 0 := by simpa [eq_comm] using congr_fun hst 0
    subst hr0; simp

private lemma fano_k_inf_h_eq_b : fano_k ⊓ fano_h = fano_b := by
  refine le_antisymm (fun v hv ↦ ?_) (le_inf (Submodule.span_mono (by simp)) fano_b_le_h)
  rw [Submodule.mem_inf, fano_k, fano_h, Submodule.mem_span_pair, Submodule.mem_span_pair] at hv
  obtain ⟨⟨s, t, hst⟩, p, q, hpq⟩ := hv
  have ht0 : t = 0 := by simpa using congr_fun (hst.trans hpq.symm) 2
  subst ht0
  rw [fano_b, Submodule.mem_span_singleton]
  exact ⟨s, by simpa using hst⟩

private lemma fano_l_inf_h_eq_c : fano_l ⊓ fano_h = fano_c := by
  refine le_antisymm (fun v hv ↦ ?_) (le_inf (Submodule.span_mono (by simp)) fano_c_le_h)
  rw [Submodule.mem_inf, fano_l, fano_h, Submodule.mem_span_pair, Submodule.mem_span_pair] at hv
  obtain ⟨⟨s, t, hst⟩, p, q, hpq⟩ := hv
  have ht0 : t = 0 := by simpa using congr_fun (hst.trans hpq.symm) 2
  subst ht0
  rw [fano_c, Submodule.mem_span_singleton]
  exact ⟨s, by simpa using hst⟩

/-- In Example 4.2, $a^+ = \{k, l, m, n\}$ in `FanoSubspaceLattice`. -/
theorem fano_complElem_a : complElem fano_a = {fano_k, fano_l, fano_m, fano_n} := by
  ext W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hW ↦ ?_, ?_⟩
  · have hW_sup : fano_a ⊔ W = ⊤ := (mem_complElem_iff.mp hW).1
    have hW_inf : fano_a ⊓ W = ⊥ := (mem_complElem_iff.mp hW).2
    have h100_not : (![1, 0, 0] : Fin 3 → ZMod 2) ∉ W := by
      intro hmem
      have hbot : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ fano_a ⊓ W :=
        Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_singleton _), hmem⟩
      rw [hW_inf, Submodule.mem_bot] at hbot
      exact absurd (congr_fun hbot 0) (by decide)
    have hex_y : ∃ y ∈ W, y 1 = 1 ∧ y 2 = 0 := by
      have hmem : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ fano_a ⊔ W := hW_sup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, hu, y, hyW, huy⟩ := hmem
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨y, hyW, by simpa using congr_fun huy 1, by simpa using congr_fun huy 2⟩
    have hex_z : ∃ z ∈ W, z 1 = 0 ∧ z 2 = 1 := by
      have hmem : (![0, 0, 1] : Fin 3 → ZMod 2) ∈ fano_a ⊔ W := hW_sup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, hu, z, hzW, huz⟩ := hmem
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨z, hzW, by simpa using congr_fun huz 1, by simpa using congr_fun huz 2⟩
    obtain ⟨y, hyW, hy1, hy2⟩ := hex_y
    obtain ⟨z, hzW, hz1, hz2⟩ := hex_z
    have hspan_le : Submodule.span (ZMod 2) {y, z} ≤ W :=
      Submodule.span_le.mpr (Set.pair_subset hyW hzW)
    have hW_le_span : W ≤ Submodule.span (ZMod 2) {y, z} := by
      intro v hvW
      have hv_comb : v = v 1 • y + v 2 • z := by
        ext i; fin_cases i
        · by_contra h0
          have hdiff : v - (v 1 • y + v 2 • z) ∈ W :=
            W.sub_mem hvW (W.add_mem (W.smul_mem _ hyW) (W.smul_mem _ hzW))
          have hvec100 : v - (v 1 • y + v 2 • z) = (![1, 0, 0] : Fin 3 → ZMod 2) := by
            ext j; fin_cases j
            · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, Matrix.cons_val_zero]
              rcases zmod2_eq_zero_or_one (v 0 - (v 1 * y 0 + v 2 * z 0)) with h | h
              · exact absurd (sub_eq_zero.mp h) h0
              · exact h
            · simp [hy1, hz1]
            · simp [hy2, hz2]
          exact h100_not (hvec100 ▸ hdiff)
        · simp [hy1, hz1]
        · simp [hy2, hz2]
      rw [hv_comb, Submodule.mem_span_pair]
      exact ⟨v 1, v 2, rfl⟩
    have hW_eq : W = Submodule.span (ZMod 2) {y, z} := le_antisymm hW_le_span hspan_le
    have hy_eq : y = ![0, 1, 0] ∨ y = ![1, 1, 0] := by
      rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0
      · left; ext i; fin_cases i <;> simp [hy0, hy1, hy2]
      · right; ext i; fin_cases i <;> simp [hy0, hy1, hy2]
    have hz_eq : z = ![0, 0, 1] ∨ z = ![1, 0, 1] := by
      rcases zmod2_eq_zero_or_one (z 0) with hz0 | hz0
      · left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
      · right; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
    rcases hy_eq with rfl | rfl <;> rcases hz_eq with rfl | rfl
    · exact Or.inl hW_eq
    · exact Or.inr (Or.inr (Or.inl hW_eq))
    · exact Or.inr (Or.inl hW_eq)
    · exact Or.inr (Or.inr (Or.inr hW_eq))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [fano_k_mem_complElem_a, fano_l_mem_complElem_a, fano_m_mem_complElem_a,
      fano_n_mem_complElem_a]

/-- In Example 4.2, $b$ and $c$ are relative complements of $a$ in $[0, h]$. -/
lemma fano_b_c_mem_relComplElem_a :
    fano_b ∈ relComplElem ⊥ fano_h fano_a ∧ fano_c ∈ relComplElem ⊥ fano_h fano_a := by
  rw [← lowerInduced_eq_relComplElem_of_isModularLattice bot_le ⟨bot_le, fano_a_le_h⟩,
    ← upperInduced_eq_lowerInduced_of_isModularLattice bot_le]
  simp only [mem_upperInduced_iff, sup_bot_eq]
  exact ⟨⟨fano_k, fano_k_mem_complElem_a, fano_k_inf_h_eq_b⟩,
    ⟨fano_l, fano_l_mem_complElem_a, fano_l_inf_h_eq_c⟩⟩

/-- In Example 4.2, $a^{0h} = \{b, c\}$. -/
theorem fano_relComplElem_a : relComplElem ⊥ fano_h fano_a = {fano_b, fano_c} := by
  ext W
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hW ↦ ?_, ?_⟩
  · have hW_le : W ≤ fano_h := (mem_relComplElem_iff.mp hW).1.2
    have hW_sup : fano_a ⊔ W = fano_h := (mem_relComplElem_iff.mp hW).2.1
    have hW_inf : fano_a ⊓ W = ⊥ := (mem_relComplElem_iff.mp hW).2.2
    have hW_ne_bot : W ≠ ⊥ := by
      rintro rfl
      rw [sup_bot_eq] at hW_sup
      have hb_inf := (mem_relComplElem_iff.mp fano_b_c_mem_relComplElem_a.1).2.2
      rw [hW_sup] at hb_inf
      have hvec : (![0, 1, 0] : Fin 3 → ZMod 2) ∈ fano_h ⊓ fano_b :=
        Submodule.mem_inf.mpr ⟨fano_b_le_h (Submodule.subset_span (Set.mem_singleton _)),
          Submodule.subset_span (Set.mem_singleton _)⟩
      rw [hb_inf, Submodule.mem_bot] at hvec
      exact absurd (congr_fun hvec 1) (by decide)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
    have hvh : v ∈ fano_h := hW_le hvW
    rw [fano_h, Submodule.mem_span_pair] at hvh
    obtain ⟨p, q, rfl⟩ := hvh
    rcases zmod2_eq_zero_or_one q with rfl | rfl
    · exfalso
      have hva : p • (![1, 0, 0] : Fin 3 → ZMod 2) +
          (0 : ZMod 2) • ![0, 1, 0] ∈ fano_a ⊓ W := by
        refine Submodule.mem_inf.mpr ⟨?_, hvW⟩
        rw [zero_smul, add_zero, fano_a]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      rw [hW_inf, Submodule.mem_bot] at hva
      exact hv0 hva
    · rcases zmod2_eq_zero_or_one p with rfl | rfl
      · left
        have hvec : (0 : ZMod 2) • (![1, 0, 0] : Fin 3 → ZMod 2) +
            (1 : ZMod 2) • ![0, 1, 0] = ![0, 1, 0] := by
          ext i; fin_cases i <;> simp
        have hb_le : fano_b ≤ W := by
          rw [fano_b, Submodule.span_singleton_le_iff_mem, ← hvec]; exact hvW
        refine le_antisymm (fun u hu ↦ ?_) hb_le
        obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.mp (hW_le hu)
        rcases zmod2_eq_zero_or_one a' with rfl | rfl
        · rw [fano_b, Submodule.mem_span_singleton]
          exact ⟨b', by simp⟩
        · exfalso
          have h100 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ fano_a ⊓ W := by
            refine Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
            have h010 : b' • (![0, 1, 0] : Fin 3 → ZMod 2) ∈ W :=
              hb_le (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
            have heq : (![1, 0, 0] : Fin 3 → ZMod 2) =
                ((1 : ZMod 2) • ![1, 0, 0] + b' • ![0, 1, 0]) - b' • ![0, 1, 0] := by
              simp [one_smul]
            rw [heq]
            exact W.sub_mem hu h010
          rw [hW_inf, Submodule.mem_bot] at h100
          exact absurd (congr_fun h100 0) (by decide)
      · right
        have hvec : (1 : ZMod 2) • (![1, 0, 0] : Fin 3 → ZMod 2) +
            (1 : ZMod 2) • ![0, 1, 0] = ![1, 1, 0] := by
          ext i; fin_cases i <;> decide
        have hc_le : fano_c ≤ W := by
          rw [fano_c, Submodule.span_singleton_le_iff_mem, ← hvec]; exact hvW
        refine le_antisymm (fun u hu ↦ ?_) hc_le
        obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.mp (hW_le hu)
        have h110 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ W :=
          hc_le (Submodule.subset_span (Set.mem_singleton _))
        rcases zmod2_eq_zero_or_one a' with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b' with rfl | rfl
        · simp
        · exfalso
          have h100 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ fano_a ⊓ W := by
            refine Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
            have heq : (![1, 0, 0] : Fin 3 → ZMod 2) =
                ![1, 1, 0] - ((0 : ZMod 2) • ![1, 0, 0] + (1 : ZMod 2) • ![0, 1, 0]) := by
              ext i; fin_cases i <;> decide
            rw [heq]
            exact W.sub_mem h110 hu
          rw [hW_inf, Submodule.mem_bot] at h100
          exact absurd (congr_fun h100 0) (by decide)
        · exfalso
          have h100 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ fano_a ⊓ W := by
            refine Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
            have heq : (![1, 0, 0] : Fin 3 → ZMod 2) =
                (1 : ZMod 2) • ![1, 0, 0] + (0 : ZMod 2) • ![0, 1, 0] := by
              ext i; fin_cases i <;> decide
            rw [heq]
            exact hu
          rw [hW_inf, Submodule.mem_bot] at h100
          exact absurd (congr_fun h100 0) (by decide)
        · rw [fano_c, Submodule.mem_span_singleton]
          exact ⟨1, by rw [one_smul]; exact hvec.symm⟩
  · rintro (rfl | rfl)
    exacts [fano_b_c_mem_relComplElem_a.1, fano_b_c_mem_relComplElem_a.2]

/-- In Example 4.2, $\overline{a}_{0h} = \widehat{a}_{0h} = a^{0h} = \{b, c\}$. -/
theorem fano_upperInduced_a : upperInduced ⊥ fano_h fano_a = {fano_b, fano_c} := by
  rw [upperInduced_eq_lowerInduced_of_isModularLattice bot_le,
    lowerInduced_eq_relComplElem_of_isModularLattice bot_le ⟨bot_le, fano_a_le_h⟩,
    fano_relComplElem_a]

/-- In Example 4.2, $\widehat{a}_{0h} = \{b, c\}$. -/
theorem fano_lowerInduced_a : lowerInduced ⊥ fano_h fano_a = {fano_b, fano_c} := by
  rw [← upperInduced_eq_lowerInduced_of_isModularLattice bot_le, fano_upperInduced_a]

/-- In `FanoSubspaceLattice`, $(z^{xy})^{xy} = \{z\}$ for every $x \le y$ and $z \in [x, y]$. -/
theorem fanoSubspaceLattice_relComplSet_relComplElem {x y z : FanoSubspaceLattice}
    (hxy : x ≤ y) (hz : z ∈ Set.Icc x y) :
    relComplSet x y (relComplElem x y z) = {z} := by
  ext w
  rw [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ by subst hw; exact self_mem_relComplSet_relComplElem hz⟩
  rw [mem_relComplSet_iff] at hw
  have hw_le_z : w ≤ z := by
    intro v hv_w
    by_contra hv_not_z
    let u₀ : FanoSubspaceLattice := x ⊔ Submodule.span (ZMod 2) {v}
    have hu₀_le : u₀ ≤ z ⊔ u₀ := le_sup_right
    have hv_span_y : Submodule.span (ZMod 2) {v} ≤ y := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hw.1.2 hv_w
    have hzu₀_le_y : z ⊔ u₀ ≤ y := sup_le hz.2 (sup_le hxy hv_span_y)
    have hz_inf_u₀ : z ⊓ u₀ = x := by
      rw [inf_comm z u₀]
      dsimp only [u₀]
      rw [sup_inf_assoc_of_le (Submodule.span (ZMod 2) {v}) hz.1]
      have hdisj : Submodule.span (ZMod 2) {v} ⊓ z = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hp
        obtain ⟨⟨r, rfl⟩, hrv⟩ := hp
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp
        · rw [one_smul] at hrv
          exact absurd hrv hv_not_z
      rw [hdisj, sup_bot_eq]
    obtain ⟨u, hinf_u, hsup_u⟩ :=
      IsModularLattice.exists_inf_eq_and_sup_eq hu₀_le hzu₀_le_y
    have hu₀_le_u : u₀ ≤ u := hinf_u ▸ inf_le_right
    have hu_mem : u ∈ relComplElem x y z := by
      rw [mem_relComplElem_iff]
      refine ⟨⟨le_sup_left.trans hu₀_le_u, le_sup_right.trans hsup_u.le⟩, ?_, ?_⟩
      · rw [← sup_eq_right.mpr hu₀_le_u, ← sup_assoc, hsup_u]
      · rw [← inf_eq_left.mpr (le_sup_left : z ≤ z ⊔ u₀), inf_assoc z (z ⊔ u₀) u, hinf_u,
          hz_inf_u₀]
    have hv_in_x : v ∈ x := by
      rw [← (hw.2 u hu_mem).2]
      exact Submodule.mem_inf.mpr
        ⟨hu₀_le_u (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))), hv_w⟩
    exact hv_not_z (hz.1 hv_in_x)
  obtain ⟨u, hzu_inf, hzu_sup⟩ := IsModularLattice.exists_inf_eq_and_sup_eq hz.1 hz.2
  have hu_mem : u ∈ relComplElem x y z :=
    mem_relComplElem_iff.mpr ⟨⟨hzu_inf ▸ inf_le_right, hzu_sup ▸ le_sup_right⟩, hzu_sup, hzu_inf⟩
  have hmod := sup_inf_assoc_of_le u hw_le_z
  rw [sup_comm w u, (hw.2 u hu_mem).1, ← hzu_sup, inf_eq_right.mpr le_sup_left,
    inf_comm u z, hzu_inf, sup_eq_left.mpr hw.1.1] at hmod
  exact hmod.symm

/-- In Example 4.2, $(a^{0h})^{0h} = \{a\}$. -/
theorem fano_relComplSet_relComplElem_a :
    relComplSet ⊥ fano_h (relComplElem ⊥ fano_h fano_a) = {fano_a} :=
  fanoSubspaceLattice_relComplSet_relComplElem bot_le ⟨bot_le, fano_a_le_h⟩

/-- **Example 4.2**: For all $x \le y$ and $z \in [x, y]$ in `FanoSubspaceLattice`,
$\overline{z}_{xy} = \widehat{z}_{xy} = z^{xy}$ and $(z^{xy})^{xy} = \{z\}$. -/
theorem fanoSubspaceLattice_induced_eq {x y z : FanoSubspaceLattice}
    (hxy : x ≤ y) (hz : z ∈ Set.Icc x y) :
    upperInduced x y z = lowerInduced x y z ∧
      lowerInduced x y z = relComplElem x y z ∧
      relComplSet x y (relComplElem x y z) = {z} :=
  ⟨upperInduced_eq_lowerInduced_of_isModularLattice hxy z,
   lowerInduced_eq_relComplElem_of_isModularLattice hxy hz,
   fanoSubspaceLattice_relComplSet_relComplElem hxy hz⟩

end FanoSubspaceExample

/-! ### 3. Direct Products of Boolean Algebras and $\mathbf M_n$ (Theorem 4.3 & Example 4.4) -/

section DirectProducts

/-- Property that on every interval $[a, b]$ and for every $c \in [a, b]$, $(c^{ab})^{ab} = \{c\}$
and $\overline{c}_{ab} = \widehat{c}_{ab} = c^{ab}$. -/
def HasInvolutiveAndInducedRelCompl (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ a b : L, a ≤ b → ∀ c ∈ Set.Icc a b,
    relComplSet a b (relComplElem a b c) = {c} ∧
      upperInduced a b c = lowerInduced a b c ∧
      lowerInduced a b c = relComplElem a b c

/-- Every `BooleanAlgebra` satisfies `HasInvolutiveAndInducedRelCompl`. -/
theorem hasInvolutiveAndInducedRelCompl_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    HasInvolutiveAndInducedRelCompl B := by
  intro a b hab c hc
  have h_eq : upperInduced a b c = lowerInduced a b c ∧
      lowerInduced a b c = relComplElem a b c :=
    ⟨upperInduced_eq_lowerInduced_of_isModularLattice hab c,
     lowerInduced_eq_relComplElem_of_isModularLattice hab hc⟩
  refine ⟨?_, h_eq⟩
  have hrel : ∀ x ∈ Set.Icc a b, relComplElem a b x = {(xᶜ ⊔ a) ⊓ b} := by
    intro x hx
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · rw [mem_relComplElem_iff] at hy
      have hd_mem : (xᶜ ⊔ a) ⊓ b ∈ relComplElem a b x := by
        rw [← lowerInduced_eq_relComplElem_of_isModularLattice hab hx,
          ← upperInduced_eq_lowerInduced_of_isModularLattice hab x, mem_upperInduced_iff]
        exact ⟨xᶜ, mem_complElem_iff.mpr ⟨sup_compl_eq_top, inf_compl_eq_bot⟩, rfl⟩
      rw [mem_relComplElem_iff] at hd_mem
      have h1 : y = (y ⊓ x) ⊔ (y ⊓ ((xᶜ ⊔ a) ⊓ b)) := by
        rw [← inf_sup_left, hd_mem.2.1, inf_eq_left.mpr hy.1.2]
      have h2 : (xᶜ ⊔ a) ⊓ b = (x ⊓ ((xᶜ ⊔ a) ⊓ b)) ⊔ (y ⊓ ((xᶜ ⊔ a) ⊓ b)) := by
        rw [← inf_sup_right, hy.2.1, inf_eq_right.mpr hd_mem.1.2]
      rw [inf_comm y x, hy.2.2] at h1
      nth_rw 1 [← hd_mem.2.2] at h1
      exact h1.trans h2.symm
    · rintro rfl
      rw [← lowerInduced_eq_relComplElem_of_isModularLattice hab hx,
        ← upperInduced_eq_lowerInduced_of_isModularLattice hab x, mem_upperInduced_iff]
      exact ⟨xᶜ, mem_complElem_iff.mpr ⟨sup_compl_eq_top, inf_compl_eq_bot⟩, rfl⟩
  have hd_Icc : (cᶜ ⊔ a) ⊓ b ∈ Set.Icc a b :=
    ⟨le_inf le_sup_right hab, inf_le_right⟩
  rw [hrel c hc, relComplSet_singleton, hrel _ hd_Icc]
  have hc_in : c ∈ relComplElem a b ((cᶜ ⊔ a) ⊓ b) := by
    rw [mem_relComplElem_comm, hrel c hc, Set.mem_singleton_iff]
  rw [hrel _ hd_Icc, Set.mem_singleton_iff] at hc_in
  rw [← hc_in]

private lemma modularM_complemented {I : Type*} (hns : ¬ Subsingleton I) :
    ComplementedLattice (ModularM I) := by
  let _ : Nontrivial I := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨i₁, i₂, h₁₂⟩ := exists_pair_ne I
  refine ⟨fun x ↦ ?_⟩
  rcases x with _ | i | _
  · exact ⟨.top, isCompl_bot_top⟩
  · by_cases hi : i = i₁
    · subst hi
      exact ⟨.atom i₂, isCompl_iff.mpr ⟨by simp [disjoint_iff, h₁₂],
        by simp [codisjoint_iff, h₁₂]⟩⟩
    · exact ⟨.atom i₁, isCompl_iff.mpr ⟨by simp [disjoint_iff, hi],
        by simp [codisjoint_iff, hi]⟩⟩
  · exact ⟨.bot, isCompl_top_bot⟩

/-- Any height-two modular lattice `ModularM I` with `¬ Subsingleton I` satisfies
`HasInvolutiveAndInducedRelCompl`. -/
theorem hasInvolutiveAndInducedRelCompl_modularM (I : Type*) [hns : Fact (¬ Subsingleton I)] :
    HasInvolutiveAndInducedRelCompl (ModularM I) := by
  have hcomp : ComplementedLattice (ModularM I) := modularM_complemented hns.out
  let _ : Nontrivial I := not_subsingleton_iff_nontrivial.mp hns.out
  obtain ⟨i₁, i₂, h₁₂⟩ := exists_pair_ne I
  have h_bot_top : ∀ x ∈ Set.Icc (.bot : ModularM I) .top,
      relComplSet .bot .top (relComplElem .bot .top x) = {x} := by
    intro x hx
    rcases x with _ | i | _
    · ext y
      rw [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hx⟩
      have htop_mem : (ModularM.top : ModularM I) ∈ relComplElem .bot .top .bot :=
        mem_relComplElem_iff.mpr ⟨⟨bot_le, le_rfl⟩, ModularM.bot_sup _, ModularM.bot_inf _⟩
      obtain ⟨_, hinf⟩ := (mem_relComplSet_iff.mp hy).2 .top htop_mem
      rwa [ModularM.top_inf] at hinf
    · obtain ⟨j₀, hj₀⟩ : ∃ j : I, i ≠ j := by
        by_cases hi : i = i₁
        · exact ⟨i₂, hi ▸ h₁₂⟩
        · exact ⟨i₁, hi⟩
      ext y
      rw [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hx⟩
      have hj₀_mem : ModularM.atom j₀ ∈ relComplElem .bot .top (.atom i) :=
        mem_relComplElem_iff.mpr ⟨⟨bot_le, le_top⟩, ModularM.atom_sup_atom_of_ne hj₀,
          ModularM.atom_inf_atom_of_ne hj₀⟩
      obtain ⟨hsup₀, hinf₀⟩ := (mem_relComplSet_iff.mp hy).2 (.atom j₀) hj₀_mem
      rcases y with _ | k | _
      · rw [ModularM.sup_bot] at hsup₀; cases hsup₀
      · by_cases hki : k = i
        · exact congr_arg ModularM.atom hki
        · have hk_mem : ModularM.atom k ∈ relComplElem .bot .top (.atom i) :=
            mem_relComplElem_iff.mpr ⟨⟨bot_le, le_top⟩,
              ModularM.atom_sup_atom_of_ne (Ne.symm hki),
              ModularM.atom_inf_atom_of_ne (Ne.symm hki)⟩
          obtain ⟨hsup_k, _⟩ := (mem_relComplSet_iff.mp hy).2 (.atom k) hk_mem
          rw [sup_idem] at hsup_k; cases hsup_k
      · rw [ModularM.inf_top] at hinf₀; cases hinf₀
    · ext y
      rw [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hx⟩
      have hbot_mem : (ModularM.bot : ModularM I) ∈ relComplElem .bot .top .top :=
        mem_relComplElem_iff.mpr ⟨⟨le_rfl, le_top⟩, ModularM.top_sup _, ModularM.top_inf _⟩
      obtain ⟨hsup, _⟩ := (mem_relComplSet_iff.mp hy).2 .bot hbot_mem
      rwa [ModularM.bot_sup] at hsup
  intro a b hab c hc
  refine ⟨?_, upperInduced_eq_lowerInduced_of_isModularLattice hab c,
    lowerInduced_eq_relComplElem_of_isModularLattice hab hc⟩
  rcases ModularM.le_def.mp hab with rfl | rfl | rfl
  · rcases b with _ | i | _
    · have hca : c = .bot := le_antisymm hc.2 hc.1
      subst hca
      ext y
      simp only [mem_relComplSet_iff, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, _⟩ ↦ le_antisymm hy.2 hy.1,
        fun h ↦ by subst h; exact self_mem_relComplSet_relComplElem hc⟩
    · rcases ModularM.le_def.mp hc.2 with rfl | htop | rfl
      · ext y
        rw [Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hc⟩
        have hi_mem : ModularM.atom i ∈ relComplElem .bot (.atom i) .bot :=
          mem_relComplElem_iff.mpr ⟨⟨bot_le, le_rfl⟩, ModularM.bot_sup _, ModularM.bot_inf _⟩
        obtain ⟨_, hinf⟩ := (mem_relComplSet_iff.mp hy).2 (.atom i) hi_mem
        rcases ModularM.le_def.mp (mem_relComplSet_iff.mp hy).1.2 with h | h | rfl
        · exact h
        · cases h
        · rw [inf_idem] at hinf; cases hinf
      · cases htop
      · ext y
        rw [Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hc⟩
        have hbot_mem : (ModularM.bot : ModularM I) ∈ relComplElem .bot (.atom i) (.atom i) :=
          mem_relComplElem_iff.mpr ⟨⟨le_rfl, bot_le⟩, ModularM.sup_bot _, ModularM.inf_bot _⟩
        obtain ⟨hsup, _⟩ := (mem_relComplSet_iff.mp hy).2 .bot hbot_mem
        rcases ModularM.le_def.mp (mem_relComplSet_iff.mp hy).1.2 with rfl | h | rfl
        · rw [sup_idem] at hsup; cases hsup
        · cases h
        · rfl
    · exact h_bot_top c hc
  · rcases a with _ | i | _
    · exact h_bot_top c hc
    · rcases ModularM.le_def.mp hc.1 with hbot | rfl | rfl
      · cases hbot
      · ext y
        rw [Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hc⟩
        have hi_mem : ModularM.atom i ∈ relComplElem (.atom i) .top .top :=
          mem_relComplElem_iff.mpr ⟨⟨le_rfl, le_top⟩, ModularM.top_sup _, ModularM.top_inf _⟩
        obtain ⟨hsup, _⟩ := (mem_relComplSet_iff.mp hy).2 (.atom i) hi_mem
        rcases ModularM.le_def.mp (mem_relComplSet_iff.mp hy).1.1 with h | h | rfl
        · cases h
        · exact h
        · rw [sup_idem] at hsup; cases hsup
      · ext y
        rw [Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ by subst hy; exact self_mem_relComplSet_relComplElem hc⟩
        have htop_mem : (ModularM.top : ModularM I) ∈ relComplElem (.atom i) .top (.atom i) :=
          mem_relComplElem_iff.mpr ⟨⟨le_top, le_rfl⟩, ModularM.sup_top _, ModularM.inf_top _⟩
        obtain ⟨_, hinf⟩ := (mem_relComplSet_iff.mp hy).2 .top htop_mem
        rcases ModularM.le_def.mp (mem_relComplSet_iff.mp hy).1.1 with h | rfl | rfl
        · cases h
        · rw [inf_idem] at hinf; cases hinf
        · rfl
    · have hcb : c = .top := le_antisymm hc.2 hc.1
      subst hcb
      ext y
      simp only [mem_relComplSet_iff, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, _⟩ ↦ le_antisymm hy.2 hy.1,
        fun h ↦ by subst h; exact self_mem_relComplSet_relComplElem hc⟩
  · have hca : c = a := le_antisymm hc.2 hc.1
    subst hca
    ext y
    simp only [mem_relComplSet_iff, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun ⟨hy, _⟩ ↦ le_antisymm hy.2 hy.1,
      fun h ↦ by subst h; exact self_mem_relComplSet_relComplElem hc⟩

/-- For $n \ge 3$, `ModularM (Fin n)` satisfies `HasInvolutiveAndInducedRelCompl`. -/
theorem hasInvolutiveAndInducedRelCompl_modularM_fin {n : ℕ} (hn : 3 ≤ n) :
    HasInvolutiveAndInducedRelCompl (ModularM (Fin n)) := by
  have hfact : Fact (¬ Subsingleton (Fin n)) := ⟨fun hsub ↦ by
    have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Subsingleton.elim _ _
    cases this⟩
  exact hasInvolutiveAndInducedRelCompl_modularM (Fin n)

/-- Arbitrary direct products of complemented lattices satisfying `HasInvolutiveAndInducedRelCompl`
again satisfy `HasInvolutiveAndInducedRelCompl`. -/
theorem hasInvolutiveAndInducedRelCompl_pi {K : Type*} (L : K → Type*)
    [∀ k, Lattice (L k)] [∀ k, BoundedOrder (L k)] [∀ k, ComplementedLattice (L k)]
    (hL : ∀ k, HasInvolutiveAndInducedRelCompl (L k)) :
    HasInvolutiveAndInducedRelCompl (∀ k, L k) := by
  classical
  intro a b hab c hc
  have hk_prop : ∀ k, relComplSet (a k) (b k) (relComplElem (a k) (b k) (c k)) = {c k} ∧
      upperInduced (a k) (b k) (c k) = lowerInduced (a k) (b k) (c k) ∧
      lowerInduced (a k) (b k) (c k) = relComplElem (a k) (b k) (c k) :=
    fun k ↦ hL k (a k) (b k) (hab k) (c k) ⟨hc.1 k, hc.2 k⟩
  have h_upper : upperInduced a b c = lowerInduced a b c := by
    ext v
    simp only [mem_upperInduced_iff, mem_lowerInduced_iff, mem_complElem_iff, funext_iff]
    constructor
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hsk : ∀ k, ∃ uk : L k, (c k ⊔ uk = ⊤ ∧ c k ⊓ uk = ⊥) ∧ (uk ⊓ b k) ⊔ a k = v k := by
        intro k
        have hmem : v k ∈ lowerInduced (a k) (b k) (c k) := by
          rw [← (hk_prop k).2.1, mem_upperInduced_iff]
          exact ⟨u k, mem_complElem_iff.mpr ⟨hsup k, hinf k⟩, huv k⟩
        simpa [mem_lowerInduced_iff, mem_complElem_iff] using hmem
      obtain ⟨u', hu'⟩ := Classical.skolem.mp hsk
      exact ⟨u', ⟨fun k ↦ (hu' k).1.1, fun k ↦ (hu' k).1.2⟩, fun k ↦ (hu' k).2⟩
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hsk : ∀ k, ∃ uk : L k, (c k ⊔ uk = ⊤ ∧ c k ⊓ uk = ⊥) ∧ (uk ⊔ a k) ⊓ b k = v k := by
        intro k
        have hmem : v k ∈ upperInduced (a k) (b k) (c k) := by
          rw [(hk_prop k).2.1, mem_lowerInduced_iff]
          exact ⟨u k, mem_complElem_iff.mpr ⟨hsup k, hinf k⟩, huv k⟩
        simpa [mem_upperInduced_iff, mem_complElem_iff] using hmem
      obtain ⟨u', hu'⟩ := Classical.skolem.mp hsk
      exact ⟨u', ⟨fun k ↦ (hu' k).1.1, fun k ↦ (hu' k).1.2⟩, fun k ↦ (hu' k).2⟩
  have h_lower : lowerInduced a b c = relComplElem a b c := by
    ext v
    simp only [mem_lowerInduced_iff, mem_relComplElem_iff, mem_complElem_iff, Set.mem_Icc,
      Pi.le_def, funext_iff]
    constructor
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hpt : ∀ k, v k ∈ relComplElem (a k) (b k) (c k) := by
        intro k
        rw [← (hk_prop k).2.2, mem_lowerInduced_iff]
        exact ⟨u k, mem_complElem_iff.mpr ⟨hsup k, hinf k⟩, huv k⟩
      exact ⟨⟨fun k ↦ (hpt k).1.1, fun k ↦ (hpt k).1.2⟩,
        fun k ↦ (hpt k).2.1, fun k ↦ (hpt k).2.2⟩
    · rintro ⟨⟨hav, hvb⟩, hsup, hinf⟩
      have hsk : ∀ k, ∃ uk : L k, (c k ⊔ uk = ⊤ ∧ c k ⊓ uk = ⊥) ∧ (uk ⊓ b k) ⊔ a k = v k := by
        intro k
        have hmem : v k ∈ lowerInduced (a k) (b k) (c k) := by
          rw [(hk_prop k).2.2, mem_relComplElem_iff]
          exact ⟨⟨hav k, hvb k⟩, hsup k, hinf k⟩
        simpa [mem_lowerInduced_iff, mem_complElem_iff] using hmem
      obtain ⟨u, hu⟩ := Classical.skolem.mp hsk
      exact ⟨u, ⟨fun k ↦ (hu k).1.1, fun k ↦ (hu k).1.2⟩, fun k ↦ (hu k).2⟩
  refine ⟨?_, h_upper, h_lower⟩
  have h_nonempty : ∀ j, (relComplElem (a j) (b j) (c j)).Nonempty := by
    intro j
    obtain ⟨u₀, hu₀⟩ := ComplementedLattice.exists_isCompl (c j)
    refine ⟨(u₀ ⊓ b j) ⊔ a j, ?_⟩
    rw [← (hk_prop j).2.2, mem_lowerInduced_iff]
    exact ⟨u₀, hu₀, rfl⟩
  let y₀ : ∀ j, L j := fun j ↦ (h_nonempty j).choose
  have hy₀ : ∀ j, y₀ j ∈ relComplElem (a j) (b j) (c j) := fun j ↦ (h_nonempty j).choose_spec
  ext w
  rw [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ funext fun k ↦ ?_,
    fun hw ↦ by subst hw; exact self_mem_relComplSet_relComplElem hc⟩
  rw [mem_relComplSet_iff] at hw
  have hwk : w k ∈ relComplSet (a k) (b k) (relComplElem (a k) (b k) (c k)) := by
    rw [mem_relComplSet_iff]
    refine ⟨⟨hw.1.1 k, hw.1.2 k⟩, fun yk hyk ↦ ?_⟩
    let y : ∀ j, L j := Function.update y₀ k yk
    have hy_mem : y ∈ relComplElem a b c := by
      rw [mem_relComplElem_iff]
      have hpt : ∀ j, y j ∈ relComplElem (a j) (b j) (c j) := by
        intro j
        dsimp only [y]
        by_cases hjk : j = k
        · subst hjk; simpa using hyk
        · simpa [hjk] using hy₀ j
      exact ⟨⟨fun j ↦ (hpt j).1.1, fun j ↦ (hpt j).1.2⟩,
        funext fun j ↦ (hpt j).2.1, funext fun j ↦ (hpt j).2.2⟩
    obtain ⟨hsup, hinf⟩ := hw.2 y hy_mem
    have hsup_k := congr_fun hsup k
    have hinf_k := congr_fun hinf k
    dsimp only [y] at hsup_k hinf_k
    rw [Pi.sup_apply, Function.update_self] at hsup_k
    rw [Pi.inf_apply, Function.update_self] at hinf_k
    exact ⟨hsup_k, hinf_k⟩
  rw [(hk_prop k).1, Set.mem_singleton_iff] at hwk
  exact hwk

/-- Binary direct products of complemented lattices satisfying `HasInvolutiveAndInducedRelCompl`
again satisfy `HasInvolutiveAndInducedRelCompl`. -/
theorem hasInvolutiveAndInducedRelCompl_prod (L₁ L₂ : Type*)
    [Lattice L₁] [BoundedOrder L₁] [ComplementedLattice L₁]
    [Lattice L₂] [BoundedOrder L₂] [ComplementedLattice L₂]
    (h₁ : HasInvolutiveAndInducedRelCompl L₁) (h₂ : HasInvolutiveAndInducedRelCompl L₂) :
    HasInvolutiveAndInducedRelCompl (L₁ × L₂) := by
  intro a b hab c hc
  have hp₁ := h₁ a.1 b.1 hab.1 c.1 ⟨hc.1.1, hc.2.1⟩
  have hp₂ := h₂ a.2 b.2 hab.2 c.2 ⟨hc.1.2, hc.2.2⟩
  have h_upper : upperInduced a b c = lowerInduced a b c := by
    ext v
    simp only [mem_upperInduced_iff, mem_lowerInduced_iff, mem_complElem_iff, Prod.ext_iff]
    constructor
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hm₁ : v.1 ∈ lowerInduced a.1 b.1 c.1 := by
        rw [← hp₁.2.1, mem_upperInduced_iff]
        exact ⟨u.1, mem_complElem_iff.mpr ⟨hsup.1, hinf.1⟩, huv.1⟩
      have hm₂ : v.2 ∈ lowerInduced a.2 b.2 c.2 := by
        rw [← hp₂.2.1, mem_upperInduced_iff]
        exact ⟨u.2, mem_complElem_iff.mpr ⟨hsup.2, hinf.2⟩, huv.2⟩
      obtain ⟨u₁, hu₁, hv₁⟩ := mem_lowerInduced_iff.mp hm₁
      obtain ⟨u₂, hu₂, hv₂⟩ := mem_lowerInduced_iff.mp hm₂
      rw [mem_complElem_iff] at hu₁ hu₂
      exact ⟨(u₁, u₂), ⟨⟨hu₁.1, hu₂.1⟩, ⟨hu₁.2, hu₂.2⟩⟩, ⟨hv₁, hv₂⟩⟩
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hm₁ : v.1 ∈ upperInduced a.1 b.1 c.1 := by
        rw [hp₁.2.1, mem_lowerInduced_iff]
        exact ⟨u.1, mem_complElem_iff.mpr ⟨hsup.1, hinf.1⟩, huv.1⟩
      have hm₂ : v.2 ∈ upperInduced a.2 b.2 c.2 := by
        rw [hp₂.2.1, mem_lowerInduced_iff]
        exact ⟨u.2, mem_complElem_iff.mpr ⟨hsup.2, hinf.2⟩, huv.2⟩
      obtain ⟨u₁, hu₁, hv₁⟩ := mem_upperInduced_iff.mp hm₁
      obtain ⟨u₂, hu₂, hv₂⟩ := mem_upperInduced_iff.mp hm₂
      rw [mem_complElem_iff] at hu₁ hu₂
      exact ⟨(u₁, u₂), ⟨⟨hu₁.1, hu₂.1⟩, ⟨hu₁.2, hu₂.2⟩⟩, ⟨hv₁, hv₂⟩⟩
  have h_lower : lowerInduced a b c = relComplElem a b c := by
    ext v
    simp only [mem_lowerInduced_iff, mem_relComplElem_iff, mem_complElem_iff, Set.mem_Icc,
      Prod.le_def, Prod.ext_iff]
    constructor
    · rintro ⟨u, ⟨hsup, hinf⟩, huv⟩
      have hm₁ := mem_relComplElem_iff.mp (hp₁.2.2 ▸ mem_lowerInduced_iff.mpr
        ⟨u.1, mem_complElem_iff.mpr ⟨hsup.1, hinf.1⟩, huv.1⟩)
      have hm₂ := mem_relComplElem_iff.mp (hp₂.2.2 ▸ mem_lowerInduced_iff.mpr
        ⟨u.2, mem_complElem_iff.mpr ⟨hsup.2, hinf.2⟩, huv.2⟩)
      exact ⟨⟨⟨hm₁.1.1, hm₂.1.1⟩, ⟨hm₁.1.2, hm₂.1.2⟩⟩,
        ⟨hm₁.2.1, hm₂.2.1⟩, ⟨hm₁.2.2, hm₂.2.2⟩⟩
    · rintro ⟨⟨hav, hvb⟩, hsup, hinf⟩
      obtain ⟨u₁, hu₁, hv₁⟩ := mem_lowerInduced_iff.mp (hp₁.2.2.symm ▸
        mem_relComplElem_iff.mpr ⟨⟨hav.1, hvb.1⟩, hsup.1, hinf.1⟩)
      obtain ⟨u₂, hu₂, hv₂⟩ := mem_lowerInduced_iff.mp (hp₂.2.2.symm ▸
        mem_relComplElem_iff.mpr ⟨⟨hav.2, hvb.2⟩, hsup.2, hinf.2⟩)
      rw [mem_complElem_iff] at hu₁ hu₂
      exact ⟨(u₁, u₂), ⟨⟨hu₁.1, hu₂.1⟩, ⟨hu₁.2, hu₂.2⟩⟩, ⟨hv₁, hv₂⟩⟩
  refine ⟨?_, h_upper, h_lower⟩
  obtain ⟨u₁, hu₁⟩ := ComplementedLattice.exists_isCompl c.1
  obtain ⟨u₂, hu₂⟩ := ComplementedLattice.exists_isCompl c.2
  have hy₁ : (u₁ ⊓ b.1) ⊔ a.1 ∈ relComplElem a.1 b.1 c.1 := by
    rw [← hp₁.2.2, mem_lowerInduced_iff]
    exact ⟨u₁, hu₁, rfl⟩
  have hy₂ : (u₂ ⊓ b.2) ⊔ a.2 ∈ relComplElem a.2 b.2 c.2 := by
    rw [← hp₂.2.2, mem_lowerInduced_iff]
    exact ⟨u₂, hu₂, rfl⟩
  ext w
  rw [Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rw [mem_relComplSet_iff] at hw
    have hw₁ : w.1 ∈ relComplSet a.1 b.1 (relComplElem a.1 b.1 c.1) := by
      rw [mem_relComplSet_iff]
      refine ⟨⟨hw.1.1.1, hw.1.2.1⟩, fun y₁ hy₁' ↦ ?_⟩
      have hy_mem : (y₁, (u₂ ⊓ b.2) ⊔ a.2) ∈ relComplElem a b c :=
        mem_relComplElem_iff.mpr ⟨⟨⟨hy₁'.1.1, hy₂.1.1⟩, ⟨hy₁'.1.2, hy₂.1.2⟩⟩,
          Prod.ext hy₁'.2.1 hy₂.2.1, Prod.ext hy₁'.2.2 hy₂.2.2⟩
      obtain ⟨hsup, hinf⟩ := hw.2 _ hy_mem
      exact ⟨congr_arg Prod.fst hsup, congr_arg Prod.fst hinf⟩
    have hw₂ : w.2 ∈ relComplSet a.2 b.2 (relComplElem a.2 b.2 c.2) := by
      rw [mem_relComplSet_iff]
      refine ⟨⟨hw.1.1.2, hw.1.2.2⟩, fun y₂ hy₂' ↦ ?_⟩
      have hy_mem : ((u₁ ⊓ b.1) ⊔ a.1, y₂) ∈ relComplElem a b c :=
        mem_relComplElem_iff.mpr ⟨⟨⟨hy₁.1.1, hy₂'.1.1⟩, ⟨hy₁.1.2, hy₂'.1.2⟩⟩,
          Prod.ext hy₁.2.1 hy₂'.2.1, Prod.ext hy₁.2.2 hy₂'.2.2⟩
      obtain ⟨hsup, hinf⟩ := hw.2 _ hy_mem
      exact ⟨congr_arg Prod.snd hsup, congr_arg Prod.snd hinf⟩
    rw [hp₁.1, Set.mem_singleton_iff] at hw₁
    rw [hp₂.1, Set.mem_singleton_iff] at hw₂
    exact Prod.ext hw₁ hw₂
  · rintro rfl
    exact self_mem_relComplSet_relComplElem hc

/-- **Theorem 4.3**: The direct product of a Boolean algebra $B$ and an arbitrary family of
height-two modular lattices $\mathbf M_{n_k}$ ($n_k \ge 3$) satisfies $(c^{ab})^{ab} = \{c\}$ and
$\overline{c}_{ab} = \widehat{c}_{ab} = c^{ab}$ for all $a \le b$ and $c \in [a, b]$. -/
theorem hasInvolutiveAndInducedRelCompl_booleanAlgebra_prod_pi_modularM
    (B : Type*) [BooleanAlgebra B] {K : Type*} (n : K → ℕ) (hn : ∀ k, 3 ≤ n k) :
    HasInvolutiveAndInducedRelCompl (B × (∀ k : K, ModularM (Fin (n k)))) := by
  have hcomp_k : ∀ k, ComplementedLattice (ModularM (Fin (n k))) := fun k ↦
    modularM_complemented (fun hsub ↦ by
      have : (⟨0, by have := hn k; omega⟩ : Fin (n k)) = ⟨1, by have := hn k; omega⟩ :=
        Subsingleton.elim _ _
      cases this)
  have hcomp_pi : ComplementedLattice (∀ k : K, ModularM (Fin (n k))) :=
    ⟨fun f ↦ ⟨fun k ↦ (ComplementedLattice.exists_isCompl (f k)).choose,
      isCompl_iff.mpr ⟨disjoint_iff.mpr (funext fun k ↦
        (isCompl_iff.mp (ComplementedLattice.exists_isCompl (f k)).choose_spec).1.eq_bot),
        codisjoint_iff.mpr (funext fun k ↦
        (isCompl_iff.mp (ComplementedLattice.exists_isCompl (f k)).choose_spec).2.eq_top)⟩⟩⟩
  exact hasInvolutiveAndInducedRelCompl_prod B (∀ k : K, ModularM (Fin (n k)))
    (hasInvolutiveAndInducedRelCompl_booleanAlgebra B)
    (hasInvolutiveAndInducedRelCompl_pi (fun k ↦ ModularM (Fin (n k)))
      (fun k ↦ hasInvolutiveAndInducedRelCompl_modularM_fin (hn k)))

/-- **Example 4.4**: The ten-element modular complemented lattice
$\mathbf L_1 = \mathbf 2 \times \mathbf M_3$ (Fig. 4). -/
abbrev Ex4Lattice := Bool × ModularM (Fin 3)

/-- In Example 4.4 ($\mathbf L_1 = \mathbf 2 \times \mathbf M_3$), $(z^{xy})^{xy} = \{z\}$ and
$\overline{z}_{xy} = \widehat{z}_{xy} = z^{xy}$ for all $x \le y$ and $z \in [x, y]$. -/
theorem ex4Lattice_hasInvolutiveAndInducedRelCompl :
    HasInvolutiveAndInducedRelCompl Ex4Lattice := by
  have hcomp3 : ComplementedLattice (ModularM (Fin 3)) :=
    modularM_complemented (fun hsub ↦ by
      have : (0 : Fin 3) = 1 := Subsingleton.elim _ _
      cases this)
  exact hasInvolutiveAndInducedRelCompl_prod Bool (ModularM (Fin 3))
    (hasInvolutiveAndInducedRelCompl_booleanAlgebra Bool)
    (hasInvolutiveAndInducedRelCompl_modularM_fin le_rfl)

end DirectProducts

end Papers.arxiv_2409_12291
