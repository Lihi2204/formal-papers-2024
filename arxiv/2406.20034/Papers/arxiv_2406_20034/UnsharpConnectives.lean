module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_20034.TenseOperators

/-!
# Unsharp Logical Connectives Derived from Bounded Posets with ACC and DCC

This module formalizes Section 6 of *Tense logics based on posets*
(`arXiv:2406.20034`):

- Unsharp binary conjunction `unsharpMul` ($\odot$), unsharp implication `unsharpImp` ($\to$), and
  unsharp negation `unsharpNeg` ($\neg x := x \to 0$) on a bounded poset satisfying the ascending
  chain condition (`WellFoundedGT`) (Definition `\label{def:lc}`, Eq. `(*)`).
- Subset extensions `setUnsharpMul` and `setUnsharpImp` on $\mathcal{P}_+(A)$ (Eq. `(**)`) and
  pointwise function-space extensions `funUnsharpMul` and `funUnsharpImp` on $(\mathcal{P}_+ A)^T$
  (Eq. `(***)`).
- Element-level properties of $\odot$ and $\to$: commutativity, unit `⊤`, associativity via maximal
  lower bounds of `{x, y, z}`, Hoare monotonicity, adjointness
  `relHoare (unsharpMul x y) {z} ↔ relHoare {x} (unsharpImp y z)`, and modus ponens
  (Lemma `\label{propim}`).
- Subset-level properties of $\odot$: commutativity, unit `{⊤}`, meet-like lower bound property,
  upper bounds via `Min U(B)` and `Max LU(B)`, idempotency `B ⊙ B = Max LU(B)`, and Hoare
  monotonicity (Lemma `\label{propim2}`).
- Interaction of unsharp conjunction with induced past and future existential tense operators `P`
  and `F` in bounded posets satisfying both ACC and DCC (Theorem `\label{PGFHpropim}`).

## Main declarations

- `unsharpMul`, `unsharpImp`, `unsharpNeg`: element-level unsharp conjunction, implication, and
  negation.
- `setUnsharpMul`, `setUnsharpImp`, `funUnsharpMul`, `funUnsharpImp`: subset and function-space
  extensions of the unsharp connectives.
- `unsharpMul_comm`, `unsharpMul_top`, `unsharpMul_assoc_eq_maximals_lowerBounds`,
  `unsharpMul_mono_relHoare`, `unsharpMul_relHoare_iff_relHoare_unsharpImp`,
  `setUnsharpMul_unsharpImp_relAll`: Lemma `\label{propim}`.
- `setUnsharpMul_comm`, `setUnsharpMul_top`, `relHoare_setUnsharpMul_of_relHoare`,
  `setUnsharpMul_relAll_minimalsUpperBounds`, `setUnsharpMul_relHoare_maximalsLowerBounds`,
  `setUnsharpMul_self`, `setUnsharpMul_mono_relHoare`: Lemma `\label{propim2}`.
- `tenseP_transform_funUnsharpMul_self`, `tenseF_transform_funUnsharpMul_self`,
  `funMaxLower_tenseP_transform_funUnsharpMul_relHoare`,
  `funMaxLower_tenseF_transform_funUnsharpMul_relHoare`,
  `tenseP_projUnsharpMul_self`, `tenseF_projUnsharpMul_self`,
  `funMaxLower_tenseP_projUnsharpMul_relHoare`,
  `funMaxLower_tenseF_projUnsharpMul_relHoare`: Theorem `\label{PGFHpropim}`.

## Source correspondence

- `main.tex`:
  - Definition `\label{def:lc}`, Eqs. `(*)`, `(**)`, `(***)`: `unsharpMul`, `unsharpImp`,
    `unsharpNeg`, `setUnsharpMul`, `setUnsharpImp`, `funUnsharpMul`, `funUnsharpImp`.
  - Lemma `\label{propim}`: `unsharpMul_comm`, `unsharpMul_top`,
    `unsharpMul_assoc_eq_maximals_lowerBounds`, `unsharpMul_mono_relHoare`,
    `unsharpMul_relHoare_iff_relHoare_unsharpImp`, `setUnsharpMul_unsharpImp_relAll`.
  - Lemma `\label{propim2}`: `setUnsharpMul_comm`, `setUnsharpMul_top`,
    `relHoare_setUnsharpMul_of_relHoare`, `setUnsharpMul_relAll_minimalsUpperBounds`,
    `setUnsharpMul_relHoare_maximalsLowerBounds`, `setUnsharpMul_self`,
    `setUnsharpMul_mono_relHoare`.
  - Theorem `\label{PGFHpropim}`: `tenseP_transform_funUnsharpMul_self`,
    `tenseF_transform_funUnsharpMul_self`,
    `funMaxLower_tenseP_transform_funUnsharpMul_relHoare`,
    `funMaxLower_tenseF_transform_funUnsharpMul_relHoare`,
    `tenseP_projUnsharpMul_self`, `tenseF_projUnsharpMul_self`,
    `funMaxLower_tenseP_projUnsharpMul_relHoare`,
    `funMaxLower_tenseF_projUnsharpMul_relHoare`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2406_20034

/-! ### Unsharp Logical Connectives (`\label{def:lc}`, Eqs. `(*)`, `(**)`, `(***)`) -/

section Definitions

variable {α T : Type*} [PartialOrder α] [BoundedOrder α] [WellFoundedGT α]

/-- Unsharp conjunction $x \odot y := \Max L(x, y)$ on a bounded poset satisfying ACC
(Definition `\label{def:lc}`, Eq. `(*)`). -/
noncomputable def unsharpMul (x y : α) : NonemptySet α where
  carrier := {z : α | Maximal (· ∈ lowerBounds ({x, y} : Set α)) z}
  nonempty' := by
    obtain ⟨z, _, hz⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ lowerBounds ({x, y} : Set α)) ⊥ (fun _ _ ↦ bot_le)
    exact ⟨z, hz⟩

/-- Coercion of `unsharpMul x y` to `Set α`. -/
@[simp, grind =]
lemma coe_unsharpMul (x y : α) :
    (unsharpMul x y : Set α) = {z : α | Maximal (· ∈ lowerBounds ({x, y} : Set α)) z} := rfl

/-- Membership characterization for `unsharpMul x y`. -/
@[simp, grind =]
lemma mem_unsharpMul_iff {x y z : α} :
    z ∈ unsharpMul x y ↔ Maximal (· ∈ lowerBounds ({x, y} : Set α)) z := Iff.rfl

/-- Each value `(unsharpMul x y : Set α)` is an antichain. -/
lemma isAntichain_unsharpMul (x y : α) : IsAntichain (· ≤ ·) (unsharpMul x y : Set α) :=
  isAntichain_maximals _

/-- Unsharp implication $x \to y := \Max \{z \in A \mid x \odot z \le y\}$ on a bounded poset
satisfying ACC (Definition `\label{def:lc}`, Eq. `(*)`). -/
noncomputable def unsharpImp (x y : α) : NonemptySet α where
  carrier := {z : α | Maximal (· ∈ {w : α | relAll (unsharpMul x w : Set α) {y}}) z}
  nonempty' := by
    have hbot : (⊥ : α) ∈ {w : α | relAll (unsharpMul x w : Set α) {y}} := by
      intro u hu v hv
      rw [mem_singleton_iff] at hv
      subst hv
      have hu_bot : u ≤ ⊥ := hu.1 (Set.mem_insert_of_mem x (Set.mem_singleton ⊥))
      exact (le_antisymm hu_bot bot_le) ▸ bot_le
    obtain ⟨z, _, hz⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ {w : α | relAll (unsharpMul x w : Set α) {y}}) ⊥ hbot
    exact ⟨z, hz⟩

/-- Coercion of `unsharpImp x y` to `Set α`. -/
@[simp, grind =]
lemma coe_unsharpImp (x y : α) :
    (unsharpImp x y : Set α) =
      {z : α | Maximal (· ∈ {w : α | relAll (unsharpMul x w : Set α) {y}}) z} := rfl

/-- Membership characterization for `unsharpImp x y`. -/
@[simp, grind =]
lemma mem_unsharpImp_iff {x y z : α} :
    z ∈ unsharpImp x y ↔
      Maximal (· ∈ {w : α | relAll (unsharpMul x w : Set α) {y}}) z := Iff.rfl

/-- Each value `(unsharpImp x y : Set α)` is an antichain. -/
lemma isAntichain_unsharpImp (x y : α) : IsAntichain (· ≤ ·) (unsharpImp x y : Set α) :=
  isAntichain_maximals _

/-- Unsharp negation $\neg x := x \to 0$ on a bounded poset satisfying ACC. -/
noncomputable def unsharpNeg (x : α) : NonemptySet α :=
  unsharpImp x ⊥

/-- Definitional unfolding of `unsharpNeg`. -/
lemma unsharpNeg_def (x : α) : unsharpNeg x = unsharpImp x ⊥ := rfl

/-- Coercion of `unsharpNeg x` to `Set α`. -/
@[simp, grind =]
lemma coe_unsharpNeg (x : α) : (unsharpNeg x : Set α) = (unsharpImp x ⊥ : Set α) := rfl

/-- Subset-level unsharp conjunction
$B \odot C := \Max LU(\bigcup \{b \odot c \mid b \in B, c \in C\})$ on $\mathcal{P}_+(A)$
(Eq. `(**)`). -/
noncomputable def setUnsharpMul (B C : NonemptySet α) : NonemptySet α where
  carrier := {a : α | Maximal (· ∈ lowerBounds (upperBounds
    (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)))) a}
  nonempty' := by
    obtain ⟨a, _, ha⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ lowerBounds (upperBounds
        (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)))) ⊥
      (fun _ _ ↦ bot_le)
    exact ⟨a, ha⟩

/-- Coercion of `setUnsharpMul B C` to `Set α`. -/
@[simp, grind =]
lemma coe_setUnsharpMul (B C : NonemptySet α) :
    (setUnsharpMul B C : Set α) = {a : α | Maximal (· ∈ lowerBounds (upperBounds
      (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)))) a} := rfl

/-- Membership characterization for `setUnsharpMul B C`. -/
@[simp, grind =]
lemma mem_setUnsharpMul_iff {B C : NonemptySet α} {a : α} :
    a ∈ setUnsharpMul B C ↔ Maximal (· ∈ lowerBounds (upperBounds
      (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)))) a := Iff.rfl

/-- Each value `(setUnsharpMul B C : Set α)` is an antichain. -/
lemma isAntichain_setUnsharpMul (B C : NonemptySet α) :
    IsAntichain (· ≤ ·) (setUnsharpMul B C : Set α) :=
  isAntichain_maximals _

/-- Subset-level unsharp implication
$B \to C := \Max \{a \in A \mid a \odot B \le U(C)\}$ on $\mathcal{P}_+(A)$ (Eq. `(**)`). -/
noncomputable def setUnsharpImp (B C : NonemptySet α) : NonemptySet α where
  carrier := {a : α | Maximal (· ∈ {w : α |
    ∀ b ∈ (B : Set α), relAll (unsharpMul w b : Set α) (upperBounds (C : Set α))}) a}
  nonempty' := by
    have hbot : (⊥ : α) ∈ {w : α |
        ∀ b ∈ (B : Set α), relAll (unsharpMul w b : Set α) (upperBounds (C : Set α))} := by
      intro b _ u hu v _
      have hu_bot : u ≤ ⊥ := hu.1 (Set.mem_insert ⊥ {b})
      exact (le_antisymm hu_bot bot_le) ▸ bot_le
    obtain ⟨a, _, ha⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ {w : α |
        ∀ b ∈ (B : Set α), relAll (unsharpMul w b : Set α) (upperBounds (C : Set α))}) ⊥ hbot
    exact ⟨a, ha⟩

/-- Coercion of `setUnsharpImp B C` to `Set α`. -/
@[simp, grind =]
lemma coe_setUnsharpImp (B C : NonemptySet α) :
    (setUnsharpImp B C : Set α) = {a : α | Maximal (· ∈ {w : α |
      ∀ b ∈ (B : Set α), relAll (unsharpMul w b : Set α) (upperBounds (C : Set α))}) a} := rfl

/-- Membership characterization for `setUnsharpImp B C`. -/
@[simp, grind =]
lemma mem_setUnsharpImp_iff {B C : NonemptySet α} {a : α} :
    a ∈ setUnsharpImp B C ↔ Maximal (· ∈ {w : α |
      ∀ b ∈ (B : Set α), relAll (unsharpMul w b : Set α) (upperBounds (C : Set α))}) a := Iff.rfl

/-- Each value `(setUnsharpImp B C : Set α)` is an antichain. -/
lemma isAntichain_setUnsharpImp (B C : NonemptySet α) :
    IsAntichain (· ≤ ·) (setUnsharpImp B C : Set α) :=
  isAntichain_maximals _

/-- Pointwise unsharp conjunction $(B \odot C)(t) := B(t) \odot C(t)$ on $(\mathcal{P}_+ A)^T$
(Eq. `(***)`). -/
noncomputable def funUnsharpMul (B C : T → NonemptySet α) (t : T) : NonemptySet α :=
  setUnsharpMul (B t) (C t)

/-- Pointwise unsharp implication $(B \to C)(t) := B(t) \to C(t)$ on $(\mathcal{P}_+ A)^T$
(Eq. `(***)`). -/
noncomputable def funUnsharpImp (B C : T → NonemptySet α) (t : T) : NonemptySet α :=
  setUnsharpImp (B t) (C t)

/-- Evaluation of `funUnsharpMul B C` at `t : T`. -/
@[simp, grind =]
lemma funUnsharpMul_apply (B C : T → NonemptySet α) (t : T) :
    funUnsharpMul B C t = setUnsharpMul (B t) (C t) := rfl

/-- Evaluation of `funUnsharpImp B C` at `t : T`. -/
@[simp, grind =]
lemma funUnsharpImp_apply (B C : T → NonemptySet α) (t : T) :
    funUnsharpImp B C t = setUnsharpImp (B t) (C t) := rfl

end Definitions

/-! ### Element-Level Properties -/

section PropIm

variable {α : Type*} [PartialOrder α] [BoundedOrder α] [WellFoundedGT α]

/-- Lemma `\label{propim}` (1), first part: $x \odot y = y \odot x$. -/
theorem unsharpMul_comm (x y : α) : unsharpMul x y = unsharpMul y x := by
  apply SetLike.coe_injective
  simp only [coe_unsharpMul, Set.pair_comm x y]

/-- Lemma `\label{propim}` (1), second part: $1 \odot x = \{x\}$ and $x \odot 1 = \{x\}$. -/
theorem unsharpMul_top (x : α) :
    unsharpMul ⊤ x = NonemptySet.singleton x ∧ unsharpMul x ⊤ = NonemptySet.singleton x := by
  have h1 : unsharpMul ⊤ x = NonemptySet.singleton x := by
    apply SetLike.coe_injective
    ext z
    have hlb : lowerBounds ({⊤, x} : Set α) = Set.Iic x := by
      ext w
      simp only [mem_lowerBounds, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
        forall_eq, mem_Iic]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_top, h⟩⟩
    simp only [coe_unsharpMul, NonemptySet.coe_singleton, mem_ofPred_eq, mem_singleton_iff, hlb]
    refine ⟨fun hz ↦ le_antisymm hz.1 (hz.2 le_rfl hz.1), fun h ↦ ?_⟩
    subst h
    exact ⟨le_rfl, fun _ hy _ ↦ hy⟩
  exact ⟨h1, (unsharpMul_comm x ⊤).trans h1⟩

private lemma lowerBounds_upperBounds_singleton_unsharpMul (x y z : α) :
    lowerBounds (upperBounds (⋃ b ∈ (NonemptySet.singleton x : Set α),
      ⋃ c ∈ (unsharpMul y z : Set α), (unsharpMul b c : Set α))) =
      lowerBounds ({x, y, z} : Set α) := by
  let S := ⋃ b ∈ (NonemptySet.singleton x : Set α),
    ⋃ c ∈ (unsharpMul y z : Set α), (unsharpMul b c : Set α)
  refine Set.Subset.antisymm ?_ ?_
  · intro l hl
    have hS_ub : ∀ v ∈ ({x, y, z} : Set α), v ∈ upperBounds S := by
      intro v hv w hw
      simp only [S, NonemptySet.coe_singleton, mem_iUnion, mem_singleton_iff, exists_prop,
        exists_eq_left] at hw
      obtain ⟨c, hc, hwc⟩ := hw
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact hwc.1 (Set.mem_insert v {c})
      · exact (hwc.1 (Set.mem_insert_of_mem x (Set.mem_singleton c))).trans
          (hc.1 (Set.mem_insert v {z}))
      · exact (hwc.1 (Set.mem_insert_of_mem x (Set.mem_singleton c))).trans
          (hc.1 (Set.mem_insert_of_mem y (Set.mem_singleton v)))
    intro v hv
    exact hl (hS_ub v hv)
  · intro l hl u hu
    have hlyz : l ∈ lowerBounds ({y, z} : Set α) := by
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hl (Set.mem_insert_of_mem x (Set.mem_insert v {z}))
      · exact hl (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton v)))
    obtain ⟨c, hlc, hc⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ lowerBounds ({y, z} : Set α)) l hlyz
    have hlxc : l ∈ lowerBounds ({x, c} : Set α) := by
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hl (Set.mem_insert v {y, z})
      · exact hlc
    obtain ⟨w, hlw, hw⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ lowerBounds ({x, c} : Set α)) l hlxc
    have hwS : w ∈ S := by
      simp only [S, NonemptySet.coe_singleton, mem_iUnion, mem_singleton_iff, exists_prop,
        exists_eq_left]
      exact ⟨c, hc, hw⟩
    exact hlw.trans (hu hwS)

private lemma setUnsharpMul_comm_aux (B C : NonemptySet α) :
    setUnsharpMul B C = setUnsharpMul C B := by
  apply SetLike.coe_injective
  have hU : (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)) =
      ⋃ c ∈ (C : Set α), ⋃ b ∈ (B : Set α), (unsharpMul c b : Set α) := by
    ext a
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨b, hb, c, hc, h⟩ ↦ ⟨c, hc, b, hb, by rwa [unsharpMul_comm]⟩,
      fun ⟨c, hc, b, hb, h⟩ ↦ ⟨b, hb, c, hc, by rwa [unsharpMul_comm]⟩⟩
  simp only [coe_setUnsharpMul, hU]

/-- Lemma `\label{propim}` (2): associativity of $\odot$, with both
`{x} ⊙ (y ⊙ z)` and `(x ⊙ y) ⊙ {z}` equal to $\Max L(x, y, z)$. -/
theorem unsharpMul_assoc_eq_maximals_lowerBounds (x y z : α) :
    setUnsharpMul (NonemptySet.singleton x) (unsharpMul y z) =
      setUnsharpMul (unsharpMul x y) (NonemptySet.singleton z) ∧
    (setUnsharpMul (NonemptySet.singleton x) (unsharpMul y z) : Set α) =
      {w : α | Maximal (· ∈ lowerBounds ({x, y, z} : Set α)) w} := by
  have h1 : (setUnsharpMul (NonemptySet.singleton x) (unsharpMul y z) : Set α) =
      {w : α | Maximal (· ∈ lowerBounds ({x, y, z} : Set α)) w} := by
    simp only [coe_setUnsharpMul, lowerBounds_upperBounds_singleton_unsharpMul]
  have htriple : ({z, x, y} : Set α) = {x, y, z} := by
    ext w
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have h2 : (setUnsharpMul (unsharpMul x y) (NonemptySet.singleton z) : Set α) =
      {w : α | Maximal (· ∈ lowerBounds ({x, y, z} : Set α)) w} := by
    rw [setUnsharpMul_comm_aux]
    simp only [coe_setUnsharpMul, lowerBounds_upperBounds_singleton_unsharpMul, htriple]
  exact ⟨SetLike.coe_injective (h1.trans h2.symm), h1⟩

/-- Lemma `\label{propim}` (3): if $x \le z$ and $y \le w$, then $x \odot y \le_1 z \odot w$. -/
theorem unsharpMul_mono_relHoare {x y z w : α} (hxz : x ≤ z) (hyw : y ≤ w) :
    relHoare (unsharpMul x y : Set α) (unsharpMul z w : Set α) := by
  intro a ha
  have hazw : a ∈ lowerBounds ({z, w} : Set α) := by
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact (ha.1 (Set.mem_insert x {y})).trans hxz
    · exact (ha.1 (Set.mem_insert_of_mem x (Set.mem_singleton y))).trans hyw
  obtain ⟨b, hab, hb⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ lowerBounds ({z, w} : Set α)) a hazw
  exact ⟨b, hb, hab⟩

/-- Lemma `\label{propim}` (4) (adjointness):
$x \odot y \le_1 \{z\} \iff \{x\} \le_1 y \to z$. -/
theorem unsharpMul_relHoare_iff_relHoare_unsharpImp (x y z : α) :
    relHoare (unsharpMul x y : Set α) {z} ↔ relHoare {x} (unsharpImp y z : Set α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx_mem : x ∈ {w : α | relAll (unsharpMul y w : Set α) {z}} := by
      intro a ha v hv
      rw [mem_singleton_iff] at hv
      subst hv
      rw [unsharpMul_comm] at ha
      obtain ⟨w, hw, haw⟩ := h a ha
      rw [mem_singleton_iff] at hw
      exact hw ▸ haw
    obtain ⟨u, hxu, hu⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ {w : α | relAll (unsharpMul y w : Set α) {z}}) x hx_mem
    intro x' hx'
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact ⟨u, hu, hxu⟩
  · obtain ⟨u, hu, hxu⟩ := h x (mem_singleton x)
    have hmono : relHoare (unsharpMul y x : Set α) (unsharpMul y u : Set α) :=
      unsharpMul_mono_relHoare le_rfl hxu
    intro a ha
    rw [unsharpMul_comm] at ha
    obtain ⟨b, hb, hab⟩ := hmono a ha
    exact ⟨z, mem_singleton z, hab.trans (hu.1 b hb z (mem_singleton z))⟩

/-- Lemma `\label{propim}` (5): $(x \to y) \odot x \le y$. -/
theorem setUnsharpMul_unsharpImp_relAll (x y : α) :
    relAll (setUnsharpMul (unsharpImp x y) (NonemptySet.singleton x) : Set α) {y} := by
  intro z hz y' hy'
  rw [mem_singleton_iff] at hy'
  subst hy'
  refine hz.1 ?_
  intro a ha
  simp only [NonemptySet.coe_singleton, mem_iUnion, mem_singleton_iff, exists_prop] at ha
  obtain ⟨w, hw, i, rfl, haw⟩ := ha
  rw [unsharpMul_comm] at haw
  exact hw.1 a haw y' (mem_singleton y')

end PropIm

/-! ### Subset-Level Properties -/

section PropIm2

variable {α : Type*} [PartialOrder α] [BoundedOrder α] [WellFoundedGT α]

/-- Lemma `\label{propim2}` (1), first part: $B \odot C = C \odot B$. -/
theorem setUnsharpMul_comm (B C : NonemptySet α) :
    setUnsharpMul B C = setUnsharpMul C B :=
  setUnsharpMul_comm_aux B C

/-- Lemma `\label{propim2}` (1), second part:
$\{1\} \odot B = B \odot \{1\} = \Max LU(B)$. -/
theorem setUnsharpMul_top [WellFoundedLT α] (B : NonemptySet α) :
    setUnsharpMul (NonemptySet.singleton ⊤) B =
      NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
        (NonemptySet.upperBoundsNonempty (B : Set α)) ∧
    setUnsharpMul B (NonemptySet.singleton ⊤) =
      NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
        (NonemptySet.upperBoundsNonempty (B : Set α)) := by
  have h1 : setUnsharpMul (NonemptySet.singleton ⊤) B =
      NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
        (NonemptySet.upperBoundsNonempty (B : Set α)) := by
    apply SetLike.coe_injective
    have hU : (⋃ a ∈ (NonemptySet.singleton (⊤ : α) : Set α),
        ⋃ b ∈ (B : Set α), (unsharpMul a b : Set α)) = (B : Set α) := by
      ext x
      simp only [NonemptySet.coe_singleton, mem_iUnion, mem_singleton_iff, exists_prop,
        exists_eq_left]
      refine ⟨?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
      · rintro ⟨b, hb, hxb⟩
        rw [(unsharpMul_top b).1, NonemptySet.coe_singleton, mem_singleton_iff] at hxb
        exact hxb ▸ hb
      · rw [(unsharpMul_top x).1, NonemptySet.coe_singleton, mem_singleton_iff]
    simp only [coe_setUnsharpMul, NonemptySet.coe_maximalsLowerBounds, hU]
    rfl
  exact ⟨h1, (setUnsharpMul_comm B (NonemptySet.singleton ⊤)).trans h1⟩

/-- Lemma `\label{propim2}` (2): if $D \le_1 B$ and $D \le_1 C$, then $D \le_1 B \odot C$. -/
theorem relHoare_setUnsharpMul_of_relHoare {B C D : NonemptySet α}
    (hDB : relHoare (D : Set α) (B : Set α)) (hDC : relHoare (D : Set α) (C : Set α)) :
    relHoare (D : Set α) (setUnsharpMul B C : Set α) := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := hDB a ha
  obtain ⟨c, hc, hac⟩ := hDC a ha
  have habc : a ∈ lowerBounds ({b, c} : Set α) := by
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hab
    · exact hac
  obtain ⟨u, hau, hu⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ lowerBounds ({b, c} : Set α)) a habc
  have hu_mem : u ∈ lowerBounds (upperBounds
      (⋃ b' ∈ (B : Set α), ⋃ c' ∈ (C : Set α), (unsharpMul b' c' : Set α))) := by
    refine subset_lowerBounds_upperBounds _ ?_
    exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb,
      Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hu⟩⟩⟩⟩
  obtain ⟨d, hud, hd⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ lowerBounds (upperBounds
      (⋃ b' ∈ (B : Set α), ⋃ c' ∈ (C : Set α), (unsharpMul b' c' : Set α)))) u hu_mem
  exact ⟨d, hd, hau.trans hud⟩

private lemma upperBounds_subset_upperBounds_biUnion_unsharpMul (B C : NonemptySet α) :
    upperBounds (B : Set α) ⊆
      upperBounds (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)) := by
  intro u hu w hw
  simp only [mem_iUnion, exists_prop] at hw
  obtain ⟨b, hb, c, _, hwb⟩ := hw
  exact (hwb.1 (Set.mem_insert b {c})).trans (hu hb)

/-- Lemma `\label{propim2}` (3):
$B \odot C \le \Min U(B)$ and $B \odot C \le_1 \Max LU(B)$. -/
theorem setUnsharpMul_relAll_minimalsUpperBounds [WellFoundedLT α] (B C : NonemptySet α) :
    relAll (setUnsharpMul B C : Set α)
      ((NonemptySet.minimalsUpperBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
        (B : Set α)) : Set α) ∧
    relHoare (setUnsharpMul B C : Set α)
      (NonemptySet.maximalsLowerBounds
        (IsMLUBComplete.of_wellFoundedGT_wellFoundedLT (α := α))
        (NonemptySet.upperBoundsNonempty (B : Set α)) : Set α) := by
  have hLU : lowerBounds (upperBounds
      (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α))) ⊆
      lowerBounds (upperBounds (B : Set α)) :=
    lowerBounds_mono_set (upperBounds_subset_upperBounds_biUnion_unsharpMul B C)
  refine ⟨fun a ha d hd ↦ hLU ha.1 hd.1, fun a ha ↦ ?_⟩
  obtain ⟨m, ham, hm⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ lowerBounds (upperBounds (B : Set α))) a (hLU ha.1)
  exact ⟨m, hm, ham⟩

/-- Lemma `\label{propim2}` (4): $B \odot B = \Max LU(B)$. -/
theorem setUnsharpMul_self [WellFoundedLT α] (B : NonemptySet α) :
    setUnsharpMul B B =
      NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
        (NonemptySet.upperBoundsNonempty (B : Set α)) := by
  apply SetLike.coe_injective
  have hLU : lowerBounds (upperBounds
      (⋃ b ∈ (B : Set α), ⋃ c ∈ (B : Set α), (unsharpMul b c : Set α))) =
      lowerBounds (upperBounds (B : Set α)) := by
    refine Set.Subset.antisymm
      (lowerBounds_mono_set (upperBounds_subset_upperBounds_biUnion_unsharpMul B B))
      (lowerBounds_mono_set fun u hu b hb ↦ ?_)
    obtain ⟨w, hbw, hw⟩ := exists_maximal_ge_of_wellFoundedGT
      (· ∈ lowerBounds ({b, b} : Set α)) b (by simp)
    have hw_mem : w ∈ ⋃ b' ∈ (B : Set α), ⋃ c' ∈ (B : Set α), (unsharpMul b' c' : Set α) :=
      Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb,
        Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hw⟩⟩⟩⟩
    exact hbw.trans (hu hw_mem)
  simp only [coe_setUnsharpMul, NonemptySet.coe_maximalsLowerBounds, hLU]
  rfl

/-- Lemma `\label{propim2}` (5):
if $B \le_1 D$ and $C \le_1 E$, then $B \odot C \le_1 D \odot E$. -/
theorem setUnsharpMul_mono_relHoare {B C D E : NonemptySet α}
    (hBD : relHoare (B : Set α) (D : Set α)) (hCE : relHoare (C : Set α) (E : Set α)) :
    relHoare (setUnsharpMul B C : Set α) (setUnsharpMul D E : Set α) := by
  have hU : upperBounds (⋃ d ∈ (D : Set α), ⋃ e ∈ (E : Set α), (unsharpMul d e : Set α)) ⊆
      upperBounds (⋃ b ∈ (B : Set α), ⋃ c ∈ (C : Set α), (unsharpMul b c : Set α)) := by
    intro u hu w hw
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨b, hb, c, hc, hwbc⟩ := hw
    obtain ⟨d, hd, hbd⟩ := hBD b hb
    obtain ⟨e, he, hce⟩ := hCE c hc
    obtain ⟨v, hvde, hwv⟩ := unsharpMul_mono_relHoare hbd hce w hwbc
    have hv_mem : v ∈ ⋃ d' ∈ (D : Set α), ⋃ e' ∈ (E : Set α), (unsharpMul d' e' : Set α) :=
      Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd,
        Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, hvde⟩⟩⟩⟩
    exact hwv.trans (hu hv_mem)
  intro a ha
  obtain ⟨a', haa', ha'⟩ := exists_maximal_ge_of_wellFoundedGT
    (· ∈ lowerBounds (upperBounds
      (⋃ d ∈ (D : Set α), ⋃ e ∈ (E : Set α), (unsharpMul d e : Set α)))) a
    (lowerBounds_mono_set hU ha.1)
  exact ⟨a', ha', haa'⟩

end PropIm2

/-! ### Interaction with Tense Operators -/

section TenseInteraction

variable {α T : Type*} [PartialOrder α] [BoundedOrder α] [WellFoundedGT α] [WellFoundedLT α]

/-- Pointwise maximal lower bounds $t \mapsto \Max L(X(t))$ on $(\mathcal{P}_+ A)^T$. -/
noncomputable def funMaxLower (X : T → NonemptySet α) (t : T) : NonemptySet α :=
  NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT (X t : Set α)

/-- Evaluation of `funMaxLower X` at `t : T`. -/
@[simp, grind =]
lemma funMaxLower_apply (X : T → NonemptySet α) (t : T) :
    funMaxLower X t =
      NonemptySet.maximalsLowerBounds IsMLUBComplete.of_wellFoundedGT_wellFoundedLT (X t : Set α) :=
  rfl

/-- Projected unsharp conjunction $\varphi((B(t) \odot C(t))_{t \in T})$ on $\mathcal{P}_+(A^T)$. -/
noncomputable def projUnsharpMul (B C : NonemptySet (T → α)) : NonemptySet (T → α) :=
  transform (funUnsharpMul (projEval B) (projEval C))

omit [WellFoundedGT α] [WellFoundedLT α] in
private lemma upperBounds_eval_transform (B : T → NonemptySet α) (t : T) :
    ((fun m : T → α ↦ m t) '' upperBounds (transform B : Set (T → α))) =
      upperBounds (B t : Set α) := by
  classical
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨m, hm, rfl⟩ a ha
    obtain ⟨q, hq, rfl⟩ := exists_mem_transform_eq ha
    exact hm hq t
  · refine ⟨Function.update (fun _ ↦ (⊤ : α)) t u, fun q hq s ↦ ?_, Function.update_self ..⟩
    by_cases hst : s = t
    · subst hst; simpa using hu (hq s)
    · simp [hst]

private lemma transform_funUnsharpMul_self (B : T → NonemptySet α) :
    transform (funUnsharpMul B B) =
      NonemptySet.maximalsLowerBounds
        (IsMLUBComplete.pi fun _ ↦ IsMLUBComplete.of_wellFoundedGT_wellFoundedLT)
        (NonemptySet.upperBoundsNonempty (transform B : Set (T → α))) := by
  apply SetLike.coe_injective
  rw [NonemptySet.coe_maximalsLowerBounds, IsMLUBComplete.maximals_lowerBounds_pi]
  ext q
  simp only [coe_transform, funUnsharpMul_apply, setUnsharpMul_self, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  refine forall_congr' fun t ↦ ?_
  change q t ∈ {y | Maximal (· ∈ lowerBounds (upperBounds (B t : Set α))) y} ↔
    q t ∈ {z | Maximal (· ∈ lowerBounds ((fun m : T → α ↦ m t) ''
      upperBounds (transform B : Set (T → α)))) z}
  rw [upperBounds_eval_transform]

omit [PartialOrder α] [BoundedOrder α] [WellFoundedGT α] [WellFoundedLT α] in
private lemma pastValues_transform_projEval (F : TimeFrame T) (B : NonemptySet (T → α)) (s : T) :
    pastValues F (transform (projEval B)) s = pastValues F B s := by
  rw [pastValues_transform]
  ext a
  simp only [mem_iUnion, mem_ofPred_eq, coe_projEval, mem_image, exists_prop,
    mem_pastValues_iff]
  exact ⟨fun ⟨t, hts, q, hq, hqa⟩ ↦ ⟨q, hq, t, hts, hqa⟩,
    fun ⟨q, hq, t, hts, hqa⟩ ↦ ⟨t, hts, q, hq, hqa⟩⟩

private lemma tenseP_transform_projEval (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform (projEval B)) =
      tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B := by
  funext s
  apply SetLike.coe_injective
  simp only [coe_tenseP, pastValues_transform_projEval]

private lemma tenseF_transform_projEval (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform (projEval B)) =
      tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B :=
  tenseP_transform_projEval F.dual B

/-- Theorem `\label{PGFHpropim}` (1), past part (function form):
$P(\varphi(B \odot B)) = P(\varphi(B))$. -/
theorem tenseP_transform_funUnsharpMul_self (F : TimeFrame T) (B : T → NonemptySet α) :
    tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform (funUnsharpMul B B)) =
      tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B) := by
  rw [transform_funUnsharpMul_self, ← tenseP_lowerBounds]
  exact (tenseP_lowerBounds_upperBounds
    IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B)).symm

/-- Theorem `\label{PGFHpropim}` (1), future part (function form):
$F(\varphi(B \odot B)) = F(\varphi(B))$. -/
theorem tenseF_transform_funUnsharpMul_self (F : TimeFrame T) (B : T → NonemptySet α) :
    tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform (funUnsharpMul B B)) =
      tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B) :=
  tenseP_transform_funUnsharpMul_self F.dual B

/-- Theorem `\label{PGFHpropim}` (1), past part (subset form via `projEval`):
$P(B \odot B) = P(B)$. -/
theorem tenseP_projUnsharpMul_self (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (projUnsharpMul B B) =
      tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B := by
  rw [projUnsharpMul, tenseP_transform_funUnsharpMul_self, tenseP_transform_projEval]

/-- Theorem `\label{PGFHpropim}` (1), future part (subset form via `projEval`):
$F(B \odot B) = F(B)$. -/
theorem tenseF_projUnsharpMul_self (F : TimeFrame T) (B : NonemptySet (T → α)) :
    tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (projUnsharpMul B B) =
      tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B :=
  tenseP_projUnsharpMul_self F.dual B

private lemma funMaxLower_tenseP_transform_funUnsharpMul_le_left
    (F : TimeFrame T) (B C : T → NonemptySet α) :
    funRelHoare
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (transform (funUnsharpMul B C))))
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B))) := by
  let hA : IsMLUBComplete α := IsMLUBComplete.of_wellFoundedGT_wellFoundedLT
  have hBC_BB : funRelHoare (funUnsharpMul B C) (funUnsharpMul B B) := by
    intro t
    rw [funUnsharpMul_apply, funUnsharpMul_apply, setUnsharpMul_self]
    exact (setUnsharpMul_relAll_minimalsUpperBounds (B t) (C t)).2
  have hP_smyth : funRelSmyth
      (tenseP hA F (transform (funUnsharpMul B C)))
      (tenseP hA F (transform B)) := by
    rw [← tenseP_transform_funUnsharpMul_self F B]
    exact (tenseP_mono_relHoare hA F
      (Or.inr (funRelHoare_iff_relHoare_transform.mp hBC_BB))).1
  intro t
  exact hA.relSmyth_maximals_lowerBounds
    (tenseP hA F (transform B) t).nonempty (hP_smyth t)

/-- Theorem `\label{PGFHpropim}` (2) (function form):
$\Max L(P(\varphi(B \odot C))) \le_1 \Max L(P(\varphi(B))) \odot \Max L(P(\varphi(C)))$. -/
theorem funMaxLower_tenseP_transform_funUnsharpMul_relHoare
    (F : TimeFrame T) (B C : T → NonemptySet α) :
    funRelHoare
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (transform (funUnsharpMul B C))))
      (funUnsharpMul
        (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B)))
        (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform C)))) := by
  have hleft := funMaxLower_tenseP_transform_funUnsharpMul_le_left F B C
  have hcomm : funUnsharpMul B C = funUnsharpMul C B :=
    funext fun t ↦ setUnsharpMul_comm (B t) (C t)
  have hright : funRelHoare
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (transform (funUnsharpMul B C))))
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform C))) := by
    rw [hcomm]
    exact funMaxLower_tenseP_transform_funUnsharpMul_le_left F C B
  intro t
  exact relHoare_setUnsharpMul_of_relHoare (hleft t) (hright t)

/-- Theorem `\label{PGFHpropim}` (3) (function form):
$\Max L(F(\varphi(B \odot C))) \le_1 \Max L(F(\varphi(B))) \odot \Max L(F(\varphi(C)))$. -/
theorem funMaxLower_tenseF_transform_funUnsharpMul_relHoare
    (F : TimeFrame T) (B C : T → NonemptySet α) :
    funRelHoare
      (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (transform (funUnsharpMul B C))))
      (funUnsharpMul
        (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform B)))
        (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F (transform C)))) :=
  funMaxLower_tenseP_transform_funUnsharpMul_relHoare F.dual B C

/-- Theorem `\label{PGFHpropim}` (2) (subset form via `projEval`):
$\Max L(P(B \odot C)) \le_1 \Max L(P(B)) \odot \Max L(P(C))$. -/
theorem funMaxLower_tenseP_projUnsharpMul_relHoare
    (F : TimeFrame T) (B C : NonemptySet (T → α)) :
    funRelHoare
      (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (projUnsharpMul B C)))
      (funUnsharpMul
        (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B))
        (funMaxLower (tenseP IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F C))) := by
  have h := funMaxLower_tenseP_transform_funUnsharpMul_relHoare F (projEval B) (projEval C)
  rwa [tenseP_transform_projEval, tenseP_transform_projEval] at h

/-- Theorem `\label{PGFHpropim}` (3) (subset form via `projEval`):
$\Max L(F(B \odot C)) \le_1 \Max L(F(B)) \odot \Max L(F(C))$. -/
theorem funMaxLower_tenseF_projUnsharpMul_relHoare
    (F : TimeFrame T) (B C : NonemptySet (T → α)) :
    funRelHoare
      (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F
        (projUnsharpMul B C)))
      (funUnsharpMul
        (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F B))
        (funMaxLower (tenseF IsMLUBComplete.of_wellFoundedGT_wellFoundedLT F C))) :=
  funMaxLower_tenseP_projUnsharpMul_relHoare F.dual B C

end TenseInteraction

end Papers.arxiv_2406_20034
