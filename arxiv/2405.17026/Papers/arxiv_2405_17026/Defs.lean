module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Word maps, polynomial maps
and image ratios", arXiv:2405.17026 (v1), https://arxiv.org/abs/2405.17026v1. Original paper
copyright (c) 2024 Saikat Panja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2405_17026/README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Nilpotent.Engel
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Word Images, Polynomial Word Images, and Image Ratios

This module formalizes the foundational definitions and structural properties of word images and
image ratios for group words, univariate polynomials, and noncommutative polynomials (elements of
a free algebra) over associative algebras, following Saikat Panja, *"Word maps, polynomial maps
and image ratios"* (`arXiv:2405.17026v1`), together with the multiplicative topological density
criterion on `[0, 1]` underlying the main density theorems.

## Main declarations

* **Group word images and image ratios** (`namespace FreeGroup`):
  `FreeGroup.wordImage`, `FreeGroup.natCard_wordImage_congr`, `FreeGroup.natCard_wordImage_prod`,
  `FreeGroup.imageRatio`, `FreeGroup.imageRatio_congr`, `FreeGroup.imageRatio_of_subsingleton`,
  `FreeGroup.one_div_natCard_le_imageRatio`, `FreeGroup.imageRatio_le_one`,
  `FreeGroup.imageRatio_pos`, `FreeGroup.imageRatio_mem_Icc`, `FreeGroup.imageRatio_prod`,
  `FreeGroup.imageRatio_pi`, `FreeGroup.imageRatioSet`, `FreeGroup.imageRatio_mem_imageRatioSet`,
  `FreeGroup.one_mem_imageRatioSet`, `FreeGroup.imageRatioSet_subset_Icc`,
  `FreeGroup.mul_mem_imageRatioSet`, `FreeGroup.pow_mem_imageRatioSet`.
* **Canonical Engel and power group words** (`namespace FreeGroup`):
  `FreeGroup.engelWord`, `FreeGroup.evalWord_engelWord`, `FreeGroup.wordImage_engelWord`,
  `FreeGroup.natCard_wordImage_engelWord`, `FreeGroup.engelWord_mem_commutator`,
  `FreeGroup.powerWord`, `FreeGroup.evalWord_powerWord`, `FreeGroup.wordImage_powerWord`,
  `FreeGroup.natCard_wordImage_powerWord`.
* **Univariate polynomial word images and image ratios on associative algebras**
  (`namespace Polynomial`):
  `Polynomial.wordImage`, `Polynomial.wordImage_X_pow`, `Polynomial.imageRatio`,
  `Polynomial.imageRatio_congr`, `Polynomial.imageRatio_of_subsingleton`,
  `Polynomial.one_div_natCard_le_imageRatio`, `Polynomial.imageRatio_le_one`,
  `Polynomial.imageRatio_mem_Icc`, `Polynomial.imageRatio_prod`, `Polynomial.imageRatio_pi`,
  `Polynomial.imageRatioSet`, `Polynomial.imageRatio_mem_imageRatioSet`,
  `Polynomial.one_mem_imageRatioSet`, `Polynomial.imageRatioSet_subset_Icc`,
  `Polynomial.mul_mem_imageRatioSet`, `Polynomial.pow_mem_imageRatioSet`.
* **Free-algebra word evaluation, word images, and univariate bridge** (`namespace FreeAlgebra`):
  `FreeAlgebra.evalWord`, `FreeAlgebra.wordImage`, `FreeAlgebra.imageRatio`,
  `FreeAlgebra.imageRatio_prod`, `FreeAlgebra.imageRatioSet`,
  `FreeAlgebra.imageRatio_mem_imageRatioSet`, `FreeAlgebra.one_mem_imageRatioSet`,
  `FreeAlgebra.imageRatioSet_subset_Icc`, `FreeAlgebra.mul_mem_imageRatioSet`,
  `FreeAlgebra.imageRatio_ι_pow`, `FreeAlgebra.imageRatioSet_ι_pow`.
* **Multiplicative topological density criterion** (`namespace Set`):
  `Set.closure_eq_Icc_of_mul_mem_of_tendsto_one`.

## Source correspondence

Anchored to `arXiv:2405.17026`:

* `sec-intro.tex` (`\label{sec:introin}`, `\label{eq:1}`, lines 3–28):
  word maps and polynomial maps, `FreeGroup.wordImage`, `Polynomial.wordImage`,
  `FreeAlgebra.evalWord`, `FreeAlgebra.wordImage`, image ratio $\mu(\omega, A)$
  (`FreeGroup.imageRatio`, `Polynomial.imageRatio`, `FreeAlgebra.imageRatio`), elementary bounds
  $1 / |A| \le \mu(\omega, A) \le 1$ (`FreeGroup.one_div_natCard_le_imageRatio`,
  `FreeGroup.imageRatio_le_one`, `Polynomial.one_div_natCard_le_imageRatio`,
  `Polynomial.imageRatio_le_one`, `FreeAlgebra.one_div_natCard_le_imageRatio`,
  `FreeAlgebra.imageRatio_le_one`), and image-ratio sets $\mathrm{R}_{\mathbf{C}}(\omega)$
  (`FreeGroup.imageRatioSet`, `Polynomial.imageRatioSet`, `FreeAlgebra.imageRatioSet`).
* `sec-power-group.tex` (`\label{sec:finite-groups}`, lines 13–25, 74, 77–104):
  Engel words $e_i \in [F_2, F_2]$ (`FreeGroup.engelWord`, `FreeGroup.engelWord_mem_commutator`),
  power words $\theta_M(x) = x^M$ (`FreeGroup.powerWord`), multiplicativity on finite direct
  products (`FreeGroup.imageRatio_prod`), and topological density of multiplicative subsemigroups
  of $[0, 1]$ (`Set.closure_eq_Icc_of_mul_mem_of_tendsto_one`).
* `sec-power-ring.tex` (`\label{sec:ratio-ring}`, lines 2–4, 26–29):
  polynomial power maps $x^M$ on associative algebras and compatibility between `FreeAlgebra` and
  `Polynomial` (`Polynomial.wordImage_X_pow`, `FreeAlgebra.imageRatio_ι_pow`,
  `FreeAlgebra.imageRatioSet_ι_pow`).
-/

universe u

@[expose] public section

open scoped commutatorElement

namespace Papers.arxiv_2405_17026

/-! ### Private Cardinality Ratio Helpers -/

section SetRatioHelpers

private lemma setRatio_of_subsingleton {X : Type*} [Subsingleton X] {S : Set X}
    (hS : S.Nonempty) : (Nat.card S : ℝ) / (Nat.card X : ℝ) = 1 := by
  rcases hS with ⟨x₀, hx₀⟩
  have hUX : Unique X := ⟨⟨x₀⟩, fun x ↦ Subsingleton.elim x x₀⟩
  have hUS : Unique S := ⟨⟨⟨x₀, hx₀⟩⟩, fun y ↦ Subsingleton.elim y ⟨x₀, hx₀⟩⟩
  simp

private lemma one_div_natCard_le_setRatio {X : Type*} [Finite X] {S : Set X}
    (hS : S.Nonempty) : (1 : ℝ) / (Nat.card X : ℝ) ≤ (Nat.card S : ℝ) / (Nat.card X : ℝ) := by
  have hneS : Nonempty S := hS.to_subtype
  have hcardS : (1 : ℝ) ≤ (Nat.card S : ℝ) := by exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  exact div_le_div_of_nonneg_right hcardS (Nat.cast_nonneg _)

private lemma setRatio_le_one {X : Type*} [Finite X] (S : Set X) :
    (Nat.card S : ℝ) / (Nat.card X : ℝ) ≤ 1 := by
  have hle : (Nat.card S : ℝ) ≤ (Nat.card X : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

private lemma setRatio_pos {X : Type*} [Finite X] {S : Set X} (hS : S.Nonempty) :
    0 < (Nat.card S : ℝ) / (Nat.card X : ℝ) := by
  rcases hS with ⟨x₀, hx₀⟩
  have hneX : Nonempty X := ⟨x₀⟩
  have hposX : (0 : ℝ) < (Nat.card X : ℝ) := by exact_mod_cast Nat.card_pos
  exact lt_of_lt_of_le (one_div_pos.mpr hposX) (one_div_natCard_le_setRatio ⟨x₀, hx₀⟩)

private lemma natCard_set_prod {X Y : Type*} (S : Set X) (T : Set Y) :
    Nat.card ↥(S ×ˢ T) = Nat.card S * Nat.card T := by
  rw [Nat.card_congr (Equiv.Set.prod S T), Nat.card_prod]

private lemma setRatio_prod {X Y : Type*} (S : Set X) (T : Set Y) :
    (Nat.card ↥(S ×ˢ T) : ℝ) / (Nat.card (X × Y) : ℝ) =
      ((Nat.card S : ℝ) / (Nat.card X : ℝ)) * ((Nat.card T : ℝ) / (Nat.card Y : ℝ)) := by
  rw [natCard_set_prod, Nat.card_prod]
  push_cast
  ring

private lemma setRatio_univPi {ι : Type*} [Fintype ι] {X : ι → Type*} (S : ∀ i, Set (X i)) :
    (Nat.card ↥(Set.pi Set.univ S) : ℝ) / (Nat.card (∀ i, X i) : ℝ) =
      ∏ i, ((Nat.card (S i) : ℝ) / (Nat.card (X i) : ℝ)) := by
  rw [Nat.card_congr (Equiv.Set.univPi S), Nat.card_pi, Nat.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]

end SetRatioHelpers

/-! ### 1. Group Word Images, Image Ratios, and Canonical Words -/

namespace FreeGroup

section WordImageAndRatio

/-- The word image $\omega(G) \subseteq G$ of a free-group word `w : FreeGroup α` on a group `G`,
defined as the range of the word evaluation map `FreeGroup.evalWord w : (α → G) → G`. -/
def wordImage {α : Type*} (w : FreeGroup α) (G : Type*) [Group G] : Set G :=
  Set.range (FreeGroup.evalWord w (G := G))

/-- Definitional unfolding of `FreeGroup.wordImage`. -/
theorem wordImage_def {α : Type*} (w : FreeGroup α) (G : Type*) [Group G] :
    wordImage w G = Set.range (FreeGroup.evalWord w (G := G)) := rfl

/-- Membership characterization for `FreeGroup.wordImage`. -/
@[simp, grind =]
theorem mem_wordImage_iff {α G : Type*} [Group G] {w : FreeGroup α} {x : G} :
    x ∈ wordImage w G ↔ ∃ g : α → G, w.evalWord g = x := Iff.rfl

/-- The identity element `1 : G` belongs to every group word image `w.wordImage G`, witnessed by
evaluating `w` at the constant `1` assignment. -/
theorem one_mem_wordImage {α G : Type*} [Group G] (w : FreeGroup α) :
    (1 : G) ∈ wordImage w G := by
  rw [mem_wordImage_iff]
  refine ⟨fun _ ↦ 1, ?_⟩
  have h := FreeGroup.map_evalWord (1 : G →* G) w (fun _ ↦ 1)
  simpa [Function.comp_def] using h.symm

/-- Every group word image `w.wordImage G` is nonempty. -/
theorem wordImage_nonempty {α G : Type*} [Group G] (w : FreeGroup α) :
    (wordImage w G).Nonempty := ⟨1, one_mem_wordImage w⟩

/-- Multiplicatively isomorphic groups have word images of equal `Nat.card`. -/
theorem natCard_wordImage_congr {α G H : Type*} [Group G] [Group H]
    (w : FreeGroup α) (e : G ≃* H) :
    Nat.card (wordImage w G) = Nat.card (wordImage w H) := by
  have himg : e '' wordImage w G = wordImage w H := by
    ext y
    simp only [Set.mem_image, mem_wordImage_iff]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨e ∘ g, (FreeGroup.map_evalWord e.toMonoidHom w g).symm⟩
    · rintro ⟨h, rfl⟩
      refine ⟨w.evalWord (e.symm ∘ h), ⟨e.symm ∘ h, rfl⟩, ?_⟩
      change e.toMonoidHom (w.evalWord (e.symm ∘ h)) = w.evalWord h
      rw [FreeGroup.map_evalWord]
      congr 1
      ext a
      exact e.apply_symm_apply (h a)
  rw [← himg]
  exact Nat.card_congr (Equiv.Set.image e (wordImage w G) e.injective)

private lemma wordImage_prod_eq {α G H : Type*} [Group G] [Group H] (w : FreeGroup α) :
    wordImage w (G × H) = wordImage w G ×ˢ wordImage w H := by
  ext ⟨x, y⟩
  simp only [mem_wordImage_iff, Set.mem_prod]
  constructor
  · rintro ⟨gh, hgh⟩
    exact ⟨⟨Prod.fst ∘ gh,
        (FreeGroup.map_evalWord (MonoidHom.fst G H) w gh).symm.trans (congrArg Prod.fst hgh)⟩,
      ⟨Prod.snd ∘ gh,
        (FreeGroup.map_evalWord (MonoidHom.snd G H) w gh).symm.trans (congrArg Prod.snd hgh)⟩⟩
  · rintro ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
    refine ⟨fun a ↦ (g a, h a), Prod.ext ?_ ?_⟩
    · exact FreeGroup.map_evalWord (MonoidHom.fst G H) w (fun a ↦ (g a, h a))
    · exact FreeGroup.map_evalWord (MonoidHom.snd G H) w (fun a ↦ (g a, h a))

private lemma wordImage_pi_eq {α ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w : FreeGroup α) :
    wordImage w (∀ i, G i) = Set.pi Set.univ fun i ↦ wordImage w (G i) := by
  ext x
  simp only [mem_wordImage_iff, Set.mem_univ_pi]
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨fun a ↦ g a i, (FreeGroup.map_evalWord (Pi.evalMonoidHom G i) w g).symm⟩
  · intro hx
    choose g hg using hx
    refine ⟨fun a i ↦ g i a, funext fun i ↦ ?_⟩
    exact (FreeGroup.map_evalWord (Pi.evalMonoidHom G i) w (fun a j ↦ g j a)).trans (hg i)

/-- The cardinality `Nat.card` of `w.wordImage (G × H)` factors as the product of the word-image
cardinalities on `G` and `H`. -/
theorem natCard_wordImage_prod {α G H : Type*} [Group G] [Group H] (w : FreeGroup α) :
    Nat.card (wordImage w (G × H)) =
      Nat.card (wordImage w G) * Nat.card (wordImage w H) := by
  rw [wordImage_prod_eq, natCard_set_prod]

/-- The image ratio $\mu(\omega, G) = |\omega(G)| / |G| \in \mathbb{R}$ of a group word
`w : FreeGroup α` on a group `G`. -/
noncomputable def imageRatio {α : Type*} (w : FreeGroup α) (G : Type*) [Group G] : ℝ :=
  (Nat.card (wordImage w G) : ℝ) / (Nat.card G : ℝ)

/-- Definitional unfolding of `FreeGroup.imageRatio`. -/
theorem imageRatio_def {α : Type*} (w : FreeGroup α) (G : Type*) [Group G] :
    imageRatio w G = (Nat.card (wordImage w G) : ℝ) / (Nat.card G : ℝ) := rfl

/-- Multiplicatively isomorphic groups have identical image ratios for any word `w`. -/
theorem imageRatio_congr {α G H : Type*} [Group G] [Group H] (w : FreeGroup α) (e : G ≃* H) :
    imageRatio w G = imageRatio w H := by
  rw [imageRatio_def, imageRatio_def, natCard_wordImage_congr w e, Nat.card_congr e.toEquiv]

/-- On any trivial (`Subsingleton`) group `G`, every word `w` has image ratio `1`. -/
theorem imageRatio_of_subsingleton {α G : Type*} [Group G] [Subsingleton G] (w : FreeGroup α) :
    imageRatio w G = 1 :=
  setRatio_of_subsingleton (wordImage_nonempty w)

/-- On any finite group `G`, the image ratio of `w` is at least `1 / |G|`. -/
theorem one_div_natCard_le_imageRatio {α G : Type*} [Group G] [Finite G] (w : FreeGroup α) :
    (1 : ℝ) / (Nat.card G : ℝ) ≤ imageRatio w G :=
  one_div_natCard_le_setRatio (wordImage_nonempty w)

/-- On any finite group `G`, the image ratio of `w` is at most `1`. -/
theorem imageRatio_le_one {α G : Type*} [Group G] [Finite G] (w : FreeGroup α) :
    imageRatio w G ≤ 1 := setRatio_le_one (wordImage w G)

/-- On any finite group `G`, the image ratio of `w` is strictly positive. -/
theorem imageRatio_pos {α G : Type*} [Group G] [Finite G] (w : FreeGroup α) :
    0 < imageRatio w G := setRatio_pos (wordImage_nonempty w)

/-- On any finite group `G`, the image ratio of `w` lies in `[0, 1]`. -/
theorem imageRatio_mem_Icc {α G : Type*} [Group G] [Finite G] (w : FreeGroup α) :
    imageRatio w G ∈ Set.Icc 0 1 := ⟨(imageRatio_pos w).le, imageRatio_le_one w⟩

/-- Multiplicativity of group image ratios under binary direct products:
$\mu(\omega, G \times H) = \mu(\omega, G) \cdot \mu(\omega, H)$. -/
theorem imageRatio_prod {α G H : Type*} [Group G] [Group H]
    (w : FreeGroup α) : imageRatio w (G × H) = imageRatio w G * imageRatio w H := by
  rw [imageRatio_def, imageRatio_def, imageRatio_def, wordImage_prod_eq]
  exact setRatio_prod (wordImage w G) (wordImage w H)

/-- Multiplicativity of group image ratios under finite indexed direct products. -/
theorem imageRatio_pi {α ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (w : FreeGroup α) :
    imageRatio w (∀ i, G i) = ∏ i, imageRatio w (G i) := by
  simp only [imageRatio_def]; rw [wordImage_pi_eq]
  exact setRatio_univPi fun i ↦ wordImage w (G i)

/-- The set $\mathrm{R}(\omega) \subseteq \mathbb{R}$ of all image ratios of a word
`w : FreeGroup α` realized over finite groups. -/
def imageRatioSet {α : Type*} (w : FreeGroup α) : Set ℝ :=
  { r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G), imageRatio w G = r }

/-- Definitional unfolding of `FreeGroup.imageRatioSet`. -/
theorem imageRatioSet_def {α : Type*} (w : FreeGroup α) :
    imageRatioSet w = { r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G), imageRatio w G = r } :=
  rfl

/-- Membership characterization for `FreeGroup.imageRatioSet`. -/
@[simp, grind =]
theorem mem_imageRatioSet_iff {α : Type*} {w : FreeGroup α} {r : ℝ} :
    r ∈ imageRatioSet w ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G), imageRatio w G = r := Iff.rfl

/-- For any finite group `G` in any universe, `w.imageRatio G` belongs to `w.imageRatioSet`. -/
theorem imageRatio_mem_imageRatioSet {α G : Type*} [Group G] [Finite G]
    (w : FreeGroup α) :
    imageRatio w G ∈ imageRatioSet w := by
  let e : Fin (Nat.card G) ≃ G := (Finite.equivFin G).symm
  let instG : Group (Fin (Nat.card G)) := e.group
  exact ⟨Fin (Nat.card G), instG, inferInstance, imageRatio_congr w e.mulEquiv⟩

/-- `1` belongs to `w.imageRatioSet` for every word `w`, witnessed by the trivial group `PUnit`. -/
theorem one_mem_imageRatioSet {α : Type*} (w : FreeGroup α) :
    (1 : ℝ) ∈ imageRatioSet w :=
  imageRatio_of_subsingleton w (G := PUnit.{1}) ▸
    imageRatio_mem_imageRatioSet w (G := PUnit.{1})

/-- Every image-ratio set `w.imageRatioSet` is contained in `[0, 1]`. -/
theorem imageRatioSet_subset_Icc {α : Type*} (w : FreeGroup α) :
    imageRatioSet w ⊆ Set.Icc 0 1 := by
  rintro r ⟨G, _, _, rfl⟩
  exact imageRatio_mem_Icc w

/-- `w.imageRatioSet` is closed under multiplication, witnessed by binary direct products of finite
groups. -/
theorem mul_mem_imageRatioSet {α : Type*} {w : FreeGroup α} {r s : ℝ}
    (hr : r ∈ imageRatioSet w) (hs : s ∈ imageRatioSet w) :
    r * s ∈ imageRatioSet w := by
  rcases hr with ⟨G, _, _, rfl⟩
  rcases hs with ⟨H, _, _, rfl⟩
  rw [← imageRatio_prod w]
  exact imageRatio_mem_imageRatioSet w

/-- `w.imageRatioSet` is closed under natural-number powers. -/
theorem pow_mem_imageRatioSet {α : Type*} {w : FreeGroup α} {r : ℝ}
    (hr : r ∈ imageRatioSet w) :
    ∀ k : ℕ, r ^ k ∈ imageRatioSet w
  | 0 => pow_zero r ▸ one_mem_imageRatioSet w
  | k + 1 => pow_succ r k ▸ mul_mem_imageRatioSet (pow_mem_imageRatioSet hr k) hr

end WordImageAndRatio

section CanonicalWords

/-- The `i`-th two-variable left-normed Engel word $e_i = [x_0, {}_i x_1]$ in
`FreeGroup (Fin 2)`. -/
def engelWord (i : ℕ) : FreeGroup (Fin 2) :=
  engelCommutator (FreeGroup.of 0) (FreeGroup.of 1) i

/-- Definitional unfolding of `FreeGroup.engelWord`. -/
theorem engelWord_def (i : ℕ) :
    engelWord i = engelCommutator (FreeGroup.of 0) (FreeGroup.of 1) i := rfl

/-- Base case `engelWord 0 = x₀`. -/
@[simp, grind =]
theorem engelWord_zero : engelWord 0 = FreeGroup.of 0 := rfl

/-- Recursive step `engelWord (i + 1) = ⁅engelWord i, x₁⁆`. -/
@[simp, grind =]
theorem engelWord_succ (i : ℕ) : engelWord (i + 1) = ⁅engelWord i, FreeGroup.of 1⁆ := rfl

/-- The first Engel word `engelWord 1` is the simple commutator `⁅x₀, x₁⁆`. -/
@[simp, grind =]
theorem engelWord_one : engelWord 1 = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := rfl

/-- Evaluating `engelWord i` at `g : Fin 2 → G` yields `engelCommutator (g 0) (g 1) i`. -/
@[simp, grind =]
theorem evalWord_engelWord {G : Type*} [Group G] (i : ℕ) (g : Fin 2 → G) :
    (engelWord i).evalWord g = engelCommutator (g 0) (g 1) i := by
  induction i with
  | zero => rw [engelWord_zero, FreeGroup.evalWord_of, engelCommutator_zero]
  | succ i ih =>
    rw [engelWord_succ, FreeGroup.evalWord_commutatorElement, ih, FreeGroup.evalWord_of,
      engelCommutator_succ]

/-- The word image of `engelWord i` on `G` equals the range of `(x, y) ↦ engelCommutator x y i` on
`G × G`. -/
theorem wordImage_engelWord (i : ℕ) (G : Type*) [Group G] :
    wordImage (engelWord i) G = Set.range fun p : G × G ↦ engelCommutator p.1 p.2 i := by
  ext z
  simp only [mem_wordImage_iff, evalWord_engelWord, Set.mem_range, Prod.exists]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g 0, g 1, hg⟩, fun ⟨x, y, hxy⟩ ↦ ⟨![x, y], hxy⟩⟩

/-- Cardinality of `(engelWord i).wordImage G` expressed as the cardinality of the range of
`(x, y) ↦ engelCommutator x y i`. -/
theorem natCard_wordImage_engelWord (i : ℕ) (G : Type*) [Group G] :
    Nat.card (wordImage (engelWord i) G) =
      Nat.card (Set.range fun p : G × G ↦ engelCommutator p.1 p.2 i) := by
  rw [wordImage_engelWord]

/-- For every `i ≥ 1`, `engelWord i` belongs to the commutator subgroup
`commutator (FreeGroup (Fin 2))`. -/
theorem engelWord_mem_commutator {i : ℕ} (hi : 1 ≤ i) :
    engelWord i ∈ commutator (FreeGroup (Fin 2)) := by
  cases i with
  | zero => omega
  | succ k =>
    rw [engelWord_succ, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The single-variable power word $x_0^M$ in `FreeGroup (Fin 1)` inducing the power map
$\theta_M(x) = x^M$. -/
def powerWord (M : ℕ) : FreeGroup (Fin 1) := FreeGroup.of 0 ^ M

/-- Definitional unfolding of `FreeGroup.powerWord`. -/
theorem powerWord_def (M : ℕ) : powerWord M = FreeGroup.of 0 ^ M := rfl

/-- Evaluating `powerWord M` at `g : Fin 1 → G` yields `g 0 ^ M`. -/
@[simp, grind =]
theorem evalWord_powerWord {G : Type*} [Group G] (M : ℕ) (g : Fin 1 → G) :
    (powerWord M).evalWord g = g 0 ^ M := by
  rw [powerWord_def, FreeGroup.evalWord_pow, FreeGroup.evalWord_of]

/-- The word image of `powerWord M` on `G` equals the set of `M`-th powers in `G`. -/
theorem wordImage_powerWord (M : ℕ) (G : Type*) [Group G] :
    wordImage (powerWord M) G = Set.range fun x : G ↦ x ^ M := by
  ext z
  simp only [mem_wordImage_iff, evalWord_powerWord, Set.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g 0, hg⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩

/-- Cardinality of `(powerWord M).wordImage G` expressed as the cardinality of the set of `M`-th
powers in `G`. -/
theorem natCard_wordImage_powerWord (M : ℕ) (G : Type*) [Group G] :
    Nat.card (wordImage (powerWord M) G) = Nat.card (Set.range fun x : G ↦ x ^ M) := by
  rw [wordImage_powerWord]

end CanonicalWords

end FreeGroup

/-! ### 2. Univariate Polynomial Word Images and Image Ratios on Associative Algebras -/

namespace Polynomial

/-- The polynomial word image $p(A) = \{p(x) : x \in A\} \subseteq A$ of `p : Polynomial R` on an
associative `R`-algebra `A`. -/
noncomputable def wordImage {R : Type*} [CommSemiring R] (p : Polynomial R) (A : Type*)
    [Semiring A] [Algebra R A] : Set A :=
  Set.range fun x : A ↦ Polynomial.aeval x p

/-- Definitional unfolding of `Polynomial.wordImage`. -/
theorem wordImage_def {R : Type*} [CommSemiring R] (p : Polynomial R) (A : Type*)
    [Semiring A] [Algebra R A] :
    wordImage p A = Set.range fun x : A ↦ Polynomial.aeval x p :=
  rfl

/-- Membership characterization for `Polynomial.wordImage`. -/
@[simp, grind =]
theorem mem_wordImage_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {p : Polynomial R} {y : A} :
    y ∈ wordImage p A ↔ ∃ x : A, Polynomial.aeval x p = y :=
  Iff.rfl

/-- Every polynomial word image `p.wordImage A` on an `R`-algebra `A` is nonempty, witnessed by
evaluating at `0 : A`. -/
theorem wordImage_nonempty {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (p : Polynomial R) : (wordImage p A).Nonempty :=
  ⟨Polynomial.aeval (0 : A) p, 0, rfl⟩

/-- The word image of the monomial `X ^ M` on an `R`-algebra `A` is the set of `M`-th powers in
`A`. -/
@[simp, grind =]
theorem wordImage_X_pow {R : Type*} [CommSemiring R] (M : ℕ) (A : Type*)
    [Semiring A] [Algebra R A] :
    wordImage (Polynomial.X ^ M : Polynomial R) A = Set.range fun x : A ↦ x ^ M := by
  ext y; simp

/-- `R`-algebra isomorphisms preserve `Nat.card` of univariate polynomial word images. -/
theorem natCard_wordImage_congr {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (p : Polynomial R) (e : A ≃ₐ[R] B) :
    Nat.card (wordImage p A) = Nat.card (wordImage p B) := by
  have himg : e '' wordImage p A = wordImage p B := by
    ext y
    simp only [Set.mem_image, mem_wordImage_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, Polynomial.aeval_algHom_apply e.toAlgHom x p⟩
    · rintro ⟨b, rfl⟩
      refine ⟨Polynomial.aeval (e.symm b) p, ⟨e.symm b, rfl⟩, ?_⟩
      change e.toAlgHom (Polynomial.aeval (e.symm b) p) = Polynomial.aeval b p
      rw [← Polynomial.aeval_algHom_apply]
      simp
  rw [← himg]
  exact Nat.card_congr (Equiv.Set.image e (wordImage p A) e.injective)

private lemma wordImage_prod_eq {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (p : Polynomial R) :
    wordImage p (A × B) = wordImage p A ×ˢ wordImage p B := by
  ext ⟨a, b⟩
  simp only [mem_wordImage_iff, Set.mem_prod]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.1, (Polynomial.aeval_algHom_apply (AlgHom.fst R A B) x p).trans
        (congrArg Prod.fst hx)⟩,
      ⟨x.2, (Polynomial.aeval_algHom_apply (AlgHom.snd R A B) x p).trans
        (congrArg Prod.snd hx)⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    refine ⟨(x, y), Prod.ext ?_ ?_⟩
    · exact (Polynomial.aeval_algHom_apply (AlgHom.fst R A B) (x, y) p).symm
    · exact (Polynomial.aeval_algHom_apply (AlgHom.snd R A B) (x, y) p).symm

private lemma wordImage_pi_eq {R ι : Type*} [CommSemiring R] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (p : Polynomial R) :
    wordImage p (∀ i, A i) = Set.pi Set.univ fun i ↦ wordImage p (A i) := by
  ext y
  simp only [mem_wordImage_iff, Set.mem_univ_pi]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, Polynomial.aeval_algHom_apply (Pi.evalAlgHom R A i) x p⟩
  · intro hy
    choose x hx using hy
    refine ⟨x, funext fun i ↦ ?_⟩
    exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom R A i) x p).symm.trans (hx i)

/-- The cardinality `Nat.card` of `p.wordImage (A × B)` factors across direct products of
`R`-algebras. -/
theorem natCard_wordImage_prod {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (p : Polynomial R) :
    Nat.card (wordImage p (A × B)) =
      Nat.card (wordImage p A) * Nat.card (wordImage p B) := by
  rw [wordImage_prod_eq, natCard_set_prod]

/-- The image ratio $\mu(p, A) = |p(A)| / |A| \in \mathbb{R}$ of a polynomial `p : Polynomial R`
on an associative `R`-algebra `A`. -/
noncomputable def imageRatio {R : Type*} [CommSemiring R] (p : Polynomial R) (A : Type*)
    [Semiring A] [Algebra R A] : ℝ :=
  (Nat.card (wordImage p A) : ℝ) / (Nat.card A : ℝ)

/-- Definitional unfolding of `Polynomial.imageRatio`. -/
theorem imageRatio_def {R : Type*} [CommSemiring R] (p : Polynomial R) (A : Type*)
    [Semiring A] [Algebra R A] :
    imageRatio p A = (Nat.card (wordImage p A) : ℝ) / (Nat.card A : ℝ) := rfl

/-- Isomorphic `R`-algebras have identical polynomial image ratios. -/
theorem imageRatio_congr {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (p : Polynomial R) (e : A ≃ₐ[R] B) : imageRatio p A = imageRatio p B := by
  rw [imageRatio_def, imageRatio_def, natCard_wordImage_congr p e, Nat.card_congr e.toEquiv]

/-- On any trivial (`Subsingleton`) `R`-algebra `A`, every polynomial `p` has image ratio `1`. -/
theorem imageRatio_of_subsingleton {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Subsingleton A] (p : Polynomial R) : imageRatio p A = 1 :=
  setRatio_of_subsingleton (wordImage_nonempty p)

/-- On any finite `R`-algebra `A`, the image ratio of `p` is at least `1 / |A|`. -/
theorem one_div_natCard_le_imageRatio {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (p : Polynomial R) :
    (1 : ℝ) / (Nat.card A : ℝ) ≤ imageRatio p A :=
  one_div_natCard_le_setRatio (wordImage_nonempty p)

/-- On any finite `R`-algebra `A`, the image ratio of `p` is at most `1`. -/
theorem imageRatio_le_one {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (p : Polynomial R) : imageRatio p A ≤ 1 :=
  setRatio_le_one (wordImage p A)

/-- On any finite `R`-algebra `A`, the image ratio of `p` is strictly positive. -/
theorem imageRatio_pos {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (p : Polynomial R) : 0 < imageRatio p A :=
  setRatio_pos (wordImage_nonempty p)

/-- On any finite `R`-algebra `A`, the image ratio of `p` lies in `[0, 1]`. -/
theorem imageRatio_mem_Icc {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (p : Polynomial R) : imageRatio p A ∈ Set.Icc 0 1 :=
  ⟨(imageRatio_pos p).le, imageRatio_le_one p⟩

/-- Multiplicativity of polynomial image ratios under binary direct products of `R`-algebras. -/
theorem imageRatio_prod {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (p : Polynomial R) : imageRatio p (A × B) = imageRatio p A * imageRatio p B := by
  rw [imageRatio_def, imageRatio_def, imageRatio_def, wordImage_prod_eq]
  exact setRatio_prod (wordImage p A) (wordImage p B)

/-- Multiplicativity of polynomial image ratios under finite indexed direct products of
`R`-algebras. -/
theorem imageRatio_pi {R ι : Type*} [CommSemiring R] [Fintype ι] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (p : Polynomial R) :
    imageRatio p (∀ i, A i) = ∏ i, imageRatio p (A i) := by
  simp only [imageRatio_def]; rw [wordImage_pi_eq]
  exact setRatio_univPi fun i ↦ wordImage p (A i)

/-- The set $\mathrm{R}(p) \subseteq \mathbb{R}$ of image ratios of `p : Polynomial R` over finite
associative `R`-algebras. -/
def imageRatioSet {R : Type u} [CommSemiring R] (p : Polynomial R) : Set ℝ :=
  { r : ℝ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A), imageRatio p A = r }

/-- Definitional unfolding of `Polynomial.imageRatioSet`. -/
theorem imageRatioSet_def {R : Type u} [CommSemiring R] (p : Polynomial R) :
    imageRatioSet p =
      { r : ℝ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A),
        imageRatio p A = r } := rfl

/-- Membership characterization for `Polynomial.imageRatioSet`. -/
@[simp, grind =]
theorem mem_imageRatioSet_iff {R : Type u} [CommSemiring R] {p : Polynomial R} {r : ℝ} :
    r ∈ imageRatioSet p ↔
      ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A), imageRatio p A = r := Iff.rfl

/-- For any finite associative `R`-algebra `A` in any universe, `p.imageRatio A` belongs to
`p.imageRatioSet`. -/
theorem imageRatio_mem_imageRatioSet {R : Type u} [CommSemiring R] {A : Type*}
    [Ring A] [Algebra R A] [Finite A] (p : Polynomial R) :
    imageRatio p A ∈ imageRatioSet p := by
  let e : ULift.{u} (Fin (Nat.card A)) ≃ A := Equiv.ulift.trans (Finite.equivFin A).symm
  let instRing : Ring (ULift.{u} (Fin (Nat.card A))) := e.ring
  let instAlg : Algebra R (ULift.{u} (Fin (Nat.card A))) := e.algebra R
  exact ⟨ULift.{u} (Fin (Nat.card A)), instRing, instAlg, inferInstance,
    imageRatio_congr p (e.algEquiv R)⟩

/-- `1` belongs to `p.imageRatioSet` for every polynomial `p`, witnessed by the zero `R`-algebra
`PUnit`. -/
theorem one_mem_imageRatioSet {R : Type u} [CommSemiring R] (p : Polynomial R) :
    (1 : ℝ) ∈ imageRatioSet p :=
  imageRatio_of_subsingleton p (A := PUnit.{u + 1}) ▸
    imageRatio_mem_imageRatioSet p (A := PUnit.{u + 1})

/-- Every polynomial image-ratio set `p.imageRatioSet` is contained in `[0, 1]`. -/
theorem imageRatioSet_subset_Icc {R : Type u} [CommSemiring R] (p : Polynomial R) :
    imageRatioSet p ⊆ Set.Icc 0 1 := by
  rintro r ⟨A, _, _, _, rfl⟩
  exact imageRatio_mem_Icc p

/-- `p.imageRatioSet` is closed under multiplication, witnessed by binary direct products of finite
`R`-algebras. -/
theorem mul_mem_imageRatioSet {R : Type u} [CommSemiring R] {p : Polynomial R} {r s : ℝ}
    (hr : r ∈ imageRatioSet p) (hs : s ∈ imageRatioSet p) :
    r * s ∈ imageRatioSet p := by
  rcases hr with ⟨A, _, _, _, rfl⟩
  rcases hs with ⟨B, _, _, _, rfl⟩
  rw [← imageRatio_prod p]
  exact imageRatio_mem_imageRatioSet p

/-- `p.imageRatioSet` is closed under natural-number powers. -/
theorem pow_mem_imageRatioSet {R : Type u} [CommSemiring R] {p : Polynomial R} {r : ℝ}
    (hr : r ∈ imageRatioSet p) :
    ∀ k : ℕ, r ^ k ∈ imageRatioSet p
  | 0 => pow_zero r ▸ one_mem_imageRatioSet p
  | k + 1 => pow_succ r k ▸ mul_mem_imageRatioSet (pow_mem_imageRatioSet hr k) hr

end Polynomial

/-! ### 3. Free-Algebra Word Evaluation, Image Ratios, and Univariate Bridge -/

namespace FreeAlgebra

/-- Evaluates a noncommutative polynomial `f : FreeAlgebra R α` at an assignment `g : α → A` in an
associative `R`-algebra `A` via `FreeAlgebra.lift R g`. -/
def evalWord {R α : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R α) (g : α → A) : A :=
  FreeAlgebra.lift R g f

/-- Definitional unfolding of `FreeAlgebra.evalWord`. -/
theorem evalWord_def {R α : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (f : FreeAlgebra R α) (g : α → A) : evalWord f g = FreeAlgebra.lift R g f := rfl

/-- Evaluating a generator `FreeAlgebra.ι R a` at `g : α → A` yields `g a`. -/
@[simp, grind =]
theorem evalWord_ι {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : α) (g : α → A) : evalWord (FreeAlgebra.ι R a) g = g a :=
  FreeAlgebra.lift_ι_apply g a

/-- Evaluating `1 : FreeAlgebra R α` at `g` yields `1`. -/
@[simp, grind =]
theorem evalWord_one {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (g : α → A) :
    evalWord (1 : FreeAlgebra R α) g = 1 := map_one (FreeAlgebra.lift R g)

/-- Evaluating `0 : FreeAlgebra R α` at `g` yields `0`. -/
@[simp, grind =]
theorem evalWord_zero {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (g : α → A) :
    evalWord (0 : FreeAlgebra R α) g = 0 := map_zero (FreeAlgebra.lift R g)

/-- `FreeAlgebra.evalWord` distributes over addition. -/
@[simp, grind =]
theorem evalWord_add {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f₁ f₂ : FreeAlgebra R α) (g : α → A) :
    evalWord (f₁ + f₂) g = evalWord f₁ g + evalWord f₂ g := map_add (FreeAlgebra.lift R g) f₁ f₂

/-- `FreeAlgebra.evalWord` distributes over multiplication. -/
@[simp, grind =]
theorem evalWord_mul {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f₁ f₂ : FreeAlgebra R α) (g : α → A) :
    evalWord (f₁ * f₂) g = evalWord f₁ g * evalWord f₂ g := map_mul (FreeAlgebra.lift R g) f₁ f₂

/-- `FreeAlgebra.evalWord` commutes with natural-number powers. -/
@[simp, grind =]
theorem evalWord_pow {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : FreeAlgebra R α) (n : ℕ) (g : α → A) :
    evalWord (f ^ n) g = evalWord f g ^ n := map_pow (FreeAlgebra.lift R g) f n

/-- `FreeAlgebra.evalWord` commutes with scalar embedding `algebraMap R (FreeAlgebra R α)`. -/
@[simp, grind =]
theorem evalWord_algebraMap {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : R) (g : α → A) :
    evalWord (algebraMap R (FreeAlgebra R α) r) g = algebraMap R A r :=
  AlgHom.commutes (FreeAlgebra.lift R g) r

/-- `R`-algebra homomorphisms commute with `FreeAlgebra.evalWord`. -/
theorem map_evalWord {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (f : FreeAlgebra R α) (g : α → A) :
    φ (evalWord f g) = evalWord f (φ ∘ g) := by
  have hhom : φ.comp (FreeAlgebra.lift R g) = FreeAlgebra.lift R (φ ∘ g) := by
    apply FreeAlgebra.hom_ext; ext a; simp
  exact DFunLike.congr_fun hhom f

/-- The word image $f(A) \subseteq A$ of a free-algebra element `f : FreeAlgebra R α` on an
associative `R`-algebra `A`. -/
def wordImage {R α : Type*} [CommSemiring R] (f : FreeAlgebra R α) (A : Type*)
    [Semiring A] [Algebra R A] : Set A :=
  Set.range (FreeAlgebra.evalWord f (A := A))

/-- Definitional unfolding of `FreeAlgebra.wordImage`. -/
theorem wordImage_def {R α : Type*} [CommSemiring R] (f : FreeAlgebra R α) (A : Type*)
    [Semiring A] [Algebra R A] :
    wordImage f A = Set.range (FreeAlgebra.evalWord f (A := A)) := rfl

/-- Membership characterization for `FreeAlgebra.wordImage`. -/
@[simp, grind =]
theorem mem_wordImage_iff {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {f : FreeAlgebra R α} {y : A} :
    y ∈ wordImage f A ↔ ∃ g : α → A, evalWord f g = y := Iff.rfl

/-- Every free-algebra word image `f.wordImage A` is nonempty, witnessed by evaluating at `0`. -/
theorem wordImage_nonempty {R α A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : FreeAlgebra R α) : (wordImage f A).Nonempty :=
  ⟨evalWord f (fun _ ↦ 0), fun _ ↦ 0, rfl⟩

/-- The word image of `(FreeAlgebra.ι R a) ^ M` on an `R`-algebra `A` equals the set of `M`-th
powers in `A`. -/
@[simp, grind =]
theorem wordImage_ι_pow {R α : Type*} [CommSemiring R] (a : α) (M : ℕ) (A : Type*)
    [Semiring A] [Algebra R A] :
    wordImage (FreeAlgebra.ι R a ^ M) A = Set.range fun x : A ↦ x ^ M := by
  ext y
  simp only [mem_wordImage_iff, evalWord_pow, evalWord_ι, Set.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g a, hg⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩

/-- `R`-algebra isomorphisms preserve `Nat.card` of free-algebra word images. -/
theorem natCard_wordImage_congr {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (f : FreeAlgebra R α) (e : A ≃ₐ[R] B) :
    Nat.card (wordImage f A) = Nat.card (wordImage f B) := by
  have himg : e '' wordImage f A = wordImage f B := by
    ext y
    simp only [Set.mem_image, mem_wordImage_iff]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨e ∘ g, (map_evalWord e.toAlgHom f g).symm⟩
    · rintro ⟨h, rfl⟩
      refine ⟨evalWord f (e.symm ∘ h), ⟨e.symm ∘ h, rfl⟩, ?_⟩
      change e.toAlgHom (evalWord f (e.symm ∘ h)) = evalWord f h
      rw [map_evalWord]
      congr 1
      ext a
      exact e.apply_symm_apply (h a)
  rw [← himg]
  exact Nat.card_congr (Equiv.Set.image e (wordImage f A) e.injective)

private lemma wordImage_prod_eq {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (f : FreeAlgebra R α) :
    wordImage f (A × B) = wordImage f A ×ˢ wordImage f B := by
  ext ⟨a, b⟩
  simp only [mem_wordImage_iff, Set.mem_prod]
  constructor
  · rintro ⟨gh, hgh⟩
    exact ⟨⟨Prod.fst ∘ gh,
        (map_evalWord (AlgHom.fst R A B) f gh).symm.trans (congrArg Prod.fst hgh)⟩,
      ⟨Prod.snd ∘ gh,
        (map_evalWord (AlgHom.snd R A B) f gh).symm.trans (congrArg Prod.snd hgh)⟩⟩
  · rintro ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩
    refine ⟨fun x ↦ (g x, h x), Prod.ext ?_ ?_⟩
    · exact map_evalWord (AlgHom.fst R A B) f (fun x ↦ (g x, h x))
    · exact map_evalWord (AlgHom.snd R A B) f (fun x ↦ (g x, h x))

private lemma wordImage_pi_eq {R α ι : Type*} [CommSemiring R] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : FreeAlgebra R α) :
    wordImage f (∀ i, A i) = Set.pi Set.univ fun i ↦ wordImage f (A i) := by
  ext y
  simp only [mem_wordImage_iff, Set.mem_univ_pi]
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨fun a ↦ g a i, (map_evalWord (Pi.evalAlgHom R A i) f g).symm⟩
  · intro hy
    choose g hg using hy
    refine ⟨fun a i ↦ g i a, funext fun i ↦ ?_⟩
    exact (map_evalWord (Pi.evalAlgHom R A i) f (fun a j ↦ g j a)).trans (hg i)

/-- The cardinality `Nat.card` of `f.wordImage (A × B)` factors across direct products of
`R`-algebras. -/
theorem natCard_wordImage_prod {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (f : FreeAlgebra R α) :
    Nat.card (wordImage f (A × B)) =
      Nat.card (wordImage f A) * Nat.card (wordImage f B) := by
  rw [wordImage_prod_eq, natCard_set_prod]

/-- The image ratio $\mu(f, A) = |f(A)| / |A| \in \mathbb{R}$ of a free-algebra word
`f : FreeAlgebra R α` on an associative `R`-algebra `A`. -/
noncomputable def imageRatio {R α : Type*} [CommSemiring R] (f : FreeAlgebra R α) (A : Type*)
    [Semiring A] [Algebra R A] : ℝ :=
  (Nat.card (wordImage f A) : ℝ) / (Nat.card A : ℝ)

/-- Definitional unfolding of `FreeAlgebra.imageRatio`. -/
theorem imageRatio_def {R α : Type*} [CommSemiring R] (f : FreeAlgebra R α) (A : Type*)
    [Semiring A] [Algebra R A] :
    imageRatio f A = (Nat.card (wordImage f A) : ℝ) / (Nat.card A : ℝ) := rfl

/-- Isomorphic `R`-algebras have identical free-algebra image ratios. -/
theorem imageRatio_congr {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (f : FreeAlgebra R α) (e : A ≃ₐ[R] B) : imageRatio f A = imageRatio f B := by
  rw [imageRatio_def, imageRatio_def, natCard_wordImage_congr f e, Nat.card_congr e.toEquiv]

/-- On any trivial (`Subsingleton`) `R`-algebra `A`, every free-algebra word `f` has image ratio
`1`. -/
theorem imageRatio_of_subsingleton {R α A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Subsingleton A] (f : FreeAlgebra R α) : imageRatio f A = 1 :=
  setRatio_of_subsingleton (wordImage_nonempty f)

/-- On any finite `R`-algebra `A`, the image ratio of `f` is at least `1 / |A|`. -/
theorem one_div_natCard_le_imageRatio {R α A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (f : FreeAlgebra R α) :
    (1 : ℝ) / (Nat.card A : ℝ) ≤ imageRatio f A :=
  one_div_natCard_le_setRatio (wordImage_nonempty f)

/-- On any finite `R`-algebra `A`, the image ratio of `f` is at most `1`. -/
theorem imageRatio_le_one {R α A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (f : FreeAlgebra R α) : imageRatio f A ≤ 1 :=
  setRatio_le_one (wordImage f A)

/-- On any finite `R`-algebra `A`, the image ratio of `f` is strictly positive. -/
theorem imageRatio_pos {R α A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (f : FreeAlgebra R α) : 0 < imageRatio f A :=
  setRatio_pos (wordImage_nonempty f)

/-- On any finite `R`-algebra `A`, the image ratio of `f` lies in `[0, 1]`. -/
theorem imageRatio_mem_Icc {R α A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Finite A] (f : FreeAlgebra R α) :
    imageRatio f A ∈ Set.Icc 0 1 := ⟨(imageRatio_pos f).le, imageRatio_le_one f⟩

/-- Multiplicativity of free-algebra image ratios under binary direct products of `R`-algebras. -/
theorem imageRatio_prod {R α A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (f : FreeAlgebra R α) : imageRatio f (A × B) = imageRatio f A * imageRatio f B := by
  rw [imageRatio_def, imageRatio_def, imageRatio_def, wordImage_prod_eq]
  exact setRatio_prod (wordImage f A) (wordImage f B)

/-- Multiplicativity of free-algebra image ratios under finite indexed direct products of
`R`-algebras. -/
theorem imageRatio_pi {R α ι : Type*} [CommSemiring R] [Fintype ι] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : FreeAlgebra R α) :
    imageRatio f (∀ i, A i) = ∏ i, imageRatio f (A i) := by
  simp only [imageRatio_def]; rw [wordImage_pi_eq]
  exact setRatio_univPi fun i ↦ wordImage f (A i)

/-- The set $\mathrm{R}(f) \subseteq \mathbb{R}$ of image ratios of `f : FreeAlgebra R α` over
finite associative `R`-algebras. -/
def imageRatioSet {R : Type u} {α : Type*} [CommSemiring R] (f : FreeAlgebra R α) : Set ℝ :=
  { r : ℝ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A), imageRatio f A = r }

/-- Definitional unfolding of `FreeAlgebra.imageRatioSet`. -/
theorem imageRatioSet_def {R : Type u} {α : Type*} [CommSemiring R] (f : FreeAlgebra R α) :
    imageRatioSet f =
      { r : ℝ | ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A),
        imageRatio f A = r } := rfl

/-- Membership characterization for `FreeAlgebra.imageRatioSet`. -/
@[simp, grind =]
theorem mem_imageRatioSet_iff {R : Type u} {α : Type*} [CommSemiring R]
    {f : FreeAlgebra R α} {r : ℝ} :
    r ∈ imageRatioSet f ↔
      ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (_ : Finite A), imageRatio f A = r := Iff.rfl

/-- For any finite associative `R`-algebra `A` in any universe, `f.imageRatio A` belongs to
`f.imageRatioSet`. -/
theorem imageRatio_mem_imageRatioSet {R : Type u} {α A : Type*} [CommSemiring R]
    [Ring A] [Algebra R A] [Finite A] (f : FreeAlgebra R α) :
    imageRatio f A ∈ imageRatioSet f := by
  let e : ULift.{u} (Fin (Nat.card A)) ≃ A := Equiv.ulift.trans (Finite.equivFin A).symm
  let instRing : Ring (ULift.{u} (Fin (Nat.card A))) := e.ring
  let instAlg : Algebra R (ULift.{u} (Fin (Nat.card A))) := e.algebra R
  exact ⟨ULift.{u} (Fin (Nat.card A)), instRing, instAlg, inferInstance,
    imageRatio_congr f (e.algEquiv R)⟩

/-- `1` belongs to `f.imageRatioSet` for every free-algebra word `f`, witnessed by `PUnit`. -/
theorem one_mem_imageRatioSet {R : Type u} {α : Type*} [CommSemiring R] (f : FreeAlgebra R α) :
    (1 : ℝ) ∈ imageRatioSet f :=
  imageRatio_of_subsingleton f (A := PUnit.{u + 1}) ▸
    imageRatio_mem_imageRatioSet f (A := PUnit.{u + 1})

/-- Every free-algebra image-ratio set `f.imageRatioSet` is contained in `[0, 1]`. -/
theorem imageRatioSet_subset_Icc {R : Type u} {α : Type*} [CommSemiring R] (f : FreeAlgebra R α) :
    imageRatioSet f ⊆ Set.Icc 0 1 := by
  rintro r ⟨A, _, _, _, rfl⟩
  exact imageRatio_mem_Icc f

/-- `f.imageRatioSet` is closed under multiplication, witnessed by binary direct products of finite
`R`-algebras. -/
theorem mul_mem_imageRatioSet {R : Type u} {α : Type*} [CommSemiring R]
    {f : FreeAlgebra R α} {r s : ℝ}
    (hr : r ∈ imageRatioSet f) (hs : s ∈ imageRatioSet f) :
    r * s ∈ imageRatioSet f := by
  rcases hr with ⟨A, _, _, _, rfl⟩
  rcases hs with ⟨B, _, _, _, rfl⟩
  rw [← imageRatio_prod f]
  exact imageRatio_mem_imageRatioSet f

/-- `f.imageRatioSet` is closed under natural-number powers. -/
theorem pow_mem_imageRatioSet {R : Type u} {α : Type*} [CommSemiring R]
    {f : FreeAlgebra R α} {r : ℝ} (hr : r ∈ imageRatioSet f) :
    ∀ k : ℕ, r ^ k ∈ imageRatioSet f
  | 0 => pow_zero r ▸ one_mem_imageRatioSet f
  | k + 1 => pow_succ r k ▸ mul_mem_imageRatioSet (pow_mem_imageRatioSet hr k) hr

/-- For any generator `a : α`, the free-algebra power word `(FreeAlgebra.ι R a) ^ M` and the
univariate polynomial `Polynomial.X ^ M` induce identical image ratios on every associative
`R`-algebra `A`. -/
theorem imageRatio_ι_pow {R α : Type*} [CommSemiring R] (a : α) (M : ℕ)
    (A : Type*) [Semiring A] [Algebra R A] :
    imageRatio (FreeAlgebra.ι R a ^ M) A =
      Polynomial.imageRatio (Polynomial.X ^ M : Polynomial R) A := by
  rw [imageRatio_def, Polynomial.imageRatio_def, wordImage_ι_pow, Polynomial.wordImage_X_pow]

/-- For any generator `a : α`, `(FreeAlgebra.ι R a) ^ M` and `Polynomial.X ^ M` have identical
image-ratio sets over finite associative `R`-algebras. -/
theorem imageRatioSet_ι_pow {R : Type u} {α : Type*} [CommSemiring R]
    (a : α) (M : ℕ) :
    imageRatioSet (FreeAlgebra.ι R a ^ M) =
      Polynomial.imageRatioSet (Polynomial.X ^ M : Polynomial R) := by
  ext r
  simp [imageRatio_ι_pow]

end FreeAlgebra

/-! ### 4. Multiplicative Topological Density Criterion on `[0, 1]` -/

namespace Set

private lemma pow_succ_mem_of_mul_mem {S : Set ℝ}
    (hmul : ∀ {x y : ℝ}, x ∈ S → y ∈ S → x * y ∈ S) {x : ℝ} (hx : x ∈ S) :
    ∀ k : ℕ, x ^ (k + 1) ∈ S
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ _ (k + 1)]
    exact hmul (pow_succ_mem_of_mul_mem hmul hx k) hx

/-- If a subset `S ⊆ [0, 1]` is closed under multiplication and contains a sequence `u : ℕ → ℝ`
with `u n < 1` for all `n` converging to `1`, then `closure S = [0, 1]`. -/
theorem closure_eq_Icc_of_mul_mem_of_tendsto_one {S : Set ℝ}
    (hS : S ⊆ Set.Icc 0 1)
    (hmul : ∀ {x y : ℝ}, x ∈ S → y ∈ S → x * y ∈ S)
    {u : ℕ → ℝ} (hu_mem : ∀ n, u n ∈ S) (hu_lt : ∀ n, u n < 1)
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds 1)) :
    closure S = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr hS) fun c hc ↦ ?_
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · obtain ⟨n, hn_pos⟩ := (hu_lim.eventually (Ioi_mem_nhds zero_lt_one)).exists
    have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ u n ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hn_pos) (hu_lt n)).comp
        (Filter.tendsto_add_atTop_nat 1)
    exact mem_closure_of_tendsto hpow_lim
      (Filter.Eventually.of_forall (pow_succ_mem_of_mul_mem hmul (hu_mem n)))
  rcases eq_or_lt_of_le hc.2 with rfl | hc_lt
  · exact mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall hu_mem)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hmax : max (0 : ℝ) (1 - ε) < 1 := max_lt zero_lt_one (sub_lt_self 1 hε)
  obtain ⟨n, hn⟩ := (hu_lim.eventually (Ioi_mem_nhds hmax)).exists
  have hn_pos : 0 < u n := lt_of_le_of_lt (le_max_left 0 (1 - ε)) hn
  have hn_eps : 1 - u n < ε := by
    have hsub : 1 - ε < u n := lt_of_le_of_lt (le_max_right 0 (1 - ε)) hn
    linarith
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ u n ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hn_pos.le (hu_lt n)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := (hpow_lim.eventually (Iio_mem_nhds hc_pos)).exists
  classical
  have hex : ∃ k : ℕ, u n ^ (k + 1) ≤ c := ⟨K, le_of_lt hK⟩
  have hk_le : u n ^ (Nat.find hex + 1) ≤ c := Nat.find_spec hex
  refine ⟨u n ^ (Nat.find hex + 1), pow_succ_mem_of_mul_mem hmul (hu_mem n) (Nat.find hex), ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_le)]
  rcases hk_eq : Nat.find hex with _ | m
  · rw [Nat.zero_add, pow_one]
    linarith
  · have hm_lt : m < Nat.find hex := by omega
    have hm_gt : c < u n ^ (m + 1) := lt_of_not_ge (Nat.find_min hex hm_lt)
    have hm_le_one : u n ^ (m + 1) ≤ 1 := pow_le_one₀ hn_pos.le (hu_lt n).le
    have hun_lt : u n < 1 := hu_lt n
    calc c - u n ^ (m + 1 + 1)
      _ = c - u n ^ (m + 1) * u n := by rw [pow_succ]
      _ < u n ^ (m + 1) - u n ^ (m + 1) * u n := by linarith
      _ = u n ^ (m + 1) * (1 - u n) := by ring
      _ ≤ 1 * (1 - u n) :=
        mul_le_mul_of_nonneg_right hm_le_one (sub_nonneg.mpr hun_lt.le)
      _ = 1 - u n := one_mul _
      _ < ε := hn_eps

end Set

end Papers.arxiv_2405_17026

end
