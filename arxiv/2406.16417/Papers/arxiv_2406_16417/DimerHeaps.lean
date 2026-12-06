module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Connected.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Lattice Animals, Heaps of Dimers, and Viennot's Bijection

Formalizes square lattice animals, directed animals, heaps of dimers, strict pyramids and
half-pyramids, and Viennot's bijection under standard Lean axioms (`arXiv:2406.16417v2`,
Definitions 1–3, 9, and Remark 10).
-/

public section

namespace Papers.arxiv_2406_16417

open Combinatorics.Grid

section Animals
variable {A A₁ A₂ A₃ D : Finset (ℤ × ℤ)}

/-- A square lattice animal on $\mathbb{Z}^2$ coincides with `Combinatorics.Grid.IsPolyomino`. -/
def IsLatticeAnimal (A : Finset (ℤ × ℤ)) : Prop := IsPolyomino A
theorem isLatticeAnimal_def : IsLatticeAnimal = IsPolyomino := by rfl
@[simp, grind =] theorem isLatticeAnimal_iff : IsLatticeAnimal A ↔ IsPolyomino A := by rfl
theorem IsLatticeAnimal.nonempty (hA : IsLatticeAnimal A) : A.Nonempty := hA.1

/-- Translate a finite lattice configuration $A \subseteq \mathbb{Z}^2$ by $t$. -/
def translateAnimal (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A.map (gridTranslateIso t).toEquiv.toEmbedding
theorem translateAnimal_def (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    translateAnimal t A = A.map (gridTranslateIso t).toEquiv.toEmbedding := by rfl
@[simp, grind =] theorem mem_translateAnimal {t v : ℤ × ℤ} :
    v ∈ translateAnimal t A ↔ v - t ∈ A := by
  rw [translateAnimal_def, Finset.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by simpa [gridTranslateIso_apply] using hu,
    fun hv ↦ ⟨v - t, hv, by simp [gridTranslateIso_apply]⟩⟩
@[simp, grind =] theorem card_translateAnimal (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    (translateAnimal t A).card = A.card := by rw [translateAnimal_def, Finset.card_map]
@[simp, grind =] theorem translateAnimal_empty (t : ℤ × ℤ) : translateAnimal t ∅ = ∅ := by
  rw [translateAnimal_def, Finset.map_empty]
@[simp, grind =] theorem translateAnimal_nonempty {t : ℤ × ℤ} :
    (translateAnimal t A).Nonempty ↔ A.Nonempty := by
  rw [translateAnimal_def, Finset.map_nonempty]
theorem isPolyomino_translateAnimal_iff (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    IsPolyomino (translateAnimal t A) ↔ IsPolyomino A := by
  rw [translateAnimal_def]; exact isPolyomino_map_iff (gridTranslateIso t) A
theorem isLatticeAnimal_translateAnimal_iff (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    IsLatticeAnimal (translateAnimal t A) ↔ IsLatticeAnimal A :=
  isPolyomino_translateAnimal_iff t A
theorem isNOmino_translateAnimal_iff (t : ℤ × ℤ) (n : ℕ) (A : Finset (ℤ × ℤ)) :
    IsNOmino n (translateAnimal t A) ↔ IsNOmino n A := by
  rw [translateAnimal_def]; exact isNOmino_map_iff (gridTranslateIso t) n A
@[simp, grind =] theorem translateAnimal_zero (A : Finset (ℤ × ℤ)) :
    translateAnimal 0 A = A := by ext v; simp
@[simp, grind =] theorem translateAnimal_translateAnimal (t₁ t₂ : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    translateAnimal t₂ (translateAnimal t₁ A) = translateAnimal (t₁ + t₂) A := by
  ext v; simp [sub_sub, add_comm]
theorem translateAnimal_add (t₁ t₂ : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    translateAnimal (t₁ + t₂) A = translateAnimal t₂ (translateAnimal t₁ A) :=
  (translateAnimal_translateAnimal t₁ t₂ A).symm

/-- Two lattice configurations are translation-equivalent if one is a translate of the other. -/
def AnimalTranslateEquiv (A₁ A₂ : Finset (ℤ × ℤ)) : Prop := ∃ t : ℤ × ℤ, A₂ = translateAnimal t A₁
theorem animalTranslateEquiv_def (A₁ A₂ : Finset (ℤ × ℤ)) :
    AnimalTranslateEquiv A₁ A₂ = ∃ t : ℤ × ℤ, A₂ = translateAnimal t A₁ := by rfl
@[simp, grind =] theorem animalTranslateEquiv_iff :
    AnimalTranslateEquiv A₁ A₂ ↔ ∃ t : ℤ × ℤ, A₂ = translateAnimal t A₁ := by rfl
theorem AnimalTranslateEquiv.refl (A : Finset (ℤ × ℤ)) : AnimalTranslateEquiv A A :=
  ⟨0, (translateAnimal_zero A).symm⟩
theorem AnimalTranslateEquiv.symm (h : AnimalTranslateEquiv A₁ A₂) :
    AnimalTranslateEquiv A₂ A₁ := by rcases h with ⟨t, rfl⟩; exact ⟨-t, by simp⟩
theorem AnimalTranslateEquiv.trans (h₁₂ : AnimalTranslateEquiv A₁ A₂)
    (h₂₃ : AnimalTranslateEquiv A₂ A₃) : AnimalTranslateEquiv A₁ A₃ := by
  rcases h₁₂ with ⟨t₁, rfl⟩; rcases h₂₃ with ⟨t₂, rfl⟩
  exact ⟨t₁ + t₂, translateAnimal_translateAnimal t₁ t₂ A₁⟩

/-- Setoid of translation equivalence on $n$-cell square lattice animals. -/
abbrev animalTranslateSetoid (n : ℕ) : Setoid { A : Finset (ℤ × ℤ) // IsNOmino n A } :=
  ⟨fun x y ↦ AnimalTranslateEquiv x.1 y.1,
    ⟨fun x ↦ .refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩

/-- Fixed square lattice animal of area $n$, defined as an $n$-omino modulo translations. -/
abbrev FixedLatticeAnimal (n : ℕ) : Type := Quotient (animalTranslateSetoid n)

/-- Canonical bounding-box normalization shifting minimum $x$- and $y$-coordinates to $(0, 0)$. -/
def normalizeAnimal (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  if h : A.Nonempty then translateAnimal
    (-(A.image Prod.fst).min' (h.image Prod.fst), -(A.image Prod.snd).min' (h.image Prod.snd)) A
  else ∅
theorem normalizeAnimal_def (A : Finset (ℤ × ℤ)) :
    normalizeAnimal A = if h : A.Nonempty then translateAnimal
      (-(A.image Prod.fst).min' (h.image Prod.fst),
        -(A.image Prod.snd).min' (h.image Prod.snd)) A else ∅ := by rfl
@[simp, grind =] theorem normalizeAnimal_empty : normalizeAnimal ∅ = ∅ := by
  simp [normalizeAnimal_def]

private theorem min'_image_translate (f : ℤ × ℤ → ℤ) (hf : ∀ u t, f (u + t) = f u + f t)
    (t : ℤ × ℤ) (hA : A.Nonempty) :
    ((translateAnimal t A).image f).min' ((translateAnimal_nonempty.mpr hA).image f) =
      (A.image f).min' (hA.image f) + f t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, huf⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image f) _)
    have hmem : u + t ∈ translateAnimal t A := mem_translateAnimal.mpr (by simpa using hu)
    simpa [hf, huf] using Finset.min'_le _ _ (Finset.mem_image_of_mem f hmem)
  · obtain ⟨v, hv, hvf⟩ := Finset.mem_image.mp (Finset.min'_mem ((translateAnimal t A).image f) _)
    have := Finset.min'_le _ _ (Finset.mem_image_of_mem f (mem_translateAnimal.mp hv))
    have := hf (v - t) t; simp only [sub_add_cancel] at this; omega

theorem animalTranslateEquiv_normalizeAnimal (hA : A.Nonempty) :
    AnimalTranslateEquiv A (normalizeAnimal A) := by
  rw [normalizeAnimal_def]; simp only [hA, ↓reduceDIte, animalTranslateEquiv_iff]; exact ⟨_, rfl⟩
@[simp] theorem normalizeAnimal_translateAnimal (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    normalizeAnimal (translateAnimal t A) = normalizeAnimal A := by
  by_cases hA : A.Nonempty
  · have htA : (translateAnimal t A).Nonempty := translateAnimal_nonempty.mpr hA
    rw [normalizeAnimal_def, normalizeAnimal_def]; simp only [htA, hA, ↓reduceDIte]
    rw [min'_image_translate Prod.fst (fun _ _ ↦ rfl) t hA,
      min'_image_translate Prod.snd (fun _ _ ↦ rfl) t hA, translateAnimal_translateAnimal]
    congr 1; ext <;> (dsimp; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, translateAnimal_empty]
@[simp] theorem normalizeAnimal_idem (A : Finset (ℤ × ℤ)) :
    normalizeAnimal (normalizeAnimal A) = normalizeAnimal A := by
  by_cases hA : A.Nonempty
  · obtain ⟨t, ht⟩ := animalTranslateEquiv_iff.mp (animalTranslateEquiv_normalizeAnimal hA)
    rw [ht, normalizeAnimal_translateAnimal, ← ht]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, normalizeAnimal_empty, normalizeAnimal_empty]
theorem animalTranslateEquiv_iff_normalizeAnimal_eq (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    AnimalTranslateEquiv A₁ A₂ ↔ normalizeAnimal A₁ = normalizeAnimal A₂ :=
  ⟨fun h ↦ by rcases animalTranslateEquiv_iff.mp h with ⟨t, rfl⟩; simp, fun heq ↦ by
    have e₁ := animalTranslateEquiv_normalizeAnimal h₁; rw [heq] at e₁
    exact e₁.trans (animalTranslateEquiv_normalizeAnimal h₂).symm⟩

private theorem walk_dist_le_length {P : Finset (ℤ × ℤ)} {u v : P} :
    ∀ p : (polyominoGraph P).Walk u v, (u.1.1 - v.1.1).natAbs + (u.1.2 - v.1.2).natAbs ≤ p.length
  | .nil => by simp
  | .cons hadj p => by
    rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj; have := walk_dist_le_length p
    simp only [SimpleGraph.Walk.length_cons]; omega

private theorem nomino_dist_lt {n : ℕ} (hA : IsNOmino n A) {u v : ℤ × ℤ} (hu : u ∈ A)
    (hv : v ∈ A) : (u.1 - v.1).natAbs + (u.2 - v.2).natAbs < n := by
  obtain ⟨p, hp⟩ := (hA.isPolyomino.connected ⟨u, hu⟩ ⟨v, hv⟩).exists_isPath
  have hdist := walk_dist_le_length p; dsimp only at hdist
  have hlen : p.length + 1 ≤ n := by
    rw [← hA.card_eq]; simpa [SimpleGraph.Walk.length_support, Fintype.card_coe] using
      hp.support_nodup.length_le_card
  omega

theorem normalizeAnimal_subset_box {n : ℕ} (hA : IsNOmino n A) :
    normalizeAnimal A ⊆ Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ) := fun v hv ↦ by
  have hne : A.Nonempty := hA.isPolyomino.nonempty
  rw [normalizeAnimal_def] at hv; simp only [hne, ↓reduceDIte, mem_translateAnimal] at hv
  obtain ⟨u₀, hu₀, _⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image Prod.fst) _)
  obtain ⟨w₀, hw₀, _⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image Prod.snd) _)
  have hx0 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hv)
  have hy0 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hv)
  have hltX := nomino_dist_lt hA hv hu₀; have hltY := nomino_dist_lt hA hv hw₀
  simp only [Prod.fst_sub, Prod.snd_sub, Finset.mem_product, Finset.mem_Ico] at *; omega

instance instDecidableEqFixedLatticeAnimal (n : ℕ) : DecidableEq (FixedLatticeAnimal n) :=
  fun q₁ q₂ ↦ Quotient.recOnSubsingleton₂ q₁ q₂ fun x y ↦
    decidable_of_iff (normalizeAnimal x.1 = normalizeAnimal y.1)
      (Quotient.eq.trans (animalTranslateEquiv_iff_normalizeAnimal_eq
        x.2.isPolyomino.nonempty y.2.isPolyomino.nonempty)).symm

noncomputable instance instFintypeFixedLatticeAnimal (n : ℕ) : Fintype (FixedLatticeAnimal n) :=
  Fintype.ofInjective
    (Quotient.lift (fun x ↦ (⟨normalizeAnimal x.1,
        Finset.mem_powerset.mpr (normalizeAnimal_subset_box x.2)⟩ :
          { B // B ∈ (Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).powerset }))
      fun x y hxy ↦ Subtype.ext ((animalTranslateEquiv_iff_normalizeAnimal_eq
        x.2.isPolyomino.nonempty y.2.isPolyomino.nonempty).mp hxy))
    fun q₁ q₂ hq ↦ Quotient.ind₂ (fun x y hq ↦ Quotient.sound
      ((animalTranslateEquiv_iff_normalizeAnimal_eq x.2.isPolyomino.nonempty
        y.2.isPolyomino.nonempty).mpr (congrArg Subtype.val hq))) q₁ q₂ hq

/-- Directed reachability in $D \subseteq \mathbb{Z}^2$ via north and east steps inside $D$. -/
inductive ReachableNE (D : Finset (ℤ × ℤ)) (u : ℤ × ℤ) : ℤ × ℤ → Prop
  | refl (hu : u ∈ D) : ReachableNE D u u
  | north {w : ℤ × ℤ} (h : ReachableNE D u w) (hw : (w.1, w.2 + 1) ∈ D) :
      ReachableNE D u (w.1, w.2 + 1)
  | east {w : ℤ × ℤ} (h : ReachableNE D u w) (hw : (w.1 + 1, w.2) ∈ D) :
      ReachableNE D u (w.1 + 1, w.2)

theorem ReachableNE.mem_left {u v : ℤ × ℤ} (h : ReachableNE D u v) : u ∈ D := by
  induction h <;> assumption
theorem ReachableNE.mem_right {u v : ℤ × ℤ} (h : ReachableNE D u v) : v ∈ D := by
  cases h <;> assumption
theorem ReachableNE.trans {u v w : ℤ × ℤ} (h₁ : ReachableNE D u v) (h₂ : ReachableNE D v w) :
    ReachableNE D u w := by
  induction h₂ with
  | refl => exact h₁ | north _ hw ih => exact .north ih hw | east _ hw ih => exact .east ih hw
theorem ReachableNE.le {u v : ℤ × ℤ} (h : ReachableNE D u v) : u.1 ≤ v.1 ∧ u.2 ≤ v.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩ | north _ _ ih => exact ⟨ih.1, by omega⟩
  | east _ _ ih => exact ⟨by omega, ih.2⟩
theorem ReachableNE.translateAnimal {u v : ℤ × ℤ} (t : ℤ × ℤ) (h : ReachableNE D u v) :
    ReachableNE (Papers.arxiv_2406_16417.translateAnimal t D) (u + t) (v + t) := by
  induction h with
  | refl hu => exact .refl (mem_translateAnimal.mpr (by simpa using hu))
  | @north w _ hw ih =>
    convert ReachableNE.north ih (mem_translateAnimal.mpr (by convert hw using 1; ext <;>
      (dsimp; omega))) using 1; exact Prod.ext rfl (by dsimp; omega)
  | @east w _ hw ih =>
    convert ReachableNE.east ih (mem_translateAnimal.mpr (by convert hw using 1; ext <;>
      (dsimp; omega))) using 1; exact Prod.ext (by dsimp; omega) rfl
@[simp] theorem reachableNE_translateAnimal_iff {t u v : ℤ × ℤ} :
    ReachableNE (translateAnimal t D) (u + t) (v + t) ↔ ReachableNE D u v :=
  ⟨fun h ↦ by simpa using h.translateAnimal (-t), fun h ↦ h.translateAnimal t⟩

/-- Step-bounded Boolean decision procedure for `ReachableNE`. -/
def reachableNEBool (D : Finset (ℤ × ℤ)) (u : ℤ × ℤ) : ℕ → ℤ × ℤ → Bool
  | 0, v => decide (u = v ∧ u ∈ D)
  | k + 1, v => decide (v ∈ D) &&
      (reachableNEBool D u k (v.1, v.2 - 1) || reachableNEBool D u k (v.1 - 1, v.2))
@[simp] theorem reachableNEBool_zero (D : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    reachableNEBool D u 0 v = decide (u = v ∧ u ∈ D) := by rfl
@[simp] theorem reachableNEBool_succ (D : Finset (ℤ × ℤ)) (u : ℤ × ℤ) (k : ℕ) (v : ℤ × ℤ) :
    reachableNEBool D u (k + 1) v = (decide (v ∈ D) &&
      (reachableNEBool D u k (v.1, v.2 - 1) || reachableNEBool D u k (v.1 - 1, v.2))) := by rfl
theorem reachableNE_iff_bool {u v : ℤ × ℤ} :
    ReachableNE D u v ↔ u.1 ≤ v.1 ∧ u.2 ≤ v.2 ∧
      reachableNEBool D u ((v.1 - u.1).toNat + (v.2 - u.2).toNat) v = true := by
  have ofBool : ∀ {k : ℕ} {w : ℤ × ℤ}, reachableNEBool D u k w = true → ReachableNE D u w := by
    intro k; induction k with
    | zero =>
      intro w h; simp only [reachableNEBool_zero, decide_eq_true_eq] at h; exact h.1 ▸ .refl h.2
    | succ k ih =>
      intro w h; simp only [reachableNEBool_succ, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at h; rcases h with ⟨hw, h1 | h2⟩
      · have hw' : ((w.1, w.2 - 1).1, (w.1, w.2 - 1).2 + 1) = w := by ext <;> simp
        exact hw' ▸ .north (ih h1) (hw'.symm ▸ hw)
      · have hw' : ((w.1 - 1, w.2).1 + 1, (w.1 - 1, w.2).2) = w := by ext <;> simp
        exact hw' ▸ .east (ih h2) (hw'.symm ▸ hw)
  refine ⟨fun h ↦ ⟨h.le.1, h.le.2, ?_⟩, fun ⟨_, _, hb⟩ ↦ ofBool hb⟩
  induction h with
  | refl hu => simp [hu]
  | @north w hprev hw ih =>
    have := hprev.le; rw [show (w.1 - u.1).toNat + (w.2 + 1 - u.2).toNat =
      ((w.1 - u.1).toNat + (w.2 - u.2).toNat) + 1 by omega]; simp [hw, ih]
  | @east w hprev hw ih =>
    have := hprev.le; rw [show (w.1 + 1 - u.1).toNat + (w.2 - u.2).toNat =
      ((w.1 - u.1).toNat + (w.2 - u.2).toNat) + 1 by omega]; simp [hw, ih]

instance instDecidableReachableNE (D : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    Decidable (ReachableNE D u v) := decidable_of_iff _ reachableNE_iff_bool.symm

private theorem exists_diag_of_reachableNE {u v : ℤ × ℤ} (h : ReachableNE D u v) :
    ∀ d : ℤ, u.1 + u.2 ≤ d → d ≤ v.1 + v.2 → ∃ w ∈ D, w.1 + w.2 = d := by
  induction h with
  | refl hu => intro d _ _; exact ⟨u, hu, by omega⟩
  | @north w _ hw ih =>
    intro d h1 h2; by_cases hd : d = w.1 + (w.2 + 1)
    · exact ⟨(w.1, w.2 + 1), hw, hd.symm⟩
    · exact ih d h1 (by omega)
  | @east w _ hw ih =>
    intro d h1 h2; by_cases hd : d = (w.1 + 1) + w.2
    · exact ⟨(w.1 + 1, w.2), hw, hd.symm⟩
    · exact ih d h1 (by omega)

theorem ReachableNE.coord_sum_sub_lt_card {u v : ℤ × ℤ} (h : ReachableNE D u v) :
    (v.1 + v.2) - (u.1 + u.2) < D.card := by
  have := h.le
  have hsub : Finset.Icc (u.1 + u.2) (v.1 + v.2) ⊆ D.image (fun w ↦ w.1 + w.2) := fun d hd ↦ by
    obtain ⟨w, hw, rfl⟩ := exists_diag_of_reachableNE h d (Finset.mem_Icc.mp hd).1
      (Finset.mem_Icc.mp hd).2; exact Finset.mem_image_of_mem _ hw
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Icc] at hcard; omega

/-- Directed animal on $\mathbb{Z}^2$ rooted at source $s$. -/
def IsDirectedAnimalFrom (s : ℤ × ℤ) (D : Finset (ℤ × ℤ)) : Prop :=
  IsLatticeAnimal D ∧ s ∈ D ∧ ∀ v ∈ D, ReachableNE D s v
theorem isDirectedAnimalFrom_def (s : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    IsDirectedAnimalFrom s D = (IsLatticeAnimal D ∧ s ∈ D ∧ ∀ v ∈ D, ReachableNE D s v) := by rfl
@[simp, grind =] theorem isDirectedAnimalFrom_iff {s : ℤ × ℤ} :
    IsDirectedAnimalFrom s D ↔ IsLatticeAnimal D ∧ s ∈ D ∧ ∀ v ∈ D, ReachableNE D s v := by rfl

private theorem polyominoGraph_reachable_of_reachableNE {s v : ℤ × ℤ} (h : ReachableNE D s v) :
    (polyominoGraph D).Reachable ⟨s, h.mem_left⟩ ⟨v, h.mem_right⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | north _ _ ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega
  | east _ _ ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega

theorem isDirectedAnimalFrom_of_reachable {s : ℤ × ℤ} (hs : s ∈ D)
    (h : ∀ v ∈ D, ReachableNE D s v) : IsDirectedAnimalFrom s D := by
  rw [isDirectedAnimalFrom_iff, isLatticeAnimal_iff, isPolyomino_iff,
    SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨⟨s, hs⟩, ⟨⟨s, hs⟩, fun ⟨v, hv⟩ ↦ polyominoGraph_reachable_of_reachableNE (h v hv)⟩⟩,
    hs, h⟩
theorem isDirectedAnimalFrom_iff_reachable {s : ℤ × ℤ} :
    IsDirectedAnimalFrom s D ↔ s ∈ D ∧ ∀ v ∈ D, ReachableNE D s v :=
  ⟨fun h ↦ ⟨(isDirectedAnimalFrom_iff.mp h).2.1, (isDirectedAnimalFrom_iff.mp h).2.2⟩,
    fun ⟨hs, h⟩ ↦ isDirectedAnimalFrom_of_reachable hs h⟩
instance instDecidableIsDirectedAnimalFrom (s : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    Decidable (IsDirectedAnimalFrom s D) :=
  decidable_of_iff (s ∈ D ∧ ∀ v ∈ D, ReachableNE D s v) isDirectedAnimalFrom_iff_reachable.symm
theorem IsDirectedAnimalFrom.source_unique {s₁ s₂ : ℤ × ℤ} (h₁ : IsDirectedAnimalFrom s₁ D)
    (h₂ : IsDirectedAnimalFrom s₂ D) : s₁ = s₂ := by
  rw [isDirectedAnimalFrom_iff] at h₁ h₂
  have := (h₁.2.2 s₂ h₂.2.1).le; have := (h₂.2.2 s₁ h₁.2.1).le; ext <;> omega
theorem isDirectedAnimalFrom_translateAnimal_iff (t s : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    IsDirectedAnimalFrom (s + t) (translateAnimal t D) ↔ IsDirectedAnimalFrom s D := by
  rw [isDirectedAnimalFrom_iff_reachable, isDirectedAnimalFrom_iff_reachable]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨by simpa using hs, fun v hv ↦ reachableNE_translateAnimal_iff.mp
    (h (v + t) (by simpa using hv))⟩, fun ⟨hs, h⟩ ↦ ⟨by simpa using hs, fun v hv ↦ ?_⟩⟩
  simpa using (h (v - t) (mem_translateAnimal.mp hv)).translateAnimal t
theorem IsDirectedAnimalFrom.normalizeAnimal_eq {s : ℤ × ℤ} (hD : IsDirectedAnimalFrom s D) :
    normalizeAnimal D = translateAnimal (-s) D := by
  have hne : D.Nonempty := (isDirectedAnimalFrom_iff.mp hD).1.nonempty
  rw [isDirectedAnimalFrom_iff] at hD; rw [normalizeAnimal_def]; simp only [hne, ↓reduceDIte]
  have hX : (D.image Prod.fst).min' (hne.image Prod.fst) = s.1 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hD.2.1)) (by
      obtain ⟨v, hv, e⟩ := Finset.mem_image.mp (Finset.min'_mem (D.image Prod.fst) _)
      exact e ▸ (hD.2.2 v hv).le.1)
  have hY : (D.image Prod.snd).min' (hne.image Prod.snd) = s.2 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hD.2.1)) (by
      obtain ⟨v, hv, e⟩ := Finset.mem_image.mp (Finset.min'_mem (D.image Prod.snd) _)
      exact e ▸ (hD.2.2 v hv).le.2)
  rw [hX, hY]; rfl
end Animals

/-- Directed square lattice animal of size $n$ canonically rooted at $(0, 0)$. -/
abbrev RootedDirectedAnimal (n : ℕ) : Type :=
  { D : Finset (ℤ × ℤ) // IsDirectedAnimalFrom (0, 0) D ∧ D.card = n }
instance instIsEmptyRootedDirectedAnimalZero : IsEmpty (RootedDirectedAnimal 0) :=
  ⟨fun ⟨_, hD, _⟩ ↦ by
    have := Finset.card_pos.mpr (isDirectedAnimalFrom_iff.mp hD).1.nonempty; omega⟩
theorem RootedDirectedAnimal.subset_box {n : ℕ} (D : RootedDirectedAnimal n) :
    D.1 ⊆ Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ) := fun v hv ↦ by
  have hr := (isDirectedAnimalFrom_iff.mp D.2.1).2.2 v hv
  have := hr.le; have hsum := hr.coord_sum_sub_lt_card; rw [D.2.2] at hsum
  simp only [Finset.mem_product, Finset.mem_Ico]; omega
instance instFintypeRootedDirectedAnimal (n : ℕ) : Fintype (RootedDirectedAnimal n) :=
  Fintype.ofEquiv
    ((((Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)).powerset).filter fun D ↦
      IsDirectedAnimalFrom (0, 0) D ∧ D.card = n) : Finset (Finset (ℤ × ℤ)))
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun x ↦ ⟨x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (RootedDirectedAnimal.subset_box x), x.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unanchored directed animal predicate (existence of a source vertex). -/
def IsDirectedAnimal (D : Finset (ℤ × ℤ)) : Prop := ∃ s : ℤ × ℤ, IsDirectedAnimalFrom s D
theorem isDirectedAnimal_def (D : Finset (ℤ × ℤ)) :
    IsDirectedAnimal D = ∃ s : ℤ × ℤ, IsDirectedAnimalFrom s D := by rfl
@[simp, grind =] theorem isDirectedAnimal_iff {D : Finset (ℤ × ℤ)} :
    IsDirectedAnimal D ↔ ∃ s : ℤ × ℤ, IsDirectedAnimalFrom s D := by rfl

/-- Translation setoid on unanchored directed animals of size $n$. -/
abbrev directedAnimalSetoid (n : ℕ) :
    Setoid { D : Finset (ℤ × ℤ) // IsDirectedAnimal D ∧ D.card = n } :=
  ⟨fun x y ↦ AnimalTranslateEquiv x.1 y.1,
    ⟨fun x ↦ .refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩

/-- Translation-equivalence class of directed lattice animals of size $n$. -/
abbrev DirectedAnimalClass (n : ℕ) : Type := Quotient (directedAnimalSetoid n)

/-- Canonical equivalence between translation classes and origin-rooted directed animals. -/
def directedAnimalClassEquiv (n : ℕ) : DirectedAnimalClass n ≃ RootedDirectedAnimal n where
  toFun := Quotient.lift
    (fun x ↦ ⟨normalizeAnimal x.1, by
      obtain ⟨s, hs⟩ := isDirectedAnimal_iff.mp x.2.1; rw [hs.normalizeAnimal_eq]
      have h0 : s + -s = (0, 0) := add_neg_cancel s
      exact ⟨h0 ▸ (isDirectedAnimalFrom_translateAnimal_iff (-s) s x.1).mpr hs,
        (card_translateAnimal (-s) x.1).trans x.2.2⟩⟩)
    (fun x y hxy ↦ by
      obtain ⟨_, hs₁⟩ := isDirectedAnimal_iff.mp x.2.1
      obtain ⟨_, hs₂⟩ := isDirectedAnimal_iff.mp y.2.1
      exact Subtype.ext ((animalTranslateEquiv_iff_normalizeAnimal_eq
        (isDirectedAnimalFrom_iff.mp hs₁).1.nonempty
        (isDirectedAnimalFrom_iff.mp hs₂).1.nonempty).mp hxy))
  invFun D := ⟦⟨D.1, isDirectedAnimal_iff.mpr ⟨(0, 0), D.2.1⟩, D.2.2⟩⟧
  left_inv := by
    intro q; induction q using Quotient.ind with | _ x =>
    obtain ⟨_, hs⟩ := isDirectedAnimal_iff.mp x.2.1
    exact Quotient.sound
      (animalTranslateEquiv_normalizeAnimal (isDirectedAnimalFrom_iff.mp hs).1.nonempty).symm
  right_inv D := Subtype.ext (by
    rw [Quotient.lift_mk]; dsimp only
    rw [D.2.1.normalizeAnimal_eq]; exact translateAnimal_zero D.1)
@[simp] theorem directedAnimalClassEquiv_mk {n : ℕ}
    (x : { D : Finset (ℤ × ℤ) // IsDirectedAnimal D ∧ D.card = n }) :
    (directedAnimalClassEquiv n ⟦x⟧).1 = normalizeAnimal x.1 := by rfl
@[simp] theorem directedAnimalClassEquiv_symm_apply {n : ℕ} (D : RootedDirectedAnimal n) :
    (directedAnimalClassEquiv n).symm D =
      ⟦⟨D.1, isDirectedAnimal_iff.mpr ⟨(0, 0), D.2.1⟩, D.2.2⟩⟧ := by rfl

section Heaps
variable {H : Finset (ℤ × ℕ)}

/-- Resting height of a dimer dropped at column $x \in \mathbb{Z}$ onto $H$. -/
def dropHeight (H : Finset (ℤ × ℕ)) (x : ℤ) : ℕ :=
  (H.filter fun p ↦ (p.1 - x).natAbs ≤ 1).sup fun p ↦ p.2 + 1
theorem dropHeight_def (H : Finset (ℤ × ℕ)) (x : ℤ) :
    dropHeight H x = (H.filter fun p ↦ (p.1 - x).natAbs ≤ 1).sup fun p ↦ p.2 + 1 := by rfl
@[simp, grind =] theorem dropHeight_empty (x : ℤ) : dropHeight ∅ x = 0 := by simp [dropHeight_def]
theorem le_dropHeight_of_mem {p : ℤ × ℕ} {x : ℤ} (hp : p ∈ H) (hx : (p.1 - x).natAbs ≤ 1) :
    p.2 + 1 ≤ dropHeight H x := by
  rw [dropHeight_def]
  exact Finset.le_sup (f := fun q : ℤ × ℕ ↦ q.2 + 1) (Finset.mem_filter.mpr ⟨hp, hx⟩)
private theorem exists_mem_of_dropHeight_pos {x : ℤ} (h : 0 < dropHeight H x) :
    ∃ q ∈ H, q.2 + 1 = dropHeight H x ∧ (q.1 - x).natAbs ≤ 1 := by
  rw [dropHeight_def] at h ⊢; set S := H.filter fun p ↦ (p.1 - x).natAbs ≤ 1
  have hne : S.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at h; simp at h
  obtain ⟨q, hqS, hqsup⟩ := S.exists_mem_eq_sup hne (fun p : ℤ × ℕ ↦ p.2 + 1)
  exact ⟨q, (Finset.mem_filter.mp hqS).1, hqsup.symm, (Finset.mem_filter.mp hqS).2⟩
theorem notMem_dropHeight (H : Finset (ℤ × ℕ)) (x : ℤ) : (x, dropHeight H x) ∉ H := fun hmem ↦ by
  have := le_dropHeight_of_mem (x := x) hmem (by simp); omega

/-- Drop a single dimer at column $x$ onto $H$. -/
def dropOneDimer (H : Finset (ℤ × ℕ)) (x : ℤ) : Finset (ℤ × ℕ) := insert (x, dropHeight H x) H
theorem dropOneDimer_def (H : Finset (ℤ × ℕ)) (x : ℤ) :
    dropOneDimer H x = insert (x, dropHeight H x) H := by rfl
@[simp, grind =] theorem mem_dropOneDimer {x : ℤ} {p : ℤ × ℕ} :
    p ∈ dropOneDimer H x ↔ p = (x, dropHeight H x) ∨ p ∈ H := by
  rw [dropOneDimer_def, Finset.mem_insert]
@[simp, grind =] theorem dropOneDimer_empty (x : ℤ) : dropOneDimer ∅ x = {(x, 0)} := by
  simp [dropOneDimer_def]
@[simp, grind =] theorem dropOneDimer_card (H : Finset (ℤ × ℕ)) (x : ℤ) :
    (dropOneDimer H x).card = H.card + 1 := by
  rw [dropOneDimer_def, Finset.card_insert_of_notMem (notMem_dropHeight H x)]
theorem dropOneDimer_comm {x₁ x₂ : ℤ} (h : 2 ≤ (x₁ - x₂).natAbs) (H : Finset (ℤ × ℕ)) :
    dropOneDimer (dropOneDimer H x₁) x₂ = dropOneDimer (dropOneDimer H x₂) x₁ := by
  have h12 : dropHeight (dropOneDimer H x₁) x₂ = dropHeight H x₂ := by
    rw [dropHeight_def, dropOneDimer_def, Finset.filter_insert,
      ite_eq_right_iff.mpr fun h' ↦ by dsimp at h'; omega, ← dropHeight_def]
  have h21 : dropHeight (dropOneDimer H x₂) x₁ = dropHeight H x₁ := by
    rw [dropHeight_def, dropOneDimer_def, Finset.filter_insert,
      ite_eq_right_iff.mpr fun h' ↦ by dsimp at h'; omega, ← dropHeight_def]
  rw [dropOneDimer_def, h12, dropOneDimer_def, dropOneDimer_def, h21, dropOneDimer_def,
    Finset.insert_comm]

/-- Drop a sequence of dimers at columns `xs : List ℤ` sequentially onto the empty heap. -/
def dropDimers (xs : List ℤ) : Finset (ℤ × ℕ) := xs.foldl dropOneDimer ∅
theorem dropDimers_def (xs : List ℤ) : dropDimers xs = xs.foldl dropOneDimer ∅ := by rfl
@[simp, grind =] theorem dropDimers_nil : dropDimers [] = ∅ := by rfl
@[simp, grind =] theorem dropDimers_cons (x : ℤ) (xs : List ℤ) :
    dropDimers (x :: xs) = xs.foldl dropOneDimer {(x, 0)} := by
  simp [dropDimers_def, dropOneDimer_def]
@[simp, grind =] theorem dropDimers_append_singleton (xs : List ℤ) (x : ℤ) :
    dropDimers (xs ++ [x]) = dropOneDimer (dropDimers xs) x := by simp [dropDimers_def]
@[simp, grind =] theorem dropDimers_card (xs : List ℤ) : (dropDimers xs).card = xs.length := by
  induction xs using List.reverseRecOn with | nil => simp | append_singleton _ _ ih => simp [ih]

/-- Combinatorial characterization of a heap of dimers on $\mathbb{Z}$. -/
def IsDimerHeap (H : Finset (ℤ × ℕ)) : Prop :=
  (∀ p ∈ H, ∀ q ∈ H, p ≠ q → p.2 = q.2 → 2 ≤ (p.1 - q.1).natAbs) ∧
    (∀ p ∈ H, 0 < p.2 → ∃ q ∈ H, q.2 + 1 = p.2 ∧ (p.1 - q.1).natAbs ≤ 1)
theorem isDimerHeap_def (H : Finset (ℤ × ℕ)) :
    IsDimerHeap H = ((∀ p ∈ H, ∀ q ∈ H, p ≠ q → p.2 = q.2 → 2 ≤ (p.1 - q.1).natAbs) ∧
      (∀ p ∈ H, 0 < p.2 → ∃ q ∈ H, q.2 + 1 = p.2 ∧ (p.1 - q.1).natAbs ≤ 1)) := by rfl
@[simp, grind =] theorem isDimerHeap_iff :
    IsDimerHeap H ↔ (∀ p ∈ H, ∀ q ∈ H, p ≠ q → p.2 = q.2 → 2 ≤ (p.1 - q.1).natAbs) ∧
      (∀ p ∈ H, 0 < p.2 → ∃ q ∈ H, q.2 + 1 = p.2 ∧ (p.1 - q.1).natAbs ≤ 1) := by rfl
instance instDecidableIsDimerHeap (H : Finset (ℤ × ℕ)) : Decidable (IsDimerHeap H) :=
  decidable_of_iff _ isDimerHeap_iff.symm
theorem isDimerHeap_empty : IsDimerHeap ∅ := by simp
theorem IsDimerHeap.dropOneDimer (hH : IsDimerHeap H) (x : ℤ) :
    IsDimerHeap (Papers.arxiv_2406_16417.dropOneDimer H x) := by
  rw [isDimerHeap_iff] at hH ⊢; refine ⟨fun p hp q hq hpq hyeq ↦ ?_, fun p hp hy ↦ ?_⟩
  · rw [mem_dropOneDimer] at hp hq; rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact absurd rfl hpq
    · by_contra hlt; have := le_dropHeight_of_mem hq (x := x) (by omega); omega
    · by_contra hlt; have := le_dropHeight_of_mem hp (x := x) (by omega); omega
    · exact hH.1 p hp q hq hpq hyeq
  · rw [mem_dropOneDimer] at hp; rcases hp with rfl | hp
    · obtain ⟨q, hq, hqy, hqx⟩ := exists_mem_of_dropHeight_pos hy
      exact ⟨q, mem_dropOneDimer.mpr (Or.inr hq), hqy, by omega⟩
    · obtain ⟨q, hq, hqy, hqx⟩ := hH.2 p hp hy
      exact ⟨q, mem_dropOneDimer.mpr (Or.inr hq), hqy, hqx⟩
theorem isDimerHeap_dropDimers (xs : List ℤ) : IsDimerHeap (dropDimers xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact isDimerHeap_empty
  | append_singleton xs x ih => rw [dropDimers_append_singleton]; exact ih.dropOneDimer x

/-- Horizontal shift of a dimer heap by $c \in \mathbb{Z}$. -/
def translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) :=
  H.map ((Equiv.addRight c).prodCongr (Equiv.refl ℕ)).toEmbedding
theorem translateHeap_def (c : ℤ) (H : Finset (ℤ × ℕ)) :
    translateHeap c H = H.map ((Equiv.addRight c).prodCongr (Equiv.refl ℕ)).toEmbedding := by rfl
@[simp, grind =] theorem mem_translateHeap {c : ℤ} {p : ℤ × ℕ} :
    p ∈ translateHeap c H ↔ (p.1 - c, p.2) ∈ H := by
  rw [translateHeap_def, Finset.mem_map]
  exact ⟨fun ⟨⟨x, y⟩, hxy, h⟩ ↦ h ▸ by simpa using hxy, fun hp ↦ ⟨(p.1 - c, p.2), hp, by simp⟩⟩
@[simp, grind =] theorem card_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    (translateHeap c H).card = H.card := by rw [translateHeap_def, Finset.card_map]
@[simp, grind =] theorem translateHeap_empty (c : ℤ) : translateHeap c ∅ = ∅ := by
  simp [translateHeap_def]
@[simp, grind =] theorem translateHeap_zero (H : Finset (ℤ × ℕ)) : translateHeap 0 H = H := by
  ext ⟨x, y⟩; simp
@[simp, grind =] theorem translateHeap_translateHeap (c₁ c₂ : ℤ) (H : Finset (ℤ × ℕ)) :
    translateHeap c₂ (translateHeap c₁ H) = translateHeap (c₁ + c₂) H := by
  ext ⟨x, y⟩; simp [sub_sub, add_comm]
@[simp] theorem dropHeight_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) (x : ℤ) :
    dropHeight (translateHeap c H) (x + c) = dropHeight H x := by
  rw [dropHeight_def, dropHeight_def]
  refine le_antisymm (Finset.sup_le fun p hp ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · obtain ⟨hpH, hpx⟩ := Finset.mem_filter.mp hp
    exact Finset.le_sup (f := fun q : ℤ × ℕ ↦ q.2 + 1) (b := (p.1 - c, p.2))
      (Finset.mem_filter.mpr ⟨mem_translateHeap.mp hpH, by dsimp; omega⟩)
  · obtain ⟨hpH, hpx⟩ := Finset.mem_filter.mp hp
    exact Finset.le_sup (f := fun q : ℤ × ℕ ↦ q.2 + 1) (b := (p.1 + c, p.2))
      (Finset.mem_filter.mpr ⟨by simpa using hpH, by dsimp; omega⟩)
@[simp] theorem dropOneDimer_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) (x : ℤ) :
    dropOneDimer (translateHeap c H) (x + c) = translateHeap c (dropOneDimer H x) := by
  ext ⟨x', y'⟩; have hx : (x' = x + c) ↔ (x' - c = x) := by omega
  simp [hx]
theorem dropDimers_map_add (c : ℤ) (xs : List ℤ) :
    dropDimers (xs.map (· + c)) = translateHeap c (dropDimers xs) := by
  induction xs using List.reverseRecOn with | nil => simp | append_singleton _ _ ih => simp [ih]
theorem isDimerHeap_translateHoriz (c : ℤ) (hH : IsDimerHeap H) :
    IsDimerHeap (translateHeap c H) := by
  rw [isDimerHeap_iff] at hH ⊢; refine ⟨fun p hp q hq hpq hyeq ↦ ?_, fun p hp hy ↦ ?_⟩
  · have hne : (p.1 - c, p.2) ≠ (q.1 - c, q.2) := fun heq ↦ hpq (by
      ext <;> simp only [Prod.mk.injEq] at heq <;> omega)
    simpa [sub_sub_sub_cancel_right] using
      hH.1 _ (mem_translateHeap.mp hp) _ (mem_translateHeap.mp hq) hne hyeq
  · obtain ⟨q, hq, hqy, hqx⟩ := hH.2 (p.1 - c, p.2) (mem_translateHeap.mp hp) hy
    exact ⟨(q.1 + c, q.2), by simpa using hq, hqy, by dsimp; omega⟩

/-- Columns occupied at height $y$ in a heap $H$, sorted in increasing horizontal order. -/
def heapLayerCols (H : Finset (ℤ × ℕ)) (y : ℕ) : List ℤ :=
  ((H.filter fun p ↦ p.2 = y).image Prod.fst).sort (· ≤ ·)
theorem heapLayerCols_def (H : Finset (ℤ × ℕ)) (y : ℕ) :
    heapLayerCols H y = ((H.filter fun p ↦ p.2 = y).image Prod.fst).sort (· ≤ ·) := by rfl

/-- Canonical layer-by-layer column sequence of $H$ in nondecreasing order of height. -/
def heapSortedCols (H : Finset (ℤ × ℕ)) : List ℤ :=
  (List.range (H.sup fun p ↦ p.2 + 1)).flatMap (heapLayerCols H)
theorem heapSortedCols_def (H : Finset (ℤ × ℕ)) :
    heapSortedCols H = (List.range (H.sup fun p ↦ p.2 + 1)).flatMap (heapLayerCols H) := by rfl

theorem dropDimers_map_fst_of_pairwise {l : List (ℤ × ℕ)} (hH : IsDimerHeap H) (hnodup : l.Nodup)
    (hmem : ∀ p, p ∈ l ↔ p ∈ H) (hpair : l.Pairwise fun p q ↦ p.2 ≤ q.2) :
    dropDimers (l.map Prod.fst) = H := by
  induction l using List.reverseRecOn generalizing H with
  | nil => ext p; simp [← hmem p]
  | append_singleton l' p ih =>
    rw [isDimerHeap_iff] at hH; obtain ⟨hnodup', _, hdisj⟩ := List.nodup_append.mp hnodup
    obtain ⟨hpair', _, hmax⟩ := List.pairwise_append.mp hpair
    have hpH : p ∈ H := (hmem p).mp (by simp)
    have hnotMem : p ∉ l' := fun h ↦ hdisj p h p (List.mem_singleton_self p) rfl
    have hmem' : ∀ q, q ∈ l' ↔ q ∈ H.erase p := fun q ↦ by
      rw [Finset.mem_erase, ← hmem q, List.mem_append, List.mem_singleton]
      exact ⟨fun hq ↦ ⟨fun hqp ↦ hnotMem (hqp ▸ hq), Or.inl hq⟩,
        fun ⟨hqp, hq⟩ ↦ hq.resolve_right hqp⟩
    have hle_p : ∀ q ∈ H, q.2 ≤ p.2 := fun q hq ↦ by
      rcases List.mem_append.mp ((hmem q).mpr hq) with hql | hqp
      · exact hmax q hql p (List.mem_singleton_self p)
      · rw [List.mem_singleton.mp hqp]
    have hH' : IsDimerHeap (H.erase p) := by
      rw [isDimerHeap_iff]; refine ⟨fun a ha b hb hab hyeq ↦ hH.1 a (Finset.mem_of_mem_erase ha)
        b (Finset.mem_of_mem_erase hb) hab hyeq, fun a ha hay ↦ ?_⟩
      obtain ⟨q, hqH, hqy, hqx⟩ := hH.2 a (Finset.mem_of_mem_erase ha) hay
      have := hle_p a (Finset.mem_of_mem_erase ha)
      exact ⟨q, Finset.mem_erase.mpr ⟨fun hqp ↦ by subst hqp; omega, hqH⟩, hqy, hqx⟩
    have hdrop : dropHeight (H.erase p) p.1 = p.2 := le_antisymm
      (by
        rw [dropHeight_def]; refine Finset.sup_le fun q hq ↦ ?_
        obtain ⟨hqe, hqx⟩ := Finset.mem_filter.mp hq; obtain ⟨hqp, hqH⟩ := Finset.mem_erase.mp hqe
        have := hle_p q hqH; by_contra hgt; have := hH.1 q hqH p hpH hqp (by omega); omega)
      (by
        rcases Nat.eq_zero_or_pos p.2 with _ | hypos; · omega
        obtain ⟨q, hqH, hqy, hqx⟩ := hH.2 p hpH hypos
        have hqe : q ∈ H.erase p := Finset.mem_erase.mpr ⟨fun hqp ↦ by subst hqp; omega, hqH⟩
        have := le_dropHeight_of_mem hqe (x := p.1) (by omega); omega)
    rw [List.map_append, List.map_singleton, dropDimers_append_singleton,
      ih hH' hnodup' hmem' hpair', dropOneDimer_def, hdrop, Prod.mk.eta, Finset.insert_erase hpH]

theorem dropDimers_sorted_eq_self (hH : IsDimerHeap H) : dropDimers (heapSortedCols H) = H := by
  have hfst : (((List.range (H.sup fun p ↦ p.2 + 1)).flatMap fun y ↦
      (heapLayerCols H y).map fun x ↦ (x, y)).map Prod.fst) = heapSortedCols H := by
    rw [heapSortedCols_def, List.map_flatMap]; congr 1; ext y; simp [Function.comp_def]
  rw [← hfst]; refine dropDimers_map_fst_of_pairwise hH ?_ ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ ↦ ?_, List.nodup_range.pairwise_of_forall_ne fun y₁ _ y₂ _ hne p h1 h2 ↦ ?_⟩
    · rw [heapLayerCols_def]; exact (Finset.sort_nodup _ _).map fun x₁ x₂ h ↦ by injection h
    · rcases List.mem_map.mp h1 with ⟨_, _, e1⟩; rcases List.mem_map.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
  · intro ⟨x, y⟩; simp only [List.mem_flatMap, List.mem_range, List.mem_map, heapLayerCols_def,
      Finset.mem_sort, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, ⟨⟨_, _⟩, ⟨hxy, rfl⟩, rfl⟩, rfl, rfl⟩ ↦ hxy, fun hxy ↦
      ⟨y, Nat.lt_of_lt_of_le (Nat.lt_succ_self y)
        (Finset.le_sup (f := fun p : ℤ × ℕ ↦ p.2 + 1) hxy),
        x, ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩, rfl, rfl⟩⟩
  · rw [List.pairwise_flatMap]
    have hrng : (List.range (H.sup fun p ↦ p.2 + 1)).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [hij]
    refine ⟨fun y _ ↦ List.pairwise_map.mpr
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl), hrng.imp fun hlt a ha b hb ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    exact Nat.le_of_lt hlt

/-- Set of non-empty horizontal columns occupied by dimers in $H$. -/
def heapCols (H : Finset (ℤ × ℕ)) : Finset ℤ := H.image Prod.fst
theorem heapCols_def (H : Finset (ℤ × ℕ)) : heapCols H = H.image Prod.fst := by rfl
@[simp, grind =] theorem mem_heapCols {x : ℤ} : x ∈ heapCols H ↔ ∃ y : ℕ, (x, y) ∈ H := by
  rw [heapCols_def, Finset.mem_image]
  exact ⟨fun ⟨⟨_, y⟩, h, hx⟩ ↦ ⟨y, hx ▸ h⟩, fun ⟨y, h⟩ ↦ ⟨(x, y), h, rfl⟩⟩
@[simp, grind =] theorem heapCols_empty : heapCols ∅ = ∅ := by simp [heapCols_def]

/-- Width of a dimer heap: number of non-empty columns. -/
def heapWidth (H : Finset (ℤ × ℕ)) : ℕ := (heapCols H).card
theorem heapWidth_def (H : Finset (ℤ × ℕ)) : heapWidth H = (heapCols H).card := by rfl
@[simp, grind =] theorem heapWidth_empty : heapWidth ∅ = 0 := by simp [heapWidth_def]

/-- Minimal dimers of $H$: dimers resting on the horizontal axis at height $y = 0$. -/
def minimalDimers (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℕ) := H.filter fun p ↦ p.2 = 0
theorem minimalDimers_def (H : Finset (ℤ × ℕ)) :
    minimalDimers H = H.filter fun p ↦ p.2 = 0 := by rfl
@[simp, grind =] theorem mem_minimalDimers {p : ℤ × ℕ} :
    p ∈ minimalDimers H ↔ p ∈ H ∧ p.2 = 0 := by rw [minimalDimers_def, Finset.mem_filter]
@[simp, grind =] theorem minimalDimers_empty : minimalDimers ∅ = ∅ := by simp [minimalDimers_def]

/-- Horizontal columns of minimal dimers in $H$. -/
def minimalCols (H : Finset (ℤ × ℕ)) : Finset ℤ := (minimalDimers H).image Prod.fst
theorem minimalCols_def (H : Finset (ℤ × ℕ)) :
    minimalCols H = (minimalDimers H).image Prod.fst := by rfl
@[simp, grind =] theorem mem_minimalCols {x : ℤ} : x ∈ minimalCols H ↔ (x, 0) ∈ H := by
  rw [minimalCols_def, Finset.mem_image]
  exact ⟨fun ⟨⟨_, _⟩, h, hx⟩ ↦ hx ▸ (mem_minimalDimers.mp h).2 ▸ (mem_minimalDimers.mp h).1,
    fun h ↦ ⟨(x, 0), mem_minimalDimers.mpr ⟨h, rfl⟩, rfl⟩⟩
@[simp, grind =] theorem minimalCols_empty : minimalCols ∅ = ∅ := by simp [minimalCols_def]
theorem minimalCols_subset_heapCols (H : Finset (ℤ × ℕ)) : minimalCols H ⊆ heapCols H :=
  fun _ hx ↦ mem_heapCols.mpr ⟨0, mem_minimalCols.mp hx⟩
@[simp] theorem card_minimalCols (H : Finset (ℤ × ℕ)) :
    (minimalCols H).card = (minimalDimers H).card := by
  rw [minimalCols_def]; exact Finset.card_image_of_injOn fun p hp q hq heq ↦
    Prod.ext heq ((mem_minimalDimers.mp hp).2.trans (mem_minimalDimers.mp hq).2.symm)

/-- A heap of dimers is *strict* if no dimer has another dimer directly above it. -/
def IsStrictHeap (H : Finset (ℤ × ℕ)) : Prop := IsDimerHeap H ∧ ∀ p ∈ H, (p.1, p.2 + 1) ∉ H
theorem isStrictHeap_def (H : Finset (ℤ × ℕ)) :
    IsStrictHeap H = (IsDimerHeap H ∧ ∀ p ∈ H, (p.1, p.2 + 1) ∉ H) := by rfl
@[simp, grind =] theorem isStrictHeap_iff :
    IsStrictHeap H ↔ IsDimerHeap H ∧ ∀ p ∈ H, (p.1, p.2 + 1) ∉ H := by rfl
instance instDecidableIsStrictHeap (H : Finset (ℤ × ℕ)) : Decidable (IsStrictHeap H) :=
  decidable_of_iff _ isStrictHeap_iff.symm
theorem IsStrictHeap.isDimerHeap (hH : IsStrictHeap H) : IsDimerHeap H :=
  (isStrictHeap_iff.mp hH).1
theorem IsStrictHeap.mem_pred_left_or_right (hH : IsStrictHeap H) {x : ℤ} {y : ℕ}
    (hxy : (x, y) ∈ H) (hy : 0 < y) : (x - 1, y - 1) ∈ H ∨ (x + 1, y - 1) ∈ H := by
  rw [isStrictHeap_iff] at hH
  obtain ⟨⟨qx, qy⟩, hqH, hqy, hqx⟩ := (isDimerHeap_iff.mp hH.1).2 (x, y) hxy hy
  have hne : qx ≠ x := fun h ↦ hH.2 (qx, qy) hqH (by rw [h, hqy]; exact hxy)
  obtain rfl : qy = y - 1 := by dsimp at hqy; omega
  rcases (show qx = x - 1 ∨ qx = x + 1 by dsimp at hqx; omega) with rfl | rfl
  · exact Or.inl hqH
  · exact Or.inr hqH

/-- Orthogonal horizontal projection of $H$ onto $\mathbb{R}$. -/
def dimerHorizProj (H : Finset (ℤ × ℕ)) : Set ℝ := ⋃ p ∈ H, Set.Icc (p.1 : ℝ) ((p.1 : ℝ) + 1)
theorem dimerHorizProj_def (H : Finset (ℤ × ℕ)) :
    dimerHorizProj H = ⋃ p ∈ H, Set.Icc (p.1 : ℝ) ((p.1 : ℝ) + 1) := by rfl
@[simp] theorem mem_dimerHorizProj {t : ℝ} :
    t ∈ dimerHorizProj H ↔ ∃ x ∈ heapCols H, (x : ℝ) ≤ t ∧ t ≤ (x : ℝ) + 1 := by
  simp only [dimerHorizProj_def, Set.mem_iUnion, Set.mem_Icc, mem_heapCols, Prod.exists]
  exact ⟨fun ⟨x, y, hxy, ht⟩ ↦ ⟨x, ⟨y, hxy⟩, ht⟩, fun ⟨x, ⟨y, hxy⟩, ht⟩ ↦ ⟨x, y, hxy, ht⟩⟩

/-- A nonempty dimer heap is *connected* if its horizontal projection is preconnected. -/
def IsConnectedHeap (H : Finset (ℤ × ℕ)) : Prop :=
  IsDimerHeap H ∧ H.Nonempty ∧ IsPreconnected (dimerHorizProj H)
theorem isConnectedHeap_def (H : Finset (ℤ × ℕ)) :
    IsConnectedHeap H = (IsDimerHeap H ∧ H.Nonempty ∧ IsPreconnected (dimerHorizProj H)) := by rfl
@[simp, grind =] theorem isConnectedHeap_iff :
    IsConnectedHeap H ↔ IsDimerHeap H ∧ H.Nonempty ∧ IsPreconnected (dimerHorizProj H) := by rfl
theorem isConnectedHeap_iff_icc :
    IsConnectedHeap H ↔ IsDimerHeap H ∧ ∃ a b : ℤ, a ≤ b ∧ heapCols H = Finset.Icc a b := by
  have hcast {x y : ℤ} (h : x < y) : (x : ℝ) + 1 ≤ y := by exact_mod_cast Int.add_one_le_iff.mpr h
  rw [isConnectedHeap_iff]; constructor
  · rintro ⟨hH, hne, hconn⟩; have hcols : (heapCols H).Nonempty := hne.image Prod.fst
    let a := (heapCols H).min' hcols; let b := (heapCols H).max' hcols
    refine ⟨hH, a, b, Finset.min'_le _ _ (Finset.max'_mem _ hcols), Finset.Subset.antisymm
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩)
      fun m hm ↦ ?_⟩
    by_contra hm_not; rw [Finset.mem_Icc] at hm
    have ha_mem := Finset.min'_mem _ hcols; have hb_mem := Finset.max'_mem _ hcols
    have ham := hcast (lt_of_le_of_ne hm.1 fun h ↦ hm_not (h ▸ ha_mem))
    have hmb := hcast (lt_of_le_of_ne hm.2 fun h ↦ hm_not (h.symm ▸ hb_mem))
    let c : ℝ := (m : ℝ) + 1 / 2
    have hsub : dimerHorizProj H ⊆ Set.Iio c ∪ Set.Ioi c := fun t ht ↦ by
      obtain ⟨x, hx, hx1, hx2⟩ := mem_dimerHorizProj.mp ht
      rcases lt_or_gt_of_ne (fun h : x = m ↦ hm_not (h ▸ hx)) with hlt | hgt
      · exact Or.inl (by have := hcast hlt; simp only [Set.mem_Iio, c]; linarith)
      · exact Or.inr (by have := hcast hgt; simp only [Set.mem_Ioi, c]; linarith)
    obtain ⟨t, _, htU, htV⟩ := hconn _ _ isOpen_Iio isOpen_Ioi hsub
      ⟨a, mem_dimerHorizProj.mpr ⟨a, ha_mem, le_rfl, by linarith⟩,
        by simp only [Set.mem_Iio, c]; linarith⟩
      ⟨b + 1, mem_dimerHorizProj.mpr ⟨b, hb_mem, by linarith, le_rfl⟩,
        by simp only [Set.mem_Ioi, c]; linarith⟩
    simp only [Set.mem_Iio, Set.mem_Ioi] at htU htV; linarith
  · rintro ⟨hH, a, b, hab, hcols⟩
    obtain ⟨ya, hya⟩ := mem_heapCols.mp (hcols ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hproj : dimerHorizProj H = Set.Icc (a : ℝ) ((b : ℝ) + 1) := by
      ext t; rw [mem_dimerHorizProj, hcols, Set.mem_Icc]
      refine ⟨fun ⟨x, hx, hx1, hx2⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
      · rw [Finset.mem_Icc] at hx
        have : (a : ℝ) ≤ x := by exact_mod_cast hx.1
        have : (x : ℝ) ≤ b := by exact_mod_cast hx.2
        exact ⟨by linarith, by linarith⟩
      · rcases eq_or_lt_of_le ht2 with rfl | hlt
        · exact ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, by linarith, le_rfl⟩
        · refine ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ht1, Int.lt_add_one_iff.mp ?_⟩,
            Int.floor_le t, le_of_lt (Int.lt_floor_add_one t)⟩
          exact_mod_cast (Int.floor_le t).trans_lt hlt
    exact ⟨hH, ⟨(a, ya), hya⟩, hproj ▸ isPreconnected_Icc⟩

instance instDecidableIsConnectedHeap (H : Finset (ℤ × ℕ)) : Decidable (IsConnectedHeap H) :=
  decidable_of_iff
    (IsDimerHeap H ∧ ∃ h : (heapCols H).Nonempty,
      heapCols H = Finset.Icc ((heapCols H).min' h) ((heapCols H).max' h))
    (by
      rw [isConnectedHeap_iff_icc]
      refine and_congr_right fun _ ↦ ⟨fun ⟨h, heq⟩ ↦
        ⟨_, _, Finset.min'_le _ _ (Finset.max'_mem _ h), heq⟩, fun ⟨a, b, hab, heq⟩ ↦ ?_⟩
      have hne : (heapCols H).Nonempty := ⟨a, heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
      have ha : a ≤ (heapCols H).min' hne :=
        (Finset.mem_Icc.mp ((Finset.ext_iff.mp heq _).mp (Finset.min'_mem _ hne))).1
      have hb : (heapCols H).max' hne ≤ b :=
        (Finset.mem_Icc.mp ((Finset.ext_iff.mp heq _).mp (Finset.max'_mem _ hne))).2
      exact ⟨hne, Finset.Subset.antisymm
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩)
        fun x hx ↦ by rw [heq]; exact Finset.Icc_subset_Icc ha hb hx⟩)

/-- A dimer heap is a *pyramid* if it has a unique minimal dimer. -/
def IsPyramid (H : Finset (ℤ × ℕ)) : Prop := IsDimerHeap H ∧ (minimalDimers H).card = 1
theorem isPyramid_def (H : Finset (ℤ × ℕ)) :
    IsPyramid H = (IsDimerHeap H ∧ (minimalDimers H).card = 1) := by rfl
@[simp, grind =] theorem isPyramid_iff :
    IsPyramid H ↔ IsDimerHeap H ∧ (minimalDimers H).card = 1 := by rfl
instance instDecidableIsPyramid (H : Finset (ℤ × ℕ)) : Decidable (IsPyramid H) :=
  decidable_of_iff _ isPyramid_iff.symm

private theorem pyramid_col_interval (hH : IsDimerHeap H) {m : ℤ}
    (hm : minimalDimers H = {(m, 0)}) :
    ∀ y : ℕ, ∀ x : ℤ, (x, y) ∈ H → ∀ z : ℤ, min m x ≤ z → z ≤ max m x → z ∈ heapCols H := by
  intro y; induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro x hxy z hz1 hz2; rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hxm := mem_minimalDimers.mpr ⟨hxy, rfl⟩
      rw [hm, Finset.mem_singleton, Prod.mk.injEq] at hxm; rcases hxm with ⟨rfl, _⟩
      obtain rfl : z = x := by omega
      exact mem_heapCols.mpr ⟨0, hxy⟩
    · by_cases hzx : z = x; · exact hzx ▸ mem_heapCols.mpr ⟨y, hxy⟩
      obtain ⟨⟨x', y'⟩, hxy', hy', hx'⟩ := (isDimerHeap_iff.mp hH).2 (x, y) hxy hy
      dsimp at hy' hx'; exact ih y' (by omega) x' hxy' z (by omega) (by omega)

theorem IsPyramid.isConnectedHeap (hP : IsPyramid H) : IsConnectedHeap H := by
  rw [isPyramid_iff] at hP; rw [isConnectedHeap_iff_icc]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP.2
  obtain ⟨hpH, hpy⟩ := mem_minimalDimers.mp (hp ▸ Finset.mem_singleton_self p)
  have hp_eq : p = (p.1, 0) := Prod.ext rfl hpy; rw [hp_eq] at hp hpH
  have hcols : (heapCols H).Nonempty := ⟨p.1, mem_heapCols.mpr ⟨0, hpH⟩⟩
  let a := (heapCols H).min' hcols; let b := (heapCols H).max' hcols
  refine ⟨hP.1, a, b, Finset.min'_le _ _ (Finset.max'_mem _ hcols), Finset.Subset.antisymm
    (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩) fun z hz ↦ ?_⟩
  rw [Finset.mem_Icc] at hz
  obtain ⟨ya, hya⟩ := mem_heapCols.mp (Finset.min'_mem _ hcols)
  obtain ⟨yb, hyb⟩ := mem_heapCols.mp (Finset.max'_mem _ hcols)
  have := Finset.min'_le _ p.1 (mem_heapCols.mpr ⟨0, hpH⟩)
  have := Finset.le_max' _ p.1 (mem_heapCols.mpr ⟨0, hpH⟩)
  rcases le_or_gt z p.1 with hzp | hzp
  · exact pyramid_col_interval hP.1 hp ya a hya z (by omega) (by omega)
  · exact pyramid_col_interval hP.1 hp yb b hyb z (by omega) (by omega)

/-- A *half-pyramid* is a pyramid whose minimal dimer lies in the rightmost occupied column. -/
def IsHalfPyramid (H : Finset (ℤ × ℕ)) : Prop :=
  IsPyramid H ∧ ∀ x ∈ heapCols H, ∀ m ∈ minimalCols H, x ≤ m
theorem isHalfPyramid_def (H : Finset (ℤ × ℕ)) :
    IsHalfPyramid H = (IsPyramid H ∧ ∀ x ∈ heapCols H, ∀ m ∈ minimalCols H, x ≤ m) := by rfl
@[simp, grind =] theorem isHalfPyramid_iff :
    IsHalfPyramid H ↔ IsPyramid H ∧ ∀ x ∈ heapCols H, ∀ m ∈ minimalCols H, x ≤ m := by rfl
instance instDecidableIsHalfPyramid (H : Finset (ℤ × ℕ)) : Decidable (IsHalfPyramid H) :=
  decidable_of_iff _ isHalfPyramid_iff.symm

/-- Right width: number of occupied columns strictly right of the rightmost minimal column. -/
def rightWidth (H : Finset (ℤ × ℕ)) : ℕ :=
  if h : (minimalCols H).Nonempty then
    ((heapCols H).filter fun x ↦ (minimalCols H).max' h < x).card else 0
theorem rightWidth_def (H : Finset (ℤ × ℕ)) :
    rightWidth H = if h : (minimalCols H).Nonempty then
      ((heapCols H).filter fun x ↦ (minimalCols H).max' h < x).card else 0 := by rfl

/-- Left width: number of occupied columns strictly left of the leftmost minimal column. -/
def leftWidth (H : Finset (ℤ × ℕ)) : ℕ :=
  if h : (minimalCols H).Nonempty then
    ((heapCols H).filter fun x ↦ x < (minimalCols H).min' h).card else 0
theorem leftWidth_def (H : Finset (ℤ × ℕ)) :
    leftWidth H = if h : (minimalCols H).Nonempty then
      ((heapCols H).filter fun x ↦ x < (minimalCols H).min' h).card else 0 := by rfl

theorem IsPyramid.heapCols_eq_Icc (hP : IsPyramid H) {m : ℤ} (hm : minimalDimers H = {(m, 0)}) :
    heapCols H = Finset.Icc (m - (leftWidth H : ℤ)) (m + (rightWidth H : ℤ)) := by
  obtain ⟨_, a, b, hab, hcols⟩ := isConnectedHeap_iff_icc.mp hP.isConnectedHeap
  have hm_min : minimalCols H = {m} := by simp [minimalCols_def, hm]
  have hm_mem : m ∈ Finset.Icc a b := hcols ▸ mem_heapCols.mpr
    ⟨0, (mem_minimalDimers.mp (by rw [hm]; exact Finset.mem_singleton_self (m, 0))).1⟩
  rw [Finset.mem_Icc] at hm_mem
  have hne : (minimalCols H).Nonempty := hm_min ▸ Finset.singleton_nonempty m
  have hrw : rightWidth H = (b - m).toNat := by
    rw [rightWidth_def]; simp only [hne, ↓reduceDIte, show (minimalCols H).max' hne = m by
      simp [hm_min], hcols, show (Finset.Icc a b).filter (fun x ↦ m < x) = Finset.Icc (m + 1) b by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc]; omega
  have hlw : leftWidth H = (m - a).toNat := by
    rw [leftWidth_def]; simp only [hne, ↓reduceDIte, show (minimalCols H).min' hne = m by
      simp [hm_min], hcols, show (Finset.Icc a b).filter (fun x ↦ x < m) = Finset.Icc a (m - 1) by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc]; omega
  rw [hcols, hrw, hlw]; congr 1 <;> omega

theorem IsPyramid.heapWidth_eq_leftWidth_add_rightWidth_add_one (hP : IsPyramid H) :
    heapWidth H = leftWidth H + rightWidth H + 1 := by
  obtain ⟨⟨m, y⟩, hm⟩ := Finset.card_eq_one.mp (isPyramid_iff.mp hP).2
  obtain rfl : y = 0 := (mem_minimalDimers.mp (hm ▸ Finset.mem_singleton_self (m, y))).2
  rw [heapWidth_def, hP.heapCols_eq_Icc hm, Int.card_Icc]; omega

theorem isHalfPyramid_iff_rightWidth_eq_zero :
    IsHalfPyramid H ↔ IsPyramid H ∧ rightWidth H = 0 := by
  rw [isHalfPyramid_iff]
  refine ⟨fun ⟨hP, hle⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hrw⟩ ↦ ⟨hP, fun x hx m hm ↦ ?_⟩⟩
  · rw [rightWidth_def]; split_ifs with hne
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x hx ↦ not_lt.mpr (hle x hx _ (Finset.max'_mem _ hne))
    · rfl
  · obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp ((card_minimalCols H).trans (isPyramid_iff.mp hP).2)
    obtain rfl : m = m₀ := Finset.mem_singleton.mp (hm₀ ▸ hm)
    have hne : (minimalCols H).Nonempty := hm₀ ▸ Finset.singleton_nonempty m
    rw [rightWidth_def] at hrw; simp only [hne, ↓reduceDIte, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, show (minimalCols H).max' hne = m by simp [hm₀]] at hrw
    exact not_lt.mp (hrw hx)
end Heaps

/-- Strict pyramid of $n$ dimers canonically anchored with minimal dimer at $(0, 0)$. -/
abbrev StrictPyramid (n : ℕ) : Type :=
  { H : Finset (ℤ × ℕ) // IsStrictHeap H ∧ minimalDimers H = {(0, 0)} ∧ H.card = n }
theorem StrictPyramid.isPyramid {n : ℕ} (P : StrictPyramid n) : IsPyramid P.1 :=
  isPyramid_iff.mpr ⟨P.2.1.isDimerHeap, by simp [P.2.2.1]⟩

/-- Strict half-pyramid of $n$ dimers canonically anchored with minimal dimer at $(0, 0)$. -/
abbrev StrictHalfPyramid (n : ℕ) : Type := { P : StrictPyramid n // IsHalfPyramid P.1 }

theorem strictPyramid_parity_and_abs_le {H : Finset (ℤ × ℕ)} (hH : IsStrictHeap H)
    (hmin : minimalDimers H = {(0, 0)}) :
    ∀ {x : ℤ} {y : ℕ}, (x, y) ∈ H → Even ((y : ℤ) + x) ∧ |x| ≤ (y : ℤ) := by
  intro x y; induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    intro hxy; rcases Nat.eq_zero_or_pos y with rfl | hy
    · have h0 := mem_minimalDimers.mpr ⟨hxy, rfl⟩
      rw [hmin, Finset.mem_singleton, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, _⟩; simp
    · rcases hH.mem_pred_left_or_right hxy hy with hleft | hright
      · obtain ⟨⟨k, hk⟩, habs⟩ := ih (y - 1) (by omega) hleft
        rw [abs_le] at habs ⊢; refine ⟨⟨k + 1, ?_⟩, ?_, ?_⟩ <;> omega
      · obtain ⟨⟨k, hk⟩, habs⟩ := ih (y - 1) (by omega) hright
        rw [abs_le] at habs ⊢; refine ⟨⟨k, ?_⟩, ?_, ?_⟩ <;> omega

theorem StrictPyramid.mem_parity_and_abs_le {n : ℕ} (P : StrictPyramid n) {x : ℤ} {y : ℕ}
    (hxy : (x, y) ∈ P.1) : Even ((y : ℤ) + x) ∧ |x| ≤ (y : ℤ) :=
  strictPyramid_parity_and_abs_le P.2.1 P.2.2.1 hxy
theorem StrictPyramid.mem_pred_left_or_right {n : ℕ} (P : StrictPyramid n) {x : ℤ} {y : ℕ}
    (hxy : (x, y) ∈ P.1) (hy : 0 < y) : (x - 1, y - 1) ∈ P.1 ∨ (x + 1, y - 1) ∈ P.1 :=
  P.2.1.mem_pred_left_or_right hxy hy

private theorem exists_height_of_mem_heap {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H) :
    ∀ {y : ℕ} {x : ℤ}, (x, y) ∈ H → ∀ k ≤ y, ∃ xk : ℤ, (xk, k) ∈ H := by
  intro y; induction y with
  | zero => intro x hx k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; exact ⟨x, hx⟩
  | succ y ih =>
    intro x hx k hk; rcases eq_or_lt_of_le hk with rfl | hlt; · exact ⟨x, hx⟩
    obtain ⟨⟨x', y'⟩, hxy', hy', _⟩ := (isDimerHeap_iff.mp hH).2 (x, y + 1) hx (Nat.succ_pos y)
    obtain rfl : y' = y := by dsimp at hy'; omega
    exact ih hxy' k (Nat.lt_succ_iff.mp hlt)

theorem StrictPyramid.subset_box {n : ℕ} (P : StrictPyramid n) :
    P.1 ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.range n := fun ⟨x, y⟩ hxy ↦ by
  have hsub : Finset.range (y + 1) ⊆ P.1.image Prod.snd := fun k hk ↦ by
    obtain ⟨xk, hxk⟩ := exists_height_of_mem_heap P.2.1.isDimerHeap hxy k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)); exact Finset.mem_image_of_mem Prod.snd hxk
  have hy : y + 1 ≤ n := by
    simpa [P.2.2.2] using (Finset.card_le_card hsub).trans Finset.card_image_le
  have habs := abs_le.mp (StrictPyramid.mem_parity_and_abs_le P hxy).2
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

instance instFintypeStrictPyramid (n : ℕ) : Fintype (StrictPyramid n) :=
  Fintype.ofEquiv
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.range n).powerset).filter fun H ↦
      IsStrictHeap H ∧ minimalDimers H = {(0, 0)} ∧ H.card = n) : Finset (Finset (ℤ × ℕ)))
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun x ↦ ⟨x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (StrictPyramid.subset_box x), x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintypeStrictHalfPyramid (n : ℕ) : Fintype (StrictHalfPyramid n) :=
  Subtype.fintype fun P : StrictPyramid n ↦ IsHalfPyramid P.1

/-- Rotate a first-quadrant lattice animal $45^\circ$ counter-clockwise into dimer coordinates. -/
def directedAnimalToPyramidSet (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℕ) :=
  D.image fun p ↦ (p.1 - p.2, (p.1 + p.2).toNat)
theorem directedAnimalToPyramidSet_def (D : Finset (ℤ × ℤ)) :
    directedAnimalToPyramidSet D = D.image fun p ↦ (p.1 - p.2, (p.1 + p.2).toNat) := by rfl
@[simp] theorem mem_directedAnimalToPyramidSet {q : ℤ × ℕ} {D : Finset (ℤ × ℤ)} :
    q ∈ directedAnimalToPyramidSet D ↔ ∃ p ∈ D, (p.1 - p.2, (p.1 + p.2).toNat) = q := by
  rw [directedAnimalToPyramidSet_def, Finset.mem_image]

/-- Inverse $45^\circ$ rotation mapping dimer coordinates $(x, y)$ to $((y + x)/2, (y - x)/2)$. -/
def pyramidToDirectedAnimalSet (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℤ) :=
  H.image fun q ↦ (((q.2 : ℤ) + q.1) / 2, ((q.2 : ℤ) - q.1) / 2)
theorem pyramidToDirectedAnimalSet_def (H : Finset (ℤ × ℕ)) :
    pyramidToDirectedAnimalSet H =
      H.image fun q ↦ (((q.2 : ℤ) + q.1) / 2, ((q.2 : ℤ) - q.1) / 2) := by rfl
@[simp] theorem mem_pyramidToDirectedAnimalSet {p : ℤ × ℤ} {H : Finset (ℤ × ℕ)} :
    p ∈ pyramidToDirectedAnimalSet H ↔
      ∃ q ∈ H, (((q.2 : ℤ) + q.1) / 2, ((q.2 : ℤ) - q.1) / 2) = p := by
  rw [pyramidToDirectedAnimalSet_def, Finset.mem_image]

/-- Diagonal-sorted sequence of horizontal dimer columns $i - j$ ordered by ascending $i + j$. -/
def animalDiagSortedCols (D : Finset (ℤ × ℤ)) : List ℤ :=
  heapSortedCols (directedAnimalToPyramidSet D)
theorem animalDiagSortedCols_def (D : Finset (ℤ × ℤ)) :
    animalDiagSortedCols D = heapSortedCols (directedAnimalToPyramidSet D) := by rfl

private theorem pyramidToDirectedAnimalSet_left_inv {D : Finset (ℤ × ℤ)}
    (hquad : ∀ p ∈ D, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    pyramidToDirectedAnimalSet (directedAnimalToPyramidSet D) = D := by
  ext ⟨i, j⟩; simp only [mem_pyramidToDirectedAnimalSet, mem_directedAnimalToPyramidSet]
  refine ⟨fun ⟨_, ⟨⟨i', j'⟩, hmem, rfl⟩, heq⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have := hquad (i', j') hmem; simp only [Prod.mk.injEq] at heq
    convert hmem using 1; ext <;> omega
  · have := hquad (i, j) hmem
    refine ⟨(i - j, (i + j).toNat), ⟨(i, j), hmem, rfl⟩, ?_⟩; ext <;> (dsimp; omega)

private theorem directedAnimalToPyramidSet_right_inv {H : Finset (ℤ × ℕ)}
    (hcone : ∀ q ∈ H, Even ((q.2 : ℤ) + q.1) ∧ |q.1| ≤ (q.2 : ℤ)) :
    directedAnimalToPyramidSet (pyramidToDirectedAnimalSet H) = H := by
  ext ⟨x, y⟩; simp only [mem_directedAnimalToPyramidSet, mem_pyramidToDirectedAnimalSet]
  refine ⟨fun ⟨_, ⟨⟨x', y'⟩, hmem, rfl⟩, heq⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨⟨k, hk⟩, habs⟩ := hcone (x', y') hmem; rw [abs_le] at habs
    simp only [Prod.mk.injEq] at heq; convert hmem using 1; ext <;> omega
  · obtain ⟨⟨k, hk⟩, habs⟩ := hcone (x, y) hmem; rw [abs_le] at habs
    refine ⟨(((y : ℤ) + x) / 2, ((y : ℤ) - x) / 2), ⟨(x, y), hmem, rfl⟩, ?_⟩
    ext <;> (dsimp; omega)

/-- Forward map of Viennot's bijection from `RootedDirectedAnimal n` to `StrictPyramid n`. -/
def directedAnimalToPyramid (n : ℕ) (D : RootedDirectedAnimal n) : StrictPyramid n :=
  ⟨directedAnimalToPyramidSet D.1, by
    have hD := isDirectedAnimalFrom_iff.mp D.2.1
    have hquad : ∀ p ∈ D.1, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp ↦ (hD.2.2 p hp).le
    have hpar : ∀ q ∈ directedAnimalToPyramidSet D.1, Even ((q.2 : ℤ) + q.1) := by
      rintro ⟨x, y⟩ hq; obtain ⟨⟨i, j⟩, hij, heq⟩ := mem_directedAnimalToPyramidSet.mp hq
      have := hquad (i, j) hij; simp only [Prod.mk.injEq] at heq; exact ⟨i, by omega⟩
    refine ⟨isStrictHeap_iff.mpr ⟨isDimerHeap_iff.mpr ⟨fun p hp q hq hpq hyeq ↦ ?_,
      fun q hq hy ↦ ?_⟩, fun p hp hup ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨k₁, hk₁⟩ := hpar p hp; obtain ⟨k₂, hk₂⟩ := hpar q hq
      have : p.1 ≠ q.1 := fun hx ↦ hpq (Prod.ext hx hyeq); omega
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_directedAnimalToPyramidSet.mp hq
      cases hD.2.2 (i, j) hij with
      | refl => simp at hy
      | @north w hprev _ =>
        have := hprev.le; exact ⟨(w.1 - w.2, (w.1 + w.2).toNat),
          mem_directedAnimalToPyramidSet.mpr ⟨w, hprev.mem_right, rfl⟩,
          by dsimp; omega, by dsimp; omega⟩
      | @east w hprev _ =>
        have := hprev.le; exact ⟨(w.1 - w.2, (w.1 + w.2).toNat),
          mem_directedAnimalToPyramidSet.mpr ⟨w, hprev.mem_right, rfl⟩,
          by dsimp; omega, by dsimp; omega⟩
    · obtain ⟨k₁, hk₁⟩ := hpar p hp; obtain ⟨k₂, hk₂⟩ := hpar (p.1, p.2 + 1) hup
      dsimp at hk₂; omega
    · ext ⟨x, y⟩; simp only [mem_minimalDimers, mem_directedAnimalToPyramidSet,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨⟨⟨i, j⟩, hij, hx, hy⟩, hy0⟩ ↦ by have := hquad (i, j) hij; omega,
        fun ⟨hx, hy⟩ ↦ ⟨⟨(0, 0), hD.2.1, hx.symm, hy.symm⟩, hy⟩⟩
    · rw [directedAnimalToPyramidSet_def, Finset.card_image_of_injOn]; · exact D.2.2
      intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq; have := hquad (i₁, j₁) h1; have := hquad (i₂, j₂) h2
      simp only [Prod.mk.injEq] at heq; ext <;> omega⟩
@[simp] theorem directedAnimalToPyramid_val {n : ℕ} (D : RootedDirectedAnimal n) :
    (directedAnimalToPyramid n D).1 = directedAnimalToPyramidSet D.1 := by rfl
theorem dropDimers_animalDiagSortedCols {n : ℕ} (D : RootedDirectedAnimal n) :
    dropDimers (animalDiagSortedCols D.1) = directedAnimalToPyramidSet D.1 := by
  rw [animalDiagSortedCols_def]
  exact dropDimers_sorted_eq_self (directedAnimalToPyramid n D).2.1.isDimerHeap

/-- Inverse map of Viennot's bijection from `StrictPyramid n` to `RootedDirectedAnimal n`. -/
def pyramidToDirectedAnimal (n : ℕ) (P : StrictPyramid n) : RootedDirectedAnimal n :=
  ⟨pyramidToDirectedAnimalSet P.1, by
    have h0P : (0, 0) ∈ P.1 :=
      (mem_minimalDimers.mp (by rw [P.2.2.1]; exact Finset.mem_singleton_self (0, 0))).1
    have h0D : (0, 0) ∈ pyramidToDirectedAnimalSet P.1 :=
      mem_pyramidToDirectedAnimalSet.mpr ⟨(0, 0), h0P, by simp⟩
    have hreach : ∀ y : ℕ, ∀ x : ℤ, (x, y) ∈ P.1 →
        ReachableNE (pyramidToDirectedAnimalSet P.1) (0, 0)
          (((y : ℤ) + x) / 2, ((y : ℤ) - x) / 2) := by
      intro y; induction y using Nat.strong_induction_on with
      | ind y ih =>
        intro x hxy; rcases Nat.eq_zero_or_pos y with rfl | hy
        · have hx0 := mem_minimalDimers.mpr ⟨hxy, rfl⟩
          rw [P.2.2.1, Finset.mem_singleton, Prod.mk.injEq] at hx0
          rcases hx0 with ⟨rfl, _⟩; simpa using ReachableNE.refl h0D
        · set v : ℤ × ℤ := (((y : ℤ) + x) / 2, ((y : ℤ) - x) / 2)
          have hmemD : v ∈ pyramidToDirectedAnimalSet P.1 :=
            mem_pyramidToDirectedAnimalSet.mpr ⟨(x, y), hxy, rfl⟩
          obtain ⟨⟨k, hk⟩, _⟩ := StrictPyramid.mem_parity_and_abs_le P hxy
          rcases StrictPyramid.mem_pred_left_or_right P hxy hy with hleft | hright
          · have hprev := ih (y - 1) (by omega) (x - 1) hleft
            have hstep : (((((y - 1 : ℕ) : ℤ) + (x - 1)) / 2) + 1,
                (((y - 1 : ℕ) : ℤ) - (x - 1)) / 2) = v := by ext <;> (dsimp [v]; omega)
            exact hstep ▸ ReachableNE.east hprev (hstep.symm ▸ hmemD)
          · have hprev := ih (y - 1) (by omega) (x + 1) hright
            have hstep : ((((y - 1 : ℕ) : ℤ) + (x + 1)) / 2,
                ((((y - 1 : ℕ) : ℤ) - (x + 1)) / 2) + 1) = v := by ext <;> (dsimp [v]; omega)
            exact hstep ▸ ReachableNE.north hprev (hstep.symm ▸ hmemD)
    refine ⟨isDirectedAnimalFrom_of_reachable h0D fun v hv ↦ by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_pyramidToDirectedAnimalSet.mp hv; exact hreach y x hxy, ?_⟩
    rw [pyramidToDirectedAnimalSet_def, Finset.card_image_of_injOn]; · exact P.2.2.2
    intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    obtain ⟨⟨k₁, hk₁⟩, habs₁⟩ := StrictPyramid.mem_parity_and_abs_le P h1
    obtain ⟨⟨k₂, hk₂⟩, habs₂⟩ := StrictPyramid.mem_parity_and_abs_le P h2
    rw [abs_le] at habs₁ habs₂; simp only [Prod.mk.injEq] at heq; ext <;> omega⟩
@[simp] theorem pyramidToDirectedAnimal_val {n : ℕ} (P : StrictPyramid n) :
    (pyramidToDirectedAnimal n P).1 = pyramidToDirectedAnimalSet P.1 := by rfl

/-- Viennot's bijection between $(0, 0)$-rooted directed animals of size $n$ and strict pyramids
of $n$ dimers anchored at $(0, 0)$. -/
def directedAnimalPyramidEquiv (n : ℕ) : RootedDirectedAnimal n ≃ StrictPyramid n where
  toFun := directedAnimalToPyramid n
  invFun := pyramidToDirectedAnimal n
  left_inv D := Subtype.ext (pyramidToDirectedAnimalSet_left_inv fun p hp ↦
    ((isDirectedAnimalFrom_iff.mp D.2.1).2.2 p hp).le)
  right_inv P := Subtype.ext (directedAnimalToPyramidSet_right_inv fun _ hq ↦
    StrictPyramid.mem_parity_and_abs_le P hq)
@[simp] theorem directedAnimalPyramidEquiv_apply {n : ℕ} (D : RootedDirectedAnimal n) :
    directedAnimalPyramidEquiv n D = directedAnimalToPyramid n D := by rfl
@[simp] theorem directedAnimalPyramidEquiv_symm_apply {n : ℕ} (P : StrictPyramid n) :
    (directedAnimalPyramidEquiv n).symm P = pyramidToDirectedAnimal n P := by rfl

end Papers.arxiv_2406_16417
