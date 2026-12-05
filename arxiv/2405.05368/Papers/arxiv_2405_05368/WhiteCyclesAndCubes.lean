module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.LinkSplice
public import Papers.arxiv_2405_05368.RingelWhite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Genus of Repeated Cycle Products and Odd/Even $t$-Cubes (White 1970)

Formalizes the classical White (1970) repeated Cartesian product genus theorems cited in Section 2
of Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of the repeated Cartesian
product of graphs"* (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`):
1. **Unified $d$-matching alternation** (`matchingBoxRot`, `isQuadRotation_matchingBoxRot`,
   `matchingBoxPart`, `vertexExactFaces_matchingBoxPart`, `disjoint_matchingBoxPart`).
2. **Repeated even-cycle products** (`hasQuadEmbedding_repCycle`, `graphGenus_repCycle`):
   `(repCycle j m).graphGenus = 1 + 2 ^ (j - 2) * (j - 2) * ∏ k, m k` (`2 ≤ j`, `∀ k, 2 ≤ m k`).
3. **Repeated $t$-cubes** (`hasQuadEmbedding_repCube_of_two_le`, `graphGenus_repCube_of_two_le`,
   `graphGenus_repCube_general`, `graphGenus_repCube`): `((repCube j r).graphGenus : ℚ) =
   1 + 2 ^ ((j : ℤ) - 3) * r ^ j * (j * r - 4)`.

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)
* Section 2, Proposition (L218–225), Item 2 (L222, White 1970): `hasQuadEmbedding_repCycle`,
  `graphGenus_repCycle`.
* Section 2, Proposition (L218–225), Item 3 (L223, White 1970): `graphGenus_repCube`,
  `graphGenus_repCube_general`, `graphGenus_repCube_of_two_le`.

## Formalization Notes
* Section 2, Proposition (L218–225), Item 3 (L223) omits `r` in `(j * r - 4)`, writing `(j - 4)`
  instead, and requires `1 ≤ r` when `r` is even (see `ErrataCounterexamples.lean`).
-/

public section
namespace Papers.arxiv_2405_05368
open SimpleGraph Equiv Equiv.Perm

/-! ### 0. Isomorphism Transport Helpers -/

private def piBoxProdTwoIso {V : Fin 2 → Type*} (G : ∀ α, SimpleGraph (V α)) :
    piBoxProd G ≃g (G 0 □ G 1) where
  toFun x := (x 0, x 1)
  invFun p α := match α with
    | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨_ + 2, h⟩ => absurd h (by omega)
  left_inv _ := funext fun α ↦ by rcases α with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; omega]
  right_inv _ := Prod.ext rfl rfl
  map_rel_iff' {_ _} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, piBoxProd_adj]; refine ⟨?_, ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
      · exact ⟨0, h0, fun β hβ ↦ by fin_cases β <;> first | exact (hβ rfl).elim | exact h1⟩
      · exact ⟨1, h1, fun β hβ ↦ by fin_cases β <;> first | exact h0 | exact (hβ rfl).elim⟩
    · rintro ⟨α, hα, heq⟩; fin_cases α
      · exact Or.inl ⟨hα, heq 1 (by decide)⟩
      · exact Or.inr ⟨hα, heq 0 (by decide)⟩

private lemma exists_quadRotation_of_iso_family {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (ρ₁ : Perm G₁.Dart)
    (part₁ : ι → Finset (RotationFace G₁ ρ₁)) (hquad : IsQuadRotation G₁ ρ₁)
    (hexact : ∀ idx, VertexExactFaces G₁ ρ₁ (part₁ idx))
    (hdisj : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (part₁ idx₁) (part₁ idx₂)) :
    ∃ (ρ₂ : Perm G₂.Dart) (part₂ : ι → Finset (RotationFace G₂ ρ₂)),
      IsQuadRotation G₂ ρ₂ ∧ (∀ idx, VertexExactFaces G₂ ρ₂ (part₂ idx)) ∧
        (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (part₂ idx₁) (part₂ idx₂)) :=
  ⟨(isoDartEquiv e).permCongr ρ₁, fun idx ↦ (part₁ idx).image (isoFaceEquiv e ρ₁),
    isQuadRotation_iso e hquad, fun idx ↦ VertexExactFaces.iso e (hexact idx),
    fun idx₁ idx₂ hne ↦ Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦ by
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hf₁
      obtain ⟨g₂, hg₂, hg⟩ := Finset.mem_image.mp hf₂
      exact Finset.disjoint_left.mp (hdisj idx₁ idx₂ hne) hg₁
        ((isoFaceEquiv e ρ₁).injective hg ▸ hg₂)⟩

/-! ### 1. Unified `d`-Matching Alternation Theorem on `G₁ □ G₂` -/

section MatchingAlternation

private def finSplit (d : ℕ) : Fin (2 * d) ≃ Fin d × Bool where
  toFun idx := ⟨⟨idx.val / 2, by omega⟩, decide (idx.val % 2 = 1)⟩
  invFun p := if p.2 then oddFin p.1 else evenFin p.1
  left_inv idx := by
    by_cases h : idx.val % 2 = 1 <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · exact Fin.ext (by simp [val_oddFin]; omega)
    · exact Fin.ext (by simp [val_evenFin]; omega)
  right_inv := fun ⟨_, b⟩ ↦ by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, val_evenFin, val_oddFin]
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp)
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp [Nat.add_mod])

private lemma finSplit_evenFin {d : ℕ} (a : Fin d) : finSplit d (evenFin a) = (a, false) :=
  (finSplit d).apply_symm_apply (a, false)

private lemma finSplit_oddFin {d : ℕ} (a : Fin d) : finSplit d (oddFin a) = (a, true) :=
  (finSplit d).apply_symm_apply (a, true)

private lemma nsmul_one_fin_local {n : ℕ} [NeZero n] (x : Fin n) : x.val • (1 : Fin n) = x := by
  have h : ∀ k : ℕ, k • (1 : Fin n) = ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun k ↦ by
    induction k with
    | zero => exact Fin.ext (by simp)
    | succ m ih =>
      rw [succ_nsmul, ih]
      exact Fin.ext (by rw [Fin.val_add, Fin.val_one' n, Nat.add_mod_mod, Nat.mod_add_mod])
  rw [h x.val]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

private lemma finTwo_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : b = a + 1 := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma finTwo_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private lemma colorSum_adj {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (c₁ : G₁.Coloring (Fin 2)) (c₂ : G₂.Coloring (Fin 2)) {p q : V₁ × V₂}
    (h : (G₁ □ G₂).Adj p q) : c₁ q.1 + c₂ q.2 = c₁ p.1 + c₂ p.2 + 1 := by
  rcases boxProd_adj.mp h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rw [h2, finTwo_add_one_of_ne (c₁.valid h1)]; abel
  · rw [h1, finTwo_add_one_of_ne (c₂.valid h2)]; abel

section FiberDart
variable {V : Type*} {G : SimpleGraph V} {d : ℕ} (χ : G.Dart → Fin d)
  (hχ : ∀ u : V, Function.Bijective (fun x : {x : G.Dart // x.fst = u} ↦ χ x.1))

private noncomputable def fiberDart (u : V) (a : Fin d) : G.Dart :=
  ((Equiv.ofBijective _ (hχ u)).symm a).1

private lemma fiberDart_fst (u : V) (a : Fin d) : (fiberDart χ hχ u a).fst = u :=
  ((Equiv.ofBijective _ (hχ u)).symm a).2

private lemma fiberDart_color (u : V) (a : Fin d) : χ (fiberDart χ hχ u a) = a :=
  (Equiv.ofBijective _ (hχ u)).apply_symm_apply a

private lemma fiberDart_unique {x : G.Dart} {u : V} {a : Fin d}
    (hfst : x.fst = u) (hcol : χ x = a) : x = fiberDart χ hχ u a :=
  congrArg Subtype.val ((Equiv.eq_symm_apply (Equiv.ofBijective _ (hχ u))).mpr hcol :
    (⟨x, hfst⟩ : {y : G.Dart // y.fst = u}) = (Equiv.ofBijective _ (hχ u)).symm a)

private lemma fiberDart_snd_snd (hχ_symm : ∀ x : G.Dart, χ x.symm = χ x) (u : V) (a : Fin d) :
    (fiberDart χ hχ (fiberDart χ hχ u a).snd a).snd = u := by
  have h : (fiberDart χ hχ u a).symm = fiberDart χ hχ (fiberDart χ hχ u a).snd a :=
    fiberDart_unique χ hχ rfl (by rw [hχ_symm, fiberDart_color χ hχ u a])
  rw [← h]; exact fiberDart_fst χ hχ u a
end FiberDart

section BoxVars
variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {d : ℕ}
  (χ₁ : G₁.Dart → Fin d)
  (hχ₁ : ∀ u : V₁, Function.Bijective (fun x : {x : G₁.Dart // x.fst = u} ↦ χ₁ x.1))
  (χ₂ : G₂.Dart → Fin d)
  (hχ₂ : ∀ w : V₂, Function.Bijective (fun y : {y : G₂.Dart // y.fst = w} ↦ χ₂ y.1))

/-- Bijection identifying `(G₁ □ G₂).Dart` with `(V₁ × V₂) × Fin (2 * d)` via `evenFin ∘ χ₁`
and `oddFin ∘ χ₂`. -/
noncomputable def matchingBoxEquiv : (G₁ □ G₂).Dart ≃ (V₁ × V₂) × Fin (2 * d) where
  toFun q := (q.fst, match boxProdDartEquiv G₁ G₂ q with
    | Sum.inl (x, _) => evenFin (χ₁ x) | Sum.inr (_, y) => oddFin (χ₂ y))
  invFun pk :=
    let p := finSplit d pk.2
    if p.2 then (boxProdDartEquiv G₁ G₂).symm (Sum.inr (pk.1.1, fiberDart χ₂ hχ₂ pk.1.2 p.1))
    else (boxProdDartEquiv G₁ G₂).symm (Sum.inl (fiberDart χ₁ hχ₁ pk.1.1 p.1, pk.1.2))
  left_inv q := by
    obtain ⟨⟨x, w⟩ | ⟨u, y⟩, rfl⟩ := (boxProdDartEquiv G₁ G₂).symm.surjective q
    · simp only [Equiv.apply_symm_apply, boxProdDartEquiv_symm_inl_fst, finSplit_evenFin,
        Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun z ↦ (boxProdDartEquiv G₁ G₂).symm (Sum.inl (z, w)))
        (fiberDart_unique χ₁ hχ₁ rfl rfl).symm
    · simp only [Equiv.apply_symm_apply, boxProdDartEquiv_symm_inr_fst, finSplit_oddFin, ↓reduceIte]
      exact congrArg (fun z ↦ (boxProdDartEquiv G₁ G₂).symm (Sum.inr (u, z)))
        (fiberDart_unique χ₂ hχ₂ rfl rfl).symm
  right_inv := fun ⟨⟨_, _⟩, k⟩ ↦ by
    rcases eq_evenFin_or_oddFin k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      [simp [finSplit_evenFin, fiberDart_fst, fiberDart_color];
       simp [finSplit_oddFin, fiberDart_fst, fiberDart_color]]

/-- First projection of `matchingBoxEquiv` recovers the dart tail vertex. -/
@[simp] theorem matchingBoxEquiv_fst (q : (G₁ □ G₂).Dart) :
    (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).1 = q.fst := by unfold matchingBoxEquiv; rfl

private noncomputable def matchingDartAt (p : V₁ × V₂) (k : Fin (2 * d)) : (G₁ □ G₂).Dart :=
  (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm (p, k)

private noncomputable def matchingBoxLabel (q : (G₁ □ G₂).Dart) : Fin (2 * d) :=
  (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).2

@[simp] private lemma matchingDartAt_fst (p : V₁ × V₂) (k : Fin (2 * d)) :
    (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p k).fst = p :=
  congrArg Prod.fst ((matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).apply_symm_apply (p, k))

@[simp] private lemma matchingBoxLabel_matchingDartAt (p : V₁ × V₂) (k : Fin (2 * d)) :
    matchingBoxLabel χ₁ hχ₁ χ₂ hχ₂ (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p k) = k := by
  unfold matchingBoxLabel matchingDartAt; rw [(matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).apply_symm_apply]

private lemma matchingDartAt_eq_of_fst_of_label (q : (G₁ □ G₂).Dart) :
    matchingDartAt χ₁ hχ₁ χ₂ hχ₂ q.fst (matchingBoxLabel χ₁ hχ₁ χ₂ hχ₂ q) = q :=
  (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).injective (by rw [matchingDartAt, Equiv.apply_symm_apply]; rfl)

private noncomputable def flipVert (k : Fin (2 * d)) (p : V₁ × V₂) : V₁ × V₂ :=
  let pr := finSplit d k
  if pr.2 then (p.1, (fiberDart χ₂ hχ₂ p.2 pr.1).snd) else ((fiberDart χ₁ hχ₁ p.1 pr.1).snd, p.2)

private lemma flipVert_evenFin (a : Fin d) (u : V₁) (w : V₂) :
    flipVert χ₁ hχ₁ χ₂ hχ₂ (evenFin a) (u, w) = ((fiberDart χ₁ hχ₁ u a).snd, w) := by
  simp [flipVert, finSplit_evenFin]

private lemma flipVert_oddFin (a : Fin d) (u : V₁) (w : V₂) :
    flipVert χ₁ hχ₁ χ₂ hχ₂ (oddFin a) (u, w) = (u, (fiberDart χ₂ hχ₂ w a).snd) := by
  simp [flipVert, finSplit_oddFin]

private lemma matchingDartAt_symm (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x)
    (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y) (p : V₁ × V₂) (k : Fin (2 * d)) :
    (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p k).symm =
      matchingDartAt χ₁ hχ₁ χ₂ hχ₂ (flipVert χ₁ hχ₁ χ₂ hχ₂ k p) k := by
  rcases p with ⟨u, w⟩; rcases eq_evenFin_or_oddFin k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hs : (fiberDart χ₁ hχ₁ u a).symm = fiberDart χ₁ hχ₁ (fiberDart χ₁ hχ₁ u a).snd a :=
      fiberDart_unique χ₁ hχ₁ rfl (by rw [hχ₁_symm, fiberDart_color χ₁ hχ₁ u a])
    change ((matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm ((u, w), evenFin a)).symm =
      (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm (flipVert χ₁ hχ₁ χ₂ hχ₂ (evenFin a) (u, w), evenFin a)
    simp [matchingBoxEquiv, finSplit_evenFin, flipVert_evenFin, hs]
  · have hs : (fiberDart χ₂ hχ₂ w a).symm = fiberDart χ₂ hχ₂ (fiberDart χ₂ hχ₂ w a).snd a :=
      fiberDart_unique χ₂ hχ₂ rfl (by rw [hχ₂_symm, fiberDart_color χ₂ hχ₂ w a])
    change ((matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm ((u, w), oddFin a)).symm =
      (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm (flipVert χ₁ hχ₁ χ₂ hχ₂ (oddFin a) (u, w), oddFin a)
    simp [matchingBoxEquiv, finSplit_oddFin, flipVert_oddFin, hs]

private lemma flipVert_involutive (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x)
    (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y) (k : Fin (2 * d)) (p : V₁ × V₂) :
    flipVert χ₁ hχ₁ χ₂ hχ₂ k (flipVert χ₁ hχ₁ χ₂ hχ₂ k p) = p := by
  rcases p with ⟨u, w⟩; rcases eq_evenFin_or_oddFin k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    [simp [flipVert_evenFin, fiberDart_snd_snd χ₁ hχ₁ hχ₁_symm];
     simp [flipVert_oddFin, fiberDart_snd_snd χ₂ hχ₂ hχ₂_symm]]

private lemma colorSum_flipVert (c₁ : G₁.Coloring (Fin 2)) (c₂ : G₂.Coloring (Fin 2))
    (k : Fin (2 * d)) (p : V₁ × V₂) :
    c₁ (flipVert χ₁ hχ₁ χ₂ hχ₂ k p).1 + c₂ (flipVert χ₁ hχ₁ χ₂ hχ₂ k p).2 =
      c₁ p.1 + c₂ p.2 + 1 := by
  rcases p with ⟨u, w⟩; rcases eq_evenFin_or_oddFin k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [flipVert_evenFin]; have hadj := (fiberDart χ₁ hχ₁ u a).adj
    rw [fiberDart_fst] at hadj; rw [finTwo_add_one_of_ne (c₁.valid hadj)]; abel
  · rw [flipVert_oddFin]; have hadj := (fiberDart χ₂ hχ₂ w a).adj
    rw [fiberDart_fst] at hadj; rw [finTwo_add_one_of_ne (c₂.valid hadj)]; abel

section BoxRotVars
variable [NeZero d] (c₁ : G₁.Coloring (Fin 2)) (c₂ : G₂.Coloring (Fin 2))

private def matchingVertShiftPerm : Perm ((V₁ × V₂) × Fin (2 * d)) where
  toFun pk := (pk.1, if c₁ pk.1.1 + c₂ pk.1.2 = 0 then pk.2 + 1 else pk.2 - 1)
  invFun pk := (pk.1, if c₁ pk.1.1 + c₂ pk.1.2 = 0 then pk.2 - 1 else pk.2 + 1)
  left_inv _ := by dsimp only; split_ifs <;> exact Prod.ext rfl (by
    first | exact add_sub_cancel_right _ _ | exact sub_add_cancel _ _)
  right_inv _ := by dsimp only; split_ifs <;> exact Prod.ext rfl (by
    first | exact sub_add_cancel _ _ | exact add_sub_cancel_right _ _)

/-- Alternating rotation system on `G₁ □ G₂`: at white vertices (`c₁ u + c₂ w = 0`) the
`Fin (2 * d)` label advances by `+1`, and at black vertices (`c₁ u + c₂ w = 1`) by `-1`. -/
noncomputable def matchingBoxRot : Perm (G₁ □ G₂).Dart :=
  (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm.permCongr (matchingVertShiftPerm c₁ c₂)

/-- Action of `matchingBoxRot` on `matchingBoxEquiv` labels. -/
@[simp] theorem matchingBoxEquiv_matchingBoxRot (q : (G₁ □ G₂).Dart) :
    matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ q) =
      (q.fst, if c₁ q.fst.1 + c₂ q.fst.2 = 0 then (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).2 + 1
        else (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).2 - 1) := by
  unfold matchingBoxRot; rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl

/-- Action of `(matchingBoxRot).symm` on `matchingBoxEquiv` labels. -/
@[simp] theorem matchingBoxEquiv_matchingBoxRot_symm (q : (G₁ □ G₂).Dart) :
    matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ ((matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂).symm q) =
      (q.fst, if c₁ q.fst.1 + c₂ q.fst.2 = 0 then (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).2 - 1
        else (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q).2 + 1) := by
  simpa [matchingBoxRot, matchingVertShiftPerm] using congrArg (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂)
    (permCongr_inv_apply (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm (matchingVertShiftPerm c₁ c₂)
      (matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂ q))

private lemma matchingBoxRot_inv_apply (p : V₁ × V₂) (k : Fin (2 * d)) :
    (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂)⁻¹ (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p k) =
      matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p (if c₁ p.1 + c₂ p.2 = 0 then k - 1 else k + 1) := by
  unfold matchingBoxRot matchingDartAt; rw [permCongr_inv_apply]; rfl

private lemma matchingVertShiftPerm_sameCycle (pk₁ pk₂ : (V₁ × V₂) × Fin (2 * d)) :
    (matchingVertShiftPerm (d := d) c₁ c₂).SameCycle pk₁ pk₂ ↔ pk₁.1 = pk₂.1 := by
  let σ := matchingVertShiftPerm (d := d) c₁ c₂
  let step : V₁ × V₂ → Fin (2 * d) := fun p ↦ if c₁ p.1 + c₂ p.2 = 0 then 1 else -1
  have hpow : ∀ (t : ℕ) (p : V₁ × V₂) (k : Fin (2 * d)), (σ ^ t) (p, k) = (p, k + t • step p) :=
    fun t p k ↦ by
      induction t with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih]; refine Prod.ext rfl ?_
        change (if c₁ p.1 + c₂ p.2 = 0 then (k + m • step p) + 1
          else (k + m • step p) - 1) = k + (m + 1) • step p
        dsimp only [step]; split_ifs <;> [rw [succ_nsmul]; rw [succ_nsmul, sub_eq_add_neg]] <;> abel
  have hzpow : ∀ (z : ℤ) (pk : (V₁ × V₂) × Fin (2 * d)), ((σ ^ z) pk).1 = pk.1 := fun z pk ↦
    Int.induction_on z rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]; exact ih)
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]; exact ih)
  refine ⟨fun ⟨z, hz⟩ ↦ by rw [← hz, hzpow], fun hfst ↦ ?_⟩
  rcases pk₁ with ⟨p₁, k₁⟩; rcases pk₂ with ⟨p₂, k₂⟩; dsimp only at hfst; subst hfst
  by_cases hc : c₁ p₁.1 + c₂ p₁.2 = 0
  · refine ⟨((k₂ - k₁).val : ℤ), ?_⟩; rw [zpow_natCast, hpow]; dsimp only [step]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, nsmul_one_fin_local]
    exact Prod.ext rfl (add_sub_cancel k₁ k₂)
  · refine ⟨((k₁ - k₂).val : ℤ), ?_⟩; rw [zpow_natCast, hpow]; dsimp only [step]
    rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim, smul_neg, nsmul_one_fin_local]
    exact Prod.ext rfl (by abel)

/-- `matchingBoxRot` is a valid graph rotation system on `G₁ □ G₂`. -/
theorem isGraphRotation_matchingBoxRot :
    IsGraphRotation (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂) := fun _ _ ↦ by
  unfold matchingBoxRot
  rw [sameCycle_permCongr_iff_aux, Equiv.symm_symm, matchingVertShiftPerm_sameCycle]; rfl

private lemma flipVert_rect (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x)
    (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y) (p : V₁ × V₂) (k : Fin (2 * d)) :
    let F := flipVert χ₁ hχ₁ χ₂ hχ₂
    let p₁ := F k p; let p₂ := F (k + 1) p₁; let p₃ := F k p₂
    F (k + 1) p₃ = p ∧ p ≠ p₁ ∧ p ≠ p₂ ∧ p ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  have hne₁ : ∀ u a, u ≠ (fiberDart χ₁ hχ₁ u a).snd := fun u a ↦ by
    have h := (fiberDart χ₁ hχ₁ u a).adj; rw [fiberDart_fst] at h; exact h.ne
  have hne₂ : ∀ w a, w ≠ (fiberDart χ₂ hχ₂ w a).snd := fun w a ↦ by
    have h := (fiberDart χ₂ hχ₂ w a).adj; rw [fiberDart_fst] at h; exact h.ne
  rcases p with ⟨u, w⟩; rcases eq_evenFin_or_oddFin k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hu := hne₁ u a; have hw := hne₂ w a; dsimp only
    rw [flipVert_evenFin, evenFin_add_one, flipVert_oddFin, flipVert_evenFin, flipVert_oddFin,
      fiberDart_snd_snd χ₁ hχ₁ hχ₁_symm, fiberDart_snd_snd χ₂ hχ₂ hχ₂_symm]
    exact ⟨rfl, fun h ↦ hu (congrArg Prod.fst h), fun h ↦ hu (congrArg Prod.fst h),
      fun h ↦ hw (congrArg Prod.snd h), fun h ↦ hw (congrArg Prod.snd h),
      fun h ↦ hu (congrArg Prod.fst h).symm, fun h ↦ hu (congrArg Prod.fst h).symm⟩
  · have hw := hne₂ w a; have hu := hne₁ u (a + 1); dsimp only
    rw [flipVert_oddFin, oddFin_add_one, flipVert_evenFin, flipVert_oddFin, flipVert_evenFin,
      fiberDart_snd_snd χ₂ hχ₂ hχ₂_symm, fiberDart_snd_snd χ₁ hχ₁ hχ₁_symm]
    exact ⟨rfl, fun h ↦ hw (congrArg Prod.snd h), fun h ↦ hu (congrArg Prod.fst h),
      fun h ↦ hu (congrArg Prod.fst h), fun h ↦ hu (congrArg Prod.fst h),
      fun h ↦ hw (congrArg Prod.snd h).symm, fun h ↦ hw (congrArg Prod.snd h).symm⟩

private lemma rotationFaceDarts_matchingBoxRot_white [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel (G₁ □ G₂).Adj]
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y)
    {p : V₁ × V₂} (hp : c₁ p.1 + c₂ p.2 = 0) (k : Fin (2 * d)) :
    let ρ := matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂
    let F := flipVert χ₁ hχ₁ χ₂ hχ₂; let D := matchingDartAt χ₁ hχ₁ χ₂ hχ₂
    let p₁ := F k p; let p₂ := F (k + 1) p₁; let p₃ := F k p₂
    let q₀ := D p k; let q₁ := D p₁ (k + 1); let q₂ := D p₂ k; let q₃ := D p₃ (k + 1)
    rotationFacePerm (G₁ □ G₂) ρ q₀ = q₁ ∧
      rotationFaceDarts (G₁ □ G₂) ρ (rotationFaceOf (G₁ □ G₂) ρ q₀) = {q₀, q₁, q₂, q₃} ∧
      rotationFaceDegree (G₁ □ G₂) ρ (rotationFaceOf (G₁ □ G₂) ρ q₀) = 4 := by
  intro ρ F D p₁ p₂ p₃ q₀ q₁ q₂ q₃
  have hp₁ : c₁ p₁.1 + c₂ p₁.2 ≠ 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k p, hp]; decide
  have hp₂ : c₁ p₂.1 + c₂ p₂.2 = 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ (k + 1) p₁,
      colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k p, hp]; decide
  have hp₃ : c₁ p₃.1 + c₂ p₃.2 ≠ 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k p₂, hp₂]; decide
  obtain ⟨hp4, h01, h02, h03, h12, h13, h23⟩ := flipVert_rect χ₁ hχ₁ χ₂ hχ₂ hχ₁_symm hχ₂_symm p k
  have step_eq : ∀ p' k', rotationFacePerm (G₁ □ G₂) ρ (D p' k') =
      D (F k' p') (if c₁ (F k' p').1 + c₂ (F k' p').2 = 0 then k' - 1 else k' + 1) := fun _ _ ↦ by
    rw [rotationFacePerm_apply, matchingDartAt_symm χ₁ hχ₁ χ₂ hχ₂ hχ₁_symm hχ₂_symm,
      matchingBoxRot_inv_apply]
  have s01 : rotationFacePerm (G₁ □ G₂) ρ q₀ = q₁ := by
    rw [step_eq, ite_eq_right_iff.mpr fun h ↦ (hp₁ h).elim]
  have s12 : rotationFacePerm (G₁ □ G₂) ρ q₁ = q₂ := by
    rw [step_eq, ite_eq_left_iff.mpr fun h ↦ (h hp₂).elim, add_sub_cancel_right]
  have s23 : rotationFacePerm (G₁ □ G₂) ρ q₂ = q₃ := by
    rw [step_eq, ite_eq_right_iff.mpr fun h ↦ (hp₃ h).elim]
  have s30 : rotationFacePerm (G₁ □ G₂) ρ q₃ = q₀ := by
    have hp₄ : c₁ (F (k + 1) p₃).1 + c₂ (F (k + 1) p₃).2 = 0 := by
      dsimp only [p₃, p₂, p₁, F] at hp4 ⊢; rw [hp4]; exact hp
    rw [step_eq, ite_eq_left_iff.mpr fun h ↦ (h hp₄).elim, add_sub_cancel_right]
    dsimp only [q₀, p₃, p₂, p₁, F] at hp4 ⊢; rw [hp4]
  have ne_fst : ∀ {a b : (G₁ □ G₂).Dart}, a.fst ≠ b.fst → a ≠ b :=
    fun h heq ↦ h (congrArg (fun d : (G₁ □ G₂).Dart ↦ d.fst) heq)
  have hf := rotationFaceDarts_eq_of_four_cycle s01 s12 s23 s30
    (ne_fst (by simpa [D, q₀, q₁] using h01)) (ne_fst (by simpa [D, q₀, q₂] using h02))
    (ne_fst (by simpa [D, q₀, q₃] using h03)) (ne_fst (by simpa [D, q₁, q₂] using h12))
    (ne_fst (by simpa [D, q₁, q₃] using h13)) (ne_fst (by simpa [D, q₂, q₃] using h23))
  exact ⟨s01, hf.1, hf.2⟩

/-- `matchingBoxRot` is a quadrilateral rotation system on `G₁ □ G₂` whenever `c₁, c₂` are
2-colorings and `χ₁, χ₂` are symmetric proper `d`-edge-colorings (`[NeZero d]`). -/
theorem isQuadRotation_matchingBoxRot [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel (G₁ □ G₂).Adj]
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y) :
    IsQuadRotation (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂) := by
  let ρ := matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂
  have hrot := isGraphRotation_matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂
  refine ⟨hrot, fun f ↦ ?_⟩; obtain ⟨q, rfl⟩ := rotationFaceOf_surjective (G₁ □ G₂) ρ f
  by_cases hwhite : c₁ q.fst.1 + c₂ q.fst.2 = 0
  · rw [← matchingDartAt_eq_of_fst_of_label χ₁ hχ₁ χ₂ hχ₂ q]
    exact (rotationFaceDarts_matchingBoxRot_white χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm hwhite
      (matchingBoxLabel χ₁ hχ₁ χ₂ hχ₂ q)).2.2
  · let q' := (rotationFacePerm (G₁ □ G₂) ρ)⁻¹ q
    have hq'_eq : rotationFacePerm (G₁ □ G₂) ρ q' = q := Equiv.apply_symm_apply _ q
    have hq'_face : rotationFaceOf (G₁ □ G₂) ρ q' = rotationFaceOf (G₁ □ G₂) ρ q := by
      rw [← rotationFaceOf_facePerm (G₁ □ G₂) ρ q', hq'_eq]
    have hq'_snd : q'.snd = q.fst := (hq'_eq ▸ rotationFacePerm_fst hrot q').symm
    have hq'_white : c₁ q'.fst.1 + c₂ q'.fst.2 = 0 := by
      rw [colorSum_adj c₁ c₂ q'.adj.symm, hq'_snd, finTwo_eq_one_of_ne_zero hwhite]; decide
    rw [← hq'_face, ← matchingDartAt_eq_of_fst_of_label χ₁ hχ₁ χ₂ hχ₂ q']
    exact (rotationFaceDarts_matchingBoxRot_white χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm hq'_white
      (matchingBoxLabel χ₁ hχ₁ χ₂ hχ₂ q')).2.2

/-- The set of faces of white-tail darts (`c₁ p.1 + c₂ p.2 = 0`) of alternating label
`k : Fin (2 * d)` under `matchingBoxRot`. -/
noncomputable def matchingBoxPart [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel (G₁ □ G₂).Adj] (k : Fin (2 * d)) :
    Finset (RotationFace (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂)) :=
  ((Finset.univ : Finset (V₁ × V₂)).filter fun p ↦ c₁ p.1 + c₂ p.2 = 0).image fun p ↦
    rotationFaceOf (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂) (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ p k)

/-- Definitional description of `matchingBoxPart`. -/
theorem matchingBoxPart_def [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel (G₁ □ G₂).Adj] (k : Fin (2 * d)) :
    matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k =
      ((Finset.univ : Finset (V₁ × V₂)).filter fun p ↦ c₁ p.1 + c₂ p.2 = 0).image fun p ↦
        rotationFaceOf (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂)
          ((matchingBoxEquiv χ₁ hχ₁ χ₂ hχ₂).symm (p, k)) := by
  unfold matchingBoxPart matchingDartAt; rfl

private lemma mem_matchingBoxPart_dart [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel (G₁ □ G₂).Adj]
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y)
    (k : Fin (2 * d)) {q : (G₁ □ G₂).Dart}
    (hq : rotationFaceOf (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂) q ∈
      matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k) :
    matchingBoxLabel χ₁ hχ₁ χ₂ hχ₂ q = if c₁ q.fst.1 + c₂ q.fst.2 = 0 then k else k + 1 := by
  let ρ := matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂; let F := flipVert χ₁ hχ₁ χ₂ hχ₂
  obtain ⟨p, hp, hfeq⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hm := (mem_rotationFaceDarts_iff (G₁ □ G₂) ρ).mpr hfeq.symm
  rw [(rotationFaceDarts_matchingBoxRot_white χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm hp k).2.1]
    at hm
  have hp₁ : c₁ (F k p).1 + c₂ (F k p).2 ≠ 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k p, hp]; decide
  have hp₂ : c₁ (F (k + 1) (F k p)).1 + c₂ (F (k + 1) (F k p)).2 = 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ (k + 1),
      colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k p, hp]; decide
  have hp₃ : c₁ (F k (F (k + 1) (F k p))).1 + c₂ (F k (F (k + 1) (F k p))).2 ≠ 0 := by
    rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k, hp₂]; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp only [matchingDartAt_fst, matchingBoxLabel_matchingDartAt]
  · exact (ite_eq_left_iff.mpr fun h ↦ (h hp).elim).symm
  · exact (ite_eq_right_iff.mpr fun h ↦ (hp₁ h).elim).symm
  · exact (ite_eq_left_iff.mpr fun h ↦ (h hp₂).elim).symm
  · exact (ite_eq_right_iff.mpr fun h ↦ (hp₃ h).elim).symm

/-- Each alternating face set `matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k` (`k : Fin (2 * d)`) is
vertex-exact on `G₁ □ G₂`. -/
theorem vertexExactFaces_matchingBoxPart [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel (G₁ □ G₂).Adj]
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y)
    (k : Fin (2 * d)) :
    VertexExactFaces (G₁ □ G₂) (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂)
      (matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k) := by
  let ρ := matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂
  intro v; by_cases hv : c₁ v.1 + c₂ v.2 = 0
  · refine ⟨matchingDartAt χ₁ hχ₁ χ₂ hχ₂ v k, ⟨matchingDartAt_fst _ _ _ _ v k,
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩,
      fun q ⟨hqf, hqm⟩ ↦ ?_⟩
    have hlab := mem_matchingBoxPart_dart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm k hqm
    rw [hqf, ite_eq_left_iff.mpr fun h ↦ (h hv).elim] at hlab
    rw [← matchingDartAt_eq_of_fst_of_label χ₁ hχ₁ χ₂ hχ₂ q, hqf, hlab]
  · let p := flipVert χ₁ hχ₁ χ₂ hχ₂ k v
    have hp : c₁ p.1 + c₂ p.2 = 0 := by
      rw [colorSum_flipVert χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k v, finTwo_eq_one_of_ne_zero hv]; decide
    have hstep := (rotationFaceDarts_matchingBoxRot_white χ₁ hχ₁ χ₂ hχ₂ c₁ c₂
      hχ₁_symm hχ₂_symm hp k).1
    rw [flipVert_involutive χ₁ hχ₁ χ₂ hχ₂ hχ₁_symm hχ₂_symm k v] at hstep
    have hmem : rotationFaceOf (G₁ □ G₂) ρ (matchingDartAt χ₁ hχ₁ χ₂ hχ₂ v (k + 1)) ∈
        matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k := by
      rw [← hstep, rotationFaceOf_facePerm]
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    refine ⟨matchingDartAt χ₁ hχ₁ χ₂ hχ₂ v (k + 1), ⟨matchingDartAt_fst _ _ _ _ v (k + 1), hmem⟩,
      fun q ⟨hqf, hqm⟩ ↦ ?_⟩
    have hlab := mem_matchingBoxPart_dart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm k hqm
    rw [hqf, ite_eq_right_iff.mpr fun h ↦ (hv h).elim] at hlab
    rw [← matchingDartAt_eq_of_fst_of_label χ₁ hχ₁ χ₂ hχ₂ q, hqf, hlab]

/-- Distinct alternating labels `k₁ ≠ k₂` produce disjoint face sets `matchingBoxPart`. -/
theorem disjoint_matchingBoxPart [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel (G₁ □ G₂).Adj]
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y)
    {k₁ k₂ : Fin (2 * d)} (hne : k₁ ≠ k₂) :
    Disjoint (matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k₁)
      (matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ k₂) := by
  rw [Finset.disjoint_left]; intro _ hf₁ hf₂
  obtain ⟨p, hp, hfeq⟩ := Finset.mem_image.mp hf₁
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hlab := mem_matchingBoxPart_dart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm k₂ (hfeq ▸ hf₂)
  rw [matchingDartAt_fst, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
    matchingBoxLabel_matchingDartAt] at hlab
  exact hne hlab
end BoxRotVars
end BoxVars

private lemma matchingBox_family_of_iso {V₁ V₂ W : Type*} [Finite V₁] [Finite V₂]
    [Fintype W] [DecidableEq W] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ) [NeZero d] (χ₁ : G₁.Dart → Fin d)
    (hχ₁ : ∀ u : V₁, Function.Bijective (fun x : {x : G₁.Dart // x.fst = u} ↦ χ₁ x.1))
    (hχ₁_symm : ∀ x : G₁.Dart, χ₁ x.symm = χ₁ x) (χ₂ : G₂.Dart → Fin d)
    (hχ₂ : ∀ w : V₂, Function.Bijective (fun y : {y : G₂.Dart // y.fst = w} ↦ χ₂ y.1))
    (hχ₂_symm : ∀ y : G₂.Dart, χ₂ y.symm = χ₂ y)
    (c₁ : G₁.Coloring (Fin 2)) (c₂ : G₂.Coloring (Fin 2)) (iso : (G₁ □ G₂) ≃g H) :
    ∃ (ρ : Perm H.Dart) (part : Fin d → Finset (RotationFace H ρ)),
      IsQuadRotation H ρ ∧ (∀ c : Fin d, VertexExactFaces H ρ (part c)) ∧
      (∀ c₁' c₂' : Fin d, c₁' ≠ c₂' → Disjoint (part c₁') (part c₂')) := by
  classical
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  exact exists_quadRotation_of_iso_family iso (matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂)
    (fun c ↦ matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ (evenFin c))
    (isQuadRotation_matchingBoxRot χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm)
    (fun c ↦ vertexExactFaces_matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm (evenFin c))
    (fun _ _ hne ↦ disjoint_matchingBoxPart χ₁ hχ₁ χ₂ hχ₂ c₁ c₂ hχ₁_symm hχ₂_symm
      fun h ↦ hne (evenFin_injective d h))

end MatchingAlternation

/-! ### 2. White Proposition Item 2 (`repCycle j m`, `2 ≤ j`, `∀ k, 2 ≤ m k`) -/

section RepCycleGenus

private lemma linkSplice_matching_step {V W ι : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel (G □ H).Adj]
    {ρ : Perm G.Dart} (hbip : G.IsBipartite) (hquad : IsQuadRotation G ρ)
    (col : W → Bool) (hcol : ∀ {w₁ w₂}, H.Adj w₁ w₂ → col w₁ ≠ col w₂)
    {d : ℕ} (χ : H.Dart → Fin d) (hsymm : ∀ e : H.Dart, χ e.symm = χ e)
    (hbij : ∀ w : W, Function.Bijective (fun e : {e : H.Dart // e.fst = w} ↦ χ e.1))
    (S : Fin d → Finset (RotationFace G ρ)) (hS_exact : ∀ c, VertexExactFaces G ρ (S c))
    (hS_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂))
    (E : ι → Finset H.Dart) (side : ι → Bool) (hE_col : ∀ i, ∀ e ∈ E i, col e.fst = false)
    (hE_disj : ∀ i, ∀ e₁ ∈ E i, ∀ e₂ ∈ E i, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset W) {e₂.fst, e₂.snd})
    (hE_cover : ∀ i (w : W), ∃ e ∈ E i, w = e.fst ∨ w = e.snd)
    (hE_sep : ∀ i₁ i₂, i₁ ≠ i₂ → (∀ e₁ ∈ E i₁, ∀ e₂ ∈ E i₂, e₁ ≠ e₂) ∨ side i₁ ≠ side i₂) :
    ∃ (ρ' : Perm (G □ H).Dart) (S' : ι → Finset (RotationFace (G □ H) ρ')),
      IsQuadRotation (G □ H) ρ' ∧ (∀ i, VertexExactFaces (G □ H) ρ' (S' i)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (S' i₁) (S' i₂)) := by
  let lf : H.Dart → Finset (RotationFace G ρ) := fun e ↦ S (χ e)
  have hlf_symm : ∀ e : H.Dart, lf e.symm = lf e := fun e ↦ by simp only [lf, hsymm]
  have hlf_disj : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → e₁ ≠ e₂ → Disjoint (lf e₁) (lf e₂) :=
    fun e₁ e₂ hfst hne ↦ hS_disj _ _ fun hc ↦ hne (congrArg Subtype.val
      ((hbij e₁.fst).injective hc : (⟨e₁, rfl⟩ : {e : H.Dart // e.fst = e₁.fst}) = ⟨e₂, hfst.symm⟩))
  have hlf_exact : ∀ e : H.Dart, VertexExactFaces G ρ (lf e) := fun e ↦ hS_exact (χ e)
  let ρ' := linkSpliceRot ρ col lf hlf_disj hlf_exact; let cG : G.Coloring (Fin 2) := hbip.some
  let S' (i : ι) : Finset (RotationFace (G □ H) ρ') := (E i).attach.biUnion fun e ↦
    edgeHalfFaces col ρ lf hlf_disj hlf_exact e.1 (hE_col i e.1 e.2) cG (side i)
  have hS' : ∀ i, VertexExactFaces (G □ H) ρ' (S' i) := fun i ↦ by
    simpa [S', ρ'] using vertexExactFaces_biUnion_edgeHalf_copyUntouched col
      hquad.isGraphRotation hcol lf hlf_symm hlf_disj hlf_exact (E i) (hE_col i) (hE_disj i) cG
      (fun _ ↦ side i) ∅ (fun _ _ ↦ ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (fun _ ↦ ∅)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim)
      (fun _ hw ↦ (Finset.notMem_empty _ hw).elim) fun w ↦ Or.inl (hE_cover i w)
  refine ⟨ρ', S', isQuadRotation_linkSpliceRot col hcol lf hlf_symm hlf_disj hlf_exact hquad,
    hS', fun i₁ i₂ hne ↦ ?_⟩
  dsimp only [S']; rw [Finset.disjoint_biUnion_left]; rintro ⟨e₁, he₁⟩ _
  rw [Finset.disjoint_biUnion_right]; rintro ⟨e₂, he₂⟩ _
  by_cases he : e₁ = e₂
  · subst he; rcases hE_sep i₁ i₂ hne with hne_e | hne_b
    · exact (hne_e e₁ he₁ e₁ he₂ rfl).elim
    · cases hb₁ : side i₁ <;> cases hb₂ : side i₂ <;> simp only [hb₁, hb₂] at hne_b ⊢
      · exact (hne_b rfl).elim
      · exact disjoint_edgeHalfFaces_false_true col hquad.isGraphRotation hcol lf hlf_symm
          hlf_disj hlf_exact (hE_col i₁ e₁ he₁) cG
      · exact (disjoint_edgeHalfFaces_false_true col hquad.isGraphRotation hcol lf hlf_symm
          hlf_disj hlf_exact (hE_col i₂ e₁ he₂) cG).symm
      · exact (hne_b rfl).elim
  · exact disjoint_edgeHalfFaces_of_ne col hquad.isGraphRotation hcol lf hlf_symm hlf_disj
      hlf_exact (hE_col i₁ e₁ he₁) (hE_col i₂ e₂ he₂) he cG (side i₁) (side i₂)

private lemma cycleGraph_even_adj_iff {s : ℕ} [NeZero s] (hs : 2 ≤ s) {u v : Fin (2 * s)} :
    (cycleGraph (2 * s)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj']
  have h1 : (1 : Fin (2 * s)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hiff : ∀ x : Fin (2 * s), x.val = 1 ↔ x = 1 :=
    fun x ↦ ⟨fun hx ↦ Fin.ext (hx.trans h1.symm), fun hx ↦ hx ▸ h1⟩
  rw [hiff, hiff]
  exact ⟨fun h ↦ h.elim (fun h ↦ .inr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _)))
      (fun h ↦ .inl ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))),
    fun h ↦ h.elim (fun h ↦ .inr (h ▸ add_sub_cancel_left _ _))
      (fun h ↦ .inl (h ▸ add_sub_cancel_left _ _))⟩

private lemma fin_add_one_ne_sub_one {s : ℕ} [NeZero s] (hs : 2 ≤ s) {u v : Fin (2 * s)}
    (h1 : v = u + 1) (h2 : u = v + 1) : False := by
  have h1v : (1 : Fin (2 * s)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 + 1 : Fin (2 * s)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact h11 (add_left_cancel ((by rw [← add_assoc, ← h1, ← h2] : u + (1 + 1) = u).trans
    (add_zero u).symm))

private lemma fin_add_one_parity_ne {s : ℕ} [NeZero s] (x : Fin (2 * s)) :
    (x + 1).val % 2 ≠ x.val % 2 := by
  rcases eq_evenFin_or_oddFin x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [evenFin_add_one, val_oddFin, val_evenFin]; omega
  · rw [oddFin_add_one, val_evenFin, val_oddFin]; omega

private def evenCycleColoring {a : ℕ} (ha : 2 ≤ a) : (cycleGraph (2 * a)).Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) fun {_ _} huv hcol ↦ by
    have : NeZero a := ⟨by omega⟩; have hv := congrArg Fin.val hcol; dsimp only at hv
    rcases (cycleGraph_even_adj_iff ha).mp huv with rfl | rfl
    · exact fin_add_one_parity_ne _ hv.symm
    · exact fin_add_one_parity_ne _ hv

private def evenCycleEdgeColor {a : ℕ} (ha : 2 ≤ a) (e : (cycleGraph (2 * a)).Dart) : Fin 2 :=
  have : NeZero a := ⟨by omega⟩
  ⟨(if e.snd = e.fst + 1 then e.fst else e.snd).val % 2, Nat.mod_lt _ (by omega)⟩

private lemma evenCycleEdgeColor_symm {a : ℕ} (ha : 2 ≤ a) (e : (cycleGraph (2 * a)).Dart) :
    evenCycleEdgeColor ha e.symm = evenCycleEdgeColor ha e := by
  have : NeZero a := ⟨by omega⟩
  rcases (cycleGraph_even_adj_iff ha).mp e.adj with h | h
  · have hne : ¬ (e.symm.snd = e.symm.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one ha h h'
    dsimp only [evenCycleEdgeColor]; split_ifs <;> first | contradiction | rfl
  · have hne : ¬ (e.snd = e.fst + 1) := fun h' ↦ fin_add_one_ne_sub_one ha h' h
    have h' : e.symm.snd = e.symm.fst + 1 := h
    dsimp only [evenCycleEdgeColor]; split_ifs <;> first | contradiction | rfl

private lemma evenCycleEdgeColor_bijective {a : ℕ} (ha : 2 ≤ a) (u : Fin (2 * a)) :
    Function.Bijective
      (fun e : {e : (cycleGraph (2 * a)).Dart // e.fst = u} ↦ evenCycleEdgeColor ha e.1) := by
  have : NeZero a := ⟨by omega⟩
  let eF : (cycleGraph (2 * a)).Dart := ⟨(u, u + 1), (cycleGraph_even_adj_iff ha).mpr (.inl rfl)⟩
  let eB : (cycleGraph (2 * a)).Dart :=
    ⟨(u, u - 1), (cycleGraph_even_adj_iff ha).mpr (.inr (sub_add_cancel u 1).symm)⟩
  have hBne : eB.snd ≠ eB.fst + 1 := fun h ↦ fin_add_one_ne_sub_one ha h (sub_add_cancel u 1).symm
  have hcF : evenCycleEdgeColor ha eF = ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩ := by
    simp [evenCycleEdgeColor, eF]
  have hcB : evenCycleEdgeColor ha eB = ⟨(u - 1).val % 2, Nat.mod_lt _ (by omega)⟩ := by
    simp [evenCycleEdgeColor, hBne, eB]
  have hpar : (u - 1).val % 2 ≠ u.val % 2 :=
    (sub_add_cancel u 1 ▸ fin_add_one_parity_ne (u - 1)).symm
  have hcases : ∀ e : (cycleGraph (2 * a)).Dart, e.fst = u → e = eF ∨ e = eB := fun e he ↦ by
    rcases (cycleGraph_even_adj_iff ha).mp e.adj with h | h
    · exact Or.inl (Dart.ext _ _ (Prod.ext he (by rw [h, he])))
    · exact Or.inr (Dart.ext _ _ (Prod.ext he (by rw [he] at h; exact eq_sub_of_add_eq h.symm)))
  refine ⟨fun ⟨e₁, h1⟩ ⟨e₂, h2⟩ heq ↦ ?_, fun c ↦ ?_⟩
  · have hv := congrArg Fin.val heq; dsimp only at hv
    rcases hcases e₁ h1 with rfl | rfl <;> rcases hcases e₂ h2 with rfl | rfl <;>
      first | rfl | (rw [hcF, hcB] at hv; exact absurd hv (by first | exact hpar | exact hpar.symm))
  · by_cases hc : c.val = u.val % 2
    · exact ⟨⟨eF, rfl⟩, Fin.ext (by simp [hcF, hc])⟩
    · refine ⟨⟨eB, rfl⟩, Fin.ext ?_⟩; change (evenCycleEdgeColor ha eB).val = c.val
      have := c.isLt; have := Nat.mod_lt u.val (by omega : 0 < 2)
      have := Nat.mod_lt (u - 1).val (by omega : 0 < 2); rw [hcB]; dsimp only; omega

/-- Inductive even-cycle handle-link step: if a finite bipartite graph `G` has a quadrilateral
rotation system `ρ` with two disjoint vertex-exact face sets `S₀, S₁`, then `G □ cycleGraph (2 * s)`
(`2 ≤ s`) admits a quadrilateral rotation system `ρ'` with two disjoint vertex-exact face sets. -/
theorem exists_quadRotation_boxProd_evenCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hbip : G.IsBipartite) (hquad : IsQuadRotation G ρ) {S₀ S₁ : Finset (RotationFace G ρ)}
    (hS₀ : VertexExactFaces G ρ S₀) (hS₁ : VertexExactFaces G ρ S₁) (hdisj : Disjoint S₀ S₁)
    {s : ℕ} (hs : 2 ≤ s) [DecidableRel (G □ cycleGraph (2 * s)).Adj] :
    ∃ (ρ' : Perm (G □ cycleGraph (2 * s)).Dart)
      (S₀' S₁' : Finset (RotationFace (G □ cycleGraph (2 * s)) ρ')),
      IsQuadRotation (G □ cycleGraph (2 * s)) ρ' ∧
      VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₀' ∧
      VertexExactFaces (G □ cycleGraph (2 * s)) ρ' S₁' ∧ Disjoint S₀' S₁' := by
  have : NeZero s := ⟨by omega⟩
  let col : Fin (2 * s) → Bool := fun w ↦ decide (w.val % 2 = 1)
  have hcol : ∀ {w₁ w₂}, (cycleGraph (2 * s)).Adj w₁ w₂ → col w₁ ≠ col w₂ := fun {w₁ w₂} hw ↦ by
    rcases (cycleGraph_even_adj_iff hs).mp hw with rfl | rfl
    · have := fin_add_one_parity_ne w₁; simp only [col, ne_eq, decide_eq_decide]; omega
    · have := fin_add_one_parity_ne w₂; simp only [col, ne_eq, decide_eq_decide]; omega
  let evenDart (k : Fin s) : (cycleGraph (2 * s)).Dart :=
    ⟨(evenFin k, oddFin k), (cycleGraph_even_adj_iff hs).mpr (.inl (evenFin_add_one k).symm)⟩
  let E : Finset (cycleGraph (2 * s)).Dart := Finset.univ.image evenDart
  have hE_col : ∀ e ∈ E, col e.fst = false := fun e he ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he; simp [col, evenDart, val_evenFin]
  have hE_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset (Fin (2 * s))) {e₂.fst, e₂.snd} :=
    fun e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp he₁; obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton, evenDart] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
      · exact hk (evenFin_injective s h)
      · exact evenFin_ne_oddFin k₁ k₂ h
      · exact evenFin_ne_oddFin k₂ k₁ h.symm
      · exact hk (oddFin_injective s h)
  have hE_cover : ∀ w : Fin (2 * s), ∃ e ∈ E, w = e.fst ∨ w = e.snd := fun w ↦ by
    rcases eq_evenFin_or_oddFin w with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inl rfl⟩
    · exact ⟨evenDart k, Finset.mem_image_of_mem _ (Finset.mem_univ k), Or.inr rfl⟩
  let S : Fin 2 → Finset (RotationFace G ρ) := fun i ↦ if i = 0 then S₀ else S₁
  obtain ⟨ρ', S', hq', hex', hd'⟩ := linkSplice_matching_step hbip hquad col hcol
    (evenCycleEdgeColor hs) (evenCycleEdgeColor_symm hs) (evenCycleEdgeColor_bijective hs) S
    (fun c ↦ by fin_cases c <;> [exact hS₀; exact hS₁])
    (fun c₁ c₂ hne ↦ by fin_cases c₁ <;> fin_cases c₂ <;>
      first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm)
    (fun _ : Bool ↦ E) id (fun _ ↦ hE_col) (fun _ ↦ hE_disj) (fun _ ↦ hE_cover)
    fun _ _ hne ↦ Or.inr hne
  exact ⟨ρ', S' false, S' true, hq', hex' false, hex' true, hd' false true (by decide)⟩

private lemma exists_quadRotation_repCycle_aux :
    ∀ (d : ℕ) (m : Fin (d + 2) → ℕ), (∀ k : Fin (d + 2), 2 ≤ m k) →
      ∀ [DecidableRel (repCycle (d + 2) m).Adj],
      ∃ (ρ : Perm (repCycle (d + 2) m).Dart)
        (part : Fin 2 → Finset (RotationFace (repCycle (d + 2) m) ρ)),
        IsQuadRotation (repCycle (d + 2) m) ρ ∧
        (∀ i : Fin 2, VertexExactFaces (repCycle (d + 2) m) ρ (part i)) ∧
        (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) := by
  intro d; induction d with
  | zero =>
    intro m hm _
    exact matchingBox_family_of_iso (cycleGraph (2 * m 0)) (cycleGraph (2 * m 1)) (repCycle 2 m) 2
      (evenCycleEdgeColor (hm 0)) (evenCycleEdgeColor_bijective (hm 0))
      (evenCycleEdgeColor_symm (hm 0))
      (evenCycleEdgeColor (hm 1)) (evenCycleEdgeColor_bijective (hm 1))
      (evenCycleEdgeColor_symm (hm 1))
      (evenCycleColoring (hm 0)) (evenCycleColoring (hm 1))
      (piBoxProdTwoIso fun α ↦ cycleGraph (2 * m α)).symm
  | succ k ih =>
    intro m hm _; let m' := Fin.init m
    have hm' : ∀ α : Fin (k + 2), 2 ≤ m' α := fun α ↦ hm α.castSucc
    have : DecidableRel (repCycle (k + 2) m' □ cycleGraph (2 * m (Fin.last (k + 2)))).Adj :=
      Classical.decRel _
    obtain ⟨ρ', part', hquad', hex', hdisj'⟩ := ih m' hm'
    obtain ⟨ρ'', S₀'', S₁'', hquad'', hS₀'', hS₁'', hdisj''⟩ :=
      exists_quadRotation_boxProd_evenCycle (isBipartite_repCycle (k + 2) m')
        hquad' (hex' 0) (hex' 1) (hdisj' 0 1 (by decide)) (hm (Fin.last (k + 2)))
    let part'' : Fin 2 → Finset (RotationFace _ ρ'') := fun i ↦ if i = 0 then S₀'' else S₁''
    have hex'' : ∀ i, VertexExactFaces _ ρ'' (part'' i) :=
      fun i ↦ by fin_cases i <;> [exact hS₀''; exact hS₁'']
    have hdisj_f : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (part'' i₁) (part'' i₂) := fun i₁ i₂ hne ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;>
        first | exact (hne rfl).elim | exact hdisj'' | exact hdisj''.symm
    exact exists_quadRotation_of_iso_family (repCycleSuccIso (k + 2) m).symm ρ'' part'' hquad''
      hex'' hdisj_f

/-- For `2 ≤ j` and `∀ k, 2 ≤ m k`, `repCycle j m` admits an orientable 2-cell quadrilateral
embedding. -/
theorem hasQuadEmbedding_repCycle {j : ℕ} (hj : 2 ≤ j) (m : Fin j → ℕ)
    (hm : ∀ k : Fin j, 2 ≤ m k) [DecidableRel (repCycle j m).Adj] :
    HasQuadEmbedding (repCycle j m) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
  obtain ⟨ρ, _, hquad, _⟩ := exists_quadRotation_repCycle_aux d m hm
  have hs0 : 2 ≤ m 0 := hm 0; have : NeZero (m 0) := ⟨by omega⟩
  let x : ∀ k : Fin (d + 2), Fin (2 * m k) := fun k ↦ ⟨0, by have := hm k; omega⟩
  let y : ∀ k : Fin (d + 2), Fin (2 * m k) := Function.update x 0 ⟨1, by omega⟩
  have hadj0 : (cycleGraph (2 * m 0)).Adj (x 0) (y 0) := by
    rw [cycleGraph_even_adj_iff hs0]; refine Or.inl (Fin.ext ?_)
    have h1 : (1 : Fin (2 * m 0)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    simp only [x, y, Function.update_self, Fin.val_add, h1, zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  exact ⟨connected_repCycle fun k ↦ by have := hm k; omega,
    ⟨⟨(x, y), repCycle_adj.mpr ⟨0, hadj0, fun β hβ ↦ (Function.update_of_ne hβ _ x).symm⟩⟩⟩,
    ρ, hquad⟩

/-- For `2 ≤ j` and `∀ k, 2 ≤ m k`, the minimum orientable genus of the repeated cycle product
`repCycle j m` is `1 + 2 ^ (j - 2) * (j - 2) * ∏ k : Fin j, m k`. -/
theorem graphGenus_repCycle {j : ℕ} (hj : 2 ≤ j) (m : Fin j → ℕ) (hm : ∀ k : Fin j, 2 ≤ m k) :
    (repCycle j m).graphGenus = 1 + 2 ^ (j - 2) * (j - 2) * ∏ k : Fin j, m k := by
  classical
  have hgen := (graphGenus_eq_of_hasQuadEmbedding (isBipartite_repCycle j m)
    (hasQuadEmbedding_repCycle hj m hm)).1
  rw [card_vert_repCycle, card_edgeFinset_repCycle j m hm] at hgen
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
  have hnat : 4 * (1 + 2 ^ ((d + 2) - 2) * ((d + 2) - 2) * ∏ k : Fin (d + 2), m k) +
      2 * (2 ^ (d + 2) * ∏ k : Fin (d + 2), m k) =
      4 + (d + 2) * 2 ^ (d + 2) * ∏ k : Fin (d + 2), m k := by
    rw [Nat.add_sub_cancel, pow_add]; ring
  exact Nat.mul_left_cancel (by decide : 0 < 4) (Nat.add_right_cancel (hgen.trans hnat.symm))

end RepCycleGenus

/-! ### 3. White Proposition Item 3 (`repCube j r`) -/

section RepCubeGenus

private lemma card_vert_repCube_general (j r : ℕ) :
    Fintype.card (Fin j → Fin r ⊕ Fin r) = 2 ^ j * r ^ j := by
  simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; rw [← two_mul, mul_pow]

private lemma card_edgeFinset_repCube_general_aux (j r : ℕ) :
    (by classical exact (repCube j r).edgeFinset.card) = j * 2 ^ (j - 1) * r ^ (j + 1) := by
  classical
  induction j with
  | zero =>
    rw [zero_mul, zero_mul]
    have hempty : (repCube 0 r).edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e he ↦ by
        induction e using Sym2.ind with | _ _ _ =>
        rcases mem_edgeFinset.mp he with ⟨α, -⟩; exact α.elim0
    rw [hempty, Finset.card_empty]
  | succ k ih =>
    rcases k with _ | k'
    · let iso : repCube 1 r ≃g completeBipartiteGraph (Fin r) (Fin r) :=
        boxPowerOneIso (completeBipartiteGraph (Fin r) (Fin r))
      have heq := iso.card_edgeFinset_eq
      rw [card_edgeFinset_completeBipartiteGraph] at heq; convert heq using 1; ring
    · convert (repCubeSuccIso (k' + 1) r).card_edgeFinset_eq.trans _ using 1
      rw [card_edgeFinset_boxProd, ih, card_vert_repCube_general,
        card_edgeFinset_completeBipartiteGraph, Fintype.card_sum, Fintype.card_fin]
      simp only [Nat.add_sub_cancel]; ring

/-- General edge count of the `r`-cube `repCube j r`: `j * 2 ^ (j - 1) * r ^ (j + 1)`. -/
theorem card_edgeFinset_repCube_general (j r : ℕ) [DecidableRel (repCube j r).Adj] :
    (repCube j r).edgeFinset.card = j * 2 ^ (j - 1) * r ^ (j + 1) := by
  classical
  convert card_edgeFinset_repCube_general_aux j r

private def completeBipartiteColoring (t : ℕ) :
    (completeBipartiteGraph (Fin t) (Fin t)).Coloring (Fin 2) :=
  Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} huv ↦ by
    rcases u with a | b <;> rcases v with c | d <;> simp at huv ⊢

private def completeBipartiteEdgeColor {t : ℕ}
    (e : (completeBipartiteGraph (Fin t) (Fin t)).Dart) : Fin t :=
  match e with
  | ⟨(Sum.inl a, Sum.inr b), _⟩ => b - a | ⟨(Sum.inr b, Sum.inl a), _⟩ => b - a
  | ⟨(Sum.inl a, Sum.inl _), _⟩ => a | ⟨(Sum.inr b, Sum.inr _), _⟩ => b

private lemma completeBipartiteEdgeColor_symm {t : ℕ}
    (e : (completeBipartiteGraph (Fin t) (Fin t)).Dart) :
    completeBipartiteEdgeColor e.symm = completeBipartiteEdgeColor e := by
  rcases e with ⟨⟨a | b, c | d⟩, h⟩ <;> simp at h <;> rfl

private lemma completeBipartiteEdgeColor_bijective {t : ℕ} (u : Fin t ⊕ Fin t) :
    Function.Bijective
      (fun e : {e : (completeBipartiteGraph (Fin t) (Fin t)).Dart // e.fst = u} ↦
        completeBipartiteEdgeColor e.1) := by
  refine ⟨fun ⟨e₁, h1⟩ ⟨e₂, h2⟩ hcol ↦ ?_, fun c ↦ ?_⟩
  · rcases e₁ with ⟨⟨a₁ | b₁, c₁ | d₁⟩, hadj₁⟩ <;>
      rcases e₂ with ⟨⟨a₂ | b₂, c₂ | d₂⟩, hadj₂⟩ <;> simp at hadj₁ hadj₂
    · have : NeZero t := ⟨Nat.ne_of_gt a₁.pos⟩
      obtain rfl : a₁ = a₂ := Sum.inl.inj (h1.trans h2.symm)
      obtain rfl : d₁ = d₂ := sub_left_injective hcol; rfl
    · exact (Sum.inl_ne_inr (h1.trans h2.symm)).elim
    · exact (Sum.inr_ne_inl (h1.trans h2.symm)).elim
    · have : NeZero t := ⟨Nat.ne_of_gt b₁.pos⟩
      obtain rfl : b₁ = b₂ := Sum.inr.inj (h1.trans h2.symm)
      obtain rfl : c₁ = c₂ := sub_right_injective hcol; rfl
  · have : NeZero t := ⟨Nat.ne_of_gt c.pos⟩; rcases u with a | b
    · exact ⟨⟨⟨(Sum.inl a, Sum.inr (a + c)), by simp⟩, rfl⟩, by simp [completeBipartiteEdgeColor]⟩
    · exact ⟨⟨⟨(Sum.inr b, Sum.inl (b - c)), by simp⟩, rfl⟩, by simp [completeBipartiteEdgeColor]⟩

/-- Inductive `K_{t,t}` handle-link step: if a finite bipartite graph `G` carries a quadrilateral
rotation system `ρ` with `t` pairwise disjoint vertex-exact face sets (`[NeZero t]`), then
`G □ completeBipartiteGraph (Fin t) (Fin t)` admits a quadrilateral rotation system `ρ'` with `t`
pairwise disjoint vertex-exact face sets. -/
theorem exists_quadRotation_boxProd_completeBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hbip : G.IsBipartite) (hquad : IsQuadRotation G ρ) {t : ℕ} [NeZero t]
    (S : Fin t → Finset (RotationFace G ρ)) (hS_exact : ∀ c, VertexExactFaces G ρ (S c))
    (hS_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂))
    [DecidableRel (G □ completeBipartiteGraph (Fin t) (Fin t)).Adj] :
    let K := completeBipartiteGraph (Fin t) (Fin t)
    ∃ (ρ' : Perm (G □ K).Dart) (S' : Fin t → Finset (RotationFace (G □ K) ρ')),
      IsQuadRotation (G □ K) ρ' ∧ (∀ c, VertexExactFaces (G □ K) ρ' (S' c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (S' c₁) (S' c₂)) := by
  let K := completeBipartiteGraph (Fin t) (Fin t)
  let col : Fin t ⊕ Fin t → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  have hcol : ∀ {w₁ w₂}, K.Adj w₁ w₂ → col w₁ ≠ col w₂ := fun {w₁ w₂} hw ↦ by
    rcases w₁ with a | b <;> rcases w₂ with c | d <;> simp [K, col] at hw ⊢
  let matchEdge (c a : Fin t) : K.Dart := ⟨(Sum.inl a, Sum.inr (a + c)), by simp [K]⟩
  let E (c : Fin t) : Finset K.Dart := Finset.univ.image (matchEdge c)
  have hE_col : ∀ c : Fin t, ∀ e ∈ E c, col e.fst = false := fun c e he ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he; rfl
  have hE_disj : ∀ c : Fin t, ∀ e₁ ∈ E c, ∀ e₂ ∈ E c, e₁ ≠ e₂ →
      Disjoint ({e₁.fst, e₁.snd} : Finset (Fin t ⊕ Fin t)) {e₂.fst, e₂.snd} :=
    fun c e₁ he₁ e₂ he₂ hne ↦ by
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp he₁; obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have ha : a₁ ≠ a₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]; intro w hw₁ hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton, matchEdge] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
      · exact ha (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact ha (add_right_cancel (Sum.inr.inj h))
  have hE_cover : ∀ (c : Fin t) (w : Fin t ⊕ Fin t), ∃ e ∈ E c, w = e.fst ∨ w = e.snd :=
    fun c w ↦ by
      rcases w with a | b
      · exact ⟨matchEdge c a, Finset.mem_image_of_mem _ (Finset.mem_univ a), Or.inl rfl⟩
      · exact ⟨matchEdge c (b - c), Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Or.inr (by simp [matchEdge, sub_add_cancel])⟩
  have hE_sep : ∀ c₁ c₂ : Fin t, c₁ ≠ c₂ → (∀ e₁ ∈ E c₁, ∀ e₂ ∈ E c₂, e₁ ≠ e₂) ∨
      (fun _ : Fin t ↦ false) c₁ ≠ false := fun c₁ c₂ hne ↦ Or.inl fun e₁ he₁ e₂ he₂ heq ↦ by
    subst heq; obtain ⟨a₁, _, h₁⟩ := Finset.mem_image.mp he₁
    obtain ⟨a₂, _, h₂⟩ := Finset.mem_image.mp he₂; have h := h₁.trans h₂.symm
    obtain rfl : a₁ = a₂ := Sum.inl.inj (congrArg (fun d : K.Dart ↦ d.fst) h)
    exact hne (add_left_cancel (Sum.inr.inj (congrArg (fun d : K.Dart ↦ d.snd) h)))
  exact linkSplice_matching_step hbip hquad col hcol completeBipartiteEdgeColor
    completeBipartiteEdgeColor_symm completeBipartiteEdgeColor_bijective S hS_exact hS_disj E
    (fun _ ↦ false) hE_col hE_disj hE_cover hE_sep

private lemma exists_quadRotation_repCube_aux (r : ℕ) [NeZero r] :
    ∀ (d : ℕ) [DecidableRel (repCube (d + 2) r).Adj],
      ∃ (ρ : Perm (repCube (d + 2) r).Dart)
        (S : Fin r → Finset (RotationFace (repCube (d + 2) r) ρ)),
        IsQuadRotation (repCube (d + 2) r) ρ ∧
        (∀ c : Fin r, VertexExactFaces (repCube (d + 2) r) ρ (S c)) ∧
        (∀ c₁ c₂ : Fin r, c₁ ≠ c₂ → Disjoint (S c₁) (S c₂)) := by
  intro d; induction d with
  | zero =>
    intro _; let K := completeBipartiteGraph (Fin r) (Fin r)
    exact matchingBox_family_of_iso K K (repCube 2 r) r (@completeBipartiteEdgeColor r)
      (@completeBipartiteEdgeColor_bijective r) (@completeBipartiteEdgeColor_symm r)
      (@completeBipartiteEdgeColor r) (@completeBipartiteEdgeColor_bijective r)
      (@completeBipartiteEdgeColor_symm r) (completeBipartiteColoring r)
      (completeBipartiteColoring r) (piBoxProdTwoIso fun _ : Fin 2 ↦ K).symm
  | succ k ih =>
    intro _
    have : DecidableRel (repCube (k + 2) r □ completeBipartiteGraph (Fin r) (Fin r)).Adj :=
      Classical.decRel _
    obtain ⟨ρ', S', hquad', hS', hdisj'⟩ := ih
    obtain ⟨ρ'', S'', hquad'', hS'', hdisj''⟩ := exists_quadRotation_boxProd_completeBipartite
      (isBipartite_repCube (k + 2) r) hquad' S' hS' hdisj'
    exact exists_quadRotation_of_iso_family (repCubeSuccIso (k + 2) r).symm ρ'' S''
      hquad'' hS'' hdisj''

/-- Every `r`-cube `repCube j r` with `2 ≤ j` and `1 ≤ r` admits an orientable 2-cell
quadrilateral embedding. -/
theorem hasQuadEmbedding_repCube_of_two_le (j r : ℕ) (hj : 2 ≤ j) (hr : 1 ≤ r)
    [DecidableRel (repCube j r).Adj] : HasQuadEmbedding (repCube j r) := by
  have : NeZero r := ⟨by omega⟩; obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
  obtain ⟨ρ, _, hquad, _⟩ := exists_quadRotation_repCube_aux r d
  let x : Fin (d + 2) → Fin r ⊕ Fin r := fun _ ↦ Sum.inl ⟨0, by omega⟩
  let y : Fin (d + 2) → Fin r ⊕ Fin r := Function.update x 0 (Sum.inr ⟨0, by omega⟩)
  exact ⟨connected_repCube (d + 2) hr, ⟨⟨(x, y), repCube_adj.mpr ⟨0, by simp [x, y],
    fun β hβ ↦ (Function.update_of_ne hβ _ x).symm⟩⟩⟩, ρ, hquad⟩

/-- For `1 ≤ r` and `2 ≤ j`, the minimum orientable genus of `repCube j r` satisfies
`((repCube j r).graphGenus : ℚ) = 1 + 2 ^ (j - 3) * r ^ j * (j * r - 4)`. -/
theorem graphGenus_repCube_of_two_le (j r : ℕ) (hj : 2 ≤ j) (hr : 1 ≤ r) :
    ((repCube j r).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ ((j : ℤ) - 3) * (r : ℚ) ^ j * ((j : ℚ) * (r : ℚ) - 4) := by
  classical
  have hgen := (graphGenus_eq_of_hasQuadEmbedding (isBipartite_repCube j r)
    (hasQuadEmbedding_repCube_of_two_le j r hj hr)).2
  rw [card_edgeFinset_repCube_general, card_vert_repCube_general] at hgen; rw [hgen]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow1 : (2 : ℚ) ^ (j - 1) / 4 = (2 : ℚ) ^ ((j : ℤ) - 3) := by
    have hsub : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [← zpow_natCast (2 : ℚ) (j - 1), hsub, show (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) by norm_num,
      ← zpow_sub₀ h2ne, show (j : ℤ) - 1 - 2 = (j : ℤ) - 3 by ring]
  have hpow2 : (2 : ℚ) ^ j / 2 = 4 * (2 : ℚ) ^ ((j : ℤ) - 3) := by
    rw [← zpow_natCast (2 : ℚ) j, show (j : ℤ) = 3 + ((j : ℤ) - 3) by ring, zpow_add₀ h2ne]
    norm_num; ring
  push_cast
  rw [show ((j : ℚ) * (2 : ℚ) ^ (j - 1) * (r : ℚ) ^ (j + 1)) / 4 =
      (j : ℚ) * (r : ℚ) ^ (j + 1) * ((2 : ℚ) ^ (j - 1) / 4) by ring,
    show ((2 : ℚ) ^ j * (r : ℚ) ^ j) / 2 = (r : ℚ) ^ j * ((2 : ℚ) ^ j / 2) by ring,
    hpow1, hpow2, pow_succ]
  ring

/-- General `repCube` genus formula: whenever `r` is even with `1 ≤ r` and `1 ≤ j`, or `1 ≤ r`
and `2 ≤ j`, `((repCube j r).graphGenus : ℚ) = 1 + 2 ^ (j - 3) * r ^ j * (j * r - 4)`. -/
theorem graphGenus_repCube_general (j r : ℕ)
    (hcond : (Even r ∧ 1 ≤ r ∧ 1 ≤ j) ∨ (1 ≤ r ∧ 2 ≤ j)) :
    ((repCube j r).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ ((j : ℤ) - 3) * (r : ℚ) ^ j * ((j : ℚ) * (r : ℚ) - 4) := by
  rcases hcond with ⟨heven, hr, hj⟩ | ⟨hr, hj⟩
  · by_cases hj2 : 2 ≤ j
    · exact graphGenus_repCube_of_two_le j r hj2 hr
    · obtain rfl : j = 1 := by omega
      obtain ⟨s, rfl⟩ := even_iff_two_dvd.mp heven; have hs : 1 ≤ s := by omega
      rw [repCube_def,
        (boxPowerOneIso (completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s)))).graphGenus_eq,
        graphGenus_completeBipartiteGraph_two_mul s hs]
      have hcast : (((s - 1 : ℕ) : ℚ) ^ 2) = ((s : ℚ) - 1) ^ 2 := by
        rw [Nat.cast_sub hs, Nat.cast_one]
      push_cast; rw [hcast]; norm_num; ring
  · exact graphGenus_repCube_of_two_le j r hj hr

/-- Minimum orientable genus of the `r`-cube `repCube j r`: for `r` even with `1 ≤ r` and `1 ≤ j`,
or for `r ∈ {1, 3}` with `2 ≤ j`,
`((repCube j r).graphGenus : ℚ) = 1 + 2 ^ (j - 3) * r ^ j * (j * r - 4)`. -/
theorem graphGenus_repCube (j r : ℕ)
    (hcond : (Even r ∧ 1 ≤ r ∧ 1 ≤ j) ∨ ((r = 1 ∨ r = 3) ∧ 2 ≤ j)) :
    ((repCube j r).graphGenus : ℚ) =
      1 + (2 : ℚ) ^ ((j : ℤ) - 3) * (r : ℚ) ^ j * ((j : ℚ) * (r : ℚ) - 4) :=
  graphGenus_repCube_general j r (hcond.elim Or.inl fun ⟨hr, hj⟩ ↦ Or.inr ⟨by omega, hj⟩)

end RepCubeGenus
end Papers.arxiv_2405_05368
