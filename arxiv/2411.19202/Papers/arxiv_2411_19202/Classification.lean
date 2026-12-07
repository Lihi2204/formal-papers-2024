module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2411_19202.Symmetry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Isomorphism Classification of Parabola Point Sets

This module formalizes Lemma 3.5 (`\ref{Lm:Equiv Ineq}`, `main.tex` lines 506–532) and Remark 3.6
(`main.tex` lines 534–564) of Sam Adriaensen and Zsuzsa Weiner, *"Points below a parabola in affine
planes of prime order"* (`arXiv:2411.19202v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Lemma 3.5 (`nu_neg_sub_one`, `lm_equiv_ineq`, `Lm:Equiv Ineq`)**: Order-reversal identity
  `nu p (-a - 1) = p - 1 - nu p a` and equivalence `nu p a < nu p b ↔ nu p (-b - 1) < nu p (-a - 1)`
  for `a, b : ZMod p`.
- **Vertical reflection and complement symmetries**: The affine reflection
  `affineReflectY p : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)` sending `(x, y) ↦ (x, -y - 1)`
  maps `belowGraph g` onto `aboveGraph (fun x ↦ -g x - 1)` and `belowOrOnGraph g` onto
  `aboveOrOnGraph (fun x ↦ -g x - 1)`. Consequently, `belowOrOnParabola α 0 γ` is the complement
  of the `affineReflectY p`-image of `belowParabola (-α) 0 (-γ - 1)`, so for `p ≥ 97` and `α ≠ 0`,
  `dirPoint (some 0)` and `dirPoint none` are likewise the unique two points of `PG(2, p)` with
  `≥ (p + 1) / 2` distinct line-intersection numbers with `embedAG2Set (belowOrOnParabola α 0 γ)`,
  distinguished by consecutive intersection counts (`≤ 1` vs `≥ 23`).
- **Affine isomorphism classification (`AreAffineEquiv`, `card_combinedParabolaFamily`)**: For
  prime `p ≥ 97` and nonsquare `α₀ ∈ nonSquares p`, the `2 * p` strict parabola sets
  `belowParabola α 0 γ` (`α ∈ {1, α₀}`) are pairwise non-isomorphic, the `2 * p` non-strict sets
  `belowOrOnParabola α 0 γ` (`α ∈ {1, α₀}`) are pairwise non-isomorphic, and
  `AreAffineEquiv (belowParabola α₁ 0 γ₁) (belowOrOnParabola α₂ 0 γ₂)` holds if and only if
  `α₁ = α₂`, `γ₁ = γ₂ + 1`, and `∀ x : ZMod p, α₁ * x ^ 2 + γ₁ ≠ 0` (in which case the two sets
  are literally equal). Hence the combined family `combinedParabolaFamily α₀` has cardinality
  `3 * p + 1` and is pairwise non-isomorphic under `AreAffineEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix

/-- Classical decidable equality on `ℙ (ZMod p) (Fin 3 → ZMod p)`. -/
noncomputable local instance instDecidableEqPG2Class (p : ℕ) [Fact p.Prime] :
    DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
  Classical.decEq _

section OrderReversal

/-- Canonical representative of `-a - 1` in `ZMod p`: `nu p (-a - 1) = p - 1 - nu p a`. -/
theorem nu_neg_sub_one {p : ℕ} [NeZero p] (a : ZMod p) :
    nu p (-a - 1) = p - 1 - nu p a := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have ha : a.val < p := ZMod.val_lt a
  have hcast : (((p - 1 - a.val : ℕ)) : ZMod p) = -a - 1 := by
    have hneg : -a - 1 = -(a + 1) := by ring
    rw [hneg]; apply eq_neg_of_add_eq_zero_left
    have hsum : (p - 1 - a.val) + (a.val + 1) = p := by omega
    have hcast_sum : (((p - 1 - a.val) + (a.val + 1) : ℕ) : ZMod p) = (p : ZMod p) :=
      congrArg Nat.cast hsum
    push_cast at hcast_sum
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at hcast_sum
    linear_combination hcast_sum
  rw [nu_def, nu_def, ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **Lemma 3.5 (`Lm:Equiv Ineq`)**: For `a, b : ZMod p`, `nu p a < nu p b` if and only if
`nu p (-b - 1) < nu p (-a - 1)`. -/
theorem lm_equiv_ineq {p : ℕ} [NeZero p] (a b : ZMod p) :
    nu p a < nu p b ↔ nu p (-b - 1) < nu p (-a - 1) := by
  rw [nu_neg_sub_one a, nu_neg_sub_one b]
  have ha : nu p a < p := ZMod.val_lt a
  have hb : nu p b < p := ZMod.val_lt b
  omega

/-- Non-strict order-reversal corollary of Lemma 3.5: `nu p a ≤ nu p b` if and only if
`nu p (-b - 1) ≤ nu p (-a - 1)`. -/
theorem lm_equiv_le {p : ℕ} [NeZero p] (a b : ZMod p) :
    nu p a ≤ nu p b ↔ nu p (-b - 1) ≤ nu p (-a - 1) := by
  rw [nu_neg_sub_one a, nu_neg_sub_one b]
  have ha : nu p a < p := ZMod.val_lt a
  have hb : nu p b < p := ZMod.val_lt b
  omega

end OrderReversal

section ReflectionAndComplement

/-- The affine reflection `(x, y) ↦ (x, -y - 1)` on `AG(2, p) = ZMod p × ZMod p`. -/
def affineReflectY (p : ℕ) [Fact p.Prime] : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p) where
  toFun P := (P.1, -P.2 - 1)
  invFun P := (P.1, -P.2 - 1)
  left_inv P := Prod.ext rfl (by dsimp only; ring)
  right_inv P := Prod.ext rfl (by dsimp only; ring)
  linear := (LinearEquiv.refl (ZMod p) (ZMod p)).prodCongr
    (LinearEquiv.ofInvolutive (-LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      fun x ↦ neg_neg x)
  map_vadd' P v := by
    change ((v.1 + P.1, -(v.2 + P.2) - 1) : ZMod p × ZMod p) =
      (v.1 + P.1, -v.2 + (-P.2 - 1))
    exact Prod.ext rfl (by dsimp only; ring)

/-- Evaluation of `affineReflectY p` on `(x, y)`. -/
@[simp]
theorem affineReflectY_apply (p : ℕ) [Fact p.Prime] (P : ZMod p × ZMod p) :
    affineReflectY p P = (P.1, -P.2 - 1) :=
  rfl

/-- `affineReflectY p` is an involution. -/
theorem affineReflectY_involutive (p : ℕ) [Fact p.Prime] (P : ZMod p × ZMod p) :
    affineReflectY p (affineReflectY p P) = P := by
  ext <;> simp

/-- `affineReflectY p` maps `belowGraph g` onto `aboveGraph (fun x ↦ -g x - 1)`. -/
theorem image_affineReflectY_belowGraph {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (belowGraph g).image (affineReflectY p) = aboveGraph fun x ↦ -g x - 1 := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_belowGraph, mem_aboveGraph, affineReflectY_apply, Prod.mk.injEq]
  refine ⟨fun ⟨⟨x', y'⟩, hy', hx, hy⟩ ↦ hx ▸ hy ▸ (lm_equiv_ineq y' (g x')).mp hy', fun hy ↦ ?_⟩
  refine ⟨(x, -y - 1), ?_, rfl, by ring⟩
  have h := (lm_equiv_ineq (-y - 1) (g x)).mpr
  have hneg : -(-y - 1) - 1 = y := by ring
  rw [hneg] at h; exact h hy

/-- `affineReflectY p` maps `belowOrOnGraph g` onto `aboveOrOnGraph (fun x ↦ -g x - 1)`. -/
theorem image_affineReflectY_belowOrOnGraph {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (belowOrOnGraph g).image (affineReflectY p) = aboveOrOnGraph fun x ↦ -g x - 1 := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, mem_belowOrOnGraph, mem_aboveOrOnGraph, affineReflectY_apply,
    Prod.mk.injEq]
  refine ⟨fun ⟨⟨x', y'⟩, hy', hx, hy⟩ ↦ hx ▸ hy ▸ (lm_equiv_le y' (g x')).mp hy', fun hy ↦ ?_⟩
  refine ⟨(x, -y - 1), ?_, rfl, by ring⟩
  have h := (lm_equiv_le (-y - 1) (g x)).mpr
  have hneg : -(-y - 1) - 1 = y := by ring
  rw [hneg] at h; exact h hy

/-- `affineReflectY p` maps `belowParabola (-α) 0 (-γ - 1)` onto `aboveParabola α 0 γ`. -/
theorem image_affineReflectY_belowParabola {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    (belowParabola (-α) 0 (-γ - 1)).image (affineReflectY p) = aboveParabola α 0 γ := by
  have h := image_affineReflectY_belowGraph (p := p) (fun x ↦ (-α) * x ^ 2 + 0 * x + (-γ - 1))
  have hfn : (fun x : ZMod p ↦ -((-α) * x ^ 2 + 0 * x + (-γ - 1)) - 1) =
      (fun x : ZMod p ↦ α * x ^ 2 + 0 * x + γ) := by ext x; ring
  rw [hfn] at h; exact h

/-- `belowOrOnParabola α 0 γ` is the complement in `(ZMod p)²` of the `affineReflectY p`-image
of `belowParabola (-α) 0 (-γ - 1)`. -/
theorem belowOrOnParabola_eq_compl_image_belowParabola {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    belowOrOnParabola α 0 γ =
      Finset.univ \ (belowParabola (-α) 0 (-γ - 1)).image (affineReflectY p) := by
  rw [image_affineReflectY_belowParabola]; ext P
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_belowOrOnParabola, mem_aboveParabola]
  omega

private lemma dirPoint_none_eq_mk {p : ℕ} [Fact p.Prime] :
    dirPoint (none : Option (ZMod p)) =
      Projectivization.mk (ZMod p) ![0, 1, 0] (by intro h; have := congr_fun h 1; simp at this) :=
  rfl

private lemma dirPoint_some_eq_mk {p : ℕ} [Fact p.Prime] (d : ZMod p) :
    dirPoint (some d) =
      Projectivization.mk (ZMod p) ![1, d, 0] (by intro h; have := congr_fun h 0; simp at this) :=
  rfl

private lemma embedAG2Point_eq_mk {p : ℕ} [Fact p.Prime] (P : ZMod p × ZMod p) :
    embedAG2Point P =
      Projectivization.mk (ZMod p) ![P.1, P.2, 1]
        (by intro h; have := congr_fun h 2; simp at this) :=
  rfl

private lemma mem_embedAG2Set_iff {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    (Q : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    Q ∈ embedAG2Set S ↔ ∃ P ∈ S, embedAG2Point P = Q := by
  constructor
  · intro hQ
    rcases point_eq_dirPoint_or_embedAG2Point Q with ⟨d, rfl⟩ | ⟨P, rfl⟩
    · exfalso
      have h0 :=
        card_projLine_inter_embedAG2Set_lineInf (1 : ZMod p) (Or.inr (Or.inr one_ne_zero)) S
      have hmem : dirPoint d ∈
          (projLine 0 0 1 (Or.inr (Or.inr one_ne_zero))) ∩ embedAG2Set S := by
        refine Finset.mem_inter.mpr ⟨?_, hQ⟩
        cases d with
        | none => rw [dirPoint_none_mem_projLine_iff]
        | some m => rw [dirPoint_some_mem_projLine_iff]; ring
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · exact ⟨P, (mem_embedAG2Set S P).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact (mem_embedAG2Set S P).mpr hP

private def reflectYMatrix (p : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1]]

private def reflectYGL (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod p) where
  val := reflectYMatrix p
  inv := reflectYMatrix p
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [reflectYMatrix]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [reflectYMatrix]

private def reflectYPGL (p : ℕ) : PGL(3, ZMod p) :=
  Matrix.ProjGenLinGroup.mk (reflectYGL p)

private lemma pglAct_reflectY_embed {p : ℕ} [Fact p.Prime] (P : ZMod p × ZMod p) :
    pglAct (reflectYPGL p) (embedAG2Point P) = embedAG2Point (affineReflectY p P) := by
  dsimp only [reflectYPGL]
  rw [embedAG2Point_eq_mk, embedAG2Point_eq_mk, affineReflectY_apply, pglAct_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;>
    simp [reflectYGL, reflectYMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg]

private lemma pglAct_reflectY_dirPoint_none {p : ℕ} [Fact p.Prime] :
    pglAct (reflectYPGL p) (dirPoint none) = dirPoint none := by
  dsimp only [reflectYPGL]
  rw [dirPoint_none_eq_mk, pglAct_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨-1, ?_⟩
  ext i
  fin_cases i <;>
    simp [reflectYGL, reflectYMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pglAct_reflectY_dirPoint_some {p : ℕ} [Fact p.Prime] (d : ZMod p) :
    pglAct (reflectYPGL p) (dirPoint (some d)) = dirPoint (some (-d)) := by
  dsimp only [reflectYPGL]
  rw [dirPoint_some_eq_mk, dirPoint_some_eq_mk, pglAct_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;>
    simp [reflectYGL, reflectYMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma reflectYPGL_mul_self {p : ℕ} :
    reflectYPGL p * reflectYPGL p = 1 := by
  dsimp only [reflectYPGL]
  rw [← map_mul, ← map_one Matrix.ProjGenLinGroup.mk]
  congr 1
  ext i j
  rw [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [reflectYGL, reflectYMatrix]

private lemma lineCardSet_image_of_pglAct {p : ℕ} [Fact p.Prime]
    {S T : Finset (ZMod p × ZMod p)} {g : PGL(3, ZMod p)}
    (hg : (embedAG2Set S).image (pglAct g) = embedAG2Set T)
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    lineCardSet T (pglAct g P) = lineCardSet S P := by
  classical
  have hstep : ∀ (h : PGL(3, ZMod p)) (U V : Finset (ZMod p × ZMod p)),
      (embedAG2Set U).image (pglAct h) = embedAG2Set V →
      ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
        lineCardSet U Q ⊆ lineCardSet V (pglAct h Q) := by
    intro h U V huv Q k hk
    rw [mem_lineCardSet_iff] at hk ⊢
    obtain ⟨a, b, c, habc, hQ, hcard⟩ := hk
    obtain ⟨a', b', c', habc', himg⟩ := image_projLine_pglAct h a b c habc
    refine ⟨a', b', c', habc', ?_, ?_⟩
    · rw [← himg]; exact Finset.mem_image.mpr ⟨Q, hQ, rfl⟩
    · have hinter : (projLine a' b' c' habc') ∩ embedAG2Set V =
          ((projLine a b c habc) ∩ embedAG2Set U).image (pglAct h) := by
        rw [← himg, ← huv]
        ext R
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨R₁, hR₁, hR_eq1⟩, ⟨R₂, hR₂, hR_eq2⟩⟩
          have hR12 : R₁ = R₂ := (pglAct_bijective h).1 (hR_eq1.trans hR_eq2.symm)
          subst hR12
          exact ⟨R₁, ⟨hR₁, hR₂⟩, hR_eq1⟩
        · rintro ⟨R₁, ⟨hR₁, hR₂⟩, rfl⟩
          exact ⟨⟨R₁, hR₁, rfl⟩, ⟨R₁, hR₂, rfl⟩⟩
      rw [hinter, Finset.card_image_of_injective _ (pglAct_bijective h).1, hcard]
  refine Finset.Subset.antisymm ?_ (hstep g S T hg P)
  have himg_inv : (embedAG2Set T).image (pglAct g⁻¹) = embedAG2Set S := by
    rw [← hg, Finset.image_image]
    ext R; simp [← pglAct_mul]
  have hback := hstep g⁻¹ T S himg_inv (pglAct g P)
  rwa [← pglAct_mul, inv_mul_cancel, pglAct_one] at hback

private lemma lineCardSet_image_affineReflectY {p : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p × ZMod p)) (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    lineCardSet (T.image (affineReflectY p)) P = lineCardSet T (pglAct (reflectYPGL p) P) := by
  classical
  have himg : (embedAG2Set T).image (pglAct (reflectYPGL p)) =
      embedAG2Set (T.image (affineReflectY p)) := by
    ext R
    simp only [Finset.mem_image, mem_embedAG2Set_iff]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨affineReflectY p W, ⟨W, hW, rfl⟩, (pglAct_reflectY_embed W).symm⟩
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨embedAG2Point W, ⟨W, hW, rfl⟩, pglAct_reflectY_embed W⟩
  have h := lineCardSet_image_of_pglAct himg (pglAct (reflectYPGL p) P)
  rw [← pglAct_mul, reflectYPGL_mul_self, pglAct_one] at h
  exact h

private lemma card_projLine_inter_compl {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (T : Finset (ZMod p × ZMod p)) :
    ((projLine a b c habc) ∩ embedAG2Set (Finset.univ \ T)).card +
      ((projLine a b c habc) ∩ embedAG2Set T).card = p := by
  rw [card_projLine_inter_embedAG2Set, card_projLine_inter_embedAG2Set]
  have hunion :
      (Finset.univ \ T).filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0) ∪
      T.filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0) =
      Finset.univ.filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0) := by
    ext P; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint
      ((Finset.univ \ T).filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0))
      (T.filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0)) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP1).1).2 (Finset.mem_filter.mp hP2).1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
    have hline : Finset.univ.filter (fun P : ZMod p × ZMod p ↦ a * P.1 + 0 * P.2 + c = 0) =
        affineLine none (c * a⁻¹) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_affineLine_none, zero_mul,
        add_zero]
      constructor
      · intro h
        calc P.1 + c * a⁻¹ = (a * P.1 + c) * a⁻¹ := by
              rw [add_mul, mul_comm a P.1, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = 0 := by rw [h, zero_mul]
      · intro h
        calc a * P.1 + c = a * (P.1 + c * a⁻¹) := by
              rw [mul_add, ← mul_assoc, mul_comm a c, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = 0 := by rw [h, mul_zero]
    rw [hline, card_affineLine, ZMod.card]
  · have hline : Finset.univ.filter (fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0) =
        affineLine (some (-a * b⁻¹)) (-c * b⁻¹) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_affineLine_some]
      constructor
      · intro h
        calc P.2 = (b * P.2) * b⁻¹ := by
              rw [mul_comm b P.2, mul_assoc, mul_inv_cancel₀ hb, mul_one]
          _ = (-a * P.1 - c) * b⁻¹ := by congr 1; linear_combination h
          _ = (-a * b⁻¹) * P.1 + -c * b⁻¹ := by ring
      · intro h
        calc a * P.1 + b * P.2 + c
            = a * P.1 + b * ((-a * b⁻¹) * P.1 + -c * b⁻¹) + c := by rw [h]
          _ = a * P.1 - (b * b⁻¹) * (a * P.1 + c) + c := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hb]; ring
    rw [hline, card_affineLine, ZMod.card]

private lemma lineCardSet_compl_subset {p : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p × ZMod p)) (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    lineCardSet (Finset.univ \ T) P ⊆ insert 0 ((lineCardSet T P).image (fun k ↦ p - k)) := by
  intro k hk
  rw [mem_lineCardSet_iff] at hk
  obtain ⟨a, b, c, habc, hP, hcard⟩ := hk
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    rw [card_projLine_inter_embedAG2Set_lineInf] at hcard
    subst hcard; exact Finset.mem_insert_self _ _
  · have hab' : a ≠ 0 ∨ b ≠ 0 := by tauto
    have hsum := card_projLine_inter_compl a b c hab' habc T
    rw [hcard] at hsum
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨((projLine a b c habc) ∩ embedAG2Set T).card, ?_, by omega⟩
    rw [mem_lineCardSet_iff]
    exact ⟨a, b, c, habc, hP, rfl⟩

private lemma lineCardSet_compl_embedAG2Point_subset {p : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p × ZMod p)) (x₀ y₀ : ZMod p) :
    lineCardSet (Finset.univ \ T) (embedAG2Point (x₀, y₀)) ⊆
      (lineCardSet T (embedAG2Point (x₀, y₀))).image (fun k ↦ p - k) := by
  intro k hk
  rw [mem_lineCardSet_iff] at hk
  obtain ⟨a, b, c, habc, hP, hcard⟩ := hk
  rw [embedAG2Point_mem_projLine_iff] at hP
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h
    rcases habc with ha | hb | hc
    · exact ha h.1
    · exact hb h.2
    · apply hc; simpa [h.1, h.2] using hP
  have hsum := card_projLine_inter_compl a b c hab' habc T
  rw [hcard] at hsum
  refine Finset.mem_image.mpr ⟨((projLine a b c habc) ∩ embedAG2Set T).card, ?_, by omega⟩
  rw [mem_lineCardSet_iff]
  exact ⟨a, b, c, habc, (embedAG2Point_mem_projLine_iff x₀ y₀ a b c habc).mpr hP, rfl⟩

private lemma card_lineCardSet_belowParabola_dirPoint_some_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) {d : ZMod p} (hd : d ≠ 0) :
    ((lineCardSet (belowParabola α 0 γ) (dirPoint (some d))).card : ℝ) ≤
      Real.sqrt p * Real.log p + 2 := by
  set S := belowParabola α 0 γ
  set img₁ := Finset.univ.image (projFn S (some 1))
  have himg₁_card : (img₁.card : ℝ) ≤ Real.sqrt p * Real.log p + 1 :=
    (projFn_belowParabola_interval hp hα 0 γ one_ne_zero).2.2.2
  have hsub : lineCardSet S (dirPoint (some d)) ⊆ insert 0 img₁ := by
    intro k hk
    rw [mem_lineCardSet_iff] at hk
    obtain ⟨a, b, c, habc, hmem, hcard⟩ := hk
    rw [dirPoint_some_mem_projLine_iff] at hmem
    by_cases hb : b = 0
    · subst hb
      have ha0 : a = 0 := by simpa using hmem
      subst ha0
      rw [card_projLine_inter_embedAG2Set_lineInf] at hcard
      subst hcard; exact Finset.mem_insert_self _ _
    · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero a b c hb] at hcard
      subst hcard
      have ha_eq : -a = b * d := by linear_combination -hmem
      have hslope : -a * b⁻¹ = d := by
        calc -a * b⁻¹ = (b * d) * b⁻¹ := by rw [ha_eq]
          _ = (b * b⁻¹) * d := by ring
          _ = d := by rw [mul_inv_cancel₀ hb, one_mul]
      rw [hslope, projFn_belowParabola_cyclic_shift hp hα 0 γ hd]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  have hle : (lineCardSet S (dirPoint (some d))).card ≤ img₁.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hleR : ((lineCardSet S (dirPoint (some d))).card : ℝ) ≤ (img₁.card : ℝ) + 1 := by
    exact_mod_cast hle
  linarith

/-- For any point `P ∉ {dirPoint (some 0), dirPoint none}`, the lines through `P` meet
`embedAG2Set (belowOrOnParabola α 0 γ)` in at most `√p ln p + 3` distinct sizes. -/
theorem card_lineCardSet_belowOrOnParabola_le_of_ne_dirPoint_zero_none {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) {P : ℙ (ZMod p) (Fin 3 → ZMod p)}
    (hP0 : P ≠ dirPoint (some 0)) (hPinf : P ≠ dirPoint none) :
    ((lineCardSet (belowOrOnParabola α 0 γ) P).card : ℝ) ≤ Real.sqrt p * Real.log p + 3 := by
  have hα' : -α ≠ 0 := neg_ne_zero.mpr hα
  rw [belowOrOnParabola_eq_compl_image_belowParabola]
  set T := (belowParabola (-α) 0 (-γ - 1)).image (affineReflectY p)
  rcases point_eq_dirPoint_or_embedAG2Point P with ⟨d, rfl⟩ | ⟨⟨x₀, y₀⟩, rfl⟩
  · rcases d with _ | d
    · exact absurd rfl hPinf
    · have hd0 : d ≠ 0 := fun h ↦ hP0 (congrArg (dirPoint ∘ some) h)
      have hcard1 : (lineCardSet (Finset.univ \ T) (dirPoint (some d))).card ≤
          (lineCardSet T (dirPoint (some d))).card + 1 :=
        (Finset.card_le_card (lineCardSet_compl_subset T _)).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      rw [lineCardSet_image_affineReflectY, pglAct_reflectY_dirPoint_some] at hcard1
      have hbound := card_lineCardSet_belowParabola_dirPoint_some_le hp hα' (-γ - 1)
        (neg_ne_zero.mpr hd0)
      have hcardR : ((lineCardSet (Finset.univ \ T) (dirPoint (some d))).card : ℝ) ≤
          ((lineCardSet (belowParabola (-α) 0 (-γ - 1)) (dirPoint (some (-d)))).card : ℝ) + 1 := by
        exact_mod_cast hcard1
      linarith
  · have hcard1 : (lineCardSet (Finset.univ \ T) (embedAG2Point (x₀, y₀))).card ≤
        (lineCardSet T (embedAG2Point (x₀, y₀))).card :=
      (Finset.card_le_card (lineCardSet_compl_embedAG2Point_subset T x₀ y₀)).trans
        Finset.card_image_le
    rw [lineCardSet_image_affineReflectY, pglAct_reflectY_embed, affineReflectY_apply] at hcard1
    have hne0 : embedAG2Point (x₀, -y₀ - 1) ≠ dirPoint (some 0) := by
      intro h
      rw [embedAG2Point_eq_mk, dirPoint_some_eq_mk, Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨u, hu⟩ := h
      have h2 := congr_fun hu 2
      simp at h2
    have hneinf : embedAG2Point (x₀, -y₀ - 1) ≠ dirPoint none := by
      intro h
      rw [embedAG2Point_eq_mk, dirPoint_none_eq_mk, Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨u, hu⟩ := h
      have h2 := congr_fun hu 2
      simp at h2
    have hbound := card_lineCardSet_le_of_ne_dirPoint_zero_none hp hα' (-γ - 1) hne0 hneinf
    have hcardR : ((lineCardSet (Finset.univ \ T) (embedAG2Point (x₀, y₀))).card : ℝ) ≤
        ((lineCardSet (belowParabola (-α) 0 (-γ - 1))
          (embedAG2Point (x₀, -y₀ - 1))).card : ℝ) := by
      exact_mod_cast hcard1
    linarith

private def quadImgClass {p : ℕ} [Fact p.Prime] (α γ : ZMod p) : Finset (ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ α * x ^ 2 + γ

private lemma quadImgClass_eq_image_squares {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    quadImgClass α γ = (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s + γ) := by
  ext y
  simp only [quadImgClass, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_nonZeroSquares]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ^ 2 = 0
    · exact ⟨0, Or.inl rfl, by rw [hx, mul_zero]⟩
    · exact ⟨x ^ 2, Or.inr ⟨hx, x, sq x⟩, rfl⟩
  · rintro ⟨s, rfl | ⟨_, r, rfl⟩, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by ring⟩

private lemma card_quadImgClass {p : ℕ} [Fact p.Prime] (hp : 2 < p) {α : ZMod p} (hα : α ≠ 0)
    (γ : ZMod p) :
    (quadImgClass α γ).card = (p + 1) / 2 := by
  rw [quadImgClass_eq_image_squares, Finset.card_image_of_injective _ (fun s₁ s₂ h ↦
    mul_left_cancel₀ hα (add_right_cancel h)), Finset.card_insert_of_notMem,
    card_nonZeroSquares p hp]
  · have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    omega
  · simp [mem_nonZeroSquares]

private lemma nu_add_one_mem_lineCardSet_belowOrOnParabola_none {p : ℕ} [Fact p.Prime]
    (α γ z : ZMod p) (hz : z ∈ quadImgClass α γ) :
    nu p z + 1 ∈ lineCardSet (belowOrOnParabola α 0 γ) (dirPoint none) := by
  rw [quadImgClass, Finset.mem_image] at hz
  obtain ⟨x, _, rfl⟩ := hz
  rw [mem_lineCardSet_iff]
  refine ⟨1, 0, -x, Or.inl one_ne_zero, (dirPoint_none_mem_projLine_iff 1 0 (-x) _).mpr rfl, ?_⟩
  rw [card_projLine_inter_embedAG2Set_of_b_eq_zero 1 (-x) one_ne_zero, inv_one, mul_one]
  exact (projFn_belowOrOnGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) (-x)).trans
    (congr_arg (fun w ↦ nu p w + 1) (by ring))

/-- The lines through `dirPoint none` (`(∞)`) intersect `embedAG2Set (belowOrOnParabola α 0 γ)`
in at least `(p + 1) / 2` distinct sizes. -/
theorem card_lineCardSet_belowOrOnParabola_dirPoint_none_ge {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    (p + 1) / 2 ≤ (lineCardSet (belowOrOnParabola α 0 γ) (dirPoint none)).card := by
  have hinj : Function.Injective (fun z : ZMod p ↦ nu p z + 1) := fun x y h ↦
    ZMod.val_injective p (Nat.add_right_cancel h)
  calc (p + 1) / 2 = (quadImgClass α γ).card := (card_quadImgClass hp hα γ).symm
    _ = ((quadImgClass α γ).image (fun z ↦ nu p z + 1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (lineCardSet (belowOrOnParabola α 0 γ) (dirPoint none)).card :=
        Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
          exact nu_add_one_mem_lineCardSet_belowOrOnParabola_none α γ z hz

private lemma zmod_val_neg_one_class {p : ℕ} [Fact p.Prime] : (-1 : ZMod p).val = p - 1 := by
  rw [← nu_def, nu_neg p one_ne_zero, nu_one p (Fact.out : p.Prime).one_lt]

/-- For `p ≥ 97`, `consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) ≥ 23`. -/
theorem consecutiveCount_belowOrOnParabola_dirPoint_none_ge {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    23 ≤ consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) := by
  have hp2 : 2 < p := by omega
  have hquad := quadratic_image_consecutive_pairs hp2 α 0 γ hα
  dsimp only at hquad
  set f : Polynomial (ZMod p) :=
    Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C γ
  set imf : Finset (ZMod p) := Finset.univ.image fun x ↦ f.eval x
  have himf_eq : imf = quadImgClass α γ := by
    ext z
    simp only [imf, quadImgClass, f, Finset.mem_image, Finset.mem_univ, true_and,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, zero_mul, add_zero]
  let pairs := (imf ×ˢ imf).filter fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2
  have hsub : pairs.image (fun ab ↦ nu p ab.1 + 1) ⊆
      (lineCardSet (belowOrOnParabola α 0 γ) (dirPoint none)).filter fun k ↦
        k + 1 ∈ lineCardSet (belowOrOnParabola α 0 γ) (dirPoint none) := by
    intro k hk; rw [Finset.mem_image] at hk; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_product, himf_eq] at hab; dsimp only at hab
    rcases hab with ⟨⟨ha, hb⟩, hbeq, hb0⟩
    have ha_ne_neg1 : a ≠ -1 := fun h1 ↦ hb0 (by rw [hbeq, h1, neg_add_cancel])
    have haval : a.val ≠ p - 1 := fun hv ↦
      ha_ne_neg1 (ZMod.val_injective p (by rw [zmod_val_neg_one_class]; exact hv))
    have halt : a.val < p := ZMod.val_lt a
    have hsucc : nu p b + 1 = (nu p a + 1) + 1 := by
      rw [hbeq]; simp only [nu_def]
      rw [ZMod.val_add, ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
    exact Finset.mem_filter.mpr
      ⟨nu_add_one_mem_lineCardSet_belowOrOnParabola_none α γ a ha,
       hsucc ▸ nu_add_one_mem_lineCardSet_belowOrOnParabola_none α γ b hb⟩
  have hinj : Set.InjOn (fun ab : ZMod p × ZMod p ↦ nu p ab.1 + 1)
      (pairs : Set (ZMod p × ZMod p)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; dsimp only at h h₁ h₂
    have ha : a₁ = a₂ := ZMod.val_injective p (Nat.add_right_cancel h)
    exact Prod.ext ha (h₁.2.1.trans (ha ▸ h₂.2.1.symm))
  have hcard_le : pairs.card ≤ consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have hcardR : (23 : ℝ) ≤
      (consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) : ℝ) := by
    have hpR : (97 : ℝ) ≤ p := by exact_mod_cast hp
    have hleR : (pairs.card : ℝ) ≤
        (consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    linarith
  exact_mod_cast hcardR

private lemma lineCardSet_belowOrOnParabola_dirPoint_some_zero_eq {p : ℕ} [Fact p.Prime]
    (α γ : ZMod p) :
    let L₀ := lineCardSet (belowParabola (-α) 0 (-γ - 1)) (dirPoint (some 0))
    lineCardSet (belowOrOnParabola α 0 γ) (dirPoint (some 0)) =
      insert 0 (L₀.image (fun k ↦ p - k)) ∧
    ∀ k ∈ L₀, k ≤ p := by
  intro L₀
  set S₀ := belowParabola (-α) 0 (-γ - 1)
  set T := S₀.image (affineReflectY p)
  have hS_eq : belowOrOnParabola α 0 γ = Finset.univ \ T :=
    belowOrOnParabola_eq_compl_image_belowParabola α γ
  have hLT : lineCardSet T (dirPoint (some 0)) = L₀ := by
    dsimp only [T, L₀]
    rw [lineCardSet_image_affineReflectY, pglAct_reflectY_dirPoint_some, neg_zero]
  have hle_p : ∀ k ∈ L₀, k ≤ p := by
    intro k hk; dsimp only [L₀] at hk; rw [mem_lineCardSet_iff] at hk
    obtain ⟨a, b, c, habc, _, rfl⟩ := hk
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩; rw [card_projLine_inter_embedAG2Set_lineInf]; exact Nat.zero_le p
    · have hab' : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hsum := card_projLine_inter_compl a b c hab' habc S₀; dsimp only [S₀] at hsum; omega
  refine ⟨Finset.Subset.antisymm (hS_eq ▸ hLT ▸ lineCardSet_compl_subset T _) ?_, hle_p⟩
  intro m hm; rw [hS_eq]
  rcases Finset.mem_insert.mp hm with rfl | hm2
  · rw [mem_lineCardSet_iff]
    exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero),
      (dirPoint_some_mem_projLine_iff 0 0 0 1 (Or.inr (Or.inr one_ne_zero))).mpr (by ring),
      card_projLine_inter_embedAG2Set_lineInf 1 _ _⟩
  · rcases Finset.mem_image.mp hm2 with ⟨k, hk, rfl⟩
    rw [← hLT, mem_lineCardSet_iff] at hk
    obtain ⟨a, b, c, habc, hP, rfl⟩ := hk
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      rw [card_projLine_inter_embedAG2Set_lineInf, Nat.sub_zero, mem_lineCardSet_iff]
      refine ⟨0, -1, 0, Or.inr (Or.inl (neg_ne_zero.mpr one_ne_zero)),
        (dirPoint_some_mem_projLine_iff 0 0 (-1) 0
          (Or.inr (Or.inl (neg_ne_zero.mpr one_ne_zero)))).mpr (by ring), ?_⟩
      rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 (-1) 0 (neg_ne_zero.mpr one_ne_zero),
        projFn_some]
      trans (Finset.univ : Finset (ZMod p)).card
      · congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_zero, zero_mul, zero_add,
          Finset.mem_sdiff, Finset.mem_image, T, affineReflectY_apply, Prod.mk.injEq, iff_true]
        rintro ⟨⟨x', y'⟩, hxy, rfl, hy0⟩
        have hy_neg1 : y' = -1 := by linear_combination -hy0
        rw [hy_neg1, mem_belowParabola, nu_def, zmod_val_neg_one_class] at hxy
        dsimp only at hxy
        have hlt : nu p ((-α) * x' ^ 2 + 0 * x' + (-γ - 1)) < p := nu_lt p _
        omega
      · rw [Finset.card_univ, ZMod.card]
    · have hab' : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hsum := card_projLine_inter_compl a b c hab' habc T
      rw [mem_lineCardSet_iff]; exact ⟨a, b, c, habc, hP, by omega⟩

/-- The lines through `dirPoint (some 0)` (`(0)`) intersect `embedAG2Set (belowOrOnParabola α 0 γ)`
in at least `(p + 1) / 2` distinct sizes. -/
theorem card_lineCardSet_belowOrOnParabola_dirPoint_some_zero_ge {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    (p + 1) / 2 ≤ (lineCardSet (belowOrOnParabola α 0 γ) (dirPoint (some 0))).card := by
  obtain ⟨hL_eq, hle_p⟩ := lineCardSet_belowOrOnParabola_dirPoint_some_zero_eq α γ
  set L₀ := lineCardSet (belowParabola (-α) 0 (-γ - 1)) (dirPoint (some 0))
  have hinj : Set.InjOn (fun k ↦ p - k) (L₀ : Set ℕ) := fun k₁ hk₁ k₂ hk₂ h ↦ by
    dsimp only at h; have h1 := hle_p k₁ hk₁; have h2 := hle_p k₂ hk₂; omega
  calc (p + 1) / 2 ≤ L₀.card :=
        card_lineCardSet_dirPoint_some_zero_ge hp (neg_ne_zero.mpr hα) (-γ - 1)
    _ = (L₀.image (fun k ↦ p - k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (lineCardSet (belowOrOnParabola α 0 γ) (dirPoint (some 0))).card :=
        Finset.card_le_card (hL_eq ▸ Finset.subset_insert _ _)

/-- For every odd prime `p > 2`,
`consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint (some 0)) ≤ 1`. -/
theorem consecutiveCount_belowOrOnParabola_dirPoint_some_zero_le_one {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint (some 0)) ≤ 1 := by
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  obtain ⟨hL_eq, hle_p⟩ := lineCardSet_belowOrOnParabola_dirPoint_some_zero_eq α γ
  set L₀ := lineCardSet (belowParabola (-α) 0 (-γ - 1)) (dirPoint (some 0))
  set L := lineCardSet (belowOrOnParabola α 0 γ) (dirPoint (some 0))
  let f : ZMod p → ZMod p := fun x ↦ (-α) * x ^ 2 + (-γ - 1)
  have hf_even : ∀ x : ZMod p, f (-x) = f x := fun x ↦ by dsimp [f]; ring
  have hpm1_parity : p - 1 ∈ L₀ → ∀ k ∈ L₀, k = p ∨ k % 2 = 0 := by
    intro hpm1 k hk
    have hy0_uniq : ∃ y₀ : ZMod p, ∀ x : ZMod p, nu p (f x) ≤ nu p y₀ ↔ x = 0 := by
      dsimp only [L₀] at hpm1; rw [mem_lineCardSet_iff] at hpm1
      obtain ⟨a, b, c, habc, hmem, hcard⟩ := hpm1
      rw [dirPoint_some_mem_projLine_iff] at hmem
      have ha0 : a = 0 := by simpa using hmem
      subst ha0
      by_cases hb : b = 0
      · subst hb; rw [card_projLine_inter_embedAG2Set_lineInf] at hcard; omega
      · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 b c hb, projFn_some] at hcard
        simp only [neg_zero, zero_mul, zero_add, mem_belowParabola, add_zero] at hcard
        refine ⟨-c * b⁻¹, fun x ↦ ?_⟩
        set y₀ := -c * b⁻¹
        let F₀ := Finset.univ.filter fun z : ZMod p ↦ nu p (f z) ≤ nu p y₀
        have hF0_card : F₀.card = 1 := by
          have hdisj : Disjoint F₀
              (Finset.univ.filter fun z : ZMod p ↦ nu p y₀ < nu p (f z)) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2; omega
          have hunion : F₀ ∪ (Finset.univ.filter fun z : ZMod p ↦ nu p y₀ < nu p (f z)) =
              Finset.univ := by
            ext z; simp only [F₀, f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; omega
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, ZMod.card, hcard] at hsum; omega
        obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hF0_card
        have hz0_zero : z₀ = 0 := by
          by_contra hz0_ne
          have hz₀_mem : z₀ ∈ F₀ := hz₀ ▸ Finset.mem_singleton_self _
          have hneg_mem : -z₀ ∈ F₀ := by
            simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and, hf_even] at hz₀_mem ⊢
            exact hz₀_mem
          rw [hz₀, Finset.mem_singleton] at hneg_mem
          have h2z : (2 : ZMod p) * z₀ = 0 := by linear_combination -hneg_mem
          have h2 : (2 : ZMod p) ≠ 0 := by
            intro h; have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
            rw [ZMod.natCast_eq_zero_iff] at hcast
            exact Nat.not_dvd_of_pos_of_lt two_pos hp hcast
          exact hz0_ne ((mul_eq_zero.mp h2z).resolve_left h2)
        subst hz0_zero
        simpa [F₀] using (show x ∈ F₀ ↔ x = 0 by rw [hz₀, Finset.mem_singleton])
    obtain ⟨y₀, hy₀⟩ := hy0_uniq
    dsimp only [L₀] at hk; rw [mem_lineCardSet_iff] at hk
    obtain ⟨a, b, c, habc, hmem, rfl⟩ := hk
    rw [dirPoint_some_mem_projLine_iff] at hmem
    have ha0 : a = 0 := by simpa using hmem
    subst ha0
    by_cases hb : b = 0
    · subst hb; rw [card_projLine_inter_embedAG2Set_lineInf]; exact Or.inr (by norm_num)
    · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 b c hb, projFn_some]
      simp only [neg_zero, zero_mul, zero_add, mem_belowParabola, add_zero]
      set y := -c * b⁻¹
      let Sx := Finset.univ.filter fun x : ZMod p ↦ nu p y < nu p (f x)
      change Sx.card = p ∨ Sx.card % 2 = 0
      by_cases hyf0 : nu p y < nu p (f 0)
      · left
        have huniv : Sx = Finset.univ := by
          ext x; simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases hx0 : x = 0
          · subst hx0; exact hyf0
          · have hgt : ¬ (nu p (f x) ≤ nu p y₀) := fun h ↦ hx0 ((hy₀ x).mp h)
            have h0le : nu p (f 0) ≤ nu p y₀ := (hy₀ 0).mpr rfl
            omega
        rw [huniv, Finset.card_univ, ZMod.card]
      · right
        let SxPos := Sx.filter fun x : ZMod p ↦ x.val ≤ p / 2
        have hunion_Sx : Sx = SxPos ∪ SxPos.image (- ·) := by
          ext x
          simp only [SxPos, Sx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          constructor
          · intro hx
            have hx0 : x ≠ 0 := by rintro rfl; exact hyf0 hx
            have hx_neg : nu p y < nu p (f (-x)) := by
              have hfeq : f (-x) = f x := hf_even x; rw [hfeq]; exact hx
            by_cases hle : x.val ≤ p / 2
            · exact Or.inl ⟨hx, hle⟩
            · refine Or.inr ⟨-x, ⟨hx_neg, ?_⟩, neg_neg x⟩
              have hval_neg : (-x).val = p - x.val := by rw [← nu_def, nu_neg p hx0, nu_def]
              omega
          · rintro (⟨hx, _⟩ | ⟨z, ⟨hz, _⟩, rfl⟩)
            · exact hx
            · have hfeq : f (-z) = f z := hf_even z; rw [hfeq]; exact hz
        have hdisj_Sx : Disjoint SxPos (SxPos.image (- ·)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_filter.mp hx1 with ⟨_, hxle⟩
          rcases Finset.mem_image.mp hx2 with ⟨z, hz, rfl⟩
          rcases Finset.mem_filter.mp hz with ⟨hzS, hzle⟩
          have hz0 : z ≠ 0 := by rintro rfl; exact hyf0 (Finset.mem_filter.mp hzS).2
          have hval_neg : (-z).val = p - z.val := by rw [← nu_def, nu_neg p hz0, nu_def]
          omega
        rw [hunion_Sx, Finset.card_union_of_disjoint hdisj_Sx,
          Finset.card_image_of_injective _ neg_injective]
        omega
  by_cases hpm1 : p - 1 ∈ L₀
  · have hodd : ∀ c ∈ L, c = 0 ∨ c % 2 = 1 := by
      intro c hc; rw [hL_eq, Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl rfl
      · rcases hpm1_parity hpm1 k hk with hkp | heven
        · rw [hkp]; exact Or.inl (Nat.sub_self p)
        · have hkle := hle_p k hk; exact Or.inr (by omega)
    have hsub0 : (L.filter fun c ↦ c + 1 ∈ L) ⊆ {0} := by
      intro c hc; rw [Finset.mem_filter] at hc; rw [Finset.mem_singleton]
      rcases hodd c hc.1 with rfl | hc_odd
      · rfl
      · rcases hodd (c + 1) hc.2 with h0 | hc1_odd <;> omega
    exact (Finset.card_le_card hsub0).trans (Finset.card_singleton _).le
  · have hsub_pos : (L.filter fun c ↦ c + 1 ∈ L) ⊆
        (L₀.filter fun m ↦ m + 1 ∈ L₀).image (fun m ↦ p - (m + 1)) := by
      intro c hc; rw [Finset.mem_filter] at hc
      have hcL := hc.1; have hc1L := hc.2
      rw [hL_eq, Finset.mem_insert, Finset.mem_image] at hcL hc1L
      rcases hc1L with h0 | ⟨k, hk, hc1k⟩
      · omega
      · have hkle := hle_p k hk
        have hc_ne0 : c ≠ 0 := by
          rintro rfl; exact hpm1 ((show k = p - 1 by omega) ▸ hk)
        rcases hcL with rfl | ⟨k', hk', hck'⟩
        · exact absurd rfl hc_ne0
        · have hk'le := hle_p k' hk'
          have hk'eq : k' = k + 1 := by omega
          subst hk'eq
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hk'⟩, by omega⟩
    calc (L.filter fun c ↦ c + 1 ∈ L).card
        ≤ ((L₀.filter fun m ↦ m + 1 ∈ L₀).image (fun m ↦ p - (m + 1))).card :=
          Finset.card_le_card hsub_pos
      _ ≤ (L₀.filter fun m ↦ m + 1 ∈ L₀).card := Finset.card_image_le
      _ ≤ 1 := consecutiveCount_dirPoint_some_zero_le_one hp (neg_ne_zero.mpr hα) (-γ - 1)

private lemma unique_high_spectrum_of_bounds {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    (S : Finset (ZMod p × ZMod p))
    (h0_ge : (p + 1) / 2 ≤ (lineCardSet S (dirPoint (some 0))).card)
    (hinf_ge : (p + 1) / 2 ≤ (lineCardSet S (dirPoint none)).card)
    (hother : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      Q ≠ dirPoint (some 0) → Q ≠ dirPoint none →
        ((lineCardSet S Q).card : ℝ) ≤ Real.sqrt p * Real.log p + 3) :
    ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (p + 1) / 2 ≤ (lineCardSet S Q).card ↔ Q = dirPoint (some 0) ∨ Q = dirPoint none := by
  have hthresh := sqrt_mul_log_add_three_lt hp
  have hhalf : ((p + 1 : ℝ) / 2) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
    have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    rw [Nat.cast_div (by omega : 2 ∣ p + 1) (by norm_num), Nat.cast_add, Nat.cast_one]; norm_num
  intro Q
  refine ⟨fun hQ ↦ ?_, fun hQ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have hle := hother Q hnot.1 hnot.2
    have hge : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((lineCardSet S Q).card : ℝ) := Nat.cast_le.mpr hQ
    linarith
  · rcases hQ with rfl | rfl
    · exact h0_ge
    · exact hinf_ge

/-- Combined spectral characterization for `belowOrOnParabola α 0 γ` when `p ≥ 97` and `α ≠ 0`:
`dirPoint (some 0)` and `dirPoint none` are the unique two points of `PG(2, p)` with
`≥ (p + 1) / 2` distinct line-intersection numbers with `embedAG2Set (belowOrOnParabola α 0 γ)`,
and are distinguished from each other by consecutive intersection counts (`≤ 1` vs `≥ 23`). -/
theorem belowOrOnParabola_unique_high_spectrum_points {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    ((∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
        (p + 1) / 2 ≤ (lineCardSet (belowOrOnParabola α 0 γ) Q).card ↔
          Q = dirPoint (some 0) ∨ Q = dirPoint none)) ∧
      consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint (some 0)) ≤ 1 ∧
      23 ≤ consecutiveCount (belowOrOnParabola α 0 γ) (dirPoint none) := by
  have hp2 : 2 < p := by omega
  exact ⟨unique_high_spectrum_of_bounds hp _
      (card_lineCardSet_belowOrOnParabola_dirPoint_some_zero_ge hp2 hα γ)
      (card_lineCardSet_belowOrOnParabola_dirPoint_none_ge hp2 hα γ)
      (fun _ h0 hinf ↦ card_lineCardSet_belowOrOnParabola_le_of_ne_dirPoint_zero_none
        hp2 hα γ h0 hinf),
    consecutiveCount_belowOrOnParabola_dirPoint_some_zero_le_one hp2 hα γ,
    consecutiveCount_belowOrOnParabola_dirPoint_none_ge hp hα γ⟩

end ReflectionAndComplement

section AffineClassification

/-- Two finite point sets `S, T ⊆ (ZMod p)²` are affinely equivalent if there exists an affine
equivalence `φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)` with `S.image φ = T`. -/
def AreAffineEquiv {p : ℕ} [Fact p.Prime] (S T : Finset (ZMod p × ZMod p)) : Prop :=
  ∃ φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p), S.image φ = T

/-- Reflexivity of `AreAffineEquiv`. -/
theorem AreAffineEquiv.refl {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p)) :
    AreAffineEquiv S S :=
  ⟨AffineEquiv.refl (ZMod p) (ZMod p × ZMod p), by simp⟩

/-- Symmetry of `AreAffineEquiv`. -/
theorem AreAffineEquiv.symm {p : ℕ} [Fact p.Prime] {S T : Finset (ZMod p × ZMod p)}
    (h : AreAffineEquiv S T) : AreAffineEquiv T S := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, ?_⟩; rw [← hφ, Finset.image_image]; ext P; simp

/-- Transitivity of `AreAffineEquiv`. -/
theorem AreAffineEquiv.trans {p : ℕ} [Fact p.Prime] {S T U : Finset (ZMod p × ZMod p)}
    (h₁ : AreAffineEquiv S T) (h₂ : AreAffineEquiv T U) : AreAffineEquiv S U := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨φ₁.trans φ₂, ?_⟩; rw [← hφ₂, ← hφ₁, Finset.image_image]; rfl

private lemma affineEquiv_coords {p : ℕ} [Fact p.Prime]
    (φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)) :
    ∃ (a b c d e f : ZMod p),
      (∀ P : ZMod p × ZMod p, φ P = (a * P.1 + b * P.2 + c, d * P.1 + e * P.2 + f)) ∧
      (∀ Q : ZMod p × ZMod p,
        ∃ P : ZMod p × ZMod p, a * P.1 + b * P.2 = Q.1 ∧ d * P.1 + e * P.2 = Q.2) := by
  let L := φ.linear; let v₀ := φ (0, 0)
  have hlin_expand : ∀ W : ZMod p × ZMod p, L W = W.1 • L (1, 0) + W.2 • L (0, 1) := by
    intro W
    have hW : W = W.1 • (1, (0 : ZMod p)) + W.2 • ((0 : ZMod p), 1) := by ext <;> simp
    conv_lhs => rw [hW]
    rw [map_add, map_smul, map_smul]
  refine ⟨(L (1, 0)).1, (L (0, 1)).1, v₀.1, (L (1, 0)).2, (L (0, 1)).2, v₀.2, ?_, ?_⟩
  · intro P
    have hmap : φ P = L P + v₀ := by
      have h := φ.map_vadd (0, 0) P
      rw [vadd_eq_add, ← Prod.zero_eq_mk, add_zero, vadd_eq_add] at h
      exact h
    rw [hmap, hlin_expand P]; ext <;> simp [smul_eq_mul] <;> ring
  · intro Q
    have hLP := (hlin_expand (L.symm Q)).symm.trans (L.apply_symm_apply Q)
    refine ⟨L.symm Q, ?_, ?_⟩
    · simpa [smul_eq_mul, mul_comm] using congr_arg Prod.fst hLP
    · simpa [smul_eq_mul, mul_comm] using congr_arg Prod.snd hLP

private lemma exists_pgl_of_affineEquiv {p : ℕ} [Fact p.Prime]
    (φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)) :
    ∃ (g : PGL(3, ZMod p)) (a b c d e f : ZMod p)
      (had : ![a, d, 0] ≠ 0) (hbe : ![b, e, 0] ≠ 0),
      (∀ P : ZMod p × ZMod p, φ P = (a * P.1 + b * P.2 + c, d * P.1 + e * P.2 + f)) ∧
      (∀ P : ZMod p × ZMod p, pglAct g (embedAG2Point P) = embedAG2Point (φ P)) ∧
      pglAct g (dirPoint (some 0)) = Projectivization.mk (ZMod p) ![a, d, 0] had ∧
      pglAct g (dirPoint none) = Projectivization.mk (ZMod p) ![b, e, 0] hbe := by
  obtain ⟨a, b, c, d, e, f, hφ, hsurj⟩ := affineEquiv_coords φ
  obtain ⟨⟨u₁, v₁⟩, hu₁, hv₁⟩ := hsurj (1, 0)
  obtain ⟨⟨u₂, v₂⟩, hu₂, hv₂⟩ := hsurj (0, 1)
  have hdet : a * e - b * d ≠ 0 := by
    intro h0
    have hlin : (a * u₁ + b * v₁) * e - (d * u₁ + e * v₁) * b = (a * e - b * d) * u₁ := by ring
    have hlin2 : (a * u₂ + b * v₂) * d - (d * u₂ + e * v₂) * a = -(a * e - b * d) * v₂ := by ring
    rw [hu₁, hv₁, h0, zero_mul] at hlin; rw [hu₂, hv₂, h0, neg_zero, zero_mul] at hlin2
    have he0 : e = 0 := by simpa using hlin
    have ha0 : a = 0 := by simpa using hlin2
    simp only [ha0, zero_mul, zero_add] at hu₁; simp only [he0, zero_mul, add_zero] at hv₂
    have hb0 : b ≠ 0 := left_ne_zero_of_mul (hu₁ ▸ one_ne_zero)
    have hd0 : d ≠ 0 := left_ne_zero_of_mul (hv₂ ▸ one_ne_zero)
    rw [ha0, he0, zero_mul, zero_sub, neg_eq_zero] at h0; exact mul_ne_zero hb0 hd0 h0
  have had : ![a, d, 0] ≠ 0 := fun h ↦ hdet (by
    have ha0 : a = 0 := by simpa using congr_fun h 0
    have hd0 : d = 0 := by simpa using congr_fun h 1
    rw [ha0, hd0]; ring)
  have hbe : ![b, e, 0] ≠ 0 := fun h ↦ hdet (by
    have hb0 : b = 0 := by simpa using congr_fun h 0
    have he0 : e = 0 := by simpa using congr_fun h 1
    rw [hb0, he0]; ring)
  let detInv : ZMod p := (a * e - b * d)⁻¹
  have hdet_mul : (a * e - b * d) * detInv = 1 := mul_inv_cancel₀ hdet
  let M : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![a, b, c], ![d, e, f], ![0, 0, 1]]
  let Minv : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    ![![e * detInv, -b * detInv, (b * f - c * e) * detInv],
      ![-d * detInv, a * detInv, (c * d - a * f) * detInv],
      ![0, 0, 1]]
  let G : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) :=
    { val := M, inv := Minv
      val_inv := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp only [M, Minv]
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Fin.reduceFinMk, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
            one_ne_zero, Fin.reduceEq, not_false_eq_true]
        all_goals
          first
          | linear_combination hdet_mul
          | linear_combination -c * hdet_mul
          | linear_combination -f * hdet_mul
          | ring
      inv_val := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp only [M, Minv]
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Fin.reduceFinMk, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
            one_ne_zero, Fin.reduceEq, not_false_eq_true]
        all_goals
          first
          | linear_combination hdet_mul
          | ring }
  let g : PGL(3, ZMod p) := Matrix.ProjGenLinGroup.mk G
  have hact_pt : ∀ P : ZMod p × ZMod p, pglAct g (embedAG2Point P) = embedAG2Point (φ P) := by
    intro P
    rw [embedAG2Point_eq_mk, embedAG2Point_eq_mk, pglAct_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩; ext i
    fin_cases i <;> simp [G, M, hφ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hact_0 : pglAct g (dirPoint (some 0)) = Projectivization.mk (ZMod p) ![a, d, 0] had := by
    dsimp only [g]; rw [dirPoint_some_eq_mk, pglAct_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩; ext i
    fin_cases i <;> simp [G, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hact_inf : pglAct g (dirPoint none) = Projectivization.mk (ZMod p) ![b, e, 0] hbe := by
    dsimp only [g]; rw [dirPoint_none_eq_mk, pglAct_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩; ext i
    fin_cases i <;> simp [G, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨g, a, b, c, d, e, f, had, hbe, hφ, hact_pt, hact_0, hact_inf⟩

private lemma lineCardSet_of_affineEquiv {p : ℕ} [Fact p.Prime]
    {S T : Finset (ZMod p × ZMod p)} {φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)}
    (hφ : S.image φ = T) {g : PGL(3, ZMod p)}
    (hg : ∀ P : ZMod p × ZMod p, pglAct g (embedAG2Point P) = embedAG2Point (φ P))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    lineCardSet T (pglAct g P) = lineCardSet S P := by
  classical
  have himg_set : (embedAG2Set S).image (pglAct g) = embedAG2Set T := by
    rw [← hφ]; ext R; simp only [Finset.mem_image, mem_embedAG2Set_iff]
    exact ⟨fun ⟨_, ⟨W, hW, rfl⟩, hR⟩ ↦ ⟨φ W, ⟨W, hW, rfl⟩, hR ▸ (hg W).symm⟩,
      fun ⟨_, ⟨W, hW, rfl⟩, hR⟩ ↦ ⟨embedAG2Point W, ⟨W, hW, rfl⟩, hR ▸ hg W⟩⟩
  exact lineCardSet_image_of_pglAct himg_set P

private lemma affineEquiv_vertical_fiber_eq {p : ℕ} [Fact p.Prime]
    {S T : Finset (ZMod p × ZMod p)}
    (hS_spec : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (p + 1) / 2 ≤ (lineCardSet S Q).card ↔ Q = dirPoint (some 0) ∨ Q = dirPoint none)
    (hS_cc0 : ((lineCardSet S (dirPoint (some 0))).filter
      fun k ↦ k + 1 ∈ lineCardSet S (dirPoint (some 0))).card ≤ 1)
    (hS_ccinf : 23 ≤ ((lineCardSet S (dirPoint none)).filter
      fun k ↦ k + 1 ∈ lineCardSet S (dirPoint none)).card)
    (hT_spec : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (p + 1) / 2 ≤ (lineCardSet T Q).card ↔ Q = dirPoint (some 0) ∨ Q = dirPoint none)
    (hT_cc0 : ((lineCardSet T (dirPoint (some 0))).filter
      fun k ↦ k + 1 ∈ lineCardSet T (dirPoint (some 0))).card ≤ 1)
    (hT_ccinf : 23 ≤ ((lineCardSet T (dirPoint none)).filter
      fun k ↦ k + 1 ∈ lineCardSet T (dirPoint none)).card)
    (heq : AreAffineEquiv S T) :
    ∃ (a c : ZMod p), a ≠ 0 ∧ ∀ x : ZMod p, projFn S none (-x) = projFn T none (-(a * x + c)) := by
  obtain ⟨φ, hφ⟩ := heq
  obtain ⟨g, a, b, c, d, e, f, had, hbe, hφ_coord, hact_pt, hact_0, hact_inf⟩ :=
    exists_pgl_of_affineEquiv φ
  have hlc := lineCardSet_of_affineEquiv hφ hact_pt
  have hcc : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      ((lineCardSet T (pglAct g Q)).filter fun k ↦ k + 1 ∈ lineCardSet T (pglAct g Q)).card =
        ((lineCardSet S Q).filter fun k ↦ k + 1 ∈ lineCardSet S Q).card := fun Q ↦ by
    rw [hlc Q]
  have h0_cases : pglAct g (dirPoint (some 0)) = dirPoint (some 0) ∨
      pglAct g (dirPoint (some 0)) = dirPoint none := by
    rw [← hT_spec, hlc]
    exact (hS_spec _).mpr (Or.inl rfl)
  have hinf_cases : pglAct g (dirPoint none) = dirPoint (some 0) ∨
      pglAct g (dirPoint none) = dirPoint none := by
    rw [← hT_spec, hlc]
    exact (hS_spec _).mpr (Or.inr rfl)
  have hfix0 : pglAct g (dirPoint (some 0)) = dirPoint (some 0) := by
    rcases h0_cases with h | h
    · exact h
    · have hcc0 := hcc (dirPoint (some 0))
      rw [h] at hcc0; omega
  have hfixinf : pglAct g (dirPoint none) = dirPoint none := by
    rcases hinf_cases with h | h
    · have hcci := hcc (dirPoint none)
      rw [h] at hcci; omega
    · exact h
  have hd0 : d = 0 := by
    rw [hact_0, dirPoint_some_eq_mk, Projectivization.mk_eq_mk_iff'] at hfix0
    obtain ⟨t, ht⟩ := hfix0
    simpa using (congr_fun ht 1).symm
  have hb0 : b = 0 := by
    rw [hact_inf, dirPoint_none_eq_mk, Projectivization.mk_eq_mk_iff'] at hfixinf
    obtain ⟨t, ht⟩ := hfixinf
    simpa using (congr_fun ht 0).symm
  have ha0 : a ≠ 0 := fun ha ↦ had (by ext i; fin_cases i <;> simp [ha, hd0])
  have he0 : e ≠ 0 := fun he ↦ hbe (by ext i; fin_cases i <;> simp [hb0, he])
  refine ⟨a, c, ha0, fun x ↦ ?_⟩
  rw [projFn_none, projFn_none, neg_neg, neg_neg]
  refine Finset.card_bij (fun y _ ↦ e * y + f) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hmem : φ (x, y) ∈ T := hφ ▸ Finset.mem_image.mpr ⟨(x, y), hy, rfl⟩
    rw [hφ_coord] at hmem
    simpa [hb0, hd0] using hmem
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel₀ he0 (add_right_cancel h)
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    rw [← hφ, Finset.mem_image] at hy'
    obtain ⟨⟨x₀, y₀⟩, hxy₀, hxy_eq⟩ := hy'
    rw [hφ_coord, Prod.mk.injEq] at hxy_eq
    simp only [hb0, hd0, zero_mul, add_zero, zero_add] at hxy_eq
    have hxx₀ : x₀ = x := mul_left_cancel₀ ha0 (add_right_cancel hxy_eq.1)
    subst hxx₀
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩, hxy_eq.2⟩

private lemma projFn_belowParabola_none_eq {p : ℕ} [Fact p.Prime] (α γ b : ZMod p) :
    projFn (belowParabola α 0 γ) none b = nu p (α * (-b) ^ 2 + γ) := by
  have h1 := projFn_belowGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) b
  rw [projFn_none] at h1 ⊢
  trans (Finset.univ.filter fun y : ZMod p ↦
      (-b, y) ∈ belowGraph (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ)).card
  · congr 1
  · rw [h1]; congr 1; ring

private lemma projFn_belowOrOnParabola_none_eq {p : ℕ} [Fact p.Prime] (α γ b : ZMod p) :
    projFn (belowOrOnParabola α 0 γ) none b = nu p (α * (-b) ^ 2 + γ) + 1 := by
  have h1 := projFn_belowOrOnGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) b
  rw [projFn_none] at h1 ⊢
  trans (Finset.univ.filter fun y : ZMod p ↦
      (-b, y) ∈ belowOrOnGraph (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ)).card
  · congr 1
  · rw [h1]; congr 2; ring

private lemma strict_parabola_unique_high_spectrum_points {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    ((∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
        (p + 1) / 2 ≤ (lineCardSet (belowParabola α 0 γ) Q).card ↔
          Q = dirPoint (some 0) ∨ Q = dirPoint none)) ∧
      consecutiveCount (belowParabola α 0 γ) (dirPoint (some 0)) ≤ 1 ∧
      23 ≤ consecutiveCount (belowParabola α 0 γ) (dirPoint none) := by
  have hp2 : 2 < p := by omega
  exact ⟨unique_high_spectrum_of_bounds hp _
      (card_lineCardSet_dirPoint_some_zero_ge hp2 hα γ)
      (card_lineCardSet_dirPoint_none_ge hp2 hα γ)
      (fun _ h0 hinf ↦ card_lineCardSet_le_of_ne_dirPoint_zero_none hp2 hα γ h0 hinf),
    consecutiveCount_dirPoint_some_zero_le_one hp2 hα γ,
    consecutiveCount_dirPoint_none_ge hp hα γ⟩

private lemma quad_poly_coeff_eq {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {α₁ α₂ γ₁ γ₂ a c : ZMod p} (hα₂ : α₂ ≠ 0) (ha : a ≠ 0)
    (hpoly : ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ = α₂ * (a * x + c) ^ 2 + γ₂) :
    c = 0 ∧ γ₁ = γ₂ ∧ α₁ = α₂ * a ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h; have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact Nat.not_dvd_of_pos_of_lt two_pos (by omega) hcast
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4eq]; exact mul_ne_zero h2 h2
  have h0 := hpoly 0; have h1 := hpoly 1; have hm1 := hpoly (-1)
  have hc4 : 4 * α₂ * a * c = 0 := by linear_combination (norm := ring) hm1 - h1
  have hc0 : c = 0 := by
    have h1' : (4 * α₂ * a) * c = 0 := by linear_combination hc4
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero (mul_ne_zero h4 hα₂) ha)
  have hγ : γ₁ = γ₂ := by rw [hc0] at h0; simpa using h0
  have hα : α₁ = α₂ * a ^ 2 := by rw [hc0, hγ] at h1; linear_combination h1
  exact ⟨hc0, hγ, hα⟩

private lemma alpha_mem_pair_ne_zero {p : ℕ} [Fact p.Prime] {α₀ α : ZMod p}
    (hα₀ : α₀ ∈ nonSquares p) (hα : α ∈ ({1, α₀} : Finset (ZMod p))) : α ≠ 0 := by
  rcases Finset.mem_insert.mp hα with rfl | hmem
  · exact one_ne_zero
  · rw [Finset.mem_singleton] at hmem; subst hmem
    rintro rfl; exact (mem_nonSquares p).mp hα₀ IsSquare.zero

private lemma alpha_eq_of_mul_sq {p : ℕ} [Fact p.Prime] {α₀ α₁ α₂ a : ZMod p}
    (hα₀ : α₀ ∈ nonSquares p)
    (hα₁ : α₁ ∈ ({1, α₀} : Finset (ZMod p)))
    (hα₂ : α₂ ∈ ({1, α₀} : Finset (ZMod p)))
    (ha : a ≠ 0) (hrel : α₁ = α₂ * a ^ 2) : α₁ = α₂ := by
  have hnsq : ¬ IsSquare α₀ := (mem_nonSquares p).mp hα₀
  have hsq_iff : IsSquare α₁ ↔ IsSquare α₂ := by
    rw [hrel]
    refine ⟨fun h ↦ ?_, fun h ↦ h.mul ⟨a, sq a⟩⟩
    rcases h with ⟨r, hr⟩
    refine ⟨r * a⁻¹, Eq.symm ?_⟩
    calc r * a⁻¹ * (r * a⁻¹) = (r * r) * (a⁻¹ * a⁻¹) := by ring
      _ = (α₂ * a ^ 2) * (a⁻¹ * a⁻¹) := by rw [hr]
      _ = α₂ * ((a * a⁻¹) * (a * a⁻¹)) := by ring
      _ = α₂ := by rw [mul_inv_cancel₀ ha, mul_one, mul_one]
  rcases Finset.mem_insert.mp hα₁ with rfl | h1 <;>
    rcases Finset.mem_insert.mp hα₂ with rfl | h2
  · rfl
  · rw [Finset.mem_singleton] at h2; subst h2; exact absurd (hsq_iff.mp IsSquare.one) hnsq
  · rw [Finset.mem_singleton] at h1; subst h1; exact absurd (hsq_iff.mpr IsSquare.one) hnsq
  · rw [Finset.mem_singleton] at h1 h2; rw [h1, h2]

/-- **Remark 3.6 (Strict parabola affine equivalence classification)**: For `p ≥ 97`, nonsquare
`α₀ ∈ nonSquares p`, and `α₁, α₂ ∈ {1, α₀}`, `belowParabola α₁ 0 γ₁` is affinely equivalent to
`belowParabola α₂ 0 γ₂` if and only if `α₁ = α₂` and `γ₁ = γ₂`. -/
theorem strict_parabola_affineEquiv_iff {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α₀ : ZMod p} (hα₀ : α₀ ∈ nonSquares p)
    {α₁ α₂ : ZMod p}
    (hα₁ : α₁ ∈ ({1, α₀} : Finset (ZMod p)))
    (hα₂ : α₂ ∈ ({1, α₀} : Finset (ZMod p)))
    (γ₁ γ₂ : ZMod p) :
    AreAffineEquiv (belowParabola α₁ 0 γ₁) (belowParabola α₂ 0 γ₂) ↔ α₁ = α₂ ∧ γ₁ = γ₂ := by
  constructor
  · intro heq
    have hα₁_ne := alpha_mem_pair_ne_zero hα₀ hα₁
    have hα₂_ne := alpha_mem_pair_ne_zero hα₀ hα₂
    obtain ⟨hS1, hS2, hS3⟩ := strict_parabola_unique_high_spectrum_points hp hα₁_ne γ₁
    obtain ⟨hT1, hT2, hT3⟩ := strict_parabola_unique_high_spectrum_points hp hα₂_ne γ₂
    obtain ⟨a, c, ha, hfib⟩ := affineEquiv_vertical_fiber_eq hS1 hS2 hS3 hT1 hT2 hT3 heq
    have hpoly : ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ = α₂ * (a * x + c) ^ 2 + γ₂ := fun x ↦ by
      have hx := hfib x
      rw [projFn_belowParabola_none_eq, projFn_belowParabola_none_eq] at hx
      simpa using ZMod.val_injective p hx
    obtain ⟨_, hγ, hα_rel⟩ := quad_poly_coeff_eq (by omega) hα₂_ne ha hpoly
    exact ⟨alpha_eq_of_mul_sq hα₀ hα₁ hα₂ ha hα_rel, hγ⟩
  · rintro ⟨rfl, rfl⟩; exact AreAffineEquiv.refl _

/-- **Remark 3.6 (Non-strict parabola affine equivalence classification)**: For `p ≥ 97`,
nonsquare `α₀ ∈ nonSquares p`, and `α₁, α₂ ∈ {1, α₀}`, `belowOrOnParabola α₁ 0 γ₁` is affinely
equivalent to `belowOrOnParabola α₂ 0 γ₂` if and only if `α₁ = α₂` and `γ₁ = γ₂`. -/
theorem nonStrict_parabola_affineEquiv_iff {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α₀ : ZMod p} (hα₀ : α₀ ∈ nonSquares p)
    {α₁ α₂ : ZMod p}
    (hα₁ : α₁ ∈ ({1, α₀} : Finset (ZMod p)))
    (hα₂ : α₂ ∈ ({1, α₀} : Finset (ZMod p)))
    (γ₁ γ₂ : ZMod p) :
    AreAffineEquiv (belowOrOnParabola α₁ 0 γ₁) (belowOrOnParabola α₂ 0 γ₂) ↔
      α₁ = α₂ ∧ γ₁ = γ₂ := by
  constructor
  · intro heq
    have hα₁_ne := alpha_mem_pair_ne_zero hα₀ hα₁
    have hα₂_ne := alpha_mem_pair_ne_zero hα₀ hα₂
    obtain ⟨hS1, hS2, hS3⟩ := belowOrOnParabola_unique_high_spectrum_points hp hα₁_ne γ₁
    obtain ⟨hT1, hT2, hT3⟩ := belowOrOnParabola_unique_high_spectrum_points hp hα₂_ne γ₂
    obtain ⟨a, c, ha, hfib⟩ := affineEquiv_vertical_fiber_eq hS1 hS2 hS3 hT1 hT2 hT3 heq
    have hpoly : ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ = α₂ * (a * x + c) ^ 2 + γ₂ := fun x ↦ by
      have hx := hfib x
      rw [projFn_belowOrOnParabola_none_eq, projFn_belowOrOnParabola_none_eq] at hx
      simpa using ZMod.val_injective p (Nat.add_right_cancel hx)
    obtain ⟨_, hγ, hα_rel⟩ := quad_poly_coeff_eq (by omega) hα₂_ne ha hpoly
    exact ⟨alpha_eq_of_mul_sq hα₀ hα₁ hα₂ ha hα_rel, hγ⟩
  · rintro ⟨rfl, rfl⟩; exact AreAffineEquiv.refl _

/-- Exact set equality between `belowParabola α 0 (γ + 1)` and `belowOrOnParabola α 0 γ`
whenever `α * x ^ 2 + (γ + 1)` never vanishes on `ZMod p`. -/
theorem belowParabola_eq_belowOrOnParabola_of_no_zero {p : ℕ} [Fact p.Prime]
    (α γ : ZMod p) (hno0 : ∀ x : ZMod p, α * x ^ 2 + (γ + 1) ≠ 0) :
    belowParabola α 0 (γ + 1) = belowOrOnParabola α 0 γ := by
  ext ⟨x, y⟩
  simp only [mem_belowParabola, mem_belowOrOnParabola, zero_mul, add_zero]
  have hsucc : nu p (α * x ^ 2 + (γ + 1)) = nu p (α * x ^ 2 + γ) + 1 := by
    have harg : α * x ^ 2 + (γ + 1) = (α * x ^ 2 + γ) + 1 := by ring
    rw [harg]; exact nu_add_one p (harg ▸ hno0 x)
  rw [hsucc]; omega

/-- **Remark 3.6 (Strict vs. non-strict parabola affine equivalence classification)**: For `p ≥ 97`,
nonsquare `α₀ ∈ nonSquares p`, and `α₁, α₂ ∈ {1, α₀}`, `belowParabola α₁ 0 γ₁` is affinely
equivalent to `belowOrOnParabola α₂ 0 γ₂` if and only if `α₁ = α₂`, `γ₁ = γ₂ + 1`, and
`∀ x : ZMod p, α₁ * x ^ 2 + γ₁ ≠ 0` (in which case `belowParabola α₁ 0 γ₁` and
`belowOrOnParabola α₂ 0 γ₂` are equal as point sets). -/
theorem strict_nonStrict_parabola_affineEquiv_iff {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α₀ : ZMod p} (hα₀ : α₀ ∈ nonSquares p)
    {α₁ α₂ : ZMod p}
    (hα₁ : α₁ ∈ ({1, α₀} : Finset (ZMod p)))
    (hα₂ : α₂ ∈ ({1, α₀} : Finset (ZMod p)))
    (γ₁ γ₂ : ZMod p) :
    AreAffineEquiv (belowParabola α₁ 0 γ₁) (belowOrOnParabola α₂ 0 γ₂) ↔
      α₁ = α₂ ∧ γ₁ = γ₂ + 1 ∧ ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ ≠ 0 := by
  constructor
  · intro heq
    have hα₁_ne := alpha_mem_pair_ne_zero hα₀ hα₁
    have hα₂_ne := alpha_mem_pair_ne_zero hα₀ hα₂
    obtain ⟨hS1, hS2, hS3⟩ := strict_parabola_unique_high_spectrum_points hp hα₁_ne γ₁
    obtain ⟨hT1, hT2, hT3⟩ := belowOrOnParabola_unique_high_spectrum_points hp hα₂_ne γ₂
    obtain ⟨a, c, ha, hfib⟩ := affineEquiv_vertical_fiber_eq hS1 hS2 hS3 hT1 hT2 hT3 heq
    have hnu : ∀ x : ZMod p,
        nu p (α₁ * x ^ 2 + γ₁) = nu p (α₂ * (a * x + c) ^ 2 + γ₂) + 1 := fun x ↦ by
      have hx := hfib x
      rw [projFn_belowParabola_none_eq, projFn_belowOrOnParabola_none_eq] at hx
      simpa using hx
    have hno0 : ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ ≠ 0 := fun x hx0 ↦ by
      have hx := hnu x; rw [hx0, nu_zero] at hx; omega
    have hpoly : ∀ x : ZMod p, α₁ * x ^ 2 + γ₁ = α₂ * (a * x + c) ^ 2 + (γ₂ + 1) := fun x ↦ by
      have hx := hnu x
      have hcast : ((nu p (α₁ * x ^ 2 + γ₁) : ℕ) : ZMod p) =
          ((nu p (α₂ * (a * x + c) ^ 2 + γ₂) + 1 : ℕ) : ZMod p) := congrArg Nat.cast hx
      push_cast at hcast
      rw [nu_def, nu_def, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
      linear_combination hcast
    obtain ⟨_, hγ, hα_rel⟩ := quad_poly_coeff_eq (by omega) hα₂_ne ha hpoly
    exact ⟨alpha_eq_of_mul_sq hα₀ hα₁ hα₂ ha hα_rel, hγ, hno0⟩
  · rintro ⟨rfl, rfl, hno0⟩
    rw [belowParabola_eq_belowOrOnParabola_of_no_zero α₁ γ₂ hno0]
    exact AreAffineEquiv.refl _

/-- The combined family of `2 * p` strict parabola sets `belowParabola α 0 γ` and `2 * p`
non-strict parabola sets `belowOrOnParabola α 0 γ` for `α ∈ {1, α₀}` and `γ : ZMod p`. -/
noncomputable def combinedParabolaFamily {p : ℕ} [Fact p.Prime] (α₀ : ZMod p) :
    Finset (Finset (ZMod p × ZMod p)) := by
  classical
  let coeffs : Finset (ZMod p × ZMod p) := ({1, α₀} : Finset (ZMod p)) ×ˢ Finset.univ
  exact (coeffs.image fun p₀ ↦ belowParabola p₀.1 0 p₀.2) ∪
    (coeffs.image fun p₀ ↦ belowOrOnParabola p₀.1 0 p₀.2)

/-- **Remark 3.6 (`3p + 1` affine isomorphism classes)**: For every prime `p ≥ 97` and nonsquare
`α₀ ∈ nonSquares p`, `combinedParabolaFamily α₀` contains exactly `3 * p + 1` sets, and any two
affinely equivalent members of `combinedParabolaFamily α₀` are equal. -/
theorem card_combinedParabolaFamily {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α₀ : ZMod p} (hα₀ : α₀ ∈ nonSquares p) :
    (combinedParabolaFamily α₀).card = 3 * p + 1 ∧
      ∀ S ∈ combinedParabolaFamily α₀, ∀ T ∈ combinedParabolaFamily α₀,
        AreAffineEquiv S T → S = T := by
  classical
  have hp2 : 2 < p := by omega
  have h1_ne_α₀ : (1 : ZMod p) ≠ α₀ := fun h ↦ (mem_nonSquares p).mp hα₀ (h ▸ IsSquare.one)
  let pairs : Finset (ZMod p × ZMod p) := ({1, α₀} : Finset (ZMod p)) ×ˢ Finset.univ
  let strictFam := pairs.image fun p₀ ↦ belowParabola p₀.1 0 p₀.2
  let nonStrictFam := pairs.image fun p₀ ↦ belowOrOnParabola p₀.1 0 p₀.2
  have hpairs_card : pairs.card = 2 * p := by
    rw [Finset.card_product, Finset.card_pair h1_ne_α₀, Finset.card_univ, ZMod.card]
  have hstrict_inj : Set.InjOn (fun p₀ : ZMod p × ZMod p ↦ belowParabola p₀.1 0 p₀.2)
      (pairs : Set (ZMod p × ZMod p)) := by
    rintro ⟨α₁, γ₁⟩ h₁ ⟨α₂, γ₂⟩ h₂ h; dsimp only at h
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    obtain ⟨rfl, rfl⟩ :=
      (strict_parabola_affineEquiv_iff hp hα₀ h₁.1 h₂.1 γ₁ γ₂).mp (h ▸ AreAffineEquiv.refl _)
    rfl
  have hnonStrict_inj : Set.InjOn (fun p₀ : ZMod p × ZMod p ↦ belowOrOnParabola p₀.1 0 p₀.2)
      (pairs : Set (ZMod p × ZMod p)) := by
    rintro ⟨α₁, γ₁⟩ h₁ ⟨α₂, γ₂⟩ h₂ h; dsimp only at h
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    obtain ⟨rfl, rfl⟩ :=
      (nonStrict_parabola_affineEquiv_iff hp hα₀ h₁.1 h₂.1 γ₁ γ₂).mp (h ▸ AreAffineEquiv.refl _)
    rfl
  let goodPairs := pairs.filter fun p₀ : ZMod p × ZMod p ↦ ∀ x : ZMod p, p₀.1 * x ^ 2 + p₀.2 ≠ 0
  have hinter_eq : strictFam ∩ nonStrictFam =
      goodPairs.image fun p₀ ↦ belowParabola p₀.1 0 p₀.2 := by
    ext S
    simp only [Finset.mem_inter, strictFam, nonStrictFam, Finset.mem_image, goodPairs,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨α₁, γ₁⟩, hα₁, rfl⟩, ⟨⟨α₂, γ₂⟩, hα₂, hS_eq⟩⟩
      rw [Finset.mem_product] at hα₁ hα₂
      obtain ⟨rfl, rfl, hno0⟩ :=
        (strict_nonStrict_parabola_affineEquiv_iff hp hα₀ hα₁.1 hα₂.1 γ₁ γ₂).mp
          ⟨AffineEquiv.refl _ _, by simpa using hS_eq.symm⟩
      exact ⟨(α₁, γ₂ + 1), ⟨Finset.mem_product.mpr ⟨hα₁.1, Finset.mem_univ _⟩, hno0⟩, rfl⟩
    · rintro ⟨⟨α, γ⟩, ⟨hα, hno0⟩, rfl⟩
      dsimp only at hno0
      rw [Finset.mem_product] at hα
      refine ⟨⟨(α, γ), Finset.mem_product.mpr ⟨hα.1, Finset.mem_univ _⟩, rfl⟩,
        ⟨(α, γ - 1), Finset.mem_product.mpr ⟨hα.1, Finset.mem_univ _⟩, ?_⟩⟩
      have harg : (γ - 1) + 1 = γ := sub_add_cancel γ 1
      have hno0' : ∀ x : ZMod p, α * x ^ 2 + ((γ - 1) + 1) ≠ 0 := fun x ↦ by
        rw [harg]; exact hno0 x
      rw [← belowParabola_eq_belowOrOnParabola_of_no_zero α (γ - 1) hno0', harg]
  have hfiber_good : ∀ α ∈ ({1, α₀} : Finset (ZMod p)),
      (Finset.univ.filter fun γ : ZMod p ↦ ∀ x : ZMod p, α * x ^ 2 + γ ≠ 0).card =
        (p - 1) / 2 := by
    intro α hα
    have hα_ne := alpha_mem_pair_ne_zero hα₀ hα
    have hcompl : (Finset.univ.filter fun γ : ZMod p ↦ ∀ x : ZMod p, α * x ^ 2 + γ ≠ 0) =
        Finset.univ \ (quadImgClass α 0).image (- ·) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
        quadImgClass, add_zero]
      exact ⟨fun h ⟨_, ⟨x, rfl⟩, hx⟩ ↦ h x (by linear_combination -hx),
        fun h x hx0 ↦ h ⟨α * x ^ 2, ⟨x, rfl⟩, by linear_combination -hx0⟩⟩
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_image_of_injective _ neg_injective, card_quadImgClass hp2 hα_ne 0,
      Finset.card_univ, ZMod.card]
    have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    omega
  have hgood_card : goodPairs.card = p - 1 := by
    have hdecomp : goodPairs =
        ({1, α₀} : Finset (ZMod p)).biUnion fun α ↦
          (Finset.univ.filter fun γ : ZMod p ↦ ∀ x : ZMod p, α * x ^ 2 + γ ≠ 0).image
            fun γ ↦ (α, γ) := by
      ext ⟨α, γ⟩
      simp only [goodPairs, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hα, _⟩, hno0⟩ ↦ ⟨α, hα, γ, ⟨trivial, hno0⟩, rfl, rfl⟩,
        fun ⟨_, hα', _, ⟨_, hno0'⟩, rfl, rfl⟩ ↦ ⟨⟨hα', trivial⟩, hno0'⟩⟩
    rw [hdecomp, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      rw [Finset.sum_pair h1_ne_α₀, hfiber_good 1 (by simp), hfiber_good α₀ (by simp)]
      have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
      omega
    · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1eq⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2eq⟩
      exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
  have hunion_card : (combinedParabolaFamily α₀).card = 3 * p + 1 := by
    have hsum := Finset.card_union_add_card_inter strictFam nonStrictFam
    change (combinedParabolaFamily α₀).card + (strictFam ∩ nonStrictFam).card =
      strictFam.card + nonStrictFam.card at hsum
    have hgood_img_card :
        (goodPairs.image fun p₀ ↦ belowParabola p₀.1 0 p₀.2).card = goodPairs.card :=
      Finset.card_image_of_injOn
        (hstrict_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    rw [Finset.card_image_of_injOn hstrict_inj, Finset.card_image_of_injOn hnonStrict_inj,
      hpairs_card, hinter_eq, hgood_img_card, hgood_card] at hsum
    omega
  refine ⟨hunion_card, ?_⟩
  intro S hS T hT heq
  rcases Finset.mem_union.mp hS with hS1 | hS2 <;>
    rcases Finset.mem_union.mp hT with hT1 | hT2
  · rcases Finset.mem_image.mp hS1 with ⟨⟨α₁, γ₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT1 with ⟨⟨α₂, γ₂⟩, h₂, rfl⟩
    rw [Finset.mem_product] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := (strict_parabola_affineEquiv_iff hp hα₀ h₁.1 h₂.1 γ₁ γ₂).mp heq
    rfl
  · rcases Finset.mem_image.mp hS1 with ⟨⟨α₁, γ₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨⟨α₂, γ₂⟩, h₂, rfl⟩
    rw [Finset.mem_product] at h₁ h₂
    obtain ⟨rfl, rfl, hno0⟩ :=
      (strict_nonStrict_parabola_affineEquiv_iff hp hα₀ h₁.1 h₂.1 γ₁ γ₂).mp heq
    exact belowParabola_eq_belowOrOnParabola_of_no_zero α₁ γ₂ hno0
  · rcases Finset.mem_image.mp hS2 with ⟨⟨α₁, γ₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT1 with ⟨⟨α₂, γ₂⟩, h₂, rfl⟩
    rw [Finset.mem_product] at h₁ h₂
    obtain ⟨hα_eq, hγ_eq, hno0⟩ :=
      (strict_nonStrict_parabola_affineEquiv_iff hp hα₀ h₂.1 h₁.1 γ₂ γ₁).mp heq.symm
    dsimp only at hα_eq ⊢
    rw [hα_eq, hγ_eq] at hno0 ⊢
    exact (belowParabola_eq_belowOrOnParabola_of_no_zero α₁ γ₁ hno0).symm
  · rcases Finset.mem_image.mp hS2 with ⟨⟨α₁, γ₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨⟨α₂, γ₂⟩, h₂, rfl⟩
    rw [Finset.mem_product] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := (nonStrict_parabola_affineEquiv_iff hp hα₀ h₁.1 h₂.1 γ₁ γ₂).mp heq
    rfl

end AffineClassification

end Papers.arxiv_2411_19202
