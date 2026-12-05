module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadric
public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Klein Quadric Six-Variable Hyperbolic Form and Plücker Vectors

This module formalizes the characteristic-free six-variable hyperbolic quadratic form
$Q^+(5, F) \subset \mathbb{P}^5(F)$ and Plücker exterior vectors over arbitrary fields and
commutative rings (including characteristic $2$ and $\mathbb{F}_2$):

1. **Hyperbolic quadratic form in six variables, Witt index $3$, and orthogonality graph**:
   `kleinSixForm`, `hasWittIndex_kleinSixForm`, `kleinSixPerp`,
   `finrank_kleinSixPerp_add_finrank`, `kleinSixPerp_kleinSixPerp`, and the non-orthogonality
   graph `kleinQuadricGraph` on `Projectivization.projectiveQuadric (kleinSixForm F)`.
2. **Plücker vectors and six-chart surjectivity**:
   `pluckerVec`, `pluckerVec_eq_tauCeti_plucker`, `kleinSixForm_pluckerVec`,
   `polar_kleinSixForm_pluckerVec_eq_det`, explicit six-chart surjectivity
   `exists_pluckerVec_eq_of_kleinSixForm_eq_zero`, and projective fiber characterization
   `mk_pluckerVec_eq_mk_pluckerVec_iff`.

## Main declarations

- `Papers.«arxiv-2405.11584».kleinSixForm`, `Papers.«arxiv-2405.11584».hasWittIndex_kleinSixForm`,
  `Papers.«arxiv-2405.11584».kleinSixPerp`, `Papers.«arxiv-2405.11584».kleinQuadricGraph`
- `Papers.«arxiv-2405.11584».pluckerVec`, `Papers.«arxiv-2405.11584».pluckerVec_eq_tauCeti_plucker`,
  `Papers.«arxiv-2405.11584».kleinSixForm_pluckerVec`,
  `Papers.«arxiv-2405.11584».polar_kleinSixForm_pluckerVec_eq_det`,
  `Papers.«arxiv-2405.11584».mk_pluckerVec_eq_mk_pluckerVec_iff`

## Source correspondence

- `main.tex` (Section 4):
  - Klein quadric $Q^+(5, q)$ and orthogonality model of $K_q(4, 2, 1)$: `kleinSixForm`,
    `hasWittIndex_kleinSixForm`, `kleinSixPerp`, `kleinQuadricGraph`, `pluckerVec`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

/-! ### 1. Six-variable hyperbolic quadratic form, polar orthogonals, and Klein graph -/

section KleinSixForm

variable (F : Type*) [CommRing F]

/-- Canonical split hyperbolic quadratic form
`Q(x) = x 0 * x 5 - x 1 * x 4 + x 2 * x 3` on `Fin 6 → F` over any commutative ring `F`. -/
@[expose] def kleinSixForm : QuadraticForm F (Fin 6 → F) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 6)) (LinearMap.proj 5) -
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 4) +
      (LinearMap.mul F F).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 3))

/-- Definitional unfolding of `kleinSixForm`. -/
theorem kleinSixForm_def :
    kleinSixForm F = LinearMap.BilinMap.toQuadraticMap
      ((LinearMap.mul F F).compl₁₂ (LinearMap.proj (0 : Fin 6)) (LinearMap.proj 5) -
        (LinearMap.mul F F).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 4) +
        (LinearMap.mul F F).compl₁₂ (LinearMap.proj 2) (LinearMap.proj 3)) := rfl

variable {F}

/-- Coordinate evaluation of `kleinSixForm F`. -/
@[simp, grind =]
theorem kleinSixForm_apply (x : Fin 6 → F) :
    kleinSixForm F x = x 0 * x 5 - x 1 * x 4 + x 2 * x 3 := rfl

/-- Explicit coordinate formula for the polar form of `kleinSixForm F`. -/
@[simp, grind =]
theorem polar_kleinSixForm_apply (x y : Fin 6 → F) :
    QuadraticMap.polar (kleinSixForm F) x y =
      x 0 * y 5 - x 1 * y 4 + x 2 * y 3 + x 3 * y 2 - x 4 * y 1 + x 5 * y 0 := by
  simp only [QuadraticMap.polar, kleinSixForm_apply, Pi.add_apply]; ring

/-- Pointwise nondegeneracy of `(kleinSixForm F).polarBilin` over any commutative ring `F`. -/
theorem eq_zero_of_forall_polar_kleinSixForm_eq_zero {x : Fin 6 → F}
    (hx : ∀ y : Fin 6 → F, QuadraticMap.polar (kleinSixForm F) x y = 0) : x = 0 := by
  ext i; fin_cases i
  · simpa using hx (Pi.single 5 1)
  · simpa [Pi.single_apply] using hx (Pi.single 4 1)
  · simpa using hx (Pi.single 3 1)
  · simpa using hx (Pi.single 2 1)
  · simpa [Pi.single_apply] using hx (Pi.single 1 1)
  · simpa using hx (Pi.single 0 1)

variable (F) in
/-- `kleinSixForm F` is nondegenerate over any commutative ring `F`, including characteristic `2`.
-/
theorem nondegenerate_kleinSixForm : (kleinSixForm F).Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot ?_
  rw [Submodule.eq_bot_iff]
  exact fun _ hx ↦ eq_zero_of_forall_polar_kleinSixForm_eq_zero fun y ↦
    LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

end KleinSixForm

section KleinSixPerpAndGraph

variable (F : Type*) [Field F]

/-- Polar orthogonal complement of a subspace `S ≤ Fin 6 → F` with respect to `kleinSixForm F`. -/
@[expose] def kleinSixPerp (S : Submodule F (Fin 6 → F)) : Submodule F (Fin 6 → F) where
  carrier := {x | ∀ y ∈ S, QuadraticMap.polar (kleinSixForm F) x y = 0}
  zero_mem' y _ := QuadraticMap.polar_zero_left (kleinSixForm F) y
  add_mem' hx hz y hy := by
    rw [QuadraticMap.polar_add_left, hx y hy, hz y hy, add_zero]
  smul_mem' c x hx y hy := by
    rw [QuadraticMap.polar_smul_left, hx y hy, smul_zero]

/-- Definitional unfolding of `kleinSixPerp` as the bilinear orthogonal complement. -/
theorem kleinSixPerp_def (S : Submodule F (Fin 6 → F)) :
    kleinSixPerp F S = LinearMap.BilinForm.orthogonal (kleinSixForm F).polarBilin S := by
  ext x
  simp only [kleinSixPerp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, LinearMap.BilinForm.mem_orthogonal_iff, QuadraticMap.polarBilin_apply_apply]
  exact forall₂_congr fun y _ ↦ by rw [QuadraticMap.polar_comm]

variable {F}

/-- Membership characterization for `kleinSixPerp F S`. -/
@[simp, grind =]
theorem mem_kleinSixPerp_iff {S : Submodule F (Fin 6 → F)} {x : Fin 6 → F} :
    x ∈ kleinSixPerp F S ↔ ∀ y ∈ S, QuadraticMap.polar (kleinSixForm F) x y = 0 := Iff.rfl

/-- `kleinSixPerp F` reverses subspace inclusion. -/
theorem kleinSixPerp_antitone : Antitone (kleinSixPerp F) :=
  fun _ _ hST _ hx y hy ↦ hx y (hST hy)

/-- `kleinSixPerp F` sends joins to meets. -/
theorem kleinSixPerp_sup (S T : Submodule F (Fin 6 → F)) :
    kleinSixPerp F (S ⊔ T) = kleinSixPerp F S ⊓ kleinSixPerp F T := by
  ext x
  simp only [mem_kleinSixPerp_iff, Submodule.mem_sup, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun y hy ↦ h y ⟨y, hy, 0, zero_mem T, add_zero y⟩,
    fun z hz ↦ h z ⟨0, zero_mem S, z, hz, zero_add z⟩⟩, ?_⟩
  rintro ⟨hS, hT⟩ _ ⟨y, hy, z, hz, rfl⟩
  rw [QuadraticMap.polar_add_right, hS y hy, hT z hz, add_zero]

private lemma nondegenerate_polarBilin_kleinSixForm :
    (kleinSixForm F).polarBilin.Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_polar_kleinSixForm_eq_zero hx, fun _ hy ↦
    eq_zero_of_forall_polar_kleinSixForm_eq_zero fun z ↦ by
      rw [QuadraticMap.polar_comm]; exact hy z⟩

/-- Dimension identity `finrank F (kleinSixPerp F S) + finrank F S = 6`. -/
theorem finrank_kleinSixPerp_add_finrank (S : Submodule F (Fin 6 → F)) :
    Module.finrank F (kleinSixPerp F S) + Module.finrank F S = 6 := by
  rw [kleinSixPerp_def,
    LinearMap.BilinForm.finrank_orthogonal (nondegenerate_polarBilin_kleinSixForm (F := F)) S,
    Module.finrank_fin_fun]
  have hle : Module.finrank F S ≤ 6 := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun F)
  exact Nat.sub_add_cancel hle

/-- Double polar orthogonality `kleinSixPerp F (kleinSixPerp F S) = S`. -/
@[simp]
theorem kleinSixPerp_kleinSixPerp (S : Submodule F (Fin 6 → F)) :
    kleinSixPerp F (kleinSixPerp F S) = S := by
  rw [kleinSixPerp_def, kleinSixPerp_def]
  exact LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_polarBilin_kleinSixForm (F := F))
    (QuadraticMap.isSymm_polarBilin (kleinSixForm F)).isRefl S

/-- `kleinSixPerp F` sends meets to joins. -/
theorem kleinSixPerp_inf (S T : Submodule F (Fin 6 → F)) :
    kleinSixPerp F (S ⊓ T) = kleinSixPerp F S ⊔ kleinSixPerp F T := by
  nth_rw 1 [← kleinSixPerp_kleinSixPerp S, ← kleinSixPerp_kleinSixPerp T, ← kleinSixPerp_sup,
    kleinSixPerp_kleinSixPerp]

variable (F) in
/-- Over any field `F` (including characteristic `2`), `kleinSixForm F` has characteristic-free
Witt index `3`. -/
theorem hasWittIndex_kleinSixForm : Projectivization.HasWittIndex (kleinSixForm F) 3 := by
  let v₀ : Fin 6 → F := Pi.single 0 1
  let v₁ : Fin 6 → F := Pi.single 1 1
  let v₂ : Fin 6 → F := Pi.single 2 1
  let W : Submodule F (Fin 6 → F) := Submodule.span F (Set.range ![v₀, v₁, v₂])
  have hli : LinearIndependent F ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    · simpa [v₀, v₁, v₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hc 0
    · simpa [v₀, v₁, v₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hc 1
    · simpa [v₀, v₁, v₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hc 2
  have hzero_hi : ∀ x ∈ W, x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      fin_cases i <;> simp [v₀, v₁, v₂]
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
    | smul a x _ hx => simp [hx.1, hx.2.1, hx.2.2]
  have hW : (kleinSixForm F).IsTotallyIsotropic W := by
    rw [QuadraticMap.isTotallyIsotropic_iff]; intro x hx
    obtain ⟨h3, h4, h5⟩ := hzero_hi x hx
    simp [kleinSixForm_apply, h3, h4, h5]
  refine ⟨⟨W, hW, inferInstance, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩,
    fun U hU ↦ ⟨inferInstance, ?_⟩⟩
  have hdim_le := Submodule.finrank_mono
    (show U ≤ kleinSixPerp F U from fun _ hx _ hy ↦ hU.polar_eq_zero hx hy)
  have hsum := finrank_kleinSixPerp_add_finrank U
  omega

/-- Two projective points are polar-orthogonal for `kleinSixForm F` iff the second lies in the
polar orthogonal of the first. -/
theorem arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp (p r : ℙ F (Fin 6 → F)) :
    Projectivization.ArePolarOrthogonal (kleinSixForm F) p r ↔
      r.submodule ≤ kleinSixPerp F p.submodule := by
  rw [Projectivization.arePolarOrthogonal_iff]
  refine ⟨fun h y hy x hx ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [QuadraticMap.polar_comm]; exact h x hx y hy
  · rw [QuadraticMap.polar_comm]; exact h hy x hx

variable (F) in
/-- Non-orthogonality graph on the Klein quadric `projectiveQuadric (kleinSixForm F)`,
isomorphic to the generalized $q$-Kneser graph $K_q(4, 2, 1)$. -/
@[expose] def kleinQuadricGraph :
    SimpleGraph (Projectivization.projectiveQuadric (kleinSixForm F)) where
  Adj p r := ¬ Projectivization.ArePolarOrthogonal (kleinSixForm F) p.1 r.1
  symm := ⟨fun _ _ h hpol ↦ h (Projectivization.arePolarOrthogonal_symm hpol)⟩
  loopless :=
    ⟨fun p h ↦ h (Projectivization.arePolarOrthogonal_self_of_mem_projectiveQuadric p.2)⟩

/-- Adjacency characterization for `kleinQuadricGraph F`. -/
@[simp, grind =]
theorem kleinQuadricGraph_adj (p r : Projectivization.projectiveQuadric (kleinSixForm F)) :
    (kleinQuadricGraph F).Adj p r ↔
      ¬ Projectivization.ArePolarOrthogonal (kleinSixForm F) p.1 r.1 := Iff.rfl

end KleinSixPerpAndGraph

/-! ### 2. Plücker vectors and six-chart surjectivity onto $Q^+(5, F)$ -/

section PluckerCorrespondence

section CommRing

variable {F : Type*} [CommRing F]

/-- Plücker exterior vector of two vectors `u, v : Fin 4 → F` in `Fin 6 → F`. -/
@[expose] def pluckerVec (u v : Fin 4 → F) : Fin 6 → F :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

/-- Definitional unfolding of `pluckerVec`. -/
theorem pluckerVec_def (u v : Fin 4 → F) :
    pluckerVec u v =
      ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
        u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2] := rfl

@[simp, grind =]
theorem pluckerVec_zero (u v : Fin 4 → F) : pluckerVec u v 0 = u 0 * v 1 - u 1 * v 0 := rfl
@[simp, grind =]
theorem pluckerVec_one (u v : Fin 4 → F) : pluckerVec u v 1 = u 0 * v 2 - u 2 * v 0 := rfl
@[simp, grind =]
theorem pluckerVec_two (u v : Fin 4 → F) : pluckerVec u v 2 = u 0 * v 3 - u 3 * v 0 := rfl
@[simp, grind =]
theorem pluckerVec_three (u v : Fin 4 → F) : pluckerVec u v 3 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =]
theorem pluckerVec_four (u v : Fin 4 → F) : pluckerVec u v 4 = u 1 * v 3 - u 3 * v 1 := rfl
@[simp, grind =]
theorem pluckerVec_five (u v : Fin 4 → F) : pluckerVec u v 5 = u 2 * v 3 - u 3 * v 2 := rfl

private lemma orderEmbOfFin_pair_eq (a b : Fin 4) (hab : a < b) :
    (Set.powersetCard.ofFinEmbEquiv.symm
        (⟨{a, b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab.ne)⟩ :
          Set.powersetCard (Fin 4) 2)) 0 = a ∧
      (Set.powersetCard.ofFinEmbEquiv.symm
        (⟨{a, b}, Set.powersetCard.mem_iff.mpr (Finset.card_pair hab.ne)⟩ :
          Set.powersetCard (Fin 4) 2)) 1 = b := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  set f := ({a, b} : Finset (Fin 4)).orderEmbOfFin (Finset.card_pair hab.ne)
  have hf0 : f 0 = a ∨ f 0 = b := by
    simpa only [Finset.mem_singleton] using
      Finset.mem_insert.mp
        (Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 4)) (Finset.card_pair hab.ne) (0 : Fin 2))
  have hf1 : f 1 = a ∨ f 1 = b := by
    simpa only [Finset.mem_singleton] using
      Finset.mem_insert.mp
        (Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 4)) (Finset.card_pair hab.ne) (1 : Fin 2))
  have hlt : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl a)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact absurd hlt (lt_asymm hab)
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl b)

/-- Compatibility of `pluckerVec u v` with `TauCeti.plucker ![u, v]` across the six `2`-element
subsets of `Fin 4` in lexicographic order. -/
theorem pluckerVec_eq_tauCeti_plucker (u v : Fin 4 → F) :
    pluckerVec u v =
      ![TauCeti.plucker ![u, v]
          (⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2),
        TauCeti.plucker ![u, v]
          (⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2),
        TauCeti.plucker ![u, v]
          (⟨{0, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2),
        TauCeti.plucker ![u, v]
          (⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2),
        TauCeti.plucker ![u, v]
          (⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2),
        TauCeti.plucker ![u, v]
          (⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ : Set.powersetCard (Fin 4) 2)] := by
  obtain ⟨h01_0, h01_1⟩ := orderEmbOfFin_pair_eq 0 1 (by decide)
  obtain ⟨h02_0, h02_1⟩ := orderEmbOfFin_pair_eq 0 2 (by decide)
  obtain ⟨h03_0, h03_1⟩ := orderEmbOfFin_pair_eq 0 3 (by decide)
  obtain ⟨h12_0, h12_1⟩ := orderEmbOfFin_pair_eq 1 2 (by decide)
  obtain ⟨h13_0, h13_1⟩ := orderEmbOfFin_pair_eq 1 3 (by decide)
  obtain ⟨h23_0, h23_1⟩ := orderEmbOfFin_pair_eq 2 3 (by decide)
  ext i
  fin_cases i <;>
    simp only [TauCeti.plucker_apply, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      h01_0, h01_1, h02_0, h02_1, h03_0, h03_1, h12_0, h12_1, h13_0, h13_1, h23_0, h23_1] <;>
    rfl

@[simp]
theorem pluckerVec_self (u : Fin 4 → F) : pluckerVec u u = 0 := by
  ext i; fin_cases i <;> simp [mul_comm]

theorem pluckerVec_skew (u v : Fin 4 → F) : pluckerVec v u = -pluckerVec u v := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem pluckerVec_smul_left (c : F) (u v : Fin 4 → F) :
    pluckerVec (c • u) v = c • pluckerVec u v := by
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem pluckerVec_smul_right (c : F) (u v : Fin 4 → F) :
    pluckerVec u (c • v) = c • pluckerVec u v := by
  ext i; fin_cases i <;> simp <;> ring

theorem pluckerVec_add_left (u₁ u₂ v : Fin 4 → F) :
    pluckerVec (u₁ + u₂) v = pluckerVec u₁ v + pluckerVec u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

theorem pluckerVec_add_right (u v₁ v₂ : Fin 4 → F) :
    pluckerVec u (v₁ + v₂) = pluckerVec u v₁ + pluckerVec u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Every Plücker vector `pluckerVec u v` is isotropic for `kleinSixForm F`. -/
theorem kleinSixForm_pluckerVec (u v : Fin 4 → F) :
    kleinSixForm F (pluckerVec u v) = 0 := by
  simp [kleinSixForm_apply]; ring

/-- Explicit Laplace expansion of the determinant of a $4 \times 4$ row matrix. -/
theorem det_matrix_of_fin_four (r₀ r₁ r₂ r₃ : Fin 4 → F) :
    Matrix.det (Matrix.of ![r₀, r₁, r₂, r₃]) =
      (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) -
      (r₀ 0 * r₁ 2 - r₀ 2 * r₁ 0) * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) +
      (r₀ 0 * r₁ 3 - r₀ 3 * r₁ 0) * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1) +
      (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) -
      (r₀ 1 * r₁ 3 - r₀ 3 * r₁ 1) * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0) +
      (r₀ 2 * r₁ 3 - r₀ 3 * r₁ 2) * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue,
    Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    show (3 : Fin 4).val = 3 by decide,
    show Fin.succ (0 : Fin 3) = 1 by decide,
    show Fin.succ (1 : Fin 3) = 2 by decide,
    show Fin.succ (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (0 : Fin 4) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The polar pairing of `pluckerVec u₁ v₁` and `pluckerVec u₂ v₂` under `kleinSixForm F` equals
the $4 \times 4$ determinant `Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂])`. -/
theorem polar_kleinSixForm_pluckerVec_eq_det (u₁ v₁ u₂ v₂ : Fin 4 → F) :
    QuadraticMap.polar (kleinSixForm F) (pluckerVec u₁ v₁) (pluckerVec u₂ v₂) =
      Matrix.det (Matrix.of ![u₁, v₁, u₂, v₂]) := by
  rw [det_matrix_of_fin_four]
  simp only [polar_kleinSixForm_apply, pluckerVec_zero, pluckerVec_one, pluckerVec_two,
    pluckerVec_three, pluckerVec_four, pluckerVec_five]

end CommRing

section FieldPlucker

variable {F : Type*} [Field F]

private lemma mul_sub_mul_eq_zero_of_pluckerVec_eq_zero
    {u v : Fin 4 → F} (h : pluckerVec u v = 0) (i j : Fin 4) :
    u i * v j - u j * v i = 0 := by
  have h0 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa using congrFun h 0
  have h1 : u 0 * v 2 - u 2 * v 0 = 0 := by simpa using congrFun h 1
  have h2 : u 0 * v 3 - u 3 * v 0 = 0 := by simpa using congrFun h 2
  have h3 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa using congrFun h 3
  have h4 : u 1 * v 3 - u 3 * v 1 = 0 := by simpa using congrFun h 4
  have h5 : u 2 * v 3 - u 3 * v 2 = 0 := by simpa using congrFun h 5
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · exact h0
  · exact h1
  · exact h2
  · linear_combination -h0
  · ring
  · exact h3
  · exact h4
  · linear_combination -h1
  · linear_combination -h3
  · ring
  · exact h5
  · linear_combination -h2
  · linear_combination -h4
  · linear_combination -h5
  · ring

/-- `pluckerVec u v ≠ 0` if and only if `![u, v]` is linearly independent. -/
theorem pluckerVec_ne_zero_iff {u v : Fin 4 → F} :
    pluckerVec u v ≠ 0 ↔ LinearIndependent F ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h c hc ↦ ?_, fun hli h ↦ ?_⟩
  · have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc1 : c 1 = 0
    · have hu0 : u ≠ 0 := by rintro rfl; exact h (by ext i; fin_cases i <;> simp)
      have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hsum)).resolve_right hu0
      intro i; fin_cases i <;> assumption
    · exfalso; apply h
      have hv_eq : v = (-(c 1)⁻¹ * c 0) • u := by
        have h1 := congrArg ((c 1)⁻¹ • ·) hsum
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero] at h1
        rw [neg_mul, neg_smul]; exact eq_neg_of_add_eq_zero_right h1
      rw [hv_eq, pluckerVec_smul_right, pluckerVec_self, smul_zero]
  · have hu : u ≠ 0 := fun hu0 ↦
      one_ne_zero (hli ![1, 0] (by simp [Fin.sum_univ_two, hu0]) 0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hv_eq : (v i / u i) • u + (-1 : F) • v = 0 := by
      ext j
      have hij := mul_sub_mul_eq_zero_of_pluckerVec_eq_zero h i j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, Pi.zero_apply]
      rw [div_mul_eq_mul_div, add_neg_eq_zero, div_eq_iff hi]; linear_combination -hij
    exact one_ne_zero (neg_eq_zero.mp (hli ![v i / u i,
      -1] (by simpa [Fin.sum_univ_two] using hv_eq) 1))

/-- Explicit six-chart surjectivity of `pluckerVec` onto the affine cone
`{y | kleinSixForm F y = 0}`. -/
theorem exists_pluckerVec_eq_of_kleinSixForm_eq_zero {y : Fin 6 → F}
    (hy : kleinSixForm F y = 0) : ∃ u v : Fin 4 → F, pluckerVec u v = y := by
  rw [kleinSixForm_apply] at hy
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨0, 0, by ext i; fin_cases i <;> simp⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
    fin_cases k
    · change y 0 ≠ 0 at hk
      refine ⟨![1, 0, -y 3 / y 0, -y 4 / y 0], ![0, y 0, y 1, y 2], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination -hy
    · change y 1 ≠ 0 at hk
      refine ⟨![1, y 3 / y 1, 0, -y 5 / y 1], ![0, y 0, y 1, y 2], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination hy
    · change y 2 ≠ 0 at hk
      refine ⟨![1, y 4 / y 2, y 5 / y 2, 0], ![0, y 0, y 1, y 2], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination -hy
    · change y 3 ≠ 0 at hk
      refine ⟨![y 1 / y 3, 1, 0, -y 5 / y 3], ![-y 0, 0, y 3, y 4], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination -hy
    · change y 4 ≠ 0 at hk
      refine ⟨![y 2 / y 4, 1, y 5 / y 4, 0], ![-y 0, 0, y 3, y 4], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination hy
    · change y 5 ≠ 0 at hk
      refine ⟨![y 2 / y 5, y 4 / y 5, 1, 0], ![-y 1, -y 3, 0, y 5], ?_⟩
      ext i; fin_cases i <;> simp <;> field_simp [hk]; linear_combination -hy

/-- Explicit six-chart surjectivity onto nonzero isotropic vectors with linearly independent lifts.
-/
theorem exists_linearIndependent_pluckerVec_of_kleinSixForm_eq_zero {y : Fin 6 → F}
    (hy0 : y ≠ 0) (hy : kleinSixForm F y = 0) :
    ∃ u v : Fin 4 → F, LinearIndependent F ![u, v] ∧ pluckerVec u v = y := by
  obtain ⟨u, v, huv⟩ := exists_pluckerVec_eq_of_kleinSixForm_eq_zero hy
  exact ⟨u, v, pluckerVec_ne_zero_iff.mp (huv ▸ hy0), huv⟩

private lemma finrank_span_pair_eq {u v : Fin 4 → F} (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (Submodule.span F {u, v}) = 2 := by
  have hr : Set.range ![u, v] = {u, v} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

private lemma det_four_eq_zero_of_mem_span {u v w y : Fin 4 → F}
    (hw : w ∈ Submodule.span F {u, v}) : Matrix.det (Matrix.of ![u, v, w, y]) = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
  rw [det_matrix_of_fin_four]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The determinant of a $4 \times 4$ matrix with linearly independent rows is nonzero. -/
theorem det_ne_zero_of_linearIndependent_four {r : Fin 4 → Fin 4 → F}
    (hli : LinearIndependent F r) : (Matrix.of r).det ≠ 0 := by
  have hsp : Submodule.span F (Set.range r) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])
  let b : Module.Basis (Fin 4) F (Fin 4 → F) := Module.Basis.mk hli (by rw [hsp])
  have hmul := congrArg Matrix.det
    ((Pi.basisFun F (Fin 4)).toMatrix_mul_toMatrix b (Pi.basisFun F (Fin 4)))
  rw [Matrix.det_mul, Module.Basis.toMatrix_self, Matrix.det_one] at hmul
  have hmat : (Pi.basisFun F (Fin 4)).toMatrix b = (Matrix.of r)ᵀ := by
    ext i j; simp [b, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  rw [hmat, Matrix.det_transpose] at hmul
  exact left_ne_zero_of_mul_eq_one hmul

private lemma exists_det_four_ne_zero_of_notMem_span {u v w : Fin 4 → F}
    (hli : LinearIndependent F ![u, v]) (hw : w ∉ Submodule.span F {u, v}) :
    ∃ y : Fin 4 → F, Matrix.det (Matrix.of ![u, v, w, y]) ≠ 0 := by
  let S : Submodule F (Fin 4 → F) := Submodule.span F {u, v}
  have hdimSw : Module.finrank F ↥(S ⊔ F ∙ w) = 3 := by
    rw [Submodule.finrank_sup_span_singleton hw, finrank_span_pair_eq hli]
  have hne_top : S ⊔ F ∙ w ≠ ⊤ := fun htop ↦ by
    have h4 : Module.finrank F ↥(S ⊔ F ∙ w) = 4 := by rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S ⊔ F ∙ w := by
    by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
  refine ⟨y, det_ne_zero_of_linearIndependent_four ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • u + c 1 • v + c 2 • w + c 3 • y = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hc3 : c 3 = 0 := by
    by_contra h3; apply hy
    have hy_eq : y = (-(c 3)⁻¹ * c 0) • u + (-(c 3)⁻¹ * c 1) • v + (-(c 3)⁻¹ * c 2) • w := by
      have h1 := congrArg ((c 3)⁻¹ • ·) hsum
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] at h1
      rw [eq_neg_of_add_eq_zero_right h1]
      simp only [neg_add, neg_smul, neg_mul, add_assoc]
    rw [hy_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _))))
      (Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
  rw [hc3, zero_smul, add_zero] at hsum
  have hc2 : c 2 = 0 := by
    by_contra h2; apply hw
    have hw_eq : w = (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v := by
      have h1 := congrArg ((c 2)⁻¹ • ·) hsum
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at h1
      rw [eq_neg_of_add_eq_zero_right h1]
      simp only [neg_add, neg_smul, neg_mul]
    rw [hw_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
  rw [hc2, zero_smul, add_zero] at hsum
  have hc01 := (Fintype.linearIndependent_iff.mp hli) ![c 0,
    c 1] (by simpa [Fin.sum_univ_two] using hsum)
  intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2; exact hc3]

private lemma mem_span_of_pluckerVec_smul {u₁ v₁ u₂ v₂ w : Fin 4 → F} {c : Fˣ}
    (hc : c • pluckerVec u₂ v₂ = pluckerVec u₁ v₁)
    (h₂ : LinearIndependent F ![u₂, v₂]) (hw : w ∈ Submodule.span F {u₁, v₁}) :
    w ∈ Submodule.span F {u₂, v₂} := by
  by_contra hnot
  obtain ⟨y, hy⟩ := exists_det_four_ne_zero_of_notMem_span h₂ hnot
  apply hy
  rw [← polar_kleinSixForm_pluckerVec_eq_det]
  have hpol : QuadraticMap.polar (kleinSixForm F) (pluckerVec u₂ v₂) (pluckerVec w y) =
      (c : F)⁻¹ * QuadraticMap.polar (kleinSixForm F) (pluckerVec u₁ v₁) (pluckerVec w y) := by
    rw [← hc, Units.smul_def, QuadraticMap.polar_smul_left, smul_eq_mul,
      inv_mul_cancel_left₀ c.ne_zero]
  rw [hpol, polar_kleinSixForm_pluckerVec_eq_det, det_four_eq_zero_of_mem_span hw, mul_zero]

/-- Two linearly independent pairs in `Fin 4 → F` define the same projective point under
`pluckerVec` if and only if they span the same `2`-dimensional subspace. -/
theorem mk_pluckerVec_eq_mk_pluckerVec_iff {u₁ v₁ u₂ v₂ : Fin 4 → F}
    (h₁ : LinearIndependent F ![u₁, v₁]) (h₂ : LinearIndependent F ![u₂, v₂]) :
    Projectivization.mk F (pluckerVec u₁ v₁) (pluckerVec_ne_zero_iff.mpr h₁) =
        Projectivization.mk F (pluckerVec u₂ v₂) (pluckerVec_ne_zero_iff.mpr h₂) ↔
      Submodule.span F {u₁, v₁} = Submodule.span F {u₂, v₂} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
    have hle : Submodule.span F {u₁, v₁} ≤ Submodule.span F {u₂, v₂} := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨mem_span_of_pluckerVec_smul hc h₂ (Submodule.subset_span (Set.mem_insert u₁ _)),
        mem_span_of_pluckerVec_smul hc h₂ (Submodule.subset_span (Set.mem_insert_of_mem u₁ rfl))⟩
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_pair_eq h₁).trans (finrank_span_pair_eq h₂).symm)
  · have hu₁ : u₁ ∈ Submodule.span F {u₂, v₂} := h ▸ Submodule.subset_span (Set.mem_insert u₁ _)
    have hv₁ : v₁ ∈ Submodule.span F {u₂, v₂} :=
      h ▸ Submodule.subset_span (Set.mem_insert_of_mem u₁ rfl)
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu₁
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hv₁
    have hvec : pluckerVec (a • u₂ + b • v₂) (c • u₂ + d • v₂) =
        (a * d - b * c) • pluckerVec u₂ v₂ := by
      simp only [pluckerVec_add_left, pluckerVec_add_right, pluckerVec_smul_left,
        pluckerVec_smul_right, pluckerVec_self, pluckerVec_skew u₂ v₂, smul_zero, zero_add,
        add_zero, smul_neg, smul_smul]
      rw [sub_smul, mul_comm b c, mul_comm d a]; abel
    have hdet0 : a * d - b * c ≠ 0 := fun h0 ↦
      (pluckerVec_ne_zero_iff.mpr h₁) (by rw [hvec, h0, zero_smul])
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
      ⟨Units.mk0 (a * d - b * c) hdet0, by simpa [Units.smul_def] using hvec.symm⟩

end FieldPlucker

end PluckerCorrespondence

end Papers.arxiv_2405_11584
