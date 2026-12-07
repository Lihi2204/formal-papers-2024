module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Ricci--Bourguignon Almost
   Solitons with Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds",
   arXiv:2405.14364, https://arxiv.org/abs/2405.14364. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14364.Defs
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Five-Dimensional Solvable Lie Group Example with Vertical Potential (Subsection 3.2.1)

Formalization of Subsection 3.2.1 of Mancho Manev, *"Ricci--Bourguignon Almost Solitons with
Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds"*
(`arXiv:2405.14364v1`).

We construct the 5-dimensional simply connected solvable Lie group `ManevGroup5 p q`
(`ℝ⁴ ⋊_{A_{p,q}} ℝ`, `n = 2`) for arbitrary parameters `p, q ∈ ℝ`, verify its commutator table,
B-metric structure, Sasaki-like property, Riemann curvature table, `η`-Einstein Ricci tensor
`ρ = 4 η ⊗ η` (`τ = 4`, `τ^* = 0`, `τ̃ = 4`), and global `β`-RB-like almost soliton structure
with vertical potential `ϑ = -2 t ξ` for all `β ∈ ℝ` (including the critical value `β = -1 / 4`).

## Main declarations

- `ManevGroup5`, `manevOp4`, `manevAccR5`, `manevAccR5_halfDim`, `manevBasisVec`
  (`e₀, e₁, e₂, e₃, e₄`).
- `manevGroup5_commutators`, `manevAccR5_structure_table`, `manevAccR5_isSasakiLike`,
  `manevAccR5_standing_hypotheses_nonempty`, `manevAccR5_conformal_standing_hypotheses`,
  `manevAccR5_curvature_and_ricci`.
- `manevPotentialK`, `manevSolitonLambda`, `manevSolitonLambdaTilde`,
  `mdifferentiableAt_manevPotentialK`, `manevAccR5_isRBLikeAlmostSoliton`, and
  `source_erratum_lieDerivAssociatedMetric_counterexample`.

## Source correspondence

- `main.tex`: Subsection 3.2.1 (Eqs. (44)–(48), `main.tex:652-718`).
- See `README.md` (`Formalization Notes`) for the sign adjustment in `𝓛_ϑ g̃`
  (`4 (t - 1) η ⊗ η` in place of `4 (t + 1) η ⊗ η`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open TauCeti TauCeti.Manifold TauCeti.Manifold.AlmostContactBMetricStructure
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2405_14364

/-- Ambient horizontal Euclidean space `ℝ⁴`. -/
abbrev ManevHoriz4 := EuclideanSpace ℝ (Fin 4)

/-- Derivation operator `A_{p,q} : ℝ⁴ →L[ℝ] ℝ⁴` encoding the Lie bracket table:
`[e₀, e₁] = p e₂ + e₃ + q e₄`, `[e₀, e₂] = -p e₁ - q e₃ + e₄`,
`[e₀, e₃] = -e₁ - q e₂ + p e₄`, `[e₀, e₄] = q e₁ - e₂ - p e₃`. -/
def manevOp4 (p q : ℝ) : ManevHoriz4 →L[ℝ] ManevHoriz4 :=
  (LinearMap.mk (AddHom.mk
      (fun u : ManevHoriz4 ↦
        WithLp.toLp 2 ![-p * u 1 - u 2 + q * u 3, p * u 0 - q * u 2 - u 3,
          u 0 - q * u 1 - p * u 3, q * u 0 + u 1 + p * u 2])
      (fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)).toContinuousLinearMap

@[simp, grind =] theorem manevOp4_apply (p q : ℝ) (u : ManevHoriz4) :
    manevOp4 p q u =
      WithLp.toLp 2 ![-p * u 1 - u 2 + q * u 3, p * u 0 - q * u 2 - u 3,
        u 0 - q * u 1 - p * u 3, q * u 0 + u 1 + p * u 2] := by rfl

/-- The 5-dimensional simply connected solvable Lie group `ℝ⁴ ⋊_{A_{p,q}} ℝ` (`n = 2`). -/
abbrev ManevGroup5 (p q : ℝ) := TauCeti.SemidirectProdR (manevOp4 p q)

private def manevPhi4 : ManevHoriz4 →ₗ[ℝ] ManevHoriz4 where
  toFun u := WithLp.toLp 2 ![-u 2, -u 3, u 0, u 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private lemma manevPhi4_apply (u : ManevHoriz4) :
    manevPhi4 u = WithLp.toLp 2 ![-u 2, -u 3, u 0, u 1] := by rfl

private def manevPhiProd : (ManevHoriz4 × ℝ) →ₗ[ℝ] (ManevHoriz4 × ℝ) where
  toFun x := (manevPhi4 x.1, 0)
  map_add' x y := by
    ext i <;> [fin_cases i; skip] <;> simp [manevPhi4, add_comm]
  map_smul' r x := by
    ext i <;> [fin_cases i; skip] <;> simp [manevPhi4]

private def manevAlmostContact0 : TauCeti.AlmostContactStructure (ManevHoriz4 × ℝ) where
  φ := manevPhiProd
  ξ := (0, 1)
  η := LinearMap.snd ℝ ManevHoriz4 ℝ
  η_ξ := rfl
  φ_apply_φ x := by
    ext i <;> [fin_cases i; skip] <;> simp [manevPhiProd, manevPhi4]

private def manevHorizBilin4 : ManevHoriz4 →L[ℝ] ManevHoriz4 →L[ℝ] ℝ :=
  TauCeti.SemidirectProdR.diagSignBilin ![1, 1, -1, -1]

private lemma manevHorizBilin4_apply (u v : ManevHoriz4) :
    manevHorizBilin4 u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [manevHorizBilin4, TauCeti.SemidirectProdR.diagSignBilin_apply, Fin.sum_univ_four,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fin.isValue]
  ring

private def manevBilin0 : (ManevHoriz4 × ℝ) →L[ℝ] (ManevHoriz4 × ℝ) →L[ℝ] ℝ :=
  TauCeti.SemidirectProdR.blockBilin manevHorizBilin4 1

private lemma manevBilin0_apply (x y : ManevHoriz4 × ℝ) :
    manevBilin0 x y =
      x.1 0 * y.1 0 + x.1 1 * y.1 1 - x.1 2 * y.1 2 - x.1 3 * y.1 3 + x.2 * y.2 := by
  simp only [manevBilin0, TauCeti.SemidirectProdR.blockBilin_apply, manevHorizBilin4_apply]
  ring

private lemma isBMetric_manevBilin0 :
    manevAlmostContact0.IsBMetric manevBilin0.toBilinForm := by
  have hε : ∀ i : Fin 4, (![1, 1, -1, -1] : Fin 4 → ℝ) i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num
  refine (manevAlmostContact0.isBMetric_iff _).2
    ⟨TauCeti.SemidirectProdR.isSymm_blockBilin
        (TauCeti.SemidirectProdR.isSymm_diagSignBilin _) 1,
      TauCeti.SemidirectProdR.nondegenerate_blockBilin
        (TauCeti.SemidirectProdR.nondegenerate_diagSignBilin hε) one_ne_zero, fun x y ↦ ?_⟩
  simp [manevBilin0_apply, manevAlmostContact0, manevPhiProd, manevPhi4]
  ring

private def liftManevAC (p q : ℝ) :
    TauCeti.AlmostContactStructure
      (GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q)) where
  φ := (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).toLinearMap.comp
    (manevAlmostContact0.φ.comp
      (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.toLinearMap)
  ξ := TauCeti.SemidirectProdR.reebLie (manevOp4 p q)
  η := manevAlmostContact0.η.comp
    (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.toLinearMap
  η_ξ := by simp [manevAlmostContact0]
  φ_apply_φ v := by
    change TauCeti.SemidirectProdR.ofProd (manevOp4 p q) (manevAlmostContact0.φ
      ((TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm
        (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
          (manevAlmostContact0.φ ((TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm v))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, manevAlmostContact0.φ_apply_φ, map_add,
      map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      show manevAlmostContact0.ξ = (0, 1) from rfl,
      ← TauCeti.SemidirectProdR.reebLie_def]
    rfl

private lemma isBMetric_liftManevAC (p q : ℝ) :
    (liftManevAC p q).IsBMetric
      (TauCeti.SemidirectProdR.pullbackForm (manevOp4 p q) manevBilin0).toBilinForm :=
  ((liftManevAC p q).isBMetric_iff _).2
    ⟨TauCeti.SemidirectProdR.isSymm_pullbackForm _ isBMetric_manevBilin0.isSymm,
      TauCeti.SemidirectProdR.nondegenerate_pullbackForm _
        isBMetric_manevBilin0.nondegenerate, fun u v ↦ by
        have h := isBMetric_manevBilin0.apply_φ_φ
          ((TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm u)
          ((TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm v)
        simpa [liftManevAC] using h⟩

/-- Left-invariant almost contact B-metric structure `(φ, ξ, η, g)` on `ManevGroup5 p q`
(`n = 2`, signature `(3, 2)`). -/
def manevAccR5 (p q : ℝ) :
    AlmostContactBMetricStructure 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) :=
  leftInvariantAlmostContactBMetric (liftManevAC p q)
    (TauCeti.SemidirectProdR.pullbackForm (manevOp4 p q) manevBilin0)
    (isBMetric_liftManevAC p q)

/-- Half-dimension `n = 2` of `manevAccR5 p q` (5-dimensional manifold). -/
theorem manevAccR5_halfDim (p q : ℝ) : (manevAccR5 p q).halfDim = 2 := by
  rw [AlmostContactBMetricStructure.halfDim_def, Module.finrank_prod, finrank_euclideanSpace]
  norm_num

/-- Left-invariant frame `{e₀, e₁, e₂, e₃, e₄}` (`Fin 5`) in the Lie algebra of
`ManevGroup5 p q`, with `e₀ = ξ` and `e_{i+1} = horizLie (single i 1)`. -/
def manevBasisVec (p q : ℝ) (i : Fin 5) :
    GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) :=
  match i with
  | ⟨0, _⟩ => TauCeti.SemidirectProdR.reebLie (manevOp4 p q)
  | ⟨1, _⟩ => TauCeti.SemidirectProdR.horizLie (manevOp4 p q) (EuclideanSpace.single 0 1)
  | ⟨2, _⟩ => TauCeti.SemidirectProdR.horizLie (manevOp4 p q) (EuclideanSpace.single 1 1)
  | ⟨3, _⟩ => TauCeti.SemidirectProdR.horizLie (manevOp4 p q) (EuclideanSpace.single 2 1)
  | ⟨4, _⟩ => TauCeti.SemidirectProdR.horizLie (manevOp4 p q) (EuclideanSpace.single 3 1)

/-- Commutator relations of `ManevGroup5 p q`. -/
theorem manevGroup5_commutators (p q : ℝ) :
    let e := manevBasisVec p q
    ⁅e 0, e 1⁆ = p • e 2 + e 3 + q • e 4 ∧
      ⁅e 0, e 2⁆ = -p • e 1 - q • e 3 + e 4 ∧
      ⁅e 0, e 3⁆ = -e 1 - q • e 2 + p • e 4 ∧
      ⁅e 0, e 4⁆ = q • e 1 - e 2 - p • e 3 ∧
      (∀ i j : Fin 4, ⁅e i.succ, e j.succ⁆ = 0) := by
  dsimp only
  let A := manevOp4 p q
  let s (k : Fin 4) : ManevHoriz4 := EuclideanSpace.single k 1
  have h01 : A (s 0) = p • s 1 + s 2 + q • s 3 := by
    ext i; fin_cases i <;> simp [A, s, EuclideanSpace.single]
  have h02 : A (s 1) = -p • s 0 - q • s 2 + s 3 := by
    ext i; fin_cases i <;> simp [A, s, EuclideanSpace.single]
  have h03 : A (s 2) = -s 0 - q • s 1 + p • s 3 := by
    ext i; fin_cases i <;> simp [A, s, EuclideanSpace.single]
  have h04 : A (s 3) = q • s 0 - s 1 - p • s 2 := by
    ext i; fin_cases i <;> simp [A, s, EuclideanSpace.single]
  refine ⟨?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
  · change ⁅TauCeti.SemidirectProdR.reebLie A, TauCeti.SemidirectProdR.horizLie A (s 0)⁆ = _
    rw [TauCeti.SemidirectProdR.bracket_reebLie_horizLie, h01]
    apply (TauCeti.SemidirectProdR.ofProd A).symm.injective
    ext i <;> [fin_cases i; skip] <;>
      simp [manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, s, A]
  · change ⁅TauCeti.SemidirectProdR.reebLie A, TauCeti.SemidirectProdR.horizLie A (s 1)⁆ = _
    rw [TauCeti.SemidirectProdR.bracket_reebLie_horizLie, h02]
    apply (TauCeti.SemidirectProdR.ofProd A).symm.injective
    ext i <;> [fin_cases i; skip] <;>
      simp [manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, s, A]
  · change ⁅TauCeti.SemidirectProdR.reebLie A, TauCeti.SemidirectProdR.horizLie A (s 2)⁆ = _
    rw [TauCeti.SemidirectProdR.bracket_reebLie_horizLie, h03]
    apply (TauCeti.SemidirectProdR.ofProd A).symm.injective
    ext i <;> [fin_cases i; skip] <;>
      simp [manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, s, A]
  · change ⁅TauCeti.SemidirectProdR.reebLie A, TauCeti.SemidirectProdR.horizLie A (s 3)⁆ = _
    rw [TauCeti.SemidirectProdR.bracket_reebLie_horizLie, h04]
    apply (TauCeti.SemidirectProdR.ofProd A).symm.injective
    ext i <;> [fin_cases i; skip] <;>
      simp [manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, s, A]
  · fin_cases i <;> fin_cases j <;>
      exact TauCeti.SemidirectProdR.bracket_horizLie_horizLie _ _

/-- Structure table of `manevAccR5 p q` on `{e₀, e₁, e₂, e₃, e₄}`. -/
theorem manevAccR5_structure_table (p q : ℝ) (x : ManevGroup5 p q) :
    let S := manevAccR5 p q
    let X (i : Fin 5) := mulInvariantVectorField (manevBasisVec p q i) x
    S.metric x (X 0) (X 0) = 1 ∧ S.metric x (X 1) (X 1) = 1 ∧ S.metric x (X 2) (X 2) = 1 ∧
      S.metric x (X 3) (X 3) = -1 ∧ S.metric x (X 4) (X 4) = -1 ∧
      (∀ i j : Fin 5, i ≠ j → S.metric x (X i) (X j) = 0) ∧
      S.ξ x = X 0 ∧ S.φ x (X 1) = X 3 ∧ S.φ x (X 2) = X 4 ∧
      S.φ x (X 3) = -X 1 ∧ S.φ x (X 4) = -X 2 := by
  dsimp only
  have hneg (k : Fin 5) :
      -mulInvariantVectorField (manevBasisVec p q k) x =
        mulInvariantVectorField (-manevBasisVec p q k) x := by
    change -(mfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ManevHoriz4 × ℝ) (x * ·) 1
      (manevBasisVec p q k)) =
      mfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ManevHoriz4 × ℝ) (x * ·) 1 (-manevBasisVec p q k)
    rw [map_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i j hij ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.reebLie_def, manevBilin0_apply]
  · simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, manevBilin0_apply,
      EuclideanSpace.single]
  · simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, manevBilin0_apply,
      EuclideanSpace.single]
  · simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, manevBilin0_apply,
      EuclideanSpace.single]
  · simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, manevBilin0_apply,
      EuclideanSpace.single]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | simp [manevAccR5, manevBasisVec, TauCeti.SemidirectProdR.reebLie_def,
          TauCeti.SemidirectProdR.horizLie_def, manevBilin0_apply, EuclideanSpace.single]
  · simp [manevAccR5, manevBasisVec, liftManevAC]
  · simp only [manevAccR5, leftInvariantAlmostContactBMetric_φ_mulInvariant]
    congr 1; apply (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.injective
    ext i <;> [fin_cases i; skip] <;> simp [liftManevAC, manevAlmostContact0, manevPhiProd,
      manevPhi4, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, EuclideanSpace.single]
  · simp only [manevAccR5, leftInvariantAlmostContactBMetric_φ_mulInvariant]
    congr 1; apply (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.injective
    ext i <;> [fin_cases i; skip] <;> simp [liftManevAC, manevAlmostContact0, manevPhiProd,
      manevPhi4, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, EuclideanSpace.single]
  · rw [hneg 1]
    simp only [manevAccR5, leftInvariantAlmostContactBMetric_φ_mulInvariant]
    congr 1; apply (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.injective
    ext i <;> [fin_cases i; skip] <;> simp [liftManevAC, manevAlmostContact0, manevPhiProd,
      manevPhi4, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, EuclideanSpace.single]
  · rw [hneg 2]
    simp only [manevAccR5, leftInvariantAlmostContactBMetric_φ_mulInvariant]
    congr 1; apply (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.injective
    ext i <;> [fin_cases i; skip] <;> simp [liftManevAC, manevAlmostContact0, manevPhiProd,
      manevPhi4, manevBasisVec, TauCeti.SemidirectProdR.horizLie_def, EuclideanSpace.single]

private def manevTwist4 (p q : ℝ) : ManevHoriz4 →ₗ[ℝ] ManevHoriz4 where
  toFun v := WithLp.toLp 2 ![-p * v 1 + q * v 3, p * v 0 - q * v 2,
    -q * v 1 - p * v 3, q * v 0 + p * v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private def manevNablaProd (p q : ℝ) : (ManevHoriz4 × ℝ) →ₗ[ℝ] (ManevHoriz4 × ℝ) →ₗ[ℝ]
    (ManevHoriz4 × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (u.2 • manevTwist4 p q v.1 - v.2 • manevPhi4 u.1,
      manevHorizBilin4 u.1 (manevPhi4 v.1)))
    (fun u₁ u₂ v ↦ by
      ext i <;> [fin_cases i; skip] <;> simp [manevPhi4, manevHorizBilin4_apply] <;> ring)
    (fun r u v ↦ by
      ext i <;> [fin_cases i; skip] <;> simp [manevPhi4, manevHorizBilin4_apply] <;> ring)
    (fun u v₁ v₂ ↦ by
      ext i <;> [fin_cases i; skip] <;>
        simp [manevTwist4, manevPhi4, manevHorizBilin4_apply] <;> ring)
    (fun r u v ↦ by
      ext i <;> [fin_cases i; skip] <;>
        simp [manevTwist4, manevPhi4, manevHorizBilin4_apply] <;> ring)

private lemma manevAccR5_metric_eq (p q : ℝ) :
    (manevAccR5 p q).metric =
      TauCeti.SemidirectProdR.leftInvariantMetric (manevOp4 p q) manevBilin0
        isBMetric_manevBilin0.isSymm isBMetric_manevBilin0.nondegenerate := by
  ext y u v
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 p q) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  simp [manevAccR5, TauCeti.SemidirectProdR.leftInvariantMetric_def]

private lemma manevAccR5_cov_mulInvariant_ofProd (p q : ℝ) (u v : ManevHoriz4 × ℝ)
    (x : ManevGroup5 p q) :
    (manevAccR5 p q).cov
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd (manevOp4 p q) v)) x
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd (manevOp4 p q) u) x) =
      mulInvariantVectorField
        (TauCeti.SemidirectProdR.ofProd (manevOp4 p q) (manevNablaProd p q u v)) x := by
  refine TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq (manevOp4 p q) manevBilin0
    isBMetric_manevBilin0.isSymm isBMetric_manevBilin0.nondegenerate
    (cov := (manevAccR5 p q).cov)
    (manevAccR5_metric_eq p q ▸ (manevAccR5 p q).isLeviCivitaConnection)
    (v₁ := u) (v₂ := v) (c := manevNablaProd p q u v) (fun d ↦ ?_) x
  simp only [manevNablaProd, LinearMap.mk₂_apply, manevBilin0_apply, manevOp4_apply,
    manevTwist4, manevPhi4, manevHorizBilin4_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Fin.isValue]
  ring

private def manevNablaAlg (p q : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) :=
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  LinearMap.mk₂ ℝ (fun a c ↦ e (manevNablaProd p q (e.symm a) (e.symm c)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma manevAccR5_cov_mulInvariant (p q : ℝ)
    (a c : GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q)) (x : ManevGroup5 p q) :
    (manevAccR5 p q).cov (mulInvariantVectorField c) x (mulInvariantVectorField a x) =
      mulInvariantVectorField (manevNablaAlg p q a c) x := by
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  obtain ⟨u, rfl⟩ : ∃ u, e u = a := ⟨e.symm a, e.apply_symm_apply a⟩
  obtain ⟨v, rfl⟩ : ∃ v, e v = c := ⟨e.symm c, e.apply_symm_apply c⟩
  simpa [manevNablaAlg, e] using manevAccR5_cov_mulInvariant_ofProd p q u v x

/-- `manevAccR5 p q` is **Sasaki-like** for every `(p, q) ∈ ℝ²`. -/
theorem manevAccR5_isSasakiLike (p q : ℝ) : (manevAccR5 p q).IsSasakiLike := by
  rw [(manevAccR5 p q).isSasakiLike_iff_tensorF]
  intro x u v w
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 p q) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  obtain ⟨u₀, rfl⟩ : ∃ u₀, e u₀ = a := ⟨e.symm a, e.apply_symm_apply a⟩
  obtain ⟨v₀, rfl⟩ : ∃ v₀, e v₀ = b := ⟨e.symm b, e.apply_symm_apply b⟩
  obtain ⟨w₀, rfl⟩ : ∃ w₀, e w₀ = c := ⟨e.symm c, e.apply_symm_apply c⟩
  have hF := leftInvariantAlmostContactBMetric_tensorF_mulInvariant (liftManevAC p q)
    (TauCeti.SemidirectProdR.pullbackForm (manevOp4 p q) manevBilin0)
    (isBMetric_liftManevAC p q) (manevNablaAlg p q) (manevAccR5_cov_mulInvariant p q)
    (e u₀) (e v₀) (e w₀) x
  have hna : ∀ z₁ z₂, manevNablaAlg p q (e z₁) (e z₂) = e (manevNablaProd p q z₁ z₂) :=
    fun z₁ z₂ ↦ by simp [manevNablaAlg, e]
  have hφ : ∀ z : ManevHoriz4 × ℝ, (liftManevAC p q).φ (e z) = e (manevPhiProd z) := fun z ↦ by
    change e (manevPhiProd (e.symm (e z))) = _; rw [ContinuousLinearEquiv.symm_apply_apply]
  have hη : ∀ z : ManevHoriz4 × ℝ, (liftManevAC p q).η (e z) = z.2 := fun z ↦ by
    change (e.symm (e z)).2 = z.2; rw [ContinuousLinearEquiv.symm_apply_apply]
  change (leftInvariantAlmostContactBMetric (liftManevAC p q)
    (TauCeti.SemidirectProdR.pullbackForm (manevOp4 p q) manevBilin0)
    (isBMetric_liftManevAC p q)).tensorF x _ _ _ = _
  rw [hF, hφ, hna, hna, hφ, ← map_sub e, TauCeti.SemidirectProdR.pullbackForm_ofProd]
  simp only [manevAccR5, e, leftInvariantAlmostContactBMetric_metric_mulInvariant,
    leftInvariantAlmostContactBMetric_φ_mulInvariant,
    leftInvariantAlmostContactBMetric_η_mulInvariant, hφ, hη,
    TauCeti.SemidirectProdR.pullbackForm_ofProd, manevNablaProd, LinearMap.mk₂_apply,
    manevBilin0_apply, manevPhiProd, manevPhi4, manevTwist4,
    manevHorizBilin4_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fin.isValue]
  ring

private def manevOpRaw (p q : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p * u 1 - u 2 + q * u 3, p * u 0 - q * u 2 - u 3,
    u 0 - q * u 1 - p * u 3, q * u 0 + u 1 + p * u 2]

private def manevPhiRaw (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-u 2, -u 3, u 0, u 1]

private def manevTwistRaw (p q : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p * u 1 + q * u 3, p * u 0 - q * u 2, -q * u 1 - p * u 3, q * u 0 + p * u 2]

private def manevHorizBilinRaw (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3

private def manevBilinRaw (u v : (Fin 4 → ℝ) × ℝ) : ℝ :=
  manevHorizBilinRaw u.1 v.1 + u.2 * v.2

private def manevNablaRaw (p q : ℝ) (u v : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  (fun i ↦ u.2 * manevTwistRaw p q v.1 i - v.2 * manevPhiRaw u.1 i,
    manevHorizBilinRaw u.1 (manevPhiRaw v.1))

private lemma manevNablaProd_toRaw (p q : ℝ) (u v : (Fin 4 → ℝ) × ℝ) :
    manevNablaProd p q (WithLp.toLp 2 u.1, u.2) (WithLp.toLp 2 v.1, v.2) =
      (WithLp.toLp 2 (manevNablaRaw p q u v).1, (manevNablaRaw p q u v).2) := by
  ext i <;> [fin_cases i; skip] <;>
    simp [manevNablaProd, manevNablaRaw, manevTwist4, manevTwistRaw, manevPhi4, manevPhiRaw,
      manevHorizBilin4_apply, manevHorizBilinRaw]

private lemma manevOp4_toRaw (p q : ℝ) (u : Fin 4 → ℝ) :
    manevOp4 p q (WithLp.toLp 2 u) = WithLp.toLp 2 (manevOpRaw p q u) := by
  ext i; fin_cases i <;> simp [manevOp4_apply, manevOpRaw]

private lemma manevBilin0_toRaw (u v : (Fin 4 → ℝ) × ℝ) :
    manevBilin0 (WithLp.toLp 2 u.1, u.2) (WithLp.toLp 2 v.1, v.2) = manevBilinRaw u v := by
  simp [manevBilin0_apply, manevBilinRaw, manevHorizBilinRaw]

private def manevRawCurvEndo (p q : ℝ) (u v z : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  manevNablaRaw p q z (manevNablaRaw p q u v) -
    manevNablaRaw p q u (manevNablaRaw p q z v) -
    manevNablaRaw p q (z.2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q z.1, 0) v

private lemma manevOpRaw_add (p q : ℝ) (u v : Fin 4 → ℝ) :
    manevOpRaw p q (u + v) = manevOpRaw p q u + manevOpRaw p q v := by
  ext i; fin_cases i <;> simp [manevOpRaw] <;> ring

private lemma manevOpRaw_smul (p q r : ℝ) (u : Fin 4 → ℝ) :
    manevOpRaw p q (r • u) = r • manevOpRaw p q u := by
  ext i; fin_cases i <;> simp [manevOpRaw] <;> ring

private lemma manevNablaRaw_add_left (p q : ℝ) (z₁ z₂ w : (Fin 4 → ℝ) × ℝ) :
    manevNablaRaw p q (z₁ + z₂) w = manevNablaRaw p q z₁ w + manevNablaRaw p q z₂ w := by
  ext i <;> [fin_cases i; skip] <;>
    simp [manevNablaRaw, manevTwistRaw, manevPhiRaw, manevHorizBilinRaw] <;> ring

private lemma manevNablaRaw_add_right (p q : ℝ) (w z₁ z₂ : (Fin 4 → ℝ) × ℝ) :
    manevNablaRaw p q w (z₁ + z₂) = manevNablaRaw p q w z₁ + manevNablaRaw p q w z₂ := by
  ext i <;> [fin_cases i; skip] <;>
    simp [manevNablaRaw, manevTwistRaw, manevPhiRaw, manevHorizBilinRaw] <;> ring

private lemma manevNablaRaw_smul_left (p q r : ℝ) (z w : (Fin 4 → ℝ) × ℝ) :
    manevNablaRaw p q (r • z) w = r • manevNablaRaw p q z w := by
  ext i <;> [fin_cases i; skip] <;>
    simp [manevNablaRaw, manevTwistRaw, manevPhiRaw, manevHorizBilinRaw] <;> ring

private lemma manevNablaRaw_smul_right (p q r : ℝ) (w z : (Fin 4 → ℝ) × ℝ) :
    manevNablaRaw p q w (r • z) = r • manevNablaRaw p q w z := by
  ext i <;> [fin_cases i; skip] <;>
    simp [manevNablaRaw, manevTwistRaw, manevPhiRaw, manevHorizBilinRaw] <;> ring

private def manevRawCurvEndoLin (p q : ℝ) (u v : (Fin 4 → ℝ) × ℝ) :
    ((Fin 4 → ℝ) × ℝ) →ₗ[ℝ] ((Fin 4 → ℝ) × ℝ) where
  toFun := manevRawCurvEndo p q u v
  map_add' z₁ z₂ := by
    have h1 : ((z₁ + z₂).2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q (z₁ + z₂).1, (0 : ℝ)) =
        (z₁.2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q z₁.1, 0) +
          (z₂.2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q z₂.1, 0) := by
      ext i
      · simp only [Prod.fst_add, Prod.snd_add, manevOpRaw_add, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp
    simp only [manevRawCurvEndo, h1, manevNablaRaw_add_right, manevNablaRaw_add_left]
    module
  map_smul' r z := by
    have h1 : ((r • z).2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q (r • z).1, (0 : ℝ)) =
        r • (z.2 • manevOpRaw p q u.1 - u.2 • manevOpRaw p q z.1, (0 : ℝ)) := by
      ext i
      · simp only [Prod.smul_def, manevOpRaw_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp
    simp only [manevRawCurvEndo, h1, manevNablaRaw_smul_right, manevNablaRaw_smul_left,
      RingHom.id_apply]
    module

private lemma manevRawCurvEndoLin_trace (p q : ℝ) (u v : (Fin 4 → ℝ) × ℝ) :
    LinearMap.trace ℝ ((Fin 4 → ℝ) × ℝ) (manevRawCurvEndoLin p q u v) = 4 * (u.2 * v.2) := by
  let bas : Module.Basis (Fin 4 ⊕ Unit) ℝ ((Fin 4 → ℝ) × ℝ) :=
    (Pi.basisFun ℝ (Fin 4)).prod (Module.Basis.singleton Unit ℝ)
  rw [LinearMap.trace_eq_matrix_trace ℝ bas]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type,
    Fin.sum_univ_four, Fintype.univ_punit, Finset.sum_singleton, bas, Module.Basis.prod_apply,
    Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, Pi.basisFun_apply,
    Pi.basisFun_repr, Module.Basis.singleton_apply, Module.Basis.singleton_repr,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    manevRawCurvEndoLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hs0 : (Pi.single (0 : Fin 4) (1 : ℝ), (0 : ℝ)) = (![1, 0, 0, 0], 0) := by
    ext i <;> [fin_cases i; skip] <;> simp
  have hs1 : (Pi.single (1 : Fin 4) (1 : ℝ), (0 : ℝ)) = (![0, 1, 0, 0], 0) := by
    ext i <;> [fin_cases i; skip] <;> simp
  have hs2 : (Pi.single (2 : Fin 4) (1 : ℝ), (0 : ℝ)) = (![0, 0, 1, 0], 0) := by
    ext i <;> [fin_cases i; skip] <;> simp
  have hs3 : (Pi.single (3 : Fin 4) (1 : ℝ), (0 : ℝ)) = (![0, 0, 0, 1], 0) := by
    ext i <;> [fin_cases i; skip] <;> simp
  rw [hs0, hs1, hs2, hs3]
  simp only [manevRawCurvEndo, manevNablaRaw, manevOpRaw, manevTwistRaw,
    manevPhiRaw, manevHorizBilinRaw, Function.comp_apply, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Fin.isValue]
  ring

private def manevProdEquiv : ((Fin 4 → ℝ) × ℝ) ≃ₗ[ℝ] (ManevHoriz4 × ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.prodCongr (LinearEquiv.refl ℝ ℝ)

private def manevProdCurvEndo (p q : ℝ) (u v : ManevHoriz4 × ℝ) :
    (ManevHoriz4 × ℝ) →ₗ[ℝ] (ManevHoriz4 × ℝ) :=
  manevProdEquiv.conj (manevRawCurvEndoLin p q (u.1.ofLp, u.2) (v.1.ofLp, v.2))

private lemma manevProdCurvEndo_apply (p q : ℝ) (u v w : ManevHoriz4 × ℝ) :
    manevProdCurvEndo p q u v w =
      manevNablaProd p q w (manevNablaProd p q u v) -
        manevNablaProd p q u (manevNablaProd p q w v) -
        manevNablaProd p q (w.2 • manevOp4 p q u.1 - u.2 • manevOp4 p q w.1, 0) v := by
  have hu : u = (WithLp.toLp 2 u.1.ofLp, u.2) := rfl
  have hv : v = (WithLp.toLp 2 v.1.ofLp, v.2) := rfl
  have hw : w = (WithLp.toLp 2 w.1.ofLp, w.2) := rfl
  have hsmul' : ∀ (r : ℝ) (a : Fin 4 → ℝ) (s : ℝ) (b : Fin 4 → ℝ),
      (r • WithLp.toLp 2 a - s • WithLp.toLp 2 b, (0 : ℝ)) =
        (WithLp.toLp 2 (r • a - s • b, (0 : ℝ)).1, (r • a - s • b, (0 : ℝ)).2) :=
    fun _ _ _ _ ↦ rfl
  rw [hu, hv, hw,
    manevNablaProd_toRaw p q (u.1.ofLp, u.2) (v.1.ofLp, v.2),
    manevNablaProd_toRaw p q (w.1.ofLp, w.2) _,
    manevNablaProd_toRaw p q (w.1.ofLp, w.2) (v.1.ofLp, v.2),
    manevNablaProd_toRaw p q (u.1.ofLp, u.2) _,
    manevOp4_toRaw, manevOp4_toRaw, hsmul',
    manevNablaProd_toRaw p q _ (v.1.ofLp, v.2)]
  rfl

private lemma manevNablaProd_ricci_trace (p q : ℝ) (u v : ManevHoriz4 × ℝ) :
    LinearMap.trace ℝ (ManevHoriz4 × ℝ) (manevProdCurvEndo p q u v) = 4 * (u.2 * v.2) := by
  rw [manevProdCurvEndo, LinearMap.trace_conj',
    manevRawCurvEndoLin_trace p q (u.1.ofLp, u.2) (v.1.ofLp, v.2)]

private def manevRawVec : Fin 5 → (Fin 4 → ℝ) × ℝ
  | 0 => (0, 1)
  | 1 => (![1, 0, 0, 0], 0)
  | 2 => (![0, 1, 0, 0], 0)
  | 3 => (![0, 0, 1, 0], 0)
  | 4 => (![0, 0, 0, 1], 0)

private def manevProdVec (i : Fin 5) : ManevHoriz4 × ℝ :=
  (WithLp.toLp 2 (manevRawVec i).1, (manevRawVec i).2)

private lemma manevBasisVec_eq_ofProd (p q : ℝ) (i : Fin 5) :
    manevBasisVec p q i = TauCeti.SemidirectProdR.ofProd (manevOp4 p q) (manevProdVec i) := by
  fin_cases i
  · simp only [manevBasisVec, manevProdVec, manevRawVec, TauCeti.SemidirectProdR.reebLie_def,
      WithLp.toLp_zero]
  all_goals
    simp only [manevBasisVec, manevProdVec, manevRawVec, TauCeti.SemidirectProdR.horizLie_def]
    congr 2; ext j; fin_cases j <;> simp [EuclideanSpace.single]

private def manevRawCurv (p q : ℝ) (i j k l : Fin 5) : ℝ :=
  manevBilinRaw (manevRawCurvEndo p q (manevRawVec j) (manevRawVec k) (manevRawVec i))
    (manevRawVec l)

private lemma manevRawCurv_table (p q : ℝ) :
    manevRawCurv p q 0 1 1 0 = 1 ∧ manevRawCurv p q 0 2 2 0 = 1 ∧
      manevRawCurv p q 0 3 3 0 = -1 ∧ manevRawCurv p q 0 4 4 0 = -1 ∧
      manevRawCurv p q 1 2 3 4 = 1 ∧ manevRawCurv p q 1 4 3 2 = 1 ∧
      manevRawCurv p q 2 3 4 1 = 1 ∧ manevRawCurv p q 3 4 1 2 = 1 ∧
      manevRawCurv p q 1 3 3 1 = 1 ∧ manevRawCurv p q 2 4 4 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [manevRawCurv, manevRawCurvEndo, manevRawVec, manevNablaRaw, manevBilinRaw,
        manevOpRaw, manevTwistRaw, manevPhiRaw, manevHorizBilinRaw, Function.comp_apply,
        Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fin.isValue]
      ring

private lemma ofProd_symm_toLinearMap_apply (p q : ℝ) (u : ManevHoriz4 × ℝ) :
    (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm.toLinearMap
      (TauCeti.SemidirectProdR.ofProd (manevOp4 p q) u) = u :=
  (TauCeti.SemidirectProdR.ofProd (manevOp4 p q)).symm_apply_apply u

private lemma manevAccR5_isEtaEinstein (p q : ℝ) : (manevAccR5 p q).IsEtaEinstein 0 4 := by
  set S := manevAccR5 p q
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  have hna : ∀ a b, manevNablaAlg p q (e a) (e b) = e (manevNablaProd p q a b) := fun a b ↦ by
    change e (manevNablaProd p q (e.symm (e a)) (e.symm (e b))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [S.isEtaEinstein_iff]
  intro y a b
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 p q) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a₀, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq a
  obtain ⟨b₀, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq b
  obtain ⟨u, rfl⟩ : ∃ u, e u = a₀ := ⟨e.symm a₀, e.apply_symm_apply a₀⟩
  obtain ⟨v, rfl⟩ : ∃ v, e v = b₀ := ⟨e.symm b₀, e.apply_symm_apply b₀⟩
  rw [ricciTensor_mulInvariantVectorField_eq_trace (manevNablaAlg p q)
    (manevAccR5_cov_mulInvariant p q)]
  let φe : (ManevHoriz4 × ℝ) ≃ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ManevHoriz4 × ℝ) (ManevGroup5 p q) := e.toLinearEquiv
  have hconj : algCurvEndo (manevNablaAlg p q) (e u) (e v) =
      φe.conj (manevProdCurvEndo p q u v) := by
    ext c
    obtain ⟨w, rfl⟩ : ∃ w, e w = c := ⟨e.symm c, e.apply_symm_apply c⟩
    have hφe : φe.symm (e w) = w := e.symm_apply_apply w
    have hbr : ⁅e w, e u⁆ = e (w.2 • manevOp4 p q u.1 - u.2 • manevOp4 p q w.1, 0) :=
      TauCeti.SemidirectProdR.bracket_ofProd_eq w u
    simp only [algCurvEndo_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, φe, hφe,
      manevProdCurvEndo_apply, hbr, hna, map_sub]
  rw [hconj, LinearMap.trace_conj', manevNablaProd_ricci_trace]
  simp only [S, e, manevAccR5, leftInvariantAlmostContactBMetric_metric_mulInvariant,
    leftInvariantAlmostContactBMetric_η_mulInvariant,
    TauCeti.SemidirectProdR.pullbackForm_ofProd, liftManevAC, manevBilin0_apply,
    manevAlmostContact0, LinearMap.coe_comp, Function.comp_apply,
    ofProd_symm_toLinearMap_apply, LinearMap.snd_apply]
  ring

/-- Curvature tensor table and `η`-Einstein Ricci tensor `ρ = 4 η ⊗ η`
(`τ = 4`, `τ^* = 0`, `τ̃ = 4`) of `manevAccR5 p q`. -/
theorem manevAccR5_curvature_and_ricci (p q : ℝ) (x : ManevGroup5 p q) :
    let S := manevAccR5 p q
    let X (i : Fin 5) := mulInvariantVectorField (manevBasisVec p q i) x
    let R (i j k l : Fin 5) := S.metric x (S.cov.curvatureTensor x (X i) (X j) (X k)) (X l)
    R 0 1 1 0 = 1 ∧ R 0 2 2 0 = 1 ∧ R 0 3 3 0 = -1 ∧ R 0 4 4 0 = -1 ∧
      R 1 2 3 4 = 1 ∧ R 1 4 3 2 = 1 ∧ R 2 3 4 1 = 1 ∧ R 3 4 1 2 = 1 ∧
      R 1 3 3 1 = 1 ∧ R 2 4 4 2 = 1 ∧
      S.IsEtaEinstein 0 4 ∧ S.scalarCurvature x = 4 ∧
      S.starScalarCurvature x = 0 ∧ S.associatedScalarCurvature x = 4 := by
  dsimp only
  set S := manevAccR5 p q
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  have hna : ∀ a b, manevNablaAlg p q (e a) (e b) = e (manevNablaProd p q a b) := fun a b ↦ by
    change e (manevNablaProd p q (e.symm (e a)) (e.symm (e b))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hcurv (u v w z : ManevHoriz4 × ℝ) :
      S.metric x (S.cov.curvatureTensor x (mulInvariantVectorField (e u) x)
        (mulInvariantVectorField (e v) x) (mulInvariantVectorField (e w) x))
        (mulInvariantVectorField (e z) x) =
      manevBilin0 (manevNablaProd p q u (manevNablaProd p q v w) -
        manevNablaProd p q v (manevNablaProd p q u w) -
        manevNablaProd p q (u.2 • manevOp4 p q v.1 - v.2 • manevOp4 p q u.1, 0) w) z := by
    rw [curvatureTensor_mulInvariantVectorField (manevNablaAlg p q)
      (manevAccR5_cov_mulInvariant p q)]
    have hbr : ⁅e u, e v⁆ = e (u.2 • manevOp4 p q v.1 - v.2 • manevOp4 p q u.1, 0) :=
      TauCeti.SemidirectProdR.bracket_ofProd_eq u v
    rw [hna, hna, hna, hna, hbr, hna, ← map_sub e, ← map_sub e]
    change (leftInvariantAlmostContactBMetric (liftManevAC p q)
      (TauCeti.SemidirectProdR.pullbackForm (manevOp4 p q) manevBilin0)
      (isBMetric_liftManevAC p q)).metric x _ _ = _
    rw [leftInvariantAlmostContactBMetric_metric_mulInvariant,
      TauCeti.SemidirectProdR.pullbackForm_ofProd]
  have hbasis_curv (i j k l : Fin 5) :
      S.metric x (S.cov.curvatureTensor x
        (mulInvariantVectorField (manevBasisVec p q i) x)
        (mulInvariantVectorField (manevBasisVec p q j) x)
        (mulInvariantVectorField (manevBasisVec p q k) x))
        (mulInvariantVectorField (manevBasisVec p q l) x) =
      manevRawCurv p q i j k l := by
    rw [manevBasisVec_eq_ofProd, manevBasisVec_eq_ofProd, manevBasisVec_eq_ofProd,
      manevBasisVec_eq_ofProd, hcurv]
    simp only [manevProdVec, manevNablaProd_toRaw, manevOp4_toRaw]
    have hsub : ∀ a b : (Fin 4 → ℝ) × ℝ,
        (WithLp.toLp 2 a.1, a.2) - (WithLp.toLp 2 b.1, b.2) =
          (WithLp.toLp 2 (a - b).1, (a - b).2) := fun _ _ ↦ rfl
    have hsmul : ∀ (r : ℝ) (a : Fin 4 → ℝ) (s : ℝ) (b : Fin 4 → ℝ),
        (r • WithLp.toLp 2 a - s • WithLp.toLp 2 b, (0 : ℝ)) =
          (WithLp.toLp 2 (r • a - s • b, (0 : ℝ)).1, (r • a - s • b, (0 : ℝ)).2) :=
      fun _ _ _ _ ↦ rfl
    rw [hsmul, manevNablaProd_toRaw, hsub, hsub, manevBilin0_toRaw]
    rfl
  have heta : S.IsEtaEinstein 0 4 := manevAccR5_isEtaEinstein p q
  have hs := manevAccR5_isSasakiLike p q
  have hτ : S.scalarCurvature x = 4 := by
    rw [(S.isEtaEinstein_def 0 4).1 heta |>.scalarCurvature_eq x, manevAccR5_halfDim]; norm_num
  have hτstar : S.starScalarCurvature x = 0 := by
    rw [IsSasakiLike.starScalarCurvature_eq_of_isEinsteinLike
      ((S.isEtaEinstein_def 0 4).1 heta) x]
    norm_num
  have hτtilde : S.associatedScalarCurvature x = 4 := by
    rw [hs.associatedScalarCurvature_eq x, hτstar, manevAccR5_halfDim]
    norm_num
  obtain ⟨h01, h02, h03, h04, h12, h14, h23, h34, h13, h24⟩ := manevRawCurv_table p q
  exact ⟨(hbasis_curv 0 1 1 0).trans h01, (hbasis_curv 0 2 2 0).trans h02,
    (hbasis_curv 0 3 3 0).trans h03, (hbasis_curv 0 4 4 0).trans h04,
    (hbasis_curv 1 2 3 4).trans h12, (hbasis_curv 1 4 3 2).trans h14,
    (hbasis_curv 2 3 4 1).trans h23, (hbasis_curv 3 4 1 2).trans h34,
    (hbasis_curv 1 3 3 1).trans h13, (hbasis_curv 2 4 4 2).trans h24,
    heta, hτ, hτstar, hτtilde⟩

/-- Global vertical potential function `k(x) = -2 t` (`t = x.vert`). -/
def manevPotentialK {p q : ℝ} (x : ManevGroup5 p q) : ℝ := -2 * x.vert

/-- Unfolding lemma for `manevPotentialK`. -/
theorem manevPotentialK_def {p q : ℝ} (x : ManevGroup5 p q) :
    manevPotentialK x = -2 * x.vert := by
  unfold manevPotentialK; rfl

/-- Soliton function `λ(x) = 2 (t - 2 β)` (`t = x.vert`). -/
def manevSolitonLambda (β : ℝ) {p q : ℝ} (x : ManevGroup5 p q) : ℝ := 2 * (x.vert - 2 * β)

/-- Unfolding lemma for `manevSolitonLambda`. -/
theorem manevSolitonLambda_def (β : ℝ) {p q : ℝ} (x : ManevGroup5 p q) :
    manevSolitonLambda β x = 2 * (x.vert - 2 * β) := by
  unfold manevSolitonLambda; rfl

/-- Associated soliton function `λ̃(x) = -2 (t + 2 β)` (`t = x.vert`). -/
def manevSolitonLambdaTilde (β : ℝ) {p q : ℝ} (x : ManevGroup5 p q) : ℝ := -2 * (x.vert + 2 * β)

/-- Unfolding lemma for `manevSolitonLambdaTilde`. -/
theorem manevSolitonLambdaTilde_def (β : ℝ) {p q : ℝ} (x : ManevGroup5 p q) :
    manevSolitonLambdaTilde β x = -2 * (x.vert + 2 * β) := by
  unfold manevSolitonLambdaTilde; rfl

private lemma vert_eq_comp_toProdDiffeomorph (p q : ℝ) :
    (fun y : ManevGroup5 p q ↦ y.vert) =
      (ContinuousLinearMap.snd ℝ ManevHoriz4 ℝ) ∘
        TauCeti.SemidirectProdR.toProdDiffeomorph (manevOp4 p q) :=
  funext fun y ↦ by simp [TauCeti.SemidirectProdR.vert_def]

private lemma mdifferentiableAt_vert {p q : ℝ} (x : ManevGroup5 p q) :
    MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) (fun y : ManevGroup5 p q ↦ y.vert) x := by
  rw [vert_eq_comp_toProdDiffeomorph]
  exact (ContinuousLinearMap.snd ℝ ManevHoriz4 ℝ).differentiableAt.mdifferentiableAt.comp x
    ((TauCeti.SemidirectProdR.toProdDiffeomorph (manevOp4 p q)).contMDiff.mdifferentiableAt
      (by simp) (x := x))

private lemma mvfderiv_vert_apply {p q : ℝ} (x : ManevGroup5 p q)
    (v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 p q ↦ y.vert) x v =
      (manevAccR5 p q).η x v := by
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 p q) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 p q)
  obtain ⟨u, rfl⟩ : ∃ u, e u = a := ⟨e.symm a, e.apply_symm_apply a⟩
  have h1 : mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 p q ↦ y.vert) x
      (mulInvariantVectorField (e u) x) =
      mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ)
        ((ContinuousLinearMap.snd ℝ ManevHoriz4 ℝ) ∘
          TauCeti.SemidirectProdR.toProdDiffeomorph (manevOp4 p q)) x
        (mulInvariantVectorField (e u) x) :=
    congrArg (fun h : ManevGroup5 p q → ℝ ↦
      mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) h x (mulInvariantVectorField (e u) x))
      (vert_eq_comp_toProdDiffeomorph p q)
  rw [h1, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp_apply x
      (ContinuousLinearMap.snd ℝ ManevHoriz4 ℝ).differentiableAt.mdifferentiableAt
      ((TauCeti.SemidirectProdR.toProdDiffeomorph (manevOp4 p q)).contMDiff.mdifferentiableAt
        (by simp) (x := x)),
    ((ContinuousLinearMap.snd ℝ ManevHoriz4 ℝ).hasFDerivAt
      (x := (TauCeti.SemidirectProdR.toProdDiffeomorph (manevOp4 p q)) x)).hasMFDerivAt.mfderiv,
    TauCeti.SemidirectProdR.mfderiv_toProdDiffeomorph,
    TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd]
  simp only [e, manevAccR5, leftInvariantAlmostContactBMetric_η_mulInvariant, liftManevAC,
    manevAlmostContact0, LinearMap.coe_comp, Function.comp_apply,
    ofProd_symm_toLinearMap_apply, LinearMap.snd_apply]
  rfl

private lemma mvfderiv_manevPotentialK {p q : ℝ} (x : ManevGroup5 p q)
    (v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (@manevPotentialK p q) x v = -2 * (manevAccR5 p q).η x v := by
  have hfun : (@manevPotentialK p q) = fun y ↦ (-2 : ℝ) * y.vert := rfl
  rw [hfun, mvfderiv_fun_mul (mdifferentiableAt_const (c := (-2 : ℝ))) (mdifferentiableAt_vert x),
    add_apply, smul_apply, mvfderiv_const]
  simp only [zero_apply, smul_zero, add_zero, smul_eq_mul, mvfderiv_vert_apply]

/-- Pointwise differentiability of the global vertical potential function `manevPotentialK`. -/
theorem mdifferentiableAt_manevPotentialK {p q : ℝ} (x : ManevGroup5 p q) :
    MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) (@manevPotentialK p q) x :=
  (mdifferentiableAt_const (c := (-2 : ℝ))).mul (mdifferentiableAt_vert x)

/-- On `manevAccR5 p q`, the vertical potential `ϑ = -2 t ξ` with `λ = 2 (t - 2 β)` and
`λ̃ = -2 (t + 2 β)` defines a global `β`-RB-like almost soliton for **every** `β ∈ ℝ`
(including `β = -1 / 4`), with `𝓛_ϑ g = 4 t g̃ - 4 (t + 1) η ⊗ η` and
`𝓛_ϑ g̃ = -4 t g + 4 (t - 1) η ⊗ η`. -/
theorem manevAccR5_isRBLikeAlmostSoliton (p q β : ℝ) :
    IsRBLikeAlmostSoliton (manevAccR5 p q) β
        (fun x ↦ manevPotentialK x • (manevAccR5 p q).ξ x)
        (manevSolitonLambda β) (manevSolitonLambdaTilde β) ∧
      (∀ (x : ManevGroup5 p q) (u v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x),
        (manevAccR5 p q).metric.lieDerivMetric (manevAccR5 p q).cov
            (fun y ↦ manevPotentialK y • (manevAccR5 p q).ξ y) x u v =
          4 * x.vert * (manevAccR5 p q).associatedMetric x u v -
            4 * (x.vert + 1) * ((manevAccR5 p q).η x u * (manevAccR5 p q).η x v)) ∧
      (∀ (x : ManevGroup5 p q) (u v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x),
        (manevAccR5 p q).associatedMetric.lieDerivMetric (manevAccR5 p q).associatedCov
            (fun y ↦ manevPotentialK y • (manevAccR5 p q).ξ y) x u v =
          -4 * x.vert * (manevAccR5 p q).metric x u v +
            4 * (x.vert - 1) * ((manevAccR5 p q).η x u * (manevAccR5 p q).η x v)) := by
  set S := manevAccR5 p q
  have hs := manevAccR5_isSasakiLike p q
  have hLg : ∀ (x : ManevGroup5 p q) (u v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x),
      S.metric.lieDerivMetric S.cov (fun y ↦ manevPotentialK y • S.ξ y) x u v =
        4 * x.vert * S.associatedMetric x u v - 4 * (x.vert + 1) * (S.η x u * S.η x v) := by
    intro x u v
    rw [hs.lieDerivMetric_smul_ξ (mdifferentiableAt_manevPotentialK x) u v,
      mvfderiv_manevPotentialK x u, mvfderiv_manevPotentialK x v]
    unfold manevPotentialK
    ring
  have hLgTilde : ∀ (x : ManevGroup5 p q) (u v : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x),
      S.associatedMetric.lieDerivMetric S.associatedCov
        (fun y ↦ manevPotentialK y • S.ξ y) x u v =
        -4 * x.vert * S.metric x u v + 4 * (x.vert - 1) * (S.η x u * S.η x v) := by
    intro x u v
    rw [hs.lieDerivAssociatedMetric_smul_ξ (mdifferentiableAt_manevPotentialK x) u v,
      mvfderiv_manevPotentialK x u, mvfderiv_manevPotentialK x v]
    unfold manevPotentialK
    ring
  refine ⟨(isRBLikeAlmostSoliton_iff S β _ _ _).2
    ⟨fun x ↦ (mdifferentiableAt_manevPotentialK x).smul_section (S.mdifferentiableAt_ξ x),
      fun x u v ↦ ?_⟩, hLg, hLgTilde⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heta, hτ, _, hτtilde⟩ :=
    manevAccR5_curvature_and_ricci p q x
  rw [hLg x u v, hLgTilde x u v, hτ, hτtilde, (S.isEtaEinstein_iff 0 4).1 heta x u v]
  unfold manevSolitonLambda manevSolitonLambdaTilde
  ring

/-- Counterexample for the printed `4 (t + 1)` sign: the formula
`𝓛_ϑ g̃ = -4 t g + 4 (t + 1) η ⊗ η` fails at `(ξ, ξ)` (`-4 ≠ +4`). -/
theorem source_erratum_lieDerivAssociatedMetric_counterexample (p q : ℝ)
    (x : ManevGroup5 p q) :
    let S := manevAccR5 p q
    let ϑ : Π y : ManevGroup5 p q, TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) y :=
      fun y ↦ manevPotentialK y • S.ξ y
    S.associatedMetric.lieDerivMetric S.associatedCov ϑ x (S.ξ x) (S.ξ x) ≠
      -4 * x.vert * S.metric x (S.ξ x) (S.ξ x) +
        4 * (x.vert + 1) * (S.η x (S.ξ x) * S.η x (S.ξ x)) := by
  dsimp only
  obtain ⟨_, _, hLgTilde⟩ := manevAccR5_isRBLikeAlmostSoliton p q 0
  rw [hLgTilde x ((manevAccR5 p q).ξ x) ((manevAccR5 p q).ξ x),
    (manevAccR5 p q).metric_ξ_ξ x, (manevAccR5 p q).η_ξ x]
  intro h; linarith

/-- Non-vacuity witness for the standing Sasaki-like hypotheses (`Nonempty`, `IsSasakiLike`,
and `1 ≤ halfDim`) on the 5-dimensional solvable Lie group `ManevGroup5 0 0`. -/
theorem manevAccR5_standing_hypotheses_nonempty :
    Nonempty (ManevGroup5 0 0) ∧ (manevAccR5 0 0).IsSasakiLike ∧ 1 ≤ (manevAccR5 0 0).halfDim :=
  ⟨⟨1⟩, manevAccR5_isSasakiLike 0 0, by rw [manevAccR5_halfDim]; norm_num⟩

private lemma mvfderiv_cos_vert (x : ManevGroup5 0 0)
    (u : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 0 0 ↦ Real.cos y.vert) x u =
      -Real.sin x.vert * (manevAccR5 0 0).η x u := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) (Real.cos ∘ fun y : ManevGroup5 0 0 ↦ y.vert)
    x u = _
  rw [mfderiv_comp_apply x (Real.hasDerivAt_cos x.vert).differentiableAt.mdifferentiableAt
      (mdifferentiableAt_vert x),
    (Real.hasDerivAt_cos x.vert).hasFDerivAt.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin x.vert))
    (mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 0 0 ↦ y.vert) x u) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mvfderiv_vert_apply]
  ring

private lemma mvfderiv_sin_vert (x : ManevGroup5 0 0)
    (u : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 0 0 ↦ Real.sin y.vert) x u =
      Real.cos x.vert * (manevAccR5 0 0).η x u := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) (Real.sin ∘ fun y : ManevGroup5 0 0 ↦ y.vert)
    x u = _
  rw [mfderiv_comp_apply x (Real.hasDerivAt_sin x.vert).differentiableAt.mdifferentiableAt
      (mdifferentiableAt_vert x),
    (Real.hasDerivAt_sin x.vert).hasFDerivAt.hasMFDerivAt.mfderiv]
  change (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos x.vert))
    (mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y : ManevGroup5 0 0 ↦ y.vert) x u) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mvfderiv_vert_apply]
  ring

private lemma manevAccR5_zero_cov_X1 (x : ManevGroup5 0 0)
    (u : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    (manevAccR5 0 0).cov (mulInvariantVectorField (manevBasisVec 0 0 1)) x u =
      (manevAccR5 0 0).metric x u (mulInvariantVectorField (manevBasisVec 0 0 3) x) •
        (manevAccR5 0 0).ξ x := by
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 0 0) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 0 0)
  obtain ⟨u₀, rfl⟩ : ∃ u₀, e u₀ = a := ⟨e.symm a, e.apply_symm_apply a⟩
  have hX1e : mulInvariantVectorField (manevBasisVec 0 0 1) =
      mulInvariantVectorField (e (manevProdVec 1)) := by
    funext y; simp [manevBasisVec_eq_ofProd, e]
  have hX3e : mulInvariantVectorField (manevBasisVec 0 0 3) x =
      mulInvariantVectorField (e (manevProdVec 3)) x := by
    simp [manevBasisVec_eq_ofProd, e]
  have hξe : (manevAccR5 0 0).ξ x = mulInvariantVectorField (e (0, 1)) x := by
    simp [manevAccR5, liftManevAC, e, TauCeti.SemidirectProdR.reebLie_def]
  have hnp : manevNablaProd 0 0 u₀ (manevProdVec 1) = (0, manevBilin0 u₀ (manevProdVec 3)) := by
    ext i <;> [fin_cases i; skip] <;>
      simp [manevNablaProd, manevTwist4, manevPhi4, manevHorizBilin4_apply, manevBilin0_apply,
        manevProdVec, manevRawVec]
  rw [hX1e, manevAccR5_cov_mulInvariant_ofProd, hnp, hX3e, hξe,
    show (manevAccR5 0 0).metric x (mulInvariantVectorField (e u₀) x)
      (mulInvariantVectorField (e (manevProdVec 3)) x) = manevBilin0 u₀ (manevProdVec 3) by
      simp [manevAccR5, leftInvariantAlmostContactBMetric_metric_mulInvariant, e]]
  apply (tangentSpaceCastModel 𝓘(ℝ, ManevHoriz4 × ℝ) x).injective
  simp only [e, map_smul,
    TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd, Prod.smul_mk,
    smul_zero, smul_eq_mul, mul_one, map_zero]

private lemma manevAccR5_zero_cov_X3 (x : ManevGroup5 0 0)
    (u : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
    (manevAccR5 0 0).cov (mulInvariantVectorField (manevBasisVec 0 0 3)) x u =
      -(manevAccR5 0 0).metric x u (mulInvariantVectorField (manevBasisVec 0 0 1) x) •
        (manevAccR5 0 0).ξ x := by
  have : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) 1 (ManevGroup5 0 0) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  let e := TauCeti.SemidirectProdR.ofProd (manevOp4 0 0)
  obtain ⟨u₀, rfl⟩ : ∃ u₀, e u₀ = a := ⟨e.symm a, e.apply_symm_apply a⟩
  have hX3e : mulInvariantVectorField (manevBasisVec 0 0 3) =
      mulInvariantVectorField (e (manevProdVec 3)) := by
    funext y; simp [manevBasisVec_eq_ofProd, e]
  have hX1e : mulInvariantVectorField (manevBasisVec 0 0 1) x =
      mulInvariantVectorField (e (manevProdVec 1)) x := by
    simp [manevBasisVec_eq_ofProd, e]
  have hξe : (manevAccR5 0 0).ξ x = mulInvariantVectorField (e (0, 1)) x := by
    simp [manevAccR5, liftManevAC, e, TauCeti.SemidirectProdR.reebLie_def]
  have hnp : manevNablaProd 0 0 u₀ (manevProdVec 3) = (0, -manevBilin0 u₀ (manevProdVec 1)) := by
    ext i <;> [fin_cases i; skip] <;>
      simp [manevNablaProd, manevTwist4, manevPhi4, manevHorizBilin4_apply, manevBilin0_apply,
        manevProdVec, manevRawVec]
  rw [hX3e, manevAccR5_cov_mulInvariant_ofProd, hnp, hX1e, hξe,
    show (manevAccR5 0 0).metric x (mulInvariantVectorField (e u₀) x)
      (mulInvariantVectorField (e (manevProdVec 1)) x) = manevBilin0 u₀ (manevProdVec 1) by
      simp [manevAccR5, leftInvariantAlmostContactBMetric_metric_mulInvariant, e]]
  apply (tangentSpaceCastModel 𝓘(ℝ, ManevHoriz4 × ℝ) x).injective
  simp only [e, map_smul,
    TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd, Prod.smul_mk,
    smul_zero, smul_eq_mul, mul_one, map_zero]

private lemma conformal_metric_of_cov_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : AlmostContactBMetricStructure I M)
    (X1 X3 : Π x : M, TangentSpace I x) (cf sf : M → ℝ)
    (hϑ_diff : ∀ x : M, MDiffAt (T% (fun y ↦ cf y • X1 y + (-sf y) • X3 y)) x)
    (hcovϑ : ∀ (x : M) (u : TangentSpace I x),
      S.cov (fun y ↦ cf y • X1 y + (-sf y) • X3 y) x u =
        -S.η x u • (sf x • X1 x + cf x • X3 x) +
          (cf x * S.metric x u (X3 x) + sf x * S.metric x u (X1 x)) • S.ξ x) :
    IsConformalField S.metric (fun y ↦ cf y • X1 y + (-sf y) • X3 y) (fun _ ↦ 0) := by
  refine (isConformalField_iff S.metric _ _).2 ⟨hϑ_diff, fun x u v ↦ ?_⟩
  rw [← S.cov_def, ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcovϑ x u, hcovϑ x v]
  simp only [add_apply, smul_apply, map_add, map_smul, S.metric_ξ_apply, S.metric_apply_ξ,
    smul_eq_mul, mul_zero, zero_mul]
  rw [S.metric.apply_comm x (X1 x) v, S.metric.apply_comm x (X3 x) v]
  ring

private lemma conformal_associatedMetric_of_cov_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : AlmostContactBMetricStructure I M) (hs : S.IsSasakiLike)
    (X1 X3 : Π x : M, TangentSpace I x) (cf sf : M → ℝ)
    (hϑ_diff : ∀ x : M, MDiffAt (T% (fun y ↦ cf y • X1 y + (-sf y) • X3 y)) x)
    (hφX1 : ∀ x : M, S.φ x (X1 x) = X3 x)
    (hφX3 : ∀ x : M, S.φ x (X3 x) = -X1 x)
    (hcovϑ : ∀ (x : M) (u : TangentSpace I x),
      S.cov (fun y ↦ cf y • X1 y + (-sf y) • X3 y) x u =
        -S.η x u • (sf x • X1 x + cf x • X3 x) +
          (cf x * S.metric x u (X3 x) + sf x * S.metric x u (X1 x)) • S.ξ x) :
    IsConformalField S.associatedMetric (fun y ↦ cf y • X1 y + (-sf y) • X3 y) (fun _ ↦ 0) := by
  refine (isConformalField_iff S.associatedMetric _ _).2 ⟨hϑ_diff, fun x u v ↦ ?_⟩
  have hφϑ : S.φ x (cf x • X1 x + (-sf x) • X3 x) = sf x • X1 x + cf x • X3 x := by
    simp only [map_add, map_smul, hφX1 x, hφX3 x]
    module
  have hηX1 : S.η x (X1 x) = 0 := by
    rw [← neg_neg (X1 x), ← hφX3 x, map_neg, S.η_φ, neg_zero]
  have hηX3 : S.η x (X3 x) = 0 := by
    rw [← hφX1 x, S.η_φ]
  have hcovA (w : TangentSpace I x) :
      S.associatedCov (fun y ↦ cf y • X1 y + (-sf y) • X3 y) x w =
        -S.η x w • (sf x • X1 x + cf x • X3 x) +
          S.metric x (S.φ x w) (S.φ x (cf x • X1 x + (-sf x) • X3 x)) • S.ξ x := by
    rw [hs.associatedCov_eq (hϑ_diff x) w, hcovϑ x w, hφϑ]
    have hmw : S.metric x w (sf x • X1 x + cf x • X3 x) =
        cf x * S.metric x w (X3 x) + sf x * S.metric x w (X1 x) := by
      simp only [map_add, map_smul, smul_eq_mul]; ring
    rw [hmw]
    module
  have hassoc (w w' : TangentSpace I x) :
      S.associatedMetric x (S.associatedCov (fun y ↦ cf y • X1 y + (-sf y) • X3 y) x w) w' =
        -S.η x w * (sf x * S.metric x w' (X3 x) - cf x * S.metric x w' (X1 x)) +
          (sf x * S.metric x w (X3 x) - cf x * S.metric x w (X1 x)) * S.η x w' := by
    have hm1 : S.metric x (X1 x) (S.φ x w') = S.metric x w' (X3 x) := by
      rw [← S.metric_φ_apply, hφX1 x, S.metric.apply_comm]
    have hm3 : S.metric x (X3 x) (S.φ x w') = -S.metric x w' (X1 x) := by
      rw [← S.metric_φ_apply, hφX3 x, map_neg, neg_apply, S.metric.apply_comm]
    have hn1 : S.metric x (S.φ x w) (X1 x) = S.metric x w (X3 x) := by
      rw [S.metric_φ_apply, hφX1 x]
    have hn3 : S.metric x (S.φ x w) (X3 x) = -S.metric x w (X1 x) := by
      rw [S.metric_φ_apply, hφX3 x, map_neg]
    rw [hcovA w]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, S.associatedMetric_apply,
      S.η_ξ, S.metric_ξ_apply, S.η_φ, hηX1, hηX3, hφϑ, hm1, hm3, hn1, hn3]
    ring
  rw [← S.associatedCov_def, ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    S.associatedMetric.apply_comm x u _, hassoc u v, hassoc v u]
  ring

/-- Non-degenerate joint-hypothesis witness for the conformal-potential Sasaki-like hypotheses:
on `ManevGroup5 0 0` equipped with `manevAccR5 0 0`, the nowhere-vanishing horizontal field
`ϑ(x) = cos(x.vert) • e₁ - sin(x.vert) • e₃` satisfies `IsConformalField` (in fact Killing,
`ψ = ψ̃ = 0`) with respect to both `g` and `g̃`. -/
theorem manevAccR5_conformal_standing_hypotheses :
    ∃ (ϑ : Π x : ManevGroup5 0 0, TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x),
      (∃ x : ManevGroup5 0 0, ϑ x ≠ 0) ∧
      Nonempty (ManevGroup5 0 0) ∧
      (manevAccR5 0 0).IsSasakiLike ∧
      1 ≤ (manevAccR5 0 0).halfDim ∧
      IsConformalField (manevAccR5 0 0).metric ϑ (fun _ ↦ 0) ∧
      IsConformalField (manevAccR5 0 0).associatedMetric ϑ (fun _ ↦ 0) := by
  set S := manevAccR5 0 0
  have hs : S.IsSasakiLike := manevAccR5_isSasakiLike 0 0
  have hmul : ContMDiffMul 𝓘(ℝ, ManevHoriz4 × ℝ) ∞ (ManevGroup5 0 0) :=
    ContMDiffMul.of_le (n := ∞) le_rfl
  let X1 : Π x : ManevGroup5 0 0, TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x :=
    fun x ↦ mulInvariantVectorField (manevBasisVec 0 0 1) x
  let X3 : Π x : ManevGroup5 0 0, TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x :=
    fun x ↦ mulInvariantVectorField (manevBasisVec 0 0 3) x
  let cf : ManevGroup5 0 0 → ℝ := fun x ↦ Real.cos x.vert
  let sf : ManevGroup5 0 0 → ℝ := fun x ↦ Real.sin x.vert
  let ϑ : Π x : ManevGroup5 0 0, TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x :=
    fun x ↦ cf x • X1 x + (-sf x) • X3 x
  have hX1_diff : ∀ x : ManevGroup5 0 0,
      MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ManevHoriz4 × ℝ).tangent (T% X1) x :=
    fun x ↦
      (contMDiff_mulInvariantVectorField (manevBasisVec 0 0 1)).mdifferentiable (by simp) x
  have hX3_diff : ∀ x : ManevGroup5 0 0,
      MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ManevHoriz4 × ℝ).tangent (T% X3) x :=
    fun x ↦
      (contMDiff_mulInvariantVectorField (manevBasisVec 0 0 3)).mdifferentiable (by simp) x
  have hcf_diff : ∀ x : ManevGroup5 0 0,
      MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) cf x := fun x ↦
    (Real.hasDerivAt_cos x.vert).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiableAt_vert x)
  have hsf_diff : ∀ x : ManevGroup5 0 0,
      MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ℝ) sf x := fun x ↦
    (Real.hasDerivAt_sin x.vert).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiableAt_vert x)
  have hϑ_diff : ∀ x : ManevGroup5 0 0,
      MDifferentiableAt 𝓘(ℝ, ManevHoriz4 × ℝ) 𝓘(ℝ, ManevHoriz4 × ℝ).tangent (T% ϑ) x := fun x ↦
    mdifferentiableAt_add_section ((hcf_diff x).smul_section (hX1_diff x))
      ((hsf_diff x).neg.smul_section (hX3_diff x))
  have hcovϑ (x : ManevGroup5 0 0) (u : TangentSpace 𝓘(ℝ, ManevHoriz4 × ℝ) x) :
      S.cov ϑ x u =
        -S.η x u • (sf x • X1 x + cf x • X3 x) +
          (cf x * S.metric x u (X3 x) + sf x * S.metric x u (X1 x)) • S.ξ x := by
    have hϑ_eq : ϑ = (cf • X1) + ((-sf) • X3) := rfl
    have h1 : S.cov (cf • X1) x u =
        mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) cf x u • X1 x + cf x • S.cov X1 x u := by
      rw [S.cov.isCovariantDerivativeOnUniv.leibniz (hX1_diff x) (hcf_diff x) (Set.mem_univ x)]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      module
    have h2 : S.cov ((-sf) • X3) x u =
        mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (-sf) x u • X3 x + (-sf x) • S.cov X3 x u := by
      rw [S.cov.isCovariantDerivativeOnUniv.leibniz (hX3_diff x) (hsf_diff x).neg
          (Set.mem_univ x)]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.neg_apply]
      module
    have hns :
        mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (-sf) x u =
          -mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) sf x u := by
      change mvfderiv 𝓘(ℝ, ManevHoriz4 × ℝ) (fun y ↦ -sf y) x u = _
      rw [mvfderiv_fun_neg]
      rfl
    rw [hϑ_eq, S.cov.isCovariantDerivativeOnUniv.add ((hcf_diff x).smul_section (hX1_diff x))
        ((hsf_diff x).neg.smul_section (hX3_diff x)) (Set.mem_univ x)]
    change S.cov (cf • X1) x u + S.cov ((-sf) • X3) x u = _
    rw [h1, h2, hns, mvfderiv_cos_vert x u, mvfderiv_sin_vert x u,
      manevAccR5_zero_cov_X1 x u, manevAccR5_zero_cov_X3 x u]
    dsimp only [cf, sf, X1, X3, S]
    module
  have hconf_g : IsConformalField S.metric ϑ (fun _ ↦ 0) :=
    conformal_metric_of_cov_eq S X1 X3 cf sf hϑ_diff hcovϑ
  have hconf_gTilde : IsConformalField S.associatedMetric ϑ (fun _ ↦ 0) :=
    conformal_associatedMetric_of_cov_eq S hs X1 X3 cf sf hϑ_diff
      (fun x ↦ (manevAccR5_structure_table 0 0 x).2.2.2.2.2.2.2.1)
      (fun x ↦ (manevAccR5_structure_table 0 0 x).2.2.2.2.2.2.2.2.2.1) hcovϑ
  have hne : ∃ x : ManevGroup5 0 0, ϑ x ≠ 0 := by
    refine ⟨1, fun h0 ↦ ?_⟩
    have hm1 : S.metric 1 (X1 1) (X1 1) = 1 :=
      (manevAccR5_structure_table 0 0 1).2.1
    have hϑ1 : ϑ 1 = X1 1 := by
      simp [ϑ, cf, sf, TauCeti.SemidirectProdR.vert_one]
    rw [← hϑ1, h0, map_zero] at hm1
    norm_num at hm1
  exact ⟨ϑ, hne, ⟨1⟩, hs, by rw [manevAccR5_halfDim]; norm_num, hconf_g, hconf_gTilde⟩

end Papers.arxiv_2405_14364
end
