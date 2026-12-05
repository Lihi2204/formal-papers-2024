module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.ErrataHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum 1 Counterexample: Algorithm 2 Grow-Loop Center (`algo:refine` Line 671)

Formalizes the concrete 1D polynomial circuit `erratum1Circuit` ($f(z) = (z - \frac{36}{127}(1+i))
+ \frac{3}{128} z^{13}$) over `rationalExactModel` witnessing that testing `M(□f, □df, x, 2s, U, τ)`
around the input center `x` on line 671 (`\label{line:refine:growloop}`,
`path-continuation.tex:671`) instead of the refined center `y` fails Theorem 4.1
(`erratum_algo_refine_line671`).
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ErratumRefineGrowCenter

private def erratum1Nodes (i : Fin 11) : CircuitNode 1 i.1 :=
  if _ : i.1 = 0 then .input 0
  else if _ : i.1 = 1 then .mul ⟨0, by omega⟩ ⟨0, by omega⟩
  else if _ : i.1 = 2 then .mul ⟨1, by omega⟩ ⟨1, by omega⟩
  else if _ : i.1 = 3 then .mul ⟨2, by omega⟩ ⟨2, by omega⟩
  else if _ : i.1 = 4 then .mul ⟨2, by omega⟩ ⟨3, by omega⟩
  else if _ : i.1 = 5 then .mul ⟨0, by omega⟩ ⟨4, by omega⟩
  else if _ : i.1 = 6 then .const ((3 / 128 : ℝ) : ℂ)
  else if _ : i.1 = 7 then .mul ⟨6, by omega⟩ ⟨5, by omega⟩
  else if _ : i.1 = 8 then .const ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩
  else if _ : i.1 = 9 then .add ⟨0, by omega⟩ ⟨8, by omega⟩
  else .add ⟨9, by have := i.isLt; omega⟩ ⟨7, by have := i.isLt; omega⟩

/-- Concrete 1D polynomial circuit $f(z) = (z - \frac{36}{127}(1 + i)) + \frac{3}{128} z^{13}$
(computing $z^{13} = z \cdot (z^4 \cdot z^8)$ in 5 multiplications) witnessing the center-variable
bug in Algorithm 2 (`\label{algo:refine}`, `path-continuation.tex:671`). -/
def erratum1Circuit : ArithCircuit 1 1 where
  size := 11
  nodes := erratum1Nodes
  outputs := fun _ ↦ ⟨10, by decide⟩

/-- All constant nodes of `erratum1Circuit` have rational real and imaginary parts. -/
theorem hasRepConsts_erratum1Circuit :
    erratum1Circuit.HasRepConsts (Set.range ((↑) : ℚ → ℝ)) := by
  intro ⟨k, hk⟩
  dsimp only [erratum1Circuit, erratum1Nodes]
  split_ifs
  all_goals try trivial
  · exact ⟨⟨3 / 128, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨-36 / 127, by norm_num⟩, ⟨-36 / 127, by norm_num⟩⟩

private lemma erratum1_evalNodeRing {R : Type*} [CommRing R] (cMap : ℂ →+* R) (x : Fin 1 → R) :
    erratum1Circuit.evalNodeRing cMap x ⟨10, by decide⟩ =
      (x 0 + cMap ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩) +
        cMap ((3 / 128 : ℝ) : ℂ) * (x 0) ^ 13 := by
  have h0 : erratum1Circuit.evalNodeRing cMap x ⟨0, by decide⟩ = x 0 := by
    rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h1 : erratum1Circuit.evalNodeRing cMap x ⟨1, by decide⟩ = (x 0) ^ 2 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨1, by decide⟩ = .mul ⟨0, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [h0, sq]
  have h2 : erratum1Circuit.evalNodeRing cMap x ⟨2, by decide⟩ = (x 0) ^ 4 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨2, by decide⟩ = .mul ⟨1, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [h1]; ring
  have h3 : erratum1Circuit.evalNodeRing cMap x ⟨3, by decide⟩ = (x 0) ^ 8 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨2, by decide⟩ from rfl]
    dsimp only; rw [h2]; ring
  have h4 : erratum1Circuit.evalNodeRing cMap x ⟨4, by decide⟩ = (x 0) ^ 12 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨4, by decide⟩ = .mul ⟨2, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [h2, h3]; ring
  have h5 : erratum1Circuit.evalNodeRing cMap x ⟨5, by decide⟩ = (x 0) ^ 13 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨5, by decide⟩ = .mul ⟨0, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [h0, h4]; ring
  have h6 : erratum1Circuit.evalNodeRing cMap x ⟨6, by decide⟩ = cMap ((3 / 128 : ℝ) : ℂ) := by
    rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h7 : erratum1Circuit.evalNodeRing cMap x ⟨7, by decide⟩ =
      cMap ((3 / 128 : ℝ) : ℂ) * (x 0) ^ 13 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨7, by decide⟩ = .mul ⟨6, by decide⟩ ⟨5, by decide⟩ from rfl]
    dsimp only; rw [h6, h5]
  have h8 : erratum1Circuit.evalNodeRing cMap x ⟨8, by decide⟩ =
      cMap ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ := by
    rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h9 : erratum1Circuit.evalNodeRing cMap x ⟨9, by decide⟩ =
      x 0 + cMap ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum1Circuit.nodes ⟨9, by decide⟩ = .add ⟨0, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only; rw [h0, h8]
  rw [ArithCircuit.evalNodeRing_eq,
    show erratum1Circuit.nodes ⟨10, by decide⟩ = .add ⟨9, by decide⟩ ⟨7, by decide⟩ from rfl]
  dsimp only; rw [h9, h7]

private lemma erratum1_toMvPolynomial :
    erratum1Circuit.toMvPolynomial 0 =
      (MvPolynomial.X 0 + MvPolynomial.C (⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ : ℂ)) +
        MvPolynomial.C ((3 / 128 : ℝ) : ℂ) * (MvPolynomial.X 0) ^ 13 := by
  rw [ArithCircuit.toMvPolynomial_apply]
  exact erratum1_evalNodeRing MvPolynomial.C MvPolynomial.X

private lemma erratum1_eval (z : Fin 1 → ℂ) :
    erratum1Circuit.eval z 0 =
      (z 0 + (⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ : ℂ)) +
        ((3 / 128 : ℝ) : ℂ) * (z 0) ^ 13 := by
  rw [← erratum1Circuit.eval_toMvPolynomial z 0, erratum1_toMvPolynomial]; simp

private lemma erratum1_jac (z : Fin 1 → ℂ) :
    TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z 0 0 =
      1 + (39 / 128 : ℂ) * (z 0) ^ 12 := by
  rw [TauCeti.jacobiMatrixAt_apply, erratum1_toMvPolynomial]
  simp only [map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, add_zero,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, map_one, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, map_natCast]
  norm_num; ring

private lemma erratum1_evalBox_singleton {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (z : Fin 1 → ℂ) :
    erratum1Circuit.evalBox rationalExactModel u hu0 hu1 (singletonVecBox z) 0 =
      ComplexRectInterval.singleton (erratum1Circuit.eval z 0) := by
  rw [ArithCircuit.evalBox_apply,
    show erratum1Circuit.outputs 0 = ⟨10, by decide⟩ from rfl]
  have h0 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨0, by decide⟩ = ComplexRectInterval.singleton (z 0) := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have h1 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨1, by decide⟩ = ComplexRectInterval.singleton ((z 0) ^ 2) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨1, by decide⟩ = .mul ⟨0, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h0, singleton_mul_singleton, sq]
  have h2 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨2, by decide⟩ = ComplexRectInterval.singleton ((z 0) ^ 4) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨2, by decide⟩ = .mul ⟨1, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h1, singleton_mul_singleton]
    congr 1; ring
  have h3 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨3, by decide⟩ = ComplexRectInterval.singleton ((z 0) ^ 8) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨2, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h2, singleton_mul_singleton]
    congr 1; ring
  have h4 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨4, by decide⟩ = ComplexRectInterval.singleton ((z 0) ^ 12) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨4, by decide⟩ = .mul ⟨2, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h2, h3, singleton_mul_singleton]
    congr 1; ring
  have h5 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨5, by decide⟩ = ComplexRectInterval.singleton ((z 0) ^ 13) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨5, by decide⟩ = .mul ⟨0, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h0, h4, singleton_mul_singleton]
    congr 1; ring
  have h6 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨6, by decide⟩ = ComplexRectInterval.singleton ((3 / 128 : ℝ) : ℂ) := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have h7 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨7, by decide⟩ =
      ComplexRectInterval.singleton (((3 / 128 : ℝ) : ℂ) * (z 0) ^ 13) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨7, by decide⟩ = .mul ⟨6, by decide⟩ ⟨5, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h6, h5, singleton_mul_singleton]
  have h8 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨8, by decide⟩ =
      ComplexRectInterval.singleton ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have h9 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1
      (singletonVecBox z) ⟨9, by decide⟩ =
      ComplexRectInterval.singleton (z 0 + ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨9, by decide⟩ = .add ⟨0, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, h0, h8, singleton_add_singleton]
  rw [ArithCircuit.evalBoxNode_eq,
    show erratum1Circuit.nodes ⟨10, by decide⟩ = .add ⟨9, by decide⟩ ⟨7, by decide⟩ from rfl]
  dsimp only; rw [rat_boxCAdd hu0 hu1, h9, h7, singleton_add_singleton, erratum1_eval]

private lemma erratum1_evalJacBox_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (X : Fin 1 → ComplexRectInterval) :
    erratum1Circuit.evalJacBox rationalExactModel u hu0 hu1 X 0 0 =
      let z := X 0
      let z2 := z.mul z
      let z4 := z2.mul z2
      let z8 := z4.mul z4
      let z12 := z4.mul z8
      let dz2 := z.add z
      let dz4 := (dz2.mul z2).add (z2.mul dz2)
      let dz8 := (dz4.mul z4).add (z4.mul dz4)
      let dz12 := (dz4.mul z8).add (z4.mul dz8)
      let dz13 := z12.add (z.mul dz12)
      (ComplexRectInterval.singleton 1).add
        ((ComplexRectInterval.singleton ((3 / 128 : ℝ) : ℂ)).mul dz13) := by
  rw [ArithCircuit.evalJacBox_apply, ArithCircuit.evalBox_apply,
    ArithCircuit.partialCircuit_outputs,
    show erratum1Circuit.outputs 0 = ⟨10, by decide⟩ from rfl]
  have hv0 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨0, by decide⟩ = X 0 := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hv1 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨1, by decide⟩ =
      (X 0).mul (X 0) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨1, by decide⟩ = .mul ⟨0, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, hv0]
  have hv2 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨2, by decide⟩ =
      ((X 0).mul (X 0)).mul ((X 0).mul (X 0)) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨2, by decide⟩ = .mul ⟨1, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, hv1]
  have hv3 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨3, by decide⟩ =
      (((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
        (((X 0).mul (X 0)).mul ((X 0).mul (X 0))) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨2, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, hv2]
  have hv4 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨4, by decide⟩ =
      (((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
        ((((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
          (((X 0).mul (X 0)).mul ((X 0).mul (X 0)))) := by
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum1Circuit.nodes ⟨4, by decide⟩ = .mul ⟨2, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, hv2, hv3]
  have hv6 : erratum1Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨6, by decide⟩ =
      ComplexRectInterval.singleton ((3 / 128 : ℝ) : ℂ) := by
    rw [ArithCircuit.evalBoxNode_eq]; rfl
  have hd0 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨0, by decide⟩) = ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd1 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨1, by decide⟩) = (X 0).add (X 0) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨1, by decide⟩ = .mul ⟨0, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd0, hv0,
      singleton_one_mul, mul_singleton_one]
  have hd2 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨2, by decide⟩) =
      (((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
        (((X 0).mul (X 0)).mul ((X 0).add (X 0))) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨2, by decide⟩ = .mul ⟨1, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd1, hv1]
  have hd3 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨3, by decide⟩) =
      (((((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
          (((X 0).mul (X 0)).mul ((X 0).add (X 0)))).mul
          (((X 0).mul (X 0)).mul ((X 0).mul (X 0)))).add
        ((((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
          ((((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
            (((X 0).mul (X 0)).mul ((X 0).add (X 0))))) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨2, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, hv2]
  have hd4 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨4, by decide⟩) =
      (((((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
          (((X 0).mul (X 0)).mul ((X 0).add (X 0)))).mul
          ((((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
            (((X 0).mul (X 0)).mul ((X 0).mul (X 0))))).add
        ((((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
          ((((((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
              (((X 0).mul (X 0)).mul ((X 0).add (X 0)))).mul
              (((X 0).mul (X 0)).mul ((X 0).mul (X 0)))).add
            ((((X 0).mul (X 0)).mul ((X 0).mul (X 0))).mul
              ((((X 0).add (X 0)).mul ((X 0).mul (X 0))).add
                (((X 0).mul (X 0)).mul ((X 0).add (X 0))))))) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨4, by decide⟩ = .mul ⟨2, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only
    rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, hv3, hv2, hd3]
  have hd5 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨5, by decide⟩) =
      let z := X 0; let z2 := z.mul z; let z4 := z2.mul z2; let z8 := z4.mul z4
      let z12 := z4.mul z8; let dz2 := z.add z
      let dz4 := (dz2.mul z2).add (z2.mul dz2); let dz8 := (dz4.mul z4).add (z4.mul dz4)
      let dz12 := (dz4.mul z8).add (z4.mul dz8); z12.add (z.mul dz12) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨5, by decide⟩ = .mul ⟨0, by decide⟩ ⟨4, by decide⟩ from rfl]
    dsimp only
    rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd0, hv4, hv0, hd4,
      singleton_one_mul]
  have hd6 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨6, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd7 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨7, by decide⟩) =
      (ComplexRectInterval.singleton ((3 / 128 : ℝ) : ℂ)).mul
        (let z := X 0; let z2 := z.mul z; let z4 := z2.mul z2; let z8 := z4.mul z4
         let z12 := z4.mul z8; let dz2 := z.add z
         let dz4 := (dz2.mul z2).add (z2.mul dz2); let dz8 := (dz4.mul z4).add (z4.mul dz4)
         let dz12 := (dz4.mul z8).add (z4.mul dz8); z12.add (z.mul dz12)) := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨7, by decide⟩ = .mul ⟨6, by decide⟩ ⟨5, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd6, hv6, hd5,
      singleton_zero_mul, singleton_zero_add]
  have hd8 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨8, by decide⟩) = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
  have hd9 : (erratum1Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X
      (erratum1Circuit.partialDerivIdx 0 ⟨9, by decide⟩) = ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum1Circuit.nodes ⟨9, by decide⟩ = .add ⟨0, by decide⟩ ⟨8, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, hd0, hd8, add_singleton_zero]
  rw [ArithCircuit.evalBoxNode_partialDerivIdx,
    show erratum1Circuit.nodes ⟨10, by decide⟩ = .add ⟨9, by decide⟩ ⟨7, by decide⟩ from rfl]
  dsimp only; rw [rat_boxCAdd hu0 hu1, hd9, hd7]

/-- **Erratum 1 (`\label{algo:refine}`, `path-continuation.tex:671`):**
In `rationalExactModel` at any working precision `u ∈ (0, 1)`, on `erratum1Circuit` with initial
triple `(x, r, A) = (0, 1/2, 127/128)` and target contraction factor `τ = 109/125 ∈ (0, 1)`:
1. `(x, r, A)` is certified by `algoM ... (7/8) = true` (hence is a `(7/8)`-Moore box), while
   `algoM ... τ = false` (so the main loop of `algo:refine` is entered);
2. One quasi-Newton step (`y = mid(x - A · □f(x)) = (9/32)(1 + i)`,
   `U = approxMatInv(mid(□df(y)))`) and one radius halving (`s = r / 2 = 1/4`, triggered since
   `algoM ... y r U τ = false` and `‖A · □f(y)‖_□ ≤ (1/64) τ r`) yield `(y, s, U)` certified as a
   `τ`-Moore box (`algoM ... y s U τ = true`) with `2 * s ≤ 1`;
3. The literal line-671 grow test at the initial center `x`,
   `algoM ... x (2 * s) U τ = true`, **passes**;
4. Yet the resulting returned triple `(y, 2 * s, U)` is **not** a `ρ`-Moore box for *any* `ρ : ℝ`
   (in particular `¬ IsMooreBox ... τ y (2 * s) U`), refuting Theorem 4.1
   (`path-continuation.tex:684-690`) for the un-repaired line-671 pseudocode. -/
theorem erratum_algo_refine_line671 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    let x : Fin 1 → ℂ := fun _ ↦ 0
    let r : ℝ := 1 / 2
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((127 / 128 : ℝ) : ℂ)
    let τ : ℝ := 109 / 125
    let y : Fin 1 → ℂ := fun _ ↦ ⟨9 / 32, 9 / 32⟩
    let s : ℝ := 1 / 4
    let U : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun _ _ ↦ ((2305843009213693952 / 2305831994461771193 : ℝ) : ℂ)
    let bf := erratum1Circuit.evalBox rationalExactModel u hu0 hu1
    let bdf := erratum1Circuit.evalJacBox rationalExactModel u hu0 hu1
    0 < τ ∧ τ < 1 ∧
      algoM rationalExactModel u hu0 hu1 bf bdf x r A (7 / 8) = true ∧
      IsMooreBox erratum1Circuit.eval
        (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) (7 / 8) x r A ∧
      algoM rationalExactModel u hu0 hu1 bf bdf x r A τ = false ∧
      rationalExactModel.boxVecMid u hu0 hu1
        (rationalExactModel.boxVecSub u hu0 hu1 (singletonVecBox x)
          (rationalExactModel.boxMatMulVec u hu0 hu1 (singletonMatBox A)
            (bf (singletonVecBox x)))) = y ∧
      rationalExactModel.approxMatInv u hu0 hu1
        (Matrix.of fun i j ↦
          rationalExactModel.boxCMid u hu0 hu1 (bdf (singletonVecBox y) i j)) = U ∧
      algoM rationalExactModel u hu0 hu1 bf bdf y r U τ = false ∧
      vecBoxNorm (rationalExactModel.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (bf (singletonVecBox y))) ≤ (1 / 64 : ℝ) * τ * r ∧
      s = r / 2 ∧
      2 * s ≤ 1 ∧
      algoM rationalExactModel u hu0 hu1 bf bdf y s U τ = true ∧
      IsMooreBox erratum1Circuit.eval
        (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) τ y s U ∧
      algoM rationalExactModel u hu0 hu1 bf bdf x (2 * s) U τ = true ∧
      ∀ ρ : ℝ, ¬ IsMooreBox erratum1Circuit.eval
        (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) ρ y (2 * s) U := by
  intro x r A τ y s U bf bdf
  have hτ0 : 0 < τ := by dsimp [τ]; norm_num
  have hτ1 : τ < 1 := by dsimp [τ]; norm_num
  have hr_rat : r = ((1 / 2 : ℚ) : ℝ) := by dsimp [r]; norm_num
  have hs_rat : s = ((1 / 4 : ℚ) : ℝ) := by dsimp [s]; norm_num
  have h2s_eq : 2 * s = r := by dsimp [s, r]; norm_num
  have h1i_12 : ((1 : ℂ) + Complex.I) ^ 12 = (-64 : ℂ) := by
    have h2 : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
      rw [sq]; apply Complex.ext <;> simp; norm_num
    have hi6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [show ((1 : ℂ) + Complex.I) ^ 12 = (((1 : ℂ) + Complex.I) ^ 2) ^ 6 by ring, h2,
      mul_pow, hi6]
    norm_num
  have hy0_eq : y 0 = ((9 / 32 : ℝ) : ℂ) * (1 + Complex.I) := by apply Complex.ext <;> simp [y]
  have hy_pow12 : (y 0) ^ 12 = ((-64 * (9 / 32 : ℝ) ^ 12 : ℝ) : ℂ) := by
    rw [hy0_eq, mul_pow, h1i_12]; push_cast; ring
  have hy_pow13 : (y 0) ^ 13 = ((-64 * (9 / 32 : ℝ) ^ 13 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [pow_succ, hy_pow12, hy0_eq]; push_cast; ring
  have hfx_eq : erratum1Circuit.eval x 0 = ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩ := by
    rw [erratum1_eval]; apply Complex.ext <;> simp [x]
  have hfy_val : erratum1Circuit.eval y 0 =
      (((9 / 32 - 36 / 127 + (3 / 128) * (-64 * (9 / 32 : ℝ) ^ 13) : ℝ) : ℂ)) *
        (1 + Complex.I) := by
    rw [erratum1_eval, hy_pow13, hy0_eq]; apply Complex.ext <;> simp <;> ring
  have hnorm_xr : ∀ (Ure : ℝ),
      vecBoxNorm (algoMBox rationalExactModel u hu0 hu1 bf bdf x r
        (Matrix.of fun _ _ ↦ (Ure : ℂ))) =
      complexBoxNorm (algoMBox rationalExactModel u hu0 hu1 bf bdf x r
        (Matrix.of fun _ _ ↦ (Ure : ℂ)) 0) := fun _ ↦ vecBoxNorm_fin1 _
  have hMBox_xr : ∀ (Ure : ℝ),
      complexBoxNorm (algoMBox rationalExactModel u hu0 hu1 bf bdf x r
        (Matrix.of fun _ _ ↦ (Ure : ℂ)) 0) =
      complexBoxNorm
        ((ComplexRectInterval.smulReal (RealInterval.singleton ((1 / 2 : ℚ) : ℝ)⁻¹)
          ((ComplexRectInterval.singleton (Ure : ℂ)).mul
            (ComplexRectInterval.singleton ⟨-(36 / 127 : ℝ), -(36 / 127 : ℝ)⟩))).neg.add
        (((ComplexRectInterval.singleton 1).sub
          ((ComplexRectInterval.singleton (Ure : ℂ)).mul
            (erratum1Circuit.evalJacBox rationalExactModel u hu0 hu1
              (centeredUnitVecBox rationalExactModel u hu0 hu1 x ((1 / 2 : ℚ) : ℝ)) 0 0))).mul
          unitComplexBox)) := by
    intro Ure; dsimp only [bf, bdf]
    rw [hr_rat, rat_algoMBox_zero hu0 hu1 _ _ x (by norm_num), Matrix.of_apply,
      erratum1_evalBox_singleton hu0 hu1 x, hfx_eq]
  have hJac_xr : erratum1Circuit.evalJacBox rationalExactModel u hu0 hu1
      (centeredUnitVecBox rationalExactModel u hu0 hu1 x ((1 / 2 : ℚ) : ℝ)) 0 0 =
      ⟨⟨1 - 39 / 256, 1 + 39 / 256, by norm_num⟩, ⟨-(39 / 256), 39 / 256, by norm_num⟩⟩ := by
    rw [erratum1_evalJacBox_eq hu0 hu1, rat_centeredUnitVecBox_zero hu0 hu1 x (by norm_num)]
    dsimp only
    ext <;> simp only [x, ComplexRectInterval.add_re, ComplexRectInterval.add_im,
      ComplexRectInterval.mul_re, ComplexRectInterval.mul_im, ComplexRectInterval.singleton_re,
      ComplexRectInterval.singleton_im, RealInterval.add_lo, RealInterval.add_hi,
      RealInterval.sub_lo, RealInterval.sub_hi, RealInterval.mul_lo, RealInterval.mul_hi,
      RealInterval.singleton_lo, RealInterval.singleton_hi, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] <;> norm_num
  have hM_xA_78 : algoM rationalExactModel u hu0 hu1 bf bdf x r A (7 / 8) = true := by
    rw [algoM_eq_true_iff, hnorm_xr (127 / 128), hMBox_xr (127 / 128), hJac_xr,
      complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs,
      unitComplexBox_eq]
    simp only [ComplexRectInterval.add_re, ComplexRectInterval.add_im, ComplexRectInterval.sub_re,
      ComplexRectInterval.sub_im, ComplexRectInterval.neg_re, ComplexRectInterval.neg_im,
      ComplexRectInterval.mul_re, ComplexRectInterval.mul_im, ComplexRectInterval.smulReal_re,
      ComplexRectInterval.smulReal_im, ComplexRectInterval.singleton_re,
      ComplexRectInterval.singleton_im, RealInterval.add_lo, RealInterval.add_hi,
      RealInterval.sub_lo, RealInterval.sub_hi, RealInterval.neg_lo, RealInterval.neg_hi,
      RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.singleton_lo,
      RealInterval.singleton_hi, RealInterval.unitInterval_lo, RealInterval.unitInterval_hi,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    norm_num
  have hMoore_xA : IsMooreBox erratum1Circuit.eval
      (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) (7 / 8) x r A :=
    lem_moore_interval_circuit erratum1Circuit rationalExactModel hu0 hu1
      (by norm_num) (by norm_num) (by dsimp [r]; norm_num) hM_xA_78
  have hM_xA_tau : algoM rationalExactModel u hu0 hu1 bf bdf x r A τ = false := by
    rw [Bool.eq_false_iff, ne_eq, algoM_eq_true_iff, not_le, hnorm_xr (127 / 128),
      hMBox_xr (127 / 128), hJac_xr, complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs,
      RealInterval.abs_hi_eq_max_abs, unitComplexBox_eq]
    simp only [τ, ComplexRectInterval.add_re, ComplexRectInterval.add_im,
      ComplexRectInterval.sub_re, ComplexRectInterval.sub_im, ComplexRectInterval.neg_re,
      ComplexRectInterval.neg_im, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
      ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im,
      ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
      RealInterval.add_lo, RealInterval.add_hi, RealInterval.sub_lo, RealInterval.sub_hi,
      RealInterval.neg_lo, RealInterval.neg_hi, RealInterval.mul_lo, RealInterval.mul_hi,
      RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.unitInterval_lo,
      RealInterval.unitInterval_hi, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    norm_num
  have hnewton_y : rationalExactModel.boxVecMid u hu0 hu1
      (rationalExactModel.boxVecSub u hu0 hu1 (singletonVecBox x)
        (rationalExactModel.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          (bf (singletonVecBox x)))) = y := by
    ext i
    rw [Subsingleton.elim i 0, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecSub_apply, rat_boxCSub hu0 hu1, rat_boxMatMulVec_one hu0 hu1,
      singletonVecBox_apply, singletonMatBox_apply]
    dsimp only [bf]
    rw [erratum1_evalBox_singleton hu0 hu1 x, hfx_eq, singleton_mul_singleton,
      singleton_sub_singleton]
    change (⟨rationalExactModel.boxMid u hu0 hu1 _,
      rationalExactModel.boxMid u hu0 hu1 _⟩ : ℂ) = y 0
    apply Complex.ext <;> simp [x, y, A] <;> norm_num
  have hnewton_U : rationalExactModel.approxMatInv u hu0 hu1
      (Matrix.of fun i j ↦
        rationalExactModel.boxCMid u hu0 hu1 (bdf (singletonVecBox y) i j)) = U := by
    let M : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun i j ↦ rationalExactModel.boxCMid u hu0 hu1 (bdf (singletonVecBox y) i j)
    have hbdf_y : bdf (singletonVecBox y) 0 0 =
        ComplexRectInterval.singleton
          (TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial y 0 0) := by
      dsimp only [bdf]
      rw [erratum1_evalJacBox_eq hu0 hu1, singletonVecBox_apply]
      dsimp only
      simp only [singleton_mul_singleton, singleton_add_singleton, erratum1_jac]
      congr 1; push_cast; ring
    have hM00 : M 0 0 = ((2305831994461771193 / 2305843009213693952 : ℝ) : ℂ) := by
      change rationalExactModel.boxCMid u hu0 hu1 (bdf (singletonVecBox y) 0 0) = _
      rw [hbdf_y, erratum1_jac, hy_pow12]
      change (⟨rationalExactModel.boxMid u hu0 hu1 _,
        rationalExactModel.boxMid u hu0 hu1 _⟩ : ℂ) = _
      apply Complex.ext <;> simp <;> norm_num
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_one, hM00, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (by norm_num)
    rw [rationalExactModel_approxMatInv_of_isUnit u hu0 hu1 hdet]
    have hmul : M * U = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one, hM00]
      simp only [U, Matrix.of_apply, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      norm_cast; norm_num
    exact Matrix.inv_eq_right_inv hmul
  have hnot_moore_y2s : ∀ ρ : ℝ, ¬ IsMooreBox erratum1Circuit.eval
      (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) ρ y (2 * s) U := by
    intro ρ hmoore
    rw [IsMooreBox_def] at hmoore
    obtain ⟨_, hρ1, _, hbox⟩ := hmoore
    let u₀ : Fin 1 → ℂ := fun _ ↦ ⟨1, 1⟩
    let v₀ : Fin 1 → ℂ := fun _ ↦ 1
    have hu₀ : realInfNorm u₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [u₀]
    have hv₀ : realInfNorm v₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [v₀]
    have hpt := hbox u₀ v₀ hu₀ hv₀
    have hzu : (y + ((2 * s : ℝ) : ℂ) • u₀) 0 = ((25 / 32 : ℝ) : ℂ) * (1 + Complex.I) := by
      apply Complex.ext <;> simp [y, s, u₀] <;> norm_num
    have hzu12 : ((y + ((2 * s : ℝ) : ℂ) • u₀) 0) ^ 12 =
        ((-64 * (25 / 32 : ℝ) ^ 12 : ℝ) : ℂ) := by rw [hzu, mul_pow, h1i_12]; push_cast; ring
    set wPt : Fin 1 → ℂ :=
      -((((2 * s : ℝ) : ℂ))⁻¹ • (U *ᵥ erratum1Circuit.eval y)) +
        (1 - U * TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial
          (y + ((2 * s : ℝ) : ℂ) • u₀)) *ᵥ v₀
    have hpt' : realInfNorm wPt ≤ ρ := hpt
    have hre_le := abs_re_le_realInfNorm wPt 0
    have hjac_zu : TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial
        (y + ((2 * s : ℝ) : ℂ) • u₀) 0 0 =
        1 + (39 / 128 : ℂ) * ((-64 * (25 / 32 : ℝ) ^ 12 : ℝ) : ℂ) := by
      rw [erratum1_jac, hzu12]
    have hgt1 : 1 < |(wPt 0).re| := by
      dsimp only [wPt]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        hjac_zu, hfy_val, U, v₀, s, Matrix.of_apply, smul_eq_mul]
      norm_num
    linarith [hre_le.trans hpt']
  have hM_yr_false : algoM rationalExactModel u hu0 hu1 bf bdf y r U τ = false := by
    rw [Bool.eq_false_iff, ne_eq]
    intro htrue
    rw [← h2s_eq] at htrue
    exact hnot_moore_y2s τ (lem_moore_interval_circuit erratum1Circuit rationalExactModel
      hu0 hu1 hτ0 hτ1 (by dsimp [s]; norm_num) htrue)
  have hdelta_small : vecBoxNorm (rationalExactModel.boxMatMulVec u hu0 hu1 (singletonMatBox A)
      (bf (singletonVecBox y))) ≤ (1 / 64 : ℝ) * τ * r := by
    rw [vecBoxNorm_fin1, rat_boxMatMulVec_one hu0 hu1, singletonMatBox_apply]
    dsimp only [bf]
    rw [erratum1_evalBox_singleton hu0 hu1 y, singleton_mul_singleton,
      erratum_complexBoxNorm_singleton, hfy_val]
    simp only [A, τ, r, Matrix.of_apply]
    norm_num
  have hM_ys_true : algoM rationalExactModel u hu0 hu1 bf bdf y s U τ = true := by
    rw [algoM_eq_true_iff, vecBoxNorm_fin1]
    dsimp only [bf, bdf]
    rw [hs_rat, rat_algoMBox_zero hu0 hu1 _ _ y (by norm_num),
      erratum1_evalBox_singleton hu0 hu1 y, hfy_val, erratum1_evalJacBox_eq hu0 hu1,
      rat_centeredUnitVecBox_zero hu0 hu1 y (by norm_num)]
    set Z : ComplexRectInterval := ⟨⟨9 / 32 - 1 / 4, 9 / 32 + 1 / 4, by norm_num⟩,
      ⟨9 / 32 - 1 / 4, 9 / 32 + 1 / 4, by norm_num⟩⟩
    have hZ_eq : (⟨⟨(y 0).re - ((1 / 4 : ℚ) : ℝ), (y 0).re + ((1 / 4 : ℚ) : ℝ),
        by simp [y]; norm_num⟩,
      ⟨(y 0).im - ((1 / 4 : ℚ) : ℝ), (y 0).im + ((1 / 4 : ℚ) : ℝ),
        by simp [y]; norm_num⟩⟩ : ComplexRectInterval) = Z := by
      ext <;> simp [Z, y]
    rw [hZ_eq]
    have hZ_norm : complexBoxNorm Z ≤ 17 / 32 := by
      rw [complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs]
      simp only [Z]; norm_num
    have hz2 : complexBoxNorm (Z.mul Z) ≤ 57 / 100 :=
      (complexBoxNorm_mul_le_of_le hZ_norm hZ_norm).trans (by norm_num)
    have hz4 : complexBoxNorm ((Z.mul Z).mul (Z.mul Z)) ≤ 65 / 100 :=
      (complexBoxNorm_mul_le_of_le hz2 hz2).trans (by norm_num)
    have hz8 : complexBoxNorm (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z))) ≤
        85 / 100 := (complexBoxNorm_mul_le_of_le hz4 hz4).trans (by norm_num)
    have hz12 : complexBoxNorm (((Z.mul Z).mul (Z.mul Z)).mul
        (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))) ≤ 111 / 100 :=
      (complexBoxNorm_mul_le_of_le hz4 hz8).trans (by norm_num)
    have hdz2 : complexBoxNorm (Z.add Z) ≤ 17 / 16 :=
      (complexBoxNorm_add_le Z Z).trans (by linarith)
    have hdz4 : complexBoxNorm (((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))) ≤
        243 / 100 :=
      (complexBoxNorm_add_le _ _).trans
        ((add_le_add (complexBoxNorm_mul_le_of_le hdz2 hz2)
          (complexBoxNorm_mul_le_of_le hz2 hdz2)).trans (by norm_num))
    have hdz8 : complexBoxNorm
        (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
            ((Z.mul Z).mul (Z.mul Z))).add
          (((Z.mul Z).mul (Z.mul Z)).mul
            (((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))))) ≤ 632 / 100 :=
      (complexBoxNorm_add_le _ _).trans
        ((add_le_add (complexBoxNorm_mul_le_of_le hdz4 hz4)
          (complexBoxNorm_mul_le_of_le hz4 hdz4)).trans (by norm_num))
    have hdz12 : complexBoxNorm
        (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
            (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))).add
          (((Z.mul Z).mul (Z.mul Z)).mul
            (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
                ((Z.mul Z).mul (Z.mul Z))).add
              (((Z.mul Z).mul (Z.mul Z)).mul
                (((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))))))) ≤ 1235 / 100 :=
      (complexBoxNorm_add_le _ _).trans
        ((add_le_add (complexBoxNorm_mul_le_of_le hdz4 hz8)
          (complexBoxNorm_mul_le_of_le hz4 hdz8)).trans (by norm_num))
    have hdz13 : complexBoxNorm
        ((((Z.mul Z).mul (Z.mul Z)).mul
            (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))).add
          (Z.mul (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
              (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))).add
            (((Z.mul Z).mul (Z.mul Z)).mul
              (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
                  ((Z.mul Z).mul (Z.mul Z))).add
                (((Z.mul Z).mul (Z.mul Z)).mul
                  (((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))))))))) ≤
        1424 / 100 :=
      (complexBoxNorm_add_le _ _).trans
        ((add_le_add hz12 (complexBoxNorm_mul_le_of_le hZ_norm hdz12)).trans (by norm_num))
    dsimp only
    set W := (ComplexRectInterval.singleton ((3 / 128 : ℝ) : ℂ)).mul
      ((((Z.mul Z).mul (Z.mul Z)).mul
          (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))).add
        (Z.mul (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
            (((Z.mul Z).mul (Z.mul Z)).mul ((Z.mul Z).mul (Z.mul Z)))).add
          (((Z.mul Z).mul (Z.mul Z)).mul
            (((((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z))).mul
                ((Z.mul Z).mul (Z.mul Z))).add
              (((Z.mul Z).mul (Z.mul Z)).mul
                (((Z.add Z).mul (Z.mul Z)).add ((Z.mul Z).mul (Z.add Z)))))))))
    have hW_norm : complexBoxNorm W ≤ (3 / 128 : ℝ) * (1424 / 100) :=
      (complexBoxNorm_ofReal_mul_le (by norm_num) _).trans
        (mul_le_mul_of_nonneg_left hdz13 (by norm_num))
    have hU0 : 0 ≤ ((2305843009213693952 / 2305831994461771193 : ℝ)) := by norm_num
    have hU_eq : U 0 0 = ((2305843009213693952 / 2305831994461771193 : ℝ) : ℂ) := rfl
    rw [hU_eq, singleton_one_sub_ofReal_mul_one_add hU0 W]
    refine (complexBoxNorm_add_le _ _).trans ?_
    rw [complexBoxNorm_neg]
    have he_bnd : complexBoxNorm
        (ComplexRectInterval.smulReal (RealInterval.singleton ((1 / 4 : ℚ) : ℝ)⁻¹)
          ((ComplexRectInterval.singleton
            ((2305843009213693952 / 2305831994461771193 : ℝ) : ℂ)).mul
            (ComplexRectInterval.singleton
              (((9 / 32 - 36 / 127 + 3 / 128 * (-64 * (9 / 32 : ℝ) ^ 13) : ℝ) : ℂ) *
                (1 + Complex.I))))) ≤ 1 / 100 := by
      rw [singleton_mul_singleton]
      refine (complexBoxNorm_smulReal_singleton (by norm_num) _).trans ?_
      rw [erratum_complexBoxNorm_singleton]
      norm_num
    have hd_bnd : complexBoxNorm
        (((ComplexRectInterval.singleton
            ((1 - 2305843009213693952 / 2305831994461771193 : ℝ) : ℂ)).sub
          ((ComplexRectInterval.singleton
            ((2305843009213693952 / 2305831994461771193 : ℝ) : ℂ)).mul W)).mul
          unitComplexBox) ≤ 2 * (1 / 100000 + (10001 / 10000) * ((3 / 128) * (1424 / 100))) := by
      refine (complexBoxNorm_mul_le _ _).trans ?_
      rw [complexBoxNorm_unitComplexBox, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (complexBoxNorm_sub_le _ _).trans ?_
      rw [erratum_complexBoxNorm_singleton]
      have h1U : max |((1 - 2305843009213693952 / 2305831994461771193 : ℝ) : ℂ).re|
          |((1 - 2305843009213693952 / 2305831994461771193 : ℝ) : ℂ).im| ≤ 1 / 100000 := by
        norm_num
      have hUW : complexBoxNorm ((ComplexRectInterval.singleton
          ((2305843009213693952 / 2305831994461771193 : ℝ) : ℂ)).mul W) ≤
          (10001 / 10000) * ((3 / 128) * (1424 / 100)) :=
        (complexBoxNorm_ofReal_mul_le hU0 W).trans
          (mul_le_mul (by norm_num) hW_norm (complexBoxNorm_nonneg W) (by norm_num))
      exact add_le_add h1U hUW
    have hτ_val : τ = 109 / 125 := rfl
    linarith
  have hMoore_ys : IsMooreBox erratum1Circuit.eval
      (fun z ↦ TauCeti.jacobiMatrixAt erratum1Circuit.toMvPolynomial z) τ y s U :=
    lem_moore_interval_circuit erratum1Circuit rationalExactModel hu0 hu1
      hτ0 hτ1 (by dsimp [s]; norm_num) hM_ys_true
  have hM_x2s_true : algoM rationalExactModel u hu0 hu1 bf bdf x (2 * s) U τ = true := by
    rw [algoM_eq_true_iff, h2s_eq,
      hnorm_xr (2305843009213693952 / 2305831994461771193),
      hMBox_xr (2305843009213693952 / 2305831994461771193), hJac_xr,
      complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs,
      unitComplexBox_eq]
    simp only [τ, ComplexRectInterval.add_re, ComplexRectInterval.add_im,
      ComplexRectInterval.sub_re, ComplexRectInterval.sub_im, ComplexRectInterval.neg_re,
      ComplexRectInterval.neg_im, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
      ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im,
      ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
      RealInterval.add_lo, RealInterval.add_hi, RealInterval.sub_lo, RealInterval.sub_hi,
      RealInterval.neg_lo, RealInterval.neg_hi, RealInterval.mul_lo, RealInterval.mul_hi,
      RealInterval.singleton_lo, RealInterval.singleton_hi, RealInterval.unitInterval_lo,
      RealInterval.unitInterval_hi, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    norm_num
  exact ⟨hτ0, hτ1, hM_xA_78, hMoore_xA, hM_xA_tau, hnewton_y, hnewton_U, hM_yr_false,
    hdelta_small, by dsimp [s, r]; norm_num, by dsimp [s]; norm_num, hM_ys_true, hMoore_ys,
    hM_x2s_true, hnot_moore_y2s⟩

end ErratumRefineGrowCenter

end

end Papers.arxiv_2401_17973
