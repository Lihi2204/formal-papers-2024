module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.SignatureRings
public import PaperLib.Geometry.Convex.OrthogonalGroup

import PaperLib.LinearAlgebra.TensorCoalgebra.Subcoalgebra
import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Time-Reversal, Loop-Closure Invariants, and Cyclic Pentagon Rotations

Formalization of Sections 4 and 5 of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the
lens of iterated integrals* (`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `timeRevInv`, `timeRevInv_eq_range_add_antipode`, `evalSignature_reverse_eq_antipode`,
  `polygonalSignature_rev_eq_antipode`: antipode-invariant subalgebra and time-reversal adjointness.
- `weak_chen_chow`, `eq_of_forall_sigPolyHom_eq`, `eq_of_forall_evalSignature_eq`: weak Chen–Chow
  uniqueness theorem (`thm:chenchow`).
- `rightClosureAdjoint`, `leftClosureAdjoint`, `loopClosureInv`,
  `mem_loopClosureInv_iff_adjoint`, `mem_loopClosureInv_iff_continuous`,
  `mem_loopClosureInv_iff_forall_cycleRight`, `cycleRight`, `fig_2polytope_loopClosure`:
  loop-closure adjoints, subalgebra `LoopClosureInv^d`, cyclic-rotation equivalence, and
  `fig:2polytope`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 140–144 (`fig:2polytope`),
lines 559–573 (`thm:chenchow`), and lines 606–628 (`loopClosureInv`).

## Formalization Notes

L559 of `lotter-preiss.tex` writes `(-1)^{d+1}` instead of `(-1)^k` in the antipode formula;
we use the genuine Hopf-algebra antipode `TauCeti.ShuffleTensorWords.antipode` (see
`README.md#formalization-notes` §7).
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum Convex TensorProduct
open PathSignature (polygonalSignature pathSignature pathSignatureAlgHom
  pathSignatureAlgHom_apply pathSignatureAlgHom_toShuffle pathSignature_lineMap
  isPiecewiseC1On_lineMap toConv_polygonalSignature_eq_listProd)
open TauCeti (ShuffleTensorWords TensorWords)
open TauCeti.ShuffleTensorWords (ofShuffle_add ofShuffle_smul ofShuffle_mul ofShuffle_neg
  ofShuffle_one ofShuffle_zero ofShuffle_toShuffle ofShuffle_antipode toShuffle
  toShuffle_symm_apply antipode_antipode antipode_mul antipode_toShuffle)
open TauCeti.TensorWords (deconcatenation antipode_of of_tprod_congr)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Dual (d : ℕ) := StrongDual ℝ (Pt d)
private abbrev TW (d : ℕ) := TensorWords ℝ (Dual d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (Dual d)

/-! ### 1. Time-reversal invariants and weak Chen--Chow -/

section TimeReversalAndChenChow

/-- Subalgebra `TimeRevInv^d` of antipode-fixed shuffle elements (L561–564). -/
noncomputable def timeRevInv (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := { w | ShuffleTensorWords.antipode ℝ _ w = w }
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [antipode_mul, ha, hb]
  one_mem' := ShuffleTensorWords.antipode_one
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  zero_mem' := map_zero _
  algebraMap_mem' r := ShuffleTensorWords.antipode_algebraMap r

/-- Membership in `timeRevInv d`. -/
@[simp] theorem mem_timeRevInv_iff (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ timeRevInv d ↔ TauCeti.ShuffleTensorWords.antipode ℝ _ w = w := Iff.rfl

/-- `timeRevInv d` equals the range of `w ↦ w + antipode w` (L583). -/
theorem timeRevInv_eq_range_add_antipode (d : ℕ) :
    (timeRevInv d).toSubmodule = LinearMap.range (LinearMap.id +
      TauCeti.ShuffleTensorWords.antipode ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) := by
  ext w; simp only [Subalgebra.mem_toSubmodule, mem_timeRevInv_iff, LinearMap.mem_range,
    LinearMap.add_apply, LinearMap.id_apply]
  exact ⟨fun hw ↦ ⟨(2 : ℝ)⁻¹ • w, by
      rw [map_smul, hw, ← two_smul ℝ ((2 : ℝ)⁻¹ • w), smul_smul]; norm_num⟩,
    fun ⟨v, hv⟩ ↦ by rw [← hv, map_add, antipode_antipode, add_comm]⟩

/-- Time reversal `X ∘ (1 - ·)` on `[0, 1]` pairs with `ShuffleTensorWords.antipode` (L562–563). -/
theorem evalSignature_reverse_eq_antipode {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : TauCeti.IsPiecewiseC1On X 0 1)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d (X ∘ (1 - ·)) w.ofShuffle =
      evalSignature d X (TauCeti.ShuffleTensorWords.antipode ℝ _ w).ofShuffle := by
  rw [evalSignature_def, evalSignature_def, ofShuffle_antipode,
    ← PathSignature.pathSignature_reverse hX]; simp only [zero_add, Function.comp_def]

/-- Reversing control points `x ∘ Fin.rev` pairs with `ShuffleTensorWords.antipode`. -/
theorem polygonalSignature_rev_eq_antipode {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    plSig hn (x ∘ Fin.rev) w.ofShuffle =
      plSig hn x (TauCeti.ShuffleTensorWords.antipode ℝ _ w).ofShuffle := by
  rw [plSig_def, plSig_def, ofShuffle_antipode, ← PathSignature.polygonalSignature_reverse]
  exact congrArg (fun f ↦ polygonalSignature f _)
    (funext fun j ↦ congrArg x (Fin.ext (by simp [Fin.val_rev]; omega)))

/-- **Weak Chen--Chow theorem (`thm:chenchow`, L568–570)**: words agreeing on all polygonal
paths are equal. -/
theorem weak_chen_chow {d : ℕ}
    {w v : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      plSig hn x w = plSig hn x v) : w = v :=
  PathSignature.eq_of_forall_polygonalSignature_eq fun m x ↦ by
    have hx := h (m + 1) (by omega) x; rwa [plSig_def, plSig_def] at hx

/-- Shuffle-algebra form of `weak_chen_chow` under all `sigPolyHom d n`. -/
theorem eq_of_forall_sigPolyHom_eq {d : ℕ}
    {w v : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ n : ℕ, sigPolyHom d n w = sigPolyHom d n v) : w = v :=
  ShuffleTensorWords.ext (weak_chen_chow fun n hn x ↦ by
    rw [← aeval_sigPolyHom hn x w, ← aeval_sigPolyHom hn x v, h n])

/-- Two shuffle elements agreeing on all piecewise-`C¹` paths on `[0, 1]` are equal. -/
theorem eq_of_forall_evalSignature_eq {d : ℕ}
    {w v : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ X : ℝ → EuclideanSpace ℝ (Fin d), TauCeti.IsPiecewiseC1On X 0 1 →
      evalSignature d X w.ofShuffle = evalSignature d X v.ofShuffle) : w = v :=
  ShuffleTensorWords.ext (weak_chen_chow fun n hn x ↦ by
    rw [plSig_eq_evalSignature, plSig_eq_evalSignature]
    exact h (plPath hn x) (isPiecewiseC1On_plPath hn x))

/-- `w ∈ timeRevInv d` iff `evalSignature` is invariant under time reversal on all paths. -/
theorem mem_timeRevInv_iff_forall_reverse (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ timeRevInv d ↔ ∀ X : ℝ → EuclideanSpace ℝ (Fin d), TauCeti.IsPiecewiseC1On X 0 1 →
      evalSignature d (X ∘ (1 - ·)) w.ofShuffle = evalSignature d X w.ofShuffle :=
  ⟨fun hw X hX ↦ by rw [evalSignature_reverse_eq_antipode hX, (mem_timeRevInv_iff d w).mp hw],
    fun h ↦ eq_of_forall_evalSignature_eq fun X hX ↦ by
      rw [← evalSignature_reverse_eq_antipode hX, h X hX]⟩

/-- `w ∈ timeRevInv d` iff `plSig` is invariant under control-point reversal on all paths. -/
theorem mem_timeRevInv_iff_forall_plSig_rev (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ timeRevInv d ↔ ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      plSig hn (x ∘ Fin.rev) w.ofShuffle = plSig hn x w.ofShuffle :=
  ⟨fun hw n hn x ↦ by rw [polygonalSignature_rev_eq_antipode hn x, (mem_timeRevInv_iff d w).mp hw],
    fun h ↦ ShuffleTensorWords.ext (weak_chen_chow fun n hn x ↦ by
      rw [← polygonalSignature_rev_eq_antipode hn x, h n hn x])⟩

end TimeReversalAndChenChow

/-! ### 2. Loop-closure invariants and left/right closure adjoints -/

section LoopClosureInvariants

private lemma plSig_eq_polygonalSignature {d m : ℕ} (x : Fin (m + 1) → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ m + 1) x w = polygonalSignature x w := by
  rw [plSig_def]; exact congrArg (fun f ↦ polygonalSignature f w) (funext fun _ ↦ rfl)
private lemma polygonalSignature_eq_pathSignature_plPath {d m : ℕ} (x : Fin (m + 1) → Pt d) :
    polygonalSignature x = pathSignature (plPath (by omega : 1 ≤ m + 1) x) 0 1 :=
  LinearMap.ext fun w ↦ by
    rw [← plSig_eq_polygonalSignature, plSig_eq_evalSignature, evalSignature_def]
private noncomputable def singleShuffleLetter (d : ℕ) : Dual d →ₗ[ℝ] STW d :=
  (toShuffle ℝ _).toLinearMap ∘ₗ TensorWords.ofLetter ℝ _
private noncomputable def letterProd (d : ℕ) : TW d →ₗ[ℝ] STW d :=
  DirectSum.toModule ℝ ℕ _ fun k ↦ ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ)⁻¹) •
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin ℝ k _).compLinearMap
      fun _ ↦ singleShuffleLetter d)
private lemma letterProd_of_tprod (d k : ℕ) (φ : Fin k → Dual d) :
    letterProd d (TensorWords.of ℝ _ k (PiTensorProduct.tprod ℝ φ)) =
      ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ)⁻¹) • ∏ i : Fin k, singleShuffleLetter d (φ i) := by
  simp only [letterProd, TensorWords.toModule_of, LinearMap.smul_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

/-- Adjoint linear operator `R*` on `ShuffleTensorWords` dual to right loop closure
(`[loopcl24, Lemma 4.7]`). -/
noncomputable def rightClosureAdjoint (d : ℕ) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mul' ℝ _ ∘ₗ TensorProduct.map (toShuffle ℝ _).toLinearMap (letterProd d) ∘ₗ
    deconcatenation ℝ _ ∘ₗ (toShuffle ℝ _).symm.toLinearMap

/-- Adjoint linear operator `L*` on `ShuffleTensorWords` dual to left loop closure
(`[loopcl24, Lemma 4.7]`). -/
noncomputable def leftClosureAdjoint (d : ℕ) :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mul' ℝ _ ∘ₗ TensorProduct.map (letterProd d) (toShuffle ℝ _).toLinearMap ∘ₗ
    deconcatenation ℝ _ ∘ₗ (toShuffle ℝ _).symm.toLinearMap

private lemma pathSignature_lineMap_eq_letterProd {d : ℕ} {X : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) : pathSignature (AffineMap.lineMap (X 1) (X 0)) 0 1 =
      (pathSignatureAlgHom X 0 1 hX).toLinearMap ∘ₗ letterProd d := by
  refine TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, pathSignature_lineMap,
    letterProd_of_tprod, map_smul, map_prod, smul_eq_mul]
  have hprod : (∏ i : Fin k, pathSignatureAlgHom X 0 1 hX (singleShuffleLetter d (φ i))) =
      ∏ i : Fin k, φ i (X 1 - X 0) :=
    Finset.prod_congr rfl fun i _ ↦ by
      change pathSignatureAlgHom X 0 1 hX (toShuffle ℝ _ (TensorWords.ofLetter ℝ _ (φ i))) = _
      rw [pathSignatureAlgHom_toShuffle, TensorWords.ofLetter_eq_of_tprod,
        PathSignature.pathSignature_of_tprod hX, PathSignature.iteratedIntegral_succ]
      simp_rw [PathSignature.iteratedIntegral_zero, one_mul]
      rw [(φ i).intervalIntegral_comp_comm hX.intervalIntegrable_deriv, hX.integral_deriv_eq_sub]
  have hneg : (∏ i : Fin k, φ i (X 0 - X 1)) = (-1 : ℝ) ^ k * ∏ i : Fin k, φ i (X 1 - X 0) := by
    rw [show (fun i : Fin k ↦ φ i (X 0 - X 1)) = fun i ↦ (-1 : ℝ) * φ i (X 1 - X 0) from
      funext fun i ↦ by rw [← neg_sub (X 1) (X 0), map_neg]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, hneg]; ring
private lemma mul_map_algHom {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra ℝ A] [Algebra ℝ B] (f : A →ₐ[ℝ] B) (t : A ⊗[ℝ] A) :
    LinearMap.mul' ℝ B (TensorProduct.map f.toLinearMap f.toLinearMap t) =
      f (LinearMap.mul' ℝ A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
private lemma concatPath_adjoint_aux {d : ℕ} {X Y Z : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) (hY : TauCeti.IsPiecewiseC1On Y 0 1)
    (hZ : TauCeti.IsPiecewiseC1On Z 0 1) (hglue : X 1 = Y 0) (f g : TW d →ₗ[ℝ] STW d)
    (hf : pathSignature X 0 1 = (pathSignatureAlgHom Z 0 1 hZ).toLinearMap ∘ₗ f)
    (hg : pathSignature Y 0 1 = (pathSignatureAlgHom Z 0 1 hZ).toLinearMap ∘ₗ g)
    (u : STW d) : evalSignature d (concatPath X Y) u.ofShuffle = evalSignature d Z
      (LinearMap.mul' ℝ _ (TensorProduct.map f g (deconcatenation ℝ _ u.ofShuffle))).ofShuffle := by
  rw [chen_identity hX hY hglue, hf, hg, TensorProduct.map_comp, LinearMap.comp_apply,
    mul_map_algHom, pathSignatureAlgHom_apply, evalSignature_def]
private lemma pathSignature_eq_algHom_toShuffle {d : ℕ} {X : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) : pathSignature X 0 1 =
      (pathSignatureAlgHom X 0 1 hX).toLinearMap ∘ₗ (toShuffle ℝ _).toLinearMap :=
  LinearMap.ext fun _ ↦ by dsimp; rw [pathSignatureAlgHom_toShuffle]

/-- Adjoint formula for right loop closure (`[loopcl24, Lemma 4.7]`). -/
theorem evalSignature_concatPath_rightClosure {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : TauCeti.IsPiecewiseC1On X 0 1)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d (concatPath X (AffineMap.lineMap (X 1) (X 0))) u.ofShuffle =
      evalSignature d X (rightClosureAdjoint d u).ofShuffle :=
  concatPath_adjoint_aux hX (isPiecewiseC1On_lineMap _ _ 0 1) hX
    (AffineMap.lineMap_apply_zero (X 1) (X 0)).symm _ _ (pathSignature_eq_algHom_toShuffle hX)
    (pathSignature_lineMap_eq_letterProd hX) u

/-- Adjoint formula for left loop closure (`[loopcl24, Lemma 4.7]`). -/
theorem evalSignature_concatPath_leftClosure {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : TauCeti.IsPiecewiseC1On X 0 1)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    evalSignature d (concatPath (AffineMap.lineMap (X 1) (X 0)) X) u.ofShuffle =
      evalSignature d X (leftClosureAdjoint d u).ofShuffle :=
  concatPath_adjoint_aux (isPiecewiseC1On_lineMap _ _ 0 1) hX hX
    (AffineMap.lineMap_apply_one (X 1) (X 0)) _ _ (pathSignature_lineMap_eq_letterProd hX)
    (pathSignature_eq_algHom_toShuffle hX) u

private lemma pathSignature_plPath_two {d : ℕ} (y z : Pt d) :
    pathSignature (plPath (by decide : 1 ≤ 2) ![y, z]) 0 1 =
      pathSignature (AffineMap.lineMap y z) 0 1 := by
  refine LinearMap.ext fun w ↦ ?_; rw [← polygonalSignature_eq_pathSignature_plPath]
  have hconv := toConv_polygonalSignature_eq_listProd (n := 1) ![y, z]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
  exact LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w
private lemma evalSignature_concatPath_plPath_two_right {d : ℕ} {X : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) (z : Pt d) (w : TW d) :
    evalSignature d (concatPath X (plPath (by decide : 1 ≤ 2) ![X 1, z])) w =
      evalSignature d (concatPath X (AffineMap.lineMap (X 1) z)) w := by
  rw [chen_identity hX (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) (by simp [plPath_zero]),
    chen_identity hX (isPiecewiseC1On_lineMap _ _ 0 1) (AffineMap.lineMap_apply_zero _ _).symm,
    pathSignature_plPath_two]
private lemma evalSignature_concatPath_plPath_two_left {d : ℕ} {X : ℝ → Pt d}
    (hX : TauCeti.IsPiecewiseC1On X 0 1) (z : Pt d) (w : TW d) :
    evalSignature d (concatPath (plPath (by decide : 1 ≤ 2) ![z, X 0]) X) w =
      evalSignature d (concatPath (AffineMap.lineMap z (X 0)) X) w := by
  rw [chen_identity (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) hX (by simp [plPath_one]),
    chen_identity (isPiecewiseC1On_lineMap _ _ 0 1) hX (AffineMap.lineMap_apply_one _ _),
    pathSignature_plPath_two]

/-- Appending `z` via `Fin.snoc x z` computes `concatPath (plPath hn x) ![x_last, z]`. -/
theorem plSig_snoc_eq_concatPath {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    plSig (by omega : 1 ≤ n + 1) (Fin.snoc x z) w =
      evalSignature d (concatPath (plPath hn x)
        (plPath (by decide : 1 ≤ 2) ![x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, z])) w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hpx := isPiecewiseC1On_plPath hn x
  rw [← plPath_one hn x, evalSignature_concatPath_plPath_two_right hpx z, chen_identity hpx
    (isPiecewiseC1On_lineMap _ _ 0 1) (AffineMap.lineMap_apply_zero _ _).symm,
    plSig_eq_polygonalSignature]
  have hconv : WithConv.toConv (polygonalSignature (Fin.snoc x z)) = WithConv.toConv
      (pathSignature (plPath hn x) 0 1) * WithConv.toConv (pathSignature (AffineMap.lineMap
        (plPath hn x 1) z) 0 1) := by
    rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      ← polygonalSignature_eq_pathSignature_plPath]; congr 1
    · rw [toConv_polygonalSignature_eq_listProd]; congr 2; funext i
      rw [show Fin.castSucc i.castSucc = i.castSucc.castSucc from rfl,
        show Fin.succ i.castSucc = i.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [plPath_one, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact congrArg (fun p ↦ WithConv.toConv (pathSignature (AffineMap.lineMap p z) 0 1))
        (congrArg x (Fin.ext (by simp)))
  simpa only [WithConv.ofConv_toConv, LinearMap.convMul_apply,
    TensorWords.comul_eq_deconcatenation] using
    LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w

/-- Prepending `z` via `Fin.cons z x` computes `concatPath ![z, x 0] (plPath hn x)`. -/
theorem plSig_cons_eq_concatPath {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    plSig (by omega : 1 ≤ n + 1) (Fin.cons z x) w =
      evalSignature d (concatPath
        (plPath (by decide : 1 ≤ 2) ![z, x ⟨0, hn⟩]) (plPath hn x)) w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; have hpx := isPiecewiseC1On_plPath hn x
  rw [← plPath_zero hn x, evalSignature_concatPath_plPath_two_left hpx z, chen_identity
    (isPiecewiseC1On_lineMap _ _ 0 1) hpx (AffineMap.lineMap_apply_one _ _),
    plSig_eq_polygonalSignature]
  have hconv : WithConv.toConv (polygonalSignature (Fin.cons z x)) = WithConv.toConv
      (pathSignature (AffineMap.lineMap z (plPath hn x 0)) 0 1) * WithConv.toConv
        (pathSignature (plPath hn x) 0 1) := by
    rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.prod_cons,
      ← polygonalSignature_eq_pathSignature_plPath]; congr 1
    · congr 1; rw [plPath_zero]; simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · rw [toConv_polygonalSignature_eq_listProd]; rfl
  simpa only [WithConv.ofConv_toConv, LinearMap.convMul_apply,
    TensorWords.comul_eq_deconcatenation] using
    LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w

private lemma antipode_letterProd (d : ℕ) (w : TW d) :
    ShuffleTensorWords.antipode ℝ _ (letterProd d w) =
      letterProd d (TensorWords.antipode ℝ _ w) := by
  suffices h : (ShuffleTensorWords.antipode ℝ _ ∘ₗ letterProd d) =
      (letterProd d ∘ₗ TensorWords.antipode ℝ _) from LinearMap.congr_fun h w
  refine TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_
  have hanti1 (ψ : Dual d) : ShuffleTensorWords.antipode ℝ _ (singleShuffleLetter d ψ) =
      -singleShuffleLetter d ψ := ShuffleTensorWords.ext (by
    rw [ofShuffle_antipode, ofShuffle_neg]
    change TensorWords.antipode ℝ _ (TensorWords.ofLetter ℝ _ ψ) =
      -(TensorWords.ofLetter ℝ _ ψ)
    simp [TensorWords.ofLetter_eq_of_tprod, antipode_of])
  simp only [LinearMap.comp_apply, letterProd_of_tprod, map_smul, antipode_of,
    PiTensorProduct.reindex_tprod, Fin.revPerm_symm, Fin.revPerm_apply]
  have hp1 : ShuffleTensorWords.antipode ℝ _ (∏ i : Fin k, singleShuffleLetter d (φ i)) =
      (-1 : ℝ) ^ k • ∏ i : Fin k, singleShuffleLetter d (φ i) := by
    simp_rw [← ShuffleTensorWords.antipodeAlgEquiv_apply, map_prod,
      ShuffleTensorWords.antipodeAlgEquiv_apply, hanti1, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin]
    rw [show (-1 : STW d) ^ k = algebraMap ℝ _ ((-1 : ℝ) ^ k) by simp, ← Algebra.smul_def]
  have hp2 : (∏ i : Fin k, singleShuffleLetter d (φ i.rev)) =
      ∏ i : Fin k, singleShuffleLetter d (φ i) := Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hp1, hp2, smul_smul, smul_smul]; congr 1; ring
/-- Conjugating `rightClosureAdjoint` by the antipode yields `leftClosureAdjoint`. -/
theorem antipode_rightClosureAdjoint (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    ShuffleTensorWords.antipode ℝ _ (rightClosureAdjoint d u) =
      leftClosureAdjoint d (ShuffleTensorWords.antipode ℝ _ u) := by
  dsimp only [rightClosureAdjoint, leftClosureAdjoint, LinearMap.comp_apply]
  have hdec := LinearMap.congr_fun
    (TensorWords.deconcatenation_comp_antipode (R := ℝ) (M := Dual d)) u.ofShuffle
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, toShuffle_symm_apply] at hdec ⊢
  rw [ofShuffle_antipode, hdec]
  induction deconcatenation ℝ _ u.ofShuffle using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearEquiv.coe_coe, antipode_mul, antipode_toShuffle, antipode_letterProd]; rw [mul_comm]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Action of `rightClosureAdjoint` on a basis word `shuffleWord d w`. -/
theorem rightClosureAdjoint_shuffleWord {d k : ℕ} (w : Fin k → Fin d) :
    rightClosureAdjoint d (shuffleWord d w) =
      ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (k - j.1) * ((k - j.1).factorial : ℝ)⁻¹) •
        (shuffleWord d (fun i : Fin j.1 ↦ w (Fin.castLE (by omega) i)) *
          ∏ r : Fin (k - j.1), shuffleWord d ![w ⟨j.1 + r.1, by omega⟩]) := by
  dsimp only [rightClosureAdjoint, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ShuffleTensorWords.toShuffle_symm_apply]
  rw [ofShuffle_shuffleWord, tensorWord_def, TensorWords.deconcatenation_of,
    TensorWords.deconcatenationComponent_tprod, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hts (u : Fin j.1 → Fin d) :
      ShuffleTensorWords.toShuffle ℝ _ (tensorWord d u) = shuffleWord d u :=
    ShuffleTensorWords.ext (by simp)
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_coe, letterProd_of_tprod,
    mul_smul_comm, ← tensorWord_def, hts]
  refine congrArg (_ • ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun r _ ↦ ?_))
  apply ShuffleTensorWords.ext; rw [ofShuffle_shuffleWord, tensorWord_def]
  change (TensorWords.ofLetter ℝ _ _) = _; rw [TensorWords.ofLetter_eq_of_tprod]
  exact TensorWords.of_tprod_congr ℝ _ fun i ↦ by rw [Fin.eq_zero i]; rfl

private lemma plSig_algHom {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → Pt d) (u : STW d) :
    plSig hn x u.ofShuffle =
      pathSignatureAlgHom (plPath hn x) 0 1 (isPiecewiseC1On_plPath hn x) u := by
  rw [plSig_eq_evalSignature, evalSignature_def, pathSignatureAlgHom_apply]

/-- The subalgebra `LoopClosureInv^d` of loop-closure invariants (L606–615). -/
noncomputable def loopClosureInv (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := { u | ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    plSig (by omega : 1 ≤ n + 1) (Fin.snoc x (x ⟨0, hn⟩)) u.ofShuffle = plSig hn x u.ofShuffle ∧
    plSig (by omega : 1 ≤ n + 1) (Fin.cons (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) x) u.ofShuffle =
      plSig hn x u.ofShuffle }
  mul_mem' hu hv n hn x := by
    simp only [Set.mem_ofPred_eq, plSig_algHom, map_mul] at hu hv ⊢
    exact ⟨by rw [(hu n hn x).1, (hv n hn x).1], by rw [(hu n hn x).2, (hv n hn x).2]⟩
  one_mem' n hn x := by simp only [plSig_algHom, map_one, and_self]
  add_mem' hu hv n hn x := by
    simp only [Set.mem_ofPred_eq, plSig_def, ofShuffle_add, map_add] at hu hv ⊢
    exact ⟨by rw [(hu n hn x).1, (hv n hn x).1], by rw [(hu n hn x).2, (hv n hn x).2]⟩
  zero_mem' n hn x := by simp only [plSig_def, ofShuffle_zero, map_zero, and_self]
  algebraMap_mem' r n hn x := by simp only [plSig_algHom, AlgHom.commutes, and_self]

/-- Membership in `loopClosureInv d` via polygonal right and left loop closures. -/
@[simp] theorem mem_loopClosureInv_iff (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔ ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      plSig (by omega : 1 ≤ n + 1) (Fin.snoc x (x ⟨0, hn⟩)) u.ofShuffle =
        plSig hn x u.ofShuffle ∧
      plSig (by omega : 1 ≤ n + 1) (Fin.cons (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) x)
        u.ofShuffle = plSig hn x u.ofShuffle := Iff.rfl

/-- Characterization of `loopClosureInv d` via path concatenation with closing segments. -/
theorem mem_loopClosureInv_iff_concatPath_plPath (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔ ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      evalSignature d (concatPath (plPath hn x)
        (plPath (by decide : 1 ≤ 2) ![x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, x ⟨0, hn⟩]))
        u.ofShuffle = evalSignature d (plPath hn x) u.ofShuffle ∧
      evalSignature d (concatPath
        (plPath (by decide : 1 ≤ 2) ![x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, x ⟨0, hn⟩])
        (plPath hn x)) u.ofShuffle = evalSignature d (plPath hn x) u.ofShuffle := by
  rw [mem_loopClosureInv_iff]; refine forall₃_congr fun n hn x ↦ ?_
  rw [plSig_snoc_eq_concatPath hn x (x ⟨0, hn⟩),
    plSig_cons_eq_concatPath hn x (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩), plSig_eq_evalSignature]

/-- Adjoint characterization of `loopClosureInv d` (`[loopcl24, Lemma 4.7]`). -/
theorem mem_loopClosureInv_iff_adjoint (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔ rightClosureAdjoint d u = u ∧ leftClosureAdjoint d u = u := by
  rw [mem_loopClosureInv_iff_concatPath_plPath]; constructor
  · intro h
    refine ⟨ShuffleTensorWords.ext (weak_chen_chow fun n hn x ↦ ?_),
        ShuffleTensorWords.ext (weak_chen_chow fun n hn x ↦ ?_)⟩ <;>
      have hpx := isPiecewiseC1On_plPath hn x
    · rw [plSig_eq_evalSignature, plSig_eq_evalSignature, ← evalSignature_concatPath_rightClosure
        hpx, ← evalSignature_concatPath_plPath_two_right hpx, plPath_one, plPath_zero]
      exact (h n hn x).1
    · rw [plSig_eq_evalSignature, plSig_eq_evalSignature, ← evalSignature_concatPath_leftClosure
        hpx, ← evalSignature_concatPath_plPath_two_left hpx, plPath_one, plPath_zero]
      exact (h n hn x).2
  · rintro ⟨hr, hl⟩ n hn x; have hpx := isPiecewiseC1On_plPath hn x
    refine ⟨?_, ?_⟩ <;> simp only [← plPath_one hn x, ← plPath_zero hn x]
    · rw [evalSignature_concatPath_plPath_two_right hpx, evalSignature_concatPath_rightClosure hpx,
        hr]
    · rw [evalSignature_concatPath_plPath_two_left hpx,
        evalSignature_concatPath_leftClosure hpx, hl]

/-- Continuous path characterization of `loopClosureInv d` (L607–615). -/
theorem mem_loopClosureInv_iff_continuous (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔
      ∀ X : ℝ → EuclideanSpace ℝ (Fin d), TauCeti.IsPiecewiseC1On X 0 1 →
        evalSignature d (concatPath X (plPath (by decide : 1 ≤ 2) ![X 1, X 0])) u.ofShuffle =
          evalSignature d X u.ofShuffle ∧
        evalSignature d (concatPath (plPath (by decide : 1 ≤ 2) ![X 1, X 0]) X) u.ofShuffle =
          evalSignature d X u.ofShuffle := by
  rw [mem_loopClosureInv_iff_adjoint]; constructor
  · rintro ⟨hr, hl⟩ X hX
    rw [evalSignature_concatPath_plPath_two_right hX (X 0), evalSignature_concatPath_rightClosure
      hX, hr, evalSignature_concatPath_plPath_two_left hX (X 1),
      evalSignature_concatPath_leftClosure
      hX, hl]; exact ⟨rfl, rfl⟩
  · intro h; rw [← mem_loopClosureInv_iff_adjoint, mem_loopClosureInv_iff_concatPath_plPath]
    exact fun n hn x ↦ by
      simpa only [plPath_zero, plPath_one] using h (plPath hn x) (isPiecewiseC1On_plPath hn x)

/-- `loopClosureInv d` is closed under the Hopf-algebra antipode (L639). -/
theorem antipode_mem_loopClosureInv {d : ℕ}
    {u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ loopClosureInv d) :
    TauCeti.ShuffleTensorWords.antipode ℝ _ u ∈ loopClosureInv d := by
  rw [mem_loopClosureInv_iff_adjoint] at hu ⊢
  have h1 := congrArg (ShuffleTensorWords.antipode ℝ _)
    (antipode_rightClosureAdjoint d (ShuffleTensorWords.antipode ℝ _ u))
  simp only [antipode_antipode] at h1
  rw [h1, ← antipode_rightClosureAdjoint, hu.2, hu.1]; exact ⟨rfl, rfl⟩

/-- `u - antipode u` lies in `loopClosureInv d` whenever `u ∈ loopClosureInv d` (L639). -/
theorem sub_antipode_mem_loopClosureInv {d : ℕ}
    {u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ loopClosureInv d) :
    u - TauCeti.ShuffleTensorWords.antipode ℝ _ u ∈ loopClosureInv d :=
  (loopClosureInv d).sub_mem hu (antipode_mem_loopClosureInv hu)

end LoopClosureInvariants

/-! ### 3. Cyclic rotations and `fig:2polytope` pentagon witnesses -/

section CyclicRotationsAndFig1

/-- Cyclic right shift `i ↦ i + 1` on `Fin n` (for `n = 0`, the identity). -/
@[expose] def cycleRight : (n : ℕ) → Equiv.Perm (Fin n)
  | 0 => 1 | m + 1 => Equiv.addRight (1 : Fin (m + 1))

/-- Pointwise formula for `cycleRight (m + 1)`. -/
@[simp] theorem cycleRight_apply {m : ℕ} (i : Fin (m + 1)) : cycleRight (m + 1) i = i + 1 := rfl

/-- Pointwise formula for `(cycleRight (m + 1))⁻¹`. -/
@[simp] theorem cycleRight_inv_apply {m : ℕ} (i : Fin (m + 1)) :
    (cycleRight (m + 1))⁻¹ i = i - 1 := by simp [cycleRight, sub_eq_add_neg]

/-- Action of `permPts (cycleRight (m + 1))` shifts coordinates backwards: `i ↦ x (i - 1)`. -/
theorem permPts_cycleRight_apply {E : Type*} {m : ℕ} (x : Fin (m + 1) → E)
    (i : Fin (m + 1)) : permPts (cycleRight (m + 1)) x i = x (i - 1) := by
  rw [permPts_apply, cycleRight_inv_apply]

/-- Action of `permPts (cycleRight (m + 1))⁻¹` shifts coordinates forwards: `i ↦ x (i + 1)`. -/
theorem permPts_cycleRight_inv_apply {E : Type*} {m : ℕ} (x : Fin (m + 1) → E)
    (i : Fin (m + 1)) : permPts (cycleRight (m + 1))⁻¹ x i = x (i + 1) := by
  rw [permPts_apply, inv_inv, cycleRight_apply]

private lemma toConv_lineMap_self {d : ℕ} (v : Pt d) :
    WithConv.toConv (pathSignature (AffineMap.lineMap v v) 0 1) = 1 := by
  refine WithConv.ext (TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_)
  rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply, pathSignature_lineMap,
    TensorWords.counit_eq_counit]
  rcases k with _ | k
  · rw [Fin.prod_univ_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, show
      TensorWords.of ℝ _ 0 (PiTensorProduct.tprod ℝ φ) = 1 from by
        rw [TensorWords.one_eq_of_zero]; exact of_tprod_congr ℝ _ fun i ↦ i.elim0,
      TensorWords.counit_one]
  · simp [sub_self, TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]
private lemma fin_castSucc_add_one {n : ℕ} (j : Fin n) :
    (j.castSucc + 1 : Fin (n + 1)) = j.succ := by
  rcases n with _ | n; · exact j.elim0
  · exact Fin.ext (by
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by have := j.isLt; omega))
private lemma fin_succ_sub_one {n : ℕ} (j : Fin n) : (j.succ - 1 : Fin (n + 1)) = j.castSucc :=
  sub_eq_of_eq_add (fin_castSucc_add_one j).symm
private lemma plSig_permPts_cycleRight_closed {d m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → Pt d)
    (hx : x (Fin.last m) = x 0) (w : TW d) :
    plSig (by omega : 1 ≤ m + 1) (permPts (cycleRight (m + 1)) x) w =
      plSig (by omega : 1 ≤ m) (Fin.init x) w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [plSig_eq_polygonalSignature, plSig_eq_polygonalSignature]; refine LinearMap.congr_fun
    (congrArg WithConv.ofConv (show WithConv.toConv (polygonalSignature _) = _ from ?_)) w
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ,
    show permPts (cycleRight (k + 1 + 1)) x (0 : Fin (k + 1)).castSucc = x 0 from by
      rw [permPts_cycleRight_apply, Fin.castSucc_zero, zero_sub,
        show (-1 : Fin (k + 1 + 1)) = Fin.last (k + 1) from Fin.ext (by simp [Fin.val_neg]), hx],
    show permPts (cycleRight (k + 1 + 1)) x (0 : Fin (k + 1)).succ = x 0 from by
      rw [permPts_cycleRight_apply, fin_succ_sub_one]; rfl,
    List.prod_cons, toConv_lineMap_self, one_mul, toConv_polygonalSignature_eq_listProd]
  congr 2; funext i; rw [permPts_cycleRight_apply, permPts_cycleRight_apply, Fin.castSucc_succ,
    fin_succ_sub_one, fin_succ_sub_one]; rfl
private lemma plSig_permPts_cycleRight_inv_closed {d m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → Pt d)
    (hx : x (Fin.last m) = x 0) (w : TW d) :
    plSig (by omega : 1 ≤ m + 1) (permPts (cycleRight (m + 1))⁻¹ x) w =
      plSig (by omega : 1 ≤ m) (Fin.tail x) w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [plSig_eq_polygonalSignature, plSig_eq_polygonalSignature]; refine LinearMap.congr_fun
    (congrArg WithConv.ofConv (show WithConv.toConv (polygonalSignature _) = _ from ?_)) w
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    show permPts (cycleRight (k + 1 + 1))⁻¹ x (Fin.last k).castSucc = x 0 from by
      rw [permPts_cycleRight_inv_apply, fin_castSucc_add_one, Fin.succ_last, hx],
    show permPts (cycleRight (k + 1 + 1))⁻¹ x (Fin.last k).succ = x 0 from by
      rw [permPts_cycleRight_inv_apply, Fin.succ_last, Fin.last_add_one],
    toConv_lineMap_self, mul_one, toConv_polygonalSignature_eq_listProd]
  congr 2; funext i; rw [permPts_cycleRight_inv_apply, permPts_cycleRight_inv_apply,
    fin_castSucc_add_one, ← Fin.castSucc_succ, fin_castSucc_add_one]; rfl
private lemma loopClosure_of_closedLoop_cycleRight {d : ℕ} {u : STW d}
    (h : ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1) → Pt d), x (Fin.last n) = x 0 →
      plSig (by omega : 1 ≤ n + 1) (permPts (cycleRight (n + 1)) x) u.ofShuffle =
        plSig (by omega : 1 ≤ n + 1) x u.ofShuffle ∧
      plSig (by omega : 1 ≤ n + 1) (permPts (cycleRight (n + 1))⁻¹ x) u.ofShuffle =
        plSig (by omega : 1 ≤ n + 1) x u.ofShuffle) : u ∈ loopClosureInv d := by
  rw [mem_loopClosureInv_iff]; intro n hn x; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs : (Fin.snoc x (x 0) : Fin (m + 2) → Pt d) (Fin.last (m + 1)) =
      (Fin.snoc x (x 0) : Fin (m + 2) → Pt d) 0 := by
    rw [Fin.snoc_last, show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
      Fin.snoc_castSucc]
  have hc : (Fin.cons (x ⟨m, by omega⟩) x : Fin (m + 2) → Pt d) (Fin.last (m + 1)) =
      (Fin.cons (x ⟨m, by omega⟩) x : Fin (m + 2) → Pt d) 0 := by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero]; exact congrArg x (Fin.ext rfl)
  have hR := (h (m + 1) hn (Fin.snoc x (x 0)) hs).1
  have hL := (h (m + 1) hn (Fin.cons (x ⟨m, by omega⟩) x) hc).2
  rw [plSig_permPts_cycleRight_closed hn _ hs, Fin.init_snoc] at hR
  rw [plSig_permPts_cycleRight_inv_closed hn _ hc, Fin.tail_cons] at hL; exact ⟨hR.symm, hL.symm⟩

/-- `u ∈ loopClosureInv d` iff `u` is invariant under `Subgroup.zpowers (cycleRight n)`
for all `n ≥ 1` (`[loopcl24, Proposition 4.3]`, L728). -/
theorem mem_loopClosureInv_iff_forall_cycleRight (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔
      ∀ n : ℕ, 1 ≤ n → u ∈ invWords d n (Subgroup.zpowers (cycleRight n)) := by
  constructor
  · intro hu n hn; rw [mem_invWords_iff hn]
    have hgen (x : Fin n → Pt d) :
        plSig hn (permPts (cycleRight n) x) u.ofShuffle = plSig hn x u.ofShuffle := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; let y := permPts (cycleRight (m + 1)) x
      have hm1 : (-1 : Fin (m + 1)) = Fin.last m := by
        rcases m with _ | m; · decide
        · exact Fin.ext (by simp [Fin.val_neg, Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
      have hsame : Fin.snoc y (y 0) =
          Fin.cons (α := fun _ ↦ Pt d) (x ⟨m + 1 - 1, by omega⟩) x := by
        ext i r; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ]; simp [y, hm1, Fin.last]
        · refine Fin.cases ?_ (fun j' ↦ ?_) j; · simp [y, hm1, Fin.last]
          · rw [Fin.snoc_castSucc, Fin.castSucc_succ, Fin.cons_succ,
              show y j'.succ = x (j'.succ - 1) from permPts_cycleRight_apply x j'.succ,
              fin_succ_sub_one]
      rw [← ((mem_loopClosureInv_iff d u).mp hu (m + 1) hn y).1, ← ((mem_loopClosureInv_iff d u).mp
        hu (m + 1) hn x).2, show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl, hsame]
    have hinv_neg (x : Fin n → Pt d) :
        plSig hn (permPts (cycleRight n)⁻¹ x) u.ofShuffle = plSig hn x u.ofShuffle := by
      simpa only [permPts_permPts_inv] using (hgen (permPts (cycleRight n)⁻¹ x)).symm
    intro σ hσ x; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ; clear hσ
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, permPts_mul, hgen, ih]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-↑k) (-1 : ℤ), zpow_add, zpow_neg_one, permPts_mul, hinv_neg,
        ih]
  · intro h; refine loopClosure_of_closedLoop_cycleRight fun n hn x _ ↦ ?_
    have hi := (mem_invWords_iff (by omega : 1 ≤ n + 1) _ u).mp (h (n + 1) (by omega))
    exact ⟨hi _ (Subgroup.mem_zpowers _) x, hi _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) x⟩

/-- Closed-loop cyclic rotation characterization (L626–628): `u ∈ loopClosureInv d` iff rotating
every closed polygonal loop (`x_last = x 0`) by `cycleRight` and `(cycleRight)⁻¹` fixes `plSig`. -/
theorem mem_loopClosureInv_iff_closedLoop_cycleRight (d : ℕ)
    (u : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    u ∈ loopClosureInv d ↔
      ∀ (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)),
        x (Fin.last n) = x 0 →
          plSig (by omega : 1 ≤ n + 1) (permPts (cycleRight (n + 1)) x) u.ofShuffle =
            plSig (by omega : 1 ≤ n + 1) x u.ofShuffle ∧
          plSig (by omega : 1 ≤ n + 1) (permPts (cycleRight (n + 1))⁻¹ x) u.ofShuffle =
            plSig (by omega : 1 ≤ n + 1) x u.ofShuffle :=
  ⟨fun hu n hn x _ ↦ by
    have hi := (mem_invWords_iff (by omega : 1 ≤ n + 1) _ u).mp
      ((mem_loopClosureInv_iff_forall_cycleRight d u).mp hu (n + 1) (by omega))
    exact ⟨hi _ (Subgroup.mem_zpowers _) x, hi _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) x⟩,
    loopClosure_of_closedLoop_cycleRight⟩

/-- **Pentagon witness (`fig:2polytope`, L617–618)**: on `Fin 5 → ℝ^2`, the right closure of
the `k`-th cyclic path equals the left closure of the `(k + 1)`-th cyclic path. -/
theorem fig_2polytope_loopClosure (x : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    let path : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2) := fun k ↦ permPts ((cycleRight 5)⁻¹ ^ k) x
    (∀ k : ℕ, Fin.snoc (path k) (path k 0) =
      Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (path (k + 1) 4) (path (k + 1))) ∧
    (∀ u ∈ loopClosureInv 2, ∀ k : ℕ,
      plSig (by decide : 1 ≤ 5) (path k) u.ofShuffle =
        plSig (by decide : 1 ≤ 5) x u.ofShuffle) := by
  intro path; refine ⟨fun k ↦ ?_, fun u hu k ↦ ?_⟩
  · have hstep (i : Fin 5) : path (k + 1) i = path k (i + 1) := by
      dsimp only [path]; rw [pow_succ', permPts_mul, permPts_cycleRight_inv_apply]
    ext i r; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, hstep]; rfl
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Fin.snoc_castSucc, show Fin.castSucc (0 : Fin 5) = 0 from rfl, Fin.cons_zero, hstep]
        rfl
      · rw [Fin.snoc_castSucc, Fin.castSucc_succ, Fin.cons_succ, hstep, fin_castSucc_add_one]
  · have hmem := (mem_invWords_iff (by decide : 1 ≤ 5) _ u).mp
      ((mem_loopClosureInv_iff_forall_cycleRight 2 u).mp hu 5 (by decide))
    exact hmem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k) x

end CyclicRotationsAndFig1

end Papers.arxiv_2412_11283
