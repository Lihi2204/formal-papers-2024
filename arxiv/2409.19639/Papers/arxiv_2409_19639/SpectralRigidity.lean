module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19639.KacWardBlocks

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Face Spectral Decomposition (`lem:spectral`) and Global Kernel Rigidity

This module formalizes Lemma 2.2 (`lem:spectral`) and the operator-norm rigidity argument of
Section 2.3 of `arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by
Marcin Lis) under standard Lean axioms:

1. **Face spinor basis**: `facePerimeter`, `phiPlus` (`φ^{u,+}`), `phiMinus` (`φ^{u,-}`), and
   the unit-norm orthogonal complement `phiZero`, together with their inner-product relations.
2. **Lemma 2.2 (`lem:spectral`)**: `subdividedLambdaTilde_mulVec_phiPlus`
   (`\tilde{\Lambda} \varphi^{u,+} = \varphi^{u,+}`), `subdividedLambdaTilde_mulVec_phiMinus`
   (`\tilde{\Lambda} \varphi^{u,-} = -\varphi^{u,-}`), and `subdividedLambdaTilde_mulVec_phiZero`
   (`\tilde{\Lambda} \varphi^{u,0} = 0`).
3. **Parseval identity & global kernel rigidity**: `sum_norm_sq_subdividedLambdaTilde_face`,
   `coeff_phiZero_eq_zero_of_mem_ker`, `face_spoke_eq_of_mem_ker`, and
   `face_spoke_symm_eq_of_mem_ker`.

## Source correspondence

* `3d.tex`, lines 354–401: Lemma `lem:spectral` and the Euclidean
  operator-norm rigidity reduction for `\ker(1 - \Lambda)`.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph
open scoped ComplexConjugate

section FaceBasis

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem finRotate3_zero : finRotate 3 0 = 1 := rfl
private theorem finRotate3_one : finRotate 3 1 = 2 := rfl
private theorem finRotate3_two : finRotate 3 2 = 0 := rfl

private theorem finRotate3_ne_self (i : Fin 3) : finRotate 3 i ≠ i := by
  fin_cases i <;> decide

private theorem finRotate3_sq_ne_self (i : Fin 3) : finRotate 3 (finRotate 3 i) ≠ i := by
  fin_cases i <;> decide

private theorem finRotate3_cube (i : Fin 3) : finRotate 3 (finRotate 3 (finRotate 3 i)) = i := by
  fin_cases i <;> rfl

/-- Sum of edge lengths `∑_{i : Fin 3} ρ_{e_i}^2` around triangular face `u`. -/
noncomputable def facePerimeter (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) : ℝ :=
  ∑ i : Fin 3, iso.edgeRhoSq hsd (faceDualDart Φ htri ho hsd u i)

/-- Unfolding lemma for `facePerimeter`. -/
theorem facePerimeter_def (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    facePerimeter (hsd := hsd) iso u =
      ∑ i : Fin 3, iso.edgeRhoSq hsd (faceDualDart Φ htri ho hsd u i) := by rfl

/-- The perimeter `facePerimeter iso u` of every oriented triangular face `u` is positive. -/
theorem facePerimeter_pos (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    0 < facePerimeter (hsd := hsd) iso u := by
  rw [facePerimeter_def, Fin.sum_univ_three]
  have hpos : ∀ i : Fin 3, 0 < iso.edgeRhoSq hsd (faceDualDart Φ htri ho hsd u i) := fun i ↦ by
    rw [FaceIsometryData.edgeRhoSq_def]
    exact (iso.clockwise_and_angles hori hsd (faceDualDart Φ htri ho hsd u i)).1
  linarith [hpos 0, hpos 1, hpos 2]

/-- The `+1`-eigenvector `φ^{u,+}` of `\tilde{\Lambda}` supported on `Out_u`. -/
noncomputable def phiPlus (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (d : (dualSubGraph Φ k).Dart) : ℂ :=
  match d.fst, d.snd with
  | Sum.inl v, Sum.inr (e, _) =>
      @ite ℂ (v = u) (Classical.propDecidable _) (iso.edgeRho hsd e : ℂ) 0
  | _, _ => 0

/-- Unfolding lemma for `phiPlus` on spoke darts leaving face `u`. -/
@[simp, grind =]
theorem phiPlus_apply_spoke (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (e : Φ.dualGraph.Dart) (he : e.fst = u) :
    phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k e) = (iso.edgeRho hsd e : ℂ) := by
  simp [phiPlus, faceSpokeDart_fst, faceSpokeDart_snd, he]

/-- `phiPlus iso k u` vanishes outside `Out_u`. -/
theorem phiPlus_apply_of_fst_ne (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    {d : (dualSubGraph Φ k).Dart} (hd : d.fst ≠ Sum.inl u) :
    phiPlus (hsd := hsd) iso k u d = 0 := by
  rcases d with ⟨⟨a, b⟩, _⟩
  rcases a with v | ⟨e₁, i₁⟩
  · have hne : v ≠ u := fun h ↦ hd (congrArg Sum.inl h)
    rcases b with w | ⟨e₂, i₂⟩ <;> simp [phiPlus, hne]
  · simp [phiPlus]

/-- The `-1`-eigenvector `φ^{u,-}` of `\tilde{\Lambda}` supported on `Out_u`. -/
noncomputable def phiMinus (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (d : (dualSubGraph Φ k).Dart) : ℂ :=
  match d.fst, d.snd with
  | Sum.inl v, Sum.inr (e, _) =>
      @ite ℂ (v = u) (Classical.propDecidable _)
        ((iso.edgeRho hsd e : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd e : ℂ))) 0
  | _, _ => 0

/-- Unfolding lemma for `phiMinus` on spoke darts leaving face `u`. -/
@[simp, grind =]
theorem phiMinus_apply_spoke (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (e : Φ.dualGraph.Dart) (he : e.fst = u) :
    phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k e) =
      (iso.edgeRho hsd e : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd e : ℂ)) := by
  simp [phiMinus, faceSpokeDart_fst, faceSpokeDart_snd, he]

/-- `phiMinus iso k u` vanishes outside `Out_u`. -/
theorem phiMinus_apply_of_fst_ne (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    {d : (dualSubGraph Φ k).Dart} (hd : d.fst ≠ Sum.inl u) :
    phiMinus (hsd := hsd) iso k u d = 0 := by
  rcases d with ⟨⟨a, b⟩, _⟩
  rcases a with v | ⟨e₁, i₁⟩
  · have hne : v ≠ u := fun h ↦ hd (congrArg Sum.inl h)
    rcases b with w | ⟨e₂, i₂⟩ <;> simp [phiMinus, hne]
  · simp [phiMinus]

private noncomputable def phiZeroCoord (iso : FaceIsometryData Φ htri ho x n)
    (u : Φ.Face) (i : Fin 3) : ℂ :=
  let e := faceDualDart Φ htri ho hsd u
  let i₁ := finRotate 3 i
  let i₂ := finRotate 3 i₁
  ((iso.edgeRho hsd (e i₁) * iso.edgeRho hsd (e i₂) /
      facePerimeter (hsd := hsd) iso u : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (iso.betaAngle hsd (e i₂) : ℂ)) -
      Complex.exp (Complex.I * (iso.betaAngle hsd (e i₁) : ℂ)))

/-- The unit-norm `0`-eigenvector `φ^{u,0}` of `\tilde{\Lambda}` supported on `Out_u`. -/
noncomputable def phiZero (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (d : (dualSubGraph Φ k).Dart) : ℂ :=
  @dite ℂ (∃ i : Fin 3, faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i) = d)
    (Classical.propDecidable _) (fun h ↦ phiZeroCoord (hsd := hsd) iso u h.choose) (fun _ ↦ 0)

/-- Evaluation of `phiZero` on the `i`-th cyclic spoke dart leaving face `u`. -/
theorem phiZero_apply_spoke (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    (i : Fin 3) :
    phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
      ((iso.edgeRho hsd (faceDualDart Φ htri ho hsd u (finRotate 3 i)) *
          iso.edgeRho hsd (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i))) /
          facePerimeter (hsd := hsd) iso u : ℝ) : ℂ) *
        (Complex.exp (Complex.I *
            (iso.betaAngle hsd (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i))) : ℂ)) -
          Complex.exp (Complex.I *
            (iso.betaAngle hsd (faceDualDart Φ htri ho hsd u (finRotate 3 i)) : ℂ))) := by
  classical
  have hex : ∃ j : Fin 3, faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j) =
      faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i) := ⟨i, rfl⟩
  rw [phiZero, dite_eq_left hex]
  have hch : hex.choose = i :=
    faceDualDart_injective Φ htri ho hsd u (faceSpokeDart_injective hex.choose_spec)
  rw [hch]; rfl

/-- `phiZero iso k u` vanishes outside `Out_u`. -/
theorem phiZero_apply_of_fst_ne (iso : FaceIsometryData Φ htri ho x n) (k : ℕ) (u : Φ.Face)
    {d : (dualSubGraph Φ k).Dart} (hd : d.fst ≠ Sum.inl u) :
    phiZero (hsd := hsd) iso k u d = 0 := by
  classical
  have hnex : ¬ ∃ i : Fin 3, faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i) = d := by
    rintro ⟨i, rfl⟩
    exact hd (by rw [faceSpokeDart_fst, faceDualDart_fst])
  rw [phiZero, dite_eq_right hnex]

private theorem exists_faceSpokeDart_of_fst_eq_inl {d : (dualSubGraph Φ k).Dart} {u : Φ.Face}
    (hd : d.fst = Sum.inl u) :
    ∃ i : Fin 3, d = faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i) := by
  rcases d with ⟨⟨a, b⟩, hadj⟩
  change a = Sum.inl u at hd; subst hd
  rcases b with v | ⟨e, i₀⟩
  · exact ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
  · obtain ⟨hu, hi0⟩ := (dualSubGraph_adj_inl_inr Φ k u e i₀).mp hadj
    obtain ⟨i, rfl⟩ := exists_faceDualDart_of_fst (htri := htri) (ho := ho) (hsd := hsd) hu
    refine ⟨i, Dart.ext _ _ (Prod.ext ?_ ?_)⟩
    · rw [faceSpokeDart_fst, faceDualDart_fst]
    · rw [faceSpokeDart_snd]; exact congrArg (fun j ↦ Sum.inr (_, j)) (Fin.ext hi0)

private theorem sum_dart_eq_sum_faceSpokeDart [Fintype Φ.Face] [DecidableEq Φ.Face]
    [DecidableRel Φ.dualGraph.Adj] {α : Type*} [AddCommMonoid α] (u : Φ.Face)
    (f : (dualSubGraph Φ k).Dart → α)
    (hf : ∀ d : (dualSubGraph Φ k).Dart, d.fst ≠ Sum.inl u → f d = 0) :
    ∑ d : (dualSubGraph Φ k).Dart, f d =
      ∑ i : Fin 3, f (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) := by
  classical
  let s : Fin 3 → (dualSubGraph Φ k).Dart :=
    fun i ↦ faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)
  have hs_inj : Function.Injective s :=
    faceSpokeDart_injective.comp (faceDualDart_injective Φ htri ho hsd u)
  rw [← Finset.sum_image (s := (Finset.univ : Finset (Fin 3))) (f := f) (g := s)
    (fun a _ b _ h ↦ hs_inj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_
  by_contra hne
  have hfst : d.fst = Sum.inl u := by
    by_contra hfne; exact hne (hf d hfne)
  obtain ⟨i, hi⟩ := exists_faceSpokeDart_of_fst_eq_inl (htri := htri) (ho := ho) (hsd := hsd) hfst
  exact hd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)

private theorem star_exp_neg_I_mul (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]

private theorem star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]

private theorem exp_I_mul_mul_exp_neg_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]; convert Complex.exp_zero; ring

private theorem edgeRho_sq_eq (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    iso.edgeRho hsd e * iso.edgeRho hsd e = iso.edgeRhoSq hsd e := by
  rw [FaceIsometryData.edgeRho_def]
  have hpos : 0 ≤ iso.edgeRhoSq hsd e := by
    rw [FaceIsometryData.edgeRhoSq_def]
    exact (iso.clockwise_and_angles hori hsd e).1.le
  exact Real.mul_self_sqrt hpos

private theorem phiPlus_dot_phiPlus_fin3 (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiPlus (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
      (facePerimeter (hsd := hsd) iso u : ℂ) := by
  rw [facePerimeter_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phiPlus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u i),
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, edgeRho_sq_eq iso hori]

private theorem phiMinus_dot_phiMinus_fin3 (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiMinus (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
      (facePerimeter (hsd := hsd) iso u : ℂ) := by
  rw [facePerimeter_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := faceDualDart Φ htri ho hsd u i
  rw [phiMinus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u i),
    star_mul', star_exp_neg_I_mul, Complex.star_def, Complex.conj_ofReal]
  calc (iso.edgeRho hsd e : ℂ) * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ)) *
        ((iso.edgeRho hsd e : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd e : ℂ)))
      = ((iso.edgeRho hsd e * iso.edgeRho hsd e : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ)) *
            Complex.exp (-Complex.I * (iso.betaAngle hsd e : ℂ))) := by push_cast; ring
    _ = (iso.edgeRhoSq hsd e : ℂ) := by
          rw [edgeRho_sq_eq iso hori, exp_I_mul_mul_exp_neg_I_mul, mul_one]

private theorem phiPlus_dot_phiMinus_fin3 (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiPlus (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
  set e := faceDualDart Φ htri ho hsd u
  set hs3 := (Φ.isTriangulation_iff.mp htri).2 u
  set z : Fin 3 → ℂ := fun m ↦ iso.zCorner ⟨u, Fin.cast hs3.symm m⟩
  have hterm : ∀ i : Fin 3,
      star (phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k (e i))) *
        phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (e i)) =
        star (z i - z (finRotate 3 i)) := fun i ↦ by
    rw [phiPlus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u i),
      phiMinus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u i)]
    have hcz := cornerZ_faceDualDart (hsd := hsd) iso u i
    have hexp := iso.exp_I_mul_betaAngle hori hsd (e i)
    rw [hcz.1, hcz.2.1] at hexp
    have hρpos : 0 < iso.edgeRhoSq hsd (e i) := by
      rw [FaceIsometryData.edgeRhoSq_def]; exact (iso.clockwise_and_angles hori hsd (e i)).1
    have hdiff : z i - z (finRotate 3 i) = (iso.edgeRhoSq hsd (e i) : ℂ) *
        Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ)) := by
      rw [hexp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρpos.ne')]
    rw [hdiff, star_mul', star_exp_I_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, edgeRho_sq_eq iso hori]
  simp_rw [hterm, Fin.sum_univ_three, ← star_add, finRotate3_zero, finRotate3_one, finRotate3_two]
  have h0 : (z 0 - z 1) + (z 1 - z 2) + (z 2 - z 0) = 0 := by ring
  rw [h0, star_zero]

private theorem phiPlus_dot_phiZero_fin3 (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiPlus (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
  simp_rw [phiPlus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u _),
    phiZero_apply_spoke (hsd := hsd) iso k u, Complex.star_def, Complex.conj_ofReal]
  rw [Fin.sum_univ_three]
  simp only [finRotate3_zero, finRotate3_one, finRotate3_two, Complex.ofReal_div,
    Complex.ofReal_mul]
  ring

private theorem phiMinus_dot_phiZero_fin3 (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiMinus (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
  simp_rw [phiMinus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u _),
    phiZero_apply_spoke (hsd := hsd) iso k u, star_mul', star_exp_neg_I_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [Fin.sum_univ_three]
  simp only [finRotate3_zero, finRotate3_one, finRotate3_two, Complex.ofReal_div,
    Complex.ofReal_mul]
  ring

private theorem phiZero_dot_phiZero_fin3 (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    ∑ i : Fin 3, star (phiZero (hsd := hsd) iso k u
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 1 := by
  set e := faceDualDart Φ htri ho hsd u
  set P : ℝ := facePerimeter (hsd := hsd) iso u
  have hP_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (facePerimeter_pos iso hori u).ne'
  set a : Fin 3 → ℂ := fun i ↦ (iso.edgeRho hsd (e i) : ℂ)
  set b : Fin 3 → ℂ := fun i ↦ (iso.edgeRho hsd (e i) : ℂ) *
    Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ))
  have ha : ∀ i, star (a i) * a i = (iso.edgeRhoSq hsd (e i) : ℂ) := fun i ↦ by
    simp only [a, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [edgeRho_sq_eq iso hori]
  have hb : ∀ i, star (b i) * b i = (iso.edgeRhoSq hsd (e i) : ℂ) := fun i ↦ by
    simp only [b, star_mul', star_exp_neg_I_mul, Complex.star_def, Complex.conj_ofReal]
    calc (iso.edgeRho hsd (e i) : ℂ) * Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ)) *
          ((iso.edgeRho hsd (e i) : ℂ) * Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ)))
        = ((iso.edgeRho hsd (e i) * iso.edgeRho hsd (e i) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (iso.betaAngle hsd (e i) : ℂ)) *
              Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ))) := by push_cast; ring
      _ = (iso.edgeRhoSq hsd (e i) : ℂ) := by
            rw [edgeRho_sq_eq iso hori, exp_I_mul_mul_exp_neg_I_mul, mul_one]
  have hab : star (a 0) * b 0 + star (a 1) * b 1 + star (a 2) * b 2 = 0 := by
    have h0 := phiPlus_dot_phiMinus_fin3 (hsd := hsd) (k := k) iso hori u
    rw [Fin.sum_univ_three] at h0
    simpa [a, b, e, phiPlus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u _),
      phiMinus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u _)] using h0
  have hP_eq : (P : ℂ) = (iso.edgeRhoSq hsd (e 0) : ℂ) + (iso.edgeRhoSq hsd (e 1) : ℂ) +
      (iso.edgeRhoSq hsd (e 2) : ℂ) := by
    simp only [P, e, facePerimeter_def, Fin.sum_univ_three, Complex.ofReal_add]
  have hcross : ∀ i : Fin 3,
      phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (e i)) =
        (P : ℂ)⁻¹ * star (a (finRotate 3 i) * b (finRotate 3 (finRotate 3 i)) -
          a (finRotate 3 (finRotate 3 i)) * b (finRotate 3 i)) := fun i ↦ by
    rw [phiZero_apply_spoke (hsd := hsd) iso k u i]
    simp only [a, b, star_sub, star_mul', star_exp_neg_I_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_mul]
    ring
  simp_rw [hcross]
  rw [Fin.sum_univ_three]
  simp only [finRotate3_zero, finRotate3_one, finRotate3_two, star_mul', star_inv₀, star_star]
  have hstarP : star (P : ℂ) = (P : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [hstarP]
  have hlag :
      (a 1 * b 2 - a 2 * b 1) * star (a 1 * b 2 - a 2 * b 1) +
        (a 2 * b 0 - a 0 * b 2) * star (a 2 * b 0 - a 0 * b 2) +
        (a 0 * b 1 - a 1 * b 0) * star (a 0 * b 1 - a 1 * b 0) +
        (star (a 0) * b 0 + star (a 1) * b 1 + star (a 2) * b 2) *
          star (star (a 0) * b 0 + star (a 1) * b 1 + star (a 2) * b 2) =
      (star (a 0) * a 0 + star (a 1) * a 1 + star (a 2) * a 2) *
        (star (b 0) * b 0 + star (b 1) * b 1 + star (b 2) * b 2) := by
    simp only [star_sub, star_add, star_mul', star_star]; ring
  rw [hab, zero_mul, add_zero, ha 0, ha 1, ha 2, hb 0, hb 1, hb 2, ← hP_eq] at hlag
  have hsum_eq :
      (P : ℂ)⁻¹ * (a 1 * b 2 - a 2 * b 1) * ((P : ℂ)⁻¹ * star (a 1 * b 2 - a 2 * b 1)) +
        (P : ℂ)⁻¹ * (a 2 * b 0 - a 0 * b 2) * ((P : ℂ)⁻¹ * star (a 2 * b 0 - a 0 * b 2)) +
        (P : ℂ)⁻¹ * (a 0 * b 1 - a 1 * b 0) * ((P : ℂ)⁻¹ * star (a 0 * b 1 - a 1 * b 0)) =
      (P : ℂ)⁻¹ * (P : ℂ)⁻¹ *
        ((a 1 * b 2 - a 2 * b 1) * star (a 1 * b 2 - a 2 * b 1) +
          (a 2 * b 0 - a 0 * b 2) * star (a 2 * b 0 - a 0 * b 2) +
          (a 0 * b 1 - a 1 * b 0) * star (a 0 * b 1 - a 1 * b 0)) := by ring
  rw [hsum_eq, hlag]; field_simp [hP_ne]

/-- Squared norm of `phiPlus iso k u` equals `facePerimeter iso u`. -/
theorem phiPlus_dot_phiPlus (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
      (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiPlus (hsd := hsd) iso k u d) * phiPlus (hsd := hsd) iso k u d =
      (facePerimeter (hsd := hsd) iso u : ℂ) := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiPlus_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiPlus_dot_phiPlus_fin3 iso hori u

/-- Squared norm of `phiMinus iso k u` equals `facePerimeter iso u`. -/
theorem phiMinus_dot_phiMinus (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
      (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiMinus (hsd := hsd) iso k u d) * phiMinus (hsd := hsd) iso k u d =
      (facePerimeter (hsd := hsd) iso u : ℂ) := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiMinus_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiMinus_dot_phiMinus_fin3 iso hori u

/-- `phiPlus iso k u` and `phiMinus iso k u` are orthogonal on `Out_u`. -/
theorem phiPlus_dot_phiMinus (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
      (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiPlus (hsd := hsd) iso k u d) * phiMinus (hsd := hsd) iso k u d = 0 := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiPlus_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiPlus_dot_phiMinus_fin3 iso hori u

/-- `phiPlus iso k u` and `phiZero iso k u` are orthogonal. -/
theorem phiPlus_dot_phiZero (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiPlus (hsd := hsd) iso k u d) * phiZero (hsd := hsd) iso k u d = 0 := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiPlus_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiPlus_dot_phiZero_fin3 iso u

/-- `phiMinus iso k u` and `phiZero iso k u` are orthogonal. -/
theorem phiMinus_dot_phiZero (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiMinus (hsd := hsd) iso k u d) * phiZero (hsd := hsd) iso k u d = 0 := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiMinus_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiMinus_dot_phiZero_fin3 iso u

/-- `phiZero iso k u` has unit Euclidean norm. -/
theorem phiZero_dot_phiZero (iso : FaceIsometryData Φ htri ho x n)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
      (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) :
    ∑ d : (dualSubGraph Φ k).Dart,
        star (phiZero (hsd := hsd) iso k u d) * phiZero (hsd := hsd) iso k u d = 1 := by
  rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _
    (fun d hd ↦ by rw [phiZero_apply_of_fst_ne (hsd := hsd) iso k u hd, star_zero, zero_mul])]
  exact phiZero_dot_phiZero_fin3 iso hori u

private noncomputable def faceUnitaryMatrix
    (iso : FaceIsometryData Φ htri ho x n) (u : Φ.Face) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j ↦
    let e := faceDualDart Φ htri ho hsd u
    let sP := Real.sqrt (facePerimeter (hsd := hsd) iso u)
    match j with
    | 0 => ((iso.edgeRho hsd (e i) / sP : ℝ) : ℂ)
    | 1 => ((iso.edgeRho hsd (e i) / sP : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (iso.betaAngle hsd (e i) : ℂ))
    | 2 => phiZeroCoord (hsd := hsd) iso u i

private theorem faceUnitaryMatrix_conjTranspose_mul
    (iso : FaceIsometryData Φ htri ho x n) (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) :
    (faceUnitaryMatrix (hsd := hsd) iso u)ᴴ * faceUnitaryMatrix (hsd := hsd) iso u = 1 := by
  set U := faceUnitaryMatrix (hsd := hsd) iso u
  set P := facePerimeter (hsd := hsd) iso u
  have hP_pos : 0 < P := facePerimeter_pos iso hori u
  have hsP_sq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP_pos.le]
  have hcol0 : ∀ i : Fin 3, U i 0 = (Real.sqrt P : ℂ)⁻¹ *
      phiPlus (hsd := hsd) iso 0 u (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i)) :=
    fun i ↦ by
      simp only [U, P, faceUnitaryMatrix,
        phiPlus_apply_spoke (hsd := hsd) iso 0 u _ (faceDualDart_fst u i), Complex.ofReal_div]
      ring
  have hcol1 : ∀ i : Fin 3, U i 1 = (Real.sqrt P : ℂ)⁻¹ *
      phiMinus (hsd := hsd) iso 0 u (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i)) :=
    fun i ↦ by
      simp only [U, P, faceUnitaryMatrix,
        phiMinus_apply_spoke (hsd := hsd) iso 0 u _ (faceDualDart_fst u i), Complex.ofReal_div]
      ring
  have hcol2 : ∀ i : Fin 3, U i 2 =
      phiZero (hsd := hsd) iso 0 u (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i)) :=
    fun i ↦ by
      simp only [U, faceUnitaryMatrix, phiZero_apply_spoke (hsd := hsd) iso 0 u, phiZeroCoord]
  have hstarsP : star (Real.sqrt P : ℂ)⁻¹ = (Real.sqrt P : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h00 : ∑ i : Fin 3, star (U i 0) * U i 0 = 1 := by
    simp_rw [hcol0, star_mul', hstarsP]
    have hfactor : ∀ i : Fin 3,
        (Real.sqrt P : ℂ)⁻¹ * star (phiPlus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
        ((Real.sqrt P : ℂ)⁻¹ * phiPlus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) =
        ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ))⁻¹ *
          (star (phiPlus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
          phiPlus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) := fun _ ↦ by
      rw [mul_inv]; ring
    simp_rw [hfactor, ← Finset.mul_sum, phiPlus_dot_phiPlus_fin3 iso hori u, hsP_sq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hP_pos.ne')
  have h11 : ∑ i : Fin 3, star (U i 1) * U i 1 = 1 := by
    simp_rw [hcol1, star_mul', hstarsP]
    have hfactor : ∀ i : Fin 3,
        (Real.sqrt P : ℂ)⁻¹ * star (phiMinus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
        ((Real.sqrt P : ℂ)⁻¹ * phiMinus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) =
        ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ))⁻¹ *
          (star (phiMinus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
          phiMinus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) := fun _ ↦ by
      rw [mul_inv]; ring
    simp_rw [hfactor, ← Finset.mul_sum, phiMinus_dot_phiMinus_fin3 iso hori u, hsP_sq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hP_pos.ne')
  have h22 : ∑ i : Fin 3, star (U i 2) * U i 2 = 1 := by
    simp_rw [hcol2]; exact phiZero_dot_phiZero_fin3 iso hori u
  have h01 : ∑ i : Fin 3, star (U i 0) * U i 1 = 0 := by
    simp_rw [hcol0, hcol1, star_mul', hstarsP]
    have hfactor : ∀ i : Fin 3,
        (Real.sqrt P : ℂ)⁻¹ * star (phiPlus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
        ((Real.sqrt P : ℂ)⁻¹ * phiMinus (hsd := hsd) iso 0 u
          (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) =
        ((Real.sqrt P : ℂ)⁻¹ * (Real.sqrt P : ℂ)⁻¹) *
          (star (phiPlus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) *
          phiMinus (hsd := hsd) iso 0 u
            (faceSpokeDart Φ 0 (faceDualDart Φ htri ho hsd u i))) := fun _ ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, phiPlus_dot_phiMinus_fin3 iso hori u, mul_zero]
  have h02 : ∑ i : Fin 3, star (U i 0) * U i 2 = 0 := by
    simp_rw [hcol0, hcol2, star_mul', hstarsP, mul_assoc, ← Finset.mul_sum,
      phiPlus_dot_phiZero_fin3 iso u, mul_zero]
  have h12 : ∑ i : Fin 3, star (U i 1) * U i 2 = 0 := by
    simp_rw [hcol1, hcol2, star_mul', hstarsP, mul_assoc, ← Finset.mul_sum,
      phiMinus_dot_phiZero_fin3 iso u, mul_zero]
  have hsym : ∀ a b : Fin 3, (∑ i : Fin 3, star (U i a) * U i b) = 0 →
      (∑ i : Fin 3, star (U i b) * U i a) = 0 := fun a b h ↦ by
    have hs := congrArg star h
    rw [star_sum, star_zero] at hs
    simpa only [star_mul', star_star, mul_comm] using hs
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b
  · simpa using h00
  · simpa using h01
  · simpa using h02
  · simpa using hsym 0 1 h01
  · simpa using h11
  · simpa using h12
  · simpa using hsym 0 2 h02
  · simpa using hsym 1 2 h12
  · simpa using h22

/-- Spinor coordinates `ξ_u = (ξ_u^+, ξ_u^-) ∈ ℂ²` of `φ` at face `u`. -/
noncomputable def faceSpinorCoord (iso : FaceIsometryData Φ htri ho x n) (k : ℕ)
    (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) : Fin 2 → ℂ
  | 0 => (∑ i : Fin 3,
      star (phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
        φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) /
      (facePerimeter (hsd := hsd) iso u : ℂ)
  | 1 => (∑ i : Fin 3,
      star (phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
        φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) /
      (facePerimeter (hsd := hsd) iso u : ℂ)

/-- Unfolding lemma for `faceSpinorCoord` at index `0`. -/
@[simp, grind =]
theorem faceSpinorCoord_zero (iso : FaceIsometryData Φ htri ho x n) (k : ℕ)
    (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) :
    faceSpinorCoord (hsd := hsd) iso k φ u 0 =
      (∑ i : Fin 3,
        star (phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) /
        (facePerimeter (hsd := hsd) iso u : ℂ) := by rfl

/-- Unfolding lemma for `faceSpinorCoord` at index `1`. -/
@[simp, grind =]
theorem faceSpinorCoord_one (iso : FaceIsometryData Φ htri ho x n) (k : ℕ)
    (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) :
    faceSpinorCoord (hsd := hsd) iso k φ u 1 =
      (∑ i : Fin 3,
        star (phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) /
        (facePerimeter (hsd := hsd) iso u : ℂ) := by rfl

/-- Coefficient `⟨φ^{u,0}, φ⟩` along the zero-eigenvalue direction at face `u`. -/
noncomputable def phiZeroCoeff (iso : FaceIsometryData Φ htri ho x n) (k : ℕ)
    (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) : ℂ :=
  ∑ i : Fin 3,
    star (phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
      φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))

/-- Unfolding lemma for `phiZeroCoeff`. -/
theorem phiZeroCoeff_def (iso : FaceIsometryData Φ htri ho x n) (k : ℕ)
    (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) :
    phiZeroCoeff (hsd := hsd) iso k φ u =
      ∑ i : Fin 3,
        star (phiZero (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) *
          φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) := by rfl

/-- Face-spoke decomposition whenever `phiZeroCoeff = 0`. -/
theorem face_spoke_decomp_of_phiZeroCoeff_eq_zero
    (iso : FaceIsometryData Φ htri ho x n) (hori : IsOrientedImmersion Φ htri ho x n)
    (φ : (dualSubGraph Φ k).Dart → ℂ) {u : Φ.Face}
    (h0 : phiZeroCoeff (hsd := hsd) iso k φ u = 0) (i : Fin 3) :
    φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) =
      (iso.edgeRho hsd (faceDualDart Φ htri ho hsd u i) : ℂ) *
        (faceSpinorCoord (hsd := hsd) iso k φ u 0 +
          faceSpinorCoord (hsd := hsd) iso k φ u 1 *
            Complex.exp (-Complex.I *
              (iso.betaAngle hsd (faceDualDart Φ htri ho hsd u i) : ℂ))) := by
  set U := faceUnitaryMatrix (hsd := hsd) iso u
  set P := facePerimeter (hsd := hsd) iso u
  set sP := Real.sqrt P
  have hP_pos : 0 < P := facePerimeter_pos iso hori u
  have hsP_ne : (sP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP_pos).ne'
  have hsP_sq : (sP : ℂ) * (sP : ℂ) = (P : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP_pos.le]
  set w : Fin 3 → ℂ := fun j ↦ φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j))
  set c : Fin 3 → ℂ := Uᴴ *ᵥ w
  have hU_right : U * Uᴴ = 1 :=
    mul_eq_one_comm.mp (faceUnitaryMatrix_conjTranspose_mul iso hori u)
  have hw_eq : (U *ᵥ c) i = w i := congrFun (by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]) i
  have hstarsP : star (sP : ℂ)⁻¹ = (sP : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hc0 : c 0 = (sP : ℂ) * faceSpinorCoord (hsd := hsd) iso k φ u 0 := by
    rw [faceSpinorCoord_zero]
    have hsum : c 0 = (sP : ℂ)⁻¹ * ∑ j : Fin 3,
        star (phiPlus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j))) *
          φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) := by
      simp only [c, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, faceUnitaryMatrix, w,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [phiPlus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u j),
        Complex.ofReal_div, div_eq_mul_inv, star_mul', hstarsP, Complex.star_def,
        Complex.conj_ofReal]
      dsimp only [sP, P]; ring
    rw [hsum, ← hsP_sq]; field_simp [hsP_ne]
  have hc1 : c 1 = (sP : ℂ) * faceSpinorCoord (hsd := hsd) iso k φ u 1 := by
    rw [faceSpinorCoord_one]
    have hsum : c 1 = (sP : ℂ)⁻¹ * ∑ j : Fin 3,
        star (phiMinus (hsd := hsd) iso k u (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j))) *
          φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) := by
      simp only [c, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, faceUnitaryMatrix, w,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [phiMinus_apply_spoke (hsd := hsd) iso k u _ (faceDualDart_fst u j),
        Complex.ofReal_div, div_eq_mul_inv, star_mul', star_mul', star_mul', hstarsP,
        Complex.star_def, Complex.conj_ofReal]
      dsimp only [sP, P]; ring
    rw [hsum, ← hsP_sq]; field_simp [hsP_ne]
  have hc2 : c 2 = 0 := by
    rw [← h0, phiZeroCoeff_def]
    simp only [c, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, faceUnitaryMatrix, w,
      phiZero_apply_spoke (hsd := hsd) iso k u, phiZeroCoord]
  change w i = _
  rw [← hw_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hc1, hc2, mul_zero, add_zero]
  simp only [U, faceUnitaryMatrix, Complex.ofReal_div]
  change ((iso.edgeRho hsd (faceDualDart Φ htri ho hsd u i) : ℂ) / (sP : ℂ)) *
      ((sP : ℂ) * faceSpinorCoord (hsd := hsd) iso k φ u 0) +
    ((iso.edgeRho hsd (faceDualDart Φ htri ho hsd u i) : ℂ) / (sP : ℂ)) *
      Complex.exp (-Complex.I * (iso.betaAngle hsd (faceDualDart Φ htri ho hsd u i) : ℂ)) *
      ((sP : ℂ) * faceSpinorCoord (hsd := hsd) iso k φ u 1) = _
  field_simp [hsP_ne]

private theorem turningAngle_faceSpokeDart_rotate_rev
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    turningAngle decomp.vertexPos
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)).symm
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i)))) =
      -oppositeFaceAngle Φ htri ho hsd x
        (faceDualDart Φ htri ho hsd u (finRotate 3 i)) := by
  set e := faceDualDart Φ htri ho hsd u
  set i₁ := finRotate 3 i
  set i₂ := finRotate 3 i₁
  have hrot : finRotate 3 i₂ = i := finRotate3_cube i
  have hmid : (faceSpokeDart Φ k (e i₂)).symm.snd = (faceSpokeDart Φ k (e i)).fst := by
    change (faceSpokeDart Φ k (e i₂)).fst = _
    rw [faceSpokeDart_fst, faceSpokeDart_fst, faceDualDart_fst, faceDualDart_fst]
  have hnb : (faceSpokeDart Φ k (e i₂)).symm.fst ≠ (faceSpokeDart Φ k (e i)).snd := by
    intro h
    change (faceSpokeDart Φ k (e i₂)).snd = _ at h
    rw [faceSpokeDart_snd, faceSpokeDart_snd] at h
    have he : e i₂ = e i := congrArg Prod.fst (Sum.inr.inj h)
    exact finRotate3_sq_ne_self i (faceDualDart_injective Φ htri ho hsd u he)
  have hswap := turningAngle_symm_swap_of_lt_pi decomp.isStraightLinePlanar_vertexPos hmid hnb
  simp only [Dart.symm_symm] at hswap
  have hfwd := turningAngle_faceSpokeDart_rotate (hsd := hsd) decomp hori u i₂
  rw [show finRotate 3 i₂ = i from hrot] at hfwd
  rw [hswap, hfwd]

end FaceBasis

/-! ### 2. Lemma 2.2 (`lem:spectral`): Eigenvalues of `\tilde{\Lambda}` on face blocks -/

section SpectralLemma

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

private theorem subdividedLambdaTilde_faceSpokeDart_self
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (u : Φ.Face) (i : Fin 3) :
    subdividedLambdaTilde decomp
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = 0 := by
  rw [subdividedLambdaTilde_apply]; simp

private theorem subdividedLambdaTilde_faceSpokeDart_rotate
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    subdividedLambdaTilde decomp
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u (finRotate 3 i))) =
      ((Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u i) / 2)) *
        Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u (finRotate 3 i)) / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i))) / 2 : ℝ) : ℂ)) := by
  set e := faceDualDart Φ htri ho hsd u
  set i₁ := finRotate 3 i
  have hfst : (faceSpokeDart Φ k (e i)).fst = (faceSpokeDart Φ k (e i₁)).fst := by
    rw [faceSpokeDart_fst, faceSpokeDart_fst, faceDualDart_fst, faceDualDart_fst]
  have hne : faceSpokeDart Φ k (e i) ≠ faceSpokeDart Φ k (e i₁) := fun h ↦
    finRotate3_ne_self i (faceDualDart_injective Φ htri ho hsd u (faceSpokeDart_injective h)).symm
  rw [subdividedLambdaTilde_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hfst, hne⟩).elim,
    turningAngle_faceSpokeDart_rotate (hsd := hsd) decomp hori u i]
  have hw0 : dualSubGraphDirWeight Φ htri ho hsd x n k (faceSpokeDart Φ k (e i)) =
      (Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x (e i) / 2)) : ℂ) := by
    rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]
    exact dualSubGraphDirWeight_inl_inr Φ htri ho hsd x n k (e i).fst (e i) 0 _
  have hw1 : dualSubGraphDirWeight Φ htri ho hsd x n k (faceSpokeDart Φ k (e i₁)) =
      (Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x (e i₁) / 2)) : ℂ) := by
    rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]
    exact dualSubGraphDirWeight_inl_inr Φ htri ho hsd x n k (e i₁).fst (e i₁) 0 _
  rw [hw0, hw1, Complex.ofReal_mul]; congr 2; push_cast; ring

private theorem subdividedLambdaTilde_faceSpokeDart_rotate_rev
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) (i : Fin 3) :
    subdividedLambdaTilde decomp
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i)))) =
      ((Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u i) / 2)) *
        Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u (finRotate 3 (finRotate 3 i))) / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I *
        ((oppositeFaceAngle Φ htri ho hsd x
          (faceDualDart Φ htri ho hsd u (finRotate 3 i)) / 2 : ℝ) : ℂ)) := by
  set e := faceDualDart Φ htri ho hsd u
  set i₂ := finRotate 3 (finRotate 3 i)
  have hfst : (faceSpokeDart Φ k (e i)).fst = (faceSpokeDart Φ k (e i₂)).fst := by
    rw [faceSpokeDart_fst, faceSpokeDart_fst, faceDualDart_fst, faceDualDart_fst]
  have hne : faceSpokeDart Φ k (e i) ≠ faceSpokeDart Φ k (e i₂) := fun h ↦
    finRotate3_sq_ne_self i
      (faceDualDart_injective Φ htri ho hsd u (faceSpokeDart_injective h)).symm
  rw [subdividedLambdaTilde_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hfst, hne⟩).elim,
    turningAngle_faceSpokeDart_rotate_rev (hsd := hsd) decomp hori u i]
  have hw0 : dualSubGraphDirWeight Φ htri ho hsd x n k (faceSpokeDart Φ k (e i)) =
      (Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x (e i) / 2)) : ℂ) := by
    rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]
    exact dualSubGraphDirWeight_inl_inr Φ htri ho hsd x n k (e i).fst (e i) 0 _
  have hw2 : dualSubGraphDirWeight Φ htri ho hsd x n k (faceSpokeDart Φ k (e i₂)) =
      (Real.sqrt (Real.tan (oppositeFaceAngle Φ htri ho hsd x (e i₂) / 2)) : ℂ) := by
    rw [faceSpokeDart_def, SubdividedPlanarDecomposition.armDart_zero]
    exact dualSubGraphDirWeight_inl_inr Φ htri ho hsd x n k (e i₂).fst (e i₂) 0 _
  rw [hw0, hw2, Complex.ofReal_mul]; congr 2; push_cast; ring

private theorem sum_fin3_rotated {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (i : Fin 3) :
    ∑ j : Fin 3, f j = f i + f (finRotate 3 i) + f (finRotate 3 (finRotate 3 i)) := by
  fin_cases i
  · rw [Fin.sum_univ_three]; rfl
  · rw [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; abel
  · rw [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; abel

/-- Lemma 2.2 (`lem:spectral`), part 1: `\tilde{\Lambda} \varphi^{u,+} = \varphi^{u,+}`. -/
theorem subdividedLambdaTilde_mulVec_phiPlus
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    subdividedLambdaTilde decomp *ᵥ phiPlus (hsd := hsd) decomp.toFaceIsometry k u =
      phiPlus (hsd := hsd) decomp.toFaceIsometry k u := by
  ext d
  by_cases hfst : d.fst = Sum.inl u
  · obtain ⟨i, rfl⟩ :=
      exists_faceSpokeDart_of_fst_eq_inl (htri := htri) (ho := ho) (hsd := hsd) hfst
    set e := faceDualDart Φ htri ho hsd u
    set φ := fun m : Fin 3 ↦ oppositeFaceAngle Φ htri ho hsd x (e m)
    set i₁ := finRotate 3 i
    set i₂ := finRotate 3 i₁
    rw [Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d' hd' ↦ by
        rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd', mul_zero]),
      sum_fin3_rotated _ i, subdividedLambdaTilde_faceSpokeDart_self, zero_mul, zero_add,
      subdividedLambdaTilde_faceSpokeDart_rotate decomp hori u i,
      subdividedLambdaTilde_faceSpokeDart_rotate_rev decomp hori u i,
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₁),
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₂),
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)]
    obtain ⟨K, hK_pos, hsin⟩ := face_law_of_sines (hsd := hsd) decomp.toFaceIsometry hori u
    have hsin_pos : ∀ m : Fin 3, 0 < Real.sin (φ m / 2) := fun m ↦ by
      have hm := hori.oppositeFaceAngle_mem_Ioo hsd (e m)
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos_pos : ∀ m : Fin 3, 0 < Real.cos (φ m / 2) := fun m ↦ by
      have hm := hori.oppositeFaceAngle_mem_Ioo hsd (e m)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_half : ∀ m : Fin 3,
        Real.sin (φ m) = 2 * Real.sin (φ m / 2) * Real.cos (φ m / 2) := fun m ↦ by
      rw [← Real.sin_two_mul, show 2 * (φ m / 2) = φ m by ring]
    have hprod_sin : ∀ m : Fin 3,
        Real.sqrt (Real.tan (φ m / 2)) * decomp.toFaceIsometry.edgeRho hsd (e m) =
          Real.sqrt (2 * K) * Real.sin (φ m / 2) := fun m ↦ by
      have hsinm : decomp.toFaceIsometry.edgeRhoSq hsd (e m) = K * Real.sin (φ m) := hsin m
      rw [FaceIsometryData.edgeRho_def, hsinm, hsin_half m, Real.tan_eq_sin_div_cos,
        ← Real.sqrt_mul (div_nonneg (hsin_pos m).le (hcos_pos m).le)]
      have hsimp : Real.sin (φ m / 2) / Real.cos (φ m / 2) *
          (K * (2 * Real.sin (φ m / 2) * Real.cos (φ m / 2))) =
          (2 * K) * (Real.sin (φ m / 2) * Real.sin (φ m / 2)) := by
        field_simp [(hcos_pos m).ne']
      rw [hsimp, Real.sqrt_mul (by linarith), Real.sqrt_mul_self (hsin_pos m).le]
    have hsum : φ i + φ i₁ + φ i₂ = π := by
      have h := face_oppositeFaceAngle_sum_eq_pi (hsd := hsd) decomp.toFaceIsometry hori u
      rwa [sum_fin3_rotated _ i] at h
    have hbracket :
        (Real.sin (φ i₁ / 2) : ℂ) * Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) +
          (Real.sin (φ i₂ / 2) : ℂ) * Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) =
        (Real.cos (φ i / 2) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
          show -Complex.I * ((φ i₁ / 2 : ℝ) : ℂ) = (-(φ i₁ / 2) : ℝ) * Complex.I by
            push_cast; ring, Real.cos_neg]
        rw [mul_comm (Real.sin (φ i₂ / 2)), ← Real.sin_add,
          show φ i₁ / 2 + φ i₂ / 2 = π / 2 - φ i / 2 by linarith, Real.sin_pi_div_two_sub]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
          show -Complex.I * ((φ i₁ / 2 : ℝ) : ℂ) = (-(φ i₁ / 2) : ℝ) * Complex.I by
            push_cast; ring, Real.sin_neg]
        ring
    have hrhs_real : Real.sqrt (Real.tan (φ i / 2)) * (Real.sqrt (2 * K) * Real.cos (φ i / 2)) =
        decomp.toFaceIsometry.edgeRho hsd (e i) := by
      have hsini : decomp.toFaceIsometry.edgeRhoSq hsd (e i) = K * Real.sin (φ i) := hsin i
      have htan_nn : 0 ≤ Real.tan (φ i / 2) := by
        rw [Real.tan_eq_sin_div_cos]; exact div_nonneg (hsin_pos i).le (hcos_pos i).le
      have hsq : (Real.sqrt (Real.tan (φ i / 2)) * (Real.sqrt (2 * K) * Real.cos (φ i / 2))) ^ 2 =
          decomp.toFaceIsometry.edgeRhoSq hsd (e i) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt htan_nn, Real.sq_sqrt (by linarith),
          Real.tan_eq_sin_div_cos, hsini, hsin_half i]
        field_simp [(hcos_pos i).ne']
      rw [FaceIsometryData.edgeRho_def, ← hsq, Real.sqrt_sq
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hcos_pos i).le))]
    calc
      ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₁ / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
          (decomp.toFaceIsometry.edgeRho hsd (e i₁) : ℂ) +
        ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₂ / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
          (decomp.toFaceIsometry.edgeRho hsd (e i₂) : ℂ)
        = (Real.sqrt (Real.tan (φ i / 2)) : ℂ) *
            (((Real.sqrt (Real.tan (φ i₁ / 2)) *
                decomp.toFaceIsometry.edgeRho hsd (e i₁) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) +
            ((Real.sqrt (Real.tan (φ i₂ / 2)) *
                decomp.toFaceIsometry.edgeRho hsd (e i₂) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ))) := by push_cast; ring
      _ = (Real.sqrt (Real.tan (φ i / 2)) : ℂ) * (Real.sqrt (2 * K) : ℂ) *
            ((Real.sin (φ i₁ / 2) : ℂ) * Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) +
              (Real.sin (φ i₂ / 2) : ℂ) * Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ))) := by
            rw [hprod_sin i₁, hprod_sin i₂]; push_cast; ring
      _ = ((Real.sqrt (Real.tan (φ i / 2)) *
            (Real.sqrt (2 * K) * Real.cos (φ i / 2)) : ℝ) : ℂ) := by
            rw [hbracket]; push_cast; ring
      _ = (decomp.toFaceIsometry.edgeRho hsd (e i) : ℂ) := by rw [hrhs_real]
  · rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hfst,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun d' _ ↦ ?_
    by_cases h' : d'.fst = Sum.inl u
    · rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp (by rw [h']; exact hfst), zero_mul]
    · rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u h', mul_zero]

/-- Lemma 2.2 (`lem:spectral`), part 2: `\tilde{\Lambda} \varphi^{u,-} = -\varphi^{u,-}`. -/
theorem subdividedLambdaTilde_mulVec_phiMinus
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    subdividedLambdaTilde decomp *ᵥ phiMinus (hsd := hsd) decomp.toFaceIsometry k u =
      -phiMinus (hsd := hsd) decomp.toFaceIsometry k u := by
  ext d
  by_cases hfst : d.fst = Sum.inl u
  · obtain ⟨i, rfl⟩ :=
      exists_faceSpokeDart_of_fst_eq_inl (htri := htri) (ho := ho) (hsd := hsd) hfst
    set e := faceDualDart Φ htri ho hsd u
    set β := fun m : Fin 3 ↦ decomp.toFaceIsometry.betaAngle hsd (e m)
    set φ := fun m : Fin 3 ↦ oppositeFaceAngle Φ htri ho hsd x (e m)
    set i₁ := finRotate 3 i
    set i₂ := finRotate 3 i₁
    have hplus := congrFun (subdividedLambdaTilde_mulVec_phiPlus decomp hori u)
      (faceSpokeDart Φ k (e i))
    rw [Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d' hd' ↦ by
        rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd', mul_zero]),
      sum_fin3_rotated _ i, subdividedLambdaTilde_faceSpokeDart_self, zero_mul, zero_add,
      subdividedLambdaTilde_faceSpokeDart_rotate decomp hori u i,
      subdividedLambdaTilde_faceSpokeDart_rotate_rev decomp hori u i,
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₁),
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₂),
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)]
      at hplus
    have hplus_conj := congrArg star hplus
    simp only [star_add, star_mul', star_exp_I_mul, star_exp_neg_I_mul, Complex.star_def,
      Complex.conj_ofReal] at hplus_conj
    have hrat1 : Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (β i₁ : ℂ)) =
        -Complex.exp (-Complex.I * (β i : ℂ)) *
          Complex.exp (-Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) := by
      have hbr := face_exp_beta_ratio (hsd := hsd) decomp.toFaceIsometry hori u i
      have hinv : Complex.exp (-Complex.I * (β i₁ : ℂ)) =
          -Complex.exp (-Complex.I * (β i : ℂ)) * Complex.exp (-Complex.I * (φ i₂ : ℂ)) := by
        have hmul : Complex.exp (Complex.I * ((β i₁ - β i : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (β i₁ : ℂ)) = Complex.exp (-Complex.I * (β i : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h1 : -Complex.exp (Complex.I * (φ i₂ : ℂ)) *
            Complex.exp (-Complex.I * (β i₁ : ℂ)) = Complex.exp (-Complex.I * (β i : ℂ)) := by
          rw [← hbr, neg_neg, hmul]
        calc Complex.exp (-Complex.I * (β i₁ : ℂ))
            = -Complex.exp (-Complex.I * (φ i₂ : ℂ)) *
                (-Complex.exp (Complex.I * (φ i₂ : ℂ)) *
                  Complex.exp (-Complex.I * (β i₁ : ℂ))) := by
                have h0 := exp_I_mul_mul_exp_neg_I_mul (φ i₂)
                linear_combination -Complex.exp (-Complex.I * (β i₁ : ℂ)) * h0
          _ = -Complex.exp (-Complex.I * (β i : ℂ)) *
                Complex.exp (-Complex.I * (φ i₂ : ℂ)) := by rw [h1]; ring
      rw [hinv]
      have hsplit : Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (φ i₂ : ℂ)) =
          Complex.exp (-Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -Complex.exp (-Complex.I * (β i : ℂ)) * hsplit
    have hrat2 : Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (β i₂ : ℂ)) =
        -Complex.exp (-Complex.I * (β i : ℂ)) *
          Complex.exp (Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) := by
      have hbr := face_exp_beta_ratio (hsd := hsd) decomp.toFaceIsometry hori u i₂
      have hrot : finRotate 3 i₂ = i := finRotate3_cube i
      rw [hrot] at hbr
      have hinv : Complex.exp (-Complex.I * (β i₂ : ℂ)) =
          -Complex.exp (-Complex.I * (β i : ℂ)) * Complex.exp (Complex.I * (φ i₁ : ℂ)) := by
        have hmul : Complex.exp (Complex.I * ((β i - β i₂ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (β i : ℂ)) = Complex.exp (-Complex.I * (β i₂ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hmul]; linear_combination -Complex.exp (-Complex.I * (β i : ℂ)) * hbr
      rw [hinv]
      have hsplit : Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ i₁ : ℂ)) =
          Complex.exp (Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -Complex.exp (-Complex.I * (β i : ℂ)) * hsplit
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d' hd' ↦ by
        rw [phiMinus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd', mul_zero]),
      sum_fin3_rotated _ i, subdividedLambdaTilde_faceSpokeDart_self, zero_mul, zero_add,
      subdividedLambdaTilde_faceSpokeDart_rotate decomp hori u i,
      subdividedLambdaTilde_faceSpokeDart_rotate_rev decomp hori u i,
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₁),
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i₂),
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)]
    calc
      ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₁ / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
          ((decomp.toFaceIsometry.edgeRho hsd (e i₁) : ℂ) *
            Complex.exp (-Complex.I * (β i₁ : ℂ))) +
        ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₂ / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
          ((decomp.toFaceIsometry.edgeRho hsd (e i₂) : ℂ) *
            Complex.exp (-Complex.I * (β i₂ : ℂ)))
        = ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₁ / 2)) : ℝ) : ℂ) *
            (decomp.toFaceIsometry.edgeRho hsd (e i₁) : ℂ) *
            (Complex.exp (Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (β i₁ : ℂ))) +
          ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₂ / 2)) : ℝ) : ℂ) *
            (decomp.toFaceIsometry.edgeRho hsd (e i₂) : ℂ) *
            (Complex.exp (-Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (β i₂ : ℂ))) := by ring
      _ = -Complex.exp (-Complex.I * (β i : ℂ)) *
            (((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₁ / 2)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((φ i₂ / 2 : ℝ) : ℂ)) *
                (decomp.toFaceIsometry.edgeRho hsd (e i₁) : ℂ) +
            ((Real.sqrt (Real.tan (φ i / 2)) * Real.sqrt (Real.tan (φ i₂ / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((φ i₁ / 2 : ℝ) : ℂ)) *
                (decomp.toFaceIsometry.edgeRho hsd (e i₂) : ℂ)) := by
            rw [hrat1, hrat2]; ring
      _ = -((decomp.toFaceIsometry.edgeRho hsd (e i) : ℂ) *
            Complex.exp (-Complex.I * (β i : ℂ))) := by
            rw [hplus_conj]; ring
  · rw [Pi.neg_apply, phiMinus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hfst,
      neg_zero, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun d' _ ↦ ?_
    by_cases h' : d'.fst = Sum.inl u
    · rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp (by rw [h']; exact hfst), zero_mul]
    · rw [phiMinus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u h', mul_zero]

/-! ### 3. Unitary Diagonalization of `3 × 3` Face Blocks and Parseval Rigidity -/

private noncomputable def faceBlockMatrix
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (u : Φ.Face) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j ↦ subdividedLambdaTilde decomp
    (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
    (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j))

private theorem faceBlockMatrix_conjTranspose
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    (faceBlockMatrix decomp u)ᴴ = faceBlockMatrix decomp u := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  dsimp only [faceBlockMatrix]
  by_cases hij : j = i
  · subst hij
    rw [subdividedLambdaTilde_faceSpokeDart_self, star_zero]
  · by_cases h1 : j = finRotate 3 i
    · subst h1
      have hrev := subdividedLambdaTilde_faceSpokeDart_rotate_rev decomp hori u (finRotate 3 i)
      rw [finRotate3_cube i] at hrev
      rw [hrev, subdividedLambdaTilde_faceSpokeDart_rotate decomp hori u i,
        star_mul', star_exp_neg_I_mul, Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_mul]; ring
    · have h2 : j = finRotate 3 (finRotate 3 i) := by
        fin_cases i <;> fin_cases j <;> simp_all
      subst h2
      have hfwd := subdividedLambdaTilde_faceSpokeDart_rotate decomp hori u
        (finRotate 3 (finRotate 3 i))
      rw [finRotate3_cube i] at hfwd
      rw [hfwd, subdividedLambdaTilde_faceSpokeDart_rotate_rev decomp hori u i,
        star_mul', star_exp_I_mul, Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.ofReal_mul]; ring

private theorem faceBlockMatrix_trace
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (u : Φ.Face) :
    Matrix.trace (faceBlockMatrix decomp u) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ subdividedLambdaTilde_faceSpokeDart_self decomp u i

private theorem faceBlockMatrix_diag
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    (faceUnitaryMatrix (hsd := hsd) decomp.toFaceIsometry u)ᴴ * faceBlockMatrix decomp u *
      faceUnitaryMatrix (hsd := hsd) decomp.toFaceIsometry u =
      Matrix.diagonal ![1, -1, 0] := by
  set U := faceUnitaryMatrix (hsd := hsd) decomp.toFaceIsometry u
  set M := faceBlockMatrix decomp u
  set D := Uᴴ * M * U
  have hU_left : Uᴴ * U = 1 := faceUnitaryMatrix_conjTranspose_mul decomp.toFaceIsometry hori u
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  have hM_herm : Mᴴ = M := faceBlockMatrix_conjTranspose decomp hori u
  have hD_herm : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM_herm,
      Matrix.mul_assoc]
  have hMU0 : ∀ i : Fin 3, (M * U) i 0 = U i 0 := fun i ↦ by
    have hp := congrFun (subdividedLambdaTilde_mulVec_phiPlus decomp hori u)
      (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
    rw [Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d hd ↦ by
        rw [phiPlus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd, mul_zero]),
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)] at hp
    have hmul : (M * U) i 0 =
        (Real.sqrt (facePerimeter (hsd := hsd) decomp.toFaceIsometry u) : ℂ)⁻¹ *
        ∑ j : Fin 3, subdividedLambdaTilde decomp
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) *
          phiPlus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, faceBlockMatrix, U, faceUnitaryMatrix,
        phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u j),
        Complex.ofReal_div]
      ring
    rw [hmul, hp]; simp only [U, faceUnitaryMatrix, Complex.ofReal_div]; ring
  have hMU1 : ∀ i : Fin 3, (M * U) i 1 = -U i 1 := fun i ↦ by
    have hm := congrFun (subdividedLambdaTilde_mulVec_phiMinus decomp hori u)
      (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d hd ↦ by
        rw [phiMinus_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd, mul_zero]),
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)] at hm
    have hmul : (M * U) i 1 =
        (Real.sqrt (facePerimeter (hsd := hsd) decomp.toFaceIsometry u) : ℂ)⁻¹ *
        ∑ j : Fin 3, subdividedLambdaTilde decomp
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) *
          phiMinus (hsd := hsd) decomp.toFaceIsometry k u
            (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u j)) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, faceBlockMatrix, U, faceUnitaryMatrix,
        phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u j),
        Complex.ofReal_div]
      ring
    rw [hmul, hm]; simp only [U, faceUnitaryMatrix, Complex.ofReal_div]; ring
  have hD0 : ∀ j : Fin 3, D j 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ) j 0 := fun j ↦ by
    have h := congrFun (congrFun hU_left j) 0
    rw [Matrix.mul_apply] at h
    calc D j 0 = (Uᴴ * (M * U)) j 0 := by dsimp only [D]; rw [Matrix.mul_assoc]
      _ = ∑ i : Fin 3, Uᴴ j i * (M * U) i 0 := Matrix.mul_apply
      _ = ∑ i : Fin 3, Uᴴ j i * U i 0 := Finset.sum_congr rfl fun i _ ↦ by rw [hMU0 i]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℂ) j 0 := h
  have hD1 : ∀ j : Fin 3, D j 1 = -(1 : Matrix (Fin 3) (Fin 3) ℂ) j 1 := fun j ↦ by
    have h := congrFun (congrFun hU_left j) 1
    rw [Matrix.mul_apply] at h
    calc D j 1 = (Uᴴ * (M * U)) j 1 := by dsimp only [D]; rw [Matrix.mul_assoc]
      _ = ∑ i : Fin 3, Uᴴ j i * (M * U) i 1 := Matrix.mul_apply
      _ = -(∑ i : Fin 3, Uᴴ j i * U i 1) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hMU1 i, mul_neg]
      _ = -(1 : Matrix (Fin 3) (Fin 3) ℂ) j 1 := by rw [h]
  have hD02 : D 0 2 = 0 := by
    have h := congrFun (congrFun hD_herm 0) 2
    rw [Matrix.conjTranspose_apply, hD0 2] at h; simpa using h.symm
  have hD12 : D 1 2 = 0 := by
    have h := congrFun (congrFun hD_herm 1) 2
    rw [Matrix.conjTranspose_apply, hD1 2] at h; simpa using h.symm
  have htr : Matrix.trace D = 0 := by
    calc Matrix.trace D = Matrix.trace (Uᴴ * M * U) := rfl
      _ = Matrix.trace (U * Uᴴ * M) := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace M := by rw [hU_right, Matrix.one_mul]
      _ = 0 := faceBlockMatrix_trace decomp u
  have hD22 : D 2 2 = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at htr
    have h00 : D 0 0 = 1 := by simpa using hD0 0
    have h11 : D 1 1 = -1 := by simpa using hD1 1
    linear_combination htr - h00 - h11
  ext a b
  fin_cases a <;> fin_cases b
  · simpa using hD0 0
  · simpa using hD1 0
  · simpa using hD02
  · simpa using hD0 1
  · simpa using hD1 1
  · simpa using hD12
  · simpa using hD0 2
  · simpa using hD1 2
  · simpa using hD22

/-- Lemma 2.2 (`lem:spectral`), part 3: `\tilde{\Lambda} \varphi^{u,0} = 0`. -/
theorem subdividedLambdaTilde_mulVec_phiZero
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (u : Φ.Face) :
    subdividedLambdaTilde decomp *ᵥ phiZero (hsd := hsd) decomp.toFaceIsometry k u = 0 := by
  set U := faceUnitaryMatrix (hsd := hsd) decomp.toFaceIsometry u
  set M := faceBlockMatrix decomp u
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp
    (faceUnitaryMatrix_conjTranspose_mul decomp.toFaceIsometry hori u)
  have hMU : M * U = U * Matrix.diagonal ![1, -1, 0] := by
    calc M * U = (U * Uᴴ) * (M * U) := by rw [hU_right, Matrix.one_mul]
      _ = U * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ![1, -1, 0] := by rw [faceBlockMatrix_diag decomp hori u]
  ext d
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  by_cases hfst : d.fst = Sum.inl u
  · obtain ⟨i, rfl⟩ :=
      exists_faceSpokeDart_of_fst_eq_inl (htri := htri) (ho := ho) (hsd := hsd) hfst
    rw [sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d' hd' ↦ by
      rw [phiZero_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u hd', mul_zero])]
    have hcol2 := congrFun (congrFun hMU i) 2
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hcol2
    simpa only [M, faceBlockMatrix, U, faceUnitaryMatrix, phiZero_apply_spoke (hsd := hsd)
      decomp.toFaceIsometry k u, phiZeroCoord, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero] using hcol2
  · refine Finset.sum_eq_zero fun d' _ ↦ ?_
    by_cases h' : d'.fst = Sum.inl u
    · rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp (by rw [h']; exact hfst), zero_mul]
    · rw [phiZero_apply_of_fst_ne (hsd := hsd) decomp.toFaceIsometry k u h', mul_zero]

private theorem sum_norm_sq_eq_re_dot (v : Fin 3 → ℂ) :
    ((∑ i : Fin 3, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin 3, star (v i) * v i := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem sum_norm_sq_unitary_mulVec {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : Uᴴ * U = 1) (c : Fin 3 → ℂ) :
    ∑ i : Fin 3, ‖(U *ᵥ c) i‖ ^ 2 = ∑ i : Fin 3, ‖c i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot]
  have h1 : (∑ i : Fin 3, star ((U *ᵥ c) i) * (U *ᵥ c) i) =
      star c ⬝ᵥ ((Uᴴ * U) *ᵥ c) := by
    have hvec : star (U *ᵥ c) = star c ᵥ* Uᴴ := by
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', mul_comm]
    change star (U *ᵥ c) ⬝ᵥ (U *ᵥ c) = star c ⬝ᵥ ((Uᴴ * U) *ᵥ c)
    rw [hvec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
  rw [h1, hU, Matrix.one_mulVec]
  rfl

/-- Exact face-block Parseval identity:
`∑_{i : Fin 3} ‖(\tilde{\Lambda} φ)_{s_i}‖² = ∑_{i : Fin 3} ‖φ_{s_i}‖² - ‖⟨φ^{u,0}, φ⟩‖²`. -/
theorem sum_norm_sq_subdividedLambdaTilde_face
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (φ : (dualSubGraph Φ k).Dart → ℂ) (u : Φ.Face) :
    ∑ i : Fin 3, ‖(subdividedLambdaTilde decomp *ᵥ φ)
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))‖ ^ 2 =
      (∑ i : Fin 3, ‖φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))‖ ^ 2) -
        ‖phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ u‖ ^ 2 := by
  set U := faceUnitaryMatrix (hsd := hsd) decomp.toFaceIsometry u
  set M := faceBlockMatrix decomp u
  set w : Fin 3 → ℂ := fun i ↦ φ (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))
  set c : Fin 3 → ℂ := Uᴴ *ᵥ w
  have hU_left : Uᴴ * U = 1 :=
    faceUnitaryMatrix_conjTranspose_mul decomp.toFaceIsometry hori u
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
  have hw_eq : U *ᵥ c = w := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hMU : M * U = U * Matrix.diagonal ![1, -1, 0] := by
    calc M * U = (U * Uᴴ) * (M * U) := by rw [hU_right, Matrix.one_mul]
      _ = U * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ![1, -1, 0] := by rw [faceBlockMatrix_diag decomp hori u]
  have hMw : ∀ i : Fin 3,
      (subdividedLambdaTilde decomp *ᵥ φ)
        (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i)) = (M *ᵥ w) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct,
      sum_dart_eq_sum_faceSpokeDart (htri := htri) (ho := ho) (hsd := hsd) u _ (fun d' hd' ↦ by
        rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp
          (by rw [faceSpokeDart_fst, faceDualDart_fst]; exact hd'.symm), zero_mul])]
    rfl
  have hMw_U : M *ᵥ w = U *ᵥ (Matrix.diagonal ![1, -1, 0] *ᵥ c) := by
    rw [← hw_eq, Matrix.mulVec_mulVec, hMU, ← Matrix.mulVec_mulVec]
  have hc2 : c 2 = phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ u := by
    rw [phiZeroCoeff_def]
    simp only [c, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, faceUnitaryMatrix, w,
      phiZero_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u, phiZeroCoord]
  have hnorm_w : ∑ i : Fin 3, ‖w i‖ ^ 2 = ∑ i : Fin 3, ‖c i‖ ^ 2 := by
    rw [← hw_eq]; exact sum_norm_sq_unitary_mulVec hU_left c
  have hnorm_Mw : ∑ i : Fin 3, ‖(M *ᵥ w) i‖ ^ 2 =
      ∑ i : Fin 3, ‖(Matrix.diagonal ![1, -1, 0] *ᵥ c) i‖ ^ 2 := by
    rw [hMw_U]; exact sum_norm_sq_unitary_mulVec hU_left _
  simp_rw [hMw]
  rw [hnorm_Mw, hnorm_w, ← hc2]
  simp only [Fin.sum_univ_three, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, neg_mul, norm_neg, zero_mul,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- Global `l²` deficit identity for `\tilde{\Lambda}` across all darts of `dualSubGraph Φ k`. -/
theorem sum_norm_sq_subdividedLambdaTilde
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) (φ : (dualSubGraph Φ k).Dart → ℂ) :
    ∑ d : (dualSubGraph Φ k).Dart, ‖(subdividedLambdaTilde decomp *ᵥ φ) d‖ ^ 2 =
      (∑ d : (dualSubGraph Φ k).Dart, ‖φ d‖ ^ 2) -
        ∑ u : Φ.Face, ‖phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ u‖ ^ 2 := by
  have hsplit : ∀ f : (dualSubGraph Φ k).Dart → ℝ,
      ∑ d : (dualSubGraph Φ k).Dart, f d =
        (∑ u : Φ.Face, ∑ i : Fin 3, f (faceSpokeDart Φ k (faceDualDart Φ htri ho hsd u i))) +
        ∑ e : Φ.dualGraph.Dart, ∑ j : Fin (2 * k + 2),
          f (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) := by
    intro f
    have h1 : ∑ d : (dualSubGraph Φ k).Dart, f d =
        (∑ e : Φ.dualGraph.Dart, f (faceSpokeDart Φ k e)) +
        ∑ e : Φ.dualGraph.Dart, ∑ j : Fin (2 * k + 2),
          f (SubdividedPlanarDecomposition.armDart (k := k) e j.succ) := by
      rw [← Fintype.sum_equiv (armDartEquiv Φ k) _ _ (fun p ↦ by rw [armDartEquiv_apply]),
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_succ, Finset.sum_add_distrib, ← faceSpokeDart_def]
    rw [h1]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Φ.dualGraph.Dart))
      (t := (Finset.univ : Finset Φ.Face)) (g := fun e : Φ.dualGraph.Dart ↦ e.fst)
      (f := fun e : Φ.dualGraph.Dart ↦ f (faceSpokeDart Φ k e)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hset : Finset.univ.filter (fun e : Φ.dualGraph.Dart ↦ e.fst = u) =
        Finset.univ.image (faceDualDart Φ htri ho hsd u) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        obtain ⟨i, hi⟩ := exists_faceDualDart_of_fst (htri := htri) (ho := ho) (hsd := hsd) hu
        exact ⟨i, hi⟩
      · rintro ⟨i, rfl⟩; exact faceDualDart_fst u i
    rw [hset, Finset.sum_image (fun a _ b _ h ↦ faceDualDart_injective Φ htri ho hsd u h)]
  rw [hsplit (fun d ↦ ‖(subdividedLambdaTilde decomp *ᵥ φ) d‖ ^ 2),
    hsplit (fun d ↦ ‖φ d‖ ^ 2),
    sum_norm_sq_subdividedLambdaTilde_inr decomp φ]
  simp_rw [sum_norm_sq_subdividedLambdaTilde_face decomp hori φ, Finset.sum_sub_distrib]
  ring

/-- Global kernel rigidity: every `φ ∈ ker(1 - Λ)` has zero projection onto `φ^{u,0}` at every
face `u`. -/
theorem coeff_phiZero_eq_zero_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {φ : (dualSubGraph Φ k).Dart → ℂ}
    (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0) (u : Φ.Face) :
    phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ u = 0 := by
  have hnorm_eq : ∑ d : (dualSubGraph Φ k).Dart, ‖(subdividedLambdaTilde decomp *ᵥ φ) d‖ ^ 2 =
      ∑ d : (dualSubGraph Φ k).Dart, ‖φ d‖ ^ 2 := by
    have hJ := subdividedLambdaTilde_mulVec_eq_subdividedFlipJ_of_mem_ker decomp hker
    rw [hJ]
    simp_rw [subdividedFlipJ_mulVec_apply]
    exact Fintype.sum_equiv (Equiv.ofBijective (fun d : (dualSubGraph Φ k).Dart ↦ d.symm)
      ⟨fun _ _ h ↦ by simpa using congrArg Dart.symm h,
        fun d ↦ ⟨d.symm, Dart.symm_symm d⟩⟩) _ _ fun _ ↦ rfl
  have hsum_zero :
      ∑ v : Φ.Face, ‖phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ v‖ ^ 2 = 0 := by
    linarith [sum_norm_sq_subdividedLambdaTilde decomp hori φ]
  have hu_zero : ‖phiZeroCoeff (hsd := hsd) decomp.toFaceIsometry k φ u‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _).mp hsum_zero u (Finset.mem_univ u)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_zero)

/-- Outgoing spoke formula for every `φ ∈ ker(1 - Λ)` and every dual dart `e`:
`φ(s_e) = ρ_e (ξ^+_{e.fst} + ξ^-_{e.fst} e^{-i β_e})`. -/
theorem face_spoke_eq_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {φ : (dualSubGraph Φ k).Dart → ℂ}
    (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0) (e : Φ.dualGraph.Dart) :
    φ (faceSpokeDart Φ k e) =
      (decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ e.fst 0 +
          faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ e.fst 1 *
            Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ))) := by
  obtain ⟨i, hi⟩ := exists_faceDualDart_of_fst (htri := htri) (ho := ho) (hsd := hsd)
    (u := e.fst) rfl
  have h0 := coeff_phiZero_eq_zero_of_mem_ker decomp hori hker e.fst
  have hdec := face_spoke_decomp_of_phiZeroCoeff_eq_zero decomp.toFaceIsometry hori φ h0 i
  rwa [hi] at hdec

/-- Incoming spoke formula for every `φ ∈ ker(1 - Λ)` and every dual dart `e`:
`φ(s_e.symm) = ρ_e (ξ^+_{e.fst} - ξ^-_{e.fst} e^{-i β_e})`. -/
theorem face_spoke_symm_eq_of_mem_ker
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    [Fintype Φ.Face] [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hori : IsOrientedImmersion Φ htri ho x n) {φ : (dualSubGraph Φ k).Dart → ℂ}
    (hker : (1 - subdividedLambda decomp) *ᵥ φ = 0) (e : Φ.dualGraph.Dart) :
    φ (faceSpokeDart Φ k e).symm =
      (decomp.toFaceIsometry.edgeRho hsd e : ℂ) *
        (faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ e.fst 0 -
          faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ e.fst 1 *
            Complex.exp (-Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ))) := by
  set u := e.fst
  set ξ := faceSpinorCoord (hsd := hsd) decomp.toFaceIsometry k φ u
  have hJ := congrFun (subdividedLambdaTilde_mulVec_eq_subdividedFlipJ_of_mem_ker decomp hker)
    (faceSpokeDart Φ k e)
  rw [subdividedFlipJ_mulVec_apply] at hJ
  rw [← hJ, Matrix.mulVec, dotProduct]
  let ψ : (dualSubGraph Φ k).Dart → ℂ :=
    ξ 0 • phiPlus (hsd := hsd) decomp.toFaceIsometry k u +
    ξ 1 • phiMinus (hsd := hsd) decomp.toFaceIsometry k u
  have hagree : ∀ d' : (dualSubGraph Φ k).Dart, d'.fst = Sum.inl u → φ d' = ψ d' := by
    intro d' hd'
    obtain ⟨i, rfl⟩ :=
      exists_faceSpokeDart_of_fst_eq_inl (htri := htri) (ho := ho) (hsd := hsd) hd'
    have hsp := face_spoke_eq_of_mem_ker decomp hori hker (faceDualDart Φ htri ho hsd u i)
    rw [faceDualDart_fst] at hsp
    rw [hsp]
    simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i),
      phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u _ (faceDualDart_fst u i)]
    ring
  have hsum_eq : ∑ d' : (dualSubGraph Φ k).Dart,
      subdividedLambdaTilde decomp (faceSpokeDart Φ k e) d' * φ d' =
      (subdividedLambdaTilde decomp *ᵥ ψ) (faceSpokeDart Φ k e) := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    by_cases h' : d'.fst = Sum.inl u
    · rw [hagree d' h']
    · rw [subdividedLambdaTilde_eq_zero_of_fst_ne decomp
        (by rw [faceSpokeDart_fst]; exact Ne.symm h'), zero_mul, zero_mul]
  rw [hsum_eq]
  have hact : subdividedLambdaTilde decomp *ᵥ ψ =
      ξ 0 • phiPlus (hsd := hsd) decomp.toFaceIsometry k u -
      ξ 1 • phiMinus (hsd := hsd) decomp.toFaceIsometry k u := by
    dsimp only [ψ]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      subdividedLambdaTilde_mulVec_phiPlus decomp hori u,
      subdividedLambdaTilde_mulVec_phiMinus decomp hori u, smul_neg, sub_eq_add_neg]
  rw [hact]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    phiPlus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e rfl,
    phiMinus_apply_spoke (hsd := hsd) decomp.toFaceIsometry k u e rfl]
  ring

end SpectralLemma

end Papers.arxiv_2409_19639
