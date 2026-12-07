module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Combinatorics.Derangements.RefinedEulerian
public import Papers.arxiv_2404_03500.BarycentricHVector
public import Papers.arxiv_2404_03500.BarycentricInjection
public import Papers.arxiv_2404_03500.InverseGenerating
public import Papers.arxiv_2404_03500.Subdivisions
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Genuine Geometric Barycentric Subdivision as a Face-Uniform Triangulation

Formalization under standard Lean axioms of genuine geometric barycentric subdivision as a
`FaceUniformTriangulation d` on `Fin d →₀ ℝ`, its `h`-vector transformation matrix
`hMatrix (barycentricFaceUniformTriangulation d) = Nat.refinedEulerianMatrix ℝ (d + 1)`, total
positivity of order `2`, column generating polynomials of its inverse matrix, and equivalence of
total nonnegativity across all dimensions with `Nat.MuWelkerBarycentricTPConjecture`, from
Sections 2 and 3 of Lili Mu and Volkmar Welker, *Total positivity and two inequalities by
Athanasiadis and Tzanaki* (`arXiv:2404.03500v2`).

## Main declarations

* Bridge between `barycentricHMatrix` and `Nat.refinedEulerianMatrix`:
  - `Papers.«arxiv-2404.03500».barycentricHMatrix_eq_refinedEulerianMatrix`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_barycentricHMatrix`
  - `Papers.«arxiv-2404.03500».isTotallyNonneg_barycentricHMatrix_of_le_three`
  - `Papers.«arxiv-2404.03500».sum_inv_refinedEulerianMatrix_mul_X_pow`
  - `Papers.«arxiv-2404.03500».sum_inv_refinedEulerianMatrix_mul_pow`
  - `Papers.«arxiv-2404.03500».muWelkerBarycentricTPConjecture_iff_barycentricHMatrix`
* Genuine geometric barycentric subdivision and `hMatrix` theorems:
  - `Papers.«arxiv-2404.03500».barycentricFaceCount`
  - `Papers.«arxiv-2404.03500».barycentricFaceUniformTriangulation`
  - `Papers.«arxiv-2404.03500».isFaceUniformSubdivisionOf_barycentricSubdivision`
  - `Papers.«arxiv-2404.03500».intHMatrix_barycentricFaceUniformTriangulation`
  - `Papers.«arxiv-2404.03500».hMatrix_barycentricFaceUniformTriangulation`
  - `Papers.«arxiv-2404.03500».hVec_barycentricSubdivision`
  - `Papers.«arxiv-2404.03500».isTotallyNonnegOfOrder_two_hMatrix_barycentric`
  - `Papers.«arxiv-2404.03500».isTotallyNonneg_hMatrix_barycentric_of_le_three`
  - `Papers.«arxiv-2404.03500».muWelkerBarycentricTPConjecture_iff_hMatrix_barycentric`
  - `Papers.«arxiv-2404.03500».sum_inv_hMatrix_barycentric_mul_X_pow`
  - `Papers.«arxiv-2404.03500».sum_inv_hMatrix_barycentric_mul_pow`
  - `Papers.«arxiv-2404.03500».inv_hMatrix_barycentric_apply_eq_coeff`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v2`):
  - Barycentric subdivision as a face-uniform triangulation (lines 245–257 & 346–354) ->
    `barycentricFaceCount`, `barycentricFaceUniformTriangulation`,
    `isFaceUniformSubdivisionOf_barycentricSubdivision`
  - Lemma 3.1 (`\label{baryh}`, lines 465–470) ->
    `barycentricHMatrix_eq_refinedEulerianMatrix`,
    `hMatrix_barycentricFaceUniformTriangulation`, `hVec_barycentricSubdivision`
  - Theorem 2.3 (`\label{tp}`, lines 351–354 & 968–976) ->
    `isTotallyNonnegOfOrder_two_barycentricHMatrix`,
    `isTotallyNonnegOfOrder_two_hMatrix_barycentric`
  - Conjecture 2.7 (lines 388–391) ->
    `muWelkerBarycentricTPConjecture_iff_barycentricHMatrix`,
    `muWelkerBarycentricTPConjecture_iff_hMatrix_barycentric`
  - Theorem 3.7 (`\label{thm:inverse}`, lines 981–988) ->
    `sum_inv_refinedEulerianMatrix_mul_X_pow`, `sum_inv_hMatrix_barycentric_mul_X_pow`,
    `sum_inv_hMatrix_barycentric_mul_pow`, `inv_hMatrix_barycentric_apply_eq_coeff`

-/

public section

open scoped BigOperators Matrix

universe u

namespace Papers.arxiv_2404_03500

/-! ### 1. Bridge between `barycentricHMatrix` and `Nat.refinedEulerianMatrix` -/

section BarycentricHMatrixBridge

private lemma barycentricHMatrix_eq_refinedEulerianMatrix_int (d : ℕ) :
    barycentricHMatrix ℤ d = Nat.refinedEulerianMatrix ℤ (d + 1) := by
  ext i j
  rw [barycentricHMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Nat.refinedEulerianMatrix_apply,
    refinedEulerianNumber_eq_sum_stirlingSecond i.isLt j.isLt]
  have hinner : ∀ s : Fin (d + 1),
      (brentiWelkerBMatrix ℤ d * brentiWelkerAInvMatrix ℤ d) s j =
        ∑ u ∈ Finset.Ico j.val (d + 1), (s.val.factorial * u.stirlingSecond s.val : ℤ) *
          ((d - j.val).choose (u - j.val) : ℤ) := fun s ↦ by
    trans ∑ u : Fin (d + 1), if j.val ≤ u.val then
        (s.val.factorial * u.val.stirlingSecond s.val : ℤ) *
          ((d - j.val).choose (u.val - j.val) : ℤ) else 0
    · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [brentiWelkerBMatrix_apply, brentiWelkerAInvMatrix_apply]
      by_cases hju : j ≤ u
      · have hju' : j.val ≤ u.val := hju; simp [hju, hju']
      · have hju' : ¬ j.val ≤ u.val := hju; simp [hju, hju']
    · rw [Fin.sum_univ_eq_sum_range (fun u : ℕ ↦ if j.val ≤ u then
          (s.val.factorial * u.stirlingSecond s.val : ℤ) * ((d - j.val).choose (u - j.val) : ℤ)
        else 0) (d + 1), ← Finset.sum_filter]
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.sum_congr rfl fun s _ ↦ by rw [hinner s]]
  let f : ℕ → ℤ := fun s ↦ ((-1 : ℤ) ^ (i.val - s) * ((d - s).choose (i.val - s) : ℤ)) *
    ∑ u ∈ Finset.Ico j.val (d + 1),
      (s.factorial * u.stirlingSecond s : ℤ) * ((d - j.val).choose (u - j.val) : ℤ)
  trans ∑ s : Fin (d + 1), if s.val ≤ i.val then f s.val else 0
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [brentiWelkerAMatrix_apply]
    by_cases hsi : s ≤ i
    · have hsi' : s.val ≤ i.val := hsi
      have hpow : (-1 : ℤ) ^ (i.val + s.val) = (-1 : ℤ) ^ (i.val - s.val) := by
        rw [show i.val + s.val = 2 * s.val + (i.val - s.val) by omega, pow_add, pow_mul]; simp
      simp [f, hsi, hsi', hpow]
    · have hsi' : ¬ s.val ≤ i.val := hsi; simp [hsi, hsi']
  · rw [Fin.sum_univ_eq_sum_range (fun s ↦ if s ≤ i.val then f s else 0) (d + 1),
      ← Finset.sum_filter, show (Finset.range (d + 1)).filter (· ≤ i.val) =
        Finset.range (i.val + 1) from by ext s; simp; omega]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [f]

/-- Exact matrix identity equating `barycentricHMatrix R d` (the Brenti–Welker conjugate
`A_{d+1} B_{d+1} A_{d+1}⁻¹`) with `Nat.refinedEulerianMatrix R (d + 1)` over any commutative ring
`R`. -/
theorem barycentricHMatrix_eq_refinedEulerianMatrix (R : Type*) [CommRing R] (d : ℕ) :
    barycentricHMatrix R d = Nat.refinedEulerianMatrix R (d + 1) := by
  rw [← barycentricHMatrix_map (Int.castRingHom R) d,
    barycentricHMatrix_eq_refinedEulerianMatrix_int, Nat.refinedEulerianMatrix_map]

/-- For every `d : ℕ`, `barycentricHMatrix ℝ d` is totally nonnegative of order `2` (`TP_2`). -/
theorem isTotallyNonnegOfOrder_two_barycentricHMatrix (d : ℕ) :
    (barycentricHMatrix ℝ d).IsTotallyNonnegOfOrder 2 := by
  rw [barycentricHMatrix_eq_refinedEulerianMatrix]
  exact isTotallyNonnegOfOrder_two_refinedEulerianMatrix (d + 1)

/-- Small-dimensional total nonnegativity of `barycentricHMatrix` (`d ≤ 3`, corresponding to
`d + 1 ≤ 4`). -/
theorem isTotallyNonneg_barycentricHMatrix_of_le_three {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {d : ℕ} (hd : d ≤ 3) :
    (barycentricHMatrix R d).IsTotallyNonneg := by
  rw [barycentricHMatrix_eq_refinedEulerianMatrix]
  exact Nat.isTotallyNonneg_refinedEulerianMatrix_of_le_four (by omega)

/-- The column generating polynomial of column `j` of `(Nat.refinedEulerianMatrix ℝ (d + 1))⁻¹`
equals `inverseColGenPoly d j.val`. -/
theorem sum_inv_refinedEulerianMatrix_mul_X_pow (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1),
        Polynomial.C ((Nat.refinedEulerianMatrix ℝ (d + 1))⁻¹ i j) * Polynomial.X ^ i.val =
      inverseColGenPoly d j.val := by
  rw [← barycentricHMatrix_eq_refinedEulerianMatrix]
  exact sum_inv_barycentricHMatrix_mul_X_pow d j

/-- Real evaluation form of `sum_inv_refinedEulerianMatrix_mul_X_pow`. -/
theorem sum_inv_refinedEulerianMatrix_mul_pow (d : ℕ) (j : Fin (d + 1)) (x : ℝ) :
    ∑ i : Fin (d + 1), (Nat.refinedEulerianMatrix ℝ (d + 1))⁻¹ i j * x ^ i.val =
      (inverseColGenPoly d j.val).eval x := by
  rw [← barycentricHMatrix_eq_refinedEulerianMatrix]
  exact sum_inv_barycentricHMatrix_mul_pow d j x

/-- Equivalence between `Nat.MuWelkerBarycentricTPConjecture` and total nonnegativity of
`barycentricHMatrix ℝ d` for all `d : ℕ`. -/
theorem muWelkerBarycentricTPConjecture_iff_barycentricHMatrix :
    Nat.MuWelkerBarycentricTPConjecture ↔ ∀ d : ℕ, (barycentricHMatrix ℝ d).IsTotallyNonneg := by
  rw [Nat.muWelkerBarycentricTPConjecture_iff]; refine ⟨fun h d ↦ ?_, fun h d hd ↦ ?_⟩
  · rw [barycentricHMatrix_eq_refinedEulerianMatrix]; exact h (d + 1) (Nat.succ_pos d)
  · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨m, rfl⟩
    rw [← barycentricHMatrix_eq_refinedEulerianMatrix]; exact h m

end BarycentricHMatrixBridge

/-! ### 2. Genuine geometric barycentric subdivision as a `FaceUniformTriangulation` -/

section GeometricBarycentricSubdivision

private lemma stirlingSecond_succ_succ_eq_sum :
    ∀ n k : ℕ, (n + 1).stirlingSecond (k + 1) =
      ∑ u ∈ Finset.range (n + 1), n.choose u * u.stirlingSecond k
  | 0, k => by simp [Nat.stirlingSecond_succ_succ]
  | n + 1, 0 => by
    rw [Nat.stirlingSecond_one_right, Finset.sum_range_succ']
    simp [Nat.stirlingSecond_succ_zero]
  | n + 1, m + 1 => by
    have ih1 := stirlingSecond_succ_succ_eq_sum n (m + 1)
    have ih0 := stirlingSecond_succ_succ_eq_sum n m
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.stirlingSecond_zero_succ, mul_zero, add_zero,
      Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
    have hshift : ∑ u ∈ Finset.range (n + 1), n.choose (u + 1) * (u + 1).stirlingSecond (m + 1) =
        (n + 1).stirlingSecond (m + 2) := by
      have h1 := ih1
      rw [Finset.sum_range_succ'] at h1
      simp only [Nat.choose_zero_right, Nat.stirlingSecond_zero_succ, mul_zero, add_zero] at h1
      rw [h1, Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
    have hexp : ∑ x ∈ Finset.range (n + 1), n.choose x * (x + 1).stirlingSecond (m + 1) =
        (m + 1) * (n + 1).stirlingSecond (m + 2) + (n + 1).stirlingSecond (m + 1) := by
      rw [Finset.sum_congr rfl fun x _ ↦ by rw [Nat.stirlingSecond_succ_succ, mul_add],
        Finset.sum_add_distrib, ← ih0, ih1, Finset.mul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun u _ ↦ by ring)
    rw [hexp, hshift, Nat.stirlingSecond_succ_succ (n + 1) (m + 1)]
    ring

/-- Closed face-count array `f(i, j) = (i + 1)! * S(j + 2, i + 2)` of barycentric subdivision,
counting `i`-dimensional faces of `\mathrm{sd}(\Delta^j)` contained in a closed `j`-simplex
`\Delta^j`. -/
def barycentricFaceCount (i j : ℕ) : ℕ :=
  (i + 1).factorial * (j + 2).stirlingSecond (i + 2)

theorem barycentricFaceCount_def (i j : ℕ) :
    barycentricFaceCount i j = (i + 1).factorial * (j + 2).stirlingSecond (i + 2) := by rfl

@[simp, grind =]
theorem barycentricFaceCount_apply (i j : ℕ) :
    barycentricFaceCount i j = (i + 1).factorial * (j + 2).stirlingSecond (i + 2) := by rfl

/-- Binomial expansion of `barycentricFaceCount i j` over subfaces of a `j`-simplex. -/
theorem barycentricFaceCount_eq_sum (i j : ℕ) :
    barycentricFaceCount i j =
      ∑ u ∈ Finset.range (j + 2),
        (i + 1).factorial * u.stirlingSecond (i + 1) * (j + 1).choose u := by
  rw [barycentricFaceCount_def, stirlingSecond_succ_succ_eq_sum (j + 1) (i + 1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma faceBarycenter_nonneg {ι : Type u} (K : AbstractSimplicialComplex ι)
    (w : TauCeti.SetLike.Face K) (c : ι) :
    0 ≤ AbstractSimplicialComplex.faceBarycenter K w c := by
  rw [AbstractSimplicialComplex.faceBarycenter_apply]
  split_ifs <;> positivity

private lemma support_faceBarycenter {ι : Type u} (K : AbstractSimplicialComplex ι)
    (w : TauCeti.SetLike.Face K) :
    (AbstractSimplicialComplex.faceBarycenter K w).support = w.1 := by
  classical
  have hne : w.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem w.2
  have hc_ne : ((w.1.card : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
  ext c
  simp [Finsupp.mem_support_iff, AbstractSimplicialComplex.faceBarycenter_apply, hc_ne]

private lemma linearCombination_faceBarycenter_eq_homeomorph {ι : Type u}
    (K : AbstractSimplicialComplex ι)
    (x : AbstractSimplicialComplex.Realization
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex)) :
    Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K) x.1 =
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K x : ι →₀ ℝ) := by
  rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
    AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
    AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination]

private lemma injective_linearCombination_faceBarycenter {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    Function.Injective
      (fun x : AbstractSimplicialComplex.Realization
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K.toPreAbstractSimplicialComplex) ↦
        Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K) x.1) := by
  intro x₁ x₂ h
  dsimp only at h
  rw [linearCombination_faceBarycenter_eq_homeomorph,
    linearCombination_faceBarycenter_eq_homeomorph] at h
  exact (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).injective
    (Subtype.ext h)

private lemma range_linearCombination_faceBarycenter {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) :
    Set.range
        (fun x : AbstractSimplicialComplex.Realization
            (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
              K.toPreAbstractSimplicialComplex) ↦
          Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K) x.1) =
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  have hfn : (fun x : AbstractSimplicialComplex.Realization
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex) ↦
      Finsupp.linearCombination ℝ (AbstractSimplicialComplex.faceBarycenter K) x.1) =
      Subtype.val ∘ ⇑(AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K) :=
    funext (linearCombination_faceBarycenter_eq_homeomorph K)
  rw [hfn, Set.range_comp,
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).surjective.range_eq,
    Set.image_univ, Subtype.range_coe]
  ext y
  rw [TauCeti.mem_standardGeometricComplex_space_iff,
    Geometry.SimplicialComplex.mem_space_onFinsupp_iff]
  rfl

private lemma ncard_barycentricSubdivision_subset_eq {ι : Type u}
    (K : AbstractSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K) (i : ℕ) :
    Set.ncard {ρ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) |
        ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K.toPreAbstractSimplicialComplex ∧
          (∀ w ∈ ρ, (AbstractSimplicialComplex.faceBarycenter K w).support ⊆ σ) ∧
          ρ.card = i + 1} =
      barycentricFaceCount i (σ.card - 1) := by
  classical
  let S := PreAbstractSimplicialComplex.simplex σ
  have hS_fin : S.faces.Finite :=
    σ.powerset.finite_toSet.subset fun τ hτ ↦
      Finset.mem_powerset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2
  have hS_dim : ∀ τ ∈ S, τ.card ≤ σ.card := fun τ hτ ↦
    Finset.card_le_card (PreAbstractSimplicialComplex.mem_simplex.mp hτ).2
  let embFun : TauCeti.SetLike.Face S → TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex :=
    fun w ↦ ⟨w.1, K.isRelLowerSet_faces.mem_of_le hσ
      (PreAbstractSimplicialComplex.mem_simplex.mp w.2).2
      (PreAbstractSimplicialComplex.mem_simplex.mp w.2).1⟩
  let emb : TauCeti.SetLike.Face S ↪ TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex :=
    ⟨embFun, fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex → Finset ι) h)⟩
  have hset_eq : {ρ : Finset (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) |
        ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K.toPreAbstractSimplicialComplex ∧
          (∀ w ∈ ρ, (AbstractSimplicialComplex.faceBarycenter K w).support ⊆ σ) ∧
          ρ.card = i + 1} =
      (fun ρ' : Finset (TauCeti.SetLike.Face S) ↦ ρ'.map emb) ''
        {ρ' : Finset (TauCeti.SetLike.Face S) |
          ρ' ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision S ∧
            ρ'.card = i + 1} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hρ, hsupp, hcard⟩
      have hρ_ch := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ
      let liftFun : ↥ρ → TauCeti.SetLike.Face S :=
        fun w ↦ ⟨w.1.1, PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨K.isRelLowerSet_faces.prop_of_mem w.1.2,
            support_faceBarycenter K w.1 ▸ hsupp w.1 w.2⟩⟩
      let lift : ↥ρ ↪ TauCeti.SetLike.Face S :=
        ⟨liftFun, fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : TauCeti.SetLike.Face S → Finset ι) h))⟩
      let ρ' : Finset (TauCeti.SetLike.Face S) := ρ.attach.map lift
      have hmap : ρ'.map emb = ρ := by
        ext w
        simp only [ρ', Finset.mem_map, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
          exact u.2
        · intro hw
          exact ⟨lift ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
      have hcard' : ρ'.card = i + 1 := by simpa [← hmap] using hcard
      refine ⟨ρ', ⟨TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
        ⟨Finset.card_pos.mp (by omega), fun a ha b hb ↦ ?_⟩, hcard'⟩, hmap⟩
      have ha' : emb a ∈ ρ := hmap ▸ Finset.mem_map_of_mem emb ha
      have hb' : emb b ∈ ρ := hmap ▸ Finset.mem_map_of_mem emb hb
      exact hρ_ch.2 (emb a) ha' (emb b) hb'
    · rintro ⟨ρ', ⟨hρ', hcard'⟩, rfl⟩
      have hρ'_ch := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ'
      refine ⟨TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
        ⟨hρ'_ch.1.map, fun a ha b hb ↦ ?_⟩, fun w hw ↦ ?_, by simpa using hcard'⟩
      · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
        exact hρ'_ch.2 a₀ ha₀ b₀ hb₀
      · obtain ⟨w₀, -, rfl⟩ := Finset.mem_map.mp hw
        rw [support_faceBarycenter]
        exact (PreAbstractSimplicialComplex.mem_simplex.mp w₀.2).2
  rw [hset_eq, Set.ncard_image_of_injective _ (Finset.map_injective emb)]
  have hfc : Set.ncard {ρ' : Finset (TauCeti.SetLike.Face S) |
        ρ' ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision S ∧ ρ'.card = i + 1} =
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        S).toPreAbstractSimplicialComplex.augFaceCount (i + 1) := by
    rw [PreAbstractSimplicialComplex.augFaceCount_succ, PreAbstractSimplicialComplex.faceCount_def]
    rfl
  rw [hfc, barycentricSubdivision_augFaceCount hS_fin hS_dim (i + 1), barycentricFaceCount_eq_sum]
  have hσ_pos : 1 ≤ σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem hσ)
  rw [show σ.card - 1 + 2 = σ.card + 1 by omega, show σ.card - 1 + 1 = σ.card by omega]
  refine Finset.sum_congr rfl fun u _ ↦
    congrArg (((i + 1).factorial * u.stirlingSecond (i + 1)) * ·) ?_
  rcases u with _ | k
  · rw [PreAbstractSimplicialComplex.augFaceCount_zero, Nat.choose_zero_right]
  · rw [PreAbstractSimplicialComplex.augFaceCount_succ,
      PreAbstractSimplicialComplex.faceCount_simplex]

/-- Genuine geometric barycentric subdivision of the standard `(d - 1)`-simplex on `Fin d` as a
`FaceUniformTriangulation d`, placing each nonempty face vertex at its geometric barycenter
`AbstractSimplicialComplex.faceBarycenter` and witnessing bijectivity onto `|\Delta^{d - 1}|` via
`AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`. -/
noncomputable def barycentricFaceUniformTriangulation (d : ℕ) : FaceUniformTriangulation d :=
  faceUniformTriangulationOfBijectivePlacement d barycentricFaceCount
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : AbstractSimplicialComplex (Fin d)).toPreAbstractSimplicialComplex)
    (AbstractSimplicialComplex.faceBarycenter (⊤ : AbstractSimplicialComplex (Fin d)))
    (barycentricSubdivision_faces_finite (Set.toFinite _))
    (faceBarycenter_nonneg (⊤ : AbstractSimplicialComplex (Fin d)))
    (injective_linearCombination_faceBarycenter (⊤ : AbstractSimplicialComplex (Fin d)))
    ((range_linearCombination_faceBarycenter (⊤ : AbstractSimplicialComplex (Fin d))).trans <| by
      ext y
      simp only [Geometry.SimplicialComplex.mem_space_onFinsupp_iff,
        PreAbstractSimplicialComplex.mem_simplex, Finset.subset_univ, and_true]
      rfl)
    (fun _ hs i ↦
      ncard_barycentricSubdivision_subset_eq (⊤ : AbstractSimplicialComplex (Fin d))
        (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hs) i)

@[simp, grind =]
theorem f_barycentricFaceUniformTriangulation (d : ℕ) :
    (barycentricFaceUniformTriangulation d).f = barycentricFaceCount := by
  simp [barycentricFaceUniformTriangulation]

/-- For every finite abstract simplicial complex `K` whose faces have cardinality at most `d`,
its barycentric subdivision is a genuine face-uniform geometric subdivision of `K` governed by
`barycentricFaceUniformTriangulation d`. -/
theorem isFaceUniformSubdivisionOf_barycentricSubdivision {d : ℕ} {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    IsFaceUniformSubdivisionOf (barycentricFaceUniformTriangulation d)
      K.toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex := by
  classical
  exact isFaceUniformSubdivisionOf_of_bijectivePlacement
    (barycentricFaceUniformTriangulation d) K.toPreAbstractSimplicialComplex
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex)
    (AbstractSimplicialComplex.faceBarycenter K) hK (barycentricSubdivision_faces_finite hK) hd
    (faceBarycenter_nonneg K) (injective_linearCombination_faceBarycenter K)
    (range_linearCombination_faceBarycenter K)
    (fun _ hσ i ↦ by
      rw [f_barycentricFaceUniformTriangulation]
      exact ncard_barycentricSubdivision_subset_eq K hσ i)

end GeometricBarycentricSubdivision

/-! ### 3. `hMatrix` of `barycentricFaceUniformTriangulation` and main theorems -/

section BarycentricTransformationMatrix

/-- Carrier-interior face counts of `barycentricFaceUniformTriangulation d` equal the ordered
Stirling numbers `s! * S(u, s)`. -/
theorem interiorFaceCount_barycentricFaceUniformTriangulation (d s u : ℕ) :
    interiorFaceCount (barycentricFaceUniformTriangulation d) s u =
      (s.factorial * u.stirlingSecond s : ℤ) := by
  rcases s with _ | s'
  · rcases u with _ | u'
    · simp [Nat.stirlingSecond_zero]
    · simp [Nat.stirlingSecond_succ_zero]
  · rcases u with _ | u'
    · simp [Nat.stirlingSecond_zero_succ]
    · rw [interiorFaceCount_succ_succ, f_barycentricFaceUniformTriangulation]
      have hexp : ∀ r ∈ Finset.Icc 1 (u' + 1),
          (barycentricFaceCount s' (r - 1) : ℤ) =
            ∑ k ∈ Finset.Icc 1 (u' + 1),
              ((s' + 1).factorial * k.stirlingSecond (s' + 1) : ℤ) * (r.choose k : ℤ) := by
        intro r hr
        obtain ⟨hr1, hru⟩ := Finset.mem_Icc.mp hr
        rw [barycentricFaceCount_eq_sum, show r - 1 + 2 = r + 1 by omega,
          show r - 1 + 1 = r by omega, Nat.cast_sum]
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r), Nat.stirlingSecond_zero_succ,
          mul_zero, zero_mul, Nat.cast_zero, zero_add]
        have hsub : Finset.Ico 1 (r + 1) ⊆ Finset.Icc 1 (u' + 1) := fun k hk ↦ by
          rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
        rw [← Finset.sum_subset hsub (fun k hk hnot ↦ by
          rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico] at hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : r < k), Nat.cast_zero, mul_zero])]
        exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [Finset.sum_congr rfl fun r hr ↦ by rw [hexp r hr]]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have heval : ∀ k ∈ Finset.Icc 1 (u' + 1),
          (∑ r ∈ Finset.Icc 1 (u' + 1),
            (-1 : ℤ) ^ (u' + 1 - r) * ((u' + 1).choose r : ℤ) *
              (((s' + 1).factorial * k.stirlingSecond (s' + 1) : ℤ) * (r.choose k : ℤ))) =
            if u' + 1 = k then ((s' + 1).factorial * k.stirlingSecond (s' + 1) : ℤ) else 0 := by
        intro k hk
        obtain ⟨hk1, hku⟩ := Finset.mem_Icc.mp hk
        have hsub : Finset.Icc k (u' + 1) ⊆ Finset.Icc 1 (u' + 1) := fun r hr ↦ by
          rw [Finset.mem_Icc] at hr ⊢; omega
        rw [← Finset.sum_subset hsub (fun r hr hnot ↦ by
          rw [Finset.mem_Icc] at hr hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : r < k), Nat.cast_zero, mul_zero, mul_zero])]
        have hfactor : (∑ r ∈ Finset.Icc k (u' + 1),
            (-1 : ℤ) ^ (u' + 1 - r) * ((u' + 1).choose r : ℤ) *
              (((s' + 1).factorial * k.stirlingSecond (s' + 1) : ℤ) * (r.choose k : ℤ))) =
            ((s' + 1).factorial * k.stirlingSecond (s' + 1) : ℤ) *
              ∑ r ∈ Finset.Icc k (u' + 1),
                (-1 : ℤ) ^ (u' + 1 - r) * ((u' + 1).choose r : ℤ) * (r.choose k : ℤ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfactor, sum_signed_choose_mul_choose hku]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl heval,
        Finset.sum_eq_single (u' + 1) (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos u', le_rfl⟩) hmem),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- The carrier-interior face-count matrix `fcMatrix` of `barycentricFaceUniformTriangulation d`
coincides with `brentiWelkerBMatrix ℤ d`. -/
theorem fcMatrix_barycentricFaceUniformTriangulation (d : ℕ) :
    fcMatrix (barycentricFaceUniformTriangulation d) = brentiWelkerBMatrix ℤ d := by
  ext s u
  rw [fcMatrix_apply, brentiWelkerBMatrix_apply,
    interiorFaceCount_barycentricFaceUniformTriangulation]

/-- Equality of the signed `f ↦ h` basis change matrix `fToHMatrix d` with
`brentiWelkerAMatrix ℤ d`. -/
theorem fToHMatrix_eq_brentiWelkerAMatrix (d : ℕ) :
    fToHMatrix d = brentiWelkerAMatrix ℤ d := by
  ext i s
  rw [fToHMatrix_apply, brentiWelkerAMatrix_apply]
  by_cases hsi : s ≤ i
  · have hsi' : s.val ≤ i.val := hsi
    have hpow : (-1 : ℤ) ^ (i.val + s.val) = (-1 : ℤ) ^ (i.val - s.val) := by
      rw [show i.val + s.val = 2 * s.val + (i.val - s.val) by omega, pow_add, pow_mul]; simp
    simp [hsi, hsi', hpow]
  · have hsi' : ¬ s.val ≤ i.val := hsi
    simp [hsi, hsi']

/-- Equality of the unsigned `h ↦ f` basis change matrix `hToFMatrix d` with
`brentiWelkerAInvMatrix ℤ d`. -/
theorem hToFMatrix_eq_brentiWelkerAInvMatrix (d : ℕ) :
    hToFMatrix d = brentiWelkerAInvMatrix ℤ d := by
  ext u j
  rw [hToFMatrix_apply, brentiWelkerAInvMatrix_apply]
  rfl

/-- The integer `h`-vector transformation matrix
`intHMatrix (barycentricFaceUniformTriangulation d)` equals `Nat.refinedEulerianMatrix ℤ (d + 1)`.
-/
theorem intHMatrix_barycentricFaceUniformTriangulation (d : ℕ) :
    intHMatrix (barycentricFaceUniformTriangulation d) =
      Nat.refinedEulerianMatrix ℤ (d + 1) := by
  rw [intHMatrix_def, fToHMatrix_eq_brentiWelkerAMatrix,
    fcMatrix_barycentricFaceUniformTriangulation, hToFMatrix_eq_brentiWelkerAInvMatrix,
    ← barycentricHMatrix_def, barycentricHMatrix_eq_refinedEulerianMatrix]

/-- The real `h`-vector transformation matrix `hMatrix (barycentricFaceUniformTriangulation d)` of
`(d - 1)`-dimensional barycentric subdivision equals `Nat.refinedEulerianMatrix ℝ (d + 1)`. -/
theorem hMatrix_barycentricFaceUniformTriangulation (d : ℕ) :
    hMatrix (barycentricFaceUniformTriangulation d) =
      Nat.refinedEulerianMatrix ℝ (d + 1) := by
  ext i j
  rw [hMatrix_apply, intHMatrix_barycentricFaceUniformTriangulation,
    Nat.refinedEulerianMatrix_apply, Nat.refinedEulerianMatrix_apply, Int.cast_natCast]

/-- Equality of `hMatrix (barycentricFaceUniformTriangulation d)` with `barycentricHMatrix ℝ d`. -/
theorem hMatrix_barycentricFaceUniformTriangulation_eq_barycentricHMatrix (d : ℕ) :
    hMatrix (barycentricFaceUniformTriangulation d) = barycentricHMatrix ℝ d := by
  rw [hMatrix_barycentricFaceUniformTriangulation, barycentricHMatrix_eq_refinedEulerianMatrix]

/-- For every finite abstract simplicial complex `K` with face cardinalities bounded by `d`, the
`h`-vector of its barycentric subdivision satisfies
`hVec (barycentricSubdivision K) d = Nat.refinedEulerianMatrix ℝ (d + 1) *ᵥ hVec K d`. -/
theorem hVec_barycentricSubdivision {d : ℕ} {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    hVec (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex d =
      Nat.refinedEulerianMatrix ℝ (d + 1) *ᵥ hVec K.toPreAbstractSimplicialComplex d := by
  rw [hVec_eq_hMatrix_mulVec (barycentricFaceUniformTriangulation d)
      (isFaceUniformSubdivisionOf_barycentricSubdivision K hK hd),
    hMatrix_barycentricFaceUniformTriangulation]

/-- For every `d : ℕ`, the `h`-vector transformation matrix
`hMatrix (barycentricFaceUniformTriangulation d)` of barycentric subdivision is totally nonnegative
of order `2` (`TP_2`). -/
theorem isTotallyNonnegOfOrder_two_hMatrix_barycentric (d : ℕ) :
    (hMatrix (barycentricFaceUniformTriangulation d)).IsTotallyNonnegOfOrder 2 := by
  rw [hMatrix_barycentricFaceUniformTriangulation]
  exact isTotallyNonnegOfOrder_two_refinedEulerianMatrix (d + 1)

/-- Small-dimensional total nonnegativity (`d ≤ 3`) of
`hMatrix (barycentricFaceUniformTriangulation d)`. -/
theorem isTotallyNonneg_hMatrix_barycentric_of_le_three {d : ℕ} (hd : d ≤ 3) :
    (hMatrix (barycentricFaceUniformTriangulation d)).IsTotallyNonneg := by
  rw [hMatrix_barycentricFaceUniformTriangulation_eq_barycentricHMatrix]
  exact isTotallyNonneg_barycentricHMatrix_of_le_three hd

/-- Equivalence between `Nat.MuWelkerBarycentricTPConjecture` and total nonnegativity of the
geometric barycentric transformation matrix `hMatrix (barycentricFaceUniformTriangulation d)` across
all dimensions `d : ℕ`. -/
theorem muWelkerBarycentricTPConjecture_iff_hMatrix_barycentric :
    Nat.MuWelkerBarycentricTPConjecture ↔
      ∀ d : ℕ, (hMatrix (barycentricFaceUniformTriangulation d)).IsTotallyNonneg := by
  rw [muWelkerBarycentricTPConjecture_iff_barycentricHMatrix]
  exact forall_congr' fun d ↦ by
    rw [hMatrix_barycentricFaceUniformTriangulation_eq_barycentricHMatrix]

/-- Column generating polynomial of column `j` of
`(hMatrix (barycentricFaceUniformTriangulation d))⁻¹`:
`∑_{i = 0}^d ((hMatrix (barycentricFaceUniformTriangulation d))⁻¹)_{i, j} X^i =
inverseColGenPoly d j.val`. -/
theorem sum_inv_hMatrix_barycentric_mul_X_pow (d : ℕ) (j : Fin (d + 1)) :
    ∑ i : Fin (d + 1),
        Polynomial.C ((hMatrix (barycentricFaceUniformTriangulation d))⁻¹ i j) *
          Polynomial.X ^ i.val =
      inverseColGenPoly d j.val := by
  rw [hMatrix_barycentricFaceUniformTriangulation]
  exact sum_inv_refinedEulerianMatrix_mul_X_pow d j

/-- Real evaluation form of the column generating polynomial of
`(hMatrix (barycentricFaceUniformTriangulation d))⁻¹`. -/
theorem sum_inv_hMatrix_barycentric_mul_pow (d : ℕ) (j : Fin (d + 1)) (x : ℝ) :
    ∑ i : Fin (d + 1),
        (hMatrix (barycentricFaceUniformTriangulation d))⁻¹ i j * x ^ i.val =
      (inverseColGenPoly d j.val).eval x := by
  rw [hMatrix_barycentricFaceUniformTriangulation]
  exact sum_inv_refinedEulerianMatrix_mul_pow d j x

/-- Explicit matrix entries of `(hMatrix (barycentricFaceUniformTriangulation d))⁻¹` as coefficients
of `inverseColGenPoly d j.val`. -/
theorem inv_hMatrix_barycentric_apply_eq_coeff (d : ℕ) (i j : Fin (d + 1)) :
    (hMatrix (barycentricFaceUniformTriangulation d))⁻¹ i j =
      (inverseColGenPoly d j.val).coeff i.val := by
  rw [hMatrix_barycentricFaceUniformTriangulation_eq_barycentricHMatrix]
  exact inv_barycentricHMatrix_apply_eq_coeff d i j

end BarycentricTransformationMatrix

end Papers.arxiv_2404_03500
