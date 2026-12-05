module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2404_02834.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic
import TauCeti.Probability.Distributions.IrwinHall.Cdf

/-!
# Toric Polyhedron Volume, Inhomogeneous Hypersurfaces, and Dwork Zeta Series

This module continues `Papers.«arxiv-2404.02834».Defs` by formalizing the volume of the toric
polyhedron `Δ(HD)` and the inhomogeneous hypergeometric Laurent models and Dwork zeta series
from Section 1 of Ling Long and Yifan Yang, *Hodge numbers of hypergeometric data*
(arXiv:2404.02834):

- **Polyhedron volume**: `subSimplex` triangulates `Δ(HD)` into `r` simplices whose determinants
  sum to `L(HD)`, proving `volume_deltaPolyhedron_mul_factorial` (`Vol(Δ(HD)) * n! = L(HD)`).
- **Inhomogeneous hypersurfaces**: `shiftParamIn`, `shiftParamUnit`, `dropZero`, `termCoeff`,
  `fHDLaurent` (`f_{HD}(λ)`), `x0FHDLaurent` (`x_0 f_{HD}(λ)`), `support_x0FHDLaurent`,
  `evalLaurentHom`, `evalLaurent`, `evalLaurent_fHDLaurent`, `evalLaurent_x0FHDLaurent`, and
  the explicit `[3, -1, -1, -1]` formula `evalLaurent_fHDLaurent_gammaVec3111`.
- **Exponential sums and Dwork zeta series**: `expSumExt`, `expSumF` (`S_r(f; F_q)`),
  `dworkZeta` (`Z_q(f; T)`), and the finite-field character-sum point-counting identities
  `card_torusZeros_fHDLaurent_eq_sum_addChar` and `sum_addChar_x0_mul_fHDLaurent`.

## Main declarations

- `subSimplex`, `volume_deltaPolyhedron_mul_factorial`
- `shiftParamIn`, `shiftParamUnit`, `dropZero`, `termCoeff`, `fHDLaurent`, `x0FHDLaurent`,
  `support_x0FHDLaurent`
- `evalLaurentHom`, `evalLaurent`, `evalLaurent_fHDLaurent`, `evalLaurent_x0FHDLaurent`,
  `evalLaurent_fHDLaurent_gammaVec3111`
- `expSumExt`, `expSumF`, `dworkZeta`, `card_torusZeros_fHDLaurent_eq_sum_addChar`,
  `sum_addChar_x0_mul_fHDLaurent`

## Source correspondence

- `Hodge-arxiv.tex`:
  - Section 1 / `\label{lemma: determinant}`: `subSimplex`,
    `volume_deltaPolyhedron_mul_factorial`.
  - `\label{f_HD}`: `fHDLaurent`, `x0FHDLaurent`, `evalLaurent_fHDLaurent`,
    `evalLaurent_x0FHDLaurent`, `support_x0FHDLaurent`.
  - `\label{eg:1}`: `evalLaurent_fHDLaurent_gammaVec3111`.
  - `\label{eq:1/q}`: `expSumExt`, `expSumF`, `dworkZeta`,
    `card_torusZeros_fHDLaurent_eq_sum_addChar`, `sum_addChar_x0_mul_fHDLaurent`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

/-! ### 1. Volume of `Δ(HD)` -/

/-- The `n`-dimensional subsimplex of `Δ(HD)` with vertices `{0} ∪ {e_j | j ≠ i}`. -/
noncomputable def subSimplex (γ : GammaVec) (i : Fin (γ.dim + 1)) : Set (Fin γ.dim → ℝ) :=
  convexHull ℝ (insert 0 (Set.range (fun a : Fin γ.dim => vertexVecR γ (i.succAbove a))))
/-- Definitional unfolding of `subSimplex`. -/
theorem subSimplex_def (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    subSimplex γ i =
      convexHull ℝ (insert 0 (Set.range (fun a : Fin γ.dim => vertexVecR γ (i.succAbove a)))) :=
  by rfl

private theorem volume_real_coordinateSimplex {n : ℕ} (hn : 0 < n) :
    MeasureTheory.MeasureSpace.volume.real (TauCeti.coordinateSimplex (Fin n)) =
      (n.factorial : ℝ)⁻¹ := by
  have heq : TauCeti.coordinateSimplex (Fin n) =
      Set.Icc (0 : Fin n → ℝ) 1 ∩ { x | ∑ j, x j ≤ 1 } := by
    ext x
    simp only [TauCeti.mem_coordinateSimplex, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1⟩ => ⟨⟨h0, fun j =>
        (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)).trans h1⟩, h1⟩,
      fun ⟨⟨h0, _⟩, h1⟩ => ⟨h0, h1⟩⟩
  rw [heq, ← TauCeti.simplexVolume_def, TauCeti.simplexVolume_eq_cdf_irwinHallMeasure,
    TauCeti.Probability.cdf_irwinHallMeasure_eq hn]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * max (1 - (k : ℝ)) 0 ^ n) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ h0
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [max_eq_right (by linarith), zero_pow hn.ne', mul_zero]
    · simp
  rw [hsum, one_div]

private theorem coordinateSimplex_eq_convexHull (n : ℕ) :
    TauCeti.coordinateSimplex (Fin n) =
      convexHull ℝ (insert (0 : Fin n → ℝ) (Set.range fun a : Fin n => Pi.single a 1)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (TauCeti.convex_coordinateSimplex (Fin n)))
  · intro x hx; rw [TauCeti.mem_coordinateSimplex] at hx
    let v : Option (Fin n) → (Fin n → ℝ) := Option.elim' 0 (fun a => Pi.single a 1)
    let w : Option (Fin n) → ℝ := Option.elim' (1 - ∑ a, x a) x
    have hw0 : ∀ o ∈ Finset.univ, 0 ≤ w o := by
      rintro (_ | a) _
      · exact sub_nonneg.mpr hx.2
      · exact hx.1 a
    have hw1 : ∑ o : Option (Fin n), w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have haff : Finset.univ.affineCombination ℝ v w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fintype.sum_option]
      ext j; simp [v, w, Finset.sum_apply, Pi.single_apply]
    refine convexHull_mono ?_ (haff ▸ affineCombination_mem_convexHull hw0 hw1 (v := v))
    rintro _ ⟨_ | a, rfl⟩
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self a)
  · rintro _ (rfl | ⟨a, rfl⟩)
    · simp [TauCeti.mem_coordinateSimplex]
    · rw [TauCeti.mem_coordinateSimplex]
      exact ⟨fun j => by by_cases h : j = a <;> simp [h], by simp⟩

private noncomputable def subSimplexLinearMap (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    (Fin γ.dim → ℝ) →ₗ[ℝ] (Fin γ.dim → ℝ) where
  toFun x := ∑ a : Fin γ.dim, x a • vertexVecR γ (i.succAbove a)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum]

private theorem subSimplexLinearMap_image (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    subSimplexLinearMap γ i '' TauCeti.coordinateSimplex (Fin γ.dim) = subSimplex γ i := by
  rw [coordinateSimplex_eq_convexHull, LinearMap.image_convexHull, subSimplex_def]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, subSimplexLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨z, rfl | ⟨a, rfl⟩, rfl⟩
    · left; simp
    · exact Or.inr ⟨a, by simp⟩
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨Pi.single a 1, Or.inr ⟨a, rfl⟩, by simp⟩

private theorem volume_subSimplex (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    MeasureTheory.MeasureSpace.volume (subSimplex γ i) =
      ENNReal.ofReal ((coeffWeight γ i : ℝ) * (γ.dim.factorial : ℝ)⁻¹) := by
  have hdet : LinearMap.det (subSimplexLinearMap γ i) = (vertexSubmatrix γ i).det := by
    let b := Pi.basisFun ℝ (Fin γ.dim)
    rw [← LinearMap.det_toMatrix b, ← Matrix.det_transpose]
    congr 1; ext a k
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, b, Pi.basisFun_repr,
      Pi.basisFun_apply, subSimplexLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, vertexSubmatrix_def, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · simp
  have hreal : MeasureTheory.MeasureSpace.volume (TauCeti.coordinateSimplex (Fin γ.dim)) =
      ENNReal.ofReal ((γ.dim.factorial : ℝ)⁻¹) := by
    rw [← volume_real_coordinateSimplex γ.dim_pos, MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal (TauCeti.isCompact_coordinateSimplex (Fin γ.dim)).measure_lt_top.ne]
  rw [← subSimplexLinearMap_image, MeasureTheory.Measure.addHaar_image_linearMap,
    hreal, hdet, abs_det_vertexSubmatrix, ← ENNReal.ofReal_mul (by positivity)]

/-- Volume of the toric polyhedron `Δ(HD)`: `Vol(Δ(HD)) * n! = L(HD)`. -/
theorem volume_deltaPolyhedron_mul_factorial (γ : GammaVec) :
    MeasureTheory.MeasureSpace.volume.real (deltaPolyhedron γ) * (γ.dim.factorial : ℝ) =
      (γ.natLength : ℝ) := by
  let S_pos : Finset (Fin (γ.dim + 1)) :=
    Finset.univ.filter (fun i : Fin (γ.dim + 1) => i.1 < γ.r)
  have hS_ne : S_pos.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.hr⟩⟩
  have hcover : deltaPolyhedron γ = ⋃ i ∈ S_pos, subSimplex γ i := by
    refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun i _ => ?_)
    · intro x hx; rw [mem_deltaPolyhedron_iff] at hx; obtain ⟨c, hc0, hc1, rfl⟩ := hx
      let f : Fin (γ.dim + 1) → ℝ := fun j => c j / (coeffWeight γ j : ℝ)
      obtain ⟨i0, hi0_mem, hi0_min⟩ := S_pos.exists_min_image f hS_ne
      let t : ℝ := f i0
      let c' : Fin (γ.dim + 1) → ℝ := fun j =>
        if j.1 < γ.r then c j - t * (coeffWeight γ j : ℝ)
        else c j + t * (coeffWeight γ j : ℝ)
      have hc'0 : ∀ j, 0 ≤ c' j := fun j => by
        dsimp only [c']; split_ifs with hj
        · have hle : t ≤ c j / (coeffWeight γ j : ℝ) :=
            hi0_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          rw [le_div_iff₀ (Nat.cast_pos.mpr (coeffWeight_pos γ j))] at hle; linarith
        · exact add_nonneg (hc0 j)
            (mul_nonneg (div_nonneg (hc0 i0) (by positivity)) (by positivity))
      have hc'i0 : c' i0 = 0 := by
        have hw : (coeffWeight γ i0 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (coeffWeight_pos γ i0)).ne'
        simp [c', (Finset.mem_filter.mp hi0_mem).2, t, f, div_mul_cancel₀ _ hw]
      have hsum_c' : ∑ j, c' j = ∑ j, c j := by
        have hdiff : ∀ j, c' j = c j -
            t * (if j.1 < γ.r then (coeffWeight γ j : ℝ) else -(coeffWeight γ j : ℝ)) :=
          fun j => by dsimp only [c']; split_ifs <;> ring
        simp_rw [hdiff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite,
          Finset.sum_neg_distrib]
        have hnot : Finset.univ.filter (fun j : Fin (γ.dim + 1) => ¬ j.1 < γ.r) =
            Finset.univ.filter (fun j : Fin (γ.dim + 1) => γ.r ≤ j.1) := by ext j; simp [not_lt]
        have hlt := congrArg (Nat.cast (R := ℝ)) (sum_coeffWeight_lt_r γ)
        have hge := congrArg (Nat.cast (R := ℝ)) (sum_coeffWeight_ge_r γ)
        push_cast at hlt hge; rw [hnot, hlt, hge, add_neg_cancel, mul_zero, sub_zero]
      have hvec_c' : ∑ j, c' j • vertexVecR γ j = ∑ j, c j • vertexVecR γ j := by
        have hdiff : ∀ j, c' j • vertexVecR γ j = c j • vertexVecR γ j -
            t • ((coeffSign γ j : ℝ) • vertexVecR γ j) := fun j => by
          dsimp only [c']; rw [coeffSign_def]
          split_ifs <;> simp [add_smul, smul_smul, sub_eq_add_neg]
        simp_rw [hdiff, Finset.sum_sub_distrib, ← Finset.smul_sum,
          sum_coeffSign_smul_vertexVecR, smul_zero, sub_zero]
      refine Set.mem_iUnion₂.mpr ⟨i0, hi0_mem, ?_⟩; rw [← hvec_c', subSimplex_def]
      let w : Option (Fin γ.dim) → ℝ :=
        Option.elim' (1 - ∑ a : Fin γ.dim, c' (i0.succAbove a)) (fun a => c' (i0.succAbove a))
      let v : Option (Fin γ.dim) → (Fin γ.dim → ℝ) :=
        Option.elim' 0 (fun a => vertexVecR γ (i0.succAbove a))
      have hw0 : ∀ o ∈ Finset.univ, 0 ≤ w o := by
        rintro (_ | a) _
        · dsimp only [w, Option.elim'_none]
          have hsum_succ : ∑ a : Fin γ.dim, c' (i0.succAbove a) = ∑ j, c j := by
            rw [← hsum_c', Fin.sum_univ_succAbove c' i0, hc'i0, zero_add]
          rw [hsum_succ]; exact sub_nonneg.mpr hc1
        · exact hc'0 _
      have hw1 : ∑ o : Option (Fin γ.dim), w o = 1 := by rw [Fintype.sum_option]; simp [w]
      have haff : Finset.univ.affineCombination ℝ v w = ∑ j, c' j • vertexVecR γ j := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fintype.sum_option]
        simp only [Option.elim'_none, smul_zero, Option.elim'_some, zero_add, v, w]
        rw [← zero_add (∑ a, c' (i0.succAbove a) • vertexVecR γ (i0.succAbove a)),
          ← (by simp [hc'i0] : c' i0 • vertexVecR γ i0 = 0),
          ← Fin.sum_univ_succAbove (fun j => c' j • vertexVecR γ j) i0]
      refine convexHull_mono ?_ (haff ▸ affineCombination_mem_convexHull hw0 hw1 (v := v))
      rintro _ ⟨_ | a, rfl⟩
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self a)
    · rw [subSimplex_def, deltaPolyhedron_def, deltaVertices_def]
      refine convexHull_mono ?_
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
  have hmeas : ∀ i ∈ S_pos, MeasurableSet (subSimplex γ i) := fun i _ => by
    rw [← subSimplexLinearMap_image]
    exact ((TauCeti.isCompact_coordinateSimplex (Fin γ.dim)).image
      (subSimplexLinearMap γ i).continuous_of_finiteDimensional).isClosed.measurableSet
  have haedisj : (S_pos : Set (Fin (γ.dim + 1))).Pairwise
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.MeasureSpace.volume)
        (subSimplex γ)) := by
    intro i₁ hi₁ i₂ hi₂ hne
    change MeasureTheory.MeasureSpace.volume (subSimplex γ i₁ ∩ subSimplex γ i₂) = 0
    have h1_lt : i₁.1 < γ.r := (Finset.mem_filter.mp hi₁).2
    have h2_lt : i₂.1 < γ.r := (Finset.mem_filter.mp hi₂).2
    let W : Submodule ℝ (Fin γ.dim → ℝ) :=
      Submodule.span ℝ (vertexVecR γ '' ({i₁, i₂} : Set (Fin (γ.dim + 1)))ᶜ)
    have hsubW : subSimplex γ i₁ ∩ subSimplex γ i₂ ⊆ (W : Set (Fin γ.dim → ℝ)) := by
      rintro x ⟨hx1, hx2⟩; rw [← subSimplexLinearMap_image] at hx1 hx2
      obtain ⟨u1, hu1, rfl⟩ := hx1; obtain ⟨u2, hu2, hx2eq⟩ := hx2
      rw [TauCeti.mem_coordinateSimplex] at hu1 hu2
      let extCoef (i : Fin (γ.dim + 1)) (u : Fin γ.dim → ℝ) (j : Fin (γ.dim + 1)) : ℝ :=
        if h : j = i then 0
        else u (Classical.choose ((Fin.range_succAbove i).ge (show j ∈ ({i} : Set _)ᶜ from h)))
      have hext_sum (i : Fin (γ.dim + 1)) (u : Fin γ.dim → ℝ) :
          ∑ j, extCoef i u j • vertexVecR γ j = subSimplexLinearMap γ i u := by
        rw [Fin.sum_univ_succAbove (fun j => extCoef i u j • vertexVecR γ j) i,
          show extCoef i u i = 0 from dite_eq_left_iff.mpr (fun h => absurd rfl h),
          zero_smul, zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne_i : i.succAbove k ≠ i := Fin.succAbove_ne i k
        have hch : Classical.choose ((Fin.range_succAbove i).ge
            (show i.succAbove k ∈ ({i} : Set _)ᶜ from hne_i)) = k :=
          i.succAbove_right_injective (Classical.choose_spec
            ((Fin.range_succAbove i).ge (show i.succAbove k ∈ ({i} : Set _)ᶜ from hne_i)))
        simp [extCoef, hne_i]
      let a := extCoef i₁ u1; let b := extCoef i₂ u2
      have ha0 : ∀ j, 0 ≤ a j := fun j => by
        dsimp only [a, extCoef]; split_ifs
        · exact le_rfl
        · exact hu1.1 _
      have hb0 : ∀ j, 0 ≤ b j := fun j => by
        dsimp only [b, extCoef]; split_ifs
        · exact le_rfl
        · exact hu2.1 _
      have hdiff_zero : ∑ j : Fin (γ.dim + 1), (a j - b j) • vertexVecR γ j = 0 := by
        dsimp only [a, b]
        simp_rw [sub_smul, Finset.sum_sub_distrib, hext_sum i₁ u1, hext_sum i₂ u2, hx2eq,
          sub_self]
      let t : ℝ := -(a (Fin.last γ.dim) - b (Fin.last γ.dim))
      have hker : ∑ j : Fin (γ.dim + 1),
          ((a j - b j) - t * (coeffSign γ j : ℝ)) • vertexVecR γ j = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
          sum_coeffSign_smul_vertexVecR, smul_zero, sub_zero]
        simpa [sub_smul, Finset.sum_sub_distrib] using hdiff_zero
      have hlast_zero : (a (Fin.last γ.dim) - b (Fin.last γ.dim)) -
          t * (coeffSign γ (Fin.last γ.dim) : ℝ) = 0 := by
        dsimp only [t]; rw [coeffSign_last]; push_cast; ring
      rw [Fin.sum_univ_castSucc, hlast_zero, zero_smul, add_zero] at hker
      have hli := linearIndependent_vertexVecR_succAbove γ (Fin.last γ.dim)
      simp only [Fin.succAbove_last] at hli
      have hrel : ∀ j : Fin (γ.dim + 1), a j - b j = t * (coeffSign γ j : ℝ) := fun j => by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
        · exact sub_eq_zero.mp (linearIndependent_iff'.mp hli Finset.univ _ hker k
            (Finset.mem_univ k))
        · simp [t]
      have ht_le : t ≤ 0 := by
        have h := hrel i₁
        rw [show a i₁ = 0 from dite_eq_left_iff.mpr (fun h => absurd rfl h), zero_sub,
          show (coeffSign γ i₁ : ℝ) = (coeffWeight γ i₁ : ℝ) by simp [coeffSign_def, h1_lt]] at h
        have hw : (0 : ℝ) < coeffWeight γ i₁ := Nat.cast_pos.mpr (coeffWeight_pos γ i₁)
        nlinarith [hb0 i₁]
      have ht_ge : 0 ≤ t := by
        have h := hrel i₂
        rw [show b i₂ = 0 from dite_eq_left_iff.mpr (fun h => absurd rfl h), sub_zero,
          show (coeffSign γ i₂ : ℝ) = (coeffWeight γ i₂ : ℝ) by simp [coeffSign_def, h2_lt]] at h
        have hw : (0 : ℝ) < coeffWeight γ i₂ := Nat.cast_pos.mpr (coeffWeight_pos γ i₂)
        nlinarith [ha0 i₂]
      have ha_i2 : a i₂ = 0 := by
        have h := hrel i₂; rw [le_antisymm ht_le ht_ge, zero_mul,
          show b i₂ = 0 from dite_eq_left_iff.mpr (fun h => absurd rfl h), sub_zero] at h; exact h
      rw [← hext_sum i₁ u1]
      refine Submodule.sum_mem W fun j _ => ?_
      by_cases hj1 : j = i₁
      · subst hj1
        rw [show extCoef j u1 j = 0 from dite_eq_left_iff.mpr (fun h => absurd rfl h), zero_smul]
        exact W.zero_mem
      · by_cases hj2 : j = i₂
        · subst hj2; change a j • vertexVecR γ j ∈ W; rw [ha_i2, zero_smul]; exact W.zero_mem
        · exact Submodule.smul_mem W _
            (Submodule.subset_span (Set.mem_image_of_mem _ (by simp [hj1, hj2])))
    have hW_ne_top : W ≠ ⊤ := fun htop => by
      let T : Finset (Fin (γ.dim + 1)) := ({i₁, i₂} : Finset (Fin (γ.dim + 1)))ᶜ
      have hcard : T.card = γ.dim - 1 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hne]; have := γ.two_le_dim; omega
      let S : Set (Fin γ.dim → ℝ) := vertexVecR γ '' (T : Set (Fin (γ.dim + 1)))
      have hW_eq : W = Submodule.span ℝ S := by
        have hS : ({i₁, i₂} : Set (Fin (γ.dim + 1)))ᶜ = (T : Set (Fin (γ.dim + 1))) := by
          ext x; simp [T]; tauto
        rw [show W = Submodule.span ℝ (vertexVecR γ '' ({i₁, i₂} : Set _ )ᶜ) from rfl, hS]
      have hfr := finrank_span_le_card (R := ℝ) S
      have htop_fr : Module.finrank ℝ W = γ.dim := by
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
      have hcard_S : S.toFinset.card ≤ T.card := by
        have hsub : S.toFinset = T.image (vertexVecR γ) := by ext y; simp [S]
        rw [hsub]; exact Finset.card_image_le
      rw [← hW_eq, htop_fr] at hfr; have := γ.dim_pos; omega
    exact MeasureTheory.measure_mono_null hsubW
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.MeasureSpace.volume W hW_ne_top)
  rw [hcover, MeasureTheory.measureReal_def,
    MeasureTheory.measure_biUnion_finset₀ haedisj (fun i hi => (hmeas i hi).nullMeasurableSet)]
  simp_rw [volume_subSimplex]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity), ← Finset.sum_mul,
    show ∑ i ∈ S_pos, (coeffWeight γ i : ℝ) = (γ.natLength : ℝ) by
      exact_mod_cast sum_coeffWeight_lt_r γ,
    mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_one]

/-! ### 2. Inhomogeneous Hypersurface `f_{HD}(λ)` and Dwork Zeta Series -/

/-- The shift constant `C = (∏ p_i^{p_i}) / (∏ q_j^{q_j})` evaluated in a field `K`. -/
def shiftParamIn (γ : GammaVec) (K : Type*) [Field K] : K :=
  (∏ i, (γ.p i : K) ^ γ.p i) / (∏ j, (γ.q j : K) ^ γ.q j)
/-- Definitional unfolding of `shiftParamIn`. -/
theorem shiftParamIn_def (γ : GammaVec) (K : Type*) [Field K] :
    shiftParamIn γ K = (∏ i, (γ.p i : K) ^ γ.p i) / (∏ j, (γ.q j : K) ^ γ.q j) := by rfl

/-- `shiftParamIn γ K ≠ 0` whenever `(γ.level : K) ≠ 0`. -/
theorem shiftParamIn_ne_zero (γ : GammaVec) {K : Type*} [Field K]
    (hM : (γ.level : K) ≠ 0) : shiftParamIn γ K ≠ 0 := by
  have hp_ne : ∀ i : Fin γ.r, (γ.p i : K) ≠ 0 := fun i hi => by
    obtain ⟨m, hm⟩ := γ.p_dvd_level i; exact hM (by rw [hm, Nat.cast_mul, hi, zero_mul])
  have hq_ne : ∀ j : Fin γ.s, (γ.q j : K) ≠ 0 := fun j hj => by
    obtain ⟨m, hm⟩ := γ.q_dvd_level j; exact hM (by rw [hm, Nat.cast_mul, hj, zero_mul])
  rw [shiftParamIn_def]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp_ne i))
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hq_ne j))

/-- In characteristic zero, `shiftParamIn γ K` equals `((γ.shiftParam : ℚ) : K)`. -/
theorem shiftParamIn_eq_ratCast (γ : GammaVec) (K : Type*) [Field K] [CharZero K] :
    shiftParamIn γ K = ((γ.shiftParam : ℚ) : K) := by
  rw [shiftParamIn_def, γ.shiftParam_def]; push_cast; rfl

/-- Coprimality of `ringChar K` to `γ.level` implies `(γ.level : K) ≠ 0`. -/
theorem natCast_level_ne_zero_of_coprime (γ : GammaVec) (K : Type*) [Field K]
    (hcop : Nat.Coprime (ringChar K) γ.level) : (γ.level : K) ≠ 0 := by
  intro h0
  have hdvd : ringChar K ∣ γ.level := (ringChar.spec K γ.level).mp h0
  have hchar1 : ringChar K = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hc0
  · exact hp.ne_one hchar1
  · rw [hc0] at hchar1; exact one_ne_zero hchar1.symm

/-- The shift constant as a unit of `K` when `(γ.level : K) ≠ 0`. -/
def shiftParamUnit (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0) : Kˣ :=
  Units.mk0 (shiftParamIn γ K) (shiftParamIn_ne_zero γ hM)
/-- Coercion of `shiftParamUnit` to `K`. -/
@[simp] theorem coe_shiftParamUnit (γ : GammaVec) {K : Type*} [Field K]
    (hM : (γ.level : K) ≠ 0) : (shiftParamUnit γ hM : K) = shiftParamIn γ K := by rfl

/-- Drop the `0`-th coordinate of a vector in `Fin γ.dim → ℤ`. -/
def dropZero (γ : GammaVec) (v : Fin γ.dim → ℤ) : Fin (γ.dim - 1) → ℤ :=
  fun k => v ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩
/-- Definitional unfolding of `dropZero`. -/
theorem dropZero_def (γ : GammaVec) (v : Fin γ.dim → ℤ) (k : Fin (γ.dim - 1)) :
    dropZero γ v k = v ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩ := by rfl

/-- `dropZero` is injective on the range of `vertexVec γ`. -/
theorem dropZero_vertexVec_injective (γ : GammaVec) :
    Function.Injective (fun i => dropZero γ (vertexVec γ i)) := by
  intro i j hij; apply vertexVec_injective γ; ext k
  by_cases hk : k.1 = 0
  · rw [show k = ⟨0, γ.dim_pos⟩ from Fin.ext hk, vertexVec_coord_zero, vertexVec_coord_zero]
  · have hpos : 0 < k.1 := Nat.pos_of_ne_zero hk
    have hlt : k.1 - 1 < γ.dim - 1 := by have := k.isLt; omega
    have h := congrArg (fun f : Fin (γ.dim - 1) → ℤ => f ⟨k.1 - 1, hlt⟩) hij
    simp only [dropZero_def] at h
    have hidx : (⟨k.1 - 1 + 1, by have := γ.dim_pos; omega⟩ : Fin γ.dim) = k :=
      Fin.ext (Nat.sub_add_cancel hpos)
    simpa [hidx] using h

/-- Monomial coefficient of the `i`-th term in `f_{HD}(λ)` and `x_0 f_{HD}(λ)`. -/
def termCoeff (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0) (lam : K)
    (i : Fin (γ.dim + 1)) : K :=
  if i.1 < γ.r then 1 else if i.1 < γ.dim then -1 else -(lam * ((shiftParamUnit γ hM)⁻¹ : K))
/-- Definitional unfolding of `termCoeff`. -/
theorem termCoeff_def (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0) (lam : K)
    (i : Fin (γ.dim + 1)) :
    termCoeff γ hM lam i =
      if i.1 < γ.r then 1 else if i.1 < γ.dim then -1
      else -(lam * ((shiftParamUnit γ hM)⁻¹ : K)) := by rfl

/-- When `lam ≠ 0`, every `termCoeff γ hM lam i` is nonzero. -/
theorem termCoeff_ne_zero (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) (i : Fin (γ.dim + 1)) : termCoeff γ hM lam i ≠ 0 := by
  rw [termCoeff_def]; split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero hlam (Units.ne_zero (shiftParamUnit γ hM)⁻¹))

/-- The inhomogeneous hypergeometric Laurent polynomial `f_{HD(λ)}`. -/
noncomputable def fHDLaurent (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    (lam : K) : AddMonoidAlgebra K (Fin (γ.dim - 1) → ℤ) :=
  ∑ i : Fin (γ.dim + 1), AddMonoidAlgebra.single (dropZero γ (vertexVec γ i))
    (termCoeff γ hM lam i)
/-- Definitional unfolding of `fHDLaurent`. -/
theorem fHDLaurent_def (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    (lam : K) :
    fHDLaurent γ hM lam = ∑ i : Fin (γ.dim + 1),
      AddMonoidAlgebra.single (dropZero γ (vertexVec γ i)) (termCoeff γ hM lam i) := by rfl

/-- The `n`-variable Laurent polynomial `x_0 f_{HD(λ)}`. -/
noncomputable def x0FHDLaurent (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    (lam : K) : AddMonoidAlgebra K (Fin γ.dim → ℤ) :=
  ∑ i : Fin (γ.dim + 1), AddMonoidAlgebra.single (vertexVec γ i) (termCoeff γ hM lam i)
/-- Definitional unfolding of `x0FHDLaurent`. -/
theorem x0FHDLaurent_def (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    (lam : K) :
    x0FHDLaurent γ hM lam = ∑ i : Fin (γ.dim + 1),
      AddMonoidAlgebra.single (vertexVec γ i) (termCoeff γ hM lam i) := by rfl

/-- For `lam ≠ 0`, the monomial support of `x_0 f_{HD(λ)}` is `{e_0, ..., e_n}`. -/
theorem support_x0FHDLaurent (γ : GammaVec) {K : Type*} [Field K] (hM : (γ.level : K) ≠ 0)
    {lam : K} (hlam : lam ≠ 0) :
    (x0FHDLaurent γ hM lam).coeff.support = Finset.univ.image (vertexVec γ) := by
  classical
  ext e; rw [x0FHDLaurent_def, AddMonoidAlgebra.coeff_sum, Finsupp.mem_support_iff,
    Finset.mem_image, Finsupp.finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single]
  constructor
  · intro hne; by_contra hnot; push Not at hnot; apply hne
    exact Finset.sum_eq_zero fun i _ =>
      Finsupp.single_eq_of_ne (fun h => hnot i (Finset.mem_univ i) h.symm)
  · rintro ⟨i, _, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp [Finsupp.single_eq_same, termCoeff_ne_zero γ hM hlam i]
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun h => hji (vertexVec_injective γ h.symm))
    · simp

/-- Evaluation of a Laurent polynomial over `K` at `Fin n → Eˣ` along `φ : K →+* E`. -/
noncomputable def evalLaurentHom {K E : Type*} [CommRing K] [CommRing E] (φ : K →+* E)
    {n : ℕ} (f : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Eˣ) : E :=
  f.coeff.sum fun e c => φ c * ∏ k, ((x k ^ e k : Eˣ) : E)
/-- Evaluation of a Laurent polynomial at a torus point `x : Fin n → Kˣ`. -/
noncomputable def evalLaurent {K : Type*} [CommRing K] {n : ℕ}
    (f : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Kˣ) : K :=
  evalLaurentHom (RingHom.id K) f x
/-- Definitional unfolding of `evalLaurentHom`. -/
theorem evalLaurentHom_def {K E : Type*} [CommRing K] [CommRing E] (φ : K →+* E)
    {n : ℕ} (f : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Eˣ) :
    evalLaurentHom φ f x = f.coeff.sum fun e c => φ c * ∏ k, ((x k ^ e k : Eˣ) : E) := by rfl
/-- Definitional unfolding of `evalLaurent`. -/
theorem evalLaurent_def {K : Type*} [CommRing K] {n : ℕ}
    (f : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Kˣ) :
    evalLaurent f x = f.coeff.sum fun e c => c * ∏ k, ((x k ^ e k : Kˣ) : K) := by rfl
/-- `evalLaurentHom` on a single monomial. -/
@[simp] theorem evalLaurentHom_single {K E : Type*} [CommRing K] [CommRing E] (φ : K →+* E)
    {n : ℕ} (e : Fin n → ℤ) (c : K) (x : Fin n → Eˣ) :
    evalLaurentHom φ (AddMonoidAlgebra.single e c) x = φ c * ∏ k, ((x k ^ e k : Eˣ) : E) := by
  rw [evalLaurentHom_def, AddMonoidAlgebra.coeff_single]; exact Finsupp.sum_single_index (by simp)
/-- `evalLaurent` on a single monomial. -/
@[simp] theorem evalLaurent_single {K : Type*} [CommRing K] {n : ℕ}
    (e : Fin n → ℤ) (c : K) (x : Fin n → Kˣ) :
    evalLaurent (AddMonoidAlgebra.single e c) x = c * ∏ k, ((x k ^ e k : Kˣ) : K) :=
  evalLaurentHom_single (RingHom.id K) e c x
/-- `evalLaurentHom` vanishes at `0`. -/
@[simp] theorem evalLaurentHom_zero {K E : Type*} [CommRing K] [CommRing E] (φ : K →+* E)
    {n : ℕ} (x : Fin n → Eˣ) :
    evalLaurentHom φ (0 : AddMonoidAlgebra K (Fin n → ℤ)) x = 0 := by
  rw [evalLaurentHom_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
/-- `evalLaurent` vanishes at `0`. -/
@[simp] theorem evalLaurent_zero {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → Kˣ) :
    evalLaurent (0 : AddMonoidAlgebra K (Fin n → ℤ)) x = 0 :=
  evalLaurentHom_zero (RingHom.id K) x
/-- `evalLaurentHom` preserves addition. -/
@[simp] theorem evalLaurentHom_add {K E : Type*} [CommRing K] [CommRing E] (φ : K →+* E)
    {n : ℕ} (f g : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Eˣ) :
    evalLaurentHom φ (f + g) x = evalLaurentHom φ f x + evalLaurentHom φ g x := by
  rw [evalLaurentHom_def, evalLaurentHom_def, evalLaurentHom_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
/-- `evalLaurent` preserves addition. -/
@[simp] theorem evalLaurent_add {K : Type*} [CommRing K] {n : ℕ}
    (f g : AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Kˣ) :
    evalLaurent (f + g) x = evalLaurent f x + evalLaurent g x :=
  evalLaurentHom_add (RingHom.id K) f g x
/-- `evalLaurent` commutes with finite sums. -/
@[simp] theorem evalLaurent_sum {K ι : Type*} [CommRing K] {n : ℕ}
    (s : Finset ι) (f : ι → AddMonoidAlgebra K (Fin n → ℤ)) (x : Fin n → Kˣ) :
    evalLaurent (∑ i ∈ s, f i) x = ∑ i ∈ s, evalLaurent (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Explicit torus evaluation formula for `fHDLaurent γ hM lam`. -/
theorem evalLaurent_fHDLaurent (γ : GammaVec) {K : Type*} [Field K]
    (hM : (γ.level : K) ≠ 0) (lam : K) (y : Fin (γ.dim - 1) → Kˣ) :
    evalLaurent (fHDLaurent γ hM lam) y =
      1 + (∑ i : Fin (γ.r - 1), (y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K)) -
        (∑ j : Fin (γ.s - 1), (y ⟨γ.r - 1 + j.1,
          by rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K)) -
        lam * ((shiftParamUnit γ hM)⁻¹ : K) *
          ((∏ i : Fin (γ.r - 1), (y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K) ^
              γ.p ⟨i.1, by omega⟩) /
            (∏ j : Fin (γ.s - 1), (y ⟨γ.r - 1 + j.1,
              by rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K) ^
              γ.q ⟨j.1, by omega⟩)) := by
  rw [fHDLaurent_def, evalLaurent_sum]; simp_rw [evalLaurent_single]
  have hdim1 : γ.dim - 1 + 1 = γ.dim := Nat.sub_add_cancel γ.dim_pos
  have hsum_cast := Fintype.sum_equiv (finCongr hdim1).symm
    (fun i : Fin γ.dim => termCoeff γ hM lam i.castSucc *
      ∏ k : Fin (γ.dim - 1), ((y k ^ dropZero γ (vertexVec γ i.castSucc) k : Kˣ) : K))
    (fun m : Fin (γ.dim - 1 + 1) =>
      termCoeff γ hM lam ⟨m.1, by have := m.isLt; omega⟩ *
        ∏ k : Fin (γ.dim - 1),
          ((y k ^ dropZero γ (vertexVec γ ⟨m.1, by have := m.isLt; omega⟩) k : Kˣ) : K))
    (fun _ => rfl)
  rw [Fin.sum_univ_castSucc, hsum_cast, Fin.sum_univ_succ]
  have h0_term : termCoeff γ hM lam ⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩ *
      ∏ k : Fin (γ.dim - 1),
        ((y k ^ dropZero γ (vertexVec γ ⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩) k : Kˣ) : K) =
      1 := by
    have hdz : dropZero γ (vertexVec γ ⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩) = 0 := by
      ext k; rw [dropZero_def]; exact (vertexVec_zero_apply γ _).trans (by simp)
    rw [hdz]; simp [termCoeff_def, γ.hr]
  have hlast_term : termCoeff γ hM lam (Fin.last γ.dim) *
      ∏ k : Fin (γ.dim - 1),
        ((y k ^ dropZero γ (vertexVec γ (Fin.last γ.dim)) k : Kˣ) : K) =
      -(lam * ((shiftParamUnit γ hM)⁻¹ : K) *
        ((∏ i : Fin (γ.r - 1), (y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K) ^
            γ.p ⟨i.1, by omega⟩) /
          (∏ j : Fin (γ.s - 1), (y ⟨γ.r - 1 + j.1,
            by rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K) ^
            γ.q ⟨j.1, by omega⟩))) := by
    have htc : termCoeff γ hM lam (Fin.last γ.dim) =
        -(lam * ((shiftParamUnit γ hM)⁻¹ : K)) := by
      rw [termCoeff_def]; split_ifs with hr hdim
      · exact absurd hr (by simpa using γ.r_le_dim)
      · simp at hdim
      · rfl
    rw [htc, neg_mul]; congr 2
    let eqv := finSumFinEquiv.trans (finCongr γ.r_sub_one_add_s_sub_one_eq_dim_sub_one)
    have hsplit : (∏ p : Fin (γ.r - 1) ⊕ Fin (γ.s - 1),
        ((y (eqv p) ^ dropZero γ (vertexVec γ (Fin.last γ.dim)) (eqv p) : Kˣ) : K)) =
        ∏ k : Fin (γ.dim - 1),
          ((y k ^ dropZero γ (vertexVec γ (Fin.last γ.dim)) k : Kˣ) : K) :=
      Fintype.prod_equiv eqv _ _ fun _ => rfl
    rw [← hsplit, Fintype.prod_sum_type]
    have hnum : (∏ i : Fin (γ.r - 1),
        ((y (eqv (Sum.inl i)) ^
          dropZero γ (vertexVec γ (Fin.last γ.dim)) (eqv (Sum.inl i)) : Kˣ) : K)) =
        ∏ i : Fin (γ.r - 1),
          ((y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K) ^ γ.p ⟨i.1, by omega⟩) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hfin : eqv (Sum.inl i) = ⟨i.1, by have := γ.r_le_dim; omega⟩ := Fin.ext rfl
      rw [hfin, dropZero_def, vertexVec_last_apply]
      simp [show i.1 + 1 < γ.r by have := i.isLt; omega]
    have hden : (∏ j : Fin (γ.s - 1),
        ((y (eqv (Sum.inr j)) ^
          dropZero γ (vertexVec γ (Fin.last γ.dim)) (eqv (Sum.inr j)) : Kˣ) : K)) =
        (∏ j : Fin (γ.s - 1),
          ((y ⟨γ.r - 1 + j.1, by
            rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K) ^
            γ.q ⟨j.1, by omega⟩))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfin : eqv (Sum.inr j) = ⟨γ.r - 1 + j.1, by
          rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ := Fin.ext rfl
      rw [hfin, dropZero_def, vertexVec_last_apply]
      simp [show ¬ (γ.r - 1 + j.1 + 1 < γ.r) by have := γ.hr; omega,
        show γ.r - 1 + j.1 + 1 - γ.r = j.1 by have := γ.hr; omega]
    rw [hnum, hden, ← div_eq_mul_inv]
  have hmid : (∑ m : Fin (γ.dim - 1), termCoeff γ hM lam ⟨m.succ.1, by omega⟩ *
      ∏ k : Fin (γ.dim - 1),
        ((y k ^ dropZero γ (vertexVec γ ⟨m.succ.1, by omega⟩) k : Kˣ) : K)) =
      (∑ i : Fin (γ.r - 1), (y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K)) -
        (∑ j : Fin (γ.s - 1), (y ⟨γ.r - 1 + j.1,
          by rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K)) := by
    have hterm : ∀ m : Fin (γ.dim - 1), termCoeff γ hM lam ⟨m.succ.1, by omega⟩ *
        ∏ k : Fin (γ.dim - 1),
          ((y k ^ dropZero γ (vertexVec γ ⟨m.succ.1, by omega⟩) k : Kˣ) : K) =
        if m.1 < γ.r - 1 then (y m : K) else -(y m : K) := fun m => by
      have hm_lt : m.1 + 1 < γ.dim := by have := m.isLt; omega
      have hprod : (∏ k : Fin (γ.dim - 1),
          ((y k ^ dropZero γ (vertexVec γ ⟨m.succ.1, by omega⟩) k : Kˣ) : K)) = (y m : K) := by
        rw [Finset.prod_eq_single m]
        · rw [dropZero_def, vertexVec_mid_apply γ (by simp) hm_lt]
          simp only [Fin.val_succ, or_true, ↓reduceIte, zpow_one]
        · intro k _ hkm
          rw [dropZero_def, vertexVec_mid_apply γ (by simp) hm_lt]
          have hne : ¬ (k.1 + 1 = 0 ∨ k.1 + 1 = m.succ.1) := by
            intro h; rcases h with h | h
            · omega
            · exact hkm (Fin.ext (by simp at h; omega))
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zpow_zero, Units.val_one]
        · simp
      rw [hprod, termCoeff_def]
      have hlt : (⟨m.succ.1, by omega⟩ : Fin (γ.dim + 1)).1 < γ.dim := hm_lt
      have hlt_r : (⟨m.succ.1, by omega⟩ : Fin (γ.dim + 1)).1 < γ.r ↔ m.1 < γ.r - 1 := by
        simp; omega
      simp only [hlt_r, hlt, ↓reduceIte]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun m _ => hterm m]
    have hsplit := Fintype.sum_equiv
      (finSumFinEquiv.trans (finCongr γ.r_sub_one_add_s_sub_one_eq_dim_sub_one))
      (fun p => match p with
        | Sum.inl i => (y ⟨i.1, by have := γ.r_le_dim; omega⟩ : K)
        | Sum.inr j => -(y ⟨γ.r - 1 + j.1,
            by rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ : K))
      (fun m => if m.1 < γ.r - 1 then (y m : K) else -(y m : K))
      (fun p => by
        rcases p with i | j
        · simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
            Fin.val_castAdd, i.isLt, ↓reduceIte]
          have hfin : (⟨i.1, by have := γ.r_le_dim; omega⟩ : Fin (γ.dim - 1)) =
              Fin.cast γ.r_sub_one_add_s_sub_one_eq_dim_sub_one (Fin.castAdd (γ.s - 1) i) :=
            Fin.ext rfl
          rw [hfin]
        · simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
            Fin.val_natAdd, show ¬ (γ.r - 1 + j.1 < γ.r - 1) by omega, ↓reduceIte]
          have hfin : (⟨γ.r - 1 + j.1, by
              rw [γ.dim_def]; have := j.isLt; have := γ.hr; have := γ.hs; omega⟩ :
                Fin (γ.dim - 1)) =
              Fin.cast γ.r_sub_one_add_s_sub_one_eq_dim_sub_one (Fin.natAdd (γ.r - 1) j) :=
            Fin.ext rfl
          rw [hfin])
    rw [← hsplit, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h0_term, hlast_term, hmid]; ring

/-- `evalLaurent (x0FHDLaurent γ hM lam) x = x_0 * evalLaurent (fHDLaurent γ hM lam) x_rest`. -/
theorem evalLaurent_x0FHDLaurent (γ : GammaVec) {K : Type*} [Field K]
    (hM : (γ.level : K) ≠ 0) (lam : K) (x : Fin γ.dim → Kˣ) :
    evalLaurent (x0FHDLaurent γ hM lam) x =
      (x ⟨0, γ.dim_pos⟩ : K) *
        evalLaurent (fHDLaurent γ hM lam)
          (fun k => x ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩) := by
  rw [x0FHDLaurent_def, fHDLaurent_def, evalLaurent_sum, evalLaurent_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalLaurent_single, evalLaurent_single]
  have hdim1 : γ.dim = (γ.dim - 1) + 1 := (Nat.sub_add_cancel γ.dim_pos).symm
  have hprod := Fintype.prod_equiv (finCongr hdim1)
    (fun k : Fin γ.dim => ((x k ^ vertexVec γ i k : Kˣ) : K))
    (fun m : Fin (γ.dim - 1 + 1) =>
      ((x ⟨m.1, by have := m.isLt; omega⟩ ^
        vertexVec γ i ⟨m.1, by have := m.isLt; omega⟩ : Kˣ) : K))
    (fun _ => rfl)
  rw [hprod, Fin.prod_univ_succ]
  have hfirst : ((x ⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩ ^
      vertexVec γ i ⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩ : Kˣ) : K) =
      (x ⟨0, γ.dim_pos⟩ : K) := by
    have hz : (⟨(0 : Fin (γ.dim - 1 + 1)).1, by omega⟩ : Fin γ.dim) = ⟨0, γ.dim_pos⟩ := rfl
    rw [hz, vertexVec_coord_zero]; simp
  rw [hfirst]
  have hrest : (∏ k : Fin (γ.dim - 1),
      ((x ⟨k.succ.1, by omega⟩ ^ vertexVec γ i ⟨k.succ.1, by omega⟩ : Kˣ) : K)) =
      ∏ k : Fin (γ.dim - 1),
        (((x ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩) ^
          dropZero γ (vertexVec γ i) k : Kˣ) : K) :=
    Finset.prod_congr rfl fun _ _ => rfl
  rw [hrest]; ring

/-- Torus evaluation of `f_{HD}(λ)` for `[3, -1, -1, -1]` matches
`1 - y_0 - y_1 - λ / (27 y_0 y_1)`. -/
theorem evalLaurent_fHDLaurent_gammaVec3111 {K : Type*} [Field K]
    (hM : (gammaVec3111.level : K) ≠ 0) (lam : K) (y : Fin 2 → Kˣ) :
    evalLaurent (fHDLaurent gammaVec3111 hM lam) y =
      1 - (y 0 : K) - (y 1 : K) - lam / (27 * (y 0 : K) * (y 1 : K)) := by
  have hC : (shiftParamUnit gammaVec3111 hM : K) = 27 := by
    rw [coe_shiftParamUnit, shiftParamIn_def]
    change (∏ i : Fin 1, (((![3] : Fin 1 → ℕ) i : K) ^ (![3] : Fin 1 → ℕ) i)) /
      (∏ j : Fin 3, (((![1, 1, 1] : Fin 3 → ℕ) j : K) ^ (![1, 1, 1] : Fin 3 → ℕ) j)) = 27
    rw [Fin.prod_univ_one, Fin.prod_univ_three]; norm_num
  have hr1 : gammaVec3111.r = 1 := rfl
  have hd3 : gammaVec3111.dim = 3 := rfl
  have hd_sub : gammaVec3111.dim - 1 = 2 := rfl
  have hd_add : gammaVec3111.dim + 1 = 4 := rfl
  have hprod2 : ∀ g : Fin (gammaVec3111.dim - 1) → K,
      (∏ k : Fin (gammaVec3111.dim - 1), g k) = g ⟨0, by rw [hd_sub]; omega⟩ *
        g ⟨1, by rw [hd_sub]; omega⟩ := fun g => by
    have heq := Fintype.prod_equiv (finCongr hd_sub)
      g (fun k : Fin 2 => g (Fin.cast hd_sub.symm k)) (fun _ => rfl)
    rw [heq, Fin.prod_univ_two]; rfl
  have hev : evalLaurent (fHDLaurent gammaVec3111 hM lam) (y ∘ Fin.cast hd_sub) =
      1 - (y 0 : K) - (y 1 : K) - lam / (27 * (y 0 : K) * (y 1 : K)) := by
    rw [fHDLaurent_def, evalLaurent_sum]; simp_rw [evalLaurent_single]
    have hsum4 := Fintype.sum_equiv (finCongr hd_add)
      (fun i : Fin (gammaVec3111.dim + 1) => termCoeff gammaVec3111 hM lam i *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 i) k : Kˣ) : K))
      (fun i : Fin 4 => termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm i) *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm i)) k : Kˣ) : K))
      (fun _ => rfl)
    rw [hsum4, Fin.sum_univ_four]
    have ht0 : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 0) *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 0)) k : Kˣ) : K) =
        1 := by
      have htc : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 0) = 1 := by
        rw [termCoeff_def]; simp [hr1]
      have h0 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 0))
          ⟨0, by rw [hd_sub]; omega⟩ = 0 := by
        rw [dropZero_def, vertexVec_def]; rfl
      have h1 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 0))
          ⟨1, by rw [hd_sub]; omega⟩ = 0 := by
        rw [dropZero_def, vertexVec_def]; rfl
      rw [htc, one_mul, hprod2, h0, h1]; simp
    have ht1 : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 1) *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 1)) k : Kˣ) : K) =
        -(y 0 : K) := by
      have htc : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 1) = -1 := by
        rw [termCoeff_def]; simp [hr1, hd3]
      have h0 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 1))
          ⟨0, by rw [hd_sub]; omega⟩ = 1 := by
        rw [dropZero_def, vertexVec_def]; rfl
      have h1 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 1))
          ⟨1, by rw [hd_sub]; omega⟩ = 0 := by
        rw [dropZero_def, vertexVec_def]; rfl
      rw [htc, hprod2, h0, h1]; simp
    have ht2 : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 2) *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 2)) k : Kˣ) : K) =
        -(y 1 : K) := by
      have htc : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 2) = -1 := by
        rw [termCoeff_def]; simp [hr1, hd3]
      have h0 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 2))
          ⟨0, by rw [hd_sub]; omega⟩ = 0 := by
        rw [dropZero_def, vertexVec_def]; rfl
      have h1 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 2))
          ⟨1, by rw [hd_sub]; omega⟩ = 1 := by
        rw [dropZero_def, vertexVec_def]; rfl
      rw [htc, hprod2, h0, h1]; simp
    have ht3 : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 3) *
        ∏ k : Fin (gammaVec3111.dim - 1),
          (((y ∘ Fin.cast hd_sub) k ^
            dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 3)) k : Kˣ) : K) =
        -(lam / (27 * (y 0 : K) * (y 1 : K))) := by
      have htc : termCoeff gammaVec3111 hM lam (Fin.cast hd_add.symm 3) = -(lam * (27 : K)⁻¹) := by
        rw [termCoeff_def]
        split_ifs with h1 h2
        · exfalso; change (3 : ℕ) < 1 at h1; omega
        · exfalso; change (3 : ℕ) < 3 at h2; omega
        · rw [hC]
      have h0 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 3))
          ⟨0, by rw [hd_sub]; omega⟩ = -1 := by
        rw [dropZero_def, vertexVec_def]; rfl
      have h1 : dropZero gammaVec3111 (vertexVec gammaVec3111 (Fin.cast hd_add.symm 3))
          ⟨1, by rw [hd_sub]; omega⟩ = -1 := by
        rw [dropZero_def, vertexVec_def]; rfl
      rw [htc, hprod2, h0, h1]
      simp only [Function.comp_apply, zpow_neg_one, Units.val_inv_eq_inv_val]
      change -(lam * (27 : K)⁻¹) * ((y 0 : K)⁻¹ * (y 1 : K)⁻¹) = _
      ring
    rw [ht0, ht1, ht2, ht3]; ring
  exact hev

/-- Exponential sum of a Laurent polynomial `f` over a finite field extension `E / F`. -/
noncomputable def expSumExt (F E : Type*) [Field F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] {n : ℕ} (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) : ℂ :=
  ∑ x : Fin n → Eˣ, ψ (Algebra.trace F E (evalLaurentHom (algebraMap F E) f x))
/-- Definitional unfolding of `expSumExt`. -/
theorem expSumExt_def (F E : Type*) [Field F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] {n : ℕ} (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) :
    expSumExt F E f ψ =
      ∑ x : Fin n → Eˣ, ψ (Algebra.trace F E (evalLaurentHom (algebraMap F E) f x)) := by rfl

/-- `expSumExt` is invariant under `F`-algebra isomorphisms of the extension `E`. -/
theorem expSumExt_congr_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Fintype E₁]
    [DecidableEq E₁] [Field E₂] [Fintype E₂] [DecidableEq E₂] [Algebra F E₁] [Algebra F E₂]
    (e : E₁ ≃ₐ[F] E₂) {n : ℕ} (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) :
    expSumExt F E₁ f ψ = expSumExt F E₂ f ψ := by
  rw [expSumExt_def, expSumExt_def]
  let eqv : (Fin n → E₁ˣ) ≃ (Fin n → E₂ˣ) :=
    Equiv.piCongrRight fun _ => Units.mapEquiv e.toMulEquiv
  refine Fintype.sum_equiv eqv _ _ fun x => ?_
  have heval : evalLaurentHom (algebraMap F E₂) f (eqv x) =
      e (evalLaurentHom (algebraMap F E₁) f x) := by
    rw [evalLaurentHom_def, evalLaurentHom_def, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, e.commutes, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp [eqv, Units.mapEquiv, Units.coe_map])
  rw [heval, Algebra.trace_eq_of_algEquiv e]

/-- The character sum `S_r(f; F_q)` over the degree-`r` extension `𝔽_{q^r}` (`0` when `r = 0`). -/
noncomputable def expSumF (F : Type*) [Field F] [Finite F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) (r : ℕ) : ℂ :=
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  match r with
  | 0 => 0
  | m + 1 =>
    let _ : Fintype (FiniteField.Extension F (ringChar F) (m + 1)) := Fintype.ofFinite _
    let _ : DecidableEq (FiniteField.Extension F (ringChar F) (m + 1)) := Classical.decEq _
    expSumExt F (FiniteField.Extension F (ringChar F) (m + 1)) f ψ

/-- `expSumF` at `r = 0` is `0`. -/
@[simp] theorem expSumF_zero (F : Type*) [Field F] [Finite F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) : expSumF F f ψ 0 = 0 := by rfl

/-- Extension-model invariance: for any extension `E / F` of degree `r > 0`,
`expSumExt F E f ψ = expSumF F f ψ r`. -/
theorem expSumExt_eq_expSumF (F E : Type*) [Field F] [Finite F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] {n : ℕ} (f : AddMonoidAlgebra F (Fin n → ℤ))
    (ψ : AddChar F ℂ) {r : ℕ} (hr : 0 < r) (hdeg : Module.finrank F E = r) :
    expSumExt F E f ψ = expSumF F f ψ r := by
  rcases r with _ | m; · omega
  let _ : CharP F (ringChar F) := ringChar.charP F
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  let _ : Fintype (FiniteField.Extension F (ringChar F) (m + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (FiniteField.Extension F (ringChar F) (m + 1)) := Classical.decEq _
  exact expSumExt_congr_algEquiv
    (FiniteField.algEquivExtension F (ringChar F) (m + 1) E hdeg) f ψ

/-- At `r = 1`, `expSumF F f ψ 1` equals `expSumExt F F f ψ`. -/
@[simp] theorem expSumF_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) :
    expSumF F f ψ 1 = expSumExt F F f ψ :=
  (expSumExt_eq_expSumF F F f ψ one_pos (Module.finrank_self F)).symm

/-- Dwork zeta series `Z_q(f; T) = exp((-1)^{n-1} ∑_{r ≥ 1} S_r(f; F_q) T^r / r) ∈ ℂ⟦T⟧`. -/
noncomputable def dworkZeta (F : Type*) [Field F] [Finite F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (PowerSeries.mk fun r =>
    if r = 0 then 0 else ((-1 : ℂ) ^ ((n : ℤ) - 1) * (r : ℂ)⁻¹) * expSumF F f ψ r)

/-- Definitional unfolding of `dworkZeta`. -/
theorem dworkZeta_def (F : Type*) [Field F] [Finite F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) :
    dworkZeta F f ψ = (PowerSeries.exp ℂ).subst (PowerSeries.mk fun r =>
      if r = 0 then 0 else ((-1 : ℂ) ^ ((n : ℤ) - 1) * (r : ℂ)⁻¹) * expSumF F f ψ r) := by rfl

/-- The constant coefficient of `dworkZeta` is `1`. -/
@[simp] theorem constantCoeff_dworkZeta (F : Type*) [Field F] [Finite F] {n : ℕ}
    (f : AddMonoidAlgebra F (Fin n → ℤ)) (ψ : AddChar F ℂ) :
    PowerSeries.constantCoeff (dworkZeta F f ψ) = 1 := by
  have ha : (PowerSeries.mk fun r =>
      if r = 0 then 0 else ((-1 : ℂ) ^ ((n : ℤ) - 1) * (r : ℂ)⁻¹) * expSumF F f ψ r).constantCoeff =
      0 := by
    rw [PowerSeries.constantCoeff_mk]; rfl
  rw [dworkZeta_def, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha]
  simp [PowerSeries.constantCoeff_exp]

/-- Character-sum point-counting identity: `(1/q) ∑_{x₀ ∈ F, y ∈ (Fˣ)^{n-1}} ψ(x₀ f_{HD}(y))`
equals the number of torus zeros `f_{HD}(y) = 0`. -/
theorem card_torusZeros_fHDLaurent_eq_sum_addChar (γ : GammaVec) {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hM : (γ.level : F) ≠ 0) (lam : F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ((Finset.univ.filter (fun y : Fin (γ.dim - 1) → Fˣ =>
        evalLaurent (fHDLaurent γ hM lam) y = 0)).card : ℂ) =
      (Fintype.card F : ℂ)⁻¹ *
        ∑ x₀ : F, ∑ y : Fin (γ.dim - 1) → Fˣ, ψ (x₀ * evalLaurent (fHDLaurent γ hM lam) y) := by
  have hinner : ∀ a : F, (∑ x₀ : F, ψ (x₀ * a)) = if a = 0 then (Fintype.card F : ℂ) else 0 :=
    fun a => by
      by_cases ha : a = 0
      · subst ha; simp
      · simp only [ha, ↓reduceIte]
        exact (Fintype.sum_equiv (Equiv.mulRight₀ a ha) (fun x₀ => ψ (x₀ * a))
          (fun x₀ => ψ x₀) (fun _ => rfl)).trans (AddChar.sum_eq_zero_of_ne_one hψ)
  rw [Finset.sum_comm]; simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ (Fintype.card F : ℂ),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Decomposition of `∑_{x₀ ∈ F, y ∈ (Fˣ)^{n-1}} ψ(x₀ f_{HD}(y))` into the `x₀ = 0` term
`(q - 1)^{n-1}` plus the `n`-torus exponential sum `expSumExt F F (x0FHDLaurent) ψ`. -/
theorem sum_addChar_x0_mul_fHDLaurent (γ : GammaVec) {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hM : (γ.level : F) ≠ 0) (lam : F) (ψ : AddChar F ℂ) :
    (∑ x₀ : F, ∑ y : Fin (γ.dim - 1) → Fˣ, ψ (x₀ * evalLaurent (fHDLaurent γ hM lam) y)) =
      (Fintype.card Fˣ : ℂ) ^ (γ.dim - 1) + expSumExt F F (x0FHDLaurent γ hM lam) ψ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  have hz : ∑ y : Fin (γ.dim - 1) → Fˣ, ψ ((0 : F) * evalLaurent (fHDLaurent γ hM lam) y) =
      (Fintype.card Fˣ : ℂ) ^ (γ.dim - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hz]; congr 1; rw [expSumExt_def]
  let eqv : (Fˣ × (Fin (γ.dim - 1) → Fˣ)) ≃ (Fin γ.dim → Fˣ) :=
    { toFun := fun ⟨u, y⟩ k => if hk : k.1 = 0 then u else y ⟨k.1 - 1, by have := k.isLt; omega⟩
      invFun := fun x => (x ⟨0, γ.dim_pos⟩,
        fun k => x ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩)
      left_inv := fun ⟨u, y⟩ => Prod.ext (by simp) (funext fun k => by simp)
      right_inv := fun x => funext fun k => by
        by_cases hk : k.1 = 0
        · simp [hk, show (⟨0, γ.dim_pos⟩ : Fin γ.dim) = k from Fin.ext hk.symm]
        · simp [hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] }
  have hsum_erase : (∑ x₀ ∈ Finset.univ.erase (0 : F),
      ∑ y : Fin (γ.dim - 1) → Fˣ, ψ (x₀ * evalLaurent (fHDLaurent γ hM lam) y)) =
      ∑ p : Fˣ × (Fin (γ.dim - 1) → Fˣ),
        ψ ((p.1 : F) * evalLaurent (fHDLaurent γ hM lam) p.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_bij (fun x₀ hx => Units.mk0 x₀ (Finset.mem_erase.mp hx).1)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Units.ext_iff.mp h)
      (fun u _ => ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_erase]
  refine Fintype.sum_equiv eqv _ _ fun ⟨u, y⟩ => ?_
  have heval : Algebra.trace F F (evalLaurentHom (algebraMap F F) (x0FHDLaurent γ hM lam)
      (eqv (u, y))) = (u : F) * evalLaurent (fHDLaurent γ hM lam) y := by
    rw [Algebra.trace_self]
    change evalLaurent (x0FHDLaurent γ hM lam) (eqv (u, y)) = _
    rw [evalLaurent_x0FHDLaurent]
    have h0 : eqv (u, y) ⟨0, γ.dim_pos⟩ = u := by simp [eqv]
    have hrest : (fun k : Fin (γ.dim - 1) =>
        eqv (u, y) ⟨k.1 + 1, by have := k.isLt; have := γ.dim_pos; omega⟩) = y := by
      ext k; simp [eqv]
    rw [h0, hrest]
  rw [heval]

end Papers.arxiv_2404_02834
