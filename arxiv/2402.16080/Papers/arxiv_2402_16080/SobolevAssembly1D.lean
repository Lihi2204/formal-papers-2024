module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16080.ProblemAndMethods
public import Papers.arxiv_2402_16080.UniformMesh1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Sobolev `H¹₀(0, 1)` Assembly of 1D Linear Finite Element Matrices

Connects the continuous Sobolev bilinear forms `ellipticStiffnessBilinOne`,
`ellipticMassBilin`, `jumpPenaltyForm`, and `scaledJumpPenaltyForm` on
`TauCeti.W1p0 volume unitIntervalOpens 2` (`H¹₀(0, 1)`) to the uniform `P₁` matrix constructions
`stiffnessMatrix1D`, `massMatrix1D`, `jumpPenaltyMatrix1D`, and `scaledJumpPenaltyMatrix1D`
(`\label{sec:GalerkinFEM}`–`\label{sec:ana}`, `\eqref{eq:kms1d}`) of `arXiv:2402.16080v1`.

## Main declarations

* `Papers.arxiv_2402_16080.hatBasisWeakDeriv1D`, `Papers.arxiv_2402_16080.hatBasis1DW1p0`,
  `Papers.arxiv_2402_16080.hatBasis1DW1p0_value_ae`,
  `Papers.arxiv_2402_16080.hatBasis1DW1p0_gradient_ae`: lifting of the 1D `P₁` hat basis
  functions `hatBasis1D N k` into `TauCeti.W1p0 volume unitIntervalOpens 2` (`H¹₀(0, 1)`).
* `Papers.arxiv_2402_16080.galerkinStiffness_hatBasis1DW1p0_eq_stiffnessMatrix1D`,
  `Papers.arxiv_2402_16080.gramMass_hatBasis1DW1p0_eq_massMatrix1D`,
  `Papers.arxiv_2402_16080.galerkinStiffness_mass_hatBasis1DW1p0_eq_massMatrix1D`,
  `Papers.arxiv_2402_16080.hatBasis1DW1p0_linearIndependent`: exact Sobolev assembly of `K` and
  `M` via `Matrix.galerkinStiffness` / `Matrix.gramMass` and linear independence of the basis.
* `Papers.arxiv_2402_16080.hatSpan1D`, `Papers.arxiv_2402_16080.elemGrad1D`,
  `Papers.arxiv_2402_16080.jumpPenaltyBilin1D`,
  `Papers.arxiv_2402_16080.scaledJumpPenaltyBilin1D`,
  `Papers.arxiv_2402_16080.galerkinStiffness_jumpPenaltyBilin1D_eq`,
  `Papers.arxiv_2402_16080.galerkinStiffness_scaledJumpPenaltyBilin1D_eq`: faithful 1D
  interface normal-derivative jump penalty bilinear forms `s` and `s_g` on `V^h₁ ⊆ H¹₀(0, 1)`
  assembling `jumpPenaltyMatrix1D N` and `scaledJumpPenaltyMatrix1D N`.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{sec:GalerkinFEM}`, `\label{sec:ana}` (`\eqref{eq:kms1d}`): `hatBasis1DW1p0`,
    `galerkinStiffness_hatBasis1DW1p0_eq_stiffnessMatrix1D`,
    `galerkinStiffness_mass_hatBasis1DW1p0_eq_massMatrix1D`, `hatBasis1DW1p0_linearIndependent`.
  * `\label{sec:softFEM}`, `\label{sec:geneSoftFEM}` (`\eqref{eq:bfs}`,
    `\eqref{eq:bilinearOfGeneSoftFEM}`): `hatSpan1D`, `elemGrad1D`, `jumpPenaltyBilin1D`,
    `scaledJumpPenaltyBilin1D`, `jumpPenaltyBilin1D_eq_jumpPenaltyForm`,
    `scaledJumpPenaltyBilin1D_eq_scaledJumpPenaltyForm`,
    `galerkinStiffness_jumpPenaltyBilin1D_eq`, `galerkinStiffness_scaledJumpPenaltyBilin1D_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2402_16080

/-! ### 1. Lifting of `P₁` Hat Basis Functions into `H¹₀(0, 1)` -/

section HatBasisSobolev

/-- Piecewise-constant weak derivative of `hatBasis1D N k` on `(0, 1)`, equal to
`hatBasisDeriv1D N k r` on each open cell `(r / N, (r + 1) / N)`. -/
noncomputable def hatBasisWeakDeriv1D (N : ℕ) (k : Fin (N - 1)) (x : ℝ) : ℝ :=
  ∑ r : Fin N, Set.indicator (Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
    (fun _ ↦ hatBasisDeriv1D N k r) x

/-- Definitional unfolding of `hatBasisWeakDeriv1D`. -/
theorem hatBasisWeakDeriv1D_def (N : ℕ) (k : Fin (N - 1)) (x : ℝ) :
    hatBasisWeakDeriv1D N k x =
      ∑ r : Fin N, Set.indicator (Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
        (fun _ ↦ hatBasisDeriv1D N k r) x := by
  rfl

private lemma hatBasisWeakDeriv1D_eq_on_cell {N : ℕ} (k : Fin (N - 1)) (r : Fin N)
    {x : ℝ} (hx0 : (r.1 : ℝ) / (N : ℝ) < x)
    (hx1 : x < ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :
    hatBasisWeakDeriv1D N k x = hatBasisDeriv1D N k r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra h
    have h0 : (N : ℝ) ≤ 0 := not_lt.mp h
    have hle : ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (r.1 : ℝ) / (N : ℝ) := by
      have hN0 : (N : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg N)
      simp [hN0]
    linarith
  have hmem : x ∈ Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := ⟨hx0, hx1⟩
  rw [hatBasisWeakDeriv1D_def, Finset.sum_eq_single r]
  · rw [Set.indicator_of_mem hmem]
  · intro s _ hsr
    refine Set.indicator_of_notMem ?_ _
    intro hs_mem
    have hs_val : s.1 ≠ r.1 := Fin.val_ne_of_ne hsr
    rcases lt_or_gt_of_ne hs_val with hlt | hgt
    · have hle : ((s.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (r.1 : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN_pos.le
      linarith [hs_mem.2]
    · have hle : ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (s.1 : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hN_pos.le
      linarith [hs_mem.1]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma hatBasis1D_lipschitzWith (N : ℕ) (k : Fin (N - 1)) :
    LipschitzWith N (hatBasis1D N k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, hatBasis1D_def, hatBasis1D_def]
  let c : ℝ := (k.1 + 1 : ℝ) / (N : ℝ)
  have h1 : |max (0 : ℝ) (1 - |x - c| * (N : ℝ)) - max 0 (1 - |y - c| * (N : ℝ))| ≤
      |(1 - |x - c| * (N : ℝ)) - (1 - |y - c| * (N : ℝ))| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs (1 - |x - c| * (N : ℝ)) (1 - |y - c| * (N : ℝ)) 0
  have h2 : |(1 - |x - c| * (N : ℝ)) - (1 - |y - c| * (N : ℝ))| =
      (N : ℝ) * |(|x - c| - |y - c|)| := by
    have hrew : (1 - |x - c| * (N : ℝ)) - (1 - |y - c| * (N : ℝ)) =
        -(N : ℝ) * (|x - c| - |y - c|) := by ring
    rw [hrew, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
  have h3 : |(|x - c| - |y - c|)| ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  calc |max (0 : ℝ) (1 - |x - c| * (N : ℝ)) - max 0 (1 - |y - c| * (N : ℝ))|
      ≤ |(1 - |x - c| * (N : ℝ)) - (1 - |y - c| * (N : ℝ))| := h1
    _ = (N : ℝ) * |(|x - c| - |y - c|)| := h2
    _ ≤ (N : ℝ) * |x - y| := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)

private lemma hatBasis1D_ae_hasFDerivAt {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) :
    ∀ᵐ x ∂volume, x ∈ (unitIntervalOpens : Set ℝ) →
      HasFDerivAt (hatBasis1D N k)
        (hatBasisWeakDeriv1D N k x • ContinuousLinearMap.id ℝ ℝ) x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let nodes : Set ℝ :=
    {(k.1 : ℝ) / (N : ℝ), ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ), ((k.1 + 2 : ℕ) : ℝ) / (N : ℝ)}
  have hzero : volume nodes = 0 :=
    (Set.Finite.insert _ (Set.Finite.insert _ (finite_singleton _))).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx_not _
  have hnx0 : x ≠ (k.1 : ℝ) / (N : ℝ) := fun h ↦ hx_not (by simp [nodes, h])
  have hnx1 : x ≠ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := fun h ↦ hx_not (by simp [nodes, h])
  have hnx2 : x ≠ ((k.1 + 2 : ℕ) : ℝ) / (N : ℝ) := fun h ↦ hx_not (by simp [nodes, h])
  rcases lt_or_gt_of_ne hnx0 with hlt0 | hgt0
  · have hopen : IsOpen (Iio ((k.1 : ℝ) / (N : ℝ))) := isOpen_Iio
    have hev : hatBasis1D N k =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt0] with y hy
      rw [hatBasis1D_def, max_eq_left_iff, sub_nonpos]
      have hyN : y * (N : ℝ) < (k.1 : ℝ) := (lt_div_iff₀ hN_pos).mp hy
      have hsub_nonpos : y - ((k.1 + 1 : ℝ) / (N : ℝ)) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hN_pos]; linarith
      rw [abs_of_nonpos hsub_nonpos]
      have hprod : -(y - (k.1 + 1 : ℝ) / (N : ℝ)) * (N : ℝ) = (k.1 : ℝ) + 1 - y * (N : ℝ) := by
        field_simp [hN_pos.ne']; ring
      linarith
    have hwd : hatBasisWeakDeriv1D N k x = 0 := by
      rw [hatBasisWeakDeriv1D_def, Finset.sum_eq_zero]
      intro r _
      by_cases hmem : x ∈ Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))
      · rw [Set.indicator_of_mem hmem, hatBasisDeriv1D_def]
        have hrlt : r.1 < k.1 := by
          by_contra hge
          have hle : (k.1 : ℝ) / (N : ℝ) ≤ (r.1 : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp hge) hN_pos.le
          linarith [hmem.1]
        simp [show r.1 ≠ k.1 by omega, show r.1 ≠ k.1 + 1 by omega]
      · exact Set.indicator_of_notMem hmem _
    rw [hwd, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hnx1 with hlt1 | hgt1
    · let r0 : Fin N := ⟨k.1, by omega⟩
      have hopen : IsOpen (Ioo ((k.1 : ℝ) / (N : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))) :=
        isOpen_Ioo
      have hev : hatBasis1D N k =ᶠ[nhds x] fun y ↦ (N : ℝ) * y - (k.1 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hgt0, hlt1⟩] with y hy
        have hy_gt : (k.1 : ℝ) < y * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hy.1
        have hy_lt : y * (N : ℝ) < (k.1 : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hN_pos).mp hy.2
        rw [hatBasis1D_def]
        have hsub_nonpos : y - ((k.1 + 1 : ℝ) / (N : ℝ)) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hN_pos]; linarith
        rw [abs_of_nonpos hsub_nonpos]
        have hrew : 1 - -(y - (k.1 + 1 : ℝ) / (N : ℝ)) * (N : ℝ) = (N : ℝ) * y - (k.1 : ℝ) := by
          field_simp [hN_pos.ne']; ring
        rw [hrew, max_eq_right (by linarith)]
      have hwd : hatBasisWeakDeriv1D N k x = (N : ℝ) := by
        have hcell := hatBasisWeakDeriv1D_eq_on_cell k r0 hgt0 hlt1
        simpa [r0, hatBasisDeriv1D_def] using hcell
      rw [hwd]
      have hd : HasDerivAt (fun y : ℝ ↦ (N : ℝ) * y - (k.1 : ℝ)) (N : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul (N : ℝ)).sub_const (k.1 : ℝ)
      have hfd : HasFDerivAt (fun y : ℝ ↦ (N : ℝ) * y - (k.1 : ℝ))
          ((N : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
        convert hd.hasFDerivAt using 1
        ext; simp [mul_comm]
      exact hfd.congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne hnx2 with hlt2 | hgt2
      · let r1 : Fin N := ⟨k.1 + 1, by omega⟩
        have hopen :
            IsOpen (Ioo (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) (((k.1 + 2 : ℕ) : ℝ) / (N : ℝ))) :=
          isOpen_Ioo
        have hev : hatBasis1D N k =ᶠ[nhds x] fun y ↦ (k.1 : ℝ) + 2 - (N : ℝ) * y := by
          filter_upwards [hopen.mem_nhds ⟨hgt1, hlt2⟩] with y hy
          have hy_gt : (k.1 : ℝ) + 1 < y * (N : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hN_pos).mp hy.1
          have hy_lt : y * (N : ℝ) < (k.1 : ℝ) + 2 := by
            simpa [Nat.cast_add] using (lt_div_iff₀ hN_pos).mp hy.2
          rw [hatBasis1D_def]
          have hsub_nonneg : 0 ≤ y - ((k.1 + 1 : ℝ) / (N : ℝ)) := by
            rw [sub_nonneg, div_le_iff₀ hN_pos]; linarith
          rw [abs_of_nonneg hsub_nonneg]
          have hrew : 1 - (y - (k.1 + 1 : ℝ) / (N : ℝ)) * (N : ℝ) =
              (k.1 : ℝ) + 2 - (N : ℝ) * y := by
            field_simp [hN_pos.ne']; ring
          rw [hrew, max_eq_right (by linarith)]
        have hwd : hatBasisWeakDeriv1D N k x = -(N : ℝ) := by
          have hcell := hatBasisWeakDeriv1D_eq_on_cell k r1 hgt1 hlt2
          simpa [r1, hatBasisDeriv1D_def, show k.1 + 1 ≠ k.1 by omega] using hcell
        rw [hwd]
        have hd : HasDerivAt (fun y : ℝ ↦ (k.1 : ℝ) + 2 - (N : ℝ) * y) (-(N : ℝ)) x := by
          simpa using ((hasDerivAt_id x).const_mul (N : ℝ)).const_sub ((k.1 : ℝ) + 2)
        have hfd : HasFDerivAt (fun y : ℝ ↦ (k.1 : ℝ) + 2 - (N : ℝ) * y)
            ((-(N : ℝ)) • ContinuousLinearMap.id ℝ ℝ) x := by
          convert hd.hasFDerivAt using 1
          ext; simp [mul_comm]
        exact hfd.congr_of_eventuallyEq hev
      · have hopen : IsOpen (Ioi (((k.1 + 2 : ℕ) : ℝ) / (N : ℝ))) := isOpen_Ioi
        have hev : hatBasis1D N k =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hgt2] with y hy
          rw [hatBasis1D_def, max_eq_left_iff, sub_nonpos]
          have hyN : (k.1 : ℝ) + 2 < y * (N : ℝ) := by
            simpa [Nat.cast_add] using (div_lt_iff₀ hN_pos).mp hy
          have hsub_nonneg : 0 ≤ y - ((k.1 + 1 : ℝ) / (N : ℝ)) := by
            rw [sub_nonneg, div_le_iff₀ hN_pos]; linarith
          rw [abs_of_nonneg hsub_nonneg]
          have hprod : (y - (k.1 + 1 : ℝ) / (N : ℝ)) * (N : ℝ) = y * (N : ℝ) - ((k.1 : ℝ) + 1) := by
            field_simp [hN_pos.ne']
          linarith
        have hwd : hatBasisWeakDeriv1D N k x = 0 := by
          rw [hatBasisWeakDeriv1D_def, Finset.sum_eq_zero]
          intro r _
          by_cases hmem : x ∈ Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))
          · rw [Set.indicator_of_mem hmem, hatBasisDeriv1D_def]
            have hrgt : k.1 + 2 ≤ r.1 := by
              by_contra hlt
              have hle : ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((k.1 + 2 : ℕ) : ℝ) / (N : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast not_le.mp hlt) hN_pos.le
              linarith [hmem.2]
            simp [show r.1 ≠ k.1 by omega, show r.1 ≠ k.1 + 1 by omega]
          · exact Set.indicator_of_notMem hmem _
        rw [hwd, zero_smul]
        exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev

private lemma exists_hatBasis1DW1p0 {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) :
    ∃ u : TauCeti.W1p0 volume unitIntervalOpens 2,
      TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ioo 0 1)] hatBasis1D N k ∧
      TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (Ioo 0 1)] hatBasisWeakDeriv1D N k := by
  have hlip : LipschitzWith N (hatBasis1D N k) := hatBasis1D_lipschitzWith N k
  have hloc : LocallyLipschitzOn (unitIntervalOpens : Set ℝ) (hatBasis1D N k) :=
    hlip.locallyLipschitz.locallyLipschitzOn
  let D : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ hatBasisWeakDeriv1D N k x • ContinuousLinearMap.id ℝ ℝ
  have hweak : TauCeti.HasWeakFDerivOn volume unitIntervalOpens (hatBasis1D N k) D :=
    hloc.hasWeakFDerivOn (hatBasis1D_ae_hasFDerivAt hN k)
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) := ⟨by simp⟩
  have hu_mem : MemLp (hatBasis1D N k) 2 (volume.restrict unitIntervalOpens) := by
    refine MemLp.of_bound hlip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, hatBasis1D_def]
    have h0 : 0 ≤ max 0 (1 - |x - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ)) := le_max_left _ _
    have h1 : max 0 (1 - |x - ((k.1 + 1 : ℝ) / (N : ℝ))| * (N : ℝ)) ≤ 1 := by
      refine max_le (by norm_num) ?_
      linarith [mul_nonneg (abs_nonneg (x - ((k.1 + 1 : ℝ) / (N : ℝ)))) (Nat.cast_nonneg N)]
    rwa [abs_of_nonneg h0]
  have hD_meas : Measurable D := by
    have hwd_meas : Measurable (hatBasisWeakDeriv1D N k) := by
      rw [funext (hatBasisWeakDeriv1D_def N k)]
      refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
      exact measurable_const.indicator measurableSet_Ioo
    exact hwd_meas.smul measurable_const
  have hD_mem : MemLp D 2 (volume.restrict unitIntervalOpens) := by
    refine MemLp.of_bound hD_meas.aestronglyMeasurable (N : ℝ) (ae_of_all _ fun x ↦ ?_)
    have hx_le : |hatBasisWeakDeriv1D N k x| ≤ (N : ℝ) := by
      rw [hatBasisWeakDeriv1D_def]
      by_cases hex : ∃ r : Fin N,
          x ∈ Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))
      · rcases hex with ⟨r, hr⟩
        have hcell := hatBasisWeakDeriv1D_eq_on_cell k r hr.1 hr.2
        rw [← hatBasisWeakDeriv1D_def, hcell, hatBasisDeriv1D_def]
        split_ifs <;> simp
      · push Not at hex
        have hsum0 : (∑ r : Fin N,
            Set.indicator (Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
              (fun _ ↦ hatBasisDeriv1D N k r) x) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hex r) _
        rw [hsum0, abs_zero]
        exact Nat.cast_nonneg N
    calc ‖D x‖ = |hatBasisWeakDeriv1D N k x| * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
      _ ≤ (N : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
          mul_le_mul_of_nonneg_right hx_le (norm_nonneg (ContinuousLinearMap.id ℝ ℝ))
      _ = (N : ℝ) := by simp
  obtain ⟨v, hv_val, hv_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD_mem hweak
  have hcont : ContinuousOn (hatBasis1D N k) (closure (unitIntervalOpens : Set ℝ)) :=
    hlip.continuous.continuousOn
  have hbd : ∀ x ∈ frontier (unitIntervalOpens : Set ℝ), hatBasis1D N k x = 0 := by
    intro x hx
    change x ∈ frontier (Ioo (0 : ℝ) 1) at hx
    rw [frontier_Ioo zero_lt_one] at hx
    rcases hx with rfl | rfl
    · have h0 := hatBasis1D_node hN k 0
      simpa [show (0 : ℕ) ≠ k.1 + 1 by omega] using h0
    · have h1 := hatBasis1D_node hN k N
      have hN_ne : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_pos.mpr (by omega)).ne'
      have hlt : k.1 + 1 < N := by omega
      simpa [hN_ne, show N ≠ k.1 + 1 by omega] using h1
  have hv_mem := TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (mu := volume)
    (Omega := unitIntervalOpens) (p := 2) (by norm_num) (Metric.isBounded_Ioo 0 1) hcont hbd hv_val
  refine ⟨⟨v, hv_mem⟩, hv_val, ?_⟩
  filter_upwards [hv_grad] with x hx
  rw [hx]
  have hdual : (InnerProductSpace.toDual ℝ ℝ).symm (D x) = hatBasisWeakDeriv1D N k x := by
    have hid := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := (1 : ℝ)) (y := D x)
    simpa [D] using hid
  exact hdual

/-- `k`-th `P₁` Lagrange hat basis function `φ_{k+1}` lifted to
`TauCeti.W1p0 volume unitIntervalOpens 2` (`H¹₀(0, 1)`). -/
noncomputable def hatBasis1DW1p0 {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) :
    TauCeti.W1p0 volume unitIntervalOpens 2 :=
  Classical.choose (exists_hatBasis1DW1p0 hN k)

/-- Almost-everywhere value specification of `hatBasis1DW1p0`. -/
theorem hatBasis1DW1p0_value_ae {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) :
    TauCeti.W1p.value (hatBasis1DW1p0 hN k).1 =ᵐ[volume.restrict (Ioo 0 1)]
      hatBasis1D N k :=
  (Classical.choose_spec (exists_hatBasis1DW1p0 hN k)).1

/-- Almost-everywhere weak-gradient specification of `hatBasis1DW1p0`. -/
theorem hatBasis1DW1p0_gradient_ae {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) :
    TauCeti.W1p.gradient (hatBasis1DW1p0 hN k).1 =ᵐ[volume.restrict (Ioo 0 1)]
      hatBasisWeakDeriv1D N k :=
  (Classical.choose_spec (exists_hatBasis1DW1p0 hN k)).2

end HatBasisSobolev

/-! ### 2. Sobolev Galerkin Assembly of `K`, `M`, and Linear Independence -/

section GalerkinAssembly

private lemma cell_partition_integral {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) :
    (∫ x in (0 : ℝ)..1, f x) =
      ∑ r : Fin N, ∫ x in ((r.1 : ℝ) / (N : ℝ))..(((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)), f x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun r ↦ (r : ℝ) / (N : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, div_self hN_pos.ne']
  have hint : ∀ r < N, IntervalIntegrable f volume (a r) (a (r + 1)) := by
    intro r hr
    have har0 : 0 ≤ a r := div_nonneg (Nat.cast_nonneg r) hN_pos.le
    have har1 : a (r + 1) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast Nat.succ_le_of_lt hr
    have har_le : a r ≤ a (r + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hN_pos.le
    exact hf_int.mono_set (by rw [uIcc_of_le har_le, uIcc_of_le zero_le_one]; exact fun x hx ↦
      ⟨har0.trans hx.1, hx.2.trans har1⟩)
  rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals hint,
    ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ∫ x in a r..a (r + 1), f x)]

/-- **Sobolev stiffness assembly**: the Galerkin stiffness matrix of `ellipticStiffnessBilinOne`
with respect to the `H¹₀(0, 1)` `P₁` hat basis `hatBasis1DW1p0 hN` equals `stiffnessMatrix1D N`
(`\eqref{eq:kms1d}`). -/
theorem galerkinStiffness_hatBasis1DW1p0_eq_stiffnessMatrix1D {N : ℕ} (hN : 2 ≤ N) :
    Matrix.galerkinStiffness (ellipticStiffnessBilinOne volume unitIntervalOpens)
        (hatBasis1DW1p0 hN) =
      stiffnessMatrix1D N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext k l
  rw [Matrix.galerkinStiffness_apply, ellipticStiffnessBilinOne_apply, ellipticStiffnessForm_def]
  have hae : (∫ x in unitIntervalOpens, 1 * inner ℝ
      (TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1 x)
      (TauCeti.W1p.gradient (hatBasis1DW1p0 hN k).1 x)) =
      ∫ x in (0 : ℝ)..1, hatBasisWeakDeriv1D N l x * hatBasisWeakDeriv1D N k x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hatBasis1DW1p0_gradient_ae hN l, hatBasis1DW1p0_gradient_ae hN k] with
      x hxl hxk
    simp [hxl, hxk, mul_comm]
  rw [hae]
  have hint_prod : IntervalIntegrable
      (fun x ↦ hatBasisWeakDeriv1D N l x * hatBasisWeakDeriv1D N k x) volume 0 1 := by
    have hm : ∀ i : Fin (N - 1), Measurable (hatBasisWeakDeriv1D N i) := fun i ↦ by
      rw [funext (hatBasisWeakDeriv1D_def N i)]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.indicator measurableSet_Ioo
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hb : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ‖hatBasisWeakDeriv1D N l x * hatBasisWeakDeriv1D N k x‖ ≤ (N : ℝ) * (N : ℝ) := by
      refine ae_of_all _ fun x ↦ ?_
      have hbd : ∀ i : Fin (N - 1), |hatBasisWeakDeriv1D N i x| ≤ (N : ℝ) := fun i ↦ by
        rw [hatBasisWeakDeriv1D_def]
        by_cases hex : ∃ r : Fin N,
            x ∈ Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))
        · rcases hex with ⟨r, hr⟩
          rw [← hatBasisWeakDeriv1D_def, hatBasisWeakDeriv1D_eq_on_cell i r hr.1 hr.2,
            hatBasisDeriv1D_def]
          split_ifs <;> simp
        · push Not at hex
          have hsum0 : (∑ r : Fin N,
              Set.indicator (Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
                (fun _ ↦ hatBasisDeriv1D N i r) x) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hex r) _
          rw [hsum0, abs_zero]
          exact Nat.cast_nonneg N
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hbd l) (hbd k) (abs_nonneg _) (Nat.cast_nonneg N)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmem : MemLp (fun x ↦ hatBasisWeakDeriv1D N l x * hatBasisWeakDeriv1D N k x) 1
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      MemLp.of_bound ((hm l).mul (hm k)).aestronglyMeasurable ((N : ℝ) * (N : ℝ)) hb
    exact hmem.integrable le_rfl
  rw [cell_partition_integral hN hint_prod, stiffnessMatrix1D_eq_basis_sum hN k l]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hle : (r.1 : ℝ) / (N : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r.1) hN_pos.le
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hcongr : (∫ x in Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
      hatBasisWeakDeriv1D N l x * hatBasisWeakDeriv1D N k x) =
      ∫ _ in Ioo ((r.1 : ℝ) / (N : ℝ)) (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
        hatBasisDeriv1D N l r * hatBasisDeriv1D N k r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [hatBasisWeakDeriv1D_eq_on_cell l r hx.1 hx.2,
      hatBasisWeakDeriv1D_eq_on_cell k r hx.1 hx.2]
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hle, uniformMeshSize_def]
  have hdiff : ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (r.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    push_cast; ring
  rw [hdiff]
  ring

/-- **Sobolev Gram mass assembly**: `Matrix.gramMass TauCeti.W1p0.valueL.toLinearMap` on the `P₁`
hat basis `hatBasis1DW1p0 hN` equals `massMatrix1D N` (`\eqref{eq:kms1d}`). -/
theorem gramMass_hatBasis1DW1p0_eq_massMatrix1D {N : ℕ} (hN : 2 ≤ N) :
    Matrix.gramMass (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpens)
        (p := 2)).toLinearMap (hatBasis1DW1p0 hN) =
      massMatrix1D N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  ext k l
  rw [Matrix.gramMass_apply, ContinuousLinearMap.coe_coe, TauCeti.W1p0.valueL_apply,
    TauCeti.W1p0.valueL_apply, ← ellipticMassForm_eq_inner, ellipticMassForm_def]
  have hae : (∫ x in unitIntervalOpens,
      TauCeti.W1p.value (hatBasis1DW1p0 hN l).1 x *
        TauCeti.W1p.value (hatBasis1DW1p0 hN k).1 x) =
      ∫ x in (0 : ℝ)..1, hatBasis1D N l x * hatBasis1D N k x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hatBasis1DW1p0_value_ae hN l, hatBasis1DW1p0_value_ae hN k] with x hxl hxk
    rw [hxl, hxk]
  rw [hae]
  have hcont : Continuous fun x : ℝ ↦ hatBasis1D N l x * hatBasis1D N k x :=
    (hatBasis1D_lipschitzWith N l).continuous.mul (hatBasis1D_lipschitzWith N k).continuous
  rw [cell_partition_integral hN (hcont.intervalIntegrable 0 1),
    ← unit_interval_hatBasis_integral hN k l]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hh_ne : uniformMeshSize N ≠ 0 := by
    rw [uniformMeshSize_def]; exact (div_pos one_pos hN_pos).ne'
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (c := uniformMeshSize N) hh_ne ((r.1 : ℝ) / (N : ℝ))
    (f := fun x ↦ hatBasis1D N l x * hatBasis1D N k x)
  have ha0 : uniformMeshSize N * 0 + (r.1 : ℝ) / (N : ℝ) = (r.1 : ℝ) / (N : ℝ) := by ring
  have ha1 : uniformMeshSize N * 1 + (r.1 : ℝ) / (N : ℝ) =
      ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [uniformMeshSize_def]; push_cast; ring
  have hf_rew : (fun ξ : ℝ ↦ hatBasis1D N l (uniformMeshSize N * ξ + (r.1 : ℝ) / (N : ℝ)) *
      hatBasis1D N k (uniformMeshSize N * ξ + (r.1 : ℝ) / (N : ℝ))) =
      fun ξ ↦ hatBasis1D N l (((r.1 : ℝ) + ξ) / (N : ℝ)) *
        hatBasis1D N k (((r.1 : ℝ) + ξ) / (N : ℝ)) := by
    ext ξ
    have harg : uniformMeshSize N * ξ + (r.1 : ℝ) / (N : ℝ) = ((r.1 : ℝ) + ξ) / (N : ℝ) := by
      rw [uniformMeshSize_def]; ring
    rw [harg]
  rw [ha0, ha1, smul_eq_mul, hf_rew] at hcomp
  rw [hcomp, mul_inv_cancel_left₀ hh_ne]

/-- The Galerkin stiffness matrix of `ellipticMassBilin` on `hatBasis1DW1p0 hN` equals
`massMatrix1D N`. -/
theorem galerkinStiffness_mass_hatBasis1DW1p0_eq_massMatrix1D {N : ℕ} (hN : 2 ≤ N) :
    Matrix.galerkinStiffness (ellipticMassBilin volume unitIntervalOpens) (hatBasis1DW1p0 hN) =
      massMatrix1D N := by
  rw [ellipticMassBilin_galerkinStiffness_eq_gramMass, gramMass_hatBasis1DW1p0_eq_massMatrix1D hN]

/-- **Linear independence of the `P₁` hat basis in `H¹₀(0, 1)`**. -/
theorem hatBasis1DW1p0_linearIndependent {N : ℕ} (hN : 2 ≤ N) :
    LinearIndependent ℝ (hatBasis1DW1p0 hN) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hnorm : ‖(TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpens)
      (p := 2)).toLinearMap (∑ k : Fin (N - 1), c k • hatBasis1DW1p0 hN k)‖ ^ 2 = 0 := by
    change ‖TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2)
      (∑ k : Fin (N - 1), c k • hatBasis1DW1p0 hN k)‖ ^ 2 = 0
    rw [hsum, map_zero, norm_zero, sq, mul_zero]
  rw [← Matrix.dotProduct_mulVec_gramMass_self
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2)).toLinearMap
    (hatBasis1DW1p0 hN) c, gramMass_hatBasis1DW1p0_eq_massMatrix1D hN,
    massMatrix1D_eq_poissonP1Mass hN] at hnorm
  by_contra hc0
  let cf : Fin (N - 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm c
  have hcf_ne : cf ≠ 0 := by
    intro h
    exact hc0 fun i ↦ by
      have := DFunLike.congr_fun h i
      simpa [cf] using this
  have hpos := (Matrix.posDef_poissonP1Mass (N - 1)).2 hcf_ne
  have hsum_eq :
      (cf.sum fun i xi ↦ cf.sum fun j xj ↦ star xi * Matrix.poissonP1Mass (N - 1) i j * xj) =
        c ⬝ᵥ Matrix.poissonP1Mass (N - 1) *ᵥ c := by
    rw [Finsupp.sum_fintype cf _ fun _ ↦ by simp [Finsupp.sum]]
    have hinner :
        (∑ i : Fin (N - 1), cf.sum fun j xj ↦ star (cf i) * Matrix.poissonP1Mass (N - 1) i j * xj) =
          ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            star (cf i) * Matrix.poissonP1Mass (N - 1) i j * cf j :=
      Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype cf _ fun _ ↦ by ring
    rw [hinner]
    simp only [cf, Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq] at hpos
  exact absurd hnorm hpos.ne'

end GalerkinAssembly

/-! ### 3. 1D Finite Element Subspace `V^h₁ ⊆ H¹₀(0, 1)` and Interface Jump Forms -/

section JumpAssembly

/-- 1D `P₁` finite element space `V^h₁ = span {φ₁, …, φ_{N-1}} ⊆ H¹₀(0, 1)`. -/
noncomputable def hatSpan1D (N : ℕ) (hN : 2 ≤ N) :
    Submodule ℝ (TauCeti.W1p0 volume unitIntervalOpens 2) :=
  Submodule.span ℝ (Set.range (hatBasis1DW1p0 hN))

/-- Basis of `hatSpan1D N hN` indexed by `Fin (N - 1)`. -/
noncomputable def hatSpan1DBasis {N : ℕ} (hN : 2 ≤ N) :
    Module.Basis (Fin (N - 1)) ℝ (hatSpan1D N hN) :=
  Module.Basis.span (hatBasis1DW1p0_linearIndependent hN)

/-- Coercion of a `hatSpan1DBasis` vector into `H¹₀(0, 1)`. -/
theorem hatSpan1DBasis_coe_apply {N : ℕ} (hN : 2 ≤ N) (l : Fin (N - 1)) :
    (hatSpan1DBasis hN l).1 = hatBasis1DW1p0 hN l :=
  congrArg Subtype.val (Module.Basis.span_apply (hatBasis1DW1p0_linearIndependent hN) l)

/-- Constant piecewise gradient of `v ∈ hatSpan1D N hN` on mesh element `e : Fin N`. -/
noncomputable def elemGrad1D {N : ℕ} (hN : 2 ≤ N) (v : hatSpan1D N hN) (e : Fin N) : ℝ :=
  ∑ l : Fin (N - 1), (hatSpan1DBasis hN).repr v l * hatBasisDeriv1D N l e

/-- Definitional unfolding of `elemGrad1D`. -/
theorem elemGrad1D_def {N : ℕ} (hN : 2 ≤ N) (v : hatSpan1D N hN) (e : Fin N) :
    elemGrad1D hN v e =
      ∑ l : Fin (N - 1), (hatSpan1DBasis hN).repr v l * hatBasisDeriv1D N l e := by
  rfl

/-- Elementwise linearity of `elemGrad1D` in `v : hatSpan1D N hN`. -/
theorem elemGrad1D_add {N : ℕ} (hN : 2 ≤ N) (v w : hatSpan1D N hN) (e : Fin N) :
    elemGrad1D hN (v + w) e = elemGrad1D hN v e + elemGrad1D hN w e := by
  simp only [elemGrad1D_def, map_add, Finsupp.coe_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility of `elemGrad1D`. -/
theorem elemGrad1D_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (v : hatSpan1D N hN) (e : Fin N) :
    elemGrad1D hN (c • v) e = c * elemGrad1D hN v e := by
  simp only [elemGrad1D_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- `elemGrad1D` evaluated on a basis vector equals `hatBasisDeriv1D`. -/
theorem elemGrad1D_basis {N : ℕ} (hN : 2 ≤ N) (l : Fin (N - 1)) (e : Fin N) :
    elemGrad1D hN (hatSpan1DBasis hN l) e = hatBasisDeriv1D N l e := by
  simp [elemGrad1D_def, Module.Basis.repr_self, Finsupp.single_apply]

private lemma gradient_smul_w1p (c : ℝ) (u : TauCeti.W1p volume unitIntervalOpens 2) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

private lemma gradient_sum_w1p {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.W1p volume unitIntervalOpens 2) :
    TauCeti.W1p.gradient (∑ i ∈ s, f i) = ∑ i ∈ s, TauCeti.W1p.gradient (f i) := by
  rw [← TauCeti.W1p.gradientL_apply, map_sum]
  simp only [TauCeti.W1p.gradientL_apply]

private lemma lp_linear_comb_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (g : ι → Lp ℝ 2 μ) :
    (⇑(∑ l ∈ s, c l • g l) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ l ∈ s, c l * g l x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • g a) (∑ l ∈ s, c l • g l),
      Lp.coeFn_smul (c a) (g a), ih] with x hadd hsm hih
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hih]

private lemma hatSpan1D_val_eq_sum {N : ℕ} (hN : 2 ≤ N) (v : hatSpan1D N hN) :
    v.1.1 = ∑ l : Fin (N - 1), (hatSpan1DBasis hN).repr v l • (hatBasis1DW1p0 hN l).1 := by
  have hv := congrArg (fun x : hatSpan1D N hN ↦ x.1.1) ((hatSpan1DBasis hN).sum_repr v)
  have hcoe_finset : ∀ (s : Finset (Fin (N - 1))) (g : Fin (N - 1) → hatSpan1D N hN),
      (∑ l ∈ s, g l).1.1 = ∑ l ∈ s, (g l).1.1 := by
    intro s g
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg₂ (· + ·) rfl ih
  rw [hcoe_finset] at hv
  have hterm : ∀ l : Fin (N - 1),
      ((hatSpan1DBasis hN).repr v l • hatSpan1DBasis hN l).1.1 =
        (hatSpan1DBasis hN).repr v l • (hatBasis1DW1p0 hN l).1 := fun l ↦ by
    rw [SetLike.val_smul, hatSpan1DBasis_coe_apply]
    rfl
  simp_rw [hterm] at hv
  exact hv.symm

/-- On each open element `(e / N, (e + 1) / N)`, `elemGrad1D hN v e` coincides almost
everywhere with the weak derivative `TauCeti.W1p.gradient v.1.1`. -/
theorem elemGrad1D_ae_eq_gradient {N : ℕ} (hN : 2 ≤ N) (v : hatSpan1D N hN) (e : Fin N) :
    (fun x ↦ TauCeti.W1p.gradient v.1.1 x) =ᵐ[
      volume.restrict (Ioo ((e.1 : ℝ) / (N : ℝ)) (((e.1 + 1 : ℕ) : ℝ) / (N : ℝ)))]
      fun _ ↦ elemGrad1D hN v e := by
  let U := Ioo ((e.1 : ℝ) / (N : ℝ)) (((e.1 + 1 : ℕ) : ℝ) / (N : ℝ))
  have hU_sub : U ⊆ (Ioo (0 : ℝ) 1 : Set ℝ) := by
    intro x hx
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : (0 : ℝ) ≤ (e.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg e.1) hN_pos.le
    have h1 : ((e.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast Nat.succ_le_of_lt e.2
    exact ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩
  have hgrad_sum :
      TauCeti.W1p.gradient v.1.1 =
        ∑ l : Fin (N - 1), (hatSpan1DBasis hN).repr v l •
          TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1 :=
    (congrArg TauCeti.W1p.gradient (hatSpan1D_val_eq_sum hN v)).trans <|
      (gradient_sum_w1p Finset.univ _).trans <|
        Finset.sum_congr rfl fun l _ ↦ gradient_smul_w1p _ _
  have hcoe_sum :
      (⇑(TauCeti.W1p.gradient v.1.1) : ℝ → ℝ) =ᵐ[volume.restrict unitIntervalOpens]
        fun x ↦ ∑ l : Fin (N - 1),
          (hatSpan1DBasis hN).repr v l * TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1 x := by
    have h1 := congrArg (fun u : Lp ℝ 2 (volume.restrict unitIntervalOpens) ↦ (⇑u : ℝ → ℝ))
      hgrad_sum
    have h2 := lp_linear_comb_ae Finset.univ (fun l ↦ (hatSpan1DBasis hN).repr v l)
      (fun l ↦ TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1)
    filter_upwards [h2] with x hx
    exact (congrFun h1 x).trans hx
  have hae_basis : ∀ l : Fin (N - 1),
      (fun x ↦ TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1 x) =ᵐ[volume.restrict U]
        fun _ ↦ hatBasisDeriv1D N l e := fun l ↦ by
    have hsub := ae_restrict_of_ae_restrict_of_subset hU_sub (hatBasis1DW1p0_gradient_ae hN l)
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hxU
    rw [hx, hatBasisWeakDeriv1D_eq_on_cell l e hxU.1 hxU.2]
  have hcoe_U := ae_restrict_of_ae_restrict_of_subset hU_sub hcoe_sum
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ l : Fin (N - 1),
      TauCeti.W1p.gradient (hatBasis1DW1p0 hN l).1 x = hatBasisDeriv1D N l e :=
    ae_all_iff.mpr hae_basis
  filter_upwards [hcoe_U, hall] with x hx hx_b
  rw [hx, elemGrad1D_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hx_b l]

/-- 1D outward unit normal on element `e : Fin N` at `x : ℝ`: `-1` at its left boundary
`(e / N)` and `+1` at its right boundary `((e + 1) / N)`. -/
noncomputable def unitIntervalElemNormal (N : ℕ) (e : Fin N) (x : ℝ) : ℝ :=
  if x ≤ (e.1 : ℝ) / (N : ℝ) then -1 else 1

/-- 1D interface jump penalty bilinear form `s : V^h₁ →ₗ V^h₁ →ₗ ℝ` (`\eqref{eq:bfs}`). -/
noncomputable def jumpPenaltyBilin1D {N : ℕ} (hN : 2 ≤ N) :
    hatSpan1D N hN →ₗ[ℝ] hatSpan1D N hN →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ uniformMeshSize N * ∑ r : Fin (N - 1),
        (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩)
      map_add' := fun w₁ w₂ ↦ by
        simp only [elemGrad1D_add]
        have hterm : ∀ r : Fin (N - 1),
            (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
              ((elemGrad1D hN w₁ ⟨r.1, by omega⟩ + elemGrad1D hN w₂ ⟨r.1, by omega⟩) -
                (elemGrad1D hN w₁ ⟨r.1 + 1, by omega⟩ + elemGrad1D hN w₂ ⟨r.1 + 1, by omega⟩)) =
            (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
              (elemGrad1D hN w₁ ⟨r.1, by omega⟩ - elemGrad1D hN w₁ ⟨r.1 + 1, by omega⟩) +
            (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
              (elemGrad1D hN w₂ ⟨r.1, by omega⟩ - elemGrad1D hN w₂ ⟨r.1 + 1, by omega⟩) :=
          fun r ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c w ↦ by
        simp only [elemGrad1D_smul, RingHom.id_apply, smul_eq_mul]
        have hterm : ∀ r : Fin (N - 1),
            (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
              (c * elemGrad1D hN w ⟨r.1, by omega⟩ - c * elemGrad1D hN w ⟨r.1 + 1, by omega⟩) =
            c * ((elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
              (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩)) :=
          fun r ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum]
        ring }
  map_add' v₁ v₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, elemGrad1D_add]
    have hterm : ∀ r : Fin (N - 1),
        ((elemGrad1D hN v₁ ⟨r.1, by omega⟩ + elemGrad1D hN v₂ ⟨r.1, by omega⟩) -
          (elemGrad1D hN v₁ ⟨r.1 + 1, by omega⟩ + elemGrad1D hN v₂ ⟨r.1 + 1, by omega⟩)) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) =
        (elemGrad1D hN v₁ ⟨r.1, by omega⟩ - elemGrad1D hN v₁ ⟨r.1 + 1, by omega⟩) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) +
        (elemGrad1D hN v₂ ⟨r.1, by omega⟩ - elemGrad1D hN v₂ ⟨r.1 + 1, by omega⟩) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) :=
      fun r ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_add]
  map_smul' c v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, elemGrad1D_smul]
    have hterm : ∀ r : Fin (N - 1),
        (c * elemGrad1D hN v ⟨r.1, by omega⟩ - c * elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) =
        c * ((elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
          (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩)) :=
      fun r ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

/-- Evaluation of `jumpPenaltyBilin1D`. -/
theorem jumpPenaltyBilin1D_apply {N : ℕ} (hN : 2 ≤ N) (v w : hatSpan1D N hN) :
    jumpPenaltyBilin1D hN v w = uniformMeshSize N * ∑ r : Fin (N - 1),
      (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
        (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) := by
  rfl

/-- Cubic-scaled 1D interface jump penalty bilinear form `s_g : V^h₁ →ₗ V^h₁ →ₗ ℝ`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
noncomputable def scaledJumpPenaltyBilin1D {N : ℕ} (hN : 2 ≤ N) :
    hatSpan1D N hN →ₗ[ℝ] hatSpan1D N hN →ₗ[ℝ] ℝ :=
  (uniformMeshSize N ^ 2) • jumpPenaltyBilin1D hN

/-- Evaluation of `scaledJumpPenaltyBilin1D`. -/
theorem scaledJumpPenaltyBilin1D_apply {N : ℕ} (hN : 2 ≤ N) (v w : hatSpan1D N hN) :
    scaledJumpPenaltyBilin1D hN v w = uniformMeshSize N ^ 2 * jumpPenaltyBilin1D hN v w := by
  rfl

/-- `jumpPenaltyBilin1D` is an exact specialization of the general interface penalty
`jumpPenaltyForm` (`\eqref{eq:bfs}`) with `F_i = Finset.univ` (`Fin (N - 1)`), `κ_F = 1`,
`h_F = h`, point-interface Dirac measure `μ_F r = dirac ((r + 1) / N)`, and `normalDerivJump`. -/
theorem jumpPenaltyBilin1D_eq_jumpPenaltyForm {N : ℕ} (hN : 2 ≤ N) (v w : hatSpan1D N hN) :
    jumpPenaltyBilin1D hN v w =
      jumpPenaltyForm Finset.univ (fun _ ↦ (1 : ℝ)) (fun _ ↦ uniformMeshSize N)
        (fun r : Fin (N - 1) ↦ {(((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))})
        (fun r : Fin (N - 1) ↦ Measure.dirac (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
        (fun u (r : Fin (N - 1)) x ↦ normalDerivJump (fun q e _ ↦ elemGrad1D hN q e)
          (unitIntervalElemNormal N) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ u x)
        v w := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [jumpPenaltyBilin1D_apply, jumpPenaltyForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (r : Fin (N - 1)) _ ↦ ?_
  let xr : ℝ := ((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)
  have hnot : ¬ (xr ≤ (r.1 : ℝ) / (N : ℝ)) := by
    rw [not_le]
    refine div_lt_div_of_pos_right ?_ hN_pos
    exact_mod_cast Nat.lt_succ_self r.1
  have hleft : unitIntervalElemNormal N ⟨r.1, by omega⟩ xr = 1 := by
    simp only [unitIntervalElemNormal, hnot, ite_false]
  have hright : unitIntervalElemNormal N ⟨r.1 + 1, by omega⟩ xr = -1 := by
    simp only [unitIntervalElemNormal, xr, le_rfl, ite_true]
  have hint :
      (∫ x in {xr},
        normalDerivJump (fun q e _ ↦ elemGrad1D hN q e) (unitIntervalElemNormal N)
          ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ v x *
        normalDerivJump (fun q e _ ↦ elemGrad1D hN q e) (unitIntervalElemNormal N)
          ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ w x ∂Measure.dirac xr) =
      (elemGrad1D hN v ⟨r.1, by omega⟩ - elemGrad1D hN v ⟨r.1 + 1, by omega⟩) *
        (elemGrad1D hN w ⟨r.1, by omega⟩ - elemGrad1D hN w ⟨r.1 + 1, by omega⟩) := by
    simp only [MeasureTheory.setIntegral_dirac, Set.mem_singleton, ite_true,
      normalDerivJump_def, RCLike.inner_apply, conj_trivial, hleft, hright]
    ring
  rw [hint, one_mul]

/-- `scaledJumpPenaltyBilin1D` is an exact specialization of `scaledJumpPenaltyForm`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
theorem scaledJumpPenaltyBilin1D_eq_scaledJumpPenaltyForm {N : ℕ} (hN : 2 ≤ N)
    (v w : hatSpan1D N hN) :
    scaledJumpPenaltyBilin1D hN v w =
      scaledJumpPenaltyForm Finset.univ (fun _ ↦ (1 : ℝ)) (fun _ ↦ uniformMeshSize N)
        (fun r : Fin (N - 1) ↦ {(((r.1 + 1 : ℕ) : ℝ) / (N : ℝ))})
        (fun r : Fin (N - 1) ↦ Measure.dirac (((r.1 + 1 : ℕ) : ℝ) / (N : ℝ)))
        (fun u (r : Fin (N - 1)) x ↦ normalDerivJump (fun q e _ ↦ elemGrad1D hN q e)
          (unitIntervalElemNormal N) ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ u x)
        v w := by
  rw [scaledJumpPenaltyBilin1D_apply, jumpPenaltyBilin1D_eq_jumpPenaltyForm,
    scaledJumpPenaltyForm_uniform _ _ _ _ _ _ _ _ (fun _ _ ↦ rfl)]

/-- Galerkin stiffness matrix of `jumpPenaltyBilin1D hN` on `hatSpan1DBasis hN` equals
`jumpPenaltyMatrix1D N` (`\eqref{eq:kms1d}`). -/
theorem galerkinStiffness_jumpPenaltyBilin1D_eq {N : ℕ} (hN : 2 ≤ N) :
    Matrix.galerkinStiffness (jumpPenaltyBilin1D hN) (hatSpan1DBasis hN) =
      jumpPenaltyMatrix1D N := by
  ext k l
  rw [Matrix.galerkinStiffness_apply, jumpPenaltyBilin1D_apply,
    jumpPenaltyMatrix1D_eq_interface_sum hN k l]
  simp only [elemGrad1D_basis]

/-- Galerkin stiffness matrix of `scaledJumpPenaltyBilin1D hN` on `hatSpan1DBasis hN` equals
`scaledJumpPenaltyMatrix1D N` (`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
theorem galerkinStiffness_scaledJumpPenaltyBilin1D_eq {N : ℕ} (hN : 2 ≤ N) :
    Matrix.galerkinStiffness (scaledJumpPenaltyBilin1D hN) (hatSpan1DBasis hN) =
      scaledJumpPenaltyMatrix1D N := by
  ext k l
  rw [Matrix.galerkinStiffness_apply, scaledJumpPenaltyBilin1D_apply,
    ← Matrix.galerkinStiffness_apply (jumpPenaltyBilin1D hN) (hatSpan1DBasis hN) k l,
    galerkinStiffness_jumpPenaltyBilin1D_eq hN, scaledJumpPenaltyMatrix1D_eq_sq_smul hN,
    Matrix.smul_apply, smul_eq_mul]

end JumpAssembly

end Papers.arxiv_2402_16080
