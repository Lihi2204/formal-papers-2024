module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLine
public import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Basic

import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-!
# Banach Space of Generalized Potentials on $H^1(\mathbb{R})$

This module defines `H1R := TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2` and the Banach
space `PotentialSpace` ($X$) as `TauCeti.symmetricBilinearMaps ℝ H1R ℝ` of bounded symmetric
bilinear forms $V : H^1(\mathbb{R}) \times H^1(\mathbb{R}) \to \mathbb{R}$, matching Section 2 of
`arXiv:2405.00730`.

## Main declarations

* `Papers.«arxiv-2405.00730».H1R`: the Hilbert Sobolev space $H^1(\mathbb{R})$.
* `Papers.«arxiv-2405.00730».nontrivial_h1R`: nontriviality of $H^1(\mathbb{R})$.
* `Papers.«arxiv-2405.00730».PotentialSpace`: Banach space of bounded symmetric bilinear forms
  on $H^1(\mathbb{R})$, backed by `TauCeti.symmetricBilinearMaps ℝ H1R ℝ`.
* `Papers.«arxiv-2405.00730».PotentialSpace.completeSpace`: completeness of `PotentialSpace`.
* `Papers.«arxiv-2405.00730».PotentialSpace.norm_eq_sSup`: exact operator-norm formula
  $\|V\|_X = \sup_{u, v \neq 0} |V(u, v)| / (\|u\|_{H^1} \|v\|_{H^1})$.
* `Papers.«arxiv-2405.00730».PotentialSpace.mkOfBound`: constructor from a bounded symmetric
  bilinear map.

## Source correspondence

* Section 2 (`\label{sec:3.1}`, definition of $X$ and $\|\cdot\|_X$) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-- The Hilbert Sobolev space $H^1(\mathbb{R}) = W^{1,2}(\mathbb{R})$. -/
abbrev H1R : Type := TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2

/-- `H1R` is nontrivial (witnessed by `realLineExp 0 1`). -/
theorem nontrivial_h1R : Nontrivial H1R :=
  ⟨⟨realLineExp 0 1 zero_lt_one, 0, realLineExp_ne_zero 0 1 zero_lt_one⟩⟩

/-- The Banach space $X$ of bounded symmetric bilinear maps
$V : H^1(\mathbb{R}) \times H^1(\mathbb{R}) \to \mathbb{R}$. -/
abbrev PotentialSpace : Type := TauCeti.symmetricBilinearMaps ℝ H1R ℝ

namespace PotentialSpace

/-- Symmetry of a generalized potential `V : PotentialSpace`. -/
theorem symm (V : PotentialSpace) (u v : H1R) : V.val u v = V.val v u :=
  (TauCeti.mem_symmetricBilinearMaps ℝ H1R ℝ V.val).mp V.property u v

/-- Extensionality for `PotentialSpace` via pointwise equality. -/
theorem ext {V W : PotentialSpace} (h : ∀ u v : H1R, V.val u v = W.val u v) : V = W :=
  Subtype.ext (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ h u v)

/-- Evaluation of `(0 : PotentialSpace)`. -/
theorem zero_apply (u v : H1R) : (0 : PotentialSpace).val u v = 0 := rfl

/-- Evaluation of `V + W` in `PotentialSpace`. -/
theorem add_apply (V W : PotentialSpace) (u v : H1R) :
    (V + W).val u v = V.val u v + W.val u v := rfl

/-- Evaluation of `-V` in `PotentialSpace`. -/
theorem neg_apply (V : PotentialSpace) (u v : H1R) : (-V).val u v = -V.val u v := rfl

/-- Evaluation of `V - W` in `PotentialSpace`. -/
theorem sub_apply (V W : PotentialSpace) (u v : H1R) :
    (V - W).val u v = V.val u v - W.val u v := rfl

/-- Evaluation of `c • V` in `PotentialSpace`. -/
theorem smul_apply (c : ℝ) (V : PotentialSpace) (u v : H1R) :
    (c • V).val u v = c * V.val u v := rfl

/-- Completeness of the Banach space `PotentialSpace`. -/
theorem completeSpace : CompleteSpace PotentialSpace :=
  (TauCeti.isClosed_symmetricBilinearMaps ℝ H1R ℝ).completeSpace_coe

/-- The norm on `PotentialSpace` equals the bilinear operator norm on `H1R →L[ℝ] H1R →L[ℝ] ℝ`. -/
theorem norm_def (V : PotentialSpace) : ‖V‖ = ‖V.val‖ := rfl

/-- Operator-norm bound for a generalized potential: `|V.val u v| ≤ ‖V‖ * ‖u‖ * ‖v‖`. -/
theorem abs_apply_le (V : PotentialSpace) (u v : H1R) : |V.val u v| ≤ ‖V‖ * ‖u‖ * ‖v‖ := by
  rw [norm_def]
  exact V.val.le_opNorm₂ u v

/-- Exact characterization of the Banach norm `‖V‖` on `PotentialSpace` as the supremum of
`|V.val u v| / (‖u‖ * ‖v‖)` over nonzero `u, v ∈ H¹(ℝ)`. -/
theorem norm_eq_sSup (V : PotentialSpace) :
    ‖V‖ = sSup {r : ℝ | ∃ u v : H1R, u ≠ 0 ∧ v ≠ 0 ∧ r = |V.val u v| / (‖u‖ * ‖v‖)} := by
  let S : Set ℝ := {r : ℝ | ∃ u v : H1R, u ≠ 0 ∧ v ≠ 0 ∧ r = |V.val u v| / (‖u‖ * ‖v‖)}
  have ⟨u₀, v₀, hne⟩ := nontrivial_h1R.exists_pair_ne
  have hneS : S.Nonempty := by
    have : u₀ - v₀ ≠ 0 := sub_ne_zero.mpr hne
    exact ⟨_, ⟨u₀ - v₀, u₀ - v₀, this, this, rfl⟩⟩
  refine le_antisymm ?_ (csSup_le hneS ?_)
  · have hS_bdd : BddAbove S := ⟨‖V‖, by
      rintro _ ⟨u, v, hu, hv, rfl⟩
      have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_assoc] using abs_apply_le V u v)⟩
    have hle_sSup : 0 ≤ sSup S := by
      obtain ⟨r, hr⟩ := hneS
      obtain ⟨u, v, _, _, rfl⟩ := hr
      exact (div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (le_csSup hS_bdd ⟨u, v, ‹_›, ‹_›, rfl⟩)
    rw [norm_def]
    refine ContinuousLinearMap.opNorm_le_bound₂ V.val hle_sSup fun u v ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    have hle := (div_le_iff₀ hpos).mp (le_csSup hS_bdd ⟨u, v, hu, hv, rfl⟩)
    simpa only [Real.norm_eq_abs, mul_assoc] using hle
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_assoc] using abs_apply_le V u v)

/-- Construct a `PotentialSpace` element from a bilinear map `B` with bound `C` and symmetry. -/
def mkOfBound (B : H1R →ₗ[ℝ] H1R →ₗ[ℝ] ℝ) (C : ℝ) (hC : ∀ u v : H1R, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (hsymm : ∀ u v : H1R, B u v = B v u) : PotentialSpace :=
  ⟨B.mkContinuous₂ C (fun u v ↦ by simpa only [Real.norm_eq_abs] using hC u v),
    (TauCeti.mem_symmetricBilinearMaps ℝ H1R ℝ _).mpr hsymm⟩

/-- Pointwise evaluation formula for `PotentialSpace.mkOfBound`. -/
theorem mkOfBound_apply (B : H1R →ₗ[ℝ] H1R →ₗ[ℝ] ℝ) (C : ℝ)
    (hC : ∀ u v : H1R, |B u v| ≤ C * ‖u‖ * ‖v‖) (hsymm : ∀ u v : H1R, B u v = B v u)
    (u v : H1R) : (mkOfBound B C hC hsymm).val u v = B u v := by
  rw [mkOfBound, LinearMap.mkContinuous₂_apply]

/-- Norm bound for `PotentialSpace.mkOfBound`. -/
theorem norm_mkOfBound_le (B : H1R →ₗ[ℝ] H1R →ₗ[ℝ] ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u v : H1R, |B u v| ≤ C * ‖u‖ * ‖v‖) (hsymm : ∀ u v : H1R, B u v = B v u) :
    ‖mkOfBound B C hC hsymm‖ ≤ C := by
  rw [norm_def, mkOfBound]
  exact LinearMap.mkContinuous₂_norm_le B hC0
    (fun u v ↦ by simpa only [Real.norm_eq_abs] using hC u v)

end PotentialSpace

end Papers.arxiv_2405_00730
