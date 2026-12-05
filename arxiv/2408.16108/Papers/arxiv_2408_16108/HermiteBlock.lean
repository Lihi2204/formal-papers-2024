module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Joux, Karol Węgrzycki, "Improving
   Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach",
   arXiv:2408.16108, https://arxiv.org/abs/2408.16108. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_16108/README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Papers.arxiv_2408_16108.LatticeDuality
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import CslibFrontier.Foundations.Analysis.Lattice.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermite Constant, Block-Mordell (Slide) Reduction, and Claim 5.2

This module formalizes the lattice-theoretic foundations of Section 5 (`sec:block`) of Joux and
Węgrzycki (`arXiv:2408.16108`), following Gama and Nguyen (2008) and Nguyen and Vallée (2010,
Chapter 2, Sliding Algorithm):

* The `w`-dimensional Hermite constant `γ_w` (`hermiteConst`), bounded above by `w` via Minkowski's
  theorem (`ZLattice.minimum_le_sqrt_mul_covolume_rpow`), so `γ_w^{1/(w-1)} → 1` and every
  `Υ > 1` admits a minimal block size `w ≥ 2` with `γ_w^{1/(w-1)} < Υ` (`blockSizeFor`).
* Projected block lattices `projBlockBasis` expressed in the orthonormal Gram–Schmidt frame,
  together with `IsBlockMordellReduced w b` (size-reduced, primal HKZ on blocks `[q w, (q+1) w)`,
  dual DSVP on shifted blocks `[q w + 1, (q+1) w]`).
* **Claim 5.2** (`claim_primal_dual_ineq`, `ineq:block-ineq`, `main.tex:1248-1255`):
  `‖b*ⱼ‖ / ‖b*_{j+w}‖ ≤ γ_w^{w/(w-1)}` for `w ∣ j`, `j + w < n`.
* Automatic `(1, 1/2)`-LLL reducedness (`IsBlockMordellReduced.isLLLReduced_one`).
* Unconditional existence of a block-Mordell-reduced basis for every full-rank integer lattice
  (`exists_blockMordell_basis`) via well-founded descent on the positive integer slide potential.

## Main definitions

* `Papers.arxiv_2408_16108.hermiteConst`: the `w`-dimensional Hermite constant `γ_w`.
* `Papers.arxiv_2408_16108.blockSizeFor`: smallest block size `w ≥ 2` with
  `γ_w^{1/(w-1)} < Υ`.
* `Papers.arxiv_2408_16108.projBlockBasis`: projected block basis in the orthonormal GSO frame.
* `Papers.arxiv_2408_16108.IsBlockMordellReduced`: block-Mordell (slide) reduced basis.
* `Papers.arxiv_2408_16108.blockReduceBasis`: deterministic slide-reduced basis selection.

## Main results

* `Papers.arxiv_2408_16108.hermiteConst_le`: `γ_w ≤ w` for `w ≥ 1`.
* `Papers.arxiv_2408_16108.claim_primal_dual_ineq`: Claim 5.2 (`ineq:block-ineq`).
* `Papers.arxiv_2408_16108.IsBlockMordellReduced.isLLLReduced_one`: every block-Mordell-reduced
  basis is `(1, 1/2)`-LLL reduced.
* `Papers.arxiv_2408_16108.exists_blockMordell_basis`: unconditional existence of a
  block-Mordell-reduced basis spanning any full-rank integer lattice.
-/

public section

namespace Papers.arxiv_2408_16108

open Cslib.Algorithms.LatticeReduction InnerProductSpace Matrix MeasureTheory Module

/-! ### Hermite constant `γ_w` (`main.tex:1236-1241`) -/

/-- The `w`-dimensional Hermite constant
`γ_w = sup { λ₁(L)² / Vol(L)^{2/w} | L ⊆ ℝ^w full-rank discrete lattice }`. -/
noncomputable def hermiteConst (w : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin w))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L),
      r = (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ))}

/-- Any linearly independent family `b : Fin w → ℝ^w` spans a discrete full-rank `ℤ`-lattice. -/
theorem discrete_and_isZLattice_span {w : ℕ} {b : Fin w → EuclideanSpace ℝ (Fin w)}
    (hb : LinearIndependent ℝ b) :
    let L := Submodule.span ℤ (Set.range b)
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
  intro L
  have htop : Submodule.span ℝ (Set.range b) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb]; simp)
  let B : Basis (Fin w) ℝ (EuclideanSpace ℝ (Fin w)) := Basis.mk hb htop.ge
  have hspan_eq : Submodule.span ℤ (Set.range B) = L := by
    simp [B, L]
  have hpair : ∃ _ : DiscreteTopology (Submodule.span ℤ (Set.range B)),
      IsZLattice ℝ (Submodule.span ℤ (Set.range B)) := ⟨inferInstance, inferInstance⟩
  rwa [hspan_eq] at hpair

/-- The `ZLattice.covolume` of `Submodule.span ℤ (Set.range b)` equals `basisVol b`. -/
theorem covolume_span_eq_basisVol {w : ℕ} {b : Fin w → EuclideanSpace ℝ (Fin w)}
    (hb : LinearIndependent ℝ b)
    [DiscreteTopology (Submodule.span ℤ (Set.range b))]
    [IsZLattice ℝ (Submodule.span ℤ (Set.range b))] :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = basisVol b := by
  let L := Submodule.span ℤ (Set.range b)
  let e : (Fin w → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin w) := (EuclideanSpace.equiv (Fin w) ℝ).symm
  let L' := ZLattice.comap ℝ L e.toLinearMap
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin w)
  have hcomap := ZLattice.covolume_comap (L := L) (μ := volume) (ν := volume) (e := e) he
  rw [← hcomap]
  let b' : Fin w → (Fin w → ℝ) := fun i ↦ e.symm (b i)
  have hb'_li : LinearIndependent ℝ b' :=
    hb.map' e.symm.toLinearMap (LinearEquiv.ker e.symm.toLinearEquiv)
  have hb'_liZ : LinearIndependent ℤ b' := hb'_li.restrict_scalars' ℤ
  have hL'_eq : L' = Submodule.span ℤ (Set.range b') := by
    ext x
    change e x ∈ L ↔ x ∈ Submodule.span ℤ (Set.range b')
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply e.injective
      rw [map_sum]
      simpa only [map_zsmul, b', ContinuousLinearEquiv.apply_symm_apply] using hc
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [map_sum]
      simp only [map_zsmul, b', ContinuousLinearEquiv.apply_symm_apply]
  have hmem : ∀ i : Fin w, b' i ∈ L' := fun i ↦ by
    rw [hL'_eq]; exact Submodule.subset_span ⟨i, rfl⟩
  let bZ : Basis (Fin w) ℤ L' :=
    Basis.mk (hb'_liZ.codRestrict L' hmem) (by
      intro ⟨x, hx⟩ _
      rw [hL'_eq, Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, by ext; simp⟩)
  rw [ZLattice.covolume_eq_det L' bZ, basisVol_eq_abs_det]
  congr 2
  ext i j
  simp [bZ, b', e, basisMatrix_apply]
  rfl

private theorem hermiteRatio_le_dim {w : ℕ} (hw : 0 < w)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin w))) [DiscreteTopology L] [IsZLattice ℝ L] :
    (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ)) ≤ (w : ℝ) := by
  have _ : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have hmin := ZLattice.minimum_le_sqrt_mul_covolume_rpow L
  rw [Fintype.card_fin] at hmin
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hsq : (ZLattice.minimum L) ^ 2 ≤
      (w : ℝ) * (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ)) := by
    have h1 := pow_le_pow_left₀ (ZLattice.minimum_nonneg L) hmin 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg w),
      ← Real.rpow_natCast (ZLattice.covolume L volume ^ ((w : ℝ)⁻¹)) 2,
      ← Real.rpow_mul hcov_pos.le] at h1
    have hexp : ((w : ℝ))⁻¹ * ((2 : ℕ) : ℝ) = (2 : ℝ) / (w : ℝ) := by
      push_cast; ring
    rwa [hexp] at h1
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hcov_pos _)).mpr hsq

/-- Minkowski's upper bound: `hermiteConst w ≤ w` for all `w ≥ 1` (`main.tex:1239-1240`). -/
theorem hermiteConst_le {w : ℕ} (hw : 0 < w) : hermiteConst w ≤ (w : ℝ) := by
  have _ : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let S := {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin w))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L),
      r = (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ))}
  have hne : S.Nonempty := by
    let std : Fin w → EuclideanSpace ℝ (Fin w) := fun i ↦ EuclideanSpace.single i 1
    have hli : LinearIndependent ℝ std :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).linearIndependent
    obtain ⟨hdisc, hlat⟩ := discrete_and_isZLattice_span hli
    exact ⟨_, Submodule.span ℤ (Set.range std), hdisc, hlat, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨L, _, _, rfl⟩
  exact hermiteRatio_le_dim hw L

/-- Lower bound: `1 ≤ hermiteConst w` for all `w ≥ 1` (attained by `ℤ^w`). -/
theorem one_le_hermiteConst {w : ℕ} (hw : 0 < w) : 1 ≤ hermiteConst w := by
  have _ : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let std : Fin w → EuclideanSpace ℝ (Fin w) := fun i ↦ EuclideanSpace.single i 1
  have hli : LinearIndependent ℝ std :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).linearIndependent
  obtain ⟨hdisc, hlat⟩ := discrete_and_isZLattice_span hli
  let L := Submodule.span ℤ (Set.range std)
  have hvol : ZLattice.covolume L = 1 := by
    rw [covolume_span_eq_basisVol hli, basisVol_eq_abs_det]
    have hmat : basisMatrix std = 1 := by
      ext i j
      simp [basisMatrix_apply, std, Matrix.one_apply, PiLp.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one]
  have hmin : ZLattice.minimum L = 1 := by
    apply le_antisymm
    · have hmem : std ⟨0, hw⟩ ∈ L := Submodule.subset_span ⟨⟨0, hw⟩, rfl⟩
      have hne : std ⟨0, hw⟩ ≠ 0 := hli.ne_zero ⟨0, hw⟩
      have hle := ZLattice.minimum_le_norm hmem hne
      have hnorm : ‖std ⟨0, hw⟩‖ = 1 := by simp [std]
      linarith
    · have hne_bot : L ≠ ⊥ := by
        intro hbot
        have hmem : std ⟨0, hw⟩ ∈ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin w))) :=
          hbot ▸ Submodule.subset_span ⟨⟨0, hw⟩, rfl⟩
        exact hli.ne_zero ⟨0, hw⟩ (by simpa using hmem)
      rw [ZLattice.le_minimum_iff hne_bot]
      intro v hv hv0
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, rfl⟩
      have ⟨i, hi⟩ : ∃ i : Fin w, c i ≠ 0 := by
        by_contra h
        push Not at h
        apply hv0
        exact Finset.sum_eq_zero fun j _ ↦ by rw [h j, zero_smul]
      have hcoord : (∑ j : Fin w, c j • std j) i = (c i : ℝ) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp [std]
        · intro j _ hji; simp [std, hji.symm]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      have hge1 : (1 : ℝ) ≤ |(c i : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |c i| := Int.one_le_abs hi
        exact_mod_cast h1
      have hsq : |(c i : ℝ)| ^ 2 ≤ ‖∑ j : Fin w, c j • std j‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hle := Finset.single_le_sum
          (fun j _ ↦ sq_nonneg ‖(∑ k : Fin w, c k • std k) j‖) (Finset.mem_univ i)
        rwa [hcoord, Real.norm_eq_abs] at hle
      have hle_norm : |(c i : ℝ)| ≤ ‖∑ j : Fin w, c j • std j‖ := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
      linarith
  have hbdd : BddAbove {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin w)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        r = (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ))} := by
    refine ⟨(w : ℝ), ?_⟩
    rintro r ⟨M, _, _, rfl⟩
    exact hermiteRatio_le_dim hw M
  have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin w)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        r = (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ))} :=
    ⟨L, hdisc, hlat, by rw [hmin, hvol]; simp⟩
  exact le_csSup hbdd hmem

/-- Exact defining inequality of the Hermite constant `γ_w` on any full-rank basis `b` of `ℝ^w`:
`λ₁(L)² ≤ γ_w · Vol(L)^{2/w}`. -/
theorem minimum_sq_le_hermiteConst_mul_basisVol {w : ℕ} (hw : 0 < w)
    {b : Fin w → EuclideanSpace ℝ (Fin w)} (hb : LinearIndependent ℝ b) :
    (ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ 2 ≤
      hermiteConst w * basisVol b ^ ((2 : ℝ) / (w : ℝ)) := by
  have _ : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  obtain ⟨hdisc, hlat⟩ := discrete_and_isZLattice_span hb
  let L := Submodule.span ℤ (Set.range b)
  have hvol : ZLattice.covolume L = basisVol b := covolume_span_eq_basisVol hb
  have hbdd : BddAbove {r : ℝ | ∃ (M : Submodule ℤ (EuclideanSpace ℝ (Fin w)))
      (_ : DiscreteTopology M) (_ : IsZLattice ℝ M),
        r = (ZLattice.minimum M) ^ 2 / (ZLattice.covolume M) ^ ((2 : ℝ) / (w : ℝ))} := by
    refine ⟨(w : ℝ), ?_⟩
    rintro r ⟨M, _, _, rfl⟩
    exact hermiteRatio_le_dim hw M
  have hle : (ZLattice.minimum L) ^ 2 / (ZLattice.covolume L) ^ ((2 : ℝ) / (w : ℝ)) ≤
      hermiteConst w := le_csSup hbdd ⟨L, hdisc, hlat, rfl⟩
  rw [hvol] at hle
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (basisVol_pos hb) _)).mp hle

private theorem sq_le_two_pow_of_ge_four_sr : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h2k _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For every `Υ > 1`, there exists a block size `w ≥ 2` with `γ_w^{1/(w-1)} < Υ`
(`main.tex:1238-1241`). -/
theorem exists_blockSize_lt {Υ : ℝ} (hΥ : 1 < Υ) :
    ∃ w : ℕ, 2 ≤ w ∧ hermiteConst w ^ ((1 : ℝ) / ((w : ℝ) - 1)) < Υ := by
  have hε : 0 < Υ - 1 := sub_pos.mpr hΥ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (Υ - 1))
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 1 / (Υ - 1) := by positivity
    linarith
  have hΥk : (2 : ℝ) ≤ Υ ^ k := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ Υ - 1) k
    have h1 : (1 : ℝ) < (k : ℝ) * (Υ - 1) := (div_lt_iff₀ hε).mp hk
    have h2 : 1 + (Υ - 1) = Υ := by ring
    rw [h2] at hbern
    linarith
  let w : ℕ := 8 * k ^ 2 + 16 * k + 2
  have hw_def : w = 8 * k ^ 2 + 16 * k + 2 := rfl
  have hw2 : 2 ≤ w := by omega
  let m : ℕ := w / (2 * k)
  have hm_def : m = w / (2 * k) := rfl
  have hm_ge : 4 * k + 8 ≤ m := by
    have hle : (4 * k + 8) * (2 * k) ≤ w := by nlinarith [hw_def]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hle
  have hw_lt_m2 : w < m ^ 2 := by
    have hw_lt : w < (m + 1) * (2 * k) := by
      have hdm := Nat.div_add_mod w (2 * k)
      have hmod := Nat.mod_lt w (by omega : 0 < 2 * k)
      nlinarith [hm_def]
    nlinarith
  have hm2_le : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast sq_le_two_pow_of_ge_four_sr m (by omega)
  have hkm_le : (k * m : ℝ) ≤ (w : ℝ) - 1 := by
    have h1 : 2 * (k * m) ≤ w := by
      have hdm := Nat.div_mul_le_self w (2 * k)
      nlinarith [hm_def]
    have h2 : k * m ≤ w - 1 := by omega
    have h2' : ((k * m : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one] at h2'
    exact h2'
  have hw_lt_pow : (w : ℝ) < Υ ^ ((w : ℝ) - 1) := by
    have hw_lt_r : (w : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast hw_lt_m2
    calc
      (w : ℝ) < (m : ℝ) ^ 2 := hw_lt_r
      _ ≤ (2 : ℝ) ^ m := hm2_le
      _ ≤ (Υ ^ k) ^ m := pow_le_pow_left₀ zero_le_two hΥk m
      _ = Υ ^ (k * m) := (pow_mul Υ k m).symm
      _ = Υ ^ ((k * m : ℕ) : ℝ) := (Real.rpow_natCast Υ (k * m)).symm
      _ ≤ Υ ^ ((w : ℝ) - 1) := by
          apply Real.rpow_le_rpow_of_exponent_le hΥ.le
          simpa [Nat.cast_mul] using hkm_le
  refine ⟨w, hw2, ?_⟩
  have hγ_le : hermiteConst w ≤ (w : ℝ) := hermiteConst_le (by omega)
  have hγ_pos : 0 < hermiteConst w := lt_of_lt_of_le zero_lt_one (one_le_hermiteConst (by omega))
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    linarith
  have hlt_pow : hermiteConst w < Υ ^ ((w : ℝ) - 1) := lt_of_le_of_lt hγ_le hw_lt_pow
  have hrpow := Real.rpow_lt_rpow hγ_pos.le hlt_pow (one_div_pos.mpr hw1_pos)
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Υ),
    mul_one_div_cancel hw1_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- The smallest block size `w ≥ 2` satisfying `γ_w^{1/(w-1)} < Υ` (and `2` if `Υ ≤ 1`),
following `main.tex:1238-1241`. -/
noncomputable def blockSizeFor (Υ : ℝ) : ℕ := by
  classical
  exact if h : 1 < Υ then Nat.find (exists_blockSize_lt h) else 2

/-- For every `Υ > 1`, `blockSizeFor Υ ≥ 2` and `γ_{w}^{1/(w-1)} < Υ`. -/
theorem blockSizeFor_spec {Υ : ℝ} (hΥ : 1 < Υ) :
    2 ≤ blockSizeFor Υ ∧
      hermiteConst (blockSizeFor Υ) ^ ((1 : ℝ) / ((blockSizeFor Υ : ℝ) - 1)) < Υ := by
  classical
  unfold blockSizeFor
  simp only [hΥ, ↓reduceDIte]
  exact Nat.find_spec (exists_blockSize_lt hΥ)

/-! ### Projected block bases in the orthonormal GSO frame -/

/-- Orthonormal Gram–Schmidt frame `u_t = ‖b*_{s+t}‖⁻¹ • b*_{s+t}` for the block `[s, s+k)`. -/
noncomputable def gsoFrame {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (t : Fin k) : EuclideanSpace ℝ (Fin n) :=
  (‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖⁻¹) • gramSchmidt ℝ b ⟨s + t.val, by omega⟩

/-- Definitional formula for `gsoFrame`. -/
theorem gsoFrame_eq {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (t : Fin k) :
    gsoFrame b s k hsk t =
      (‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖⁻¹) • gramSchmidt ℝ b ⟨s + t.val, by omega⟩ := by
  rfl

/-- Projected block basis `π_s(b_s, …, b_{s+k-1})` represented isometrically in
`EuclideanSpace ℝ (Fin k)` via coordinates in the orthonormal frame `gsoFrame b s k hsk`. -/
noncomputable def projBlockBasis {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (i : Fin k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j : Fin k ↦
    inner ℝ (b ⟨s + i.val, by omega⟩) (gsoFrame b s k hsk j)

/-- Coordinate evaluation of `projBlockBasis`. -/
@[simp]
theorem projBlockBasis_apply {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) (i j : Fin k) :
    projBlockBasis b s k hsk i j =
      inner ℝ (b ⟨s + i.val, by omega⟩) (gsoFrame b s k hsk j) := by rfl

/-- `projBlockBasis` is lower triangular: entries above the diagonal (`i < j`) vanish. -/
theorem projBlockBasis_eq_zero_of_lt {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (s k : ℕ) (hsk : s + k ≤ n) {i j : Fin k} (hij : i < j) :
    projBlockBasis b s k hsk i j = 0 := by
  simp only [projBlockBasis_apply, gsoFrame, inner_smul_right]
  have hlt : (⟨s + i.val, by omega⟩ : Fin n) < ⟨s + j.val, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  rw [real_inner_comm, gramSchmidt_inv_triangular ℝ b hlt, mul_zero]

/-- Diagonal entries of `projBlockBasis` equal `‖b*_{s+i}‖`. -/
theorem projBlockBasis_diag {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (i : Fin k) :
    projBlockBasis b s k hsk i i = ‖gramSchmidt ℝ b ⟨s + i.val, by omega⟩‖ := by
  let idx : Fin n := ⟨s + i.val, by omega⟩
  have hpos : 0 < ‖gramSchmidt ℝ b idx‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero idx hb)
  have hsub : b idx - gramSchmidt ℝ b idx ∈ Submodule.span ℝ (b '' Set.Iio idx) := by
    simpa using neg_mem (gramSchmidt_sub_mem_span_Iio ℝ b idx)
  have horth : inner ℝ (b idx - gramSchmidt ℝ b idx) (gramSchmidt ℝ b idx) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hsub
    rintro _ ⟨m, hm, rfl⟩
    rw [real_inner_comm]
    exact gramSchmidt_inv_triangular ℝ b hm
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth
  have hbi : inner ℝ (b idx) (gramSchmidt ℝ b idx) = ‖gramSchmidt ℝ b idx‖ ^ 2 := by linarith
  simp only [projBlockBasis_apply, gsoFrame, inner_smul_right]
  change ‖gramSchmidt ℝ b idx‖⁻¹ * inner ℝ (b idx) (gramSchmidt ℝ b idx) = ‖gramSchmidt ℝ b idx‖
  rw [hbi, sq]
  field_simp [hpos.ne']

/-- Strictly lower-triangular entries (`j < i`) equal `μ_{s+i, s+j} · ‖b*_{s+j}‖`. -/
theorem projBlockBasis_lower {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) {i j : Fin k} (hji : j < i) :
    projBlockBasis b s k hsk i j =
      gramSchmidtCoeff ℝ b ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩ *
        ‖gramSchmidt ℝ b ⟨s + j.val, by omega⟩‖ := by
  let idxi : Fin n := ⟨s + i.val, by omega⟩
  let idxj : Fin n := ⟨s + j.val, by omega⟩
  have hpos : 0 < ‖gramSchmidt ℝ b idxj‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero idxj hb)
  have htri := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b idxi
  have hinner : inner ℝ (b idxi) (gramSchmidt ℝ b idxj) =
      gramSchmidtCoeff ℝ b idxi idxj * ‖gramSchmidt ℝ b idxj‖ ^ 2 := by
    rw [htri, inner_add_left, gramSchmidt_orthogonal ℝ b (by
      intro h; have := congrArg Fin.val h; dsimp [idxi, idxj] at this; omega), zero_add, sum_inner]
    rw [Finset.sum_eq_single idxj]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    · intro m _ hm
      rw [inner_smul_left, RCLike.conj_to_real, gramSchmidt_orthogonal ℝ b hm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (by omega))) hnot
  simp only [projBlockBasis_apply, gsoFrame, inner_smul_right]
  change ‖gramSchmidt ℝ b idxj‖⁻¹ * inner ℝ (b idxi) (gramSchmidt ℝ b idxj) =
    gramSchmidtCoeff ℝ b idxi idxj * ‖gramSchmidt ℝ b idxj‖
  rw [hinner, sq]
  field_simp [hpos.ne']

/-- Determinant of `basisMatrix (projBlockBasis b s k hsk)` equals `∏_{t < k} ‖b*_{s+t}‖`. -/
theorem det_basisMatrix_projBlockBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) :
    (basisMatrix (projBlockBasis b s k hsk)).det =
      ∏ t : Fin k, ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ := by
  have hlt : (basisMatrix (projBlockBasis b s k hsk)).IsLowerTriangular := by
    intro i j hij
    rw [basisMatrix_apply]
    exact projBlockBasis_eq_zero_of_lt b s k hsk hij
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simpa [basisMatrix_apply] using projBlockBasis_diag hb s k hsk t

/-- `projBlockBasis b s k hsk` is linearly independent over `ℝ`. -/
theorem linearIndependent_projBlockBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) :
    LinearIndependent ℝ (projBlockBasis b s k hsk) := by
  rw [linearIndependent_iff_det_basisMatrix_ne_zero, det_basisMatrix_projBlockBasis hb s k hsk]
  exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ norm_ne_zero_iff.mpr (gramSchmidt_ne_zero _ hb)

/-- Volume of the projected block lattice equals `∏_{t < k} ‖b*_{s+t}‖`. -/
theorem basisVol_projBlockBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) :
    basisVol (projBlockBasis b s k hsk) =
      ∏ t : Fin k, ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ := by
  rw [basisVol_eq_abs_det, det_basisMatrix_projBlockBasis hb s k hsk,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

/-- GSO vectors of `projBlockBasis b s k hsk` are `‖b*_{s+t}‖ • e_t`. -/
theorem gramSchmidt_projBlockBasis {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (s k : ℕ) (hsk : s + k ≤ n) (t : Fin k) :
    gramSchmidt ℝ (projBlockBasis b s k hsk) t =
      ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ • EuclideanSpace.single t (1 : ℝ) := by
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · -- Show `‖b*_{s+t}‖ • e_t - projBlockBasis ... t ∈ span ℝ (projBlockBasis '' Iio t)`.
    have he_mem_nat : ∀ mVal : ℕ, ∀ (hm : mVal < k), (⟨mVal, hm⟩ : Fin k) < t →
        EuclideanSpace.single (⟨mVal, hm⟩ : Fin k) (1 : ℝ) ∈
          Submodule.span ℝ (projBlockBasis b s k hsk '' Set.Iio t) := by
      intro mVal
      induction mVal using Nat.strong_induction_on with
      | ind mVal ih =>
        intro hm hmt
        let m : Fin k := ⟨mVal, hm⟩
        have hpos : 0 < ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ :=
          norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
        have hdecomp : projBlockBasis b s k hsk m =
            ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ • EuclideanSpace.single m (1 : ℝ) +
              ∑ r ∈ Finset.Iio m,
                projBlockBasis b s k hsk m r • EuclideanSpace.single r (1 : ℝ) := by
          ext j
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
          rcases lt_trichotomy j m with hlt | rfl | hgt
          · have h1 : (if j = m then ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ else 0) = 0 := by
              simp [hlt.ne]
            rw [h1, zero_add, Finset.sum_eq_single j]
            · simp
            · intro r _ hrj; simp [hrj.symm]
            · intro hj; exact absurd (Finset.mem_Iio.mpr hlt) hj
          · have hsum0 :
                ∑ r ∈ Finset.Iio m, (if m = r then projBlockBasis b s k hsk m r else 0) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_Iio.mp hr).ne']
            rw [hsum0, add_zero]
            simpa using projBlockBasis_diag hb s k hsk m
          · have h1 : (if j = m then ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ else 0) = 0 := by
              simp [hgt.ne']
            have hsum0 :
                ∑ r ∈ Finset.Iio m, (if j = r then projBlockBasis b s k hsk m r else 0) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by simp [(lt_trans (Finset.mem_Iio.mp hr) hgt).ne']
            rw [h1, hsum0, add_zero]
            exact projBlockBasis_eq_zero_of_lt b s k hsk hgt
        have hbm : projBlockBasis b s k hsk m ∈
            Submodule.span ℝ (projBlockBasis b s k hsk '' Set.Iio t) :=
          Submodule.subset_span ⟨m, hmt, rfl⟩
        have hsum_mem : (∑ r ∈ Finset.Iio m,
            projBlockBasis b s k hsk m r • EuclideanSpace.single r (1 : ℝ)) ∈
            Submodule.span ℝ (projBlockBasis b s k hsk '' Set.Iio t) :=
          Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
            (ih r.val (Fin.lt_def.mp (Finset.mem_Iio.mp hr)) r.isLt
              (lt_trans (Finset.mem_Iio.mp hr) hmt))
        have hscaled : ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ • EuclideanSpace.single m (1 : ℝ) ∈
            Submodule.span ℝ (projBlockBasis b s k hsk '' Set.Iio t) := by
          have : ‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖ • EuclideanSpace.single m (1 : ℝ) =
              projBlockBasis b s k hsk m -
                ∑ r ∈ Finset.Iio m,
                  projBlockBasis b s k hsk m r • EuclideanSpace.single r (1 : ℝ) :=
            eq_sub_of_add_eq hdecomp.symm
          rw [this]
          exact Submodule.sub_mem _ hbm hsum_mem
        have hinv := Submodule.smul_mem _ (‖gramSchmidt ℝ b ⟨s + m.val, by omega⟩‖⁻¹) hscaled
        rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
    have hdiff : ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ • EuclideanSpace.single t (1 : ℝ) -
        projBlockBasis b s k hsk t =
        -(∑ r ∈ Finset.Iio t, projBlockBasis b s k hsk t r • EuclideanSpace.single r (1 : ℝ)) := by
      ext j
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      rcases lt_trichotomy j t with hlt | rfl | hgt
      · have h1 : (if j = t then ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ else 0) = 0 := by
          simp [hlt.ne]
        rw [h1, zero_sub, Finset.sum_eq_single j]
        · simp
        · intro r _ hrj; simp [hrj.symm]
        · intro hj; exact absurd (Finset.mem_Iio.mpr hlt) hj
      · have hsum0 :
            ∑ r ∈ Finset.Iio j, (if j = r then projBlockBasis b s k hsk j r else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_Iio.mp hr).ne']
        rw [hsum0, neg_zero, projBlockBasis_diag hb s k hsk j]
        simp
      · have h1 : (if j = t then ‖gramSchmidt ℝ b ⟨s + t.val, by omega⟩‖ else 0) = 0 := by
          simp [hgt.ne']
        have hsum0 :
            ∑ r ∈ Finset.Iio t, (if j = r then projBlockBasis b s k hsk t r else 0) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by simp [(lt_trans (Finset.mem_Iio.mp hr) hgt).ne']
        rw [h1, hsum0, neg_zero, zero_sub, neg_eq_zero]
        exact projBlockBasis_eq_zero_of_lt b s k hsk hgt
    rw [hdiff]
    exact neg_mem (Submodule.sum_mem _ fun r hr ↦
      Submodule.smul_mem _ _ (he_mem_nat r.val r.isLt (Finset.mem_Iio.mp hr)))
  · rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨m, hm, rfl⟩
    rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
      projBlockBasis_eq_zero_of_lt b s k hsk hm, mul_zero]

/-! ### Block-Mordell (slide) reduced basis and Claim 5.2 (`main.tex:1243-1259`) -/

/-- A basis `b : Fin n → ℝ^n` is *block-Mordell-reduced* (slide-reduced, Gama–Nguyen 2008 /
Nguyen–Vallée Ch. 2 Algorithm 6) with block size `w` if it is size-reduced, every primal block
`[q w, min((q+1) w, n))` is HKZ-reduced, and every shifted block `[q w + 1, (q+1) w]` is
dual-SVP reduced. -/
structure IsBlockMordellReduced {n : ℕ} (w : ℕ) (b : Fin n → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Size reduction: `|μᵢⱼ| ≤ 1 / 2` for `j < i`. -/
  sizeReduced : ∀ i j : Fin n, j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2
  /-- Primal HKZ reduction on every block `[q w, min((q+1) w, n))`. -/
  primalHKZ : ∀ (q s : ℕ) (_ : q * w ≤ s) (hs_hi : s < min ((q + 1) * w) n),
    let k := min ((q + 1) * w) n - s
    ∀ hsk : s + k ≤ n,
      ‖gramSchmidt ℝ b ⟨s, by omega⟩‖ =
        ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b s k hsk)))
  /-- Dual SVP reduction on every shifted block `[q w + 1, (q+1) w]` with `(q+1) w < n`. -/
  dualDSVP : ∀ (q : ℕ) (hq : (q + 1) * w < n),
    let s := q * w + 1
    ∀ hsw : s + w ≤ n,
      ‖gramSchmidt ℝ b ⟨(q + 1) * w, hq⟩‖⁻¹ =
        ZLattice.minimum
          (Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b s w hsw))))

/-- Claim 5.2 (Primal–Dual inequality, `ineq:block-ineq`, `main.tex:1248-1255`, Lemma 11 /
Eq. (2.48) of Nguyen–Vallée 2010): in any linearly independent block-Mordell-reduced basis of
block size `w ≥ 2`, for every `j` with `w ∣ j` and `j + w < n`,
`‖b*ⱼ‖ / ‖b*_{j+w}‖ ≤ γ_w^{w / (w - 1)}`. -/
theorem claim_primal_dual_ineq {n w : ℕ} (hw : 2 ≤ w)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hbm : IsBlockMordellReduced w b) {j : ℕ} (hdvd : w ∣ j) (hjw : j + w < n) :
    ‖gramSchmidt ℝ b ⟨j, by omega⟩‖ / ‖gramSchmidt ℝ b ⟨j + w, hjw⟩‖ ≤
      hermiteConst w ^ ((w : ℝ) / ((w : ℝ) - 1)) := by
  rcases hdvd with ⟨q, rfl⟩
  have hqw : q * w = w * q := Nat.mul_comm q w
  have hw_pos : 0 < w := by omega
  have hwR_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hγ_pos : 0 < hermiteConst w := lt_of_lt_of_le zero_lt_one (one_le_hermiteConst hw_pos)
  have hmin_eq : min ((q + 1) * w) n = w * q + w := by
    have : (q + 1) * w = w * q + w := by ring
    omega
  -- Primal SVP on `[w*q, w*q + w)`.
  have hsk1 : w * q + w ≤ n := by omega
  have hprimal_eq : ‖gramSchmidt ℝ b ⟨w * q, by omega⟩‖ =
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b (w * q) w hsk1))) := by
    have hk_eq : min ((q + 1) * w) n - w * q = w := by omega
    have hproj_eq : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (h1 : w * q + k₁ ≤ n) (h2 : w * q + k₂ ≤ n),
        ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b (w * q) k₁ h1))) =
          ZLattice.minimum (Submodule.span ℤ (Set.range (projBlockBasis b (w * q) k₂ h2))) := by
      rintro k₁ k₂ rfl h1 h2; rfl
    rw [hproj_eq hk_eq.symm hsk1 (by omega)]
    exact hbm.primalHKZ q (w * q) (by omega) (by omega) (by omega)
  have hli1 := linearIndependent_projBlockBasis hb (w * q) w hsk1
  have hprimal_sq := minimum_sq_le_hermiteConst_mul_basisVol hw_pos hli1
  rw [← hprimal_eq, basisVol_projBlockBasis hb (w * q) w hsk1] at hprimal_sq
  -- Dual DSVP on `[w*q + 1, w*q + 1 + w)`.
  have hq_lt : (q + 1) * w < n := by
    have : (q + 1) * w = w * q + w := by ring
    omega
  have hsw2 : (w * q + 1) + w ≤ n := by omega
  have hdual_eq : ‖gramSchmidt ℝ b ⟨w * q + w, hjw⟩‖⁻¹ =
      ZLattice.minimum
        (Submodule.span ℤ (Set.range (revDualBasis (projBlockBasis b (w * q + 1) w hsw2)))) := by
    have h1 : (⟨w * q + w, hjw⟩ : Fin n) = ⟨(q + 1) * w, hq_lt⟩ := Fin.ext (by dsimp; ring)
    have hsw2' : (q * w + 1) + w ≤ n := by omega
    have h2 : projBlockBasis b (w * q + 1) w hsw2 = projBlockBasis b (q * w + 1) w hsw2' := by
      funext i; ext j
      simp only [projBlockBasis_apply, gsoFrame, inner_smul_right]
      have hEq : ∀ t : Fin w, (⟨w * q + 1 + t.val, by omega⟩ : Fin n) =
          ⟨q * w + 1 + t.val, by omega⟩ := fun t ↦ Fin.ext (by dsimp; ring)
      rw [hEq i, hEq j]
    rw [h1, h2]
    exact hbm.dualDSVP q hq_lt hsw2'
  have hli2 := linearIndependent_projBlockBasis hb (w * q + 1) w hsw2
  have hdual_sq := minimum_sq_le_hermiteConst_mul_basisVol hw_pos
    (linearIndependent_revDualBasis hli2)
  rw [← hdual_eq] at hdual_sq
  have hvol_dual : basisVol (revDualBasis (projBlockBasis b (w * q + 1) w hsw2)) =
      (∏ t : Fin w, ‖gramSchmidt ℝ b ⟨w * q + 1 + t.val, by omega⟩‖)⁻¹ := by
    have hmul := basisVol_mul_revDualBasis hli2
    rw [basisVol_projBlockBasis hb (w * q + 1) w hsw2] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hvol_dual] at hdual_sq
  -- Separate the shared middle product `M = ∏_{t=1}^{w-1} ‖b*_{w*q + t}‖`.
  let A : ℝ := ‖gramSchmidt ℝ b ⟨w * q, by omega⟩‖
  let B : ℝ := ‖gramSchmidt ℝ b ⟨w * q + w, hjw⟩‖
  let M : ℝ := ∏ t : Fin (w - 1), ‖gramSchmidt ℝ b ⟨w * q + 1 + t.val, by omega⟩‖
  have hA_pos : 0 < A := norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
  have hB_pos : 0 < B := norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
  have hM_pos : 0 < M := Finset.prod_pos fun _ _ ↦ norm_pos_iff.mpr (gramSchmidt_ne_zero _ hb)
  have hprod1 : (∏ t : Fin w, ‖gramSchmidt ℝ b ⟨w * q + t.val, by omega⟩‖) = A * M := by
    have heq : ∏ t : Fin w, ‖gramSchmidt ℝ b ⟨w * q + t.val, by omega⟩‖ =
        ‖gramSchmidt ℝ b ⟨w * q + 0, by omega⟩‖ *
          ∏ t : Fin (w - 1), ‖gramSchmidt ℝ b ⟨w * q + (t.val + 1), by omega⟩‖ := by
      have hw_succ : w = (w - 1) + 1 := by omega
      let e : Fin w ≃ Option (Fin (w - 1)) :=
        { toFun := fun t ↦ if ht : t.val = 0 then none else some ⟨t.val - 1, by omega⟩
          invFun := fun o ↦ o.elim ⟨0, hw_pos⟩ fun r ↦ ⟨r.val + 1, by omega⟩
          left_inv := fun t ↦ by
            by_cases ht : t.val = 0
            · simp only [ht, ↓reduceDIte, Option.elim_none]; ext; dsimp; omega
            · simp only [ht, ↓reduceDIte, Option.elim_some]; ext; dsimp; omega
          right_inv := fun o ↦ by
            cases o with
            | none => simp
            | some r => simp }
      rw [Fintype.prod_equiv e _
        (fun o ↦ o.elim ‖gramSchmidt ℝ b ⟨w * q + 0, by omega⟩‖
          fun r ↦ ‖gramSchmidt ℝ b ⟨w * q + (r.val + 1), by omega⟩‖) (fun t ↦ by
            by_cases ht : t.val = 0
            · simp only [e, Equiv.coe_fn_mk, ht, ↓reduceDIte, Option.elim_none]
            · simp only [e, Equiv.coe_fn_mk, ht, ↓reduceDIte, Option.elim_some]
              congr 2; ext; dsimp; omega)]
      rw [Fintype.prod_option]; simp
    rw [heq]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 2; ext; dsimp; omega
  have hprod2 : (∏ t : Fin w, ‖gramSchmidt ℝ b ⟨w * q + 1 + t.val, by omega⟩‖) = M * B := by
    let e : Fin w ≃ Option (Fin (w - 1)) :=
      { toFun := fun t ↦ if ht : t.val = w - 1 then none else some ⟨t.val, by omega⟩
        invFun := fun o ↦ o.elim ⟨w - 1, by omega⟩ fun r ↦ ⟨r.val, by omega⟩
        left_inv := fun t ↦ by
          by_cases ht : t.val = w - 1
          · simp only [ht, ↓reduceDIte, Option.elim_none]; ext; dsimp; omega
          · simp only [ht, ↓reduceDIte, Option.elim_some]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some r => simp [show r.val ≠ w - 1 by omega] }
    rw [Fintype.prod_equiv e _
      (fun o ↦ o.elim B fun r ↦ ‖gramSchmidt ℝ b ⟨w * q + 1 + r.val, by omega⟩‖) (fun t ↦ by
        by_cases ht : t.val = w - 1
        · simp only [e, Equiv.coe_fn_mk, ht, ↓reduceDIte, Option.elim_none, B]
          congr 2; ext; dsimp; omega
        · simp only [e, Equiv.coe_fn_mk, ht, ↓reduceDIte, Option.elim_some])]
    simp only [Fintype.prod_option, Option.elim_some, Option.elim_none, M]
    rw [mul_comm]
  -- Raise both Hermite inequalities to the `(w / 2)`-th power and combine.
  have hstep1 : A ^ (w - 1) ≤ hermiteConst w ^ ((w : ℝ) / 2) * M := by
    have hp1 : A ^ 2 ≤ hermiteConst w * (A * M) ^ ((2 : ℝ) / (w : ℝ)) := by
      simpa [A, hprod1] using hprimal_sq
    have hpow := Real.rpow_le_rpow (sq_nonneg A) hp1 (by positivity : (0 : ℝ) ≤ (w : ℝ) / 2)
    rw [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A * M),
      show (2 : ℝ) / (w : ℝ) * ((w : ℝ) / 2) = 1 by field_simp [hwR_pos.ne'],
      Real.rpow_one] at hpow
    have hlhs : (A ^ 2) ^ ((w : ℝ) / 2) = A ^ w := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]
      have : ((2 : ℕ) : ℝ) * ((w : ℝ) / 2) = (w : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hlhs, show A ^ w = A * A ^ (w - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ']] at hpow
    have : A * A ^ (w - 1) ≤ A * (hermiteConst w ^ ((w : ℝ) / 2) * M) := by linarith
    exact le_of_mul_le_mul_left this hA_pos
  have hstep2 : M ≤ hermiteConst w ^ ((w : ℝ) / 2) * B ^ (w - 1) := by
    have hp2 : B⁻¹ ^ 2 ≤ hermiteConst w * (M * B)⁻¹ ^ ((2 : ℝ) / (w : ℝ)) := by
      simpa [B, hprod2] using hdual_sq
    have hpow := Real.rpow_le_rpow (sq_nonneg B⁻¹) hp2 (by positivity : (0 : ℝ) ≤ (w : ℝ) / 2)
    rw [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M * B)⁻¹),
      show (2 : ℝ) / (w : ℝ) * ((w : ℝ) / 2) = 1 by field_simp [hwR_pos.ne'],
      Real.rpow_one] at hpow
    have hlhs : (B⁻¹ ^ 2) ^ ((w : ℝ) / 2) = (B ^ w)⁻¹ := by
      rw [← Real.rpow_natCast B⁻¹ 2, ← Real.rpow_mul (by positivity)]
      have : ((2 : ℕ) : ℝ) * ((w : ℝ) / 2) = (w : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, inv_pow]
    rw [hlhs, mul_inv] at hpow
    have hB_pow : B ^ w = B * B ^ (w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ']
    have hmul_pos : 0 < M * B ^ w := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpow hmul_pos.le
    have hl : M * B ^ w * (B ^ w)⁻¹ = M := by field_simp [hB_pos.ne']
    have hr : M * B ^ w * (hermiteConst w ^ ((w : ℝ) / 2) * (M⁻¹ * B⁻¹)) =
        hermiteConst w ^ ((w : ℝ) / 2) * B ^ (w - 1) := by
      rw [hB_pow]; field_simp [hM_pos.ne', hB_pos.ne']
    linarith
  -- Multiply both steps and take `(w - 1)`-th root.
  have hcomb : (A / B) ^ (w - 1) ≤ hermiteConst w ^ (w : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hB_pos _)]
    calc
      A ^ (w - 1) ≤ hermiteConst w ^ ((w : ℝ) / 2) * M := hstep1
      _ ≤ hermiteConst w ^ ((w : ℝ) / 2) * (hermiteConst w ^ ((w : ℝ) / 2) * B ^ (w - 1)) := by
          gcongr
      _ = (hermiteConst w ^ ((w : ℝ) / 2) * hermiteConst w ^ ((w : ℝ) / 2)) * B ^ (w - 1) := by
          ring
      _ = hermiteConst w ^ (w : ℝ) * B ^ (w - 1) := by
          rw [← Real.rpow_add hγ_pos, add_halves]
  have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (A / B) ^ (w - 1)) hcomb
    (one_div_pos.mpr hw1_pos).le
  have hl : ((A / B) ^ (w - 1)) ^ ((1 : ℝ) / ((w : ℝ) - 1)) = A / B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub hw_pos, Nat.cast_one,
      mul_one_div_cancel hw1_pos.ne', Real.rpow_one]
  have hr : (hermiteConst w ^ (w : ℝ)) ^ ((1 : ℝ) / ((w : ℝ) - 1)) =
      hermiteConst w ^ ((w : ℝ) / ((w : ℝ) - 1)) := by
    rw [← Real.rpow_mul hγ_pos.le, mul_one_div]
  rw [hl, hr] at hrpow
  exact hrpow

/-- Every block-Mordell-reduced basis (`w ≥ 2`) is automatically `(1, 1/2)`-LLL reduced
(`main.tex:1257-1259`). -/
theorem IsBlockMordellReduced.isLLLReduced_one {n w : ℕ} (hw : 2 ≤ w)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (hbm : IsBlockMordellReduced w b) :
    IsLLLReduced 1 (1 / 2) b where
  sizeReduced := hbm.sizeReduced
  lovasz i j hij := by
    have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
    by_cases hdvd : w ∣ (j : ℕ)
    · -- Block boundary `j = (q + 1) * w`: deduce Lovász from `dualDSVP` on `[q*w + 1, (q+1)*w]`.
      obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      let q : ℕ := m - 1
      have hj_eq : (j : ℕ) = (q + 1) * w := by
        have : m = q + 1 := by omega
        rw [hm, this, mul_comm]
      have hq_lt : (q + 1) * w < n := by omega
      let s : ℕ := q * w + 1
      have hsw : s + w ≤ n := by
        have : (q + 1) * w = q * w + w := by ring
        omega
      let P := projBlockBasis b s w hsw
      have hliP := linearIndependent_projBlockBasis hb s w hsw
      have hi_val : (i : ℕ) = s + (w - 2) := by
        have : (q + 1) * w = q * w + w := by ring
        omega
      have hj_val : (j : ℕ) = s + (w - 1) := by
        have : (q + 1) * w = q * w + w := by ring
        omega
      have hni_pos : 0 < ‖gramSchmidt ℝ b i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hb)
      have hnj_pos : 0 < ‖gramSchmidt ℝ b j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hb)
      -- Explicit formula for the `(w - 2)`-th dual basis vector `d_{w-2}` of `P`.
      let dvec : EuclideanSpace ℝ (Fin w) :=
        ‖gramSchmidt ℝ b i‖⁻¹ • EuclideanSpace.single ⟨w - 2, by omega⟩ (1 : ℝ) -
          (gramSchmidtCoeff ℝ b j i / ‖gramSchmidt ℝ b j‖) •
            EuclideanSpace.single ⟨w - 1, by omega⟩ (1 : ℝ)
      have hdvec_eq : dvec = dualBasis P ⟨w - 2, by omega⟩ := by
        have horth : ∀ t : Fin w, inner ℝ (P t) (dvec - dualBasis P ⟨w - 2, by omega⟩) = 0 := by
          intro t
          rw [inner_sub_right, inner_dualBasis hliP t ⟨w - 2, by omega⟩, inner_sub_right,
            inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
            EuclideanSpace.inner_single_right, one_mul, one_mul,
            RCLike.conj_to_real, RCLike.conj_to_real]
          by_cases ht1 : t = ⟨w - 2, by omega⟩
          · subst ht1
            simp only [↓reduceIte]
            have hdiag : P ⟨w - 2, by omega⟩ ⟨w - 2, by omega⟩ = ‖gramSchmidt ℝ b i‖ := by
              rw [projBlockBasis_diag hb s w hsw]
              congr 2; ext; dsimp; omega
            have hzero : P ⟨w - 2, by omega⟩ ⟨w - 1, by omega⟩ = 0 :=
              projBlockBasis_eq_zero_of_lt b s w hsw (Fin.mk_lt_mk.mpr (by omega))
            rw [hdiag, hzero, mul_zero, sub_zero, inv_mul_cancel₀ hni_pos.ne', sub_self]
          · simp only [ht1, ↓reduceIte, sub_zero]
            by_cases ht2 : t = ⟨w - 1, by omega⟩
            · rw [ht2]
              have hlow : P ⟨w - 1, by omega⟩ ⟨w - 2, by omega⟩ =
                  gramSchmidtCoeff ℝ b j i * ‖gramSchmidt ℝ b i‖ := by
                have h := projBlockBasis_lower hb s w hsw
                  (i := ⟨w - 1, by omega⟩) (j := ⟨w - 2, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
                convert h using 2 <;> [congr 2; congr 2] <;> ext <;> dsimp <;> omega
              have hdiag : P ⟨w - 1, by omega⟩ ⟨w - 1, by omega⟩ = ‖gramSchmidt ℝ b j‖ := by
                rw [projBlockBasis_diag hb s w hsw]
                congr 2; ext; dsimp; omega
              rw [hlow, hdiag]
              field_simp [hni_pos.ne', hnj_pos.ne']
              ring
            · have ht_lt : t < ⟨w - 2, by omega⟩ := by
                have h1 : t.val ≠ w - 2 := fun h ↦ ht1 (Fin.ext h)
                have h2 : t.val ≠ w - 1 := fun h ↦ ht2 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              have hz1 : P t ⟨w - 2, by omega⟩ = 0 := projBlockBasis_eq_zero_of_lt b s w hsw ht_lt
              have hz2 : P t ⟨w - 1, by omega⟩ = 0 :=
                projBlockBasis_eq_zero_of_lt b s w hsw
                  (lt_trans ht_lt (Fin.mk_lt_mk.mpr (by omega)))
              rw [hz1, hz2, mul_zero, mul_zero, sub_self]
        have htop : Submodule.span ℝ (Set.range P) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hliP]; simp)
        have hall : ∀ v : EuclideanSpace ℝ (Fin w),
            inner ℝ v (dvec - dualBasis P ⟨w - 2, by omega⟩) = 0 := by
          intro v
          have hv : v ∈ Submodule.span ℝ (Set.range P) := by rw [htop]; trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hv
          rcases hv with ⟨c, rfl⟩
          rw [sum_inner]
          exact Finset.sum_eq_zero fun t _ ↦ by rw [inner_smul_left, horth t, mul_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
      have hdvec_mem : dvec ∈ Submodule.span ℤ (Set.range (revDualBasis P)) := by
        rw [hdvec_eq, span_revDualBasis_eq_dualSubmodule hliP,
          ← span_dualBasis_eq_dualSubmodule hliP]
        exact Submodule.subset_span ⟨⟨w - 2, by omega⟩, rfl⟩
      have hdvec_ne : dvec ≠ 0 := by
        rw [hdvec_eq]
        exact (linearIndependent_dualBasis hliP).ne_zero ⟨w - 2, by omega⟩
      have hmin_le : ‖gramSchmidt ℝ b j‖⁻¹ ≤ ‖dvec‖ := by
        have hdual := hbm.dualDSVP q hq_lt hsw
        have hjeq : (⟨(q + 1) * w, hq_lt⟩ : Fin n) = j := Fin.ext hj_eq.symm
        rw [hjeq] at hdual
        rw [hdual]
        exact ZLattice.minimum_le_norm hdvec_mem hdvec_ne
      have hdvec_sq : ‖dvec‖ ^ 2 =
          ‖gramSchmidt ℝ b i‖⁻¹ ^ 2 + (gramSchmidtCoeff ℝ b j i / ‖gramSchmidt ℝ b j‖) ^ 2 := by
        have horth_e : inner ℝ
            (‖gramSchmidt ℝ b i‖⁻¹ • EuclideanSpace.single (⟨w - 2, by omega⟩ : Fin w) (1 : ℝ))
            (-((gramSchmidtCoeff ℝ b j i / ‖gramSchmidt ℝ b j‖) •
              EuclideanSpace.single (⟨w - 1, by omega⟩ : Fin w) (1 : ℝ))) = 0 := by
          rw [inner_neg_right, inner_smul_left, inner_smul_right,
            EuclideanSpace.inner_single_right, RCLike.conj_to_real, PiLp.single_apply]
          have hne : (⟨w - 1, by omega⟩ : Fin w) ≠ ⟨w - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_e
        have hd : dvec =
            ‖gramSchmidt ℝ b i‖⁻¹ • EuclideanSpace.single (⟨w - 2, by omega⟩ : Fin w) (1 : ℝ) +
              -((gramSchmidtCoeff ℝ b j i / ‖gramSchmidt ℝ b j‖) •
                EuclideanSpace.single (⟨w - 1, by omega⟩ : Fin w) (1 : ℝ)) := by
          simp [dvec, sub_eq_add_neg]
        rw [hd, sq, hsq, norm_neg, norm_smul, norm_smul, PiLp.norm_single,
          PiLp.norm_single, norm_one, mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, ← sq, ← sq, sq_abs, sq_abs]
      have hsq_le := pow_le_pow_left₀ (by positivity) hmin_le 2
      rw [hdvec_sq] at hsq_le
      have hmul := mul_le_mul_of_nonneg_right hsq_le
        (by positivity : 0 ≤ ‖gramSchmidt ℝ b i‖ ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2)
      have hl : ‖gramSchmidt ℝ b j‖⁻¹ ^ 2 *
          (‖gramSchmidt ℝ b i‖ ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2) = ‖gramSchmidt ℝ b i‖ ^ 2 := by
        field_simp [hnj_pos.ne']
      have hr : (‖gramSchmidt ℝ b i‖⁻¹ ^ 2 +
            (gramSchmidtCoeff ℝ b j i / ‖gramSchmidt ℝ b j‖) ^ 2) *
          (‖gramSchmidt ℝ b i‖ ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2) =
          ‖gramSchmidt ℝ b j‖ ^ 2 + gramSchmidtCoeff ℝ b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
        field_simp [hni_pos.ne', hnj_pos.ne']
      linarith
    · -- Interior of block `q = i / w`: deduce Lovász from `primalHKZ` at `s = i`.
      let q : ℕ := (i : ℕ) / w
      have hq_def : q = (i : ℕ) / w := rfl
      have hmod : (i : ℕ) % w < w - 1 := by
        have hlt_w := Nat.mod_lt (i : ℕ) (by omega : 0 < w)
        by_contra hge
        have heq : (i : ℕ) % w = w - 1 := by omega
        have hdm : w * q + (i : ℕ) % w = (i : ℕ) := by
          rw [hq_def]; exact Nat.div_add_mod (i : ℕ) w
        apply hdvd
        refine ⟨q + 1, ?_⟩
        have : w * (q + 1) = w * q + w := by ring
        omega
      have hi_lo : q * w ≤ (i : ℕ) := by
        have := Nat.div_mul_le_self (i : ℕ) w
        exact this
      have hj_lt_end : (j : ℕ) < min ((q + 1) * w) n := by
        have hdm : w * q + (i : ℕ) % w = (i : ℕ) := by
          rw [hq_def]; exact Nat.div_add_mod (i : ℕ) w
        have h1 : (q + 1) * w = w * q + w := by ring
        omega
      let k : ℕ := min ((q + 1) * w) n - (i : ℕ)
      have hk2 : 2 ≤ k := by omega
      have hsk : (i : ℕ) + k ≤ n := by omega
      let P := projBlockBasis b (i : ℕ) k hsk
      have hliP := linearIndependent_projBlockBasis hb (i : ℕ) k hsk
      have hmin := hbm.primalHKZ q (i : ℕ) hi_lo (by omega) hsk
      have hv_mem : P ⟨1, by omega⟩ ∈ Submodule.span ℤ (Set.range P) :=
        Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
      have hv_ne : P ⟨1, by omega⟩ ≠ 0 := hliP.ne_zero ⟨1, by omega⟩
      have hle : ‖gramSchmidt ℝ b i‖ ≤ ‖P ⟨1, by omega⟩‖ := by
        have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hi_eq] at hmin
        rw [hmin]
        exact ZLattice.minimum_le_norm hv_mem hv_ne
      have hsq_v : ‖P ⟨1, by omega⟩‖ ^ 2 =
          ‖gramSchmidt ℝ b j‖ ^ 2 + gramSchmidtCoeff ℝ b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ t : Fin k, ‖P ⟨1, by omega⟩ t‖ ^ 2 =
            ‖P ⟨1, by omega⟩ ⟨0, by omega⟩‖ ^ 2 + ‖P ⟨1, by omega⟩ ⟨1, by omega⟩‖ ^ 2 := by
          have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hpair]
          · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          · intro t _ ht
            have ht0 : t.val ≠ 0 := fun h ↦ ht (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
            have ht1 : t.val ≠ 1 := fun h ↦
              ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
            have h1t : (⟨1, by omega⟩ : Fin k) < t := Fin.mk_lt_mk.mpr (by omega)
            rw [projBlockBasis_eq_zero_of_lt b (i : ℕ) k hsk h1t, norm_zero, zero_pow two_ne_zero]
        rw [hsum]
        have hi0_eq : (⟨(i : ℕ) + (⟨0, by omega⟩ : Fin k).val, by omega⟩ : Fin n) = i :=
          Fin.ext (by simp)
        have hj1_eq : (⟨(i : ℕ) + (⟨1, by omega⟩ : Fin k).val, by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        have h0 : P ⟨1, by omega⟩ ⟨0, by omega⟩ =
            gramSchmidtCoeff ℝ b j i * ‖gramSchmidt ℝ b i‖ := by
          rw [projBlockBasis_lower hb (i : ℕ) k hsk (Fin.mk_lt_mk.mpr (by omega)), hi0_eq, hj1_eq]
        have h1 : P ⟨1, by omega⟩ ⟨1, by omega⟩ = ‖gramSchmidt ℝ b j‖ := by
          rw [projBlockBasis_diag hb (i : ℕ) k hsk ⟨1, by omega⟩, hj1_eq]
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith


end Papers.arxiv_2408_16108
