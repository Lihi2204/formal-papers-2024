module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Resistance-Regular Graphs

Core definitions and canonical carrier bridges for the formalization of Haritha T and Chithra A,
"On the resistance regular graphs" (`arXiv:2405.18177`).

## Main declarations

- **Resistance distance & matrix**: `resDist`, `resMatrix`, bridges to
  `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance` and
  `(G.lapMatrix ℝ).hermitianPseudoInverse`.
- **Resistance spectrum, spectral radius, energy, Kirchhoff index**: `resEigenvalues`,
  `resSpectrum`, `resSpectralRadius`, `resEnergy`, `kirchhoffIndex`, `resSqSum`.
- **Resistance degrees & regularity**: `resDegree`, `IsResRegularOf`, `IsResRegular`,
  `secondResDegree`, `avgResDegree`, `IsPseudoResRegularOf`, `IsPseudoResRegular`.
- **Walk regularity, double graph, shifted Laplacian inverse**: bridge to
  `SimpleGraph.IsWalkRegular`, `doubleGraph`, `shiftedLaplacianInv`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section Bridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix Laplacian of `G.resistorNetwork 1` coincides with `G.lapMatrix ℝ`. -/
theorem resistorNetwork_one_laplacianMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero]
    have hcond : ∀ k : V, (G.resistorNetwork 1).conductance i k = if G.Adj i k then 1 else 0 := by
      intro k
      by_cases hadj : G.Adj i k
      · simp [hadj]
      · simp [hadj]
    simp_rw [hcond, ← Finset.sum_filter]
    have hnf : Finset.univ.filter (fun k ↦ G.Adj i k) = G.neighborFinset i := by
      ext k; simp [mem_neighborFinset]
    rw [hnf, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  · simp only [hij, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj]

/-- A potential `φ` on `G` is a unit `s`-to-`t` equilibrium potential iff
`G.lapMatrix ℝ *ᵥ φ = unitDemand s t`. -/
theorem isUnitPotential_iff_lapMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (φ : V → ℝ) :
    (G.resistorNetwork 1).IsUnitPotential s t φ ↔ G.lapMatrix ℝ *ᵥ φ = unitDemand s t := by
  rw [← resistorNetwork_one_laplacianMatrix G, ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent,
    funext_iff, ResistorNetwork.isUnitPotential_def]

/-- Shifted Laplacian `(G.resistorNetwork 1).shiftedLaplacian c` equals `G.lapMatrix ℝ + c • J`. -/
private lemma shiftedLaplacian_one_eq (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    (G.resistorNetwork 1).shiftedLaplacian c = G.lapMatrix ℝ + c • allOnesMatrix V := by
  rw [ResistorNetwork.shiftedLaplacian_def, resistorNetwork_one_laplacianMatrix]

/-- On a connected graph, the shifted Laplacian `L + n⁻¹ J` is invertible, here packaged as
`shiftedLaplacianInv G`. -/
noncomputable def shiftedLaplacianInv (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V)⁻¹

theorem shiftedLaplacianInv_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    shiftedLaplacianInv G = (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V)⁻¹ := by
  rfl

theorem shiftedLaplacianInv_eq_shiftedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    shiftedLaplacianInv G = ((G.resistorNetwork 1).shiftedLaplacian (Fintype.card V : ℝ)⁻¹)⁻¹ := by
  rw [shiftedLaplacianInv_def, shiftedLaplacian_one_eq]

theorem shiftedLaplacianInv_eq_pinv_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    shiftedLaplacianInv G =
      (G.lapMatrix ℝ).hermitianPseudoInverse + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have : Nonempty V := hG.nonempty
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : ((Fintype.card V : ℝ)⁻¹) ≠ 0 := inv_ne_zero hn_ne
  rw [shiftedLaplacianInv_eq_shiftedLaplacian,
    ResistorNetwork.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hconn hc_ne,
    resistorNetwork_one_laplacianMatrix]
  congr 2
  field_simp [hn_ne]

theorem isUnit_lapMatrix_add_allOnes (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    IsUnit (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have : Nonempty V := hG.nonempty
  have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← shiftedLaplacian_one_eq]
  exact ((ResistorNetwork.posDef_shiftedLaplacian_iff hc_pos).mpr hconn).isUnit

theorem mul_shiftedLaplacianInv_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) * shiftedLaplacianInv G = 1 := by
  rw [shiftedLaplacianInv_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lapMatrix_add_allOnes G hG))

theorem shiftedLaplacianInv_mul_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    shiftedLaplacianInv G * (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) = 1 := by
  rw [shiftedLaplacianInv_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lapMatrix_add_allOnes G hG))

theorem isHermitian_shiftedLaplacianInv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shiftedLaplacianInv G).IsHermitian := by
  rw [shiftedLaplacianInv_eq_shiftedLaplacian]
  exact ((G.resistorNetwork 1).isHermitian_shiftedLaplacian _).inv

theorem isSymm_shiftedLaplacianInv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shiftedLaplacianInv G).IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using isHermitian_shiftedLaplacianInv G

theorem posDef_shiftedLaplacianInv (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) : (shiftedLaplacianInv G).PosDef := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have : Nonempty V := hG.nonempty
  have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [shiftedLaplacianInv_eq_shiftedLaplacian]
  exact ((ResistorNetwork.posDef_shiftedLaplacian_iff hc_pos).mpr hconn).inv

end Bridges

section ResDist

variable {V : Type*} [Fintype V]

/-- Resistance distance `r_{ij}(G)` between vertices `i` and `j` of a finite simple graph `G`
(effective resistance with unit edge resistances). -/
noncomputable def resDist (G : SimpleGraph V) (i j : V) : ℝ :=
  G.effectiveResistance 1 i j

theorem resDist_def (G : SimpleGraph V) (i j : V) :
    resDist G i j = G.effectiveResistance 1 i j := by
  rfl

@[simp, grind =]
theorem resDist_self (G : SimpleGraph V) (i : V) : resDist G i i = 0 := by
  rw [resDist_def, SimpleGraph.effectiveResistance_def,
    ResistorNetwork.effectiveResistance_self]

theorem resDist_symm (G : SimpleGraph V) (i j : V) : resDist G i j = resDist G j i := by
  rw [resDist_def, resDist_def, SimpleGraph.effectiveResistance_def,
    SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_symm]

theorem resDist_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ resDist G i j := by
  rw [resDist_def, SimpleGraph.effectiveResistance_def]
  exact ResistorNetwork.effectiveResistance_nonneg _ i j

theorem resDist_pos_of_ne {G : SimpleGraph V} (hG : G.Connected) {i j : V} (hij : i ≠ j) :
    0 < resDist G i j := by
  rw [resDist_def, SimpleGraph.effectiveResistance_def]
  refine ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hij ?_
  rw [G.resistorNetwork_supportGraph_of_pos one_pos]
  exact hG.preconnected i j

theorem resDist_eq_of_isUnitPotential {G : SimpleGraph V} {s t : V} {φ : V → ℝ}
    (hφ : (G.resistorNetwork 1).IsUnitPotential s t φ) :
    resDist G s t = φ s - φ t := by
  rw [resDist_def, SimpleGraph.effectiveResistance_def]
  exact ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ

theorem resDist_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i j : V) : resDist H (e i) (e j) = resDist G i j := by
  rw [resDist_def, resDist_def]
  exact SimpleGraph.effectiveResistance_map_iso e 1 i j

theorem resDist_eq_mp [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (i j : V) :
    resDist G i j = (G.resistorNetwork 1).mpEffectiveResistance i j := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  rw [resDist_def, SimpleGraph.effectiveResistance_def,
    ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]

theorem resDist_eq_pinv_entry {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.Connected) (i j : V) :
    resDist G i j =
      (G.lapMatrix ℝ).hermitianPseudoInverse i i + (G.lapMatrix ℝ).hermitianPseudoInverse j j -
        2 * (G.lapMatrix ℝ).hermitianPseudoInverse i j := by
  rw [resDist_eq_mp hG, ResistorNetwork.mpEffectiveResistance_eq_entry,
    resistorNetwork_one_laplacianMatrix]

theorem resDist_eq_shiftedLaplacianInv_entry {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    resDist G i j =
      shiftedLaplacianInv G i i + shiftedLaplacianInv G j j - 2 * shiftedLaplacianInv G i j := by
  rw [resDist_eq_pinv_entry hG, shiftedLaplacianInv_eq_pinv_add G hG]
  simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one]
  ring

theorem resDist_eq_innerInv_entry {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : (G.lapMatrix ℝ).IsInnerInverse M) (i j : V) :
    resDist G i j = M i i + M j j - M i j - M j i := by
  have hpot : (G.resistorNetwork 1).IsUnitPotential i j (M *ᵥ unitDemand i j) := by
    rw [isUnitPotential_iff_lapMatrix_mulVec]
    have hreach : (G.resistorNetwork 1).supportGraph.Reachable i j := by
      rw [G.resistorNetwork_supportGraph_of_pos one_pos]
      exact hG.preconnected i j
    obtain ⟨φ, hφ⟩ := ((G.resistorNetwork 1).exists_isUnitPotential_iff_reachable i j).mpr hreach
    rw [isUnitPotential_iff_lapMatrix_mulVec] at hφ
    rw [← hφ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM.mul_mul_eq_self]
  rw [resDist_eq_of_isUnitPotential hpot, unitDemand_eq_single_sub_single, Matrix.mulVec_sub]
  simp only [Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply]
  ring

end ResDist

section ResMatrixAndSpectrum

variable {V : Type*} [Fintype V]

/-- Resistance distance matrix `R(G) = (r_{ij})_{i,j}` of a finite simple graph `G`. -/
noncomputable def resMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ resDist G i j

theorem resMatrix_def (G : SimpleGraph V) :
    resMatrix G = Matrix.of fun i j ↦ resDist G i j := by
  rfl

@[simp, grind =]
theorem resMatrix_apply (G : SimpleGraph V) (i j : V) :
    resMatrix G i j = resDist G i j := by
  rfl

theorem resMatrix_diag (G : SimpleGraph V) (i : V) : resMatrix G i i = 0 :=
  resDist_self G i

theorem isSymm_resMatrix (G : SimpleGraph V) : (resMatrix G).IsSymm := by
  ext i j; simp [resDist_symm]

theorem isHermitian_resMatrix (G : SimpleGraph V) : (resMatrix G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_resMatrix G

@[simp]
theorem trace_resMatrix (G : SimpleGraph V) : (resMatrix G).trace = 0 := by
  simp [Matrix.trace]

theorem resMatrix_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ resMatrix G i j :=
  resDist_nonneg G i j

theorem resMatrix_pos_of_ne {G : SimpleGraph V} (hG : G.Connected) {i j : V} (hij : i ≠ j) :
    0 < resMatrix G i j :=
  resDist_pos_of_ne hG hij

theorem isIrreducible_resMatrix [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (resMatrix G).IsIrreducible := by
  refine ⟨resMatrix_nonneg G, fun i j ↦ ?_⟩
  let : Quiver V := Matrix.toQuiver (resMatrix G)
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hik⟩ := exists_ne i
    have h1 : 0 < resMatrix G i k := resMatrix_pos_of_ne hG hik.symm
    have h2 : 0 < resMatrix G k i := resMatrix_pos_of_ne hG hik
    have e1 : @Quiver.Hom V (Matrix.toQuiver (resMatrix G)) i k := ⟨h1⟩
    have e2 : @Quiver.Hom V (Matrix.toQuiver (resMatrix G)) k i := ⟨h2⟩
    let p : Quiver.Path i i := Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e1) e2
    exact ⟨p, by simp [p]⟩
  · have e1 : @Quiver.Hom V (Matrix.toQuiver (resMatrix G)) i j := ⟨resMatrix_pos_of_ne hG hij⟩
    exact ⟨Quiver.Path.nil.cons e1, by simp⟩

theorem resMatrix_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Matrix.reindex e.toEquiv e.toEquiv (resMatrix G) = resMatrix H := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, resMatrix_apply, resMatrix_apply,
    ← resDist_map_iso e (e.toEquiv.symm x) (e.toEquiv.symm y),
    ← RelIso.coe_fn_toEquiv e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Resistance eigenvalues `ρ_1(G) ≥ ρ_2(G) ≥ ⋯ ≥ ρ_n(G)` of `R(G)` indexed by
`Fin (Fintype.card V)`. -/
noncomputable def resEigenvalues (G : SimpleGraph V) [DecidableEq V] :
    Fin (Fintype.card V) → ℝ :=
  (isHermitian_resMatrix G).eigenvalues₀

theorem resEigenvalues_def (G : SimpleGraph V) [DecidableEq V] :
    resEigenvalues G = (isHermitian_resMatrix G).eigenvalues₀ := by
  rfl

theorem resEigenvalues_antitone (G : SimpleGraph V) [DecidableEq V] :
    Antitone (resEigenvalues G) :=
  (isHermitian_resMatrix G).eigenvalues₀_antitone

theorem charpoly_resMatrix_eq_prod (G : SimpleGraph V) [DecidableEq V] :
    (resMatrix G).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (resEigenvalues G i)) := by
  rw [resEigenvalues_def, (isHermitian_resMatrix G).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

theorem roots_charpoly_resMatrix (G : SimpleGraph V) [DecidableEq V] :
    ((resMatrix G).charpoly).roots = Multiset.map (resEigenvalues G) Finset.univ.val := by
  simpa [resEigenvalues_def] using (isHermitian_resMatrix G).roots_charpoly_eq_eigenvalues₀

theorem sum_resEigenvalues_eq_zero (G : SimpleGraph V) [DecidableEq V] :
    ∑ i : Fin (Fintype.card V), resEigenvalues G i = 0 := by
  have hsum : ∑ i : Fin (Fintype.card V), resEigenvalues G i =
      ∑ v : V, (isHermitian_resMatrix G).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [trace_resMatrix G] using (isHermitian_resMatrix G).trace_eq_sum_eigenvalues.symm

theorem resEigenvalues_map_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    resEigenvalues G = resEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hcp : (resMatrix G).charpoly = (resMatrix H).charpoly := by
    rw [← resMatrix_map_iso e, Matrix.charpoly_reindex]
  have hlist : List.ofFn (resEigenvalues G) = List.ofFn (resEigenvalues H) := by
    rw [resEigenvalues_def, resEigenvalues_def,
      ← (isHermitian_resMatrix G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_resMatrix H).sort_roots_charpoly_eq_eigenvalues₀, hcp]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (resEigenvalues H) (Fin.ext rfl))

/-- Multiset resistance spectrum `Spec_R(G)` of `R(G)` counted with algebraic multiplicity. -/
noncomputable def resSpectrum (G : SimpleGraph V) [DecidableEq V] : Multiset ℝ :=
  Finset.univ.val.map (resEigenvalues G)

theorem resSpectrum_def (G : SimpleGraph V) [DecidableEq V] :
    resSpectrum G = Finset.univ.val.map (resEigenvalues G) := by
  rfl

theorem resSpectrum_eq_roots (G : SimpleGraph V) [DecidableEq V] :
    resSpectrum G = ((resMatrix G).charpoly).roots := by
  rw [resSpectrum_def, roots_charpoly_resMatrix]

@[simp]
theorem card_resSpectrum (G : SimpleGraph V) [DecidableEq V] :
    (resSpectrum G).card = Fintype.card V := by
  simp [resSpectrum_def]

theorem resSpectrum_map_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    resSpectrum G = resSpectrum H := by
  rw [resSpectrum_eq_roots, resSpectrum_eq_roots, ← resMatrix_map_iso e, Matrix.charpoly_reindex]

/-- Resistance spectral radius of `G`, matching `ρ_1(G) = max |ρ_i(G)|` and the largest
`R`-eigenvalue. -/
noncomputable def resSpectralRadius (G : SimpleGraph V) : ℝ :=
  (resMatrix G).realSpectralRadius

theorem resSpectralRadius_def (G : SimpleGraph V) :
    resSpectralRadius G = (resMatrix G).realSpectralRadius := by
  rfl

theorem resSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ resSpectralRadius G :=
  (resMatrix G).realSpectralRadius_nonneg

theorem resSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    resSpectralRadius G = (isSymm_resMatrix G).maxEigenvalue :=
  (isSymm_resMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg (resMatrix_nonneg G)

theorem resSpectralRadius_eq_resEigenvalues_zero [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    resSpectralRadius G = resEigenvalues G ⟨0, Fintype.card_pos⟩ := by
  rw [resSpectralRadius_eq_maxEigenvalue, resEigenvalues_def]
  exact (isSymm_resMatrix G).maxEigenvalue_eq_eigenvalues₀_zero

theorem resSpectralRadius_eq_of_mulVec_eq_smul [Nonempty V] {G : SimpleGraph V} {k : ℝ}
    {v : V → ℝ} (hv : ∀ i, 0 < v i) (hRv : resMatrix G *ᵥ v = k • v) :
    resSpectralRadius G = k :=
  Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (resMatrix_nonneg G) hv hRv

theorem abs_resEigenvalues_le_resSpectralRadius [DecidableEq V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) :
    |resEigenvalues G i| ≤ resSpectralRadius G := by
  have hi : resEigenvalues G i ∈ (resSpectrum G) := by
    rw [resSpectrum_def]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [resSpectrum_eq_roots, (isHermitian_resMatrix G).roots_charpoly_eq_eigenvalues,
    Multiset.mem_map] at hi
  obtain ⟨u, -, hu⟩ := hi
  rw [← hu, resSpectralRadius_def]
  exact (isSymm_resMatrix G).abs_eigenvalue_le_realSpectralRadius u

/-- Resistance energy `E_R(G) = ∑_{i=1}^n |ρ_i(G)|`. -/
noncomputable def resEnergy (G : SimpleGraph V) [DecidableEq V] : ℝ :=
  ∑ i : Fin (Fintype.card V), |resEigenvalues G i|

theorem resEnergy_def (G : SimpleGraph V) [DecidableEq V] :
    resEnergy G = ∑ i : Fin (Fintype.card V), |resEigenvalues G i| := by
  rfl

theorem resEnergy_nonneg (G : SimpleGraph V) [DecidableEq V] : 0 ≤ resEnergy G :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem resEnergy_eq_sum_resSpectrum_abs (G : SimpleGraph V) [DecidableEq V] :
    resEnergy G = ((resSpectrum G).map abs).sum := by
  rw [resEnergy_def, resSpectrum_def, Multiset.map_map]
  rfl

theorem resEnergy_map_iso {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    resEnergy G = resEnergy H := by
  rw [resEnergy_eq_sum_resSpectrum_abs, resEnergy_eq_sum_resSpectrum_abs, resSpectrum_map_iso e]

/-- Kirchhoff index `Kf(G) = (1 / 2) * ∑ i, ∑ j, r_{ij}(G) = ∑_{i < j} r_{ij}(G)`. -/
noncomputable def kirchhoffIndex (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, resDist G i j

theorem kirchhoffIndex_def (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, resDist G i j := by
  rfl

theorem kirchhoffIndex_nonneg (G : SimpleGraph V) : 0 ≤ kirchhoffIndex G :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    resDist_nonneg G _ _

theorem kirchhoffIndex_eq_sum_lt [LinearOrder V] (G : SimpleGraph V) :
    kirchhoffIndex G = ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), resDist G i j := by
  have h1 : ∑ i : V, ∑ j : V, resDist G i j =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), resDist G i j) +
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), resDist G i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp
    · simp [hji, hji.not_gt]
  have h2 : ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), resDist G i j =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), resDist G i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [resDist_symm]
  rw [kirchhoffIndex_def, h1, h2]; ring

theorem kirchhoffIndex_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : kirchhoffIndex G = kirchhoffIndex H := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [RelIso.coe_fn_toEquiv] using (resDist_map_iso e i j).symm

/-- Sum of squared resistance eigenvalues `S(G) = ∑ ρ_i(G)²`. -/
noncomputable def resSqSum (G : SimpleGraph V) [DecidableEq V] : ℝ :=
  ∑ i : Fin (Fintype.card V), (resEigenvalues G i) ^ 2

theorem resSqSum_def (G : SimpleGraph V) [DecidableEq V] :
    resSqSum G = ∑ i : Fin (Fintype.card V), (resEigenvalues G i) ^ 2 := by
  rfl

theorem resSqSum_nonneg (G : SimpleGraph V) [DecidableEq V] : 0 ≤ resSqSum G :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem resSqSum_eq_trace_sq (G : SimpleGraph V) [DecidableEq V] :
    resSqSum G = (resMatrix G * resMatrix G).trace := by
  have hH := isHermitian_resMatrix G
  have hspec := hH.spectral_theorem
  set U := hH.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal (hH.eigenvalues)
  have hR_eq : resMatrix G = (U : Matrix V V ℝ) * D * star (U : Matrix V V ℝ) := by
    simpa [D, Unitary.conjStarAlgAut_apply] using hspec
  have hR2 : resMatrix G * resMatrix G =
      (U : Matrix V V ℝ) * (D * D) * star (U : Matrix V V ℝ) := by
    calc resMatrix G * resMatrix G
        = ((U : Matrix V V ℝ) * D * star (U : Matrix V V ℝ)) *
            ((U : Matrix V V ℝ) * D * star (U : Matrix V V ℝ)) := by rw [hR_eq]
      _ = (U : Matrix V V ℝ) * D * (star (U : Matrix V V ℝ) * (U : Matrix V V ℝ)) * D *
            star (U : Matrix V V ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix V V ℝ) * (D * D) * star (U : Matrix V V ℝ) := by
          simp only [Matrix.mem_unitaryGroup_iff'.mp U.prop, Matrix.mul_one, Matrix.mul_assoc]
  have htr : (resMatrix G * resMatrix G).trace = (D * D).trace := by
    rw [hR2, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp U.prop, Matrix.one_mul]
  rw [htr]
  have hDD : (D * D).trace = ∑ i : V, (hH.eigenvalues i) ^ 2 := by
    simp [D, Matrix.trace, Matrix.diagonal_mul_diagonal, sq]
  rw [hDD, resSqSum_def]
  have hm := congrArg (Multiset.map fun x : ℝ ↦ x ^ 2)
    ((hH.roots_charpoly_eq_eigenvalues).symm.trans hH.roots_charpoly_eq_eigenvalues₀)
  have hsum := congrArg Multiset.sum hm
  simpa only [resEigenvalues_def, RCLike.ofReal_real_eq_id, id_eq, Function.id_comp,
    Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using hsum.symm

theorem resSqSum_eq_sum_sq_resDist (G : SimpleGraph V) [DecidableEq V] :
    resSqSum G = ∑ i : V, ∑ j : V, (resDist G i j) ^ 2 := by
  rw [resSqSum_eq_trace_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, resMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [resDist_symm G j i, sq]

theorem resSqSum_eq_two_mul_sum_lt_sq [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) :
    resSqSum G = 2 * ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), (resDist G i j) ^ 2 := by
  rw [resSqSum_eq_sum_sq_resDist]
  have h1 : ∑ i : V, ∑ j : V, (resDist G i j) ^ 2 =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), (resDist G i j) ^ 2) +
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), (resDist G i j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp
    · simp [hji, hji.not_gt]
  have h2 : ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), (resDist G i j) ^ 2 =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), (resDist G i j) ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [resDist_symm]
  rw [h1, h2, two_mul]

end ResMatrixAndSpectrum

section DegreesAndRegularity

variable {V : Type*} [Fintype V]

/-- Resistance degree `R_i = ∑_j r_{ij}` of vertex `i` in `G`. -/
noncomputable def resDegree (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ j : V, resDist G i j

theorem resDegree_def (G : SimpleGraph V) (i : V) :
    resDegree G i = ∑ j : V, resDist G i j := by
  rfl

theorem resDegree_eq_mulVec_one (G : SimpleGraph V) (i : V) :
    resDegree G i = (resMatrix G *ᵥ (fun _ ↦ (1 : ℝ))) i := by
  simp [resDegree_def, Matrix.mulVec, dotProduct]

theorem resDegree_nonneg (G : SimpleGraph V) (i : V) : 0 ≤ resDegree G i :=
  Finset.sum_nonneg fun _ _ ↦ resDist_nonneg G _ _

theorem resDegree_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    0 < resDegree G i := by
  obtain ⟨j, hij⟩ := exists_ne i
  exact lt_of_lt_of_le (resDist_pos_of_ne hG hij.symm)
    (Finset.single_le_sum (fun k _ ↦ resDist_nonneg G i k) (Finset.mem_univ j))

theorem resDegree_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : V) : resDegree H (e i) = resDegree G i := by
  rw [resDegree_def, resDegree_def, ← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [RelIso.coe_fn_toEquiv] using resDist_map_iso e i j

theorem kirchhoffIndex_eq_half_sum_resDegree (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ i : V, resDegree G i := by
  simp [kirchhoffIndex_def, resDegree_def]

/-- `G` is `k`-resistance regular if `R_i = k` for every vertex `i`. -/
def IsResRegularOf (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ i : V, resDegree G i = k

theorem isResRegularOf_def (G : SimpleGraph V) (k : ℝ) :
    IsResRegularOf G k ↔ ∀ i : V, resDegree G i = k := by
  rfl

@[simp]
theorem isResRegularOf_iff (G : SimpleGraph V) (k : ℝ) :
    IsResRegularOf G k ↔ ∀ i : V, resDegree G i = k := by
  rfl

theorem isResRegularOf_iff_mulVec_one (G : SimpleGraph V) (k : ℝ) :
    IsResRegularOf G k ↔ resMatrix G *ᵥ (fun _ ↦ (1 : ℝ)) = k • (fun _ ↦ (1 : ℝ)) := by
  rw [isResRegularOf_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← resDegree_eq_mulVec_one, Pi.smul_apply, smul_eq_mul, mul_one]

theorem isResRegularOf_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℝ) : IsResRegularOf H k ↔ IsResRegularOf G k := by
  simp only [isResRegularOf_iff]
  refine ⟨fun h i ↦ (resDegree_map_iso e i).symm.trans (h (e i)), fun h j ↦ ?_⟩
  simpa using (resDegree_map_iso e (e.symm j)).trans (h (e.symm j))

/-- `G` is resistance regular if all row sums of `R(G)` are equal. -/
def IsResRegular (G : SimpleGraph V) : Prop :=
  ∃ k : ℝ, IsResRegularOf G k

theorem isResRegular_def (G : SimpleGraph V) :
    IsResRegular G ↔ ∃ k : ℝ, IsResRegularOf G k := by
  rfl

theorem isResRegular_iff (G : SimpleGraph V) :
    IsResRegular G ↔ ∃ k : ℝ, ∀ i : V, resDegree G i = k := by
  rw [isResRegular_def]
  simp only [isResRegularOf_iff]

theorem isResRegular_iff_all_eq [Nonempty V] (G : SimpleGraph V) :
    IsResRegular G ↔ ∀ i j : V, resDegree G i = resDegree G j := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [isResRegular_iff]
  exact ⟨fun ⟨k, hk⟩ i j ↦ (hk i).trans (hk j).symm, fun h ↦ ⟨resDegree G v₀, fun i ↦ h i v₀⟩⟩

theorem isResRegular_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsResRegular H ↔ IsResRegular G := by
  simp only [isResRegular_def]
  exact exists_congr fun k ↦ isResRegularOf_map_iso e k

theorem IsResRegularOf.resSpectralRadius_eq [Nonempty V] {G : SimpleGraph V} {k : ℝ}
    (hk : IsResRegularOf G k) : resSpectralRadius G = k :=
  resSpectralRadius_eq_of_mulVec_eq_smul (fun _ ↦ one_pos)
    ((isResRegularOf_iff_mulVec_one G k).mp hk)

theorem IsResRegularOf.kirchhoffIndex_eq {G : SimpleGraph V} {k : ℝ}
    (hk : IsResRegularOf G k) : kirchhoffIndex G = (Fintype.card V : ℝ) * k / 2 := by
  rw [kirchhoffIndex_eq_half_sum_resDegree]
  simp only [(isResRegularOf_iff _ _).mp hk _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Second resistance degree `T_i = ∑_j r_{ij} R_j` of vertex `i` in `G`. -/
noncomputable def secondResDegree (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ j : V, resDist G i j * resDegree G j

theorem secondResDegree_def (G : SimpleGraph V) (i : V) :
    secondResDegree G i = ∑ j : V, resDist G i j * resDegree G j := by
  rfl

theorem secondResDegree_eq_mulVec (G : SimpleGraph V) (i : V) :
    secondResDegree G i = (resMatrix G *ᵥ resDegree G) i := by
  simp [secondResDegree_def, Matrix.mulVec, dotProduct]

theorem secondResDegree_nonneg (G : SimpleGraph V) (i : V) : 0 ≤ secondResDegree G i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (resDist_nonneg G i j) (resDegree_nonneg G j)

theorem secondResDegree_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    0 < secondResDegree G i := by
  obtain ⟨j, hij⟩ := exists_ne i
  exact lt_of_lt_of_le (mul_pos (resDist_pos_of_ne hG hij.symm) (resDegree_pos hG j))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (resDist_nonneg G i k) (resDegree_nonneg G k))
      (Finset.mem_univ j))

theorem secondResDegree_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : V) : secondResDegree H (e i) = secondResDegree G i := by
  rw [secondResDegree_def, secondResDegree_def, ← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RelIso.coe_fn_toEquiv]
  rw [resDist_map_iso e, resDegree_map_iso e]

/-- Average resistance degree `R̄_i = T_i / R_i` of vertex `i` in `G`. -/
noncomputable def avgResDegree (G : SimpleGraph V) (i : V) : ℝ :=
  secondResDegree G i / resDegree G i

theorem avgResDegree_def (G : SimpleGraph V) (i : V) :
    avgResDegree G i = secondResDegree G i / resDegree G i := by
  rfl

theorem avgResDegree_nonneg (G : SimpleGraph V) (i : V) : 0 ≤ avgResDegree G i :=
  div_nonneg (secondResDegree_nonneg G i) (resDegree_nonneg G i)

theorem avgResDegree_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    0 < avgResDegree G i :=
  div_pos (secondResDegree_pos hG i) (resDegree_pos hG i)

theorem avgResDegree_map_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (i : V) : avgResDegree H (e i) = avgResDegree G i := by
  rw [avgResDegree_def, avgResDegree_def, secondResDegree_map_iso e, resDegree_map_iso e]

/-- `G` is pseudo `k`-resistance regular if `R̄_i = T_i / R_i = k` for every vertex `i`. -/
def IsPseudoResRegularOf (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ i : V, avgResDegree G i = k

theorem isPseudoResRegularOf_def (G : SimpleGraph V) (k : ℝ) :
    IsPseudoResRegularOf G k ↔ ∀ i : V, avgResDegree G i = k := by
  rfl

@[simp]
theorem isPseudoResRegularOf_iff (G : SimpleGraph V) (k : ℝ) :
    IsPseudoResRegularOf G k ↔ ∀ i : V, avgResDegree G i = k := by
  rfl

/-- `G` is pseudo resistance regular if all average resistance degrees `R̄_i` are equal. -/
def IsPseudoResRegular (G : SimpleGraph V) : Prop :=
  ∃ k : ℝ, IsPseudoResRegularOf G k

theorem isPseudoResRegular_def (G : SimpleGraph V) :
    IsPseudoResRegular G ↔ ∃ k : ℝ, IsPseudoResRegularOf G k := by
  rfl

theorem isPseudoResRegular_iff (G : SimpleGraph V) :
    IsPseudoResRegular G ↔ ∃ k : ℝ, ∀ i : V, avgResDegree G i = k := by
  rw [isPseudoResRegular_def]
  simp only [isPseudoResRegularOf_iff]

theorem isPseudoResRegular_iff_all_eq [Nonempty V] (G : SimpleGraph V) :
    IsPseudoResRegular G ↔ ∀ i j : V, avgResDegree G i = avgResDegree G j := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [isPseudoResRegular_iff]
  exact ⟨fun ⟨k, hk⟩ i j ↦ (hk i).trans (hk j).symm,
    fun h ↦ ⟨avgResDegree G v₀, fun i ↦ h i v₀⟩⟩

theorem IsResRegularOf.isPseudoResRegularOf [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℝ} (hk : IsResRegularOf G k) : IsPseudoResRegularOf G k := by
  intro i
  have hk_pos : 0 < k := by
    obtain ⟨v₀⟩ := hG.nonempty
    simpa [(isResRegularOf_iff _ _).mp hk v₀] using resDegree_pos hG v₀
  rw [avgResDegree_def, secondResDegree_def]
  simp_rw [(isResRegularOf_iff _ _).mp hk _]
  rw [← Finset.sum_mul, ← resDegree_def, (isResRegularOf_iff _ _).mp hk i,
    mul_div_cancel_left₀ _ hk_pos.ne']

theorem IsResRegular.isPseudoResRegular [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hrr : IsResRegular G) : IsPseudoResRegular G :=
  (isResRegular_def G).mp hrr |>.elim fun k hk ↦ ⟨k, hk.isPseudoResRegularOf hG⟩

end DegreesAndRegularity

section Operations

variable {V : Type*}

/-- Bridge between canonical `SimpleGraph.IsWalkRegular` (closed walks of all lengths `t : ℕ`) and
diagonal constancy of `(G.adjMatrix ℝ) ^ t` for all `t ≥ 2`. -/
theorem isWalkRegular_iff_forall_two_le_adjMatrix_pow_diag [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsWalkRegular ↔
      ∀ t : ℕ, 2 ≤ t → ∀ u v : V, ((G.adjMatrix ℝ) ^ t) u u = ((G.adjMatrix ℝ) ^ t) v v := by
  rw [SimpleGraph.isWalkRegular_iff_adjMatrix_real_pow_diag_eq]
  refine ⟨fun h t _ u v ↦ h t u v, fun h t u v ↦ ?_⟩
  match t with
  | 0 => simp
  | 1 => simp
  | t + 2 => exact h (t + 2) (by omega) u v

/-- Double graph `D₂G = G[K̄₂]` on `V × Bool`, where `(u, b₁)` and `(v, b₂)` are adjacent
iff `G.Adj u v`. -/
def doubleGraph (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  G.lexProd (⊥ : SimpleGraph Bool)

theorem doubleGraph_def (G : SimpleGraph V) :
    doubleGraph G = G.lexProd (⊥ : SimpleGraph Bool) := by
  rfl

@[simp, grind =]
theorem doubleGraph_adj (G : SimpleGraph V) (x y : V × Bool) :
    (doubleGraph G).Adj x y ↔ G.Adj x.1 y.1 := by
  simp [doubleGraph_def, SimpleGraph.lexProd_adj]

instance instDecidableRelDoubleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (doubleGraph G).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.1 y.1) (doubleGraph_adj G x y).symm

theorem connected_doubleGraph [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (doubleGraph G).Connected := by
  rw [doubleGraph_def]
  exact hG.lexProd_of_nontrivial (⊥ : SimpleGraph Bool)

theorem degree_doubleGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V × Bool) :
    (doubleGraph G).degree x = 2 * G.degree x.1 := by
  rw [← G.card_neighborFinset_eq_degree, ← (doubleGraph G).card_neighborFinset_eq_degree]
  have hnf : (doubleGraph G).neighborFinset x = G.neighborFinset x.1 ×ˢ Finset.univ := by
    ext y; simp [mem_neighborFinset]
  rw [hnf, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

end Operations

end Papers.arxiv_2405_18177
