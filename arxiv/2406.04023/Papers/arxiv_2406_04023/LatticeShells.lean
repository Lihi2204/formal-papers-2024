module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Papers.arxiv_2406_04023.TightDesigns
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical $D_4$ and $D_4^*$ Lattice Minimal-Norm Shell Identifications

Connects the canonical `TauCeti.IntegralLattice.checkerboardLattice 4` ($D_4$) and its dual lattice
($D_4^*$) to the generalized regular hyperoctahedra $\mathcal{I}_2^4$ and
$\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4$ in $\mathbb{R}^4$ (`main.tex` lines 380,
1021–1022, and 1058–1059) of Béla Bajnok, *Orbits of the hyperoctahedral group as Euclidean
designs* (`arXiv:2406.04023v1`).

## Main declarations

* `Papers.«arxiv-2406.04023».ratToEuclidean4`,
  `Papers.«arxiv-2406.04023».d4EuclideanLattice`,
  `Papers.«arxiv-2406.04023».d4EuclideanLattice_def`,
  `Papers.«arxiv-2406.04023».mem_d4EuclideanLattice_iff`
* `Papers.«arxiv-2406.04023».minNorm_d4EuclideanLattice`,
  `Papers.«arxiv-2406.04023».shell_d4EuclideanLattice_eq_genHyperoctahedron`,
  `Papers.«arxiv-2406.04023».d4_lattice_minShell_isSphericalDesign`
* `Papers.«arxiv-2406.04023».mem_dual_d4EuclideanLattice_iff`,
  `Papers.«arxiv-2406.04023».minNorm_dual_d4EuclideanLattice`,
  `Papers.«arxiv-2406.04023».shell_dual_d4EuclideanLattice_eq_hyperoctUnion`,
  `Papers.«arxiv-2406.04023».d4_dual_lattice_minShell_isSphericalDesign`,
  `Papers.«arxiv-2406.04023».cor_FG_3_d4_lattice_decomposition`

## Source correspondence

* `main.tex`:
  * Section 1 & 4 (lines 380, 1021–1022): `d4EuclideanLattice`,
    `shell_d4EuclideanLattice_eq_genHyperoctahedron`, `d4_lattice_minShell_isSphericalDesign`,
    `shell_dual_d4EuclideanLattice_eq_hyperoctUnion`,
    `d4_dual_lattice_minShell_isSphericalDesign`.
  * Section 4 (lines 1058–1059): `cor_FG_3_d4_lattice_decomposition`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_04023

open Finset Metric Module Set Submodule TauCeti TauCeti.IntegralLattice ZLattice
open scoped Pointwise

/-! ### 1. Canonical $D_4$ Lattice Embedding into $\mathbb{R}^4$ -/

/-- Canonical $\mathbb{Z}$-linear embedding of $\mathbb{Q}^4$ into `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def ratToEuclidean4 : (Fin 4 → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4) where
  toFun q := WithLp.toLp 2 (fun i : Fin 4 ↦ (q i : ℝ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

@[simp] theorem ratToEuclidean4_apply (q : Fin 4 → ℚ) (i : Fin 4) :
    (ratToEuclidean4 q).ofLp i = (q i : ℝ) := rfl

private lemma norm_sq_ratToEuclidean4 (q : Fin 4 → ℚ) :
    ‖ratToEuclidean4 q‖ ^ 2 = ((checkerboardLattice 4).form q q : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, checkerboardLattice_form_apply, Fin.sum_univ_four,
    Fin.sum_univ_four]
  simp only [ratToEuclidean4_apply, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- The canonical $D_4$ checkerboard root lattice in `EuclideanSpace ℝ (Fin 4)`, realized as the
real embedding of `TauCeti.IntegralLattice.checkerboardLattice 4`. -/
@[expose] noncomputable def d4EuclideanLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  (checkerboardLattice 4).carrier.map ratToEuclidean4

/-- Definitional unfolding of `d4EuclideanLattice`. -/
theorem d4EuclideanLattice_def :
    d4EuclideanLattice = (checkerboardLattice 4).carrier.map ratToEuclidean4 := rfl

/-- Membership characterization for `d4EuclideanLattice`: a vector in $\mathbb{R}^4$ lies in
$D_4$ iff its coordinates are integers with even sum. -/
theorem mem_d4EuclideanLattice_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ d4EuclideanLattice ↔ ∃ z : Fin 4 → ℤ, (∀ i, x.ofLp i = (z i : ℝ)) ∧ Even (∑ i, z i) := by
  rw [d4EuclideanLattice_def, Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_checkerboardLattice_carrier_iff] at hq
    choose z hz using hq.1
    obtain ⟨m, hm⟩ := hq.2
    refine ⟨z, fun i ↦ ?_, ⟨m, ?_⟩⟩
    · rw [ratToEuclidean4_apply]
      exact_mod_cast hz i
    · have hsum : ((∑ i, z i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
        push_cast
        rw [← hm]
        exact Finset.sum_congr rfl fun i _ ↦ (hz i).symm
      have hsumZ : ∑ i, z i = 2 * m := by exact_mod_cast hsum
      omega
  · rintro ⟨z, hz, m, hm⟩
    refine ⟨fun i ↦ (z i : ℚ), (mem_checkerboardLattice_carrier_iff _).mpr
      ⟨fun i ↦ ⟨z i, rfl⟩, m, ?_⟩, ?_⟩
    · have hsumZ : ∑ i, z i = 2 * m := by omega
      have hsumQ : ((∑ i, z i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by exact_mod_cast hsumZ
      simpa using hsumQ
    · ext i
      simpa [ratToEuclidean4_apply] using (hz i).symm

private lemma d4EuclideanLattice_le_span_basisFun :
    d4EuclideanLattice ≤ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ)) := by
  intro x hx
  obtain ⟨z, hz, _⟩ := mem_d4EuclideanLattice_iff.mp hx
  rw [show x = ∑ i : Fin 4, z i • EuclideanSpace.basisFun (Fin 4) ℝ i by
    ext i
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [hz, EuclideanSpace.basisFun_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `d4EuclideanLattice` is a discrete subgroup of `EuclideanSpace ℝ (Fin 4)`. -/
instance instDiscreteTopologyD4EuclideanLattice : DiscreteTopology d4EuclideanLattice := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))) :=
    instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ)
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion d4EuclideanLattice_le_span_basisFun)
    (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective d4EuclideanLattice_le_span_basisFun)

private noncomputable def d4GenFun (j i : Fin 4) : ℝ :=
  match j, i with
  | 0, 0 => 1 | 0, 1 => -1 | 0, _ => 0
  | 1, 1 => 1 | 1, 2 => -1 | 1, _ => 0
  | 2, 2 => 1 | 2, 3 => -1 | 2, _ => 0
  | 3, 2 => 1 | 3, 3 => 1 | 3, _ => 0

private noncomputable def d4GenVec (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (d4GenFun j)

private lemma d4GenVec_mem (j : Fin 4) : d4GenVec j ∈ d4EuclideanLattice := by
  rw [mem_d4EuclideanLattice_iff]
  fin_cases j
  · exact ⟨![1, -1, 0, 0], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 1, -1, 0], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 0, 1, -1], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨0, by decide⟩⟩
  · exact ⟨![0, 0, 1, 1], fun i ↦ by fin_cases i <;> simp [d4GenVec, d4GenFun], ⟨1, by decide⟩⟩

private lemma linearIndependent_d4GenVec : LinearIndependent ℝ d4GenVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := fun k : Fin 4 ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp k) hc
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d4GenVec, d4GenFun,
    PiLp.zero_apply] at h0 h1 h2 h3
  intro j
  fin_cases j <;> dsimp <;> linarith

/-- `d4EuclideanLattice` is a full-rank $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin 4)`. -/
instance instIsZLatticeD4EuclideanLattice : IsZLattice ℝ d4EuclideanLattice where
  span_top := by
    rw [eq_top_iff, ← linearIndependent_d4GenVec.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_mono fun _ ⟨j, hj⟩ ↦ hj ▸ d4GenVec_mem j

/-- The minimal nonzero norm of `d4EuclideanLattice` ($D_4$) equals $\sqrt{2}$. -/
theorem minNorm_d4EuclideanLattice : ZLattice.minNorm d4EuclideanLattice = Real.sqrt 2 := by
  refine le_antisymm ?_ ((ZLattice.le_minNorm_iff d4EuclideanLattice).mpr fun x hx hx0 ↦ ?_)
  · have h0_sq : ‖d4GenVec 0‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.sq_sqrt zero_le_two]
      simp [d4GenVec, d4GenFun]
      norm_num
    have h0_norm : ‖d4GenVec 0‖ = Real.sqrt 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp h0_sq
    exact h0_norm ▸ ZLattice.minNorm_le_norm (d4GenVec_mem 0) fun h0 ↦ by
      rw [h0, _root_.norm_zero] at h0_norm
      exact (Real.sqrt_pos.mpr zero_lt_two).ne' h0_norm.symm
  · obtain ⟨z, hz, k, hk⟩ := mem_d4EuclideanLattice_iff.mp hx
    have hsumZ : z 0 + z 1 + z 2 + z 3 = k + k := by
      simpa [Fin.sum_univ_four, add_assoc] using hk
    have hnorm_sqZ : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
        2 * (2 * k ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 +
          z 1 * z 2 + z 1 * z 3 + z 2 * z 3)) := by
      linear_combination (z 0 + z 1 + z 2 + z 3 + k + k) * hsumZ
    set m : ℤ := 2 * k ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 +
      z 1 * z 2 + z 1 * z 3 + z 2 * z 3)
    have hnorm_sq : ‖x‖ ^ 2 = 2 * (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hz]
      exact_mod_cast hnorm_sqZ
    have hnorm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) 2
    have hm1 : (1 : ℤ) ≤ m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    have hsq : Real.sqrt 2 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, hnorm_sq]
      exact_mod_cast (show (2 : ℤ) ≤ 2 * m by linarith)
    exact (sq_le_sq₀ (Real.sqrt_nonneg 2) (norm_nonneg x)).mp hsq

private lemma int_sq_sum_four_eq_two {z : Fin 4 → ℤ}
    (h : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2) :
    ∀ i : Fin 4, z i = -1 ∨ z i = 0 ∨ z i = 1 := by
  have h0 : z 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h1 : z 1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h2 : z 2 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
  have h3 : z 3 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  have hmem : ∀ a : ℤ, a ^ 2 ≤ 2 → a = -1 ∨ a = 0 ∨ a = 1 := fun a ha ↦ by
    have ha2 : a ≤ 1 := by nlinarith
    have ha1 : -1 ≤ a := by nlinarith
    omega
  intro i
  fin_cases i
  · exact hmem _ h0
  · exact hmem _ h1
  · exact hmem _ h2
  · exact hmem _ h3

private lemma int_sq_sum_four_eq_one {z : Fin 4 → ℤ}
    (h : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1) :
    ∀ i : Fin 4, z i = -1 ∨ z i = 0 ∨ z i = 1 := by
  have h0 : z 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h1 : z 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h2 : z 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
  have h3 : z 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  have hmem : ∀ a : ℤ, a ^ 2 ≤ 1 → a = -1 ∨ a = 0 ∨ a = 1 := fun a ha ↦ by
    have ha2 : a ≤ 1 := by nlinarith
    have ha1 : -1 ≤ a := by nlinarith
    omega
  intro i
  fin_cases i
  · exact hmem _ h0
  · exact hmem _ h1
  · exact hmem _ h2
  · exact hmem _ h3

private lemma card_filter_ne_zero_of_int_pm_one {x : EuclideanSpace ℝ (Fin 4)}
    {z : Fin 4 → ℤ} (hz : ∀ i : Fin 4, x.ofLp i = (z i : ℝ))
    (hz_mem : ∀ i : Fin 4, z i = -1 ∨ z i = 0 ∨ z i = 1) :
    ((Finset.univ.filter fun i : Fin 4 ↦ x.ofLp i ≠ 0).card : ℤ) =
      z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  have hterm : ∀ i : Fin 4, (if x.ofLp i ≠ 0 then (1 : ℤ) else 0) = z i ^ 2 := fun i ↦ by
    rw [hz i]
    rcases hz_mem i with h | h | h <;> simp [h]
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  have hsum : (∑ i : Fin 4, if x.ofLp i ≠ 0 then (1 : ℤ) else 0) = ∑ i : Fin 4, z i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, Fin.sum_univ_four]

/-- The $24$ minimal nonzero norm vectors of $D_4$ (`ZLattice.shell d4EuclideanLattice`)
coincide with the generalized regular hyperoctahedron
$\mathcal{I}_2^4 = \mathrm{genHyperoctahedron}\ 4\ 2$. -/
theorem shell_d4EuclideanLattice_eq_genHyperoctahedron :
    ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) =
      (genHyperoctahedron 4 2 : Set (EuclideanSpace ℝ (Fin 4))) := by
  rw [minNorm_d4EuclideanLattice, Real.sq_sqrt zero_le_two]
  ext x
  rw [SetLike.mem_coe, mem_genHyperoctahedron_iff, ZLattice.mem_shell, mem_d4EuclideanLattice_iff]
  constructor
  · rintro ⟨⟨z, hz, _⟩, hnorm⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
    simp only [Real.norm_eq_abs, sq_abs, hz] at hnorm
    have hsum_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2 := by exact_mod_cast hnorm
    have hz_mem := int_sq_sum_four_eq_two hsum_sq
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hz i]
      rcases hz_mem i with h | h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h]))
    · have hcard := card_filter_ne_zero_of_int_pm_one hz hz_mem
      omega
  · rintro ⟨hx1, hxcard⟩
    have hz_ex : ∀ i : Fin 4, ∃ zi : ℤ, x.ofLp i = (zi : ℝ) ∧ zi ∈ ({-1, 0, 1} : Finset ℤ) := by
      intro i
      rcases hx1 i with h | h | h
      · exact ⟨-1, by simp [h], by decide⟩
      · exact ⟨0, by simp [h], by decide⟩
      · exact ⟨1, by simp [h], by decide⟩
    choose z hz hzin using hz_ex
    have hz_mem : ∀ i : Fin 4, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i ↦ by
      have hi := hzin i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h <;> tauto
    have hcard := card_filter_ne_zero_of_int_pm_one hz hz_mem
    have hsum_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2 := by omega
    have heven : Even (∑ i : Fin 4, z i) := by
      have hterm : ∀ i : Fin 4, Even (z i * (z i - 1)) := fun i ↦ by
        rcases hz_mem i with h | h | h
        · rw [h]; exact ⟨1, by decide⟩
        · rw [h]; exact ⟨0, by decide⟩
        · rw [h]; exact ⟨0, by decide⟩
      obtain ⟨k, hk⟩ := ((hterm 0).add (hterm 1)).add ((hterm 2).add (hterm 3))
      have hdiff : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3) =
          (z 0 * (z 0 - 1) + z 1 * (z 1 - 1)) + (z 2 * (z 2 - 1) + z 3 * (z 3 - 1)) := by ring
      have hsum4 : z 0 + z 1 + z 2 + z 3 = (1 - k) + (1 - k) := by omega
      rw [Fin.sum_univ_four]
      exact ⟨1 - k, hsum4⟩
    refine ⟨⟨z, hz, heven⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, hz]
    exact_mod_cast hsum_sq

/-- Scaling the $24$ minimal nonzero norm vectors of `d4EuclideanLattice` ($D_4$) by $1 / \sqrt{2}$
onto $S^3$ produces $\mathcal{X}(\{2\})$ and forms a spherical $5$-design on $S^3$. -/
theorem d4_lattice_minShell_isSphericalDesign :
    (1 / Real.sqrt 2) •
        ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) =
      (hyperoctUnion 4 {2} (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 4))) ∧
    ∃ u : Fin 24 → Quadrature.UnitSphere 3,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        (1 / Real.sqrt 2) •
          ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) ∧
      Quadrature.IsSphericalDesign 3 5 u := by
  have himg : (1 / Real.sqrt 2) •
      ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) =
      (hyperoctUnion 4 {2} (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [shell_d4EuclideanLattice_eq_genHyperoctahedron]
    ext x
    rw [Set.mem_smul_set, SetLike.mem_coe, mem_hyperoctUnion_iff]
    simp only [Finset.mem_singleton, exists_eq_left, Nat.cast_ofNat]
    rfl
  obtain ⟨u, hu, huimg, hdes⟩ := d4_minimal_isSphericalDesign
  exact ⟨himg, u, hu, by rw [himg]; exact_mod_cast huimg, hdes⟩

/-! ### 2. Canonical Dual Lattice $D_4^*$ Minimal-Norm Shell Identification -/

/-- Membership characterization for the dual lattice `ZLattice.dual d4EuclideanLattice` ($D_4^*$):
a vector $v \in \mathbb{R}^4$ belongs to $D_4^*$ iff either all four coordinates are integers or all
four coordinates lie in $\mathbb{Z} + 1/2$. -/
theorem mem_dual_d4EuclideanLattice_iff {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ ZLattice.dual d4EuclideanLattice ↔
      (∀ i : Fin 4, ∃ z : ℤ, v.ofLp i = (z : ℝ)) ∨
      (∀ i : Fin 4, ∃ z : ℤ, v.ofLp i = (z : ℝ) + 1 / 2) := by
  rw [ZLattice.mem_dual]
  constructor
  · intro hv
    have hdiff : ∀ i j : Fin 4, ∃ m : ℤ, v.ofLp i - v.ofLp j = (m : ℝ) := by
      intro i j
      let y : EuclideanSpace ℝ (Fin 4) :=
        EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
      have hy : y ∈ d4EuclideanLattice := by
        rw [mem_d4EuclideanLattice_iff]
        refine ⟨fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0), fun k ↦ ?_, 0, ?_⟩
        · simp only [y, PiLp.sub_apply]
          push_cast
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
        · simp [Finset.sum_sub_distrib]
      obtain ⟨m, hm⟩ := hv y hy
      refine ⟨m, ?_⟩
      have hinner : inner ℝ v y = v.ofLp i - v.ofLp j := by
        simp only [y, inner_sub_right, EuclideanSpace.inner_single_right, one_mul,
          RCLike.conj_to_real]
      linarith
    have hdouble : ∃ k : ℤ, 2 * v.ofLp 0 = (k : ℝ) := by
      let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (2 : ℝ)
      have hy : y ∈ d4EuclideanLattice := by
        rw [mem_d4EuclideanLattice_iff]
        refine ⟨fun k ↦ if k = 0 then 2 else 0, fun k ↦ ?_, 1, ?_⟩
        · by_cases hk0 : k = 0 <;> simp [y, hk0]
        · simp
      obtain ⟨m, hm⟩ := hv y hy
      refine ⟨m, ?_⟩
      have hinner : inner ℝ v y = 2 * v.ofLp 0 := by
        simp only [y, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
      linarith
    obtain ⟨k, hk⟩ := hdouble
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      intro i
      obtain ⟨di, hdi⟩ := hdiff i 0
      refine ⟨di + m, ?_⟩
      have hv0 : v.ofLp 0 = (m : ℝ) := by push_cast at hk; linarith
      push_cast
      linarith
    · right
      intro i
      obtain ⟨di, hdi⟩ := hdiff i 0
      refine ⟨di + m, ?_⟩
      have hv0 : v.ofLp 0 = (m : ℝ) + 1 / 2 := by push_cast at hk; linarith
      push_cast
      linarith
  · rintro (hint | hhalf) y hy
    · obtain ⟨zy, hzy, _⟩ := mem_d4EuclideanLattice_iff.mp hy
      choose zv hzv using hint
      refine ⟨∑ i : Fin 4, zv i * zy i, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, hzv, hzy, mul_comm]
      push_cast
      ring
    · obtain ⟨zy, hzy, m, hm⟩ := mem_d4EuclideanLattice_iff.mp hy
      choose zv hzv using hhalf
      refine ⟨∑ i : Fin 4, zv i * zy i + m, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, hzv, hzy, mul_comm]
      have hmR : (zy 0 : ℝ) + zy 1 + zy 2 + zy 3 = 2 * (m : ℝ) := by
        have hsum4 : zy 0 + zy 1 + zy 2 + zy 3 = m + m := by
          simpa [Fin.sum_univ_four, add_assoc] using hm
        have hsum4' : zy 0 + zy 1 + zy 2 + zy 3 = 2 * m := by omega
        exact_mod_cast hsum4'
      push_cast
      linarith

/-- Every nonzero vector in $D_4^* = \mathrm{ZLattice.dual}\ \mathrm{d4EuclideanLattice}$ has
Euclidean norm at least $1$, and the minimal nonzero norm of $D_4^*$ equals $1$. -/
theorem minNorm_dual_d4EuclideanLattice :
    ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) = 1 := by
  refine le_antisymm ?_
    ((ZLattice.le_minNorm_iff (ZLattice.dual d4EuclideanLattice)).mpr fun v hv hv0 ↦ ?_)
  · have he0_mem :
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ∈
          ZLattice.dual d4EuclideanLattice := by
      rw [mem_dual_d4EuclideanLattice_iff]
      left
      intro i
      by_cases hi : i = 0
      · subst hi; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hi]⟩
    have he0_norm : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 0
    exact he0_norm ▸ ZLattice.minNorm_le_norm he0_mem fun h0 ↦ by
      rw [h0, _root_.norm_zero] at he0_norm
      exact one_ne_zero he0_norm.symm
  · have hsq : (1 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      rcases mem_dual_d4EuclideanLattice_iff.mp hv with hint | hhalf
      · choose z hz using hint
        have hne : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := by
          intro hzero
          have h0 : 0 ≤ z 0 ^ 2 := sq_nonneg _
          have h1 : 0 ≤ z 1 ^ 2 := sq_nonneg _
          have h2 : 0 ≤ z 2 ^ 2 := sq_nonneg _
          have h3 : 0 ≤ z 3 ^ 2 := sq_nonneg _
          have hz0 : z 0 ^ 2 = 0 := le_antisymm (by linarith) h0
          have hz1 : z 1 ^ 2 = 0 := le_antisymm (by linarith) h1
          have hz2 : z 2 ^ 2 = 0 := le_antisymm (by linarith) h2
          have hz3 : z 3 ^ 2 = 0 := le_antisymm (by linarith) h3
          have hz_zero : ∀ i : Fin 4, z i = 0 := fun i ↦ by
            fin_cases i
            · exact sq_eq_zero_iff.mp hz0
            · exact sq_eq_zero_iff.mp hz1
            · exact sq_eq_zero_iff.mp hz2
            · exact sq_eq_zero_iff.mp hz3
          apply hv0
          ext i
          simp [hz i, hz_zero i]
        have hpos : (1 : ℤ) ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
          have : 0 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by positivity
          omega
        simp_rw [hz]
        exact_mod_cast hpos
      · choose z hz using hhalf
        have hcoord : ∀ i : Fin 4, (1 / 4 : ℝ) ≤ v.ofLp i ^ 2 := fun i ↦ by
          rw [hz i]
          have hsq4 : (1 : ℤ) ≤ (2 * z i + 1) ^ 2 := by
            have hne : 2 * z i + 1 ≠ 0 := by omega
            exact sq_pos_iff.mpr hne
          have hsq4R : (1 : ℝ) ≤ ((2 * (z i : ℝ) + 1) ^ 2) := by exact_mod_cast hsq4
          linarith
        linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg v)).mp hsq

private lemma odd_int_sq_sum_four_eq_four {z : Fin 4 → ℤ}
    (h : (2 * z 0 + 1) ^ 2 + (2 * z 1 + 1) ^ 2 + (2 * z 2 + 1) ^ 2 + (2 * z 3 + 1) ^ 2 = 4) :
    ∀ i : Fin 4, z i = 0 ∨ z i = -1 := by
  have hge : ∀ a : ℤ, 1 ≤ (2 * a + 1) ^ 2 := fun a ↦ by
    have hne : 2 * a + 1 ≠ 0 := by omega
    exact sq_pos_iff.mpr hne
  have h0 : (2 * z 0 + 1) ^ 2 ≤ 1 := by linarith [hge (z 1), hge (z 2), hge (z 3)]
  have h1 : (2 * z 1 + 1) ^ 2 ≤ 1 := by linarith [hge (z 0), hge (z 2), hge (z 3)]
  have h2 : (2 * z 2 + 1) ^ 2 ≤ 1 := by linarith [hge (z 0), hge (z 1), hge (z 3)]
  have h3 : (2 * z 3 + 1) ^ 2 ≤ 1 := by linarith [hge (z 0), hge (z 1), hge (z 2)]
  have hmem : ∀ a : ℤ, (2 * a + 1) ^ 2 ≤ 1 → a = 0 ∨ a = -1 := fun a ha ↦ by
    have ha1 : 2 * a + 1 ≤ 1 := by nlinarith
    have ha2 : -1 ≤ 2 * a + 1 := by nlinarith
    omega
  intro i
  fin_cases i
  · exact hmem _ h0
  · exact hmem _ h1
  · exact hmem _ h2
  · exact hmem _ h3

/-- The $24$ minimal nonzero norm vectors of $D_4^*$ (`ZLattice.dual d4EuclideanLattice`)
coincide with $\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4 = \mathcal{X}(\{1, 4\})$ (with
$r_1 = r_4 = 1$). -/
theorem shell_dual_d4EuclideanLattice_eq_hyperoctUnion :
    ZLattice.shell (ZLattice.dual d4EuclideanLattice)
        (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2) =
      (hyperoctUnion 4 {1, 4} (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 4))) := by
  rw [minNorm_dual_d4EuclideanLattice, one_pow]
  ext v
  rw [SetLike.mem_coe, ZLattice.mem_shell, mem_dual_d4EuclideanLattice_iff]
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmem_union : v ∈ hyperoctUnion 4 {1, 4} (fun _ ↦ 1) ↔
      v ∈ genHyperoctahedron 4 1 ∨
        ∃ y ∈ genHyperoctahedron 4 4, (1 / 2 : ℝ) • y = v := by
    rw [mem_hyperoctUnion_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl | rfl, y, hy, rfl⟩
      · left
        simpa [Real.sqrt_one] using hy
      · right
        exact ⟨y, hy, by rw [hsqrt4]⟩
    · rintro (hv | ⟨y, hy, rfl⟩)
      · exact ⟨1, Or.inl rfl, v, hv, by simp [Real.sqrt_one]⟩
      · exact ⟨4, Or.inr rfl, y, hy, by rw [hsqrt4]⟩
  rw [hmem_union]
  constructor
  · rintro ⟨hint | hhalf, hnorm⟩
    · left
      rw [mem_genHyperoctahedron_iff]
      choose z hz using hint
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
      simp only [Real.norm_eq_abs, sq_abs, hz] at hnorm
      have hsum_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1 := by exact_mod_cast hnorm
      have hz_mem := int_sq_sum_four_eq_one hsum_sq
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [hz i]
        rcases hz_mem i with h | h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (by simp [h]))
      · have hcard := card_filter_ne_zero_of_int_pm_one hz hz_mem
        omega
    · right
      choose z hz using hhalf
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnorm
      simp only [Real.norm_eq_abs, sq_abs, hz] at hnorm
      have hsum4 : ((2 * z 0 + 1) ^ 2 + (2 * z 1 + 1) ^ 2 +
          (2 * z 2 + 1) ^ 2 + (2 * z 3 + 1) ^ 2 : ℤ) = 4 := by
        have hR : ((2 * (z 0 : ℝ) + 1) ^ 2 + (2 * (z 1 : ℝ) + 1) ^ 2 +
            (2 * (z 2 : ℝ) + 1) ^ 2 + (2 * (z 3 : ℝ) + 1) ^ 2) = 4 := by linarith
        exact_mod_cast hR
      have hz01 := odd_int_sq_sum_four_eq_four hsum4
      refine ⟨(2 : ℝ) • v, ?_, by ext i; simp⟩
      rw [mem_genHyperoctahedron_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, hz i]
        rcases hz01 i with h | h
        · exact Or.inr (Or.inr (by simp [h]))
        · exact Or.inl (by simp [h]; norm_num)
      · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ ((2 : ℝ) • v).ofLp i ≠ 0) =
            Finset.univ := by
          rw [Finset.filter_eq_self]
          intro i _
          simp only [PiLp.smul_apply, smul_eq_mul, hz i]
          rcases hz01 i with h | h
          · simp [h]
          · simp [h]; norm_num
        rw [hfilt, Finset.card_fin]
  · rintro (hv1 | ⟨y, hy4, rfl⟩)
    · rw [mem_genHyperoctahedron_iff] at hv1
      have hz_ex : ∀ i : Fin 4, ∃ zi : ℤ, v.ofLp i = (zi : ℝ) ∧ zi ∈ ({-1, 0, 1} : Finset ℤ) := by
        intro i
        rcases hv1.1 i with h | h | h
        · exact ⟨-1, by simp [h], by decide⟩
        · exact ⟨0, by simp [h], by decide⟩
        · exact ⟨1, by simp [h], by decide⟩
      choose z hz hzin using hz_ex
      have hz_mem : ∀ i : Fin 4, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i ↦ by
        have hi := hzin i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h <;> tauto
      have hcard := card_filter_ne_zero_of_int_pm_one hz hz_mem
      have hsum_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1 := by omega
      refine ⟨Or.inl fun i ↦ ⟨z i, hz i⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hz]
      exact_mod_cast hsum_sq
    · rw [mem_genHyperoctahedron_iff] at hy4
      have hy_pm : ∀ i : Fin 4, y.ofLp i = -1 ∨ y.ofLp i = 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ y.ofLp i ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hy4.2)
        intro i
        have hi_mem : i ∈ Finset.univ.filter fun j : Fin 4 ↦ y.ofLp j ≠ 0 := by
          rw [hfilt]
          exact Finset.mem_univ i
        have hne : y.ofLp i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
        rcases hy4.1 i with h | h | h
        · exact Or.inl h
        · exact False.elim (hne h)
        · exact Or.inr h
      refine ⟨Or.inr fun i ↦ ?_, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        rcases hy_pm i with h | h
        · exact ⟨-1, by simp [h]; norm_num⟩
        · exact ⟨0, by simp [h]⟩
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have hsq_i : ∀ i : Fin 4, ((1 / 2 : ℝ) * y.ofLp i) ^ 2 = 1 / 4 := fun i ↦ by
          rcases hy_pm i with h | h <;> simp [h] <;> norm_num
        rw [hsq_i 0, hsq_i 1, hsq_i 2, hsq_i 3]
        norm_num

/-- The $24$ minimal nonzero norm vectors of `ZLattice.dual d4EuclideanLattice` ($D_4^*$) equal
$\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4$ and form a spherical $5$-design on $S^3$. -/
theorem d4_dual_lattice_minShell_isSphericalDesign :
    ∃ u : Fin 24 → Quadrature.UnitSphere 3,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        ZLattice.shell (ZLattice.dual d4EuclideanLattice)
          (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2) ∧
      Quadrature.IsSphericalDesign 3 5 u := by
  obtain ⟨u, hu, huimg, hdes⟩ := d4_dual_minimal_isSphericalDesign
  refine ⟨u, hu, ?_, hdes⟩
  rw [shell_dual_d4EuclideanLattice_eq_hyperoctUnion]
  exact_mod_cast huimg

/-- Specializing $r = 1$ and $\rho = \sqrt{2}$ in the $(4, 2, 7)$ tight design yields
$\mathcal{X} = (\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4) \cup \mathcal{I}_2^4$, which
decomposes as the disjoint union of the minimal nonzero norm shell of $D_4^*$
(`ZLattice.dual d4EuclideanLattice`) and the minimal nonzero norm shell of $D_4$
(`d4EuclideanLattice`). -/
theorem cor_FG_3_d4_lattice_decomposition {w : ℝ} (hw : 0 < w) :
    let ρ := Real.sqrt 2
    let rFn : ℕ → ℝ := fun k ↦ if k = 2 then ρ else 1
    let wFn : ℕ → ℝ := fun k ↦ if k = 2 then ((1 : ℝ) ^ 6 / ρ ^ 6) * w else w
    (hyperoctUnion 4 {1, 2, 4} rFn : Set (EuclideanSpace ℝ (Fin 4))) =
      ZLattice.shell (ZLattice.dual d4EuclideanLattice)
        (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2) ∪
      ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) ∧
    Disjoint
      (ZLattice.shell (ZLattice.dual d4EuclideanLattice)
        (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2))
      (ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2)) ∧
    IsAntipodal (hyperoctUnion 4 {1, 2, 4} rFn) (orbitWeight 4 {1, 2, 4} rFn wFn) ∧
    IsTightEuclideanDesign (hyperoctUnion 4 {1, 2, 4} rFn) (orbitWeight 4 {1, 2, 4} rFn wFn) 7 := by
  intro ρ rFn wFn
  obtain ⟨_, _, _, _, hant, htight⟩ := cor_FG_3_remark_sqrt_two hw
  have hset : (hyperoctUnion 4 {1, 2, 4} rFn : Set (EuclideanSpace ℝ (Fin 4))) =
      ZLattice.shell (ZLattice.dual d4EuclideanLattice)
        (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2) ∪
      ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2) := by
    rw [shell_dual_d4EuclideanLattice_eq_hyperoctUnion,
      shell_d4EuclideanLattice_eq_genHyperoctahedron]
    ext x
    rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, mem_hyperoctUnion_iff,
      mem_hyperoctUnion_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hsqrt2 : (rFn 2 / Real.sqrt (2 : ℕ)) = 1 := by
      simp only [rFn, ↓reduceIte, ρ, Nat.cast_ofNat]
      exact div_self (Real.sqrt_ne_zero'.mpr zero_lt_two)
    have h1_mem : (1 : ℕ) = 1 ∨ (1 : ℕ) = 4 := Or.inl rfl
    have h4_mem : (4 : ℕ) = 1 ∨ (4 : ℕ) = 4 := Or.inr rfl
    have h1_mem3 : (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 ∨ (1 : ℕ) = 4 := Or.inl rfl
    have h2_mem3 : (2 : ℕ) = 1 ∨ (2 : ℕ) = 2 ∨ (2 : ℕ) = 4 := Or.inr (Or.inl rfl)
    have h4_mem3 : (4 : ℕ) = 1 ∨ (4 : ℕ) = 2 ∨ (4 : ℕ) = 4 := Or.inr (Or.inr rfl)
    constructor
    · rintro ⟨k, rfl | rfl | rfl, y, hy, rfl⟩
      · exact Or.inl ⟨1, h1_mem, y, hy, by simp [rFn]⟩
      · exact Or.inr (by rwa [hsqrt2, one_smul])
      · exact Or.inl ⟨4, h4_mem, y, hy, by simp [rFn]⟩
    · rintro (⟨k, rfl | rfl, y, hy, rfl⟩ | hx2)
      · exact ⟨1, h1_mem3, y, hy, by simp [rFn]⟩
      · exact ⟨4, h4_mem3, y, hy, by simp [rFn]⟩
      · exact ⟨2, h2_mem3, x, hx2, by rw [hsqrt2, one_smul]⟩
  have hdisj : Disjoint
      (ZLattice.shell (ZLattice.dual d4EuclideanLattice)
        (ZLattice.minNorm (ZLattice.dual d4EuclideanLattice) ^ 2))
      (ZLattice.shell d4EuclideanLattice (ZLattice.minNorm d4EuclideanLattice ^ 2)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [ZLattice.mem_shell, minNorm_dual_d4EuclideanLattice, one_pow] at hx1
    rw [ZLattice.mem_shell, minNorm_d4EuclideanLattice, Real.sq_sqrt zero_le_two] at hx2
    linarith [hx1.2, hx2.2]
  exact ⟨hset, hdisj, hant, htight⟩

end Papers.arxiv_2406_04023
