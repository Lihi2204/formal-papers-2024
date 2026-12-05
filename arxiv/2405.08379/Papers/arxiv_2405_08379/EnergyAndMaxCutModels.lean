module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2405_08379.Defs
public import Papers.arxiv_2405_08379.LexicographicReduction
public import Papers.arxiv_2405_08379.StructuredPackingModels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical Energy Minimization, Max-Cut, and Weighted Stable Set MINLP Models

This module formalizes the spherical particle energy minimization `MINLP` model, the graph
maximum-cut binary `MINLP` model (with simultaneous vertex reflection, graph-automorphism
symmetries, and the aggregated half-sum cut inequality), and the maximum-weight stable set integer
programming formulation with weight-preserving graph-automorphism symmetries from Sections 5.2,
6.3, 6.5, and 7.2 of Christopher Hojny, *"Detecting and Handling Reflection Symmetries in
Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Spherical energy minimization problem** (`Papers.arxiv_2405_08379`):
  - `energyMinMINLP`, `energyMinMINLP_obj`, `energyMinMINLP_center_matIdx`,
    `energyMinMINLP_isFeasible_iff`, `energyMinMINLP_three_two_obj_ge`,
    `energyMinMINLP_three_two_exists_feasible`: epigraph `MINLP` formulation for `n` separated
    particles on the unit sphere in `ℝ^d` under inverse-squared Euclidean pair potentials, positive
    objective lower bound, and separated `(3, 2)` feasibility witness.
  - `energyMin_isReflectionSymmetry_rowPerm`, `energyMin_isReflectionSymmetry_colPerm`,
    `energyMin_isReflectionSymmetry_colRefl`, `energyMin_exists_orbit_colReflHandling`: particle
    permutation, coordinate permutation, coordinate reflection symmetries, and orbit normal-form
    existence.
- **Maximum-cut problem** (`Papers.arxiv_2405_08379`):
  - `maxCutVertexIdx`, `maxCutEdgeIdx`, `maxCutMINLP`, `maxCutMINLP_center`, `maxCutMINLP_obj`,
    `maxCutMINLP_isFeasible_iff`: binary vertex-and-edge `MINLP` formulation on
    `G : SimpleGraph (Fin n)`.
  - `maxCutVertexRefl`, `maxCut_reflAction_vertexRefl`, `maxCut_isReflectionSymmetry_vertexRefl`,
    `maxCutAutPerm`, `maxCut_isPermSymmetry_aut`, `maxCut_isReflectionSymmetry_aut`,
    `maxCut_exists_refl_sum_ge`: simultaneous vertex complementation `x_v ↦ 1 - x_v`, induced
    automorphism symmetries, and existence of a cut representative with `∑_v x_v ≥ n / 2`.
- **Maximum-weight stable set problem** (`Papers.arxiv_2405_08379`):
  - `stableSetMINLP`, `stableSetMINLP_center`, `stableSetMINLP_obj`,
    `stableSetMINLP_isFeasible_iff`, `stableSetMINLP_support_isStableSet`,
    `stableSetMINLP_indicator_isFeasible`: binary integer
    program for maximum-weight stable sets on `H : SimpleGraph (Fin n)` with node weights `w`.
  - `stableSet_isPermSymmetry_aut`, `stableSet_isReflectionSymmetry_aut`: every weight-preserving
    automorphism `φ : H ≃g H` (`∀ v, w (φ v) = w v`) induces both a permutation symmetry and a
    reflection symmetry of `stableSetMINLP H w`.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 5.2 (`\label{sec:illustrateFramework}`, Figure 7 `\label{fig:illustrateCallback}`,
  lines 2126–2168): `stableSetMINLP`, `stableSetMINLP_obj`, `stableSetMINLP_isFeasible_iff`,
  `stableSetMINLP_support_isStableSet`, `stableSetMINLP_indicator_isFeasible`,
  `stableSet_isPermSymmetry_aut`, `stableSet_isReflectionSymmetry_aut`.
- Section 6.3 Proposition 6.1: `energyMin_exists_orbit_colReflHandling`.
- Section 6.5 Equation (5) (`\label{eq:simpleRefl}`, lines 2730–2754): `maxCut_exists_refl_sum_ge`.
- Section 7.2 (`\label{sec:numericsApplications}`, Energy Minimization Problem, lines 3090–3107):
  `energyMinMINLP` and its symmetry theorems.
- Section 7.2 (`\label{sec:numericsApplications}`, Max-Cut, lines 3108–3130):
  `maxCutVertexIdx`, `maxCutEdgeIdx`, `maxCutMINLP`, `maxCutVertexRefl`, `maxCutAutPerm`, and their
  symmetry theorems.

## Formalization Notes

None in the energy minimization, max-cut, or weighted stable set formulations.
-/

public section

namespace Papers.arxiv_2405_08379

section PairwiseSumHelpers

private theorem two_mul_sum_lt {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hsym : ∀ s t, f s t = f t s) :
    2 * (∑ s : Fin n, ∑ t : Fin n, if s < t then f s t else 0) =
      ∑ s : Fin n, ∑ t : Fin n, if s ≠ t then f s t else 0 := by
  have hsplit : ∀ s t : Fin n,
      (if s ≠ t then f s t else 0) =
        (if s < t then f s t else 0) + (if t < s then f s t else 0) := by
    intro s t
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
  have hgt_eq : (∑ s : Fin n, ∑ t : Fin n, if t < s then f s t else 0) =
      ∑ s : Fin n, ∑ t : Fin n, if s < t then f s t else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hsym t s]
  simp_rw [hsplit, Finset.sum_add_distrib, hgt_eq]
  ring

private theorem sum_lt_perm_eq {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hsym : ∀ s t, f s t = f t s) (π : Equiv.Perm (Fin n)) :
    (∑ s : Fin n, ∑ t : Fin n, if s < t then f (π s) (π t) else 0) =
      ∑ s : Fin n, ∑ t : Fin n, if s < t then f s t else 0 := by
  have h1 := two_mul_sum_lt (f := fun s t ↦ f (π s) (π t)) (fun s t ↦ hsym (π s) (π t))
  have h2 := two_mul_sum_lt hsym
  have hne : (∑ s : Fin n, ∑ t : Fin n, if s ≠ t then f (π s) (π t) else 0) =
      ∑ s : Fin n, ∑ t : Fin n, if s ≠ t then f s t else 0 := by
    have hinner : ∀ s : Fin n,
        (∑ t : Fin n, if s ≠ t then f (π s) (π t) else 0) =
          ∑ t' : Fin n, if π s ≠ t' then f (π s) t' else 0 := fun s ↦ by
      rw [← Equiv.sum_comp π (fun t' ↦ if π s ≠ t' then f (π s) t' else 0)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [π.injective.ne_iff]
    simp_rw [hinner]
    exact Equiv.sum_comp π (fun s' ↦ ∑ t' : Fin n, if s' ≠ t' then f s' t' else 0)
  linarith

end PairwiseSumHelpers

section EnergyMinimization

/-- Epigraph `MINLP` formulation of the spherical particle energy minimization problem: minimize
auxiliary epigraph variable `α` subject to `∑_i (x^s_i)^2 = 1`, pairwise particle separation
`0 < ∑_i (x^s_i - x^t_i)^2` for `s < t`, `(∑_{s < t} (∑_i (x^s_i - x^t_i)^2)⁻¹) - α ≤ 0`, and
`-1 ≤ x^s_i ≤ 1`. -/
noncomputable def energyMinMINLP (n d : ℕ) : MINLP (n * d + 1) (2 * n + 1 + n * n) where
  c k := if k = auxIdx n d then 1 else 0
  g k v := by
    classical
    exact
      if hk : k.val < n then
        (∑ i : Fin d, (vecToMat v ⟨k.val, hk⟩ i) ^ 2) - 1
      else if hk1 : k.val < 2 * n then
        1 - ∑ i : Fin d, (vecToMat v ⟨k.val - n, by omega⟩ i) ^ 2
      else if hk2 : k.val = 2 * n then
        (∑ s : Fin n, ∑ t : Fin n,
          if s < t then (∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2)⁻¹ else 0) - vecAux v
      else
        let p := finProdFinEquiv.symm ⟨k.val - (2 * n + 1), by have := k.isLt; omega⟩
        if p.1 < p.2 ∧ ∑ i : Fin d, (vecToMat v p.1 i - vecToMat v p.2 i) ^ 2 = 0 then 1 else 0
  lower k := if k.val < n * d then ((-1 : ℝ) : WithBot ℝ) else ⊥
  upper k := if k.val < n * d then ((1 : ℝ) : WithTop ℝ) else ⊤
  intVars := ∅

/-- Linear objective of `energyMinMINLP n d` equals the epigraph variable `vecAux v`. -/
@[simp, grind =] theorem energyMinMINLP_obj (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (energyMinMINLP n d).obj v = vecAux v := by
  have h := single_coord_obj (energyMinMINLP n d) (auxIdx n d) 1 (fun _ ↦ rfl) v
  rw [vecAux_apply]; linarith

/-- Every particle-coordinate variable in `energyMinMINLP n d` has domain reflection center `0`. -/
@[simp, grind =] theorem energyMinMINLP_center_matIdx (n d : ℕ) (s : Fin n) (i : Fin d) :
    (energyMinMINLP n d).center (matIdx n d s i) = 0 := by
  have h := (energyMinMINLP n d).center_coe_coe (i := matIdx n d s i) (a := -1) (b := 1)
    (by simp [energyMinMINLP]) (by simp [energyMinMINLP])
  linarith

/-- Explicit feasibility characterization of `energyMinMINLP n d`, including pairwise particle
separation `0 < ∑_i (x^s_i - x^t_i)^2` for all `s < t`. -/
theorem energyMinMINLP_isFeasible_iff (n d : ℕ) (v : Fin (n * d + 1) → ℝ) :
    (energyMinMINLP n d).IsFeasible v ↔
      (∀ s : Fin n, ∑ i : Fin d, (vecToMat v s i) ^ 2 = 1) ∧
      (∀ s t : Fin n, s < t → 0 < ∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2) ∧
      (∑ s : Fin n, ∑ t : Fin n,
        if s < t then (∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2)⁻¹ else 0) ≤
        vecAux v ∧
      (∀ s i, -1 ≤ vecToMat v s i ∧ vecToMat v s i ≤ 1) := by
  rw [MINLP.isFeasible_iff]
  constructor
  · rintro ⟨hg, hb, _⟩
    have ⟨hbm, _⟩ := (forall_mat_bounds_iff v).mp hb
    refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, ?_, hbm⟩
    · have hs_lt := s.isLt
      have h1 := hg ⟨s.val, by omega⟩
      have h2 := hg ⟨n + s.val, by omega⟩
      simp only [energyMinMINLP, hs_lt, ↓reduceDIte, Fin.eta] at h1
      simp only [energyMinMINLP, show ¬ n + s.val < n by omega,
        show n + s.val < 2 * n by omega, ↓reduceDIte] at h2
      have hs : (⟨n + s.val - n, by omega⟩ : Fin n) = s := Fin.ext (by simp)
      rw [hs] at h2; linarith
    · let idx := finProdFinEquiv (s, t)
      have hidx_lt := idx.isLt
      have hp := hg ⟨2 * n + 1 + idx.val, by omega⟩
      simp only [energyMinMINLP, show ¬ 2 * n + 1 + idx.val < n by omega,
        show ¬ 2 * n + 1 + idx.val < 2 * n by omega,
        show ¬ 2 * n + 1 + idx.val = 2 * n by omega, ↓reduceDIte] at hp
      have hidx : (⟨2 * n + 1 + idx.val - (2 * n + 1), by omega⟩ : Fin (n * n)) = idx :=
        Fin.ext (by simp)
      rw [hidx, Equiv.symm_apply_apply] at hp
      have hnonneg : 0 ≤ ∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      by_contra hnot
      have hzero : ∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2 = 0 := by linarith
      simp only [hst, hzero, and_self, ↓reduceIte] at hp
      linarith
    · have he := hg ⟨2 * n, by omega⟩
      simp only [energyMinMINLP, show ¬ 2 * n < n by omega,
        show ¬ 2 * n < 2 * n by omega, ↓reduceDIte] at he
      linarith
  · rintro ⟨hsph, hsep, hepi, hbm⟩
    refine ⟨fun k ↦ ?_, (forall_mat_bounds_iff v).mpr ⟨hbm, bot_le, le_top⟩, fun _ h ↦ h.elim⟩
    simp only [energyMinMINLP]
    split_ifs with hk0 hk1 hk2 hk3
    · linarith [hsph ⟨k.val, hk0⟩]
    · linarith [hsph ⟨k.val - n, by omega⟩]
    · linarith
    · exact absurd hk3.2 (ne_of_gt (hsep _ _ hk3.1))
    · norm_num

private lemma energyMin_rowPerm_fwd (n d : ℕ) (π : Equiv.Perm (Fin n)) (v : Fin (n * d + 1) → ℝ)
    (hv : (energyMinMINLP n d).IsFeasible v) :
    (energyMinMINLP n d).IsFeasible
      (reflAction (energyMinMINLP n d).center (matRowSignedPerm n d π) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matRowSignedPerm (energyMinMINLP_center_matIdx n d) π v
  rw [energyMinMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hsph, hsep, hepi, hbm⟩ := hv
  rw [hm, ha]; simp only [rowPermAction_apply]
  have hsq_sym : ∀ s t : Fin n,
      (∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2) =
        ∑ i : Fin d, (vecToMat v t i - vecToMat v s i) ^ 2 :=
    fun s t ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun s ↦ hsph (π⁻¹ s), fun s t hst ↦ ?_, ?_, fun s i ↦ hbm (π⁻¹ s) i⟩
  · rcases lt_trichotomy (π⁻¹ s) (π⁻¹ t) with hlt | heq | hgt
    · exact hsep (π⁻¹ s) (π⁻¹ t) hlt
    · exact absurd (π⁻¹.injective heq) (ne_of_lt hst)
    · rw [hsq_sym]; exact hsep (π⁻¹ t) (π⁻¹ s) hgt
  · have hsym : ∀ s t : Fin n,
        (∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2)⁻¹ =
          (∑ i : Fin d, (vecToMat v t i - vecToMat v s i) ^ 2)⁻¹ :=
      fun s t ↦ congrArg Inv.inv (hsq_sym s t)
    rw [sum_lt_perm_eq hsym π⁻¹]; exact hepi

/-- Every row (particle) permutation is a reflection symmetry of `energyMinMINLP`. -/
theorem energyMin_isReflectionSymmetry_rowPerm (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (energyMinMINLP n d).IsReflectionSymmetry (matRowSignedPerm n d π) := by
  exact isReflectionSymmetry_of_forward (energyMin_rowPerm_fwd n d π)
    (matRowSignedPerm_inv n d π ▸ energyMin_rowPerm_fwd n d π⁻¹) fun v ↦ by
      rw [energyMinMINLP_obj, energyMinMINLP_obj,
        (reflAction_matRowSignedPerm (energyMinMINLP_center_matIdx n d) π v).2]

private lemma energyMin_colPerm_fwd (n d : ℕ) (σ : Equiv.Perm (Fin d)) (v : Fin (n * d + 1) → ℝ)
    (hv : (energyMinMINLP n d).IsFeasible v) :
    (energyMinMINLP n d).IsFeasible
      (reflAction (energyMinMINLP n d).center (matColSignedPerm n d σ) v) := by
  obtain ⟨hm, ha⟩ := reflAction_matColSignedPerm (energyMinMINLP_center_matIdx n d) σ v
  rw [energyMinMINLP_isFeasible_iff] at hv ⊢
  obtain ⟨hsph, hsep, hepi, hbm⟩ := hv
  rw [hm, ha]; simp only [colPermAction_apply]
  have hsum : ∀ s t : Fin n,
      (∑ i : Fin d, (vecToMat v s (σ⁻¹ i) - vecToMat v t (σ⁻¹ i)) ^ 2) =
        ∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2 := fun s t ↦
    Equiv.sum_comp σ⁻¹ (fun i ↦ (vecToMat v s i - vecToMat v t i) ^ 2)
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, ?_, fun s i ↦ hbm s (σ⁻¹ i)⟩
  · rw [Equiv.sum_comp σ⁻¹ (fun i ↦ (vecToMat v s i) ^ 2)]; exact hsph s
  · rw [hsum s t]; exact hsep s t hst
  · simp_rw [hsum]; exact hepi

/-- Every column (coordinate) permutation is a reflection symmetry of `energyMinMINLP`. -/
theorem energyMin_isReflectionSymmetry_colPerm (n d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (energyMinMINLP n d).IsReflectionSymmetry (matColSignedPerm n d σ) := by
  exact isReflectionSymmetry_of_forward (energyMin_colPerm_fwd n d σ)
    (matColSignedPerm_inv n d σ ▸ energyMin_colPerm_fwd n d σ⁻¹) fun v ↦ by
      rw [energyMinMINLP_obj, energyMinMINLP_obj,
        (reflAction_matColSignedPerm (energyMinMINLP_center_matIdx n d) σ v).2]

/-- Every column reflection bitmask is a reflection symmetry of `energyMinMINLP`. -/
theorem energyMin_isReflectionSymmetry_colRefl (n d : ℕ) (mask : Fin d → Bool) :
    (energyMinMINLP n d).IsReflectionSymmetry (matColReflSignedPerm n d mask) := by
  refine isReflectionSymmetry_of_involutive (matColReflSignedPerm_inv n d mask) (fun v hv ↦ ?_)
    (fun v ↦ ?_)
  · obtain ⟨hm, ha⟩ := reflAction_matColReflSignedPerm (energyMinMINLP_center_matIdx n d) mask v
    rw [energyMinMINLP_isFeasible_iff] at hv ⊢
    obtain ⟨hsph, hsep, hepi, hbm⟩ := hv
    have hsq : ∀ s t : Fin n,
        (∑ i : Fin d,
          (colReflAction 0 mask (vecToMat v) s i - colReflAction 0 mask (vecToMat v) t i) ^ 2) =
          ∑ i : Fin d, (vecToMat v s i - vecToMat v t i) ^ 2 := fun s t ↦
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
        cases mask i
        · simp
        · simp; ring
    rw [hm, ha]; refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, ?_, fun s i ↦ ?_⟩
    · have hsum : (∑ i : Fin d, (colReflAction 0 mask (vecToMat v) s i) ^ 2) =
          ∑ i : Fin d, (vecToMat v s i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
          cases mask i <;> simp
      rw [hsum]; exact hsph s
    · rw [hsq s t]; exact hsep s t hst
    · simp_rw [hsq]; exact hepi
    · simp only [colReflAction_apply, Pi.zero_apply, mul_zero, zero_sub]
      cases mask i
      · simpa using hbm s i
      · simp only [↓reduceIte]; exact ⟨by linarith [(hbm s i).2], by linarith [(hbm s i).1]⟩
  · rw [energyMinMINLP_obj, energyMinMINLP_obj,
      (reflAction_matColReflSignedPerm (energyMinMINLP_center_matIdx n d) mask v).2]

/-- Every feasible solution of `energyMinMINLP n d` admits an objective-preserving element in its
reflection-symmetry orbit whose particle-coordinate matrix satisfies `SatisfiesColReflHandling 0`.
-/
theorem energyMin_exists_orbit_colReflHandling (n d : ℕ) {v : Fin (n * d + 1) → ℝ}
    (hv : (energyMinMINLP n d).IsFeasible v) :
    ∃ γ ∈ (energyMinMINLP n d).reflectionSymmetryGroup,
      let v' := reflAction (energyMinMINLP n d).center γ v
      (energyMinMINLP n d).IsFeasible v' ∧
        (energyMinMINLP n d).obj v' = (energyMinMINLP n d).obj v ∧
        SatisfiesColReflHandling 0 (vecToMat v') := by
  exact exists_orbit_colReflHandling (energyMinMINLP_center_matIdx n d)
    (energyMin_isReflectionSymmetry_rowPerm n d) (energyMin_isReflectionSymmetry_colRefl n d) hv

/-- Every feasible solution of `energyMinMINLP 3 2` has objective at least `3 / 4 > 0`, ruling out
spurious zero-energy particle collisions. -/
theorem energyMinMINLP_three_two_obj_ge (v : Fin (3 * 2 + 1) → ℝ)
    (hv : (energyMinMINLP 3 2).IsFeasible v) :
    (3 : ℝ) / 4 ≤ (energyMinMINLP 3 2).obj v := by
  obtain ⟨hsph, hsep, hepi, _⟩ := (energyMinMINLP_isFeasible_iff 3 2 v).mp hv
  have hpair : ∀ s t : Fin 3, s < t →
      (1 : ℝ) / 4 ≤ (∑ i : Fin 2, (vecToMat v s i - vecToMat v t i) ^ 2)⁻¹ := fun s t hst ↦ by
    have hpos := hsep s t hst
    have hle4 : ∑ i : Fin 2, (vecToMat v s i - vecToMat v t i) ^ 2 ≤ 4 := by
      have hs := hsph s; have ht := hsph t
      simp only [Fin.sum_univ_two] at hs ht ⊢
      nlinarith [sq_nonneg (vecToMat v s 0 + vecToMat v t 0),
        sq_nonneg (vecToMat v s 1 + vecToMat v t 1)]
    rw [one_div, inv_le_inv₀ (by norm_num) hpos]
    exact hle4
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  simp only [Fin.sum_univ_two, vecToMat_apply] at h01 h02 h12
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, vecToMat_apply, vecAux_apply] at hepi
  rw [energyMinMINLP_obj, vecAux_apply]
  norm_num at hepi
  linarith

/-- Non-degenerate separated three-particle configuration `(1, 0), (-1, 0), (0, 1)` on the unit
circle in `ℝ^2` with exact pairwise repulsive energy `5 / 4`. -/
theorem energyMinMINLP_three_two_exists_feasible :
    ∃ v : Fin (3 * 2 + 1) → ℝ,
      (energyMinMINLP 3 2).IsFeasible v ∧ (energyMinMINLP 3 2).obj v = 5 / 4 := by
  let v₀ : Fin (3 * 2 + 1) → ℝ := ![1, 0, -1, 0, 0, 1, 5 / 4]
  have hm (s : Fin 3) (i : Fin 2) :
      vecToMat v₀ s i = (![![1, 0], ![-1, 0], ![0, 1]] : Fin 3 → Fin 2 → ℝ) s i := by
    fin_cases s <;> fin_cases i <;> rfl
  have ha : vecAux v₀ = 5 / 4 := rfl
  refine ⟨v₀, ?_, by rw [energyMinMINLP_obj, ha]⟩
  rw [energyMinMINLP_isFeasible_iff]
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, ?_, fun s i ↦ ?_⟩
  · fin_cases s <;> simp only [Fin.sum_univ_two, hm] <;> norm_num
  · fin_cases s <;> fin_cases t <;> simp at hst <;> simp only [Fin.sum_univ_two, hm] <;> norm_num
  · simp only [Fin.sum_univ_three, Fin.sum_univ_two, hm, ha]
    norm_num
  · fin_cases s <;> fin_cases i <;> simp only [hm] <;> norm_num

end EnergyMinimization

section MaxCut

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Variable index of the binary vertex variable `x_v` in `maxCutMINLP G`. -/
def maxCutVertexIdx (v : Fin n) : Fin (n + Fintype.card G.edgeSet) :=
  finSumFinEquiv (Sum.inl v)

/-- Variable index of the binary edge variable `y_e` in `maxCutMINLP G`. -/
noncomputable def maxCutEdgeIdx (e : G.edgeSet) : Fin (n + Fintype.card G.edgeSet) :=
  finSumFinEquiv (Sum.inr (Fintype.equivFin G.edgeSet e))

@[simp, grind =] lemma maxCutVertexIdx_val (v : Fin n) :
    (maxCutVertexIdx G v).val = v.val := by
  simp [maxCutVertexIdx]

/-- Binary `MINLP` formulation of the maximum-cut problem on `G : SimpleGraph (Fin n)`:
maximize `∑_{e ∈ E} y_e` subject to `x_u + x_v + y_{u,v} ≤ 2` and `-x_u - x_v + y_{u,v} ≤ 0`
for every edge `{u, v} ∈ E`, with `x_v, y_e ∈ {0, 1}`. -/
noncomputable def maxCutMINLP : MINLP (n + Fintype.card G.edgeSet) (2 * (n * n)) where
  c k := if k.val < n then 0 else -1
  g k z :=
    if hk : k.val < n * n then
      let p := finProdFinEquiv.symm ⟨k.val, hk⟩
      if h : G.Adj p.1 p.2 then
        z (maxCutVertexIdx G p.1) + z (maxCutVertexIdx G p.2) +
          z (maxCutEdgeIdx G ⟨s(p.1, p.2), h⟩) - 2
      else 0
    else
      let p := finProdFinEquiv.symm ⟨k.val - n * n, by omega⟩
      if h : G.Adj p.1 p.2 then
        -z (maxCutVertexIdx G p.1) - z (maxCutVertexIdx G p.2) +
          z (maxCutEdgeIdx G ⟨s(p.1, p.2), h⟩)
      else 0
  lower := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ)
  intVars := Set.univ

/-- Every binary variable in `maxCutMINLP G` has reflection center `1 / 2`. -/
@[simp, grind =] theorem maxCutMINLP_center (k : Fin (n + Fintype.card G.edgeSet)) :
    (maxCutMINLP G).center k = 1 / 2 := by
  have h := (maxCutMINLP G).center_coe_coe (i := k) (a := 0) (b := 1) rfl rfl
  linarith

/-- Linear objective of `maxCutMINLP G` equals `-∑_{e ∈ E} y_e`. -/
theorem maxCutMINLP_obj (z : Fin (n + Fintype.card G.edgeSet) → ℝ) :
    (maxCutMINLP G).obj z = -∑ e : G.edgeSet, z (maxCutEdgeIdx G e) := by
  rw [MINLP.obj_def, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hleft : (∑ v : Fin n, (maxCutMINLP G).c (finSumFinEquiv (Sum.inl v)) *
      z (finSumFinEquiv (Sum.inl v))) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [maxCutMINLP, v.isLt]
  have hright : (∑ j : Fin (Fintype.card G.edgeSet),
      (maxCutMINLP G).c (finSumFinEquiv (Sum.inr j)) * z (finSumFinEquiv (Sum.inr j))) =
      -∑ e : G.edgeSet, z (maxCutEdgeIdx G e) := by
    rw [← Equiv.sum_comp (Fintype.equivFin G.edgeSet), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [maxCutMINLP, maxCutEdgeIdx, show ¬ n + (Fintype.equivFin G.edgeSet e).val < n by omega]
  rw [hleft, zero_add, hright]

/-- Explicit feasibility characterization of `maxCutMINLP G`. -/
theorem maxCutMINLP_isFeasible_iff (z : Fin (n + Fintype.card G.edgeSet) → ℝ) :
    (maxCutMINLP G).IsFeasible z ↔
      (∀ u v : Fin n, ∀ h : G.Adj u v,
        z (maxCutVertexIdx G u) + z (maxCutVertexIdx G v) +
            z (maxCutEdgeIdx G ⟨s(u, v), h⟩) ≤ 2 ∧
          -z (maxCutVertexIdx G u) - z (maxCutVertexIdx G v) +
            z (maxCutEdgeIdx G ⟨s(u, v), h⟩) ≤ 0) ∧
      (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧
      (∀ k, ∃ m : ℤ, z k = m) := by
  rw [MINLP.isFeasible_iff]
  constructor
  · rintro ⟨hg, hb, hi⟩
    refine ⟨fun u v h ↦ ⟨?_, ?_⟩, fun k ↦ ?_, fun k ↦ hi k (Set.mem_univ k)⟩
    · let k : Fin (2 * (n * n)) := ⟨(finProdFinEquiv (u, v)).val, by omega⟩
      have hk := hg k
      have hklt : k.val < n * n := (finProdFinEquiv (u, v)).isLt
      simp only [maxCutMINLP, hklt, ↓reduceDIte] at hk
      have hfin : (⟨k.val, hklt⟩ : Fin (n * n)) = finProdFinEquiv (u, v) := Fin.ext rfl
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk
      simp only [h, ↓reduceDIte] at hk; linarith
    · have hp_lt := (finProdFinEquiv (u, v)).isLt
      let k : Fin (2 * (n * n)) := ⟨n * n + (finProdFinEquiv (u, v)).val, by omega⟩
      have hk := hg k
      simp only [maxCutMINLP, show ¬ k.val < n * n by dsimp [k]; omega, ↓reduceDIte] at hk
      have hfin : (⟨k.val - n * n, by dsimp [k]; omega⟩ : Fin (n * n)) = finProdFinEquiv (u, v) :=
        Fin.ext (by simp [k])
      rw [hfin, finProdFinEquiv.symm_apply_apply] at hk
      simp only [h, ↓reduceDIte] at hk; linarith
    · exact ⟨WithBot.coe_le_coe.mp (hb k).1, WithTop.coe_le_coe.mp (hb k).2⟩
  · rintro ⟨hedge, hb, hi⟩
    refine ⟨fun k ↦ ?_,
      fun k ↦ ⟨WithBot.coe_le_coe.mpr (hb k).1, WithTop.coe_le_coe.mpr (hb k).2⟩,
      fun k _ ↦ hi k⟩
    simp only [maxCutMINLP]
    split_ifs with hk h1 h2
    · linarith [(hedge _ _ h1).1]
    · exact le_rfl
    · linarith [(hedge _ _ h2).2]
    · exact le_rfl

/-- Simultaneous reflection of all vertex variables `x_v ↦ 1 - x_v` (fixing all `y_e`) in
`maxCutMINLP G`. -/
def maxCutVertexRefl : SignedPerm (n + Fintype.card G.edgeSet) :=
  ⟨1, fun k ↦ decide (k.val < n)⟩

/-- Action of `maxCutVertexRefl G` sends `x_v ↦ 1 - x_v` and fixes `y_e`. -/
theorem maxCut_reflAction_vertexRefl (z : Fin (n + Fintype.card G.edgeSet) → ℝ) :
    (∀ v : Fin n, reflAction (maxCutMINLP G).center (maxCutVertexRefl G) z (maxCutVertexIdx G v) =
        1 - z (maxCutVertexIdx G v)) ∧
    (∀ e : G.edgeSet, reflAction (maxCutMINLP G).center (maxCutVertexRefl G) z (maxCutEdgeIdx G e) =
        z (maxCutEdgeIdx G e)) := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, maxCutVertexRefl,
      inv_one, Equiv.Perm.one_apply, maxCutVertexIdx_val, v.isLt, decide_true, ↓reduceIte,
      maxCutMINLP_center]
    ring
  · simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, maxCutVertexRefl,
      inv_one, Equiv.Perm.one_apply, maxCutEdgeIdx, finSumFinEquiv_apply_right, Fin.val_natAdd,
      show ¬ n + (Fintype.equivFin G.edgeSet e).val < n by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte, one_mul, maxCutMINLP_center]
    ring

/-- Simultaneous vertex reflection `x_v ↦ 1 - x_v` is a reflection symmetry of `maxCutMINLP G`. -/
theorem maxCut_isReflectionSymmetry_vertexRefl :
    (maxCutMINLP G).IsReflectionSymmetry (maxCutVertexRefl G) := by
  refine isReflectionSymmetry_of_involutive (by ext k <;> simp [maxCutVertexRefl])
    (fun z hz ↦ ?_) (fun z ↦ ?_)
  · obtain ⟨hv_act, he_act⟩ := maxCut_reflAction_vertexRefl G z
    rw [maxCutMINLP_isFeasible_iff] at hz ⊢
    obtain ⟨hedge, hb, hi⟩ := hz
    refine ⟨fun u v h ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hv_act u, hv_act v, he_act ⟨s(u, v), h⟩]
      exact ⟨by linarith [(hedge u v h).2], by linarith [(hedge u v h).1]⟩
    · simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, maxCutVertexRefl,
        inv_one, Equiv.Perm.one_apply, maxCutMINLP_center]
      cases decide (k.val < n)
      · simpa using hb k
      · simp only [↓reduceIte]; exact ⟨by linarith [(hb k).2], by linarith [(hb k).1]⟩
    · obtain ⟨m, hm⟩ := hi k
      simp only [reflAction_apply, SignedPerm.inv_sign, SignedPerm.inv_perm, maxCutVertexRefl,
        inv_one, Equiv.Perm.one_apply, maxCutMINLP_center, hm]
      cases decide (k.val < n)
      · exact ⟨m, by simp⟩
      · exact ⟨1 - m, by simp; ring⟩
  · obtain ⟨_, he_act⟩ := maxCut_reflAction_vertexRefl G z
    rw [maxCutMINLP_obj, maxCutMINLP_obj]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ he_act e

omit [DecidableRel G.Adj] in
private lemma mem_edgeSet_map_iso (φ : G ≃g G) {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    Sym2.map φ e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    simpa [SimpleGraph.mem_edgeSet] using φ.map_rel_iff.mpr he

omit [DecidableRel G.Adj] in
private def maxCutEdgeAut (φ : G ≃g G) : Equiv.Perm G.edgeSet where
  toFun e := ⟨Sym2.map φ e.1, mem_edgeSet_map_iso G φ e.2⟩
  invFun e := ⟨Sym2.map φ.symm e.1, mem_edgeSet_map_iso G φ.symm e.2⟩
  left_inv e := Subtype.ext (by dsimp only; rw [Sym2.map_map]; simp)
  right_inv e := Subtype.ext (by dsimp only; rw [Sym2.map_map]; simp)

/-- Variable permutation on `Fin (n + Fintype.card G.edgeSet)` induced by a graph automorphism
`φ : G ≃g G`, relabeling `x_v` and `y_e` consistently. -/
noncomputable def maxCutAutPerm (φ : G ≃g G) : Equiv.Perm (Fin (n + Fintype.card G.edgeSet)) :=
  finSumFinEquiv.permCongr
    (Equiv.Perm.sumCongr φ.toEquiv ((Fintype.equivFin G.edgeSet).permCongr (maxCutEdgeAut G φ)))

private lemma maxCutAutPerm_inv_vertex (φ : G ≃g G) (v : Fin n) :
    (maxCutAutPerm G φ)⁻¹ (maxCutVertexIdx G v) = maxCutVertexIdx G (φ.symm v) := by
  simp [maxCutAutPerm, maxCutVertexIdx, Equiv.permCongr_def]; rfl

private lemma maxCutAutPerm_inv_edge (φ : G ≃g G) (e : G.edgeSet) :
    (maxCutAutPerm G φ)⁻¹ (maxCutEdgeIdx G e) =
      maxCutEdgeIdx G ((maxCutEdgeAut G φ)⁻¹ e) := by
  simp [maxCutAutPerm, maxCutEdgeIdx, Equiv.permCongr_def]

private lemma maxCut_aut_fwd (φ : G ≃g G) (z : Fin (n + Fintype.card G.edgeSet) → ℝ)
    (hz : (maxCutMINLP G).IsFeasible z) :
    (maxCutMINLP G).IsFeasible (permAction (maxCutAutPerm G φ) z) := by
  rw [maxCutMINLP_isFeasible_iff] at hz ⊢
  obtain ⟨hedge, hb, hi⟩ := hz
  refine ⟨fun u v h ↦ ?_, fun k ↦ hb _, fun k ↦ hi _⟩
  have h' : G.Adj (φ.symm u) (φ.symm v) := φ.symm.map_rel_iff.mpr h
  have heq : ((maxCutEdgeAut G φ)⁻¹ ⟨s(u, v), h⟩ : G.edgeSet) =
      ⟨s(φ.symm u, φ.symm v), h'⟩ := Subtype.ext rfl
  simp only [permAction_apply, maxCutAutPerm_inv_vertex, maxCutAutPerm_inv_edge, heq]
  exact hedge (φ.symm u) (φ.symm v) h'

/-- Every graph automorphism `φ : G ≃g G` induces a permutation symmetry of `maxCutMINLP G`. -/
theorem maxCut_isPermSymmetry_aut (φ : G ≃g G) :
    (maxCutMINLP G).IsPermSymmetry (maxCutAutPerm G φ) := by
  have hinv_eq : (maxCutAutPerm G φ)⁻¹ = maxCutAutPerm G φ.symm := by
    ext k
    have hsum : ∀ p : Fin n ⊕ Fin (Fintype.card G.edgeSet),
        (maxCutAutPerm G φ)⁻¹ (finSumFinEquiv p) = maxCutAutPerm G φ.symm (finSumFinEquiv p) := by
      rintro (v | j)
      · simp [maxCutAutPerm, Equiv.permCongr_def]; rfl
      · simp [maxCutAutPerm, maxCutEdgeAut, Equiv.permCongr_def]
    have h := hsum (finSumFinEquiv.symm k)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg Fin.val h
  refine isPermSymmetry_of_forward (maxCut_aut_fwd G φ) (hinv_eq ▸ maxCut_aut_fwd G φ.symm)
    fun z ↦ ?_
  rw [maxCutMINLP_obj, maxCutMINLP_obj]
  congr 1; simp only [permAction_apply, maxCutAutPerm_inv_edge]
  exact Equiv.sum_comp (maxCutEdgeAut G φ)⁻¹ (fun e ↦ z (maxCutEdgeIdx G e))

/-- Every graph automorphism `φ : G ≃g G` also induces a reflection symmetry of `maxCutMINLP G`
via `signedPermOfPerm`. -/
theorem maxCut_isReflectionSymmetry_aut (φ : G ≃g G) :
    (maxCutMINLP G).IsReflectionSymmetry (signedPermOfPerm (maxCutAutPerm G φ)) := by
  have hact : ∀ z, reflAction (maxCutMINLP G).center (signedPermOfPerm (maxCutAutPerm G φ)) z =
      permAction (maxCutAutPerm G φ) z := fun z ↦ by
    ext k
    rw [reflAction_apply, permAction_apply, ← map_inv]
    simp [maxCutMINLP_center]
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  have hp := maxCut_isPermSymmetry_aut G φ
  rw [MINLP.isPermSymmetry_iff, MINLP.isGeneralSymmetry_iff] at hp
  exact ⟨fun z ↦ by rw [hact z]; exact hp.1 z, fun z ↦ by rw [hact z]; exact hp.2 z⟩

/-- For every feasible cut `z` of `maxCutMINLP G`, either `z` itself or its simultaneous vertex
reflection `maxCutVertexRefl G` is feasible with identical objective value and satisfies
`∑ v, x_v ≥ n / 2`. -/
theorem maxCut_exists_refl_sum_ge {z : Fin (n + Fintype.card G.edgeSet) → ℝ}
    (hz : (maxCutMINLP G).IsFeasible z) :
    ((n : ℝ) / 2 ≤ ∑ v : Fin n, z (maxCutVertexIdx G v)) ∨
      (let z' := reflAction (maxCutMINLP G).center (maxCutVertexRefl G) z
       (maxCutMINLP G).IsFeasible z' ∧
         (maxCutMINLP G).obj z' = (maxCutMINLP G).obj z ∧
         (n : ℝ) / 2 ≤ ∑ v : Fin n, z' (maxCutVertexIdx G v)) := by
  have hhalf : (∑ _v : Fin n, (1 / 2 : ℝ)) = (n : ℝ) / 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rcases exists_fullRefl_sum_ge (fun _ : Fin n ↦ (1 / 2 : ℝ))
      (fun v ↦ z (maxCutVertexIdx G v)) with h1 | h2
  · exact Or.inl (hhalf ▸ h1)
  · right
    have hsym := (MINLP.isGeneralSymmetry_iff _ _).mp
      ((MINLP.isReflectionSymmetry_iff _ _).mp (maxCut_isReflectionSymmetry_vertexRefl G))
    refine ⟨(hsym.1 z).mpr hz, hsym.2 z, ?_⟩
    rw [← hhalf]
    have heq : (∑ v : Fin n, reflAction (maxCutMINLP G).center (maxCutVertexRefl G) z
        (maxCutVertexIdx G v)) =
        ∑ v : Fin n, reflAction (fun _ : Fin n ↦ (1 / 2 : ℝ)) (fullReflection n)
          (fun u ↦ z (maxCutVertexIdx G u)) v :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [(maxCut_reflAction_vertexRefl G z).1 v, reflAction_fullReflection_apply]; ring
    rw [heq]; exact h2

end MaxCut

section StableSet

variable {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]

/-- Classical binary integer programming formulation of the maximum-weight stable set problem on an
undirected graph `H : SimpleGraph (Fin n)` with node weights `w : Fin n → ℝ`: maximize
`∑_v w_v x_v` (modeled as minimizing `∑_v (-w_v) x_v`) subject to `x_u + x_v - 1 ≤ 0` for all
edges `{u, v} ∈ H.edgeSet` and `x ∈ {0, 1}^n`. -/
def stableSetMINLP (w : Fin n → ℝ) : MINLP n (n * n) where
  c v := -w v
  g k x :=
    let p := finProdFinEquiv.symm k
    if H.Adj p.1 p.2 then x p.1 + x p.2 - 1 else 0
  lower := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ)
  intVars := Set.univ

/-- Every binary node variable in `stableSetMINLP H w` has reflection center `1 / 2`. -/
@[simp, grind =] theorem stableSetMINLP_center (w : Fin n → ℝ) (v : Fin n) :
    (stableSetMINLP H w).center v = 1 / 2 := by
  have h := (stableSetMINLP H w).center_coe_coe (i := v) (a := 0) (b := 1) rfl rfl
  linarith

/-- Linear objective of `stableSetMINLP H w` equals `-∑_v w_v x_v`. -/
@[simp, grind =] theorem stableSetMINLP_obj (w : Fin n → ℝ) (x : Fin n → ℝ) :
    (stableSetMINLP H w).obj x = -∑ v : Fin n, w v * x v := by
  simp [MINLP.obj_def, stableSetMINLP, Finset.sum_neg_distrib]

/-- Explicit feasibility characterization of `stableSetMINLP H w`. -/
theorem stableSetMINLP_isFeasible_iff (w : Fin n → ℝ) (x : Fin n → ℝ) :
    (stableSetMINLP H w).IsFeasible x ↔
      (∀ u v : Fin n, s(u, v) ∈ H.edgeSet → x u + x v ≤ 1) ∧
      (∀ v : Fin n, 0 ≤ x v ∧ x v ≤ 1) ∧
      (∀ v : Fin n, ∃ m : ℤ, x v = m) := by
  rw [MINLP.isFeasible_iff]
  constructor
  · rintro ⟨hg, hb, hi⟩
    refine ⟨fun u v he ↦ ?_, fun v ↦ ⟨WithBot.coe_le_coe.mp (hb v).1,
      WithTop.coe_le_coe.mp (hb v).2⟩, fun v ↦ hi v (Set.mem_univ v)⟩
    have hadj : H.Adj u v := by rwa [SimpleGraph.mem_edgeSet] at he
    have hk := hg (finProdFinEquiv (u, v))
    simp only [stableSetMINLP, finProdFinEquiv.symm_apply_apply, hadj, ↓reduceIte] at hk
    linarith
  · rintro ⟨hedge, hb, hi⟩
    refine ⟨fun k ↦ ?_, fun v ↦ ⟨WithBot.coe_le_coe.mpr (hb v).1,
      WithTop.coe_le_coe.mpr (hb v).2⟩, fun v _ ↦ hi v⟩
    simp only [stableSetMINLP]
    split_ifs with hadj
    · let p := finProdFinEquiv.symm k
      have he : s(p.1, p.2) ∈ H.edgeSet := by rwa [SimpleGraph.mem_edgeSet]
      linarith [hedge p.1 p.2 he]
    · exact le_rfl

/-- Support of any feasible binary vector `x` for `stableSetMINLP H w` is a stable set in `H`
(`s(u, v) ∉ H.edgeSet` whenever `x u = 1` and `x v = 1`). -/
theorem stableSetMINLP_support_isStableSet {w : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : (stableSetMINLP H w).IsFeasible x) {u v : Fin n}
    (hu : x u = 1) (hv : x v = 1) : s(u, v) ∉ H.edgeSet := by
  intro he
  have hle := ((stableSetMINLP_isFeasible_iff H w x).mp hx).1 u v he
  linarith

/-- Indicator vector of any stable set `S ⊆ Fin n` (`∀ u ∈ S, ∀ v ∈ S, s(u, v) ∉ H.edgeSet`) is
feasible for `stableSetMINLP H w`. -/
theorem stableSetMINLP_indicator_isFeasible (w : Fin n → ℝ) (S : Finset (Fin n))
    (hS : ∀ u ∈ S, ∀ v ∈ S, s(u, v) ∉ H.edgeSet) :
    (stableSetMINLP H w).IsFeasible (fun v ↦ if v ∈ S then 1 else 0) := by
  rw [stableSetMINLP_isFeasible_iff]
  refine ⟨fun u v he ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd he (hS u hu v hv)
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  · by_cases hv : v ∈ S <;> simp [hv]
  · by_cases hv : v ∈ S
    · exact ⟨1, by simp [hv]⟩
    · exact ⟨0, by simp [hv]⟩

private lemma stableSet_aut_fwd {w : Fin n → ℝ} (ψ : H ≃g H) {x : Fin n → ℝ}
    (hx : (stableSetMINLP H w).IsFeasible x) :
    (stableSetMINLP H w).IsFeasible (permAction ψ.toEquiv x) := by
  rw [stableSetMINLP_isFeasible_iff] at hx ⊢
  obtain ⟨hedge, hb, hi⟩ := hx
  refine ⟨fun u v he ↦ ?_, fun v ↦ hb _, fun v ↦ hi _⟩
  rw [SimpleGraph.mem_edgeSet] at he
  have he' : s(ψ.symm u, ψ.symm v) ∈ H.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]; exact ψ.symm.map_rel_iff.mpr he
  rw [permAction_apply, permAction_apply]
  exact hedge (ψ.symm u) (ψ.symm v) he'

/-- Every graph automorphism `φ : H ≃g H` that preserves node weights (`∀ v, w (φ v) = w v`) is a
permutation symmetry of `stableSetMINLP H w`. -/
theorem stableSet_isPermSymmetry_aut {w : Fin n → ℝ} (φ : H ≃g H)
    (hw : ∀ v : Fin n, w (φ v) = w v) :
    (stableSetMINLP H w).IsPermSymmetry φ.toEquiv := by
  have hinv : (φ.toEquiv)⁻¹ = φ.symm.toEquiv := rfl
  refine isPermSymmetry_of_forward (fun _ ↦ stableSet_aut_fwd H φ)
    (hinv ▸ fun _ ↦ stableSet_aut_fwd H φ.symm) fun x ↦ ?_
  rw [stableSetMINLP_obj, stableSetMINLP_obj]; congr 1
  rw [← Equiv.sum_comp φ.toEquiv (fun v ↦ w v * permAction φ.toEquiv x v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [permAction_apply]
  change w (φ v) * x (φ.symm (φ v)) = w v * x v
  rw [hw v, φ.symm_apply_apply]

/-- Every weight-preserving graph automorphism `φ : H ≃g H` (`∀ v, w (φ v) = w v`) also induces a
reflection symmetry of `stableSetMINLP H w` via `signedPermOfPerm`. -/
theorem stableSet_isReflectionSymmetry_aut {w : Fin n → ℝ} (φ : H ≃g H)
    (hw : ∀ v : Fin n, w (φ v) = w v) :
    (stableSetMINLP H w).IsReflectionSymmetry (signedPermOfPerm φ.toEquiv) := by
  have hact : ∀ x, reflAction (stableSetMINLP H w).center (signedPermOfPerm φ.toEquiv) x =
      permAction φ.toEquiv x := fun x ↦ by
    ext v
    rw [reflAction_apply, permAction_apply, ← map_inv]
    simp [stableSetMINLP_center]
  rw [MINLP.isReflectionSymmetry_iff, MINLP.isGeneralSymmetry_iff]
  have hp := (MINLP.isGeneralSymmetry_iff _ _).mp
    ((MINLP.isPermSymmetry_iff _ _).mp (stableSet_isPermSymmetry_aut H φ hw))
  exact ⟨fun x ↦ by rw [hact x]; exact hp.1 x, fun x ↦ by rw [hact x]; exact hp.2 x⟩

end StableSet

end Papers.arxiv_2405_08379
