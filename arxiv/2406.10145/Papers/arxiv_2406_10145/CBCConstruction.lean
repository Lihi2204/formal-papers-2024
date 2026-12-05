module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10145.PlanEquivalence
public import Papers.arxiv_2406_10145.PrefixProjections
public import Papers.arxiv_2406_10145.Rank1Lattices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Component-by-Component Rank-1 Lattice Search Algorithms and 3D Chebyshev Benchmarks

Terminating component-by-component (CBC) search procedures for admissible rank-1 lattice
generators across reconstruction plans `0, A, B, C`, together with end-to-end multivariate
Chebyshev cubature and coefficient reconstruction instantiations under standard Lean axioms.

We formalize explicit integer extension and modulus termination thresholds, the dimensionwise
generator construction, the modulus-free integer admissibility check and admissible vector search,
dictionary-based modulus verification and two-step search, and end-to-end exact integration and
reconstruction theorems instantiated on three-dimensional hyperbolic cross, isotropic simplex, and
anisotropic simplex lower sets.

## Main declarations

- `Papers.arxiv_2406_10145.modulusTerminationBound`,
  `Papers.arxiv_2406_10145.isAdmissible_of_ge_modulusTerminationBound`,
  `Papers.arxiv_2406_10145.intGeneratorStepBound`,
  `Papers.arxiv_2406_10145.exists_step_dimensionwise`: explicit modulus and coordinate-extension
  termination bounds guaranteeing finite search termination for all four plans.
- `Papers.arxiv_2406_10145.dimensionwiseStep`,
  `Papers.arxiv_2406_10145.dimensionwiseGeneratorConstruction`,
  `Papers.arxiv_2406_10145.dimensionwiseGeneratorConstruction_spec`: dimensionwise search for
  admissible `(n, z)` and precomputed sign-flip dictionaries, with soundness and lower-bound
  preservation.
- `Papers.arxiv_2406_10145.violatesIntPlanCondition`,
  `Papers.arxiv_2406_10145.checkIntAdmissibility`,
  `Papers.arxiv_2406_10145.checkIntAdmissibility_fst_eq_true_iff`,
  `Papers.arxiv_2406_10145.checkIntAdmissibility_snd_agrees`,
  `Papers.arxiv_2406_10145.admissibleVectorSearch`,
  `Papers.arxiv_2406_10145.admissibleVectorSearch_spec`: modulus-free integer collision checks
  and admissible generating-vector construction.
- `Papers.arxiv_2406_10145.checkModulus`,
  `Papers.arxiv_2406_10145.checkModulus_eq_true_iff`,
  `Papers.arxiv_2406_10145.modulusSearch`,
  `Papers.arxiv_2406_10145.modulusSearch_spec`,
  `Papers.arxiv_2406_10145.modulusSearch_eq_nStarZ`,
  `Papers.arxiv_2406_10145.twoStepSearch`,
  `Papers.arxiv_2406_10145.twoStepSearch_spec`: dictionary-based modulus checking, minimal
  modulus search, and combined two-step search with explicit upper bound.
- `Papers.arxiv_2406_10145.twoStepSearch_planA_exact_and_reconstruct`,
  `Papers.arxiv_2406_10145.twoStepSearch_planB_reconstruct`,
  `Papers.arxiv_2406_10145.twoStepSearch_planC_reconstruct`,
  `Papers.arxiv_2406_10145.dimensionwiseGeneratorConstruction_planA_exact_and_reconstruct`,
  `Papers.arxiv_2406_10145.dimensionwiseGeneratorConstruction_planB_reconstruct`,
  `Papers.arxiv_2406_10145.dimensionwiseGeneratorConstruction_planC_reconstruct`,
  `Papers.arxiv_2406_10145.cbcHyperbolicCross3D_exact_and_reconstruct`,
  `Papers.arxiv_2406_10145.cbcIsoSimplex3D_exact_and_reconstruct`,
  `Papers.arxiv_2406_10145.cbcAnisoSimplex3D_exact_and_reconstruct`: end-to-end exact Chebyshev
  integration and Plan A/B/C coefficient reconstruction theorems and 3D benchmarks on
  `\mathcal{H}_{3,4}`, `\mathcal{S}_{\mathbf{1},2}`, and `\mathcal{S}_{(0.9,0.8,0.7),2}`.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 5.2 (Algorithm 1 `\label{alg:dimensionwise_generator_construction}`, lines 1533–1571
    and 1657–1662): dimensionwise generator construction and termination.
  - Section 5.3 (`\label{sec:efficient_search}`, Algorithm 3 `\label{alg:vector_search}`,
    Algorithm 4 `\label{alg:modulus_search}`, Algorithm 5 `\label{alg:check_modulus}`, lines
    1663–1773): modulus-free vector search, explicit modulus termination bound
    `2 \max_{h \in \mathcal{M}(\Lambda)} |h \cdot z| + 1`, modulus verification, and two-step
    search.
  - Section 6.1 (lines 1781–1791): three-dimensional hyperbolic cross, isotropic simplex, and
    anisotropic simplex (`w_i = 0.9 - 0.1(i - 1)`, `u = 2`) benchmark domains.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Explicit Modulus and Integer Coordinate-Extension Termination Bounds -/

/-- Explicit modulus threshold `2 \max_{h \in \mathcal{M}(\Lambda)} |h \cdot z| + 1` beyond which
every modulus-free integer-admissible generator `z` is automatically modularly admissible. -/
def modulusTerminationBound {d : ℕ} (Λ : Finset (Fin d → ℕ)) (z : Fin d → ℤ) : ℕ :=
  2 * (mirroredFinset Λ).sup (fun h ↦ (dotProduct h z).natAbs) + 1

/-- Definitional unfolding of `modulusTerminationBound`. -/
theorem modulusTerminationBound_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) (z : Fin d → ℤ) :
    modulusTerminationBound Λ z =
      2 * (mirroredFinset Λ).sup (fun h ↦ (dotProduct h z).natAbs) + 1 := rfl

/-- `modulusTerminationBound Λ z` is always strictly positive
(`0 < modulusTerminationBound Λ z`). -/
theorem modulusTerminationBound_pos {d : ℕ} (Λ : Finset (Fin d → ℕ)) (z : Fin d → ℤ) :
    0 < modulusTerminationBound Λ z :=
  Nat.succ_pos _

private theorem dotProduct_eq_of_modEq_of_ge_modulusTerminationBound {d : ℕ}
    {Λ : Finset (Fin d → ℕ)} {z u v : Fin d → ℤ} {n : ℕ}
    (hu : u ∈ mirroredFinset Λ) (hv : v ∈ mirroredFinset Λ)
    (hn : modulusTerminationBound Λ z ≤ n)
    (hmod : dotProduct u z ≡ dotProduct v z [ZMOD (n : ℤ)]) :
    dotProduct u z = dotProduct v z := by
  let M := (mirroredFinset Λ).sup (fun h ↦ (dotProduct h z).natAbs)
  have hu_le : (dotProduct u z).natAbs ≤ M :=
    Finset.le_sup (f := fun h ↦ (dotProduct h z).natAbs) hu
  have hv_le : (dotProduct v z).natAbs ≤ M :=
    Finset.le_sup (f := fun h ↦ (dotProduct h z).natAbs) hv
  have hdiff_lt : (dotProduct v z - dotProduct u z).natAbs < n := by
    have htri := Int.natAbs_sub_le (dotProduct v z) (dotProduct u z)
    rw [modulusTerminationBound_def] at hn
    change 2 * M + 1 ≤ n at hn
    omega
  have hdvd : n ∣ (dotProduct v z - dotProduct u z).natAbs :=
    Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod)
  have hzero : (dotProduct v z - dotProduct u z).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd hdiff_lt
  exact (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)).symm

private theorem dotProduct_eq_zero_of_modEq_zero_of_ge_modulusTerminationBound {d : ℕ}
    {Λ : Finset (Fin d → ℕ)} {z u : Fin d → ℤ} {n : ℕ}
    (hu : u ∈ mirroredFinset Λ) (hn : modulusTerminationBound Λ z ≤ n)
    (hmod : dotProduct u z ≡ 0 [ZMOD (n : ℤ)]) :
    dotProduct u z = 0 := by
  let M := (mirroredFinset Λ).sup (fun h ↦ (dotProduct h z).natAbs)
  have hu_le : (dotProduct u z).natAbs ≤ M :=
    Finset.le_sup (f := fun h ↦ (dotProduct h z).natAbs) hu
  have hlt : (dotProduct u z).natAbs < n := by
    rw [modulusTerminationBound_def] at hn
    change 2 * M + 1 ≤ n at hn
    omega
  have hdvd : n ∣ (dotProduct u z).natAbs :=
    Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp hmod)
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

/-- Modulus termination theorem: if `z` is integer-admissible for `plan` on `Λ`, then every modulus
`n ≥ modulusTerminationBound Λ z` makes `(n, z)` admissible for `plan` on `Λ`. -/
theorem isAdmissible_of_ge_modulusTerminationBound {d : ℕ} {plan : Plan}
    {Λ : Finset (Fin d → ℕ)} {z : Fin d → ℤ} {n : ℕ}
    (hz : IsIntAdmissible plan (Λ : Set (Fin d → ℕ)) z)
    (hn : modulusTerminationBound Λ z ≤ n) :
    IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z := by
  have hpos : 0 < n := lt_of_lt_of_le (modulusTerminationBound_pos Λ z) hn
  cases plan with
  | plan0 =>
      refine isAdmissible_plan0_iff.mpr ⟨hpos, fun h hh hne hmod ↦ ?_⟩
      have hh' : h ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      exact (isIntAdmissible_plan0_iff.mp hz) h hh hne
        (dotProduct_eq_zero_of_modEq_zero_of_ge_modulusTerminationBound hh' hn hmod)
  | planA =>
      refine isAdmissible_planA_iff.mpr ⟨hpos, fun h hh h' hh' hne hmod ↦ ?_⟩
      have hh_fin : h ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      have hh'_fin : h' ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      exact (isIntAdmissible_planA_iff.mp hz) h hh h' hh' hne
        (dotProduct_eq_of_modEq_of_ge_modulusTerminationBound hh_fin hh'_fin hn hmod)
  | planB =>
      refine isAdmissible_planB_iff.mpr ⟨hpos, fun h hh h' hh' σ hσ hne hmod ↦ ?_⟩
      have hu : applySign σ h ∈ mirroredFinset Λ :=
        applySign_mem_mirroredFinset (Finset.mem_coe.mp hh) hσ
      have hv : natToIntMulti h' ∈ mirroredFinset Λ :=
        natToIntMulti_mem_mirroredFinset (Finset.mem_coe.mp hh')
      exact (isIntAdmissible_planB_iff.mp hz) h hh h' hh' σ hσ hne
        (dotProduct_eq_of_modEq_of_ge_modulusTerminationBound hu hv hn hmod)
  | planC =>
      refine isAdmissible_planC_iff.mpr ⟨hpos, fun h hh h' hh' σ hσ hne hmod ↦ ?_⟩
      have hu : applySign σ h ∈ mirroredFinset Λ :=
        applySign_mem_mirroredFinset (Finset.mem_coe.mp hh) hσ
      have hv : natToIntMulti h' ∈ mirroredFinset Λ :=
        natToIntMulti_mem_mirroredFinset (Finset.mem_coe.mp hh')
      exact (isIntAdmissible_planC_iff.mp hz) h hh h' hh' σ hσ hne
        (dotProduct_eq_of_modEq_of_ge_modulusTerminationBound hu hv hn hmod)

private theorem prefixMulti_mem_mirroredFinset_prefixFinset {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {u : Fin (j + 1) → ℤ} (hu : u ∈ mirroredFinset Λ) :
    prefixMulti j (Nat.le_succ j) u ∈ mirroredFinset (prefixFinset j (Nat.le_succ j) Λ) := by
  rw [mem_mirroredFinset, mem_prefixFinset]
  refine ⟨intAbsMulti u, mem_mirroredFinset.mp hu, ?_⟩
  ext i
  simp [prefixMulti_apply, intAbsMulti_apply]

private theorem prefixMulti_mem_signFlips {j : ℕ} {h : Fin (j + 1) → ℕ} {σ : Fin (j + 1) → ℤ}
    (hσ : σ ∈ signFlips h) :
    prefixMulti j (Nat.le_succ j) σ ∈ signFlips (prefixMulti j (Nat.le_succ j) h) := by
  rcases mem_signFlips.mp hσ with ⟨hpm, hzero⟩
  exact mem_signFlips.mpr ⟨fun i ↦ hpm (Fin.castLE (Nat.le_succ j) i),
    fun i hi ↦ hzero (Fin.castLE (Nat.le_succ j) i) hi⟩

private theorem prefixMulti_applySign {j : ℕ} (σ : Fin (j + 1) → ℤ) (h : Fin (j + 1) → ℕ) :
    prefixMulti j (Nat.le_succ j) (applySign σ h) =
      applySign (prefixMulti j (Nat.le_succ j) σ) (prefixMulti j (Nat.le_succ j) h) := by
  ext i
  simp [prefixMulti_apply, applySign_apply]

private theorem prefixMulti_natToIntMulti {j : ℕ} (h : Fin (j + 1) → ℕ) :
    prefixMulti j (Nat.le_succ j) (natToIntMulti h) =
      natToIntMulti (prefixMulti j (Nat.le_succ j) h) := by
  ext i
  simp [prefixMulti_apply, natToIntMulti_apply]

private theorem dotProduct_snoc {j : ℕ} (u v : Fin j → ℤ) (a b : ℤ) :
    dotProduct (Fin.snoc u a) (Fin.snoc v b) = dotProduct u v + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

private theorem dotProduct_snoc_eq_imp_last_and_prefix {j : ℕ} {Λ : Finset (Fin (j + 1) → ℕ)}
    {z : Fin j → ℤ} {ζ : ℕ} {u v : Fin (j + 1) → ℤ}
    (hu : u ∈ mirroredFinset Λ) (hv : v ∈ mirroredFinset Λ)
    (hζ : 2 * (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
      (fun x ↦ (dotProduct x z).natAbs) < ζ)
    (heq : dotProduct u (Fin.snoc z (ζ : ℤ)) = dotProduct v (Fin.snoc z (ζ : ℤ))) :
    u (Fin.last j) = v (Fin.last j) ∧
      dotProduct (prefixMulti j (Nat.le_succ j) u) z =
        dotProduct (prefixMulti j (Nat.le_succ j) v) z := by
  let M := (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
    (fun x ↦ (dotProduct x z).natAbs)
  have hu_le : (dotProduct (prefixMulti j (Nat.le_succ j) u) z).natAbs ≤ M :=
    Finset.le_sup (f := fun x ↦ (dotProduct x z).natAbs)
      (prefixMulti_mem_mirroredFinset_prefixFinset hu)
  have hv_le : (dotProduct (prefixMulti j (Nat.le_succ j) v) z).natAbs ≤ M :=
    Finset.le_sup (f := fun x ↦ (dotProduct x z).natAbs)
      (prefixMulti_mem_mirroredFinset_prefixFinset hv)
  rw [← snoc_prefixMulti_last u, ← snoc_prefixMulti_last v, dotProduct_snoc, dotProduct_snoc] at heq
  have hmul : (u (Fin.last j) - v (Fin.last j)) * (ζ : ℤ) =
      dotProduct (prefixMulti j (Nat.le_succ j) v) z -
        dotProduct (prefixMulti j (Nat.le_succ j) u) z := by
    linarith
  have hnat : (u (Fin.last j) - v (Fin.last j)).natAbs * ζ =
      (dotProduct (prefixMulti j (Nat.le_succ j) v) z -
        dotProduct (prefixMulti j (Nat.le_succ j) u) z).natAbs := by
    have h := congr_arg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h
  have htri := Int.natAbs_sub_le (dotProduct (prefixMulti j (Nat.le_succ j) v) z)
    (dotProduct (prefixMulti j (Nat.le_succ j) u) z)
  have hlast : u (Fin.last j) = v (Fin.last j) := by
    by_contra hne
    have hpos : 1 ≤ (u (Fin.last j) - v (Fin.last j)).natAbs :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hge : ζ ≤ (u (Fin.last j) - v (Fin.last j)).natAbs * ζ :=
      Nat.le_mul_of_pos_left ζ hpos
    change 2 * M < ζ at hζ
    omega
  refine ⟨hlast, ?_⟩
  rw [hlast] at heq
  linarith

private theorem dotProduct_snoc_eq_zero_imp_last_and_prefix {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {z : Fin j → ℤ} {ζ : ℕ} {u : Fin (j + 1) → ℤ}
    (hu : u ∈ mirroredFinset Λ)
    (hζ : 2 * (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
      (fun x ↦ (dotProduct x z).natAbs) < ζ)
    (heq : dotProduct u (Fin.snoc z (ζ : ℤ)) = 0) :
    u (Fin.last j) = 0 ∧ dotProduct (prefixMulti j (Nat.le_succ j) u) z = 0 := by
  let M := (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
    (fun x ↦ (dotProduct x z).natAbs)
  have hu_le : (dotProduct (prefixMulti j (Nat.le_succ j) u) z).natAbs ≤ M :=
    Finset.le_sup (f := fun x ↦ (dotProduct x z).natAbs)
      (prefixMulti_mem_mirroredFinset_prefixFinset hu)
  rw [← snoc_prefixMulti_last u, dotProduct_snoc] at heq
  have hmul : u (Fin.last j) * (ζ : ℤ) = -dotProduct (prefixMulti j (Nat.le_succ j) u) z := by
    linarith
  have hnat : (u (Fin.last j)).natAbs * ζ =
      (dotProduct (prefixMulti j (Nat.le_succ j) u) z).natAbs := by
    have h := congr_arg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h
  have hlast : u (Fin.last j) = 0 := by
    by_contra hne
    have hpos : 1 ≤ (u (Fin.last j)).natAbs := Int.natAbs_pos.mpr hne
    have hge : ζ ≤ (u (Fin.last j)).natAbs * ζ := Nat.le_mul_of_pos_left ζ hpos
    change 2 * M < ζ at hζ
    omega
  refine ⟨hlast, ?_⟩
  rw [hlast, zero_mul, add_zero] at heq
  exact heq

/-- Explicit integer coordinate-extension bound: if `z : Fin j → ℤ` is integer-admissible for `plan`
on the prefix projection `prefixFinset j (Nat.le_succ j) Λ`, then appending any `ζ : ℕ` strictly
greater than `2 \max_{x \in \mathcal{M}(\Lambda_{[j]})} |x \cdot z|` yields an integer-admissible
vector `Fin.snoc z (ζ : ℤ)` on `Λ`. -/
theorem intGeneratorStepBound {j : ℕ} {plan : Plan} {Λ : Finset (Fin (j + 1) → ℕ)}
    {z : Fin j → ℤ} {ζ : ℕ}
    (hz : IsIntAdmissible plan (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) z)
    (hζ : 2 * (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
      (fun x ↦ (dotProduct x z).natAbs) < ζ) :
    IsIntAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) (Fin.snoc z (ζ : ℤ)) := by
  cases plan with
  | plan0 =>
      refine isIntAdmissible_plan0_iff.mpr fun u hu hne heq ↦ ?_
      have hu_fin : u ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      obtain ⟨hlast, hpref⟩ := dotProduct_snoc_eq_zero_imp_last_and_prefix hu_fin hζ heq
      have hne_pref : prefixMulti j (Nat.le_succ j) u ≠ 0 := fun h0 ↦ hne <| by
        rw [← snoc_prefixMulti_last u, h0, hlast]
        ext i
        exact Fin.lastCases (by simp) (fun m ↦ by simp) i
      have hmem : prefixMulti j (Nat.le_succ j) u ∈
          mirroredSet (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) := by
        rw [← coe_mirroredFinset, Finset.mem_coe]
        exact prefixMulti_mem_mirroredFinset_prefixFinset hu_fin
      exact (isIntAdmissible_plan0_iff.mp hz) _ hmem hne_pref hpref
  | planA =>
      refine isIntAdmissible_planA_iff.mpr fun u hu v hv hne heq ↦ ?_
      have hu_fin : u ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      have hv_fin : v ∈ mirroredFinset Λ := by rwa [← Finset.mem_coe, coe_mirroredFinset]
      obtain ⟨hlast, hpref⟩ := dotProduct_snoc_eq_imp_last_and_prefix hu_fin hv_fin hζ heq
      have hne_pref : prefixMulti j (Nat.le_succ j) u ≠ prefixMulti j (Nat.le_succ j) v :=
        fun h0 ↦ hne <| by rw [← snoc_prefixMulti_last u, ← snoc_prefixMulti_last v, h0, hlast]
      have hu_mem : prefixMulti j (Nat.le_succ j) u ∈
          mirroredSet (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) := by
        rw [← coe_mirroredFinset, Finset.mem_coe]
        exact prefixMulti_mem_mirroredFinset_prefixFinset hu_fin
      have hv_mem : prefixMulti j (Nat.le_succ j) v ∈
          mirroredSet (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) := by
        rw [← coe_mirroredFinset, Finset.mem_coe]
        exact prefixMulti_mem_mirroredFinset_prefixFinset hv_fin
      exact (isIntAdmissible_planA_iff.mp hz) _ hu_mem _ hv_mem hne_pref hpref
  | planB =>
      refine isIntAdmissible_planB_iff.mpr fun h hh h' hh' σ hσ hne heq ↦ ?_
      have hu_fin : applySign σ h ∈ mirroredFinset Λ :=
        applySign_mem_mirroredFinset (Finset.mem_coe.mp hh) hσ
      have hv_fin : natToIntMulti h' ∈ mirroredFinset Λ :=
        natToIntMulti_mem_mirroredFinset (Finset.mem_coe.mp hh')
      obtain ⟨hlast, hpref⟩ := dotProduct_snoc_eq_imp_last_and_prefix hu_fin hv_fin hζ heq
      rw [prefixMulti_applySign, prefixMulti_natToIntMulti] at hpref
      have hne_pref :
          applySign (prefixMulti j (Nat.le_succ j) σ) (prefixMulti j (Nat.le_succ j) h) ≠
            natToIntMulti (prefixMulti j (Nat.le_succ j) h') := fun h0 ↦ hne <| by
        rw [← snoc_prefixMulti_last (applySign σ h), ← snoc_prefixMulti_last (natToIntMulti h'),
          prefixMulti_applySign, prefixMulti_natToIntMulti, h0, hlast]
      exact (isIntAdmissible_planB_iff.mp hz)
        (prefixMulti j (Nat.le_succ j) h)
        (Finset.mem_coe.mpr (mem_prefixFinset.mpr ⟨h, Finset.mem_coe.mp hh, rfl⟩))
        (prefixMulti j (Nat.le_succ j) h')
        (Finset.mem_coe.mpr (mem_prefixFinset.mpr ⟨h', Finset.mem_coe.mp hh', rfl⟩))
        (prefixMulti j (Nat.le_succ j) σ) (prefixMulti_mem_signFlips hσ) hne_pref hpref
  | planC =>
      refine isIntAdmissible_planC_iff.mpr fun h hh h' hh' σ hσ hne heq ↦ ?_
      have hu_fin : applySign σ h ∈ mirroredFinset Λ :=
        applySign_mem_mirroredFinset (Finset.mem_coe.mp hh) hσ
      have hv_fin : natToIntMulti h' ∈ mirroredFinset Λ :=
        natToIntMulti_mem_mirroredFinset (Finset.mem_coe.mp hh')
      obtain ⟨hlast, hpref⟩ := dotProduct_snoc_eq_imp_last_and_prefix hu_fin hv_fin hζ heq
      rw [prefixMulti_applySign, prefixMulti_natToIntMulti] at hpref
      have hlast_nat : h (Fin.last j) = h' (Fin.last j) := by
        simp only [applySign_apply, natToIntMulti_apply] at hlast
        rcases (mem_signFlips.mp hσ).1 (Fin.last j) with hs | hs <;> rw [hs] at hlast <;> omega
      have hne_pref : prefixMulti j (Nat.le_succ j) h ≠ prefixMulti j (Nat.le_succ j) h' :=
        fun h0 ↦ hne <| by rw [← snoc_prefixMulti_last h, ← snoc_prefixMulti_last h', h0, hlast_nat]
      exact (isIntAdmissible_planC_iff.mp hz)
        (prefixMulti j (Nat.le_succ j) h)
        (Finset.mem_coe.mpr (mem_prefixFinset.mpr ⟨h, Finset.mem_coe.mp hh, rfl⟩))
        (prefixMulti j (Nat.le_succ j) h')
        (Finset.mem_coe.mpr (mem_prefixFinset.mpr ⟨h', Finset.mem_coe.mp hh', rfl⟩))
        (prefixMulti j (Nat.le_succ j) σ) (prefixMulti_mem_signFlips hσ) hne_pref hpref

/-- In dimension `0`, every generating vector is vacuously integer-admissible for every plan. -/
theorem isIntAdmissible_finZero (plan : Plan) (Λ : Set (Fin 0 → ℕ)) (z : Fin 0 → ℤ) :
    IsIntAdmissible plan Λ z := by
  cases plan with
  | plan0 => exact isIntAdmissible_plan0_iff.mpr fun h _ hne ↦ (hne (Subsingleton.elim h 0)).elim
  | planA =>
      exact isIntAdmissible_planA_iff.mpr fun h _ h' _ hne ↦ (hne (Subsingleton.elim h h')).elim
  | planB =>
      exact isIntAdmissible_planB_iff.mpr fun h _ h' _ σ _ hne ↦
        (hne (Subsingleton.elim _ _)).elim
  | planC =>
      exact isIntAdmissible_planC_iff.mpr fun h _ h' _ _ _ hne ↦
        (hne (Subsingleton.elim h h')).elim

/-- In dimension `0`, every positive modulus `0 < n` is admissible for every plan. -/
theorem isAdmissible_finZero (plan : Plan) (Λ : Set (Fin 0 → ℕ)) {n : ℕ} (hn : 0 < n)
    (z : Fin 0 → ℤ) :
    IsAdmissible plan Λ n z := by
  cases plan with
  | plan0 => exact isAdmissible_plan0_iff.mpr ⟨hn, fun h _ hne ↦ (hne (Subsingleton.elim h 0)).elim⟩
  | planA =>
      exact isAdmissible_planA_iff.mpr ⟨hn, fun h _ h' _ hne ↦ (hne (Subsingleton.elim h h')).elim⟩
  | planB =>
      exact isAdmissible_planB_iff.mpr ⟨hn, fun h _ h' _ σ _ hne ↦
        (hne (Subsingleton.elim _ _)).elim⟩
  | planC =>
      exact isAdmissible_planC_iff.mpr ⟨hn, fun h _ h' _ _ _ hne ↦
        (hne (Subsingleton.elim h h')).elim⟩

/-! ### 2. Dimensionwise Generator Construction -/

/-- Stepwise existence for dimensionwise generator construction: given a prefix generator `z` that
is integer-admissible on `prefixFinset j (Nat.le_succ j) Λ` and a current modulus floor `nCur`,
there exist `n ≥ max 1 nCur` and `ζ < n` such that `(n, Fin.snoc z ζ)` is admissible for `plan`
on `Λ`. -/
theorem exists_step_dimensionwise {j : ℕ} (plan : Plan) (Λ : Finset (Fin (j + 1) → ℕ))
    (nCur : ℕ) {z : Fin j → ℤ}
    (hz : IsIntAdmissible plan (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) z) :
    ∃ n : ℕ, max 1 nCur ≤ n ∧ ∃ ζ : ℕ, ζ < n ∧
      IsAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) n (Fin.snoc z (ζ : ℤ)) := by
  let ζ : ℕ := 2 * (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
    (fun x ↦ (dotProduct x z).natAbs) + 1
  have hz' : IsIntAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) (Fin.snoc z (ζ : ℤ)) :=
    intGeneratorStepBound hz (Nat.lt_succ_self _)
  let n : ℕ := max (max (max 1 nCur) (ζ + 1)) (modulusTerminationBound Λ (Fin.snoc z (ζ : ℤ)))
  refine ⟨n, le_trans (le_max_left _ _) (le_max_left _ _), ζ,
    lt_of_lt_of_le (Nat.lt_succ_self ζ) (le_trans (le_max_right _ _) (le_max_left _ _)),
    isAdmissible_of_ge_modulusTerminationBound hz' (le_max_right _ _)⟩

/-- One coordinate step of the dimensionwise generator construction: selects the smallest modulus
`n ≥ max 1 nCur` admitting some `ζ < n` passing `admissibilityVerification`, and for that `n`
selects the smallest such `ζ` (resetting the inner scan to `ζ = 0` at each increment of `n`). -/
noncomputable def dimensionwiseStep (plan : Plan) {j : ℕ} (Λ : Finset (Fin (j + 1) → ℕ))
    (nCur : ℕ) (z : Fin j → ℤ) (D : SignFlipDict j) :
    ℕ × (Fin (j + 1) → ℤ) × SignFlipDict (j + 1) := by
  classical
  exact
    if h : ∃ n : ℕ, max 1 nCur ≤ n ∧
        ∃ ζ : ℕ, ζ < n ∧ (admissibilityVerification plan Λ D n (ζ : ℤ)).1 = true then
      let n := Nat.find h
      have hn : ∃ ζ : ℕ, ζ < n ∧ (admissibilityVerification plan Λ D n (ζ : ℤ)).1 = true :=
        (Nat.find_spec h).2
      let ζ := Nat.find hn
      (n, Fin.snoc z (ζ : ℤ), (admissibilityVerification plan Λ D n (ζ : ℤ)).2)
    else
      (max 1 nCur, Fin.snoc z 0, fun _ ↦ (0, ∅))

/-- Specification of `dimensionwiseStep`: given an agreeing prefix dictionary `D` for an
integer-admissible prefix generator `z`, the step returns `(n, z', D')` satisfying
`max 1 nCur ≤ n`, admissibility of `(n, z')` on `Λ`, dictionary agreement of `D'`, and minimality
of `n` among moduli `≥ max 1 nCur`. -/
theorem dimensionwiseStep_spec {j : ℕ} {plan : Plan} {Λ : Finset (Fin (j + 1) → ℕ)}
    {nCur : ℕ} {z : Fin j → ℤ} {D : SignFlipDict j}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D)
    (hz : IsIntAdmissible plan (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) z) :
    let res := dimensionwiseStep plan Λ nCur z D
    max 1 nCur ≤ res.1 ∧
      IsAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) res.1 res.2.1 ∧
      SignFlipDictAgrees Λ res.2.1 res.2.2 ∧
      (∀ n' < res.1, max 1 nCur ≤ n' → ∀ ζ : ℕ, ζ < n' →
        ¬ IsAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) n' (Fin.snoc z (ζ : ℤ))) := by
  classical
  have hex : ∃ n : ℕ, max 1 nCur ≤ n ∧
      ∃ ζ : ℕ, ζ < n ∧ (admissibilityVerification plan Λ D n (ζ : ℤ)).1 = true := by
    obtain ⟨n, hn_ge, ζ, hζ_lt, hadm⟩ := exists_step_dimensionwise plan Λ nCur hz
    exact ⟨n, hn_ge, ζ, hζ_lt, (admissibilityVerification_fst_eq_true_iff hD).mpr hadm⟩
  dsimp only [dimensionwiseStep]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set n := Nat.find hex
  have hn_spec : max 1 nCur ≤ n ∧
      ∃ ζ : ℕ, ζ < n ∧ (admissibilityVerification plan Λ D n (ζ : ℤ)).1 = true :=
    Nat.find_spec hex
  set ζ := Nat.find hn_spec.2
  have hζ_spec : ζ < n ∧ (admissibilityVerification plan Λ D n (ζ : ℤ)).1 = true :=
    Nat.find_spec hn_spec.2
  refine ⟨hn_spec.1, (admissibilityVerification_fst_eq_true_iff hD).mp hζ_spec.2,
    admissibilityVerification_snd_agrees hD hζ_spec.2, fun n' hn'_lt hn'_ge ζ' hζ'_lt hadm' ↦ ?_⟩
  exact Nat.find_min hex hn'_lt
    ⟨hn'_ge, ζ', hζ'_lt, (admissibilityVerification_fst_eq_true_iff hD).mpr hadm'⟩

/-- Recursive dimensionwise loop building `(n, z_{[j]}, D_j)` across prefix dimensions
`j = 0, \dots, d`. -/
noncomputable def dimensionwiseGeneratorAux {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (nMin : ℕ) : (j : ℕ) → j ≤ d → ℕ × (Fin j → ℤ) × SignFlipDict j
  | 0, _ => (max 1 nMin, ![], fun _ ↦ (0, ∅))
  | j + 1, hj =>
      let prev := dimensionwiseGeneratorAux plan Λ nMin j (Nat.le_of_succ_le hj)
      dimensionwiseStep plan (prefixFinset (j + 1) hj Λ) prev.1 prev.2.1 prev.2.2

/-- Dimensionwise generator construction iterating from dimension `0` to `d` with initial modulus
lower bound `nMin`, returning `(n, z, D)`. -/
noncomputable def dimensionwiseGeneratorConstruction {d : ℕ} (plan : Plan)
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) : ℕ × (Fin d → ℤ) × SignFlipDict d :=
  dimensionwiseGeneratorAux plan Λ nMin d le_rfl

/-- Definitional unfolding of `dimensionwiseGeneratorConstruction`. -/
theorem dimensionwiseGeneratorConstruction_def {d : ℕ} (plan : Plan)
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    dimensionwiseGeneratorConstruction plan Λ nMin =
      dimensionwiseGeneratorAux plan Λ nMin d le_rfl := rfl

private theorem dimensionwiseGeneratorAux_spec {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (nMin : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ d),
      let res := dimensionwiseGeneratorAux plan Λ nMin j hj
      max 1 nMin ≤ res.1 ∧
        IsAdmissible plan (prefixFinset j hj Λ : Set (Fin j → ℕ)) res.1 res.2.1 ∧
        SignFlipDictAgrees (prefixFinset j hj Λ) res.2.1 res.2.2
  | 0, hj => by
      refine ⟨le_rfl, isAdmissible_finZero plan _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
        ![], signFlipDictAgrees_zero_dim _ _⟩
  | j + 1, hj => by
      have ih := dimensionwiseGeneratorAux_spec plan Λ nMin j (Nat.le_of_succ_le hj)
      rcases ih with ⟨hge, hadm, hvalid⟩
      have hD' :
          SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) (prefixFinset (j + 1) hj Λ))
            (dimensionwiseGeneratorAux plan Λ nMin j (Nat.le_of_succ_le hj)).2.1
            (dimensionwiseGeneratorAux plan Λ nMin j (Nat.le_of_succ_le hj)).2.2 := by
        rwa [prefixFinset_comp]
      have hz' : IsIntAdmissible plan
          (prefixFinset j (Nat.le_succ j) (prefixFinset (j + 1) hj Λ) : Set (Fin j → ℕ))
          (dimensionwiseGeneratorAux plan Λ nMin j (Nat.le_of_succ_le hj)).2.1 := by
        rw [prefixFinset_comp]
        exact hadm.isIntAdmissible
      have hstep := dimensionwiseStep_spec (nCur :=
        (dimensionwiseGeneratorAux plan Λ nMin j (Nat.le_of_succ_le hj)).1) hD' hz'
      refine ⟨le_trans hge (le_trans (le_max_right 1 _) hstep.1), hstep.2.1, hstep.2.2.1⟩

/-- Soundness and lower-bound preservation of `dimensionwiseGeneratorConstruction`: for every
finite multi-index set `Λ : Finset (Fin d → ℕ)`, plan `plan`, and floor `nMin`, the returned triple
`(n, z, D)` satisfies `max 1 nMin ≤ n`, admissibility of `(n, z)` on `Λ`, dictionary agreement of
`D`, and `nStar plan Λ ≤ n`. -/
theorem dimensionwiseGeneratorConstruction_spec {d : ℕ} (plan : Plan)
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := dimensionwiseGeneratorConstruction plan Λ nMin
    max 1 nMin ≤ res.1 ∧
      IsAdmissible plan (Λ : Set (Fin d → ℕ)) res.1 res.2.1 ∧
      SignFlipDictAgrees Λ res.2.1 res.2.2 ∧
      nStar plan Λ ≤ res.1 := by
  have h := dimensionwiseGeneratorAux_spec plan Λ nMin d le_rfl
  rw [prefixFinset_self] at h
  exact ⟨h.1, h.2.1, h.2.2, nStar_le_of_isAdmissible h.2.1⟩

/-! ### 3. Modulus-Free Admissible Vector Search -/

/-- Modulus-free integer collision check for reconstruction plan `plan` at multi-index `h` with
dictionary entry `entry = (v_{\mathrm{id}}, V_{\mathrm{other}})` against accumulated integer sets
`(V, V^*)`. -/
def violatesIntPlanCondition (plan : Plan) {j : ℕ} (h : Fin j → ℕ)
    (entry : ℤ × Finset ℤ) (V VStar : Finset ℤ) : Bool :=
  match plan with
  | .plan0 => decide (h ≠ 0) && decide ((0 : ℤ) ∈ insert entry.1 entry.2)
  | .planC => decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ V).Nonempty)
  | .planB =>
      decide (entry.1 ∈ entry.2) || decide (entry.1 ∈ V ∪ VStar) ||
        decide ((entry.2 ∩ V).Nonempty)
  | .planA =>
      decide (entry.2.card < 2 ^ supportCard h - 1) || decide (entry.1 ∈ entry.2) ||
        decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ (V ∪ VStar)).Nonempty)

/-- Definitional unfolding of `violatesIntPlanCondition`. -/
theorem violatesIntPlanCondition_def (plan : Plan) {j : ℕ} (h : Fin j → ℕ)
    (entry : ℤ × Finset ℤ) (V VStar : Finset ℤ) :
    violatesIntPlanCondition plan h entry V VStar =
      match plan with
      | .plan0 => decide (h ≠ 0) && decide ((0 : ℤ) ∈ insert entry.1 entry.2)
      | .planC => decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ V).Nonempty)
      | .planB =>
          decide (entry.1 ∈ entry.2) || decide (entry.1 ∈ V ∪ VStar) ||
            decide ((entry.2 ∩ V).Nonempty)
      | .planA =>
          decide (entry.2.card < 2 ^ supportCard h - 1) || decide (entry.1 ∈ entry.2) ||
            decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ (V ∪ VStar)).Nonempty) := rfl

@[simp, grind =]
theorem violatesIntPlanCondition_plan0 {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset ℤ) :
    violatesIntPlanCondition .plan0 h entry V VStar =
      (decide (h ≠ 0) && decide ((0 : ℤ) ∈ insert entry.1 entry.2)) := rfl

@[simp, grind =]
theorem violatesIntPlanCondition_planC {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset ℤ) :
    violatesIntPlanCondition .planC h entry V VStar =
      (decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ V).Nonempty)) := rfl

@[simp, grind =]
theorem violatesIntPlanCondition_planB {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset ℤ) :
    violatesIntPlanCondition .planB h entry V VStar =
      (decide (entry.1 ∈ entry.2) || decide (entry.1 ∈ V ∪ VStar) ||
        decide ((entry.2 ∩ V).Nonempty)) := rfl

@[simp, grind =]
theorem violatesIntPlanCondition_planA {j : ℕ} (h : Fin j → ℕ) (entry : ℤ × Finset ℤ)
    (V VStar : Finset ℤ) :
    violatesIntPlanCondition .planA h entry V VStar =
      (decide (entry.2.card < 2 ^ supportCard h - 1) || decide (entry.1 ∈ entry.2) ||
        decide (entry.1 ∈ V ∪ VStar) || decide ((entry.2 ∩ (V ∪ VStar)).Nonempty)) := rfl

private def idIntDotFinset {m : ℕ} (S : Finset (Fin m → ℕ)) (z : Fin m → ℤ) : Finset ℤ :=
  S.image fun k ↦ dotProduct (natToIntMulti k) z

private def otherIntDotFinset {m : ℕ} (S : Finset (Fin m → ℕ)) (z : Fin m → ℤ) : Finset ℤ :=
  S.biUnion fun k ↦ (signFlipsNeId k).image fun σ ↦ dotProduct (applySign σ k) z

private theorem mem_idIntDotFinset {m : ℕ} {S : Finset (Fin m → ℕ)} {z : Fin m → ℤ} {r : ℤ} :
    r ∈ idIntDotFinset S z ↔ ∃ k ∈ S, dotProduct (natToIntMulti k) z = r := Finset.mem_image

private theorem mem_otherIntDotFinset {m : ℕ} {S : Finset (Fin m → ℕ)} {z : Fin m → ℤ} {r : ℤ} :
    r ∈ otherIntDotFinset S z ↔
      ∃ k ∈ S, ∃ σ ∈ signFlipsNeId k, dotProduct (applySign σ k) z = r := by
  simp [otherIntDotFinset]

private theorem idIntDotFinset_empty {m : ℕ} (z : Fin m → ℤ) :
    idIntDotFinset (∅ : Finset (Fin m → ℕ)) z = ∅ := by simp [idIntDotFinset]

private theorem otherIntDotFinset_empty {m : ℕ} (z : Fin m → ℤ) :
    otherIntDotFinset (∅ : Finset (Fin m → ℕ)) z = ∅ := by simp [otherIntDotFinset]

private theorem idIntDotFinset_insert {m : ℕ} (h : Fin m → ℕ) (S : Finset (Fin m → ℕ))
    (z : Fin m → ℤ) :
    idIntDotFinset (insert h S) z =
      insert (dotProduct (natToIntMulti h) z) (idIntDotFinset S z) :=
  Finset.image_insert _ _ _

private theorem otherIntDotFinset_insert {m : ℕ} (h : Fin m → ℕ) (S : Finset (Fin m → ℕ))
    (z : Fin m → ℤ) :
    otherIntDotFinset (insert h S) z = otherIntDotFinset S z ∪ (signFlipDictEntry z h).2 := by
  classical
  rw [otherIntDotFinset, Finset.biUnion_insert, Finset.union_comm, signFlipDictEntry_snd]
  rfl

private theorem isIntAdmissible_planB_of_planA {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ}
    (h : IsIntAdmissible .planA Λ z) : IsIntAdmissible .planB Λ z :=
  fun x hx y hy σ hσ hne ↦
    h (applySign σ x) (applySign_mem_mirroredSet hx hσ)
      (natToIntMulti y) (natToIntMulti_mem_mirroredSet hy) hne

private theorem isIntAdmissible_planC_of_planB {d : ℕ} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ}
    (h : IsIntAdmissible .planB Λ z) : IsIntAdmissible .planC Λ z :=
  fun x hx y hy σ hσ hne ↦
    h x hx y hy σ hσ fun heq ↦ hne ((applySign_eq_natToIntMulti_iff hσ).mp heq).1

private theorem isIntAdmissible_planC_iff_incremental {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {z : Fin d → ℤ} :
    IsIntAdmissible .planC Λ z ↔
      (∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → dotProduct (natToIntMulti h) z ≠ dotProduct (natToIntMulti h') z)
        ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → ∀ σ ∈ signFlipsNeId h,
          dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h') z := by
  rw [isIntAdmissible_planC_iff]
  refine ⟨fun hC ↦ ⟨fun h hh h' hh' hne ↦ ?_, fun h hh h' hh' hne σ hσ ↦
      hC h hh h' hh' σ (mem_signFlipsNeId.mp hσ).2 hne⟩,
    fun ⟨hoo, hrest⟩ h hh h' hh' σ hσ hne ↦ ?_⟩
  · simpa [applySign_one] using hC h hh h' hh' 1 (one_mem_signFlips h) hne
  · by_cases hσ1 : σ = 1
    · subst hσ1; simpa [applySign_one] using hoo h hh h' hh' hne
    · exact hrest h hh h' hh' hne σ (mem_signFlipsNeId.mpr ⟨hσ1, hσ⟩)

private theorem isIntAdmissible_planB_iff_planC_and_self {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {z : Fin d → ℤ} :
    IsIntAdmissible .planB Λ z ↔
      IsIntAdmissible .planC Λ z ∧
        ∀ h ∈ Λ, ∀ σ ∈ signFlipsNeId h,
          dotProduct (applySign σ h) z ≠ dotProduct (natToIntMulti h) z := by
  refine ⟨fun hB ↦ ⟨isIntAdmissible_planC_of_planB hB, fun h hh σ hσ ↦ ?_⟩,
    fun ⟨hC, hself⟩ h hh h' hh' σ hσ hne ↦ ?_⟩
  · rcases mem_signFlipsNeId.mp hσ with ⟨hσ1, hσm⟩
    exact hB h hh h hh σ hσm fun heq ↦ hσ1 ((applySign_eq_natToIntMulti_iff hσm).mp heq).2
  · by_cases hhh' : h = h'
    · subst hhh'
      exact hself h hh σ (mem_signFlipsNeId.mpr ⟨fun h1 ↦ hne (h1 ▸ applySign_one h), hσ⟩)
    · exact hC h hh h' hh' σ hσ hhh'

private theorem isIntAdmissible_planA_iff_planB_and_other {d : ℕ} {Λ : Set (Fin d → ℕ)}
    {z : Fin d → ℤ} :
    IsIntAdmissible .planA Λ z ↔
      IsIntAdmissible .planB Λ z ∧
        (∀ h ∈ Λ, ∀ σ ∈ signFlipsNeId h, ∀ σ' ∈ signFlipsNeId h, σ ≠ σ' →
          dotProduct (applySign σ h) z ≠ dotProduct (applySign σ' h) z) ∧
        (∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → ∀ σ ∈ signFlipsNeId h, ∀ σ' ∈ signFlipsNeId h',
          dotProduct (applySign σ h) z ≠ dotProduct (applySign σ' h') z) := by
  refine ⟨fun hA ↦ ⟨isIntAdmissible_planB_of_planA hA, fun h hh σ hσ σ' hσ' hne ↦ ?_,
    fun h hh h' hh' hne σ hσ σ' hσ' ↦ ?_⟩, ?_⟩
  · have hσm := (mem_signFlipsNeId.mp hσ).2; have hσ'm := (mem_signFlipsNeId.mp hσ').2
    exact hA _ (applySign_mem_mirroredSet hh hσm) _ (applySign_mem_mirroredSet hh hσ'm)
      ((applySign_eq_iff_of_mem_signFlips hσm hσ'm).not.mpr hne)
  · have hσm := (mem_signFlipsNeId.mp hσ).2; have hσ'm := (mem_signFlipsNeId.mp hσ').2
    refine hA _ (applySign_mem_mirroredSet hh hσm) _ (applySign_mem_mirroredSet hh' hσ'm)
      fun heq ↦ hne ?_
    have habs := congr_arg intAbsMulti heq
    rwa [intAbsMulti_applySign hσm, intAbsMulti_applySign hσ'm] at habs
  · rintro ⟨hB, hsame, hdiff⟩ x hx y hy hxy
    have hx_abs := mem_mirroredSet.mp hx; have hy_abs := mem_mirroredSet.mp hy
    have hx_eq := applySign_intSign_intAbsMulti x; have hy_eq := applySign_intSign_intAbsMulti y
    have hσx := intSign_mem_signFlips x; have hσy := intSign_mem_signFlips y
    rw [← hx_eq, ← hy_eq]
    by_cases hy1 : intSign y = 1
    · rw [hy1, applySign_one]
      exact hB _ hx_abs _ hy_abs _ hσx (by rwa [hx_eq, ← applySign_one _, ← hy1, hy_eq])
    · by_cases hx1 : intSign x = 1
      · rw [hx1, applySign_one]
        exact fun hm ↦ hB _ hy_abs _ hx_abs _ hσy
          (by rw [hy_eq, ← applySign_one _, ← hx1, hx_eq]; exact hxy.symm) hm.symm
      · have hσx' := mem_signFlipsNeId.mpr ⟨hx1, hσx⟩
        have hσy' := mem_signFlipsNeId.mpr ⟨hy1, hσy⟩
        by_cases habs : intAbsMulti x = intAbsMulti y
        · rw [← habs] at hσy' ⊢
          exact hsame _ hx_abs _ hσx' _ hσy' fun hs ↦ hxy (by rw [← hx_eq, ← hy_eq, ← habs, hs])
        · exact hdiff _ hx_abs _ hy_abs habs _ hσx' _ hσy'

private theorem card_otherInt_lt_iff {m : ℕ} (h : Fin m → ℕ) (z : Fin m → ℤ) :
    (signFlipDictEntry z h).2.card < 2 ^ supportCard h - 1 ↔
      ∃ σ ∈ signFlipsNeId h, ∃ σ' ∈ signFlipsNeId h, σ ≠ σ' ∧
        dotProduct (applySign σ h) z = dotProduct (applySign σ' h) z := by
  rw [signFlipDictEntry_snd, ← card_signFlipsNeId h]
  have hle := Finset.card_image_le (s := signFlipsNeId h)
    (f := fun σ ↦ dotProduct (applySign σ h) z)
  have hlt_iff : ((signFlipsNeId h).image (fun σ ↦ dotProduct (applySign σ h) z)).card <
      (signFlipsNeId h).card ↔
      ¬ ((signFlipsNeId h).image (fun σ ↦ dotProduct (applySign σ h) z)).card =
        (signFlipsNeId h).card :=
    ⟨fun hlt heq ↦ (ne_of_lt hlt) heq, fun hne ↦ lt_of_le_of_ne hle hne⟩
  rw [hlt_iff, Finset.card_image_iff]
  simp only [Set.InjOn, Finset.mem_coe]
  push Not
  simp_rw [and_comm]

private theorem isIntAdmissible_planC_insert_iff {m : ℕ} {S : Finset (Fin m → ℕ)}
    {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsIntAdmissible .planC (S : Set (Fin m → ℕ)) z) :
    IsIntAdmissible .planC ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) z ↔
      violatesIntPlanCondition .planC h (signFlipDictEntry z h)
        (idIntDotFinset S z) (otherIntDotFinset S z) = false := by
  have hne_of_mem : ∀ k ∈ S, h ≠ k := fun k hk heq ↦ hhS (heq ▸ hk)
  rw [violatesIntPlanCondition_planC]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Finset.mem_union, not_or,
    Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
    signFlipDictEntry_fst, mem_signFlipDictEntry_snd, mem_idIntDotFinset, mem_otherIntDotFinset]
  rw [isIntAdmissible_planC_iff_incremental] at hadm ⊢
  rcases hadm with ⟨hoo, hcross⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hoo', hcross'⟩
    refine ⟨⟨fun ⟨k, hk, heq⟩ ↦ hoo' k (Finset.mem_insert_of_mem hk) h
        (Finset.mem_insert_self h S) (hne_of_mem k hk).symm heq,
      fun ⟨k, hk, σ, hσ, heq⟩ ↦ hcross' k (Finset.mem_insert_of_mem hk) h
        (Finset.mem_insert_self h S) (hne_of_mem k hk).symm σ hσ heq⟩,
      fun _ ⟨⟨σ, hσ, hr⟩, ⟨k, hk, heq⟩⟩ ↦
        hcross' h (Finset.mem_insert_self h S) k (Finset.mem_insert_of_mem hk)
          (hne_of_mem k hk) σ hσ (hr.trans heq.symm)⟩
  · rintro ⟨⟨hnid, hnstar⟩, hninter⟩
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy σ hσ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun heq ↦ hnid ⟨y, hy, heq.symm⟩
      · exact fun heq ↦ hnid ⟨x, hx, heq⟩
      · exact hoo x hx y hy hxy
    · simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun heq ↦ hninter (dotProduct (applySign σ x) z)
          ⟨⟨σ, hσ, rfl⟩, ⟨y, hy, heq.symm⟩⟩
      · exact fun heq ↦ hnstar ⟨x, hx, σ, hσ, heq⟩
      · exact hcross x hx y hy hxy σ hσ

private theorem isIntAdmissible_planB_insert_iff {m : ℕ} {S : Finset (Fin m → ℕ)}
    {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsIntAdmissible .planB (S : Set (Fin m → ℕ)) z) :
    IsIntAdmissible .planB ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) z ↔
      violatesIntPlanCondition .planB h (signFlipDictEntry z h)
        (idIntDotFinset S z) (otherIntDotFinset S z) = false := by
  have hC_iff := isIntAdmissible_planC_insert_iff hhS (isIntAdmissible_planC_of_planB hadm)
  rw [isIntAdmissible_planB_iff_planC_and_self] at hadm ⊢
  rw [hC_iff, violatesIntPlanCondition_planB, violatesIntPlanCondition_planC]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, signFlipDictEntry_fst,
    mem_signFlipDictEntry_snd, Finset.mem_coe, Finset.mem_insert]
  refine ⟨fun ⟨⟨hc1, hc2⟩, hself⟩ ↦ ⟨⟨fun ⟨σ, hσ, heq⟩ ↦ hself h (Or.inl rfl) σ hσ heq, hc1⟩,
      hc2⟩,
    fun ⟨⟨hnself, hc1⟩, hc2⟩ ↦ ⟨⟨hc1, hc2⟩, fun k hk σ hσ ↦ ?_⟩⟩
  rcases hk with rfl | hk
  · exact fun heq ↦ hnself ⟨σ, hσ, heq⟩
  · exact hadm.2 k hk σ hσ

private theorem isIntAdmissible_insert_iff_violatesIntPlanCondition_eq_false {m : ℕ} (plan : Plan)
    {S : Finset (Fin m → ℕ)} {h : Fin m → ℕ} (hhS : h ∉ S) {z : Fin m → ℤ}
    (hadm : IsIntAdmissible plan (S : Set (Fin m → ℕ)) z) :
    IsIntAdmissible plan ((insert h S : Finset (Fin m → ℕ)) : Set (Fin m → ℕ)) z ↔
      violatesIntPlanCondition plan h (signFlipDictEntry z h)
        (idIntDotFinset S z) (otherIntDotFinset S z) = false := by
  cases plan with
  | plan0 =>
      rw [violatesIntPlanCondition_plan0]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not, Finset.mem_insert,
        signFlipDictEntry_fst, mem_signFlipDictEntry_snd]
      rw [isIntAdmissible_plan0_iff] at hadm ⊢
      refine ⟨?_, fun hcond x hx hne0 ↦ ?_⟩
      · intro h0'
        by_cases hh0 : h = 0
        · exact Or.inl hh0
        · refine Or.inr ?_
          rintro (hid | ⟨σ, hσ, heq⟩)
          · exact h0' _ (natToIntMulti_mem_mirroredSet (Finset.mem_insert_self h S))
              (natToIntMulti_eq_zero_iff.not.mpr hh0) hid.symm
          · have hσm := (mem_signFlipsNeId.mp hσ).2
            have hne0 : applySign σ h ≠ 0 := by
              rw [ne_eq, ← intAbsMulti_eq_zero_iff, intAbsMulti_applySign hσm]; exact hh0
            exact h0' _ (applySign_mem_mirroredSet (Finset.mem_insert_self h S) hσm) hne0 heq
      · rw [mem_mirroredSet, Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with habs | habs
        · rcases hcond with hh0 | hnot0
          · exfalso; rw [hh0, intAbsMulti_eq_zero_iff] at habs; exact hne0 habs
          · intro heq
            apply hnot0
            by_cases h1 : intSign x = 1
            · left
              have hx_eq : x = natToIntMulti h := by
                rw [← applySign_intSign_intAbsMulti x, habs, h1, applySign_one]
              rw [← hx_eq, heq]
            · right
              exact ⟨intSign x, mem_signFlipsNeId.mpr ⟨h1, habs ▸ intSign_mem_signFlips x⟩,
                by rw [← habs, applySign_intSign_intAbsMulti, heq]⟩
        · exact hadm x (mem_mirroredSet.mpr habs) hne0
  | planC => exact isIntAdmissible_planC_insert_iff hhS hadm
  | planB => exact isIntAdmissible_planB_insert_iff hhS hadm
  | planA =>
      have hB_iff := isIntAdmissible_planB_insert_iff hhS (isIntAdmissible_planB_of_planA hadm)
      have hne_of_mem : ∀ k ∈ S, h ≠ k := fun k hk heq ↦ hhS (heq ▸ hk)
      rw [isIntAdmissible_planA_iff_planB_and_other] at hadm ⊢
      rw [hB_iff, violatesIntPlanCondition_planA, violatesIntPlanCondition_planB]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, card_otherInt_lt_iff,
        Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
        Finset.mem_union, mem_signFlipDictEntry_snd, mem_idIntDotFinset, mem_otherIntDotFinset,
        Finset.mem_coe, Finset.mem_insert]
      constructor
      · rintro ⟨⟨⟨hb1, hb2⟩, hb3⟩, hsame, hdiff⟩
        refine ⟨⟨⟨fun ⟨σ, hσ, σ', hσ', hne, heq⟩ ↦ hsame h (Or.inl rfl) σ hσ σ' hσ' hne heq,
          hb1⟩, hb2⟩, ?_⟩
        rintro r ⟨⟨σ, hσ, hr⟩, hV | ⟨k, hk, σ', hσ', heq⟩⟩
        · exact hb3 r ⟨⟨σ, hσ, hr⟩, hV⟩
        · exact hdiff h (Or.inl rfl) k (Or.inr hk) (hne_of_mem k hk) σ hσ σ' hσ' (hr.trans heq.symm)
      · rintro ⟨⟨⟨hnsame, hb1⟩, hb2⟩, hninter⟩
        refine ⟨⟨⟨hb1, hb2⟩, fun r ⟨hw, hk⟩ ↦ hninter r ⟨hw, Or.inl hk⟩⟩,
          fun k hk σ hσ σ' hσ' hne ↦ ?_, fun x hx y hy hxy σ hσ σ' hσ' ↦ ?_⟩
        · rcases hk with rfl | hk
          · exact fun heq ↦ hnsame ⟨σ, hσ, σ', hσ', hne, heq⟩
          · exact hadm.2.1 k hk σ hσ σ' hσ' hne
        · rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact fun heq ↦ hninter (dotProduct (applySign σ x) z)
              ⟨⟨σ, hσ, rfl⟩, Or.inr ⟨y, hy, σ', hσ', heq.symm⟩⟩
          · exact fun heq ↦ hninter (dotProduct (applySign σ' y) z)
              ⟨⟨σ', hσ', rfl⟩, Or.inr ⟨x, hx, σ, hσ, heq⟩⟩
          · exact hadm.2.2 x hx y hy hxy σ hσ σ' hσ'

/-- Recursive list traversal underlying `checkIntAdmissibility`, accumulating exact integer
dot-product sets `(V, V^*)` and output dictionary `DOut`. -/
noncomputable def checkIntAdmissibilityLoop (plan : Plan) {j : ℕ} (D : SignFlipDict j) (ζ : ℤ) :
    List (Fin (j + 1) → ℕ) → Finset ℤ → Finset ℤ → SignFlipDict (j + 1) →
      Bool × SignFlipDict (j + 1)
  | [], _, _, DOut => (true, DOut)
  | h :: hs, V, VStar, DOut =>
      let entry := updateDictEntry (D (prefixMulti j (Nat.le_succ j) h)) (h (Fin.last j)) ζ
      if violatesIntPlanCondition plan h entry V VStar then
        (false, fun _ ↦ (0, ∅))
      else
        checkIntAdmissibilityLoop plan D ζ hs
          (insert entry.1 V) (VStar ∪ entry.2) (Function.update DOut h entry)

/-- Modulus-free incremental admissibility check for `Fin.snoc z ζ` on
`Λ : Finset (Fin (j + 1) → ℕ)` given precomputed prefix dictionary `D`. -/
noncomputable def checkIntAdmissibility (plan : Plan) {j : ℕ} (Λ : Finset (Fin (j + 1) → ℕ))
    (D : SignFlipDict j) (ζ : ℤ) : Bool × SignFlipDict (j + 1) :=
  checkIntAdmissibilityLoop plan D ζ Λ.toList ∅ ∅ (fun _ ↦ (0, ∅))

/-- Definitional unfolding of `checkIntAdmissibility`. -/
theorem checkIntAdmissibility_def (plan : Plan) {j : ℕ} (Λ : Finset (Fin (j + 1) → ℕ))
    (D : SignFlipDict j) (ζ : ℤ) :
    checkIntAdmissibility plan Λ D ζ =
      checkIntAdmissibilityLoop plan D ζ Λ.toList ∅ ∅ (fun _ ↦ (0, ∅)) := rfl

private theorem checkIntAdmissibilityLoop_spec (plan : Plan) {j : ℕ} (D : SignFlipDict j)
    (z : Fin j → ℤ) (ζ : ℤ) :
    ∀ (l : List (Fin (j + 1) → ℕ)) (S : Finset (Fin (j + 1) → ℕ))
      (V VStar : Finset ℤ) (DOut : SignFlipDict (j + 1)),
      l.Nodup →
      (∀ x ∈ l, x ∉ S) →
      (∀ x ∈ l,
        D (prefixMulti j (Nat.le_succ j) x) =
          signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x)) →
      IsIntAdmissible plan (S : Set (Fin (j + 1) → ℕ)) (Fin.snoc z ζ) →
      V = idIntDotFinset S (Fin.snoc z ζ) →
      VStar = otherIntDotFinset S (Fin.snoc z ζ) →
      SignFlipDictAgrees S (Fin.snoc z ζ) DOut →
      ((checkIntAdmissibilityLoop plan D ζ l V VStar DOut).1 = true ↔
        IsIntAdmissible plan ((S ∪ l.toFinset : Finset _) : Set _) (Fin.snoc z ζ)) ∧
      ((checkIntAdmissibilityLoop plan D ζ l V VStar DOut).1 = true →
        SignFlipDictAgrees (S ∪ l.toFinset) (Fin.snoc z ζ)
          (checkIntAdmissibilityLoop plan D ζ l V VStar DOut).2)
  | [], S, _, _, DOut, _, _, _, hadmS, _, _, hDOut =>
      ⟨by simp [checkIntAdmissibilityLoop, hadmS],
        fun _ ↦ by simpa [checkIntAdmissibilityLoop] using hDOut⟩
  | h :: hs, S, V, VStar, DOut, hnodup, hdisj, hD, hadmS, hV, hVStar, hDOut => by
      subst hV; subst hVStar
      rcases List.nodup_cons.mp hnodup with ⟨hh_hs, hnodup_hs⟩
      have hhS : h ∉ S := hdisj h List.mem_cons_self
      have hentry :
          updateDictEntry (D (prefixMulti j (Nat.le_succ j) h)) (h (Fin.last j)) ζ =
            signFlipDictEntry (Fin.snoc z ζ) h := by
        rw [hD h List.mem_cons_self, updateDictEntry_signFlipDictEntry, snoc_prefixMulti_last]
      have hunion : insert h S ∪ hs.toFinset = S ∪ (h :: hs).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      dsimp only [checkIntAdmissibilityLoop]
      rw [hentry]
      by_cases hviol :
          violatesIntPlanCondition plan h (signFlipDictEntry (Fin.snoc z ζ) h)
            (idIntDotFinset S (Fin.snoc z ζ)) (otherIntDotFinset S (Fin.snoc z ζ)) = true
      · simp only [hviol, ↓reduceIte]
        refine ⟨⟨fun hfalse ↦ absurd hfalse (by decide), fun hadmAll ↦ ?_⟩,
          fun hfalse ↦ absurd hfalse (by decide)⟩
        have hsub : ((insert h S : Finset (Fin (j + 1) → ℕ)) : Set (Fin (j + 1) → ℕ)) ⊆
            ((S ∪ (h :: hs).toFinset : Finset (Fin (j + 1) → ℕ)) : Set (Fin (j + 1) → ℕ)) := by
          rw [← hunion]; exact Finset.coe_subset.mpr Finset.subset_union_left
        have hfalse :=
          (isIntAdmissible_insert_iff_violatesIntPlanCondition_eq_false plan hhS hadmS).mp
            (hadmAll.mono hsub)
        rw [hviol] at hfalse; exact absurd hfalse (by decide)
      · simp only [hviol]
        have hadmIns :=
          (isIntAdmissible_insert_iff_violatesIntPlanCondition_eq_false plan hhS hadmS).mpr
            (Bool.eq_false_iff.mpr hviol)
        have hdisj' : ∀ x ∈ hs, x ∉ insert h S := fun x hx hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hxS
          · exact hh_hs hx
          · exact hdisj x (List.mem_cons_of_mem h hx) hxS
        have hD' : ∀ x ∈ hs,
            D (prefixMulti j (Nat.le_succ j) x) =
              signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
          fun x hx ↦ hD x (List.mem_cons_of_mem h hx)
        have hDOut' : SignFlipDictAgrees (insert h S) (Fin.snoc z ζ)
            (Function.update DOut h (signFlipDictEntry (Fin.snoc z ζ) h)) := fun k hk ↦ by
          by_cases hkh : k = h
          · subst k; exact Function.update_self h _ DOut
          · rw [Function.update_of_ne hkh]
            exact hDOut k (Finset.mem_of_mem_insert_of_ne hk hkh)
        have hIH := checkIntAdmissibilityLoop_spec plan D z ζ hs (insert h S) _ _ _
          hnodup_hs hdisj' hD' hadmIns
          (idIntDotFinset_insert h S (Fin.snoc z ζ)).symm
          (otherIntDotFinset_insert h S (Fin.snoc z ζ)).symm hDOut'
        rwa [hunion] at hIH

/-- Soundness and completeness of `checkIntAdmissibility`: when `D` agrees with
`signFlipDictEntry z` on `prefixFinset j (Nat.le_succ j) Λ`, the returned boolean equals `true` if
and only if `Fin.snoc z ζ` is integer-admissible for `plan` on `Λ`. -/
theorem checkIntAdmissibility_fst_eq_true_iff {plan : Plan} {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {D : SignFlipDict j} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D) :
    (checkIntAdmissibility plan Λ D ζ).1 = true ↔
      IsIntAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) (Fin.snoc z ζ) := by
  rw [checkIntAdmissibility_def]
  have hD_list : ∀ x ∈ Λ.toList, D (prefixMulti j (Nat.le_succ j) x) =
      signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
    fun x hx ↦ hD _ (mem_prefixFinset.mpr ⟨x, Finset.mem_toList.mp hx, rfl⟩)
  simpa [Finset.toList_toFinset] using
    (checkIntAdmissibilityLoop_spec plan D z ζ Λ.toList ∅ ∅ ∅ (fun _ ↦ (0, ∅))
      (Finset.nodup_toList Λ) (by simp) hD_list (by simp) (idIntDotFinset_empty _).symm
      (otherIntDotFinset_empty _).symm (signFlipDictAgrees_empty _ _)).1

/-- Dictionary output correctness for `checkIntAdmissibility`: whenever the boolean flag is `true`,
the returned dictionary agrees with `signFlipDictEntry (Fin.snoc z ζ)` on `Λ`. -/
theorem checkIntAdmissibility_snd_agrees {plan : Plan} {j : ℕ}
    {Λ : Finset (Fin (j + 1) → ℕ)} {D : SignFlipDict j} {z : Fin j → ℤ} {ζ : ℤ}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D)
    (hok : (checkIntAdmissibility plan Λ D ζ).1 = true) :
    SignFlipDictAgrees Λ (Fin.snoc z ζ) (checkIntAdmissibility plan Λ D ζ).2 := by
  rw [checkIntAdmissibility_def] at hok ⊢
  have hD_list : ∀ x ∈ Λ.toList, D (prefixMulti j (Nat.le_succ j) x) =
      signFlipDictEntry z (prefixMulti j (Nat.le_succ j) x) :=
    fun x hx ↦ hD _ (mem_prefixFinset.mpr ⟨x, Finset.mem_toList.mp hx, rfl⟩)
  simpa [Finset.toList_toFinset] using
    (checkIntAdmissibilityLoop_spec plan D z ζ Λ.toList ∅ ∅ ∅ (fun _ ↦ (0, ∅))
      (Finset.nodup_toList Λ) (by simp) hD_list (by simp) (idIntDotFinset_empty _).symm
      (otherIntDotFinset_empty _).symm (signFlipDictAgrees_empty _ _)).2 hok

/-- Single coordinate step of the modulus-free admissible vector search, choosing the smallest
`ζ : ℕ` for which `checkIntAdmissibility` succeeds. -/
noncomputable def admissibleVectorSearchStep (plan : Plan) {j : ℕ}
    (Λ : Finset (Fin (j + 1) → ℕ)) (z : Fin j → ℤ) (D : SignFlipDict j) :
    (Fin (j + 1) → ℤ) × SignFlipDict (j + 1) := by
  classical
  exact
    if h : ∃ ζ : ℕ, (checkIntAdmissibility plan Λ D (ζ : ℤ)).1 = true then
      let ζ := Nat.find h
      (Fin.snoc z (ζ : ℤ), (checkIntAdmissibility plan Λ D (ζ : ℤ)).2)
    else
      (Fin.snoc z 0, fun _ ↦ (0, ∅))

/-- Specification of `admissibleVectorSearchStep`: returns an integer-admissible extension `z'` with
agreeing dictionary `D'`, and the appended coordinate is minimal among `ζ : ℕ`. -/
theorem admissibleVectorSearchStep_spec {j : ℕ} {plan : Plan} {Λ : Finset (Fin (j + 1) → ℕ)}
    {z : Fin j → ℤ} {D : SignFlipDict j}
    (hD : SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) Λ) z D)
    (hz : IsIntAdmissible plan (prefixFinset j (Nat.le_succ j) Λ : Set (Fin j → ℕ)) z) :
    let res := admissibleVectorSearchStep plan Λ z D
    IsIntAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) res.1 ∧
      SignFlipDictAgrees Λ res.1 res.2 ∧
      0 ≤ res.1 (Fin.last j) ∧
      (∀ ζ' : ℕ, (ζ' : ℤ) < res.1 (Fin.last j) →
        ¬ IsIntAdmissible plan (Λ : Set (Fin (j + 1) → ℕ)) (Fin.snoc z (ζ' : ℤ))) := by
  classical
  let ζ₀ : ℕ := 2 * (mirroredFinset (prefixFinset j (Nat.le_succ j) Λ)).sup
    (fun x ↦ (dotProduct x z).natAbs) + 1
  have hex : ∃ ζ : ℕ, (checkIntAdmissibility plan Λ D (ζ : ℤ)).1 = true :=
    ⟨ζ₀, (checkIntAdmissibility_fst_eq_true_iff hD).mpr
      (intGeneratorStepBound hz (Nat.lt_succ_self _))⟩
  dsimp only [admissibleVectorSearchStep]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set ζ := Nat.find hex
  have hζ_ok : (checkIntAdmissibility plan Λ D (ζ : ℤ)).1 = true := Nat.find_spec hex
  refine ⟨(checkIntAdmissibility_fst_eq_true_iff hD).mp hζ_ok,
    checkIntAdmissibility_snd_agrees hD hζ_ok, by simp, fun ζ' hlt hadm' ↦ ?_⟩
  simp only [Fin.snoc_last] at hlt
  exact Nat.find_min hex (Int.ofNat_lt.mp hlt)
    ((checkIntAdmissibility_fst_eq_true_iff hD).mpr hadm')

/-- Recursive coordinate loop for modulus-free admissible vector search across `j = 0, \dots, d`. -/
noncomputable def admissibleVectorSearchAux {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    (j : ℕ) → j ≤ d → (Fin j → ℤ) × SignFlipDict j
  | 0, _ => (![], fun _ ↦ (0, ∅))
  | j + 1, hj =>
      let prev := admissibleVectorSearchAux plan Λ j (Nat.le_of_succ_le hj)
      admissibleVectorSearchStep plan (prefixFinset (j + 1) hj Λ) prev.1 prev.2

/-- Modulus-free admissible vector search, incrementally building an integer-admissible generating
vector `z` and its exact sign-flip dot-product dictionary `D` on `Λ`. -/
noncomputable def admissibleVectorSearch {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    (Fin d → ℤ) × SignFlipDict d :=
  admissibleVectorSearchAux plan Λ d le_rfl

/-- Definitional unfolding of `admissibleVectorSearch`. -/
theorem admissibleVectorSearch_def {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    admissibleVectorSearch plan Λ = admissibleVectorSearchAux plan Λ d le_rfl := rfl

private theorem admissibleVectorSearchAux_spec {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    ∀ (j : ℕ) (hj : j ≤ d),
      let res := admissibleVectorSearchAux plan Λ j hj
      IsIntAdmissible plan (prefixFinset j hj Λ : Set (Fin j → ℕ)) res.1 ∧
        SignFlipDictAgrees (prefixFinset j hj Λ) res.1 res.2
  | 0, _ => ⟨isIntAdmissible_finZero plan _ ![], signFlipDictAgrees_zero_dim _ _⟩
  | j + 1, hj => by
      have ih := admissibleVectorSearchAux_spec plan Λ j (Nat.le_of_succ_le hj)
      have hD' :
          SignFlipDictAgrees (prefixFinset j (Nat.le_succ j) (prefixFinset (j + 1) hj Λ))
            (admissibleVectorSearchAux plan Λ j (Nat.le_of_succ_le hj)).1
            (admissibleVectorSearchAux plan Λ j (Nat.le_of_succ_le hj)).2 := by
        rw [prefixFinset_comp]
        exact ih.2
      have hz' : IsIntAdmissible plan
          (prefixFinset j (Nat.le_succ j) (prefixFinset (j + 1) hj Λ) : Set (Fin j → ℕ))
          (admissibleVectorSearchAux plan Λ j (Nat.le_of_succ_le hj)).1 := by
        rw [prefixFinset_comp]
        exact ih.1
      have hstep := admissibleVectorSearchStep_spec hD' hz'
      exact ⟨hstep.1, hstep.2.1⟩

/-- Soundness of `admissibleVectorSearch`: for every finite `Λ : Finset (Fin d → ℕ)` and `plan`,
the returned pair `(z, D)` satisfies `IsIntAdmissible plan Λ z` and `SignFlipDictAgrees Λ z D`. -/
theorem admissibleVectorSearch_spec {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    let res := admissibleVectorSearch plan Λ
    IsIntAdmissible plan (Λ : Set (Fin d → ℕ)) res.1 ∧ SignFlipDictAgrees Λ res.1 res.2 := by
  have h := admissibleVectorSearchAux_spec plan Λ d le_rfl
  rwa [prefixFinset_self] at h

/-! ### 4. Dictionary-Based Modulus Verification, Modulus Search, and Two-Step Search -/

/-- Recursive traversal underlying `checkModulus`, reducing precomputed dictionary entries
modulo `n` and checking per-plan collision conditions against `(V, V^*)`. -/
noncomputable def checkModulusLoop (plan : Plan) {d : ℕ} (D : SignFlipDict d) (n : ℕ) :
    List (Fin d → ℕ) → Finset (ZMod n) → Finset (ZMod n) → Bool
  | [], _, _ => true
  | h :: hs, V, VStar =>
      let entry := D h
      if violatesPlanCondition plan n h entry V VStar then
        false
      else
        checkModulusLoop plan D n hs
          (insert (entry.1 : ZMod n) V)
          (VStar ∪ entry.2.image fun w : ℤ ↦ (w : ZMod n))

/-- Dictionary-based modulus verification for `plan` on `Λ` using precomputed sign-flip
dot-product dictionary `D` and candidate modulus `n`. -/
noncomputable def checkModulus {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (D : SignFlipDict d) (n : ℕ) : Bool :=
  if n = 0 then false
  else checkModulusLoop plan D n Λ.toList ∅ ∅

/-- Definitional unfolding of `checkModulus`. -/
theorem checkModulus_def {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (D : SignFlipDict d) (n : ℕ) :
    checkModulus plan Λ D n =
      if n = 0 then false else checkModulusLoop plan D n Λ.toList ∅ ∅ := rfl

@[simp]
theorem checkModulus_zero {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (D : SignFlipDict d) : checkModulus plan Λ D 0 = false := rfl

private theorem checkModulusLoop_spec (plan : Plan) {d : ℕ} (D : SignFlipDict d)
    {n : ℕ} (z : Fin d → ℤ) :
    ∀ (l : List (Fin d → ℕ)) (S : Finset (Fin d → ℕ)) (V VStar : Finset (ZMod n)),
      l.Nodup →
      (∀ x ∈ l, x ∉ S) →
      (∀ x ∈ l, D x = signFlipDictEntry z x) →
      IsAdmissible plan (S : Set (Fin d → ℕ)) n z →
      V = idResidueFinset S n z →
      VStar = otherResidueFinset S n z →
      (checkModulusLoop plan D n l V VStar = true ↔
        IsAdmissible plan ((S ∪ l.toFinset : Finset _) : Set _) n z)
  | [], S, _, _, _, _, _, hadmS, _, _ => by simp [checkModulusLoop, hadmS]
  | h :: hs, S, V, VStar, hnodup, hdisj, hD, hadmS, hV, hVStar => by
      subst hV; subst hVStar
      rcases List.nodup_cons.mp hnodup with ⟨hh_hs, hnodup_hs⟩
      have hhS : h ∉ S := hdisj h List.mem_cons_self
      have hunion : insert h S ∪ hs.toFinset = S ∪ (h :: hs).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      dsimp only [checkModulusLoop]
      rw [hD h List.mem_cons_self]
      by_cases hviol :
          violatesPlanCondition plan n h (signFlipDictEntry z h)
            (idResidueFinset S n z) (otherResidueFinset S n z) = true
      · simp only [hviol, ↓reduceIte]
        refine ⟨fun hfalse ↦ absurd hfalse (by decide), fun hadmAll ↦ ?_⟩
        have hsub : ((insert h S : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) ⊆
            ((S ∪ (h :: hs).toFinset : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) := by
          rw [← hunion]; exact Finset.coe_subset.mpr Finset.subset_union_left
        have hfalse := (isAdmissible_insert_iff_violatesPlanCondition_eq_false plan hhS hadmS).mp
          (hadmAll.mono hsub)
        rw [hviol] at hfalse; exact absurd hfalse (by decide)
      · simp only [hviol]
        have hadmIns :=
          (isAdmissible_insert_iff_violatesPlanCondition_eq_false plan hhS hadmS).mpr
            (Bool.eq_false_iff.mpr hviol)
        have hdisj' : ∀ x ∈ hs, x ∉ insert h S := fun x hx hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hxS
          · exact hh_hs hx
          · exact hdisj x (List.mem_cons_of_mem h hx) hxS
        have hD' : ∀ x ∈ hs, D x = signFlipDictEntry z x :=
          fun x hx ↦ hD x (List.mem_cons_of_mem h hx)
        have hIH := checkModulusLoop_spec plan D z hs (insert h S) _ _
          hnodup_hs hdisj' hD' hadmIns
          (idResidueFinset_insert h S n z).symm
          (otherResidueFinset_insert h S n z).symm
        rwa [hunion] at hIH

/-- Soundness and completeness of `checkModulus`: when `D` agrees with `signFlipDictEntry z` on `Λ`,
`checkModulus plan Λ D n = true` if and only if `(n, z)` is admissible for `plan` on `Λ`. -/
theorem checkModulus_eq_true_iff {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)}
    {z : Fin d → ℤ} {D : SignFlipDict d} {n : ℕ} (hD : SignFlipDictAgrees Λ z D) :
    checkModulus plan Λ D n = true ↔ IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z := by
  rw [checkModulus_def]
  split_ifs with hn0
  · subst hn0; exact ⟨by simp, fun hadm ↦ (Nat.lt_irrefl 0 hadm.pos).elim⟩
  · have hadm0 : IsAdmissible plan ((∅ : Finset (Fin d → ℕ)) : Set _) n z := by
      simpa using Nat.pos_of_ne_zero hn0
    have hD_list : ∀ x ∈ Λ.toList, D x = signFlipDictEntry z x :=
      fun x hx ↦ hD x (Finset.mem_toList.mp hx)
    simpa [Finset.toList_toFinset] using
      checkModulusLoop_spec plan D z Λ.toList ∅ ∅ ∅ (Finset.nodup_toList Λ) (by simp)
        hD_list hadm0 (idResidueFinset_empty _ _).symm (otherResidueFinset_empty _ _).symm

/-- Minimal modulus search: returns the smallest `n ≥ max 1 nMin` passing `checkModulus` when one
exists, and `0` otherwise. -/
noncomputable def modulusSearch {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ))
    (D : SignFlipDict d) (nMin : ℕ) : ℕ := by
  classical
  exact
    if h : ∃ n : ℕ, max 1 nMin ≤ n ∧ checkModulus plan Λ D n = true then
      Nat.find h
    else
      0

/-- Specification of `modulusSearch`: given an agreeing dictionary `D` for an integer-admissible
generator `z`, `modulusSearch` finds the minimal admissible modulus `n ≥ max 1 nMin`, bounded above
by `max (max 1 nMin) (modulusTerminationBound Λ z)`. -/
theorem modulusSearch_spec {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)}
    {z : Fin d → ℤ} {D : SignFlipDict d} (nMin : ℕ)
    (hD : SignFlipDictAgrees Λ z D) (hz : IsIntAdmissible plan (Λ : Set (Fin d → ℕ)) z) :
    let n := modulusSearch plan Λ D nMin
    max 1 nMin ≤ n ∧
      n ≤ max (max 1 nMin) (modulusTerminationBound Λ z) ∧
      IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z ∧
      (∀ m < n, max 1 nMin ≤ m → ¬ IsAdmissible plan (Λ : Set (Fin d → ℕ)) m z) := by
  classical
  let N : ℕ := max (max 1 nMin) (modulusTerminationBound Λ z)
  have hN_adm : IsAdmissible plan (Λ : Set (Fin d → ℕ)) N z :=
    isAdmissible_of_ge_modulusTerminationBound hz (le_max_right _ _)
  have hex : ∃ n : ℕ, max 1 nMin ≤ n ∧ checkModulus plan Λ D n = true :=
    ⟨N, le_max_left _ _, (checkModulus_eq_true_iff hD).mpr hN_adm⟩
  dsimp only [modulusSearch]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1,
    Nat.find_min' hex ⟨le_max_left _ _, (checkModulus_eq_true_iff hD).mpr hN_adm⟩,
    (checkModulus_eq_true_iff hD).mp hspec.2,
    fun m hm_lt hm_ge hadm ↦
      Nat.find_min hex hm_lt ⟨hm_ge, (checkModulus_eq_true_iff hD).mpr hadm⟩⟩

/-- When `nMin ≤ 1`, `modulusSearch` attains the vector-fixed minimal node count `nStarZ`. -/
theorem modulusSearch_eq_nStarZ {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)}
    {z : Fin d → ℤ} {D : SignFlipDict d} {nMin : ℕ} (hnMin : nMin ≤ 1)
    (hD : SignFlipDictAgrees Λ z D) (hz : IsIntAdmissible plan (Λ : Set (Fin d → ℕ)) z) :
    (modulusSearch plan Λ D nMin : ℕ∞) = nStarZ plan (Λ : Set (Fin d → ℕ)) z := by
  have hspec := modulusSearch_spec nMin hD hz
  refine le_antisymm ?_ (nStarZ_le_of_isAdmissible hspec.2.2.1)
  rw [nStarZ_def]
  refine le_sInf ?_
  rintro _ ⟨m, rfl, hm⟩
  by_contra hlt
  have hm_lt : m < modulusSearch plan Λ D nMin := by
    exact_mod_cast not_le.mp hlt
  have hfloor : max 1 nMin ≤ m := max_le (Nat.succ_le_of_lt hm.pos) (le_trans hnMin hm.pos)
  exact hspec.2.2.2 m hm_lt hfloor hm

/-- Combined two-step search: constructs an integer-admissible generator `z` and dictionary `D`
via `admissibleVectorSearch`, then finds the smallest admissible modulus `n ≥ max 1 nMin` via
`modulusSearch`. -/
noncomputable def twoStepSearch {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    ℕ × (Fin d → ℤ) :=
  let res := admissibleVectorSearch plan Λ
  (modulusSearch plan Λ res.2 nMin, res.1)

/-- Definitional unfolding of `twoStepSearch`. -/
theorem twoStepSearch_def {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    twoStepSearch plan Λ nMin =
      (modulusSearch plan Λ (admissibleVectorSearch plan Λ).2 nMin,
        (admissibleVectorSearch plan Λ).1) := rfl

/-- Soundness and explicit upper bound for `twoStepSearch`: for every finite `Λ`, plan `plan`,
and floor `nMin`, the returned pair `(n, z)` satisfies `max 1 nMin ≤ n`, the explicit upper bound
`n ≤ max (max 1 nMin) (modulusTerminationBound Λ z)`, admissibility on `Λ`, and
`nStar plan Λ ≤ n`. -/
theorem twoStepSearch_spec {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := twoStepSearch plan Λ nMin
    max 1 nMin ≤ res.1 ∧
      res.1 ≤ max (max 1 nMin) (modulusTerminationBound Λ res.2) ∧
      IsAdmissible plan (Λ : Set (Fin d → ℕ)) res.1 res.2 ∧
      nStar plan Λ ≤ res.1 := by
  have hvec := admissibleVectorSearch_spec plan Λ
  have hmod := modulusSearch_spec nMin hvec.2 hvec.1
  exact ⟨hmod.1, hmod.2.1, hmod.2.2.1, nStar_le_of_isAdmissible hmod.2.2.1⟩

/-! ### 5. End-to-End Exact Chebyshev Cubature, Reconstruction, and 3D Benchmarks -/

/-- End-to-end exact Chebyshev integration and Plan A coefficient recovery via `twoStepSearch`:
for any finite multi-index set `Λ : Finset (Fin d → ℕ)` and floor `nMin`, the pair
`(n, z) := twoStepSearch .planA Λ nMin` satisfies `max 1 nMin ≤ n`, the explicit upper bound
`n ≤ max (max 1 nMin) (modulusTerminationBound Λ z)`, exact cubature on
`InChebyshevTruncated (Λ : Set (Fin d → ℕ))`, and exact Plan A coefficient recovery across `Λ`. -/
theorem twoStepSearch_planA_exact_and_reconstruct {d : ℕ} (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := twoStepSearch .planA Λ nMin
    max 1 nMin ≤ res.1 ∧
      res.1 ≤ max (max 1 nMin) (modulusTerminationBound Λ res.2) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        rank1ChebyshevCubature res.1 res.2 f = ∫ x, f x ∂chebyshevCubeMeasure d) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanA res.1 res.2 f k = chebyshevCoeff f k) := by
  have hspec := twoStepSearch_spec .planA Λ nMin
  have hadmA := hspec.2.2.1
  have hadm0 := hadmA.plan0_of_planA
  exact ⟨hspec.1, hspec.2.1, (rank1ChebyshevCubature_exact_iff hadm0.pos _ _).mpr hadm0,
    fun f hf k hk ↦
      (chebyshevCoeffPlanA_reconstruct_iff hadmA.pos _ _).mpr hadmA f hf k (Finset.mem_coe.mpr hk)⟩

/-- End-to-end Plan B Chebyshev coefficient recovery via `twoStepSearch`: for any finite
`Λ : Finset (Fin d → ℕ)` and floor `nMin`, `(n, z) := twoStepSearch .planB Λ nMin` satisfies
`max 1 nMin ≤ n`, `n ≤ max (max 1 nMin) (modulusTerminationBound Λ z)`, and exact Plan B recovery
for every `f` in `InChebyshevTruncated (Λ : Set (Fin d → ℕ))`. -/
theorem twoStepSearch_planB_reconstruct {d : ℕ} (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := twoStepSearch .planB Λ nMin
    max 1 nMin ≤ res.1 ∧
      res.1 ≤ max (max 1 nMin) (modulusTerminationBound Λ res.2) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanB res.1 res.2 f k = chebyshevCoeff f k) := by
  have hspec := twoStepSearch_spec .planB Λ nMin
  exact ⟨hspec.1, hspec.2.1, fun f hf k hk ↦
    (chebyshevCoeffPlanB_reconstruct_iff hspec.2.2.1.pos _ _).mpr hspec.2.2.1
      f hf k (Finset.mem_coe.mpr hk)⟩

/-- End-to-end Plan C Chebyshev coefficient recovery via `twoStepSearch`: for any finite
`Λ : Finset (Fin d → ℕ)` and floor `nMin`, `(n, z) := twoStepSearch .planC Λ nMin` satisfies
`max 1 nMin ≤ n`, `n ≤ max (max 1 nMin) (modulusTerminationBound Λ z)`, and exact Plan C recovery
for every `f` in `InChebyshevTruncated (Λ : Set (Fin d → ℕ))`. -/
theorem twoStepSearch_planC_reconstruct {d : ℕ} (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := twoStepSearch .planC Λ nMin
    max 1 nMin ≤ res.1 ∧
      res.1 ≤ max (max 1 nMin) (modulusTerminationBound Λ res.2) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanC res.1 res.2 f k = chebyshevCoeff f k) := by
  have hspec := twoStepSearch_spec .planC Λ nMin
  exact ⟨hspec.1, hspec.2.1, fun f hf k hk ↦
    (chebyshevCoeffPlanC_reconstruct_iff hspec.2.2.1.pos _ _).mpr hspec.2.2.1
      f hf k (Finset.mem_coe.mpr hk)⟩

/-- End-to-end exact Chebyshev integration and Plan A coefficient recovery via
`dimensionwiseGeneratorConstruction`: for any finite `Λ : Finset (Fin d → ℕ)` and floor `nMin`, the
returned triple `res := dimensionwiseGeneratorConstruction .planA Λ nMin` satisfies
`max 1 nMin ≤ res.1`, exact cubature, and exact Plan A coefficient recovery across `Λ`. -/
theorem dimensionwiseGeneratorConstruction_planA_exact_and_reconstruct {d : ℕ}
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := dimensionwiseGeneratorConstruction .planA Λ nMin
    max 1 nMin ≤ res.1 ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        rank1ChebyshevCubature res.1 res.2.1 f = ∫ x, f x ∂chebyshevCubeMeasure d) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanA res.1 res.2.1 f k = chebyshevCoeff f k) := by
  have hspec := dimensionwiseGeneratorConstruction_spec .planA Λ nMin
  have hadmA := hspec.2.1
  have hadm0 := hadmA.plan0_of_planA
  exact ⟨hspec.1, (rank1ChebyshevCubature_exact_iff hadm0.pos _ _).mpr hadm0,
    fun f hf k hk ↦
      (chebyshevCoeffPlanA_reconstruct_iff hadmA.pos _ _).mpr hadmA f hf k (Finset.mem_coe.mpr hk)⟩

/-- End-to-end Plan B Chebyshev coefficient recovery via `dimensionwiseGeneratorConstruction`. -/
theorem dimensionwiseGeneratorConstruction_planB_reconstruct {d : ℕ}
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := dimensionwiseGeneratorConstruction .planB Λ nMin
    max 1 nMin ≤ res.1 ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanB res.1 res.2.1 f k = chebyshevCoeff f k) := by
  have hspec := dimensionwiseGeneratorConstruction_spec .planB Λ nMin
  exact ⟨hspec.1, fun f hf k hk ↦
    (chebyshevCoeffPlanB_reconstruct_iff hspec.2.1.pos _ _).mpr hspec.2.1
      f hf k (Finset.mem_coe.mpr hk)⟩

/-- End-to-end Plan C Chebyshev coefficient recovery via `dimensionwiseGeneratorConstruction`. -/
theorem dimensionwiseGeneratorConstruction_planC_reconstruct {d : ℕ}
    (Λ : Finset (Fin d → ℕ)) (nMin : ℕ) :
    let res := dimensionwiseGeneratorConstruction .planC Λ nMin
    max 1 nMin ≤ res.1 ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ, chebyshevCoeffPlanC res.1 res.2.1 f k = chebyshevCoeff f k) := by
  have hspec := dimensionwiseGeneratorConstruction_spec .planC Λ nMin
  exact ⟨hspec.1, fun f hf k hk ↦
    (chebyshevCoeffPlanC_reconstruct_iff hspec.2.1.pos _ _).mpr hspec.2.1
      f hf k (Finset.mem_coe.mpr hk)⟩

private lemma cbcLowerSetBenchmark_of_mem_ne_zero {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {k₀ : Fin d → ℕ} (hk₀ : k₀ ∈ Λ) (hne : k₀ ≠ 0) :
    IsLowerSet (Λ : Set (Fin d → ℕ)) ∧ k₀ ∈ Λ ∧ 1 < Λ.card ∧
      1 ≤ (twoStepSearch .planA Λ 1).1 ∧
      (twoStepSearch .planA Λ 1).1 ≤
        max 1 (modulusTerminationBound Λ (twoStepSearch .planA Λ 1).2) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        rank1ChebyshevCubature (twoStepSearch .planA Λ 1).1 (twoStepSearch .planA Λ 1).2 f =
          ∫ x, f x ∂chebyshevCubeMeasure d) ∧
      (∀ f, InChebyshevTruncated (Λ : Set (Fin d → ℕ)) f →
        ∀ k ∈ Λ,
          chebyshevCoeffPlanA (twoStepSearch .planA Λ 1).1 (twoStepSearch .planA Λ 1).2 f k =
            chebyshevCoeff f k) := by
  have h0 : (0 : Fin d → ℕ) ∈ Λ := zero_mem_finset_of_isLowerSet hΛ ⟨k₀, hk₀⟩
  have hcard : 1 < Λ.card := Finset.one_lt_card.mpr ⟨0, h0, k₀, hk₀, hne.symm⟩
  have hmain := twoStepSearch_planA_exact_and_reconstruct Λ 1
  exact ⟨hΛ, hk₀, hcard, by simpa using hmain.1, by simpa using hmain.2.1,
    hmain.2.2.1, hmain.2.2.2⟩

/-- Three-dimensional hyperbolic cross benchmark on `\mathcal{H}_{3,4}`: establishes downward
closure, nontrivial multi-coordinate membership (`(1, 1, 0) \in \mathcal{H}_{3,4}` and
`1 < \#\mathcal{H}_{3,4}`), and exact Chebyshev cubature and Plan A coefficient recovery via
`twoStepSearch`. -/
theorem cbcHyperbolicCross3D_exact_and_reconstruct :
    IsLowerSet (hyperbolicCrossFinset 3 4 : Set (Fin 3 → ℕ)) ∧
      (![1, 1, 0] : Fin 3 → ℕ) ∈ hyperbolicCrossFinset 3 4 ∧
      1 < (hyperbolicCrossFinset 3 4).card ∧
      1 ≤ (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).1 ∧
      (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).1 ≤
        max 1 (modulusTerminationBound (hyperbolicCrossFinset 3 4)
          (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).2) ∧
      (∀ f, InChebyshevTruncated (hyperbolicCrossFinset 3 4 : Set (Fin 3 → ℕ)) f →
        rank1ChebyshevCubature (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).1
          (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).2 f =
          ∫ x, f x ∂chebyshevCubeMeasure 3) ∧
      (∀ f, InChebyshevTruncated (hyperbolicCrossFinset 3 4 : Set (Fin 3 → ℕ)) f →
        ∀ k ∈ hyperbolicCrossFinset 3 4,
          chebyshevCoeffPlanA (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).1
            (twoStepSearch .planA (hyperbolicCrossFinset 3 4) 1).2 f k =
            chebyshevCoeff f k) :=
  cbcLowerSetBenchmark_of_mem_ne_zero (isLowerSet_hyperbolicCross 3 4)
    (by rw [mem_hyperbolicCrossFinset, Fin.prod_univ_three]; decide)
    (fun h ↦ by simpa using congr_fun h 0)

/-- Three-dimensional isotropic simplex benchmark on `\mathcal{S}_{\mathbf{1},2}`: establishes
downward closure, nontrivial multi-coordinate membership (`(1, 1, 0) \in \mathcal{S}_{\mathbf{1},2}`
and `1 < \#\mathcal{S}_{\mathbf{1},2}`), and exact Chebyshev cubature and Plan A coefficient
recovery via `twoStepSearch`. -/
theorem cbcIsoSimplex3D_exact_and_reconstruct :
    IsLowerSet (isoSimplexFinset (d := 3) 2 : Set (Fin 3 → ℕ)) ∧
      (![1, 1, 0] : Fin 3 → ℕ) ∈ isoSimplexFinset (d := 3) 2 ∧
      1 < (isoSimplexFinset (d := 3) 2).card ∧
      1 ≤ (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).1 ∧
      (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).1 ≤
        max 1 (modulusTerminationBound (isoSimplexFinset (d := 3) 2)
          (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).2) ∧
      (∀ f, InChebyshevTruncated (isoSimplexFinset (d := 3) 2 : Set (Fin 3 → ℕ)) f →
        rank1ChebyshevCubature (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).1
          (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).2 f =
          ∫ x, f x ∂chebyshevCubeMeasure 3) ∧
      (∀ f, InChebyshevTruncated (isoSimplexFinset (d := 3) 2 : Set (Fin 3 → ℕ)) f →
        ∀ k ∈ isoSimplexFinset (d := 3) 2,
          chebyshevCoeffPlanA (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).1
            (twoStepSearch .planA (isoSimplexFinset (d := 3) 2) 1).2 f k =
            chebyshevCoeff f k) :=
  cbcLowerSetBenchmark_of_mem_ne_zero (isLowerSet_isoSimplexFinset 2)
    (by rw [mem_isoSimplexFinset, Fin.sum_univ_three]; decide)
    (fun h ↦ by simpa using congr_fun h 0)

/-- Three-dimensional anisotropic simplex benchmark on `\mathcal{S}_{w,2}` with weights
`w = (9/10, 8/10, 7/10)` (`w_i = 0.9 - 0.1(i - 1)` for `i = 1, 2, 3`) and threshold `u = 2`:
establishes strict weight positivity, downward closure, nontrivial multi-coordinate membership
(`(1, 0, 1) \in \mathcal{S}_{w,2}` and `1 < \#\mathcal{S}_{w,2}`), and exact Chebyshev cubature and
Plan A coefficient recovery via `twoStepSearch`. -/
theorem cbcAnisoSimplex3D_exact_and_reconstruct :
    (∀ j : Fin 3, 0 < (![(9 : ℝ) / 10, 8 / 10, 7 / 10] : Fin 3 → ℝ) j) ∧
      IsLowerSet (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2 : Set (Fin 3 → ℕ)) ∧
      (![1, 0, 1] : Fin 3 → ℕ) ∈ simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2 ∧
      1 < (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2).card ∧
      1 ≤ (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).1 ∧
      (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).1 ≤
        max 1 (modulusTerminationBound (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2)
          (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).2) ∧
      (∀ f,
        InChebyshevTruncated (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2 : Set (Fin 3 → ℕ)) f →
        rank1ChebyshevCubature
          (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).1
          (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).2 f =
          ∫ x, f x ∂chebyshevCubeMeasure 3) ∧
      (∀ f,
        InChebyshevTruncated (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2 : Set (Fin 3 → ℕ)) f →
        ∀ k ∈ simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2,
          chebyshevCoeffPlanA
            (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).1
            (twoStepSearch .planA (simplexFinset ![(9 : ℝ) / 10, 8 / 10, 7 / 10] 2) 1).2 f k =
            chebyshevCoeff f k) := by
  let w : Fin 3 → ℝ := ![(9 : ℝ) / 10, 8 / 10, 7 / 10]
  have hw : ∀ j : Fin 3, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hmem : (![1, 0, 1] : Fin 3 → ℕ) ∈ simplexFinset w 2 := by
    rw [mem_simplexFinset_of_pos hw, weightedL1NormNat_def, Fin.sum_univ_three]
    norm_num [w]
  exact ⟨hw, cbcLowerSetBenchmark_of_mem_ne_zero (isLowerSet_simplexFinset hw 2) hmem
    (fun h ↦ by simpa using congr_fun h 0)⟩

end Papers.arxiv_2406_10145
