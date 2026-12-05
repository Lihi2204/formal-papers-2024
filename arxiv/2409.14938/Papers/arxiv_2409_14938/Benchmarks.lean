module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmela Scalone, Lukas Einkemmer, Jonas
   Kusch, Ryan G. McClarren, "A Multi-fidelity Adaptive Dynamical Low-Rank Based Optimization
   Algorithm for Fission Criticality Problems", arXiv:2409.14938v1 (submitted 2024-09-23;
   published in Journal of Scientific Computing, 2025), https://arxiv.org/abs/2409.14938,
   DOI: https://doi.org/10.1007/s10915-025-02907-z. Original paper copyright (c) 2024-2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14938.MultigroupDiffusion
public import Papers.arxiv_2409_14938.LowRankPower
public import Papers.arxiv_2409_14938.RankAdaptive
public import Papers.arxiv_2409_14938.Optimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmarks, 4-Layer Spherical Reactor Geometry, and End-to-End Witness

Formalization of the benchmark problem configurations, rank-weighted computational cost models,
4-layer concentric spherical reactor geometry, optimization tables `\label{grad_test_fr}` and
`\label{ad1}`, and a concrete end-to-end joint criticality-DLRP-optimization witness from
Scalone, Einkemmer, Kusch, and McClarren (2024/2025), *A multi-fidelity adaptive dynamical
low-rank based optimization algorithm for fission criticality problems* (`arXiv:2409.14938v1`,
`template.tex`, Sections 3 and 5).

## Main declarations

- **Section 3.1 Plutonium sphere**: `plutoniumGroups`, `plutoniumCells`,
  `plutoniumKEffRef`, `plutonium_benchmark_properties`.
- **Section 3.2 IEU-MET-FAST-005**: `ieuMetFastRadii`,
  `rankWeightedCost`, `rankWeightedCost_le_of_rank_le`, `ieuMetFast_benchmark_properties`.
- **Section 3.3 Light water reactor SHEM-361**: `lwrShemRadius`,
  `lwrShemKEffRef`, `lwrShem_benchmark_properties`.
- **Section 5 4-layer reactor & tables**:
  `fourLayerRadii`, `fourLayerRadii_strictMono`, `fourLayer_total_volume`,
  `FixedRankOptTableRow`, `sec5FixedRankTable`, `AdaptiveOptTableRow`, `sec5AdaptiveTable`,
  `sec5_table_consistency_and_savings`.
- **End-to-end intended-domain witness**: `exists_end_to_end_dlrp_optimization_witness`.

## Source correspondence

Corresponds to `template.tex`, Section 3 (`Numerical Experiments`,
ll. 482–571) and Section 5 (`Numerical experiments`, ll. 639–761).
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2409_14938

/-! ### 1. Section 3.1: Plutonium sphere criticality benchmark -/

section PlutoniumBenchmark

/-- Energy group count `G = 70` for the Section 3.1 plutonium sphere (`template.tex`, l. 488). -/
def plutoniumGroups : ℕ := 70

/-- Spatial cell count `Nx = 70` for the Section 3.1 plutonium sphere (`template.tex`, l. 488). -/
def plutoniumCells : ℕ := 70

/-- Full-rank reference eigenvalue `k_eff^* = 0.9956975948475687` (`template.tex`, l. 490). -/
noncomputable def plutoniumKEffRef : ℝ := (9956975948475687 : ℝ) / 10 ^ 16

/-- Initial tolerance `θ₀ = 0.1` (`template.tex`, l. 491). -/
noncomputable def plutoniumTolInit : ℝ := (1 : ℝ) / 10

/-- Final tolerance `θ = 10⁻¹²` (`template.tex`, l. 491). -/
noncomputable def plutoniumTolFinal : ℝ := (1 : ℝ) / 10 ^ 12

/-- Tolerance reduction factor `ρ = 0.1` (`template.tex`, l. 492). -/
noncomputable def plutoniumRho : ℝ := (1 : ℝ) / 10

/-- Fixed rank increment `κ = 1` (`template.tex`, l. 492). -/
def plutoniumKappa : ℕ := 1

/-- Initial low-rank truncation rank `r₀ = 5` (`template.tex`, l. 493). -/
def plutoniumRankInit : ℕ := 5

/-- Final low-rank truncation rank `r_f = 13` (`template.tex`, l. 493). -/
def plutoniumRankFinal : ℕ := 13

/-- Reported eigenvalue error `4.25 × 10⁻⁹` (`template.tex`, l. 493). -/
noncomputable def plutoniumEigErr : ℝ := (425 : ℝ) / 10 ^ 11

/-- Reported average rank `6.8` across iterations (`template.tex`, l. 495). -/
noncomputable def plutoniumAvgRank : ℝ := (68 : ℝ) / 10

/-- **Section 3.1 Plutonium sphere properties** (`template.tex`, ll. 486–496): verifies
subcriticality `0 < k_eff^* < 1`, rank schedule reaching `r = 13` after `8` increments,
tolerance schedule reaching `10⁻¹²`, and quadratic rank-cost reduction `6.8² < 13²`. -/
theorem plutonium_benchmark_properties :
    0 < plutoniumKEffRef ∧ IsSubcritical plutoniumKEffRef ∧
      fixedIncrementRank plutoniumRankInit plutoniumKappa 8 = plutoniumRankFinal ∧
      adaptiveTol plutoniumTolInit plutoniumTolFinal plutoniumRho 11 ≤ plutoniumTolFinal ∧
      plutoniumEigErr ≤ (1 : ℝ) / 10 ^ 8 ∧
      plutoniumAvgRank ^ 2 < (plutoniumRankFinal : ℝ) ^ 2 := by
  have htol11 : adaptiveTol plutoniumTolInit plutoniumTolFinal plutoniumRho 11 ≤
      plutoniumTolFinal := by
    by_cases hgt : ∀ k < 11,
        plutoniumTolFinal < adaptiveTol plutoniumTolInit plutoniumTolFinal plutoniumRho k
    · rw [adaptiveTol_eq_pow_mul hgt]
      norm_num [plutoniumTolInit, plutoniumTolFinal, plutoniumRho]
    · push Not at hgt
      obtain ⟨k, hk, hle⟩ := hgt
      exact (adaptiveTol_antitone (by norm_num [plutoniumTolInit])
        (by norm_num [plutoniumRho]) (by norm_num [plutoniumRho]) hk.le).trans hle
  refine ⟨?_, ?_, ?_, htol11, ?_, ?_⟩
  · norm_num [plutoniumKEffRef]
  · rw [isSubcritical_iff]; norm_num [plutoniumKEffRef]
  · decide
  · norm_num [plutoniumEigErr]
  · norm_num [plutoniumAvgRank, plutoniumRankFinal]

end PlutoniumBenchmark

/-! ### 2. Section 3.2: IEU-MET-FAST-005 benchmark and rank-weighted cost -/

section IEUMetFastBenchmark

/-- Core radius `13.213` cm of 36%-enriched uranium (`template.tex`, l. 512). -/
noncomputable def ieuMetFastCoreRadius : ℝ := (13213 : ℝ) / 1000

/-- Inner stainless-steel reflector thickness `1.758` cm (`template.tex`, l. 513). -/
noncomputable def ieuMetFastInnerSSThickness : ℝ := (1758 : ℝ) / 1000

/-- Outer assembly radius `21.486` cm (`template.tex`, l. 512). -/
noncomputable def ieuMetFastOuterRadius : ℝ := (21486 : ℝ) / 1000

/-- Concentric shell interfaces `[0, 13.213, 14.971, 21.486]` cm (`template.tex`, ll. 511–513). -/
noncomputable def ieuMetFastRadii : Fin 4 → ℝ :=
  ![0, ieuMetFastCoreRadius, ieuMetFastCoreRadius + ieuMetFastInnerSSThickness,
    ieuMetFastOuterRadius]

/-- Reference eigenvalue `k_eff^* = 0.9269867446024421` (`template.tex`, l. 516). -/
noncomputable def ieuMetFastKEffRef : ℝ := (9269867446024421 : ℝ) / 10 ^ 16

/-- Rank-weighted iteration cost `∑_i r_i · N_iter(i)` (`template.tex`, l. 524). -/
@[expose] def rankWeightedCost {m : ℕ} (ranks iters : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ranks i * iters i

/-- Definitional expansion of `rankWeightedCost`. -/
theorem rankWeightedCost_def {m : ℕ} (ranks iters : Fin m → ℕ) :
    rankWeightedCost ranks iters = ∑ i : Fin m, ranks i * iters i := rfl

@[simp, grind =]
theorem rankWeightedCost_apply {m : ℕ} (ranks iters : Fin m → ℕ) :
    rankWeightedCost ranks iters = ∑ i : Fin m, ranks i * iters i := rfl

/-- Bounding `rankWeightedCost` when every stage rank is at most `rMax`. -/
theorem rankWeightedCost_le_of_rank_le {m : ℕ} {ranks iters : Fin m → ℕ} {rMax : ℕ}
    (hr : ∀ i, ranks i ≤ rMax) :
    rankWeightedCost ranks iters ≤ rMax * ∑ i : Fin m, iters i := by
  rw [rankWeightedCost_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (iters i) (hr i)

/-- **Section 3.2 IEU-MET-FAST-005 properties** (`template.tex`, ll. 509–530): verifies
subcriticality, strictly increasing shell interfaces, positive shell volumes, and exact
telescoping total volume `sphereShellVolume 0 21.486`. -/
theorem ieuMetFast_benchmark_properties :
    0 < ieuMetFastKEffRef ∧ IsSubcritical ieuMetFastKEffRef ∧
      StrictMono ieuMetFastRadii ∧
      (∀ j : Fin 3,
        0 < sphereShellVolume (ieuMetFastRadii j.castSucc) (ieuMetFastRadii j.succ)) ∧
      ∑ j : Fin 3, sphereShellVolume (ieuMetFastRadii j.castSucc) (ieuMetFastRadii j.succ) =
        sphereShellVolume 0 ieuMetFastOuterRadius := by
  have hmono : StrictMono ieuMetFastRadii := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      norm_num [ieuMetFastRadii, ieuMetFastCoreRadius, ieuMetFastInnerSSThickness,
        ieuMetFastOuterRadius]
  have hvol : ∀ j : Fin 3,
      0 < sphereShellVolume (ieuMetFastRadii j.castSucc) (ieuMetFastRadii j.succ) := fun j ↦
    sphereShellVolume_pos (hmono (Fin.castSucc_lt_succ (i := j)))
  have hsum := sum_sphereShellVolume ieuMetFastRadii
  have hr0 : ieuMetFastRadii 0 = 0 := by simp [ieuMetFastRadii]
  have hr3 : ieuMetFastRadii ⟨3, Nat.lt_succ_self 3⟩ = ieuMetFastOuterRadius := by
    simp [ieuMetFastRadii]
  rw [hr0, hr3] at hsum
  refine ⟨?_, ?_, hmono, hvol, hsum⟩
  · norm_num [ieuMetFastKEffRef]
  · rw [isSubcritical_iff]; norm_num [ieuMetFastKEffRef]

end IEUMetFastBenchmark

/-! ### 3. Section 3.3: Light water reactor SHEM-361 benchmark -/

section LWRShemBenchmark

/-- Homogeneous LWR sphere radius `79.06925` cm (`template.tex`, l. 554). -/
noncomputable def lwrShemRadius : ℝ := (7906925 : ℝ) / 10 ^ 5

/-- Reference eigenvalue `k_eff^* = 0.9999061310852358` (`template.tex`, l. 557). -/
noncomputable def lwrShemKEffRef : ℝ := (9999061310852358 : ℝ) / 10 ^ 16

/-- **Section 3.3 LWR SHEM-361 properties** (`template.tex`, ll. 549–562): verifies
subcriticality, positive sphere volume, and finite tolerance schedule termination for
`θ₀ = 10⁻²`, `θ = 10⁻⁹`, `ρ = 0.25`. -/
theorem lwrShem_benchmark_properties :
    0 < lwrShemKEffRef ∧ IsSubcritical lwrShemKEffRef ∧
      0 < sphereShellVolume 0 lwrShemRadius ∧
      ∃ N : ℕ, adaptiveTol ((1 : ℝ) / 100) ((1 : ℝ) / 10 ^ 9) ((1 : ℝ) / 4) N ≤
        (1 : ℝ) / 10 ^ 9 := by
  refine ⟨?_, ?_, ?_, exists_adaptiveTol_le_target (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
  · norm_num [lwrShemKEffRef]
  · rw [isSubcritical_iff]; norm_num [lwrShemKEffRef]
  · exact sphereShellVolume_pos (by norm_num [lwrShemRadius])

end LWRShemBenchmark

/-! ### 4. Section 5: 4-layer spherical reactor geometry and optimization tables -/

section FourLayerOptimization

/-- Concentric radii `[0, lHollow, lHollow + α₁, lHollow + α₁ + α₂, lHollow + α₁ + α₂ + lSS3]`
of the 4-layer spherical test reactor (`template.tex`, ll. 643–645). -/
@[expose] def fourLayerRadii (lHollow α₁ α₂ lSS3 : ℝ) : Fin 5 → ℝ :=
  ![0, lHollow, lHollow + α₁, lHollow + α₁ + α₂, lHollow + α₁ + α₂ + lSS3]

/-- Definitional expansion of `fourLayerRadii`. -/
theorem fourLayerRadii_def (lHollow α₁ α₂ lSS3 : ℝ) :
    fourLayerRadii lHollow α₁ α₂ lSS3 =
      ![0, lHollow, lHollow + α₁, lHollow + α₁ + α₂, lHollow + α₁ + α₂ + lSS3] := rfl

/-- Strictly increasing layer radii under positive layer thicknesses. -/
theorem fourLayerRadii_strictMono {lHollow α₁ α₂ lSS3 : ℝ}
    (h0 : 0 < lHollow) (h1 : 0 < α₁) (h2 : 0 < α₂) (h3 : 0 < lSS3) :
    StrictMono (fourLayerRadii lHollow α₁ α₂ lSS3) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab <;> simp [fourLayerRadii] <;> linarith

/-- Total volume identity across the four concentric layers. -/
theorem fourLayer_total_volume (lHollow α₁ α₂ lSS3 : ℝ) :
    ∑ j : Fin 4,
      sphereShellVolume (fourLayerRadii lHollow α₁ α₂ lSS3 j.castSucc)
        (fourLayerRadii lHollow α₁ α₂ lSS3 j.succ) =
      sphereShellVolume 0 (lHollow + α₁ + α₂ + lSS3) := by
  have hsum := sum_sphereShellVolume (fourLayerRadii lHollow α₁ α₂ lSS3)
  have hr0 : fourLayerRadii lHollow α₁ α₂ lSS3 0 = 0 := by simp [fourLayerRadii]
  have hr4 : fourLayerRadii lHollow α₁ α₂ lSS3 ⟨4, Nat.lt_succ_self 4⟩ =
      lHollow + α₁ + α₂ + lSS3 := by simp [fourLayerRadii]
  rwa [hr0, hr4] at hsum

/-- Initial design vector `(α₁⁰, α₂⁰) = (1.75, 10.564)` (`template.tex`, l. 649). -/
noncomputable def sec5AlphaInit : EuclideanSpace ℝ (Fin 2) :=
  !₂[(175 : ℝ) / 100, (10564 : ℝ) / 1000]

/-- Row record for Table `\label{grad_test_fr}` (`template.tex`, ll. 680–702). -/
structure FixedRankOptTableRow where
  /-- Fixed low-rank truncation rank `r`. -/
  rank : ℕ
  /-- Reported objective `f(α₁, α₂) = |k_eff(α₁, α₂) - 1|`. -/
  objVal : ℝ
  /-- Computed uranium thickness `α₁`. -/
  alpha1 : ℝ
  /-- Computed inner stainless-steel thickness `α₂`. -/
  alpha2 : ℝ
  /-- Total low-rank power iteration count (`cost`). -/
  cost : ℕ
  /-- Eigenmatrix rank truncation error relative to full-rank solver. -/
  rankError : ℝ

/-- The six rows of Table `\label{grad_test_fr}` (`template.tex`, ll. 686–697). -/
noncomputable def sec5FixedRankTable : Fin 6 → FixedRankOptTableRow :=
  ![⟨3, 6852542 / 10 ^ 14, 12438101 / 10 ^ 6, 3550126 / 10 ^ 6, 340, 1840924 / 10 ^ 9⟩,
    ⟨6, 3687297 / 10 ^ 14, 12360320 / 10 ^ 6, 3606547 / 10 ^ 6, 278, 4858112 / 10 ^ 11⟩,
    ⟨7, 1147334 / 10 ^ 13, 12361202 / 10 ^ 6, 3554740 / 10 ^ 6, 388, 2225781 / 10 ^ 11⟩,
    ⟨11, 2458198 / 10 ^ 14, 12359178 / 10 ^ 6, 3555892 / 10 ^ 6, 443, 3755094 / 10 ^ 13⟩,
    ⟨12, 7277437 / 10 ^ 14, 12308510 / 10 ^ 6, 3606547 / 10 ^ 6, 693, 1963992 / 10 ^ 13⟩,
    ⟨13, 7906809 / 10 ^ 14, 12347656 / 10 ^ 6, 3567397 / 10 ^ 6, 729, 3582495 / 10 ^ 14⟩]

/-- Row record for Table `\label{ad1}` (`template.tex`, ll. 747–761). -/
structure AdaptiveOptTableRow where
  /-- Computed uranium thickness `α₁`. -/
  alpha1 : ℝ
  /-- Computed inner stainless-steel thickness `α₂`. -/
  alpha2 : ℝ
  /-- Reported low-rank objective value. -/
  objVal : ℝ
  /-- Reference full-rank criticality error `|k_eff^full(α₁, α₂) - 1|`. -/
  refError : ℝ
  /-- Initial rank `r₀`. -/
  rankInit : ℕ
  /-- Final rank `r_f`. -/
  rankFinal : ℕ

/-- The two rows of Table `\label{ad1}` (`template.tex`, ll. 755–757). -/
noncomputable def sec5AdaptiveTable : Fin 2 → AdaptiveOptTableRow :=
  ![⟨12361255 / 10 ^ 6, 3553801 / 10 ^ 6, 1150259 / 10 ^ 13, 2348753 / 10 ^ 14, 6, 12⟩,
    ⟨12421492 / 10 ^ 6, 3494477 / 10 ^ 6, 3968996 / 10 ^ 15, 2303825 / 10 ^ 11, 2, 8⟩]

/-- **Section 5 table consistency and adaptive cost-accuracy verification** (`template.tex`,
ll. 648–673, Tables `\label{grad_test_fr}` and `\label{ad1}`): verifies initial and final
parameter positivity in `nonnegOrthant 2`, objective bounds across all table entries, adaptive
`(6, 12)` iteration savings `173 + 203 = 376 < 693`, and final rank-`12` reference error
improvement over rank-`8`. -/
theorem sec5_table_consistency_and_savings :
    sec5AlphaInit ∈ nonnegOrthant 2 ∧
      (∀ i : Fin 6,
        !₂[(sec5FixedRankTable i).alpha1, (sec5FixedRankTable i).alpha2] ∈ nonnegOrthant 2 ∧
          0 < (sec5FixedRankTable i).objVal ∧
          (sec5FixedRankTable i).objVal < (2 : ℝ) / 10 ^ 7) ∧
      (∀ j : Fin 2,
        !₂[(sec5AdaptiveTable j).alpha1, (sec5AdaptiveTable j).alpha2] ∈ nonnegOrthant 2 ∧
          0 < (sec5AdaptiveTable j).objVal ∧
          (sec5AdaptiveTable j).rankInit < (sec5AdaptiveTable j).rankFinal) ∧
      173 + 203 = 376 ∧ 376 < (sec5FixedRankTable 4).cost ∧
      (sec5AdaptiveTable 0).refError < (sec5AdaptiveTable 1).refError := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [mem_nonnegOrthant_iff]; intro k; fin_cases k <;> norm_num [sec5AlphaInit]
  · intro i
    fin_cases i <;>
      refine ⟨(mem_nonnegOrthant_iff).mpr fun k ↦ by fin_cases k <;> norm_num [sec5FixedRankTable],
        by norm_num [sec5FixedRankTable], by norm_num [sec5FixedRankTable]⟩
  · intro j
    fin_cases j <;>
      refine ⟨(mem_nonnegOrthant_iff).mpr fun k ↦ by fin_cases k <;> norm_num [sec5AdaptiveTable],
        by norm_num [sec5AdaptiveTable], by decide⟩
  · decide
  · norm_num [sec5AdaptiveTable]

end FourLayerOptimization

/-! ### 5. End-to-end joint criticality-DLRP-optimization intended-domain witness -/

section EndToEndWitness

private lemma fourCell_witness_spd :
    let Dmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (-(i.val + 1 : ℝ)) else 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 0
    let ρMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 3)
    ∀ U : Matrix (Fin 4) (Fin 2) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := by
  intro Dmat Mmat ρMat sigmaMat U hUne
  have hinner : ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ =
      (∑ i : Fin 4, ((i.val + 1 : ℝ) * (U i 0 ^ 2 + U i 1 ^ 2))) +
        ∑ i : Fin 4, 2 * (U i 0 ^ 2 + (U i 0 + U i 1 / 2) ^ 2 + (11 / 4 : ℝ) * U i 1 ^ 2) := by
    simp [lossSysOp_apply, Matrix.multitermSylvesterMap_apply, Fin.sum_univ_four,
      Fin.sum_univ_two, Matrix.mul_apply, Dmat, Mmat, ρMat, sigmaMat]
    ring
  have hex : ∃ i : Fin 4, ∃ g : Fin 2, U i g ≠ 0 := by
    by_contra hall; push Not at hall
    exact hUne (Matrix.ext fun i g ↦ hall i g)
  obtain ⟨i₀, g₀, hne⟩ := hex
  have hfirst : 0 < ∑ i : Fin 4, ((i.val + 1 : ℝ) * (U i 0 ^ 2 + U i 1 ^ 2)) := by
    refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    fin_cases g₀
    · have : 0 < U i₀ 0 ^ 2 := sq_pos_iff.mpr hne; positivity
    · have : 0 < U i₀ 1 ^ 2 := sq_pos_iff.mpr hne; positivity
  rw [hinner]
  exact add_pos_of_pos_of_nonneg hfirst (Finset.sum_nonneg fun i _ ↦ by positivity)

/-- **End-to-end joint criticality-DLRP-optimization intended-domain witness**: exhibits a
concrete 4-layer spherical reactor (`Nx = 4` radial shells, `G = 2` energy groups, `Nm = 4`
materials, parameter vector `α₀ = !₂[1, 2] ∈ nonnegOrthant 2`) satisfying simultaneously:
1. Strictly increasing concentric layer radii and positive shell volumes (`fourLayerRadii`);
2. Pure-material cell indicator (`IsPureCellIndicator ρ`), Stieltjes volume-weighted FV
   diffusion (`(-(Matrix.diagonal V * Ddiff)).IsStieltjes`), and nonsingular M-matrix
   diffusion (`(-Ddiff).IsNonsingularMMatrix`);
3. Frobenius SPD multigroup loss operator (`lossSysOp`), rank-1 DLRP step solvability
   (`existsUnique_kStepSol`, `existsUnique_lStepSol`), and rank-1 → rank-2 `CR` basis
   enrichment (`isOrthonormalCols_crBasisX`, `isOrthonormalCols_crBasisW`,
   `existsUnique_crSStepSol`);
4. Projected Armijo gradient descent step (`projectedArmijoStep`) preserving `nonnegOrthant 2`
   and strictly reducing `critUnitObjective`. -/
theorem exists_end_to_end_dlrp_optimization_witness :
    let α₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    let radii := fourLayerRadii 1 (α₀ 0) (α₀ 1) 1
    let V : Fin 4 → ℝ := fun j ↦ sphereShellVolume (radii j.castSucc) (radii j.succ)
    let S : Fin 5 → ℝ := fun e ↦ if e = 0 then 0 else sphereSurfaceArea (radii e)
    let ρ : Fin 4 → Fin 4 → ℝ := fun j ℓ ↦ if j = ℓ then 1 else 0
    let Ddiff := fvDiffusionMatrix 1 V (fvInterfaceHarmonicDS ρ (fun _ ↦ 1) S)
    let Dmat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (-(i.val + 1 : ℝ)) else 0
    let Mmat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 0
    let ρMat : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0
    let sigmaMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 3)
    let sigmaFMat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (2 : ℝ) else 1)
        else (if j = 0 then 0 else 1)
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun g _ ↦ if g = 0 then (1 : ℝ) else 0
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let kEffModel : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun α ↦ (1 : ℝ) + (1 / 10 : ℝ) * ((α 0 - 2) ^ 2 + (α 1 - 1) ^ 2)
    let fObj : EuclideanSpace ℝ (Fin 2) → ℝ := critUnitObjective kEffModel
    let g₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 5, 1 / 5]
    let α₁ := projectedArmijoStep fObj α₀ g₀ 1 (1 / 4) (1 / 2)
    α₀ ∈ nonnegOrthant 2 ∧ StrictMono radii ∧ (∀ j, 0 < V j) ∧
      IsPureCellIndicator ρ ∧ (-(Matrix.diagonal V * Ddiff)).IsStieltjes ∧
      (-Ddiff).IsNonsingularMMatrix ∧
      (∀ U : Matrix (Fin 4) (Fin 2) ℝ, U ≠ 0 → 0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ) ∧
      (∃! K₁, IsKStepSol Dmat Mmat ρMat sigmaMat sigmaFMat W₀ (basisK X₀ S₀) K₁) ∧
      (∃! L₁, IsLStepSol Dmat Mmat ρMat sigmaMat sigmaFMat X₀ (basisL W₀ S₀) L₁) ∧
      (∀ (K₁ : Matrix (Fin 4) (Fin 1) ℝ) (L₁ : Matrix (Fin 2) (Fin 1) ℝ),
        (crBasisX (by decide : 2 * 1 ≤ 4) K₁ X₀).IsOrthonormalCols ∧
        (crBasisW (by decide : 2 * 1 ≤ 2) L₁ W₀).IsOrthonormalCols ∧
        ∃! Shat, IsCRSStepSol (by decide : 2 * 1 ≤ 4) (by decide : 2 * 1 ≤ 2)
          Dmat Mmat ρMat sigmaMat sigmaFMat K₁ X₀ L₁ W₀ S₀ Shat) ∧
      α₁ ∈ nonnegOrthant 2 ∧ fObj α₁ < fObj α₀ := by
  intro α₀ radii V S ρ Ddiff Dmat Mmat ρMat sigmaMat sigmaFMat X₀ W₀ S₀ kEffModel fObj g₀ α₁
  have hα₀ : α₀ ∈ nonnegOrthant 2 := by
    rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;> norm_num [α₀]
  have hmono : StrictMono radii :=
    fourLayerRadii_strictMono (by norm_num) (by norm_num [α₀]) (by norm_num [α₀]) (by norm_num)
  have hV : ∀ j, 0 < V j := fun j ↦ sphereShellVolume_pos (hmono (Fin.castSucc_lt_succ (i := j)))
  have hρ : IsPureCellIndicator ρ := fun j ↦ ⟨j, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    fun _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h'.symm).elim⟩
  have hDS_zero : fvInterfaceHarmonicDS ρ (fun _ ↦ 1) S 0 = 0 := by
    rw [fvInterfaceHarmonicDS_apply (by decide)]; simp [S]
  have hDS_succ : ∀ j : Fin 4, 0 < fvInterfaceHarmonicDS ρ (fun _ ↦ 1) S j.succ := fun j ↦ by
    have hD (c : Fin 4) : materialCoeffExpansion ρ (fun _ ↦ 1) c = 1 := by
      simp [materialCoeffExpansion_apply, ρ]
    rw [fvInterfaceHarmonicDS_apply (by decide), interfaceHarmonicCoeff_apply, hD, hD,
      NumericalAnalysis.DiscontinuousGalerkin.harmonicMean_self one_ne_zero, one_mul]
    simp only [S, Fin.succ_ne_zero, ↓reduceIte]
    exact sphereSurfaceArea_pos (ne_of_gt (lt_of_le_of_lt
      (by simp [radii, fourLayerRadii] : (0 : ℝ) ≤ radii 0) (hmono (Fin.succ_pos j))))
  have hD_st : (-(Matrix.diagonal V * Ddiff)).IsStieltjes :=
    isStieltjes_neg_diagonal_mul_fvDiffusionMatrix one_pos hV (Eq.ge hDS_zero) hDS_succ
  have hD_m : (-Ddiff).IsNonsingularMMatrix :=
    isNonsingularMMatrix_neg_fvDiffusionMatrix one_pos hV (Eq.ge hDS_zero) hDS_succ
  have hPos : ∀ U : Matrix (Fin 4) (Fin 2) ℝ, U ≠ 0 →
      0 < ⟪U, lossSysOp Dmat Mmat ρMat sigmaMat U⟫_ℝ := fourCell_witness_spd
  have hX₀ : X₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [X₀, Matrix.mul_apply]
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [W₀, Matrix.mul_apply]
  have hcr : ∀ (K₁ : Matrix (Fin 4) (Fin 1) ℝ) (L₁ : Matrix (Fin 2) (Fin 1) ℝ),
      (crBasisX (by decide : 2 * 1 ≤ 4) K₁ X₀).IsOrthonormalCols ∧
      (crBasisW (by decide : 2 * 1 ≤ 2) L₁ W₀).IsOrthonormalCols ∧
      ∃! Shat, IsCRSStepSol (by decide : 2 * 1 ≤ 4) (by decide : 2 * 1 ≤ 2)
        Dmat Mmat ρMat sigmaMat sigmaFMat K₁ X₀ L₁ W₀ S₀ Shat := fun K₁ L₁ ↦
    ⟨isOrthonormalCols_crBasisX _ K₁ X₀, isOrthonormalCols_crBasisW _ L₁ W₀,
      existsUnique_crSStepSol _ _ Dmat Mmat ρMat sigmaMat sigmaFMat hPos K₁ X₀ L₁ W₀ S₀⟩
  have harm0 : projectedArmijoCond fObj α₀ g₀ (1 / 4) ((1 / 2 : ℝ) ^ 0 * 1) := by
    rw [projectedArmijoCond_iff]
    have hstep0 : projectedGradStep α₀ g₀ ((1 / 2 : ℝ) ^ 0 * 1) = !₂[6 / 5, 9 / 5] := by
      ext i; fin_cases i <;> simp [projectedGradStep_apply, α₀, g₀] <;> norm_num
    rw [hstep0]
    simp only [fObj, critUnitObjective_apply, kEffModel, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, α₀, g₀, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hexp0 : projectedBacktrackExp fObj α₀ g₀ 1 (1 / 4) (1 / 2) = 0 := by
    classical
    have hex : ∃ ℓ : ℕ, projectedArmijoCond fObj α₀ g₀ (1 / 4) ((1 / 2 : ℝ) ^ ℓ * 1) :=
      ⟨0, harm0⟩
    simp only [projectedBacktrackExp_def, hex, ↓reduceDIte, Nat.find_eq_zero]
    exact harm0
  have hα₁_eq : α₁ = !₂[6 / 5, 9 / 5] := by
    dsimp only [α₁]; rw [projectedArmijoStep_def, hexp0]
    ext i; fin_cases i <;> simp [projectedGradStep_apply, α₀, g₀] <;> norm_num
  have hdec : fObj α₁ < fObj α₀ := by
    rw [hα₁_eq]
    simp only [fObj, critUnitObjective_apply, kEffModel, α₀, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨hα₀, hmono, hV, hρ, hD_st, hD_m, hPos,
    existsUnique_kStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hW₀ (basisK X₀ S₀),
    existsUnique_lStepSol Dmat Mmat ρMat sigmaMat sigmaFMat hPos hX₀ (basisL W₀ S₀),
    hcr, projectedArmijoStep_mem fObj α₀ g₀ 1 (1 / 4) (1 / 2), hdec⟩

end EndToEndWitness

end Papers.arxiv_2409_14938
