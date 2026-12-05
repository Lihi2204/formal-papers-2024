module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.WeakEpsilonNet
public import Papers.arxiv_2402_12268.Section6

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Section 6 (Part 2): Quantitative `(p, d + 1)`-Theorem for Diameter (Theorem 1.5)

This module formalizes the quantitative `(p, d + 1)`-theorem for diameter (Theorem 1.5 /
`thm:diamter_pq`) from Section 6 of Nóra Frankl, Attila Jung, and István Tomon,
*The quantitative fractional Helly theorem* (`arXiv:2402.12268`), inside
`namespace Papers.arxiv_2402_12268`:

1. **Quantitative diameter transversals, fractional transversals, and fractional matchings**
   (`segmentsOfDiam`, `IsDiamQuantTransversal`, `IsDiamQuantFracTransversal`,
   `diamQuantFracTransversalNumber`, `IsDiamQuantFracMatching`, `diamQuantFracMatchingNumber`).
2. **LP strong duality and rational optimal fractional segment matching**
   (`exists_rational_optimal_diamFracMatching`).
3. **Bounded fractional diameter transversal lemma**
   (`diamQuantFracTransversalNumber_lt_of_pq_inter`): combining Theorem 1.4
   (`quantitative_fractional_helly_diameter_succ`) with pigeonhole replication.
4. **Quantitative `(p, d + 1)`-theorem for diameter (Theorem 1.5 / `thm:diamter_pq`)**
   (`quantitative_diameter_pq`, `exists_quantitative_diameter_pq`): combining LP strong duality with
   Soberón's quantitative weak `ε`-net theorem for diameter
   (`Convex.exists_weak_eps_net_diameter`).

## Main declarations

- `Papers.arxiv_2402_12268.segmentsOfDiam`,
  `Papers.arxiv_2402_12268.segmentsOfDiam_def`,
  `Papers.arxiv_2402_12268.mem_segmentsOfDiam_iff`
- `Papers.arxiv_2402_12268.IsDiamQuantTransversal`,
  `Papers.arxiv_2402_12268.IsDiamQuantFracTransversal`,
  `Papers.arxiv_2402_12268.diamQuantFracTransversalNumber`,
  `Papers.arxiv_2402_12268.IsDiamQuantFracMatching`,
  `Papers.arxiv_2402_12268.diamQuantFracMatchingNumber`
- `Papers.arxiv_2402_12268.quantitative_diameter_pq`,
  `Papers.arxiv_2402_12268.exists_quantitative_diameter_pq`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 6:
- Theorem 1.5 (`thm:diamter_pq`, lines 124–126 and 337):
  `quantitative_diameter_pq`, `exists_quantitative_diameter_pq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter LinearProgramming MeasureTheory Metric Set Topology
open scoped ENNReal Finset Matrix Pointwise

/-! ### 1. Quantitative Diameter Transversals, Fractional Transversals, and Matchings -/

/-- The collection of closed line segments of extended diameter `v` contained in `C ⊆ ℝ^d`. -/
def segmentsOfDiam {d : ℕ} (v : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S : Set (EuclideanSpace ℝ (Fin d)) |
    (∃ a b : EuclideanSpace ℝ (Fin d), S = segment ℝ a b) ∧
    Metric.ediam S = ENNReal.ofReal v ∧
    S ⊆ C}

/-- Definitional unfolding of `segmentsOfDiam`. -/
theorem segmentsOfDiam_def {d : ℕ} (v : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    segmentsOfDiam v C =
      {S : Set (EuclideanSpace ℝ (Fin d)) |
        (∃ a b : EuclideanSpace ℝ (Fin d), S = segment ℝ a b) ∧
        Metric.ediam S = ENNReal.ofReal v ∧
        S ⊆ C} :=
  rfl

/-- Characterization of membership in `segmentsOfDiam`. -/
@[simp, grind =]
theorem mem_segmentsOfDiam_iff {d : ℕ} {v : ℝ}
    {C S : Set (EuclideanSpace ℝ (Fin d))} :
    S ∈ segmentsOfDiam v C ↔
      (∃ a b : EuclideanSpace ℝ (Fin d), S = segment ℝ a b) ∧
      Metric.ediam S = ENNReal.ofReal v ∧
      S ⊆ C :=
  Iff.rfl

/-- A finite set `T` of convex sets in `EuclideanSpace ℝ (Fin d)` is a quantitative diameter
`v`-transversal of `ℱ` if every `S ∈ T` is convex with `ENNReal.ofReal v ≤ Metric.ediam S` and
every `C ∈ ℱ` contains some `S ∈ T`. -/
def IsDiamQuantTransversal {d : ℕ} (v : ℝ)
    (ℱ T : Finset (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ S ∈ T, Convex ℝ S ∧ ENNReal.ofReal v ≤ Metric.ediam S) ∧
  (∀ C ∈ ℱ, ∃ S ∈ T, S ⊆ C)

/-- Definitional unfolding of `IsDiamQuantTransversal`. -/
theorem isDiamQuantTransversal_def {d : ℕ} (v : ℝ)
    (ℱ T : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    IsDiamQuantTransversal v ℱ T =
      ((∀ S ∈ T, Convex ℝ S ∧ ENNReal.ofReal v ≤ Metric.ediam S) ∧
       (∀ C ∈ ℱ, ∃ S ∈ T, S ⊆ C)) :=
  rfl

/-- Characterization of `IsDiamQuantTransversal`. -/
@[simp, grind =]
theorem isDiamQuantTransversal_iff {d : ℕ} {v : ℝ}
    {ℱ T : Finset (Set (EuclideanSpace ℝ (Fin d)))} :
    IsDiamQuantTransversal v ℱ T ↔
      (∀ S ∈ T, Convex ℝ S ∧ ENNReal.ofReal v ≤ Metric.ediam S) ∧
      (∀ C ∈ ℱ, ∃ S ∈ T, S ⊆ C) :=
  Iff.rfl

/-- A finitely supported weight function `φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ` on closed
segments of diameter `v` is a quantitative fractional diameter `v`-transversal of `ℱ` if
`0 ≤ φ S ≤ 1` for all `S` and `∑_{S ∈ segmentsOfDiam v C} φ S ≥ 1` for every `C ∈ ℱ`. -/
def IsDiamQuantFracTransversal {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ) : Prop :=
  ((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ segmentsOfDiam v Set.univ) ∧
  (∀ S : Set (EuclideanSpace ℝ (Fin d)), 0 ≤ φ S ∧ φ S ≤ 1) ∧
  (∀ C ∈ ℱ, 1 ≤ φ.sum (fun S w ↦ Set.indicator (segmentsOfDiam v C) (fun _ ↦ w) S))

/-- Definitional unfolding of `IsDiamQuantFracTransversal`. -/
theorem isDiamQuantFracTransversal_def {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ) :
    IsDiamQuantFracTransversal v ℱ φ =
      (((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ segmentsOfDiam v Set.univ) ∧
       (∀ S : Set (EuclideanSpace ℝ (Fin d)), 0 ≤ φ S ∧ φ S ≤ 1) ∧
       (∀ C ∈ ℱ, 1 ≤ φ.sum (fun S w ↦ Set.indicator (segmentsOfDiam v C) (fun _ ↦ w) S))) :=
  rfl

/-- Characterization of `IsDiamQuantFracTransversal`. -/
@[simp, grind =]
theorem isDiamQuantFracTransversal_iff {d : ℕ} {v : ℝ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ} :
    IsDiamQuantFracTransversal v ℱ φ ↔
      ((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ segmentsOfDiam v Set.univ) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), 0 ≤ φ S ∧ φ S ≤ 1) ∧
      (∀ C ∈ ℱ, 1 ≤ φ.sum (fun S w ↦ Set.indicator (segmentsOfDiam v C) (fun _ ↦ w) S)) :=
  Iff.rfl

/-- The quantitative fractional diameter `v`-transversal number `τ_v*(ℱ)` of a finite family `ℱ`. -/
noncomputable def diamQuantFracTransversalNumber {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sInf {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
    IsDiamQuantFracTransversal v ℱ φ ∧ t = φ.sum (fun _ w ↦ w)}

/-- Definitional unfolding of `diamQuantFracTransversalNumber`. -/
theorem diamQuantFracTransversalNumber_def {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    diamQuantFracTransversalNumber v ℱ =
      sInf {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsDiamQuantFracTransversal v ℱ φ ∧ t = φ.sum (fun _ w ↦ w)} :=
  rfl

/-- A weight function `m : Set (EuclideanSpace ℝ (Fin d)) → ℝ` is a quantitative fractional
diameter `v`-matching of `ℱ` if `0 ≤ m C ≤ 1` on `ℱ`, `m C = 0` outside `ℱ`, and
`∑_{C ∈ ℱ : S ⊆ C} m C ≤ 1` for every segment `S ∈ segmentsOfDiam v Set.univ`. -/
def IsDiamQuantFracMatching {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (m : Set (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  (∀ C ∈ ℱ, 0 ≤ m C ∧ m C ≤ 1) ∧
  (∀ C ∉ ℱ, m C = 0) ∧
  (∀ S ∈ segmentsOfDiam v Set.univ, ∑ C ∈ ℱ, Set.indicator {C' | S ⊆ C'} m C ≤ 1)

/-- Definitional unfolding of `IsDiamQuantFracMatching`. -/
theorem isDiamQuantFracMatching_def {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (m : Set (EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsDiamQuantFracMatching v ℱ m =
      ((∀ C ∈ ℱ, 0 ≤ m C ∧ m C ≤ 1) ∧
       (∀ C ∉ ℱ, m C = 0) ∧
       (∀ S ∈ segmentsOfDiam v Set.univ, ∑ C ∈ ℱ, Set.indicator {C' | S ⊆ C'} m C ≤ 1)) :=
  rfl

/-- Characterization of `IsDiamQuantFracMatching`. -/
@[simp, grind =]
theorem isDiamQuantFracMatching_iff {d : ℕ} {v : ℝ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ} :
    IsDiamQuantFracMatching v ℱ m ↔
      (∀ C ∈ ℱ, 0 ≤ m C ∧ m C ≤ 1) ∧
      (∀ C ∉ ℱ, m C = 0) ∧
      (∀ S ∈ segmentsOfDiam v Set.univ, ∑ C ∈ ℱ, Set.indicator {C' | S ⊆ C'} m C ≤ 1) :=
  Iff.rfl

/-- The quantitative fractional diameter `v`-matching number `ν_v*(ℱ)` of a finite family `ℱ`. -/
noncomputable def diamQuantFracMatchingNumber {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sSup {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
    IsDiamQuantFracMatching v ℱ m ∧ t = ∑ C ∈ ℱ, m C}

/-- Definitional unfolding of `diamQuantFracMatchingNumber`. -/
theorem diamQuantFracMatchingNumber_def {d : ℕ} (v : ℝ)
    (ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    diamQuantFracMatchingNumber v ℱ =
      sSup {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
        IsDiamQuantFracMatching v ℱ m ∧ t = ∑ C ∈ ℱ, m C} :=
  rfl

/-! ### 2. LP Strong Duality and Rational Optimal Segment Matching -/

private lemma diamQuantFracMatching_sum_le_transversal_sum {d : ℕ} {v : ℝ}
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ}
    (hm : IsDiamQuantFracMatching v ℱ m) (hφ : IsDiamQuantFracTransversal v ℱ φ) :
    (∑ C ∈ ℱ, m C) ≤ φ.sum (fun _ w ↦ w) := by
  classical
  have h1 : (∑ C ∈ ℱ, m C) ≤
      ∑ C ∈ ℱ, m C * φ.sum (fun S w ↦ if S ∈ segmentsOfDiam v C then w else 0) := by
    refine Finset.sum_le_sum fun C hC ↦ ?_
    have hcov := hφ.2.2 C hC
    simp only [Set.indicator_apply] at hcov
    calc m C = m C * 1 := (mul_one _).symm
      _ ≤ m C * φ.sum (fun S w ↦ if S ∈ segmentsOfDiam v C then w else 0) :=
          mul_le_mul_of_nonneg_left hcov (hm.1 C hC).1
  have h2 : (∑ C ∈ ℱ, m C * φ.sum (fun S w ↦ if S ∈ segmentsOfDiam v C then w else 0)) =
      ∑ S ∈ φ.support, φ S * (∑ C ∈ ℱ.filter (fun C ↦ S ⊆ C), m C) := by
    simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    have hS_univ : S ∈ segmentsOfDiam v Set.univ := hφ.1 (Finset.mem_coe.mpr hS)
    have hiff : S ∈ segmentsOfDiam v C ↔ S ⊆ C :=
      ⟨fun h ↦ h.2.2, fun h ↦ ⟨hS_univ.1, hS_univ.2.1, h⟩⟩
    by_cases hSC : S ⊆ C
    · have hSC' : S ∈ segmentsOfDiam v C := hiff.mpr hSC
      simp [hSC, hSC', mul_comm]
    · have hSC' : S ∉ segmentsOfDiam v C := fun h ↦ hSC (hiff.mp h)
      simp [hSC, hSC']
  have h3 : (∑ S ∈ φ.support, φ S * (∑ C ∈ ℱ.filter (fun C ↦ S ⊆ C), m C)) ≤
      φ.sum (fun _ w ↦ w) := by
    simp only [Finsupp.sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS_univ : S ∈ segmentsOfDiam v Set.univ := hφ.1 (Finset.mem_coe.mpr hS)
    have hpack := hm.2.2 S hS_univ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter] at hpack
    calc φ S * (∑ C ∈ ℱ.filter (fun C ↦ S ⊆ C), m C)
        ≤ φ S * 1 := mul_le_mul_of_nonneg_left hpack (hφ.2.1 S).1
      _ = φ S := mul_one _
  exact h1.trans (h2.trans_le h3)

private lemma exists_rational_optimal_diamFracMatching {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hnonempty : ∀ C ∈ 𝒞, (segmentsOfDiam v C).Nonempty) :
    diamQuantFracMatchingNumber v 𝒞 = diamQuantFracTransversalNumber v 𝒞 ∧
    ∃ m_rat : Set (EuclideanSpace ℝ (Fin d)) → ℚ,
      IsDiamQuantFracMatching v 𝒞 (fun C ↦ (m_rat C : ℝ)) ∧
      (∑ C ∈ 𝒞, (m_rat C : ℝ)) = diamQuantFracMatchingNumber v 𝒞 := by
  classical
  let P_sub : Finset (Finset (Set (EuclideanSpace ℝ (Fin d)))) :=
    𝒞.powerset.filter fun F ↦ ∃ S ∈ segmentsOfDiam v Set.univ,
      𝒞.filter (fun C ↦ S ⊆ C) = F
  have hex_rep : ∀ F : P_sub, ∃ S ∈ segmentsOfDiam v Set.univ,
      𝒞.filter (fun C ↦ S ⊆ C) = F.1 :=
    fun F ↦ (Finset.mem_filter.mp F.2).2
  choose repS hrepS_univ hrepS_pat using hex_rep
  have hrepS_inj : Function.Injective repS := by
    intro F₁ F₂ hEq
    apply Subtype.ext
    rw [← hrepS_pat F₁, ← hrepS_pat F₂, hEq]
  let A : Matrix 𝒞 P_sub ℚ := Matrix.of fun C F ↦ if C.1 ∈ F.1 then (1 : ℚ) else 0
  let b : 𝒞 → ℚ := fun _ ↦ 1
  let c : P_sub → ℚ := fun _ ↦ 1
  have hPrimalFeas : IsIneqPrimalFeasible A b (fun _ : P_sub ↦ (1 : ℚ)) := by
    refine ⟨fun C ↦ ?_, fun _ ↦ zero_le_one⟩
    obtain ⟨S_C, hSC⟩ := hnonempty C.1 C.2
    let F_C : Finset (Set (EuclideanSpace ℝ (Fin d))) := 𝒞.filter (fun D ↦ S_C ⊆ D)
    have hFC_mem : F_C ∈ P_sub := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
       S_C, ⟨hSC.1, hSC.2.1, subset_univ _⟩, rfl⟩
    have hC_in_FC : C.1 ∈ F_C := Finset.mem_filter.mpr ⟨C.2, hSC.2.2⟩
    have h1_le : (1 : ℚ) ≤ ∑ F : P_sub, A C F * 1 := by
      calc (1 : ℚ) = (fun F : P_sub ↦ A C F * 1) ⟨F_C, hFC_mem⟩ := by simp [A, hC_in_FC]
        _ ≤ ∑ F : P_sub, (fun F : P_sub ↦ A C F * 1) F :=
            Finset.single_le_sum (f := fun F : P_sub ↦ A C F * 1)
              (fun F _ ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> norm_num)
              (Finset.mem_univ (⟨F_C, hFC_mem⟩ : P_sub))
    simpa [b, Matrix.mulVec, dotProduct] using h1_le
  have hDualFeas : IsIneqDualFeasible A c (fun _ : 𝒞 ↦ (0 : ℚ)) :=
    ⟨fun F ↦ by simp [c, Matrix.mulVec, dotProduct], fun _ ↦ le_rfl⟩
  obtain ⟨x_opt, y_opt, hx_opt, hy_opt, hgap⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible ⟨_, hPrimalFeas⟩ ⟨_, hDualFeas⟩
  let x_cap : P_sub → ℚ := fun F ↦ min (x_opt F) 1
  have hx_cap_feas : IsIneqPrimalFeasible A b x_cap := by
    refine ⟨fun C ↦ ?_, fun F ↦ le_min (hx_opt.1.2 F) zero_le_one⟩
    by_cases hex1 : ∃ F : P_sub, C.1 ∈ F.1 ∧ 1 ≤ x_opt F
    · obtain ⟨F₀, hCF₀, hxF₀⟩ := hex1
      have h1_le : (1 : ℚ) ≤ ∑ F : P_sub, A C F * x_cap F := by
        calc (1 : ℚ) = (fun F : P_sub ↦ A C F * x_cap F) F₀ := by
              simp [A, hCF₀, x_cap, min_eq_right hxF₀]
          _ ≤ ∑ F : P_sub, (fun F : P_sub ↦ A C F * x_cap F) F :=
              Finset.single_le_sum (f := fun F : P_sub ↦ A C F * x_cap F)
                (fun F _ ↦ mul_nonneg
                  (by simp only [A, Matrix.of_apply]; split_ifs <;> norm_num)
                  (le_min (hx_opt.1.2 F) zero_le_one))
                (Finset.mem_univ F₀)
      simpa [b, Matrix.mulVec, dotProduct] using h1_le
    · push Not at hex1
      have hsame : (A *ᵥ x_cap) C = (A *ᵥ x_opt) C := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        simp only [A, Matrix.of_apply]
        split_ifs with hCF
        · simp [x_cap, min_eq_left (hex1 F hCF).le]
        · simp
      rw [hsame]
      exact hx_opt.1.1 C
  let suppRep : Finset (Set (EuclideanSpace ℝ (Fin d))) := Finset.univ.image repS
  let φ_opt : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
    Finsupp.onFinset suppRep
      (fun S ↦ if S ∈ suppRep then ∑ F : P_sub, if repS F = S then (x_cap F : ℝ) else 0 else 0)
      (fun a ha ↦ by by_contra hnot; simp [hnot] at ha)
  have hφ_apply (F : P_sub) : φ_opt (repS F) = (x_cap F : ℝ) := by
    have hmem : repS F ∈ suppRep := Finset.mem_image_of_mem _ (Finset.mem_univ F)
    rw [Finsupp.onFinset_apply]
    simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single F]
    · simp
    · intro G _ hGF; simp [hrepS_inj.ne hGF]
    · intro hF; exact absurd (Finset.mem_univ F) hF
  have hφ_supp :
      (φ_opt.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ segmentsOfDiam v Set.univ := by
    intro S hS
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hS
    have hmem : S ∈ suppRep := by by_contra hnot; simp [hnot] at hS
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hrepS_univ F
  have hφ_opt_valid : IsDiamQuantFracTransversal v 𝒞 φ_opt := by
    refine ⟨hφ_supp, fun S ↦ ?_, fun C hC ↦ ?_⟩
    · by_cases hexF : ∃ F : P_sub, repS F = S
      · obtain ⟨F, rfl⟩ := hexF
        rw [hφ_apply F]
        exact ⟨by exact_mod_cast le_min (hx_opt.1.2 F) zero_le_one,
               by exact_mod_cast min_le_right (x_opt F) 1⟩
      · have hnot : S ∉ suppRep := by
          intro hmem
          obtain ⟨F, _, hFS⟩ := Finset.mem_image.mp hmem
          exact hexF ⟨F, hFS⟩
        rw [Finsupp.onFinset_apply]
        simp [hnot]
    · simp only [Set.indicator_apply]
      have hsum_eq : φ_opt.sum (fun S w ↦ if S ∈ segmentsOfDiam v C then w else 0) =
          ∑ F : P_sub, if C ∈ F.1 then (x_cap F : ℝ) else 0 := by
        have h1 : ∀ F : P_sub, (if repS F ∈ segmentsOfDiam v C then (x_cap F : ℝ) else 0) =
            if C ∈ F.1 then (x_cap F : ℝ) else 0 := fun F ↦ by
          have hiff : repS F ∈ segmentsOfDiam v C ↔ C ∈ F.1 := by
            rw [← hrepS_pat F, Finset.mem_filter]
            exact ⟨fun h ↦ ⟨hC, h.2.2⟩, fun h ↦ ⟨(hrepS_univ F).1, (hrepS_univ F).2.1, h.2⟩⟩
          by_cases hCF : C ∈ F.1
          · have hCF' : repS F ∈ segmentsOfDiam v C := hiff.mpr hCF
            simp [hCF, hCF']
          · have hCF' : repS F ∉ segmentsOfDiam v C := fun h ↦ hCF (hiff.mp h)
            simp [hCF, hCF']
        rw [Finsupp.sum_of_support_subset φ_opt
          (s := suppRep)
          (fun S hS ↦ by
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hS
            by_contra hnot; simp [hnot] at hS)
          (fun S w ↦ if S ∈ segmentsOfDiam v C then w else 0)
          (fun _ _ ↦ by simp)]
        rw [Finset.sum_image (fun F₁ _ F₂ _ h ↦ hrepS_inj h)]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [hφ_apply F, h1 F]
      rw [hsum_eq]
      have hfeasC := hx_cap_feas.1 ⟨C, hC⟩
      simp only [b, A, Matrix.mulVec, dotProduct, Matrix.of_apply] at hfeasC
      have hfeasC_r : (1 : ℝ) ≤
          ∑ F : P_sub, ((if C ∈ F.1 then (1 : ℚ) else 0 : ℚ) : ℝ) * (x_cap F : ℝ) := by
        exact_mod_cast hfeasC
      convert hfeasC_r using 2 with F _
      split_ifs <;> simp
  have hφ_sum_le : φ_opt.sum (fun _ w ↦ w) ≤ (∑ C : 𝒞, (y_opt C : ℝ)) := by
    have hsum_eq : φ_opt.sum (fun _ w ↦ w) = ∑ F : P_sub, (x_cap F : ℝ) := by
      rw [Finsupp.sum_of_support_subset φ_opt
        (s := suppRep)
        (fun S hS ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hS
          by_contra hnot; simp [hnot] at hS)
        (fun _ w ↦ w)
        (fun _ _ ↦ rfl)]
      rw [Finset.sum_image (fun F₁ _ F₂ _ h ↦ hrepS_inj h)]
      exact Finset.sum_congr rfl fun F _ ↦ hφ_apply F
    rw [hsum_eq]
    have hle_q : ∑ F : P_sub, x_cap F ≤ ∑ C : 𝒞, y_opt C := by
      calc ∑ F : P_sub, x_cap F ≤ ∑ F : P_sub, x_opt F :=
            Finset.sum_le_sum fun F _ ↦ min_le_left _ _
        _ = c ⬝ᵥ x_opt := by simp [c, dotProduct]
        _ = b ⬝ᵥ y_opt := hgap
        _ = ∑ C : 𝒞, y_opt C := by simp [b, dotProduct]
    exact_mod_cast hle_q
  let m_rat : Set (EuclideanSpace ℝ (Fin d)) → ℚ :=
    fun C ↦ if h : C ∈ 𝒞 then y_opt ⟨C, h⟩ else 0
  have hm_valid : IsDiamQuantFracMatching v 𝒞 (fun C ↦ (m_rat C : ℝ)) := by
    refine ⟨fun C hC ↦ ?_, fun C hC ↦ by simp [m_rat, hC], fun S hS ↦ ?_⟩
    · dsimp only [m_rat]
      simp only [hC, ↓reduceDIte]
      refine ⟨by exact_mod_cast hy_opt.1.2 ⟨C, hC⟩, ?_⟩
      obtain ⟨S_C, hSC⟩ := hnonempty C hC
      obtain ⟨F_C, hFC_eq⟩ : ∃ F, F = 𝒞.filter (fun D ↦ S_C ⊆ D) := ⟨_, rfl⟩
      have hFC_mem : F_C ∈ P_sub := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hFC_eq ▸ Finset.filter_subset _ _),
         S_C, ⟨hSC.1, hSC.2.1, subset_univ _⟩, hFC_eq.symm⟩
      have hC_in_FC : C ∈ F_C := hFC_eq ▸ Finset.mem_filter.mpr ⟨hC, hSC.2.2⟩
      have hdual_FC := hy_opt.1.1 ⟨F_C, hFC_mem⟩
      simp only [c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply] at hdual_FC
      have hterm_le : (if C ∈ F_C then (1 : ℚ) else 0) * y_opt ⟨C, hC⟩ ≤
          ∑ D : 𝒞, (if D.1 ∈ F_C then (1 : ℚ) else 0) * y_opt D :=
        Finset.single_le_sum (f := fun D : 𝒞 ↦ (if D.1 ∈ F_C then (1 : ℚ) else 0) * y_opt D)
          (fun D _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hy_opt.1.2 D))
          (Finset.mem_univ (⟨C, hC⟩ : 𝒞))
      have hy_le1 : y_opt ⟨C, hC⟩ ≤ 1 := by
        have h1 : y_opt ⟨C, hC⟩ = (if C ∈ F_C then (1 : ℚ) else 0) * y_opt ⟨C, hC⟩ := by
          simp [hC_in_FC]
        linarith
      exact_mod_cast hy_le1
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
      let F_S : Finset (Set (EuclideanSpace ℝ (Fin d))) := 𝒞.filter (fun C ↦ S ⊆ C)
      have hFS_mem : F_S ∈ P_sub := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), S, hS, rfl⟩
      have hdual_FS := hy_opt.1.1 ⟨F_S, hFS_mem⟩
      simp only [c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply] at hdual_FS
      have hsum_eq : (∑ C ∈ 𝒞.filter (fun C ↦ S ⊆ C), (m_rat C : ℝ)) =
          ∑ D : 𝒞, ((if D.1 ∈ F_S then (1 : ℚ) else 0 : ℚ) : ℝ) * (y_opt D : ℝ) := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort 𝒞]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        dsimp only [m_rat, F_S]
        simp only [D.2, ↓reduceDIte]
        by_cases hSD : S ⊆ D.1 <;> simp [hSD]
      rw [hsum_eq]
      exact_mod_cast hdual_FS
  have hm_sum_eq : (∑ C ∈ 𝒞, (m_rat C : ℝ)) = ∑ C : 𝒞, (y_opt C : ℝ) := by
    rw [← Finset.sum_coe_sort 𝒞]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp [m_rat, C.2]
  have hweak_all : ∀ {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
      {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ},
      IsDiamQuantFracMatching v 𝒞 m → IsDiamQuantFracTransversal v 𝒞 φ →
      (∑ C ∈ 𝒞, m C) ≤ φ.sum (fun _ w ↦ w) :=
    fun hm hφ ↦ diamQuantFracMatching_sum_le_transversal_sum hm hφ
  have hM_bdd : BddAbove {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
      IsDiamQuantFracMatching v 𝒞 m ∧ t = ∑ C ∈ 𝒞, m C} :=
    ⟨φ_opt.sum (fun _ w ↦ w), by
      rintro _ ⟨m, hm, rfl⟩; exact hweak_all hm hφ_opt_valid⟩
  have hT_bdd : BddBelow {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
      IsDiamQuantFracTransversal v 𝒞 φ ∧ t = φ.sum (fun _ w ↦ w)} :=
    ⟨∑ C ∈ 𝒞, (m_rat C : ℝ), by
      rintro _ ⟨φ, hφ, rfl⟩; exact hweak_all hm_valid hφ⟩
  have hnu_eq : diamQuantFracMatchingNumber v 𝒞 = ∑ C ∈ 𝒞, (m_rat C : ℝ) := by
    refine le_antisymm ?_ (le_csSup hM_bdd ⟨fun C ↦ (m_rat C : ℝ), hm_valid, rfl⟩)
    rw [hm_sum_eq]
    exact (csSup_le ⟨∑ C ∈ 𝒞, (m_rat C : ℝ), ⟨fun C ↦ (m_rat C : ℝ), hm_valid, rfl⟩⟩
      (by rintro _ ⟨m, hm, rfl⟩; exact (hweak_all hm hφ_opt_valid).trans hφ_sum_le))
  have htau_eq : diamQuantFracTransversalNumber v 𝒞 = ∑ C ∈ 𝒞, (m_rat C : ℝ) := by
    refine le_antisymm ?_ (le_csInf ⟨φ_opt.sum (fun _ w ↦ w), ⟨φ_opt, hφ_opt_valid, rfl⟩⟩
      (by rintro _ ⟨φ, hφ, rfl⟩; exact hweak_all hm_valid hφ))
    calc diamQuantFracTransversalNumber v 𝒞
        ≤ φ_opt.sum (fun _ w ↦ w) := csInf_le hT_bdd ⟨φ_opt, hφ_opt_valid, rfl⟩
      _ ≤ ∑ C : 𝒞, (y_opt C : ℝ) := hφ_sum_le
      _ = ∑ C ∈ 𝒞, (m_rat C : ℝ) := hm_sum_eq.symm
  exact ⟨hnu_eq.trans htau_eq.symm, m_rat, hm_valid, hnu_eq.symm⟩

/-! ### 3. Bounded Fractional Diameter Transversal Lemma and Theorem 1.5 -/

private lemma ediam_segment_eq_edist {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) :
    Metric.ediam (segment ℝ a b) = edist a b := by
  refine le_antisymm (Metric.ediam_le_iff.mpr ?_)
    (Metric.edist_le_ediam_of_mem (left_mem_segment ℝ a b) (right_mem_segment ℝ a b))
  rintro x ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩ y ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩
  have hu₁' : u₁ = 1 - v₁ := eq_sub_of_add_eq huv₁
  have hu₂' : u₂ = 1 - v₂ := eq_sub_of_add_eq huv₂
  have hdiff : (u₁ • a + v₁ • b) - (u₂ • a + v₂ • b) = (v₁ - v₂) • (b - a) := by
    rw [hu₁', hu₂']; module
  have habs : |v₁ - v₂| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  calc dist (u₁ • a + v₁ • b) (u₂ • a + v₂ • b)
      = ‖(u₁ • a + v₁ • b) - (u₂ • a + v₂ • b)‖ := dist_eq_norm _ _
    _ = |v₁ - v₂| * dist a b := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm a b]
    _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right habs dist_nonneg
    _ = dist a b := one_mul _

private lemma exists_segment_shrink_of_le {d : ℕ}
    {S₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : ∃ a b : EuclideanSpace ℝ (Fin d), S₁ = segment ℝ a b)
    {v₁ v₂ : ℝ} (hv₂_pos : 0 < v₂) (hv₂_le : v₂ ≤ v₁)
    (hS₁_diam : Metric.ediam S₁ = ENNReal.ofReal v₁) :
    ∃ S₂ ⊆ S₁, (∃ a' b' : EuclideanSpace ℝ (Fin d), S₂ = segment ℝ a' b') ∧
      Metric.ediam S₂ = ENNReal.ofReal v₂ := by
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le hv₂_pos hv₂_le
  obtain ⟨a, b, rfl⟩ := hS₁
  have hdist_ab : dist a b = v₁ := by
    rw [ediam_segment_eq_edist, edist_dist] at hS₁_diam
    exact (ENNReal.ofReal_eq_ofReal_iff (dist_nonneg (x := a) (y := b)) hv₁_pos.le).mp hS₁_diam
  set t : ℝ := v₂ / v₁
  have ht_pos : 0 < t := div_pos hv₂_pos hv₁_pos
  have ht_le : t ≤ 1 := (div_le_one hv₁_pos).mpr hv₂_le
  let b' : EuclideanSpace ℝ (Fin d) := (1 - t) • a + t • b
  have hb'_mem : b' ∈ segment ℝ a b :=
    ⟨1 - t, t, sub_nonneg.mpr ht_le, ht_pos.le, sub_add_cancel 1 t, rfl⟩
  have ha_mem : a ∈ segment ℝ a b := left_mem_segment ℝ a b
  refine ⟨segment ℝ a b', (convex_segment a b).segment_subset ha_mem hb'_mem,
    ⟨a, b', rfl⟩, ?_⟩
  have hdist_ab' : dist a b' = v₂ := by
    have hdiff : b' - a = t • (b - a) := by
      dsimp only [b']; module
    calc dist a b' = ‖b' - a‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖t • (b - a)‖ := by rw [hdiff]
      _ = t * dist a b := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm a b]
      _ = v₂ := by rw [hdist_ab]; dsimp only [t]; exact div_mul_cancel₀ v₂ hv₁_pos.ne'
  rw [ediam_segment_eq_edist, edist_dist, hdist_ab']

private lemma exists_segment_subset_of_ediam_ge {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    {v' : ℝ} (hv' : 0 < v') (hdiam : ENNReal.ofReal v' ≤ Metric.ediam K) :
    ∃ S ∈ segmentsOfDiam (v' / 2) K, True := by
  have hlt : ENNReal.ofReal (v' / 2) < Metric.ediam K := by
    calc ENNReal.ofReal (v' / 2) < ENNReal.ofReal v' :=
          (ENNReal.ofReal_lt_ofReal_iff hv').mpr (half_lt_self hv')
      _ ≤ Metric.ediam K := hdiam
  have hex_pair : ∃ a ∈ K, ∃ b ∈ K, ENNReal.ofReal (v' / 2) < edist a b := by
    by_contra hnone; push Not at hnone
    exact not_le_of_gt hlt (Metric.ediam_le_iff.mpr hnone)
  obtain ⟨a, ha, b, hb, hab_ed⟩ := hex_pair
  have hab_dist : v' / 2 < dist a b := by
    by_contra hle; push Not at hle
    have hed : edist a b ≤ ENNReal.ofReal (v' / 2) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hed hab_ed
  have hseg_sub : segment ℝ a b ⊆ K := hK_conv.segment_subset ha hb
  obtain ⟨S₂, hS₂_sub, hS₂_seg, hS₂_diam⟩ :=
    exists_segment_shrink_of_le ⟨a, b, rfl⟩ (half_pos hv') hab_dist.le
      (by rw [ediam_segment_eq_edist, edist_dist])
  exact ⟨S₂, ⟨hS₂_seg, hS₂_diam, hS₂_sub.trans hseg_sub⟩, trivial⟩

private lemma diamQuantFracTransversalNumber_lt_of_pq_inter {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 / 2 ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ h : ℝ, 0 < h ∧
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, 1 ≤ Metric.ediam C) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ 1 ≤ Metric.ediam (⋂ C ∈ Q_sub, C)) →
            diamQuantFracTransversalNumber v ℱ < h := by
  classical
  obtain ⟨v', hv'_pos, hQFH⟩ := quantitative_fractional_helly_diameter_succ hd
  let v : ℝ := v' / 2
  have hv_pos : 0 < v := half_pos hv'_pos
  have hv_le_half : v ≤ 1 / 2 := by
    have hv'_le1 : v' ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hα_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨β_half, hβ_half_pos, hQFH_half⟩ := hQFH hα_half
      let x₀ : EuclideanSpace ℝ (Fin d) := 0
      let x₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      let C₀ : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ x₀ x₁
      have hC₀_conv : Convex ℝ C₀ := convex_segment x₀ x₁
      have hC₀_diam : Metric.ediam C₀ = 1 := by
        have hnorm1 : ‖x₁‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
          · simp [x₁]
          · intro j _ hj; simp [x₁, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdist : dist x₀ x₁ = 1 := by
          simp [x₀, dist_eq_norm, hnorm1]
        rw [ediam_segment_eq_edist, edist_dist, hdist, ENNReal.ofReal_one]
      have hgood_c0 : (1 / 2 : ℝ) * ((d + 1).choose (d + 1) : ℝ) ≤
          (Set.ncard {I : Finset (Fin (d + 1)) |
            I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ _i ∈ I, C₀)} : ℝ) := by
        have hset : {I : Finset (Fin (d + 1)) | I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ _i ∈ I, C₀)} =
            {Finset.univ} := by
          ext I
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hI, -⟩; exact Finset.eq_univ_of_card I (by simp [hI])
          · rintro rfl
            refine ⟨by simp, ?_⟩
            have hinter : (⋂ _i ∈ (Finset.univ : Finset (Fin (d + 1))), C₀) = C₀ := by
              ext x; simp
            rw [hinter, hC₀_diam]
        rw [hset, Set.ncard_singleton, Nat.choose_self]
        norm_num
      obtain ⟨S, hS_card, hS_diam⟩ := hQFH_half le_rfl (fun _ ↦ hC₀_conv) hgood_c0
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp only [Finset.card_empty, Nat.cast_zero] at hS_card
        have hpos : 0 < β_half * ((d + 1 : ℕ) : ℝ) := by positivity
        linarith
      obtain ⟨i₀, hi₀⟩ := hSne
      have hsub_C0 : (⋂ _i ∈ S, C₀) ⊆ C₀ := iInter₂_subset i₀ hi₀
      have hle1 : ENNReal.ofReal v' ≤ 1 :=
        hS_diam.trans ((Metric.ediam_mono hsub_C0).trans_eq hC₀_diam)
      exact not_lt_of_ge (ENNReal.ofReal_le_one.mp hle1) hgt
    dsimp only [v]; linarith
  refine ⟨v, hv_pos, hv_le_half, fun {p} hp ↦ ?_⟩
  let p_tilde : ℕ := d * (p - 1) + 1
  have hp_tilde_ge : d + 1 ≤ p_tilde := by
    dsimp only [p_tilde]
    have : 1 ≤ p - 1 := by omega
    nlinarith
  let α : ℝ := min (1 / 2) ((p_tilde.choose (d + 1) : ℝ)⁻¹)
  have hchoose_pos : 0 < (p_tilde.choose (d + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hp_tilde_ge
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (inv_pos.mpr hchoose_pos), ?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨β, hβ_pos, hQFH_α⟩ := hQFH hα_mem
  let h : ℝ := max ((p_tilde : ℝ) + 1) (1 / β + 1)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨h, hh_pos, fun ℱ hconv hdiam1 hpq ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · have h0_valid : IsDiamQuantFracTransversal v
        (∅ : Finset (Set (EuclideanSpace ℝ (Fin d)))) 0 :=
      ⟨by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hbdd_empty : BddBelow {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsDiamQuantFracTransversal v ∅ φ ∧ t = φ.sum (fun _ w ↦ w)} :=
      ⟨0, by rintro _ ⟨φ, hφ, rfl⟩; exact Finsupp.sum_nonneg fun S _ ↦ (hφ.2.1 S).1⟩
    exact (csInf_le hbdd_empty ⟨0, h0_valid, by simp⟩).trans_lt hh_pos
  · have hSv : ∀ C ∈ ℱ, (segmentsOfDiam v C).Nonempty := fun C hC ↦ by
      have h1 : ENNReal.ofReal 1 ≤ Metric.ediam C := by simpa using hdiam1 C hC
      obtain ⟨S₁, hS₁, -⟩ := exists_segment_subset_of_ediam_ge (hconv C hC) zero_lt_one h1
      obtain ⟨S₂, hS₂_sub, hS₂_seg, hS₂_diam⟩ :=
        exists_segment_shrink_of_le hS₁.1 hv_pos (by linarith) hS₁.2.1
      exact ⟨S₂, hS₂_seg, hS₂_diam, hS₂_sub.trans hS₁.2.2⟩
    obtain ⟨hduality, m_rat, hm_valid, hm_sum_eq⟩ :=
      exists_rational_optimal_diamFracMatching hSv
    rw [← hduality]
    let D : ℕ := ∏ C ∈ ℱ, (m_rat C).den
    have hD_pos : 1 ≤ D :=
      Finset.one_le_prod fun C _ ↦ Nat.pos_of_ne_zero (m_rat C).den_nz
    have hD_r_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    let m_tilde : Set (EuclideanSpace ℝ (Fin d)) → ℕ :=
      fun C ↦ (m_rat C).num.toNat * (D / (m_rat C).den)
    have hm_rat_eq : ∀ C ∈ ℱ, (m_rat C : ℝ) = (m_tilde C : ℝ) / (D : ℝ) := by
      intro C hC
      have hnonneg_q : 0 ≤ m_rat C := Rat.cast_nonneg.mp (hm_valid.1 C hC).1
      have hnum_nonneg : 0 ≤ (m_rat C).num := Rat.num_nonneg.mpr hnonneg_q
      have hdvd : (m_rat C).den ∣ D := Finset.dvd_prod_of_mem _ hC
      have hmul_den : (m_tilde C : ℚ) = m_rat C * (D : ℚ) := by
        dsimp only [m_tilde]
        rw [Nat.cast_mul, Nat.cast_div hdvd (by exact_mod_cast (m_rat C).den_nz)]
        have hnum_q : ((m_rat C).num.toNat : ℚ) = ((m_rat C).num : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
        rw [hnum_q]
        calc ((m_rat C).num : ℚ) * ((D : ℚ) / ((m_rat C).den : ℚ))
            = (((m_rat C).num : ℚ) / ((m_rat C).den : ℚ)) * (D : ℚ) := by ring
          _ = m_rat C * (D : ℚ) := by rw [Rat.num_div_den]
      have hD_q_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      have hq_div : m_rat C = (m_tilde C : ℚ) / (D : ℚ) := by
        rw [hmul_den, mul_div_cancel_right₀ _ hD_q_ne]
      calc (m_rat C : ℝ) = (((m_tilde C : ℚ) / (D : ℚ) : ℚ) : ℝ) := by rw [hq_div]
        _ = (m_tilde C : ℝ) / (D : ℝ) := by push_cast; rfl
    let N : ℕ := ∑ C ∈ ℱ, m_tilde C
    have hN_eq : (N : ℝ) = (D : ℝ) * diamQuantFracMatchingNumber v ℱ := by
      rw [← hm_sum_eq, Finset.mul_sum]
      have hnat_r : (N : ℝ) = ∑ C ∈ ℱ, (m_tilde C : ℝ) := by exact_mod_cast rfl
      rw [hnat_r]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rw [hm_rat_eq C hC, mul_div_cancel₀ _ hD_r_pos.ne']
    by_cases hN_small : N < p_tilde
    · have hnu_le : diamQuantFracMatchingNumber v ℱ ≤ (N : ℝ) := by
        calc diamQuantFracMatchingNumber v ℱ ≤ (D : ℝ) * diamQuantFracMatchingNumber v ℱ :=
              le_mul_of_one_le_left
                (by rw [← hm_sum_eq]; exact Finset.sum_nonneg fun C hC ↦ (hm_valid.1 C hC).1)
                (by exact_mod_cast hD_pos)
          _ = (N : ℝ) := hN_eq.symm
      calc diamQuantFracMatchingNumber v ℱ ≤ (N : ℝ) := hnu_le
        _ ≤ (p_tilde : ℝ) := by exact_mod_cast hN_small.le
        _ < (p_tilde : ℝ) + 1 := lt_add_one _
        _ ≤ h := le_max_left _ _
    · push Not at hN_small
      let SlotType := Σ C : ℱ, Fin (m_tilde C.1)
      have hSlot_card : Fintype.card SlotType = N := by
        rw [Fintype.card_sigma, Finset.sum_coe_sort ℱ (fun C ↦ Fintype.card (Fin (m_tilde C)))]
        simp [N]
      let eSlot : Fin N ≃ SlotType := (Fintype.equivFinOfCardEq hSlot_card).symm
      let F_tilde : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ (eSlot i).1.1
      have hF_tilde_mem : ∀ i : Fin N, F_tilde i ∈ ℱ := fun i ↦ (eSlot i).1.2
      have hF_tilde_conv : ∀ i : Fin N, Convex ℝ (F_tilde i) := fun i ↦ hconv _ (hF_tilde_mem i)
      have hF_tilde_pq : ∀ I : Finset (Fin N), I.card = p_tilde →
          ∃ J ⊆ I, J.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ j ∈ J, F_tilde j) := by
        intro I hI_card
        let S_sets : Finset (Set (EuclideanSpace ℝ (Fin d))) := I.image F_tilde
        by_cases hp_le : p ≤ #S_sets
        · obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq hp_le
          obtain ⟨Q₀, hQ₀_sub, hQ₀_card, hQ₀_diam⟩ :=
            hpq P₀ (hP₀_sub.trans (Finset.image_subset_iff.mpr fun i _ ↦ hF_tilde_mem i)) hP₀_card
          have hex_pre : ∀ C ∈ Q₀, ∃ i ∈ I, F_tilde i = C := fun C hC ↦
            Finset.mem_image.mp (hP₀_sub (hQ₀_sub hC))
          choose pre hpre_I hpre_eq using hex_pre
          let J : Finset (Fin N) := Q₀.attach.image fun C ↦ pre C.1 C.2
          have hJ_sub : J ⊆ I := by
            intro j hj
            obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hj
            exact hpre_I C.1 C.2
          have hJ_inj : Set.InjOn (fun C : Q₀ ↦ pre C.1 C.2) (Finset.univ : Finset Q₀) := by
            intro C₁ _ C₂ _ hEq
            apply Subtype.ext
            have h1 := hpre_eq C₁.1 C₁.2
            have h2 := hpre_eq C₂.1 C₂.2
            rw [← h1, ← h2]
            exact congrArg F_tilde hEq
          have hJ_card : J.card = d + 1 := by
            have hJ_img : Finset.card (Q₀.attach.image fun C : Q₀ ↦ pre C.1 C.2) =
                Finset.card Q₀.attach :=
              Finset.card_image_of_injOn hJ_inj
            dsimp only [J]
            rw [hJ_img, Finset.card_attach, hQ₀_card]
          have hinter_eq : (⋂ j ∈ J, F_tilde j) = ⋂ C ∈ Q₀, C := by
            ext x; simp only [J, mem_iInter, Finset.mem_image, Finset.mem_attach, true_and]
            refine ⟨fun h C hC ↦ by simpa [hpre_eq C hC] using h (pre C hC) ⟨⟨C, hC⟩, rfl⟩, ?_⟩
            rintro h j ⟨C, rfl⟩
            rw [hpre_eq C.1 C.2]
            exact h C.1 C.2
          refine ⟨J, hJ_sub, hJ_card, ?_⟩
          rw [hinter_eq]
          exact hQ₀_diam
        · push Not at hp_le
          have hS_le : #S_sets ≤ p - 1 := by omega
          have hmul_lt : #S_sets * d < #I := by
            rw [hI_card]; dsimp only [p_tilde]; nlinarith
          have hex_fib : ∃ C₀ ∈ S_sets, d < #(I.filter fun i ↦ F_tilde i = C₀) := by
            by_contra hnone; push Not at hnone
            have hsum := Finset.card_eq_sum_card_fiberwise
              (f := F_tilde) (s := I) (t := S_sets) (fun i hi ↦ Finset.mem_image_of_mem _ hi)
            have hle_sum : ∑ y ∈ S_sets, #(I.filter fun i ↦ F_tilde i = y) ≤ #S_sets * d :=
              (Finset.sum_le_sum hnone).trans (by simp)
            omega
          obtain ⟨C₀, hC₀S, hfib_gt⟩ := hex_fib
          obtain ⟨J, hJ_sub_fib, hJ_card⟩ :=
            Finset.exists_subset_card_eq (Nat.succ_le_of_lt hfib_gt)
          have hJ_sub : J ⊆ I := hJ_sub_fib.trans (Finset.filter_subset _ _)
          have hJ_val : ∀ j ∈ J, F_tilde j = C₀ :=
            fun j hj ↦ (Finset.mem_filter.mp (hJ_sub_fib hj)).2
          have hC₀_mem : C₀ ∈ ℱ := (Finset.mem_image.mp hC₀S).choose_spec.2 ▸
            hF_tilde_mem (Finset.mem_image.mp hC₀S).choose
          refine ⟨J, hJ_sub, hJ_card, ?_⟩
          have hinter_eq : (⋂ j ∈ J, F_tilde j) = C₀ := by
            ext x
            simp only [mem_iInter]
            refine ⟨fun h ↦ ?_, fun hx j hj ↦ (hJ_val j hj).symm ▸ hx⟩
            obtain ⟨j₀, hj₀⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
            exact (hJ_val j₀ hj₀) ▸ h j₀ hj₀
          rw [hinter_eq]
          exact hdiam1 C₀ hC₀_mem
      let H_good : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard (d + 1)).filter
          (fun J ↦ 1 ≤ Metric.ediam (⋂ j ∈ J, F_tilde j))
      let DomP := (Finset.univ : Finset (Fin N)).powersetCard p_tilde
      choose witnessJ hwit_sub hwit_card hwit_diam using hF_tilde_pq
      let witMap : Finset (Fin N) → Finset (Fin N) := fun I ↦
        if hI : I.card = p_tilde then witnessJ I hI else ∅
      have hwit_H : ∀ I ∈ DomP, witMap I ∈ H_good := by
        intro I hI
        have hIc : I.card = p_tilde := (Finset.mem_powersetCard.mp hI).2
        have hwit_eq : witMap I = witnessJ I hIc := by simp [witMap, hIc]
        rw [hwit_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hwit_card I hIc⟩, hwit_diam I hIc⟩
      have hfiber_le : ∀ J ∈ H_good,
          #(DomP.filter fun I ↦ witMap I = J) ≤ (N - (d + 1)).choose (p_tilde - (d + 1)) := by
        intro J hJ
        have hJ_card : J.card = d + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
        let Compl := (Finset.univ : Finset (Fin N)) \ J
        have hCompl_card : #Compl = N - (d + 1) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ J),
            Finset.card_univ, Fintype.card_fin, hJ_card]
        let embedI : Finset (Fin N) → Finset (Fin N) := fun K ↦ J ∪ K
        have hsub_img : (DomP.filter fun I ↦ witMap I = J) ⊆
            (Compl.powersetCard (p_tilde - (d + 1))).image embedI := by
          intro I hI
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
          have hJI : J ⊆ I := by
            have hw := hI.2
            have hwit_eq : witMap I = witnessJ I hI.1.2 := by simp [witMap, hI.1.2]
            rw [hwit_eq] at hw
            rw [← hw]; exact hwit_sub I hI.1.2
          rw [Finset.mem_image]
          refine ⟨I \ J, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hJI⟩
          · intro x hx
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨Finset.mem_univ x, hx.2⟩
          · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJI, hI.1.2, hJ_card]
        calc #(DomP.filter fun I ↦ witMap I = J)
            ≤ #((Compl.powersetCard (p_tilde - (d + 1))).image embedI) :=
              Finset.card_le_card hsub_img
          _ ≤ #(Compl.powersetCard (p_tilde - (d + 1))) := Finset.card_image_le
          _ = (N - (d + 1)).choose (p_tilde - (d + 1)) := by
              rw [Finset.card_powersetCard, hCompl_card]
      have hDomP_le : N.choose p_tilde ≤ #H_good * (N - (d + 1)).choose (p_tilde - (d + 1)) := by
        have hDomP_card : #DomP = N.choose p_tilde := by simp [DomP]
        have hpart : DomP = H_good.biUnion (fun J ↦ DomP.filter fun I ↦ witMap I = J) := by
          ext I
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hI ↦ ⟨witMap I, hwit_H I hI, hI, rfl⟩, fun ⟨_, _, hI, _⟩ ↦ hI⟩
        have hpart_card : #DomP = #(H_good.biUnion (fun J ↦ DomP.filter fun I ↦ witMap I = J)) :=
          congrArg Finset.card hpart
        calc N.choose p_tilde = #DomP := hDomP_card.symm
          _ = #(H_good.biUnion (fun J ↦ DomP.filter fun I ↦ witMap I = J)) := hpart_card
          _ ≤ ∑ J ∈ H_good, #(DomP.filter fun I ↦ witMap I = J) := Finset.card_biUnion_le
          _ ≤ ∑ _J ∈ H_good, (N - (d + 1)).choose (p_tilde - (d + 1)) :=
              Finset.sum_le_sum hfiber_le
          _ = #H_good * (N - (d + 1)).choose (p_tilde - (d + 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
      have hgood_lb : α * (N.choose (d + 1) : ℝ) ≤
          (Set.ncard {I : Finset (Fin N) |
            I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F_tilde i)} : ℝ) := by
        have hset_eq : (H_good : Set (Finset (Fin N))) =
            {I : Finset (Fin N) | I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F_tilde i)} := by
          ext I; simp [H_good, Finset.mem_powersetCard]
        rw [← hset_eq, Set.ncard_coe_finset]
        have hbinom : N.choose p_tilde * p_tilde.choose (d + 1) =
            N.choose (d + 1) * (N - (d + 1)).choose (p_tilde - (d + 1)) :=
          Nat.choose_mul (n := N) (k := p_tilde) (s := d + 1) hp_tilde_ge
        have htail_pos : 0 < ((N - (d + 1)).choose (p_tilde - (d + 1)) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hN_small (d + 1))
        have hmul_nat : N.choose (d + 1) * (N - (d + 1)).choose (p_tilde - (d + 1)) ≤
            (#H_good * p_tilde.choose (d + 1)) * (N - (d + 1)).choose (p_tilde - (d + 1)) := by
          calc N.choose (d + 1) * (N - (d + 1)).choose (p_tilde - (d + 1))
              = N.choose p_tilde * p_tilde.choose (d + 1) := hbinom.symm
            _ ≤ (#H_good * (N - (d + 1)).choose (p_tilde - (d + 1))) * p_tilde.choose (d + 1) :=
                Nat.mul_le_mul_right _ hDomP_le
            _ = (#H_good * p_tilde.choose (d + 1)) * (N - (d + 1)).choose (p_tilde - (d + 1)) := by
                ring
        have hmul_r : (N.choose (d + 1) : ℝ) ≤ (#H_good : ℝ) * (p_tilde.choose (d + 1) : ℝ) := by
          have hcast : ((N.choose (d + 1) : ℝ) * ((N - (d + 1)).choose (p_tilde - (d + 1)) : ℝ)) ≤
              ((#H_good : ℝ) * (p_tilde.choose (d + 1) : ℝ)) *
                ((N - (d + 1)).choose (p_tilde - (d + 1)) : ℝ) := by
            exact_mod_cast hmul_nat
          exact le_of_mul_le_mul_right hcast htail_pos
        calc α * (N.choose (d + 1) : ℝ)
            ≤ (p_tilde.choose (d + 1) : ℝ)⁻¹ * (N.choose (d + 1) : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
          _ ≤ (p_tilde.choose (d + 1) : ℝ)⁻¹ * ((#H_good : ℝ) * (p_tilde.choose (d + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul_r (inv_nonneg.mpr hchoose_pos.le)
          _ = (#H_good : ℝ) := by
              rw [mul_comm (#H_good : ℝ), ← mul_assoc, inv_mul_cancel₀ hchoose_pos.ne', one_mul]
      obtain ⟨S, hS_card, hS_diam⟩ :=
        hQFH_α (hp_tilde_ge.trans hN_small) hF_tilde_conv hgood_lb
      obtain ⟨Seg_star, hSeg_star_mem, -⟩ :=
        exists_segment_subset_of_ediam_ge (convex_iInter₂ fun i _ ↦ hconv _ (hF_tilde_mem i))
          hv'_pos hS_diam
      have hS_le_D : (#S : ℝ) ≤ (D : ℝ) := by
        have hpart_S : S = (ℱ.filter fun C ↦ Seg_star ⊆ C).biUnion
            (fun C ↦ S.filter fun i ↦ F_tilde i = C) := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun hi ↦ ⟨F_tilde i, ⟨hF_tilde_mem i, ?_⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
          exact hSeg_star_mem.2.2.trans (iInter₂_subset i hi)
        have hfib_S : ∀ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C),
            #(S.filter fun i ↦ F_tilde i = C) ≤ m_tilde C := by
          intro C hC
          let injFib : (S.filter fun i ↦ F_tilde i = C) → Fin (m_tilde C) := fun i ↦ by
            have heq : (eSlot i.1).1.1 = C := (Finset.mem_filter.mp i.2).2
            exact cast (congrArg (fun X ↦ Fin (m_tilde X)) heq) (eSlot i.1).2
          have hinj : Function.Injective injFib := by
            intro i₁ i₂ hEq
            apply Subtype.ext
            apply eSlot.injective
            apply Sigma.ext
            · apply Subtype.ext
              exact ((Finset.mem_filter.mp i₁.2).2).trans ((Finset.mem_filter.mp i₂.2).2).symm
            · have h1 : injFib i₁ ≍ (eSlot i₁.1).2 := cast_heq _ _
              have h2 : injFib i₂ ≍ (eSlot i₂.1).2 := cast_heq _ _
              exact h1.symm.trans ((heq_of_eq hEq).trans h2)
          calc #(S.filter fun i ↦ F_tilde i = C)
              = Fintype.card (S.filter fun i ↦ F_tilde i = C) := (Fintype.card_coe _).symm
            _ ≤ Fintype.card (Fin (m_tilde C)) := Fintype.card_le_of_injective injFib hinj
            _ = m_tilde C := Fintype.card_fin _
        have hpart_S_card : #S = #((ℱ.filter fun C ↦ Seg_star ⊆ C).biUnion
            (fun C ↦ S.filter fun i ↦ F_tilde i = C)) :=
          congrArg Finset.card hpart_S
        have hS_nat : #S ≤ ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), m_tilde C := by
          calc #S = #((ℱ.filter fun C ↦ Seg_star ⊆ C).biUnion
                (fun C ↦ S.filter fun i ↦ F_tilde i = C)) := hpart_S_card
            _ ≤ ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), #(S.filter fun i ↦ F_tilde i = C) :=
                Finset.card_biUnion_le
            _ ≤ ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), m_tilde C := Finset.sum_le_sum hfib_S
        have hS_r : (#S : ℝ) ≤ (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), (m_rat C : ℝ) := by
          have hcast : (#S : ℝ) ≤ ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), (m_tilde C : ℝ) := by
            exact_mod_cast hS_nat
          calc (#S : ℝ) ≤ ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), (m_tilde C : ℝ) := hcast
            _ = (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), (m_rat C : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun C hC ↦ ?_
                rw [hm_rat_eq C (Finset.mem_filter.mp hC).1, mul_div_cancel₀ _ hD_r_pos.ne']
        have hpack_star := hm_valid.2.2 Seg_star ⟨hSeg_star_mem.1, hSeg_star_mem.2.1, subset_univ _⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter] at hpack_star
        calc (#S : ℝ) ≤ (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ Seg_star ⊆ C), (m_rat C : ℝ) := hS_r
          _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hpack_star hD_r_pos.le
          _ = (D : ℝ) := mul_one _
      have hnu_le_inv : diamQuantFracMatchingNumber v ℱ ≤ 1 / β := by
        have hmul : (D : ℝ) * (β * diamQuantFracMatchingNumber v ℱ) ≤ (D : ℝ) * 1 := by
          calc (D : ℝ) * (β * diamQuantFracMatchingNumber v ℱ)
              = β * ((D : ℝ) * diamQuantFracMatchingNumber v ℱ) := by ring
            _ = β * (N : ℝ) := by rw [hN_eq]
            _ ≤ (#S : ℝ) := hS_card
            _ ≤ (D : ℝ) := hS_le_D
            _ = (D : ℝ) * 1 := (mul_one _).symm
        have h1 : β * diamQuantFracMatchingNumber v ℱ ≤ 1 := le_of_mul_le_mul_left hmul hD_r_pos
        exact (le_div_iff₀' hβ_pos).mpr h1
      calc diamQuantFracMatchingNumber v ℱ ≤ 1 / β := hnu_le_inv
        _ < 1 / β + 1 := lt_add_one _
        _ ≤ h := le_max_right _ _

/-- **Quantitative `(p, d + 1)`-theorem for diameter (Theorem 1.5 / `thm:diamter_pq`).**
For every `1 ≤ d`, there exists `v > 0`, and for every `p ≥ d + 1`, there exists `r : ℕ` such
that for every finite family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)`, each of extended
diameter at least `1`, if among any `p` members of `ℱ` there exist `d + 1` whose intersection has
extended diameter at least `1`, then `ℱ` admits a quantitative diameter `v`-transversal `T` of
size at most `r` (a family of at most `r` convex sets of extended diameter at least
`ENNReal.ofReal v` such that every `C ∈ ℱ` contains at least one member of `T`). -/
theorem quantitative_diameter_pq {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ r : ℕ,
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, 1 ≤ Metric.ediam C) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ 1 ≤ Metric.ediam (⋂ C ∈ Q_sub, C)) →
            ∃ T : Finset (Set (EuclideanSpace ℝ (Fin d))),
              #T ≤ r ∧ IsDiamQuantTransversal v ℱ T := by
  classical
  obtain ⟨v₀, hv₀_pos, hv₀_le_half, hBddTau⟩ := diamQuantFracTransversalNumber_lt_of_pq_inter hd
  obtain ⟨fNet, hfNet⟩ := Convex.exists_weak_eps_net_diameter hd
  let v : ℝ := v₀ / (2 * Real.sqrt d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_pos : 0 < v := by positivity
  refine ⟨v, hv_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨h, hh_pos, hTau_lt⟩ := hBddTau hp
  let h₁ : ℝ := max h 1
  have hh₁_pos : 0 < h₁ := lt_of_lt_of_le zero_lt_one (le_max_right h 1)
  have hε_mem : (1 / h₁) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hh₁_pos, (div_le_one hh₁_pos).mpr (le_max_right h 1)⟩
  refine ⟨fNet (1 / h₁), fun ℱ hconv hdiam1 hpq ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · exact ⟨∅, by simp, ⟨by simp, by simp⟩⟩
  · have htau_lt_h₁ : diamQuantFracTransversalNumber v₀ ℱ < h₁ :=
      (hTau_lt ℱ hconv hdiam1 hpq).trans_le (le_max_left h 1)
    have hSv : ∀ C ∈ ℱ, (segmentsOfDiam v₀ C).Nonempty := fun C hC ↦ by
      have h1 : ENNReal.ofReal 1 ≤ Metric.ediam C := by simpa using hdiam1 C hC
      obtain ⟨S₁, hS₁, -⟩ := exists_segment_subset_of_ediam_ge (hconv C hC) zero_lt_one h1
      obtain ⟨S₂, hS₂_sub, hS₂_seg, hS₂_diam⟩ :=
        exists_segment_shrink_of_le hS₁.1 hv₀_pos (by linarith) hS₁.2.1
      exact ⟨S₂, hS₂_seg, hS₂_diam, hS₂_sub.trans hS₁.2.2⟩
    have hTrans_ne : {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsDiamQuantFracTransversal v₀ ℱ φ ∧ t = φ.sum (fun _ w ↦ w)}.Nonempty := by
      choose S_pick hS_pick using hSv
      let supp : Finset (Set (EuclideanSpace ℝ (Fin d))) := ℱ.attach.image fun C ↦ S_pick C.1 C.2
      let φ₀ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
        Finsupp.onFinset supp (fun S ↦ if S ∈ supp then 1 else 0)
          (fun a ha ↦ by by_contra hnot; simp [hnot] at ha)
      have hφ₀_apply (S : Set (EuclideanSpace ℝ (Fin d))) :
          φ₀ S = if S ∈ supp then 1 else 0 :=
        Finsupp.onFinset_apply
      refine ⟨φ₀.sum (fun _ w ↦ w), φ₀, ⟨?_, ?_, ?_⟩, rfl⟩
      · intro S hS
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hφ₀_apply] at hS
        have hSsupp : S ∈ supp := by by_contra hnot; simp [hnot] at hS
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hSsupp
        have hmem := hS_pick C.1 C.2
        exact ⟨hmem.1, hmem.2.1, subset_univ _⟩
      · intro S
        rw [hφ₀_apply]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro C hC
        simp only [Set.indicator_apply]
        have hSC_supp : S_pick C hC ∈ supp :=
          Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩
        have hSC_mem : S_pick C hC ∈ segmentsOfDiam v₀ C := hS_pick C hC
        have hSC_supp_mem : S_pick C hC ∈ φ₀.support := by
          rw [Finsupp.mem_support_iff, hφ₀_apply]
          simp [hSC_supp]
        simp only [Finsupp.sum]
        calc (1 : ℝ) = (fun S ↦ if S ∈ segmentsOfDiam v₀ C then φ₀ S else 0) (S_pick C hC) := by
              simp [hSC_mem, hφ₀_apply, hSC_supp]
          _ ≤ ∑ S ∈ φ₀.support, (fun S ↦ if S ∈ segmentsOfDiam v₀ C then φ₀ S else 0) S :=
              Finset.single_le_sum (f := fun S ↦ if S ∈ segmentsOfDiam v₀ C then φ₀ S else 0)
                (fun S _ ↦ by
                  split_ifs
                  · rw [hφ₀_apply]; split_ifs <;> norm_num
                  · exact le_rfl)
                hSC_supp_mem
    obtain ⟨_, ⟨φ, hφ_valid, rfl⟩, hφ_lt⟩ := exists_lt_of_csInf_lt hTrans_ne htau_lt_h₁
    set W : ℝ := φ.sum (fun _ w ↦ w)
    have hW_ge1 : 1 ≤ W := by
      obtain ⟨C₀, hC₀⟩ := hℱ_ne
      have hcov0 := hφ_valid.2.2 C₀ hC₀
      simp only [Set.indicator_apply] at hcov0
      calc (1 : ℝ) ≤ φ.sum (fun S w ↦ if S ∈ segmentsOfDiam v₀ C₀ then w else 0) := hcov0
        _ ≤ φ.sum (fun _ w ↦ w) := by
            simp only [Finsupp.sum]
            refine Finset.sum_le_sum fun S _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact (hφ_valid.2.1 S).1
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge1
    let w : Set (EuclideanSpace ℝ (Fin d)) → ℝ := fun S ↦ φ S / W
    have hw_nonneg : ∀ S ∈ φ.support, 0 ≤ w S :=
      fun S _ ↦ div_nonneg (hφ_valid.2.1 S).1 hW_pos.le
    have hw_sum1 : ∑ S ∈ φ.support, w S = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div]
      exact div_self hW_pos.ne'
    have hw_heavy : ∀ C ∈ ℱ, 1 / h₁ ≤ ∑ S ∈ φ.support, {S' | S' ⊆ C}.indicator w S := by
      intro C hC
      have hsum_eq : (∑ S ∈ φ.support, {S' | S' ⊆ C}.indicator w S) =
          (φ.sum (fun S u ↦ if S ∈ segmentsOfDiam v₀ C then u else 0)) / W := by
        simp only [Finsupp.sum, w, Finset.sum_div]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hS_univ : S ∈ segmentsOfDiam v₀ Set.univ := hφ_valid.1 (Finset.mem_coe.mpr hS)
        have hiff : S ∈ segmentsOfDiam v₀ C ↔ S ⊆ C :=
          ⟨fun h ↦ h.2.2, fun h ↦ ⟨hS_univ.1, hS_univ.2.1, h⟩⟩
        by_cases hSC : S ⊆ C
        · have hSC' : S ∈ segmentsOfDiam v₀ C := hiff.mpr hSC
          simp [Set.indicator, hSC, hSC']
        · have hSC' : S ∉ segmentsOfDiam v₀ C := fun h ↦ hSC (hiff.mp h)
          simp [Set.indicator, hSC, hSC']
      rw [hsum_eq]
      calc 1 / h₁ ≤ 1 / W := one_div_le_one_div_of_le hW_pos hφ_lt.le
        _ ≤ (φ.sum (fun S u ↦ if S ∈ segmentsOfDiam v₀ C then u else 0)) / W :=
            div_le_div_of_nonneg_right (hφ_valid.2.2 C hC) hW_pos.le
    obtain ⟨T_net, hT_card, hT_diam, hT_hit⟩ :=
      hfNet hv₀_pos ℱ φ.support hconv
        (fun S hS ↦ by
          have hSeg := hφ_valid.1 (Finset.mem_coe.mpr hS)
          obtain ⟨a, b, rfl⟩ := hSeg.1
          exact ⟨convex_segment a b, hSeg.2.1.ge⟩)
        hε_mem w hw_nonneg hw_sum1 hw_heavy
    exact ⟨T_net, hT_card, ⟨hT_diam, hT_hit⟩⟩

/-- **Quantitative `(p, d + 1)`-theorem for diameter (existential `v`, Theorem 1.5).** -/
theorem exists_quantitative_diameter_pq {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ r : ℕ,
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, 1 ≤ Metric.ediam C) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ 1 ≤ Metric.ediam (⋂ C ∈ Q_sub, C)) →
            ∃ T : Finset (Set (EuclideanSpace ℝ (Fin d))),
              #T ≤ r ∧ IsDiamQuantTransversal v ℱ T :=
  quantitative_diameter_pq hd

end Papers.arxiv_2402_12268

end
