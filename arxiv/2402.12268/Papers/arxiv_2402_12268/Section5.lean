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
public import Papers.arxiv_2402_12268.Section4

import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.Analysis.Convex.Measure

/-!
# Section 5: Quantitative `(p, d + 1)`-Theorems for Volume

This module formalizes Section 5 of Nóra Frankl, Attila Jung, and István Tomon,
*The quantitative fractional Helly theorem* (`arXiv:2402.12268`), inside
`namespace Papers.arxiv_2402_12268`:

1. **Quantitative `v`-transversals, fractional `v`-transversals (`τ*_v`), and fractional
   `v`-matchings (`ν*_v`)** (`ellipsoidsOfVolume`, `IsQuantTransversal`,
   `IsQuantFracTransversal`, `quantFracTransversalNumber`, `IsQuantFracMatching`,
   `quantFracMatchingNumber`): definitions matching Section 1.1 and Section 5 of the paper.
2. **LP strong duality and rational optimal `v`-matchings**
   (`quantFracMatchingNumber_eq_quantFracTransversalNumber`,
   `exists_rational_optimal_quantFracMatching`): reducing `E_v(ℝ^d)` to a finite family of
   incidence-pattern representatives and applying strong LP duality over `ℚ`
   (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`) proves
   `ν*_v(𝒞) = τ*_v(𝒞)` and yields a rational optimal quantitative fractional `v`-matching
   `m(C) = m̃(C) / D`.
3. **Bounded `v`-transversal lemma** (`quantFracTransversalNumber_lt_of_pq_inter_ellipsoid`,
   Lemma 5.2 / `lemma:boundedvtransversal`): expanding `ℱ` into the multiset `ℱ̃` of size
   `N = D · ν*_v(ℱ)`, verifying the `(p̃, d + 1)` condition for `p̃ = d(p - 1) + 1`, applying
   Theorem 1.2 (`quantitative_fractional_helly_succ`) and John's inscribed-ellipsoid bound
   (`exists_isEllipsoid_subset_of_isConvexBody_volume_ge`), and bounding `τ*_v(ℱ) ≤ 1 / β`.
4. **Quantitative `(p, d + 1)`-theorem** (`quantitative_pq_ellipsoid`, `quantitative_pq_volume`,
   Theorem 1.3 / `thm:pqsmallp`): combining `quantFracTransversalNumber_lt_of_pq_inter_ellipsoid`
   with the Jung–Naszódi quantitative weak `ε`-net theorem for ellipsoids
   (`Convex.exists_weak_eps_net_ellipsoid`).

## Main declarations

- `Papers.arxiv_2402_12268.ellipsoidsOfVolume`,
  `Papers.arxiv_2402_12268.ellipsoidsOfVolume_def`,
  `Papers.arxiv_2402_12268.mem_ellipsoidsOfVolume_iff`
- `Papers.arxiv_2402_12268.IsQuantTransversal`,
  `Papers.arxiv_2402_12268.IsQuantFracTransversal`,
  `Papers.arxiv_2402_12268.quantFracTransversalNumber`,
  `Papers.arxiv_2402_12268.IsQuantFracMatching`,
  `Papers.arxiv_2402_12268.quantFracMatchingNumber`
- `Papers.arxiv_2402_12268.quantFracMatchingNumber_eq_quantFracTransversalNumber`,
  `Papers.arxiv_2402_12268.exists_rational_optimal_quantFracMatching`
- `Papers.arxiv_2402_12268.quantFracTransversalNumber_lt_of_pq_inter_ellipsoid`
- `Papers.arxiv_2402_12268.quantitative_pq_ellipsoid`,
  `Papers.arxiv_2402_12268.quantitative_pq_volume`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 5:
- Quantitative `v`-transversal (line 101): `IsQuantTransversal`.
- Definition of `E_v(S)`, quantitative fractional `v`-transversal, and `τ*_v(𝒞)`
  (lines 278–282): `ellipsoidsOfVolume`, `IsQuantFracTransversal`, `quantFracTransversalNumber`.
- Quantitative fractional `v`-matching and `ν*_v(𝒞)` (lines 291–293): `IsQuantFracMatching`,
  `quantFracMatchingNumber`.
- LP strong duality and rational optimal matching (lines 293–300):
  `quantFracMatchingNumber_eq_quantFracTransversalNumber`,
  `exists_rational_optimal_quantFracMatching`.
- Lemma 5.2 (`lemma:boundedvtransversal`, lines 286–313):
  `quantFracTransversalNumber_lt_of_pq_inter_ellipsoid`.
- Theorem 1.3 (`thm:pqsmallp`, lines 104–106 and 315–317):
  `quantitative_pq_ellipsoid`, `quantitative_pq_volume`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter LinearProgramming MeasureTheory Metric Set Topology
open scoped ENNReal Finset Matrix Pointwise

/-! ### 1. Quantitative `v`-Transversals, Fractional `v`-Transversals, and `v`-Matchings -/

/-- For `S ⊆ EuclideanSpace ℝ (Fin d)` and `v : ℝ`, `ellipsoidsOfVolume v S` (`E_v(S)`) is the set
of ellipsoids `E ⊆ S` with `volume E = ENNReal.ofReal v`. -/
def ellipsoidsOfVolume {d : ℕ} (v : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {E | IsEllipsoid E ∧ volume E = ENNReal.ofReal v ∧ E ⊆ S}

/-- Definitional unfolding of `ellipsoidsOfVolume`. -/
theorem ellipsoidsOfVolume_def {d : ℕ} (v : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    ellipsoidsOfVolume v S = {E | IsEllipsoid E ∧ volume E = ENNReal.ofReal v ∧ E ⊆ S} :=
  rfl

/-- Membership characterization for `ellipsoidsOfVolume`. -/
@[simp, grind =]
theorem mem_ellipsoidsOfVolume_iff {d : ℕ} {v : ℝ} {S E : Set (EuclideanSpace ℝ (Fin d))} :
    E ∈ ellipsoidsOfVolume v S ↔ IsEllipsoid E ∧ volume E = ENNReal.ofReal v ∧ E ⊆ S :=
  Iff.rfl

/-- Every ellipsoid of positive volume `0 < v` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is a convex
body (`IsConvexBody E`). -/
theorem isConvexBody_of_mem_ellipsoidsOfVolume {d : ℕ} {v : ℝ} (hv : 0 < v)
    {S E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ∈ ellipsoidsOfVolume v S) :
    IsConvexBody E := by
  have hcomp : IsCompact E := by
    obtain ⟨e, rfl⟩ := isEllipsoid_iff.mp hE.1
    exact (isCompact_closedBall 0 1).image e.continuous_of_finiteDimensional
  refine ⟨hE.1.convex, hcomp, ?_⟩
  rw [← Convex.addHaar_pos_iff_interior_nonempty hE.1.convex (μ := volume), hE.2.1]
  exact ENNReal.ofReal_pos.mpr hv

/-- A finite family `T` of convex bodies of volume `v` is a *quantitative `v`-transversal* of
`𝒞` if every `C ∈ 𝒞` contains at least one member of `T`. -/
def IsQuantTransversal {d : ℕ} (v : ℝ)
    (𝒞 T : Finset (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ E ∈ T, IsConvexBody E ∧ volume E = ENNReal.ofReal v) ∧
  ∀ C ∈ 𝒞, ∃ E ∈ T, E ⊆ C

/-- Definitional unfolding of `IsQuantTransversal`. -/
theorem isQuantTransversal_def {d : ℕ} (v : ℝ)
    (𝒞 T : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    IsQuantTransversal v 𝒞 T =
      ((∀ E ∈ T, IsConvexBody E ∧ volume E = ENNReal.ofReal v) ∧
       ∀ C ∈ 𝒞, ∃ E ∈ T, E ⊆ C) :=
  rfl

/-- Characterization of `IsQuantTransversal`. -/
@[simp, grind =]
theorem isQuantTransversal_iff {d : ℕ} {v : ℝ}
    {𝒞 T : Finset (Set (EuclideanSpace ℝ (Fin d)))} :
    IsQuantTransversal v 𝒞 T ↔
      (∀ E ∈ T, IsConvexBody E ∧ volume E = ENNReal.ofReal v) ∧
      ∀ C ∈ 𝒞, ∃ E ∈ T, E ⊆ C :=
  Iff.rfl

/-- A finitely supported function `φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ` is a
*quantitative fractional `v`-transversal* for `𝒞` if `φ` is supported on
`ellipsoidsOfVolume v univ`, takes values in `[0, 1]`, and satisfies
`1 ≤ ∑_{E ∈ E_v(C)} φ(E)` for every `C ∈ 𝒞`. -/
def IsQuantFracTransversal {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ) : Prop :=
  ((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ellipsoidsOfVolume v Set.univ) ∧
  (∀ E, φ E ∈ Set.Icc (0 : ℝ) 1) ∧
  ∀ C ∈ 𝒞, 1 ≤ φ.sum (fun E w ↦ Set.indicator (ellipsoidsOfVolume v C) (fun _ ↦ w) E)

/-- Definitional unfolding of `IsQuantFracTransversal`. -/
theorem isQuantFracTransversal_def {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ) :
    IsQuantFracTransversal v 𝒞 φ =
      (((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ellipsoidsOfVolume v Set.univ) ∧
       (∀ E, φ E ∈ Set.Icc (0 : ℝ) 1) ∧
       ∀ C ∈ 𝒞, 1 ≤ φ.sum (fun E w ↦ Set.indicator (ellipsoidsOfVolume v C) (fun _ ↦ w) E)) :=
  rfl

/-- Characterization of `IsQuantFracTransversal`. -/
@[simp, grind =]
theorem isQuantFracTransversal_iff {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ} :
    IsQuantFracTransversal v 𝒞 φ ↔
      ((φ.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ellipsoidsOfVolume v Set.univ) ∧
      (∀ E, φ E ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ C ∈ 𝒞, 1 ≤ φ.sum (fun E w ↦ Set.indicator (ellipsoidsOfVolume v C) (fun _ ↦ w) E) :=
  Iff.rfl

/-- The *quantitative fractional `v`-transversal number* `τ*_v(𝒞)` is the infimum of
`∑_{E ∈ E_v(ℝ^d)} φ(E)` over all quantitative fractional `v`-transversals `φ` of `𝒞`. -/
noncomputable def quantFracTransversalNumber {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sInf {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
    IsQuantFracTransversal v 𝒞 φ ∧ t = φ.sum (fun _ w ↦ w)}

/-- Definitional unfolding of `quantFracTransversalNumber`. -/
theorem quantFracTransversalNumber_def {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    quantFracTransversalNumber v 𝒞 =
      sInf {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsQuantFracTransversal v 𝒞 φ ∧ t = φ.sum (fun _ w ↦ w)} :=
  rfl

/-- A function `m : Set (EuclideanSpace ℝ (Fin d)) → ℝ` is a *quantitative fractional `v`-matching*
for `𝒞` if `m C ∈ [0, 1]` for all `C ∈ 𝒞` (and `m C = 0` outside `𝒞`) and
`∑_{C ∈ 𝒞 : E ⊆ C} m(C) ≤ 1` for every `E ∈ ellipsoidsOfVolume v univ`. -/
def IsQuantFracMatching {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (m : Set (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  (∀ C ∈ 𝒞, m C ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ C ∉ 𝒞, m C = 0) ∧
  ∀ E ∈ ellipsoidsOfVolume v Set.univ,
    (∑ C ∈ 𝒞, Set.indicator {C' | E ⊆ C'} m C) ≤ 1

/-- Definitional unfolding of `IsQuantFracMatching`. -/
theorem isQuantFracMatching_def {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (m : Set (EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsQuantFracMatching v 𝒞 m =
      ((∀ C ∈ 𝒞, m C ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ C ∉ 𝒞, m C = 0) ∧
       ∀ E ∈ ellipsoidsOfVolume v Set.univ,
         (∑ C ∈ 𝒞, Set.indicator {C' | E ⊆ C'} m C) ≤ 1) :=
  rfl

/-- Characterization of `IsQuantFracMatching`. -/
@[simp, grind =]
theorem isQuantFracMatching_iff {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ} :
    IsQuantFracMatching v 𝒞 m ↔
      (∀ C ∈ 𝒞, m C ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ C ∉ 𝒞, m C = 0) ∧
      ∀ E ∈ ellipsoidsOfVolume v Set.univ,
        (∑ C ∈ 𝒞, Set.indicator {C' | E ⊆ C'} m C) ≤ 1 :=
  Iff.rfl

/-- The *quantitative fractional `v`-matching number* `ν*_v(𝒞)` is the supremum of
`∑_{C ∈ 𝒞} m(C)` over all quantitative fractional `v`-matchings `m` of `𝒞`. -/
noncomputable def quantFracMatchingNumber {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sSup {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
    IsQuantFracMatching v 𝒞 m ∧ t = ∑ C ∈ 𝒞, m C}

/-- Definitional unfolding of `quantFracMatchingNumber`. -/
theorem quantFracMatchingNumber_def {d : ℕ} (v : ℝ)
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    quantFracMatchingNumber v 𝒞 =
      sSup {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
        IsQuantFracMatching v 𝒞 m ∧ t = ∑ C ∈ 𝒞, m C} :=
  rfl

/-! ### 2. LP Weak and Strong Duality and Rational Optimal `v`-Matchings -/

/-- Weak duality: for any quantitative fractional `v`-matching `m` and quantitative fractional
`v`-transversal `φ` of `𝒞`, `∑_{C ∈ 𝒞} m(C) ≤ ∑_{E ∈ E_v(ℝ^d)} φ(E)`. -/
theorem quantFracMatching_sum_le_quantFracTransversal_sum {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ}
    (hm : IsQuantFracMatching v 𝒞 m) (hφ : IsQuantFracTransversal v 𝒞 φ) :
    (∑ C ∈ 𝒞, m C) ≤ φ.sum (fun _ w ↦ w) := by
  classical
  have h1 : (∑ C ∈ 𝒞, m C) ≤
      ∑ C ∈ 𝒞, m C * φ.sum (fun E w ↦ if E ∈ ellipsoidsOfVolume v C then w else 0) := by
    refine Finset.sum_le_sum fun C hC ↦ ?_
    have hcov := hφ.2.2 C hC
    simp only [Set.indicator_apply] at hcov
    calc m C = m C * 1 := (mul_one _).symm
      _ ≤ m C * φ.sum (fun E w ↦ if E ∈ ellipsoidsOfVolume v C then w else 0) :=
          mul_le_mul_of_nonneg_left hcov (hm.1 C hC).1
  have h2 : (∑ C ∈ 𝒞, m C * φ.sum (fun E w ↦ if E ∈ ellipsoidsOfVolume v C then w else 0)) =
      ∑ E ∈ φ.support, φ E * (∑ C ∈ 𝒞.filter (fun C ↦ E ⊆ C), m C) := by
    simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E hE ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    have hE_univ : E ∈ ellipsoidsOfVolume v Set.univ := hφ.1 (Finset.mem_coe.mpr hE)
    have hiff : E ∈ ellipsoidsOfVolume v C ↔ E ⊆ C :=
      ⟨fun h ↦ h.2.2, fun h ↦ ⟨hE_univ.1, hE_univ.2.1, h⟩⟩
    by_cases hEC : E ⊆ C
    · have hEC' : E ∈ ellipsoidsOfVolume v C := hiff.mpr hEC
      simp [hEC, hEC', mul_comm]
    · have hEC' : E ∉ ellipsoidsOfVolume v C := fun h ↦ hEC (hiff.mp h)
      simp [hEC, hEC']
  have h3 : (∑ E ∈ φ.support, φ E * (∑ C ∈ 𝒞.filter (fun C ↦ E ⊆ C), m C)) ≤
      φ.sum (fun _ w ↦ w) := by
    simp only [Finsupp.sum]
    refine Finset.sum_le_sum fun E hE ↦ ?_
    have hE_univ : E ∈ ellipsoidsOfVolume v Set.univ := hφ.1 (Finset.mem_coe.mpr hE)
    have hpack := hm.2.2 E hE_univ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter] at hpack
    calc φ E * (∑ C ∈ 𝒞.filter (fun C ↦ E ⊆ C), m C)
        ≤ φ E * 1 := mul_le_mul_of_nonneg_left hpack (hφ.2.1 E).1
      _ = φ E := mul_one _
  exact h1.trans (h2.trans_le h3)

/-- **LP strong duality and rational optimal quantitative fractional `v`-matching.**
Whenever every member of `𝒞` contains at least one ellipsoid of volume `v`, we have
`ν*_v(𝒞) = τ*_v(𝒞)` and there exists a rational-valued quantitative fractional `v`-matching
`m_rat : 𝒞 → ℚ` achieving `ν*_v(𝒞)`. -/
theorem exists_rational_optimal_quantFracMatching {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hnonempty : ∀ C ∈ 𝒞, (ellipsoidsOfVolume v C).Nonempty) :
    quantFracMatchingNumber v 𝒞 = quantFracTransversalNumber v 𝒞 ∧
    ∃ m_rat : Set (EuclideanSpace ℝ (Fin d)) → ℚ,
      IsQuantFracMatching v 𝒞 (fun C ↦ (m_rat C : ℝ)) ∧
      (∑ C ∈ 𝒞, (m_rat C : ℝ)) = quantFracMatchingNumber v 𝒞 := by
  classical
  let P_sub : Finset (Finset (Set (EuclideanSpace ℝ (Fin d)))) :=
    𝒞.powerset.filter fun S ↦ ∃ E ∈ ellipsoidsOfVolume v Set.univ,
      𝒞.filter (fun C ↦ E ⊆ C) = S
  have hex_rep : ∀ S : P_sub, ∃ E ∈ ellipsoidsOfVolume v Set.univ,
      𝒞.filter (fun C ↦ E ⊆ C) = S.1 :=
    fun S ↦ (Finset.mem_filter.mp S.2).2
  choose rep hrep_univ hrep_pat using hex_rep
  have hrep_inj : Function.Injective rep := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    rw [← hrep_pat S₁, ← hrep_pat S₂, hEq]
  let A : Matrix 𝒞 P_sub ℚ := Matrix.of fun C S ↦ if C.1 ∈ S.1 then (1 : ℚ) else 0
  let b : 𝒞 → ℚ := fun _ ↦ 1
  let c : P_sub → ℚ := fun _ ↦ 1
  have hPrimalFeas : IsIneqPrimalFeasible A b (fun _ : P_sub ↦ (1 : ℚ)) := by
    refine ⟨fun C ↦ ?_, fun _ ↦ zero_le_one⟩
    obtain ⟨E_C, hEC⟩ := hnonempty C.1 C.2
    let S_C : Finset (Set (EuclideanSpace ℝ (Fin d))) := 𝒞.filter (fun D ↦ E_C ⊆ D)
    have hSC_mem : S_C ∈ P_sub := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
       E_C, ⟨hEC.1, hEC.2.1, subset_univ _⟩, rfl⟩
    have hC_in_SC : C.1 ∈ S_C := Finset.mem_filter.mpr ⟨C.2, hEC.2.2⟩
    have h1_le : (1 : ℚ) ≤ ∑ S : P_sub, A C S * 1 := by
      calc (1 : ℚ) = (fun S : P_sub ↦ A C S * 1) ⟨S_C, hSC_mem⟩ := by simp [A, hC_in_SC]
        _ ≤ ∑ S : P_sub, (fun S : P_sub ↦ A C S * 1) S :=
            Finset.single_le_sum (f := fun S : P_sub ↦ A C S * 1)
              (fun S _ ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> norm_num)
              (Finset.mem_univ (⟨S_C, hSC_mem⟩ : P_sub))
    simpa [b, Matrix.mulVec, dotProduct] using h1_le
  have hDualFeas : IsIneqDualFeasible A c (fun _ : 𝒞 ↦ (0 : ℚ)) :=
    ⟨fun S ↦ by simp [c, Matrix.mulVec, dotProduct], fun _ ↦ le_rfl⟩
  obtain ⟨x_opt, y_opt, hx_opt, hy_opt, hgap⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible ⟨_, hPrimalFeas⟩ ⟨_, hDualFeas⟩
  let x_cap : P_sub → ℚ := fun S ↦ min (x_opt S) 1
  have hx_cap_feas : IsIneqPrimalFeasible A b x_cap := by
    refine ⟨fun C ↦ ?_, fun S ↦ le_min (hx_opt.1.2 S) zero_le_one⟩
    by_cases hex1 : ∃ S : P_sub, C.1 ∈ S.1 ∧ 1 ≤ x_opt S
    · obtain ⟨S₀, hCS₀, hxS₀⟩ := hex1
      have h1_le : (1 : ℚ) ≤ ∑ S : P_sub, A C S * x_cap S := by
        calc (1 : ℚ) = (fun S : P_sub ↦ A C S * x_cap S) S₀ := by
              simp [A, hCS₀, x_cap, min_eq_right hxS₀]
          _ ≤ ∑ S : P_sub, (fun S : P_sub ↦ A C S * x_cap S) S :=
              Finset.single_le_sum (f := fun S : P_sub ↦ A C S * x_cap S)
                (fun S _ ↦ mul_nonneg
                  (by simp only [A, Matrix.of_apply]; split_ifs <;> norm_num)
                  (le_min (hx_opt.1.2 S) zero_le_one))
                (Finset.mem_univ S₀)
      simpa [b, Matrix.mulVec, dotProduct] using h1_le
    · push Not at hex1
      have hsame : (A *ᵥ x_cap) C = (A *ᵥ x_opt) C := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [A, Matrix.of_apply]
        split_ifs with hCS
        · simp [x_cap, min_eq_left (hex1 S hCS).le]
        · simp
      rw [hsame]
      exact hx_opt.1.1 C
  let suppRep : Finset (Set (EuclideanSpace ℝ (Fin d))) := Finset.univ.image rep
  let φ_opt : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
    Finsupp.onFinset suppRep
      (fun E ↦ if E ∈ suppRep then ∑ S : P_sub, if rep S = E then (x_cap S : ℝ) else 0 else 0)
      (fun a ha ↦ by by_contra hnot; simp [hnot] at ha)
  have hφ_apply (S : P_sub) : φ_opt (rep S) = (x_cap S : ℝ) := by
    have hmem : rep S ∈ suppRep := Finset.mem_image_of_mem _ (Finset.mem_univ S)
    rw [Finsupp.onFinset_apply]
    simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single S]
    · simp
    · intro S' _ hne
      have hne_rep : rep S' ≠ rep S := fun h ↦ hne (hrep_inj h)
      simp [hne_rep]
    · intro hnot; exact absurd (Finset.mem_univ S) hnot
  have hφ_supp : (φ_opt.support : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆
      ellipsoidsOfVolume v Set.univ := by
    intro E hE
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hE
    have hmem : E ∈ suppRep := by by_contra hnot; simp [hnot] at hE
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hrep_univ S
  have hφ_opt_valid : IsQuantFracTransversal v 𝒞 φ_opt := by
    refine ⟨hφ_supp, fun E ↦ ?_, fun C hC ↦ ?_⟩
    · by_cases hexS : ∃ S : P_sub, rep S = E
      · obtain ⟨S, rfl⟩ := hexS
        rw [hφ_apply S]
        exact ⟨by exact_mod_cast le_min (hx_opt.1.2 S) zero_le_one,
          by exact_mod_cast min_le_right (x_opt S) 1⟩
      · have hnot : E ∉ suppRep := by
          intro hmem
          obtain ⟨S, _, hSE⟩ := Finset.mem_image.mp hmem
          exact hexS ⟨S, hSE⟩
        rw [Finsupp.onFinset_apply]
        simp [hnot]
    · simp only [Set.indicator_apply]
      have hsum_eq : φ_opt.sum (fun E w ↦ if E ∈ ellipsoidsOfVolume v C then w else 0) =
          ∑ S : P_sub, if C ∈ S.1 then (x_cap S : ℝ) else 0 := by
        have h1 : ∀ S : P_sub, (if rep S ∈ ellipsoidsOfVolume v C then (x_cap S : ℝ) else 0) =
            if C ∈ S.1 then (x_cap S : ℝ) else 0 := fun S ↦ by
          have hiff : rep S ∈ ellipsoidsOfVolume v C ↔ C ∈ S.1 := by
            rw [← hrep_pat S, Finset.mem_filter]
            exact ⟨fun h ↦ ⟨hC, h.2.2⟩, fun h ↦ ⟨(hrep_univ S).1, (hrep_univ S).2.1, h.2⟩⟩
          by_cases hCS : C ∈ S.1
          · have hCS' : rep S ∈ ellipsoidsOfVolume v C := hiff.mpr hCS
            simp [hCS, hCS']
          · have hCS' : rep S ∉ ellipsoidsOfVolume v C := fun h ↦ hCS (hiff.mp h)
            simp [hCS, hCS']
        rw [Finsupp.sum_of_support_subset φ_opt
          (s := suppRep)
          (fun E hE ↦ by
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hE
            by_contra hnot; simp [hnot] at hE)
          (fun E w ↦ if E ∈ ellipsoidsOfVolume v C then w else 0)
          (fun _ _ ↦ by simp)]
        rw [Finset.sum_image (fun S₁ _ S₂ _ h ↦ hrep_inj h)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [hφ_apply S, h1 S]
      rw [hsum_eq]
      have hfeasC := hx_cap_feas.1 ⟨C, hC⟩
      simp only [b, A, Matrix.mulVec, dotProduct, Matrix.of_apply] at hfeasC
      have hfeasC_r : (1 : ℝ) ≤
          ∑ S : P_sub, ((if C ∈ S.1 then (1 : ℚ) else 0 : ℚ) : ℝ) * (x_cap S : ℝ) := by
        exact_mod_cast hfeasC
      convert hfeasC_r using 2 with S _
      split_ifs <;> simp
  have hφ_sum_le : φ_opt.sum (fun _ w ↦ w) ≤ (∑ C : 𝒞, (y_opt C : ℝ)) := by
    have hsum_eq : φ_opt.sum (fun _ w ↦ w) = ∑ S : P_sub, (x_cap S : ℝ) := by
      rw [Finsupp.sum_of_support_subset φ_opt
        (s := suppRep)
        (fun E hE ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hE
          by_contra hnot; simp [hnot] at hE)
        (fun _ w ↦ w)
        (fun _ _ ↦ rfl)]
      rw [Finset.sum_image (fun S₁ _ S₂ _ h ↦ hrep_inj h)]
      exact Finset.sum_congr rfl fun S _ ↦ hφ_apply S
    rw [hsum_eq]
    have hle_q : ∑ S : P_sub, x_cap S ≤ ∑ C : 𝒞, y_opt C := by
      calc ∑ S : P_sub, x_cap S ≤ ∑ S : P_sub, x_opt S :=
            Finset.sum_le_sum fun S _ ↦ min_le_left _ _
        _ = c ⬝ᵥ x_opt := by simp [c, dotProduct]
        _ = b ⬝ᵥ y_opt := hgap
        _ = ∑ C : 𝒞, y_opt C := by simp [b, dotProduct]
    exact_mod_cast hle_q
  let m_rat : Set (EuclideanSpace ℝ (Fin d)) → ℚ :=
    fun C ↦ if h : C ∈ 𝒞 then y_opt ⟨C, h⟩ else 0
  have hm_valid : IsQuantFracMatching v 𝒞 (fun C ↦ (m_rat C : ℝ)) := by
    refine ⟨fun C hC ↦ ?_, fun C hC ↦ by simp [m_rat, hC], fun E hE ↦ ?_⟩
    · dsimp only [m_rat]
      simp only [hC, ↓reduceDIte]
      refine ⟨by exact_mod_cast hy_opt.1.2 ⟨C, hC⟩, ?_⟩
      obtain ⟨E_C, hEC⟩ := hnonempty C hC
      obtain ⟨S_C, hSC_eq⟩ : ∃ S, S = 𝒞.filter (fun D ↦ E_C ⊆ D) := ⟨_, rfl⟩
      have hSC_mem : S_C ∈ P_sub := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hSC_eq ▸ Finset.filter_subset _ _),
         E_C, ⟨hEC.1, hEC.2.1, subset_univ _⟩, hSC_eq.symm⟩
      have hC_in_SC : C ∈ S_C := hSC_eq ▸ Finset.mem_filter.mpr ⟨hC, hEC.2.2⟩
      have hdual_SC := hy_opt.1.1 ⟨S_C, hSC_mem⟩
      simp only [c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply] at hdual_SC
      have hterm_le : (if C ∈ S_C then (1 : ℚ) else 0) * y_opt ⟨C, hC⟩ ≤
          ∑ D : 𝒞, (if D.1 ∈ S_C then (1 : ℚ) else 0) * y_opt D :=
        Finset.single_le_sum (f := fun D : 𝒞 ↦ (if D.1 ∈ S_C then (1 : ℚ) else 0) * y_opt D)
          (fun D _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hy_opt.1.2 D))
          (Finset.mem_univ (⟨C, hC⟩ : 𝒞))
      have hy_le1 : y_opt ⟨C, hC⟩ ≤ 1 := by
        have h1 : y_opt ⟨C, hC⟩ = (if C ∈ S_C then (1 : ℚ) else 0) * y_opt ⟨C, hC⟩ := by
          simp [hC_in_SC]
        linarith
      exact_mod_cast hy_le1
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
      let S_E : Finset (Set (EuclideanSpace ℝ (Fin d))) := 𝒞.filter (fun C ↦ E ⊆ C)
      have hSE_mem : S_E ∈ P_sub := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), E, hE, rfl⟩
      have hdual_SE := hy_opt.1.1 ⟨S_E, hSE_mem⟩
      simp only [c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply] at hdual_SE
      have hsum_eq : (∑ C ∈ 𝒞.filter (fun C ↦ E ⊆ C), (m_rat C : ℝ)) =
          ∑ D : 𝒞, ((if D.1 ∈ S_E then (1 : ℚ) else 0 : ℚ) : ℝ) * (y_opt D : ℝ) := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort 𝒞]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        dsimp only [m_rat, S_E]
        simp only [D.2, ↓reduceDIte]
        by_cases hED : E ⊆ D.1 <;> simp [hED]
      rw [hsum_eq]
      exact_mod_cast hdual_SE
  have hm_sum_eq : (∑ C ∈ 𝒞, (m_rat C : ℝ)) = ∑ C : 𝒞, (y_opt C : ℝ) := by
    rw [← Finset.sum_coe_sort 𝒞]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp [m_rat, C.2]
  have hweak_all : ∀ {m : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
      {φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ},
      IsQuantFracMatching v 𝒞 m → IsQuantFracTransversal v 𝒞 φ →
      (∑ C ∈ 𝒞, m C) ≤ φ.sum (fun _ w ↦ w) :=
    fun hm hφ ↦ quantFracMatching_sum_le_quantFracTransversal_sum hm hφ
  have hM_bdd : BddAbove {t : ℝ | ∃ m : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
      IsQuantFracMatching v 𝒞 m ∧ t = ∑ C ∈ 𝒞, m C} :=
    ⟨φ_opt.sum (fun _ w ↦ w), by
      rintro _ ⟨m, hm, rfl⟩; exact hweak_all hm hφ_opt_valid⟩
  have hT_bdd : BddBelow {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
      IsQuantFracTransversal v 𝒞 φ ∧ t = φ.sum (fun _ w ↦ w)} :=
    ⟨∑ C ∈ 𝒞, (m_rat C : ℝ), by
      rintro _ ⟨φ, hφ, rfl⟩; exact hweak_all hm_valid hφ⟩
  have hnu_eq : quantFracMatchingNumber v 𝒞 = ∑ C ∈ 𝒞, (m_rat C : ℝ) := by
    refine le_antisymm ?_ (le_csSup hM_bdd ⟨fun C ↦ (m_rat C : ℝ), hm_valid, rfl⟩)
    rw [hm_sum_eq]
    exact (csSup_le ⟨∑ C ∈ 𝒞, (m_rat C : ℝ), ⟨fun C ↦ (m_rat C : ℝ), hm_valid, rfl⟩⟩
      (by rintro _ ⟨m, hm, rfl⟩; exact (hweak_all hm hφ_opt_valid).trans hφ_sum_le))
  have htau_eq : quantFracTransversalNumber v 𝒞 = ∑ C ∈ 𝒞, (m_rat C : ℝ) := by
    refine le_antisymm ?_ (le_csInf ⟨φ_opt.sum (fun _ w ↦ w), ⟨φ_opt, hφ_opt_valid, rfl⟩⟩
      (by rintro _ ⟨φ, hφ, rfl⟩; exact hweak_all hm_valid hφ))
    calc quantFracTransversalNumber v 𝒞
        ≤ φ_opt.sum (fun _ w ↦ w) := csInf_le hT_bdd ⟨φ_opt, hφ_opt_valid, rfl⟩
      _ ≤ ∑ C : 𝒞, (y_opt C : ℝ) := hφ_sum_le
      _ = ∑ C ∈ 𝒞, (m_rat C : ℝ) := hm_sum_eq.symm
  exact ⟨hnu_eq.trans htau_eq.symm, m_rat, hm_valid, hnu_eq.symm⟩

theorem quantFracMatchingNumber_eq_quantFracTransversalNumber {d : ℕ} {v : ℝ}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hnonempty : ∀ C ∈ 𝒞, (ellipsoidsOfVolume v C).Nonempty) :
    quantFracMatchingNumber v 𝒞 = quantFracTransversalNumber v 𝒞 :=
  (exists_rational_optimal_quantFracMatching hnonempty).1

/-! ### 3. Bounded `v`-Transversal Lemma (Lemma 5.2) -/

private lemma exists_ellipsoid_shrink_of_le {d : ℕ} (hd : 1 ≤ d)
    {E₁ : Set (EuclideanSpace ℝ (Fin d))} (hE₁ : IsEllipsoid E₁)
    {v₁ v₂ : ℝ} (hv₂_pos : 0 < v₂) (hv₂_le : v₂ ≤ v₁)
    (hE₁_vol : volume E₁ = ENNReal.ofReal v₁) :
    ∃ E₂ ⊆ E₁, IsEllipsoid E₂ ∧ volume E₂ = ENNReal.ofReal v₂ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le hv₂_pos hv₂_le
  obtain ⟨e, rfl⟩ := isEllipsoid_iff.mp hE₁
  set t : ℝ := v₂ / v₁
  have ht_pos : 0 < t := div_pos hv₂_pos hv₁_pos
  have ht_le : t ≤ 1 := (div_le_one hv₁_pos).mpr hv₂_le
  set r : ℝ := t ^ ((d : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hr_le : r ≤ 1 := Real.rpow_le_one ht_pos.le ht_le (inv_nonneg.mpr hd_pos.le)
  refine ⟨e '' closedBall 0 r,
    image_mono (closedBall_subset_closedBall hr_le),
    (isEllipsoid_closedBall 0 hr_pos).image_affineEquiv e, ?_⟩
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      volume (e '' S) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume S := by
    intro S
    have h1 : e '' S = e 0 +ᵥ (e.linear.toLinearMap '' S) := by
      ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩
        have h := e.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h := e.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]; rfl
    rw [h1, measure_vadd, Measure.addHaar_image_linearMap]
  have hball_r : closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      r • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp only [mem_closedBall_zero_iff, mem_smul_set]
    refine ⟨fun hx ↦ ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩,
      fun ⟨y, hy, hyx⟩ ↦ by
        rw [← hyx, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_right hr_pos.le hy⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_one₀ hr_pos).mpr hx
  have hr_pow : r ^ d = t := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow ht_pos.le hd_pos.ne']
  calc volume (e '' closedBall 0 r)
      = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| *
          (ENNReal.ofReal (r ^ d) * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [himg, hball_r,
            Measure.addHaar_smul_of_nonneg volume hr_pos.le
              (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
            finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal (r ^ d) * volume (e '' closedBall 0 1) := by
          rw [himg]; ring
    _ = ENNReal.ofReal t * ENNReal.ofReal v₁ := by rw [hr_pow, hE₁_vol]
    _ = ENNReal.ofReal (t * v₁) := (ENNReal.ofReal_mul ht_pos.le).symm
    _ = ENNReal.ofReal v₂ := congrArg ENNReal.ofReal (div_mul_cancel₀ v₂ hv₁_pos.ne')

private lemma exists_ellipsoid_subset_of_volume_ge {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    {v' : ℝ} (hv' : 0 < v') (hvol : ENNReal.ofReal v' ≤ volume K) :
    ∃ E ∈ ellipsoidsOfVolume ((v' / 4) * (d : ℝ) ^ (-(d : ℤ))) K, True := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let f_ball : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ K ∩ closedBall 0 (N : ℝ)
  have hUnion : (⋃ N : ℕ, f_ball N) = K := by
    dsimp only [f_ball]
    rw [← inter_iUnion]
    suffices (⋃ N : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)) = Set.univ by
      rw [this, inter_univ]
    ext x
    simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
    exact exists_nat_ge ‖x‖
  have htend : Tendsto (fun N : ℕ ↦ volume (f_ball N)) atTop (𝓝 (volume K)) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop
      (fun a b hab ↦ inter_subset_inter_right K
        (closedBall_subset_closedBall (Nat.cast_le.mpr hab)))
  have hlt : ENNReal.ofReal (v' / 2) < volume K := by
    calc ENNReal.ofReal (v' / 2) < ENNReal.ofReal v' :=
          (ENNReal.ofReal_lt_ofReal_iff hv').mpr (half_lt_self hv')
      _ ≤ volume K := hvol
  obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
  set K_N : Set (EuclideanSpace ℝ (Fin d)) := K ∩ closedBall 0 (N : ℝ)
  have hKN_conv : Convex ℝ K_N := hK_conv.inter (convex_closedBall 0 _)
  have hKN_bdd : Bornology.IsBounded K_N := isBounded_closedBall.subset inter_subset_right
  have hKN_pos : 0 < volume K_N :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hv')) hN.le
  obtain ⟨x₀, hx₀_int⟩ :=
    (Convex.addHaar_pos_iff_interior_nonempty hKN_conv (μ := volume)).mp hKN_pos
  have hcl_body : IsConvexBody (closure K_N) :=
    ⟨hKN_conv.closure, hKN_bdd.isCompact_closure, ⟨x₀, interior_mono subset_closure hx₀_int⟩⟩
  have hcl_vol : ENNReal.ofReal (v' / 2) ≤ volume (closure K_N) :=
    hN.le.trans (measure_mono subset_closure)
  obtain ⟨E₀, hE₀_sub_cl, hE₀_ell, hE₀_vol⟩ :=
    exists_isEllipsoid_subset_of_isConvexBody_volume_ge hd hcl_body (half_pos hv') hcl_vol
  obtain ⟨e₀, rfl⟩ := isEllipsoid_iff.mp hE₀_ell
  have he₀_pos_vol : 0 < volume (e₀ '' closedBall 0 1) := by
    rw [hE₀_vol]; exact ENNReal.ofReal_pos.mpr (mul_pos (half_pos hv') (zpow_pos hd_pos _))
  have he₀_int_ne : (interior (e₀ '' closedBall 0 1)).Nonempty :=
    (Convex.addHaar_pos_iff_interior_nonempty (hE₀_ell.convex) (μ := volume)).mp he₀_pos_vol
  obtain ⟨z₀, hz₀_int⟩ := he₀_int_ne
  have hz₀_int_KN : z₀ ∈ interior K_N := by
    have hz₀_cl : z₀ ∈ interior (closure K_N) := interior_mono hE₀_sub_cl hz₀_int
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_cl
    by_cases hzx : z₀ = x₀
    · exact hzx ▸ hx₀_int
    · have hdist_pos : 0 < dist z₀ x₀ := dist_pos.mpr hzx
      let δ : ℝ := min (1 / 2) ((r / 2) / (dist z₀ x₀ + r))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hr_pos) (by positivity))
      have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let t : ℝ := δ / (1 - δ)
      have ht_pos : 0 < t := div_pos hδ_pos (sub_pos.mpr hδ_lt1)
      let z' : EuclideanSpace ℝ (Fin d) := z₀ + t • (z₀ - x₀)
      have hz'_ball : z' ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z₀ = t • (z₀ - x₀) := add_sub_cancel_left z₀ _
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
        have h1m : (1 / 2 : ℝ) ≤ 1 - δ := by
          have : δ ≤ 1 / 2 := min_le_left _ _
          linarith
        have hδ_le : δ ≤ (r / 2) / (dist z₀ x₀ + r) := min_le_right _ _
        calc t * dist z₀ x₀
            ≤ (δ / (1 / 2)) * dist z₀ x₀ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ_pos.le (by norm_num) h1m)
                dist_nonneg
          _ = 2 * δ * dist z₀ x₀ := by ring
          _ ≤ 2 * ((r / 2) / (dist z₀ x₀ + r)) * dist z₀ x₀ := by gcongr
          _ = r * (dist z₀ x₀ / (dist z₀ x₀ + r)) := by ring
          _ < r * 1 := by
              apply mul_lt_mul_of_pos_left _ hr_pos
              rw [div_lt_one (by positivity)]
              linarith
          _ = r := mul_one r
      have hz'_cl : z' ∈ closure K_N := interior_subset (hr_ball hz'_ball)
      have hz₀_eq : z₀ = δ • x₀ + (1 - δ) • z' := by
        dsimp only [z', t]
        have h1d : (1 - δ) ≠ 0 := (sub_pos.mpr hδ_lt1).ne'
        calc z₀ = (1 - δ) • z₀ + δ • z₀ := by rw [sub_smul, one_smul]; abel
          _ = (1 - δ) • (z₀ + (δ / (1 - δ)) • (z₀ - x₀)) + δ • x₀ := by
              rw [smul_add, smul_smul, mul_div_cancel₀ _ h1d, smul_sub]
              abel
          _ = δ • x₀ + (1 - δ) • (z₀ + (δ / (1 - δ)) • (z₀ - x₀)) := add_comm _ _
      rw [hz₀_eq]
      exact hKN_conv.combo_interior_closure_mem_interior hx₀_int hz'_cl hδ_pos
        (sub_pos.mpr hδ_lt1).le (by ring)
  set θ : ℝ := (1 / 2 : ℝ) ^ ((d : ℝ)⁻¹)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hd_pos)
  have hθ_pow : θ ^ d = 1 / 2 := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow (by norm_num) hd_pos.ne']
  let s_shrink : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom z₀ (Units.mk0 θ hθ_pos.ne')
  let E_in : Set (EuclideanSpace ℝ (Fin d)) := s_shrink '' (e₀ '' closedBall 0 1)
  have hEin_ell : IsEllipsoid E_in := hE₀_ell.image_affineEquiv s_shrink
  have hEin_sub : E_in ⊆ K := by
    rintro _ ⟨w, hw, rfl⟩
    have hs_eq : s_shrink w = (1 - θ) • z₀ + θ • w := by
      simp only [s_shrink, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
        Units.val_mk0, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
      abel
    rw [hs_eq]
    have hmem_int : (1 - θ) • z₀ + θ • w ∈ interior K_N :=
      hKN_conv.combo_interior_closure_mem_interior hz₀_int_KN (hE₀_sub_cl hw)
        (sub_pos.mpr hθ_lt1) hθ_pos.le (by ring)
    exact (interior_subset hmem_int).1
  have hEin_vol : volume E_in = ENNReal.ofReal ((v' / 4) * (d : ℝ) ^ (-(d : ℤ))) := by
    have himg : E_in = s_shrink 0 +ᵥ (s_shrink.linear.toLinearMap '' (e₀ '' closedBall 0 1)) := by
      dsimp only [E_in]
      ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨s_shrink.linear x, ⟨x, hx, rfl⟩, ?_⟩
        have h := s_shrink.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h := s_shrink.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]; rfl
    have hdet : LinearMap.det s_shrink.linear.toLinearMap = θ ^ d := by
      have hlin : s_shrink.linear.toLinearMap = θ • LinearMap.id := by
        ext x k
        have h1 : s_shrink.linear x = s_shrink (x + 0) - s_shrink 0 := by
          have h := s_shrink.map_vadd 0 x; simp only [vadd_eq_add] at h
          exact eq_sub_of_add_eq h.symm
        change (s_shrink.linear x) k = θ * x k
        rw [h1, add_zero]
        simp only [s_shrink, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
          Units.val_mk0, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        ring
      rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hdet,
      abs_of_pos (pow_pos hθ_pos d), hθ_pow, hE₀_vol, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  exact ⟨E_in, ⟨hEin_ell, hEin_vol, hEin_sub⟩, trivial⟩

/-- **Bounded quantitative fractional `v`-transversal lemma (Lemma 5.2).**
For every `1 ≤ d`, there exists `v > 0`, and for every `p ≥ d + 1`, there exists `h > 0` such that
for every finite family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)`, each containing an
ellipsoid of volume `1`, if among any `p` members of `ℱ` there exist `d + 1` whose intersection
contains an ellipsoid of volume `1`, then `quantFracTransversalNumber v ℱ < h`. -/
theorem quantFracTransversalNumber_lt_of_pq_inter_ellipsoid {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ h : ℝ, 0 < h ∧
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, (ellipsoidsOfVolume 1 C).Nonempty) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ (ellipsoidsOfVolume 1 (⋂ C ∈ Q_sub, C)).Nonempty) →
            quantFracTransversalNumber v ℱ < h := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨v', hv'_pos, hQFH⟩ := quantitative_fractional_helly_succ hd
  let v : ℝ := (v' / 4) * (d : ℝ) ^ (-(d : ℤ))
  have hv_pos : 0 < v := mul_pos (by positivity) (zpow_pos hd_pos _)
  have hv_le1 : v ≤ 1 := by
    have hv'_le1 : v' ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hα_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨β_half, hβ_half_pos, hQFH_half⟩ := hQFH hα_half
      let C₀ : Set (EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) • symmUnitCube d
      have hC₀_conv : Convex ℝ C₀ := (isConvexBody_symmUnitCube d).convex.smul (1 / 2 : ℝ)
      have hC₀_vol : volume C₀ = 1 := by
        rw [Measure.addHaar_smul_of_nonneg volume (by positivity), finrank_euclideanSpace_fin,
          volume_symmUnitCube, ENNReal.ofReal_pow (by positivity)]
        have h12 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]
          norm_num
        rw [← mul_pow, h12, one_pow]
      have hgood_c0 : (1 / 2 : ℝ) * ((d + 1).choose (d + 1) : ℝ) ≤
          (Set.ncard {I : Finset (Fin (d + 1)) |
            I.card = d + 1 ∧ 1 ≤ volume (⋂ _i ∈ I, C₀)} : ℝ) := by
        have hset : {I : Finset (Fin (d + 1)) | I.card = d + 1 ∧ 1 ≤ volume (⋂ _i ∈ I, C₀)} =
            {Finset.univ} := by
          ext I
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hI, -⟩; exact Finset.eq_univ_of_card I (by simp [hI])
          · rintro rfl
            refine ⟨by simp, ?_⟩
            have hinter : (⋂ _i ∈ (Finset.univ : Finset (Fin (d + 1))), C₀) = C₀ := by
              ext x; simp
            rw [hinter, hC₀_vol]
        rw [hset, Set.ncard_singleton, Nat.choose_self]
        norm_num
      obtain ⟨S, hS_card, hS_vol⟩ := hQFH_half le_rfl (fun _ ↦ hC₀_conv) hgood_c0
      have hSne : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp only [Finset.card_empty, Nat.cast_zero] at hS_card
        have hpos : 0 < β_half * ((d + 1 : ℕ) : ℝ) := by positivity
        linarith
      obtain ⟨i₀, hi₀⟩ := hSne
      have hsub_C0 : (⋂ _i ∈ S, C₀) ⊆ C₀ := iInter₂_subset i₀ hi₀
      have hle1 : ENNReal.ofReal v' ≤ 1 :=
        hS_vol.trans ((measure_mono hsub_C0).trans_eq hC₀_vol)
      exact not_lt_of_ge (ENNReal.ofReal_le_one.mp hle1) hgt
    have hzpow_le1 : (d : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hd1)
    calc v = (v' / 4) * (d : ℝ) ^ (-(d : ℤ)) := rfl
      _ ≤ (1 / 4) * 1 := mul_le_mul (by linarith) hzpow_le1 (zpow_pos hd_pos _).le (by norm_num)
      _ ≤ 1 := by norm_num
  refine ⟨v, hv_pos, hv_le1, fun {p} hp ↦ ?_⟩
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
  refine ⟨h, hh_pos, fun ℱ hconv hE1 hpq ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · have h0_valid : IsQuantFracTransversal v
        (∅ : Finset (Set (EuclideanSpace ℝ (Fin d)))) 0 :=
      ⟨by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hbdd_empty : BddBelow {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsQuantFracTransversal v ∅ φ ∧ t = φ.sum (fun _ w ↦ w)} :=
      ⟨0, by rintro _ ⟨φ, hφ, rfl⟩; exact Finsupp.sum_nonneg fun E _ ↦ (hφ.2.1 E).1⟩
    exact (csInf_le hbdd_empty ⟨0, h0_valid, by simp⟩).trans_lt hh_pos
  · have hEv : ∀ C ∈ ℱ, (ellipsoidsOfVolume v C).Nonempty := fun C hC ↦ by
      obtain ⟨E₁, hE₁⟩ := hE1 C hC
      obtain ⟨E₂, hE₂_sub, hE₂_ell, hE₂_vol⟩ :=
        exists_ellipsoid_shrink_of_le hd hE₁.1 hv_pos hv_le1 hE₁.2.1
      exact ⟨E₂, hE₂_ell, hE₂_vol, hE₂_sub.trans hE₁.2.2⟩
    obtain ⟨hduality, m_rat, hm_valid, hm_sum_eq⟩ :=
      exists_rational_optimal_quantFracMatching hEv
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
    have hN_eq : (N : ℝ) = (D : ℝ) * quantFracMatchingNumber v ℱ := by
      rw [← hm_sum_eq, Finset.mul_sum]
      have hnat_r : (N : ℝ) = ∑ C ∈ ℱ, (m_tilde C : ℝ) := by exact_mod_cast rfl
      rw [hnat_r]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      rw [hm_rat_eq C hC, mul_div_cancel₀ _ hD_r_pos.ne']
    by_cases hN_small : N < p_tilde
    · have hnu_le : quantFracMatchingNumber v ℱ ≤ (N : ℝ) := by
        calc quantFracMatchingNumber v ℱ ≤ (D : ℝ) * quantFracMatchingNumber v ℱ :=
              le_mul_of_one_le_left
                (by rw [← hm_sum_eq]; exact Finset.sum_nonneg fun C hC ↦ (hm_valid.1 C hC).1)
                (by exact_mod_cast hD_pos)
          _ = (N : ℝ) := hN_eq.symm
      calc quantFracMatchingNumber v ℱ ≤ (N : ℝ) := hnu_le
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
          ∃ J ⊆ I, J.card = d + 1 ∧ 1 ≤ volume (⋂ j ∈ J, F_tilde j) := by
        intro I hI_card
        let S_sets : Finset (Set (EuclideanSpace ℝ (Fin d))) := I.image F_tilde
        by_cases hp_le : p ≤ #S_sets
        · obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq hp_le
          obtain ⟨Q₀, hQ₀_sub, hQ₀_card, E₁, hE₁⟩ :=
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
          calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ = volume E₁ := hE₁.2.1.symm
            _ ≤ volume (⋂ C ∈ Q₀, C) := measure_mono hE₁.2.2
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
          obtain ⟨E₁, hE₁⟩ := hE1 C₀ ((Finset.mem_image.mp hC₀S).choose_spec.2 ▸
            hF_tilde_mem (Finset.mem_image.mp hC₀S).choose)
          refine ⟨J, hJ_sub, hJ_card, ?_⟩
          have hinter_sub : E₁ ⊆ ⋂ j ∈ J, F_tilde j :=
            subset_iInter₂ fun j hj ↦ (hJ_val j hj).symm ▸ hE₁.2.2
          calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ = volume E₁ := hE₁.2.1.symm
            _ ≤ volume (⋂ j ∈ J, F_tilde j) := measure_mono hinter_sub
      let H_good : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard (d + 1)).filter
          (fun J ↦ 1 ≤ volume (⋂ j ∈ J, F_tilde j))
      let DomP := (Finset.univ : Finset (Fin N)).powersetCard p_tilde
      choose witnessJ hwit_sub hwit_card hwit_vol using hF_tilde_pq
      let witMap : Finset (Fin N) → Finset (Fin N) := fun I ↦
        if hI : I.card = p_tilde then witnessJ I hI else ∅
      have hwit_H : ∀ I ∈ DomP, witMap I ∈ H_good := by
        intro I hI
        have hIc : I.card = p_tilde := (Finset.mem_powersetCard.mp hI).2
        have hwit_eq : witMap I = witnessJ I hIc := by simp [witMap, hIc]
        rw [hwit_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hwit_card I hIc⟩, hwit_vol I hIc⟩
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
            I.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ I, F_tilde i)} : ℝ) := by
        have hset_eq : (H_good : Set (Finset (Fin N))) =
            {I : Finset (Fin N) | I.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ I, F_tilde i)} := by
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
      obtain ⟨S, hS_card, hS_vol⟩ :=
        hQFH_α (hp_tilde_ge.trans hN_small) hF_tilde_conv hgood_lb
      obtain ⟨E_star, hE_star_mem, -⟩ :=
        exists_ellipsoid_subset_of_volume_ge hd (convex_iInter₂ fun i _ ↦ hconv _ (hF_tilde_mem i))
          hv'_pos hS_vol
      have hS_le_D : (#S : ℝ) ≤ (D : ℝ) := by
        have hpart_S : S = (ℱ.filter fun C ↦ E_star ⊆ C).biUnion
            (fun C ↦ S.filter fun i ↦ F_tilde i = C) := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun hi ↦ ⟨F_tilde i, ⟨hF_tilde_mem i, ?_⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
          exact hE_star_mem.2.2.trans (iInter₂_subset i hi)
        have hfib_S : ∀ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C),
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
        have hpart_S_card : #S = #((ℱ.filter fun C ↦ E_star ⊆ C).biUnion
            (fun C ↦ S.filter fun i ↦ F_tilde i = C)) :=
          congrArg Finset.card hpart_S
        have hS_nat : #S ≤ ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), m_tilde C := by
          calc #S = #((ℱ.filter fun C ↦ E_star ⊆ C).biUnion
                (fun C ↦ S.filter fun i ↦ F_tilde i = C)) := hpart_S_card
            _ ≤ ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), #(S.filter fun i ↦ F_tilde i = C) :=
                Finset.card_biUnion_le
            _ ≤ ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), m_tilde C := Finset.sum_le_sum hfib_S
        have hS_r : (#S : ℝ) ≤ (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), (m_rat C : ℝ) := by
          have hcast : (#S : ℝ) ≤ ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), (m_tilde C : ℝ) := by
            exact_mod_cast hS_nat
          calc (#S : ℝ) ≤ ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), (m_tilde C : ℝ) := hcast
            _ = (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), (m_rat C : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun C hC ↦ ?_
                rw [hm_rat_eq C (Finset.mem_filter.mp hC).1, mul_div_cancel₀ _ hD_r_pos.ne']
        have hpack_star := hm_valid.2.2 E_star ⟨hE_star_mem.1, hE_star_mem.2.1, subset_univ _⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter] at hpack_star
        calc (#S : ℝ) ≤ (D : ℝ) * ∑ C ∈ ℱ.filter (fun C ↦ E_star ⊆ C), (m_rat C : ℝ) := hS_r
          _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hpack_star hD_r_pos.le
          _ = (D : ℝ) := mul_one _
      have hnu_le_inv : quantFracMatchingNumber v ℱ ≤ 1 / β := by
        have hmul : (D : ℝ) * (β * quantFracMatchingNumber v ℱ) ≤ (D : ℝ) * 1 := by
          calc (D : ℝ) * (β * quantFracMatchingNumber v ℱ)
              = β * ((D : ℝ) * quantFracMatchingNumber v ℱ) := by ring
            _ = β * (N : ℝ) := by rw [hN_eq]
            _ ≤ (#S : ℝ) := hS_card
            _ ≤ (D : ℝ) := hS_le_D
            _ = (D : ℝ) * 1 := (mul_one _).symm
        have h1 : β * quantFracMatchingNumber v ℱ ≤ 1 := le_of_mul_le_mul_left hmul hD_r_pos
        exact (le_div_iff₀' hβ_pos).mpr h1
      calc quantFracMatchingNumber v ℱ ≤ 1 / β := hnu_le_inv
        _ < 1 / β + 1 := lt_add_one _
        _ ≤ h := le_max_right _ _

/-! ### 4. Quantitative `(p, d + 1)`-Theorem (Theorem 1.3) -/

/-- **Quantitative `(p, d + 1)`-theorem (ellipsoid transversal form, Theorem 1.3).**
For every `1 ≤ d`, there exists `v > 0`, and for every `p ≥ d + 1`, there exists `r : ℕ` such
that for every finite family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)`, each containing an
ellipsoid of volume `1`, if among any `p` members of `ℱ` there exist `d + 1` whose intersection
contains an ellipsoid of volume `1`, then `ℱ` admits a quantitative `v`-transversal `T` of size
at most `r` consisting of ellipsoids of volume `v`. -/
theorem quantitative_pq_ellipsoid {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ r : ℕ,
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, (ellipsoidsOfVolume 1 C).Nonempty) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ (ellipsoidsOfVolume 1 (⋂ C ∈ Q_sub, C)).Nonempty) →
            ∃ T : Finset (Set (EuclideanSpace ℝ (Fin d))),
              #T ≤ r ∧
              (∀ E ∈ T, E ∈ ellipsoidsOfVolume v Set.univ) ∧
              IsQuantTransversal v ℱ T := by
  classical
  obtain ⟨v, hv_pos, hv_le1, hBddTau⟩ := quantFracTransversalNumber_lt_of_pq_inter_ellipsoid hd
  obtain ⟨fNet, hfNet⟩ := exists_weak_eps_net_ellipsoid hd
  refine ⟨v, hv_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨h, hh_pos, hTau_lt⟩ := hBddTau hp
  let h₁ : ℝ := max h 1
  have hh₁_pos : 0 < h₁ := lt_of_lt_of_le zero_lt_one (le_max_right h 1)
  have hε_mem : (1 / h₁) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one hh₁_pos, (div_le_one hh₁_pos).mpr (le_max_right h 1)⟩
  refine ⟨fNet (1 / h₁), fun ℱ hconv hE1 hpq ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · exact ⟨∅, by simp, by simp, ⟨by simp, by simp⟩⟩
  · have htau_lt_h₁ : quantFracTransversalNumber v ℱ < h₁ :=
      (hTau_lt ℱ hconv hE1 hpq).trans_le (le_max_left h 1)
    have hEv : ∀ C ∈ ℱ, (ellipsoidsOfVolume v C).Nonempty := fun C hC ↦ by
      obtain ⟨E₁, hE₁⟩ := hE1 C hC
      obtain ⟨E₂, hE₂_sub, hE₂_ell, hE₂_vol⟩ :=
        exists_ellipsoid_shrink_of_le hd hE₁.1 hv_pos hv_le1 hE₁.2.1
      exact ⟨E₂, hE₂_ell, hE₂_vol, hE₂_sub.trans hE₁.2.2⟩
    obtain ⟨hduality, m_rat, hm_valid, hm_sum_eq⟩ :=
      exists_rational_optimal_quantFracMatching hEv
    have hTrans_ne : {t : ℝ | ∃ φ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ,
        IsQuantFracTransversal v ℱ φ ∧ t = φ.sum (fun _ w ↦ w)}.Nonempty := by
      choose E_pick hE_pick using hEv
      let supp : Finset (Set (EuclideanSpace ℝ (Fin d))) := ℱ.attach.image fun C ↦ E_pick C.1 C.2
      let φ₀ : Set (EuclideanSpace ℝ (Fin d)) →₀ ℝ :=
        Finsupp.onFinset supp (fun E ↦ if E ∈ supp then 1 else 0)
          (fun a ha ↦ by by_contra hnot; simp [hnot] at ha)
      have hφ₀_apply (E : Set (EuclideanSpace ℝ (Fin d))) :
          φ₀ E = if E ∈ supp then 1 else 0 :=
        Finsupp.onFinset_apply
      refine ⟨φ₀.sum (fun _ w ↦ w), φ₀, ⟨?_, ?_, ?_⟩, rfl⟩
      · intro E hE
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hφ₀_apply] at hE
        have hEsupp : E ∈ supp := by by_contra hnot; simp [hnot] at hE
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hEsupp
        have hmem := hE_pick C.1 C.2
        exact ⟨hmem.1, hmem.2.1, subset_univ _⟩
      · intro E
        rw [hφ₀_apply]
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro C hC
        simp only [Set.indicator_apply]
        have hEC_supp : E_pick C hC ∈ supp :=
          Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩
        have hEC_mem : E_pick C hC ∈ ellipsoidsOfVolume v C := hE_pick C hC
        have hEC_supp_mem : E_pick C hC ∈ φ₀.support := by
          rw [Finsupp.mem_support_iff, hφ₀_apply]
          simp [hEC_supp]
        simp only [Finsupp.sum]
        calc (1 : ℝ) = (fun E ↦ if E ∈ ellipsoidsOfVolume v C then φ₀ E else 0) (E_pick C hC) := by
              simp [hEC_mem, hφ₀_apply, hEC_supp]
          _ ≤ ∑ E ∈ φ₀.support, (fun E ↦ if E ∈ ellipsoidsOfVolume v C then φ₀ E else 0) E :=
              Finset.single_le_sum (f := fun E ↦ if E ∈ ellipsoidsOfVolume v C then φ₀ E else 0)
                (fun E _ ↦ by
                  split_ifs
                  · rw [hφ₀_apply]; split_ifs <;> norm_num
                  · exact le_rfl)
                hEC_supp_mem
    obtain ⟨_, ⟨φ, hφ_valid, rfl⟩, hφ_lt⟩ := exists_lt_of_csInf_lt hTrans_ne htau_lt_h₁
    set W : ℝ := φ.sum (fun _ w ↦ w)
    have hW_ge1 : 1 ≤ W := by
      obtain ⟨C₀, hC₀⟩ := hℱ_ne
      have hcov0 := hφ_valid.2.2 C₀ hC₀
      simp only [Set.indicator_apply] at hcov0
      calc (1 : ℝ) ≤ φ.sum (fun E w ↦ if E ∈ ellipsoidsOfVolume v C₀ then w else 0) := hcov0
        _ ≤ φ.sum (fun _ w ↦ w) := by
            simp only [Finsupp.sum]
            refine Finset.sum_le_sum fun E _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact (hφ_valid.2.1 E).1
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge1
    let w : Set (EuclideanSpace ℝ (Fin d)) → ℝ := fun E ↦ φ E / W
    have hw_nonneg : ∀ E ∈ φ.support, 0 ≤ w E :=
      fun E _ ↦ div_nonneg (hφ_valid.2.1 E).1 hW_pos.le
    have hw_sum1 : ∑ E ∈ φ.support, w E = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div]
      exact div_self hW_pos.ne'
    have hw_heavy : ∀ C ∈ ℱ, 1 / h₁ ≤ ∑ E ∈ φ.support, {E' | E' ⊆ C}.indicator w E := by
      intro C hC
      have hsum_eq : (∑ E ∈ φ.support, {E' | E' ⊆ C}.indicator w E) =
          (φ.sum (fun E u ↦ if E ∈ ellipsoidsOfVolume v C then u else 0)) / W := by
        simp only [Finsupp.sum, w, Finset.sum_div]
        refine Finset.sum_congr rfl fun E hE ↦ ?_
        have hE_univ : E ∈ ellipsoidsOfVolume v Set.univ := hφ_valid.1 (Finset.mem_coe.mpr hE)
        have hiff : E ∈ ellipsoidsOfVolume v C ↔ E ⊆ C :=
          ⟨fun h ↦ h.2.2, fun h ↦ ⟨hE_univ.1, hE_univ.2.1, h⟩⟩
        by_cases hEC : E ⊆ C
        · have hEC' : E ∈ ellipsoidsOfVolume v C := hiff.mpr hEC
          simp [Set.indicator, hEC, hEC']
        · have hEC' : E ∉ ellipsoidsOfVolume v C := fun h ↦ hEC (hiff.mp h)
          simp [Set.indicator, hEC, hEC']
      rw [hsum_eq]
      calc 1 / h₁ ≤ 1 / W := one_div_le_one_div_of_le hW_pos hφ_lt.le
        _ ≤ (φ.sum (fun E u ↦ if E ∈ ellipsoidsOfVolume v C then u else 0)) / W :=
            div_le_div_of_nonneg_right (hφ_valid.2.2 C hC) hW_pos.le
    obtain ⟨𝒮, h𝒮_card, h𝒮_ell, h𝒮_hit⟩ :=
      hfNet hv_pos ℱ φ.support hconv
        (fun E hE ↦ ⟨(hφ_valid.1 (Finset.mem_coe.mpr hE)).1,
          (hφ_valid.1 (Finset.mem_coe.mpr hE)).2.1⟩)
        hε_mem w hw_nonneg hw_sum1 hw_heavy
    refine ⟨𝒮, h𝒮_card,
      fun E hE ↦ ⟨(h𝒮_ell E hE).1, (h𝒮_ell E hE).2, subset_univ _⟩,
      ⟨fun E hE ↦ ⟨isConvexBody_of_mem_ellipsoidsOfVolume hv_pos
        ⟨(h𝒮_ell E hE).1, (h𝒮_ell E hE).2, subset_univ _⟩, (h𝒮_ell E hE).2⟩, h𝒮_hit⟩⟩

/-- **Quantitative `(p, d + 1)`-theorem (volume hypothesis form, Theorem 1.3).**
For every `1 ≤ d`, there exists `v > 0`, and for every `p ≥ d + 1`, there exists `r : ℕ` such
that for every finite family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)`, each of volume at
least `1`, if among any `p` members of `ℱ` there exist `d + 1` whose intersection has volume at
least `1`, then `ℱ` admits a quantitative `v`-transversal `T` of size at most `r`. -/
theorem quantitative_pq_volume {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {p : ℕ}, d + 1 ≤ p →
        ∃ r : ℕ,
          ∀ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
            (∀ C ∈ ℱ, Convex ℝ C) →
            (∀ C ∈ ℱ, 1 ≤ volume C) →
            (∀ P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))), P_sub ⊆ ℱ → #P_sub = p →
              ∃ Q_sub ⊆ P_sub, #Q_sub = d + 1 ∧ 1 ≤ volume (⋂ C ∈ Q_sub, C)) →
            ∃ T : Finset (Set (EuclideanSpace ℝ (Fin d))),
              #T ≤ r ∧ IsQuantTransversal v ℱ T := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let d_pow : ℝ := (d : ℝ) ^ (-(d : ℤ))
  have hdpow_pos : 0 < d_pow := zpow_pos hd_pos _
  let scale : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom 0
      (Units.mk0 ((4 * (d : ℝ) ^ d) ^ ((d : ℝ)⁻¹))
        (Real.rpow_pos_of_pos (by positivity) _).ne')
  have hscale_det : |LinearMap.det scale.linear.toLinearMap| = 4 * (d : ℝ) ^ d := by
    have hlin : scale.linear.toLinearMap = ((4 * (d : ℝ) ^ d) ^ ((d : ℝ)⁻¹)) • LinearMap.id := by
      ext x k
      have h1 : scale.linear x = scale (x + 0) - scale 0 := by
        have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h
        exact eq_sub_of_add_eq h.symm
      change (scale.linear x) k = ((4 * (d : ℝ) ^ d) ^ ((d : ℝ)⁻¹)) * x k
      rw [h1, add_zero]; simp [scale, AffineMap.homothety_apply]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (Real.rpow_pos_of_pos (by positivity) _) d), ← Real.rpow_natCast,
      Real.rpow_inv_rpow (by positivity) hd_pos.ne']
  have hscale_vol (X : Set (EuclideanSpace ℝ (Fin d))) :
      volume (scale '' X) = ENNReal.ofReal (4 * (d : ℝ) ^ d) * volume X := by
    have himg : scale '' X = scale 0 +ᵥ (scale.linear.toLinearMap '' X) := by
      ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨scale.linear x, ⟨x, hx, rfl⟩, ?_⟩
        have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
        rw [h, add_comm]; rfl
    rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hscale_det]
  have hscale_symm_vol (X : Set (EuclideanSpace ℝ (Fin d))) :
      volume (scale.symm '' X) =
        ENNReal.ofReal ((1 / 4 : ℝ) * (d : ℝ) ^ (-(d : ℤ))) * volume X := by
    have himg_pre : scale '' (scale.symm '' X) = X := by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, scale.apply_symm_apply, exists_eq_right]
    have h1 := hscale_vol (scale.symm '' X)
    rw [himg_pre] at h1
    have hmul := congrArg (ENNReal.ofReal ((1 / 4 : ℝ) * (d : ℝ) ^ (-(d : ℤ))) * ·) h1
    have hcancel : ENNReal.ofReal ((1 / 4 : ℝ) * (d : ℝ) ^ (-(d : ℤ))) *
        ENNReal.ofReal (4 * (d : ℝ) ^ d) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hprod : ((1 / 4 : ℝ) * (d : ℝ) ^ (-(d : ℤ))) * (4 * (d : ℝ) ^ d) = 1 := by
        rw [zpow_neg, zpow_natCast]
        have hdp : (d : ℝ) ^ d ≠ 0 := (pow_pos hd_pos d).ne'
        field_simp [hdp]
      rw [hprod, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  obtain ⟨v₀, hv₀_pos, hPQ_ell⟩ := quantitative_pq_ellipsoid hd
  let v : ℝ := v₀ * ((1 / 4 : ℝ) * (d : ℝ) ^ (-(d : ℤ)))
  have hv_pos : 0 < v := mul_pos hv₀_pos (by positivity)
  refine ⟨v, hv_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨r, hr⟩ := hPQ_ell hp
  refine ⟨r, fun ℱ hconv hvol1 hpq ↦ ?_⟩
  let ℱ_scaled : Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    ℱ.image (fun C ↦ scale '' C)
  have hscaled_conv : ∀ C' ∈ ℱ_scaled, Convex ℝ C' := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    exact (hconv C hC).affine_image scale.toAffineMap
  have hscaled_E1 : ∀ C' ∈ ℱ_scaled, (ellipsoidsOfVolume 1 C').Nonempty := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    have hvol_sc : ENNReal.ofReal (4 * (d : ℝ) ^ d) ≤ volume (scale '' C) := by
      rw [hscale_vol]
      calc ENNReal.ofReal (4 * (d : ℝ) ^ d) =
              ENNReal.ofReal (4 * (d : ℝ) ^ d) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (4 * (d : ℝ) ^ d) * volume C := mul_le_mul_right (hvol1 C hC) _
    obtain ⟨E, hE, -⟩ := exists_ellipsoid_subset_of_volume_ge hd
      ((hconv C hC).affine_image scale.toAffineMap) (by positivity) hvol_sc
    have hvol_eq1 : ((4 * (d : ℝ) ^ d) / 4) * (d : ℝ) ^ (-(d : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast]
      have hdp : (d : ℝ) ^ d ≠ 0 := (pow_pos hd_pos d).ne'
      field_simp [hdp]
    rw [hvol_eq1] at hE
    exact ⟨E, hE⟩
  have hscaled_pq : ∀ P_sub' : Finset (Set (EuclideanSpace ℝ (Fin d))),
      P_sub' ⊆ ℱ_scaled → #P_sub' = p →
      ∃ Q_sub' ⊆ P_sub', #Q_sub' = d + 1 ∧ (ellipsoidsOfVolume 1 (⋂ C' ∈ Q_sub', C')).Nonempty := by
    intro P_sub' hP_sub'_sub hP_sub'_card
    have hex_pre : ∀ C' ∈ P_sub', ∃ C ∈ ℱ, scale '' C = C' := fun C' hC' ↦
      Finset.mem_image.mp (hP_sub'_sub hC')
    choose pre hpre_mem hpre_eq using hex_pre
    let P_sub : Finset (Set (EuclideanSpace ℝ (Fin d))) :=
      P_sub'.attach.image fun C' ↦ pre C'.1 C'.2
    have hP_sub_sub : P_sub ⊆ ℱ := by
      intro C hC; obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp hC; exact hpre_mem C'.1 C'.2
    have hP_sub_inj : Set.InjOn (fun C' : P_sub' ↦ pre C'.1 C'.2) (P_sub'.attach : Set P_sub') := by
      intro C₁ _ C₂ _ hEq
      have hsc : scale '' pre C₁.1 C₁.2 = scale '' pre C₂.1 C₂.2 :=
        congrArg (fun S ↦ scale '' S) hEq
      rw [hpre_eq C₁.1 C₁.2, hpre_eq C₂.1 C₂.2] at hsc
      exact Subtype.ext hsc
    have hP_sub_card : #P_sub = p := by
      dsimp only [P_sub]
      rw [Finset.card_image_of_injOn hP_sub_inj, Finset.card_attach, hP_sub'_card]
    obtain ⟨Q_sub, hQ_sub_sub, hQ_sub_card, hQ_sub_vol⟩ := hpq P_sub hP_sub_sub hP_sub_card
    let Q_sub' : Finset (Set (EuclideanSpace ℝ (Fin d))) := Q_sub.image (fun C ↦ scale '' C)
    have hQ_sub'_sub : Q_sub' ⊆ P_sub' := by
      intro C' hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨D', _, hDC⟩ := Finset.mem_image.mp (hQ_sub_sub hC)
      rw [← hDC, hpre_eq D'.1 D'.2]
      exact D'.2
    have hQ_sub'_card : #Q_sub' = d + 1 := by
      rw [Finset.card_image_of_injective _ (Set.image_injective.mpr scale.injective), hQ_sub_card]
    have hinter_eq : (⋂ C' ∈ Q_sub', C') = scale '' (⋂ C ∈ Q_sub, C) := by
      ext x
      simp only [Q_sub', mem_iInter, Finset.mem_image, mem_image]
      refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ C' ⟨C, hC, hCC'⟩ ↦
        hCC' ▸ ⟨y, hy C hC, hyx⟩⟩
      obtain ⟨C₀, hC₀⟩ : Q_sub.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy₀, rfl⟩ := h (scale '' C₀) ⟨C₀, hC₀, rfl⟩
      refine ⟨y, fun C hC ↦ ?_, rfl⟩
      obtain ⟨y', hy', heq⟩ := h (scale '' C) ⟨C, hC, rfl⟩
      exact scale.injective heq ▸ hy'
    have hvol_sc' : ENNReal.ofReal (4 * (d : ℝ) ^ d) ≤ volume (⋂ C' ∈ Q_sub', C') := by
      rw [hinter_eq, hscale_vol]
      calc ENNReal.ofReal (4 * (d : ℝ) ^ d) =
              ENNReal.ofReal (4 * (d : ℝ) ^ d) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (4 * (d : ℝ) ^ d) * volume (⋂ C ∈ Q_sub, C) :=
              mul_le_mul_right hQ_sub_vol _
    obtain ⟨E', hE', -⟩ := exists_ellipsoid_subset_of_volume_ge hd
      (convex_iInter₂ fun C' hC' ↦ hscaled_conv C' (hP_sub'_sub (hQ_sub'_sub hC')))
      (by positivity) hvol_sc'
    have hvol_eq1 : ((4 * (d : ℝ) ^ d) / 4) * (d : ℝ) ^ (-(d : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast]
      have hdp : (d : ℝ) ^ d ≠ 0 := (pow_pos hd_pos d).ne'
      field_simp [hdp]
    rw [hvol_eq1] at hE'
    exact ⟨Q_sub', hQ_sub'_sub, hQ_sub'_card, ⟨E', hE'⟩⟩
  obtain ⟨T', hT'_card, hT'_ell, _, hT'_hit⟩ := hr ℱ_scaled hscaled_conv hscaled_E1 hscaled_pq
  let T : Finset (Set (EuclideanSpace ℝ (Fin d))) := T'.image (fun E' ↦ scale.symm '' E')
  refine ⟨T, Finset.card_image_le.trans hT'_card, ?_, ?_⟩
  · intro E hE
    obtain ⟨E', hE'T', rfl⟩ := Finset.mem_image.mp hE
    have hE'_ell := hT'_ell E' hE'T'
    have hEll_symm : IsEllipsoid (scale.symm '' E') := hE'_ell.1.image_affineEquiv scale.symm
    have hVol_symm : volume (scale.symm '' E') = ENNReal.ofReal v := by
      rw [hscale_symm_vol, hE'_ell.2.1, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact ⟨isConvexBody_of_mem_ellipsoidsOfVolume hv_pos
      ⟨hEll_symm, hVol_symm, subset_univ _⟩, hVol_symm⟩
  · intro C hC
    obtain ⟨E', hE'T', hE'_sub⟩ := hT'_hit (scale '' C) (Finset.mem_image_of_mem _ hC)
    refine ⟨scale.symm '' E', Finset.mem_image_of_mem _ hE'T', ?_⟩
    rintro _ ⟨y, hyE', rfl⟩
    obtain ⟨x, hxC, hxy⟩ := hE'_sub hyE'
    rw [← hxy, scale.symm_apply_apply]
    exact hxC

end Papers.arxiv_2402_12268

end
