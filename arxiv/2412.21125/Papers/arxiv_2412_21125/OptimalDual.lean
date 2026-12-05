module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21125.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Sequences
import Papers.arxiv_2412_21125.ConvexGeometry
import Papers.arxiv_2412_21125.FiniteDomain
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.TestingGame

/-!
# Optimality of the Dual E-Class

This module formalizes Section 8 (`sec:optimal`) and proves Theorem 1 (`thm:dualopt`) of Eugenio
Clerico, *Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`),
under standard Lean axioms:

- Set-theoretic and topological properties of restricted dual parameter sets `lambdaSet Φ S`
  (`lambdaSet_anti`, `lambdaSet_eq_lambdaFull_restrictFun`, `lemma_intlbd`, `lemma_LFclo`,
  `isClosed_lambdaFull`).
- Compactness characterization of minimal constraints and finite matching cores
  (`lemma_mincomp`, `lemma:mincomp`) together with sequential pointwise compactness of the dual
  e-class (`cor_seccomp`, `cor:seccomp`).
- Countable-subset domination by dual e-variables (`lemma_Dilemma`, `lemma:Dilemma`).
- Optimality of the dual e-class on compact domains (`prop_compdualopt`, `prop:compdualopt`) and
  on general closed domains `X ⊆ ℝⁿ` (`thm_dualopt`, `thm:dualopt`).

## Main declarations

- `Papers.«arxiv-2412.21125».lemma_intlbd`, `Papers.«arxiv-2412.21125».lemma_LFclo`
- `Papers.«arxiv-2412.21125».lemma_mincomp`
- `Papers.«arxiv-2412.21125».cor_seccomp`
- `Papers.«arxiv-2412.21125».lemma_Dilemma`
- `Papers.«arxiv-2412.21125».prop_compdualopt`
- `Papers.«arxiv-2412.21125».thm_dualopt`

## Source correspondence

- Section 5 (`sec:dual`, `main.tex:349–351`) and Section 8 (`sec:optimal`, `main.tex:524–529`):
  `thm_dualopt` (`thm:dualopt`).
- Section 8 (`sec:optimal`, `main.tex:447–520`) and Appendix B (`main.tex:747–756`):
  `lambdaSet_anti`, `lambdaSet_eq_lambdaFull_restrictFun`, `lemma_intlbd` (`lemma:intlbd`),
  `lemma_LFclo` (`lemma:LFclo`), `isClosed_lambdaFull`, `lemma_mincomp` (`lemma:mincomp`),
  `cor_seccomp` (`cor:seccomp`), `lemma_Dilemma` (`lemma:Dilemma`),
  `prop_compdualopt` (`prop:compdualopt`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology

/-! ### Restricted dual parameter sets (`lemma:intlbd`, `lemma:LFclo`) -/

/-- Enlarging `S` shrinks the restricted dual parameter set `Λ_{Φ|S}`. -/
theorem lambdaSet_anti {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m))
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ ⊆ S₂) :
    lambdaSet Φ S₂ ⊆ lambdaSet Φ S₁ :=
  fun _ hv ↦ mem_lambdaSet_iff.mpr fun x hx ↦ mem_lambdaSet_iff.mp hv x (hS hx)

/-- For any `S ⊆ X`, `lambdaSet Φ S` coincides with `lambdaFull` of the restriction `Φ|_S`. -/
theorem lambdaSet_eq_lambdaFull_restrictFun {n m : ℕ}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    lambdaSet Φ S = lambdaFull (restrictFun hSX Φ) := by
  ext v
  rw [mem_lambdaSet_iff, mem_lambdaFull_iff]
  refine ⟨fun hv s ↦ ?_, fun hv x hxS ↦ ?_⟩
  · rw [restrictFun_apply]
    exact hv ⟨s.1, hSX s.2⟩ s.2
  · simpa [restrictFun_apply] using hv ⟨x.1, hxS⟩

/-- **Lemma 14** (`lemma:intlbd`): For any sequence `(S i)_{i ∈ ℕ}` of subsets, the intersection
`⋂ i, Λ_{Φ|S i}` equals `Λ_{Φ|⋃ i, S i}`. -/
theorem lemma_intlbd {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    (⋂ i : ℕ, lambdaSet Φ (S i)) = lambdaSet Φ (⋃ i : ℕ, S i) := by
  apply Subset.antisymm
  · intro v hv
    rw [mem_lambdaSet_iff]
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_lambdaSet_iff.mp (mem_iInter.mp hv i) x hxi
  · exact subset_iInter fun i ↦ lambdaSet_anti Φ (subset_iUnion S i)

/-- **Lemma 15** (`lemma:LFclo`): For any `Φ : X → ℝᵐ` and any `S ⊆ ℝⁿ`, the restricted dual
parameter set `Λ_{Φ|S}` is closed in `ℝᵐ` as an intersection of closed half-spaces (holding even
without requiring continuity of `Φ`). -/
theorem lemma_LFclo {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (lambdaSet Φ S) := by
  have heq : lambdaSet Φ S =
      ⋂ (x : X) (_ : (x : EuclideanSpace ℝ (Fin n)) ∈ S),
        {v : EuclideanSpace ℝ (Fin m) | inner ℝ v (Φ x) ≤ 1} := by
    ext v
    simp [mem_lambdaSet_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- For any `Φ : X → ℝᵐ`, the full dual parameter set `Λ_Φ` is closed in `ℝᵐ`. -/
theorem isClosed_lambdaFull {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    IsClosed (lambdaFull Φ) := by
  rw [← lambdaSet_self Φ]
  exact lemma_LFclo Φ X

private lemma zero_mem_lambdaFull {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ lambdaFull Φ :=
  mem_lambdaFull_iff.mpr fun _ ↦ by simp

/-! ### Minimal constraints and compactness (`lemma:mincomp`, `cor:seccomp`) -/

private lemma isMinimalConstraint_of_isCompact_lambdaFull {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ_prop : IsProperConstraint X H Φ)
    (hcomp : IsCompact (lambdaFull Φ)) :
    IsMinimalConstraint X H Φ := by
  rw [lemma_prominiff hΦ_prop]
  by_contra hnot_li
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨α, hα_sum, i₀, hα_ne⟩ := hnot_li
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 α
  have hw_ne : w ≠ 0 := fun h0 ↦ hα_ne (by simpa [w] using congr_arg (fun u ↦ u i₀) h0)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hinner_zero : ∀ x : X, inner ℝ w (Φ x) = 0 := fun x ↦ by
    have hx := congr_fun hα_sum x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [PiLp.inner_apply]
    simpa [w, mul_comm] using hx
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hcomp.isBounded
  let t : ℝ := (max C 0 + 1) / ‖w‖
  have ht_pos : 0 < t := div_pos (by positivity) hw_pos
  have ht_mem : t • w ∈ lambdaFull Φ := mem_lambdaFull_iff.mpr fun x ↦ by
    rw [real_inner_smul_left, hinner_zero x, mul_zero]
    exact zero_le_one
  have hle : ‖t • w‖ ≤ C := by
    have hball := hC ht_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hw_pos.ne'] at hle
  linarith [le_max_left C 0]

private lemma exists_finite_matching_isCompact_of_minimal {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ_min : IsMinimalConstraint X H Φ) :
    ∃ Sstar : Set (EuclideanSpace ℝ (Fin n)),
      Sstar.Finite ∧ IsMatchingSet X H Sstar ∧ IsCompact (lambdaSet Φ Sstar) := by
  classical
  have hΦ : IsConstraint X H Φ := (isMinimalConstraint_iff.mp hΦ_min).1
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ fun x : X ↦ Φ x i) :=
    (lemma_prominiff hΦ_min.isProperConstraint).mp hΦ_min
  obtain ⟨S₀, hS₀_fin, _, hli₀⟩ :=
    (linearIndependent_iff_exists_finite_subset (fun i : Fin m ↦ fun x : X ↦ Φ x i)).mp hli
  obtain ⟨Sstar, hSstar_fin, hsub₀, hSstar_match⟩ :=
    (lemma_finprocont.{0} hX hH).2 (Subtype.val '' S₀) (hS₀_fin.image _)
      (Subtype.coe_image_subset X S₀)
  obtain ⟨hSstar_closed, hSstarX, _⟩ := isMatchingSet_iff.mp hSstar_match
  have _ : Finite Sstar := hSstar_fin.to_subtype
  cases nonempty_fintype Sstar
  let Φstar : Sstar → EuclideanSpace ℝ (Fin m) := restrictFun hSstarX Φ
  have hHSstar_prop : IsProperlyConstrained Sstar (restrictHyp H Sstar) :=
    (lemma_comsupp hX hH hSstar_match.isCompatibleSet).mp hSstar_match
  have hΦstar_con : IsConstraint Sstar (restrictHyp H Sstar) Φstar :=
    ((lemma_Hsfic hX hΦ hSstar_closed hSstarX).2 hSstar_match.isCompatibleSet).2.1
  obtain ⟨A_bnd, _, hA_le⟩ :=
    ((lemma_finicovpro hSstar_closed hHSstar_prop.isFinitelyConstrained).2 hHSstar_prop).2
  let r : ℕ := Fintype.card Sstar
  let e : Fin r ≃ Sstar := (Fintype.equivFin Sstar).symm
  let v : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦ Φstar (e j)
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range v)
    have horth_bot : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      rw [Submodule.mem_orthogonal] at hw
      have hdep : ∑ i : Fin m, w i • (fun x : S₀ ↦ Φ x.1 i) = 0 := by
        ext x
        have hx_star : (x.1 : EuclideanSpace ℝ (Fin n)) ∈ Sstar := hsub₀ ⟨x.1, x.2, rfl⟩
        let s : Sstar := ⟨x.1.1, hx_star⟩
        have hws : inner ℝ w (Φstar s) = 0 := by
          rw [real_inner_comm]
          exact hw (Φstar s) (Submodule.subset_span ⟨e.symm s, by simp [v]⟩)
        have hwx : inner ℝ w (Φ x.1) = 0 := by
          simpa [Φstar, restrictFun_apply, show (⟨s.1, hSstarX s.2⟩ : X) = x.1 from
            Subtype.ext rfl] using hws
        rw [PiLp.inner_apply] at hwx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa [mul_comm] using hwx
      have hw_zero := Fintype.linearIndependent_iff.mp hli₀ (fun i ↦ w i) hdep
      ext i
      exact hw_zero i
    calc
      K = Kᗮᗮ := K.orthogonal_orthogonal.symm
      _ = (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin m)))ᗮ := by rw [horth_bot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  have hbdd_box := lemma_boundedL v hspan (fun j ↦ 1 - A_bnd (e j)) (fun _ ↦ 1)
  have hsub_box : lambdaFull Φstar ⊆
      {w : EuclideanSpace ℝ (Fin m) |
        ∀ j : Fin r, inner ℝ w (v j) ∈ Set.Icc (1 - A_bnd (e j)) 1} := by
    intro w hw j
    have hmem_e :=
      (dualEVar_mem_eVars_and_expect_eq_one hSstar_closed hΦstar_con hw).1
    have hle_A : dualEVar Φstar w (e j) ≤ A_bnd (e j) := hA_le _ hmem_e (e j)
    rw [dualEVar_apply] at hle_A
    exact ⟨by dsimp [v]; linarith, mem_lambdaFull_iff.mp hw (e j)⟩
  have hcomp_full : IsCompact (lambdaFull Φstar) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_lambdaFull Φstar)
      (hbdd_box.subset hsub_box)
  refine ⟨Sstar, hSstar_fin, hSstar_match, ?_⟩
  rwa [lambdaSet_eq_lambdaFull_restrictFun hSstarX Φ]

private lemma matching_and_compact_of_core {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    {Sstar : Set (EuclideanSpace ℝ (Fin n))} (hSstar_match : IsMatchingSet X H Sstar)
    (hcomp_star : IsCompact (lambdaSet Φ Sstar)) :
    (∀ S : Set (EuclideanSpace ℝ (Fin n)), Sstar ⊆ S → S ⊆ X →
      IsCompact (lambdaSet Φ S)) ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin n)), IsClosed S → Sstar ⊆ S → S ⊆ X →
      IsMatchingSet X H S) := by
  refine ⟨fun S hsub _ ↦ hcomp_star.of_isClosed_subset (lemma_LFclo Φ S) (lambdaSet_anti Φ hsub),
    fun S hS_closed hsub hSX ↦ ?_⟩
  obtain ⟨hSstar_closed, hSstarX, _⟩ := isMatchingSet_iff.mp hSstar_match
  let Φstar : Sstar → EuclideanSpace ℝ (Fin m) := restrictFun hSstarX Φ
  have hHSstar_prop : IsProperlyConstrained Sstar (restrictHyp H Sstar) :=
    (lemma_comsupp hX hH hSstar_match.isCompatibleSet).mp hSstar_match
  have hΦstar_con : IsConstraint Sstar (restrictHyp H Sstar) Φstar :=
    ((lemma_Hsfic hX hΦ hSstar_closed hSstarX).2 hSstar_match.isCompatibleSet).2.1
  have hΦstar_prop : IsProperConstraint Sstar (restrictHyp H Sstar) Φstar :=
    ((lemma_finicovpro hSstar_closed hHSstar_prop.isFinitelyConstrained).2 hHSstar_prop).1
      Φstar hΦstar_con
  have hcomp_full : IsCompact (lambdaFull Φstar) := by
    rwa [← lambdaSet_eq_lambdaFull_restrictFun hSstarX Φ]
  have hΦstar_min : IsMinimalConstraint Sstar (restrictHyp H Sstar) Φstar :=
    isMinimalConstraint_of_isCompact_lambdaFull hΦstar_prop hcomp_full
  have h0_int_star : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (convexHull ℝ (Set.range Φstar)) :=
    (isMinimalConstraint_iff.mp hΦstar_min).2
  have hrange_sub : Set.range Φstar ⊆ Set.range (restrictFun hSX Φ) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨s.1, hsub s.2⟩, by simp [Φstar, restrictFun_apply]⟩
  have h0_int_S :
      (0 : EuclideanSpace ℝ (Fin m)) ∈
        interior (convexHull ℝ (Set.range (restrictFun hSX Φ))) :=
    interior_mono (convexHull_mono hrange_sub) h0_int_star
  have hS_compat : IsCompatibleSet X H S :=
    (lemma_Hsfic hX hΦ hS_closed hSX).1.mpr (interior_subset h0_int_S)
  have hΦS_con : IsConstraint S (restrictHyp H S) (restrictFun hSX Φ) :=
    ((lemma_Hsfic hX hΦ hS_closed hSX).2 hS_compat).2.1
  have hΦS_min : IsMinimalConstraint S (restrictHyp H S) (restrictFun hSX Φ) :=
    isMinimalConstraint_iff.mpr ⟨hΦS_con, h0_int_S⟩
  have hHS_prop : IsProperlyConstrained S (restrictHyp H S) :=
    isProperlyConstrained_iff.mpr ⟨m, restrictFun hSX Φ, hΦS_min.isProperConstraint⟩
  exact (lemma_comsupp hX hH hS_compat).mpr hHS_prop

/-- **Lemma 16** (`lemma:mincomp`): For a properly constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ` and a constraint `Φ : X → ℝᵐ`:
1. `Φ` is minimal iff `Λ_Φ` is compact.
2. `Φ` is minimal iff there exists a finite matching set `Sstar` such that `Λ_{Φ|Sstar}` is
   compact.
3. Whenever such a finite matching set `Sstar` exists, `Λ_{Φ|S}` is compact for every `S` with
   `Sstar ⊆ S ⊆ X`, and every closed `S` with `Sstar ⊆ S ⊆ X` is a matching set for `H`. -/
theorem lemma_mincomp {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ) :
    (IsMinimalConstraint X H Φ ↔ IsCompact (lambdaFull Φ)) ∧
    (IsMinimalConstraint X H Φ ↔
      ∃ Sstar : Set (EuclideanSpace ℝ (Fin n)),
        Sstar.Finite ∧ IsMatchingSet X H Sstar ∧ IsCompact (lambdaSet Φ Sstar)) ∧
    (∀ Sstar : Set (EuclideanSpace ℝ (Fin n)),
      Sstar.Finite → IsMatchingSet X H Sstar → IsCompact (lambdaSet Φ Sstar) →
        (∀ S : Set (EuclideanSpace ℝ (Fin n)), Sstar ⊆ S → S ⊆ X →
          IsCompact (lambdaSet Φ S)) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin n)), IsClosed S → Sstar ⊆ S → S ⊆ X →
          IsMatchingSet X H S)) := by
  have hΦ_prop : IsProperConstraint X H Φ :=
    ((lemma_finicovpro hX hH.isFinitelyConstrained).2 hH).1 Φ hΦ
  have hcore := fun (Sstar : Set (EuclideanSpace ℝ (Fin n))) (_ : Sstar.Finite)
      (hm : IsMatchingSet X H Sstar) (hc : IsCompact (lambdaSet Φ Sstar)) ↦
    matching_and_compact_of_core hX hH hΦ hm hc
  have hex_to_comp :
      (∃ Sstar : Set (EuclideanSpace ℝ (Fin n)),
        Sstar.Finite ∧ IsMatchingSet X H Sstar ∧ IsCompact (lambdaSet Φ Sstar)) →
      IsCompact (lambdaFull Φ) := by
    rintro ⟨Sstar, hfin, hm, hc⟩
    have hX_comp := (hcore Sstar hfin hm hc).1 X (isMatchingSet_iff.mp hm).2.1 Subset.rfl
    rwa [lambdaSet_self Φ] at hX_comp
  refine ⟨⟨fun hmin ↦ hex_to_comp (exists_finite_matching_isCompact_of_minimal hX hH hmin),
      isMinimalConstraint_of_isCompact_lambdaFull hΦ_prop⟩,
    ⟨exists_finite_matching_isCompact_of_minimal hX hH,
      fun hex ↦ isMinimalConstraint_of_isCompact_lambdaFull hΦ_prop (hex_to_comp hex)⟩,
    hcore⟩

/-- **Corollary 4** (`cor:seccomp`): For any properly constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ`, every sequence `(E_seq i)_{i ∈ ℕ}` in `dualEClass X H` admits a subsequence converging
pointwise on `X` to an element of `dualEClass X H`. -/
theorem cor_seccomp {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    (E_seq : ℕ → X → ℝ) (hE_seq : ∀ i : ℕ, E_seq i ∈ dualEClass X H) :
    ∃ (φ : ℕ → ℕ) (E : X → ℝ),
      StrictMono φ ∧ E ∈ dualEClass X H ∧
      ∀ x : X, Tendsto (fun k ↦ E_seq (φ k) x) atTop (𝓝 (E x)) := by
  obtain ⟨m, Φ, hΦ_min⟩ := lemma_prominc hH
  have hΦ : IsConstraint X H Φ := (isMinimalConstraint_iff.mp hΦ_min).1
  have hcomp : IsCompact (lambdaFull Φ) := (lemma_mincomp hX hH hΦ).1.mp hΦ_min
  have hdual_eq : dualEClass X H = dualEClassOf Φ := dualEClass_eq_dualEClassOf hX hH hΦ
  have hex : ∀ i : ℕ, ∃ v ∈ lambdaFull Φ, dualEVar Φ v = E_seq i := fun i ↦ by
    have hi := hE_seq i
    rw [hdual_eq, mem_dualEClassOf_iff] at hi
    exact hi
  choose v hv_mem hv_eq using hex
  obtain ⟨v_star, hv_star_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hv_mem
  refine ⟨φ, dualEVar Φ v_star, hφ_mono, ?_, fun x ↦ ?_⟩
  · rw [hdual_eq]
    exact mem_dualEClassOf_iff.mpr ⟨v_star, hv_star_mem, rfl⟩
  · have hfun : (fun k ↦ E_seq (φ k) x) = fun k ↦ 1 - inner ℝ (v (φ k)) (Φ x) := by
      ext k
      rw [← hv_eq (φ k), dualEVar_apply]
    rw [hfun, dualEVar_apply]
    exact tendsto_const_nhds.sub (hφ_tend.inner tendsto_const_nhds)

/-! ### Exhaustion limit helper and countable domination (`lemma:Dilemma`) -/

private lemma exists_limit_lambdaSet_of_monotone {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (Φ : X → EuclideanSpace ℝ (Fin m))
    (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hA_mono : Monotone A)
    (hA0_comp : IsCompact (lambdaSet Φ (A 0)))
    (E : X → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin m))
    (hv_lam : ∀ i, v i ∈ lambdaSet Φ (A i))
    (hv_maj : ∀ i (x : X), (x : EuclideanSpace ℝ (Fin n)) ∈ A i →
      E x ≤ 1 - inner ℝ (v i) (Φ x)) :
    ∃ v_star ∈ lambdaSet Φ (⋃ i : ℕ, A i),
      ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ ⋃ i : ℕ, A i →
        E x ≤ 1 - inner ℝ v_star (Φ x) := by
  have hv_A0 : ∀ i, v i ∈ lambdaSet Φ (A 0) :=
    fun i ↦ lambdaSet_anti Φ (hA_mono (Nat.zero_le i)) (hv_lam i)
  obtain ⟨v_star, _, φ, hφ_mono, hφ_tend⟩ := hA0_comp.tendsto_subseq hv_A0
  have hunion_eq : (⋃ j : ℕ, A (φ j)) = ⋃ i : ℕ, A i :=
    Subset.antisymm (iUnion_subset fun j ↦ subset_iUnion A (φ j))
      (iUnion_subset fun i ↦ Subset.trans (hA_mono (hφ_mono.id_le i))
        (subset_iUnion (fun j ↦ A (φ j)) i))
  have hv_inter : v_star ∈ ⋂ j : ℕ, lambdaSet Φ (A (φ j)) := by
    rw [mem_iInter]
    intro j
    refine (lemma_LFclo Φ (A (φ j))).mem_of_tendsto hφ_tend ?_
    rw [eventually_atTop]
    exact ⟨j, fun k hjk ↦ lambdaSet_anti Φ (hA_mono (hφ_mono.monotone hjk)) (hv_lam (φ k))⟩
  rw [lemma_intlbd Φ (fun j ↦ A (φ j)), hunion_eq] at hv_inter
  refine ⟨v_star, hv_inter, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  have htend_x : Tendsto (fun k ↦ 1 - inner ℝ (v (φ k)) (Φ x)) atTop
      (𝓝 (1 - inner ℝ v_star (Φ x))) :=
    tendsto_const_nhds.sub (hφ_tend.inner tendsto_const_nhds)
  refine (isClosed_Ici (a := E x)).mem_of_tendsto htend_x ?_
  rw [eventually_atTop]
  exact ⟨i, fun k hik ↦ hv_maj (φ k) x
    (hA_mono (le_trans hik (hφ_mono.id_le k)) hxi)⟩

/-- **Lemma 17** (`lemma:Dilemma`): Let `H` be a properly constrained hypothesis on a closed set
`X ⊆ ℝⁿ` and `S ⊆ X` be countable. For every `E ∈ eVars X H`, there exists `E' ∈ dualEClass X H`
such that `E x ≤ E' x` for all `x ∈ S`. -/
theorem lemma_Dilemma {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {S : Set X} (hS : S.Countable) {E : X → ℝ} (hE : E ∈ eVars X H) :
    ∃ E' ∈ dualEClass X H, ∀ x ∈ S, E x ≤ E' x := by
  classical
  have _ : Nonempty X := hH.isHypothesis.nonempty_domain.to_subtype
  let dseq : ℕ → X := TopologicalSpace.denseSeq X
  have hdseq_dense : DenseRange dseq := TopologicalSpace.denseRange_denseSeq X
  let C : Set X := S ∪ Set.range dseq
  have hC_count : C.Countable := hS.union (countable_range dseq)
  have hC_ne : C.Nonempty := ⟨dseq 0, Or.inr ⟨0, rfl⟩⟩
  obtain ⟨x_seq, hx_seq⟩ := hC_count.exists_eq_range hC_ne
  have hS_sub_range : S ⊆ Set.range x_seq := hx_seq ▸ subset_union_left
  have hx_dense : Dense (Set.range x_seq) := hx_seq ▸ hdseq_dense.mono subset_union_right
  obtain ⟨m, Φ, hΦ_min⟩ := lemma_prominc hH
  have hΦ : IsConstraint X H Φ := (isMinimalConstraint_iff.mp hΦ_min).1
  have hΦ_cont : Continuous Φ := (isConstraint_iff.mp hΦ).2.1
  obtain ⟨S0, hS0_fin, hS0_match, hS0_comp⟩ := (lemma_mincomp hX hH hΦ).2.1.mp hΦ_min
  have hex_T : ∀ i : ℕ, ∃ T : Set (EuclideanSpace ℝ (Fin n)),
      T.Finite ∧ {(x_seq i : EuclideanSpace ℝ (Fin n))} ⊆ T ∧ IsMatchingSet X H T :=
    fun i ↦ (lemma_finprocont.{0} hX hH).2 {(x_seq i : EuclideanSpace ℝ (Fin n))}
      (finite_singleton _) (singleton_subset_iff.mpr (x_seq i).2)
  choose T hT_fin hT_mem hT_match using hex_T
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n))
    | 0 => S0
    | j + 1 => T j
  have hU_fin : ∀ j, (U j).Finite
    | 0 => hS0_fin
    | j + 1 => hT_fin j
  have hU_match : ∀ j, IsMatchingSet X H (U j)
    | 0 => hS0_match
    | j + 1 => hT_match j
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⋃ j ∈ Finset.range (i + 2), U j
  have hA_mono : Monotone A := fun i k hik ↦
    biUnion_mono (Finset.range_mono (by omega)) fun _ _ ↦ Subset.rfl
  have hS0_sub_A0 : S0 ⊆ A 0 :=
    fun _ hz ↦ mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hz⟩
  have hA0_comp : IsCompact (lambdaSet Φ (A 0)) :=
    hS0_comp.of_isClosed_subset (lemma_LFclo Φ (A 0)) (lambdaSet_anti Φ hS0_sub_A0)
  have hA_fin : ∀ i, (A i).Finite := fun i ↦
    (Finset.range (i + 2)).finite_toSet.biUnion fun j _ ↦ hU_fin j
  have hA_match : ∀ i, IsMatchingSet X H (A i) := fun i ↦
    (lemma_finprocont hX hH).1 (Finset.range (i + 2)) U
      (Finset.nonempty_range_iff.mpr (by omega)) fun j _ ↦ hU_match j
  have hex_v : ∀ i : ℕ, ∃ v ∈ lambdaSet Φ (A i),
      ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ A i → E x ≤ 1 - inner ℝ v (Φ x) := by
    intro i
    obtain ⟨hAi_closed, hAiX, _⟩ := isMatchingSet_iff.mp (hA_match i)
    have _ : Finite (A i) := (hA_fin i).to_subtype
    have hHAi_prop : IsProperlyConstrained (A i) (restrictHyp H (A i)) :=
      (lemma_comsupp hX hH (hA_match i).isCompatibleSet).mp (hA_match i)
    have hΦAi_con : IsConstraint (A i) (restrictHyp H (A i)) (restrictFun hAiX Φ) :=
      ((lemma_Hsfic hX hΦ hAi_closed hAiX).2 (hA_match i).isCompatibleSet).2.1
    have hEAi : restrictFun hAiX E ∈ eVars (A i) (restrictHyp H (A i)) :=
      restrictFun_mem_eVars hX hAi_closed hAiX hE
    have hopt := prop_findualopt hAi_closed hHAi_prop
    obtain ⟨F, hF_mem, hF_maj⟩ := (isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp hopt).1).2
      (restrictFun hAiX E) hEAi
    rw [dualEClass_eq_dualEClassOf hAi_closed hHAi_prop hΦAi_con, mem_dualEClassOf_iff] at hF_mem
    obtain ⟨v, hv_full, rfl⟩ := hF_mem
    refine ⟨v, (lambdaSet_eq_lambdaFull_restrictFun hAiX Φ).symm ▸ hv_full, fun x hxAi ↦ ?_⟩
    have hs := hF_maj ⟨x.1, hxAi⟩
    simpa [restrictFun_apply, dualEVar_apply] using hs
  choose v hv_lam hv_maj using hex_v
  obtain ⟨v_star, hv_star_D, hv_star_maj⟩ :=
    exists_limit_lambdaSet_of_monotone Φ A hA_mono hA0_comp E v hv_lam hv_maj
  have hrange_in_D : ∀ i : ℕ, (x_seq i : EuclideanSpace ℝ (Fin n)) ∈ ⋃ k : ℕ, A k := fun i ↦
    mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨i + 1, Finset.mem_range.mpr (by omega),
      singleton_subset_iff.mp (hT_mem i)⟩⟩
  have hv_star_full : v_star ∈ lambdaFull Φ := by
    rw [mem_lambdaFull_iff]
    have hclosed_le : IsClosed {x : X | inner ℝ v_star (Φ x) ≤ 1} :=
      isClosed_le (continuous_const.inner hΦ_cont) continuous_const
    have hrange_le : Set.range x_seq ⊆ {x : X | inner ℝ v_star (Φ x) ≤ 1} := by
      rintro _ ⟨i, rfl⟩
      exact mem_lambdaSet_iff.mp hv_star_D (x_seq i) (hrange_in_D i)
    have huniv_le : (Set.univ : Set X) ⊆ {x : X | inner ℝ v_star (Φ x) ≤ 1} := by
      rw [← hx_dense.closure_eq]
      exact closure_minimal hrange_le hclosed_le
    exact fun x ↦ huniv_le (mem_univ x)
  refine ⟨dualEVar Φ v_star, ?_, fun x hxS ↦ ?_⟩
  · rw [dualEClass_eq_dualEClassOf hX hH hΦ]
    exact mem_dualEClassOf_iff.mpr ⟨v_star, hv_star_full, rfl⟩
  · obtain ⟨i, rfl⟩ := hS_sub_range hxS
    rw [dualEVar_apply]
    exact hv_star_maj (x_seq i) (hrange_in_D i)

/-! ### Optimality on compact and general closed domains (`prop:compdualopt`, `thm:dualopt`) -/

/-- **Proposition 5** (`prop:compdualopt`): If `X ⊆ ℝⁿ` is compact and `H` is a properly
constrained hypothesis on `X`, then the optimal e-class exists and coincides with
`dualEClass X H`. -/
theorem prop_compdualopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H) :
    IsOptimalEClass X H (dualEClass X H) := by
  classical
  have hX_closed : IsClosed X := hX.isClosed
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hsub_max : dualEClass X H ⊆ maxEVars X H := dualEClass_subset_maxEVars hX_closed hH
  suffices hmaj : IsMajorisingEClass X H (dualEClass X H) from
    isOptimalEClass_iff.mpr ⟨hmaj, fun _ hEe' ↦ hsub_max.trans (lemma_maxopt.1 _ hEe')⟩
  refine isMajorisingEClass_iff.mpr ⟨dualEClass_subset_eVars hX_closed H, fun E hE ↦ ?_⟩
  obtain ⟨m, Φ, hΦ_min⟩ := lemma_prominc hH
  have hΦ : IsConstraint X H Φ := (isMinimalConstraint_iff.mp hΦ_min).1
  have hΦ_cont : Continuous Φ := (isConstraint_iff.mp hΦ).2.1
  have hdual_eq : dualEClass X H = dualEClassOf Φ := dualEClass_eq_dualEClassOf hX_closed hH hΦ
  obtain ⟨M_norm, hM_norm⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp
      (isCompact_range hΦ_cont).isBounded
  let B : ℝ := max M_norm 0 + 1
  have hB_pos : 0 < B := by positivity
  have hΦ_le_B : ∀ x : X, ‖Φ x‖ ≤ B := fun x ↦ by
    have hx := hM_norm ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith [le_max_left M_norm 0]
  have _ : Nonempty (lambdaFull Φ) := ⟨⟨0, zero_mem_lambdaFull Φ⟩⟩
  let u_seq : ℕ → lambdaFull Φ := TopologicalSpace.denseSeq (lambdaFull Φ)
  have hu_dense : DenseRange u_seq := TopologicalSpace.denseRange_denseSeq (lambdaFull Φ)
  let Ehat : ℕ → X → ℝ := fun i ↦ dualEVar Φ (u_seq i).1
  have hEhat_mem : ∀ i, Ehat i ∈ dualEClass X H := fun i ↦ by
    rw [hdual_eq]
    exact mem_dualEClassOf_iff.mpr ⟨(u_seq i).1, (u_seq i).2, rfl⟩
  have hEhat_dense : ∀ F ∈ dualEClass X H, ∀ ε > 0, ∃ i : ℕ, ∀ x : X, |F x - Ehat i x| < ε := by
    intro F hF ε hε
    rw [hdual_eq, mem_dualEClassOf_iff] at hF
    obtain ⟨v, hv, rfl⟩ := hF
    obtain ⟨_, hi_ball, ⟨i, rfl⟩⟩ :=
      hu_dense.inter_open_nonempty (Metric.ball (⟨v, hv⟩ : lambdaFull Φ) (ε / B))
        Metric.isOpen_ball ⟨⟨v, hv⟩, Metric.mem_ball_self (div_pos hε hB_pos)⟩
    have hdist : ‖(u_seq i).1 - v‖ < ε / B := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hi_ball
    refine ⟨i, fun x ↦ ?_⟩
    have hdiff : dualEVar Φ v x - Ehat i x = inner ℝ ((u_seq i).1 - v) (Φ x) := by
      simp [Ehat, dualEVar_apply, inner_sub_left]
    rw [hdiff]
    calc
      |inner ℝ ((u_seq i).1 - v) (Φ x)|
        ≤ ‖(u_seq i).1 - v‖ * ‖Φ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(u_seq i).1 - v‖ * B := mul_le_mul_of_nonneg_left (hΦ_le_B x) (norm_nonneg _)
      _ < (ε / B) * B := mul_lt_mul_of_pos_right hdist hB_pos
      _ = ε := div_mul_cancel₀ ε hB_pos.ne'
  have hopt2 : ∀ ε > 0, ∃ F ∈ dualEClass X H, ∀ x : X, E x ≤ F x + ε := by
    by_contra! hopt1
    obtain ⟨ε, hε, hall⟩ := hopt1
    choose x_seq hx_seq using fun i ↦ hall (Ehat i) (hEhat_mem i)
    obtain ⟨F, hF_mem, hF_ge⟩ := lemma_Dilemma hX_closed hH (countable_range x_seq) hE
    obtain ⟨i_star, hi_star⟩ := hEhat_dense F hF_mem ε hε
    have hgt : Ehat i_star (x_seq i_star) + ε < F (x_seq i_star) :=
      (hx_seq i_star).trans_le (hF_ge (x_seq i_star) ⟨i_star, rfl⟩)
    have hlt : F (x_seq i_star) - Ehat i_star (x_seq i_star) < ε :=
      (le_abs_self _).trans_lt (hi_star (x_seq i_star))
    linarith
  choose E_seq hE_seq_mem hE_seq_le using
    fun k : ℕ ↦ hopt2 ((k + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
  obtain ⟨φ, E_star, hφ_mono, hE_star_mem, hφ_tend⟩ := cor_seccomp hX_closed hH E_seq hE_seq_mem
  refine ⟨E_star, hE_star_mem, fun x ↦ ?_⟩
  have hinv_tend : Tendsto (fun j : ℕ ↦ ((φ j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (hφ_mono.add_const 1).tendsto_atTop)
  have hsum_tend :
      Tendsto (fun j : ℕ ↦ E_seq (φ j) x + ((φ j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (E_star x)) := by
    simpa using (hφ_tend x).add hinv_tend
  exact (isClosed_Ici (a := E x)).mem_of_tendsto hsum_tend
    (Eventually.of_forall fun j ↦ hE_seq_le (φ j) x)

/-- **Theorem 1** (`thm:dualopt`): For every properly constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ`, the optimal e-class exists and coincides with the dual e-class `dualEClass X H`. -/
theorem thm_dualopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H) :
    IsOptimalEClass X H (dualEClass X H) := by
  classical
  have hsub_max : dualEClass X H ⊆ maxEVars X H := dualEClass_subset_maxEVars hX hH
  suffices hmaj : IsMajorisingEClass X H (dualEClass X H) from
    isOptimalEClass_iff.mpr ⟨hmaj, fun _ hEe' ↦ hsub_max.trans (lemma_maxopt.1 _ hEe')⟩
  refine isMajorisingEClass_iff.mpr ⟨dualEClass_subset_eVars hX H, fun E hE ↦ ?_⟩
  obtain ⟨m, Φ, hΦ_min⟩ := lemma_prominc hH
  have hΦ : IsConstraint X H Φ := (isMinimalConstraint_iff.mp hΦ_min).1
  have hmin := lemma_mincomp hX hH hΦ
  obtain ⟨Sstar, hSstar_fin, hSstar_match, hSstar_comp⟩ := hmin.2.1.mp hΦ_min
  obtain ⟨hcore_comp, hcore_match⟩ := hmin.2.2 Sstar hSstar_fin hSstar_match hSstar_comp
  have hSstarX : Sstar ⊆ X := (isMatchingSet_iff.mp hSstar_match).2.1
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (X ∩ Metric.closedBall 0 (i + 1 : ℝ)) ∪ Sstar
  have hSstar_sub_K : ∀ i, Sstar ⊆ K i := fun _ ↦ subset_union_right
  have hK_sub_X : ∀ i, K i ⊆ X := fun _ ↦ union_subset inter_subset_left hSstarX
  have hK_compact : ∀ i, IsCompact (K i) := fun i ↦
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (i + 1 : ℝ)).of_isClosed_subset
      (hX.inter Metric.isClosed_closedBall) inter_subset_right).union hSstar_fin.isCompact
  have hK_match : ∀ i, IsMatchingSet X H (K i) := fun i ↦
    hcore_match (K i) (hK_compact i).isClosed (hSstar_sub_K i) (hK_sub_X i)
  have hK_mono : Monotone K := fun i j hij ↦ by
    refine union_subset_union_left Sstar (inter_subset_inter_right X ?_)
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hK_union : (⋃ i : ℕ, K i) = X := by
    apply Subset.antisymm (iUnion_subset hK_sub_X)
    intro z hzX
    obtain ⟨i₀, hi₀⟩ := exists_nat_ge ‖z‖
    refine mem_iUnion.mpr ⟨i₀, Or.inl ⟨hzX, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hex_v : ∀ i : ℕ, ∃ v ∈ lambdaSet Φ (K i),
      ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ K i → E x ≤ 1 - inner ℝ v (Φ x) := by
    intro i
    have hKi_closed : IsClosed (K i) := (hK_compact i).isClosed
    have hHKi_prop : IsProperlyConstrained (K i) (restrictHyp H (K i)) :=
      (lemma_comsupp hX hH (hK_match i).isCompatibleSet).mp (hK_match i)
    have hΦKi_con : IsConstraint (K i) (restrictHyp H (K i)) (restrictFun (hK_sub_X i) Φ) :=
      ((lemma_Hsfic hX hΦ hKi_closed (hK_sub_X i)).2 (hK_match i).isCompatibleSet).2.1
    have hEKi : restrictFun (hK_sub_X i) E ∈ eVars (K i) (restrictHyp H (K i)) :=
      restrictFun_mem_eVars hX hKi_closed (hK_sub_X i) hE
    have hopt := prop_compdualopt (hK_compact i) hHKi_prop
    obtain ⟨F, hF_mem, hF_maj⟩ := (isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp hopt).1).2
      (restrictFun (hK_sub_X i) E) hEKi
    rw [dualEClass_eq_dualEClassOf hKi_closed hHKi_prop hΦKi_con, mem_dualEClassOf_iff] at hF_mem
    obtain ⟨v, hv_full, rfl⟩ := hF_mem
    refine ⟨v, (lambdaSet_eq_lambdaFull_restrictFun (hK_sub_X i) Φ).symm ▸ hv_full,
      fun x hxKi ↦ ?_⟩
    have hs := hF_maj ⟨x.1, hxKi⟩
    simpa [restrictFun_apply, dualEVar_apply] using hs
  choose v hv_lam hv_maj using hex_v
  have hK0_comp : IsCompact (lambdaSet Φ (K 0)) := hcore_comp (K 0) (hSstar_sub_K 0) (hK_sub_X 0)
  obtain ⟨v_star, hv_star_lam, hv_star_maj⟩ :=
    exists_limit_lambdaSet_of_monotone Φ K hK_mono hK0_comp E v hv_lam hv_maj
  rw [hK_union, lambdaSet_self Φ] at hv_star_lam
  refine ⟨dualEVar Φ v_star, ?_, fun x ↦ ?_⟩
  · rw [dualEClass_eq_dualEClassOf hX hH hΦ]
    exact mem_dualEClassOf_iff.mpr ⟨v_star, hv_star_lam, rfl⟩
  · rw [dualEVar_apply]
    exact hv_star_maj x (hK_union.symm ▸ x.2)

end Papers.arxiv_2412_21125
