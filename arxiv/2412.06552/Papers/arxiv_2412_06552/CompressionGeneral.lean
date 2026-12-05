module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.CompressionBounded
public import Papers.arxiv_2412_06552.CompressionGeneralCore
public import Papers.arxiv_2412_06552.SeparationsMaj
public import Papers.arxiv_2412_06552.SeparationsRandom
public import Papers.arxiv_2412_06552.SkewDirectSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Direct-Sum Theorems for Parity Decision Trees

Formalization of the headline direct-sum theorems and separations from `arXiv:2412.06552`:
* `theorem:bound_avgD_arbitrary_mu` and `theorem:direct_sum_for_avgD` (Section 6.2),
* `theorem:main_technical` (Section 1 / Appendix A.2),
* `equation:perfect_direct_sum_uniform` (Section 1),
* `lemma:low_distributional` and `theorem:main_distributional` (Section 1 / Appendix A.2),
* `lemma:disc-vs-dprod` (Section 1 / Section 7),
* unconditional non-degenerate joint-hypothesis witnesses for all local predicates.

## Main results

* `bound_avgD_arbitrary_mu`: `D̄_{ε+γ}(f, μ) ≤ γ + (S_ε(f, μ) + 1) · O(log(n / γ))`
  (`theorem:bound_avgD_arbitrary_mu`).
* `direct_sum_for_avgD`: `D̄_ε(f^k, μ^k) ≥ k · Ω((D̄_{ε+γ}(f, μ) - γ) / log(n / γ) - 1)`
  (`theorem:direct_sum_for_avgD`).
* `main_technical`: `D_ε(f^k, μ^k) ≥ Ω(k · δ / log(n / δ)) · (D_{ε+δ}(f, μ) - O(log(n / δ)))`
  (`theorem:main_technical`).
* `perfect_direct_sum_uniform`: `D_ε(f^k, 𝒰^k) ≥ δ · k · D_{ε+δ}(f, 𝒰)`
  (`equation:perfect_direct_sum_uniform`).
* `randComplexity_oneSixth_le_33_mul`: error amplification `R_{1/6}(g) ≤ 33 · R_{1/3}(g)`.
* `low_distributional`: if `D^×(f) > 0` then `R_{1/3}(f^k) ≥ k / 198` (`lemma:low_distributional`).
* `main_distributional`: `R_{1/3}(f^k) ≥ Ω(k / log n) · D^×(f)` (`theorem:main_distributional`).
* `disc_vs_dprod`: incomparability of `disc(f)` and `D^×(f)` (`lemma:disc-vs-dprod`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section GeneralDirectSums

variable {ι β : Type*} [Fintype ι]

/-! ### Pruned `Algorithm 5` Correctness and Efficiency (Lemmas 6.3–6.4) -/

omit [Fintype ι] in
private theorem sum_mapTree_eq {κ γ : Type*} (φ : ParityTree ι β → ParityTree κ γ)
    (cT : RandParityTree ι β) (F : ParityTree κ γ → ℝ) :
    ∑ T' ∈ (cT.mapTree φ).supportFinset, ((cT.mapTree φ).toPMF T').toReal * F T' =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * F (φ T) := by
  classical
  have hmap : ∀ T', ((cT.mapTree φ).toPMF T').toReal =
      ∑ T ∈ cT.supportFinset.filter (fun T => φ T = T'), (cT.toPMF T).toReal := by
    intro T'
    rw [RandParityTree.toPMF_mapTree, PMF.map_apply, tsum_eq_sum (s := cT.supportFinset)]
    · rw [ENNReal.toReal_sum (fun T _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : φ T = T'
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro T hT
      rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      split_ifs <;> simp [hT]
  have hstep :
      ∑ T' ∈ (cT.mapTree φ).supportFinset, ((cT.mapTree φ).toPMF T').toReal * F T' =
        ∑ T' ∈ (cT.mapTree φ).supportFinset,
          ∑ T ∈ cT.supportFinset.filter (fun T => φ T = T'), (cT.toPMF T).toReal * F (φ T) := by
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [hmap T', Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  rw [hstep, ← Finset.sum_biUnion]
  · congr 1
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hT, _⟩; exact hT
    · intro hT
      refine ⟨φ T, ?_, hT, rfl⟩
      rw [RandParityTree.mem_supportFinset, RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff]
      exact ⟨T, (RandParityTree.mem_supportFinset cT T).mp hT, rfl⟩
  · intro T₁ _ T₂ _ hne
    exact Finset.disjoint_left.mpr fun T h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Full-budget linearly-pruned `Algorithm 5` (`algorithm:convert_general_distribution`), using
`FFO` error `α = γ / max(n, 1)^2` and pruning redundant queries via `T ↦ T_{★^n}`. -/
noncomputable def convertGeneralDistPruned (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β)
    (γ : ℝ) (hγ0 : 0 < γ) : RandParityTree ι β :=
  (convertGeneralDistAux μ
    (ffoTree (Fintype.card ι) (γ / ((max (Fintype.card ι) 1 : ℝ) ^ 2)) (by positivity))
    (Fintype.card ι + 1) T ⊥ ⊤ (fun _ => TriState.unknown)).mapTree
      (pruneWithFixing (fun _ => FixingVal.star))

/-- **Lemma (`lemma:correctness_converted_general_distribution`)**: For every `γ > 0` and
every input `x : ι → ZMod 2`, `convertGeneralDistPruned μ T γ` agrees with `T` on `x` with error
probability at most `γ`. -/
theorem correctness_converted_general_distribution (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β)
    {γ : ℝ} (hγ0 : 0 < γ) :
    (convertGeneralDistPruned μ T γ hγ0).Computes γ T.eval := by
  classical
  rw [RandParityTree.computes_iff]
  intro x
  let mN : ℝ := (max (Fintype.card ι) 1 : ℝ)
  let α : ℝ := γ / (mN ^ 2)
  have hmN_ge1 : (1 : ℝ) ≤ mN := le_max_right _ _
  have hα0 : 0 < α := by positivity
  let cRaw := convertGeneralDistAux μ (ffoTree (Fintype.card ι) α hα0)
    (Fintype.card ι + 1) T ⊥ ⊤ (fun _ => TriState.unknown)
  have hmap_err : (convertGeneralDistPruned μ T γ hγ0).pointwiseErr T.eval x =
      cRaw.pointwiseErr T.eval x := by
    rw [convertGeneralDistPruned, RandParityTree.pointwiseErr_eq_sum,
      RandParityTree.pointwiseErr_eq_sum]
    have hpr : ∀ T' : ParityTree ι β,
        (pruneWithFixing (fun _ => FixingVal.star) T').eval x = T'.eval x := fun T' =>
      eval_pruneWithFixing_of_mem T' (fun _ h => FixingVal.noConfusion h)
    exact (sum_mapTree_eq (pruneWithFixing (fun _ => FixingVal.star)) cRaw
      (fun T' => if T'.eval x = T.eval x then (0 : ℝ) else 1)).trans
      (Finset.sum_congr rfl fun T' _ => by rw [hpr T'])
  rw [hmap_err]
  have herr := pointwiseErr_convertGeneralDistAux_le μ (ffoTree (Fintype.card ι) α hα0)
    (le_of_lt hα0) (fun m hm => ffoTree_computes hα0 hm) (Fintype.card ι + 1) T ⊥ ⊤
    (fun _ => TriState.unknown) x rankInvariant_root (by simp) trivial
    (fun j hj => by simp [mem_viewZero] at hj)
  have hno_ov : ∀ ρ : PartialFixing ι,
      ¬(Fintype.card ι + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T ⊥ ⊤
        (fun _ => TriState.unknown) x ρ) := fun ρ => by
    have hle := idealGeneralSteps_le_card_add_one T x ρ
    rw [idealGeneralSteps_eq] at hle
    omega
  simp only [hno_ov, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at herr
  have hu : (viewUnknown (fun _ : ι => TriState.unknown)).card = Fintype.card ι := by
    have : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
      ext j; simp [mem_viewUnknown]
    rw [this, Finset.card_univ]
  rw [hu] at herr
  have hmin : min ((Fintype.card ι + 1 : ℕ) : ℝ) (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) :=
    min_eq_right (by exact_mod_cast Nat.le_succ _)
  rw [hmin] at herr
  refine herr.trans ?_
  have hmax : (Fintype.card ι : ℝ) ≤ mN := le_max_left _ _
  have hsq : (Fintype.card ι : ℝ) ≤ mN ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < mN ^ 2 := by positivity
  calc
    (Fintype.card ι : ℝ) * (γ / (mN ^ 2))
      ≤ mN ^ 2 * (γ / (mN ^ 2)) := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = γ := mul_div_cancel₀ γ hpos.ne'

/-- **Lemma (`lemma:efficiency_converted_general_distribution`)**: For every `0`-biased product
distribution `μ`, deterministic parity tree `T`, and `γ ∈ (0, 1]`, the average query complexity of
`convertGeneralDistPruned μ T γ` under `μ` satisfies
`q̄(cT', μ) ≤ γ + (sq(T, μ) + 1) * (24 * (log₂(n + 2) + log₂(max(n, 1)^2 / γ) + 3) + 1)`. -/
theorem efficiency_converted_general_distribution {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ)
    (hzb : IsZeroBiased μ) (T : ParityTree ι β) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (convertGeneralDistPruned μ T γ hγ0).avgQueries μ ≤
      γ + (skewAvgCostZB T μ + 1) *
        (24 * (Real.logb 2 ((Fintype.card ι : ℝ) + 2) +
          Real.logb 2 (((max (Fintype.card ι) 1 : ℝ) ^ 2) / γ) + 3) + 1) := by
  classical
  let n := Fintype.card ι
  let mN : ℝ := (max n 1 : ℝ)
  let α : ℝ := γ / (mN ^ 2)
  have hmN_ge1 : (1 : ℝ) ≤ mN := le_max_right _ _
  have hmN_sq_ge1 : (1 : ℝ) ≤ mN ^ 2 := by nlinarith
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (hγ1.trans hmN_sq_ge1)
  let d_ffo : ℕ := Nat.floor (24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (1 / α) + 3))
  let cRaw := convertGeneralDistAux μ (ffoTree n α hα0)
    (n + 1) T ⊥ ⊤ (fun _ => TriState.unknown)
  have hpr_le : ∀ (T' : ParityTree ι β) (x : ι → ZMod 2),
      ((pruneWithFixing (fun _ => FixingVal.star) T').queriesMade x : ℝ) ≤
        cappedQueries n x T' := fun T' x => by
    rw [cappedQueries_eq_min, le_min_iff]
    refine ⟨?_, ?_⟩
    · exact_mod_cast queriesMade_pruneWithFixing_le T' (fun _ h => FixingVal.noConfusion h)
    · rw [queriesMade_pruneWithFixing_eq_finrank T' (fun _ h => FixingVal.noConfusion h)]
      have hle : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (maskByFixing (fun _ => FixingVal.star) '' pathQuerySet T' x)) ≤
          Module.finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le _
      rw [Module.finrank_pi] at hle
      exact_mod_cast hle
  have havg_le : (convertGeneralDistPruned μ T γ hγ0).avgQueries μ ≤
      ∑ x : ι → ZMod 2, (μ x).toReal * expectCappedQueries n x cRaw := by
    rw [convertGeneralDistPruned, RandParityTree.avgQueries_mapTree]
    simp_rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [expectCappedQueries_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun T' _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpr_le T' x) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hpt : ∀ x : ι → ZMod 2,
      expectCappedQueries n x cRaw ≤
        γ + (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1)) * ((d_ffo : ℝ) + 1) := by
    intro x
    have hq := expectCappedQueries_convertGeneralDistAux_le μ (ffoTree n α hα0) (le_of_lt hα0)
      (fun m hm => ffoTree_computes hα0 hm) (fun m => ffoTree_depth_le hα0 hα1 m)
      n (n + 1) T ⊥ ⊤ (fun _ => TriState.unknown) x rankInvariant_root (by simp) trivial
      (fun j hj => by simp [mem_viewZero] at hj)
    have hu : (viewUnknown (fun _ : ι => TriState.unknown)).card = n := by
      have : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
        ext j; simp [mem_viewUnknown]
      rw [this, Finset.card_univ]
    have hmin : min ((n + 1 : ℕ) : ℝ) (n : ℝ) = (n : ℝ) :=
      min_eq_right (by exact_mod_cast Nat.le_succ n)
    rw [hu, hmin] at hq
    have h1 : (n : ℝ) * α * (n : ℝ) ≤ γ := by
      have hnle : (n : ℝ) ≤ mN := le_max_left _ _
      have hsq : (n : ℝ) * (n : ℝ) ≤ mN ^ 2 := by nlinarith
      calc
        (n : ℝ) * (γ / (mN ^ 2)) * (n : ℝ) = ((n : ℝ) * (n : ℝ)) * (γ / (mN ^ 2)) := by ring
        _ ≤ mN ^ 2 * (γ / (mN ^ 2)) := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = γ := mul_div_cancel₀ γ (by positivity)
    have h2 :
        (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x (fun _ => TriState.unknown) ρ *
            (idealGeneralStepsAux (n + 1) T ⊥ ⊤ (fun _ => TriState.unknown) x ρ : ℝ)) ≤
          ∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1) := by
      refine Finset.sum_le_sum fun ρ _ => ?_
      rw [condFixingPartialWeight_root]
      by_cases hρ0 : (condPartialFixing μ x ρ).toReal = 0
      · simp [hρ0]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hxC : x ∈ fixSubcube ρ := by
          intro j hρj
          by_contra hx0
          have hx1 : x j = 1 := (zmod2_eq_zero_or_one _).resolve_left hx0
          apply hρ0
          rw [condPartialFixing_apply_toReal]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hx1, hρj])
        have hK := idealGeneralSteps_le_pruneWithFixing_add_one T hxC
        exact_mod_cast hK
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (d_ffo : ℝ) + 1)
    linarith
  have hd_le : (d_ffo : ℝ) ≤
      24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((mN ^ 2) / γ) + 3) := by
    have h1a : 1 / α = (mN ^ 2) / γ := by simp only [α]; field_simp
    rw [← h1a]
    have hnn : 0 ≤ 24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (1 / α) + 3) := by
      have hlog1 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
      have hlog2 : 0 ≤ Real.logb 2 (1 / α) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hα0).mpr hα1)
      linarith
    exact Nat.floor_le hnn
  have hsum_step :
      (∑ x : ι → ZMod 2, (μ x).toReal *
          ∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1)) = skewAvgCostZB T μ + 1 := by
    rw [skewAvgCostZB_eq_expect_condPartialFixing T hprod hzb]
    have hinner : ∀ x : ι → ZMod 2,
        (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1)) =
          (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            ((pruneWithFixing ρ T).queriesMade x : ℝ)) + 1 := fun x => by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, PMF.sum_toReal]
    simp_rw [hinner, mul_add, mul_one, Finset.sum_add_distrib, PMF.sum_toReal]
  calc
    (convertGeneralDistPruned μ T γ hγ0).avgQueries μ
      ≤ ∑ x : ι → ZMod 2, (μ x).toReal * expectCappedQueries n x cRaw := havg_le
    _ ≤ ∑ x : ι → ZMod 2, (μ x).toReal *
          (γ + (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
            (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1)) * ((d_ffo : ℝ) + 1)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = γ + (skewAvgCostZB T μ + 1) * ((d_ffo : ℝ) + 1) := by
        have hrew : ∀ x : ι → ZMod 2,
            (μ x).toReal * (γ + (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
              (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1)) * ((d_ffo : ℝ) + 1)) =
            (μ x).toReal * γ +
            ((μ x).toReal * (∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
              (((pruneWithFixing ρ T).queriesMade x : ℝ) + 1))) * ((d_ffo : ℝ) + 1) :=
          fun _ => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul,
          hsum_step]
    _ ≤ γ + (skewAvgCostZB T μ + 1) *
          (24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((mN ^ 2) / γ) + 3) + 1) := by
        have hnn : 0 ≤ skewAvgCostZB T μ + 1 := by
          rw [← hsum_step]
          exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by positivity))
        have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hd_le 1) hnn
        linarith

/-! ### Average-Case Direct Sum for Arbitrary Product Distributions (`§6.2`) -/

/-- **Theorem (`theorem:bound_avgD_arbitrary_mu`)**: For every function `f : (ι → ZMod 2) → β`,
product distribution `μ`, `ε ≥ 0`, and `γ ∈ (0, 1]`,
`D̄_{ε+γ}(f, μ) ≤ γ + (S_ε(f, μ) + 1) · (24 · (log₂(n + 2) + log₂(max(n, 1)² / γ) + 3) + 1)`. -/
theorem bound_avgD_arbitrary_mu {ε γ : ℝ} (hε : 0 ≤ ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : (ι → ZMod 2) → β) {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) :
    avgDistComplexity (ε + γ) f μ ≤
      γ + (skewComplexity ε f μ + 1) *
        (24 * (Real.logb 2 ((Fintype.card ι : ℝ) + 2) +
          Real.logb 2 (((max (Fintype.card ι) 1 : ℝ) ^ 2) / γ) + 3) + 1) := by
  classical
  set s := flipVec μ
  rw [← avgDistComplexity_shift s, ← skewComplexity_shift_flipVec]
  set f' := shiftFunc s f
  set μ' := shiftDist s μ
  have hprod' : IsProductDist μ' := isProductDist_shiftDist s hprod
  have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
  let n := Fintype.card ι
  let mN : ℝ := (max n 1 : ℝ)
  let C : ℝ := 24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((mN ^ 2) / γ) + 3) + 1
  have hmN_ge1 : (1 : ℝ) ≤ mN := le_max_right _ _
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ Real.logb 2 ((mN ^ 2) / γ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hγ0).mpr (by nlinarith))
    dsimp only [C]; linarith
  have hdiv : (avgDistComplexity (ε + γ) f' μ' - γ) / C - 1 ≤ skewComplexity ε f' μ' := by
    rw [le_skewComplexity_iff hε]
    intro cT hcT
    rw [skewAvgCost_eq_of_isZeroBiased cT hzb']
    let cT' : RandParityTree ι β := cT.bind fun T => convertGeneralDistPruned μ' T γ hγ0
    have herr' : cT'.errProb μ' f' ≤ ε + γ := by
      rw [RandParityTree.errProb_bind]
      have hterm : ∀ T ∈ cT.supportFinset,
          (convertGeneralDistPruned μ' T γ hγ0).errProb μ' f' ≤ T.errProb μ' f' + γ := by
        intro T _
        rw [RandParityTree.errProb_eq_expect_pointwiseErr, ParityTree.errProb_eq_sum]
        have hpt : ∀ x : ι → ZMod 2,
            (convertGeneralDistPruned μ' T γ hγ0).pointwiseErr f' x ≤
              (if T.eval x = f' x then (0 : ℝ) else 1) + γ := fun x => by
          have hcorr := (RandParityTree.computes_iff _ _ _).mp
            (correctness_converted_general_distribution μ' T hγ0) x
          by_cases heq : T.eval x = f' x
          · simp only [heq, ↓reduceIte, zero_add]
            have hpt_eq : (convertGeneralDistPruned μ' T γ hγ0).pointwiseErr f' x =
                (convertGeneralDistPruned μ' T γ hγ0).pointwiseErr T.eval x := by
              simp only [RandParityTree.pointwiseErr_eq_sum, heq]
            rwa [hpt_eq]
          · simp only [heq, ↓reduceIte]
            have hle1 := (convertGeneralDistPruned μ' T γ hγ0).pointwiseErr_le_one f' x
            linarith
        calc
          ∑ x : ι → ZMod 2, (μ' x).toReal * (convertGeneralDistPruned μ' T γ hγ0).pointwiseErr f' x
            ≤ ∑ x : ι → ZMod 2, (μ' x).toReal *
                ((if T.eval x = f' x then (0 : ℝ) else 1) + γ) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
          _ = (∑ x : ι → ZMod 2, (μ' x).toReal * if T.eval x = f' x then (0 : ℝ) else 1) + γ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      calc
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            (convertGeneralDistPruned μ' T γ hγ0).errProb μ' f'
          ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (T.errProb μ' f' + γ) :=
            Finset.sum_le_sum fun T hT =>
              mul_le_mul_of_nonneg_left (hterm T hT) ENNReal.toReal_nonneg
        _ = cT.errProb μ' f' + γ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              cT.sum_supportFinset_toReal, one_mul, RandParityTree.errProb_eq]
        _ ≤ ε + γ := by linarith
    have hq' : cT'.avgQueries μ' ≤ γ + (skewAvgCostZBRand cT μ' + 1) * C := by
      rw [RandParityTree.avgQueries_bind, skewAvgCostZBRand_eq]
      calc
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            (convertGeneralDistPruned μ' T γ hγ0).avgQueries μ'
          ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (γ + (skewAvgCostZB T μ' + 1) * C) :=
            Finset.sum_le_sum fun T _ =>
              mul_le_mul_of_nonneg_left
                (efficiency_converted_general_distribution hprod' hzb' T hγ0 hγ1)
                ENNReal.toReal_nonneg
        _ = γ + ((∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * skewAvgCostZB T μ') + 1) * C := by
            have hrew : ∀ T : ParityTree ι β,
                (cT.toPMF T).toReal * (γ + (skewAvgCostZB T μ' + 1) * C) =
                  (cT.toPMF T).toReal * (γ + C) +
                  ((cT.toPMF T).toReal * skewAvgCostZB T μ') * C := fun _ => by ring
            simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
              cT.sum_supportFinset_toReal, one_mul]
            ring
    have hle := (avgDistComplexity_le_avgQueries herr').trans hq'
    have hsub : avgDistComplexity (ε + γ) f' μ' - γ ≤ (skewAvgCostZBRand cT μ' + 1) * C := by
      linarith
    have hdiv' : (avgDistComplexity (ε + γ) f' μ' - γ) / C ≤ skewAvgCostZBRand cT μ' + 1 :=
      (div_le_iff₀ hC_pos).mpr hsub
    linarith
  have h1 : (avgDistComplexity (ε + γ) f' μ' - γ) / C ≤ skewComplexity ε f' μ' + 1 := by linarith
  have h2 : avgDistComplexity (ε + γ) f' μ' - γ ≤ (skewComplexity ε f' μ' + 1) * C :=
    (div_le_iff₀ hC_pos).mp h1
  linarith

/-- **Theorem (`theorem:direct_sum_for_avgD`)**: For every function `f : (ι → ZMod 2) → β`,
product distribution `μ`, `ε ≥ 0`, `γ ∈ (0, 1]`, and `k : ℕ`,
`D̄_ε(f^k, μ^k) ≥
  k · ((D̄_{ε+γ}(f, μ) - γ) / (24 · (log₂(n+2) + log₂(max(n,1)²/γ) + 3) + 1) - 1)`. -/
theorem direct_sum_for_avgD {ε γ : ℝ} (hε : 0 ≤ ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (f : (ι → ZMod 2) → β) {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) (k : ℕ) :
    (k : ℝ) * ((avgDistComplexity (ε + γ) f μ - γ) /
        (24 * (Real.logb 2 ((Fintype.card ι : ℝ) + 2) +
          Real.logb 2 (((max (Fintype.card ι) 1 : ℝ) ^ 2) / γ) + 3) + 1) - 1) ≤
      avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) := by
  let n := Fintype.card ι
  let mN : ℝ := (max n 1 : ℝ)
  let C : ℝ := 24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((mN ^ 2) / γ) + 3) + 1
  have hmN_ge1 : (1 : ℝ) ≤ mN := le_max_right _ _
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ Real.logb 2 ((mN ^ 2) / γ) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hγ0).mpr (by nlinarith))
    dsimp only [C]; linarith
  have hb := bound_avgD_arbitrary_mu hε hγ0 hγ1 f hprod
  have hskew : (avgDistComplexity (ε + γ) f μ - γ) / C - 1 ≤ skewComplexity ε f μ := by
    have h1 : (avgDistComplexity (ε + γ) f μ - γ) / C ≤ skewComplexity ε f μ + 1 :=
      (div_le_iff₀ hC_pos).mpr (by linarith)
    linarith
  calc
    (k : ℝ) * ((avgDistComplexity (ε + γ) f μ - γ) / C - 1)
      ≤ (k : ℝ) * skewComplexity ε f μ := mul_le_mul_of_nonneg_left hskew (Nat.cast_nonneg k)
    _ ≤ skewComplexity ε (directSumFun k f) (prodPowDist k μ) := direct_sum_skew hε f hprod k
    _ ≤ avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) :=
        skewComplexity_le_avgDistComplexity hε (directSumFun k f) (isProductDist_prodPowDist hprod)

/-! ### Worst-Case Technical Direct Sum (`theorem:main_technical`) -/

/-- **Theorem (`theorem:main_technical`)**: For every function `f : (ι → ZMod 2) → β`, product
distribution `μ`, `ε ≥ 0`, `δ ∈ (0, 1]`, and `k : ℕ`, with `L = log₂((n + 2) / δ)`,
`D_ε(f^k, μ^k) ≥ (k · δ / (290 · L)) · (D_{ε+δ}(f, μ) - 145 · L)`. -/
theorem main_technical {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (f : (ι → ZMod 2) → β) {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) (k : ℕ) :
    let L : ℝ := Real.logb 2 (((Fintype.card ι : ℝ) + 2) / δ)
    ((k : ℝ) * δ / (290 * L)) * ((distComplexity (ε + δ) f μ : ℝ) - 145 * L) ≤
      (distComplexity ε (directSumFun k f) (prodPowDist k μ) : ℝ) := by
  classical
  let n := Fintype.card ι
  let L : ℝ := Real.logb 2 (((n : ℝ) + 2) / δ)
  have hL_ge1 : (1 : ℝ) ≤ L := by
    have h2 : (2 : ℝ) ≤ ((n : ℝ) + 2) / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at hlog
  have hL_pos : 0 < L := by linarith
  -- First prove `(D_{ε+δ}(f, μ) - 145 L) * (δ / (290 L)) ≤ S_ε(f, μ)` via capped `Algorithm 5`!
  have hskew_bd : (δ / (290 * L)) * ((distComplexity (ε + δ) f μ : ℝ) - 145 * L) ≤
      skewComplexity ε f μ := by
    set s := flipVec μ
    rw [← distComplexity_shift s, ← skewComplexity_shift_flipVec]
    set f' := shiftFunc s f
    set μ' := shiftDist s μ
    have hprod' : IsProductDist μ' := isProductDist_shiftDist s hprod
    have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
    rw [le_skewComplexity_iff hε]
    intro cT hcT
    rw [skewAvgCost_eq_of_isZeroBiased cT hzb']
    set sq : ℝ := skewAvgCostZBRand cT μ'
    have hsq_nn : 0 ≤ sq := by
      rw [show sq = skewAvgCostZBRand cT μ' from rfl, skewAvgCostZBRand_eq]
      refine Finset.sum_nonneg fun T _ => mul_nonneg ENNReal.toReal_nonneg ?_
      rw [skewAvgCostZB_eq]
      refine Finset.sum_nonneg fun ρ _ => mul_nonneg ENNReal.toReal_nonneg ?_
      rw [ParityTree.avgQueries_eq_sum]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    let α : ℝ := δ / (2 * ((n : ℝ) + 1))
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    let d_ffo : ℕ := Nat.floor (24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (1 / α) + 3))
    have hd_le : (d_ffo : ℝ) + 1 ≤ 145 * L := by
      have hlog1 : Real.logb 2 ((n : ℝ) + 2) ≤ L := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        rw [le_div_iff₀ hδ0]; nlinarith
      have hlog2 : Real.logb 2 (1 / α) ≤ 1 + L := by
        have h1a : 1 / α ≤ 2 * (((n : ℝ) + 2) / δ) := by
          have h1 : 1 / α = 2 * ((n : ℝ) + 1) / δ := by simp only [α]; field_simp
          rw [h1, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) hδ0.le) (by norm_num)
        have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1a
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at hl
        exact hl
      have hnn : 0 ≤ 24 * (Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (1 / α) + 3) := by
        have hl1 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
        have hl2 : 0 ≤ Real.logb 2 (1 / α) :=
          Real.logb_nonneg (by norm_num) ((one_le_div hα0).mpr hα1)
        linarith
      have hfl := Nat.floor_le hnn
      linarith
    let M : ℕ := Nat.floor ((2 / δ) * sq)
    let budget : ℕ := M + 1
    let cT' : RandParityTree ι β :=
      cT.bind fun T => convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
        (fun _ => TriState.unknown)
    -- Depth bound on `cT'`
    have hcT'_dep : cT'.depth ≤ budget * (d_ffo + 1) := by
      rw [RandParityTree.depth_le_iff]
      intro T' hT'
      rw [RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT'
      obtain ⟨T, _, hT'⟩ := hT'
      exact (RandParityTree.le_depth hT').trans
        (depth_convertGeneralDistAux_le μ' (ffoTree n α hα0) (ffoTree_depth_le hα0 hα1)
          budget T ⊥ ⊤ (fun _ => TriState.unknown))
    -- Error bound `cT'.errProb μ' f' ≤ ε + δ`
    have hcT'_err : cT'.errProb μ' f' ≤ ε + δ := by
      rw [RandParityTree.errProb_bind]
      have hT_err : ∀ T : ParityTree ι β,
          (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
            (fun _ => TriState.unknown)).errProb μ' f' ≤
            T.errProb μ' f' + δ / 2 +
              ∑ x : ι → ZMod 2, (μ' x).toReal *
                ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                  if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 := by
        intro T
        rw [RandParityTree.errProb_eq_expect_pointwiseErr, ParityTree.errProb_eq_sum]
        have hpt : ∀ x : ι → ZMod 2,
            (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
                (fun _ => TriState.unknown)).pointwiseErr f' x ≤
              (if T.eval x = f' x then (0 : ℝ) else 1) + δ / 2 +
                ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                  if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 := fun x => by
          have herr := pointwiseErr_convertGeneralDistAux_le μ' (ffoTree n α hα0) (le_of_lt hα0)
            (fun m hm => ffoTree_computes hα0 hm) budget T ⊥ ⊤ (fun _ => TriState.unknown) x
            rankInvariant_root (by simp) trivial (fun j hj => by simp [mem_viewZero] at hj)
          have hu : (viewUnknown (fun _ : ι => TriState.unknown)).card = n := by
            have : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
              ext j; simp [mem_viewUnknown]
            rw [this, Finset.card_univ]
          rw [hu] at herr
          have hna : (min budget n : ℝ) * α ≤ δ / 2 := by
            have h1 : (min budget n : ℝ) ≤ (n : ℝ) + 1 := by
              have : min budget n ≤ n + 1 := (Nat.min_le_right _ _).trans (Nat.le_succ _)
              exact_mod_cast this
            calc
              (min budget n : ℝ) * (δ / (2 * ((n : ℝ) + 1)))
                ≤ ((n : ℝ) + 1) * (δ / (2 * ((n : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = δ / 2 := by field_simp
          have hsum_eq :
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ' x (fun _ => TriState.unknown) ρ *
                  if budget < idealGeneralStepsAux (n + 1) T ⊥ ⊤ (fun _ => TriState.unknown) x ρ
                  then (1 : ℝ) else 0) =
                ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                  if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun ρ _ => by rw [condFixingPartialWeight_root]; rfl
          rw [hsum_eq] at herr
          by_cases heq : T.eval x = f' x
          · simp only [heq, ↓reduceIte, zero_add]
            have hpt_eq :
                (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
                  (fun _ => TriState.unknown)).pointwiseErr f' x =
                (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
                  (fun _ => TriState.unknown)).pointwiseErr T.eval x := by
              simp only [RandParityTree.pointwiseErr_eq_sum, heq]
            rw [hpt_eq]
            exact herr.trans (add_le_add hna le_rfl)
          · simp only [heq, ↓reduceIte]
            have hle1 := (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
              (fun _ => TriState.unknown)).pointwiseErr_le_one f' x
            have hnn : 0 ≤ ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
            linarith
        calc
          ∑ x : ι → ZMod 2, (μ' x).toReal *
              (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
                (fun _ => TriState.unknown)).pointwiseErr f' x
            ≤ ∑ x : ι → ZMod 2, (μ' x).toReal *
                ((if T.eval x = f' x then (0 : ℝ) else 1) + δ / 2 +
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
          _ = (∑ x : ι → ZMod 2, (μ' x).toReal * if T.eval x = f' x then (0 : ℝ) else 1) +
                δ / 2 +
                ∑ x : ι → ZMod 2, (μ' x).toReal *
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      -- Markov bound on the overflow tail `Pr[budget < K(T, x, ρ)] ≤ δ / 2`!
      have htail :
          (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              ∑ x : ι → ZMod 2, (μ' x).toReal *
                ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                  if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0) ≤ δ / 2 := by
        have hsq_eq :
            sq = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              ∑ x : ι → ZMod 2, (μ' x).toReal *
                ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                  ((pruneWithFixing ρ T).queriesMade x : ℝ) := by
          rw [show sq = skewAvgCostZBRand cT μ' from rfl, skewAvgCostZBRand_eq]
          refine Finset.sum_congr rfl fun T _ => by
            rw [skewAvgCostZB_eq_expect_condPartialFixing T hprod' hzb']
        have hstep_le : ∀ (T : ParityTree ι β) (x : ι → ZMod 2) (ρ : PartialFixing ι),
            (condPartialFixing μ' x ρ).toReal *
                (if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0) ≤
              (condPartialFixing μ' x ρ).toReal *
                if (2 / δ) * sq < ((pruneWithFixing ρ T).queriesMade x : ℝ) then (1 : ℝ)
                else 0 := by
          intro T x ρ
          by_cases hρ0 : (condPartialFixing μ' x ρ).toReal = 0
          · simp [hρ0]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hxC : x ∈ fixSubcube ρ := by
              intro j hρj
              by_contra hx0
              have hx1 : x j = 1 := (zmod2_eq_zero_or_one _).resolve_left hx0
              apply hρ0
              rw [condPartialFixing_apply_toReal]
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hx1, hρj])
            have hK := idealGeneralSteps_le_pruneWithFixing_add_one T hxC
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              have hlt : (2 / δ) * sq < (budget : ℝ) := by
                dsimp only [budget]; push_cast; exact Nat.lt_floor_add_one _
              have hle : (budget : ℝ) ≤ ((pruneWithFixing ρ T).queriesMade x : ℝ) := by
                exact_mod_cast (show budget ≤ (pruneWithFixing ρ T).queriesMade x by omega)
              linarith
            · norm_num
            · exact le_rfl
        have hstep1 :
            (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ' x).toReal *
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0) ≤
              ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ' x).toReal *
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if (2 / δ) * sq < ((pruneWithFixing ρ T).queriesMade x : ℝ) then (1 : ℝ)
                    else 0 :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ρ _ => hstep_le T x ρ) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
        by_cases hsq0 : sq = 0
        · refine hstep1.trans ?_
          have h0 :
              (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                  ∑ x : ι → ZMod 2, (μ' x).toReal *
                    ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                      if (2 / δ) * sq < ((pruneWithFixing ρ T).queriesMade x : ℝ) then (1 : ℝ)
                      else 0) ≤ sq := by
            refine le_trans (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) hsq_eq.ge
            split_ifs with hlt
            · rw [hsq0, mul_zero] at hlt
              have hpos : 1 ≤ (pruneWithFixing ρ T).queriesMade x := by
                by_contra! hz
                have : (pruneWithFixing ρ T).queriesMade x = 0 := by omega
                rw [this, Nat.cast_zero] at hlt; linarith
              exact_mod_cast hpos
            · exact Nat.cast_nonneg _
          linarith
        · have hsq_pos : 0 < sq := lt_of_le_of_ne hsq_nn (Ne.symm hsq0)
          refine hstep1.trans ?_
          have hmk :
              (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                  ∑ x : ι → ZMod 2, (μ' x).toReal *
                    ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                      if (2 / δ) * sq < ((pruneWithFixing ρ T).queriesMade x : ℝ) then (1 : ℝ)
                      else 0) ≤
                (δ / (2 * sq)) * sq := by
            rw [congrArg ((δ / (2 * sq)) * ·) hsq_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun T _ => ?_
            rw [← mul_assoc, mul_comm (δ / (2 * sq)), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_assoc, mul_comm (δ / (2 * sq)), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ρ _ => ?_
            rw [← mul_assoc, mul_comm (δ / (2 * sq)), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hlt
            · have : (1 : ℝ) ≤ (δ / (2 * sq)) * ((pruneWithFixing ρ T).queriesMade x : ℝ) := by
                have h1 : (2 * sq / δ) * (δ / (2 * sq)) = 1 := by field_simp [hδ0.ne', hsq_pos.ne']
                have h2 : (2 / δ) * sq = 2 * sq / δ := by ring
                rw [h2] at hlt
                nlinarith [mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ δ / (2 * sq))]
              exact this
            · positivity
          have hsimp : (δ / (2 * sq)) * sq = δ / 2 := by field_simp [hsq_pos.ne']
          linarith
      calc
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            (convertGeneralDistAux μ' (ffoTree n α hα0) budget T ⊥ ⊤
              (fun _ => TriState.unknown)).errProb μ' f'
          ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              (T.errProb μ' f' + δ / 2 +
                ∑ x : ι → ZMod 2, (μ' x).toReal *
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hT_err T) ENNReal.toReal_nonneg
        _ = cT.errProb μ' f' + δ / 2 +
              ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ' x).toReal *
                  ∑ ρ : PartialFixing ι, (condPartialFixing μ' x ρ).toReal *
                    if budget < idealGeneralSteps T x ρ then (1 : ℝ) else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              cT.sum_supportFinset_toReal, one_mul, RandParityTree.errProb_eq]
        _ ≤ ε + δ := by linarith
    obtain ⟨Tstar, hTsupp, hTerr⟩ := cT'.exists_mem_support_errProb_le μ' f'
    have hD_le : (distComplexity (ε + δ) f' μ' : ℝ) ≤ (budget : ℝ) * ((d_ffo : ℝ) + 1) := by
      have hnat : distComplexity (ε + δ) f' μ' ≤ budget * (d_ffo + 1) :=
        (distComplexity_le_depth (hTerr.trans hcT'_err)).trans
          ((RandParityTree.le_depth hTsupp).trans hcT'_dep)
      exact_mod_cast hnat
    have hbud_le : (budget : ℝ) ≤ (2 / δ) * sq + 1 := by
      have hM : (M : ℝ) ≤ (2 / δ) * sq := Nat.floor_le (by positivity)
      dsimp only [budget]; push_cast; linarith
    have hD_bd : (distComplexity (ε + δ) f' μ' : ℝ) ≤ (290 * L / δ) * sq + 145 * L := by
      have h1 : (budget : ℝ) * ((d_ffo : ℝ) + 1) ≤ ((2 / δ) * sq + 1) * (145 * L) :=
        mul_le_mul hbud_le hd_le (by positivity) (by positivity)
      have h2 : ((2 / δ) * sq + 1) * (145 * L) = (290 * L / δ) * sq + 145 * L := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (show (distComplexity (ε + δ) f' μ' : ℝ) - 145 * L ≤ (290 * L / δ) * sq by linarith)
      (by positivity : 0 ≤ δ / (290 * L))
    have hcancel : (δ / (290 * L)) * ((290 * L / δ) * sq) = sq := by
      field_simp [hδ0.ne', hL_pos.ne']
    linarith
  calc
    ((k : ℝ) * δ / (290 * L)) * ((distComplexity (ε + δ) f μ : ℝ) - 145 * L)
      = (k : ℝ) * ((δ / (290 * L)) * ((distComplexity (ε + δ) f μ : ℝ) - 145 * L)) := by ring
    _ ≤ (k : ℝ) * skewComplexity ε f μ := mul_le_mul_of_nonneg_left hskew_bd (Nat.cast_nonneg k)
    _ ≤ skewComplexity ε (directSumFun k f) (prodPowDist k μ) := direct_sum_skew hε f hprod k
    _ ≤ avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) :=
        skewComplexity_le_avgDistComplexity hε (directSumFun k f) (isProductDist_prodPowDist hprod)
    _ ≤ (distComplexity ε (directSumFun k f) (prodPowDist k μ) : ℝ) :=
        avgDistComplexity_le_distComplexity hε (directSumFun k f) (prodPowDist k μ)

/-! ### Uniform-Distribution Worst-Case Direct Sum (`equation:perfect_direct_sum_uniform`) -/

/-- Truncate a deterministic parity decision tree at depth `d`, replacing deeper nodes with
`ParityTree.leaf default`. -/
@[expose] def truncateTree (d : ℕ) (default : β) : ParityTree ι β → ParityTree ι β
  | .leaf b => .leaf b
  | .node a t₀ t₁ =>
    match d with
    | 0 => .leaf default
    | d' + 1 => .node a (truncateTree d' default t₀) (truncateTree d' default t₁)

omit [Fintype ι] in
theorem depth_truncateTree_le (d : ℕ) (default : β) (T : ParityTree ι β) :
    (truncateTree d default T).depth ≤ d := by
  induction T generalizing d with
  | leaf _ => simp [truncateTree]
  | node a t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => simp [truncateTree]
    | succ d' =>
      simp only [truncateTree, ParityTree.depth_node]
      have h0 := ih₀ d'; have h1 := ih₁ d'; omega

theorem eval_truncateTree_of_queriesMade_le (d : ℕ) (default : β) (T : ParityTree ι β)
    (x : ι → ZMod 2) (hq : T.queriesMade x ≤ d) :
    (truncateTree d default T).eval x = T.eval x := by
  induction T generalizing d with
  | leaf _ => simp [truncateTree]
  | node a t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => simp [ParityTree.queriesMade_node] at hq
    | succ d' =>
      simp only [truncateTree, ParityTree.eval_node]
      simp only [ParityTree.queriesMade_node] at hq
      split_ifs at hq ⊢
      · exact ih₀ d' (by omega)
      · exact ih₁ d' (by omega)

/-- Markov truncation: for any function `f`, distribution `μ`, `ε ≥ 0`, and `δ > 0`,
`δ · D_{ε + δ}(f, μ) ≤ D̄_ε(f, μ)`. -/
theorem mul_distComplexity_le_avgDistComplexity {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    δ * (distComplexity (ε + δ) f μ : ℝ) ≤ avgDistComplexity ε f μ := by
  classical
  rw [le_avgDistComplexity_iff hε]
  intro cT hcT
  set qbar : ℝ := cT.avgQueries μ
  have hqbar_nn : 0 ≤ qbar := by
    rw [show qbar = cT.avgQueries μ from rfl, RandParityTree.avgQueries_eq]
    refine Finset.sum_nonneg fun T _ => mul_nonneg ENNReal.toReal_nonneg ?_
    rw [ParityTree.avgQueries_eq_sum]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  let d : ℕ := Nat.floor (qbar / δ)
  let cT' : RandParityTree ι β := cT.mapTree fun T => truncateTree d (T.eval 0) T
  have hcT'_dep : cT'.depth ≤ d := by
    rw [RandParityTree.depth_le_iff]
    intro T' hT'
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT'
    obtain ⟨T, _, rfl⟩ := hT'
    exact depth_truncateTree_le d (T.eval 0) T
  have hcT'_err : cT'.errProb μ f ≤ ε + δ := by
    rw [RandParityTree.errProb_mapTree]
    have hT_err : ∀ T : ParityTree ι β,
        (truncateTree d (T.eval 0) T).errProb μ f ≤
          T.errProb μ f +
            ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0 := by
      intro T
      rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hq : T.queriesMade x ≤ d
      · have hnot : ¬(d < T.queriesMade x) := by omega
        rw [eval_truncateTree_of_queriesMade_le d (T.eval 0) T x hq]
        simp [hnot]
      · have hlt : d < T.queriesMade x := by omega
        simp only [hlt, ↓reduceIte]
        split_ifs <;> norm_num
    have htail :
        (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0) ≤ δ := by
      by_cases hq0 : qbar = 0
      · have hd0 : d = 0 := by simp [d, hq0]
        have hle_q :
            (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0) ≤
              qbar := by
          rw [show qbar = cT.avgQueries μ from rfl, RandParityTree.avgQueries_eq]
          refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [ParityTree.avgQueries_eq_sum]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hlt
          · exact_mod_cast (show 1 ≤ T.queriesMade x by omega)
          · exact Nat.cast_nonneg _
        linarith
      · have hq_pos : 0 < qbar := lt_of_le_of_ne hqbar_nn (Ne.symm hq0)
        have hmk :
            (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0) ≤
              (δ / qbar) * qbar := by
          have hqbar_eq : qbar = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.avgQueries μ :=
            RandParityTree.avgQueries_eq cT μ
          rw [congrArg ((δ / qbar) * ·) hqbar_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun T _ => ?_
          rw [← mul_assoc, mul_comm (δ / qbar), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← mul_assoc, mul_comm (δ / qbar), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hlt
          · have hlt_r : qbar / δ < (T.queriesMade x : ℝ) := by
              have h1 : qbar / δ < (d : ℝ) + 1 := Nat.lt_floor_add_one _
              have h2 : (d : ℝ) + 1 ≤ (T.queriesMade x : ℝ) := by exact_mod_cast hlt
              linarith
            have h1 : (qbar / δ) * (δ / qbar) = 1 := by field_simp [hδ0.ne', hq_pos.ne']
            nlinarith [mul_le_mul_of_nonneg_right hlt_r.le (by positivity : 0 ≤ δ / qbar)]
          · positivity
        have hsimp : (δ / qbar) * qbar = δ := by field_simp [hq_pos.ne']
        linarith
    calc
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (truncateTree d (T.eval 0) T).errProb μ f
        ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            (T.errProb μ f +
              ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hT_err T) ENNReal.toReal_nonneg
      _ = cT.errProb μ f +
            ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              ∑ x : ι → ZMod 2, (μ x).toReal * if d < T.queriesMade x then (1 : ℝ) else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, RandParityTree.errProb_eq]
      _ ≤ ε + δ := by linarith
  obtain ⟨Tstar, hTsupp, hTerr⟩ := cT'.exists_mem_support_errProb_le μ f
  have hD_le : (distComplexity (ε + δ) f μ : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (distComplexity_le_depth (hTerr.trans hcT'_err)).trans
      ((RandParityTree.le_depth hTsupp).trans hcT'_dep)
  have hd_le : (d : ℝ) ≤ qbar / δ := Nat.floor_le (by positivity)
  have hle : (distComplexity (ε + δ) f μ : ℝ) ≤ qbar / δ := hD_le.trans hd_le
  exact (le_div_iff₀ hδ0).mp hle |> fun h => by linarith

/-- **Corollary (`equation:perfect_direct_sum_uniform`)**: For every function `f`, `ε ≥ 0`, `δ > 0`,
and `k : ℕ`, `D_ε(f^k, 𝒰^k) ≥ δ · k · D_{ε + δ}(f, 𝒰)`. -/
theorem perfect_direct_sum_uniform {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ)
    (f : (ι → ZMod 2) → β) (k : ℕ) :
    δ * (k : ℝ) * (distComplexity (ε + δ) f (uniformDist ι) : ℝ) ≤
      (distComplexity ε (directSumFun k f) (prodPowDist k (uniformDist ι)) : ℝ) := by
  calc
    δ * (k : ℝ) * (distComplexity (ε + δ) f (uniformDist ι) : ℝ)
      = (k : ℝ) * (δ * (distComplexity (ε + δ) f (uniformDist ι) : ℝ)) := by ring
    _ ≤ (k : ℝ) * avgDistComplexity ε f (uniformDist ι) :=
        mul_le_mul_of_nonneg_left (mul_distComplexity_le_avgDistComplexity hε hδ0 f (uniformDist ι))
          (Nat.cast_nonneg k)
    _ ≤ avgDistComplexity ε (directSumFun k f) (prodPowDist k (uniformDist ι)) :=
        direct_sum_uniform_avgD hε f k
    _ ≤ (distComplexity ε (directSumFun k f) (prodPowDist k (uniformDist ι)) : ℝ) :=
        avgDistComplexity_le_distComplexity hε (directSumFun k f) (prodPowDist k (uniformDist ι))

/-! ### Error Amplification `R_{1/6} ≤ 33 · R_{1/3}`, `lemma:low_distributional`, and
`theorem:main_distributional` -/

/-- Map leaf labels of a deterministic parity decision tree. -/
@[expose] def mapLeafTree {α γ : Type*} (h : α → γ) : ParityTree ι α → ParityTree ι γ
  | .leaf a => .leaf (h a)
  | .node w t₀ t₁ => .node w (mapLeafTree h t₀) (mapLeafTree h t₁)

omit [Fintype ι] in
theorem depth_mapLeafTree {α γ : Type*} (h : α → γ) (T : ParityTree ι α) :
    (mapLeafTree h T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [mapLeafTree, ih₀, ih₁]

theorem eval_mapLeafTree {α γ : Type*} (h : α → γ) (T : ParityTree ι α) (x : ι → ZMod 2) :
    (mapLeafTree h T).eval x = h (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp only [mapLeafTree, ParityTree.eval_node]; split_ifs <;> assumption

/-- Sequentially execute `m` independent copies of `cT`, collecting all `m` outputs as
`Fin m → β`. -/
noncomputable def repeatEvalTree (cT : RandParityTree ι β) :
    (m : ℕ) → RandParityTree ι (Fin m → β)
  | 0 => RandParityTree.pure (.leaf Fin.elim0)
  | m + 1 =>
    composeRandTree id cT fun a =>
      (repeatEvalTree cT m).mapTree (mapLeafTree (Fin.cons a))

omit [Fintype ι] in
private theorem depth_repeatEvalTree_le (cT : RandParityTree ι β) (m : ℕ) :
    (repeatEvalTree cT m).depth ≤ m * cT.depth := by
  induction m with
  | zero =>
    rw [repeatEvalTree, zero_mul, RandParityTree.depth_le_iff]
    intro T hT
    rw [RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT
    simp [hT]
  | succ m ih =>
    rw [repeatEvalTree]
    refine (depth_composeRandTree_le id cT _ (dc :=
      m * cT.depth) fun a => ?_).trans (by ring_nf; rfl)
    rw [RandParityTree.depth_le_iff]
    intro T hT
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT
    obtain ⟨T₀, hT₀, rfl⟩ := hT
    rw [depth_mapLeafTree]
    exact (RandParityTree.le_depth hT₀).trans ih

private theorem mapTree_expect_eval {α γ : Type*} (c : RandParityTree ι α) (h : α → γ)
    (x : ι → ZMod 2) (F : γ → ℝ) :
    (∑ T ∈ (c.mapTree (mapLeafTree h)).supportFinset,
        ((c.mapTree (mapLeafTree h)).toPMF T).toReal * F (T.eval x)) =
      ∑ T ∈ c.supportFinset, (c.toPMF T).toReal * F (h (T.eval x)) :=
  (sum_mapTree_eq (mapLeafTree h) c (fun T => F (T.eval x))).trans
    (Finset.sum_congr rfl fun T _ => by rw [eval_mapLeafTree])

private theorem repeatEvalTree_expect_mgf [DecidableEq β] (cT : RandParityTree ι β) (b : β)
    (x : ι → ZMod 2) (m : ℕ) :
    (∑ T ∈ (repeatEvalTree cT m).supportFinset,
        ((repeatEvalTree cT m).toPMF T).toReal *
          ∏ j : Fin m, (if T.eval x j = b then (1 : ℝ) else 2)) =
      (1 + cT.pointwiseErr (fun _ => b) x) ^ m := by
  classical
  induction m with
  | zero =>
    rw [repeatEvalTree, pow_zero]
    have hs : (RandParityTree.pure (ParityTree.leaf Fin.elim0 : ParityTree ι (Fin 0 →
      β))).supportFinset =
        {ParityTree.leaf Fin.elim0} := by ext T; simp [RandParityTree.toPMF_pure]
    rw [hs, Finset.sum_singleton, RandParityTree.toPMF_pure, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul, Fintype.prod_empty]
  | succ m ih =>
    rw [repeatEvalTree, composeRandTree_eq_bind]
    -- Expand `cT.bind (composeTree id cont)` expectation directly
    have hbind_exp : ∀ (cont : β → RandParityTree ι (Fin (m + 1) → β))
        (F : (Fin (m + 1) → β) → ℝ),
        (∑ T' ∈ (cT.bind (composeTree id cont)).supportFinset,
            ((cT.bind (composeTree id cont)).toPMF T').toReal * F (T'.eval x)) =
          ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            ∑ T' ∈ (cont (T.eval x)).supportFinset,
              ((cont (T.eval x)).toPMF T').toReal * F (T'.eval x) := by
      intro cont F
      have h1 : ∀ T' : ParityTree ι (Fin (m + 1) → β),
          ((cT.bind (composeTree id cont)).toPMF T').toReal =
            ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              ((composeTree id cont T).toPMF T').toReal := fun T' => by
        rw [RandParityTree.toPMF_bind, PMF.bind_apply, tsum_eq_sum (s := cT.supportFinset)]
        · rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
          exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
        · intro T hT
          rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
          simp [hT]
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hsub : (composeTree id cont T).supportFinset ⊆
          (cT.bind (composeTree id cont)).supportFinset := fun T' hT' => by
        rw [RandParityTree.mem_supportFinset, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff]
        exact ⟨T, (RandParityTree.mem_supportFinset _ _).mp hT,
          (RandParityTree.mem_supportFinset _ _).mp hT'⟩
      have hct : ∀ T₀ : ParityTree ι β,
          (∑ T' ∈ (composeTree id cont T₀).supportFinset,
              ((composeTree id cont T₀).toPMF T').toReal * F (T'.eval x)) =
            ∑ T' ∈ (cont (T₀.eval x)).supportFinset,
              ((cont (T₀.eval x)).toPMF T').toReal * F (T'.eval x) := by
        intro T₀
        induction T₀ with
        | leaf _ => rfl
        | node w t₀ t₁ ih₀ ih₁ =>
          rw [composeTree_node, nodeRandTree_expect_eval, id_eq, ParityTree.eval_node]
          split_ifs <;> [exact ih₀; exact ih₁]
      rw [← hct T, Finset.mul_sum]
      symm
      refine (Finset.sum_subset hsub (f := fun T' =>
          (cT.toPMF T).toReal * (((composeTree id cont T).toPMF T').toReal * F (T'.eval x)))
          fun T' _ hT' => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
      rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT'
      simp [hT']
    rw [hbind_exp _ (fun v => ∏ j : Fin (m + 1), if v j = b then (1 : ℝ) else 2)]
    have hinner : ∀ a : β,
        (∑ T' ∈ ((repeatEvalTree cT m).mapTree (mapLeafTree (Fin.cons a))).supportFinset,
            (((repeatEvalTree cT m).mapTree (mapLeafTree (Fin.cons a))).toPMF T').toReal *
              ∏ j : Fin (m + 1), if T'.eval x j = b then (1 : ℝ) else 2) =
          (if a = b then (1 : ℝ) else 2) * (1 + cT.pointwiseErr (fun _ => b) x) ^ m := by
      intro a
      rw [mapTree_expect_eval (F := fun (v : Fin (m + 1) → β) =>
        ∏ j : Fin (m + 1), if v j = b then (1 : ℝ) else 2)]
      have hprod : ∀ v : Fin m → β,
          (∏ j : Fin (m + 1), if (Fin.cons a v : Fin (m + 1) → β) j = b then (1 : ℝ) else 2) =
            (if a = b then (1 : ℝ) else 2) * ∏ j : Fin m, if v j = b then (1 : ℝ) else 2 :=
        fun v => by
          simpa [Fin.cons_zero, Fin.cons_succ] using
            Fin.prod_univ_succ fun j : Fin (m + 1) =>
              if (Fin.cons a v : Fin (m + 1) → β) j = b then (1 : ℝ) else 2
      simp_rw [hprod, ← mul_assoc, mul_comm _ (if a = b then (1 : ℝ) else 2), mul_assoc,
        ← Finset.mul_sum, ih]
    simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
    rw [pow_succ']
    congr 1
    rw [RandParityTree.pointwiseErr_eq_sum]
    have hrew : ∀ T : ParityTree ι β,
        (cT.toPMF T).toReal * (if T.eval x = b then (1 : ℝ) else 2) =
          (cT.toPMF T).toReal +
          (cT.toPMF T).toReal * (if T.eval x = b then (0 : ℝ) else 1) := fun T => by
      split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, cT.sum_supportFinset_toReal]

/-- **Standard majority amplification (`R_{1/6}(g) ≤ 33 · R_{1/3}(g)`)**: repeating a `1/3`-error
randomized parity decision tree `33` times and taking majority reduces error below `1/6`. -/
theorem randComplexity_oneSixth_le_33_mul (g : (ι → ZMod 2) → β) :
    randComplexity (1 / 6) g ≤ 33 * randComplexity (1 / 3) g := by
  classical
  obtain ⟨cT, hcomp, hdep⟩ :=
    exists_computes_depth_eq_randComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3) g
  let maj : (Fin 33 → β) → β := fun v =>
    if h : ∃ b : β, 17 ≤ (Finset.univ.filter fun j : Fin 33 => v j = b).card then h.choose
    else v 0
  let cMaj : RandParityTree ι β := (repeatEvalTree cT 33).mapTree (mapLeafTree maj)
  have hcMaj_dep : cMaj.depth ≤ 33 * randComplexity (1 / 3) g := by
    rw [RandParityTree.depth_le_iff]
    intro T hT
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT
    obtain ⟨T₀, hT₀, rfl⟩ := hT
    rw [depth_mapLeafTree, ← hdep]
    exact (RandParityTree.le_depth hT₀).trans (depth_repeatEvalTree_le cT 33)
  have hcMaj_comp : cMaj.Computes (1 / 6) g := by
    rw [RandParityTree.computes_iff]
    intro x
    dsimp only [cMaj]
    rw [RandParityTree.pointwiseErr_eq_sum,
      mapTree_expect_eval (F := fun b => if b = g x then (0 : ℝ) else 1)]
    have hmaj_bad : ∀ v : Fin 33 → β,
        (if maj v = g x then (0 : ℝ) else 1) ≤
          (∏ j : Fin 33, if v j = g x then (1 : ℝ) else 2) / (2 : ℝ) ^ 17 := by
      intro v
      by_cases hgood : maj v = g x
      · simp only [hgood, ↓reduceIte]
        exact div_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
      · simp only [hgood, ↓reduceIte]
        set badSet : Finset (Fin 33) := Finset.univ.filter fun j : Fin 33 => v j ≠ g x
        have hbad17 : 17 ≤ badSet.card := by
          by_contra! hlt
          have hgood_card : 17 ≤ (Finset.univ.filter fun j : Fin 33 => v j = g x).card := by
            have hdisj : Disjoint (Finset.univ.filter fun j : Fin 33 => v j = g x) badSet :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hun : (Finset.univ.filter fun j : Fin 33 => v j = g x) ∪ badSet = Finset.univ := by
              ext j; simp only [badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]; exact em _
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
            omega
          have hex : ∃ b : β, 17 ≤ (Finset.univ.filter fun j : Fin 33 => v j = b).card :=
            ⟨g x, hgood_card⟩
          have hmaj_eq : maj v = hex.choose := by simp only [maj, hex, ↓reduceDIte]
          have hch := hex.choose_spec
          have heq : hex.choose = g x := by
            by_contra hne
            have hdisj : Disjoint
                (Finset.univ.filter fun j : Fin 33 => v j = hex.choose)
                (Finset.univ.filter fun j : Fin 33 => v j = g x) :=
              Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
            have hle33 : ((Finset.univ.filter fun j : Fin 33 => v j = hex.choose) ∪
                (Finset.univ.filter fun j : Fin 33 => v j = g x)).card ≤ 33 :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin 33)
            rw [Finset.card_union_of_disjoint hdisj] at hle33
            omega
          exact hgood (hmaj_eq.trans heq)
        have hprod_eq : (∏ j : Fin 33, if v j = g x then (1 : ℝ) else 2) =
            (2 : ℝ) ^ badSet.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 33 => v j ≠ g x)]
          have h1 : (∏ j ∈ badSet, if v j = g x then (1 : ℝ) else 2) = (2 : ℝ) ^ badSet.card := by
            calc
              (∏ j ∈ badSet, if v j = g x then (1 : ℝ) else 2)
                = ∏ _j ∈ badSet, (2 : ℝ) :=
                  Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
              _ = (2 : ℝ) ^ badSet.card := Finset.prod_const _
          have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin 33 => ¬v j ≠ g x),
              if v j = g x then (1 : ℝ) else 2) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have h := not_not.mp (Finset.mem_filter.mp hj).2; simp [h]
          rw [show Finset.univ.filter (fun j : Fin 33 => v j ≠ g x) = badSet from rfl,
            h1, h2, mul_one]
        rw [hprod_eq, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hbad17
    calc
      ∑ T ∈ (repeatEvalTree cT 33).supportFinset,
          ((repeatEvalTree cT 33).toPMF T).toReal * (if maj (T.eval x) = g x then (0 : ℝ) else 1)
        ≤ ∑ T ∈ (repeatEvalTree cT 33).supportFinset,
            ((repeatEvalTree cT 33).toPMF T).toReal *
              ((∏ j : Fin 33, if T.eval x j = g x then (1 : ℝ) else 2) / (2 : ℝ) ^ 17) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hmaj_bad (T.eval x))
            ENNReal.toReal_nonneg
      _ = (∑ T ∈ (repeatEvalTree cT 33).supportFinset,
            ((repeatEvalTree cT 33).toPMF T).toReal *
              ∏ j : Fin 33, if T.eval x j = g x then (1 : ℝ) else 2) / (2 : ℝ) ^ 17 := by
          simp_rw [← mul_div_assoc, ← Finset.sum_div]
      _ = (1 + cT.pointwiseErr (fun _ => g x) x) ^ 33 / (2 : ℝ) ^ 17 := by
          rw [repeatEvalTree_expect_mgf]
      _ ≤ (1 + 1 / 3 : ℝ) ^ 33 / (2 : ℝ) ^ 17 := by
          have hp : cT.pointwiseErr (fun _ => g x) x ≤ 1 / 3 := by
            have h := (RandParityTree.computes_iff _ _ _).mp hcomp x
            simpa only [RandParityTree.pointwiseErr_eq_sum] using h
          have hnn : 0 ≤ 1 + cT.pointwiseErr (fun _ => g x) x := by
            have := cT.pointwiseErr_nonneg (fun _ => g x) x; linarith
          gcongr
      _ ≤ 1 / 6 := by norm_num
  exact (randComplexity_le_depth hcMaj_comp).trans hcMaj_dep

/-- **Lemma (`lemma:low_distributional`)**: For every function `f : (ι → ZMod 2) → β` with
`D^×(f) > 0` and every `k : ℕ`, `R_{1/3}(f^k) ≥ k / 198`. -/
theorem low_distributional (f : (ι → ZMod 2) → β) (k : ℕ)
    (hpos : 0 < prodDistComplexity (1 / 3) f) :
    (k : ℝ) / 198 ≤ (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
  obtain ⟨μ, hprod, hμeq⟩ := exists_prodDist_eq_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3) f
  have hS_ge : (1 / 6 : ℝ) ≤ skewComplexity (1 / 6) f μ := by
    by_contra! hlt
    have h0 := zero_query (by norm_num : (0 : ℝ) ≤ 1 / 6) f hprod
    have hnn := skewComplexity_nonneg (1 / 6) f μ
    have hmono : distComplexity (1 / 3) f μ ≤
        distComplexity (1 / 6 + skewComplexity (1 / 6) f μ) f μ :=
      distComplexity_antitone (by linarith) f μ (by linarith)
    rw [h0, hμeq] at hmono
    omega
  have hds := direct_sum_skew (by norm_num : (0 : ℝ) ≤ 1 / 6) f hprod k
  have hle_avg := skewComplexity_le_avgDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (directSumFun k f) (isProductDist_prodPowDist hprod)
  have hle_dist := avgDistComplexity_le_distComplexity (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (directSumFun k f) (prodPowDist k μ)
  have hle_rand : (distComplexity (1 / 6) (directSumFun k f) (prodPowDist k μ) : ℝ) ≤
      (randComplexity (1 / 6) (directSumFun k f) : ℝ) := by
    exact_mod_cast yao_minimax (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (directSumFun k f) (prodPowDist k μ)
  have hamp : (randComplexity (1 / 6) (directSumFun k f) : ℝ) ≤
      33 * (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
    exact_mod_cast randComplexity_oneSixth_le_33_mul (directSumFun k f)
  have hchain : (k : ℝ) * (1 / 6 : ℝ) ≤ 33 * (randComplexity (1 / 3) (directSumFun k f) : ℝ) :=
    (mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg k)).trans
      (hds.trans (hle_avg.trans (hle_dist.trans (hle_rand.trans hamp))))
  linarith

/-- **Theorem (`theorem:main_distributional`)**: For every function `f : (ι → ZMod 2) → β` on
`n = Fintype.card ι` bits and every `k : ℕ`,
`R_{1/3}(f^k) ≥ (k / (460000 · log₂(n + 2))) · D^×(f)` (`Ω(k / log n) · D^×(f)`). -/
theorem main_distributional (f : (ι → ZMod 2) → β) (k : ℕ) :
    ((k : ℝ) / (460000 * Real.logb 2 ((Fintype.card ι : ℝ) + 2))) *
        (prodDistComplexity (1 / 3) f : ℝ) ≤
      (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
  let n := Fintype.card ι
  let L0 : ℝ := Real.logb 2 ((n : ℝ) + 2)
  have hL0_ge1 : (1 : ℝ) ≤ L0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at hl
  have hL0_pos : 0 < L0 := by linarith
  let L : ℝ := Real.logb 2 (((n : ℝ) + 2) / (1 / 6 : ℝ))
  have hL_le : L ≤ 4 * L0 := by
    have hrew : ((n : ℝ) + 2) / (1 / 6 : ℝ) = 6 * ((n : ℝ) + 2) := by ring
    have h6 : Real.logb 2 (6 : ℝ) ≤ 3 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (show (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) by norm_num)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      exact h
    rw [show L = Real.logb 2 (6 * ((n : ℝ) + 2)) by simp only [L, hrew],
      Real.logb_mul (by norm_num) (by positivity)]
    linarith
  have hL_pos : 0 < L := by
    have h2 : (2 : ℝ) ≤ ((n : ℝ) + 2) / (1 / 6 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rw [Real.logb_self_eq_one (by norm_num)] at hl
    dsimp only [L]; linarith
  by_cases hD0 : prodDistComplexity (1 / 3) f = 0
  · simp only [hD0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hD_pos : 0 < prodDistComplexity (1 / 3) f := Nat.pos_of_ne_zero hD0
    by_cases hsmall : (prodDistComplexity (1 / 3) f : ℝ) ≤ 290 * L
    · have hlow := low_distributional f k hD_pos
      have hbd : ((k : ℝ) / (460000 * L0)) * (prodDistComplexity (1 / 3) f : ℝ) ≤
        (k : ℝ) / 198 := by
        calc
          ((k : ℝ) / (460000 * L0)) * (prodDistComplexity (1 / 3) f : ℝ)
            ≤ ((k : ℝ) / (460000 * L0)) * (290 * (4 * L0)) :=
              mul_le_mul_of_nonneg_left (hsmall.trans (by linarith)) (by positivity)
          _ = (1160 / 460000 : ℝ) * (k : ℝ) := by field_simp [hL0_pos.ne']; ring
          _ ≤ (k : ℝ) / 198 := by
              have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith
      exact hbd.trans hlow
    · push Not at hsmall
      obtain ⟨μ, hprod, hμeq⟩ :=
        exists_prodDist_eq_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3) f
      have htech := main_technical (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (0 : ℝ) < 1 / 6)
        (by norm_num : (1 / 6 : ℝ) ≤ 1) f hprod k
      dsimp only at htech
      rw [show (1 / 6 : ℝ) + 1 / 6 = 1 / 3 by norm_num, hμeq] at htech
      have hle_rand : (distComplexity (1 / 6) (directSumFun k f) (prodPowDist k μ) : ℝ) ≤
          (randComplexity (1 / 6) (directSumFun k f) : ℝ) := by
        exact_mod_cast yao_minimax (by norm_num : (0 : ℝ) ≤ 1 / 6)
          (directSumFun k f) (prodPowDist k μ)
      have hamp : (randComplexity (1 / 6) (directSumFun k f) : ℝ) ≤
          33 * (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
        exact_mod_cast randComplexity_oneSixth_le_33_mul (directSumFun k f)
      have hhalf : (prodDistComplexity (1 / 3) f : ℝ) / 2 ≤
          (prodDistComplexity (1 / 3) f : ℝ) - 145 * L := by linarith
      have hchain :
          ((k : ℝ) * (1 / 6 : ℝ) / (290 * L)) * ((prodDistComplexity (1 / 3) f : ℝ) / 2) ≤
            33 * (randComplexity (1 / 3) (directSumFun k f) : ℝ) :=
        (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans
          (htech.trans (hle_rand.trans hamp))
      have hinv : (1 : ℝ) / (460000 * L0) ≤ 1 / (33 * 6 * 290 * 2 * L) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith
      have hcomb :
          ((k : ℝ) / (460000 * L0)) * (prodDistComplexity (1 / 3) f : ℝ) ≤
            (((k : ℝ) * (1 / 6 : ℝ) / (290 * L)) *
              ((prodDistComplexity (1 / 3) f : ℝ) / 2)) / 33 := by
        have hrew :
            (((k : ℝ) * (1 / 6 : ℝ) / (290 * L)) * ((prodDistComplexity (1 / 3) f : ℝ) / 2)) / 33 =
              (1 / (33 * 6 * 290 * 2 * L)) * ((k : ℝ) * (prodDistComplexity (1 / 3) f : ℝ)) := by
          field_simp [hL_pos.ne']
        have hrewL :
            ((k : ℝ) / (460000 * L0)) * (prodDistComplexity (1 / 3) f : ℝ) =
              (1 / (460000 * L0)) * ((k : ℝ) * (prodDistComplexity (1 / 3) f : ℝ)) := by
          ring
        rw [hrew, hrewL]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      linarith

/-! ### Combined Separation Theorem (`lemma:disc-vs-dprod`) & Joint Non-Vacuity Witness -/

/-- **Lemma (`lemma:disc-vs-dprod`)**: Discrepancy `disc(f)` and product-distributional complexity
`D^×(f)` are incomparable:
1. For every `n ≥ 1`, there exists `f : (Fin n → ZMod 2) → Bool` with `disc(f) ≤ log₂(4n + 2)`
   (`O(log n)`) and `n / 4000 ≤ D^×(f) ≤ n` (`Θ(n)`).
2. For every `n ≥ 500`, there exists `f : (Fin n → ZMod 2) → Bool` with `0.01 n ≤ disc(f) ≤ n`
   (`Θ(n)`) and `D^×(f) ≤ 20000` (`O(1)`). -/
theorem disc_vs_dprod :
    (∀ n : ℕ, 1 ≤ n →
      ∃ f : (Fin n → ZMod 2) → Bool,
        disc f ≤ Real.logb 2 (4 * (n : ℝ) + 2) ∧
        (n : ℝ) / 4000 ≤ (prodDistComplexity (1 / 3) f : ℝ) ∧
        prodDistComplexity (1 / 3) f ≤ n) ∧
    (∀ n : ℕ, 500 ≤ n →
      ∃ f : (Fin n → ZMod 2) → Bool,
        (1 / 100 : ℝ) * (n : ℝ) ≤ disc f ∧
        disc f ≤ (n : ℝ) ∧
        prodDistComplexity (1 / 3) f ≤ 20000) :=
  ⟨disc_vs_dprod_item1, disc_vs_dprod_item2⟩

/-- **Non-degenerate joint-hypothesis witness**: instantiates `IsProductDist`, `IsZeroBiased`,
`IsLambdaBounded`, `RankInvariant`, and `IsCodimOne` simultaneously on concrete non-trivial
`3`-bit inputs (`n = 3`, `k = 2`) with a non-uniform `(1/2)`-bounded product distribution
`Ber(1/4)^3`, proving that none of the standing hypotheses in the paper are vacuous. -/
theorem nonvacuity_joint_witness :
    ∃ (μ : PMF (Fin 3 → ZMod 2)) (M : Submodule (ZMod 2) (Fin 3 → ZMod 2))
      (p : PartialView (Fin 3)) (A : AffineSubspace (ZMod 2) (Fin 3 → ZMod 2)),
      IsProductDist μ ∧ IsZeroBiased μ ∧ IsLambdaBounded (1 / 2 : ℝ) μ ∧
      RankInvariant M p ∧ IsCodimOne A ∧
      0 < prodDistComplexity (1 / 3) (majFun 3) := by
  let q : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hq : q ≤ 1 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
  let μ : PMF (Fin 3 → ZMod 2) := PMF.pi fun _ => bernoulliZMod2 q hq
  have hprod : IsProductDist μ := ⟨fun _ => bernoulliZMod2 q hq, rfl⟩
  have hq_val : (q : ℝ) = 1 / 4 := rfl
  have hzb : IsZeroBiased μ := fun i => by
    change (1 / 2 : ℝ) ≤ ((PMF.pi fun _ => bernoulliZMod2 q hq).map (fun x => x i) 0).toReal
    rw [map_eval_pi, bernoulliZMod2_zero_toReal, hq_val]
    norm_num
  have hlam : IsLambdaBounded (1 / 2 : ℝ) μ := by
    refine ⟨hprod, by norm_num, by norm_num, fun i => ?_⟩
    change (1 / 2 : ℝ) / 2 ≤ ((PMF.pi fun _ => bernoulliZMod2 q hq).map (fun x => x i) 1).toReal ∧
      ((PMF.pi fun _ => bernoulliZMod2 q hq).map (fun x => x i) 1).toReal ≤ 1 - (1 / 2 : ℝ) / 2
    rw [map_eval_pi, bernoulliZMod2_one_toReal, hq_val]
    norm_num
  have hcodim : IsCodimOne (ParityTree.parityHyperplane (Pi.single (0 : Fin 3) (1 : ZMod 2)) 0)
    := by
    refine ⟨Pi.single 0 1, 0, ?_, rfl⟩
    intro h
    have := congr_fun h 0
    simp at this
  have hmaj : 0 < prodDistComplexity (1 / 3) (majFun 3) := by
    have h := prodDistComplexity_majFun_ge 3 (by omega)
    by_contra! h0
    have hz : prodDistComplexity (1 / 3) (majFun 3) = 0 := by omega
    rw [hz, Nat.cast_zero] at h
    norm_num at h
  exact ⟨μ, ⊥, fun _ => TriState.unknown,
    ParityTree.parityHyperplane (Pi.single 0 1) 0, hprod, hzb, hlam,
    rankInvariant_root, hcodim, hmaj⟩

end GeneralDirectSums

end Papers.arxiv_2412_06552
