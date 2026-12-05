module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08232.Model
public import Papers.arxiv_2402_08232.CorrelationDecay
public import Papers.arxiv_2402_08232.RiemannApprox
public import Papers.arxiv_2402_08232.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Intended-Domain Witnesses, Degree-Three Threshold, and Riemann Lower-Bound Counterexample

This module provides non-degenerate intended-domain witnesses, numerical threshold verification,
and a counterexample to the unguarded coarse-grid lower bound in the Riemann sum approximation of
Gamarnik and Smedira (`arXiv:2402.08232v1`).

## Main declarations

- `exists_nonconstant_main_result_witness`, `exists_nonconstant_correlation_decay_witness`:
  explicit connected `2`-uniform hypergraph graphical model on `Fin 4` (`K₄`, `Δ = 3`, `η = 3`,
  `δ = 1 / 100`, `k = 1 / 50`) with non-constant differentiable edge potentials jointly satisfying
  `PotentialBounds`, uniform gradient bounds, correlation-decay contraction and uniform lower
  bounds, and instantiating `main_result`.
- `delta_three_threshold_gt`, `exists_delta_of_ratio_le_10479`: verification that for `Δ = 3` and
  `η = 3`, the multiplicative potential-ratio ceiling `1 + log(1 + 1/3) / (2 * 3)` strictly
  exceeds `1.0479`, so any ratio `1 ≤ R ≤ 1.0479` admits `0 < δ < 1` satisfying the correlation
  decay potential bound.
- `riemannSum_approx_lower_counterexample`: explicit connected `2`-uniform `K₄` hypergraph
  potential instance on `Fin 4` (`|E| = 6`, `Δ = 3`, `η = 3`, `δ = 1 / 100`, `c_e = 1`) with
  non-constant edge potentials `Φ_e(z) = 1 + (1 / 100) ∑_{u ∈ e} z_u` at multi-point grid
  resolution `N = 2` and gradient parameter `k = 3`, satisfying `PotentialBounds` and all local
  hypotheses while `(1 - √|V| * k / N) ^ |E| = 64` strictly exceeds
  `unitCubeIntegral H Φ / (partitionFun H Φ 2 (fun _ ↦ none) / 2 ^ |V|) ≤ (102 / 100) ^ 6`.

## Source correspondence

- Abstract (`main_arxiv.tex`): `delta_three_threshold_gt`, `exists_delta_of_ratio_le_10479`.
- Section 2 and Section 4 (`sections/definitions.tex`, `sections/correlation.tex`):
  `exists_nonconstant_main_result_witness`, `exists_nonconstant_correlation_decay_witness`.
- Section 6 (`sections/integrals_arxiv.tex`, Lemma 7 `\label{integral approx}`):
  `riemannSum_approx_lower_counterexample`.

## Formalization Notes

In `sections/integrals_arxiv.tex` (Lemma 7), the lower inequality
`(1 - √n * k / N) ^ |E| ≤ (∫_{[0,1]^n} f) / (Z(G) / N^n)` omits the nonnegativity guard
`√n * k ≤ N` on each factor `1 - √n * k / N` before taking products over `E`. When `N < √n * k`
and `|E|` is even, `(1 - √n * k / N) ^ |E|` becomes large and positive (`(-2)^6 = 64 > (1.02)^6`),
reversing the inequality even on a connected `2`-uniform hypergraph satisfying `PotentialBounds` on
a multi-point grid `N = 2` (`riemannSum_approx_lower_counterexample`). The repaired statement
`riemannSum_approx_lower` in `RiemannApprox.lean` includes `√|V| * k ≤ N`, which is satisfied at
the chosen grid resolution `chosenGridSize H k` (`chosenGridSize_spec`).
-/

public section

open scoped Finset RealInnerProductSpace
open Hypergraph

namespace Papers.arxiv_2402_08232

section LinearEdgePotentialHelpers

private def linearEdgePot {V : Type*} (α : ℝ) (e : Finset V) (z : EuclideanSpace ℝ e) : ℝ :=
  1 + α * ∑ u : e, z u

private lemma hasGradientAt_linearEdgePot {V : Type*} (α : ℝ) (e : Finset V)
    (z : EuclideanSpace ℝ e) :
    HasGradientAt (linearEdgePot α e) (WithLp.toLp 2 fun _ : e ↦ α) z := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero :
      (fun x' : EuclideanSpace ℝ e ↦
        linearEdgePot α e x' - linearEdgePot α e z -
          ⟪WithLp.toLp 2 fun _ : e ↦ α, x' - z⟫) =
      fun _ ↦ (0 : ℝ) := by
    ext x'
    simp only [linearEdgePot, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply]
    have hsum :
        α * (∑ u : e, x' u) - α * (∑ u : e, z u) = ∑ u : e, (x' u - z u) * α := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ mul_comm α (x' u - z u)
    linarith
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

private lemma differentiableAt_linearEdgePot {V : Type*} (α : ℝ) (e : Finset V)
    (z : EuclideanSpace ℝ e) :
    DifferentiableAt ℝ (linearEdgePot α e) z :=
  (hasGradientAt_linearEdgePot α e z).differentiableAt

private lemma norm_gradient_linearEdgePot {V : Type*} {α : ℝ} (hα : 0 ≤ α) (e : Finset V)
    (z : EuclideanSpace ℝ e) :
    ‖gradient (linearEdgePot α e) z‖ = Real.sqrt e.card * α := by
  rw [(hasGradientAt_linearEdgePot α e z).gradient, EuclideanSpace.norm_eq]
  have hsum : (∑ u : e, ‖(WithLp.toLp 2 fun _ : e ↦ α) u‖ ^ 2) = (e.card : ℝ) * α ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hα]

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h4]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma log_four_thirds_gt : (2876 / 10000 : ℝ) < Real.log (1 + 1 / (3 : ℝ)) := by
  have h43 : (1 + 1 / (3 : ℝ)) = (4 : ℝ) / 3 := by norm_num
  rw [h43, Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

end LinearEdgePotentialHelpers

section IntendedDomainWitness

private def k4Hypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ u v : Fin 4, u ≠ v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_edgeFinset_k4_iff {e : Finset (Fin 4)} :
    e ∈ edgeFinset k4Hypergraph ↔ e.card = 2 := by
  rw [mem_edgeFinset_iff]
  constructor
  · rintro ⟨u, v, huv, hEq⟩
    have hcoe : (e : Set (Fin 4)) = (({u, v} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using hEq
    rw [Finset.coe_inj.mp hcoe]
    exact Finset.card_pair huv
  · intro hc
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨u, v, huv, by simp⟩

private lemma k4_isConnected : k4Hypergraph.IsConnected := by
  rw [Hypergraph.isConnected_def]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Hypergraph.VertReachable.refl (Set.mem_univ u)
  · exact Hypergraph.VertReachable.of_mem_edgeSet (H := k4Hypergraph)
      ⟨u, v, huv, rfl⟩ (by simp) (by simp)

private lemma k4_isUniform : k4Hypergraph.IsUniform 2 := by
  rw [Hypergraph.isUniform_def]
  rintro s ⟨u, v, huv, rfl⟩
  exact ⟨Set.toFinite _, Set.ncard_pair huv⟩

private lemma k4_degree_le (v : Fin 4) : k4Hypergraph.degree v ≤ 3 := by
  rw [← card_incEdgesFinset_eq_degree]
  have hfilter : incEdgesFinset k4Hypergraph v =
      Finset.univ.filter (fun e : Finset (Fin 4) ↦ e.card = 2 ∧ v ∈ e) := by
    ext e
    rw [mem_incEdgesFinset_iff, ← mem_edgeFinset_iff, mem_edgeFinset_k4_iff, Finset.mem_filter]
    simp
  rw [hfilter]
  fin_cases v <;> decide

private lemma neighborSet_ncard_le_three (H : Hypergraph (Fin 4)) (v : Fin 4) :
    (H.neighborSet v).ncard ≤ 3 := by
  have hsub : H.neighborSet v ⊆ ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)) := by
    intro w hw
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨(Hypergraph.mem_neighborSet_iff.mp hw).1, Finset.mem_univ w⟩)
  calc (H.neighborSet v).ncard
      ≤ ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (Finset.univ.erase v).card := Set.ncard_coe_finset _
    _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; rfl

private lemma k4_rpow_factor_ge :
    (104 / 100 : ℝ) ≤
      (1 - (1 / 100 : ℝ)) ^ (1 / (2 * (3 : ℝ))) *
        (1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ))) := by
  have hrpow : (998 / 1000 : ℝ) ≤ (1 - (1 / 100 : ℝ)) ^ (1 / (2 * (3 : ℝ))) := by
    have hpow : ((998 / 1000 : ℝ) ^ (6 : ℕ)) ≤ 1 - (1 / 100 : ℝ) := by norm_num
    have h1 : (998 / 1000 : ℝ) = ((998 / 1000 : ℝ) ^ (6 : ℕ)) ^ (1 / (2 * (3 : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hlog : (10479 / 10000 : ℝ) ≤ 1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ)) := by
    linarith [log_four_thirds_gt]
  calc (104 / 100 : ℝ)
      ≤ (998 / 1000 : ℝ) * (10479 / 10000 : ℝ) := by norm_num
    _ ≤ (1 - (1 / 100 : ℝ)) ^ (1 / (2 * (3 : ℝ))) *
          (1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ))) :=
        mul_le_mul hrpow hlog (by positivity) (by positivity)

private lemma k4_potentialBounds :
    PotentialBounds k4Hypergraph (linearEdgePot (1 / 100)) (fun _ ↦ 1) (1 / 100) 3 3 := by
  rw [potentialBounds_iff]
  refine ⟨fun _ _ ↦ zero_lt_one, by norm_num, by norm_num,
    fun v _ ↦ k4_degree_le v, fun v _ ↦ neighborSet_ncard_le_three k4Hypergraph v, ?_⟩
  intro e he z hz
  have hcard : e.card = 2 := mem_edgeFinset_k4_iff.mp (mem_edgeFinset_iff.mpr he)
  have hz_box := mem_unitBox_iff.mp hz
  have hsum_nn : 0 ≤ ∑ u : e, z u := Finset.sum_nonneg fun u _ ↦ (hz_box u).1
  have hsum_le : ∑ u : e, z u ≤ 2 := by
    calc ∑ u : e, z u
        ≤ ∑ _u : e, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ (hz_box u).2
      _ = (e.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 := by exact_mod_cast hcard
  refine ⟨?_, ?_⟩
  · dsimp only [linearEdgePot]
    linarith
  · have hhi : linearEdgePot (1 / 100) e z ≤ 102 / 100 := by
      dsimp only [linearEdgePot]
      linarith
    have hge := k4_rpow_factor_ge
    linarith

/-- Non-constant connected `2`-uniform hypergraph graphical model on `Fin 4` (`K₄`, `Δ = 3`,
`η = 3`, `δ = 1 / 100`, `k = 1 / 50`) jointly satisfying `PotentialBounds`, differentiability,
and uniform Euclidean gradient bounds, and instantiating `main_result`. -/
theorem exists_nonconstant_main_result_witness :
    ∃ (H : Hypergraph (Fin 4))
      (Φ : (e : Finset (Fin 4)) → EuclideanSpace ℝ e → ℝ)
      (c : Finset (Fin 4) → ℝ),
      V(H) = Set.univ ∧
      H.IsConnected ∧
      2 ≤ V(H).ncard ∧
      H.IsUniform 2 ∧
      (∃ e ∈ edgeFinset H, ∃ z₁ ∈ unitBox e, ∃ z₂ ∈ unitBox e, Φ e z₁ ≠ Φ e z₂) ∧
      PotentialBounds H Φ c (1 / 100) 3 3 ∧
      (∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z) ∧
      (∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ (1 / 50) * c e) ∧
      (∀ vOrd : Fin (Fintype.card (Fin 4)) ≃ V(H),
        |approxIntegral H Φ (1 / 50) (1 / 100) vOrd / unitCubeIntegral H Φ - 1| ≤
          5 / (Fintype.card (Fin 4) : ℝ) ∧
        (approxIntegralOps H (1 / 50) (1 / 100) vOrd : ℝ) ≤
          (Fintype.card (Fin 4) : ℝ) ^
            (quasiPolyConst (1 / 50) (1 / 100) 3 3 * Real.log (Fintype.card (Fin 4)))) := by
  have hdiff : ∀ e ∈ edgeFinset k4Hypergraph, ∀ z ∈ unitBox e,
      DifferentiableAt ℝ (linearEdgePot (1 / 100) e) z :=
    fun e _ z _ ↦ differentiableAt_linearEdgePot (1 / 100) e z
  have hgrad : ∀ e ∈ edgeFinset k4Hypergraph, ∀ z ∈ unitBox e,
      ‖gradient (linearEdgePot (1 / 100) e) z‖ ≤ (1 / 50) * (1 : ℝ) := by
    intro e he z _
    rw [norm_gradient_linearEdgePot (by norm_num) e z, mem_edgeFinset_k4_iff.mp he]
    nlinarith [sqrt_two_le_two]
  refine ⟨k4Hypergraph, linearEdgePot (1 / 100), fun _ ↦ 1, rfl, k4_isConnected, ?_,
    k4_isUniform, ?_, k4_potentialBounds, hdiff, hgrad, fun vOrd ↦
      main_result rfl (linearEdgePot (1 / 100)) (by decide) (by norm_num)
        k4_potentialBounds (by decide) hdiff hgrad vOrd⟩
  · have hcard : (V(k4Hypergraph) : Set (Fin 4)).ncard = 4 := by
      change (Set.univ : Set (Fin 4)).ncard = 4
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · let e₀ : Finset (Fin 4) := {0, 1}
    have he₀ : e₀ ∈ edgeFinset k4Hypergraph := mem_edgeFinset_k4_iff.mpr (by decide)
    let z₁ : EuclideanSpace ℝ e₀ := 0
    let z₂ : EuclideanSpace ℝ e₀ := restrictToEdge e₀ (fun _ ↦ 1)
    have hz₁ : z₁ ∈ unitBox e₀ := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hz₂ : z₂ ∈ unitBox e₀ :=
      restrictToEdge_mem_unitBox e₀ _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    refine ⟨e₀, he₀, z₁, hz₁, z₂, hz₂, ?_⟩
    have hv₁ : linearEdgePot (1 / 100) e₀ z₁ = 1 := by simp [linearEdgePot, z₁]
    have hv₂ : linearEdgePot (1 / 100) e₀ z₂ = 1 + (1 / 100 : ℝ) * 2 := by
      simp only [linearEdgePot, z₂, restrictToEdge_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_one]
      have hc : (e₀.card : ℝ) = 2 := by exact_mod_cast (by decide : e₀.card = 2)
      rw [hc]
    rw [hv₁, hv₂]
    norm_num

/-- Instantiation of the correlation-decay contraction and uniform positive recursion-map lower
bound from `CorrelationDecay` on a connected `2`-uniform non-constant hypergraph potential model
on `Fin 4`. -/
theorem exists_nonconstant_correlation_decay_witness :
    ∃ (H : Hypergraph (Fin 4))
      (Φ : (e : Finset (Fin 4)) → EuclideanSpace ℝ e → ℝ)
      (c : Finset (Fin 4) → ℝ),
      PotentialBounds H Φ c (1 / 100) 3 3 ∧
      (∃ e ∈ edgeFinset H, ∃ z₁ ∈ unitBox e, ∃ z₂ ∈ unitBox e, Φ e z₁ ≠ Φ e z₂) ∧
      ∀ (v : Fin 4) {N : ℕ}, 0 < N → ∀ (β : Fin 4 → Option (Fin N))
        {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
        {x : PrefixIdx η' N → ℝ}, IsMarginalVec x → ∀ (m : Fin N),
        1 / (Real.sqrt 2 * N) ≤ recursionMap H Φ N v β vEnum m x ∧
          ‖recursionMapFDeriv H Φ N v β vEnum m x‖ ≤ 99 / 100 := by
  refine ⟨k4Hypergraph, linearEdgePot (1 / 100), fun _ ↦ 1, k4_potentialBounds, ?_, ?_⟩
  · let e₀ : Finset (Fin 4) := {0, 1}
    refine ⟨e₀, mem_edgeFinset_k4_iff.mpr (by decide), 0,
      mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      restrictToEdge e₀ (fun _ ↦ 1),
      restrictToEdge_mem_unitBox e₀ _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hc : (e₀.card : ℝ) = 2 := by exact_mod_cast (by decide : e₀.card = 2)
    simp only [linearEdgePot, PiLp.zero_apply, Finset.sum_const_zero, mul_zero, add_zero,
      restrictToEdge_apply, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, hc]
    norm_num
  · intro v N hN β η' vEnum x hx m
    have hv : v ∈ V(k4Hypergraph) := Set.mem_univ v
    have hlo := recursionMap_lower_bound_of_isConnected hv k4_potentialBounds k4_isConnected
      hN β vEnum hx m
    have hLpos : 0 < localDenominator k4Hypergraph (linearEdgePot (1 / 100)) N v β vEnum x := by
      obtain ⟨hc, -, -, -, -, hΦ⟩ := potentialBounds_iff.mp k4_potentialBounds
      exact localDenominator_pos_of_isMarginalVec
        (fun e he ↦ hc e (mem_incEdgesFinset_iff.mp he).1)
        (fun e he z hz ↦ (hΦ e (mem_incEdgesFinset_iff.mp he).1 z hz).1)
        hN β vEnum hx
    have hfderiv := (hasFDerivAt_recursionMap k4Hypergraph (linearEdgePot (1 / 100))
      N v β vEnum m hLpos.ne').fderiv
    have hop := opNorm_fderiv_recursionMap_le hv k4_potentialBounds (by omega) hN β vEnum hx m
    rw [hfderiv] at hop
    exact ⟨hlo, hop.trans (by norm_num)⟩

end IntendedDomainWitness

section NumericalThreshold

/-- For maximum degree `Δ = 3` and maximum neighborhood size `η = 3`, the multiplicative potential
ratio ceiling `1 + log(1 + 1 / 3) / (2 * 3)` strictly exceeds `1.0479`. -/
theorem delta_three_threshold_gt :
    (10479 / 10000 : ℝ) < 1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ)) := by
  linarith [log_four_thirds_gt]

/-- Every potential ratio `R` satisfying `1 ≤ R ≤ 1.0479` admits a correlation-decay margin
`0 < δ < 1` such that `R ≤ (1 - δ) ^ (1 / 6) * (1 + log(1 + 1 / 3) / 6)`. -/
theorem exists_delta_of_ratio_le_10479 {R : ℝ} (hR1 : 1 ≤ R) (hR2 : R ≤ 10479 / 10000) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      R ≤ (1 - δ) ^ (1 / (2 * (3 : ℝ))) * (1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ))) := by
  let T : ℝ := 1 + Real.log (1 + 1 / (3 : ℝ)) / (2 * (3 : ℝ))
  have hRT : R < T := hR2.trans_lt delta_three_threshold_gt
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one (hR1.trans hRT.le)
  have hq0 : 0 < R / T := div_pos (lt_of_lt_of_le zero_lt_one hR1) hT0
  have hq1 : R / T < 1 := (div_lt_one hT0).mpr hRT
  refine ⟨1 - (R / T) ^ 6, ?_, ?_, ?_⟩
  · linarith [pow_lt_one₀ hq0.le hq1 (by decide : 6 ≠ 0)]
  · linarith [pow_pos hq0 6]
  · have hsub : 1 - (1 - (R / T) ^ 6) = (R / T) ^ (6 : ℕ) := by ring
    have hrpow : ((R / T) ^ (6 : ℕ)) ^ (1 / (2 * (3 : ℝ))) = R / T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      norm_num
    rw [hsub, hrpow, div_mul_cancel₀ R hT0.ne']

end NumericalThreshold

section RiemannSumLowerCounterexample

/-- Counterexample on the connected complete `2`-uniform hypergraph `K₄` on `Fin 4` (`|E| = 6`,
`Δ = 3`, `η = 3`, `δ = 1 / 100`, `c e = 1`) with non-constant differentiable edge potentials
`Φ e z = 1 + (1 / 100) * ∑ u : e, z u` at multi-point grid resolution `N = 2` and gradient
parameter `k = 3`: all standing and local hypotheses (`PotentialBounds`, connectedness,
differentiability, and `‖gradient (Φ e) z‖ ≤ 3 * c e`) hold simultaneously, yet omitting the
guard `√|V| * k ≤ N` makes `(1 - √|V| * k / N) ^ |E| = 64` strictly exceed
`unitCubeIntegral H Φ / (partitionFun H Φ 2 (fun _ ↦ none) / 2 ^ |V|) ≤ (102 / 100) ^ 6`. -/
theorem riemannSum_approx_lower_counterexample :
    ∃ (H : Hypergraph (Fin 4))
      (Φ : (e : Finset (Fin 4)) → EuclideanSpace ℝ e → ℝ)
      (c : Finset (Fin 4) → ℝ),
      V(H) = Set.univ ∧
      H.IsConnected ∧
      H.IsUniform 2 ∧
      (edgeFinset H).card = 6 ∧
      (∃ e ∈ edgeFinset H, ∃ z₁ ∈ unitBox e, ∃ z₂ ∈ unitBox e, Φ e z₁ ≠ Φ e z₂) ∧
      PotentialBounds H Φ c (1 / 100) 3 3 ∧
      (∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z) ∧
      (∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ (3 : ℝ) * c e) ∧
      unitCubeIntegral H Φ /
          (partitionFun H Φ 2 (fun _ ↦ none) / (2 : ℝ) ^ Fintype.card (Fin 4)) ≤
        (102 / 100 : ℝ) ^ 6 ∧
      (1 - Real.sqrt (Fintype.card (Fin 4)) * 3 / (2 : ℕ)) ^ (edgeFinset H).card = 64 ∧
      unitCubeIntegral H Φ /
          (partitionFun H Φ 2 (fun _ ↦ none) / (2 : ℝ) ^ Fintype.card (Fin 4)) <
        (1 - Real.sqrt (Fintype.card (Fin 4)) * 3 / (2 : ℕ)) ^ (edgeFinset H).card := by
  have hcardE : (edgeFinset k4Hypergraph).card = 6 := by
    have hfilter : edgeFinset k4Hypergraph =
        Finset.univ.filter (fun e : Finset (Fin 4) ↦ e.card = 2) := by
      ext e
      rw [mem_edgeFinset_k4_iff, Finset.mem_filter]
      simp
    rw [hfilter]
    decide
  have hgrad50 : ∀ e ∈ edgeFinset k4Hypergraph, ∀ z ∈ unitBox e,
      ‖gradient (linearEdgePot (1 / 100) e) z‖ ≤ (1 / 50 : ℝ) * (1 : ℝ) := by
    intro e he z _
    rw [norm_gradient_linearEdgePot (by norm_num) e z, mem_edgeFinset_k4_iff.mp he]
    nlinarith [sqrt_two_le_two]
  have hlo : ∀ e ∈ edgeFinset k4Hypergraph, ∀ z ∈ unitBox e,
      (1 : ℝ) ≤ linearEdgePot (1 / 100) e z :=
    fun e he z hz ↦
      ((potentialBounds_iff.mp k4_potentialBounds).2.2.2.2.2 e
        (mem_edgeFinset_iff.mp he) z hz).1
  have hup := riemannSum_approx_upper (H := k4Hypergraph) rfl (linearEdgePot (1 / 100)) 2
    (c := fun _ ↦ 1) (k := 1 / 50) (by norm_num) (fun _ _ ↦ zero_lt_one) hlo
    (fun e _ z _ ↦ differentiableAt_linearEdgePot (1 / 100) e z) hgrad50
  have hsq : Real.sqrt (4 : ℕ) = 2 := by norm_num
  have hup_val :
      unitCubeIntegral k4Hypergraph (linearEdgePot (1 / 100)) /
        (partitionFun k4Hypergraph (linearEdgePot (1 / 100)) 2 (fun _ ↦ none) /
          (2 : ℝ) ^ Fintype.card (Fin 4)) ≤
      (102 / 100 : ℝ) ^ 6 := by
    rw [hcardE, Fintype.card_fin, hsq] at hup
    rw [Fintype.card_fin]
    push_cast at hup
    exact hup.trans (by norm_num)
  have hlhs_val :
      (1 - Real.sqrt (Fintype.card (Fin 4)) * 3 / (2 : ℕ)) ^ (edgeFinset k4Hypergraph).card =
        64 := by
    rw [hcardE, Fintype.card_fin, hsq]
    norm_num
  refine ⟨k4Hypergraph, linearEdgePot (1 / 100), fun _ ↦ 1, rfl, k4_isConnected, k4_isUniform,
    hcardE, ?_, k4_potentialBounds, fun e _ z _ ↦ differentiableAt_linearEdgePot (1 / 100) e z,
    fun e he z hz ↦ (hgrad50 e he z hz).trans (by norm_num), hup_val, hlhs_val, ?_⟩
  · let e₀ : Finset (Fin 4) := {0, 1}
    refine ⟨e₀, mem_edgeFinset_k4_iff.mpr (by decide), 0,
      mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      restrictToEdge e₀ (fun _ ↦ 1),
      restrictToEdge_mem_unitBox e₀ _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hc : (e₀.card : ℝ) = 2 := by exact_mod_cast (by decide : e₀.card = 2)
    simp only [linearEdgePot, PiLp.zero_apply, Finset.sum_const_zero, mul_zero, add_zero,
      restrictToEdge_apply, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, hc]
    norm_num
  · rw [hlhs_val]
    exact lt_of_le_of_lt hup_val (by norm_num)

end RiemannSumLowerCounterexample

end Papers.arxiv_2402_08232
