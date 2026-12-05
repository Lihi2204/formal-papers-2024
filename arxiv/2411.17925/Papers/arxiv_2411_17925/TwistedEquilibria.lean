module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_17925.FixedPointBounds
public import Papers.arxiv_2411_17925.WeightedSynchronization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Twisted Locally Stable Equilibria on `C₅` Above the Uniqueness Coupling Threshold

This module formalizes the 5-cycle (`SimpleGraph.cycleGraph 5`) twisted-equilibrium counterexample
to the global stability-uniqueness claim in Section 2.4, Item 2 (`main.tex`, lines 336–342) of
Abhiram Gorle, *Stability and Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925v1`).

While `unique_stable_fixedPoint_mod_const_of_ge` and
`unique_stable_fixedPoint_mod_const_of_injective_ge` in `FixedPointBounds.lean` establish existence
and uniqueness up to `span(1_N)` within the edge-cohesive region `|θ_i - θ_j| < π / 2` under the
weak coupling condition `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²`, on connected graphs containing
cycles of length `≥ 5` there exist additional locally exponentially stable twisted equilibria
outside the lifted cohesive box whose adjacent phase differences modulo `2π` still lie strictly in
`(-π / 2, π / 2)`.

## Main declarations

* `Papers.«arxiv-2411.17925».erratum_unique_stable_fixedPoint_twisted_counterexample`: on
  `G = SimpleGraph.cycleGraph 5` with distinct zero-sum frequencies `ω_i = (i - 2) / 10000` and
  `K = 100 ≥ (π² / 4) * 5 * λ_max(G) * ‖ω‖₂ / λ₂(G)²`, Brouwer's fixed-point theorem around both
  the origin and the 5-cycle splay configuration constructs two locally exponentially stable
  zero-sum equilibria `θ_coh` and `θ_twist` that are not congruent modulo `span(1_5)` in `ℝ⁵` nor
  modulo `2π ℤ⁵ + span(1_5)` on `𝕋⁵`.
* `Papers.«arxiv-2411.17925».not_forall_unique_locallyStable_fixedPoint_of_ge`: refutation of the
  unrestricted universal claim that any two locally exponentially stable equilibria above the
  Section 2.4 Item 2 coupling bound differ by a uniform constant shift.

## Source correspondence

Addresses Section 2.4, Item 2 (`main.tex`, lines 327 and 336–342) of
`arXiv:2411.17925v1`.

## Formalization notes

* **Non-uniqueness of locally exponentially stable equilibria without edge-cohesiveness
  (`main.tex`, Section 2.4, Item 2, lines 336–342)**: proved in
  `erratum_unique_stable_fixedPoint_twisted_counterexample` and
  `not_forall_unique_locallyStable_fixedPoint_of_ge`; see Item 5 of
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2411_17925

section Cycle5TwistedCounterexample

private lemma abs_coord_le_norm_lp {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) (i : V) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma quarter_lt_cos_two_pi_div_five : (1 / 4 : ℝ) < Real.cos (2 * Real.pi / 5) := by
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma one_lt_algebraicConnectivity_cycleGraph_five :
    1 < (SimpleGraph.cycleGraph 5).algebraicConnectivity := by
  rw [SimpleGraph.algebraicConnectivity_cycleGraph (by norm_num)]
  have hcos : Real.cos (2 * Real.pi / ((5 : ℕ) : ℝ)) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by norm_num; linarith [Real.pi_pos]⟩
      (by norm_num; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hcos
  linarith

private noncomputable def splay5 (i : Fin 5) : ℝ :=
  2 * Real.pi * ((i.val : ℝ) - 2) / 5

private lemma splay5_zero : splay5 0 = -4 * Real.pi / 5 := by
  simp only [splay5, Fin.val_zero, Nat.cast_zero]; ring

private lemma splay5_one : splay5 1 = -2 * Real.pi / 5 := by
  simp only [splay5, Fin.val_one, Nat.cast_one]; ring

private lemma splay5_two : splay5 2 = 0 := by
  simp only [splay5, Fin.val_two, Nat.cast_ofNat]; ring

private lemma splay5_three : splay5 3 = 2 * Real.pi / 5 := by
  have h3 : ((3 : Fin 5).val : ℝ) = 3 := by norm_num
  simp only [splay5, h3]; ring

private lemma splay5_four : splay5 4 = 4 * Real.pi / 5 := by
  have h4 : ((4 : Fin 5).val : ℝ) = 4 := by norm_num
  simp only [splay5, h4]; ring

private lemma sum_splay5 : ∑ i : Fin 5, splay5 i = 0 := by
  rw [Fin.sum_univ_five, splay5_zero, splay5_one, splay5_two, splay5_three, splay5_four]
  ring

private lemma sin_splay5_sub_prev_add (i : Fin 5) (x : ℝ) :
    Real.sin (splay5 i - splay5 (i - 1) + x) = Real.sin (2 * Real.pi / 5 + x) := by
  fin_cases i
  · change Real.sin (splay5 0 - splay5 4 + x) = Real.sin (2 * Real.pi / 5 + x)
    rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi / 5 + x) (-1)]
    refine congrArg Real.sin ?_
    rw [splay5_zero, splay5_four]; push_cast; ring
  · change Real.sin (splay5 1 - splay5 0 + x) = Real.sin (2 * Real.pi / 5 + x)
    refine congrArg Real.sin ?_
    rw [splay5_one, splay5_zero]; ring
  · change Real.sin (splay5 2 - splay5 1 + x) = Real.sin (2 * Real.pi / 5 + x)
    refine congrArg Real.sin ?_
    rw [splay5_two, splay5_one]; ring
  · change Real.sin (splay5 3 - splay5 2 + x) = Real.sin (2 * Real.pi / 5 + x)
    refine congrArg Real.sin ?_
    rw [splay5_three, splay5_two]; ring
  · change Real.sin (splay5 4 - splay5 3 + x) = Real.sin (2 * Real.pi / 5 + x)
    refine congrArg Real.sin ?_
    rw [splay5_four, splay5_three]; ring

private lemma sin_splay5_sub_next_add (i : Fin 5) (x : ℝ) :
    Real.sin (splay5 i - splay5 (i + 1) + x) = -Real.sin (2 * Real.pi / 5 - x) := by
  fin_cases i
  · change Real.sin (splay5 0 - splay5 1 + x) = -Real.sin (2 * Real.pi / 5 - x)
    rw [← Real.sin_neg]
    refine congrArg Real.sin ?_
    rw [splay5_zero, splay5_one]; ring
  · change Real.sin (splay5 1 - splay5 2 + x) = -Real.sin (2 * Real.pi / 5 - x)
    rw [← Real.sin_neg]
    refine congrArg Real.sin ?_
    rw [splay5_one, splay5_two]; ring
  · change Real.sin (splay5 2 - splay5 3 + x) = -Real.sin (2 * Real.pi / 5 - x)
    rw [← Real.sin_neg]
    refine congrArg Real.sin ?_
    rw [splay5_two, splay5_three]; ring
  · change Real.sin (splay5 3 - splay5 4 + x) = -Real.sin (2 * Real.pi / 5 - x)
    rw [← Real.sin_neg]
    refine congrArg Real.sin ?_
    rw [splay5_three, splay5_four]; ring
  · change Real.sin (splay5 4 - splay5 0 + x) = -Real.sin (2 * Real.pi / 5 - x)
    rw [← Real.sin_neg, ← Real.sin_add_int_mul_two_pi (-(2 * Real.pi / 5 - x)) 1]
    refine congrArg Real.sin ?_
    rw [splay5_four, splay5_zero]; push_cast; ring

private noncomputable def splayRem (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi / 5 + x) - Real.sin (2 * Real.pi / 5) - Real.cos (2 * Real.pi / 5) * x

private lemma abs_splayRem_le_sq (x : ℝ) : |splayRem x| ≤ x ^ 2 := by
  have hd : ∀ t : ℝ,
      HasDerivAt splayRem (Real.cos (2 * Real.pi / 5 + t) - Real.cos (2 * Real.pi / 5)) t :=
    fun t ↦ by
      have h1 := ((hasDerivAt_id t).const_add (2 * Real.pi / 5)).sin.sub_const
        (Real.sin (2 * Real.pi / 5))
      have h2 := (hasDerivAt_id t).const_mul (Real.cos (2 * Real.pi / 5))
      exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)
  have hcont : Continuous splayRem :=
    continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have h0 : splayRem 0 = 0 := by simp [splayRem]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope splayRem
      (fun t ↦ Real.cos (2 * Real.pi / 5 + t) - Real.cos (2 * Real.pi / 5)) hx
      hcont.continuousOn (fun t _ ↦ hd t)
    have hmul : splayRem 0 - splayRem x =
        (Real.cos (2 * Real.pi / 5 + ξ) - Real.cos (2 * Real.pi / 5)) * (0 - x) :=
      (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp hξ_eq.symm
    rw [h0, zero_sub, zero_sub] at hmul
    have heq : splayRem x = (Real.cos (2 * Real.pi / 5 + ξ) - Real.cos (2 * Real.pi / 5)) * x := by
      linarith
    have hlip : |Real.cos (2 * Real.pi / 5 + ξ) - Real.cos (2 * Real.pi / 5)| ≤ |ξ| := by
      simpa using Real.abs_cos_sub_cos_le (2 * Real.pi / 5 + ξ) (2 * Real.pi / 5)
    have hξ_le : |ξ| ≤ |x| := by
      rw [abs_of_neg hξ_mem.2, abs_of_neg hx]; linarith [hξ_mem.1]
    rw [heq, abs_mul, ← sq_abs]
    nlinarith [abs_nonneg x]
  · simp [h0]
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope splayRem
      (fun t ↦ Real.cos (2 * Real.pi / 5 + t) - Real.cos (2 * Real.pi / 5)) hx
      hcont.continuousOn (fun t _ ↦ hd t)
    have hmul : splayRem x - splayRem 0 =
        (Real.cos (2 * Real.pi / 5 + ξ) - Real.cos (2 * Real.pi / 5)) * (x - 0) :=
      (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp hξ_eq.symm
    rw [h0, sub_zero, sub_zero] at hmul
    have hlip : |Real.cos (2 * Real.pi / 5 + ξ) - Real.cos (2 * Real.pi / 5)| ≤ |ξ| := by
      simpa using Real.abs_cos_sub_cos_le (2 * Real.pi / 5 + ξ) (2 * Real.pi / 5)
    have hξ_le : |ξ| ≤ |x| := by
      rw [abs_of_pos hξ_mem.1, abs_of_pos hx]; exact hξ_mem.2.le
    rw [hmul, abs_mul, ← sq_abs]
    nlinarith [abs_nonneg x]

private noncomputable def splayRemVec (δ : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  splayRem (δ i - δ (i - 1)) - splayRem (δ (i + 1) - δ i)

private lemma sum_splayRemVec (δ : Fin 5 → ℝ) : ∑ i : Fin 5, splayRemVec δ i = 0 := by
  rw [Fin.sum_univ_five]
  dsimp only [splayRemVec]
  change (splayRem (δ 0 - δ 4) - splayRem (δ 1 - δ 0)) +
      (splayRem (δ 1 - δ 0) - splayRem (δ 2 - δ 1)) +
      (splayRem (δ 2 - δ 1) - splayRem (δ 3 - δ 2)) +
      (splayRem (δ 3 - δ 2) - splayRem (δ 4 - δ 3)) +
      (splayRem (δ 4 - δ 3) - splayRem (δ 0 - δ 4)) = 0
  ring

private lemma cycle5_kuramoto_splay_decomp (ω : Fin 5 → ℝ) (K : ℝ) (δ : Fin 5 → ℝ) (i : Fin 5) :
    graphKuramotoVectorField (SimpleGraph.cycleGraph 5) ω K (fun k ↦ splay5 k + δ k) i =
      ω i - (K / 5) *
        (Real.cos (2 * Real.pi / 5) * (((SimpleGraph.cycleGraph 5).lapMatrix ℝ *ᵥ δ) i) +
          splayRemVec δ i) := by
  have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  have hlap : ((SimpleGraph.cycleGraph 5).lapMatrix ℝ *ᵥ δ) i =
      (δ i - δ (i - 1)) + (δ i - δ (i + 1)) := by
    rw [SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.cycleGraph_neighborFinset,
      Finset.sum_pair hne]
  rw [graphKuramotoVectorField_apply, Fintype.card_fin, Nat.cast_ofNat,
    SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair hne, hlap]
  have h1 : (splay5 i + δ i) - (splay5 (i - 1) + δ (i - 1)) =
      splay5 i - splay5 (i - 1) + (δ i - δ (i - 1)) := by ring
  have h2 : (splay5 i + δ i) - (splay5 (i + 1) + δ (i + 1)) =
      splay5 i - splay5 (i + 1) + (δ i - δ (i + 1)) := by ring
  rw [h1, h2, sin_splay5_sub_prev_add, sin_splay5_sub_next_add]
  have h3 : 2 * Real.pi / 5 - (δ i - δ (i + 1)) = 2 * Real.pi / 5 + (δ (i + 1) - δ i) := by ring
  rw [h3]
  dsimp only [splayRemVec, splayRem]
  ring

private lemma splay5_adj_mod_two_pi {i j : Fin 5}
    (hadj : (SimpleGraph.cycleGraph 5).Adj i j) :
    ∃ k : ℤ, |splay5 i - splay5 j - 2 * Real.pi * k| = 2 * Real.pi / 5 := by
  have hpos : 0 < 2 * Real.pi / 5 := by positivity
  fin_cases i <;> fin_cases j <;>
    (try exact False.elim (by revert hadj; decide))
  · refine ⟨0, ?_⟩
    change |splay5 0 - splay5 1 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_zero, splay5_one]; push_cast
    rw [show -4 * Real.pi / 5 - -2 * Real.pi / 5 - 2 * Real.pi * 0 = -(2 * Real.pi / 5) by ring,
      abs_neg, abs_of_pos hpos]
  · refine ⟨-1, ?_⟩
    change |splay5 0 - splay5 4 - 2 * Real.pi * ((-1 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_zero, splay5_four]; push_cast
    rw [show -4 * Real.pi / 5 - 4 * Real.pi / 5 - 2 * Real.pi * (-1) = 2 * Real.pi / 5 by ring,
      abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 1 - splay5 0 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_one, splay5_zero]; push_cast
    rw [show -2 * Real.pi / 5 - -4 * Real.pi / 5 - 2 * Real.pi * 0 = 2 * Real.pi / 5 by ring,
      abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 1 - splay5 2 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_one, splay5_two]; push_cast
    rw [show -2 * Real.pi / 5 - 0 - 2 * Real.pi * 0 = -(2 * Real.pi / 5) by ring,
      abs_neg, abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 2 - splay5 1 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_two, splay5_one]; push_cast
    rw [show 0 - -2 * Real.pi / 5 - 2 * Real.pi * 0 = 2 * Real.pi / 5 by ring,
      abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 2 - splay5 3 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_two, splay5_three]; push_cast
    rw [show 0 - 2 * Real.pi / 5 - 2 * Real.pi * 0 = -(2 * Real.pi / 5) by ring,
      abs_neg, abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 3 - splay5 2 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_three, splay5_two]; push_cast
    rw [show 2 * Real.pi / 5 - 0 - 2 * Real.pi * 0 = 2 * Real.pi / 5 by ring,
      abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 3 - splay5 4 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_three, splay5_four]; push_cast
    rw [show 2 * Real.pi / 5 - 4 * Real.pi / 5 - 2 * Real.pi * 0 = -(2 * Real.pi / 5) by ring,
      abs_neg, abs_of_pos hpos]
  · refine ⟨1, ?_⟩
    change |splay5 4 - splay5 0 - 2 * Real.pi * ((1 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_four, splay5_zero]; push_cast
    rw [show 4 * Real.pi / 5 - -4 * Real.pi / 5 - 2 * Real.pi * 1 = -(2 * Real.pi / 5) by ring,
      abs_neg, abs_of_pos hpos]
  · refine ⟨0, ?_⟩
    change |splay5 4 - splay5 3 - 2 * Real.pi * ((0 : ℤ) : ℝ)| = 2 * Real.pi / 5
    rw [splay5_four, splay5_three]; push_cast
    rw [show 4 * Real.pi / 5 - 2 * Real.pi / 5 - 2 * Real.pi * 0 = 2 * Real.pi / 5 by ring,
      abs_of_pos hpos]

/-- **Counterexample on `C₅` (`Fin 5`) to global uniqueness of locally exponentially stable fixed
points (`main.tex`, Section 2.4, Item 2, lines 336–342)**: on the connected 5-cycle
`G = SimpleGraph.cycleGraph 5` with distinct zero-sum natural frequencies
`ω_i = (i - 2) / 10000` (`Function.Injective ω`, `∑ i, ω i = 0`) and coupling `K = 100` exceeding
`(π² / 4) * 5 * λ_max(G) * ‖ω‖₂ / λ₂(G)²`, there exist two zero-sum equilibria `θ_coh` and
`θ_twist` of `graphKuramotoVectorField G ω K` such that:
1. Both `θ_coh` and `θ_twist` have strictly positive edge cosines `cos(θ_i - θ_j) > 0` on every
   edge of `G`, and both rotational orbits `[θ_coh]` and `[θ_twist]` are locally exponentially
   stable under `graphKuramotoFlow G ω K`;
2. Yet `θ_twist` and `θ_coh` are not congruent modulo `span(1_5)` in `ℝ⁵` nor modulo
   `2π ℤ⁵ + span(1_5)` on the 5-torus `𝕋⁵`. -/
theorem erratum_unique_stable_fixedPoint_twisted_counterexample :
    let G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
    let ω : Fin 5 → ℝ := fun i ↦ ((i.val : ℝ) - 2) / 10000
    let K : ℝ := 100
    G.Connected ∧
      2 ≤ Fintype.card (Fin 5) ∧
      Function.Injective ω ∧
      (∑ i : Fin 5, ω i = 0) ∧
      0 < K ∧
      (Real.pi ^ 2 / 4) *
        ((Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K ∧
      ∃ θ_coh θ_twist : Fin 5 → ℝ,
        graphKuramotoVectorField G ω K θ_coh = 0 ∧
        graphKuramotoVectorField G ω K θ_twist = 0 ∧
        (∑ i : Fin 5, θ_coh i = 0) ∧
        (∑ i : Fin 5, θ_twist i = 0) ∧
        (∀ i j : Fin 5, G.Adj i j →
          0 < Real.cos (θ_coh i - θ_coh j) ∧ 0 < Real.cos (θ_twist i - θ_twist j)) ∧
        (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ (Fin 5),
          distToEquilibriumOrbit θ_coh θ₀ < δ →
            ∀ t ≥ 0,
              distToEquilibriumOrbit θ_coh (graphKuramotoFlow G ω K t θ₀) ≤
                Real.exp (-α * t) * distToEquilibriumOrbit θ_coh θ₀) ∧
        (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ (Fin 5),
          distToEquilibriumOrbit θ_twist θ₀ < δ →
            ∀ t ≥ 0,
              distToEquilibriumOrbit θ_twist (graphKuramotoFlow G ω K t θ₀) ≤
                Real.exp (-α * t) * distToEquilibriumOrbit θ_twist θ₀) ∧
        (¬ ∃ c : ℝ, ∀ i : Fin 5, θ_twist i = θ_coh i + c) ∧
        (¬ ∃ (c : ℝ) (k : Fin 5 → ℤ),
          ∀ i : Fin 5, θ_twist i = θ_coh i + c + 2 * Real.pi * (k i)) := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
  set ω : Fin 5 → ℝ := fun i ↦ ((i.val : ℝ) - 2) / 10000
  set K : ℝ := 100
  have hG : G.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 4)
  have hV : 2 ≤ Fintype.card (Fin 5) := by decide
  have hω_inj : Function.Injective ω := fun i j hij ↦ by
    dsimp only [ω] at hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hω_sum : ∑ i : Fin 5, ω i = 0 := by
    simp only [ω, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have hK_pos : 0 < K := by norm_num [K]
  have hω_norm_le : ‖WithLp.toLp 2 ω‖ ≤ 4 / 10000 := by
    have hsq : ‖WithLp.toLp 2 ω‖ ^ 2 ≤ (4 / 10000 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [ω, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have ha_gt1 : 1 < G.algebraicConnectivity := one_lt_algebraicConnectivity_cycleGraph_five
  have hmax_le4 : G.maxLapEigenvalue ≤ 4 := SimpleGraph.maxLapEigenvalue_cycleGraph_le (by norm_num)
  have hK_ge :
      (Real.pi ^ 2 / 4) *
        ((Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
          G.algebraicConnectivity ^ 2) ≤ K := by
    have ha_sq : 1 ≤ G.algebraicConnectivity ^ 2 := by nlinarith
    have ha_pos : 0 < G.algebraicConnectivity ^ 2 := by positivity
    have hmax_nn : 0 ≤ G.maxLapEigenvalue := SimpleGraph.maxLapEigenvalue_nonneg G
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_sq : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith [Real.pi_pos]
    have hnum_le : (Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ ≤
        5 * 4 * (4 / 10000) := by
      rw [Fintype.card_fin, Nat.cast_ofNat]
      nlinarith [norm_nonneg (WithLp.toLp 2 ω)]
    have hfrac_nn :
        0 ≤ (Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
            G.algebraicConnectivity ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmax_nn) (norm_nonneg _)) ha_pos.le
    have hfrac_le :
        (Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
            G.algebraicConnectivity ^ 2 ≤ 5 * 4 * (4 / 10000) := by
      rw [div_le_iff₀ ha_pos]
      nlinarith
    have hprod_le :
        (Real.pi ^ 2 / 4) *
            ((Fintype.card (Fin 5) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
              G.algebraicConnectivity ^ 2) ≤ 4 * (5 * 4 * (4 / 10000)) :=
      mul_le_mul hpi_sq hfrac_le hfrac_nn (by norm_num)
    dsimp [K]; linarith
  -- 1. Obtain the cohesive equilibrium `θ_coh` and bound its 2-norm via `norm_fixedPointMap_le`.
  obtain ⟨θ_coh, hcoh_eq, hcoh_sum, _, _, hcoh_pair, hstab_coh, _⟩ :=
    unique_stable_fixedPoint_mod_const_of_injective_ge G hG hV hω_inj hω_sum hK_ge
  obtain ⟨D, hD⟩ := G.exists_isOrientationOf
  have hcoh_edge_le : ∀ e, D.Adj e.1 e.2 → |((D.incMatrix ℝ)ᵀ *ᵥ θ_coh) e| ≤ Real.pi / 2 :=
    fun e _ ↦ by
      rw [D.incMatrix_transpose_mulVec_apply ℝ θ_coh e]
      split_ifs
      · exact (hcoh_pair e.2 e.1).le
      · simp [Real.pi_div_two_pos.le]
  have hcoh_fix : fixedPointMap D ω K θ_coh = θ_coh :=
    (equilibrium_iff_fixedPointMap hD hG hω_sum hK_pos hcoh_sum hcoh_edge_le).mp hcoh_eq
  have hcoh_norm : ‖WithLp.toLp 2 θ_coh‖ ≤ 1 / 100 := by
    rw [← hcoh_fix]
    have hle := norm_fixedPointMap_le hD hG hV hω_sum hK_pos hcoh_edge_le
    have ha_pos : 0 < G.algebraicConnectivity := by linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hdiv_le :
        (Fintype.card (Fin 5) : ℝ) * ‖WithLp.toLp 2 ω‖ / (K * G.algebraicConnectivity) ≤
          5 * (4 / 10000) / 100 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, div_le_iff₀ (mul_pos hK_pos ha_pos)]
      dsimp [K]; nlinarith [norm_nonneg (WithLp.toLp 2 ω)]
    refine hle.trans ?_
    nlinarith [Real.pi_pos, norm_nonneg (WithLp.toLp 2 ω)]
  -- 2. Construct the twisted equilibrium `θ_twist = splay5 + δ_star` via Brouwer on radius `1/200`.
  have hL_eq : weightedIncidenceLaplacian D (fun _ ↦ 1) = G.lapMatrix ℝ :=
    weightedIncidenceLaplacian_one hD
  set c5 : ℝ := Real.cos (2 * Real.pi / 5)
  have hc5_gt : (1 / 4 : ℝ) < c5 := quarter_lt_cos_two_pi_div_five
  have hc5_pos : 0 < c5 := by linarith
  let rhsVec : (Fin 5 → ℝ) → Fin 5 → ℝ :=
    fun δ i ↦ (5 / (K * c5)) * ω i - (1 / c5) * splayRemVec δ i
  let twistMap : (Fin 5 → ℝ) → Fin 5 → ℝ := fun δ ↦ (G.lapMatrix ℝ).pinv *ᵥ rhsVec δ
  let ρ : ℝ := 1 / 200
  let S : Set (EuclideanSpace ℝ (Fin 5)) :=
    {x : EuclideanSpace ℝ (Fin 5) | ∑ i : Fin 5, WithLp.ofLp x i = 0} ∩ Metric.closedBall 0 ρ
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 5)) ρ).inter_left
      (isClosed_eq (continuous_finsetSum (Finset.univ : Finset (Fin 5)) fun i _ ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous) continuous_const)
  have hS_conv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall 0 ρ)
    intro x hx y hy a b _ _ _
    change ∑ i : Fin 5, (a • x + b • y).ofLp i = 0
    have hx' : ∑ i : Fin 5, x.ofLp i = 0 := hx
    have hy' : ∑ i : Fin 5, y.ofLp i = 0 := hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx', hy', mul_zero, add_zero]
  let F : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun x ↦ WithLp.toLp 2 (twistMap (WithLp.ofLp x))
  have hrhs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ rhsVec (WithLp.ofLp x)) := by
    rw [continuous_pi_iff]
    intro i
    have hrem_cont : ∀ a b : Fin 5,
        Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ splayRem (x a - x b)) := fun a b ↦ by
      dsimp only [splayRem]
      have hdiff : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x a - x b) :=
        (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.sub
          (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous
      exact ((Real.continuous_sin.comp (continuous_const.add hdiff)).sub continuous_const).sub
        (continuous_const.mul hdiff)
    dsimp only [rhsVec, splayRemVec]
    exact continuous_const.sub (continuous_const.mul ((hrem_cont i (i - 1)).sub
      (hrem_cont (i + 1) i)))
  have hF_cont : Continuous F := by
    have hpi : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ twistMap (WithLp.ofLp x)) := by
      rw [continuous_pi_iff]
      intro i
      simp only [twistMap, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum (Finset.univ : Finset (Fin 5)) fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hrhs_cont)
    exact ((EuclideanSpace.equiv (Fin 5) ℝ).symm :
      (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5)).continuous.comp hpi
  have hrhs_sum : ∀ δ : Fin 5 → ℝ, ∑ i : Fin 5, rhsVec δ i = 0 := fun δ ↦ by
    simp only [rhsVec, Finset.sum_sub_distrib, ← Finset.mul_sum, hω_sum, sum_splayRemVec,
      mul_zero, sub_zero]
  have hF_maps : Set.MapsTo F S S := by
    intro x hx
    have hpinv := weightedIncidenceLaplacian_mulVec_pinv_mulVec hD hG (fun _ _ ↦ one_pos)
      (hrhs_sum (WithLp.ofLp x))
    rw [hL_eq] at hpinv
    refine ⟨hpinv.2, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_pinv := norm_weightedIncidenceLaplacian_pinv_mulVec_le hD hG one_pos
      (fun _ _ ↦ le_rfl) (hrhs_sum (WithLp.ofLp x))
    rw [hL_eq, one_mul] at hnorm_pinv
    have hx_norm : ‖x‖ ≤ 1 / 200 := by simpa [S, ρ, dist_zero_right] using hx.2
    have hcoord_rhs : ∀ i : Fin 5, |rhsVec (WithLp.ofLp x) i| ≤ 1 / 1000 := fun i ↦ by
      have hω_i : |ω i| ≤ 2 / 10000 := by fin_cases i <;> norm_num [ω]
      have hdiff1 : |x i - x (i - 1)| ≤ 1 / 100 := by
        have hi := abs_coord_le_norm_lp x i
        have hj := abs_coord_le_norm_lp x (i - 1)
        linarith [abs_sub (x i) (x (i - 1))]
      have hdiff2 : |x (i + 1) - x i| ≤ 1 / 100 := by
        have hi := abs_coord_le_norm_lp x (i + 1)
        have hj := abs_coord_le_norm_lp x i
        linarith [abs_sub (x (i + 1)) (x i)]
      have hr1 : |splayRem (x i - x (i - 1))| ≤ (1 / 100 : ℝ) ^ 2 :=
        (abs_splayRem_le_sq _).trans (by rw [← sq_abs]; nlinarith [abs_nonneg (x i - x (i - 1))])
      have hr2 : |splayRem (x (i + 1) - x i)| ≤ (1 / 100 : ℝ) ^ 2 :=
        (abs_splayRem_le_sq _).trans (by rw [← sq_abs]; nlinarith [abs_nonneg (x (i + 1) - x i)])
      have hrem_i : |splayRemVec (WithLp.ofLp x) i| ≤ 2 / 10000 := by
        dsimp only [splayRemVec]
        linarith [abs_sub (splayRem (x i - x (i - 1))) (splayRem (x (i + 1) - x i))]
      have hterm1 : |(5 / (K * c5)) * ω i| ≤ (1 / c5) * (1 / 100000) := by
        rw [abs_mul, abs_of_pos (by dsimp [K]; positivity)]
        have h1 : (5 / (K * c5)) * |ω i| = (1 / c5) * ((5 / K) * |ω i|) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (by positivity)
      have hterm2 : |(1 / c5) * splayRemVec (WithLp.ofLp x) i| ≤ (1 / c5) * (2 / 10000) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left hrem_i (by positivity)
      have hinv_c5 : 1 / c5 < 4 := by rw [div_lt_iff₀ hc5_pos]; linarith
      dsimp only [rhsVec]
      linarith [abs_sub ((5 / (K * c5)) * ω i) ((1 / c5) * splayRemVec (WithLp.ofLp x) i)]
    have hrhs_norm : ‖WithLp.toLp 2 (rhsVec (WithLp.ofLp x))‖ ≤ 3 / 1000 := by
      have hsq : ‖WithLp.toLp 2 (rhsVec (WithLp.ofLp x))‖ ^ 2 ≤ (3 / 1000 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum_le :
            (∑ i : Fin 5, (rhsVec (WithLp.ofLp x) i) ^ 2) ≤ ∑ _i : Fin 5, (1 / 1000 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            nlinarith [hcoord_rhs i, abs_nonneg (rhsVec (WithLp.ofLp x) i)]
        calc
          (∑ i : Fin 5, (WithLp.toLp 2 (rhsVec (WithLp.ofLp x)) i) ^ 2)
              ≤ ∑ _i : Fin 5, (1 / 1000 : ℝ) ^ 2 := hsum_le
          _ ≤ (3 / 1000 : ℝ) ^ 2 := by norm_num
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hdiv_le :
        ‖WithLp.toLp 2 (rhsVec (WithLp.ofLp x))‖ / G.algebraicConnectivity ≤ 3 / 1000 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (rhsVec (WithLp.ofLp x)))]
    exact (hnorm_pinv.trans hdiv_le).trans (by norm_num [ρ])
  obtain ⟨xstar, hxstar_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex hS_comp hS_conv ⟨0, by simp [S, ρ]⟩
      ⟨hF_maps.restrict F S S, hF_cont.continuousOn.mapsToRestrict hF_maps⟩
  set δ_star : Fin 5 → ℝ := WithLp.ofLp xstar.1
  have hδ_sum : ∑ i : Fin 5, δ_star i = 0 := xstar.2.1
  have hδ_norm : ‖WithLp.toLp 2 δ_star‖ ≤ 1 / 200 := by
    simpa [S, ρ, δ_star, dist_zero_right] using xstar.2.2
  have hδ_fix : twistMap δ_star = δ_star := congrArg (fun y : S ↦ WithLp.ofLp y.1) hxstar_fix
  set θ_twist : Fin 5 → ℝ := fun i ↦ splay5 i + δ_star i
  have htwist_sum : ∑ i : Fin 5, θ_twist i = 0 := by
    simp only [θ_twist, Finset.sum_add_distrib, sum_splay5, hδ_sum, add_zero]
  have htwist_eq : graphKuramotoVectorField G ω K θ_twist = 0 := by
    have hpinv := (weightedIncidenceLaplacian_mulVec_pinv_mulVec hD hG (fun _ _ ↦ one_pos)
      (hrhs_sum δ_star)).1
    rw [hL_eq] at hpinv
    change G.lapMatrix ℝ *ᵥ twistMap δ_star = rhsVec δ_star at hpinv
    rw [hδ_fix] at hpinv
    ext i
    rw [Pi.zero_apply]
    have hi := congr_fun hpinv i
    dsimp only [rhsVec] at hi
    rw [cycle5_kuramoto_splay_decomp ω K δ_star i]
    have h1 : c5 * ((G.lapMatrix ℝ *ᵥ δ_star) i) + splayRemVec δ_star i = (5 / K) * ω i := by
      have hm := congrArg (c5 * ·) hi
      field_simp [hc5_pos.ne', hK_pos.ne'] at hm ⊢
      linarith
    rw [h1]
    field_simp [hK_pos.ne']
    ring
  -- 3. Verify torus-cohesiveness (`γ = 9 * π / 20 < π / 2`), positive cosines, and stability.
  set γ : ℝ := 9 * Real.pi / 20
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_lt : γ < Real.pi / 2 := by dsimp [γ]; linarith [Real.pi_pos]
  have htwist_torus : ∀ i j : Fin 5, G.Adj i j →
      ∃ k : ℤ, |θ_twist i - θ_twist j - 2 * Real.pi * k| ≤ γ := fun i j hij ↦ by
    obtain ⟨k, hk⟩ := splay5_adj_mod_two_pi hij
    refine ⟨k, ?_⟩
    have hi := abs_coord_le_norm_lp (WithLp.toLp 2 δ_star) i
    have hj := abs_coord_le_norm_lp (WithLp.toLp 2 δ_star) j
    have hδ_diff : |δ_star i - δ_star j| ≤ 1 / 100 := by
      linarith [abs_sub (δ_star i) (δ_star j), hδ_norm]
    have hdecomp : θ_twist i - θ_twist j - 2 * Real.pi * k =
        (splay5 i - splay5 j - 2 * Real.pi * k) + (δ_star i - δ_star j) := by
      dsimp [θ_twist]; ring
    rw [hdecomp]
    dsimp [γ]
    linarith [abs_add_le (splay5 i - splay5 j - 2 * Real.pi * k) (δ_star i - δ_star j), hk,
      Real.pi_gt_three]
  have hcos_edges : ∀ i j : Fin 5, G.Adj i j →
      0 < Real.cos (θ_coh i - θ_coh j) ∧ 0 < Real.cos (θ_twist i - θ_twist j) := fun i j hij ↦ by
    obtain ⟨k₂, hk₂⟩ := htwist_torus i j hij
    constructor
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp (hcoh_pair i j)).1],
        (abs_lt.mp (hcoh_pair i j)).2⟩
    · rw [show θ_twist i - θ_twist j =
          (θ_twist i - θ_twist j - 2 * Real.pi * k₂) + (k₂ : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hk₂).1],
        lt_of_le_of_lt (abs_le.mp hk₂).2 hγ_lt⟩
  obtain ⟨δ₂, hδ₂_pos, hstab₂⟩ := local_exponential_stability_graphKuramotoFlow_mod_two_pi
    G hV hG hK_pos ω htwist_eq hγ_nn hγ_lt htwist_torus
  set α₂ : ℝ := (K / Fintype.card (Fin 5)) * Real.cos ((γ + Real.pi / 2) / 2) *
    G.algebraicConnectivity
  have hα₂_pos : 0 < α₂ := by
    have hcos_pos : 0 < Real.cos ((γ + Real.pi / 2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    dsimp [α₂]; rw [Fintype.card_fin]; positivity
  -- 4. Prove non-congruence modulo `2π ℤ⁵ + span(1_5)` (hence also modulo `span(1_5)`).
  have hnot_torus :
      ¬ ∃ (c : ℝ) (k : Fin 5 → ℤ),
        ∀ i : Fin 5, θ_twist i = θ_coh i + c + 2 * Real.pi * (k i) := by
    rintro ⟨c, k, hck⟩
    have hdiff :
        (θ_twist 1 - θ_twist 0) - (θ_coh 1 - θ_coh 0) =
          2 * Real.pi * (((k 1 - k 0 : ℤ) : ℝ)) := by
      rw [hck 1, hck 0]; push_cast; ring
    have hsplay01 : splay5 1 - splay5 0 = 2 * Real.pi / 5 := by
      rw [splay5_one, splay5_zero]; ring
    have hδ01 : |δ_star 1 - δ_star 0| ≤ 1 / 100 := by
      have h1 := abs_coord_le_norm_lp (WithLp.toLp 2 δ_star) 1
      have h0 := abs_coord_le_norm_lp (WithLp.toLp 2 δ_star) 0
      linarith [abs_sub (δ_star 1) (δ_star 0), hδ_norm]
    have hcoh01 : |θ_coh 1 - θ_coh 0| ≤ 2 / 100 := by
      have h1 := abs_coord_le_norm_lp (WithLp.toLp 2 θ_coh) 1
      have h0 := abs_coord_le_norm_lp (WithLp.toLp 2 θ_coh) 0
      linarith [abs_sub (θ_coh 1) (θ_coh 0), hcoh_norm]
    have htw01 : θ_twist 1 - θ_twist 0 = 2 * Real.pi / 5 + (δ_star 1 - δ_star 0) := by
      dsimp [θ_twist]; linarith [hsplay01]
    set m : ℤ := k 1 - k 0
    have hm_gt : 0 < 2 * Real.pi * (m : ℝ) := by
      rw [← hdiff, htw01]
      linarith [(abs_le.mp hδ01).1, (abs_le.mp hcoh01).2, Real.pi_gt_three]
    have hm_lt : 2 * Real.pi * (m : ℝ) < 2 * Real.pi * 1 := by
      rw [← hdiff, htw01]
      linarith [(abs_le.mp hδ01).2, (abs_le.mp hcoh01).1, Real.pi_gt_three]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
      pos_of_mul_pos_right hm_gt (by positivity : 0 ≤ 2 * Real.pi)
    have hm_lt1_r : (m : ℝ) < 1 :=
      lt_of_mul_lt_mul_left hm_lt (by positivity : 0 ≤ 2 * Real.pi)
    have hm_pos_z : 0 < m := by exact_mod_cast hm_pos_r
    have hm_lt1_z : m < 1 := by exact_mod_cast hm_lt1_r
    omega
  have hnot_const : ¬ ∃ c : ℝ, ∀ i : Fin 5, θ_twist i = θ_coh i + c := by
    rintro ⟨c, hc⟩
    exact hnot_torus ⟨c, fun _ ↦ 0, fun i ↦ by simp [hc i]⟩
  exact ⟨hG, hV, hω_inj, hω_sum, hK_pos, hK_ge, θ_coh, θ_twist, hcoh_eq, htwist_eq,
    hcoh_sum, htwist_sum, hcos_edges, hstab_coh,
    ⟨δ₂, hδ₂_pos, α₂, hα₂_pos, fun θ₀ hθ₀ t ht ↦ (hstab₂ θ₀ hθ₀).2.1 t ht⟩,
    hnot_const, hnot_torus⟩

/-- **Refutation of universal global stability-uniqueness (`main.tex`, Section 2.4, Item 2)**:
it is not true for every connected graph `G` (`N ≥ 2`), distinct zero-mean frequency vector `ω`,
and coupling `K ≥ (π² / 4) N λ_max(G) ‖ω‖₂ / λ₂(G)²` that any two locally exponentially stable
equilibria of `graphKuramotoVectorField G ω K` differ by a uniform constant shift in `span(1_N)`. -/
theorem not_forall_unique_locallyStable_fixedPoint_of_ge :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected →
        2 ≤ Fintype.card (Fin n) →
        ∀ (ω : Fin n → ℝ),
          Function.Injective ω →
          (∑ i : Fin n, ω i = 0) →
          ∀ (K : ℝ),
            0 < K →
            (Real.pi ^ 2 / 4) *
              ((Fintype.card (Fin n) : ℝ) * G.maxLapEigenvalue * ‖WithLp.toLp 2 ω‖ /
                G.algebraicConnectivity ^ 2) ≤ K →
            ∀ (θ₁ θ₂ : Fin n → ℝ),
              graphKuramotoVectorField G ω K θ₁ = 0 →
              graphKuramotoVectorField G ω K θ₂ = 0 →
              (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ (Fin n),
                distToEquilibriumOrbit θ₁ θ₀ < δ →
                  ∀ t ≥ 0,
                    distToEquilibriumOrbit θ₁ (graphKuramotoFlow G ω K t θ₀) ≤
                      Real.exp (-α * t) * distToEquilibriumOrbit θ₁ θ₀) →
              (∃ δ > 0, ∃ α > 0, ∀ θ₀ : EuclideanSpace ℝ (Fin n),
                distToEquilibriumOrbit θ₂ θ₀ < δ →
                  ∀ t ≥ 0,
                    distToEquilibriumOrbit θ₂ (graphKuramotoFlow G ω K t θ₀) ≤
                      Real.exp (-α * t) * distToEquilibriumOrbit θ₂ θ₀) →
              ∃ c : ℝ, ∀ i : Fin n, θ₂ i = θ₁ i + c := by
  intro hall
  obtain ⟨hG, hV, hω_inj, hω_sum, hK_pos, hK_ge, θ_coh, θ_twist, hcoh_eq, htwist_eq,
    _, _, _, hstab_coh, hstab_twist, hnot_const, _⟩ :=
    erratum_unique_stable_fixedPoint_twisted_counterexample
  exact hnot_const (hall 5 (SimpleGraph.cycleGraph 5) hG hV
    (fun i ↦ ((i.val : ℝ) - 2) / 10000) hω_inj hω_sum 100 hK_pos hK_ge
    θ_coh θ_twist hcoh_eq htwist_eq hstab_coh hstab_twist)

end Cycle5TwistedCounterexample

end Papers.arxiv_2411_17925
