module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v1),
   https://arxiv.org/abs/2407.19536v1, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.QuantumChannelNorms
public import Papers.arxiv_2407_19536.QuantumChannels
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Order.Compact

/-!
# Convergence Criteria, Random-Unitary Example, and Invariant Subspaces

This module formalizes the remaining convergence criteria and structural results of Section 4.2
of the paper using standard Lean axioms:

1. Theorem 6 (`th:7`): the restricted superoperator trace norm `opTraceNormOn` on an invariant
   subspace `W_hat ≤ F₁ →L[ℂ] F₁` and `channelConverges_of_subspace_contraction`.
2. Example 2 (`ex:2`): explicit block-unitary quantum channel `ex2ChannelT` and random-unitary
   channel `ex2ChannelR`, equations `(4.33)` (`eq:3.30`), traced `(4.34)`, Case (i) (`p̄11 = 1`)
   consistency/decoupling, and Case (ii) (`p̄11 < 1`) contraction and infinite random-unitary
   channel expansion.
3. Maximal positive invariant subspace `V̂` (`channelMaxPosInvariantSubspace`), divergence when a
   positive component enters `V̂`, compactness attainment of `opTraceNorm`, Lemma 5 (`lm:5`), and
   Corollary 2 (`cor:2`).

## Source correspondence

* `paper.v2.tex` Section 4.2 (`sec:2.b`), lines 2416-2521 and 2637-2703: Theorem 6 (`th:7`),
  Example 2 (`ex:2`), positive invariant subspace `V̂`, divergence argument, Lemma 5 (`lm:5`),
  and Corollary 2 (`cor:2`), `arXiv:2407.19536v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped CStarAlgebra ComplexOrder InnerProductSpace
open Filter Topology

private lemma cp_toLinearMap_apply {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : A →CP B) (a : A) : Φ.toLinearMap a = Φ a := rfl

section SubspaceTraceNormAndTheoremSeven

variable {E G H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Superoperator trace norm restricted to positive operators in a subspace `W_hat`
(`‖S‖_{t,W_hat}` in Theorem 6 / `th:7`). -/
noncomputable def opTraceNormOn (W_hat : Submodule ℂ (E →L[ℂ] E))
    (S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)) : ℝ :=
  sSup { x : ℝ | ∃ σ ∈ W_hat, 0 ≤ σ ∧ posTraceNorm σ = 1 ∧ posTraceNorm (S σ) = x }

/-- Definitional equation for `opTraceNormOn`. -/
theorem opTraceNormOn_def (W_hat : Submodule ℂ (E →L[ℂ] E))
    (S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)) :
    opTraceNormOn W_hat S =
      sSup { x : ℝ | ∃ σ ∈ W_hat, 0 ≤ σ ∧ posTraceNorm σ = 1 ∧ posTraceNorm (S σ) = x } := by
  rfl

/-- Restricting `opTraceNormOn` to `⊤` recovers `opTraceNorm`. -/
@[simp] theorem opTraceNormOn_top (S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)) :
    opTraceNormOn (⊤ : Submodule ℂ (E →L[ℂ] E)) S = opTraceNorm S := by
  rw [opTraceNormOn_def, opTraceNorm_def]; simp only [Submodule.mem_top, true_and]

/-- Restricting `opTraceNormOn` to `⊥` yields `0`. -/
@[simp] theorem opTraceNormOn_bot (S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)) :
    opTraceNormOn (⊥ : Submodule ℂ (E →L[ℂ] E)) S = 0 := by
  rw [opTraceNormOn_def]
  have hempty : { x : ℝ | ∃ σ ∈ (⊥ : Submodule ℂ (E →L[ℂ] E)),
      0 ≤ σ ∧ posTraceNorm σ = 1 ∧ posTraceNorm (S σ) = x } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨σ, hσ, _, htr, _⟩ => by
      rw [(Submodule.mem_bot ℂ).mp hσ, posTraceNorm_zero] at htr; norm_num at htr
  rw [hempty, Real.sSup_empty]

/-- Upper boundedness of the defining set of `opTraceNormOn` for positive-preserving maps. -/
theorem bddAbove_opTraceNormOn (W_hat : Submodule ℂ (E →L[ℂ] E))
    {S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)} (hS : IsPositivePreserving S) :
    BddAbove
      { x : ℝ | ∃ σ ∈ W_hat, 0 ≤ σ ∧ posTraceNorm σ = 1 ∧ posTraceNorm (S σ) = x } := by
  obtain ⟨M, hM⟩ := bddAbove_opTraceNorm hS
  exact ⟨M, fun _ ⟨σ, _, hσ, htr, h⟩ => hM ⟨σ, hσ, htr, h⟩⟩

/-- Nonnegativity of `opTraceNormOn` for positive-preserving maps. -/
theorem opTraceNormOn_nonneg (W_hat : Submodule ℂ (E →L[ℂ] E))
    {S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)} (hS : IsPositivePreserving S) :
    0 ≤ opTraceNormOn W_hat S := by
  rw [opTraceNormOn_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hσ, _, h⟩ =>
    h ▸ posTraceNorm_nonneg (isPositivePreserving_iff.mp hS hσ)

/-- Homogeneity bound `‖S σ‖_t ≤ ‖S‖_{t,W_hat} ‖σ‖_t` for positive `σ ∈ W_hat`. -/
theorem opTraceNormOn_apply_le {W_hat : Submodule ℂ (E →L[ℂ] E)}
    {S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)} (hS : IsPositivePreserving S) {σ : E →L[ℂ] E}
    (hσW : σ ∈ W_hat) (hσ : 0 ≤ σ) :
    posTraceNorm (S σ) ≤ opTraceNormOn W_hat S * posTraceNorm σ := by
  by_cases h0 : σ = 0
  · simp [h0]
  · have hpos : 0 < posTraceNorm σ := posTraceNorm_pos_of_ne_zero hσ h0
    let σ' : E →L[ℂ] E := (((posTraceNorm σ)⁻¹ : ℝ) : ℂ) • σ
    have hσ' : 0 ≤ σ' :=
      smul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hpos.le)) hσ
    have htr' : posTraceNorm σ' = 1 := by rw [posTraceNorm_smul_real, inv_mul_cancel₀ hpos.ne']
    have hsup : posTraceNorm (S σ') ≤ opTraceNormOn W_hat S :=
      le_csSup (bddAbove_opTraceNormOn W_hat hS) ⟨σ', W_hat.smul_mem _ hσW, hσ', htr', rfl⟩
    rwa [map_smul, posTraceNorm_smul_real, inv_mul_le_iff₀ hpos, mul_comm] at hsup

/-- Monotonicity `‖S‖_{t,W_hat} ≤ ‖S‖_t`. -/
theorem opTraceNormOn_le_opTraceNorm (W_hat : Submodule ℂ (E →L[ℂ] E))
    {S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)} (hS : IsPositivePreserving S) :
    opTraceNormOn W_hat S ≤ opTraceNorm S := by
  rw [opTraceNormOn_def]
  refine Real.sSup_le (fun _ ⟨σ, _, hσ, htr, h⟩ => ?_) (opTraceNorm_nonneg hS)
  rw [opTraceNorm_def]; exact le_csSup (bddAbove_opTraceNorm hS) ⟨σ, hσ, htr, h⟩

/-- Trace identity `Tr(T̃₀₁ σ) + Tr(T̃₁₁ σ) = Tr(σ)` from trace preservation of `T̃₀₁ + T̃₁₁`. -/
theorem traceCLM_channelLoop01_add_loop11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ : F₁ →L[ℂ] F₁) :
    TauCeti.traceCLM ℂ ↥F₁ᗮ (channelLoop01 H₁ F₁ T R σ) +
        TauCeti.traceCLM ℂ F₁ (channelLoop11 H₁ F₁ T R σ) =
      TauCeti.traceCLM ℂ F₁ σ := by
  have htr := (channelLoop01_add_loop11 H₁ F₁ T R).trace_eq σ
  rwa [channelLoop01_add_loop11_apply, map_add, (embedSub F₁ᗮ).trace_eq,
    (embedSub F₁).trace_eq] at htr

/-- Positive trace-norm identity `‖T̃₀₁ σ‖_t + ‖T̃₁₁ σ‖_t = ‖σ‖_t`. -/
theorem posTraceNorm_channelLoop01_add_loop11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ : F₁ →L[ℂ] F₁) :
    posTraceNorm (channelLoop01 H₁ F₁ T R σ) + posTraceNorm (channelLoop11 H₁ F₁ T R σ) =
      posTraceNorm σ := by
  simpa [posTraceNorm_def] using
    congrArg Complex.re (traceCLM_channelLoop01_add_loop11 H₁ F₁ T R σ)

/-- Trace contraction bound `‖T̃₁₁‖_t ≤ 1`. -/
theorem opTraceNorm_channelLoop11_le (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    opTraceNorm (channelLoop11 H₁ F₁ T R).toLinearMap ≤ 1 := by
  refine opTraceNorm_le_of_forall zero_le_one fun σ hσ _ => ?_
  have h01 := posTraceNorm_nonneg (map_nonneg (channelLoop01 H₁ F₁ T R) hσ)
  rw [cp_toLinearMap_apply]; linarith [posTraceNorm_channelLoop01_add_loop11 H₁ F₁ T R σ]

/-- Iterated trace contraction bound `‖T̃₁₁^n‖_t ≤ 1`. -/
theorem opTraceNorm_channelLoop11_pow_le (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    opTraceNorm ((channelLoop11 H₁ F₁ T R).toLinearMap ^ n) ≤ 1 := by
  have hL : IsPositivePreserving (channelLoop11 H₁ F₁ T R).toLinearMap :=
    isPositivePreserving_of_cp _
  exact (opTraceNorm_pow_le hL n).trans
    ((pow_le_pow_left₀ (opTraceNorm_nonneg hL) (opTraceNorm_channelLoop11_le _ _ _ _) n).trans
      (one_pow n).le)

private lemma channelIter1_eq_powCP (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelIter1 H₁ F₁ T R n ρ₀ =
      powCP (channelLoop11 H₁ F₁ T R) n (channelBlock10 H₁ F₁ T ρ₀) := by
  induction n with
  | zero => rw [channelIter1_zero, powCP_zero, CompletelyPositiveMap.id_apply]
  | succ n ih => rw [channelIter1_succ, CompletelyPositiveMap.comp_apply, ih, powCP_succ]; rfl

private lemma summable_pow_div_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ}
    (hk : 1 ≤ k) : Summable fun n : ℕ => r ^ (n / k) := by
  refine summable_of_sum_range_le (fun _ => pow_nonneg hr0 _)
    (c := (k : ℝ) * (1 - r)⁻¹) fun N => ?_
  let f : ℕ → ℕ × ℕ := fun n => (n / k, n % k)
  have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, f a = f b → a = b := fun a _ b _ h => by
    have h1 : a / k = b / k := congrArg Prod.fst h
    have h2 : a % k = b % k := congrArg Prod.snd h
    rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]
  have hmem : ∀ n ∈ Finset.range N, f n ∈ Finset.range N ×ˢ Finset.range k := fun n hn =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_le_self n k).trans_lt
      (Finset.mem_range.mp hn)), Finset.mem_range.mpr (Nat.mod_lt n hk)⟩
  have hmap := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => r ^ p.1)
    (Finset.image_subset_iff.mpr hmem) (fun p _ _ => pow_nonneg hr0 p.1)
  rw [Finset.sum_image (fun a ha b hb => hinj a ha b hb), Finset.sum_product] at hmap
  have hsum : ∑ m ∈ Finset.range N, ∑ _j ∈ Finset.range k, r ^ m =
      (k : ℝ) * ∑ m ∈ Finset.range N, r ^ m := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
    simpa [tsum_geometric_of_lt_one hr0 hr1] using
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N)
        (fun _ _ => pow_nonneg hr0 _)
  exact (hmap.trans_eq hsum).trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg k))

/-- Theorem 6 (`th:7`, lines 2416-2428): if a subspace `W_hat ≤ F₁ →L[ℂ] F₁` contains
`range (T₁₀)`, is `T̃₁₁`-invariant, and `‖(T̃₁₁)^k‖_{t, W_hat} < 1` for some `k ≥ 1`, then
`ChannelConverges H₁ F₁ T R`. -/
theorem channelConverges_of_subspace_contraction {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (W_hat : Submodule ℂ (F₁ →L[ℂ] F₁))
    (hW0 : LinearMap.range (channelBlock10 H₁ F₁ T).toLinearMap ≤ W_hat)
    (hW1 : W_hat.map (channelLoop11 H₁ F₁ T R).toLinearMap ≤ W_hat)
    (hk : ∃ k : ℕ, 1 ≤ k ∧
      opTraceNormOn W_hat ((channelLoop11 H₁ F₁ T R).toLinearMap ^ k) < 1) :
    ChannelConverges H₁ F₁ T R := by
  rcases hk with ⟨k, hk1, hk_lt⟩
  let L : (F₁ →L[ℂ] F₁) →ₗ[ℂ] (F₁ →L[ℂ] F₁) := (channelLoop11 H₁ F₁ T R).toLinearMap
  have hL : IsPositivePreserving L := isPositivePreserving_of_cp _
  have hW_pow : ∀ m : ℕ, W_hat.map (L ^ m) ≤ W_hat := fun m => by
    induction m with
    | zero => rw [pow_zero L, Module.End.one_eq_id, Submodule.map_id]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact (Submodule.map_mono ih).trans hW1
  set c : ℝ := opTraceNormOn W_hat (L ^ k)
  have hc0 : 0 ≤ c := opTraceNormOn_nonneg W_hat (hL.pow k)
  have hiter_block : ∀ (q : ℕ) {σ : F₁ →L[ℂ] F₁}, σ ∈ W_hat → 0 ≤ σ →
      ((L ^ k) ^ q) σ ∈ W_hat ∧ 0 ≤ ((L ^ k) ^ q) σ ∧
        posTraceNorm (((L ^ k) ^ q) σ) ≤ c ^ q * posTraceNorm σ := by
    intro q σ hσW hσ; induction q with
    | zero => simp [hσW, hσ]
    | succ q ih =>
      rcases ih with ⟨hqW, hq0, hq_le⟩
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      refine ⟨hW_pow k ⟨_, hqW, rfl⟩, isPositivePreserving_iff.mp (hL.pow k) hq0, ?_⟩
      calc posTraceNorm ((L ^ k) (((L ^ k) ^ q) σ))
          ≤ c * posTraceNorm (((L ^ k) ^ q) σ) := opTraceNormOn_apply_le (hL.pow k) hqW hq0
        _ ≤ c * (c ^ q * posTraceNorm σ) := mul_le_mul_of_nonneg_left hq_le hc0
        _ = c ^ (q + 1) * posTraceNorm σ := by rw [pow_succ', mul_assoc]
  rw [channelConverges_iff]; intro ρ₀ hρ₀
  let σ₀ : F₁ →L[ℂ] F₁ := channelBlock10 H₁ F₁ T ρ₀
  refine Summable.of_nonneg_of_le
    (fun n => posTraceNorm_nonneg (channelIter1_nonneg _ _ _ _ n hρ₀))
    (fun n => ?_) ((summable_pow_div_of_lt_one hc0 hk_lt hk1).mul_right (posTraceNorm σ₀))
  have hiter_eq : channelIter1 H₁ F₁ T R n ρ₀ = (L ^ (n % k)) (((L ^ k) ^ (n / k)) σ₀) := by
    rw [channelIter1_eq_powCP, powCP_apply]; change (L ^ n) σ₀ = _
    conv_lhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, mul_apply_eq_comp]
  rcases hiter_block (n / k) (hW0 ⟨ρ₀, rfl⟩) (map_nonneg (channelBlock10 H₁ F₁ T) hρ₀) with
    ⟨_, hq0, hq_le⟩
  rw [hiter_eq]
  calc posTraceNorm ((L ^ (n % k)) (((L ^ k) ^ (n / k)) σ₀))
      ≤ opTraceNorm (L ^ (n % k)) * posTraceNorm (((L ^ k) ^ (n / k)) σ₀) :=
        opTraceNorm_apply_le (hL.pow (n % k)) hq0
    _ ≤ 1 * (c ^ (n / k) * posTraceNorm σ₀) := mul_le_mul
        (opTraceNorm_channelLoop11_pow_le H₁ F₁ T R (n % k)) hq_le (posTraceNorm_nonneg hq0)
        zero_le_one
    _ = c ^ (n / k) * posTraceNorm σ₀ := one_mul _

end SubspaceTraceNormAndTheoremSeven

private lemma exists_unit_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] : ∃ σ : E →L[ℂ] E, 0 ≤ σ ∧ posTraceNorm σ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact ⟨InnerProductSpace.rankOne ℂ x x,
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self x),
    by simp [posTraceNorm_rankOne_self, hx]⟩

section RandomUnitaryHelper

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

/-- Finite convex combination of unitary conjugation channels `∑ i, w i • superop (U i)`. -/
noncomputable def randomUnitaryChannel {ι : Type*} [Fintype ι] (U : ι → (E ≃ₗᵢ[ℂ] G))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) : QuantumChannel E G where
  toCP := sumCP Finset.univ fun i => smulRealCP (hw i) (superop (U i : E →L[ℂ] G))
  trace_preserving' := isTracePreserving_iff.mpr fun ρ => by
    rw [sumCP_toLinearMap, LinearMap.sum_apply, map_sum]
    have hterm (i : ι) :
        TauCeti.traceCLM ℂ G ((smulRealCP (hw i) (superop (U i : E →L[ℂ] G))).toLinearMap ρ) =
          (w i : ℂ) * TauCeti.traceCLM ℂ E ρ := by
      rw [smulRealCP_toLinearMap, LinearMap.smul_apply, map_smul, smul_eq_mul,
        cp_toLinearMap_apply]
      exact congrArg _ (isTracePreserving_iff.mp
        (superop_isTracePreserving_of_isometry (U i).toLinearIsometry) ρ)
    simp_rw [hterm, ← Finset.sum_mul]
    rw [show (∑ i : ι, (w i : ℂ)) = 1 by exact_mod_cast hsum, one_mul]

/-- Underlying CP map of `randomUnitaryChannel`. -/
theorem randomUnitaryChannel_toCP {ι : Type*} [Fintype ι] (U : ι → (E ≃ₗᵢ[ℂ] G))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (randomUnitaryChannel U w hw hsum).toCP =
      sumCP Finset.univ fun i => smulRealCP (hw i) (superop (U i : E →L[ℂ] G)) := by rfl

/-- Evaluation formula for `randomUnitaryChannel`. -/
@[simp] theorem randomUnitaryChannel_apply {ι : Type*} [Fintype ι] (U : ι → (E ≃ₗᵢ[ℂ] G))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (ρ : E →L[ℂ] E) :
    randomUnitaryChannel U w hw hsum ρ = ∑ i : ι, (w i : ℂ) • superop (U i : E →L[ℂ] G) ρ := by
  rw [← QuantumChannel.toCP_apply, randomUnitaryChannel_toCP, sumCP_apply]
  simp only [smulRealCP_apply]

end RandomUnitaryHelper

section ExampleTwoSetup

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {I00 I01 I10 I11 I' : Type*} [Fintype I00] [Fintype I01] [Fintype I10] [Fintype I11]
  [Fintype I']

/-- Block `(0, 0)` CP map `T₀₀ := ∑ m, p₀₀(m) superop(F₀ ∘ U₀₀(m) ∘ H₀)` of Example 2. -/
noncomputable def ex2Block00 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (p00 : I00 → ℝ) (hp00 : ∀ m, 0 ≤ p00 m) :
    (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  sumCP Finset.univ fun m => smulRealCP (hp00 m)
    (superop (F₁ᗮ.subtypeL ∘L (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) ∘L H₁ᗮ.orthogonalProjectionOnto))

/-- Block `(0, 1)` CP map `T₀₁ := ∑ m, p₀₁(m) superop(F₀ ∘ U₀₁(m) ∘ H₁)` of Example 2. -/
noncomputable def ex2Block01 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (p01 : I01 → ℝ) (hp01 : ∀ m, 0 ≤ p01 m) :
    (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  sumCP Finset.univ fun m => smulRealCP (hp01 m)
    (superop (F₁ᗮ.subtypeL ∘L (U01 m : H₁ →L[ℂ] ↥F₁ᗮ) ∘L H₁.orthogonalProjectionOnto))

/-- Block `(1, 0)` CP map `T₁₀ := ∑ m, p₁₀(m) superop(F₁ ∘ U₁₀(m) ∘ H₀)` of Example 2. -/
noncomputable def ex2Block10 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (p10 : I10 → ℝ) (hp10 : ∀ m, 0 ≤ p10 m) :
    (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  sumCP Finset.univ fun m => smulRealCP (hp10 m)
    (superop (F₁.subtypeL ∘L (U10 m : ↥H₁ᗮ →L[ℂ] F₁) ∘L H₁ᗮ.orthogonalProjectionOnto))

/-- Block `(1, 1)` CP map `T₁₁ := ∑ m, p₁₁(m) superop(F₁ ∘ U₁₁(m) ∘ H₁)` of Example 2. -/
noncomputable def ex2Block11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁)) (p11 : I11 → ℝ) (hp11 : ∀ m, 0 ≤ p11 m) :
    (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  sumCP Finset.univ fun m => smulRealCP (hp11 m)
    (superop (F₁.subtypeL ∘L (U11 m : H₁ →L[ℂ] F₁) ∘L H₁.orthogonalProjectionOnto))

private lemma ex2_superop_lift_apply {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [FiniteDimensional ℂ E₁]
    (K : Submodule ℂ E₀) (L : Submodule ℂ E₁) (V : ↥K →L[ℂ] ↥L) (ρ : E₀ →L[ℂ] E₀) :
    superop (L.subtypeL ∘L V ∘L K.orthogonalProjectionOnto) ρ =
      embedSub L (superop V (projSub K ρ)) := by
  rw [superop_comp, superop_comp, CompletelyPositiveMap.comp_apply,
    CompletelyPositiveMap.comp_apply, ← embedSub_toCP, ← projSub_def, QuantumChannel.toCP_apply]

/-- Evaluation formula for `ex2Block00`. -/
@[simp] theorem ex2Block00_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (p00 : I00 → ℝ) (hp00 : ∀ m, 0 ≤ p00 m) (ρ : H →L[ℂ] H) :
    ex2Block00 H₁ F₁ U00 p00 hp00 ρ = embedSub F₁ᗮ
      (∑ m : I00, (p00 m : ℂ) • superop (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) (projSub H₁ᗮ ρ)) := by
  rw [ex2Block00, sumCP_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smulRealCP_apply, map_smul, ex2_superop_lift_apply]

/-- Evaluation formula for `ex2Block01`. -/
@[simp] theorem ex2Block01_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (p01 : I01 → ℝ) (hp01 : ∀ m, 0 ≤ p01 m) (ρ : H →L[ℂ] H) :
    ex2Block01 H₁ F₁ U01 p01 hp01 ρ = embedSub F₁ᗮ
      (∑ m : I01, (p01 m : ℂ) • superop (U01 m : H₁ →L[ℂ] ↥F₁ᗮ) (projSub H₁ ρ)) := by
  rw [ex2Block01, sumCP_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smulRealCP_apply, map_smul, ex2_superop_lift_apply]

/-- Evaluation formula for `ex2Block10`. -/
@[simp] theorem ex2Block10_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (p10 : I10 → ℝ) (hp10 : ∀ m, 0 ≤ p10 m) (ρ : H →L[ℂ] H) :
    ex2Block10 H₁ F₁ U10 p10 hp10 ρ = embedSub F₁
      (∑ m : I10, (p10 m : ℂ) • superop (U10 m : ↥H₁ᗮ →L[ℂ] F₁) (projSub H₁ᗮ ρ)) := by
  rw [ex2Block10, sumCP_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smulRealCP_apply, map_smul, ex2_superop_lift_apply]

/-- Evaluation formula for `ex2Block11`. -/
@[simp] theorem ex2Block11_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁)) (p11 : I11 → ℝ) (hp11 : ∀ m, 0 ≤ p11 m) (ρ : H →L[ℂ] H) :
    ex2Block11 H₁ F₁ U11 p11 hp11 ρ = embedSub F₁
      (∑ m : I11, (p11 m : ℂ) • superop (U11 m : H₁ →L[ℂ] F₁) (projSub H₁ ρ)) := by
  rw [ex2Block11, sumCP_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smulRealCP_apply, map_smul, ex2_superop_lift_apply]

private lemma traceCLM_sum_weighted_superop {E₀ E₁ ι : Type*} [Fintype ι]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [FiniteDimensional ℂ E₁]
    (V : ι → (E₀ ≃ₗᵢ[ℂ] E₁)) (w : ι → ℝ) (ρ : E₀ →L[ℂ] E₀) :
    TauCeti.traceCLM ℂ E₁ (∑ i : ι, (w i : ℂ) • superop (V i : E₀ →L[ℂ] E₁) ρ) =
      ((∑ i : ι, w i : ℝ) : ℂ) * TauCeti.traceCLM ℂ E₀ ρ := by
  rw [map_sum]
  have hterm (i : ι) : TauCeti.traceCLM ℂ E₁ ((w i : ℂ) • superop (V i : E₀ →L[ℂ] E₁) ρ) =
      (w i : ℂ) * TauCeti.traceCLM ℂ E₀ ρ := by
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (isTracePreserving_iff.mp
      (superop_isTracePreserving_of_isometry (V i).toLinearIsometry) ρ)
  simp_rw [hterm, ← Finset.sum_mul, Complex.ofReal_sum]

/-- The block-unitary channel `T = T₀₀ + T₀₁ + T₁₀ + T₁₁` of Example 2 (`ex:2`). -/
noncomputable def ex2ChannelT (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ))
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁))
    (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ) (p11 : I11 → ℝ)
    (hp00 : ∀ m, 0 ≤ p00 m) (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m)
    (hp11 : ∀ m, 0 ≤ p11 m) (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1)
    (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1) : QuantumChannel H F where
  toCP :=
    addCP (addCP (ex2Block00 H₁ F₁ U00 p00 hp00) (ex2Block01 H₁ F₁ U01 p01 hp01))
      (addCP (ex2Block10 H₁ F₁ U10 p10 hp10) (ex2Block11 H₁ F₁ U11 p11 hp11))
  trace_preserving' := isTracePreserving_iff.mpr fun ρ => by
    simp_rw [addCP_toLinearMap, LinearMap.add_apply, cp_toLinearMap_apply, map_add,
      ex2Block00_apply, ex2Block01_apply, ex2Block10_apply, ex2Block11_apply,
      (embedSub _).trace_eq, traceCLM_sum_weighted_superop]
    have hc0 : ((∑ m, p00 m : ℝ) : ℂ) + ((∑ m, p10 m : ℝ) : ℂ) = 1 := by exact_mod_cast hsum0
    have hc1 : ((∑ m, p01 m : ℝ) : ℂ) + ((∑ m, p11 m : ℝ) : ℂ) = 1 := by exact_mod_cast hsum1
    calc _ = (((∑ m, p00 m : ℝ) : ℂ) + ((∑ m, p10 m : ℝ) : ℂ)) *
            TauCeti.traceCLM ℂ ↥H₁ᗮ (projSub H₁ᗮ ρ) +
          (((∑ m, p01 m : ℝ) : ℂ) + ((∑ m, p11 m : ℝ) : ℂ)) *
            TauCeti.traceCLM ℂ H₁ (projSub H₁ ρ) := by ring
      _ = TauCeti.traceCLM ℂ H ρ := by
        rw [hc0, hc1, one_mul, one_mul, traceCLM_projSub_add_orthogonal]

/-- Block decomposition evaluation of `ex2ChannelT`. -/
@[simp] theorem ex2ChannelT_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ))
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁))
    (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ) (p11 : I11 → ℝ)
    (hp00 : ∀ m, 0 ≤ p00 m) (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m)
    (hp11 : ∀ m, 0 ≤ p11 m) (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1)
    (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1) (ρ : H →L[ℂ] H) :
    ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1 ρ =
      ex2Block00 H₁ F₁ U00 p00 hp00 ρ + ex2Block01 H₁ F₁ U01 p01 hp01 ρ +
        ex2Block10 H₁ F₁ U10 p10 hp10 ρ + ex2Block11 H₁ F₁ U11 p11 hp11 ρ := by
  rw [← QuantumChannel.toCP_apply, ex2ChannelT, addCP_apply, addCP_apply, addCP_apply]; abel

/-- The random-unitary feedback channel `R = ∑ n, q(n) superop(Ω(n))` of Example 2 (`ex:2`). -/
noncomputable def ex2ChannelR (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) (q : I' → ℝ) (hq : ∀ n, 0 ≤ q n) (hsumq : ∑ n, q n = 1) :
    QuantumChannel F₁ H₁ :=
  randomUnitaryChannel Ω q hq hsumq

omit [CompleteSpace H] [CompleteSpace F] in
/-- Evaluation formula for `ex2ChannelR`. -/
@[simp] theorem ex2ChannelR_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) (q : I' → ℝ) (hq : ∀ n, 0 ≤ q n) (hsumq : ∑ n, q n = 1)
    (σ : F₁ →L[ℂ] F₁) :
    ex2ChannelR H₁ F₁ Ω q hq hsumq σ = ∑ n : I', (q n : ℂ) • superop (Ω n : F₁ →L[ℂ] H₁) σ :=
  randomUnitaryChannel_apply Ω q hq hsumq σ

section ExampleTwoTheorems

variable (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
  (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ))
  (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁)) (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁))
  (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ) (p11 : I11 → ℝ) (q : I' → ℝ)
  (hp00 : ∀ m, 0 ≤ p00 m) (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m)
  (hp11 : ∀ m, 0 ≤ p11 m) (hq : ∀ n, 0 ≤ q n)
  (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1) (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1)
  (hsumq : ∑ n, q n = 1)

/-- In Example 2, `T' = T` (`decohereChannel H₁ F₁ (ex2ChannelT ...) = ex2ChannelT ...`). -/
theorem decohereChannel_ex2ChannelT :
    decohereChannel H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1) =
    ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1 := by
  ext ρ
  rw [decohereChannel_apply, ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply,
    ex2Block10_apply, ex2Block11_apply, projSub_orthogonal_blockDecohereCP,
    projSub_blockDecohereCP, map_add, map_add, map_add, blockDecohereCP_embedSub_orthogonal,
    blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub, blockDecohereCP_embedSub,
    ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply, ex2Block10_apply, ex2Block11_apply]

/-- Explicit formula for `channelBlock00` on `ex2ChannelT`. -/
theorem channelBlock00_ex2ChannelT (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock00 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1) ρ₀ =
      ∑ m : I00, (p00 m : ℂ) • superop (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) ρ₀ := by
  rw [channelBlock00_apply, ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply,
    ex2Block10_apply, ex2Block11_apply]
  simp only [map_add, projSub_embedSub, projSub_embedSub_orthogonal, projSub_orthogonal_embedSub,
    map_zero, smul_zero, Finset.sum_const_zero, add_zero]

/-- Explicit formula for `channelBlock10` on `ex2ChannelT`. -/
theorem channelBlock10_ex2ChannelT (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock10 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1) ρ₀ =
      ∑ m : I10, (p10 m : ℂ) • superop (U10 m : ↥H₁ᗮ →L[ℂ] F₁) ρ₀ := by
  rw [channelBlock10_apply, ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply,
    ex2Block10_apply, ex2Block11_apply]
  simp only [map_add, projSub_embedSub, projSub_embedSub_orthogonal,
    map_zero, smul_zero, Finset.sum_const_zero, zero_add, add_zero]

/-- Explicit formula for `channelLoop01` on `ex2ChannelT` and `ex2ChannelR`. -/
theorem channelLoop01_ex2ChannelT (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop01 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) σ₁ =
      ∑ m : I01, (p01 m : ℂ) • superop (U01 m : H₁ →L[ℂ] ↥F₁ᗮ)
        (ex2ChannelR H₁ F₁ Ω q hq hsumq σ₁) := by
  rw [channelLoop01_apply, ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply,
    ex2Block10_apply, ex2Block11_apply]
  simp only [map_add, projSub_embedSub, projSub_orthogonal_embedSub,
    map_zero, smul_zero, Finset.sum_const_zero, zero_add, add_zero]

/-- Explicit formula for `channelLoop11` on `ex2ChannelT` and `ex2ChannelR`. -/
theorem channelLoop11_ex2ChannelT (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop11 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) σ₁ =
      ∑ m : I11, (p11 m : ℂ) • superop (U11 m : H₁ →L[ℂ] F₁)
        (ex2ChannelR H₁ F₁ Ω q hq hsumq σ₁) := by
  rw [channelLoop11_apply, ex2ChannelT_apply, ex2Block00_apply, ex2Block01_apply,
    ex2Block10_apply, ex2Block11_apply]
  simp only [map_add, projSub_embedSub, projSub_embedSub_orthogonal, projSub_orthogonal_embedSub,
    map_zero, smul_zero, Finset.sum_const_zero, zero_add]

private lemma superop_trans_coe {E₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (A : E₀ ≃ₗᵢ[ℂ] E₁) (B : E₁ ≃ₗᵢ[ℂ] E₂) (ρ : E₀ →L[ℂ] E₀) :
    superop (B : E₁ →L[ℂ] E₂) (superop (A : E₀ →L[ℂ] E₁) ρ) =
      superop ((A.trans B : E₀ ≃ₗᵢ[ℂ] E₂) : E₀ →L[ℂ] E₂) ρ := by
  have hcomp : ((A.trans B : E₀ ≃ₗᵢ[ℂ] E₂) : E₀ →L[ℂ] E₂) =
      (B : E₁ →L[ℂ] E₂) ∘L (A : E₀ →L[ℂ] E₁) := by ext x; rfl
  rw [hcomp, superop_comp, CompletelyPositiveMap.comp_apply]

/-- Double-sum expansion of `channelLoop01` in Example 2. -/
theorem channelLoop01_ex2ChannelT_eq_doubleSum (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop01 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) σ₁ =
      ∑ m : I01, ∑ n : I', ((p01 m * q n : ℝ) : ℂ) •
        superop (((Ω n).trans (U01 m) : F₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ) : F₁ →L[ℂ] ↥F₁ᗮ) σ₁ := by
  rw [channelLoop01_ex2ChannelT, ex2ChannelR_apply]
  simp_rw [map_sum, Finset.smul_sum, map_smul, smul_smul, superop_trans_coe, ← Complex.ofReal_mul]

/-- Double-sum expansion of `channelLoop11` in Example 2. -/
theorem channelLoop11_ex2ChannelT_eq_doubleSum (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop11 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) σ₁ =
      ∑ m : I11, ∑ n : I', ((p11 m * q n : ℝ) : ℂ) •
        superop (((Ω n).trans (U11 m) : F₁ ≃ₗᵢ[ℂ] F₁) : F₁ →L[ℂ] F₁) σ₁ := by
  rw [channelLoop11_ex2ChannelT, ex2ChannelR_apply]
  simp_rw [map_sum, Finset.smul_sum, map_smul, smul_smul, superop_trans_coe, ← Complex.ofReal_mul]

/-- Equivalence between `ChannelSystem` `(4.19)` (`eq:2.12c`) and equations `(4.33)` (`eq:3.30`) in
Example 2 (`ex:2`). -/
theorem ex2_channelSystem_iff
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) :
    ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁ ↔
      ex2ChannelR H₁ F₁ Ω q hq hsumq σ₁ = ρ₁ ∧
      σ₀ = (∑ m : I00, (p00 m : ℂ) • superop (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) ρ₀) +
        (∑ m : I01, (p01 m : ℂ) • superop (U01 m : H₁ →L[ℂ] ↥F₁ᗮ)
          (∑ n : I', (q n : ℂ) • superop (Ω n : F₁ →L[ℂ] H₁) σ₁)) ∧
      σ₁ = (∑ m : I10, (p10 m : ℂ) • superop (U10 m : ↥H₁ᗮ →L[ℂ] F₁) ρ₀) +
        (∑ m : I11, (p11 m : ℂ) • superop (U11 m : H₁ →L[ℂ] F₁)
          (∑ n : I', (q n : ℂ) • superop (Ω n : F₁ →L[ℂ] H₁) σ₁)) := by
  rw [channelSystem_iff_block, channelBlock00_ex2ChannelT, channelLoop01_ex2ChannelT,
    channelBlock10_ex2ChannelT, LinearMap.sub_apply, LinearMap.id_apply, cp_toLinearMap_apply,
    channelLoop11_ex2ChannelT, ex2ChannelR_apply, sub_eq_iff_eq_add]

/-- Traced equations `(4.34)` (lines 2490-2499) for any solution to `(4.33)` in Example 2. -/
theorem ex2_trace_equations
    {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} {ρ₁ : H₁ →L[ℂ] H₁} {σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ} {σ₁ : F₁ →L[ℂ] F₁}
    (hsys : ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁) :
    TauCeti.traceCLM ℂ ↥F₁ᗮ σ₀ =
        ((∑ m, p00 m : ℝ) : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ +
          ((∑ m, p01 m : ℝ) : ℂ) * TauCeti.traceCLM ℂ F₁ σ₁ ∧
      TauCeti.traceCLM ℂ F₁ σ₁ =
        ((∑ m, p10 m : ℝ) : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ +
          ((∑ m, p11 m : ℝ) : ℂ) * TauCeti.traceCLM ℂ F₁ σ₁ := by
  rcases (ex2_channelSystem_iff ..).mp hsys with ⟨_, h0, h1⟩
  have htrR : TauCeti.traceCLM ℂ H₁ (∑ n : I', (q n : ℂ) • superop (Ω n : F₁ →L[ℂ] H₁) σ₁) =
      TauCeti.traceCLM ℂ F₁ σ₁ := by
    rw [← ex2ChannelR_apply H₁ F₁ Ω q hq hsumq σ₁, (ex2ChannelR H₁ F₁ Ω q hq hsumq).trace_eq]
  exact ⟨by have := congrArg (TauCeti.traceCLM ℂ ↥F₁ᗮ) h0; rwa [map_add,
      traceCLM_sum_weighted_superop, traceCLM_sum_weighted_superop, htrR] at this,
    by have := congrArg (TauCeti.traceCLM ℂ F₁) h1; rwa [map_add,
      traceCLM_sum_weighted_superop, traceCLM_sum_weighted_superop, htrR] at this⟩

section CaseOne

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
/-- Case (i) of Example 2: `p̄₁₁ = 1` forces `p̄₀₁ = 0` and `p₀₁(m) = 0` for all `m`. -/
theorem ex2_case1_p01_eq_zero {p01 : I01 → ℝ} {p11 : I11 → ℝ} (hp01 : ∀ m, 0 ≤ p01 m)
    (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1) (hp11_one : ∑ m, p11 m = 1) :
    ∑ m, p01 m = 0 ∧ ∀ m, p01 m = 0 := by
  have hp01_sum : ∑ m, p01 m = 0 := by linarith
  refine ⟨hp01_sum, fun m => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp01 i).mp hp01_sum m (Finset.mem_univ m)

/-- Case (i) of Example 2: traced consistency forces `p̄₁₀ · Tr(ρ₀) = 0`. -/
theorem ex2_case1_trace_consistency (hp11_one : ∑ m, p11 m = 1)
    {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} {ρ₁ : H₁ →L[ℂ] H₁} {σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ} {σ₁ : F₁ →L[ℂ] F₁}
    (hsys : ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁) :
    ((∑ m, p10 m : ℝ) : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ = 0 := by
  have htr1 := (ex2_trace_equations H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
    hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq hsys).2
  rw [hp11_one, Complex.ofReal_one, one_mul] at htr1; linear_combination -htr1

/-- Case (i) of Example 2: if `p̄₁₁ = 1`, `p̄₁₀ ≠ 0`, and `Tr(ρ₀) ≠ 0`, `(4.33)` has no
solution. -/
theorem ex2_case1_no_solution_of_trace_ne_zero (hp11_one : ∑ m, p11 m = 1)
    (hp10_ne : ∑ m, p10 m ≠ 0) {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} (hρ₀ : TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ ≠ 0) :
    ¬ ∃ ρ₁ σ₀ σ₁, ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁ := by
  rintro ⟨ρ₁, σ₀, σ₁, hsys⟩
  rcases mul_eq_zero.mp (ex2_case1_trace_consistency H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
    hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq hp11_one hsys) with hp | htr
  exacts [hp10_ne (Complex.ofReal_eq_zero.mp hp), hρ₀ htr]

/-- Case (i) of Example 2: existence of `ρ₀ ≥ 0` with no solution when `p̄₁₁ = 1`, `p̄₁₀ ≠ 0`. -/
theorem ex2_case1_exists_no_solution [Nontrivial ↥H₁ᗮ] (hp11_one : ∑ m, p11 m = 1)
    (hp10_ne : ∑ m, p10 m ≠ 0) :
    ∃ ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ, 0 ≤ ρ₀ ∧ ¬ ∃ ρ₁ σ₀ σ₁, ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : ↥H₁ᗮ)
  refine ⟨InnerProductSpace.rankOne ℂ v v,
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v),
    ex2_case1_no_solution_of_trace_ne_zero H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
      hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq hp11_one hp10_ne ?_⟩
  rw [traceCLM_rankOne, inner_self_ne_zero]; exact hv

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
/-- Case (i) of Example 2: `p̄₁₁ = 1` and `p̄₁₀ = 0` force `p̄₀₁ = 0`, `p̄₀₀ = 1`, and
`p₀₁(m) = p₁₀(m) = 0` for all `m`. -/
theorem ex2_case1_weights_eq_zero {p00 : I00 → ℝ} {p01 : I01 → ℝ} {p10 : I10 → ℝ}
    {p11 : I11 → ℝ} (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m)
    (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1) (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1)
    (hp11_one : ∑ m, p11 m = 1) (hp10_zero : ∑ m, p10 m = 0) :
    ∑ m, p01 m = 0 ∧ ∑ m, p00 m = 1 ∧ (∀ m, p01 m = 0) ∧ (∀ m, p10 m = 0) :=
  let hp01_eq := ex2_case1_p01_eq_zero hp01 hsum1 hp11_one
  ⟨hp01_eq.1, by linarith, hp01_eq.2, fun m =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp10 i).mp hp10_zero m (Finset.mem_univ m)⟩

/-- Case (i) of Example 2: `p̄₁₀ = 0` implies decoupling `T₁₀ = 0`. -/
theorem ex2_case1_channelBlock10_eq_zero (hp10_zero : ∑ m, p10 m = 0) :
    channelBlock10 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1) =
      0 := by
  ext ρ₀; rw [channelBlock10_ex2ChannelT]
  simp [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp10 i).mp hp10_zero _ (Finset.mem_univ _)]

/-- Case (i) of Example 2: when `p̄₁₀ = 0`, the reduction series converges in one step. -/
theorem ex2_case1_channelConverges (hp10_zero : ∑ m, p10 m = 0) :
    ChannelConverges H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) := by
  have hb10 := ex2_case1_channelBlock10_eq_zero H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11
    hp00 hp01 hp10 hp11 hsum0 hsum1 hp10_zero
  refine channelConverges_of_subspace_contraction (⊥ : Submodule ℂ (F₁ →L[ℂ] F₁))
    ?_ (by simp) ⟨1, le_rfl, by rw [pow_one, opTraceNormOn_bot]; norm_num⟩
  rintro _ ⟨ρ₀, rfl⟩
  change channelBlock10 H₁ F₁ _ ρ₀ ∈ (⊥ : Submodule ℂ (F₁ →L[ℂ] F₁))
  rw [hb10, CompletelyPositiveMap.zero_apply, Submodule.mem_bot]

/-- Case (i) of Example 2: when `p̄₁₀ = 0`, `R · T` equals `T₀₀`. -/
theorem ex2_case1_channelReduction_eq (hp10_zero : ∑ m, p10 m = 0)
    (hconv : ChannelConverges H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq)) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) hconv ρ₀ =
      channelBlock00 H₁ F₁
        (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
        ρ₀ := by
  have hb10 := ex2_case1_channelBlock10_eq_zero H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11
    hp00 hp01 hp10 hp11 hsum0 hsum1 hp10_zero
  rw [channelReduction_apply_eq_tsum]
  simp [channelIter1_eq_powCP, hb10, CompletelyPositiveMap.zero_apply]

end CaseOne

section CaseTwo

/-- Case (ii) of Example 2: when `p̄₁₁ < 1`, `0 < p̄₀₁`, `Tr(σ₁) = (p̄₁₀ / p̄₀₁) Tr(ρ₀)`, and
`Tr(σ₀) = Tr(ρ₀)`. -/
theorem ex2_case2_trace_eq (hp11_lt : ∑ m, p11 m < 1)
    {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} {ρ₁ : H₁ →L[ℂ] H₁} {σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ} {σ₁ : F₁ →L[ℂ] F₁}
    (hsys : ChannelSystem
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) ρ₀ ρ₁ σ₀ σ₁) :
    0 < ∑ m, p01 m ∧
      TauCeti.traceCLM ℂ F₁ σ₁ =
        (((∑ m, p10 m) / (∑ m, p01 m) : ℝ) : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ ∧
      TauCeti.traceCLM ℂ ↥F₁ᗮ σ₀ = TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ := by
  rcases ex2_trace_equations H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
    hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq hsys with ⟨htr0, htr1⟩
  have hp01_pos : 0 < ∑ m, p01 m := by linarith
  have hp01_ne : ((∑ m, p01 m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp01_pos.ne'
  have h1_sub : (1 : ℂ) - ((∑ m, p11 m : ℝ) : ℂ) = ((∑ m, p01 m : ℝ) : ℂ) := by
    exact_mod_cast (by linarith : 1 - ∑ m, p11 m = ∑ m, p01 m)
  have hσ1 : TauCeti.traceCLM ℂ F₁ σ₁ =
      (((∑ m, p10 m) / (∑ m, p01 m) : ℝ) : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hp01_ne,
      mul_comm _ ((∑ m, p01 m : ℝ) : ℂ), ← h1_sub]; linear_combination htr1
  have hsum0_c : ((∑ m, p00 m : ℝ) : ℂ) + ((∑ m, p10 m : ℝ) : ℂ) = 1 := by exact_mod_cast hsum0
  refine ⟨hp01_pos, hσ1, ?_⟩
  rw [htr0, hσ1, ← mul_assoc, Complex.ofReal_div, mul_div_cancel₀ _ hp01_ne, ← add_mul,
    hsum0_c, one_mul]

/-- Scaling of positive trace norm under `T̃₁₁` in Example 2: `‖T̃₁₁ σ‖_t = p̄₁₁ ‖σ‖_t`. -/
theorem ex2_posTraceNorm_channelLoop11 (σ : F₁ →L[ℂ] F₁) :
    posTraceNorm (channelLoop11 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) σ) = (∑ m, p11 m) * posTraceNorm σ := by
  rw [posTraceNorm_def, channelLoop11_ex2ChannelT, traceCLM_sum_weighted_superop,
    (ex2ChannelR H₁ F₁ Ω q hq hsumq).trace_eq, Complex.re_ofReal_mul, posTraceNorm_def]

/-- Upper bound `‖T̃₁₁‖_t ≤ p̄₁₁` in Example 2. -/
theorem ex2_opTraceNorm_channelLoop11_le :
    opTraceNorm (channelLoop11 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq)).toLinearMap ≤ ∑ m, p11 m := by
  refine opTraceNorm_le_of_forall (Finset.sum_nonneg fun m _ => hp11 m) fun σ _ htr => ?_
  rw [cp_toLinearMap_apply, ex2_posTraceNorm_channelLoop11, htr, mul_one]

/-- Exact formula `‖T̃₁₁‖_t = p̄₁₁` when `F₁` is nontrivial in Example 2. -/
theorem ex2_opTraceNorm_channelLoop11_eq [Nontrivial F₁] :
    opTraceNorm (channelLoop11 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq)).toLinearMap = ∑ m, p11 m := by
  apply le_antisymm (ex2_opTraceNorm_channelLoop11_le H₁ F₁ U00 U01 U10 U11 Ω
    p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq)
  obtain ⟨σ, hσ, htr⟩ := exists_unit_rankOne (E := F₁)
  rw [← mul_one (∑ m, p11 m), ← htr, ← ex2_posTraceNorm_channelLoop11 H₁ F₁ U00 U01 U10 U11 Ω
    p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq σ, opTraceNorm_def]
  exact le_csSup (bddAbove_opTraceNorm (isPositivePreserving_of_cp _)) ⟨σ, hσ, htr, rfl⟩

/-- Case (ii) of Example 2 (`ex:2`): `p̄₁₁ < 1` implies `ChannelConverges` via Theorem 6. -/
theorem ex2_case2_channelConverges (hp11_lt : ∑ m, p11 m < 1) :
    ChannelConverges H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) := by
  refine channelConverges_of_subspace_contraction (⊤ : Submodule ℂ (F₁ →L[ℂ] F₁))
    le_top le_top ⟨1, le_rfl, ?_⟩
  rw [pow_one, opTraceNormOn_top]
  exact (ex2_opTraceNorm_channelLoop11_le H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
    hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq).trans_lt hp11_lt

end CaseTwo
end ExampleTwoTheorems
end ExampleTwoSetup

section ExampleTwoRandomUnitarySeries

private def finSnocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by ext <;> simp
  right_inv f := by ext i; induction i using Fin.lastCases <;> simp

section

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {I00 I01 I10 I11 I' : Type*}

/-- Weight of a depth-`n` branch in `T̃₁₁^n ∘ T₁₀` for Example 2. -/
def ex2Iter1Weight (p10 : I10 → ℝ) (p11 : I11 → ℝ) (q : I' → ℝ)
    (n : ℕ) (α : I10 × (Fin n → I11 × I')) : ℝ :=
  p10 α.1 * ∏ i : Fin n, p11 (α.2 i).1 * q (α.2 i).2

/-- Nonnegativity of `ex2Iter1Weight`. -/
theorem ex2Iter1Weight_nonneg {p10 : I10 → ℝ} {p11 : I11 → ℝ} {q : I' → ℝ}
    (hp10 : ∀ m, 0 ≤ p10 m) (hp11 : ∀ m, 0 ≤ p11 m) (hq : ∀ n, 0 ≤ q n)
    (n : ℕ) (α : I10 × (Fin n → I11 × I')) : 0 ≤ ex2Iter1Weight p10 p11 q n α :=
  mul_nonneg (hp10 _) (Finset.prod_nonneg fun _ _ => mul_nonneg (hp11 _) (hq _))

/-- Unitary `↥H₁ᗮ ≃ₗᵢ[ℂ] F₁` of a depth-`n` branch in `T̃₁₁^n ∘ T₁₀` for Example 2. -/
noncomputable def ex2Iter1Unitary {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁))
    (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) : (n : ℕ) → I10 × (Fin n → I11 × I') → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)
  | 0 => fun α => U10 α.1
  | n + 1 => fun α =>
    (ex2Iter1Unitary U10 U11 Ω n (α.1, fun i => α.2 i.castSucc)).trans
      ((Ω (α.2 (Fin.last n)).2).trans (U11 (α.2 (Fin.last n)).1))

/-- Base-case evaluation of `ex2Iter1Unitary` at depth `0`. -/
@[simp] theorem ex2Iter1Unitary_zero {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁))
    (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) (α : I10 × (Fin 0 → I11 × I')) :
    ex2Iter1Unitary U10 U11 Ω 0 α = U10 α.1 := by rfl

/-- Step equation for `ex2Iter1Unitary` at depth `n + 1`. -/
@[simp] theorem ex2Iter1Unitary_succ {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁))
    (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) (n : ℕ) (α : I10 × (Fin (n + 1) → I11 × I')) :
    ex2Iter1Unitary U10 U11 Ω (n + 1) α =
      (ex2Iter1Unitary U10 U11 Ω n (α.1, fun i => α.2 i.castSucc)).trans
        ((Ω (α.2 (Fin.last n)).2).trans (U11 (α.2 (Fin.last n)).1)) := by rfl

/-- Weight of a branch in the `(n + 1)`-th summand `ex2LevelChannel (n + 1)`. -/
def ex2LevelTermWeight (p01 : I01 → ℝ) (p10 : I10 → ℝ) (p11 : I11 → ℝ) (q : I' → ℝ)
    (n : ℕ) (p : (I01 × I') × I10 × (Fin n → I11 × I')) : ℝ :=
  p01 p.1.1 * q p.1.2 * ex2Iter1Weight p10 p11 q n p.2

/-- Nonnegativity of `ex2LevelTermWeight`. -/
theorem ex2LevelTermWeight_nonneg {p01 : I01 → ℝ} {p10 : I10 → ℝ} {p11 : I11 → ℝ}
    {q : I' → ℝ} (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m) (hp11 : ∀ m, 0 ≤ p11 m)
    (hq : ∀ n, 0 ≤ q n) (n : ℕ) (p : (I01 × I') × I10 × (Fin n → I11 × I')) :
    0 ≤ ex2LevelTermWeight p01 p10 p11 q n p :=
  mul_nonneg (mul_nonneg (hp01 _) (hq _)) (ex2Iter1Weight_nonneg hp10 hp11 hq n p.2)

/-- Unitary `↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ` of a branch in `ex2LevelChannel (n + 1)`. -/
noncomputable def ex2LevelTermUnitary {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁))
    (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁)) (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁)) (n : ℕ)
    (p : (I01 × I') × I10 × (Fin n → I11 × I')) : ↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ :=
  (ex2Iter1Unitary U10 U11 Ω n p.2).trans ((Ω p.1.2).trans (U01 p.1.1))

section FintypeSums

variable [Fintype I00] [Fintype I01] [Fintype I10] [Fintype I11] [Fintype I']

/-- Total weight of all unitary branches at level `k` in Example 2. -/
noncomputable def ex2LevelWeight (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ)
    (p11 : I11 → ℝ) (q : I' → ℝ) : ℕ → ℝ
  | 0 => ∑ m : I00, p00 m
  | n + 1 => ∑ p : (I01 × I') × I10 × (Fin n → I11 × I'),
      ex2LevelTermWeight p01 p10 p11 q n p

/-- Nonnegativity of `ex2LevelWeight`. -/
theorem ex2LevelWeight_nonneg {p00 : I00 → ℝ} {p01 : I01 → ℝ} {p10 : I10 → ℝ}
    {p11 : I11 → ℝ} {q : I' → ℝ} (hp00 : ∀ m, 0 ≤ p00 m) (hp01 : ∀ m, 0 ≤ p01 m)
    (hp10 : ∀ m, 0 ≤ p10 m) (hp11 : ∀ m, 0 ≤ p11 m) (hq : ∀ n, 0 ≤ q n) :
    ∀ k : ℕ, 0 ≤ ex2LevelWeight p00 p01 p10 p11 q k
  | 0 => Finset.sum_nonneg fun m _ => hp00 m
  | n + 1 => Finset.sum_nonneg fun p _ => ex2LevelTermWeight_nonneg hp01 hp10 hp11 hq n p

private lemma ex2Iter1Weight_sum (p10 : I10 → ℝ) (p11 : I11 → ℝ) (q : I' → ℝ)
    (hsumq : ∑ n, q n = 1) (n : ℕ) :
    ∑ α : I10 × (Fin n → I11 × I'), ex2Iter1Weight p10 p11 q n α =
      (∑ m, p10 m) * (∑ m, p11 m) ^ n := by
  simp only [ex2Iter1Weight, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]; congr 1
  have hrow : ∑ x : I11 × I', p11 x.1 * q x.2 = ∑ m : I11, p11 m := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hsumq, mul_one]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x : I11 × I' => p11 x.1 * q x.2),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrow]

/-- Level-0 total weight `ex2LevelWeight ... 0 = p̄₀₀`. -/
theorem ex2LevelWeight_zero (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ)
    (p11 : I11 → ℝ) (q : I' → ℝ) :
    ex2LevelWeight p00 p01 p10 p11 q 0 = ∑ m, p00 m := by rfl

/-- Level-(n + 1) total weight `ex2LevelWeight ... (n + 1) = p̄₀₁ * p̄₁₀ * p̄₁₁^n`. -/
theorem ex2LevelWeight_succ (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ)
    (p11 : I11 → ℝ) (q : I' → ℝ) (hsumq : ∑ n, q n = 1) (n : ℕ) :
    ex2LevelWeight p00 p01 p10 p11 q (n + 1) =
      (∑ m, p01 m) * (∑ m, p10 m) * (∑ m, p11 m) ^ n := by
  change ∑ p : (I01 × I') × I10 × (Fin n → I11 × I'),
      p01 p.1.1 * q p.1.2 * ex2Iter1Weight p10 p11 q n p.2 = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ex2Iter1Weight_sum p10 p11 q hsumq n, ← Finset.sum_mul,
    ← Finset.mul_sum, hsumq, mul_one]; rw [← mul_assoc]

/-- Summability of the level weights when `p̄₁₁ < 1`. -/
theorem ex2_summable_levelWeight {p00 : I00 → ℝ} {p01 : I01 → ℝ} {p10 : I10 → ℝ}
    {p11 : I11 → ℝ} {q : I' → ℝ} (hp11 : ∀ m, 0 ≤ p11 m) (hsumq : ∑ n, q n = 1)
    (hp11_lt : ∑ m, p11 m < 1) : Summable (ex2LevelWeight p00 p01 p10 p11 q) := by
  rw [← summable_nat_add_iff 1]; simp_rw [ex2LevelWeight_succ p00 p01 p10 p11 q hsumq]
  exact (summable_geometric_of_lt_one (Finset.sum_nonneg fun m _ => hp11 m) hp11_lt).mul_left _

/-- Total normalization `∑' k, ex2LevelWeight ... k = 1` when `p̄₁₁ < 1`. -/
theorem ex2_tsum_levelWeight {p00 : I00 → ℝ} {p01 : I01 → ℝ} {p10 : I10 → ℝ}
    {p11 : I11 → ℝ} {q : I' → ℝ} (hp11 : ∀ m, 0 ≤ p11 m)
    (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1)
    (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1) (hsumq : ∑ n, q n = 1)
    (hp11_lt : ∑ m, p11 m < 1) :
    ∑' k : ℕ, ex2LevelWeight p00 p01 p10 p11 q k = 1 := by
  have hs := ex2_summable_levelWeight (p00 := p00) (p01 := p01) (p10 := p10) (q := q)
    hp11 hsumq hp11_lt
  rw [hs.tsum_eq_zero_add, ex2LevelWeight_zero]
  simp_rw [ex2LevelWeight_succ p00 p01 p10 p11 q hsumq, tsum_mul_left,
    tsum_geometric_of_lt_one (Finset.sum_nonneg fun m _ => hp11 m) hp11_lt]
  have hp01_pos : 0 < ∑ m, p01 m := by linarith
  rw [show 1 - ∑ m, p11 m = ∑ m, p01 m by linarith, mul_comm (∑ m, p01 m), mul_assoc,
    mul_inv_cancel₀ hp01_pos.ne', mul_one, hsum0]

section LevelChannel

variable [CompleteSpace H] [CompleteSpace F]
  (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
  (U00 : I00 → (↥H₁ᗮ ≃ₗᵢ[ℂ] ↥F₁ᗮ)) (U01 : I01 → (H₁ ≃ₗᵢ[ℂ] ↥F₁ᗮ))
  (U10 : I10 → (↥H₁ᗮ ≃ₗᵢ[ℂ] F₁)) (U11 : I11 → (H₁ ≃ₗᵢ[ℂ] F₁)) (Ω : I' → (F₁ ≃ₗᵢ[ℂ] H₁))
  (p00 : I00 → ℝ) (p01 : I01 → ℝ) (p10 : I10 → ℝ) (p11 : I11 → ℝ) (q : I' → ℝ)
  (hp00 : ∀ m, 0 ≤ p00 m) (hp01 : ∀ m, 0 ≤ p01 m) (hp10 : ∀ m, 0 ≤ p10 m)
  (hp11 : ∀ m, 0 ≤ p11 m) (hq : ∀ n, 0 ≤ q n)

/-- Level-`k` CP summand in the infinite random-unitary representation of `R · T`. -/
noncomputable def ex2LevelChannel : ℕ → (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →CP (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ)
  | 0 => sumCP Finset.univ fun m : I00 =>
      smulRealCP (hp00 m) (superop (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ))
  | n + 1 => sumCP Finset.univ fun p : (I01 × I') × I10 × (Fin n → I11 × I') =>
      smulRealCP (ex2LevelTermWeight_nonneg hp01 hp10 hp11 hq n p)
        (superop (ex2LevelTermUnitary U01 U10 U11 Ω n p : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ))

/-- Evaluation of `ex2LevelChannel` at level `0`. -/
@[simp] theorem ex2LevelChannel_zero (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq 0 ρ₀ =
      ∑ m : I00, (p00 m : ℂ) • superop (U00 m : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) ρ₀ := by
  change (sumCP Finset.univ fun m : I00 => smulRealCP (hp00 m) _) ρ₀ = _
  rw [sumCP_apply]; simp only [smulRealCP_apply]

/-- Evaluation of `ex2LevelChannel` at level `n + 1`. -/
@[simp] theorem ex2LevelChannel_succ (n : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq (n + 1) ρ₀ =
      ∑ p : (I01 × I') × I10 × (Fin n → I11 × I'),
        (ex2LevelTermWeight p01 p10 p11 q n p : ℂ) •
          superop (ex2LevelTermUnitary U01 U10 U11 Ω n p : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ) ρ₀ := by
  change (sumCP Finset.univ fun p : (I01 × I') × I10 × (Fin n → I11 × I') =>
    smulRealCP (ex2LevelTermWeight_nonneg hp01 hp10 hp11 hq n p) _) ρ₀ = _
  rw [sumCP_apply]; simp only [smulRealCP_apply]

section ChannelReductionSeries

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

/-- Trace scaling of `ex2LevelChannel k` by `ex2LevelWeight k`. -/
theorem ex2LevelChannel_trace_eq (k : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    TauCeti.traceCLM ℂ ↥F₁ᗮ
        (ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq k ρ₀) =
      (ex2LevelWeight p00 p01 p10 p11 q k : ℂ) * TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ := by
  cases k with
  | zero => rw [ex2LevelChannel_zero, traceCLM_sum_weighted_superop, ex2LevelWeight_zero]
  | succ n => rw [ex2LevelChannel_succ, traceCLM_sum_weighted_superop]; rfl

variable (hsum0 : (∑ m, p00 m) + (∑ m, p10 m) = 1)
  (hsum1 : (∑ m, p01 m) + (∑ m, p11 m) = 1) (hsumq : ∑ n, q n = 1)

private lemma channelIter1_ex2_eq (n : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelIter1 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) n ρ₀ =
      ∑ α : I10 × (Fin n → I11 × I'), (ex2Iter1Weight p10 p11 q n α : ℂ) •
        superop (ex2Iter1Unitary U10 U11 Ω n α : ↥H₁ᗮ →L[ℂ] F₁) ρ₀ := by
  induction n with
  | zero =>
    rw [channelIter1_zero, channelBlock10_ex2ChannelT]
    let e0 : I10 ≃ I10 × (Fin 0 → I11 × I') := (Equiv.prodUnique I10 (Fin 0 → I11 × I')).symm
    rw [← e0.sum_comp]; exact Finset.sum_congr rfl fun m _ => by simp [e0, ex2Iter1Weight]
  | succ n ih =>
    rw [channelIter1_succ, CompletelyPositiveMap.comp_apply,
      channelLoop11_ex2ChannelT_eq_doubleSum, ih]
    let e : (I11 × I') × (I10 × (Fin n → I11 × I')) ≃ I10 × (Fin (n + 1) → I11 × I') :=
      ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)).trans
        ((Equiv.refl I10).prodCongr (finSnocEquiv (I11 × I') n))
    conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n₁ _ => ?_
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
    have he_val : e ((m, n₁), α) = (α.1, Fin.snoc α.2 (m, n₁)) := rfl
    have hw : ex2Iter1Weight p10 p11 q (n + 1) (e ((m, n₁), α)) =
        p11 m * q n₁ * ex2Iter1Weight p10 p11 q n α := by
      rw [he_val]; simp only [ex2Iter1Weight, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]; ring
    have hu : ex2Iter1Unitary U10 U11 Ω (n + 1) (e ((m, n₁), α)) =
        (ex2Iter1Unitary U10 U11 Ω n α).trans ((Ω n₁).trans (U11 m)) := by
      rw [he_val]; simp only [ex2Iter1Unitary_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hw, hu, map_smul, smul_smul, ← Complex.ofReal_mul, superop_trans_coe]

/-- Exact unitary-branch expansion of the `k`-th summand `channelIter0 ... k` in Example 2. -/
theorem channelIter0_ex2_eq_ex2LevelChannel (k : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelIter0 H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) k ρ₀ =
      ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq k ρ₀ := by
  cases k with
  | zero => rw [channelIter0_zero, channelBlock00_ex2ChannelT, ex2LevelChannel_zero]
  | succ n =>
    rw [channelIter0_succ, CompletelyPositiveMap.comp_apply,
      channelLoop01_ex2ChannelT_eq_doubleSum,
      channelIter1_ex2_eq H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
        hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq n ρ₀, ex2LevelChannel_succ]
    symm; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [map_sum, Finset.smul_sum, ex2LevelTermWeight, ex2LevelTermUnitary,
      Complex.ofReal_mul, map_smul, smul_smul, superop_trans_coe]

/-- Infinite random-unitary channel representation of `R · T` in Example 2 (`ex:2`) when
`p̄₁₁ < 1`. -/
theorem ex2_channelReduction_eq_tsum_levelChannel
    (hconv : ChannelConverges H₁ F₁
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq)) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction
      (ex2ChannelT H₁ F₁ U00 U01 U10 U11 p00 p01 p10 p11 hp00 hp01 hp10 hp11 hsum0 hsum1)
      (ex2ChannelR H₁ F₁ Ω q hq hsumq) hconv ρ₀ =
      ∑' k : ℕ, ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω p00 p01 p10 p11 q
        hp00 hp01 hp10 hp11 hq k ρ₀ := by
  rw [channelReduction_apply]
  exact tsum_congr fun k => channelIter0_ex2_eq_ex2LevelChannel H₁ F₁ U00 U01 U10 U11 Ω
    p00 p01 p10 p11 q hp00 hp01 hp10 hp11 hq hsum0 hsum1 hsumq k ρ₀

end ChannelReductionSeries
end LevelChannel
end FintypeSums
end
end ExampleTwoRandomUnitarySeries

section PositiveSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A subspace `W ≤ E →L[ℂ] E` is positive if it is spanned by its positive operators
(`L2638-2639`). -/
def IsPositiveSubspace (W : Submodule ℂ (E →L[ℂ] E)) : Prop :=
  W = Submodule.span ℂ { ρ : E →L[ℂ] E | ρ ∈ W ∧ 0 ≤ ρ }

/-- Definitional equation for `IsPositiveSubspace`. -/
theorem isPositiveSubspace_def (W : Submodule ℂ (E →L[ℂ] E)) :
    IsPositiveSubspace W = (W = Submodule.span ℂ { ρ : E →L[ℂ] E | ρ ∈ W ∧ 0 ≤ ρ }) := by rfl

/-- A subspace is positive iff it is the span of a set of positive operators. -/
theorem isPositiveSubspace_iff (W : Submodule ℂ (E →L[ℂ] E)) :
    IsPositiveSubspace W ↔
      ∃ S : Set (E →L[ℂ] E), (∀ ρ ∈ S, 0 ≤ ρ) ∧ W = Submodule.span ℂ S := by
  refine ⟨fun hW => ⟨{ ρ : E →L[ℂ] E | ρ ∈ W ∧ 0 ≤ ρ }, fun _ h => h.2, hW⟩, ?_⟩
  rintro ⟨S, hS_pos, rfl⟩
  exact le_antisymm (Submodule.span_mono fun ρ hρ => ⟨Submodule.subset_span hρ, hS_pos ρ hρ⟩)
    (Submodule.span_le.mpr fun _ h => h.1)

/-- The trivial subspace `⊥` is positive. -/
theorem isPositiveSubspace_bot : IsPositiveSubspace (⊥ : Submodule ℂ (E →L[ℂ] E)) :=
  (isPositiveSubspace_iff _).mpr ⟨∅, fun _ h => h.elim, Submodule.span_empty.symm⟩

/-- The full operator space `⊤` is a positive subspace in finite dimensions. -/
theorem isPositiveSubspace_top [FiniteDimensional ℂ E] :
    IsPositiveSubspace (⊤ : Submodule ℂ (E →L[ℂ] E)) := by
  rw [isPositiveSubspace_iff]
  refine ⟨{ ρ : E →L[ℂ] E | 0 ≤ ρ }, fun _ h => h, (eq_top_iff.mpr fun ρ _ => ?_).symm⟩
  rcases exists_sum_smul_rankOne ρ with ⟨m, c, u, rfl⟩
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)))

/-- The supremum of two positive subspaces is positive. -/
theorem isPositiveSubspace_sup {W₁ W₂ : Submodule ℂ (E →L[ℂ] E)}
    (h₁ : IsPositiveSubspace W₁) (h₂ : IsPositiveSubspace W₂) :
    IsPositiveSubspace (W₁ ⊔ W₂) := by
  rw [isPositiveSubspace_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨S₁, hS₁, rfl⟩; rcases h₂ with ⟨S₂, hS₂, rfl⟩
  exact ⟨S₁ ∪ S₂, fun ρ h => h.elim (hS₁ ρ) (hS₂ ρ), (Submodule.span_union S₁ S₂).symm⟩

/-- An arbitrary supremum of positive subspaces is positive. -/
theorem isPositiveSubspace_sSup {𝒮 : Set (Submodule ℂ (E →L[ℂ] E))}
    (h𝒮 : ∀ W ∈ 𝒮, IsPositiveSubspace W) : IsPositiveSubspace (sSup 𝒮) := by
  rw [isPositiveSubspace_iff]
  refine ⟨⋃ W ∈ 𝒮, { ρ : E →L[ℂ] E | ρ ∈ W ∧ 0 ≤ ρ },
    fun _ h => by rcases Set.mem_iUnion₂.mp h with ⟨_, _, _, hp⟩; exact hp, ?_⟩
  rw [sSup_eq_iSup, Submodule.span_iUnion₂]
  exact iSup_congr fun W => iSup_congr fun hW => h𝒮 W hW

end PositiveSubspace

section InvariantSubspace

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Invariance of `W ≤ F₁ →L[ℂ] F₁` under `T' ∘ R`: `T̃₁₁(W) ⊆ W` and `T̃₀₁(W) = 0`
(`L2639-2641`). -/
def IsChannelLoopInvariant (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) (W : Submodule ℂ (F₁ →L[ℂ] F₁)) : Prop :=
  (∀ σ ∈ W, channelLoop11 H₁ F₁ T R σ ∈ W) ∧ (∀ σ ∈ W, channelLoop01 H₁ F₁ T R σ = 0)

/-- Definitional equation for `IsChannelLoopInvariant`. -/
theorem isChannelLoopInvariant_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (W : Submodule ℂ (F₁ →L[ℂ] F₁)) :
    IsChannelLoopInvariant H₁ F₁ T R W =
      ((∀ σ ∈ W, channelLoop11 H₁ F₁ T R σ ∈ W) ∧
        (∀ σ ∈ W, channelLoop01 H₁ F₁ T R σ = 0)) := by rfl

/-- Unfolded characterization of `IsChannelLoopInvariant`. -/
theorem isChannelLoopInvariant_iff (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (W : Submodule ℂ (F₁ →L[ℂ] F₁)) :
    IsChannelLoopInvariant H₁ F₁ T R W ↔
      (∀ σ ∈ W, channelLoop11 H₁ F₁ T R σ ∈ W) ∧ (∀ σ ∈ W, channelLoop01 H₁ F₁ T R σ = 0) :=
  Iff.rfl

/-- Characterization of `IsChannelLoopInvariant` as `(T' ∘ R)(embedSub F₁ W) ⊆ embedSub F₁ W`. -/
theorem isChannelLoopInvariant_iff_decohere_comp_mem (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (W : Submodule ℂ (F₁ →L[ℂ] F₁)) :
    IsChannelLoopInvariant H₁ F₁ T R W ↔
      ∀ σ ∈ W, decohereChannel H₁ F₁ T (embedSub H₁ (R σ)) ∈ W.map (embedSub F₁).toLinearMap := by
  have heq (σ : F₁ →L[ℂ] F₁) : decohereChannel H₁ F₁ T (embedSub H₁ (R σ)) =
      embedSub F₁ᗮ (channelLoop01 H₁ F₁ T R σ) + embedSub F₁ (channelLoop11 H₁ F₁ T R σ) := by
    rw [decohereChannel_apply, blockDecohereCP_embedSub, blockDecohereCP_eq_embedSub_projSub,
      channelLoop01_apply, channelLoop11_apply]
  refine ⟨fun ⟨h11, h01⟩ σ hσ => ?_, fun hmem => ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩⟩
  · rw [heq, h01 σ hσ, map_zero, zero_add]
    exact ⟨channelLoop11 H₁ F₁ T R σ, h11 σ hσ, QuantumChannel.toLinearMap_apply _ _⟩
  · rcases hmem σ hσ with ⟨τ, hτ, hτ_eq⟩
    have hp := congrArg (projSub F₁) hτ_eq
    rw [QuantumChannel.toLinearMap_apply, projSub_embedSub] at hp
    rw [heq, map_add, projSub_embedSub_orthogonal, projSub_embedSub, zero_add] at hp; exact hp ▸ hτ
  · rcases hmem σ hσ with ⟨τ, _, hτ_eq⟩
    have hp := congrArg (projSub F₁ᗮ) hτ_eq
    rw [QuantumChannel.toLinearMap_apply, projSub_orthogonal_embedSub] at hp
    rw [heq, map_add, projSub_orthogonal_embedSub, projSub_embedSub, add_zero] at hp; exact hp.symm

/-- The trivial subspace `⊥` is invariant under `T' ∘ R`. -/
theorem isChannelLoopInvariant_bot (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    IsChannelLoopInvariant H₁ F₁ T R ⊥ :=
  ⟨fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]; exact Submodule.zero_mem _,
    fun _ h => by rw [(Submodule.mem_bot ℂ).mp h, map_zero]⟩

/-- The supremum of two loop-invariant subspaces is loop-invariant. -/
theorem isChannelLoopInvariant_sup {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁}
    {W₁ W₂ : Submodule ℂ (F₁ →L[ℂ] F₁)} (h₁ : IsChannelLoopInvariant H₁ F₁ T R W₁)
    (h₂ : IsChannelLoopInvariant H₁ F₁ T R W₂) : IsChannelLoopInvariant H₁ F₁ T R (W₁ ⊔ W₂) := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩ <;>
    rcases Submodule.mem_sup.mp hσ with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
  · rw [map_add]; exact Submodule.add_mem _
      (Submodule.mem_sup_left (h₁.1 σ₁ hσ₁)) (Submodule.mem_sup_right (h₂.1 σ₂ hσ₂))
  · rw [map_add, h₁.2 σ₁ hσ₁, h₂.2 σ₂ hσ₂, add_zero]

/-- An arbitrary supremum of loop-invariant subspaces is loop-invariant. -/
theorem isChannelLoopInvariant_sSup {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁}
    (𝒮 : Set (Submodule ℂ (F₁ →L[ℂ] F₁)))
    (h𝒮 : ∀ W ∈ 𝒮, IsChannelLoopInvariant H₁ F₁ T R W) :
    IsChannelLoopInvariant H₁ F₁ T R (sSup 𝒮) := by
  let M : Submodule ℂ (F₁ →L[ℂ] F₁) :=
    { carrier := { σ | channelLoop11 H₁ F₁ T R σ ∈ sSup 𝒮 ∧ channelLoop01 H₁ F₁ T R σ = 0 }
      zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _, by rw [map_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add]; exact Submodule.add_mem _ ha.1 hb.1,
        by rw [map_add, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c {a} ha => ⟨by rw [map_smul]; exact Submodule.smul_mem _ c ha.1,
        by rw [map_smul, ha.2, smul_zero]⟩ }
  have hle : sSup 𝒮 ≤ M :=
    sSup_le fun W hW σ hσ => ⟨le_sSup hW ((h𝒮 W hW).1 σ hσ), (h𝒮 W hW).2 σ hσ⟩
  exact ⟨fun σ hσ => (hle hσ).1, fun σ hσ => (hle hσ).2⟩

/-- The largest positive subspace `V̂ ≤ F₁ →L[ℂ] F₁` invariant under `T' ∘ R` (`L2637-2641`). -/
noncomputable def channelMaxPosInvariantSubspace (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : Submodule ℂ (F₁ →L[ℂ] F₁) :=
  sSup { W : Submodule ℂ (F₁ →L[ℂ] F₁) |
    IsPositiveSubspace W ∧ IsChannelLoopInvariant H₁ F₁ T R W }

/-- Definitional equation for `channelMaxPosInvariantSubspace`. -/
theorem channelMaxPosInvariantSubspace_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    channelMaxPosInvariantSubspace H₁ F₁ T R =
      sSup { W : Submodule ℂ (F₁ →L[ℂ] F₁) |
        IsPositiveSubspace W ∧ IsChannelLoopInvariant H₁ F₁ T R W } := by rfl

/-- `V̂` (`channelMaxPosInvariantSubspace`) is a positive subspace. -/
theorem isPositiveSubspace_channelMaxPosInvariantSubspace (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    IsPositiveSubspace (channelMaxPosInvariantSubspace H₁ F₁ T R) :=
  isPositiveSubspace_sSup fun _ hW => hW.1

/-- `V̂` (`channelMaxPosInvariantSubspace`) is `T' ∘ R`-invariant. -/
theorem isChannelLoopInvariant_channelMaxPosInvariantSubspace (H₁ : Submodule ℂ H)
    (F₁ : Submodule ℂ F) (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    IsChannelLoopInvariant H₁ F₁ T R (channelMaxPosInvariantSubspace H₁ F₁ T R) :=
  isChannelLoopInvariant_sSup _ fun _ hW => hW.2

/-- Maximality of `V̂`: every positive loop-invariant subspace is contained in `V̂`. -/
theorem le_channelMaxPosInvariantSubspace {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} {W : Submodule ℂ (F₁ →L[ℂ] F₁)}
    (hpos : IsPositiveSubspace W) (hinv : IsChannelLoopInvariant H₁ F₁ T R W) :
    W ≤ channelMaxPosInvariantSubspace H₁ F₁ T R :=
  le_sSup ⟨hpos, hinv⟩

/-- `T̃₁₁` preserves trace on any `IsChannelLoopInvariant` subspace (`L2640-2641`). -/
theorem traceCLM_channelLoop11_eq_of_mem_invariant {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} {W : Submodule ℂ (F₁ →L[ℂ] F₁)}
    (hinv : IsChannelLoopInvariant H₁ F₁ T R W) {σ : F₁ →L[ℂ] F₁} (hσ : σ ∈ W) :
    TauCeti.traceCLM ℂ F₁ (channelLoop11 H₁ F₁ T R σ) = TauCeti.traceCLM ℂ F₁ σ := by
  have htr := traceCLM_channelLoop01_add_loop11 H₁ F₁ T R σ
  rwa [hinv.2 σ hσ, map_zero, zero_add] at htr

/-- `T̃₁₁` preserves trace on `V̂`. -/
theorem traceCLM_channelLoop11_eq_of_mem_maxPosInvariant {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁}
    {σ : F₁ →L[ℂ] F₁} (hσ : σ ∈ channelMaxPosInvariantSubspace H₁ F₁ T R) :
    TauCeti.traceCLM ℂ F₁ (channelLoop11 H₁ F₁ T R σ) = TauCeti.traceCLM ℂ F₁ σ :=
  traceCLM_channelLoop11_eq_of_mem_invariant
    (isChannelLoopInvariant_channelMaxPosInvariantSubspace H₁ F₁ T R) hσ

/-- Iterates of `T̃₁₁` preserve membership and trace on any invariant subspace. -/
theorem powCP_channelLoop11_mem_invariant {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} {W : Submodule ℂ (F₁ →L[ℂ] F₁)}
    (hinv : IsChannelLoopInvariant H₁ F₁ T R W) (k : ℕ) {σ : F₁ →L[ℂ] F₁} (hσ : σ ∈ W) :
    powCP (channelLoop11 H₁ F₁ T R) k σ ∈ W ∧
      TauCeti.traceCLM ℂ F₁ (powCP (channelLoop11 H₁ F₁ T R) k σ) = TauCeti.traceCLM ℂ F₁ σ := by
  induction k with
  | zero => simp [hσ]
  | succ k ih =>
    rw [powCP_succ, CompletelyPositiveMap.comp_apply]
    exact ⟨hinv.1 _ ih.1, by rw [traceCLM_channelLoop11_eq_of_mem_invariant hinv ih.1, ih.2]⟩

private lemma channelIter1_add (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n k : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelIter1 H₁ F₁ T R (n + k) ρ₀ =
      powCP (channelLoop11 H₁ F₁ T R) k (channelIter1 H₁ F₁ T R n ρ₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, channelIter1_succ, CompletelyPositiveMap.comp_apply, ih,
      powCP_succ, CompletelyPositiveMap.comp_apply]

/-- Trace-norm persistence (`2660-2674`): if `σ₁^{(n)} = σW + σV` with `0 ≤ σW`, `0 ≤ σV`, and
`σV ∈ V̂`, then `‖σ₁^{(n+k)}‖_t = ‖T̃₁₁^k σW‖_t + ‖σV‖_t ≥ ‖σV‖_t` for all `k`. -/
theorem posTraceNorm_channelIter1_add_eq_of_decomp {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (n : ℕ) {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ}
    {σW σV : F₁ →L[ℂ] F₁} (hdecomp : channelIter1 H₁ F₁ T R n ρ₀ = σW + σV)
    (hσW : 0 ≤ σW) (_hσV : 0 ≤ σV)
    (hσV_mem : σV ∈ channelMaxPosInvariantSubspace H₁ F₁ T R) (k : ℕ) :
    posTraceNorm (channelIter1 H₁ F₁ T R (n + k) ρ₀) =
        posTraceNorm (powCP (channelLoop11 H₁ F₁ T R) k σW) + posTraceNorm σV ∧
      posTraceNorm σV ≤ posTraceNorm (channelIter1 H₁ F₁ T R (n + k) ρ₀) := by
  have hpow := powCP_channelLoop11_mem_invariant
    (isChannelLoopInvariant_channelMaxPosInvariantSubspace H₁ F₁ T R) k hσV_mem
  have heq : posTraceNorm (channelIter1 H₁ F₁ T R (n + k) ρ₀) =
      posTraceNorm (powCP (channelLoop11 H₁ F₁ T R) k σW) + posTraceNorm σV := by
    rw [channelIter1_add, hdecomp, map_add, posTraceNorm_add]; congr 1
    rw [posTraceNorm_def, hpow.2, ← posTraceNorm_def]
  exact ⟨heq, by
    linarith [posTraceNorm_nonneg (map_nonneg (powCP (channelLoop11 H₁ F₁ T R) k) hσW)]⟩

/-- If a nonzero positive component `σV ∈ V̂` enters `σ₁^{(n)}`, the series `∑ ‖σ₁^{(m)}‖_t`
diverges (`L2642-2676`). -/
theorem not_summable_posTraceNorm_channelIter1_of_mem_maxPosInvariant {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (n : ℕ)
    {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} {σW σV : F₁ →L[ℂ] F₁}
    (hdecomp : channelIter1 H₁ F₁ T R n ρ₀ = σW + σV) (hσW : 0 ≤ σW) (hσV : 0 ≤ σV)
    (hσV_ne : σV ≠ 0) (hσV_mem : σV ∈ channelMaxPosInvariantSubspace H₁ F₁ T R) :
    ¬ Summable fun m : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R m ρ₀) := by
  intro hsum
  have hshift : Summable fun k : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R (n + k) ρ₀) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hsum
  have htend : Tendsto (fun k : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R (n + k) ρ₀))
      atTop (𝓝 0) := by simpa [Nat.cofinite_eq_atTop] using hshift.tendsto_cofinite_zero
  have hle : posTraceNorm σV ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun k =>
      (posTraceNorm_channelIter1_add_eq_of_decomp n hdecomp hσW hσV hσV_mem k).2)
  linarith [posTraceNorm_pos_of_ne_zero hσV hσV_ne]

/-- Non-convergence when a nonzero positive component enters `V̂` for `0 ≤ ρ₀`. -/
theorem not_channelConverges_of_mem_maxPosInvariant {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (n : ℕ) {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ}
    (hρ₀ : 0 ≤ ρ₀) {σW σV : F₁ →L[ℂ] F₁} (hdecomp : channelIter1 H₁ F₁ T R n ρ₀ = σW + σV)
    (hσW : 0 ≤ σW) (hσV : 0 ≤ σV) (hσV_ne : σV ≠ 0)
    (hσV_mem : σV ∈ channelMaxPosInvariantSubspace H₁ F₁ T R) :
    ¬ ChannelConverges H₁ F₁ T R := fun hconv =>
  not_summable_posTraceNorm_channelIter1_of_mem_maxPosInvariant n hdecomp hσW hσV hσV_ne
    hσV_mem ((channelConverges_iff _ _ _ _).mp hconv ρ₀ hρ₀)

end InvariantSubspace

section CompactnessAndLemmaFive

variable {E G H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
private lemma isClosed_nonneg_operator : IsClosed { σ : E →L[ℂ] E | 0 ≤ σ } := by
  have heq : { σ : E →L[ℂ] E | 0 ≤ σ } =
      (⋂ x : E, ⋂ y : E, { σ : E →L[ℂ] E | ⟪σ x, y⟫_ℂ = ⟪x, σ y⟫_ℂ }) ∩
        (⋂ x : E, { σ : E →L[ℂ] E | 0 ≤ (⟪σ x, x⟫_ℂ).re }) := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]; rfl
  rw [heq]
  exact (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (Continuous.inner (ContinuousLinearMap.apply ℂ E x).continuous continuous_const)
    (Continuous.inner continuous_const (ContinuousLinearMap.apply ℂ E y).continuous)).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp
      (Continuous.inner (ContinuousLinearMap.apply ℂ E x).continuous continuous_const)))

private lemma continuous_posTraceNorm : Continuous (fun σ : E →L[ℂ] E => posTraceNorm σ) := by
  simp_rw [posTraceNorm_def]; exact Complex.continuous_re.comp (TauCeti.traceCLM ℂ E).continuous

/-- Compactness of the unit-trace positive operator set in finite dimensions. -/
theorem isCompact_nonneg_posTraceNorm_eq_one :
    IsCompact { σ : E →L[ℂ] E | 0 ≤ σ ∧ posTraceNorm σ = 1 } := by
  have _ : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ (E →L[ℂ] E)
  refine (isCompact_closedBall (0 : E →L[ℂ] E) 1).of_isClosed_subset
    ((isClosed_nonneg_operator (E := E)).inter
      (isClosed_eq (continuous_posTraceNorm (E := E)) continuous_const)) fun σ ⟨hσ, htr⟩ => by
    rw [Metric.mem_closedBall, dist_zero_right, ← htr]; exact norm_le_posTraceNorm hσ

/-- Attainment of `opTraceNorm S` on a nontrivial finite-dimensional space. -/
theorem exists_opTraceNorm_eq_posTraceNorm [Nontrivial E]
    {S : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G)} (hS : IsPositivePreserving S) :
    ∃ σ : E →L[ℂ] E, 0 ≤ σ ∧ posTraceNorm σ = 1 ∧ posTraceNorm (S σ) = opTraceNorm S := by
  have hf : Continuous fun σ : E →L[ℂ] E => posTraceNorm (S σ) :=
    continuous_posTraceNorm.comp S.continuous_of_finiteDimensional
  have hKne : ({ σ : E →L[ℂ] E | 0 ≤ σ ∧ posTraceNorm σ = 1 }).Nonempty :=
    exists_unit_rankOne (E := E)
  obtain ⟨σ₀, ⟨hσ₀, htr₀⟩, hmax⟩ :=
    isCompact_nonneg_posTraceNorm_eq_one.exists_isMaxOn hKne hf.continuousOn
  refine ⟨σ₀, hσ₀, htr₀, le_antisymm ?_ ?_⟩
  · rw [opTraceNorm_def]; exact le_csSup (bddAbove_opTraceNorm hS) ⟨σ₀, hσ₀, htr₀, rfl⟩
  · exact opTraceNorm_le_of_forall (posTraceNorm_nonneg (isPositivePreserving_iff.mp hS hσ₀))
      fun σ hσ htr => hmax ⟨hσ, htr⟩

/-- If `V̂ ≠ ⊥`, then `‖T̃₁₁^n‖_t = 1` for every `n : ℕ` (`L2681-2683`). -/
theorem opTraceNorm_channelLoop11_pow_eq_one_of_ne_bot {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁}
    (hne : channelMaxPosInvariantSubspace H₁ F₁ T R ≠ ⊥) (n : ℕ) :
    opTraceNorm ((channelLoop11 H₁ F₁ T R).toLinearMap ^ n) = 1 := by
  apply le_antisymm (opTraceNorm_channelLoop11_pow_le H₁ F₁ T R n)
  let V_hat := channelMaxPosInvariantSubspace H₁ F₁ T R
  obtain ⟨ρ, hρV, hρ0, hρ_ne⟩ : ∃ ρ ∈ V_hat, 0 ≤ ρ ∧ ρ ≠ 0 := by
    by_contra! hall; apply hne; change V_hat = ⊥
    rw [(isPositiveSubspace_def V_hat).mp (isPositiveSubspace_channelMaxPosInvariantSubspace ..),
      Submodule.span_eq_bot]; exact fun ρ ⟨hρV, hρ0⟩ => hall ρ hρV hρ0
  have htr_pos : 0 < posTraceNorm ρ := posTraceNorm_pos_of_ne_zero hρ0 hρ_ne
  let σ : F₁ →L[ℂ] F₁ := (((posTraceNorm ρ)⁻¹ : ℝ) : ℂ) • ρ
  have hσ0 : 0 ≤ σ :=
    smul_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr htr_pos.le)) hρ0
  have hσ_tr : posTraceNorm σ = 1 := by rw [posTraceNorm_smul_real, inv_mul_cancel₀ htr_pos.ne']
  have hpow := powCP_channelLoop11_mem_invariant
    (isChannelLoopInvariant_channelMaxPosInvariantSubspace H₁ F₁ T R) n
    (V_hat.smul_mem (((posTraceNorm ρ)⁻¹ : ℝ) : ℂ) hρV)
  have htr_pow : posTraceNorm (((channelLoop11 H₁ F₁ T R).toLinearMap ^ n) σ) = 1 := by
    rw [← powCP_apply, posTraceNorm_def, hpow.2, ← posTraceNorm_def, hσ_tr]
  rw [← htr_pow, opTraceNorm_def]
  exact le_csSup (bddAbove_opTraceNorm ((isPositivePreserving_of_cp _).pow n))
    ⟨σ, hσ0, hσ_tr, rfl⟩

/-- Lemma 5 (`lm:5`, lines 2678-2693): when `F₁` is nontrivial (`L(F₁) ≠ 0`),
`V̂ = ⊥ ↔ ‖T̃₁₁^d‖_t < 1`, where `d = dim L(F₁)`. -/
theorem channelMaxPosInvariantSubspace_eq_bot_iff_opTraceNorm_pow_lt_one {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} [Nontrivial F₁] (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) :
    channelMaxPosInvariantSubspace H₁ F₁ T R = ⊥ ↔
      opTraceNorm
        ((channelLoop11 H₁ F₁ T R).toLinearMap ^ Module.finrank ℂ (F₁ →L[ℂ] F₁)) < 1 := by
  let L := (channelLoop11 H₁ F₁ T R).toLinearMap
  let d := Module.finrank ℂ (F₁ →L[ℂ] F₁)
  constructor
  · intro hbot; by_contra! hge
    have hL : IsPositivePreserving L := isPositivePreserving_of_cp _
    obtain ⟨σ₀, hσ₀, htr₀, hmax⟩ := exists_opTraceNorm_eq_posTraceNorm (hL.pow d)
    rw [le_antisymm (opTraceNorm_channelLoop11_pow_le H₁ F₁ T R d) hge] at hmax
    let σ : ℕ → (F₁ →L[ℂ] F₁) := fun k => (L ^ k) σ₀
    have hσ_succ (k : ℕ) : σ (k + 1) = channelLoop11 H₁ F₁ T R (σ k) := by
      simp only [σ, pow_succ', mul_apply_eq_comp, L, cp_toLinearMap_apply]
    have hσ_nonneg : ∀ k : ℕ, 0 ≤ σ k := fun k => isPositivePreserving_iff.mp (hL.pow k) hσ₀
    have hσ_anti : Antitone (fun k => posTraceNorm (σ k)) := antitone_nat_of_succ_le fun k => by
      rw [hσ_succ k]; linarith [posTraceNorm_channelLoop01_add_loop11 H₁ F₁ T R (σ k),
        posTraceNorm_nonneg (map_nonneg (channelLoop01 H₁ F₁ T R) (hσ_nonneg k))]
    have hσ_tr : ∀ k ≤ d, posTraceNorm (σ k) = 1 := fun k hk => by
      linarith [hσ_anti hk, hσ_anti (Nat.zero_le k),
        show posTraceNorm (σ 0) = 1 by simp [σ, htr₀],
        show posTraceNorm (σ d) = 1 by simpa [σ] using hmax]
    have hσ_01 : ∀ k < d, channelLoop01 H₁ F₁ T R (σ k) = 0 := fun k hk => by
      have hsum := posTraceNorm_channelLoop01_add_loop11 H₁ F₁ T R (σ k)
      rw [← hσ_succ k, hσ_tr k hk.le, hσ_tr (k + 1) hk] at hsum
      exact (posTraceNorm_eq_zero_iff (map_nonneg (channelLoop01 H₁ F₁ T R)
        (hσ_nonneg k))).mp (by linarith)
    have hdep : ¬ LinearIndependent ℂ (fun i : Fin (d + 1) => σ i.1) := fun hind => by
      have hcard := hind.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
    rcases Fintype.not_linearIndependent_iff.mp hdep with ⟨c, hcsum, i₀, hi₀⟩
    let s : Finset (Fin (d + 1)) := Finset.univ.filter fun i => c i ≠ 0
    have hs_ne : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let k₀ : Fin (d + 1) := s.max' hs_ne
    have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
    have hσ0_ne : σ 0 ≠ 0 := fun h => by
      have h1 := hσ_tr 0 (Nat.zero_le d); rw [h, posTraceNorm_zero] at h1; norm_num at h1
    have hk₀_pos : 0 < (k₀ : ℕ) := by
      by_contra h0; have hk₀_zero : k₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hother : ∀ i : Fin (d + 1), i ≠ 0 → c i = 0 := fun i hi => by_contra fun hci => by
        have hle : i ≤ k₀ := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
        rw [hk₀_zero] at hle; exact hi (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hle)))
      rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [hother i hi, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h)] at hcsum
      exact hσ0_ne ((smul_eq_zero.mp hcsum).resolve_left (hk₀_zero ▸ hck₀))
    have hspan_mem : σ k₀.1 ∈ Submodule.span ℂ (σ '' Set.Iio (k₀ : ℕ)) := by
      have hc0 : ∀ i : Fin (d + 1), k₀ < i → c i = 0 := fun i hi => by_contra fun hci =>
        (not_le_of_gt hi) (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
      have hIic : ∑ i : Fin (d + 1), c i • σ i.1 = ∑ i ∈ Finset.Iic k₀, c i • σ i.1 :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finset.mem_Iic, not_le] at hi; rw [hc0 i hi, zero_smul]).symm
      have hinsert : Finset.Iic k₀ = insert k₀ (Finset.Iio k₀) := by ext i; simp [le_iff_eq_or_lt]
      rw [hIic, hinsert, Finset.sum_insert Finset.notMem_Iio_self] at hcsum
      have h2 := congrArg (fun x => (c k₀)⁻¹ • x) (eq_neg_of_add_eq_zero_left hcsum)
      rw [smul_smul, inv_mul_cancel₀ hck₀, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]; exact Submodule.sum_mem _ fun i hi => by
        rw [smul_smul, ← neg_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, Finset.mem_Iio.mp hi, rfl⟩)
    let W : Submodule ℂ (F₁ →L[ℂ] F₁) := Submodule.span ℂ (σ '' Set.Iio (k₀ : ℕ))
    have hW_pos : IsPositiveSubspace W := (isPositiveSubspace_iff W).mpr
      ⟨σ '' Set.Iio (k₀ : ℕ), fun _ ⟨m, _, hmeq⟩ => hmeq ▸ hσ_nonneg m, rfl⟩
    have hW_inv : IsChannelLoopInvariant H₁ F₁ T R W := by
      refine ⟨fun τ hτ => Submodule.span_induction ?_ (by rw [map_zero]; exact W.zero_mem)
        (fun _ _ _ _ x y => by rw [map_add]; exact W.add_mem x y)
        (fun a _ _ x => by rw [map_smul]; exact W.smul_mem a x) hτ,
        fun τ hτ => Submodule.span_induction ?_ (by rw [map_zero])
          (fun _ _ _ _ x y => by rw [map_add, x, y, add_zero])
          (fun _ _ _ x => by rw [map_smul, x, smul_zero]) hτ⟩
      · rintro _ ⟨m, hm, rfl⟩; rw [← hσ_succ m]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | heq
        · exact Submodule.subset_span ⟨m + 1, hlt, rfl⟩
        · rw [← Nat.succ_eq_add_one, heq]; exact hspan_mem
      · rintro _ ⟨m, hm, rfl⟩; exact hσ_01 m (lt_of_lt_of_le hm (Nat.lt_succ_iff.mp k₀.isLt))
    exact hσ0_ne ((Submodule.mem_bot ℂ).mp (hbot ▸
      le_channelMaxPosInvariantSubspace hW_pos hW_inv (Submodule.subset_span ⟨0, hk₀_pos, rfl⟩)))
  · intro hlt; by_contra hne; linarith [opTraceNorm_channelLoop11_pow_eq_one_of_ne_bot hne d]

/-- Corollary 2 (`cor:2`, lines 2696-2702): `V̂ = ⊥` is a sufficient condition for the channel
reduction `R · T` to converge. -/
theorem channelConverges_of_maxPosInvariantSubspace_eq_bot {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁}
    (hbot : channelMaxPosInvariantSubspace H₁ F₁ T R = ⊥) :
    ChannelConverges H₁ F₁ T R := by
  rcases subsingleton_or_nontrivial F₁ with hsub | hnt
  · rw [channelConverges_iff]; intro ρ₀ _
    simp_rw [fun n => show posTraceNorm (channelIter1 H₁ F₁ T R n ρ₀) = 0 by
      rw [Subsingleton.elim (channelIter1 H₁ F₁ T R n ρ₀) 0, posTraceNorm_zero]]
    exact summable_zero
  · have hlt := (channelMaxPosInvariantSubspace_eq_bot_iff_opTraceNorm_pow_lt_one T R).mp hbot
    have hnt_end : Nontrivial (F₁ →L[ℂ] F₁) := ⟨⟨ContinuousLinearMap.id ℂ F₁, 0, fun h =>
      let ⟨x, hx⟩ := exists_ne (0 : F₁); hx (DFunLike.congr_fun h x)⟩⟩
    refine channelConverges_of_subspace_contraction (⊤ : Submodule ℂ (F₁ →L[ℂ] F₁))
      le_top le_top ⟨Module.finrank ℂ (F₁ →L[ℂ] F₁), Module.finrank_pos, ?_⟩
    rwa [opTraceNormOn_top]

end CompactnessAndLemmaFive
end Papers.arxiv_2407_19536
