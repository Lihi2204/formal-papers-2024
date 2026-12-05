module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.MaximalChains
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Unitary Vertices and Right-Symmetry (Section 3: Lemma 3.7, Equivalence)

This module formalizes the four-way equivalence of **Lemma 3.7** of
Bojan Kuzma and Sushil Singla, *Non-linear classification of finite-dimensional simple
$C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean axioms across all three
ortho-digraphs (`Γ₀`, `Γ`, `Γ̂₀`) and all four simple matrix $C^*$-algebra models (`M_n(ℝ)` over
`ℝ`, `M_n(ℂ)` over `ℂ`, `M_n(ℂ)` over `ℝ`, and `M_n(ℍ)` over `ℝ`):

- Four-way equivalence (`List.TFAE`) for any loopless vertex `A` (`n ≥ 1`):
  (i) `A` is the last element of some maximal chain of loopless vertices;
  (ii) `A` has maximal outgoing neighborhood among loopless vertices;
  (iii) `A` is a right-symmetric vertex;
  (iv) every representative of `A` is a nonzero scalar multiple of a unitary matrix
  (`lemma_3_7_rclike_spatial`, `lemma_3_7_rclike_projective_and_reduced`,
  `lemma_3_7_complex_real_spatial`, `lemma_3_7_complex_real_projective_and_reduced`,
  `lemma_3_7_quat_spatial`, `lemma_3_7_quat_projective_and_reduced`), together with real-matrix
  norm helpers (`map_real_matrix_norm_le_one_rclike`, `map_real_matrix_quat_mulVec_norm_sq`).

The left-symmetry part of Lemma 3.7 (`main.tex:357`) is formalized in
`Papers.arxiv_2407_21582.LeftSymmetricVertices`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### Section 1: Right-symmetry transport and real-matrix norm embedding helpers -/

section Helpers

private theorem isRightSymmetric_projective_mk_iff {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] [NormSMulClass 𝔽 E]
    {x : E} (hx : x ≠ 0) :
    (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsRightSymmetricVertex
        (Projectivization.mk 𝔽 x hx) ↔
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex x := by
  simp only [Digraph.isRightSymmetricVertex_iff, NormedSpace.spatialOrthoDigraph_adj]
  constructor
  · intro h y hyx
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (NormedSpace.projectiveOrthoDigraph_adj_mk hx hy).mp
        (h (Projectivization.mk 𝔽 y hy)
          ((NormedSpace.projectiveOrthoDigraph_adj_mk hy hx).mpr hyx))
  · intro h q hqx
    induction q using Projectivization.ind with | h y hy =>
    exact (NormedSpace.projectiveOrthoDigraph_adj_mk hx hy).mpr
      (h y ((NormedSpace.projectiveOrthoDigraph_adj_mk hy hx).mp hqx))

private theorem isRightSymmetric_reduced_mk_iff {𝔽 E : Type*}
    [Semiring 𝔽] [SeminormedAddCommGroup E] [Module 𝔽 E] (x : E) :
    (NormedSpace.reducedOrthoDigraph 𝔽 E).IsRightSymmetricVertex ⟦x⟧ ↔
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex x := by
  simp only [Digraph.isRightSymmetricVertex_iff, NormedSpace.spatialOrthoDigraph_adj]
  exact ⟨fun h y hyx ↦ (NormedSpace.reducedOrthoDigraph_adj_mk x y).mp
      (h ⟦y⟧ ((NormedSpace.reducedOrthoDigraph_adj_mk y x).mpr hyx)),
    fun h q hqx ↦ Quotient.inductionOn' q (fun y hyx ↦
      (NormedSpace.reducedOrthoDigraph_adj_mk x y).mpr
        (h y ((NormedSpace.reducedOrthoDigraph_adj_mk y x).mp hyx))) hqx⟩

/-- Real test matrix construction from `main.tex:370-373` showing that if `s : Fin n → ℝ` is
antitone, nonnegative, with `s 0 > 0` and non-constant, then `diagonal s` fails right-symmetry. -/
private theorem exists_real_test_matrix_not_rightSymmetric {n : ℕ} [NeZero n]
    {s : Fin n → ℝ} (hanti : Antitone s) (hs_nonneg : ∀ i, 0 ≤ s i) (hs0_pos : 0 < s 0)
    (hnot_const : ∃ i : Fin n, s i ≠ s 0) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (vk : Fin n → ℝ),
      (∑ i : Fin n, vk i ^ 2 = 1) ∧
      (∀ x : Fin n → ℝ, ∑ i : Fin n, (B *ᵥ x) i ^ 2 ≤ ∑ i : Fin n, x i ^ 2) ∧
      (∑ i : Fin n, (B *ᵥ vk) i ^ 2 = 1) ∧
      (∑ i : Fin n, (B *ᵥ vk) i * (s i * vk i) = 0) ∧
      (∀ w : Fin n → ℝ, (∀ i, s i ≠ s 0 → w i = 0) →
        0 ≤ ∑ i : Fin n, s i * w i * (B *ᵥ w) i ∧
          (∑ i : Fin n, w i ^ 2 = 1 → 0 < ∑ i : Fin n, s i * w i * (B *ᵥ w) i)) := by
  classical
  let S_eq : Finset (Fin n) := Finset.univ.filter fun i ↦ s i = s 0
  have h0_mem : (0 : Fin n) ∈ S_eq := by simp [S_eq]
  let i₀ : Fin n := S_eq.max' ⟨0, h0_mem⟩
  have hi₀_eq : s i₀ = s 0 := (Finset.mem_filter.mp (Finset.max'_mem S_eq ⟨0, h0_mem⟩)).2
  have hle_i₀ : ∀ j : Fin n, s j = s 0 ↔ j ≤ i₀ := fun j ↦ by
    refine ⟨fun hj ↦ Finset.le_max' S_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
      fun hj ↦ le_antisymm (hanti (Fin.zero_le j)) (hi₀_eq ▸ hanti hj)⟩
  obtain ⟨ibad, hibad⟩ := hnot_const
  have hibad_gt : i₀ < ibad := not_le.mp ((hle_i₀ ibad).not.mp hibad)
  have hi₀_succ : i₀.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hibad_gt) ibad.2
  let i₁ : Fin n := ⟨i₀.1 + 1, hi₀_succ⟩
  have hi₀_lt_i₁ : i₀ < i₁ := Nat.lt_succ_self i₀.1
  have hi₀_ne_i₁ : i₀ ≠ i₁ := ne_of_lt hi₀_lt_i₁
  let σ : ℝ := s i₁ / s 0
  have hσ_nonneg : 0 ≤ σ := div_nonneg (hs_nonneg i₁) hs0_pos.le
  have h1σ_pos : 0 < 1 + σ ^ 2 := by positivity
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  let rσ : ℝ := (Real.sqrt (1 + σ ^ 2))⁻¹
  have hr2_sq : r2 ^ 2 = 1 / 2 := by
    dsimp [r2]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hrσ_sq : rσ ^ 2 * (1 + σ ^ 2) = 1 := by
    dsimp [rσ]; rw [inv_pow, Real.sq_sqrt h1σ_pos.le, inv_mul_cancel₀ h1σ_pos.ne']
  let uk : Fin n → ℝ := fun i ↦ if i = i₀ then r2 else if i = i₁ then -r2 else 0
  let uk1 : Fin n → ℝ := fun i ↦ if i = i₀ then r2 else if i = i₁ then r2 else 0
  let vk : Fin n → ℝ := fun i ↦ if i = i₀ then rσ * σ else if i = i₁ then rσ else 0
  let vk1 : Fin n → ℝ := fun i ↦ if i = i₀ then rσ else if i = i₁ then -rσ * σ else 0
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c ↦
      (if r < i₀ ∧ r = c then (1 : ℝ) else 0) + uk r * vk c + uk1 r * vk1 c
  have hvk_unit : ∑ i : Fin n, vk i ^ 2 = 1 := by
    have hsplit : ∑ i : Fin n, vk i ^ 2 = vk i₀ ^ 2 + vk i₁ ^ 2 := by
      rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
      · exact Finset.sum_pair hi₀_ne_i₁
      · intro i _ hi
        rw [Finset.mem_insert, Finset.mem_singleton] at hi
        push Not at hi; simp [vk, hi.1, hi.2]
    rw [hsplit]
    simp only [vk, ↓reduceIte, hi₀_ne_i₁.symm]
    linear_combination hrσ_sq
  have hB_mulVec : ∀ x : Fin n → ℝ, ∀ r : Fin n,
      (B *ᵥ x) r =
        (if r < i₀ then x r else 0) +
          uk r * (rσ * σ * x i₀ + rσ * x i₁) +
          uk1 r * (rσ * x i₀ - rσ * σ * x i₁) := by
    intro x r
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · by_cases hr : r < i₀
        · rw [ite_eq_left hr, Finset.sum_eq_single r]
          · simp [hr]
          · intro c _ hcr; simp [hr, hcr.symm]
          · intro h; exact absurd (Finset.mem_univ r) h
        · rw [ite_eq_right hr]
          exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
      · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hi₀_ne_i₁]; simp [vk, hi₀_ne_i₁.symm]; ring
        · intro c _ hc
          rw [Finset.mem_insert, Finset.mem_singleton] at hc
          push Not at hc; simp [vk, hc.1, hc.2]
    · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi₀_ne_i₁]; simp [vk1, hi₀_ne_i₁.symm]; ring
      · intro c _ hc
        rw [Finset.mem_insert, Finset.mem_singleton] at hc
        push Not at hc; simp [vk1, hc.1, hc.2]
  have hB_norm_sq : ∀ x : Fin n → ℝ,
      ∑ r : Fin n, (B *ᵥ x) r ^ 2 = ∑ r ∈ Finset.univ.filter (· ≤ i₁), x r ^ 2 := by
    intro x
    set α : ℝ := rσ * σ * x i₀ + rσ * x i₁
    set β : ℝ := rσ * x i₀ - rσ * σ * x i₁
    have hαβ : α ^ 2 + β ^ 2 = x i₀ ^ 2 + x i₁ ^ 2 := by
      have : α ^ 2 + β ^ 2 = rσ ^ 2 * (1 + σ ^ 2) * (x i₀ ^ 2 + x i₁ ^ 2) := by
        dsimp [α, β]; ring
      rw [this, hrσ_sq, one_mul]
    have hterm : ∀ r : Fin n,
        (B *ᵥ x) r ^ 2 =
          (if r < i₀ then x r ^ 2 else 0) +
          (if r = i₀ then (r2 * α + r2 * β) ^ 2 else 0) +
          (if r = i₁ then (-r2 * α + r2 * β) ^ 2 else 0) := by
      intro r
      rw [hB_mulVec x r]
      by_cases hr_lt : r < i₀
      · have hr0 : r ≠ i₀ := ne_of_lt hr_lt
        have hr1 : r ≠ i₁ := ne_of_lt (lt_trans hr_lt hi₀_lt_i₁)
        simp [hr_lt, hr0, hr1, uk, uk1]
      · by_cases hr0 : r = i₀
        · subst hr0; simp [hi₀_ne_i₁, uk, uk1, α, β]
        · by_cases hr1 : r = i₁
          · subst hr1
            simp [not_lt.mpr hi₀_lt_i₁.le, hi₀_ne_i₁.symm, uk, uk1, α, β]
          · simp [hr_lt, hr0, hr1, uk, uk1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
    have hpair_sq : (r2 * α + r2 * β) ^ 2 + (-r2 * α + r2 * β) ^ 2 = x i₀ ^ 2 + x i₁ ^ 2 := by
      calc (r2 * α + r2 * β) ^ 2 + (-r2 * α + r2 * β) ^ 2
          = 2 * r2 ^ 2 * (α ^ 2 + β ^ 2) := by ring
        _ = x i₀ ^ 2 + x i₁ ^ 2 := by rw [hr2_sq, hαβ]; ring
    rw [add_assoc, hpair_sq]
    have hfilter_eq : Finset.univ.filter (· ≤ i₁) =
        insert i₁ (insert i₀ (Finset.univ.filter (· < i₀))) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.lt_def, Fin.ext_iff]
      change r.1 ≤ i₀.1 + 1 ↔ r.1 = i₀.1 + 1 ∨ r.1 = i₀.1 ∨ r.1 < i₀.1
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (· < i₀) := by simp
    have hi₁_not : i₁ ∉ insert i₀ (Finset.univ.filter (· < i₀)) := by
      simp [hi₀_ne_i₁.symm, not_lt.mpr hi₀_lt_i₁.le]
    rw [hfilter_eq, Finset.sum_insert hi₁_not, Finset.sum_insert hi₀_not]; ring
  have hBvk : ∀ r : Fin n, (B *ᵥ vk) r = uk r := by
    intro r
    rw [hB_mulVec vk r]
    have hlt0 : r < i₀ → vk r = 0 := fun hr ↦ by
      simp [vk, ne_of_lt hr, ne_of_lt (lt_trans hr hi₀_lt_i₁)]
    have hvk0 : vk i₀ = rσ * σ := by simp [vk]
    have hvk1 : vk i₁ = rσ := by simp [vk, hi₀_ne_i₁.symm]
    have h1 : rσ * σ * vk i₀ + rσ * vk i₁ = 1 := by
      rw [hvk0, hvk1]; linear_combination hrσ_sq
    have h2 : rσ * vk i₀ - rσ * σ * vk i₁ = 0 := by rw [hvk0, hvk1]; ring
    rw [h1, h2]
    by_cases hr : r < i₀ <;> simp [hr, hlt0]
  refine ⟨B, vk, hvk_unit, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hB_norm_sq x]
    exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg (x r)
  · simp_rw [hBvk]
    rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hi₀_ne_i₁]
      simp only [uk, ↓reduceIte, hi₀_ne_i₁.symm]
      linear_combination 2 * hr2_sq
    · intro r _ hr
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      push Not at hr; simp [uk, hr.1, hr.2]
  · simp_rw [hBvk]
    rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hi₀_ne_i₁]
      simp only [uk, vk, ↓reduceIte, hi₀_ne_i₁.symm, hi₀_eq]
      dsimp [σ]; field_simp [hs0_pos.ne']; ring
    · intro r _ hr
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      push Not at hr; simp [uk, hr.1, hr.2]
  · intro w hw
    have hw_i₁ : w i₁ = 0 := hw i₁ ((hle_i₀ i₁).not.mpr (not_le.mpr hi₀_lt_i₁))
    have hsum_val : ∑ r : Fin n, s r * w r * (B *ᵥ w) r =
        s 0 * (∑ r ∈ Finset.univ.filter (· < i₀), w r ^ 2 +
          r2 * rσ * (1 + σ) * w i₀ ^ 2) := by
      have hterm : ∀ r : Fin n,
          s r * w r * (B *ᵥ w) r =
            (if r < i₀ then s 0 * w r ^ 2 else 0) +
            (if r = i₀ then s 0 * (r2 * rσ * (1 + σ) * w i₀ ^ 2) else 0) := by
        intro r
        by_cases hr_lt : r < i₀
        · have hsr : s r = s 0 := (hle_i₀ r).mpr hr_lt.le
          have hr0 : r ≠ i₀ := ne_of_lt hr_lt
          have hr1 : r ≠ i₁ := ne_of_lt (lt_trans hr_lt hi₀_lt_i₁)
          rw [hB_mulVec w r]
          simp [hr_lt, hr0, hr1, uk, uk1, hsr]; ring
        · by_cases hr0 : r = i₀
          · subst hr0
            rw [hB_mulVec w i₀]
            simp [uk, uk1, hi₀_eq, hw_i₁]; ring
          · have hwr : w r = 0 := hw r ((hle_i₀ r).not.mpr fun hle ↦
              hr_lt (lt_of_le_of_ne hle hr0))
            simp [hr_lt, hr0, hwr]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
        ← Finset.mul_sum, mul_add]
    rw [hsum_val]
    have hc_pos : 0 < r2 * rσ * (1 + σ) := by dsimp [r2, rσ]; positivity
    have hnonneg : 0 ≤ s 0 * (∑ r ∈ Finset.univ.filter (· < i₀), w r ^ 2 +
        r2 * rσ * (1 + σ) * w i₀ ^ 2) :=
      mul_nonneg hs0_pos.le (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hc_pos.le (sq_nonneg _)))
    refine ⟨hnonneg, fun hw_unit ↦ mul_pos hs0_pos ?_⟩
    have hw_split : ∑ r : Fin n, w r ^ 2 =
        ∑ r ∈ Finset.univ.filter (· < i₀), w r ^ 2 + w i₀ ^ 2 := by
      have hi₀_not : i₀ ∉ Finset.univ.filter (· < i₀) := by simp
      rw [← Finset.sum_subset (s₁ := insert i₀ (Finset.univ.filter (· < i₀)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_insert hi₀_not, add_comm]
      · intro r _ hr
        rw [Finset.mem_insert, Finset.mem_filter] at hr
        push Not at hr
        have hwr : w r = 0 := hw r ((hle_i₀ r).not.mpr fun hle ↦
          not_le_of_gt (lt_of_le_of_ne hle hr.1) (hr.2 (Finset.mem_univ r)))
        simp [hwr]
    rw [hw_unit] at hw_split
    by_cases hw0 : w i₀ = 0
    · have h1 : ∑ r ∈ Finset.univ.filter (· < i₀), w r ^ 2 = 1 := by
        linarith [show w i₀ ^ 2 = 0 by simp [hw0]]
      rw [h1]; positivity
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_pos hc_pos (sq_pos_of_ne_zero hw0))

/-- Extending an `ℓ²`-contractive real matrix `B` to `M_n(𝕜)` (`[RCLike 𝕜]`) preserves `‖·‖ ≤ 1`. -/
theorem map_real_matrix_norm_le_one_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ x : Fin n → ℝ, ∑ i : Fin n, (B *ᵥ x) i ^ 2 ≤ ∑ i : Fin n, x i ^ 2) :
    (open scoped Matrix.Norms.L2Operator in
      ‖B.map (algebraMap ℝ 𝕜)‖ ≤ 1) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let xr : Fin n → ℝ := fun i ↦ RCLike.re (z.ofLp i)
  let xi : Fin n → ℝ := fun i ↦ RCLike.im (z.ofLp i)
  have hsplit_norm : ∀ i : Fin n, ‖z.ofLp i‖ ^ 2 = xr i ^ 2 + xi i ^ 2 := fun i ↦ by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; ring
  have hsplit_out : ∀ i : Fin n,
      ‖((B.map (algebraMap ℝ 𝕜)) *ᵥ z.ofLp) i‖ ^ 2 ≤
        (B *ᵥ xr) i ^ 2 + (B *ᵥ xi) i ^ 2 := fun i ↦ by
    have hmv : ((B.map (algebraMap ℝ 𝕜)) *ᵥ z.ofLp) i =
        (((B *ᵥ xr) i : ℝ) : 𝕜) + (((B *ᵥ xi) i : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
      have hz_sum : ∑ j : Fin n, (B i j : 𝕜) * z.ofLp j =
          ∑ j : Fin n, ((B i j * xr j : ℝ) : 𝕜) +
            (∑ j : Fin n, ((B i j * xi j : ℝ) : 𝕜)) * (RCLike.I : 𝕜) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← RCLike.re_add_im (z.ofLp j)]
        push_cast; ring
      rw [hz_sum]; push_cast; rfl
    rw [hmv]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | himI
    · rw [hI, mul_zero, add_zero, RCLike.norm_ofReal, sq_abs]
      linarith [sq_nonneg ((B *ᵥ xi) i)]
    · have hre : RCLike.re ((((B *ᵥ xr) i : ℝ) : 𝕜) +
          (((B *ᵥ xi) i : ℝ) : 𝕜) * RCLike.I) = (B *ᵥ xr) i := by simp
      have him : RCLike.im ((((B *ᵥ xr) i : ℝ) : 𝕜) +
          (((B *ᵥ xi) i : ℝ) : 𝕜) * RCLike.I) = (B *ᵥ xi) i := by simp [himI]
      rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, hre, him]; linarith
  calc ∑ i : Fin n, ‖((B.map (algebraMap ℝ 𝕜)) *ᵥ z.ofLp) i‖ ^ 2
      ≤ ∑ i : Fin n, ((B *ᵥ xr) i ^ 2 + (B *ᵥ xi) i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hsplit_out i
    _ = (∑ i : Fin n, (B *ᵥ xr) i ^ 2) + ∑ i : Fin n, (B *ᵥ xi) i ^ 2 :=
        Finset.sum_add_distrib
    _ ≤ (∑ i : Fin n, xr i ^ 2) + ∑ i : Fin n, xi i ^ 2 := add_le_add (hB xr) (hB xi)
    _ = ∑ i : Fin n, ‖z.ofLp i‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (hsplit_norm i).symm

/-- When `(RCLike.I : 𝕜) = 0`, every element of `𝕜` has zero imaginary part. -/
theorem rclike_im_eq_zero_of_I_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0)
    (z : 𝕜) : RCLike.im z = 0 := by
  have h := (RCLike.mul_im_I_ax z).symm
  rwa [hI, map_zero, mul_zero] at h

/-- Real and imaginary components of a finite sum of quaternions. -/
theorem quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `imI` component of a finite sum of quaternions. -/
theorem quat_imI_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ x ∈ s, f x).imI = ∑ x ∈ s, (f x).imI := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `imJ` component of a finite sum of quaternions. -/
theorem quat_imJ_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ x ∈ s, f x).imJ = ∑ x ∈ s, (f x).imJ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `imK` component of a finite sum of quaternions. -/
theorem quat_imK_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ x ∈ s, f x).imK = ∑ x ∈ s, (f x).imK := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Decomposition of `∑ i, ‖(B *ᵥ q) i‖²` along the four real quaternion components when `B` has
real entries. -/
theorem map_real_matrix_quat_mulVec_norm_sq {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℍ[ℝ]) :
    ∑ i : Fin n, ‖(B.map (algebraMap ℝ ℍ[ℝ]) *ᵥ q) i‖ ^ 2 =
      (∑ i : Fin n, (B *ᵥ fun j ↦ (q j).re) i ^ 2) +
      (∑ i : Fin n, (B *ᵥ fun j ↦ (q j).imI) i ^ 2) +
      (∑ i : Fin n, (B *ᵥ fun j ↦ (q j).imJ) i ^ 2) +
      (∑ i : Fin n, (B *ᵥ fun j ↦ (q j).imK) i ^ 2) := by
  have hcoord : ∀ i : Fin n,
      (B.map (algebraMap ℝ ℍ[ℝ]) *ᵥ q) i =
        ⟨(B *ᵥ fun j ↦ (q j).re) i, (B *ᵥ fun j ↦ (q j).imI) i,
          (B *ᵥ fun j ↦ (q j).imJ) i, (B *ᵥ fun j ↦ (q j).imK) i⟩ := by
    intro i
    ext <;> simp [Matrix.mulVec, dotProduct, quat_re_sum, quat_imI_sum,
      quat_imJ_sum, quat_imK_sum]
  have hnorm : ∀ p : ℍ[ℝ], ‖p‖ ^ 2 = p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := fun p ↦ by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp_rw [hcoord, hnorm]
  simp only [Finset.sum_add_distrib]

end Helpers

/-! ### Section 3: Characterization of right-symmetric vertices in `Γ₀` -/

section RightSymmetricSpatial

section RCLikeRightSymmetric

open scoped Matrix.Norms.L2Operator

private theorem normAttainingSubmodule_eq_top_of_rightSymmetric_rclike {𝕜 𝔽 : Type*}
    [RCLike 𝕜] [RCLike 𝔽] {n : ℕ} [NeZero n]
    [NormedSpace 𝔽 (Matrix (Fin n) (Fin n) 𝕜)]
    (hsmul_mul : ∀ (c : 𝔽) (X Y : Matrix (Fin n) (Fin n) 𝕜),
      c • (X * Y) = X * (c • Y) ∧ (c • X) * Y = c • (X * Y))
    (horth_of_inner : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜) (u : EuclideanSpace 𝕜 (Fin n)),
      ‖u‖ = 1 → u ∈ normAttainingSet X →
      ⟪Matrix.toEuclideanLin X u, Matrix.toEuclideanLin Y u⟫_𝕜 = 0 →
      NormedSpace.IsBirkhoffOrthogonal 𝔽 X Y)
    (hre_zero_of_orth : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜),
      NormedSpace.IsBirkhoffOrthogonal 𝔽 X Y →
      ∃ u : EuclideanSpace 𝕜 (Fin n), ‖u‖ = 1 ∧ u ∈ normAttainingSet X ∧
        RCLike.re ⟪Matrix.toEuclideanLin X u, Matrix.toEuclideanLin Y u⟫_𝕜 = 0)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ≠ 0)
    (hsym : (NormedSpace.spatialOrthoDigraph 𝔽
      (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex A) :
    normAttainingSubmodule A = ⊤ := by
  by_contra hnot_top
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let s : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
  have hs_anti : Antitone s := fun i j hij ↦
    LinearMap.singularValues_antitone (Matrix.toEuclideanLin A) hij
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦
    LinearMap.singularValues_nonneg (Matrix.toEuclideanLin A) i
  let e := unitaryBiMulLinearIsometryRCLike (𝕜 := 𝕜) (𝔽 := 𝔽) hsmul_mul
    (star U) V
  let D_mat : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun i ↦ (s i : 𝕜)
  have hD_eq : e A = D_mat := by
    change (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A * (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ = D_mat
    rw [hUV]
    have hUU : U.1ᴴ * U.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have hVV : V.1 * V.1ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
    calc U.1ᴴ * (U.1 * D_mat * V.1) * V.1ᴴ
        = (U.1ᴴ * U.1) * D_mat * (V.1 * V.1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = D_mat := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
  have hD_sym : (NormedSpace.spatialOrthoDigraph 𝔽
      (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex D_mat := by
    rw [← hD_eq, ← e.toSpatialOrthoDigraphIso_apply]
    exact (e.toSpatialOrthoDigraphIso.isRightSymmetricVertex_iff A).mpr hsym
  have hD_norm : ‖D_mat‖ = ‖A‖ := by rw [← hD_eq, e.norm_map]
  have hs0_eq : s 0 = ‖A‖ := by
    rw [← hD_norm]
    refine le_antisymm ?_ ?_
    · let e0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
      have h1 : ‖Matrix.toEuclideanLin D_mat e0‖ = s 0 := by
        have hmv : Matrix.toEuclideanLin D_mat e0 = (s 0 : 𝕜) • e0 := by
          ext i
          change (D_mat *ᵥ e0.ofLp) i = (s 0 : 𝕜) * e0.ofLp i
          rcases eq_or_ne i 0 with rfl | hi
          · simp [D_mat, e0, Matrix.mulVec_diagonal]
          · simp [D_mat, e0, Matrix.mulVec_diagonal, hi]
        rw [hmv, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg 0)]; simp [e0]
      have h2 : ‖Matrix.toEuclideanLin D_mat e0‖ ≤ ‖D_mat‖ * ‖e0‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin D_mat).toContinuousLinearMap.le_opNorm e0
      simpa [h1, e0] using h2
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg 0) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hs_nonneg 0) (norm_nonneg x))).1 ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖(D_mat *ᵥ x.ofLp) i‖ ^ 2 ≤ s 0 ^ 2 * ‖x.ofLp i‖ ^ 2
      rw [Matrix.mulVec_diagonal, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg i),
        mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hs_nonneg i) (hs_anti (Fin.zero_le i)) 2) (sq_nonneg _)
  have hs0_pos : 0 < s 0 := hs0_eq ▸ norm_pos_iff.mpr hA
  have hnot_const : ∃ i : Fin n, s i ≠ s 0 := by
    by_contra hall; push Not at hall
    have hD_smul : D_mat = (s 0 : 𝕜) • 1 := by
      ext r c; by_cases hrc : r = c <;> simp [D_mat, hrc, hall]
    have hA_unit : IsNonzeroScalarUnitary 𝕜 A := by
      have hUV_mem : (U : Matrix (Fin n) (Fin n) 𝕜) * V ∈
          unitary (Matrix (Fin n) (Fin n) 𝕜) := Submonoid.mul_mem _ U.2 V.2
      rw [isNonzeroScalarUnitary_iff]
      refine ⟨(s 0 : 𝕜), ⟨(U : Matrix (Fin n) (Fin n) 𝕜) * V, hUV_mem⟩,
        by simp [hs0_pos.ne'], ?_⟩
      rw [hUV]
      change (U : Matrix (Fin n) (Fin n) 𝕜) * D_mat * V =
        (s 0 : 𝕜) • ((U : Matrix (Fin n) (Fin n) 𝕜) * V)
      rw [hD_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    exact hnot_top ((isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hA).mp hA_unit)
  obtain ⟨B_r, vk_r, hvk_unit, hBr_le, hBvk_unit, hBvk_orth, hBr_pos⟩ :=
    exists_real_test_matrix_not_rightSymmetric hs_anti hs_nonneg hs0_pos hnot_const
  let B : Matrix (Fin n) (Fin n) 𝕜 := B_r.map (algebraMap ℝ 𝕜)
  let vk : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i ↦ (vk_r i : 𝕜)
  have hvk_norm : ‖vk‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]; simpa [vk, RCLike.norm_ofReal, sq_abs] using hvk_unit
  have hBvk_norm : ‖Matrix.toEuclideanLin B vk‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hmv : ∀ i, (Matrix.toEuclideanLin B vk).ofLp i = ((B_r *ᵥ vk_r) i : 𝕜) := fun i ↦ by
      simp [B, vk, Matrix.mulVec, dotProduct, RCLike.algebraMap_eq_ofReal]
    simp_rw [hmv, RCLike.norm_ofReal, sq_abs]; simpa using hBvk_unit
  have hB_norm : ‖B‖ = 1 := by
    refine le_antisymm (map_real_matrix_norm_le_one_rclike hBr_le) ?_
    have hle : ‖Matrix.toEuclideanLin B vk‖ ≤ ‖B‖ * ‖vk‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm vk
    rwa [hBvk_norm, hvk_norm, mul_one] at hle
  have hB_orth_D : NormedSpace.IsBirkhoffOrthogonal 𝔽 B D_mat := by
    refine horth_of_inner B D_mat vk hvk_norm ?_ ?_
    · rw [mem_normAttainingSet_iff, hB_norm, hvk_norm, mul_one]; exact hBvk_norm
    · rw [PiLp.inner_apply]
      have hmv1 : ∀ i, (Matrix.toEuclideanLin B vk).ofLp i = ((B_r *ᵥ vk_r) i : 𝕜) := fun i ↦ by
        simp [B, vk, Matrix.mulVec, dotProduct, RCLike.algebraMap_eq_ofReal]
      have hmv2 : ∀ i, (Matrix.toEuclideanLin D_mat vk).ofLp i = ((s i * vk_r i : ℝ) : 𝕜) :=
        fun i ↦ by simp [D_mat, vk, Matrix.mulVec_diagonal]
      simp only [RCLike.inner_apply, hmv1, hmv2, RCLike.conj_ofReal]
      have hcast : ∑ i : Fin n, ((s i * vk_r i : ℝ) : 𝕜) * ((B_r *ᵥ vk_r) i : 𝕜) =
          ((∑ i : Fin n, (B_r *ᵥ vk_r) i * (s i * vk_r i) : ℝ) : 𝕜) := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcast, hBvk_orth, RCLike.ofReal_zero]
  obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
    hre_zero_of_orth D_mat B
      ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mp
        (Digraph.isRightSymmetricVertex_iff.mp hD_sym B
          ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := 𝔽) _ _).mpr hB_orth_D)))
  have hu_zero_off : ∀ i : Fin n, s i ≠ s 0 → u.ofLp i = 0 := by
    intro i hsi
    have hlt : s i < s 0 := lt_of_le_of_ne (hs_anti (Fin.zero_le i)) hsi
    have hdiff : ∑ j : Fin n, (s 0 ^ 2 - s j ^ 2) * ‖u.ofLp j‖ ^ 2 = 0 := by
      have h1 := mem_normAttainingSet_iff.mp hu_att
      rw [hD_norm, ← hs0_eq, hu_norm, mul_one] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      have hcoord : ∀ j : Fin n, ‖(Matrix.toEuclideanLin D_mat u).ofLp j‖ ^ 2 =
          s j ^ 2 * ‖u.ofLp j‖ ^ 2 := fun j ↦ by
        change ‖(D_mat *ᵥ u.ofLp) j‖ ^ 2 = _
        rw [Matrix.mulVec_diagonal, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg j),
          mul_pow]
      simp_rw [hcoord] at hsq
      have hu_sq : ∑ j : Fin n, ‖u.ofLp j‖ ^ 2 = 1 := by
        rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
      calc ∑ j : Fin n, (s 0 ^ 2 - s j ^ 2) * ‖u.ofLp j‖ ^ 2
          = s 0 ^ 2 * (∑ j : Fin n, ‖u.ofLp j‖ ^ 2) - ∑ j : Fin n, s j ^ 2 * ‖u.ofLp j‖ ^ 2 := by
            simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [hu_sq, mul_one, hsq, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (s 0 ^ 2 - s j ^ 2) * ‖u.ofLp j‖ ^ 2 := fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hs_nonneg j) (hs_anti (Fin.zero_le j)) 2))
        (sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i (Finset.mem_univ i)
    have hpos : 0 < s 0 ^ 2 - s i ^ 2 := by
      have : s i ^ 2 < s 0 ^ 2 := sq_lt_sq' (by linarith [hs_nonneg i]) hlt
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left hpos.ne'))
  let ur : Fin n → ℝ := fun i ↦ RCLike.re (u.ofLp i)
  let ui : Fin n → ℝ := fun i ↦ RCLike.im (u.ofLp i)
  have hur_off : ∀ i, s i ≠ s 0 → ur i = 0 := fun i hsi ↦ by simp [ur, hu_zero_off i hsi]
  have hui_off : ∀ i, s i ≠ s 0 → ui i = 0 := fun i hsi ↦ by simp [ui, hu_zero_off i hsi]
  have hre_inner : RCLike.re ⟪Matrix.toEuclideanLin D_mat u, Matrix.toEuclideanLin B u⟫_𝕜 =
      (∑ i : Fin n, s i * ur i * (B_r *ᵥ ur) i) +
      (∑ i : Fin n, s i * ui i * (B_r *ᵥ ui) i) := by
    rw [PiLp.inner_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDu : (Matrix.toEuclideanLin D_mat u).ofLp i = (s i : 𝕜) * u.ofLp i := by
      change (D_mat *ᵥ u.ofLp) i = _; simp [D_mat, Matrix.mulVec_diagonal]
    have hBu : (Matrix.toEuclideanLin B u).ofLp i =
        (((B_r *ᵥ ur) i : ℝ) : 𝕜) + (((B_r *ᵥ ui) i : ℝ) : 𝕜) * RCLike.I := by
      change ((B_r.map (algebraMap ℝ 𝕜)) *ᵥ u.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
      have hz_sum : ∑ j : Fin n, (B_r i j : 𝕜) * u.ofLp j =
          ∑ j : Fin n, ((B_r i j * ur j : ℝ) : 𝕜) +
            (∑ j : Fin n, ((B_r i j * ui j : ℝ) : 𝕜)) * (RCLike.I : 𝕜) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← RCLike.re_add_im (u.ofLp j)]
        push_cast; ring
      rw [hz_sum]; push_cast; rfl
    rw [RCLike.inner_apply, hDu, hBu]
    rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
    · have hui0 : ui i = 0 := rclike_im_eq_zero_of_I_zero hI (u.ofLp i)
      have hBu_im : (B_r *ᵥ ui) i = 0 := by
        have : ui = 0 := funext fun j ↦ rclike_im_eq_zero_of_I_zero hI (u.ofLp j)
        simp [this]
      have hu_re : u.ofLp i = (ur i : 𝕜) := by
        have := (RCLike.re_add_im (u.ofLp i)).symm; rwa [hI, mul_zero, add_zero] at this
      rw [hu_re, hI, mul_zero, add_zero, hui0, hBu_im]; simp; ring
    · conv_lhs => rw [← RCLike.re_add_im (u.ofLp i)]
      simp only [map_mul, map_add, RCLike.conj_ofReal, RCLike.conj_I]
      have hexp : (((B_r *ᵥ ur) i : 𝕜) + ((B_r *ᵥ ui) i : 𝕜) * RCLike.I) *
          ((s i : 𝕜) * ((ur i : 𝕜) + (ui i : 𝕜) * -RCLike.I)) =
          ((s i * ur i * (B_r *ᵥ ur) i + s i * ui i * (B_r *ᵥ ui) i : ℝ) : 𝕜) +
          ((s i * ur i * (B_r *ᵥ ui) i - s i * ui i * (B_r *ᵥ ur) i : ℝ) : 𝕜) * RCLike.I := by
        push_cast
        linear_combination -((s i : 𝕜) * (ui i : 𝕜) * ((B_r *ᵥ ui) i : 𝕜)) * hI
      rw [hexp, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, add_zero]
  have hsum_norm : (∑ i : Fin n, ur i ^ 2) + ∑ i : Fin n, ui i ^ 2 = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, ur i ^ 2 + ui i ^ 2 = ‖u.ofLp i‖ ^ 2 := fun i ↦ by
      rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; ring
    simp_rw [h1]; rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
  have hr_nonneg := (hBr_pos ur hur_off).1
  have hi_nonneg := (hBr_pos ui hui_off).1
  have hpos_sum : 0 < (∑ i : Fin n, s i * ur i * (B_r *ᵥ ur) i) +
      (∑ i : Fin n, s i * ui i * (B_r *ᵥ ui) i) := by
    by_cases hur0 : ∑ i : Fin n, ur i ^ 2 = 0
    · have hui1 : ∑ i : Fin n, ui i ^ 2 = 1 := by linarith
      exact add_pos_of_nonneg_of_pos hr_nonneg ((hBr_pos ui hui_off).2 hui1)
    · have hur_pos : 0 < ∑ i : Fin n, ur i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hur0)
      let cr : ℝ := (Real.sqrt (∑ i : Fin n, ur i ^ 2))⁻¹
      let wr : Fin n → ℝ := fun i ↦ cr * ur i
      have hwr_off : ∀ i, s i ≠ s 0 → wr i = 0 := fun i hsi ↦ by simp [wr, hur_off i hsi]
      have hwr_unit : ∑ i : Fin n, wr i ^ 2 = 1 := by
        have : ∑ i : Fin n, wr i ^ 2 = cr ^ 2 * ∑ i : Fin n, ur i ^ 2 := by
          simp only [wr, mul_pow, ← Finset.mul_sum]
        rw [this]; dsimp [cr]; rw [inv_pow, Real.sq_sqrt hur_pos.le, inv_mul_cancel₀ hur_pos.ne']
      have hwr_pos := (hBr_pos wr hwr_off).2 hwr_unit
      have hscale : ∑ i : Fin n, s i * wr i * (B_r *ᵥ wr) i =
          cr ^ 2 * ∑ i : Fin n, s i * ur i * (B_r *ᵥ ur) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : (B_r *ᵥ wr) i = cr * (B_r *ᵥ ur) i := by
          simp [wr, Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
        rw [this]; dsimp [wr]; ring
      rw [hscale] at hwr_pos
      exact add_pos_of_pos_of_nonneg (pos_of_mul_pos_right hwr_pos (sq_nonneg cr)) hi_nonneg
  linarith

private theorem isRightSymmetric_rclike_spatial_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ≠ 0) :
    (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex A ↔
      IsNonzeroScalarUnitary 𝕜 A := by
  rw [isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hA]
  refine ⟨normAttainingSubmodule_eq_top_of_rightSymmetric_rclike
      (fun c X Y ↦ ⟨(Matrix.mul_smul X c Y).symm, Matrix.smul_mul c X Y⟩)
      (fun X Y u hu hatt h0 ↦ (proposition_3_2_rclike X Y).mpr
        ⟨u, hu, hatt, by rw [matrixFunctional_apply]; exact h0⟩)
      (fun X Y hXY ↦ by
        obtain ⟨u, hu, hatt, h0⟩ := (proposition_3_2_rclike X Y).mp hXY
        rw [matrixFunctional_apply] at h0
        exact ⟨u, hu, hatt, by simp [h0]⟩) hA,
    fun htop ↦ Digraph.isRightSymmetricVertex_iff.mpr fun B hBA ↦ ?_⟩
  rw [NormedSpace.spatialOrthoDigraph_adj] at hBA ⊢
  rcases eq_or_ne B 0 with rfl | _
  · simp
  · obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_rclike B A).mp hBA
    rw [proposition_3_2_rclike A B]
    refine ⟨u, hu_norm, by rw [← coe_normAttainingSubmodule, htop]; trivial, ?_⟩
    rw [matrixFunctional_apply] at hker ⊢
    have := congrArg (starRingEnd 𝕜) hker
    rwa [inner_conj_symm, map_zero] at this

private theorem isRightSymmetric_complex_real_spatial_iff {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsRightSymmetricVertex A ↔
      IsNonzeroScalarUnitary ℝ A := by
  rw [isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top hA]
  refine ⟨normAttainingSubmodule_eq_top_of_rightSymmetric_rclike
      (fun r X Y ↦ by
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact ⟨(Matrix.mul_smul X (r : ℂ) Y).symm, Matrix.smul_mul (r : ℂ) X Y⟩)
      (fun X Y u hu hatt h0 ↦ (proposition_3_2_complex_real X Y).mpr
        ⟨u, hu, hatt, by rw [complexMatrixRealFunctional_apply, h0]; rfl⟩)
      (fun X Y hXY ↦ by
        obtain ⟨u, hu, hatt, h0⟩ := (proposition_3_2_complex_real X Y).mp hXY
        rw [complexMatrixRealFunctional_apply] at h0
        exact ⟨u, hu, hatt, h0⟩) hA,
    fun htop ↦ Digraph.isRightSymmetricVertex_iff.mpr fun B hBA ↦ ?_⟩
  rw [NormedSpace.spatialOrthoDigraph_adj] at hBA ⊢
  rcases eq_or_ne B 0 with rfl | _
  · simp
  · obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_complex_real B A).mp hBA
    rw [proposition_3_2_complex_real A B]
    refine ⟨u, hu_norm, by rw [← coe_normAttainingSubmodule, htop]; trivial, ?_⟩
    rw [complexMatrixRealFunctional_apply] at hker ⊢
    rw [← Complex.conj_re, inner_conj_symm]; exact hker

end RCLikeRightSymmetric

section QuatRightSymmetric

open scoped Matrix.Norms.QuatL2Operator

private theorem isRightSymmetric_quat_spatial_iff {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : A ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsRightSymmetricVertex A ↔
      IsNonzeroScalarUnitary ℝ A := by
  rw [isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top hA]
  constructor
  · intro hsym
    by_contra hnot_top
    obtain ⟨U, V, s, hs_anti, hs_nonneg, hSVD⟩ :=
      Matrix.exists_unitary_mul_diagonal_mul_conjTranspose_unitary_quaternion A
    let e := unitaryBiMulLinearIsometryQuat (star U) (star V)
    let D_mat : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ (s i : ℍ[ℝ])
    have hD_eq : e A = D_mat := by
      change U.1ᴴ * A * (V.1ᴴ)ᴴ = D_mat
      rw [Matrix.conjTranspose_conjTranspose, hSVD]
      have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
      have hVV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
      calc U.1ᴴ * (U.1 * D_mat * V.1ᴴ) * V.1
          = (U.1ᴴ * U.1) * D_mat * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
        _ = D_mat := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
    have hD_sym : (NormedSpace.spatialOrthoDigraph ℝ
        (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsRightSymmetricVertex D_mat := by
      rw [← hD_eq, ← e.toSpatialOrthoDigraphIso_apply]
      exact (e.toSpatialOrthoDigraphIso.isRightSymmetricVertex_iff A).mpr hsym
    have hs0_eq : s 0 = ‖A‖ :=
      (Matrix.quatL2OpNorm_eq_svd_zero (U := U) (V := star V) hs_anti hs_nonneg hSVD).symm
    have hD_norm : ‖D_mat‖ = s 0 := by rw [← hD_eq, e.norm_map, hs0_eq]
    have hs0_pos : 0 < s 0 := hs0_eq ▸ norm_pos_iff.mpr hA
    have hnot_const : ∃ i : Fin n, s i ≠ s 0 := by
      by_contra hall; push Not at hall
      have hD_smul : D_mat = s 0 • 1 := Matrix.ext fun r c ↦ by
        by_cases hrc : r = c <;> simp [D_mat, hrc, hall, Algebra.smul_def]
      have hA_unit : IsNonzeroScalarUnitary ℝ A := by
        rw [isNonzeroScalarUnitary_iff]
        refine ⟨s 0, U * star V, hs0_pos.ne', ?_⟩
        rw [hSVD]
        change U.1 * D_mat * V.1ᴴ = s 0 • (U.1 * V.1ᴴ)
        rw [hD_smul]
        exact Matrix.ext fun r c ↦ by
          simp [Matrix.mul_apply, Finset.smul_sum]
      exact hnot_top
        ((isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top hA).mp hA_unit)
    obtain ⟨B_r, vk_r, hvk_unit, hBr_le, hBvk_unit, hBvk_orth, hBr_pos⟩ :=
      exists_real_test_matrix_not_rightSymmetric hs_anti hs_nonneg hs0_pos hnot_const
    let B : Matrix (Fin n) (Fin n) ℍ[ℝ] := B_r.map (algebraMap ℝ ℍ[ℝ])
    let vk : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 fun i ↦ (vk_r i : ℍ[ℝ])
    have hvk_norm : ‖vk‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [vk, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs] using hvk_unit
    have hBvk_norm : ‖WithLp.toLp 2 (B *ᵥ vk.ofLp)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, map_real_matrix_quat_mulVec_norm_sq]
      have hre : (fun j : Fin n ↦ (vk.ofLp j).re) = vk_r := funext fun j ↦ by simp [vk]
      have hiI : (fun j : Fin n ↦ (vk.ofLp j).imI) = 0 := funext fun j ↦ by simp [vk]
      have hiJ : (fun j : Fin n ↦ (vk.ofLp j).imJ) = 0 := funext fun j ↦ by simp [vk]
      have hiK : (fun j : Fin n ↦ (vk.ofLp j).imK) = 0 := funext fun j ↦ by simp [vk]
      rw [hre, hiI, hiJ, hiK, Matrix.mulVec_zero]; simp [hBvk_unit]
    have hB_norm : ‖B‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.quatL2OpNorm_le_iff B zero_le_one]
        intro x hx
        refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, map_real_matrix_quat_mulVec_norm_sq]
        have hsum_x : (∑ j : Fin n, (x.ofLp j).re ^ 2) + (∑ j : Fin n, (x.ofLp j).imI ^ 2) +
            (∑ j : Fin n, (x.ofLp j).imJ ^ 2) + (∑ j : Fin n, (x.ofLp j).imK ^ 2) = 1 := by
          have hx1 : ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 = 1 := by
            rw [← PiLp.norm_sq_eq_of_L2, hx, one_pow]
          refine Eq.trans ?_ hx1
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        linarith [hBr_le fun j ↦ (x.ofLp j).re, hBr_le fun j ↦ (x.ofLp j).imI,
          hBr_le fun j ↦ (x.ofLp j).imJ, hBr_le fun j ↦ (x.ofLp j).imK]
      · have hle := Matrix.quatL2OpNorm_mulVec B vk
        rwa [hBvk_norm, hvk_norm, mul_one] at hle
    have hB_orth_D : NormedSpace.IsBirkhoffOrthogonal ℝ B D_mat := by
      rw [proposition_3_2_quat B D_mat]
      refine ⟨vk, hvk_norm, ?_, ?_⟩
      · rw [mem_quatNormAttainingSet_iff, hB_norm, hvk_norm, mul_one]; exact hBvk_norm
      · rw [quatMatrixRealFunctional_apply]
        have hmv1 : ∀ i, (B *ᵥ vk.ofLp) i = ((B_r *ᵥ vk_r) i : ℍ[ℝ]) := fun i ↦ by
          ext <;> simp [B, vk, Matrix.mulVec, dotProduct, quat_re_sum, quat_imI_sum,
            quat_imJ_sum, quat_imK_sum]
        have hmv2 : ∀ i, (D_mat *ᵥ vk.ofLp) i = ((s i * vk_r i : ℝ) : ℍ[ℝ]) := fun i ↦ by
          simp [D_mat, vk, Matrix.mulVec_diagonal]
        simp only [dotProduct, Pi.star_apply, hmv1, hmv2, quat_re_sum]
        have hsum_eq : ∑ i : Fin n, (star ((B_r *ᵥ vk_r) i : ℍ[ℝ]) *
            ((s i * vk_r i : ℝ) : ℍ[ℝ])).re =
            ∑ i : Fin n, (B_r *ᵥ vk_r) i * (s i * vk_r i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp
        rw [hsum_eq, hBvk_orth]
    obtain ⟨u, hu_norm, hu_att, hu_ker⟩ :=
      (proposition_3_2_quat D_mat B).mp
        ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mp
          (Digraph.isRightSymmetricVertex_iff.mp hD_sym B
            ((NormedSpace.spatialOrthoDigraph_adj (𝕜 := ℝ) _ _).mpr hB_orth_D)))
    have hu_zero_off : ∀ i : Fin n, s i ≠ s 0 → u.ofLp i = 0 := by
      intro i hsi
      have hSVD_D : D_mat = (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).1 * D_mat *
          (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).1ᴴ := by simp
      have hzero := (mem_quatNormAttainingSet_iff_svd hs_nonneg hSVD_D u).mp hu_att i
        (hD_norm.symm ▸ hsi)
      simpa [Submonoid.coe_one, dotProduct, Matrix.col_apply, Matrix.one_apply, apply_ite star]
        using hzero
    let c0 : Fin n → ℝ := fun i ↦ (u.ofLp i).re
    let c1 : Fin n → ℝ := fun i ↦ (u.ofLp i).imI
    let c2 : Fin n → ℝ := fun i ↦ (u.ofLp i).imJ
    let c3 : Fin n → ℝ := fun i ↦ (u.ofLp i).imK
    have hc0_off : ∀ i, s i ≠ s 0 → c0 i = 0 := fun i hsi ↦ by simp [c0, hu_zero_off i hsi]
    have hc1_off : ∀ i, s i ≠ s 0 → c1 i = 0 := fun i hsi ↦ by simp [c1, hu_zero_off i hsi]
    have hc2_off : ∀ i, s i ≠ s 0 → c2 i = 0 := fun i hsi ↦ by simp [c2, hu_zero_off i hsi]
    have hc3_off : ∀ i, s i ≠ s 0 → c3 i = 0 := fun i hsi ↦ by simp [c3, hu_zero_off i hsi]
    have hre_inner : quatMatrixRealFunctional u (WithLp.toLp 2 (D_mat *ᵥ u.ofLp)) B =
        (∑ i : Fin n, s i * c0 i * (B_r *ᵥ c0) i) +
        (∑ i : Fin n, s i * c1 i * (B_r *ᵥ c1) i) +
        (∑ i : Fin n, s i * c2 i * (B_r *ᵥ c2) i) +
        (∑ i : Fin n, s i * c3 i * (B_r *ᵥ c3) i) := by
      rw [quatMatrixRealFunctional_apply]
      simp only [dotProduct, Pi.star_apply, quat_re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hDu : (D_mat *ᵥ u.ofLp) i = (s i : ℍ[ℝ]) * u.ofLp i := by
        simp [D_mat, Matrix.mulVec_diagonal]
      have hBu : (B *ᵥ u.ofLp) i =
          ⟨(B_r *ᵥ c0) i, (B_r *ᵥ c1) i, (B_r *ᵥ c2) i, (B_r *ᵥ c3) i⟩ := by
        ext <;> simp [B, c0, c1, c2, c3, Matrix.mulVec, dotProduct, quat_re_sum,
          quat_imI_sum, quat_imJ_sum, quat_imK_sum]
      rw [hDu, hBu]
      simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
      dsimp [c0, c1, c2, c3]; ring
    have hnorm_sum : (∑ i : Fin n, c0 i ^ 2) + (∑ i : Fin n, c1 i ^ 2) +
        (∑ i : Fin n, c2 i ^ 2) + (∑ i : Fin n, c3 i ^ 2) = 1 := by
      have hu1 : ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
      refine Eq.trans ?_ hu1
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have hpos_of_nz : ∀ (w : Fin n → ℝ), (∀ i, s i ≠ s 0 → w i = 0) →
        ∑ i : Fin n, w i ^ 2 ≠ 0 → 0 < ∑ i : Fin n, s i * w i * (B_r *ᵥ w) i := by
      intro w hw_off hw_nz
      have hw_pos : 0 < ∑ i : Fin n, w i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hw_nz)
      let cr : ℝ := (Real.sqrt (∑ i : Fin n, w i ^ 2))⁻¹
      let wn : Fin n → ℝ := fun i ↦ cr * w i
      have hwn_off : ∀ i, s i ≠ s 0 → wn i = 0 := fun i hsi ↦ by simp [wn, hw_off i hsi]
      have hwn_unit : ∑ i : Fin n, wn i ^ 2 = 1 := by
        have : ∑ i : Fin n, wn i ^ 2 = cr ^ 2 * ∑ i : Fin n, w i ^ 2 := by
          simp only [wn, mul_pow, ← Finset.mul_sum]
        rw [this]; dsimp [cr]; rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      have hwn_pos := (hBr_pos wn hwn_off).2 hwn_unit
      have hscale : ∑ i : Fin n, s i * wn i * (B_r *ᵥ wn) i =
          cr ^ 2 * ∑ i : Fin n, s i * w i * (B_r *ᵥ w) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have : (B_r *ᵥ wn) i = cr * (B_r *ᵥ w) i := by
          simp [wn, Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
        rw [this]; dsimp [wn]; ring
      rw [hscale] at hwn_pos
      exact pos_of_mul_pos_right hwn_pos (sq_nonneg cr)
    have h0_nn := (hBr_pos c0 hc0_off).1
    have h1_nn := (hBr_pos c1 hc1_off).1
    have h2_nn := (hBr_pos c2 hc2_off).1
    have h3_nn := (hBr_pos c3 hc3_off).1
    by_cases hz0 : ∑ i : Fin n, c0 i ^ 2 ≠ 0
    · linarith [hpos_of_nz c0 hc0_off hz0]
    · push Not at hz0
      by_cases hz1 : ∑ i : Fin n, c1 i ^ 2 ≠ 0
      · linarith [hpos_of_nz c1 hc1_off hz1]
      · push Not at hz1
        by_cases hz2 : ∑ i : Fin n, c2 i ^ 2 ≠ 0
        · linarith [hpos_of_nz c2 hc2_off hz2]
        · push Not at hz2
          have hz3 : ∑ i : Fin n, c3 i ^ 2 ≠ 0 := by linarith
          linarith [hpos_of_nz c3 hc3_off hz3]
  · intro htop
    rw [Digraph.isRightSymmetricVertex_iff]
    intro B hBA
    rw [NormedSpace.spatialOrthoDigraph_adj] at hBA ⊢
    rcases eq_or_ne B 0 with rfl | _
    · simp
    · obtain ⟨u, hu_norm, _, hker⟩ := (proposition_3_2_quat B A).mp hBA
      rw [proposition_3_2_quat A B]
      refine ⟨u, hu_norm, by rw [← coe_quatNormAttainingRightSubmodule, htop]; trivial, ?_⟩
      rw [quatMatrixRealFunctional_eq_inner] at hker ⊢
      rw [real_inner_comm]; exact hker

end QuatRightSymmetric

end RightSymmetricSpatial

/-! ### Section 4: Exported Lemma 3.7 across `Γ₀`, `Γ`, `Γ̂₀` -/

section ExportedLemma37

private theorem lemma_3_7_tfae_abstract {V : Type*} {D : Digraph V} {n : ℕ}
    (hext : ∀ {C₀ : Set V}, D.IsOrthoChain C₀ → ∃ C, C₀ ⊆ C ∧ D.IsMaximalOrthoChain C)
    (hmax_card : ∀ {C : Set V}, D.IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n)
    (hrsym_iff_max : ∀ {v : V}, ¬ D.Adj v v →
      (D.IsRightSymmetricVertex v ↔
        ∀ z : V, ¬ D.Adj z z → ¬ D.outNeighborSet v ⊂ D.outNeighborSet z))
    (IsUnitRep : V → Prop)
    (hunit_iff_rsym : ∀ {v : V}, ¬ D.Adj v v → (D.IsRightSymmetricVertex v ↔ IsUnitRep v))
    {v : V} (hv : ¬ D.Adj v v) :
    List.TFAE
      [∃ C : Set V, D.IsMaximalOrthoChain C ∧ v ∈ C ∧
          ∀ x ∈ C, x ≠ v → D.outNeighborSet x ⊂ D.outNeighborSet v,
       ∀ z : V, ¬ D.Adj z z → ¬ D.outNeighborSet v ⊂ D.outNeighborSet z,
       D.IsRightSymmetricVertex v,
       IsUnitRep v] := by
  tfae_have 1 → 2 := fun ⟨C, hC, hvC, hlast⟩ z hz ↦
    hC.not_outNeighborSet_ssubset_of_not_adj_self
      (fun x hx ↦ (eq_or_ne x v).elim (fun h ↦ h ▸ Set.Subset.rfl) fun h ↦ (hlast x hx h).subset)
      hz
  tfae_have 2 → 1 := fun hmax_out ↦ by
    obtain ⟨C, hv_sub, hC⟩ := hext ((D.isOrthoChain_singleton v).mpr hv)
    have hvC : v ∈ C := hv_sub (Set.mem_singleton v)
    obtain ⟨hfin, _⟩ := hmax_card hC
    obtain ⟨m, hmC, hmlast, _⟩ := hC.exists_mem_maximal_outNeighborSet hfin ⟨v, hvC⟩
    have hvm : v = m := by
      by_contra hne_vm
      exact hmax_out m (hC.isOrthoChain.not_adj_self hmC) (hmlast v hvC hne_vm)
    subst hvm
    exact ⟨C, hC, hvC, hmlast⟩
  tfae_have 3 ↔ 2 := hrsym_iff_max hv
  tfae_have 3 ↔ 4 := hunit_iff_rsym hv
  tfae_finish

private theorem lemma_3_7_projective_and_reduced_of_spatial {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] [NormSMulClass 𝔽 E]
    {n : ℕ}
    (hext_proj : ∀ {C₀ : Set (ℙ 𝔽 E)},
      (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧ (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsMaximalOrthoChain C)
    (hcard_proj : ∀ {C : Set (ℙ 𝔽 E)},
      (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n)
    (hext_red : ∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧ (NormedSpace.reducedOrthoDigraph 𝔽 E).IsMaximalOrthoChain C)
    (hcard_red : ∀ {C : Set (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝔽 E).IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n)
    (IsUnitElem : E → Prop)
    (hunit_inv : ∀ {X Y : E}, X ≠ 0 → Y ≠ 0 →
      (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet X =
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Y →
      IsUnitElem Y → IsUnitElem X)
    (hsp : ∀ {A : E}, A ≠ 0 →
      List.TFAE
        [∃ C, (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C ∧ A ∈ C ∧
            ∀ X ∈ C, X ≠ A →
              (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet X ⊂
                (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A,
         ∀ Z : E, Z ≠ 0 →
            ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A ⊂
                (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z,
         (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex A,
         IsUnitElem A]) :
    (∀ p : ℙ 𝔽 E,
      List.TFAE
        [∃ C, (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsMaximalOrthoChain C ∧ p ∈ C ∧
            ∀ q ∈ C, q ≠ p →
              (NormedSpace.projectiveOrthoDigraph 𝔽 E).outNeighborSet q ⊂
                (NormedSpace.projectiveOrthoDigraph 𝔽 E).outNeighborSet p,
         ∀ z : ℙ 𝔽 E,
            ¬ (NormedSpace.projectiveOrthoDigraph 𝔽 E).outNeighborSet p ⊂
                (NormedSpace.projectiveOrthoDigraph 𝔽 E).outNeighborSet z,
         (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsRightSymmetricVertex p,
         ∀ X : E, (hX : X ≠ 0) → Projectivization.mk 𝔽 X hX = p → IsUnitElem X]) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph 𝔽 E).Adj q q →
      List.TFAE
        [∃ C, (NormedSpace.reducedOrthoDigraph 𝔽 E).IsMaximalOrthoChain C ∧ q ∈ C ∧
            ∀ r ∈ C, r ≠ q →
              (NormedSpace.reducedOrthoDigraph 𝔽 E).outNeighborSet r ⊂
                (NormedSpace.reducedOrthoDigraph 𝔽 E).outNeighborSet q,
         ∀ z, ¬ (NormedSpace.reducedOrthoDigraph 𝔽 E).Adj z z →
            ¬ (NormedSpace.reducedOrthoDigraph 𝔽 E).outNeighborSet q ⊂
                (NormedSpace.reducedOrthoDigraph 𝔽 E).outNeighborSet z,
         (NormedSpace.reducedOrthoDigraph 𝔽 E).IsRightSymmetricVertex q,
         ∀ X : E, ⟦X⟧ = q → IsUnitElem X]) := by
  constructor
  · intro p
    have ht := lemma_3_7_tfae_abstract hext_proj hcard_proj
      (fun {v} _ ↦ by
        have h21 : (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex v.rep ↔
            ∀ Z : E, Z ≠ 0 →
              ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet v.rep ⊂
                  (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z :=
          (hsp v.rep_ne_zero).out 3 2
        conv_lhs => rw [← Projectivization.mk_rep v]
        rw [isRightSymmetric_projective_mk_iff v.rep_ne_zero, h21]
        refine ⟨fun h z _ ↦ ?_, fun h Z hZ ↦ ?_⟩
        · rw [← Projectivization.mk_rep v, ← Projectivization.mk_rep z,
            NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff]
          exact h z.rep z.rep_ne_zero
        · have := h (Projectivization.mk 𝔽 Z hZ) (NormedSpace.projectiveOrthoDigraph_adj_self _)
          rwa [← Projectivization.mk_rep v,
            NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff] at this)
      (fun v ↦ ∀ X : E, (hX : X ≠ 0) → Projectivization.mk 𝔽 X hX = v → IsUnitElem X)
      (fun {v} _ ↦ by
        have h23 : (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex v.rep ↔
            IsUnitElem v.rep := (hsp v.rep_ne_zero).out 3 4
        conv_lhs => rw [← Projectivization.mk_rep v]
        rw [isRightSymmetric_projective_mk_iff v.rep_ne_zero, h23]
        refine ⟨fun hrep X hX hmk ↦ hunit_inv hX v.rep_ne_zero ?_ hrep,
          fun hall ↦ hall v.rep v.rep_ne_zero (Projectivization.mk_rep v)⟩
        rw [← NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff hX v.rep_ne_zero,
          hmk, Projectivization.mk_rep])
      (NormedSpace.projectiveOrthoDigraph_adj_self p)
    simpa only [NormedSpace.projectiveOrthoDigraph_adj_self, not_false_eq_true, forall_const]
      using ht
  · intro q hq_loop
    exact lemma_3_7_tfae_abstract hext_red hcard_red
      (fun {v} hv_loop ↦ by
        have hv : v.out ≠ 0 := by
          rw [← Quotient.out_eq v, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hv_loop
          exact hv_loop
        have h21 : (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex v.out ↔
            ∀ Z : E, Z ≠ 0 →
              ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet v.out ⊂
                  (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z :=
          (hsp hv).out 3 2
        conv_lhs => rw [← Quotient.out_eq v]
        rw [isRightSymmetric_reduced_mk_iff, h21]
        refine ⟨fun h z hz_loop ↦ ?_, fun h Z hZ ↦ ?_⟩
        · have hz : z.out ≠ 0 := by
            rw [← Quotient.out_eq z, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hz_loop
            exact hz_loop
          rw [← Quotient.out_eq v, ← Quotient.out_eq z,
            NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff]
          exact h z.out hz
        · have := h ⟦Z⟧ ((NormedSpace.reducedOrthoDigraph_adj_self_mk_iff Z).not.mpr hZ)
          rwa [← Quotient.out_eq v,
            NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff] at this)
      (fun v ↦ ∀ X : E, ⟦X⟧ = v → IsUnitElem X)
      (fun {v} hv_loop ↦ by
        have hv : v.out ≠ 0 := by
          rw [← Quotient.out_eq v, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hv_loop
          exact hv_loop
        have h23 : (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex v.out ↔
            IsUnitElem v.out := (hsp hv).out 3 4
        conv_lhs => rw [← Quotient.out_eq v]
        rw [isRightSymmetric_reduced_mk_iff, h23]
        refine ⟨fun hrep X hmk ↦ ?_, fun hall ↦ hall v.out (Quotient.out_eq v)⟩
        have hX : X ≠ 0 := fun h0 ↦ hv_loop (by rw [← hmk, h0]; simp)
        refine hunit_inv hX hv ?_ hrep
        rw [← NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff, hmk, Quotient.out_eq])
      hq_loop

private theorem lemma_3_7_spatial_of_subspace {𝔽 E K W : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E]
    [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {n : ℕ} [NeZero n]
    (hW : Module.finrank K W = n)
    (hext : ∀ {C₀ : Set E},
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧ (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C)
    (hcard : ∀ {C : Set E},
      (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n)
    (M₀ : E → Submodule K W)
    (hdims : ∀ {m : ℕ} (f : Fin m → E), (∀ i, f i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (f i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (f j)) →
      m = n → ∀ i : Fin m, Module.finrank K (M₀ (f i)) = i.1 + 1)
    (hssub_lt : ∀ {X Z : E}, X ≠ 0 → Z ≠ 0 →
      (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet X ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z → M₀ X < M₀ Z)
    (IsUnitElem : E → Prop)
    (hrsym_iff : ∀ {X : E}, X ≠ 0 →
      ((NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex X ↔ IsUnitElem X))
    (hunit_iff_top : ∀ {X : E}, X ≠ 0 → (IsUnitElem X ↔ M₀ X = ⊤))
    {A : E} (hA : A ≠ 0) :
    List.TFAE
      [∃ C, (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C ∧ A ∈ C ∧
          ∀ X ∈ C, X ≠ A →
            (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet X ⊂
              (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A,
       ∀ Z : E, Z ≠ 0 →
          ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet A ⊂
              (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z,
       (NormedSpace.spatialOrthoDigraph 𝔽 E).IsRightSymmetricVertex A,
       IsUnitElem A] := by
  have hloop : ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).Adj A A :=
    (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := 𝔽) A).not.mpr hA
  have hmax_iff_top : ∀ {X : E} (hX : X ≠ 0),
      (∀ Z : E, Z ≠ 0 →
        ¬ (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet X ⊂
            (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z) ↔
      M₀ X = ⊤ := by
    intro X hX
    constructor
    · intro hmax
      obtain ⟨C, hX_sub, hC⟩ := hext
        (((NormedSpace.spatialOrthoDigraph 𝔽 E).isOrthoChain_singleton X).mpr
          ((NormedSpace.spatialOrthoDigraph_adj_self_iff X).not.mpr hX))
      obtain ⟨hfin, hc_eq⟩ := hcard hC
      obtain ⟨f, _, hf_range, hf_mono⟩ := hC.isOrthoChain.strictMono_fin hfin
      have hf_ne : ∀ i, f i ≠ 0 := fun i ↦ (NormedSpace.spatialOrthoDigraph_adj_self_iff _).not.mp
        (hC.isOrthoChain.not_adj_self (hf_range ▸ ⟨i, rfl⟩))
      have hd := hdims f hf_ne hf_mono hc_eq
      let last : Fin C.ncard := ⟨C.ncard - 1, Nat.sub_lt (hc_eq ▸ NeZero.pos n) Nat.one_pos⟩
      obtain ⟨iX, rfl⟩ := hf_range ▸ hX_sub (Set.mem_singleton X)
      have hiX_eq : iX = last := by
        by_contra hne
        exact hmax (f last) (hf_ne last)
          (hf_mono iX last (lt_of_le_of_ne (Nat.le_pred_of_lt iX.2) hne))
      subst hiX_eq
      have hfr : Module.finrank K (M₀ (f last)) = Module.finrank K W := by
        have hn_pos : 0 < n := NeZero.pos n
        rw [hd last, hW]
        change C.ncard - 1 + 1 = n
        omega
      exact Submodule.eq_top_of_finrank_eq hfr
    · intro htop Z hZ hss
      have hlt := hssub_lt hX hZ hss
      rw [htop] at hlt
      exact not_top_lt hlt
  have h := lemma_3_7_tfae_abstract (D := NormedSpace.spatialOrthoDigraph 𝔽 E) (n := n)
    hext hcard
    (fun {X} hXl ↦ by
      have hX : X ≠ 0 := (NormedSpace.spatialOrthoDigraph_adj_self_iff X).not.mp hXl
      simp_rw [NormedSpace.spatialOrthoDigraph_adj_self_iff]
      rw [hrsym_iff hX, hunit_iff_top hX, hmax_iff_top hX])
    IsUnitElem
    (fun {X} hXl ↦ hrsym_iff ((NormedSpace.spatialOrthoDigraph_adj_self_iff X).not.mp hXl))
    hloop
  simpa only [NormedSpace.spatialOrthoDigraph_adj_self_iff] using h

section ExportedRCLike

open scoped Matrix.Norms.L2Operator

/-- **Lemma 3.7** for `M_n(𝕜)` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) in the
spatial ortho-digraph `Γ₀`. -/
theorem lemma_3_7_rclike_spatial {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ≠ 0) :
    List.TFAE
      [∃ C, (NormedSpace.spatialOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C ∧ A ∈ C ∧
          ∀ X ∈ C, X ≠ A →
            (NormedSpace.spatialOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet X ⊂
            (NormedSpace.spatialOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A,
       ∀ Z : Matrix (Fin n) (Fin n) 𝕜, Z ≠ 0 →
          ¬ (NormedSpace.spatialOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet A ⊂
            (NormedSpace.spatialOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z,
       (NormedSpace.spatialOrthoDigraph 𝕜
          (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex A,
       IsNonzeroScalarUnitary 𝕜 A] :=
  lemma_3_7_spatial_of_subspace (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))
    (corollary_3_6_rclike (𝕜 := 𝕜) n).1
    (corollary_3_6_rclike (𝕜 := 𝕜) n).2.1
    normAttainingSubmodule
    (fun f hf hmono hc ↦ (lemma_3_5_rclike f hf hmono).2 hc)
    ssubset_normAttainingSubmodule_of_rclike
    (IsNonzeroScalarUnitary 𝕜)
    isRightSymmetric_rclike_spatial_iff
    isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top
    hA

/-- **Lemma 3.7** for `M_n(𝕜)` over `[RCLike 𝕜]` in `Γ` and `Γ̂₀`. -/
theorem lemma_3_7_rclike_projective_and_reduced {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] :
    (∀ p : ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜),
      List.TFAE
        [∃ C, (NormedSpace.projectiveOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C ∧ p ∈ C ∧
            ∀ q ∈ C, q ≠ p →
              (NormedSpace.projectiveOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet q ⊂
              (NormedSpace.projectiveOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet p,
         ∀ z : ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜),
            ¬ (NormedSpace.projectiveOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet p ⊂
              (NormedSpace.projectiveOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet z,
         (NormedSpace.projectiveOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex p,
         ∀ X : Matrix (Fin n) (Fin n) 𝕜, (hX : X ≠ 0) →
            Projectivization.mk 𝕜 X hX = p → IsNonzeroScalarUnitary 𝕜 X]) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).Adj q q →
      List.TFAE
        [∃ C, (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C ∧ q ∈ C ∧
            ∀ r ∈ C, r ≠ q →
              (NormedSpace.reducedOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet r ⊂
              (NormedSpace.reducedOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet q,
         ∀ z, ¬ (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).Adj z z →
            ¬ (NormedSpace.reducedOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet q ⊂
              (NormedSpace.reducedOrthoDigraph 𝕜
                (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet z,
         (NormedSpace.reducedOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).IsRightSymmetricVertex q,
         ∀ X : Matrix (Fin n) (Fin n) 𝕜, ⟦X⟧ = q → IsNonzeroScalarUnitary 𝕜 X]) :=
  lemma_3_7_projective_and_reduced_of_spatial
    (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := 𝕜) n).1
    (corollary_3_6_rclike (𝕜 := 𝕜) n).2.2.1
    (exists_maximalOrthoChain_projective_and_reduced_rclike (𝕜 := 𝕜) n).2
    (corollary_3_6_rclike (𝕜 := 𝕜) n).2.2.2
    (IsNonzeroScalarUnitary 𝕜)
    (fun {X Y} hX hY heq hY_u ↦ by
      have hM_set := ((corollary_3_4_rclike_spatial hX hY).mp heq).1
      rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule] at hM_set
      have hM_eq := SetLike.coe_injective hM_set
      rwa [isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hX, hM_eq,
        ← isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hY])
    lemma_3_7_rclike_spatial

/-- **Lemma 3.7** for `M_n(ℂ)` viewed over `ℝ` in `Γ₀`. -/
theorem lemma_3_7_complex_real_spatial {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) :
    List.TFAE
      [∃ C, (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C ∧ A ∈ C ∧
          ∀ X ∈ C, X ≠ A →
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet X ⊂
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A,
       ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z ≠ 0 →
          ¬ (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet A ⊂
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet Z,
       (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℂ)).IsRightSymmetricVertex A,
       IsNonzeroScalarUnitary ℝ A] :=
  lemma_3_7_spatial_of_subspace (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n))
    (corollary_3_6_complex_real n).1
    (corollary_3_6_complex_real n).2.1
    normAttainingSubmodule
    (fun f hf hmono hc ↦ (lemma_3_5_complex_real f hf hmono).2 hc)
    ssubset_normAttainingSubmodule_of_complex_real
    (IsNonzeroScalarUnitary ℝ)
    isRightSymmetric_complex_real_spatial_iff
    isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top
    hA

/-- **Lemma 3.7** for `M_n(ℂ)` viewed over `ℝ` in `Γ` and `Γ̂₀`. -/
theorem lemma_3_7_complex_real_projective_and_reduced {n : ℕ} [NeZero n] :
    (∀ p : ℙ ℝ (Matrix (Fin n) (Fin n) ℂ),
      List.TFAE
        [∃ C, (NormedSpace.projectiveOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C ∧ p ∈ C ∧
            ∀ q ∈ C, q ≠ p →
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet q ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet p,
         ∀ z : ℙ ℝ (Matrix (Fin n) (Fin n) ℂ),
            ¬ (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet p ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet z,
         (NormedSpace.projectiveOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).IsRightSymmetricVertex p,
         ∀ X : Matrix (Fin n) (Fin n) ℂ, (hX : X ≠ 0) →
            Projectivization.mk ℝ X hX = p → IsNonzeroScalarUnitary ℝ X]) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).Adj q q →
      List.TFAE
        [∃ C, (NormedSpace.reducedOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C ∧ q ∈ C ∧
            ∀ r ∈ C, r ≠ q →
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet r ⊂
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet q,
         ∀ z, ¬ (NormedSpace.reducedOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℂ)).Adj z z →
            ¬ (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet q ⊂
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet z,
         (NormedSpace.reducedOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).IsRightSymmetricVertex q,
         ∀ X : Matrix (Fin n) (Fin n) ℂ, ⟦X⟧ = q → IsNonzeroScalarUnitary ℝ X]) :=
  lemma_3_7_projective_and_reduced_of_spatial
    (exists_maximalOrthoChain_projective_and_reduced_complex_real n).1
    (corollary_3_6_complex_real n).2.2.1
    (exists_maximalOrthoChain_projective_and_reduced_complex_real n).2
    (corollary_3_6_complex_real n).2.2.2
    (IsNonzeroScalarUnitary ℝ)
    (fun {X Y} hX hY heq hY_u ↦ by
      have hM_set := ((corollary_3_4_complex_real_spatial hX hY).mp heq).1
      rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule] at hM_set
      have hM_eq := SetLike.coe_injective hM_set
      rwa [isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top hX, hM_eq,
        ← isNonzeroScalarUnitary_complex_real_iff_normAttainingSubmodule_eq_top hY])
    lemma_3_7_complex_real_spatial

end ExportedRCLike

section ExportedQuat

open scoped Matrix.Norms.QuatL2Operator

/-- **Lemma 3.7** for `M_n(ℍ)` over `ℝ` in `Γ₀`. -/
theorem lemma_3_7_quat_spatial {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : A ≠ 0) :
    List.TFAE
      [∃ C, (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C ∧ A ∈ C ∧
          ∀ X ∈ C, X ≠ A →
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet X ⊂
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A,
       ∀ Z : Matrix (Fin n) (Fin n) ℍ[ℝ], Z ≠ 0 →
          ¬ (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet A ⊂
            (NormedSpace.spatialOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z,
       (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsRightSymmetricVertex A,
       IsNonzeroScalarUnitary ℝ A] := by
  have := finiteDimensional_quatPiLp_right n
  exact lemma_3_7_spatial_of_subspace (finrank_quatPiLp_right n)
    (corollary_3_6_quat n).1
    (corollary_3_6_quat n).2.1
    quatNormAttainingRightSubmodule
    (fun f hf hmono hc ↦ (lemma_3_5_quat f hf hmono).2 hc)
    ssubset_quatNormAttainingRightSubmodule
    (IsNonzeroScalarUnitary ℝ)
    isRightSymmetric_quat_spatial_iff
    isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top
    hA

/-- **Lemma 3.7** for `M_n(ℍ)` over `ℝ` in `Γ` and `Γ̂₀`. -/
theorem lemma_3_7_quat_projective_and_reduced {n : ℕ} [NeZero n] :
    (∀ p : ℙ ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      List.TFAE
        [∃ C, (NormedSpace.projectiveOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C ∧ p ∈ C ∧
            ∀ q ∈ C, q ≠ p →
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet q ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet p,
         ∀ z : ℙ ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]),
            ¬ (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet p ⊂
              (NormedSpace.projectiveOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet z,
         (NormedSpace.projectiveOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsRightSymmetricVertex p,
         ∀ X : Matrix (Fin n) (Fin n) ℍ[ℝ], (hX : X ≠ 0) →
            Projectivization.mk ℝ X hX = p → IsNonzeroScalarUnitary ℝ X]) ∧
    (∀ q : (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).TwinClass,
      ¬ (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).Adj q q →
      List.TFAE
        [∃ C, (NormedSpace.reducedOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C ∧ q ∈ C ∧
            ∀ r ∈ C, r ≠ q →
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet r ⊂
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet q,
         ∀ z, ¬ (NormedSpace.reducedOrthoDigraph ℝ
              (Matrix (Fin n) (Fin n) ℍ[ℝ])).Adj z z →
            ¬ (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet q ⊂
              (NormedSpace.reducedOrthoDigraph ℝ
                (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet z,
         (NormedSpace.reducedOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsRightSymmetricVertex q,
         ∀ X : Matrix (Fin n) (Fin n) ℍ[ℝ], ⟦X⟧ = q → IsNonzeroScalarUnitary ℝ X]) :=
  lemma_3_7_projective_and_reduced_of_spatial
    (exists_maximalOrthoChain_projective_and_reduced_quat n).1
    (corollary_3_6_quat n).2.2.1
    (exists_maximalOrthoChain_projective_and_reduced_quat n).2
    (corollary_3_6_quat n).2.2.2
    (IsNonzeroScalarUnitary ℝ)
    (fun {X Y} hX hY heq hY_u ↦ by
      have hM_set := ((corollary_3_4_quat_spatial hX hY).mp heq).1
      rw [← coe_quatNormAttainingRightSubmodule, ← coe_quatNormAttainingRightSubmodule] at hM_set
      have hM_eq := SetLike.coe_injective hM_set
      rwa [isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top hX, hM_eq,
        ← isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top hY])
    lemma_3_7_quat_spatial

end ExportedQuat

end ExportedLemma37

end Papers.arxiv_2407_21582
