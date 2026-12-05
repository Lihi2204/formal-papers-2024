module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02843.GeneralizedHyperbolic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shadowing Theorems and Complete Seminorms for Generalized Hyperbolic Operators

This module formalizes the finite shadowing theorem, periodic shadowing theorem, complete-seminorm
two-sided and positive shadowing theorems, and Banach-space corollaries for generalized hyperbolic
operators under standard Lean axioms, following Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

Permanence under inversion, unimodular scalar rotations, powers, products, and concrete
Banach/Fréchet witnesses live in `Papers.arxiv_2403_02843.GeneralizedHyperbolicPermanence`.

## Main declarations

- **Finite and periodic shadowing theorems**:
  `Papers.arxiv_2403_02843.IsGenHyperbolic.hasFiniteShadowingTVS`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.hasStrictPeriodicShadowingTVS`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.hasPeriodicShadowingTVS`.
- **Complete seminorms and shadowing**: `Papers.arxiv_2403_02843.seminormKer`,
  `Papers.arxiv_2403_02843.IsSeminormCauchy`, `Papers.arxiv_2403_02843.IsCompleteSeminorm`,
  `Papers.arxiv_2403_02843.setOf_tendsto_seminorm_sub_eq`,
  `Papers.arxiv_2403_02843.hasShadowingTVS_of_isCompleteSeminorm`,
  `Papers.arxiv_2403_02843.hasPositiveShadowingTVS_of_isCompleteSeminorm`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.hasShadowingTVS_banach`,
  `Papers.arxiv_2403_02843.IsGenHyperbolic.hasPositiveShadowingTVS_banach`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 386–470 and
583–733):

- Theorem 2 (`\label{GHFSP}`, lines 386–469): `IsGenHyperbolic.hasFiniteShadowingTVS`,
  `IsGenHyperbolic.hasStrictPeriodicShadowingTVS`, `IsGenHyperbolic.hasPeriodicShadowingTVS`.
- Complete seminorms, Theorem 6, and Banach space remark (`\label{GHSP}`, lines 586–733):
  `seminormKer`, `IsSeminormCauchy`, `IsCompleteSeminorm`,
  `hasShadowingTVS_of_isCompleteSeminorm`, `hasPositiveShadowingTVS_of_isCompleteSeminorm`,
  `IsGenHyperbolic.hasShadowingTVS_banach`, `IsGenHyperbolic.hasPositiveShadowingTVS_banach`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology Uniformity

namespace Papers.arxiv_2403_02843

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X →L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X ≃L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma one_apply_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X →L[𝕜] X) x = x := rfl

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma seminorm_sum_le {𝕜 X κ : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (q : Seminorm 𝕜 X) (s : Finset κ) (f : κ → X) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (map_add_le_add q _ _) (add_le_add_right ih _)

private lemma continuous_finset_sup_seminorm {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι)
    (hp : ∀ i, Continuous (p i)) (s : Finset ι) : Continuous (⇑(s.sup p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]; exact continuous_zero
  | insert a t _ ih => rw [Finset.sup_insert]; exact (hp a).max ih

private lemma mem_seminorm_ball_zero_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (q : Seminorm 𝕜 X) {r : ℝ} {x : X} :
    x ∈ q.ball 0 r ↔ q x < r := by
  simp

private lemma periodic_iterate_add_mul_mod {α : Type*} {f : ℕ → α} {p : ℕ}
    (hf : Function.Periodic f p) (n : ℕ) : f n = f (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, add_comm, mul_comm]
  exact (hf.nat_mul (n / p)) (n % p)

section FiniteAndPeriodicShadowingTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma chain_telescope_sum (T : X →L[𝕜] X) (pM pN : X → X) (hdecomp : ∀ w, pM w + pN w = w)
    (x y : ℕ → X) (hy : ∀ j, y j = x (j + 1) - T (x j)) (F : ℕ → ℕ → X)
    (hF0 : ∀ i, F 0 i = pN (y i)) (hTF : ∀ n i, T (F (n + 1) i) = F n i)
    {k m : ℕ} (hmk : m ≤ k) :
    x m - (T ^ m) (x 0 + ∑ j ∈ Finset.range k, F (j + 1) j) =
      (∑ j ∈ Finset.range m, (T ^ j) (pM (y (m - 1 - j)))) -
        ∑ j ∈ Finset.range (k - m), F (j + 1) (m + j) := by
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Finset.range_zero, Finset.sum_empty,
      Nat.sub_zero, zero_sub, zero_add, sub_add_cancel_left]
  | succ m ih =>
    let u : X := ∑ j ∈ Finset.range k, F (j + 1) j
    have hm_le : m ≤ k := Nat.le_of_succ_le hmk
    have step1 : x (m + 1) - (T ^ (m + 1)) (x 0 + u) = y m + T (x m - (T ^ m) (x 0 + u)) := by
      rw [hy m, pow_succ', clm_mul_apply, map_sub]; abel
    have stepM : pM (y m) + T (∑ j ∈ Finset.range m, (T ^ j) (pM (y (m - 1 - j)))) =
        ∑ j ∈ Finset.range (m + 1), (T ^ j) (pM (y (m - j))) := by
      rw [map_sum, Finset.sum_range_succ' (fun j ↦ (T ^ j) (pM (y (m - j)))) m]
      simp only [Nat.sub_zero, pow_zero, one_apply_eq_self]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : m - 1 - j = m - (j + 1) := by omega
      rw [hidx, pow_succ', clm_mul_apply]
    have hk_sub : k - m = (k - (m + 1)) + 1 := by omega
    have stepN : T (∑ j ∈ Finset.range (k - m), F (j + 1) (m + j)) =
        pN (y m) + ∑ j ∈ Finset.range (k - (m + 1)), F (j + 1) (m + 1 + j) := by
      rw [map_sum, hk_sub]
      have hcongr : ∑ j ∈ Finset.range ((k - (m + 1)) + 1), T (F (j + 1) (m + j)) =
          ∑ j ∈ Finset.range ((k - (m + 1)) + 1), F j (m + j) :=
        Finset.sum_congr rfl fun j _ ↦ hTF j (m + j)
      rw [hcongr, Finset.sum_range_succ' (fun j ↦ F j (m + j)) (k - (m + 1)),
        add_zero, hF0 m, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc, add_comm 1 j]
    change x (m + 1) - (T ^ (m + 1)) (x 0 + u) = _
    rw [step1, ih hm_le, map_sub, ← hdecomp (y m), stepN]
    have h1 : pM (y m) + pN (y m) +
        (T (∑ j ∈ Finset.range m, (T ^ j) (pM (y (m - 1 - j)))) -
          (pN (y m) + ∑ j ∈ Finset.range (k - (m + 1)), F (j + 1) (m + 1 + j))) =
        (pM (y m) + T (∑ j ∈ Finset.range m, (T ^ j) (pM (y (m - 1 - j))))) -
          ∑ j ∈ Finset.range (k - (m + 1)), F (j + 1) (m + 1 + j) := by abel
    rw [h1, stepM, Nat.add_sub_cancel]

private lemma sum_range_pow_le_inv_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, t ^ j ≤ (1 - t)⁻¹ :=
  calc ∑ j ∈ Finset.range n, t ^ j
      ≤ ∑' j : ℕ, t ^ j :=
        (summable_geometric_of_lt_one ht.1.le ht.2).sum_le_tsum (Finset.range n)
          fun j _ ↦ pow_nonneg ht.1.le j
    _ = (1 - t)⁻¹ := tsum_geometric_of_lt_one ht.1.le ht.2

/-- Every generalized hyperbolic operator on a polynormable (locally convex) space has the finite
shadowing property. -/
theorem IsGenHyperbolic.hasFiniteShadowingTVS [PolynormableSpace 𝕜 X] {T : X →L[𝕜] X}
    (hgh : IsGenHyperbolic T) : HasFiniteShadowingTVS T := by
  intro V hV
  let pfam : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms pfam := PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨s, ε, hε, hball⟩ := (hp.mem_nhds_iff 0 V).mp hV
  let q_α : Seminorm 𝕜 X := s.sup pfam
  have hq_α : Continuous q_α := continuous_finset_sup_seminorm pfam (fun q ↦ q.2) s
  obtain ⟨M, N, hsum, _, hN, e, he, hdec⟩ := hgh
  let S : N →L[𝕜] N := backwardRightInverse hN e
  obtain ⟨q_β, hq_β, c, hc_pos, t, ht, hbound⟩ := hdec q_α hq_α
  let q_γ : Seminorm 𝕜 X :=
    (q_β.comp hsum.pM.toLinearMap) ⊔ (q_β.comp hsum.pN.toLinearMap)
  have hq_γ : Continuous q_γ := by
    rw [Seminorm.coe_sup]
    exact (hq_β.comp hsum.pM.continuous).max (hq_β.comp hsum.pN.continuous)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  let δ : ℝ := (1 - t) * ε / (3 * c)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨q_γ.ball 0 δ, Seminorm.ball_mem_nhds hq_γ hδ_pos, fun k x ⟨_, hchain⟩ ↦ ?_⟩
  let y : ℕ → X := fun j ↦ x (j + 1) - T (x j)
  have hy_γ : ∀ j < k, q_γ (y j) ≤ δ := fun j hj ↦ by
    have hmem := hchain j hj
    rw [mem_seminorm_ball_zero_iff] at hmem
    have hneg : -(T (x j) - x (j + 1)) = y j := by dsimp [y]; abel
    exact le_of_lt (by rwa [← map_neg_eq_map, hneg] at hmem)
  let F : ℕ → ℕ → X := fun n i ↦ (((S ^ n) (hsum.projN (y i)) : N) : X)
  let a : X := x 0 + ∑ j ∈ Finset.range k, F (j + 1) j
  refine ⟨a, fun m hm ↦ hball ?_⟩
  rw [mem_seminorm_ball_zero_iff]
  have htel := chain_telescope_sum T hsum.pM hsum.pN hsum.pM_add_pN x y (fun _ ↦ rfl) F
    (fun _ ↦ rfl) (fun n i ↦ by
      dsimp [F, S]
      rw [pow_succ', clm_mul_apply, apply_backwardRightInverse hN e he]) hm
  have hm_sum : ∑ j ∈ Finset.range m, q_α ((T ^ j) (hsum.pM (y (m - 1 - j)))) ≤
      c * δ * (1 - t)⁻¹ := by
    calc ∑ j ∈ Finset.range m, q_α ((T ^ j) (hsum.pM (y (m - 1 - j))))
        ≤ ∑ j ∈ Finset.range m, c * δ * t ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hidx : m - 1 - j < k := by omega
          have h1 := (hbound j).1 ⟨hsum.pM (y (m - 1 - j)), hsum.pM_mem _⟩
          have h2 : q_β (hsum.pM (y (m - 1 - j))) ≤ δ :=
            le_trans (le_max_left _ _) (hy_γ (m - 1 - j) hidx)
          calc q_α ((T ^ j) (hsum.pM (y (m - 1 - j))))
              ≤ c * t ^ j * q_β (hsum.pM (y (m - 1 - j))) := h1
            _ ≤ c * t ^ j * δ :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
            _ = c * δ * t ^ j := by ring
      _ = c * δ * ∑ j ∈ Finset.range m, t ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ c * δ * (1 - t)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht m) (by positivity)
  have hk_sum : ∑ j ∈ Finset.range (k - m), q_α (F (j + 1) (m + j)) ≤ c * δ * (1 - t)⁻¹ := by
    calc ∑ j ∈ Finset.range (k - m), q_α (F (j + 1) (m + j))
        ≤ ∑ j ∈ Finset.range (k - m), c * δ * t ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hidx : m + j < k := by omega
          have h1 := (hbound (j + 1)).2 (hsum.projN (y (m + j)))
          have h2 : q_β (hsum.pN (y (m + j))) ≤ δ :=
            le_trans (le_max_right _ _) (hy_γ (m + j) hidx)
          have ht_le : t ^ (j + 1) ≤ t ^ j :=
            pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_succ j)
          calc q_α (F (j + 1) (m + j))
              ≤ c * t ^ (j + 1) * q_β (hsum.pN (y (m + j))) := h1
            _ ≤ c * t ^ j * δ :=
                mul_le_mul (mul_le_mul_of_nonneg_left ht_le hc_pos.le) h2
                  (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
            _ = c * δ * t ^ j := by ring
      _ = c * δ * ∑ j ∈ Finset.range (k - m), t ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ c * δ * (1 - t)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht (k - m)) (by positivity)
  have h2cd : 2 * (c * δ * (1 - t)⁻¹) < ε := by
    have heq : 2 * (c * δ * (1 - t)⁻¹) = (2 / 3 : ℝ) * ε := by
      dsimp [δ]; field_simp [hc_pos.ne', h1t_pos.ne']
    linarith
  calc q_α (x m - (T ^ m) a)
      ≤ q_α (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) +
          q_α (∑ j ∈ Finset.range (k - m), F (j + 1) (m + j)) := by
          rw [htel]; exact map_sub_le_add q_α _ _
    _ ≤ (∑ j ∈ Finset.range m, q_α ((T ^ j) (hsum.pM (y (m - 1 - j))))) +
          ∑ j ∈ Finset.range (k - m), q_α (F (j + 1) (m + j)) :=
          add_le_add (seminorm_sum_le q_α _ _) (seminorm_sum_le q_α _ _)
    _ ≤ c * δ * (1 - t)⁻¹ + c * δ * (1 - t)⁻¹ := add_le_add hm_sum hk_sum
    _ = 2 * (c * δ * (1 - t)⁻¹) := by ring
    _ < ε := h2cd

/-- Every generalized hyperbolic operator on a Hausdorff sequentially complete polynormable space
has the strict periodic shadowing property. -/
theorem IsGenHyperbolic.hasStrictPeriodicShadowingTVS [PolynormableSpace 𝕜 X] [T2Space X]
    [IsSeqComplete X] {T : X →L[𝕜] X} (hgh : IsGenHyperbolic T) :
    HasStrictPeriodicShadowingTVS T := by
  intro V hV
  let pfam : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms pfam := PolynormableSpace.withSeminorms 𝕜 X
  have _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  obtain ⟨s, ε, hε, hball⟩ := (hp.mem_nhds_iff 0 V).mp hV
  let q_α : Seminorm 𝕜 X := s.sup pfam
  have hq_α : Continuous q_α := continuous_finset_sup_seminorm pfam (fun q ↦ q.2) s
  obtain ⟨M, N, hsum, _, hN, e, he, hdec⟩ := hgh
  let S : N →L[𝕜] N := backwardRightInverse hN e
  obtain ⟨q_β, hq_β, c, hc_pos, t, ht, hbound⟩ := hdec q_α hq_α
  let q_γ : Seminorm 𝕜 X :=
    (q_β.comp hsum.pM.toLinearMap) ⊔ (q_β.comp hsum.pN.toLinearMap)
  have hq_γ : Continuous q_γ := by
    rw [Seminorm.coe_sup]
    exact (hq_β.comp hsum.pM.continuous).max (hq_β.comp hsum.pN.continuous)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  let δ : ℝ := (1 - t) * ε / (3 * c)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨q_γ.ball 0 δ, Seminorm.ball_mem_nhds hq_γ hδ_pos, fun p x hp_pos hper hx ↦ ?_⟩
  let y : ℕ → X := fun j ↦ x (j + 1) - T (x j)
  have hy_per : Function.Periodic y p := fun j ↦ by
    dsimp [y]; rw [Nat.add_right_comm j p 1, hper (j + 1), hper j]
  have hy_mod : ∀ j : ℕ, y j = y (j % p) := periodic_iterate_add_mul_mod hy_per
  have hy_γ : ∀ j : ℕ, q_γ (y j) ≤ δ := fun j ↦ by
    have hmem := hx j
    rw [mem_seminorm_ball_zero_iff] at hmem
    have hneg : -(T (x j) - x (j + 1)) = y j := by dsimp [y]; abel
    exact le_of_lt (by rwa [← map_neg_eq_map, hneg] at hmem)
  let F : ℕ → ℕ → X := fun n i ↦ (((S ^ n) (hsum.projN (y i)) : N) : X)
  have hF_sum : ∀ m : ℕ, ∃ w : X, HasSum (fun j ↦ F (j + 1) (m + j)) w ∧
      q_α w ≤ ∑' j : ℕ, q_α (F (j + 1) (m + j)) := by
    intro m
    obtain ⟨w, hw, hbw⟩ := exists_hasSum_of_summable_seminorm
      (f := fun j ↦ F (j + 1) (m + j)) fun q hq ↦ by
        obtain ⟨r, _, c', hc', t', ht', hb'⟩ := hdec q hq
        let B : ℝ := (Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp_pos⟩
          fun i ↦ r (hsum.pN (y i))
        have hgeom : Summable fun j : ℕ ↦ (c' * t' * B) * t' ^ j :=
          (summable_geometric_of_lt_one ht'.1.le ht'.2).mul_left _
        refine Summable.of_nonneg_of_le (fun j ↦ apply_nonneg q _) (fun j ↦ ?_) hgeom
        have hyB : r (hsum.pN (y (m + j))) ≤ B := by
          rw [hy_mod (m + j)]
          exact Finset.le_sup' (fun i ↦ r (hsum.pN (y i)))
            (Finset.mem_range.mpr (Nat.mod_lt (m + j) hp_pos))
        calc q (F (j + 1) (m + j))
            ≤ c' * t' ^ (j + 1) * r (hsum.pN (y (m + j))) := (hb' (j + 1)).2 _
          _ ≤ c' * t' ^ (j + 1) * B :=
              mul_le_mul_of_nonneg_left hyB (mul_nonneg hc'.le (pow_nonneg ht'.1.le _))
          _ = (c' * t' * B) * t' ^ j := by rw [pow_succ]; ring
    exact ⟨w, hw, hbw q_α hq_α⟩
  choose A_shift hA_hasSum hA_qα using hF_sum
  have hG_sum : ∀ r : ℕ, ∃ u_r : X,
      HasSum (fun k : ℕ ↦ (T ^ (k * p + r)) (hsum.pM (y (p - 1 - r)))) u_r := by
    intro r
    obtain ⟨u_r, hu_r, _⟩ := exists_hasSum_of_summable_seminorm
      (f := fun k : ℕ ↦ (T ^ (k * p + r)) (hsum.pM (y (p - 1 - r)))) fun q hq ↦ by
        obtain ⟨r', _, c', hc', t', ht', hb'⟩ := hdec q hq
        have htp_lt : t' ^ p < 1 := pow_lt_one₀ ht'.1.le ht'.2 (by omega)
        have hgeom : Summable fun k : ℕ ↦
            (c' * t' ^ r * r' (hsum.pM (y (p - 1 - r)))) * (t' ^ p) ^ k :=
          (summable_geometric_of_lt_one (pow_nonneg ht'.1.le p) htp_lt).mul_left _
        refine Summable.of_nonneg_of_le (fun k ↦ apply_nonneg q _) (fun k ↦ ?_) hgeom
        calc q ((T ^ (k * p + r)) (hsum.pM (y (p - 1 - r))))
            ≤ c' * t' ^ (k * p + r) * r' (hsum.pM (y (p - 1 - r))) :=
              (hb' (k * p + r)).1 ⟨_, hsum.pM_mem _⟩
          _ = (c' * t' ^ r * r' (hsum.pM (y (p - 1 - r)))) * (t' ^ p) ^ k := by
              rw [pow_add, mul_comm k p, pow_mul]; ring
    exact ⟨u_r, hu_r⟩
  choose u_M hu_M using hG_sum
  let A : X := A_shift 0
  let B : X := ∑ r ∈ Finset.range p, u_M r
  let a : X := x 0 + A - B
  let A_part : ℕ → X := fun k ↦ ∑ j ∈ Finset.range k, F (j + 1) j
  have hA_tend : Filter.Tendsto A_part Filter.atTop (𝓝 A) := by
    simpa [A, A_part] using (hA_hasSum 0).tendsto_sum_nat
  let B_part : ℕ → X := fun K ↦
    ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range K, (T ^ (k * p + r)) (hsum.pM (y (p - 1 - r)))
  have hB_tend : Filter.Tendsto B_part Filter.atTop (𝓝 B) :=
    tendsto_finsetSum _ fun r _ ↦ (hu_M r).tendsto_sum_nat
  have htel_inf : ∀ m : ℕ,
      x m - (T ^ m) (x 0 + A) =
        (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) - A_shift m := by
    intro m
    have hlhs : Filter.Tendsto (fun k ↦ x m - (T ^ m) (x 0 + A_part (k + m))) Filter.atTop
        (𝓝 (x m - (T ^ m) (x 0 + A))) :=
      tendsto_const_nhds.sub (((T ^ m).continuous.tendsto _).comp
        (tendsto_const_nhds.add (hA_tend.comp (Filter.tendsto_add_atTop_nat m))))
    have hrhs : Filter.Tendsto
        (fun k ↦ (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) -
          ∑ j ∈ Finset.range k, F (j + 1) (m + j)) Filter.atTop
        (𝓝 ((∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) - A_shift m)) :=
      tendsto_const_nhds.sub (hA_hasSum m).tendsto_sum_nat
    have heq_seq : ∀ k : ℕ, x m - (T ^ m) (x 0 + A_part (k + m)) =
        (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) -
          ∑ j ∈ Finset.range k, F (j + 1) (m + j) := fun k ↦ by
      have ht := chain_telescope_sum T hsum.pM hsum.pN hsum.pM_add_pN x y (fun _ ↦ rfl) F
        (fun _ ↦ rfl) (fun n i ↦ by
          dsimp [F, S]; rw [pow_succ', clm_mul_apply, apply_backwardRightInverse hN e he])
        (Nat.le_add_left m k)
      simpa only [A_part, Nat.add_sub_cancel] using ht
    exact tendsto_nhds_unique hlhs (by simpa only [heq_seq] using hrhs)
  have hB_per : B = (∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) B := by
    have hlhs : Filter.Tendsto (fun K ↦ B_part (K + 1)) Filter.atTop (𝓝 B) :=
      hB_tend.comp (Filter.tendsto_add_atTop_nat 1)
    have hrhs : Filter.Tendsto
        (fun K ↦ (∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) (B_part K))
        Filter.atTop
        (𝓝 ((∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) B)) :=
      tendsto_const_nhds.add (((T ^ p).continuous.tendsto B).comp hB_tend)
    have heq_B : ∀ K : ℕ, B_part (K + 1) =
        (∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) (B_part K) := by
      intro K
      dsimp [B_part]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_range_succ'
        (fun k ↦ (T ^ (k * p + r)) (hsum.pM (y (p - 1 - r)))) K, zero_mul, zero_add,
        add_comm, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : (k + 1) * p + r = p + (k * p + r) := by ring
      rw [hexp, pow_add, clm_mul_apply]
    exact tendsto_nhds_unique hlhs (by simpa only [heq_B] using hrhs)
  have hA_p : A_shift p = A := by
    have hfun : (fun j ↦ F (j + 1) (p + j)) = fun j ↦ F (j + 1) (0 + j) :=
      funext fun j ↦ by simp only [F, zero_add, add_comm p j, hy_per j]
    exact (hA_hasSum p).unique (hfun ▸ hA_hasSum 0)
  have ha_per : (T ^ p) a = a := by
    have h1 := htel_inf p
    rw [hper.eq, hA_p] at h1
    dsimp [a]
    rw [map_sub]
    have hTA : (T ^ p) (x 0 + A) =
        x 0 + A - ∑ j ∈ Finset.range p, (T ^ j) (hsum.pM (y (p - 1 - j))) := by
      calc (T ^ p) (x 0 + A) = x 0 - (x 0 - (T ^ p) (x 0 + A)) := by abel
        _ = x 0 + A - ∑ j ∈ Finset.range p, (T ^ j) (hsum.pM (y (p - 1 - j))) := by
            rw [h1]; abel
    have hsub :
        B - ((∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) B) = 0 := by
      rw [← hB_per]; exact sub_self B
    have hTB : (T ^ p) B = B - ∑ j ∈ Finset.range p, (T ^ j) (hsum.pM (y (p - 1 - j))) := by
      calc (T ^ p) B = (T ^ p) B + (B -
            ((∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r)))) + (T ^ p) B)) := by
            rw [hsub, add_zero]
        _ = B - ∑ r ∈ Finset.range p, (T ^ r) (hsum.pM (y (p - 1 - r))) := by abel
    rw [hTA, hTB]
    abel
  refine ⟨a, ha_per, fun m ↦ hball ?_⟩
  rw [mem_seminorm_ball_zero_iff]
  have hm1 : q_α (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) ≤
      c * δ * (1 - t)⁻¹ := by
    calc q_α (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j))))
        ≤ ∑ j ∈ Finset.range m, q_α ((T ^ j) (hsum.pM (y (m - 1 - j)))) := seminorm_sum_le q_α _ _
      _ ≤ ∑ j ∈ Finset.range m, c * δ * t ^ j := Finset.sum_le_sum fun j _ ↦ by
          have h1 := (hbound j).1 (hsum.projM (y (m - 1 - j)))
          have h2 : q_β (hsum.pM (y (m - 1 - j))) ≤ δ := le_trans (le_max_left _ _) (hy_γ _)
          calc q_α ((T ^ j) (hsum.pM (y (m - 1 - j))))
              ≤ c * t ^ j * q_β (hsum.pM (y (m - 1 - j))) := h1
            _ ≤ c * t ^ j * δ :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
            _ = c * δ * t ^ j := by ring
      _ = c * δ * ∑ j ∈ Finset.range m, t ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ c * δ * (1 - t)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht m) (by positivity)
  have hm2 : q_α (A_shift m) ≤ c * δ * t * (1 - t)⁻¹ := by
    have hgeom : Summable fun j : ℕ ↦ (c * δ * t) * t ^ j :=
      (summable_geometric_of_lt_one ht.1.le ht.2).mul_left _
    have hterm : ∀ j : ℕ, q_α (F (j + 1) (m + j)) ≤ (c * δ * t) * t ^ j := fun j ↦ by
      have h1 := (hbound (j + 1)).2 (hsum.projN (y (m + j)))
      have h2 : q_β (hsum.pN (y (m + j))) ≤ δ := le_trans (le_max_right _ _) (hy_γ _)
      calc q_α (F (j + 1) (m + j))
          ≤ c * t ^ (j + 1) * q_β (hsum.pN (y (m + j))) := h1
        _ ≤ c * t ^ (j + 1) * δ :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le _))
        _ = (c * δ * t) * t ^ j := by rw [pow_succ]; ring
    have hsum_q : Summable fun j : ℕ ↦ q_α (F (j + 1) (m + j)) :=
      Summable.of_nonneg_of_le (fun j ↦ apply_nonneg q_α _) hterm hgeom
    calc q_α (A_shift m) ≤ ∑' j : ℕ, q_α (F (j + 1) (m + j)) := hA_qα m
      _ ≤ ∑' j : ℕ, (c * δ * t) * t ^ j := hsum_q.tsum_le_tsum hterm hgeom
      _ = (c * δ * t) * ∑' j : ℕ, t ^ j := tsum_mul_left
      _ = c * δ * t * (1 - t)⁻¹ := by rw [tsum_geometric_of_lt_one ht.1.le ht.2]
  have hm3 : q_α ((T ^ m) B) ≤ c * δ * (1 - t)⁻¹ := by
    have htp_lt : t ^ p < 1 := pow_lt_one₀ ht.1.le ht.2 (by omega)
    have h1tp_pos : 0 < 1 - t ^ p := sub_pos.mpr htp_lt
    have hBK_le : ∀ K : ℕ, q_α ((T ^ m) (B_part K)) ≤ c * δ * (1 - t)⁻¹ := fun K ↦ by
      have hmap : (T ^ m) (B_part K) =
          ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range K,
            (T ^ (m + (k * p + r))) (hsum.pM (y (p - 1 - r))) := by
        dsimp [B_part]; simp only [map_sum, pow_add, clm_mul_apply]
      have hgeom_p : ∑ r ∈ Finset.range p, t ^ r = (1 - t ^ p) / (1 - t) := by
        rw [geom_sum_eq ht.2.ne]
        have h1 : t - 1 = -(1 - t) := by ring
        have h2 : t ^ p - 1 = -(1 - t ^ p) := by ring
        rw [h1, h2, neg_div_neg_eq]
      have hgeom_K : ∑ k ∈ Finset.range K, (t ^ p) ^ k ≤ (1 - t ^ p)⁻¹ :=
        sum_range_pow_le_inv_one_sub ⟨pow_pos ht.1 p, htp_lt⟩ K
      calc q_α ((T ^ m) (B_part K))
          = q_α (∑ r ∈ Finset.range p, ∑ k ∈ Finset.range K,
              (T ^ (m + (k * p + r))) (hsum.pM (y (p - 1 - r)))) := by rw [hmap]
        _ ≤ ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range K,
              q_α ((T ^ (m + (k * p + r))) (hsum.pM (y (p - 1 - r)))) :=
            le_trans (seminorm_sum_le q_α _ _)
              (Finset.sum_le_sum fun r _ ↦ seminorm_sum_le q_α _ _)
        _ ≤ ∑ r ∈ Finset.range p, ∑ k ∈ Finset.range K,
              c * δ * (t ^ r * (t ^ p) ^ k) := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := (hbound (m + (k * p + r))).1 (hsum.projM (y (p - 1 - r)))
            have h2 : q_β (hsum.pM (y (p - 1 - r))) ≤ δ := le_trans (le_max_left _ _) (hy_γ _)
            have htm_le : t ^ (m + (k * p + r)) ≤ t ^ r * (t ^ p) ^ k := by
              rw [pow_add, pow_add, mul_comm k p, pow_mul]
              have htm1 : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
              calc t ^ m * ((t ^ p) ^ k * t ^ r)
                  ≤ 1 * ((t ^ p) ^ k * t ^ r) :=
                    mul_le_mul_of_nonneg_right htm1
                      (mul_nonneg (pow_nonneg (pow_nonneg ht.1.le p) k) (pow_nonneg ht.1.le r))
                _ = t ^ r * (t ^ p) ^ k := by ring
            calc q_α ((T ^ (m + (k * p + r))) (hsum.pM (y (p - 1 - r))))
                ≤ c * t ^ (m + (k * p + r)) * q_β (hsum.pM (y (p - 1 - r))) := h1
              _ ≤ c * (t ^ r * (t ^ p) ^ k) * δ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left htm_le hc_pos.le) h2
                    (apply_nonneg _ _)
                    (mul_nonneg hc_pos.le
                      (mul_nonneg (pow_nonneg ht.1.le r) (pow_nonneg (pow_nonneg ht.1.le p) k)))
              _ = c * δ * (t ^ r * (t ^ p) ^ k) := by ring
        _ = c * δ * ((∑ r ∈ Finset.range p, t ^ r) * ∑ k ∈ Finset.range K, (t ^ p) ^ k) := by
            rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
        _ ≤ c * δ * (((1 - t ^ p) / (1 - t)) * (1 - t ^ p)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (by
                rw [hgeom_p]
                exact mul_le_mul_of_nonneg_left hgeom_K (div_nonneg h1tp_pos.le h1t_pos.le))
              (mul_nonneg hc_pos.le hδ_pos.le)
        _ = c * δ * (1 - t)⁻¹ := by field_simp [h1t_pos.ne', h1tp_pos.ne']
    have hlim_q : Filter.Tendsto (fun K ↦ q_α ((T ^ m) (B_part K))) Filter.atTop
        (𝓝 (q_α ((T ^ m) B))) :=
      (hq_α.tendsto ((T ^ m) B)).comp (((T ^ m).continuous.tendsto B).comp hB_tend)
    exact le_of_tendsto hlim_q (Filter.Eventually.of_forall hBK_le)
  have hdecomp_a : x m - (T ^ m) a =
      ((∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) - A_shift m) + (T ^ m) B := by
    dsimp [a]; rw [map_sub, ← sub_add, htel_inf m]
  have hlt_eps : c * δ * (1 - t)⁻¹ + c * δ * t * (1 - t)⁻¹ + c * δ * (1 - t)⁻¹ < ε := by
    have heq : c * δ * (1 - t)⁻¹ + c * δ * t * (1 - t)⁻¹ + c * δ * (1 - t)⁻¹ =
        ((2 + t) / 3) * ε := by
      dsimp [δ]; field_simp [hc_pos.ne', h1t_pos.ne']; ring
    rw [heq]
    have h2t : (2 + t) / 3 < 1 := by linarith [ht.2]
    calc ((2 + t) / 3) * ε < 1 * ε := mul_lt_mul_of_pos_right h2t hε
      _ = ε := one_mul ε
  calc q_α (x m - (T ^ m) a)
      ≤ q_α ((∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) - A_shift m) +
          q_α ((T ^ m) B) := by rw [hdecomp_a]; exact map_add_le_add q_α _ _
    _ ≤ (q_α (∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) +
          q_α (A_shift m)) + q_α ((T ^ m) B) :=
          add_le_add_left (map_sub_le_add q_α _ _) _
    _ ≤ c * δ * (1 - t)⁻¹ + c * δ * t * (1 - t)⁻¹ + c * δ * (1 - t)⁻¹ :=
          add_le_add (add_le_add hm1 hm2) hm3
    _ < ε := hlt_eps

/-- Every generalized hyperbolic operator on a Hausdorff sequentially complete polynormable space
has the periodic shadowing property. -/
theorem IsGenHyperbolic.hasPeriodicShadowingTVS [PolynormableSpace 𝕜 X] [T2Space X]
    [IsSeqComplete X] {T : X →L[𝕜] X} (hgh : IsGenHyperbolic T) :
    HasPeriodicShadowingTVS T :=
  hgh.hasStrictPeriodicShadowingTVS.hasPeriodicShadowingTVS

end FiniteAndPeriodicShadowingTheorem

section CompleteSeminormsAndShadowing

section SeminormDefinitions

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Kernel submodule `{x : X | p x = 0}` of a `𝕜`-seminorm `p` on `X`. -/
def seminormKer (p : Seminorm 𝕜 X) : Submodule 𝕜 X where
  carrier := {x : X | p x = 0}
  zero_mem' := map_zero p
  add_mem' {x y} hx hy :=
    le_antisymm (by have h := map_add_le_add p x y; rw [hx, hy, add_zero] at h; exact h)
      (apply_nonneg p _)
  smul_mem' c {x} hx := by
    change p (c • x) = 0
    rw [map_smul_eq_mul, hx, mul_zero]

/-- Definitional equality for the carrier of `seminormKer p`. -/
lemma seminormKer_def (p : Seminorm 𝕜 X) : (seminormKer p : Set X) = {x : X | p x = 0} := rfl

/-- Membership characterization for `seminormKer p`. -/
@[simp, grind =]
lemma mem_seminormKer_iff {p : Seminorm 𝕜 X} {x : X} : x ∈ seminormKer p ↔ p x = 0 := Iff.rfl

/-- A sequence `u : ℕ → X` is Cauchy with respect to a seminorm `p` if `p (u n - u m) → 0` as
`n, m → ∞`. -/
def IsSeminormCauchy (p : Seminorm 𝕜 X) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, p (u n - u m) < ε

/-- Propositional equality unfolding `IsSeminormCauchy`. -/
lemma isSeminormCauchy_def (p : Seminorm 𝕜 X) (u : ℕ → X) :
    IsSeminormCauchy p u = ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, p (u n - u m) < ε := rfl

/-- Equivalence characterizing `IsSeminormCauchy`. -/
@[simp, grind =]
lemma isSeminormCauchy_iff {p : Seminorm 𝕜 X} {u : ℕ → X} :
    IsSeminormCauchy p u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, p (u n - u m) < ε := Iff.rfl

/-- A seminorm `p` on `X` is complete if every `p`-Cauchy sequence has a `p`-limit `x : X`
satisfying `p (u n - x) → 0` as `n → ∞`. -/
def IsCompleteSeminorm (p : Seminorm 𝕜 X) : Prop :=
  ∀ u : ℕ → X, IsSeminormCauchy p u →
    ∃ x : X, Filter.Tendsto (fun n ↦ p (u n - x)) Filter.atTop (𝓝 0)

/-- Propositional equality unfolding `IsCompleteSeminorm`. -/
lemma isCompleteSeminorm_def (p : Seminorm 𝕜 X) :
    IsCompleteSeminorm p =
      ∀ u : ℕ → X, IsSeminormCauchy p u →
        ∃ x : X, Filter.Tendsto (fun n ↦ p (u n - x)) Filter.atTop (𝓝 0) := rfl

/-- Equivalence characterizing `IsCompleteSeminorm`. -/
@[simp, grind =]
lemma isCompleteSeminorm_iff {p : Seminorm 𝕜 X} :
    IsCompleteSeminorm p ↔
      ∀ u : ℕ → X, IsSeminormCauchy p u →
        ∃ x : X, Filter.Tendsto (fun n ↦ p (u n - x)) Filter.atTop (𝓝 0) := Iff.rfl

/-- If `p (u n - x) → 0`, then the set of all `p`-limits of `u` coincides with the coset
`{y : X | y - x ∈ seminormKer p}` (`x + Ker(p)`). -/
theorem setOf_tendsto_seminorm_sub_eq {p : Seminorm 𝕜 X} {u : ℕ → X} {x : X}
    (hx : Filter.Tendsto (fun n ↦ p (u n - x)) Filter.atTop (𝓝 0)) :
    {y : X | Filter.Tendsto (fun n ↦ p (u n - y)) Filter.atTop (𝓝 0)} =
      {y : X | y - x ∈ seminormKer p} := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_seminormKer_iff]
  refine ⟨fun hy ↦ ?_, fun hyx ↦ ?_⟩
  · have hsum : Filter.Tendsto (fun n ↦ p (y - u n) + p (u n - x)) Filter.atTop (𝓝 0) := by
      simpa only [add_zero, map_sub_rev p y] using hy.add hx
    have hle : p (y - x) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum
        (Filter.Eventually.of_forall fun n ↦ by
          have htri : y - x = (y - u n) + (u n - x) := by abel
          calc p (y - x) = p ((y - u n) + (u n - x)) := by rw [htri]
            _ ≤ p (y - u n) + p (u n - x) := map_add_le_add p _ _)
    exact le_antisymm hle (apply_nonneg p _)
  · refine squeeze_zero (fun n ↦ apply_nonneg p _) (fun n ↦ ?_) hx
    have htri : u n - y = (u n - x) - (y - x) := by abel
    calc p (u n - y) = p ((u n - x) - (y - x)) := by rw [htri]
      _ ≤ p (u n - x) + p (y - x) := map_sub_le_add p _ _
      _ = p (u n - x) := by rw [hyx, add_zero]

private lemma isSeminormCauchy_partialSum {p : Seminorm 𝕜 X} {f : ℕ → X}
    (hf : Summable fun j ↦ p (f j)) :
    IsSeminormCauchy p fun k ↦ ∑ j ∈ Finset.range k, f j := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hbound : ∀ a b : ℕ, a ≤ b → N ≤ a →
      p ((∑ j ∈ Finset.range b, f j) - ∑ j ∈ Finset.range a, f j) < ε := by
    intro a b hab haN
    have hsub : (∑ j ∈ Finset.range b, f j) - ∑ j ∈ Finset.range a, f j =
        ∑ j ∈ Finset.Ico a b, f j := (Finset.sum_Ico_eq_sub f hab).symm
    have hreal : ∑ j ∈ Finset.Ico a b, p (f j) =
        (∑ j ∈ Finset.range b, p (f j)) - ∑ j ∈ Finset.range a, p (f j) :=
      Finset.sum_Ico_eq_sub (fun j ↦ p (f j)) hab
    calc p ((∑ j ∈ Finset.range b, f j) - ∑ j ∈ Finset.range a, f j)
        = p (∑ j ∈ Finset.Ico a b, f j) := by rw [hsub]
      _ ≤ ∑ j ∈ Finset.Ico a b, p (f j) := seminorm_sum_le p _ _
      _ ≤ |∑ j ∈ Finset.Ico a b, p (f j)| := le_abs_self _
      _ = dist (∑ j ∈ Finset.range b, p (f j)) (∑ j ∈ Finset.range a, p (f j)) := by
          rw [hreal, Real.dist_eq]
      _ < ε := hN b (le_trans haN hab) a haN
  rcases le_total m n with hmn | hnm
  · exact hbound m n hmn hm
  · rw [map_sub_rev]
    exact hbound n m hnm hn

end SeminormDefinitions

section CompleteSeminormTheorems

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

private lemma exists_directed_bound_one [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (θ : ι) (L : X →L[𝕜] X) :
    ∃ α : ι, ∃ a : ℝ, 1 ≤ a ∧ (∀ x : X, p θ x ≤ p α x) ∧ ∀ x : X, p θ (L x) ≤ a * p α x := by
  classical
  obtain ⟨sL, CL, _, hCL⟩ := Seminorm.bound_of_continuous hp ((p θ).comp L.toLinearMap)
    ((hp.continuous_seminorm θ).comp L.continuous)
  obtain ⟨α, hα⟩ := hdir.exists_finset_sup_le (insert θ sL)
  have hθ_α : p θ ≤ p α := le_trans (Finset.le_sup (Finset.mem_insert_self θ sL)) hα
  have hsL_α : sL.sup p ≤ p α :=
    le_trans (Finset.sup_mono (Finset.subset_insert θ sL)) hα
  let a : ℝ := max 1 (CL : ℝ)
  refine ⟨α, a, le_max_left _ _, fun x ↦ hθ_α x, fun x ↦ ?_⟩
  calc p θ (L x) ≤ (CL : ℝ) * (sL.sup p) x := hCL x
    _ ≤ (CL : ℝ) * p α x := mul_le_mul_of_nonneg_left (hsL_α x) CL.coe_nonneg
    _ ≤ a * p α x := mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg (p α) x)

private lemma exists_directed_bound_two [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (β : ι) (L₁ L₂ : X →L[𝕜] X) :
    ∃ γ : ι, ∃ d : ℝ, 1 ≤ d ∧ (∀ x : X, p β x ≤ p γ x) ∧
      (∀ x : X, p β (L₁ x) ≤ d * p γ x) ∧ ∀ x : X, p β (L₂ x) ≤ d * p γ x := by
  classical
  obtain ⟨s₁, C₁, _, hC₁⟩ := Seminorm.bound_of_continuous hp ((p β).comp L₁.toLinearMap)
    ((hp.continuous_seminorm β).comp L₁.continuous)
  obtain ⟨s₂, C₂, _, hC₂⟩ := Seminorm.bound_of_continuous hp ((p β).comp L₂.toLinearMap)
    ((hp.continuous_seminorm β).comp L₂.continuous)
  obtain ⟨γ, hγ⟩ := hdir.exists_finset_sup_le (insert β (s₁ ∪ s₂))
  have hβ_γ : p β ≤ p γ := le_trans (Finset.le_sup (Finset.mem_insert_self β _)) hγ
  have hs₁_γ : s₁.sup p ≤ p γ :=
    le_trans (Finset.sup_mono (Set.Subset.trans Finset.subset_union_left
      (Finset.subset_insert β _))) hγ
  have hs₂_γ : s₂.sup p ≤ p γ :=
    le_trans (Finset.sup_mono (Set.Subset.trans Finset.subset_union_right
      (Finset.subset_insert β _))) hγ
  let d : ℝ := max 1 (max (C₁ : ℝ) (C₂ : ℝ))
  refine ⟨γ, d, le_max_left _ _, fun x ↦ hβ_γ x, fun x ↦ ?_, fun x ↦ ?_⟩
  · calc p β (L₁ x) ≤ (C₁ : ℝ) * (s₁.sup p) x := hC₁ x
      _ ≤ (C₁ : ℝ) * p γ x := mul_le_mul_of_nonneg_left (hs₁_γ x) C₁.coe_nonneg
      _ ≤ d * p γ x := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) (apply_nonneg (p γ) x)
  · calc p β (L₂ x) ≤ (C₂ : ℝ) * (s₂.sup p) x := hC₂ x
      _ ≤ (C₂ : ℝ) * p γ x := mul_le_mul_of_nonneg_left (hs₂_γ x) C₂.coe_nonneg
      _ ≤ d * p γ x := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) (apply_nonneg (p γ) x)

/-- Shadowing theorem for invertible generalized hyperbolic operators on locally convex spaces
generated by an upward-directed family of complete seminorms whose kernels are bijectively
`T`-invariant. -/
theorem hasShadowingTVS_of_isCompleteSeminorm [T2Space X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (hcomp : ∀ i : ι, IsCompleteSeminorm (p i)) (T : X ≃L[𝕜] X)
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X))
    (hker : ∀ i : ι, T '' (seminormKer (p i) : Set X) = (seminormKer (p i) : Set X)) :
    HasShadowingTVS T := by
  by_cases hι : Nonempty ι
  · intro V hV
    obtain ⟨s₀, ε, hε, hball₀⟩ := (hp.mem_nhds_iff 0 V).mp hV
    obtain ⟨θ, hθ_sup⟩ := hdir.exists_finset_sup_le s₀
    have hball : (p θ).ball 0 ε ⊆ V := fun x hx ↦ hball₀ (by
      rw [mem_seminorm_ball_zero_iff] at hx ⊢
      exact lt_of_le_of_lt (hθ_sup x) hx)
    obtain ⟨α, a, _, hθ_α, hT_θ, _⟩ :=
      exists_directed_bound_two hp hdir θ (T : X →L[𝕜] X) (T.symm : X →L[𝕜] X)
    obtain ⟨M, N, hMN⟩ := hgh
    obtain ⟨hsum, _, _, hdec⟩ :=
      ((isGenHyperbolicSplitting_iff_with hp hdir (T : X →L[𝕜] X) M N).trans
        (isGenHyperbolicSplittingWith_cle_iff p T M N)).mp hMN
    obtain ⟨β, c, hc_pos, t, ht, hbound⟩ := hdec α
    obtain ⟨γ, d, hd_ge, _, hpM_γ, hpN_γ⟩ :=
      exists_directed_bound_two hp hdir β hsum.pM hsum.pN
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge
    obtain ⟨η, b, hb_ge, hγ_η, hTsym_γ⟩ :=
      exists_directed_bound_one hp hdir γ (T.symm : X →L[𝕜] X)
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    let δ : ℝ := (1 - t) * ε / (3 * b * c * d)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨(p η).ball 0 δ, Seminorm.ball_mem_nhds (hp.continuous_seminorm η) hδ_pos,
      fun x hx ↦ ?_⟩
    let y : ℕ → X := fun j ↦ x (j + 1) - T (x j)
    let z : ℕ → X := fun j ↦ x (-(j : ℤ) - 1) - T.symm (x (-(j : ℤ)))
    have hy_γ : ∀ j : ℕ, p γ (y j) ≤ δ := fun j ↦ by
      have hmem := hx j
      rw [mem_seminorm_ball_zero_iff] at hmem
      have hneg : -(T (x j) - x ((j : ℤ) + 1)) = y j := by dsimp [y]; abel
      exact le_trans (hγ_η (y j)) (le_of_lt (by rwa [← map_neg_eq_map, hneg] at hmem))
    have hz_γ : ∀ j : ℕ, p γ (z j) ≤ b * δ := fun j ↦ by
      have hmem := hx (-(j : ℤ) - 1)
      rw [mem_seminorm_ball_zero_iff] at hmem
      have hj1 : -(j : ℤ) - 1 + 1 = -(j : ℤ) := by omega
      rw [hj1] at hmem
      have hz_eq : z j = T.symm (T (x (-(j : ℤ) - 1)) - x (-(j : ℤ))) := by
        dsimp [z]; rw [map_sub, T.symm_apply_apply]
      calc p γ (z j) = p γ (T.symm (T (x (-(j : ℤ) - 1)) - x (-(j : ℤ)))) := by rw [hz_eq]
        _ ≤ b * p η (T (x (-(j : ℤ) - 1)) - x (-(j : ℤ))) := hTsym_γ _
        _ ≤ b * δ := mul_le_mul_of_nonneg_left (le_of_lt hmem) hb_pos.le
    let u : ℕ → X := fun k ↦ ∑ j ∈ Finset.range k, (T.symm ^ (j + 1)) (hsum.pN (y j))
    let v : ℕ → X := fun k ↦ ∑ j ∈ Finset.range k, (T ^ (j + 1)) (hsum.pM (z j))
    have hu_cauchy : ∀ m : ℤ, IsSeminormCauchy (p α) fun k ↦ (T ^ m) (u k) := by
      intro m
      have hmap : (fun k ↦ (T ^ m) (u k)) =
          fun k ↦ ∑ j ∈ Finset.range k, (T ^ m) ((T.symm ^ (j + 1)) (hsum.pN (y j))) :=
        funext fun k ↦ by dsimp [u]; rw [map_sum]
      rw [hmap]
      refine isSeminormCauchy_partialSum ?_
      let M₀ : ℕ := m.toNat
      rw [← summable_nat_add_iff M₀]
      have hgeom : Summable fun r : ℕ ↦ (c * d * δ) * t ^ r :=
        (summable_geometric_of_lt_one ht.1.le ht.2).mul_left _
      refine Summable.of_nonneg_of_le (fun r ↦ apply_nonneg (p α) _) (fun r ↦ ?_) hgeom
      let n : ℕ := ((r + M₀ : ℕ) + 1 - m).toNat
      have hn_eq : m + (-(r + M₀ + 1 : ℤ)) = -(n : ℤ) := by omega
      have hnr : r ≤ n := by omega
      have hzpow : (T ^ m) ((T.symm ^ ((r + M₀) + 1)) (hsum.pN (y (r + M₀)))) =
          (T.symm ^ n) (hsum.pN (y (r + M₀))) := by
        have h1 : (T.symm ^ ((r + M₀) + 1)) = T ^ (-(r + M₀ + 1 : ℤ)) := by
          change T⁻¹ ^ ((r + M₀) + 1) = _; rw [← zpow_natCast, inv_zpow, zpow_neg]; rfl
        have h2 : (T.symm ^ n) = T ^ (-(n : ℤ)) := by
          change T⁻¹ ^ n = _; rw [← zpow_natCast, inv_zpow, zpow_neg]
        rw [h1, h2, ← cle_mul_apply, ← zpow_add, hn_eq]
      calc p α ((T ^ m) ((T.symm ^ ((r + M₀) + 1)) (hsum.pN (y (r + M₀)))))
          = p α ((T.symm ^ n) (hsum.pN (y (r + M₀)))) := by rw [hzpow]
        _ ≤ c * t ^ n * p β (hsum.pN (y (r + M₀))) := (hbound n).2 ⟨_, hsum.pN_mem _⟩
        _ ≤ c * t ^ r * (d * p γ (y (r + M₀))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2.le hnr)
              hc_pos.le) (hpN_γ _) (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le r))
        _ ≤ c * t ^ r * (d * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le)
              (mul_nonneg hc_pos.le (pow_nonneg ht.1.le r))
        _ = (c * d * δ) * t ^ r := by ring
    have hv_cauchy : ∀ m : ℤ, IsSeminormCauchy (p α) fun k ↦ (T ^ m) (v k) := by
      intro m
      have hmap : (fun k ↦ (T ^ m) (v k)) =
          fun k ↦ ∑ j ∈ Finset.range k, (T ^ m) ((T ^ (j + 1)) (hsum.pM (z j))) :=
        funext fun k ↦ by dsimp [v]; rw [map_sum]
      rw [hmap]
      refine isSeminormCauchy_partialSum ?_
      let M₀ : ℕ := (-m).toNat
      rw [← summable_nat_add_iff M₀]
      have hgeom : Summable fun r : ℕ ↦ (b * c * d * δ) * t ^ r :=
        (summable_geometric_of_lt_one ht.1.le ht.2).mul_left _
      refine Summable.of_nonneg_of_le (fun r ↦ apply_nonneg (p α) _) (fun r ↦ ?_) hgeom
      let n : ℕ := (m + ((r + M₀ : ℕ) + 1 : ℤ)).toNat
      have hn_eq : m + ((r + M₀ : ℕ) + 1 : ℤ) = (n : ℤ) := by omega
      have hnr : r ≤ n := by omega
      have hzpow : (T ^ m) ((T ^ ((r + M₀) + 1)) (hsum.pM (z (r + M₀)))) =
          (T ^ n) (hsum.pM (z (r + M₀))) := by
        rw [← zpow_natCast T ((r + M₀) + 1), ← cle_mul_apply, ← zpow_add]
        push_cast at hn_eq ⊢
        rw [hn_eq, zpow_natCast]
      calc p α ((T ^ m) ((T ^ ((r + M₀) + 1)) (hsum.pM (z (r + M₀)))))
          = p α ((T ^ n) (hsum.pM (z (r + M₀)))) := by rw [hzpow]
        _ ≤ c * t ^ n * p β (hsum.pM (z (r + M₀))) := (hbound n).1 ⟨_, hsum.pM_mem _⟩
        _ ≤ c * t ^ r * (d * p γ (z (r + M₀))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2.le hnr)
              hc_pos.le) (hpM_γ _) (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le r))
        _ ≤ c * t ^ r * (d * (b * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz_γ _) hd_pos.le)
              (mul_nonneg hc_pos.le (pow_nonneg ht.1.le r))
        _ = (b * c * d * δ) * t ^ r := by ring
    choose pm hpm using fun m ↦ hcomp α _ (hu_cauchy m)
    choose qm hqm using fun m ↦ hcomp α _ (hv_cauchy m)
    have hker_mem := (Dynamics.image_coe_eq_iff_mem_and_symm_mem T (seminormKer (p θ))).mp (hker θ)
    have hker_step : ∀ (w : ℕ → X) (lm : ℤ → X),
        (∀ m : ℤ, Filter.Tendsto (fun k ↦ p α ((T ^ m) (w k) - lm m)) Filter.atTop (𝓝 0)) →
        ∀ m : ℤ, Filter.Tendsto (fun k ↦ p θ ((T ^ m) (w k) - (T ^ m) (lm 0)))
          Filter.atTop (𝓝 0) := by
      intro w lm hlm
      have hstep : ∀ m : ℤ, T (lm m) - lm (m + 1) ∈ seminormKer (p θ) := fun m ↦ by
        have ht1 : Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (w k) - T (lm m)))
            Filter.atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ ?_)
            (by simpa only [mul_zero] using (hlm m).const_mul a)
          have hpow : (T ^ (m + 1)) (w k) - T (lm m) = T ((T ^ m) (w k) - lm m) := by
            rw [zpow_add_one, cle_mul_apply, map_sub]
            congr 1
            change (T ^ m) ((T ^ (1 : ℤ)) (w k)) = (T ^ (1 : ℤ)) ((T ^ m) (w k))
            rw [← cle_mul_apply, ← zpow_add, add_comm m 1, zpow_add, cle_mul_apply]
          rw [hpow]; exact hT_θ _
        have ht2 : Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (w k) - lm (m + 1)))
            Filter.atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ hθ_α _) (hlm (m + 1))
        have hmem_set : T (lm m) ∈
            {r : X | Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (w k) - r)) Filter.atTop (𝓝 0)} :=
          ht1
        rwa [setOf_tendsto_seminorm_sub_eq ht2] at hmem_set
      have hker_all : ∀ m : ℤ, (T ^ m) (lm 0) - lm m ∈ seminormKer (p θ) := by
        have hnat : ∀ n : ℕ, (T ^ (n : ℤ)) (lm 0) - lm n ∈ seminormKer (p θ) := by
          intro n
          induction n with
          | zero => simp [cle_one_apply]
          | succ n ih =>
            have hdecomp : (T ^ ((n + 1 : ℕ) : ℤ)) (lm 0) - lm ((n + 1 : ℕ) : ℤ) =
                T ((T ^ (n : ℤ)) (lm 0) - lm n) + (T (lm n) - lm ((n : ℤ) + 1)) := by
              push_cast; rw [zpow_add_one, cle_mul_apply, map_sub]
              have hcomm : (T ^ (n : ℤ)) (T (lm 0)) = T ((T ^ (n : ℤ)) (lm 0)) := by
                change (T ^ (n : ℤ)) ((T ^ (1 : ℤ)) (lm 0)) = (T ^ (1 : ℤ)) ((T ^ (n : ℤ)) (lm 0))
                rw [← cle_mul_apply, ← zpow_add, add_comm (n : ℤ) 1, zpow_add, cle_mul_apply]
              rw [hcomm]
              abel
            rw [hdecomp]
            exact Submodule.add_mem _ (hker_mem.1 _ ih) (hstep n)
        have hneg : ∀ n : ℕ, (T ^ (-(n : ℤ))) (lm 0) - lm (-(n : ℤ)) ∈ seminormKer (p θ) := by
          intro n
          induction n with
          | zero => simp [cle_one_apply]
          | succ n ih =>
            have h1 := hker_mem.2 _ (hstep (-(n : ℤ) - 1))
            have hj1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
            rw [map_sub, T.symm_apply_apply, hj1] at h1
            have h2 := hker_mem.2 _ ih
            rw [map_sub] at h2
            have hz : T.symm ((T ^ (-(n : ℤ))) (lm 0)) = (T ^ (-((n + 1 : ℕ) : ℤ))) (lm 0) := by
              have hexp : -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) := by omega
              rw [hexp, zpow_add, cle_mul_apply, zpow_neg_one]; rfl
            rw [hz] at h2
            have hsub_ker := Submodule.sub_mem _ h2 h1
            have halg : (T ^ (-((n + 1 : ℕ) : ℤ))) (lm 0) - T.symm (lm (-(n : ℤ))) -
                (lm (-(n : ℤ) - 1) - T.symm (lm (-(n : ℤ)))) =
                (T ^ (-((n + 1 : ℕ) : ℤ))) (lm 0) - lm (-((n + 1 : ℕ) : ℤ)) := by
              have he : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
              rw [he]; abel
            rwa [halg] at hsub_ker
        intro m
        cases m with
        | ofNat n => exact hnat n
        | negSucc n =>
          have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
          rw [he]; exact hneg (n + 1)
      intro m
      have ht_lm : Filter.Tendsto (fun k ↦ p θ ((T ^ m) (w k) - lm m)) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ hθ_α _) (hlm m)
      have hmem_coset : (T ^ m) (lm 0) ∈ {r : X | r - lm m ∈ seminormKer (p θ)} := hker_all m
      rwa [← setOf_tendsto_seminorm_sub_eq ht_lm] at hmem_coset
    have hp_θ := hker_step u pm hpm
    have hq_θ := hker_step v qm hqm
    let a_shad : X := x 0 + pm 0 + qm 0
    refine ⟨a_shad, fun m ↦ hball ?_⟩
    rw [mem_seminorm_ball_zero_iff]
    let K_bound : ℝ := b * c * d * δ * ((1 - t)⁻¹ + 2 * t * (1 - t)⁻¹)
    have hK_lt_eps : K_bound < ε := by
      have heq : K_bound = ((1 + 2 * t) / 3) * ε := by
        dsimp [K_bound, δ]
        field_simp [hb_pos.ne', hc_pos.ne', hd_pos.ne', h1t_pos.ne']
      rw [heq]
      have h12t : (1 + 2 * t) / 3 < 1 := by linarith [ht.2]
      calc ((1 + 2 * t) / 3) * ε < 1 * ε := mul_lt_mul_of_pos_right h12t hε
        _ = ε := one_mul ε
    have h_approx : ∀ k ≥ m.natAbs, p α (x m - (T ^ m) (x 0 + u k + v k)) ≤ K_bound := by
      intro k hk
      cases m with
      | ofNat n =>
        have hnk : n ≤ k := hk
        have htel := chain_telescope_sum (T : X →L[𝕜] X) hsum.pM hsum.pN hsum.pM_add_pN
          (fun i ↦ x i) y (fun _ ↦ rfl)
          (fun r i ↦ (T.symm ^ r) (hsum.pN (y i)))
          (fun _ ↦ by simp [cle_one_apply])
          (fun r i ↦ by rw [pow_succ', cle_mul_apply]; exact T.apply_symm_apply _) hnk
        have htel' : x (n : ℤ) - ((T : X →L[𝕜] X) ^ n) (x 0 + u k) =
            (∑ j ∈ Finset.range n, ((T : X →L[𝕜] X) ^ j) (hsum.pM (y (n - 1 - j)))) -
              ∑ j ∈ Finset.range (k - n), (T.symm ^ (j + 1)) (hsum.pN (y (n + j))) := by
          simpa only [u, Int.ofNat_eq_natCast, Nat.cast_zero] using htel
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        have hsplit : x (n : ℤ) - (T ^ n) (x 0 + u k + v k) =
            (x (n : ℤ) - ((T : X →L[𝕜] X) ^ n) (x 0 + u k)) - (T ^ n) (v k) := by
          rw [Dynamics.cle_pow_apply_eq_clm_pow_apply, map_add, map_add]
          rw [Dynamics.cle_pow_apply_eq_clm_pow_apply]
          abel
        have hb1 : p α (x (n : ℤ) - ((T : X →L[𝕜] X) ^ n) (x 0 + u k)) ≤
            b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) := by
          rw [htel']
          have hs1 : ∑ j ∈ Finset.range n, p α (((T : X →L[𝕜] X) ^ j) (hsum.pM (y (n - 1 - j)))) ≤
              b * c * d * δ * (1 - t)⁻¹ := by
            calc ∑ j ∈ Finset.range n, p α (((T : X →L[𝕜] X) ^ j) (hsum.pM (y (n - 1 - j))))
                ≤ ∑ j ∈ Finset.range n, b * c * d * δ * t ^ j := Finset.sum_le_sum fun j _ ↦ by
                  rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply]
                  have h1 := (hbound j).1 (hsum.projM (y (n - 1 - j)))
                  have h2 : p β (hsum.pM (y (n - 1 - j))) ≤ b * (d * δ) :=
                    calc p β (hsum.pM (y (n - 1 - j))) ≤ d * p γ (y (n - 1 - j)) := hpM_γ _
                      _ ≤ d * δ := mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le
                      _ = 1 * (d * δ) := (one_mul _).symm
                      _ ≤ b * (d * δ) :=
                          mul_le_mul_of_nonneg_right hb_ge (mul_nonneg hd_pos.le hδ_pos.le)
                  calc p α ((T ^ j) (hsum.pM (y (n - 1 - j))))
                      ≤ c * t ^ j * p β (hsum.pM (y (n - 1 - j))) := h1
                    _ ≤ c * t ^ j * (b * (d * δ)) :=
                        mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
                    _ = b * c * d * δ * t ^ j := by ring
              _ = b * c * d * δ * ∑ j ∈ Finset.range n, t ^ j := (Finset.mul_sum _ _ _).symm
              _ ≤ b * c * d * δ * (1 - t)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht n)
                    (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le) hδ_pos.le)
          have hs2 : ∑ j ∈ Finset.range (k - n), p α ((T.symm ^ (j + 1)) (hsum.pN (y (n + j)))) ≤
              b * c * d * δ * (t * (1 - t)⁻¹) := by
            calc ∑ j ∈ Finset.range (k - n), p α ((T.symm ^ (j + 1)) (hsum.pN (y (n + j))))
                ≤ ∑ j ∈ Finset.range (k - n), (b * c * d * δ * t) * t ^ j :=
                  Finset.sum_le_sum fun j _ ↦ by
                    have h1 := (hbound (j + 1)).2 (hsum.projN (y (n + j)))
                    have h2 : p β (hsum.pN (y (n + j))) ≤ b * (d * δ) :=
                      calc p β (hsum.pN (y (n + j))) ≤ d * p γ (y (n + j)) := hpN_γ _
                        _ ≤ d * δ := mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le
                        _ = 1 * (d * δ) := (one_mul _).symm
                        _ ≤ b * (d * δ) :=
                            mul_le_mul_of_nonneg_right hb_ge (mul_nonneg hd_pos.le hδ_pos.le)
                    calc p α ((T.symm ^ (j + 1)) (hsum.pN (y (n + j))))
                        ≤ c * t ^ (j + 1) * p β (hsum.pN (y (n + j))) := h1
                      _ ≤ c * t ^ (j + 1) * (b * (d * δ)) :=
                          mul_le_mul_of_nonneg_left h2
                            (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (j + 1)))
                      _ = (b * c * d * δ * t) * t ^ j := by rw [pow_succ]; ring
              _ = (b * c * d * δ * t) * ∑ j ∈ Finset.range (k - n), t ^ j :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ (b * c * d * δ * t) * (1 - t)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht (k - n))
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le)
                      hδ_pos.le) ht.1.le)
              _ = b * c * d * δ * (t * (1 - t)⁻¹) := by ring
          calc p α ((∑ j ∈ Finset.range n, ((T : X →L[𝕜] X) ^ j) (hsum.pM (y (n - 1 - j)))) -
                ∑ j ∈ Finset.range (k - n), (T.symm ^ (j + 1)) (hsum.pN (y (n + j))))
              ≤ (∑ j ∈ Finset.range n, p α (((T : X →L[𝕜] X) ^ j) (hsum.pM (y (n - 1 - j))))) +
                  ∑ j ∈ Finset.range (k - n), p α ((T.symm ^ (j + 1)) (hsum.pN (y (n + j)))) :=
                le_trans (map_sub_le_add (p α) _ _)
                  (add_le_add (seminorm_sum_le (p α) _ _) (seminorm_sum_le (p α) _ _))
            _ ≤ b * c * d * δ * (1 - t)⁻¹ + b * c * d * δ * (t * (1 - t)⁻¹) :=
                add_le_add hs1 hs2
            _ = b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) := by ring
        have hb2 : p α ((T ^ n) (v k)) ≤ b * c * d * δ * (t * (1 - t)⁻¹) := by
          dsimp [v]; rw [map_sum]
          calc p α (∑ j ∈ Finset.range k, (T ^ n) ((T ^ (j + 1)) (hsum.pM (z j))))
              ≤ ∑ j ∈ Finset.range k, p α ((T ^ n) ((T ^ (j + 1)) (hsum.pM (z j)))) :=
                seminorm_sum_le (p α) _ _
            _ ≤ ∑ j ∈ Finset.range k, (b * c * d * δ * t) * t ^ j := Finset.sum_le_sum fun j _ ↦ by
                have hpow_cle : (T ^ n) ((T ^ (j + 1)) (hsum.pM (z j))) =
                    (T ^ (n + (j + 1))) (hsum.pM (z j)) := by
                  rw [← cle_mul_apply, ← pow_add]
                rw [hpow_cle]
                have h1 := (hbound (n + (j + 1))).1 (hsum.projM (z j))
                have hpow_le : t ^ (n + (j + 1)) ≤ t ^ (j + 1) :=
                  pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_add_left _ _)
                have h2 : p β (hsum.pM (z j)) ≤ d * (b * δ) :=
                  le_trans (hpM_γ _) (mul_le_mul_of_nonneg_left (hz_γ j) hd_pos.le)
                calc p α ((T ^ (n + (j + 1))) (hsum.pM (z j)))
                    ≤ c * t ^ (n + (j + 1)) * p β (hsum.pM (z j)) := h1
                  _ ≤ c * t ^ (j + 1) * (d * (b * δ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hc_pos.le) h2
                        (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (j + 1)))
                  _ = (b * c * d * δ * t) * t ^ j := by rw [pow_succ]; ring
            _ = (b * c * d * δ * t) * ∑ j ∈ Finset.range k, t ^ j := (Finset.mul_sum _ _ _).symm
            _ ≤ (b * c * d * δ * t) * (1 - t)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht k)
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le)
                    hδ_pos.le) ht.1.le)
            _ = b * c * d * δ * (t * (1 - t)⁻¹) := by ring
        calc p α (x (n : ℤ) - (T ^ n) (x 0 + u k + v k))
            ≤ p α (x (n : ℤ) - ((T : X →L[𝕜] X) ^ n) (x 0 + u k)) + p α ((T ^ n) (v k)) := by
              rw [hsplit]; exact map_sub_le_add (p α) _ _
          _ ≤ b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) + b * c * d * δ * (t * (1 - t)⁻¹) :=
              add_le_add hb1 hb2
          _ = K_bound := by dsimp [K_bound]; ring
      | negSucc r =>
        let n : ℕ := r + 1
        have hnk : n ≤ k := hk
        have hneg_eq : Int.negSucc r = -(n : ℤ) := rfl
        rw [hneg_eq]
        have hzpow_symm : T ^ (-(n : ℤ)) = T.symm ^ n := by
          change T ^ (-(n : ℤ)) = T⁻¹ ^ n; rw [zpow_neg, ← inv_zpow, zpow_natCast]
        rw [hzpow_symm]
        have hdecomp_rev : ∀ w, hsum.pN w + hsum.pM w = w := fun w ↦ by
          rw [add_comm]; exact hsum.pM_add_pN w
        have htel := chain_telescope_sum (T.symm : X →L[𝕜] X) hsum.pN hsum.pM hdecomp_rev
          (fun i ↦ x (-(i : ℤ))) z (fun i ↦ by
            dsimp [z]
            have hi : -((i : ℤ) + 1) = -(i : ℤ) - 1 := by omega
            rw [hi])
          (fun s i ↦ (T ^ s) (hsum.pM (z i)))
          (fun _ ↦ by simp [cle_one_apply])
          (fun s i ↦ by rw [pow_succ', cle_mul_apply]; exact T.symm_apply_apply _) hnk
        have htel' : x (-(n : ℤ)) - ((T.symm : X →L[𝕜] X) ^ n) (x 0 + v k) =
            (∑ j ∈ Finset.range n, ((T.symm : X →L[𝕜] X) ^ j) (hsum.pN (z (n - 1 - j)))) -
              ∑ j ∈ Finset.range (k - n), (T ^ (j + 1)) (hsum.pM (z (n + j))) := by
          simpa only [Nat.cast_zero, neg_zero, v] using htel
        have hsplit : x (-(n : ℤ)) - (T.symm ^ n) (x 0 + u k + v k) =
            (x (-(n : ℤ)) - ((T.symm : X →L[𝕜] X) ^ n) (x 0 + v k)) - (T.symm ^ n) (u k) := by
          rw [Dynamics.cle_pow_apply_eq_clm_pow_apply, map_add, map_add, map_add]
          rw [Dynamics.cle_pow_apply_eq_clm_pow_apply]
          abel
        have hb1 : p α (x (-(n : ℤ)) - ((T.symm : X →L[𝕜] X) ^ n) (x 0 + v k)) ≤
            b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) := by
          rw [htel']
          have hs1 : ∑ j ∈ Finset.range n,
              p α (((T.symm : X →L[𝕜] X) ^ j) (hsum.pN (z (n - 1 - j)))) ≤
              b * c * d * δ * (1 - t)⁻¹ := by
            calc ∑ j ∈ Finset.range n, p α (((T.symm : X →L[𝕜] X) ^ j) (hsum.pN (z (n - 1 - j))))
                ≤ ∑ j ∈ Finset.range n, b * c * d * δ * t ^ j := Finset.sum_le_sum fun j _ ↦ by
                  rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply]
                  have h1 := (hbound j).2 (hsum.projN (z (n - 1 - j)))
                  have h2 : p β (hsum.pN (z (n - 1 - j))) ≤ d * (b * δ) :=
                    le_trans (hpN_γ _) (mul_le_mul_of_nonneg_left (hz_γ _) hd_pos.le)
                  calc p α ((T.symm ^ j) (hsum.pN (z (n - 1 - j))))
                      ≤ c * t ^ j * p β (hsum.pN (z (n - 1 - j))) := h1
                    _ ≤ c * t ^ j * (d * (b * δ)) :=
                        mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
                    _ = b * c * d * δ * t ^ j := by ring
              _ = b * c * d * δ * ∑ j ∈ Finset.range n, t ^ j := (Finset.mul_sum _ _ _).symm
              _ ≤ b * c * d * δ * (1 - t)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht n)
                    (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le) hδ_pos.le)
          have hs2 : ∑ j ∈ Finset.range (k - n), p α ((T ^ (j + 1)) (hsum.pM (z (n + j)))) ≤
              b * c * d * δ * (t * (1 - t)⁻¹) := by
            calc ∑ j ∈ Finset.range (k - n), p α ((T ^ (j + 1)) (hsum.pM (z (n + j))))
                ≤ ∑ j ∈ Finset.range (k - n), (b * c * d * δ * t) * t ^ j :=
                  Finset.sum_le_sum fun j _ ↦ by
                    have h1 := (hbound (j + 1)).1 (hsum.projM (z (n + j)))
                    have h2 : p β (hsum.pM (z (n + j))) ≤ d * (b * δ) :=
                      le_trans (hpM_γ _) (mul_le_mul_of_nonneg_left (hz_γ _) hd_pos.le)
                    calc p α ((T ^ (j + 1)) (hsum.pM (z (n + j))))
                        ≤ c * t ^ (j + 1) * p β (hsum.pM (z (n + j))) := h1
                      _ ≤ c * t ^ (j + 1) * (d * (b * δ)) :=
                          mul_le_mul_of_nonneg_left h2
                            (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (j + 1)))
                      _ = (b * c * d * δ * t) * t ^ j := by rw [pow_succ]; ring
              _ = (b * c * d * δ * t) * ∑ j ∈ Finset.range (k - n), t ^ j :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ (b * c * d * δ * t) * (1 - t)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht (k - n))
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le)
                      hδ_pos.le) ht.1.le)
              _ = b * c * d * δ * (t * (1 - t)⁻¹) := by ring
          calc p α ((∑ j ∈ Finset.range n,
                  ((T.symm : X →L[𝕜] X) ^ j) (hsum.pN (z (n - 1 - j)))) -
                ∑ j ∈ Finset.range (k - n), (T ^ (j + 1)) (hsum.pM (z (n + j))))
              ≤ (∑ j ∈ Finset.range n,
                  p α (((T.symm : X →L[𝕜] X) ^ j) (hsum.pN (z (n - 1 - j))))) +
                ∑ j ∈ Finset.range (k - n), p α ((T ^ (j + 1)) (hsum.pM (z (n + j)))) :=
                le_trans (map_sub_le_add (p α) _ _)
                  (add_le_add (seminorm_sum_le (p α) _ _) (seminorm_sum_le (p α) _ _))
            _ ≤ b * c * d * δ * (1 - t)⁻¹ + b * c * d * δ * (t * (1 - t)⁻¹) :=
                add_le_add hs1 hs2
            _ = b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) := by ring
        have hb2 : p α ((T.symm ^ n) (u k)) ≤ b * c * d * δ * (t * (1 - t)⁻¹) := by
          dsimp [u]; rw [map_sum]
          calc p α (∑ j ∈ Finset.range k, (T.symm ^ n) ((T.symm ^ (j + 1)) (hsum.pN (y j))))
              ≤ ∑ j ∈ Finset.range k, p α ((T.symm ^ n) ((T.symm ^ (j + 1)) (hsum.pN (y j)))) :=
                seminorm_sum_le (p α) _ _
            _ ≤ ∑ j ∈ Finset.range k, (b * c * d * δ * t) * t ^ j := Finset.sum_le_sum fun j _ ↦ by
                have hpow_cle : (T.symm ^ n) ((T.symm ^ (j + 1)) (hsum.pN (y j))) =
                    (T.symm ^ (n + (j + 1))) (hsum.pN (y j)) := by
                  rw [← cle_mul_apply, ← pow_add]
                rw [hpow_cle]
                have h1 := (hbound (n + (j + 1))).2 (hsum.projN (y j))
                have hpow_le : t ^ (n + (j + 1)) ≤ t ^ (j + 1) :=
                  pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_add_left _ _)
                have h2 : p β (hsum.pN (y j)) ≤ b * (d * δ) :=
                  calc p β (hsum.pN (y j)) ≤ d * p γ (y j) := hpN_γ _
                    _ ≤ d * δ := mul_le_mul_of_nonneg_left (hy_γ j) hd_pos.le
                    _ = 1 * (d * δ) := (one_mul _).symm
                    _ ≤ b * (d * δ) := mul_le_mul_of_nonneg_right hb_ge (by positivity)
                calc p α ((T.symm ^ (n + (j + 1))) (hsum.pN (y j)))
                    ≤ c * t ^ (n + (j + 1)) * p β (hsum.pN (y j)) := h1
                  _ ≤ c * t ^ (j + 1) * (b * (d * δ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hc_pos.le) h2
                        (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (j + 1)))
                  _ = (b * c * d * δ * t) * t ^ j := by rw [pow_succ]; ring
            _ = (b * c * d * δ * t) * ∑ j ∈ Finset.range k, t ^ j := (Finset.mul_sum _ _ _).symm
            _ ≤ (b * c * d * δ * t) * (1 - t)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht k)
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le hc_pos.le) hd_pos.le)
                    hδ_pos.le) ht.1.le)
            _ = b * c * d * δ * (t * (1 - t)⁻¹) := by ring
        calc p α (x (-(n : ℤ)) - (T.symm ^ n) (x 0 + u k + v k))
            ≤ p α (x (-(n : ℤ)) - ((T.symm : X →L[𝕜] X) ^ n) (x 0 + v k)) +
                p α ((T.symm ^ n) (u k)) := by rw [hsplit]; exact map_sub_le_add (p α) _ _
          _ ≤ b * c * d * δ * ((1 - t)⁻¹ + t * (1 - t)⁻¹) + b * c * d * δ * (t * (1 - t)⁻¹) :=
              add_le_add hb1 hb2
          _ = K_bound := by dsimp [K_bound]; ring
    have hgap : 0 < (ε - K_bound) / 2 := half_pos (sub_pos.mpr hK_lt_eps)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hp_θ m) ((ε - K_bound) / 2) hgap
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hq_θ m) ((ε - K_bound) / 2) hgap
    let k : ℕ := max m.natAbs (max N₁ N₂)
    have h1 := hN₁ k (le_trans (le_max_left N₁ N₂) (le_max_right _ _))
    have h2 := hN₂ k (le_trans (le_max_right N₁ N₂) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p θ) _)] at h1 h2
    have htri : x m - (T ^ m) a_shad =
        (x m - (T ^ m) (x 0 + u k + v k)) + ((T ^ m) (u k) - (T ^ m) (pm 0)) +
          ((T ^ m) (v k) - (T ^ m) (qm 0)) := by
      dsimp [a_shad]; rw [map_add, map_add, map_add, map_add]; abel
    calc p θ (x m - (T ^ m) a_shad)
        ≤ p θ (x m - (T ^ m) (x 0 + u k + v k)) +
            p θ ((T ^ m) (u k) - (T ^ m) (pm 0)) +
            p θ ((T ^ m) (v k) - (T ^ m) (qm 0)) := by
            rw [htri]
            exact le_trans (map_add_le_add (p θ) _ _)
              (add_le_add_left (map_add_le_add (p θ) _ _) _)
      _ ≤ K_bound + p θ ((T ^ m) (u k) - (T ^ m) (pm 0)) +
            p θ ((T ^ m) (v k) - (T ^ m) (qm 0)) :=
            add_le_add_left (add_le_add_left
              (le_trans (hθ_α _) (h_approx k (le_max_left _ _))) _) _
      _ < K_bound + (ε - K_bound) / 2 + (ε - K_bound) / 2 :=
            add_lt_add (add_lt_add_right h1 _) h2
      _ = ε := by linarith
  · have hsub : Subsingleton X := ⟨fun x y ↦ by
      by_contra hxy
      obtain ⟨i, _⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hxy)
      exact hι ⟨i⟩⟩
    refine fun V hV ↦ ⟨Set.univ, Filter.univ_mem, fun x _ ↦ ⟨0, fun j ↦ ?_⟩⟩
    rw [Subsingleton.elim (x j - (T ^ j) 0) 0]
    exact mem_of_mem_nhds hV

/-- Positive shadowing theorem for generalized hyperbolic operators on locally convex spaces
generated by an upward-directed family of complete seminorms whose kernels are forward
`T`-invariant. -/
theorem hasPositiveShadowingTVS_of_isCompleteSeminorm [T2Space X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p)
    (hcomp : ∀ i : ι, IsCompleteSeminorm (p i)) (T : X →L[𝕜] X)
    (hgh : IsGenHyperbolic T)
    (hker : ∀ i : ι, ∀ x ∈ seminormKer (p i), T x ∈ seminormKer (p i)) :
    HasPositiveShadowingTVS T := by
  by_cases hι : Nonempty ι
  · intro V hV
    obtain ⟨s₀, ε, hε, hball₀⟩ := (hp.mem_nhds_iff 0 V).mp hV
    obtain ⟨θ, hθ_sup⟩ := hdir.exists_finset_sup_le s₀
    have hball : (p θ).ball 0 ε ⊆ V := fun x hx ↦ hball₀ (by
      rw [mem_seminorm_ball_zero_iff] at hx ⊢
      exact lt_of_le_of_lt (hθ_sup x) hx)
    obtain ⟨α, a, _, hθ_α, hT_θ⟩ := exists_directed_bound_one hp hdir θ T
    obtain ⟨M, N, hMN⟩ := hgh
    obtain ⟨hsum, _, hN, e, he, hdec⟩ :=
      (isGenHyperbolicSplitting_iff_with hp hdir T M N).mp hMN
    let S : N →L[𝕜] N := backwardRightInverse hN e
    obtain ⟨β, c, hc_pos, t, ht, hbound⟩ := hdec α
    obtain ⟨γ, d, hd_ge, _, hpM_γ, hpN_γ⟩ :=
      exists_directed_bound_two hp hdir β hsum.pM hsum.pN
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    let δ : ℝ := (1 - t) * ε / (3 * c * d)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨(p γ).ball 0 δ, Seminorm.ball_mem_nhds (hp.continuous_seminorm γ) hδ_pos,
      fun x hx ↦ ?_⟩
    let y : ℕ → X := fun j ↦ x (j + 1) - T (x j)
    have hy_γ : ∀ j : ℕ, p γ (y j) ≤ δ := fun j ↦ by
      have hmem := hx j
      rw [mem_seminorm_ball_zero_iff] at hmem
      have hneg : -(T (x j) - x (j + 1)) = y j := by dsimp [y]; abel
      exact le_of_lt (by rwa [← map_neg_eq_map, hneg] at hmem)
    let F : ℕ → ℕ → X := fun n i ↦ (((S ^ n) (hsum.projN (y i)) : N) : X)
    let u : ℕ → X := fun k ↦ ∑ j ∈ Finset.range k, F (j + 1) j
    have hu_cauchy : ∀ m : ℕ, IsSeminormCauchy (p α) fun k ↦ (T ^ m) (u k) := by
      intro m
      have hmap : (fun k ↦ (T ^ m) (u k)) =
          fun k ↦ ∑ j ∈ Finset.range k, (T ^ m) (F (j + 1) j) :=
        funext fun k ↦ by dsimp [u]; rw [map_sum]
      rw [hmap]
      refine isSeminormCauchy_partialSum ?_
      rw [← summable_nat_add_iff m]
      have hgeom : Summable fun r : ℕ ↦ (c * d * δ) * t ^ r :=
        (summable_geometric_of_lt_one ht.1.le ht.2).mul_left _
      refine Summable.of_nonneg_of_le (fun r ↦ apply_nonneg (p α) _) (fun r ↦ ?_) hgeom
      have hcancel : (T ^ m) (F ((r + m) + 1) (r + m)) = F (r + 1) (r + m) := by
        dsimp [F, S]
        rw [pow_apply_backwardRightInverse_pow_of_le hN e he (by omega : m ≤ (r + m) + 1)]
        have hsub : (r + m) + 1 - m = r + 1 := by omega
        rw [hsub]
      rw [hcancel]
      have h1 := (hbound (r + 1)).2 (hsum.projN (y (r + m)))
      have h2 : p β (hsum.pN (y (r + m))) ≤ d * δ :=
        le_trans (hpN_γ _) (mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le)
      have ht_le : t ^ (r + 1) ≤ t ^ r := pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_succ r)
      calc p α (F (r + 1) (r + m))
          ≤ c * t ^ (r + 1) * p β (hsum.pN (y (r + m))) := h1
        _ ≤ c * t ^ r * (d * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_le hc_pos.le) h2
              (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le r))
        _ = (c * d * δ) * t ^ r := by ring
    choose pm hpm using fun m ↦ hcomp α _ (hu_cauchy m)
    have hstep : ∀ m : ℕ, T (pm m) - pm (m + 1) ∈ seminormKer (p θ) := fun m ↦ by
      have ht1 : Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (u k) - T (pm m)))
          Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ ?_)
          (by simpa only [mul_zero] using (hpm m).const_mul a)
        have hpow : (T ^ (m + 1)) (u k) - T (pm m) = T ((T ^ m) (u k) - pm m) := by
          rw [pow_succ', clm_mul_apply, map_sub]
        rw [hpow]; exact hT_θ _
      have ht2 : Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (u k) - pm (m + 1)))
          Filter.atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ hθ_α _) (hpm (m + 1))
      have hmem_set : T (pm m) ∈
          {r : X | Filter.Tendsto (fun k ↦ p θ ((T ^ (m + 1)) (u k) - r)) Filter.atTop (𝓝 0)} :=
        ht1
      rwa [setOf_tendsto_seminorm_sub_eq ht2] at hmem_set
    have hker_all : ∀ m : ℕ, (T ^ m) (pm 0) - pm m ∈ seminormKer (p θ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hdecomp : (T ^ (m + 1)) (pm 0) - pm (m + 1) =
            T ((T ^ m) (pm 0) - pm m) + (T (pm m) - pm (m + 1)) := by
          rw [pow_succ', clm_mul_apply, map_sub]; abel
        rw [hdecomp]
        exact Submodule.add_mem _ (hker θ _ ih) (hstep m)
    have hp_θ : ∀ m : ℕ, Filter.Tendsto (fun k ↦ p θ ((T ^ m) (u k) - (T ^ m) (pm 0)))
        Filter.atTop (𝓝 0) := fun m ↦ by
      have ht_pm : Filter.Tendsto (fun k ↦ p θ ((T ^ m) (u k) - pm m)) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ apply_nonneg (p θ) _) (fun k ↦ hθ_α _) (hpm m)
      have hmem_coset : (T ^ m) (pm 0) ∈ {r : X | r - pm m ∈ seminormKer (p θ)} := hker_all m
      rwa [← setOf_tendsto_seminorm_sub_eq ht_pm] at hmem_coset
    let a_shad : X := x 0 + pm 0
    refine ⟨a_shad, fun m ↦ hball ?_⟩
    rw [mem_seminorm_ball_zero_iff]
    let K_bound : ℝ := 2 * (c * d * δ * (1 - t)⁻¹)
    have hK_lt_eps : K_bound < ε := by
      have heq : K_bound = (2 / 3 : ℝ) * ε := by
        dsimp [K_bound, δ]; field_simp [hc_pos.ne', hd_pos.ne', h1t_pos.ne']
      linarith
    have h_approx : ∀ k ≥ m, p α (x m - (T ^ m) (x 0 + u k)) ≤ K_bound := fun k hmk ↦ by
      have htel := chain_telescope_sum T hsum.pM hsum.pN hsum.pM_add_pN x y (fun _ ↦ rfl) F
        (fun _ ↦ rfl) (fun n i ↦ by
          dsimp [F, S]; rw [pow_succ', clm_mul_apply, apply_backwardRightInverse hN e he]) hmk
      rw [htel]
      have hs1 : ∑ j ∈ Finset.range m, p α ((T ^ j) (hsum.pM (y (m - 1 - j)))) ≤
          c * d * δ * (1 - t)⁻¹ := by
        calc ∑ j ∈ Finset.range m, p α ((T ^ j) (hsum.pM (y (m - 1 - j))))
            ≤ ∑ j ∈ Finset.range m, c * d * δ * t ^ j := Finset.sum_le_sum fun j _ ↦ by
              have h1 := (hbound j).1 (hsum.projM (y (m - 1 - j)))
              have h2 : p β (hsum.pM (y (m - 1 - j))) ≤ d * δ :=
                le_trans (hpM_γ _) (mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le)
              calc p α ((T ^ j) (hsum.pM (y (m - 1 - j))))
                  ≤ c * t ^ j * p β (hsum.pM (y (m - 1 - j))) := h1
                _ ≤ c * t ^ j * (d * δ) :=
                    mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
                _ = c * d * δ * t ^ j := by ring
          _ = c * d * δ * ∑ j ∈ Finset.range m, t ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ c * d * δ * (1 - t)⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht m)
                (mul_nonneg (mul_nonneg hc_pos.le hd_pos.le) hδ_pos.le)
      have hs2 : ∑ j ∈ Finset.range (k - m), p α (F (j + 1) (m + j)) ≤ c * d * δ * (1 - t)⁻¹ := by
        calc ∑ j ∈ Finset.range (k - m), p α (F (j + 1) (m + j))
            ≤ ∑ j ∈ Finset.range (k - m), c * d * δ * t ^ j := Finset.sum_le_sum fun j _ ↦ by
              have h1 := (hbound (j + 1)).2 (hsum.projN (y (m + j)))
              have h2 : p β (hsum.pN (y (m + j))) ≤ d * δ :=
                le_trans (hpN_γ _) (mul_le_mul_of_nonneg_left (hy_γ _) hd_pos.le)
              have ht_le : t ^ (j + 1) ≤ t ^ j :=
                pow_le_pow_of_le_one ht.1.le ht.2.le (Nat.le_succ j)
              calc p α (F (j + 1) (m + j))
                  ≤ c * t ^ (j + 1) * p β (hsum.pN (y (m + j))) := h1
                _ ≤ c * t ^ j * (d * δ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left ht_le hc_pos.le) h2
                      (apply_nonneg _ _) (mul_nonneg hc_pos.le (pow_nonneg ht.1.le j))
                _ = c * d * δ * t ^ j := by ring
          _ = c * d * δ * ∑ j ∈ Finset.range (k - m), t ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ c * d * δ * (1 - t)⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub ht (k - m))
                (mul_nonneg (mul_nonneg hc_pos.le hd_pos.le) hδ_pos.le)
      calc p α ((∑ j ∈ Finset.range m, (T ^ j) (hsum.pM (y (m - 1 - j)))) -
            ∑ j ∈ Finset.range (k - m), F (j + 1) (m + j))
          ≤ (∑ j ∈ Finset.range m, p α ((T ^ j) (hsum.pM (y (m - 1 - j))))) +
              ∑ j ∈ Finset.range (k - m), p α (F (j + 1) (m + j)) :=
            le_trans (map_sub_le_add (p α) _ _)
              (add_le_add (seminorm_sum_le (p α) _ _) (seminorm_sum_le (p α) _ _))
        _ ≤ c * d * δ * (1 - t)⁻¹ + c * d * δ * (1 - t)⁻¹ := add_le_add hs1 hs2
        _ = K_bound := by dsimp [K_bound]; ring
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hp_θ m) (ε - K_bound) (sub_pos.mpr hK_lt_eps)
    let k : ℕ := max m N₁
    have h1 := hN₁ k (le_max_right m N₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p θ) _)] at h1
    have htri : x m - (T ^ m) a_shad =
        (x m - (T ^ m) (x 0 + u k)) + ((T ^ m) (u k) - (T ^ m) (pm 0)) := by
      dsimp [a_shad]; rw [map_add, map_add]; abel
    calc p θ (x m - (T ^ m) a_shad)
        ≤ p θ (x m - (T ^ m) (x 0 + u k)) + p θ ((T ^ m) (u k) - (T ^ m) (pm 0)) := by
            rw [htri]; exact map_add_le_add (p θ) _ _
      _ ≤ K_bound + p θ ((T ^ m) (u k) - (T ^ m) (pm 0)) :=
            add_le_add_left (le_trans (hθ_α _) (h_approx k (le_max_left m N₁))) _
      _ < ε := by linarith
  · have hsub : Subsingleton X := ⟨fun x y ↦ by
      by_contra hxy
      obtain ⟨i, _⟩ := hp.separating_of_T1 (x - y) (sub_ne_zero.mpr hxy)
      exact hι ⟨i⟩⟩
    refine fun V hV ↦ ⟨Set.univ, Filter.univ_mem, fun x _ ↦ ⟨0, fun j ↦ ?_⟩⟩
    rw [Subsingleton.elim (x j - (T ^ j) 0) 0]
    exact mem_of_mem_nhds hV

end CompleteSeminormTheorems

section BanachShadowingCorollaries

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma isCompleteSeminorm_normSeminorm : IsCompleteSeminorm (normSeminorm 𝕜 X) := by
  intro u hu
  have hcau : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun n hn m hm ↦ by simpa [dist_eq_norm] using hN n hn m hm⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨x, by simpa only [coe_normSeminorm] using tendsto_iff_norm_sub_tendsto_zero.mp hx⟩

/-- Every invertible generalized hyperbolic operator on a Banach space has the two-sided shadowing
property. -/
theorem IsGenHyperbolic.hasShadowingTVS_banach {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) : HasShadowingTVS T := by
  have hker : ∀ _ : Unit,
      T '' (seminormKer (normSeminorm 𝕜 X) : Set X) = (seminormKer (normSeminorm 𝕜 X) : Set X) := by
    intro _
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, mem_seminormKer_iff, coe_normSeminorm,
      norm_eq_zero]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [hy, map_zero] at hyx; exact hyx.symm,
      fun hx ↦ ⟨0, rfl, by rw [map_zero, hx]⟩⟩
  exact hasShadowingTVS_of_isCompleteSeminorm (norm_withSeminorms 𝕜 X)
    (Dynamics.isDirectedSeminormFamily_of_subsingleton _)
    (fun _ ↦ isCompleteSeminorm_normSeminorm) T hgh hker

/-- Every generalized hyperbolic operator on a Banach space has the positive shadowing property. -/
theorem IsGenHyperbolic.hasPositiveShadowingTVS_banach {T : X →L[𝕜] X}
    (hgh : IsGenHyperbolic T) : HasPositiveShadowingTVS T :=
  hasPositiveShadowingTVS_of_isCompleteSeminorm (norm_withSeminorms 𝕜 X)
    (Dynamics.isDirectedSeminormFamily_of_subsingleton _)
    (fun _ ↦ isCompleteSeminorm_normSeminorm) T hgh
    (fun _ x hx ↦ by
      simp only [mem_seminormKer_iff, coe_normSeminorm, norm_eq_zero] at hx ⊢
      rw [hx, map_zero])

end BanachShadowingCorollaries

end CompleteSeminormsAndShadowing

end Papers.arxiv_2403_02843
