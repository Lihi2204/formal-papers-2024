module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02898.Branching
public import Papers.arxiv_2411_02898.Model

import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite-Horizon Branching Progeny and Poisson Extinction Criteria

Formalizes the finite-horizon multi-type queue extinction probability `bpDieProb`, its type-order
invariance (`bpDieProb_congr_choice`), supermultiplicativity (`supermult_bpDieProb`), monotone
convergence to `extinctionProb` (`tendsto_bpDieProb_single`), total-variation perturbation bound
(`abs_bpDieProb_sub_le`), irreducibility of `P.lambdaMatrix` (`isIrreducible_lambdaMatrix`), and
subcritical/critical vs. supercritical Poisson extinction characterizations (`q_k = 1` for
`μ * λ ≤ 1`, `q_k < 1` for `μ * λ > 1`).

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 2.2
and Section 3.2, Step 4–5.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter Topology
open scoped BigOperators ENNReal NNReal Topology Matrix

/-! ### 1. Total-progeny distribution `bpDieProb` for multi-type branching processes -/

section BranchingProgeny

/-- Probability that a single-individual-per-step branching queue starting at `z : Fin m → ℕ`
with offspring laws `F` empties in at most `r` expansion steps. -/
noncomputable def bpDieProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) :
    ℕ → (Fin m → ℕ) → ℝ
  | 0, z => by classical exact if z = 0 then 1 else 0
  | r + 1, z => by
    classical
    exact if h : ∃ k : Fin m, 0 < z k then
      let k := Classical.choose h
      ∑' w : Fin m → ℕ, (F k w).toReal * bpDieProb F r (z - Pi.single k 1 + w)
    else 1

@[simp] theorem bpDieProb_zero_right {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ) :
    bpDieProb F r 0 = 1 := by
  classical cases r with | zero => simp [bpDieProb] | succ r => simp [bpDieProb]

@[simp] theorem bpDieProb_zero_of_ne_zero {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    {z : Fin m → ℕ} (hz : z ≠ 0) : bpDieProb F 0 z = 0 := by
  classical simp [bpDieProb, hz]

theorem hasSum_toReal_pmf' {α : Type*} (p : PMF α) : HasSum (fun a ↦ (p a).toReal) 1 := by
  simpa using p.hasSum_coe_one.toReal ENNReal.one_ne_top

theorem summable_toReal_pmf' {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  (hasSum_toReal_pmf' p).summable

theorem prod_pow_single_one {m : ℕ} (f : Fin m → ℝ) (k : Fin m) :
    (∏ l : Fin m, f l ^ (Pi.single k 1 : Fin m → ℕ) l) = f k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Pi.single_eq_same, pow_one,
    Finset.prod_eq_one fun l hl ↦ by
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hl).1, pow_zero], mul_one]

/-- Every `bpDieProb F r z` lies in `[0, 1]`. -/
theorem bpDieProb_mem_Icc {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ) (z : Fin m → ℕ) :
    bpDieProb F r z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction r generalizing z with
  | zero => by_cases hz : z = 0 <;> simp [hz]
  | succ r ih =>
    unfold bpDieProb; split_ifs with h
    · set k := Classical.choose h
      have hsum : Summable fun w : Fin m → ℕ ↦
          (F k w).toReal * bpDieProb F r (z - Pi.single k 1 + w) :=
        (summable_toReal_pmf' (F k)).of_nonneg_of_le
          (fun w ↦ mul_nonneg ENNReal.toReal_nonneg (ih _).1)
          (fun w ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (ih _).2)
      refine ⟨tsum_nonneg fun w ↦ mul_nonneg ENNReal.toReal_nonneg (ih _).1, ?_⟩
      exact (hsum.tsum_le_tsum
        (fun w ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (ih _).2)
        (summable_toReal_pmf' (F k))).trans_eq (hasSum_toReal_pmf' (F k)).tsum_eq
    · simp

private lemma summable_pmf_mul_bpDieProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) (r : ℕ) (g : (Fin m → ℕ) → Fin m → ℕ) :
    Summable fun w : Fin m → ℕ ↦ (F k w).toReal * bpDieProb F r (g w) :=
  (summable_toReal_pmf' (F k)).of_nonneg_of_le
    (fun w ↦ mul_nonneg ENNReal.toReal_nonneg (bpDieProb_mem_Icc F r (g w)).1)
    (fun w ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (bpDieProb_mem_Icc F r (g w)).2)

private lemma sub_single_add_comm {m : ℕ} {z : Fin m → ℕ} {k₀ k : Fin m}
    (hk₀ : 0 < z k₀) (hk : 0 < z k) (hne : k ≠ k₀) (w₀ w : Fin m → ℕ) :
    (z - Pi.single k₀ 1 + w₀) - Pi.single k 1 + w =
      (z - Pi.single k 1 + w) - Pi.single k₀ 1 + w₀ := by
  ext l; simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hl0 : l = k₀
  · subst hl0; simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, Nat.sub_zero]; omega
  · by_cases hlk : l = k
    · subst hlk; simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, Nat.sub_zero]; omega
    · simp only [Pi.single_eq_of_ne hl0, Pi.single_eq_of_ne hlk, Nat.sub_zero]; omega

/-- **Order invariance of `bpDieProb`**: the probability of emptying the queue in `r + 1` steps
is independent of which nonzero type `k` is expanded first. -/
theorem bpDieProb_congr_choice {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ)
    {z : Fin m → ℕ} {k : Fin m} (hk : 0 < z k) :
    bpDieProb F (r + 1) z =
      ∑' w : Fin m → ℕ, (F k w).toReal * bpDieProb F r (z - Pi.single k 1 + w) := by
  classical
  induction r generalizing z k with
  | zero =>
    have hex : ∃ j : Fin m, 0 < z j := ⟨k, hk⟩
    have hL_unfold : bpDieProb F 1 z = ∑' w₀ : Fin m → ℕ, (F (Classical.choose hex) w₀).toReal *
        bpDieProb F 0 (z - Pi.single (Classical.choose hex) 1 + w₀) := by
      change (if h : ∃ j : Fin m, 0 < z j then _ else 1) = _; exact dite_eq_left hex
    rw [hL_unfold]; set k₀ := Classical.choose hex
    by_cases heq : k = k₀
    · subst heq; rfl
    · have h0 : ∀ {j l : Fin m}, j ≠ l → 0 < z l → ∀ w : Fin m → ℕ,
          bpDieProb F 0 (z - Pi.single j 1 + w) = 0 := fun {j l} hjl hl w ↦
        bpDieProb_zero_of_ne_zero F fun hz ↦ by
          have hv := congrFun hz l
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hjl.symm, Nat.sub_zero,
            Pi.zero_apply] at hv; omega
      simp only [h0 (Ne.symm heq) hk, h0 heq (Classical.choose_spec hex), mul_zero, tsum_zero]
  | succ r ih =>
    have hex : ∃ j : Fin m, 0 < z j := ⟨k, hk⟩
    have hL_unfold : bpDieProb F (r + 2) z =
        ∑' w₀ : Fin m → ℕ, (F (Classical.choose hex) w₀).toReal *
          bpDieProb F (r + 1) (z - Pi.single (Classical.choose hex) 1 + w₀) := by
      change (if h : ∃ j : Fin m, 0 < z j then _ else 1) = _; exact dite_eq_left hex
    set k₀ := Classical.choose hex; have hk₀ : 0 < z k₀ := Classical.choose_spec hex
    by_cases heq : k = k₀
    · subst heq; exact hL_unfold
    · have hk_after : ∀ w₀, 0 < (z - (Pi.single k₀ 1 : Fin m → ℕ) + w₀) k := fun w₀ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne heq, Nat.sub_zero]; omega
      have hk₀_after : ∀ w, 0 < (z - (Pi.single k 1 : Fin m → ℕ) + w) k₀ := fun w ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm heq), Nat.sub_zero]
        omega
      let g : (Fin m → ℕ) × (Fin m → ℕ) → ℝ := fun q ↦
        (F k₀ q.1).toReal * ((F k q.2).toReal *
          bpDieProb F r ((z - Pi.single k₀ 1 + q.1) - Pi.single k 1 + q.2))
      have hg_prod : Summable g :=
        ((summable_toReal_pmf' (F k₀)).mul_of_nonneg (summable_toReal_pmf' (F k))
          (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)).of_nonneg_of_le
          (fun q ↦ mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg ENNReal.toReal_nonneg (bpDieProb_mem_Icc F r _).1))
          (fun q ↦ by
            dsimp only [g]; rw [← mul_assoc]
            exact mul_le_of_le_one_right
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (bpDieProb_mem_Icc F r _).2)
      have hg_comm : Summable (g ∘ Prod.swap) :=
        (Equiv.prodComm (Fin m → ℕ) (Fin m → ℕ)).summable_iff.mpr hg_prod
      have hL_rw : ∀ w₀ : Fin m → ℕ, (F k₀ w₀).toReal *
          bpDieProb F (r + 1) (z - Pi.single k₀ 1 + w₀) = ∑' w : Fin m → ℕ, g (w₀, w) :=
        fun w₀ ↦ by rw [ih (hk_after w₀), ← tsum_mul_left]
      have hR_rw : ∀ w : Fin m → ℕ, (F k w).toReal *
          bpDieProb F (r + 1) (z - Pi.single k 1 + w) = ∑' w₀ : Fin m → ℕ, g (w₀, w) :=
        fun w ↦ by
          rw [ih (hk₀_after w), ← tsum_mul_left]
          refine tsum_congr fun w₀ ↦ ?_
          dsimp only [g]; rw [sub_single_add_comm hk₀ hk heq w₀ w]; ring
      rw [hL_unfold]; simp_rw [hL_rw, hR_rw]
      rw [← hg_prod.tsum_prod' (fun b ↦ hg_prod.comp_injective (Prod.mk_right_injective b)),
        ← (Equiv.prodComm (Fin m → ℕ) (Fin m → ℕ)).tsum_eq g]
      exact hg_comm.tsum_prod' (fun b ↦ hg_comm.comp_injective (Prod.mk_right_injective b))

private lemma bpDieProb_le_succ {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ) (z : Fin m → ℕ) :
    bpDieProb F r z ≤ bpDieProb F (r + 1) z := by
  classical
  induction r generalizing z with
  | zero =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [bpDieProb_zero_of_ne_zero F hz]; exact (bpDieProb_mem_Icc F 1 z).1
  | succ r ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, 0 < z k := by
        by_contra h; push Not at h; exact hz (funext fun l ↦ Nat.eq_zero_of_le_zero (h l))
      rw [bpDieProb_congr_choice F r hk, bpDieProb_congr_choice F (r + 1) hk]
      exact (summable_pmf_mul_bpDieProb F k r _).tsum_le_tsum
        (fun w ↦ mul_le_mul_of_nonneg_left (ih _) ENNReal.toReal_nonneg)
        (summable_pmf_mul_bpDieProb F k (r + 1) _)

/-- Monotonicity of `bpDieProb` in the step horizon `r`. -/
theorem bpDieProb_mono {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (z : Fin m → ℕ) : bpDieProb F r₁ z ≤ bpDieProb F r₂ z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; clear hr
  induction d with | zero => simp | succ d ih => exact ih.trans (bpDieProb_le_succ F _ z)

/-- Upper bound on `bpDieProb` by the product of coordinate extinction probabilities. -/
theorem bpDieProb_le_prod_extinctionProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ)
    (z : Fin m → ℕ) : bpDieProb F r z ≤ ∏ l : Fin m, extinctionProb F l ^ z l := by
  classical
  induction r generalizing z with
  | zero =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [bpDieProb_zero_of_ne_zero F hz]
      exact Finset.prod_nonneg fun l _ ↦ pow_nonneg (extinctionProb_mem_Icc F l).1 _
  | succ r ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, 0 < z k := by
        by_contra h; push Not at h; exact hz (funext fun l ↦ Nat.eq_zero_of_le_zero (h l))
      rw [bpDieProb_congr_choice F r hk]
      have hsumm : Summable fun w : Fin m → ℕ ↦ (F k w).toReal *
          ∏ l : Fin m, extinctionProb F l ^ ((z - (Pi.single k 1 : Fin m → ℕ) + w) l) :=
        (summable_toReal_pmf' (F k)).of_nonneg_of_le
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Finset.prod_nonneg fun l _ ↦ pow_nonneg (extinctionProb_mem_Icc F l).1 _))
          (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (Finset.prod_le_one₀
            (fun l _ ↦ pow_nonneg (extinctionProb_mem_Icc F l).1 _)
            (fun l _ ↦ pow_le_one₀ (extinctionProb_mem_Icc F l).1 (extinctionProb_mem_Icc F l).2)))
      calc ∑' w : Fin m → ℕ, (F k w).toReal * bpDieProb F r (z - Pi.single k 1 + w)
          ≤ ∑' w : Fin m → ℕ, (F k w).toReal *
              ∏ l : Fin m, extinctionProb F l ^ ((z - (Pi.single k 1 : Fin m → ℕ) + w) l) :=
            (summable_pmf_mul_bpDieProb F k r _).tsum_le_tsum
              (fun w ↦ mul_le_mul_of_nonneg_left (ih _) ENNReal.toReal_nonneg) hsumm
        _ = (∏ l : Fin m, extinctionProb F l ^ ((z - (Pi.single k 1 : Fin m → ℕ)) l)) *
              pgf F (extinctionProb F) k := by
            rw [pgf_apply, pmfPGF_def, ← tsum_mul_left]
            refine tsum_congr fun w ↦ ?_
            simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
        _ = ∏ l : Fin m, extinctionProb F l ^ z l := by
            have hder : ∏ l ∈ Finset.univ.erase k,
                  extinctionProb F l ^ ((z - (Pi.single k 1 : Fin m → ℕ)) l) =
                ∏ l ∈ Finset.univ.erase k, extinctionProb F l ^ z l :=
              Finset.prod_congr rfl fun l hl ↦ by
                simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hl).1]
            rw [pgf_extinctionProb,
              ← Finset.mul_prod_erase Finset.univ (fun l ↦ extinctionProb F l ^ z l)
                (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ
                (fun l ↦ extinctionProb F l ^ ((z - (Pi.single k 1 : Fin m → ℕ)) l))
                (Finset.mem_univ k),
              hder, Pi.sub_apply, Pi.single_eq_same, mul_right_comm, ← pow_succ,
              Nat.sub_add_cancel hk]

/-- **Supermultiplicativity of `bpDieProb`**: two independent sub-queues emptying within `r₁` and
`r₂` steps guarantee the combined queue empties within `r₁ + r₂` steps. -/
theorem supermult_bpDieProb {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r₁ r₂ : ℕ)
    (z₁ z₂ : Fin m → ℕ) :
    bpDieProb F r₁ z₁ * bpDieProb F r₂ z₂ ≤ bpDieProb F (r₁ + r₂) (z₁ + z₂) := by
  classical
  induction r₁ generalizing z₁ with
  | zero =>
    by_cases hz₁ : z₁ = 0
    · subst hz₁; simp
    · rw [bpDieProb_zero_of_ne_zero F hz₁, zero_mul]; exact (bpDieProb_mem_Icc F _ _).1
  | succ r₁ ih =>
    by_cases hz₁ : z₁ = 0
    · subst hz₁; simp only [bpDieProb_zero_right, one_mul, zero_add]
      exact bpDieProb_mono F (Nat.le_add_left r₂ (r₁ + 1)) z₂
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, 0 < z₁ k := by
        by_contra h; push Not at h; exact hz₁ (funext fun l ↦ Nat.eq_zero_of_le_zero (h l))
      have hk_sum : 0 < (z₁ + z₂) k := lt_of_lt_of_le hk (Nat.le_add_right _ _)
      have heq_z : ∀ w : Fin m → ℕ, (z₁ + z₂) - Pi.single k 1 + w =
          (z₁ - Pi.single k 1 + w) + z₂ := fun w ↦ by
        ext l; simp only [Pi.add_apply, Pi.sub_apply]
        by_cases hl : l = k
        · subst hl; simp only [Pi.single_eq_same]; omega
        · simp only [Pi.single_eq_of_ne hl, Nat.sub_zero]; omega
      rw [bpDieProb_congr_choice F r₁ hk, show r₁ + 1 + r₂ = (r₁ + r₂) + 1 by omega,
        bpDieProb_congr_choice F (r₁ + r₂) hk_sum,
        ← (summable_pmf_mul_bpDieProb F k r₁ _).tsum_mul_right]
      refine ((summable_pmf_mul_bpDieProb F k r₁ _).mul_right _).tsum_le_tsum (fun w ↦ ?_)
        (summable_pmf_mul_bpDieProb F k (r₁ + r₂) _)
      rw [mul_assoc, heq_z w]
      exact mul_le_mul_of_nonneg_left (ih (z₁ - Pi.single k 1 + w)) ENNReal.toReal_nonneg

private lemma bpDieProb_nsmul_single_ge {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (R c : ℕ)
    (l : Fin m) :
    bpDieProb F R (Pi.single l 1) ^ c ≤ bpDieProb F (R * c) (c • Pi.single l 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.mul_succ, add_smul, one_smul]
    exact (mul_le_mul ih (le_refl _) (bpDieProb_mem_Icc F R _).1
      (bpDieProb_mem_Icc F (R * c) _).1).trans (supermult_bpDieProb F (R * c) R _ _)

private lemma prod_bpDieProb_single_le {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (R : ℕ)
    (z : Fin m → ℕ) :
    ∏ l : Fin m, bpDieProb F R (Pi.single l 1) ^ z l ≤
      bpDieProb F (R * ∑ l : Fin m, z l) z := by
  classical
  have hgen : ∀ s : Finset (Fin m), ∏ l ∈ s, bpDieProb F R (Pi.single l 1) ^ z l ≤
      bpDieProb F (R * ∑ l ∈ s, z l) (∑ l ∈ s, z l • Pi.single l 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, mul_add]
      exact (mul_le_mul (bpDieProb_nsmul_single_ge F R (z a) a) ih
        (Finset.prod_nonneg fun l _ ↦ pow_nonneg (bpDieProb_mem_Icc F R _).1 _)
        (bpDieProb_mem_Icc F (R * z a) _).1).trans
        (supermult_bpDieProb F (R * z a) (R * ∑ l ∈ s, z l) _ _)
  have hsum : (∑ l : Fin m, z l • Pi.single l 1) = z := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  simpa only [hsum] using hgen Finset.univ

/-- Monotone convergence of finite-step queue extinction probabilities to `extinctionProb F k`. -/
theorem tendsto_bpDieProb_single {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (k : Fin m) :
    Tendsto (fun r : ℕ ↦ bpDieProb F r (Pi.single k 1)) atTop (𝓝 (extinctionProb F k)) := by
  let qStar : Fin m → ℝ := fun j ↦ ⨆ r : ℕ, bpDieProb F r (Pi.single j 1)
  have hbdd : ∀ j : Fin m, BddAbove (Set.range fun r : ℕ ↦ bpDieProb F r (Pi.single j 1)) :=
    fun j ↦ ⟨1, by rintro _ ⟨r, rfl⟩; exact (bpDieProb_mem_Icc F r _).2⟩
  have hq_lim : ∀ j : Fin m, Tendsto (fun r : ℕ ↦ bpDieProb F r (Pi.single j 1)) atTop
      (𝓝 (qStar j)) := fun j ↦ tendsto_atTop_ciSup (fun _ _ hr ↦ bpDieProb_mono F hr _) (hbdd j)
  have hq_icc : ∀ j : Fin m, qStar j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨(bpDieProb_mem_Icc F 0 _).1.trans (le_ciSup (hbdd j) 0),
      ciSup_le fun r ↦ (bpDieProb_mem_Icc F r _).2⟩
  have hq_le : ∀ j : Fin m, qStar j ≤ extinctionProb F j := fun j ↦ ciSup_le fun r ↦
    (bpDieProb_le_prod_extinctionProb F r (Pi.single j 1)).trans_eq
      (prod_pow_single_one (extinctionProb F) j)
  have hpre : pgf F qStar ≤ qStar := fun j ↦ by
    rw [pgf_apply, pmfPGF_def]
    refine Real.tsum_le_of_sum_le
      (fun w ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hq_icc l).1 _)) fun S ↦ ?_
    let M : ℕ := S.sup fun w ↦ ∑ l : Fin m, w l
    have hfin_lim : Tendsto (fun R : ℕ ↦ ∑ w ∈ S, (F j w).toReal *
        ∏ l : Fin m, bpDieProb F R (Pi.single l 1) ^ w l) atTop
        (𝓝 (∑ w ∈ S, (F j w).toReal * ∏ l : Fin m, qStar l ^ w l)) :=
      tendsto_finsetSum S fun w _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetProd Finset.univ fun l _ ↦ (hq_lim l).pow (w l))
    refine le_of_tendsto hfin_lim (Eventually.of_forall fun R ↦ ?_)
    have hsum_le : ∑ w ∈ S, (F j w).toReal * ∏ l : Fin m, bpDieProb F R (Pi.single l 1) ^ w l ≤
        ∑ w ∈ S, (F j w).toReal * bpDieProb F (R * M) w :=
      Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left ((prod_bpDieProb_single_le F R w).trans
        (bpDieProb_mono F (Nat.mul_le_mul_left R
          (Finset.le_sup (f := fun u ↦ ∑ l, u l) hw)) w)) ENNReal.toReal_nonneg
    have htsum_le : ∑ w ∈ S, (F j w).toReal * bpDieProb F (R * M) w ≤
        ∑' w : Fin m → ℕ, (F j w).toReal * bpDieProb F (R * M) w :=
      (summable_pmf_mul_bpDieProb F j (R * M) id).sum_le_tsum S
        (fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (bpDieProb_mem_Icc F _ w).1)
    have hstep : (∑' w : Fin m → ℕ, (F j w).toReal * bpDieProb F (R * M) w) =
        bpDieProb F (R * M + 1) (Pi.single j 1) := by
      rw [bpDieProb_congr_choice F (R * M) (by simp : 0 < (Pi.single j 1 : Fin m → ℕ) j)]
      exact tsum_congr fun w ↦ by rw [show (Pi.single j 1 : Fin m → ℕ) - Pi.single j 1 + w = w by
        ext l; simp]
    exact (hsum_le.trans htsum_le).trans (hstep.symm ▸ le_ciSup (hbdd j) (R * M + 1))
  rw [← le_antisymm (hq_le k) (extinctionProb_le_of_pgf_le F hq_icc hpre k)]
  exact hq_lim k

/-- Antitonicity of `bpDieProb` in the initial population vector `z`. -/
theorem bpDieProb_antitone {m : ℕ} (F : Fin m → PMF (Fin m → ℕ)) (r : ℕ)
    {z₁ z₂ : Fin m → ℕ} (hz : z₁ ≤ z₂) : bpDieProb F r z₂ ≤ bpDieProb F r z₁ := by
  classical
  induction r generalizing z₁ z₂ with
  | zero =>
    by_cases hz₁ : z₁ = 0
    · subst hz₁; simp [(bpDieProb_mem_Icc F 0 z₂).2]
    · have hz₂ : z₂ ≠ 0 := fun h0 ↦ hz₁ (funext fun l ↦
        Nat.eq_zero_of_le_zero ((hz l).trans_eq (congrFun h0 l)))
      rw [bpDieProb_zero_of_ne_zero F hz₁, bpDieProb_zero_of_ne_zero F hz₂]
  | succ r ih =>
    by_cases hz₁ : z₁ = 0
    · subst hz₁; simp [(bpDieProb_mem_Icc F (r + 1) z₂).2]
    · obtain ⟨k, hk₁⟩ : ∃ k : Fin m, 0 < z₁ k := by
        by_contra h; push Not at h; exact hz₁ (funext fun l ↦ Nat.eq_zero_of_le_zero (h l))
      rw [bpDieProb_congr_choice F r hk₁, bpDieProb_congr_choice F r (lt_of_lt_of_le hk₁ (hz k))]
      exact (summable_pmf_mul_bpDieProb F k r _).tsum_le_tsum
        (fun w ↦ mul_le_mul_of_nonneg_left
          (ih fun l ↦ Nat.add_le_add_right (Nat.sub_le_sub_right (hz l) _) _) ENNReal.toReal_nonneg)
        (summable_pmf_mul_bpDieProb F k r _)

/-- Total-variation perturbation bound for finite-horizon branching extinction probabilities. -/
theorem abs_bpDieProb_sub_le {m : ℕ} (F₁ F₂ : Fin m → PMF (Fin m → ℕ)) (r : ℕ)
    (z : Fin m → ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k : Fin m, ∑' w : Fin m → ℕ, |(F₁ k w).toReal - (F₂ k w).toReal| ≤ B) :
    |bpDieProb F₁ r z - bpDieProb F₂ r z| ≤ (r : ℝ) * B := by
  classical
  induction r generalizing z with
  | zero => by_cases hz : z = 0 <;> [subst hz; skip] <;> simp [bpDieProb_zero_of_ne_zero, *]
  | succ r ih =>
    by_cases hz : z = 0
    · subst hz; simpa using mul_nonneg (Nat.cast_nonneg (r + 1)) hB0
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, 0 < z k := by
        by_contra h; push Not at h; exact hz (funext fun l ↦ Nat.eq_zero_of_le_zero (h l))
      rw [bpDieProb_congr_choice F₁ r hk, bpDieProb_congr_choice F₂ r hk]
      set z' : (Fin m → ℕ) → Fin m → ℕ := fun w ↦ z - Pi.single k 1 + w
      have h1 := summable_pmf_mul_bpDieProb F₁ k r z'
      have h2 := summable_pmf_mul_bpDieProb F₂ k r z'
      have hmid : Summable fun w : Fin m → ℕ ↦ (F₂ k w).toReal * bpDieProb F₁ r (z' w) :=
        (summable_toReal_pmf' (F₂ k)).of_nonneg_of_le
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (bpDieProb_mem_Icc F₁ r _).1)
          (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (bpDieProb_mem_Icc F₁ r _).2)
      have hsplit : (∑' w, (F₁ k w).toReal * bpDieProb F₁ r (z' w)) -
            ∑' w, (F₂ k w).toReal * bpDieProb F₂ r (z' w) =
          (∑' w, ((F₁ k w).toReal - (F₂ k w).toReal) * bpDieProb F₁ r (z' w)) +
            ∑' w, (F₂ k w).toReal * (bpDieProb F₁ r (z' w) - bpDieProb F₂ r (z' w)) := by
        simp_rw [sub_mul, mul_sub, h1.tsum_sub hmid, hmid.tsum_sub h2]; ring
      have ht1 : |∑' w, ((F₁ k w).toReal - (F₂ k w).toReal) * bpDieProb F₁ r (z' w)| ≤ B := by
        have hs : Summable fun w ↦ ‖((F₁ k w).toReal - (F₂ k w).toReal) * bpDieProb F₁ r (z' w)‖ :=
          (h1.sub hmid).norm.congr fun w ↦ by rw [sub_mul]
        refine ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun w ↦ ?_)
          ((summable_toReal_pmf' (F₁ k)).sub (summable_toReal_pmf' (F₂ k))).abs)).trans (hB k)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bpDieProb_mem_Icc F₁ r _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (bpDieProb_mem_Icc F₁ r _).2
      have ht2 : |∑' w, (F₂ k w).toReal * (bpDieProb F₁ r (z' w) - bpDieProb F₂ r (z' w))| ≤
          (r : ℝ) * B := by
        have hs : Summable fun w ↦
            ‖(F₂ k w).toReal * (bpDieProb F₁ r (z' w) - bpDieProb F₂ r (z' w))‖ :=
          (hmid.sub h2).norm.congr fun w ↦ by rw [mul_sub]
        calc _ ≤ ∑' w, ‖(F₂ k w).toReal * (bpDieProb F₁ r (z' w) - bpDieProb F₂ r (z' w))‖ :=
              norm_tsum_le_tsum_norm hs
          _ ≤ ∑' w, (F₂ k w).toReal * ((r : ℝ) * B) := hs.tsum_le_tsum (fun w ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (ih (z' w)) ENNReal.toReal_nonneg)
              ((summable_toReal_pmf' (F₂ k)).mul_right _)
          _ = (r : ℝ) * B := by rw [tsum_mul_right, (hasSum_toReal_pmf' (F₂ k)).tsum_eq, one_mul]
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        have hstep : ((r + 1 : ℕ) : ℝ) * B = B + (r : ℝ) * B := by push_cast; ring
        linarith)

end BranchingProgeny

/-! ### 2. Poisson Extinction Dichotomy and Matrix Irreducibility -/

section PoissonExtinctionDichotomy

private lemma sqrtDiag_mul_lambdaMatrix_pow (P : GraphModelParams) (t : ℕ) :
    P.sqrtDiag * P.lambdaMatrix ^ t = P.symmMatrix ^ t * P.sqrtDiag := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      P.sqrtDiag_mul_lambdaMatrix, ← Matrix.mul_assoc]

/-- Irreducibility of `P.lambdaMatrix` whenever `P.IsConnectedCollapsed` and some `c_{ij} > 0`. -/
theorem isIrreducible_lambdaMatrix (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hpos : ∃ i j : Fin P.m, 0 < P.c i j) : P.lambdaMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos P.lambdaMatrix_nonneg]
  have hS_irr := P.isIrreducible_symmMatrix hconn hpos
  rw [Matrix.isIrreducible_iff_exists_pow_pos P.symmMatrix_nonneg] at hS_irr
  intro i j; obtain ⟨t, ht, hS_pos⟩ := hS_irr i j; refine ⟨t, ht, ?_⟩
  have heq := congrArg (fun M : Matrix (Fin P.m) (Fin P.m) ℝ ↦ M i j)
    (sqrtDiag_mul_lambdaMatrix_pow P t)
  simp only [GraphModelParams.sqrtDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at heq
  have hprod : 0 < (P.symmMatrix ^ t) i j * Real.sqrt (P.a j) :=
    mul_pos hS_pos (Real.sqrt_pos.mpr (P.ha j))
  rw [← heq] at hprod
  exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (P.ha i))).mp hprod

/-- In the subcritical or critical regime `P.perronRoot * lam ≤ 1`, the Poisson extinction
probability equals `1` for every vertex type `k`. -/
theorem poissonExtinctionProb_eq_one_of_mul_le_one (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam)
    (hsub : P.perronRoot * lam ≤ 1) (k : Fin P.m) :
    poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k = 1 := by
  have : NeZero P.m := ⟨P.hm.ne'⟩
  by_cases hpos : ∃ i j : Fin P.m, 0 < P.c i j
  · have hμ : 0 < P.perronRoot := P.perronRoot_pos hconn hpos
    have hirr := isIrreducible_lambdaMatrix P hconn hpos
    have hlam_le : lam ≤ 1 / P.perronRoot := (le_div_iff₀ hμ).mpr (by linarith)
    have hlim := tendsto_poissonExtinctionProb_nhdsGT_of_isIrreducible hirr k
    rw [← GraphModelParams.perronRoot_def] at hlim
    have hge : 1 ≤ poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact antitone_poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg k
        (hlam_le.trans (Set.mem_Ioi.mp hr).le)
    have hle : poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k ≤ 1 := by
      rw [poissonExtinctionProb_of_nonneg P.lambdaMatrix P.lambdaMatrix_nonneg hlam.le k]
      exact (extinctionProb_mem_Icc _ k).2
    exact le_antisymm hle hge
  · push Not at hpos
    have hc0 : ∀ i j : Fin P.m, P.c i j = 0 := fun i j ↦ le_antisymm (hpos i j) (P.hc_nonneg i j)
    rw [poissonExtinctionProb_of_nonneg P.lambdaMatrix P.lambdaMatrix_nonneg hlam.le k]
    set F := poissonOffspring (lam • P.lambdaMatrix)
      fun i j ↦ mul_nonneg hlam.le (P.lambdaMatrix_nonneg i j)
    have h1 : extinctionProbBy F k 1 = 1 := by
      rw [extinctionProbBy_eq_pgfIter_zero, pgfIter_succ', pgfIter_zero,
        pgf_poissonOffspring _ _ (fun _ ↦ by norm_num)]
      simp [Matrix.smul_apply, smul_eq_mul, GraphModelParams.lambdaMatrix_apply, hc0]
    refine le_antisymm (extinctionProb_mem_Icc F k).2 ?_
    rw [← h1, extinctionProb_def]
    exact le_ciSup ⟨1, by rintro _ ⟨t, rfl⟩; exact (extinctionProbBy_mem_Icc F k t).2⟩ 1

/-- In the supercritical regime `1 < P.perronRoot * lam` with `P.IsConnectedCollapsed`, the
Poisson extinction probability satisfies `q_k < 1` for every vertex type `k` (without assuming
`c_{kk} > 0` for any `k`). -/
theorem poissonExtinctionProb_lt_one_of_isConnectedCollapsed (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam : ℝ} (hlam : 0 < lam)
    (hsup : 1 < P.perronRoot * lam) (k : Fin P.m) :
    poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam k < 1 := by
  have : NeZero P.m := ⟨P.hm.ne'⟩
  have hpos : ∃ i j : Fin P.m, 0 < P.c i j := by
    by_contra hnone; push Not at hnone
    have hc0 : ∀ i j : Fin P.m, P.c i j = 0 := fun i j ↦ le_antisymm (hnone i j) (P.hc_nonneg i j)
    have hlam0 : P.lambdaMatrix = 0 := by
      ext i j; simp [GraphModelParams.lambdaMatrix_apply, hc0]
    have hmul := P.lambdaMatrix_mulVec_perronVec
    rw [hlam0, Matrix.zero_mulVec] at hmul
    obtain ⟨j, hj⟩ := Function.ne_iff.mp P.perronVec_ne_zero
    have hμ0 : P.perronRoot = 0 :=
      (mul_eq_zero.mp (by simpa using (congrFun hmul j).symm)).resolve_right hj
    rw [hμ0, zero_mul] at hsup; linarith
  have hirr : P.lambdaMatrix.IsIrreducible := isIrreducible_lambdaMatrix P hconn hpos
  let M : Matrix (Fin P.m) (Fin P.m) ℝ := lam • P.lambdaMatrix
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ mul_nonneg hlam.le (P.lambdaMatrix_nonneg i j)
  have hM_irr : M.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
    have hpow := (Matrix.isIrreducible_iff_exists_pow_pos P.lambdaMatrix_nonneg).mp hirr
    intro i j; obtain ⟨N, hN, hposN⟩ := hpow i j; refine ⟨N, hN, ?_⟩
    change ((lam • P.lambdaMatrix) ^ N) i j > 0
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hlam N) hposN
  have hroot : Matrix.perronRoot M = lam * P.perronRoot := by
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr
      (mul_nonneg hlam.le P.perronRoot_nonneg) (fun k ↦ P.perronVec_pos hconn k)
      (u := P.perronVec) ?_
    change (lam • P.lambdaMatrix) *ᵥ P.perronVec = (lam * P.perronRoot) • P.perronVec
    rw [Matrix.smul_mulVec, P.lambdaMatrix_mulVec_perronVec, smul_smul]
  rw [poissonExtinctionProb_of_nonneg P.lambdaMatrix P.lambdaMatrix_nonneg hlam.le k]
  exact extinctionProb_poissonOffspring_lt_one_of_isIrreducible hM_irr
    (by rw [hroot]; linarith) k

end PoissonExtinctionDichotomy

end Papers.arxiv_2411_02898
