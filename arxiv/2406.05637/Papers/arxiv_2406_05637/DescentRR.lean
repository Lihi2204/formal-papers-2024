module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.DescentBase

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration

/-!
# Without-Replacement Random Reshuffling Expected Descent

This module formalizes the without-replacement inner-epoch variance analysis over
`Equiv.Perm (Fin N)` from first principles and derives the expected smooth and $(\theta, \mu)$-PL
one-epoch descent recursions for Random Reshuffling in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.rr_perm_avg_descent_step`: deterministic permutation-averaged
  one-epoch smooth descent inequality over `Equiv.Perm (Fin N)` for $0 < \alpha \le 1/(2L)$.
* `Papers.arxiv_2406_05637.rr_smooth_descent_step`: expected one-epoch smooth descent
  inequality under `RRAssumptions`.
* `Papers.arxiv_2406_05637.rr_descent_step`: expected $(\theta, \mu)$-PL one-epoch descent
  recursion for Random Reshuffling.

## Source correspondence

From `main.tex`:

* `\label{lem:descent-property}`: `rr_perm_avg_descent_step`,
  `rr_smooth_descent_step`, `rr_descent_step`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Without-Replacement Variance and Expected Descent for Random Reshuffling -/

private lemma sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have hdiff : 0 ≤ ∑ j ∈ t, (g a - g j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ j ∈ t, (g a - g j) ^ 2 =
        (#t : ℝ) * g a ^ 2 - 2 * g a * (∑ j ∈ t, g j) + ∑ j ∈ t, g j ^ 2 := by
      have hterm : ∀ j ∈ t, (g a - g j) ^ 2 =
          g a ^ 2 - 2 * g a * g j + g j ^ 2 := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hexpand : (g a + ∑ i ∈ t, g i) ^ 2 =
        g a ^ 2 + 2 * g a * (∑ i ∈ t, g i) + (∑ i ∈ t, g i) ^ 2 := by ring
    have hrhs : ((#t : ℝ) + 1) * (g a ^ 2 + ∑ i ∈ t, g i ^ 2) =
        (#t : ℝ) * g a ^ 2 + g a ^ 2 + (#t : ℝ) * (∑ i ∈ t, g i ^ 2) + ∑ i ∈ t, g i ^ 2 := by
      ring
    linarith

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans
    (sq_sum_le_card_mul_sum_sq_aux s fun i ↦ ‖v i‖)

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private lemma card_perm_apply_eq {N : ℕ} (j r : Fin N) :
    #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π j = r)) =
      Nat.factorial (N - 1) := by
  classical
  have hbij : #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π j = r)) =
      #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π r = r)) := by
    refine Finset.card_bij (fun π _ ↦ π * Equiv.swap j r) ?_ (fun _ _ _ _ ↦ mul_right_cancel) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ.2]⟩
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨τ * Equiv.swap j r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [mul_assoc]⟩
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hτ.2]
  rw [hbij]
  have hpart : #(Finset.univ : Finset (Equiv.Perm (Fin N))) =
      ∑ s : Fin N, #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π r = s)) := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin N) ↦ π r)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  have hall : ∀ s : Fin N,
      #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π r = s)) =
        #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π r = r)) := fun s ↦ by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap r s * π) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_right]⟩
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨Equiv.swap r s * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp [← mul_assoc]⟩
      simp [Equiv.Perm.mul_apply, hτ.2, Equiv.swap_apply_left]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl fun s _ ↦ hall s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hpart
  have hfac : Nat.factorial N = N * Nat.factorial (N - 1) := by
    cases N with
    | zero => exact (Nat.not_lt_zero _ r.2).elim
    | succ m => simp [Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_left (Fin.pos r) (by linarith)

private lemma sum_perm_apply_vec {E : Type*} [AddCommMonoid E] [Module ℝ E] {N : ℕ}
    (u : Fin N → E) (j : Fin N) :
    ∑ π : Equiv.Perm (Fin N), u (π j) = (Nat.factorial (N - 1) : ℝ) • ∑ r : Fin N, u r := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin N)))
    (g := fun π : Equiv.Perm (Fin N) ↦ π j) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ π j = r), u (π j) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ π j = r), u r :=
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  rw [hc, Finset.sum_const, card_perm_apply_eq j r, Nat.cast_smul_eq_nsmul]

private lemma card_perm_pair_eq {N : ℕ} (hN2 : 2 ≤ N) {j₁ j₂ r₁ r₂ : Fin N}
    (hj : j₁ ≠ j₂) (hr : r₁ ≠ r₂) :
    #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ π j₁ = r₁ ∧ π j₂ = r₂)) =
      Nat.factorial (N - 2) := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hcard_pairs : #pairs = N * (N - 1) := by
    have hcompl : pairs = Finset.univ \ Finset.univ.image (fun x : Fin N ↦ (x, x)) := by
      ext ⟨a, b⟩; simp [pairs, eq_comm]
    have hinj : Function.Injective (fun x : Fin N ↦ (x, x)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    cases N with
    | zero => omega
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        calc (m + 1) * (m + 1) - (m + 1) = (m + 1) * m + (m + 1) - (m + 1) := by ring_nf
          _ = (m + 1) * m := Nat.add_sub_cancel _ _
      simpa using this
  have hpart : #(Finset.univ : Finset (Equiv.Perm (Fin N))) =
      ∑ p ∈ pairs,
        #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ (π j₁, π j₂) = p)) := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin N) ↦ (π j₁, π j₂))
      (s := Finset.univ) (t := pairs)
      (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective.ne hj⟩))
  have hall : ∀ p ∈ pairs,
      #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun π ↦ (π j₁, π j₂) = p)) =
        #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
          (fun π ↦ π j₁ = r₁ ∧ π j₂ = r₂)) := by
    intro ⟨s₁, s₂⟩ hp
    have hs : s₁ ≠ s₂ := (Finset.mem_filter.mp hp).2
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap r₁ s₁
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ r₂) s₂
    let τ : Equiv.Perm (Fin N) := σ₂ * σ₁
    have hτ1 : τ r₁ = s₁ := by
      have hne : s₁ ≠ σ₁ r₂ := fun hEq ↦ hr (σ₁.injective (by simpa [σ₁] using hEq))
      simp [τ, σ₁, σ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hs]
    have hτ2 : τ r₂ = s₂ := by simp [τ, σ₂, Equiv.Perm.mul_apply]
    refine Finset.card_bij (fun π _ ↦ τ⁻¹ * π) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      obtain ⟨h1, h2⟩ := Prod.mk.inj hπ.2
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · calc (τ⁻¹ * π) j₁ = τ⁻¹ s₁ := by simp [Equiv.Perm.mul_apply, h1]
          _ = r₁ := by rw [← hτ1]; simp
      · calc (τ⁻¹ * π) j₂ = τ⁻¹ s₂ := by simp [Equiv.Perm.mul_apply, h2]
          _ = r₂ := by rw [← hτ2]; simp
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [← mul_assoc]⟩
      ext <;> simp [Equiv.Perm.mul_apply, hπ.2.1, hπ.2.2, hτ1, hτ2]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl hall, Finset.sum_const, hcard_pairs, smul_eq_mul] at hpart
  have hfac : Nat.factorial N = N * (N - 1) * Nat.factorial (N - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN2
    have h1 : 2 + m - 1 = m + 1 := by omega
    have h2 : 2 + m - 2 = m := by omega
    have hs : 2 + m = (m + 1) + 1 := by omega
    rw [h1, h2, hs, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hpos1 : 0 < N := by omega
  have hpos2 : 0 < N - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpos1 hpos2) (hpart.symm.trans hfac)

private lemma sum_perm_norm_partial_sum_sq_zero_mean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} (hN2 : 2 ≤ N) (u : Fin N → E) (hzero : ∑ r : Fin N, u r = 0)
    {i : ℕ} (hi : i ≤ N) :
    (Nat.factorial N : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin N),
          ‖∑ j ∈ Finset.range i, (if h : j < N then u (π ⟨j, h⟩) else 0)‖ ^ 2 =
      ((i : ℝ) * (N - i : ℝ) / (N - 1 : ℝ)) * ((N : ℝ)⁻¹ * ∑ r : Fin N, ‖u r‖ ^ 2) := by
  classical
  let S : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < i)
  have hcardS : #S = i := by
    have heq : S = (Finset.range i).attach.image
        (fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp j.2) hi⟩) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and]
      exact ⟨fun hx ↦ ⟨⟨x.1, Finset.mem_range.mpr hx⟩, Fin.ext rfl⟩,
        fun ⟨y, hy⟩ ↦ hy ▸ Finset.mem_range.mp y.2⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congr_arg Fin.val h)]
    simp
  have hsum_eq : ∀ π : Equiv.Perm (Fin N),
      (∑ j ∈ Finset.range i, (if h : j < N then u (π ⟨j, h⟩) else 0)) = ∑ j ∈ S, u (π j) := by
    intro π
    refine Finset.sum_bij (fun j hj ↦ ⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hi⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ congr_arg Fin.val h)
      (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩) ?_
    intro j hj
    have hjN : j < N := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hi
    simp only [hjN, ↓reduceDIte]
  simp_rw [hsum_eq]
  have hexp : ∀ π : Equiv.Perm (Fin N),
      ‖∑ j ∈ S, u (π j)‖ ^ 2 = (∑ j ∈ S, ‖u (π j)‖ ^ 2) +
        ∑ j₁ ∈ S, ∑ j₂ ∈ S, if j₁ ≠ j₂ then ⟪u (π j₁), u (π j₂)⟫ else 0 := by
    intro π
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hsp : ∀ j₁ ∈ S, ⟪u (π j₁), ∑ j₂ ∈ S, u (π j₂)⟫ =
        ‖u (π j₁)‖ ^ 2 + ∑ j₂ ∈ S, if j₁ ≠ j₂ then ⟪u (π j₁), u (π j₂)⟫ else 0 := by
      intro j₁ hj₁
      rw [inner_sum, ← Finset.add_sum_erase _ _ hj₁, real_inner_self_eq_norm_sq]
      congr 1
      rw [← Finset.add_sum_erase _ _ hj₁]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j₂ hj₂ ↦ by simp [(Finset.mem_erase.mp hj₂).1.symm]
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hdiag : (∑ π : Equiv.Perm (Fin N), ∑ j ∈ S, ‖u (π j)‖ ^ 2) =
      (i : ℝ) * (Nat.factorial (N - 1) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ S, (∑ π : Equiv.Perm (Fin N), ‖u (π j)‖ ^ 2) =
        (Nat.factorial (N - 1) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2 := fun j _ ↦ by
      simpa [smul_eq_mul] using sum_perm_apply_vec (fun r ↦ ‖u r‖ ^ 2) j
    rw [Finset.sum_congr rfl hj, Finset.sum_const, hcardS, nsmul_eq_mul, ← mul_assoc]
  have hoff_full : (∑ r₁ : Fin N, ∑ r₂ : Fin N, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫ else 0) =
      -∑ r : Fin N, ‖u r‖ ^ 2 := by
    have h0 : ‖∑ r : Fin N, u r‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow (by norm_num)]
    rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
    have hsp : ∀ r₁ : Fin N, ⟪u r₁, ∑ r₂ : Fin N, u r₂⟫ =
        ‖u r₁‖ ^ 2 + ∑ r₂ : Fin N, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫ else 0 := by
      intro r₁
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), real_inner_self_eq_norm_sq]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun r₂ hr₂ ↦ by simp [(Finset.mem_erase.mp hr₂).1.symm]
    rw [Finset.sum_congr rfl fun r₁ _ ↦ hsp r₁, Finset.sum_add_distrib] at h0
    linarith
  have hpair_sum : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
      (∑ π : Equiv.Perm (Fin N), ⟪u (π j₁), u (π j₂)⟫) =
        -(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2 := by
    intro j₁ j₂ hj
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    rw [← Finset.sum_fiberwise_of_maps_to (t := pairs)
      (g := fun π : Equiv.Perm (Fin N) ↦ (π j₁, π j₂))
      (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective.ne hj⟩)]
    have hp_eval : ∀ p ∈ pairs,
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ (π j₁, π j₂) = p),
          ⟪u (π j₁), u (π j₂)⟫) =
          (Nat.factorial (N - 2) : ℝ) * ⟪u p.1, u p.2⟫ := by
      intro ⟨r₁, r₂⟩ hp
      have hr : r₁ ≠ r₂ := (Finset.mem_filter.mp hp).2
      have hc : (Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ (π j₁, π j₂) = (r₁, r₂))) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ π j₁ = r₁ ∧ π j₂ = r₂) := by
        ext π; simp [Prod.ext_iff]
      have hval : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ π j₁ = r₁ ∧ π j₂ = r₂),
          ⟪u (π j₁), u (π j₂)⟫ = ⟪u r₁, u r₂⟫ := fun π hπ ↦ by
        rw [(Finset.mem_filter.mp hπ).2.1, (Finset.mem_filter.mp hπ).2.2]
      rw [hc, Finset.sum_congr rfl hval, Finset.sum_const, card_perm_pair_eq hN2 hj hr,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl hp_eval, ← Finset.mul_sum, Finset.sum_filter,
      ← Finset.univ_product_univ, Finset.sum_product, hoff_full]
    ring
  have hoff : (∑ π : Equiv.Perm (Fin N),
      ∑ j₁ ∈ S, ∑ j₂ ∈ S, if j₁ ≠ j₂ then ⟪u (π j₁), u (π j₂)⟫ else 0) =
      -((i : ℝ) * ((i : ℝ) - 1)) * (Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hswap1 : ∀ j₁ ∈ S,
        (∑ π : Equiv.Perm (Fin N), ∑ j₂ ∈ S, if j₁ ≠ j₂ then ⟪u (π j₁), u (π j₂)⟫ else 0) =
          ∑ j₂ ∈ S, if j₁ ≠ j₂ then
            (-(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2) else 0 := by
      intro j₁ _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs with hne
      · exact hpair_sum j₁ j₂ hne
      · simp
    rw [Finset.sum_congr rfl hswap1]
    have hinner_cnt : ∀ j₁ ∈ S,
        (∑ j₂ ∈ S, if j₁ ≠ j₂ then
          (-(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2) else 0) =
          ((i : ℝ) - 1) * (-(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2) := by
      intro j₁ hj₁
      rw [← Finset.add_sum_erase _ _ hj₁]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have herase : ∀ j₂ ∈ S.erase j₁,
          (if j₁ ≠ j₂ then (-(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2) else 0) =
            -(Nat.factorial (N - 2) : ℝ) * ∑ r : Fin N, ‖u r‖ ^ 2 :=
        fun j₂ hj₂ ↦ by simp [(Finset.mem_erase.mp hj₂).1.symm]
      rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem hj₁, hcardS,
        nsmul_eq_mul]
      have hi_pos : 0 < i := hcardS ▸ Finset.card_pos.mpr ⟨j₁, hj₁⟩
      rw [Nat.cast_sub hi_pos, Nat.cast_one]
    rw [Finset.sum_congr rfl hinner_cnt, Finset.sum_const, hcardS, nsmul_eq_mul]
    ring
  rw [hdiag, hoff]
  have hfac1 : (Nat.factorial (N - 1) : ℝ) = ((N : ℝ) - 1) * (Nat.factorial (N - 2) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN2
    have h1 : 2 + m - 1 = m + 1 := by omega
    have h2 : 2 + m - 2 = m := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have hfacN : (Nat.factorial N : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) * (Nat.factorial (N - 2) : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN2
    have h2 : 2 + m - 2 = m := by omega
    have hsucc : 2 + m = (m + 1) + 1 := by omega
    rw [h2, hsucc, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hfac2_ne : (Nat.factorial (N - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac1, hfacN]
  field_simp [hN_ne, hN1_ne, hfac2_ne]
  ring

private lemma sum_range_id_real (N : ℕ) :
    2 * ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_mul_sub (N : ℕ) :
    6 * ∑ i ∈ Finset.range N, (i : ℝ) * ((N : ℝ) - (i : ℝ)) =
      ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ i ∈ Finset.range (m + 1), (i : ℝ) * (((m + 1 : ℕ) : ℝ) - (i : ℝ)) =
        (∑ i ∈ Finset.range m, (i : ℝ) * ((m : ℝ) - (i : ℝ))) +
          ∑ i ∈ Finset.range m, (i : ℝ) + (m : ℝ) := by
      rw [Finset.sum_range_succ]
      push_cast
      have hlast : (m : ℝ) * ((m : ℝ) + 1 - (m : ℝ)) = (m : ℝ) := by ring
      rw [hlast, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have htri := sum_range_id_real m
    have h6 : 6 * ∑ i ∈ Finset.range (m + 1), (i : ℝ) * (((m + 1 : ℕ) : ℝ) - (i : ℝ)) =
        6 * (∑ i ∈ Finset.range m, (i : ℝ) * ((m : ℝ) - (i : ℝ))) +
          3 * (2 * ∑ i ∈ Finset.range m, (i : ℝ)) + 6 * (m : ℝ) := by
      rw [hsplit]; ring
    rw [h6, ih, htri]
    push_cast; ring

private lemma sum_range_sq_real (N : ℕ) :
    6 * ∑ i ∈ Finset.range N, (i : ℝ) ^ 2 =
      ((N : ℝ) - 1) * (N : ℝ) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_pred_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) ≤ (N : ℝ) ^ 2 / 2 := by
  have hle : ∑ i ∈ Finset.range N, (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) ≤
      ∑ i ∈ Finset.range N, (i : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact_mod_cast Nat.sub_le i 1
    · positivity
  have htri := sum_range_id_real N
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Deterministic permutation-averaged one-epoch smooth descent bound for Random Reshuffling from
any starting point `x₀ : E` (`0 < α ≤ 1 / (2 * L)`), proved from first principles over
`Equiv.Perm (Fin N)`. -/
theorem rr_perm_avg_descent_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {N : ℕ} (hN : 1 ≤ N) {L A σ : ℝ} (hL : 0 < L) {f : Fin N → E → ℝ}
    {gradF : Fin N → E → E}
    (hf : ∀ i : Fin N, HasLipschitzGradOn D L (f i) (gradF i))
    (hvar : ∀ z ∈ D, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i z - TauCeti.finiteSumGrad gradF z‖ ^ 2 ≤
      A * (TauCeti.finiteSumObj f z - fStar (TauCeti.finiteSumObj f)) + σ ^ 2)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / (2 * L)) (x₀ : E)
    (hD_inner : ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N →
      rrInnerIter gradF α σ₀ x₀ i ∈ D) :
    (Nat.factorial N : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin N),
          (TauCeti.finiteSumObj f (rrEpochStep gradF α π x₀) -
            fStar (TauCeti.finiteSumObj f)) ≤
      (1 + A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) *
          (TauCeti.finiteSumObj f x₀ - fStar (TauCeti.finiteSumObj f)) -
        (α / 4) * ‖TauCeti.finiteSumGrad gradF x₀‖ ^ 2 +
        L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) := by
  have hx₀ : x₀ ∈ D := by
    simpa [rrInnerIter_zero] using hD_inner 1 0 (Nat.zero_le N)
  let F := TauCeti.finiteSumObj f
  let G := TauCeti.finiteSumGrad gradF x₀
  have hFsmooth : HasLipschitzGradOn D L F (TauCeti.finiteSumGrad gradF) :=
    hasLipschitzGradOn_finiteSumObj hN hf
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hLα : L * α ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hα_le hL.le
    have hsimp : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    rwa [hsimp] at h
  have hLα_sq : (L * α) ^ 2 ≤ 1 / 4 := by
    have h0 : 0 ≤ L * α := by positivity
    calc (L * α) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hLα 2
      _ = 1 / 4 := by norm_num
  let gEpoch : Equiv.Perm (Fin N) → E :=
    fun π ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, gradF (π i) (rrInnerIter gradF α π x₀ i.1)
  have hEpoch_eq : ∀ π : Equiv.Perm (Fin N),
      rrEpochStep gradF α π x₀ = x₀ - α • gEpoch π := fun π ↦ by
    rw [rrEpochStep_eq_sub_sum]
    dsimp only [gEpoch]
    rw [smul_smul, div_eq_mul_inv]
  have hstep_π : ∀ π : Equiv.Perm (Fin N),
      F (rrEpochStep gradF α π x₀) - fStar F ≤
        (F x₀ - fStar F) - (α / 2) * ‖G‖ ^ 2 +
          (α * L ^ 2 / (2 * (N : ℝ))) *
            ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 := by
    intro π
    have hstepD : rrEpochStep gradF α π x₀ ∈ D := hD_inner π N le_rfl
    have hs := hFsmooth.apply_le_add_inner_add_div_norm_sq hx₀ hstepD
    have hdiff : rrEpochStep gradF α π x₀ - x₀ = -(α • gEpoch π) := by
      rw [hEpoch_eq π]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hα_pos.le] at hs
    have hpol : -α * ⟪G, gEpoch π⟫ =
        (α / 2) * ‖gEpoch π - G‖ ^ 2 - (α / 2) * ‖G‖ ^ 2 - (α / 2) * ‖gEpoch π‖ ^ 2 := by
      have hns := norm_sub_sq_real (gEpoch π) G
      rw [real_inner_comm] at hns
      have hm := congr_arg (fun t ↦ (α / 2) * t) hns
      have hlin : (α / 2) * ‖gEpoch π - G‖ ^ 2 =
          (α / 2) * (‖gEpoch π‖ ^ 2 - 2 * ⟪G, gEpoch π⟫ + ‖G‖ ^ 2) := hm
      linarith
    have hdamp : L / 2 * (α * ‖gEpoch π‖) ^ 2 - (α / 2) * ‖gEpoch π‖ ^ 2 ≤ 0 := by
      have hcoef : L * α ^ 2 / 2 - α / 2 ≤ 0 := by
        have h1 : α * (L * α - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le (by linarith)
        linarith
      have heq : L / 2 * (α * ‖gEpoch π‖) ^ 2 - (α / 2) * ‖gEpoch π‖ ^ 2 =
          (L * α ^ 2 / 2 - α / 2) * ‖gEpoch π‖ ^ 2 := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)
    have hG_perm : G = (N : ℝ)⁻¹ • ∑ i : Fin N, gradF (π i) x₀ := by
      dsimp only [G]
      rw [TauCeti.finiteSumGrad_def]
      congr 1
      exact (Equiv.Perm.sum_comp π Finset.univ (fun r ↦ gradF r x₀) (by simp)).symm
    have hg_diff : gEpoch π - G =
        (N : ℝ)⁻¹ • ∑ i : Fin N, (gradF (π i) (rrInnerIter gradF α π x₀ i.1) - gradF (π i) x₀) := by
      dsimp only [gEpoch]
      rw [hG_perm, ← smul_sub, ← Finset.sum_sub_distrib]
    have hcs_drift : ‖gEpoch π - G‖ ^ 2 ≤
        (L ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 := by
      rw [hg_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), mul_pow]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin N))
        (fun i ↦ gradF (π i) (rrInnerIter gradF α π x₀ i.1) - gradF (π i) x₀)
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      have hlip_sum : ∑ i : Fin N,
          ‖gradF (π i) (rrInnerIter gradF α π x₀ i.1) - gradF (π i) x₀‖ ^ 2 ≤
          L ^ 2 * ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 := by
        have hbij : (∑ i : Fin N, ‖rrInnerIter gradF α π x₀ i.1 - x₀‖ ^ 2) =
            ∑ j ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 :=
          Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [← hbij, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hl := (hf (π i)).lipschitz (hD_inner π i.1 i.2.le) hx₀
        exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow _ _ 2)
      calc (N : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin N,
              (gradF (π i) (rrInnerIter gradF α π x₀ i.1) - gradF (π i) x₀)‖ ^ 2
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (L ^ 2 *
              ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_left hlip_sum hNpos.le)) (by positivity)
        _ = (L ^ 2 / (N : ℝ)) *
              ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 := by
            field_simp [hNpos.ne']
    have hmul_cs := mul_le_mul_of_nonneg_left hcs_drift (show 0 ≤ α / 2 by positivity)
    have hmul_eq : (α / 2) * ((L ^ 2 / (N : ℝ)) *
        ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2) =
        (α * L ^ 2 / (2 * (N : ℝ))) *
          ∑ i ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 := by ring
    change F (rrEpochStep gradF α π x₀) ≤ F x₀ + -(α * ⟪G, gEpoch π⟫) +
      L / 2 * (α * ‖gEpoch π‖) ^ 2 at hs
    linarith
  let S : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
    ((Nat.factorial N : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2)
  have havg_step :
      (Nat.factorial N : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin N), (F (rrEpochStep gradF α π x₀) - fStar F) ≤
        (F x₀ - fStar F) - (α / 2) * ‖G‖ ^ 2 + (α * L ^ 2 / 2) * S := by
    have hmul_le := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun π _ ↦ hstep_π π) (inv_nonneg.mpr hfac_pos.le)
    refine hmul_le.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    dsimp only [S]
    rw [← Finset.mul_sum]
    field_simp [hfac_pos.ne', hNpos.ne']
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr hfac_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let VarX : ℝ := (N : ℝ)⁻¹ * ∑ r : Fin N, ‖gradF r x₀ - G‖ ^ 2
  have hVarX_nonneg : 0 ≤ VarX :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_bound : S ≤ (α ^ 2 / (N : ℝ)) * VarX + α ^ 2 * ‖G‖ ^ 2 := by
    rcases lt_or_ge N 2 with hN_lt | hN2
    · have hN1 : N = 1 := by omega
      have hS0 : S = 0 := by dsimp only [S]; subst hN1; simp
      rw [hS0]; positivity
    · let u : Fin N → E := fun r ↦ gradF r x₀ - G
      have hu_zero : ∑ r : Fin N, u r = 0 := by
        simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        dsimp only [G]
        rw [TauCeti.finiteSumGrad_def, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul, sub_self]
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have hi_bound : ∀ i ∈ Finset.range N,
          (Nat.factorial N : ℝ)⁻¹ *
              ∑ π : Equiv.Perm (Fin N), ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 ≤
            2 * (α * L / (N : ℝ)) ^ 2 *
                (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) * ((N : ℝ) * S) +
              2 * (α / (N : ℝ)) ^ 2 *
                (((i : ℝ) * ((N : ℝ) - (i : ℝ)) / ((N : ℝ) - 1)) * VarX) +
              2 * (α * (i : ℝ) / (N : ℝ)) ^ 2 * ‖G‖ ^ 2 := by
        intro i hi_mem
        have hiN : i < N := Finset.mem_range.mp hi_mem
        rcases eq_or_ne i 0 with rfl | hi0
        · simp
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          let U : Equiv.Perm (Fin N) → E := fun π ↦
            -((α / (N : ℝ)) • ∑ j ∈ Finset.range i,
              (if h : j < N then
                gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
              else 0))
          let V : Equiv.Perm (Fin N) → E := fun π ↦
            -((α / (N : ℝ)) • ∑ j ∈ Finset.range i,
              (if h : j < N then u (π ⟨j, h⟩) else 0))
          let W : E := -((α * (i : ℝ) / (N : ℝ)) • G)
          have hdecomp : ∀ π : Equiv.Perm (Fin N),
              rrInnerIter gradF α π x₀ i - x₀ = U π + (V π + W) := by
            intro π
            rw [rrInnerIter_eq_sub_sum gradF α π x₀ hiN.le]
            have hsum_split :
                (∑ j ∈ Finset.range i,
                  (if h : j < N then gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) else 0)) =
                (∑ j ∈ Finset.range i,
                  (if h : j < N then
                    gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                  else 0)) +
                (∑ j ∈ Finset.range i,
                  (if h : j < N then u (π ⟨j, h⟩) else 0)) +
                (i : ℝ) • G := by
              have hterm : ∀ j ∈ Finset.range i,
                  (if h : j < N then gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) else 0) =
                  ((if h : j < N then
                    gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                  else 0) +
                  (if h : j < N then u (π ⟨j, h⟩) else 0)) + G := by
                intro j hj
                have hjN : j < N := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hiN.le
                simp only [hjN, ↓reduceDIte, u]; abel
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
            rw [hsum_split]
            dsimp only [U, V, W]
            have hW_eq : (α / (N : ℝ)) • ((i : ℝ) • G) = (α * (i : ℝ) / (N : ℝ)) • G := by
              rw [smul_smul]; ring_nf
            rw [smul_add, smul_add, hW_eq]
            abel
          have hU_bound : ∀ π : Equiv.Perm (Fin N),
              ‖U π‖ ^ 2 ≤ (α * L / (N : ℝ)) ^ 2 * ((i - 1 : ℕ) : ℝ) *
                ∑ j ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 := by
            intro π
            dsimp only [U]
            have hdrop0 : (∑ j ∈ Finset.range i,
                (if h : j < N then
                  gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                else 0)) =
                ∑ j ∈ Finset.Ico 1 i,
                  (if h : j < N then
                    gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                  else 0) := by
              rw [← Finset.sum_range_add_sum_Ico _ hi1]; simp
            rw [hdrop0, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico 1 i)
              (fun j ↦ if h : j < N then
                gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
              else 0)
            rw [Nat.card_Ico] at hcs
            have hsub : Finset.Ico 1 i ⊆ Finset.range N := fun j hj ↦
              Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_Ico.mp hj).2 hiN)
            have hlip_j : (∑ j ∈ Finset.Ico 1 i,
                ‖if h : j < N then
                  gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                else 0‖ ^ 2) ≤
                L ^ 2 * ∑ j ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 := by
              calc (∑ j ∈ Finset.Ico 1 i,
                    ‖if h : j < N then
                      gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                    else 0‖ ^ 2)
                  ≤ ∑ j ∈ Finset.Ico 1 i, L ^ 2 * ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    have hjN : j < N := Finset.mem_range.mp (hsub hj)
                    simp only [hjN, ↓reduceDIte]
                    exact (pow_le_pow_left₀ (norm_nonneg _)
                      ((hf (π ⟨j, hjN⟩)).lipschitz (hD_inner π j hjN.le) hx₀) 2).trans_eq
                        (mul_pow _ _ 2)
                _ ≤ ∑ j ∈ Finset.range N, L ^ 2 * ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
                _ = L ^ 2 * ∑ j ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 :=
                    (Finset.mul_sum _ _ _).symm
            calc (α / (N : ℝ)) ^ 2 *
                  ‖∑ j ∈ Finset.Ico 1 i,
                    (if h : j < N then
                      gradF (π ⟨j, h⟩) (rrInnerIter gradF α π x₀ j) - gradF (π ⟨j, h⟩) x₀
                    else 0)‖ ^ 2
                ≤ (α / (N : ℝ)) ^ 2 *
                    (((i - 1 : ℕ) : ℝ) *
                      (L ^ 2 * ∑ j ∈ Finset.range N,
                        ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (hcs.trans (mul_le_mul_of_nonneg_left hlip_j (Nat.cast_nonneg _)))
                    (by positivity)
              _ = (α * L / (N : ℝ)) ^ 2 * ((i - 1 : ℕ) : ℝ) *
                    ∑ j ∈ Finset.range N, ‖rrInnerIter gradF α π x₀ j - x₀‖ ^ 2 := by ring
          have hV_sum_zero : ∑ π : Equiv.Perm (Fin N), V π = 0 := by
            dsimp only [V]
            have hneg_sum : (∑ π : Equiv.Perm (Fin N),
                -((α / (N : ℝ)) • ∑ j ∈ Finset.range i,
                  (if h : j < N then u (π ⟨j, h⟩) else 0))) =
                -((α / (N : ℝ)) • ∑ π : Equiv.Perm (Fin N),
                  ∑ j ∈ Finset.range i, (if h : j < N then u (π ⟨j, h⟩) else 0)) := by
              rw [Finset.sum_neg_distrib, Finset.smul_sum]
            rw [hneg_sum, Finset.sum_comm]
            have hj0 : ∀ j ∈ Finset.range i,
                (∑ π : Equiv.Perm (Fin N), if h : j < N then u (π ⟨j, h⟩) else 0) = 0 := by
              intro j hj
              have hjN : j < N := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hiN.le
              simp only [hjN, ↓reduceDIte]
              rw [sum_perm_apply_vec u ⟨j, hjN⟩, hu_zero, smul_zero]
            rw [Finset.sum_eq_zero hj0, smul_zero, neg_zero]
          have hVW_pyth : (Nat.factorial N : ℝ)⁻¹ *
              ∑ π : Equiv.Perm (Fin N), ‖V π + W‖ ^ 2 =
              ((Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ‖V π‖ ^ 2) + ‖W‖ ^ 2 := by
            have hexp : ∀ π : Equiv.Perm (Fin N),
                ‖V π + W‖ ^ 2 = ‖V π‖ ^ 2 + 2 * ⟪V π, W⟫ + ‖W‖ ^ 2 :=
              fun π ↦ norm_add_sq_real (V π) W
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hV_sum_zero,
              inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
              Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_add]
            rw [inv_mul_cancel_left₀ hfac_pos.ne']
          have hV_var : (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ‖V π‖ ^ 2 =
              (α / (N : ℝ)) ^ 2 *
                (((i : ℝ) * ((N : ℝ) - (i : ℝ)) / ((N : ℝ) - 1)) * VarX) := by
            have hV_norm : ∀ π : Equiv.Perm (Fin N),
                ‖V π‖ ^ 2 = (α / (N : ℝ)) ^ 2 *
                  ‖∑ j ∈ Finset.range i, (if h : j < N then u (π ⟨j, h⟩) else 0)‖ ^ 2 := by
              intro π
              dsimp only [V]
              rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            simp_rw [hV_norm, ← Finset.mul_sum]
            rw [← mul_assoc, mul_comm (Nat.factorial N : ℝ)⁻¹, mul_assoc,
              sum_perm_norm_partial_sum_sq_zero_mean hN2 u hu_zero hiN.le]
          have hW_norm : ‖W‖ ^ 2 = (α * (i : ℝ) / (N : ℝ)) ^ 2 * ‖G‖ ^ 2 := by
            dsimp only [W]
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
          have hU_avg : (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ‖U π‖ ^ 2 ≤
              (α * L / (N : ℝ)) ^ 2 * ((i - 1 : ℕ) : ℝ) * ((N : ℝ) * S) := by
            refine (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (s := Finset.univ) fun π _ ↦ hU_bound π)
              (inv_nonneg.mpr hfac_pos.le)).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            dsimp only [S]
            rw [← mul_assoc (N : ℝ), mul_inv_cancel₀ hNpos.ne', one_mul, Finset.mul_sum,
              ← Finset.mul_sum]
            have hcomm : (Nat.factorial N : ℝ)⁻¹ *
                ((α * L / (N : ℝ)) ^ 2 * ((i - 1 : ℕ) : ℝ) *
                  ∑ x ∈ Finset.range N,
                    ∑ y : Equiv.Perm (Fin N), ‖rrInnerIter gradF α y x₀ x - x₀‖ ^ 2) =
              (α * L / (N : ℝ)) ^ 2 * ((i - 1 : ℕ) : ℝ) *
                ((Nat.factorial N : ℝ)⁻¹ *
                  ∑ x ∈ Finset.range N,
                    ∑ y : Equiv.Perm (Fin N), ‖rrInnerIter gradF α y x₀ x - x₀‖ ^ 2) := by ring
            rw [hcomm, Finset.mul_sum]
          have hpw_le : ∀ π : Equiv.Perm (Fin N),
              ‖rrInnerIter gradF α π x₀ i - x₀‖ ^ 2 ≤ 2 * ‖U π‖ ^ 2 + 2 * ‖V π + W‖ ^ 2 := by
            intro π; rw [hdecomp π]; exact norm_add_sq_le_two_mul (U π) (V π + W)
          have hsum_pw := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (s := Finset.univ) fun π _ ↦ hpw_le π)
            (inv_nonneg.mpr hfac_pos.le)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hsum_pw
          have h1 : (Nat.factorial N : ℝ)⁻¹ * (2 * ∑ π : Equiv.Perm (Fin N), ‖U π‖ ^ 2) =
              2 * ((Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ‖U π‖ ^ 2) := by ring
          have h2 : (Nat.factorial N : ℝ)⁻¹ * (2 * ∑ π : Equiv.Perm (Fin N), ‖V π + W‖ ^ 2) =
              2 * ((Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), ‖V π + W‖ ^ 2) := by ring
          rw [h1, h2, hVW_pyth, hV_var, hW_norm] at hsum_pw
          simp only [hi1, ↓reduceIte]
          linarith
      have hS_rec := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum hi_bound) (inv_nonneg.mpr hNpos.le)
      have hterm1 : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
          (2 * (α * L / (N : ℝ)) ^ 2 *
            (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) * ((N : ℝ) * S)) ≤ (1 / 4) * S := by
        have hpull : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
            (2 * (α * L / (N : ℝ)) ^ 2 *
              (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) * ((N : ℝ) * S)) =
            (2 * (L * α) ^ 2 / (N : ℝ) ^ 2 *
              ∑ i ∈ Finset.range N, (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0)) * S := by
          have hr : ∀ i ∈ Finset.range N,
              2 * (α * L / (N : ℝ)) ^ 2 *
                (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) * ((N : ℝ) * S) =
              (2 * (L * α) ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) * S)) *
                (if 1 ≤ i then ((i - 1 : ℕ) : ℝ) else 0) := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hr, ← Finset.mul_sum]
          field_simp [hNpos.ne']
        rw [hpull]
        refine mul_le_mul_of_nonneg_right ?_ hS_nonneg
        have hc1 := mul_le_mul_of_nonneg_left (sum_range_pred_le N)
          (show 0 ≤ 2 * (L * α) ^ 2 / (N : ℝ) ^ 2 by positivity)
        have hc2 : 2 * (L * α) ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / 2) = (L * α) ^ 2 := by
          field_simp [hNpos.ne']
        linarith
      have hterm2 : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
          (2 * (α / (N : ℝ)) ^ 2 *
            (((i : ℝ) * ((N : ℝ) - (i : ℝ)) / ((N : ℝ) - 1)) * VarX)) ≤
          (3 / 4) * ((α ^ 2 / (N : ℝ)) * VarX) := by
        have hpull : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
            (2 * (α / (N : ℝ)) ^ 2 *
              (((i : ℝ) * ((N : ℝ) - (i : ℝ)) / ((N : ℝ) - 1)) * VarX)) =
            (((N : ℝ) + 1) / (3 * (N : ℝ))) * ((α ^ 2 / (N : ℝ)) * VarX) := by
          have hs := sum_range_mul_sub N
          have hr : ∀ i ∈ Finset.range N,
              2 * (α / (N : ℝ)) ^ 2 *
                (((i : ℝ) * ((N : ℝ) - (i : ℝ)) / ((N : ℝ) - 1)) * VarX) =
              (2 * (α / (N : ℝ)) ^ 2 / ((N : ℝ) - 1) * VarX) *
                ((i : ℝ) * ((N : ℝ) - (i : ℝ))) := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hr, ← Finset.mul_sum]
          have hsum_eq : (∑ i ∈ Finset.range N, (i : ℝ) * ((N : ℝ) - (i : ℝ))) =
              ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) / 6 := by linarith
          rw [hsum_eq]
          field_simp [hNpos.ne', hN1_pos.ne']
          ring
        rw [hpull]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hterm3 : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
          (2 * (α * (i : ℝ) / (N : ℝ)) ^ 2 * ‖G‖ ^ 2) ≤ (3 / 4) * (α ^ 2 * ‖G‖ ^ 2) := by
        have hpull : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
            (2 * (α * (i : ℝ) / (N : ℝ)) ^ 2 * ‖G‖ ^ 2) =
            (((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / (3 * (N : ℝ) ^ 2)) * (α ^ 2 * ‖G‖ ^ 2) := by
          have hs := sum_range_sq_real N
          have hrew : ∀ i ∈ Finset.range N,
              2 * (α * (i : ℝ) / (N : ℝ)) ^ 2 * ‖G‖ ^ 2 =
                (2 * α ^ 2 / (N : ℝ) ^ 2 * ‖G‖ ^ 2) * (i : ℝ) ^ 2 := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
          have hsq_eq : (∑ i ∈ Finset.range N, (i : ℝ) ^ 2) =
              ((N : ℝ) - 1) * (N : ℝ) * (2 * (N : ℝ) - 1) / 6 := by linarith
          rw [hsq_eq]
          field_simp [hNpos.ne']
          ring
        rw [hpull]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add] at hS_rec
      change S ≤ _ at hS_rec
      linarith
  have hvar_x0 : VarX ≤ A * (F x₀ - fStar F) + σ ^ 2 := hvar x₀ hx₀
  have hL2α2 : L ^ 2 * α ^ 2 ≤ 1 / 4 := by
    simpa [mul_pow] using hLα_sq
  have hS_comb : (α * L ^ 2 / 2) * S ≤
      (A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) * (F x₀ - fStar F) +
        L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) + (α / 8) * ‖G‖ ^ 2 := by
    have hv := mul_le_mul_of_nonneg_left hvar_x0 (show 0 ≤ α ^ 2 / (N : ℝ) by positivity)
    have hSb2 : S ≤ (α ^ 2 / (N : ℝ)) * (A * (F x₀ - fStar F) + σ ^ 2) + α ^ 2 * ‖G‖ ^ 2 :=
      hS_bound.trans (add_le_add_left hv _)
    have h1 := mul_le_mul_of_nonneg_left hSb2 (show 0 ≤ α * L ^ 2 / 2 by positivity)
    have h2 : (α * L ^ 2 / 2) * (α ^ 2 * ‖G‖ ^ 2) ≤ (α / 8) * ‖G‖ ^ 2 := by
      have heq : (α * L ^ 2 / 2) * (α ^ 2 * ‖G‖ ^ 2) =
          (α / 2) * ((L ^ 2 * α ^ 2) * ‖G‖ ^ 2) := by ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hL2α2 (sq_nonneg ‖G‖))
        (show 0 ≤ α / 2 by positivity)
      linarith
    have hexp : (α * L ^ 2 / 2) * ((α ^ 2 / (N : ℝ)) * (A * (F x₀ - fStar F) + σ ^ 2) +
        α ^ 2 * ‖G‖ ^ 2) =
        (A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) * (F x₀ - fStar F) +
          L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) +
          (α * L ^ 2 / 2) * (α ^ 2 * ‖G‖ ^ 2) := by ring
    linarith
  have hG_nonneg : 0 ≤ ‖G‖ ^ 2 := sq_nonneg ‖G‖
  have hfinal : (Nat.factorial N : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), (F (rrEpochStep gradF α π x₀) - fStar F) ≤
      (1 + A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) * (F x₀ - fStar F) -
        (α / 4) * ‖G‖ ^ 2 + L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) := by
    have hlin : (F x₀ - fStar F) - (α / 2) * ‖G‖ ^ 2 +
        ((A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) * (F x₀ - fStar F) +
          L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) + (α / 8) * ‖G‖ ^ 2) ≤
        (1 + A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) * (F x₀ - fStar F) -
          (α / 4) * ‖G‖ ^ 2 + L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) := by
      have hα_pos' : 0 ≤ α * ‖G‖ ^ 2 := mul_nonneg hα_pos.le hG_nonneg
      linarith
    linarith
  exact hfinal

private lemma nonempty_of_prob_aux {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have hne : IsEmpty Ω := not_nonempty_iff.mp h
  have h1 : P Set.univ = 1 := measure_univ
  have h0 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
  exact one_ne_zero (h1.symm.trans h0)

private lemma integrable_finset_sum_aux {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a t, g i ω) =
        fun ω ↦ g a ω + ∑ i ∈ t, g i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    (∫ ω, ∑ i ∈ s, g i ω ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (g a) P := hg a (Finset.mem_insert_self a t)
    have ht_int : Integrable (fun ω ↦ ∑ i ∈ t, g i ω) P :=
      integrable_finset_sum_aux t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a t, g i ω) =
        fun ω ↦ g a ω + ∑ i ∈ t, g i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [heq, integral_add ha_int ht_int, Finset.sum_insert ha,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Expected one-epoch smooth descent inequality for Random Reshuffling prior to applying the
`(θ, μ)`-PL condition (`0 < α k ≤ 1 / (2 * L)`), under domain-restricted smoothness on `D`. -/
theorem rr_smooth_descent_step {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} {L A σ : ℝ} {f : Fin N → E → ℝ}
    {gradF : Fin N → E → E} {α : ℕ → ℝ} {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF α π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (α k) σ₀ (x k ω) i ∈ D)
    {k : ℕ} (hk : k < K) (hα_pos : 0 < α k) (hα_le : α k ≤ 1 / (2 * L)) :
    optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
      (1 + A * L ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) *
          optGap P (TauCeti.finiteSumObj f) (x k) -
        (α k / 4) * (∫ ω, ‖TauCeti.finiteSumGrad gradF (x k ω)‖ ^ 2 ∂P) +
        L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * (N : ℝ)) := by
  have hxk_L2 : MemLp (x k) 2 P := htraj.memLp_of_le hassm hD_inner hk.le
  obtain ⟨hN, hL, hf, _, _, hvar, _, hxD, hπ_meas, hindep, hunif⟩ := hassm
  let F := TauCeti.finiteSumObj f
  have hFsmooth : HasLipschitzGradOn D L F (TauCeti.finiteSumGrad gradF) :=
    hasLipschitzGradOn_finiteSumObj hN hf
  let ω₀ : Ω := Classical.choice (nonempty_of_prob_aux P)
  have href : x k ω₀ ∈ D := hxD k hk.le ω₀
  have hFk_int : Integrable (fun ω ↦ F (x k ω) - fStar F) P :=
    (integrable_comp_hasLipschitzGradOn href hFsmooth hxk_L2 (hxD k hk.le)).sub
      (integrable_const _)
  have hgrad_L2 : MemLp (fun ω ↦ TauCeti.finiteSumGrad gradF (x k ω)) 2 P :=
    memLp_comp_lipschitzOn href hFsmooth.continuous_grad
      (fun a ha b hb ↦ hFsmooth.lipschitz ha hb) hxk_L2 (hxD k hk.le)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradF (x k ω)‖ ^ 2) P :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hF_step_int : ∀ σ₀ : Equiv.Perm (Fin N),
      Integrable (fun ω ↦ F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) P := fun σ₀ ↦
    (integrable_comp_hasLipschitzGradOn href hFsmooth
      (memLp_rrEpochStep hf (α k) (@measurable_const (Equiv.Perm (Fin N)) Ω ⊤ m σ₀) hxk_L2
        (fun j hj ω ↦ hD_inner k hk σ₀ j hj ω))
      (fun ω ↦ hD_inner k hk σ₀ N le_rfl ω)).sub (integrable_const _)
  have hpart : ∀ ω : Ω, F (x (k + 1) ω) - fStar F =
      ∑ σ₀ : Equiv.Perm (Fin N),
        (if π k ω = σ₀ then (1 : ℝ) else 0) *
          (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) := fun ω ↦ by
    rw [htraj k hk ω, Finset.sum_eq_single (π k ω)]
    · simp
    · intro σ₀ _ hne; simp [hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hterm_eq : ∀ σ₀ : Equiv.Perm (Fin N),
      (∫ ω, (if π k ω = σ₀ then (1 : ℝ) else 0) *
          (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) ∂P) =
        (Nat.factorial N : ℝ)⁻¹ *
          ∫ ω, (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) ∂P := by
    intro σ₀
    let indFun : Equiv.Perm (Fin N) → ℝ := fun τ ↦ if τ = σ₀ then 1 else 0
    let valFun : E → ℝ := fun z ↦ F (rrEpochStep gradF (α k) σ₀ z) - fStar F
    have hval_cont : Continuous valFun := by
      have hiter_cont : ∀ i : ℕ, Continuous (fun z : E ↦ rrInnerIter gradF (α k) σ₀ z i) := by
        intro i
        induction i with
        | zero => exact continuous_id
        | succ j ih =>
          by_cases hj : j < N
          · have heq : (fun z : E ↦ rrInnerIter gradF (α k) σ₀ z (j + 1)) =
                fun z ↦ rrInnerIter gradF (α k) σ₀ z j -
                  (α k / (N : ℝ)) • gradF (σ₀ ⟨j, hj⟩) (rrInnerIter gradF (α k) σ₀ z j) :=
              funext fun z ↦ rrInnerIter_succ_of_lt gradF (α k) σ₀ z hj
            rw [heq]
            exact ih.sub (continuous_const.smul ((hf (σ₀ ⟨j, hj⟩)).continuous_grad.comp ih))
          · have heq : (fun z : E ↦ rrInnerIter gradF (α k) σ₀ z (j + 1)) =
                fun z ↦ rrInnerIter gradF (α k) σ₀ z j :=
              funext fun z ↦ rrInnerIter_succ_of_ge gradF (α k) σ₀ z (not_lt.mp hj)
            rwa [heq]
      exact (hFsmooth.continuous.comp (hiter_cont N)).sub continuous_const
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
    have hind_int := (hindep k hk).integral_fun_comp_mul_comp
      (hπ_meas k hk).aemeasurable hxk_L2.aestronglyMeasurable.aemeasurable
      (Measurable.of_discrete (f := indFun)).aestronglyMeasurable
      hval_cont.measurable.aestronglyMeasurable
    have hind_eval : (∫ ω, indFun (π k ω) ∂P) = (Nat.factorial N : ℝ)⁻¹ := by
      have hind_set : (fun ω ↦ indFun (π k ω)) = (π k ⁻¹' {σ₀}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : π k ω = σ₀ <;> simp [indFun, h]
      rw [hind_set, integral_indicator_const _ (hπ_meas k hk trivial),
        smul_eq_mul, mul_one, hunif k hk σ₀]
    rw [hind_eval] at hind_int
    exact hind_int
  have hterm_int : ∀ σ₀ : Equiv.Perm (Fin N),
      Integrable (fun ω ↦ (if π k ω = σ₀ then (1 : ℝ) else 0) *
        (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) P := by
    intro σ₀
    have heq : (fun ω ↦ (if π k ω = σ₀ then (1 : ℝ) else 0) *
        (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) =
        (π k ⁻¹' {σ₀}).indicator
          (fun ω ↦ F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) := by
      ext ω; by_cases h : π k ω = σ₀ <;> simp [h]
    rw [heq]
    exact (hF_step_int σ₀).indicator (hπ_meas k hk trivial)
  have hopt_k1 : optGap P F (x (k + 1)) =
      ∫ ω, ((Nat.factorial N : ℝ)⁻¹ *
        ∑ σ₀ : Equiv.Perm (Fin N),
          (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) ∂P := by
    rw [optGap_def]
    calc (∫ ω, (F (x (k + 1) ω) - fStar F) ∂P)
        = ∫ ω, ∑ σ₀ : Equiv.Perm (Fin N),
            (if π k ω = σ₀ then (1 : ℝ) else 0) *
              (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) ∂P :=
          integral_congr_ae (Eventually.of_forall hpart)
      _ = ∑ σ₀ : Equiv.Perm (Fin N),
            ∫ ω, (if π k ω = σ₀ then (1 : ℝ) else 0) *
              (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) ∂P :=
          integral_finset_sum_aux Finset.univ fun σ₀ _ ↦ hterm_int σ₀
      _ = (Nat.factorial N : ℝ)⁻¹ *
            ∑ σ₀ : Equiv.Perm (Fin N),
              ∫ ω, (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F) ∂P := by
          rw [Finset.sum_congr rfl fun σ₀ _ ↦ hterm_eq σ₀, ← Finset.mul_sum]
      _ = ∫ ω, ((Nat.factorial N : ℝ)⁻¹ *
            ∑ σ₀ : Equiv.Perm (Fin N),
              (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) ∂P := by
          rw [← integral_finset_sum_aux Finset.univ fun σ₀ _ ↦ hF_step_int σ₀,
            ← integral_const_mul]
  have hlhs_int : Integrable (fun ω ↦ (Nat.factorial N : ℝ)⁻¹ *
      ∑ σ₀ : Equiv.Perm (Fin N),
        (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) P :=
    (integrable_finset_sum_aux Finset.univ fun σ₀ _ ↦ hF_step_int σ₀).const_mul _
  have hrhs12_int : Integrable (fun ω ↦
      (1 + A * L ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) * (F (x k ω) - fStar F) -
        (α k / 4) * ‖TauCeti.finiteSumGrad gradF (x k ω)‖ ^ 2) P :=
    (hFk_int.const_mul _).sub (hgrad_sq_int.const_mul _)
  have hrhs3_int : Integrable (fun _ : Ω ↦ L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) P :=
    integrable_const _
  rw [hopt_k1]
  calc (∫ ω, ((Nat.factorial N : ℝ)⁻¹ *
          ∑ σ₀ : Equiv.Perm (Fin N),
            (F (rrEpochStep gradF (α k) σ₀ (x k ω)) - fStar F)) ∂P)
      ≤ ∫ ω, (((1 + A * L ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) * (F (x k ω) - fStar F) -
          (α k / 4) * ‖TauCeti.finiteSumGrad gradF (x k ω)‖ ^ 2) +
          L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) ∂P :=
        integral_mono hlhs_int (hrhs12_int.add hrhs3_int) fun ω ↦
          rr_perm_avg_descent_step hN hL hf hvar hα_pos hα_le (x k ω)
            (fun σ₀ i hi ↦ hD_inner k hk σ₀ i hi ω)
    _ = (1 + A * L ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) * optGap P F (x k) -
          (α k / 4) * (∫ ω, ‖TauCeti.finiteSumGrad gradF (x k ω)‖ ^ 2 ∂P) +
          L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * (N : ℝ)) := by
        rw [integral_add hrhs12_int hrhs3_int,
          integral_sub (hFk_int.const_mul _) (hgrad_sq_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          optGap_def]

/-- Expected `(θ, μ)`-PL descent recursion for Random Reshuffling (`0 < α k ≤ 1 / (2 * L)`),
under domain-restricted smoothness and `(θ, μ)`-PL on `D`:
`optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
  (1 + A * L ^ 2 * (α k) ^ 3 / (2 * N)) * optGap P (TauCeti.finiteSumObj f) (x k) -
    (μ * α k / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
    L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * N)`. -/
theorem rr_descent_step {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} {L A σ θ μ : ℝ} {f : Fin N → E → ℝ}
    {gradF : Fin N → E → E} {α : ℕ → ℝ} {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF α π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF (α k) σ₀ (x k ω) i ∈ D)
    {k : ℕ} (hk : k < K) (hα_pos : 0 < α k) (hα_le : α k ≤ 1 / (2 * L)) :
    optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
      (1 + A * L ^ 2 * (α k) ^ 3 / (2 * (N : ℝ))) *
          optGap P (TauCeti.finiteSumObj f) (x k) -
        (μ * α k / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
        L ^ 2 * σ ^ 2 * (α k) ^ 3 / (2 * (N : ℝ)) := by
  have hsmooth_step := rr_smooth_descent_step P htraj hassm hD_inner hk hα_pos hα_le
  have hxk_L2 : MemLp (x k) 2 P := htraj.memLp_of_le hassm hD_inner hk.le
  obtain ⟨hN, _, hf, _, _, _, _, hxD, _, _, _⟩ := hassm
  have hFsmooth : HasLipschitzGradOn D L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF) :=
    hasLipschitzGradOn_finiteSumObj hN hf
  have hjensen := rpow_optGap_le_integral_norm_grad_sq_on P hFsmooth hPL hxk_L2 (hxD k hk.le)
  have hmul := mul_le_mul_of_nonneg_left hjensen (show 0 ≤ α k / 4 by positivity)
  linarith


end Papers.arxiv_2406_05637

end
