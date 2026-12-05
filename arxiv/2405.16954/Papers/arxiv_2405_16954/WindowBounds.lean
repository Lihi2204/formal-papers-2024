module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.ErrorEstimate

/-!
# Time-Window Iterate Bounds (`arXiv:2405.16954`)

This module formalizes the time-window iterate diameter bounds (`lem:iterate-bound`) from Junwen
Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex setting: A
time window-based analysis*, `arXiv:2405.16954` (2024).

When `λ = 0` and `ν > 0`, the first inequality of `lem:iterate-bound` as literally stated admits
counterexamples (formalized in `WitnessesAndErrata.lean`); replacing `x^{γ_k}` in the momentum
difference slot with `meritFirst lam x (γ_k)` yields a unified theorem valid for all
`λ ∈ [0, 1)` and `ν ≥ 0`, while restricting to `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`
recovers the exact literal statement.

## Main declarations

* `Papers.arxiv_2405_16954.iterateBoundIota`: step-size threshold constant `ι`.
* `Papers.arxiv_2405_16954.iterate_bound_unified`,
  `Papers.arxiv_2405_16954.ae_iterate_bound_unified`: unified pathwise and almost-sure
  time-window iterate bounds valid for all `lam ∈ Set.Ico 0 1` and `0 ≤ nu`.
* `Papers.arxiv_2405_16954.ae_iterate_bound`: exact `lem:iterate-bound` under
  `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`.

## Source correspondence

* `\label{lem:iterate-bound}` (`sgdm.tex`, lines 612–626,
  1138–1288): `iterate_bound_unified`, `ae_iterate_bound`, `ae_iterate_bound_unified`.

## Formalization Notes

* At `λ = 0`, `ν > 0`, the proof condition `L ν α_{γ_k} ≤ λ ι` fails and the first literal
  inequality fails on nontrivial processes; repaired uniformly via `meritFirst`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section PathwiseIdentities

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abel_pow_sum_Ico {lam : ℝ} {v : ℕ → E} {m : ℕ} :
    ∀ r : ℕ, 1 ≤ r →
      ∑ i ∈ Finset.Ico m (m + r), lam ^ (m + r - 1 - i) • (v (i + 1) - v i) =
        (v (m + r) - lam ^ (r - 1) • v m) -
          (1 - lam) • ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) • v j := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have heq1 : m + (k + 1) = m + k + 1 := by omega
    rw [heq1, Finset.sum_Ico_succ_top (by omega : m ≤ m + k)]
    have hcongr1 :
        ∑ i ∈ Finset.Ico m (m + k), lam ^ (m + k + 1 - 1 - i) • (v (i + 1) - v i) =
          lam • ∑ i ∈ Finset.Ico m (m + k), lam ^ (m + k - 1 - i) • (v (i + 1) - v i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < m + k := (Finset.mem_Ico.mp hi).2
      rw [smul_smul, ← pow_succ', show m + k + 1 - 1 - i = m + k - 1 - i + 1 by omega]
    have hcongr2 :
        ∑ j ∈ Finset.Ico (m + 1) (m + k + 1), lam ^ (m + k - j) • v j =
          lam • (∑ j ∈ Finset.Ico (m + 1) (m + k), lam ^ (m + k - 1 - j) • v j) +
            v (m + k) := by
      rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ m + k), Nat.sub_self, pow_zero, one_smul,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < m + k := (Finset.mem_Ico.mp hj).2
      rw [smul_smul, ← pow_succ', show m + k - j = m + k - 1 - j + 1 by omega]
    rw [hcongr1, ih, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, hcongr2]
    have hpow : lam • (lam ^ (k - 1) • v m) = lam ^ (k + 1 - 1) • v m := by
      rw [smul_smul, ← pow_succ', show k - 1 + 1 = k + 1 - 1 by omega]
    have hcomm : lam • ((1 - lam) • ∑ j ∈ Finset.Ico (m + 1) (m + k),
          lam ^ (m + k - 1 - j) • v j) =
        (1 - lam) • (lam • ∑ j ∈ Finset.Ico (m + 1) (m + k),
          lam ^ (m + k - 1 - j) • v j) := by
      rw [smul_smul, smul_smul, mul_comm lam (1 - lam)]
    rw [smul_sub, smul_sub, hpow, hcomm, smul_add, sub_smul 1 lam (v (m + k)), one_smul]
    abel

private lemma one_sub_mul_pow_sum_eq (lam : ℝ) {m r : ℕ} (hr : 1 ≤ r) :
    (1 - lam) * ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) =
      1 - lam ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have heq : m + (k + 1) = m + k + 1 := by omega
    rw [heq, Finset.sum_Ico_succ_top (by omega : m + 1 ≤ m + k)]
    have hcongr :
        ∑ j ∈ Finset.Ico (m + 1) (m + k), lam ^ (m + k + 1 - 1 - j) =
          lam * ∑ j ∈ Finset.Ico (m + 1) (m + k), lam ^ (m + k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < m + k := (Finset.mem_Ico.mp hj).2
      rw [← pow_succ', show m + k + 1 - 1 - j = m + k - 1 - j + 1 by omega]
    rw [hcongr, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_add, mul_one,
      ← mul_assoc, mul_comm (1 - lam) lam, mul_assoc, ih,
      show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
    ring

private lemma geom_sum_le_inv_one_sub {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (r : ℕ) :
    ∑ j ∈ Finset.range r, lam ^ j ≤ (1 - lam)⁻¹ := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hid : (1 - lam) * ∑ j ∈ Finset.range r, lam ^ j = 1 - lam ^ r := by
    induction r with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle : (1 - lam) * ∑ j ∈ Finset.range r, lam ^ j ≤ 1 := by
    rw [hid]; linarith [pow_nonneg hlam0 r]
  exact ((le_inv_mul_iff₀ h1lam).mpr hle).trans_eq (mul_one _)

private lemma norm_abel_pow_sum_le {α : ℕ → ℝ} {lam : ℝ} {e : ℕ → E}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {m n r : ℕ} (hr : 1 ≤ r) (hmn : n = m + r)
    {B : ℝ} (hB : ∀ ℓ ∈ Finset.Ioc m n, ‖∑ i ∈ Finset.Ico m ℓ, α i • e i‖ ≤ B) :
    ‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • e i‖ ≤ 2 * B := by
  subst hmn
  let S : ℕ → E := fun ℓ ↦ ∑ i ∈ Finset.Ico m ℓ, α i • e i
  have hSm : S m = 0 := by simp [S]
  have hinc : ∑ i ∈ Finset.Ico m (m + r), (lam ^ (m + r - 1 - i) * α i) • e i =
      ∑ i ∈ Finset.Ico m (m + r), lam ^ (m + r - 1 - i) • (S (i + 1) - S i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : m ≤ i := (Finset.mem_Ico.mp hi).1
    have hdiff : S (i + 1) - S i = α i • e i := by
      dsimp only [S]
      rw [Finset.sum_Ico_succ_top him, add_sub_cancel_left]
    rw [hdiff, smul_smul]
  rw [hinc, abel_pow_sum_Ico (v := S) r hr, hSm, smul_zero, sub_zero]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (m + r) (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  calc ‖S (m + r) - (1 - lam) • ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) • S j‖
      ≤ ‖S (m + r)‖ +
          ‖(1 - lam) • ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) • S j‖ :=
        norm_sub_le _ _
    _ = ‖S (m + r)‖ +
          (1 - lam) * ‖∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) • S j‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1lam]
    _ ≤ B + (1 - lam) * ∑ j ∈ Finset.Ico (m + 1) (m + r), ‖lam ^ (m + r - 1 - j) • S j‖ :=
        add_le_add (hB (m + r) (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))
          (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1lam)
    _ ≤ B + (1 - lam) * ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j) * B := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) h1lam)
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0 _)]
        have hj_mem := Finset.mem_Ico.mp hj
        exact mul_le_mul_of_nonneg_left (hB j (Finset.mem_Ioc.mpr ⟨hj_mem.1, hj_mem.2.le⟩))
          (pow_nonneg hlam0 _)
    _ = B + ((1 - lam) * ∑ j ∈ Finset.Ico (m + 1) (m + r), lam ^ (m + r - 1 - j)) * B := by
        rw [← Finset.sum_mul, mul_assoc]
    _ = B + (1 - lam ^ (r - 1)) * B := by rw [one_sub_mul_pow_sum_eq lam hr]
    _ ≤ B + 1 * B := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hB0)
        linarith [pow_nonneg hlam0 (r - 1)]
    _ = 2 * B := by ring

private lemma sum_alpha_sgdmTilde_sub_le {α : ℕ → ℝ} {nu : ℝ} (hα : ∀ i ≥ 1, 0 ≤ α i)
    (hanti : AntitoneOn α (Set.Ici 1)) (hnu : 0 ≤ nu) (x : ℕ → E) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ ≤
      nu * α m * ‖x m - x (m - 1)‖ +
        (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
  have h1 : ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ ≤
      ∑ i ∈ Finset.Ico m n,
        ((1 + nu) * (α i * ‖x i - x m‖) + nu * (α i * ‖x (i - 1) - x m‖)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : m ≤ i := (Finset.mem_Ico.mp hi).1
    have hαi : 0 ≤ α i := hα i (hm.trans him)
    have htri : ‖sgdmTilde nu x i - x m‖ ≤
        (1 + nu) * ‖x i - x m‖ + nu * ‖x (i - 1) - x m‖ := by
      have heq : sgdmTilde nu x i - x m =
          (1 + nu) • (x i - x m) - nu • (x (i - 1) - x m) := by
        rw [sgdmTilde_def]; module
      rw [heq]
      calc ‖(1 + nu) • (x i - x m) - nu • (x (i - 1) - x m)‖
          ≤ ‖(1 + nu) • (x i - x m)‖ + ‖nu • (x (i - 1) - x m)‖ := norm_sub_le _ _
        _ = (1 + nu) * ‖x i - x m‖ + nu * ‖x (i - 1) - x m‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hnu]
    calc α i * ‖sgdmTilde nu x i - x m‖
        ≤ α i * ((1 + nu) * ‖x i - x m‖ + nu * ‖x (i - 1) - x m‖) :=
          mul_le_mul_of_nonneg_left htri hαi
      _ = (1 + nu) * (α i * ‖x i - x m‖) + nu * (α i * ‖x (i - 1) - x m‖) := by ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hshift : ∑ i ∈ Finset.Ico m n, α i * ‖x (i - 1) - x m‖ ≤
      α m * ‖x m - x (m - 1)‖ + ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      exact mul_nonneg (hα m hm) (norm_nonneg _)
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt, norm_sub_rev (x (m - 1)) (x m)]
      refine add_le_add le_rfl ?_
      have hreidx : ∑ i ∈ Finset.Ico (m + 1) n, α i * ‖x (i - 1) - x m‖ =
          ∑ j ∈ Finset.Ico m (n - 1), α (j + 1) * ‖x j - x m‖ := by
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i hi j hj hij; rw [Finset.mem_Ico] at hi hj; omega
        · intro j hj
          refine ⟨j + 1, ?_, by omega⟩
          rw [Finset.mem_Ico] at hj ⊢; omega
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      rw [hreidx]
      calc ∑ j ∈ Finset.Ico m (n - 1), α (j + 1) * ‖x j - x m‖
          ≤ ∑ j ∈ Finset.Ico m (n - 1), α j * ‖x j - x m‖ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : 1 ≤ j := hm.trans (Finset.mem_Ico.mp hj).1
            exact mul_le_mul_of_nonneg_right
              (hanti hj1 (by omega : 1 ≤ j + 1) (Nat.le_succ j)) (norm_nonneg _)
        _ ≤ ∑ j ∈ Finset.Ico m n, α j * ‖x j - x m‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.sub_le n 1))
              fun j hj _ ↦ mul_nonneg (hα j (hm.trans (Finset.mem_Ico.mp hj).1)) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hshift hnu]

end NormedHelpers

section SGDMIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma sgdm_sub_base_rec {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) {m : ℕ} (hm : 1 ≤ m) :
    ∀ r : ℕ,
      x (m + r + 1) - x m =
        lam • (x (m + r) - x m) + lam • (x m - x (m - 1)) -
          ∑ i ∈ Finset.Ico m (m + r + 1), α i • sgdmGrad f nu x i (e i) := by
  intro r
  induction r with
  | zero =>
    have hstep := hx.step hm
    rw [add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, hstep]
    simp only [sub_self, smul_zero, zero_add]
    abel
  | succ k ih =>
    have hstep := hx.step (by omega : 1 ≤ m + k + 1)
    rw [show m + (k + 1) = m + k + 1 by omega]
    rw [show m + k + 1 - 1 = m + k by omega] at hstep
    rw [Finset.sum_Ico_succ_top (by omega : m ≤ m + k + 1)]
    have hlam_cancel :
        lam • (x (m + k + 1) - x (m + k)) + lam • (x (m + k) - x m) =
          lam • (x (m + k + 1) - x m) := by
      rw [← smul_add]; congr 1; abel
    have hsum : x (m + k + 1 + 1) - x m =
        lam • (x (m + k + 1) - x (m + k)) + (x (m + k + 1) - x m) -
          α (m + k + 1) • sgdmGrad f nu x (m + k + 1) (e (m + k + 1)) := by
      rw [hstep]; abel
    calc x (m + k + 1 + 1) - x m
        = lam • (x (m + k + 1) - x (m + k)) + (x (m + k + 1) - x m) -
            α (m + k + 1) • sgdmGrad f nu x (m + k + 1) (e (m + k + 1)) := hsum
      _ = lam • (x (m + k + 1) - x (m + k)) +
            (lam • (x (m + k) - x m) + lam • (x m - x (m - 1)) -
              ∑ i ∈ Finset.Ico m (m + k + 1), α i • sgdmGrad f nu x i (e i)) -
            α (m + k + 1) • sgdmGrad f nu x (m + k + 1) (e (m + k + 1)) := by rw [ih]
      _ = (lam • (x (m + k + 1) - x (m + k)) + lam • (x (m + k) - x m)) +
            lam • (x m - x (m - 1)) -
            (∑ i ∈ Finset.Ico m (m + k + 1), α i • sgdmGrad f nu x i (e i) +
              α (m + k + 1) • sgdmGrad f nu x (m + k + 1) (e (m + k + 1))) := by abel
      _ = lam • (x (m + k + 1) - x m) + lam • (x m - x (m - 1)) -
            (∑ i ∈ Finset.Ico m (m + k + 1), α i • sgdmGrad f nu x i (e i) +
              α (m + k + 1) • sgdmGrad f nu x (m + k + 1) (e (m + k + 1))) := by
          rw [hlam_cancel]

private lemma sgdm_sub_base_expansion {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) {m : ℕ} (hm : 1 ≤ m) :
    ∀ r : ℕ,
      x (m + r) - x m =
        ∑ j ∈ Finset.range r,
          lam ^ j • (lam • (x m - x (m - 1)) -
            ∑ i ∈ Finset.Ico m (m + (r - j)), α i • sgdmGrad f nu x i (e i)) := by
  intro r
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hrec := sgdm_sub_base_rec hx hm k
    rw [show m + k + 1 = m + (k + 1) by omega] at hrec
    rw [hrec, ih, Nat.sub_zero, pow_zero, one_smul, Finset.smul_sum]
    have hshift :
        ∑ j ∈ Finset.range k,
          lam • lam ^ j •
            (lam • (x m - x (m - 1)) -
              ∑ i ∈ Finset.Ico m (m + (k - j)), α i • sgdmGrad f nu x i (e i)) =
          ∑ j ∈ Finset.range k,
            lam ^ (j + 1) •
              (lam • (x m - x (m - 1)) -
                ∑ i ∈ Finset.Ico m (m + (k + 1 - (j + 1))),
                  α i • sgdmGrad f nu x i (e i)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← pow_succ', Nat.succ_sub_succ]
    rw [hshift]
    abel

private lemma sgdm_step_sub_prev_eq {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) {m : ℕ} (hm : 1 ≤ m) :
    ∀ r : ℕ,
      x (m + r) - x (m + r - 1) =
        lam ^ r • (x m - x (m - 1)) -
          ∑ i ∈ Finset.Ico m (m + r),
            (lam ^ (m + r - 1 - i) * α i) • sgdmGrad f nu x i (e i) := by
  intro r
  induction r with
  | zero => simp
  | succ k ih =>
    have hstep := hx.step (by omega : 1 ≤ m + k)
    have hdiff : x (m + k + 1) - x (m + k) =
        lam • (x (m + k) - x (m + k - 1)) -
          α (m + k) • sgdmGrad f nu x (m + k) (e (m + k)) := by
      rw [hstep]; abel
    rw [show m + (k + 1) = m + k + 1 by omega, Nat.add_sub_cancel, hdiff, ih,
      smul_sub, smul_smul, ← pow_succ', Finset.smul_sum,
      Finset.sum_Ico_succ_top (by omega : m ≤ m + k)]
    have hcongr :
        ∑ i ∈ Finset.Ico m (m + k),
          lam • (lam ^ (m + k - 1 - i) * α i) • sgdmGrad f nu x i (e i) =
          ∑ i ∈ Finset.Ico m (m + k),
            (lam ^ (m + k - i) * α i) • sgdmGrad f nu x i (e i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < m + k := (Finset.mem_Ico.mp hi).2
      rw [smul_smul, ← mul_assoc, ← pow_succ', show m + k - 1 - i + 1 = m + k - i by omega]
    rw [hcongr, Nat.sub_self, pow_zero, one_mul]
    abel

end SGDMIdentities

end PathwiseIdentities

section IterateBounds

private lemma three_term_sq_le {a b c eps : ℝ} (heps : 0 < eps) :
    (a + b + c) ^ 2 ≤ (1 + 2 / eps) * a ^ 2 + (2 + eps) * (b ^ 2 + c ^ 2) := by
  have hsq : 0 ≤ (2 * a - eps * (b + c)) ^ 2 / (2 * eps) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg : (2 * a - eps * (b + c)) ^ 2 / (2 * eps) =
      (2 / eps) * a ^ 2 - 2 * a * (b + c) + (eps / 2) * (b + c) ^ 2 := by
    field_simp [heps.ne']; ring
  have h1 : 2 * a * (b + c) ≤ (2 / eps) * a ^ 2 + (eps / 2) * (b + c) ^ 2 := by linarith
  have h2 : (b + c) ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (b - c)]
  have h3 : (a + b + c) ^ 2 = a ^ 2 + 2 * a * (b + c) + (b + c) ^ 2 := by ring
  nlinarith [h1, h2, h3]

/-- Helper constant `ι = (1/10) * min (1/10) (nu * (1 - lam) / (1 + 2 * nu))` from
`eq:step size requirement`. -/
def iterateBoundIota (lam nu : ℝ) : ℝ :=
  (1 / 10 : ℝ) * min (1 / 10 : ℝ) (nu * (1 - lam) / (1 + 2 * nu))

lemma iterateBoundIota_def (lam nu : ℝ) :
    iterateBoundIota lam nu =
      (1 / 10 : ℝ) * min (1 / 10 : ℝ) (nu * (1 - lam) / (1 + 2 * nu)) := by
  rfl

lemma iterateBoundIota_nonneg {lam nu : ℝ} (hlam : lam ≤ 1) (hnu : 0 ≤ nu) :
    0 ≤ iterateBoundIota lam nu := by
  rw [iterateBoundIota_def]
  have h1 : 0 ≤ nu * (1 - lam) / (1 + 2 * nu) :=
    div_nonneg (mul_nonneg hnu (sub_nonneg.mpr hlam)) (by linarith)
  exact mul_nonneg (by norm_num) (le_min (by norm_num) h1)

lemma iterateBoundIota_le {lam nu : ℝ} (hlam : lam < 1) (hnu : 0 ≤ nu) :
    iterateBoundIota lam nu ≤ 1 / 100 ∧
      iterateBoundIota lam nu ≤ nu * (1 - lam) / (10 * (1 + 2 * nu)) := by
  rw [iterateBoundIota_def]
  have hden : 1 + 2 * nu ≠ 0 := by linarith
  constructor
  · calc (1 / 10 : ℝ) * min (1 / 10 : ℝ) (nu * (1 - lam) / (1 + 2 * nu))
        ≤ (1 / 10 : ℝ) * (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = 1 / 100 := by norm_num
  · calc (1 / 10 : ℝ) * min (1 / 10 : ℝ) (nu * (1 - lam) / (1 + 2 * nu))
        ≤ (1 / 10 : ℝ) * (nu * (1 - lam) / (1 + 2 * nu)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = nu * (1 - lam) / (10 * (1 + 2 * nu)) := by field_simp [hden]

private lemma iterate_bound_step3_coeff {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let tildeTau : ℝ := 20 / (1 - lam)
    let c₁ : ℝ := ((tildeTau + 1) / (tildeTau - 1)) ^ 2 * ((2 + lam) / (2 * lam + 1)) * lam ^ 2
    let c₂ : ℝ := (2 * (2 + lam) / (1 - lam)) * (tildeTau / (tildeTau - 1)) ^ 2
    c₁ ≤ (1 + lam) / 2 ∧ c₂ ≤ 8 / (1 - lam) := by
  intro tildeTau c₁ c₂
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h2lam1 : 0 < 2 * lam + 1 := by linarith
  have h2lam : 0 < 2 + lam := by linarith
  have h19lam : 0 < 19 + lam := by linarith
  have ht_sub : tildeTau - 1 = (19 + lam) / (1 - lam) := by
    dsimp [tildeTau]; field_simp [h1lam.ne']; ring
  have ht_ratio1 : tildeTau / (tildeTau - 1) = 20 / (19 + lam) := by
    dsimp [tildeTau]; rw [ht_sub]; field_simp [h1lam.ne', h19lam.ne']
  have ht_ratio2 : (tildeTau + 1) / (tildeTau - 1) = 1 + 2 * (1 - lam) / (19 + lam) := by
    dsimp [tildeTau]; rw [ht_sub]; field_simp [h1lam.ne', h19lam.ne']; ring
  constructor
  · let q : ℝ := 2 * (1 - lam) / (19 + lam)
    have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg zero_le_two h1lam.le) h19lam.le
    have hq_le : q ≤ 2 / 19 := by
      dsimp [q]; rw [div_le_div_iff₀ h19lam (by norm_num)]; linarith
    have hsq_le : (1 + q) ^ 2 ≤ 1 + (19 / 9 : ℝ) * q := by nlinarith
    have hpoly : 38 * (1 - lam) / (9 * (19 + lam)) ≤
        (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 9 * (19 + lam) * ((1 - lam) * (4 * lam + 5)) -
          38 * (1 - lam) * (2 * (2 + lam) * (2 * lam + 1)) =
          (1 - lam) * (703 + 349 * lam - 116 * lam ^ 2) := by ring
      have hquad : 0 ≤ 703 + 349 * lam - 116 * lam ^ 2 := by nlinarith
      nlinarith [mul_nonneg h1lam.le hquad]
    have hq_bound : (19 / 9 : ℝ) * q ≤
        (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1)) := by
      calc (19 / 9 : ℝ) * q = 38 * (1 - lam) / (9 * (19 + lam)) := by
            dsimp [q]; field_simp [h19lam.ne']; ring
        _ ≤ (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1)) := hpoly
    have h1q : ((tildeTau + 1) / (tildeTau - 1)) ^ 2 ≤
        1 + (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1)) := by
      rw [ht_ratio2]; exact hsq_le.trans (add_le_add le_rfl hq_bound)
    have hlam_factor : ((2 + lam) / (2 * lam + 1)) * lam ^ 2 ≤ (2 + lam) * (2 * lam + 1) / 9 := by
      have hsq : lam ^ 2 ≤ ((2 * lam + 1) / 3) ^ 2 := pow_le_pow_left₀ hlam0 (by linarith) 2
      calc ((2 + lam) / (2 * lam + 1)) * lam ^ 2
          ≤ ((2 + lam) / (2 * lam + 1)) * ((2 * lam + 1) / 3) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 + lam) * (2 * lam + 1) / 9 := by field_simp [h2lam1.ne']; ring
    have hid : (1 + (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1))) *
        ((2 + lam) * (2 * lam + 1) / 9) = (1 + lam) / 2 := by
      field_simp [h2lam.ne', h2lam1.ne']; ring
    calc c₁ = ((tildeTau + 1) / (tildeTau - 1)) ^ 2 * (((2 + lam) / (2 * lam + 1)) * lam ^ 2) := by
          dsimp [c₁]; ring
      _ ≤ (1 + (1 - lam) * (4 * lam + 5) / (2 * (2 + lam) * (2 * lam + 1))) *
            ((2 + lam) * (2 * lam + 1) / 9) :=
          mul_le_mul h1q hlam_factor (by positivity) (by positivity)
      _ = (1 + lam) / 2 := hid
  · dsimp [c₂]; rw [ht_ratio1]
    have h20 : (20 / (19 + lam)) ^ 2 ≤ (20 / 19 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)) 2
    have hnum : 2 * (2 + lam) * (20 / (19 + lam)) ^ 2 ≤ 8 := by
      calc 2 * (2 + lam) * (20 / (19 + lam)) ^ 2
          ≤ 2 * 3 * (20 / 19 : ℝ) ^ 2 :=
            mul_le_mul (by linarith) h20 (by positivity) (by norm_num)
        _ ≤ 8 := by norm_num
    calc (2 * (2 + lam) / (1 - lam)) * (20 / (19 + lam)) ^ 2
        = (2 * (2 + lam) * (20 / (19 + lam)) ^ 2) / (1 - lam) := by ring
      _ ≤ 8 / (1 - lam) := div_le_div_of_nonneg_right hnum h1lam.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma sgdm_grad_sum_window_le {L fLow T : ℝ} (nu : ℝ) {f : E → ℝ} {α : ℕ → ℝ}
    (x : ℕ → E) (e : ℕ → E)
    (hf : IsSmoothLowerBounded L fLow f) (hα_pos : ∀ k ≥ 1, 0 < α k)
    {k t : ℕ} (hm1 : 1 ≤ windowIndex α T k)
    (hmt : windowIndex α T k < t) (htn : t ≤ windowIndex α T (k + 1))
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    ‖∑ i ∈ Finset.Ico m t, α i • sgdmGrad f nu x i (e i)‖ ≤
      T * ‖gradient f (x m)‖ + s +
        L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
  intro m n
  have hg_split : ∑ i ∈ Finset.Ico m t, α i • sgdmGrad f nu x i (e i) =
      (timeScale α m t) • gradient f (x m) - ∑ i ∈ Finset.Ico m t, α i • e i +
        ∑ i ∈ Finset.Ico m t, α i • (gradient f (sgdmTilde nu x i) - gradient f (x m)) := by
    rw [timeScale_def, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sgdmGrad_def]; module
  have htime_le : timeScale α m t ≤ T :=
    (timeScale_mono_right (fun i hi ↦ (hα_pos i (hm1.trans hi)).le) htn).trans hwin
  have htime_nn : 0 ≤ timeScale α m t :=
    timeScale_nonneg (fun i hi ↦ (hα_pos i (hm1.trans hi)).le) t
  have hgrad_sum :
      ‖∑ i ∈ Finset.Ico m t, α i • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖ ≤
        L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
    calc ‖∑ i ∈ Finset.Ico m t, α i • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖
        ≤ ∑ i ∈ Finset.Ico m t, ‖α i • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.Ico m t, α i * ‖gradient f (sgdmTilde nu x i) - gradient f (x m)‖ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le]
      _ ≤ ∑ i ∈ Finset.Ico m t, α i * (L * ‖sgdmTilde nu x i - x m‖) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (hf.hasLipschitzGrad.2.2 _ _)
            (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
      _ = L * ∑ i ∈ Finset.Ico m t, α i * ‖sgdmTilde nu x i - x m‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hf.pos.le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right htn)
            fun i hi _ ↦ mul_nonneg (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
              (norm_nonneg _)
  rw [hg_split]
  calc ‖(timeScale α m t) • gradient f (x m) - ∑ i ∈ Finset.Ico m t, α i • e i +
          ∑ i ∈ Finset.Ico m t, α i • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖
      ≤ ‖(timeScale α m t) • gradient f (x m)‖ + ‖∑ i ∈ Finset.Ico m t, α i • e i‖ +
          ‖∑ i ∈ Finset.Ico m t, α i • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ T * ‖gradient f (x m)‖ + s +
          L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
        refine add_le_add (add_le_add ?_ ?_) hgrad_sum
        · rw [norm_smul, Real.norm_of_nonneg htime_nn]
          exact mul_le_mul_of_nonneg_right htime_le (norm_nonneg _)
        · exact hs t ((mem_windowSet_iff α T k t).mpr ⟨hmt, htn⟩)

private lemma iterate_bound_W_le {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hx : IsSGDMSeq f lam nu α x e) (hT0 : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    let W : ℝ := (1 - lam)⁻¹ * (lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖)
    windowDiam α T lam x k ≤ W ∧
      ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ≤ T * W := by
  intro m n W
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hW_eq : (1 - lam) * W = lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
    dsimp [W]; field_simp [h1lam.ne']
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le (norm_nonneg _)
  have hW_nn : 0 ≤ W := by
    dsimp [W]
    have hL := hf.pos
    have h1 : 0 ≤ lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
        L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
      have := hT0.le; positivity
    exact mul_nonneg (inv_nonneg.mpr h1lam.le) h1
  have hx_le_W : ∀ ℓ, m ≤ ℓ → ℓ ≤ n → ‖x ℓ - x m‖ ≤ W := by
    intro ℓ hmℓ hℓn
    rcases eq_or_lt_of_le hmℓ with rfl | _
    · simpa using hW_nn
    · let r := ℓ - m
      have hmr : m + r = ℓ := Nat.add_sub_cancel' hmℓ
      have hexp := sgdm_sub_base_expansion hx hm1 r
      rw [hmr] at hexp
      have hterm_le : ∀ j ∈ Finset.range r,
          ‖lam ^ j • (lam • (x m - x (m - 1)) -
              ∑ i ∈ Finset.Ico m (m + (r - j)), α i • sgdmGrad f nu x i (e i))‖ ≤
            lam ^ j * ((1 - lam) * W) := by
        intro j hj
        have hjr : j < r := Finset.mem_range.mp hj
        let t := m + (r - j)
        have hg := sgdm_grad_sum_window_le nu x e hf hα_pos hm1 (by omega : m < t)
          (by omega : t ≤ n) hwin hs
        have hinner : ‖lam • (x m - x (m - 1)) -
            ∑ i ∈ Finset.Ico m t, α i • sgdmGrad f nu x i (e i)‖ ≤ (1 - lam) * W := by
          calc ‖lam • (x m - x (m - 1)) - ∑ i ∈ Finset.Ico m t, α i • sgdmGrad f nu x i (e i)‖
              ≤ ‖lam • (x m - x (m - 1))‖ +
                  ‖∑ i ∈ Finset.Ico m t, α i • sgdmGrad f nu x i (e i)‖ := norm_sub_le _ _
            _ ≤ lam * ‖x m - x (m - 1)‖ + (T * ‖gradient f (x m)‖ + s +
                  L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖) := by
                  rw [norm_smul, Real.norm_of_nonneg hlam0]; exact add_le_add le_rfl hg
            _ = (1 - lam) * W := by rw [hW_eq]; ring
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0 j)]
        exact mul_le_mul_of_nonneg_left hinner (pow_nonneg hlam0 j)
      rw [hexp]
      calc ‖∑ j ∈ Finset.range r, _‖
          ≤ ∑ j ∈ Finset.range r, ‖lam ^ j • _‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range r, lam ^ j * ((1 - lam) * W) := Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range r, lam ^ j) * ((1 - lam) * W) := by rw [← Finset.sum_mul]
        _ ≤ (1 - lam)⁻¹ * ((1 - lam) * W) :=
            mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hlam0 hlam1 r)
              (mul_nonneg h1lam.le hW_nn)
        _ = W := by rw [← mul_assoc, inv_mul_cancel₀ h1lam.ne', one_mul]
  have hz_le_W : ∀ ℓ, m < ℓ → ℓ ≤ n → ‖auxZ lam x ℓ - auxZ lam x m‖ ≤ W := by
    intro ℓ hmℓ hℓn
    have htel := hx.one_sub_smul_auxZ_sub hlam1.ne hm1 hmℓ.le
    have h0 : (1 - lam) * ‖auxZ lam x ℓ - auxZ lam x m‖ =
        ‖-∑ i ∈ Finset.Ico m ℓ, α i • sgdmGrad f nu x i (e i)‖ := by
      have := congrArg norm htel
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1lam.le] using this
    have hg := sgdm_grad_sum_window_le nu x e hf hα_pos hm1 hmℓ hℓn hwin hs
    have h1 : (1 - lam) * ‖auxZ lam x ℓ - auxZ lam x m‖ ≤ (1 - lam) * W := by
      rw [h0, norm_neg, hW_eq]
      have hnonneg : 0 ≤ lam * ‖x m - x (m - 1)‖ := mul_nonneg hlam0 (norm_nonneg _)
      linarith
    exact (mul_le_mul_iff_right₀ h1lam).mp h1
  refine ⟨?_, ?_⟩
  · rw [windowDiam_def]
    refine max_le (blockMaxNorm_le x hmn fun ℓ hℓ ↦ ?_)
      (blockMaxNorm_le (auxZ lam x) hmn fun ℓ hℓ ↦ ?_)
    · exact hx_le_W ℓ (Finset.mem_Ioc.mp hℓ).1.le (Finset.mem_Ioc.mp hℓ).2
    · exact hz_le_W ℓ (Finset.mem_Ioc.mp hℓ).1 (Finset.mem_Ioc.mp hℓ).2
  · calc ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖
        ≤ ∑ i ∈ Finset.Ico m n, α i * W := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_
            (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
          exact hx_le_W i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le
      _ = timeScale α m n * W := by rw [← Finset.sum_mul, timeScale_def]
      _ ≤ T * W := mul_le_mul_of_nonneg_right hwin hW_nn

private lemma iterate_bound_v_and_W {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hx : IsSGDMSeq f lam nu α x e) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_cond : (0 < lam → L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu) ∧
      (lam = 0 → L * nu * α (windowIndex α T k) ≤ 1 / 100))
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    let τ := 20 * (1 + 2 * nu) / (1 - lam)
    let ι := iterateBoundIota lam nu
    let v := (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ +
      (T * ‖gradient f (auxZ lam x m)‖ + s) / (1 - lam)
    let W := (1 - lam)⁻¹ * (lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖)
    W ≤ (20 / (19 + lam)) * v ∧
      windowDiam α T lam x k ^ 2 ≤
        (3 / 2 : ℝ) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          (15 / (1 - lam) ^ 2) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) := by
  intro m n τ ι v W
  have hL : 0 < L := hf.pos
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  obtain ⟨hd_le_W, hV_le⟩ := iterate_bound_W_le hf hlam hα_pos hx hT0 hk hwin hs
  have hW_nn : 0 ≤ W := (windowDiam_nonneg α T lam x k).trans hd_le_W
  have hW_eq : (1 - lam) * W = lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
    dsimp [W]; field_simp [h1lam.ne']
  have hτ_ge20 : 20 ≤ τ := by
    dsimp [τ]
    exact (le_div_iff₀ h1lam).mpr (by nlinarith only [hlam0, hnu])
  have hτ_inv : τ⁻¹ ≤ 1 / 20 := by
    rw [show (1 / 20 : ℝ) = (20 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hτ_ge20
  have hτ_nn : 0 ≤ τ := by linarith only [hτ_ge20]
  have hLT : L * T ≤ (1 - lam) / τ := by
    dsimp [τ]
    calc L * T ≤ L * ((1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) :=
          mul_le_mul_of_nonneg_left hT hL.le
      _ = (1 - lam) / (20 * (1 + 2 * nu) / (1 - lam)) := by
          field_simp [hL.ne', h1lam.ne']
  have hι_bounds := iterateBoundIota_le hlam1 hnu
  have hι_nn : 0 ≤ ι := iterateBoundIota_nonneg hlam1.le hnu
  have hgrad_xm : ‖gradient f (x m)‖ ≤
      ‖gradient f (auxZ lam x m)‖ + L * ‖auxZ lam x m - meritFirst lam x m‖ := by
    by_cases hlam_z : lam = 0
    · simp only [auxZ_zero, hlam_z]
      exact le_add_of_nonneg_right (mul_nonneg hL.le (norm_nonneg _))
    · have hxm_eq : meritFirst lam x m = x m := meritFirst_of_ne hlam_z x m
      calc ‖gradient f (x m)‖
          = ‖gradient f (auxZ lam x m) + (gradient f (x m) - gradient f (auxZ lam x m))‖ := by
            congr 1; abel
        _ ≤ ‖gradient f (auxZ lam x m)‖ + ‖gradient f (x m) - gradient f (auxZ lam x m)‖ :=
            norm_add_le _ _
        _ ≤ ‖gradient f (auxZ lam x m)‖ + L * ‖x m - auxZ lam x m‖ :=
            add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
        _ = ‖gradient f (auxZ lam x m)‖ + L * ‖auxZ lam x m - meritFirst lam x m‖ := by
            rw [hxm_eq, norm_sub_rev]
  have hmom_bound : lam * ‖x m - x (m - 1)‖ + L * nu * α m * ‖x m - x (m - 1)‖ ≤
      (1 + ι) * (1 - lam) * ‖auxZ lam x m - meritFirst lam x m‖ := by
    by_cases hlam_z : lam = 0
    · rw [hlam_z, zero_mul, zero_add, auxZ_zero, meritFirst_zero, sub_zero, mul_one]
      exact mul_le_mul_of_nonneg_right ((hstep_cond.2 hlam_z).trans (by linarith only [hι_nn]))
        (norm_nonneg _)
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_z)
      have hx1 : meritFirst lam x m = x m := meritFirst_of_ne hlam_z x m
      have hsc := congrArg norm (one_sub_smul_auxZ_sub_self hlam1.ne x m)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1lam.le, Real.norm_of_nonneg hlam0] at hsc
      rw [hx1]
      calc lam * ‖x m - x (m - 1)‖ + L * nu * α m * ‖x m - x (m - 1)‖
          ≤ lam * ‖x m - x (m - 1)‖ + lam * ι * ‖x m - x (m - 1)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hstep_cond.1 hlam_pos) (norm_nonneg _))
        _ = (1 + ι) * (lam * ‖x m - x (m - 1)‖) := by ring
        _ = (1 + ι) * ((1 - lam) * ‖auxZ lam x m - x m‖) := by rw [← hsc]
        _ = (1 + ι) * (1 - lam) * ‖auxZ lam x m - x m‖ := by ring
  have h1nu_lt : (1 + 2 * nu) * L * T / (1 - lam) ≤ (1 - lam) / 20 := by
    have heq : (1 + 2 * nu) / τ = (1 - lam) / 20 := by
      dsimp [τ]; field_simp [h1lam.ne', (show (0 : ℝ) < 1 + 2 * nu by linarith).ne']
    have hLT_mul := mul_le_mul_of_nonneg_left hLT (by linarith : 0 ≤ 1 + 2 * nu)
    calc (1 + 2 * nu) * L * T / (1 - lam)
        = (1 + 2 * nu) * (L * T) / (1 - lam) := by ring
      _ ≤ (1 + 2 * nu) * ((1 - lam) / τ) / (1 - lam) := div_le_div_of_nonneg_right hLT_mul h1lam.le
      _ = (1 + 2 * nu) / τ := by field_simp [h1lam.ne']
      _ = (1 - lam) / 20 := heq
  have hW_exact : W ≤ (20 / (19 + lam)) * v := by
    have htail_m := sum_alpha_sgdmTilde_sub_le (fun i hi ↦ (hα_pos i hi).le)
      hα_anti hnu x hm1 hmn.le
    have hLT_le : L * T ≤ (1 - lam) * τ⁻¹ := by rw [← div_eq_mul_inv]; exact hLT
    have hv_eq : (1 - lam) * v =
        (1 - lam) * (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ +
          (T * ‖gradient f (auxZ lam x m)‖ + s) := by
      dsimp [v]; field_simp [h1lam.ne']
    have h1a : (1 - lam) * W ≤
        (lam * ‖x m - x (m - 1)‖ + L * nu * α m * ‖x m - x (m - 1)‖) +
          T * ‖gradient f (x m)‖ + s +
          L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
      linarith only [hW_eq, mul_le_mul_of_nonneg_left htail_m hL.le]
    have h1 : (1 - lam) * W ≤
        ((1 + ι) * (1 - lam) + L * T) * ‖auxZ lam x m - meritFirst lam x m‖ +
          T * ‖gradient f (auxZ lam x m)‖ + s +
          L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
      calc (1 - lam) * W ≤ _ := h1a
        _ ≤ (1 + ι) * (1 - lam) * ‖auxZ lam x m - meritFirst lam x m‖ +
              T * (‖gradient f (auxZ lam x m)‖ + L * ‖auxZ lam x m - meritFirst lam x m‖) + s +
              L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ :=
            add_le_add (add_le_add (add_le_add hmom_bound
              (mul_le_mul_of_nonneg_left hgrad_xm hT0.le)) le_rfl) le_rfl
        _ = _ := by ring
    have hcoeff : (1 + ι) * (1 - lam) + L * T ≤ (1 - lam) * (1 + ι + τ⁻¹) := by
      linarith only [hLT_le]
    have h2 : (1 - lam) * W ≤ (1 - lam) * v +
        L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
      calc (1 - lam) * W ≤ _ := h1
        _ ≤ (1 - lam) * (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ +
              (T * ‖gradient f (auxZ lam x m)‖ + s) +
              L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
            linarith only [mul_le_mul_of_nonneg_right hcoeff
              (norm_nonneg (auxZ lam x m - meritFirst lam x m))]
        _ = (1 - lam) * v + L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by
            rw [hv_eq]
    have hmul : L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ≤
        (1 + 2 * nu) * L * (T * W) := by
      have hm0 := mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ (1 + 2 * nu) * L)
      dsimp only [m, n, W] at *
      linarith only [hm0]
    have h2' : (1 - lam) * W ≤ (1 - lam) * v + (1 + 2 * nu) * L * (T * W) := by
      linarith only [h2, hmul]
    have hdiv := div_le_div_of_nonneg_right h2' h1lam.le
    have hW_rel : W ≤ ((1 + 2 * nu) * L * T / (1 - lam)) * W + v := by
      calc W = (1 - lam) * W / (1 - lam) := by field_simp [h1lam.ne']
        _ ≤ ((1 - lam) * v + (1 + 2 * nu) * L * (T * W)) / (1 - lam) := hdiv
        _ = ((1 + 2 * nu) * L * T / (1 - lam)) * W + v := by field_simp [h1lam.ne']; ring
    have h3 : W ≤ ((1 - lam) / 20) * W + v :=
      hW_rel.trans (add_le_add (mul_le_mul_of_nonneg_right h1nu_lt hW_nn) le_rfl)
    have h19 : ((19 + lam) / 20) * W ≤ v := by linarith only [h3]
    calc W = (20 / (19 + lam)) * (((19 + lam) / 20) * W) := by
          field_simp [(by linarith only [hlam0] : 19 + lam ≠ 0)]
      _ ≤ (20 / (19 + lam)) * v := mul_le_mul_of_nonneg_left h19 (by positivity)
  refine ⟨hW_exact, ?_⟩
  have hv_nn : 0 ≤ v := by
    have h1 : 0 ≤ (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ := by positivity
    have h2 : 0 ≤ (T * ‖gradient f (auxZ lam x m)‖ + s) / (1 - lam) := by
      have hT_nn := hT0.le; positivity
    exact add_nonneg h1 h2
  have hW_bound : W ≤ (20 / 19 : ℝ) * v := hW_exact.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hlam0])) hv_nn)
  have h3t := three_term_sq_le (a := (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖)
    (b := T * ‖gradient f (auxZ lam x m)‖ / (1 - lam)) (c := s / (1 - lam))
    (eps := 10) (by norm_num)
  have hv_eq2 : v = (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ +
      T * ‖gradient f (auxZ lam x m)‖ / (1 - lam) + s / (1 - lam) := by dsimp [v]; ring
  rw [← hv_eq2] at h3t
  have hc1 : (20 / 19 : ℝ) ^ 2 * ((1 + 2 / (10 : ℝ)) * (1 + ι + τ⁻¹) ^ 2) ≤ 3 / 2 := by
    have hle : 1 + ι + τ⁻¹ ≤ 53 / 50 := by linarith only [hι_bounds.1, hτ_inv]
    have hnn : 0 ≤ 1 + ι + τ⁻¹ := by positivity
    have hsq_le : (1 + ι + τ⁻¹) ^ 2 ≤ (53 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ hnn hle 2
    nlinarith only [hsq_le]
  have hc2 : (20 / 19 : ℝ) ^ 2 * (2 + (10 : ℝ)) ≤ 15 := by norm_num
  have hc3 : (T * ‖gradient f (auxZ lam x m)‖ / (1 - lam)) ^ 2 + (s / (1 - lam)) ^ 2 =
      (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) / (1 - lam) ^ 2 := by
    rw [div_pow, div_pow, ← add_div, mul_pow]
  calc windowDiam α T lam x k ^ 2
      ≤ W ^ 2 := pow_le_pow_left₀ (windowDiam_nonneg α T lam x k) hd_le_W 2
    _ ≤ ((20 / 19 : ℝ) * v) ^ 2 := pow_le_pow_left₀ hW_nn hW_bound 2
    _ = (20 / 19 : ℝ) ^ 2 * v ^ 2 := by ring
    _ ≤ (20 / 19 : ℝ) ^ 2 * ((1 + 2 / (10 : ℝ)) *
          ((1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖) ^ 2 +
          (2 + (10 : ℝ)) * ((T * ‖gradient f (auxZ lam x m)‖ / (1 - lam)) ^ 2 +
            (s / (1 - lam)) ^ 2)) := mul_le_mul_of_nonneg_left h3t (by norm_num)
    _ = ((20 / 19 : ℝ) ^ 2 * ((1 + 2 / (10 : ℝ)) * (1 + ι + τ⁻¹) ^ 2)) *
          ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          ((20 / 19 : ℝ) ^ 2 * (2 + (10 : ℝ))) *
            ((T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) / (1 - lam) ^ 2) := by
        rw [hc3]; ring
    _ ≤ (3 / 2 : ℝ) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          15 * ((T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + s ^ 2) / (1 - lam) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hc2 (by positivity))
    _ = _ := by ring

private lemma iterate_bound_step3_W {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hx : IsSGDMSeq f lam nu α x e) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    ‖x n - x (n - 1)‖ ≤
      (lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + 2 * s +
        L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖) := by
  intro m n
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  let r := n - m
  have hr_pos : 1 ≤ r := by omega
  have hmr : m + r = n := Nat.add_sub_cancel' hmn.le
  have hstep3 := sgdm_step_sub_prev_eq hx hm1 r
  simp_rw [hmr] at hstep3
  have hg_split3 :
      ∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • sgdmGrad f nu x i (e i) =
        (∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • gradient f (x m)) -
          (∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • e i) +
          (∑ i ∈ Finset.Ico m n,
            (lam ^ (n - 1 - i) * α i) • (gradient f (sgdmTilde nu x i) - gradient f (x m))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sgdmGrad_def]; module
  have hpow_le_one : ∀ i, lam ^ (n - 1 - i) ≤ 1 := fun i ↦ pow_le_one₀ hlam0 hlam1.le
  have hpow_le_lam : lam ^ r ≤ lam := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, hq⟩
    rw [hq, pow_succ']
    exact mul_le_of_le_one_right hlam0 (pow_le_one₀ hlam0 hlam1.le)
  have hstep3_e : ‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • e i‖ ≤ 2 * s :=
    norm_abel_pow_sum_le hlam0 hlam1 hr_pos hmr.symm fun ℓ hℓ ↦
      hs ℓ ((mem_windowSet_iff α T k ℓ).mpr (Finset.mem_Ioc.mp hℓ))
  have hstep3_g0 :
      ‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • gradient f (x m)‖ ≤
        T * ‖gradient f (x m)‖ := by
    calc ‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • gradient f (x m)‖
        ≤ ∑ i ∈ Finset.Ico m n, ‖(lam ^ (n - 1 - i) * α i) • gradient f (x m)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico m n, α i * ‖gradient f (x m)‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hαi := (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam0 _) hαi)]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hαi (hpow_le_one i))
            (norm_nonneg _)
      _ = timeScale α m n * ‖gradient f (x m)‖ := by rw [← Finset.sum_mul, timeScale_def]
      _ ≤ T * ‖gradient f (x m)‖ := mul_le_mul_of_nonneg_right hwin (norm_nonneg _)
  have hstep3_lip :
      ‖∑ i ∈ Finset.Ico m n,
          (lam ^ (n - 1 - i) * α i) • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖ ≤
        L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
    calc ‖∑ i ∈ Finset.Ico m n,
            (lam ^ (n - 1 - i) * α i) • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖
        ≤ ∑ i ∈ Finset.Ico m n,
            ‖(lam ^ (n - 1 - i) * α i) • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico m n, α i * (L * ‖sgdmTilde nu x i - x m‖) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hαi := (hα_pos i (hm1.trans (Finset.mem_Ico.mp hi).1)).le
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlam0 _) hαi)]
          exact mul_le_mul (mul_le_of_le_one_left hαi (hpow_le_one i))
            (hf.hasLipschitzGrad.2.2 _ _) (norm_nonneg _) hαi
      _ = L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hstep3, hg_split3]
  calc ‖lam ^ r • (x m - x (m - 1)) - _‖
      ≤ ‖lam ^ r • (x m - x (m - 1))‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ lam * ‖x m - x (m - 1)‖ +
          (‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • gradient f (x m)‖ +
            ‖∑ i ∈ Finset.Ico m n, (lam ^ (n - 1 - i) * α i) • e i‖ +
            ‖∑ i ∈ Finset.Ico m n,
              (lam ^ (n - 1 - i) * α i) • (gradient f (sgdmTilde nu x i) - gradient f (x m))‖) := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0 _)]
          exact add_le_add (mul_le_mul_of_nonneg_right hpow_le_lam (norm_nonneg _))
            ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
    _ ≤ lam * ‖x m - x (m - 1)‖ + (T * ‖gradient f (x m)‖ + 2 * s +
          L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖) :=
        add_le_add le_rfl (add_le_add (add_le_add hstep3_g0 hstep3_e) hstep3_lip)
    _ = _ := by ring

private lemma iterate_bound_diff_zero {L fLow nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hx : IsSGDMSeq f 0 nu α x e) (hT0 : 0 < T)
    (hT : T ≤ 1 / (20 * L * (1 + 2 * nu))) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_0 : L * nu * α (windowIndex α T k) ≤ 1 / 100)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    ‖auxZ 0 x n - meritFirst 0 x n‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖auxZ 0 x m - meritFirst 0 x m‖ ^ 2 +
        8 * (T ^ 2 * ‖gradient f (auxZ 0 x m)‖ ^ 2 + 4 * s ^ 2) := by
  intro m n
  have hL : 0 < L := hf.pos
  have hm1 : 1 ≤ m := hk.trans (le_windowIndex α T k)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  obtain ⟨hd_le_W, hV_le⟩ :=
    iterate_bound_W_le hf ⟨le_rfl, zero_lt_one⟩ hα_pos hx hT0 hk hwin hs
  let W : ℝ := T * ‖gradient f (x m)‖ + s +
    L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖
  have hW_eq0 : (1 - (0 : ℝ))⁻¹ * (0 * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖) = W := by dsimp [W]; simp
  rw [hW_eq0] at hd_le_W hV_le
  have hW_nn : 0 ≤ W := (windowDiam_nonneg α T 0 x k).trans hd_le_W
  have htail_m := sum_alpha_sgdmTilde_sub_le (fun i hi ↦ (hα_pos i hi).le)
    hα_anti hnu x hm1 hmn.le
  have hLT0 : (1 + 2 * nu) * L * T ≤ 1 / 20 := by
    calc (1 + 2 * nu) * L * T
        ≤ (1 + 2 * nu) * L * (1 / (20 * L * (1 + 2 * nu))) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 1 / 20 := by field_simp [hL.ne', (show (0 : ℝ) < 1 + 2 * nu by linarith).ne']
  have hW_0 : W ≤ (20 / 19 : ℝ) * ((1 / 100 : ℝ) * ‖x m - x (m - 1)‖ +
      (T * ‖gradient f (x m)‖ + s)) := by
    have hmul_nu := mul_le_mul_of_nonneg_right hstep_0 (norm_nonneg (x m - x (m - 1)))
    have hmul_V : L * (1 + 2 * nu) * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ≤
        ((1 + 2 * nu) * L * T) * W := by
      have hm0 := mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ (1 + 2 * nu) * L)
      dsimp only [m, n, W] at *; linarith only [hm0]
    have hmul_W : ((1 + 2 * nu) * L * T) * W ≤ (1 / 20 : ℝ) * W :=
      mul_le_mul_of_nonneg_right hLT0 hW_nn
    have hmul_tail := mul_le_mul_of_nonneg_left htail_m hL.le
    dsimp only [W] at hmul_nu hmul_V hmul_W ⊢
    linarith only [hmul_nu, hmul_V, hmul_W, hmul_tail]
  have hstep3 := iterate_bound_step3_W hf ⟨le_rfl, zero_lt_one⟩ hα_pos hx hk hwin hs
  have hstep_xn : ‖x n - x (n - 1)‖ ≤ (1 / 10 : ℝ) * ‖x m - x (m - 1)‖ +
      (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s) := by
    have h1 : ‖x n - x (n - 1)‖ ≤ W + s := by dsimp [m, n, W] at *; linarith only [hstep3]
    have h2 : (20 / 19 : ℝ) * (1 / 100 : ℝ) * ‖x m - x (m - 1)‖ ≤
        (1 / 10 : ℝ) * ‖x m - x (m - 1)‖ :=
      mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    have hs_le : s ≤ (20 / 19 : ℝ) * s := by nlinarith only [hs_nn]
    linarith only [h1, h2, hs_le, hW_0]
  have h2a : ((1 / 10 : ℝ) * ‖x m - x (m - 1)‖ +
      (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s)) ^ 2 ≤
      2 * ((1 / 10 : ℝ) * ‖x m - x (m - 1)‖) ^ 2 +
        2 * ((20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 / 10 : ℝ) * ‖x m - x (m - 1)‖ -
      (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s))]
  have h2b : (T * ‖gradient f (x m)‖ + 2 * s) ^ 2 ≤
      2 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + 4 * s ^ 2) := by
    nlinarith only [sq_nonneg (T * ‖gradient f (x m)‖ - 2 * s)]
  have h400 : (2 * (20 / 19 : ℝ) ^ 2) * 2 ≤ 8 := by norm_num
  simp_rw [auxZ_zero, meritFirst_zero]
  calc ‖x n - x (n - 1)‖ ^ 2
      ≤ ((1 / 10 : ℝ) * ‖x m - x (m - 1)‖ +
          (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep_xn 2
    _ ≤ 2 * ((1 / 10 : ℝ) * ‖x m - x (m - 1)‖) ^ 2 +
          2 * ((20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + 2 * s)) ^ 2 := h2a
    _ = (1 / 50 : ℝ) * ‖x m - x (m - 1)‖ ^ 2 +
          2 * (20 / 19 : ℝ) ^ 2 * (T * ‖gradient f (x m)‖ + 2 * s) ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) * ‖x m - x (m - 1)‖ ^ 2 +
          ((2 * (20 / 19 : ℝ) ^ 2) * 2) * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + 4 * s ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) ?_
        linarith only [mul_le_mul_of_nonneg_left h2b (by positivity : 0 ≤ 2 * (20 / 19 : ℝ) ^ 2)]
    _ ≤ (1 / 2 : ℝ) * ‖x m - x (m - 1)‖ ^ 2 +
          8 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + 4 * s ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h400 (by positivity))

private lemma iterate_bound_diff_pos {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam_pos : 0 < lam) (hlam1 : lam < 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hx : IsSGDMSeq f lam nu α x e) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_cond : L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    let m := windowIndex α T k
    let n := windowIndex α T (k + 1)
    ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 ≤
      ((1 + lam) / 2) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
        (8 / (1 - lam) ^ 3) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) := by
  intro m n
  have hlam0 : 0 ≤ lam := hlam_pos.le
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  obtain ⟨hW_exact, _⟩ := iterate_bound_v_and_W hf ⟨hlam0, hlam1⟩ hnu hα_pos hα_anti hx hT0 hT hk
    hwin ⟨fun _ ↦ hstep_cond, fun h ↦ absurd h hlam_pos.ne'⟩ hs
  have hstep3_W := iterate_bound_step3_W hf ⟨hlam0, hlam1⟩ hα_pos hx hk hwin hs
  have hxm_eq : meritFirst lam x m = x m := meritFirst_of_ne hlam_pos.ne' x m
  have hxn_eq : meritFirst lam x n = x n := meritFirst_of_ne hlam_pos.ne' x n
  have hnorm_m : (1 - lam) * ‖auxZ lam x m - meritFirst lam x m‖ = lam * ‖x m - x (m - 1)‖ := by
    rw [hxm_eq]
    have h1 := congrArg norm (one_sub_smul_auxZ_sub_self hlam1.ne x m)
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg h1lam.le, Real.norm_of_nonneg hlam0] at h1
  have hnorm_n : (1 - lam) * ‖auxZ lam x n - meritFirst lam x n‖ = lam * ‖x n - x (n - 1)‖ := by
    rw [hxn_eq]
    have h1 := congrArg norm (one_sub_smul_auxZ_sub_self hlam1.ne x n)
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg h1lam.le, Real.norm_of_nonneg hlam0] at h1
  let τ := 20 * (1 + 2 * nu) / (1 - lam)
  let ι := iterateBoundIota lam nu
  let v := (1 + ι + τ⁻¹) * ‖auxZ lam x m - meritFirst lam x m‖ +
    (T * ‖gradient f (auxZ lam x m)‖ + s) / (1 - lam)
  let tildeTau : ℝ := 20 / (1 - lam)
  have ht_sub : tildeTau - 1 = (19 + lam) / (1 - lam) := by
    dsimp [tildeTau]; field_simp [h1lam.ne']; ring
  have ht_ratio : tildeTau / (tildeTau - 1) = 20 / (19 + lam) := by
    dsimp [tildeTau]; rw [ht_sub]; field_simp [h1lam.ne', (by linarith only [hlam0] : 19 + lam ≠ 0)]
  have ht_succ : (tildeTau + 1) / (tildeTau - 1) =
      (20 / (19 + lam)) * (1 + (1 - lam) / 20) := by
    dsimp [tildeTau]; rw [ht_sub]; field_simp [h1lam.ne', (by linarith only [hlam0] : 19 + lam ≠ 0)]
  have hιτ : ι + τ⁻¹ ≤ (1 - lam) / 20 := by
    have hι_bounds := iterateBoundIota_le hlam1 hnu
    have hτ_eq : (1 + 2 * nu) * τ⁻¹ = (1 - lam) / 20 := by
      dsimp [τ]; field_simp [h1lam.ne', (show (0 : ℝ) < 1 + 2 * nu by linarith only [hnu]).ne']
    have hτ_div : 2 * nu * τ⁻¹ = nu * (1 - lam) / (10 * (1 + 2 * nu)) := by
      dsimp [τ]
      field_simp [h1lam.ne', (show (0 : ℝ) < 1 + 2 * nu by linarith only [hnu]).ne']
      ring
    linarith only [hι_bounds.2, hτ_eq, hτ_div]
  have hv_eq : (1 - lam) * v =
      (1 + ι + τ⁻¹) * (lam * ‖x m - x (m - 1)‖) + T * ‖gradient f (auxZ lam x m)‖ + s := by
    rw [← hnorm_m]; dsimp [v]; field_simp [h1lam.ne']; ring
  have hs_le : s ≤ (20 / (19 + lam)) * s :=
    le_mul_of_one_le_left hs_nn
      ((le_div_iff₀ (by linarith only [hlam0])).mpr (by linarith only [hlam1]))
  have hstep_xn : ‖x n - x (n - 1)‖ ≤
      ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ +
        (tildeTau / (tildeTau - 1)) * (T * ‖gradient f (auxZ lam x m)‖ + 2 * s) := by
    have h1 : (20 / (19 + lam)) * (1 + ι + τ⁻¹) ≤ (tildeTau + 1) / (tildeTau - 1) := by
      rw [ht_succ]; exact mul_le_mul_of_nonneg_left (by linarith only [hιτ]) (by positivity)
    have hmul1 : (20 / (19 + lam)) * ((1 + ι + τ⁻¹) * (lam * ‖x m - x (m - 1)‖)) ≤
        ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ := by
      calc (20 / (19 + lam)) * ((1 + ι + τ⁻¹) * (lam * ‖x m - x (m - 1)‖))
          = ((20 / (19 + lam)) * (1 + ι + τ⁻¹)) * (lam * ‖x m - x (m - 1)‖) := by ring
        _ ≤ ((tildeTau + 1) / (tildeTau - 1)) * (lam * ‖x m - x (m - 1)‖) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hlam0 (norm_nonneg _))
        _ = ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ := by ring
    have hW_mul : (1 - lam) * ((1 - lam)⁻¹ * (lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ +
        s + L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖)) =
        lam * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
          L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde nu x i - x m‖ := by
      field_simp [h1lam.ne']
    have hstep3_v : ‖x n - x (n - 1)‖ ≤ (20 / (19 + lam)) * ((1 - lam) * v) + s := by
      have hmul := mul_le_mul_of_nonneg_left hW_exact h1lam.le
      rw [hW_mul] at hmul
      dsimp only [m, n] at hstep3_W hmul ⊢
      linarith only [hstep3_W, hmul]
    rw [ht_ratio]
    calc ‖x n - x (n - 1)‖ ≤ (20 / (19 + lam)) * ((1 - lam) * v) + s := hstep3_v
      _ = (20 / (19 + lam)) * ((1 + ι + τ⁻¹) * (lam * ‖x m - x (m - 1)‖)) +
            (20 / (19 + lam)) * (T * ‖gradient f (auxZ lam x m)‖ + s) + s := by rw [hv_eq]; ring
      _ ≤ ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ +
            (20 / (19 + lam)) * (T * ‖gradient f (auxZ lam x m)‖ + s) +
            (20 / (19 + lam)) * s := add_le_add (add_le_add hmul1 le_rfl) hs_le
      _ = ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ +
            (20 / (19 + lam)) * (T * ‖gradient f (auxZ lam x m)‖ + 2 * s) := by ring
  let eps : ℝ := 2 * (2 * lam + 1) / (1 - lam)
  have h3t := three_term_sq_le
    (a := ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖)
    (b := (tildeTau / (tildeTau - 1)) * (T * ‖gradient f (auxZ lam x m)‖))
    (c := (tildeTau / (tildeTau - 1)) * (2 * s)) (eps := eps) (by positivity)
  have h1eps : 1 + 2 / eps = (2 + lam) / (2 * lam + 1) := by
    dsimp [eps]; field_simp [h1lam.ne', (by linarith only [hlam0] : 2 * lam + 1 ≠ 0)]; ring
  have h2eps : 2 + eps = 2 * (2 + lam) / (1 - lam) := by
    dsimp [eps]; field_simp [h1lam.ne']; ring
  have hcoeff := iterate_bound_step3_coeff hlam0 hlam1
  have hstep_xn' : ‖x n - x (n - 1)‖ ≤
      ((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ +
        (tildeTau / (tildeTau - 1)) * (T * ‖gradient f (auxZ lam x m)‖) +
        (tildeTau / (tildeTau - 1)) * (2 * s) :=
    hstep_xn.trans_eq (by ring)
  have hx_sq : ‖x n - x (n - 1)‖ ^ 2 ≤
      ((1 + lam) / 2) * ‖x m - x (m - 1)‖ ^ 2 +
        (8 / (1 - lam)) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) := by
    have hsq_step : ‖x n - x (n - 1)‖ ^ 2 ≤
        (((tildeTau + 1) / (tildeTau - 1)) ^ 2 * ((2 + lam) / (2 * lam + 1)) * lam ^ 2) *
          ‖x m - x (m - 1)‖ ^ 2 +
          ((2 * (2 + lam) / (1 - lam)) * (tildeTau / (tildeTau - 1)) ^ 2) *
            (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2) := by
      calc ‖x n - x (n - 1)‖ ^ 2
          ≤ (((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖ +
              (tildeTau / (tildeTau - 1)) * (T * ‖gradient f (auxZ lam x m)‖) +
              (tildeTau / (tildeTau - 1)) * (2 * s)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hstep_xn' 2
        _ ≤ (1 + 2 / eps) * (((tildeTau + 1) / (tildeTau - 1)) * lam * ‖x m - x (m - 1)‖) ^ 2 +
              (2 + eps) * (((tildeTau / (tildeTau - 1)) * (T * ‖gradient f (auxZ lam x m)‖)) ^ 2 +
                ((tildeTau / (tildeTau - 1)) * (2 * s)) ^ 2) := h3t
        _ = _ := by rw [h1eps, h2eps]; ring
    exact hsq_step.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff.1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcoeff.2 (by positivity)))
  have hzn_sq : ‖auxZ lam x n - meritFirst lam x n‖ ^ 2 =
      (lam / (1 - lam)) ^ 2 * ‖x n - x (n - 1)‖ ^ 2 := by
    have h1 : ‖auxZ lam x n - meritFirst lam x n‖ = (lam / (1 - lam)) * ‖x n - x (n - 1)‖ := by
      calc ‖auxZ lam x n - meritFirst lam x n‖
          = ((1 - lam) * ‖auxZ lam x n - meritFirst lam x n‖) / (1 - lam) := by
            field_simp [h1lam.ne']
        _ = (lam * ‖x n - x (n - 1)‖) / (1 - lam) := by rw [hnorm_n]
        _ = (lam / (1 - lam)) * ‖x n - x (n - 1)‖ := by ring
    rw [h1, mul_pow]
  have hzm_sq : ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 =
      (lam / (1 - lam)) ^ 2 * ‖x m - x (m - 1)‖ ^ 2 := by
    have h1 : ‖auxZ lam x m - meritFirst lam x m‖ = (lam / (1 - lam)) * ‖x m - x (m - 1)‖ := by
      calc ‖auxZ lam x m - meritFirst lam x m‖
          = ((1 - lam) * ‖auxZ lam x m - meritFirst lam x m‖) / (1 - lam) := by
            field_simp [h1lam.ne']
        _ = (lam * ‖x m - x (m - 1)‖) / (1 - lam) := by rw [hnorm_m]
        _ = (lam / (1 - lam)) * ‖x m - x (m - 1)‖ := by ring
    rw [h1, mul_pow]
  have hmul_scale := mul_le_mul_of_nonneg_left hx_sq (sq_nonneg (lam / (1 - lam)))
  have hlam_sq_le : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
  calc ‖auxZ lam x n - meritFirst lam x n‖ ^ 2
      = (lam / (1 - lam)) ^ 2 * ‖x n - x (n - 1)‖ ^ 2 := hzn_sq
    _ ≤ (lam / (1 - lam)) ^ 2 * (((1 + lam) / 2) * ‖x m - x (m - 1)‖ ^ 2 +
          (8 / (1 - lam)) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2)) := hmul_scale
    _ = ((1 + lam) / 2) * ((lam / (1 - lam)) ^ 2 * ‖x m - x (m - 1)‖ ^ 2) +
          lam ^ 2 * ((8 / (1 - lam) ^ 3) *
            (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2)) := by
          field_simp [h1lam.ne']
    _ ≤ ((1 + lam) / 2) * ‖auxZ lam x m - meritFirst lam x m‖ ^ 2 +
          1 * ((8 / (1 - lam) ^ 3) * (T ^ 2 * ‖gradient f (auxZ lam x m)‖ ^ 2 + 4 * s ^ 2)) := by
        rw [← hzm_sq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam_sq_le (by positivity))
    _ = _ := by ring

/-- Unified pathwise time-window iterate bounds (`lem:iterate-bound`), valid for all
`lam ∈ Set.Ico 0 1` and `0 ≤ nu` using the repaired anchor `meritFirst lam x`. -/
theorem iterate_bound_unified {L fLow lam nu T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hx : IsSGDMSeq f lam nu α x e)
    (hT0 : 0 < T) (hT : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) {k : ℕ} (hk : 1 ≤ k)
    (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    (hstep_cond : (0 < lam → L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu) ∧
      (lam = 0 → L * nu * α (windowIndex α T k) ≤ 1 / 100))
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    windowDiam α T lam x k ^ 2 ≤
        (3 / 2 : ℝ) * ‖auxZ lam x (windowIndex α T k) - meritFirst lam x (windowIndex α T k)‖ ^ 2 +
          (15 / (1 - lam) ^ 2) *
            (T ^ 2 * ‖gradient f (auxZ lam x (windowIndex α T k))‖ ^ 2 + s ^ 2) ∧
      ‖auxZ lam x (windowIndex α T (k + 1)) - meritFirst lam x (windowIndex α T (k + 1))‖ ^ 2 ≤
        ((1 + lam) / 2) *
            ‖auxZ lam x (windowIndex α T k) - meritFirst lam x (windowIndex α T k)‖ ^ 2 +
          (8 / (1 - lam) ^ 3) *
            (T ^ 2 * ‖gradient f (auxZ lam x (windowIndex α T k))‖ ^ 2 + 4 * s ^ 2) := by
  refine ⟨(iterate_bound_v_and_W hf hlam hnu hα_pos hα_anti hx hT0 hT hk hwin hstep_cond hs).2, ?_⟩
  by_cases hlam_z : lam = 0
  · subst hlam_z
    simpa only [sub_zero, add_zero, one_pow, div_one] using
      iterate_bound_diff_zero hf hnu hα_pos hα_anti hx hT0 (by simpa using hT) hk hwin
        (hstep_cond.2 rfl) hs
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam_z)
    exact iterate_bound_diff_pos hf hlam_pos hlam.2 hnu hα_pos hα_anti hx hT0 hT hk hwin
      (hstep_cond.1 hlam_pos) hs

/-- Unified asymptotic iterate bounds (`lem:iterate-bound`) valid for all `lam ∈ [0, 1)` and
`0 ≤ nu` via `meritFirst lam x`, holding for all `ω` and `k ≥ K_T` (and hence a.s.). -/
theorem ae_iterate_bound_unified {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (_he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) :
    ∃ K_T ≥ 1, ∀ (ω : Ω) (k : ℕ), K_T ≤ k →
      windowDiam α T lam (fun j ↦ x j ω) k ^ 2 ≤
          (3 / 2 : ℝ) *
              ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
                meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2 +
            (15 / (1 - lam) ^ 2) *
              (T ^ 2 * ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 +
                aggError α T e k ω ^ 2) ∧
        ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1)) -
            meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1))‖ ^ 2 ≤
          ((1 + lam) / 2) *
              ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
                meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2 +
            (8 / (1 - lam) ^ 3) *
              (T ^ 2 * ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 +
                4 * aggError α T e k ω ^ 2) := by
  obtain ⟨K_win, hK_win1, hK_win⟩ := timeScale_windowIndex_mem_Icc
    (fun k hk ↦ hαβ.pos hk) hαβ.tendsto_zero hαβ.not_summable hT0 (δ := 0) (by norm_num)
  have hα_lim := hαβ.tendsto_zero
  have hL : 0 < L := hf.pos
  have hstep_ev : ∃ K_s ≥ 1, ∀ k ≥ K_s,
      (0 < lam → L * nu * α (windowIndex α T k) ≤ lam * iterateBoundIota lam nu) ∧
      (lam = 0 → L * nu * α (windowIndex α T k) ≤ 1 / 100) := by
    by_cases hnu0 : nu = 0
    · refine ⟨1, le_rfl, fun k _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
      · rw [hnu0, mul_zero, zero_mul]
        exact mul_nonneg hlam.1 (iterateBoundIota_nonneg hlam.2.le (le_refl (0 : ℝ)))
      · rw [hnu0, mul_zero, zero_mul]; norm_num
    · have hnu_pos : 0 < nu := lt_of_le_of_ne hnu (Ne.symm hnu0)
      by_cases hlam0 : lam = 0
      · have hlim : Tendsto (fun j ↦ L * nu * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun h ↦ absurd hlam0 h.ne', fun _ ↦ ?_⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
        have hι_pos : 0 < iterateBoundIota lam nu := by
          rw [iterateBoundIota_def]
          have h1 : 0 < nu * (1 - lam) / (1 + 2 * nu) :=
            div_pos (mul_pos hnu_pos (sub_pos.mpr hlam.2)) (by linarith)
          exact mul_pos (by norm_num) (lt_min (by norm_num) h1)
        have hlim : Tendsto (fun j ↦ L * nu * α j) atTop (𝓝 0) := by
          simpa using hα_lim.const_mul (L * nu)
        obtain ⟨K, hK⟩ := eventually_atTop.mp
          (hlim.eventually (gt_mem_nhds (mul_pos hlam_pos hι_pos)))
        refine ⟨max K 1, le_max_right _ _, fun k hk ↦ ⟨fun _ ↦ ?_, fun h ↦ absurd h hlam0⟩⟩
        exact (hK (windowIndex α T k)
          ((le_max_left K 1).trans (hk.trans (le_windowIndex α T k)))).le
  obtain ⟨K_s, hK_s1, hK_s⟩ := hstep_ev
  refine ⟨max K_win K_s, le_trans hK_win1 (le_max_left _ _), fun ω k hk ↦ ?_⟩
  have hk_win : K_win ≤ k := (le_max_left K_win K_s).trans hk
  have hk_s : K_s ≤ k := (le_max_right K_win K_s).trans hk
  have hk1 : 1 ≤ k := hK_win1.trans hk_win
  exact iterate_bound_unified hf hlam hnu (fun j hj ↦ hαβ.pos hj) hαβ.antitoneOn
    (hx.isSGDMSeq ω) hT0 hT hk1 (hK_win k hk_win).2 (hK_s k hk_s)
    fun ℓ hℓ ↦ norm_sum_le_aggError α T e hℓ ω

private lemma iterate_bound_zero_zero {L fLow T : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hf : IsSmoothLowerBounded L fLow f) (hα_pos : ∀ k ≥ 1, 0 < α k)
    (hx : IsSGDMSeq f 0 0 α x e) (hT0 : 0 < T) (hT : T ≤ 1 / (20 * L))
    {k : ℕ} (hk : 1 ≤ k) (hwin : timeScale α (windowIndex α T k) (windowIndex α T (k + 1)) ≤ T)
    {s : ℝ} (hs : ∀ ℓ ∈ windowSet α T k, ‖∑ i ∈ Finset.Ico (windowIndex α T k) ℓ, α i • e i‖ ≤ s) :
    windowDiam α T 0 x k ^ 2 ≤
        (3 / 2 : ℝ) * ‖auxZ 0 x (windowIndex α T k) - x (windowIndex α T k)‖ ^ 2 +
          (15 / (1 - (0 : ℝ)) ^ 2) *
            (T ^ 2 * ‖gradient f (auxZ 0 x (windowIndex α T k))‖ ^ 2 + s ^ 2) ∧
      ‖auxZ 0 x (windowIndex α T (k + 1)) - x (windowIndex α T (k + 1))‖ ^ 2 ≤
        ((1 + (0 : ℝ)) / 2) * ‖auxZ 0 x (windowIndex α T k) - x (windowIndex α T k)‖ ^ 2 +
          (8 / (1 - (0 : ℝ)) ^ 3) *
            (T ^ 2 * ‖gradient f (auxZ 0 x (windowIndex α T k))‖ ^ 2 + 4 * s ^ 2) := by
  have hL : 0 < L := hf.pos
  let m := windowIndex α T k
  let n := windowIndex α T (k + 1)
  have hmn : m < n := windowIndex_strictMono α T (Nat.lt_succ_self k)
  have hs_nn : 0 ≤ s :=
    (norm_nonneg _).trans (hs n ((mem_windowSet_iff α T k n).mpr ⟨hmn, le_rfl⟩))
  obtain ⟨hd_le_W, hV_le⟩ :=
    iterate_bound_W_le hf ⟨le_rfl, zero_lt_one⟩ hα_pos hx hT0 hk hwin hs
  let W : ℝ := T * ‖gradient f (x m)‖ + s +
    L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde 0 x i - x m‖
  have hW_eq : (1 - (0 : ℝ))⁻¹ * (0 * ‖x m - x (m - 1)‖ + T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde 0 x i - x m‖) = W := by dsimp [W]; simp
  rw [hW_eq] at hd_le_W hV_le
  have hW_nn : 0 ≤ W := (windowDiam_nonneg α T 0 x k).trans hd_le_W
  have htilde_eq : ∑ i ∈ Finset.Ico m n, α i * ‖sgdmTilde 0 x i - x m‖ =
      ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ := by simp [sgdmTilde_zero]
  have hLT : L * T ≤ 1 / 20 := by
    calc L * T ≤ L * (1 / (20 * L)) := mul_le_mul_of_nonneg_left hT hL.le
      _ = 1 / 20 := by field_simp [hL.ne']
  have hW_le : W ≤ (20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + s) := by
    have hmul : L * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ ≤ (L * T) * W := by
      linarith [mul_le_mul_of_nonneg_left hV_le hL.le]
    have hmul2 : (L * T) * W ≤ (1 / 20 : ℝ) * W := mul_le_mul_of_nonneg_right hLT hW_nn
    linarith [show W = T * ‖gradient f (x m)‖ + s +
      L * ∑ i ∈ Finset.Ico m n, α i * ‖x i - x m‖ by dsimp [W]; rw [htilde_eq]]
  have hd_sq : windowDiam α T 0 x k ^ 2 ≤ 15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by
    have h2 : (T * ‖gradient f (x m)‖ + s) ^ 2 ≤
        2 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by
      nlinarith [sq_nonneg (T * ‖gradient f (x m)‖ - s)]
    have hc : (400 / 361 : ℝ) * 2 ≤ 15 := by norm_num
    calc windowDiam α T 0 x k ^ 2
        ≤ W ^ 2 := pow_le_pow_left₀ (windowDiam_nonneg α T 0 x k) hd_le_W 2
      _ ≤ ((20 / 19 : ℝ) * (T * ‖gradient f (x m)‖ + s)) ^ 2 :=
          pow_le_pow_left₀ hW_nn hW_le 2
      _ = (400 / 361 : ℝ) * (T * ‖gradient f (x m)‖ + s) ^ 2 := by ring
      _ ≤ (400 / 361 : ℝ) * (2 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((400 / 361 : ℝ) * 2) * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) := by ring
      _ ≤ 15 * (T ^ 2 * ‖gradient f (x m)‖ ^ 2 + s ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨?_, ?_⟩
  · simpa only [auxZ_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, sub_zero, one_pow, div_one] using hd_sq
  · simp only [auxZ_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, sub_zero, one_pow, div_one]
    have hT_nn := hT0.le
    positivity

/-- Exact **Iterate bounds (`lem:iterate-bound`)**: under `0 < λ < 1, ν ≥ 0` or `λ = 0, ν = 0`,
both literal inequalities hold almost surely (in fact, for every `ω`) for all `k ≥ K_T`. -/
theorem ae_iterate_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu T σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hparam : (0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0))
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) (hT0 : 0 < T)
    (hT : T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))) :
    ∃ K_T ≥ 1, ∀ᵐ ω ∂P, ∀ k ≥ K_T,
      windowDiam α T lam (fun j ↦ x j ω) k ^ 2 ≤
          (3 / 2 : ℝ) *
              ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - x (windowIndex α T k) ω‖ ^ 2 +
            (15 / (1 - lam) ^ 2) *
              (T ^ 2 * ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 +
                aggError α T e k ω ^ 2) ∧
        ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1)) -
            x (windowIndex α T (k + 1)) ω‖ ^ 2 ≤
          ((1 + lam) / 2) *
              ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - x (windowIndex α T k) ω‖ ^ 2 +
            (8 / (1 - lam) ^ 3) *
              (T ^ 2 * ‖gradient f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 +
                4 * aggError α T e k ω ^ 2) := by
  rcases hparam with ⟨hlam_pos, hlam_lt, hnu⟩ | ⟨rfl, rfl⟩
  · obtain ⟨K_T, hK1, hK⟩ :=
      ae_iterate_bound_unified hf ⟨hlam_pos.le, hlam_lt⟩ hnu hαβ hx he hT0 hT
    refine ⟨K_T, hK1, Eventually.of_forall fun ω k hk ↦ ?_⟩
    simpa only [meritFirst_of_ne hlam_pos.ne'] using hK ω k hk
  · obtain ⟨K_w, hKw1, hKw⟩ := timeScale_windowIndex_mem_Icc
      (fun j hj ↦ hαβ.pos hj) hαβ.tendsto_zero hαβ.not_summable hT0 (δ := 0) (by norm_num)
    refine ⟨K_w, hKw1, Eventually.of_forall fun ω k hk ↦ ?_⟩
    have hT' : T ≤ 1 / (20 * L) := by simpa using hT
    exact iterate_bound_zero_zero hf (fun j hj ↦ hαβ.pos hj) (hx.isSGDMSeq ω)
      hT0 hT' (hKw1.trans hk) (hKw k hk).2 (fun ℓ hℓ ↦ norm_sum_le_aggError α T e hℓ ω)

end IterateBounds

end Papers.arxiv_2405_16954
