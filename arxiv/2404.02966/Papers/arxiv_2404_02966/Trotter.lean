module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_02966.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Product Formulas and Commutator-Dependent Trotter Error Bounds

This module formalizes the product formulas and first- and second-order commutator-dependent
Trotter error bounds recalled in Appendix A of `arXiv:2404.02966` (main.tex:L576–593).

## Main definitions

* `Papers.arxiv_2404_02966.trotterFirst`, `trotterSecond`, `suzukiWeight`, `suzukiProduct`:
  first-order, second-order, and recursive Suzuki–Trotter product formulas.

## Main results

* `norm_timeEvol_sub_trotterFirst`: first-order Trotter error bound (Appendix A main.tex:L586).
* `norm_timeEvol_sub_trotterSecond`: second-order Trotter error bound (Appendix A main.tex:L587).
* `norm_timeEvol_perturbed_sub_trotterFirst`, `norm_timeEvol_perturbed_sub_trotterSecond`:
  specializations to `H = A + α B` (Appendix A main.tex:L592–593).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

/-- First-order Trotter product formula `V_1(t) = e^{-i H_{L-1} t} ⋯ e^{-i H_0 t}`
(Appendix A, main.tex:L576). -/
def trotterFirst {n L : ℕ} (H : Fin L → QubitOp n) (t : ℝ) : QubitOp n :=
  ((List.finRange L).reverse.map (fun k => timeEvol (H k) t)).prod

/-- Second-order symmetric Trotter product formula
`V_2(t) = (∏_{k=0}^{L-1} e^{-i H_k t / 2}) (∏_{k=L-1}^{0} e^{-i H_k t / 2})`
(Appendix A, main.tex:L577). -/
def trotterSecond {n L : ℕ} (H : Fin L → QubitOp n) (t : ℝ) : QubitOp n :=
  ((List.finRange L).map (fun k => timeEvol (H k) (t / 2))).prod *
    ((List.finRange L).reverse.map (fun k => timeEvol (H k) (t / 2))).prod

/-- Suzuki weight `m_p = 1 / (4 - 4^{1 / (2p - 1)})` (Appendix A, main.tex:L580). -/
def suzukiWeight (p : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (p : ℝ) - 1)))

/-- Recursive Suzuki–Trotter product formula `V_{2k}(t)` (Appendix A, main.tex:L578).
Here `suzukiProduct H 0 t = trotterSecond H t` is the 2nd-order formula and
`suzukiProduct H (k + 1) t` is the `(2k + 4)`-th order Suzuki formula. -/
def suzukiProduct {n L : ℕ} (H : Fin L → QubitOp n) : ℕ → ℝ → QubitOp n
  | 0, t => trotterSecond H t
  | k + 1, t =>
    let m := suzukiWeight (k + 2)
    (suzukiProduct H k (m * t)) ^ 2 *
      suzukiProduct H k ((1 - 4 * m) * t) *
      (suzukiProduct H k (m * t)) ^ 2

private lemma trotterFirst_zero {n : ℕ} (H : Fin 0 → QubitOp n) (t : ℝ) :
    trotterFirst H t = 1 := by
  simp [trotterFirst]

private lemma trotterFirst_succ {n L : ℕ} (H : Fin (L + 1) → QubitOp n) (t : ℝ) :
    trotterFirst H t = trotterFirst (fun k => H k.succ) t * timeEvol (H 0) t := by
  unfold trotterFirst
  rw [List.finRange_succ, List.reverse_cons, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, List.map_reverse, List.map_map, ← List.map_reverse]
  rfl

private lemma trotterSecond_zero {n : ℕ} (H : Fin 0 → QubitOp n) (t : ℝ) :
    trotterSecond H t = 1 := by
  simp [trotterSecond]

private lemma trotterSecond_succ {n L : ℕ} (H : Fin (L + 1) → QubitOp n) (t : ℝ) :
    trotterSecond H t =
      timeEvol (H 0) (t / 2) * trotterSecond (fun k => H k.succ) t * timeEvol (H 0) (t / 2) := by
  unfold trotterSecond
  rw [List.finRange_succ, List.reverse_cons, List.map_cons, List.prod_cons,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    List.map_reverse, List.map_map, ← List.map_reverse]
  simp only [Function.comp_def, mul_assoc]

/-- First-order Trotter product formula is unitary when every `H k` is Hermitian. -/
lemma trotterFirst_mem_unitary {n L : ℕ} {H : Fin L → QubitOp n}
    (hH : ∀ k, (H k).IsHermitian) (t : ℝ) :
    trotterFirst H t ∈ unitary (QubitOp n) := by
  induction L with
  | zero => rw [trotterFirst_zero]; exact one_mem _
  | succ L ih =>
    rw [trotterFirst_succ]
    exact mul_mem (ih fun k => hH k.succ) (timeEvol_mem_unitary (hH 0) t)

/-- Second-order Trotter product formula is unitary when every `H k` is Hermitian. -/
lemma trotterSecond_mem_unitary {n L : ℕ} {H : Fin L → QubitOp n}
    (hH : ∀ k, (H k).IsHermitian) (t : ℝ) :
    trotterSecond H t ∈ unitary (QubitOp n) := by
  induction L with
  | zero => rw [trotterSecond_zero]; exact one_mem _
  | succ L ih =>
    rw [trotterSecond_succ]
    exact mul_mem (mul_mem (timeEvol_mem_unitary (hH 0) (t / 2)) (ih fun k => hH k.succ))
      (timeEvol_mem_unitary (hH 0) (t / 2))

/-- First-order Taylor integral identity for unitary conjugation:
`e^{-i B t} A e^{i B t} - A = -i ∫₀ᵗ e^{-i B s} [B, A] e^{i B s} ds`. -/
private lemma conj_timeEvol_sub_eq_integral {n : ℕ} (B A : QubitOp n) (t : ℝ) :
    timeEvol B t * A * timeEvol B (-t) - A =
      (-Complex.I) • ∫ s in (0 : ℝ)..t, timeEvol B s * ⁅B, A⁆ * timeEvol B (-s) := by
  have hderiv : ∀ s, HasDerivAt (fun u => timeEvol B u * A * timeEvol B (-u))
      ((-Complex.I) • (timeEvol B s * ⁅B, A⁆ * timeEvol B (-s))) s := by
    intro s
    have hL := hasDerivAt_timeEvol_right B s
    have hR := hasDerivAt_timeEvol_neg B s
    convert (hL.mul_const A).mul hR using 1
    simp only [Ring.lie_def, mul_sub, sub_mul, smul_sub, neg_smul, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    abel
  have hcont : Continuous (fun s => (-Complex.I) • (timeEvol B s * ⁅B, A⁆ * timeEvol B (-s))) :=
    (((continuous_timeEvol B).mul_const _).mul
      ((continuous_timeEvol B).comp continuous_neg)).const_smul (-Complex.I)
  have hftc : ∫ s in (0 : ℝ)..t, (-Complex.I) • (timeEvol B s * ⁅B, A⁆ * timeEvol B (-s)) =
      timeEvol B t * A * timeEvol B (-t) - timeEvol B 0 * A * timeEvol B (-0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul] at hftc
  simpa using hftc.symm

/-- Cauchy repeated integration formula for `QubitOp n`:
`∫₀ᵗ (∫₀ᵘ g(s) ds) du = ∫₀ᵗ (t - s) g(s) ds`. -/
private lemma integral_integral_eq_integral_sub_mul {n : ℕ} {g : ℝ → QubitOp n}
    (hcont_g : Continuous g) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (∫ s in (0 : ℝ)..u, g s) = ∫ s in (0 : ℝ)..t, (t - s) • g s := by
  let G : ℝ → QubitOp n := fun u => ∫ s in (0 : ℝ)..u, g s
  have hG : ∀ u, HasDerivAt G (g u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 u)
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  let ι : ℝ →L[ℝ] QubitOp n := (Algebra.linearMap ℝ (QubitOp n)).toContinuousLinearMap
  have hι_mul : ∀ (r : ℝ) (X : QubitOp n), ι r * X = r • X := fun r X => by
    change algebraMap ℝ (QubitOp n) r * X = r • X
    exact (Algebra.smul_def r X).symm
  have hlin : ∀ u, HasDerivAt (fun x : ℝ => ι (x - t)) (1 : QubitOp n) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => x - t) 1 u := (hasDerivAt_id u).sub_const t
    have h2 : HasDerivAt (fun x : ℝ => ι (x - t)) (ι 1) u := ι.hasFDerivAt.comp_hasDerivAt u h1
    have hι1 : ι 1 = 1 := map_one (algebraMap ℝ (QubitOp n))
    rw [hι1] at h2
    exact h2
  let Φ : ℝ → QubitOp n := fun u => ι (u - t) * G u
  have hΦ : ∀ u, HasDerivAt Φ (G u + (u - t) • g u) u := by
    intro u
    have hm : HasDerivAt (fun x => ι (x - t) * G x) (1 * G u + ι (u - t) * g u) u :=
      (hlin u).mul (hG u)
    rw [one_mul, hι_mul] at hm
    exact hm
  have hiG : IntervalIntegrable G MeasureTheory.volume 0 t := hGcont.intervalIntegrable 0 t
  have hiSub : IntervalIntegrable (fun u => (u - t) • g u) MeasureTheory.volume 0 t :=
    ((continuous_id.sub continuous_const).smul hcont_g).intervalIntegrable 0 t
  have hftc : ∫ u in (0 : ℝ)..t, (G u + (u - t) • g u) = Φ t - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hΦ u) (hiG.add hiSub)
  have hΦt : Φ t = 0 := by simp [Φ]
  have hΦ0 : Φ 0 = 0 := by simp [Φ, G]
  rw [hΦt, hΦ0, sub_zero, intervalIntegral.integral_add hiG hiSub] at hftc
  have hneg : ∫ u in (0 : ℝ)..t, (u - t) • g u = -∫ s in (0 : ℝ)..t, (t - s) • g s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← neg_smul, neg_sub]
  rw [hneg] at hftc
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hftc)

/-- Second-order Taylor integral identity for unitary conjugation:
`e^{-i B t} A e^{i B t} - A + i t [B, A] = -∫₀ᵗ (t - s) e^{-i B s} [B, [B, A]] e^{i B s} ds`. -/
private lemma conj_timeEvol_taylor2 {n : ℕ} (B A : QubitOp n) (t : ℝ) :
    timeEvol B t * A * timeEvol B (-t) - A + (Complex.I * (t : ℂ)) • ⁅B, A⁆ =
      -∫ s in (0 : ℝ)..t, (t - s) • (timeEvol B s * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-s)) := by
  let f : ℝ → QubitOp n := fun s => timeEvol B s * ⁅B, A⁆ * timeEvol B (-s)
  let g : ℝ → QubitOp n := fun s => timeEvol B s * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-s)
  have hf_eq : ∀ u, f u - ⁅B, A⁆ = (-Complex.I) • ∫ s in (0 : ℝ)..u, g s :=
    fun u => conj_timeEvol_sub_eq_integral B ⁅B, A⁆ u
  have hcont_g : Continuous g :=
    ((continuous_timeEvol B).mul_const _).mul ((continuous_timeEvol B).comp continuous_neg)
  have hcont_f : Continuous f :=
    ((continuous_timeEvol B).mul_const _).mul ((continuous_timeEvol B).comp continuous_neg)
  have hparts := integral_integral_eq_integral_sub_mul hcont_g t
  have h1 := conj_timeEvol_sub_eq_integral B A t
  have h2 : (∫ u in (0 : ℝ)..t, f u) - t • ⁅B, A⁆ =
      (-Complex.I) • ∫ u in (0 : ℝ)..t, (∫ s in (0 : ℝ)..u, g s) := by
    have h2' : ∫ u in (0 : ℝ)..t, (f u - ⁅B, A⁆) =
        (-Complex.I) • ∫ u in (0 : ℝ)..t, (∫ s in (0 : ℝ)..u, g s) := by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ => hf_eq u
    rw [intervalIntegral.integral_sub (hcont_f.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t), intervalIntegral.integral_const, sub_zero] at h2'
    exact h2'
  have h3 : timeEvol B t * A * timeEvol B (-t) - A + (Complex.I * (t : ℂ)) • ⁅B, A⁆ =
      (-Complex.I) • ((∫ u in (0 : ℝ)..t, f u) - t • ⁅B, A⁆) := by
    rw [h1, smul_sub, RCLike.real_smul_eq_coe_smul (K := ℂ) t, smul_smul]
    simp [f, mul_comm Complex.I (t : ℂ), sub_eq_add_neg]
  rw [h3, h2, hparts, smul_smul]
  simp only [neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_one_smul, g]

private lemma sum_filter_gt_zero {n L : ℕ} (H : Fin (L + 1) → QubitOp n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => (0 : Fin (L + 1)) < j), H j =
      ∑ k : Fin L, H k.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp

private lemma sum_filter_gt_succ {n L : ℕ} (H : Fin (L + 1) → QubitOp n) (i : Fin L) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => i.succ < j), H j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), H j.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

/-- Two-term first-order Trotter error bound:
`‖e^{-i(A + B)t} - e^{-i B t} e^{-i A t}‖ ≤ (t² / 2) ‖[B, A]‖`. -/
theorem norm_timeEvol_sub_trotterFirst_two {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (A + B) t - timeEvol B t * timeEvol A t‖ ≤ t ^ 2 / 2 * ‖⁅B, A⁆‖ := by
  let V : ℝ → QubitOp n := fun s => timeEvol B s * timeEvol A s
  let E : ℝ → QubitOp n := fun s => (timeEvol B s * A * timeEvol B (-s) - A) * V s
  have hE_cont : Continuous E :=
    ((((continuous_timeEvol B).mul_const A).mul
      ((continuous_timeEvol B).comp continuous_neg)).sub continuous_const).mul
      ((continuous_timeEvol B).mul (continuous_timeEvol A))
  have hV : ∀ s, HasDerivAt V ((-Complex.I • (A + B)) * V s + (-Complex.I) • E s) s := by
    intro s
    have hprod : HasDerivAt V
        ((-Complex.I • B) * timeEvol B s * timeEvol A s +
          timeEvol B s * ((-Complex.I • A) * timeEvol A s)) s :=
      (hasDerivAt_timeEvol B s).mul (hasDerivAt_timeEvol A s)
    have hcancel : timeEvol B (-s) * timeEvol B s = 1 := timeEvol_neg_mul B s
    have h1 : timeEvol B s * A * timeEvol B (-s) * (timeEvol B s * timeEvol A s) =
        timeEvol B s * A * timeEvol A s := by
      calc timeEvol B s * A * timeEvol B (-s) * (timeEvol B s * timeEvol A s)
          = timeEvol B s * A * (timeEvol B (-s) * timeEvol B s) * timeEvol A s := by
            simp [mul_assoc]
        _ = timeEvol B s * A * timeEvol A s := by rw [hcancel, mul_one]
    have hEq : (-Complex.I • (A + B)) * V s + (-Complex.I) • E s =
        (-Complex.I • B) * timeEvol B s * timeEvol A s +
        timeEvol B s * ((-Complex.I • A) * timeEvol A s) := by
      calc (-Complex.I • (A + B)) * V s + (-Complex.I) • E s
          = (-Complex.I) • ((A + B) * V s +
              (timeEvol B s * A * timeEvol B (-s) - A) * V s) := by
            rw [smul_mul_assoc, ← smul_add]
        _ = (-Complex.I) • (B * (timeEvol B s * timeEvol A s) +
              timeEvol B s * A * timeEvol A s) := by
            congr 1
            rw [add_mul, sub_mul, h1]
            abel
        _ = (-Complex.I • B) * timeEvol B s * timeEvol A s +
              timeEvol B s * ((-Complex.I • A) * timeEvol A s) := by
            simp only [smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hEq]
    exact hprod
  have hduh := duhamel_norm_bound (hA.add hB) hE_cont (timeEvol_zero _) (by simp [V])
    (hasDerivAt_timeEvol (A + B)) hV ht
  have hE_le : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖E s‖ ≤ s * ‖⁅B, A⁆‖ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hVs : V s ∈ unitary (QubitOp n) :=
      mul_mem (timeEvol_mem_unitary hB s) (timeEvol_mem_unitary hA s)
    rw [show E s = (timeEvol B s * A * timeEvol B (-s) - A) * V s from rfl,
      norm_mul_right_of_mem_unitary hVs, conj_timeEvol_sub_eq_integral, norm_smul,
      norm_neg, Complex.norm_I, one_mul]
    calc ‖∫ u in (0 : ℝ)..s, timeEvol B u * ⁅B, A⁆ * timeEvol B (-u)‖
        ≤ ∫ u in (0 : ℝ)..s, ‖timeEvol B u * ⁅B, A⁆ * timeEvol B (-u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs0
      _ = ∫ _u in (0 : ℝ)..s, ‖⁅B, A⁆‖ := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [← star_timeEvol hB u]
          exact norm_conj_of_mem_unitary (timeEvol_mem_unitary hB u) ⁅B, A⁆
      _ = s * ‖⁅B, A⁆‖ := by simp
  calc ‖timeEvol (A + B) t - V t‖
      ≤ ∫ s in (0 : ℝ)..t, ‖E s‖ := hduh
    _ ≤ ∫ s in (0 : ℝ)..t, s * ‖⁅B, A⁆‖ :=
        intervalIntegral.integral_mono_on ht (hE_cont.norm.intervalIntegrable _ _)
          ((continuous_id.mul continuous_const).intervalIntegrable _ _) hE_le
    _ = t ^ 2 / 2 * ‖⁅B, A⁆‖ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring

/-- First-order Trotter error bound for a general sum `H = ∑_{k=0}^{L-1} H_k`
(Appendix A, main.tex:L586):
`‖e^{-i H t} - V_1(t)‖ ≤ (t² / 2) ∑_k ‖[∑_{j > k} H_j, H_k]‖`. -/
theorem norm_timeEvol_sub_trotterFirst {n L : ℕ} {H : Fin L → QubitOp n}
    (hH : ∀ k, (H k).IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (∑ k : Fin L, H k) t - trotterFirst H t‖ ≤
      t ^ 2 / 2 * ∑ k : Fin L,
        ‖⁅∑ j ∈ Finset.univ.filter (fun j : Fin L => k < j), H j, H k⁆‖ := by
  induction L with
  | zero => simp [trotterFirst_zero]
  | succ L ih =>
    rw [Fin.sum_univ_succ, trotterFirst_succ]
    let S : QubitOp n := ∑ k : Fin L, H k.succ
    have hS : S.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => hH k.succ
    have hsplit : timeEvol (H 0 + S) t - trotterFirst (fun k => H k.succ) t * timeEvol (H 0) t =
        (timeEvol (H 0 + S) t - timeEvol S t * timeEvol (H 0) t) +
        (timeEvol S t - trotterFirst (fun k => H k.succ) t) * timeEvol (H 0) t := by
      noncomm_ring
    rw [hsplit]
    have h1 := norm_timeEvol_sub_trotterFirst_two (hH 0) hS ht
    have h2 := ih (fun k => hH k.succ)
    calc ‖(timeEvol (H 0 + S) t - timeEvol S t * timeEvol (H 0) t) +
            (timeEvol S t - trotterFirst (fun k => H k.succ) t) * timeEvol (H 0) t‖
        ≤ ‖timeEvol (H 0 + S) t - timeEvol S t * timeEvol (H 0) t‖ +
          ‖(timeEvol S t - trotterFirst (fun k => H k.succ) t) * timeEvol (H 0) t‖ :=
          norm_add_le _ _
      _ = ‖timeEvol (H 0 + S) t - timeEvol S t * timeEvol (H 0) t‖ +
          ‖timeEvol S t - trotterFirst (fun k => H k.succ) t‖ := by
          rw [norm_mul_right_of_mem_unitary (timeEvol_mem_unitary (hH 0) t)]
      _ ≤ t ^ 2 / 2 * ‖⁅S, H 0⁆‖ +
          t ^ 2 / 2 * ∑ k : Fin L,
            ‖⁅∑ j ∈ Finset.univ.filter (fun j : Fin L => k < j), H j.succ, H k.succ⁆‖ := by
          linarith
      _ = t ^ 2 / 2 * ∑ k : Fin (L + 1),
            ‖⁅∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => k < j), H j, H k⁆‖ := by
          rw [Fin.sum_univ_succ, sum_filter_gt_zero]
          simp only [sum_filter_gt_succ]
          ring

/-- Residual matrix `M(s)` appearing in Duhamel's principle for the two-term 2nd-order Trotter
formula `e^{-i B s/2} e^{-i A s} e^{-i B s/2}`. -/
private def trotterSecondResidual {n : ℕ} (A B : QubitOp n) (s : ℝ) : QubitOp n :=
  (timeEvol B (s / 2) * A * timeEvol B (-(s / 2)) - A) +
    (1 / 2 : ℂ) • (timeEvol B (s / 2) * (timeEvol A s * B * timeEvol A (-s) - B) *
      timeEvol B (-(s / 2)))

private lemma trotterSecond_two_hasDerivAt {n : ℕ} (A B : QubitOp n) (s : ℝ) :
    HasDerivAt (fun u => timeEvol B (u / 2) * timeEvol A u * timeEvol B (u / 2))
      ((-Complex.I • (A + B)) * (timeEvol B (s / 2) * timeEvol A s * timeEvol B (s / 2)) +
        (-Complex.I) • (trotterSecondResidual A B s *
          (timeEvol B (s / 2) * timeEvol A s * timeEvol B (s / 2)))) s := by
  let V : ℝ → QubitOp n := fun u => timeEvol B (u / 2) * timeEvol A u * timeEvol B (u / 2)
  have hB_half : HasDerivAt (fun u => timeEvol B (u / 2))
      ((-Complex.I • ((1 / 2 : ℂ) • B)) * timeEvol B (s / 2)) s := by
    have hfun : (fun u => timeEvol B (u / 2)) = fun u => timeEvol B ((1 / 2 : ℝ) * u) :=
      funext fun u => by ring_nf
    rw [hfun]
    have h := hasDerivAt_timeEvol_scale B (1 / 2 : ℝ) s
    convert h using 2 <;> [push_cast; ring_nf]
    rfl
  have h1 : HasDerivAt V
      (((-Complex.I • ((1 / 2 : ℂ) • B)) * timeEvol B (s / 2) * timeEvol A s +
        timeEvol B (s / 2) * ((-Complex.I • A) * timeEvol A s)) * timeEvol B (s / 2) +
      (timeEvol B (s / 2) * timeEvol A s) *
        ((-Complex.I • ((1 / 2 : ℂ) • B)) * timeEvol B (s / 2))) s :=
    ((hB_half.mul (hasDerivAt_timeEvol A s)).mul hB_half)
  have hBcomm : Commute (timeEvol B (s / 2)) B := commute_timeEvol_self B (s / 2)
  have hBcancel : timeEvol B (-(s / 2)) * timeEvol B (s / 2) = 1 := timeEvol_neg_mul B (s / 2)
  have hAcancel : timeEvol A (-s) * timeEvol A s = 1 := timeEvol_neg_mul A s
  have hterm1 : (timeEvol B (s / 2) * A * timeEvol B (-(s / 2))) * V s =
      timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) := by
    calc (timeEvol B (s / 2) * A * timeEvol B (-(s / 2))) *
          (timeEvol B (s / 2) * timeEvol A s * timeEvol B (s / 2))
        = timeEvol B (s / 2) * A * (timeEvol B (-(s / 2)) * timeEvol B (s / 2)) *
          timeEvol A s * timeEvol B (s / 2) := by simp [mul_assoc]
      _ = timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) := by
          rw [hBcancel, mul_one]
  have hterm2 : (timeEvol B (s / 2) * (timeEvol A s * B * timeEvol A (-s)) *
      timeEvol B (-(s / 2))) * V s =
      timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2) := by
    calc (timeEvol B (s / 2) * (timeEvol A s * B * timeEvol A (-s)) *
          timeEvol B (-(s / 2))) *
          (timeEvol B (s / 2) * timeEvol A s * timeEvol B (s / 2))
        = timeEvol B (s / 2) * timeEvol A s * B *
          (timeEvol A (-s) * ((timeEvol B (-(s / 2)) * timeEvol B (s / 2)) * timeEvol A s)) *
          timeEvol B (s / 2) := by simp [mul_assoc]
      _ = timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2) := by
          rw [hBcancel, one_mul, hAcancel, mul_one]
  have hterm3 : (timeEvol B (s / 2) * B * timeEvol B (-(s / 2))) * V s = B * V s := by
    rw [hBcomm.eq, mul_assoc B, timeEvol_mul_neg, mul_one]
  have hM_mul : trotterSecondResidual A B s * V s =
      timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) - A * V s +
      (1 / 2 : ℂ) • (timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2) - B * V s) := by
    simp only [trotterSecondResidual, add_mul, sub_mul, mul_sub, smul_mul_assoc,
      hterm1, hterm2, hterm3]
  have hhalf_cancel : B * V s - (1 / 2 : ℂ) • (B * V s) = (1 / 2 : ℂ) • (B * V s) := by
    have h2 : (1 / 2 : ℂ) • (B * V s) + (1 / 2 : ℂ) • (B * V s) = B * V s := by
      rw [← add_smul]; norm_num
    exact sub_eq_of_eq_add h2.symm
  have hsum : (A + B) * V s + trotterSecondResidual A B s * V s =
      (1 / 2 : ℂ) • (B * V s) +
      timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) +
      (1 / 2 : ℂ) • (timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2)) := by
    rw [hM_mul, add_mul, smul_sub]
    calc A * V s + B * V s + (timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) -
            A * V s + ((1 / 2 : ℂ) • (timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2)) -
            (1 / 2 : ℂ) • (B * V s)))
        = (B * V s - (1 / 2 : ℂ) • (B * V s)) +
          timeEvol B (s / 2) * A * timeEvol A s * timeEvol B (s / 2) +
          (1 / 2 : ℂ) • (timeEvol B (s / 2) * timeEvol A s * B * timeEvol B (s / 2)) := by abel
      _ = _ := by rw [hhalf_cancel]
  have hEq : (-Complex.I • (A + B)) * V s + (-Complex.I) • (trotterSecondResidual A B s * V s) =
      (((-Complex.I • ((1 / 2 : ℂ) • B)) * timeEvol B (s / 2) * timeEvol A s +
        timeEvol B (s / 2) * ((-Complex.I • A) * timeEvol A s)) * timeEvol B (s / 2) +
      (timeEvol B (s / 2) * timeEvol A s) *
        ((-Complex.I • ((1 / 2 : ℂ) • B)) * timeEvol B (s / 2))) := by
    rw [smul_mul_assoc, ← smul_add, hsum]
    simp only [V, smul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  rw [hEq]
  exact h1

private lemma trotterSecondResidual_eq {n : ℕ} (A B : QubitOp n) (s : ℝ) :
    trotterSecondResidual A B s =
      (∫ u in (0 : ℝ)..(s / 2),
        u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) -
      (1 / 2 : ℂ) • (timeEvol B (s / 2) *
        (∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))) *
        timeEvol B (-(s / 2))) := by
  have hT1 := conj_timeEvol_taylor2 B A (s / 2)
  have hT2 := conj_timeEvol_taylor2 A B s
  have hT3 := conj_timeEvol_sub_eq_integral B ⁅B, A⁆ (s / 2)
  have hpartA : timeEvol B (s / 2) * A * timeEvol B (-(s / 2)) - A =
      -((Complex.I * ((s / 2 : ℝ) : ℂ)) • ⁅B, A⁆) -
      ∫ u in (0 : ℝ)..(s / 2),
        (s / 2 - u) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u)) := by
    rw [eq_sub_of_add_eq hT1]; abel
  have hpartB : timeEvol A s * B * timeEvol A (-s) - B =
      (Complex.I * (s : ℂ)) • ⁅B, A⁆ -
      ∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u)) := by
    have hT2' : timeEvol A s * B * timeEvol A (-s) - B - (Complex.I * (s : ℂ)) • ⁅B, A⁆ =
        -∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u)) := by
      have hskew : (Complex.I * (s : ℂ)) • ⁅A, B⁆ = -((Complex.I * (s : ℂ)) • ⁅B, A⁆) := by
        rw [lie_skew_op, smul_neg]
      rw [hskew, ← sub_eq_add_neg] at hT2
      exact hT2
    rw [eq_add_of_sub_eq hT2']
    abel
  have hconj_comm : (1 / 2 : ℂ) • (timeEvol B (s / 2) * ((Complex.I * (s : ℂ)) • ⁅B, A⁆) *
      timeEvol B (-(s / 2))) =
      (Complex.I * ((s / 2 : ℝ) : ℂ)) • ⁅B, A⁆ +
      ∫ u in (0 : ℝ)..(s / 2),
        (s / 2) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u)) := by
    have hstep : timeEvol B (s / 2) * ⁅B, A⁆ * timeEvol B (-(s / 2)) =
        ⁅B, A⁆ + (-Complex.I) • ∫ u in (0 : ℝ)..(s / 2),
          timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u) :=
      eq_add_of_sub_eq' hT3
    have hcoeff : (1 / 2 : ℂ) * (Complex.I * (s : ℂ)) = Complex.I * ((s / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hI : Complex.I * ((s / 2 : ℝ) : ℂ) * (-Complex.I) = ((s / 2 : ℝ) : ℂ) := by
      calc Complex.I * ((s / 2 : ℝ) : ℂ) * (-Complex.I)
          = -(Complex.I * Complex.I) * ((s / 2 : ℝ) : ℂ) := by ring
        _ = ((s / 2 : ℝ) : ℂ) := by simp
    calc (1 / 2 : ℂ) • (timeEvol B (s / 2) * ((Complex.I * (s : ℂ)) • ⁅B, A⁆) *
            timeEvol B (-(s / 2)))
        = (Complex.I * ((s / 2 : ℝ) : ℂ)) •
            (timeEvol B (s / 2) * ⁅B, A⁆ * timeEvol B (-(s / 2))) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, hcoeff]
      _ = (Complex.I * ((s / 2 : ℝ) : ℂ)) • ⁅B, A⁆ +
          (Complex.I * ((s / 2 : ℝ) : ℂ)) • ((-Complex.I) • ∫ u in (0 : ℝ)..(s / 2),
            timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u)) := by
          rw [hstep, smul_add]
      _ = (Complex.I * ((s / 2 : ℝ) : ℂ)) • ⁅B, A⁆ +
          ∫ u in (0 : ℝ)..(s / 2),
            (s / 2) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u)) := by
          congr 1
          rw [smul_smul, hI, ← intervalIntegral.integral_smul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (s / 2) _).symm
  have hcomb :
      (∫ u in (0 : ℝ)..(s / 2),
          (s / 2) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) -
      (∫ u in (0 : ℝ)..(s / 2),
          (s / 2 - u) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) =
      ∫ u in (0 : ℝ)..(s / 2),
          u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u)) := by
    have hc1 : Continuous (fun u =>
        (s / 2) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) :=
      (((continuous_timeEvol B).mul_const _).mul
        ((continuous_timeEvol B).comp continuous_neg)).const_smul (s / 2)
    have hc2 : Continuous (fun u =>
        (s / 2 - u) • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) :=
      (continuous_const.sub continuous_id).smul
        (((continuous_timeEvol B).mul_const _).mul
          ((continuous_timeEvol B).comp continuous_neg))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← sub_smul, sub_sub_cancel]
  unfold trotterSecondResidual
  rw [hpartA, hpartB, mul_sub, sub_mul, smul_sub, hconj_comm, ← hcomb]
  abel

private lemma norm_trotterSecondResidual_le {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) :
    ‖trotterSecondResidual A B s‖ ≤
      s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ + s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖ := by
  rw [trotterSecondResidual_eq]
  have hnorm1 :
      ‖∫ u in (0 : ℝ)..(s / 2), u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))‖ ≤
      s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖ := by
    calc ‖∫ u in (0 : ℝ)..(s / 2), u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))‖
        ≤ ∫ u in (0 : ℝ)..(s / 2), ‖u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in (0 : ℝ)..(s / 2), u * ‖⁅B, ⁅B, A⁆⁆‖ := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ s / 2)] at hu
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, ← star_timeEvol hB u,
            norm_conj_of_mem_unitary (timeEvol_mem_unitary hB u)]
      _ = s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖ := by
          rw [intervalIntegral.integral_mul_const, integral_id]
          ring
  have hnorm2 :
      ‖(1 / 2 : ℂ) • (timeEvol B (s / 2) *
        (∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))) *
        timeEvol B (-(s / 2)))‖ ≤
      s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ := by
    rw [norm_smul, ← star_timeEvol hB (s / 2),
      norm_conj_of_mem_unitary (timeEvol_mem_unitary hB (s / 2))]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hint :
        ‖∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))‖ ≤
        s ^ 2 / 2 * ‖⁅A, ⁅A, B⁆⁆‖ := by
      calc ‖∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))‖
          ≤ ∫ u in (0 : ℝ)..s, ‖(s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs0
        _ = ∫ u in (0 : ℝ)..s, (s - u) * ‖⁅A, ⁅A, B⁆⁆‖ := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hs0] at hu
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2),
              ← star_timeEvol hA u, norm_conj_of_mem_unitary (timeEvol_mem_unitary hA u)]
        _ = s ^ 2 / 2 * ‖⁅A, ⁅A, B⁆⁆‖ := by
            rw [intervalIntegral.integral_mul_const]
            have hsub : ∫ x in (0 : ℝ)..s, (s - x) = s ^ 2 / 2 := by
              have hc : IntervalIntegrable (fun _ : ℝ => s) MeasureTheory.volume 0 s :=
                continuous_const.intervalIntegrable 0 s
              have hi : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 s :=
                continuous_id.intervalIntegrable 0 s
              rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const,
                integral_id]
              simp only [sub_zero, smul_eq_mul]
              ring
            rw [hsub]
    linarith
  calc ‖(∫ u in (0 : ℝ)..(s / 2), u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))) -
          (1 / 2 : ℂ) • (timeEvol B (s / 2) *
            (∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))) *
            timeEvol B (-(s / 2)))‖
      ≤ ‖∫ u in (0 : ℝ)..(s / 2), u • (timeEvol B u * ⁅B, ⁅B, A⁆⁆ * timeEvol B (-u))‖ +
        ‖(1 / 2 : ℂ) • (timeEvol B (s / 2) *
          (∫ u in (0 : ℝ)..s, (s - u) • (timeEvol A u * ⁅A, ⁅A, B⁆⁆ * timeEvol A (-u))) *
          timeEvol B (-(s / 2)))‖ := norm_sub_le _ _
    _ ≤ s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ + s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖ := by linarith

/-- Two-term second-order Trotter error bound:
`‖e^{-i(A+B)t} - e^{-i B t/2} e^{-i A t} e^{-i B t/2}‖` is bounded by
`(t³/12)‖[A,[A,B]]‖ + (t³/24)‖[B,[B,A]]‖`. -/
theorem norm_timeEvol_sub_trotterSecond_two {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (A + B) t - timeEvol B (t / 2) * timeEvol A t * timeEvol B (t / 2)‖ ≤
      t ^ 3 / 12 * ‖⁅A, ⁅A, B⁆⁆‖ + t ^ 3 / 24 * ‖⁅B, ⁅B, A⁆⁆‖ := by
  let V : ℝ → QubitOp n := fun s => timeEvol B (s / 2) * timeEvol A s * timeEvol B (s / 2)
  let E : ℝ → QubitOp n := fun s => trotterSecondResidual A B s * V s
  have hE_cont : Continuous E := by
    have hBcont : Continuous (fun s => timeEvol B (s / 2)) :=
      (continuous_timeEvol B).comp (continuous_id.div_const 2)
    have hBneg : Continuous (fun s => timeEvol B (-(s / 2))) :=
      (continuous_timeEvol B).comp (continuous_id.div_const 2).neg
    have hAcont : Continuous (timeEvol A) := continuous_timeEvol A
    have hAneg : Continuous (fun s => timeEvol A (-s)) := hAcont.comp continuous_neg
    have hMcont : Continuous (trotterSecondResidual A B) :=
      (((hBcont.mul_const A).mul hBneg).sub continuous_const).add
        ((hBcont.mul (((hAcont.mul_const B).mul hAneg).sub continuous_const)).mul hBneg
          |>.const_smul (1 / 2 : ℂ))
    exact hMcont.mul ((hBcont.mul hAcont).mul hBcont)
  have hduh := duhamel_norm_bound (hA.add hB) hE_cont (timeEvol_zero _) (by simp)
    (hasDerivAt_timeEvol (A + B)) (trotterSecond_two_hasDerivAt A B) ht
  have hE_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖E s‖ ≤ s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ + s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖ := by
    intro s hs
    have hVs : V s ∈ unitary (QubitOp n) :=
      mul_mem (mul_mem (timeEvol_mem_unitary hB (s / 2)) (timeEvol_mem_unitary hA s))
        (timeEvol_mem_unitary hB (s / 2))
    rw [show E s = trotterSecondResidual A B s * V s from rfl,
      norm_mul_right_of_mem_unitary hVs]
    exact norm_trotterSecondResidual_le hA hB hs.1
  have hRHS_int :
      ∫ s in (0 : ℝ)..t, (s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ + s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖) =
      t ^ 3 / 12 * ‖⁅A, ⁅A, B⁆⁆‖ + t ^ 3 / 24 * ‖⁅B, ⁅B, A⁆⁆‖ := by
    have hpow : ∫ s in (0 : ℝ)..t, s ^ 2 = t ^ 3 / 3 := by
      rw [integral_pow]
      norm_num
    have hi1 : IntervalIntegrable (fun s : ℝ => s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖)
        MeasureTheory.volume 0 t :=
      (((continuous_pow 2).div_const 4).mul continuous_const).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun s : ℝ => s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖)
        MeasureTheory.volume 0 t :=
      (((continuous_pow 2).div_const 8).mul continuous_const).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div, intervalIntegral.integral_div, hpow]
    ring
  calc ‖timeEvol (A + B) t - V t‖
      ≤ ∫ s in (0 : ℝ)..t, ‖E s‖ := hduh
    _ ≤ ∫ s in (0 : ℝ)..t, (s ^ 2 / 4 * ‖⁅A, ⁅A, B⁆⁆‖ + s ^ 2 / 8 * ‖⁅B, ⁅B, A⁆⁆‖) :=
        intervalIntegral.integral_mono_on ht (hE_cont.norm.intervalIntegrable 0 t)
          (((((continuous_pow 2).div_const 4).mul continuous_const).add
            (((continuous_pow 2).div_const 8).mul continuous_const)).intervalIntegrable 0 t) hE_le
    _ = t ^ 3 / 12 * ‖⁅A, ⁅A, B⁆⁆‖ + t ^ 3 / 24 * ‖⁅B, ⁅B, A⁆⁆‖ := hRHS_int

/-- Second-order Trotter error bound for a general sum `H = ∑_{k=0}^{L-1} H_k`
(Appendix A, main.tex:L587). -/
theorem norm_timeEvol_sub_trotterSecond {n L : ℕ} {H : Fin L → QubitOp n}
    (hH : ∀ k, (H k).IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (∑ k : Fin L, H k) t - trotterSecond H t‖ ≤
      t ^ 3 / 12 * ∑ i : Fin L,
        ‖⁅∑ k ∈ Finset.univ.filter (fun k : Fin L => i < k), H k,
          ⁅∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), H j, H i⁆⁆‖ +
      t ^ 3 / 24 * ∑ i : Fin L,
        ‖⁅H i, ⁅H i, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), H j⁆⁆‖ := by
  induction L with
  | zero => simp [trotterSecond_zero]
  | succ L ih =>
    rw [Fin.sum_univ_succ, trotterSecond_succ]
    let S : QubitOp n := ∑ k : Fin L, H k.succ
    have hS : S.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => hH k.succ
    have hsplit :
        timeEvol (H 0 + S) t -
          timeEvol (H 0) (t / 2) * trotterSecond (fun k => H k.succ) t *
            timeEvol (H 0) (t / 2) =
        (timeEvol (S + H 0) t -
          timeEvol (H 0) (t / 2) * timeEvol S t * timeEvol (H 0) (t / 2)) +
        timeEvol (H 0) (t / 2) *
          (timeEvol S t - trotterSecond (fun k => H k.succ) t) *
          timeEvol (H 0) (t / 2) := by
      rw [add_comm (H 0) S]
      noncomm_ring
    rw [hsplit]
    have h1 := norm_timeEvol_sub_trotterSecond_two hS (hH 0) ht
    have h2 := ih (fun k => hH k.succ)
    have hU := timeEvol_mem_unitary (hH 0) (t / 2)
    calc ‖(timeEvol (S + H 0) t -
              timeEvol (H 0) (t / 2) * timeEvol S t * timeEvol (H 0) (t / 2)) +
            timeEvol (H 0) (t / 2) *
              (timeEvol S t - trotterSecond (fun k => H k.succ) t) *
              timeEvol (H 0) (t / 2)‖
        ≤ ‖timeEvol (S + H 0) t -
              timeEvol (H 0) (t / 2) * timeEvol S t * timeEvol (H 0) (t / 2)‖ +
          ‖timeEvol (H 0) (t / 2) *
              (timeEvol S t - trotterSecond (fun k => H k.succ) t) *
              timeEvol (H 0) (t / 2)‖ := norm_add_le _ _
      _ = ‖timeEvol (S + H 0) t -
              timeEvol (H 0) (t / 2) * timeEvol S t * timeEvol (H 0) (t / 2)‖ +
          ‖timeEvol S t - trotterSecond (fun k => H k.succ) t‖ := by
          rw [norm_mul_right_of_mem_unitary hU, norm_mul_left_of_mem_unitary hU]
      _ ≤ (t ^ 3 / 12 * ‖⁅S, ⁅S, H 0⁆⁆‖ + t ^ 3 / 24 * ‖⁅H 0, ⁅H 0, S⁆⁆‖) +
          (t ^ 3 / 12 * ∑ i : Fin L,
            ‖⁅∑ k ∈ Finset.univ.filter (fun k : Fin L => i < k), H k.succ,
              ⁅∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), H j.succ, H i.succ⁆⁆‖ +
          t ^ 3 / 24 * ∑ i : Fin L,
            ‖⁅H i.succ, ⁅H i.succ,
              ∑ j ∈ Finset.univ.filter (fun j : Fin L => i < j), H j.succ⁆⁆‖) := by
          linarith
      _ = t ^ 3 / 12 * ∑ i : Fin (L + 1),
            ‖⁅∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => i < k), H k,
              ⁅∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => i < j), H j, H i⁆⁆‖ +
          t ^ 3 / 24 * ∑ i : Fin (L + 1),
            ‖⁅H i, ⁅H i, ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) => i < j), H j⁆⁆‖ := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_filter_gt_zero]
          simp only [sum_filter_gt_succ]
          ring

/-- First-order Trotter error for a perturbed Hamiltonian `H = A + α B`
(Appendix A, main.tex:L592). -/
theorem norm_timeEvol_perturbed_sub_trotterFirst {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (A + (α : ℂ) • B) t - timeEvol A t * timeEvol ((α : ℂ) • B) t‖ ≤
      |α| * t ^ 2 / 2 * ‖⁅A, B⁆‖ := by
  have hαB : ((α : ℂ) • B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hB.eq]; simp
  rw [add_comm A ((α : ℂ) • B)]
  calc ‖timeEvol ((α : ℂ) • B + A) t - timeEvol A t * timeEvol ((α : ℂ) • B) t‖
      ≤ t ^ 2 / 2 * ‖⁅A, (α : ℂ) • B⁆‖ := norm_timeEvol_sub_trotterFirst_two hαB hA ht
    _ = |α| * t ^ 2 / 2 * ‖⁅A, B⁆‖ := by
        rw [lie_smul_complex, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        ring

/-- Second-order Trotter error for a perturbed Hamiltonian `H = A + α B`
(Appendix A, main.tex:L593). -/
theorem norm_timeEvol_perturbed_sub_trotterSecond {n : ℕ} {A B : QubitOp n}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖timeEvol (A + (α : ℂ) • B) t -
        timeEvol ((α : ℂ) • B) (t / 2) * timeEvol A t * timeEvol ((α : ℂ) • B) (t / 2)‖ ≤
      |α| * (t ^ 3 / 12 * ‖⁅A, ⁅A, B⁆⁆‖ + |α| * t ^ 3 / 24 * ‖⁅B, ⁅B, A⁆⁆‖) := by
  have hαB : ((α : ℂ) • B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hB.eq]; simp
  calc ‖timeEvol (A + (α : ℂ) • B) t -
          timeEvol ((α : ℂ) • B) (t / 2) * timeEvol A t * timeEvol ((α : ℂ) • B) (t / 2)‖
      ≤ t ^ 3 / 12 * ‖⁅A, ⁅A, (α : ℂ) • B⁆⁆‖ +
        t ^ 3 / 24 * ‖⁅(α : ℂ) • B, ⁅(α : ℂ) • B, A⁆⁆‖ :=
        norm_timeEvol_sub_trotterSecond_two hA hαB ht
    _ = |α| * (t ^ 3 / 12 * ‖⁅A, ⁅A, B⁆⁆‖ + |α| * t ^ 3 / 24 * ‖⁅B, ⁅B, A⁆⁆‖) := by
        rw [lie_smul_complex, lie_smul_complex, norm_smul, smul_lie_complex, smul_lie_complex,
          lie_smul_complex, smul_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        ring

end Papers.arxiv_2404_02966
