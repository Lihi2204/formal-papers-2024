module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2406_04179.ApproxRelErr

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Polynomial Logarithm Taylor Bounds and Quadratic-Cost Leibniz Derivative Recursion

Formalization of the univariate zero-free polynomial logarithm Taylor bound, explicit logarithmic
truncation order, and the `O(k^2)` Leibniz derivative recurrence for `g^{(s)}(0)` from `p(0)` and
`p^{(j)}(0)`.

## Main declarations

* `Papers.arxiv_2406_04179.exists_holomorphic_logBranch_on_ball`: holomorphic branch of `log ∘ p`
  on an open disc `Metric.ball 0 β` where polynomial `p` has no zeros.
* `Papers.arxiv_2406_04179.taylorPolySum`, `Papers.arxiv_2406_04179.taylorPolySum_def`,
  `Papers.arxiv_2406_04179.taylorPolySum_eq_sum_range`,
  `Papers.arxiv_2406_04179.norm_polyLog_sub_taylorPolySum_le`,
  `Papers.arxiv_2406_04179.approxRelErr_exp_taylorPolySum_poly`,
  `Papers.arxiv_2406_04179.exists_nat_taylor_degree_bound`: Taylor polynomial approximation of
  `log p(z)` on `‖z‖ ≤ 1` when `p` is zero-free on `Metric.ball 0 β` (`1 < β`), with logarithmic
  degree bound.
* `Papers.arxiv_2406_04179.logBranchDerivRec`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_def`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_step_congr`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_eq_iteratedDeriv`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_poly_eq_iteratedDeriv`,
  `Papers.arxiv_2406_04179.logBranchDerivStepMulCount`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_cost_eq`,
  `Papers.arxiv_2406_04179.logBranchDerivRec_cost_le`,
  `Papers.arxiv_2406_04179.poly_iteratedDeriv_eval_zero`: explicit `O(k^2)` Leibniz recursion
  computing `g^{(s)}(0)` from `p(0)` and `p^{(j)}(0)`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Lemma (5.2) (lines 441–449): `exists_holomorphic_logBranch_on_ball`, `taylorPolySum`,
  `norm_polyLog_sub_taylorPolySum_le`.
* Section (5.1) logarithmic degree threshold `k = O_β(ln N - ln ε)` and `O(k^2)` derivative
  recurrence (lines 451–454): `approxRelErr_exp_taylorPolySum_poly`,
  `exists_nat_taylor_degree_bound`, `logBranchDerivRec`, `logBranchDerivRec_eq_iteratedDeriv`,
  `logBranchDerivRec_cost_le`, `poly_iteratedDeriv_eval_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open scoped Nat Topology

/-! ### 1. Holomorphic Logarithm Branch and Polynomial Logarithm Taylor Bound -/

section PolyLogTaylor

/-- A polynomial `p : Polynomial ℂ` that does not vanish on `Metric.ball 0 β` (`0 < β`) admits a
holomorphic branch `g` of `log p` on `Metric.ball 0 β`. -/
theorem exists_holomorphic_logBranch_on_ball {p : Polynomial ℂ} {β : ℝ} (hβ : 0 < β)
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 β) ∧
      ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) β) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) β) :=
      (convex_ball (0 : ℂ) β).contractibleSpace ⟨0, Metric.mem_ball_self hβ⟩
    exact SimplyConnectedSpace.ofContractible _
  have h0 : (0 : ℂ) ∉ (fun z ↦ p.eval z) '' Metric.ball (0 : ℂ) β := by
    rintro ⟨z, hz, hze⟩
    exact hp z hz hze
  obtain ⟨g, hgd, hge⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball
    p.differentiable.differentiableOn h0
  exact ⟨g, hgd, fun z hz ↦ hge hz⟩

/-- Degree-`k` Taylor polynomial of `g : ℂ → ℂ` centered at `0`. -/
noncomputable def taylorPolySum (g : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  g 0 + ∑ s ∈ Finset.Icc 1 k, (iteratedDeriv s g 0 / (s ! : ℂ)) * z ^ s

/-- Definitional formula for `taylorPolySum`. -/
theorem taylorPolySum_def (g : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    taylorPolySum g k z =
      g 0 + ∑ s ∈ Finset.Icc 1 k, (iteratedDeriv s g 0 / (s ! : ℂ)) * z ^ s := by
  rfl

@[simp]
theorem taylorPolySum_zero (g : ℂ → ℂ) (z : ℂ) : taylorPolySum g 0 z = g 0 := by
  simp [taylorPolySum_def]

@[simp]
theorem taylorPolySum_eval_zero (g : ℂ → ℂ) (k : ℕ) : taylorPolySum g k 0 = g 0 := by
  rw [taylorPolySum_def]
  have hzero : ∑ s ∈ Finset.Icc 1 k, (iteratedDeriv s g 0 / (s ! : ℂ)) * (0 : ℂ) ^ s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    simp [zero_pow (by omega : s ≠ 0)]
  rw [hzero, add_zero]

/-- Recurrence step for `taylorPolySum`. -/
theorem taylorPolySum_succ (g : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    taylorPolySum g (k + 1) z =
      taylorPolySum g k z + (iteratedDeriv (k + 1) g 0 / ((k + 1)! : ℂ)) * z ^ (k + 1) := by
  rw [taylorPolySum_def, taylorPolySum_def, add_assoc]
  congr 1
  rw [show Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) from rfl,
    Finset.sum_Ico_succ_top (by omega), show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from rfl]

/-- Equivalence between `taylorPolySum g k z` and the `Finset.range (k + 1)` sum. -/
theorem taylorPolySum_eq_sum_range (g : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    taylorPolySum g k z =
      ∑ s ∈ Finset.range (k + 1), (iteratedDeriv s g 0 / (s ! : ℂ)) * z ^ s := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [taylorPolySum_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]

private lemma deriv_logBranch_eq_sum_roots {p : Polynomial ℂ} {β : ℝ}
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z)
    {w : ℂ} (hw : w ∈ Metric.ball 0 β) :
    deriv g w = (p.roots.map fun a ↦ 1 / (w - a)).sum := by
  have hd := TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp Metric.isOpen_ball hg
    (fun u hu ↦ hgp u hu) hw
  rw [hd, logDeriv_apply, Polynomial.deriv]
  exact (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (hp w hw)

private lemma iteratedDeriv_one_div_sub_zero {a : ℂ} (ha : a ≠ 0) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ 1 / (w - a)) 0 = -(m ! : ℂ) / a ^ (m + 1) := by
  have hfun : (fun w : ℂ ↦ 1 / (w - a)) = fun w : ℂ ↦ (1 * w - a)⁻¹ := by
    ext w
    simp
  rw [hfun, iteratedDeriv_eq_iterate]
  have hiter := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) a) 0
  rw [hiter]
  simp only [mul_zero, zero_sub, one_pow, mul_one]
  have hzpow : (-a) ^ (-1 - (m : ℤ)) = ((-1 : ℂ) ^ (m + 1) * a ^ (m + 1))⁻¹ := by
    rw [show (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      neg_eq_neg_one_mul, mul_pow]
  rw [hzpow, pow_succ (-1 : ℂ) m]
  have hpow_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hapow_ne : a ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ha
  field_simp

private lemma multiset_map_sum_eq_fin_sum {α : Type*} (m : Multiset α) (f : α → ℂ) :
    (m.map f).sum = ∑ i : Fin m.toList.length, f m.toList[i] := by
  conv_lhs => rw [← Multiset.coe_toList m]
  rw [Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp

private lemma iteratedDeriv_succ_logBranch_zero {p : Polynomial ℂ} {β : ℝ} (hβ : 0 < β)
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z) (m : ℕ) :
    iteratedDeriv (m + 1) g 0 =
      -(m ! : ℂ) * (p.roots.map fun a ↦ (a ^ (m + 1))⁻¹).sum := by
  have hmem : (0 : ℂ) ∈ Metric.ball 0 β := Metric.mem_ball_self hβ
  have hp0 : p ≠ 0 := by
    intro h0
    have hzero := hp 0 hmem
    simp [h0] at hzero
  have hroots_ne : ∀ a ∈ p.roots, a ≠ 0 := by
    intro a ha h0
    have hroot : p.eval a = 0 := (Polynomial.mem_roots hp0).mp ha
    exact hp 0 hmem (h0 ▸ hroot)
  let L := p.roots.toList
  have hL_ne : ∀ i : Fin L.length, L[i] ≠ 0 := fun i ↦
    hroots_ne L[i] (Multiset.mem_toList.mp (List.getElem_mem _))
  have hev : deriv g =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ ∑ i : Fin L.length, 1 / (w - L[i]) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
    rw [deriv_logBranch_eq_sum_roots hp hg hgp hw, multiset_map_sum_eq_fin_sum]
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin L.length)),
      ContDiffAt ℂ m (fun w : ℂ ↦ 1 / (w - L[i])) 0 := by
    intro i _
    have hsub : (0 : ℂ) - L[i] ≠ 0 := by
      rw [zero_sub, neg_ne_zero]
      exact hL_ne i
    exact contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) hsub
  rw [iteratedDeriv_fun_sum hcd]
  have hsum : ∑ i : Fin L.length, iteratedDeriv m (fun w : ℂ ↦ 1 / (w - L[i])) 0 =
      ∑ i : Fin L.length, -(m ! : ℂ) * (L[i] ^ (m + 1))⁻¹ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_one_div_sub_zero (hL_ne i) m, div_eq_mul_inv]
  rw [hsum, ← Finset.mul_sum]
  congr 1
  exact (multiset_map_sum_eq_fin_sum p.roots (fun a ↦ (a ^ (m + 1))⁻¹)).symm

private lemma geom_partial_sum_identity {z a t : ℂ} (ha : a ≠ 0) (htza : t * z - a ≠ 0) (k : ℕ) :
    z / (t * z - a) + ∑ m ∈ Finset.range k, t ^ m * (z / a) ^ (m + 1) =
      t ^ k * z ^ (k + 1) / (a ^ k * (t * z - a)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hak : a ^ k ≠ 0 := pow_ne_zero k ha
    have hak1 : a ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ha
    have hdiv : (z / a) ^ (k + 1) = z ^ (k + 1) / a ^ (k + 1) := div_pow z a (k + 1)
    rw [hdiv, pow_succ t k, pow_succ z (k + 1), pow_succ a k]
    field_simp
    ring

private lemma integral_sub_taylorPolySum_eq {p : Polynomial ℂ} {β : ℝ} (hβ : 1 < β)
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z)
    (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    g z - taylorPolySum g k z =
      ∑ i : Fin p.roots.toList.length,
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ k * z ^ (k + 1) /
            (p.roots.toList[i] ^ k * ((t : ℂ) * z - p.roots.toList[i])) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hp0 : p ≠ 0 := by
    intro h0
    exact hp 0 (Metric.mem_ball_self hβ0) (by simp [h0])
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) β := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * 1 := mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one
      _ < β := by simpa using hβ
  have hcont_dg : ContinuousOn (fun t : ℝ ↦ deriv g (0 + t • z)) (Set.Icc 0 1) := by
    have hdg_cont : ContinuousOn (deriv g) (Metric.ball 0 β) :=
      (hg.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
    refine hdg_cont.comp ?_ (fun t ht ↦ by simpa using hball t ht)
    exact (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).continuousOn
  have hderiv_g : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (deriv g (0 + t • z)) (0 + t • z) := by
    intro t ht
    have hmem : 0 + t • z ∈ Metric.ball (0 : ℂ) β := by simpa using hball t ht
    exact (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont_dg hderiv_g
  simp only [zero_add, Complex.real_smul, smul_eq_mul] at hftc
  have hgz : g z - g 0 = ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
  let L := p.roots.toList
  have hL_ge : ∀ i : Fin L.length, β ≤ ‖L[i]‖ := by
    intro i
    have hi_root : p.eval L[i] = 0 :=
      (Polynomial.mem_roots hp0).mp (Multiset.mem_toList.mp (List.getElem_mem _))
    by_contra! hlt
    exact hp L[i] (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hi_root
  have hL_ne : ∀ i : Fin L.length, L[i] ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by linarith [hL_ge i])
  have hL_sub_ne : ∀ i : Fin L.length, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) * z - L[i] ≠ 0 := by
    intro i t ht h0
    have heq : (t : ℂ) * z = L[i] := sub_eq_zero.mp h0
    have hmem := hball t ht
    rw [heq, Metric.mem_ball, dist_zero_right] at hmem
    linarith [hL_ge i]
  have hd_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z * deriv g ((t : ℂ) * z) = ∑ i : Fin L.length, z / ((t : ℂ) * z - L[i]) := by
    intro t ht
    rw [deriv_logBranch_eq_sum_roots hp hg hgp (hball t ht), multiset_map_sum_eq_fin_sum,
      Finset.mul_sum]
    dsimp only [L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [div_eq_mul_inv]
  have htaylor_sum : taylorPolySum g k z - g 0 =
      -∑ i : Fin L.length, ∫ t in (0 : ℝ)..1,
        ∑ m ∈ Finset.range k, (t : ℂ) ^ m * (z / L[i]) ^ (m + 1) := by
    rw [taylorPolySum_eq_sum_range, Finset.sum_range_succ', iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one, add_sub_cancel_right]
    have hterm_eq : ∀ m ∈ Finset.range k,
        (iteratedDeriv (m + 1) g 0 / ((m + 1)! : ℂ)) * z ^ (m + 1) =
          -∑ i : Fin L.length, ((1 / (m + 1 : ℂ)) * (z / L[i]) ^ (m + 1)) := by
      intro m _
      rw [iteratedDeriv_succ_logBranch_zero hβ0 hp hg hgp m, multiset_map_sum_eq_fin_sum,
        Nat.factorial_succ]
      push_cast
      dsimp only [L]
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hdiv : -(m ! : ℂ) * (∑ i : Fin L.length, (L[i] ^ (m + 1))⁻¹) /
          (((m : ℂ) + 1) * (m ! : ℂ)) =
          -(1 / (m + 1 : ℂ)) * ∑ i : Fin L.length, (L[i] ^ (m + 1))⁻¹ := by
        field_simp
      dsimp only [L] at hdiv
      rw [hdiv, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow]
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_pow : ∀ m : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ m * (z / L[i]) ^ (m + 1)) MeasureTheory.volume 0 1 :=
      fun m ↦ (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ hint_pow m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_mul_const]
    have hpow_int : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m = 1 / (m + 1 : ℂ) := by
      have hof : (fun t : ℝ ↦ (t : ℂ) ^ m) = fun t : ℝ ↦ ((t ^ m : ℝ) : ℂ) := by
        ext t; simp
      rw [hof, intervalIntegral.integral_ofReal, integral_pow]
      push_cast
      simp
    rw [hpow_int]
  have hsub : g z - taylorPolySum g k z = (g z - g 0) - (taylorPolySum g k z - g 0) := by ring
  rw [hsub, hgz, htaylor_sum, sub_neg_eq_add]
  have hcongr_gz : ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin L.length, z / ((t : ℂ) * z - L[i]) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hd_sum t ht
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin L.length)),
      IntervalIntegrable (fun t : ℝ ↦ z / ((t : ℂ) * z - L[i])) MeasureTheory.volume 0 1 := by
    intro i _
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact continuousOn_const.div
      ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).continuousOn
      (fun t ht ↦ hL_sub_ne i t ht)
  have hint_poly : ∀ i ∈ (Finset.univ : Finset (Fin L.length)),
      IntervalIntegrable (fun t : ℝ ↦ ∑ m ∈ Finset.range k, (t : ℂ) ^ m * (z / L[i]) ^ (m + 1))
        MeasureTheory.volume 0 1 := by
    intro i _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hcongr_gz, intervalIntegral.integral_finsetSum hint_term, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← intervalIntegral.integral_add (hint_term i hi) (hint_poly i hi)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact geom_partial_sum_identity (hL_ne i) (hL_sub_ne i t ht) k

/-- If `p : Polynomial ℂ` has degree `≤ N`, `p` has no zeros in `Metric.ball 0 β` (`1 < β`), and
`g` is a holomorphic branch of `log p` on `Metric.ball 0 β`, then for any `k ≥ 1` and `‖z‖ ≤ 1`,
`‖g z - taylorPolySum g k z‖ ≤ N / ((k + 1) * (β - 1) * β ^ k)`. -/
theorem norm_polyLog_sub_taylorPolySum_le {p : Polynomial ℂ} {N : ℕ} (hpdeg : p.natDegree ≤ N)
    {β : ℝ} (hβ : 1 < β) (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖g z - taylorPolySum g k z‖ ≤ (N : ℝ) / ((k + 1 : ℝ) * (β - 1) * β ^ k) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    rw [integral_sub_taylorPolySum_eq hβ hp hg hgp (m + 1) hz]
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hp0 : p ≠ 0 := by
      intro h0
      exact hp 0 (Metric.mem_ball_self hβ0) (by simp [h0])
    let L := p.roots.toList
    have hL_ge : ∀ i : Fin L.length, β ≤ ‖L[i]‖ := by
      intro i
      have hi_root : p.eval L[i] = 0 :=
        (Polynomial.mem_roots hp0).mp (Multiset.mem_toList.mp (List.getElem_mem _))
      by_contra! hlt
      exact hp L[i] (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hi_root
    have hterm_le : ∀ i : Fin L.length,
        ‖∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
              (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i]))‖ ≤
          1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1)) := by
      intro i
      have hf_cont : ContinuousOn
          (fun t : ℝ ↦ (t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
            (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i])))
          (Set.Icc 0 1) := by
        refine (Continuous.continuousOn (by fun_prop)).div
          (Continuous.continuousOn (by fun_prop)) fun t ht h0 ↦ ?_
        rcases mul_eq_zero.mp h0 with hpow | hsub
        · have hge := hL_ge i
          rw [eq_zero_of_pow_eq_zero hpow, norm_zero] at hge
          linarith
        · have htz_le : ‖(t : ℂ) * z‖ ≤ 1 := by
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            exact (mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one).trans (by norm_num)
          have hge := hL_ge i
          rw [← sub_eq_zero.mp hsub] at hge
          linarith
      have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
              (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i]))‖ ≤
            t ^ (m + 1) / ((β - 1) * β ^ (m + 1)) := by
        intro t ht
        rw [Complex.norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_pow,
          Complex.norm_pow, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have htz_le : ‖(t : ℂ) * z‖ ≤ 1 := by
          rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one).trans (by norm_num)
        have hsub_ge : β - 1 ≤ ‖(t : ℂ) * z - L[i]‖ := by
          have h1 : ‖L[i]‖ - ‖(t : ℂ) * z‖ ≤ ‖L[i] - (t : ℂ) * z‖ :=
            norm_sub_norm_le _ _
          rw [norm_sub_rev] at h1
          linarith [hL_ge i]
        have hz_pow : ‖z‖ ^ (m + 1 + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        have hnum : t ^ (m + 1) * ‖z‖ ^ (m + 1 + 1) ≤ t ^ (m + 1) := by
          simpa using mul_le_mul_of_nonneg_left hz_pow (pow_nonneg ht.1 _)
        have hpow_ge : β ^ (m + 1) ≤ ‖L[i]‖ ^ (m + 1) := by
          gcongr
          exact hL_ge i
        have hden_ge : (β - 1) * β ^ (m + 1) ≤ ‖L[i]‖ ^ (m + 1) * ‖(t : ℂ) * z - L[i]‖ := by
          rw [mul_comm (β - 1) _]
          exact mul_le_mul hpow_ge hsub_ge (by linarith) (pow_nonneg (norm_nonneg _) _)
        have hden_pos : 0 < (β - 1) * β ^ (m + 1) := mul_pos (by linarith) (pow_pos hβ0 _)
        exact div_le_div₀ (pow_nonneg ht.1 _) hnum hden_pos hden_ge
      have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one
          (hf_cont.norm.intervalIntegrable_of_Icc zero_le_one)
          (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1) hnorm_le)
      have hconst : ∫ t in (0 : ℝ)..1, t ^ (m + 1) / ((β - 1) * β ^ (m + 1)) =
          1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1)) := by
        rw [intervalIntegral.integral_div, integral_pow, one_pow,
          zero_pow (Nat.succ_ne_zero _), sub_zero, div_div]
        push_cast
        rw [mul_assoc]
      exact hnorm_int.trans_eq hconst
    have hcard : L.length ≤ N := by
      have hlen : L.length = p.roots.card := Multiset.length_toList p.roots
      rw [hlen, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
      exact hpdeg
    have hsum_le :
        ‖∑ i : Fin L.length, ∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
              (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i]))‖ ≤
          (L.length : ℝ) * (1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1))) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin L.length,
              ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
                  (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i]))‖
          ≤ ∑ _i : Fin L.length, 1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1)) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (L.length : ℝ) * (1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1))) := by
            simp
    calc ‖∑ i : Fin L.length, ∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (m + 1) * z ^ (m + 1 + 1) /
              (L[i] ^ (m + 1) * ((t : ℂ) * z - L[i]))‖
        ≤ (L.length : ℝ) * (1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1))) := hsum_le
      _ ≤ (N : ℝ) * (1 / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1))) := by
          gcongr
      _ = (N : ℝ) / (((m + 1 : ℕ) + 1 : ℝ) * (β - 1) * β ^ (m + 1)) := by ring

/-- `Complex.exp (taylorPolySum g k z)` approximates `p.eval z` within relative error `ε` whenever
`p` has degree `≤ N`, no zeros on `Metric.ball 0 β` (`1 < β`), `‖z‖ ≤ 1`, and the polynomial
logarithm truncation bound is at most `ε`. -/
theorem approxRelErr_exp_taylorPolySum_poly {p : Polynomial ℂ} {N : ℕ} (hpdeg : p.natDegree ≤ N)
    {β : ℝ} (hβ : 1 < β) (hp : ∀ z ∈ Metric.ball (0 : ℂ) β, p.eval z ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {ε : ℝ} (hε : (N : ℝ) / ((k + 1 : ℝ) * (β - 1) * β ^ k) ≤ ε) :
    ApproxRelErr (Complex.exp (taylorPolySum g k z)) (p.eval z) ε := by
  have hzball : z ∈ Metric.ball (0 : ℂ) β := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hβ
  refine (approxRelErr_iff _ _ _).mpr ⟨taylorPolySum g k z, g z, rfl, (hgp z hzball).symm, ?_⟩
  rw [norm_sub_rev]
  exact (norm_polyLog_sub_taylorPolySum_le hpdeg hβ hp hg hgp hk hz).trans hε

/-- Explicit logarithmic degree bound: for every `β > 1`, there exists `C > 0` depending only on
`β` such that for any `N : ℕ` and `0 < ε ≤ 1`, some `k ≥ 1` with
`k ≤ C * (Real.log (N + 2) - Real.log ε)` satisfies `N / ((k + 1) * (β - 1) * β ^ k) ≤ ε`. -/
theorem exists_nat_taylor_degree_bound {β : ℝ} (hβ : 1 < β) :
    ∃ C > 0, ∀ (N : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ k : ℕ, 1 ≤ k ∧
        (N : ℝ) / ((k + 1 : ℝ) * (β - 1) * β ^ k) ≤ ε ∧
        (k : ℝ) ≤ C * (Real.log ((N : ℝ) + 2) - Real.log ε) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβm : 0 < β - 1 := sub_pos.mpr hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := max (-Real.log (β - 1)) 0 / Real.log β + 2
  have hA : 0 < A := by
    have : 0 ≤ max (-Real.log (β - 1)) 0 / Real.log β :=
      div_nonneg (le_max_right _ _) hlogβ.le
    linarith
  refine ⟨1 / Real.log β + A / Real.log 2, by positivity, fun N {ε} hε0 hε1 ↦ ?_⟩
  let x : ℝ := Real.log (((N : ℝ) + 1) / (ε * (β - 1))) / Real.log β
  refine ⟨Nat.ceil x + 1, by omega, ?_, ?_⟩
  · have hk_ge : x ≤ (Nat.ceil x + 1 : ℕ) :=
      (Nat.le_ceil x).trans (by push_cast; linarith)
    have hlog_le : Real.log (((N : ℝ) + 1) / (ε * (β - 1))) ≤
        ((Nat.ceil x + 1 : ℕ) : ℝ) * Real.log β := by
      calc Real.log (((N : ℝ) + 1) / (ε * (β - 1)))
          = x * Real.log β := by simp [x, div_mul_cancel₀ _ hlogβ.ne']
        _ ≤ ((Nat.ceil x + 1 : ℕ) : ℝ) * Real.log β :=
          mul_le_mul_of_nonneg_right hk_ge hlogβ.le
    have hpow_ge : ((N : ℝ) + 1) / (ε * (β - 1)) ≤ β ^ (Nat.ceil x + 1) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), mul_comm, Real.exp_nat_mul, Real.exp_log hβ0] at hexp
      simpa [mul_comm] using hexp
    have hN_le : (N : ℝ) ≤ ε * (β - 1) * β ^ (Nat.ceil x + 1) := by
      have hdiv_le : (N : ℝ) / (ε * (β - 1)) ≤ β ^ (Nat.ceil x + 1) := by
        have : (N : ℝ) / (ε * (β - 1)) ≤ ((N : ℝ) + 1) / (ε * (β - 1)) := by
          gcongr
          linarith
        exact this.trans hpow_ge
      rw [div_le_iff₀ (mul_pos hε0 hβm)] at hdiv_le
      linarith
    have hden_pos : 0 < (((Nat.ceil x + 1 : ℕ) : ℝ) + 1) * (β - 1) * β ^ (Nat.ceil x + 1) := by
      positivity
    rw [div_le_iff₀ hden_pos]
    have hk1_ge : (1 : ℝ) ≤ ((Nat.ceil x + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    calc (N : ℝ) ≤ ε * (β - 1) * β ^ (Nat.ceil x + 1) := hN_le
      _ = ε * (1 * (β - 1) * β ^ (Nat.ceil x + 1)) := by ring
      _ ≤ ε * ((((Nat.ceil x + 1 : ℕ) : ℝ) + 1) * (β - 1) * β ^ (Nat.ceil x + 1)) := by
          gcongr
  · have hceil_le : (Nat.ceil x : ℝ) ≤ max x 0 + 1 := by
      rcases le_total x 0 with hx | hx
      · simp [Nat.ceil_eq_zero.mpr hx, max_eq_right hx]
      · exact (Nat.ceil_lt_add_one hx).le.trans (by simp [max_eq_left hx])
    have hL_ge : Real.log 2 ≤ Real.log ((N : ℝ) + 2) - Real.log ε := by
      have hN2 : Real.log 2 ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hε_neg : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
      linarith
    have hx_le : max x 0 ≤ (Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log β +
        max (-Real.log (β - 1)) 0 / Real.log β := by
      have hlog_split : Real.log (((N : ℝ) + 1) / (ε * (β - 1))) =
          Real.log ((N : ℝ) + 1) - Real.log ε - Real.log (β - 1) := by
        rw [Real.log_div (by positivity) (mul_pos hε0 hβm).ne', Real.log_mul hε0.ne' hβm.ne']
        ring
      have hlogN : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hx_upper : x ≤ (Real.log ((N : ℝ) + 2) - Real.log ε +
          max (-Real.log (β - 1)) 0) / Real.log β := by
        simp only [x, hlog_split]
        gcongr
        linarith [le_max_left (-Real.log (β - 1)) 0]
      have hnonneg : 0 ≤ (Real.log ((N : ℝ) + 2) - Real.log ε +
          max (-Real.log (β - 1)) 0) / Real.log β :=
        div_nonneg (by linarith [hlog2, le_max_right (-Real.log (β - 1)) 0]) hlogβ.le
      have hsplit : (Real.log ((N : ℝ) + 2) - Real.log ε + max (-Real.log (β - 1)) 0) /
          Real.log β = (Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log β +
            max (-Real.log (β - 1)) 0 / Real.log β := by ring
      rw [← hsplit]
      exact max_le hx_upper hnonneg
    have hA_le : A ≤ (A / Real.log 2) * (Real.log ((N : ℝ) + 2) - Real.log ε) := by
      have h1 : 1 ≤ (Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log 2 :=
        (one_le_div hlog2).mpr hL_ge
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * ((Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 hA.le
        _ = (A / Real.log 2) * (Real.log ((N : ℝ) + 2) - Real.log ε) := by ring
    have hk_cast : ((Nat.ceil x + 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) + 1 := by push_cast; rfl
    rw [hk_cast]
    calc (Nat.ceil x : ℝ) + 1 ≤ max x 0 + 2 := by linarith
      _ ≤ (Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log β + A := by
          simp only [A]
          linarith
      _ ≤ (Real.log ((N : ℝ) + 2) - Real.log ε) / Real.log β +
          (A / Real.log 2) * (Real.log ((N : ℝ) + 2) - Real.log ε) := by linarith
      _ = (1 / Real.log β + A / Real.log 2) * (Real.log ((N : ℝ) + 2) - Real.log ε) := by ring

end PolyLogTaylor

/-! ### 2. Explicit `O(k^2)` Leibniz Recursion for `g^{(s)}(0)` -/

section LeibnizRecursion

/-- Explicit Leibniz recursion computing `g^{(s)}(0)` (`s ≥ 1`) for a holomorphic logarithm `g`
of `f` from `p0 = f(0)` and `d j = f^{(j)}(0)`. Returns `0` at `s = 0`. -/
noncomputable def logBranchDerivRec (p0 : ℂ) (d : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | s + 1 =>
    p0⁻¹ * (d (s + 1) - ∑ j ∈ (Finset.Ico 1 (s + 1)).attach,
      ((s.choose (j.1 - 1) : ℂ) * logBranchDerivRec p0 d j.1 * d (s + 1 - j.1)))
termination_by s => s
decreasing_by
  exact (Finset.mem_Ico.mp j.2).2

@[simp]
theorem logBranchDerivRec_zero (p0 : ℂ) (d : ℕ → ℂ) : logBranchDerivRec p0 d 0 = 0 := by
  simp [logBranchDerivRec]

/-- Definitional recurrence equation for `logBranchDerivRec` at `s ≥ 1`. -/
theorem logBranchDerivRec_def (p0 : ℂ) (d : ℕ → ℂ) {s : ℕ} (hs : 1 ≤ s) :
    logBranchDerivRec p0 d s =
      p0⁻¹ * (d s - ∑ j ∈ Finset.Ico 1 s,
        ((s - 1).choose (j - 1) : ℂ) * logBranchDerivRec p0 d j * d (s - j)) := by
  cases s with
  | zero => exact absurd hs (by decide)
  | succ m =>
    rw [logBranchDerivRec]
    simp [Finset.sum_attach (Finset.Ico 1 (m + 1))
      (fun j ↦ (m.choose (j - 1) : ℂ) * logBranchDerivRec p0 d j * d (m + 1 - j))]

/-- Congruence of one step of `logBranchDerivRec` with any memoized table `prev` agreeing on
`1 ≤ j < s`. -/
theorem logBranchDerivRec_step_congr (p0 : ℂ) (d prev : ℕ → ℂ) {s : ℕ} (hs : 1 ≤ s)
    (hprev : ∀ j ∈ Finset.Ico 1 s, prev j = logBranchDerivRec p0 d j) :
    logBranchDerivRec p0 d s =
      p0⁻¹ * (d s - ∑ j ∈ Finset.Ico 1 s,
        ((s - 1).choose (j - 1) : ℂ) * prev j * d (s - j)) := by
  rw [logBranchDerivRec_def p0 d hs]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hprev j hj]

/-- Exact agreement of `logBranchDerivRec` with `iteratedDeriv s g 0` for `s ≥ 1` whenever
`Complex.exp (g z) = f z` on an open ball `Metric.ball 0 β` (`0 < β`). -/
theorem logBranchDerivRec_eq_iteratedDeriv {f g : ℂ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hfg : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = f z)
    {s : ℕ} (hs : 1 ≤ s) :
    logBranchDerivRec (f 0) (fun j ↦ iteratedDeriv j f 0) s = iteratedDeriv s g 0 := by
  have hmem0 : (0 : ℂ) ∈ Metric.ball 0 β := Metric.mem_ball_self hβ
  have hf0 : f 0 ≠ 0 := by
    rw [← hfg 0 hmem0]
    exact Complex.exp_ne_zero _
  have hev_eq : (fun z ↦ deriv g z * f z) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem0] with z hz
    have hgz_diff : DifferentiableAt ℂ g z := hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hcexp_deriv : HasDerivAt (fun w ↦ Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
      (Complex.hasDerivAt_exp (g z)).comp z hgz_diff.hasDerivAt
    have hev_z : (fun w ↦ Complex.exp (g w)) =ᶠ[𝓝 z] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hfg w hw
    have hfeq := hcexp_deriv.deriv.symm.trans hev_z.deriv_eq
    rw [hfg z hz, mul_comm] at hfeq
    exact hfeq
  have hg_an : AnalyticAt ℂ g 0 :=
    (hg.analyticOnNhd Metric.isOpen_ball) 0 hmem0
  have hf_an : AnalyticAt ℂ f 0 :=
    (hf.analyticOnNhd Metric.isOpen_ball) 0 hmem0
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      logBranchDerivRec (f 0) (fun j ↦ iteratedDeriv j f 0) n = iteratedDeriv n g 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero => exact absurd hn (by decide)
      | succ m =>
        have hderiv_mul : iteratedDeriv m (fun z ↦ deriv g z * f z) 0 =
            iteratedDeriv (m + 1) f 0 := by
          rw [hev_eq.iteratedDeriv_eq, ← iteratedDeriv_succ']
        have hleib : iteratedDeriv m (fun z ↦ deriv g z * f z) 0 =
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℂ) * iteratedDeriv (i + 1) g 0 * iteratedDeriv (m - i) f 0 := by
          have hcd_dg : ContDiffAt ℂ m (deriv g) 0 := hg_an.deriv.contDiffAt
          have hcd_f : ContDiffAt ℂ m f 0 := hf_an.contDiffAt
          rw [iteratedDeriv_fun_mul hcd_dg hcd_f]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← iteratedDeriv_succ']
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          iteratedDeriv_zero] at hleib
        have hshift : ∑ i ∈ Finset.range m,
            (m.choose i : ℂ) * iteratedDeriv (i + 1) g 0 * iteratedDeriv (m - i) f 0 =
            ∑ j ∈ Finset.Ico 1 (m + 1),
              (m.choose (j - 1) : ℂ) * iteratedDeriv j g 0 * iteratedDeriv (m + 1 - j) f 0 := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : 1 + i - 1 = i := by omega
          have h2 : m + 1 - (1 + i) = m - i := by omega
          have h3 : 1 + i = i + 1 := by omega
          rw [h1, h2, h3]
        have hrec_eq : ∑ j ∈ Finset.Ico 1 (m + 1),
            (m.choose (j - 1) : ℂ) * logBranchDerivRec (f 0) (fun j ↦ iteratedDeriv j f 0) j *
              iteratedDeriv (m + 1 - j) f 0 =
            ∑ j ∈ Finset.Ico 1 (m + 1),
              (m.choose (j - 1) : ℂ) * iteratedDeriv j g 0 * iteratedDeriv (m + 1 - j) f 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_bounds := Finset.mem_Ico.mp hj
          rw [ih j hj_bounds.2 hj_bounds.1]
        rw [logBranchDerivRec_def _ _ (by omega), Nat.add_sub_cancel, hrec_eq, ← hshift,
          ← hderiv_mul, hleib, add_sub_cancel_left, mul_comm (iteratedDeriv (m + 1) g 0) (f 0),
          inv_mul_cancel_left₀ hf0]
  exact hstrong s hs

/-- Polynomial specialization of `logBranchDerivRec_eq_iteratedDeriv`. -/
theorem logBranchDerivRec_poly_eq_iteratedDeriv {p : Polynomial ℂ} {β : ℝ} (hβ : 0 < β)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 β))
    (hgp : ∀ z ∈ Metric.ball 0 β, Complex.exp (g z) = p.eval z)
    {s : ℕ} (hs : 1 ≤ s) :
    logBranchDerivRec (p.eval 0) (fun j ↦ iteratedDeriv j (fun z ↦ p.eval z) 0) s =
      iteratedDeriv s g 0 :=
  logBranchDerivRec_eq_iteratedDeriv hβ p.differentiable.differentiableOn hg hgp hs

/-- Number of scalar multiplications executed at step `s` of the memoized Leibniz recurrence
`logBranchDerivRec` (`2` per summand `j ∈ Finset.Ico 1 s` plus `1` outer multiplication). -/
def logBranchDerivStepMulCount (s : ℕ) : ℕ :=
  if s = 0 then 0 else 2 * (Finset.Ico 1 s).card + 1

/-- Definitional formula for `logBranchDerivStepMulCount`. -/
theorem logBranchDerivStepMulCount_def (s : ℕ) :
    logBranchDerivStepMulCount s = if s = 0 then 0 else 2 * (Finset.Ico 1 s).card + 1 := by
  rfl

@[simp]
theorem logBranchDerivStepMulCount_zero : logBranchDerivStepMulCount 0 = 0 := by
  rfl

@[simp]
theorem logBranchDerivStepMulCount_of_pos {s : ℕ} (hs : 1 ≤ s) :
    logBranchDerivStepMulCount s = 2 * (s - 1) + 1 := by
  rw [logBranchDerivStepMulCount_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
    Nat.card_Ico]

/-- Exact scalar multiplication count across steps `s = 1, ..., k` of the Leibniz recurrence. -/
theorem logBranchDerivRec_cost_eq (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, logBranchDerivStepMulCount s = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) from rfl,
      Finset.sum_Ico_succ_top (by omega), show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from rfl,
      ih, logBranchDerivStepMulCount_of_pos (by omega), show m + 1 - 1 = m by omega]
    ring

/-- The memoized Leibniz recurrence computes `g^{(1)}(0), ..., g^{(k)}(0)` using at most `k^2`
scalar multiplications. -/
theorem logBranchDerivRec_cost_le (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, logBranchDerivStepMulCount s ≤ k ^ 2 :=
  (logBranchDerivRec_cost_eq k).le

/-- The `j`-th iterated derivative of `fun z ↦ p.eval z` at `0` equals `j ! * p.coeff j`. -/
theorem poly_iteratedDeriv_eval_zero (p : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j (fun z ↦ p.eval z) 0 = (j ! : ℂ) * p.coeff j := by
  have hiter : ∀ k : ℕ, ∀ q : Polynomial ℂ,
      iteratedDeriv k (fun z ↦ q.eval z) = fun z ↦ (Polynomial.derivative^[k] q).eval z := by
    intro k
    induction k with
    | zero => intro q; rfl
    | succ m ih =>
      intro q
      ext z
      rw [iteratedDeriv_succ, ih q, Function.iterate_succ_apply', Polynomial.deriv]
  rw [hiter j p]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

end LeibnizRecursion

end Papers.arxiv_2406_04179
