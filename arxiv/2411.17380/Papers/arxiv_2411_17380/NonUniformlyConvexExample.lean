module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov and Feng Shao,
"Fekete's lemma in Banach spaces", arXiv:2411.17380 (v1), https://arxiv.org/abs/2411.17380v1.
Original paper copyright (c) 2024 Aleksei Kulikov and Feng Shao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_17380.NecessarySufficient
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Non-Uniformly Convex Banach Space Satisfying Fekete's Lemma

Formalization of Dongyi Wei's counterexample in Section 4
(`main.tex`, lines 366–382) of Aleksei Kulikov and Feng Shao,
*Fekete's lemma in Banach spaces* (`arXiv:2411.17380v1`, <https://arxiv.org/abs/2411.17380v1>):
* Two-dimensional `ℓ^{k+2}` block spaces (`WeiBlockSpace`, `strictConvexSpace_weiBlockSpace`,
  `uniformConvexSpace_weiBlockSpace`, `norm_weiBlockSpace_le_sqrt`,
  `inv_sqrt_two_mul_sqrt_le_norm_weiBlockSpace`).
* The `ℓ²`-sum Banach space `NonUniformlyConvexFeketeSpace` (`weiBlock`, `weiBlockNormSeq`),
  failure of uniform convexity (`weiNonUniformSeqV`, `weiNonUniformSeqW`,
  `not_uniformConvexSpace_nonUniformlyConvexFeketeSpace`), and Fekete's lemma
  (`exists_tendsto_inv_smul_nonUniformlyConvexFeketeSpace`,
  `nonUniformly_convex_banach_space_fekete_holds`).

## Formalization Notes

None.
-/

public section

open Filter NormedSpace Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_17380

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2

/-! ### 1. Two-dimensional `ℓ^{k+2}` block spaces and Euclidean norm equivalence -/

/-- Exponent `k + 2 ≥ 1` in `ℝ≥0∞` for the `k`-th block space. -/
instance fact_one_le_weiBlock_p (k : ℕ) : Fact ((1 : ℝ≥0∞) ≤ ((k + 2 : ℕ) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast (by omega : 1 ≤ k + 2)⟩

/-- The `k`-th two-dimensional `ℓ^{k+2}` block space `(ℝ², ‖·‖_{k+2})`. -/
abbrev WeiBlockSpace (k : ℕ) : Type := PiLp ((k + 2 : ℕ) : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)

private lemma norm_weiBlockSpace_pow (k : ℕ) (x : WeiBlockSpace k) :
    ‖x‖ ^ (k + 2) = |x 0| ^ (k + 2) + |x 1| ^ (k + 2) := by
  have hr : (((k + 2 : ℕ) : ℝ≥0∞)).toReal = (k + 2 : ℕ) := ENNReal.toReal_natCast (k + 2)
  have hp : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  rw [PiLp.norm_eq_sum (p := ((k + 2 : ℕ) : ℝ≥0∞)) (by rw [hr]; exact hp) x]
  simp only [hr, Real.norm_eq_abs, Real.rpow_natCast, Fin.sum_univ_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne',
    Real.rpow_one]

private lemma norm_weiBlockSpace_eq_of_pow {k : ℕ} (x : WeiBlockSpace k) {r : ℝ}
    (hr : 0 ≤ r) (hpow : ‖x‖ ^ (k + 2) = r ^ (k + 2)) : ‖x‖ = r :=
  le_antisymm (by by_contra! h; linarith [pow_lt_pow_left₀ h hr (by omega : k + 2 ≠ 0)])
    (by by_contra! h; linarith [pow_lt_pow_left₀ h (norm_nonneg x) (by omega : k + 2 ≠ 0)])

private lemma midpoint_pow_le_and_lt :
    ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      ((x + y) / 2) ^ (m + 2) ≤ (x ^ (m + 2) + y ^ (m + 2)) / 2 ∧
        (x ≠ y → ((x + y) / 2) ^ (m + 2) < (x ^ (m + 2) + y ^ (m + 2)) / 2)
  | 0, x, y, _, _ => ⟨by nlinarith [sq_nonneg (x - y)],
      fun hne ↦ by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]⟩
  | m + 1, x, y, hx, hy => by
    obtain ⟨ih_le, ih_lt⟩ := midpoint_pow_le_and_lt m hx hy
    have hmono : 0 ≤ (x - y) * (x ^ (m + 2) - y ^ (m + 2)) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy (m + 2)))
      · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx (m + 2)))
    have hstep : ((x + y) / 2) * ((x ^ (m + 2) + y ^ (m + 2)) / 2) ≤
        (x ^ (m + 3) + y ^ (m + 3)) / 2 := by
      linarith [show (x ^ (m + 3) + y ^ (m + 3)) / 2 - ((x + y) / 2) *
        ((x ^ (m + 2) + y ^ (m + 2)) / 2) = ((x - y) * (x ^ (m + 2) - y ^ (m + 2))) / 4 by ring]
    refine ⟨by rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih_le (by linarith)).trans hstep,
      fun hne ↦ ?_⟩
    rw [pow_succ']; exact (mul_lt_mul_of_pos_left (ih_lt hne) (by
      rcases eq_or_lt_of_le hx with rfl | _; · linarith [lt_of_le_of_ne hy hne]
      · linarith)).trans_le hstep

private lemma abs_midpoint_pow_le_and_lt (k : ℕ) (a b : ℝ) :
    |(a + b) / 2| ^ (k + 2) ≤ (|a| ^ (k + 2) + |b| ^ (k + 2)) / 2 ∧
      (a ≠ b → |(a + b) / 2| ^ (k + 2) < (|a| ^ (k + 2) + |b| ^ (k + 2)) / 2) := by
  obtain ⟨hle, hlt⟩ := midpoint_pow_le_and_lt k (abs_nonneg a) (abs_nonneg b)
  have hmid : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le a b) zero_le_two
  refine ⟨(pow_le_pow_left₀ (abs_nonneg _) hmid (k + 2)).trans hle, fun hne ↦ ?_⟩
  rcases eq_or_ne |a| |b| with heq | hne_abs
  · have hb : b = -a := by linarith [(abs_eq_abs.mp heq).resolve_left hne]
    have ha : a ≠ 0 := fun ha0 ↦ hne (by simp [hb, ha0])
    rw [hb, add_neg_cancel, zero_div, abs_zero, zero_pow (by omega), abs_neg]; positivity
  · exact (pow_le_pow_left₀ (abs_nonneg _) hmid (k + 2)).trans_lt (hlt hne_abs)

/-- Every two-dimensional `ℓ^{k+2}` block space is strictly convex. -/
instance strictConvexSpace_weiBlockSpace (k : ℕ) : StrictConvexSpace ℝ (WeiBlockSpace k) := by
  rw [strictConvexSpace_iff_unit_sphere_norm_add_lt_two]; intro u v huv hu hv
  have hc (i : Fin 2) : ((1 / 2 : ℝ) • (u + v)) i = (u i + v i) / 2 := by
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hmid_pow : ‖(1 / 2 : ℝ) • (u + v)‖ ^ (k + 2) < 1 := by
    rw [norm_weiBlockSpace_pow, hc 0, hc 1]
    have hu1 : |u 0| ^ (k + 2) + |u 1| ^ (k + 2) = 1 := by rw [← norm_weiBlockSpace_pow, hu]; simp
    have hv1 : |v 0| ^ (k + 2) + |v 1| ^ (k + 2) = 1 := by rw [← norm_weiBlockSpace_pow, hv]; simp
    by_cases h0 : u 0 = v 0
    · have h1 : u 1 ≠ v 1 := fun h1 ↦ huv (by ext i; fin_cases i <;> simp [h0, h1])
      linarith [(abs_midpoint_pow_le_and_lt k (u 0) (v 0)).1,
        (abs_midpoint_pow_le_and_lt k (u 1) (v 1)).2 h1]
    · linarith [(abs_midpoint_pow_le_and_lt k (u 0) (v 0)).2 h0,
        (abs_midpoint_pow_le_and_lt k (u 1) (v 1)).1]
  have hmid_lt : ‖(1 / 2 : ℝ) • (u + v)‖ < 1 := by
    by_contra! hge; linarith [one_le_pow₀ (n := k + 2) hge]
  rw [norm_smul, Real.norm_of_nonneg one_half_pos.le] at hmid_lt; linarith

/-- Every two-dimensional `ℓ^{k+2}` block space is uniformly convex. -/
instance uniformConvexSpace_weiBlockSpace (k : ℕ) : UniformConvexSpace (WeiBlockSpace k) :=
  (strictConvexSpace_iff_uniformConvexSpace_of_finiteDimensional).mp
    (strictConvexSpace_weiBlockSpace k)

/-- Upper Euclidean bound `‖(a, b)‖_{k+2} ≤ √(a² + b²)` for all `k : ℕ`. -/
theorem norm_weiBlockSpace_le_sqrt (k : ℕ) (a b : ℝ) :
    ‖(WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![a, b] : WeiBlockSpace k)‖ ≤
      Real.sqrt (a ^ 2 + b ^ 2) := by
  set x : WeiBlockSpace k := WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![a, b]
  set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2); have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hR_nn with hR0 | hRpos
  · have hsum0 : a ^ 2 + b ^ 2 = 0 := by rw [← hR_sq, ← hR0]; ring
    rw [show x = 0 by ext i; fin_cases i <;> simp [x] <;> nlinarith [sq_nonneg a, sq_nonneg b],
      norm_zero, ← hR0]
  · have hterm (c : ℝ) (hc : c ^ 2 ≤ R ^ 2) : (|c| / R) ^ (k + 2) ≤ (|c| / R) ^ 2 :=
      pow_le_pow_of_le_one (div_nonneg (abs_nonneg c) hR_nn) ((div_le_one hRpos).mpr (by
        rw [← abs_of_nonneg hR_nn]; exact sq_le_sq.mp hc)) (by omega : 2 ≤ k + 2)
    have h2 : (|a| / R) ^ 2 + (|b| / R) ^ 2 = 1 := by
      rw [div_pow, div_pow, sq_abs, sq_abs, ← add_div, hR_sq,
        div_self (by rw [← hR_sq]; exact pow_ne_zero 2 hRpos.ne')]
    have hx_pow : ‖x‖ ^ (k + 2) ≤ R ^ (k + 2) := by
      rw [norm_weiBlockSpace_pow]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, x]
      refine (div_le_one (pow_pos hRpos (k + 2))).mp ?_; rw [add_div, ← div_pow, ← div_pow]
      linarith [hterm a (by linarith [sq_nonneg b]), hterm b (by linarith [sq_nonneg a])]
    by_contra! hgt; linarith [pow_lt_pow_left₀ hgt hR_nn (by omega : k + 2 ≠ 0)]

/-- Lower Euclidean bound `(1 / √2) * √(a² + b²) ≤ ‖(a, b)‖_{k+2}` for all `k : ℕ`. -/
theorem inv_sqrt_two_mul_sqrt_le_norm_weiBlockSpace (k : ℕ) (a b : ℝ) :
    (1 / Real.sqrt 2) * Real.sqrt (a ^ 2 + b ^ 2) ≤
      ‖(WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![a, b] : WeiBlockSpace k)‖ := by
  set x : WeiBlockSpace k := WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![a, b]
  have hx_pow : ‖x‖ ^ (k + 2) = |a| ^ (k + 2) + |b| ^ (k + 2) := by
    rw [norm_weiBlockSpace_pow]; simp [x]
  have hcoord (c : ℝ) (hc : |c| ^ (k + 2) ≤ ‖x‖ ^ (k + 2)) : |c| ≤ ‖x‖ := by
    by_contra! hgt; linarith [pow_lt_pow_left₀ hgt (norm_nonneg x) (by omega : k + 2 ≠ 0)]
  have hsq : a ^ 2 + b ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [← sq_abs a, ← sq_abs b, mul_pow, Real.sq_sqrt zero_le_two]
    linarith [pow_le_pow_left₀ (abs_nonneg a)
        (hcoord a (by linarith [pow_nonneg (abs_nonneg b) (k + 2)])) 2,
      pow_le_pow_left₀ (abs_nonneg b)
        (hcoord b (by linarith [pow_nonneg (abs_nonneg a) (k + 2)])) 2]
  rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)))

/-! ### 2. The `ℓ²`-sum Banach space `NonUniformlyConvexFeketeSpace` -/

/-- The `k`-th two-coordinate block `(x_{2k}, x_{2k+1}) ∈ WeiBlockSpace k` of `x ∈ ℓ²(ℕ)`. -/
@[expose] def weiBlock (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : WeiBlockSpace k :=
  WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![x (2 * k), x (2 * k + 1)]

/-- Definitional equality expanding `weiBlock`. -/
theorem weiBlock_def (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k x = WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![x (2 * k), x (2 * k + 1)] := rfl

@[simp, grind =] theorem weiBlock_apply_zero (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k x 0 = x (2 * k) := rfl
@[simp, grind =] theorem weiBlock_apply_one (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k x 1 = x (2 * k + 1) := rfl
@[simp] theorem weiBlock_zero (k : ℕ) : weiBlock k 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem weiBlock_add (k : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k (x + y) = weiBlock k x + weiBlock k y := by ext i; fin_cases i <;> simp
@[simp] theorem weiBlock_neg (k : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k (-x) = -weiBlock k x := by ext i; fin_cases i <;> simp
@[simp] theorem weiBlock_sub (k : ℕ) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k (x - y) = weiBlock k x - weiBlock k y := by ext i; fin_cases i <;> simp
@[simp] theorem weiBlock_smul (k : ℕ) (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weiBlock k (c • x) = c • weiBlock k x := by ext i; fin_cases i <;> simp

private lemma memℓp_two_iff_summable (f : ℕ → ℝ) : Memℓp f 2 ↔ Summable (fun n : ℕ ↦ f n ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp [sq_abs]
private lemma norm_weiBlock_sq_bounds (k : ℕ) (x : L2Seq) :
    (1 / 2 : ℝ) * (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) ≤ ‖weiBlock k x‖ ^ 2 ∧
      ‖weiBlock k x‖ ^ 2 ≤ x (2 * k) ^ 2 + x (2 * k + 1) ^ 2 :=
  ⟨(by rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)] :
      (1 / 2 : ℝ) * (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) =
        ((1 / Real.sqrt 2) * Real.sqrt (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2)) ^ 2) ▸
      pow_le_pow_left₀ (by positivity)
        (inv_sqrt_two_mul_sqrt_le_norm_weiBlockSpace k (x (2 * k)) (x (2 * k + 1))) 2,
   (pow_le_pow_left₀ (norm_nonneg _)
     (norm_weiBlockSpace_le_sqrt k (x (2 * k)) (x (2 * k + 1))) 2).trans_eq
     (Real.sq_sqrt (by positivity))⟩
private lemma summable_lp_two_sq (x : L2Seq) : Summable (fun n : ℕ ↦ x n ^ 2) :=
  (memℓp_two_iff_summable x).mp (lp.memℓp x)
private lemma lp_two_norm_sq (x : L2Seq) : ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp x
  simpa [Real.rpow_two, sq_abs] using h
private lemma summable_pair_sq (x : L2Seq) :
    Summable (fun k : ℕ ↦ x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) :=
  ((summable_lp_two_sq x).comp_injective (mul_right_injective₀ two_ne_zero)).add
    ((summable_lp_two_sq x).comp_injective (fun _ _ h ↦ by omega))
private lemma tsum_pair_sq_eq_norm_sq (x : L2Seq) :
    ∑' k : ℕ, (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) = ‖x‖ ^ 2 := by
  rw [lp_two_norm_sq]
  have hlim_all := (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sq_nonneg (x n)) _).mp
    (summable_lp_two_sq x).hasSum
  have hlim_pair := (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ by positivity : ∀ k : ℕ, 0 ≤ x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) _).mp
    (summable_pair_sq x).hasSum
  have hsub : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), x n ^ 2)
      atTop (𝓝 (∑' n : ℕ, x n ^ 2)) :=
    hlim_all.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have heq : ∀ M : ℕ, ∑ k ∈ Finset.range M, (x (2 * k) ^ 2 + x (2 * k + 1) ^ 2) =
      ∑ n ∈ Finset.range (2 * M), x n ^ 2 := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  exact tendsto_nhds_unique (hlim_pair.congr heq) hsub
private lemma summable_norm_weiBlock_sq (x : L2Seq) : Summable (fun k : ℕ ↦ ‖weiBlock k x‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ (norm_weiBlock_sq_bounds k x).2)
    (summable_pair_sq x)

/-- Sequence of block norms `k ↦ ‖(x_{2k}, x_{2k+1})‖_{k+2}` as an element of `ℓ²(ℕ)`. -/
@[expose] noncomputable def weiBlockNormSeq (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ ‖weiBlock k x‖, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    have hx : Summable (fun n : ℕ ↦ x n ^ 2) := by
      simpa [sq_abs] using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have h2 : ∀ y : ℝ, |y| ^ (2 : ℝ≥0∞).toReal = y ^ 2 := fun y ↦ by norm_num [sq_abs]
    simp_rw [Real.norm_eq_abs, h2]
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg ‖weiBlock k x‖) (fun k ↦ ?_)
      ((hx.comp_injective (mul_right_injective₀ two_ne_zero)).add
        (hx.comp_injective (show Function.Injective (fun m : ℕ ↦ 2 * m + 1) from
          fun _ _ h ↦ by dsimp only at h; omega)))
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_weiBlockSpace_le_sqrt k (x (2 * k)) (x (2 * k + 1))) 2).trans_eq
      (Real.sq_sqrt (add_nonneg (sq_nonneg (x (2 * k))) (sq_nonneg (x (2 * k + 1))))))⟩

@[simp, grind =] theorem weiBlockNormSeq_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    weiBlockNormSeq x k = ‖weiBlock k x‖ := rfl

private lemma norm_weiBlockNormSeq_sq (x : L2Seq) :
    ‖weiBlockNormSeq x‖ ^ 2 = ∑' k : ℕ, ‖weiBlock k x‖ ^ 2 := by
  rw [lp_two_norm_sq]; simp only [weiBlockNormSeq_apply]
private lemma norm_weiBlockNormSeq_equiv (x : L2Seq) :
    (1 / Real.sqrt 2) * ‖x‖ ≤ ‖weiBlockNormSeq x‖ ∧ ‖weiBlockNormSeq x‖ ≤ ‖x‖ :=
  ⟨le_of_sq_le_sq (by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, norm_weiBlockNormSeq_sq,
        ← tsum_pair_sq_eq_norm_sq, ← (summable_pair_sq x).tsum_mul_left]
      exact ((summable_pair_sq x).mul_left (1 / 2 : ℝ)).tsum_le_tsum
        (fun k ↦ (norm_weiBlock_sq_bounds k x).1) (summable_norm_weiBlock_sq x)) (norm_nonneg _),
   le_of_sq_le_sq (by
      rw [norm_weiBlockNormSeq_sq, ← tsum_pair_sq_eq_norm_sq]
      exact (summable_norm_weiBlock_sq x).tsum_le_tsum (fun k ↦ (norm_weiBlock_sq_bounds k x).2)
        (summable_pair_sq x)) (norm_nonneg x)⟩

/-- Subadditivity of `weiBlockNormSeq` in `ℓ²(ℕ)`. -/
theorem norm_weiBlockNormSeq_add_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖weiBlockNormSeq (x + y)‖ ≤ ‖weiBlockNormSeq x + weiBlockNormSeq y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [norm_weiBlockNormSeq_sq, lp_two_norm_sq]
  refine (summable_norm_weiBlock_sq (x + y)).tsum_le_tsum (fun k ↦ ?_)
    (summable_lp_two_sq (weiBlockNormSeq x + weiBlockNormSeq y))
  simp only [weiBlockNormSeq_apply, lp.coeFn_add, Pi.add_apply, weiBlock_add]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- Dongyi Wei's Banach space: `ℓ²(ℕ)` equipped with the `ℓ²`-sum norm of the two-dimensional
`ℓ^{k+2}` block norms `‖x‖ = (∑_{k=0}^∞ ‖(x_{2k}, x_{2k+1})‖_{k+2}²)^{1/2}`. -/
@[ext]
structure NonUniformlyConvexFeketeSpace where
  /-- Underlying `ℓ²(ℕ)` sequence. -/
  toL2 : lp (fun _ : ℕ ↦ ℝ) 2

noncomputable instance : AddCommGroup NonUniformlyConvexFeketeSpace where
  zero := ⟨0⟩; add x y := ⟨x.toL2 + y.toL2⟩; neg x := ⟨-x.toL2⟩; sub x y := ⟨x.toL2 - y.toL2⟩
  nsmul n x := ⟨n • x.toL2⟩; zsmul z x := ⟨z • x.toL2⟩
  add_assoc _ _ _ := NonUniformlyConvexFeketeSpace.ext (add_assoc _ _ _)
  zero_add _ := NonUniformlyConvexFeketeSpace.ext (zero_add _)
  add_zero _ := NonUniformlyConvexFeketeSpace.ext (add_zero _)
  nsmul_zero _ := NonUniformlyConvexFeketeSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := NonUniformlyConvexFeketeSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := NonUniformlyConvexFeketeSpace.ext (zero_zsmul _)
  zsmul_succ' n a := NonUniformlyConvexFeketeSpace.ext (SubNegMonoid.zsmul_succ' n a.toL2)
  zsmul_neg' n a := NonUniformlyConvexFeketeSpace.ext (SubNegMonoid.zsmul_neg' n a.toL2)
  neg_add_cancel _ := NonUniformlyConvexFeketeSpace.ext (neg_add_cancel _)
  add_comm _ _ := NonUniformlyConvexFeketeSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := NonUniformlyConvexFeketeSpace.ext (sub_eq_add_neg _ _)

noncomputable instance : Module ℝ NonUniformlyConvexFeketeSpace where
  smul c x := ⟨c • x.toL2⟩
  one_smul _ := NonUniformlyConvexFeketeSpace.ext (one_smul ℝ _)
  mul_smul c d _ := NonUniformlyConvexFeketeSpace.ext (mul_smul c d _)
  smul_zero c := NonUniformlyConvexFeketeSpace.ext (smul_zero c)
  smul_add c _ _ := NonUniformlyConvexFeketeSpace.ext (smul_add c _ _)
  add_smul c d _ := NonUniformlyConvexFeketeSpace.ext (add_smul c d _)
  zero_smul _ := NonUniformlyConvexFeketeSpace.ext (zero_smul ℝ _)

@[simp] theorem zero_toL2 : (0 : NonUniformlyConvexFeketeSpace).toL2 = 0 := rfl
@[simp] theorem add_toL2 (x y : NonUniformlyConvexFeketeSpace) :
    (x + y).toL2 = x.toL2 + y.toL2 := rfl
@[simp] theorem neg_toL2 (x : NonUniformlyConvexFeketeSpace) : (-x).toL2 = -x.toL2 := rfl
@[simp] theorem sub_toL2 (x y : NonUniformlyConvexFeketeSpace) :
    (x - y).toL2 = x.toL2 - y.toL2 := rfl
@[simp] theorem smul_toL2 (c : ℝ) (x : NonUniformlyConvexFeketeSpace) :
    (c • x).toL2 = c • x.toL2 := rfl

noncomputable instance : NormedAddCommGroup NonUniformlyConvexFeketeSpace :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖weiBlockNormSeq x.toL2‖
      map_zero' := by rw [show weiBlockNormSeq (0 : NonUniformlyConvexFeketeSpace).toL2 = 0 by
        ext k; simp, norm_zero]
      add_le' := fun x y ↦ (norm_weiBlockNormSeq_add_le x.toL2 y.toL2).trans (norm_add_le _ _)
      neg' := fun x ↦ by congr 1; ext k; simp
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [norm_eq_zero] at hx; ext n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact congr_arg (fun v : WeiBlockSpace k ↦ v 0)
            (norm_eq_zero.mp (congr_fun (lp.ext_iff.mp hx) k))
        · exact congr_arg (fun v : WeiBlockSpace k ↦ v 1)
            (norm_eq_zero.mp (congr_fun (lp.ext_iff.mp hx) k)) }

/-- Definitional expansion of the norm on `NonUniformlyConvexFeketeSpace`. -/
theorem norm_nonUniformlyConvexFeketeSpace_def (x : NonUniformlyConvexFeketeSpace) :
    ‖x‖ = ‖weiBlockNormSeq x.toL2‖ := rfl

noncomputable instance : NormedSpace ℝ NonUniformlyConvexFeketeSpace :=
  { instModuleRealNonUniformlyConvexFeketeSpace with
    norm_smul_le := fun c x ↦ le_of_eq (by
      have hs : weiBlockNormSeq (c • x.toL2) = |c| • weiBlockNormSeq x.toL2 := by
        ext k; simp [norm_smul]
      rw [norm_nonUniformlyConvexFeketeSpace_def, smul_toL2, hs, norm_smul, Real.norm_eq_abs,
        abs_abs, Real.norm_eq_abs, norm_nonUniformlyConvexFeketeSpace_def]) }

/-- `NonUniformlyConvexFeketeSpace` is complete (a Banach space). -/
instance completeSpace_nonUniformlyConvexFeketeSpace :
    CompleteSpace NonUniformlyConvexFeketeSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu2 : CauchySeq (fun n : ℕ ↦ (u n).toL2) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / Real.sqrt 2) * ε) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hd : ‖weiBlockNormSeq (u n - u m).toL2‖ < (1 / Real.sqrt 2) * ε := by
      simpa [dist_eq_norm, norm_nonUniformlyConvexFeketeSpace_def] using hN n hn m hm
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left
      ((norm_weiBlockNormSeq_equiv ((u n).toL2 - (u m).toL2)).1.trans_lt hd) (by positivity)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu2
  refine ⟨⟨y⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy ε hε; exact ⟨N, fun n hn ↦ by
    rw [dist_eq_norm, norm_nonUniformlyConvexFeketeSpace_def, sub_toL2]
    exact (norm_weiBlockNormSeq_equiv _).2.trans_lt (by simpa [dist_eq_norm] using hN n hn)⟩

/-! ### 3. Failure of uniform convexity in `NonUniformlyConvexFeketeSpace` -/

/-- First sequence `v_n = 2^{-1/(n+2)} (e_{2n} + e_{2n+1})` witnessing failure of uniform
convexity in `NonUniformlyConvexFeketeSpace`. -/
noncomputable def weiNonUniformSeqV (n : ℕ) : NonUniformlyConvexFeketeSpace :=
  ⟨(2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) • (lp.single 2 (2 * n) 1 + lp.single 2 (2 * n + 1) 1)⟩

/-- Second sequence `w_n = 2^{-1/(n+2)} (e_{2n} - e_{2n+1})` witnessing failure of uniform
convexity in `NonUniformlyConvexFeketeSpace`. -/
noncomputable def weiNonUniformSeqW (n : ℕ) : NonUniformlyConvexFeketeSpace :=
  ⟨(2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) • (lp.single 2 (2 * n) 1 - lp.single 2 (2 * n + 1) 1)⟩

private lemma norm_weiBlock_single_coord (n : ℕ) (a b : ℝ) :
    ‖weiBlockNormSeq (a • lp.single 2 (2 * n) 1 + b • lp.single 2 (2 * n + 1) 1)‖ =
      ‖(WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞) ![a, b] : WeiBlockSpace n)‖ := by
  set z : L2Seq := a • lp.single 2 (2 * n) 1 + b • lp.single 2 (2 * n + 1) 1
  have hz (m : ℕ) : z m = (if m = 2 * n then a else 0) + (if m = 2 * n + 1 then b else 0) := by
    dsimp only [z]; rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
    change a * (lp.single 2 (2 * n) (1 : ℝ) : L2Seq) m +
      b * (lp.single 2 (2 * n + 1) (1 : ℝ) : L2Seq) m = _
    simp [lp.single_apply, Pi.single_apply]
  have hbn : weiBlock n z = WithLp.toLp ((n + 2 : ℕ) : ℝ≥0∞) ![a, b] := by
    ext i; fin_cases i <;> simp [weiBlock, hz]
  have hseq : weiBlockNormSeq z = lp.single 2 n ‖weiBlock n z‖ := by
    ext k; by_cases hkn : k = n
    · subst hkn; simp [lp.single_apply]
    · have h0 : weiBlock k z = 0 := by
        ext i; fin_cases i
        · simp [weiBlock, hz, show 2 * k ≠ 2 * n by omega, show 2 * k ≠ 2 * n + 1 by omega]
        · simp [weiBlock, hz, show 2 * k + 1 ≠ 2 * n by omega, hkn]
      rw [weiBlockNormSeq_apply, h0, norm_zero, lp.single_apply, Pi.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hkn h).elim)]
  rw [hseq, lp.norm_single (by norm_num) n, norm_norm, hbn]

private lemma norm_weiNonUniformSeq_aux (n : ℕ) (s : ℝ) (hs : |s| = 1) :
    ‖(⟨(2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) •
      (lp.single 2 (2 * n) 1 + s • lp.single 2 (2 * n + 1) 1)⟩ :
      NonUniformlyConvexFeketeSpace)‖ = 1 := by
  set c : ℝ := (2 : ℝ) ^ (-(1 / ((n : ℝ) + 2)))
  rw [norm_nonUniformlyConvexFeketeSpace_def, show c • (lp.single 2 (2 * n) 1 +
    s • lp.single 2 (2 * n + 1) 1) = c • lp.single 2 (2 * n) 1 +
    (c * s) • lp.single 2 (2 * n + 1) 1 by rw [smul_add, smul_smul], norm_weiBlock_single_coord]
  refine norm_weiBlockSpace_eq_of_pow _ zero_le_one ?_; rw [norm_weiBlockSpace_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, hs,
    mul_one]
  have hpow : c ^ (n + 2) = 1 / 2 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_add,
      Nat.cast_ofNat, neg_mul, one_div_mul_cancel (by positivity : (n : ℝ) + 2 ≠ 0),
      Real.rpow_neg_one]; norm_num
  rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _), hpow]; norm_num

/-- Each vector `weiNonUniformSeqV n` has unit norm `1`. -/
theorem norm_weiNonUniformSeqV (n : ℕ) : ‖weiNonUniformSeqV n‖ = 1 := by
  simpa [weiNonUniformSeqV] using norm_weiNonUniformSeq_aux n 1 abs_one

/-- Each vector `weiNonUniformSeqW n` has unit norm `1`. -/
theorem norm_weiNonUniformSeqW (n : ℕ) : ‖weiNonUniformSeqW n‖ = 1 := by
  simpa [weiNonUniformSeqW, sub_eq_add_neg] using norm_weiNonUniformSeq_aux n (-1) (by simp)

private lemma norm_weiNonUniformSeqV_sub_or_add (n : ℕ) :
    ‖weiNonUniformSeqV n - weiNonUniformSeqW n‖ = 2 * (2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) ∧
      ‖weiNonUniformSeqV n + weiNonUniformSeqW n‖ = 2 * (2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) := by
  set c : ℝ := (2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))); have hc : 0 ≤ 2 * c := by positivity
  refine ⟨?_, ?_⟩
  · rw [show weiNonUniformSeqV n - weiNonUniformSeqW n =
      ⟨(0 : ℝ) • lp.single 2 (2 * n) 1 + (2 * c) • lp.single 2 (2 * n + 1) 1⟩ by
        ext m; change c * _ - c * _ = _; simp [lp.single_apply]; ring,
      norm_nonUniformlyConvexFeketeSpace_def, norm_weiBlock_single_coord]
    refine norm_weiBlockSpace_eq_of_pow _ hc ?_
    rw [norm_weiBlockSpace_pow]; simp [abs_of_nonneg hc]
  · rw [show weiNonUniformSeqV n + weiNonUniformSeqW n =
      ⟨(2 * c) • lp.single 2 (2 * n) 1 + (0 : ℝ) • lp.single 2 (2 * n + 1) 1⟩ by
        ext m; change c * _ + c * _ = _; simp [lp.single_apply]; ring,
      norm_nonUniformlyConvexFeketeSpace_def, norm_weiBlock_single_coord]
    refine norm_weiBlockSpace_eq_of_pow _ hc ?_
    rw [norm_weiBlockSpace_pow]; simp [abs_of_nonneg hc]

/-- The difference `weiNonUniformSeqV n - weiNonUniformSeqW n` stays bounded away from `0`
by `1`. -/
theorem one_le_norm_weiNonUniformSeqV_sub_weiNonUniformSeqW (n : ℕ) :
    1 ≤ ‖weiNonUniformSeqV n - weiNonUniformSeqW n‖ := by
  rw [(norm_weiNonUniformSeqV_sub_or_add n).1, show (2 : ℝ) * (2 : ℝ) ^ (-(1 / ((n : ℝ) + 2))) =
    (2 : ℝ) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) by
      conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two]; congr 1
      field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring]
  exact Real.one_le_rpow one_le_two (by positivity)

/-- The sum norm `‖weiNonUniformSeqV n + weiNonUniformSeqW n‖` converges to `2`. -/
theorem tendsto_norm_weiNonUniformSeqV_add_weiNonUniformSeqW :
    Filter.Tendsto (fun n : ℕ ↦ ‖weiNonUniformSeqV n + weiNonUniformSeqW n‖)
      Filter.atTop (𝓝 2) := by
  simp_rw [fun n ↦ (norm_weiNonUniformSeqV_sub_or_add n).2]
  have hinv : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).neg
  simpa using ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.tendsto.comp
    hinv).const_mul 2

/-- `NonUniformlyConvexFeketeSpace` is not uniformly convex. -/
theorem not_uniformConvexSpace_nonUniformlyConvexFeketeSpace :
    ¬ UniformConvexSpace NonUniformlyConvexFeketeSpace := by
  intro hUC; obtain ⟨δ, hδ, hunif⟩ := uniformConvexSpace_iff_unit_sphere.mp hUC 1 zero_lt_one
  linarith [le_of_tendsto' tendsto_norm_weiNonUniformSeqV_add_weiNonUniformSeqW fun n ↦
    hunif (weiNonUniformSeqV n) (weiNonUniformSeqW n) (norm_weiNonUniformSeqV n)
      (norm_weiNonUniformSeqW n) (one_le_norm_weiNonUniformSeqV_sub_weiNonUniformSeqW n)]

/-! ### 4. Fekete's lemma holds in `NonUniformlyConvexFeketeSpace` -/

private abbrev IsSubaddSeq (v : ℕ → NonUniformlyConvexFeketeSpace) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖

private lemma tendsto_lp_two_apply {f : ℕ → L2Seq} {W : L2Seq}
    (hf : Tendsto f atTop (𝓝 W)) (k : ℕ) : Tendsto (fun n : ℕ ↦ f n k) atTop (𝓝 (W k)) := by
  rw [Metric.tendsto_atTop] at hf ⊢; intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact (lp.norm_apply_le_norm two_ne_zero (f n - W) k).trans_lt
    (by simpa [dist_eq_norm] using hN n hn)
private lemma tendsto_norm_div_nat {f : ℕ → L2Seq} {W : L2Seq}
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • f n) atTop (𝓝 W)) :
    Tendsto (fun n : ℕ ↦ ‖f n‖ / (n : ℝ)) atTop (𝓝 ‖W‖) :=
  hf.norm.congr fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]
private lemma tendsto_norm_weiBlock_div_nat {v : ℕ → NonUniformlyConvexFeketeSpace} {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ‖weiBlock k (v n).toL2‖ / (n : ℝ)) atTop (𝓝 (W k)) :=
  (tendsto_lp_two_apply hW k).congr fun n ↦ by simp [inv_mul_eq_div]
private lemma subadditive_weiBlockNormSeq {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : IsSubaddSeq v) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ‖weiBlockNormSeq (v (n + m)).toL2‖ ≤ ‖weiBlockNormSeq ((v n).toL2 + (v m).toL2)‖ := by
  simpa only [norm_nonUniformlyConvexFeketeSpace_def, add_toL2] using hv n m hn hm
private lemma block_energy_gap_le (k : ℕ) (x y : L2Seq) :
    (‖weiBlock k x‖ + ‖weiBlock k y‖) ^ 2 - ‖weiBlock k (x + y)‖ ^ 2 ≤
      ‖weiBlockNormSeq x + weiBlockNormSeq y‖ ^ 2 - ‖weiBlockNormSeq (x + y)‖ ^ 2 := by
  let wx := weiBlockNormSeq x; let wy := weiBlockNormSeq y
  have hs1 := summable_lp_two_sq (wx + wy); have hs2 := summable_norm_weiBlock_sq (x + y)
  have hk := (hs1.sub hs2).le_tsum k fun l _ ↦ sub_nonneg.mpr <| by
    simp only [wx, wy, weiBlockNormSeq_apply, lp.coeFn_add, Pi.add_apply, weiBlock_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  rw [hs1.tsum_sub hs2, ← lp_two_norm_sq, ← norm_weiBlockNormSeq_sq] at hk
  simpa only [wx, wy, weiBlockNormSeq_apply, lp.coeFn_add, Pi.add_apply] using hk

private lemma eventual_block_norm_sq_gap {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : IsSubaddSeq v) {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W))
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → N ≤ m →
      (‖weiBlock k (v n).toL2‖ + ‖weiBlock k (v m).toL2‖) ^ 2 -
        ‖weiBlock k (v n + v m).toL2‖ ^ 2 ≤ τ * ((n + m : ℕ) : ℝ) ^ 2 := by
  let w : ℕ → L2Seq := fun n ↦ weiBlockNormSeq (v n).toL2
  set η : ℝ := min (‖W‖ + 1) (τ / (4 * (‖W‖ + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hW η hη
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_norm_div_nat hW).eventually (Ioi_mem_nhds (sub_lt_self ‖W‖ hη)))
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun n m hn hm ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn; have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hnmp : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
  have hup : ‖w n + w m‖ ≤ (‖W‖ + η) * ((n + m : ℕ) : ℝ) := by
    rw [show w n + w m = (n : ℝ) • ((n : ℝ)⁻¹ • w n - W) + (m : ℝ) • ((m : ℝ)⁻¹ • w m - W) +
      ((n + m : ℕ) : ℝ) • W by rw [smul_sub, smul_sub, smul_inv_smul₀ hnp.ne',
        smul_inv_smul₀ hmp.ne']; push_cast; rw [add_smul]; abel]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hnp.le,
      Real.norm_of_nonneg hmp.le, Real.norm_of_nonneg hnmp.le]
    have hwn : ‖(n : ℝ)⁻¹ • w n - W‖ ≤ η := by
      simpa [dist_eq_norm] using (hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))).le
    have hwm : ‖(m : ℝ)⁻¹ • w m - W‖ ≤ η := by
      simpa [dist_eq_norm] using (hN₁ m ((le_max_left _ _).trans ((le_max_left _ _).trans hm))).le
    exact (by gcongr : (n : ℝ) * ‖(n : ℝ)⁻¹ • w n - W‖ + (m : ℝ) * ‖(m : ℝ)⁻¹ • w m - W‖ +
      ((n + m : ℕ) : ℝ) * ‖W‖ ≤ (n : ℝ) * η + (m : ℝ) * η + ((n + m : ℕ) : ℝ) * ‖W‖).trans_eq
      (by push_cast; ring)
  have hlo : max 0 (‖W‖ - η) * ((n + m : ℕ) : ℝ) ≤ ‖w (n + m)‖ := by
    rw [max_mul_of_nonneg _ _ hnmp.le, zero_mul]
    exact max_le (norm_nonneg _) (((lt_div_iff₀ hnmp).mp (hN₂ (n + m)
      ((le_max_right _ _).trans ((le_max_left _ _).trans (hn.trans (Nat.le_add_right n m)))))).le)
  have h3 : (‖W‖ + η) ^ 2 - (max 0 (‖W‖ - η)) ^ 2 ≤ τ := by
    have hη_b : 4 * (‖W‖ + 1) * η ≤ τ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [(by positivity : (0 : ℝ) < 4 * (‖W‖ + 1)).ne'])
    have := (min_le_left _ _ : η ≤ ‖W‖ + 1); rcases le_total ‖W‖ η with hleW | hgeW
    · rw [max_eq_left (sub_nonpos.mpr hleW)]; nlinarith [norm_nonneg W]
    · rw [max_eq_right (sub_nonneg.mpr hgeW)]; nlinarith [norm_nonneg W]
  have hbg := block_energy_gap_le k (v n).toL2 (v m).toL2; rw [add_toL2]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hup 2,
    pow_le_pow_left₀ (by positivity : 0 ≤ max 0 (‖W‖ - η) * ((n + m : ℕ) : ℝ))
      (hlo.trans (subadditive_weiBlockNormSeq hv hn1 hm1)) 2,
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ((n + m : ℕ) : ℝ))]

private lemma norm_unit_weiBlock_sub_lt_of_le_four_mul {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : IsSubaddSeq v) {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W))
    {k : ℕ} (hWk : 0 < W k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n m : ℕ, N ≤ n → n ≤ m → m ≤ 4 * n →
      ‖‖weiBlock k (v n).toL2‖⁻¹ • weiBlock k (v n).toL2 -
        ‖weiBlock k (v m).toL2‖⁻¹ • weiBlock k (v m).toL2‖ < ε := by
  let u : ℕ → WeiBlockSpace k := fun n ↦ weiBlock k (v n).toL2
  obtain ⟨γ, hγ, hcontr⟩ :=
    exists_mem_Ico_norm_add_le_of_ratio (X := WeiBlockSpace k) (by norm_num : (0 : ℝ) < 3) hε
  set τ : ℝ := ((1 - γ) * (W k / 2) ^ 2) / 30
  have hτ : 0 < τ := by dsimp only [τ]; have := hγ.2; positivity
  obtain ⟨N₁, hN₁, hgap⟩ := eventual_block_norm_sq_gap hv hW k hτ
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_norm_weiBlock_div_nat hW k).eventually
    (Ioo_mem_nhds (half_lt_self hWk) (lt_add_of_pos_right _ (half_pos hWk))))
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left N₁ N₂), fun n m hn hnm hm4 ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₁.trans ((le_max_left N₁ N₂).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hn1.trans hnm)
  have hnb := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hun : (W k / 2) * (n : ℝ) ≤ ‖u n‖ := ((lt_div_iff₀ hn_pos).mp hnb.1).le
  have hum : (W k / 2) * (m : ℝ) ≤ ‖u m‖ := ((lt_div_iff₀ hm_pos).mp
    (hN₂ m ((le_max_right N₁ N₂).trans (hn.trans hnm))).1).le
  by_contra! hsep
  have hadd := hcontr (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hum))
    (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hun)) (by rwa [norm_sub_rev]) (by
      have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnm) (half_pos hWk).le
      have hn_hi := ((div_lt_iff₀ hn_pos).mp hnb.2).le
      linarith [show (W k + W k / 2) * (n : ℝ) = 3 * ((W k / 2) * (n : ℝ)) by ring])
  have hgap_mn := hgap m n ((le_max_left N₁ N₂).trans (hn.trans hnm))
    ((le_max_left N₁ N₂).trans hn); rw [add_toL2, weiBlock_add] at hgap_mn
  have hmn_sq : ((m + n : ℕ) : ℝ) ^ 2 ≤ 25 * (n : ℝ) ^ 2 := by
    have : (m : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hm4
    nlinarith [show ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) by push_cast; ring]
  have hprod : ((1 - γ) * (W k / 2) ^ 2) * (n : ℝ) ^ 2 ≤
      (‖u m‖ + ‖u n‖) ^ 2 - ‖u m + u n‖ ^ 2 := by
    have htri_mn : 0 ≤ ‖u m‖ + ‖u n‖ - ‖u m + u n‖ := sub_nonneg.mpr (norm_add_le (u m) (u n))
    have h1 := mul_le_mul_of_nonneg_left hun (sub_nonneg.mpr hγ.2.le)
    have h2 := mul_le_mul (by linarith : (1 - γ) * ((W k / 2) * (n : ℝ)) ≤
      ‖u m‖ + ‖u n‖ - ‖u m + u n‖) (by linarith [norm_nonneg (u m), norm_nonneg (u m + u n)] :
      (W k / 2) * (n : ℝ) ≤ ‖u m‖ + ‖u n‖ + ‖u m + u n‖)
      (mul_nonneg (half_pos hWk).le hn_pos.le) htri_mn
    linarith [show (‖u m‖ + ‖u n‖ - ‖u m + u n‖) * (‖u m‖ + ‖u n‖ + ‖u m + u n‖) =
      (‖u m‖ + ‖u n‖) ^ 2 - ‖u m + u n‖ ^ 2 by ring,
      show ((1 - γ) * ((W k / 2) * (n : ℝ))) * ((W k / 2) * (n : ℝ)) =
      ((1 - γ) * (W k / 2) ^ 2) * (n : ℝ) ^ 2 by ring]
  have h5τ : 25 * τ < (1 - γ) * (W k / 2) ^ 2 := by
    dsimp only [τ]; have := hγ.2; have := mul_pos (sub_pos.mpr this) (sq_pos_of_pos (half_pos hWk))
    linarith
  have := mul_lt_mul_of_pos_right h5τ (sq_pos_of_pos hn_pos)
  have := mul_le_mul_of_nonneg_left hmn_sq hτ.le
  linarith

private lemma real_block_energy_step_le
    {ua up uadd wa wp wadd wsum Wnorm Wk γ c₁ c₂ δ a p : ℝ}
    (hWk : 0 < Wk) (hWk_le : Wk ≤ Wnorm) (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hc₁ : c₁ = ((1 - γ) * Wk ^ 2) / (6 * (Wnorm + 1))) (hc₂_pos : 0 < c₂)
    (hc₂_le : c₂ ≤ Wnorm / 4) (hc₂_c₁ : 3 * c₂ ≤ c₁) (hδ_le : δ ≤ min (1 / 2) (c₂ / 8))
    (ha : 0 < a) (hap : a ≤ p) (hua : (Wk / 2) * a ≤ ua) (hup : (Wk / 2) * p ≤ up)
    (hwa_up : wa ≤ (Wnorm + δ) * a) (hwp_low : (Wnorm - δ) * p ≤ wp)
    (hwp_up : wp ≤ (Wnorm + δ) * p) (hwa_nn : 0 ≤ wa) (hwp_nn : 0 ≤ wp)
    (hwadd_nn : 0 ≤ wadd) (hsub : wadd ≤ wsum) (htri : wsum ≤ wp + wa)
    (hstep : uadd ≤ up + γ * ua) (huadd_nn : 0 ≤ uadd)
    (hgap : (up + ua) ^ 2 - uadd ^ 2 ≤ wsum ^ 2 - wadd ^ 2) : wadd ≤ wp + wa - c₂ * a := by
  have hW_nn : 0 ≤ Wnorm := hWk.le.trans hWk_le
  have hδ1 : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  have hδ2 : δ ≤ c₂ / 8 := hδ_le.trans (min_le_right _ _)
  have hWd : Wnorm + δ ≤ Wnorm + 1 := by linarith
  have hwa_u : wa ≤ (Wnorm + 1) * a := hwa_up.trans (mul_le_mul_of_nonneg_right hWd ha.le)
  have hwp_u : wp ≤ (Wnorm + 1) * p :=
    hwp_up.trans (mul_le_mul_of_nonneg_right hWd (ha.le.trans hap))
  have h_u_gap : 2 * (1 - γ) * ua * up ≤ (up + ua) ^ 2 - uadd ^ 2 := by
    have := pow_le_pow_left₀ huadd_nn hstep 2
    have := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) hγ.1 hγ.2.le)) (sq_nonneg ua)
    linarith [show (up + ua) ^ 2 - (up + γ * ua) ^ 2 =
      2 * (1 - γ) * ua * up + (1 - γ ^ 2) * ua ^ 2 by ring]
  have hc₁_b : c₁ * a * (wp + wa) ≤ 2 * (1 - γ) * ua * up := by
    have hapW : (Wnorm + 1) * a ≤ (Wnorm + 1) * p :=
      mul_le_mul_of_nonneg_left hap (by positivity : 0 ≤ Wnorm + 1)
    have hwp_wa : wp + wa ≤ 3 * (Wnorm + 1) * p := by linarith
    have hc₁_nn : 0 ≤ c₁ := by rw [hc₁]; have := hγ.2; positivity
    have hγ_nn : 0 ≤ 2 * (1 - γ) := by linarith [hγ.2]
    have h3 : c₁ * (3 * (Wnorm + 1)) = 2 * (1 - γ) * (Wk / 2) * (Wk / 2) := by
      rw [hc₁]; field_simp; ring
    have h1 := mul_le_mul_of_nonneg_left hwp_wa (mul_nonneg hc₁_nn ha.le)
    have h2 : c₁ * a * (3 * (Wnorm + 1) * p) =
        2 * (1 - γ) * ((Wk / 2) * a) * ((Wk / 2) * p) := by
      calc c₁ * a * (3 * (Wnorm + 1) * p) = (c₁ * (3 * (Wnorm + 1))) * a * p := by ring
        _ = (2 * (1 - γ) * (Wk / 2) * (Wk / 2)) * a * p := by rw [h3]
        _ = 2 * (1 - γ) * ((Wk / 2) * a) * ((Wk / 2) * p) := by ring
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hua hγ_nn)
      (mul_nonneg (half_pos hWk).le (ha.le.trans hap))
    have h5 := mul_le_mul_of_nonneg_left hup
      (mul_nonneg hγ_nn (le_trans (mul_nonneg (half_pos hWk).le ha.le) hua))
    linarith
  have hsq2 : (wadd + c₂ * a) ^ 2 ≤ (wp + wa) ^ 2 := by
    have hc₂a_le : c₂ * a ≤ wp + wa := by
      have : c₂ * a ≤ (Wnorm - δ) * p :=
        mul_le_mul (by linarith : c₂ ≤ Wnorm - δ) hap ha.le (by linarith)
      linarith
    have hm1 : 0 ≤ 2 * wadd + c₂ * a := by positivity
    have hm2 : 2 * wadd + c₂ * a ≤ 3 * (wp + wa) := by linarith [hsub.trans htri]
    have hm := mul_le_mul hm2 le_rfl (mul_nonneg hc₂_pos.le ha.le) (by positivity)
    linarith [pow_le_pow_left₀ (hwadd_nn.trans hsub) htri 2, pow_le_pow_left₀ hwadd_nn hsub 2,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂_c₁ ha.le)
        (add_nonneg hwp_nn hwa_nn),
      show (wadd + c₂ * a) ^ 2 = wadd ^ 2 + (2 * wadd + c₂ * a) * (c₂ * a) by ring,
      show (3 * (wp + wa)) * (c₂ * a) = (3 * c₂) * a * (wp + wa) by ring]
  exact le_sub_iff_add_le.mpr (le_of_sq_le_sq hsq2 (add_nonneg hwp_nn hwa_nn))

private lemma cauchySeq_inv_norm_weiBlock_of_pos {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : IsSubaddSeq v) {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W))
    {k : ℕ} (hWk : 0 < W k) :
    CauchySeq (fun n : ℕ ↦ ‖weiBlock k (v n).toL2‖⁻¹ • weiBlock k (v n).toL2) := by
  let w : ℕ → L2Seq := fun n ↦ weiBlockNormSeq (v n).toL2
  let u : ℕ → WeiBlockSpace k := fun n ↦ weiBlock k (v n).toL2
  have hWk_W : W k ≤ ‖W‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos hWk] using lp.norm_apply_le_norm two_ne_zero W k
  have hW_pos : 0 < ‖W‖ := hWk.trans_le hWk_W
  rw [Metric.cauchySeq_iff]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 2; have hε : 0 < ε := half_pos hε₀
  obtain ⟨γ, hγ, hcontr⟩ :=
    exists_mem_Ico_norm_add_le_of_ratio (X := WeiBlockSpace k) (by norm_num : (0 : ℝ) < 3) hε
  set c₁ : ℝ := ((1 - γ) * W k ^ 2) / (6 * (‖W‖ + 1))
  have hc₁ : 0 < c₁ := by have := hγ.2; positivity
  set c₂ : ℝ := min (‖W‖ / 4) (c₁ / (4 * (‖W‖ + 1))); have hc₂ : 0 < c₂ := by positivity
  have hc₂_c₁ : 3 * c₂ ≤ c₁ := by
    have hle := (min_le_right _ _ : c₂ ≤ c₁ / (4 * (‖W‖ + 1)))
    rw [le_div_iff₀ (by positivity)] at hle; nlinarith [norm_nonneg W]
  set δ : ℝ := min (1 / 2) (c₂ / 8); have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁, hprop⟩ := norm_unit_weiBlock_sub_lt_of_le_four_mul hv hW hWk hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_norm_weiBlock_div_nat hW k).eventually
    (Ioo_mem_nhds (half_lt_self hWk) (lt_add_of_pos_right _ (half_pos hWk))))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_norm_div_nat hW).eventually
    (Ioo_mem_nhds (sub_lt_self ‖W‖ hδ) (lt_add_of_pos_right ‖W‖ hδ)))
  set N : ℕ := max N₁ (max N₂ N₃)
  have hu_b (r : ℕ) (hr : N ≤ r) (h1 : 1 ≤ r) :
      (W k / 2) * (r : ℝ) ≤ ‖u r‖ ∧ ‖u r‖ ≤ (W k + W k / 2) * (r : ℝ) := by
    have hb := hN₂ r ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
    exact ⟨((lt_div_iff₀ (Nat.cast_pos.mpr h1)).mp hb.1).le,
      ((div_lt_iff₀ (Nat.cast_pos.mpr h1)).mp hb.2).le⟩
  have hw_b (r : ℕ) (hr : N ≤ r) (h1 : 1 ≤ r) :
      (‖W‖ - δ) * (r : ℝ) ≤ ‖w r‖ ∧ ‖w r‖ ≤ (‖W‖ + δ) * (r : ℝ) := by
    have hb := hN₃ r ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
    exact ⟨((lt_div_iff₀ (Nat.cast_pos.mpr h1)).mp hb.1).le,
      ((div_lt_iff₀ (Nat.cast_pos.mpr h1)).mp hb.2).le⟩
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  suffices hord : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖‖u a‖⁻¹ • u a - ‖u b‖⁻¹ • u b‖ < ε₀ by
    rcases le_total n m with hnm | hmn
    · simpa [dist_eq_norm] using hord n m hn hnm
    · simpa [dist_eq_norm, norm_sub_rev] using hord m n hm hmn
  intro a b ha hab; rcases le_or_gt b (4 * a) with hb4 | hb4
  · exact (hprop a b ((le_max_left _ _).trans ha) hab hb4).trans (by dsimp only [ε]; linarith)
  · by_contra! hsep2
    have h2ε : 2 * ε ≤ ‖‖u a‖⁻¹ • u a - ‖u b‖⁻¹ • u b‖ := by dsimp only [ε]; linarith
    have ha1 : 1 ≤ a := hN₁.trans ((le_max_left _ _).trans ha); have hb1 : 1 ≤ b := ha1.trans hab
    set q : ℕ := (b + a - 1) / a
    have hlt_mul : b + a - 1 < (q + 1) * a := by
      simpa [q, mul_comm] using Nat.lt_mul_div_succ (b + a - 1) ha1
    have hb_qa : b ≤ q * a := by
      have : b + a - 1 < q * a + a := by linarith [Nat.add_one_mul q a]
      omega
    have h_ind : ∀ r : ℕ, r ≤ q →
        ‖w (r * a + b)‖ ≤ ‖w b‖ + (r : ℝ) * ‖w a‖ - (r : ℝ) * c₂ * (a : ℝ) := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        have hr1 : (r + 1) * a ≤ q * a := Nat.mul_le_mul_right a hr
        have hra : r * a < b := by
          have hq_le : q * a ≤ b + a - 1 := Nat.div_mul_le_self (b + a - 1) a
          have : r * a + a ≤ b + a - 1 := by linarith [Nat.add_one_mul r a]
          omega
        set p : ℕ := r * a + b; have hbp : b ≤ p := Nat.le_add_left b (r * a)
        have hp1 : 1 ≤ p := hb1.trans hbp; have hNp : N ≤ p := ha.trans (hab.trans hbp)
        have hbp_s : ‖‖u b‖⁻¹ • u b - ‖u p‖⁻¹ • u p‖ < ε :=
          hprop b p ((le_max_left _ _).trans (ha.trans hab)) hbp (by dsimp only [p]; omega)
        have hap_s : ε ≤ ‖‖u p‖⁻¹ • u p - ‖u a‖⁻¹ • u a‖ := by
          have h1 := norm_add_le (‖u a‖⁻¹ • u a - ‖u p‖⁻¹ • u p)
            (‖u p‖⁻¹ • u p - ‖u b‖⁻¹ • u b)
          rw [sub_add_sub_cancel, norm_sub_rev (‖u p‖⁻¹ • u p) (‖u b‖⁻¹ • u b),
            norm_sub_rev (‖u a‖⁻¹ • u a) (‖u p‖⁻¹ • u p)] at h1
          linarith
        have hrat : ‖u a‖ ≤ 3 * ‖u p‖ := by
          have hle_ap := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hab.trans hbp))
            (half_pos hWk).le
          linarith [(hu_b a ha ha1).2, (hu_b p hNp hp1).1]
        have hstep := hcontr
          (norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hWk) (Nat.cast_pos.mpr hp1))
            (hu_b p hNp hp1).1))
          (norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hWk) (Nat.cast_pos.mpr ha1))
            (hu_b a ha ha1).1)) hap_s hrat
        have hsub_pa := subadditive_weiBlockNormSeq hv hp1 ha1
        have hbg := block_energy_gap_le k (v p).toL2 (v a).toL2; rw [weiBlock_add] at hbg
        have hsw := real_block_energy_step_le hWk hWk_W hγ rfl hc₂ (min_le_left _ _) hc₂_c₁
          le_rfl (Nat.cast_pos.mpr ha1) (Nat.cast_le.mpr (hab.trans hbp))
          (hu_b a ha ha1).1 (hu_b p hNp hp1).1 (hw_b a ha ha1).2 (hw_b p hNp hp1).1
          (hw_b p hNp hp1).2 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (hsub_pa.trans (norm_weiBlockNormSeq_add_le _ _)) (norm_add_le _ _) hstep
          (norm_nonneg _) (by linarith [pow_le_pow_left₀ (norm_nonneg _) hsub_pa 2])
        rw [show (r + 1) * a + b = p + a by dsimp only [p]; ring]
        have := ih (Nat.lt_of_succ_le hr).le; push_cast; linarith
    have hqab := (hw_b (q * a + b) (ha.trans (hab.trans (Nat.le_add_left b (q * a))))
      (hb1.trans (Nat.le_add_left b (q * a)))).1
    have hfin : c₂ * ((q : ℝ) * (a : ℝ)) ≤ (4 * δ) * ((q : ℝ) * (a : ℝ)) := by
      have hcq : ((q * a + b : ℕ) : ℝ) = (q : ℝ) * (a : ℝ) + (b : ℝ) := by push_cast; ring
      have := mul_le_mul_of_nonneg_left (hw_b a ha ha1).2 (Nat.cast_nonneg q); rw [hcq] at hqab
      have := mul_le_mul_of_nonneg_left
        (by exact_mod_cast hb_qa : (b : ℝ) ≤ (q : ℝ) * (a : ℝ)) hδ.le
      linarith [h_ind q le_rfl, (hw_b b (ha.trans hab) hb1).2,
        show (q : ℝ) * c₂ * (a : ℝ) = c₂ * ((q : ℝ) * (a : ℝ)) by ring,
        show (‖W‖ + δ) * (b : ℝ) + (q : ℝ) * ((‖W‖ + δ) * (a : ℝ)) -
          (‖W‖ - δ) * ((q : ℝ) * (a : ℝ) + (b : ℝ)) =
          2 * δ * ((q : ℝ) * (a : ℝ)) + 2 * δ * (b : ℝ) by ring]
    have hq_pos : 0 < q := Nat.div_pos (by omega) ha1
    have hqa_pos : (0 : ℝ) < (q : ℝ) * (a : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hq_pos) (Nat.cast_pos.mpr ha1)
    have hδc : 4 * δ < c₂ := by have : δ ≤ c₂ / 8 := min_le_right _ _; linarith
    nlinarith

private lemma exists_tendsto_weiBlock_inv_smul {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : IsSubaddSeq v) {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W)) (k : ℕ) :
    ∃ U : WeiBlockSpace k, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlock k (v n).toL2) atTop (𝓝 U) := by
  let u : ℕ → WeiBlockSpace k := fun n ↦ weiBlock k (v n).toL2
  have hu_lim := tendsto_norm_weiBlock_div_nat hW k
  rcases eq_or_lt_of_le (ge_of_tendsto hu_lim (Eventually.of_forall fun n ↦
      div_nonneg (norm_nonneg _) (Nat.cast_nonneg n))) with hWk0 | hWk_pos
  · exact ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr <| (hWk0 ▸ hu_lim).congr fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), inv_mul_eq_div]⟩
  · obtain ⟨z, hz⟩ :=
      cauchySeq_tendsto_of_complete (cauchySeq_inv_norm_weiBlock_of_pos hv hW hWk_pos)
    refine ⟨W k • z, (hu_lim.smul hz).congr' ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_lim.eventually (Ioi_mem_nhds (half_lt_self hWk_pos)))
    refine (eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hlow := ((lt_div_iff₀ (Nat.cast_pos.mpr hn1)).mp (hN n ((le_max_left N 1).trans hn))).le
    have hun_pos : 0 < ‖u n‖ := lt_of_lt_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hn1) (half_pos hWk_pos).le).trans hlow)
    dsimp only; rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hun_pos.ne', one_mul]

private lemma exists_vec_of_weiBlock_tendsto {v : ℕ → NonUniformlyConvexFeketeSpace}
    {W : L2Seq} (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W))
    {U : (k : ℕ) → WeiBlockSpace k}
    (hU : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlock k (v n).toL2) atTop (𝓝 (U k))) :
    ∃ V : NonUniformlyConvexFeketeSpace, ∀ k : ℕ, weiBlock k V.toL2 = U k ∧ ‖U k‖ = W k := by
  have hU_norm (k : ℕ) : ‖U k‖ = W k := tendsto_nhds_unique ((hU k).norm.congr fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]; rfl)
    (tendsto_lp_two_apply hW k)
  let seqV : ℕ → ℝ := fun m ↦ if Even m then U (m / 2) 0 else U (m / 2) 1
  have hse (k : ℕ) : seqV (2 * k) = U k 0 := by
    dsimp only [seqV]; rw [ite_eq_left ⟨k, two_mul k⟩, Nat.mul_div_right k zero_lt_two]
  have hso (k : ℕ) : seqV (2 * k + 1) = U k 1 := by
    dsimp only [seqV]
    rw [ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
  have hpair : Summable (fun k : ℕ ↦ seqV (2 * k) ^ 2 + seqV (2 * k + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_lp_two_sq W).mul_left 2)
    have hge := inv_sqrt_two_mul_sqrt_le_norm_weiBlockSpace k (U k 0) (U k 1)
    rw [show (WithLp.toLp ((k + 2 : ℕ) : ℝ≥0∞) ![U k 0, U k 1] : WeiBlockSpace k) = U k by
      ext i; fin_cases i <;> simp, hU_norm k] at hge
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)] at hsq
    have h1 := hse k; have h2 := hso k; rw [h1, h2]; linarith
  have hsumV : Summable (fun m : ℕ ↦ seqV m ^ 2) := by
    refine summable_of_sum_le (c := ∑' k : ℕ, (seqV (2 * k) ^ 2 + seqV (2 * k + 1) ^ 2))
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    set K : ℕ := s.sup id + 1
    have hsub_s : s ⊆ Finset.range (2 * K) := fun m hm ↦ Finset.mem_range.mpr (by
      have := Finset.le_sup (f := id) hm; dsimp only [id, K] at *; omega)
    have hrange_pair : ∀ M : ℕ, ∑ m ∈ Finset.range (2 * M), seqV m ^ 2 =
        ∑ k ∈ Finset.range M, (seqV (2 * k) ^ 2 + seqV (2 * k + 1) ^ 2) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ ↦ sq_nonneg _).trans
      ((hrange_pair K).le.trans (hpair.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity))
  refine ⟨⟨⟨seqV, (memℓp_two_iff_summable seqV).mpr hsumV⟩⟩, fun k ↦ ⟨?_, hU_norm k⟩⟩
  ext i; fin_cases i <;> simp [weiBlock, hse, hso]

private lemma tendsto_range_sum_zero {K : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ f n k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, f n k) atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simpa only [Finset.sum_range_succ, add_zero] using ih.add (hf K)

private lemma tendsto_nonUniformlyConvexFeketeSpace_of_block
    {v : ℕ → NonUniformlyConvexFeketeSpace} {W : L2Seq}
    (hW : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlockNormSeq (v n).toL2) atTop (𝓝 W))
    {U : (k : ℕ) → WeiBlockSpace k}
    (hU : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • weiBlock k (v n).toL2) atTop (𝓝 (U k)))
    {V : NonUniformlyConvexFeketeSpace} (hV : ∀ k : ℕ, weiBlock k V.toL2 = U k ∧ ‖U k‖ = W k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) atTop (𝓝 V) := by
  let w : ℕ → L2Seq := fun n ↦ weiBlockNormSeq (v n).toL2
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  have heq_W (K : ℕ) :
      ∑' k : ℕ, W (k + K) ^ 2 = (∑' k : ℕ, W k ^ 2) - ∑ k ∈ Finset.range K, W k ^ 2 := by
    linarith [(summable_lp_two_sq W).sum_add_tsum_nat_add K]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sq_nonneg (W k)) _).mp
      (summable_lp_two_sq W).hasSum) (δ ^ 2) (sq_pos_of_pos hδ)
  have hKt : ∑' k : ℕ, W (k + K) ^ 2 < δ ^ 2 := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl); linarith [heq_W K]
  have hhd : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, ‖weiBlock k ((n : ℝ)⁻¹ • v n - V).toL2‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_range_sum_zero fun k ↦ by
      have heq (n : ℕ) : ‖(n : ℝ)⁻¹ • weiBlock k (v n).toL2 - U k‖ ^ 2 =
          ‖weiBlock k ((n : ℝ)⁻¹ • v n - V).toL2‖ ^ 2 := by
        rw [sub_toL2, smul_toL2, weiBlock_sub, weiBlock_smul, (hV k).1]
      simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using (((hU k).sub (tendsto_const_nhds (x := U k))).norm.pow 2).congr heq
  have hwt : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ((n : ℝ)⁻¹ • w n) (k + K) ^ 2)
      atTop (𝓝 (∑' k : ℕ, W (k + K) ^ 2)) := by
    have hsplit (n : ℕ) : ∑' k : ℕ, ((n : ℝ)⁻¹ • w n) (k + K) ^ 2 =
        ‖(n : ℝ)⁻¹ • w n‖ ^ 2 - ∑ k ∈ Finset.range K, ((n : ℝ)⁻¹ • w n) k ^ 2 := by
      linarith [(summable_lp_two_sq ((n : ℝ)⁻¹ • w n)).sum_add_tsum_nat_add K,
        lp_two_norm_sq ((n : ℝ)⁻¹ • w n)]
    simp_rw [hsplit, heq_W K, ← lp_two_norm_sq W]
    have hsub0 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K,
        (((n : ℝ)⁻¹ • w n) k ^ 2 - W k ^ 2)) atTop (𝓝 0) :=
      tendsto_range_sum_zero fun k ↦ by
        have hlim := ((tendsto_lp_two_apply hW k).pow 2).sub (tendsto_const_nhds (x := W k ^ 2))
        rw [sub_self] at hlim; exact hlim
    have hsub_eq (n : ℕ) : (∑ k ∈ Finset.range K, ((n : ℝ)⁻¹ • w n) k ^ 2) -
        (∑ k ∈ Finset.range K, W k ^ 2) =
        ∑ k ∈ Finset.range K, (((n : ℝ)⁻¹ • w n) k ^ 2 - W k ^ 2) :=
      (Finset.sum_sub_distrib _ _).symm
    have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, ((n : ℝ)⁻¹ • w n) k ^ 2)
        atTop (𝓝 (∑ k ∈ Finset.range K, W k ^ 2)) := by
      have h0 := hsub0.add (tendsto_const_nhds (x := ∑ k ∈ Finset.range K, W k ^ 2))
      simpa only [zero_add] using h0.congr fun n ↦ by linarith [hsub_eq n]
    exact (hW.norm.pow 2).sub hlim_sum
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hhd.eventually (Iio_mem_nhds (sq_pos_of_pos hδ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hwt.eventually (Iio_mem_nhds hKt))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have htd : ∑' k : ℕ, ‖weiBlock (k + K) ((n : ℝ)⁻¹ • v n - V).toL2‖ ^ 2 ≤
      2 * (∑' k : ℕ, ((n : ℝ)⁻¹ • w n) (k + K) ^ 2) + 2 * (∑' k : ℕ, W (k + K) ^ 2) := by
    have hs_wn : Summable (fun k : ℕ ↦ ((n : ℝ)⁻¹ • w n) (k + K) ^ 2) :=
      (summable_lp_two_sq ((n : ℝ)⁻¹ • w n)).comp_injective (add_left_injective K)
    have hs_W : Summable (fun k : ℕ ↦ W (k + K) ^ 2) :=
      (summable_lp_two_sq W).comp_injective (add_left_injective K)
    have hs_lhs : Summable (fun k : ℕ ↦ ‖weiBlock (k + K) ((n : ℝ)⁻¹ • v n - V).toL2‖ ^ 2) :=
      (summable_norm_weiBlock_sq ((n : ℝ)⁻¹ • v n - V).toL2).comp_injective (add_left_injective K)
    rw [← hs_wn.tsum_mul_left, ← hs_W.tsum_mul_left,
      ← (hs_wn.mul_left 2).tsum_add (hs_W.mul_left 2)]
    refine hs_lhs.tsum_le_tsum (fun k ↦ ?_) ((hs_wn.mul_left 2).add (hs_W.mul_left 2))
    have htri : ‖weiBlock (k + K) ((n : ℝ)⁻¹ • v n - V).toL2‖ ≤
        ((n : ℝ)⁻¹ • w n) (k + K) + W (k + K) := by
      rw [sub_toL2, smul_toL2, weiBlock_sub, weiBlock_smul]; refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), (hV (k + K)).1,
        (hV (k + K)).2]; rfl
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (((n : ℝ)⁻¹ • w n) (k + K) - W (k + K))]
  have hnsq : ‖(n : ℝ)⁻¹ • v n - V‖ ^ 2 < ε ^ 2 := by
    rw [norm_nonUniformlyConvexFeketeSpace_def, norm_weiBlockNormSeq_sq,
      ← (summable_norm_weiBlock_sq ((n : ℝ)⁻¹ • v n - V).toL2).sum_add_tsum_nat_add K]
    have : δ ^ 2 + (2 * δ ^ 2 + 2 * δ ^ 2) < ε ^ 2 := by dsimp only [δ]; nlinarith
    linarith [hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)]
  rw [dist_eq_norm]; by_contra! hge; exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2) hnsq

/-- Fekete's subadditivity lemma holds in `NonUniformlyConvexFeketeSpace`: every sequence
`v : ℕ → NonUniformlyConvexFeketeSpace` with `‖v (n + m)‖ ≤ ‖v n + v m‖` for all `1 ≤ n, m`
satisfies `(n : ℝ)⁻¹ • v n → V` for some `V : NonUniformlyConvexFeketeSpace`. -/
theorem exists_tendsto_inv_smul_nonUniformlyConvexFeketeSpace
    {v : ℕ → NonUniformlyConvexFeketeSpace}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    ∃ V : NonUniformlyConvexFeketeSpace,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 V) := by
  let w : ℕ → L2Seq := fun n ↦ weiBlockNormSeq (v n).toL2
  obtain ⟨W, hW⟩ :=
    exists_tendsto_inv_smul_of_norm_add_le (X := L2Seq) (v := w) fun n m hn hm ↦
      (subadditive_weiBlockNormSeq hv hn hm).trans (norm_weiBlockNormSeq_add_le _ _)
  choose U hU using fun k : ℕ ↦ exists_tendsto_weiBlock_inv_smul hv hW k
  obtain ⟨V, hV⟩ := exists_vec_of_weiBlock_tendsto hW hU
  exact ⟨V, tendsto_nonUniformlyConvexFeketeSpace_of_block hW hU hV⟩

/-- Summary theorem (Section 4): `NonUniformlyConvexFeketeSpace` is a non-uniformly-convex
Banach space in which Fekete's lemma holds for every subadditive sequence. -/
theorem nonUniformly_convex_banach_space_fekete_holds :
    ¬ UniformConvexSpace NonUniformlyConvexFeketeSpace ∧
      ∀ v : ℕ → NonUniformlyConvexFeketeSpace,
        (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) →
        ∃ V : NonUniformlyConvexFeketeSpace,
          Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 V) :=
  ⟨not_uniformConvexSpace_nonUniformlyConvexFeketeSpace,
    fun _ hv ↦ exists_tendsto_inv_smul_nonUniformlyConvexFeketeSpace hv⟩

end Papers.arxiv_2411_17380
