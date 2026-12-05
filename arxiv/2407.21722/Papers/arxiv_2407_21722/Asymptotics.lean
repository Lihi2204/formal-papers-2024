module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.Moments

import PaperLib.Analysis.Calculus.PeanoTaylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Expansions, Voronovskaja Theorem, and Spectral Equivalences for $S_{n,j}$

Cauchy–Schwarz inequality for $S_{n,j}$, higher-order asymptotic expansion via Peano Taylor
expansion (`[Snj2, Theorem 25]`), the Voronovskaja formula, and Theorems 15 and 16 connecting
eigenfunctions of $S_{n,j}$ and $\mathcal{D}_j^2$.

## Main declarations

* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_cauchySchwarz`: Cauchy–Schwarz inequality for
  $S_{n,j}$.
* `Papers.arxiv_2407_21722.asymptoticExpansion_szaszMirakjanDurrmeyer`: higher-order asymptotic
  expansion (`[Snj2, Theorem 25]`) proved directly under standard Lean axioms.
* `Papers.arxiv_2407_21722.voronovskaja_szaszMirakjanDurrmeyer_isLittleO`,
  `Papers.arxiv_2407_21722.voronovskaja_szaszMirakjanDurrmeyer`: Voronovskaja formula for
  $S_{n,j}$.
* `Papers.arxiv_2407_21722.diffOp2_eigen_of_infinite_eigen`: Theorem 15, inferring
  $\mathcal{D}_j^2 h = p h$ from $S_{n,j} h = e^{p/n} h$ for infinitely many $n \in \mathbb{N}$.
* `Papers.arxiv_2407_21722.diffOp2_eigen_contDiffOn_top`,
  `Papers.arxiv_2407_21722.iterate_diffOp2_eigen`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_asymptotic_of_diffOp2_eigen`: regularity,
  iteration, and Theorem 16, proving $(S_{n,j} h)(x) = e^{p/n} h(x) + o(n^{-c})$ for every
  $c > 0$.

## Source correspondence

* `main.tex` Section 5 (Theorem 15 at L834–839, Voronovskaja at
  L842–848, Theorem 16 at L867–876, `[Snj2, Theorem 25]` expansion at L880–887).
-/

public section

open Asymptotics Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Cauchy–Schwarz, Higher-Order Asymptotic Expansion, and Voronovskaja -/

section AsymptoticExpansion

private lemma zpow_isLittleO_zpow {a b : ℤ} (hab : a < b) :
    (fun n : ℝ ↦ n ^ a) =o[atTop] fun n : ℝ ↦ n ^ b := by
  refine isLittleO_of_tendsto'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun n hn h0 ↦ absurd h0 (zpow_pos hn b).ne')
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < (b : ℝ) - a by
      exact_mod_cast Int.sub_pos.mpr hab)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← Real.rpow_intCast n a, ← Real.rpow_intCast n b, ← Real.rpow_sub hn]; congr 1; ring

private lemma zpow_isBigO_rpow_neg {q : ℕ} {c : ℝ} (hcq : c ≤ q) :
    (fun n : ℝ ↦ n ^ (-((q : ℤ)))) =O[atTop] fun n : ℝ ↦ n ^ (-c) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hn0 _),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _), ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)

private lemma zpow_isLittleO_rpow_neg {q : ℕ} {c : ℝ} (hcq : c < q) :
    (fun n : ℝ ↦ n ^ (-((q : ℤ)))) =o[atTop] fun n : ℝ ↦ n ^ (-c) := by
  refine isLittleO_of_tendsto' (eventually_gt_atTop (0 : ℝ) |>.mono fun n hn h0 ↦
    absurd h0 (Real.rpow_pos_of_pos hn _).ne')
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < (q : ℝ) - c by linarith)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← Real.rpow_intCast n (-((q : ℤ))), ← Real.rpow_sub hn]; congr 1; push_cast; ring

/-- Cauchy–Schwarz inequality for the positive linear operator $S_{n,j}$: for $0 \le A < n$,
$x \ge 0$, and $u^2, v^2, uv \in E_A$,
$(S_{n,j}(uv)(x))^2 \le (S_{n,j}(u^2)(x)) (S_{n,j}(v^2)(x))$. -/
theorem szaszMirakjanDurrmeyer_cauchySchwarz {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {x : ℝ} (hx : 0 ≤ x) {u v : ℝ → ℝ}
    (hu2 : (fun t ↦ u t ^ 2) ∈ MeasureTheory.expGrowthSubmodule A)
    (hv2 : (fun t ↦ v t ^ 2) ∈ MeasureTheory.expGrowthSubmodule A)
    (huv : (fun t ↦ u t * v t) ∈ MeasureTheory.expGrowthSubmodule A) :
    (szaszMirakjanDurrmeyer n j (fun t ↦ u t * v t) x) ^ 2 ≤
      szaszMirakjanDurrmeyer n j (fun t ↦ u t ^ 2) x *
        szaszMirakjanDurrmeyer n j (fun t ↦ v t ^ 2) x := by
  have hn : 0 < n := hA.trans_lt hAn
  let a := szaszMirakjanDurrmeyer n j (fun t ↦ u t ^ 2) x
  let b := szaszMirakjanDurrmeyer n j (fun t ↦ u t * v t) x
  let c := szaszMirakjanDurrmeyer n j (fun t ↦ v t ^ 2) x
  have hc : 0 ≤ c := szaszMirakjanDurrmeyer_nonneg hn hx j fun t _ ↦ sq_nonneg _
  have hquad : ∀ α : ℝ, 0 ≤ a + 2 * α * b + α ^ 2 * c := fun α ↦ by
    have hnn : 0 ≤ szaszMirakjanDurrmeyer n j (fun t ↦ (u t + α * v t) ^ 2) x :=
      szaszMirakjanDurrmeyer_nonneg hn hx j fun t _ ↦ sq_nonneg _
    have heq : (fun t ↦ (u t + α * v t) ^ 2) =
        (fun t ↦ u t ^ 2) + (2 * α) • (fun t ↦ u t * v t) + (α ^ 2) • (fun t ↦ v t ^ 2) := by
      ext t; simp; ring
    have hm := (MeasureTheory.expGrowthSubmodule A).add_mem hu2
      ((MeasureTheory.expGrowthSubmodule A).smul_mem (2 * α) huv)
    rw [heq, szaszMirakjanDurrmeyer_add hA hAn j hm
      ((MeasureTheory.expGrowthSubmodule A).smul_mem _ hv2),
      szaszMirakjanDurrmeyer_add hA hAn j hu2
        ((MeasureTheory.expGrowthSubmodule A).smul_mem _ huv),
      szaszMirakjanDurrmeyer_smul, szaszMirakjanDurrmeyer_smul] at hnn
    linarith
  rcases eq_or_lt_of_le hc with hc0 | hc_pos
  · have hb : b = 0 := by
      by_contra hb0
      have hbad := hquad (-(a + 1) / (2 * b))
      rw [← hc0, mul_zero, add_zero] at hbad
      have : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hb0]; ring
      linarith
    have hc_eq : szaszMirakjanDurrmeyer n j (fun t ↦ v t ^ 2) x = 0 := hc0.symm
    rw [show b ^ 2 = 0 by rw [hb]; ring, hc_eq, mul_zero]
  · have hbad := hquad (-b / c)
    have : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp [hc_pos.ne']; ring
    linarith [(div_le_iff₀ hc_pos).mp (by linarith : b ^ 2 / c ≤ a)]

private lemma diffOp2_eventuallyEq_of_pos (j : ℤ) {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hfg : f =ᶠ[𝓝 x] g) : diffOp2 j f x = diffOp2 j g x := by
  rw [diffOp2_eq_deriv_of_pos j f hx, diffOp2_eq_deriv_of_pos j g hx, hfg.deriv_eq,
    hfg.iteratedDeriv_eq 2]

private lemma iterate_diffOp2_eventuallyEq_of_pos (j : ℤ) (k : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hfg : f =ᶠ[𝓝 x] g) : (diffOp2 j)^[k] f =ᶠ[𝓝 x] (diffOp2 j)^[k] g := by
  induction k generalizing f g with
  | zero => exact hfg
  | succ k ih =>
    have hstep : diffOp2 j f =ᶠ[𝓝 x] diffOp2 j g := by
      filter_upwards [eventually_eventually_nhds.mpr hfg, Ioi_mem_nhds hx] with y hy_eq hy_pos
      exact diffOp2_eventuallyEq_of_pos j hy_pos hy_eq
    rw [iterate_succ_apply, iterate_succ_apply]; exact ih hstep

private lemma iterate_diffOp2_eq_sum_of_contDiffAt (j : ℤ) (l : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hf : ContDiffAt ℝ ((2 * l : ℕ) : WithTop ℕ∞) f x) :
    (diffOp2 j)^[l] f x = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i * iteratedDeriv (l + i) f x := by
  classical
  obtain ⟨u, hu_mem, hfu⟩ := hf.contDiffOn le_rfl (fun h ↦ absurd h (ne_of_lt
    (WithTop.coe_natCast (α := ℕ∞) (2 * l) ▸
      WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (2 * l)))))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu_mem (Ioi_mem_nhds hx))
  let φ : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ if t ∈ u then φ t * f t else 0
  have hg_cd : ContDiffOn ℝ (2 * l : ℕ) g (Ioi 0) := fun t _ ↦ by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases ht : dist t x < R
    · have heq : g =ᶠ[𝓝 t] fun s ↦ φ s * f s :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ht))
          fun s hs ↦ by dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd (hball hs).1 h
      exact ((φ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
        (hfu.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ht))
          (hball.trans inter_subset_left)))).congr_of_eventuallyEq heq
    · have ht_out : R / 2 < dist t x := by linarith [not_lt.mp ht]
      have hnhds : (Metric.closedBall x (R / 2))ᶜ ∈ 𝓝 t :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (by simpa [Metric.mem_closedBall, not_le] using ht_out)
      have heq : g =ᶠ[𝓝 t] 0 := Filter.Eventually.mono hnhds fun s hs ↦ by
        have hdist : φ.rOut ≤ dist s x := le_of_lt (by
          simpa [φ, Metric.mem_closedBall, not_le] using hs)
        dsimp [g]; rw [φ.zero_of_le_dist hdist, zero_mul, ite_self]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq
  have hgf : g =ᶠ[𝓝 x] f := by
    filter_upwards [φ.eventuallyEq_one, Metric.ball_mem_nhds x hR] with s hs1 hs2
    dsimp [g]; rw [Pi.one_apply] at hs1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hball hs2).1 h), hs1, one_mul]
  rw [← (iterate_diffOp2_eventuallyEq_of_pos j l hx hgf).eq_of_nhds,
    iterate_diffOp2_eq_sum j l hg_cd hx]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hgf.iteratedDeriv_eq (l + i)]

private lemma iteratedDeriv_taylorWithinEval_univ {h : ℝ → ℝ} (x : ℝ) (N l : ℕ) (hl : l ≤ N) :
    iteratedDeriv l (taylorWithinEval h N Set.univ x) x = iteratedDeriv l h x := by
  have heq : taylorWithinEval h N Set.univ x = fun t ↦ ∑ m ∈ Finset.range (N + 1),
      ((m.factorial : ℝ)⁻¹ * iteratedDeriv m h x) * (t - x) ^ m := by
    ext t; rw [Calculus.taylorWithinEval_univ_eq_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul]; ring
  rw [heq, iteratedDeriv_fun_sum fun m _ ↦ (contDiffAt_const.mul
    (((contDiffAt_id.sub contDiffAt_const).pow m))).of_le (WithTop.coe_le_coe.mpr le_top)]
  rw [Finset.sum_eq_single l]
  · rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_sub_const (n := l) (f := fun u : ℝ ↦ u ^ l) (s := x)) x,
      iteratedDeriv_pow, sub_self, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    field_simp [hfac]
  · intro m _ hml
    rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_sub_const (n := l) (f := fun u : ℝ ↦ u ^ m) (s := x)) x,
      iteratedDeriv_pow, sub_self]
    rcases lt_or_gt_of_ne hml with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]
    · rw [zero_pow (by omega), mul_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hmem

private lemma szaszMirakjanDurrmeyer_abs_le {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    (habs : (fun t ↦ |f t|) ∈ MeasureTheory.expGrowthSubmodule A) :
    |szaszMirakjanDurrmeyer n j f x| ≤ szaszMirakjanDurrmeyer n j (fun t ↦ |f t|) x := by
  have h1 := szaszMirakjanDurrmeyer_mono hA hAn hx j hf habs fun t _ ↦ le_abs_self (f t)
  have h2 := szaszMirakjanDurrmeyer_mono hA hAn hx j
    ((MeasureTheory.expGrowthSubmodule A).neg_mem hf) habs fun t _ ↦ neg_le_abs (f t)
  have hneg : szaszMirakjanDurrmeyer n j (-f) x = -szaszMirakjanDurrmeyer n j f x := by
    rw [show (-f : ℝ → ℝ) = (-1 : ℝ) • f by ext; simp, szaszMirakjanDurrmeyer_smul]; ring
  rw [hneg] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

private lemma exp_mul_sub_pow_mem_expGrowthSubmodule (A x : ℝ) (r : ℕ) :
    (fun t : ℝ ↦ Real.exp (A * t) * (t - x) ^ r) ∈
      MeasureTheory.expGrowthSubmodule (A + 1) := by
  rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp
    (sub_pow_mem_expGrowthSubmodule x r)).exists_bound with ⟨K, hK, hbound⟩
  refine MeasureTheory.mem_expGrowthSubmodule_iff.mpr
    ((MeasureTheory.hasExpGrowthOnIci_iff (A + 1) _).mpr ⟨?_, K, hK, fun t ht ↦ ?_⟩)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_id.sub continuous_const).pow r)).continuousOn.locallyIntegrableOn
      measurableSet_Ici
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), show (A + 1) * t = A * t + 1 * t by ring,
      Real.exp_add]
    calc Real.exp (A * t) * |(t - x) ^ r|
      _ ≤ Real.exp (A * t) * (K * Real.exp (1 * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
      _ = K * (Real.exp (A * t) * Real.exp (1 * t)) := by ring

private lemma taylorPoly_asymptotic (j : ℤ) {q : ℕ} {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hc : ContDiffAt ℝ ((2 * q : ℕ) : WithTop ℕ∞) h x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (taylorWithinEval h (2 * q) Set.univ x) x - h x -
      ∑ k ∈ Finset.Icc 1 q, (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] h x)
      =o[atTop] fun n : ℝ ↦ n ^ (-((q : ℤ))) := by
  let P : ℝ → ℝ := taylorWithinEval h (2 * q) Set.univ x
  let coeff : ℕ → ℝ := fun m ↦ (m.factorial : ℝ)⁻¹ * iteratedDeriv m h x
  have hP_exp : P = fun t ↦ ∑ m ∈ Finset.range (2 * q + 1), coeff m * (t - x) ^ m := by
    ext t; dsimp [P, coeff]; rw [Calculus.taylorWithinEval_univ_eq_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul]; ring
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    rw [hP_exp]
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)
  have hP_sum_diff : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j P x -
      ∑ k ∈ Finset.range (2 * q + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
        (diffOp2 j)^[k] P x) =o[atTop] fun n : ℝ ↦ n ^ (-((q : ℤ))) := by
    have hcon : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j P x -
        ∑ k ∈ Finset.range (2 * q + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] P x) =ᶠ[atTop] fun n ↦
        ∑ m ∈ Finset.range (2 * q + 1), coeff m *
          (szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ m) x -
            ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
              (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ m) x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
      have hSP : szaszMirakjanDurrmeyer n j P x = ∑ m ∈ Finset.range (2 * q + 1), coeff m *
          szaszMirakjanDurrmeyer n j (fun t : ℝ ↦ (t - x) ^ m) x := by
        rw [hP_exp]; exact szaszMirakjanDurrmeyer_linear_comb zero_le_one hn j _ coeff
          (fun m _ ↦ sub_pow_mem_expGrowthSubmodule x m) x
      have hDP (k : ℕ) : (diffOp2 j)^[k] P x = ∑ m ∈ Finset.range (2 * q + 1), coeff m *
          (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ m) x := by
        rw [hP_exp]; exact iterate_diffOp2_linear_comb j k _ coeff
          (fun m _ ↦ (contDiff_id.sub contDiff_const).pow m) hx.le
      have hDsum : (∑ k ∈ Finset.range (2 * q + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
          (diffOp2 j)^[k] P x) = ∑ m ∈ Finset.range (2 * q + 1), coeff m *
            ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
              (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ m) x := by
        calc _ = ∑ k ∈ Finset.range (2 * q + 1), ∑ m ∈ Finset.range (2 * q + 1),
                coeff m * ((k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
                  (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ m) x) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [hDP k, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = ∑ m ∈ Finset.range (2 * q + 1), coeff m *
                ∑ k ∈ Finset.range (2 * q + 1), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
                  (diffOp2 j)^[k] (fun t : ℝ ↦ (t - x) ^ m) x := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
          _ = _ := Finset.sum_congr rfl fun m hm ↦ by
              congr 1; refine (Finset.sum_subset (Finset.range_mono
                (by have := Finset.mem_range.mp hm; omega)) fun k _ hk2 ↦ by
                  rw [iterate_diffOp2_sub_pow_of_lt j (by simpa using hk2) x hx.le,
                    mul_zero]).symm
      rw [hSP, hDsum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    refine IsLittleO.congr' ?_ hcon.symm EventuallyEq.rfl
    refine IsLittleO.fun_sum fun m _ ↦ ((centralMoment_sub_full_isLittleO j m hx (q : ℝ)).congr'
      EventuallyEq.rfl ?_).const_mul_left (coeff m)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [Real.rpow_neg hn.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
  have hP_match : ∀ k ∈ Finset.Icc 1 q, (diffOp2 j)^[k] P x = (diffOp2 j)^[k] h x := fun k hk ↦ by
    have hkq : k ≤ q := (Finset.mem_Icc.mp hk).2
    rw [iterate_diffOp2_eq_sum j k
        (hP_smooth.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hx,
      iterate_diffOp2_eq_sum_of_contDiffAt j k hx (hc.of_le (by norm_cast; omega))]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [iteratedDeriv_taylorWithinEval_univ x (2 * q) (k + i)
        (by have := Finset.mem_range.mp hi; omega)]
  have hsum_split (n : ℝ) : (∑ k ∈ Finset.range (2 * q + 1), (k.factorial : ℝ)⁻¹ *
      n ^ (-((k : ℤ))) * (diffOp2 j)^[k] P x) =
      h x + (∑ k ∈ Finset.Icc 1 q, (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
        (diffOp2 j)^[k] h x) +
      ∑ k ∈ Finset.Icc (q + 1) (2 * q), (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) *
        (diffOp2 j)^[k] P x := by
    have hIcc : Finset.Ico 1 (2 * q + 1) = Finset.Icc 1 q ∪ Finset.Icc (q + 1) (2 * q) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) (2 * q)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
      Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, inv_one, neg_zero, zpow_zero, mul_one,
      one_mul, iterate_zero_apply,
      show P x = h x from taylorWithinEval_self h (2 * q) Set.univ x, hIcc,
      Finset.sum_union hdisj, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [hP_match k hk]
  have htail : (fun n : ℝ ↦ ∑ k ∈ Finset.Icc (q + 1) (2 * q), (k.factorial : ℝ)⁻¹ *
      n ^ (-((k : ℤ))) * (diffOp2 j)^[k] P x) =o[atTop] fun n : ℝ ↦ n ^ (-((q : ℤ))) :=
    IsLittleO.fun_sum fun (k : ℕ) hk ↦ (((zpow_isLittleO_zpow (a := -(k : ℤ)) (b := -(q : ℤ))
      (by have := (Finset.mem_Icc.mp hk).1; omega)).const_mul_left
      ((k.factorial : ℝ)⁻¹ * (diffOp2 j)^[k] P x)).congr (fun _ ↦ by ring) (fun _ ↦ rfl))
  exact (hP_sum_diff.add htail).congr (fun n ↦ by rw [hsum_split n]; ring) (fun _ ↦ rfl)

private lemma exp_mul_sub_pow_isLittleO (j : ℤ) (q : ℕ) {A x : ℝ} (hA1 : 1 ≤ A) (hx : 0 < x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j
      (fun t ↦ Real.exp (A * t) * (t - x) ^ (2 * q + 2)) x) =o[atTop]
      fun n : ℝ ↦ n ^ (-((q : ℤ))) := by
  let B : ℝ := 2 * A + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h1_le_B : 1 ≤ B := by dsimp [B]; linarith
  let u : ℝ → ℝ := fun t ↦ Real.exp (A * t)
  let v : ℝ → ℝ := fun t ↦ (t - x) ^ (2 * q + 2)
  have hu2_2A : (fun t ↦ u t ^ 2) ∈ MeasureTheory.expGrowthSubmodule (2 * A) := by
    rw [show (fun t ↦ u t ^ 2) = fun t ↦ Real.exp (2 * A * t) by
      ext t; dsimp [u]; rw [← Real.exp_nat_mul]; ring_nf]
    exact MeasureTheory.exp_mem_expGrowthSubmodule (2 * A)
  have hv2_eq : (fun t ↦ v t ^ 2) = fun t ↦ (t - x) ^ (4 * q + 4) := by
    ext t; dsimp [v]; rw [← pow_mul]; ring_nf
  let C_u : ℝ := 1 + max 1 ((2 : ℝ) ^ (1 - j)) * Real.exp (4 * A * x)
  have hCu_pos : 0 < C_u := by dsimp [C_u]; positivity
  have hu_bd : ∀ᶠ n in atTop, szaszMirakjanDurrmeyer n j (fun t ↦ u t ^ 2) x ≤ C_u := by
    filter_upwards [eventually_gt_atTop (4 * A)] with n hn
    have hn2A : 2 * A < n := by linarith
    have hle := abs_szaszMirakjanDurrmeyer_le (by linarith : 0 ≤ 2 * A) hn2A j hu2_2A
      zero_lt_one (fun t _ ↦ by
        dsimp [u]; rw [← Real.exp_nat_mul, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl) hx.le
    have hzpow : ((n - 2 * A) / n) ^ (j - 1) ≤ max 1 ((2 : ℝ) ^ (1 - j)) := by
      rcases le_or_gt 0 (j - 1) with hj | hj
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hj; rw [hm, zpow_natCast]
        exact (pow_le_one₀ (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith))).trans (le_max_left _ _)
      · have hinv : ((n - 2 * A) / n) ^ (j - 1) = (n / (n - 2 * A)) ^ (1 - j) := by
          rw [← inv_div, inv_zpow, ← zpow_neg]; congr 1; ring
        have hle2 : n / (n - 2 * A) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1 - j by omega)
        rw [hinv, hm, zpow_natCast]
        exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hle2 m).trans
          (le_max_right _ _)
    have hexp_le : Real.exp (2 * A * n / (n - 2 * A) * x) ≤ Real.exp (4 * A * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by rw [div_le_iff₀ (by linarith)]; nlinarith) hx.le)
    calc szaszMirakjanDurrmeyer n j (fun t ↦ u t ^ 2) x
      _ ≤ 1 + ((n - 2 * A) / n) ^ (j - 1) * Real.exp (2 * A * n / (n - 2 * A) * x) := by
          linarith [(le_abs_self _).trans hle]
      _ ≤ C_u := by dsimp [C_u]; gcongr
  have hv_bigO : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t ↦ v t ^ 2) x)
      =O[atTop] fun n : ℝ ↦ n ^ (-((2 * q + 2 : ℕ) : ℤ)) := by
    rw [hv2_eq]; refine (centralMoment_isBigO j (4 * q + 4) hx.le).congr' EventuallyEq.rfl ?_
    filter_upwards with n; congr 2; omega
  have hsq_bigO : (fun n : ℝ ↦ (szaszMirakjanDurrmeyer n j (fun t ↦ u t * v t) x) ^ 2)
      =O[atTop] fun n : ℝ ↦ n ^ (-((2 * q + 2 : ℕ) : ℤ)) := by
    rcases hv_bigO.bound with ⟨M_v, hMv⟩
    refine IsBigO.of_bound (C_u * M_v) ?_
    filter_upwards [eventually_gt_atTop B, hu_bd, hMv] with n hnB hu_le hv_le
    have hn0 : 0 < n := hB.trans_lt hnB
    have hv_nn : 0 ≤ szaszMirakjanDurrmeyer n j (fun t ↦ v t ^ 2) x :=
      szaszMirakjanDurrmeyer_nonneg hn0 hx.le j fun t _ ↦ sq_nonneg _
    have hcs := szaszMirakjanDurrmeyer_cauchySchwarz hB hnB j hx.le
      (MeasureTheory.expGrowthSubmodule_mono (by dsimp [B]; linarith) hu2_2A)
      (MeasureTheory.expGrowthSubmodule_mono h1_le_B
        (by rw [hv2_eq]; exact sub_pow_mem_expGrowthSubmodule x _))
      (MeasureTheory.expGrowthSubmodule_mono (by dsimp [B]; linarith)
        (exp_mul_sub_pow_mem_expGrowthSubmodule A x (2 * q + 2)))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, abs_of_nonneg hv_nn, Real.norm_eq_abs] at hv_le
    calc (szaszMirakjanDurrmeyer n j (fun t ↦ u t * v t) x) ^ 2
      _ ≤ C_u * (M_v * |n ^ (-((2 * q + 2 : ℕ) : ℤ))|) :=
          hcs.trans (mul_le_mul hu_le hv_le hv_nn hCu_pos.le)
      _ = C_u * M_v * ‖n ^ (-((2 * q + 2 : ℕ) : ℤ))‖ := by rw [Real.norm_eq_abs]; ring
  have h_uv_bigO : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j (fun t ↦ u t * v t) x)
      =O[atTop] fun n : ℝ ↦ n ^ (-((q + 1 : ℕ) : ℤ)) := by
    refine (hsq_bigO.sqrt
      (eventually_gt_atTop (0 : ℝ) |>.mono fun n hn ↦ (zpow_pos hn _).le)).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      exact Real.sqrt_sq (szaszMirakjanDurrmeyer_nonneg hn hx.le j fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (Even.pow_nonneg (even_two_mul (q + 1)) _))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      rw [show (-((2 * q + 2 : ℕ) : ℤ)) = (-((q + 1 : ℕ) : ℤ)) * 2 by omega,
        zpow_mul, zpow_two, Real.sqrt_mul_self (zpow_pos hn _).le]
  exact h_uv_bigO.trans_isLittleO (zpow_isLittleO_zpow (by omega))

/-- Higher-order asymptotic expansion for $S_{n,j}$ (`[Snj2, Theorem 25]` at L880–887), proved
directly under standard Lean axioms via Peano Taylor expansion and Cauchy–Schwarz: for $q \ge 1$,
$h \in E$, $x > 0$, and $h$ of class $C^{2q}$ at $x$,
$$(S_{n,j} h)(x) - h(x) - \sum_{k=1}^q \frac{1}{k!\,n^k} (\mathcal{D}_j^2)^k h(x)
  = o(n^{-q}) \qquad (n \to \infty).$$ -/
theorem asymptoticExpansion_szaszMirakjanDurrmeyer (j : ℤ) {q : ℕ} (hq : 1 ≤ q)
    {h : ℝ → ℝ} (hhE : h ∈ expGrowthUnionSubmodule) {x : ℝ} (hx : 0 < x)
    (hc : ContDiffAt ℝ ((2 * q : ℕ) : WithTop ℕ∞) h x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j h x - h x -
      ∑ k ∈ Finset.Icc 1 q, (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] h x)
      =o[atTop] fun n : ℝ ↦ n ^ (-((q : ℤ))) := by
  let P : ℝ → ℝ := taylorWithinEval h (2 * q) Set.univ x
  let R : ℝ → ℝ := fun t ↦ h t - P t
  have hP_mem1 : P ∈ MeasureTheory.expGrowthSubmodule 1 := by
    rw [show P = ∑ m ∈ Finset.range (2 * q + 1),
        ((m.factorial : ℝ)⁻¹ * iteratedDeriv m h x) • fun t : ℝ ↦ (t - x) ^ m by
      ext t; dsimp [P]; rw [Calculus.taylorWithinEval_univ_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring]
    exact (MeasureTheory.expGrowthSubmodule 1).sum_mem fun m _ ↦
      (MeasureTheory.expGrowthSubmodule 1).smul_mem _ (sub_pow_mem_expGrowthSubmodule x m)
  rcases mem_expGrowthUnionSubmodule_iff.mp hhE with ⟨A₀, hA₀, hhA₀⟩
  let A : ℝ := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A := by linarith
  have hPA : P ∈ MeasureTheory.expGrowthSubmodule A :=
    MeasureTheory.expGrowthSubmodule_mono hA1 hP_mem1
  have hRA : R ∈ MeasureTheory.expGrowthSubmodule A :=
    (MeasureTheory.expGrowthSubmodule A).sub_mem
      (MeasureTheory.expGrowthSubmodule_mono (le_max_left _ _) hhA₀) hPA
  have hR_asymp : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j R x)
      =o[atTop] fun n : ℝ ↦ n ^ (-((q : ℤ))) := by
    let B : ℝ := 2 * A + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have h1_le_B : 1 ≤ B := by dsimp [B]; linarith
    have hRB : R ∈ MeasureTheory.expGrowthSubmodule B :=
      MeasureTheory.expGrowthSubmodule_mono (by dsimp [B]; linarith) hRA
    have hRB' := MeasureTheory.mem_expGrowthSubmodule_iff.mp hRB
    rcases hRB'.exists_bound with ⟨K_B, hKB, hbdB⟩
    have hR_absB : (fun t ↦ |R t|) ∈ MeasureTheory.expGrowthSubmodule B :=
      MeasureTheory.mem_expGrowthSubmodule_iff.mpr ((MeasureTheory.hasExpGrowthOnIci_iff B _).mpr
        ⟨hRB'.locallyIntegrableOn.norm, K_B, hKB,
          fun t ht ↦ by simpa only [abs_abs] using hbdB t ht⟩)
    rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hRA).exists_bound with ⟨K_R, hKR, hbdR⟩
    have h_cauchy := exp_mul_sub_pow_isLittleO j q hA1 hx
    rcases (centralMoment_isBigO j (2 * q) hx.le).bound with ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    let ε' : ℝ := ε / (2 * M)
    have hε' : 0 < ε' := by positivity
    have hpeano : R =o[𝓝 x] fun t ↦ (t - x) ^ (2 * q) :=
      Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt
        (fun _ ↦ Calculus.contDiffAt_hasIteratedDerivAt hc) (fun hq0 ↦ absurd hq0 (by omega))
    rcases Metric.nhds_basis_ball.eventually_iff.mp ((Asymptotics.isLittleO_iff.mp hpeano) hε')
      with ⟨δ, hδ, hδ_bound⟩
    let C : ℝ := K_R * δ ^ (-((2 * q + 2 : ℕ) : ℤ))
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have h_ptwise : ∀ t ≥ 0, |R t| ≤
        ε' * (t - x) ^ (2 * q) + C * (Real.exp (A * t) * (t - x) ^ (2 * q + 2)) := by
      intro t ht
      by_cases htx : |t - x| < δ
      · have h1 : |R t| ≤ ε' * |(t - x) ^ (2 * q)| :=
          hδ_bound (by simpa [Real.dist_eq] using htx)
        rw [abs_of_nonneg (Even.pow_nonneg (even_two_mul q) (t - x))] at h1
        have hpow2 : 0 ≤ (t - x) ^ (2 * q + 2) := by
          rw [show 2 * q + 2 = 2 * (q + 1) by omega]
          exact Even.pow_nonneg (even_two_mul (q + 1)) _
        linarith [mul_nonneg hC_nn (mul_nonneg (Real.exp_pos (A * t)).le hpow2)]
      · have h1 : 1 ≤ (|t - x| / δ) ^ (2 * q + 2) :=
          one_le_pow₀ ((one_le_div hδ).mpr (not_lt.mp htx))
        have h2 : 1 ≤ δ ^ (-((2 * q + 2 : ℕ) : ℤ)) * (t - x) ^ (2 * q + 2) := by
          have hpow : |t - x| ^ (2 * q + 2) = (t - x) ^ (2 * q + 2) := by
            rw [pow_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul (q + 1)) _)]
          calc (1 : ℝ) ≤ (|t - x| / δ) ^ (2 * q + 2) := h1
            _ = δ ^ (-((2 * q + 2 : ℕ) : ℤ)) * (t - x) ^ (2 * q + 2) := by
                rw [div_pow, hpow, zpow_neg, zpow_natCast]; ring
        calc |R t|
          _ ≤ K_R * Real.exp (A * t) := hbdR t ht
          _ ≤ (K_R * Real.exp (A * t)) *
                (δ ^ (-((2 * q + 2 : ℕ) : ℤ)) * (t - x) ^ (2 * q + 2)) :=
              le_mul_of_one_le_right (by positivity) h2
          _ = C * (Real.exp (A * t) * (t - x) ^ (2 * q + 2)) := by dsimp [C]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε'.le (Even.pow_nonneg (even_two_mul q) _))
    have h_cauchy_eps := (Asymptotics.isLittleO_iff.mp (h_cauchy.const_mul_left C))
      (show (0 : ℝ) < ε / 2 by positivity)
    filter_upwards [eventually_gt_atTop B, hM₀, h_cauchy_eps] with n hnB hM_bd hc_bd
    have hn0 : 0 < n := hB.trans_lt hnB
    have h1 := szaszMirakjanDurrmeyer_abs_le hB hnB j hx.le hRB hR_absB
    have hm1 : (ε' • fun t ↦ (t - x) ^ (2 * q)) ∈ MeasureTheory.expGrowthSubmodule B :=
      (MeasureTheory.expGrowthSubmodule B).smul_mem ε'
        (MeasureTheory.expGrowthSubmodule_mono h1_le_B (sub_pow_mem_expGrowthSubmodule x (2 * q)))
    have hm2 : (C • fun t ↦ Real.exp (A * t) * (t - x) ^ (2 * q + 2)) ∈
        MeasureTheory.expGrowthSubmodule B :=
      (MeasureTheory.expGrowthSubmodule B).smul_mem C
        (MeasureTheory.expGrowthSubmodule_mono (by dsimp [B]; linarith)
          (exp_mul_sub_pow_mem_expGrowthSubmodule A x (2 * q + 2)))
    have h2 := szaszMirakjanDurrmeyer_mono hB hnB hx.le j hR_absB
      ((MeasureTheory.expGrowthSubmodule B).add_mem hm1 hm2) h_ptwise
    rw [szaszMirakjanDurrmeyer_add hB hnB j hm1 hm2,
      szaszMirakjanDurrmeyer_smul, szaszMirakjanDurrmeyer_smul] at h2
    rw [show (((2 * q + 1) / 2 : ℕ) : ℤ) = (q : ℤ) by congr 1; omega] at hM_bd
    have h_m_nn : 0 ≤ szaszMirakjanDurrmeyer n j (fun t ↦ (t - x) ^ (2 * q)) x :=
      szaszMirakjanDurrmeyer_nonneg hn0 hx.le j fun t _ ↦ Even.pow_nonneg (even_two_mul q) _
    rw [Real.norm_eq_abs, abs_of_nonneg h_m_nn, Real.norm_eq_abs] at hM_bd
    have h_term1 : ε' * szaszMirakjanDurrmeyer n j (fun t ↦ (t - x) ^ (2 * q)) x ≤
        ε / 2 * ‖n ^ (-((q : ℤ)))‖ := by
      rw [Real.norm_eq_abs]
      calc ε' * szaszMirakjanDurrmeyer n j (fun t ↦ (t - x) ^ (2 * q)) x
        _ ≤ ε' * (M * |n ^ (-((q : ℤ)))|) := by
            gcongr
            exact hM_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        _ = ε / 2 * |n ^ (-((q : ℤ)))| := by dsimp [ε']; field_simp [hM_pos.ne']
    have h_term2 : C * szaszMirakjanDurrmeyer n j
        (fun t ↦ Real.exp (A * t) * (t - x) ^ (2 * q + 2)) x ≤ ε / 2 * ‖n ^ (-((q : ℤ)))‖ :=
      (le_abs_self _).trans hc_bd
    rw [Real.norm_eq_abs]; linarith
  have hS_split : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j h x - h x -
      ∑ k ∈ Finset.Icc 1 q,
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] h x) =ᶠ[atTop]
      fun n : ℝ ↦ (szaszMirakjanDurrmeyer n j P x - h x -
        ∑ k ∈ Finset.Icc 1 q, (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] h x) +
        szaszMirakjanDurrmeyer n j R x := by
    filter_upwards [eventually_gt_atTop A] with n hn
    rw [show h = P + R from funext fun t ↦ by dsimp [R]; ring,
      szaszMirakjanDurrmeyer_add hA0 hn j hPA hRA x]; ring
  exact ((taylorPoly_asymptotic j hx hc).add hR_asymp).congr' hS_split.symm EventuallyEq.rfl

/-- Voronovskaja formula in $o(1/n)$ form (`q = 1` of
`asymptoticExpansion_szaszMirakjanDurrmeyer`). -/
theorem voronovskaja_szaszMirakjanDurrmeyer_isLittleO (j : ℤ) {h : ℝ → ℝ}
    (hhE : h ∈ expGrowthUnionSubmodule) {x : ℝ} (hx : 0 < x) (hc2 : ContDiffAt ℝ 2 h x) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j h x - h x - n⁻¹ * diffOp2 j h x)
      =o[atTop] fun n : ℝ ↦ n⁻¹ := by
  have h1 := asymptoticExpansion_szaszMirakjanDurrmeyer j (q := 1) le_rfl hhE hx
    (by simpa using hc2)
  exact h1.congr' (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)

/-- Voronovskaja formula for $S_{n,j}$ (L842–848): for $h \in E$, $x > 0$, and $h$ of class
$C^2$ at $x$, $\lim_{n \to \infty} \bigl(n((S_{n,j} h)(x) - h(x)) - (\mathcal{D}_j^2 h)(x)\bigr)
= 0$. -/
theorem voronovskaja_szaszMirakjanDurrmeyer (j : ℤ) {h : ℝ → ℝ}
    (hhE : h ∈ expGrowthUnionSubmodule) {x : ℝ} (hx : 0 < x) (hc2 : ContDiffAt ℝ 2 h x) :
    Tendsto (fun n : ℝ ↦ n * (szaszMirakjanDurrmeyer n j h x - h x) - diffOp2 j h x)
      atTop (𝓝 0) := by
  have hlo := (isBigO_refl id atTop).mul_isLittleO
    (voronovskaja_szaszMirakjanDurrmeyer_isLittleO j hhE hx hc2)
  rw [← isLittleO_one_iff ℝ]
  refine hlo.congr' ?_ (eventually_gt_atTop (0 : ℝ) |>.mono fun n hn ↦ mul_inv_cancel₀ hn.ne')
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  dsimp [id]; field_simp [hn.ne']

end AsymptoticExpansion

/-! ### 2. Spectral Connections Between $S_{n,j}$ and $\mathcal{D}_j^2$ (Theorems 15 and 16) -/

section SpectralTheorems

/-- Theorem 15 (L834–839): if $h \in C^2(0, \infty) \cap E$ satisfies
$(S_{n,j} h)(x) = e^{p/n} h(x)$ on $(0, \infty)$ for infinitely many positive integers $n$, then
$(\mathcal{D}_j^2 h)(x) = p h(x)$ for all $x > 0$. -/
theorem diffOp2_eigen_of_infinite_eigen (j : ℤ) (p : ℝ) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Set.Ioi 0)) (hhE : h ∈ expGrowthUnionSubmodule)
    (hinf : {n : ℕ | 0 < n ∧
      ∀ x > 0, szaszMirakjanDurrmeyer n j h x = Real.exp (p / n) * h x}.Infinite) :
    ∀ x > 0, diffOp2 j h x = p * h x := by
  intro x hx
  have hvor := voronovskaja_szaszMirakjanDurrmeyer j hhE hx (hc2.contDiffAt (Ioi_mem_nhds hx))
  have hexp_lim : Tendsto (fun n : ℝ ↦ n * (Real.exp (p / n) * h x - h x) - p * h x)
      atTop (𝓝 0) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (p * t)) p 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul p).exp).congr_deriv (by simp)
    have hlim : Tendsto (fun t : ℝ ↦ (Real.exp (p * t) - 1) / t) (𝓝[≠] 0) (𝓝 p) := by
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
    have hinv : Tendsto (fun n : ℝ ↦ n⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
        eventually_gt_atTop (0 : ℝ) |>.mono fun n hn ↦ inv_ne_zero hn.ne'⟩
    have hcomp : Tendsto (fun n : ℝ ↦ n * (Real.exp (p / n) - 1)) atTop (𝓝 p) := by
      refine (hlim.comp hinv).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      simp [Function.comp_apply, div_eq_mul_inv, inv_inv]; ring
    simpa [sub_self] using ((hcomp.mul_const (h x)).sub_const (p * h x)).congr fun n ↦ by ring
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop] at hvor hexp_lim
  obtain ⟨N₁, hN₁⟩ := hvor (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hexp_lim (ε / 2) (half_pos hε)
  obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (Nat.ceil (max N₁ N₂))
  have hmax : max N₁ N₂ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_gt.le)
  have h1 := hN₁ n ((le_max_left _ _).trans hmax)
  have h2 := hN₂ n ((le_max_right _ _).trans hmax)
  rw [Real.dist_eq, sub_zero, hn_mem.2 x hx] at h1
  rw [Real.dist_eq, sub_zero] at h2; rw [Real.dist_eq]
  calc |diffOp2 j h x - p * h x|
    _ = |-(n * (Real.exp (p / n) * h x - h x) - diffOp2 j h x) +
          (n * (Real.exp (p / n) * h x - h x) - p * h x)| := by ring_nf
    _ ≤ |-(n * (Real.exp (p / n) * h x - h x) - diffOp2 j h x)| +
          |n * (Real.exp (p / n) * h x - h x) - p * h x| := abs_add_le _ _
    _ = |n * (Real.exp (p / n) * h x - h x) - diffOp2 j h x| +
          |n * (Real.exp (p / n) * h x - h x) - p * h x| := by rw [abs_neg]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
    _ = ε := add_halves ε

/-- Elliptic regularity bootstrapping for $\mathcal{D}_j^2 h = p h$: any $C^2(0, \infty)$
eigenfunction of $\mathcal{D}_j^2$ on $(0, \infty)$ is $C^\infty(0, \infty)$. -/
theorem diffOp2_eigen_contDiffOn_top (j : ℤ) (p : ℝ) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Set.Ioi 0)) (heig : ∀ x > 0, diffOp2 j h x = p * h x) :
    ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioi 0) := by
  rw [contDiffOn_infty]
  have hnat : ∀ m : ℕ, ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) h (Ioi 0) := fun m ↦ by
    induction m with
    | zero => simpa using hc2
    | succ m ih =>
      have hdiff_h : DifferentiableOn ℝ h (Ioi 0) := ih.differentiableOn (by norm_cast)
      have hcd_d1 : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv h) (Ioi 0) :=
        ih.deriv_of_isOpen isOpen_Ioi (by norm_cast)
      have hdiff_d1 : DifferentiableOn ℝ (deriv h) (Ioi 0) :=
        hcd_d1.differentiableOn (by norm_cast)
      have hcd_d2 : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv (deriv h)) (Ioi 0) := by
        have heq : EqOn (deriv (deriv h))
            (fun t ↦ (p * h t - (1 - (j : ℝ)) * deriv h t) / t) (Ioi 0) := fun t ht ↦ by
          have hode := heig t ht
          rw [diffOp2_eq_deriv_of_pos j h ht, iteratedDeriv_succ, iteratedDeriv_one] at hode
          field_simp [ne_of_gt ht]; linarith
        exact (((contDiffOn_const.mul (ih.of_le (by norm_cast; omega))).sub
          (contDiffOn_const.mul hcd_d1)).div contDiffOn_id fun t ht ↦ ne_of_gt ht).congr heq
      have hcd_d1_succ : ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (deriv h) (Ioi 0) :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
          ⟨hdiff_d1, fun hω ↦ absurd hω (by simp), hcd_d2⟩
      exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        ⟨hdiff_h, fun hω ↦ absurd hω (by simp), hcd_d1_succ⟩
  intro n; exact (hnat n).of_le (by norm_cast; omega)

/-- Iteration of the eigenvalue equation: for any $C^2(0, \infty)$ eigenfunction $h$ of
$\mathcal{D}_j^2$ with eigenvalue $p$, $(\mathcal{D}_j^2)^k h(x) = p^k h(x)$ for all
$k \in \mathbb{N}$ and $x > 0$. -/
theorem iterate_diffOp2_eigen (j : ℤ) (p : ℝ) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Set.Ioi 0)) (heig : ∀ x > 0, diffOp2 j h x = p * h x)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (diffOp2 j)^[k] h x = p ^ k * h x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have heq : (diffOp2 j)^[k] h =ᶠ[𝓝 x] fun t ↦ p ^ k * h t :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun t ht ↦ ih ht
    have h1 : DifferentiableAt ℝ h x :=
      ((hc2.contDiffAt (Ioi_mem_nhds hx)).of_le (by norm_cast)).differentiableAt (by simp)
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (deriv h) (Ioi 0) :=
      hc2.deriv_of_isOpen isOpen_Ioi (by norm_cast)
    have h2 : DifferentiableAt ℝ (deriv h) x :=
      ((hcd1.contDiffAt (Ioi_mem_nhds hx)).of_le (by norm_cast)).differentiableAt (by simp)
    have hder_eq : deriv (fun t ↦ p ^ k * h t) =ᶠ[𝓝 x] fun t ↦ p ^ k * deriv h t :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun t ht ↦ deriv_const_mul (p ^ k)
        (((hc2.contDiffAt (Ioi_mem_nhds ht)).of_le (by norm_cast)).differentiableAt (by simp))
    rw [iterate_succ_apply', diffOp2_eventuallyEq_of_pos j hx heq,
      diffOp2_eq_deriv_of_pos j _ hx, iteratedDeriv_succ, iteratedDeriv_one,
      deriv_const_mul (p ^ k) h1, hder_eq.deriv_eq, deriv_const_mul (p ^ k) h2]
    have hode := heig x hx
    rw [diffOp2_eq_deriv_of_pos j h hx, iteratedDeriv_succ, iteratedDeriv_one] at hode
    calc (1 - (j : ℝ)) * (p ^ k * deriv h x) + x * (p ^ k * deriv (deriv h) x)
      _ = p ^ k * ((1 - (j : ℝ)) * deriv h x + x * deriv (deriv h) x) := by ring
      _ = p ^ k * (p * h x) := by rw [hode]
      _ = p ^ (k + 1) * h x := by rw [pow_succ]; ring

/-- Theorem 16 (L867–876): if $h \in C^2(0, \infty) \cap E$ satisfies
$(\mathcal{D}_j^2 h)(x) = p h(x)$ for all $x > 0$, then for every $x > 0$ and every $c > 0$,
$$(S_{n,j} h)(x) = e^{p/n} h(x) + o(n^{-c}) \qquad (n \to \infty).$$ -/
theorem szaszMirakjanDurrmeyer_asymptotic_of_diffOp2_eigen (j : ℤ) (p : ℝ) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Set.Ioi 0)) (hhE : h ∈ expGrowthUnionSubmodule)
    (heig : ∀ x > 0, diffOp2 j h x = p * h x) {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j h x - Real.exp (p / n) * h x)
      =o[atTop] fun n : ℝ ↦ n ^ (-c) := by
  let q : ℕ := Nat.ceil c
  have hq : 1 ≤ q := Nat.ceil_pos.mpr hc
  have hcq : c ≤ (q : ℝ) := Nat.le_ceil c
  have hc_top := diffOp2_eigen_contDiffOn_top j p hc2 heig
  have hcd_q : ContDiffAt ℝ ((2 * q : ℕ) : WithTop ℕ∞) h x :=
    (hc_top.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (Ioi_mem_nhds hx)
  have hexp_asymp := asymptoticExpansion_szaszMirakjanDurrmeyer j hq hhE hx hcd_q
  have h_sum_eq (n : ℝ) :
      (h x + ∑ k ∈ Finset.Icc 1 q,
        (k.factorial : ℝ)⁻¹ * n ^ (-((k : ℤ))) * (diffOp2 j)^[k] h x) =
      (∑ k ∈ Finset.range (q + 1), (p / n) ^ k / (k.factorial : ℝ)) * h x := by
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      add_comm _ 1, add_mul, one_mul, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one, add_tsub_cancel_right]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_comm 1 k, iterate_diffOp2_eigen j p hc2 heig (k + 1) hx, div_pow, zpow_neg,
      zpow_natCast]
    ring
  have h1 : (fun n : ℝ ↦ szaszMirakjanDurrmeyer n j h x -
      (∑ k ∈ Finset.range (q + 1), (p / n) ^ k / (k.factorial : ℝ)) * h x)
      =o[atTop] fun n : ℝ ↦ n ^ (-c) :=
    (hexp_asymp.trans_isBigO (zpow_isBigO_rpow_neg hcq)).congr
      (fun n ↦ by rw [← h_sum_eq n]; ring) (fun _ ↦ rfl)
  have h_exp_tail : (fun n : ℝ ↦ (Real.exp (p / n) -
      ∑ k ∈ Finset.range (q + 1), (p / n) ^ k / (k.factorial : ℝ)) * h x)
      =o[atTop] fun n : ℝ ↦ n ^ (-c) := by
    let C : ℝ := |h x| * |p| ^ (q + 1) * (((q + 1).succ : ℝ) / (((q + 1).factorial : ℝ) *
      ((q + 1 : ℕ) : ℝ)))
    have hbd : (fun n : ℝ ↦ (Real.exp (p / n) -
        ∑ k ∈ Finset.range (q + 1), (p / n) ^ k / (k.factorial : ℝ)) * h x)
        =O[atTop] fun n : ℝ ↦ n ^ (-(((q + 1 : ℕ) : ℤ))) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop (max 1 |p|)] with n hn
      have hn0 : 0 < n := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
      have hpn : |p / n| ≤ 1 := by
        rw [abs_div, abs_of_pos hn0, div_le_one hn0]; exact (le_max_right _ _).trans hn
      have hexp := Real.exp_bound hpn (Nat.succ_pos q)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (zpow_pos hn0 _),
        zpow_neg, zpow_natCast]
      calc |Real.exp (p / n) -
            ∑ k ∈ Finset.range (q + 1), (p / n) ^ k / (k.factorial : ℝ)| * |h x|
        _ ≤ (|p / n| ^ (q + 1) * (((q + 1).succ : ℝ) /
              (((q + 1).factorial : ℝ) * ((q + 1 : ℕ) : ℝ)))) * |h x| :=
            mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
        _ = C * (n ^ (q + 1))⁻¹ := by rw [abs_div, abs_of_pos hn0, div_pow]; dsimp [C]; ring
    exact hbd.trans_isLittleO (zpow_isLittleO_rpow_neg (by push_cast; linarith))
  exact (h1.sub h_exp_tail).congr (fun n ↦ by ring) (fun _ ↦ rfl)

end SpectralTheorems

end Papers.arxiv_2407_21722
