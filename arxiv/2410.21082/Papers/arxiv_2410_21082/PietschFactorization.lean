module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, E. A. Sánchez Pérez, S. Sanjuan,
   "Eccentric $p-$summing Lipschitz operators and integral inequalities on metric spaces and
   graphs", arXiv:2410.21082, https://arxiv.org/abs/2410.21082. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21082.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Pietsch-Type Integral Factorization of Eccentric $p$-Summing Operators

Formalization of Section 3 of R. Arnau, E. A. Sánchez Pérez, and S. Sanjuan,
*Eccentric $p$-summing Lipschitz operators and integral inequalities on metric spaces and graphs*,
`arXiv:2410.21082v1` (lines 338–517), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_21082.exists_rieszMeasure_kernel_domination`: general Pietsch-type Borel
  regular probability measure domination on a nonempty compact subset $K \subseteq M$ via
  Hahn–Banach separation on $C(K, \mathbb{R})$ and `RealRMK.rieszMeasure`.
* `Papers.arxiv_2410_21082.pietfunc_iff` and
  `Papers.arxiv_2410_21082.lipschitzWith_of_pietfunc`: Theorem `pietfunc` characterizing
  $K$-eccentric $p$-summing functionals via integral inequalities with respect to a Borel regular
  probability measure on $K$.
* `Papers.arxiv_2410_21082.eccentricDistLpMap` and
  `Papers.arxiv_2410_21082.exists_lipschitz_factorization_through_lp`: the $1$-Lipschitz
  distance embedding $i_d : M \to L^p(\mu)$ and commutative Lipschitz factorization
  $f = \widehat{f} \circ i_d$ through $S = \mathrm{range}(i_d) \subseteq L^p(\mu)$.
* `Papers.arxiv_2410_21082.isEccentricPSummingOn_iff_integral`: Remark `remp` extending the
  integral domination characterization to vector-valued operators $T : M \to N$.
* `Papers.arxiv_2410_21082.pietsup_iff`,
  `Papers.arxiv_2410_21082.isEccentricallyPApproximatingOn_of_pietsup_lip0`, and
  `Papers.arxiv_2410_21082.exists_lipschitz_factorization_comp_through_lp`: Corollary `pietsup`
  and the induced commutative Lipschitz factorization for compositions $f \circ T$.
* `Papers.arxiv_2410_21082.eccentricallyPApproximating_integral_domination`: integral domination
  characterization for $(K_1, K_2)$-eccentrically $p$-approximating operators between compact sets
  $K_1 \subseteq M$ and $K_2 \subseteq N$.

## Source correspondence

* Theorem `pietfunc` (`arXiv:2410.21082v1`, lines 338–352)
* Factorization diagram (`arXiv:2410.21082v1`, lines 410–424)
* Remark `remp` (`arXiv:2410.21082v1`, lines 430–447)
* Corollary `pietsup` and diagram (`arXiv:2410.21082v1`, lines 453–481)
* Remark on $(K_1, K_2)$-eccentrically $p$-approximating operators (lines 485–517)

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2410_21082

section Helpers

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun w ↦ ∑ i ∈ s, f i w) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fintype_sum_real {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ w, (∑ i, f i w) ∂μ = ∑ i, ∫ w, f i w ∂μ := by
  classical
  have h : ∀ s : Finset ι, ∫ w, (∑ i ∈ s, f i w) ∂μ = ∑ i ∈ s, ∫ w, f i w ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a) (integrable_finset_sum_real t fun i _ ↦ hf i), ih]
  exact h Finset.univ

end Helpers

section SeparationAndRiesz

private noncomputable def kernelDefect {M : Type*} [MetricSpace M] (K : Set M)
    {p : ℝ} (hp : 0 ≤ p) (C : ℝ) (Φ : M → M → ℝ) (x y : M) : C(K, ℝ) where
  toFun w := Φ x y - C ^ p * |dist x w.1 - dist y w.1| ^ p
  continuous_toFun := by
    have hx : Continuous fun w : K ↦ dist x w.1 :=
      continuous_const.dist continuous_subtype_val
    have hy : Continuous fun w : K ↦ dist y w.1 :=
      continuous_const.dist continuous_subtype_val
    exact continuous_const.sub
      (continuous_const.mul ((hx.sub hy).abs.rpow_const fun _ ↦ Or.inr hp))

private lemma kernelDefect_apply {M : Type*} [MetricSpace M] (K : Set M)
    {p : ℝ} (hp : 0 ≤ p) (C : ℝ) (Φ : M → M → ℝ) (x y : M) (w : K) :
    kernelDefect K hp C Φ x y w = Φ x y - C ^ p * |dist x w.1 - dist y w.1| ^ p := rfl

private lemma abs_kernelDefect_le {M : Type*} [MetricSpace M] (K : Set M)
    {p : ℝ} (hp : 0 ≤ p) {C : ℝ} (hC : 0 ≤ C) {Φ : M → M → ℝ}
    (hΦ_nonneg : ∀ x y, 0 ≤ Φ x y) (x y : M) (w : K) :
    |kernelDefect K hp C Φ x y w| ≤ C ^ p * dist x y ^ p + Φ x y := by
  rw [kernelDefect_apply]
  have h1 : 0 ≤ C ^ p * |dist x w.1 - dist y w.1| ^ p :=
    mul_nonneg (Real.rpow_nonneg hC p) (Real.rpow_nonneg (abs_nonneg _) p)
  have h2 : C ^ p * |dist x w.1 - dist y w.1| ^ p ≤ C ^ p * dist x y ^ p :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_dist_sub_le x y w.1) hp)
      (Real.rpow_nonneg hC p)
  calc
    |Φ x y - C ^ p * |dist x w.1 - dist y w.1| ^ p|
        ≤ |Φ x y| + |C ^ p * |dist x w.1 - dist y w.1| ^ p| := abs_sub _ _
    _ = Φ x y + C ^ p * |dist x w.1 - dist y w.1| ^ p := by
        rw [abs_of_nonneg (hΦ_nonneg x y), abs_of_nonneg h1]
    _ ≤ C ^ p * dist x y ^ p + Φ x y := by linarith

/-- General Pietsch-type kernel domination on a nonempty compact subset $K \subseteq M$: if a
nonnegative kernel $\Phi : M \times M \to \mathbb{R}_{\ge 0}$ satisfies finite-sequence domination
by $C^p \sup_{w \in K} \sum_{i=1}^n |d(x_i, w) - d(y_i, w)|^p$, then there exists a Borel regular
probability measure $\mu$ on $K$ dominating $\Phi(x, y)$ pointwise by
$C^p \int_K |d(x, w) - d(y, w)|^p \, d\mu(w)$. -/
theorem exists_rieszMeasure_kernel_domination
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C) {Φ : M → M → ℝ}
    (hΦ_nonneg : ∀ x y, 0 ≤ Φ x y)
    (hΦ_dom : ∀ (n : ℕ) (x y : Fin n → M),
      ∑ i, Φ (x i) (y i) ≤
        C ^ p * sSup (Set.range fun w : K ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p)) :
    let _ : MeasurableSpace K := borel K
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ x y : M, Φ x y ≤ C ^ p * ∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ := by
  dsimp only
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hKne.to_subtype
  have hp0 : 0 ≤ p := by linarith
  let P : Set C(K, ℝ) := {g : C(K, ℝ) | ∀ w : K, 0 < g w}
  let C_cone : Set C(K, ℝ) :=
    {g : C(K, ℝ) | ∃ (n : ℕ) (x y : Fin n → M) (a : Fin n → ℝ),
      (∀ i, 0 ≤ a i) ∧ ∀ w : K, g w ≤ ∑ i, a i * kernelDefect K hp0 C Φ (x i) (y i) w}
  have hP_conv : Convex ℝ P := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab w
    change 0 < a * g₁ w + b * g₂ w
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simpa using hg₂ w
    · have h1 : 0 < a * g₁ w := mul_pos ha' (hg₁ w)
      have h2 : 0 ≤ b * g₂ w := mul_nonneg hb (hg₂ w).le
      linarith
  have hP_open : IsOpen P := by
    rw [Metric.isOpen_iff]
    intro g₀ hg₀
    obtain ⟨w₀, -, hw₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty g₀.continuous.continuousOn
    refine ⟨g₀ w₀, hg₀ w₀, fun g hg w ↦ ?_⟩
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff (hg₀ w₀)] at hg
    have h1 : dist (g w) (g₀ w) < g₀ w₀ := hg w
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    have h2 : g₀ w₀ ≤ g₀ w := hw₀ (Set.mem_univ w)
    linarith
  have hC_conv : Convex ℝ C_cone := by
    rintro g₁ ⟨n₁, x₁, y₁, a₁, ha₁, hg₁⟩ g₂ ⟨n₂, x₂, y₂, a₂, ha₂, hg₂⟩ u v hu hv _
    refine ⟨n₁ + n₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂,
      Fin.addCases (fun i ↦ u * a₁ i) (fun j ↦ v * a₂ j),
      Fin.addCases (fun i ↦ by simpa using mul_nonneg hu (ha₁ i))
        (fun j ↦ by simpa using mul_nonneg hv (ha₂ j)), ?_⟩
    intro w
    change u * g₁ w + v * g₂ w ≤ _
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hg₁ w) hu)
      (mul_le_mul_of_nonneg_left (hg₂ w) hv)
  have hDisj : Disjoint P C_cone := by
    rw [Set.disjoint_left]
    rintro g hgP ⟨n, x, y, a, ha, hgC⟩
    obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
    set δ : ℝ := g w₀
    have hδ : 0 < δ := hgP w₀
    have hδ_le : ∀ w : K, δ ≤ g w := fun w ↦ hw₀ (Set.mem_univ w)
    let B : ℝ := ∑ i : Fin n, (C ^ p * dist (x i) (y i) ^ p + Φ (x i) (y i)) + 1
    have hB : 0 < B := by
      have hsum : 0 ≤ ∑ i : Fin n, (C ^ p * dist (x i) (y i) ^ p + Φ (x i) (y i)) :=
        Finset.sum_nonneg fun i _ ↦
          add_nonneg (mul_nonneg (Real.rpow_nonneg hC p) (Real.rpow_nonneg dist_nonneg p))
            (hΦ_nonneg (x i) (y i))
      linarith
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (B / δ)
    have hN_pos : 0 < (N : ℝ) := lt_trans (div_pos hB hδ) hN_gt
    have hN_gt' : B < δ * (N : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp hN_gt
    have hBN : B / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).mpr hN_gt'
    let m : Fin n → ℕ := fun i ↦ ⌊(N : ℝ) * a i⌋₊
    have hm_le : ∀ i, (m i : ℝ) / N ≤ a i := by
      intro i
      rw [div_le_iff₀ hN_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg hN_pos.le (ha i))
    have hm_gt : ∀ i, a i - (m i : ℝ) / N < 1 / N := by
      intro i
      have hfl : (N : ℝ) * a i < 1 + (m i : ℝ) := by
        rw [add_comm]
        exact Nat.lt_floor_add_one ((N : ℝ) * a i)
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos, mul_comm]
      exact hfl
    have hrat_pos : ∀ w : K, 0 < ∑ i, ((m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w := by
      intro w
      have herr : ∑ i, (a i - (m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w < δ := by
        calc
          ∑ i, (a i - (m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w
              ≤ ∑ i, |(a i - (m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w| :=
                Finset.sum_le_sum fun i _ ↦ le_abs_self _
          _ ≤ ∑ i, (1 / (N : ℝ)) * (C ^ p * dist (x i) (y i) ^ p + Φ (x i) (y i)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm_le i))]
                exact mul_le_mul (hm_gt i).le (abs_kernelDefect_le K hp0 hC hΦ_nonneg _ _ w)
                  (abs_nonneg _) (by positivity)
          _ = (∑ i, (C ^ p * dist (x i) (y i) ^ p + Φ (x i) (y i))) / N := by
                rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
          _ ≤ B / N := div_le_div_of_nonneg_right (by simp [B]) hN_pos.le
          _ < δ := hBN
      have hsplit : ∑ i, a i * kernelDefect K hp0 C Φ (x i) (y i) w -
          ∑ i, ((m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w < δ := by
        rw [← Finset.sum_sub_distrib]
        simpa only [sub_mul] using herr
      linarith [hδ_le w, hgC w]
    let ι := (i : Fin n) × Fin (m i)
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let x' : Fin (Fintype.card ι) → M := fun k ↦ x (e k).1
    let y' : Fin (Fintype.card ι) → M := fun k ↦ y (e k).1
    have hsum_rep : ∀ (F : Fin n → ℝ),
        ∑ k : Fin (Fintype.card ι), F (e k).1 = ∑ i : Fin n, (m i : ℝ) * F i := by
      intro F
      rw [Equiv.sum_comp e (fun q : ι ↦ F q.1), Fintype.sum_sigma]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hstrict : ∀ w : K,
        C ^ p * ∑ k, |dist (x' k) w.1 - dist (y' k) w.1| ^ p < ∑ k, Φ (x' k) (y' k) := by
      intro w
      have h1 := mul_pos hN_pos (hrat_pos w)
      rw [Finset.mul_sum] at h1
      have h2 : ∑ i, (N : ℝ) * (((m i : ℝ) / N) * kernelDefect K hp0 C Φ (x i) (y i) w) =
          ∑ i, (m i : ℝ) * kernelDefect K hp0 C Φ (x i) (y i) w := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hN_pos.ne']
      rw [h2] at h1
      simp only [kernelDefect_apply, mul_sub, Finset.sum_sub_distrib, sub_pos,
        mul_left_comm _ (C ^ p), ← Finset.mul_sum] at h1
      have hL := hsum_rep (fun i ↦ Φ (x i) (y i))
      have hR := hsum_rep (fun i ↦ |dist (x i) w.1 - dist (y i) w.1| ^ p)
      rw [← hL, ← hR] at h1
      exact h1
    let h_sup : K → ℝ := fun w ↦ ∑ k, |dist (x' k) w.1 - dist (y' k) w.1| ^ p
    have hh_cont : Continuous h_sup := by
      have hterm : ∀ k : Fin (Fintype.card ι),
          Continuous fun w : K ↦ |dist (x' k) w.1 - dist (y' k) w.1| ^ p := by
        intro k
        have hx : Continuous fun w : K ↦ dist (x' k) w.1 :=
          continuous_const.dist continuous_subtype_val
        have hy : Continuous fun w : K ↦ dist (y' k) w.1 :=
          continuous_const.dist continuous_subtype_val
        exact (hx.sub hy).abs.rpow_const fun _ ↦ Or.inr hp0
      fun_prop
    obtain ⟨w_max, -, hw_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
    have hsup_le : sSup (Set.range h_sup) ≤ h_sup w_max := by
      refine csSup_le (Set.range_nonempty h_sup) ?_
      rintro _ ⟨w, rfl⟩
      exact hw_max (Set.mem_univ w)
    have hdom : ∑ k, Φ (x' k) (y' k) ≤ C ^ p * sSup (Set.range h_sup) :=
      hΦ_dom (Fintype.card ι) x' y'
    have hmul : C ^ p * sSup (Set.range h_sup) ≤ C ^ p * h_sup w_max :=
      mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg hC p)
    have hstrict_max : C ^ p * h_sup w_max < ∑ k, Φ (x' k) (y' k) := hstrict w_max
    linarith
  obtain ⟨φ, u, hφP, hφC⟩ := geometric_hahn_banach_open hP_conv hP_open hC_conv hDisj
  have h0_mem : (0 : C(K, ℝ)) ∈ C_cone :=
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩
  have hu_le : u ≤ 0 := by simpa using hφC 0 h0_mem
  have hφ_neg_P : ∀ g ∈ P, φ g < 0 := fun g hg ↦ lt_of_lt_of_le (hφP g hg) hu_le
  have h1_mem : (1 : C(K, ℝ)) ∈ P := fun _ ↦ zero_lt_one
  have hφ1_neg : φ 1 < 0 := hφ_neg_P 1 h1_mem
  have hφ1_ne : φ 1 ≠ 0 := hφ1_neg.ne
  have hinv_neg : (φ 1)⁻¹ < 0 := inv_lt_zero.mpr hφ1_neg
  have hφ_nonpos : ∀ g : C(K, ℝ), (∀ w : K, 0 ≤ g w) → φ g ≤ 0 := by
    intro g hg
    by_contra hgt
    push Not at hgt
    set ε : ℝ := φ g / (-φ 1)
    have hε : 0 < ε := div_pos hgt (neg_pos.mpr hφ1_neg)
    have hmem : g + ε • (1 : C(K, ℝ)) ∈ P := by
      intro w
      change 0 < g w + ε * 1
      linarith [hg w]
    have hlt := hφ_neg_P (g + ε • (1 : C(K, ℝ))) hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hzero : φ g + ε * φ 1 = 0 := by
      dsimp [ε]
      field_simp [hφ1_ne]
      ring
    linarith
  have hφ_nonneg_C : ∀ g ∈ C_cone, 0 ≤ φ g := by
    rintro g ⟨n, x, y, a, ha, hg⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht_gt⟩ := exists_nat_gt ((u - 1) / φ g)
    have ht_pos : 0 < (t : ℝ) := by
      have : 0 < (u - 1) / φ g := div_pos_of_neg_of_neg (by linarith) hlt
      linarith
    have ht_mem : (t : ℝ) • g ∈ C_cone := by
      refine ⟨n, x, y, fun i ↦ (t : ℝ) * a i, fun i ↦ mul_nonneg ht_pos.le (ha i), fun w ↦ ?_⟩
      change (t : ℝ) * g w ≤ _
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hg w) ht_pos.le
    have h1 := hφC ((t : ℝ) • g) ht_mem
    rw [map_smul, smul_eq_mul] at h1
    have h2 : (t : ℝ) * φ g < u - 1 := by
      have := (div_lt_iff_of_neg hlt).mp ht_gt
      linarith
    linarith
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := (φ 1)⁻¹ * φ f.toContinuousMap
      map_add' f g := by
        have hfg : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
        rw [hfg, map_add, mul_add]
      map_smul' c f := by
        have hcf : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
        rw [hcf, map_smul, smul_eq_mul, RingHom.id_apply]
        ring
      monotone' f g hfg := by
        have hdiff : ∀ w : K, 0 ≤ (g.toContinuousMap - f.toContinuousMap) w :=
          fun w ↦ sub_nonneg.mpr (hfg w)
        have hnonpos := hφ_nonpos (g.toContinuousMap - f.toContinuousMap) hdiff
        rw [map_sub] at hnonpos
        have hprod : 0 ≤ (φ 1)⁻¹ * (φ g.toContinuousMap - φ f.toContinuousMap) :=
          mul_nonneg_of_nonpos_of_nonpos hinv_neg.le hnonpos
        linarith }
  let μ : Measure K := RealRMK.rieszMeasure Λ
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  let f₁ : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have hμ_univ_real : μ.real Set.univ = 1 := by
    have hint := RealRMK.integral_rieszMeasure Λ f₁
    have hf1 : ∀ w : K, (f₁ : K → ℝ) w = 1 := fun _ ↦ rfl
    have hone : (∫ w : K, (f₁ : K → ℝ) w ∂μ) = μ.real Set.univ := by
      simp_rw [hf1]
      simp [Measure.real]
    rw [hone] at hint
    rw [hint]
    change (φ 1)⁻¹ * φ 1 = 1
    exact inv_mul_cancel₀ hφ1_ne
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (μ.real Set.univ) = 1
    rw [hμ_univ_real, ENNReal.ofReal_one]
  refine ⟨μ, hμ_prob, hμ_reg, fun x y ↦ ?_⟩
  let g_xy : C(K, ℝ) := kernelDefect K hp0 C Φ x y
  have hg_mem : g_xy ∈ C_cone :=
    ⟨1, fun _ ↦ x, fun _ ↦ y, fun _ ↦ 1, fun _ ↦ zero_le_one, fun w ↦ by simp [g_xy]⟩
  let f_xy : C_c(K, ℝ) := ⟨g_xy, HasCompactSupport.of_compactSpace g_xy⟩
  have hΛ_le : Λ f_xy ≤ 0 := by
    change (φ 1)⁻¹ * φ g_xy ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (hφ_nonneg_C g_xy hg_mem)
  have hint_le : ∫ w : K, g_xy w ∂μ ≤ 0 := by
    simpa [f_xy] using (RealRMK.integral_rieszMeasure Λ f_xy).trans_le hΛ_le
  have hint_term1 : Integrable (fun _ : K ↦ Φ x y) μ := integrable_const (Φ x y)
  have hint_term2 : Integrable (fun w : K ↦ C ^ p * |dist x w.1 - dist y w.1| ^ p) μ := by
    have hcont : Continuous (fun w : K ↦ C ^ p * |dist x w.1 - dist y w.1| ^ p) :=
      continuous_const.mul
        (((continuous_const.dist continuous_subtype_val).sub
          (continuous_const.dist continuous_subtype_val)).abs.rpow_const fun _ ↦ Or.inr hp0)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub_int :
      ∫ w : K, g_xy w ∂μ =
        Φ x y - C ^ p * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) := by
    change ∫ w : K, (Φ x y - C ^ p * |dist x w.1 - dist y w.1| ^ p) ∂μ = _
    rw [integral_sub hint_term1 hint_term2, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  exact sub_nonpos.mp (hsub_int ▸ hint_le)

end SeparationAndRiesz

section PietFunc

private lemma bddAbove_range_sum_abs_dist_sub_rpow
    {M : Type*} [PseudoMetricSpace M] (K : Set M)
    {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (x y : Fin n → M) :
    BddAbove (Set.range fun w : K ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p) := by
  refine ⟨∑ i : Fin n, dist (x i) (y i) ^ p, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact Finset.sum_le_sum fun i _ ↦
    Real.rpow_le_rpow (abs_nonneg _) (abs_dist_sub_le (x i) (y i) w.1) hp

private lemma rpow_seqEccClose_le_sSup
    {M : Type*} [PseudoMetricSpace M] {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → M) :
    seqEccClose p K x y ^ p ≤
      sSup (Set.range fun w : K ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hKne.to_subtype
  have hp_pos : 0 < p := by linarith
  let g : K → ℝ := fun w ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p
  have hg_nonneg : ∀ w : K, 0 ≤ g w :=
    fun w ↦ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hg_bdd := bddAbove_range_sum_abs_dist_sub_rpow K hp_pos.le x y
  have h1 : seqEccClose p K x y ≤ sSup (Set.range g) ^ (1 / p) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact Real.rpow_le_rpow (hg_nonneg w) (le_csSup hg_bdd ⟨w, rfl⟩) (one_div_nonneg.mpr hp_pos.le)
  have hsup_nonneg : 0 ≤ sSup (Set.range g) :=
    (hg_nonneg ⟨hKne.some, hKne.some_mem⟩).trans
      (le_csSup hg_bdd ⟨⟨hKne.some, hKne.some_mem⟩, rfl⟩)
  calc
    seqEccClose p K x y ^ p
        ≤ (sSup (Set.range g) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (seqEccClose_nonneg hp_pos hKne x y) h1 hp_pos.le
    _ = sSup (Set.range g) := by
          rw [one_div, Real.rpow_inv_rpow hsup_nonneg hp_pos.ne']

private lemma sSup_rpow_le_seqEccClose
    {M : Type*} [PseudoMetricSpace M] {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x y : Fin n → M) :
    sSup (Set.range fun w : K ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p) ^ (1 / p) ≤
      seqEccClose p K x y := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hKne.to_subtype
  have hp_pos : 0 < p := by linarith
  let g : K → ℝ := fun w ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p
  have hg_cont : Continuous g := by
    have hterm : ∀ i : Fin n, Continuous fun w : K ↦ |dist (x i) w.1 - dist (y i) w.1| ^ p := by
      intro i
      exact (((continuous_const.dist continuous_subtype_val).sub
        (continuous_const.dist continuous_subtype_val)).abs).rpow_const fun _ ↦ Or.inr hp_pos.le
    fun_prop
  obtain ⟨w_max, -, hw_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
  have hsup_le : sSup (Set.range g) ≤ g w_max := by
    refine csSup_le (Set.range_nonempty g) ?_
    rintro _ ⟨w, rfl⟩
    exact hw_max (Set.mem_univ w)
  have hsup_nonneg : 0 ≤ sSup (Set.range g) :=
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans
      (le_csSup ⟨g w_max, by rintro _ ⟨w, rfl⟩; exact hw_max (Set.mem_univ w)⟩ ⟨w_max, rfl⟩)
  calc
    sSup (Set.range g) ^ (1 / p)
        ≤ g w_max ^ (1 / p) := Real.rpow_le_rpow hsup_nonneg hsup_le (one_div_nonneg.mpr hp_pos.le)
    _ ≤ seqEccClose p K x y := le_csSup (bddAbove_seqEccClose hp_pos K x y) ⟨w_max, rfl⟩

private lemma kernel_summing_iff_integral
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C) {Φ : M → M → ℝ}
    (hΦ_nonneg : ∀ x y, 0 ≤ Φ x y) :
    (∀ (n : ℕ) (x y : Fin n → M),
      (∑ i, Φ (x i) (y i)) ^ (1 / p) ≤ C * seqEccClose p K x y) ↔
    let _ : MeasurableSpace K := borel K
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ x y : M, Φ x y ^ (1 / p) ≤ C * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := by
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hp_pos : 0 < p := by linarith
  constructor
  · intro hsum_all
    dsimp only
    have hΦ_dom : ∀ (n : ℕ) (x y : Fin n → M),
        ∑ i, Φ (x i) (y i) ≤
          C ^ p * sSup (Set.range fun w : K ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p) := by
      intro n x y
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hΦ_nonneg _ _) _)
        (hsum_all n x y) hp_pos.le
      rw [one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ hΦ_nonneg _ _) hp_pos.ne',
        Real.mul_rpow hC.le (seqEccClose_nonneg hp_pos hKne x y)] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left (rpow_seqEccClose_le_sSup hK hKne hp x y)
        (Real.rpow_nonneg hC.le p))
    obtain ⟨μ, hμ_prob, hμ_reg, hμ_dom⟩ :=
      exists_rieszMeasure_kernel_domination (Φ := Φ) hK hKne hp hC.le hΦ_nonneg hΦ_dom
    refine ⟨μ, hμ_prob, hμ_reg, fun x y ↦ ?_⟩
    have hint_nonneg : 0 ≤ ∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hpow := Real.rpow_le_rpow (hΦ_nonneg x y) (hμ_dom x y) (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le p) hint_nonneg, one_div,
      Real.rpow_rpow_inv hC.le hp_pos.ne', ← one_div] at hpow
    exact hpow
  · intro hex
    dsimp only at hex
    obtain ⟨μ, hμ_prob, _, hμ_dom⟩ := hex
    intro n x y
    have hterm : ∀ i : Fin n,
        Φ (x i) (y i) ≤ C ^ p * ∫ w : K, |dist (x i) w.1 - dist (y i) w.1| ^ p ∂μ := by
      intro i
      have hint_nonneg : 0 ≤ ∫ w : K, |dist (x i) w.1 - dist (y i) w.1| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (hΦ_nonneg (x i) (y i)) _) (hμ_dom (x i) (y i)) hp_pos.le
      rw [one_div, Real.rpow_inv_rpow (hΦ_nonneg (x i) (y i)) hp_pos.ne',
        Real.mul_rpow hC.le (Real.rpow_nonneg hint_nonneg _),
        Real.rpow_inv_rpow hint_nonneg hp_pos.ne'] at hpow
      exact hpow
    have hint_i :
        ∀ i : Fin n, Integrable (fun w : K ↦ |dist (x i) w.1 - dist (y i) w.1| ^ p) μ := by
      intro i
      have hcont : Continuous (fun w : K ↦ |dist (x i) w.1 - dist (y i) w.1| ^ p) :=
        (((continuous_const.dist continuous_subtype_val).sub
          (continuous_const.dist continuous_subtype_val)).abs).rpow_const fun _ ↦ Or.inr hp_pos.le
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let g : K → ℝ := fun w ↦ ∑ i, |dist (x i) w.1 - dist (y i) w.1| ^ p
    have hg_bdd := bddAbove_range_sum_abs_dist_sub_rpow K hp_pos.le x y
    have hsum :
        ∑ i, Φ (x i) (y i) ≤ C ^ p * sSup (Set.range g) := by
      calc
        ∑ i, Φ (x i) (y i)
            ≤ ∑ i, C ^ p * ∫ w : K, |dist (x i) w.1 - dist (y i) w.1| ^ p ∂μ :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = C ^ p * ∫ w : K, g w ∂μ := by
              rw [← Finset.mul_sum, ← integral_fintype_sum_real hint_i]
        _ ≤ C ^ p * ∫ _ : K, sSup (Set.range g) ∂μ := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC.le p)
              exact integral_mono
                (integrable_finset_sum_real Finset.univ fun i _ ↦ hint_i i)
                (integrable_const _) (fun w ↦ le_csSup hg_bdd ⟨w, rfl⟩)
        _ = C ^ p * sSup (Set.range g) := by
              rw [integral_const, probReal_univ, one_smul]
    have hsup_nonneg : 0 ≤ sSup (Set.range g) :=
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans
        (le_csSup hg_bdd ⟨⟨hKne.some, hKne.some_mem⟩, rfl⟩)
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ hΦ_nonneg _ _) hsum (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hC.le p) hsup_nonneg, one_div,
      Real.rpow_rpow_inv hC.le hp_pos.ne', ← one_div] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (sSup_rpow_le_seqEccClose hK hKne hp x y) hC.le)

/-- Theorem `pietfunc` (`arXiv:2410.21082v1`, lines 338–352): a real-valued functional $f : M \to
\mathbb{R}$ is $K$-eccentric $p$-summing with constant $C > 0$ on a nonempty compact set
$K \subseteq M$ ($p \ge 1$) if and only if there exists a Borel regular probability measure $\mu$ on
$K$ such that $|f(x) - f(y)| \le C (\int_K |d(x, w) - d(y, w)|^p \, d\mu(w))^{1/p}$ for all
$x, y \in M$. -/
theorem pietfunc_iff
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {f : M → ℝ} {C : ℝ} (hC : 0 < C) :
    IsEccentricPSummingOn p K f C ↔
      let _ : MeasurableSpace K := borel K
      ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ x y : M, |f x - f y| ≤ C * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hker := kernel_summing_iff_integral (Φ := fun x y ↦ |f x - f y| ^ p)
    hK hKne hp hC (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  simp only [seqAbsClose_def, Function.comp_apply, Real.dist_eq, isEccentricPSummingOn_iff,
    hC.le, true_and] at hker ⊢
  convert hker using 6
  simp only [one_div, Real.rpow_rpow_inv (abs_nonneg _) hp_pos.ne']

/-- Theorem `pietfunc` Lipschitz consequence (`arXiv:2410.21082v1`, line 351): every $K$-eccentric
$p$-summing functional with constant $C > 0$ on a nonempty compact set $K$ is $C$-Lipschitz. -/
theorem lipschitzWith_of_pietfunc
    {M : Type*} [MetricSpace M] {K : Set M} (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {f : M → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : IsEccentricPSummingOn p K f C) :
    LipschitzWith ⟨C, hC.le⟩ f :=
  lipschitzWith_of_isEccentricPSummingOn (by linarith) hKne hC.le hf

end PietFunc

section LpFactorization

/-- For a compact subset $K \subseteq M$, finite Borel measure $\mu$ on $K$, and $x \in M$, the
distance function $w \mapsto d(x, w)$ belongs to $L^p(\mu)$. -/
theorem memLp_dist_subtype
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] (p : ℝ≥0∞) (μ : Measure K) [IsFiniteMeasure μ]
    (x : M) :
    MemLp (fun w : K ↦ dist x w.1) p μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun w : K ↦ dist x w.1) :=
    continuous_const.dist continuous_subtype_val
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable B (.of_forall fun w ↦ hB w (Set.mem_univ w))

/-- The distance embedding $i_d : M \to L^p(\mu)$ sending $x \in M$ to the $\mu$-equivalence
class of $w \mapsto d(x, w)$ (`arXiv:2410.21082v1`, line 416). -/
@[expose]
noncomputable def eccentricDistLpMap
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] (p : ℝ≥0∞) (μ : Measure K) [IsFiniteMeasure μ]
    (x : M) :
    MeasureTheory.Lp ℝ p μ :=
  (memLp_dist_subtype hK p μ x).toLp (fun w : K ↦ dist x w.1)

lemma eccentricDistLpMap_def
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] (p : ℝ≥0∞) (μ : Measure K) [IsFiniteMeasure μ]
    (x : M) :
    eccentricDistLpMap hK p μ x = (memLp_dist_subtype hK p μ x).toLp (fun w : K ↦ dist x w.1) := rfl

/-- The distance embedding $i_d : M \to L^p(\mu)$ is $1$-Lipschitz for any Borel probability
measure $\mu$ on $K$ (`arXiv:2410.21082v1`, lines 417–423). -/
theorem lipschitzWith_eccentricDistLpMap
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure K) [IsProbabilityMeasure μ] :
    LipschitzWith 1 (eccentricDistLpMap hK p μ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hae :=
    (Lp.coeFn_sub (eccentricDistLpMap hK p μ x) (eccentricDistLpMap hK p μ y)).trans
      ((memLp_dist_subtype hK p μ x).coeFn_toLp.sub (memLp_dist_subtype hK p μ y).coeFn_toLp)
  have hbound : ∀ᵐ w ∂μ,
      ‖(eccentricDistLpMap hK p μ x - eccentricDistLpMap hK p μ y) w‖ ≤ dist x y := by
    filter_upwards [hae] with w hw
    rw [hw, Pi.sub_apply, Real.norm_eq_abs]
    exact abs_dist_sub_le x y w.1
  have huniv : (measureUnivNNReal μ : ℝ) = 1 := by
    simp [measureUnivNNReal]
  calc
    ‖eccentricDistLpMap hK p μ x - eccentricDistLpMap hK p μ y‖
        ≤ measureUnivNNReal μ ^ p.toReal⁻¹ * dist x y := Lp.norm_le_of_ae_bound dist_nonneg hbound
    _ = dist x y := by rw [huniv, Real.one_rpow, one_mul]

/-- For finite $p \ge 1$, the $L^p(\mu)$ distance between $i_d(x)$ and $i_d(y)$ equals
$(\int_K |d(x, w) - d(y, w)|^p \, d\mu(w))^{1/p}$. -/
theorem dist_eccentricDistLpMap_eq_integral
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] {p : ℝ} (hp : 1 ≤ p) (μ : Measure K)
    [IsFiniteMeasure μ] (x y : M) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    dist (eccentricDistLpMap hK (ENNReal.ofReal p) μ x)
        (eccentricDistLpMap hK (ENNReal.ofReal p) μ y) =
      (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpinf : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub : eccentricDistLpMap hK (ENNReal.ofReal p) μ x -
      eccentricDistLpMap hK (ENNReal.ofReal p) μ y =
      ((memLp_dist_subtype hK (ENNReal.ofReal p) μ x).sub
        (memLp_dist_subtype hK (ENNReal.ofReal p) μ y)).toLp
        (fun w : K ↦ dist x w.1 - dist y w.1) :=
    ((memLp_dist_subtype hK (ENNReal.ofReal p) μ x).toLp_sub
      (memLp_dist_subtype hK (ENNReal.ofReal p) μ y)).symm
  rw [dist_eq_norm, hsub, Lp.norm_toLp, MeasureTheory.toReal_eLpNorm]
  rw [lpNorm_eq_integral_norm_rpow_toReal (f := fun w : K ↦ dist x w.1 - dist y w.1) hp0 hpinf
    ((memLp_dist_subtype hK (ENNReal.ofReal p) μ x).sub
      (memLp_dist_subtype hK (ENNReal.ofReal p) μ y)).aestronglyMeasurable]
  simp [ENNReal.toReal_ofReal hp_pos.le, one_div]

/-- Commutative factorization after Theorem `pietfunc` (`arXiv:2410.21082v1`, lines 410–424):
if $|f(x) - f(y)| \le C (\int_K |d(x, w) - d(y, w)|^p \, d\mu(w))^{1/p}$ for all $x, y \in M$, then
$f$ factors as $f = \widehat{f} \circ i_d$ through $S = \mathrm{range}(i_d) \subseteq L^p(\mu)$,
where $i_d : M \to S$ is $1$-Lipschitz and $\widehat{f} : S \to \mathbb{R}$ is $C$-Lipschitz. -/
theorem exists_lipschitz_factorization_through_lp
    {M : Type*} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    {_ : MeasurableSpace K} [BorelSpace K] {p : ℝ} (hp : 1 ≤ p) (μ : Measure K)
    [IsProbabilityMeasure μ] {f : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : M, |f x - f y| ≤ C * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∃ (i_d : M → Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ))
      (fHat : Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ) → ℝ),
      LipschitzWith 1 i_d ∧ LipschitzWith ⟨C, hC⟩ fHat ∧ ∀ x : M, fHat (i_d x) = f x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let i_d : M → Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ) :=
    fun x ↦ ⟨eccentricDistLpMap hK (ENNReal.ofReal p) μ x, ⟨x, rfl⟩⟩
  let fHat : Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ) → ℝ :=
    fun u ↦ f u.2.choose
  have hi_lip : LipschitzWith 1 i_d := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    change dist (eccentricDistLpMap hK (ENNReal.ofReal p) μ x)
      (eccentricDistLpMap hK (ENNReal.ofReal p) μ y) ≤ (1 : ℝ≥0) * dist x y
    exact lipschitzWith_iff_dist_le_mul.mp
      (lipschitzWith_eccentricDistLpMap hK (ENNReal.ofReal p) μ) x y
  have hfHat_apply : ∀ x : M, fHat (i_d x) = f x := by
    intro x
    let x' := (i_d x).2.choose
    have hx' : eccentricDistLpMap hK (ENNReal.ofReal p) μ x' =
        eccentricDistLpMap hK (ENNReal.ofReal p) μ x := (i_d x).2.choose_spec
    have hdist0 : (∫ w : K, |dist x' w.1 - dist x w.1| ^ p ∂μ) ^ (1 / p) = 0 := by
      rw [← dist_eccentricDistLpMap_eq_integral hK hp μ x' x, hx', dist_self]
    have habs0 : |f x' - f x| ≤ 0 := by
      have hfx := hf x' x
      rw [hdist0, mul_zero] at hfx
      exact hfx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)
  have hfHat_lip : LipschitzWith ⟨C, hC⟩ fHat := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
    let x := u.2.choose
    let y := v.2.choose
    have hx : eccentricDistLpMap hK (ENNReal.ofReal p) μ x = u.1 := u.2.choose_spec
    have hy : eccentricDistLpMap hK (ENNReal.ofReal p) μ y = v.1 := v.2.choose_spec
    calc
      dist (fHat u) (fHat v) = |f x - f y| := Real.dist_eq _ _
      _ ≤ C * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := hf x y
      _ = C * dist (eccentricDistLpMap hK (ENNReal.ofReal p) μ x)
            (eccentricDistLpMap hK (ENNReal.ofReal p) μ y) := by
          rw [dist_eccentricDistLpMap_eq_integral hK hp μ x y]
      _ = (⟨C, hC⟩ : ℝ≥0) * dist u v := by
          rw [hx, hy]
          rfl
  exact ⟨i_d, fHat, hi_lip, hfHat_lip, hfHat_apply⟩

end LpFactorization

section RemarkPAndPietsup

/-- Remark `remp` (`arXiv:2410.21082v1`, lines 430–447): an operator $T : M \to N$ is
$K$-eccentric $p$-summing with constant $R > 0$ ($K \subseteq M$ nonempty compact, $p \ge 1$) if
and only if there exists a Borel regular probability measure $\mu$ on $K$ such that
$d_N(T(x), T(y)) \le R (\int_K |d_M(x, w) - d_M(y, w)|^p \, d\mu(w))^{1/p}$ for all $x, y \in M$. -/
theorem isEccentricPSummingOn_iff_integral
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {T : M → N} {R : ℝ} (hR : 0 < R) :
    IsEccentricPSummingOn p K T R ↔
      let _ : MeasurableSpace K := borel K
      ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ x y : M, dist (T x) (T y) ≤
          R * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hker := kernel_summing_iff_integral (Φ := fun x y ↦ dist (T x) (T y) ^ p)
    hK hKne hp hR (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
  simp only [seqAbsClose_def, Function.comp_apply, isEccentricPSummingOn_iff,
    hR.le, true_and] at hker ⊢
  convert hker using 6
  simp only [one_div, Real.rpow_rpow_inv dist_nonneg hp_pos.ne']

/-- Corollary `pietsup` (`arXiv:2410.21082v1`, lines 453–467): uniform $K$-eccentric $p$-summing
domination of $\{f \circ T : f \in D\}$ with constant $C > 0$ holds if and only if for every
$f \in D$ there exists a Borel regular probability measure $\mu_f$ on $K$ dominating
$|f(T(x)) - f(T(y))|$ by $C (\int_K |d(x, w) - d(y, w)|^p \, d\mu_f(w))^{1/p}$. -/
theorem pietsup_iff
    {M N : Type*} [MetricSpace M]
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {T : M → N} {C : ℝ} (hC : 0 < C) (D : Set (N → ℝ)) :
    (∀ (n : ℕ) (x y : Fin n → M), ∀ f ∈ D,
      seqAbsClose p (f ∘ T ∘ x) (f ∘ T ∘ y) ≤ C * seqEccClose p K x y) ↔
    let _ : MeasurableSpace K := borel K
    ∀ f ∈ D, ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ x y : M, |f (T x) - f (T y)| ≤
        C * (∫ w : K, |dist x w.1 - dist y w.1| ^ p ∂μ) ^ (1 / p) := by
  let _ : MeasurableSpace K := borel K
  constructor
  · intro hD
    dsimp only
    intro f hfD
    have hcomp : IsEccentricPSummingOn p K (f ∘ T) C :=
      ⟨hC.le, fun n x y ↦ by simpa [Function.comp_assoc] using hD n x y f hfD⟩
    exact (pietfunc_iff hK hKne hp hC).mp hcomp
  · intro hD
    dsimp only at hD
    intro n x y f hfD
    have hcomp : IsEccentricPSummingOn p K (f ∘ T) C :=
      (pietfunc_iff hK hKne hp hC).mpr (hD f hfD)
    simpa [Function.comp_assoc] using hcomp.2 n x y

/-- Corollary `pietsup` consequence (`arXiv:2410.21082v1`, line 466): when $D$ is the unit ball of
pointed $1$-Lipschitz functions $\mathrm{Lip}_0(N)$, the condition of `pietsup_iff` implies that
$T$ is $(K, B)$-eccentrically $p$-approximating with constant $C$ for every target subset
$B \subseteq N$ (and in particular for $B = N$, whence $T$ is $C$-Lipschitz). -/
theorem isEccentricallyPApproximatingOn_of_pietsup_lip0
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {K : Set M} (hKne : K.Nonempty) (B : Set N)
    {p : ℝ} (hp : 1 ≤ p) {T : M → N} {C : ℝ} (hC : 0 < C) (z₀ : N)
    (hD : ∀ (n : ℕ) (x y : Fin n → M),
      ∀ f ∈ {f : N → ℝ | LipschitzWith 1 f ∧ f z₀ = 0},
        seqAbsClose p (f ∘ T ∘ x) (f ∘ T ∘ y) ≤ C * seqEccClose p K x y) :
    IsEccentricallyPApproximatingOn p K B T C := by
  have hp_pos : 0 < p := by linarith
  refine ⟨hC.le, fun n x y ↦ ?_⟩
  by_cases hB : B.Nonempty
  · have : Nonempty B := hB.to_subtype
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨b, rfl⟩
    dsimp only
    let fb : N → ℝ := distDiffFunc z₀ b.1
    have hfb_mem : fb ∈ {f : N → ℝ | LipschitzWith 1 f ∧ f z₀ = 0} :=
      ⟨lipschitzWith_distDiffFunc z₀ b.1, distDiffFunc_base z₀ b.1⟩
    have h1 := hD n x y fb hfb_mem
    have heq : (∑ i, |dist ((T ∘ x) i) b.1 - dist ((T ∘ y) i) b.1| ^ p) ^ (1 / p) =
        seqAbsClose p (fb ∘ T ∘ x) (fb ∘ T ∘ y) := by
      simp only [seqAbsClose_def, Function.comp_apply, Real.dist_eq, fb, distDiffFunc_def,
        sub_sub_sub_cancel_right]
    rw [heq]
    exact h1
  · rw [Set.not_nonempty_iff_eq_empty.mp hB]
    have hempty :
        (Set.range fun b : (∅ : Set N) ↦
          (∑ i, |dist ((T ∘ x) i) b.1 - dist ((T ∘ y) i) b.1| ^ p) ^ (1 / p)) = ∅ :=
      Set.range_eq_empty _
    rw [seqEccClose_def, hempty, Real.sSup_empty]
    exact mul_nonneg hC.le (seqEccClose_nonneg hp_pos hKne x y)

/-- Commutative factorization diagram after Corollary `pietsup` (`arXiv:2410.21082v1`,
lines 473–481): under the integral domination of `pietsup_iff` for $f \in D$, for each $f \in D$
there exist a Borel regular probability measure $\mu_f$ on $K$, a $1$-Lipschitz map
$i_d : M \to S \subseteq L^p(\mu_f)$, and a $C$-Lipschitz functional $\widehat{f} : S \to
\mathbb{R}$ such that $\widehat{f} \circ i_d = f \circ T$. -/
theorem exists_lipschitz_factorization_comp_through_lp
    {M N : Type*} [MetricSpace M]
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) {T : M → N} {C : ℝ} (hC : 0 < C) {D : Set (N → ℝ)}
    (hD : ∀ (n : ℕ) (x y : Fin n → M), ∀ f ∈ D,
      seqAbsClose p (f ∘ T ∘ x) (f ∘ T ∘ y) ≤ C * seqEccClose p K x y)
    {f : N → ℝ} (hfD : f ∈ D) :
    let _ : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∃ (μ : Measure K) (_ : IsProbabilityMeasure μ) (_ : μ.Regular)
      (i_d : M → Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ))
      (fHat : Set.range (eccentricDistLpMap hK (ENNReal.ofReal p) μ) → ℝ),
      LipschitzWith 1 i_d ∧ LipschitzWith ⟨C, hC.le⟩ fHat ∧ ∀ x : M, fHat (i_d x) = f (T x) := by
  dsimp only
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  obtain ⟨μ, hμ_prob, hμ_reg, hμ_dom⟩ := (pietsup_iff hK hKne hp hC D).mp hD f hfD
  obtain ⟨i_d, fHat, hi_lip, hfHat_lip, hcomm⟩ :=
    exists_lipschitz_factorization_through_lp hK hp μ hC.le hμ_dom
  exact ⟨μ, hμ_prob, hμ_reg, i_d, fHat, hi_lip, hfHat_lip, hcomm⟩

end RemarkPAndPietsup

section EccentricallyPApproximatingIntegral

/-- Remark on $(K_1, K_2)$-eccentrically $p$-approximating operators (`arXiv:2410.21082v1`,
lines 485–517): if $T : M \to N$ is $(K_1, K_2)$-eccentrically $p$-approximating with constant
$Q > 0$ for compact subsets $K_1 \subseteq M$ ($K_1 \ne \emptyset$) and $K_2 \subseteq N$, then
for every Borel probability measure $\mu_2$ on $K_2$, there exists a Borel regular probability
measure $\mu_1$ on $K_1$ such that
$\int_{K_2} |d_N(T(x_1), y) - d_N(T(x_2), y)|^p \, d\mu_2(y) \le
Q^p \int_{K_1} |d_M(x_1, w) - d_M(x_2, w)|^p \, d\mu_1(w)$ for all $x_1, x_2 \in M$. -/
theorem eccentricallyPApproximating_integral_domination
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {K₁ : Set M} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    {K₂ : Set N} (hK₂ : IsCompact K₂)
    {p : ℝ} (hp : 1 ≤ p) {T : M → N} {Q : ℝ} (hQ : 0 < Q)
    (hT : IsEccentricallyPApproximatingOn p K₁ K₂ T Q) :
    let _ : MeasurableSpace K₁ := borel K₁
    let _ : MeasurableSpace K₂ := borel K₂
    ∀ μ₂ : Measure K₂, IsProbabilityMeasure μ₂ →
      ∃ μ₁ : Measure K₁, IsProbabilityMeasure μ₁ ∧ μ₁.Regular ∧
        ∀ x₁ x₂ : M,
          ∫ y : K₂, |dist (T x₁) y.1 - dist (T x₂) y.1| ^ p ∂μ₂ ≤
            Q ^ p * ∫ w : K₁, |dist x₁ w.1 - dist x₂ w.1| ^ p ∂μ₁ := by
  dsimp only
  let _ : MeasurableSpace K₁ := borel K₁
  let _ : MeasurableSpace K₂ := borel K₂
  have : BorelSpace K₂ := ⟨rfl⟩
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  have hp_pos : 0 < p := by linarith
  intro μ₂ hμ₂
  let Φ : M → M → ℝ := fun x₁ x₂ ↦ ∫ y : K₂, |dist (T x₁) y.1 - dist (T x₂) y.1| ^ p ∂μ₂
  have hΦ_nonneg : ∀ x₁ x₂, 0 ≤ Φ x₁ x₂ :=
    fun x₁ x₂ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hΦ_dom : ∀ (n : ℕ) (x₁ x₂ : Fin n → M),
      ∑ i, Φ (x₁ i) (x₂ i) ≤
        Q ^ p * sSup (Set.range fun w : K₁ ↦ ∑ i, |dist (x₁ i) w.1 - dist (x₂ i) w.1| ^ p) := by
    intro n x₁ x₂
    have hint_i : ∀ i : Fin n,
        Integrable (fun y : K₂ ↦ |dist (T (x₁ i)) y.1 - dist (T (x₂ i)) y.1| ^ p) μ₂ := by
      intro i
      have hcont : Continuous (fun y : K₂ ↦ |dist (T (x₁ i)) y.1 - dist (T (x₂ i)) y.1| ^ p) :=
        (((continuous_const.dist continuous_subtype_val).sub
          (continuous_const.dist continuous_subtype_val)).abs).rpow_const
          fun _ ↦ Or.inr hp_pos.le
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpoint : ∀ y : K₂,
        ∑ i, |dist (T (x₁ i)) y.1 - dist (T (x₂ i)) y.1| ^ p ≤
          Q ^ p * sSup (Set.range fun w : K₁ ↦ ∑ i, |dist (x₁ i) w.1 - dist (x₂ i) w.1| ^ p) := by
      intro y
      have h1 : (∑ i, |dist (T (x₁ i)) y.1 - dist (T (x₂ i)) y.1| ^ p) ^ (1 / p) ≤
          Q * seqEccClose p K₁ x₁ x₂ :=
        (le_csSup (bddAbove_seqEccClose hp_pos K₂ (T ∘ x₁) (T ∘ x₂)) ⟨y, rfl⟩).trans
          (hT.2 n x₁ x₂)
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
        h1 hp_pos.le
      rw [one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          hp_pos.ne',
        Real.mul_rpow hQ.le (seqEccClose_nonneg hp_pos hK₁ne x₁ x₂)] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left (rpow_seqEccClose_le_sSup hK₁ hK₁ne hp x₁ x₂)
        (Real.rpow_nonneg hQ.le p))
    calc
      ∑ i, Φ (x₁ i) (x₂ i)
          = ∫ y : K₂, (∑ i, |dist (T (x₁ i)) y.1 - dist (T (x₂ i)) y.1| ^ p) ∂μ₂ := by
            rw [← integral_fintype_sum_real hint_i]
      _ ≤ ∫ _ : K₂,
            (Q ^ p * sSup (Set.range fun w : K₁ ↦ ∑ i, |dist (x₁ i) w.1 - dist (x₂ i) w.1| ^ p))
            ∂μ₂ :=
            integral_mono
              (integrable_finset_sum_real Finset.univ fun i _ ↦ hint_i i)
              (integrable_const _) hpoint
      _ = Q ^ p * sSup (Set.range fun w : K₁ ↦ ∑ i, |dist (x₁ i) w.1 - dist (x₂ i) w.1| ^ p) := by
            rw [integral_const, probReal_univ, one_smul]
  exact exists_rieszMeasure_kernel_domination (Φ := Φ) hK₁ hK₁ne hp hQ.le hΦ_nonneg hΦ_dom

end EccentricallyPApproximatingIntegral

end Papers.arxiv_2410_21082
