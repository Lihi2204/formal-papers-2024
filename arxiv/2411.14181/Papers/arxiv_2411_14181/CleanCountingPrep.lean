module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.DyadicShells
public import Papers.arxiv_2411_14181.PointCounting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Quadratic Parametrization and Clean Counting Preliminaries (`arXiv:2411.14181`)

Injective quadratic reparametrization of the fourth-moment congruence,
reduction of $\mathcal{N}_4(I_j)$ to the summed modular hyperbola counts $N_{S,P}(T_j)$, elementary
divisor and dyadic-shell estimates, the $S = 0$ diagonal contribution, and the $r \mid g$
contribution (*Average sizes of mixed character sums* by Victor Y. Wang and Max Wenqiang Xu,
`main.tex`, Lemma 3.2 and Section 4).

## Main declarations

- `quadParamMap`, `quadParamMap_def`, `quadParamMap_mapsTo`, `quadParamMap_injOn`: the injective
  linear map $\Phi(m_1, m_2, n_1, n_2) = (n_1 - n_2 + m_1 - m_2, n_1 - n_2 - m_1 + m_2, m_1 + m_2)$
  mapping solutions of $m_1 + m_2 - n_1 - n_2 = S$, $n_1 n_2 - m_1 m_2 = P$ into
  $ab + 2cS = S^2 - 4P$.
- `dualQuadCongCount_le_sum_pointCountSP`: Section 4 reduction of $\mathcal{N}_4(I_j)$ to the sum
  of $N_{S,P}(T_j)$ over $S \ll T_j$, $P \ll T_j^2$ with $kS \equiv P \pmod{r}$.
- `card_divisors_gcd_four_mul_le`, `sum_card_divisors_Icc_le`, `pairwiseDisjoint_dyadicIco`:
  divisor-function and dyadic-interval helpers used in the Section 4 point-counting proof.
- `exists_sum_pointCountSP_zero_le`: uniform bound $O(T^2 + T^4 / r)$ on the $S = 0$ slice of the
  summed modular hyperbola counts.
- `exists_sum_dvd_r_le`: uniform bound $O(T^4 / r)$ on the $r \mid g$ sub-sum over
  $g = \gcd(|S|, |P|)$.

## Source correspondence

`main.tex`:
- Lemma 3.2: `quadParamMap`, `quadParamMap_def`, `quadParamMap_mapsTo`,
  `quadParamMap_injOn`.
- Section 4 display reduction: `dualQuadCongCount_le_sum_pointCountSP`.
- Theorem 4.4 preliminary pieces ($S = 0$ and $r \mid g$):
  `exists_sum_pointCountSP_zero_le`, `exists_sum_dvd_r_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14181

/-! ### 1. Quadratic parametrization injection (Lemma 3.2) and Section 4 reduction -/

/-- Quadratic reparametrization map $\Phi((m_1, m_2), (n_1, n_2)) =
((n_1 - n_2 + m_1 - m_2, n_1 - n_2 - m_1 + m_2), m_1 + m_2)$ from Lemma 3.2. -/
def quadParamMap (q : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × ℤ :=
  ((q.2.1 - q.2.2 + q.1.1 - q.1.2, q.2.1 - q.2.2 - q.1.1 + q.1.2), q.1.1 + q.1.2)

/-- Definitional unfolding of `quadParamMap`. -/
theorem quadParamMap_def (q : (ℤ × ℤ) × (ℤ × ℤ)) :
    quadParamMap q =
      ((q.2.1 - q.2.2 + q.1.1 - q.1.2, q.2.1 - q.2.2 - q.1.1 + q.1.2), q.1.1 + q.1.2) := by
  rfl

/-- **Image identity for `quadParamMap`** (Lemma 3.2): if
$m_1 + m_2 - n_1 - n_2 = S$ and $n_1 n_2 - m_1 m_2 = P$, then $(a, b, c) = \Phi(m_1, m_2, n_1, n_2)$
satisfies $ab + 2cS = S^2 - 4P$. -/
theorem quadParamMap_mapsTo {q : (ℤ × ℤ) × (ℤ × ℤ)} {S P : ℤ}
    (hS : q.1.1 + q.1.2 - q.2.1 - q.2.2 = S) (hP : q.2.1 * q.2.2 - q.1.1 * q.1.2 = P) :
    (quadParamMap q).1.1 * (quadParamMap q).1.2 + 2 * (quadParamMap q).2 * S = S ^ 2 - 4 * P := by
  rw [quadParamMap_def, ← hS, ← hP]
  ring

/-- **Injectivity of `quadParamMap`** (Lemma 3.2): on the fiber where
$m_1 + m_2 - n_1 - n_2 = S$ and $n_1 n_2 - m_1 m_2 = P$, the map $\Phi$ is injective. -/
theorem quadParamMap_injOn (S P : ℤ) :
    Set.InjOn quadParamMap
      {q : (ℤ × ℤ) × (ℤ × ℤ) |
        q.1.1 + q.1.2 - q.2.1 - q.2.2 = S ∧ q.2.1 * q.2.2 - q.1.1 * q.1.2 = P} := by
  intro q₁ hq₁ q₂ hq₂ heq
  have h1 : (quadParamMap q₁).1.1 = (quadParamMap q₂).1.1 := congrArg (fun t ↦ t.1.1) heq
  have h2 : (quadParamMap q₁).1.2 = (quadParamMap q₂).1.2 := congrArg (fun t ↦ t.1.2) heq
  have h3 : (quadParamMap q₁).2 = (quadParamMap q₂).2 := congrArg Prod.snd heq
  rw [quadParamMap_def, quadParamMap_def] at h1 h2 h3
  dsimp only at h1 h2 h3
  have hS1 : q₁.1.1 + q₁.1.2 - q₁.2.1 - q₁.2.2 = S := hq₁.1
  have hS2 : q₂.1.1 + q₂.1.2 - q₂.2.1 - q₂.2.2 = S := hq₂.1
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> omega

private lemma mem_Icc_floor_iff_abs_le' (B : ℝ) (z : ℤ) :
    z ∈ Finset.Icc (-⌊B⌋) ⌊B⌋ ↔ |(z : ℝ)| ≤ B := by
  rw [Finset.mem_Icc, abs_le, Int.le_floor, neg_le, Int.le_floor]
  push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

private lemma abs_le_dyadicFreqScale_of_mem' {x : ℝ} {r j : ℕ} {m : ℤ}
    (hm : m ∈ dyadicFreqSet x r j) :
    |(m : ℝ)| ≤ dyadicFreqScale x r j := by
  cases j with
  | zero =>
    rw [dyadicFreqSet_zero_def, mem_Icc_floor_iff_abs_le'] at hm
    exact hm
  | succ j =>
    rw [dyadicFreqSet_succ_def, Finset.mem_filter, mem_Icc_floor_iff_abs_le'] at hm
    exact hm.1

/-- **Section 4 reduction of $\mathcal{N}_4(I_j)$ to $\sum N_{S,P}(T_j)$**: for any $r \ge 1$,
$k \in \mathbb{Z}$, $x > 0$, and dyadic shell $j$, the fourth-moment congruence count
`dualQuadCongCount r k (dyadicFreqSet x r j)` is bounded by the sum of `pointCountSP 4 T_j S P`
over $|S| \le 4 T_j$, $|P| \le 2 T_j^2$ satisfying $kS \equiv P \pmod{r}$. -/
theorem dualQuadCongCount_le_sum_pointCountSP {r : ℕ} (hr : 1 ≤ r) (k : ℤ)
    {x : ℝ} (hx : 0 < x) (j : ℕ) :
    dualQuadCongCount r k (dyadicFreqSet x r j) ≤
      ∑ S ∈ Finset.Icc (-⌊4 * dyadicFreqScale x r j⌋) ⌊4 * dyadicFreqScale x r j⌋,
        ∑ P ∈ Finset.Icc (-⌊2 * (dyadicFreqScale x r j) ^ 2⌋)
            ⌊2 * (dyadicFreqScale x r j) ^ 2⌋,
          if ((k : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
            pointCountSP 4 (dyadicFreqScale x r j) S P
          else 0 := by
  classical
  set T : ℝ := dyadicFreqScale x r j
  have hrx_pos : 0 < (r : ℝ) / x := div_pos (by exact_mod_cast hr) hx
  have hT_nn : 0 ≤ T := by
    dsimp [T]
    rw [dyadicFreqScale_def]
    exact (mul_pos (by positivity) (by linarith)).le
  set I' := (dyadicFreqSet x r j).filter fun m ↦ ¬ ((r : ℤ) ∣ k + m)
  set Q := ((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦
    ((k : ZMod r) * ((q.1.1 : ZMod r) + (q.1.2 : ZMod r) - (q.2.1 : ZMod r) - (q.2.2 : ZMod r))) =
      ((q.2.1 : ZMod r) * (q.2.2 : ZMod r) - (q.1.1 : ZMod r) * (q.1.2 : ZMod r))
  set SB := Finset.Icc (-⌊4 * T⌋) ⌊4 * T⌋
  set PB := Finset.Icc (-⌊2 * T ^ 2⌋) ⌊2 * T ^ 2⌋
  let toSP : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun q ↦
    (q.1.1 + q.1.2 - q.2.1 - q.2.2, q.2.1 * q.2.2 - q.1.1 * q.1.2)
  have hq_abs : ∀ m ∈ I', |(m : ℝ)| ≤ T := fun m hm ↦
    abs_le_dyadicFreqScale_of_mem' (Finset.mem_filter.mp hm).1
  have htoSP_mem : ∀ q ∈ Q, toSP q ∈ SB ×ˢ PB := by
    intro q hq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
    rcases Finset.mem_product.mp hq1 with ⟨hm1, hm2⟩
    rcases Finset.mem_product.mp hq2 with ⟨hn1, hn2⟩
    have h1 := hq_abs _ hm1
    have h2 := hq_abs _ hm2
    have h3 := hq_abs _ hn1
    have h4 := hq_abs _ hn2
    refine Finset.mem_product.mpr ⟨(mem_Icc_floor_iff_abs_le' _ _).mpr ?_,
      (mem_Icc_floor_iff_abs_le' _ _).mpr ?_⟩
    · dsimp [toSP]
      push_cast
      have ht1 := abs_sub ((q.1.1 : ℝ) + q.1.2 - q.2.1) (q.2.2 : ℝ)
      have ht2 := abs_sub ((q.1.1 : ℝ) + q.1.2) (q.2.1 : ℝ)
      have ht3 := abs_add_le (q.1.1 : ℝ) (q.1.2 : ℝ)
      linarith
    · dsimp [toSP]
      push_cast
      have ht := abs_sub ((q.2.1 : ℝ) * q.2.2) ((q.1.1 : ℝ) * q.1.2)
      rw [abs_mul, abs_mul] at ht
      nlinarith [abs_nonneg (q.1.1 : ℝ), abs_nonneg (q.2.1 : ℝ)]
  have hcard_eq : Q.card = ∑ sp ∈ SB ×ˢ PB, (Q.filter fun q ↦ toSP q = sp).card :=
    Finset.card_eq_sum_card_fiberwise htoSP_mem
  have hfiber : ∀ sp ∈ SB ×ˢ PB,
      (Q.filter fun q ↦ toSP q = sp).card ≤
        if ((k : ZMod r) * (sp.1 : ZMod r)) = (sp.2 : ZMod r) then
          pointCountSP 4 T sp.1 sp.2
        else 0 := by
    intro sp _
    by_cases hcong : ((k : ZMod r) * (sp.1 : ZMod r)) = (sp.2 : ZMod r)
    · rw [ite_eq_left hcong, pointCountSP_def]
      refine Finset.card_le_card_of_injOn quadParamMap ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hsp⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1 with ⟨hq1, hq2⟩
        rcases Finset.mem_product.mp hq1 with ⟨hm1, hm2⟩
        rcases Finset.mem_product.mp hq2 with ⟨hn1, hn2⟩
        have h1 := hq_abs _ hm1
        have h2 := hq_abs _ hm2
        have h3 := hq_abs _ hn1
        have h4 := hq_abs _ hn2
        have hS : q.1.1 + q.1.2 - q.2.1 - q.2.2 = sp.1 := congrArg Prod.fst hsp
        have hP : q.2.1 * q.2.2 - q.1.1 * q.1.2 = sp.2 := congrArg Prod.snd hsp
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩,
          quadParamMap_mapsTo hS hP⟩
        · rw [quadParamMap_def, mem_Icc_floor_iff_abs_le']
          dsimp only; push_cast
          have t1 := abs_sub ((q.2.1 : ℝ) - q.2.2 + q.1.1) (q.1.2 : ℝ)
          have t2 := abs_add_le ((q.2.1 : ℝ) - q.2.2) (q.1.1 : ℝ)
          have t3 := abs_sub (q.2.1 : ℝ) (q.2.2 : ℝ)
          linarith
        · rw [quadParamMap_def, mem_Icc_floor_iff_abs_le']
          dsimp only; push_cast
          have t1 := abs_add_le ((q.2.1 : ℝ) - q.2.2 - q.1.1) (q.1.2 : ℝ)
          have t2 := abs_sub ((q.2.1 : ℝ) - q.2.2) (q.1.1 : ℝ)
          have t3 := abs_sub (q.2.1 : ℝ) (q.2.2 : ℝ)
          linarith
        · rw [quadParamMap_def, mem_Icc_floor_iff_abs_le']
          dsimp only; push_cast
          have t1 := abs_add_le (q.1.1 : ℝ) (q.1.2 : ℝ)
          linarith
      · intro q₁ hq₁ q₂ hq₂ heq
        have hsp₁ := (Finset.mem_filter.mp hq₁).2
        have hsp₂ := (Finset.mem_filter.mp hq₂).2
        exact quadParamMap_injOn sp.1 sp.2
          ⟨congrArg Prod.fst hsp₁, congrArg Prod.snd hsp₁⟩
          ⟨congrArg Prod.fst hsp₂, congrArg Prod.snd hsp₂⟩ heq
    · rw [ite_eq_right hcong, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hq hsp
      have hmod := (Finset.mem_filter.mp hq).2
      have hS : q.1.1 + q.1.2 - q.2.1 - q.2.2 = sp.1 := congrArg Prod.fst hsp
      have hP : q.2.1 * q.2.2 - q.1.1 * q.1.2 = sp.2 := congrArg Prod.snd hsp
      apply hcong
      rw [← hS, ← hP]
      push_cast
      exact hmod
  rw [dualQuadCongCount_def]
  change Q.card ≤ _
  rw [hcard_eq, ← Finset.sum_product']
  exact Finset.sum_le_sum hfiber

/-! ### 2. Elementary divisor and analytic estimates -/

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image fun p ↦ p.1 * p.2 := by
    intro d hd
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let d₁ := Nat.gcd d a
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    let d₂ := d / d₁
    have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    have hcop : Nat.Coprime d₂ (a / d₁) := by
      have h1 : Nat.gcd (d / d₁) (a / d₁) = 1 := by
        rw [Nat.gcd_div hd₁_dvd_d hd₁_dvd_a, Nat.div_self hd₁_pos]
      exact h1
    have hd₂_dvd_b : d₂ ∣ b := by
      have hmul_dvd : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [hd_eq, ← mul_assoc, Nat.mul_div_cancel' hd₁_dvd_a]
        exact hd_dvd
      have h1 : d₂ ∣ (a / d₁) * b := (mul_dvd_mul_iff_left hd₁_pos.ne').mp hmul_dvd
      exact hcop.dvd_of_dvd_mul_left h1
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩,
        Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩⟩, hd_eq⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (Finset.card_product _ _))

/-- Submultiplicativity bound $\tau(\gcd(|4P|, |S|)) \le 3\,\tau(\gcd(|P|, |S|))$. -/
theorem card_divisors_gcd_four_mul_le (P S : ℤ) :
    ((Nat.gcd (4 * P).natAbs S.natAbs).divisors.card : ℝ) ≤
      3 * ((Nat.gcd P.natAbs S.natAbs).divisors.card : ℝ) := by
  have h4 : (4 : ℕ).divisors.card = 3 := by decide
  rcases eq_or_ne S 0 with rfl | hS
  · simp only [Int.natAbs_zero, Nat.gcd_zero_right, Int.natAbs_mul,
      show (4 : ℤ).natAbs = 4 by rfl]
    exact_mod_cast (card_divisors_mul_le 4 P.natAbs).trans_eq (by rw [h4])
  have hS_pos : 0 < S.natAbs := Int.natAbs_pos.mpr hS
  have hg_pos : 0 < Nat.gcd P.natAbs S.natAbs := Nat.gcd_pos_of_pos_right _ hS_pos
  have hdvd : Nat.gcd (4 * P).natAbs S.natAbs ∣ 4 * Nat.gcd P.natAbs S.natAbs := by
    rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 by rfl, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left S.natAbs 4))
  have hsub : (Nat.gcd (4 * P).natAbs S.natAbs).divisors ⊆
      (4 * Nat.gcd P.natAbs S.natAbs).divisors :=
    Nat.divisors_subset_of_dvd (by positivity) hdvd
  have hle : (Nat.gcd (4 * P).natAbs S.natAbs).divisors.card ≤
      3 * (Nat.gcd P.natAbs S.natAbs).divisors.card := by
    calc (Nat.gcd (4 * P).natAbs S.natAbs).divisors.card
        ≤ (4 * Nat.gcd P.natAbs S.natAbs).divisors.card := Finset.card_le_card hsub
      _ ≤ (4 : ℕ).divisors.card * (Nat.gcd P.natAbs S.natAbs).divisors.card :=
          card_divisors_mul_le _ _
      _ = 3 * (Nat.gcd P.natAbs S.natAbs).divisors.card := by rw [h4]
  exact_mod_cast hle

private lemma harmonic_sum_range_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (max 1 (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hratio : (k : ℝ) / ((k : ℝ) + 1) = -((k : ℝ) + 1)⁻¹ + 1 := by
        field_simp [hk1_pos.ne']; ring
      have hlog_step : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -((k : ℝ) + 1)⁻¹ := by
          rw [Real.log_le_iff_le_exp (div_pos hk_pos hk1_pos), hratio]
          exact Real.add_one_le_exp _
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        linarith
      rw [max_eq_right hk1] at ih
      have hmax_k1 : max 1 ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        push_cast; exact max_eq_right (by linarith)
      rw [hmax_k1]
      linarith

/-- Summatory bound on the divisor function: $\sum_{g=1}^G \tau(g) \le G (1 + \log G)$ for
$G \ge 1$. -/
theorem sum_card_divisors_Icc_le (G : ℕ) (hG : 1 ≤ G) :
    ∑ g ∈ Finset.Icc 1 G, (g.divisors.card : ℝ) ≤ (G : ℝ) * (1 + Real.log (G : ℝ)) := by
  classical
  have hG_real : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hcount : ∑ g ∈ Finset.Icc 1 G, g.divisors.card =
      ∑ d ∈ Finset.Icc 1 G, ((Finset.Icc 1 G).filter fun g ↦ d ∣ g).card := by
    have h1 : ∀ g ∈ Finset.Icc 1 G,
        g.divisors.card = ∑ d ∈ Finset.Icc 1 G, if d ∣ g then 1 else 0 := by
      intro g hg
      rcases Finset.mem_Icc.mp hg with ⟨hg1, hgG⟩
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          (Nat.le_of_dvd (by omega) hdvd).trans hgG⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter]
  have hmult_card : ∀ d ∈ Finset.Icc 1 G,
      (((Finset.Icc 1 G).filter fun g ↦ d ∣ g).card : ℝ) ≤ (G : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by positivity
    have hcard : ((Finset.Icc 1 G).filter fun g ↦ d ∣ g).card ≤ G / d := by
      refine (Finset.card_le_card_of_injOn (fun g ↦ g / d)
        (t := Finset.Icc 1 (G / d)) ?_ ?_).trans_eq (by simp [Nat.card_Icc])
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hg_Icc, hdvd⟩
        rcases Finset.mem_Icc.mp hg_Icc with ⟨hg1, hgG⟩
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hgG⟩
        have hle : d ≤ g := Nat.le_of_dvd (by omega) hdvd
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hle)
      · intro g₁ hg₁ g₂ hg₂ heq
        dsimp only at heq
        have hd₁ := (Finset.mem_filter.mp hg₁).2
        have hd₂ := (Finset.mem_filter.mp hg₂).2
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
    have hnat : ((G / d : ℕ) : ℝ) ≤ (G : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self G d
    have hcard_r : (((Finset.Icc 1 G).filter fun g ↦ d ∣ g).card : ℝ) ≤ ((G / d : ℕ) : ℝ) := by
      exact_mod_cast hcard
    exact hcard_r.trans hnat
  calc
    ∑ g ∈ Finset.Icc 1 G, (g.divisors.card : ℝ)
      = ((∑ g ∈ Finset.Icc 1 G, g.divisors.card : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ = ∑ d ∈ Finset.Icc 1 G, (((Finset.Icc 1 G).filter fun g ↦ d ∣ g).card : ℝ) := by
        rw [hcount, Nat.cast_sum]
    _ ≤ ∑ d ∈ Finset.Icc 1 G, (G : ℝ) / (d : ℝ) := Finset.sum_le_sum hmult_card
    _ = (G : ℝ) * ∑ j ∈ Finset.range G, ((j : ℝ) + 1)⁻¹ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
    _ ≤ (G : ℝ) * (1 + Real.log (G : ℝ)) := by
        have h := harmonic_sum_range_le G
        rw [max_eq_right hG_real] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)

private lemma log_le_ten_mul_rpow {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 10 * u ^ ((1 : ℝ) / 10) := by
  have h1 : Real.log (u ^ ((1 : ℝ) / 10)) ≤ u ^ ((1 : ℝ) / 10) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  rw [Real.log_rpow hu] at h1
  linarith

private lemma sum_Icc_rpow_neg_tenth_le (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (-((1 : ℝ) / 10)) ≤
      (10 / 9 : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 10)) ≤
        (10 / 9 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 10) - (k : ℝ) ^ ((9 : ℝ) / 10)) := by
      have hu0 : (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have ham := Real.geom_mean_le_arith_mean2_weighted
        (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10)
        hu0 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      rw [Real.one_rpow, mul_one, mul_one] at ham
      have hdiv_eq : (9 / 10 : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 / 10 =
          1 - (9 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hk1_pos.ne']; ring
      rw [hdiv_eq, Real.div_rpow (Nat.cast_nonneg k) hk1_pos.le] at ham
      have hmul := mul_le_mul_of_nonneg_right ham (Real.rpow_nonneg hk1_pos.le ((9 : ℝ) / 10))
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk1_pos _).ne', sub_mul, one_mul] at hmul
      have hexp : (((k + 1 : ℕ) : ℝ))⁻¹ * ((k + 1 : ℕ) : ℝ) ^ ((9 : ℝ) / 10) =
          ((k + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / 10)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
        norm_num
      rw [mul_assoc, hexp] at hmul
      linarith
    linarith

private lemma sum_Icc_geom_lt_one_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, a ^ j ≤ (1 - a)⁻¹ := by
  have hsub : Finset.Icc 1 J ⊆ Finset.range (J + 1) := fun j hj ↦ by
    rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hj).2; omega
  have h1 : ∑ j ∈ Finset.Icc 1 J, a ^ j ≤ ∑ j ∈ Finset.range (J + 1), a ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg ha0 _
  rw [geom_sum_eq ha1.ne] at h1
  have hneg : 0 < 1 - a := by linarith
  have hpow_nn : 0 ≤ a ^ (J + 1) := pow_nonneg ha0 _
  calc ∑ j ∈ Finset.Icc 1 J, a ^ j
      ≤ (a ^ (J + 1) - 1) / (a - 1) := h1
    _ = (1 - a ^ (J + 1)) / (1 - a) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
    _ ≤ 1 / (1 - a) := div_le_div_of_nonneg_right (by linarith) hneg.le
    _ = (1 - a)⁻¹ := one_div _

/-- Pairwise disjointness of the half-open dyadic intervals $[2^{j-1}, 2^j)$ for $1 \le j \le J$.
-/
theorem pairwiseDisjoint_dyadicIco (J : ℕ) :
    ((Finset.Icc 1 J : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j : ℕ ↦ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j)) := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hj1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
  have hj2 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases Finset.mem_Ico.mp hx1 with ⟨ha1, hb1⟩
  rcases Finset.mem_Ico.mp hx2 with ⟨ha2, hb2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma dyadicIco_cover (N : ℕ) :
    Finset.Icc 1 N ⊆ (Finset.Icc 1 (Nat.log 2 N + 1)).biUnion
      fun j : ℕ ↦ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j) := by
  intro g hg
  rcases Finset.mem_Icc.mp hg with ⟨hg1, hgN⟩
  refine Finset.mem_biUnion.mpr ⟨Nat.log 2 g + 1,
    Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right hgN) 1⟩,
    Finset.mem_Ico.mpr ⟨by simpa using Nat.pow_log_le_self 2 (by omega : g ≠ 0),
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) g⟩⟩

private lemma log_two_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (2 + x) :=
  Real.log_nonneg (by linarith)

private lemma card_Icc_neg_floor_le {B : ℝ} (hB : 0 ≤ B) :
    ((Finset.Icc (-⌊B⌋) ⌊B⌋).card : ℝ) ≤ 2 * B + 1 := by
  have hfl : ⌊B⌋ = (⌊B⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hB).symm
  have hcard : (Finset.Icc (-⌊B⌋) ⌊B⌋).card = 2 * ⌊B⌋₊ + 1 := by
    rw [hfl, Int.card_Icc]; omega
  rw [hcard]
  push_cast
  linarith [Nat.floor_le hB]

private lemma sum_Icc_neg_floor_nz_symm {X : ℝ} (hX : 0 ≤ X) (f : ℝ → ℝ) :
    (∑ z ∈ (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0), f |(z : ℝ)|) =
      2 * ∑ s ∈ Finset.Icc 1 ⌊X⌋₊, f (s : ℝ) := by
  have hfl : ⌊X⌋ = (⌊X⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hX).symm
  set Pos := Finset.Icc (1 : ℤ) ⌊X⌋
  set Neg := Finset.Icc (-⌊X⌋) (-1 : ℤ)
  have hpart : (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0) = Pos ∪ Neg := by
    ext z; simp only [Pos, Neg, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint Pos Neg := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have := (Finset.mem_Icc.mp hz1).1; have := (Finset.mem_Icc.mp hz2).2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hneg_eq : ∑ z ∈ Neg, f |(z : ℝ)| = ∑ z ∈ Pos, f |(z : ℝ)| := by
    refine Finset.sum_bij (fun z _ ↦ -z) ?_ ?_ ?_ ?_
    · intro z hz; rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro z₁ _ z₂ _ h; omega
    · intro z hz; rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
      exact ⟨-z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro z _; simp [Int.cast_neg]
  have hpos_eq : ∑ z ∈ Pos, f |(z : ℝ)| = ∑ s ∈ Finset.Icc 1 ⌊X⌋₊, f (s : ℝ) := by
    refine Finset.sum_bij (fun z _ ↦ z.toNat) ?_ ?_ ?_ ?_
    · intro z hz; rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
      rw [hfl] at h2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := (Finset.mem_Icc.mp hz₁).1; have h2 := (Finset.mem_Icc.mp hz₂).1; omega
    · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
      exact ⟨(s : ℤ), Finset.mem_Icc.mpr ⟨by omega, by rw [hfl]; omega⟩, by omega⟩
    · intro z hz
      have h1 := (Finset.mem_Icc.mp hz).1
      have hz_eq : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hz_eq, abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < z))]
  rw [hneg_eq, hpos_eq]; ring

/-! ### 3. Diagonal (`S = 0`) and `r ∣ g` contributions to clean counting -/

/-- **Diagonal $S = 0$ bound for clean counting**: uniformly for all prime $r$, $k \in \mathbb{Z}$,
and $T \ge 1$, the $S = 0$ slice $\sum_{|P| \le C_P T^2,\, r \mid P} N_{0, P}(T)$ is bounded by
$K_0 (T^2 + T^4 / r)$. -/
theorem exists_sum_pointCountSP_zero_le {C_box C_P : ℝ}
    (hC_box : 0 < C_box) (hC_P : 0 < C_P) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {r : ℕ}, r.Prime → ∀ (k : ℤ) {T : ℝ}, 1 ≤ T →
        (∑ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋,
          if ((k : ZMod r) * ((0 : ℤ) : ZMod r)) = (P : ZMod r) then
            (pointCountSP C_box T 0 P : ℝ)
          else 0) ≤ K₀ * (T ^ 2 + T ^ 4 / (r : ℝ)) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (ε := (1 : ℝ) / 4) (by norm_num)
  let K₁ : ℝ := 2 * (2 * C_box + 1) ^ 2
  let K₂ : ℝ := 4 * C_P * (2 * C_box + 1) * C_div * (4 * C_P) ^ ((1 : ℝ) / 4)
  refine ⟨max K₁ K₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro r hr k T hT
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  set Box := Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋
  have hBox_le : (Box.card : ℝ) ≤ (2 * C_box + 1) * T := by
    have h1 := card_Icc_neg_floor_le (by positivity : 0 ≤ C_box * T)
    nlinarith
  have hP0_bd : (pointCountSP C_box T 0 0 : ℝ) ≤ K₁ * T ^ 2 := by
    rw [pointCountSP_def]
    set Sols := ((Box ×ˢ Box) ×ˢ Box).filter fun t ↦ t.1.1 * t.1.2 + 2 * t.2 * 0 = 0 ^ 2 - 4 * 0
    have hsub : Sols ⊆ ((({(0 : ℤ)} ×ˢ Box) ×ˢ Box) ∪ ((Box ×ˢ {(0 : ℤ)}) ×ˢ Box)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, heq⟩
      rcases Finset.mem_product.mp ht_mem with ⟨ht1, hc⟩
      rcases Finset.mem_product.mp ht1 with ⟨ha, hb⟩
      have hmul0 : t.1.1 * t.1.2 = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with ha0 | hb0
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ha0, hb⟩, hc⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_singleton.mpr hb0⟩, hc⟩)
    have hcard : Sols.card ≤ 2 * Box.card ^ 2 := by
      calc Sols.card
          ≤ (((({(0 : ℤ)} ×ˢ Box) ×ˢ Box) ∪ ((Box ×ˢ {(0 : ℤ)}) ×ˢ Box))).card :=
            Finset.card_le_card hsub
        _ ≤ ((({(0 : ℤ)} ×ˢ Box) ×ˢ Box)).card + (((Box ×ˢ {(0 : ℤ)}) ×ˢ Box)).card :=
            Finset.card_union_le _ _
        _ = 2 * Box.card ^ 2 := by
            simp only [Finset.card_product, Finset.card_singleton]; ring
    have hcard_r : (Sols.card : ℝ) ≤ 2 * (Box.card : ℝ) ^ 2 := by exact_mod_cast hcard
    dsimp [K₁]
    nlinarith [sq_nonneg ((Box.card : ℝ))]
  have hPne_bd : ∀ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋, P ≠ 0 →
      (pointCountSP C_box T 0 P : ℝ) ≤
        2 * (2 * C_box + 1) * C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ 2 := by
    intro P hP hPne
    rw [pointCountSP_def]
    set Sols := ((Box ×ˢ Box) ×ˢ Box).filter fun t ↦ t.1.1 * t.1.2 + 2 * t.2 * 0 = 0 ^ 2 - 4 * P
    let φ : (ℤ × ℤ) × ℤ → (ℕ × Bool) × ℤ := fun t ↦ ((t.1.1.natAbs, decide (t.1.1 < 0)), t.2)
    have hmap : ∀ t ∈ Sols,
        φ t ∈ ((4 * P.natAbs).divisors ×ˢ (Finset.univ : Finset Bool)) ×ˢ Box := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, heq⟩
      have hmul : t.1.1 * t.1.2 = -4 * P := by linarith
      have hdvd : t.1.1.natAbs ∣ 4 * P.natAbs := by
        refine ⟨t.1.2.natAbs, ?_⟩
        have h := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul, Int.natAbs_neg] using h.symm
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨hdvd, by have := Int.natAbs_pos.mpr hPne; omega⟩, Finset.mem_univ _⟩,
        (Finset.mem_product.mp ht_mem).2⟩
    have hinj : Set.InjOn φ (Sols : Set ((ℤ × ℤ) × ℤ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hmul1 : t₁.1.1 * t₁.1.2 = -4 * P := by linarith
      have hmul2 : t₂.1.1 * t₂.1.2 = -4 * P := by linarith
      have habs : t₁.1.1.natAbs = t₂.1.1.natAbs := congrArg (fun x ↦ x.1.1) heq
      have hsgn : decide (t₁.1.1 < 0) = decide (t₂.1.1 < 0) := congrArg (fun x ↦ x.1.2) heq
      have hc : t₁.2 = t₂.2 := congrArg (fun x ↦ x.2) heq
      have ha_eq : t₁.1.1 = t₂.1.1 := by
        have hiff : t₁.1.1 < 0 ↔ t₂.1.1 < 0 := by simpa using hsgn
        omega
      have ha_ne : t₁.1.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmul1; omega
      have hb_eq : t₁.1.2 = t₂.1.2 := mul_left_cancel₀ ha_ne (by rw [hmul1, ← hmul2, ha_eq])
      exact Prod.ext (Prod.ext ha_eq hb_eq) hc
    have hcard : Sols.card ≤ (4 * P.natAbs).divisors.card * 2 * Box.card := by
      have h := Finset.card_le_card_of_injOn φ hmap hinj
      simpa [Finset.card_product, Fintype.card_bool] using h
    have hP_abs : (P.natAbs : ℝ) ≤ C_P * T ^ 2 := by
      have h := (mem_Icc_floor_iff_abs_le' (C_P * T ^ 2) P).mp hP
      rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
    have hdiv_bd : ((4 * P.natAbs).divisors.card : ℝ) ≤
        C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
      have h1 := hC_div (4 * P.natAbs)
      have h2 : ((4 * P.natAbs : ℕ) : ℝ) ≤ (4 * C_P) * T ^ 2 := by push_cast; linarith
      have h3 : (((4 * P.natAbs : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤
          ((4 * C_P) * T ^ 2) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)
      have h4 : ((4 * C_P) * T ^ 2) ^ ((1 : ℝ) / 4) =
          (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast T 2, ← Real.rpow_mul (by linarith)]
        norm_num
      nlinarith
    have hT_half : T ^ ((1 : ℝ) / 2) ≤ T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1 : ℝ) / 2 ≤ 1)
      simpa using h1
    have hcard_r : (Sols.card : ℝ) ≤
        ((4 * P.natAbs).divisors.card : ℝ) * 2 * (Box.card : ℝ) := by exact_mod_cast hcard
    calc (Sols.card : ℝ)
        ≤ ((4 * P.natAbs).divisors.card : ℝ) * 2 * (Box.card : ℝ) := hcard_r
      _ ≤ (C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2)) * 2 * ((2 * C_box + 1) * T) := by
          gcongr
      _ ≤ (C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T) * 2 * ((2 * C_box + 1) * T) := by gcongr
      _ = 2 * (2 * C_box + 1) * C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ 2 := by ring
  set PB := Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋
  set Pnz := PB.filter fun P : ℤ ↦ P ≠ 0 ∧ (P : ZMod r) = 0
  have hPnz_card : (Pnz.card : ℝ) ≤ 2 * C_P * T ^ 2 / (r : ℝ) := by
    let ψ : ℤ → ℕ × Bool := fun P ↦ ((P / (r : ℤ)).natAbs, decide (P < 0))
    have hmap : ∀ P ∈ Pnz,
        ψ P ∈ Finset.Icc 1 ⌊C_P * T ^ 2 / (r : ℝ)⌋₊ ×ˢ (Finset.univ : Finset Bool) := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPB, hPne, hPmod⟩
      have hdvd : (r : ℤ) ∣ P := (ZMod.intCast_zmod_eq_zero_iff_dvd P r).mp hPmod
      have hmul : (r : ℤ) * (P / (r : ℤ)) = P := Int.mul_ediv_cancel' hdvd
      have hq_ne : P / (r : ℤ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; exact hPne hmul.symm
      have hP_abs : |(P : ℝ)| ≤ C_P * T ^ 2 := (mem_Icc_floor_iff_abs_le' _ _).mp hPB
      have hq_abs : (r : ℝ) * (((P / (r : ℤ)).natAbs : ℕ) : ℝ) = |(P : ℝ)| := by
        have h := congrArg Int.natAbs hmul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        have h' : (r : ℝ) * (((P / (r : ℤ)).natAbs : ℕ) : ℝ) = (P.natAbs : ℝ) := by
          exact_mod_cast h
        rw [h', ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hq_ne,
        Nat.le_floor ((le_div_iff₀ hr_pos).mpr ?_)⟩, Finset.mem_univ _⟩
      linarith
    have hinj : Set.InjOn ψ (Pnz : Set ℤ) := by
      intro P₁ hP₁ P₂ hP₂ heq
      have hdvd₁ : (r : ℤ) ∣ P₁ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd P₁ r).mp (Finset.mem_filter.mp hP₁).2.2
      have hdvd₂ : (r : ℤ) ∣ P₂ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd P₂ r).mp (Finset.mem_filter.mp hP₂).2.2
      have hmul₁ : (r : ℤ) * (P₁ / (r : ℤ)) = P₁ := Int.mul_ediv_cancel' hdvd₁
      have hmul₂ : (r : ℤ) * (P₂ / (r : ℤ)) = P₂ := Int.mul_ediv_cancel' hdvd₂
      have habs : (P₁ / (r : ℤ)).natAbs = (P₂ / (r : ℤ)).natAbs := congrArg Prod.fst heq
      have hsgn : decide (P₁ < 0) = decide (P₂ < 0) := congrArg Prod.snd heq
      have hiff : P₁ < 0 ↔ P₂ < 0 := by simpa using hsgn
      have hr_zpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
      have hq_sgn : P₁ / (r : ℤ) < 0 ↔ P₂ / (r : ℤ) < 0 := by
        constructor <;> intro h
        · have hP1_neg : P₁ < 0 := by nlinarith
          have hP2_neg : P₂ < 0 := hiff.mp hP1_neg
          nlinarith
        · have hP2_neg : P₂ < 0 := by nlinarith
          have hP1_neg : P₁ < 0 := hiff.mpr hP2_neg
          nlinarith
      have hq_eq : P₁ / (r : ℤ) = P₂ / (r : ℤ) := by omega
      rw [← hmul₁, ← hmul₂, hq_eq]
    have hcard : Pnz.card ≤ ⌊C_P * T ^ 2 / (r : ℝ)⌋₊ * 2 := by
      have h := Finset.card_le_card_of_injOn ψ hmap hinj
      simpa [Finset.card_product, Nat.card_Icc, Fintype.card_bool] using h
    have hcard_r : (Pnz.card : ℝ) ≤ (⌊C_P * T ^ 2 / (r : ℝ)⌋₊ : ℝ) * 2 := by exact_mod_cast hcard
    have hfl := Nat.floor_le (by positivity : 0 ≤ C_P * T ^ 2 / (r : ℝ))
    have hmul2 : (C_P * T ^ 2 / (r : ℝ)) * 2 = 2 * C_P * T ^ 2 / (r : ℝ) := by ring
    linarith
  have hsum_split :
      (∑ P ∈ PB, if ((k : ZMod r) * ((0 : ℤ) : ZMod r)) = (P : ZMod r) then
        (pointCountSP C_box T 0 P : ℝ) else 0) ≤
      (pointCountSP C_box T 0 0 : ℝ) + ∑ P ∈ Pnz, (pointCountSP C_box T 0 P : ℝ) := by
    have h0_mem : (0 : ℤ) ∈ PB := by
      rw [mem_Icc_floor_iff_abs_le']; simp only [Int.cast_zero, abs_zero]; positivity
    rw [← Finset.add_sum_erase PB _ h0_mem]
    have hterm0 : (if ((k : ZMod r) * ((0 : ℤ) : ZMod r)) = ((0 : ℤ) : ZMod r) then
        (pointCountSP C_box T 0 0 : ℝ) else 0) = (pointCountSP C_box T 0 0 : ℝ) := by
      simp
    rw [hterm0]
    refine add_le_add le_rfl ?_
    have hrest :
        (∑ P ∈ PB.erase 0, if ((k : ZMod r) * ((0 : ℤ) : ZMod r)) = (P : ZMod r) then
          (pointCountSP C_box T 0 P : ℝ) else 0) =
        ∑ P ∈ Pnz, (pointCountSP C_box T 0 P : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P
      simp only [Pnz, Finset.mem_filter, Finset.mem_erase, Int.cast_zero, mul_zero]
      exact ⟨fun ⟨⟨hne, hPB⟩, heq⟩ ↦ ⟨hPB, hne, heq.symm⟩,
        fun ⟨hPB, hne, heq⟩ ↦ ⟨⟨hne, hPB⟩, heq.symm⟩⟩
    exact hrest.le
  have hPnz_sum : ∑ P ∈ Pnz, (pointCountSP C_box T 0 P : ℝ) ≤ K₂ * (T ^ 4 / (r : ℝ)) := by
    calc ∑ P ∈ Pnz, (pointCountSP C_box T 0 P : ℝ)
        ≤ (Pnz.card : ℝ) *
            (2 * (2 * C_box + 1) * C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ 2) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Pnz _ _ fun P hP ↦
            hPne_bd P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2.1
      _ ≤ (2 * C_P * T ^ 2 / (r : ℝ)) *
            (2 * (2 * C_box + 1) * C_div * (4 * C_P) ^ ((1 : ℝ) / 4) * T ^ 2) :=
          mul_le_mul_of_nonneg_right hPnz_card (by positivity)
      _ = K₂ * (T ^ 4 / (r : ℝ)) := by dsimp [K₂]; ring
  calc (∑ P ∈ PB, if ((k : ZMod r) * ((0 : ℤ) : ZMod r)) = (P : ZMod r) then
          (pointCountSP C_box T 0 P : ℝ) else 0)
      ≤ (pointCountSP C_box T 0 0 : ℝ) + ∑ P ∈ Pnz, (pointCountSP C_box T 0 P : ℝ) := hsum_split
    _ ≤ K₁ * T ^ 2 + K₂ * (T ^ 4 / (r : ℝ)) := add_le_add hP0_bd hPnz_sum
    _ ≤ max K₁ K₂ * (T ^ 2 + T ^ 4 / (r : ℝ)) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Divisor-multiple $r \mid g$ bound for clean counting**: uniformly for all prime $r$ and
$T \ge 1$, the sub-sum over $g = \gcd(|S|, |P|)$ divisible by $r$ is bounded by
$K_B (T^4 / r)$. -/
theorem exists_sum_dvd_r_le {C_S C_P : ℝ} (hC_S : 0 < C_S) (hC_P : 0 < C_P) :
    ∃ K_B : ℝ, 0 < K_B ∧
      ∀ {r : ℕ}, r.Prime → ∀ {T : ℝ}, 1 ≤ T →
        (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
          (g.divisors.card : ℝ) *
            ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
              ∑ _P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
                T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))) ≤
          K_B * (T ^ 4 / (r : ℝ)) := by
  have ha_lt : (2 : ℝ) ^ (-((9 : ℝ) / 10)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ha_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-((9 : ℝ) / 10)) := by positivity
  let C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10)
  let C_in : ℝ := 2 * C_log * (10 / 9) * C_S * (2 * C_P + C_S)
  let K_B : ℝ := 88 * C_in * (1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)))⁻¹
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)) := by linarith
  refine ⟨K_B, by positivity, ?_⟩
  intro r hr T hT
  classical
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
  have hinner : ∀ g ∈ Finset.Icc 1 ⌊C_S * T⌋₊,
      (∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
        ∑ _P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
          T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))) ≤
      C_in * (T ^ 4 / (g : ℝ) ^ 2) := by
    intro g hg
    rcases Finset.mem_Icc.mp hg with ⟨hg1, hgN⟩
    have hg_pos : (0 : ℝ) < g := by positivity
    have hg_le : (g : ℝ) ≤ C_S * T :=
      (by exact_mod_cast hgN : (g : ℝ) ≤ (⌊C_S * T⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    set X : ℝ := C_S * T / (g : ℝ)
    have hX1 : 1 ≤ X := (one_le_div hg_pos).mpr hg_le
    have hP_card : ((Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋)
        ⌊C_P * T ^ 2 / (g : ℝ)⌋).card : ℝ) ≤ (2 * C_P + C_S) * (T ^ 2 / (g : ℝ)) := by
      have h1 := card_Icc_neg_floor_le (by positivity : 0 ≤ C_P * T ^ 2 / (g : ℝ))
      have hT_sq : T ≤ T ^ 2 := by nlinarith
      have h1_le : 1 ≤ C_S * (T ^ 2 / (g : ℝ)) := by
        have hX_eq : X = C_S * (T / (g : ℝ)) := by dsimp [X]; ring
        have hmul : C_S * (T / (g : ℝ)) ≤ C_S * (T ^ 2 / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_sq hg_pos.le) hC_S.le
        linarith
      linarith [show 2 * (C_P * T ^ 2 / (g : ℝ)) = 2 * C_P * (T ^ 2 / (g : ℝ)) by ring]
    have hS_nn : 0 ≤ ∑ S' ∈ (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0),
        Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) :=
      Finset.sum_nonneg fun _ _ ↦ log_two_add_nonneg (by positivity)
    have hS_sum :
        (∑ S' ∈ (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0),
          Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))) ≤ 2 * C_log * (10 / 9) * X := by
      rw [sum_Icc_neg_floor_nz_symm (by linarith) (fun t ↦ Real.log (2 + T / ((g : ℝ) * t)))]
      have hterm : ∀ s ∈ Finset.Icc 1 ⌊X⌋₊,
          Real.log (2 + T / ((g : ℝ) * (s : ℝ))) ≤
            C_log * X ^ ((1 : ℝ) / 10) * (s : ℝ) ^ (-((1 : ℝ) / 10)) := by
        intro s hs
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hsX⟩
        have hs_pos : (0 : ℝ) < s := by positivity
        have hXs_ge : 1 ≤ X / (s : ℝ) := (one_le_div hs_pos).mpr
          ((by exact_mod_cast hsX : (s : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith)))
        have harg : 2 + T / ((g : ℝ) * (s : ℝ)) ≤ (2 + C_S⁻¹) * (X / (s : ℝ)) := by
          have hTgs : T / ((g : ℝ) * (s : ℝ)) = C_S⁻¹ * (X / (s : ℝ)) := by
            dsimp [X]; field_simp [hC_S.ne', hg_pos.ne', hs_pos.ne']
          rw [hTgs]; nlinarith
        calc Real.log (2 + T / ((g : ℝ) * (s : ℝ)))
            ≤ Real.log ((2 + C_S⁻¹) * (X / (s : ℝ))) := Real.log_le_log (by positivity) harg
          _ ≤ 10 * ((2 + C_S⁻¹) * (X / (s : ℝ))) ^ ((1 : ℝ) / 10) :=
              log_le_ten_mul_rpow (by positivity)
          _ = C_log * X ^ ((1 : ℝ) / 10) * (s : ℝ) ^ (-((1 : ℝ) / 10)) := by
              dsimp [C_log]
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.div_rpow (by linarith) hs_pos.le, Real.rpow_neg hs_pos.le, div_eq_mul_inv]
              ring
      calc 2 * ∑ s ∈ Finset.Icc 1 ⌊X⌋₊, Real.log (2 + T / ((g : ℝ) * (s : ℝ)))
          ≤ 2 * ∑ s ∈ Finset.Icc 1 ⌊X⌋₊,
              (C_log * X ^ ((1 : ℝ) / 10) * (s : ℝ) ^ (-((1 : ℝ) / 10))) := by
            gcongr with s hs; exact hterm s hs
        _ = 2 * C_log * X ^ ((1 : ℝ) / 10) *
              ∑ s ∈ Finset.Icc 1 ⌊X⌋₊, (s : ℝ) ^ (-((1 : ℝ) / 10)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 2 * C_log * X ^ ((1 : ℝ) / 10) * ((10 / 9 : ℝ) * (⌊X⌋₊ : ℝ) ^ ((9 : ℝ) / 10)) := by
            gcongr; exact sum_Icc_rpow_neg_tenth_le ⌊X⌋₊
        _ ≤ 2 * C_log * X ^ ((1 : ℝ) / 10) * ((10 / 9 : ℝ) * X ^ ((9 : ℝ) / 10)) := by
            gcongr; exact Nat.floor_le (by linarith)
        _ = 2 * C_log * (10 / 9) * (X ^ ((1 : ℝ) / 10) * X ^ ((9 : ℝ) / 10)) := by ring
        _ = 2 * C_log * (10 / 9) * X := by
            rw [← Real.rpow_add (by linarith : 0 < X)]; norm_num
    calc ∑ S' ∈ (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0),
          ∑ _P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
            T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))
        = ((Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋).card : ℝ) * T *
            ∑ S' ∈ (Finset.Icc (-⌊X⌋) ⌊X⌋).filter (· ≠ 0),
              Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ ((2 * C_P + C_S) * (T ^ 2 / (g : ℝ))) * T * (2 * C_log * (10 / 9) * X) := by gcongr
      _ = C_in * (T ^ 4 / (g : ℝ) ^ 2) := by dsimp [C_in, X]; ring
  set N₀ : ℕ := ⌊C_S * T⌋₊ / r
  have hbij :
      (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
        (g.divisors.card : ℝ) * (C_in * (T ^ 4 / (g : ℝ) ^ 2))) ≤
      (2 * C_in * (T ^ 4 / (r : ℝ) ^ 2)) *
        ∑ g₀ ∈ Finset.Icc 1 N₀, (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    have hreindex :
        (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
          (g.divisors.card : ℝ) * (C_in * (T ^ 4 / (g : ℝ) ^ 2))) =
        ∑ g₀ ∈ Finset.Icc 1 N₀,
          (((r * g₀).divisors.card : ℝ) * (C_in * (T ^ 4 / ((r * g₀ : ℕ) : ℝ) ^ 2))) := by
      refine Finset.sum_bij (fun g _ ↦ g / r) ?_ ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgI, hdvd⟩
        rcases Finset.mem_Icc.mp hgI with ⟨hg1, hgN⟩
        exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hr.pos).mpr
          (by simpa using Nat.le_of_dvd (by omega) hdvd), Nat.div_le_div_right hgN⟩
      · intro g₁ hg₁ g₂ hg₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hg₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hg₂).2, heq]
      · intro g₀ hg₀
        rcases Finset.mem_Icc.mp hg₀ with ⟨hg₀1, hg₀N⟩
        have hr_mul : r * g₀ ≤ ⌊C_S * T⌋₊ :=
          (Nat.mul_le_mul_left r hg₀N).trans (Nat.mul_div_le ⌊C_S * T⌋₊ r)
        exact ⟨r * g₀, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hr.one_le], hr_mul⟩, dvd_mul_right r g₀⟩,
          Nat.mul_div_cancel_left g₀ hr.pos⟩
      · intro g hg; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hg).2]
    rw [hreindex]
    refine Finset.sum_le_sum fun g₀ hg₀ ↦ ?_
    have hr_div : r.divisors.card = 2 := by rw [hr.divisors, Finset.card_pair hr.ne_one.symm]
    have htau : ((r * g₀).divisors.card : ℝ) ≤ 2 * (g₀.divisors.card : ℝ) := by
      exact_mod_cast (card_divisors_mul_le r g₀).trans_eq (by rw [hr_div])
    have hg₀_pos : (0 : ℝ) < g₀ := by have := (Finset.mem_Icc.mp hg₀).1; positivity
    calc ((r * g₀).divisors.card : ℝ) * (C_in * (T ^ 4 / ((r * g₀ : ℕ) : ℝ) ^ 2))
        ≤ (2 * (g₀.divisors.card : ℝ)) * (C_in * (T ^ 4 / ((r * g₀ : ℕ) : ℝ) ^ 2)) := by gcongr
      _ = 2 * C_in * (T ^ 4 / (r : ℝ) ^ 2) * ((g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2) := by
          push_cast; field_simp [hr_pos.ne', hg₀_pos.ne']
  have hsum_g₀ : ∑ g₀ ∈ Finset.Icc 1 N₀, (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 ≤
      44 * (1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)))⁻¹ := by
    let J₀ : ℕ := Nat.log 2 N₀ + 1
    have hblock : ∀ j ∈ Finset.Icc 1 J₀,
        ∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j),
          (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 ≤ 44 * ((2 : ℝ) ^ (-((9 : ℝ) / 10))) ^ j := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      set G₀ : ℕ := 2 ^ j
      have hG₀_ge2 : (2 : ℝ) ≤ G₀ := by
        dsimp [G₀]; exact_mod_cast (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1)
      have hG₀_pos : (0 : ℝ) < G₀ := by linarith
      have hsub_G₀ : Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀ ⊆ Finset.Icc 1 G₀ := fun g₀ hg₀ ↦ by
        rcases Finset.mem_Ico.mp hg₀ with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by decide)).trans h1, h2.le⟩
      have hlog_le : 1 + Real.log (G₀ : ℝ) ≤ 11 * (G₀ : ℝ) ^ ((1 : ℝ) / 10) := by
        linarith [log_le_ten_mul_rpow hG₀_pos,
          Real.one_le_rpow (by linarith : (1 : ℝ) ≤ G₀) (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      have hsum_tau : ∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀, (g₀.divisors.card : ℝ) ≤
          11 * (G₀ : ℝ) ^ ((11 : ℝ) / 10) := by
        calc ∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀, (g₀.divisors.card : ℝ)
            ≤ ∑ g₀ ∈ Finset.Icc 1 G₀, (g₀.divisors.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_G₀ fun _ _ _ ↦ by positivity
          _ ≤ (G₀ : ℝ) * (1 + Real.log (G₀ : ℝ)) :=
              sum_card_divisors_Icc_le G₀ (Nat.one_le_pow _ _ (by decide))
          _ ≤ (G₀ : ℝ) * (11 * (G₀ : ℝ) ^ ((1 : ℝ) / 10)) := by gcongr
          _ = 11 * ((G₀ : ℝ) ^ (1 : ℝ) * (G₀ : ℝ) ^ ((1 : ℝ) / 10)) := by rw [Real.rpow_one]; ring
          _ = 11 * (G₀ : ℝ) ^ ((11 : ℝ) / 10) := by rw [← Real.rpow_add hG₀_pos]; norm_num
      have hinv_le : ∀ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀,
          (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 ≤ (g₀.divisors.card : ℝ) * (4 / (G₀ : ℝ) ^ 2) := by
        intro g₀ hg₀
        have hg₀_ge : (G₀ : ℝ) / 2 ≤ (g₀ : ℝ) := by
          have hnat : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          have hreal : (G₀ : ℝ) = 2 * ((2 ^ (j - 1) : ℕ) : ℝ) := by
            dsimp [G₀]; exact_mod_cast hnat
          have h1_r : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ (g₀ : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp hg₀).1
          linarith
        have hg₀_pos : (0 : ℝ) < (g₀ : ℝ) := by linarith
        have hsq : (G₀ : ℝ) ^ 2 / 4 ≤ (g₀ : ℝ) ^ 2 := by nlinarith
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hg₀_pos)]
        have : ((G₀ : ℝ) ^ 2 / 4) * (4 / (G₀ : ℝ) ^ 2) ≤ (g₀ : ℝ) ^ 2 * (4 / (G₀ : ℝ) ^ 2) := by
          gcongr
        linarith [show ((G₀ : ℝ) ^ 2 / 4) * (4 / (G₀ : ℝ) ^ 2) = 1 by field_simp [hG₀_pos.ne']]
      calc ∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀, (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2
          ≤ (∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) G₀, (g₀.divisors.card : ℝ)) *
              (4 / (G₀ : ℝ) ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hinv_le
        _ ≤ (11 * (G₀ : ℝ) ^ ((11 : ℝ) / 10)) * (4 / (G₀ : ℝ) ^ 2) := by gcongr
        _ = 44 * ((G₀ : ℝ) ^ ((11 : ℝ) / 10) * (G₀ : ℝ) ^ (-2 : ℝ)) := by
            rw [Real.rpow_neg hG₀_pos.le, Real.rpow_two, div_eq_mul_inv]; ring
        _ = 44 * (G₀ : ℝ) ^ (-((9 : ℝ) / 10)) := by rw [← Real.rpow_add hG₀_pos]; norm_num
        _ = 44 * ((2 : ℝ) ^ (-((9 : ℝ) / 10))) ^ j := by
            dsimp [G₀]; push_cast; congr 1
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-((9 : ℝ) / 10))) j,
              ← Real.rpow_mul (by norm_num), mul_comm]
    calc ∑ g₀ ∈ Finset.Icc 1 N₀, (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2
        ≤ ∑ g₀ ∈ (Finset.Icc 1 J₀).biUnion
            (fun j : ℕ ↦ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j)),
            (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (dyadicIco_cover N₀) fun _ _ _ ↦ by positivity
      _ = ∑ j ∈ Finset.Icc 1 J₀, ∑ g₀ ∈ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j),
            (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 :=
          Finset.sum_biUnion (pairwiseDisjoint_dyadicIco J₀)
      _ ≤ 44 * ∑ j ∈ Finset.Icc 1 J₀, ((2 : ℝ) ^ (-((9 : ℝ) / 10))) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hblock
      _ ≤ 44 * (1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)))⁻¹ := by
          gcongr; exact sum_Icc_geom_lt_one_le ha_nn ha_lt J₀
  calc (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
        (g.divisors.card : ℝ) *
          ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
            ∑ _P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
              T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)))
      ≤ ∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
          (g.divisors.card : ℝ) * (C_in * (T ^ 4 / (g : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun g hg ↦
          mul_le_mul_of_nonneg_left (hinner g (Finset.mem_filter.mp hg).1) (Nat.cast_nonneg _)
    _ ≤ (2 * C_in * (T ^ 4 / (r : ℝ) ^ 2)) *
          ∑ g₀ ∈ Finset.Icc 1 N₀, (g₀.divisors.card : ℝ) / (g₀ : ℝ) ^ 2 := hbij
    _ ≤ (2 * C_in * (T ^ 4 / (r : ℝ) ^ 2)) * (44 * (1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)))⁻¹) := by
        gcongr
    _ ≤ (2 * C_in * (T ^ 4 / (r : ℝ))) * (44 * (1 - (2 : ℝ) ^ (-((9 : ℝ) / 10)))⁻¹) := by
        gcongr; exact le_self_pow₀ hr1 (by decide)
    _ = K_B * (T ^ 4 / (r : ℝ)) := by dsimp [K_B]; ring

end Papers.arxiv_2411_14181
