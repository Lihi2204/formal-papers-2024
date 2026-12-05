module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_12234.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomial Exponential Sums and Moment Estimates

This module formalizes the exponential sum definitions and second- and fourth-moment estimates of
Section 3 (`\section{Fourier analysis}`, equations `(3.1)` and `(3.2)`, `\label{eq:second}` and
`\label{eq:fourth}`) of Bernert, Browning, Lichtman, and Teräväinen (`arXiv:2410.12234`):

- Orthogonality of the standard additive character `CircleMethod.stdExp` on $[0, 1]$.
- Equation `(3.1)`: second-moment bound
  $\int_0^1 |S_1(\alpha)|^2\,d\alpha \le C_{d,\varepsilon} X^\varepsilon A$.
- Divisor-count bound for $x^j - y^j = n \ne 0$ ($j \ge 2$, $x, y \ge 1$).
- Equation `(3.2)`: fourth-moment bound
  $\int_0^1 |S_1(\alpha)|^4\,d\alpha \le C_{d,\varepsilon} X^\varepsilon A^3 /
  \prod_{j \mid i} A_i$.

## Main declarations

- `Papers.arxiv_2410_12234.monomialExpSum`: the exponential sum
  $S(\alpha) = \sum_{v_i \in [V_i, 2 V_i)} e(\alpha v_0 \prod_{i=1}^d v_i^i)$.
- `Papers.arxiv_2410_12234.continuous_monomialExpSum`: continuity of `monomialExpSum`.
- `Papers.arxiv_2410_12234.monomialExpSum_second_moment_le`: equation `(3.1)`.
- `Papers.arxiv_2410_12234.monomialExpSum_fourth_moment_le`: equation `(3.2)`.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

/-! ### Character Orthogonality on $[0, 1]$ -/

/-- Orthogonality of `CircleMethod.stdExp` on `[0, 1]` at integer frequencies. -/
theorem integral_stdExp_int_mul (m : ℤ) :
    ∫ α in (0 : ℝ)..1, CircleMethod.stdExp ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I * m) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm_ne
    let F : ℝ → ℂ := fun α ↦ CircleMethod.stdExp ((m : ℝ) * α) /
      (2 * Real.pi * Complex.I * m)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (CircleMethod.stdExp ((m : ℝ) * α)) α := by
      intro α _
      have hlin : HasDerivAt
          (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) * t))
          (2 * Real.pi * Complex.I * ((m : ℂ) * 1)) α := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * t) ((m : ℂ) * 1) α :=
          (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (m : ℂ)
        simpa [mul_assoc] using h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * t))
          (2 * Real.pi * Complex.I * m * CircleMethod.stdExp ((m : ℝ) * α)) α := by
        have hc := hlin.cexp
        simp only [CircleMethod.stdExp_def, Complex.ofReal_mul, Complex.ofReal_intCast] at hc ⊢
        exact hc.congr_deriv (by ring)
      refine (h2.div_const (2 * (Real.pi : ℂ) * Complex.I * m)).congr_deriv ?_
      field_simp [h2pi_ne]
    have hint : IntervalIntegrable (fun α : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * α))
        MeasureTheory.volume 0 1 :=
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    rw [mul_one, mul_zero, CircleMethod.stdExp_intCast m, CircleMethod.stdExp_zero, sub_self]

/-! ### Exponential Sum Definition and Continuity -/

/-- The monomial exponential sum
$S(\alpha) = \sum_{v_i \in [V_i, 2 V_i)} e(\alpha v_0 \prod_{i=1}^d v_i^i)$
appearing in Section 3. -/
noncomputable def monomialExpSum (d v₀ : ℕ) (V : Fin d → ℕ) (α : ℝ) : ℂ :=
  ∑ v ∈ Fintype.piFinset (fun i : Fin d ↦ dyadicBox (V i)),
    CircleMethod.stdExp (((v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) : ℕ) : ℝ) * α)

/-- Definitional equality for `monomialExpSum`. -/
theorem monomialExpSum_def (d v₀ : ℕ) (V : Fin d → ℕ) (α : ℝ) :
    monomialExpSum d v₀ V α =
      ∑ v ∈ Fintype.piFinset (fun i : Fin d ↦ dyadicBox (V i)),
        CircleMethod.stdExp (((v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) : ℕ) : ℝ) * α) :=
  rfl

/-- Continuity of `monomialExpSum d v₀ V` on `ℝ`. -/
theorem continuous_monomialExpSum (d v₀ : ℕ) (V : Fin d → ℕ) :
    Continuous (monomialExpSum d v₀ V) := by
  unfold monomialExpSum
  fun_prop

private lemma card_monomial_fiber_le_divisors_pow (d v₀ : ℕ) (V : Fin d → ℕ) {M : ℕ}
    (hM : 1 ≤ M) :
    ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
      (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)).card ≤
      M.divisors.card ^ d := by
  classical
  have hsub : ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
      (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)) ⊆
      Fintype.piFinset (fun _ : Fin d ↦ M.divisors) := by
    intro v hv
    rw [Finset.mem_filter] at hv; rw [Fintype.mem_piFinset]
    intro i; rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hdvd1 : v i ∣ (v i) ^ (i.1 + 1) := dvd_pow_self (v i) (by omega)
    have hdvd2 : (v i) ^ (i.1 + 1) ∣ ∏ j : Fin d, (v j) ^ (j.1 + 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hdvd1.trans (hdvd2.trans ⟨v₀, by linarith [hv.2]⟩)
  calc ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
        (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)).card
      ≤ (Fintype.piFinset (fun _ : Fin d ↦ M.divisors)).card := Finset.card_le_card hsub
    _ = M.divisors.card ^ d := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_subset_monomial_fiber_le {d : ℕ} (S : Finset (Fin d)) (V : Fin d → ℕ)
    {M : ℕ} (hM : 1 ≤ M) :
    ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
      (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)).card ≤
      M.divisors.card ^ S.card := by
  classical
  have hsub : ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
      (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)) ⊆
      Fintype.piFinset (fun _ : {i : Fin d // i ∈ S} ↦ M.divisors) := by
    intro u hu
    rw [Finset.mem_filter] at hu; rw [Fintype.mem_piFinset]
    intro i; rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hdvd1 : u i ∣ (u i) ^ (i.1.1 + 1) := dvd_pow_self (u i) (by omega)
    have hdvd2 : (u i) ^ (i.1.1 + 1) ∣ ∏ j : {j : Fin d // j ∈ S}, (u j) ^ (j.1.1 + 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hdvd1.trans (hu.2 ▸ hdvd2)
  calc ((Fintype.piFinset fun i : {i : Fin d // i ∈ S} ↦ dyadicBox (V i.1)).filter
        (fun u ↦ ∏ i : {i : Fin d // i ∈ S}, (u i) ^ (i.1.1 + 1) = M)).card
      ≤ (Fintype.piFinset (fun _ : {i : Fin d // i ∈ S} ↦ M.divisors)).card :=
        Finset.card_le_card hsub
    _ = M.divisors.card ^ S.card := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-! ### Power-Difference Divisor Bound ($x^j - y^j = n \ne 0$) -/

private lemma pow_add_sub_pow_strictMono {j u : ℕ} (hj : 2 ≤ j) (hu : 1 ≤ u) :
    StrictMono (fun y : ℕ ↦ (y + u) ^ j - y ^ j) := by
  refine strictMono_nat_of_lt_succ fun y ↦ ?_
  have hconv : ∀ k : ℕ, 2 ≤ k →
      (y + u) ^ k + (y + 1) ^ k < (y + 1 + u) ^ k + y ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      have h1 : y ^ k ≤ (y + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 : (y + u) ^ k ≤ (y + 1 + u) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : (y + 1) ^ k < (y + 1 + u) ^ k :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      have hD : (y + 1) ^ k - y ^ k < (y + 1 + u) ^ k - (y + u) ^ k := by omega
      have hmul : y * ((y + 1) ^ k - y ^ k) ≤ (y + u) * ((y + 1 + u) ^ k - (y + u) ^ k) :=
        Nat.mul_le_mul (by omega) hD.le
      have eid1 : (y + u) * ((y + 1 + u) ^ k - (y + u) ^ k) + (y + 1 + u) ^ k =
          (y + 1 + u) ^ (k + 1) - (y + u) ^ (k + 1) := by
        rw [Nat.mul_sub, pow_succ', pow_succ']
        have hle_a : (y + u) * (y + u) ^ k ≤ (y + u) * (y + 1 + u) ^ k :=
          Nat.mul_le_mul_left _ h2
        have hle_b : (y + u) * (y + 1 + u) ^ k + (y + 1 + u) ^ k =
            (y + 1 + u) * (y + 1 + u) ^ k := by ring
        omega
      have eid2 : y * ((y + 1) ^ k - y ^ k) + (y + 1) ^ k =
          (y + 1) ^ (k + 1) - y ^ (k + 1) := by
        rw [Nat.mul_sub, pow_succ', pow_succ']
        have hle_a : y * y ^ k ≤ y * (y + 1) ^ k := Nat.mul_le_mul_left _ h1
        have hle_b : y * (y + 1) ^ k + (y + 1) ^ k = (y + 1) * (y + 1) ^ k := by ring
        omega
      have hpow_le1 : y ^ (k + 1) ≤ (y + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      have hpow_le2 : (y + u) ^ (k + 1) ≤ (y + 1 + u) ^ (k + 1) :=
        Nat.pow_le_pow_left (by omega) _
      omega
  have hlt := hconv j hj
  have hle1 : y ^ j ≤ (y + u) ^ j := Nat.pow_le_pow_left (by omega) j
  have hle2 : (y + 1) ^ j ≤ (y + 1 + u) ^ j := Nat.pow_le_pow_left (by omega) j
  omega

private lemma nat_sub_dvd_pow_sub_pow_aux (x y k : ℕ) (hyx : y ≤ x) :
    (x - y) ∣ (x ^ k - y ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by
      have hxk : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hyx k
      rw [pow_succ', pow_succ', Nat.mul_sub, Nat.sub_mul]
      have hxyk : x * y ^ k ≤ x * x ^ k := Nat.mul_le_mul_left x hxk
      have hyxk : y * y ^ k ≤ x * y ^ k := Nat.mul_le_mul_right (y ^ k) hyx
      omega
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_right (x - y) (y ^ k))

private lemma card_pow_sub_pow_eq_pos_le {j N m : ℕ} (hj : 2 ≤ j) (hm : 1 ≤ m) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = (m : ℤ))).card ≤
      m.divisors.card := by
  classical
  set S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = (m : ℤ))
  let diffMap : ℕ × ℕ → ℕ := fun xy ↦ xy.1 - xy.2
  have hxy_lt : ∀ xy ∈ S, xy.2 < xy.1 := by
    intro xy hxy
    have heq := (Finset.mem_filter.mp hxy).2
    by_contra! hle
    have hpow : (xy.1 : ℤ) ^ j ≤ (xy.2 : ℤ) ^ j := by
      exact_mod_cast Nat.pow_le_pow_left hle j
    linarith [(by positivity : (0 : ℤ) < m)]
  have hmaps : ∀ xy ∈ S, diffMap xy ∈ m.divisors := by
    intro xy hxy
    have hlt := hxy_lt xy hxy
    have heq_z := (Finset.mem_filter.mp hxy).2
    have hpow_le : xy.2 ^ j ≤ xy.1 ^ j := Nat.pow_le_pow_left hlt.le j
    have heq_nat : xy.1 ^ j - xy.2 ^ j = m := by
      have : ((xy.1 ^ j - xy.2 ^ j : ℕ) : ℤ) = (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j := by
        rw [Int.ofNat_sub hpow_le]; push_cast; rfl
      exact Int.ofNat.inj (this.trans heq_z)
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rw [← heq_nat]
    exact nat_sub_dvd_pow_sub_pow_aux xy.1 xy.2 j hlt.le
  have hinj : Set.InjOn diffMap (↑S : Set (ℕ × ℕ)) := by
    intro xy₁ h₁_coe xy₂ h₂_coe hdiff
    have h₁ : xy₁ ∈ S := Finset.mem_coe.mp h₁_coe
    have h₂ : xy₂ ∈ S := Finset.mem_coe.mp h₂_coe
    have hlt₁ := hxy_lt xy₁ h₁
    have hlt₂ := hxy_lt xy₂ h₂
    set u := xy₁.1 - xy₁.2
    have hu1 : 1 ≤ u := by dsimp [u]; omega
    have hx₁ : xy₁.1 = xy₁.2 + u := by dsimp [u]; omega
    have hx₂ : xy₂.1 = xy₂.2 + u := by
      have : xy₂.1 - xy₂.2 = u := hdiff.symm
      omega
    have hval : ∀ xy ∈ S, xy.1 = xy.2 + u → (xy.2 + u) ^ j - xy.2 ^ j = m := by
      intro xy hxy hx_eq
      have heq_z := (Finset.mem_filter.mp hxy).2
      rw [hx_eq] at heq_z
      have hle : xy.2 ^ j ≤ (xy.2 + u) ^ j := Nat.pow_le_pow_left (by omega) j
      have : (((xy.2 + u) ^ j - xy.2 ^ j : ℕ) : ℤ) =
          ((xy.2 + u : ℕ) : ℤ) ^ j - (xy.2 : ℤ) ^ j := by
        rw [Int.ofNat_sub hle]; push_cast; rfl
      exact Int.ofNat.inj (this.trans heq_z)
    have hy_eq : xy₁.2 = xy₂.2 :=
      (pow_add_sub_pow_strictMono hj hu1).injective
        ((hval xy₁ h₁ hx₁).trans (hval xy₂ h₂ hx₂).symm)
    exact Prod.ext (by omega) hy_eq
  calc S.card = (S.image diffMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ m.divisors.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

private lemma card_pow_sub_pow_eq_int_le {j N : ℕ} (hj : 2 ≤ j) {n : ℤ} (hn : n ≠ 0) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = n)).card ≤
      n.natAbs.divisors.card := by
  classical
  have hpos : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  rcases Int.natAbs_eq n with hn_eq | hn_neg
  · rw [hn_eq]
    exact card_pow_sub_pow_eq_pos_le hj hpos
  · let swapMap : ℕ × ℕ ↪ ℕ × ℕ :=
      ⟨Prod.swap, fun p₁ p₂ h ↦ by simpa using congr_arg Prod.swap h⟩
    set S_neg := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = n)
    set S_pos := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = (n.natAbs : ℤ))
    have hsub : S_neg.map swapMap ⊆ S_pos := by
      intro uv huv
      rcases Finset.mem_map.mp huv with ⟨xy, hxy, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product] at hxy ⊢
      refine ⟨⟨hxy.1.2, hxy.1.1⟩, ?_⟩
      change (xy.2 : ℤ) ^ j - (xy.1 : ℤ) ^ j = (n.natAbs : ℤ)
      linarith [hxy.2, hn_neg]
    calc S_neg.card = (S_neg.map swapMap).card := (Finset.card_map swapMap).symm
      _ ≤ S_pos.card := Finset.card_le_card hsub
      _ ≤ n.natAbs.divisors.card := card_pow_sub_pow_eq_pos_le hj hpos

/-! ### Moment Identities via Orthogonality -/

private lemma norm_sq_sum_stdExp_eq_sum_pairs {ι : Type*} (s : Finset ι) (f : ι → ℤ) (α : ℝ) :
    (‖∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)‖ ^ (2 : ℕ) : ℝ) =
      Complex.re (∑ p ∈ s ×ˢ s, CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α)) := by
  have h1 : (‖∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)‖ ^ (2 : ℕ) : ℝ) =
      Complex.normSq (∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [h1]
  have h2 : (Complex.normSq (∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)) : ℂ) =
      (∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)) *
        starRingEnd ℂ (∑ y ∈ s, CircleMethod.stdExp ((f y : ℝ) * α)) := by
    rw [mul_comm, Complex.normSq_eq_conj_mul_self]
  have hre := congr_arg Complex.re h2
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  congr 1
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconj : starRingEnd ℂ (CircleMethod.stdExp ((f p.2 : ℝ) * α)) =
      CircleMethod.stdExp (-((f p.2 : ℝ) * α)) := CircleMethod.star_stdExp _
  rw [hconj, ← CircleMethod.stdExp_add]
  congr 1; push_cast; ring

private lemma integral_norm_sq_sum_stdExp {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, ‖∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)‖ ^ (2 : ℕ) =
      (((s ×ˢ s).filter (fun p ↦ f p.1 = f p.2)).card : ℝ) := by
  classical
  have hfun : (fun α : ℝ ↦ ‖∑ x ∈ s, CircleMethod.stdExp ((f x : ℝ) * α)‖ ^ (2 : ℕ)) =
      fun α : ℝ ↦ ∑ p ∈ s ×ˢ s,
        Complex.re (CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α)) := by
    ext α; rw [norm_sq_sum_stdExp_eq_sum_pairs, Complex.re_sum]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ p ∈ s ×ˢ s,
        (∫ α in (0 : ℝ)..1,
          Complex.re (CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α))) =
          if f p.1 = f p.2 then 1 else 0 := by
      intro p _
      have hint_c : IntervalIntegrable
          (fun α : ℝ ↦ CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α))
          MeasureTheory.volume 0 1 :=
        (CircleMethod.continuous_stdExp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      have hre_int : (∫ α in (0 : ℝ)..1,
            Complex.re (CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α))) =
          Complex.re (∫ α in (0 : ℝ)..1,
            CircleMethod.stdExp (((f p.1 - f p.2 : ℤ) : ℝ) * α)) := by
        simpa using (Complex.reCLM.intervalIntegral_comp_comm hint_c)
      rw [hre_int, integral_stdExp_int_mul (f p.1 - f p.2)]
      by_cases heq : f p.1 = f p.2
      · simp [heq]
      · simp [heq, sub_ne_zero.mpr heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_one]
  · intro p _
    exact (Complex.continuous_re.comp
      (CircleMethod.continuous_stdExp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1

/-! ### Equation `(3.1)`: Second-Moment Bound -/

/-- **Equation `(3.1)`**: For any $d \in \mathbb{N}$ and $\varepsilon > 0$,
there exists $C_{2} > 0$ depending only on $d$ and $\varepsilon$ such that for all $X \ge 1$,
$v_0 \ge 1$, and dyadic parameters $\mathbf{V} : \mathrm{Fin}\;d \to \mathbb{N}$ with
$\prod_{i=1}^d V_i^i \le X$,
$$\int_0^1 |S(\alpha)|^2\,d\alpha \le C_2 X^\varepsilon \prod_{i=1}^d V_i.$$ -/
theorem monomialExpSum_second_moment_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₂ > (0 : ℝ), ∀ (X : ℝ) (v₀ : ℕ) (V : Fin d → ℕ),
      1 ≤ X → 1 ≤ v₀ → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X →
      (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ)) ≤
        C₂ * X ^ ε * ∏ i : Fin d, (V i : ℝ) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun X v₀ V hX _ _ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hnorm1 : ∀ α : ℝ, ‖monomialExpSum 0 v₀ V α‖ ^ (2 : ℕ) = 1 := fun α ↦ by
      have hcard1 : (Fintype.piFinset fun i : Fin 0 ↦ dyadicBox (V i)) = {Fin.elim0} := by
        ext v
        rw [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim v Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
      rw [monomialExpSum_def, hcard1, Finset.sum_singleton, CircleMethod.norm_stdExp, one_pow]
    simp_rw [hnorm1]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_mul]
    exact Real.one_le_rpow hX hε.le
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    let δ : ℝ := ε / d
    have hδ : 0 < δ := div_pos hε hd_rpos
    let C_div : ℝ := Nat.divisorRpowBoundConst δ
    have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hδ
    let K_M : ℕ := 2 ^ (d * (d + 1))
    let C₂ : ℝ := (C_div ^ d) * ((K_M : ℝ) ^ ε)
    have hC₂_pos : 0 < C₂ := by positivity
    refine ⟨C₂, hC₂_pos, fun X v₀ V hX hv₀_pos hVpow ↦ ?_⟩
    by_cases hzero : ∃ i, V i = 0
    · rcases hzero with ⟨i₀, hi₀⟩
      have hempty : (Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have := Fintype.mem_piFinset.mp hv i₀
        rw [hi₀, dyadicBox_def] at this; simp at this
      have hS0 : ∀ α, ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) = 0 := fun α ↦ by
        rw [monomialExpSum_def, hempty, Finset.sum_empty, norm_zero, zero_pow (by norm_num)]
      simp_rw [hS0]
      rw [intervalIntegral.integral_zero]
      positivity
    push Not at hzero
    set Box := Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)
    let f_int : (Fin d → ℕ) → ℤ := fun v ↦ (v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) : ℕ)
    have hS_eq : ∀ α, monomialExpSum d v₀ V α =
        ∑ v ∈ Box, CircleMethod.stdExp ((f_int v : ℝ) * α) := fun α ↦ by
      rw [monomialExpSum_def]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp [f_int]; norm_cast
    simp_rw [hS_eq]
    rw [integral_norm_sq_sum_stdExp Box f_int]
    have hmaps1 : ∀ p ∈ (Box ×ˢ Box).filter (fun p ↦ f_int p.1 = f_int p.2), p.1 ∈ Box :=
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps1, Nat.cast_sum]
    have hfib_le : ∀ v₁ ∈ Box,
        ((((Box ×ˢ Box).filter (fun p ↦ f_int p.1 = f_int p.2)).filter
          (fun p ↦ p.1 = v₁)).card : ℝ) ≤ C₂ * X ^ ε := by
      intro v₁ hv₁
      let M : ℕ := ∏ i : Fin d, (v₁ i) ^ (i.1 + 1)
      have hv₁_pos : ∀ i, 1 ≤ v₁ i := fun i ↦ by
        have := (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hv₁ i)).1
        have := hzero i; omega
      have hM_pos : 1 ≤ M := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (hv₁_pos i)
      have hM_le : (M : ℝ) ≤ (K_M : ℝ) * X := by
        have hsum_le : ∑ i : Fin d, (i.1 + 1) ≤ d * (d + 1) :=
          (Finset.sum_le_sum fun i _ ↦ (by omega : i.1 + 1 ≤ d + 1)).trans_eq (by simp)
        calc (M : ℝ) = ∏ i : Fin d, (v₁ i : ℝ) ^ (i.1 + 1) := by dsimp [M]; push_cast; rfl
          _ ≤ ∏ i : Fin d, (2 * (V i : ℝ)) ^ (i.1 + 1) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
              exact pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast (mem_dyadicBox_iff.mp
                  (Fintype.mem_piFinset.mp hv₁ i)).2.le) _
          _ = (2 : ℝ) ^ (∑ i : Fin d, (i.1 + 1)) * ∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1) := by
              rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
          _ ≤ (K_M : ℝ) * X := by
              dsimp [K_M]; push_cast
              exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsum_le) hVpow
                (by positivity) (by positivity)
      set fib := ((Box ×ˢ Box).filter (fun p ↦ f_int p.1 = f_int p.2)).filter (fun p ↦ p.1 = v₁)
      have hinj2 : Set.InjOn Prod.snd (↑fib : Set ((Fin d → ℕ) × (Fin d → ℕ))) :=
        fun p₁ hp₁ p₂ hp₂ hsnd ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext (h1.trans h2.symm) hsnd
      have himg_sub : fib.image Prod.snd ⊆
          Box.filter (fun v₂ ↦ 1 * ∏ i : Fin d, (v₂ i) ^ (i.1 + 1) = M) := by
        intro v₂ hv₂
        rcases Finset.mem_image.mp hv₂ with ⟨p, hp, rfl⟩
        have hp_f := (Finset.mem_filter.mp hp).1
        have hp_1 : p.1 = v₁ := (Finset.mem_filter.mp hp).2
        have hp_box2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp_f).1).2
        have heq_f : f_int v₁ = f_int p.2 := hp_1 ▸ (Finset.mem_filter.mp hp_f).2
        have heq_nat : v₀ * M = v₀ * ∏ i : Fin d, (p.2 i) ^ (i.1 + 1) := Int.ofNat.inj heq_f
        have heq_prod : ∏ i : Fin d, (p.2 i) ^ (i.1 + 1) = M :=
          (Nat.mul_right_inj (by omega : v₀ ≠ 0)).mp heq_nat.symm
        exact Finset.mem_filter.mpr ⟨hp_box2, by rw [one_mul, heq_prod]⟩
      have hcard_fib : fib.card ≤ M.divisors.card ^ d := by
        rw [← Finset.card_image_of_injOn hinj2]
        exact (Finset.card_le_card himg_sub).trans
          (card_monomial_fiber_le_divisors_pow d 1 V hM_pos)
      have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ M
      calc (fib.card : ℝ) ≤ (M.divisors.card : ℝ) ^ d := by exact_mod_cast hcard_fib
        _ ≤ (C_div * ((K_M : ℝ) * X) ^ δ) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (htau.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hM_le hδ.le) hC_div_pos.le)) d
        _ = (C_div ^ d) * ((K_M : ℝ) * X) ^ ε := by
            rw [mul_pow, ← Real.rpow_natCast (((K_M : ℝ) * X) ^ δ) d,
              ← Real.rpow_mul (by positivity)]
            congr 2; dsimp [δ]; field_simp [hd_rpos.ne']
        _ = C₂ * X ^ ε := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C₂]; ring
    have hBox_card : (Box.card : ℝ) = ∏ i : Fin d, (V i : ℝ) := by
      dsimp [Box]; simp [Nat.cast_prod]
    calc ∑ v₁ ∈ Box, ((((Box ×ˢ Box).filter (fun p ↦ f_int p.1 = f_int p.2)).filter
            (fun p ↦ p.1 = v₁)).card : ℝ)
        ≤ ∑ _v₁ ∈ Box, (C₂ * X ^ ε) := Finset.sum_le_sum hfib_le
      _ = C₂ * X ^ ε * ∏ i : Fin d, (V i : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hBox_card, mul_comm]

/-! ### Equation `(3.2)`: Fourth-Moment Bound -/

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ (2 : ℕ) ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ (2 : ℕ) := by
  classical
  have hreal : ∀ (t : Finset ι) (g : ι → ℝ),
      (∑ i ∈ t, g i) ^ (2 : ℕ) ≤ (t.card : ℝ) * ∑ i ∈ t, g i ^ (2 : ℕ) := by
    intro t g
    induction t using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, Finset.card_insert_of_notMem hat,
        Nat.cast_add, Nat.cast_one]
      have hdiff : ∀ x ∈ t, 0 ≤ (g a - g x) ^ (2 : ℕ) := fun x _ ↦ sq_nonneg _
      have hsum_nn : 0 ≤ ∑ x ∈ t, (g a - g x) ^ (2 : ℕ) := Finset.sum_nonneg hdiff
      have hexp : ∑ x ∈ t, (g a - g x) ^ (2 : ℕ) =
          (t.card : ℝ) * g a ^ (2 : ℕ) - 2 * g a * (∑ x ∈ t, g x) + ∑ x ∈ t, g x ^ (2 : ℕ) := by
        have h1 : ∀ x : ι, (g a - g x) ^ (2 : ℕ) =
            g a ^ (2 : ℕ) - 2 * g a * g x + g x ^ (2 : ℕ) := fun _ ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
      nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2).trans (hreal s fun i ↦ ‖z i‖)

private lemma bound_fourth_moment_full_card (d : ℕ) {j : ℕ} (hj2 : 2 ≤ j) (hjd : j ≤ d)
    {ε : ℝ} (hε : 0 < ε) (X : ℝ) (V : Fin d → ℕ)
    (hX : 1 ≤ X) (hV1 : ∀ i, 1 ≤ V i) (hVpow : (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X) :
    let J : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ j ∣ (i.1 + 1))
    let Jc : Finset (Fin d) := Finset.univ \ J
    let BoxAll := Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)
    let BoxJ := Fintype.piFinset fun i : {i : Fin d // i ∈ J} ↦ dyadicBox (V i.1)
    let BoxJc := Fintype.piFinset fun i : {i : Fin d // i ∈ Jc} ↦ dyadicBox (V i.1)
    let QuadSet := (BoxJ ×ˢ BoxAll) ×ˢ (BoxJ ×ˢ BoxAll)
    let prodJc : ({i : Fin d // i ∈ Jc} → ℕ) → ℕ :=
      fun w ↦ ∏ i : {i : Fin d // i ∈ Jc}, (w i) ^ (i.1.1 + 1)
    let prodJ : ({i : Fin d // i ∈ J} → ℕ) → ℕ :=
      fun u ↦ ∏ i : {i : Fin d // i ∈ J}, (u i) ^ (i.1.1 + 1)
    let prodAll : (Fin d → ℕ) → ℕ := fun v ↦ ∏ i : Fin d, (v i) ^ (i.1 + 1)
    let δ : ℝ := ε / (2 * (d : ℝ) + 1)
    let C_div : ℝ := max 1 (Nat.divisorRpowBoundConst δ)
    let K_M : ℕ := 2 ^ (d * (d + 1))
    let C₄ : ℝ := 2 * ((C_div ^ (2 * d + 1)) * ((K_M : ℝ) ^ ε))
    (((BoxJc ×ˢ QuadSet).filter (fun wq ↦
      prodJc wq.1 * prodJ wq.2.1.1 + prodAll wq.2.1.2 =
      prodJc wq.1 * prodJ wq.2.2.1 + prodAll wq.2.2.2)).card : ℝ) ≤
      C₄ * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by
  classical
  intro J Jc BoxAll BoxJ BoxJc QuadSet prodJc prodJ prodAll δ C_div K_M C₄
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hC_div_ge1 : 1 ≤ C_div := le_max_left _ _
  have hC_div_pos : 0 < C_div := by positivity
  have hK_M_pos : 1 ≤ K_M := Nat.one_le_two_pow
  let C_tau : ℝ := (C_div ^ (2 * d + 1)) * ((K_M : ℝ) ^ ε)
  have hsplit_prod : ∀ {M : Type} [CommMonoid M] (g : Fin d → M),
      (∏ i : Fin d, g i) = (∏ i ∈ Jc, g i) * (∏ i ∈ J, g i) := by
    intro M _ g
    rw [← Finset.prod_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ J)]
  let glueVec : ({i : Fin d // i ∈ Jc} → ℕ) → ({i : Fin d // i ∈ J} → ℕ) → (Fin d → ℕ) :=
    fun w u i ↦ if hi : i ∈ J then u ⟨i, hi⟩
      else w ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hglue_mem : ∀ w ∈ BoxJc, ∀ u ∈ BoxJ, glueVec w u ∈ BoxAll := by
    intro w hw u hu
    rw [Fintype.mem_piFinset]
    intro i; dsimp [glueVec]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp hu ⟨i, hi⟩
    · exact Fintype.mem_piFinset.mp hw ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hglue_prod : ∀ w u,
      (∏ i : Fin d, (glueVec w u i) ^ (i.1 + 1)) =
        (∏ i : {i : Fin d // i ∈ Jc}, (w i) ^ (i.1.1 + 1)) *
          (∏ i : {i : Fin d // i ∈ J}, (u i) ^ (i.1.1 + 1)) := by
    intro w u
    rw [hsplit_prod (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
    congr 1
    · rw [← Finset.prod_coe_sort Jc (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_not : i.1 ∉ J := (Finset.mem_sdiff.mp i.2).2
      dsimp [glueVec]; simp only [hi_not, ↓reduceDIte]
    · rw [← Finset.prod_coe_sort J (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [glueVec]; simp only [i.2, ↓reduceDIte]
  let WQTup : Type := ({i : Fin d // i ∈ Jc} → ℕ) ×
    ((({i : Fin d // i ∈ J} → ℕ) × (Fin d → ℕ)) ×
     (({i : Fin d // i ∈ J} → ℕ) × (Fin d → ℕ)))
  let FullSet : Finset WQTup := (BoxJc ×ˢ QuadSet).filter (fun wq ↦
    prodJc wq.1 * prodJ wq.2.1.1 + prodAll wq.2.1.2 =
    prodJc wq.1 * prodJ wq.2.2.1 + prodAll wq.2.2.2)
  let FullZero : Finset WQTup := FullSet.filter (fun wq ↦ prodAll wq.2.1.2 = prodAll wq.2.2.2)
  let FullNonzero : Finset WQTup := FullSet.filter (fun wq ↦ prodAll wq.2.1.2 ≠ prodAll wq.2.2.2)
  have hfull_le : FullSet.card ≤ FullZero.card + FullNonzero.card := by
    have hsub : FullSet ⊆ FullZero ∪ FullNonzero := fun wq hwq ↦ by
      by_cases heq : prodAll wq.2.1.2 = prodAll wq.2.2.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwq, heq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwq, heq⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_exp_le : ∑ i : Fin d, (i.1 + 1) ≤ d * (d + 1) :=
    (Finset.sum_le_sum fun i _ ↦ (by omega : i.1 + 1 ≤ d + 1)).trans_eq (by simp)
  have hprodAll_bds : ∀ v ∈ BoxAll, 1 ≤ prodAll v ∧ (prodAll v : ℝ) ≤ (K_M : ℝ) * X := by
    intro v hv
    have hv_pos : ∀ i, 1 ≤ v i := fun i ↦ by
      have := (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hv i)).1
      have := hV1 i; omega
    refine ⟨Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (hv_pos i), ?_⟩
    calc (prodAll v : ℝ) = ∏ i : Fin d, (v i : ℝ) ^ (i.1 + 1) := by dsimp [prodAll]; push_cast; rfl
      _ ≤ ∏ i : Fin d, (2 * (V i : ℝ)) ^ (i.1 + 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          exact pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hv i)).2.le) _
      _ = (2 : ℝ) ^ (∑ i : Fin d, (i.1 + 1)) * ∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
      _ ≤ (K_M : ℝ) * X := by
          dsimp [K_M]; push_cast
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsum_exp_le) hVpow
            (by positivity) (by positivity)
  have hprodJ_bds : ∀ u ∈ BoxJ, 1 ≤ prodJ u ∧ (prodJ u : ℝ) ≤ (K_M : ℝ) * X := by
    intro u hu
    let w₀ : {i : Fin d // i ∈ Jc} → ℕ := fun i ↦ V i.1
    have hw₀ : w₀ ∈ BoxJc := Fintype.mem_piFinset.mpr fun i ↦ by
      dsimp [w₀]
      exact mem_dyadicBox_iff.mpr ⟨le_rfl, by have := hV1 i.1; omega⟩
    have hgl := hprodAll_bds (glueVec w₀ u) (hglue_mem w₀ hw₀ u hu)
    have hprodJc_pos : 1 ≤ prodJc w₀ := Finset.one_le_prod fun i _ ↦
      Nat.one_le_pow _ _ (hV1 i.1)
    have hle_gl : prodJ u ≤ prodAll (glueVec w₀ u) := by
      dsimp [prodAll]; rw [hglue_prod]
      exact Nat.le_mul_of_pos_left _ hprodJc_pos
    have hu_pos : 1 ≤ prodJ u := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (by
      have := (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hu i)).1
      have := hV1 i.1; omega)
    exact ⟨hu_pos, (Nat.cast_le.mpr hle_gl).trans hgl.2⟩
  have htau_pair : ∀ {M₁ M₂ r₁ r₂ : ℕ},
      (M₁ : ℝ) ≤ (K_M : ℝ) * X → (M₂ : ℝ) ≤ (K_M : ℝ) * X → r₁ + r₂ ≤ 2 * d + 1 →
      ((M₁.divisors.card ^ r₁ * M₂.divisors.card ^ r₂ : ℕ) : ℝ) ≤ C_tau * X ^ ε := by
    intro M₁ M₂ r₁ r₂ hM₁ hM₂ hr
    have hKX1 : 1 ≤ (K_M : ℝ) * X := by
      have : (1 : ℝ) ≤ K_M := by exact_mod_cast hK_M_pos
      nlinarith
    have hbase_ge1 : 1 ≤ C_div * ((K_M : ℝ) * X) ^ δ :=
      one_le_mul_of_one_le_of_one_le hC_div_ge1 (Real.one_le_rpow hKX1 hδ.le)
    have h1 : (M₁.divisors.card : ℝ) ≤ C_div * ((K_M : ℝ) * X) ^ δ :=
      ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ M₁).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM₁ hδ.le) hC_div_pos.le)
    have h2 : (M₂.divisors.card : ℝ) ≤ C_div * ((K_M : ℝ) * X) ^ δ :=
      ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ M₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM₂ hδ.le) hC_div_pos.le)
    push_cast
    calc (M₁.divisors.card : ℝ) ^ r₁ * (M₂.divisors.card : ℝ) ^ r₂
        ≤ (C_div * ((K_M : ℝ) * X) ^ δ) ^ r₁ * (C_div * ((K_M : ℝ) * X) ^ δ) ^ r₂ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 r₁)
            (pow_le_pow_left₀ (by positivity) h2 r₂) (by positivity) (by positivity)
      _ = (C_div * ((K_M : ℝ) * X) ^ δ) ^ (r₁ + r₂) := (pow_add _ r₁ r₂).symm
      _ ≤ (C_div * ((K_M : ℝ) * X) ^ δ) ^ (2 * d + 1) := pow_le_pow_right₀ hbase_ge1 hr
      _ = (C_div ^ (2 * d + 1)) * ((K_M : ℝ) * X) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast (((K_M : ℝ) * X) ^ δ) (2 * d + 1),
            ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [δ]; push_cast
          have hpos2d : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
          field_simp [hpos2d.ne']
      _ = C_tau * X ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C_tau]; ring
  have hcard_All : (BoxAll.card : ℝ) = ∏ i : Fin d, (V i : ℝ) := by
    dsimp [BoxAll]; simp [Nat.cast_prod]
  have hcard_Jc : (BoxJc.card : ℝ) = ∏ i ∈ Jc, (V i : ℝ) := by
    have hc : BoxJc.card = ∏ i ∈ Jc, V i := by
      dsimp [BoxJc]; rw [Fintype.card_piFinset]; simp only [card_dyadicBox]
      exact Finset.prod_coe_sort Jc V
    rw [hc]; push_cast; rfl
  have hcard_J : (BoxJ.card : ℝ) = ∏ i ∈ J, (V i : ℝ) := by
    have hc : BoxJ.card = ∏ i ∈ J, V i := by
      dsimp [BoxJ]; rw [Fintype.card_piFinset]; simp only [card_dyadicBox]
      exact Finset.prod_coe_sort J V
    rw [hc]; push_cast; rfl
  have hJc_mul_J : (BoxJc.card : ℝ) * (BoxJ.card : ℝ) = (BoxAll.card : ℝ) := by
    rw [hcard_Jc, hcard_J, hcard_All, ← hsplit_prod (fun i ↦ (V i : ℝ))]
  have hZero_bound : (FullZero.card : ℝ) ≤ C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by
    let proj0 : WQTup → ({i : Fin d // i ∈ Jc} → ℕ) × (({i : Fin d // i ∈ J} → ℕ) × (Fin d → ℕ)) :=
      fun wq ↦ (wq.1, wq.2.1)
    have hmaps0 : ∀ wq ∈ FullZero, proj0 wq ∈ BoxJc ×ˢ (BoxJ ×ˢ BoxAll) := by
      intro wq hwq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwq).1).1
      rcases Finset.mem_product.mp h1 with ⟨hw, hq⟩
      exact Finset.mem_product.mpr ⟨hw, (Finset.mem_product.mp hq).1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps0, Nat.cast_sum]
    have hfib0 : ∀ wuv ∈ BoxJc ×ˢ (BoxJ ×ˢ BoxAll),
        (((FullZero.filter (fun wq ↦ proj0 wq = wuv)).card : ℕ) : ℝ) ≤ C_tau * X ^ ε := by
      intro wuv hwuv
      rcases Finset.mem_product.mp hwuv with ⟨hw, huv⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have hu_bds := hprodJ_bds wuv.2.1 hu
      have hv_bds := hprodAll_bds wuv.2.2 hv
      have hpw_pos : 1 ≤ prodJc wuv.1 := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (by
        have := (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hw i)).1
        have := hV1 i.1; omega)
      let fib : Finset WQTup := FullZero.filter (fun wq ↦ proj0 wq = wuv)
      let rem0 : WQTup → ({i : Fin d // i ∈ J} → ℕ) × (Fin d → ℕ) := fun wq ↦ wq.2.2
      have hinj0 : Set.InjOn rem0 (↑fib : Set WQTup) := fun x₁ hx₁ x₂ hx₂ hr ↦ by
        have hp₁ : proj0 x₁ = wuv := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
        have hp₂ : proj0 x₂ = wuv := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
        have h12 := hp₁.trans hp₂.symm
        exact Prod.ext (Prod.mk.inj h12).1 (Prod.ext (Prod.mk.inj h12).2 hr)
      let FJ := BoxJ.filter (fun u' ↦ prodJ u' = prodJ wuv.2.1)
      let FAll := BoxAll.filter (fun v' ↦ 1 * prodAll v' = prodAll wuv.2.2)
      have himg0 : fib.image rem0 ⊆ FJ ×ˢ FAll := by
        intro uv' huv'
        rcases Finset.mem_image.mp huv' with ⟨wq, hwq, rfl⟩
        have hwq_z := (Finset.mem_filter.mp hwq).1
        have hwq_p : proj0 wq = wuv := (Finset.mem_filter.mp hwq).2
        have hw_eq : wq.1 = wuv.1 := (Prod.mk.inj hwq_p).1
        have hu_eq : wq.2.1.1 = wuv.2.1 := (Prod.mk.inj (Prod.mk.inj hwq_p).2).1
        have hv_eq : wq.2.1.2 = wuv.2.2 := (Prod.mk.inj (Prod.mk.inj hwq_p).2).2
        have hwq_f := (Finset.mem_filter.mp hwq_z).1
        have hv_same : prodAll wq.2.1.2 = prodAll wq.2.2.2 := (Finset.mem_filter.mp hwq_z).2
        have heq_main := (Finset.mem_filter.mp hwq_f).2
        have hq_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hwq_f).1).2
        have huv'_mem := (Finset.mem_product.mp hq_mem).2
        have hmul_eq : prodJc wuv.1 * prodJ wuv.2.1 = prodJc wuv.1 * prodJ wq.2.2.1 := by
          rw [← hw_eq, ← hu_eq]; omega
        have hu'_same : prodJ wq.2.2.1 = prodJ wuv.2.1 :=
          (Nat.mul_right_inj (by omega)).mp hmul_eq.symm
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huv'_mem).1, hu'_same⟩,
           Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huv'_mem).2,
             by rw [one_mul, ← hv_same, hv_eq]⟩⟩
      have hFJ_card : FJ.card ≤ (prodJ wuv.2.1).divisors.card ^ J.card :=
        card_subset_monomial_fiber_le J V hu_bds.1
      have hFAll_card : FAll.card ≤ (prodAll wuv.2.2).divisors.card ^ d :=
        card_monomial_fiber_le_divisors_pow d 1 V hv_bds.1
      have hJ_le_d : J.card ≤ d :=
        (Finset.card_le_card (Finset.subset_univ J)).trans_eq (by simp)
      have hcf : fib.card ≤ (prodJ wuv.2.1).divisors.card ^ J.card *
          (prodAll wuv.2.2).divisors.card ^ d := by
        rw [← Finset.card_image_of_injOn hinj0]
        exact (Finset.card_le_card himg0).trans
          ((Finset.card_product FJ FAll).le.trans (Nat.mul_le_mul hFJ_card hFAll_card))
      exact (Nat.cast_le.mpr hcf).trans (htau_pair hu_bds.2 hv_bds.2 (by omega))
    calc ∑ wuv ∈ BoxJc ×ˢ (BoxJ ×ˢ BoxAll),
          (((FullZero.filter (fun wq ↦ proj0 wq = wuv)).card : ℕ) : ℝ)
        ≤ ∑ _wuv ∈ BoxJc ×ˢ (BoxJ ×ˢ BoxAll), (C_tau * X ^ ε) := Finset.sum_le_sum hfib0
      _ = C_tau * X ^ ε * ((BoxJc ×ˢ (BoxJ ×ˢ BoxAll)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by
          rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul,
            ← mul_assoc (BoxJc.card : ℝ), hJc_mul_J]
          ring
  let rootJ : ({i : Fin d // i ∈ J} → ℕ) → ℕ :=
    fun u ↦ ∏ i : {i : Fin d // i ∈ J}, (u i) ^ ((i.1.1 + 1) / j)
  have hrootJ_pow : ∀ u, (rootJ u) ^ j = prodJ u := by
    intro u
    dsimp [rootJ, prodJ]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul]
    have hdvd : j ∣ (i.1.1 + 1) := (Finset.mem_filter.mp i.2).2
    rw [Nat.div_mul_cancel hdvd]
  let N_root : ℕ := ∏ i : {i : Fin d // i ∈ J}, (2 * V i.1) ^ ((i.1.1 + 1) / j)
  have hrootJ_bds : ∀ u ∈ BoxJ, 1 ≤ rootJ u ∧ rootJ u ≤ N_root ∧
      (rootJ u : ℝ) ≤ (K_M : ℝ) * X := by
    intro u hu
    have hu_pos : ∀ i, 1 ≤ u i := fun i ↦ by
      have := (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hu i)).1
      have := hV1 i.1; omega
    have hr1 : 1 ≤ rootJ u := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (hu_pos i)
    have hrN : rootJ u ≤ N_root := Finset.prod_le_prod fun i _ ↦
      Nat.pow_le_pow_left
        (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hu i)).2.le _
    have hr_le_prodJ : rootJ u ≤ prodJ u := by
      rw [← hrootJ_pow u]
      exact Nat.le_self_pow (by omega : j ≠ 0) _
    exact ⟨hr1, hrN, (Nat.cast_le.mpr hr_le_prodJ).trans (hprodJ_bds u hu).2⟩
  have hcard_rootJ_fiber : ∀ {R : ℕ}, 1 ≤ R →
      (BoxJ.filter (fun u ↦ rootJ u = R)).card ≤ R.divisors.card ^ J.card := by
    intro R hR
    have hsub : BoxJ.filter (fun u ↦ rootJ u = R) ⊆
        Fintype.piFinset (fun _ : {i : Fin d // i ∈ J} ↦ R.divisors) := by
      intro u hu
      have hroot_eq : rootJ u = R := (Finset.mem_filter.mp hu).2
      rw [Fintype.mem_piFinset]
      intro i
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      have hdvd_j : j ∣ (i.1.1 + 1) := (Finset.mem_filter.mp i.2).2
      have hq_ne0 : (i.1.1 + 1) / j ≠ 0 := by
        rcases hdvd_j with ⟨k, hk⟩
        have hk0 : k ≠ 0 := by
          intro hk_zero
          rw [hk_zero, mul_zero] at hk
          omega
        rw [hk, Nat.mul_div_cancel_left _ (by omega)]
        exact hk0
      have hd1 : u i ∣ (u i) ^ ((i.1.1 + 1) / j) := dvd_pow_self (u i) hq_ne0
      have hd2 : (u i) ^ ((i.1.1 + 1) / j) ∣ rootJ u :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact hd1.trans (hroot_eq ▸ hd2)
    calc (BoxJ.filter (fun u ↦ rootJ u = R)).card
        ≤ (Fintype.piFinset (fun _ : {i : Fin d // i ∈ J} ↦ R.divisors)).card :=
          Finset.card_le_card hsub
      _ = R.divisors.card ^ J.card := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  let B_tau : ℝ := C_div * ((K_M : ℝ) * X) ^ δ
  have hKX1 : 1 ≤ (K_M : ℝ) * X := by
    have : (1 : ℝ) ≤ K_M := by exact_mod_cast hK_M_pos
    nlinarith
  have hB_tau_ge1 : 1 ≤ B_tau :=
    one_le_mul_of_one_le_of_one_le hC_div_ge1 (Real.one_le_rpow hKX1 hδ.le)
  have hB_tau_nn : 0 ≤ B_tau := zero_le_one.trans hB_tau_ge1
  have htau_single : ∀ {M : ℕ} (r : ℕ), (M : ℝ) ≤ (K_M : ℝ) * X →
      ((M.divisors.card ^ r : ℕ) : ℝ) ≤ B_tau ^ r := by
    intro M r hM
    have h1 : (M.divisors.card : ℝ) ≤ B_tau :=
      ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ M).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM hδ.le) hC_div_pos.le)
    push_cast
    exact pow_le_pow_left₀ (by positivity) h1 r
  have hB_tau_top : B_tau ^ (2 * d + 1) = C_tau * X ^ ε := by
    calc B_tau ^ (2 * d + 1)
        = (C_div ^ (2 * d + 1)) * ((K_M : ℝ) * X) ^ ε := by
          dsimp [B_tau]
          rw [mul_pow, ← Real.rpow_natCast (((K_M : ℝ) * X) ^ δ) (2 * d + 1),
            ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [δ]; push_cast
          have hpos2d : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
          field_simp [hpos2d.ne']
      _ = C_tau * X ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C_tau]; ring
  have hexp_le : Jc.card + (1 + 2 * J.card) ≤ 2 * d + 1 := by
    have hdisj : Disjoint Jc J := Finset.sdiff_disjoint
    have hun : Jc ∪ J = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ J)
    have hsum_d : Jc.card + J.card = d := by
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, Fintype.card_fin] at hcu
      exact hcu.symm
    have hJ_le : J.card ≤ d := le_of_add_le_right hsum_d.le
    calc Jc.card + (1 + 2 * J.card)
        = (Jc.card + J.card) + J.card + 1 := by ring
      _ = d + J.card + 1 := by rw [hsum_d]
      _ ≤ d + d + 1 := Nat.add_le_add_right (Nat.add_le_add_left hJ_le d) 1
      _ = 2 * d + 1 := by ring
  have hNonzero_bound : (FullNonzero.card : ℝ) ≤ C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by
    let proj_vv : WQTup → (Fin d → ℕ) × (Fin d → ℕ) := fun wq ↦ (wq.2.1.2, wq.2.2.2)
    have hmaps_vv : ∀ wq ∈ FullNonzero, proj_vv wq ∈ BoxAll ×ˢ BoxAll := by
      intro wq hwq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwq).1).1
      have hq := (Finset.mem_product.mp h1).2
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_product.mp hq).1).2,
         (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps_vv, Nat.cast_sum]
    have hfib_vv : ∀ vv ∈ BoxAll ×ˢ BoxAll,
        (((FullNonzero.filter (fun wq ↦ proj_vv wq = vv)).card : ℕ) : ℝ) ≤ C_tau * X ^ ε := by
      intro vv hvv
      by_cases hdiff_ne_nat : prodAll vv.1 = prodAll vv.2
      · have hempty : FullNonzero.filter (fun wq ↦ proj_vv wq = vv) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro wq hwq
          have hwq_nz := (Finset.mem_filter.mp hwq).1
          have hwq_vv : proj_vv wq = vv := (Finset.mem_filter.mp hwq).2
          have hv1_eq : wq.2.1.2 = vv.1 := (Prod.mk.inj hwq_vv).1
          have hv2_eq : wq.2.2.2 = vv.2 := (Prod.mk.inj hwq_vv).2
          exact (Finset.mem_filter.mp hwq_nz).2 (by rw [hv1_eq, hv2_eq, hdiff_ne_nat])
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hC_div_pos.le _) (by positivity)) (by positivity)
      · rcases Finset.mem_product.mp hvv with ⟨hv1_mem, hv2_mem⟩
        have hv1_bds := hprodAll_bds vv.1 hv1_mem
        have hv2_bds := hprodAll_bds vv.2 hv2_mem
        let n : ℤ := (prodAll vv.2 : ℤ) - (prodAll vv.1 : ℤ)
        have hn_ne : n ≠ 0 := by
          intro hn0
          exact hdiff_ne_nat (Int.ofNat.inj (sub_eq_zero.mp hn0).symm)
        have hn_le : (n.natAbs : ℝ) ≤ (K_M : ℝ) * X := by
          have habs_eq : (n.natAbs : ℝ) = |(prodAll vv.2 : ℝ) - (prodAll vv.1 : ℝ)| := by
            have hcast_abs : ((n.natAbs : ℤ) : ℝ) = |(n : ℝ)| := by
              rw [Int.natCast_natAbs, Int.cast_abs]
            rw [← Int.cast_natCast, hcast_abs]; dsimp [n]; push_cast; rfl
          rw [habs_eq, abs_le]
          exact ⟨by linarith [hv1_bds.2, (Nat.cast_nonneg (prodAll vv.2) : (0 : ℝ) ≤ _)],
                 by linarith [hv2_bds.2, (Nat.cast_nonneg (prodAll vv.1) : (0 : ℝ) ≤ _)]⟩
        let WUU : Type := ({i : Fin d // i ∈ Jc} → ℕ) ×
          (({i : Fin d // i ∈ J} → ℕ) × ({i : Fin d // i ∈ J} → ℕ))
        let toWUU : WQTup → WUU := fun wq ↦ (wq.1, (wq.2.1.1, wq.2.2.1))
        let BoxJc_div := BoxJc.filter (fun w ↦ prodJc w ∣ n.natAbs)
        let PowSetFor (w : {i : Fin d // i ∈ Jc} → ℕ) : Finset (ℕ × ℕ) :=
          (Finset.Icc 1 N_root ×ˢ Finset.Icc 1 N_root).filter
            (fun xy : ℕ × ℕ ↦ (prodJc w : ℤ) * ((xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j) = n)
        let UUPairFor (xy : ℕ × ℕ) :
            Finset (({i : Fin d // i ∈ J} → ℕ) × ({i : Fin d // i ∈ J} → ℕ)) :=
          (BoxJ.filter (fun u ↦ rootJ u = xy.1)) ×ˢ (BoxJ.filter (fun u' ↦ rootJ u' = xy.2))
        let TargetWUU : Finset WUU :=
          BoxJc_div.biUnion fun w ↦
            (PowSetFor w).biUnion fun xy ↦
              (UUPairFor xy).image (fun uu ↦ (w, uu))
        have hinj_wuu : Set.InjOn toWUU
            (↑(FullNonzero.filter (fun wq ↦ proj_vv wq = vv)) : Set WQTup) := by
          intro z₁ hz₁ z₂ hz₂ h_eq
          have hvv₁ : proj_vv z₁ = vv := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
          have hvv₂ : proj_vv z₂ = vv := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
          have hvv_eq := hvv₁.trans hvv₂.symm
          have hw_eq := (Prod.mk.inj h_eq).1
          have huu_eq := (Prod.mk.inj h_eq).2
          exact Prod.ext hw_eq
            (Prod.ext
              (Prod.ext (Prod.mk.inj huu_eq).1 (Prod.mk.inj hvv_eq).1)
              (Prod.ext (Prod.mk.inj huu_eq).2 (Prod.mk.inj hvv_eq).2))
        have himg_wuu :
            (FullNonzero.filter (fun wq ↦ proj_vv wq = vv)).image toWUU ⊆ TargetWUU := by
          intro wuu hwuu
          rcases Finset.mem_image.mp hwuu with ⟨wq, hwq, rfl⟩
          have hwq_nz := (Finset.mem_filter.mp hwq).1
          have hwq_vv : proj_vv wq = vv := (Finset.mem_filter.mp hwq).2
          have hwq_f := (Finset.mem_filter.mp hwq_nz).1
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hwq_f).1 with ⟨hw_mem, hq_mem⟩
          have hu1_mem := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).1).1
          have hu2_mem := (Finset.mem_product.mp (Finset.mem_product.mp hq_mem).2).1
          have hr1 := hrootJ_bds wq.2.1.1 hu1_mem
          have hr2 := hrootJ_bds wq.2.2.1 hu2_mem
          have heq_nat := (Finset.mem_filter.mp hwq_f).2
          rw [(Prod.mk.inj hwq_vv).1, (Prod.mk.inj hwq_vv).2] at heq_nat
          have heq_z : (prodJc wq.1 : ℤ) * ((prodJ wq.2.1.1 : ℤ) - (prodJ wq.2.2.1 : ℤ)) = n := by
            dsimp [n]
            have hcast : ((prodJc wq.1 * prodJ wq.2.1.1 + prodAll vv.1 : ℕ) : ℤ) =
                ((prodJc wq.1 * prodJ wq.2.2.1 + prodAll vv.2 : ℕ) : ℤ) :=
              congr_arg Nat.cast heq_nat
            push_cast at hcast; linarith
          have hdvd_nat : prodJc wq.1 ∣ n.natAbs := Int.ofNat_dvd_left.mp ⟨_, heq_z.symm⟩
          have hw_div : wq.1 ∈ BoxJc_div := Finset.mem_filter.mpr ⟨hw_mem, hdvd_nat⟩
          have hpow_z : (prodJc wq.1 : ℤ) *
              (((rootJ wq.2.1.1 : ℤ) ^ j) - ((rootJ wq.2.2.1 : ℤ) ^ j)) = n := by
            have hp1 : ((rootJ wq.2.1.1 : ℤ) ^ j) = (prodJ wq.2.1.1 : ℤ) := by
              exact_mod_cast hrootJ_pow wq.2.1.1
            have hp2 : ((rootJ wq.2.2.1 : ℤ) ^ j) = (prodJ wq.2.2.1 : ℤ) := by
              exact_mod_cast hrootJ_pow wq.2.2.1
            rw [hp1, hp2]; exact heq_z
          have hxy_mem : (rootJ wq.2.1.1, rootJ wq.2.2.1) ∈ PowSetFor wq.1 :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hr1.1, hr1.2.1⟩, Finset.mem_Icc.mpr ⟨hr2.1, hr2.2.1⟩⟩,
               hpow_z⟩
          have huu_mem : (wq.2.1.1, wq.2.2.1) ∈ UUPairFor (rootJ wq.2.1.1, rootJ wq.2.2.1) :=
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hu1_mem, rfl⟩, Finset.mem_filter.mpr ⟨hu2_mem, rfl⟩⟩
          exact Finset.mem_biUnion.mpr ⟨wq.1, hw_div,
            Finset.mem_biUnion.mpr ⟨(rootJ wq.2.1.1, rootJ wq.2.2.1), hxy_mem,
              Finset.mem_image_of_mem _ huu_mem⟩⟩
        have hfib_le_target :
            (FullNonzero.filter (fun wq ↦ proj_vv wq = vv)).card ≤ TargetWUU.card := by
          rw [← Finset.card_image_of_injOn hinj_wuu]
          exact Finset.card_le_card himg_wuu
        have hBoxJc_div_card : BoxJc_div.card ≤ n.natAbs.divisors.card ^ Jc.card := by
          have hsub_w : BoxJc_div ⊆
              Fintype.piFinset (fun _ : {i : Fin d // i ∈ Jc} ↦ n.natAbs.divisors) := by
            intro w hw
            have hdvd_n : prodJc w ∣ n.natAbs := (Finset.mem_filter.mp hw).2
            rw [Fintype.mem_piFinset]
            intro i; rw [Nat.mem_divisors]
            refine ⟨?_, Int.natAbs_ne_zero.mpr hn_ne⟩
            have hd1 : w i ∣ (w i) ^ (i.1.1 + 1) := dvd_pow_self (w i) (Nat.succ_ne_zero _)
            have hd2 : (w i) ^ (i.1.1 + 1) ∣ prodJc w :=
              Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
            exact hd1.trans (hd2.trans hdvd_n)
          calc BoxJc_div.card
              ≤ (Fintype.piFinset (fun _ : {i : Fin d // i ∈ Jc} ↦ n.natAbs.divisors)).card :=
                Finset.card_le_card hsub_w
            _ = n.natAbs.divisors.card ^ Jc.card := by
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have hTarget_w : ∀ w ∈ BoxJc_div,
            ((((PowSetFor w).biUnion fun xy ↦
              (UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) ≤
              B_tau ^ (1 + 2 * J.card) := by
          intro w hw
          have hw_mem := (Finset.mem_filter.mp hw).1
          have hdvd_n : prodJc w ∣ n.natAbs := (Finset.mem_filter.mp hw).2
          have hdw_pos : 1 ≤ prodJc w := Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _
            ((hV1 i.1).trans (mem_dyadicBox_iff.mp (Fintype.mem_piFinset.mp hw_mem i)).1)
          have hdvd_z : (prodJc w : ℤ) ∣ n := Int.ofNat_dvd_left.mpr hdvd_n
          rcases hdvd_z with ⟨m_w, hm_w_eq⟩
          have hm_w_ne : m_w ≠ 0 := fun h0 ↦ hn_ne (by rw [hm_w_eq, h0, mul_zero])
          have hm_w_le : (m_w.natAbs : ℝ) ≤ (K_M : ℝ) * X := by
            have hle_nat : m_w.natAbs ≤ n.natAbs := by
              have := congr_arg Int.natAbs hm_w_eq
              rw [Int.natAbs_mul, Int.natAbs_natCast] at this
              exact (Nat.le_mul_of_pos_left _ hdw_pos).trans_eq this.symm
            exact (Nat.cast_le.mpr hle_nat).trans hn_le
          have hPow_sub : PowSetFor w ⊆ (Finset.Icc 1 N_root ×ˢ Finset.Icc 1 N_root).filter
              (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ j - (xy.2 : ℤ) ^ j = m_w) := by
            intro xy hxy
            rcases Finset.mem_filter.mp hxy with ⟨hmem, heq⟩
            rw [hm_w_eq] at heq
            exact Finset.mem_filter.mpr
              ⟨hmem, mul_left_cancel₀
                (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdw_pos)) heq⟩
          have hPow_card : ((PowSetFor w).card : ℝ) ≤ B_tau ^ (1 : ℕ) := by
            have hc : (PowSetFor w).card ≤ m_w.natAbs.divisors.card :=
              (Finset.card_le_card hPow_sub).trans (card_pow_sub_pow_eq_int_le hj2 hm_w_ne)
            have ht : ((m_w.natAbs.divisors.card ^ (1 : ℕ) : ℕ) : ℝ) ≤ B_tau ^ (1 : ℕ) :=
              htau_single 1 hm_w_le
            rw [pow_one] at ht
            exact (Nat.cast_le.mpr hc).trans ht
          have hUU_card : ∀ xy ∈ PowSetFor w,
              ((((UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) ≤
                B_tau ^ (2 * J.card) := by
            intro xy _
            by_cases hne_uu : (UUPairFor xy).Nonempty
            · obtain ⟨uu₀, huu₀⟩ := hne_uu
              rcases Finset.mem_product.mp huu₀ with ⟨hu1, hu2⟩
              have hb1 := hrootJ_bds uu₀.1 (Finset.mem_filter.mp hu1).1
              have hb2 := hrootJ_bds uu₀.2 (Finset.mem_filter.mp hu2).1
              have hr1_eq : rootJ uu₀.1 = xy.1 := (Finset.mem_filter.mp hu1).2
              have hr2_eq : rootJ uu₀.2 = xy.2 := (Finset.mem_filter.mp hu2).2
              have hcard_le : ((UUPairFor xy).image (fun uu ↦ (w, uu))).card ≤
                  xy.1.divisors.card ^ J.card * xy.2.divisors.card ^ J.card :=
                (Finset.card_image_le).trans
                  ((Finset.card_product _ _).le.trans
                    (Nat.mul_le_mul
                      (hcard_rootJ_fiber (hr1_eq ▸ hb1.1))
                      (hcard_rootJ_fiber (hr2_eq ▸ hb2.1))))
              have ht1 := htau_single J.card (hr1_eq ▸ hb1.2.2)
              have ht2 := htau_single J.card (hr2_eq ▸ hb2.2.2)
              calc ((((UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ)
                  ≤ ((xy.1.divisors.card ^ J.card : ℕ) : ℝ) *
                      ((xy.2.divisors.card ^ J.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
                _ ≤ B_tau ^ J.card * B_tau ^ J.card :=
                    mul_le_mul ht1 ht2 (Nat.cast_nonneg _) (pow_nonneg hB_tau_nn _)
                _ = B_tau ^ (2 * J.card) := by rw [← pow_add, two_mul]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne_uu, Finset.image_empty,
                Finset.card_empty, Nat.cast_zero]
              exact pow_nonneg hB_tau_nn _
          have hbi_xy : (((PowSetFor w).biUnion fun xy ↦
              (UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℝ) ≤
              ∑ xy ∈ PowSetFor w,
                ((((UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          calc (((PowSetFor w).biUnion fun xy ↦
                (UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℝ)
              ≤ ∑ xy ∈ PowSetFor w,
                  ((((UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) := hbi_xy
            _ ≤ ∑ _xy ∈ PowSetFor w, B_tau ^ (2 * J.card) :=
                Finset.sum_le_sum hUU_card
            _ = ((PowSetFor w).card : ℝ) * B_tau ^ (2 * J.card) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ B_tau ^ (1 : ℕ) * B_tau ^ (2 * J.card) :=
                mul_le_mul_of_nonneg_right hPow_card (pow_nonneg hB_tau_nn _)
            _ = B_tau ^ (1 + 2 * J.card) := (pow_add _ _ _).symm
        have hbi_w : (TargetWUU.card : ℝ) ≤ ∑ w ∈ BoxJc_div,
            ((((PowSetFor w).biUnion fun xy ↦
              (UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hBoxJc_r : (BoxJc_div.card : ℝ) ≤ B_tau ^ Jc.card :=
          (Nat.cast_le.mpr hBoxJc_div_card).trans (htau_single Jc.card hn_le)
        calc (((FullNonzero.filter (fun wq ↦ proj_vv wq = vv)).card : ℕ) : ℝ)
            ≤ (TargetWUU.card : ℝ) := Nat.cast_le.mpr hfib_le_target
          _ ≤ ∑ w ∈ BoxJc_div,
                ((((PowSetFor w).biUnion fun xy ↦
                  (UUPairFor xy).image (fun uu ↦ (w, uu))).card : ℕ) : ℝ) := hbi_w
          _ ≤ ∑ _w ∈ BoxJc_div, B_tau ^ (1 + 2 * J.card) :=
              Finset.sum_le_sum hTarget_w
          _ = (BoxJc_div.card : ℝ) * B_tau ^ (1 + 2 * J.card) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ B_tau ^ Jc.card * B_tau ^ (1 + 2 * J.card) :=
              mul_le_mul_of_nonneg_right hBoxJc_r (pow_nonneg hB_tau_nn _)
          _ = B_tau ^ (Jc.card + (1 + 2 * J.card)) := (pow_add _ _ _).symm
          _ ≤ B_tau ^ (2 * d + 1) := pow_le_pow_right₀ hB_tau_ge1 hexp_le
          _ = C_tau * X ^ ε := hB_tau_top
    calc ∑ vv ∈ BoxAll ×ˢ BoxAll,
          (((FullNonzero.filter (fun wq ↦ proj_vv wq = vv)).card : ℕ) : ℝ)
        ≤ ∑ _vv ∈ BoxAll ×ˢ BoxAll, (C_tau * X ^ ε) := Finset.sum_le_sum hfib_vv
      _ = C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
          ring
  have h1 : (FullSet.card : ℝ) ≤ (FullZero.card : ℝ) + (FullNonzero.card : ℝ) := by
    exact_mod_cast hfull_le
  calc (FullSet.card : ℝ)
      ≤ (FullZero.card : ℝ) + (FullNonzero.card : ℝ) := h1
    _ ≤ C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) +
          C_tau * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) :=
        add_le_add hZero_bound hNonzero_bound
    _ = C₄ * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) := by dsimp [C₄, C_tau]; ring

/-- **Equation `(3.2)`**: For any $d \in \mathbb{N}$, $2 \le j \le d$, and
$\varepsilon > 0$, there exists $C_4 > 0$ depending only on $d$ and $\varepsilon$ such that for all
$X \ge 1$, $v_0 \ge 1$, and dyadic parameters $\mathbf{V} : \mathrm{Fin}\;d \to \mathbb{N}$ with
$(∀ i, 1 \le V_i)$ and $\prod_{i=1}^d V_i^i \le X$, letting
$J = \{i : \mathrm{Fin}\;d \mid j \mid (i.1 + 1)\}$,
$$\int_0^1 |S(\alpha)|^4\,d\alpha \le C_4 X^\varepsilon
  \frac{(\prod_{i=1}^d V_i)^3}{\prod_{i \in J} V_i}.$$ -/
theorem monomialExpSum_fourth_moment_le (d : ℕ) {j : ℕ} (hj2 : 2 ≤ j) (hjd : j ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    let J : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ j ∣ (i.1 + 1))
    ∃ C₄ > (0 : ℝ), ∀ (X : ℝ) (v₀ : ℕ) (V : Fin d → ℕ),
      1 ≤ X → 1 ≤ v₀ → (∀ i, 1 ≤ V i) → (∏ i : Fin d, (V i : ℝ) ^ (i.1 + 1)) ≤ X →
      (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ)) ≤
        C₄ * X ^ ε * ((∏ i : Fin d, (V i : ℝ)) ^ (3 : ℕ) / ∏ i ∈ J, (V i : ℝ)) := by
  classical
  intro J
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let δ : ℝ := ε / (2 * (d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let C_div : ℝ := max 1 (Nat.divisorRpowBoundConst δ)
  have hC_div_pos : 0 < C_div := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_M : ℕ := 2 ^ (d * (d + 1))
  have hK_M_pos : 1 ≤ K_M := Nat.one_le_two_pow
  let C₄ : ℝ := 2 * ((C_div ^ (2 * d + 1)) * ((K_M : ℝ) ^ ε))
  have hC₄_pos : 0 < C₄ := by positivity
  refine ⟨C₄, hC₄_pos, fun X v₀ V hX hv₀_pos hV1 hVpow ↦ ?_⟩
  let Jc : Finset (Fin d) := Finset.univ \ J
  let BoxAll := Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)
  let BoxJ := Fintype.piFinset fun i : {i : Fin d // i ∈ J} ↦ dyadicBox (V i.1)
  let BoxJc := Fintype.piFinset fun i : {i : Fin d // i ∈ Jc} ↦ dyadicBox (V i.1)
  have hsplit_prod : ∀ {M : Type} [CommMonoid M] (g : Fin d → M),
      (∏ i : Fin d, g i) = (∏ i ∈ Jc, g i) * (∏ i ∈ J, g i) := by
    intro M _ g
    rw [← Finset.prod_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ J)]
  let glueVec : ({i : Fin d // i ∈ Jc} → ℕ) → ({i : Fin d // i ∈ J} → ℕ) → (Fin d → ℕ) :=
    fun w u i ↦ if hi : i ∈ J then u ⟨i, hi⟩
      else w ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hglue_mem : ∀ w ∈ BoxJc, ∀ u ∈ BoxJ, glueVec w u ∈ BoxAll := by
    intro w hw u hu
    rw [Fintype.mem_piFinset]
    intro i; dsimp [glueVec]
    split_ifs with hi
    · exact Fintype.mem_piFinset.mp hu ⟨i, hi⟩
    · exact Fintype.mem_piFinset.mp hw ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hglue_prod : ∀ w u,
      (∏ i : Fin d, (glueVec w u i) ^ (i.1 + 1)) =
        (∏ i : {i : Fin d // i ∈ Jc}, (w i) ^ (i.1.1 + 1)) *
          (∏ i : {i : Fin d // i ∈ J}, (u i) ^ (i.1.1 + 1)) := by
    intro w u
    rw [hsplit_prod (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
    congr 1
    · rw [← Finset.prod_coe_sort Jc (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_not : i.1 ∉ J := (Finset.mem_sdiff.mp i.2).2
      dsimp [glueVec]; simp only [hi_not, ↓reduceDIte]
    · rw [← Finset.prod_coe_sort J (fun i ↦ (glueVec w u i) ^ (i.1 + 1))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [glueVec]; simp only [i.2, ↓reduceDIte]
  have hS_double : ∀ α : ℝ, monomialExpSum d v₀ V α =
      ∑ w ∈ BoxJc, ∑ u ∈ BoxJ,
        CircleMethod.stdExp (((v₀ * (∏ i : {i : Fin d // i ∈ Jc}, (w i) ^ (i.1.1 + 1)) *
          (∏ i : {i : Fin d // i ∈ J}, (u i) ^ (i.1.1 + 1)) : ℕ) : ℝ) * α) := by
    intro α
    rw [monomialExpSum_def, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun wu _ ↦ glueVec wu.1 wu.2)
      (fun wu hwu ↦ hglue_mem wu.1 (Finset.mem_product.mp hwu).1 wu.2 (Finset.mem_product.mp hwu).2)
      (fun wu₁ _ wu₂ _ heq ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      (fun v hv ↦ ⟨(fun i ↦ v i.1, fun i ↦ v i.1), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hv i.1,
         Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hv i.1⟩,
        funext fun i ↦ by dsimp [glueVec]; split_ifs <;> rfl⟩)
      (fun wu _ ↦ by rw [hglue_prod, mul_assoc])
    · have h := congr_fun heq i.1
      have hi_not : i.1 ∉ J := (Finset.mem_sdiff.mp i.2).2
      dsimp [glueVec] at h; simp only [hi_not, ↓reduceDIte] at h; exact h
    · have h := congr_fun heq i.1
      dsimp [glueVec] at h; simp only [i.2, ↓reduceDIte] at h; exact h
  let prodJc : ({i : Fin d // i ∈ Jc} → ℕ) → ℕ :=
    fun w ↦ ∏ i : {i : Fin d // i ∈ Jc}, (w i) ^ (i.1.1 + 1)
  let prodJ : ({i : Fin d // i ∈ J} → ℕ) → ℕ :=
    fun u ↦ ∏ i : {i : Fin d // i ∈ J}, (u i) ^ (i.1.1 + 1)
  let prodAll : (Fin d → ℕ) → ℕ := fun v ↦ ∏ i : Fin d, (v i) ^ (i.1 + 1)
  have hpointwise_4 : ∀ α : ℝ,
      ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ) ≤
        (BoxJc.card : ℝ) * ∑ w ∈ BoxJc,
          ‖∑ uv ∈ BoxJ ×ˢ BoxAll,
            CircleMethod.stdExp
              (((v₀ * (prodJc w * prodJ uv.1 + prodAll uv.2) : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) := by
    intro α
    have h4_eq : ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ) =
        ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) * ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) := by ring
    have hcs : ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) ≤
        (BoxJc.card : ℝ) * ∑ w ∈ BoxJc,
          ‖∑ u ∈ BoxJ,
            CircleMethod.stdExp (((v₀ * prodJc w * prodJ u : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) := by
      rw [hS_double α]
      exact norm_sum_sq_le_card_mul_sum_norm_sq BoxJc _
    have hprod_sum : ∀ w ∈ BoxJc,
        ‖∑ u ∈ BoxJ, CircleMethod.stdExp (((v₀ * prodJc w * prodJ u : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) *
          ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) =
        ‖∑ uv ∈ BoxJ ×ˢ BoxAll,
          CircleMethod.stdExp
            (((v₀ * (prodJc w * prodJ uv.1 + prodAll uv.2) : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) := by
      intro w _
      rw [← mul_pow, ← norm_mul, monomialExpSum_def]
      congr 2
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [← CircleMethod.stdExp_add]
      congr 1; dsimp [prodAll]; push_cast; ring
    calc ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ)
        = ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) * ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) := h4_eq
      _ ≤ ((BoxJc.card : ℝ) * ∑ w ∈ BoxJc,
            ‖∑ u ∈ BoxJ,
              CircleMethod.stdExp (((v₀ * prodJc w * prodJ u : ℕ) : ℝ) * α)‖ ^ (2 : ℕ)) *
            ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hcs (pow_nonneg (norm_nonneg _) _)
      _ = (BoxJc.card : ℝ) * ∑ w ∈ BoxJc,
            (‖∑ u ∈ BoxJ,
              CircleMethod.stdExp (((v₀ * prodJc w * prodJ u : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) *
              ‖monomialExpSum d v₀ V α‖ ^ (2 : ℕ)) := by
          rw [mul_assoc, Finset.sum_mul]
      _ = (BoxJc.card : ℝ) * ∑ w ∈ BoxJc,
            ‖∑ uv ∈ BoxJ ×ˢ BoxAll,
              CircleMethod.stdExp
                (((v₀ * (prodJc w * prodJ uv.1 + prodAll uv.2) : ℕ) : ℝ) * α)‖ ^ (2 : ℕ) := by
          congr 1; exact Finset.sum_congr rfl hprod_sum
  have hint_lhs : IntervalIntegrable (fun α ↦ ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ))
      MeasureTheory.volume 0 1 :=
    ((continuous_monomialExpSum d v₀ V).norm.pow 4).intervalIntegrable 0 1
  let rhsTerm : ({i : Fin d // i ∈ Jc} → ℕ) → ℝ → ℝ := fun w α ↦
    ‖∑ uv ∈ BoxJ ×ˢ BoxAll,
      CircleMethod.stdExp
        (((v₀ * (prodJc w * prodJ uv.1 + prodAll uv.2) : ℕ) : ℝ) * α)‖ ^ (2 : ℕ)
  have hint_rhs_term : ∀ w ∈ BoxJc, IntervalIntegrable (rhsTerm w) MeasureTheory.volume 0 1 := by
    intro w _; dsimp [rhsTerm]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun α ↦ (BoxJc.card : ℝ) * ∑ w ∈ BoxJc, rhsTerm w α)
      MeasureTheory.volume 0 1 :=
    (by dsimp [rhsTerm]; fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_lhs hint_rhs (fun α _ ↦ hpointwise_4 α)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hint_rhs_term] at hint_le
  let QuadSet := (BoxJ ×ˢ BoxAll) ×ˢ (BoxJ ×ˢ BoxAll)
  have hrhs_eval : ∀ w ∈ BoxJc,
      (∫ α in (0 : ℝ)..1, rhsTerm w α) =
        ((QuadSet.filter (fun q ↦
          prodJc w * prodJ q.1.1 + prodAll q.1.2 =
          prodJc w * prodJ q.2.1 + prodAll q.2.2)).card : ℝ) := by
    intro w _
    let f_w : (({i : Fin d // i ∈ J} → ℕ) × (Fin d → ℕ)) → ℤ :=
      fun uv ↦ (v₀ * (prodJc w * prodJ uv.1 + prodAll uv.2) : ℕ)
    have hrew : rhsTerm w = fun α ↦
        ‖∑ uv ∈ BoxJ ×ˢ BoxAll, CircleMethod.stdExp ((f_w uv : ℝ) * α)‖ ^ (2 : ℕ) := rfl
    rw [hrew, integral_norm_sq_sum_stdExp]
    congr 2
    ext q
    simp only [Finset.mem_filter, f_w]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      exact (Nat.mul_right_inj (by omega : v₀ ≠ 0)).mp (Int.ofNat.inj h)
    · intro h
      exact congr_arg (fun n : ℕ ↦ ((v₀ * n : ℕ) : ℤ)) h
  rw [Finset.sum_congr rfl hrhs_eval] at hint_le
  let FullSet := (BoxJc ×ˢ QuadSet).filter (fun wq ↦
    prodJc wq.1 * prodJ wq.2.1.1 + prodAll wq.2.1.2 =
    prodJc wq.1 * prodJ wq.2.2.1 + prodAll wq.2.2.2)
  have hsum_eq_full : (∑ w ∈ BoxJc,
      ((QuadSet.filter (fun q ↦
        prodJc w * prodJ q.1.1 + prodAll q.1.2 =
        prodJc w * prodJ q.2.1 + prodAll q.2.2)).card : ℝ)) = (FullSet.card : ℝ) := by
    have hmaps_w : ∀ wq ∈ FullSet, wq.1 ∈ BoxJc :=
      fun wq hwq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hwq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps_w, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    congr 1
    refine Finset.card_bij (fun q _ ↦ (w, q))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hw, (Finset.mem_filter.mp hq).1⟩,
         (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun q₁ _ q₂ _ h ↦ (Prod.mk.inj h).2)
      (fun wq hwq ↦ ⟨wq.2, ?_, Prod.ext (Finset.mem_filter.mp hwq).2.symm rfl⟩)
    have h1 := (Finset.mem_filter.mp hwq).1
    have h2 : wq.1 = w := (Finset.mem_filter.mp hwq).2
    rcases Finset.mem_filter.mp h1 with ⟨hprod, heq⟩
    rw [h2] at heq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, heq⟩
  rw [hsum_eq_full] at hint_le
  have hFull_r : (FullSet.card : ℝ) ≤ C₄ * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ) :=
    bound_fourth_moment_full_card d hj2 hjd hε X V hX hV1 hVpow
  have hcard_All : (BoxAll.card : ℝ) = ∏ i : Fin d, (V i : ℝ) := by
    dsimp [BoxAll]; simp [Nat.cast_prod]
  have hcard_Jc : (BoxJc.card : ℝ) = ∏ i ∈ Jc, (V i : ℝ) := by
    have hc : BoxJc.card = ∏ i ∈ Jc, V i := by
      dsimp [BoxJc]; rw [Fintype.card_piFinset]; simp only [card_dyadicBox]
      exact Finset.prod_coe_sort Jc V
    rw [hc]; push_cast; rfl
  have hcard_J : (BoxJ.card : ℝ) = ∏ i ∈ J, (V i : ℝ) := by
    have hc : BoxJ.card = ∏ i ∈ J, V i := by
      dsimp [BoxJ]; rw [Fintype.card_piFinset]; simp only [card_dyadicBox]
      exact Finset.prod_coe_sort J V
    rw [hc]; push_cast; rfl
  have hJc_mul_J : (BoxJc.card : ℝ) * (BoxJ.card : ℝ) = (BoxAll.card : ℝ) := by
    rw [hcard_Jc, hcard_J, hcard_All, ← hsplit_prod (fun i ↦ (V i : ℝ))]
  have hBoxJ_pos : 0 < (BoxJ.card : ℝ) := by
    rw [hcard_J]
    exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV1 i)
  have hJc_div : (BoxJc.card : ℝ) = (BoxAll.card : ℝ) / (BoxJ.card : ℝ) :=
    eq_div_of_mul_eq hBoxJ_pos.ne' hJc_mul_J
  have hstep1 : (∫ α in (0 : ℝ)..1, ‖monomialExpSum d v₀ V α‖ ^ (4 : ℕ)) ≤
      (BoxJc.card : ℝ) * (C₄ * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ)) :=
    hint_le.trans (mul_le_mul_of_nonneg_left hFull_r (Nat.cast_nonneg _))
  have hstep2 : (BoxJc.card : ℝ) * (C₄ * X ^ ε * (BoxAll.card : ℝ) ^ (2 : ℕ)) =
      C₄ * X ^ ε * ((∏ i : Fin d, (V i : ℝ)) ^ (3 : ℕ) / ∏ i ∈ J, (V i : ℝ)) := by
    set cAll := (BoxAll.card : ℝ)
    set cJ := (BoxJ.card : ℝ)
    set cJc := (BoxJc.card : ℝ)
    have hdiv_eq : cJc * (C₄ * X ^ ε * cAll ^ (2 : ℕ)) = C₄ * X ^ ε * (cAll ^ (3 : ℕ) / cJ) := by
      rw [show cJc = cAll / cJ from hJc_div]; ring
    rw [hdiv_eq, show cAll = ∏ i : Fin d, (V i : ℝ) from hcard_All,
      show cJ = ∏ i ∈ J, (V i : ℝ) from hcard_J]
  exact hstep1.trans_eq hstep2

end Papers.arxiv_2410_12234
