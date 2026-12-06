module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etan Basser, Nicholas Ovenhouse, and Anuj
   Sakarda, "Some Aspects of Higher Continued Fractions", arXiv:2401.12859,
   https://arxiv.org/abs/2401.12859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2401_12859.Inversion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotics as $m \to \infty$ and Generating Polynomials

Formalizes Section 5 of Basser, Ovenhouse, and Sakarda
(`paper.tex`, lines 529–574):

1. **Asymptotic limit as $m \to \infty$ (Theorem 5)**: for fixed $x > 0$ and $i \ge 0$,
   $\lim_{m \to \infty} r_{i,m}(x) = \multiset{\lceil x \rceil}{i}$.
2. **Generating polynomials (Definition 3)**: $F_m(x, t) = \sum_{i=0}^m r_{i,m}(x) t^i$
   in $\mathbb{R}[t]$.
3. **Pointwise convergence to $(1 - t)^{-N}$ (Proposition 3)**: for fixed $x \ge 1$ with
   $N = \lceil x \rceil$ ($N - 1 < x \le N$) and $t \in (-1, 1)$,
   $\lim_{m \to \infty} F_m(x, t) = \frac{1}{(1 - t)^N}$.

## Main declarations

- `Papers.arxiv_2401_12859.tendsto_higherCF_atTop`: convergence
  `Tendsto (fun m ↦ higherCF i m x) atTop (𝓝 (Nat.multichoose ⌈x⌉₊ i : ℝ))` for `x > 0`
  (Theorem 5).
- `Papers.arxiv_2401_12859.higherCFPoly`: generating polynomial $F_m(x, t) \in \mathbb{R}[t]$.
- `Papers.arxiv_2401_12859.tendsto_higherCFPoly_eval`,
  `Papers.arxiv_2401_12859.tendsto_higherCFPoly_eval_of_Ioc`: pointwise convergence
  `F_m(x, t) → (1 - t)⁻ᴺ` on `(-1, 1)` (Proposition 3).

## Source correspondence

From `paper.tex`, Section 5 (lines 529–574):
- Theorem 5 (lines 533–549), Definition 3 (lines 553–556), and Proposition 3
  (lines 566–573).
-/

public section

open Filter Polynomial Set Topology

namespace Papers.arxiv_2401_12859

/-! ### Asymptotics of $r_{i,m}(x)$ as $m \to \infty$ (Theorem 5) -/

section AsymptoticsM

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_multichoose_pred_div_self {b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun m : ℕ ↦ (Nat.multichoose b (m - 1) : ℝ) / (Nat.multichoose b m : ℝ))
      atTop (𝓝 1) := by
  have heq : ∀ᶠ m : ℕ in atTop,
      (Nat.multichoose b (m - 1) : ℝ) / (Nat.multichoose b m : ℝ) =
        (m : ℝ) / ((b : ℝ) - 1 + (m : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel]
    have hid : ((k + 1 : ℕ) : ℝ) * (Nat.multichoose b (k + 1) : ℝ) =
        ((b + k : ℕ) : ℝ) * (Nat.multichoose b k : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ b k
    have hmc_ne : (Nat.multichoose b (k + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb (k + 1))).ne'
    have hden_ne : (b : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      positivity
    rw [div_eq_div_iff hmc_ne hden_ne]
    calc (Nat.multichoose b k : ℝ) * ((b : ℝ) - 1 + ((k + 1 : ℕ) : ℝ))
        = ((b + k : ℕ) : ℝ) * (Nat.multichoose b k : ℝ) := by push_cast; ring
      _ = ((k + 1 : ℕ) : ℝ) * (Nat.multichoose b (k + 1) : ℝ) := hid.symm
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 : Tendsto (fun m : ℕ ↦ 1 - ((b : ℝ) - 1) / ((m : ℝ) + ((b : ℝ) - 1)))
      atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rw [sub_zero] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hden_ne : (m : ℝ) + ((b : ℝ) - 1) ≠ 0 := by linarith
  have hden_ne2 : (b : ℝ) - 1 + (m : ℝ) ≠ 0 := by linarith
  field_simp [hden_ne, hden_ne2]
  ring

private lemma tendsto_multichoose_sub_div_self {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ (Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ))
      atTop (𝓝 1) := by
  induction j with
  | zero =>
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hne : (Nat.multichoose b m : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb m)).ne'
    simp [div_self hne]
  | succ j ih =>
    have hstep : Tendsto (fun m : ℕ ↦
        (Nat.multichoose b (m - (j + 1)) : ℝ) / (Nat.multichoose b (m - j) : ℝ))
        atTop (𝓝 1) := by
      have hcomp := (tendsto_multichoose_pred_div_self hb).comp (tendsto_sub_atTop_nat j)
      refine hcomp.congr fun m ↦ ?_
      simp [Nat.sub_sub]
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr fun m ↦ ?_
    have hne : (Nat.multichoose b (m - j) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos hb (m - j))).ne'
    field_simp [hne]

private lemma tendsto_higherCF_nat_add_inv (i c₁ b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun m : ℕ ↦ higherCF i m ((c₁ : ℝ) + (b : ℝ)⁻¹)) atTop
      (𝓝 (Nat.multichoose (c₁ + 1) i : ℝ)) := by
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (i + 1),
      (Nat.multichoose c₁ (i - j) : ℝ) *
        ((Nat.multichoose b (m - j) : ℝ) / (Nat.multichoose b m : ℝ))) atTop
      (𝓝 (∑ j ∈ Finset.range (i + 1), (Nat.multichoose c₁ (i - j) : ℝ) * 1)) :=
    tendsto_finset_sum_atTop _ fun j _ ↦
      tendsto_const_nhds.mul (tendsto_multichoose_sub_div_self hb j)
  have heval : (∑ j ∈ Finset.range (i + 1), (Nat.multichoose c₁ (i - j) : ℝ) * 1) =
      (Nat.multichoose (c₁ + 1) i : ℝ) := by
    simp only [mul_one]
    have hbi : ∑ j ∈ Finset.range (i + 1), (Nat.multichoose c₁ (i - j) : ℝ) =
        ∑ r ∈ Finset.range (i + 1), (Nat.multichoose c₁ r : ℝ) := by
      refine Finset.sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbi]
    have hsum := sum_range_int_multichoose (c₁ : ℤ) i
    have hcast : (∑ r ∈ Finset.range (i + 1), (Nat.multichoose c₁ r : ℝ)) =
        ((∑ r ∈ Finset.range (i + 1), Int.multichoose (c₁ : ℤ) r : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [int_multichoose_natCast, Int.cast_natCast]
    rw [hcast, hsum, show (c₁ : ℤ) + 1 = ((c₁ + 1 : ℕ) : ℤ) by omega, int_multichoose_natCast,
      Int.cast_natCast]
  rw [heval] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
  exact (higherCF_two_term_formula i m c₁ b hb hm).symm

/-- **Section 5, Theorem 5**: for fixed `x > 0` and `i : ℕ`,
`r_{i,m}(x) → multichoose ⌈x⌉₊ i` as `m → ∞`. -/
theorem tendsto_higherCF_atTop (i : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ ↦ higherCF i m x) atTop (𝓝 (Nat.multichoose ⌈x⌉₊ i : ℝ)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · by_cases hfr : Int.fract x = 0
    · have hx_int : x = (⌊x⌋ : ℝ) := by
        have h := Int.floor_add_fract x
        rw [hfr, add_zero] at h
        exact h.symm
      have hfl_pos : 1 ≤ ⌊x⌋ := by
        have h0 : (0 : ℝ) < (⌊x⌋ : ℝ) := hx_int ▸ hx
        have h1 : (0 : ℤ) < ⌊x⌋ := Int.cast_pos.mp h0
        omega
      obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
      have hx_nat : x = (n : ℝ) := by rw [hx_int, hn_eq, Int.cast_natCast]
      have hceil : ⌈x⌉₊ = n := by rw [hx_nat, Nat.ceil_natCast]
      rw [hceil, hx_nat]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
      have h := higherCF_int i m (n : ℤ) hm
      rw [int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast] at h
      exact h.symm
    · have hfl_nn : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx.le
      obtain ⟨c₁, hc₁_eq⟩ := Int.eq_ofNat_of_zero_le hfl_nn
      have hfr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr)
      have hceil : ⌈x⌉₊ = c₁ + 1 := by
        rw [Nat.ceil_eq_iff (by omega : c₁ + 1 ≠ 0)]
        have hfl_add := Int.floor_add_fract x
        rw [hc₁_eq, Int.cast_natCast] at hfl_add
        push_cast
        exact ⟨by linarith, by linarith [Int.fract_lt_one x]⟩
      rw [hceil]
      set x' : ℝ := (Int.fract x)⁻¹
      have hx'_gt1 : 1 < x' := (one_lt_inv₀ hfr_pos).mpr (Int.fract_lt_one x)
      obtain ⟨a, ha_eq⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (by positivity : 0 ≤ x'))
      have ha1 : 1 ≤ a := by
        have h1 : 1 ≤ ⌊x'⌋ := Int.le_floor.mpr (by exact_mod_cast hx'_gt1.le)
        omega
      have ha_le : (a : ℝ) ≤ x' := by
        have := Int.floor_le x'
        rw [ha_eq, Int.cast_natCast] at this
        exact this
      have hx'_lt : x' < ((a + 1 : ℕ) : ℝ) := by
        have := Int.lt_floor_add_one x'
        rw [ha_eq, Int.cast_natCast] at this
        push_cast; exact this
      let x_lo : ℝ := (c₁ : ℝ) + ((a + 1 : ℕ) : ℝ)⁻¹
      let x_hi : ℝ := (c₁ : ℝ) + (a : ℝ)⁻¹
      have hx_lo_ge : x_lo ≤ x := by
        have hinv : ((a + 1 : ℕ) : ℝ)⁻¹ ≤ Int.fract x := by
          have := inv_anti₀ (by positivity : (0 : ℝ) < x') hx'_lt.le
          dsimp [x'] at this
          rw [inv_inv] at this
          exact this
        have hfl_add := Int.floor_add_fract x
        rw [hc₁_eq, Int.cast_natCast] at hfl_add
        dsimp [x_lo]; linarith
      have hx_hi_ge : x ≤ x_hi := by
        have hinv : Int.fract x ≤ (a : ℝ)⁻¹ := by
          have := inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ)) ha_le
          dsimp [x'] at this
          rw [inv_inv] at this
          exact this
        have hfl_add := Int.floor_add_fract x
        rw [hc₁_eq, Int.cast_natCast] at hfl_add
        dsimp [x_hi]; linarith
      have hlo_nn : 0 ≤ x_lo := by dsimp [x_lo]; positivity
      have hlim_lo := tendsto_higherCF_nat_add_inv i c₁ (a + 1) (by omega)
      have hlim_hi := tendsto_higherCF_nat_add_inv i c₁ a ha1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
        (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
        (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
      · exact (higherCF_strictMonoOn_Ici_zero m hi0 hm).monotoneOn hlo_nn hx.le hx_lo_ge
      · exact (higherCF_strictMonoOn_Ici_zero m hi0 hm).monotoneOn hx.le
          (le_trans hlo_nn (le_trans hx_lo_ge hx_hi_ge)) hx_hi_ge

end AsymptoticsM

/-! ### Generating Polynomials and Pointwise Convergence to $(1 - t)^{-N}$ -/

section GeneratingPolynomial

/-- **Section 5, Definition 3**: the generating polynomial
`F_m(x, t) = ∑_{i=0}^m r_{i,m}(x) t^i` in `ℝ[t]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def higherCFPoly (m : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (higherCF i m x)

theorem higherCFPoly_def (m : ℕ) (x : ℝ) :
    higherCFPoly m x = ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (higherCF i m x) := rfl

@[simp]
theorem higherCFPoly_eval (m : ℕ) (x t : ℝ) :
    (higherCFPoly m x).eval t = ∑ i ∈ Finset.range (m + 1), higherCF i m x * t ^ i := by
  rw [higherCFPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.eval_monomial]

@[simp]
theorem higherCFPoly_coeff (m : ℕ) (x : ℝ) (i : ℕ) :
    (higherCFPoly m x).coeff i = if i ≤ m then higherCF i m x else 0 := by
  have hcoeff_sum : ∀ s : Finset ℕ,
      (∑ j ∈ s, Polynomial.monomial j (higherCF j m x)).coeff i =
        ∑ j ∈ s, (Polynomial.monomial j (higherCF j m x)).coeff i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [higherCFPoly_def, hcoeff_sum]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hni; exact absurd (Finset.mem_range.mpr (by omega)) hni
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < m + 1 := Finset.mem_range.mp hj
    simp [show j ≠ i by omega]

private lemma summable_multichoose_abs_pow (N : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable fun i : ℕ ↦ (Nat.multichoose N i : ℝ) * |t| ^ i := by
  have hgeom_norm : Summable fun i : ℕ ↦ ‖|t| ^ i‖ := by
    simp only [Real.norm_eq_abs, abs_pow, abs_abs]
    exact (hasSum_geometric_of_abs_lt_one (by simpa using ht)).summable
  induction N with
  | zero =>
    have heq : (fun i : ℕ ↦ (Nat.multichoose 0 i : ℝ) * |t| ^ i) =
        fun i ↦ if i = 0 then 1 else 0 := by
      ext i; cases i <;> simp
    rw [heq]; exact (hasSum_ite_eq 0 1).summable
  | succ M ihM =>
    have h2 : Summable fun i : ℕ ↦ ‖(Nat.multichoose M i : ℝ) * |t| ^ i‖ := by
      refine ihM.congr fun i ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    have hc := summable_norm_sum_mul_range_of_summable_norm hgeom_norm h2
    refine hc.of_norm.congr fun i ↦ ?_
    have hpow : ∀ k ∈ Finset.range (i + 1),
        |t| ^ k * ((Nat.multichoose M (i - k) : ℝ) * |t| ^ (i - k)) =
          (Nat.multichoose M (i - k) : ℝ) * |t| ^ i := fun k hk ↦ by
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hki]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
    congr 1
    have hbi : ∑ k ∈ Finset.range (i + 1), (Nat.multichoose M (i - k) : ℝ) =
        ∑ r ∈ Finset.range (i + 1), (Nat.multichoose M r : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ i - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbi]
    have hsum := sum_range_int_multichoose (M : ℤ) i
    have hcast : (∑ r ∈ Finset.range (i + 1), (Nat.multichoose M r : ℝ)) =
        ((∑ r ∈ Finset.range (i + 1), Int.multichoose (M : ℤ) r : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [int_multichoose_natCast, Int.cast_natCast]
    rw [hcast, hsum, show (M : ℤ) + 1 = ((M + 1 : ℕ) : ℤ) by omega,
      int_multichoose_natCast, Int.cast_natCast]

private lemma hasSum_multichoose_pow (N : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun i : ℕ ↦ (Nat.multichoose N i : ℝ) * t ^ i) (((1 - t) ^ N)⁻¹) := by
  induction N with
  | zero =>
    have heq : (fun i : ℕ ↦ (Nat.multichoose 0 i : ℝ) * t ^ i) =
        fun i ↦ if i = 0 then 1 else 0 := by
      ext i; cases i <;> simp
    rw [heq, pow_zero, inv_one]
    exact hasSum_ite_eq 0 1
  | succ N ih =>
    have hgeom : HasSum (fun i : ℕ ↦ t ^ i) ((1 - t)⁻¹) := hasSum_geometric_of_abs_lt_one ht
    have hgeom_norm : Summable fun i : ℕ ↦ ‖t ^ i‖ := by
      simp_rw [Real.norm_eq_abs, abs_pow]
      exact (hasSum_geometric_of_abs_lt_one (by simpa using ht)).summable
    have hih_norm : Summable fun i : ℕ ↦ ‖(Nat.multichoose N i : ℝ) * t ^ i‖ := by
      refine (summable_multichoose_abs_pow N ht).congr fun i ↦ ?_
      have hmc_nn : (0 : ℝ) ≤ (Nat.multichoose N i : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmc_nn, abs_pow]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hgeom_norm hih_norm
    rw [hgeom.tsum_eq, ih.tsum_eq, ← mul_inv, ← pow_succ'] at hcauchy
    refine HasSum.congr_fun hcauchy fun i ↦ ?_
    have hpow : ∀ k ∈ Finset.range (i + 1),
        t ^ k * ((Nat.multichoose N (i - k) : ℝ) * t ^ (i - k)) =
          (Nat.multichoose N (i - k) : ℝ) * t ^ i := fun k hk ↦ by
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hki]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
    congr 1
    have hbi : ∑ k ∈ Finset.range (i + 1), (Nat.multichoose N (i - k) : ℝ) =
        ∑ r ∈ Finset.range (i + 1), (Nat.multichoose N r : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ i - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbi]
    have hsum := sum_range_int_multichoose (N : ℤ) i
    have hcast : (∑ r ∈ Finset.range (i + 1), (Nat.multichoose N r : ℝ)) =
        ((∑ r ∈ Finset.range (i + 1), Int.multichoose (N : ℤ) r : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [int_multichoose_natCast, Int.cast_natCast]
    rw [hcast, hsum, show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by omega, int_multichoose_natCast,
      Int.cast_natCast]

private lemma higherCF_le_multichoose_ceil {i m : ℕ} {x : ℝ} (hx : 1 ≤ x) (hi : i ≤ m) :
    0 ≤ higherCF i m x ∧ higherCF i m x ≤ (Nat.multichoose ⌈x⌉₊ i : ℝ) := by
  have hx_pos : 0 < x := by linarith
  refine ⟨(higherCF_pos_of_one_le i m hx hi).le, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · by_cases hfr : Int.fract x = 0
    · have hx_int : x = (⌊x⌋ : ℝ) := by
        have h := Int.floor_add_fract x
        rw [hfr, add_zero] at h
        exact h.symm
      have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
      obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
      have hx_nat : x = (n : ℝ) := by rw [hx_int, hn_eq, Int.cast_natCast]
      have hceil : ⌈x⌉₊ = n := by rw [hx_nat, Nat.ceil_natCast]
      rw [hceil, hx_nat]
      have h := higherCF_int i m (n : ℤ) hi
      rw [int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast] at h
      exact h.le
    · have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
      have hceil : ⌈x⌉₊ = ⌊x⌋.toNat + 1 := by
        have hne : ⌊x⌋.toNat + 1 ≠ 0 := by omega
        rw [Nat.ceil_eq_iff hne]
        have ha_cast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hfr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr)
        have hfl_add := Int.floor_add_fract x
        push_cast
        exact ⟨by linarith, by linarith [Int.fract_lt_one x]⟩
      rw [hceil]
      exact (higherCF_bounds m hx hi0 hi).2.le

/-- **Section 5, Proposition 3**: for fixed `x ≥ 1` with `N = ⌈x⌉₊` and `t ∈ (-1, 1)`,
`F_m(x, t) → (1 - t)⁻ᴺ` as `m → ∞`. -/
theorem tendsto_higherCFPoly_eval {x t : ℝ} (hx : 1 ≤ x) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (higherCFPoly m x).eval t) atTop (𝓝 (((1 - t) ^ ⌈x⌉₊)⁻¹)) := by
  have ht_abs : |t| < 1 := abs_lt.mpr ht
  have hbound_sum : Summable (fun i : ℕ ↦ (Nat.multichoose ⌈x⌉₊ i : ℝ) * |t| ^ i) :=
    summable_multichoose_abs_pow ⌈x⌉₊ ht_abs
  have htarget_sum : HasSum (fun i : ℕ ↦ (Nat.multichoose ⌈x⌉₊ i : ℝ) * t ^ i)
      (((1 - t) ^ ⌈x⌉₊)⁻¹) :=
    hasSum_multichoose_pow ⌈x⌉₊ ht_abs
  let f : ℕ → ℕ → ℝ := fun m i ↦ if i ≤ m then higherCF i m x * t ^ i else 0
  let g : ℕ → ℝ := fun i ↦ (Nat.multichoose ⌈x⌉₊ i : ℝ) * t ^ i
  let bound : ℕ → ℝ := fun i ↦ (Nat.multichoose ⌈x⌉₊ i : ℝ) * |t| ^ i
  have hpt : ∀ i : ℕ, Tendsto (fun m ↦ f m i) atTop (𝓝 (g i)) := by
    intro i
    have hlim := (tendsto_higherCF_atTop i (by linarith : 0 < x)).mul_const (t ^ i)
    refine hlim.congr' (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
    simp [f, hm]
  have hdom : ∀ᶠ m in atTop, ∀ i : ℕ, ‖f m i‖ ≤ bound i := by
    refine Eventually.of_forall fun m i ↦ ?_
    dsimp [f, bound]
    split_ifs with hi
    · obtain ⟨hnn, hle⟩ := higherCF_le_multichoose_ceil hx hi
      rw [abs_mul, abs_of_nonneg hnn, abs_pow]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    · simp only [abs_zero]
      positivity
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  rw [htarget_sum.tsum_eq] at htsum
  refine htsum.congr fun m ↦ ?_
  rw [higherCFPoly_eval]
  have hfin : ∑' i : ℕ, f m i = ∑ i ∈ Finset.range (m + 1), f m i := by
    refine tsum_eq_sum fun i hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at hi
    simp [f, show ¬ (i ≤ m) by omega]
  rw [hfin]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [f, him]

/-- **Section 5, Proposition 3 (explicit `N` form)**: for fixed `x ≥ 1` and `N : ℕ` with
`N - 1 < x ≤ N`, `F_m(x, t) → (1 - t)⁻ᴺ` as `m → ∞` for every `t ∈ (-1, 1)`. -/
theorem tendsto_higherCFPoly_eval_of_Ioc {x t : ℝ} {N : ℕ} (hx : 1 ≤ x)
    (hN1 : (N : ℝ) - 1 < x) (hN2 : x ≤ (N : ℝ)) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ (higherCFPoly m x).eval t) atTop (𝓝 (((1 - t) ^ N)⁻¹)) := by
  have hN_ne : N ≠ 0 := by
    intro h0; subst h0; simp at hN2; linarith
  have hN1_nat : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN_ne
  have hN1' : ((N - 1 : ℕ) : ℝ) < x := by
    rw [Nat.cast_sub hN1_nat, Nat.cast_one]
    exact hN1
  have hceil : ⌈x⌉₊ = N := (Nat.ceil_eq_iff hN_ne).mpr ⟨hN1', hN2⟩
  rw [← hceil]
  exact tendsto_higherCFPoly_eval hx ht

end GeneratingPolynomial

end Papers.arxiv_2401_12859
