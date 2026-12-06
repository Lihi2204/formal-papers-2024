module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.R0Props
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Density in $[0, |a_1 a_2 P(t)|]$ and $[|a_1 a_2 P(t)|, a_2]$ (Sections 3 & 4)

This module formalizes Sections 3 and 4 of `arXiv:2404.02310v1`:

1. **Inhomogeneous 1D Kronecker approximation** (`exists_nat_fract_shift_approx`,
   `paper.tex:L182`): for irrational $\alpha$, real $\beta$, $\varepsilon' > 0$, and $N_0 \in
   \mathbb{N}$, there exist arbitrarily large $N \ge N_0$ and $z' \in \mathbb{Z}$ with
   $|N \alpha + \beta - z'| < \varepsilon'$.
2. **Proposition 1 (`\label{denselow}`, `paper.tex:L174-L176`)**: if $t \in (1, \infty)$ and
   $r_0(t)$ is irrational, then $\Delta_t(S)$ is dense in $[0, |a_1 a_2 P(t)|]$.
3. **Proposition 2 (`\label{densehigh}`, `paper.tex:L211-L213`)**: for all $t \in (1, \infty)$,
   $\Delta_t(S)$ is dense in $[|a_1 a_2 P(t)|, a_2]$.

## Source correspondence

- Proposition 1 (`\label{denselow}`, `paper.tex:L174-L176`): `proposition_1_denselow`.
- Proposition 2 (`\label{densehigh}`, `paper.tex:L211-L213`): `proposition_2_densehigh`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-! ### 1. Elementary Inhomogeneous 1D Kronecker Approximation -/

private lemma exists_small_irrational_step {α : ℝ} (hα : Irrational α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ p₀ : ℤ, 0 < |(q : ℝ) * α - (p₀ : ℝ)| ∧
      |(q : ℝ) * α - (p₀ : ℝ)| < δ := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM_pos : 0 < M := by
    have hpos : 0 < (M : ℝ) := lt_trans (one_div_pos.mpr hδ) hM_gt
    exact_mod_cast hpos
  have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have h1M_lt : 1 / (M : ℝ) < δ := (one_div_lt hM_pos_real hδ).mpr hM_gt
  let bucket : Fin (M + 1) → Fin M := fun k ↦
    ⟨⌊Int.fract ((k.1 : ℝ) * α) * (M : ℝ)⌋₊, by
      have hf0 : 0 ≤ Int.fract ((k.1 : ℝ) * α) := Int.fract_nonneg _
      have hf1 : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul_lt : Int.fract ((k.1 : ℝ) * α) * (M : ℝ) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hf0 hM_pos_real.le)).mpr hmul_lt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij_ne, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hwlog : ∀ u v : Fin (M + 1), u < v → bucket u = bucket v →
      ∃ q : ℕ, 1 ≤ q ∧ ∃ p₀ : ℤ, 0 < |(q : ℝ) * α - (p₀ : ℝ)| ∧
        |(q : ℝ) * α - (p₀ : ℝ)| < δ := by
    intro u v huv hbuv
    let q : ℕ := v.1 - u.1
    have hq1 : 1 ≤ q := by omega
    let p₀ : ℤ := ⌊(v.1 : ℝ) * α⌋ - ⌊(u.1 : ℝ) * α⌋
    have hdiff : (q : ℝ) * α - (p₀ : ℝ) =
        Int.fract ((v.1 : ℝ) * α) - Int.fract ((u.1 : ℝ) * α) := by
      have hv_ge : u.1 ≤ v.1 := huv.le
      simp only [q, p₀, Nat.cast_sub hv_ge, Int.cast_sub, Int.fract]
      ring
    have hne0 : (q : ℝ) * α - (p₀ : ℝ) ≠ 0 := by
      intro h0
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hrat : α = ((p₀ : ℚ) / (q : ℚ) : ℚ) := by
        push_cast
        field_simp [hq_ne]
        linarith
      exact hα ⟨(p₀ : ℚ) / (q : ℚ), hrat.symm⟩
    have hb_eq : ⌊Int.fract ((u.1 : ℝ) * α) * (M : ℝ)⌋₊ =
        ⌊Int.fract ((v.1 : ℝ) * α) * (M : ℝ)⌋₊ := congrArg Fin.val hbuv
    let b : ℕ := ⌊Int.fract ((u.1 : ℝ) * α) * (M : ℝ)⌋₊
    have hu0 : 0 ≤ Int.fract ((u.1 : ℝ) * α) * (M : ℝ) :=
      mul_nonneg (Int.fract_nonneg _) hM_pos_real.le
    have hv0 : 0 ≤ Int.fract ((v.1 : ℝ) * α) * (M : ℝ) :=
      mul_nonneg (Int.fract_nonneg _) hM_pos_real.le
    have hu_lo : (b : ℝ) ≤ Int.fract ((u.1 : ℝ) * α) * (M : ℝ) := Nat.floor_le hu0
    have hu_hi : Int.fract ((u.1 : ℝ) * α) * (M : ℝ) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv_lo : (b : ℝ) ≤ Int.fract ((v.1 : ℝ) * α) * (M : ℝ) := by
      dsimp [b]
      rw [hb_eq]
      exact Nat.floor_le hv0
    have hv_hi : Int.fract ((v.1 : ℝ) * α) * (M : ℝ) < (b : ℝ) + 1 := by
      dsimp [b]
      rw [hb_eq]
      exact Nat.lt_floor_add_one _
    have habs_mul : |Int.fract ((v.1 : ℝ) * α) - Int.fract ((u.1 : ℝ) * α)| * (M : ℝ) < 1 := by
      rcases le_or_gt (Int.fract ((u.1 : ℝ) * α)) (Int.fract ((v.1 : ℝ) * α)) with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [abs_of_neg (sub_neg.mpr hgt)]
        linarith
    have habs_lt : |(q : ℝ) * α - (p₀ : ℝ)| < 1 / (M : ℝ) := by
      rw [hdiff, lt_div_iff₀ hM_pos_real]
      exact habs_mul
    exact ⟨q, hq1, p₀, abs_pos.mpr hne0, lt_trans habs_lt h1M_lt⟩
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact hwlog i j hlt hbij
  · exact hwlog j i hgt hbij.symm

/-- Elementary 1D inhomogeneous Kronecker lemma (`paper.tex:L182`): for irrational $\alpha$,
real $\beta$, $\varepsilon' > 0$, and $N_0 \in \mathbb{N}$, there exist $N \ge N_0$ with $1 \le N$
and $z' \in \mathbb{Z}$ such that $|N \alpha + \beta - z'| < \varepsilon'$. -/
theorem exists_nat_fract_shift_approx {α : ℝ} (hα : Irrational α) (β : ℝ)
    {ε' : ℝ} (hε' : 0 < ε') (N₀ : ℕ) :
    ∃ N : ℕ, max 1 N₀ ≤ N ∧ ∃ z' : ℤ, |(N : ℝ) * α + β - (z' : ℝ)| < ε' := by
  let M₀ : ℕ := max 1 N₀
  obtain ⟨q, hq1, p₀, hθ_pos_abs, hθ_lt⟩ := exists_small_irrational_step hα hε'
  let θ : ℝ := (q : ℝ) * α - (p₀ : ℝ)
  have hθ_ne : θ ≠ 0 := abs_pos.mp hθ_pos_abs
  rcases lt_or_gt_of_ne hθ_ne with hθ_neg | hθ_pos
  · let θ' : ℝ := -θ
    have hθ'_pos : 0 < θ' := neg_pos.mpr hθ_neg
    have hθ'_lt : θ' < ε' := by
      have habs : |θ| = θ' := abs_of_neg hθ_neg
      linarith
    obtain ⟨u, hu_gt⟩ := exists_nat_gt (((M₀ : ℝ) + 1) * θ' - β)
    let y : ℝ := (u : ℝ) + β
    have hy_gt : ((M₀ : ℝ) + 1) * θ' < y := by
      dsimp [y]
      linarith
    have hy_pos : 0 < y := lt_trans (by positivity) hy_gt
    let m : ℕ := ⌊y / θ'⌋₊
    have hm_ge : M₀ ≤ m := by
      have hdiv : (M₀ : ℝ) < y / θ' := by
        rw [lt_div_iff₀ hθ'_pos]
        linarith
      exact Nat.le_floor hdiv.le
    have hlo : (m : ℝ) * θ' ≤ y := by
      have h1 : (m : ℝ) ≤ y / θ' := Nat.floor_le (div_nonneg hy_pos.le hθ'_pos.le)
      exact (le_div_iff₀ hθ'_pos).mp h1
    have hhi : y < ((m : ℝ) + 1) * θ' := by
      have h1 : y / θ' < (m : ℝ) + 1 := Nat.lt_floor_add_one (y / θ')
      exact (div_lt_iff₀ hθ'_pos).mp h1
    let N : ℕ := m * q
    have hN_ge : M₀ ≤ N := le_trans hm_ge (Nat.le_mul_of_pos_right m hq1)
    let z' : ℤ := (m : ℤ) * p₀ - (u : ℤ)
    refine ⟨N, hN_ge, z', ?_⟩
    have hid : (N : ℝ) * α + β - (z' : ℝ) = y - (m : ℝ) * θ' := by
      dsimp [N, z', y, θ', θ]
      push_cast
      ring
    rw [hid, abs_of_nonneg (by linarith)]
    linarith
  · have hθ_lt' : θ < ε' := by
      have habs : |θ| = θ := abs_of_pos hθ_pos
      linarith
    obtain ⟨u, hu_gt⟩ := exists_nat_gt (((M₀ : ℝ) + 1) * θ + β)
    let y : ℝ := (u : ℝ) - β
    have hy_gt : ((M₀ : ℝ) + 1) * θ < y := by
      dsimp [y]
      linarith
    have hy_pos : 0 < y := lt_trans (by positivity) hy_gt
    let m : ℕ := ⌊y / θ⌋₊
    have hm_ge : M₀ ≤ m := by
      have hdiv : (M₀ : ℝ) < y / θ := by
        rw [lt_div_iff₀ hθ_pos]
        linarith
      exact Nat.le_floor hdiv.le
    have hlo : (m : ℝ) * θ ≤ y := by
      have h1 : (m : ℝ) ≤ y / θ := Nat.floor_le (div_nonneg hy_pos.le hθ_pos.le)
      exact (le_div_iff₀ hθ_pos).mp h1
    have hhi : y < ((m : ℝ) + 1) * θ := by
      have h1 : y / θ < (m : ℝ) + 1 := Nat.lt_floor_add_one (y / θ)
      exact (div_lt_iff₀ hθ_pos).mp h1
    let N : ℕ := m * q
    have hN_ge : M₀ ≤ N := le_trans hm_ge (Nat.le_mul_of_pos_right m hq1)
    let z' : ℤ := (m : ℤ) * p₀ + (u : ℤ)
    refine ⟨N, hN_ge, z', ?_⟩
    have hid : (N : ℝ) * α + β - (z' : ℝ) = -(y - (m : ℝ) * θ) := by
      dsimp [N, z', y, θ]
      push_cast
      ring
    rw [hid, abs_neg, abs_of_nonneg (by linarith)]
    linarith

private lemma dvd_snd_of_mem_pairFactorizations_mul {a₁ a₂ N m n : ℕ}
    (hcop : a₁.Coprime a₂) (hmn : (m, n) ∈ pairFactorizations a₁ a₂ (a₁ * a₂ * N)) :
    a₁ ∣ n := by
  rw [mem_pairFactorizations_iff] at hmn
  dsimp only at hmn
  have hdvd_sum : a₁ ∣ m * a₁ + n * a₂ := by
    rw [hmn, mul_assoc]
    exact dvd_mul_right a₁ (a₂ * N)
  have hdvd_mul : a₁ ∣ n * a₂ := (Nat.dvd_add_right ⟨m, mul_comm m a₁⟩).mp hdvd_sum
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

/-! ### 2. Proposition 1 (`\label{denselow}`, `paper.tex:L174-L176`) -/

/-- **Proposition 1** (`\label{denselow}`, `paper.tex:L174-L176`): for coprime $1 < a_1 < a_2$ and
$t \in (1, \infty)$, if $r_0(t)$ is irrational, then $\Delta_t(S)$ is dense in
$[0, |a_1 a_2 P(t)|]$. -/
theorem proposition_1_denselow {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) (hirr : Irrational (r0Real a₁ a₂ t)) :
    Icc 0 |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| ⊆
      closure (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂)) := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁_pos
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hprod_pos : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := mul_pos ha₁_r ha₂_r
  let P : ℝ := slopeParam a₁ a₂ t
  have hP_neg : P < 0 := (slopeParam_bounds ha₁_pos ha ht).2
  let B : ℝ := |(a₁ : ℝ) * (a₂ : ℝ) * P|
  have hB_eq : B = -((a₁ : ℝ) * (a₂ : ℝ) * P) := abs_of_neg (mul_neg_of_pos_of_neg hprod_pos hP_neg)
  have hB_pos : 0 < B := by linarith [mul_neg_of_pos_of_neg hprod_pos hP_neg]
  rw [tDeltaSet_twoGenSemigroup_eq_pairDeltaSet ha₁ ha hcop, ← closure_Ioo hB_pos.ne]
  refine closure_minimal ?_ isClosed_closure
  intro d hd
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r₀ : ℝ := r0Real a₁ a₂ t
  obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁_pos ha ht
  obtain ⟨hrm_ioo, _, hanti_rm, hmono_rm⟩ := rMin_spec ha₁_pos ha ht
  have hr₀_0 : 0 < r₀ := hr₀_rm.1
  have hr₀_1 : r₀ < 1 := lt_trans hr₀_rm.2 hrm_ioo.2
  let u : ℝ := r₀ / 2
  let v : ℝ := (r₀ + 1) / 2
  have hu_pos : 0 < u := by
    dsimp [u]
    linarith
  have hv_lt1 : v < 1 := by
    dsimp [v]
    linarith
  obtain ⟨k_t, hk_pos, hquad_mu, _⟩ :=
    approx_compact_Ioo ha₁_pos ha ht (u := u) (v := v) hu_pos hv_lt1
  have hdP_neg : d / P < 0 := div_neg_of_pos_of_neg hd.1 hP_neg
  have hdP_gt : -((a₁ : ℝ) * (a₂ : ℝ)) < d / P := by
    have hlt : d < -((a₁ : ℝ) * (a₂ : ℝ) * P) := by linarith [hd.2, hB_eq]
    exact (lt_div_iff_of_neg hP_neg).mpr (by linarith)
  let c₁ : ℝ := -(d / (2 * P)) / ((a₁ : ℝ) * (a₂ : ℝ))
  let c₂ : ℝ := ((a₁ : ℝ) * (a₂ : ℝ) + d / P) / ((a₁ : ℝ) * (a₂ : ℝ))
  let c₃ : ℝ := ε / (2 * ((a₁ : ℝ) * (a₂ : ℝ) * (-P)))
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have hnum : 0 < -(d / (2 * P)) := neg_pos.mpr (div_neg_of_pos_of_neg hd.1 (by linarith))
    exact div_pos hnum hprod_pos
  have hc₂ : 0 < c₂ := div_pos (by linarith) hprod_pos
  have hc₃ : 0 < c₃ := div_pos hε (mul_pos two_pos (mul_pos hprod_pos (neg_pos.mpr hP_neg)))
  let ε' : ℝ := min c₁ (min c₂ c₃)
  have hε'_pos : 0 < ε' := lt_min hc₁ (lt_min hc₂ hc₃)
  let bnd₁ : ℝ := 2 / r₀
  let bnd₂ : ℝ := 2 / (1 - r₀)
  let bnd₃ : ℝ := k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / ε
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max bnd₁ (max bnd₂ bnd₃))
  obtain ⟨N, hN_ge, z', hz'_approx⟩ :=
    exists_nat_fract_shift_approx hirr (d / ((a₁ : ℝ) * (a₂ : ℝ) * P)) hε'_pos (N₀ + 1)
  have hN_gt_N₀ : N₀ < N := by omega
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt_b1 : bnd₁ < N :=
    lt_of_le_of_lt (le_max_left _ _) (lt_trans hN₀_gt (by exact_mod_cast hN_gt_N₀))
  have hN_gt_b2 : bnd₂ < N :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (lt_trans hN₀_gt (by exact_mod_cast hN_gt_N₀))
  have hN_gt_b3 : bnd₃ < N :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
      (lt_trans hN₀_gt (by exact_mod_cast hN_gt_N₀))
  let x : ℕ := a₁ * a₂ * N
  have hx_pos : (0 : ℝ) < x := by
    dsimp [x]
    positivity
  have hx_eq : (x : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ) := by
    dsimp [x]
    push_cast
    ring
  let δ : ℝ := (a₁ : ℝ) * (a₂ : ℝ) * (z' : ℝ) - (x : ℝ) * r₀
  have hδ_approx : |δ - d / P| < (a₁ : ℝ) * (a₂ : ℝ) * ε' := by
    have hid : δ - d / P = -((a₁ : ℝ) * (a₂ : ℝ)) *
        ((N : ℝ) * r₀ + d / ((a₁ : ℝ) * (a₂ : ℝ) * P) - (z' : ℝ)) := by
      dsimp [δ]
      rw [hx_eq]
      field_simp [hprod_pos.ne']
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos hprod_pos]
    exact mul_lt_mul_of_pos_left hz'_approx hprod_pos
  have hε'_le1 : (a₁ : ℝ) * (a₂ : ℝ) * ε' ≤ -(d / (2 * P)) := by
    have hle : ε' ≤ c₁ := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle hprod_pos.le
    dsimp [c₁] at hmul
    rwa [mul_div_cancel₀ _ hprod_pos.ne'] at hmul
  have hε'_le2 : (a₁ : ℝ) * (a₂ : ℝ) * ε' ≤ (a₁ : ℝ) * (a₂ : ℝ) + d / P := by
    have hle : ε' ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hprod_pos.le
    dsimp [c₂] at hmul
    rwa [mul_div_cancel₀ _ hprod_pos.ne'] at hmul
  have hε'_le3 : (a₁ : ℝ) * (a₂ : ℝ) * ε' * (-P) ≤ ε / 2 := by
    have hle : ε' ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hprod_pos.le)
      (neg_nonneg.mpr hP_neg.le)
    dsimp [c₃] at hmul
    have hrhs : (a₁ : ℝ) * (a₂ : ℝ) * (ε / (2 * ((a₁ : ℝ) * (a₂ : ℝ) * -P))) * -P = ε / 2 := by
      field_simp [hprod_pos.ne', hP_neg.ne]
    linarith
  have hδ_lt0 : δ < 0 := by
    have hhi := (abs_lt.mp hδ_approx).2
    have hhalf : d / P + -(d / (2 * P)) = d / (2 * P) := by ring
    have hd2_neg : d / (2 * P) < 0 := div_neg_of_pos_of_neg hd.1 (by linarith)
    linarith
  have hδ_gt : -((a₁ : ℝ) * (a₂ : ℝ)) < δ := by
    have hlo := (abs_lt.mp hδ_approx).1
    linarith
  have hz'_pos : 0 < z' := by
    have hxr0_gt : (a₁ : ℝ) * (a₂ : ℝ) < (x : ℝ) * r₀ := by
      rw [hx_eq, mul_assoc]
      have hNr0 : 1 < (N : ℝ) * r₀ := by
        have h2 := (div_lt_iff₀ hr₀_0).mp hN_gt_b1
        linarith
      simpa using mul_lt_mul_of_pos_left hNr0 hprod_pos
    have hz_pos : 0 < (a₁ : ℝ) * (a₂ : ℝ) * (z' : ℝ) := by
      dsimp [δ] at hδ_gt
      linarith
    have hz'_r : (0 : ℝ) < z' := (mul_pos_iff_of_pos_left hprod_pos).mp hz_pos
    exact_mod_cast hz'_r
  let zn : ℕ := z'.toNat
  have hzn_cast : (zn : ℤ) = z' := Int.toNat_of_nonneg hz'_pos.le
  have hzn_r : (zn : ℝ) = (z' : ℝ) := by exact_mod_cast hzn_cast
  have hzn_lt_N : zn < N := by
    have hlt_r : (a₁ : ℝ) * (a₂ : ℝ) * (zn : ℝ) < (x : ℝ) := by
      rw [hzn_r]
      have h1 : (a₁ : ℝ) * (a₂ : ℝ) * (z' : ℝ) < (x : ℝ) * r₀ := by
        dsimp [δ] at hδ_lt0
        linarith
      have h2 : (x : ℝ) * r₀ < (x : ℝ) := mul_lt_of_lt_one_right hx_pos hr₀_1
      exact lt_trans h1 h2
    rw [hx_eq] at hlt_r
    have hlt_zn : (zn : ℝ) < (N : ℝ) := lt_of_mul_lt_mul_left hlt_r hprod_pos.le
    exact_mod_cast hlt_zn
  let f₁ : ℕ × ℕ := (a₂ * (N - zn), a₁ * zn)
  let f₂ : ℕ × ℕ := (0, a₁ * N)
  have hf₁_mem : f₁ ∈ pairFactorizations a₁ a₂ x := by
    rw [mem_pairFactorizations_iff]
    dsimp [f₁, x]
    zify [hzn_lt_N.le]
    ring
  have hf₂_mem : f₂ ∈ pairFactorizations a₁ a₂ x := by
    rw [mem_pairFactorizations_iff]
    dsimp [f₂, x]
    ring
  have hx_mem_S : x ∈ twoGenSemigroup a₁ a₂ := by
    rw [mem_twoGenSemigroup_iff]
    exact ⟨0, a₁ * N, hf₂_mem⟩
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  let r₁ : ℝ := (zn : ℝ) / (N : ℝ)
  have hr₁_eq : (f₁.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) = r₁ := by
    dsimp [f₁, r₁]
    rw [hx_eq]
    push_cast
    field_simp [hprod_pos.ne', hN_r.ne']
  have hf₁_norm : pairLpNorm (ENNReal.ofReal t) (f₁.1 : ℝ) (f₁.2 : ℝ) = (x : ℝ) * g r₁ := by
    have hmn_r : (f₁.1 : ℝ) * (a₁ : ℝ) + (f₁.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hf₁_mem
    rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hr₁_eq]
  have hf₂_norm : pairLpNorm (ENNReal.ofReal t) (f₂.1 : ℝ) (f₂.2 : ℝ) = (x : ℝ) * g r₀ := by
    have hmn_r : (f₂.1 : ℝ) * (a₁ : ℝ) + (f₂.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hf₂_mem
    have hr₂_eq : (f₂.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) = 1 := by
      dsimp [f₂]
      rw [hx_eq]
      push_cast
      field_simp [hprod_pos.ne', hN_r.ne']
    rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hr₂_eq]
    have hg1 : muAt a₁ a₂ (ENNReal.ofReal t) 1 = 1 / (a₂ : ℝ) :=
      (muprops_endpoints ha₁_pos ha ht_enn).2.1
    change (x : ℝ) * muAt a₁ a₂ (ENNReal.ofReal t) 1 =
      (x : ℝ) * muAt a₁ a₂ (ENNReal.ofReal t) (r0Real a₁ a₂ t)
    rw [hg1, ← hr₀_val]
  have hr₁_sub_r₀ : r₁ - r₀ = δ / (x : ℝ) := by
    dsimp [r₁, δ]
    rw [hx_eq, hzn_r]
    field_simp [hprod_pos.ne', hN_r.ne']
  have hr₁_lt_r₀ : r₁ < r₀ := by
    have hneg : r₁ - r₀ < 0 := by
      rw [hr₁_sub_r₀]
      exact div_neg_of_neg_of_pos hδ_lt0 hx_pos
    linarith
  have hr₁_uv : r₁ ∈ Icc u v := by
    have h1N_lt_r0 : 1 / (N : ℝ) < r₀ / 2 := by
      have hNr0 : 2 < (N : ℝ) * r₀ := (div_lt_iff₀ hr₀_0).mp hN_gt_b1
      rw [div_lt_div_iff₀ hN_r two_pos]
      linarith
    have h_abs_r : r₀ - r₁ < 1 / (N : ℝ) := by
      have h1 : r₀ - r₁ = (-δ) / ((a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ)) := by
        rw [← neg_sub, hr₁_sub_r₀, hx_eq, neg_div]
      rw [h1]
      have hlt1 : -δ < (a₁ : ℝ) * (a₂ : ℝ) := by linarith
      calc
        (-δ) / ((a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ)) <
            ((a₁ : ℝ) * (a₂ : ℝ)) / ((a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ)) :=
          div_lt_div_of_pos_right hlt1 (by positivity)
        _ = 1 / (N : ℝ) := by field_simp [hprod_pos.ne']
    refine ⟨?_, ?_⟩
    · dsimp [u]
      linarith
    · dsimp [v]
      linarith
  have hr₀_uv : r₀ ∈ Icc u v :=
    ⟨by linarith [show u = r₀ / 2 from rfl], by linarith [show v = (r₀ + 1) / 2 from rfl]⟩
  have hg_lt : g r₀ < g r₁ := by
    have h1 : r₁ ∈ Icc 0 (rMin a₁ a₂ t) := ⟨by positivity, le_trans hr₁_lt_r₀.le hr₀_rm.2.le⟩
    have h2 : r₀ ∈ Icc 0 (rMin a₁ a₂ t) := ⟨hr₀_0.le, hr₀_rm.2.le⟩
    exact hanti_rm h1 h2 hr₁_lt_r₀
  let l₁ : ℝ := pairLpNorm (ENNReal.ofReal t) (f₂.1 : ℝ) (f₂.2 : ℝ)
  let l₂ : ℝ := pairLpNorm (ENNReal.ofReal t) (f₁.1 : ℝ) (f₁.2 : ℝ)
  have hl_lt : l₁ < l₂ := by
    dsimp [l₁, l₂]
    rw [hf₁_norm, hf₂_norm]
    exact mul_lt_mul_of_pos_left hg_lt hx_pos
  have hconsec : ∀ l ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x, l ≤ l₁ ∨ l₂ ≤ l := by
    rintro l ⟨⟨m, n⟩, hmn, rfl⟩
    obtain ⟨w, rfl⟩ := dvd_snd_of_mem_pairFactorizations_mul hcop hmn
    have hmn_r : (m : ℝ) * (a₁ : ℝ) + ((a₁ * w : ℕ) : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hmn
    let rw_val : ℝ := (w : ℝ) / (N : ℝ)
    have hrw_eq : ((a₁ * w : ℕ) : ℝ) * (a₂ : ℝ) / (x : ℝ) = rw_val := by
      dsimp [rw_val]
      rw [hx_eq]
      push_cast
      field_simp [hprod_pos.ne', hN_r.ne']
    have hrw_icc : rw_val ∈ Icc (0 : ℝ) 1 := by
      rw [← hrw_eq]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hx_pos]
      exact le_trans (le_add_of_nonneg_left (by positivity)) hmn_r.le
    have hnorm_w : pairLpNorm (ENNReal.ofReal t) (m : ℝ) ((a₁ * w : ℕ) : ℝ) =
        (x : ℝ) * g rw_val := by
      rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hrw_eq]
    dsimp only [l₁, l₂]
    rw [hnorm_w, hf₁_norm, hf₂_norm]
    by_contra! hbtwn
    have hg_gt_r0 : 1 / (a₂ : ℝ) < g rw_val := by
      rw [← hr₀_val]
      exact lt_of_mul_lt_mul_left hbtwn.1 hx_pos.le
    have hg_lt_r1 : g rw_val < g r₁ := lt_of_mul_lt_mul_left hbtwn.2 hx_pos.le
    have hend := muprops_endpoints ha₁_pos ha ht_enn
    have hg_le_a1 : g rw_val ≤ 1 / (a₁ : ℝ) := by
      rw [← hend.1]
      by_cases hle_rm : rw_val ≤ rMin a₁ a₂ t
      · exact hanti_rm.antitoneOn ⟨le_rfl, hrm_ioo.1.le⟩ ⟨hrw_icc.1, hle_rm⟩ hrw_icc.1
      · push Not at hle_rm
        have hle1 : g rw_val ≤ g 1 :=
          hmono_rm.monotoneOn ⟨hle_rm.le, hrw_icc.2⟩ ⟨hrm_ioo.2.le, le_rfl⟩ hrw_icc.2
        have hg1_lt_0 : g 1 < g 0 := hend.2.2
        exact le_trans hle1 hg1_lt_0.le
    obtain ⟨rl_w, hrl_w_ico, hrl_w_set, _⟩ := lemma_3_r0 ha₁_pos ha ht ⟨hg_gt_r0, hg_le_a1⟩
    have hrw_eq_rl : rw_val = rl_w := by
      have hmem : rw_val ∈ {r ∈ Icc (0 : ℝ) 1 | g r = g rw_val} := ⟨hrw_icc, rfl⟩
      rwa [hrl_w_set, mem_singleton_iff] at hmem
    have hrw_lt_r0 : rw_val < r₀ := hrw_eq_rl ▸ hrl_w_ico.2
    have hg_r1_mem : g r₁ ∈ Ioc (1 / (a₂ : ℝ)) (1 / (a₁ : ℝ)) := by
      refine ⟨hr₀_val ▸ hg_lt, ?_⟩
      rw [← hend.1]
      exact hanti_rm.antitoneOn ⟨le_rfl, hrm_ioo.1.le⟩
        ⟨by positivity, le_trans hr₁_lt_r₀.le hr₀_rm.2.le⟩ (by positivity)
    obtain ⟨rl_1, _, hrl_1_set, hrl_1_iff⟩ := lemma_3_r0 ha₁_pos ha ht hg_r1_mem
    have hr1_eq_rl1 : r₁ = rl_1 := by
      have hmem : r₁ ∈ {r ∈ Icc (0 : ℝ) 1 | g r = g r₁} :=
        ⟨⟨by positivity, le_trans hr₁_lt_r₀.le hr₀_1.le⟩, rfl⟩
      rwa [hrl_1_set, mem_singleton_iff] at hmem
    have hr1_lt_rw : r₁ < rw_val := hr1_eq_rl1 ▸ (hrl_1_iff rw_val hrw_icc).mp hg_lt_r1
    have hzn_lt_w : zn < w := by
      dsimp [r₁, rw_val] at hr1_lt_rw
      have hlt_r : (zn : ℝ) < (w : ℝ) := (div_lt_div_iff_of_pos_right hN_r).mp hr1_lt_rw
      exact_mod_cast hlt_r
    have hw_ge : zn + 1 ≤ w := hzn_lt_w
    have hstep_ge : (a₁ : ℝ) * (a₂ : ℝ) ≤ (x : ℝ) * rw_val - (a₁ : ℝ) * (a₂ : ℝ) * (zn : ℝ) := by
      dsimp [rw_val]
      rw [hx_eq]
      have hexpr : (a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ) * ((w : ℝ) / (N : ℝ)) -
          (a₁ : ℝ) * (a₂ : ℝ) * (zn : ℝ) =
          (a₁ : ℝ) * (a₂ : ℝ) * ((w : ℝ) - (zn : ℝ)) := by
        field_simp [hN_r.ne']
      rw [hexpr]
      have hw_sub : (1 : ℝ) ≤ (w : ℝ) - (zn : ℝ) := by
        have hcast : (zn : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hw_ge
        linarith
      simpa using mul_le_mul_of_nonneg_left hw_sub hprod_pos.le
    have hstep_lt :
        (x : ℝ) * rw_val - (a₁ : ℝ) * (a₂ : ℝ) * (zn : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := by
      have h1 : (x : ℝ) * rw_val < (x : ℝ) * r₀ := mul_lt_mul_of_pos_left hrw_lt_r0 hx_pos
      have h2 : -((a₁ : ℝ) * (a₂ : ℝ)) < (a₁ : ℝ) * (a₂ : ℝ) * (zn : ℝ) - (x : ℝ) * r₀ := by
        rw [hzn_r]
        exact hδ_gt
      linarith
    exact lt_irrefl _ (lt_of_le_of_lt hstep_ge hstep_lt)
  have hgap_mem : l₂ - l₁ ∈ pairDeltaSet (ENNReal.ofReal t) a₁ a₂ := by
    rw [mem_pairDeltaSet_iff]
    refine ⟨x, hx_mem_S, ?_⟩
    exact ⟨l₁, ⟨f₂, hf₂_mem, rfl⟩, l₂, ⟨f₁, hf₁_mem, rfl⟩, hl_lt, hconsec, rfl⟩
  refine ⟨l₂ - l₁, hgap_mem, ?_⟩
  rw [Real.dist_eq]
  have hquad := hquad_mu r₀ hr₀_uv r₁ hr₁_uv
  have hP_def : deriv g r₀ = P := rfl
  have hquad_x : |(l₂ - l₁) - δ * P| < ε / 2 := by
    dsimp [l₁, l₂]
    rw [hf₁_norm, hf₂_norm]
    have hid : ((x : ℝ) * g r₁ - (x : ℝ) * g r₀) - δ * P =
        -(x : ℝ) * (g r₀ + (r₁ - r₀) * deriv g r₀ - g r₁) := by
      rw [hP_def, hr₁_sub_r₀]
      field_simp [hx_pos.ne']
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos hx_pos]
    have hle1 : (x : ℝ) * |g r₀ + (r₁ - r₀) * deriv g r₀ - g r₁| ≤
        (x : ℝ) * (k_t / 2 * (r₁ - r₀) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hx_pos.le
    have hsq_lt : (r₁ - r₀) ^ 2 < ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2 := by
      rw [hr₁_sub_r₀]
      have habs_δ : |δ| < (a₁ : ℝ) * (a₂ : ℝ) := abs_lt.mpr ⟨hδ_gt, by linarith⟩
      have hdiv_abs : |δ / (x : ℝ)| < (a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ) := by
        rw [abs_div, abs_of_pos hx_pos]
        exact div_lt_div_of_pos_right habs_δ hx_pos
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos hprod_pos hx_pos)])
    have hlt2 : (x : ℝ) * (k_t / 2 * (r₁ - r₀) ^ 2) <
        k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (2 * (N : ℝ)) := by
      have h1 : (x : ℝ) * (k_t / 2 * ((a₁ : ℝ) * (a₂ : ℝ) / (x : ℝ)) ^ 2) =
          k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (2 * (N : ℝ)) := by
        rw [hx_eq]
        field_simp [hprod_pos.ne', hN_r.ne']
      rw [← h1]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_lt (by positivity)) hx_pos
    have hlt3 : k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (2 * (N : ℝ)) < ε / 2 := by
      have h1 : k_t * ((a₁ : ℝ) * (a₂ : ℝ)) < ε * (N : ℝ) := by
        have h := (div_lt_iff₀ hε).mp hN_gt_b3
        linarith
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  have hlin_err : |δ * P - d| < ε / 2 := by
    have hid : δ * P - d = (δ - d / P) * P := by
      field_simp [hP_neg.ne]
    rw [hid, abs_mul, abs_of_neg hP_neg]
    have hlt_mul : |δ - d / P| * (-P) < (a₁ : ℝ) * (a₂ : ℝ) * ε' * (-P) :=
      mul_lt_mul_of_pos_right hδ_approx (neg_pos.mpr hP_neg)
    linarith
  have htri : |d - (l₂ - l₁)| ≤ |(l₂ - l₁) - δ * P| + |δ * P - d| := by
    rw [abs_sub_comm]
    exact abs_sub_le (l₂ - l₁) (δ * P) d
  linarith

/-! ### 3. Proposition 2 (`\label{densehigh}`, `paper.tex:L211-L213`) -/

/-- **Proposition 2** (`\label{densehigh}`, `paper.tex:L211-L213`): for coprime $1 < a_1 < a_2$ and
all $t \in (1, \infty)$, $\Delta_t(S)$ is dense in $[|a_1 a_2 P(t)|, a_2]$. -/
theorem proposition_2_densehigh {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {t : ℝ} (ht : 1 < t) :
    Icc |(a₁ : ℝ) * (a₂ : ℝ) * slopeParam a₁ a₂ t| (a₂ : ℝ) ⊆
      closure (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup a₁ a₂)) := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have ha₁_r : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁_pos
  have ha₂_r : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂_pos
  have hprod_pos : (0 : ℝ) < (a₁ : ℝ) * (a₂ : ℝ) := mul_pos ha₁_r ha₂_r
  let P : ℝ := slopeParam a₁ a₂ t
  obtain ⟨hP_gt, hP_neg⟩ := slopeParam_bounds ha₁_pos ha ht
  let A : ℝ := |(a₁ : ℝ) * (a₂ : ℝ) * P|
  have hA_eq : A = -((a₁ : ℝ) * (a₂ : ℝ) * P) := abs_of_neg (mul_neg_of_pos_of_neg hprod_pos hP_neg)
  have hA_lt_a₂ : A < (a₂ : ℝ) := by
    rw [hA_eq]
    have h1 : (-1 / (a₁ : ℝ)) * ((a₁ : ℝ) * (a₂ : ℝ)) < P * ((a₁ : ℝ) * (a₂ : ℝ)) :=
      mul_lt_mul_of_pos_right hP_gt hprod_pos
    have h2 : (-1 / (a₁ : ℝ)) * ((a₁ : ℝ) * (a₂ : ℝ)) = -(a₂ : ℝ) := by
      field_simp [ha₁_r.ne']
    linarith
  rw [tDeltaSet_twoGenSemigroup_eq_pairDeltaSet ha₁ ha hcop, ← closure_Ioo hA_lt_a₂.ne]
  refine closure_minimal ?_ isClosed_closure
  intro d hd
  rw [Metric.mem_closure_iff]
  intro ε hε
  let g := muAt a₁ a₂ (ENNReal.ofReal t)
  let g' := deriv g
  let r₀ : ℝ := r0Real a₁ a₂ t
  obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁_pos ha ht
  obtain ⟨hrm_ioo, _, hanti, _⟩ := rMin_spec ha₁_pos ha ht
  have hr₀_0 : 0 < r₀ := hr₀_rm.1
  have hr₀_1 : r₀ < 1 := lt_trans hr₀_rm.2 hrm_ioo.2
  have htarget_mem : -d / ((a₁ : ℝ) * (a₂ : ℝ)) ∈ Ioo (g' 0) (g' r₀) := by
    have hg'0 : g' 0 = -1 / (a₁ : ℝ) := deriv_muAt_zero ha₁_pos ha₂_pos ht
    have hg'r₀ : g' r₀ = P := rfl
    rw [hg'0, hg'r₀]
    refine ⟨?_, ?_⟩
    · have hlt : -d < -(a₂ : ℝ) ↔ (a₂ : ℝ) < d := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hd_lt : d < (a₂ : ℝ) := hd.2
      have hdiv : -(a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) < -d / ((a₁ : ℝ) * (a₂ : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hprod_pos
      have heq_l : -(a₂ : ℝ) / ((a₁ : ℝ) * (a₂ : ℝ)) = -1 / (a₁ : ℝ) := by
        field_simp [ha₂_r.ne']
      linarith
    · have hd_gt : -((a₁ : ℝ) * (a₂ : ℝ) * P) < d := by linarith [hd.1, hA_eq]
      have hdiv : -d / ((a₁ : ℝ) * (a₂ : ℝ)) <
          ((a₁ : ℝ) * (a₂ : ℝ) * P) / ((a₁ : ℝ) * (a₂ : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hprod_pos
      have heq_r : ((a₁ : ℝ) * (a₂ : ℝ) * P) / ((a₁ : ℝ) * (a₂ : ℝ)) = P := by
        field_simp [hprod_pos.ne']
      linarith
  have hg'_cont : ContinuousOn g' (Icc 0 r₀) :=
    (continuousOn_deriv_muAt_Icc ha₁_pos ha ht).mono (Icc_subset_Icc_right hr₀_1.le)
  obtain ⟨r_star, hr_star_icc, hr_star_eq⟩ :=
    intermediate_value_Icc hr₀_0.le hg'_cont (Ioo_subset_Icc_self htarget_mem)
  have hr_star_ioo : r_star ∈ Ioo (0 : ℝ) r₀ := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hr_star_icc.1 with rfl | hpos
      · linarith [htarget_mem.1]
      · exact hpos
    · rcases eq_or_lt_of_le hr_star_icc.2 with rfl | hlt
      · linarith [htarget_mem.2]
      · exact hlt
  have hr_star_01 : r_star ∈ Ioo (0 : ℝ) 1 := ⟨hr_star_ioo.1, lt_trans hr_star_ioo.2 hr₀_1⟩
  have hg'_cont_at : ContinuousAt g' r_star :=
    (continuousOn_deriv_muAt_Icc ha₁_pos ha ht).continuousAt
      (Icc_mem_nhds hr_star_01.1 hr_star_01.2)
  have hε_scaled : 0 < ε / (2 * ((a₁ : ℝ) * (a₂ : ℝ))) := div_pos hε (by positivity)
  obtain ⟨δ_q, hδ_q_pos, hδ_q_ball⟩ := Metric.continuousAt_iff.mp hg'_cont_at _ hε_scaled
  let lo_q : ℝ := max (r_star / 2) (r_star - δ_q / 2)
  let hi_q : ℝ := min ((r_star + r₀) / 2) (r_star + δ_q / 2)
  have hlo_lt_hi : lo_q < hi_q := by
    refine max_lt ?_ ?_
    · refine lt_min ?_ ?_
      · linarith [hr_star_ioo.1, hr_star_ioo.2]
      · linarith [hr_star_ioo.1]
    · refine lt_min ?_ ?_
      · linarith [hr_star_ioo.2]
      · linarith
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  let p_val : ℝ := (q : ℝ)
  have hp_pos : 0 < p_val :=
    lt_of_lt_of_le (half_pos hr_star_ioo.1) ((le_max_left _ _).trans hq_lo.le)
  have hp_lt_r0 : p_val < r₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le hq_hi (min_le_left _ _)) (by linarith [hr_star_ioo.2])
  have hp_dist : |p_val - r_star| < δ_q := by
    have h1 : r_star - δ_q / 2 < p_val := lt_of_le_of_lt (le_max_right _ _) hq_lo
    have h2 : p_val < r_star + δ_q / 2 := lt_of_lt_of_le hq_hi (min_le_right _ _)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hg'_p_approx : |g' p_val - (-d / ((a₁ : ℝ) * (a₂ : ℝ)))| <
      ε / (2 * ((a₁ : ℝ) * (a₂ : ℝ))) := by
    rw [← hr_star_eq, ← Real.dist_eq]
    exact hδ_q_ball hp_dist
  have hq_pos : 0 < q := Rat.cast_pos.mp hp_pos
  let M₀ : ℕ := q.num.toNat
  let N₀ : ℕ := q.den
  have hN₀_pos : 0 < N₀ := q.den_pos
  have hM₀_pos : 0 < M₀ := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    dsimp [M₀]
    omega
  have hp_frac : p_val = (M₀ : ℝ) / (N₀ : ℝ) := by
    have hnum_cast : (M₀ : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hnum_r : (M₀ : ℝ) = (q.num : ℝ) := by exact_mod_cast hnum_cast
    dsimp [p_val, N₀]
    rw [Rat.cast_def, hnum_r]
  have hM₀_lt_N₀ : M₀ < N₀ := by
    have hp_lt_1 : p_val < 1 := lt_trans hp_lt_r0 hr₀_1
    rw [hp_frac, div_lt_one (Nat.cast_pos.mpr hN₀_pos)] at hp_lt_1
    exact_mod_cast hp_lt_1
  let u : ℝ := p_val / 2
  let v : ℝ := r₀
  have hu_pos : 0 < u := half_pos hp_pos
  obtain ⟨k_t, hk_pos, hquad_mu, _⟩ :=
    approx_compact_Ioo ha₁_pos ha ht (u := u) (v := v) hu_pos hr₀_1
  obtain ⟨s₀, hs₀_gt⟩ := exists_nat_gt
    (max (2 / (p_val * (N₀ : ℝ))) (k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (ε * (N₀ : ℝ))))
  let s : ℕ := max 2 (s₀ + 1)
  have hs_pos : 0 < s := by omega
  have hs_gt_s₀ : s₀ < s := by omega
  let M : ℕ := s * M₀
  let N : ℕ := s * N₀
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hs_pos.ne' hM₀_pos.ne')
  have hM_lt_N : M < N := Nat.mul_lt_mul_of_pos_left hM₀_lt_N₀ hs_pos
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hp_MN : (M : ℝ) / (N : ℝ) = p_val := by
    dsimp [M, N]
    push_cast
    have hs_r : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    rw [mul_div_mul_left _ _ hs_r, hp_frac]
  let x : ℕ := a₁ * a₂ * N
  have hx_pos : (0 : ℝ) < x := by
    dsimp [x]
    positivity
  have hx_eq : (x : ℝ) = (a₁ : ℝ) * (a₂ : ℝ) * (N : ℝ) := by
    dsimp [x]
    push_cast
    ring
  let f₁ : ℕ × ℕ := (a₂ * (N - M), a₁ * M)
  let f₂ : ℕ × ℕ := (a₂ * (N - M + 1), a₁ * (M - 1))
  have hf₁_mem : f₁ ∈ pairFactorizations a₁ a₂ x := by
    rw [mem_pairFactorizations_iff]
    dsimp [f₁, x]
    zify [hM_lt_N.le]
    ring
  have hf₂_mem : f₂ ∈ pairFactorizations a₁ a₂ x := by
    rw [mem_pairFactorizations_iff]
    dsimp [f₂, x]
    zify [hM_lt_N.le, hM_pos]
    ring
  have hx_mem_S : x ∈ twoGenSemigroup a₁ a₂ :=
    mem_twoGenSemigroup_iff.mpr ⟨f₁.1, f₁.2, hf₁_mem⟩
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  let r' : ℝ := ((M - 1 : ℕ) : ℝ) / (N : ℝ)
  have hr'_eq : r' = p_val - 1 / (N : ℝ) := by
    dsimp [r']
    rw [Nat.cast_sub hM_pos, sub_div, hp_MN, Nat.cast_one]
  have hf₁_norm : pairLpNorm (ENNReal.ofReal t) (f₁.1 : ℝ) (f₁.2 : ℝ) = (x : ℝ) * g p_val := by
    have hmn_r : (f₁.1 : ℝ) * (a₁ : ℝ) + (f₁.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hf₁_mem
    have hr1 : (f₁.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) = p_val := by
      dsimp [f₁]
      rw [hx_eq, ← hp_MN]
      push_cast
      field_simp [hprod_pos.ne', hN_r.ne']
    rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hr1]
  have hf₂_norm : pairLpNorm (ENNReal.ofReal t) (f₂.1 : ℝ) (f₂.2 : ℝ) = (x : ℝ) * g r' := by
    have hmn_r : (f₂.1 : ℝ) * (a₁ : ℝ) + (f₂.2 : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hf₂_mem
    have hr2 : (f₂.2 : ℝ) * (a₂ : ℝ) / (x : ℝ) = r' := by
      dsimp [f₂, r']
      rw [hx_eq]
      push_cast
      field_simp [hprod_pos.ne', hN_r.ne']
    rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hr2]
  have h1N_lt : 1 / (N : ℝ) < p_val / 2 := by
    have hs_gt1 : 2 / (p_val * (N₀ : ℝ)) < (s : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_trans hs₀_gt (by exact_mod_cast hs_gt_s₀))
    have hNp : 2 < (N : ℝ) * p_val := by
      have h1 := (div_lt_iff₀ (mul_pos hp_pos (Nat.cast_pos.mpr hN₀_pos))).mp hs_gt1
      have heq_s : (s : ℝ) * (p_val * (N₀ : ℝ)) = (N : ℝ) * p_val := by
        dsimp [N]
        push_cast
        ring
      linarith
    rw [div_lt_div_iff₀ hN_r two_pos]
    linarith
  have hp_uv : p_val ∈ Icc u v := ⟨by linarith [show u = p_val / 2 from rfl], hp_lt_r0.le⟩
  have hr'_uv : r' ∈ Icc u v := by
    rw [hr'_eq]
    refine ⟨?_, ?_⟩
    · dsimp [u]
      linarith
    · dsimp [v]
      linarith [div_pos one_pos hN_r]
  have hr'_lt_p : r' < p_val := by
    rw [hr'_eq]
    linarith [div_pos one_pos hN_r]
  have hg_lt : g p_val < g r' := by
    have h1 : r' ∈ Icc 0 (rMin a₁ a₂ t) :=
      ⟨by linarith [hr'_uv.1, hp_pos], le_trans (lt_trans hr'_lt_p hp_lt_r0).le hr₀_rm.2.le⟩
    have h2 : p_val ∈ Icc 0 (rMin a₁ a₂ t) :=
      ⟨hp_pos.le, le_trans hp_lt_r0.le hr₀_rm.2.le⟩
    exact hanti h1 h2 hr'_lt_p
  let l₁ : ℝ := pairLpNorm (ENNReal.ofReal t) (f₁.1 : ℝ) (f₁.2 : ℝ)
  let l₂ : ℝ := pairLpNorm (ENNReal.ofReal t) (f₂.1 : ℝ) (f₂.2 : ℝ)
  have hl_lt : l₁ < l₂ := by
    dsimp [l₁, l₂]
    rw [hf₁_norm, hf₂_norm]
    exact mul_lt_mul_of_pos_left hg_lt hx_pos
  have hconsec : ∀ l ∈ pairLengthSet (ENNReal.ofReal t) a₁ a₂ x, l ≤ l₁ ∨ l₂ ≤ l := by
    rintro l ⟨⟨m, n⟩, hmn, rfl⟩
    obtain ⟨w, rfl⟩ := dvd_snd_of_mem_pairFactorizations_mul hcop hmn
    have hmn_r : (m : ℝ) * (a₁ : ℝ) + ((a₁ * w : ℕ) : ℝ) * (a₂ : ℝ) = (x : ℝ) := by
      exact_mod_cast hmn
    let rw_val : ℝ := (w : ℝ) / (N : ℝ)
    have hrw_eq : ((a₁ * w : ℕ) : ℝ) * (a₂ : ℝ) / (x : ℝ) = rw_val := by
      dsimp [rw_val]
      rw [hx_eq]
      push_cast
      field_simp [hprod_pos.ne', hN_r.ne']
    have hrw_icc : rw_val ∈ Icc (0 : ℝ) 1 := by
      rw [← hrw_eq]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hx_pos]
      exact le_trans (le_add_of_nonneg_left (by positivity)) hmn_r.le
    have hnorm_w : pairLpNorm (ENNReal.ofReal t) (m : ℝ) ((a₁ * w : ℕ) : ℝ) =
        (x : ℝ) * g rw_val := by
      rw [pairLpNorm_eq_mul_muAt ha₁_pos ha₂_pos ht_enn hx_pos hmn_r, hrw_eq]
    dsimp only [l₁, l₂]
    rw [hnorm_w, hf₁_norm, hf₂_norm]
    by_contra! hbtwn
    have hg_gt_p : g p_val < g rw_val := lt_of_mul_lt_mul_left hbtwn.1 hx_pos.le
    have hg_lt_r' : g rw_val < g r' := lt_of_mul_lt_mul_left hbtwn.2 hx_pos.le
    have hg_p_gt_r0 : 1 / (a₂ : ℝ) < g p_val := by
      rw [← hr₀_val]
      exact hanti ⟨hp_pos.le, le_trans hp_lt_r0.le hr₀_rm.2.le⟩ ⟨hr₀_0.le, hr₀_rm.2.le⟩ hp_lt_r0
    have hg_r'_le_a1 : g r' ≤ 1 / (a₁ : ℝ) := by
      rw [← (muprops_endpoints ha₁_pos ha ht_enn).1]
      exact hanti.antitoneOn ⟨le_rfl, hrm_ioo.1.le⟩
        ⟨by linarith [hr'_uv.1, hp_pos], le_trans (lt_trans hr'_lt_p hp_lt_r0).le hr₀_rm.2.le⟩
        (by linarith [hr'_uv.1, hp_pos])
    obtain ⟨rl_p, _, hrl_p_set, hrl_p_iff⟩ :=
      lemma_3_r0 ha₁_pos ha ht ⟨hg_p_gt_r0, le_trans hg_lt.le hg_r'_le_a1⟩
    have hp_eq_rl : p_val = rl_p := by
      have hmem : p_val ∈ {r ∈ Icc (0 : ℝ) 1 | g r = g p_val} :=
        ⟨⟨hp_pos.le, le_trans hp_lt_r0.le hr₀_1.le⟩, rfl⟩
      rwa [hrl_p_set, mem_singleton_iff] at hmem
    have hrw_lt_p : rw_val < p_val := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq_pw | hgt
      · rw [heq_pw] at hg_gt_p
        exact lt_irrefl _ hg_gt_p
      · have hlt_g := (hrl_p_iff rw_val hrw_icc).mpr (hp_eq_rl ▸ hgt)
        linarith
    obtain ⟨rl_r', _, hrl_r'_set, hrl_r'_iff⟩ :=
      lemma_3_r0 ha₁_pos ha ht ⟨lt_trans hg_p_gt_r0 hg_lt, hg_r'_le_a1⟩
    have hr'_eq_rl : r' = rl_r' := by
      have hmem : r' ∈ {r ∈ Icc (0 : ℝ) 1 | g r = g r'} :=
        ⟨⟨by linarith [hr'_uv.1, hp_pos], le_trans (lt_trans hr'_lt_p hp_lt_r0).le hr₀_1.le⟩, rfl⟩
      rwa [hrl_r'_set, mem_singleton_iff] at hmem
    have hr'_lt_rw : r' < rw_val := hr'_eq_rl ▸ (hrl_r'_iff rw_val hrw_icc).mp hg_lt_r'
    have hw_gt : M - 1 < w := by
      dsimp [r', rw_val] at hr'_lt_rw
      have hlt_r : ((M - 1 : ℕ) : ℝ) < (w : ℝ) := (div_lt_div_iff_of_pos_right hN_r).mp hr'_lt_rw
      exact_mod_cast hlt_r
    have hw_lt : w < M := by
      rw [← hp_MN] at hrw_lt_p
      dsimp [rw_val] at hrw_lt_p
      have hlt_r : (w : ℝ) < (M : ℝ) := (div_lt_div_iff_of_pos_right hN_r).mp hrw_lt_p
      exact_mod_cast hlt_r
    omega
  have hgap_mem : l₂ - l₁ ∈ pairDeltaSet (ENNReal.ofReal t) a₁ a₂ := by
    rw [mem_pairDeltaSet_iff]
    refine ⟨x, hx_mem_S, ?_⟩
    exact ⟨l₁, ⟨f₁, hf₁_mem, rfl⟩, l₂, ⟨f₂, hf₂_mem, rfl⟩, hl_lt, hconsec, rfl⟩
  refine ⟨l₂ - l₁, hgap_mem, ?_⟩
  rw [Real.dist_eq]
  have hquad := hquad_mu p_val hp_uv r' hr'_uv
  have hquad_x : |(l₂ - l₁) - (-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val)| < ε / 2 := by
    dsimp [l₁, l₂]
    rw [hf₁_norm, hf₂_norm]
    have hdiff_r : r' - p_val = -1 / (N : ℝ) := by
      rw [hr'_eq]
      ring
    have hid : ((x : ℝ) * g r' - (x : ℝ) * g p_val) - (-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val) =
        -(x : ℝ) * (g p_val + (r' - p_val) * g' p_val - g r') := by
      dsimp [g']
      rw [hdiff_r, hx_eq]
      field_simp [hN_r.ne']
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos hx_pos]
    have hle1 : (x : ℝ) * |g p_val + (r' - p_val) * g' p_val - g r'| ≤
        (x : ℝ) * (k_t / 2 * (r' - p_val) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hx_pos.le
    have hrhs_eq : (x : ℝ) * (k_t / 2 * (r' - p_val) ^ 2) =
        k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (2 * (N : ℝ)) := by
      rw [hdiff_r, hx_eq]
      field_simp [hN_r.ne']
    have hs_gt2 : k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (ε * (N₀ : ℝ)) < (s : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_trans hs₀_gt (by exact_mod_cast hs_gt_s₀))
    have hlt_eps : k_t * ((a₁ : ℝ) * (a₂ : ℝ)) / (2 * (N : ℝ)) < ε / 2 := by
      have h1 := (div_lt_iff₀ (mul_pos hε (Nat.cast_pos.mpr hN₀_pos))).mp hs_gt2
      have hN_cast : (N : ℝ) = (s : ℝ) * (N₀ : ℝ) := by
        dsimp [N]
        push_cast
        rfl
      rw [div_lt_div_iff₀ (by positivity) two_pos, hN_cast]
      linarith
    linarith
  have hlin_err : |(-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val) - d| < ε / 2 := by
    have hid : (-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val) - d =
        -((a₁ : ℝ) * (a₂ : ℝ)) * (g' p_val - (-d / ((a₁ : ℝ) * (a₂ : ℝ)))) := by
      field_simp [hprod_pos.ne']
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos hprod_pos]
    have hmul := mul_lt_mul_of_pos_left hg'_p_approx hprod_pos
    have hcancel : (a₁ : ℝ) * (a₂ : ℝ) * (ε / (2 * ((a₁ : ℝ) * (a₂ : ℝ)))) = ε / 2 := by
      field_simp [hprod_pos.ne']
    linarith
  have htri : |d - (l₂ - l₁)| ≤
      |(l₂ - l₁) - (-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val)| +
        |(-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val) - d| := by
    rw [abs_sub_comm]
    exact abs_sub_le (l₂ - l₁) (-(a₁ : ℝ) * (a₂ : ℝ) * g' p_val) d
  linarith

end Papers.arxiv_2404_02310
