module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v2), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_14064.InflatedArgmaxProperties
public import Papers.arxiv_2405_14064.ProjectionAndCutoff
public import Papers.arxiv_2405_14064.StabilityFramework

/-!
# $\varepsilon$-Compatibility, Singleton Optimality, and Fixed-Margin Comparison

Formalizes the $\varepsilon$-compatibility, singleton optimality, and fixed-margin comparison
theorems for the inflated argmax from Soloff, Barber, and Willett (`arXiv:2405.14064v2`).

## Main declarations

- `vector_sum_lemma`: quadratic lower bound on
  $\|x + y + r \mathbf{1}_k\|^2 + \|x' + y' + r' \mathbf{1}_{k'}\|^2$ under tail-mass and
  threshold sum constraints.
- `inflatedArgmax_inter_nonempty_of_dist_lt`, `isEpsCompatible_inflatedArgmax`:
  $\varepsilon$-compatibility of $\argmax^\varepsilon$ on $\mathbb{R}^L$ (`L ≥ 1`) and on
  `Convexity.StdSimplex ℝ (Fin L)`.
- `mem_marginRegion_iff_inflatedArgmax_eq_singleton`, `inflatedArgmax_eq_singleton_of_singleton`:
  singleton characterization $\argmax^\varepsilon(w) = \{j\} \iff w \in R_j^\varepsilon$ and
  singleton optimality among $\varepsilon$-compatible, permutation-invariant selection rules
  containing $\argmax$.
- `fixedMarginRule_inter_nonempty_of_dist_lt`, `isEpsCompatible_fixedMarginRule`,
  `inflatedArgmax_subset_fixedMarginRule`, `inflatedArgmax_eq_fixedMarginRule_fin_two`,
  `exists_strictSubset_fixedMarginRule_fin_three`, `reuleaux_center_inflatedArgmax_eq_univ`:
  $\varepsilon$-compatibility and comparison of $s_{\mathrm{margin}}^\varepsilon$ with
  $\argmax^\varepsilon$ (general inclusion, $L = 2$ equality, $L = 3$ strict inclusion on
  $\Delta_2$, and Reuleaux center geometry).

## Source correspondence

Source: `arXiv:2405.14064v2` (`src/body.tex`, `src/appendix.tex`).

- Lemma 14 (`lem:vector_sum_lemma`, Appendix A.1 & A.6.1): `vector_sum_lemma`.
- Theorem 9 (`thm:multiclass-consistency`, Section 3.2.1 & Appendix A.1):
  `inflatedArgmax_inter_nonempty_of_dist_lt`,
  `isEpsCompatible_inflatedArgmax`, `reuleaux_center_inflatedArgmax_eq_univ`.
- Lemma 15 (`lem:singleton`, Appendix A.4 & A.6.2):
  `mem_marginRegion_iff_inflatedArgmax_eq_singleton`.
- Proposition 12 (`prop:optimality`, Section 3.2.2 & Appendix A.4):
  `inflatedArgmax_eq_singleton_of_singleton`.
- Proposition 19 (`prop:s_margin_compatible`, Appendix D.1 & D.3.1):
  `fixedMarginRule_inter_nonempty_of_dist_lt`, `isEpsCompatible_fixedMarginRule`.
- Proposition 20 (`prop:s_margin_subset`, Appendix D.1 & D.3.2):
  `inflatedArgmax_subset_fixedMarginRule`, `inflatedArgmax_eq_fixedMarginRule_fin_two`,
  `exists_strictSubset_fixedMarginRule_fin_three`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2405_14064

section VectorSumLemma

private lemma sum_sq_le_sq_sum_aux {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∑ i ∈ s, (u i) ^ 2 ≤ (∑ i ∈ s, u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ih' := ih hus
      nlinarith

private lemma quadratic_posPart_lower {k : ℕ} [NeZero k] (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : ℝ) (hmax : ∃ i₀ : Fin k, 0 ≤ x i₀ + s) :
    ∑ i : Fin k, (x i) ^ 2 + 2 * s * ∑ i : Fin k, x i + s ^ 2 ≤
      ∑ i : Fin k, (max (x i + s) 0) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hmax
  have hterm : ∀ i : Fin k,
      (x i + s) ^ 2 ≤ (max (x i + s) 0) ^ 2 + (if i = i₀ then 0 else s ^ 2) := by
    intro i
    split_ifs with hii₀
    · subst hii₀
      rw [max_eq_left hi₀, add_zero]
    · rcases le_total 0 (x i + s) with hpos | hneg
      · rw [max_eq_left hpos]
        linarith [sq_nonneg s]
      · rw [max_eq_right hneg, zero_pow (by norm_num), zero_add]
        have h1 : 0 ≤ -(x i + s) := by linarith
        have h2 : -(x i + s) ≤ -s := by linarith [hx i]
        have hsq : (-(x i + s)) ^ 2 ≤ (-s) ^ 2 :=
          (sq_le_sq₀ h1 (by linarith)).mpr h2
        simpa only [neg_sq] using hsq
  have hsum_le : ∑ i : Fin k, (x i + s) ^ 2 ≤
      ∑ i : Fin k, ((max (x i + s) 0) ^ 2 + (if i = i₀ then 0 else s ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hcard_erase : (Finset.univ.erase i₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hsum_if : ∑ i : Fin k, (if i = i₀ then (0 : ℝ) else s ^ 2) =
      ((k : ℝ) - 1) * s ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then (0 : ℝ) else s ^ 2) =
        ∑ _i ∈ Finset.univ.erase i₀, s ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hne]
    have hk1 : 1 ≤ k := NeZero.pos k
    rw [hcongr, Finset.sum_const, hcard_erase, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
  have hexp : ∑ i : Fin k, (x i + s) ^ 2 =
      ∑ i : Fin k, (x i) ^ 2 + 2 * s * ∑ i : Fin k, x i + (k : ℝ) * s ^ 2 := by
    have h1 : ∀ i : Fin k, (x i + s) ^ 2 = (x i) ^ 2 + 2 * s * x i + s ^ 2 := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hsum_if, hexp] at hsum_le
  linarith

/-- For integers $k, k' \ge 1$, $\varepsilon > 0$, nonnegative vectors
$x, y \in \mathbb{R}^k_{\ge 0}$ and $x', y' \in \mathbb{R}^{k'}_{\ge 0}$, and scalars
$r, r' \in \mathbb{R}$ satisfying
$(x^\top \mathbf{1}_k)^2 + \|x\|^2 = (x'^\top \mathbf{1}_{k'})^2 + \|x'\|^2 = \varepsilon^2$ and
$x^\top \mathbf{1}_k + x'^\top \mathbf{1}_{k'} = r + r' + \varepsilon \sqrt{2}$, we have
$\|x + y + r \mathbf{1}_k\|^2 + \|x' + y' + r' \mathbf{1}_{k'}\|^2 \ge \varepsilon^2$. -/
theorem vector_sum_lemma {k k' : ℕ} [NeZero k] [NeZero k'] {ε : ℝ} (hε : 0 < ε)
    {x y : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {x' y' : Fin k' → ℝ} (hx' : ∀ i, 0 ≤ x' i) (hy' : ∀ i, 0 ≤ y' i)
    {r r' : ℝ}
    (hx_norm : (∑ i : Fin k, x i) ^ 2 + ∑ i : Fin k, (x i) ^ 2 = ε ^ 2)
    (hx'_norm : (∑ i : Fin k', x' i) ^ 2 + ∑ i : Fin k', (x' i) ^ 2 = ε ^ 2)
    (hr_sum : ∑ i : Fin k, x i + ∑ i : Fin k', x' i = r + r' + ε * Real.sqrt 2) :
    ε ^ 2 ≤ ∑ i : Fin k, (x i + y i + r) ^ 2 + ∑ i : Fin k', (x' i + y' i + r') ^ 2 := by
  have hpos_sq : ∀ a b : ℝ, 0 ≤ b → (max (a + r) 0) ^ 2 ≤ (a + b + r) ^ 2 := by
    intro a b hb
    rcases le_total 0 (a + r) with hpos | hneg
    · rw [max_eq_left hpos]
      exact (sq_le_sq₀ hpos (by linarith)).mpr (by linarith)
    · rw [max_eq_right hneg, zero_pow (by norm_num)]
      exact sq_nonneg _
  have hdrop_y : ∑ i : Fin k, (max (x i + r) 0) ^ 2 ≤ ∑ i : Fin k, (x i + y i + r) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hpos_sq (x i) (y i) (hy i)
  have hdrop_y' : ∑ i : Fin k', (max (x' i + r') 0) ^ 2 ≤
      ∑ i : Fin k', (x' i + y' i + r') ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_total 0 (x' i + r') with hpos | hneg
    · rw [max_eq_left hpos]
      exact (sq_le_sq₀ hpos (by linarith [hy' i])).mpr (by linarith [hy' i])
    · rw [max_eq_right hneg, zero_pow (by norm_num)]
      exact sq_nonneg _
  let z : ℝ := ∑ i : Fin k, x i
  let z' : ℝ := ∑ i : Fin k', x' i
  have hz0 : 0 ≤ z := Finset.sum_nonneg fun i _ ↦ hx i
  have hz'0 : 0 ≤ z' := Finset.sum_nonneg fun i _ ↦ hx' i
  have hz_bound : ε / Real.sqrt 2 ≤ z := by
    have hsq : ∑ i : Fin k, (x i) ^ 2 ≤ z ^ 2 :=
      sum_sq_le_sq_sum_aux Finset.univ x fun i _ ↦ hx i
    have h2 : (ε / Real.sqrt 2) ^ 2 ≤ z ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (div_nonneg hε.le (by positivity)) hz0).mp h2
  have hz'_bound : ε / Real.sqrt 2 ≤ z' := by
    have hsq : ∑ i : Fin k', (x' i) ^ 2 ≤ (z') ^ 2 :=
      sum_sq_le_sq_sum_aux Finset.univ x' fun i _ ↦ hx' i
    have h2 : (ε / Real.sqrt 2) ^ 2 ≤ (z') ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (div_nonneg hε.le (by positivity)) hz'0).mp h2
  let rbar : ℝ := (r + r') / 2
  let Δ0 : ℝ := (-r + r') / 2
  have hrbar_nonneg : 0 ≤ rbar := by
    have hsqrt_id : ε * Real.sqrt 2 = ε / Real.sqrt 2 + ε / Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    have hsum_nonneg : 0 ≤ r + r' := by
      change z + z' = r + r' + ε * Real.sqrt 2 at hr_sum
      linarith
    dsimp [rbar]
    linarith
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨imax', _, himax'⟩ := Finset.exists_max_image Finset.univ x' Finset.univ_nonempty
  let M1 : ℝ := x imax + rbar
  let M2 : ℝ := x' imax' + rbar
  have hM12 : -M2 ≤ M1 := by
    have h1 : 0 ≤ x imax := hx imax
    have h2 : 0 ≤ x' imax' := hx' imax'
    dsimp [M1, M2]
    linarith
  let Δ : ℝ := min (max Δ0 (-M2)) M1
  have hΔ_lo : -M2 ≤ Δ := le_min (le_max_right Δ0 (-M2)) hM12
  have hΔ_hi : Δ ≤ M1 := min_le_right _ _
  have hclamp1 : ∀ i : Fin k, max (x i + (rbar - Δ)) 0 ≤ max (x i + r) 0 := by
    intro i
    rcases le_total Δ0 M1 with hle | hlt
    · have hΔ_ge : Δ0 ≤ Δ := le_min (le_max_left Δ0 (-M2)) hle
      have hr_eq : rbar - Δ0 = r := by dsimp [rbar, Δ0]; ring
      exact max_le_max_right 0 (by linarith)
    · have hΔ_eq : Δ = M1 := min_eq_right (le_trans hlt (le_max_left Δ0 (-M2)))
      have hxi : x i + (rbar - Δ) ≤ 0 := by
        have hmax_i := himax i (Finset.mem_univ i)
        dsimp [M1] at hΔ_eq
        linarith
      rw [max_eq_right hxi]
      exact le_max_right _ _
  have hclamp2 : ∀ i : Fin k', max (x' i + (rbar + Δ)) 0 ≤ max (x' i + r') 0 := by
    intro i
    rcases le_total (-M2) Δ0 with hle | hlt
    · have hΔ_le : Δ ≤ Δ0 := le_trans (min_le_left _ _) (max_eq_left hle).le
      have hr'_eq : rbar + Δ0 = r' := by dsimp [rbar, Δ0]; ring
      exact max_le_max_right 0 (by linarith)
    · have hΔ_eq : Δ = -M2 := by
        have hmax_eq : max Δ0 (-M2) = -M2 := max_eq_right hlt
        change min (max Δ0 (-M2)) M1 = -M2
        rw [hmax_eq]
        exact min_eq_left hM12
      have hxi : x' i + (rbar + Δ) ≤ 0 := by
        have hmax_i := himax' i (Finset.mem_univ i)
        dsimp [M2] at hΔ_eq
        linarith
      rw [max_eq_right hxi]
      exact le_max_right _ _
  have hf_clamp : ∑ i : Fin k, (max (x i + (rbar - Δ)) 0) ^ 2 +
      ∑ i : Fin k', (max (x' i + (rbar + Δ)) 0) ^ 2 ≤
      ∑ i : Fin k, (max (x i + r) 0) ^ 2 + ∑ i : Fin k', (max (x' i + r') 0) ^ 2 := by
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
    · exact (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr (hclamp1 i)
    · exact (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr (hclamp2 i)
  have hq1 : ∑ i : Fin k, (x i) ^ 2 + 2 * (rbar - Δ) * z + (rbar - Δ) ^ 2 ≤
      ∑ i : Fin k, (max (x i + (rbar - Δ)) 0) ^ 2 :=
    quadratic_posPart_lower x hx (rbar - Δ) ⟨imax, by dsimp [M1] at hΔ_hi; linarith⟩
  have hq2 : ∑ i : Fin k', (x' i) ^ 2 + 2 * (rbar + Δ) * z' + (rbar + Δ) ^ 2 ≤
      ∑ i : Fin k', (max (x' i + (rbar + Δ)) 0) ^ 2 :=
    quadratic_posPart_lower x' hx' (rbar + Δ) ⟨imax', by dsimp [M2] at hΔ_lo; linarith⟩
  have h2rbar : 2 * rbar = z + z' - ε * Real.sqrt 2 := by
    dsimp [rbar, z, z']
    linarith
  have hsqrt2_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hid : (ε ^ 2 - z ^ 2) + 2 * (rbar - Δ) * z + (rbar - Δ) ^ 2 +
      ((ε ^ 2 - (z') ^ 2) + 2 * (rbar + Δ) * z' + (rbar + Δ) ^ 2) =
      ε ^ 2 + 4 * (z - ε / Real.sqrt 2) * (z' - ε / Real.sqrt 2) +
        2 * (Δ - (z - z') / 2) ^ 2 := by
    have hrbar_eq : rbar = (z + z' - ε * Real.sqrt 2) / 2 := by linarith
    rw [hrbar_eq, div_eq_mul_inv ε (Real.sqrt 2), hsqrt2_inv]
    ring_nf
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsqrt2_sq]
    ring
  have hnonneg1 : 0 ≤ 4 * (z - ε / Real.sqrt 2) * (z' - ε / Real.sqrt 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz_bound)) (sub_nonneg.mpr hz'_bound)
  have hnonneg2 : 0 ≤ 2 * (Δ - (z - z') / 2) ^ 2 := by positivity
  have hx_sq_eq : ∑ i : Fin k, (x i) ^ 2 = ε ^ 2 - z ^ 2 := by
    change z ^ 2 + ∑ i : Fin k, (x i) ^ 2 = ε ^ 2 at hx_norm
    linarith
  have hx'_sq_eq : ∑ i : Fin k', (x' i) ^ 2 = ε ^ 2 - (z') ^ 2 := by
    change (z') ^ 2 + ∑ i : Fin k', (x' i) ^ 2 = ε ^ 2 at hx'_norm
    linarith
  calc
    ε ^ 2
      ≤ ε ^ 2 + 4 * (z - ε / Real.sqrt 2) * (z' - ε / Real.sqrt 2) +
          2 * (Δ - (z - z') / 2) ^ 2 := by linarith
    _ = (ε ^ 2 - z ^ 2) + 2 * (rbar - Δ) * z + (rbar - Δ) ^ 2 +
          ((ε ^ 2 - (z') ^ 2) + 2 * (rbar + Δ) * z' + (rbar + Δ) ^ 2) := hid.symm
    _ = (∑ i : Fin k, (x i) ^ 2 + 2 * (rbar - Δ) * z + (rbar - Δ) ^ 2) +
          (∑ i : Fin k', (x' i) ^ 2 + 2 * (rbar + Δ) * z' + (rbar + Δ) ^ 2) := by
        rw [hx_sq_eq, hx'_sq_eq]
    _ ≤ ∑ i : Fin k, (max (x i + (rbar - Δ)) 0) ^ 2 +
          ∑ i : Fin k', (max (x' i + (rbar + Δ)) 0) ^ 2 := add_le_add hq1 hq2
    _ ≤ ∑ i : Fin k, (max (x i + r) 0) ^ 2 +
          ∑ i : Fin k', (max (x' i + r') 0) ^ 2 := hf_clamp
    _ ≤ ∑ i : Fin k, (x i + y i + r) ^ 2 +
          ∑ i : Fin k', (x' i + y' i + r') ^ 2 := add_le_add hdrop_y hdrop_y'

end VectorSumLemma

/-! ### $\varepsilon$-Compatibility of the Inflated Argmax (Theorem 9) -/

section MulticlassConsistency

/-- For any $L \ge 1$, $\varepsilon > 0$, and $v, w \in \mathbb{R}^L$, if $\|v - w\| < \varepsilon$,
then $\argmax^\varepsilon(v) \cap \argmax^\varepsilon(w) \neq \varnothing$. -/
theorem inflatedArgmax_inter_nonempty_of_dist_lt {L : ℕ} [NeZero L] {ε : ℝ} (hε : 0 < ε)
    {v w : EuclideanSpace ℝ (Fin L)} (hvw : dist v w < ε) :
    (inflatedArgmax ε v ∩ inflatedArgmax ε w).Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  let c := inflationCutoff ε v
  let c' := inflationCutoff ε w
  let t := inflationThreshold ε v
  let t' := inflationThreshold ε w
  let B : Finset (Fin L) := Finset.univ.filter fun j ↦ c < v j
  let B' : Finset (Fin L) := Finset.univ.filter fun j ↦ c' < w j
  have hB_sub : ∀ j ∈ B, j ∈ inflatedArgmax ε v := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [mem_inflatedArgmax_iff_threshold_lt hε]
    exact lt_of_le_of_lt (inflationThreshold_le_inflationCutoff ε v) hj.2
  have hB'_sub : ∀ j ∈ B', j ∈ inflatedArgmax ε w := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [mem_inflatedArgmax_iff_threshold_lt hε]
    exact lt_of_le_of_lt (inflationThreshold_le_inflationCutoff ε w) hj.2
  have hB_disj : Disjoint B B' := by
    rw [Finset.disjoint_left]
    intro j hjB hjB'
    have hj_inter : j ∈ inflatedArgmax ε v ∩ inflatedArgmax ε w := ⟨hB_sub j hjB, hB'_sub j hjB'⟩
    rw [hEmpty] at hj_inter
    exact hj_inter
  have hB_ne : B.Nonempty := by
    by_contra hB0
    rw [Finset.not_nonempty_iff_eq_empty] at hB0
    have hzero : tailMassFn v c = 0 := by
      rw [tailMassFn_def]
      have h0 : ∀ j : Fin L, max (v j - c) 0 = 0 := fun j ↦ by
        refine max_eq_right (sub_nonpos.mpr ?_)
        by_contra! hgt
        have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        rw [hB0] at hjB
        exact Finset.notMem_empty j hjB
      simp [h0]
    rw [tailMassFn_inflationCutoff] at hzero
    exact hε.ne' (sq_eq_zero_iff.mp hzero)
  have hB'_ne : B'.Nonempty := by
    by_contra hB'0
    rw [Finset.not_nonempty_iff_eq_empty] at hB'0
    have hzero : tailMassFn w c' = 0 := by
      rw [tailMassFn_def]
      have h0 : ∀ j : Fin L, max (w j - c') 0 = 0 := fun j ↦ by
        refine max_eq_right (sub_nonpos.mpr ?_)
        by_contra! hgt
        have hjB' : j ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        rw [hB'0] at hjB'
        exact Finset.notMem_empty j hjB'
      simp [h0]
    rw [tailMassFn_inflationCutoff] at hzero
    exact hε.ne' (sq_eq_zero_iff.mp hzero)
  let eB : Fin B.card ≃ B := (Finset.equivFin B).symm
  let eB' : Fin B'.card ≃ B' := (Finset.equivFin B').symm
  have : NeZero B.card := ⟨Finset.card_pos.mpr hB_ne |>.ne'⟩
  have : NeZero B'.card := ⟨Finset.card_pos.mpr hB'_ne |>.ne'⟩
  let x : Fin B.card → ℝ := fun i ↦ v (eB i).1 - c
  let y : Fin B.card → ℝ := fun i ↦ t' - w (eB i).1
  let x' : Fin B'.card → ℝ := fun i ↦ w (eB' i).1 - c'
  let y' : Fin B'.card → ℝ := fun i ↦ t - v (eB' i).1
  have hx : ∀ i, 0 ≤ x i := fun i ↦ sub_nonneg.mpr (Finset.mem_filter.mp (eB i).2).2.le
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    have hi_v : (eB i).1 ∈ inflatedArgmax ε v := hB_sub _ (eB i).2
    have hi_not_w : (eB i).1 ∉ inflatedArgmax ε w := by
      intro hi_w
      have hmem : (eB i).1 ∈ inflatedArgmax ε v ∩ inflatedArgmax ε w := ⟨hi_v, hi_w⟩
      rw [hEmpty] at hmem
      exact hmem
    rw [mem_inflatedArgmax_iff_threshold_lt hε] at hi_not_w
    exact sub_nonneg.mpr (not_lt.mp hi_not_w)
  have hx' : ∀ i, 0 ≤ x' i := fun i ↦ sub_nonneg.mpr (Finset.mem_filter.mp (eB' i).2).2.le
  have hy' : ∀ i, 0 ≤ y' i := by
    intro i
    have hi_w : (eB' i).1 ∈ inflatedArgmax ε w := hB'_sub _ (eB' i).2
    have hi_not_v : (eB' i).1 ∉ inflatedArgmax ε v := by
      intro hi_v
      have hmem : (eB' i).1 ∈ inflatedArgmax ε v ∩ inflatedArgmax ε w := ⟨hi_v, hi_w⟩
      rw [hEmpty] at hmem
      exact hmem
    rw [mem_inflatedArgmax_iff_threshold_lt hε] at hi_not_v
    exact sub_nonneg.mpr (not_lt.mp hi_not_v)
  have hpos_v : ∀ j : Fin L, max (v j - c) 0 = if j ∈ B then v j - c else 0 := by
    intro j
    split_ifs with hj
    · rw [Finset.mem_filter] at hj
      exact max_eq_left (sub_nonneg.mpr hj.2.le)
    · rw [Finset.mem_filter, not_and, not_lt] at hj
      exact max_eq_right (sub_nonpos.mpr (hj (Finset.mem_univ j)))
  have hpos_w : ∀ j : Fin L, max (w j - c') 0 = if j ∈ B' then w j - c' else 0 := by
    intro j
    split_ifs with hj
    · rw [Finset.mem_filter] at hj
      exact max_eq_left (sub_nonneg.mpr hj.2.le)
    · rw [Finset.mem_filter, not_and, not_lt] at hj
      exact max_eq_right (sub_nonpos.mpr (hj (Finset.mem_univ j)))
  have hsum_x : ∑ i : Fin B.card, x i = ∑ j : Fin L, max (v j - c) 0 := by
    have h1 : ∑ j : Fin L, max (v j - c) 0 = ∑ j ∈ B, (v j - c) := by
      simp only [hpos_v, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_coe_sort B]
    exact Equiv.sum_comp eB fun j : B ↦ v j.1 - c
  have hsum_x_sq : ∑ i : Fin B.card, (x i) ^ 2 = ∑ j : Fin L, (max (v j - c) 0) ^ 2 := by
    have hpos_sq : ∀ j : Fin L, (max (v j - c) 0) ^ 2 = if j ∈ B then (v j - c) ^ 2 else 0 := by
      intro j
      rw [hpos_v j]
      split_ifs <;> simp
    have h1 : ∑ j : Fin L, (max (v j - c) 0) ^ 2 = ∑ j ∈ B, (v j - c) ^ 2 := by
      simp only [hpos_sq, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_coe_sort B]
    exact Equiv.sum_comp eB fun j : B ↦ (v j.1 - c) ^ 2
  have hsum_x' : ∑ i : Fin B'.card, x' i = ∑ j : Fin L, max (w j - c') 0 := by
    have h1 : ∑ j : Fin L, max (w j - c') 0 = ∑ j ∈ B', (w j - c') := by
      simp only [hpos_w, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_coe_sort B']
    exact Equiv.sum_comp eB' fun j : B' ↦ w j.1 - c'
  have hsum_x'_sq : ∑ i : Fin B'.card, (x' i) ^ 2 = ∑ j : Fin L, (max (w j - c') 0) ^ 2 := by
    have hpos_sq : ∀ j : Fin L,
        (max (w j - c') 0) ^ 2 = if j ∈ B' then (w j - c') ^ 2 else 0 := by
      intro j
      rw [hpos_w j]
      split_ifs <;> simp
    have h1 : ∑ j : Fin L, (max (w j - c') 0) ^ 2 = ∑ j ∈ B', (w j - c') ^ 2 := by
      simp only [hpos_sq, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_coe_sort B']
    exact Equiv.sum_comp eB' fun j : B' ↦ (w j.1 - c') ^ 2
  have hx_norm : (∑ i : Fin B.card, x i) ^ 2 + ∑ i : Fin B.card, (x i) ^ 2 = ε ^ 2 := by
    rw [hsum_x, hsum_x_sq]
    exact tailMassFn_inflationCutoff ε v
  have hx'_norm : (∑ i : Fin B'.card, x' i) ^ 2 + ∑ i : Fin B'.card, (x' i) ^ 2 = ε ^ 2 := by
    rw [hsum_x', hsum_x'_sq]
    exact tailMassFn_inflationCutoff ε w
  have hr_sum : ∑ i : Fin B.card, x i + ∑ i : Fin B'.card, x' i =
      (c - t') + (c' - t) + ε * Real.sqrt 2 := by
    rw [hsum_x, hsum_x']
    have ht_eq : t = c + ε / Real.sqrt 2 - ∑ j : Fin L, max (v j - c) 0 := rfl
    have ht'_eq : t' = c' + ε / Real.sqrt 2 - ∑ j : Fin L, max (w j - c') 0 := rfl
    have hsqrt_id : ε / Real.sqrt 2 + ε / Real.sqrt 2 = ε * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    linarith
  have hvec := vector_sum_lemma hε hx hy hx' hy' hx_norm hx'_norm hr_sum
  have hB_dist : ∑ i : Fin B.card, (x i + y i + (c - t')) ^ 2 =
      ∑ j ∈ B, (v j - w j) ^ 2 := by
    have hterm : ∀ i : Fin B.card, (x i + y i + (c - t')) ^ 2 =
        (v (eB i).1 - w (eB i).1) ^ 2 := fun i ↦ by
      dsimp [x, y]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_coe_sort B]
    exact Equiv.sum_comp eB fun j : B ↦ (v j.1 - w j.1) ^ 2
  have hB'_dist : ∑ i : Fin B'.card, (x' i + y' i + (c' - t)) ^ 2 =
      ∑ j ∈ B', (v j - w j) ^ 2 := by
    have hterm : ∀ i : Fin B'.card, (x' i + y' i + (c' - t)) ^ 2 =
        (v (eB' i).1 - w (eB' i).1) ^ 2 := fun i ↦ by
      dsimp [x', y']
      ring
    simp_rw [hterm]
    rw [← Finset.sum_coe_sort B']
    exact Equiv.sum_comp eB' fun j : B' ↦ (v j.1 - w j.1) ^ 2
  have hdist_lower : ∑ j ∈ B, (v j - w j) ^ 2 + ∑ j ∈ B', (v j - w j) ^ 2 ≤ dist v w ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, ← Finset.sum_union hB_disj]
    simp only [Real.dist_eq, sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ sq_nonneg _
  have hdist_lt_sq : dist v w ^ 2 < ε ^ 2 := (sq_lt_sq₀ dist_nonneg hε.le).mpr hvw
  linarith

/-- Viewed as a selection rule on the probability simplex `Convexity.StdSimplex ℝ (Fin L)`,
`inflatedArgmax ε` is $\varepsilon$-compatible for every $\varepsilon > 0$. -/
theorem isEpsCompatible_inflatedArgmax {L : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsEpsCompatible (fun w : Convexity.StdSimplex ℝ (Fin L) ↦
      inflatedArgmax ε (simplexToEuclidean w)) ε := by
  rw [isEpsCompatible_def]
  intro v w hvw
  cases L with
  | zero =>
      have htot := v.total_of_fintype
      simp at htot
  | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      exact inflatedArgmax_inter_nonempty_of_dist_lt hε hvw

end MulticlassConsistency

/-! ### Singleton Characterization and Optimality (Lemma 15 & Proposition 12) -/

section SingletonAndOptimality

/-- For any $\varepsilon > 0$, $w \in \mathbb{R}^L$, and $j \in \mathrm{Fin}\, L$,
$w \in R_j^\varepsilon$ if and only if $\argmax^\varepsilon(w) = \{j\}$. -/
theorem mem_marginRegion_iff_inflatedArgmax_eq_singleton {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    w ∈ marginRegion ε j ↔ inflatedArgmax ε w = {j} := by
  have : NeZero L := ⟨(Fin.pos j).ne'⟩
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  constructor
  · intro hw
    have hj_max : j ∈ argmaxSet w := by
      rw [mem_argmaxSet_iff]
      intro ℓ
      rcases eq_or_ne ℓ j with rfl | hℓ
      · exact le_rfl
      · linarith [hw ℓ hℓ, div_pos hε hsqrt2]
    have hj_mem : j ∈ inflatedArgmax ε w := argmaxSet_subset_inflatedArgmax hε w hj_max
    let c : ℝ := w j - ε / Real.sqrt 2
    have hterm : ∀ ℓ : Fin L, max (w ℓ - c) 0 = if ℓ = j then ε / Real.sqrt 2 else 0 := by
      intro ℓ
      split_ifs with hℓ
      · subst hℓ
        have h1 : w ℓ - (w ℓ - ε / Real.sqrt 2) = ε / Real.sqrt 2 := by ring
        rw [h1, max_eq_left (div_pos hε hsqrt2).le]
      · exact max_eq_right (sub_nonpos.mpr (by linarith [hw ℓ hℓ]))
    have hc_tail : tailMassFn w c = ε ^ 2 := by
      rw [tailMassFn_def]
      have hterm_sq : ∀ ℓ : Fin L,
          (max (w ℓ - c) 0) ^ 2 = if ℓ = j then (ε / Real.sqrt 2) ^ 2 else 0 := by
        intro ℓ
        rw [hterm ℓ]
        split_ifs <;> simp
      have hs1 : ∑ ℓ : Fin L, max (w ℓ - c) 0 = ε / Real.sqrt 2 := by
        simp [hterm]
      have hs2 : ∑ ℓ : Fin L, (max (w ℓ - c) 0) ^ 2 = (ε / Real.sqrt 2) ^ 2 := by
        simp [hterm_sq]
      rw [hs1, hs2, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hc_eq : inflationCutoff ε w = c := (inflationCutoff_unique hε.ne' w hc_tail).symm
    have ht_eq : inflationThreshold ε w = w j - ε / Real.sqrt 2 := by
      rw [inflationThreshold_def, hc_eq]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [c]
      ring
    ext ℓ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hℓ
      by_contra hne
      rw [mem_inflatedArgmax_iff_threshold_lt hε, ht_eq] at hℓ
      linarith [hw ℓ hne]
    · rintro rfl
      exact hj_mem
  · intro hsing
    have hj_mem : j ∈ inflatedArgmax ε w := by
      rw [hsing]
      exact Set.mem_singleton j
    rw [mem_marginRegion_iff]
    intro ℓ hℓ
    let s : Finset (Fin L) := Finset.univ.erase j
    have hs_ne : s.Nonempty := ⟨ℓ, Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ ℓ⟩⟩
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image s w hs_ne
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
    have hwk_le_wj : w k ≤ w j := by
      by_contra! hjk
      have hk_in : k ∈ inflatedArgmax ε w := mem_inflatedArgmax_of_le hε hjk.le hj_mem
      rw [hsing, Set.mem_singleton_iff] at hk_in
      exact hkj hk_in
    let v : EuclideanSpace ℝ (Fin L) :=
      WithLp.toLp 2 fun m ↦ if m = j then w k else if m = k then w k + ε / Real.sqrt 2 else w m
    have hv_mem : v ∈ marginRegion ε k := by
      rw [mem_marginRegion_iff]
      intro m hmk
      have hvk : v k = w k + ε / Real.sqrt 2 := by simp [v, hkj]
      rcases eq_or_ne m j with rfl | hmj
      · have hvj : v m = w k := by simp [v]
        linarith
      · have hvm : v m = w m := by simp [v, hmj, hmk]
        have hm_s : m ∈ s := Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩
        linarith [hk_max m hm_s]
    have hk_not : k ∉ inflatedArgmax ε w := by
      rw [hsing, Set.mem_singleton_iff]
      exact hkj
    have hdist_ge : ε ≤ dist w v := by
      by_contra! hlt
      exact hk_not ((mem_inflatedArgmax_iff ε w k).mpr ⟨v, hv_mem, hlt⟩)
    have hdist_sq : dist w v ^ 2 = (w j - w k) ^ 2 + (ε / Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _ hk_mem]
      have hj_term : dist (w j) (v j) ^ 2 = (w j - w k) ^ 2 := by
        have hvj : v j = w k := by simp [v]
        rw [Real.dist_eq, sq_abs, hvj]
      have hk_term : dist (w k) (v k) ^ 2 = (ε / Real.sqrt 2) ^ 2 := by
        have hvk : v k = w k + ε / Real.sqrt 2 := by simp [v, hkj]
        rw [Real.dist_eq, sq_abs, hvk]
        ring
      have hrest : ∑ m ∈ (Finset.univ.erase j).erase k, dist (w m) (v m) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
        have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hvm : v m = w m := by simp [v, hmj, hmk]
        simp [hvm]
      rw [hj_term, hk_term, hrest, add_zero]
    have hdist_sq_ge : ε ^ 2 ≤ dist w v ^ 2 := sq_le_sq₀ hε.le dist_nonneg |>.mpr hdist_ge
    have hdiv2 : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hsq_gap : (ε / Real.sqrt 2) ^ 2 ≤ (w j - w k) ^ 2 := by linarith
    have hgap_k : ε / Real.sqrt 2 ≤ w j - w k :=
      (sq_le_sq₀ (div_nonneg hε.le hsqrt2.le) (sub_nonneg.mpr hwk_le_wj)).mp hsq_gap
    have hℓ_le_k : w ℓ ≤ w k :=
      hk_max ℓ (Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ ℓ⟩)
    linarith

/-- For any selection rule $s : \Delta_{L-1} \to \mathcal{P}([L])$ that is
$\varepsilon$-compatible, permutation invariant, and contains $\argmax$, whenever $s(w) = \{j\}$ is
a singleton, $\argmax^\varepsilon(w) = \{j\}$ as well. -/
theorem inflatedArgmax_eq_singleton_of_singleton {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {s : Convexity.StdSimplex ℝ (Fin L) → Set (Fin L)}
    (hComp : IsEpsCompatible s ε) (hPerm : IsPermInvariantRule s) (hArg : ContainsArgmax s)
    {w : Convexity.StdSimplex ℝ (Fin L)} {j : Fin L} (hs : s w = {j}) :
    inflatedArgmax ε (simplexToEuclidean w) = {j} := by
  have : NeZero L := ⟨(Fin.pos j).ne'⟩
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [← mem_marginRegion_iff_inflatedArgmax_eq_singleton hε, mem_marginRegion_iff]
  intro k hkj
  obtain ⟨m, hm⟩ := argmaxSet_nonempty (simplexToEuclidean w)
  have hm_s : m ∈ s w := (containsArgmax_def s).mp hArg w hm
  rw [hs, Set.mem_singleton_iff] at hm_s
  subst hm_s
  have hwk_le_wj : w.weights k ≤ w.weights m := by
    simpa [mem_argmaxSet_iff] using hm k
  let σ : Equiv.Perm (Fin L) := Equiv.swap m k
  let v : Convexity.StdSimplex ℝ (Fin L) := permuteSimplex σ w
  have hsv : s v = {k} := by
    ext ℓ
    rw [Set.mem_singleton_iff]
    constructor
    · intro hℓ
      have hσℓ : σ ℓ ∈ s w := ((isPermInvariantRule_def s).mp hPerm σ w ℓ).mp hℓ
      rw [hs, Set.mem_singleton_iff] at hσℓ
      have hσk : σ k = m := Equiv.swap_apply_right m k
      exact σ.injective (hσℓ.trans hσk.symm)
    · intro hℓ
      rw [hℓ]
      refine ((isPermInvariantRule_def s).mp hPerm σ w k).mpr ?_
      rw [Equiv.swap_apply_right, hs]
      exact Set.mem_singleton m
  have hdisj : s w ∩ s v = ∅ := by
    rw [hs, hsv]
    ext ℓ
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hℓ1 hℓ2
    exact hkj (hℓ2.symm.trans hℓ1)
  have hdist_ge : ε ≤ dist (simplexToEuclidean w) (simplexToEuclidean v) := by
    by_contra! hlt
    obtain ⟨z, hz⟩ := (isEpsCompatible_def s ε).mp hComp w v hlt
    rw [hdisj] at hz
    exact hz
  have hdist_sq : dist (simplexToEuclidean w) (simplexToEuclidean v) ^ 2 =
      2 * (w.weights m - w.weights k) ^ 2 := by
    have hk_mem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    rw [EuclideanSpace.dist_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase (Finset.univ.erase m) _ hk_mem]
    have hm_term : dist (simplexToEuclidean w m) (simplexToEuclidean v m) ^ 2 =
        (w.weights m - w.weights k) ^ 2 := by
      simp [v, Real.dist_eq, sq_abs, σ]
    have hk_term : dist (simplexToEuclidean w k) (simplexToEuclidean v k) ^ 2 =
        (w.weights m - w.weights k) ^ 2 := by
      simp only [simplexToEuclidean_apply, permuteSimplex_apply, v, σ, Equiv.swap_apply_right,
        Real.dist_eq, sq_abs]
      ring
    have hrest : ∑ ℓ ∈ (Finset.univ.erase m).erase k,
        dist (simplexToEuclidean w ℓ) (simplexToEuclidean v ℓ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hℓk : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
      have hℓm : ℓ ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
      have hσℓ : σ ℓ = ℓ := Equiv.swap_apply_of_ne_of_ne hℓm hℓk
      simp [v, hσℓ]
    rw [hm_term, hk_term, hrest]
    ring
  have hdist_sq_ge : ε ^ 2 ≤ dist (simplexToEuclidean w) (simplexToEuclidean v) ^ 2 :=
    sq_le_sq₀ hε.le dist_nonneg |>.mpr hdist_ge
  have hdiv2 : (ε / Real.sqrt 2) ^ 2 ≤ (w.weights m - w.weights k) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hgap : ε / Real.sqrt 2 ≤ w.weights m - w.weights k :=
    (sq_le_sq₀ (div_nonneg hε.le hsqrt2.le) (sub_nonneg.mpr hwk_le_wj)).mp hdiv2
  simp only [simplexToEuclidean_apply]
  linarith

end SingletonAndOptimality

/-! ### Comparison with the Fixed-Margin Selection Rule (Appendix D.1 & D.3) -/

section FixedMarginComparison

/-- For any $L \ge 1$, $\varepsilon > 0$, and $v, w \in \mathbb{R}^L$, if $\|v - w\| < \varepsilon$,
then $s_{\mathrm{margin}}^\varepsilon(v) \cap s_{\mathrm{margin}}^\varepsilon(w) \neq
\varnothing$. -/
theorem fixedMarginRule_inter_nonempty_of_dist_lt {L : ℕ} [NeZero L] {ε : ℝ} (hε : 0 < ε)
    {v w : EuclideanSpace ℝ (Fin L)} (hvw : dist v w < ε) :
    (fixedMarginRule ε v ∩ fixedMarginRule ε w).Nonempty := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨j, hj⟩ := argmaxSet_nonempty v
  obtain ⟨k, hk⟩ := argmaxSet_nonempty w
  have hj_mem : j ∈ fixedMarginRule ε v := by
    rw [mem_fixedMarginRule_iff]
    intro ℓ
    linarith [hj ℓ, div_pos hε hsqrt2]
  have hk_mem : k ∈ fixedMarginRule ε w := by
    rw [mem_fixedMarginRule_iff]
    intro ℓ
    linarith [hk ℓ, div_pos hε hsqrt2]
  have hj_not : j ∉ fixedMarginRule ε w := by
    intro hjw
    have hmem : j ∈ fixedMarginRule ε v ∩ fixedMarginRule ε w := ⟨hj_mem, hjw⟩
    rw [hEmpty] at hmem
    exact hmem
  have hk_not : k ∉ fixedMarginRule ε v := by
    intro hkv
    have hmem : k ∈ fixedMarginRule ε v ∩ fixedMarginRule ε w := ⟨hkv, hk_mem⟩
    rw [hEmpty] at hmem
    exact hmem
  rw [mem_fixedMarginRule_iff] at hj_not hk_not
  push Not at hj_not hk_not
  obtain ⟨ℓ₁, hℓ₁⟩ := hj_not
  obtain ⟨ℓ₂, hℓ₂⟩ := hk_not
  have hwj : w j ≤ w k - ε / Real.sqrt 2 := le_trans hℓ₁ (sub_le_sub_right (hk ℓ₁) _)
  have hvk : v k ≤ v j - ε / Real.sqrt 2 := le_trans hℓ₂ (sub_le_sub_right (hj ℓ₂) _)
  have hjk : j ≠ k := by
    rintro rfl
    linarith [div_pos hε hsqrt2]
  have h2 : 2 * (ε / Real.sqrt 2) ≤ (v j - w j) + (w k - v k) := by linarith
  have hid : 2 * ((v j - w j) ^ 2 + (v k - w k) ^ 2) =
      ((v j - w j) + (w k - v k)) ^ 2 + ((v j - w j) - (w k - v k)) ^ 2 := by ring
  have hsq_sum : (2 * (ε / Real.sqrt 2)) ^ 2 ≤ ((v j - w j) + (w k - v k)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (le_trans (by positivity) h2)).mpr h2
  have hdiv2 : (2 * (ε / Real.sqrt 2)) ^ 2 = 2 * ε ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have htwo_sq : ε ^ 2 ≤ (v j - w j) ^ 2 + (v k - w k) ^ 2 := by
    have h0 : 0 ≤ ((v j - w j) - (w k - v k)) ^ 2 := sq_nonneg _
    linarith
  have htwo_le : (v j - w j) ^ 2 + (v k - w k) ^ 2 ≤ dist v w ^ 2 := by
    have hjk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [EuclideanSpace.dist_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _ hjk_mem]
    have hnonneg : 0 ≤ ∑ m ∈ (Finset.univ.erase j).erase k, dist (v m) (w m) ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    simp only [Real.dist_eq, sq_abs] at hnonneg ⊢
    linarith
  have hdist_lt_sq : dist v w ^ 2 < ε ^ 2 := (sq_lt_sq₀ dist_nonneg hε.le).mpr hvw
  linarith

/-- For every $\varepsilon > 0$, `fixedMarginRule ε` restricted to the probability simplex
$\Delta_{L-1}$ is $\varepsilon$-compatible. -/
theorem isEpsCompatible_fixedMarginRule {L : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsEpsCompatible (fun w : Convexity.StdSimplex ℝ (Fin L) ↦
      fixedMarginRule ε (simplexToEuclidean w)) ε := by
  rw [isEpsCompatible_def]
  intro v w hvw
  cases L with
  | zero =>
      have htot := v.total_of_fintype
      simp at htot
  | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      exact fixedMarginRule_inter_nonempty_of_dist_lt hε hvw

/-- For any $\varepsilon > 0$ and $w \in \mathbb{R}^L$,
$\argmax^\varepsilon(w) \subseteq s_{\mathrm{margin}}^\varepsilon(w)$. -/
theorem inflatedArgmax_subset_fixedMarginRule {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) :
    inflatedArgmax ε w ⊆ fixedMarginRule ε w := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  intro j hj ℓ
  rw [mem_inflatedArgmax_iff] at hj
  obtain ⟨v, hv_mem, hdist⟩ := hj
  rcases eq_or_ne ℓ j with rfl | hℓj
  · linarith [div_pos hε hsqrt2]
  · have hv_gap : ε / Real.sqrt 2 ≤ v j - v ℓ := by linarith [hv_mem ℓ hℓj]
    have htwo_le : (w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2 ≤ dist w v ^ 2 := by
      have hℓ_mem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
      rw [EuclideanSpace.dist_sq_eq,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _ hℓ_mem]
      have hnonneg : 0 ≤ ∑ m ∈ (Finset.univ.erase j).erase ℓ, dist (w m) (v m) ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ sq_nonneg _
      simp only [Real.dist_eq, sq_abs] at hnonneg ⊢
      linarith
    have hdist_sq : dist w v ^ 2 < ε ^ 2 := (sq_lt_sq₀ dist_nonneg hε.le).mpr hdist
    have habs_sq : (|w j - v j| + |v ℓ - w ℓ|) ^ 2 < 2 * ε ^ 2 := by
      have hid : (|w j - v j| + |v ℓ - w ℓ|) ^ 2 ≤ 2 * ((w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2) := by
        rw [abs_sub_comm (v ℓ) (w ℓ)]
        nlinarith [sq_abs (w j - v j), sq_abs (w ℓ - v ℓ), sq_nonneg (|w j - v j| - |w ℓ - v ℓ|)]
      linarith
    have habs_lt : |w j - v j| + |v ℓ - w ℓ| < Real.sqrt 2 * ε := by
      have h2ε : (Real.sqrt 2 * ε) ^ 2 = 2 * ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [← h2ε] at habs_sq
      exact (sq_lt_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hsqrt2.le hε.le)).mp habs_sq
    have hdiff_id : w j - w ℓ = (v j - v ℓ) + (w j - v j) + (v ℓ - w ℓ) := by ring
    have hlb1 : -|w j - v j| ≤ w j - v j := neg_abs_le _
    have hlb2 : -|v ℓ - w ℓ| ≤ v ℓ - w ℓ := neg_abs_le _
    have hsqrt_id : ε / Real.sqrt 2 - Real.sqrt 2 * ε = -(ε / Real.sqrt 2) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      linarith
    linarith

/-- When $L = 2$ and $\varepsilon > 0$, the inflated argmax and the fixed-margin rule coincide on
all $w \in \mathbb{R}^2$: $\argmax^\varepsilon(w) = s_{\mathrm{margin}}^\varepsilon(w)$. -/
theorem inflatedArgmax_eq_fixedMarginRule_fin_two {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin 2)) :
    inflatedArgmax ε w = fixedMarginRule ε w := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine Set.Subset.antisymm (inflatedArgmax_subset_fixedMarginRule hε w) ?_
  intro j hj
  rw [mem_fixedMarginRule_iff] at hj
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : k ≠ j := by fin_cases j <;> simp [k]
  have hgap : w k - ε / Real.sqrt 2 < w j := hj k
  rcases le_total (w j) (w k) with hjk_le | hkj_le
  · let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun m ↦
        if m = j then (w j + w k) / 2 + ε / (2 * Real.sqrt 2)
        else (w j + w k) / 2 - ε / (2 * Real.sqrt 2)
    have hv_mem : v ∈ marginRegion ε j := by
      rw [mem_marginRegion_iff]
      intro ℓ hℓ
      have hℓk : ℓ = k := by fin_cases j <;> fin_cases ℓ <;> simp_all [k]
      subst hℓk
      have hvj : v j = (w j + w k) / 2 + ε / (2 * Real.sqrt 2) := by simp [v]
      have hvk : v k = (w j + w k) / 2 - ε / (2 * Real.sqrt 2) := by simp [v, hjk]
      rw [hvj, hvk]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hadd : ε / (2 * Real.sqrt 2) + ε / (2 * Real.sqrt 2) = ε / Real.sqrt 2 := by
        field_simp
        linarith
      linarith
    have hdist_sq : dist w v ^ 2 = (ε / 2 + (w k - w j) / Real.sqrt 2) ^ 2 := by
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩
      rw [EuclideanSpace.dist_sq_eq,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) _ hk_mem]
      have herase_empty : (Finset.univ.erase j).erase k = ∅ := by
        fin_cases j <;> decide
      have hvj : v j = (w j + w k) / 2 + ε / (2 * Real.sqrt 2) := by simp [v]
      have hvk : v k = (w j + w k) / 2 - ε / (2 * Real.sqrt 2) := by simp [v, hjk]
      rw [herase_empty, Finset.sum_empty, add_zero, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs,
        hvj, hvk]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [inv_pow, hsq]
      ring
    have hpos : 0 ≤ ε / 2 + (w k - w j) / Real.sqrt 2 :=
      add_nonneg (by linarith) (div_nonneg (sub_nonneg.mpr hjk_le) hsqrt2.le)
    have hlt_eps : ε / 2 + (w k - w j) / Real.sqrt 2 < ε := by
      have hdiv_lt : (w k - w j) / Real.sqrt 2 < ε / 2 := by
        rw [div_lt_iff₀ hsqrt2]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          w k - w j < ε / Real.sqrt 2 := by linarith
          _ = (ε / 2) * Real.sqrt 2 := by field_simp; linarith
      linarith
    have hdist_lt_sq : dist w v ^ 2 < ε ^ 2 := by
      rw [hdist_sq]
      exact sq_lt_sq' (by linarith) hlt_eps
    have hdist_lt : dist w v < ε := (sq_lt_sq₀ dist_nonneg hε.le).mp hdist_lt_sq
    exact (mem_inflatedArgmax_iff ε w j).mpr ⟨v, hv_mem, hdist_lt⟩
  · have hj_max : j ∈ argmaxSet w := by
      rw [mem_argmaxSet_iff]
      intro ℓ
      fin_cases j <;> fin_cases ℓ <;> simp_all [k]
    exact argmaxSet_subset_inflatedArgmax hε w hj_max

/-- For $L = 3$ and $\varepsilon = 2 / 5$, the simplex vector $w = (5/12, 1/6, 5/12) \in \Delta_2$
has $s_{\mathrm{margin}}^\varepsilon(w) = \{0, 1, 2\}$ while $1 \notin \argmax^\varepsilon(w)$,
giving $\argmax^\varepsilon(w) \subsetneq s_{\mathrm{margin}}^\varepsilon(w)$. -/
theorem exists_strictSubset_fixedMarginRule_fin_three :
    ∃ (ε : ℝ) (w : Convexity.StdSimplex ℝ (Fin 3)),
      0 < ε ∧
      inflatedArgmax ε (simplexToEuclidean w) ⊂
        fixedMarginRule ε (simplexToEuclidean w) := by
  let w : Convexity.StdSimplex ℝ (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![5 / 12, 1 / 6, 5 / 12]
      nonneg := fun i ↦ by fin_cases i <;> norm_num
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Fin.sum_univ_three]
        norm_num }
  have hw0 : simplexToEuclidean w 0 = 5 / 12 := by simp [w]
  have hw1 : simplexToEuclidean w 1 = 1 / 6 := by simp [w]
  have hw2 : simplexToEuclidean w 2 = 5 / 12 := by simp [w]
  refine ⟨2 / 5, w, by norm_num, ?_, ?_⟩
  · exact inflatedArgmax_subset_fixedMarginRule (by norm_num) (simplexToEuclidean w)
  · intro hsub
    have h1_fm : (1 : Fin 3) ∈ fixedMarginRule (2 / 5) (simplexToEuclidean w) := by
      rw [mem_fixedMarginRule_iff]
      intro ℓ
      have hsqrt_cmp : (1 : ℝ) / 4 < (2 / 5 : ℝ) / Real.sqrt 2 := by
        have hpos1 : (0 : ℝ) < 1 / 4 := by norm_num
        have hpos2 : (0 : ℝ) < (2 / 5 : ℝ) / Real.sqrt 2 := by positivity
        rw [← sq_lt_sq₀ hpos1.le hpos2.le, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      fin_cases ℓ
      · change simplexToEuclidean w 0 - (2 / 5 : ℝ) / Real.sqrt 2 < simplexToEuclidean w 1
        rw [hw0, hw1]; linarith
      · change simplexToEuclidean w 1 - (2 / 5 : ℝ) / Real.sqrt 2 < simplexToEuclidean w 1
        linarith [show (0 : ℝ) < (2 / 5 : ℝ) / Real.sqrt 2 by positivity]
      · change simplexToEuclidean w 2 - (2 / 5 : ℝ) / Real.sqrt 2 < simplexToEuclidean w 1
        rw [hw1, hw2]; linarith
    have h1_inf : (1 : Fin 3) ∈ inflatedArgmax (2 / 5) (simplexToEuclidean w) := hsub h1_fm
    rw [mem_inflatedArgmax_iff] at h1_inf
    obtain ⟨v, hv_mem, hdist⟩ := h1_inf
    have h10 : v 0 + (2 / 5 : ℝ) / Real.sqrt 2 ≤ v 1 := hv_mem 0 (by decide)
    have h12 : v 2 + (2 / 5 : ℝ) / Real.sqrt 2 ≤ v 1 := hv_mem 2 (by decide)
    let u0 : ℝ := v 0 - 5 / 12
    let u1 : ℝ := v 1 - 1 / 6
    let u2 : ℝ := v 2 - 5 / 12
    have hsum_lin : 1 / 2 + 4 / (5 * Real.sqrt 2) ≤ 2 * u1 - u0 - u2 := by
      have h1 : 1 / 4 + (2 / 5 : ℝ) / Real.sqrt 2 ≤ u1 - u0 := by dsimp [u0, u1]; linarith
      have h2 : 1 / 4 + (2 / 5 : ℝ) / Real.sqrt 2 ≤ u1 - u2 := by dsimp [u1, u2]; linarith
      have hdiv : 2 * ((2 / 5 : ℝ) / Real.sqrt 2) = 4 / (5 * Real.sqrt 2) := by ring
      linarith
    have hcs : (2 * u1 - u0 - u2) ^ 2 ≤ 6 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
      have hid : 6 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) - (2 * u1 - u0 - u2) ^ 2 =
          (u1 + 2 * u0) ^ 2 + (u1 + 2 * u2) ^ 2 + (u0 - u2) ^ 2 := by ring
      linarith [sq_nonneg (u1 + 2 * u0), sq_nonneg (u1 + 2 * u2), sq_nonneg (u0 - u2)]
    have hdist_sq : dist (simplexToEuclidean w) v ^ 2 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, hw0, hw1, hw2]
      simp only [Real.dist_eq, sq_abs, u0, u1, u2]
      ring
    have hdist_lt_sq : dist (simplexToEuclidean w) v ^ 2 < (2 / 5 : ℝ) ^ 2 :=
      (sq_lt_sq₀ dist_nonneg (by norm_num)).mpr hdist
    have hsqrt_lb : 56 / 100 ≤ 4 / (5 * Real.sqrt 2) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (4 * Real.sqrt 2) ^ 2 = 32 := by rw [mul_pow, hsq]; norm_num
      have h2 : (56 / 10 : ℝ) ^ 2 < 32 := by norm_num
      have h3 : (56 / 10 : ℝ) ≤ 4 * Real.sqrt 2 :=
        (sq_le_sq₀ (by norm_num) (by positivity)).mp (by linarith)
      have h4 : 4 / (5 * Real.sqrt 2) = 4 * Real.sqrt 2 / 10 := by
        have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp
        linarith
      linarith
    have hsq_lin : 6 * (2 / 5 : ℝ) ^ 2 < (1 / 2 + 4 / (5 * Real.sqrt 2)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 1 / 2 + 4 / (5 * Real.sqrt 2) := by linarith
      have h2 : (1 : ℝ) ≤ (1 / 2 + 4 / (5 * Real.sqrt 2)) ^ 2 := by
        simpa only [one_pow] using (sq_le_sq₀ (by norm_num) (by linarith)).mpr h1
      have h3 : (6 : ℝ) * (2 / 5 : ℝ) ^ 2 < 1 := by norm_num
      linarith
    have hsq_u : (1 / 2 + 4 / (5 * Real.sqrt 2)) ^ 2 ≤ (2 * u1 - u0 - u2) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hsum_lin
    have hmul : (2 * u1 - u0 - u2) ^ 2 < 6 * (2 / 5 : ℝ) ^ 2 := by linarith
    linarith

/-- At $L = 3$, the uniform centroid $w^* = (1/3, 1/3, 1/3) \in \Delta_2$ has
$\argmax^\varepsilon(w^*) = \{0, 1, 2\}$ for every $\varepsilon > 0$. -/
theorem reuleaux_center_inflatedArgmax_eq_univ {ε : ℝ} (hε : 0 < ε) :
    let w : Convexity.StdSimplex ℝ (Fin 3) :=
      { weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 1 / 3, 1 / 3]
        nonneg := fun i ↦ by fin_cases i <;> norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp [Fin.sum_univ_three]
          norm_num }
    inflatedArgmax ε (simplexToEuclidean w) = Set.univ := by
  intro w
  ext j
  simp only [Set.mem_univ, iff_true]
  refine argmaxSet_subset_inflatedArgmax hε (simplexToEuclidean w) ?_
  rw [mem_argmaxSet_iff]
  intro ℓ
  fin_cases j <;> fin_cases ℓ <;> simp [w]

end FixedMarginComparison

end Papers.arxiv_2405_14064
