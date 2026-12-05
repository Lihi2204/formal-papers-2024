module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.GraphDimension

/-!
# Upper Graph Box-Counting Dimension Bound via Variation Index

This module formalizes Proposition 5.2 from Section 5 of
Gröger and Troscheit (*On continuum real trees of circle maps and their graphs*,
`arXiv:2401.08479`), establishing $\overline{\dim}_{\mathrm{B}} \Gamma(f) \le 2 - 1/I(f)$
both on $[0, 1]$ and on $\mathbb{S}^1$.

## Main declarations

- `Papers.arxiv_2401_08479.intervalVariationIndex`: the $p$-variation index $I_{[0,1]}(f)$
  on $[0, 1]$.
- `Papers.arxiv_2401_08479.upperBoxDim_intervalGraph_le_variationIndex`: Proposition 5.2
  on $[0, 1]$.
- `upperBoxDim_circleGraph_le_variationIndex`: Proposition 5.2 for $f \in C(\mathbb{S}^1,
  \mathbb{R})$.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 5):
  - Proposition 5.2 (`\label{thm:uppergraphbound}`, lines 1245–1251 and proof lines 1253–1277):
    `upperBoxDim_intervalGraph_le_variationIndex`, `upperBoxDim_circleGraph_le_variationIndex`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-- The $p$-variation index $I_{[0,1]}(f) = \sup\{p \ge 1 \mid V^p_{[0,1]}(f) = \infty\}$ of a
real-valued function on $[0, 1]$. -/
noncomputable def intervalVariationIndex (f : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ ePVariationOn p.toReal f (Icc 0 1) = ⊤}

/-- Definitional unfolding of `intervalVariationIndex`. -/
theorem intervalVariationIndex_def (f : ℝ → ℝ) :
    intervalVariationIndex f =
      sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ ePVariationOn p.toReal f (Icc 0 1) = ⊤} := by
  unfold intervalVariationIndex
  rfl

private lemma sum_fin_even_le_range {m : ℕ} (w : ℕ → ℝ≥0∞) :
    (∑ j : Fin m, w (2 * j.1)) ≤ ∑ k ∈ Finset.range (2 * m), w k := by
  calc (∑ j : Fin m, w (2 * j.1))
      = ∑ j ∈ (Finset.univ : Finset (Fin m)), w (2 * j.1) := rfl
    _ = ∑ k ∈ Finset.univ.image (fun j : Fin m ↦ 2 * j.1), w k := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
    _ ≤ ∑ k ∈ Finset.range (2 * m), w k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
          exact Finset.mem_range.mpr (by omega)) (fun _ _ _ ↦ bot_le)

/-- **Proposition 5.2** (`\label{thm:uppergraphbound}`, interval form): for any continuous
$f : [0, 1] \to \mathbb{R}$,
$$\overline{\dim}_{\mathrm{B}} \Gamma(f) \le 2 - \frac{1}{I_{[0,1]}(f)}.$$ -/
theorem upperBoxDim_intervalGraph_le_variationIndex {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Metric.upperBoxDim (intervalGraph f) ≤ 2 - (max 1 (intervalVariationIndex f))⁻¹ := by
  have htb : TotallyBounded (intervalGraph f) := intervalGraph_totallyBounded hf
  have hbox_le_two : Metric.upperBoxDim (intervalGraph f) ≤ 2 := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    let K : ℝ := max M 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine (upperBoxDim_le_of_diamCoveringNumber_le htb zero_le_two
      (by positivity : (0 : ℝ) < 8 * K) fun r hr0 hr1 ↦ ?_).trans_eq (by norm_num)
    let m : ℕ := ⌈1 / r⌉₊
    let n : ℕ := ⌈(2 * K) / r⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
    have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let box : Fin m × Fin n → Set (ℝ × ℝ) := fun ⟨j, l⟩ ↦
      Icc ((j.1 : ℝ) / m) (((j.1 + 1 : ℕ) : ℝ) / m) ×ˢ
        Icc (-K + 2 * K * (l.1 : ℝ) / n) (-K + 2 * K * ((l.1 + 1 : ℕ) : ℝ) / n)
    have hcov : intervalGraph f ⊆ ⋃ idx : Fin m × Fin n, box idx := by
      rintro ⟨x, y⟩ hmem
      obtain ⟨hx, hy⟩ := mem_intervalGraph.mp hmem
      dsimp only at hx hy
      subst hy
      have hfx_bound : |f x| ≤ K := (hM x hx).trans (le_max_left M 1)
      let j_nat : ℕ := min ⌊x * (m : ℝ)⌋₊ (m - 1)
      let l_nat : ℕ := min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1)
      have hj_lt : j_nat < m :=
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)
      have hl_lt : l_nat < n :=
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn_pos zero_lt_one)
      refine mem_iUnion.mpr ⟨(⟨j_nat, hj_lt⟩, ⟨l_nat, hl_lt⟩), ?_⟩
      dsimp only [box]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [div_le_iff₀ hm_real_pos]
        exact (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
          (Nat.floor_le (mul_nonneg hx.1 hm_real_pos.le))
      · rw [le_div_iff₀ hm_real_pos]
        dsimp only [j_nat]
        rcases le_or_gt ⌊x * (m : ℝ)⌋₊ (m - 1) with hle | hgt
        · rw [Nat.min_eq_left hle, Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one _).le
        · have hsucc : m - 1 + 1 = m := by omega
          rw [Nat.min_eq_right hgt.le, hsucc]
          nlinarith [hx.2]
      · dsimp only [l_nat]
        have h01 : 0 ≤ (f x + K) / (2 * K) :=
          div_nonneg (by linarith [(abs_le.mp hfx_bound).1]) (by positivity)
        have hfl : ((min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ) ≤
            ((f x + K) / (2 * K)) * (n : ℝ) :=
          (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
            (Nat.floor_le (mul_nonneg h01 hn_real_pos.le))
        have hdiv := (div_le_iff₀ hn_real_pos).mpr hfl
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hdiv
        have hterm : ((min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ) / n * (2 * K) =
            2 * K * ((min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ) / n := by ring
        linarith
      · dsimp only [l_nat]
        rcases le_or_gt ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) with hle | hgt
        · have hfl : (((f x + K) / (2 * K)) * (n : ℝ)) ≤
              (min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) + 1 : ℕ) := by
            rw [Nat.min_eq_left hle, Nat.cast_add, Nat.cast_one]
            exact (Nat.lt_floor_add_one _).le
          have hdiv := (le_div_iff₀ hn_real_pos).mpr hfl
          have hmul := (div_le_iff₀ (by positivity : 0 < 2 * K)).mp hdiv
          have hterm :
              ((min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) + 1 : ℕ) : ℝ) / n * (2 * K) =
                2 * K * ((min ⌊((f x + K) / (2 * K)) * (n : ℝ)⌋₊ (n - 1) + 1 : ℕ) : ℝ) / n := by
            ring
          linarith
        · have hsucc : n - 1 + 1 = n := by omega
          rw [Nat.min_eq_right hgt.le, hsucc]
          have : 2 * K * (n : ℝ) / n = 2 * K := mul_div_cancel_right₀ _ hn_real_pos.ne'
          linarith [(abs_le.mp hfx_bound).2]
    have hdiam :
        ∀ idx : Fin m × Fin n, Bornology.IsBounded (box idx) ∧ Metric.diam (box idx) ≤ r := by
      rintro ⟨j, l⟩
      refine ⟨(isCompact_Icc.prod isCompact_Icc).isBounded,
        Metric.diam_le_of_forall_dist_le hr0.le ?_⟩
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
      refine max_le ?_ ?_
      · rw [Real.dist_eq, abs_le]
        have hw : ((j.1 + 1 : ℕ) : ℝ) / m - (j.1 : ℝ) / m ≤ r := by
          rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, div_le_iff₀ hm_real_pos]
          linarith [(div_le_iff₀ hr0).mp (Nat.le_ceil (1 / r))]
        constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
      · rw [Real.dist_eq, abs_le]
        have hh : (-K + 2 * K * ((l.1 + 1 : ℕ) : ℝ) / n) - (-K + 2 * K * (l.1 : ℝ) / n) ≤ r := by
          have heq : (-K + 2 * K * ((l.1 + 1 : ℕ) : ℝ) / n) - (-K + 2 * K * (l.1 : ℝ) / n) =
              (2 * K) / n := by
            rw [Nat.cast_add, Nat.cast_one]; ring
          rw [heq, div_le_iff₀ hn_real_pos]
          linarith [(div_le_iff₀ hr0).mp (Nat.le_ceil ((2 * K) / r))]
        constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
    let e := Fintype.equivFin (Fin m × Fin n)
    have hdiam_cov : Metric.HasDiamCover r (intervalGraph f) (m * n) := by
      have h0 : Metric.HasDiamCover r (intervalGraph f) (Fintype.card (Fin m × Fin n)) :=
        ⟨fun k ↦ box (e.symm k), fun x hx ↦ by
          obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hcov hx)
          exact mem_iUnion.mpr ⟨e idx, by simpa using hidx⟩,
          fun k ↦ hdiam (e.symm k)⟩
      simpa [Fintype.card_prod, Fintype.card_fin] using h0
    have hN_le : Metric.diamCoveringNumber r (intervalGraph f) ≤ m * n :=
      csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hdiam_cov
    have hm_le : (m : ℝ) ≤ 2 / r := by
      have h1 : (m : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) < 1 / r := (one_lt_div hr0).mpr hr1
      have h2r : 2 / r = 1 / r + 1 / r := by ring
      linarith
    have hn_le : (n : ℝ) ≤ (4 * K) / r := by
      have h1 : (n : ℝ) < (2 * K) / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (2 * K) / r := (one_le_div hr0).mpr (by linarith [le_max_right M 1])
      have h4r : (4 * K) / r = (2 * K) / r + (2 * K) / r := by ring
      linarith
    calc (Metric.diamCoveringNumber r (intervalGraph f) : ℝ)
        ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hN_le
      _ ≤ (2 / r) * ((4 * K) / r) := mul_le_mul hm_le hn_le (Nat.cast_nonneg n) (by positivity)
      _ = 8 * K * r ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hr0.le, Real.rpow_two]; field_simp [hr0.ne']; ring
  by_cases hI_top : intervalVariationIndex f = ⊤
  · simp [hI_top, hbox_le_two]
  · have hq_bound : ∀ q : ℝ, 1 ≤ q → ePVariationOn q f (Icc 0 1) ≠ ⊤ →
        Metric.upperBoxDim (intervalGraph f) ≤ ENNReal.ofReal (2 - 1 / q) := by
      intro q hq1 hq_fin
      have hq0 : 0 < q := by linarith
      let V : ℝ := (ePVariationOn q f (Icc 0 1)).toReal
      have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
      let C₀ : ℝ := 2 * (2 * V ^ (1 / q) + 6)
      refine upperBoxDim_le_of_diamCoveringNumber_le htb (by
        have : 1 / q ≤ 1 := div_le_one_of_le₀ hq1 hq0.le
        linarith) (by positivity : 0 < C₀) fun r hr0 hr1 ↦ ?_
      obtain ⟨ω, hω_nonneg, hω_att, hcov⟩ :=
        diamCoveringNumber_intervalGraph_le_strip_sum hf hr0 hr1
      let m : ℕ := ⌈1 / r⌉₊
      have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
      have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hm_le : (m : ℝ) ≤ 2 / r := by
        have h1 : (m : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) < 1 / r := (one_lt_div hr0).mpr hr1
        have h2r : 2 / r = 1 / r + 1 / r := by ring
        linarith
      choose a_pt b_pt ha_ge hab hb_le hω_eq using hω_att
      let u : ℕ → ℝ := fun k ↦
        if hk : k < 2 * m then
          if k % 2 = 0 then a_pt ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩
          else b_pt ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩
        else 1
      have hu_lt : ∀ (k : ℕ) (hk : k < 2 * m),
          u k = if k % 2 = 0 then a_pt ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩
            else b_pt ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩ := fun k hk ↦ by
        simp [u, hk]
      have hu_ge : ∀ k : ℕ, 2 * m ≤ k → u k = 1 := fun k hk ↦ by
        simp [u, Nat.not_lt.mpr hk]
      have hu_seg : ∀ (k : ℕ) (hk : k < 2 * m),
          u k ∈ Icc ((k / 2 : ℕ) / (m : ℝ)) (((k / 2 + 1 : ℕ) : ℝ) / m) := by
        intro k hk
        rw [hu_lt k hk]
        set j : Fin m := ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩
        split_ifs
        · exact ⟨ha_ge j, (hab j).trans (hb_le j)⟩
        · exact ⟨(ha_ge j).trans (hab j), hb_le j⟩
      have hu_mono : Monotone u := by
        intro i k hik
        rcases lt_or_ge i (2 * m) with hi | hi
        · rcases lt_or_ge k (2 * m) with hk | hk
          · have hij : i / 2 ≤ k / 2 := Nat.div_le_div_right hik
            rcases eq_or_lt_of_le hij with heq | hlt
            · rw [hu_lt i hi, hu_lt k hk]
              have hfin : (⟨i / 2, Nat.div_lt_of_lt_mul hi⟩ : Fin m) =
                  ⟨k / 2, Nat.div_lt_of_lt_mul hk⟩ := Fin.ext heq
              rw [hfin]
              by_cases hi2 : i % 2 = 0
              · by_cases hk2 : k % 2 = 0
                · simp [hi2, hk2]
                · simp [hi2, hk2, hab]
              · have hk2 : k % 2 ≠ 0 := by omega
                simp [hi2, hk2]
            · have h1 := (hu_seg i hi).2
              have h2 := (hu_seg k hk).1
              have hmid : (((i / 2 + 1 : ℕ) : ℝ) / m) ≤ ((k / 2 : ℕ) : ℝ) / m :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt)
                  hm_real_pos.le
              exact h1.trans (hmid.trans h2)
          · rw [hu_ge k hk]
            calc u i ≤ ((i / 2 + 1 : ℕ) : ℝ) / m := (hu_seg i hi).2
              _ ≤ 1 := (div_le_one hm_real_pos).mpr
                  (by exact_mod_cast Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hi))
        · rw [hu_ge i hi, hu_ge k (hi.trans hik)]
      have hu_mem : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by
        intro k
        rcases lt_or_ge k (2 * m) with hk | hk
        · refine ⟨le_trans (by positivity) (hu_seg k hk).1, ?_⟩
          calc u k ≤ ((k / 2 + 1 : ℕ) : ℝ) / m := (hu_seg k hk).2
            _ ≤ 1 := (div_le_one hm_real_pos).mpr
                (by exact_mod_cast Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hk))
        · rw [hu_ge k hk]; exact ⟨zero_le_one, le_rfl⟩
      have hsum_q_le : (∑ j : Fin m, ω j ^ q) ≤ V := by
        have hcongr : (∑ j : Fin m, ω j ^ q) =
            (∑ j : Fin m, edist (f (u (2 * j.1 + 1))) (f (u (2 * j.1))) ^ q).toReal := by
          rw [ENNReal.toReal_sum (fun j _ ↦ by
            rw [edist_dist]; exact ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : u (2 * j.1 + 1) = b_pt j := by
            have hk : 2 * j.1 + 1 < 2 * m := by omega
            have hdiv : (⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul hk⟩ : Fin m) = j :=
              Fin.ext (Nat.mul_add_div zero_lt_two j.1 1)
            simp [hu_lt _ hk, hdiv]
          have h0 : u (2 * j.1) = a_pt j := by
            have hk : 2 * j.1 < 2 * m := by omega
            have hmod : (2 * j.1) % 2 = 0 := by omega
            simp [hu_lt _ hk, hmod]
          rw [h1, h0, hω_eq j, edist_dist, Real.dist_eq, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal (abs_nonneg _)]
        rw [hcongr]
        refine ENNReal.toReal_mono hq_fin ?_
        exact (sum_fin_even_le_range fun k ↦ edist (f (u (k + 1))) (f (u k)) ^ q).trans
          (ePVariationOn.sum_le hu_mono hu_mem)
      have hconv := (convexOn_rpow hq1).map_sum_le
        (t := Finset.univ) (w := fun _ : Fin m ↦ (1 : ℝ) / m) (p := ω)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, hm_real_pos.ne'])
        (fun j _ ↦ mem_Ici.mpr (hω_nonneg j))
      simp only [smul_eq_mul] at hconv
      have havg_pow : ((∑ j : Fin m, ω j) / m) ^ q ≤ V / m := by
        have h1 : (∑ j : Fin m, (1 : ℝ) / m * ω j) = (∑ j : Fin m, ω j) / m := by
          rw [← Finset.mul_sum]; ring
        have h2 : (∑ j : Fin m, (1 : ℝ) / m * ω j ^ q) ≤ V / m := by
          rw [← Finset.mul_sum, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hsum_q_le hm_real_pos.le
        rw [h1] at hconv
        exact hconv.trans h2
      have hsum_ω_le : (∑ j : Fin m, ω j) ≤ (m : ℝ) ^ (1 - 1 / q) * V ^ (1 / q) := by
        have hsum_nonneg : 0 ≤ ∑ j : Fin m, ω j := Finset.sum_nonneg fun j _ ↦ hω_nonneg j
        have h1 : (∑ j : Fin m, ω j) / m ≤ (V / m) ^ (1 / q) := by
          calc (∑ j : Fin m, ω j) / m = (((∑ j : Fin m, ω j) / m) ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul (div_nonneg hsum_nonneg hm_real_pos.le),
                  mul_one_div_cancel hq0.ne', Real.rpow_one]
            _ ≤ (V / m) ^ (1 / q) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hsum_nonneg hm_real_pos.le) _)
                  havg_pow (by positivity)
        have h2 := (div_le_iff₀ hm_real_pos).mp h1
        calc ∑ j : Fin m, ω j ≤ (V / m) ^ (1 / q) * (m : ℝ) := h2
          _ = (V ^ (1 / q) / (m : ℝ) ^ (1 / q)) * (m : ℝ) := by
              rw [Real.div_rpow hV_nonneg hm_real_pos.le]
          _ = ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / q))) * V ^ (1 / q) := by
              rw [Real.rpow_one, Real.rpow_neg hm_real_pos.le]
              ring
          _ = (m : ℝ) ^ (1 - 1 / q) * V ^ (1 / q) := by
              rw [← Real.rpow_add hm_real_pos, sub_eq_add_neg]
      have hm_rpow_le : (m : ℝ) ^ (1 - 1 / q) ≤ 2 * r ^ (-(1 - 1 / q)) := by
        have hexp0 : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq1 hq0.le)
        have hexp1 : 1 - 1 / q ≤ 1 := by linarith [show 0 ≤ 1 / q by positivity]
        calc (m : ℝ) ^ (1 - 1 / q) ≤ (2 / r) ^ (1 - 1 / q) :=
              Real.rpow_le_rpow hm_real_pos.le hm_le hexp0
          _ = (2 : ℝ) ^ (1 - 1 / q) * r ^ (-(1 - 1 / q)) := by
              rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hr0.le),
                Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
          _ ≤ 2 * r ^ (-(1 - 1 / q)) := by
              have h2_le : (2 : ℝ) ^ (1 - 1 / q) ≤ 2 := by
                simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp1
              gcongr
      have hr_mono : r ^ (-1 : ℝ) ≤ r ^ (-(2 - 1 / q)) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by
          have : 1 / q ≤ 1 := div_le_one_of_le₀ hq1 hq0.le
          linarith)
      calc (Metric.diamCoveringNumber r (intervalGraph f) : ℝ)
          ≤ ∑ j : Fin m, 2 * (ω j / r + 3) := hcov
        _ = 2 * ((∑ j : Fin m, ω j) / r + 3 * (m : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            ring
        _ ≤ 2 * (((m : ℝ) ^ (1 - 1 / q) * V ^ (1 / q)) / r + 3 * (2 / r)) := by
            gcongr
        _ ≤ 2 * ((2 * r ^ (-(1 - 1 / q)) * V ^ (1 / q)) / r + 6 * r ^ (-1 : ℝ)) := by
            have h1 : ((m : ℝ) ^ (1 - 1 / q) * V ^ (1 / q)) / r ≤
                (2 * r ^ (-(1 - 1 / q)) * V ^ (1 / q)) / r := by gcongr
            have h2 : 3 * (2 / r) = 6 * r ^ (-1 : ℝ) := by
              rw [Real.rpow_neg hr0.le, Real.rpow_one]; ring
            linarith
        _ = 4 * V ^ (1 / q) * (r ^ (-(1 - 1 / q)) * r ^ (-1 : ℝ)) + 12 * r ^ (-1 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one]
            ring
        _ = 4 * V ^ (1 / q) * r ^ (-(2 - 1 / q)) + 12 * r ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hr0]
            have hexp : -(1 - 1 / q) + (-1 : ℝ) = -(2 - 1 / q) := by ring
            rw [hexp]
        _ ≤ 4 * V ^ (1 / q) * r ^ (-(2 - 1 / q)) + 12 * r ^ (-(2 - 1 / q)) := by
            gcongr
        _ = C₀ * r ^ (-(2 - 1 / q)) := by
            dsimp [C₀]; ring
    by_cases hI_zero : intervalVariationIndex f = 0
    · have h1_fin : ePVariationOn 1 f (Icc 0 1) ≠ ⊤ := by
        intro h1_top
        have hmem : (1 : ℝ≥0∞) ∈
            {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ ePVariationOn p.toReal f (Icc 0 1) = ⊤} :=
          ⟨le_rfl, ENNReal.one_ne_top, by simpa using h1_top⟩
        have hle := le_sSup hmem
        rw [← intervalVariationIndex_def, hI_zero] at hle
        exact not_le_of_gt zero_lt_one hle
      have hdim_le1 := hq_bound 1 le_rfl h1_fin
      simp only [div_self one_ne_zero] at hdim_le1
      rw [hI_zero, max_eq_left zero_le_one, inv_one]
      have h21 : ENNReal.ofReal ((2 : ℝ) - 1) = (2 : ℝ≥0∞) - 1 := by
        have hsub_real : (2 : ℝ) - 1 = 1 := by ring
        have hsub_enn : (2 : ℝ≥0∞) - 1 = 1 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
            ← ENNReal.ofReal_sub 2 zero_le_one]
          norm_num
        rw [hsub_real, ENNReal.ofReal_one, hsub_enn]
      rwa [← h21]
    · have hS_ne :
          {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ ePVariationOn p.toReal f (Icc 0 1) = ⊤}.Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        dsimp [intervalVariationIndex] at hI_zero
        rw [h_empty, sSup_empty, bot_eq_zero] at hI_zero
        exact hI_zero rfl
      obtain ⟨p₀, hp₀_ge1, _, _⟩ := hS_ne
      have hI_ge1 : 1 ≤ intervalVariationIndex f :=
        hp₀_ge1.trans (le_sSup ⟨hp₀_ge1, ‹_›, ‹_›⟩)
      let p_star : ℝ := (intervalVariationIndex f).toReal
      have hp_star_ge1 : 1 ≤ p_star := by
        have := ENNReal.toReal_mono hI_top hI_ge1
        simpa [p_star] using this
      have hp_star_pos : 0 < p_star := by linarith
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      let q : ℝ := p_star + (ε : ℝ)
      have hq1 : 1 ≤ q := by linarith
      have hq_pos : 0 < q := by linarith
      have hq_not_mem : ENNReal.ofReal q ∉
          {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ ePVariationOn p.toReal f (Icc 0 1) = ⊤} := by
        intro hmem
        have hle := le_sSup hmem
        rw [← intervalVariationIndex_def, ← ENNReal.ofReal_toReal hI_top] at hle
        have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
        dsimp [q, p_star] at hle_real
        linarith
      have hq_fin : ePVariationOn q f (Icc 0 1) ≠ ⊤ := by
        intro hq_top
        refine hq_not_mem ⟨?_, ENNReal.ofReal_ne_top, ?_⟩
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hq1
        · simpa [ENNReal.toReal_ofReal hq_pos.le] using hq_top
      have hdim_q := hq_bound q hq1 hq_fin
      rw [max_eq_right hI_ge1]
      have hinv_eq : 2 - (intervalVariationIndex f)⁻¹ = ENNReal.ofReal (2 - 1 / p_star) := by
        rw [← ENNReal.ofReal_toReal hI_top, ← ENNReal.ofReal_inv_of_pos hp_star_pos, one_div]
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_sub 2 (inv_nonneg.mpr hp_star_pos.le)]
      rw [hinv_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by
          have : 1 / p_star ≤ 1 := div_le_one_of_le₀ hp_star_ge1 hp_star_pos.le
          linarith) ε.coe_nonneg]
      refine hdim_q.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdiff : 1 / p_star - 1 / q ≤ (ε : ℝ) := by
        have h1 : 1 / p_star - 1 / q = (ε : ℝ) / (p_star * q) := by
          dsimp [q]
          field_simp [hp_star_pos.ne', hq_pos.ne']
          ring
        rw [h1]
        have hprod_ge1 : 1 ≤ p_star * q :=
          one_mul (1 : ℝ) ▸ mul_le_mul hp_star_ge1 hq1 zero_le_one (by linarith)
        exact div_le_self hε0.le hprod_ge1
      linarith

/-- **Proposition 5.2** (`\label{thm:uppergraphbound}`, circle form): for any continuous
$f \in C(\mathbb{S}^1, \mathbb{R})$,
$$\overline{\dim}_{\mathrm{B}} \Gamma(f) \le 2 - \frac{1}{I(f)}.$$ -/
theorem upperBoxDim_circleGraph_le_variationIndex (f : C(UnitAddCircle, ℝ)) :
    Metric.upperBoxDim (circleGraph f) ≤ 2 - (max 1 (variationIndex f))⁻¹ := by
  rw [upperBoxDim_circleGraph_eq]
  have heq_idx : intervalVariationIndex (fun t : ℝ ↦ f (t : UnitAddCircle)) = variationIndex f := by
    rw [variationIndex_def, intervalVariationIndex_def]
    congr 1
    ext p
    simp only [mem_ofPred_eq, circlePVariation_def]
    refine and_congr_right fun hp1 ↦ and_congr_right fun hp_top ↦ ?_
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
    let g := circleExcursion f
    let a₀ := circleMinPoint f
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) a₀
    have hfin_iff : HasFinitePVariationOn p.toReal g (Icc 0 1) ↔
        HasFinitePVariationOn p.toReal (fun t : ℝ ↦ f (t : UnitAddCircle)) (Icc 0 1) := by
      have hrel : ∀ t : ℝ, f (t : UnitAddCircle) = g (t - s₀) + f a₀ := by
        intro t
        dsimp [g, a₀]
        rw [circleExcursion_def, AddCircle.coe_sub, hs₀_eq, add_sub_cancel, sub_add_cancel]
      have hshift_const : ∀ (h : ℝ → ℝ) (c : ℝ) (s : Set ℝ),
          HasFinitePVariationOn p.toReal (fun t ↦ h t + c) s ↔
            HasFinitePVariationOn p.toReal h s := by
        intro h c s
        simp only [hasFinitePVariationOn_iff, ePVariationOn_def, edist_dist, Real.dist_eq]
        have : ∀ a b : ℝ, |(h a + c) - (h b + c)| = |h a - h b| := fun a b ↦ by ring_nf
        simp_rw [this]
      have htrans_var : ∀ (h : ℝ → ℝ) (δ a b : ℝ),
          ePVariationOn p.toReal (fun t ↦ h (t + δ)) (Icc a b) =
            ePVariationOn p.toReal h (Icc (a + δ) (b + δ)) := by
        intro h δ a b
        have himg : (fun t : ℝ ↦ t + δ) '' Icc a b = Icc (a + δ) (b + δ) := by
          ext x
          simp only [mem_image, mem_Icc]
          exact ⟨fun ⟨t, ⟨ht1, ht2⟩, htx⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨hx1, hx2⟩ ↦ ⟨x - δ, ⟨by linarith, by linarith⟩, sub_add_cancel x δ⟩⟩
        rw [← himg]
        exact ePVariationOn.comp_eq_of_monotoneOn h (fun t ↦ t + δ)
          (fun x _ y _ hxy ↦ add_le_add_left hxy δ)
      have hIcc_union : ∀ (u : ℝ → ℝ) (c : ℝ), 0 ≤ c → c ≤ 1 →
          ePVariationOn p.toReal u (Icc 0 c) ≠ ⊤ →
          ePVariationOn p.toReal u (Icc c 1) ≠ ⊤ →
          HasFinitePVariationOn p.toReal u (Icc 0 1) := by
        intro u c hc0 hc1 hA hB
        rw [hasFinitePVariationOn_iff]
        set A := ePVariationOn p.toReal u (Icc 0 c)
        set B := ePVariationOn p.toReal u (Icc c 1)
        set C := ENNReal.ofReal ((2 : ℝ) ^ p.toReal)
        have hfin_bound : A + B + C * (B + A) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA, hB⟩,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hB, hA⟩)⟩
        refine ne_top_of_le_ne_top hfin_bound (ePVariationOn_le_iff.mpr ?_)
        intro n v hv hvs
        let S₁ := (Finset.range n).filter (fun i ↦ v (i + 1) ≤ c)
        let S₂ := (Finset.range n).filter (fun i ↦ c ≤ v i)
        let S₃ := (Finset.range n).filter (fun i ↦ v i < c ∧ c < v (i + 1))
        have hsub : Finset.range n ⊆ S₁ ∪ S₂ ∪ S₃ := by
          intro i hi
          simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
          by_cases h1 : v (i + 1) ≤ c
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · by_cases h2 : c ≤ v i
            · exact Or.inl (Or.inr ⟨hi, h2⟩)
            · push Not at h1 h2
              exact Or.inr ⟨hi, h2, h1⟩
        have hS₁ : ∑ i ∈ S₁, edist (u (v (i + 1))) (u (v i)) ^ p.toReal ≤ A := by
          let w : ℕ → ℝ := fun i ↦ min (v i) c
          have hw_mono : MonotoneOn w (Iic n) := fun i hi j hj hij ↦
            min_le_min_right c (hv hi hj hij)
          have hw_mem : ∀ i ≤ n, w i ∈ Icc 0 c := fun i hi ↦
            ⟨le_min (hvs i hi).1 hc0, min_le_right _ _⟩
          calc ∑ i ∈ S₁, edist (u (v (i + 1))) (u (v i)) ^ p.toReal
              = ∑ i ∈ S₁, edist (u (w (i + 1))) (u (w i)) ^ p.toReal := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi' := (Finset.mem_filter.mp hi).2
                have hi_n : i + 1 ≤ n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                have hvi : v i ≤ c := (hv (Nat.le_of_succ_le hi_n) hi_n (Nat.le_succ i)).trans hi'
                simp [w, min_eq_left hi', min_eq_left hvi]
            _ ≤ ∑ i ∈ Finset.range n, edist (u (w (i + 1))) (u (w i)) ^ p.toReal :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ ≤ A := ePVariationOn.sum_le_of_monotoneOn_Iic hw_mono hw_mem
        have hS₂ : ∑ i ∈ S₂, edist (u (v (i + 1))) (u (v i)) ^ p.toReal ≤ B := by
          let w : ℕ → ℝ := fun i ↦ max (v i) c
          have hw_mono : MonotoneOn w (Iic n) := fun i hi j hj hij ↦
            max_le_max_right c (hv hi hj hij)
          have hw_mem : ∀ i ≤ n, w i ∈ Icc c 1 := fun i hi ↦
            ⟨le_max_right _ _, max_le (hvs i hi).2 hc1⟩
          calc ∑ i ∈ S₂, edist (u (v (i + 1))) (u (v i)) ^ p.toReal
              = ∑ i ∈ S₂, edist (u (w (i + 1))) (u (w i)) ^ p.toReal := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi' := (Finset.mem_filter.mp hi).2
                have hi_n : i + 1 ≤ n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                have hvi1 : c ≤ v (i + 1) :=
                  hi'.trans (hv (Nat.le_of_succ_le hi_n) hi_n (Nat.le_succ i))
                simp [w, max_eq_left hi', max_eq_left hvi1]
            _ ≤ ∑ i ∈ Finset.range n, edist (u (w (i + 1))) (u (w i)) ^ p.toReal :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ ≤ B := ePVariationOn.sum_le_of_monotoneOn_Iic hw_mono hw_mem
        have hS₃_sub : (S₃ : Set ℕ).Subsingleton := by
          intro i hi j hj
          by_contra hne
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hi_n : i + 1 ≤ n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hj_n : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            have hle := hv hi_n hj_n (Nat.succ_le_of_lt hij)
            linarith [(Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hj).2.1]
          · exact hne rfl
          · have hj_n : j + 1 ≤ n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hi_n : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            have hle := hv hj_n hi_n (Nat.succ_le_of_lt hji)
            linarith [(Finset.mem_filter.mp hj).2.2, (Finset.mem_filter.mp hi).2.1]
        have hS₃ : ∑ i ∈ S₃, edist (u (v (i + 1))) (u (v i)) ^ p.toReal ≤ C * (B + A) := by
          by_cases hne : S₃.Nonempty
          · obtain ⟨i₀, hi₀⟩ := hne
            have hS₃_eq : S₃ = {i₀} := Finset.coe_injective
              ((Set.Subsingleton.eq_singleton_of_mem hS₃_sub hi₀).trans
                (Finset.coe_singleton i₀).symm)
            rw [hS₃_eq, Finset.sum_singleton]
            have hi₀_f := Finset.mem_filter.mp hi₀
            have hi₀_n : i₀ + 1 ≤ n := Finset.mem_range.mp hi₀_f.1
            have hmem_c0 : c ∈ Icc 0 c := ⟨hc0, le_rfl⟩
            have hmem_c1 : c ∈ Icc c 1 := ⟨le_rfl, hc1⟩
            have hmem_vi : v i₀ ∈ Icc 0 c :=
              ⟨(hvs i₀ (Nat.le_of_succ_le hi₀_n)).1, hi₀_f.2.1.le⟩
            have hmem_vi1 : v (i₀ + 1) ∈ Icc c 1 :=
              ⟨hi₀_f.2.2.le, (hvs (i₀ + 1) hi₀_n).2⟩
            have h1 : edist (u (v (i₀ + 1))) (u c) ^ p.toReal ≤ B :=
              edist_rpow_le_ePVariationOn hmem_vi1 hmem_c1
            have h2 : edist (u c) (u (v i₀)) ^ p.toReal ≤ A :=
              edist_rpow_le_ePVariationOn hmem_c0 hmem_vi
            have htri : edist (u (v (i₀ + 1))) (u (v i₀)) ≤
                edist (u (v (i₀ + 1))) (u c) + edist (u c) (u (v i₀)) :=
              edist_triangle _ _ _
            have hreal_bound : dist (u (v (i₀ + 1))) (u (v i₀)) ^ p.toReal ≤
                (2 : ℝ) ^ p.toReal *
                  (dist (u (v (i₀ + 1))) (u c) ^ p.toReal +
                    dist (u c) (u (v i₀)) ^ p.toReal) := by
              have hd1 : 0 ≤ dist (u (v (i₀ + 1))) (u c) := dist_nonneg
              have hd2 : 0 ≤ dist (u c) (u (v i₀)) := dist_nonneg
              have hd_sum : dist (u (v (i₀ + 1))) (u (v i₀)) ≤
                  2 * max (dist (u (v (i₀ + 1))) (u c)) (dist (u c) (u (v i₀))) := by
                have := dist_triangle (u (v (i₀ + 1))) (u c) (u (v i₀))
                linarith [le_max_left (dist (u (v (i₀ + 1))) (u c)) (dist (u c) (u (v i₀))),
                  le_max_right (dist (u (v (i₀ + 1))) (u c)) (dist (u c) (u (v i₀)))]
              calc dist (u (v (i₀ + 1))) (u (v i₀)) ^ p.toReal
                  ≤ (2 * max (dist (u (v (i₀ + 1))) (u c)) (dist (u c) (u (v i₀)))) ^ p.toReal :=
                    Real.rpow_le_rpow dist_nonneg hd_sum hp_pos.le
                _ = (2 : ℝ) ^ p.toReal *
                      max (dist (u (v (i₀ + 1))) (u c)) (dist (u c) (u (v i₀))) ^ p.toReal :=
                    Real.mul_rpow (by norm_num) (le_max_of_le_left hd1)
                _ ≤ (2 : ℝ) ^ p.toReal *
                      (dist (u (v (i₀ + 1))) (u c) ^ p.toReal +
                        dist (u c) (u (v i₀)) ^ p.toReal) := by
                    gcongr
                    rcases le_total (dist (u (v (i₀ + 1))) (u c))
                        (dist (u c) (u (v i₀))) with h | h
                    · rw [max_eq_right h]
                      linarith [Real.rpow_nonneg hd1 p.toReal]
                    · rw [max_eq_left h]
                      linarith [Real.rpow_nonneg hd2 p.toReal]
            calc edist (u (v (i₀ + 1))) (u (v i₀)) ^ p.toReal
                = ENNReal.ofReal (dist (u (v (i₀ + 1))) (u (v i₀)) ^ p.toReal) := by
                  rw [edist_dist, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p.toReal *
                    (dist (u (v (i₀ + 1))) (u c) ^ p.toReal +
                      dist (u c) (u (v i₀)) ^ p.toReal)) :=
                  ENNReal.ofReal_le_ofReal hreal_bound
              _ = C * (edist (u (v (i₀ + 1))) (u c) ^ p.toReal +
                    edist (u c) (u (v i₀)) ^ p.toReal) := by
                  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
                    ENNReal.ofReal_add (Real.rpow_nonneg dist_nonneg _)
                      (Real.rpow_nonneg dist_nonneg _),
                    edist_dist, edist_dist,
                    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le,
                    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
              _ ≤ C * (B + A) := mul_le_mul_right (add_le_add h1 h2) C
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact bot_le
        have hsum_union_le : ∀ (X Y : Finset ℕ),
            ∑ i ∈ X ∪ Y, edist (u (v (i + 1))) (u (v i)) ^ p.toReal ≤
              (∑ i ∈ X, edist (u (v (i + 1))) (u (v i)) ^ p.toReal) +
                ∑ i ∈ Y, edist (u (v (i + 1))) (u (v i)) ^ p.toReal := by
          intro X Y
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ bot_le)
        calc ∑ i ∈ Finset.range n, edist (u (v (i + 1))) (u (v i)) ^ p.toReal
            ≤ ∑ i ∈ S₁ ∪ S₂ ∪ S₃, edist (u (v (i + 1))) (u (v i)) ^ p.toReal :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ ∑ i ∈ S₁ ∪ S₂, edist (u (v (i + 1))) (u (v i)) ^ p.toReal +
                ∑ i ∈ S₃, edist (u (v (i + 1))) (u (v i)) ^ p.toReal :=
              hsum_union_le (S₁ ∪ S₂) S₃
          _ ≤ (∑ i ∈ S₁, edist (u (v (i + 1))) (u (v i)) ^ p.toReal +
                ∑ i ∈ S₂, edist (u (v (i + 1))) (u (v i)) ^ p.toReal) +
                ∑ i ∈ S₃, edist (u (v (i + 1))) (u (v i)) ^ p.toReal :=
              add_le_add_left (hsum_union_le S₁ S₂) _
          _ ≤ A + B + C * (B + A) := add_le_add (add_le_add hS₁ hS₂) hS₃
      constructor
      · intro hg
        have hrel_fun : (fun t : ℝ ↦ f (t : UnitAddCircle)) = fun t : ℝ ↦ g (t - s₀) + f a₀ :=
          funext hrel
        rw [hrel_fun, hshift_const]
        have h1 : ePVariationOn p.toReal (fun t ↦ g (t - s₀)) (Icc 0 s₀) ≠ ⊤ := by
          have hper : EqOn (fun t ↦ g (t - s₀)) (fun t ↦ g (t + (1 - s₀))) (Icc 0 s₀) := by
            intro t _
            dsimp only
            have h1 : t + (1 - s₀) = (t - s₀) + 1 := by ring
            rw [h1]
            exact (circleExcursion_periodic f (t - s₀)).symm
          rw [ePVariationOn.congr hper, htrans_var]
          exact hasFinitePVariationOn_iff.mp
            (hg.mono (Icc_subset_Icc (by linarith [hs₀.2]) (by linarith [hs₀.1])))
        have h2 : ePVariationOn p.toReal (fun t ↦ g (t - s₀)) (Icc s₀ 1) ≠ ⊤ := by
          have heq : (fun t : ℝ ↦ g (t - s₀)) = (fun t ↦ g (t + (-s₀))) := by
            ext t; simp [sub_eq_add_neg]
          rw [heq, htrans_var]
          exact hasFinitePVariationOn_iff.mp
            (hg.mono (Icc_subset_Icc (by linarith) (by linarith [hs₀.1])))
        exact hIcc_union (fun t ↦ g (t - s₀)) s₀ hs₀.1 hs₀.2.le h1 h2
      · intro hf_icc
        have hg_rel : g = fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle) - f a₀ := by
          ext t
          rw [hrel (t + s₀), add_sub_cancel_right]
          congr 1
          ring
        have hsub_const : HasFinitePVariationOn p.toReal
            (fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle) + (-f a₀)) (Icc 0 1) ↔
            HasFinitePVariationOn p.toReal
              (fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle)) (Icc 0 1) :=
          hshift_const _ (-f a₀) (Icc 0 1)
        have hg_eq : g = fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle) + (-f a₀) := by
          ext t; simp [hg_rel, sub_eq_add_neg]
        rw [hg_eq, hsub_const]
        have h1 : ePVariationOn p.toReal (fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle))
            (Icc 0 (1 - s₀)) ≠ ⊤ := by
          rw [htrans_var (fun u : ℝ ↦ f (u : UnitAddCircle)) s₀ 0 (1 - s₀)]
          exact hasFinitePVariationOn_iff.mp
            (hf_icc.mono (Icc_subset_Icc (by linarith [hs₀.1]) (by linarith)))
        have h2 : ePVariationOn p.toReal (fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle))
            (Icc (1 - s₀) 1) ≠ ⊤ := by
          have hper : EqOn (fun t : ℝ ↦ f ((t + s₀ : ℝ) : UnitAddCircle))
              (fun t : ℝ ↦ f ((t + (s₀ - 1) : ℝ) : UnitAddCircle)) (Icc (1 - s₀) 1) := by
            intro t _
            dsimp only
            have h1 : t + s₀ = (t + (s₀ - 1)) + 1 := by ring
            rw [h1, AddCircle.coe_add, AddCircle.coe_period, add_zero]
          rw [ePVariationOn.congr hper,
            htrans_var (fun u : ℝ ↦ f (u : UnitAddCircle)) (s₀ - 1) (1 - s₀) 1]
          exact hasFinitePVariationOn_iff.mp
            (hf_icc.mono (Icc_subset_Icc (by linarith) (by linarith [hs₀.2])))
        exact hIcc_union (fun t ↦ f ((t + s₀ : ℝ) : UnitAddCircle))
          (1 - s₀) (by linarith [hs₀.2]) (by linarith [hs₀.1]) h1 h2
    simp only [hasFinitePVariationOn_iff] at hfin_iff
    exact not_iff_not.mp hfin_iff.symm
  rw [← heq_idx]
  exact upperBoxDim_intervalGraph_le_variationIndex
    (f.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).continuousOn

end Papers.arxiv_2401_08479
