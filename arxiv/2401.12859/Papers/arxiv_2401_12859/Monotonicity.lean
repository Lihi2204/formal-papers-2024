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

public import Papers.arxiv_2401_12859.Defs

/-!
# Monotonicity of Higher Continued Fractions on $[1, \infty)$

Formalizes Section 2 of Basser, Ovenhouse, and Sakarda (`paper.tex`,
lines 165–344), proving that the higher continued fraction maps $r_{i,m}$ and the ratios
$r_{i,m}/r_{i-1,m}$ and $r_{m,m}/r_{i,m}$ are strictly increasing on $[1, \infty)$.

## Main declarations

- `Papers.arxiv_2401_12859.multichoose_cross_le`,
  `Papers.arxiv_2401_12859.multichoose_cross_lt`: multichoose $2 \times 2$ minor inequality
  (Lemma 1).
- `Papers.arxiv_2401_12859.lambdaMatrix_mulVec_ratio_le`,
  `Papers.arxiv_2401_12859.lambdaMatrix_mulVec_ratio_lt`: ratio-reversing action of
  $\Lambda_m(a)$ on positive vectors (Lemma 2).
- `Papers.arxiv_2401_12859.prodLambdaMatrix_mulVec_ratio`,
  `Papers.arxiv_2401_12859.prodLambdaMatrix_mulVec_ratio_of_m_one`,
  `Papers.arxiv_2401_12859.prodLambdaMatrix_nil_strict_counterexample`: parity-alternating ratio
  comparison under finite $\Lambda_m$-products (Corollary 1), together with the `m = 1` strict
  form and `n = 0` (`m ≥ 2`) counterexample.
- `Papers.arxiv_2401_12859.higherCF_ratio_eq_of_nat`,
  `Papers.arxiv_2401_12859.higherCF_ratio_lt_of_not_int`,
  `Papers.arxiv_2401_12859.higherCF_ratio_bounds`: consecutive ratio bounds in terms of
  $\lfloor x \rfloor$ (Lemma 3).
- `Papers.arxiv_2401_12859.higherCF_div_bounds`,
  `Papers.arxiv_2401_12859.higherCF_bounds`: multichoose bracketing of $r_{k,m}(x)/r_{j,m}(x)$
  and $r_{k,m}(x)$ (Corollary 2).
- `Papers.arxiv_2401_12859.higherCF_ratio_lt_of_floor_lt`: comparison of consecutive ratios when
  $\lfloor x \rfloor < \lfloor y \rfloor$ (Corollary 3).
- `Papers.arxiv_2401_12859.higherCF_ratio_strictMonoOn`: strict monotonicity of
  $r_{i,m}(x)/r_{i-1,m}(x)$ on $[1, \infty)$ (Lemma 4).
- `Papers.arxiv_2401_12859.higherCF_strictMonoOn_Ici_one`,
  `Papers.arxiv_2401_12859.higherCF_top_div_strictMonoOn_Ici_one`: strict monotonicity of
  $r_{i,m}(x)$ and $r_{m,m}(x)/r_{i,m}(x)$ on $[1, \infty)$ (Theorem 2).

## Source correspondence

From `paper.tex`, Section 2 (lines 165–344):
- Lemma 1, Lemma 2, Corollary 1, Lemma 3, Corollary 2, Corollary 3, Lemma 4, and Theorem 2.

## Formalization Notes

- In Corollary 1 (`prodLambdaMatrix_mulVec_ratio`), the strict-inequality conclusion for all
  `0 ≤ i < m` requires `l ≠ []` (`n ≥ 1`) when `m ≥ 2` (or `m = 1`, covered by
  `prodLambdaMatrix_mulVec_ratio_of_m_one`); `prodLambdaMatrix_nil_strict_counterexample` exhibits a
  counterexample at `l = []` (`n = 0`) for every `m ≥ 2`.
-/

public section

open Filter GenContFract Set Topology

namespace Papers.arxiv_2401_12859

/-! ### Multichoose Minor Inequality (Lemma 1) -/

section MinorInequality

private def mEntry (a m i j : ℕ) : ℕ :=
  if i + j ≤ m then Nat.multichoose a (m - (i + j)) else 0

private lemma mEntry_pos {a m i j : ℕ} (ha : 1 ≤ a) (hij : i + j ≤ m) :
    1 ≤ mEntry a m i j := by
  simp only [mEntry, hij, ite_true]
  exact nat_multichoose_pos ha _

private lemma mEntry_minor_le {a m i j k : ℕ} (ha : 1 ≤ a) (hjk : j < k) :
    mEntry a m i j * mEntry a m (i + 1) k ≤ mEntry a m (i + 1) j * mEntry a m i k := by
  by_cases hik : i + k ≤ m
  · by_cases hik1 : i + 1 + k ≤ m
    · have hij : i + j ≤ m := by omega
      have hij1 : i + 1 + j ≤ m := by omega
      simp only [mEntry, hik, hik1, hij, hij1, ite_true]
      set u := m - (i + k)
      set v := m - (i + j)
      have huv : u < v := by omega
      have hu1 : 1 ≤ u := by omega
      have hv1 : 1 ≤ v := by omega
      have hsub1 : m - (i + 1 + j) = v - 1 := by omega
      have hsub2 : m - (i + 1 + k) = u - 1 := by omega
      rw [hsub1, hsub2]
      have hid_u : u * Nat.multichoose a u = (a + u - 1) * Nat.multichoose a (u - 1) := by
        obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hu1
        rw [hu']
        simpa [Nat.add_sub_cancel, add_assoc] using nat_succ_mul_multichoose_succ a u'
      have hid_v : v * Nat.multichoose a v = (a + v - 1) * Nat.multichoose a (v - 1) := by
        obtain ⟨v', hv'⟩ := Nat.exists_eq_add_of_le' hv1
        rw [hv']
        simpa [Nat.add_sub_cancel, add_assoc] using nat_succ_mul_multichoose_succ a v'
      have huv_pos : 0 < u * v := Nat.mul_pos hu1 hv1
      refine Nat.le_of_mul_le_mul_left ?_ huv_pos
      calc u * v * (Nat.multichoose a v * Nat.multichoose a (u - 1))
          = u * (v * Nat.multichoose a v) * Nat.multichoose a (u - 1) := by ring
        _ = u * ((a + v - 1) * Nat.multichoose a (v - 1)) * Nat.multichoose a (u - 1) := by
            rw [hid_v]
        _ = (u * (a + v - 1)) * (Nat.multichoose a (u - 1) * Nat.multichoose a (v - 1)) := by ring
        _ ≤ (v * (a + u - 1)) * (Nat.multichoose a (u - 1) * Nat.multichoose a (v - 1)) := by
            refine Nat.mul_le_mul_right _ ?_
            zify [show 1 ≤ a + v by omega, show 1 ≤ a + u by omega]
            nlinarith
        _ = v * ((a + u - 1) * Nat.multichoose a (u - 1)) * Nat.multichoose a (v - 1) := by ring
        _ = v * (u * Nat.multichoose a u) * Nat.multichoose a (v - 1) := by rw [← hid_u]
        _ = u * v * (Nat.multichoose a (v - 1) * Nat.multichoose a u) := by ring
    · have hzero : mEntry a m (i + 1) k = 0 := by simp [mEntry, hik1]
      rw [hzero, mul_zero]
      simp
  · have hzero : mEntry a m i k = 0 := by simp [mEntry, hik]
    have hzero2 : mEntry a m (i + 1) k = 0 := by simp [mEntry]; omega
    rw [hzero, hzero2, mul_zero, mul_zero]

private lemma mEntry_minor_lt {a m i j k : ℕ} (ha : 1 ≤ a) (hjk : j < k) (hik : i + k ≤ m)
    (hstrict : 1 < a ∨ i + k = m) :
    mEntry a m i j * mEntry a m (i + 1) k < mEntry a m (i + 1) j * mEntry a m i k := by
  rcases hstrict with ha2 | heq
  · by_cases hik1 : i + 1 + k ≤ m
    · have hij : i + j ≤ m := by omega
      have hij1 : i + 1 + j ≤ m := by omega
      simp only [mEntry, hik, hik1, hij, hij1, ite_true]
      set u := m - (i + k)
      set v := m - (i + j)
      have huv : u < v := by omega
      have hu1 : 1 ≤ u := by omega
      have hv1 : 1 ≤ v := by omega
      have hsub1 : m - (i + 1 + j) = v - 1 := by omega
      have hsub2 : m - (i + 1 + k) = u - 1 := by omega
      rw [hsub1, hsub2]
      have hid_u : u * Nat.multichoose a u = (a + u - 1) * Nat.multichoose a (u - 1) := by
        obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hu1
        rw [hu']
        simpa [Nat.add_sub_cancel, add_assoc] using nat_succ_mul_multichoose_succ a u'
      have hid_v : v * Nat.multichoose a v = (a + v - 1) * Nat.multichoose a (v - 1) := by
        obtain ⟨v', hv'⟩ := Nat.exists_eq_add_of_le' hv1
        rw [hv']
        simpa [Nat.add_sub_cancel, add_assoc] using nat_succ_mul_multichoose_succ a v'
      have hmc_pos : 0 < Nat.multichoose a (u - 1) * Nat.multichoose a (v - 1) :=
        Nat.mul_pos (nat_multichoose_pos ha _) (nat_multichoose_pos ha _)
      refine Nat.lt_of_mul_lt_mul_left (a := u * v) ?_
      calc u * v * (Nat.multichoose a v * Nat.multichoose a (u - 1))
          = u * (v * Nat.multichoose a v) * Nat.multichoose a (u - 1) := by ring
        _ = (u * (a + v - 1)) * (Nat.multichoose a (u - 1) * Nat.multichoose a (v - 1)) := by
            rw [hid_v]; ring
        _ < (v * (a + u - 1)) * (Nat.multichoose a (u - 1) * Nat.multichoose a (v - 1)) := by
            refine Nat.mul_lt_mul_of_pos_right ?_ hmc_pos
            zify [show 1 ≤ a + v by omega, show 1 ≤ a + u by omega]
            nlinarith
        _ = v * ((a + u - 1) * Nat.multichoose a (u - 1)) * Nat.multichoose a (v - 1) := by ring
        _ = v * (u * Nat.multichoose a u) * Nat.multichoose a (v - 1) := by rw [← hid_u]
        _ = u * v * (Nat.multichoose a (v - 1) * Nat.multichoose a u) := by ring
    · have hzero : mEntry a m (i + 1) k = 0 := by simp [mEntry, hik1]
      rw [hzero, mul_zero]
      exact Nat.mul_pos (mEntry_pos ha (by omega)) (mEntry_pos ha hik)
  · have hzero : mEntry a m (i + 1) k = 0 := by simp [mEntry, show ¬ (i + 1 + k ≤ m) by omega]
    rw [hzero, mul_zero]
    exact Nat.mul_pos (mEntry_pos ha (by omega)) (mEntry_pos ha hik)

private lemma mEntry_shift_one {a m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (if r + s ≤ m + 2 then Nat.multichoose a (m + 2 - (r + s)) else 0) =
      mEntry a m (r - 1) (s - 1) := by
  simp only [mEntry]
  by_cases h : r - 1 + (s - 1) ≤ m
  · have h' : r + s ≤ m + 2 := by omega
    have hsub : m + 2 - (r + s) = m - (r - 1 + (s - 1)) := by omega
    simp [h, h', hsub]
  · have h' : ¬ (r + s ≤ m + 2) := by omega
    simp [h, h']

private lemma mEntry_shift_two {a m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (if r + s ≤ m + 1 then Nat.multichoose a (m + 1 - (r + s)) else 0) =
      mEntry a m (r - 1 + 1) (s - 1) := by
  simp only [mEntry]
  by_cases h : r - 1 + 1 + (s - 1) ≤ m
  · have h' : r + s ≤ m + 1 := by omega
    have hsub : m + 1 - (r + s) = m - (r - 1 + 1 + (s - 1)) := by omega
    simp [h, h', hsub]
  · have h' : ¬ (r + s ≤ m + 1) := by omega
    simp [h, h']

/-- **Section 2, Lemma 1**: for `1 ≤ a`, `1 ≤ i ≤ m + 1`, and
`1 ≤ j < k ≤ m + 1` (with `((a))_r = 0` for `r < 0`),
`((a))_{m+2-(i+k)} * ((a))_{m+1-(i+j)} ≥ ((a))_{m+2-(i+j)} * ((a))_{m+1-(i+k)}`. -/
theorem multichoose_cross_le {a m i j k : ℕ} (ha : 1 ≤ a) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hjk : j < k) :
    (if i + j ≤ m + 2 then Nat.multichoose a (m + 2 - (i + j)) else 0) *
        (if i + k ≤ m + 1 then Nat.multichoose a (m + 1 - (i + k)) else 0) ≤
      (if i + k ≤ m + 2 then Nat.multichoose a (m + 2 - (i + k)) else 0) *
        (if i + j ≤ m + 1 then Nat.multichoose a (m + 1 - (i + j)) else 0) := by
  rw [mEntry_shift_one hi hj, mEntry_shift_two hi (by omega),
    mEntry_shift_one hi (by omega), mEntry_shift_two hi hj,
    mul_comm (mEntry a m (i - 1) (k - 1))]
  exact mEntry_minor_le (m := m) (i := i - 1) (j := j - 1) (k := k - 1) ha (by omega)

/-- **Section 2, Lemma 1 (strict form)**: when `1 < a` and
`k ≤ m + 2 - i`, the inequality in `multichoose_cross_le` is strict. -/
theorem multichoose_cross_lt {a m i j k : ℕ} (ha : 1 < a) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hjk : j < k) (hik : i + k ≤ m + 2) :
    (if i + j ≤ m + 2 then Nat.multichoose a (m + 2 - (i + j)) else 0) *
        (if i + k ≤ m + 1 then Nat.multichoose a (m + 1 - (i + k)) else 0) <
      (if i + k ≤ m + 2 then Nat.multichoose a (m + 2 - (i + k)) else 0) *
        (if i + j ≤ m + 1 then Nat.multichoose a (m + 1 - (i + j)) else 0) := by
  rw [mEntry_shift_one hi hj, mEntry_shift_two hi (by omega),
    mEntry_shift_one hi (by omega), mEntry_shift_two hi hj,
    mul_comm (mEntry a m (i - 1) (k - 1))]
  exact mEntry_minor_lt (m := m) (i := i - 1) (j := j - 1) (k := k - 1)
    (by omega) (by omega) (by omega) (Or.inl ha)

end MinorInequality

/-! ### Ratio-Reversing Action of $\Lambda_m(a)$ (Lemma 2 and Corollary 1) -/

section RatioReversal

private lemma cross_le_of_ratio_le {m : ℕ} {X Y : Fin (m + 1) → ℝ}
    (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hratio : ∀ (i : ℕ) (hi : i < m),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m),
      X ⟨k, by omega⟩ * Y ⟨j, by omega⟩ ≤ X ⟨j, by omega⟩ * Y ⟨k, by omega⟩ := by
  intro j k hjk hk
  revert hk
  induction hjk with
  | refl =>
    intro _
    exact le_rfl
  | @step r hjr ih =>
    intro hk
    have hj_lt : j < m + 1 := Nat.lt_succ_of_le (le_trans hjr (Nat.le_of_succ_le hk))
    have h1 := ih (by omega)
    have h2 : X ⟨r + 1, by omega⟩ * Y ⟨r, by omega⟩ ≤
        X ⟨r, by omega⟩ * Y ⟨r + 1, by omega⟩ := by
      have hdiv := hratio r (by omega)
      rw [div_le_div_iff₀ (hY ⟨r + 1, by omega⟩) (hX ⟨r + 1, by omega⟩)] at hdiv
      linarith
    have hXr : 0 < X ⟨r, by omega⟩ := hX ⟨r, by omega⟩
    have hYr : 0 < Y ⟨r, by omega⟩ := hY ⟨r, by omega⟩
    have hmul : (X ⟨r, by omega⟩ * Y ⟨r, by omega⟩) *
        (X ⟨r + 1, by omega⟩ * Y ⟨j, hj_lt⟩) ≤
        (X ⟨r, by omega⟩ * Y ⟨r, by omega⟩) *
        (X ⟨j, hj_lt⟩ * Y ⟨r + 1, by omega⟩) := by
      calc (X ⟨r, by omega⟩ * Y ⟨r, by omega⟩) * (X ⟨r + 1, by omega⟩ * Y ⟨j, hj_lt⟩)
          = (X ⟨r + 1, by omega⟩ * Y ⟨r, by omega⟩) * (X ⟨r, by omega⟩ * Y ⟨j, hj_lt⟩) := by ring
        _ ≤ (X ⟨r, by omega⟩ * Y ⟨r + 1, by omega⟩) * (X ⟨j, hj_lt⟩ * Y ⟨r, by omega⟩) := by
            refine mul_le_mul h2 h1 ?_ ?_
            · exact mul_nonneg (hX ⟨r, by omega⟩).le (hY ⟨j, hj_lt⟩).le
            · exact mul_nonneg (hX ⟨r, by omega⟩).le (hY ⟨r + 1, by omega⟩).le
        _ = (X ⟨r, by omega⟩ * Y ⟨r, by omega⟩) * (X ⟨j, hj_lt⟩ * Y ⟨r + 1, by omega⟩) := by ring
    exact le_of_mul_le_mul_left hmul (mul_pos hXr hYr)

private lemma cross_lt_of_ratio_zero_lt {m : ℕ} (hm : 1 ≤ m) {X Y : Fin (m + 1) → ℝ}
    (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hratio : ∀ (i : ℕ) (hi : i < m),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩)
    (hstrict0 : Y ⟨0, by omega⟩ / Y ⟨1, by omega⟩ < X ⟨0, by omega⟩ / X ⟨1, by omega⟩) :
    ∀ {k : ℕ}, 0 < k → ∀ (hk : k ≤ m),
      X ⟨k, by omega⟩ * Y ⟨0, by omega⟩ < X ⟨0, by omega⟩ * Y ⟨k, by omega⟩ := by
  intro k hk0 hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk0
  subst hr
  induction r with
  | zero =>
    rw [div_lt_div_iff₀ (hY ⟨1, by omega⟩) (hX ⟨1, by omega⟩)] at hstrict0
    simp only [zero_add]
    rw [mul_comm (X ⟨1, by omega⟩)]
    exact hstrict0
  | succ r ih =>
    have h1 := ih (by omega) (by omega)
    have h2 : X ⟨r + 2, by omega⟩ * Y ⟨r + 1, by omega⟩ ≤
        X ⟨r + 1, by omega⟩ * Y ⟨r + 2, by omega⟩ := by
      have hdiv := hratio (r + 1) (by omega)
      rw [div_le_div_iff₀ (hY ⟨r + 2, by omega⟩) (hX ⟨r + 2, by omega⟩)] at hdiv
      linarith
    have hXr : 0 < X ⟨r + 1, by omega⟩ := hX ⟨r + 1, by omega⟩
    have hYr : 0 < Y ⟨r + 1, by omega⟩ := hY ⟨r + 1, by omega⟩
    have hmul : (X ⟨r + 1, by omega⟩ * Y ⟨r + 1, by omega⟩) *
        (X ⟨r + 2, by omega⟩ * Y ⟨0, by omega⟩) <
        (X ⟨r + 1, by omega⟩ * Y ⟨r + 1, by omega⟩) *
        (X ⟨0, by omega⟩ * Y ⟨r + 2, by omega⟩) := by
      calc (X ⟨r + 1, by omega⟩ * Y ⟨r + 1, by omega⟩) *
            (X ⟨r + 2, by omega⟩ * Y ⟨0, by omega⟩)
          = (X ⟨r + 2, by omega⟩ * Y ⟨r + 1, by omega⟩) *
              (X ⟨r + 1, by omega⟩ * Y ⟨0, by omega⟩) := by ring
        _ ≤ (X ⟨r + 1, by omega⟩ * Y ⟨r + 2, by omega⟩) *
              (X ⟨r + 1, by omega⟩ * Y ⟨0, by omega⟩) :=
            mul_le_mul_of_nonneg_right h2 (mul_pos hXr (hY ⟨0, by omega⟩)).le
        _ < (X ⟨r + 1, by omega⟩ * Y ⟨r + 2, by omega⟩) *
              (X ⟨0, by omega⟩ * Y ⟨r + 1, by omega⟩) :=
            mul_lt_mul_of_pos_left h1 (mul_pos hXr (hY ⟨r + 2, by omega⟩))
        _ = (X ⟨r + 1, by omega⟩ * Y ⟨r + 1, by omega⟩) *
              (X ⟨0, by omega⟩ * Y ⟨r + 2, by omega⟩) := by ring
    exact lt_of_mul_lt_mul_left hmul (mul_pos hXr hYr).le

private lemma lambdaMatrix_mulVec_pos {m a : ℕ} (ha : 1 ≤ a) {X : Fin (m + 1) → ℝ}
    (hX : ∀ k, 0 < X k) (i : Fin (m + 1)) :
    0 < (((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec X) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply]
  have hilt := i.isLt
  have h0 : 0 < (if i.val + (0 : Fin (m + 1)).val ≤ m then
      (Int.multichoose (a : ℤ) (m - (i.val + (0 : Fin (m + 1)).val)) : ℝ) else 0) * X 0 := by
    simp only [Fin.val_zero, add_zero, show i.val ≤ m by omega, ite_true, int_multichoose_natCast]
    exact mul_pos (Nat.cast_pos.mpr (nat_multichoose_pos ha _)) (hX 0)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 ≤ (if i.val + j.val ≤ m then
        (Int.multichoose (a : ℤ) (m - (i.val + j.val)) : ℝ) else 0) * X j := fun j _ ↦ by
    refine mul_nonneg ?_ (hX j).le
    split_ifs
    · simp only [int_multichoose_natCast]; exact Nat.cast_nonneg _
    · exact le_rfl
  simpa using lt_of_lt_of_le h0
    (Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
      (if i.val + j.val ≤ m then
        (Int.multichoose (a : ℤ) (m - (i.val + j.val)) : ℝ) else 0) * X j)
      hnonneg (Finset.mem_univ (0 : Fin (m + 1))))

private lemma double_sum_symm_eq {n : ℕ} (f : Fin n → Fin n → ℝ) :
    2 * ∑ j : Fin n, ∑ k : Fin n, f j k = ∑ j : Fin n, ∑ k : Fin n, (f j k + f k j) := by
  have hswap : ∑ j : Fin n, ∑ k : Fin n, f k j = ∑ j : Fin n, ∑ k : Fin n, f j k :=
    Finset.sum_comm
  calc 2 * ∑ j : Fin n, ∑ k : Fin n, f j k
      = (∑ j : Fin n, ∑ k : Fin n, f j k) + ∑ j : Fin n, ∑ k : Fin n, f k j := by
        rw [hswap]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n, (f j k + f k j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]

/-- **Section 2, Lemma 2 (weak form)**: multiplying two positive vectors
`X, Y` satisfying `Xᵢ / X_{i+1} ≥ Yᵢ / Y_{i+1} > 0` by `Λ_m(a)` (`1 ≤ a`) preserves positivity and
reverses all consecutive entry ratios: `Y'ᵢ / Y'_{i+1} ≥ X'ᵢ / X'_{i+1} > 0`. -/
theorem lambdaMatrix_mulVec_ratio_le {m a : ℕ} (ha : 1 ≤ a) {X Y : Fin (m + 1) → ℝ}
    (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hratio : ∀ (i : ℕ) (hi : i < m),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩) :
    let X' := ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec X
    let Y' := ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec Y
    (∀ k, 0 < X' k) ∧ (∀ k, 0 < Y' k) ∧
      ∀ (i : ℕ) (hi : i < m),
        X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩ ≤ Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩ := by
  intro X' Y'
  have hX' : ∀ k, 0 < X' k := fun k ↦ lambdaMatrix_mulVec_pos ha hX k
  have hY' : ∀ k, 0 < Y' k := fun k ↦ lambdaMatrix_mulVec_pos ha hY k
  refine ⟨hX', hY', fun i hi ↦ ?_⟩
  rw [div_le_div_iff₀ (hX' ⟨i + 1, by omega⟩) (hY' ⟨i + 1, by omega⟩)]
  have hentry : ∀ (r : Fin (m + 1)) (c : Fin (m + 1)),
      ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)) r c = (mEntry a m r.val c.val : ℝ) := by
    intro r c
    simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply, mEntry]
    split_ifs <;> simp [int_multichoose_natCast]
  let f : Fin (m + 1) → Fin (m + 1) → ℝ := fun j k ↦
    (mEntry a m i j.val : ℝ) * Y j * ((mEntry a m (i + 1) k.val : ℝ) * X k) -
      (mEntry a m i j.val : ℝ) * X j * ((mEntry a m (i + 1) k.val : ℝ) * Y k)
  have hdiff : Y' ⟨i, by omega⟩ * X' ⟨i + 1, by omega⟩ -
      X' ⟨i, by omega⟩ * Y' ⟨i + 1, by omega⟩ =
      ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
    simp only [X', Y', Matrix.mulVec, dotProduct, hentry]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpair : ∀ (j k : Fin (m + 1)), 0 ≤ f j k + f k j := by
    intro j k
    have hjlt := j.isLt
    have hklt := k.isLt
    rcases lt_trichotomy j.val k.val with hjk | hjk | hkj
    · have hfac : f j k + f k j =
          ((mEntry a m (i + 1) j.val : ℝ) * (mEntry a m i k.val : ℝ) -
            (mEntry a m i j.val : ℝ) * (mEntry a m (i + 1) k.val : ℝ)) *
          (X j * Y k - X k * Y j) := by dsimp [f]; ring
      rw [hfac]
      refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
      · exact_mod_cast mEntry_minor_le ha hjk
      · exact cross_le_of_ratio_le hX hY hratio hjk.le (by omega)
    · have heq : j = k := Fin.ext hjk
      subst heq
      have hzero : f j j + f j j = 0 := by dsimp [f]; ring
      rw [hzero]
    · have hfac2 : f j k + f k j =
          ((mEntry a m (i + 1) k.val : ℝ) * (mEntry a m i j.val : ℝ) -
            (mEntry a m i k.val : ℝ) * (mEntry a m (i + 1) j.val : ℝ)) *
          (X k * Y j - X j * Y k) := by dsimp [f]; ring
      rw [hfac2]
      refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
      · exact_mod_cast mEntry_minor_le ha hkj
      · exact cross_le_of_ratio_le hX hY hratio hkj.le (by omega)
  have hsum_nonneg : 0 ≤ ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
    have h2 : 0 ≤ 2 * ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
      rw [double_sum_symm_eq f]
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hpair j k
    linarith
  linarith

/-- **Section 2, Lemma 2 (strict form)**: if additionally `X₀ / X₁ > Y₀ / Y₁`,
then `Y'ᵢ / Y'_{i+1} > X'ᵢ / X'_{i+1}` strictly for every `0 ≤ i < m`. -/
theorem lambdaMatrix_mulVec_ratio_lt {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) {X Y : Fin (m + 1) → ℝ}
    (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hratio : ∀ (i : ℕ) (hi : i < m),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩)
    (hstrict0 : Y ⟨0, by omega⟩ / Y ⟨1, by omega⟩ < X ⟨0, by omega⟩ / X ⟨1, by omega⟩) :
    let X' := ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec X
    let Y' := ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec Y
    ∀ (i : ℕ) (hi : i < m),
      X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩ < Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩ := by
  intro X' Y' i hi
  have hX' : ∀ k, 0 < X' k := fun k ↦ lambdaMatrix_mulVec_pos ha hX k
  have hY' : ∀ k, 0 < Y' k := fun k ↦ lambdaMatrix_mulVec_pos ha hY k
  rw [div_lt_div_iff₀ (hX' ⟨i + 1, by omega⟩) (hY' ⟨i + 1, by omega⟩)]
  have hentry : ∀ (r : Fin (m + 1)) (c : Fin (m + 1)),
      ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)) r c = (mEntry a m r.val c.val : ℝ) := by
    intro r c
    simp only [Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply, mEntry]
    split_ifs <;> simp [int_multichoose_natCast]
  let f : Fin (m + 1) → Fin (m + 1) → ℝ := fun j k ↦
    (mEntry a m i j.val : ℝ) * Y j * ((mEntry a m (i + 1) k.val : ℝ) * X k) -
      (mEntry a m i j.val : ℝ) * X j * ((mEntry a m (i + 1) k.val : ℝ) * Y k)
  have hdiff : Y' ⟨i, by omega⟩ * X' ⟨i + 1, by omega⟩ -
      X' ⟨i, by omega⟩ * Y' ⟨i + 1, by omega⟩ =
      ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
    simp only [X', Y', Matrix.mulVec, dotProduct, hentry]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpair : ∀ (j k : Fin (m + 1)), 0 ≤ f j k + f k j := by
    intro j k
    have hjlt := j.isLt
    have hklt := k.isLt
    rcases lt_trichotomy j.val k.val with hjk | hjk | hkj
    · have hfac : f j k + f k j =
          ((mEntry a m (i + 1) j.val : ℝ) * (mEntry a m i k.val : ℝ) -
            (mEntry a m i j.val : ℝ) * (mEntry a m (i + 1) k.val : ℝ)) *
          (X j * Y k - X k * Y j) := by dsimp [f]; ring
      rw [hfac]
      refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
      · exact_mod_cast mEntry_minor_le ha hjk
      · exact cross_le_of_ratio_le hX hY hratio hjk.le (by omega)
    · have heq : j = k := Fin.ext hjk
      subst heq
      have hzero : f j j + f j j = 0 := by dsimp [f]; ring
      rw [hzero]
    · have hfac2 : f j k + f k j =
          ((mEntry a m (i + 1) k.val : ℝ) * (mEntry a m i j.val : ℝ) -
            (mEntry a m i k.val : ℝ) * (mEntry a m (i + 1) j.val : ℝ)) *
          (X k * Y j - X j * Y k) := by dsimp [f]; ring
      rw [hfac2]
      refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
      · exact_mod_cast mEntry_minor_le ha hkj
      · exact cross_le_of_ratio_le hX hY hratio hkj.le (by omega)
  let j₀ : Fin (m + 1) := ⟨0, by omega⟩
  let k₀ : Fin (m + 1) := ⟨m - i, by omega⟩
  have hpair_pos : 0 < f j₀ k₀ + f k₀ j₀ := by
    have hfac : f j₀ k₀ + f k₀ j₀ =
        ((mEntry a m (i + 1) 0 : ℝ) * (mEntry a m i (m - i) : ℝ) -
          (mEntry a m i 0 : ℝ) * (mEntry a m (i + 1) (m - i) : ℝ)) *
        (X ⟨0, by omega⟩ * Y ⟨m - i, by omega⟩ - X ⟨m - i, by omega⟩ * Y ⟨0, by omega⟩) := by
      dsimp [f, j₀, k₀]; ring
    rw [hfac]
    refine mul_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)
    · exact_mod_cast mEntry_minor_lt (m := m) (i := i) (j := 0) (k := m - i)
        ha (by omega) (by omega) (Or.inr (by omega))
    · exact cross_lt_of_ratio_zero_lt hm hX hY hratio hstrict0 (by omega) (by omega)
  have hsum_pos : 0 < ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
    have h2 : 0 < 2 * ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), f j k := by
      rw [double_sum_symm_eq f]
      have houter : 0 < ∑ k : Fin (m + 1), (f j₀ k + f k j₀) :=
        lt_of_lt_of_le hpair_pos (Finset.single_le_sum (fun k _ ↦ hpair j₀ k) (Finset.mem_univ k₀))
      exact lt_of_lt_of_le houter
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hpair j k)
          (Finset.mem_univ j₀))
    linarith
  linarith

/-- **Section 2, Corollary 1**: multiplying positive vectors `X, Y` by a finite
product `M = Λ_m(a₁) ⋯ Λ_m(aₙ)` (`1 ≤ aᵢ`) preserves the ratio order when `n` is even and
reverses it when `n` is odd, strictly when `n ≥ 1` (`l ≠ []`) and `X₀ / X₁ > Y₀ / Y₁`. -/
theorem prodLambdaMatrix_mulVec_ratio {m : ℕ} {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
    {X Y : Fin (m + 1) → ℝ} (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hratio : ∀ (i : ℕ) (hi : i < m),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩) :
    let X' := ((prodLambdaMatrix m l).map (Int.castRingHom ℝ)).mulVec X
    let Y' := ((prodLambdaMatrix m l).map (Int.castRingHom ℝ)).mulVec Y
    (∀ k, 0 < X' k) ∧ (∀ k, 0 < Y' k) ∧
      (Even l.length → ∀ (i : ℕ) (hi : i < m),
        Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩ ≤ X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩) ∧
      (Odd l.length → ∀ (i : ℕ) (hi : i < m),
        X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩ ≤ Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩) ∧
      (l ≠ [] → ∀ (hm : 1 ≤ m),
        Y ⟨0, by omega⟩ / Y ⟨1, by omega⟩ < X ⟨0, by omega⟩ / X ⟨1, by omega⟩ →
          (Even l.length → ∀ (i : ℕ) (hi : i < m),
            Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩ < X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩) ∧
          (Odd l.length → ∀ (i : ℕ) (hi : i < m),
            X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩ <
              Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩)) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hX
    · simpa using hY
    · intro _ i hi; simpa using hratio i hi
    · intro hodd; simp at hodd
    · intro hne; exact absurd rfl hne
  | cons a rest ih =>
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    obtain ⟨hXr, hYr, heven_r, hodd_r, hst_r⟩ := ih hrest
    set X₁ := ((prodLambdaMatrix m rest).map (Int.castRingHom ℝ)).mulVec X
    set Y₁ := ((prodLambdaMatrix m rest).map (Int.castRingHom ℝ)).mulVec Y
    have hmul_eq : ∀ v : Fin (m + 1) → ℝ,
        ((prodLambdaMatrix m (a :: rest)).map (Int.castRingHom ℝ)).mulVec v =
          ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec
            (((prodLambdaMatrix m rest).map (Int.castRingHom ℝ)).mulVec v) := fun v ↦ by
      rw [prodLambdaMatrix_cons, Matrix.map_mul, Matrix.mulVec_mulVec]
    dsimp only
    rw [hmul_eq X, hmul_eq Y]
    have hX₂ : ∀ k, 0 < ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec X₁ k :=
      fun k ↦ lambdaMatrix_mulVec_pos ha hXr k
    have hY₂ : ∀ k, 0 < ((lambdaMatrix m (a : ℤ)).map (Int.castRingHom ℝ)).mulVec Y₁ k :=
      fun k ↦ lambdaMatrix_mulVec_pos ha hYr k
    refine ⟨hX₂, hY₂, ?_, ?_, ?_⟩
    · intro heven
      have hodd : Odd rest.length := by
        rw [List.length_cons, Nat.even_add_one] at heven
        exact Nat.not_even_iff_odd.mp heven
      exact (lambdaMatrix_mulVec_ratio_le ha hYr hXr (hodd_r hodd)).2.2
    · intro hodd
      have heven : Even rest.length := by
        rw [List.length_cons, Nat.odd_add_one] at hodd
        exact Nat.not_odd_iff_even.mp hodd
      exact (lambdaMatrix_mulVec_ratio_le ha hXr hYr (heven_r heven)).2.2
    · intro _ hm hst0
      cases rest with
      | nil =>
        refine ⟨fun heven ↦ by simp at heven, fun _ i hi ↦ ?_⟩
        have h1 :
            Matrix.map (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (Int.castRingHom ℝ) = 1 := by
          ext a b; simp [Matrix.one_apply]
        rw [prodLambdaMatrix_nil, h1, Matrix.one_mulVec, Matrix.one_mulVec]
        exact lambdaMatrix_mulVec_ratio_lt hm ha hX hY hratio hst0 i hi
      | cons b rest' =>
        have hne_r : b :: rest' ≠ [] := List.cons_ne_nil b rest'
        refine ⟨?_, ?_⟩
        · intro heven i hi
          have hodd : Odd (b :: rest').length := by
            rw [List.length_cons, Nat.even_add_one] at heven
            exact Nat.not_even_iff_odd.mp heven
          exact lambdaMatrix_mulVec_ratio_lt hm ha hYr hXr (hodd_r hodd)
            ((hst_r hne_r hm hst0).2 hodd 0 hm) i hi
        · intro hodd i hi
          have heven : Even (b :: rest').length := by
            rw [List.length_cons, Nat.odd_add_one] at hodd
            exact Nat.not_odd_iff_even.mp hodd
          exact lambdaMatrix_mulVec_ratio_lt hm ha hXr hYr (heven_r heven)
            ((hst_r hne_r hm hst0).1 heven 0 hm) i hi

/-- **Section 2, Corollary 1 (`m = 1` strict form)**: when `m = 1`, `i = 0` is the only index, so
strictness `Y₀ / Y₁ < X₀ / X₁` propagates for all `l : List ℕ` (including `l = []`). -/
theorem prodLambdaMatrix_mulVec_ratio_of_m_one {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
    {X Y : Fin 2 → ℝ} (hX : ∀ k, 0 < X k) (hY : ∀ k, 0 < Y k)
    (hstrict0 : Y 0 / Y 1 < X 0 / X 1) :
    let X' := ((prodLambdaMatrix 1 l).map (Int.castRingHom ℝ)).mulVec X
    let Y' := ((prodLambdaMatrix 1 l).map (Int.castRingHom ℝ)).mulVec Y
    (∀ k, 0 < X' k) ∧ (∀ k, 0 < Y' k) ∧
      (Even l.length → Y' 0 / Y' 1 < X' 0 / X' 1) ∧
      (Odd l.length → X' 0 / X' 1 < Y' 0 / Y' 1) := by
  have hratio : ∀ (i : ℕ) (hi : i < 1),
      Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩ := by
    intro i hi
    have : i = 0 := by omega
    subst this
    exact hstrict0.le
  obtain ⟨hXp, hYp, _, _, hst⟩ := prodLambdaMatrix_mulVec_ratio hl hX hY hratio
  dsimp only
  refine ⟨hXp, hYp, ?_, ?_⟩
  · intro heven
    cases l with
    | nil =>
      have h1 : Matrix.map (1 : Matrix (Fin 2) (Fin 2) ℤ) (Int.castRingHom ℝ) = 1 := by
        ext a b; simp [Matrix.one_apply]
      simpa [prodLambdaMatrix_nil, h1] using hstrict0
    | cons a rest =>
      exact (hst (List.cons_ne_nil a rest) (by omega) hstrict0).1 heven 0 (by omega)
  · intro hodd
    cases l with
    | nil => simp at hodd
    | cons a rest =>
      exact (hst (List.cons_ne_nil a rest) (by omega) hstrict0).2 hodd 0 (by omega)

/-- **Section 2, Corollary 1 (`n = 0` counterexample for `m ≥ 2`)**: when `l = []` (`M = I`) and
`m ≥ 2`, assuming only `Y₀ / Y₁ < X₀ / X₁` together with weak inequalities `Yᵢ / Yᵢ₊₁ ≤ Xᵢ / Xᵢ₊₁`
does not imply strict inequality `Y'ᵢ / Y'ᵢ₊₁ < X'ᵢ / X'ᵢ₊₁` for all `0 ≤ i < m`. -/
theorem prodLambdaMatrix_nil_strict_counterexample {m : ℕ} (hm : 2 ≤ m) :
    ∃ X Y : Fin (m + 1) → ℝ,
      (∀ k, 0 < X k) ∧ (∀ k, 0 < Y k) ∧
      (∀ (i : ℕ) (hi : i < m),
        Y ⟨i, by omega⟩ / Y ⟨i + 1, by omega⟩ ≤ X ⟨i, by omega⟩ / X ⟨i + 1, by omega⟩) ∧
      Y ⟨0, by omega⟩ / Y ⟨1, by omega⟩ < X ⟨0, by omega⟩ / X ⟨1, by omega⟩ ∧
      let X' := ((prodLambdaMatrix m []).map (Int.castRingHom ℝ)).mulVec X
      let Y' := ((prodLambdaMatrix m []).map (Int.castRingHom ℝ)).mulVec Y
      Even ([] : List ℕ).length ∧
      ¬ ∀ (i : ℕ) (hi : i < m),
        Y' ⟨i, by omega⟩ / Y' ⟨i + 1, by omega⟩ < X' ⟨i, by omega⟩ / X' ⟨i + 1, by omega⟩ := by
  let X : Fin (m + 1) → ℝ := fun k ↦ if k.val = 0 then 2 else 1
  let Y : Fin (m + 1) → ℝ := fun _ ↦ 1
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [X]; split_ifs <;> norm_num
  · intro k; dsimp [Y]; norm_num
  · intro i hi
    dsimp [X, Y]
    cases i with
    | zero => norm_num
    | succ j => norm_num
  · dsimp [X, Y]; norm_num
  · simp
  · intro hforall
    have h1 : Matrix.map (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (Int.castRingHom ℝ) = 1 := by
      ext a b; simp [Matrix.one_apply]
    have hlt := hforall 1 (by omega)
    simp only [prodLambdaMatrix_nil, h1, Matrix.one_mulVec, X, Y] at hlt
    norm_num at hlt

end RatioReversal

/-! ### Consecutive Ratio Bounds and Multichoose Bracketing (Lemma 3, Corollaries 2 and 3) -/

section RatioBounds

/-- **Section 2, Lemma 3 (integer case)**: for `1 ≤ n` (`n : ℕ`) and
`1 ≤ i ≤ m`, `r_{i,m}(n) / r_{i-1,m}(n) = (n - 1 + i) / i`. -/
theorem higherCF_ratio_eq_of_nat (m : ℕ) {n i : ℕ} (hn : 1 ≤ n) (hi0 : 1 ≤ i) (hi : i ≤ m) :
    higherCF i m (n : ℝ) / higherCF (i - 1) m (n : ℝ) =
      ((n : ℝ) - 1 + (i : ℝ)) / (i : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi0
  subst hk
  rw [Nat.add_sub_cancel, ← Int.cast_natCast n, higherCF_int (k + 1) m (n : ℤ) hi,
    higherCF_int k m (n : ℤ) (by omega), int_multichoose_natCast, int_multichoose_natCast,
    Int.cast_natCast, Int.cast_natCast]
  have hid : ((k + 1 : ℕ) : ℝ) * (Nat.multichoose n (k + 1) : ℝ) =
      ((n + k : ℕ) : ℝ) * (Nat.multichoose n k : ℝ) := by
    exact_mod_cast nat_succ_mul_multichoose_succ n k
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmc_ne : (Nat.multichoose n k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (nat_multichoose_pos hn k)).ne'
  rw [div_eq_div_iff hmc_ne hk_ne, mul_comm _ ((k + 1 : ℕ) : ℝ), hid]
  push_cast
  ring

private lemma higherCF_ratio_gt_lower_of_not_int (m : ℕ) {i : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hx_not_int : Int.fract x ≠ 0) (hi0 : 1 ≤ i) (hi : i ≤ m) :
    ((⌊x⌋ : ℝ) - 1 + (i : ℝ)) / (i : ℝ) < higherCF i m x / higherCF (i - 1) m x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi0
  subst hk
  rw [Nat.add_sub_cancel]
  have hfl1 : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
  have hn₀ : 1 ≤ n₀ := by omega
  set x' : ℝ := (Int.fract x)⁻¹
  have hfr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx_not_int)
  have hx'_gt1 : 1 < x' := (one_lt_inv₀ hfr_pos).mpr (Int.fract_lt_one x)
  have hrm_pos : 0 < higherCF m m x' := higherCF_pos_of_one_le m m hx'_gt1.le le_rfl
  have hrec1 := higherCF_rec (k + 1) m hi hx_not_int
  have hrec0 := higherCF_rec k m (by omega) hx_not_int
  dsimp only at hrec1 hrec0
  rw [hrec1, hrec0, div_div_div_cancel_right₀ hrm_pos.ne']
  have hexp : ∀ (r : ℕ) (hr : r ≤ m),
      (((lambdaMatrix m ⌊x⌋).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
        ⟨m - r, by omega⟩ =
        ∑ j ∈ Finset.range (r + 1),
          (Nat.multichoose n₀ j : ℝ) * higherCF (m - (r - j)) m x' := by
    intro r hr
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, lambdaMatrix_apply,
      higherCFVec_def]
    have hbi : ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m - r + c.val ≤ m),
        (Int.multichoose ⌊x⌋ (m - (m - r + c.val)) : ℝ) * higherCF (m - c.val) m x' =
        ∑ j ∈ Finset.range (r + 1),
          (Nat.multichoose n₀ j : ℝ) * higherCF (m - (r - j)) m x' := by
      refine Finset.sum_bij (fun c _ ↦ m - (m - r + c.val)) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_range]; omega
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨⟨r - j, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp; omega
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [hn₀_eq, int_multichoose_natCast, Int.cast_natCast]
        have hidx : m - (r - (m - (m - r + c.val))) = m - c.val := by omega
        rw [hidx]
    convert hbi using 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp_all
  rw [hexp (k + 1) hi, hexp k (by omega), Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.multichoose_zero_right, Nat.cast_one, one_mul,
    Nat.succ_sub_succ_eq_sub]
  have hden_pos :
      0 < ∑ j ∈ Finset.range (k + 1),
        (Nat.multichoose n₀ j : ℝ) * higherCF (m - (k - j)) m x' := by
    refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_pos (Nat.cast_pos.mpr (nat_multichoose_pos hn₀ j))
      (higherCF_pos_of_one_le (m - (k - j)) m hx'_gt1.le (by omega))
  have hr_pos : 0 < higherCF (m - (k + 1)) m x' :=
    higherCF_pos_of_one_le (m - (k + 1)) m hx'_gt1.le (by omega)
  have hterm_ge : ∀ j ∈ Finset.range (k + 1),
      (((⌊x⌋ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
        ((Nat.multichoose n₀ j : ℝ) * higherCF (m - (k - j)) m x') ≤
      (Nat.multichoose n₀ (j + 1) : ℝ) * higherCF (m - (k - j)) m x' := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcf_nn : 0 ≤ higherCF (m - (k - j)) m x' :=
      (higherCF_pos_of_one_le (m - (k - j)) m hx'_gt1.le (by omega)).le
    have hcoeff : (((⌊x⌋ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
        (Nat.multichoose n₀ j : ℝ) ≤ (Nat.multichoose n₀ (j + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      have hid : ((j + 1 : ℕ) : ℝ) * (Nat.multichoose n₀ (j + 1) : ℝ) =
          ((n₀ + j : ℕ) : ℝ) * (Nat.multichoose n₀ j : ℝ) := by
        exact_mod_cast nat_succ_mul_multichoose_succ n₀ j
      have hfl_cast : (⌊x⌋ : ℝ) = (n₀ : ℝ) := by rw [hn₀_eq, Int.cast_natCast]
      rw [hfl_cast]
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      refine le_of_mul_le_mul_left ?_ hj1_pos
      calc ((j + 1 : ℕ) : ℝ) * (((n₀ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) * (Nat.multichoose n₀ j : ℝ))
          = (((j + 1 : ℕ) : ℝ) * ((n₀ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ))) *
              (Nat.multichoose n₀ j : ℝ) := by ring
        _ ≤ (((n₀ + j : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Nat.multichoose n₀ j : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hn₀_real : (1 : ℝ) ≤ (n₀ : ℝ) := Nat.one_le_cast.mpr hn₀
            have hj_real : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj_le
            push_cast
            nlinarith
        _ = (((n₀ + j : ℕ) : ℝ) * (Nat.multichoose n₀ j : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.multichoose n₀ (j + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            rw [← hid]; ring
    calc (((⌊x⌋ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
          ((Nat.multichoose n₀ j : ℝ) * higherCF (m - (k - j)) m x')
        = ((((⌊x⌋ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
            (Nat.multichoose n₀ j : ℝ)) * higherCF (m - (k - j)) m x' := by ring
      _ ≤ (Nat.multichoose n₀ (j + 1) : ℝ) * higherCF (m - (k - j)) m x' :=
          mul_le_mul_of_nonneg_right hcoeff hcf_nn
  have hsum_le : (((⌊x⌋ : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
      (∑ j ∈ Finset.range (k + 1),
        (Nat.multichoose n₀ j : ℝ) * higherCF (m - (k - j)) m x') ≤
      ∑ j ∈ Finset.range (k + 1),
        (Nat.multichoose n₀ (j + 1) : ℝ) * higherCF (m - (k - j)) m x' := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_ge
  rw [lt_div_iff₀ hden_pos]
  linarith

private lemma higherCF_ratio_gt_one_of_one_le (m : ℕ) {i : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hi0 : 1 ≤ i) (hi : i ≤ m) :
    1 ≤ higherCF i m x / higherCF (i - 1) m x := by
  have hfl : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by
    exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hx) : 1 ≤ ⌊x⌋)
  have hbound : 1 ≤ ((⌊x⌋ : ℝ) - 1 + (i : ℝ)) / (i : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hi0)]
    linarith
  by_cases hfr : Int.fract x = 0
  · have hx_int : x = (⌊x⌋ : ℝ) := by
      have h := Int.floor_add_fract x
      rw [hfr, add_zero] at h
      exact h.symm
    have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
    have hn₀ : 1 ≤ n₀ := by omega
    have hx_nat : x = (n₀ : ℝ) := by rw [hx_int, hn₀_eq, Int.cast_natCast]
    rw [hx_nat, higherCF_ratio_eq_of_nat m hn₀ hi0 hi]
    rw [hn₀_eq, Int.cast_natCast] at hbound
    exact hbound
  · exact le_trans hbound (higherCF_ratio_gt_lower_of_not_int m hx hfr hi0 hi).le

/-- **Section 2, Lemma 3 (non-integer strict bounds)**: for `1 ≤ x` with
`Int.fract x ≠ 0` and `1 ≤ i ≤ m`,
`(⌊x⌋ - 1 + i) / i < r_{i,m}(x) / r_{i-1,m}(x) < (⌊x⌋ + i) / i`. -/
theorem higherCF_ratio_lt_of_not_int (m : ℕ) {i : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hx_not_int : Int.fract x ≠ 0) (hi0 : 1 ≤ i) (hi : i ≤ m) :
    ((⌊x⌋ : ℝ) - 1 + (i : ℝ)) / (i : ℝ) < higherCF i m x / higherCF (i - 1) m x ∧
      higherCF i m x / higherCF (i - 1) m x < ((⌊x⌋ : ℝ) + (i : ℝ)) / (i : ℝ) := by
  refine ⟨higherCF_ratio_gt_lower_of_not_int m hx hx_not_int hi0 hi, ?_⟩
  have hm : 1 ≤ m := by omega
  have hfl1 : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
  have hn₀ : 1 ≤ n₀ := by omega
  set x' : ℝ := (Int.fract x)⁻¹
  have hfr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx_not_int)
  have hx'_gt1 : 1 < x' := (one_lt_inv₀ hfr_pos).mpr (Int.fract_lt_one x)
  let V : Fin (m + 1) → ℝ := fun _ ↦ 1
  have hCF_pos : ∀ k : Fin (m + 1), 0 < higherCFVec m x' k := fun k ↦ by
    have hklt := k.isLt
    simp only [higherCFVec_def]
    exact higherCF_pos_of_one_le (m - k.val) m hx'_gt1.le (by omega)
  have hratio_ge : ∀ (r : ℕ) (hr : r < m),
      V ⟨r, by omega⟩ / V ⟨r + 1, by omega⟩ ≤
        higherCFVec m x' ⟨r, by omega⟩ / higherCFVec m x' ⟨r + 1, by omega⟩ := by
    intro r hr
    simp only [V, div_one, higherCFVec_def, show m - (r + 1) = m - r - 1 by omega]
    exact higherCF_ratio_gt_one_of_one_le m hx'_gt1.le (by omega) (by omega)
  have hstrict0 : V ⟨0, by omega⟩ / V ⟨1, by omega⟩ <
      higherCFVec m x' ⟨0, by omega⟩ / higherCFVec m x' ⟨1, by omega⟩ := by
    simp only [V, div_one, higherCFVec_def, tsub_zero]
    have h1 : (1 : ℝ) ≤ ((⌊x'⌋ : ℝ) - 1 + (m : ℝ)) / (m : ℝ) := by
      have hfl' : (1 : ℝ) ≤ (⌊x'⌋ : ℝ) := by
        exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hx'_gt1.le) : 1 ≤ ⌊x'⌋)
      rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    by_cases hfr' : Int.fract x' = 0
    · have hx'_int : x' = (⌊x'⌋ : ℝ) := by
        have h := Int.floor_add_fract x'
        rw [hfr', add_zero] at h
        exact h.symm
      have hfl'_pos : 2 ≤ ⌊x'⌋ := by
        by_contra hlt
        have hle1 : ⌊x'⌋ ≤ 1 := by omega
        have hfl'_ge1 : 1 ≤ ⌊x'⌋ := Int.le_floor.mpr (by exact_mod_cast hx'_gt1.le)
        have heq1 : ⌊x'⌋ = 1 := by omega
        rw [heq1, Int.cast_one] at hx'_int
        linarith
      obtain ⟨n', hn'_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x'⌋)
      have hn'2 : 2 ≤ n' := by omega
      have hx'_nat : x' = (n' : ℝ) := by rw [hx'_int, hn'_eq, Int.cast_natCast]
      rw [hx'_nat, higherCF_ratio_eq_of_nat m (by omega : 1 ≤ n') hm le_rfl,
        one_lt_div (Nat.cast_pos.mpr hm)]
      have hn'_real : (2 : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hn'2
      linarith
    · exact lt_of_le_of_lt h1 (higherCF_ratio_gt_lower_of_not_int m hx'_gt1.le hfr' hm le_rfl)
  have hrev := lambdaMatrix_mulVec_ratio_lt hm hn₀ hCF_pos (fun _ ↦ zero_lt_one) hratio_ge hstrict0
    (m - i) (by omega)
  have hrec_ratio :
      (((lambdaMatrix m (n₀ : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
          ⟨m - i, by omega⟩ /
        (((lambdaMatrix m (n₀ : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
          ⟨m - i + 1, by omega⟩ =
      higherCF i m x / higherCF (i - 1) m x := by
    have hrm_pos : 0 < higherCF m m x' := higherCF_pos_of_one_le m m hx'_gt1.le le_rfl
    have hr1 := higherCF_rec i m hi hx_not_int
    have hr0 := higherCF_rec (i - 1) m (by omega) hx_not_int
    dsimp only at hr1 hr0
    rw [hr1, hr0, div_div_div_cancel_right₀ hrm_pos.ne', hn₀_eq]
    congr 2; ext; simp; omega
  have hV_ratio :
      (((lambdaMatrix m (n₀ : ℤ)).map (Int.castRingHom ℝ)).mulVec V) ⟨m - i, by omega⟩ /
        (((lambdaMatrix m (n₀ : ℤ)).map (Int.castRingHom ℝ)).mulVec V) ⟨m - i + 1, by omega⟩ =
      ((⌊x⌋ : ℝ) + (i : ℝ)) / (i : ℝ) := by
    have hV_entry : ∀ (r : ℕ) (hr : r ≤ m),
        (((lambdaMatrix m (n₀ : ℤ)).map (Int.castRingHom ℝ)).mulVec V) ⟨m - r, by omega⟩ =
          (Nat.multichoose (n₀ + 1) r : ℝ) := by
      intro r hr
      simp only [V, Matrix.mulVec, dotProduct, mul_one, Matrix.map_apply, Int.coe_castRingHom,
        lambdaMatrix_apply]
      have hbi : ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m - r + c.val ≤ m),
          (Int.multichoose (n₀ : ℤ) (m - (m - r + c.val)) : ℝ) =
          ∑ j ∈ Finset.range (r + 1), (Int.multichoose (n₀ : ℤ) j : ℝ) := by
        refine Finset.sum_bij (fun c _ ↦ m - (m - r + c.val)) ?_ ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [Finset.mem_range]; omega
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          ext; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨⟨r - j, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · simp; omega
        · intro c _; rfl
      have hconv : (∑ c : Fin (m + 1), if m - r + c.val ≤ m then
          (Int.multichoose (n₀ : ℤ) (m - (m - r + c.val)) : ℝ) else 0) =
          ∑ j ∈ Finset.range (r + 1), (Int.multichoose (n₀ : ℤ) j : ℝ) := by
        convert hbi using 1
        rw [Finset.sum_filter]
      simp_rw [Int.cast_ite, Int.cast_zero]
      rw [hconv, ← Int.cast_sum, sum_range_int_multichoose,
        show (n₀ : ℤ) + 1 = ((n₀ + 1 : ℕ) : ℤ) by omega, int_multichoose_natCast,
        Int.cast_natCast]
    have hidx1 : (⟨m - i + 1, by omega⟩ : Fin (m + 1)) = ⟨m - (i - 1), by omega⟩ := by
      ext; simp; omega
    rw [hidx1, hV_entry i hi, hV_entry (i - 1) (by omega), hn₀_eq, Int.cast_natCast]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi0
    subst hk
    rw [Nat.add_sub_cancel]
    have hid : ((k + 1 : ℕ) : ℝ) * (Nat.multichoose (n₀ + 1) (k + 1) : ℝ) =
        ((n₀ + 1 + k : ℕ) : ℝ) * (Nat.multichoose (n₀ + 1) k : ℝ) := by
      exact_mod_cast nat_succ_mul_multichoose_succ (n₀ + 1) k
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmc_ne : (Nat.multichoose (n₀ + 1) k : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (nat_multichoose_pos (by omega) k)).ne'
    rw [div_eq_div_iff hmc_ne hk_ne, mul_comm _ ((k + 1 : ℕ) : ℝ), hid]
    push_cast
    ring
  rw [hrec_ratio, hV_ratio] at hrev
  exact hrev

/-- **Section 2, Lemma 3 (combined form)**: for `1 ≤ x` and `1 ≤ i ≤ m`,
`(⌊x⌋ - 1 + i) / i ≤ r_{i,m}(x) / r_{i-1,m}(x) < (⌊x⌋ + i) / i`. -/
theorem higherCF_ratio_bounds (m : ℕ) {i : ℕ} {x : ℝ} (hx : 1 ≤ x) (hi0 : 1 ≤ i) (hi : i ≤ m) :
    ((⌊x⌋ : ℝ) - 1 + (i : ℝ)) / (i : ℝ) ≤ higherCF i m x / higherCF (i - 1) m x ∧
      higherCF i m x / higherCF (i - 1) m x < ((⌊x⌋ : ℝ) + (i : ℝ)) / (i : ℝ) := by
  by_cases hfr : Int.fract x = 0
  · have hx_int : x = (⌊x⌋ : ℝ) := by
      have h := Int.floor_add_fract x
      rw [hfr, add_zero] at h
      exact h.symm
    have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
    have hn₀ : 1 ≤ n₀ := by omega
    have hx_nat : x = (n₀ : ℝ) := by rw [hx_int, hn₀_eq, Int.cast_natCast]
    rw [hx_nat, higherCF_ratio_eq_of_nat m hn₀ hi0 hi, Int.floor_natCast, Int.cast_natCast]
    refine ⟨le_rfl, ?_⟩
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hi0) (Nat.cast_pos.mpr hi0)]
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi0
    nlinarith
  · obtain ⟨h1, h2⟩ := higherCF_ratio_lt_of_not_int m hx hfr hi0 hi
    exact ⟨h1.le, h2⟩

/-- **Section 2, Corollary 2**: for `1 ≤ x` and `0 ≤ j < k ≤ m`,
`multichoose ⌊x⌋ k / multichoose ⌊x⌋ j ≤ r_{k,m}(x) / r_{j,m}(x) <
  multichoose (⌊x⌋ + 1) k / multichoose (⌊x⌋ + 1) j`, with strict lower bound iff `x ∉ ℤ`. -/
theorem higherCF_div_bounds (m : ℕ) {j k : ℕ} {x : ℝ} (hx : 1 ≤ x) (hjk : j < k) (hk : k ≤ m) :
    let a₁ : ℕ := ⌊x⌋.toNat
    (Nat.multichoose a₁ k : ℝ) / (Nat.multichoose a₁ j : ℝ) ≤ higherCF k m x / higherCF j m x ∧
      (Int.fract x ≠ 0 →
        (Nat.multichoose a₁ k : ℝ) / (Nat.multichoose a₁ j : ℝ) <
          higherCF k m x / higherCF j m x) ∧
      higherCF k m x / higherCF j m x <
        (Nat.multichoose (a₁ + 1) k : ℝ) / (Nat.multichoose (a₁ + 1) j : ℝ) := by
  intro a₁
  have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  have ha₁ : 1 ≤ a₁ := by omega
  have ha₁_cast : (a₁ : ℝ) = (⌊x⌋ : ℝ) := by
    have : (a₁ : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hstep_id : ∀ (r : ℕ) (hr : r + 1 ≤ m),
      (Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ r : ℝ) =
        ((⌊x⌋ : ℝ) - 1 + ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) ∧
      (Nat.multichoose (a₁ + 1) (r + 1) : ℝ) / (Nat.multichoose (a₁ + 1) r : ℝ) =
        ((⌊x⌋ : ℝ) + ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) := by
    intro r hr
    refine ⟨?_, ?_⟩
    · have h := higherCF_ratio_eq_of_nat m ha₁ (by omega : 1 ≤ r + 1) hr
      rw [Nat.add_sub_cancel, ← Int.cast_natCast a₁,
        higherCF_int (r + 1) m (a₁ : ℤ) hr, higherCF_int r m (a₁ : ℤ) (by omega),
        int_multichoose_natCast, int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast] at h
      rw [h]
      simp only [Int.cast_natCast, ha₁_cast]
    · have h := higherCF_ratio_eq_of_nat m (by omega : 1 ≤ a₁ + 1) (by omega : 1 ≤ r + 1) hr
      rw [Nat.add_sub_cancel, ← Int.cast_natCast (a₁ + 1),
        higherCF_int (r + 1) m ((a₁ + 1 : ℕ) : ℤ) hr,
        higherCF_int r m ((a₁ + 1 : ℕ) : ℤ) (by omega),
        int_multichoose_natCast, int_multichoose_natCast, Int.cast_natCast, Int.cast_natCast] at h
      rw [h]
      push_cast [ha₁_cast]
      ring
  revert hk
  induction hjk with
  | refl =>
    intro hk
    have h1 := higherCF_ratio_bounds m hx (by omega : 1 ≤ j + 1) hk
    obtain ⟨hid1, hid2⟩ := hstep_id j hk
    rw [hid1, hid2]
    refine ⟨h1.1, fun hfr ↦ (higherCF_ratio_lt_of_not_int m hx hfr (by omega) hk).1, h1.2⟩
  | @step r hjr ih =>
    intro hk
    have hj_le : j ≤ m := le_trans (Nat.le_of_lt hjr) (Nat.le_of_succ_le hk)
    obtain ⟨ih_le, ih_st, ih_lt⟩ := ih (by omega)
    have hr1 := higherCF_ratio_bounds m hx (by omega : 1 ≤ r + 1) hk
    obtain ⟨hid1, hid2⟩ := hstep_id r hk
    have htel_l : (Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ j : ℝ) =
        ((Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ r : ℝ)) *
          ((Nat.multichoose a₁ r : ℝ) / (Nat.multichoose a₁ j : ℝ)) := by
      have hne : (Nat.multichoose a₁ r : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (nat_multichoose_pos ha₁ r)).ne'
      field_simp [hne]
    have htel_m : higherCF (r + 1) m x / higherCF j m x =
        (higherCF (r + 1) m x / higherCF r m x) * (higherCF r m x / higherCF j m x) := by
      have hne : higherCF r m x ≠ 0 := (higherCF_pos_of_one_le r m hx (by omega)).ne'
      field_simp [hne]
    have htel_u : (Nat.multichoose (a₁ + 1) (r + 1) : ℝ) / (Nat.multichoose (a₁ + 1) j : ℝ) =
        ((Nat.multichoose (a₁ + 1) (r + 1) : ℝ) / (Nat.multichoose (a₁ + 1) r : ℝ)) *
          ((Nat.multichoose (a₁ + 1) r : ℝ) / (Nat.multichoose (a₁ + 1) j : ℝ)) := by
      have hne : (Nat.multichoose (a₁ + 1) r : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (nat_multichoose_pos (by omega) r)).ne'
      field_simp [hne]
    have hstep_le : (Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ r : ℝ) ≤
        higherCF (r + 1) m x / higherCF r m x := by
      rw [hid1]; exact hr1.1
    have hstep_lt : higherCF (r + 1) m x / higherCF r m x <
        (Nat.multichoose (a₁ + 1) (r + 1) : ℝ) / (Nat.multichoose (a₁ + 1) r : ℝ) := by
      rw [hid2]; exact hr1.2
    have hnn1 : 0 ≤ (Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ r : ℝ) := by positivity
    have hnn2 : 0 ≤ (Nat.multichoose a₁ r : ℝ) / (Nat.multichoose a₁ j : ℝ) := by positivity
    have hpos3 : 0 < higherCF (r + 1) m x / higherCF r m x :=
      div_pos (higherCF_pos_of_one_le (r + 1) m hx hk) (higherCF_pos_of_one_le r m hx (by omega))
    have hnn4 : 0 ≤ higherCF r m x / higherCF j m x :=
      div_nonneg (higherCF_pos_of_one_le r m hx (by omega)).le
        (higherCF_pos_of_one_le j m hx hj_le).le
    refine ⟨?_, ?_, ?_⟩
    · rw [htel_l, htel_m]
      exact mul_le_mul hstep_le ih_le hnn2 (le_trans hnn1 hstep_le)
    · intro hfr
      rw [htel_l, htel_m]
      calc ((Nat.multichoose a₁ (r + 1) : ℝ) / (Nat.multichoose a₁ r : ℝ)) *
            ((Nat.multichoose a₁ r : ℝ) / (Nat.multichoose a₁ j : ℝ))
          ≤ (higherCF (r + 1) m x / higherCF r m x) *
              ((Nat.multichoose a₁ r : ℝ) / (Nat.multichoose a₁ j : ℝ)) :=
            mul_le_mul_of_nonneg_right hstep_le hnn2
        _ < (higherCF (r + 1) m x / higherCF r m x) *
              (higherCF r m x / higherCF j m x) :=
            mul_lt_mul_of_pos_left (ih_st hfr) hpos3
    · rw [htel_m, htel_u]
      exact mul_lt_mul'' hstep_lt ih_lt hpos3.le hnn4

/-- **Section 2, Corollary 2 (`j = 0` specialization)**: for `1 ≤ x` and
`1 ≤ k ≤ m`, `multichoose ⌊x⌋ k ≤ r_{k,m}(x) < multichoose (⌊x⌋ + 1) k`. -/
theorem higherCF_bounds (m : ℕ) {k : ℕ} {x : ℝ} (hx : 1 ≤ x) (hk0 : 1 ≤ k) (hk : k ≤ m) :
    let a₁ : ℕ := ⌊x⌋.toNat
    (Nat.multichoose a₁ k : ℝ) ≤ higherCF k m x ∧
      higherCF k m x < (Nat.multichoose (a₁ + 1) k : ℝ) := by
  have h := higherCF_div_bounds m hx hk0 hk
  dsimp only at h
  simp only [Nat.multichoose_zero_right, Nat.cast_one, div_one, higherCF_zero] at h
  exact ⟨h.1, h.2.2⟩

/-- **Section 2, Corollary 3**: if `1 ≤ x`, `1 ≤ y`, and `⌊x⌋ < ⌊y⌋`, then
`r_{j,m}(x) / r_{j-1,m}(x) < r_{j,m}(y) / r_{j-1,m}(y)` for all `1 ≤ j ≤ m`. -/
theorem higherCF_ratio_lt_of_floor_lt (m : ℕ) {j : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hfl : ⌊x⌋ < ⌊y⌋) (hj0 : 1 ≤ j) (hj : j ≤ m) :
    higherCF j m x / higherCF (j - 1) m x < higherCF j m y / higherCF (j - 1) m y := by
  have hx_lt := (higherCF_ratio_bounds m hx hj0 hj).2
  have hy_ge := (higherCF_ratio_bounds m hy hj0 hj).1
  have hmid : ((⌊x⌋ : ℝ) + (j : ℝ)) / (j : ℝ) ≤ ((⌊y⌋ : ℝ) - 1 + (j : ℝ)) / (j : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hj0) (Nat.cast_pos.mpr hj0)]
    have hfl_real : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ ⌊y⌋)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
    nlinarith
  exact lt_of_lt_of_le hx_lt (le_trans hmid hy_ge)

end RatioBounds

/-! ### Strict Monotonicity on $[1, \infty)$ (Lemma 4 and Theorem 1) -/

section MonotonicityIciOne

private lemma higherCF_ratio_lt_by_digit_depth (m : ℕ) :
    ∀ (N : ℕ) {x y : ℝ}, 1 ≤ x → x < y →
      (⌊x⌋ < ⌊y⌋ ∨ ∃ k, 1 ≤ k ∧ k ≤ N ∧ cfDigit (Int.fract x) k ≠ cfDigit (Int.fract y) k) →
      ∀ i : ℕ, 1 ≤ i → i ≤ m →
        higherCF i m x / higherCF (i - 1) m x < higherCF i m y / higherCF (i - 1) m y
  | 0, x, y, hx, hy, hcond, i, hi0, hi => by
    have hy1 : 1 ≤ y := le_trans hx hy.le
    rcases hcond with hfl | ⟨k, hk1, hk0, _⟩
    · exact higherCF_ratio_lt_of_floor_lt m hx hy1 hfl hi0 hi
    · omega
  | N + 1, x, y, hx, hy, hcond, i, hi0, hi => by
    have hy1 : 1 ≤ y := le_trans hx hy.le
    by_cases hfl : ⌊x⌋ < ⌊y⌋
    · exact higherCF_ratio_lt_of_floor_lt m hx hy1 hfl hi0 hi
    · have hfl_le : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_le_floor hy.le
      have hfl_eq : ⌊x⌋ = ⌊y⌋ := by omega
      have hfr_lt : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, hfl_eq]; linarith
      have hy_fr_pos : 0 < Int.fract y := lt_of_le_of_lt (Int.fract_nonneg x) hfr_lt
      have hy_not_int : Int.fract y ≠ 0 := hy_fr_pos.ne'
      by_cases hx_fr : Int.fract x = 0
      · have hx_int : x = (⌊y⌋ : ℝ) := by
          have h := Int.floor_add_fract x
          rw [hx_fr, add_zero, hfl_eq] at h
          exact h.symm
        have hfl_pos : 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy1)
        obtain ⟨n₀, hn₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊y⌋)
        have hn₀ : 1 ≤ n₀ := by omega
        rw [hx_int, hn₀_eq, Int.cast_natCast, higherCF_ratio_eq_of_nat m hn₀ hi0 hi]
        have hy_gt := (higherCF_ratio_lt_of_not_int m hy1 hy_not_int hi0 hi).1
        rw [hn₀_eq, Int.cast_natCast] at hy_gt
        exact hy_gt
      · have hx_fr_pos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx_fr)
        set x' : ℝ := (Int.fract x)⁻¹
        set y' : ℝ := (Int.fract y)⁻¹
        have hx'_gt1 : 1 < x' := (one_lt_inv₀ hx_fr_pos).mpr (Int.fract_lt_one x)
        have hy'_gt1 : 1 < y' := (one_lt_inv₀ hy_fr_pos).mpr (Int.fract_lt_one y)
        have hy'_lt_x' : y' < x' := inv_strictAnti₀ hx_fr_pos hfr_lt
        have hx'_fl : ⌊x'⌋ = (cfDigit (Int.fract x) 1 : ℤ) := by
          rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
            Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
        have hy'_fl : ⌊y'⌋ = (cfDigit (Int.fract y) 1 : ℤ) := by
          rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_eq_floor_inv,
            Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
        have hdig_shift_x :
            ∀ j : ℕ, cfDigit (Int.fract x') (j + 1) = cfDigit (Int.fract x) (j + 2) := fun j ↦ by
          dsimp [x']; rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap]
        have hdig_shift_y :
            ∀ j : ℕ, cfDigit (Int.fract y') (j + 1) = cfDigit (Int.fract y) (j + 2) := fun j ↦ by
          dsimp [y']; rw [← gaussMap_eq_fract_inv, cfDigit_gaussMap]
        have hcond' : ⌊y'⌋ < ⌊x'⌋ ∨
            ∃ k, 1 ≤ k ∧ k ≤ N ∧ cfDigit (Int.fract y') k ≠ cfDigit (Int.fract x') k := by
          rcases hcond with hfl' | ⟨k, hk1, hkN, hdig⟩
          · exact absurd hfl' hfl
          · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk1
            subst hr
            cases r with
            | zero =>
              left
              have hle : ⌊y'⌋ ≤ ⌊x'⌋ := Int.floor_le_floor hy'_lt_x'.le
              rw [hx'_fl, hy'_fl] at hle ⊢
              have hne : (cfDigit (Int.fract y) 1 : ℤ) ≠ (cfDigit (Int.fract x) 1 : ℤ) :=
                fun h ↦ hdig (by exact_mod_cast h.symm)
              omega
            | succ r =>
              right
              refine ⟨r + 1, by omega, by omega, ?_⟩
              rw [hdig_shift_y r, hdig_shift_x r]
              exact Ne.symm hdig
        have hih : ∀ (j : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ m),
            higherCF j m y' / higherCF (j - 1) m y' <
              higherCF j m x' / higherCF (j - 1) m x' :=
          fun j hj0 hj ↦ higherCF_ratio_lt_by_digit_depth m N hy'_gt1.le hy'_lt_x' hcond' j hj0 hj
        have hfl_nat : 1 ≤ ⌊x⌋.toNat := by
          have : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
          omega
        have ha_cast : (⌊x⌋.toNat : ℤ) = ⌊x⌋ :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
        have hCF_pos : ∀ (z : ℝ) (_ : 1 ≤ z) (k : Fin (m + 1)), 0 < higherCFVec m z k := by
          intro z hz k
          have hklt := k.isLt
          simp only [higherCFVec_def]
          exact higherCF_pos_of_one_le (m - k.val) m hz (by omega)
        have hratio_le : ∀ (r : ℕ) (hr : r < m),
            higherCFVec m y' ⟨r, by omega⟩ / higherCFVec m y' ⟨r + 1, by omega⟩ ≤
              higherCFVec m x' ⟨r, by omega⟩ / higherCFVec m x' ⟨r + 1, by omega⟩ := by
          intro r hr
          simp only [higherCFVec_def, show m - (r + 1) = m - r - 1 by omega]
          exact (hih (m - r) (by omega) (by omega)).le
        have hst0 : higherCFVec m y' ⟨0, by omega⟩ / higherCFVec m y' ⟨1, by omega⟩ <
            higherCFVec m x' ⟨0, by omega⟩ / higherCFVec m x' ⟨1, by omega⟩ := by
          simp only [higherCFVec_def, tsub_zero]
          exact hih m (by omega) le_rfl
        have hrev := lambdaMatrix_mulVec_ratio_lt (by omega : 1 ≤ m) hfl_nat
          (hCF_pos x' hx'_gt1.le) (hCF_pos y' hy'_gt1.le) hratio_le hst0 (m - i) (by omega)
        have hrec_x :
            (((lambdaMatrix m (⌊x⌋.toNat : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
                ⟨m - i, by omega⟩ /
              (((lambdaMatrix m (⌊x⌋.toNat : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m x'))
                ⟨m - i + 1, by omega⟩ =
              higherCF i m x / higherCF (i - 1) m x := by
          have hrm_pos : 0 < higherCF m m x' := higherCF_pos_of_one_le m m hx'_gt1.le le_rfl
          have hr1 := higherCF_rec i m hi hx_fr
          have hr0 := higherCF_rec (i - 1) m (by omega) hx_fr
          dsimp only at hr1 hr0
          rw [hr1, hr0, div_div_div_cancel_right₀ hrm_pos.ne', ha_cast]
          congr 2; ext; simp; omega
        have hrec_y :
            (((lambdaMatrix m (⌊x⌋.toNat : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m y'))
                ⟨m - i, by omega⟩ /
              (((lambdaMatrix m (⌊x⌋.toNat : ℤ)).map (Int.castRingHom ℝ)).mulVec (higherCFVec m y'))
                ⟨m - i + 1, by omega⟩ =
              higherCF i m y / higherCF (i - 1) m y := by
          have hrm_pos : 0 < higherCF m m y' := higherCF_pos_of_one_le m m hy'_gt1.le le_rfl
          have hr1 := higherCF_rec i m hi hy_not_int
          have hr0 := higherCF_rec (i - 1) m (by omega) hy_not_int
          dsimp only at hr1 hr0
          rw [hr1, hr0, div_div_div_cancel_right₀ hrm_pos.ne', ha_cast, hfl_eq]
          congr 2; ext; simp; omega
        rw [hrec_x, hrec_y] at hrev
        exact hrev

private lemma exists_cfDigit_ne_of_fract_ne {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (huv : u ≠ v) :
    ∃ k : ℕ, 1 ≤ k ∧ cfDigit u k ≠ cfDigit v k := by
  by_contra hall
  push Not at hall
  have h1 : ∀ k, 1 ≤ k → cfDigit u k = cfDigit v k := hall
  apply huv
  by_cases hpos : ∀ k, 1 ≤ k → 1 ≤ cfDigit u k
  · have hpos_v : ∀ k, 1 ≤ k → 1 ≤ cfDigit v k := fun k hk ↦ by rw [← h1 k hk]; exact hpos k hk
    rw [eq_infEvalInt_of_one_le_cfDigit ⟨hu0, hu1⟩ hpos,
      eq_infEvalInt_of_one_le_cfDigit ⟨hv0, hv1⟩ hpos_v]
    have ht1 := tendsto_finEvalInt 0 hpos
    have ht2 := tendsto_finEvalInt 0 hpos_v
    have heq_seq : (fun n ↦ finEvalInt 0 (cfDigit u) n) = fun n ↦ finEvalInt 0 (cfDigit v) n := by
      ext n
      exact finEvalInt_congr 0 fun k hk _ ↦ h1 k hk
    have ht1' : Tendsto (fun n ↦ finEvalInt 0 (cfDigit v) n) atTop (𝓝 (infEvalInt 0 (cfDigit u))) :=
      heq_seq ▸ ht1
    exact tendsto_nhds_unique ht1' ht2
  · push Not at hpos
    obtain ⟨n, hn1, hnlt⟩ := hpos
    have hnu : cfDigit u n = 0 := by omega
    have hnv : cfDigit v n = 0 := by rw [← h1 n hn1]; exact hnu
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hn1
    subst hr
    have hgu : gaussMap^[r + 1] u = 0 := by
      have hgr : gaussMap^[r] u = 0 := by
        by_contra hne
        have hmem := iterate_gaussMap_mem_Ico ⟨hu0, hu1⟩ r
        have hp : 0 < gaussMap^[r] u := lt_of_le_of_ne hmem.1 (Ne.symm hne)
        have hge := (one_le_cfDigit_succ_iff ⟨hu0, hu1⟩ r).mpr hp
        omega
      rw [Function.iterate_succ_apply', hgr, gaussMap_eq_fract_inv]
      simp
    have hgv : gaussMap^[r + 1] v = 0 := by
      have hgr : gaussMap^[r] v = 0 := by
        by_contra hne
        have hmem := iterate_gaussMap_mem_Ico ⟨hv0, hv1⟩ r
        have hp : 0 < gaussMap^[r] v := lt_of_le_of_ne hmem.1 (Ne.symm hne)
        have hge := (one_le_cfDigit_succ_iff ⟨hv0, hv1⟩ r).mpr hp
        omega
      rw [Function.iterate_succ_apply', hgr, gaussMap_eq_fract_inv]
      simp
    have heq_u := eq_foldr_gaussBranch_cfDigit ⟨hu0, hu1⟩ (r + 1)
    have heq_v := eq_foldr_gaussBranch_cfDigit ⟨hv0, hv1⟩ (r + 1)
    rw [hgu] at heq_u
    rw [hgv] at heq_v
    rw [heq_u, heq_v]
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    exact congrArg (Nat.cast : ℕ → ℝ) (h1 (j + 1) (by omega))

/-- **Section 2, Lemma 4**: for all `1 ≤ m` and `1 ≤ i ≤ m`, the ratio map
`x ↦ r_{i,m}(x) / r_{i-1,m}(x)` is strictly increasing on `[1, ∞)`. -/
theorem higherCF_ratio_strictMonoOn (m : ℕ) {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ m) :
    StrictMonoOn (fun x ↦ higherCF i m x / higherCF (i - 1) m x) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hcond : ∃ N : ℕ, ⌊x⌋ < ⌊y⌋ ∨
      ∃ k, 1 ≤ k ∧ k ≤ N ∧ cfDigit (Int.fract x) k ≠ cfDigit (Int.fract y) k := by
    by_cases hfl : ⌊x⌋ < ⌊y⌋
    · exact ⟨0, Or.inl hfl⟩
    · have hfl_le : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_le_floor hxy.le
      have hfl_eq : ⌊x⌋ = ⌊y⌋ := by omega
      have hfr_ne : Int.fract x ≠ Int.fract y := by
        intro heq
        have hx' := Int.floor_add_fract x
        have hy' := Int.floor_add_fract y
        rw [hfl_eq, heq] at hx'
        linarith
      obtain ⟨k, hk1, hdig⟩ := exists_cfDigit_ne_of_fract_ne
        (Int.fract_nonneg x) (Int.fract_lt_one x)
        (Int.fract_nonneg y) (Int.fract_lt_one y) hfr_ne
      exact ⟨k, Or.inr ⟨k, hk1, le_rfl, hdig⟩⟩
  obtain ⟨N, hN⟩ := hcond
  exact higherCF_ratio_lt_by_digit_depth m N hx hxy hN i hi0 hi

/-- **Section 2, Theorem 1 (first claim)**: for all `1 ≤ m` and `1 ≤ i ≤ m`,
`r_{i,m}` is strictly increasing on `[1, ∞)`. -/
theorem higherCF_strictMonoOn_Ici_one (m : ℕ) {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ m) :
    StrictMonoOn (higherCF i m) (Set.Ici 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi0
  subst hk
  clear hi0
  revert hi
  induction k with
  | zero =>
    intro hi x hx y hy hxy
    have h := higherCF_ratio_strictMonoOn m (i := 1) le_rfl hi hx hy hxy
    simpa using h
  | succ k ih =>
    intro hi x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hy1 : (1 : ℝ) ≤ y := Set.mem_Ici.mp hy
    have h1 := ih (by omega) hx hy hxy
    have h2 := higherCF_ratio_strictMonoOn m (i := k + 2) (by omega) hi hx hy hxy
    rw [show k + 2 - 1 = k + 1 by omega] at h2
    have hp1 : 0 < higherCF (k + 1) m x := higherCF_pos_of_one_le (k + 1) m hx1 (by omega)
    have hmul := mul_lt_mul'' h2 h1
      (div_nonneg (higherCF_pos_of_one_le (k + 2) m hx1 hi).le hp1.le) hp1.le
    rw [div_mul_cancel₀ _ hp1.ne',
      div_mul_cancel₀ _ (higherCF_pos_of_one_le (k + 1) m hy1 (by omega)).ne'] at hmul
    exact hmul

private lemma higherCF_div_strictMonoOn_Ici_one (m : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    StrictMonoOn (fun x ↦ higherCF j m x / higherCF i m x) (Set.Ici 1) := by
  revert hj
  induction hij with
  | refl =>
    intro hj x hx y hy hxy
    have h := higherCF_ratio_strictMonoOn m (i := i + 1) (by omega) hj hx hy hxy
    simpa using h
  | @step k hik ih =>
    intro hj x hx y hy hxy
    have hi_le : i ≤ m := le_trans (Nat.le_of_lt hik) (Nat.le_of_succ_le hj)
    have hx1 : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hy1 : (1 : ℝ) ≤ y := Set.mem_Ici.mp hy
    have h1 := ih (by omega) hx hy hxy
    have h2 := higherCF_ratio_strictMonoOn m (i := k + 1) (by omega) hj hx hy hxy
    rw [Nat.add_sub_cancel] at h2
    have hkx : higherCF k m x ≠ 0 := (higherCF_pos_of_one_le k m hx1 (by omega)).ne'
    have hky : higherCF k m y ≠ 0 := (higherCF_pos_of_one_le k m hy1 (by omega)).ne'
    have hmul := mul_lt_mul'' h2 h1
      (div_nonneg (higherCF_pos_of_one_le (k + 1) m hx1 hj).le
        (higherCF_pos_of_one_le k m hx1 (by omega)).le)
      (div_nonneg (higherCF_pos_of_one_le k m hx1 (by omega)).le
        (higherCF_pos_of_one_le i m hx1 hi_le).le)
    rw [div_mul_div_cancel₀ hkx, div_mul_div_cancel₀ hky] at hmul
    exact hmul

/-- **Section 2, Theorem 1 (second claim)**: for all `1 ≤ m` and `i < m`,
`x ↦ r_{m,m}(x) / r_{i,m}(x)` is strictly increasing on `[1, ∞)`. -/
theorem higherCF_top_div_strictMonoOn_Ici_one (m : ℕ) {i : ℕ} (hi : i < m) :
    StrictMonoOn (fun x ↦ higherCF m m x / higherCF i m x) (Set.Ici 1) :=
  higherCF_div_strictMonoOn_Ici_one m hi le_rfl

end MonotonicityIciOne

end Papers.arxiv_2401_12859
