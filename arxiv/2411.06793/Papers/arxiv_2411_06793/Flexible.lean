module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijian Lu, Xin Weng, Li Xiao, "Service
   Deployment in the On-Demand Economy: Employees, Contractors, or Both?", arXiv:2411.06793,
   https://arxiv.org/abs/2411.06793. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06793/README.md.
-/

public import Papers.arxiv_2411_06793.Model

/-!
# Dedicated-vs-Flexible Server Profit Equivalence

Formalizes Online Appendix Section EC-2 (Theorem `lem-flexible`) of Lu, Weng, and Xiao
(*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*,
`arXiv:2411.06793`), proving that flexible server job-assignment scheduling yields no higher
optimal platform profit than dedicated servers, in both the exact uniform-reservation model
(`optProfitFlexible_eq_optProfitH`) and the quadratic-cost relaxation
(`optProfitFlexibleQuad_eq_optProfitHQuad`).

## Main declarations

- `IsCustomerSplit.rev_le`: general quadratic revenue upper bound for any rational two-channel
  customer split with strictly positive channel lead times.
- `optProfitFlexible_le_optProfitH`, `optProfitFlexible_eq_optProfitH`: profit equivalence
  between flexible and dedicated systems in the exact uniform-reservation model.
- `optProfitFlexibleQuad_le_optProfitHQuad`, `optProfitFlexibleQuad_eq_optProfitHQuad`:
  profit equivalence in the quadratic-cost relaxation.

## Source correspondence

- Online Appendix Section EC-2 (`ec-sec-flexible`, Theorem `lem-flexible`,
  `main.tex` lines 2047–2095 and 2819–2888).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Set

private lemma price_le_of_unifProb_pos {V p u : ℝ} {A : Set ℝ}
    (hu : 0 < u) (hpos : 0 < unifProb A)
    (hA : ∀ θ ∈ A, 0 ≤ customerUtility V p u θ) :
    p ≤ V - unifProb A * u := by
  obtain ⟨θ₀, hθ₀A, hθ₀I⟩ := exists_mem_Ioc_of_unifProb_pos hpos
  have hu₀ := hA θ₀ hθ₀A
  rw [customerUtility_def] at hu₀
  have hdiv_nn : 0 ≤ (V - p) / u := div_nonneg (by nlinarith [hθ₀I.1]) hu.le
  by_contra hlt
  rw [not_le] at hlt
  have hdiv_lt : (V - p) / u < unifProb A := (div_lt_iff₀ hu).mpr (by linarith)
  let t : ℝ := ((V - p) / u + unifProb A) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht_lt : t < unifProb A := by dsimp [t]; linarith
  obtain ⟨θ, hθA, hθt, _⟩ := exists_mem_Icc_ge_of_unifProb ht0 ht_lt
  have huθ := hA θ hθA
  rw [customerUtility_def] at huθ
  have hdiv_θ : (V - p) / u < θ := lt_of_lt_of_le (by dsimp [t]; linarith) hθt
  have hmul : V - p < θ * u := (div_lt_iff₀ hu).mp hdiv_θ
  linarith

private lemma rev_le_of_lt {V p_s u_s p_o u_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s u_s p_o u_o A_s A_o) (hus : 0 < u_s) (hlt : u_s < u_o)
    (hx1 : 0 < unifProb A_s) (hx2 : 0 < unifProb A_o) :
    p_s * unifProb A_s + p_o * unifProb A_o ≤
      V * (unifProb A_s + unifProb A_o) -
        ((unifProb A_s) ^ 2 * u_s + 2 * unifProb A_s * unifProb A_o * min u_s u_o +
          (unifProb A_o) ^ 2 * u_o) := by
  have hdiff : 0 < u_o - u_s := sub_pos.mpr hlt
  obtain ⟨hs, ho⟩ := h.unifProb_of_lt hus hlt
  let x_1 := unifProb A_s
  let x_2 := unifProb A_o
  let θ₁ := (p_s - p_o) / (u_o - u_s)
  let θs := (V - p_s) / u_s
  let θo := (V - p_o) / u_o
  have hMpos : 0 < min (min θo θ₁) 1 := by
    by_contra hle
    have h0 : x_2 = 0 := ho.trans (max_eq_left (not_lt.mp hle))
    linarith [show 0 < x_2 from hx2]
  have hx2_eq : x_2 = min (min θo θ₁) 1 := ho.trans (max_eq_right hMpos.le)
  have hx2_le_θ1 : x_2 ≤ θ₁ := hx2_eq.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ1_pos : 0 < θ₁ := lt_of_lt_of_le hx2 hx2_le_θ1
  rw [max_eq_right hθ1_pos.le] at hs
  have hNpos : 0 < min θs 1 - θ₁ := by
    by_contra hle
    have h0 : x_1 = 0 := hs.trans (max_eq_left (not_lt.mp hle))
    linarith [show 0 < x_1 from hx1]
  have hx1_eq : x_1 = min θs 1 - θ₁ := hs.trans (max_eq_right hNpos.le)
  have hx1_le : x_1 ≤ θs - θ₁ := by linarith [min_le_left θs 1]
  have hsum_le : x_1 + x_2 ≤ θs := by linarith
  have hps : p_s ≤ V - (x_1 + x_2) * u_s := by
    have hdiv := (le_div_iff₀ hus).mp hsum_le
    linarith
  have hpo_diff : x_2 * (u_o - u_s) ≤ p_s - p_o := (le_div_iff₀ hdiff).mp hx2_le_θ1
  have hpo : p_o ≤ V - x_1 * u_s - x_2 * u_o := by linarith
  have hmul1 : p_s * x_1 ≤ (V - (x_1 + x_2) * u_s) * x_1 :=
    mul_le_mul_of_nonneg_right hps hx1.le
  have hmul2 : p_o * x_2 ≤ (V - x_1 * u_s - x_2 * u_o) * x_2 :=
    mul_le_mul_of_nonneg_right hpo hx2.le
  rw [min_eq_left hlt.le]
  calc p_s * x_1 + p_o * x_2
      ≤ (V - (x_1 + x_2) * u_s) * x_1 + (V - x_1 * u_s - x_2 * u_o) * x_2 :=
        add_le_add hmul1 hmul2
    _ = V * (x_1 + x_2) - (x_1 ^ 2 * u_s + 2 * x_1 * x_2 * u_s + x_2 ^ 2 * u_o) := by ring

/-- Revenue upper bound for any rational two-channel customer split with positive wait times. -/
theorem IsCustomerSplit.rev_le {V p_s u_s p_o u_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s u_s p_o u_o A_s A_o) (hus : 0 < u_s) (huo : 0 < u_o) :
    p_s * unifProb A_s + p_o * unifProb A_o ≤
      V * (unifProb A_s + unifProb A_o) -
        ((unifProb A_s) ^ 2 * u_s + 2 * unifProb A_s * unifProb A_o * min u_s u_o +
          (unifProb A_o) ^ 2 * u_o) := by
  set x_1 := unifProb A_s
  set x_2 := unifProb A_o
  rcases eq_or_lt_of_le (unifProb_nonneg A_s) with hx10 | hx1 <;>
    rcases eq_or_lt_of_le (unifProb_nonneg A_o) with hx20 | hx2
  · rw [show x_1 = 0 from hx10.symm, show x_2 = 0 from hx20.symm]; ring_nf; rfl
  · have hpo := price_le_of_unifProb_pos huo hx2 fun θ hθ ↦ (h.2.2.2.2.1 θ hθ).1
    have hmul := mul_le_mul_of_nonneg_right hpo hx2.le
    rw [show x_1 = 0 from hx10.symm]
    linarith
  · have hps := price_le_of_unifProb_pos hus hx1 fun θ hθ ↦ (h.2.2.2.1 θ hθ).1
    have hmul := mul_le_mul_of_nonneg_right hps hx1.le
    rw [show x_2 = 0 from hx20.symm]
    linarith
  · rcases lt_trichotomy u_s u_o with hlt | heq | hgt
    · exact rev_le_of_lt h hus hlt hx1 hx2
    · have hp_eq : p_s = p_o := by
        rcases lt_trichotomy p_s p_o with hltp | heqp | hgtp
        · exfalso; linarith [(h.unifProb_of_eq_of_lt heq hus hltp).2]
        · exact heqp
        · exfalso; linarith [(h.unifProb_of_eq_of_gt heq huo hgtp).1]
      have hunion : unifProb (A_s ∪ A_o) = x_1 + x_2 :=
        unifProb_union_of_disjoint h.2.1 h.2.2.1
      have hposU : 0 < unifProb (A_s ∪ A_o) := by linarith
      have hU : ∀ θ ∈ A_s ∪ A_o, 0 ≤ customerUtility V p_s u_s θ := by
        rintro θ (hθs | hθo)
        · exact (h.2.2.2.1 θ hθs).1
        · rw [heq, hp_eq]; exact (h.2.2.2.2.1 θ hθo).1
      have hps := price_le_of_unifProb_pos hus hposU hU
      rw [hunion] at hps
      have hmul := mul_le_mul_of_nonneg_right hps (add_nonneg hx1.le hx2.le)
      change p_s * x_1 + p_o * x_2 ≤ V * (x_1 + x_2) -
        (x_1 ^ 2 * u_s + 2 * x_1 * x_2 * min u_s u_o + x_2 ^ 2 * u_o)
      rw [← hp_eq, ← heq, min_self]
      nlinarith
    · have hswap := rev_le_of_lt h.swap huo hgt hx2 hx1
      rw [min_comm] at hswap
      linarith

private lemma flexible_split_of_le
    {V Λ p_s p_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 < Λ) (hqs : q_s ∈ Icc 0 1) (hqo : q_o ∈ Icc 0 1)
    (hWs : 0 < W_s) (hWo : 0 < W_o) (hW : W_s ≤ W_o)
    (hls : 0 < lam_s) (hlo : 0 < lam_o)
    (hsplit : IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
      p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o)
    (hls1 : lam_s1 = Λ * unifProb A_s) (hlo1 : lam_o1 = Λ * unifProb A_o)
    (hlams : lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1)
    (hlamo : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1) :
    ∃ p_s' p_o' A_s' A_o',
      IsCustomerSplit V p_s' W_s p_o' W_o A_s' A_o' ∧
      lam_s = Λ * unifProb A_s' ∧ lam_o = Λ * unifProb A_o' ∧
      p_s * lam_s1 + p_o * lam_o1 ≤ p_s' * lam_s + p_o' * lam_o := by
  let x_1 := unifProb A_s
  let x_2 := unifProb A_o
  let y_1 := lam_s / Λ
  let y_2 := lam_o / Λ
  have hx1 : 0 ≤ x_1 := unifProb_nonneg A_s
  have hx2 : 0 ≤ x_2 := unifProb_nonneg A_o
  have hxsum : x_1 + x_2 ≤ 1 := hsplit.unifProb_add_le_one
  have hy1 : 0 < y_1 := div_pos hls hΛ
  have hy2 : 0 < y_2 := div_pos hlo hΛ
  have hy1_eq : y_1 = (1 - q_s) * x_1 + q_o * x_2 := by
    dsimp [y_1, x_1, x_2]; rw [hlams, hls1, hlo1]; field_simp
  have hy2_eq : y_2 = q_s * x_1 + (1 - q_o) * x_2 := by
    dsimp [y_2, x_1, x_2]; rw [hlamo, hls1, hlo1]; field_simp
  have hysum : y_1 + y_2 = x_1 + x_2 := by rw [hy1_eq, hy2_eq]; ring
  have hysum_le : y_1 + y_2 ≤ 1 := hysum ▸ hxsum
  let p_s' := V - (y_1 + y_2) * W_s
  let p_o' := V - (y_1 * W_s + y_2 * W_o)
  let A_s' : Set ℝ := Ioc y_2 (y_1 + y_2)
  let A_o' : Set ℝ := Icc 0 y_2
  have hsplit' : IsCustomerSplit V p_s' W_s p_o' W_o A_s' A_o' := by
    refine ⟨measurableSet_Ioc, measurableSet_Icc,
      disjoint_left.mpr fun θ h1 h2 ↦ by linarith [h1.1, h2.2], ?_, ?_, ?_⟩
    · intro θ ⟨hθ1, hθ2⟩
      rw [customerUtility_def, customerUtility_def]
      refine ⟨by dsimp [p_s']; nlinarith, by dsimp [p_s', p_o']; nlinarith⟩
    · intro θ ⟨hθ1, hθ2⟩
      rw [customerUtility_def, customerUtility_def]
      refine ⟨by dsimp [p_o']; nlinarith, by dsimp [p_s', p_o']; nlinarith⟩
    · intro θ ⟨hθ0, _⟩ hns hno
      have hgt2 : y_2 < θ := by
        by_contra hle
        exact hno ⟨hθ0, not_lt.mp hle⟩
      have hgt12 : y_1 + y_2 < θ := by
        by_contra hle
        exact hns ⟨hgt2, not_lt.mp hle⟩
      rw [customerUtility_def, customerUtility_def]
      refine ⟨by dsimp [p_s']; nlinarith, ?_⟩
      dsimp [p_o']
      have hwo_s : (y_2 - θ) * W_o ≤ (y_2 - θ) * W_s :=
        mul_le_mul_of_nonpos_left hW (by linarith)
      nlinarith
  have hls' : lam_s = Λ * unifProb A_s' := by
    dsimp [A_s']
    rw [unifProb_Ioc, min_eq_left hysum_le, max_eq_right hy2.le,
      max_eq_right (by linarith : 0 ≤ y_1 + y_2 - y_2)]
    dsimp [y_1]
    field_simp
    ring
  have hlo' : lam_o = Λ * unifProb A_o' := by
    dsimp [A_o']
    rw [unifProb_Icc, min_eq_left (by linarith : y_2 ≤ 1), max_eq_right le_rfl, sub_zero,
      max_eq_right hy2.le]
    dsimp [y_2]
    field_simp
  let u_s := (1 - q_s) * W_s + q_s * W_o
  let u_o := q_o * W_s + (1 - q_o) * W_o
  have hus : 0 < u_s := by dsimp [u_s]; nlinarith [hqs.1, hqs.2]
  have huo : 0 < u_o := by dsimp [u_o]; nlinarith [hqo.1, hqo.2]
  have hrev := hsplit.rev_le hus huo
  change p_s * x_1 + p_o * x_2 ≤ V * (x_1 + x_2) -
    (x_1 ^ 2 * u_s + 2 * x_1 * x_2 * min u_s u_o + x_2 ^ 2 * u_o) at hrev
  have hqs_nn : 0 ≤ q_s := hqs.1
  have h1qs_nn : 0 ≤ 1 - q_s := sub_nonneg.mpr hqs.2
  have hqo_nn : 0 ≤ q_o := hqo.1
  have h1qo_nn : 0 ≤ 1 - q_o := sub_nonneg.mpr hqo.2
  have hW_nn : 0 ≤ W_o - W_s := sub_nonneg.mpr hW
  have hquad_le : p_s * x_1 + p_o * x_2 ≤ p_s' * y_1 + p_o' * y_2 := by
    have hrhs : p_s' * y_1 + p_o' * y_2 =
        V * (y_1 + y_2) - (y_1 ^ 2 * W_s + 2 * y_1 * y_2 * W_s + y_2 ^ 2 * W_o) := by
      dsimp [p_s', p_o']; ring
    rw [hysum] at hrhs
    rcases le_total u_s u_o with hu | hu
    · rw [min_eq_left hu] at hrev
      have hid : (x_1 ^ 2 * u_s + 2 * x_1 * x_2 * u_s + x_2 ^ 2 * u_o) -
          (y_1 ^ 2 * W_s + 2 * y_1 * y_2 * W_s + y_2 ^ 2 * W_o) =
          (W_o - W_s) * (q_s * (1 - q_s) * x_1 ^ 2 + 2 * q_s * q_o * x_1 * x_2 +
            q_o * (1 - q_o) * x_2 ^ 2) := by
        dsimp [u_s, u_o]; rw [hy1_eq, hy2_eq]; ring
      have hnn : 0 ≤ (W_o - W_s) * (q_s * (1 - q_s) * x_1 ^ 2 + 2 * q_s * q_o * x_1 * x_2 +
          q_o * (1 - q_o) * x_2 ^ 2) := by positivity
      linarith
    · rw [min_eq_right hu] at hrev
      have hid : (x_1 ^ 2 * u_s + 2 * x_1 * x_2 * u_o + x_2 ^ 2 * u_o) -
          (y_1 ^ 2 * W_s + 2 * y_1 * y_2 * W_s + y_2 ^ 2 * W_o) =
          (W_o - W_s) * (q_s * (1 - q_s) * x_1 ^ 2 + 2 * (1 - q_s) * (1 - q_o) * x_1 * x_2 +
            q_o * (1 - q_o) * x_2 ^ 2) := by
        dsimp [u_s, u_o]; rw [hy1_eq, hy2_eq]; ring
      have hnn : 0 ≤ (W_o - W_s) * (q_s * (1 - q_s) * x_1 ^ 2 +
          2 * (1 - q_s) * (1 - q_o) * x_1 * x_2 + q_o * (1 - q_o) * x_2 ^ 2) := by positivity
      linarith
  have hmul := mul_le_mul_of_nonneg_left hquad_le hΛ.le
  have hlhs_eq : Λ * (p_s * x_1 + p_o * x_2) = p_s * lam_s1 + p_o * lam_o1 := by
    dsimp [x_1, x_2]; rw [hls1, hlo1]; ring
  have hrhs_eq : Λ * (p_s' * y_1 + p_o' * y_2) = p_s' * lam_s + p_o' * lam_o := by
    dsimp [y_1, y_2]; field_simp
  exact ⟨p_s', p_o', A_s', A_o', hsplit', hls', hlo', by linarith⟩

private lemma flexible_split_pos
    {V Λ p_s p_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 < Λ) (hqs : q_s ∈ Icc 0 1) (hqo : q_o ∈ Icc 0 1)
    (hWs : 0 < W_s) (hWo : 0 < W_o) (hls : 0 < lam_s) (hlo : 0 < lam_o)
    (hsplit : IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
      p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o)
    (hls1 : lam_s1 = Λ * unifProb A_s) (hlo1 : lam_o1 = Λ * unifProb A_o)
    (hlams : lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1)
    (hlamo : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1) :
    ∃ p_s' p_o' A_s' A_o',
      IsCustomerSplit V p_s' W_s p_o' W_o A_s' A_o' ∧
      lam_s = Λ * unifProb A_s' ∧ lam_o = Λ * unifProb A_o' ∧
      p_s * lam_s1 + p_o * lam_o1 ≤ p_s' * lam_s + p_o' * lam_o := by
  rcases le_total W_s W_o with hW | hW
  · exact flexible_split_of_le hΛ hqs hqo hWs hWo hW hls hlo hsplit hls1 hlo1 hlams hlamo
  · have hsplit' : IsCustomerSplit V p_o ((1 - q_o) * W_o + q_o * W_s)
        p_s (q_s * W_o + (1 - q_s) * W_s) A_o A_s := by
      rw [show (1 - q_o) * W_o + q_o * W_s = q_o * W_s + (1 - q_o) * W_o from by ring,
        show q_s * W_o + (1 - q_s) * W_s = (1 - q_s) * W_s + q_s * W_o from by ring]
      exact hsplit.swap
    obtain ⟨p_o', p_s', A_o', A_s', hsp', hlo', hls', hrev⟩ :=
      flexible_split_of_le hΛ hqo hqs hWo hWs hW hlo hls hsplit' hlo1 hls1
        (by linarith) (by linarith)
    exact ⟨p_s', p_o', A_s', A_o', hsp'.swap, hls', hlo', by linarith⟩

private lemma flexible_rev_le_of_left_zero
    {V Λ p_s p_o q_s q_o lam_s1 lam_o1 lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 < Λ) (hqs : q_s ∈ Icc 0 1) (hqo : q_o ∈ Icc 0 1) (hWo : 0 < W_o) (hlo : 0 < lam_o)
    (hsplit : IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
      p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o)
    (hls1 : lam_s1 = Λ * unifProb A_s) (hlo1 : lam_o1 = Λ * unifProb A_o)
    (hlams0 : 0 = (1 - q_s) * lam_s1 + q_o * lam_o1)
    (hlamo : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1) :
    p_s * lam_s1 + p_o * lam_o1 ≤ (V - (lam_o / Λ) * W_o) * lam_o ∧ lam_o ≤ Λ := by
  have hls1_nn : 0 ≤ lam_s1 := hls1 ▸ mul_nonneg hΛ.le (unifProb_nonneg A_s)
  have hlo1_nn : 0 ≤ lam_o1 := hlo1 ▸ mul_nonneg hΛ.le (unifProb_nonneg A_o)
  have hsum : lam_o = lam_s1 + lam_o1 := by linarith
  have hleΛ : lam_o ≤ Λ := by
    rw [hsum, hls1, hlo1, ← mul_add]
    exact mul_le_of_le_one_right hΛ.le hsplit.unifProb_add_le_one
  have h1qs_nn : 0 ≤ 1 - q_s := sub_nonneg.mpr hqs.2
  have hq1 : (1 - q_s) * lam_s1 = 0 := by nlinarith [hqo.1]
  have hq2 : q_o * lam_o1 = 0 := by nlinarith [hqo.1]
  refine ⟨?_, hleΛ⟩
  rcases eq_or_lt_of_le hls1_nn with hls1_0 | hls1_pos <;>
    rcases eq_or_lt_of_le hlo1_nn with hlo1_0 | hlo1_pos
  · linarith
  · have hqo0 : q_o = 0 := (mul_eq_zero.mp hq2).resolve_right hlo1_pos.ne'
    have huo : q_o * W_s + (1 - q_o) * W_o = W_o := by rw [hqo0]; ring
    have hlo1_eq : lam_o1 = lam_o := by linarith
    have hpo_prob : 0 < unifProb A_o := by
      have : 0 < Λ * unifProb A_o := hlo1 ▸ hlo1_pos
      exact (mul_pos_iff_of_pos_left hΛ).mp this
    have hA_o : ∀ θ ∈ A_o, 0 ≤ customerUtility V p_o W_o θ := by
      intro θ hθ; rw [← huo]; exact (hsplit.2.2.2.2.1 θ hθ).1
    have hpo := price_le_of_unifProb_pos hWo hpo_prob hA_o
    have hprob_eq : unifProb A_o = lam_o / Λ := by rw [← hlo1_eq, hlo1]; field_simp
    rw [hprob_eq] at hpo
    have hmul := mul_le_mul_of_nonneg_right hpo hlo.le
    rw [← hls1_0, hlo1_eq]
    linarith
  · have hqs1 : q_s = 1 := by
      have hsub := (mul_eq_zero.mp hq1).resolve_right hls1_pos.ne'
      linarith
    have hus : (1 - q_s) * W_s + q_s * W_o = W_o := by rw [hqs1]; ring
    have hls1_eq : lam_s1 = lam_o := by linarith
    have hps_prob : 0 < unifProb A_s := by
      have : 0 < Λ * unifProb A_s := hls1 ▸ hls1_pos
      exact (mul_pos_iff_of_pos_left hΛ).mp this
    have hA_s : ∀ θ ∈ A_s, 0 ≤ customerUtility V p_s W_o θ := by
      intro θ hθ; rw [← hus]; exact (hsplit.2.2.2.1 θ hθ).1
    have hps := price_le_of_unifProb_pos hWo hps_prob hA_s
    have hprob_eq : unifProb A_s = lam_o / Λ := by rw [← hls1_eq, hls1]; field_simp
    rw [hprob_eq] at hps
    have hmul := mul_le_mul_of_nonneg_right hps hlo.le
    rw [← hlo1_0, hls1_eq]
    linarith
  · have hqs1 : q_s = 1 := by
      have hsub := (mul_eq_zero.mp hq1).resolve_right hls1_pos.ne'
      linarith
    have hqo0 : q_o = 0 := (mul_eq_zero.mp hq2).resolve_right hlo1_pos.ne'
    have hus : (1 - q_s) * W_s + q_s * W_o = W_o := by rw [hqs1]; ring
    have huo : q_o * W_s + (1 - q_o) * W_o = W_o := by rw [hqo0]; ring
    rw [hus, huo] at hsplit
    have hrev := hsplit.rev_le hWo hWo
    rw [min_self] at hrev
    have hxsum : unifProb A_s + unifProb A_o = lam_o / Λ := by
      rw [hsum, hls1, hlo1]; field_simp
    have hmul := mul_le_mul_of_nonneg_left hrev hΛ.le
    have hlhs : Λ * (p_s * unifProb A_s + p_o * unifProb A_o) = p_s * lam_s1 + p_o * lam_o1 := by
      rw [hls1, hlo1]; ring
    have hrhs : Λ * (V * (unifProb A_s + unifProb A_o) -
        ((unifProb A_s) ^ 2 * W_o + 2 * unifProb A_s * unifProb A_o * W_o +
          (unifProb A_o) ^ 2 * W_o)) = (V - (lam_o / Λ) * W_o) * lam_o := by
      have hid : (unifProb A_s) ^ 2 * W_o + 2 * unifProb A_s * unifProb A_o * W_o +
          (unifProb A_o) ^ 2 * W_o = (unifProb A_s + unifProb A_o) ^ 2 * W_o := by ring
      rw [hid, hxsum]
      field_simp
    linarith

private lemma shutdown_split_flexible (V : ℝ) :
    IsCustomerSplit V (V + 1) 0 (V + 1) 0 ∅ ∅ := by
  refine ⟨MeasurableSet.empty, MeasurableSet.empty, disjoint_empty ∅,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun θ _ _ _ ↦ ?_⟩
  rw [customerUtility_def]; constructor <;> linarith

private lemma flexible_dominated_by_hybrid {V Λ w_s μ_s μ_o : ℝ} {P : ℝ → ℝ → ℝ → Prop}
    {p_s p_o k_s w_o k_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) (hq_s : q_s ∈ Icc 0 1) (hq_o : q_o ∈ Icc 0 1)
    (hsplit : IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
      p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o)
    (hls1 : lam_s1 = Λ * unifProb A_s) (hlo1 : lam_o1 = Λ * unifProb A_o)
    (hlams : lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1)
    (hlamo : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0))
    (hO : (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        P w_o k_o lam_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ 0 ≤ w_o)) :
    ∃ p_s' p_o' k_s' w_o' k_o' lam_s' lam_o' W_s' W_o' A_s' A_o',
      (IsCustomerSplit V p_s' W_s' p_o' W_o' A_s' A_o' ∧
        lam_s' = Λ * unifProb A_s' ∧ lam_o' = Λ * unifProb A_o' ∧
        ((0 < k_s' ∧ lam_s' < k_s' * μ_s ∧ W_s' = leadTime k_s' μ_s lam_s') ∨
          (k_s' = 0 ∧ lam_s' = 0 ∧ A_s' = ∅ ∧ W_s' = 0)) ∧
        ((0 ≤ w_o' ∧ 0 < k_o' ∧ lam_o' < k_o' * μ_o ∧ W_o' = leadTime k_o' μ_o lam_o' ∧
            P w_o' k_o' lam_o') ∨
          (k_o' = 0 ∧ lam_o' = 0 ∧ A_o' = ∅ ∧ W_o' = 0 ∧ 0 ≤ w_o'))) ∧
      profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o ≤
        profitH w_s p_s' p_o' k_s' w_o' lam_s' lam_o' := by
  have hks_nn : 0 ≤ k_s := by rcases hS with h | h <;> linarith
  have hls1_nn : 0 ≤ lam_s1 := hls1 ▸ mul_nonneg hΛ (unifProb_nonneg A_s)
  have hlo1_nn : 0 ≤ lam_o1 := hlo1 ▸ mul_nonneg hΛ (unifProb_nonneg A_o)
  have hlams_nn : 0 ≤ lam_s :=
    hlams ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hq_s.2) hls1_nn) (mul_nonneg hq_o.1 hlo1_nn)
  have hlamo_nn : 0 ≤ lam_o :=
    hlamo ▸ add_nonneg (mul_nonneg hq_s.1 hls1_nn) (mul_nonneg (sub_nonneg.mpr hq_o.2) hlo1_nn)
  have hΛ_pos_of_pos : (0 < lam_s ∨ 0 < lam_o) → 0 < Λ := by
    intro hpos
    rcases eq_or_lt_of_le hΛ with hΛ0 | hΛpos
    · exfalso
      have h10 : lam_s1 = 0 := by rw [hls1, ← hΛ0, zero_mul]
      have h20 : lam_o1 = 0 := by rw [hlo1, ← hΛ0, zero_mul]
      rcases hpos with hs | ho <;> linarith
    · exact hΛpos
  rcases eq_or_lt_of_le hlams_nn with hls0 | hls_pos <;>
    rcases eq_or_lt_of_le hlamo_nn with hlo0 | hlo_pos
  · have hsum0 : lam_s1 + lam_o1 = 0 := by linarith
    have h10 : lam_s1 = 0 := by linarith
    have h20 : lam_o1 = 0 := by linarith
    refine ⟨V + 1, V + 1, 0, 0, 0, 0, 0, 0, 0, ∅, ∅,
      ⟨shutdown_split_flexible V, by simp, by simp, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, ?_⟩
    rw [profitFlexible_def, profitH_def, h10, h20, ← hlo0]
    nlinarith [mul_nonneg hw hks_nn]
  · have hΛ_pos : 0 < Λ := hΛ_pos_of_pos (Or.inr hlo_pos)
    rcases hO with ⟨hwo, hko, hlt_o, hWo_eq, hP⟩ | ⟨_, hlo0, _, _⟩
    · have hWo : 0 < W_o := hWo_eq ▸ leadTime_pos hlt_o
      obtain ⟨hrev, hleΛ⟩ := flexible_rev_le_of_left_zero hΛ_pos hq_s hq_o hWo hlo_pos hsplit
        hls1 hlo1 (by linarith) hlamo
      let p_o' := V - (lam_o / Λ) * W_o
      let A_o' : Set ℝ := {θ | 0 ≤ customerUtility V p_o' W_o θ}
      have hrate : lam_o = Λ * unifProb A_o' := by
        change lam_o = arrivalRateS V Λ p_o' W_o
        rw [arrivalRateS_eq_of_pos hWo]
        have hdiv : (V - p_o') / W_o = lam_o / Λ := by dsimp [p_o']; field_simp; ring
        rw [hdiv, min_eq_left ((div_le_one hΛ_pos).mpr hleΛ),
          max_eq_right (div_nonneg hlo_pos.le hΛ_pos.le)]
        field_simp
      refine ⟨V + 1, p_o', 0, w_o, k_o, 0, lam_o, 0, W_o, ∅, A_o',
        ⟨customerSplit_single_left.swap, by simp, hrate, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
          Or.inl ⟨hwo, hko, hlt_o, hWo_eq, hP⟩⟩, ?_⟩
      rw [profitFlexible_def, profitH_def]
      nlinarith [mul_nonneg hw hks_nn]
    · linarith
  · have hΛ_pos : 0 < Λ := hΛ_pos_of_pos (Or.inl hls_pos)
    rcases hS with ⟨hks, hlt_s, hWs_eq⟩ | ⟨_, hls0, _⟩
    · have hWs : 0 < W_s := hWs_eq ▸ leadTime_pos hlt_s
      have hsplit_sw : IsCustomerSplit V p_o ((1 - q_o) * W_o + q_o * W_s)
          p_s (q_s * W_o + (1 - q_s) * W_s) A_o A_s := by
        rw [show (1 - q_o) * W_o + q_o * W_s = q_o * W_s + (1 - q_o) * W_o from by ring,
          show q_s * W_o + (1 - q_s) * W_s = (1 - q_s) * W_s + q_s * W_o from by ring]
        exact hsplit.swap
      obtain ⟨hrev, hleΛ⟩ := flexible_rev_le_of_left_zero hΛ_pos hq_o hq_s hWs hls_pos hsplit_sw
        hlo1 hls1 (by linarith) (by linarith)
      let p_s' := V - (lam_s / Λ) * W_s
      let A_s' : Set ℝ := {θ | 0 ≤ customerUtility V p_s' W_s θ}
      have hrate : lam_s = Λ * unifProb A_s' := by
        change lam_s = arrivalRateS V Λ p_s' W_s
        rw [arrivalRateS_eq_of_pos hWs]
        have hdiv : (V - p_s') / W_s = lam_s / Λ := by dsimp [p_s']; field_simp; ring
        rw [hdiv, min_eq_left ((div_le_one hΛ_pos).mpr hleΛ),
          max_eq_right (div_nonneg hls_pos.le hΛ_pos.le)]
        field_simp
      refine ⟨p_s', V + 1, k_s, 0, 0, lam_s, 0, W_s, 0, A_s', ∅,
        ⟨customerSplit_single_left, hrate, by simp, Or.inl ⟨hks, hlt_s, hWs_eq⟩,
          Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, ?_⟩
      rw [profitFlexible_def, profitH_def, ← hlo0]
      linarith
    · linarith
  · have hΛ_pos : 0 < Λ := hΛ_pos_of_pos (Or.inl hls_pos)
    rcases hS with ⟨hks, hlt_s, hWs_eq⟩ | ⟨_, hls0, _⟩
    · rcases hO with ⟨hwo, hko, hlt_o, hWo_eq, hP⟩ | ⟨_, hlo0, _, _⟩
      · have hWs : 0 < W_s := hWs_eq ▸ leadTime_pos hlt_s
        have hWo : 0 < W_o := hWo_eq ▸ leadTime_pos hlt_o
        obtain ⟨p_s', p_o', A_s', A_o', hsp', hls', hlo', hrev⟩ :=
          flexible_split_pos hΛ_pos hq_s hq_o hWs hWo hls_pos hlo_pos hsplit
            hls1 hlo1 hlams hlamo
        refine ⟨p_s', p_o', k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s', A_o',
          ⟨hsp', hls', hlo', Or.inl ⟨hks, hlt_s, hWs_eq⟩,
            Or.inl ⟨hwo, hko, hlt_o, hWo_eq, hP⟩⟩, ?_⟩
        rw [profitFlexible_def, profitH_def]
        linarith
      · linarith
    · linarith

private lemma zero_mem_flexible (V Λ K w_s μ_s μ_o : ℝ) :
    (0 : ℝ) ∈ feasibleProfitsFlexible V Λ K w_s μ_s μ_o ∧
    (0 : ℝ) ∈ feasibleProfitsFlexibleQuad V Λ K w_s μ_s μ_o :=
  ⟨⟨V + 1, V + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ∅, ∅,
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
        by simpa using shutdown_split_flexible V, by simp, by simp, by ring, by ring,
        Or.inr ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl, le_rfl⟩⟩,
      by rw [profitFlexible_def]; ring⟩,
   ⟨V + 1, V + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ∅, ∅,
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
        by simpa using shutdown_split_flexible V, by simp, by simp, by ring, by ring,
        Or.inr ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl, le_rfl⟩⟩,
      by rw [profitFlexible_def]; ring⟩⟩

/-- Flexible-server optimal profit is bounded above by dedicated Hybrid optimal profit. -/
theorem optProfitFlexible_le_optProfitH {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitFlexible V Λ K w_s μ_s μ_o ≤ optProfitH V Λ K w_s μ_s μ_o := by
  refine csSup_le ⟨0, (zero_mem_flexible V Λ K w_s μ_s μ_o).1⟩ ?_
  rintro π ⟨p_s, p_o, k_s, w_o, k_o, q_s, q_o, lam_s1, lam_o1, lam_s, lam_o, W_s, W_o,
    A_s, A_o, ⟨hq_s, hq_o, hsplit, hls1, hlo1, hlams, hlamo, hS, hO⟩, rfl⟩
  obtain ⟨p_s', p_o', k_s', w_o', k_o', lam_s', lam_o', W_s', W_o', A_s', A_o', hH, hle⟩ :=
    flexible_dominated_by_hybrid (P := fun w_o k_o lam_o ↦
      k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o})
      hΛ hw hq_s hq_o hsplit hls1 hlo1 hlams hlamo hS hO
  exact hle.trans (le_csSup (feasibleProfitsH_bddAbove hV hΛ hw)
    ⟨p_s', p_o', k_s', w_o', k_o', lam_s', lam_o', W_s', W_o', A_s', A_o', hH, rfl⟩)

/-- Dedicated-vs-flexible server profit equivalence (`lem-flexible`) in the exact
uniform-reservation model. -/
theorem optProfitFlexible_eq_optProfitH {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitFlexible V Λ K w_s μ_s μ_o = optProfitH V Λ K w_s μ_s μ_o :=
  le_antisymm (optProfitFlexible_le_optProfitH hV hΛ hw)
    (optProfitH_le_optProfitFlexible hV hΛ hw)

/-- Quadratic-cost flexible-server optimal profit is bounded above by quadratic Hybrid profit. -/
theorem optProfitFlexibleQuad_le_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitFlexibleQuad V Λ K w_s μ_s μ_o ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
  refine csSup_le ⟨0, (zero_mem_flexible V Λ K w_s μ_s μ_o).2⟩ ?_
  rintro π ⟨p_s, p_o, k_s, w_o, k_o, q_s, q_o, lam_s1, lam_o1, lam_s, lam_o, W_s, W_o,
    A_s, A_o, ⟨hq_s, hq_o, hsplit, hls1, hlo1, hlams, hlamo, hS, hO⟩, rfl⟩
  obtain ⟨p_s', p_o', k_s', w_o', k_o', lam_s', lam_o', W_s', W_o', A_s', A_o', hH, hle⟩ :=
    flexible_dominated_by_hybrid (P := fun w_o k_o lam_o ↦ k_o ^ 2 = lam_o * K * w_o)
      hΛ hw hq_s hq_o hsplit hls1 hlo1 hlams hlamo hS hO
  exact hle.trans (le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw)
    ⟨p_s', p_o', k_s', w_o', k_o', lam_s', lam_o', W_s', W_o', A_s', A_o', hH, rfl⟩)

/-- Dedicated-vs-flexible server profit equivalence (`lem-flexible`) in the quadratic-cost
relaxation. -/
theorem optProfitFlexibleQuad_eq_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitFlexibleQuad V Λ K w_s μ_s μ_o = optProfitHQuad V Λ K w_s μ_s μ_o :=
  le_antisymm (optProfitFlexibleQuad_le_optProfitHQuad hV hΛ hw)
    (optProfitHQuad_le_optProfitFlexibleQuad hV hΛ hw)

end Papers.arxiv_2411_06793
