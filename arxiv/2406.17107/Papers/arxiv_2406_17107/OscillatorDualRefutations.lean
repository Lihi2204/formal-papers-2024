module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.OscillatorRefutations

/-!
# Formal Refutations of Dual Feasibility Claims (`arXiv:2406.17107`)

Tracks the third-coordinate slack and auxiliary-multiplier dynamics `(u_k(2), μ_k(2))` across full
relaxation-oscillator cycles of `oscPLADASeq` (`alg:plada`) and `oscPPALASeq` (`alg:ppala`) to prove
formal zero-`sorry`, standard-Lean-axioms counterexample refutations of the dual-feasibility
limit-point claims (`lem_dual_feasibility_plada`, `arxiv.tex:331-333`, and
`lem_dual_feasibility_ppala`, `arxiv.tex:519-521`):

- `oscPLADA_negPeak_witness`, `oscPPALA_negPeak_witness`: infinitely often, `x_k = -e₁` and
  `λ_k(2) ≤ -1/500 < 0`.
- `refute_lem_dual_feasibility_plada`, `refute_lem_dual_feasibility_ppala`: formal refutations of
  limit-point dual nonnegativity `bar_λ ≥ 0` under all standing assumptions.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section ThirdCoordCycle

private structure OscThirdSys where
  fl : ℝ
  s : ℕ → ℝ
  m2 : ℕ → ℝ
  u2 : ℕ → ℝ
  sig : ℕ → ℝ
  hfl : fl = 0 ∨ fl = 1
  hs_mem : ∀ k, s k ∈ Set.Icc (-1 : ℝ) 1
  hsig : ∀ k, 0 ≤ sig k ∧ sig k ≤ 1 / 10000
  hu2 : ∀ k, 0 ≤ u2 k ∧ u2 k < 9 / 20
  hm2_succ : ∀ k, m2 (k + 1) = m2 k + sig k * ((1 / 10 : ℝ) * (s k - 1) + u2 k)
  hu2_succ : ∀ k, u2 (k + 1) = max 0 (u2 k - (1 / 400 : ℝ) *
    (m2 k + (1 / 10 : ℝ) * (s k - 1) + fl * ((1 / 10 : ℝ) * (s (k + 1) - 1)) +
      (1 + fl) * u2 k))

private lemma third_g2_bounds {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    -(1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * (s - 1) ∧ (1 / 10 : ℝ) * (s - 1) ≤ 0 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma third_m2_step_le (sys : OscThirdSys) (k : ℕ) :
    sys.m2 (k + 1) ≤ sys.m2 k + 9 / 200000 := by
  rw [sys.hm2_succ k]
  have hg := third_g2_bounds (sys.hs_mem k)
  have hgu : (1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k ≤ 9 / 20 := by linarith [hg.2, (sys.hu2 k).2]
  have h1 : sys.sig k * ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) ≤ (1 / 10000 : ℝ) * (9 / 20) := by
    rcases le_total ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sys.hsig k).1 h).trans (by norm_num)
    · exact mul_le_mul (sys.hsig k).2 hgu h (by norm_num)
  linarith

private lemma third_m2_steps_le (sys : OscThirdSys) {a b : ℕ} (hab : a ≤ b) :
    sys.m2 b ≤ sys.m2 a + ((b - a : ℕ) : ℝ) * (9 / 200000) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m + 1 - a = m - a + 1 by omega, Nat.cast_add, Nat.cast_one]
    linarith [ih, third_m2_step_le sys m]

private lemma third_step_S_add (sys : OscThirdSys) (k : ℕ) :
    max (sys.m2 (k + 1) + sys.u2 (k + 1)) 0 ≤
      max (sys.m2 k + sys.u2 k) 0 + 1 / 900 := by
  set g2 := (1 / 10 : ℝ) * (sys.s k - 1)
  set g2' := (1 / 10 : ℝ) * (sys.s (k + 1) - 1)
  have hg2 : -(1 / 5 : ℝ) ≤ g2 ∧ g2 ≤ 0 := third_g2_bounds (sys.hs_mem k)
  have hg2' : -(1 / 5 : ℝ) ≤ g2' ∧ g2' ≤ 0 := third_g2_bounds (sys.hs_mem (k + 1))
  have hfl0 : 0 ≤ sys.fl := by rcases sys.hfl with h | h <;> linarith
  have hfl1 : sys.fl ≤ 1 := by rcases sys.hfl with h | h <;> linarith
  have hfg' : -(1 / 5 : ℝ) ≤ sys.fl * g2' := by
    calc -(1 / 5 : ℝ) ≤ 1 * g2' := by linarith [hg2'.1]
      _ ≤ sys.fl * g2' := mul_le_mul_of_nonpos_right hfl1 hg2'.2
  have hfu : 0 ≤ sys.fl * sys.u2 k := mul_nonneg hfl0 (sys.hu2 k).1
  have hsig_le : sys.sig k * (g2 + sys.u2 k) ≤ 9 / 200000 := by
    have hm1 := third_m2_step_le sys k
    rw [sys.hm2_succ k] at hm1
    dsimp only [g2]
    linarith
  refine max_le ?_ (by linarith [le_max_right (sys.m2 k + sys.u2 k) 0])
  rw [sys.hm2_succ k, sys.hu2_succ k]
  set tu := sys.u2 k - (1 / 400 : ℝ) *
    (sys.m2 k + g2 + sys.fl * g2' + (1 + sys.fl) * sys.u2 k)
  rcases le_total tu 0 with htu | htu
  · rw [max_eq_left htu]
    dsimp only [g2] at hsig_le
    linarith [le_max_left (sys.m2 k + sys.u2 k) 0, (sys.hu2 k).1, hsig_le]
  · rw [max_eq_right htu]
    have hid : sys.m2 k + sys.sig k * (g2 + sys.u2 k) + tu =
        (399 / 400 : ℝ) * (sys.m2 k + sys.u2 k) +
          (1 / 400 : ℝ) * (-g2 - sys.fl * g2' - sys.fl * sys.u2 k) +
          sys.sig k * (g2 + sys.u2 k) := by
      dsimp only [tu]; ring
    have h1 : (399 / 400 : ℝ) * (sys.m2 k + sys.u2 k) ≤ max (sys.m2 k + sys.u2 k) 0 := by
      have hm1 : (399 / 400 : ℝ) * (sys.m2 k + sys.u2 k) ≤
          (399 / 400 : ℝ) * max (sys.m2 k + sys.u2 k) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      linarith [le_max_right (sys.m2 k + sys.u2 k) 0]
    dsimp only [g2] at hid hsig_le hg2
    linarith [hid, h1, hg2.1, hfg', hfu, hsig_le]

private lemma third_steps_S_add (sys : OscThirdSys) {a b : ℕ} (hab : a ≤ b) :
    max (sys.m2 b + sys.u2 b) 0 ≤
      max (sys.m2 a + sys.u2 a) 0 + ((b - a : ℕ) : ℝ) / 900 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m + 1 - a = m - a + 1 by omega, Nat.cast_add, Nat.cast_one]
    have h1 := third_step_S_add sys m
    linarith

private lemma third_pos_dwell_bound (sys : OscThirdSys) {a b : ℕ} (hab : a ≤ b)
    (hs_ge : ∀ k ∈ Finset.Ico a b, 9 / 10 ≤ sys.s k ∧ 9 / 10 ≤ sys.s (k + 1))
    (hma : sys.m2 a ≤ 11 / 100)
    (hbase : sys.m2 a + sys.u2 a ≤ 129 / 1000 ∨ 70000 ≤ b - a) :
    sys.m2 b ≤ 16 / 125 ∧ sys.m2 b + sys.u2 b ≤ 33 / 250 := by
  let W : ℕ → ℝ := fun k ↦ sys.m2 k + (1 / 25 : ℝ) * sys.u2 k
  have hWa : W a ≤ 16 / 125 := by
    dsimp only [W]; linarith [(sys.hu2 a).2]
  have hW_step : ∀ k ∈ Finset.Ico a b, W k ≤ 16 / 125 → W (k + 1) ≤ 16 / 125 := by
    intro k hk hWk
    have hsk := hs_ge k hk
    set g2 := (1 / 10 : ℝ) * (sys.s k - 1)
    set g2' := (1 / 10 : ℝ) * (sys.s (k + 1) - 1)
    have hg2 : -(1 / 100 : ℝ) ≤ g2 ∧ g2 ≤ 0 := by
      dsimp only [g2]; exact ⟨by linarith [hsk.1], by linarith [(sys.hs_mem k).2]⟩
    have hg2' : -(1 / 100 : ℝ) ≤ g2' ∧ g2' ≤ 0 := by
      dsimp only [g2']; exact ⟨by linarith [hsk.2], by linarith [(sys.hs_mem (k + 1)).2]⟩
    have hfl0 : 0 ≤ sys.fl := by rcases sys.hfl with h | h <;> linarith
    have hfl1 : sys.fl ≤ 1 := by rcases sys.hfl with h | h <;> linarith
    by_cases hm50 : 1 / 50 ≤ sys.m2 k
    · have hfg' : -(1 / 100 : ℝ) ≤ sys.fl * g2' := by
        calc -(1 / 100 : ℝ) ≤ 1 * g2' := by linarith [hg2'.1]
          _ ≤ sys.fl * g2' := mul_le_mul_of_nonpos_right hfl1 hg2'.2
      have hfu : 0 ≤ sys.fl * sys.u2 k := mul_nonneg hfl0 (sys.hu2 k).1
      set tu := sys.u2 k - (1 / 400 : ℝ) *
        (sys.m2 k + g2 + sys.fl * g2' + (1 + sys.fl) * sys.u2 k)
      have htu_le : tu ≤ (399 / 400 : ℝ) * sys.u2 k := by
        dsimp only [tu]; linarith
      have hu1_le : sys.u2 (k + 1) ≤ (399 / 400 : ℝ) * sys.u2 k := by
        rw [sys.hu2_succ k]
        exact max_le (mul_nonneg (by norm_num) (sys.hu2 k).1) htu_le
      have hm1_le : sys.m2 (k + 1) ≤ sys.m2 k + (1 / 10000 : ℝ) * sys.u2 k := by
        rw [sys.hm2_succ k]
        have hgu : (1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k ≤ sys.u2 k := by
          linarith [(sys.hs_mem k).2]
        have h1 : sys.sig k * ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) ≤
            (1 / 10000 : ℝ) * sys.u2 k := by
          rcases le_total ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) 0 with h | h
          · exact (mul_nonpos_of_nonneg_of_nonpos (sys.hsig k).1 h).trans
              (mul_nonneg (by norm_num) (sys.hu2 k).1)
          · exact mul_le_mul (sys.hsig k).2 hgu h (by norm_num)
        linarith
      dsimp only [W] at hWk ⊢
      linarith
    · push Not at hm50
      have hm1 := third_m2_step_le sys k
      dsimp only [W]
      linarith [(sys.hu2 (k + 1)).2]
  have hW_all : ∀ k, a ≤ k → k ≤ b → W k ≤ 16 / 125 := fun k hak hkb ↦ by
    induction k, hak using Nat.le_induction with
    | base => exact hWa
    | succ m hm ih =>
      exact hW_step m (Finset.mem_Ico.mpr ⟨hm, hkb⟩) (ih (Nat.le_of_lt hkb))
  have hm_all : ∀ k, a ≤ k → k ≤ b → sys.m2 k ≤ 16 / 125 := fun k hak hkb ↦ by
    have h1 := hW_all k hak hkb
    dsimp only [W] at h1
    linarith [(sys.hu2 k).1]
  refine ⟨hm_all b hab le_rfl, ?_⟩
  let Q : ℕ → ℝ := fun k ↦ max (sys.m2 k + sys.u2 k - 129 / 1000) 0
  have hQ_step : ∀ k ∈ Finset.Ico a b, Q (k + 1) ≤ (1 - 1 / 400 : ℝ) * Q k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsk := hs_ge k (Finset.mem_Ico.mpr hk)
    set g2 := (1 / 10 : ℝ) * (sys.s k - 1)
    set g2' := (1 / 10 : ℝ) * (sys.s (k + 1) - 1)
    have hg2 : -(1 / 100 : ℝ) ≤ g2 ∧ g2 ≤ 0 := by
      dsimp only [g2]; exact ⟨by linarith [hsk.1], by linarith [(sys.hs_mem k).2]⟩
    have hg2' : -(1 / 100 : ℝ) ≤ g2' ∧ g2' ≤ 0 := by
      dsimp only [g2']; exact ⟨by linarith [hsk.2], by linarith [(sys.hs_mem (k + 1)).2]⟩
    have hfl0 : 0 ≤ sys.fl := by rcases sys.hfl with h | h <;> linarith
    have hfl1 : sys.fl ≤ 1 := by rcases sys.hfl with h | h <;> linarith
    have hfg' : -(1 / 100 : ℝ) ≤ sys.fl * g2' := by
      calc -(1 / 100 : ℝ) ≤ 1 * g2' := by linarith [hg2'.1]
        _ ≤ sys.fl * g2' := mul_le_mul_of_nonpos_right hfl1 hg2'.2
    have hfu : 0 ≤ sys.fl * sys.u2 k := mul_nonneg hfl0 (sys.hu2 k).1
    have hsig_le : sys.sig k * (g2 + sys.u2 k) ≤ 9 / 200000 := by
      have hm1 := third_m2_step_le sys k
      rw [sys.hm2_succ k] at hm1
      dsimp only [g2]
      linarith
    have hQk_nn : 0 ≤ (1 - 1 / 400 : ℝ) * Q k := mul_nonneg (by norm_num) (le_max_right _ _)
    refine max_le ?_ hQk_nn
    rw [sys.hm2_succ k, sys.hu2_succ k]
    set tu := sys.u2 k - (1 / 400 : ℝ) *
      (sys.m2 k + g2 + sys.fl * g2' + (1 + sys.fl) * sys.u2 k)
    rcases le_total tu 0 with htu | htu
    · rw [max_eq_left htu, add_zero, ← sys.hm2_succ k]
      have hm1 := hm_all (k + 1) (by omega) hk.2
      linarith
    · rw [max_eq_right htu]
      have hid : sys.m2 k + sys.sig k * (g2 + sys.u2 k) + tu - 129 / 1000 =
          (1 - 1 / 400 : ℝ) * (sys.m2 k + sys.u2 k - 129 / 1000) +
            (1 / 400 : ℝ) * (-g2 - sys.fl * g2' - sys.fl * sys.u2 k) +
            sys.sig k * (g2 + sys.u2 k) - 129 / 400000 := by
        dsimp only [tu]; ring
      have hq1 : (1 - 1 / 400 : ℝ) * (sys.m2 k + sys.u2 k - 129 / 1000) ≤
          (1 - 1 / 400 : ℝ) * Q k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      dsimp only [g2] at hid hsig_le
      linarith [hid, hq1, hg2.1, hfg', hfu, hsig_le]
  have hQ_all : ∀ m : ℕ, a + m ≤ b → Q (a + m) ≤ (1 - 1 / 400 : ℝ) ^ m * Q a := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      exact (hQ_step (a + m) (Finset.mem_Ico.mpr ⟨by omega, hm⟩)).trans
        (le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
          (by rw [pow_succ']; ring_nf; rfl))
  rcases hbase with h0 | hlong
  · have hQa : Q a = 0 := max_eq_right (by linarith)
    have hQb := hQ_all (b - a) (by omega)
    rw [Nat.add_sub_of_le hab, hQa, mul_zero] at hQb
    linarith [le_max_left (sys.m2 b + sys.u2 b - 129 / 1000) 0]
  · have hdec := affine_decay_bound (x := Q) (r := 1 / 400) (d := 0) (k0 := a) (n := b - a)
      (by norm_num) (by norm_num) le_rfl (le_max_right _ _) (fun k hk ↦ by
        rw [add_zero]; exact hQ_step k (by rwa [Nat.add_sub_of_le hab] at hk))
    rw [Nat.add_sub_of_le hab, zero_div, add_zero] at hdec
    have hQa : Q a ≤ 431 / 1000 := by
      refine max_le ?_ (by norm_num)
      linarith [(sys.hu2 a).2]
    have hden : (176 : ℝ) ≤ 1 + ((b - a : ℕ) : ℝ) * (1 / 400) := by
      have hcast : (70000 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hlong
      linarith
    have hQb : Q b ≤ 3 / 1000 := by
      calc Q b ≤ Q a / (1 + ((b - a : ℕ) : ℝ) * (1 / 400)) := hdec
        _ ≤ (431 / 1000) / 176 :=
            div_le_div₀ (by norm_num) hQa (by norm_num) hden
        _ ≤ 3 / 1000 := by norm_num
    linarith [le_max_left (sys.m2 b + sys.u2 b - 129 / 1000) 0]

private lemma third_neg_step_R (sys : OscThirdSys) {k : ℕ}
    (hs1 : sys.s k ≤ -(9 / 10 : ℝ)) (hs2 : sys.s (k + 1) ≤ -(9 / 10 : ℝ))
    (hm_le : sys.m2 k ≤ 19 / 100) :
    let R := fun j ↦ (sys.u2 j - 1 / 5) + (1 / (1 + sys.fl)) * sys.m2 j
    R (k + 1) = (1 - (1 + sys.fl) / 400) * R k -
      (1 / 400 : ℝ) * ((1 / 10 : ℝ) * (sys.s k - 1) + 1 / 5 +
        sys.fl * ((1 / 10 : ℝ) * (sys.s (k + 1) - 1) + 1 / 5)) +
      (sys.sig k / (1 + sys.fl)) * ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) := by
  dsimp only
  set g2 := (1 / 10 : ℝ) * (sys.s k - 1)
  set g2' := (1 / 10 : ℝ) * (sys.s (k + 1) - 1)
  have hg2 : g2 ≤ -(19 / 100 : ℝ) := by dsimp only [g2]; linarith
  have hg2' : g2' ≤ -(19 / 100 : ℝ) := by dsimp only [g2']; linarith
  have hfl0 : 0 ≤ sys.fl := by rcases sys.hfl with h | h <;> linarith
  have hfl1 : sys.fl ≤ 1 := by rcases sys.hfl with h | h <;> linarith
  have hfl_pos : (0 : ℝ) < 1 + sys.fl := by linarith
  have hfg' : 0 ≤ sys.fl * (-g2') := mul_nonneg hfl0 (by linarith)
  have hfu : 0 ≤ (399 - sys.fl) * sys.u2 k := mul_nonneg (by linarith) (sys.hu2 k).1
  set tu := sys.u2 k - (1 / 400 : ℝ) *
    (sys.m2 k + g2 + sys.fl * g2' + (1 + sys.fl) * sys.u2 k)
  have htu_nn : 0 ≤ tu := by
    have h400 : 400 * tu = (399 - sys.fl) * sys.u2 k + (-g2 - sys.m2 k) + sys.fl * (-g2') := by
      dsimp only [tu]; ring
    linarith
  rw [sys.hm2_succ k, sys.hu2_succ k, max_eq_right htu_nn]
  dsimp only [tu]
  field_simp [hfl_pos.ne']
  ring

private lemma third_neg_dwell_bound (sys : OscThirdSys) {k3 k1_neg k2_neg k0' : ℕ}
    (hk3_1 : k3 ≤ k1_neg) (hk12 : k1_neg < k2_neg) (hk20 : k2_neg ≤ k0')
    (hk0'_le : k0' ≤ k2_neg + 58)
    (hs_neg : ∀ k ∈ Finset.Ico k3 (k1_neg + 1), sys.s k = -1)
    (hsum_sig : 778 / 100 < ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k)
    (hs_trans : ∀ k ∈ Finset.Ico k1_neg k2_neg, sys.s k < -(9 / 10 : ℝ))
    (hm3 : sys.m2 k3 ≤ 131 / 1000) :
    sys.m2 k0' ≤ 11 / 100 := by
  have hk1_sub : 6000 ≤ k1_neg - k3 := by
    by_contra hlt
    have hcard : (Finset.Ico k3 k1_neg).card < 6000 := by rw [Nat.card_Ico]; omega
    have hsum_le : ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k ≤ 6000 * (1 / 10000 : ℝ) := by
      calc ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k
          ≤ ∑ _k ∈ Finset.Ico k3 k1_neg, (1 / 10000 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (sys.hsig k).2
        _ = ((Finset.Ico k3 k1_neg).card : ℝ) * (1 / 10000 : ℝ) := by simp
        _ ≤ 6000 * (1 / 10000 : ℝ) := by
            gcongr; exact_mod_cast hcard.le
    linarith
  let R : ℕ → ℝ := fun j ↦ (sys.u2 j - 1 / 5) + (1 / (1 + sys.fl)) * sys.m2 j
  let PR : ℕ → ℝ := fun j ↦ max (R j) 0
  have hfl0 : 0 ≤ sys.fl := by rcases sys.hfl with h | h <;> linarith
  have hfl1 : sys.fl ≤ 1 := by rcases sys.hfl with h | h <;> linarith
  have hfl_pos : (0 : ℝ) < 1 + sys.fl := by linarith
  have hR_step_trans : ∀ k ∈ Finset.Ico k3 (k2_neg - 1), sys.m2 k ≤ 19 / 100 →
      PR (k + 1) ≤ (1 - 1 / 400 : ℝ) * PR k + 19 / 200000 := fun k hk hm_le ↦ by
    rw [Finset.mem_Ico] at hk
    have hsk : sys.s k ≤ -(9 / 10 : ℝ) := by
      by_cases h1 : k < k1_neg
      · rw [hs_neg k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)]; norm_num
      · exact (hs_trans k (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).le
    have hsk1 : sys.s (k + 1) ≤ -(9 / 10 : ℝ) := by
      by_cases h1 : k + 1 ≤ k1_neg
      · rw [hs_neg (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]; norm_num
      · exact (hs_trans (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).le
    have hR := third_neg_step_R sys hsk hsk1 hm_le
    dsimp only [R] at hR
    have hg2_lo : 0 ≤ (1 / 10 : ℝ) * (sys.s k - 1) + 1 / 5 := by
      linarith [(sys.hs_mem k).1]
    have hg2'_lo : 0 ≤ (1 / 10 : ℝ) * (sys.s (k + 1) - 1) + 1 / 5 := by
      linarith [(sys.hs_mem (k + 1)).1]
    have hfg'_nn : 0 ≤ sys.fl * ((1 / 10 : ℝ) * (sys.s (k + 1) - 1) + 1 / 5) :=
      mul_nonneg hfl0 hg2'_lo
    have hsig_le : (sys.sig k / (1 + sys.fl)) *
        ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) ≤ 9 / 200000 := by
      have h1 : (1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k ≤ 9 / 20 := by
        linarith [(sys.hs_mem k).2, (sys.hu2 k).2]
      have h2 : sys.sig k / (1 + sys.fl) ≤ 1 / 10000 := by
        rw [div_le_iff₀ hfl_pos]; nlinarith [(sys.hsig k).1, (sys.hsig k).2]
      have h3 : 0 ≤ sys.sig k / (1 + sys.fl) := div_nonneg (sys.hsig k).1 hfl_pos.le
      rcases le_total ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) 0 with hgu | hgu
      · exact (mul_nonpos_of_nonneg_of_nonpos h3 hgu).trans (by norm_num)
      · exact (mul_le_mul h2 h1 hgu (by norm_num)).trans (by norm_num)
    have h1f_le : 1 - (1 + sys.fl) / 400 ≤ (1 - 1 / 400 : ℝ) := by linarith
    have h1f_nn : 0 ≤ 1 - (1 + sys.fl) / 400 := by linarith
    have hR1 : (1 - (1 + sys.fl) / 400) * R k ≤ (1 - 1 / 400 : ℝ) * PR k := by
      calc (1 - (1 + sys.fl) / 400) * R k
          ≤ (1 - (1 + sys.fl) / 400) * PR k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1f_nn
        _ ≤ (1 - 1 / 400 : ℝ) * PR k := mul_le_mul_of_nonneg_right h1f_le (le_max_right _ _)
    refine max_le ?_ (by positivity)
    have hRk_def : R k = sys.u2 k - 1 / 5 + (1 / (1 + sys.fl)) * sys.m2 k := rfl
    have hR_def : R (k + 1) = sys.u2 (k + 1) - 1 / 5 + (1 / (1 + sys.fl)) * sys.m2 (k + 1) := rfl
    have h_comb : 0 ≤ (1 / 400 : ℝ) * ((1 / 10 : ℝ) * (sys.s k - 1) + 1 / 5 +
        sys.fl * ((1 / 10 : ℝ) * (sys.s (k + 1) - 1) + 1 / 5)) :=
      mul_nonneg (by norm_num) (add_nonneg hg2_lo hfg'_nn)
    rw [← hRk_def, ← hR_def] at hR
    linarith [hR, hR1, h_comb, hsig_le]
  have hR_step_dwell : ∀ k ∈ Finset.Ico k3 k1_neg, sys.m2 k ≤ 19 / 100 →
      PR (k + 1) ≤ (1 - 1 / 400 : ℝ) * PR k + 1 / 40000 := fun k hk hm_le ↦ by
    rw [Finset.mem_Ico] at hk
    have hsk : sys.s k = -1 := hs_neg k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)
    have hsk1 : sys.s (k + 1) = -1 := hs_neg (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hR := third_neg_step_R sys (by rw [hsk]; norm_num) (by rw [hsk1]; norm_num) hm_le
    dsimp only [R] at hR
    rw [hsk, hsk1] at hR
    have hsig_le : (sys.sig k / (1 + sys.fl)) * (-(1 / 5 : ℝ) + sys.u2 k) ≤ 1 / 40000 := by
      have h1 : -(1 / 5 : ℝ) + sys.u2 k ≤ 1 / 4 := by linarith [(sys.hu2 k).2]
      have h2 : sys.sig k / (1 + sys.fl) ≤ 1 / 10000 := by
        rw [div_le_iff₀ hfl_pos]; nlinarith [(sys.hsig k).1, (sys.hsig k).2]
      have h3 : 0 ≤ sys.sig k / (1 + sys.fl) := div_nonneg (sys.hsig k).1 hfl_pos.le
      rcases le_total (-(1 / 5 : ℝ) + sys.u2 k) 0 with hgu | hgu
      · exact (mul_nonpos_of_nonneg_of_nonpos h3 hgu).trans (by norm_num)
      · exact (mul_le_mul h2 h1 hgu (by norm_num)).trans (by norm_num)
    have h1f_le : 1 - (1 + sys.fl) / 400 ≤ (1 - 1 / 400 : ℝ) := by linarith
    have h1f_nn : 0 ≤ 1 - (1 + sys.fl) / 400 := by linarith
    have hR1 : (1 - (1 + sys.fl) / 400) * R k ≤ (1 - 1 / 400 : ℝ) * PR k := by
      calc (1 - (1 + sys.fl) / 400) * R k
          ≤ (1 - (1 + sys.fl) / 400) * PR k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1f_nn
        _ ≤ (1 - 1 / 400 : ℝ) * PR k := mul_le_mul_of_nonneg_right h1f_le (le_max_right _ _)
    refine max_le ?_ (by positivity)
    have hzero : (1 / 10 : ℝ) * (-1 - 1) + 1 / 5 +
        sys.fl * ((1 / 10 : ℝ) * (-1 - 1) + 1 / 5) = 0 := by ring
    have h25 : (1 / 10 : ℝ) * (-1 - 1) = -(1 / 5 : ℝ) := by norm_num
    rw [hzero, mul_zero, sub_zero, h25] at hR
    have hRk_def : R k = sys.u2 k - 1 / 5 + (1 / (1 + sys.fl)) * sys.m2 k := rfl
    have hR_def : R (k + 1) = sys.u2 (k + 1) - 1 / 5 + (1 / (1 + sys.fl)) * sys.m2 (k + 1) := rfl
    rw [← hRk_def, ← hR_def] at hR
    linarith [hR, hR1, hsig_le]
  have hm_dwell_le : ∀ k, k3 ≤ k → k ≤ k1_neg →
      sys.m2 k ≤ 19 / 100 ∧ (k3 + 2200 ≤ k → PR k ≤ 3 / 40) := by
    have hm2_dwell_step : ∀ k ∈ Finset.Ico k3 k1_neg,
        sys.m2 (k + 1) ≤ sys.m2 k + 1 / 40000 := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [sys.hm2_succ k, hs_neg k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)]
      have hgu : (1 / 10 : ℝ) * (-1 - 1) + sys.u2 k ≤ 1 / 4 := by linarith [(sys.hu2 k).2]
      have h1 : sys.sig k * ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k) ≤ 1 / 40000 := by
        rcases le_total ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos (sys.hsig k).1 h).trans (by norm_num)
        · exact (mul_le_mul (sys.hsig k).2 hgu h (by norm_num)).trans (by norm_num)
      linarith
    have hm2_dwell_steps : ∀ n : ℕ, k3 + n ≤ k1_neg →
        sys.m2 (k3 + n) ≤ sys.m2 k3 + (n : ℝ) * (1 / 40000 : ℝ) := fun n hn ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, Nat.cast_add, Nat.cast_one]
        linarith [ih (by omega), hm2_dwell_step (k3 + n) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    have hfirst : ∀ n ≤ 2200, k3 + n ≤ k1_neg →
        sys.m2 (k3 + n) ≤ 19 / 100 ∧
          (∀ j ≤ n, PR (k3 + j + 1) ≤ (1 - 1 / 400 : ℝ) * PR (k3 + j) + 1 / 40000) := by
      intro n hn hkn
      have hm_n : sys.m2 (k3 + n) ≤ 19 / 100 := by
        have h1 := hm2_dwell_steps n hkn
        have hn_cast : (n : ℝ) ≤ 2200 := by exact_mod_cast hn
        have hmul : (n : ℝ) * (1 / 40000 : ℝ) ≤ 2200 * (1 / 40000 : ℝ) :=
          mul_le_mul_of_nonneg_right hn_cast (by norm_num)
        linarith
      refine ⟨hm_n, fun j hj ↦ ?_⟩
      have hm_j : sys.m2 (k3 + j) ≤ 19 / 100 := by
        have h1 := hm2_dwell_steps j (by omega)
        have hj_cast : (j : ℝ) ≤ 2200 := by exact_mod_cast (le_trans hj hn)
        have hmul : (j : ℝ) * (1 / 40000 : ℝ) ≤ 2200 * (1 / 40000 : ℝ) :=
          mul_le_mul_of_nonneg_right hj_cast (by norm_num)
        linarith
      exact hR_step_dwell (k3 + j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hm_j
    have hPR_2200 : PR (k3 + 2200) ≤ 3 / 40 := by
      have hdec := affine_decay_bound (x := PR) (r := 1 / 400) (d := 1 / 40000)
        (k0 := k3) (n := 2200) (by norm_num) (by norm_num) (by norm_num) (le_max_right _ _)
        fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          have hj := (hfirst 2200 le_rfl (by omega)).2 (k - k3) (by omega)
          rwa [Nat.add_sub_of_le hk.1] at hj
      have hPR3 : PR k3 ≤ 2 / 5 := by
        refine max_le ?_ (by norm_num)
        dsimp only [R]
        have hm_pos : (1 / (1 + sys.fl)) * sys.m2 k3 ≤ 131 / 1000 := by
          rcases le_total (sys.m2 k3) 0 with hm0 | hm0
          · exact (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hfl_pos.le) hm0).trans
              (by norm_num)
          · have hle1 : (1 / (1 + sys.fl)) ≤ 1 := div_le_one_of_le₀ (by linarith) hfl_pos.le
            calc (1 / (1 + sys.fl)) * sys.m2 k3 ≤ 1 * sys.m2 k3 :=
                  mul_le_mul_of_nonneg_right hle1 hm0
              _ = sys.m2 k3 := one_mul _
              _ ≤ 131 / 1000 := hm3
        linarith [(sys.hu2 k3).2]
      calc PR (k3 + 2200)
          ≤ PR k3 / (1 + (2200 : ℕ) * (1 / 400 : ℝ)) + (1 / 40000 : ℝ) / (1 / 400 : ℝ) := hdec
        _ ≤ (2 / 5 : ℝ) / (1 + 2200 * (1 / 400)) + (1 / 40000) / (1 / 400) := by
            gcongr; norm_num
        _ ≤ 3 / 40 := by norm_num
    have hafter : ∀ m : ℕ, k3 + 2200 + m ≤ k1_neg →
        sys.m2 (k3 + 2200 + m) ≤ 19 / 100 ∧ PR (k3 + 2200 + m) ≤ 3 / 40 := fun m hm ↦ by
      induction m with
      | zero =>
        rw [add_zero]
        exact ⟨(hfirst 2200 le_rfl (by omega)).1, hPR_2200⟩
      | succ m ih =>
        obtain ⟨ihm, ihPR⟩ := ih (by omega)
        rw [← add_assoc]
        set k := k3 + 2200 + m
        have hPR1 : PR (k + 1) ≤ 3 / 40 := by
          have hs1 := hR_step_dwell k (Finset.mem_Ico.mpr ⟨by omega, hm⟩) ihm
          linarith
        have hm1 : sys.m2 (k + 1) ≤ 19 / 100 := by
          by_cases hm15 : sys.m2 k ≤ 3 / 20
          · linarith [third_m2_step_le sys k]
          · push Not at hm15
            have hsk : sys.s k = -1 := hs_neg k (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            have hu_le : sys.u2 k - 1 / 5 ≤ PR k - (1 / (1 + sys.fl)) * sys.m2 k := by
              have h1 : R k ≤ PR k := le_max_left _ _
              have h2 : R k = (sys.u2 k - 1 / 5) + (1 / (1 + sys.fl)) * sys.m2 k := rfl
              linarith
            have hm_half : (1 / 2 : ℝ) * sys.m2 k ≤ (1 / (1 + sys.fl)) * sys.m2 k := by
              have h12 : (1 / 2 : ℝ) ≤ 1 / (1 + sys.fl) :=
                one_div_le_one_div_of_le hfl_pos (by linarith)
              exact mul_le_mul_of_nonneg_right h12 (by linarith)
            have hgu_neg : (1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k ≤ 0 := by
              rw [hsk]; linarith
            rw [sys.hm2_succ k]
            have hmul_np : sys.sig k * ((1 / 10 : ℝ) * (sys.s k - 1) + sys.u2 k) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sys.hsig k).1 hgu_neg
            linarith
        exact ⟨hm1, hPR1⟩
    intro k hk3 hk1
    by_cases hk22 : k ≤ k3 + 2200
    · obtain ⟨n, rfl⟩ : ∃ n, k = k3 + n := ⟨k - k3, (Nat.add_sub_of_le hk3).symm⟩
      exact ⟨(hfirst n (by omega) hk1).1, fun hle ↦ by
        have : n = 2200 := by omega
        subst this; exact hPR_2200⟩
    · push Not at hk22
      obtain ⟨m, rfl⟩ : ∃ m, k = k3 + 2200 + m :=
        ⟨k - (k3 + 2200), (Nat.add_sub_of_le hk22.le).symm⟩
      exact ⟨(hafter m hk1).1, fun _ ↦ (hafter m hk1).2⟩
  have hPR_6000 : ∀ k, k3 + 6000 ≤ k → k ≤ k1_neg → PR k ≤ 7 / 200 := fun k hk6 hk1 ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, k = k3 + n := ⟨k - k3, (Nat.add_sub_of_le (by omega)).symm⟩
    have hdec := affine_decay_bound (x := PR) (r := 1 / 400) (d := 1 / 40000)
      (k0 := k3) (n := n) (by norm_num) (by norm_num) (by norm_num) (le_max_right _ _)
      fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact hR_step_dwell j (Finset.mem_Ico.mpr ⟨hj.1, by omega⟩)
          (hm_dwell_le j hj.1 (by omega)).1
    have hPR3 : PR k3 ≤ 2 / 5 := by
      refine max_le ?_ (by norm_num)
      dsimp only [R]
      have hm_pos : (1 / (1 + sys.fl)) * sys.m2 k3 ≤ 131 / 1000 := by
        rcases le_total (sys.m2 k3) 0 with hm0 | hm0
        · exact (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hfl_pos.le) hm0).trans
            (by norm_num)
        · have hle1 : (1 / (1 + sys.fl)) ≤ 1 := div_le_one_of_le₀ (by linarith) hfl_pos.le
          calc (1 / (1 + sys.fl)) * sys.m2 k3 ≤ 1 * sys.m2 k3 :=
                mul_le_mul_of_nonneg_right hle1 hm0
            _ = sys.m2 k3 := one_mul _
            _ ≤ 131 / 1000 := hm3
      linarith [(sys.hu2 k3).2]
    have hn_cast : (6000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6000 ≤ n)
    have hden : (16 : ℝ) ≤ 1 + (n : ℝ) * (1 / 400) := by linarith
    calc PR (k3 + n)
        ≤ PR k3 / (1 + (n : ℝ) * (1 / 400)) + (1 / 40000 : ℝ) / (1 / 400 : ℝ) := hdec
      _ ≤ (2 / 5 : ℝ) / 16 + (1 / 40000) / (1 / 400) := by gcongr
      _ ≤ 7 / 200 := by norm_num
  let M : ℕ → ℝ := fun k ↦ max (sys.m2 k - 7 / 100) 0
  have hM_step : ∀ k ∈ Finset.Ico (k3 + 6000) k1_neg,
      M (k + 1) ≤ (1 - sys.sig k / 2) * M k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hPRk := hPR_6000 k hk.1 hk.2.le
    have hsk : sys.s k = -1 := hs_neg k (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hsig_nn := (sys.hsig k).1
    have hsig_le := (sys.hsig k).2
    have h1s_nn : 0 ≤ 1 - sys.sig k / 2 := by linarith
    refine max_le ?_ (mul_nonneg h1s_nn (le_max_right _ _))
    rw [sys.hm2_succ k, hsk]
    rcases le_total (sys.m2 k) 0 with hm0 | hm0
    · have hgu_le : (1 / 10 : ℝ) * (-1 - 1) + sys.u2 k ≤ 1 / 4 := by
        linarith [(sys.hu2 k).2]
      have hprod : sys.sig k * ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k) ≤ 1 / 40000 := by
        rcases le_total ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k) 0 with hgu | hgu
        · exact (mul_nonpos_of_nonneg_of_nonpos hsig_nn hgu).trans (by norm_num)
        · exact (mul_le_mul hsig_le hgu_le hgu (by norm_num)).trans (by norm_num)
      linarith [mul_nonneg h1s_nn (le_max_right (sys.m2 k - 7 / 100) 0)]
    · have hu_le : sys.u2 k - 1 / 5 ≤ PR k - (1 / (1 + sys.fl)) * sys.m2 k := by
        have h1 : R k ≤ PR k := le_max_left _ _
        have h2 : R k = (sys.u2 k - 1 / 5) + (1 / (1 + sys.fl)) * sys.m2 k := rfl
        linarith
      have hm_half : (1 / 2 : ℝ) * sys.m2 k ≤ (1 / (1 + sys.fl)) * sys.m2 k := by
        have h12 : (1 / 2 : ℝ) ≤ 1 / (1 + sys.fl) :=
          one_div_le_one_div_of_le hfl_pos (by linarith)
        exact mul_le_mul_of_nonneg_right h12 hm0
      have hgu_le : (1 / 10 : ℝ) * (-1 - 1) + sys.u2 k ≤ -(1 / 2 : ℝ) * (sys.m2 k - 7 / 100) := by
        linarith
      have hprod : sys.sig k * ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k) ≤
          -(sys.sig k / 2) * (sys.m2 k - 7 / 100) := by
        calc sys.sig k * ((1 / 10 : ℝ) * (-1 - 1) + sys.u2 k)
            ≤ sys.sig k * (-(1 / 2 : ℝ) * (sys.m2 k - 7 / 100)) :=
              mul_le_mul_of_nonneg_left hgu_le hsig_nn
          _ = -(sys.sig k / 2) * (sys.m2 k - 7 / 100) := by ring
      have hm_le_M : sys.m2 k - 7 / 100 ≤ M k := le_max_left _ _
      have h1s_mul : (1 - sys.sig k / 2) * (sys.m2 k - 7 / 100) ≤ (1 - sys.sig k / 2) * M k :=
        mul_le_mul_of_nonneg_left hm_le_M h1s_nn
      linarith
  have hm_k1_neg : sys.m2 k1_neg ≤ 99 / 1000 := by
    have htel := telescope_prod_le (B := M) (r := fun k ↦ sys.sig k / 2)
      (by omega : k3 + 6000 ≤ k1_neg)
      (fun k _ ↦ le_max_right _ _) (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; linarith [(sys.hsig k).1]) hM_step
    have hsum_pre : ∑ k ∈ Finset.Ico k3 (k3 + 6000), sys.sig k ≤ 6000 * (1 / 10000 : ℝ) := by
      calc ∑ k ∈ Finset.Ico k3 (k3 + 6000), sys.sig k
          ≤ ∑ _k ∈ Finset.Ico k3 (k3 + 6000), (1 / 10000 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (sys.hsig k).2
        _ = 6000 * (1 / 10000 : ℝ) := by simp
    have hsum_split : ∑ k ∈ Finset.Ico k3 k1_neg, sys.sig k =
        ∑ k ∈ Finset.Ico k3 (k3 + 6000), sys.sig k +
          ∑ k ∈ Finset.Ico (k3 + 6000) k1_neg, sys.sig k :=
      (Finset.sum_Ico_consecutive sys.sig (by omega) (by omega)).symm
    have hsum_rem : (7 : ℝ) ≤ ∑ k ∈ Finset.Ico (k3 + 6000) k1_neg, sys.sig k := by linarith
    have hden : (9 / 2 : ℝ) ≤ 1 + ∑ k ∈ Finset.Ico (k3 + 6000) k1_neg, sys.sig k / 2 := by
      rw [← Finset.sum_div]; linarith
    have hM6 : M (k3 + 6000) ≤ 3 / 25 := by
      refine max_le ?_ (by norm_num)
      linarith [(hm_dwell_le (k3 + 6000) (by omega) (by omega)).1]
    have hMk1 : M k1_neg ≤ 29 / 1000 := by
      calc M k1_neg
          ≤ M (k3 + 6000) / (1 + ∑ k ∈ Finset.Ico (k3 + 6000) k1_neg, sys.sig k / 2) := htel
        _ ≤ (3 / 25 : ℝ) / (9 / 2) := div_le_div₀ (by norm_num) hM6 (by norm_num) hden
        _ ≤ 29 / 1000 := by norm_num
    linarith [le_max_left (sys.m2 k1_neg - 7 / 100) 0]
  have htrans_inv : ∀ k, k1_neg ≤ k → k ≤ k2_neg - 1 →
      sys.m2 k ≤ 1 / 10 ∧ PR k ≤ 19 / 500 := fun k hk1 hk2 ↦ by
    induction k, hk1 using Nat.le_induction with
    | base =>
      exact ⟨by linarith, (hPR_6000 k1_neg (by omega) le_rfl).trans (by norm_num)⟩
    | succ m hm ih =>
      obtain ⟨ihm, ihPR⟩ := ih (Nat.le_of_lt hk2)
      have hm_le : sys.m2 m ≤ 19 / 100 := by linarith
      have hPR1 : PR (m + 1) ≤ 19 / 500 := by
        have hs1 := hR_step_trans m (Finset.mem_Ico.mpr ⟨by omega, hk2⟩) hm_le
        linarith
      have hm1 : sys.m2 (m + 1) ≤ 1 / 10 := by
        by_cases hm99 : sys.m2 m ≤ 199 / 2000
        · linarith [third_m2_step_le sys m]
        · push Not at hm99
          have hsm : sys.s m < -(9 / 10 : ℝ) := hs_trans m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
          have hu_le : sys.u2 m - 1 / 5 ≤ PR m - (1 / (1 + sys.fl)) * sys.m2 m := by
            have h1 : R m ≤ PR m := le_max_left _ _
            have h2 : R m = (sys.u2 m - 1 / 5) + (1 / (1 + sys.fl)) * sys.m2 m := rfl
            linarith
          have hm_half : (1 / 2 : ℝ) * sys.m2 m ≤ (1 / (1 + sys.fl)) * sys.m2 m := by
            have h12 : (1 / 2 : ℝ) ≤ 1 / (1 + sys.fl) :=
              one_div_le_one_div_of_le hfl_pos (by linarith)
            exact mul_le_mul_of_nonneg_right h12 (by linarith)
          have hgu_neg : (1 / 10 : ℝ) * (sys.s m - 1) + sys.u2 m ≤ 0 := by linarith
          rw [sys.hm2_succ m]
          have hmul_np : sys.sig m * ((1 / 10 : ℝ) * (sys.s m - 1) + sys.u2 m) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sys.hsig m).1 hgu_neg
          linarith
      exact ⟨hm1, hPR1⟩
  have hm_k2m1 : sys.m2 (k2_neg - 1) ≤ 1 / 10 := (htrans_inv (k2_neg - 1) (by omega) le_rfl).1
  have hm_k0' := third_m2_steps_le sys (a := k2_neg - 1) (b := k0') (by omega)
  have hk0'_sub : ((k0' - (k2_neg - 1) : ℕ) : ℝ) ≤ 59 := by
    exact_mod_cast (by omega : k0' - (k2_neg - 1) ≤ 59)
  linarith

private lemma oscThird_cycle_step (sysX : OscXSys) (sys3 : OscThirdSys)
    (hs_eq : ∀ k, sys3.s k = sysX.s k) (hsig_eq : ∀ k, sys3.sig k = sysX.sig k)
    {k0 : ℕ} (hs0 : sysX.s k0 = 1) (hD0 : sysX.D k0 ≤ sysX.T_exit)
    (hm0 : sys3.m2 k0 ≤ 11 / 100)
    (hbase : sys3.m2 k0 + sys3.u2 k0 ≤ 129 / 1000 ∨ sysX.D k0 ≤ -(sysX.T_exit - 1 / 50)) :
    ∃ k3 k0' : ℕ, k0 < k3 ∧ k3 < k0' ∧ k0 + 70000 ≤ k0' ∧
      sysX.s k3 = -1 ∧
      sys3.m2 k3 + (1 / 10 : ℝ) * (sys3.s k3 - 1) + sys3.u2 k3 ≤ -(1 / 500 : ℝ) ∧
      sysX.s k0' = 1 ∧ sysX.D k0' ≤ -(sysX.T_exit - 1 / 50) ∧
      sys3.m2 k0' ≤ 11 / 100 := by
  obtain ⟨k1, k2, k_mid, k3, k1_neg, k2_neg, k0', hk01, hk12, hk2m, hkm3, hk3_1,
    hk12', hk20', hk0'_le, hk0_k1, hsk1, hDk1, hk1_k2, _, hk32, _, _, hsk3, _, _,
    hs_neg, hsum_sig, hs_trans, _, hsk0', hDk0'⟩ := oscX_cycle_step sysX hs0 hD0
  have hpos_ge : ∀ k ∈ Finset.Ico k0 (k2 - 1),
      9 / 10 ≤ sys3.s k ∧ 9 / 10 ≤ sys3.s (k + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have f1 : ∀ j, k0 ≤ j → j < k2 → 9 / 10 ≤ sys3.s j := fun j hj0 hj2 ↦ by
      rw [hs_eq j]
      by_cases hj1 : j < k1
      · have h1 := hk0_k1 j (Finset.mem_Ico.mpr ⟨hj0, hj1⟩); linarith
      · exact (hk1_k2 j (Finset.mem_Ico.mpr ⟨by omega, hj2⟩)).le
    exact ⟨f1 k hk.1 (by omega), f1 (k + 1) (by omega) (by omega)⟩
  have hbase' : sys3.m2 k0 + sys3.u2 k0 ≤ 129 / 1000 ∨ 70000 ≤ (k2 - 1) - k0 := by
    rcases hbase with h | hD_neg
    · exact Or.inl h
    · refine Or.inr ?_
      have hsum_bd : sysX.D k1 - sysX.D k0 ≤ ((k1 - k0 : ℕ) : ℝ) * (1 / 5000 : ℝ) := by
        rw [oscX_D_sum_eq sysX hk01]
        calc ∑ k ∈ Finset.Ico k0 k1, 2 * sysX.sig k * sysX.s k
            ≤ ∑ _k ∈ Finset.Ico k0 k1, (1 / 5000 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              nlinarith [(sysX.hsig_bd k).1, (sysX.hsig_bd k).2, (sysX.hs_mem k).2]
          _ = ((k1 - k0 : ℕ) : ℝ) * (1 / 5000 : ℝ) := by simp
      have hk1_sub : 70000 ≤ k1 - k0 := by
        by_contra hlt
        have hcast : ((k1 - k0 : ℕ) : ℝ) ≤ 70000 := by exact_mod_cast (by omega : k1 - k0 ≤ 70000)
        linarith [sysX.hT_ge.1]
      omega
  obtain ⟨hm_k2m1, hS_k2m1⟩ := third_pos_dwell_bound sys3 (by omega : k0 ≤ k2 - 1)
    hpos_ge hm0 hbase'
  have hm_k3 : sys3.m2 k3 ≤ 131 / 1000 := by
    have h1 := third_m2_steps_le sys3 (a := k2 - 1) (b := k3) (by omega)
    have hk3_sub : ((k3 - (k2 - 1) : ℕ) : ℝ) ≤ 59 := by
      exact_mod_cast (by omega : k3 - (k2 - 1) ≤ 59)
    linarith
  have hS_k3 : sys3.m2 k3 + sys3.u2 k3 ≤ 1778 / 9000 := by
    have h1 := third_steps_S_add sys3 (a := k2 - 1) (b := k3) (by omega)
    have hk3_sub : ((k3 - (k2 - 1) : ℕ) : ℝ) ≤ 59 := by
      exact_mod_cast (by omega : k3 - (k2 - 1) ≤ 59)
    have hmax_k2m1 : max (sys3.m2 (k2 - 1) + sys3.u2 (k2 - 1)) 0 ≤ 33 / 250 :=
      max_le hS_k2m1 (by norm_num)
    linarith [le_max_left (sys3.m2 k3 + sys3.u2 k3) 0]
  have hlam2_k3 : sys3.m2 k3 + (1 / 10 : ℝ) * (sys3.s k3 - 1) + sys3.u2 k3 ≤ -(1 / 500 : ℝ) := by
    rw [hs_eq k3, hsk3]; linarith
  have hsum_sig3 : 778 / 100 < ∑ k ∈ Finset.Ico k3 k1_neg, sys3.sig k := by
    have hcongr : ∑ k ∈ Finset.Ico k3 k1_neg, sys3.sig k =
        ∑ k ∈ Finset.Ico k3 k1_neg, sysX.sig k :=
      Finset.sum_congr rfl fun k _ ↦ hsig_eq k
    rw [hcongr]
    linarith [sysX.hT_ge.1]
  have hk_step : k0 + 70000 ≤ k0' := by
    by_contra hlt
    have hcard : (Finset.Ico k3 k1_neg).card ≤ 70000 := by rw [Nat.card_Ico]; omega
    have hsum_le : ∑ k ∈ Finset.Ico k3 k1_neg, sys3.sig k ≤ 70000 * (1 / 10000 : ℝ) := by
      calc ∑ k ∈ Finset.Ico k3 k1_neg, sys3.sig k
          ≤ ∑ _k ∈ Finset.Ico k3 k1_neg, (1 / 10000 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (sys3.hsig k).2
        _ = ((Finset.Ico k3 k1_neg).card : ℝ) * (1 / 10000 : ℝ) := by simp
        _ ≤ 70000 * (1 / 10000 : ℝ) := by gcongr; exact_mod_cast hcard
    linarith
  have hm_k0' := third_neg_dwell_bound sys3 hk3_1 hk12' hk20' hk0'_le
    (fun k hk ↦ hs_eq k ▸ hs_neg k hk) hsum_sig3 (fun k hk ↦ hs_eq k ▸ hs_trans k hk) hm_k3
  exact ⟨k3, k0', by omega, by omega, hk_step, hsk3, hlam2_k3, hsk0', hDk0', hm_k0'⟩

private theorem oscThird_infinitely_often (sysX : OscXSys) (sys3 : OscThirdSys)
    (hs_eq : ∀ k, sys3.s k = sysX.s k) (hsig_eq : ∀ k, sys3.sig k = sysX.sig k)
    (hs0 : sysX.s 0 = 1) (hD0 : sysX.D 0 ≤ sysX.T_exit)
    (hm0 : sys3.m2 0 = 0) (hu0 : sys3.u2 0 = 0) (K : ℕ) :
    ∃ k3 : ℕ, K ≤ k3 ∧ sysX.s k3 = -1 ∧
      sys3.m2 k3 + (1 / 10 : ℝ) * (sys3.s k3 - 1) + sys3.u2 k3 ≤ -(1 / 500 : ℝ) := by
  have hcyc : ∀ n : ℕ, ∃ k0 : ℕ, (n = 0 → k0 = 0) ∧
      (1 ≤ n → sysX.D k0 ≤ -(sysX.T_exit - 1 / 50)) ∧
      n ≤ k0 ∧ sysX.s k0 = 1 ∧ sysX.D k0 ≤ sysX.T_exit ∧ sys3.m2 k0 ≤ 11 / 100 := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨0, fun _ ↦ rfl, fun h ↦ by omega, le_rfl, hs0, hD0, by rw [hm0]; norm_num⟩
    | succ n ih =>
      obtain ⟨k0, hk0_z, hk0_pos, hnk0, hsk0, hDk0, hm_k0⟩ := ih
      have hbase : sys3.m2 k0 + sys3.u2 k0 ≤ 129 / 1000 ∨
          sysX.D k0 ≤ -(sysX.T_exit - 1 / 50) := by
        cases n with
        | zero =>
          rw [hk0_z rfl, hm0, hu0]; exact Or.inl (by norm_num)
        | succ m =>
          exact Or.inr (hk0_pos (by omega))
      obtain ⟨k3, k0', hk03, hk30', hk_step, _, _, hsk0', hDk0', hm_k0'⟩ :=
        oscThird_cycle_step sysX sys3 hs_eq hsig_eq hsk0 hDk0 hm_k0 hbase
      exact ⟨k0', fun h ↦ by omega, fun _ ↦ hDk0', by omega, hsk0',
        by linarith [sysX.hT_ge.1, sysX.hT_ge.2.1], hm_k0'⟩
  obtain ⟨k0, _, hk0_neg, hk0K, hsk0, hDk0, hm_k0⟩ := hcyc (K + 1)
  obtain ⟨k3, _, hk03, _, _, hsk3, hlam2_k3, _, _, _⟩ :=
    oscThird_cycle_step sysX sys3 hs_eq hsig_eq hsk0 hDk0 hm_k0 (Or.inr (hk0_neg (by omega)))
  exact ⟨k3, by omega, hsk3, hlam2_k3⟩

private noncomputable def oscPLADAXSys : OscXSys where
  s k := (oscPLADASeq k).x 0
  D k := (oscPLADASeq k).mu 0 - (oscPLADASeq k).mu 1
  pert k := (1 / 10 : ℝ) * (oscPLADASeq k).lam 2
  sig k := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k)
    (oscPLADASeq k).lam (oscPLADASeq k).mu
  a := 5 / 4
  eps := 1 / 10
  T_exit := 99 / 10
  T_hi := 103 / 10
  hs_mem k := (oscPLADASeq_inv k).hs_mem
  hD_succ k := (oscPLADASeq_step_coords k).2.1
  hs_succ k := (oscPLADASeq_step_coords k).1
  hpert_bd k := by
    have hb := oscInv_bounds (Or.inl rfl) (oscPLADASeq_inv k)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hb.hl2]
  hsig_bd k := by
    rw [pladaSigma_def, pladaDelta_def]
    exact ⟨le_min (by norm_num) (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩
  hsig_div k0 S := oscPLADASeq_sig_div k0 S
  ha1 := ⟨by norm_num, by norm_num⟩
  heps := ⟨by norm_num, by norm_num⟩
  hstay := by norm_num
  hstep_hi := by norm_num
  hstep_9 := by norm_num
  hstep_half := by norm_num
  hno_overshoot := by norm_num
  hT_ge := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def oscPPALAXSys : OscXSys where
  s k := (oscPPALASeq (k + 1)).x 0
  D k := (oscPPALASeq (k + 1)).mu 0 - (oscPPALASeq (k + 1)).mu 1
  pert k := (1 / 10 : ℝ) * (2 * (oscPPALASeq (k + 1)).lam 2 - (oscPPALASeq (k + 1)).mu 2)
  sig k := ppalaSigma (ppalaDelta 10000 1 (k + 1))
    (oscPPALASeq (k + 1)).lam (oscPPALASeq (k + 1)).mu
  a := 6 / 5
  eps := 3 / 20
  T_exit := 39 / 5
  T_hi := 83 / 10
  hs_mem k := (oscPPALASeq_inv_succ k).hs_mem
  hD_succ k := (oscPPALASeq_step_coords k).2.1
  hs_succ k := (oscPPALASeq_step_coords k).1
  hpert_bd k := by
    have hb := oscInv_bounds (Or.inr rfl) (oscPPALASeq_inv_succ k)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith [hb.h2l2]
  hsig_bd k := by
    rw [ppalaSigma_def, ppalaDelta_q_one]
    have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hd : 1 / (10000 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨div_nonneg (one_div_nonneg.mpr (by positivity)) (by positivity),
      le_trans (div_le_self (by positivity)
        (by linarith [sq_nonneg ‖(oscPPALASeq (k + 1)).lam - (oscPPALASeq (k + 1)).mu‖])) hd⟩
  hsig_div k0 S := oscPPALASeq_sig_div k0 S
  ha1 := ⟨by norm_num, by norm_num⟩
  heps := ⟨by norm_num, by norm_num⟩
  hstay := by norm_num
  hstep_hi := by norm_num
  hstep_9 := by norm_num
  hstep_half := by norm_num
  hno_overshoot := by norm_num
  hT_ge := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def oscPLADAThirdSys : OscThirdSys where
  fl := 0
  s k := (oscPLADASeq k).x 0
  m2 k := (oscPLADASeq k).mu 2
  u2 k := (oscPLADASeq k).u 2
  sig k := pladaSigma 1 (1 / 10000 : ℝ) (pladaDelta 1 k)
    (oscPLADASeq k).lam (oscPLADASeq k).mu
  hfl := Or.inl rfl
  hs_mem k := (oscPLADASeq_inv k).hs_mem
  hsig k := by
    rw [pladaSigma_def, pladaDelta_def]
    exact ⟨le_min (by norm_num) (div_nonneg (by positivity) (by positivity)), min_le_left _ _⟩
  hu2 k := ⟨(oscPLADASeq_inv k).hu2_ge, (oscPLADASeq_inv k).hu2_lt⟩
  hm2_succ k := by
    have h4 := (oscPLADASeq_step_coords k).2.2.2
    have hg := oscProb_g_apply (oscPLADASeq k).x
    rw [hg.2.2] at h4
    exact h4
  hu2_succ k := by
    have h3 := (oscPLADASeq_step_coords k).2.2.1
    have hg := oscProb_g_apply (oscPLADASeq k).x
    rw [hg.2.2] at h3
    rw [h3]
    congr 2
    ring

private noncomputable def oscPPALAThirdSys : OscThirdSys where
  fl := 1
  s k := (oscPPALASeq (k + 1)).x 0
  m2 k := (oscPPALASeq (k + 1)).mu 2
  u2 k := (oscPPALASeq (k + 1)).u 2
  sig k := ppalaSigma (ppalaDelta 10000 1 (k + 1))
    (oscPPALASeq (k + 1)).lam (oscPPALASeq (k + 1)).mu
  hfl := Or.inr rfl
  hs_mem k := (oscPPALASeq_inv_succ k).hs_mem
  hsig k := by
    rw [ppalaSigma_def, ppalaDelta_q_one]
    have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hd : 1 / (10000 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 10000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨div_nonneg (one_div_nonneg.mpr (by positivity)) (by positivity),
      le_trans (div_le_self (by positivity)
        (by linarith [sq_nonneg ‖(oscPPALASeq (k + 1)).lam - (oscPPALASeq (k + 1)).mu‖])) hd⟩
  hu2 k := ⟨(oscPPALASeq_inv_succ k).hu2_ge, (oscPPALASeq_inv_succ k).hu2_lt⟩
  hm2_succ k := by
    have h4 := (oscPPALASeq_step_coords k).2.2.2
    have hg := oscProb_g_apply (oscPPALASeq (k + 1)).x
    rw [hg.2.2] at h4
    exact h4
  hu2_succ k := by
    have h3 := (oscPPALASeq_step_coords k).2.2.1
    have hg1 := oscProb_g_apply (oscPPALASeq (k + 1)).x
    have hg2 := oscProb_g_apply (oscPPALASeq (k + 2)).x
    rw [hg1.2.2, hg2.2.2] at h3
    rw [h3]
    congr 2
    ring

end ThirdCoordCycle

/-! ### 4. Dual Feasibility Refutations -/

section DualRefutations

private noncomputable def chooseDualSubseq {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) : ℕ → ℕ
  | 0 => Classical.choose (hwit 0)
  | n + 1 => Classical.choose (hwit (chooseDualSubseq hwit n + 1))

private theorem chooseDualSubseq_spec {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) (n : ℕ) :
    P (chooseDualSubseq hwit n) := by
  cases n with
  | zero => exact (Classical.choose_spec (hwit 0)).2
  | succ n => exact (Classical.choose_spec (hwit (chooseDualSubseq hwit n + 1))).2

private theorem chooseDualSubseq_strictMono {P : ℕ → Prop} (hwit : ∀ K : ℕ, ∃ k ≥ K, P k) :
    StrictMono (chooseDualSubseq hwit) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hge := (Classical.choose_spec (hwit (chooseDualSubseq hwit n + 1))).1
  rw [chooseDualSubseq]
  omega

/-- Infinitely often, `oscPLADASeq` visits `x_k = -e₁` with `λ_k(2) ≤ -1/500 < 0`. -/
theorem oscPLADA_negPeak_witness (K : ℕ) :
    ∃ k ≥ K, (oscPLADASeq k).x 0 = -1 ∧ (oscPLADASeq k).lam 2 ≤ -(1 / 500 : ℝ) := by
  obtain ⟨k3, hk3, hsk3, hlam2⟩ :=
    oscThird_infinitely_often oscPLADAXSys oscPLADAThirdSys (fun _ ↦ rfl) (fun _ ↦ rfl)
      oscPLADASeq_zero_coords.1
      (by change (oscPLADASeq 0).mu 0 - (oscPLADASeq 0).mu 1 ≤ 99 / 10
          linarith [oscPLADASeq_zero_coords.2])
      oscPLADASeq_zero_third.1 oscPLADASeq_zero_third.2 K
  have hw := oscPLADASeq_inv k3
  have hl2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw.hlam
  have hg := oscProb_g_apply (oscPLADASeq k3).x
  simp only [PiLp.add_apply, hg.2.2] at hl2
  refine ⟨k3, hk3, hsk3, ?_⟩
  change (oscPLADASeq k3).mu 2 + (1 / 10 : ℝ) *
    ((oscPLADASeq k3).x 0 - 1) + (oscPLADASeq k3).u 2 ≤ -(1 / 500 : ℝ) at hlam2
  linarith

/-- Infinitely often, `oscPPALASeq` visits `x_k = -e₁` with `λ_k(2) ≤ -1/500 < 0`. -/
theorem oscPPALA_negPeak_witness (K : ℕ) :
    ∃ k ≥ K, (oscPPALASeq k).x 0 = -1 ∧ (oscPPALASeq k).lam 2 ≤ -(1 / 500 : ℝ) := by
  obtain ⟨k3, hk3, hsk3, hlam2⟩ :=
    oscThird_infinitely_often oscPPALAXSys oscPPALAThirdSys (fun _ ↦ rfl) (fun _ ↦ rfl)
      oscPPALASeq_one_coords.1
      (by change (oscPPALASeq 1).mu 0 - (oscPPALASeq 1).mu 1 ≤ 39 / 5
          linarith [oscPPALASeq_one_coords.2])
      oscPPALASeq_one_third.1 oscPPALASeq_one_third.2 K
  have hw := oscPPALASeq_inv_succ k3
  have hl2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hw.hlam
  have hg := oscProb_g_apply (oscPPALASeq (k3 + 1)).x
  simp only [PiLp.add_apply, hg.2.2] at hl2
  refine ⟨k3 + 1, by omega, hsk3, ?_⟩
  change (oscPPALASeq (k3 + 1)).mu 2 + (1 / 10 : ℝ) *
    ((oscPPALASeq (k3 + 1)).x 0 - 1) + (oscPPALASeq (k3 + 1)).u 2 ≤ -(1 / 500 : ℝ) at hlam2
  linarith

private theorem osc_neg_dual_contradiction {fl : ℝ} (hfl : fl = 0 ∨ fl = 1)
    {wSeq : ℕ → AlgoState 1 3} (hinv : ∀ k, OscInv fl (wSeq k))
    (hwit : ∀ K : ℕ, ∃ k ≥ K, (wSeq k).x 0 = -1 ∧ (wSeq k).lam 2 ≤ -(1 / 500 : ℝ))
    (hclaim : ∀ (bar_x : EuclideanSpace ℝ (Fin 1)) (bar_lam : EuclideanSpace ℝ (Fin 3))
      (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
      Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) → ∀ j : Fin 3, 0 ≤ bar_lam j) :
    False := by
  let idx := chooseDualSubseq hwit
  have hmem : ∀ n, (wSeq (idx n)).lam ∈ oscLamBox := fun n ↦
    (oscInv_bounds hfl (hinv (idx n))).hlam_box
  obtain ⟨blam, _, sub, hsub_mono, hlam⟩ := oscLamBox_isCompact.tendsto_subseq hmem
  let φ : ℕ → ℕ := idx ∘ sub
  have hφ : StrictMono φ := (chooseDualSubseq_strictMono hwit).comp hsub_mono
  have hP : ∀ n, (wSeq (φ n)).x 0 = -1 ∧ (wSeq (φ n)).lam 2 ≤ -(1 / 500 : ℝ) :=
    fun n ↦ chooseDualSubseq_spec hwit (sub n)
  let bx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  have hx_eq : (fun n ↦ (wSeq (φ n)).x) = fun _ ↦ bx := by
    ext n j
    fin_cases j
    exact (hP n).1
  have hx : Tendsto (fun n ↦ (wSeq (φ n)).x) atTop (𝓝 bx) := by
    rw [hx_eq]; exact tendsto_const_nhds
  have hl2_lim : Tendsto (fun n ↦ (wSeq (φ n)).lam 2) atTop (𝓝 (blam 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto blam |>.comp hlam
  have hbl2_le : blam 2 ≤ -(1 / 500 : ℝ) :=
    isClosed_Iic.mem_of_tendsto hl2_lim (Eventually.of_forall fun n ↦ (hP n).2)
  have hbl2_ge : 0 ≤ blam 2 := hclaim bx blam φ hφ hx hlam 2
  linarith

/-- Refutation of `lem_dual_feasibility_plada` (`arxiv.tex:331-333`): `oscPLADASeq` admits a
limit point `(bar_x, bar_λ)` with strictly negative third multiplier `bar_λ(2) ≤ -1/500 < 0`. -/
theorem refute_lem_dual_feasibility_plada :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg : ℝ)
        (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (wSeq 0).x ∈ effDom P.r → (wSeq 0).u ∈ nonnegOrthant m →
        (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq 0).x (wSeq 0).u (wSeq 0).mu →
        (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu → IsPLADATrajectory P hp wSeq →
        IsPLADATrajectoryLit P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ∀ j : Fin m, 0 ≤ bar_lam j := by
  intro h
  rcases oscillator_standing_nonvacuous with
    ⟨hr, hsk, hk, hLf, hLg, hDom, hSg, hVJ, hT1, hT2, hMp, _, _, _, _, hx0, hu0, hz0, hl0⟩
  have hclaim := h _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp
    (by rw [oscPLADASeq_zero]; exact hx0) (by rw [oscPLADASeq_zero]; exact hu0)
    (by rw [oscPLADASeq_zero, oscPLADAParams_fields.1, oscPLADAParams_fields.2, oscProb_rho]
        exact hl0)
    (by rw [oscPLADASeq_zero, oscPLADAParams_fields.1]; exact hz0) hT1 hT2
  exact osc_neg_dual_contradiction (Or.inl rfl) oscPLADASeq_inv oscPLADA_negPeak_witness hclaim

/-- Refutation of `lem_dual_feasibility_ppala` (`arxiv.tex:519-521`): `oscPPALASeq` admits a
limit point `(bar_x, bar_λ)` with strictly negative third multiplier `bar_λ(2) ≤ -1/500 < 0`. -/
theorem refute_lem_dual_feasibility_ppala :
    ¬ ∀ (n m : ℕ) (P : FuncConstrainedProb n m) (Lf Lg Dx Bg Mg B_lam B_u Ll : ℝ)
        (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (wSeq : ℕ → AlgoState n m),
        IsProperClosedConvex P.r → HasKKTAssumption P → HasSmoothKKTAssumption P →
        HasLipschitzGradF P Lf → HasLipschitzGradG P Lg → HasBoundedDom P Dx →
        HasBoundedConstraintValAndJac P Bg Mg → HasBoundedSubgradG P Mg →
        HasBoundedMultipliers (fun k ↦ (wSeq k).lam) →
        (∀ k, ‖(wSeq k).lam‖ ≤ B_lam) → (∀ k, ‖(wSeq k).u‖ ≤ B_u) →
        Ll = Lf + Lg * B_lam + rhoParam hp.alpha hp.beta * (Lg * B_u + Lg * Bg + Mg ^ 2) →
        w0.x ∈ effDom P.r → w0.u ∈ nonnegOrthant m →
        w0.lam = optLambda P (rhoParam hp.alpha hp.beta) w0.x w0.u w0.mu →
        w0.z = optZ hp.alpha w0.lam w0.mu → wSeq = ppalaSeq P hp w0 →
        IsPPALATrajectory P hp wSeq →
        ∀ (bar_x : EuclideanSpace ℝ (Fin n)) (bar_lam : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
          StrictMono φ → Tendsto (fun k ↦ (wSeq (φ k)).x) atTop (𝓝 bar_x) →
          Tendsto (fun k ↦ (wSeq (φ k)).lam) atTop (𝓝 bar_lam) →
          ∀ j : Fin m, 0 ≤ bar_lam j := by
  intro h
  rcases oscillator_standing_nonvacuous with
    ⟨hr, hsk, hk, hLf, hLg, hDom, hSg, hVJ, _, _, _, hT, hMp, hbd, hLl, hx0, hu0, hz0, hl0⟩
  have hclaim := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk hsk hLf hLg hDom hVJ hSg hMp
    (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2) hLl hx0 hu0
    (by rw [oscPPALAParams_fields.1, oscPPALAParams_fields.2.1, oscProb_rho]; exact hl0)
    (by rw [oscPPALAParams_fields.1]; exact hz0) oscPPALASeq_def hT
  let seq1 : ℕ → AlgoState 1 3 := fun k ↦ oscPPALASeq (k + 1)
  have hclaim1 : ∀ (bar_x : EuclideanSpace ℝ (Fin 1)) (bar_lam : EuclideanSpace ℝ (Fin 3))
      (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k ↦ (seq1 (φ k)).x) atTop (𝓝 bar_x) →
      Tendsto (fun k ↦ (seq1 (φ k)).lam) atTop (𝓝 bar_lam) → ∀ j : Fin 3, 0 ≤ bar_lam j := by
    intro bx bl φ hφ hx hlam j
    exact hclaim bx bl (fun n ↦ φ n + 1) (fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1)
      hx hlam j
  have hwit1 : ∀ K : ℕ, ∃ k ≥ K, (seq1 k).x 0 = -1 ∧ (seq1 k).lam 2 ≤ -(1 / 500 : ℝ) := by
    intro K
    obtain ⟨k, hkK, hxk, hlk⟩ := oscPPALA_negPeak_witness (K + 1)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    exact ⟨m, by omega, hxk, hlk⟩
  exact osc_neg_dual_contradiction (Or.inr rfl) oscPPALASeq_inv_succ hwit1 hclaim1

end DualRefutations

end Papers.arxiv_2406_17107
