module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13555.Representations

import Papers.arxiv_2410_13555.MainTheorem
import Papers.arxiv_2410_13555.TwoTheta

/-!
# Representation Theorems for Ternary Polygonal Sums (Part A2)

Formalization of Theorems `\label{Athm7}`–`\label{Athm12}` and their corollaries from Section 5
of `arXiv:2410.13555v1`, expressing mixed ternary representation counts involving squares,
triangular, generalized pentagonal, and generalized octagonal numbers via 2-, 4-, and
6-dissections of theta-function products derived from `mainThm3` and `thm2`.

## Main declarations

* `Papers.arxiv_2410_13555.athm7`: 2-dissection formulas for `G 1 1 2`.
* `Papers.arxiv_2410_13555.athm9`, `Papers.arxiv_2410_13555.athm9_cor`: 2- and 4-dissection
  formulas for `pG 4 1 1` and non-representability of $4k + 3$ as $4p_l + g_m + g_n$.
* `Papers.arxiv_2410_13555.athm8`, `Papers.arxiv_2410_13555.athm8_cor`: 2- and 4-dissection
  formulas for `tG 12 1 1` and non-representability of $4k + 3$ as $12t_l + g_m + g_n$.
* `Papers.arxiv_2410_13555.athm10`: 2-dissection formulas for `Rg 3 3 2`.
* `Papers.arxiv_2410_13555.athm11`, `Papers.arxiv_2410_13555.athm11_part1_nat`,
  `Papers.arxiv_2410_13555.athm11_cor`: 2- and 4-dissection formulas for `Rp 3 3 4` and
  non-representability of $4k + 1$ as $3l^2 + 3m^2 + 4p_n$.
* `Papers.arxiv_2410_13555.athm12`: 6-dissection formulas for `pG 2 1 1`.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 5, lines 1054–1161
  (`\label{Athm7}`–`\label{Athm12}` and corollaries).

## Formalization Notes

* In `\label{Athm11}` (`pro-3theta-repers.tex`, lines 1126–1131),
  parts 2 and 3 in `arXiv:2410.13555v1` write $Rp(3,3,2; 4N+3)$ and $Rp(3,3,2; 4N+1)$, whereas
  the generating-function identity $\varphi^2(q^3) X(q^4)$ and the immediately following
  corollary ($3l^2 + 3m^2 + 4p_n$) correspond to $Rp(3,3,4; \cdot)$. Both parts are formalized
  here with $Rp(3,3,4; \cdot)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries

/-! ### Private Generating-Series, Dissection, and Theta Helpers -/

private lemma norm_pow_lt_one_a2 {m : ℕ} (hm : m ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private inductive PSExpr where
  | zero : PSExpr
  | phi (m : ℕ) (hm : m ≠ 0 := by decide) : PSExpr
  | psi (m : ℕ) (hm : m ≠ 0 := by decide) : PSExpr
  | x (m : ℕ) (hm : m ≠ 0 := by decide) : PSExpr
  | y (m : ℕ) (hm : m ≠ 0 := by decide) : PSExpr
  | add (a b : PSExpr) : PSExpr
  | sub (a b : PSExpr) : PSExpr
  | cmul (c : ℤ) (a : PSExpr) : PSExpr
  | xmul (a : PSExpr) : PSExpr
  | mul (a b : PSExpr) : PSExpr

private noncomputable def PSExpr.ps : PSExpr → ℤ⟦X⟧
  | .zero => 0
  | .phi m hm => expand m hm (ramanujanPhi ℤ)
  | .psi m hm => expand m hm (ramanujanPsi ℤ)
  | .x m hm => expand m hm (thetaXPS ℤ)
  | .y m hm => expand m hm (thetaYPS ℤ)
  | .add a b => a.ps + b.ps
  | .sub a b => a.ps - b.ps
  | .cmul c a => C c * a.ps
  | .xmul a => X * a.ps
  | .mul a b => a.ps * b.ps

private noncomputable def PSExpr.ev (q : ℂ) : PSExpr → ℂ
  | .zero => 0
  | .phi m _ => phiC (q ^ m)
  | .psi m _ => psiC (q ^ m)
  | .x m _ => thetaXC (q ^ m)
  | .y m _ => thetaYC (q ^ m)
  | .add a b => a.ev q + b.ev q
  | .sub a b => a.ev q - b.ev q
  | .cmul c a => (c : ℂ) * a.ev q
  | .xmul a => q * a.ev q
  | .mul a b => a.ev q * b.ev q

private lemma PSExpr.od (e : PSExpr) : ((e.ps).map (Int.castRingHom ℂ)).OnOpenDisc 1 := by
  induction e with
  | zero => rw [ps, map_zero]; exact onOpenDisc_zero
  | phi m hm =>
    rw [ps, map_int_expand, map_ramanujanPhi_int]; exact onOpenDisc_expand_ramanujanPhi hm
  | psi m hm =>
    rw [ps, map_int_expand, map_ramanujanPsi_int]; exact onOpenDisc_expand_ramanujanPsi hm
  | x m hm => rw [ps, map_int_expand, map_thetaXPS_int]; exact onOpenDisc_expand_thetaXPS hm
  | y m hm => rw [ps, map_int_expand, map_thetaYPS_int]; exact onOpenDisc_expand_thetaYPS hm
  | add _ _ ia ib => rw [ps, map_add]; exact ia.add ib
  | sub _ _ ia ib => rw [ps, map_sub]; exact ia.sub ib
  | cmul _ _ ia => rw [ps, map_mul, PowerSeries.map_C]; exact (onOpenDisc_C _).mul ia
  | xmul _ ia => rw [ps, map_mul, PowerSeries.map_X]; exact onOpenDisc_X.mul ia
  | mul _ _ ia ib => rw [ps, map_mul]; exact ia.mul ib

private lemma PSExpr.evalAt (e : PSExpr) {q : ℂ} (hq : ‖q‖ < 1) :
    ((e.ps).map (Int.castRingHom ℂ)).evalAt q = e.ev q := by
  induction e with
  | zero => rw [ps, ev, map_zero, evalAt_zero]
  | phi m hm =>
    rw [ps, ev, map_int_expand, map_ramanujanPhi_int, evalAt_expand_ramanujanPhi hm hq]
  | psi m hm =>
    rw [ps, ev, map_int_expand, map_ramanujanPsi_int, evalAt_expand_ramanujanPsi hm hq]
  | x m hm => rw [ps, ev, map_int_expand, map_thetaXPS_int, evalAt_expand_thetaXPS hm hq]
  | y m hm => rw [ps, ev, map_int_expand, map_thetaYPS_int, evalAt_expand_thetaYPS hm hq]
  | add a b ia ib => rw [ps, ev, map_add, a.od.evalAt_add b.od hq, ia, ib]
  | sub a b ia ib => rw [ps, ev, map_sub, onOpenDisc_evalAt_sub a.od b.od hq, ia, ib]
  | cmul c a ia => rw [ps, ev, map_mul, PowerSeries.map_C, evalAt_C_mul a.od _ hq, ia]; rfl
  | xmul a ia =>
    rw [ps, ev, map_mul, PowerSeries.map_X, onOpenDisc_X.evalAt_mul a.od hq, evalAt_X, ia]
  | mul a b ia ib => rw [ps, ev, map_mul, a.od.evalAt_mul b.od hq, ia, ib]

private lemma od_term (m k : ℕ) [NeZero m] {f : ℤ⟦X⟧}
    (hf : (f.map (Int.castRingHom ℂ)).OnOpenDisc 1) :
    ((X ^ k * expand m (NeZero.ne m) f).map (Int.castRingHom ℂ)).OnOpenDisc 1 := by
  rw [map_mul, map_pow, PowerSeries.map_X, map_int_expand]
  exact (onOpenDisc_X_pow k).mul (onOpenDisc_expand _ hf)

private lemma ev_term (m k : ℕ) [NeZero m] {f : ℤ⟦X⟧}
    (hf : (f.map (Int.castRingHom ℂ)).OnOpenDisc 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ((X ^ k * expand m (NeZero.ne m) f).map (Int.castRingHom ℂ)).evalAt z =
      z ^ k * (f.map (Int.castRingHom ℂ)).evalAt (z ^ m) := by
  rw [map_mul, map_pow, PowerSeries.map_X, map_int_expand,
    (onOpenDisc_X_pow k).evalAt_mul (onOpenDisc_expand _ hf) hz, evalAt_X_pow,
    evalAt_expand _ hf hz]

private lemma lift_two_gen {L g₀ g₁ : ℤ⟦X⟧}
    (hL : (L.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (hg₀ : (g₀.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (hg₁ : (g₁.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      (L.map (Int.castRingHom ℂ)).evalAt q =
        (g₀.map (Int.castRingHom ℂ)).evalAt (q ^ 2) +
          q * (g₁.map (Int.castRingHom ℂ)).evalAt (q ^ 2)) :
    L = expand 2 (NeZero.ne 2) g₀ + X * expand 2 (NeZero.ne 2) g₁ := by
  have o0 := od_term 2 0 hg₀; have o1 := od_term 2 1 hg₁
  rw [pow_zero, one_mul] at o0; rw [pow_one] at o1
  refine eq_of_onOpenDisc_map_evalAt_eq hL ?_ fun q hq0 hq1 ↦ ?_
  · rw [map_add]; exact o0.add o1
  · rw [map_add, o0.evalAt_add o1 hq1, ← one_mul (expand 2 _ g₀), ← pow_zero X,
      ev_term 2 0 hg₀ hq1, pow_zero, one_mul, ← pow_one X, ev_term 2 1 hg₁ hq1, pow_one]
    exact heq q (norm_pos_iff.mp hq0) hq1

private lemma lift_two (L g₀ g₁ : PSExpr)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → L.ev q = g₀.ev (q ^ 2) + q * g₁.ev (q ^ 2)) :
    L.ps = expand 2 (NeZero.ne 2) g₀.ps + X * expand 2 (NeZero.ne 2) g₁.ps := by
  refine lift_two_gen L.od g₀.od g₁.od fun q hq0 hq1 ↦ ?_
  rw [L.evalAt hq1, g₀.evalAt (norm_pow_lt_one_a2 (NeZero.ne 2) hq1),
    g₁.evalAt (norm_pow_lt_one_a2 (NeZero.ne 2) hq1)]
  exact heq q hq0 hq1

private lemma lift_two_four (L g₀ h₀ h₁ : PSExpr)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      L.ev q = g₀.ev (q ^ 2) + q * h₀.ev (q ^ 4) + q ^ 3 * h₁.ev (q ^ 4)) :
    L.ps = expand 2 (NeZero.ne 2) g₀.ps +
      X * expand 2 (NeZero.ne 2)
        (expand 2 (NeZero.ne 2) h₀.ps + X * expand 2 (NeZero.ne 2) h₁.ps) := by
  have o0 := od_term 2 0 h₀.od; have o1 := od_term 2 1 h₁.od
  rw [pow_zero, one_mul] at o0; rw [pow_one] at o1
  refine lift_two_gen L.od g₀.od (by rw [map_add]; exact o0.add o1) fun q hq0 hq1 ↦ ?_
  have hq2 := norm_pow_lt_one_a2 (NeZero.ne 2) hq1
  have hq4 := norm_pow_lt_one_a2 (NeZero.ne 4) hq1
  rw [L.evalAt hq1, g₀.evalAt hq2, map_add, o0.evalAt_add o1 hq2,
    ← one_mul (expand 2 _ h₀.ps), ← pow_zero X, ev_term 2 0 h₀.od hq2, pow_zero, one_mul,
    ← pow_one X, ev_term 2 1 h₁.od hq2, pow_one, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    h₀.evalAt hq4, h₁.evalAt hq4]
  linear_combination heq q hq0 hq1

private lemma lift_six (L g₀ g₁ g₂ g₃ g₄ g₅ : PSExpr)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      L.ev q = g₀.ev (q ^ 6) + q * g₁.ev (q ^ 6) + q ^ 2 * g₂.ev (q ^ 6) +
        q ^ 3 * g₃.ev (q ^ 6) + q ^ 4 * g₄.ev (q ^ 6) + q ^ 5 * g₅.ev (q ^ 6)) :
    L.ps = expand 6 (NeZero.ne 6) g₀.ps + X * expand 6 (NeZero.ne 6) g₁.ps +
      X ^ 2 * expand 6 (NeZero.ne 6) g₂.ps + X ^ 3 * expand 6 (NeZero.ne 6) g₃.ps +
      X ^ 4 * expand 6 (NeZero.ne 6) g₄.ps + X ^ 5 * expand 6 (NeZero.ne 6) g₅.ps := by
  have o0 := od_term 6 0 g₀.od; have o1 := od_term 6 1 g₁.od
  have o2 := od_term 6 2 g₂.od; have o3 := od_term 6 3 g₃.od
  have o4 := od_term 6 4 g₄.od; have o5 := od_term 6 5 g₅.od
  rw [pow_zero, one_mul] at o0; rw [pow_one] at o1
  refine eq_of_onOpenDisc_map_evalAt_eq L.od ?_ fun q hq0 hq1 ↦ ?_
  · simp only [map_add]; exact ((((o0.add o1).add o2).add o3).add o4).add o5
  · have hq6 := norm_pow_lt_one_a2 (NeZero.ne 6) hq1
    simp only [map_add]
    rw [((((o0.add o1).add o2).add o3).add o4).evalAt_add o5 hq1,
      (((o0.add o1).add o2).add o3).evalAt_add o4 hq1,
      ((o0.add o1).add o2).evalAt_add o3 hq1, (o0.add o1).evalAt_add o2 hq1,
      o0.evalAt_add o1 hq1, ev_term 6 2 g₂.od hq1, ev_term 6 3 g₃.od hq1,
      ev_term 6 4 g₄.od hq1, ev_term 6 5 g₅.od hq1, L.evalAt hq1,
      g₂.evalAt hq6, g₃.evalAt hq6, g₄.evalAt hq6, g₅.evalAt hq6]
    rw [← one_mul (expand 6 _ g₀.ps), ← pow_zero X, ev_term 6 0 g₀.od hq1, pow_zero, one_mul,
      ← pow_one X, ev_term 6 1 g₁.od hq1, pow_one, g₀.evalAt hq6, g₁.evalAt hq6]
    exact heq q (norm_pos_iff.mp hq0) hq1

private lemma coeff_dissect_two_four {f g₀ h₀ h₁ : ℤ⟦X⟧}
    (hf : f = expand 2 (NeZero.ne 2) g₀ +
      X * expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) h₀ + X * expand 2 (NeZero.ne 2) h₁))
    (N : ℕ) :
    coeff (2 * N) f = coeff N g₀ ∧
      coeff (4 * N + 1) f = coeff N h₀ ∧
      coeff (4 * N + 3) f = coeff N h₁ := by
  have h2 := coeff_dissect_two hf
  have h4 := coeff_dissect_two
    (rfl : expand 2 (NeZero.ne 2) h₀ + X * expand 2 (NeZero.ne 2) h₁ = _)
  refine ⟨(h2 N).1, ?_, ?_⟩
  · rw [show 4 * N + 1 = 2 * (2 * N) + 1 by ring, (h2 (2 * N)).2, (h4 N).1]
  · rw [show 4 * N + 3 = 2 * (2 * N + 1) + 1 by ring, (h2 (2 * N + 1)).2, (h4 N).2]

private lemma coeff_X_mul_sub {F : ℤ⟦X⟧} {cnt : ℤ → ℕ}
    (hneg : ∀ k : ℤ, k < 0 → cnt k = 0) (hcoeff : ∀ n : ℕ, coeff n F = (cnt n : ℤ))
    (N : ℕ) : coeff N (X * F) = (cnt ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub hneg hcoeff 1 N

private lemma ramanujanF_neg_left {r s t : ℕ} (hrs : 2 * r < s) (ht : s - 2 * r = t)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ramanujanF (q ^ r)⁻¹ (q ^ s) = (q ^ r)⁻¹ * ramanujanF (q ^ t) (q ^ r) := by
  have h1 := (l3 (by omega : r < s) hq0 hq1).1
  have hm : (s : ℤ) / ((s : ℤ) - r) = 1 := by
    nth_rw 1 [show (s : ℤ) = ((s : ℤ) - r) * 1 + r by ring]
    rw [Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      add_zero]
  rw [hm, show (1 : ℤ) * ((s : ℤ) - r) - r = (t : ℤ) by omega,
    show -(1 : ℤ) * ((s : ℤ) - r) + s = (r : ℤ) by ring,
    show (1 : ℤ) * (r : ℤ) - 1 * (1 - 1) * ((s : ℤ) - r) / 2 = r by norm_num,
    zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast] at h1
  exact h1

private lemma ramanujanF_neg_right {r s t : ℕ} (hrs : 2 * r < s) (ht : s - 2 * r = t)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ramanujanF (q ^ s) (q ^ r)⁻¹ = (q ^ r)⁻¹ * ramanujanF (q ^ t) (q ^ r) := by
  rw [ramanujanF_comm, ramanujanF_neg_left hrs ht hq0 hq1]

private lemma ramanujanF_pow_one (n : ℕ) [NeZero n] {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (q ^ n) 1 = 2 * psiC (q ^ n) := by
  rw [ramanujanF_comm, ramanujanF_one_left (norm_pow_lt_one_a2 (NeZero.ne n) hq), ← psiC_def]

private lemma ramanujanF_one_pow (n : ℕ) [NeZero n] {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF 1 (q ^ n) = 2 * psiC (q ^ n) := by
  rw [ramanujanF_one_left (norm_pow_lt_one_a2 (NeZero.ne n) hq), ← psiC_def]

private lemma ediv2_eq {a : ℤ} (b : ℤ) (h : a = 2 * b) : a / 2 = b := by rw [h]; omega

private lemma mainThm3_k2_octSq {i j : ℤ} (hij : i + j = 12) {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaYC q ^ 2 * ramanujanF (q ^ i) (q ^ j) =
      phiC (q ^ 6) *
          (ramanujanF (q ^ (10 + i)) (q ^ (2 + j)) * ramanujanF (q ^ (10 + j)) (q ^ (2 + i)) +
            q ^ i * ramanujanF (q ^ (22 + i)) (q ^ (j - 10)) *
              ramanujanF (q ^ (j - 2)) (q ^ (14 + i))) +
        2 * psiC (q ^ 12) *
          (q ^ 5 * ramanujanF (q ^ (16 + i)) (q ^ (j - 4)) *
              ramanujanF (q ^ (16 + j)) (q ^ (i - 4)) +
            q * ramanujanF (q ^ (4 + i)) (q ^ (8 + j)) *
              ramanujanF (q ^ (4 + j)) (q ^ (8 + i))) := by
  have hm := mainThm3 (k := 2) (r := 1) one_pos (by decide) (by decide)
    (g := 5) (h := 1) (u := 5) (v := 1) (i := i) (j := j) (by decide) (by decide) (by omega)
    rfl (by omega) (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    hq0 hq1
  dsimp only at hm
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, one_mul, hδ, mul_zero, zero_mul,
    add_zero, zpow_zero, ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ (5 : ℤ)) (q ^ (1 : ℤ)) *
      ramanujanF (q ^ (5 : ℤ)) (q ^ (1 : ℤ)) = thetaYC q ^ 2 := by
    rw [ramanujanF_comm, zpow_one, zpow_ofNat, ← thetaYC_def, sq]
  have hp1 : ((2 : ℤ) - 1) * (i + j) + (5 - 1) - (5 - 1) = 12 := by omega
  have hp2 : ((2 : ℤ) - 1) * (i + j) - (5 - 1) + (5 - 1) = 12 := by omega
  have hp3 : 2 * 1 * ((2 : ℤ) - 1) * (i + j) + (5 - 1) - (5 - 1) = 24 := by omega
  have hs1 : Finset.Icc ((2 - (2 : ℤ)) / 2) ((2 : ℤ) / 2) = {0, 1} := by decide
  have hs2 : Finset.Icc (1 : ℤ) (((2 : ℤ) + 1) / 2) = {1} := by decide
  have hs3 : Finset.Icc (1 : ℤ) ((2 : ℤ) / 2) = {1} := by decide
  rw [hlhs, hp1, hp2, hp3, show (-(5 - (1 : ℤ)) + (5 - 1)) = 0 by norm_num,
    show (12 : ℤ) / 2 = 6 by norm_num, show (24 : ℤ) / 2 = 12 by norm_num, Int.zero_ediv,
    zpow_ofNat, zpow_ofNat, zpow_ofNat, zpow_zero, pow_zero, one_mul, ← phiC_def,
    ramanujanF_pow_one 12 hq1, hs1, hs2, hs3, Finset.sum_pair (by decide), Finset.sum_singleton,
    Finset.sum_singleton, zero_mul, Int.zero_ediv, zpow_zero, one_mul] at hm
  rw [hm]
  congr 1
  · congr 1; congr 1
    · rw [ediv2_eq (10 + i) (by omega), ediv2_eq (2 + j) (by omega),
        ediv2_eq (10 + j) (by omega), ediv2_eq (2 + i) (by omega)]
    · rw [ediv2_eq i (by omega), ediv2_eq (22 + i) (by omega), ediv2_eq (j - 10) (by omega),
        ediv2_eq (j - 2) (by omega), ediv2_eq (14 + i) (by omega)]
  · congr 1; congr 1
    · have hq5 : (((5 : ℤ) + 1 + (5 - 1) + (i + j) * (-2 + 1 + 2 * 1 - 1) ^ 2 / 4 +
          (i - j) * (-2 + 1 + 2 * 1 - 1) / 2) / 2) = 5 := by norm_num
      rw [hq5, zpow_ofNat, ediv2_eq (16 + i) (by omega), ediv2_eq (j - 4) (by omega),
        ediv2_eq (16 + j) (by omega), ediv2_eq (i - 4) (by omega)]
    · have hq1e : (((5 : ℤ) + 1 - (5 - 1) + (i + j) * (2 - 1 - 2 * 1 + 1) ^ 2 / 4 +
          (i - j) * (2 - 1 - 2 * 1 + 1) / 2) / 2) = 1 := by norm_num
      rw [hq1e, zpow_one, ediv2_eq (4 + i) (by omega), ediv2_eq (8 + j) (by omega),
        ediv2_eq (4 + j) (by omega), ediv2_eq (8 + i) (by omega)]

private lemma thm2_k2 {s t i j : ℤ} (hS : 0 < s + t) (hS3 : 0 < i + j) (h : s + t = i + j)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ramanujanF (q ^ s) (q ^ t) * ramanujanF (q ^ i) (q ^ j) =
      ramanujanF (q ^ (s + i)) (q ^ (t + j)) * ramanujanF (q ^ (s + j)) (q ^ (t + i)) +
        q ^ i * ramanujanF (q ^ (2 * i + j + s)) (q ^ (t - i)) *
          ramanujanF (q ^ (s - i)) (q ^ (2 * i + j + t)) := by
  have hm := thm2 (k := 2) (r := 1) one_pos (by decide) (by decide)
    hS hS3 (by omega) (ε := 1) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, one_mul, hδ, mul_zero,
    ramanujanFδ_zero] at hm
  have hs : Finset.Icc ((2 - (2 : ℤ)) / 2) ((2 : ℤ) / 2) = {0, 1} := by decide
  rw [hs, Finset.sum_pair (by decide)] at hm
  rw [hm]
  congr 1
  · rw [zpow_zero, one_mul, zero_mul, Int.zero_ediv, zpow_zero, one_mul,
      ediv2_eq (s + i) (by linarith), ediv2_eq (t + j) (by linarith),
      ediv2_eq (s + j) (by linarith), ediv2_eq (t + i) (by linarith)]
  · rw [zpow_zero, one_mul, one_mul, ediv2_eq i (by linarith),
      ediv2_eq (2 * i + j + s) (by linarith), ediv2_eq (t - i) (by linarith),
      ediv2_eq (s - i) (by linarith), ediv2_eq (2 * i + j + t) (by linarith)]

private lemma phiC_sq_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC q ^ 2 = phiC (q ^ 2) ^ 2 + 4 * q * psiC (q ^ 4) ^ 2 := by
  have h := thm2_k2 (s := 1) (t := 1) (i := 1) (j := 1) (by decide) (by decide) rfl hq0 hq1
  norm_num at h
  rw [← phiC_def, ← sq, ← phiC_def, ← sq, ramanujanF_pow_one 4 hq1,
    ramanujanF_one_pow 4 hq1] at h
  linear_combination h

/-! ### Theorem `athm7` -/

private lemma athm7_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaYC q ^ 2 * thetaYC (q ^ 2) =
      phiC (q ^ 6) * phiC (q ^ 12) * thetaYC (q ^ 4) +
        2 * q * psiC (q ^ 6) * psiC (q ^ 12) * thetaXC (q ^ 2) +
        2 * q ^ 2 * phiC (q ^ 6) * psiC (q ^ 24) * thetaXC (q ^ 8) := by
  have hm := mainThm3_k2_octSq (i := 10) (j := 2) rfl hq0 hq1
  norm_num at hm
  rw [show q ^ 10 = (q ^ 2) ^ 5 by ring, ramanujanF_comm ((q ^ 2) ^ 5) (q ^ 2), ← thetaYC_def,
    show q ^ 20 = (q ^ 4) ^ 5 by ring, ramanujanF_comm ((q ^ 4) ^ 5) (q ^ 4), ← thetaYC_def,
    ← phiC_def, ramanujanF_neg_right (r := 8) (s := 32) (t := 16) (by decide) rfl hq0 hq1,
    ramanujanF_one_pow 24 hq1,
    ramanujanF_neg_right (r := 2) (s := 26) (t := 22) (by decide) rfl hq0 hq1,
    show q ^ 18 = (q ^ 6) ^ 3 by ring, ramanujanF_comm ((q ^ 6) ^ 3) (q ^ 6), ← psiC_def,
    ramanujanF_comm (q ^ 16) (q ^ 8), show q ^ 16 = (q ^ 8) ^ 2 by ring,
    ← thetaXC_def, show (q ^ 2) ^ 5 = q ^ 10 by ring] at hm
  have h1 : q ^ 10 * ((q ^ 8)⁻¹ * thetaXC (q ^ 8)) = q ^ 2 * thetaXC (q ^ 8) := by
    field_simp [hq0]
  have h2 : q ^ 5 * ((q ^ 2)⁻¹ * ramanujanF (q ^ 22) (q ^ 2)) =
      q ^ 3 * ramanujanF (q ^ 22) (q ^ 2) := by field_simp [hq0]
  have hX2 : ramanujanF (q ^ 14) (q ^ 10) + q ^ 2 * ramanujanF (q ^ 22) (q ^ 2) =
      thetaXC (q ^ 2) := by
    rw [thetaXC_two_dissect (norm_pow_lt_one_a2 (NeZero.ne 2) hq1),
      show (q ^ 2) ^ 7 = q ^ 14 by ring, show (q ^ 2) ^ 5 = q ^ 10 by ring,
      show (q ^ 2) ^ 11 = q ^ 22 by ring]
  rw [h1, h2] at hm
  linear_combination hm + 2 * q * psiC (q ^ 12) * psiC (q ^ 6) * hX2

/-- **Representation Theorem (`\label{Athm7}`, `\eqref{Athm7.1}`–`\eqref{Athm7.2}`)**:
$G(1, 1, 2; 2N) = Rg(3, 6, 2; N) + 2\,rtp(3, 12, 4; N - 1)$ and
$G(1, 1, 2; 2N + 1) = 2\,Tp(3, 6, 1; N)$. -/
theorem athm7 (N : ℕ) :
    G 1 1 2 (2 * N) = Rg 3 6 2 N + 2 * rtp 3 12 4 ((N : ℤ) - 1) ∧
      G 1 1 2 (2 * N + 1) = 2 * Tp 3 6 1 N := by
  have hps := lift_two
    (.mul (.mul (.y 1) (.y 1)) (.y 2))
    (.add (.mul (.mul (.phi 3) (.phi 6)) (.y 2))
      (.cmul 2 (.xmul (.mul (.mul (.phi 3) (.psi 12)) (.x 4)))))
    (.cmul 2 (.mul (.mul (.psi 3) (.psi 6)) (.x 1)))
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm7_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h0, h1⟩ := coeff_dissect_two hps N
  rw [coeff_G _ _ _ (2 * N), map_add, coeff_Rg _ _ _ N, coeff_C_mul,
    coeff_X_mul_sub (fun _ hk ↦ by rw [rtp_def]; exact repCount_neg _ _ _ _ _ _ hk)
      (fun n ↦ coeff_rtp _ _ _ n) N] at h0
  rw [coeff_G _ _ _ (2 * N + 1), coeff_C_mul, coeff_Tp _ _ _ N] at h1
  push_cast at h0 h1
  exact ⟨Int.natCast_inj.mp h0, Int.natCast_inj.mp h1⟩

/-! ### Theorem `athm9` and Corollary -/

private lemma athm9_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaXC (q ^ 4) * thetaYC q ^ 2 =
      phiC (q ^ 6) * psiC (q ^ 6) * thetaXC (q ^ 2) +
        2 * q * phiC (q ^ 12) * psiC (q ^ 12) * thetaXC (q ^ 8) +
        4 * q ^ 5 * psiC (q ^ 12) * psiC (q ^ 24) * thetaYC (q ^ 4) := by
  have hm := mainThm3_k2_octSq (i := 8) (j := 4) rfl hq0 hq1
  norm_num at hm
  rw [show q ^ 8 = (q ^ 4) ^ 2 by ring, ramanujanF_comm ((q ^ 4) ^ 2) (q ^ 4), ← thetaXC_def,
    show q ^ 18 = (q ^ 6) ^ 3 by ring, ramanujanF_comm ((q ^ 6) ^ 3) (q ^ 6), ← psiC_def,
    ramanujanF_neg_right (r := 6) (s := 30) (t := 18) (by decide) rfl hq0 hq1,
    show q ^ 18 = (q ^ 6) ^ 3 by ring, ramanujanF_comm ((q ^ 6) ^ 3) (q ^ 6), ← psiC_def,
    ramanujanF_pow_one 24 hq1, show q ^ 20 = (q ^ 4) ^ 5 by ring,
    ramanujanF_comm ((q ^ 4) ^ 5) (q ^ 4), ← thetaYC_def, ← phiC_def,
    show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 16 = (q ^ 8) ^ 2 by ring, ← thetaXC_def] at hm
  have h1 : q ^ 8 * ((q ^ 6)⁻¹ * psiC (q ^ 6)) = q ^ 2 * psiC (q ^ 6) := by field_simp [hq0]
  have hX2 := ramIden_two (a := q ^ 2) (b := q ^ 4) (pow_ne_zero 2 hq0)
    (by rw [← pow_add]; exact norm_pow_lt_one_a2 (NeZero.ne 6) hq1)
  have hX2' : ramanujanF (q ^ 10) (q ^ 14) + q ^ 2 * ramanujanF (q ^ 2) (q ^ 22) =
      thetaXC (q ^ 2) := by
    rw [show (q ^ 2) ^ 3 * q ^ 4 = q ^ 10 by ring, show q ^ 2 * (q ^ 4) ^ 3 = q ^ 14 by ring,
      show q ^ 4 / q ^ 2 = q ^ 2 by field_simp [pow_ne_zero 2 hq0],
      show (q ^ 2) ^ 5 * (q ^ 4) ^ 3 = q ^ 22 by ring,
      show q ^ 4 = (q ^ 2) ^ 2 by ring, ← thetaXC_def] at hX2
    exact hX2.symm
  rw [h1, ramanujanF_comm (q ^ 14) (q ^ 10)] at hm
  linear_combination hm + phiC (q ^ 6) * psiC (q ^ 6) * hX2'

/-- **Representation Theorem**:
$pG(4, 1, 1; 2N) = rtp(3, 3, 1; N)$,
$pG(4, 1, 1; 4N + 1) = 2\,rtp(3, 3, 2; N) + 4\,Tg(3, 6, 1; N - 1)$, and
$pG(4, 1, 1; 4N + 3) = 0$. -/
theorem athm9 (N : ℕ) :
    pG 4 1 1 (2 * N) = rtp 3 3 1 N ∧
      pG 4 1 1 (4 * N + 1) = 2 * rtp 3 3 2 N + 4 * Tg 3 6 1 ((N : ℤ) - 1) ∧
      pG 4 1 1 (4 * N + 3) = 0 := by
  have hps := lift_two_four
    (.mul (.mul (.x 4) (.y 1)) (.y 1))
    (.mul (.mul (.phi 3) (.psi 3)) (.x 1))
    (.add (.cmul 2 (.mul (.mul (.phi 3) (.psi 3)) (.x 2)))
      (.cmul 4 (.xmul (.mul (.mul (.psi 3) (.psi 6)) (.y 1)))))
    .zero
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm9_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h2N, h4N1, h4N3⟩ := coeff_dissect_two_four hps N
  rw [coeff_pG _ _ _ (2 * N), coeff_rtp _ _ _ N] at h2N
  rw [coeff_pG _ _ _ (4 * N + 1), map_add, coeff_C_mul, coeff_rtp _ _ _ N, coeff_C_mul,
    coeff_X_mul_sub (fun _ hk ↦ by rw [Tg_def]; exact repCount_neg _ _ _ _ _ _ hk)
      (fun n ↦ coeff_Tg _ _ _ n) N] at h4N1
  rw [coeff_pG _ _ _ (4 * N + 3), map_zero] at h4N3
  push_cast at h2N h4N1 h4N3
  exact ⟨Int.natCast_inj.mp h2N, Int.natCast_inj.mp h4N1, Int.natCast_inj.mp h4N3⟩

/-- **Non-representability Corollary**: no integer of the form $4k + 3$
($k \in \mathbb{N}_0$) can be represented as $4p_l + g_m + g_n$ with $l, m, n \in \mathbb{Z}$. -/
theorem athm9_cor (k : ℕ) :
    pG 4 1 1 (4 * k + 3) = 0 ∧
      ¬ ∃ l m n : ℤ, 4 * pentVal l + octVal m + octVal n = 4 * k + 3 := by
  have hz : pG 4 1 1 (4 * k + 3) = 0 := (athm9 k).2.2
  refine ⟨hz, fun ⟨l, m, n, h⟩ ↦ ?_⟩
  have hpos : 0 < pG 4 1 1 (4 * k + 3) := by
    have h' := (pG_pos_iff (by decide : 0 < 4) one_pos one_pos (4 * k + 3)).mpr
      ⟨l, m, n, by simpa only [one_mul] using h⟩
    push_cast at h'
    exact h'
  omega

/-! ### Theorem `athm8` and Corollary -/

private lemma athm8_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    psiC (q ^ 12) * thetaYC q ^ 2 =
      phiC (q ^ 6) * psiC (q ^ 12) * thetaYC (q ^ 2) +
        2 * q * psiC (q ^ 12) * thetaXC (q ^ 8) * thetaYC (q ^ 4) := by
  have hm := mainThm3_k2_octSq (i := 12) (j := 0) rfl hq0 hq1
  norm_num at hm
  rw [ramanujanF_pow_one 12 hq1,
    ramanujanF_neg_right (r := 10) (s := 34) (t := 14) (by decide) rfl hq0 hq1,
    ramanujanF_neg_left (r := 2) (s := 26) (t := 22) (by decide) rfl hq0 hq1,
    ramanujanF_neg_right (r := 4) (s := 28) (t := 20) (by decide) rfl hq0 hq1,
    show q ^ 20 = (q ^ 4) ^ 5 by ring, ramanujanF_comm ((q ^ 4) ^ 5) (q ^ 4), ← thetaYC_def,
    show q ^ 16 = (q ^ 8) ^ 2 by ring, ramanujanF_comm ((q ^ 8) ^ 2) (q ^ 8),
    ← thetaXC_def] at hm
  have h1 : q ^ 12 * ((q ^ 10)⁻¹ * ramanujanF (q ^ 14) (q ^ 10)) *
      ((q ^ 2)⁻¹ * ramanujanF (q ^ 22) (q ^ 2)) =
      ramanujanF (q ^ 14) (q ^ 10) * ramanujanF (q ^ 22) (q ^ 2) := by field_simp [hq0]
  have h2 : q ^ 5 * ((q ^ 4)⁻¹ * thetaYC (q ^ 4)) = q * thetaYC (q ^ 4) := by field_simp [hq0]
  have he := entry30_i (a := q ^ 2) (b := q ^ 10)
    (by rw [← pow_add]; exact norm_pow_lt_one_a2 (NeZero.ne 12) hq1)
  have he' : ramanujanF (q ^ 22) (q ^ 2) * ramanujanF (q ^ 10) (q ^ 14) =
      thetaYC (q ^ 2) * psiC (q ^ 12) := by
    rw [show q ^ 2 * (q ^ 10) ^ 2 = q ^ 22 by ring,
      show (q ^ 2) ^ 2 * q ^ 10 = q ^ 14 by ring, show q ^ 2 * q ^ 10 = q ^ 12 by ring,
      ramanujanF_comm (q ^ 2) (q ^ 22)] at he
    nth_rw 2 [show q ^ 10 = (q ^ 2) ^ 5 by ring] at he
    rw [← thetaYC_def] at he
    exact he
  rw [h1, h2, ramanujanF_comm (q ^ 14) (q ^ 10),
    mul_comm (ramanujanF (q ^ 10) (q ^ 14)) (ramanujanF (q ^ 22) (q ^ 2)), he'] at hm
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  linear_combination hm

/-- **Representation Theorem**:
$tG(12, 1, 1; 2N) = rtg(3, 6, 1; N)$,
$tG(12, 1, 1; 4N + 1) = 2\,tpg(3, 2, 1; N)$, and
$tG(12, 1, 1; 4N + 3) = 0$. -/
theorem athm8 (N : ℕ) :
    tG 12 1 1 (2 * N) = rtg 3 6 1 N ∧
      tG 12 1 1 (4 * N + 1) = 2 * tpg 3 2 1 N ∧
      tG 12 1 1 (4 * N + 3) = 0 := by
  have hps := lift_two_four
    (.mul (.mul (.psi 12) (.y 1)) (.y 1))
    (.mul (.mul (.phi 3) (.psi 6)) (.y 1))
    (.cmul 2 (.mul (.mul (.psi 3) (.x 2)) (.y 1)))
    .zero
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm8_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h2N, h4N1, h4N3⟩ := coeff_dissect_two_four hps N
  rw [coeff_tG _ _ _ (2 * N), coeff_rtg _ _ _ N] at h2N
  rw [coeff_tG _ _ _ (4 * N + 1), coeff_C_mul, coeff_tpg _ _ _ N] at h4N1
  rw [coeff_tG _ _ _ (4 * N + 3), map_zero] at h4N3
  push_cast at h2N h4N1 h4N3
  exact ⟨Int.natCast_inj.mp h2N, Int.natCast_inj.mp h4N1, Int.natCast_inj.mp h4N3⟩

/-- **Non-representability Corollary**: no integer of the form $4k + 3$
($k \in \mathbb{N}_0$) can be represented as $12 t_l + g_m + g_n$ with $l \in \mathbb{N}_0$
(or $l \in \mathbb{Z}$) and $m, n \in \mathbb{Z}$. -/
theorem athm8_cor (k : ℕ) :
    tG 12 1 1 (4 * k + 3) = 0 ∧
      (¬ ∃ (l : ℕ) (m n : ℤ), 12 * triVal l + octVal m + octVal n = 4 * k + 3) ∧
      (¬ ∃ l m n : ℤ, 12 * (l * (l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
        4 * (k : ℤ) + 3) := by
  have hz : tG 12 1 1 (4 * k + 3) = 0 := (athm8 k).2.2
  have hnat : ¬ ∃ (l : ℕ) (m n : ℤ), 12 * triVal l + octVal m + octVal n = 4 * k + 3 := by
    rintro ⟨l, m, n, h⟩
    have hpos : 0 < tG 12 1 1 (4 * k + 3) := by
      have h' := (tG_pos_iff (by decide : 0 < 12) one_pos one_pos (4 * k + 3)).mpr
        ⟨l, m, n, by simpa only [one_mul] using h⟩
      push_cast at h'
      exact h'
    omega
  refine ⟨hz, hnat, ?_⟩
  rintro ⟨l, m, n, h⟩
  obtain ⟨l', hl'⟩ := triVal_int l
  apply hnat ⟨l', m, n, ?_⟩
  refine Int.natCast_inj.mp ?_
  push_cast
  rw [hl', octVal_eq m, octVal_eq n]
  exact h

/-! ### Theorem `athm10` -/

private lemma athm10_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (q ^ 3) ^ 2 * thetaYC (q ^ 2) =
      phiC (q ^ 6) * thetaXC (q ^ 8) ^ 2 + q ^ 2 * phiC (q ^ 6) * thetaYC (q ^ 4) ^ 2 +
        4 * q ^ 3 * psiC (q ^ 12) ^ 2 * thetaYC (q ^ 2) := by
  have h1 := phiC_sq_eq (pow_ne_zero 3 hq0) (norm_pow_lt_one_a2 (NeZero.ne 3) hq1)
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h1
  have h2 := thm2_k2 (s := 3) (t := 3) (i := 5) (j := 1) (by decide) (by decide) rfl
    (pow_ne_zero 2 hq0) (norm_pow_lt_one_a2 (NeZero.ne 2) hq1)
  norm_num at h2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, ← phiC_def,
    ramanujanF_comm ((q ^ 2) ^ 5) (q ^ 2), ← thetaYC_def,
    show (q ^ 2) ^ 8 = q ^ 16 by ring, show (q ^ 2) ^ 4 = q ^ 8 by ring,
    ramanujanF_comm (q ^ 16) (q ^ 8), show q ^ 16 = (q ^ 8) ^ 2 by ring, ← thetaXC_def, ← sq,
    ramanujanF_neg_right (r := 2) (s := 14) (t := 10) (by decide) rfl
      (pow_ne_zero 2 hq0) (norm_pow_lt_one_a2 (NeZero.ne 2) hq1),
    ramanujanF_neg_left (r := 2) (s := 14) (t := 10) (by decide) rfl
      (pow_ne_zero 2 hq0) (norm_pow_lt_one_a2 (NeZero.ne 2) hq1),
    show (q ^ 2) ^ 10 = (q ^ 4) ^ 5 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    ramanujanF_comm ((q ^ 4) ^ 5) (q ^ 4), ← thetaYC_def,
    show (q ^ 2) ^ 5 = q ^ 10 by ring] at h2
  have h2' : q ^ 10 * ((q ^ 4)⁻¹ * thetaYC (q ^ 4)) * ((q ^ 4)⁻¹ * thetaYC (q ^ 4)) =
      q ^ 2 * thetaYC (q ^ 4) ^ 2 := by field_simp [hq0]
  rw [h2'] at h2
  linear_combination thetaYC (q ^ 2) * h1 + phiC (q ^ 6) * h2

/-- **Representation Theorem**:
$Rg(3, 3, 2; 2N) = rP(3, 4, 4; N) + rG(3, 2, 2; N - 1)$ and
$Rg(3, 3, 2; 2N + 1) = 4\,Tg(6, 6, 1; N - 1)$. -/
theorem athm10 (N : ℕ) :
    Rg 3 3 2 (2 * N) = rP 3 4 4 N + rG 3 2 2 ((N : ℤ) - 1) ∧
      Rg 3 3 2 (2 * N + 1) = 4 * Tg 6 6 1 ((N : ℤ) - 1) := by
  have hps := lift_two
    (.mul (.mul (.phi 3) (.phi 3)) (.y 2))
    (.add (.mul (.mul (.phi 3) (.x 4)) (.x 4))
      (.xmul (.mul (.mul (.phi 3) (.y 2)) (.y 2))))
    (.cmul 4 (.xmul (.mul (.mul (.psi 6) (.psi 6)) (.y 1))))
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm10_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h0, h1⟩ := coeff_dissect_two hps N
  rw [coeff_Rg _ _ _ (2 * N), map_add, coeff_rP _ _ _ N,
    coeff_X_mul_sub (fun _ hk ↦ by rw [rG_def]; exact repCount_neg _ _ _ _ _ _ hk)
      (fun n ↦ coeff_rG _ _ _ n) N] at h0
  rw [coeff_Rg _ _ _ (2 * N + 1), coeff_C_mul,
    coeff_X_mul_sub (fun _ hk ↦ by rw [Tg_def]; exact repCount_neg _ _ _ _ _ _ hk)
      (fun n ↦ coeff_Tg _ _ _ n) N] at h1
  push_cast at h0 h1
  exact ⟨Int.natCast_inj.mp h0, Int.natCast_inj.mp h1⟩

/-! ### Theorem `athm11` and Corollary (`\label{Athm11}`, Erratum Repaired) -/

private lemma athm11_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    phiC (q ^ 3) ^ 2 * thetaXC (q ^ 4) =
      phiC (q ^ 6) * thetaXC (q ^ 2) ^ 2 -
        2 * q ^ 2 * phiC (q ^ 6) * psiC (q ^ 12) * thetaYC (q ^ 2) +
        4 * q ^ 3 * psiC (q ^ 12) * thetaXC (q ^ 8) * thetaYC (q ^ 4) := by
  have h1 := phiC_sq_eq (pow_ne_zero 3 hq0) (norm_pow_lt_one_a2 (NeZero.ne 3) hq1)
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h1
  have h2 := thm2_k2 (s := 2) (t := 1) (i := 2) (j := 1) (by decide) (by decide) rfl
    (pow_ne_zero 2 hq0) (norm_pow_lt_one_a2 (NeZero.ne 2) hq1)
  norm_num at h2
  rw [ramanujanF_comm ((q ^ 2) ^ 2) (q ^ 2), ← thetaXC_def, ← sq,
    show (q ^ 2) ^ 3 = q ^ 6 by ring, ← phiC_def,
    show (q ^ 2) ^ 4 = (q ^ 4) ^ 2 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    ramanujanF_comm ((q ^ 4) ^ 2) (q ^ 4), ← thetaXC_def,
    show (q ^ 2) ^ 7 = q ^ 14 by ring,
    ramanujanF_neg_right (r := 2) (s := 14) (t := 10) (by decide) rfl hq0 hq1,
    show q ^ 10 = (q ^ 2) ^ 5 by ring, ramanujanF_comm ((q ^ 2) ^ 5) (q ^ 2), ← thetaYC_def,
    show (q ^ 2) ^ 6 = q ^ 12 by ring, ramanujanF_one_pow 12 hq1] at h2
  have h2' : q ^ 4 * ((q ^ 2)⁻¹ * thetaYC (q ^ 2)) * (2 * psiC (q ^ 12)) =
      2 * q ^ 2 * psiC (q ^ 12) * thetaYC (q ^ 2) := by field_simp [hq0]
  rw [h2'] at h2
  have he := entry30_i (a := q ^ 4) (b := q ^ 8)
    (by rw [← pow_add]; exact norm_pow_lt_one_a2 (NeZero.ne 12) hq1)
  rw [show q ^ 4 * (q ^ 8) ^ 2 = q ^ 20 by ring, show (q ^ 4) ^ 2 * q ^ 8 = q ^ 16 by ring,
    show q ^ 4 * q ^ 8 = q ^ 12 by ring, show q ^ 20 = (q ^ 4) ^ 5 by ring,
    show q ^ 16 = (q ^ 8) ^ 2 by ring, ← thetaYC_def, ← thetaXC_def,
    show q ^ 8 = (q ^ 4) ^ 2 by ring, ← thetaXC_def] at he
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at he
  linear_combination thetaXC (q ^ 4) * h1 - phiC (q ^ 6) * h2 - 4 * q ^ 3 * psiC (q ^ 12) * he

/-- **Representation Theorem**:
$(Rp(3, 3, 4; 2N) : \mathbb{Z}) = (rP(3, 1, 1; N) : \mathbb{Z}) -
2\,(rtg(3, 6, 1; N - 1) : \mathbb{Z})$,
$Rp(3, 3, 4; 4N + 3) = 4\,tpg(3, 2, 1; N)$, and
$Rp(3, 3, 4; 4N + 1) = 0$.
(Here parts 2 and 3 correct the source's $Rp(3, 3, 2; \cdot)$ to $Rp(3, 3, 4; \cdot)$.) -/
theorem athm11 (N : ℕ) :
    (Rp 3 3 4 (2 * N) : ℤ) =
        (rP 3 1 1 N : ℤ) - 2 * (rtg 3 6 1 ((N : ℤ) - 1) : ℤ) ∧
      Rp 3 3 4 (4 * N + 3) = 4 * tpg 3 2 1 N ∧
      Rp 3 3 4 (4 * N + 1) = 0 := by
  have hps := lift_two_four
    (.mul (.mul (.phi 3) (.phi 3)) (.x 4))
    (.sub (.mul (.mul (.phi 3) (.x 1)) (.x 1))
      (.cmul 2 (.xmul (.mul (.mul (.phi 3) (.psi 6)) (.y 1)))))
    .zero
    (.cmul 4 (.mul (.mul (.psi 3) (.x 2)) (.y 1)))
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm11_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h2N, h4N1, h4N3⟩ := coeff_dissect_two_four hps N
  rw [coeff_Rp _ _ _ (2 * N), map_sub, coeff_rP _ _ _ N, coeff_C_mul,
    coeff_X_mul_sub (fun _ hk ↦ by rw [rtg_def]; exact repCount_neg _ _ _ _ _ _ hk)
      (fun n ↦ coeff_rtg _ _ _ n) N] at h2N
  rw [coeff_Rp _ _ _ (4 * N + 1), map_zero] at h4N1
  rw [coeff_Rp _ _ _ (4 * N + 3), coeff_C_mul, coeff_tpg _ _ _ N] at h4N3
  push_cast at h2N h4N1 h4N3
  exact ⟨h2N, Int.natCast_inj.mp h4N3, Int.natCast_inj.mp h4N1⟩

/-- Natural-number form of the first identity of `athm11`:
$Rp(3, 3, 4; 2N) = rP(3, 1, 1; N) - 2\,rtg(3, 6, 1; N - 1)$. -/
theorem athm11_part1_nat (N : ℕ) :
    Rp 3 3 4 (2 * N) = rP 3 1 1 N - 2 * rtg 3 6 1 ((N : ℤ) - 1) := by
  have h := (athm11 N).1
  omega

/-- **Non-representability Corollary**: no integer of the form $4k + 1$
($k \in \mathbb{N}_0$) can be represented as $3 l^2 + 3 m^2 + 4 p_n$ with
$l, m, n \in \mathbb{Z}$. -/
theorem athm11_cor (k : ℕ) :
    Rp 3 3 4 (4 * k + 1) = 0 ∧
      ¬ ∃ l m n : ℤ, 3 * sqVal l + 3 * sqVal m + 4 * pentVal n = 4 * k + 1 := by
  have hz : Rp 3 3 4 (4 * k + 1) = 0 := (athm11 k).2.2
  refine ⟨hz, fun ⟨l, m, n, h⟩ ↦ ?_⟩
  have hpos : 0 < Rp 3 3 4 (4 * k + 1) := by
    have h' := (Rp_pos_iff (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 4)
      (4 * k + 1)).mpr ⟨l, m, n, h⟩
    push_cast at h'
    exact h'
  omega

/-! ### Theorem `athm12` -/

private lemma athm12_theta {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    thetaXC (q ^ 2) * thetaYC q ^ 2 =
      phiC (q ^ 6) * thetaXC (q ^ 6) * thetaXC (q ^ 12) +
        2 * q * phiC (q ^ 18) * psiC (q ^ 12) * thetaXC (q ^ 6) +
        2 * q ^ 2 * phiC (q ^ 6) * psiC (q ^ 18) * thetaXC (q ^ 12) +
        2 * q ^ 3 * psiC (q ^ 12) * thetaXC (q ^ 6) * thetaYC (q ^ 6) +
        2 * q ^ 4 * phiC (q ^ 6) * psiC (q ^ 36) * thetaXC (q ^ 6) +
        4 * q ^ 5 * psiC (q ^ 12) * psiC (q ^ 18) * thetaYC (q ^ 6) := by
  have hm := mainThm3 (k := 3) (r := 2) (by decide) (by decide) (by decide)
    (g := 5) (h := 1) (u := 5) (v := 1) (i := 4) (j := 2) (by decide) (by decide) (by decide)
    rfl rfl (ε₁ := 1) (ε₂ := 1) (ε₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hq0 hq1
  dsimp only at hm
  have hδ : (1 - (1 : ℤ)) / 2 = 0 := by norm_num
  simp only [Nat.cast_ofNat, Int.cast_one, one_mul, hδ, mul_zero, zero_mul, add_zero, zpow_zero,
    ramanujanFδ_zero] at hm
  have hlhs : ramanujanF (q ^ (5 : ℤ)) (q ^ (1 : ℤ)) * ramanujanF (q ^ (5 : ℤ)) (q ^ (1 : ℤ)) *
      ramanujanF (q ^ (4 : ℤ)) (q ^ (2 : ℤ)) = thetaXC (q ^ 2) * thetaYC q ^ 2 := by
    rw [ramanujanF_comm (q ^ (5 : ℤ)), zpow_one, zpow_ofNat, ← thetaYC_def, zpow_ofNat,
      zpow_ofNat, ramanujanF_comm (q ^ 4) (q ^ 2), show q ^ 4 = (q ^ 2) ^ 2 by ring,
      ← thetaXC_def]
    ring
  have hs1 : Finset.Icc ((2 - (3 : ℤ)) / 2) ((3 : ℤ) / 2) = {-1, 0, 1} := by decide
  have hs2 : Finset.Icc (1 : ℤ) (((3 : ℤ) + 1) / 2) = {1, 2} := by decide
  have hs3 : Finset.Icc (1 : ℤ) ((3 : ℤ) / 2) = {1} := by decide
  rw [hlhs, hs1, hs2, hs3, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton] at hm
  norm_num at hm
  rw [ramanujanF_pow_one 12 hq1, ramanujanF_pow_one 18 hq1, ramanujanF_pow_one 36 hq1,
    ramanujanF_neg_right (r := 6) (s := 42) (t := 30) (by decide) rfl hq0 hq1,
    show q ^ 30 = (q ^ 6) ^ 5 by ring, ramanujanF_comm ((q ^ 6) ^ 5) (q ^ 6), ← thetaYC_def,
    show q ^ 24 = (q ^ 12) ^ 2 by ring, ramanujanF_comm ((q ^ 12) ^ 2) (q ^ 12), ← thetaXC_def,
    show q ^ 12 = (q ^ 6) ^ 2 by ring, ramanujanF_comm ((q ^ 6) ^ 2) (q ^ 6), ← thetaXC_def,
    ← phiC_def, ← phiC_def, show (q ^ 6) ^ 2 = q ^ 12 by ring] at hm
  have h3 : q ^ 9 * ((q ^ 6)⁻¹ * thetaYC (q ^ 6)) = q ^ 3 * thetaYC (q ^ 6) := by
    field_simp [hq0]
  rw [h3] at hm
  rw [hm]
  ring

/-- **Representation Theorem**:
$pG(2, 1, 1; 6N) = rP(1, 1, 2; N)$,
$pG(2, 1, 1; 6N + 1) = 2\,rtp(3, 2, 1; N)$,
$pG(2, 1, 1; 6N + 2) = 2\,rtp(1, 3, 2; N)$,
$pG(2, 1, 1; 6N + 3) = 2\,tpg(2, 1, 1; N)$,
$pG(2, 1, 1; 6N + 4) = 2\,rtp(1, 6, 1; N)$, and
$pG(2, 1, 1; 6N + 5) = 4\,Tg(2, 3, 1; N)$. -/
theorem athm12 (N : ℕ) :
    pG 2 1 1 (6 * N) = rP 1 1 2 N ∧
      pG 2 1 1 (6 * N + 1) = 2 * rtp 3 2 1 N ∧
      pG 2 1 1 (6 * N + 2) = 2 * rtp 1 3 2 N ∧
      pG 2 1 1 (6 * N + 3) = 2 * tpg 2 1 1 N ∧
      pG 2 1 1 (6 * N + 4) = 2 * rtp 1 6 1 N ∧
      pG 2 1 1 (6 * N + 5) = 4 * Tg 2 3 1 N := by
  have hps := lift_six
    (.mul (.mul (.x 2) (.y 1)) (.y 1))
    (.mul (.mul (.phi 1) (.x 1)) (.x 2))
    (.cmul 2 (.mul (.mul (.phi 3) (.psi 2)) (.x 1)))
    (.cmul 2 (.mul (.mul (.phi 1) (.psi 3)) (.x 2)))
    (.cmul 2 (.mul (.mul (.psi 2) (.x 1)) (.y 1)))
    (.cmul 2 (.mul (.mul (.phi 1) (.psi 6)) (.x 1)))
    (.cmul 4 (.mul (.mul (.psi 2) (.psi 3)) (.y 1)))
    fun q hq0 hq1 ↦ by
      simp only [PSExpr.ev]
      norm_num only [pow_one, ← pow_mul, Int.cast_ofNat]
      linear_combination athm12_theta hq0 hq1
  dsimp only [PSExpr.ps] at hps
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := coeff_dissect_six hps N
  rw [coeff_pG _ _ _ (6 * N), coeff_rP _ _ _ N] at h0
  rw [coeff_pG _ _ _ (6 * N + 1), coeff_C_mul, coeff_rtp _ _ _ N] at h1
  rw [coeff_pG _ _ _ (6 * N + 2), coeff_C_mul, coeff_rtp _ _ _ N] at h2
  rw [coeff_pG _ _ _ (6 * N + 3), coeff_C_mul, coeff_tpg _ _ _ N] at h3
  rw [coeff_pG _ _ _ (6 * N + 4), coeff_C_mul, coeff_rtp _ _ _ N] at h4
  rw [coeff_pG _ _ _ (6 * N + 5), coeff_C_mul, coeff_Tg _ _ _ N] at h5
  push_cast at h0 h1 h2 h3 h4 h5
  exact ⟨Int.natCast_inj.mp h0, Int.natCast_inj.mp h1, Int.natCast_inj.mp h2,
    Int.natCast_inj.mp h3, Int.natCast_inj.mp h4, Int.natCast_inj.mp h5⟩

end Papers.arxiv_2410_13555
