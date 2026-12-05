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

public import Papers.arxiv_2410_13555.PartBTheta
public import Papers.arxiv_2410_13555.ApplicationsA1
public import Papers.arxiv_2410_13555.ApplicationsA2

/-!
# Final Section 5 Representation Identities, Non-Representability Corollary, and Summary

Formalization of the final 13-part ternary representation theorem (`\label{AAthm18}`, with three
statement discrepancies repaired), the preceding 6-part non-representability corollary, and the
Section 1 ten-form non-representability summary of `arXiv:2410.13555v1`, proved algebraically in
`ℤ⟦X⟧` from the formal power-series identities in `PartBTheta` together with the non-existence
corollaries from `ApplicationsA1` and `ApplicationsA2`.

## Main declarations

* `Papers.arxiv_2410_13555.aathm18_eq1`–`Papers.arxiv_2410_13555.aathm18_eq13`,
  `Papers.arxiv_2410_13555.aathm18`: all 13 representation identities of `\label{AAthm18}`.
* `Papers.arxiv_2410_13555.cor_1242`: 6-part non-representability corollary for $4k+2$, $4k+3$,
  and $4k+1$ across mixed ternary polygonal forms.
* `Papers.arxiv_2410_13555.intro_nonrep`: 10-form non-representability summary from Section 1.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 1
  (lines 229–236) and Section 5 (`\label{Applications}`, Corollary lines 1242–1257 and
  `\label{AAthm18}` lines 1264–1281).

## Formalization Notes

* In `\label{AAthm18}` (`pro-3theta-repers.tex`, lines 1270, 1273,
  and 1279) of `arXiv:2410.13555v1`:
  1. Line 1270 prints $2\,rT(2,3,6; N-1)$ on the right-hand side of $Rt(3,3,4; 4N+3)$, which
     fails at $N = 7$ ($4 \ne 6$); the coefficient of $\varphi(q^2)\psi(q^3)\psi(q^{12})$ yields
     $2\,rT(2,3,12; N-1)$ (`aathm18_eq4`).
  2. Line 1273 prints $2\,rG(12,1,2; N-2)$ on the right-hand side of $tP(3,1,2; N)$, which fails
     at $N = 14$ ($6 \ne 8$); expanding $Y(q) X^2(q^2)$ yields $2\,tG(12,1,2; N-2)$
     (`aathm18_eq7`).
  3. Line 1279 prints $tpg(2,2,1; N-1) + 2\,tpg(8,8,1; N-2)$ on the right-hand side of
     $Rg(2,3,1; 2N+1)$, which fails at $N = 0$ ($1 \ne 0$); the odd part of
     $\varphi(q^2)\varphi(q^3)Y(q)$ yields $tpg(2,2,1; N) + 2\,tpg(8,8,1; N-1)$ (`aathm18_eq13`).
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries

/-! ### Private `ℤ⟦X⟧` Scaling, Dissection, and Shifted-Coefficient Helpers -/

private noncomputable abbrev PhiPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPhi ℤ)

private noncomputable abbrev PsiPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (ramanujanPsi ℤ)

private noncomputable abbrev XPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (thetaXPS ℤ)

private noncomputable abbrev YPS (m : ℕ) [NeZero m] : ℤ⟦X⟧ :=
  expand m (NeZero.ne m) (thetaYPS ℤ)

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma PhiPS_one : ramanujanPhi ℤ = PhiPS 1 :=
  (DFunLike.congr_fun expand_one (ramanujanPhi ℤ)).symm
private lemma PsiPS_one : ramanujanPsi ℤ = PsiPS 1 :=
  (DFunLike.congr_fun expand_one (ramanujanPsi ℤ)).symm
private lemma XPS_one : thetaXPS ℤ = XPS 1 :=
  (DFunLike.congr_fun expand_one (thetaXPS ℤ)).symm
private lemma YPS_one : thetaYPS ℤ = YPS 1 :=
  (DFunLike.congr_fun expand_one (thetaYPS ℤ)).symm

private lemma PhiPS_mul (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (PhiPS n) = PhiPS p := by subst h; exact expand_expand_eq _ _ _

private lemma PsiPS_mul (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (PsiPS n) = PsiPS p := by subst h; exact expand_expand_eq _ _ _

private lemma XPS_mul (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (XPS n) = XPS p := by subst h; exact expand_expand_eq _ _ _

private lemma YPS_mul (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (h : m * n = p) :
    expand m (NeZero.ne m) (YPS n) = YPS p := by subst h; exact expand_expand_eq _ _ _

private lemma coeff_two_mul (f : ℤ⟦X⟧) (N : ℕ) : coeff N (2 * f) = 2 * coeff N f := by simp

private lemma coeff_four_mul (f : ℤ⟦X⟧) (N : ℕ) : coeff N (4 * f) = 4 * coeff N f := by simp

private lemma coeff_shift_T {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * PsiPS a₂ * PsiPS a₃)) = (T a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [T_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_T (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_rT {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PhiPS a₁ * PsiPS a₂ * PsiPS a₃)) = (rT a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rT_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_rT (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_Tp {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * PsiPS a₂ * XPS a₃)) = (Tp a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [Tp_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_Tp (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_Rg {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PhiPS a₁ * PhiPS a₂ * YPS a₃)) = (Rg a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [Rg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_Rg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_rG {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PhiPS a₁ * YPS a₂ * YPS a₃)) = (rG a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rG_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_rG (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_tP {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * XPS a₂ * XPS a₃)) = (tP a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [tP_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_tP (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_tG {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * YPS a₂ * YPS a₃)) = (tG a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [tG_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_tG (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_rtp {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PhiPS a₁ * PsiPS a₂ * XPS a₃)) = (rtp a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rtp_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_rtp (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_rtg {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PhiPS a₁ * PsiPS a₂ * YPS a₃)) = (rtg a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rtg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_rtg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma coeff_shift_tpg {a₁ a₂ a₃ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] (c N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * XPS a₂ * YPS a₃)) = (tpg a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [tpg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (coeff_tpg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃)) c N

private lemma phi3_mul_y1 : PhiPS 3 * YPS 1 = XPS 4 ^ 2 + X * YPS 2 ^ 2 := by
  simpa only [← YPS_one] using expand_three_ramanujanPhi_mul_thetaYPS

private lemma y_two_dissect (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q]
    (hp : m * 8 = p) (hq : m * 4 = q) : YPS m = XPS p + X ^ m * YPS q := by
  have h := congrArg (expand m (NeZero.ne m)) thetaYPS_two_dissect
  simp only [map_add, map_mul, expand_X] at h
  rw [show expand m (NeZero.ne m) (thetaYPS ℤ) = YPS m from rfl,
    XPS_mul m 8 p hp, YPS_mul m 4 q hq] at h
  exact h

private lemma phi3_y1_dissect_four :
    PhiPS 3 * YPS 1 =
      expand 4 (NeZero.ne 4) (XPS 1 ^ 2) +
        X * expand 4 (NeZero.ne 4) (XPS 4 ^ 2 + X * YPS 2 ^ 2) +
        X ^ 2 * expand 4 (NeZero.ne 4) 0 +
        X ^ 3 * expand 4 (NeZero.ne 4) (2 * XPS 4 * YPS 2) := by
  conv_lhs => rw [phi3_mul_y1, y_two_dissect 2 16 8 rfl rfl]
  conv_rhs =>
    simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, expand_X,
      XPS_mul 4 1 4 rfl, XPS_mul 4 4 16 rfl, YPS_mul 4 2 8 rfl]
  ring

private lemma coeff_four_mul_add_two_of_phi3_y1 {G : ℤ⟦X⟧} (N : ℕ) :
    coeff (4 * N + 2) (PhiPS 3 * expand 4 (NeZero.ne 4) G * YPS 1) = 0 := by
  have hd : PhiPS 3 * expand 4 (NeZero.ne 4) G * YPS 1 =
      expand 4 (NeZero.ne 4) (XPS 1 ^ 2 * G) +
        X * expand 4 (NeZero.ne 4) ((XPS 4 ^ 2 + X * YPS 2 ^ 2) * G) +
        X ^ 2 * expand 4 (NeZero.ne 4) 0 +
        X ^ 3 * expand 4 (NeZero.ne 4) (2 * XPS 4 * YPS 2 * G) := by
    calc PhiPS 3 * expand 4 (NeZero.ne 4) G * YPS 1
        = (PhiPS 3 * YPS 1) * expand 4 (NeZero.ne 4) G := by ring
      _ = _ := by
        rw [phi3_y1_dissect_four]
        simp only [map_mul, map_zero, map_ofNat]
        ring
  simpa only [map_zero] using (coeff_dissect_four hd N).2.2.1

/-! ### Theorem `aathm18` (`\label{AAthm18}`, Equations 1–13) -/

/-- Equation 1 of `\label{AAthm18}`: $rtg(3, 4, 1; 4N + 2) = 0$. -/
theorem aathm18_eq1 (N : ℕ) : rtg 3 4 1 (4 * N + 2) = 0 := by
  have hc := coeff_four_mul_add_two_of_phi3_y1 (G := PsiPS 1) N
  rw [PsiPS_mul 4 1 4 rfl, coeff_rtg] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma aathm18_rpg943_dissect :
    PhiPS 9 * XPS 4 * YPS 3 =
      expand 4 (NeZero.ne 4) (XPS 1 * XPS 3 ^ 2) +
        X * expand 4 (NeZero.ne 4) (2 * X ^ 2 * XPS 1 * XPS 12 * YPS 6) +
        X ^ 2 * expand 4 (NeZero.ne 4) 0 +
        X ^ 3 * expand 4 (NeZero.ne 4) (XPS 1 * (XPS 12 ^ 2 + X ^ 3 * YPS 6 ^ 2)) := by
  have h3 := congrArg (expand 3 (NeZero.ne 3)) phi3_mul_y1
  simp only [map_add, map_mul, map_pow, expand_X, PhiPS_mul 3 3 9 rfl, YPS_mul 3 1 3 rfl,
    XPS_mul 3 4 12 rfl, YPS_mul 3 2 6 rfl] at h3
  have hd : PhiPS 9 * XPS 4 * YPS 3 = (PhiPS 9 * YPS 3) * XPS 4 := by ring
  conv_lhs => rw [hd, h3, y_two_dissect 6 48 24 rfl rfl]
  conv_rhs =>
    simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, expand_X,
      XPS_mul 4 1 4 rfl, XPS_mul 4 3 12 rfl, XPS_mul 4 12 48 rfl, YPS_mul 4 6 24 rfl]
  ring

/-- Equation 2 of `\label{AAthm18}`:
$rpg(9, 4, 3; 4N) = rP(18, 3, 4; N) + tP(9, 1, 3; N - 1) + 2\,tpg(36, 3, 2; N - 5)$. -/
theorem aathm18_eq2 (N : ℕ) :
    rpg 9 4 3 (4 * N) =
      rP 18 3 4 N + tP 9 1 3 ((N : ℤ) - 1) + 2 * tpg 36 3 2 ((N : ℤ) - 5) := by
  have hc := (coeff_dissect_four aathm18_rpg943_dissect N).1
  have hprod : XPS 1 * XPS 3 ^ 2 =
      PhiPS 18 * XPS 3 * XPS 4 + X ^ 1 * (PsiPS 9 * XPS 1 * XPS 3) +
        2 * (X ^ 5 * (PsiPS 36 * XPS 3 * YPS 2)) := by
    have hx : XPS 1 * XPS 3 =
        PhiPS 18 * XPS 4 + X * PsiPS 9 * XPS 1 + 2 * X ^ 5 * PsiPS 36 * YPS 2 := by
      simpa only [← XPS_one] using thetaXPS_mul_expand_three
    calc XPS 1 * XPS 3 ^ 2 = XPS 3 * (XPS 1 * XPS 3) := by ring
      _ = _ := by rw [hx]; ring
  rw [coeff_rpg, hprod, map_add, map_add, coeff_rP, coeff_shift_tP 1 N,
    coeff_two_mul, coeff_shift_tpg 5 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 3 of `\label{AAthm18}`: $rpg(9, 4, 3; 4N + 2) = 0$. -/
theorem aathm18_eq3 (N : ℕ) : rpg 9 4 3 (4 * N + 2) = 0 := by
  have hc := (coeff_dissect_four aathm18_rpg943_dissect N).2.2.1
  rw [coeff_rpg, map_zero] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma aathm18_Rt334_dissect :
    PhiPS 3 * PhiPS 3 * PsiPS 4 =
      expand 4 (NeZero.ne 4) ((PhiPS 6 ^ 2 + 4 * X ^ 3 * PsiPS 12 ^ 2) * PsiPS 1) +
        X * expand 4 (NeZero.ne 4) 0 +
        X ^ 2 * expand 4 (NeZero.ne 4) (4 * X * PsiPS 6 ^ 2 * PsiPS 1) +
        X ^ 3 * expand 4 (NeZero.ne 4) (4 * PsiPS 1 * PsiPS 3 ^ 2) := by
  have h1 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPhi_sq
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) = PhiPS 3 from rfl,
    PhiPS_mul 3 2 6 rfl, PsiPS_mul 3 4 12 rfl] at h1
  have h2 := congrArg (expand 6 (NeZero.ne 6)) ramanujanPhi_sq
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) = PhiPS 6 from rfl,
    PhiPS_mul 6 2 12 rfl, PsiPS_mul 6 4 24 rfl] at h2
  have h3 := congrArg (expand 12 (NeZero.ne 12)) ramanujanPhi_sq
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) = PhiPS 12 from rfl,
    PhiPS_mul 12 2 24 rfl, PsiPS_mul 12 4 48 rfl] at h3
  have hd : PhiPS 3 * PhiPS 3 * PsiPS 4 = PhiPS 3 ^ 2 * PsiPS 4 := by ring
  conv_lhs => rw [hd, h1, h2, h3]
  conv_rhs =>
    simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, expand_X,
      PhiPS_mul 4 6 24 rfl, PsiPS_mul 4 12 48 rfl, PsiPS_mul 4 6 24 rfl,
      PsiPS_mul 4 1 4 rfl, PsiPS_mul 4 3 12 rfl]
  ring

/-- Equation 4 of `\label{AAthm18}` (repaired on line 1270 from $rT(2,3,6; N-1)$ to
$rT(2,3,12; N-1)$):
$Rt(3, 3, 4; 4N + 3) = 2\,T(1, 3, 3; N) + 2\,rT(6, 3, 4; N) + 2\,rT(2, 3, 12; N - 1)$. -/
theorem aathm18_eq4 (N : ℕ) :
    Rt 3 3 4 (4 * N + 3) =
      2 * T 1 3 3 N + 2 * rT 6 3 4 N + 2 * rT 2 3 12 ((N : ℤ) - 1) := by
  have hc := (coeff_dissect_four aathm18_Rt334_dissect N).2.2.2
  have hprod : 4 * PsiPS 1 * PsiPS 3 ^ 2 =
      2 * (PsiPS 1 * PsiPS 3 * PsiPS 3) + 2 * (PhiPS 6 * PsiPS 3 * PsiPS 4) +
        2 * (X ^ 1 * (PhiPS 2 * PsiPS 3 * PsiPS 12)) := by
    have hp : PsiPS 1 * PsiPS 3 = PhiPS 6 * PsiPS 4 + X * PhiPS 2 * PsiPS 12 := by
      simpa only [← PsiPS_one] using ramanujanPsi_mul_expand_three
    calc 4 * PsiPS 1 * PsiPS 3 ^ 2
        = 2 * PsiPS 1 * PsiPS 3 ^ 2 + 2 * PsiPS 3 * (PsiPS 1 * PsiPS 3) := by ring
      _ = _ := by
        conv_lhs => rw [hp]
        ring
  rw [coeff_Rt, hprod, map_add, map_add, coeff_two_mul, coeff_T, coeff_two_mul,
    coeff_rT, coeff_two_mul, coeff_shift_rT 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 5 of `\label{AAthm18}`: $Rt(3, 3, 4; 4N + 1) = 0$. -/
theorem aathm18_eq5 (N : ℕ) : Rt 3 3 4 (4 * N + 1) = 0 := by
  have hc := (coeff_dissect_four aathm18_Rt334_dissect N).2.1
  rw [coeff_Rt, map_zero] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma psi3_mul_x1 : PsiPS 3 * XPS 1 = XPS 2 * YPS 1 := by
  have h := thetaYPS_mul_expand_two_thetaXPS
  nth_rw 1 [YPS_one] at h; nth_rw 2 [XPS_one] at h
  linear_combination -h

/-- Equation 6 of `\label{AAthm18}`:
$rtp(3, 6, 1; N) = tP(3, 2, 8; N) + tpg(3, 2, 4; N - 1)$. -/
theorem aathm18_eq6 (N : ℕ) :
    rtp 3 6 1 N = tP 3 2 8 N + tpg 3 2 4 ((N : ℤ) - 1) := by
  have h1 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPsi_sq
  simp only [map_mul, show expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) = PsiPS 3 from rfl,
    show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) = PhiPS 3 from rfl, PsiPS_mul 3 2 6 rfl] at h1
  have hps : PhiPS 3 * PsiPS 6 * XPS 1 =
      PsiPS 3 * XPS 2 * XPS 8 + X ^ 1 * (PsiPS 3 * XPS 2 * YPS 4) := by
    calc PhiPS 3 * PsiPS 6 * XPS 1 = PsiPS 3 * (PsiPS 3 * XPS 1) := by rw [← h1]; ring
      _ = PsiPS 3 * XPS 2 * YPS 1 := by rw [psi3_mul_x1]; ring
      _ = _ := by rw [y_two_dissect 1 8 4 rfl rfl]; ring
  have hc := congrArg (coeff N) hps
  rw [coeff_rtp, map_add, coeff_tP, coeff_shift_tpg 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma x2_sq : XPS 2 ^ 2 = PhiPS 6 * XPS 4 + 2 * X ^ 2 * PsiPS 12 * YPS 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) thetaXPS_sq
  simpa only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 2 (NeZero.ne 2) (thetaXPS ℤ) = XPS 2 from rfl,
    PhiPS_mul 2 3 6 rfl, XPS_mul 2 2 4 rfl, PsiPS_mul 2 6 12 rfl,
    show expand 2 (NeZero.ne 2) (thetaYPS ℤ) = YPS 2 from rfl] using h

/-- Equation 7 of `\label{AAthm18}` (repaired on line 1273 from $rG(12,1,2; N-2)$ to
$tG(12,1,2; N-2)$):
$tP(3, 1, 2; N) = rpg(6, 4, 1; N) + 2\,tG(12, 1, 2; N - 2)$. -/
theorem aathm18_eq7 (N : ℕ) :
    tP 3 1 2 N = rpg 6 4 1 N + 2 * tG 12 1 2 ((N : ℤ) - 2) := by
  have hps : PsiPS 3 * XPS 1 * XPS 2 =
      PhiPS 6 * XPS 4 * YPS 1 + 2 * (X ^ 2 * (PsiPS 12 * YPS 1 * YPS 2)) := by
    calc PsiPS 3 * XPS 1 * XPS 2 = YPS 1 * XPS 2 ^ 2 := by rw [psi3_mul_x1]; ring
      _ = _ := by rw [x2_sq]; ring
  have hc := congrArg (coeff N) hps
  rw [coeff_tP, map_add, coeff_rpg, coeff_two_mul, coeff_shift_tG 2 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 8 of `\label{AAthm18}`:
$2\,Tp(3, 6, 1; N) = tpg(6, 2, 1; N) + pG(4, 1, 2; N)$. -/
theorem aathm18_eq8 (N : ℕ) :
    2 * Tp 3 6 1 N = tpg 6 2 1 N + pG 4 1 2 N := by
  have h2 := congrArg (expand 2 (NeZero.ne 2)) psi3_mul_x1
  simp only [map_mul, PsiPS_mul 2 3 6 rfl, XPS_mul 2 1 2 rfl, XPS_mul 2 2 4 rfl,
    YPS_mul 2 1 2 rfl] at h2
  have hps : 2 * (PsiPS 3 * PsiPS 6 * XPS 1) =
      PsiPS 6 * XPS 2 * YPS 1 + XPS 4 * YPS 1 * YPS 2 := by
    calc 2 * (PsiPS 3 * PsiPS 6 * XPS 1)
        = (PsiPS 3 * XPS 1) * PsiPS 6 + (PsiPS 3 * XPS 1) * PsiPS 6 := by ring
      _ = PsiPS 6 * XPS 2 * YPS 1 + YPS 1 * (PsiPS 6 * XPS 2) := by rw [psi3_mul_x1]; ring
      _ = _ := by rw [h2]; ring
  have hc := congrArg (coeff N) hps
  rw [coeff_two_mul, coeff_Tp, map_add, coeff_tpg, coeff_pG] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 9 of `\label{AAthm18}`:
$P(1, 1, 2; N) = Rp(3, 6, 4; N) + 2\,Tp(3, 6, 1; N - 1) + 2\,rtg(3, 12, 2; N - 2)$. -/
theorem aathm18_eq9 (N : ℕ) :
    P 1 1 2 N = Rp 3 6 4 N + 2 * Tp 3 6 1 ((N : ℤ) - 1) + 2 * rtg 3 12 2 ((N : ℤ) - 2) := by
  have hx1 : XPS 1 ^ 2 = PhiPS 3 * XPS 2 + 2 * X * PsiPS 6 * YPS 1 := by
    simpa only [← XPS_one, ← YPS_one] using thetaXPS_sq
  have hps : XPS 1 * XPS 1 * XPS 2 =
      PhiPS 3 * PhiPS 6 * XPS 4 + 2 * (X ^ 1 * (PsiPS 3 * PsiPS 6 * XPS 1)) +
        2 * (X ^ 2 * (PhiPS 3 * PsiPS 12 * YPS 2)) := by
    calc XPS 1 * XPS 1 * XPS 2 = XPS 1 ^ 2 * XPS 2 := by ring
      _ = PhiPS 3 * XPS 2 ^ 2 + 2 * X * PsiPS 6 * (XPS 2 * YPS 1) := by rw [hx1]; ring
      _ = _ := by rw [x2_sq, ← psi3_mul_x1]; ring
  have hc := congrArg (coeff N) hps
  rw [coeff_P, map_add, map_add, coeff_Rp, coeff_two_mul, coeff_shift_Tp 1 N,
    coeff_two_mul, coeff_shift_rtg 2 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 10 of `\label{AAthm18}`:
$r(2, 3, 3; 2N) = r(3, 4, 12; N) + 2\,T(2, 3, 3; N - 1) + 4\,rT(3, 8, 24; N - 4)$. -/
theorem aathm18_eq10 (N : ℕ) :
    r 2 3 3 (2 * N) =
      r 3 4 12 N + 2 * T 2 3 3 ((N : ℤ) - 1) + 4 * rT 3 8 24 ((N : ℤ) - 4) := by
  have h1 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPhi_sq
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) = PhiPS 3 from rfl,
    PhiPS_mul 3 2 6 rfl, PsiPS_mul 3 4 12 rfl] at h1
  have h2 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPsi_sq
  simp only [map_mul, show expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) = PsiPS 3 from rfl,
    show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) = PhiPS 3 from rfl, PsiPS_mul 3 2 6 rfl] at h2
  have hd : PhiPS 2 * PhiPS 3 * PhiPS 3 =
      expand 2 (NeZero.ne 2) (PhiPS 3 * (PhiPS 1 * PhiPS 3)) +
        X * expand 2 (NeZero.ne 2) (4 * X * PhiPS 1 * PsiPS 6 ^ 2) := by
    calc PhiPS 2 * PhiPS 3 * PhiPS 3 = PhiPS 2 * PhiPS 3 ^ 2 := by ring
      _ = PhiPS 2 * (PhiPS 6 ^ 2 + 4 * X ^ 3 * PsiPS 12 ^ 2) := by rw [h1]
      _ = _ := by
        simp only [map_mul, map_pow, map_ofNat, expand_X,
          PhiPS_mul 2 1 2 rfl, PhiPS_mul 2 3 6 rfl, PsiPS_mul 2 6 12 rfl]; ring
  have hc := (coeff_dissect_two hd N).1
  have hp : PhiPS 3 * (PhiPS 1 * PhiPS 3) =
      PhiPS 3 * PhiPS 4 * PhiPS 12 + 2 * (X ^ 1 * (PsiPS 2 * PsiPS 3 * PsiPS 3)) +
        4 * (X ^ 4 * (PhiPS 3 * PsiPS 8 * PsiPS 24)) := by
    have hm := ramanujanPhi_mul_expand_three
    nth_rw 1 [PhiPS_one] at hm
    calc PhiPS 3 * (PhiPS 1 * PhiPS 3)
        = PhiPS 3 * PhiPS 4 * PhiPS 12 + 2 * X * PsiPS 2 * (PhiPS 3 * PsiPS 6) +
            4 * X ^ 4 * PhiPS 3 * PsiPS 8 * PsiPS 24 := by rw [hm]; ring
      _ = _ := by rw [← h2]; ring
  rw [coeff_r, hp, map_add, map_add, coeff_r, coeff_two_mul, coeff_shift_T 1 N,
    coeff_four_mul, coeff_shift_rT 4 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 11 of `\label{AAthm18}`:
$G(2, 3, 3; 2N) = Rg(9, 36, 4; N) + rtp(9, 18, 2; N - 1) + 2\,rtp(9, 72, 8; N - 8)$. -/
theorem aathm18_eq11 (N : ℕ) :
    G 2 3 3 (2 * N) =
      Rg 9 36 4 N + rtp 9 18 2 ((N : ℤ) - 1) + 2 * rtp 9 72 8 ((N : ℤ) - 8) := by
  have hy3 := congrArg (expand 3 (NeZero.ne 3)) thetaYPS_sq
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X,
    show expand 3 (NeZero.ne 3) (thetaYPS ℤ) = YPS 3 from rfl,
    PhiPS_mul 3 6 18 rfl, YPS_mul 3 2 6 rfl, XPS_mul 3 4 12 rfl, PsiPS_mul 3 12 36 rfl] at hy3
  have hd : YPS 2 * YPS 3 * YPS 3 =
      expand 2 (NeZero.ne 2) (PhiPS 9 * (YPS 1 * YPS 3)) +
        X * expand 2 (NeZero.ne 2) (2 * X * YPS 1 * XPS 6 * PsiPS 18) := by
    calc YPS 2 * YPS 3 * YPS 3 = YPS 2 * YPS 3 ^ 2 := by ring
      _ = YPS 2 * (PhiPS 18 * YPS 6 + 2 * X ^ 3 * XPS 12 * PsiPS 36) := by rw [hy3]
      _ = _ := by
        simp only [map_mul, map_ofNat, expand_X, PhiPS_mul 2 9 18 rfl,
          YPS_mul 2 1 2 rfl, YPS_mul 2 3 6 rfl, XPS_mul 2 6 12 rfl, PsiPS_mul 2 18 36 rfl]; ring
  have hc := (coeff_dissect_two hd N).1
  have hp : PhiPS 9 * (YPS 1 * YPS 3) =
      PhiPS 9 * PhiPS 36 * YPS 4 + X ^ 1 * (PhiPS 9 * PsiPS 18 * XPS 2) +
        2 * (X ^ 8 * (PhiPS 9 * PsiPS 72 * XPS 8)) := by
    have hm := thetaYPS_mul_expand_three
    nth_rw 1 [YPS_one] at hm; rw [hm]; ring
  rw [coeff_G, hp, map_add, map_add, coeff_Rg, coeff_shift_rtp 1 N,
    coeff_two_mul, coeff_shift_rtp 8 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma phi1_mul_y1 :
    PhiPS 1 * YPS 1 = PsiPS 2 * XPS 2 + X * PhiPS 4 * YPS 4 + 2 * X * PsiPS 8 * XPS 8 := by
  have hm := ramanujanPhi_mul_thetaYPS
  nth_rw 1 [PhiPS_one] at hm; nth_rw 1 [YPS_one] at hm; exact hm

/-- Equation 12 of `\label{AAthm18}`:
$rG(2, 1, 1; 2N) = rtp(3, 2, 2; N) + Rg(3, 4, 4; N - 1) + 2\,rtp(3, 8, 8; N - 1)$. -/
theorem aathm18_eq12 (N : ℕ) :
    rG 2 1 1 (2 * N) =
      rtp 3 2 2 N + Rg 3 4 4 ((N : ℤ) - 1) + 2 * rtp 3 8 8 ((N : ℤ) - 1) := by
  have hy1 : YPS 1 ^ 2 = PhiPS 6 * YPS 2 + 2 * X * XPS 4 * PsiPS 12 := by
    simpa only [← YPS_one] using thetaYPS_sq
  have hd : PhiPS 2 * YPS 1 * YPS 1 =
      expand 2 (NeZero.ne 2) (PhiPS 3 * (PhiPS 1 * YPS 1)) +
        X * expand 2 (NeZero.ne 2) (2 * PhiPS 1 * XPS 2 * PsiPS 6) := by
    calc PhiPS 2 * YPS 1 * YPS 1 = PhiPS 2 * YPS 1 ^ 2 := by ring
      _ = PhiPS 2 * (PhiPS 6 * YPS 2 + 2 * X * XPS 4 * PsiPS 12) := by rw [hy1]
      _ = _ := by
        simp only [map_mul, map_ofNat, PhiPS_mul 2 3 6 rfl, PhiPS_mul 2 1 2 rfl,
          YPS_mul 2 1 2 rfl, XPS_mul 2 2 4 rfl, PsiPS_mul 2 6 12 rfl]; ring
  have hc := (coeff_dissect_two hd N).1
  have hp : PhiPS 3 * (PhiPS 1 * YPS 1) =
      PhiPS 3 * PsiPS 2 * XPS 2 + X ^ 1 * (PhiPS 3 * PhiPS 4 * YPS 4) +
        2 * (X ^ 1 * (PhiPS 3 * PsiPS 8 * XPS 8)) := by
    rw [phi1_mul_y1]; ring
  rw [coeff_rG, hp, map_add, map_add, coeff_rtp, coeff_shift_Rg 1 N,
    coeff_two_mul, coeff_shift_rtp 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- Equation 13 of `\label{AAthm18}` (repaired on line 1279 from
$tpg(2,2,1; N-1) + 2\,tpg(8,8,1; N-2)$ to $tpg(2,2,1; N) + 2\,tpg(8,8,1; N-1)$):
$Rg(2, 3, 1; 2N + 1) = rG(4, 1, 4; N - 1) + tpg(2, 2, 1; N) + 2\,tpg(8, 8, 1; N - 1)$. -/
theorem aathm18_eq13 (N : ℕ) :
    Rg 2 3 1 (2 * N + 1) =
      rG 4 1 4 ((N : ℤ) - 1) + tpg 2 2 1 N + 2 * tpg 8 8 1 ((N : ℤ) - 1) := by
  have hd : PhiPS 2 * PhiPS 3 * YPS 1 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * XPS 2 ^ 2) +
        X * expand 2 (NeZero.ne 2) (YPS 1 * (PhiPS 1 * YPS 1)) := by
    calc PhiPS 2 * PhiPS 3 * YPS 1 = PhiPS 2 * (PhiPS 3 * YPS 1) := by ring
      _ = PhiPS 2 * (XPS 4 ^ 2 + X * YPS 2 ^ 2) := by rw [phi3_mul_y1]
      _ = _ := by
        simp only [map_mul, map_pow, PhiPS_mul 2 1 2 rfl, XPS_mul 2 2 4 rfl, YPS_mul 2 1 2 rfl]
        ring
  have hc := (coeff_dissect_two hd N).2
  have hp : YPS 1 * (PhiPS 1 * YPS 1) =
      X ^ 1 * (PhiPS 4 * YPS 1 * YPS 4) + PsiPS 2 * XPS 2 * YPS 1 +
        2 * (X ^ 1 * (PsiPS 8 * XPS 8 * YPS 1)) := by
    rw [phi1_mul_y1]; ring
  rw [coeff_Rg, hp, map_add, map_add, coeff_shift_rG 1 N, coeff_tpg,
    coeff_two_mul, coeff_shift_tpg 1 N] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

/-- **Final Representation Theorem**: combined 13-part statement of
`aathm18_eq1`–`aathm18_eq13` for all $N \in \mathbb{N}$ (with lines 1270, 1273, and 1279
repaired). -/
theorem aathm18 (N : ℕ) :
    rtg 3 4 1 (4 * N + 2) = 0 ∧
    rpg 9 4 3 (4 * N) =
      rP 18 3 4 N + tP 9 1 3 ((N : ℤ) - 1) + 2 * tpg 36 3 2 ((N : ℤ) - 5) ∧
    rpg 9 4 3 (4 * N + 2) = 0 ∧
    Rt 3 3 4 (4 * N + 3) =
      2 * T 1 3 3 N + 2 * rT 6 3 4 N + 2 * rT 2 3 12 ((N : ℤ) - 1) ∧
    Rt 3 3 4 (4 * N + 1) = 0 ∧
    rtp 3 6 1 N = tP 3 2 8 N + tpg 3 2 4 ((N : ℤ) - 1) ∧
    tP 3 1 2 N = rpg 6 4 1 N + 2 * tG 12 1 2 ((N : ℤ) - 2) ∧
    2 * Tp 3 6 1 N = tpg 6 2 1 N + pG 4 1 2 N ∧
    P 1 1 2 N = Rp 3 6 4 N + 2 * Tp 3 6 1 ((N : ℤ) - 1) + 2 * rtg 3 12 2 ((N : ℤ) - 2) ∧
    r 2 3 3 (2 * N) =
      r 3 4 12 N + 2 * T 2 3 3 ((N : ℤ) - 1) + 4 * rT 3 8 24 ((N : ℤ) - 4) ∧
    G 2 3 3 (2 * N) =
      Rg 9 36 4 N + rtp 9 18 2 ((N : ℤ) - 1) + 2 * rtp 9 72 8 ((N : ℤ) - 8) ∧
    rG 2 1 1 (2 * N) =
      rtp 3 2 2 N + Rg 3 4 4 ((N : ℤ) - 1) + 2 * rtp 3 8 8 ((N : ℤ) - 1) ∧
    Rg 2 3 1 (2 * N + 1) =
      rG 4 1 4 ((N : ℤ) - 1) + tpg 2 2 1 N + 2 * tpg 8 8 1 ((N : ℤ) - 1) :=
  ⟨aathm18_eq1 N, aathm18_eq2 N, aathm18_eq3 N, aathm18_eq4 N, aathm18_eq5 N,
   aathm18_eq6 N, aathm18_eq7 N, aathm18_eq8 N, aathm18_eq9 N, aathm18_eq10 N,
   aathm18_eq11 N, aathm18_eq12 N, aathm18_eq13 N⟩

/-! ### 6-Part Corollary (`cor_1242`) and Section 1 Summary (`intro_nonrep`) -/

private lemma rtg_3_12_1_four_mul_add_two (k : ℕ) : rtg 3 12 1 (4 * k + 2) = 0 := by
  have hc := coeff_four_mul_add_two_of_phi3_y1 (G := PsiPS 3) k
  rw [PsiPS_mul 4 3 12 rfl, coeff_rtg] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma rpg_3_4_1_four_mul_add_two (k : ℕ) : rpg 3 4 1 (4 * k + 2) = 0 := by
  have hc := coeff_four_mul_add_two_of_phi3_y1 (G := XPS 1) k
  rw [XPS_mul 4 1 4 rfl, coeff_rpg] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma tG_4_1_1_four_mul_add_three (k : ℕ) : tG 4 1 1 (4 * k + 3) = 0 := by
  have hd : PsiPS 4 * YPS 1 * YPS 1 =
      expand 4 (NeZero.ne 4) (PsiPS 1 * XPS 2 ^ 2) +
        X * expand 4 (NeZero.ne 4) (2 * PsiPS 1 * XPS 2 * YPS 1) +
        X ^ 2 * expand 4 (NeZero.ne 4) (PsiPS 1 * YPS 1 ^ 2) +
        X ^ 3 * expand 4 (NeZero.ne 4) 0 := by
    calc PsiPS 4 * YPS 1 * YPS 1 = PsiPS 4 * YPS 1 ^ 2 := by ring
      _ = PsiPS 4 * (XPS 8 + X ^ 1 * YPS 4) ^ 2 := by rw [y_two_dissect 1 8 4 rfl rfl]
      _ = _ := by
        simp only [map_zero, map_mul, map_pow, map_ofNat, PsiPS_mul 4 1 4 rfl,
          XPS_mul 4 2 8 rfl, YPS_mul 4 1 4 rfl]; ring
  have hc := (coeff_dissect_four hd k).2.2.2
  rw [coeff_tG, map_zero] at hc
  exact Int.natCast_inj.mp (by push_cast; exact hc)

private lemma not_exists_rtg {a₁ a₂ a₃ M : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hz : rtg a₁ a₂ a₃ M = 0) :
    (¬ ∃ (l : ℤ) (m : ℕ) (n : ℤ), a₁ * sqVal l + a₂ * triVal m + a₃ * octVal n = M) ∧
      (¬ ∃ l m n : ℤ, (a₁ : ℤ) * l ^ 2 + (a₂ : ℤ) * (m * (m + 1) / 2) +
        (a₃ : ℤ) * (n * (3 * n + 2)) = (M : ℤ)) := by
  have hnat : ¬ ∃ (l : ℤ) (m : ℕ) (n : ℤ),
      a₁ * sqVal l + a₂ * triVal m + a₃ * octVal n = M := fun h ↦ by
    have hpos := (rtg_pos_iff ha₁ ha₂ ha₃ M).mpr h; omega
  refine ⟨hnat, fun ⟨l, m, n, h⟩ ↦ ?_⟩
  obtain ⟨m', hm'⟩ := triVal_int m
  refine hnat ⟨l, m', n, Int.natCast_inj.mp ?_⟩
  push_cast; rw [coe_sqVal, hm', octVal_eq]; exact h

private lemma not_exists_rpg {a₁ a₂ a₃ M : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hz : rpg a₁ a₂ a₃ M = 0) :
    (¬ ∃ l m n : ℤ, a₁ * sqVal l + a₂ * pentVal m + a₃ * octVal n = M) ∧
      (¬ ∃ l m n : ℤ, (a₁ : ℤ) * l ^ 2 + (a₂ : ℤ) * (m * (3 * m + 1) / 2) +
        (a₃ : ℤ) * (n * (3 * n + 2)) = (M : ℤ)) := by
  have hnat : ¬ ∃ l m n : ℤ,
      a₁ * sqVal l + a₂ * pentVal m + a₃ * octVal n = M := fun h ↦ by
    have hpos := (rpg_pos_iff ha₁ ha₂ ha₃ M).mpr h; omega
  refine ⟨hnat, fun ⟨l, m, n, h⟩ ↦ hnat ⟨l, m, n, Int.natCast_inj.mp ?_⟩⟩
  push_cast; rw [coe_sqVal, pentVal_eq, octVal_eq]; exact h

private lemma not_exists_tG {a₁ a₂ a₃ M : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hz : tG a₁ a₂ a₃ M = 0) :
    (¬ ∃ (l : ℕ) (m n : ℤ), a₁ * triVal l + a₂ * octVal m + a₃ * octVal n = M) ∧
      (¬ ∃ l m n : ℤ, (a₁ : ℤ) * (l * (l + 1) / 2) + (a₂ : ℤ) * (m * (3 * m + 2)) +
        (a₃ : ℤ) * (n * (3 * n + 2)) = (M : ℤ)) := by
  have hnat : ¬ ∃ (l : ℕ) (m n : ℤ),
      a₁ * triVal l + a₂ * octVal m + a₃ * octVal n = M := fun h ↦ by
    have hpos := (tG_pos_iff ha₁ ha₂ ha₃ M).mpr h; omega
  refine ⟨hnat, fun ⟨l, m, n, h⟩ ↦ ?_⟩
  obtain ⟨l', hl'⟩ := triVal_int l
  refine hnat ⟨l', m, n, Int.natCast_inj.mp ?_⟩
  push_cast; rw [hl', octVal_eq, octVal_eq]; exact h

private lemma not_exists_Rt {a₁ a₂ a₃ M : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hz : Rt a₁ a₂ a₃ M = 0) :
    (¬ ∃ (l m : ℤ) (n : ℕ), a₁ * sqVal l + a₂ * sqVal m + a₃ * triVal n = M) ∧
      (¬ ∃ l m n : ℤ, (a₁ : ℤ) * l ^ 2 + (a₂ : ℤ) * m ^ 2 +
        (a₃ : ℤ) * (n * (n + 1) / 2) = (M : ℤ)) := by
  have hnat : ¬ ∃ (l m : ℤ) (n : ℕ),
      a₁ * sqVal l + a₂ * sqVal m + a₃ * triVal n = M := fun h ↦ by
    have hpos := (Rt_pos_iff ha₁ ha₂ ha₃ M).mpr h; omega
  refine ⟨hnat, fun ⟨l, m, n, h⟩ ↦ ?_⟩
  obtain ⟨n', hn'⟩ := triVal_int n
  refine hnat ⟨l, m, n', Int.natCast_inj.mp ?_⟩
  push_cast; rw [coe_sqVal, coe_sqVal, hn']; exact h

/-- **6-Part Non-Representability Corollary** (Section 5, lines 1242–1257): for every
$k \in \mathbb{N}$,
1. $4k + 2$ is not of the form $3l^2 + 12t_m + g_n$ ($rtg(3,12,1; 4k+2) = 0$),
2. $4k + 2$ is not of the form $3l^2 + 4p_m + g_n$ ($rpg(3,4,1; 4k+2) = 0$),
3. $4k + 3$ is not of the form $4t_l + g_m + g_n$ ($tG(4,1,1; 4k+3) = 0$),
4. $4k + 2$ is not of the form $3l^2 + 4t_m + g_n$ ($rtg(3,4,1; 4k+2) = 0$),
5. $4k + 2$ is not of the form $9l^2 + 4p_m + 3g_n$ ($rpg(9,4,3; 4k+2) = 0$),
6. $4k + 1$ is not of the form $3l^2 + 3m^2 + 4t_n$ ($Rt(3,3,4; 4k+1) = 0$),
stated simultaneously as vanishing representation counts, `ℕ × ℤ` non-existence, and `ℤ³`
polynomial non-existence. -/
theorem cor_1242 (k : ℕ) :
    (rtg 3 12 1 (4 * k + 2) = 0 ∧
      (¬ ∃ (l : ℤ) (m : ℕ) (n : ℤ), 3 * sqVal l + 12 * triVal m + octVal n = 4 * k + 2) ∧
      (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 12 * (m * (m + 1) / 2) + n * (3 * n + 2) = 4 * (k : ℤ) + 2)) ∧
    (rpg 3 4 1 (4 * k + 2) = 0 ∧
      (¬ ∃ l m n : ℤ, 3 * sqVal l + 4 * pentVal m + octVal n = 4 * k + 2) ∧
      (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 4 * (m * (3 * m + 1) / 2) + n * (3 * n + 2) =
        4 * (k : ℤ) + 2)) ∧
    (tG 4 1 1 (4 * k + 3) = 0 ∧
      (¬ ∃ (l : ℕ) (m n : ℤ), 4 * triVal l + octVal m + octVal n = 4 * k + 3) ∧
      (¬ ∃ l m n : ℤ, 4 * (l * (l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
        4 * (k : ℤ) + 3)) ∧
    (rtg 3 4 1 (4 * k + 2) = 0 ∧
      (¬ ∃ (l : ℤ) (m : ℕ) (n : ℤ), 3 * sqVal l + 4 * triVal m + octVal n = 4 * k + 2) ∧
      (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 4 * (m * (m + 1) / 2) + n * (3 * n + 2) = 4 * (k : ℤ) + 2)) ∧
    (rpg 9 4 3 (4 * k + 2) = 0 ∧
      (¬ ∃ l m n : ℤ, 9 * sqVal l + 4 * pentVal m + 3 * octVal n = 4 * k + 2) ∧
      (¬ ∃ l m n : ℤ, 9 * l ^ 2 + 4 * (m * (3 * m + 1) / 2) + 3 * (n * (3 * n + 2)) =
        4 * (k : ℤ) + 2)) ∧
    (Rt 3 3 4 (4 * k + 1) = 0 ∧
      (¬ ∃ (l m : ℤ) (n : ℕ), 3 * sqVal l + 3 * sqVal m + 4 * triVal n = 4 * k + 1) ∧
      (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 3 * m ^ 2 + 4 * (n * (n + 1) / 2) = 4 * (k : ℤ) + 1)) := by
  have hz1 := rtg_3_12_1_four_mul_add_two k
  have hz2 := rpg_3_4_1_four_mul_add_two k
  have hz3 := tG_4_1_1_four_mul_add_three k
  have hz4 := aathm18_eq1 k
  have hz5 := aathm18_eq3 k
  have hz6 := aathm18_eq5 k
  have p1 := not_exists_rtg (a₁ := 3) (a₂ := 12) (a₃ := 1) (M := 4 * k + 2)
    (by decide) (by decide) one_pos (by push_cast; exact hz1)
  have p2 := not_exists_rpg (a₁ := 3) (a₂ := 4) (a₃ := 1) (M := 4 * k + 2)
    (by decide) (by decide) one_pos (by push_cast; exact hz2)
  have p3 := not_exists_tG (a₁ := 4) (a₂ := 1) (a₃ := 1) (M := 4 * k + 3)
    (by decide) one_pos one_pos (by push_cast; exact hz3)
  have p4 := not_exists_rtg (a₁ := 3) (a₂ := 4) (a₃ := 1) (M := 4 * k + 2)
    (by decide) (by decide) one_pos (by push_cast; exact hz4)
  have p5 := not_exists_rpg (a₁ := 9) (a₂ := 4) (a₃ := 3) (M := 4 * k + 2)
    (by decide) (by decide) (by decide) (by push_cast; exact hz5)
  have p6 := not_exists_Rt (a₁ := 3) (a₂ := 3) (a₃ := 4) (M := 4 * k + 1)
    (by decide) (by decide) (by decide) (by push_cast; exact hz6)
  simp only [Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at p1 p2 p3 p4 p5 p6
  exact ⟨⟨hz1, p1⟩, ⟨hz2, p2⟩, ⟨hz3, p3⟩, ⟨hz4, p4⟩, ⟨hz5, p5⟩, ⟨hz6, p6⟩⟩

/-- **Section 1 Non-Representability Summary** (`pro-3theta-repers.tex`, lines 229–236):
for every $k \in \mathbb{N}$ and $l, m, n \in \mathbb{Z}$:
* $4k + 3$ is not of any of the forms $l^2 + m^2 + 4t_n$, $4p_l + g_m + g_n$,
  $12t_l + g_m + g_n$, or $4t_l + g_m + g_n$;
* $4k + 1$ is not of either of the forms $3l^2 + 3m^2 + 4t_n$ or $3l^2 + 3m^2 + 4p_n$;
* $4k + 2$ is not of any of the forms $3l^2 + 12t_m + g_n$, $3l^2 + 4p_m + g_n$,
  $9l^2 + 4p_m + 3g_n$, or $3l^2 + 4t_m + g_n$. -/
theorem intro_nonrep (k : ℕ) :
    (¬ ∃ l m n : ℤ, l ^ 2 + m ^ 2 + 4 * (n * (n + 1) / 2) = 4 * (k : ℤ) + 3) ∧
    (¬ ∃ l m n : ℤ, 4 * (l * (3 * l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
      4 * (k : ℤ) + 3) ∧
    (¬ ∃ l m n : ℤ, 12 * (l * (l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
      4 * (k : ℤ) + 3) ∧
    (¬ ∃ l m n : ℤ, 4 * (l * (l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
      4 * (k : ℤ) + 3) ∧
    (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 3 * m ^ 2 + 4 * (n * (n + 1) / 2) = 4 * (k : ℤ) + 1) ∧
    (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 3 * m ^ 2 + 4 * (n * (3 * n + 1) / 2) = 4 * (k : ℤ) + 1) ∧
    (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 12 * (m * (m + 1) / 2) + n * (3 * n + 2) = 4 * (k : ℤ) + 2) ∧
    (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 4 * (m * (3 * m + 1) / 2) + n * (3 * n + 2) =
      4 * (k : ℤ) + 2) ∧
    (¬ ∃ l m n : ℤ, 9 * l ^ 2 + 4 * (m * (3 * m + 1) / 2) + 3 * (n * (3 * n + 2)) =
      4 * (k : ℤ) + 2) ∧
    (¬ ∃ l m n : ℤ, 3 * l ^ 2 + 4 * (m * (m + 1) / 2) + n * (3 * n + 2) = 4 * (k : ℤ) + 2) := by
  have hc := cor_1242 k
  have h1 : ¬ ∃ l m n : ℤ, l ^ 2 + m ^ 2 + 4 * (n * (n + 1) / 2) = 4 * (k : ℤ) + 3 := by
    intro hex
    have h' : ∃ l m n : ℤ, l ^ 2 + m ^ 2 + 4 * (n * (n + 1) / 2) = ((4 * k + 3 : ℕ) : ℤ) := by
      push_cast; exact hex
    exact ((athm2_cor (4 * k + 3)).2.mp h') k rfl
  have h2 : ¬ ∃ l m n : ℤ, 4 * (l * (3 * l + 1) / 2) + m * (3 * m + 2) + n * (3 * n + 2) =
      4 * (k : ℤ) + 3 := by
    rintro ⟨l, m, n, h⟩
    refine (athm9_cor k).2 ⟨l, m, n, Int.natCast_inj.mp ?_⟩
    push_cast; rw [pentVal_eq, octVal_eq, octVal_eq]; exact h
  have h6 : ¬ ∃ l m n : ℤ, 3 * l ^ 2 + 3 * m ^ 2 + 4 * (n * (3 * n + 1) / 2) =
      4 * (k : ℤ) + 1 := by
    rintro ⟨l, m, n, h⟩
    refine (athm11_cor k).2 ⟨l, m, n, Int.natCast_inj.mp ?_⟩
    push_cast; rw [coe_sqVal, coe_sqVal, pentVal_eq]; exact h
  exact ⟨h1, h2, (athm8_cor k).2.2, hc.2.2.1.2.2, hc.2.2.2.2.2.2.2, h6,
    hc.1.2.2, hc.2.1.2.2, hc.2.2.2.2.1.2.2, hc.2.2.2.1.2.2⟩

end Papers.arxiv_2410_13555
