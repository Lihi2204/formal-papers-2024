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

/-!
# Mixed Ternary Polygonal Representation Identities (Part B2)

Formalization of the unlabeled 12-equation representation theorem (`thm_1203`) and the labeled
representation theorem (`aathm71`) from Section 5 of `arXiv:2410.13555v1`, expressing mixed ternary
representation counts involving squares, triangular, generalized pentagonal, and generalized
octagonal numbers via 2-, 3-, and 4-dissections of formal power series in `ℤ⟦X⟧`.

## Main declarations

* `Papers.arxiv_2410_13555.tg_three_three_one_eq`: identity $Tg(3,3,1; N) = rtg(3,6,1; N)$ for
  all $N \in \mathbb{Z}$.
* `Papers.arxiv_2410_13555.thm_1203_eq1`–`Papers.arxiv_2410_13555.thm_1203_eq12`,
  `Papers.arxiv_2410_13555.thm_1203`: all 12 dissection identities for `rtg 3 12 1`,
  `tpg 3 1 1`, `Pg 2 2 1`, `Pg 1 1 1`, and `Tg 3 3 1`.
* `Papers.arxiv_2410_13555.aathm71_eq1`–`Papers.arxiv_2410_13555.aathm71_eq15`,
  `Papers.arxiv_2410_13555.aathm71_eq4_nat`, `Papers.arxiv_2410_13555.aathm71_eq6_nat`,
  `Papers.arxiv_2410_13555.aathm71`: all distinct dissection identities for `Rt 1 1 2`,
  `rG 6 1 1`, `tP 6 1 1`, `Rg 3 6 1`, `rpg 3 4 1`, `tpg 3 2 1`, `tG 4 1 1`, and `rtg 3 4 1`
  (with integer and natural-number forms for subtracted identities).

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 5, unlabeled theorem at lines
  1203–1218 and Theorem `\label{AAthm71}`
  at lines 1220–1241 (noting that line 1224 repeats line 1216 and line 1225 repeats line 1223).

## Formalization Notes

* In `pro-3theta-repers.tex` (`arXiv:2410.13555v1`, line 1206),
  the second equation is printed as $rtg(3,12,1; 2N+1) = tP(6,1,1; N)$, which does not hold at
  $N = 2$ ($1 \ne 3$); the odd part of $\varphi(q^3)\psi(q^{12})Y(q)$ is $q\psi(q^{12})Y^2(q^2)$,
  giving $rtg(3,12,1; 2N+1) = tG(6,1,1; N)$ (`thm_1203_eq2`).
* In lines 1215–1216 (and the repeated line 1224 in `\label{AAthm71}`), the equations are printed
  with extra summands $+ tP(3,2,2; N)$ and $+ tG(3,1,1; N)$, neither of which holds at $N = 0$
  ($1 \ne 2$); since $\psi^2(q^3)Y(q) = \varphi(q^3)\psi(q^6)Y(q)$, one has
  $Tg(3,3,1; N) = rtg(3,6,1; N)$ for all $N$ (`tg_three_three_one_eq`, `thm_1203_eq11`,
  `thm_1203_eq12`).
* In line 1223 (repeated at line 1225 in `\label{AAthm71}`), the equation is printed as
  $Rt(1,1,2; 2N) = rP(1,1,2; N) + 2\,rT(1,3,6; N)$, which does not hold at $N = 0$ ($1 \ne 3$);
  the factor $2q\psi(q^3)\psi(q^6)$ in $\varphi(q)\psi(q)$ shifts the index by $1$, giving
  $Rt(1,1,2; 2N) = rP(1,1,2; N) + 2\,rT(1,3,6; N - 1)$ (`aathm71_eq1`).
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

private lemma exp_one (f : ℤ⟦X⟧) : expand 1 (NeZero.ne 1) f = f :=
  PowerSeries.expand_one_apply f

private lemma exp_mul (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (h : p * q = r := by decide) (f : ℤ⟦X⟧) :
    expand p (NeZero.ne p) (expand q (NeZero.ne q) f) = expand r (NeZero.ne r) f := by
  subst h; exact (@PowerSeries.expand_mul ℤ _ p (NeZero.ne p) q (NeZero.ne q) f).symm

private lemma exp_X (m : ℕ) [NeZero m] : expand m (NeZero.ne m) (X : ℤ⟦X⟧) = X ^ m := by
  simp

private lemma coeff_nat_mul (k N : ℕ) (f : ℤ⟦X⟧) :
    coeff N ((k : ℤ⟦X⟧) * f) = (k : ℤ) * coeff N f := by
  rw [← map_natCast (C (R := ℤ)) k, coeff_C_mul]

private lemma coeff_two_mul (N : ℕ) (f : ℤ⟦X⟧) : coeff N (2 * f) = 2 * coeff N f := by
  rw [show (2 : ℤ⟦X⟧) = ((2 : ℕ) : ℤ⟦X⟧) by norm_num, coeff_nat_mul]; norm_num

private lemma coeff_four_mul (N : ℕ) (f : ℤ⟦X⟧) : coeff N (4 * f) = 4 * coeff N f := by
  rw [show (4 : ℤ⟦X⟧) = ((4 : ℕ) : ℤ⟦X⟧) by norm_num, coeff_nat_mul]; norm_num

private lemma coeff_dissect_four_even {f g₀₀ g₁ : ℤ⟦X⟧}
    (hf : f = expand 4 (NeZero.ne 4) g₀₀ + X * expand 2 (NeZero.ne 2) g₁) (N : ℕ) :
    coeff (4 * N) f = coeff N g₀₀ ∧
      coeff (2 * N + 1) f = coeff N g₁ ∧
      coeff (4 * N + 2) f = 0 := by
  have hf' : f =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) g₀₀ + X * expand 2 (NeZero.ne 2) 0) +
        X * expand 2 (NeZero.ne 2) g₁ := by
    rw [map_zero, mul_zero, add_zero, exp_mul 2 2 4]; exact hf
  have h2 := coeff_dissect_two hf'
  have h4 := coeff_dissect_two
    (rfl : expand 2 (NeZero.ne 2) g₀₀ + X * expand 2 (NeZero.ne 2) 0 = _)
  refine ⟨?_, (h2 N).2, ?_⟩
  · rw [show 4 * N = 2 * (2 * N) by ring, (h2 (2 * N)).1, (h4 N).1]
  · rw [show 4 * N + 2 = 2 * (2 * N + 1) by ring, (h2 (2 * N + 1)).1, (h4 N).2, map_zero]

private lemma coeff_X_G (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (YPS a₁ * YPS a₂ * YPS a₃)) = (G a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [G_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_G (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_pow_Tp (a₁ a₂ a₃ c : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X ^ c * (PsiPS a₁ * PsiPS a₂ * XPS a₃)) = (Tp a₁ a₂ a₃ ((N : ℤ) - c) : ℤ) :=
  coeff_X_pow_mul_sub (fun _ hk ↦ by rw [Tp_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_Tp (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) c N

private lemma coeff_X_Tp (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PsiPS a₁ * PsiPS a₂ * XPS a₃)) = (Tp a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_Tp a₁ a₂ a₃ 1 N

private lemma coeff_X_Tg (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PsiPS a₁ * PsiPS a₂ * YPS a₃)) = (Tg a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [Tg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_Tg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_rT (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PhiPS a₁ * PsiPS a₂ * PsiPS a₃)) = (rT a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rT_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_rT (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_rG (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PhiPS a₁ * YPS a₂ * YPS a₃)) = (rG a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rG_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_rG (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_tG (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PsiPS a₁ * YPS a₂ * YPS a₃)) = (tG a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [tG_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_tG (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_rtg (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PhiPS a₁ * PsiPS a₂ * YPS a₃)) = (rtg a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [rtg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_rtg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma coeff_X_tpg (a₁ a₂ a₃ : ℕ) [NeZero a₁] [NeZero a₂] [NeZero a₃] (N : ℕ) :
    coeff N (X * (PsiPS a₁ * XPS a₂ * YPS a₃)) = (tpg a₁ a₂ a₃ ((N : ℤ) - 1) : ℤ) := by
  simpa using coeff_X_pow_mul_sub (fun _ hk ↦ by rw [tpg_def]; exact repCount_neg _ _ _ _ _ _ hk)
    (fun n ↦ coeff_tpg (NeZero.ne a₁) (NeZero.ne a₂) (NeZero.ne a₃) n) 1 N

private lemma ramanujanPhi_two_dissect_ps :
    ramanujanPhi ℤ = PhiPS 4 + 2 * X * PsiPS 8 := by
  have h1 := congrArg (expand 2 (NeZero.ne 2)) ramanujanPsi_mul_thetaXPS
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 4 8] at h1
  have hmul : ramanujanPhi ℤ * thetaYPS ℤ = (PhiPS 4 + 2 * X * PsiPS 8) * thetaYPS ℤ := by
    have h2 := ramanujanPhi_mul_thetaYPS
    have h3 := thetaYPS_two_dissect
    dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 ⊢
    linear_combination h2 + h1 - (PhiPS 4 + 2 * X * PsiPS 8) * h3
  have hY0 : thetaYPS ℤ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (coeff ((0 : ℤ) * (3 * 0 + 2)).toNat) h0
    rw [coeff_thetaYPS_octagonal ℤ 0, map_zero] at hc
    exact one_ne_zero hc
  exact mul_right_cancel₀ hY0 hmul

private lemma ramanujanPhi_three_dissect_ps :
    ramanujanPhi ℤ = PhiPS 9 + 2 * X * YPS 3 := by
  have h : ramanujanPhi ℤ = PhiPS 9 + (X * YPS 3 + X * YPS 3) := by
    have o9 : (expand 9 (NeZero.ne 9) (ramanujanPhi ℂ)).OnOpenDisc 1 :=
      onOpenDisc_expand_ramanujanPhi (NeZero.ne 9)
    have o3 : (X * expand 3 (NeZero.ne 3) (thetaYPS ℂ)).OnOpenDisc 1 :=
      onOpenDisc_X.mul (onOpenDisc_expand_thetaYPS (NeZero.ne 3))
    refine eq_of_onOpenDisc_map_evalAt_eq (by simpa using onOpenDisc_ramanujanPhi) ?_
      fun q _ hq1 ↦ ?_
    · simp only [PhiPS, YPS, map_add, map_mul, PowerSeries.map_X, map_int_expand,
        map_ramanujanPhi_int, map_thetaYPS_int]
      exact o9.add (o3.add o3)
    · simp only [PhiPS, YPS, map_add, map_mul, PowerSeries.map_X, map_int_expand,
        map_ramanujanPhi_int, map_thetaYPS_int]
      rw [evalAt_ramanujanPhi hq1, o9.evalAt_add (o3.add o3) hq1, o3.evalAt_add o3 hq1,
        onOpenDisc_X.evalAt_mul (onOpenDisc_expand_thetaYPS _) hq1, evalAt_X,
        evalAt_expand_ramanujanPhi _ hq1, evalAt_expand_thetaYPS _ hq1, phiC_three_dissect hq1]
      ring
  linear_combination h

private lemma ramanujanPsi_three_dissect_ps :
    ramanujanPsi ℤ = XPS 3 + X * PsiPS 9 := by
  have o3 : (expand 3 (NeZero.ne 3) (thetaXPS ℂ)).OnOpenDisc 1 :=
    onOpenDisc_expand_thetaXPS (NeZero.ne 3)
  have o9 : (X * expand 9 (NeZero.ne 9) (ramanujanPsi ℂ)).OnOpenDisc 1 :=
    onOpenDisc_X.mul (onOpenDisc_expand_ramanujanPsi (NeZero.ne 9))
  refine eq_of_onOpenDisc_map_evalAt_eq (by simpa using onOpenDisc_ramanujanPsi) ?_
    fun q _ hq1 ↦ ?_
  · simp only [XPS, PsiPS, map_add, map_mul, PowerSeries.map_X, map_int_expand,
      map_thetaXPS_int, map_ramanujanPsi_int]
    exact o3.add o9
  · simp only [XPS, PsiPS, map_add, map_mul, PowerSeries.map_X, map_int_expand,
      map_thetaXPS_int, map_ramanujanPsi_int]
    rw [evalAt_ramanujanPsi hq1, o3.evalAt_add o9 hq1,
      onOpenDisc_X.evalAt_mul (onOpenDisc_expand_ramanujanPsi _) hq1, evalAt_X,
      evalAt_expand_thetaXPS _ hq1, evalAt_expand_ramanujanPsi _ hq1, psiC_three_dissect hq1]

private lemma psiPS_three_sq : PsiPS 3 * PsiPS 3 = PhiPS 3 * PsiPS 6 := by
  have h := congrArg (expand 3 (NeZero.ne 3)) ramanujanPsi_sq
  simp only [map_mul, exp_mul 3 2 6] at h
  exact h

private lemma yPS_two_mul_xPS_four : YPS 2 * XPS 4 = XPS 2 * PsiPS 6 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) thetaYPS_mul_expand_two_thetaXPS
  simp only [map_mul, exp_mul 2 2 4, exp_mul 2 3 6] at h
  exact h

/-! ### Unlabeled Theorem (`thm_1203`, 12 Equations) -/

private lemma rtg_three_twelve_one_ps :
    PhiPS 3 * PsiPS 12 * YPS 1 =
      expand 4 (NeZero.ne 4) (XPS 1 * XPS 2 * YPS 1) +
        X * expand 2 (NeZero.ne 2) (PsiPS 6 * YPS 1 * YPS 1) := by
  have h1 := expand_three_ramanujanPhi_mul_thetaYPS
  have h2 := congrArg (expand 4 (NeZero.ne 4)) thetaYPS_mul_expand_two_thetaXPS
  simp only [map_mul, exp_mul 4 2 8, exp_mul 4 3 12] at h2
  simp only [map_mul, exp_mul 4 2 8, exp_mul 2 6 12, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 ⊢
  linear_combination PsiPS 12 * h1 - XPS 4 * h2

/-- Dissection identity $rtg(3, 12, 1; 4N) = Pg(1, 2, 1; N)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq1 (N : ℕ) : rtg 3 12 1 (4 * N) = Pg 1 2 1 N := by
  have h := (coeff_dissect_four_even rtg_three_twelve_one_ps N).1
  rw [coeff_rtg _ _ _ (4 * N), coeff_Pg _ _ _ N] at h
  push_cast at h; omega

/-- Dissection identity $rtg(3, 12, 1; 2N + 1) = tG(6, 1, 1; N)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq2 (N : ℕ) : rtg 3 12 1 (2 * N + 1) = tG 6 1 1 N := by
  have h := (coeff_dissect_four_even rtg_three_twelve_one_ps N).2.1
  rw [coeff_rtg _ _ _ (2 * N + 1), coeff_tG _ _ _ N] at h
  push_cast at h; omega

/-- Vanishing identity $rtg(3, 12, 1; 4N + 2) = 0$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq3 (N : ℕ) : rtg 3 12 1 (4 * N + 2) = 0 := by
  have h := (coeff_dissect_four_even rtg_three_twelve_one_ps N).2.2
  rw [coeff_rtg _ _ _ (4 * N + 2)] at h
  push_cast at h; omega

private lemma tpg_three_one_one_ps :
    PsiPS 3 * XPS 1 * YPS 1 =
      expand 2 (NeZero.ne 2) (PhiPS 3 * XPS 1 * YPS 1) +
        X * expand 2 (NeZero.ne 2) (2 * (PsiPS 6 * XPS 2 * XPS 1)) := by
  have h1 := thetaYPS_mul_expand_two_thetaXPS
  have h2 := thetaYPS_sq
  simp only [map_mul, map_ofNat, exp_mul 2 2 4, exp_mul 2 3 6, exp_mul 2 6 12, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 ⊢
  linear_combination -thetaYPS ℤ * h1 + XPS 2 * h2

/-- Dissection identity $tpg(3, 1, 1; 2N) = rpg(3, 1, 1; N)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq4 (N : ℕ) : tpg 3 1 1 (2 * N) = rpg 3 1 1 N := by
  have h := (coeff_dissect_two tpg_three_one_one_ps N).1
  rw [coeff_tpg _ _ _ (2 * N), coeff_rpg _ _ _ N] at h
  push_cast at h; omega

/-- Dissection identity $tpg(3, 1, 1; 2N + 1) = 2\,tP(6, 2, 1; N)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq5 (N : ℕ) : tpg 3 1 1 (2 * N + 1) = 2 * tP 6 2 1 N := by
  have h := (coeff_dissect_two tpg_three_one_one_ps N).2
  rw [coeff_tpg _ _ _ (2 * N + 1), coeff_two_mul, coeff_tP _ _ _ N] at h
  push_cast at h; omega

private lemma pg_two_two_one_ps :
    XPS 2 * XPS 2 * YPS 1 =
      expand 3 (NeZero.ne 3)
          (PhiPS 2 * PhiPS 3 * XPS 4 + 2 * (X * (PhiPS 3 * PsiPS 4 * YPS 2))) +
        X * expand 3 (NeZero.ne 3)
          (PhiPS 2 * XPS 4 * YPS 1 + 2 * (X * (PsiPS 4 * YPS 2 * YPS 1))) +
        X ^ 2 * expand 3 (NeZero.ne 3)
          (2 * (PhiPS 6 * PsiPS 4 * YPS 1) + 2 * (X * (PhiPS 2 * PsiPS 12 * YPS 1))) := by
  have hxy := thetaYPS_mul_expand_two_thetaXPS
  have h3d : thetaXPS ℤ * XPS 2 =
      PhiPS 9 * XPS 3 + X * XPS 3 * YPS 3 + 2 * X ^ 2 * PsiPS 9 * YPS 3 := by
    have hp := ramanujanPhi_three_dissect_ps
    have hq := ramanujanPsi_three_dissect_ps
    have hm := ramanujanPsi_mul_ramanujanPhi
    have ht := congrArg (expand 3 (NeZero.ne 3)) two_mul_ramanujanPsi_mul_expand_two
    simp only [map_add, map_mul, map_ofNat, exp_mul 3 2 6, exp_mul 3 3 9] at ht
    dsimp only [PhiPS, PsiPS, XPS, YPS] at hp hq hm ht ⊢
    linear_combination -hm + ramanujanPsi ℤ * hp + (PhiPS 9 + 2 * X * YPS 3) * hq - X * ht
  have hx1 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPsi_mul_thetaXPS
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 3 2 6, exp_mul 3 4 12] at hx1
  have hx2 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPsi_mul_expand_three
  simp only [map_add, map_mul, exp_X, exp_mul 3 3 9, exp_mul 3 6 18, exp_mul 3 4 12,
    exp_mul 3 2 6, exp_mul 3 12 36] at hx2
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 3 2 6, exp_mul 3 3 9, exp_mul 3 4 12,
    exp_mul 3 6 18, exp_mul 3 12 36, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at hxy h3d hx1 hx2 ⊢
  linear_combination XPS 2 * hxy + PsiPS 3 * h3d + (PhiPS 9 + X * YPS 3) * hx1 +
    2 * X ^ 2 * YPS 3 * hx2

/-- Dissection identity $Pg(2, 2, 1; 3N) = Rp(2, 3, 4; N) + 2\,rtg(3, 4, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem thm_1203_eq6 (N : ℕ) :
    Pg 2 2 1 (3 * N) = Rp 2 3 4 N + 2 * rtg 3 4 2 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_three pg_two_two_one_ps N).1
  rw [coeff_Pg _ _ _ (3 * N), map_add, coeff_Rp _ _ _ N, coeff_two_mul, coeff_X_rtg] at h
  push_cast at h; omega

/-- Dissection identity $Pg(2, 2, 1; 3N + 1) = rpg(2, 4, 1; N) + 2\,tG(4, 2, 1; N - 1)$
for $N \in \mathbb{N}$. -/
theorem thm_1203_eq7 (N : ℕ) :
    Pg 2 2 1 (3 * N + 1) = rpg 2 4 1 N + 2 * tG 4 2 1 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_three pg_two_two_one_ps N).2.1
  rw [coeff_Pg _ _ _ (3 * N + 1), map_add, coeff_rpg _ _ _ N, coeff_two_mul, coeff_X_tG] at h
  push_cast at h; omega

/-- Dissection identity $Pg(2, 2, 1; 3N + 2) = 2\,rtg(6, 4, 1; N) + 2\,rtg(2, 12, 1; N - 1)$
for $N \in \mathbb{N}$. -/
theorem thm_1203_eq8 (N : ℕ) :
    Pg 2 2 1 (3 * N + 2) = 2 * rtg 6 4 1 N + 2 * rtg 2 12 1 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_three pg_two_two_one_ps N).2.2
  rw [coeff_Pg _ _ _ (3 * N + 2), map_add, coeff_two_mul, coeff_rtg _ _ _ N, coeff_two_mul,
    coeff_X_rtg] at h
  push_cast at h; omega

private lemma pg_one_one_one_sub_ps :
    XPS 1 * XPS 1 * YPS 1 - PhiPS 3 * PsiPS 3 * XPS 1 =
      expand 2 (NeZero.ne 2) (4 * (X * (PsiPS 3 * PsiPS 6 * XPS 2))) +
        X * expand 2 (NeZero.ne 2) (2 * (PhiPS 3 * PsiPS 3 * YPS 1)) := by
  have h1 := thetaXPS_sq
  have h2 := thetaYPS_mul_expand_two_thetaXPS
  have h3 := thetaYPS_sq
  simp only [map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 3 6, exp_mul 2 6 12, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 h3 ⊢
  linear_combination thetaYPS ℤ * h1 + PhiPS 3 * h2 + 2 * X * PsiPS 6 * h3

/-- Dissection identity $Pg(1, 1, 1; 2N) = rtp(3, 3, 1; 2N) + 4\,Tp(3, 6, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem thm_1203_eq9 (N : ℕ) :
    Pg 1 1 1 (2 * N) = rtp 3 3 1 (2 * N) + 4 * Tp 3 6 2 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_two pg_one_one_one_sub_ps N).1
  rw [map_sub, coeff_Pg _ _ _ (2 * N), coeff_rtp _ _ _ (2 * N), coeff_four_mul, coeff_X_Tp] at h
  push_cast at h; omega

/-- Dissection identity $Pg(1, 1, 1; 2N + 1) = rtp(3, 3, 1; 2N + 1) + 2\,rtg(3, 3, 1; N)$
for $N \in \mathbb{N}$. -/
theorem thm_1203_eq10 (N : ℕ) :
    Pg 1 1 1 (2 * N + 1) = rtp 3 3 1 (2 * N + 1) + 2 * rtg 3 3 1 N := by
  have h := (coeff_dissect_two pg_one_one_one_sub_ps N).2
  rw [map_sub, coeff_Pg _ _ _ (2 * N + 1), coeff_rtp _ _ _ (2 * N + 1), coeff_two_mul,
    coeff_rtg _ _ _ N] at h
  push_cast at h; omega

/-- Exact equality $Tg(3, 3, 1; N) = rtg(3, 6, 1; N)$ for all $N \in \mathbb{Z}$. -/
theorem tg_three_three_one_eq (N : ℤ) : Tg 3 3 1 N = rtg 3 6 1 N := by
  rcases lt_or_ge N 0 with hN | hN
  · rw [Tg_def, rtg_def, repCount_neg _ _ _ _ _ _ hN, repCount_neg _ _ _ _ _ _ hN]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    have h : coeff n (PsiPS 3 * PsiPS 3 * YPS 1) = coeff n (PhiPS 3 * PsiPS 6 * YPS 1) := by
      rw [psiPS_three_sq]
    rw [coeff_Tg _ _ _ n, coeff_rtg _ _ _ n] at h
    exact Int.natCast_inj.mp h

/-- Even specialization $Tg(3, 3, 1; 2N) = rtg(3, 6, 1; 2N)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq11 (N : ℕ) : Tg 3 3 1 (2 * N) = rtg 3 6 1 (2 * N) :=
  tg_three_three_one_eq (2 * N)

/-- Odd specialization $Tg(3, 3, 1; 2N + 1) = rtg(3, 6, 1; 2N + 1)$ for $N \in \mathbb{N}$. -/
theorem thm_1203_eq12 (N : ℕ) : Tg 3 3 1 (2 * N + 1) = rtg 3 6 1 (2 * N + 1) :=
  tg_three_three_one_eq (2 * N + 1)

/-- Combined 12-part dissection theorem for `rtg 3 12 1`, `tpg 3 1 1`, `Pg 2 2 1`,
`Pg 1 1 1`, and `Tg 3 3 1`. -/
theorem thm_1203 (N : ℕ) :
    rtg 3 12 1 (4 * N) = Pg 1 2 1 N ∧
      rtg 3 12 1 (2 * N + 1) = tG 6 1 1 N ∧
      rtg 3 12 1 (4 * N + 2) = 0 ∧
      tpg 3 1 1 (2 * N) = rpg 3 1 1 N ∧
      tpg 3 1 1 (2 * N + 1) = 2 * tP 6 2 1 N ∧
      Pg 2 2 1 (3 * N) = Rp 2 3 4 N + 2 * rtg 3 4 2 ((N : ℤ) - 1) ∧
      Pg 2 2 1 (3 * N + 1) = rpg 2 4 1 N + 2 * tG 4 2 1 ((N : ℤ) - 1) ∧
      Pg 2 2 1 (3 * N + 2) = 2 * rtg 6 4 1 N + 2 * rtg 2 12 1 ((N : ℤ) - 1) ∧
      Pg 1 1 1 (2 * N) = rtp 3 3 1 (2 * N) + 4 * Tp 3 6 2 ((N : ℤ) - 1) ∧
      Pg 1 1 1 (2 * N + 1) = rtp 3 3 1 (2 * N + 1) + 2 * rtg 3 3 1 N ∧
      Tg 3 3 1 (2 * N) = rtg 3 6 1 (2 * N) ∧
      Tg 3 3 1 (2 * N + 1) = rtg 3 6 1 (2 * N + 1) :=
  ⟨thm_1203_eq1 N, thm_1203_eq2 N, thm_1203_eq3 N, thm_1203_eq4 N, thm_1203_eq5 N,
    thm_1203_eq6 N, thm_1203_eq7 N, thm_1203_eq8 N, thm_1203_eq9 N, thm_1203_eq10 N,
    thm_1203_eq11 N, thm_1203_eq12 N⟩

/-! ### Labeled Representation Theorem (`aathm71`) -/

private lemma rt_one_one_two_ps :
    PhiPS 1 * PhiPS 1 * PsiPS 2 =
      expand 2 (NeZero.ne 2) (PhiPS 1 * XPS 1 * XPS 2 + 2 * (X * (PhiPS 1 * PsiPS 3 * PsiPS 6))) +
        X * expand 2 (NeZero.ne 2)
          (2 * (PsiPS 2 * XPS 1 * YPS 1) + 2 * (PhiPS 3 * PsiPS 2 * PsiPS 3)) := by
  have h1 := ramanujanPhi_sq
  have h2 := congrArg (expand 2 (NeZero.ne 2)) ramanujanPsi_mul_ramanujanPhi
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 3 6,
    exp_mul 2 6 12] at h2
  have h3 := congrArg (expand 2 (NeZero.ne 2)) two_mul_ramanujanPsi_mul_expand_two
  simp only [map_add, map_mul, map_ofNat, exp_mul 2 2 4, exp_mul 2 3 6] at h3
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 3 6,
    exp_mul 2 6 12, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 h3 ⊢
  linear_combination PsiPS 2 * h1 + PhiPS 2 * h2 + 2 * X * PsiPS 4 * h3

/-- Dissection identity $Rt(1, 1, 2; 2N) = rP(1, 1, 2; N) + 2\,rT(1, 3, 6; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq1 (N : ℕ) :
    Rt 1 1 2 (2 * N) = rP 1 1 2 N + 2 * rT 1 3 6 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_two rt_one_one_two_ps N).1
  rw [coeff_Rt _ _ _ (2 * N), map_add, coeff_rP _ _ _ N, coeff_two_mul, coeff_X_rT] at h
  push_cast at h; omega

/-- Dissection identity $Rt(1, 1, 2; 2N + 1) = 2\,tpg(2, 1, 1; N) + 2\,rT(3, 2, 3; N)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq2 (N : ℕ) :
    Rt 1 1 2 (2 * N + 1) = 2 * tpg 2 1 1 N + 2 * rT 3 2 3 N := by
  have h := (coeff_dissect_two rt_one_one_two_ps N).2
  rw [coeff_Rt _ _ _ (2 * N + 1), map_add, coeff_two_mul, coeff_tpg _ _ _ N, coeff_two_mul,
    coeff_rT _ _ _ N] at h
  push_cast at h; omega

/-- Identity $tP(6, 1, 1; N) = rpg(3, 4, 2; N) + 2\,Tg(6, 6, 1; N - 1)$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq5 (N : ℕ) :
    tP 6 1 1 N = rpg 3 4 2 N + 2 * Tg 6 6 1 ((N : ℤ) - 1) := by
  have hps : PsiPS 6 * XPS 1 * XPS 1 =
      PhiPS 3 * XPS 4 * YPS 2 + 2 * (X * (PsiPS 6 * PsiPS 6 * YPS 1)) := by
    have h1 := thetaXPS_sq
    have h2 := yPS_two_mul_xPS_four
    simp only [exp_one]
    dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 ⊢
    linear_combination PsiPS 6 * h1 - PhiPS 3 * h2
  have h := congrArg (coeff N) hps
  rw [coeff_tP _ _ _ N, map_add, coeff_rpg _ _ _ N, coeff_two_mul, coeff_X_Tg] at h
  omega

private lemma rg_six_one_one_ps :
    PhiPS 6 * YPS 1 * YPS 1 =
      expand 2 (NeZero.ne 2) (PhiPS 3 * XPS 4 * XPS 4 + X * (PhiPS 3 * YPS 2 * YPS 2)) +
        X * expand 2 (NeZero.ne 2) (2 * (PhiPS 3 * XPS 4 * YPS 2)) := by
  have h1 := thetaYPS_sq
  have h2 := congrArg (expand 2 (NeZero.ne 2)) expand_three_ramanujanPhi_mul_thetaYPS
  simp only [map_add, map_mul, map_pow, exp_X, exp_mul 2 3 6, exp_mul 2 4 8, exp_mul 2 2 4] at h2
  have h3 := congrArg (expand 2 (NeZero.ne 2)) yPS_two_mul_xPS_four
  simp only [map_mul, exp_mul 2 2 4, exp_mul 2 4 8, exp_mul 2 6 12] at h3
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 3 6, exp_mul 2 4 8,
    exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 h3 ⊢
  linear_combination PhiPS 6 * h1 + PhiPS 6 * h2 - 2 * X * PhiPS 6 * h3

/-- Dissection identity $rG(6, 1, 1; 2N) = rP(3, 4, 4; N) + rG(3, 2, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq3 (N : ℕ) :
    rG 6 1 1 (2 * N) = rP 3 4 4 N + rG 3 2 2 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_two rg_six_one_one_ps N).1
  rw [coeff_rG _ _ _ (2 * N), map_add, coeff_rP _ _ _ N, coeff_X_rG] at h
  push_cast at h; omega

/-- Integer dissection identity
$(rG(6, 1, 1; 2N + 1) : \mathbb{Z}) = 2\,(tP(6, 1, 1; N) : \mathbb{Z}) -
4\,(Tg(6, 6, 1; N - 1) : \mathbb{Z})$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq4 (N : ℕ) :
    (rG 6 1 1 (2 * N + 1) : ℤ) =
      2 * (tP 6 1 1 N : ℤ) - 4 * (Tg 6 6 1 ((N : ℤ) - 1) : ℤ) := by
  have h := (coeff_dissect_two rg_six_one_one_ps N).2
  rw [coeff_rG _ _ _ (2 * N + 1), coeff_two_mul, coeff_rpg _ _ _ N] at h
  push_cast at h
  have h5 := aathm71_eq5 N
  omega

/-- Natural-number form of `aathm71_eq4`:
$rG(6, 1, 1; 2N + 1) = 2\,tP(6, 1, 1; N) - 4\,Tg(6, 6, 1; N - 1)$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq4_nat (N : ℕ) :
    rG 6 1 1 (2 * N + 1) = 2 * tP 6 1 1 N - 4 * Tg 6 6 1 ((N : ℤ) - 1) := by
  have h := aathm71_eq4 N
  omega

private lemma rg_three_six_one_ps :
    PhiPS 3 * PhiPS 6 * YPS 1 =
      expand 2 (NeZero.ne 2) (XPS 1 * XPS 1 * XPS 2 - 2 * (X * (PsiPS 6 * XPS 2 * YPS 1))) +
        X * expand 2 (NeZero.ne 2) (XPS 4 * XPS 4 * YPS 1 + X * (YPS 1 * YPS 2 * YPS 2)) := by
  have h1 := expand_three_ramanujanPhi_mul_thetaYPS
  have h2 := congrArg (expand 2 (NeZero.ne 2)) thetaXPS_sq
  simp only [map_add, map_pow, map_mul, map_ofNat, exp_X, exp_mul 2 3 6, exp_mul 2 2 4,
    exp_mul 2 6 12] at h2
  have h3 := congrArg (expand 2 (NeZero.ne 2)) expand_three_ramanujanPhi_mul_thetaYPS
  simp only [map_add, map_mul, map_pow, exp_X, exp_mul 2 3 6, exp_mul 2 4 8, exp_mul 2 2 4] at h3
  simp only [map_add, map_sub, map_mul, map_ofNat, exp_X, exp_mul 2 2 4, exp_mul 2 4 8,
    exp_mul 2 6 12, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 h3 ⊢
  linear_combination PhiPS 6 * h1 - XPS 4 * h2 + X * YPS 2 * h3

/-- Integer dissection identity
$(Rg(3, 6, 1; 2N) : \mathbb{Z}) = (P(1, 1, 2; N) : \mathbb{Z}) -
2\,(tpg(6, 2, 1; N - 1) : \mathbb{Z})$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq6 (N : ℕ) :
    (Rg 3 6 1 (2 * N) : ℤ) =
      (P 1 1 2 N : ℤ) - 2 * (tpg 6 2 1 ((N : ℤ) - 1) : ℤ) := by
  have h := (coeff_dissect_two rg_three_six_one_ps N).1
  rw [coeff_Rg _ _ _ (2 * N), map_sub, coeff_P _ _ _ N, coeff_two_mul, coeff_X_tpg] at h
  push_cast at h; exact h

/-- Natural-number form of `aathm71_eq6`:
$Rg(3, 6, 1; 2N) = P(1, 1, 2; N) - 2\,tpg(6, 2, 1; N - 1)$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq6_nat (N : ℕ) :
    Rg 3 6 1 (2 * N) = P 1 1 2 N - 2 * tpg 6 2 1 ((N : ℤ) - 1) := by
  have h := aathm71_eq6 N
  omega

/-- Dissection identity $Rg(3, 6, 1; 2N + 1) = Pg(4, 4, 1; N) + G(1, 2, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq7 (N : ℕ) :
    Rg 3 6 1 (2 * N + 1) = Pg 4 4 1 N + G 1 2 2 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_two rg_three_six_one_ps N).2
  rw [coeff_Rg _ _ _ (2 * N + 1), map_add, coeff_Pg _ _ _ N, coeff_X_G] at h
  push_cast at h; omega

private lemma rpg_three_four_one_ps :
    PhiPS 3 * XPS 4 * YPS 1 =
      expand 4 (NeZero.ne 4) (PhiPS 3 * XPS 1 * XPS 2 + 2 * (X * (PsiPS 6 * XPS 1 * YPS 1))) +
        X * expand 2 (NeZero.ne 2) (PsiPS 3 * XPS 1 * YPS 1) := by
  have h1 := expand_three_ramanujanPhi_mul_thetaYPS
  have h2 := congrArg (expand 4 (NeZero.ne 4)) thetaXPS_sq
  simp only [map_add, map_pow, map_mul, map_ofNat, exp_X, exp_mul 4 3 12, exp_mul 4 2 8,
    exp_mul 4 6 24] at h2
  have h3 := congrArg (expand 2 (NeZero.ne 2)) thetaYPS_mul_expand_two_thetaXPS
  simp only [map_mul, exp_mul 2 2 4, exp_mul 2 3 6] at h3
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 4 2 8, exp_mul 4 3 12, exp_mul 4 6 24,
    exp_mul 2 3 6, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 h3 ⊢
  linear_combination XPS 4 * h1 + XPS 4 * h2 + X * YPS 2 * h3

/-- Dissection identity $rpg(3, 4, 1; 4N) = rP(3, 1, 2; N) + 2\,tpg(6, 1, 1; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq8 (N : ℕ) :
    rpg 3 4 1 (4 * N) = rP 3 1 2 N + 2 * tpg 6 1 1 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_four_even rpg_three_four_one_ps N).1
  rw [coeff_rpg _ _ _ (4 * N), map_add, coeff_rP _ _ _ N, coeff_two_mul, coeff_X_tpg] at h
  push_cast at h; omega

/-- Dissection identity $rpg(3, 4, 1; 2N + 1) = tpg(3, 1, 1; N)$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq9 (N : ℕ) : rpg 3 4 1 (2 * N + 1) = tpg 3 1 1 N := by
  have h := (coeff_dissect_four_even rpg_three_four_one_ps N).2.1
  rw [coeff_rpg _ _ _ (2 * N + 1), coeff_tpg _ _ _ N] at h
  push_cast at h; omega

/-- Vanishing identity $rpg(3, 4, 1; 4N + 2) = 0$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq10 (N : ℕ) : rpg 3 4 1 (4 * N + 2) = 0 := by
  have h := (coeff_dissect_four_even rpg_three_four_one_ps N).2.2
  rw [coeff_rpg _ _ _ (4 * N + 2)] at h
  push_cast at h; omega

private lemma tpg_three_two_one_eq_rtp_ps :
    PsiPS 3 * XPS 2 * YPS 1 = PhiPS 3 * PsiPS 6 * XPS 1 := by
  have h1 := thetaYPS_mul_expand_two_thetaXPS
  have h2 := psiPS_three_sq
  simp only [exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 h2 ⊢
  linear_combination PsiPS 3 * h1 + thetaXPS ℤ * h2

/-- Identity $tpg(3, 2, 1; N) = rtp(12, 6, 1; N) + 2\,Tp(6, 24, 1; N - 3)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq11 (N : ℕ) :
    tpg 3 2 1 N = rtp 12 6 1 N + 2 * Tp 6 24 1 ((N : ℤ) - 3) := by
  have hp3 := congrArg (expand 3 (NeZero.ne 3)) ramanujanPhi_two_dissect_ps
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 3 4 12, exp_mul 3 8 24] at hp3
  have hps : PsiPS 3 * XPS 2 * YPS 1 =
      PhiPS 12 * PsiPS 6 * XPS 1 + 2 * (X ^ 3 * (PsiPS 6 * PsiPS 24 * XPS 1)) := by
    have h1 := tpg_three_two_one_eq_rtp_ps
    dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 hp3 ⊢
    linear_combination h1 + PsiPS 6 * XPS 1 * hp3
  have h := congrArg (coeff N) hps
  rw [coeff_tpg _ _ _ N, map_add, coeff_rtp _ _ _ N, coeff_two_mul, coeff_X_pow_Tp] at h
  push_cast at h; omega

/-- Identity $tpg(3, 2, 1; N) = rtp(3, 6, 1; N)$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq12 (N : ℕ) : tpg 3 2 1 N = rtp 3 6 1 N := by
  have h := congrArg (coeff N) tpg_three_two_one_eq_rtp_ps
  rw [coeff_tpg _ _ _ N, coeff_rtp _ _ _ N] at h
  exact Int.natCast_inj.mp h

private lemma tg_four_one_one_ps :
    PsiPS 4 * YPS 1 * YPS 1 =
      expand 4 (NeZero.ne 4) (PsiPS 1 * XPS 2 * XPS 2) +
        X * expand 4 (NeZero.ne 4)
          (PsiPS 1 * PsiPS 3 * XPS 1 + PhiPS 2 * PsiPS 3 * XPS 4 +
            2 * (X * (PsiPS 3 * PsiPS 4 * YPS 2))) +
        X ^ 2 * expand 4 (NeZero.ne 4) (PsiPS 1 * YPS 1 * YPS 1) +
        X ^ 3 * expand 4 (NeZero.ne 4) 0 := by
  have hy := thetaYPS_two_dissect
  have h1 := congrArg (expand 4 (NeZero.ne 4)) thetaYPS_mul_expand_two_thetaXPS
  simp only [map_mul, exp_mul 4 2 8, exp_mul 4 3 12] at h1
  have h2 := congrArg (expand 4 (NeZero.ne 4)) ramanujanPsi_mul_thetaXPS
  simp only [map_add, map_mul, map_ofNat, exp_X, exp_mul 4 2 8, exp_mul 4 4 16] at h2
  simp only [map_add, map_mul, map_ofNat, map_zero, exp_X, exp_mul 4 2 8, exp_mul 4 3 12,
    exp_mul 4 4 16, exp_one]
  dsimp only [PhiPS, PsiPS, XPS, YPS] at hy h1 h2 ⊢
  linear_combination PsiPS 4 * (thetaYPS ℤ + XPS 8 + X * YPS 4) * hy +
    2 * X * PsiPS 4 * h1 + X * PsiPS 12 * h2

/-- Dissection identity
$tG(4, 1, 1; 4N + 1) = Tp(1, 3, 1; N) + rtp(2, 3, 4; N) + 2\,Tg(3, 4, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq13 (N : ℕ) :
    tG 4 1 1 (4 * N + 1) = Tp 1 3 1 N + rtp 2 3 4 N + 2 * Tg 3 4 2 ((N : ℤ) - 1) := by
  have h := (coeff_dissect_four tg_four_one_one_ps N).2.1
  rw [coeff_tG _ _ _ (4 * N + 1), map_add, map_add, coeff_Tp _ _ _ N, coeff_rtp _ _ _ N,
    coeff_two_mul, coeff_X_Tg] at h
  push_cast at h; omega

/-- Vanishing identity $tG(4, 1, 1; 4N + 3) = 0$ for $N \in \mathbb{N}$. -/
theorem aathm71_eq14 (N : ℕ) : tG 4 1 1 (4 * N + 3) = 0 := by
  have h := (coeff_dissect_four tg_four_one_one_ps N).2.2.2
  rw [coeff_tG _ _ _ (4 * N + 3), map_zero] at h
  push_cast at h; omega

/-- Dissection identity
$2\,rtg(3, 4, 1; 4N) = rP(2, 1, 4; N) + tP(1, 1, 1; N) + 2\,tpg(4, 1, 2; N - 1)$
for $N \in \mathbb{N}$. -/
theorem aathm71_eq15 (N : ℕ) :
    2 * rtg 3 4 1 (4 * N) = rP 2 1 4 N + tP 1 1 1 N + 2 * tpg 4 1 2 ((N : ℤ) - 1) := by
  have hps : PhiPS 3 * PsiPS 4 * YPS 1 =
      expand 4 (NeZero.ne 4) (PsiPS 1 * XPS 1 * XPS 1) +
        X * expand 2 (NeZero.ne 2) (PsiPS 2 * YPS 1 * YPS 1) := by
    have h1 := expand_three_ramanujanPhi_mul_thetaYPS
    simp only [map_mul, exp_mul 2 2 4, exp_one]
    dsimp only [PhiPS, PsiPS, XPS, YPS] at h1 ⊢
    linear_combination PsiPS 4 * h1
  have h := (coeff_dissect_four_even hps N).1
  rw [coeff_rtg _ _ _ (4 * N)] at h
  have h2 : 2 * (PsiPS 1 * XPS 1 * XPS 1) =
      PhiPS 2 * XPS 1 * XPS 4 + PsiPS 1 * XPS 1 * XPS 1 +
        2 * (X * (PsiPS 4 * XPS 1 * YPS 2)) := by
    have hx := ramanujanPsi_mul_thetaXPS
    simp only [exp_one]
    dsimp only [PhiPS, PsiPS, XPS, YPS] at hx ⊢
    linear_combination thetaXPS ℤ * hx
  have hc := congrArg (coeff N) h2
  rw [coeff_two_mul, ← h, map_add, map_add, coeff_rP _ _ _ N, coeff_tP _ _ _ N,
    coeff_two_mul, coeff_X_tpg] at hc
  push_cast at hc; omega

/-- Combined dissection theorem for `Rt 1 1 2`, `Tg 3 3 1`, `rG 6 1 1`, `tP 6 1 1`,
`Rg 3 6 1`, `rpg 3 4 1`, `tpg 3 2 1`, `tG 4 1 1`, and `rtg 3 4 1`. -/
theorem aathm71 (N : ℕ) :
    Rt 1 1 2 (2 * N) = rP 1 1 2 N + 2 * rT 1 3 6 ((N : ℤ) - 1) ∧
      Tg 3 3 1 (2 * N + 1) = rtg 3 6 1 (2 * N + 1) ∧
      Rt 1 1 2 (2 * N + 1) = 2 * tpg 2 1 1 N + 2 * rT 3 2 3 N ∧
      rG 6 1 1 (2 * N) = rP 3 4 4 N + rG 3 2 2 ((N : ℤ) - 1) ∧
      (rG 6 1 1 (2 * N + 1) : ℤ) =
        2 * (tP 6 1 1 N : ℤ) - 4 * (Tg 6 6 1 ((N : ℤ) - 1) : ℤ) ∧
      tP 6 1 1 N = rpg 3 4 2 N + 2 * Tg 6 6 1 ((N : ℤ) - 1) ∧
      (Rg 3 6 1 (2 * N) : ℤ) =
        (P 1 1 2 N : ℤ) - 2 * (tpg 6 2 1 ((N : ℤ) - 1) : ℤ) ∧
      Rg 3 6 1 (2 * N + 1) = Pg 4 4 1 N + G 1 2 2 ((N : ℤ) - 1) ∧
      rpg 3 4 1 (4 * N) = rP 3 1 2 N + 2 * tpg 6 1 1 ((N : ℤ) - 1) ∧
      rpg 3 4 1 (2 * N + 1) = tpg 3 1 1 N ∧
      rpg 3 4 1 (4 * N + 2) = 0 ∧
      tpg 3 2 1 N = rtp 12 6 1 N + 2 * Tp 6 24 1 ((N : ℤ) - 3) ∧
      tpg 3 2 1 N = rtp 3 6 1 N ∧
      tG 4 1 1 (4 * N + 1) = Tp 1 3 1 N + rtp 2 3 4 N + 2 * Tg 3 4 2 ((N : ℤ) - 1) ∧
      tG 4 1 1 (4 * N + 3) = 0 ∧
      2 * rtg 3 4 1 (4 * N) = rP 2 1 4 N + tP 1 1 1 N + 2 * tpg 4 1 2 ((N : ℤ) - 1) :=
  ⟨aathm71_eq1 N, thm_1203_eq12 N, aathm71_eq2 N, aathm71_eq3 N, aathm71_eq4 N, aathm71_eq5 N,
    aathm71_eq6 N, aathm71_eq7 N, aathm71_eq8 N, aathm71_eq9 N, aathm71_eq10 N, aathm71_eq11 N,
    aathm71_eq12 N, aathm71_eq13 N, aathm71_eq14 N, aathm71_eq15 N⟩

end Papers.arxiv_2410_13555
