module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07285.Defs
import PaperLib.Analysis.SpecialFunctions.FoxH.Identities
import PaperLib.Analysis.SpecialFunctions.FoxH.GaussEuler

/-!
# $\alpha = 1$ Gauss-Multiplication Reduction and Closed-Form Exponential Solutions

Formalizes the $\alpha = 1$, $d \ne 2$ Gauss-multiplication reduction and
exponential Corollary (`main.tex:160-182`) of `arXiv:2405.07285v1`:
`expChoiceA`, reduction of `anomalousFoxHSol` to `anomalousExpSol` and `realAnomalousExpSol` for
$0 \le \Delta$, and unconditional regularity, $t \to 0^+$ decay, and classical / Riemann–Liouville
PDE verification across all discriminant signs.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2405_07285

/-! ### 1. Canonical Spatial Exponent `expChoiceA` and Characteristic Root Reduction -/

/-- Canonical spatial power exponent
$a = \frac{1}{2}\bigl(2d - \frac{B}{A} - 3 + \varepsilon \sqrt{(1 - B/A)^2 - 4C/A}\bigr)$
giving Gauss-multiplication reduction of `anomalousFoxHSol` at $\alpha = 1$. -/
noncomputable def expChoiceA (d A B C ε : ℝ) : ℝ :=
  (2 * d - B / A - 3 + ε * Real.sqrt (charDiscriminant A B C)) / 2

@[simp, grind =]
theorem expChoiceA_apply (d A B C ε : ℝ) :
    expChoiceA d A B C ε =
      (2 * d - B / A - 3 + ε * Real.sqrt (charDiscriminant A B C)) / 2 := by rfl

private lemma charSqrtDiscriminant_sq_aux (A B C : ℝ) :
    (charSqrtDiscriminant A B C) ^ 2 = (charDiscriminant A B C : ℂ) := by
  rw [charSqrtDiscriminant_def]; set D : ℂ := (charDiscriminant A B C : ℂ)
  by_cases hD : D = 0
  · simp [hD]
  · rw [Complex.cpow_def_of_ne_zero hD, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log D * (1 / 2 : ℂ)) = Complex.log D by push_cast; ring,
      Complex.exp_log hD]

private lemma charSqrtDiscriminant_of_nonneg_aux {A B C : ℝ} (hD : 0 ≤ charDiscriminant A B C) :
    charSqrtDiscriminant A B C = ((Real.sqrt (charDiscriminant A B C) : ℝ) : ℂ) := by
  rw [charSqrtDiscriminant_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow hD]; norm_num

private lemma neg_charRoot_div_expChoiceA {m : ℕ} {d A B C ε : ℝ} (hd : d ≠ 2)
    (hD : 0 ≤ charDiscriminant A B C) :
    (-charRootPlus 1 m d A B C (expChoiceA d A B C ε) / ((1 + (m : ℝ) : ℝ) : ℂ) =
      (((1 + (ε + 1) * Real.sqrt (charDiscriminant A B C) / (2 * (d - 2)) : ℝ) : ℂ))) ∧
    (-charRootMinus 1 m d A B C (expChoiceA d A B C ε) / ((1 + (m : ℝ) : ℝ) : ℂ) =
      (((1 + (ε - 1) * Real.sqrt (charDiscriminant A B C) / (2 * (d - 2)) : ℝ) : ℂ))) := by
  have h1m : (1 : ℂ) + (m : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + (m : ℝ)).ne'
  have hd2 : (d : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hd)
  refine ⟨?_, ?_⟩ <;> [rw [charRootPlus_def]; rw [charRootMinus_def]] <;>
    · rw [expChoiceA_apply, charSqrtDiscriminant_of_nonneg_aux hD]; push_cast
      rw [show (2 : ℂ) - d = -(d - 2) by ring]; field_simp [h1m, hd2]; ring

/-! ### 2. Gauss-Multiplication Reduction and Exponential Closed Form -/

private def shiftTwoPerm (m : ℕ) : Equiv.Perm (Fin (2 + m)) where
  toFun k := ⟨if k.1 < 2 then k.1 + m else k.1 - 2, by split_ifs <;> omega⟩
  invFun k := ⟨if k.1 < m then k.1 + 2 else k.1 - m, by split_ifs <;> omega⟩
  left_inv k := by ext; dsimp; split_ifs <;> omega
  right_inv k := by ext; dsimp; split_ifs <;> omega

private lemma rpow_one_add_nat {t : ℝ} (ht : 0 < t) (m : ℕ) : t ^ (1 + (m : ℝ)) = t ^ (1 + m) := by
  rw [Real.rpow_add ht, Real.rpow_one, Real.rpow_natCast, pow_add, pow_one]

/-- **Gauss-multiplication order reduction**: at $\alpha = 1$, $d \ne 2$,
$0 \le \Delta$, and $a = \mathrm{expChoiceA}\, d\, A\, B\, C\, \varepsilon$
($\varepsilon \in \{1, -1\}$), the Fox $H_{1, m+2}^{m+2, 0}$ kernel reduces via $r = m + 1$ to
$H_{0,1}^{1,0}$. -/
theorem foxH_alpha_one_expChoiceA_eq_foxH_zero_one
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2)
    (hD : 0 ≤ charDiscriminant A B C) (hε : ε = 1 ∨ ε = -1)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Complex.foxHAuto (2 + m) 0 1 (2 + m) (fun _ ↦ 1) (fun _ ↦ 1 + (m : ℝ))
        (eulerCauchyFoxHLowerB 1 m 2 (charRootPair 1 m d A B C (expChoiceA d A B C ε)))
        (fun _ ↦ 1)
        (((x ^ (2 - d) / (A * (d - 2) ^ 2 * (1 + (m : ℝ)) ^ m * t ^ (1 + (m : ℝ))) : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((m : ℂ) / 2) / ((Real.sqrt (1 + (m : ℝ)) : ℝ) : ℂ) *
        Complex.foxHAuto 1 0 0 1 Fin.elim0 Fin.elim0
          (fun _ ↦ (((d - 2 + ε * Real.sqrt (charDiscriminant A B C)) / (d - 2) : ℝ) : ℂ))
          (fun _ ↦ 1)
          ((((1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m)) : ℝ) : ℂ)) := by
  let b_rem : ℝ := (d - 2 + ε * Real.sqrt (charDiscriminant A B C)) / (d - 2)
  let z_H : ℝ := x ^ (2 - d) / (A * (d - 2) ^ 2 * (1 + (m : ℝ)) ^ m * t ^ (1 + (m : ℝ)))
  have h1m_pos : 0 < 1 + (m : ℝ) := by positivity
  have hd2_ne : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  have hz_pos : 0 < z_H := div_pos (Real.rpow_pos_of_pos hx _) (mul_pos (mul_pos
    (mul_pos hA (sq_pos_of_ne_zero hd2_ne)) (pow_pos h1m_pos _)) (Real.rpow_pos_of_pos ht _))
  let r : ℕ := 1 + m
  let b_rhs : Fin (r + 1) → ℂ :=
    Fin.append (fun j : Fin r ↦ ((j.1 + 1 : ℕ) : ℂ) / (r : ℂ)) (fun _ : Fin 1 ↦ (b_rem : ℂ))
  let β_rhs : Fin (r + 1) → ℝ := Fin.append (fun _ : Fin r ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  let a_rhs : Fin (0 + 1) → ℂ := Fin.snoc Fin.elim0 (1 : ℂ)
  let α_rhs : Fin (0 + 1) → ℝ := Fin.snoc Fin.elim0 (r : ℝ)
  have hq_eq : 2 + m = r + 1 := by dsimp [r]; omega
  have ha_lhs : a_rhs = fun _ : Fin 1 ↦ (1 : ℂ) := by ext i; fin_cases i; exact Fin.snoc_last _ _
  have hα_lhs : α_rhs = fun _ : Fin 1 ↦ 1 + (m : ℝ) := by
    ext i; fin_cases i; exact (Fin.snoc_last _ _).trans (by dsimp [r]; push_cast; rfl)
  have hβ_rhs : β_rhs = fun _ : Fin (r + 1) ↦ (1 : ℝ) :=
    funext (Fin.addCases (fun _ ↦ by simp [β_rhs]) (fun _ ↦ by simp [β_rhs]))
  let σ : Equiv.Perm (Fin (2 + m)) :=
    if ε = 1 then shiftTwoPerm m * Equiv.swap (0 : Fin (2 + m)) ⟨1, by omega⟩ else shiftTwoPerm m
  have hb_perm : (b_rhs ∘ Fin.cast hq_eq) ∘ σ =
      eulerCauchyFoxHLowerB 1 m 2 (charRootPair 1 m d A B C (expChoiceA d A B C ε)) := by
    have hb_lt (i : Fin (2 + m)) (hi : i.1 < r) :
        b_rhs (Fin.cast hq_eq i) = (((i.1 + 1 : ℕ) : ℝ) : ℂ) / ((1 + (m : ℝ) : ℝ) : ℂ) := by
      rw [show Fin.cast hq_eq i = Fin.castAdd 1 ⟨i.1, hi⟩ by ext; rfl]
      simp only [b_rhs, Fin.append_left, r]; push_cast; ring
    have hb_r (i : Fin (2 + m)) (hi : i.1 = r) : b_rhs (Fin.cast hq_eq i) = (b_rem : ℂ) := by
      rw [show Fin.cast hq_eq i = Fin.natAdd r (0 : Fin 1) by ext; change i.1 = r + 0; omega]
      simp only [b_rhs, Fin.append_right]
    have hb_m (i : Fin (2 + m)) (hi : i.1 = m) : b_rhs (Fin.cast hq_eq i) = 1 := by
      rw [hb_lt i (by rw [hi]; dsimp [r]; omega), hi,
        div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr h1m_pos.ne')]; push_cast; ring
    ext k; simp only [Function.comp_apply]
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1) with hk0 | hk1 | hk2
    · conv_rhs => rw [show k = Fin.castAdd m (0 : Fin 2) from Fin.ext hk0,
        eulerCauchyFoxHLowerB_def, Fin.append_left, charRootPair_zero,
        (neg_charRoot_div_expChoiceA hd hD).1]
      rcases hε with rfl | rfl
      · rw [hb_r _ (by simp [σ, show k = 0 from Fin.ext hk0, shiftTwoPerm, r, add_comm])]
        dsimp [b_rem]; congr 1; field_simp [hd2_ne]; ring
      · rw [hb_m _ (by simp [σ, show k = 0 from Fin.ext hk0, shiftTwoPerm,
          show (-1 : ℝ) ≠ 1 by norm_num])]; norm_num
    · conv_rhs => rw [show k = Fin.castAdd m (1 : Fin 2) from Fin.ext hk1,
        eulerCauchyFoxHLowerB_def, Fin.append_left, charRootPair_one,
        (neg_charRoot_div_expChoiceA hd hD).2]
      rcases hε with rfl | rfl
      · rw [hb_m _ (by simp [σ, show k = ⟨1, by omega⟩ from Fin.ext hk1, shiftTwoPerm])]; norm_num
      · rw [hb_r _ (by simp [σ, show k = ⟨1, by omega⟩ from Fin.ext hk1, shiftTwoPerm,
          show (-1 : ℝ) ≠ 1 by norm_num, r, add_comm])]
        dsimp [b_rem]; congr 1; field_simp [hd2_ne]; ring
    · conv_rhs => rw [show k = Fin.natAdd 2 ⟨k.1 - 2, by omega⟩ from
        Fin.ext (by change k.1 = 2 + (k.1 - 2); omega), eulerCauchyFoxHLowerB_def, Fin.append_right]
      have hσ : (σ k).1 = k.1 - 2 := by
        dsimp only [σ]; split_ifs
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ by rw [h] at hk2; simp at hk2) (fun h ↦ by rw [h] at hk2; simp at hk2)]
          dsimp [shiftTwoPerm]; split_ifs <;> omega
        · dsimp [shiftTwoPerm]; split_ifs <;> omega
      rw [hb_lt _ (by rw [hσ]; dsimp [r]; omega), hσ]
  have hcast := Complex.foxH_cast (by dsimp [r]; omega : 2 + m = 1 + r) (rfl : 0 = 0)
    (rfl : 0 + 1 = 0 + 1) hq_eq a_rhs α_rhs b_rhs β_rhs (z_H : ℂ)
  simp only [Fin.cast_refl, Function.comp_id] at hcast
  rw [← ha_lhs, ← hα_lhs, ← hb_perm, show (fun _ : Fin (2 + m) ↦ (1 : ℝ)) =
    (β_rhs ∘ Fin.cast hq_eq) ∘ σ by rw [hβ_rhs]; rfl]
  refine ((Complex.foxH_comp_perm (m := 2 + m) (l := 0) a_rhs α_rhs (b_rhs ∘ Fin.cast hq_eq)
    (β_rhs ∘ Fin.cast hq_eq) (σp := Equiv.refl _) (σq := σ) (fun _ ↦ Iff.rfl)
    (fun j ↦ ⟨fun _ ↦ j.isLt, fun _ ↦ (σ j).isLt⟩) (z_H : ℂ)).trans hcast).trans ?_
  have hω : 0 < Real.foxHOmega 1 0 0 1 Fin.elim0 (fun _ ↦ 1) := by
    rw [Real.foxHOmega_zero_left,
      show Finset.univ.filter (fun j : Fin 1 ↦ j.1 < 1) = {0} by ext j; fin_cases j; simp,
      show Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.1) = ∅ by ext j; fin_cases j; simp]; norm_num
  have hred := Complex.foxH_gauss_reduction_zero_left (m := 1) (p := 0) (q := 1) (r := r)
    (a := Fin.elim0) (α := Fin.elim0) (b := fun _ ↦ (b_rem : ℂ)) (β := fun _ ↦ (1 : ℝ))
    (fun i ↦ i.elim0) (fun _ ↦ one_pos) hω (by dsimp [r]; omega) hz_pos
  rw [show Complex.foxHAuto (1 + r) 0 (0 + 1) (r + 1) a_rhs α_rhs b_rhs β_rhs (z_H : ℂ) =
      _ from hred, show (((r : ℂ) - 1) / 2) = (m : ℂ) / 2 by dsimp [r]; push_cast; ring,
    show (r : ℝ) = 1 + (m : ℝ) by dsimp [r]; push_cast; ring]
  congr 2; refine congrArg ((↑) : ℝ → ℂ) ?_
  dsimp only [r, z_H]; rw [show (1 + (m : ℝ)) ^ (1 + m) = (1 + (m : ℝ)) * (1 + (m : ℝ)) ^ m by
    rw [add_comm 1 m, pow_succ'], rpow_one_add_nat ht m]; field_simp [h1m_pos.ne']

/-- **Exponential closed form of `anomalousFoxHSol` at $\alpha = 1$, $d \ne 2$
(`main.tex:160-182`)**: for `0 ≤ charDiscriminant A B C` and `ε ∈ {1, -1}`,
`a = expChoiceA d A B C ε` reduces `anomalousFoxHSol 1 m d A B C a c₁ x t` to `anomalousExpSol`. -/
theorem anomalousFoxHSol_alpha_one_eq_anomalousExpSol
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2)
    (hD : 0 ≤ charDiscriminant A B C) (hε : ε = 1 ∨ ε = -1)
    (c₁ : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁ x t =
      anomalousExpSol m d A B C ε
        (c₁ * (((2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (1 + (m : ℝ)) *
          ((1 + (m : ℝ)) / (A * (d - 2) ^ 2)) ^
            ((d - 2 + ε * Real.sqrt (charDiscriminant A B C)) / (d - 2)) : ℝ) : ℂ)) x t := by
  let S : ℝ := Real.sqrt (charDiscriminant A B C)
  let b_rem : ℝ := (d - 2 + ε * S) / (d - 2)
  let W : ℝ := (1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m))
  let C₀ : ℝ := (1 + (m : ℝ)) / (A * (d - 2) ^ 2)
  have h1m_pos : 0 < 1 + (m : ℝ) := by positivity
  have hd2_ne : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  have hW_pos : 0 < W := div_pos (mul_pos h1m_pos (Real.rpow_pos_of_pos hx _))
    (mul_pos (mul_pos hA (sq_pos_of_ne_zero hd2_ne)) (pow_pos ht _))
  rw [anomalousFoxHSol_def, foxH_alpha_one_expChoiceA_eq_foxH_zero_one m hA hd hD hε hx ht,
    Complex.foxH_zero_one_ofReal_eq b_rem hW_pos]
  have hWb : W ^ b_rem = C₀ ^ b_rem * x ^ ((2 - d) * b_rem) * t ^ (-(1 + (m : ℝ)) * b_rem) := by
    have hC₀ : 0 ≤ C₀ := (div_pos h1m_pos (mul_pos hA (sq_pos_of_ne_zero hd2_ne))).le
    have hxt : 0 ≤ x ^ (2 - d) * t ^ (-(1 + (m : ℝ))) :=
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg ht.le _)
    rw [show W = C₀ * (x ^ (2 - d) * t ^ (-(1 + (m : ℝ)))) by
        dsimp only [W, C₀]; rw [Real.rpow_neg ht.le, rpow_one_add_nat ht m]
        field_simp [hA.ne', hd2_ne, ht.ne'], Real.mul_rpow hC₀ hxt,
      Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul ht.le]; ring
  have hreal : ((2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (1 + (m : ℝ))) *
        (x ^ expChoiceA d A B C ε * (W ^ b_rem * Real.exp (-W))) =
      realAnomalousExpSol m d A B C ε
        ((2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (1 + (m : ℝ)) * C₀ ^ b_rem) x t := by
    rw [hWb, show x ^ expChoiceA d A B C ε * (C₀ ^ b_rem * x ^ ((2 - d) * b_rem) *
        t ^ (-(1 + (m : ℝ)) * b_rem) * Real.exp (-W)) = C₀ ^ b_rem *
        (x ^ expChoiceA d A B C ε * x ^ ((2 - d) * b_rem)) * t ^ (-(1 + (m : ℝ)) * b_rem) *
        Real.exp (-W) by ring, ← Real.rpow_add hx,
      show expChoiceA d A B C ε + (2 - d) * b_rem = -(1 / 2 : ℝ) * (B / A - 1 + ε * S) by
        rw [expChoiceA_apply]; dsimp only [b_rem, S]; field_simp [hd2_ne]; ring,
      show -(1 + (m : ℝ)) * b_rem = -((1 + (m : ℝ)) / (d - 2)) * (d - 2 + ε * S) by
        dsimp [b_rem]; ring, realAnomalousExpSol_def]; dsimp only [S, C₀, b_rem, W]; ring
  rw [show ((2 * Real.pi : ℝ) : ℂ) ^ ((m : ℂ) / 2) = (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ)
      by rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl, ← Complex.ofReal_div,
    mul_assoc c₁, mul_left_comm ((x ^ expChoiceA d A B C ε : ℝ) : ℂ), ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, hreal, ofReal_realAnomalousExpSol m d A B C ε _ hD hx ht]
  simp only [anomalousExpSol_def]; ring

/-- Imaginary-part vanishing of `anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) (c₁ : ℂ)` on
$(0, \infty)^2$ when $0 \le \mathrm{charDiscriminant}\, A\, B\, C$. -/
theorem im_anomalousFoxHSol_alpha_one_eq_zero
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c₁ : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) (c₁ : ℂ) x t).im = 0 := by
  rw [anomalousFoxHSol_alpha_one_eq_anomalousExpSol m hA hd hD hε (c₁ : ℂ) hx ht,
    ← Complex.ofReal_mul, ← ofReal_realAnomalousExpSol m d A B C ε _ hD hx ht, Complex.ofReal_im]

/-- Real closed form of `anomalousFoxHSol` at $\alpha = 1$, $d \ne 2$ for real $c_1$ and
$0 \le \mathrm{charDiscriminant}\, A\, B\, C$. -/
theorem realAnomalousExpSol_eq_re_anomalousFoxHSol
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c₁ : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    realAnomalousExpSol m d A B C ε
        (c₁ * ((2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (1 + (m : ℝ)) *
          ((1 + (m : ℝ)) / (A * (d - 2) ^ 2)) ^
            ((d - 2 + ε * Real.sqrt (charDiscriminant A B C)) / (d - 2)))) x t =
      (anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) (c₁ : ℂ) x t).re := by
  rw [anomalousFoxHSol_alpha_one_eq_anomalousExpSol m hA hd hD hε (c₁ : ℂ) hx ht,
    ← Complex.ofReal_mul, ← ofReal_realAnomalousExpSol m d A B C ε _ hD hx ht, Complex.ofReal_re]

/-! ### 3. Unconditional Regularity, Differentiation, and Classical/RL PDE Verification -/

private noncomputable def expPowX (A B C ε : ℝ) : ℂ :=
  -((1 : ℂ) / 2) * (((B / A - 1 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)

private noncomputable def expPowT (m : ℕ) (d A B C ε : ℝ) : ℂ :=
  -(((1 + (m : ℝ)) / (d - 2) : ℝ) : ℂ) * (((d - 2 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)

private lemma expPowX_quad {A B C ε : ℝ} (hA : 0 < A) (hε : ε = 1 ∨ ε = -1) :
    (A : ℂ) * ((expPowX A B C ε) ^ 2 - expPowX A B C ε) + (B : ℂ) * expPowX A B C ε +
      (C : ℂ) = 0 := by
  have hε_sq : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [show (A : ℂ) * ((expPowX A B C ε) ^ 2 - expPowX A B C ε) + (B : ℂ) * expPowX A B C ε +
      (C : ℂ) = (A : ℂ) / 4 * ((2 * expPowX A B C ε + ((B / A - 1 : ℝ) : ℂ)) ^ 2 -
        (((1 - B / A : ℝ) : ℂ) ^ 2 - 4 * (C : ℂ) / (A : ℂ))) by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hA.ne']; ring,
    show 2 * expPowX A B C ε + ((B / A - 1 : ℝ) : ℂ) =
      -((ε : ℂ) * charSqrtDiscriminant A B C) by dsimp only [expPowX]; ring,
    neg_sq, mul_pow, hε_sq, one_mul, charSqrtDiscriminant_sq_aux, charDiscriminant_apply]
  push_cast; ring

private lemma expPowT_eq_mul_expPowX {m : ℕ} {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) :
    (((1 + (m : ℝ)) / (A * (d - 2) ^ 2) : ℝ) : ℂ) *
        ((A : ℂ) * (-((d - 2 : ℝ) : ℂ) ^ 2 +
          2 * ((d - 2 : ℝ) : ℂ) * expPowX A B C ε - ((d - 2 : ℝ) : ℂ)) +
          (B : ℂ) * ((d - 2 : ℝ) : ℂ)) = expPowT m d A B C ε := by
  have hd2 : (d : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hd)
  dsimp only [expPowX, expPowT]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hA.ne', hd2]; ring

private noncomputable def expArg (m : ℕ) (d A t y : ℝ) : ℝ :=
  (1 + (m : ℝ)) * y ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m))

private lemma hasDerivAt_ofReal_cpow_const {z : ℝ} (hz : 0 < z) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) ((z : ℂ) ^ w * (w / (z : ℂ))) z := by
  refine (((hasDerivAt_id (z : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hz)).comp_ofReal
    ).congr_deriv ?_
  rw [id_eq, mul_one, sub_eq_add_neg,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz.ne'), Complex.cpow_neg_one]; ring

private lemma hasDerivAt_neg_expArg_x (m : ℕ) (d A t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ -((expArg m d A t y : ℝ) : ℂ))
      (((d - 2 : ℝ) : ℂ) * ((expArg m d A t x : ℝ) : ℂ) / (x : ℂ)) x := by
  let K : ℝ := (1 + (m : ℝ)) / (A * (d - 2) ^ 2 * t ^ (1 + m))
  have hr : HasDerivAt (fun y : ℝ ↦ K * y ^ (2 - d)) ((-((d - 2) * (K * x ^ (2 - d)))) / x) x := by
    refine (((hasDerivAt_id' x).rpow_const (p := 2 - d) (Or.inl hx.ne')).const_mul K).congr_deriv ?_
    rw [one_mul, eq_div_iff hx.ne']
    have hmul : x ^ (2 - d - 1) * x = x ^ (2 - d) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, sub_add_cancel]
    linear_combination K * (2 - d) * hmul
  refine (hr.neg.ofReal_comp.congr_of_eventuallyEq (.of_forall fun y ↦ by
    dsimp [expArg, K]; rw [Complex.ofReal_neg]; ring_nf)).congr_deriv ?_
  dsimp [expArg, K]; push_cast; ring

private lemma contDiffAt_cexp_ofReal (f : ℝ → ℝ) {z : ℝ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun s ↦ Complex.exp ((f s : ℝ) : ℂ)) z :=
  ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp z
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z hf)

private lemma contDiffAt_ofReal_cpow_const {z : ℝ} (hz : 0 < z) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ w) z := by
  have hev : (fun t : ℝ ↦ (t : ℂ) ^ w) =ᶠ[𝓝 z]
      fun t : ℝ ↦ Complex.exp (((Real.log t : ℝ) : ℂ) * w) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'),
      ← Complex.ofReal_log (mem_Ioi.mp ht).le]
  exact (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contDiffAt.comp z
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (Real.contDiffAt_log.mpr hz.ne')).mul
      contDiffAt_const)).congr_of_eventuallyEq hev

/-- Smoothness of `y ↦ anomalousExpSol m d A B C ε c y t` on $(0, \infty)$. -/
theorem contDiffOn_x_anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousExpSol m d A B C ε c y t) (Set.Ioi 0) := fun y hy ↦ by
  have hy_pos : 0 < y := mem_Ioi.mp hy
  have hexp := contDiffAt_cexp_ofReal
    (fun s : ℝ ↦ -((1 + (m : ℝ)) * s ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m))))
    (((contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hy_pos.ne')).div_const _).neg)
  exact ((((contDiffAt_const (c := c)).mul (contDiffAt_ofReal_cpow_const hy_pos
    (expPowX A B C ε))).mul (contDiffAt_const (c := (t : ℂ) ^ expPowT m d A B C ε))).mul
    hexp |>.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [anomalousExpSol_def, expPowX, expPowT])).contDiffWithinAt

/-- Smoothness of `s ↦ anomalousExpSol m d A B C ε c x s` on $(0, \infty)$. -/
theorem contDiffOn_t_anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ) (x : ℝ) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousExpSol m d A B C ε c x s) (Set.Ioi 0) := fun s hs ↦ by
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hexp := contDiffAt_cexp_ofReal
    (fun u : ℝ ↦ -(((1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2)) * (u ^ (1 + m))⁻¹))
    (contDiffAt_const.mul ((contDiffAt_id.pow (1 + m)).inv (pow_ne_zero _ hs_pos.ne'))).neg
  refine (((contDiffAt_const (c := c * (x : ℂ) ^ expPowX A B C ε)).mul
    (contDiffAt_ofReal_cpow_const hs_pos (expPowT m d A B C ε))).mul
    hexp |>.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).contDiffWithinAt
  rw [anomalousExpSol_def]; refine congrArg (_ * ·) (congrArg Complex.exp ?_)
  rw [Complex.ofReal_neg]; congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit first spatial derivative of `anomalousExpSol` on $(0, \infty)$. -/
theorem hasDerivAt_x_anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ)
    {x : ℝ} (t : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y ↦ anomalousExpSol m d A B C ε c y t)
      (anomalousExpSol m d A B C ε c x t *
        ((-((1 : ℂ) / 2) * (((B / A - 1 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C) +
          ((d - 2 : ℝ) : ℂ) * ((((1 + (m : ℝ)) * x ^ (2 - d) /
            (A * (d - 2) ^ 2 * t ^ (1 + m)) : ℝ) : ℂ))) / (x : ℂ))) x := by
  have hprod := (((hasDerivAt_ofReal_cpow_const hx (expPowX A B C ε)).const_mul c).mul_const
    ((t : ℂ) ^ expPowT m d A B C ε)).mul (hasDerivAt_neg_expArg_x m d A t hx).cexp
  refine (hprod.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [Pi.mul_apply, anomalousExpSol_def]; dsimp only [expPowX, expPowT, expArg]
  · rw [anomalousExpSol_def]; dsimp only [expPowX, expPowT, expArg]; ring

private lemma hasDerivAt_deriv_x_anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ)
    {x : ℝ} (t : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (fun y ↦ anomalousExpSol m d A B C ε c y t))
      (anomalousExpSol m d A B C ε c x t *
        (((expPowX A B C ε + ((d - 2 : ℝ) : ℂ) * ((expArg m d A t x : ℝ) : ℂ)) ^ 2 -
          (expPowX A B C ε + ((d - 2 : ℝ) : ℂ) * ((expArg m d A t x : ℝ) : ℂ)) -
          ((d - 2 : ℝ) : ℂ) ^ 2 * ((expArg m d A t x : ℝ) : ℂ)) / (x : ℂ) ^ 2)) x := by
  let R : ℝ → ℂ := fun y ↦ expPowX A B C ε + ((d - 2 : ℝ) : ℂ) * ((expArg m d A t y : ℝ) : ℂ)
  have hev : deriv (fun y ↦ anomalousExpSol m d A B C ε c y t) =ᶠ[𝓝 x]
      fun y ↦ anomalousExpSol m d A B C ε c y t * (R y * (y : ℂ)⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [(hasDerivAt_x_anomalousExpSol m d A B C ε c t (mem_Ioi.mp hy)).deriv]
    dsimp only [R, expPowX, expArg]; rw [div_eq_mul_inv]
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hR_d : HasDerivAt R (-((d - 2 : ℝ) : ℂ) ^ 2 * ((expArg m d A t x : ℝ) : ℂ) / (x : ℂ)) x :=
    (((hasDerivAt_neg_expArg_x m d A t hx).neg.const_mul ((d - 2 : ℝ) : ℂ)).const_add _
      |>.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [R]; rw [neg_neg])).congr_deriv
      (by ring)
  have hinv_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ)⁻¹) (-1 / (x : ℂ) ^ 2) x := by
    simpa [Function.comp_def] using ((hasDerivAt_id (x : ℂ)).inv hx_ne).comp_ofReal
  refine (((hasDerivAt_x_anomalousExpSol m d A B C ε c t hx).mul
    (hR_d.mul hinv_d)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Pi.mul_apply]; dsimp only [R, expPowX, expArg]; field_simp [hx_ne]; ring

/-- Explicit evaluation of `anomalousSpatialOp` on `anomalousExpSol` multiplied by `t ^ m`,
valid unconditionally for $A > 0$, $B, C \in \mathbb{R}$, $d \ne 2$, $\varepsilon \in \{1, -1\}$,
$c \in \mathbb{C}$, and $(x, t) \in (0, \infty)^2$. -/
theorem anomalousSpatialOp_anomalousExpSol
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hε : ε = 1 ∨ ε = -1)
    (c : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C (anomalousExpSol m d A B C ε c) x t =
      anomalousExpSol m d A B C ε c x t *
        ((-(((1 + (m : ℝ)) / (d - 2) : ℝ) : ℂ) *
            (((d - 2 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) / (t : ℂ) +
          ((((1 + (m : ℝ)) ^ 2 * x ^ (2 - d) /
            (A * (d - 2) ^ 2 * t ^ (m + 2)) : ℝ) : ℂ))) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd2_ne : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  let C₀ : ℝ := (1 + (m : ℝ)) / (A * (d - 2) ^ 2)
  let U : ℝ := x ^ (2 - d) / t ^ (1 + m); let W : ℝ := expArg m d A t x
  let p : ℂ := expPowX A B C ε; let R : ℂ := p + ((d - 2 : ℝ) : ℂ) * (W : ℂ)
  have hW_def : W = C₀ * U := by dsimp [W, expArg, C₀, U]; rw [div_mul_div_comm]
  have hder1 : deriv (fun y ↦ anomalousExpSol m d A B C ε c y t) x =
      anomalousExpSol m d A B C ε c x t * (R / (x : ℂ)) := by
    simpa [R, p, W, expPowX, expArg] using (hasDerivAt_x_anomalousExpSol m d A B C ε c t hx).deriv
  have hder2 : iteratedDeriv 2 (fun y ↦ anomalousExpSol m d A B C ε c y t) x =
      anomalousExpSol m d A B C ε c x t *
        ((R ^ 2 - R - ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ)) / (x : ℂ) ^ 2) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      (hasDerivAt_deriv_x_anomalousExpSol m d A B C ε c t hx).deriv]
  have hsp : anomalousSpatialOp d A B C (anomalousExpSol m d A B C ε c) x t =
      anomalousExpSol m d A B C ε c x t * ((x ^ (d - 2) : ℝ) : ℂ) *
        ((A : ℂ) * (R ^ 2 - R - ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ)) + (B : ℂ) * R + (C : ℂ)) := by
    have hx_d : x ^ d = x ^ (d - 2) * x ^ 2 := by
      rw [← Real.rpow_two x, ← Real.rpow_add hx, sub_add_cancel]
    have hx_d1 : x ^ (d - 1) = x ^ (d - 2) * x := by
      conv_rhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, show d - 2 + 1 = d - 1 by ring]
    rw [anomalousSpatialOp_apply, hder2, hder1, hx_d, hx_d1]; push_cast; field_simp [hx_ne]
  let L_c : ℂ := (A : ℂ) * (-((d - 2 : ℝ) : ℂ) ^ 2 + 2 * ((d - 2 : ℝ) : ℂ) * p -
    ((d - 2 : ℝ) : ℂ)) + (B : ℂ) * ((d - 2 : ℝ) : ℂ)
  have hxtU : t ^ m * (x ^ (d - 2) * U) = t⁻¹ := by
    rw [show t ^ m * (x ^ (d - 2) * U) = (x ^ (d - 2) * x ^ (2 - d)) * (t ^ m / t ^ (1 + m)) by
      dsimp only [U]; ring, ← Real.rpow_add hx, show d - 2 + (2 - d) = 0 by ring, Real.rpow_zero,
      one_mul, add_comm 1 m, pow_succ]; field_simp [ht.ne']
  have hlin : ((t ^ m : ℝ) : ℂ) * (((x ^ (d - 2) : ℝ) : ℂ) * (L_c * (W : ℂ))) =
      expPowT m d A B C ε / (t : ℂ) := by
    rw [hW_def, Complex.ofReal_mul, show ((t ^ m : ℝ) : ℂ) * (((x ^ (d - 2) : ℝ) : ℂ) *
        (L_c * ((C₀ : ℂ) * (U : ℂ)))) = ((C₀ : ℂ) * L_c) *
        (((t ^ m * (x ^ (d - 2) * U) : ℝ) : ℂ)) by push_cast; ring,
      hxtU, Complex.ofReal_inv, ← div_eq_mul_inv]
    congr 1; exact expPowT_eq_mul_expPowX hA hd
  have hquad : ((t ^ m : ℝ) : ℂ) * (((x ^ (d - 2) : ℝ) : ℂ) *
        ((A : ℂ) * ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ) ^ 2)) =
      (((1 + (m : ℝ)) ^ 2 * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (m + 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    rw [show t ^ m * (x ^ (d - 2) * (A * (d - 2) ^ 2 * W ^ 2)) =
        (A * (d - 2) ^ 2 * C₀ ^ 2) * (t ^ m * (x ^ (d - 2) * U)) * U by rw [hW_def]; ring,
      hxtU]; dsimp only [C₀, U]; rw [show t ^ (m + 2) = t * t ^ (1 + m) by
      rw [show m + 2 = 1 + (1 + m) by omega, pow_add, pow_one]]; field_simp [hA.ne', hd2_ne, ht.ne']
  rw [hsp, show (A : ℂ) * (R ^ 2 - R - ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ)) + (B : ℂ) * R +
      (C : ℂ) = ((A : ℂ) * (p ^ 2 - p) + (B : ℂ) * p + (C : ℂ)) + L_c * (W : ℂ) +
      (A : ℂ) * ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ) ^ 2 by dsimp only [R, L_c]; ring,
    expPowX_quad hA hε, zero_add,
    show ((t ^ m : ℝ) : ℂ) * (anomalousExpSol m d A B C ε c x t * ((x ^ (d - 2) : ℝ) : ℂ) *
      (L_c * (W : ℂ) + (A : ℂ) * ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ) ^ 2)) =
    anomalousExpSol m d A B C ε c x t * (((t ^ m : ℝ) : ℂ) * (((x ^ (d - 2) : ℝ) : ℂ) *
      (L_c * (W : ℂ))) + ((t ^ m : ℝ) : ℂ) * (((x ^ (d - 2) : ℝ) : ℂ) *
      ((A : ℂ) * ((d - 2 : ℝ) : ℂ) ^ 2 * (W : ℂ) ^ 2))) by ring, hlin, hquad]; rfl

/-- Explicit temporal derivative of `anomalousExpSol` on $(0, \infty)$. -/
theorem hasDerivAt_t_anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ anomalousExpSol m d A B C ε c x s)
      (anomalousExpSol m d A B C ε c x t *
        ((-(((1 + (m : ℝ)) / (d - 2) : ℝ) : ℂ) *
            (((d - 2 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) / (t : ℂ) +
          ((((1 + (m : ℝ)) ^ 2 * x ^ (2 - d) /
            (A * (d - 2) ^ 2 * t ^ (m + 2)) : ℝ) : ℂ)))) t := by
  let C_W : ℝ := (1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2)
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 + m)) (((1 + m : ℕ) : ℝ) * t ^ m) t := by
    simpa only [show 1 + m - 1 = m by omega] using hasDerivAt_pow (1 + m) t
  have hW_d : HasDerivAt (fun s : ℝ ↦ -((expArg m d A s x : ℝ) : ℂ))
      ((((1 + (m : ℝ)) ^ 2 * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (m + 2)) : ℝ) : ℂ)) t := by
    refine (((hpow.inv (pow_ne_zero _ ht.ne')).const_mul C_W).neg.ofReal_comp.congr_of_eventuallyEq
      (.of_forall fun s ↦ by
        dsimp [expArg, C_W]; rw [Complex.ofReal_neg, ← div_eq_mul_inv, div_div])).congr_deriv ?_
    congr 1; dsimp only [C_W]
    rw [show ((1 + m : ℕ) : ℝ) = 1 + (m : ℝ) by push_cast; ring,
      show t ^ (1 + m) = t ^ m * t by rw [add_comm 1 m, pow_succ],
      show t ^ (m + 2) = t ^ m * t ^ 2 by rw [pow_add]]; field_simp [ht.ne']
  have hprod := ((hasDerivAt_ofReal_cpow_const ht (expPowT m d A B C ε)).const_mul
    (c * (x : ℂ) ^ expPowX A B C ε)).mul hW_d.cexp
  refine (hprod.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [Pi.mul_apply, anomalousExpSol_def]; dsimp only [expPowX, expPowT, expArg]
  · rw [anomalousExpSol_def]; dsimp only [expPowX, expPowT, expArg]; ring

/-- **Unconditional classical PDE verification for `anomalousExpSol`** on $(0, \infty)^2$ across
all discriminant signs. -/
theorem anomalousExpSol_solves_classical_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hε : ε = 1 ∨ ε = -1)
    (c : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s ↦ anomalousExpSol m d A B C ε c x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C (anomalousExpSol m d A B C ε c) x t := by
  rw [(hasDerivAt_t_anomalousExpSol m d A B C ε c x ht).deriv,
    anomalousSpatialOp_anomalousExpSol m hA hd hε c hx ht]

/-- Exponential vanishing of `s ↦ anomalousExpSol m d A B C ε c x s` as $s \to 0^+$. -/
theorem tendsto_anomalousExpSol_nhdsWithin_zero
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (c : ℂ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun s : ℝ ↦ anomalousExpSol m d A B C ε c x s) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C₀ : ℝ := ‖c * (x : ℂ) ^ expPowX A B C ε‖; let r : ℝ := (expPowT m d A B C ε).re
  let K : ℝ := (1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2)
  have h1m_pos : 0 < 1 + (m : ℝ) := by positivity
  have hK_pos : 0 < K := div_pos (mul_pos h1m_pos (Real.rpow_pos_of_pos hx _))
    (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hd)))
  let u : ℝ → ℝ := fun s ↦ K / s ^ (1 + m)
  have hu_lim : Filter.Tendsto u (𝓝[>] 0) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [zero_pow (by omega : 1 + m ≠ 0)] using
        ((continuous_pow (1 + m)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ pow_pos (mem_Ioi.mp hs) _⟩)).const_mul_atTop
      hK_pos).congr' (.of_forall fun s ↦ by dsimp [u]; rw [div_eq_mul_inv])
  let N : ℕ := Nat.ceil (max 0 (-r / (1 + (m : ℝ))))
  let M : ℝ := C₀ * K ^ (r / (1 + (m : ℝ)))
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [Function.comp_def] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hu_lim).const_mul M)
  filter_upwards [self_mem_nhdsWithin, hu_lim.eventually_ge_atTop (1 : ℝ)] with s hs hu1
  have hs_pos : 0 < s := mem_Ioi.mp hs; have hu_pos : 0 < u s := div_pos hK_pos (pow_pos hs_pos _)
  have hnorm_eq : ‖anomalousExpSol m d A B C ε c x s‖ = C₀ * s ^ r * Real.exp (-(u s)) := by
    simp only [anomalousExpSol_def, expPowX, expPowT, C₀, r]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re]; dsimp only [u, K]; rw [div_div]
  have hs_eq : s ^ r = K ^ (r / (1 + (m : ℝ))) * (u s) ^ (-r / (1 + (m : ℝ))) := by
    have hku : K / u s = s ^ (1 + (m : ℝ)) := by
      dsimp only [u]; rw [rpow_one_add_nat hs_pos m]; field_simp [hK_pos.ne']
    conv_lhs => rw [show s = (K / u s) ^ (1 / (1 + (m : ℝ))) by
      rw [hku, ← Real.rpow_mul hs_pos.le, mul_one_div_cancel h1m_pos.ne', Real.rpow_one]]
    rw [← Real.rpow_mul (div_pos hK_pos hu_pos).le, Real.div_rpow hK_pos.le hu_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hu_pos.le, one_div_mul_eq_div, neg_div]
  rw [hnorm_eq, hs_eq, show C₀ * (K ^ (r / (1 + (m : ℝ))) * (u s) ^ (-r / (1 + (m : ℝ)))) *
    Real.exp (-(u s)) = M * ((u s) ^ (-r / (1 + (m : ℝ))) * Real.exp (-(u s))) by dsimp [M]; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 ((le_max_right 0 _).trans (Nat.le_ceil _)))
    (Real.exp_pos _).le) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hK_pos.le _))

private lemma riemannLiouvilleDerivOrder_two_one_eq_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_lim : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder 2 1 0 f t = deriv f t := by
  let g : ℝ → E := fun s ↦ if 0 < s then f s else 0
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun s hs ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
    · rw [show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) from by
          ext u; simp [le_iff_eq_or_lt, eq_comm],
        continuousWithinAt_insert_self, ContinuousWithinAt, show g 0 = 0 by simp [g]]
      exact hf_lim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ by simp [g, mem_Ioi.mp hu])
    · exact ((hf_cont.continuousAt (Ioi_mem_nhds hs_pos)).congr (by
        filter_upwards [Ioi_mem_nhds hs_pos] with u hu; simp [g, mem_Ioi.mp hu])).continuousWithinAt
  have hg_Icc : ContinuousOn g (Set.Icc 0 (t + 1)) := hg_cont.mono Icc_subset_Ici_self
  have hev : deriv (MeasureTheory.riemannLiouvilleIntegral 1 0 f) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht (lt_add_one t)] with y hy
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hg_Icc.mono (by
        rw [uIcc_of_le hy.1.le]; exact Icc_subset_Icc_right hy.2.le)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_Icc.mono Ioo_subset_Icc_self) y hy)
      (hg_Icc.continuousAt (Icc_mem_nhds hy.1 hy.2))
    refine ((hd.congr_deriv (by simp [g, hy.1])).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with u hu
    rw [MeasureTheory.riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hu.1.le,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [g, hs.1]
  rw [MeasureTheory.riemannLiouvilleDerivOrder_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]

/-- Coincidence of `riemannLiouvilleDerivOrder 2 1 0` with `deriv` for `anomalousExpSol`. -/
theorem riemannLiouvilleDerivOrder_two_one_anomalousExpSol
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (c : ℂ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder 2 1 0
        (fun s ↦ anomalousExpSol m d A B C ε c x s) t =
      deriv (fun s ↦ anomalousExpSol m d A B C ε c x s) t :=
  riemannLiouvilleDerivOrder_two_one_eq_deriv
    (contDiffOn_t_anomalousExpSol m d A B C ε c x).continuousOn
    (tendsto_anomalousExpSol_nhdsWithin_zero m hA hd c hx) ht

/-- **Unconditional Riemann–Liouville PDE verification at $\alpha = 1$**:
`anomalousExpSol` satisfies $D_{0^+}^{2, 1} u = t^m \mathcal{L}_x u$ across all discriminant
signs. -/
theorem anomalousExpSol_solves_rl_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hε : ε = 1 ∨ ε = -1)
    (c : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (fun s ↦ anomalousExpSol m d A B C ε c x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C (anomalousExpSol m d A B C ε c) x t := by
  rw [show ⌊(1 : ℝ)⌋₊ + 1 = 2 by norm_num,
    riemannLiouvilleDerivOrder_two_one_anomalousExpSol m hA hd c hx ht,
    anomalousExpSol_solves_classical_pde m hA hd hε c hx ht]

/-! ### 4. Real-Part, `realAnomalousExpSol`, and `anomalousFoxHSol` PDE Corollaries -/

private lemma deriv_re_eq_re_deriv {f : ℝ → ℂ} {x : ℝ} {d : ℂ} (h : HasDerivAt f d x) :
    deriv (fun y ↦ (f y).re) x = (deriv f x).re := by
  rw [h.deriv]; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).deriv

private lemma re_anomalousSpatialOp_anomalousExpSol
    (m : ℕ) (d A B C ε : ℝ) (c : ℂ) {x t : ℝ} (hx : 0 < x) :
    (anomalousSpatialOp d A B C (anomalousExpSol m d A B C ε c) x t).re =
      realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousExpSol m d A B C ε c y s).re) x t := by
  have hev : deriv (fun y ↦ (anomalousExpSol m d A B C ε c y t).re) =ᶠ[𝓝 x]
      fun y ↦ (deriv (fun z ↦ anomalousExpSol m d A B C ε c z t) y).re :=
    Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦
      deriv_re_eq_re_deriv (hasDerivAt_x_anomalousExpSol m d A B C ε c t (mem_Ioi.mp hy))
  rw [anomalousSpatialOp_apply, realAnomalousSpatialOp_apply,
    deriv_re_eq_re_deriv (hasDerivAt_x_anomalousExpSol m d A B C ε c t hx),
    iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq,
    deriv_re_eq_re_deriv (hasDerivAt_deriv_x_anomalousExpSol m d A B C ε c t hx)]
  simp [Complex.mul_re]

/-- **Unconditional real-part classical PDE verification**: across all discriminant signs,
`fun y s ↦ (anomalousExpSol m d A B C ε c y s).re` solves the real classical PDE on
$(0, \infty)^2$. -/
theorem re_anomalousExpSol_solves_classical_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hε : ε = 1 ∨ ε = -1)
    (c : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s ↦ (anomalousExpSol m d A B C ε c x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousExpSol m d A B C ε c y s).re) x t := by
  rw [deriv_re_eq_re_deriv (hasDerivAt_t_anomalousExpSol m d A B C ε c x ht),
    anomalousExpSol_solves_classical_pde m hA hd hε c hx ht,
    ← re_anomalousSpatialOp_anomalousExpSol m d A B C ε c hx,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Unconditional real-part Riemann–Liouville PDE verification at $\alpha = 1$**:
`fun y s ↦ (anomalousExpSol m d A B C ε c y s).re` satisfies the real Riemann–Liouville PDE
across all discriminant signs. -/
theorem re_anomalousExpSol_solves_rl_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hε : ε = 1 ∨ ε = -1)
    (c : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (fun s ↦ (anomalousExpSol m d A B C ε c x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousExpSol m d A B C ε c y s).re) x t := by
  rw [show ⌊(1 : ℝ)⌋₊ + 1 = 2 by norm_num,
    riemannLiouvilleDerivOrder_two_one_eq_deriv
      (f := fun s ↦ (anomalousExpSol m d A B C ε c x s).re)
      (Complex.continuous_re.comp_continuousOn
        (contDiffOn_t_anomalousExpSol m d A B C ε c x).continuousOn)
      (Complex.zero_re ▸ (Complex.continuous_re.continuousAt (x := 0)).tendsto.comp
        (tendsto_anomalousExpSol_nhdsWithin_zero m hA hd c hx)) ht,
    re_anomalousExpSol_solves_classical_pde m hA hd hε c hx ht]

private lemma pde_derivs_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → ℝ → E} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    deriv (fun s ↦ u x s) t = deriv (fun s ↦ v x s) t ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ u x s) t =
        MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ v x s) t ∧
      deriv (fun y ↦ u y t) x = deriv (fun y ↦ v y t) x ∧
      iteratedDeriv 2 (fun y ↦ u y t) x = iteratedDeriv 2 (fun y ↦ v y t) x := by
  have hev_t : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ v x s :=
    Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ huv x s hx (mem_Ioi.mp hs)
  have hev_x : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ v y t :=
    Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ huv y t (mem_Ioi.mp hy) ht
  exact ⟨hev_t.deriv_eq,
    MeasureTheory.riemannLiouvilleDerivOrder_congr (ν := (1 : ℝ)) (n := ⌊(1 : ℝ)⌋₊ + 1)
      (a := (0 : ℝ)) (b := t + 1) ⟨ht, lt_add_one t⟩ fun s hs ↦ huv x s hx hs.1,
    hev_x.deriv_eq, hev_x.iteratedDeriv_eq 2⟩

private lemma real_pde_congr {u v : ℝ → ℝ → ℝ} {d A B C : ℝ} {m : ℕ} {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    (deriv (fun s ↦ v x s) t = t ^ m * realAnomalousSpatialOp d A B C v x t →
      deriv (fun s ↦ u x s) t = t ^ m * realAnomalousSpatialOp d A B C u x t) ∧
    (MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ v x s) t =
        t ^ m * realAnomalousSpatialOp d A B C v x t →
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ u x s) t =
        t ^ m * realAnomalousSpatialOp d A B C u x t) := by
  obtain ⟨h1, h2, h3, h4⟩ := pde_derivs_congr hx ht huv
  have hop : realAnomalousSpatialOp d A B C u x t = realAnomalousSpatialOp d A B C v x t := by
    rw [realAnomalousSpatialOp_apply, realAnomalousSpatialOp_apply, h3, h4, huv x t hx ht]
  exact ⟨fun hv ↦ by rw [h1, hv, hop], fun hv ↦ by rw [h2, hv, hop]⟩

private lemma complex_pde_congr {u v : ℝ → ℝ → ℂ} {d A B C : ℝ} {m : ℕ} {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    (deriv (fun s ↦ v x s) t = ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C v x t →
      deriv (fun s ↦ u x s) t = ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C u x t) ∧
    (MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ v x s) t =
        ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C v x t →
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0 (fun s ↦ u x s) t =
        ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C u x t) := by
  obtain ⟨h1, h2, h3, h4⟩ := pde_derivs_congr hx ht huv
  have hop : anomalousSpatialOp d A B C u x t = anomalousSpatialOp d A B C v x t := by
    rw [anomalousSpatialOp_apply, anomalousSpatialOp_apply, h3, h4, huv x t hx ht]
  exact ⟨fun hv ↦ by rw [h1, hv, hop], fun hv ↦ by rw [h2, hv, hop]⟩

/-- **Classical PDE verification for `realAnomalousExpSol`** on $(0, \infty)^2$ when
$0 \le \Delta$. -/
theorem realAnomalousExpSol_solves_classical_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s ↦ realAnomalousExpSol m d A B C ε c x s) t =
      t ^ m * realAnomalousSpatialOp d A B C (realAnomalousExpSol m d A B C ε c) x t :=
  (real_pde_congr (v := fun y s ↦ (anomalousExpSol m d A B C ε (c : ℂ) y s).re) hx ht
    fun _ _ hy hs ↦ by rw [← ofReal_realAnomalousExpSol m d A B C ε c hD hy hs, Complex.ofReal_re]
    ).1 (re_anomalousExpSol_solves_classical_pde m hA hd hε (c : ℂ) hx ht)

/-- **Riemann–Liouville PDE verification for `realAnomalousExpSol`** at $\alpha = 1$ on
$(0, \infty)^2$ when $0 \le \Delta$. -/
theorem realAnomalousExpSol_solves_rl_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (fun s ↦ realAnomalousExpSol m d A B C ε c x s) t =
      t ^ m * realAnomalousSpatialOp d A B C (realAnomalousExpSol m d A B C ε c) x t :=
  (real_pde_congr (v := fun y s ↦ (anomalousExpSol m d A B C ε (c : ℂ) y s).re) hx ht
    fun _ _ hy hs ↦ by rw [← ofReal_realAnomalousExpSol m d A B C ε c hD hy hs, Complex.ofReal_re]
    ).2 (re_anomalousExpSol_solves_rl_pde m hA hd hε (c : ℂ) hx ht)

/-- Classical PDE corollary for `anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁` on
$(0, \infty)^2$ when $0 \le \Delta$. -/
theorem anomalousFoxHSol_alpha_one_solves_classical_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c₁ : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    deriv (fun s ↦ anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁ x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C
        (anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁) x t :=
  (complex_pde_congr hx ht fun _ _ hy hs ↦
    anomalousFoxHSol_alpha_one_eq_anomalousExpSol m hA hd hD hε c₁ hy hs).1
    (anomalousExpSol_solves_classical_pde m hA hd hε _ hx ht)

/-- Riemann–Liouville PDE corollary for `anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁`
at $\alpha = 1$ on $(0, \infty)^2$ when $0 \le \Delta$. -/
theorem anomalousFoxHSol_alpha_one_solves_rl_pde
    (m : ℕ) {d A B C ε : ℝ} (hA : 0 < A) (hd : d ≠ 2) (hD : 0 ≤ charDiscriminant A B C)
    (hε : ε = 1 ∨ ε = -1) (c₁ : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
        (fun s ↦ anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁ x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C
        (anomalousFoxHSol 1 m d A B C (expChoiceA d A B C ε) c₁) x t :=
  (complex_pde_congr hx ht fun _ _ hy hs ↦
    anomalousFoxHSol_alpha_one_eq_anomalousExpSol m hA hd hD hε c₁ hy hs).2
    (anomalousExpSol_solves_rl_pde m hA hd hε _ hx ht)

end Papers.arxiv_2405_07285
