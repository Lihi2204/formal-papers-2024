module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Channels
public import PaperLib.InformationTheory.QuantumChannel.BkmMetric
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Qubit BKM Metric on the Bloch Ball and Auxiliary Function (`arXiv:2411.19890v3`)

Pauli matrix product and inverse rules, analytic properties of the auxiliary function
`qubitAuxF`, and closed-form computation of the BKM metric on the Bloch ball (Lemma 4.4).

## Source correspondence

- `Final.tex:656-661`:
  `smul_one_add_pauli_mul`, `smul_one_add_pauli_inv`.
- `Final.tex:664-706`: `bkmMetric_blochState_eq_integral`,
  `bkmMetric_blochState_eq_integral_cos_two_mul`, `bkmMetric_blochState_eq`,
  `bkmMetric_blochState_eq_trig`, `bkmMetric_blochState_eq_cos_two_mul`,
  `bkmMetric_blochState_pure_eq_top`.
- `Final.tex:754-760`: `qubitAuxF_pos_of_mem_Ico`, `qubitAuxF_le_one`,
  `one_sub_sq_le_qubitAuxF`, `strictAntiOn_qubitAuxF`, `continuous_qubitAuxF`,
  `tendsto_qubitAuxF_div_neg_mul_log`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Pauli Algebra Product and Inverse Rules -/

section PauliAlgebra

/-- General Pauli product rule (`Final.tex:658`) with complex scalar parts:
$(a I_2 + \vec{w}\cdot\vec{\sigma})(b I_2 + \vec{y}\cdot\vec{\sigma}) =
(ab + \vec{w}\cdot\vec{y}) I_2 + a (\vec{y}\cdot\vec{\sigma}) + b (\vec{w}\cdot\vec{\sigma}) +
i (\vec{w} \times \vec{y})\cdot\vec{\sigma}$. -/
theorem smul_one_add_pauli_mul_complex (a b : ℂ) (w y : Fin 3 → ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) * (b • 1 + TauCeti.pauli y) =
      (a * b + ((w ⬝ᵥ y : ℝ) : ℂ)) • 1 + a • TauCeti.pauli y + b • TauCeti.pauli w +
        Complex.I • TauCeti.pauli (w ⨯₃ y) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, TauCeti.pauli_mul_pauli, add_smul]
  rw [mul_comm b a]
  abel

/-- Real-coefficient Pauli product rule (`Final.tex:658`):
$(a I_2 + \vec{w}\cdot\vec{\sigma})(b I_2 + \vec{y}\cdot\vec{\sigma}) =
(ab + \vec{w}\cdot\vec{y}) I_2 + (a\vec{y} + b\vec{w})\cdot\vec{\sigma} +
i (\vec{w} \times \vec{y})\cdot\vec{\sigma}$. -/
theorem smul_one_add_pauli_mul (a b : ℝ) (w y : Fin 3 → ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) *
        ((b : ℂ) • 1 + TauCeti.pauli y) =
      ((a * b + w ⬝ᵥ y : ℝ) : ℂ) • 1 + TauCeti.pauli (a • y + b • w) +
        Complex.I • TauCeti.pauli (w ⨯₃ y) := by
  rw [smul_one_add_pauli_mul_complex, map_add, TauCeti.pauli.map_smul, TauCeti.pauli.map_smul]
  simp only [Complex.coe_smul, Complex.ofReal_add, Complex.ofReal_mul]
  abel

/-- Difference-of-squares identity in the Pauli algebra:
$(a I_2 + \vec{w}\cdot\vec{\sigma})(a I_2 - \vec{w}\cdot\vec{\sigma}) =
(a^2 - |\vec{w}|^2) I_2$. -/
theorem smul_one_add_pauli_mul_sub (a : ℝ) (w : Fin 3 → ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) *
        ((a : ℂ) • 1 - TauCeti.pauli w) =
      ((a ^ 2 - w ⬝ᵥ w : ℝ) : ℂ) • 1 := by
  have hcross : w ⨯₃ (-w) = 0 := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  have hvec : a • (-w) + a • w = 0 := by ext i; simp
  rw [sub_eq_add_neg, ← map_neg TauCeti.pauli w, smul_one_add_pauli_mul, hcross, hvec,
    map_zero, smul_zero, add_zero, add_zero, dotProduct_neg, ← sub_eq_add_neg, sq]

/-- Pauli inverse rule (`Final.tex:659`): when $a^2 \ne |\vec{w}|^2$,
$(a I_2 + \vec{w}\cdot\vec{\sigma})^{-1} =
\frac{a I_2 - \vec{w}\cdot\vec{\sigma}}{a^2 - |\vec{w}|^2}$. -/
theorem smul_one_add_pauli_inv {a : ℝ} {w : Fin 3 → ℝ} (ha : a ^ 2 ≠ w ⬝ᵥ w) :
    ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w)⁻¹ =
      ((a ^ 2 - w ⬝ᵥ w : ℝ) : ℂ)⁻¹ • ((a : ℂ) • 1 - TauCeti.pauli w) := by
  have hne : ((a ^ 2 - w ⬝ᵥ w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ha)
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, smul_one_add_pauli_mul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]

end PauliAlgebra

/-! ### Analytic Properties of `qubitAuxF` -/

section QubitAuxF

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
  ((hasDerivAt_id t).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)

private lemma hasDerivAt_log_one_add_sub_one_sub {t : ℝ} (hp : 1 + t ≠ 0) (hm : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s)) ((1 + t)⁻¹ + (1 - t)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
    simpa using ((hasDerivAt_id t).const_add 1).log (by dsimp; exact hp)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-((1 - t)⁻¹)) t := by
    simpa [neg_div] using ((hasDerivAt_one_sub t).log hm)
  convert h1.sub h2 using 1
  ring

private lemma log_one_add_sub_one_sub_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x < Real.log (1 + x) - Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    ((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]).sub
      (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2])).sub (by fun_prop)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t :=
    fun t ht ↦ by
      have hp : 1 + t ≠ 0 := (by linarith [ht.1]); have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      convert (hasDerivAt_log_one_add_sub_one_sub hp hm).sub h3 using 1
      field_simp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ 2 * t ^ 2 / (1 - t ^ 2))
    hx0 hcont hderiv
  have hpos : 0 < (g x - g 0) / (x - 0) :=
    hslope ▸ div_pos (mul_pos two_pos (sq_pos_of_pos hc.1)) (by nlinarith [hc.1, hc.2, hx1])
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, div_pos_iff_of_pos_right hx0] at hpos
  linarith [show g x = Real.log (1 + x) - Real.log (1 - x) - 2 * x from rfl]

private lemma log_one_add_div_one_sub_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (1 + x) - Real.log (1 - x) < 2 * x / (1 - x ^ 2) := by
  let h : ℝ → ℝ := fun t ↦ 2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t))
  have hcont : ContinuousOn h (Set.Icc 0 x) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by nlinarith [ht.1, ht.2, hx1]).sub
      ((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]).sub
        (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2]))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt h (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t :=
    fun t ht ↦ by
      have hp : 1 + t ≠ 0 := (by linarith [ht.1]); have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
      have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; simp
      have hq : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 - s ^ 2))
          ((2 * (1 - t ^ 2) - 2 * t * (-2 * t)) / (1 - t ^ 2) ^ 2) t := by
        simpa only [Pi.div_def] using hd_num.div hd_den hsq
      convert hq.sub (hasDerivAt_log_one_add_sub_one_sub hp hm) using 1
      field_simp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ 4 * t ^ 2 / (1 - t ^ 2) ^ 2)
    hx0 hcont hderiv
  have hc1 : 0 < (1 - c ^ 2) ^ 2 := pow_pos (by nlinarith [hc.1, hc.2, hx1]) 2
  have hpos : 0 < (h x - h 0) / (x - 0) :=
    hslope ▸ div_pos (mul_pos (by norm_num) (sq_pos_of_pos hc.1)) hc1
  rw [show h 0 = 0 by simp [h], sub_zero, sub_zero, div_pos_iff_of_pos_right hx0] at hpos
  linarith [show h x = 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x)) from rfl]

/-- On $(0, 1)$, $1 - x^2 < \mathrm{qubitAuxF}(x)$. -/
theorem one_sub_sq_lt_qubitAuxF_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - x ^ 2 < qubitAuxF x := by
  rw [qubitAuxF_of_mem_Ioo hx, Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  have hfac : 0 < (1 - x ^ 2) / (2 * x) := div_pos (by nlinarith [hx.1, hx.2]) (by linarith [hx.1])
  calc 1 - x ^ 2 = (1 - x ^ 2) / (2 * x) * (2 * x) := by field_simp [hx.1.ne']
    _ < (1 - x ^ 2) / (2 * x) * (Real.log (1 + x) - Real.log (1 - x)) :=
        mul_lt_mul_of_pos_left (log_one_add_sub_one_sub_gt hx.1 hx.2) hfac

/-- For all $x \in [0, 1]$, $1 - x^2 \le \mathrm{qubitAuxF}(x)$ (`Final.tex:1148`). -/
theorem one_sub_sq_le_qubitAuxF {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ^ 2 ≤ qubitAuxF x := by
  rcases hx.1.eq_or_lt with rfl | hx0; · simp
  rcases hx.2.eq_or_lt with rfl | hx1; · simp
  exact (one_sub_sq_lt_qubitAuxF_of_mem_Ioo ⟨hx0, hx1⟩).le

/-- On $(0, 1)$, $\mathrm{qubitAuxF}(x) < 1$. -/
theorem qubitAuxF_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : qubitAuxF x < 1 := by
  rw [qubitAuxF_of_mem_Ioo hx, Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  have hfac : 0 < (1 - x ^ 2) / (2 * x) := div_pos (by nlinarith [hx.1, hx.2]) (by linarith [hx.1])
  have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  calc (1 - x ^ 2) / (2 * x) * (Real.log (1 + x) - Real.log (1 - x))
      < (1 - x ^ 2) / (2 * x) * (2 * x / (1 - x ^ 2)) :=
        mul_lt_mul_of_pos_left (log_one_add_div_one_sub_lt hx.1 hx.2) hfac
    _ = 1 := by field_simp [hx.1.ne', hsq]

/-- For all $x \in \mathbb{R}$, $\mathrm{qubitAuxF}(x) \le 1$. -/
theorem qubitAuxF_le_one (x : ℝ) : qubitAuxF x ≤ 1 := by
  rcases le_or_gt x 0 with hx0 | hx0; · simp [qubitAuxF_def, hx0]
  rcases le_or_gt 1 x with hx1 | hx1; · simp [qubitAuxF_def, hx0.not_ge, hx1]
  exact (qubitAuxF_lt_one_of_mem_Ioo ⟨hx0, hx1⟩).le

/-- Positivity on $[0, 1)$: $0 < \mathrm{qubitAuxF}(x)$ for all $x \in [0, 1)$ (`Final.tex:757`). -/
theorem qubitAuxF_pos_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : 0 < qubitAuxF x :=
  lt_of_lt_of_le (by nlinarith [hx.1, hx.2]) (one_sub_sq_le_qubitAuxF ⟨hx.1, hx.2.le⟩)

/-- Nonnegativity of `qubitAuxF` on all of $\mathbb{R}$. -/
theorem qubitAuxF_nonneg (x : ℝ) : 0 ≤ qubitAuxF x := by
  rcases le_or_gt x 0 with hx0 | hx0; · simp [qubitAuxF_def, hx0]
  rcases le_or_gt 1 x with hx1 | hx1; · simp [qubitAuxF_def, hx0.not_ge, hx1]
  exact (qubitAuxF_pos_of_mem_Ico ⟨hx0.le, hx1⟩).le

/-- `qubitAuxF` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_qubitAuxF : StrictAntiOn qubitAuxF (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with rfl | ha0
  · rw [qubitAuxF_zero]
    rcases hb.2.eq_or_lt with rfl | hb1
    · norm_num
    · exact qubitAuxF_lt_one_of_mem_Ioo ⟨hab, hb1⟩
  rcases hb.2.eq_or_lt with rfl | hb1
  · rw [qubitAuxF_one]; exact qubitAuxF_pos_of_mem_Ico ⟨ha0.le, hab⟩
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (2 * t) * (Real.log (1 + t) - Real.log (1 - t))
  have hg_eq : ∀ t ∈ Set.Icc a b, qubitAuxF t = g t := fun t ht ↦ by
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
    rw [qubitAuxF_of_mem_Ioo ht', Real.log_div (by linarith [ht'.1]) (by linarith [ht'.2])]
  have hg_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g ((2 * t - (1 + t ^ 2) * (Real.log (1 + t) - Real.log (1 - t))) /
        (2 * t ^ 2)) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha0 ht.1
    have ht1 : t < 1 := lt_trans ht.2 hb1
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; simp
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hq : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / (2 * s))
        ((-2 * t * (2 * t) - (1 - t ^ 2) * 2) / (2 * t) ^ 2) t := by
      simpa only [Pi.div_def] using hnum.div hden (by positivity)
    convert hq.mul (hasDerivAt_log_one_add_sub_one_sub (by linarith) (by linarith)) using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht0.ne', hsq]; ring
  have hcont : ContinuousOn g (Set.Icc a b) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [ht.1, ha0]).mul
      ((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1, ha0]).sub
        (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2, hb1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ (2 * t - (1 + t ^ 2) * (Real.log (1 + t) - Real.log (1 - t))) / (2 * t ^ 2))
    hab hcont hg_deriv
  have hc0 : 0 < c := lt_trans ha0 hc.1
  have hlog := log_one_add_sub_one_sub_gt hc0 (lt_trans hc.2 hb1)
  have hneg_num : 2 * c - (1 + c ^ 2) * (Real.log (1 + c) - Real.log (1 - c)) < 0 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc0
    nlinarith
  have hslope_neg : (g b - g a) / (b - a) < 0 :=
    hslope ▸ div_neg_of_neg_of_pos hneg_num (by positivity)
  rw [div_neg_iff] at hslope_neg
  have hgb_lt_ga : g b < g a := by rcases hslope_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  rw [hg_eq a (Set.left_mem_Icc.mpr hab.le), hg_eq b (Set.right_mem_Icc.mpr hab.le)]
  exact hgb_lt_ga

/-- `qubitAuxF` is antitone on $[0, 1]$. -/
theorem antitoneOn_qubitAuxF : AntitoneOn qubitAuxF (Set.Icc (0 : ℝ) 1) :=
  strictAntiOn_qubitAuxF.antitoneOn

/-- Exact left-hand asymptotic at $1^-$ (`Final.tex:759`):
$\frac{\mathrm{qubitAuxF}(x)}{-(1 - x^2)\ln(1 - x^2)} \to \frac{1}{2}$ as $x \to 1^-$. -/
theorem tendsto_qubitAuxF_div_neg_mul_log :
    Tendsto (fun x : ℝ ↦ qubitAuxF x / (-(1 - x ^ 2) * Real.log (1 - x ^ 2)))
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hrew : ∀ᶠ x : ℝ in 𝓝[<] 1,
      qubitAuxF x / (-(1 - x ^ 2) * Real.log (1 - x ^ 2)) = (2 * x)⁻¹ *
        ((1 - Real.log (1 + x) / Real.log (1 - x)) /
          (1 + Real.log (1 + x) / Real.log (1 - x))) := by
    refine hev.mono fun x hx ↦ ?_
    have hx1p : 0 < 1 + x := by linarith [hx.1]
    have hx1m : 0 < 1 - x := by linarith [hx.2]
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hlogm_ne : Real.log (1 - x) ≠ 0 := (Real.log_neg hx1m (by linarith [hx.1])).ne
    have hlog_prod : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
      rw [show (1 - x ^ 2 : ℝ) = (1 + x) * (1 - x) by ring, Real.log_mul hx1p.ne' hx1m.ne']
    have hden_ne : Real.log (1 + x) + Real.log (1 - x) ≠ 0 := by
      rw [← hlog_prod]; exact (Real.log_neg hxsq (by nlinarith [hx.1])).ne
    rw [qubitAuxF_of_mem_Ioo hx, Real.log_div hx1p.ne' hx1m.ne', hlog_prod]
    have h1 : -(Real.log (1 + x) + Real.log (1 - x)) ≠ 0 := neg_ne_zero.mpr hden_ne
    have h2 : Real.log (1 - x) + Real.log (1 + x) ≠ 0 := by rwa [add_comm]
    field_simp [hx.1.ne', hxsq.ne', hlogm_ne, hden_ne, h1, h2]; ring
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1m : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid,
       eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
  have hlogm_inv : Tendsto (fun x : ℝ ↦ (Real.log (1 - x))⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp (Real.tendsto_log_nhdsGT_zero.comp h1m)
  have hlogp : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 1 :=
      (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    simpa [one_add_one_eq_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hlogp.mul hlogm_inv
  have hfac2 : Tendsto (fun x : ℝ ↦ (1 - Real.log (1 + x) / Real.log (1 - x)) /
      (1 + Real.log (1 + x) / Real.log (1 - x))) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using
      ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio :
          Tendsto (fun x : ℝ ↦ 1 - Real.log (1 + x) / Real.log (1 - x)) (𝓝[<] 1) (𝓝 1)).div
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hratio :
          Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + x) / Real.log (1 - x)) (𝓝[<] 1) (𝓝 1))
        one_ne_zero)
  have hfac1 : Tendsto (fun x : ℝ ↦ (2 * x)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (2 * x)⁻¹) 1 :=
      (continuousAt_const.mul continuousAt_id).inv₀ (by norm_num)
    simpa [one_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [mul_one] using hfac1.mul hfac2

/-- Continuity of `qubitAuxF` at `0`: $\lim_{x \to 0} \mathrm{qubitAuxF}(x) = 1$. -/
theorem tendsto_qubitAuxF_zero : Tendsto qubitAuxF (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hle : ∀ᶠ x : ℝ in 𝓝[>] 0, 1 - x ^ 2 ≤ qubitAuxF x :=
    Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦
      one_sub_sq_le_qubitAuxF ⟨hx.1.le, hx.2.le⟩
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds)
  have hgt : Tendsto qubitAuxF (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds hle
      (Eventually.of_forall qubitAuxF_le_one)
  have hle0 : Tendsto qubitAuxF (𝓝[≤] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦ by
      simp [qubitAuxF_def, Set.mem_Iic.mp hx])
  rw [show 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 by
    rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]]
  exact hle0.sup hgt

/-- Continuity of `qubitAuxF` at `1`: $\lim_{x \to 1} \mathrm{qubitAuxF}(x) = 0$. -/
theorem tendsto_qubitAuxF_one : Tendsto qubitAuxF (𝓝 (1 : ℝ)) (𝓝 0) := by
  have hprod : ∀ᶠ x : ℝ in 𝓝[<] 1, qubitAuxF x =
      (qubitAuxF x / (-(1 - x ^ 2) * Real.log (1 - x ^ 2))) * Real.negMulLog (1 - x ^ 2) := by
    refine Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ?_
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hlog_ne : Real.log (1 - x ^ 2) ≠ 0 := (Real.log_neg hxsq (by nlinarith [hx.1])).ne
    simp only [Real.negMulLog]; field_simp [hxsq.ne', hlog_ne]
  have hnegml : Tendsto (fun x : ℝ ↦ Real.negMulLog (1 - x ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ Real.negMulLog (1 - x ^ 2)) :=
      Real.continuous_negMulLog.comp (continuous_const.sub (continuous_pow 2))
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlt : Tendsto qubitAuxF (𝓝[<] 1) (𝓝 0) := Tendsto.congr' (EventuallyEq.symm hprod)
    (by simpa only [mul_zero] using tendsto_qubitAuxF_div_neg_mul_log.mul hnegml)
  have hge1 : Tendsto qubitAuxF (𝓝[≥] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hx0 : ¬ x ≤ 0 := by linarith [Set.mem_Ici.mp hx]
      simp [qubitAuxF_def, hx0, Set.mem_Ici.mp hx])
  rw [show 𝓝 (1 : ℝ) = 𝓝[<] 1 ⊔ 𝓝[≥] 1 by
    rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]]
  exact hlt.sup hge1

/-- Global continuity of `qubitAuxF` on $\mathbb{R}$. -/
theorem continuous_qubitAuxF : Continuous qubitAuxF := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact (continuousAt_const (y := (1 : ℝ))).congr
      (Eventually.mono (isOpen_Iio.mem_nhds hx0) fun y hy ↦ by simp [qubitAuxF_def, hy.le])
  · simpa [ContinuousAt, qubitAuxF_zero] using tendsto_qubitAuxF_zero
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (2 * t) * Real.log ((1 + t) / (1 - t))
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have hg : ContinuousAt g x :=
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)).mul <|
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by simpa using h1m.ne')).log
          (by simpa using (div_pos h1p h1m).ne')
    exact hg.congr
      (Eventually.mono (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩) fun y hy ↦
        (qubitAuxF_of_mem_Ioo hy).symm)
  · simpa [ContinuousAt, qubitAuxF_one] using tendsto_qubitAuxF_one
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (isOpen_Ioi.mem_nhds hx1) fun y hy ↦ by
        have hy0 : ¬ y ≤ 0 := by linarith [Set.mem_Ioi.mp hy]
        simp [qubitAuxF_def, hy0, hy.le])

/-- Continuity of `qubitAuxF` on $[0, 1]$ (`Final.tex:757, 1111`). -/
theorem continuousOn_qubitAuxF : ContinuousOn qubitAuxF (Set.Icc (0 : ℝ) 1) :=
  continuous_qubitAuxF.continuousOn

end QubitAuxF

/-! ### Lemma 4.4: Explicit Qubit BKM Metric on the Bloch Ball -/

section QubitBkmFormula

/-- Radial-angular factor $|y|^2 \tilde{f}(w, y)$ in the qubit BKM metric formula
(`Final.tex:669, 751`). -/
def qubitBkmFactor (w y : Fin 3 → ℝ) : ℝ :=
  if w = 0 then y ⬝ᵥ y
  else (w ⬝ᵥ y) ^ 2 / (w ⬝ᵥ w) +
    (y ⬝ᵥ y - (w ⬝ᵥ y) ^ 2 / (w ⬝ᵥ w)) * qubitAuxF (Real.sqrt (w ⬝ᵥ w))

theorem qubitBkmFactor_def (w y : Fin 3 → ℝ) :
    qubitBkmFactor w y =
      if w = 0 then y ⬝ᵥ y
      else (w ⬝ᵥ y) ^ 2 / (w ⬝ᵥ w) +
        (y ⬝ᵥ y - (w ⬝ᵥ y) ^ 2 / (w ⬝ᵥ w)) * qubitAuxF (Real.sqrt (w ⬝ᵥ w)) := by rfl

@[simp]
theorem qubitBkmFactor_zero_left (y : Fin 3 → ℝ) : qubitBkmFactor 0 y = y ⬝ᵥ y := by
  simp [qubitBkmFactor_def]

@[simp]
theorem qubitBkmFactor_zero_right (w : Fin 3 → ℝ) : qubitBkmFactor w 0 = 0 := by
  by_cases hw : w = 0 <;> simp [qubitBkmFactor_def, hw]

private lemma fin3_dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity

private lemma fin3_dotProduct_self_pos_iff (v : Fin 3 → ℝ) : 0 < v ⬝ᵥ v ↔ v ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hne ↦
    lt_of_le_of_ne (fin3_dotProduct_self_nonneg v) fun h0 ↦ hne ?_⟩
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
  ext i; simp only [Pi.zero_apply]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma fin3_cross_dot_self (w y : Fin 3 → ℝ) :
    (w ⨯₃ y) ⬝ᵥ (w ⨯₃ y) = (w ⬝ᵥ w) * (y ⬝ᵥ y) - (w ⬝ᵥ y) ^ 2 := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring

private lemma fin3_dotProduct_sq_le (w y : Fin 3 → ℝ) : (w ⬝ᵥ y) ^ 2 ≤ (w ⬝ᵥ w) * (y ⬝ᵥ y) := by
  linarith [fin3_dotProduct_self_nonneg (w ⨯₃ y), fin3_cross_dot_self w y]

private lemma blochState_add_smul_one_eq (w : Fin 3 → ℝ) (r : ℝ) :
    blochState w + (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((1 / 2 : ℝ) : ℂ) • (((2 * r + 1 : ℝ) : ℂ) • 1 + TauCeti.pauli w) := by
  ext i j; rw [blochState_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

private lemma bkmIntegrand_blochState {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) (y : Fin 3 → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    Matrix.bkmIntegrand (blochState w) (TauCeti.pauli y) r =
      8 * ((y ⬝ᵥ y) * (2 * r + 1) ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - (w ⬝ᵥ w) * (y ⬝ᵥ y)) /
        ((2 * r + 1) ^ 2 - w ⬝ᵥ w) ^ 2 := by
  let u : ℝ := 2 * r + 1
  have hden_pos : 0 < u ^ 2 - w ⬝ᵥ w := by nlinarith
  rw [Matrix.bkmIntegrand_def]
  let R : Matrix (Fin 2) (Fin 2) ℂ := (blochState w + (r : ℂ) • 1)⁻¹
  have hR : R = ((2 / (u ^ 2 - w ⬝ᵥ w) : ℝ) : ℂ) • ((u : ℂ) • 1 - TauCeti.pauli w) := by
    change (blochState w + (r : ℂ) • 1)⁻¹ = _
    rw [blochState_add_smul_one_eq w r]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_one_add_pauli_mul_sub, smul_smul, smul_smul]
    have hsc : ((1 / 2 : ℝ) : ℂ) * ((2 / (u ^ 2 - w ⬝ᵥ w) : ℝ) : ℂ) *
        ((u ^ 2 - w ⬝ᵥ w : ℝ) : ℂ) = 1 := by norm_cast; field_simp [hden_pos.ne']
    rw [hsc, one_smul]
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (((-(w ⬝ᵥ y) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      TauCeti.pauli (u • y)) + Complex.I • TauCeti.pauli (w ⨯₃ y)
  have hYR : TauCeti.pauli y * R = ((2 / (u ^ 2 - w ⬝ᵥ w) : ℝ) : ℂ) • M := by
    rw [hR, Matrix.mul_smul]; congr 1
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, TauCeti.pauli_mul_pauli,
      dotProduct_comm y w, ← cross_anticomm w y, TauCeti.pauli.map_neg, smul_neg,
      Complex.coe_smul u (TauCeti.pauli y), ← TauCeti.pauli.map_smul]
    simp only [M, Complex.coe_smul, Complex.ofReal_neg, neg_smul]; abel
  have hprod : (TauCeti.pauli y)ᴴ * R * TauCeti.pauli y * R =
      (((2 / (u ^ 2 - w ⬝ᵥ w) : ℝ) ^ 2 : ℝ) : ℂ) • (M * M) := by
    rw [(TauCeti.isHermitian_pauli y).eq, Matrix.mul_assoc (TauCeti.pauli y * R), hYR,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; ring_nf
  have htrM : ((M * M).trace).re =
      2 * ((y ⬝ᵥ y) * u ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - (w ⬝ᵥ w) * (y ⬝ᵥ y)) := by
    let c : ℂ := ((-(w ⬝ᵥ y) : ℝ) : ℂ)
    let P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (u • y)
    let Q : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (w ⨯₃ y)
    have hMsq : M * M =
        (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * c) • P + (2 * c * Complex.I) • Q +
          P * P - Q * Q + Complex.I • (P * Q + Q * P) := by
      change (c • 1 + P + Complex.I • Q) * (c • 1 + P + Complex.I • Q) = _
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [show c * c = c ^ 2 from (sq c).symm]; module
    have htrPP : (P * P).trace = 2 * ((u ^ 2 * (y ⬝ᵥ y) : ℝ) : ℂ) := by
      rw [TauCeti.trace_pauli_mul_pauli, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    have htrQQ : (Q * Q).trace = 2 * (((w ⬝ᵥ w) * (y ⬝ᵥ y) - (w ⬝ᵥ y) ^ 2 : ℝ) : ℂ) := by
      rw [TauCeti.trace_pauli_mul_pauli, fin3_cross_dot_self]
    have htrPQ : (P * Q + Q * P).trace = ((4 * ((u • y) ⬝ᵥ (w ⨯₃ y)) : ℝ) : ℂ) := by
      rw [Matrix.trace_add, TauCeti.trace_pauli_mul_pauli, TauCeti.trace_pauli_mul_pauli,
        dotProduct_comm (w ⨯₃ y)]
      push_cast; ring
    rw [hMsq]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, htrPP, htrQQ, htrPQ]
    dsimp only [P, Q]; rw [TauCeti.trace_pauli, TauCeti.trace_pauli]
    simp only [c, smul_eq_mul, mul_zero, add_zero, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, Complex.natCast_re, Complex.natCast_im, pow_two]
    norm_num; ring
  have hden_ne : (2 * r + 1) ^ 2 - w ⬝ᵥ w ≠ 0 := hden_pos.ne'
  change RCLike.re ((TauCeti.pauli y)ᴴ * R * TauCeti.pauli y * R).trace = _
  rw [hprod, Matrix.trace_smul, RCLike.re_eq_complex_re, smul_eq_mul, Complex.re_ofReal_mul, htrM]
  dsimp only [u]; field_simp [hden_ne]; ring

private lemma bkmIntegrand_blochState_nonneg {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1)
    (y : Fin 3 → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ ((y ⬝ᵥ y) * u ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - (w ⬝ᵥ w) * (y ⬝ᵥ y)) /
      (u ^ 2 - w ⬝ᵥ w) ^ 2 := by
  have hden : 0 < (u ^ 2 - w ⬝ᵥ w) ^ 2 := pow_pos (by nlinarith) 2
  have hcs := fin3_dotProduct_sq_le w y
  have hnn := fin3_dotProduct_self_nonneg y; have hu2 : 1 ≤ u ^ 2 := by nlinarith
  exact div_nonneg (by nlinarith [sq_nonneg (w ⬝ᵥ y)]) hden.le

private lemma tendsto_div_sq_sub_atTop (c : ℝ) :
    Tendsto (fun u : ℝ ↦ u / (u ^ 2 - c)) atTop (𝓝 0) := by
  have hev : ∀ᶠ u : ℝ in atTop, u / (u ^ 2 - c) = u⁻¹ / (1 - c * (u⁻¹) ^ 2) := by
    refine (eventually_gt_atTop (max 0 (Real.sqrt (|c| + 1)))).mono fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hu).ne'
    have hrt : Real.sqrt (|c| + 1) < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hu2 : |c| + 1 < u ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ |c| + 1)
      nlinarith [Real.sqrt_nonneg (|c| + 1)]
    have hden : u ^ 2 - c ≠ 0 := by linarith [le_abs_self c]
    have hden2 : 1 - c * (u⁻¹) ^ 2 ≠ 0 := fun h0 ↦ hden <| by
      have hmul := congrArg (· * u ^ 2) h0
      simp only [sub_mul, one_mul, zero_mul] at hmul
      have hinv : (u⁻¹) ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hu0, one_pow]
      rwa [mul_assoc, hinv, mul_one] at hmul
    field_simp [hu0, hden, hden2]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h2 : Tendsto (fun u : ℝ ↦ 1 - c * (u⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_inv_atTop_zero.pow 2).const_mul c)
  simpa only [Pi.div_def, zero_div] using tendsto_inv_atTop_zero.div h2 one_ne_zero

private lemma tendsto_log_sub_div_add_atTop (r₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.log (u - r₀) - Real.log (u + r₀)) atTop (𝓝 0) := by
  have hev : ∀ᶠ u : ℝ in atTop,
      Real.log (u - r₀) - Real.log (u + r₀) = Real.log ((1 - r₀ * u⁻¹) / (1 + r₀ * u⁻¹)) := by
    refine (eventually_gt_atTop (max 0 (|r₀| + 1))).mono fun u hu ↦ ?_
    have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
    have hbu : |r₀| + 1 < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hm : 0 < u - r₀ := by linarith [neg_le_abs r₀, le_abs_self r₀]
    have hp : 0 < u + r₀ := by linarith [neg_le_abs r₀, le_abs_self r₀]
    rw [← Real.log_div hm.ne' hp.ne']; congr 1; field_simp [hu0.ne']
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h1 : Tendsto (fun u : ℝ ↦ 1 - r₀ * u⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul r₀)
  have h2 : Tendsto (fun u : ℝ ↦ 1 + r₀ * u⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul r₀)
  have hratio : Tendsto (fun u : ℝ ↦ (1 - r₀ * u⁻¹) / (1 + r₀ * u⁻¹)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero
  simpa [Real.log_one, Function.comp_def] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hratio

private lemma qubitBkm_antideriv_prop {w : Fin 3 → ℝ} (hw0 : w ≠ 0) (hw1 : w ⬝ᵥ w < 1)
    (y : Fin 3 → ℝ) :
    let W := w ⬝ᵥ w; let r₀ := Real.sqrt W
    let A₁ := (w ⬝ᵥ y) ^ 2 / W; let A₂ := y ⬝ᵥ y - A₁
    let G : ℝ → ℝ := fun u ↦
      -A₁ * (u / (u ^ 2 - W)) + A₂ / (2 * r₀) * (Real.log (u - r₀) - Real.log (u + r₀))
    let g : ℝ → ℝ := fun u ↦
      ((y ⬝ᵥ y) * u ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - W * (y ⬝ᵥ y)) / (u ^ 2 - W) ^ 2
    (∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt G (g u) u) ∧
      Tendsto G atTop (𝓝 0) ∧ -G 1 = (1 - W)⁻¹ * qubitBkmFactor w y := by
  intro W r₀ A₁ A₂ G g
  have hW_pos : 0 < W := (fin3_dotProduct_self_pos_iff w).mpr hw0
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hW_pos
  have hr₀_sq : r₀ ^ 2 = W := Real.sq_sqrt hW_pos.le
  have hr₀_lt : r₀ < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hw1)
  refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
  · have hu1 : 1 ≤ u := hu
    have hm : 0 < u - r₀ := by linarith
    have hp : 0 < u + r₀ := by linarith
    have hsq : u ^ 2 - W ≠ 0 := by nlinarith
    have hq : HasDerivAt (fun s : ℝ ↦ s / (s ^ 2 - W))
        ((1 * (u ^ 2 - W) - u * (2 * u)) / (u ^ 2 - W) ^ 2) u :=
      (hasDerivAt_id u).div
        (by simpa [Pi.sub_def] using (hasDerivAt_pow 2 u).sub_const W) hsq
    have hlm : HasDerivAt (fun s : ℝ ↦ Real.log (s - r₀)) (u - r₀)⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const r₀).log hm.ne'
    have hlp : HasDerivAt (fun s : ℝ ↦ Real.log (s + r₀)) (u + r₀)⁻¹ u := by
      simpa using ((hasDerivAt_id u).add_const r₀).log hp.ne'
    convert (hq.const_mul (-A₁)).add ((hlm.sub hlp).const_mul (A₂ / (2 * r₀))) using 1
    dsimp [g, A₁, A₂]; rw [← hr₀_sq] at hsq ⊢
    field_simp [hW_pos.ne', hr₀_pos.ne', hm.ne', hp.ne', hsq]; ring
  · have hG1 : Tendsto (fun u : ℝ ↦ -A₁ * (u / (u ^ 2 - W))) atTop (𝓝 0) := by
      simpa using (tendsto_div_sq_sub_atTop W).const_mul (-A₁)
    have hG2 : Tendsto (fun u : ℝ ↦
        A₂ / (2 * r₀) * (Real.log (u - r₀) - Real.log (u + r₀))) atTop (𝓝 0) := by
      simpa using (tendsto_log_sub_div_add_atTop r₀).const_mul (A₂ / (2 * r₀))
    simpa [G] using hG1.add hG2
  · have hm : 0 < 1 - r₀ := by linarith
    have hp : 0 < 1 + r₀ := by linarith
    have hW1 : 1 - W ≠ 0 := by linarith
    simp only [qubitBkmFactor_def, hw0, ↓reduceIte, G]
    rw [qubitAuxF_of_mem_Ioo ⟨hr₀_pos, hr₀_lt⟩, Real.log_div hp.ne' hm.ne', hr₀_sq]
    change -(-A₁ * (1 / (1 ^ 2 - W)) +
        A₂ / (2 * r₀) * (Real.log (1 - r₀) - Real.log (1 + r₀))) =
      (1 - W)⁻¹ * (A₁ + A₂ * ((1 - W) / (2 * r₀) * (Real.log (1 + r₀) - Real.log (1 - r₀))))
    field_simp [hW1, hr₀_pos.ne']; ring

private lemma bkmMetric_blochState_zero (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (blochState 0) (TauCeti.pauli y) = ENNReal.ofReal (4 * (y ⬝ᵥ y)) := by
  have hbloch0 : blochState (0 : Fin 3 → ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [blochState_def, map_zero, add_zero, Complex.coe_smul]
  rw [hbloch0, Matrix.PosSemidef.bkmMetric_smul_one (by norm_num)]
  have htr : RCLike.re ((TauCeti.pauli y)ᴴ * TauCeti.pauli y).trace = 2 * (y ⬝ᵥ y) := by
    rw [(TauCeti.isHermitian_pauli y).eq, TauCeti.trace_pauli_mul_pauli]; simp
  rw [htr]; congr 1; ring

/-- **Lemma 4.4, improper integral form** (`Final.tex:668`): for any interior Bloch vector
`w` (`w ⬝ᵥ w < 1`) and `y : Fin 3 → ℝ`,
$g_{\rho}(\vec{y}\cdot\vec{\sigma}) = 4 \int_1^\infty
\frac{u^2 |\vec{y}|^2 + 2(\vec{w}\cdot\vec{y})^2 - |\vec{w}|^2 |\vec{y}|^2}
{(u^2 - |\vec{w}|^2)^2}\,du$. -/
theorem bkmMetric_blochState_eq_integral {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (4 * ∫ u in Set.Ioi (1 : ℝ),
        ((y ⬝ᵥ y) * u ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - (w ⬝ᵥ w) * (y ⬝ᵥ y)) /
          (u ^ 2 - w ⬝ᵥ w) ^ 2) := by
  let g : ℝ → ℝ := fun u ↦
    ((y ⬝ᵥ y) * u ^ 2 + 2 * (w ⬝ᵥ y) ^ 2 - (w ⬝ᵥ w) * (y ⬝ᵥ y)) / (u ^ 2 - w ⬝ᵥ w) ^ 2
  have hg_nn_Ioi0 : ∀ r ∈ Set.Ioi (0 : ℝ),
      0 ≤ Matrix.bkmIntegrand (blochState w) (TauCeti.pauli y) r := fun r hr ↦ by
    rw [bkmIntegrand_blochState hw y (le_of_lt hr.out), mul_div_assoc]
    exact mul_nonneg (by norm_num) (bkmIntegrand_blochState_nonneg hw y (by linarith [hr.out]))
  have hg_nn_Ioi1 : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ g u := fun u hu ↦
    bkmIntegrand_blochState_nonneg hw y (le_of_lt hu.out)
  by_cases hw0 : w = 0
  · subst hw0; rw [bkmMetric_blochState_zero]
    let G₀ : ℝ → ℝ := fun u ↦ -(y ⬝ᵥ y) / u
    have hd₀ : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt G₀ (g u) u := fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
      convert (((hasDerivAt_id u).inv hu_pos.ne').const_mul (-(y ⬝ᵥ y))) using 1
      · ext s; simp [G₀, div_eq_mul_inv]
      · dsimp [g]; simp; field_simp [hu_pos.ne']
    have ht₀ : Tendsto G₀ atTop (𝓝 0) := by
      simpa [G₀, div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (-(y ⬝ᵥ y))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd₀ hg_nn_Ioi1 ht₀]; simp [G₀]
  · obtain ⟨hdG, htG, -⟩ := qubitBkm_antideriv_prop hw0 hw y
    set W := w ⬝ᵥ w; set r₀ := Real.sqrt W
    set A₁ := (w ⬝ᵥ y) ^ 2 / W; set A₂ := y ⬝ᵥ y - A₁
    let G : ℝ → ℝ := fun u ↦
      -A₁ * (u / (u ^ 2 - W)) + A₂ / (2 * r₀) * (Real.log (u - r₀) - Real.log (u + r₀))
    let F : ℝ → ℝ := fun r ↦ 4 * G (2 * r + 1)
    have hdF : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (Matrix.bkmIntegrand (blochState w) (TauCeti.pauli y) r) r := fun r hr ↦ by
      have hu1 : 2 * r + 1 ∈ Set.Ici (1 : ℝ) := by
        change (1 : ℝ) ≤ 2 * r + 1; linarith [Set.mem_Ici.mp hr]
      have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 r := by
        simpa using ((hasDerivAt_id r).const_mul 2).add_const 1
      refine (((hdG (2 * r + 1) hu1).comp r hd_lin).const_mul 4).congr_deriv ?_
      rw [bkmIntegrand_blochState hw y (Set.mem_Ici.mp hr)]; dsimp [g, W]; ring
    have htF : Tendsto F atTop (𝓝 0) := by
      have ht_lin : Tendsto (fun r : ℝ ↦ 2 * r + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop zero_lt_two)
      simpa only [F, Function.comp_def, mul_zero] using (htG.comp ht_lin).const_mul 4
    have hint0 := integrableOn_Ioi_deriv_of_nonneg' hdF hg_nn_Ioi0 htF
    have heval0 := integral_Ioi_of_hasDerivAt_of_nonneg' hdF hg_nn_Ioi0 htF
    have heval1 := integral_Ioi_of_hasDerivAt_of_nonneg' hdG hg_nn_Ioi1 htG
    rw [Matrix.bkmMetric_def, ← ofReal_integral_eq_lintegral_ofReal hint0
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hg_nn_Ioi0)),
      heval0, heval1]
    congr 1; simp [F, G]; ring

/-- **Lemma 4.4, double-angle integral form** (`Final.tex:668`): if `w ⬝ᵥ w < 1` and
$\vec{w}\cdot\vec{y} = |\vec{w}||\vec{y}|\cos\theta$, then
$g_{\rho}(\vec{y}\cdot\vec{\sigma}) =
4|\vec{y}|^2 \int_1^\infty \frac{u^2 + |\vec{w}|^2 \cos(2\theta)}{(u^2 - |\vec{w}|^2)^2}\,du$. -/
theorem bkmMetric_blochState_eq_integral_cos_two_mul {w y : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) {θ : ℝ}
    (hθ : w ⬝ᵥ y = Real.sqrt (w ⬝ᵥ w) * Real.sqrt (y ⬝ᵥ y) * Real.cos θ) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (4 * (y ⬝ᵥ y) * ∫ u in Set.Ioi (1 : ℝ),
        (u ^ 2 + (w ⬝ᵥ w) * Real.cos (2 * θ)) / (u ^ 2 - w ⬝ᵥ w) ^ 2) := by
  rw [bkmMetric_blochState_eq_integral hw y, mul_assoc (4 : ℝ) (y ⬝ᵥ y)]
  refine congrArg (fun x ↦ ENNReal.ofReal (4 * x)) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.cos_two_mul, show (w ⬝ᵥ y) ^ 2 = (w ⬝ᵥ w) * (y ⬝ᵥ y) * Real.cos θ ^ 2 by
    rw [hθ, mul_pow, mul_pow, Real.sq_sqrt (fin3_dotProduct_self_nonneg w),
      Real.sq_sqrt (fin3_dotProduct_self_nonneg y)], mul_div_assoc']
  congr 1; ring

/-- **Lemma 4.4, closed form** (`Final.tex:669, 751`): for any interior Bloch vector `w`
(`w ⬝ᵥ w < 1`) and `y : Fin 3 → ℝ`,
$g_{\rho}(\vec{y}\cdot\vec{\sigma}) = \frac{4}{1 - |\vec{w}|^2}\,\mathrm{qubitBkmFactor}(w, y)$. -/
theorem bkmMetric_blochState_eq {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (4 / (1 - w ⬝ᵥ w) * qubitBkmFactor w y) := by
  by_cases hw0 : w = 0
  · subst hw0; rw [bkmMetric_blochState_zero]; simp
  · obtain ⟨hdG, htG, hval⟩ := qubitBkm_antideriv_prop hw0 hw y
    have heval := integral_Ioi_of_hasDerivAt_of_nonneg' hdG
      (fun u hu ↦ bkmIntegrand_blochState_nonneg hw y (le_of_lt hu.out)) htG
    rw [bkmMetric_blochState_eq_integral hw y, heval, zero_sub, hval]
    congr 1; ring

/-- **Lemma 4.4, trigonometric form** (`Final.tex:669, 751`): if `w ⬝ᵥ w < 1` and
$\vec{w}\cdot\vec{y} = |\vec{w}||\vec{y}|\cos\theta$, then
$g_{\rho}(\vec{y}\cdot\vec{\sigma}) =
\frac{4 |\vec{y}|^2}{1 - |\vec{w}|^2}(\cos^2\theta + \sin^2\theta\, f(|\vec{w}|))$. -/
theorem bkmMetric_blochState_eq_trig {w y : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) {θ : ℝ}
    (hθ : w ⬝ᵥ y = Real.sqrt (w ⬝ᵥ w) * Real.sqrt (y ⬝ᵥ y) * Real.cos θ) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (4 * (y ⬝ᵥ y) / (1 - w ⬝ᵥ w) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2 * qubitAuxF (Real.sqrt (w ⬝ᵥ w)))) := by
  rw [bkmMetric_blochState_eq hw y]; congr 1
  by_cases hw0 : w = 0
  · subst hw0; simp [Real.cos_sq_add_sin_sq]
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hw_pos : 0 < w ⬝ᵥ w := (fin3_dotProduct_self_pos_iff w).mpr hw0
  have hy_pos : 0 < y ⬝ᵥ y := (fin3_dotProduct_self_pos_iff y).mpr hy0
  have hwy : (w ⬝ᵥ y) ^ 2 = (w ⬝ᵥ w) * (y ⬝ᵥ y) * Real.cos θ ^ 2 := by
    rw [hθ, mul_pow, mul_pow, Real.sq_sqrt hw_pos.le, Real.sq_sqrt hy_pos.le]
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  simp only [qubitBkmFactor_def, hw0, ↓reduceIte, hwy, hsin]; field_simp [hw_pos.ne']

/-- **Lemma 4.4, double-angle logarithmic form** (`Final.tex:669`): for $0 < |\vec{w}|^2 < 1$
and $\vec{w}\cdot\vec{y} = |\vec{w}||\vec{y}|\cos\theta$,
$g_\rho(X) = 2|\vec{y}|^2\left(\frac{1 + \cos(2\theta)}{1 - |\vec{w}|^2} +
\frac{1 - \cos(2\theta)}{2|\vec{w}|}\ln\frac{1+|\vec{w}|}{1-|\vec{w}|}\right)$. -/
theorem bkmMetric_blochState_eq_cos_two_mul {w y : Fin 3 → ℝ} (hw0 : 0 < w ⬝ᵥ w)
    (hw1 : w ⬝ᵥ w < 1) {θ : ℝ}
    (hθ : w ⬝ᵥ y = Real.sqrt (w ⬝ᵥ w) * Real.sqrt (y ⬝ᵥ y) * Real.cos θ) :
    let r := Real.sqrt (w ⬝ᵥ w)
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (2 * (y ⬝ᵥ y) * ((1 + Real.cos (2 * θ)) / (1 - r ^ 2) +
        (1 - Real.cos (2 * θ)) / (2 * r) * Real.log ((1 + r) / (1 - r)))) := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw0
  have hr_lt : r < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hw1)
  have hr_sq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw0.le
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  have hw_sub : 1 - w ⬝ᵥ w = 1 - r ^ 2 := by rw [hr_sq]
  have hcos2 : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by rw [Real.cos_two_mul]; ring
  have hsin2 : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  rw [bkmMetric_blochState_eq_trig hw1 hθ, qubitAuxF_of_mem_Ioo ⟨hr_pos, hr_lt⟩, hcos2, hsin2]
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 1; rw [hw_sub]; field_simp [h1r, hr_pos.ne']; ring

/-- Boundary blow-up of the qubit BKM metric on the Bloch sphere (`Final.tex:808-810`):
for a pure qubit state `blochState w` (`w ⬝ᵥ w = 1`) and any nonzero `y : Fin 3 → ℝ`,
`bkmMetric (blochState w) (TauCeti.pauli y) = ⊤`. -/
theorem bkmMetric_blochState_pure_eq_top {w y : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) (hy : y ≠ 0) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) = ⊤ := by
  by_contra hne
  have hpsd : (blochState w).PosSemidef :=
    ((blochState_isDensityMatrix_iff w).mpr hw.le).posSemidef
  have hker := (hpsd.bkmMetric_ne_top_iff_of_isHermitian (TauCeti.isHermitian_pauli y)).mp hne
  let A : Matrix (Fin 2) (Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) - TauCeti.pauli w
  have hAne : A ≠ 0 := fun h0 ↦ by
    have htr : A.trace = 2 := by simp [A, Matrix.trace_sub, Matrix.trace_one, TauCeti.trace_pauli]
    rw [h0, Matrix.trace_zero] at htr; norm_num at htr
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℂ, A *ᵥ v ≠ 0 := by
    by_contra hall; push Not at hall; apply hAne; ext i j
    simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single j 1)) i
  have hψ_ker : A *ᵥ v ∈ LinearMap.ker (blochState w).mulVecLin := by
    change blochState w *ᵥ (A *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, blochState_def, Matrix.smul_mul]
    have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) * A = 0 := by
      dsimp [A]
      conv_lhs => enter [1, 1]; rw [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
      conv_lhs => enter [2, 1]; rw [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
      rw [← Complex.ofReal_one, smul_one_add_pauli_mul_sub 1 w]; simp [hw]
    rw [hmul, smul_zero, Matrix.zero_mulVec]
  have hψ_pauli : TauCeti.pauli y *ᵥ (A *ᵥ v) = 0 := hker hψ_ker
  have hsq : (TauCeti.pauli y * TauCeti.pauli y) *ᵥ (A *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hψ_pauli, Matrix.mulVec_zero]
  rw [TauCeti.pauli_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at hsq
  exact hv (hsq.resolve_left
    (Complex.ofReal_ne_zero.mpr ((fin3_dotProduct_self_pos_iff y).mpr hy).ne'))

end QubitBkmFormula

end Papers.arxiv_2411_19890

end
