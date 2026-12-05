module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.TwoQubitSQiSW
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Normal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Synthesis with `SQiSW`: Lemma 3, Lemma 6, and Corollaries (`main.tex:401-708`)

Completes the constructive 2-`SQiSW` and 3-`SQiSW` synthesis of Lemma 3 (`main.tex:401-407`),
proves the `SWAP` lower bound (`not_synthesizableBySQiSW_two_swap`), proves Lemma 6 (every 2-qubit
gate factors into `≤ 2` `SQiSW` gates and `1` diagonal gate, `main.tex:472-581`), and proves the
2-`SQiSW` synthesis of diagonal gates, `CNOT`, `CZ`, and `Δ · multiplexorRy` gates used in
Theorem 1 (`main.tex:587-708`).

## Main results

- `lemma_3_at_most_two_sqisw_iff`: `U` is synthesizable by `≤ 2` `SQiSW` gates iff `k(U) ∈ W'`.
- `lemma_3_at_most_three_sqisw`: every 2-qubit gate `U` is synthesizable by `≤ 3` `SQiSW` gates.
- `not_synthesizableBySQiSW_two_swap`: `SWAP` cannot be synthesized by `≤ 2` `SQiSW` gates.
- `lemma_6_two_sqisw_and_diagonal_left`, `lemma_6_two_sqisw_and_diagonal_right`: every 2-qubit
  gate factors as `D * V` (and `V * D`) with `IsDiagonalGate D` and `SynthesizableBySQiSW 2 2 V`.
- `synthesizableBySQiSW_two_of_isDiagonalGate`, `synthesizableBySQiSW_two_cnot`,
  `synthesizableBySQiSW_two_cz`, `synthesizableBySQiSW_two_diag_mul_muxRy`,
  `synthesizableBySQiSW_two_muxRy_mul_diag`, `synthesizableBySQiSW_two_diag_mul_swap_muxRy`,
  `synthesizableBySQiSW_two_swap_muxRy_mul_diag`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

private lemma ofReal_map_mul_td (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma ofReal_map_one_td :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

private lemma kronFin2_one_one_td :
    kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]

/-! ### Lemma 3, Part 2b: Constructive 2-`SQiSW` synthesis for all `k ∈ W'` -/

private lemma exists_two_sqisw_of_mem_W' {k : ℝ × ℝ × ℝ} (hk : k ∈ WeylChamberTwoSQiSW) :
    SynthesizableBySQiSW 2 2 (canonicalGate k) := by
  rcases k with ⟨x, y, z⟩
  rcases (mem_weylChamberTwoSQiSW_iff _).mp hk with ⟨hkW, hW'⟩
  rcases (mem_weylChamber_iff _).mp hkW with ⟨hx, hyx, hzy, _⟩
  let cx := Real.cos (2 * x)
  let cy := Real.cos (2 * y)
  let cz := Real.cos (2 * z)
  let sx := Real.sin (2 * x)
  let sy := Real.sin (2 * y)
  let sz := Real.sin (2 * z)
  have hcx_nn : 0 ≤ cx := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z], by linarith⟩
  have hcy_nn : 0 ≤ cy := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z], by linarith⟩
  have hcz_nn : 0 ≤ cz := by
    rcases abs_le.mp hzy with ⟨hz1, hz2⟩
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcx_le1 : cx ≤ 1 := Real.cos_le_one _
  have hcy_le1 : cy ≤ 1 := Real.cos_le_one _
  have hcz_le1 : cz ≤ 1 := Real.cos_le_one _
  have hsx_nn : 0 ≤ sx := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z])
    (by linarith [Real.pi_pos])
  have hsy_nn : 0 ≤ sy := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z])
    (by linarith [Real.pi_pos])
  have hsx_sq : sx ^ 2 = 1 - cx ^ 2 := Real.sin_sq (2 * x)
  have hsy_sq : sy ^ 2 = 1 - cy ^ 2 := Real.sin_sq (2 * y)
  have hsz_sq : sz ^ 2 = 1 - cz ^ 2 := Real.sin_sq (2 * z)
  let C : ℝ := cx * cy * cz
  let S : ℝ := sx * sy * sz
  have hC_nn : 0 ≤ C := by positivity
  have hS_bound : |S| ≤ 1 - cy * cz := by
    have h1 : |sx| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |S| ≤ sy * |sz| := by
      dsimp only [S]
      rw [abs_mul, abs_mul, abs_of_nonneg hsy_nn, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hsy_nn (abs_nonneg sz)) h1
    have h3 : cy * cz + sy * |sz| ≤ 1 := by
      rcases le_or_gt 0 sz with hsz | hsz
      · rw [abs_of_nonneg hsz, ← Real.cos_sub]; exact Real.cos_le_one _
      · rw [abs_of_neg hsz]
        have : cy * cz + sy * -sz = Real.cos (2 * y + 2 * z) := by
          rw [Real.cos_add]; ring
        rw [this]; exact Real.cos_le_one _
    linarith
  have hrad_neg : 0 ≤ 1 - cy * cz - S := by linarith [(abs_le.mp hS_bound).2]
  have hrad_pos : 0 ≤ 1 - cy * cz + S := by linarith [(abs_le.mp hS_bound).1]
  let u₁ : ℝ := Real.sqrt (1 - cy * cz - S)
  let v₂ : ℝ := Real.sqrt (1 - cy * cz + S)
  let A : ℝ := u₁ * v₂
  let D : ℝ := Real.sqrt (cx ^ 2 + (cy - cz) ^ 2)
  have hu₁_sq : u₁ ^ 2 = 1 - cy * cz - S := Real.sq_sqrt hrad_neg
  have hv₂_sq : v₂ ^ 2 = 1 - cy * cz + S := Real.sq_sqrt hrad_pos
  have hA_nn : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = cx ^ 2 + (cy - cz) ^ 2 := Real.sq_sqrt (by positivity)
  have hA_sq : A ^ 2 = (cy - cz) ^ 2 + cx ^ 2 * sy ^ 2 * sz ^ 2 := by
    dsimp only [A]
    rw [mul_pow, hu₁_sq, hv₂_sq]
    dsimp only [S]
    have h1 : (1 - cy * cz - sx * sy * sz) * (1 - cy * cz + sx * sy * sz) =
        (1 - cy * cz) ^ 2 - sx ^ 2 * sy ^ 2 * sz ^ 2 := by ring
    have h2 : (1 - cy * cz) ^ 2 - (cy - cz) ^ 2 = (1 - cy ^ 2) * (1 - cz ^ 2) := by ring
    rw [h1, hsx_sq]
    rw [← hsy_sq, ← hsz_sq] at h2
    linarith
  have hA_le_D : A ≤ D := by
    have hsy1 : sy ^ 2 ≤ 1 := by nlinarith only [hsy_sq, sq_nonneg cy]
    have hsz1 : sz ^ 2 ≤ 1 := by nlinarith only [hsz_sq, sq_nonneg cz]
    have hprod : sy ^ 2 * sz ^ 2 ≤ 1 := by nlinarith only [hsy1, hsz1, sq_nonneg sy, sq_nonneg sz]
    have hsq : A ^ 2 ≤ D ^ 2 := by
      rw [hA_sq, hD_sq]
      nlinarith only [hprod, sq_nonneg cx]
    nlinarith only [hA_nn, hD_nn, hsq]
  have hcx_le_cycz : cx ≤ cy * cz := by
    have hle : Real.cos (2 * x) ≤ Real.cos (2 * y + 2 * |z|) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [abs_nonneg z]) (by linarith [Real.pi_pos])
        (by linarith)
    have hcos_add : Real.cos (2 * y + 2 * |z|) = cy * cz - sy * Real.sin (2 * |z|) := by
      rw [Real.cos_add]
      have hcz_abs : Real.cos (2 * |z|) = cz := by
        rcases le_or_gt 0 z with hz | hz
        · rw [abs_of_nonneg hz]
        · rw [abs_of_neg hz]; simp [cz]
      rw [hcz_abs]
    have hsin_nn : 0 ≤ Real.sin (2 * |z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z]) (by linarith [Real.pi_pos])
    dsimp only [cx]; nlinarith only [hle, hcos_add, hsy_nn, hsin_nn]
  have hD_le_AC : D ≤ A + C := by
    have h1 : D ^ 2 - A ^ 2 - C ^ 2 = cx ^ 2 * (cy ^ 2 * sz ^ 2 + cz ^ 2 * sy ^ 2) := by
      rw [hD_sq, hA_sq]
      dsimp only [C]
      linear_combination -cx ^ 2 * hsy_sq - cx ^ 2 * (cy ^ 2 + sy ^ 2) * hsz_sq
    have hdiff_nn : 0 ≤ D ^ 2 - A ^ 2 - C ^ 2 := by rw [h1]; positivity
    have hdiff_yz : cy ^ 2 * sz ^ 2 - cz ^ 2 * sy ^ 2 = (cy - cz) * (cy + cz) := by
      linear_combination cy ^ 2 * hsz_sq - cz ^ 2 * hsy_sq
    have hfact : (2 * A * C) ^ 2 - (D ^ 2 - A ^ 2 - C ^ 2) ^ 2 =
        cx ^ 2 * (cy - cz) ^ 2 * ((2 * cy * cz - cx * (cy + cz)) *
          (2 * cy * cz + cx * (cy + cz))) := by
      rw [h1]
      have hAC : (2 * A * C) ^ 2 = 4 * A ^ 2 * C ^ 2 := by ring
      rw [hAC, hA_sq]
      dsimp only [C]
      have hstep : 4 * ((cy - cz) ^ 2 + cx ^ 2 * sy ^ 2 * sz ^ 2) * (cx * cy * cz) ^ 2 -
          (cx ^ 2 * (cy ^ 2 * sz ^ 2 + cz ^ 2 * sy ^ 2)) ^ 2 =
          4 * cx ^ 2 * cy ^ 2 * cz ^ 2 * (cy - cz) ^ 2 -
            cx ^ 4 * (cy ^ 2 * sz ^ 2 - cz ^ 2 * sy ^ 2) ^ 2 := by ring
      rw [hstep, hdiff_yz]; ring
    have h2cycz : cx * (cy + cz) ≤ 2 * cy * cz := by
      nlinarith only [hcx_nn, hcy_le1, hcz_le1, hcx_le_cycz]
    have hsq_le : (D ^ 2 - A ^ 2 - C ^ 2) ^ 2 ≤ (2 * A * C) ^ 2 := by
      have h1' : 0 ≤ 2 * cy * cz - cx * (cy + cz) := by linarith
      have h2' : 0 ≤ 2 * cy * cz + cx * (cy + cz) := by positivity
      have hpos : 0 ≤ cx ^ 2 * (cy - cz) ^ 2 * ((2 * cy * cz - cx * (cy + cz)) *
          (2 * cy * cz + cx * (cy + cz))) := by positivity
      linarith
    have hlin : D ^ 2 - A ^ 2 - C ^ 2 ≤ 2 * A * C := by
      nlinarith only [hdiff_nn, mul_nonneg hA_nn hC_nn, hsq_le]
    nlinarith only [hD_nn, hA_nn, hC_nn, hlin]
  let t : ℝ := A - D
  have ht_pos : 0 ≤ 2 * C + 2 * t := by dsimp only [t]; linarith
  have ht_neg : 0 ≤ 2 * C - 2 * t := by dsimp only [t]; linarith
  let sp : ℝ := Real.sqrt (2 * C + 2 * t)
  let sm : ℝ := Real.sqrt (2 * C - 2 * t)
  let u₂ : ℝ := (sp + sm) / 2
  let v₁ : ℝ := (sp - sm) / 2
  have hu₂v₁_sq : u₂ ^ 2 + v₁ ^ 2 = 2 * C := by
    dsimp only [u₂, v₁]
    have h1 : sp ^ 2 = 2 * C + 2 * t := Real.sq_sqrt ht_pos
    have h2 : sm ^ 2 = 2 * C - 2 * t := Real.sq_sqrt ht_neg
    linarith [show ((sp + sm) / 2) ^ 2 + ((sp - sm) / 2) ^ 2 = (sp ^ 2 + sm ^ 2) / 2 by ring]
  have hu₂v₁_mul : u₂ * v₁ = t := by
    dsimp only [u₂, v₁]
    have h1 : sp ^ 2 = 2 * C + 2 * t := Real.sq_sqrt ht_pos
    have h2 : sm ^ 2 = 2 * C - 2 * t := Real.sq_sqrt ht_neg
    linarith [show ((sp + sm) / 2) * ((sp - sm) / 2) = (sp ^ 2 - sm ^ 2) / 4 by ring]
  have hdet2 : u₁ * v₂ - u₂ * v₁ = D := by
    dsimp only [A, t] at hu₂v₁_mul ⊢; linarith
  let r₁ : ℝ := 1 - u₁ ^ 2 - u₂ ^ 2
  let r₂ : ℝ := 1 - v₁ ^ 2 - v₂ ^ 2
  let c : ℝ := u₁ * v₁ + u₂ * v₂
  have hdet_nn : 0 ≤ r₁ * r₂ - c ^ 2 := by
    have hlag : r₁ * r₂ - c ^ 2 = 1 - (u₁ ^ 2 + v₂ ^ 2) - (u₂ ^ 2 + v₁ ^ 2) +
        (u₁ * v₂ - u₂ * v₁) ^ 2 := by dsimp only [r₁, r₂, c]; ring
    rw [hlag, hu₁_sq, hv₂_sq, hu₂v₁_sq, hdet2, hD_sq]
    have htrig : 1 - (1 - cy * cz - S + (1 - cy * cz + S)) - 2 * C + (cx ^ 2 + (cy - cz) ^ 2) =
        (2 + 2 * (Real.cos (4 * x) + Real.cos (4 * y) + Real.cos (4 * z)) -
          8 * cx * cy * cz) / 4 := by
      have c4x : Real.cos (4 * x) = 2 * cx ^ 2 - 1 := by
        have : 4 * x = 2 * (2 * x) := by ring
        rw [this, Real.cos_two_mul]
      have c4y : Real.cos (4 * y) = 2 * cy ^ 2 - 1 := by
        have : 4 * y = 2 * (2 * y) := by ring
        rw [this, Real.cos_two_mul]
      have c4z : Real.cos (4 * z) = 2 * cz ^ 2 - 1 := by
        have : 4 * z = 2 * (2 * z) := by ring
        rw [this, Real.cos_two_mul]
      rw [c4x, c4y, c4z]; dsimp only [C]; ring
    rw [htrig, trig_obstruction_identity]
    have heven : 16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
        Real.sin (x - y + z) * Real.sin (x - y - z) =
        16 * Real.sin (x + y + |z|) * Real.sin (x + y - |z|) *
          Real.sin (x - y + |z|) * Real.sin (x - y - |z|) := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz]; ring_nf
    rw [heven]
    have hpi := Real.pi_pos
    have hs1 : 0 ≤ Real.sin (x + y + |z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z]) (by linarith)
    have hs2 : 0 ≤ Real.sin (x + y - |z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z]) (by linarith [abs_nonneg z])
    have hs3 : 0 ≤ Real.sin (x - y + |z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg z]) (by linarith)
    have hs4 : 0 ≤ Real.sin (x - y - |z|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_nonneg z])
    positivity
  have hsum_nn : 0 ≤ r₁ + r₂ := by
    have h : r₁ + r₂ = 2 * cy * cz * (1 - cx) := by
      dsimp only [r₁, r₂]
      linarith [hu₁_sq, hv₂_sq, hu₂v₁_sq, show C = cx * cy * cz from rfl]
    rw [h]
    have h1 : 0 ≤ 1 - cx := by linarith
    positivity
  have hr₁_nn : 0 ≤ r₁ := by nlinarith only [hsum_nn, hdet_nn, sq_nonneg c]
  have hr₂_nn : 0 ≤ r₂ := by nlinarith only [hsum_nn, hdet_nn, sq_nonneg c]
  have exists_uv03 : ∃ u₀ u₃ v₀ v₃ : ℝ,
      u₀ ^ 2 + u₃ ^ 2 = r₁ ∧ v₀ ^ 2 + v₃ ^ 2 = r₂ ∧ u₀ * v₀ + u₃ * v₃ = -c := by
    by_cases hr1 : r₁ = 0
    · have hc0 : c = 0 := by
        rw [hr1, zero_mul, zero_sub] at hdet_nn
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg c))
      refine ⟨0, 0, Real.sqrt r₂, 0, by simp [hr1], by simp [Real.sq_sqrt hr₂_nn], by simp [hc0]⟩
    · have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr₁_nn (Ne.symm hr1)
      have hrad : 0 ≤ r₂ - c ^ 2 / r₁ := by
        rw [sub_nonneg, div_le_iff₀ hr1_pos]; linarith
      refine ⟨Real.sqrt r₁, 0, -c / Real.sqrt r₁, Real.sqrt (r₂ - c ^ 2 / r₁), ?_, ?_, ?_⟩
      · simp [Real.sq_sqrt hr₁_nn]
      · have hs_ne : Real.sqrt r₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr1_pos)
        rw [div_pow, neg_sq, Real.sq_sqrt hr₁_nn, Real.sq_sqrt hrad]; ring
      · have hs_ne : Real.sqrt r₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr1_pos)
        simp only [zero_mul, add_zero]
        field_simp [hs_ne]
  obtain ⟨u₀, u₃, v₀, v₃, hu03, hv03, huv03⟩ := exists_uv03
  let u : Fin 4 → ℝ := ![u₀, u₁, u₂, u₃]
  let v : Fin 4 → ℝ := ![v₀, v₁, v₂, v₃]
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    dsimp only [u]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [r₁] at hu03; linarith
  have hv_norm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [r₂] at hv03; linarith
  have huv_orth : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
    dsimp only [u, v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [c] at huv03; linarith
  obtain ⟨O, hO, hO1, hO2⟩ := exists_so4_rows12 u v hu_norm hv_norm huv_orth
  obtain ⟨S₀, S₁, hS₀, hS₁, hOS⟩ := exists_specialUnitary_kron_of_specialOrthogonal hO
  let S₀g : Gate 1 := gate1OfFin2 S₀ (specialUnitaryGroup_le_unitaryGroup hS₀)
  let S₁g : Gate 1 := gate1OfFin2 S₁ (specialUnitaryGroup_le_unitaryGroup hS₁)
  let Vg : Gate 2 := sqisw * kroneckerGate S₀g S₁g * sqisw
  let V : Matrix (Fin 4) (Fin 4) ℂ := sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix
  have hV_su : V ∈ specialUnitaryGroup (Fin 4) ℂ := by
    have hK_su : kronFin2 S₀ S₁ ∈ specialUnitaryGroup (Fin 4) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · have hK : kronFin2 S₀ S₁ =
            (gate2EquivUnitaryFin4 (kroneckerGate S₀g S₁g) : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [gate2EquivUnitaryFin4_kroneckerGate, gate1EquivUnitaryFin2_gate1OfFin2,
            gate1EquivUnitaryFin2_gate1OfFin2]
        rw [hK]; exact (gate2EquivUnitaryFin4 _).2
      · rw [det_kronFin2, (mem_specialUnitaryGroup_iff.mp hS₀).2,
          (mem_specialUnitaryGroup_iff.mp hS₁).2]; norm_num
    exact mul_mem (mul_mem sqiswMatrix_mem_specialUnitaryGroup hK_su)
      sqiswMatrix_mem_specialUnitaryGroup
  obtain ⟨htr_re, htr_im, he2_re⟩ := makhlin_two_sqisw_invariants hO hOS
  obtain ⟨k', ⟨hk'W, A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g', hg', hV_kak⟩, _⟩ :=
    kak_decomposition hV_su
  have hk'_eq : k' = (x, y, z) := by
    obtain ⟨OB, hOB, hM_kak⟩ := makhlinMatrix_kak_form hA₀ hA₁ hB₀ hB₁ g' k'
    rw [← hV_kak] at hM_kak
    let w₁ : Fin 4 → ℂ := fun j => g' ^ 2 * Complex.exp (I * (magicAngles k' j : ℂ)) ^ 2
    let w₂ : Fin 4 → ℂ := fun j => Complex.exp (I * (magicAngles (x, y, z) j : ℂ)) ^ 2
    have htr_pow (m : ℕ) : ((makhlinMatrix V) ^ m).trace = ∑ j : Fin 4, w₁ j ^ m := by
      have hOBt : OB.map ((↑) : ℝ → ℂ) * (OB.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
        have h1 := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOB.1
        have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
        rw [ofReal_map_mul_td, ofReal_map_one_td] at h2; exact h2
      have hOBt' : (OB.map ((↑) : ℝ → ℂ))ᵀ * OB.map ((↑) : ℝ → ℂ) = 1 := by
        have h1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hOB.1
        have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
        rw [ofReal_map_mul_td, ofReal_map_one_td] at h2; exact h2
      have hdiag : g' ^ 2 • (magicDiag k' * magicDiag k') = Matrix.diagonal w₁ := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [w₁, magicDiag_eq, Matrix.diagonal_mul_diagonal, sq]
        · simp [magicDiag_eq, Matrix.diagonal_mul_diagonal, hij]
      have hM_diag : makhlinMatrix V =
          (OB.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal w₁ * OB.map ((↑) : ℝ → ℂ) := by
        rw [hM_kak, ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
      have hpow : (makhlinMatrix V) ^ m =
          (OB.map ((↑) : ℝ → ℂ))ᵀ * (Matrix.diagonal w₁) ^ m * OB.map ((↑) : ℝ → ℂ) := by
        rw [hM_diag]
        induction m with
        | zero => simp [hOBt']
        | succ r ihr =>
          rw [pow_succ, ihr, pow_succ]
          calc
            (OB.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal w₁ ^ r * OB.map ((↑) : ℝ → ℂ) *
                ((OB.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal w₁ * OB.map ((↑) : ℝ → ℂ))
                = (OB.map ((↑) : ℝ → ℂ))ᵀ * Matrix.diagonal w₁ ^ r *
                    (OB.map ((↑) : ℝ → ℂ) * (OB.map ((↑) : ℝ → ℂ))ᵀ) *
                    Matrix.diagonal w₁ * OB.map ((↑) : ℝ → ℂ) := by simp only [Matrix.mul_assoc]
            _ = (OB.map ((↑) : ℝ → ℂ))ᵀ * (Matrix.diagonal w₁ ^ r * Matrix.diagonal w₁) *
                  OB.map ((↑) : ℝ → ℂ) := by rw [hOBt, mul_one]; simp only [Matrix.mul_assoc]
      rw [hpow, Matrix.trace_mul_cycle, hOBt, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp only [Pi.pow_apply]
    have htr_k (m : ℕ) :
        ((makhlinMatrix (canonicalMatrix (x, y, z))) ^ m).trace = ∑ j : Fin 4, w₂ j ^ m := by
      have hM : makhlinMatrix (canonicalMatrix (x, y, z)) = Matrix.diagonal w₂ := by
        rw [makhlinMatrix_eq, canonicalMatrix_eq_magicQ_mul_magicDiag]
        have h1 : star magicQ * (magicQ * magicDiag (x, y, z) * star magicQ) * magicQ =
            magicDiag (x, y, z) := by
          calc
            star magicQ * (magicQ * magicDiag (x, y, z) * star magicQ) * magicQ
                = (star magicQ * magicQ) * magicDiag (x, y, z) * (star magicQ * magicQ) := by
                  simp only [Matrix.mul_assoc]
            _ = magicDiag (x, y, z) := by rw [star_magicQ_mul_magicQ, one_mul, mul_one]
        rw [h1, show (magicDiag (x, y, z))ᵀ = magicDiag (x, y, z) by simp [magicDiag_eq]]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [w₂, magicDiag_eq, sq]
        · simp [magicDiag_eq, hij]
      rw [hM, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp only [Pi.pow_apply]
    have hexp_u (r : ℝ) :
        Complex.exp (I * (r : ℂ)) ^ 2 * star (Complex.exp (I * (r : ℂ)) ^ 2) = 1 := by
      rw [star_pow, ← mul_pow, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : I * (r : ℂ) + (starRingEnd ℂ) (I * (r : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero, one_pow]
    have hn₁ (j : Fin 4) : w₁ j * star (w₁ j) = 1 := by
      dsimp only [w₁]
      rw [star_mul']
      have hg2 : g' ^ 2 * star (g' ^ 2) = 1 := by rcases hg' with rfl | rfl <;> simp
      calc
        g' ^ 2 * Complex.exp (I * ↑(magicAngles k' j)) ^ 2 *
            (star (g' ^ 2) * star (Complex.exp (I * ↑(magicAngles k' j)) ^ 2))
            = (g' ^ 2 * star (g' ^ 2)) * (Complex.exp (I * ↑(magicAngles k' j)) ^ 2 *
                star (Complex.exp (I * ↑(magicAngles k' j)) ^ 2)) := by ring
        _ = 1 := by rw [hg2, hexp_u, mul_one]
    have hn₂ (j : Fin 4) : w₂ j * star (w₂ j) = 1 := hexp_u _
    have hprod_magic (q : ℝ × ℝ × ℝ) :
        Complex.exp (I * (magicAngles q 0 : ℂ)) ^ 2 *
        Complex.exp (I * (magicAngles q 1 : ℂ)) ^ 2 *
        Complex.exp (I * (magicAngles q 2 : ℂ)) ^ 2 *
        Complex.exp (I * (magicAngles q 3 : ℂ)) ^ 2 = 1 := by
      simp only [sq, ← Complex.exp_add, magicAngles_zero, magicAngles_one, magicAngles_two,
        magicAngles_three]
      have h0 : I * (↑q.1 - ↑q.2.1 + ↑q.2.2) + I * (↑q.1 - ↑q.2.1 + ↑q.2.2) +
          (I * (↑q.1 + ↑q.2.1 - ↑q.2.2) + I * (↑q.1 + ↑q.2.1 - ↑q.2.2)) +
          (I * (-↑q.1 - ↑q.2.1 - ↑q.2.2) + I * (-↑q.1 - ↑q.2.1 - ↑q.2.2)) +
          (I * (-↑q.1 + ↑q.2.1 + ↑q.2.2) + I * (-↑q.1 + ↑q.2.1 + ↑q.2.2)) = 0 := by ring
      push_cast; rw [h0, Complex.exp_zero]
    have hp₁ : w₁ 0 * w₁ 1 * w₁ 2 * w₁ 3 = 1 := by
      dsimp only [w₁]
      have hg8 : (g' ^ 2) ^ 4 = 1 := by
        rcases hg' with rfl | rfl
        · simp
        · norm_num [pow_succ]
      calc
        g' ^ 2 * Complex.exp (I * ↑(magicAngles k' 0)) ^ 2 *
          (g' ^ 2 * Complex.exp (I * ↑(magicAngles k' 1)) ^ 2) *
          (g' ^ 2 * Complex.exp (I * ↑(magicAngles k' 2)) ^ 2) *
          (g' ^ 2 * Complex.exp (I * ↑(magicAngles k' 3)) ^ 2)
            = (g' ^ 2) ^ 4 * (Complex.exp (I * ↑(magicAngles k' 0)) ^ 2 *
                Complex.exp (I * ↑(magicAngles k' 1)) ^ 2 *
                Complex.exp (I * ↑(magicAngles k' 2)) ^ 2 *
                Complex.exp (I * ↑(magicAngles k' 3)) ^ 2) := by ring
        _ = 1 := by rw [hg8, hprod_magic, mul_one]
    have hp₂ : w₂ 0 * w₂ 1 * w₂ 2 * w₂ 3 = 1 := hprod_magic (x, y, z)
    have he₁ : w₁ 0 + w₁ 1 + w₁ 2 + w₁ 3 = w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 := by
      have h1 : w₁ 0 + w₁ 1 + w₁ 2 + w₁ 3 = (makhlinMatrix V).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_pow 1).symm
      have h2 : w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 = (makhlinMatrix (canonicalMatrix (x, y, z))).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_k 1).symm
      have h3 : (makhlinMatrix (canonicalMatrix (x, y, z))).trace =
          ((4 * C : ℝ) : ℂ) + I * ((4 * S : ℝ) : ℂ) := by
        have hM : makhlinMatrix (canonicalMatrix (x, y, z)) =
            magicDiag (x, y, z) * magicDiag (x, y, z) := by
          rw [makhlinMatrix_eq, canonicalMatrix_eq_magicQ_mul_magicDiag]
          have h1' : star magicQ * (magicQ * magicDiag (x, y, z) * star magicQ) * magicQ =
              magicDiag (x, y, z) := by
            calc
              star magicQ * (magicQ * magicDiag (x, y, z) * star magicQ) * magicQ
                  = (star magicQ * magicQ) * magicDiag (x, y, z) * (star magicQ * magicQ) := by
                    simp only [Matrix.mul_assoc]
              _ = magicDiag (x, y, z) := by rw [star_magicQ_mul_magicQ, one_mul, mul_one]
          rw [h1', show (magicDiag (x, y, z))ᵀ = magicDiag (x, y, z) by simp [magicDiag_eq]]
        rw [hM, trace_magicDiag_sq]; dsimp only [C, S, cx, cy, cz, sx, sy, sz]; ring_nf
      rw [h1, h2, h3]
      apply Complex.ext
      · rw [htr_re]
        simp only [hO1, hO2, u, v, Matrix.cons_val_one, Matrix.cons_val, add_re, ofReal_re,
          mul_re, I_re, zero_mul, I_im, ofReal_im, one_mul, sub_zero, add_zero]
        linarith [hu₂v₁_sq]
      · rw [htr_im]
        simp only [hO1, hO2, u, v, Matrix.cons_val_one, Matrix.cons_val, add_im, ofReal_im,
          mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]
        linarith [hu₁_sq, hv₂_sq]
    have he₂_re : (w₁ 0 * w₁ 1 + w₁ 0 * w₁ 2 + w₁ 0 * w₁ 3 +
        w₁ 1 * w₁ 2 + w₁ 1 * w₁ 3 + w₁ 2 * w₁ 3).re =
        (w₂ 0 * w₂ 1 + w₂ 0 * w₂ 2 + w₂ 0 * w₂ 3 +
        w₂ 1 * w₂ 2 + w₂ 1 * w₂ 3 + w₂ 2 * w₂ 3).re := by
      have hid (w : Fin 4 → ℂ) :
          w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3 =
          ((w 0 + w 1 + w 2 + w 3) ^ 2 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)) / 2 := by ring
      rw [hid w₁, hid w₂]
      have h1a : w₁ 0 + w₁ 1 + w₁ 2 + w₁ 3 = (makhlinMatrix V).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_pow 1).symm
      have h1b : w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 + w₁ 3 ^ 2 = ((makhlinMatrix V) ^ 2).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_pow 2).symm
      have h2a : w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 = (makhlinMatrix (canonicalMatrix (x, y, z))).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_k 1).symm
      have h2b : w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2 + w₂ 3 ^ 2 =
          ((makhlinMatrix (canonicalMatrix (x, y, z))) ^ 2).trace := by
        simpa [Fin.sum_univ_four, add_assoc] using (htr_k 2).symm
      rw [h1a, h1b, h2a, h2b, he2_re]
      simp only [hO1, hO2, u, v, Matrix.cons_val_one, Matrix.cons_val]
      have hinv := trace_invariants_of_kak (one_mem _) (one_mem _) (one_mem _) (one_mem _)
        (Or.inl rfl) (show canonicalMatrix (x, y, z) =
          (1 : ℂ) • (kronFin2 1 1 * canonicalMatrix (x, y, z) * kronFin2 1 1) by
          simp [kronFin2_one_one_td])
      have h2re : (((makhlinMatrix (canonicalMatrix (x, y, z))).trace ^ 2 -
          ((makhlinMatrix (canonicalMatrix (x, y, z))) ^ 2).trace) / 2).re =
          2 * (Real.cos (4 * x) + Real.cos (4 * y) + Real.cos (4 * z)) := by
        have h := hinv.1
        simp only [div_ofNat_re] at h ⊢
        linarith
      rw [h2re]
      have c4x : Real.cos (4 * x) = 2 * cx ^ 2 - 1 := by
        have : 4 * x = 2 * (2 * x) := by ring
        rw [this, Real.cos_two_mul]
      have c4y : Real.cos (4 * y) = 2 * cy ^ 2 - 1 := by
        have : 4 * y = 2 * (2 * y) := by ring
        rw [this, Real.cos_two_mul]
      have c4z : Real.cos (4 * z) = 2 * cz ^ 2 - 1 := by
        have : 4 * z = 2 * (2 * z) := by ring
        rw [this, Real.cos_two_mul]
      rw [c4x, c4y, c4z, hdet2, hD_sq]
      linarith [hu₁_sq, hv₂_sq]
    have hps := power_sums_eq_of_unit_prod_one w₁ w₂ hn₁ hn₂ hp₁ hp₂ he₁ he₂_re
    have hm1 : (makhlinMatrix V).trace = (makhlinMatrix (canonicalMatrix (x, y, z))).trace := by
      simpa only [pow_one] using (htr_pow 1).trans ((hps 1).trans (htr_k 1).symm)
    have hm2 : ((makhlinMatrix V) ^ 2).trace =
        ((makhlinMatrix (canonicalMatrix (x, y, z))) ^ 2).trace := by
      rw [htr_pow 2, htr_k 2]; exact hps 2
    have hm4 : ((makhlinMatrix V) ^ 4).trace =
        ((makhlinMatrix (canonicalMatrix (x, y, z))) ^ 4).trace := by
      rw [htr_pow 4, htr_k 4]; exact hps 4
    have invV := trace_invariants_of_kak hA₀ hA₁ hB₀ hB₁ hg' hV_kak
    have invK := trace_invariants_of_kak (one_mem _) (one_mem _) (one_mem _) (one_mem _)
      (Or.inl rfl) (show canonicalMatrix (x, y, z) =
        (1 : ℂ) • (kronFin2 1 1 * canonicalMatrix (x, y, z) * kronFin2 1 1) by
        simp [kronFin2_one_one_td])
    exact weylChamber_eq_of_invariants hk'W hkW
      (by rw [← invV.1, ← invK.1, hm1, hm2])
      (by rw [← invV.2.1, ← invK.2.1, hm2])
      (by rw [← invV.2.2.1, ← invK.2.2.1, hm2, hm4])
      (by rw [← invV.2.2.2, ← invK.2.2.2, hm1])
  have hloc : LocallyEquiv (canonicalGate (x, y, z)) Vg := by
    apply locallyEquiv_symm
    rw [locallyEquiv_iff]
    have hg_u : g' * star g' = 1 := by rcases hg' with rfl | rfl <;> simp
    have hgA₀ : g' • A₀ ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hg_u,
        one_smul, mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hA₀)]
    refine ⟨gate1OfFin2 (g' • A₀) hgA₀, gate1OfFin2 A₁ (specialUnitaryGroup_le_unitaryGroup hA₁),
      gate1OfFin2 B₀ (specialUnitaryGroup_le_unitaryGroup hB₀),
      gate1OfFin2 B₁ (specialUnitaryGroup_le_unitaryGroup hB₁), ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      Submonoid.coe_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_sqisw,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_canonicalGate,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2]
    have hsm : kronFin2 (g' • A₀) A₁ = g' • kronFin2 A₀ A₁ := by
      ext i j; simp [kronFin2_apply]; ring
    rw [hsm, Matrix.smul_mul, Matrix.smul_mul, ← hk'_eq]
    exact hV_kak
  refine synthesizableBySQiSW_of_locallyEquiv hloc ?_
  have hsq1 : SynthesizableBySQiSW 2 1 sqisw := by
    have h := synthesizableBySQiSW_sqisw_place (wire2 (0 : Fin 2) 1 (by decide))
    rwa [place_sqisw_fin2] at h
  have hmid : SynthesizableBySQiSW 2 0 (kroneckerGate S₀g S₁g) := by
    rw [kroneckerGate_eq_place_mul_place]
    exact synthesizableBySQiSW_mul (synthesizableBySQiSW_place_single 0 S₀g)
      (synthesizableBySQiSW_place_single 1 S₁g)
  simpa using synthesizableBySQiSW_mul (synthesizableBySQiSW_mul hsq1 hmid) hsq1

/-! ### Lemma 3, Parts 2 & 3: 2-`SQiSW` classification and 3-`SQiSW` universality -/

/-- **Lemma 3 (2-`SQiSW` characterization, `main.tex:403-404`)**: A 2-qubit gate `U` can be
synthesized by at most `2` `SQiSW` gates (up to single-qubit gates) if and only if its interaction
coefficients `k(U)` lie in `W' = {k ∈ W | x ≥ y + |z|}`. -/
theorem lemma_3_at_most_two_sqisw_iff (U : Gate 2) :
    SynthesizableBySQiSW 2 2 U ↔ interactionCoeffs U ∈ WeylChamberTwoSQiSW := by
  constructor
  · intro hU
    rw [synthesizableBySQiSW_iff] at hU
    rcases hU with ⟨C, hC, hcnt, rfl⟩
    have hnf := circuit_fin2_normal_form C hC
    have hcases : sqiswCount C = 0 ∨ sqiswCount C = 1 ∨ sqiswCount C = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · obtain ⟨A₀, A₁, hA⟩ := hnf.1 h0
      have hloc : LocallyEquiv (Circuit.matrix C) 1 :=
        (locallyEquiv_iff _ _).mpr ⟨A₀, A₁, 1, 1, by simp [hA, kroneckerGate_one]⟩
      rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc, interactionCoeffs_one,
        mem_weylChamberTwoSQiSW_iff, mem_weylChamber_iff]
      exact ⟨⟨by positivity, le_rfl, by simp, fun _ => le_rfl⟩, by simp⟩
    · have hloc := hnf.2.1 h1
      rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc, interactionCoeffs_sqisw,
        mem_weylChamberTwoSQiSW_iff, mem_weylChamber_iff]
      exact ⟨⟨by linarith [Real.pi_pos], le_rfl, by simp only [abs_zero]; positivity,
        fun h => by linarith [Real.pi_pos]⟩, by simp⟩
    · obtain ⟨B₀, B₁, hloc⟩ := hnf.2.2 h2
      rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc]
      exact interactionCoeffs_mem_W'_of_two_sqisw_form B₀ B₁
  · intro hk
    exact synthesizableBySQiSW_of_locallyEquiv (locallyEquiv_canonicalGate_interactionCoeffs U)
      (exists_two_sqisw_of_mem_W' hk)

private lemma interactionCoeffs_canonicalGate_mem_W'_of_dom {a b c : ℝ}
    (ha : |a| ≤ Real.pi / 4) (hdom : |b| + |c| ≤ |a|) :
    interactionCoeffs (canonicalGate (a, b, c)) ∈ WeylChamberTwoSQiSW := by
  have hb_le : |b| ≤ |a| := by linarith [abs_nonneg c]
  have hc_le : |c| ≤ |a| := by linarith [abs_nonneg b]
  have hstep1 : ∃ s : ℝ, |s| = |c| ∧ WeylEquiv (a, b, c) (|a|, |b|, s) := by
    rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
    · refine ⟨c, rfl, ?_⟩
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0, weylEquiv_iff]
      exact Relation.EqvGen.refl _
    · refine ⟨-c, abs_neg c, ?_⟩
      rw [abs_of_nonneg ha0, abs_of_neg hb0, weylEquiv_iff]
      exact Relation.EqvGen.rel _ _ (WeylEquivStep.negYZ a b c)
    · refine ⟨-c, abs_neg c, ?_⟩
      rw [abs_of_neg ha0, abs_of_nonneg hb0, weylEquiv_iff]
      exact Relation.EqvGen.rel _ _ (WeylEquivStep.negXZ a b c)
    · refine ⟨c, rfl, ?_⟩
      rw [abs_of_neg ha0, abs_of_neg hb0, weylEquiv_iff]
      exact Relation.EqvGen.rel _ _ (WeylEquivStep.negXY a b c)
  obtain ⟨s, hs, hw1⟩ := hstep1
  have hstep2 : ∃ y z : ℝ, y = max |b| |c| ∧ |z| = min |b| |c| ∧
      WeylEquiv (|a|, |b|, s) (|a|, y, z) := by
    by_cases hbc : |c| ≤ |b|
    · refine ⟨|b|, s, (max_eq_left hbc).symm, by rw [hs, min_eq_right hbc],
        (weylEquiv_iff _ _).mpr (Relation.EqvGen.refl _)⟩
    · have hbc' : |b| < |c| := not_le.mp hbc
      have hbc_s : |b| < |s| := by rwa [hs]
      rcases le_or_gt 0 s with hs0 | hs0
      · refine ⟨s, |b|, ?_, ?_, (weylEquiv_iff _ _).mpr
          (Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ _ _ _))⟩
        · rw [← abs_of_nonneg hs0, hs, max_eq_right (le_of_lt hbc')]
        · rw [abs_abs, min_eq_left (le_of_lt hbc')]
      · refine ⟨-s, -|b|, ?_, ?_, ?_⟩
        · rw [← abs_of_neg hs0, hs, max_eq_right (le_of_lt hbc')]
        · rw [abs_neg, abs_abs, min_eq_left (le_of_lt hbc')]
        · rw [weylEquiv_iff]
          exact Relation.EqvGen.trans _ (|a|, s, |b|) _
            (Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ _ _ _))
            (Relation.EqvGen.rel _ _ (WeylEquivStep.negYZ _ _ _))
  obtain ⟨y, z, hy, hz, hw2⟩ := hstep2
  let z' : ℝ := if |a| = Real.pi / 4 then |z| else z
  have hw3 : WeylEquiv (|a|, y, z) (|a|, y, z') := by
    dsimp only [z']
    split_ifs with heq
    · rw [heq]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]; exact (weylEquiv_iff _ _).mpr (Relation.EqvGen.refl _)
      · rw [abs_of_neg hz0, weylEquiv_iff]
        have h1 : Relation.EqvGen WeylEquivStep (Real.pi / 4, y, z) (-(Real.pi / 4), y, z) := by
          have h := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            (WeylEquivStep.shiftX (-(Real.pi / 4)) y z))
          have hadd : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
          rwa [hadd] at h
        have h2 : Relation.EqvGen WeylEquivStep (-(Real.pi / 4), y, z) (Real.pi / 4, y, -z) := by
          simpa using Relation.EqvGen.rel _ _ (WeylEquivStep.negXZ (-(Real.pi / 4)) y z)
        exact Relation.EqvGen.trans _ _ _ h1 h2
    · exact (weylEquiv_iff _ _).mpr (Relation.EqvGen.refl _)
  have hw_tot : WeylEquiv (a, b, c) (|a|, y, z') :=
    (weylEquiv_iff _ _).mpr (Relation.EqvGen.trans _ _ _ ((weylEquiv_iff _ _).mp hw1)
      (Relation.EqvGen.trans _ _ _ ((weylEquiv_iff _ _).mp hw2) ((weylEquiv_iff _ _).mp hw3)))
  have hz'_abs : |z'| = |z| := by
    dsimp only [z']; split_ifs <;> simp
  have hW : (|a|, y, z') ∈ WeylChamber := by
    rw [mem_weylChamber_iff]
    refine ⟨ha, ?_, ?_, ?_⟩
    · rw [hy]; exact max_le hb_le hc_le
    · rw [hz'_abs, hz, hy]; exact min_le_max
    · intro heq; dsimp only at heq; dsimp only [z']
      split_ifs
      exact abs_nonneg z
  have hW' : (|a|, y, z') ∈ WeylChamberTwoSQiSW := by
    rw [mem_weylChamberTwoSQiSW_iff]
    refine ⟨hW, ?_⟩
    rw [hy, hz'_abs, hz, max_add_min]
    exact hdom
  have heq : interactionCoeffs (canonicalGate (a, b, c)) = (|a|, y, z') :=
    (interactionCoeffs_eq_iff hW).mpr
      (locallyEquiv_symm (property_1_locallyEquiv_of_weylEquiv hw_tot))
  rwa [heq]

/-- **Lemma 3 (3-`SQiSW` universality, `main.tex:402`)**: Every 2-qubit gate `U : Gate 2` can be
exactly synthesized using at most `3` `SQiSW` gates and single-qubit gates. -/
theorem lemma_3_at_most_three_sqisw (U : Gate 2) : SynthesizableBySQiSW 2 3 U := by
  refine synthesizableBySQiSW_of_locallyEquiv (locallyEquiv_canonicalGate_interactionCoeffs U) ?_
  set k := interactionCoeffs U
  have hkW : k ∈ WeylChamber := interactionCoeffs_mem_weylChamber U
  by_cases hW' : k ∈ WeylChamberTwoSQiSW
  · exact synthesizableBySQiSW_le (by norm_num) (exists_two_sqisw_of_mem_W' hW')
  · rcases k with ⟨x, y, z⟩
    rcases (mem_weylChamber_iff _).mp hkW with ⟨hx, hyx, hzy, _⟩
    have hlt : x < y + |z| := by
      by_contra hge
      exact hW' ((mem_weylChamberTwoSQiSW_iff _).mpr ⟨hkW, not_lt.mp hge⟩)
    have hsq1 : SynthesizableBySQiSW 2 1 sqisw := by
      have h := synthesizableBySQiSW_sqisw_place (wire2 (0 : Fin 2) 1 (by decide))
      rwa [place_sqisw_fin2] at h
    by_cases hx8 : x ≤ Real.pi / 8
    · have hdecomp : canonicalGate (x, y, z) =
          canonicalGate (-(Real.pi / 8), Real.pi / 8, 0) *
            canonicalGate (x + Real.pi / 8, y - Real.pi / 8, z) := by
        have hk : (x, y, z) =
            (-(Real.pi / 8) + (x + Real.pi / 8), Real.pi / 8 + (y - Real.pi / 8), 0 + z) := by
          ext <;> ring
        conv_lhs => rw [hk]
        exact (canonicalGate_add (-(Real.pi / 8), Real.pi / 8, 0)
          (x + Real.pi / 8, y - Real.pi / 8, z)).symm
      have h1_loc : LocallyEquiv (canonicalGate (-(Real.pi / 8), Real.pi / 8, 0)) sqisw := by
        rw [← canonicalGate_sqisw]
        refine property_1_locallyEquiv_of_weylEquiv ((weylEquiv_iff _ _).mpr ?_)
        simpa using Relation.EqvGen.rel _ _ (WeylEquivStep.negXZ (Real.pi / 8) (Real.pi / 8) 0)
      have h1 : SynthesizableBySQiSW 2 1 (canonicalGate (-(Real.pi / 8), Real.pi / 8, 0)) :=
        synthesizableBySQiSW_of_locallyEquiv h1_loc hsq1
      have h2_mem : interactionCoeffs (canonicalGate (x + Real.pi / 8, y - Real.pi / 8, z)) ∈
          WeylChamberTwoSQiSW := by
        refine interactionCoeffs_canonicalGate_mem_W'_of_dom ?_ ?_
        · rw [abs_of_nonneg (show 0 ≤ x + Real.pi / 8 by linarith [abs_nonneg z, Real.pi_pos])]
          linarith
        · rw [abs_of_nonneg (show 0 ≤ x + Real.pi / 8 by linarith [abs_nonneg z, Real.pi_pos]),
            abs_of_nonpos (show y - Real.pi / 8 ≤ 0 by linarith)]
          linarith
      have h2 : SynthesizableBySQiSW 2 2 (canonicalGate (x + Real.pi / 8, y - Real.pi / 8, z)) :=
        (lemma_3_at_most_two_sqisw_iff _).mpr h2_mem
      rw [hdecomp]
      exact synthesizableBySQiSW_mul h1 h2
    · have hx8' : Real.pi / 8 < x := not_le.mp hx8
      let σ : ℝ := if 0 ≤ z then 1 else -1
      have hdecomp : canonicalGate (x, y, z) =
          canonicalGate (Real.pi / 8, 0, σ * (Real.pi / 8)) *
            canonicalGate (x - Real.pi / 8, y, z - σ * (Real.pi / 8)) := by
        have hk : (x, y, z) =
            (Real.pi / 8 + (x - Real.pi / 8), 0 + y,
              σ * (Real.pi / 8) + (z - σ * (Real.pi / 8))) := by
          ext <;> ring
        conv_lhs => rw [hk]
        exact (canonicalGate_add (Real.pi / 8, 0, σ * (Real.pi / 8))
          (x - Real.pi / 8, y, z - σ * (Real.pi / 8))).symm
      have h1_loc : LocallyEquiv (canonicalGate (Real.pi / 8, 0, σ * (Real.pi / 8))) sqisw := by
        rw [← canonicalGate_sqisw]
        refine property_1_locallyEquiv_of_weylEquiv ((weylEquiv_iff _ _).mpr ?_)
        dsimp only [σ]
        split_ifs
        · simpa using Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ (Real.pi / 8) (Real.pi / 8) 0)
        · have hneg : Relation.EqvGen WeylEquivStep
              (Real.pi / 8, 0, Real.pi / 8) (Real.pi / 8, 0, -(Real.pi / 8)) := by
            simpa using Relation.EqvGen.rel _ _
              (WeylEquivStep.negYZ (Real.pi / 8) 0 (Real.pi / 8))
          have hsw := Relation.EqvGen.rel _ _ (WeylEquivStep.swapYZ (Real.pi / 8) (Real.pi / 8) 0)
          simpa using Relation.EqvGen.trans _ (Real.pi / 8, 0, Real.pi / 8) _ hsw hneg
      have h1 : SynthesizableBySQiSW 2 1 (canonicalGate (Real.pi / 8, 0, σ * (Real.pi / 8))) :=
        synthesizableBySQiSW_of_locallyEquiv h1_loc hsq1
      have hswap_loc : LocallyEquiv (canonicalGate (x - Real.pi / 8, y, z - σ * (Real.pi / 8)))
          (canonicalGate (y, x - Real.pi / 8, z - σ * (Real.pi / 8))) :=
        locallyEquiv_symm (property_1_locallyEquiv_of_weylEquiv
          ((weylEquiv_iff _ _).mpr (Relation.EqvGen.rel _ _ (WeylEquivStep.swapXY _ _ _))))
      have h2_mem : interactionCoeffs (canonicalGate (y, x - Real.pi / 8, z - σ * (Real.pi / 8))) ∈
          WeylChamberTwoSQiSW := by
        refine interactionCoeffs_canonicalGate_mem_W'_of_dom ?_ ?_
        · rw [abs_of_nonneg (show 0 ≤ y by linarith [abs_nonneg z])]; linarith
        · have habs_c : |z - σ * (Real.pi / 8)| = |(|z| - Real.pi / 8)| := by
            dsimp only [σ]; split_ifs with hz
            · rw [abs_of_nonneg hz, one_mul]
            · have hz' : z < 0 := not_le.mp hz
              rw [abs_of_neg hz', ← abs_neg (z - -1 * (Real.pi / 8))]
              congr 1; ring
          rw [abs_of_nonneg (show 0 ≤ y by linarith [abs_nonneg z]),
            abs_of_nonneg (show 0 ≤ x - Real.pi / 8 by linarith), habs_c]
          rcases le_or_gt (Real.pi / 8) |z| with hz8 | hz8
          · rw [abs_of_nonneg (show 0 ≤ |z| - Real.pi / 8 by linarith)]; linarith
          · rw [abs_of_nonpos (show |z| - Real.pi / 8 ≤ 0 by linarith)]; linarith
      have h2 : SynthesizableBySQiSW 2 2
          (canonicalGate (x - Real.pi / 8, y, z - σ * (Real.pi / 8))) :=
        synthesizableBySQiSW_of_locallyEquiv hswap_loc
          ((lemma_3_at_most_two_sqisw_iff _).mpr h2_mem)
      rw [hdecomp]
      exact synthesizableBySQiSW_mul h1 h2

/-- `SWAP` cannot be synthesized by at most `2` `SQiSW` gates (`k(SWAP) = (π/4, π/4, π/4) ∉ W'`).
Used to refute the literal `n = 2` case of Theorem 2 (`main.tex:152`). -/
theorem not_synthesizableBySQiSW_two_swap : ¬ SynthesizableBySQiSW 2 2 swap := by
  rw [lemma_3_at_most_two_sqisw_iff, interactionCoeffs_swap, mem_weylChamberTwoSQiSW_iff]
  rintro ⟨_, hle⟩
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hle
  linarith [Real.pi_pos]

/-! ### Lemma 6: 2 `SQiSW` + 1 diagonal gate decomposition (`main.tex:472-581`) -/

private lemma makhlinMatrix_rzz_shift (θ : ℝ) (U : Matrix (Fin 4) (Fin 4) ℂ) :
    makhlinMatrix (rzzMatrix (-2 * (θ + Real.pi / 2)) * U) =
      - makhlinMatrix (rzzMatrix (-2 * θ) * U) := by
  have hrzz : rzzMatrix (-2 * (θ + Real.pi / 2)) = I • (pauliZZ * rzzMatrix (-2 * θ)) := by
    have hpi1 : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      push_cast; rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    have hpi2 : Complex.exp (-(I * ((Real.pi / 2 : ℝ) : ℂ))) = -I := by
      rw [Complex.exp_neg, hpi1]; simp
    have h00 : Complex.exp (-(I * (-(2 * ((θ : ℂ) + ↑Real.pi / 2)) / 2))) =
        I * Complex.exp (-(I * (-(2 * (θ : ℂ)) / 2))) := by
      have h : -(I * (-(2 * ((θ : ℂ) + ↑Real.pi / 2)) / 2)) =
          -(I * (-(2 * (θ : ℂ)) / 2)) + I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.exp_add, hpi1]; ring
    have h11 : Complex.exp (I * (-(2 * ((θ : ℂ) + ↑Real.pi / 2)) / 2)) =
        -(I * Complex.exp (I * (-(2 * (θ : ℂ)) / 2))) := by
      have h : I * (-(2 * ((θ : ℂ) + ↑Real.pi / 2)) / 2) =
          I * (-(2 * (θ : ℂ)) / 2) + -(I * ((Real.pi / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h, Complex.exp_add, hpi2]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rzzMatrix_apply, pauliZZ_eq, kronFin2_apply, matZ_apply, Matrix.mul_apply, h00, h11]
  have hS₀ : (I • matZ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matZ_apply, Matrix.mul_apply, star_apply]
    · rw [Matrix.det_fin_two]; simp [matZ_apply]
  have hS₁ : (-I • matZ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matZ_apply, Matrix.mul_apply, star_apply]
    · rw [Matrix.det_fin_two]; simp [matZ_apply]
  have hpzz : pauliZZ = kronFin2 (I • matZ) (-I • matZ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZZ_eq, kronFin2_apply, matZ_apply]
  obtain ⟨O, hO, hOzz⟩ := exists_specialOrthogonal_of_specialUnitary_kron hS₀ hS₁
  rw [← hpzz] at hOzz
  have hOtO : (O.map ((↑) : ℝ → ℂ))ᵀ * O.map ((↑) : ℝ → ℂ) = 1 := by
    have h1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO.1
    have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
    rw [ofReal_map_mul_td, ofReal_map_one_td] at h2; exact h2
  rw [hrzz, Matrix.smul_mul, Matrix.mul_assoc, makhlinMatrix_eq, makhlinMatrix_eq]
  have hstep : star magicQ * (I • (pauliZZ * (rzzMatrix (-2 * θ) * U))) * magicQ =
      I • (O.map ((↑) : ℝ → ℂ) * (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      star magicQ * (pauliZZ * (rzzMatrix (-2 * θ) * U)) * magicQ
          = star magicQ * pauliZZ * (magicQ * star magicQ) * (rzzMatrix (-2 * θ) * U) * magicQ := by
            rw [magicQ_mul_star_magicQ]; simp only [mul_one, Matrix.mul_assoc]
      _ = (star magicQ * pauliZZ * magicQ) * (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ) := by
            simp only [Matrix.mul_assoc]
      _ = O.map ((↑) : ℝ → ℂ) * (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ) := by rw [hOzz]
  rw [hstep, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I,
    neg_one_smul, Matrix.transpose_mul]
  congr 1
  calc
    (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ)ᵀ * (O.map ((↑) : ℝ → ℂ))ᵀ *
        (O.map ((↑) : ℝ → ℂ) * (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ))
        = (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ)ᵀ *
            ((O.map ((↑) : ℝ → ℂ))ᵀ * O.map ((↑) : ℝ → ℂ)) *
            (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ) := by simp only [Matrix.mul_assoc]
    _ = (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ)ᵀ *
          (star magicQ * (rzzMatrix (-2 * θ) * U) * magicQ) := by rw [hOtO, mul_one]

/-- **Lemma 6 (`main.tex:472-581`, diagonal on left)**: Every 2-qubit gate `U : Gate 2` factors as
`U = D * V` where `D : Gate 2` is diagonal (`IsDiagonalGate D`) and `V : Gate 2` is synthesizable by
at most `2` `SQiSW` gates (corresponding to the diagram in Lemma 6 with `Δ` on the rightmost side,
as circuit composition multiplies right-to-left). -/
theorem lemma_6_two_sqisw_and_diagonal_left (U : Gate 2) :
    ∃ (D V : Gate 2), IsDiagonalGate D ∧ SynthesizableBySQiSW 2 2 V ∧ U = D * V := by
  obtain ⟨φ, hUφ⟩ := exists_phase_mul_mem_specialUnitaryGroup (gate2EquivUnitaryFin4 U).2
  let U₀ : Matrix (Fin 4) (Fin 4) ℂ :=
    Complex.exp (I * (φ : ℂ)) • (gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ)
  let f : ℝ → ℝ := fun θ => (makhlinMatrix (rzzMatrix (-2 * θ) * U₀)).trace.im
  have hf_cont : Continuous f := by
    have hrzz_cont (i j : Fin 4) : Continuous (fun θ : ℝ => rzzMatrix (-2 * θ) i j) := by
      simp only [rzzMatrix_apply]
      split_ifs
      · fun_prop
      · fun_prop
      · exact continuous_const
    have hmat_cont (i j : Fin 4) :
        Continuous (fun θ : ℝ => makhlinMatrix (rzzMatrix (-2 * θ) * U₀) i j) := by
      simp only [makhlinMatrix_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      have h1 (a b : Fin 4) : Continuous (fun θ : ℝ =>
          (star magicQ * (rzzMatrix (-2 * θ) * U₀) * magicQ) a b) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]
        have h2 (c d : Fin 4) : Continuous (fun θ : ℝ => rzzMatrix (-2 * θ) c d) := hrzz_cont c d
        fun_prop
      have h3 (a b : Fin 4) : Continuous (fun θ : ℝ =>
          (star magicQ * (rzzMatrix (-2 * θ) * U₀) * magicQ) a b) := h1 a b
      fun_prop
    dsimp only [f]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    exact Complex.continuous_im.comp (by fun_prop)
  have hf_shift : f (Real.pi / 2) = -f 0 := by
    have h := makhlinMatrix_rzz_shift 0 U₀
    simp only [zero_add, mul_zero] at h
    dsimp only [f]
    simp only [mul_zero]
    rw [h, Matrix.trace_neg, Complex.neg_im]
  have hexists_zero : ∃ θ₀ : ℝ, f θ₀ = 0 := by
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    rcases le_or_gt (f 0) 0 with h0 | h0
    · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := ⟨h0, by linarith⟩
      obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc hpi2 hf_cont.continuousOn hmem
      exact ⟨θ₀, hθ₀⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := ⟨by linarith, le_of_lt h0⟩
      obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc' hpi2 hf_cont.continuousOn hmem
      exact ⟨θ₀, hθ₀⟩
  obtain ⟨θ₀, hθ₀⟩ := hexists_zero
  let D : Gate 2 := rzz (2 * θ₀)
  let V : Gate 2 := rzz (-2 * θ₀) * U
  have hUV : U = D * V := by
    dsimp only [D, V]
    rw [← mul_assoc]
    have hrr : rzz (2 * θ₀) * rzz (-2 * θ₀) = 1 := by
      apply gate2EquivUnitaryFin4.injective
      apply Subtype.ext
      rw [map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one, gate2EquivUnitaryFin4_rzz,
        gate2EquivUnitaryFin4_rzz]
      have h0 : -(I * (θ₀ : ℂ)) + -(I * (-(2 * (θ₀ : ℂ)) / 2)) = 0 := by ring
      have h1 : I * (θ₀ : ℂ) + I * (-(2 * (θ₀ : ℂ)) / 2) = 0 := by ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rzzMatrix_apply, Matrix.mul_apply, ← Complex.exp_add, h0, h1]
    rw [hrr, one_mul]
  have hW_su : rzzMatrix (-2 * θ₀) * U₀ ∈ specialUnitaryGroup (Fin 4) ℂ := by
    have hrzz_su : rzzMatrix (-2 * θ₀) ∈ specialUnitaryGroup (Fin 4) ℂ := by
      have h : rzzMatrix (-2 * θ₀) = canonicalMatrix (0, 0, θ₀) := by
        have hc := congrArg (fun X => (gate2EquivUnitaryFin4 X : Matrix (Fin 4) (Fin 4) ℂ))
          (canonicalGate_rzz (-2 * θ₀))
        simp only [gate2EquivUnitaryFin4_canonicalGate, gate2EquivUnitaryFin4_rzz] at hc
        rw [← hc]; congr 1; ext <;> ring
      rw [h]; exact canonicalMatrix_mem_specialUnitaryGroup _
    exact mul_mem hrzz_su hUφ
  obtain ⟨k, ⟨hkW, A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, g, hg, hW_kak⟩, _⟩ :=
    kak_decomposition hW_su
  have hk_eq : interactionCoeffs V = k := by
    rw [interactionCoeffs_eq_iff hkW, locallyEquiv_iff]
    let c : ℂ := Complex.exp (I * ((-φ : ℝ) : ℂ)) * g
    have hc_u : c * star c = 1 := by
      dsimp only [c]
      rw [star_mul']
      have he : Complex.exp (I * ((-φ : ℝ) : ℂ)) *
          star (Complex.exp (I * ((-φ : ℝ) : ℂ))) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : I * ((-φ : ℝ) : ℂ) + (starRingEnd ℂ) (I * ((-φ : ℝ) : ℂ)) = 0 := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      have hg_u : g * star g = 1 := by rcases hg with rfl | rfl <;> simp
      calc
        Complex.exp (I * ↑(-φ)) * g * (star (Complex.exp (I * ↑(-φ))) * star g)
            = (Complex.exp (I * ↑(-φ)) * star (Complex.exp (I * ↑(-φ)))) * (g * star g) := by ring
        _ = 1 := by rw [he, hg_u, mul_one]
    have hcA₀ : c • A₀ ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_u,
        one_smul, mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hA₀)]
    refine ⟨gate1OfFin2 (c • A₀) hcA₀, gate1OfFin2 A₁ (specialUnitaryGroup_le_unitaryGroup hA₁),
      gate1OfFin2 B₀ (specialUnitaryGroup_le_unitaryGroup hB₀),
      gate1OfFin2 B₁ (specialUnitaryGroup_le_unitaryGroup hB₁), ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      gate2EquivUnitaryFin4_rzz, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_canonicalGate,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2]
    have hsm : kronFin2 (c • A₀) A₁ = c • kronFin2 A₀ A₁ := by
      ext i j; simp [kronFin2_apply]; ring
    rw [hsm, Matrix.smul_mul, Matrix.smul_mul]
    dsimp only [c]
    rw [← smul_smul, ← hW_kak]
    dsimp only [U₀]
    rw [Matrix.mul_smul, smul_smul, ← Complex.exp_add]
    have h0 : I * ((-φ : ℝ) : ℂ) + I * (φ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  have hk_W' : k ∈ WeylChamberTwoSQiSW := by
    rw [mem_weylChamberTwoSQiSW_iff]
    refine ⟨hkW, ?_⟩
    obtain ⟨OB, hOB, hM_kak⟩ := makhlinMatrix_kak_form hA₀ hA₁ hB₀ hB₁ g k
    rw [← hW_kak] at hM_kak
    have htr : (makhlinMatrix (rzzMatrix (-2 * θ₀) * U₀)).trace =
        g ^ 2 * (magicDiag k * magicDiag k).trace := by
      rw [hM_kak, Matrix.trace_smul]
      have hOBt : OB.map ((↑) : ℝ → ℂ) * (OB.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
        have h1 := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOB.1
        have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
        rw [ofReal_map_mul_td, ofReal_map_one_td] at h2; exact h2
      rw [Matrix.trace_mul_cycle, hOBt, one_mul]; rfl
    have hsin0 : Real.sin (2 * k.1) * Real.sin (2 * k.2.1) * Real.sin (2 * k.2.2) = 0 := by
      rw [trace_magicDiag_sq] at htr
      have him := congrArg Complex.im htr
      dsimp only [f] at hθ₀
      rw [hθ₀] at him
      rcases hg with rfl | rfl
      · simp only [one_pow, one_mul, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re,
          one_mul, zero_add] at him
        linarith
      · simp only [I_sq, neg_one_mul, neg_im, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im,
          ofReal_re, one_mul, zero_add] at him
        linarith
    rcases k with ⟨x, y, z⟩
    rcases (mem_weylChamber_iff _).mp hkW with ⟨hx, hyx, hzy, _⟩
    dsimp only at hsin0 ⊢
    rcases mul_eq_zero.mp hsin0 with hxy | hz0
    · rcases mul_eq_zero.mp hxy with hx0 | hy0
      · have hx_zero : x = 0 := by
          by_contra hne
          have hpos : 0 < 2 * x := by
            have := lt_of_le_of_ne (show 0 ≤ x by linarith [abs_nonneg z]) (Ne.symm hne)
            linarith
          have hlt : 2 * x < Real.pi := by linarith [Real.pi_pos]
          exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt) hx0
        have hy_zero : y = 0 := by linarith [abs_nonneg z]
        have hz_zero : |z| = 0 := by linarith [abs_nonneg z]
        linarith
      · have hy_zero : y = 0 := by
          by_contra hne
          have hpos : 0 < 2 * y := by
            have := lt_of_le_of_ne (show 0 ≤ y by linarith [abs_nonneg z]) (Ne.symm hne)
            linarith
          have hlt : 2 * y < Real.pi := by linarith [Real.pi_pos]
          exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt) hy0
        have hz_zero : |z| = 0 := by linarith [abs_nonneg z]
        linarith
    · have hz_zero : z = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hzneg | hzpos
        · have hpos : 0 < -(2 * z) := by linarith
          have hlt : -(2 * z) < Real.pi := by
            have := (abs_le.mp hzy).1; linarith [Real.pi_pos]
          have h := Real.sin_pos_of_pos_of_lt_pi hpos hlt
          rw [Real.sin_neg] at h; linarith
        · have hlt : 2 * z < Real.pi := by
            have := (abs_le.mp hzy).2; linarith [Real.pi_pos]
          exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt) hz0
      rw [hz_zero, abs_zero, add_zero]
      exact hyx
  refine ⟨D, V, isDiagonalGate_rzz (2 * θ₀), ?_, hUV⟩
  rw [lemma_3_at_most_two_sqisw_iff, hk_eq]
  exact hk_W'

/-- **Lemma 6 (diagonal on right)**: Every 2-qubit gate `U : Gate 2` factors as `U = V * D` where
`D : Gate 2` is diagonal (`IsDiagonalGate D`) and `V : Gate 2` is synthesizable by at most `2`
`SQiSW` gates. -/
theorem lemma_6_two_sqisw_and_diagonal_right (U : Gate 2) :
    ∃ (V D : Gate 2), SynthesizableBySQiSW 2 2 V ∧ IsDiagonalGate D ∧ U = V * D := by
  obtain ⟨D', V', hD', hV', hstar⟩ := lemma_6_two_sqisw_and_diagonal_left (star U)
  refine ⟨star V', star D', synthesizableBySQiSW_star hV', ?_, ?_⟩
  · rw [isDiagonalGate_iff] at hD' ⊢
    intro y x hyx
    change star ((D' : Matrix _ _ ℂ) x y) = 0
    rw [hD' x y hyx.symm, star_zero]
  · calc
      U = star (star U) := (star_star U).symm
      _ = star (D' * V') := by rw [hstar]
      _ = star V' * star D' := star_mul D' V'

/-! ### 2-`SQiSW` synthesis of diagonal, `CNOT`, `CZ`, and `Δ · muxRy` (`main.tex:587-708`) -/

/-- Every 2-qubit diagonal unitary gate factors as `(A₀ ⊗ A₁) · R_{zz}(θ)` (hence is locally
equivalent to `R_{zz}(θ)`, `main.tex:589-608`). -/
theorem exists_rzz_of_isDiagonalGate {D : Gate 2} (hD : IsDiagonalGate D) :
    ∃ (A₀ A₁ : Gate 1) (θ : ℝ), D = kroneckerGate A₀ A₁ * rzz θ := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := gate2EquivUnitaryFin4 D
  have hM_diag (i j : Fin 4) (hij : i ≠ j) : M i j = 0 := by
    dsimp only [M]
    rw [gate2EquivUnitaryFin4_apply]
    exact (isDiagonalGate_iff D).mp hD _ _ fun h => hij (bit2EquivFin4.symm.injective h)
  have hM_norm (i : Fin 4) : ‖M i i‖ = 1 := by
    have hu := congrFun (congrFun (mem_unitaryGroup_iff.mp (gate2EquivUnitaryFin4 D).2) i) i
    simp only [Matrix.mul_apply, star_apply, Matrix.one_apply_eq] at hu
    change ∑ j : Fin 4, M i j * (starRingEnd ℂ) (M i j) = 1 at hu
    rw [Finset.sum_eq_single i] at hu
    · have hre := congrArg Complex.re hu
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      nlinarith only [norm_nonneg (M i i), hre]
    · intro k _ hk; rw [hM_diag i k (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  let α : Fin 4 → ℝ := fun i => Complex.arg (M i i)
  have hM_exp (i : Fin 4) : M i i = Complex.exp (I * (α i : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (M i i)
    rw [hM_norm i, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  let φ : ℝ := (α 0 + α 1 + α 2 + α 3) / 4
  let a : ℝ := (-α 0 - α 1 + α 2 + α 3) / 2
  let b : ℝ := (-α 0 + α 1 - α 2 + α 3) / 2
  let θ : ℝ := (-α 0 + α 1 + α 2 - α 3) / 2
  refine ⟨gatePhase φ * gateRz a, gateRz b, θ, ?_⟩
  apply gate2EquivUnitaryFin4.injective
  apply Subtype.ext
  rw [map_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_kroneckerGate,
    gate2EquivUnitaryFin4_rzz, map_mul, Submonoid.coe_mul, gate1EquivUnitaryFin2_gatePhase,
    gate1EquivUnitaryFin2_gateRz, gate1EquivUnitaryFin2_gateRz]
  have h0 : I * (φ : ℂ) + -(I * (a / 2)) + -(I * (b / 2)) + -(I * (θ / 2)) = I * (α 0 : ℂ) := by
    dsimp only [φ, a, b, θ]; push_cast; ring
  have h1 : I * (φ : ℂ) + -(I * (a / 2)) + I * (b / 2) + I * (θ / 2) = I * (α 1 : ℂ) := by
    dsimp only [φ, a, b, θ]; push_cast; ring
  have h2 : I * (φ : ℂ) + I * (a / 2) + -(I * (b / 2)) + I * (θ / 2) = I * (α 2 : ℂ) := by
    dsimp only [φ, a, b, θ]; push_cast; ring
  have h3 : I * (φ : ℂ) + I * (a / 2) + I * (b / 2) + -(I * (θ / 2)) = I * (α 3 : ℂ) := by
    dsimp only [φ, a, b, θ]; push_cast; ring
  ext i j
  by_cases hij : i = j
  · subst hij
    change M i i = _
    rw [hM_exp i]
    fin_cases i <;>
      simp [kronFin2_apply, matPhase_apply, matRz_apply, rzzMatrix_apply, Matrix.mul_apply,
        ← Complex.exp_add, h0, h1, h2, h3]
  · change M i j = _
    rw [hM_diag i j hij]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [kronFin2_apply, matPhase_apply, matRz_apply, rzzMatrix_apply, Matrix.mul_apply]

/-- Every 2-qubit diagonal gate can be synthesized by at most `2` `SQiSW` gates (`main.tex:608`). -/
theorem synthesizableBySQiSW_two_of_isDiagonalGate {D : Gate 2} (hD : IsDiagonalGate D) :
    SynthesizableBySQiSW 2 2 D := by
  obtain ⟨A₀, A₁, θ, rfl⟩ := exists_rzz_of_isDiagonalGate hD
  have hloc : LocallyEquiv (kroneckerGate A₀ A₁ * rzz θ) (rzz θ) :=
    (locallyEquiv_iff _ _).mpr ⟨A₀, A₁, 1, 1, by simp [kroneckerGate_one]⟩
  rw [lemma_3_at_most_two_sqisw_iff, (locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc]
  exact interactionCoeffs_rzz_mem_W' θ

/-- `CNOT` can be synthesized by at most `2` `SQiSW` gates (`main.tex:712`, Fig. 2). -/
theorem synthesizableBySQiSW_two_cnot : SynthesizableBySQiSW 2 2 Gate.cnot := by
  rw [lemma_3_at_most_two_sqisw_iff, interactionCoeffs_cnot, mem_weylChamberTwoSQiSW_iff,
    mem_weylChamber_iff]
  exact ⟨⟨le_rfl, by positivity, by simp, fun _ => le_rfl⟩,
    by simp only [abs_zero, add_zero]; positivity⟩

/-- `CZ` can be synthesized by at most `2` `SQiSW` gates (`main.tex:712`, Fig. 2). -/
theorem synthesizableBySQiSW_two_cz : SynthesizableBySQiSW 2 2 cz :=
  synthesizableBySQiSW_two_of_isDiagonalGate isDiagonalGate_cz

private lemma star_multiplexorRy_two (θ : (Fin 1 → Bool) → ℝ) :
    star (multiplexorRy θ) = multiplexorRy (fun c => -(θ c)) := by
  have hgateRy_entry (r : ℝ) (a b : Fin 1 → Bool) :
      (gateRy r : Matrix _ _ ℂ) a b = matRy r (bit1EquivFin2 a) (bit1EquivFin2 b) := by
    rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRy]
  have hconj_cos (r : ℝ) : (starRingEnd ℂ) (Complex.cos ((r : ℂ) / 2)) =
      Complex.cos ((r : ℂ) / 2) := by
    rw [show ((r : ℂ) / 2) = (((r / 2 : ℝ) : ℂ)) by push_cast; rfl, ← Complex.ofReal_cos,
      Complex.conj_ofReal]
  have hconj_sin (r : ℝ) : (starRingEnd ℂ) (Complex.sin ((r : ℂ) / 2)) =
      Complex.sin ((r : ℂ) / 2) := by
    rw [show ((r : ℂ) / 2) = (((r / 2 : ℝ) : ℂ)) by push_cast; rfl, ← Complex.ofReal_sin,
      Complex.conj_ofReal]
  apply Subtype.ext
  ext y x
  change star ((multiplexorRy θ : Matrix _ _ ℂ) x y) = _
  rw [multiplexorRy_eq, multiplexorRy_eq, multiplexor_apply, multiplexor_apply]
  have hiff : (bitSplitEquiv 1 1 x).1 = (bitSplitEquiv 1 1 y).1 ↔
      (bitSplitEquiv 1 1 y).1 = (bitSplitEquiv 1 1 x).1 := eq_comm
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rw [← h, hgateRy_entry, hgateRy_entry]
    generalize bit1EquivFin2 (bitSplitEquiv 1 1 y).2 = a
    generalize bit1EquivFin2 (bitSplitEquiv 1 1 x).2 = b
    fin_cases a <;> fin_cases b <;> simp [matRy_apply, neg_div, hconj_cos, hconj_sin]
  · simp

/-- Every 2-qubit gate of the form `D * multiplexorRy θ` (where `D` is diagonal) is locally
equivalent to a diagonal gate and hence synthesizable by at most `2` `SQiSW` gates
(`main.tex:610-708`, used for `V₅` and `V₆` in Theorem 1). -/
theorem synthesizableBySQiSW_two_diag_mul_muxRy {D : Gate 2} (hD : IsDiagonalGate D)
    (θ : (Fin 1 → Bool) → ℝ) : SynthesizableBySQiSW 2 2 (D * multiplexorRy θ) := by
  obtain ⟨A₀, A₁, φ, rfl⟩ := exists_rzz_of_isDiagonalGate hD
  let θ₀ : ℝ := θ (fun _ => false)
  let θ₁ : ℝ := θ (fun _ => true)
  let W : Matrix (Fin 2) (Fin 2) ℂ := matRz (-2 * φ) * matRy (θ₁ - θ₀)
  have hW_u : W ∈ unitaryGroup (Fin 2) ℂ :=
    mul_mem (matRz_mem_unitaryGroup _) (matRy_mem_unitaryGroup _)
  have : IsStarNormal W := by
    refine ⟨?_⟩
    change star W * W = W * star W
    rw [mem_unitaryGroup_iff'.mp hW_u, mem_unitaryGroup_iff.mp hW_u]
  obtain ⟨V, hV_u, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal W
  let Δ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, d 0, d 1]
  have hΔ_u : Δ ∈ unitaryGroup (Fin 4) ℂ := by
    have hd_u : Matrix.diagonal d ∈ unitaryGroup (Fin 2) ℂ := by
      rw [← hdiag]
      exact mul_mem (mul_mem (Unitary.star_mem hV_u) hW_u) hV_u
    have hd_norm (k : Fin 2) : d k * (starRingEnd ℂ) (d k) = 1 := by
      have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hd_u) k) k
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Matrix.one_apply_eq] at h
      rw [Finset.sum_eq_single k] at h
      · simpa using h
      · intro r _ hr; simp [Ne.symm hr]
      · intro h'; exact absurd (Finset.mem_univ k) h'
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Δ, Matrix.mul_apply, Fin.sum_univ_four, star_apply, hd_norm 0, hd_norm 1]
  let Δg : Gate 2 := gate2OfFin4 Δ hΔ_u
  have hΔ_diag : IsDiagonalGate Δg := by
    rw [isDiagonalGate_iff]
    intro y x hyx
    rw [gate2_apply_eq_fin4]
    dsimp only [Δg]
    rw [gate2EquivUnitaryFin4_gate2OfFin4]
    exact Matrix.diagonal_apply_ne _ fun h => hyx (bit2EquivFin4.injective h)
  have hloc : LocallyEquiv (kroneckerGate A₀ A₁ * rzz φ * multiplexorRy θ) Δg := by
    let Vg : Gate 1 := gate1OfFin2 V hV_u
    have hV_eq : star V * W * V = Matrix.diagonal d := hdiag
    have hW_eq : W = V * Matrix.diagonal d * star V := by
      have h1 := mem_unitaryGroup_iff.mp hV_u
      calc
        W = (V * star V) * W * (V * star V) := by rw [h1, one_mul, mul_one]
        _ = V * (star V * W * V) * star V := by simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal d * star V := by rw [hV_eq]
    rw [locallyEquiv_iff]
    refine ⟨A₀, A₁ * gateRz φ * Vg, 1, star Vg * gateRy θ₀, ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      Submonoid.coe_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_rzz, gate2EquivUnitaryFin4_gate2OfFin4]
    have hmul_left :
        kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
          (gate1EquivUnitaryFin2 (A₁ * gateRz φ * Vg) : Matrix _ _ ℂ) =
        kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
          (gate1EquivUnitaryFin2 A₁ : Matrix _ _ ℂ) *
        kronFin2 1 (matRz φ * V) := by
      rw [kronFin2_mul, mul_one, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        gate1EquivUnitaryFin2_gateRz, gate1EquivUnitaryFin2_gate1OfFin2, Matrix.mul_assoc]
    have hstarV : (gate1EquivUnitaryFin2 (star Vg) : Matrix (Fin 2) (Fin 2) ℂ) = star V := by
      rw [gate1EquivUnitaryFin2_star, gate1EquivUnitaryFin2_gate1OfFin2]
    have hmux_mat : (gate2EquivUnitaryFin4 (multiplexorRy θ) : Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.of fun i j =>
          if i.val / 2 = j.val / 2 then
            (if i.val / 2 = 0 then matRy θ₀ else matRy θ₁)
              ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
          else 0 := by
      have hgateRy_entry (r : ℝ) (a b : Fin 1 → Bool) :
          (gateRy r : Matrix _ _ ℂ) a b = matRy r (bit1EquivFin2 a) (bit1EquivFin2 b) := by
        rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRy]
      have hs1 (k : Fin 4) : (bitSplitEquiv 1 1 (bit2EquivFin4.symm k)).1 =
          fun _ => (k.val / 2 == 1) := by
        ext x
        have hx0 : x = 0 := Subsingleton.elim _ _
        subst hx0
        have hsp := congrFun (congrArg Prod.fst (bitSplitEquiv_apply (s := 1) (d := 1)
          (bit2EquivFin4.symm k))) 0
        rw [hsp]; dsimp only; rw [bit2EquivFin4_symm_apply]
        fin_cases k <;> decide
      have hs2 (k : Fin 4) : (bitSplitEquiv 1 1 (bit2EquivFin4.symm k)).2 =
          fun _ => (k.val % 2 == 1) := by
        ext x
        have hx0 : x = 0 := Subsingleton.elim _ _
        subst hx0
        have hsp := congrFun (congrArg Prod.snd (bitSplitEquiv_apply (s := 1) (d := 1)
          (bit2EquivFin4.symm k))) 0
        rw [hsp]; dsimp only; rw [bit2EquivFin4_symm_apply]
        fin_cases k <;> decide
      have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
        intro h; exact Bool.noConfusion (congrFun h 0)
      ext i j
      rw [gate2EquivUnitaryFin4_apply, multiplexorRy_eq, multiplexor_apply, hs1, hs1, hs2, hs2]
      fin_cases i <;> fin_cases j <;>
        simp [hgateRy_entry, bit1EquivFin2_apply, θ₀, θ₁, htf, htf.symm]
    have hrz_add (a b : ℝ) : matRz a * matRz b = matRz (a + b) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matRz_apply, Matrix.mul_apply, ← Complex.exp_add] <;>
        congr 1 <;> ring
    have hry_add (a b : ℝ) : matRy a * matRy b = matRy (a + b) := by
      have harg : (a + b) / 2 = a / 2 + b / 2 := by ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [matRy_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, harg, Real.cos_add, Real.sin_add,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
    have hblock_top : (matRz φ * V) * (1 * (star V * matRy θ₀)) = matRz φ * matRy θ₀ := by
      rw [one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, mem_unitaryGroup_iff.mp hV_u, one_mul]
    have hblock_bot : (matRz φ * V) * (Matrix.diagonal d * (star V * matRy θ₀)) =
        matRz (-φ) * matRy θ₁ := by
      calc
        matRz φ * V * (Matrix.diagonal d * (star V * matRy θ₀))
            = matRz φ * (V * Matrix.diagonal d * star V) * matRy θ₀ := by
              simp only [Matrix.mul_assoc]
        _ = matRz φ * (matRz (-2 * φ) * matRy (θ₁ - θ₀)) * matRy θ₀ := by rw [← hW_eq]
        _ = (matRz φ * matRz (-2 * φ)) * (matRy (θ₁ - θ₀) * matRy θ₀) := by
              simp only [Matrix.mul_assoc]
        _ = matRz (-φ) * matRy θ₁ := by rw [hrz_add, hry_add]; congr 2 <;> ring
    have hrz_rzz : rzzMatrix φ = Matrix.of fun i j =>
        if i.val / 2 = j.val / 2 then
          (if i.val / 2 = 0 then matRz φ else matRz (-φ))
            ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
        else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rzzMatrix_apply, matRz_apply] <;> ring_nf
    have hblk_mul (X₀ Y₀ X₁ Y₁ : Matrix (Fin 2) (Fin 2) ℂ) :
        (Matrix.of fun i j : Fin 4 =>
          if i.val / 2 = j.val / 2 then
            (if i.val / 2 = 0 then X₀ else X₁) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
          else 0) *
        (Matrix.of fun i j : Fin 4 =>
          if i.val / 2 = j.val / 2 then
            (if i.val / 2 = 0 then Y₀ else Y₁) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
          else 0) =
        Matrix.of fun i j : Fin 4 =>
          if i.val / 2 = j.val / 2 then
            (if i.val / 2 = 0 then X₀ * Y₀ else X₁ * Y₁) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
          else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    have hkron_blk (X : Matrix (Fin 2) (Fin 2) ℂ) :
        kronFin2 1 X = Matrix.of fun i j : Fin 4 =>
          if i.val / 2 = j.val / 2 then
            (if i.val / 2 = 0 then X else X) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
          else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, Matrix.one_apply]
    have hΔ_blk : Δ = Matrix.of fun i j : Fin 4 =>
        if i.val / 2 = j.val / 2 then
          (if i.val / 2 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else Matrix.diagonal d)
            ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
        else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Δ]
    have hcore : rzzMatrix φ *
        (gate2EquivUnitaryFin4 (multiplexorRy θ) : Matrix (Fin 4) (Fin 4) ℂ) =
        kronFin2 1 (matRz φ * V) * (Δ * kronFin2 1 (star V * matRy θ₀)) := by
      rw [hmux_mat, hrz_rzz, hkron_blk, hkron_blk, hΔ_blk, hblk_mul, hblk_mul, hblk_mul,
        hblock_top, hblock_bot]
    rw [hmul_left, map_one, Submonoid.coe_one, map_mul, Submonoid.coe_mul, hstarV,
      gate1EquivUnitaryFin2_gateRy]
    calc
      kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
            (gate1EquivUnitaryFin2 A₁ : Matrix _ _ ℂ) *
          rzzMatrix φ * (gate2EquivUnitaryFin4 (multiplexorRy θ) : Matrix (Fin 4) (Fin 4) ℂ)
          = kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
              (gate1EquivUnitaryFin2 A₁ : Matrix _ _ ℂ) *
            (rzzMatrix φ * (gate2EquivUnitaryFin4 (multiplexorRy θ) : Matrix (Fin 4) (Fin 4) ℂ)) :=
              Matrix.mul_assoc _ _ _
      _ = kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
            (gate1EquivUnitaryFin2 A₁ : Matrix _ _ ℂ) *
            (kronFin2 1 (matRz φ * V) * (Δ * kronFin2 1 (star V * matRy θ₀))) := by rw [hcore]
      _ = kronFin2 (gate1EquivUnitaryFin2 A₀ : Matrix _ _ ℂ)
            (gate1EquivUnitaryFin2 A₁ : Matrix _ _ ℂ) *
            kronFin2 1 (matRz φ * V) * Δ * kronFin2 1 (star V * matRy θ₀) := by
              simp only [Matrix.mul_assoc]
  exact synthesizableBySQiSW_of_locallyEquiv hloc
    (synthesizableBySQiSW_two_of_isDiagonalGate hΔ_diag)

/-- Symmetric version of `synthesizableBySQiSW_two_diag_mul_muxRy`: `multiplexorRy θ * D` is
synthesizable by at most `2` `SQiSW` gates (`main.tex:610-644`). -/
theorem synthesizableBySQiSW_two_muxRy_mul_diag {D : Gate 2} (hD : IsDiagonalGate D)
    (θ : (Fin 1 → Bool) → ℝ) : SynthesizableBySQiSW 2 2 (multiplexorRy θ * D) := by
  have hstarD : IsDiagonalGate (star D) := by
    rw [isDiagonalGate_iff] at hD ⊢
    intro y x hyx
    change star ((D : Matrix _ _ ℂ) x y) = 0
    rw [hD x y hyx.symm, star_zero]
  have h1 := synthesizableBySQiSW_star
    (synthesizableBySQiSW_two_diag_mul_muxRy hstarD (fun c => -(θ c)))
  rwa [star_mul, ← star_multiplexorRy_two θ, star_star, star_star] at h1

/-- Qubit-swapped version (`control = q[1]`, `target = q[0]`):
`D * (swap * multiplexorRy θ * swap)` is synthesizable by at most `2` `SQiSW` gates. -/
theorem synthesizableBySQiSW_two_diag_mul_swap_muxRy {D : Gate 2} (hD : IsDiagonalGate D)
    (θ : (Fin 1 → Bool) → ℝ) :
    SynthesizableBySQiSW 2 2 (D * (swap * multiplexorRy θ * swap)) := by
  have hswap2 : swap * swap = 1 := by
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one, gate2EquivUnitaryFin4_swap]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapMatrix_apply, Matrix.mul_apply]
  have hD' : IsDiagonalGate (swap * D * swap) := by
    rw [swap_conj_eq_place]
    exact isDiagonalGate_place _ hD
  have h1 := synthesizableBySQiSW_two_swap_conj (synthesizableBySQiSW_two_diag_mul_muxRy hD' θ)
  have heq : swap * (swap * D * swap * multiplexorRy θ) * swap =
      D * (swap * multiplexorRy θ * swap) := by
    calc
      swap * (swap * D * swap * multiplexorRy θ) * swap
          = (swap * swap) * D * (swap * multiplexorRy θ * swap) := by simp only [mul_assoc]
      _ = D * (swap * multiplexorRy θ * swap) := by rw [hswap2, one_mul]
  rwa [heq] at h1

/-- Qubit-swapped and reversed version (`control = q[1]`, `target = q[0]`):
`(swap * multiplexorRy θ * swap) * D` is synthesizable by at most `2` `SQiSW` gates. -/
theorem synthesizableBySQiSW_two_swap_muxRy_mul_diag {D : Gate 2} (hD : IsDiagonalGate D)
    (θ : (Fin 1 → Bool) → ℝ) :
    SynthesizableBySQiSW 2 2 ((swap * multiplexorRy θ * swap) * D) := by
  have hswap_star : star swap = swap := by
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [gate2EquivUnitaryFin4_star, gate2EquivUnitaryFin4_swap]
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatrix_apply, star_apply]
  have hstarD : IsDiagonalGate (star D) := by
    rw [isDiagonalGate_iff] at hD ⊢
    intro y x hyx
    change star ((D : Matrix _ _ ℂ) x y) = 0
    rw [hD x y hyx.symm, star_zero]
  have h1 := synthesizableBySQiSW_star
    (synthesizableBySQiSW_two_diag_mul_swap_muxRy hstarD (fun c => -(θ c)))
  have heq : star (star D * (swap * multiplexorRy (fun c => -(θ c)) * swap)) =
      swap * multiplexorRy θ * swap * D := by
    rw [star_mul, star_mul, star_mul, hswap_star, star_star, ← star_multiplexorRy_two θ, star_star]
    simp only [mul_assoc]
  rwa [heq] at h1

end Papers.arxiv_2412_14828
