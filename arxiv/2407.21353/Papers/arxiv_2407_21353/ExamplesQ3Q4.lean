module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahilo Tanaka, Yu Nakayama, "Infinitely
   many new renormalization group flows between Virasoro minimal models from non-invertible
   symmetries", arXiv:2407.21353 (v3), https://arxiv.org/abs/2407.21353. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21353.RGFlows
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Explicit Examples for $q = 3$ and $q = 4$

Formalizes Sections 4.1 and 4.2 of Tanaka--Nakayama (`arXiv:2407.21353v3`,
`minimalmodelRGflow.tex:381-560`), covering:

- Section 4.1: $\mathcal{M}(3k + I, 3) \to \mathcal{M}(3k - I, 3)$ parity preservation,
  $L_{(2, 1)}$ anomaly matching, Tables 1 and 2 (`p ∈ {4, 5, 7, 8, 10, 11, 13, 14}`), and
  integer-$k$ and half-integer-$k$ flow chains.
- Section 4.2: $\mathcal{M}(4k + I, 4) \to \mathcal{M}(4k - I, 4)$, the $\mathbb{Z}_2$
  Tambara--Yamagami fusion rules, the $A_3 \cong D_3$ Cartan matrix coincidence via
  `TauCeti.DynkinType`, Table 3 quantum dimensions, Eqs. (26)--(27) and Table 4 weight
  differences and spin contents, and all 6 solid and 3 dashed arrows of Figure 2.

## Source correspondence

- §4.1 (`minimalmodelRGflow.tex:381-419`): `totient_three`, `q_three_rg_parity`,
  `kacWeight_M_p_3_diff`, `qdim_M_p_3_L21`, `spinContent_M_p_3_L21`, `tableM3_values`,
  `tablespin3_values`, `flow_M10_3_to_M8_3`, `flow_M8_3_to_M4_3`, `flow_M7_3_to_M5_3`,
  `flow_M10_3_to_M5_3_to_M4_3`.
- §4.2 (`minimalmodelRGflow.tex:425-560`): `totient_four`, `M_p_4_TY_fusion`,
  `orbifold_self_dual_q_iff`, `cartanMatrix_D_three_eq_A_three`, `qdim_firstRow_two_M_p_4`,
  `qdim_firstRow_three_M_p_4`, `tableMp4_values`, `weightDiffSet_M_p_4_L21`,
  `spinContent_M_p_4_L21`, `spinContent_M_p_4_L31`, `table1_spinContent`, `table1_weightDiffs`,
  `fig2_solid_flows_invariant`, `fig2_dashed_flows_break_duality`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_21353

/-! ### Section 4.1: $\mathcal{M}(3k + I, 3) \to \mathcal{M}(3k - I, 3)$ and Anomaly Matching -/

/-- $\varphi(3) = 2$: there are two distinct integer-$k$ RG flow classes at $q = 3$. -/
theorem totient_three : Nat.totient 3 = 2 := by decide

/-- Integer-$k$ flows at $q = 3$ preserve the parity of $p$. -/
theorem q_three_rg_parity {k I : ℕ} (hI1 : 1 ≤ I) (hI3 : I < 3) (hle : I ≤ 3 * k) :
    (3 * k + I) % 2 = (3 * k - I) % 2 := by
  rcases (by omega : I = 1 ∨ I = 2) with rfl | rfl <;> omega

/-- Conformal weight difference $h_{2, m} - h_{1, m} = (p - 2m) / 4$ in $\mathcal{M}(p, 3)$. -/
theorem kacWeight_M_p_3_diff {p m : ℕ} (hp : 0 < p) :
    kacWeight p 3 2 m - kacWeight p 3 1 m = ((p : ℚ) - 2 * m) / 4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, kacWeight_step_r p 3 1 m hp (by decide)]
  push_cast; ring

private lemma primary_firstRow_two_M_p_3_eq_z2Line {p : ℕ} (hp : 2 ≤ p) :
    Primary.firstRow hp 2 (by omega) (by omega : 2 < 3) =
      Primary.z2Line hp (by omega : 2 ≤ 3) := by rw [Primary.z2Line_def]

/-- Quantum dimension of $L_{(2, 1)}$ in $\mathcal{M}(p, 3)$ (`p ≥ 4`, `gcd(p, 3) = 1`):
`-1` when `p` is odd (anomalous $\mathbb{Z}_2$) and `1` when `p` is even (non-anomalous). -/
theorem qdim_M_p_3_L21 {p : ℕ} (hp : 4 ≤ p) (hp3 : Nat.Coprime p 3) :
    qdim (p := p) (q := 3) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega)) =
      if Odd p then (-1 : ℝ) else 1 := by
  rw [primary_firstRow_two_M_p_3_eq_z2Line]
  rcases Nat.even_or_odd p with hp_ev | hp_odd
  · rw [ite_eq_right_iff.mpr (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hp_ev)),
      qdim_z2Line_eq_one hp3 (by omega) (by omega) (Or.inl hp_ev)]
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_odd hn),
      qdim_z2Line_eq_neg_one hp3 (by omega) (by omega) hp_odd (by decide)]

/-- Spin content of $\mathcal{H}_{L_{(2, 1)}}$ in $\mathcal{M}(p, 3)$ (`p ≥ 4`, `gcd(p, 3) = 1`):
`{1/4, -1/4}` when `p` is odd and `{0, 1/2}` when `p` is even. -/
theorem spinContent_M_p_3_L21 {p : ℕ} (hp : 4 ≤ p) (hp3 : Nat.Coprime p 3) :
    spinContent (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) (by omega : 2 < 3)) =
      if Odd p then
        {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))}
      else
        {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  rw [primary_firstRow_two_M_p_3_eq_z2Line]
  rcases Nat.even_or_odd p with hp_ev | hp_odd
  · rw [ite_eq_right_iff.mpr (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hp_ev)),
      spinContent_z2Line_nonanomalous hp3 (by omega) (by omega) (Or.inl hp_ev)]
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp_odd hn),
      spinContent_z2Line_anomalous hp3 (by omega) (by omega) hp_odd (by decide)]

/-- Table 1: quantum dimensions $d_{(2, 1)}$ in $\mathcal{M}(p, 3)$ for
`p ∈ {4, 5, 7, 8, 10, 11, 13, 14}`. -/
theorem tableM3_values :
    let d21 (p : ℕ) (hp : 4 ≤ p) : ℝ :=
      qdim (p := p) (q := 3) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega))
    d21 4 (by omega) = 1 ∧ d21 5 (by omega) = -1 ∧ d21 7 (by omega) = -1 ∧
      d21 8 (by omega) = 1 ∧ d21 10 (by omega) = 1 ∧ d21 11 (by omega) = -1 ∧
      d21 13 (by omega) = -1 ∧ d21 14 (by omega) = 1 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [qdim_M_p_3_L21 (by decide) (by decide)]; simp [Nat.odd_iff])

/-- Table 2: spin contents of $\mathcal{H}_{L_{(2, 1)}}$ in
$\mathcal{M}(p, 3)$ for `p ∈ {4, 5, 7, 8, 10, 11, 13, 14}`. -/
theorem tablespin3_values :
    let sc21 (p : ℕ) (hp : 4 ≤ p) : Set (AddCircle (1 : ℚ)) :=
      spinContent (Primary.firstRow (p := p) (q := 3) (by omega) 2 (by omega) (by omega))
    let sEven : Set (AddCircle (1 : ℚ)) :=
      {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))}
    let sOdd : Set (AddCircle (1 : ℚ)) :=
      {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))}
    sc21 4 (by omega) = sEven ∧ sc21 5 (by omega) = sOdd ∧ sc21 7 (by omega) = sOdd ∧
      sc21 8 (by omega) = sEven ∧ sc21 10 (by omega) = sEven ∧ sc21 11 (by omega) = sOdd ∧
      sc21 13 (by omega) = sOdd ∧ sc21 14 (by omega) = sEven := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [spinContent_M_p_3_L21 (by decide) (by decide)]; simp [Nat.odd_iff])

/-- Section 4.1 integer-$k$ flow $\mathcal{M}(10, 3) \to \mathcal{M}(8, 3)$ (`k = 3, I = 1`)
induced by $\phi_{(1, 7)}$: decreasing $c_{\mathrm{eff}}$, relevant $h_{(1, 7)} = 3/5$, and
matching `qdim = 1`, `spinContent = {0, 1/2}` on $L_{(2, 1)}$. -/
theorem flow_M10_3_to_M8_3 :
    let L10 : Primary 10 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    let L8 : Primary 8 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    effCentralCharge 8 3 < effCentralCharge 10 3 ∧
      (kacWeight 10 3 1 7 = 3 / 5 ∧ 0 < kacWeight 10 3 1 7 ∧ kacWeight 10 3 1 7 < 1) ∧
      qdim (by omega) (by omega) L10 = qdim (by omega) (by omega) L8 ∧
      qdim (by omega) (by omega) L10 = 1 ∧
      spinContent L10 = spinContent L8 ∧
      spinContent L10 = {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  dsimp only; have hq := tableM3_values; have hs := tablespin3_values; dsimp only at hq hs
  refine ⟨effCentralCharge_strictMono_left (by decide) (by decide) (by decide),
    by norm_num [kacWeight_def], by rw [hq.2.2.2.2.1, hq.2.2.2.1], hq.2.2.2.2.1,
    by rw [hs.2.2.2.2.1, hs.2.2.2.1], hs.2.2.2.2.1⟩

/-- Section 4.1 integer-$k$ flow $\mathcal{M}(8, 3) \to \mathcal{M}(4, 3)$ (`k = 2, I = 2`)
induced by $\phi_{(1, 5)}$: decreasing $c_{\mathrm{eff}}$, relevant $h_{(1, 5)} = 1/4$, and
matching `qdim = 1`, `spinContent = {0, 1/2}` on $L_{(2, 1)}$. -/
theorem flow_M8_3_to_M4_3 :
    let L8 : Primary 8 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    let L4 : Primary 4 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    effCentralCharge 4 3 < effCentralCharge 8 3 ∧
      (0 < kacWeight 8 3 1 5 ∧ kacWeight 8 3 1 5 < 1) ∧
      qdim (by omega) (by omega) L8 = qdim (by omega) (by omega) L4 ∧
      qdim (by omega) (by omega) L8 = 1 ∧
      spinContent L8 = spinContent L4 ∧
      spinContent L8 = {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  dsimp only; have hq := tableM3_values; have hs := tablespin3_values; dsimp only at hq hs
  refine ⟨effCentralCharge_strictMono_left (by decide) (by decide) (by decide),
    by norm_num [kacWeight_def],
    by rw [hq.2.2.2.1, hq.1], hq.2.2.2.1, by rw [hs.2.2.2.1, hs.1], hs.2.2.2.1⟩

/-- Section 4.1 integer-$k$ flow $\mathcal{M}(7, 3) \to \mathcal{M}(5, 3)$ (`k = 2, I = 1`)
induced by $\phi_{(1, 5)}$: decreasing $c_{\mathrm{eff}}$, relevant $0 < h_{(1, 5)} < 1$, and
matching `qdim = -1`, `spinContent = {1/4, -1/4}` on $L_{(2, 1)}$. -/
theorem flow_M7_3_to_M5_3 :
    let L7 : Primary 7 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    let L5 : Primary 5 3 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    effCentralCharge 5 3 < effCentralCharge 7 3 ∧
      (0 < kacWeight 7 3 1 5 ∧ kacWeight 7 3 1 5 < 1) ∧
      qdim (by omega) (by omega) L7 = qdim (by omega) (by omega) L5 ∧
      qdim (by omega) (by omega) L7 = -1 ∧
      spinContent L7 = spinContent L5 ∧
      spinContent L7 = {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))} := by
  dsimp only; have hq := tableM3_values; have hs := tablespin3_values; dsimp only at hq hs
  refine ⟨effCentralCharge_strictMono_left (by decide) (by decide) (by decide),
    by norm_num [kacWeight_def],
    by rw [hq.2.2.1, hq.2.1], hq.2.2.1, by rw [hs.2.2.1, hs.2.1], hs.2.2.1⟩

private lemma not_commutes_L21_firstCol_even {p q s : ℕ} (hpq : Nat.Coprime p q)
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hs1 : 1 ≤ s) (hsp : s < p) (heven : ¬ Odd s) :
    ¬ CommutesWithPrimary hp (by omega) (Primary.firstRow hp 2 (by omega) hq)
      (Primary.firstCol (by omega) s hs1 hsp) := by
  intro hcom; rw [CommutesWithPrimary_def] at hcom
  have hv := hcom (Primary.vac hp (by omega)) (Primary.firstCol (by omega) s hs1 hsp)
  rw [fusionCoeff_vac_right hpq hp (by omega)] at hv
  simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
  rw [verlindeAction_def _ _ _ (Primary.vac hp (by omega)), ← qdim_eq_div, Primary.firstCol_def,
    verlindeAction_firstRow_mk hpq hp (by omega) 2 (by omega) hq ⟨1, s, le_rfl, by omega, hs1, hsp⟩,
    qdim_two_one hpq hp hq] at hv
  have hneg : (-1 : ℝ) ^ ((2 - 1) * s) = 1 := by
    rw [show (2 - 1) * s = s by omega]; exact (Nat.not_odd_iff_even.mp heven).neg_one_pow
  have hsin : Real.sin (Real.pi * (p : ℝ) / q) ≠ 0 := by
    simpa using sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q)
  rw [hneg, one_mul, show Real.pi * (p : ℝ) / q * (2 : ℕ) * ((1 : ℕ) : ℝ) =
      2 * (Real.pi * (p : ℝ) / q) by push_cast; ring,
    Real.sin_two_mul, show ((1 : ℕ) : ℝ) = 1 by simp, mul_one] at hv
  have hcos : Real.cos (Real.pi * (p : ℝ) / q) = 0 := by
    have := congrArg (· * Real.sin (Real.pi * (p : ℝ) / q)) hv; field_simp [hsin] at this; linarith
  rcases Real.sin_eq_zero_iff.mp (by rw [Real.sin_two_mul, hcos, mul_zero]) with ⟨k, hk⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ : (k : ℤ) * q = 2 * p := by
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero (by field_simp [hq0] at hk ⊢; linarith) :
      (k : ℝ) * q = 2 * p)
  have hle := Nat.le_of_dvd zero_lt_two
    (hpq.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp ⟨k, by push_cast; linarith⟩))
  omega

/-- Section 4.1 half-integer chain $\mathcal{M}(10, 3) \xrightarrow{\phi_{(1, 6)}} \mathcal{M}(5, 3)
\xrightarrow{\phi_{(1, 4)}} \mathcal{M}(4, 3)$: relevant deformations (`h_{1,6} = 1/8`,
`h_{1,4} = 3/4`), decreasing $c_{\mathrm{eff}}$, non-commutation of $L_{(2, 1)}$ with the
deformations, and flipping of $d_{(2, 1)}$ (`1 → -1 → 1`) and spin content (`{0, 1/2} → {±1/4} →
{0, 1/2}`). -/
theorem flow_M10_3_to_M5_3_to_M4_3 :
    let d21 (p : ℕ) (hp : 4 ≤ p) : ℝ :=
      qdim (p := p) (q := 3) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega))
    let sc21 (p : ℕ) (hp : 4 ≤ p) : Set (AddCircle (1 : ℚ)) :=
      spinContent (Primary.firstRow (p := p) (q := 3) (by omega) 2 (by omega) (by omega))
    (kacWeight 10 3 1 6 = 1 / 8 ∧ 0 < kacWeight 10 3 1 6 ∧ kacWeight 10 3 1 6 < 1) ∧
      (kacWeight 5 3 1 4 = 3 / 4 ∧ 0 < kacWeight 5 3 1 4 ∧ kacWeight 5 3 1 4 < 1) ∧
      effCentralCharge 4 3 < effCentralCharge 5 3 ∧
      effCentralCharge 5 3 < effCentralCharge 10 3 ∧
      ¬ CommutesWithPrimary (p := 10) (q := 3) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega))
          (Primary.firstCol (by omega) 6 (by omega) (by omega)) ∧
      ¬ CommutesWithPrimary (p := 5) (q := 3) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega))
          (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
      d21 10 (by omega) = 1 ∧ d21 5 (by omega) = -1 ∧ d21 4 (by omega) = 1 ∧
      sc21 10 (by omega) = {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} ∧
      sc21 5 (by omega) =
        {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))} ∧
      sc21 4 (by omega) = {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  dsimp only; have hq := tableM3_values; have hs := tablespin3_values; dsimp only at hq hs
  refine ⟨by norm_num [kacWeight_def], by norm_num [kacWeight_def],
    effCentralCharge_strictMono_left (by decide) (by decide) (by decide),
    effCentralCharge_strictMono_left (by decide) (by decide) (by decide),
    not_commutes_L21_firstCol_even (by decide) (by omega) (by omega) (by omega) (by omega)
      (by decide),
    not_commutes_L21_firstCol_even (by decide) (by omega) (by omega) (by omega) (by omega)
      (by decide),
    hq.2.2.2.2.1, hq.2.1, hq.1, hs.2.2.2.2.1, hs.2.1, hs.1⟩

/-! ### Section 4.2: $\mathcal{M}(4k + I, 4) \to \mathcal{M}(4k - I, 4)$ and Duality Defects -/

/-- $\varphi(4) = 2$: there are two distinct integer-$k$ RG flow classes at $q = 4$. -/
theorem totient_four : Nat.totient 4 = 2 := by decide

private lemma primary_firstRow_M_p_4_ne {p : ℕ} (hp : 3 ≤ p) (r₁ r₂ : ℕ)
    (hb : 1 ≤ r₁ ∧ r₁ < 4 ∧ 1 ≤ r₂ ∧ r₂ < 4 ∧ r₁ ≠ r₂) :
    Primary.firstRow (by omega : 2 ≤ p) r₁ hb.1 hb.2.1 ≠
      Primary.firstRow (by omega : 2 ≤ p) r₂ hb.2.2.1 hb.2.2.2.1 := by
  intro h; rw [Primary.firstRow_def, Primary.firstRow_def, Primary.mk_eq_iff] at h
  rcases h with h | h
  · exact hb.2.2.2.2 (congrArg KacIdx.r h)
  · have hs := congrArg KacIdx.s h; simp only [KacIdx.flip_s] at hs; omega

/-- $\mathbb{Z}_2$ Tambara--Yamagami fusion rules on $\{1, \mathcal{N}, \eta\}$ given by
$\{L_{(1, 1)}, L_{(2, 1)}, L_{(3, 1)}\}$ in $\mathcal{M}(p, 4)$ (`p ≥ 3`, `gcd(p, 4) = 1`):
distinctness, $\eta \times \eta = 1$, $\eta \times \mathcal{N} = \mathcal{N} \times \eta =
\mathcal{N}$, and $\mathcal{N} \times \mathcal{N} = 1 + \eta$. -/
theorem M_p_4_TY_fusion {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) :
    let idLine : Primary p 4 := Primary.vac (by omega) (by omega)
    let dualityLine : Primary p 4 := Primary.firstRow (by omega) 2 (by omega) (by omega)
    let z2 : Primary p 4 := Primary.firstRow (by omega) 3 (by omega) (by omega)
    (idLine ≠ dualityLine ∧ idLine ≠ z2 ∧ dualityLine ≠ z2) ∧
      (∀ c : Primary p 4, fusionCoeff z2 z2 c = if c = idLine then 1 else 0) ∧
      (∀ c : Primary p 4, fusionCoeff z2 dualityLine c = if c = dualityLine then 1 else 0) ∧
      (∀ c : Primary p 4, fusionCoeff dualityLine z2 c = if c = dualityLine then 1 else 0) ∧
      (∀ c : Primary p 4,
        fusionCoeff dualityLine dualityLine c =
          (if c = idLine then 1 else 0) + (if c = z2 then 1 else 0)) := by
  dsimp only
  have hv1 : Primary.firstRow (p := p) (q := 4) (by omega) 1 (by omega) (by omega) =
      Primary.vac (by omega) (by omega) := by rw [Primary.firstRow_def, Primary.vac_eq_mk]; rfl
  have h12 := primary_firstRow_M_p_4_ne hp 1 2 (by decide)
  have h13 := primary_firstRow_M_p_4_ne hp 1 3 (by decide)
  have h23 := primary_firstRow_M_p_4_ne hp 2 3 (by decide)
  rw [hv1] at h12 h13
  have hz2_eq : Primary.firstRow (p := p) (q := 4) (by omega) 3 (by omega) (by omega) =
      Primary.z2Line (by omega) (by omega) := by rw [Primary.z2Line_def]
  have hz2_N : ∀ c : Primary p 4,
      fusionCoeff (Primary.firstRow (by omega) 3 (by omega) (by omega))
          (Primary.firstRow (by omega) 2 (by omega) (by omega)) c =
        if c = Primary.firstRow (by omega) 2 (by omega) (by omega) then 1 else 0 := by
    intro c; let x0 : KacIdx p 4 := ⟨2, 1, by omega, by omega, le_rfl, by omega⟩
    rw [hz2_eq, show Primary.firstRow (p := p) (q := 4) (by omega) 2 (by omega) (by omega) =
      Primary.mk x0 by rw [Primary.firstRow_def]]
    have h := fusionCoeff_z2Line_mk hp4 (by omega) (by omega) x0 c
    rwa [show (⟨4 - x0.r, x0.s, by have := x0.hr_lt; omega,
      by have := x0.hr_pos; have := x0.hr_lt; omega, x0.hs_pos, x0.hs_lt⟩ : KacIdx p 4) = x0 by
      ext <;> simp [x0]] at h
  refine ⟨⟨h12, h13, h23⟩, fun c ↦ by rw [hz2_eq]; exact fusionCoeff_z2Line_self hp4 _ _ c,
    hz2_N, fun c ↦ by rw [fusionCoeff_comm]; exact hz2_N c, fun c ↦ ?_⟩
  by_cases hc : ∃ r₃, ∃ hr31 : 1 ≤ r₃, ∃ hr3q : r₃ < 4, c = Primary.firstRow (by omega) r₃ hr31 hr3q
  · rcases hc with ⟨r₃, hr31, hr3q, rfl⟩
    rw [fusionCoeff_firstRow_eq_su2Channel hp (by omega) 2 2 r₃ (by omega) (by omega) (by omega)
      (by omega) hr31 hr3q]
    rcases show r₃ = 1 ∨ r₃ = 2 ∨ r₃ = 3 by omega with rfl | rfl | rfl <;>
      simp [show su2Channel 4 2 2 1 = 1 by decide, show su2Channel 4 2 2 2 = 0 by decide,
        show su2Channel 4 2 2 3 = 1 by decide, hv1, h12.symm, h13, h13.symm, h23]
  · have h0 : fusionCoeff (Primary.firstRow (p := p) (q := 4) (by omega) 2 (by omega) (by omega))
        (Primary.firstRow (by omega) 2 (by omega) (by omega)) c = 0 :=
      by_contra fun hne ↦ hc (fusionCoeff_firstRow_closed (by omega) (by omega) 2 2
        (by omega) (by omega) (by omega) (by omega) c hne)
    have hc1 : c ≠ Primary.vac (by omega) (by omega) :=
      fun h ↦ hc ⟨1, by omega, by omega, h.trans hv1.symm⟩
    have hc3 : c ≠ Primary.firstRow (by omega) 3 (by omega) (by omega) :=
      fun h ↦ hc ⟨3, by omega, by omega, h⟩
    simp [h0, hc1, hc3]

/-- Among even integers `q ≥ 2`, `q / 2 + 1 = q - 1` (so the $\mathbb{Z}_2$ orbifold $D_{q/2+1}$
matches $A_{q-1}$) if and only if `q = 4`, equivalently `q / 2 + 1 = 3` (lines 498--504). -/
theorem orbifold_self_dual_q_iff {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q) :
    (q / 2 + 1 = q - 1 ↔ q = 4) ∧ (q / 2 + 1 = 3 ↔ q = 4) := by
  rcases hq_even with ⟨k, rfl⟩; constructor <;> omega

/-- The $A_3 \cong D_3$ Cartan matrix relabelling via `TauCeti.DynkinType` and
`Equiv.swap (0 : Fin 3) 1` (line 504). -/
theorem cartanMatrix_D_three_eq_A_three (i j : Fin 3) :
    (TauCeti.DynkinType.D 3).cartanMatrix i j =
      (TauCeti.DynkinType.A 3).cartanMatrix
        (Equiv.swap (0 : Fin 3) 1 i) (Equiv.swap (0 : Fin 3) 1 j) := by
  rw [TauCeti.DynkinType.cartanMatrix_D, TauCeti.DynkinType.cartanMatrix_A]
  fin_cases i <;> fin_cases j <;> decide

private lemma coprime_four_odd {p : ℕ} (hp4 : Nat.Coprime p 4) : p % 2 = 1 := by
  by_contra h
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) (by omega : 2 ∣ p) (by decide) hp4

/-- Quantum dimension $d_{(2, 1)} = \pm \sqrt{2}$ in $\mathcal{M}(p, 4)$ (`p ≥ 3`,
`gcd(p, 4) = 1`): `√2` for `p ≡ 3, 5 (mod 8)` and `-√2` for `p ≡ 1, 7 (mod 8)` (Table 3). -/
theorem qdim_firstRow_two_M_p_4 {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) :
    qdim (p := p) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega)) =
      if p % 8 = 3 ∨ p % 8 = 5 then Real.sqrt 2 else -Real.sqrt 2 := by
  rw [qdim_two_one hp4 (by omega) (by omega)]
  have hodd := coprime_four_odd hp4
  have harg : Real.pi * (p : ℝ) / (4 : ℕ) =
      Real.pi * ((p % 8 : ℕ) : ℝ) / 4 + ((p / 8 : ℕ) : ℤ) * (2 * Real.pi) := by
    have hR : (p : ℝ) = 8 * (p / 8 : ℕ) + (p % 8 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod p 8).symm
    rw [hR]; simp only [Nat.cast_ofNat, Int.cast_natCast]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  rcases show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega with hm | hm | hm | hm
  · rw [hm, ite_eq_right_iff.mpr (by omega)]; simp; ring
  · rw [hm, ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inl rfl) hn),
      show Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  · rw [hm, ite_eq_left_iff.mpr (fun hn ↦ absurd (Or.inr rfl) hn),
      show Real.pi * ((5 : ℕ) : ℝ) / 4 = Real.pi / 4 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_four]; ring
  · rw [hm, ite_eq_right_iff.mpr (by omega),
      show Real.pi * ((7 : ℕ) : ℝ) / 4 = -(Real.pi / 4) + (1 : ℤ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_four]; ring

/-- Quantum dimension $d_{(3, 1)} = 1$ in $\mathcal{M}(p, 4)$ (`p ≥ 3`, `gcd(p, 4) = 1`). -/
theorem qdim_firstRow_three_M_p_4 {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) :
    qdim (p := p) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 3 (by omega) (by omega)) = 1 := by
  rw [show Primary.firstRow (p := p) (q := 4) (by omega) 3 (by omega) (by omega) =
    Primary.z2Line (by omega) (by omega) by rw [Primary.z2Line_def]]
  exact qdim_z2Line_eq_one hp4 (by omega) (by omega) (Or.inr ⟨2, rfl⟩)

/-- Table 3: quantum dimensions $d_{(2, 1)}$ and $d_{(3, 1)}$ in
$\mathcal{M}(p, 4)$ for `p ∈ {3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem tableMp4_values :
    let d21 (p : ℕ) (hp : 3 ≤ p) : ℝ :=
      qdim (p := p) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega))
    let d31 (p : ℕ) (hp : 3 ≤ p) : ℝ :=
      qdim (p := p) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 3 (by omega) (by omega))
    (d21 3 (by omega) = Real.sqrt 2 ∧ d21 5 (by omega) = Real.sqrt 2 ∧
      d21 7 (by omega) = -Real.sqrt 2 ∧ d21 9 (by omega) = -Real.sqrt 2 ∧
      d21 11 (by omega) = Real.sqrt 2 ∧ d21 13 (by omega) = Real.sqrt 2 ∧
      d21 15 (by omega) = -Real.sqrt 2 ∧ d21 17 (by omega) = -Real.sqrt 2) ∧
      (d31 3 (by omega) = 1 ∧ d31 5 (by omega) = 1 ∧ d31 7 (by omega) = 1 ∧
        d31 9 (by omega) = 1 ∧ d31 11 (by omega) = 1 ∧ d31 13 (by omega) = 1 ∧
        d31 15 (by omega) = 1 ∧ d31 17 (by omega) = 1) := by
  dsimp only; refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | (rw [qdim_firstRow_two_M_p_4 (by decide) (by decide)]; simp)
          | exact qdim_firstRow_three_M_p_4 (by decide) (by decide)

private lemma kacWeight_M_p_4_diff_step {p r m : ℕ} (hp : 0 < p) (hr1 : r = 1 ∨ r = 2) :
    (r = 1 → kacWeight p 4 2 m - kacWeight p 4 1 m = (3 * (p : ℚ) - 8 * m) / 16) ∧
      (r = 2 → kacWeight p 4 3 m - kacWeight p 4 2 m = (5 * (p : ℚ) - 8 * m) / 16) := by
  rcases hr1 with rfl | rfl <;> constructor <;> intro h <;> try omega
  · rw [show (2 : ℕ) = 1 + 1 from rfl, kacWeight_step_r p 4 1 m hp (by decide)]; push_cast; ring
  · rw [show (3 : ℕ) = 2 + 1 from rfl, kacWeight_step_r p 4 2 m hp (by decide)]; push_cast; ring

private lemma su2Channel_4_two_extract {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h1q : r₁ < 4)
    (h2 : 1 ≤ r₂) (h2q : r₂ < 4) (hsu : su2Channel 4 r₁ r₂ 2 = 1) :
    (r₁ = 2 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 3 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 3) := by
  rw [su2Channel_eq_one_iff] at hsu; omega

/-- Eq. (26) (`minimalmodelRGflow.tex:468`): exact set of conformal weight differences
$h_c - h_u \in \mathbb{Q}$ across nonzero fusion channels $N_{cu}^{(2, 1)} \neq 0$ in
$\mathcal{M}(p, 4)$ (`p ≥ 3`, `gcd(p, 4) = 1`). -/
theorem weightDiffSet_M_p_4_L21 {p : ℕ} (hp : 3 ≤ p) (_hp4 : Nat.Coprime p 4) :
    { d : ℚ | ∃ c u : Primary p 4,
        fusionCoeff c u (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠ 0 ∧
          d = c.weight - u.weight } =
      { d : ℚ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
        (d = (3 * (p : ℚ) - 8 * m) / 16 ∨
         d = -(3 * (p : ℚ) - 8 * m) / 16 ∨
         d = (5 * (p : ℚ) - 8 * m) / 16 ∨
         d = -(5 * (p : ℚ) - 8 * m) / 16) } := by
  have hd21 : kacWeight p 4 2 = fun m ↦ kacWeight p 4 1 m + (3 * (p : ℚ) - 8 * m) / 16 := by
    funext m; linarith [(kacWeight_M_p_4_diff_step (m := m) (by omega : 0 < p) (Or.inl rfl)).1 rfl]
  have hd32 : kacWeight p 4 3 = fun m ↦ kacWeight p 4 2 m + (5 * (p : ℚ) - 8 * m) / 16 := by
    funext m; linarith [(kacWeight_M_p_4_diff_step (m := m) (by omega : 0 < p) (Or.inr rfl)).2 rfl]
  ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨c, u, hne, rfl⟩
    induction c using Primary.ind with | h x => induction u using Primary.ind with | h y =>
    rw [fusionCoeff_mk_firstRow (by omega) (by omega)] at hne
    have hsu_le := su2Channel_le_one 4 x.r y.r 2
    have hsu_le' := su2Channel_le_one 4 x.r y.r (4 - 2)
    have step (y' : KacIdx p 4) (hsy : x.s = y'.s) (hsu : su2Channel 4 x.r y'.r 2 = 1) :
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
          ((Primary.mk x).weight - (Primary.mk y').weight = (3 * (p : ℚ) - 8 * m) / 16 ∨
           (Primary.mk x).weight - (Primary.mk y').weight = -(3 * (p : ℚ) - 8 * m) / 16 ∨
           (Primary.mk x).weight - (Primary.mk y').weight = (5 * (p : ℚ) - 8 * m) / 16 ∨
           (Primary.mk x).weight - (Primary.mk y').weight = -(5 * (p : ℚ) - 8 * m) / 16) := by
      refine ⟨x.s, x.hs_pos, by have := x.hs_lt; omega, ?_⟩
      rw [Primary.weight_mk, Primary.weight_mk, ← hsy]
      rcases su2Channel_4_two_extract x.hr_pos x.hr_lt y'.hr_pos y'.hr_lt hsu with
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; rw [hx, hy, hd21]; ring
      · right; left; rw [hx, hy, hd21]; ring
      · right; right; left; rw [hx, hy, hd32]; ring
      · right; right; right; rw [hx, hy, hd32]; ring
    by_cases hxy : x.s = y.s ∧ su2Channel 4 x.r y.r 2 = 1
    · exact step y hxy.1 hxy.2
    · have hsum : x.s + y.s = p ∧ su2Channel 4 x.r y.r 2 = 1 := by
        split_ifs at hne with h1 h2 <;> simp only [show (4 - 2 : ℕ) = 2 by decide] at * <;> omega
      have hsu_flip : su2Channel 4 x.r y.flip.r 2 = 1 := by
        rw [KacIdx.flip_r, su2Channel_comm, show (2 : ℕ) = 4 - 2 by decide,
          su2Channel_flip_left_right y.r x.r 2 y.hr_pos y.hr_lt x.hr_pos x.hr_lt
            (by decide) (by decide), su2Channel_comm]; exact hsum.2
      simpa only [Primary.mk_flip] using step y.flip (by rw [KacIdx.flip_s]; omega) hsu_flip
  · rintro ⟨m, hm1, hmp, h⟩
    have go (r₁ r₂ : ℕ) (hb : 1 ≤ r₁ ∧ r₁ < 4 ∧ 1 ≤ r₂ ∧ r₂ < 4 ∧ su2Channel 4 r₁ r₂ 2 = 1)
        (hw : kacWeight p 4 r₁ m - kacWeight p 4 r₂ m = d) :
        ∃ c u : Primary p 4,
          fusionCoeff c u (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠ 0 ∧
            d = c.weight - u.weight :=
      ⟨Primary.mk ⟨r₁, m, hb.1, hb.2.1, hm1, by omega⟩,
       Primary.mk ⟨r₂, m, hb.2.2.1, hb.2.2.2.1, hm1, by omega⟩,
       by rw [fusionCoeff_mk_firstRow (by omega) (by omega)]; simp [hb.2.2.2.2],
       by rw [Primary.weight_mk, Primary.weight_mk, hw]⟩
    rcases h with h | h | h | h
    · exact go 2 1 (by decide) (by rw [hd21, h]; ring)
    · exact go 1 2 (by decide) (by rw [hd21, h]; ring)
    · exact go 3 2 (by decide) (by rw [hd32, h]; ring)
    · exact go 2 3 (by decide) (by rw [hd32, h]; ring)

private lemma coe_div16_eq_iff (a b : ℤ) :
    (((a : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) = (((b : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) ↔
      a % 16 = b % 16 := by
  rw [addCircle_one_coe_eq_iff]; constructor
  · rintro ⟨n, hn⟩
    have : a - b = 16 * n := by exact_mod_cast (by linarith : (a : ℚ) - b = 16 * n)
    omega
  · intro hm; refine ⟨(a - b) / 16, ?_⟩
    have hQ : (a : ℚ) - b = 16 * (((a - b) / 16 : ℤ) : ℚ) := by
      exact_mod_cast (by omega : a - b = 16 * ((a - b) / 16))
    linarith

private lemma mem_spinContent_M_p_4_L21_iff {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4)
    (s : AddCircle (1 : ℚ)) :
    s ∈ spinContent (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) (by omega : 2 < 4)) ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
        (s = (((((3 * (p : ℤ) - 8 * m : ℤ) : ℚ) / 16 : ℚ)) : AddCircle (1 : ℚ)) ∨
         s = (((((-(3 * (p : ℤ) - 8 * m) : ℤ) : ℚ) / 16 : ℚ)) : AddCircle (1 : ℚ)) ∨
         s = (((((5 * (p : ℤ) - 8 * m : ℤ) : ℚ) / 16 : ℚ)) : AddCircle (1 : ℚ)) ∨
         s = (((((-(5 * (p : ℤ) - 8 * m) : ℤ) : ℚ) / 16 : ℚ)) : AddCircle (1 : ℚ))) := by
  have hiff := Set.ext_iff.mp (weightDiffSet_M_p_4_L21 hp hp4)
  rw [mem_spinContent_iff]; constructor
  · rintro ⟨c, u, hne, rfl⟩
    rcases (hiff _).mp ⟨c, u, hne, rfl⟩ with ⟨m, hm1, hmp, hd⟩; refine ⟨m, hm1, hmp, ?_⟩
    rcases hd with h | h | h | h <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      exact congrArg ((↑) : ℚ → AddCircle (1 : ℚ)) (by rw [h]; push_cast; ring)
  · rintro ⟨m, hm1, hmp, h | h | h | h⟩ <;>
      [obtain ⟨c, u, hne, he⟩ := (hiff _).mpr ⟨m, hm1, hmp, Or.inl rfl⟩;
       obtain ⟨c, u, hne, he⟩ := (hiff _).mpr ⟨m, hm1, hmp, Or.inr (Or.inl rfl)⟩;
       obtain ⟨c, u, hne, he⟩ := (hiff _).mpr ⟨m, hm1, hmp, Or.inr (Or.inr (Or.inl rfl))⟩;
       obtain ⟨c, u, hne, he⟩ := (hiff _).mpr ⟨m, hm1, hmp, Or.inr (Or.inr (Or.inr rfl))⟩] <;>
      exact ⟨c, u, hne, by rw [h, ← he]; push_cast; ring⟩

private lemma spin16_fwd (a b c d x : ℤ)
    (hx : x % 16 = a % 16 ∨ x % 16 = b % 16 ∨ x % 16 = c % 16 ∨ x % 16 = d % 16) :
    (((x : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) = (((a : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) ∨
      (((x : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) = (((b : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) ∨
      (((x : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) = (((c : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) ∨
      (((x : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) = (((d : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) := by
  simp only [coe_div16_eq_iff]; exact hx

private lemma spin16_elem_of_mod {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) (k : ℤ)
    (hk : k % 16 = (3 * (p : ℤ) - 8) % 16 ∨ k % 16 = (-(3 * (p : ℤ) - 8)) % 16 ∨
      k % 16 = (5 * (p : ℤ) - 8) % 16 ∨ k % 16 = (-(5 * (p : ℤ) - 8)) % 16) :
    (((k : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ)) ∈
      spinContent (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) (by omega : 2 < 4)) := by
  rw [mem_spinContent_M_p_4_L21_iff hp hp4]; refine ⟨1, le_rfl, by omega, ?_⟩
  simp only [Nat.cast_one, mul_one, coe_div16_eq_iff]; exact hk

/-- Eq. (27) (`minimalmodelRGflow.tex:469-473`): spin content of $\mathcal{H}_{L_{(2, 1)}}$ in
$\mathcal{M}(p, 4)$ (`p ≥ 3`, `gcd(p, 4) = 1`): `{±1/16, ±7/16}` when `p ≡ 3, 5 (mod 8)` and
`{±3/16, ±5/16}` when `p ≡ 1, 7 (mod 8)`. -/
theorem spinContent_M_p_4_L21 {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) :
    spinContent (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) (by omega : 2 < 4)) =
      if p % 8 = 3 ∨ p % 8 = 5 then
        {((1 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 16 : ℚ) : AddCircle (1 : ℚ)),
         ((7 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-7 / 16 : ℚ) : AddCircle (1 : ℚ))}
      else
        {((3 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-3 / 16 : ℚ) : AddCircle (1 : ℚ)),
         ((5 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-5 / 16 : ℚ) : AddCircle (1 : ℚ))} := by
  have hodd := coprime_four_odd hp4
  let g : ℤ → AddCircle (1 : ℚ) := fun a ↦ (((a : ℚ) / 16 : ℚ) : AddCircle (1 : ℚ))
  have hS1 : ({((1 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 16 : ℚ) : AddCircle (1 : ℚ)),
      ((7 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-7 / 16 : ℚ) : AddCircle (1 : ℚ))} : Set _) =
      {g 1, g (-1), g 7, g (-7)} := by norm_num [g]
  have hS2 : ({((3 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-3 / 16 : ℚ) : AddCircle (1 : ℚ)),
      ((5 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-5 / 16 : ℚ) : AddCircle (1 : ℚ))} : Set _) =
      {g 3, g (-3), g 5, g (-5)} := by norm_num [g]
  rcases show p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9 ∨ p % 16 = 11 ∨
      p % 16 = 13 ∨ p % 16 = 15 by omega with
    h16 | h16 | h16 | h16 | h16 | h16 | h16 | h16
  all_goals
    first | (rw [ite_eq_left_iff.mpr (by omega), hS1]) | (rw [ite_eq_right_iff.mpr (by omega), hS2])
    ext s; dsimp only [g]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hs; rw [mem_spinContent_M_p_4_L21_iff hp hp4] at hs
      rcases hs with ⟨m, _, _, h | h | h | h⟩ <;> rw [h] <;> apply spin16_fwd <;> omega
    · rintro (rfl | rfl | rfl | rfl) <;> apply spin16_elem_of_mod hp hp4 <;> omega

/-- Spin content of $\mathcal{H}_{L_{(3, 1)}}$ in $\mathcal{M}(p, 4)$ (`p ≥ 3`,
`gcd(p, 4) = 1`): `{0, 1/2}` (non-anomalous $\mathbb{Z}_2$). -/
theorem spinContent_M_p_4_L31 {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4) :
    spinContent (Primary.firstRow (by omega : 2 ≤ p) 3 (by omega) (by omega : 3 < 4)) =
      {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  rw [show Primary.firstRow (p := p) (q := 4) (by omega) 3 (by omega) (by omega) =
    Primary.z2Line (by omega) (by omega) by rw [Primary.z2Line_def]]
  exact spinContent_z2Line_nonanomalous hp4 (by omega) (by omega) (Or.inr ⟨2, rfl⟩)

/-- Table 4: spin contents of $\mathcal{H}_{L_{(2, 1)}}$ in
$\mathcal{M}(p, 4)$ for `p ∈ {3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem table1_spinContent :
    let sc21 (p : ℕ) (hp : 3 ≤ p) : Set (AddCircle (1 : ℚ)) :=
      spinContent (Primary.firstRow (p := p) (q := 4) (by omega) 2 (by omega) (by omega))
    let s17 : Set (AddCircle (1 : ℚ)) :=
      {((1 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 16 : ℚ) : AddCircle (1 : ℚ)),
       ((7 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-7 / 16 : ℚ) : AddCircle (1 : ℚ))}
    let s35 : Set (AddCircle (1 : ℚ)) :=
      {((3 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-3 / 16 : ℚ) : AddCircle (1 : ℚ)),
       ((5 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-5 / 16 : ℚ) : AddCircle (1 : ℚ))}
    sc21 3 (by omega) = s17 ∧ sc21 5 (by omega) = s17 ∧ sc21 7 (by omega) = s35 ∧
      sc21 9 (by omega) = s35 ∧ sc21 11 (by omega) = s17 ∧ sc21 13 (by omega) = s17 ∧
      sc21 15 (by omega) = s35 ∧ sc21 17 (by omega) = s35 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [spinContent_M_p_4_L21 (by decide) (by decide)]; simp)

private lemma natAbs_div16_iff (a : ℤ) (d : ℚ) :
    (d = (a : ℚ) / 16 ∨ d = -(a : ℚ) / 16) ↔
      (d = (a.natAbs : ℚ) / 16 ∨ d = -((a.natAbs : ℚ) / 16)) := by
  rcases Int.natAbs_eq a with h | h
  · have hQ : (a : ℚ) = (a.natAbs : ℚ) := by simpa using congrArg (Int.cast : ℤ → ℚ) h
    rw [hQ]; constructor <;> rintro (h1 | h1) <;> first | (left; linarith) | (right; linarith)
  · have hQ : (a : ℚ) = -(a.natAbs : ℚ) := by simpa using congrArg (Int.cast : ℤ → ℚ) h
    rw [hQ]; constructor <;> rintro (h1 | h1) <;> first | (left; linarith) | (right; linarith)

private lemma weightDiffSet_M_p_4_L21_eq_list {p : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4)
    (L : List ℕ)
    (hcheck : (List.range' 1 (p - 1)).all (fun m ↦
        decide ((3 * (p : ℤ) - 8 * m).natAbs ∈ L) &&
          decide ((5 * (p : ℤ) - 8 * m).natAbs ∈ L)) &&
      L.all (fun k ↦ (List.range' 1 (p - 1)).any (fun m ↦
        decide (k = (3 * (p : ℤ) - 8 * m).natAbs) ||
          decide (k = (5 * (p : ℤ) - 8 * m).natAbs))) = true) :
    { d : ℚ | ∃ c u : Primary p 4,
        fusionCoeff c u (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠ 0 ∧
          d = c.weight - u.weight } =
      { d : ℚ | ∃ k ∈ L, d = (k : ℚ) / 16 ∨ d = -((k : ℚ) / 16) } := by
  rw [weightDiffSet_M_p_4_L21 hp hp4]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.mem_range'] at hcheck
  ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨m, hm1, hmp, hd⟩
    obtain ⟨hm3, hm5⟩ := hcheck.1 m ⟨m - 1, by omega, by omega⟩
    rcases hd with hd | hd | hd | hd
    · exact ⟨_, hm3, (natAbs_div16_iff _ d).mp (Or.inl (by rw [hd]; push_cast; ring))⟩
    · exact ⟨_, hm3, (natAbs_div16_iff _ d).mp (Or.inr (by rw [hd]; push_cast; ring))⟩
    · exact ⟨_, hm5, (natAbs_div16_iff _ d).mp (Or.inl (by rw [hd]; push_cast; ring))⟩
    · exact ⟨_, hm5, (natAbs_div16_iff _ d).mp (Or.inr (by rw [hd]; push_cast; ring))⟩
  · rintro ⟨k, hk, hd⟩
    obtain ⟨m, ⟨i, hi, rfl⟩, hm⟩ := hcheck.2 k hk
    rcases hm with rfl | rfl <;> refine ⟨1 + 1 * i, by omega, by omega, ?_⟩ <;>
      rcases (natAbs_div16_iff _ d).mpr hd with hd' | hd'
    · left; rw [hd']; push_cast; ring
    · right; left; rw [hd']; push_cast; ring
    · right; right; left; rw [hd']; push_cast; ring
    · right; right; right; rw [hd']; push_cast; ring

/-- Table 4: exact sets of conformal weight differences $h_{s, m} - h_{t, n}$
across nonzero $N_{(s, m)(t, n)}^{(2, 1)}$ in $\mathcal{M}(p, 4)$ for
`p ∈ {3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem table1_weightDiffs :
    let wd (p : ℕ) (hp : 3 ≤ p) : Set ℚ :=
      { d : ℚ | ∃ c u : Primary p 4,
          fusionCoeff c u (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠ 0 ∧
            d = c.weight - u.weight }
    let pmSet (L : List ℕ) : Set ℚ := { d : ℚ | ∃ k ∈ L, d = (k : ℚ) / 16 ∨ d = -((k : ℚ) / 16) }
    wd 3 (by omega) = pmSet [1, 7] ∧
      wd 5 (by omega) = pmSet [1, 7, 9, 17] ∧
      wd 7 (by omega) = pmSet [3, 5, 11, 13, 19, 27] ∧
      wd 9 (by omega) = pmSet [3, 5, 11, 13, 19, 21, 29, 37] ∧
      wd 11 (by omega) = pmSet [1, 7, 9, 15, 17, 23, 25, 31, 39, 47] ∧
      wd 13 (by omega) = pmSet [1, 7, 9, 15, 17, 23, 25, 31, 33, 41, 49, 57] ∧
      wd 15 (by omega) = pmSet [3, 5, 11, 13, 19, 21, 27, 29, 35, 37, 43, 51, 59, 67] ∧
      wd 17 (by omega) = pmSet [3, 5, 11, 13, 19, 21, 27, 29, 35, 37, 43, 45, 53, 61, 69, 77] := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact weightDiffSet_M_p_4_L21_eq_list (by decide) (by decide) _ (by decide)

private lemma coprime_four_of_odd {n : ℕ} (hn : n % 2 = 1) : Nat.Coprime n 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

private lemma commutes_L31_firstCol {p s : ℕ} (hp : 3 ≤ p) (hp4 : Nat.Coprime p 4)
    (hs1 : 1 ≤ s) (hsp : s < p) :
    CommutesWithPrimary (by omega) (by omega)
      (Primary.firstRow (p := p) (q := 4) (by omega) 3 (by omega) (by omega))
      (Primary.firstCol (by omega) s hs1 hsp) := by
  rw [CommutesWithPrimary_def,
    show Primary.firstRow (p := p) (q := 4) (by omega) 3 (by omega) (by omega) =
      Primary.z2Line (by omega) (by omega) by rw [Primary.z2Line_def]]
  intro u v
  by_cases h0 : fusionCoeff (Primary.firstCol (by omega) s hs1 hsp) u v = 0
  · simp [h0]
  · have hz := z2Charge_add_of_fusion hp4 _ _ _ h0
    have hfc : (Primary.firstCol (p := p) (q := 4) (by omega) s hs1 hsp).z2Charge hp4 = 0 := by
      rw [Primary.firstCol_def, Primary.z2Charge_mk, kacZ2Charge_def]; simp [show Even 4 by decide]
    rw [hfc, zero_add] at hz
    rw [verlindeAction_z2Line hp4 (by omega) (by omega) v,
      verlindeAction_z2Line hp4 (by omega) (by omega) u, hz, mul_comm]

/-- Figure 2, solid arrows: all 6 integer-$k$ flows
$\mathcal{M}(5, 4) \to \mathcal{M}(3, 4)$ (`(1, 1)`), $\mathcal{M}(13, 4) \to \mathcal{M}(11, 4)$
(`(3, 1)`), $\mathcal{M}(11, 4) \to \mathcal{M}(5, 4)$ (`(2, 3)`),
$\mathcal{M}(9, 4) \to \mathcal{M}(7, 4)$ (`(2, 1)`), $\mathcal{M}(17, 4) \to \mathcal{M}(15, 4)$
(`(4, 1)`), and $\mathcal{M}(15, 4) \to \mathcal{M}(9, 4)$ (`(3, 3)`) decrease $c_{\mathrm{eff}}$,
have relevant $\phi_{(1, 2k+1)}$, commute with both $L_{(2, 1)}$ and $L_{(3, 1)}$, and match their
quantum dimensions and spin contents. -/
theorem fig2_solid_flows_invariant :
    let solidFlow (pUV pIR s : ℕ) (hpU : 3 ≤ pUV) (hpI : 3 ≤ pIR) (hs1 : 1 ≤ s)
        (hsp : s < pUV) : Prop :=
      let L21U : Primary pUV 4 := Primary.firstRow (by omega) 2 (by omega) (by omega)
      let L21I : Primary pIR 4 := Primary.firstRow (by omega) 2 (by omega) (by omega)
      let L31U : Primary pUV 4 := Primary.firstRow (by omega) 3 (by omega) (by omega)
      let L31I : Primary pIR 4 := Primary.firstRow (by omega) 3 (by omega) (by omega)
      let phi : Primary pUV 4 := Primary.firstCol (by omega) s hs1 hsp
      effCentralCharge pIR 4 < effCentralCharge pUV 4 ∧
        (0 < kacWeight pUV 4 1 s ∧ kacWeight pUV 4 1 s < 1) ∧
        CommutesWithPrimary (by omega) (by omega) L21U phi ∧
        CommutesWithPrimary (by omega) (by omega) L31U phi ∧
        qdim (by omega) (by omega) L21U = qdim (by omega) (by omega) L21I ∧
        spinContent L21U = spinContent L21I ∧
        qdim (by omega) (by omega) L31U = qdim (by omega) (by omega) L31I ∧
        spinContent L31U = spinContent L31I
    solidFlow 5 3 3 (by omega) (by omega) (by omega) (by omega) ∧
      solidFlow 13 11 7 (by omega) (by omega) (by omega) (by omega) ∧
      solidFlow 11 5 5 (by omega) (by omega) (by omega) (by omega) ∧
      solidFlow 9 7 5 (by omega) (by omega) (by omega) (by omega) ∧
      solidFlow 17 15 9 (by omega) (by omega) (by omega) (by omega) ∧
      solidFlow 15 9 7 (by omega) (by omega) (by omega) (by omega) := by
  intro solidFlow
  have hflow : ∀ (k I : ℕ) (hk : 1 ≤ k) (hI1 : 1 ≤ I) (hI4 : I < 4) (hcop : Nat.Coprime I 4)
      (hsub : 3 ≤ 4 * k - I),
      solidFlow (4 * k + I) (4 * k - I) (2 * k + 1) (by omega) hsub (by omega) (by omega) := by
    intro k I hk hI1 hI4 hcop hsub
    have hIodd := coprime_four_odd hcop
    have hpU4 : Nat.Coprime (4 * k + I) 4 := coprime_four_of_odd (by omega)
    have hpI4 : Nat.Coprime (4 * k - I) 4 := coprime_four_of_odd (by omega)
    have hmod : ((4 * k + I) % 8 = 3 ∨ (4 * k + I) % 8 = 5) ↔
        ((4 * k - I) % 8 = 3 ∨ (4 * k - I) % 8 = 5) := by
      rcases (by omega : I = 1 ∨ I = 3) with rfl | rfl <;> omega
    refine ⟨effCentralCharge_strictMono_left (by omega) (by decide) (by omega),
      by simpa [Nat.mul_comm 4 k] using (kacWeight_firstCol_odd_leastRelevant hk hI1 hI4).1,
      commutesWithPrimary_firstRow_firstCol_odd hpU4 (by omega) (by omega) 2 (by omega) (by omega)
        k (by omega),
      commutes_L31_firstCol (by omega) hpU4 (by omega) (by omega),
      by rw [qdim_firstRow_two_M_p_4 (by omega) hpU4, qdim_firstRow_two_M_p_4 (by omega) hpI4]
         simp only [hmod],
      by rw [spinContent_M_p_4_L21 (by omega) hpU4, spinContent_M_p_4_L21 (by omega) hpI4]
         simp only [hmod],
      by rw [qdim_firstRow_three_M_p_4 (by omega) hpU4, qdim_firstRow_three_M_p_4 (by omega) hpI4],
      by rw [spinContent_M_p_4_L31 (by omega) hpU4, spinContent_M_p_4_L31 (by omega) hpI4]⟩
  refine ⟨hflow 1 1 ?_ ?_ ?_ ?_ ?_, hflow 3 1 ?_ ?_ ?_ ?_ ?_, hflow 2 3 ?_ ?_ ?_ ?_ ?_,
    hflow 2 1 ?_ ?_ ?_ ?_ ?_, hflow 4 1 ?_ ?_ ?_ ?_ ?_, hflow 3 3 ?_ ?_ ?_ ?_ ?_⟩ <;> decide

private lemma spin17_ne_spin35 :
    ({((1 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 16 : ℚ) : AddCircle (1 : ℚ)),
      ((7 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-7 / 16 : ℚ) : AddCircle (1 : ℚ))} : Set _) ≠
    {((3 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-3 / 16 : ℚ) : AddCircle (1 : ℚ)),
      ((5 / 16 : ℚ) : AddCircle (1 : ℚ)), ((-5 / 16 : ℚ) : AddCircle (1 : ℚ))} := by
  intro h
  have hm := (Set.ext_iff.mp h ((1 / 16 : ℚ) : AddCircle (1 : ℚ))).mp (Set.mem_insert _ _)
  rcases hm with hm | hm | hm | hm
  · exact absurd ((coe_div16_eq_iff 1 3).mp (by convert hm)) (by decide)
  · exact absurd ((coe_div16_eq_iff 1 (-3)).mp (by convert hm; norm_num)) (by decide)
  · exact absurd ((coe_div16_eq_iff 1 5).mp (by convert hm)) (by decide)
  · exact absurd ((coe_div16_eq_iff 1 (-5)).mp (by convert hm; norm_num)) (by decide)

/-- Figure 2, dashed arrows: all 3 half-integer-$k$ arrows
$\mathcal{M}(7, 4) \dashrightarrow \mathcal{M}(5, 4)$ ($\phi_{(1, 4)}$),
$\mathcal{M}(11, 4) \dashrightarrow \mathcal{M}(9, 4)$ ($\phi_{(1, 6)}$), and
$\mathcal{M}(15, 4) \dashrightarrow \mathcal{M}(13, 4)$ ($\phi_{(1, 8)}$) preserve the
$\mathbb{Z}_2$ symmetry $L_{(3, 1)}$ (`qdim = 1`, `spinContent = {0, 1/2}`), decrease
$c_{\mathrm{eff}}$ with a relevant deformation, yet break commutation with $L_{(2, 1)}$ and
mismatch both $d_{(2, 1)}$ ($\pm \sqrt{2}$) and the $L_{(2, 1)}$ spin contents; moreover,
$\mathcal{M}(7, 4)$ and $\mathcal{M}(5, 4)$ share the same nontrivial relevant singlet
count (`1`). -/
theorem fig2_dashed_flows_break_duality :
    let dashedFlow (pUV pIR s : ℕ) (hpU : 3 ≤ pUV) (hpI : 3 ≤ pIR) (hs1 : 1 ≤ s)
        (hsp : s < pUV) : Prop :=
      let L21U : Primary pUV 4 := Primary.firstRow (by omega) 2 (by omega) (by omega)
      let L21I : Primary pIR 4 := Primary.firstRow (by omega) 2 (by omega) (by omega)
      let L31U : Primary pUV 4 := Primary.firstRow (by omega) 3 (by omega) (by omega)
      let L31I : Primary pIR 4 := Primary.firstRow (by omega) 3 (by omega) (by omega)
      let phi : Primary pUV 4 := Primary.firstCol (by omega) s hs1 hsp
      effCentralCharge pIR 4 < effCentralCharge pUV 4 ∧
        (0 < kacWeight pUV 4 1 s ∧ kacWeight pUV 4 1 s < 1) ∧
        CommutesWithPrimary (by omega) (by omega) L31U phi ∧
        qdim (by omega) (by omega) L31U = qdim (by omega) (by omega) L31I ∧
        qdim (by omega) (by omega) L31U = 1 ∧
        spinContent L31U = spinContent L31I ∧
        spinContent L31U =
          {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} ∧
        ¬ CommutesWithPrimary (by omega) (by omega) L21U phi ∧
        qdim (by omega) (by omega) L21U ≠ qdim (by omega) (by omega) L21I ∧
        spinContent L21U ≠ spinContent L21I
    let singCount (p : ℕ) (hp : 2 ≤ p) : ℕ := Nat.card { b : Primary p 4 //
      IsSinglet hp (by omega) b ∧ b.weight < 1 ∧ b ≠ Primary.vac hp (by omega) }
    dashedFlow 7 5 4 (by omega) (by omega) (by omega) (by omega) ∧
      dashedFlow 11 9 6 (by omega) (by omega) (by omega) (by omega) ∧
      dashedFlow 15 13 8 (by omega) (by omega) (by omega) (by omega) ∧
      (singCount 7 (by omega) = singCount 5 (by omega) ∧ singCount 7 (by omega) = 1 ∧
        qdim (p := 7) (q := 4) (by omega) (by omega)
            (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠
          qdim (p := 5) (q := 4) (by omega) (by omega)
            (Primary.firstRow (by omega) 2 (by omega) (by omega))) := by
  intro dashedFlow singCount
  have hdash : ∀ (pUV pIR s : ℕ) (hpU : 3 ≤ pUV) (hpI : 3 ≤ pIR) (hlt : pIR < pUV)
      (hpU4 : Nat.Coprime pUV 4) (hpI4 : Nat.Coprime pIR 4) (hs1 : 1 ≤ s) (hsp : s < pUV)
      (heven : ¬ Odd s) (hrel : 0 < kacWeight pUV 4 1 s ∧ kacWeight pUV 4 1 s < 1)
      (hmismatch : (pUV % 8 = 3 ∨ pUV % 8 = 5) ↔ ¬ (pIR % 8 = 3 ∨ pIR % 8 = 5)),
      dashedFlow pUV pIR s hpU hpI hs1 hsp := by
    intro pUV pIR s hpU hpI hlt hpU4 hpI4 hs1 hsp heven hrel hmismatch
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    refine ⟨effCentralCharge_strictMono_left (by omega) (by decide) hlt, hrel,
      commutes_L31_firstCol hpU hpU4 hs1 hsp,
      by rw [qdim_firstRow_three_M_p_4 hpU hpU4, qdim_firstRow_three_M_p_4 hpI hpI4],
      qdim_firstRow_three_M_p_4 hpU hpU4,
      by rw [spinContent_M_p_4_L31 hpU hpU4, spinContent_M_p_4_L31 hpI hpI4],
      spinContent_M_p_4_L31 hpU hpU4,
      not_commutes_L21_firstCol_even hpU4 (by omega) (by omega) hs1 hsp heven, ?_, ?_⟩
    all_goals
      try rw [qdim_firstRow_two_M_p_4 hpU hpU4, qdim_firstRow_two_M_p_4 hpI hpI4]
      try rw [spinContent_M_p_4_L21 hpU hpU4, spinContent_M_p_4_L21 hpI hpI4]
      split_ifs with hU hI hI2
      · exact absurd hI (hmismatch.mp hU)
      · first | linarith | exact spin17_ne_spin35
      · first | linarith | exact spin17_ne_spin35.symm
      · exact absurd (hmismatch.mpr hI2) hU
  refine ⟨hdash 7 5 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, hdash 11 9 6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    hdash 15 13 8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, nontrivialRelevantSingletCount_M7_4_eq_M5_4⟩ <;>
    first | decide | norm_num [kacWeight_def]

end Papers.arxiv_2407_21353
