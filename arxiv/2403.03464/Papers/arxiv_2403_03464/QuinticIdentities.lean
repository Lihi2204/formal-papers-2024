module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.QSeriesPrereqs

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Connected.Clopen

/-!
# Appendix A Rogers--Ramanujan Product Identities and Degree-5 Modular Equation

This module formalizes Lemma 6 (`\eqref{eq:GH+}`, `\eqref{eq:GH-}`) from Appendix A and the
degree-$5$ modular equation (`\eqref{eq:modular-deg-5}`) from Section 3.3 of Bouwknegt, Chern, and
Han, *"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), over $\mathbb{C}$ on the
open unit disk $\lVert q \rVert < 1$, using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.rogers_ramanujan_prod_add`: Lemma 6, `\eqref{eq:GH+}`.
* `Papers.arxiv_2403_03464.rogers_ramanujan_prod_sub`: Lemma 6, `\eqref{eq:GH-}`.
* `Papers.arxiv_2403_03464.modular_equation_deg5`: Section 3.3, `\eqref{eq:modular-deg-5}`.

## Source correspondence

* Appendix A, Lemma 6 (`\eqref{eq:GH+}`, `\eqref{eq:GH-}`):
  `rogers_ramanujan_prod_add`, `rogers_ramanujan_prod_sub`.
* Section 3.3 (`\eqref{eq:modular-deg-5}`): `modular_equation_deg5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private algebraic and $q$-product helpers -/

section Helpers

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma eulerE_zero : eulerE 0 = 1 := by simp [eulerE_def]

private lemma rogersG_zero : rogersG 0 = 1 := by simp [rogersG_def]

private lemma rogersH_zero : rogersH 0 = 1 := by simp [rogersH_def]

private lemma ramanujanPhi_zero : ramanujanPhi 0 = 1 := by
  rw [ramanujanPhi_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; exact zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))

private lemma two_mul_int_mul_pred_div_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

private lemma two_mul_int_mul_three_pred_div_two (n : ℤ) :
    2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
  have hdvd : (2 : ℤ) ∣ n * (3 * n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) - 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
  exact Int.mul_ediv_cancel' hdvd

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_neg]

private lemma neg_one_pow_natAbs_sq (n : ℤ) : (-1 : ℂ) ^ (n.natAbs ^ 2) = (-1 : ℂ) ^ n := by
  have hpar : Even (n.natAbs ^ 2) ↔ Even n := by
    rw [Nat.even_pow, and_iff_left two_ne_zero, Int.even_iff, Nat.even_iff]; omega
  by_cases h : Even n
  · rw [(hpar.mpr h).neg_one_pow, h.neg_one_zpow]
  · rw [(Nat.not_even_iff_odd.mp (mt hpar.mp h)).neg_one_pow,
      (Int.not_even_iff_odd.mp h).neg_one_zpow]

private lemma qPochhammer_five_mul (a q : ℂ) (N : ℕ) :
    TauCeti.qPochhammer a q (5 * N) =
      TauCeti.qPochhammer a (q ^ 5) N * TauCeti.qPochhammer (a * q) (q ^ 5) N *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) N * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) N *
        TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 5 * (N + 1) = 5 * N + 5 by ring]
    simp only [TauCeti.qPochhammer_succ]
    rw [ih]
    have hp : ∀ r : ℕ, (a * q ^ r) * (q ^ 5) ^ N = a * q ^ (5 * N + r) := fun r ↦ by
      rw [← pow_mul, mul_assoc, ← pow_add, add_comm r]
    have h0 : a * (q ^ 5) ^ N = a * q ^ (5 * N) := by rw [← pow_mul]
    have h1 : a * q * (q ^ 5) ^ N = a * q ^ (5 * N + 1) := by simpa only [pow_one] using hp 1
    rw [h0, h1, hp 2, hp 3, hp 4]
    ring

private lemma qPochhammerInf_eq_mul_five (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 5) * TauCeti.qPochhammerInf (a * q) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 4) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hsub : Filter.Tendsto (fun N : ℕ ↦ 5 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer a q (5 * N)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf a q)) :=
    (TauCeti.tendsto_qPochhammer hq a).comp hsub
  have hlim2 : Filter.Tendsto
      (fun N : ℕ ↦
        TauCeti.qPochhammer a (q ^ 5) N * TauCeti.qPochhammer (a * q) (q ^ 5) N *
          TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) N * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) N *
          TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) N)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf a (q ^ 5) * TauCeti.qPochhammerInf (a * q) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (a * q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 4) (q ^ 5))) :=
    ((((TauCeti.tendsto_qPochhammer hq5 a).mul (TauCeti.tendsto_qPochhammer hq5 (a * q))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 2))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 3))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 4))
  exact tendsto_nhds_unique (by simpa only [qPochhammer_five_mul] using hlim1) hlim2

private lemma qPochhammerInf_neg_odd_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerE (q ^ 2) ^ 2 / (eulerE q * eulerE (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at h3
  have h4 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h4
  have hq_odd_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_ne_zero hq2
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  simp only [eulerE_def] at hE1 hE2 hE4 ⊢
  have hA : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
    eq_div_of_mul_eq hE4 h4.symm
  have hB : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    eq_div_of_mul_eq hE2 h3.symm
  have hC : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) / TauCeti.qPochhammerInf q (q ^ 2) :=
    eq_div_of_mul_eq hq_odd_ne (by rw [mul_comm]; exact h2.symm)
  rw [hC, hA, hB]
  field_simp [hE1, hE2, hE4]

private lemma eulerE_split_five {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        eulerE (q ^ 5) := by
  rw [eulerE_def, eulerE_def, qPochhammerInf_eq_mul_five q hq,
    show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring]

private lemma eulerE_mul_rogersG {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q * rogersG q =
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq4
  rw [eulerE_split_five hq, eulerE_def, rogersG_def]
  field_simp [h1, h4]

private lemma eulerE_mul_rogersH {q : ℂ} (hq : ‖q‖ < 1) :
    eulerE q * rogersH q =
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        TauCeti.qPochhammerInf q (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq2
  have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq3
  rw [eulerE_split_five hq, eulerE_def, rogersH_def]
  field_simp [h2, h3]

private lemma rogersG_mul_rogersH {q : ℂ} (hq : ‖q‖ < 1) :
    rogersG q * rogersH q = eulerE (q ^ 5) / eulerE q := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
  have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq two_ne_zero)
  have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one hq (by norm_num))
  have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
  rw [eulerE_split_five hq, rogersG_def, rogersH_def]
  field_simp [h1, h2, h3, h4, hE5]

private lemma mul_zpow_eq_one_add {q : ℂ} (hq0 : q ≠ 0) (e : ℤ) :
    q * q ^ e = q ^ (1 + e) := by
  rw [zpow_add₀ hq0 1, zpow_one]

private lemma summable_norm_psi_zpow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖q ^ (n * (n - 1) / 2)‖ := by
  refine (QCalculus.summable_norm_jacobi_triple_product hq one_ne_zero).congr fun n ↦ ?_
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_one]

private lemma two_mul_ramanujanPsi_zpow {q : ℂ} (hq : ‖q‖ < 1) :
    2 * ramanujanPsi q = ∑' n : ℤ, q ^ (n * (n - 1) / 2) := by
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq one_ne_zero
  simp only [one_zpow, mul_one, div_one] at hjtp
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ)
  rw [show (1 : ℂ) - -1 = 2 by ring, neg_one_mul] at hshift
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  rw [hjtp, hshift, ramanujanPsi_eq_prod hq]
  simp only [eulerE_def] at hE1 ⊢
  have hneg : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q :=
    eq_div_of_mul_eq hE1 (by rw [mul_comm]; exact hsq.symm)
  rw [hneg]
  field_simp [hE1]

private lemma summable_norm_phi_zpow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖q ^ (n ^ 2)‖ := by
  have hgeom : Summable fun n : ℤ ↦ ‖q‖ ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one (norm_nonneg q) hq,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (norm_nonneg q) hq⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [← Int.natAbs_sq, ← Nat.cast_pow, zpow_natCast, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero n.natAbs)

private lemma ramanujanPhi_neg_eq_tsum_zpow (q : ℂ) :
    ramanujanPhi (-q) = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
  rw [ramanujanPhi_def]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul q, mul_pow, neg_one_pow_natAbs_sq, ← zpow_natCast, Nat.cast_pow,
    Int.natAbs_sq]

end Helpers

/-! ### Lemma 6, Part 1: `\eqref{eq:GH+}` -/

section RogersRamanujanAdd

private def ghAddEquiv : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | (⟨0, _⟩, j, k) => (j + 4 * k, j - k)
    | (⟨1, _⟩, j, k) => (j + 4 * k + 1, j - k)
    | (⟨2, _⟩, j, k) => (j + 4 * k + 2, j - k)
    | (⟨3, _⟩, j, k) => (j + 4 * k + 3, j - k)
    | (⟨4, _⟩, j, k) => (j + 4 * k + 4, j - k)
  invFun p :=
    let r := (p.1 - p.2) % 5
    let k := (p.1 - p.2) / 5
    if r = 0 then (0, p.2 + k, k)
    else if r = 1 then (1, p.2 + k, k)
    else if r = 2 then (2, p.2 + k, k)
    else if r = 3 then (3, p.2 + k, k)
    else (4, p.2 + k, k)
  left_inv := by
    rintro ⟨⟨r, hr⟩, j, k⟩
    interval_cases r <;> dsimp only <;>
      split_ifs <;>
        first | omega | exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv := by
    rintro ⟨M, N⟩
    dsimp only
    split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

/-- Lemma 6, Part 1 (`\eqref{eq:GH+}`): Ramanujan's sum identity
$G(q) G(q^4) + q H(q) H(q^4) = E(q^2)^4 / (E(q)^2 E(q^4)^2)$ for $\lVert q \rVert < 1$. -/
theorem rogers_ramanujan_prod_add {q : ℂ} (hq : ‖q‖ < 1) :
    rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4) =
      eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [rogersG_zero, rogersH_zero, eulerE_zero]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq20 : ‖q ^ 20‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
    have hA : Summable fun M : ℤ ↦ ‖q ^ (M * (M - 1) / 2)‖ := summable_norm_psi_zpow hq
    have hB : Summable fun N : ℤ ↦ ‖(-1 : ℂ) ^ N * (q ^ 2) ^ (N ^ 2)‖ := by
      refine (summable_norm_phi_zpow hq2).congr fun N ↦ ?_
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    set F : ℤ × ℤ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 * (p.1 - 1) / 2 + 2 * p.2 ^ 2)
    have hF_term : ∀ p : ℤ × ℤ,
        q ^ (p.1 * (p.1 - 1) / 2) * ((-1 : ℂ) ^ p.2 * (q ^ 2) ^ (p.2 ^ 2)) = F p := fun ⟨M, N⟩ ↦ by
      dsimp only [F]
      rw [← zpow_natCast q 2, ← zpow_mul,
        show q ^ (M * (M - 1) / 2) * ((-1 : ℂ) ^ N * q ^ ((2 : ℕ) * N ^ 2)) =
          (-1 : ℂ) ^ N * (q ^ (M * (M - 1) / 2) * q ^ ((2 : ℕ) * N ^ 2)) by ring,
        ← zpow_add₀ hq0]
      rfl
    have hsumF : Summable F := (summable_mul_of_summable_norm hA hB).congr hF_term
    have h2prod : 2 * (ramanujanPsi q * ramanujanPhi (-(q ^ 2))) = ∑' p : ℤ × ℤ, F p := by
      calc
        2 * (ramanujanPsi q * ramanujanPhi (-(q ^ 2)))
          = (2 * ramanujanPsi q) * ramanujanPhi (-(q ^ 2)) := by ring
        _ = (∑' M : ℤ, q ^ (M * (M - 1) / 2)) *
              (∑' N : ℤ, (-1 : ℂ) ^ N * (q ^ 2) ^ (N ^ 2)) := by
            rw [two_mul_ramanujanPsi_zpow hq, ramanujanPhi_neg_eq_tsum_zpow]
        _ = ∑' p : ℤ × ℤ, q ^ (p.1 * (p.1 - 1) / 2) * ((-1 : ℂ) ^ p.2 * (q ^ 2) ^ (p.2 ^ 2)) :=
            tsum_mul_tsum_of_summable_norm hA hB
        _ = ∑' p : ℤ × ℤ, F p := tsum_congr hF_term
    have hsum_comp : Summable fun c : Fin 5 × (ℤ × ℤ) ↦ F (ghAddEquiv c) :=
      ghAddEquiv.summable_iff.mpr hsumF
    set T : Fin 5 → ℂ := fun r ↦ ∑' p : ℤ × ℤ, F (ghAddEquiv (r, p))
    have hsplit : (∑' p : ℤ × ℤ, F p) = T 0 + T 1 + T 2 + T 3 + T 4 := by
      rw [← ghAddEquiv.tsum_eq,
        hsum_comp.tsum_prod' (fun r ↦ hsum_comp.comp_injective (fun a b h ↦ by simpa using h)),
        tsum_fintype, Fin.sum_univ_five]
    have hT0 : T 0 = (eulerE q * rogersG q) * (eulerE (q ^ 4) * rogersG (q ^ 4)) := by
      have hcongr : ∀ p : ℤ × ℤ, F (ghAddEquiv (0, p)) =
          ((-1 : ℂ) ^ p.1 * (q ^ 2) ^ p.1 * (q ^ 5) ^ (p.1 * (p.1 - 1) / 2)) *
            ((-1 : ℂ) ^ p.2 * (q ^ 8) ^ p.2 * (q ^ 20) ^ (p.2 * (p.2 - 1) / 2)) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, ghAddEquiv, Equiv.coe_fn_mk]
        rw [neg_one_zpow_sub, ← zpow_natCast q 2, ← zpow_natCast q 5, ← zpow_natCast q 8,
          ← zpow_natCast q 20, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        have hqmul : q ^ ((2 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
            (q ^ ((8 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2))) =
            q ^ ((j + 4 * k) * (j + 4 * k - 1) / 2 + 2 * (j - k) ^ 2) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have h1 := two_mul_int_mul_pred_div_two (j + 4 * k)
          have h2 := two_mul_int_mul_pred_div_two j
          have h3 := two_mul_int_mul_pred_div_two k
          have halg : (j + 4 * k) * (j + 4 * k - 1) + 4 * (j - k) ^ 2 =
              4 * j + 5 * (j * (j - 1)) + 16 * k + 20 * (k * (k - 1)) := by ring
          push_cast; omega
        calc
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ k * q ^ ((j + 4 * k) * (j + 4 * k - 1) / 2 + 2 * (j - k) ^ 2)
            = (-1 : ℂ) ^ j * (-1 : ℂ) ^ k *
                (q ^ ((2 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
                  (q ^ ((8 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2)))) := by rw [hqmul]
          _ = (-1 : ℂ) ^ j * q ^ ((2 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
                ((-1 : ℂ) ^ k * q ^ ((8 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2))) := by ring
      have hs1 : Summable fun j : ℤ ↦
          ‖(-1 : ℂ) ^ j * (q ^ 2) ^ j * (q ^ 5) ^ (j * (j - 1) / 2)‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq5 (pow_ne_zero 2 hq0)).congr
          fun j ↦ ?_
        congr 1; ring
      have hs2 : Summable fun k : ℤ ↦
          ‖(-1 : ℂ) ^ k * (q ^ 8) ^ k * (q ^ 20) ^ (k * (k - 1) / 2)‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq20 (pow_ne_zero 8 hq0)).congr
          fun k ↦ ?_
        congr 1; ring
      simp only [T, hcongr]
      rw [← tsum_mul_tsum_of_summable_norm hs1 hs2,
        ← jacobi_triple_product hq5 (pow_ne_zero 2 hq0),
        ← jacobi_triple_product hq20 (pow_ne_zero 8 hq0),
        show q ^ 5 / q ^ 2 = q ^ 3 by field_simp [hq0],
        show q ^ 20 / q ^ 8 = q ^ 12 by field_simp [hq0],
        eulerE_mul_rogersG hq, eulerE_mul_rogersG hq4,
        show (q ^ 4) ^ 5 = q ^ 20 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring,
        show (q ^ 4) ^ 3 = q ^ 12 by ring]
    have hT1 : T 1 = T 0 := by
      let negE : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-p.1, -p.2), fun p ↦ (-p.1, -p.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
      rw [show T 1 = ∑' p, F (ghAddEquiv (1, p)) from rfl, ← negE.tsum_eq]
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, ghAddEquiv, negE, Equiv.coe_fn_mk]
      rw [show -j - -k = -(j - k) by ring, neg_one_zpow_neg]
      congr 2
      have hmul : (-j + 4 * -k + 1) * (-j + 4 * -k + 1 - 1) = (j + 4 * k) * (j + 4 * k - 1) := by
        ring
      rw [hmul, neg_sq]
    have hT2 : T 2 = q * ((eulerE q * rogersH q) * (eulerE (q ^ 4) * rogersH (q ^ 4))) := by
      have hcongr : ∀ p : ℤ × ℤ, F (ghAddEquiv (2, p)) =
          q * (((-1 : ℂ) ^ p.1 * (q ^ 4) ^ p.1 * (q ^ 5) ^ (p.1 * (p.1 - 1) / 2)) *
            ((-1 : ℂ) ^ p.2 * (q ^ 16) ^ p.2 * (q ^ 20) ^ (p.2 * (p.2 - 1) / 2))) :=
          fun ⟨j, k⟩ ↦ by
        dsimp only [F, ghAddEquiv, Equiv.coe_fn_mk]
        rw [neg_one_zpow_sub, ← zpow_natCast q 4, ← zpow_natCast q 5, ← zpow_natCast q 16,
          ← zpow_natCast q 20, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        have hqmul : q * (q ^ ((4 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
            (q ^ ((16 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2)))) =
            q ^ ((j + 4 * k + 2) * (j + 4 * k + 2 - 1) / 2 + 2 * (j - k) ^ 2) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, mul_zpow_eq_one_add hq0]
          congr 1
          have h1 := two_mul_int_mul_pred_div_two (j + 4 * k + 2)
          have h2 := two_mul_int_mul_pred_div_two j
          have h3 := two_mul_int_mul_pred_div_two k
          have halg : (j + 4 * k + 2) * (j + 4 * k + 2 - 1) + 4 * (j - k) ^ 2 =
              2 + 8 * j + 5 * (j * (j - 1)) + 32 * k + 20 * (k * (k - 1)) := by ring
          push_cast; omega
        calc
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ k *
              q ^ ((j + 4 * k + 2) * (j + 4 * k + 2 - 1) / 2 + 2 * (j - k) ^ 2)
            = (-1 : ℂ) ^ j * (-1 : ℂ) ^ k *
                (q * (q ^ ((4 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
                  (q ^ ((16 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2))))) := by rw [hqmul]
          _ = q * ((-1 : ℂ) ^ j * q ^ ((4 : ℕ) * j) * q ^ ((5 : ℕ) * (j * (j - 1) / 2)) *
                ((-1 : ℂ) ^ k * q ^ ((16 : ℕ) * k) * q ^ ((20 : ℕ) * (k * (k - 1) / 2)))) := by
              ring
      have hs1 : Summable fun j : ℤ ↦
          ‖(-1 : ℂ) ^ j * (q ^ 4) ^ j * (q ^ 5) ^ (j * (j - 1) / 2)‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq5 (pow_ne_zero 4 hq0)).congr
          fun j ↦ ?_
        congr 1; ring
      have hs2 : Summable fun k : ℤ ↦
          ‖(-1 : ℂ) ^ k * (q ^ 16) ^ k * (q ^ 20) ^ (k * (k - 1) / 2)‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq20 (pow_ne_zero 16 hq0)).congr
          fun k ↦ ?_
        congr 1; ring
      simp only [T, hcongr]
      rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hs1 hs2,
        ← jacobi_triple_product hq5 (pow_ne_zero 4 hq0),
        ← jacobi_triple_product hq20 (pow_ne_zero 16 hq0),
        show q ^ 5 / q ^ 4 = q by field_simp [hq0],
        show q ^ 20 / q ^ 16 = q ^ 4 by field_simp [hq0],
        eulerE_mul_rogersH hq, eulerE_mul_rogersH hq4,
        show (q ^ 4) ^ 5 = q ^ 20 by ring, show (q ^ 4) ^ 4 = q ^ 16 by ring]
    have hT4 : T 4 = T 2 := by
      let shiftE : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-p.1 - 1, -p.2 - 1), fun p ↦ (-p.1 - 1, -p.2 - 1),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
      rw [show T 4 = ∑' p, F (ghAddEquiv (4, p)) from rfl, ← shiftE.tsum_eq]
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, ghAddEquiv, shiftE, Equiv.coe_fn_mk]
      rw [show -j - 1 - (-k - 1) = -(j - k) by ring, neg_one_zpow_neg]
      congr 2
      have hmul : (-j - 1 + 4 * (-k - 1) + 4) * (-j - 1 + 4 * (-k - 1) + 4 - 1) =
          (j + 4 * k + 2) * (j + 4 * k + 2 - 1) := by ring
      rw [hmul, neg_sq]
    have hT3 : T 3 = 0 := by
      let invE : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-1 - p.1, p.2), fun p ↦ (-1 - p.1, p.2),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) rfl,
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) rfl⟩
      have hneg : T 3 = -T 3 := by
        calc
          T 3 = ∑' p, F (ghAddEquiv (3, invE p)) := (invE.tsum_eq _).symm
          _ = ∑' p, -F (ghAddEquiv (3, p)) := by
              refine tsum_congr fun ⟨j, k⟩ ↦ ?_
              dsimp only [F, ghAddEquiv, invE, Equiv.coe_fn_mk]
              have hsign : (-1 : ℂ) ^ (-1 - j - k) = -((-1 : ℂ) ^ (j - k)) := by
                rw [show -1 - j - k = -1 + -(j + k) by ring,
                  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg_one, inv_neg, inv_one,
                  neg_one_zpow_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_sub]
                ring
              have hexp : (-1 - j + 4 * k + 3) * (-1 - j + 4 * k + 3 - 1) / 2 +
                  2 * (-1 - j - k) ^ 2 =
                  (j + 4 * k + 3) * (j + 4 * k + 3 - 1) / 2 + 2 * (j - k) ^ 2 := by
                have h1 := two_mul_int_mul_pred_div_two (-1 - j + 4 * k + 3)
                have h2 := two_mul_int_mul_pred_div_two (j + 4 * k + 3)
                have halg : (-1 - j + 4 * k + 3) * (-1 - j + 4 * k + 3 - 1) +
                    4 * (-1 - j - k) ^ 2 =
                    (j + 4 * k + 3) * (j + 4 * k + 3 - 1) + 4 * (j - k) ^ 2 := by ring
                omega
              rw [hsign, hexp]; ring
          _ = -T 3 := tsum_neg
      linear_combination hneg / 2
    rw [hsplit, hT1, hT4, hT3, hT0, hT2, ramanujanPsi_eq_prod hq,
      ramanujanPhi_neg_eq_prod hq2, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2prod
    have hscaled : eulerE q * eulerE (q ^ 4) *
        (rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4)) =
        eulerE (q ^ 2) ^ 4 / (eulerE q * eulerE (q ^ 4)) := by
      have h1 : 2 * (eulerE q * eulerE (q ^ 4) *
          (rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4))) =
          2 * (eulerE (q ^ 2) ^ 4 / (eulerE q * eulerE (q ^ 4))) := by
        have h2rhs : 2 * (eulerE (q ^ 2) ^ 2 / eulerE q *
            (eulerE (q ^ 2) ^ 2 / eulerE (q ^ 4))) =
            2 * (eulerE (q ^ 2) ^ 4 / (eulerE q * eulerE (q ^ 4))) := by field_simp [hE1, hE4]
        linear_combination -h2prod + h2rhs
      linear_combination h1 / 2
    have hdiv := congrArg (· / (eulerE q * eulerE (q ^ 4))) hscaled
    calc
      rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4)
        = eulerE q * eulerE (q ^ 4) *
            (rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4)) /
            (eulerE q * eulerE (q ^ 4)) := by field_simp [hE1, hE4]
      _ = eulerE (q ^ 2) ^ 4 / (eulerE q * eulerE (q ^ 4)) / (eulerE q * eulerE (q ^ 4)) := hdiv
      _ = eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2) := by field_simp [hE1, hE4]

end RogersRamanujanAdd

/-! ### Lemma 6, Part 2: `\eqref{eq:GH-}` -/

section RogersRamanujanSub

private def phiFiveEquiv : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | (⟨0, _⟩, j, k) => (2 * j - k, j + 2 * k)
    | (⟨1, _⟩, j, k) => (2 * j - k + 1, j + 2 * k)
    | (⟨2, _⟩, j, k) => (2 * j - k + 2, j + 2 * k)
    | (⟨3, _⟩, j, k) => (2 * j - k + 3, j + 2 * k)
    | (⟨4, _⟩, j, k) => (2 * j - k + 4, j + 2 * k)
  invFun p :=
    let r := (p.1 - 2 * p.2) % 5
    let k := -((p.1 - 2 * p.2) / 5)
    let j := (2 * p.1 + p.2 - 2 * r) / 5
    if r = 0 then (0, j, k)
    else if r = 1 then (1, j, k)
    else if r = 2 then (2, j, k)
    else if r = 3 then (3, j, k)
    else (4, j, k)
  left_inv := by
    rintro ⟨⟨r, hr⟩, j, k⟩
    interval_cases r <;> dsimp only <;>
      split_ifs <;>
        first | omega | exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

private lemma phi_sq_sub_phi_pow_five_sq {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q ^ 2 - ramanujanPhi (q ^ 5) ^ 2 =
      4 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 5) * eulerE (q ^ 20) /
        (eulerE q * eulerE (q ^ 4)) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanPhi_zero]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
    have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
    have hE10 : eulerE (q ^ 10) ≠ 0 := eulerE_ne_zero hq10
    have hE20 : eulerE (q ^ 20) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
    have hA := summable_norm_phi_zpow hq
    set F : ℤ × ℤ → ℂ := fun p ↦ q ^ (p.1 ^ 2 + p.2 ^ 2)
    have hF_term : ∀ p : ℤ × ℤ, q ^ (p.1 ^ 2) * q ^ (p.2 ^ 2) = F p := fun p ↦ by
      dsimp only [F]; rw [← zpow_add₀ hq0]
    have hsumF : Summable F := (summable_mul_of_summable_norm hA hA).congr hF_term
    have hphi2 : ramanujanPhi q ^ 2 = ∑' p : ℤ × ℤ, F p := by
      rw [sq, ramanujanPhi_eq_tsum_zpow, tsum_mul_tsum_of_summable_norm hA hA]
      exact tsum_congr hF_term
    have hsum_comp : Summable fun c : Fin 5 × (ℤ × ℤ) ↦ F (phiFiveEquiv c) :=
      phiFiveEquiv.summable_iff.mpr hsumF
    set T : Fin 5 → ℂ := fun r ↦ ∑' p : ℤ × ℤ, F (phiFiveEquiv (r, p))
    have hsplit : (∑' p : ℤ × ℤ, F p) = T 0 + T 1 + T 2 + T 3 + T 4 := by
      rw [← phiFiveEquiv.tsum_eq,
        hsum_comp.tsum_prod' (fun r ↦ hsum_comp.comp_injective (fun a b h ↦ by simpa using h)),
        tsum_fintype, Fin.sum_univ_five]
    have hT0 : T 0 = ramanujanPhi (q ^ 5) ^ 2 := by
      have hcongr : ∀ p : ℤ × ℤ, F (phiFiveEquiv (0, p)) =
          (q ^ 5) ^ (p.1 ^ 2) * (q ^ 5) ^ (p.2 ^ 2) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, phiFiveEquiv, Equiv.coe_fn_mk]
        rw [← zpow_natCast q 5, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1; push_cast; ring
      simp only [T, hcongr]
      rw [← tsum_mul_tsum_of_summable_norm (summable_norm_phi_zpow hq5)
        (summable_norm_phi_zpow hq5), ← ramanujanPhi_eq_tsum_zpow, sq]
    have hT1 : T 1 = q * (eulerE (q ^ 2) ^ 2 * eulerE (q ^ 5) * eulerE (q ^ 20) /
        (eulerE q * eulerE (q ^ 4))) := by
      have hcongr : ∀ p : ℤ × ℤ, F (phiFiveEquiv (1, p)) =
          q * (((q ^ 10) ^ (p.1 * (p.1 - 1) / 2) * (q ^ 9) ^ p.1) *
            ((q ^ 10) ^ (p.2 * (p.2 - 1) / 2) * (q ^ 3) ^ p.2)) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, phiFiveEquiv, Equiv.coe_fn_mk]
        rw [← zpow_natCast q 10, ← zpow_natCast q 9, ← zpow_natCast q 3, ← zpow_mul,
          ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
          ← zpow_add₀ hq0, mul_zpow_eq_one_add hq0]
        congr 1
        have h1 := two_mul_int_mul_pred_div_two j
        have h2 := two_mul_int_mul_pred_div_two k
        have halg : (2 * j - k + 1) ^ 2 + (j + 2 * k) ^ 2 =
            1 + (5 * (j * (j - 1)) + 9 * j + (5 * (k * (k - 1)) + 3 * k)) := by ring
        push_cast; omega
      have hs1 : Summable fun j : ℤ ↦ ‖(q ^ 10) ^ (j * (j - 1) / 2) * (q ^ 9) ^ j‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq10 (pow_ne_zero 9 hq0)).congr
          fun j ↦ ?_
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      have hs2 : Summable fun k : ℤ ↦ ‖(q ^ 10) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k‖ := by
        refine (QCalculus.summable_norm_jacobi_triple_product hq10 (pow_ne_zero 3 hq0)).congr
          fun k ↦ ?_
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      simp only [T, hcongr]
      rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hs1 hs2,
        QCalculus.tsum_jacobi_triple_product_pos hq10 (pow_ne_zero 9 hq0),
        QCalculus.tsum_jacobi_triple_product_pos hq10 (pow_ne_zero 3 hq0),
        show -(q ^ 10) / q ^ 9 = -q by field_simp [hq0],
        show -(q ^ 10) / q ^ 3 = -(q ^ 7) by field_simp [hq0]]
      have h5 := qPochhammerInf_eq_mul_five (-q) hq2
      rw [show (q ^ 2) ^ 5 = q ^ 10 by ring, show -q * q ^ 2 = -(q ^ 3) by ring,
        show -q * (q ^ 2) ^ 2 = -(q ^ 5) by ring, show -q * (q ^ 2) ^ 3 = -(q ^ 7) by ring,
        show -q * (q ^ 2) ^ 4 = -(q ^ 9) by ring] at h5
      have hneg5_ne : TauCeti.qPochhammerInf (-(q ^ 5)) (q ^ 10) ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq10 (by simpa only [norm_neg] using hq5)
      have hfour :
          TauCeti.qPochhammerInf (-(q ^ 9)) (q ^ 10) * TauCeti.qPochhammerInf (-q) (q ^ 10) *
            (TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 10) *
              TauCeti.qPochhammerInf (-(q ^ 7)) (q ^ 10)) =
            TauCeti.qPochhammerInf (-q) (q ^ 2) /
              TauCeti.qPochhammerInf (-(q ^ 5)) (q ^ 10) := by
        apply eq_div_of_mul_eq hneg5_ne
        linear_combination -h5
      congr 1
      calc
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) * TauCeti.qPochhammerInf (-(q ^ 9)) (q ^ 10) *
            TauCeti.qPochhammerInf (-q) (q ^ 10) *
            (TauCeti.qPochhammerInf (q ^ 10) (q ^ 10) *
              TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 10) *
              TauCeti.qPochhammerInf (-(q ^ 7)) (q ^ 10))
          = eulerE (q ^ 10) ^ 2 *
              (TauCeti.qPochhammerInf (-(q ^ 9)) (q ^ 10) * TauCeti.qPochhammerInf (-q) (q ^ 10) *
                (TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 10) *
                  TauCeti.qPochhammerInf (-(q ^ 7)) (q ^ 10))) := by
            rw [eulerE_def]; ring
        _ = eulerE (q ^ 10) ^ 2 *
              (TauCeti.qPochhammerInf (-q) (q ^ 2) /
                TauCeti.qPochhammerInf (-(q ^ 5)) ((q ^ 5) ^ 2)) := by
            rw [hfour, show (q ^ 5) ^ 2 = q ^ 10 by ring]
        _ = eulerE (q ^ 2) ^ 2 * eulerE (q ^ 5) * eulerE (q ^ 20) /
              (eulerE q * eulerE (q ^ 4)) := by
            rw [qPochhammerInf_neg_odd_eq hq, qPochhammerInf_neg_odd_eq hq5,
              show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring]
            field_simp [hE1, hE4, hE5, hE10, hE20]
    have hT2 : T 2 = T 1 := by
      let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (p.2 - 1, -p.1), fun p ↦ (-p.2, p.1 + 1),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
      rw [show T 2 = ∑' p, F (phiFiveEquiv (2, p)) from rfl, ← e2.tsum_eq]
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, phiFiveEquiv, e2, Equiv.coe_fn_mk]
      congr 1; ring
    have hT3 : T 3 = T 1 := by
      let e3 : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-p.2 - 1, p.1 + 1), fun p ↦ (p.2 - 1, -p.1 - 1),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
      rw [show T 3 = ∑' p, F (phiFiveEquiv (3, p)) from rfl, ← e3.tsum_eq]
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, phiFiveEquiv, e3, Equiv.coe_fn_mk]
      congr 1; ring
    have hT4 : T 4 = T 1 := by
      let e4 : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-p.1 - 2, -p.2 + 1), fun p ↦ (-p.1 - 2, -p.2 + 1),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
          fun ⟨u, v⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
      rw [show T 4 = ∑' p, F (phiFiveEquiv (4, p)) from rfl, ← e4.tsum_eq]
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, phiFiveEquiv, e4, Equiv.coe_fn_mk]
      congr 1; ring
    rw [hphi2, hsplit, hT0, hT2, hT3, hT4, hT1]
    ring

private lemma continuousOn_qPochhammerInf_pow (a b : ℕ) (hb : b ≠ 0) :
    ContinuousOn (fun q : ℂ ↦ TauCeti.qPochhammerInf (q ^ a) (q ^ b)) (Metric.ball 0 1) := by
  have hdiff : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ b) ^ (n + 1) * q ^ a))
      (Metric.ball 0 1) :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      (differentiable_pow b).differentiableOn
      (fun q hq ↦ norm_pow_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hq) hb)
      (differentiable_pow a).differentiableOn
  have h1 : ContinuousOn (fun q : ℂ ↦ (1 : ℂ) - q ^ a) (Metric.ball 0 1) :=
    continuousOn_const.sub (continuous_pow a).continuousOn
  refine (h1.mul hdiff.continuousOn).congr fun q _ ↦ ?_
  rw [TauCeti.qPochhammerInf_def]; rfl

private lemma continuousOn_eulerE_pow (k : ℕ) (hk : k ≠ 0) :
    ContinuousOn (fun q : ℂ ↦ eulerE (q ^ k)) (Metric.ball 0 1) :=
  continuousOn_qPochhammerInf_pow k k hk

private lemma continuousOn_rogersG_pow (k : ℕ) (hk : k ≠ 0) :
    ContinuousOn (fun q : ℂ ↦ rogersG (q ^ k)) (Metric.ball 0 1) := by
  have h1 := continuousOn_qPochhammerInf_pow k (5 * k) (by omega)
  have h4 := continuousOn_qPochhammerInf_pow (4 * k) (5 * k) (by omega)
  have hne : ∀ q ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.qPochhammerInf (q ^ k) (q ^ (5 * k)) *
        TauCeti.qPochhammerInf (q ^ (4 * k)) (q ^ (5 * k)) ≠ 0 := fun q hq ↦ by
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq' (by omega))
        (norm_pow_lt_one hq' hk))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq' (by omega))
        (norm_pow_lt_one hq' (by omega)))
  refine ((h1.mul h4).inv₀ hne).congr fun q _ ↦ ?_
  rw [rogersG_def, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm k 4]; rfl

private lemma continuousOn_rogersH_pow (k : ℕ) (hk : k ≠ 0) :
    ContinuousOn (fun q : ℂ ↦ rogersH (q ^ k)) (Metric.ball 0 1) := by
  have h2 := continuousOn_qPochhammerInf_pow (2 * k) (5 * k) (by omega)
  have h3 := continuousOn_qPochhammerInf_pow (3 * k) (5 * k) (by omega)
  have hne : ∀ q ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ (5 * k)) *
        TauCeti.qPochhammerInf (q ^ (3 * k)) (q ^ (5 * k)) ≠ 0 := fun q hq ↦ by
    have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq' (by omega))
        (norm_pow_lt_one hq' (by omega)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq' (by omega))
        (norm_pow_lt_one hq' (by omega)))
  refine ((h2.mul h3).inv₀ hne).congr fun q _ ↦ ?_
  rw [rogersH_def, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm k 2, mul_comm k 3]; rfl

private lemma rogers_ramanujan_prod_sub_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (rogersG q * rogersG (q ^ 4) - q * rogersH q * rogersH (q ^ 4)) ^ 2 =
      (eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) * eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2)) ^ 2 := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hadd := rogers_ramanujan_prod_add hq
  have hgh1 := rogersG_mul_rogersH hq
  have hgh4 := rogersG_mul_rogersH hq4
  rw [show (q ^ 4) ^ 5 = q ^ 20 by ring] at hgh4
  have hphi := phi_sq_sub_phi_pow_five_sq hq
  rw [ramanujanPhi_eq_prod hq, ramanujanPhi_eq_prod hq5,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring] at hphi
  have hE1 : eulerE q ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (q ^ 4) ≠ 0 := eulerE_ne_zero hq4
  have hE5 : eulerE (q ^ 5) ≠ 0 := eulerE_ne_zero hq5
  have hE20 : eulerE (q ^ 20) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hsq_id :
      (rogersG q * rogersG (q ^ 4) - q * rogersH q * rogersH (q ^ 4)) ^ 2 =
        (rogersG q * rogersG (q ^ 4) + q * rogersH q * rogersH (q ^ 4)) ^ 2 -
          4 * q * (rogersG q * rogersH q) * (rogersG (q ^ 4) * rogersH (q ^ 4)) := by ring
  rw [hsq_id, hadd, hgh1, hgh4]
  have hphi' :
      (eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2)) ^ 2 =
        (eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) ^ 2 -
          4 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 5) * eulerE (q ^ 20) /
            (eulerE q * eulerE (q ^ 4)) := by
    linear_combination -hphi
  have hdiv := congrArg (· / eulerE (q ^ 2) ^ 2) hphi'
  calc
    (eulerE (q ^ 2) ^ 4 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) ^ 2 -
        4 * q * (eulerE (q ^ 5) / eulerE q) * (eulerE (q ^ 20) / eulerE (q ^ 4))
      = ((eulerE (q ^ 2) ^ 5 / (eulerE q ^ 2 * eulerE (q ^ 4) ^ 2)) ^ 2 -
          4 * q * eulerE (q ^ 2) ^ 2 * eulerE (q ^ 5) * eulerE (q ^ 20) /
            (eulerE q * eulerE (q ^ 4))) / eulerE (q ^ 2) ^ 2 := by
        field_simp [hE1, hE2, hE4]
    _ = (eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2)) ^ 2 /
          eulerE (q ^ 2) ^ 2 := hdiv.symm
    _ = (eulerE (q ^ 10) ^ 5 /
          (eulerE (q ^ 2) * eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2)) ^ 2 := by
        field_simp [hE2, hE5, hE20]

/-- Lemma 6, Part 2 (`\eqref{eq:GH-}`): Ramanujan's difference identity
$G(q) G(q^4) - q H(q) H(q^4) = E(q^{10})^5 / (E(q^2) E(q^5)^2 E(q^{20})^2)$ for
$\lVert q \rVert < 1$. -/
theorem rogers_ramanujan_prod_sub {q : ℂ} (hq : ‖q‖ < 1) :
    rogersG q * rogersG (q ^ 4) - q * rogersH q * rogersH (q ^ 4) =
      eulerE (q ^ 10) ^ 5 / (eulerE (q ^ 2) * eulerE (q ^ 5) ^ 2 * eulerE (q ^ 20) ^ 2) := by
  let L : ℂ → ℂ := fun z ↦ rogersG z * rogersG (z ^ 4) - z * rogersH z * rogersH (z ^ 4)
  let R : ℂ → ℂ := fun z ↦
    eulerE (z ^ 10) ^ 5 / (eulerE (z ^ 2) * eulerE (z ^ 5) ^ 2 * eulerE (z ^ 20) ^ 2)
  have hR_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, R z ≠ 0 := fun z hz ↦ by
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact div_ne_zero (pow_ne_zero 5 (eulerE_pow_ne_zero hz' (by norm_num)))
      (mul_ne_zero (mul_ne_zero (eulerE_pow_ne_zero hz' (by norm_num))
        (pow_ne_zero 2 (eulerE_pow_ne_zero hz' (by norm_num))))
        (pow_ne_zero 2 (eulerE_pow_ne_zero hz' (by norm_num))))
  have hcontL : ContinuousOn L (Metric.ball 0 1) := by
    have hG1 : ContinuousOn rogersG (Metric.ball 0 1) := by
      simpa only [pow_one] using continuousOn_rogersG_pow 1 one_ne_zero
    have hH1 : ContinuousOn rogersH (Metric.ball 0 1) := by
      simpa only [pow_one] using continuousOn_rogersH_pow 1 one_ne_zero
    exact (hG1.mul (continuousOn_rogersG_pow 4 (by norm_num))).sub
      ((continuousOn_id.mul hH1).mul (continuousOn_rogersH_pow 4 (by norm_num)))
  have hcontR : ContinuousOn R (Metric.ball 0 1) :=
    ((continuousOn_eulerE_pow 10 (by norm_num)).pow 5).div
      (((continuousOn_eulerE_pow 2 (by norm_num)).mul
        ((continuousOn_eulerE_pow 5 (by norm_num)).pow 2)).mul
        ((continuousOn_eulerE_pow 20 (by norm_num)).pow 2))
      fun z hz ↦ by
        have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        exact mul_ne_zero (mul_ne_zero (eulerE_pow_ne_zero hz' (by norm_num))
          (pow_ne_zero 2 (eulerE_pow_ne_zero hz' (by norm_num))))
          (pow_ne_zero 2 (eulerE_pow_ne_zero hz' (by norm_num)))
  let f : ℂ → ℂ := fun z ↦ L z / R z
  have hcont_f : ContinuousOn f (Metric.ball 0 1) := hcontL.div hcontR hR_ne
  have hf_img : f '' Metric.ball 0 1 ⊆ ({1} : Set ℂ) ∪ ({-1} : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsq : f z ^ 2 = 1 := by
      dsimp only [f]
      rw [div_pow, rogers_ramanujan_prod_sub_sq hz', div_self (pow_ne_zero 2 (hR_ne z hz))]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr hm1
  have hpre : IsPreconnected (f '' Metric.ball 0 1) :=
    (Metric.isPreconnected_ball (x := (0 : ℂ)) (r := 1)).image f hcont_f
  have hdisj : f '' Metric.ball 0 1 ∩ (({1} : Set ℂ) ∩ ({-1} : Set ℂ)) = ∅ := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, rfl, h⟩; norm_num at h
  have hsub := (isPreconnected_iff_subset_of_disjoint_closed.mp hpre)
    {1} {-1} isClosed_singleton isClosed_singleton hf_img hdisj
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 1 := by simp [Metric.mem_ball]
  have hf0 : f 0 = 1 := by
    dsimp only [f, L, R]
    simp [rogersG_zero, rogersH_zero, eulerE_zero]
  have hsub1 : f '' Metric.ball 0 1 ⊆ {1} := hsub.resolve_right fun hneg ↦ by
    have h1mem : (1 : ℂ) ∈ ({-1} : Set ℂ) := hneg ⟨0, h0mem, hf0⟩
    rw [Set.mem_singleton_iff] at h1mem
    norm_num at h1mem
  have hqmem : q ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  have hfq : f q = 1 := Set.mem_singleton_iff.mp (hsub1 ⟨q, hqmem, rfl⟩)
  exact eq_of_div_eq_one hfq

end RogersRamanujanSub

/-! ### Section 3.3: Modular Equation of Degree 5 (`\eqref{eq:modular-deg-5}`) -/

section ModularDeg5

private def mod5Equiv : Fin 4 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | (⟨0, _⟩, a, b) => (a + 2 * b, a)
    | (⟨1, _⟩, a, b) => (b + 6 * a + 3, b)
    | (⟨2, _⟩, a, b) => (a + 5 * b - 1, a - b)
    | (⟨3, _⟩, a, b) => (-a - 5 * b + 1, -a + b)
  invFun p :=
    if (p.1 - p.2) % 2 = 0 then (0, p.2, (p.1 - p.2) / 2)
    else if (p.1 - p.2) % 6 = 3 then (1, (p.1 - p.2 - 3) / 6, p.2)
    else if (p.1 - p.2) % 6 = 5 then (2, p.2 + (p.1 - p.2 + 1) / 6, (p.1 - p.2 + 1) / 6)
    else (3, -p.2 - (p.1 - p.2 - 1) / 6, -(p.1 - p.2 - 1) / 6)
  left_inv := by
    rintro ⟨⟨r, hr⟩, a, b⟩
    interval_cases r <;> dsimp only
    · split_ifs <;> first | omega | (simp only [Prod.mk.injEq, true_and]; exact ⟨rfl, by omega⟩)
    · split_ifs <;> first | omega | (simp only [Prod.mk.injEq, and_true]; exact ⟨rfl, by omega⟩)
    · split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; exact ⟨rfl, by omega, by omega⟩)
    · split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; exact ⟨rfl, by omega, by omega⟩)
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs <;> dsimp only <;> exact Prod.ext (by omega) (by omega)

/-- Section 3.3 (`\eqref{eq:modular-deg-5}`): modular equation of degree $5$,
$\phi(q) \phi(-q^5) - \phi(-q) \phi(q^5) = 4 q E(q^4) E(q^{20})$ for $\lVert q \rVert < 1$. -/
theorem modular_equation_deg5 {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi q * ramanujanPhi (-(q ^ 5)) - ramanujanPhi (-q) * ramanujanPhi (q ^ 5) =
      4 * q * eulerE (q ^ 4) * eulerE (q ^ 20) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanPhi_zero]
  · have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hq20 : ‖q ^ 20‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have hA := summable_norm_phi_zpow hq
    have hB := summable_norm_phi_zpow hq5
    have hA_neg : Summable fun m : ℤ ↦ ‖(-1 : ℂ) ^ m * q ^ (m ^ 2)‖ := by
      refine hA.congr fun m ↦ ?_
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hB_neg : Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * (q ^ 5) ^ (n ^ 2)‖ := by
      refine hB.congr fun n ↦ ?_
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hs1 : Summable fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * q ^ (p.1 ^ 2 + 5 * p.2 ^ 2) :=
      (summable_mul_of_summable_norm hA hB_neg).congr fun ⟨m, n⟩ ↦ by
        rw [← zpow_natCast q 5, ← zpow_mul,
          show q ^ (m ^ 2) * ((-1 : ℂ) ^ n * q ^ ((5 : ℕ) * n ^ 2)) =
            (-1 : ℂ) ^ n * (q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2)) by ring,
          ← zpow_add₀ hq0]
        rfl
    have hs2 : Summable fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2 + 5 * p.2 ^ 2) :=
      (summable_mul_of_summable_norm hA_neg hB).congr fun ⟨m, n⟩ ↦ by
        rw [← zpow_natCast q 5, ← zpow_mul,
          show (-1 : ℂ) ^ m * q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2) =
            (-1 : ℂ) ^ m * (q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2)) by ring,
          ← zpow_add₀ hq0]
        rfl
    set F : ℤ × ℤ → ℂ := fun p ↦ ((-1 : ℂ) ^ p.2 - (-1 : ℂ) ^ p.1) * q ^ (p.1 ^ 2 + 5 * p.2 ^ 2)
    have hsumF : Summable F := (hs1.sub hs2).congr fun p ↦ by dsimp only [F]; ring
    have hlhs : ramanujanPhi q * ramanujanPhi (-(q ^ 5)) -
        ramanujanPhi (-q) * ramanujanPhi (q ^ 5) = ∑' p : ℤ × ℤ, F p := by
      have hp1 : ramanujanPhi q * ramanujanPhi (-(q ^ 5)) =
          ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * q ^ (p.1 ^ 2 + 5 * p.2 ^ 2) := by
        rw [ramanujanPhi_eq_tsum_zpow, ramanujanPhi_neg_eq_tsum_zpow,
          tsum_mul_tsum_of_summable_norm hA hB_neg]
        refine tsum_congr fun ⟨m, n⟩ ↦ ?_
        rw [← zpow_natCast q 5, ← zpow_mul,
          show q ^ (m ^ 2) * ((-1 : ℂ) ^ n * q ^ ((5 : ℕ) * n ^ 2)) =
            (-1 : ℂ) ^ n * (q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2)) by ring,
          ← zpow_add₀ hq0]
        rfl
      have hp2 : ramanujanPhi (-q) * ramanujanPhi (q ^ 5) =
          ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * q ^ (p.1 ^ 2 + 5 * p.2 ^ 2) := by
        rw [ramanujanPhi_neg_eq_tsum_zpow, ramanujanPhi_eq_tsum_zpow,
          tsum_mul_tsum_of_summable_norm hA_neg hB]
        refine tsum_congr fun ⟨m, n⟩ ↦ ?_
        rw [← zpow_natCast q 5, ← zpow_mul,
          show (-1 : ℂ) ^ m * q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2) =
            (-1 : ℂ) ^ m * (q ^ (m ^ 2) * q ^ ((5 : ℕ) * n ^ 2)) by ring,
          ← zpow_add₀ hq0]
        rfl
      rw [hp1, hp2, ← hs1.tsum_sub hs2]
      exact tsum_congr fun p ↦ by dsimp only [F]; ring
    have hsum_comp : Summable fun c : Fin 4 × (ℤ × ℤ) ↦ F (mod5Equiv c) :=
      mod5Equiv.summable_iff.mpr hsumF
    set T : Fin 4 → ℂ := fun r ↦ ∑' p : ℤ × ℤ, F (mod5Equiv (r, p))
    have hsplit : (∑' p : ℤ × ℤ, F p) = T 0 + T 1 + T 2 + T 3 := by
      rw [← mod5Equiv.tsum_eq,
        hsum_comp.tsum_prod' (fun r ↦ hsum_comp.comp_injective (fun a b h ↦ by simpa using h)),
        tsum_fintype, Fin.sum_univ_four]
    have hT0 : T 0 = 0 := by
      have hzero : ∀ p : ℤ × ℤ, F (mod5Equiv (0, p)) = 0 := fun ⟨a, b⟩ ↦ by
        dsimp only [F, mod5Equiv, Equiv.coe_fn_mk]
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), (even_two_mul b).neg_one_zpow, mul_one,
          sub_self, zero_mul]
      simp only [T, hzero, tsum_zero]
    have hT1 : T 1 = 0 := by
      let invE : ℤ × ℤ ≃ ℤ × ℤ :=
        ⟨fun p ↦ (-p.1 - 1, p.2 + 2 * p.1 + 1), fun p ↦ (-p.1 - 1, p.2 + 2 * p.1 + 1),
          fun ⟨a, b⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega),
          fun ⟨a, b⟩ ↦ by dsimp only; exact Prod.ext (by omega) (by omega)⟩
      have hneg : T 1 = -T 1 := by
        calc
          T 1 = ∑' p, F (mod5Equiv (1, invE p)) := (invE.tsum_eq _).symm
          _ = ∑' p, -F (mod5Equiv (1, p)) := by
              refine tsum_congr fun ⟨a, b⟩ ↦ ?_
              dsimp only [F, mod5Equiv, invE, Equiv.coe_fn_mk]
              have hodd1 : (-1 : ℂ) ^ (b + 6 * a + 3) = -((-1 : ℂ) ^ b) := by
                rw [show b + 6 * a + 3 = b + (2 * (3 * a + 1) + 1) by ring,
                  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
                  (odd_two_mul_add_one (3 * a + 1)).neg_one_zpow]; ring
              have hodd2 : (-1 : ℂ) ^ (b + 2 * a + 1 + 6 * (-a - 1) + 3) =
                  -((-1 : ℂ) ^ (b + 2 * a + 1)) := by
                rw [show b + 2 * a + 1 + 6 * (-a - 1) + 3 =
                    (b + 2 * a + 1) + (2 * (-3 * a - 2) + 1) by ring,
                  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
                  (odd_two_mul_add_one (-3 * a - 2)).neg_one_zpow]; ring
              have hflip : (-1 : ℂ) ^ (b + 2 * a + 1) = -((-1 : ℂ) ^ b) := by
                rw [show b + 2 * a + 1 = b + (2 * a + 1) by ring,
                  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
                  (odd_two_mul_add_one a).neg_one_zpow]; ring
              have hexp : (b + 2 * a + 1 + 6 * (-a - 1) + 3) ^ 2 + 5 * (b + 2 * a + 1) ^ 2 =
                  (b + 6 * a + 3) ^ 2 + 5 * b ^ 2 := by ring
              rw [hodd1, hodd2, hflip, hexp]; ring
          _ = -T 1 := tsum_neg
      linear_combination hneg / 2
    have hT2 : T 2 = 2 * q * eulerE (q ^ 4) * eulerE (q ^ 20) := by
      have hcongr : ∀ p : ℤ × ℤ, F (mod5Equiv (2, p)) =
          (2 * q) * (((-1 : ℂ) ^ p.1 * (q ^ 4) ^ (p.1 * (3 * p.1 - 1) / 2)) *
            ((-1 : ℂ) ^ p.2 * (q ^ 20) ^ (p.2 * (3 * p.2 - 1) / 2))) := fun ⟨j, k⟩ ↦ by
        dsimp only [F, mod5Equiv, Equiv.coe_fn_mk]
        have hodd : (-1 : ℂ) ^ (j + 5 * k - 1) = -((-1 : ℂ) ^ (j - k)) := by
          rw [show j + 5 * k - 1 = (j - k) + (2 * (3 * k - 1) + 1) by ring,
            zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            (odd_two_mul_add_one (3 * k - 1)).neg_one_zpow]; ring
        rw [hodd, neg_one_zpow_sub, ← zpow_natCast q 4, ← zpow_natCast q 20,
          ← zpow_mul, ← zpow_mul]
        have hqmul : q * (q ^ ((4 : ℕ) * (j * (3 * j - 1) / 2)) *
            q ^ ((20 : ℕ) * (k * (3 * k - 1) / 2))) =
            q ^ ((j + 5 * k - 1) ^ 2 + 5 * (j - k) ^ 2) := by
          rw [← zpow_add₀ hq0, mul_zpow_eq_one_add hq0]
          congr 1
          have h1 := two_mul_int_mul_three_pred_div_two j
          have h2 := two_mul_int_mul_three_pred_div_two k
          have halg : (j + 5 * k - 1) ^ 2 + 5 * (j - k) ^ 2 =
              1 + (2 * (j * (3 * j - 1)) + 10 * (k * (3 * k - 1))) := by ring
          push_cast; omega
        calc
          ((-1 : ℂ) ^ j * (-1 : ℂ) ^ k - -((-1 : ℂ) ^ j * (-1 : ℂ) ^ k)) *
              q ^ ((j + 5 * k - 1) ^ 2 + 5 * (j - k) ^ 2)
            = 2 * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ k) *
                (q * (q ^ ((4 : ℕ) * (j * (3 * j - 1) / 2)) *
                  q ^ ((20 : ℕ) * (k * (3 * k - 1) / 2)))) := by rw [hqmul]; ring
          _ = 2 * q * ((-1 : ℂ) ^ j * q ^ ((4 : ℕ) * (j * (3 * j - 1) / 2)) *
                ((-1 : ℂ) ^ k * q ^ ((20 : ℕ) * (k * (3 * k - 1) / 2)))) := by ring
      have hpent_sum : ∀ {x : ℂ}, x ≠ 0 → ‖x‖ < 1 →
          Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * x ^ (n * (3 * n - 1) / 2)‖ := fun {x} hx0 hx ↦ by
        have hx3 : ‖x ^ 3‖ < 1 := norm_pow_lt_one hx (by norm_num)
        refine (QCalculus.summable_norm_jacobi_triple_product hx3 hx0).congr fun n ↦ ?_
        have hpow : (x ^ 3) ^ (n * (n - 1) / 2) * x ^ n = x ^ (n * (3 * n - 1) / 2) := by
          rw [← zpow_natCast x 3, ← zpow_mul, ← zpow_add₀ hx0]
          congr 1
          have h1 := two_mul_int_mul_pred_div_two n
          have h2 := two_mul_int_mul_three_pred_div_two n
          have halg : 3 * (n * (n - 1)) + 2 * n = n * (3 * n - 1) := by ring
          push_cast; omega
        rw [mul_assoc, hpow]
      simp only [T, hcongr]
      rw [tsum_mul_left,
        ← tsum_mul_tsum_of_summable_norm (hpent_sum (pow_ne_zero 4 hq0) hq4)
          (hpent_sum (pow_ne_zero 20 hq0) hq20),
        QCalculus.tsum_pentagonal_eq_qPochhammerInf hq4,
        QCalculus.tsum_pentagonal_eq_qPochhammerInf hq20,
        ← eulerE_def, ← eulerE_def]
      ring
    have hT3 : T 3 = T 2 := by
      refine tsum_congr fun ⟨j, k⟩ ↦ ?_
      dsimp only [T, F, mod5Equiv, Equiv.coe_fn_mk]
      rw [show -j + k = -(j - k) by ring, show -j - 5 * k + 1 = -(j + 5 * k - 1) by ring,
        neg_one_zpow_neg, neg_one_zpow_neg, neg_sq, neg_sq]
    rw [hlhs, hsplit, hT0, hT1, hT3, hT2]
    ring

end ModularDeg5

end Papers.arxiv_2403_03464
