module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Point Counting on Modular Hyperbolas and Diophantine Line Sections (`arXiv:2411.14181`)

Modular hyperbola point-counting bounds, divisor-function congruence estimates, pigeonhole
Diophantine bounds on modular lines, and dyadic numerical series for $N_{S,P}(T)$ (*Average sizes
of mixed character sums* by Victor Y. Wang and Max Wenqiang Xu,
`main.tex`, Section 4).

## Main declarations

- `Papers.arxiv_2411_14181.pointCountSP`, `Papers.arxiv_2411_14181.pointCountSP_def`: exact
  count $N_{S,P}(T)$ of triples $(a, b, c) \in [-\lfloor C_{\mathrm{box}} T \rfloor,
  \lfloor C_{\mathrm{box}} T \rfloor]^3$ satisfying $ab + 2cS = S^2 - 4P$.
- `Papers.arxiv_2411_14181.congrMulCount`, `Papers.arxiv_2411_14181.congrMulCount_def`:
  modular hyperbola solution count $N(d, q) = \#\{(a, b) \in (\mathbb{Z}/q\mathbb{Z})^2 : ab
  \equiv d \pmod{q}\}$.
- `Papers.arxiv_2411_14181.exists_hyperbola_congr_card_le`,
  `Papers.arxiv_2411_14181.exists_pointCountSP_le_congrMulCount`: residue-class hyperbola bound
  and reduction of $N_{S,P}(T)$ to $(T / |S|) \log(2 + T / |S|) N(-4P, |S|)$.
- `Papers.arxiv_2411_14181.congrMulCount_mul_of_coprime`,
  `Papers.arxiv_2411_14181.congrMulCount_prime_pow_le`,
  `Papers.arxiv_2411_14181.congrMulCount_le_divisor_mul`: Chinese remainder multiplicativity,
  prime-power bound $(m + 1) p^t$, and divisor bound $N(d, q) \le \tau(\gcd(d, q)) q$.
- `Papers.arxiv_2411_14181.pigeonhole_diophantine_bound`,
  `Papers.arxiv_2411_14181.exists_congr_line_card_le_of_exp_rpow`: Dirichlet pigeonhole bound on
  the number of solutions $(S, P) \in [1, N] \times [-M, M]$ to $kS \equiv P \pmod{r}$.
- `Papers.arxiv_2411_14181.summable_dyadicGNumerics`,
  `Papers.arxiv_2411_14181.exists_tsum_dyadicGNumerics_le`: summability and linear upper bound
  $\sum_{j \ge \max(1, s)} j / \max(1, j - s)^3 \ll \max(1, s)$.

## Source correspondence

`main.tex` (Section 4):
- `\label{eqn: N(T)}`: `Papers.arxiv_2411_14181.pointCountSP`,
  `Papers.arxiv_2411_14181.pointCountSP_def`.
- `\label{simple-hyperbola}`, `\label{simple-pass-to-congruence}`:
  `Papers.arxiv_2411_14181.exists_hyperbola_congr_card_le`,
  `Papers.arxiv_2411_14181.exists_pointCountSP_le_congrMulCount`.
- `\label{local-point-counting}`: `Papers.arxiv_2411_14181.congrMulCount`,
  `Papers.arxiv_2411_14181.congrMulCount_def`,
  `Papers.arxiv_2411_14181.congrMulCount_mul_of_coprime`,
  `Papers.arxiv_2411_14181.congrMulCount_prime_pow_le`,
  `Papers.arxiv_2411_14181.congrMulCount_le_divisor_mul`.
- `\label{pigeonhole}`, `\label{pigeon-flip}`:
  `Papers.arxiv_2411_14181.pigeonhole_diophantine_bound`,
  `Papers.arxiv_2411_14181.exists_congr_line_card_le_of_exp_rpow`.
- `\label{dyadic-G-numerics}`: `Papers.arxiv_2411_14181.summable_dyadicGNumerics`,
  `Papers.arxiv_2411_14181.exists_tsum_dyadicGNumerics_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14181

open DirichletCharacter

/-! ### 1. Point-counting definitions -/

/-- Number of integer triples $(a, b, c) \in [-\lfloor C_{\mathrm{box}} T \rfloor,
\lfloor C_{\mathrm{box}} T \rfloor]^3$ satisfying $ab + 2cS = S^2 - 4P$. -/
noncomputable def pointCountSP (C_box T : ℝ) (S P : ℤ) : ℕ :=
  (((Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋ ×ˢ Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋) ×ˢ
      Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋).filter
    (fun t ↦ t.1.1 * t.1.2 + 2 * t.2 * S = S ^ 2 - 4 * P)).card

/-- Definitional unfolding of `Papers.arxiv_2411_14181.pointCountSP`. -/
theorem pointCountSP_def (C_box T : ℝ) (S P : ℤ) :
    pointCountSP C_box T S P =
      (((Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋ ×ˢ Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋) ×ˢ
          Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋).filter
        (fun t ↦ t.1.1 * t.1.2 + 2 * t.2 * S = S ^ 2 - 4 * P)).card := by
  rfl

/-- Number $N(d, q)$ of pairs $(a, b) \in (\mathbb{Z}/q\mathbb{Z})^2$ with $ab = d$ in
$\mathbb{Z}/q\mathbb{Z}$ (guarded to $0$ when $q = 0$). -/
def congrMulCount (d : ℤ) (q : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else
    let _ : NeZero q := ⟨hq⟩
    ((Finset.univ (α := ZMod q × ZMod q)).filter (fun p ↦ p.1 * p.2 = (d : ZMod q))).card

/-- At modulus $0$, `Papers.arxiv_2411_14181.congrMulCount` evaluates to $0$. -/
@[simp, grind =]
theorem congrMulCount_zero (d : ℤ) : congrMulCount d 0 = 0 := by
  simp [congrMulCount]

/-- Definitional unfolding of `Papers.arxiv_2411_14181.congrMulCount` for positive modulus $q$. -/
theorem congrMulCount_def (d : ℤ) (q : ℕ) [NeZero q] :
    congrMulCount d q =
      ((Finset.univ (α := ZMod q × ZMod q)).filter (fun p ↦ p.1 * p.2 = (d : ZMod q))).card := by
  simp [congrMulCount, NeZero.ne q]

/-- At modulus $1$, `Papers.arxiv_2411_14181.congrMulCount` evaluates to $1$. -/
@[simp, grind =]
theorem congrMulCount_one (d : ℤ) : congrMulCount d 1 = 1 := by
  rw [congrMulCount_def]
  simp [Subsingleton.elim _ (d : ZMod 1)]

/-! ### 2. Residue-class hyperbola bounds (Lemma 4.1) -/

private lemma mem_Icc_floor_abs_le {x : ℝ} {z : ℤ} (hz : z ∈ Finset.Icc (-⌊x⌋) ⌊x⌋) :
    |(z : ℝ)| ≤ x := by
  rcases Finset.mem_Icc.mp hz with ⟨h1, h2⟩
  rw [abs_le]
  have h1' : (-⌊x⌋ : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
  have h2' : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h2
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  exact ⟨by linarith, by linarith⟩

private lemma card_Icc_int_zmod_eq_le {L R : ℝ} (hLR : L ≤ R) {S : ℕ} (hS : 1 ≤ S) (v : ℤ) :
    (((Finset.Icc ⌈L⌉ ⌊R⌋).filter (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S))).card : ℝ) ≤
      (R - L) / (S : ℝ) + 1 := by
  let _ : NeZero S := ⟨by omega⟩
  set F := (Finset.Icc ⌈L⌉ ⌊R⌋).filter (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S))
  have hS_pos : (0 : ℝ) < S := by positivity
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.card_empty, Nat.cast_zero]
    linarith [div_nonneg (sub_nonneg.mpr hLR) hS_pos.le]
  · set b₀ := F.min' hF
    have hb₀_mem : b₀ ∈ F := Finset.min'_mem F hF
    have hb₀_mod : (b₀ : ZMod S) = (v : ZMod S) := (Finset.mem_filter.mp hb₀_mem).2
    have hLb₀ : L ≤ (b₀ : ℝ) :=
      (Int.ceil_le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₀_mem).1).1
    let M : ℕ := ⌊(R - L) / (S : ℝ)⌋₊
    have hM_le : (M : ℝ) ≤ (R - L) / (S : ℝ) :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hLR) hS_pos.le)
    have hstep_eq : ∀ b ∈ F, (((b - b₀) / (S : ℤ)).toNat : ℤ) * (S : ℤ) = b - b₀ := by
      intro b hb
      have hb_ge : b₀ ≤ b := Finset.min'_le F b hb
      have hdvd : (S : ℤ) ∣ b - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
          (Finset.mem_filter.mp hb).2, hb₀_mod, sub_self]
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hb_ge) (by positivity))]
      exact Int.ediv_mul_cancel hdvd
    have hmap : ∀ b ∈ F, ((b - b₀) / (S : ℤ)).toNat ∈ Finset.range (M + 1) := by
      intro b hb
      have hbR : (b : ℝ) ≤ R :=
        (Int.le_floor).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hq_real : ((((b - b₀) / (S : ℤ)).toNat : ℕ) : ℝ) * (S : ℝ) = (b : ℝ) - (b₀ : ℝ) := by
        exact_mod_cast hstep_eq b hb
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.le_floor ((le_div_iff₀ hS_pos).mpr ?_)
      linarith
    have hinj : Set.InjOn (fun b : ℤ ↦ ((b - b₀) / (S : ℤ)).toNat) F := by
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp only at heq
      have h1 := hstep_eq b₁ hb₁
      have h2 := hstep_eq b₂ hb₂
      rw [heq] at h1
      linarith
    have hcard : F.card ≤ M + 1 :=
      (Finset.card_le_card_of_injOn (fun b ↦ ((b - b₀) / (S : ℤ)).toNat) hmap hinj).trans_eq
        (Finset.card_range (M + 1))
    have hcard_real : (F.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard
    linarith

private lemma sum_inv_succ_range_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (max 1 (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hratio : (k : ℝ) / ((k : ℝ) + 1) = -((k : ℝ) + 1)⁻¹ + 1 := by
        field_simp [hk1_pos.ne']; ring
      have hlog_step : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -((k : ℝ) + 1)⁻¹ := by
          rw [Real.log_le_iff_le_exp (div_pos hk_pos hk1_pos), hratio]
          exact Real.add_one_le_exp _
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        linarith
      rw [max_eq_right hk1] at ih
      have hmax_k1 : max 1 ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        push_cast; exact max_eq_right (by linarith)
      rw [hmax_k1]
      linarith

private lemma card_Icc_int_zmod_le_of_nonneg {B S : ℕ} (hS : 1 ≤ S) (u : ℤ)
    {F : Finset ℤ}
    (hsub : F ⊆ (Finset.Icc 1 (B : ℤ)).filter (fun a ↦ (a : ZMod S) = (u : ZMod S))) :
    (F.card : ℝ) ≤ 2 * (B : ℝ) / (S : ℝ) + 1 := by
  let _ : NeZero S := ⟨by omega⟩
  have hS_pos : (0 : ℝ) < S := by positivity
  have hsub' : F ⊆ (Finset.Icc ⌈(0 : ℝ)⌉ ⌊(B : ℝ)⌋).filter
      (fun a ↦ (a : ZMod S) = (u : ZMod S)) := by
    intro a ha
    rcases Finset.mem_filter.mp (hsub ha) with ⟨ha_Icc, ha_mod⟩
    rcases Finset.mem_Icc.mp ha_Icc with ⟨ha1, ha2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ha_mod⟩
    · simp only [Int.ceil_zero]; linarith
    · rwa [Int.floor_natCast]
  have hle1 : (F.card : ℝ) ≤
      (((Finset.Icc ⌈(0 : ℝ)⌉ ⌊(B : ℝ)⌋).filter
        (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub'
  have hle2 := card_Icc_int_zmod_eq_le (Nat.cast_nonneg B) hS u
  have hdiv : ((B : ℝ) - 0) / (S : ℝ) ≤ 2 * (B : ℝ) / (S : ℝ) := by
    rw [sub_zero]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) B]) hS_pos.le
  calc
    (F.card : ℝ) ≤
        (((Finset.Icc ⌈(0 : ℝ)⌉ ⌊(B : ℝ)⌋).filter
          (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))).card : ℝ) := hle1
    _ ≤ ((B : ℝ) - 0) / (S : ℝ) + 1 := hle2
    _ ≤ 2 * (B : ℝ) / (S : ℝ) + 1 := by linarith

private lemma sum_inv_pos_int_zmod_eq_le {S B : ℕ} (hS : 1 ≤ S) (u : ℤ) :
    ∑ a ∈ (Finset.Icc ((S : ℤ) + 1) (B : ℤ)).filter
        (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S)), ((a : ℝ))⁻¹ ≤
      (S : ℝ)⁻¹ * (1 + Real.log (max 1 (2 * (B : ℝ) / (S : ℝ) + 1))) := by
  let _ : NeZero S := ⟨by omega⟩
  set F := (Finset.Icc ((S : ℤ) + 1) (B : ℤ)).filter (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))
  have hS_pos : (0 : ℝ) < S := by positivity
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.sum_empty]
    have : 0 ≤ Real.log (max 1 (2 * (B : ℝ) / (S : ℝ) + 1)) := Real.log_nonneg (le_max_left 1 _)
    positivity
  · let e : Fin F.card ↪o ℤ := F.orderEmbOfFin rfl
    have he_mem : ∀ j : Fin F.card, e j ∈ F := fun j ↦ F.orderEmbOfFin_mem rfl j
    have he_step : ∀ j : ℕ, (hj : j < F.card) →
        ((j + 1 : ℕ) : ℝ) * (S : ℝ) ≤ (e ⟨j, hj⟩ : ℝ) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hge : (S : ℤ) + 1 ≤ e ⟨0, hj⟩ :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (he_mem ⟨0, hj⟩)).1).1
        have hge_r : (S : ℝ) + 1 ≤ (e ⟨0, hj⟩ : ℝ) := by exact_mod_cast hge
        simp only [zero_add, Nat.cast_one, one_mul]; linarith
      | succ j ih =>
        intro hj
        have hj' : j < F.card := Nat.lt_of_succ_lt hj
        have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        have hdvd : (S : ℤ) ∣ e ⟨j + 1, hj⟩ - e ⟨j, hj'⟩ := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
            (Finset.mem_filter.mp (he_mem ⟨j + 1, hj⟩)).2,
            (Finset.mem_filter.mp (he_mem ⟨j, hj'⟩)).2, sub_self]
        have hdiff_r : (S : ℝ) ≤ (e ⟨j + 1, hj⟩ : ℝ) - (e ⟨j, hj'⟩ : ℝ) := by
          exact_mod_cast Int.le_of_dvd (sub_pos.mpr hlt) hdvd
        have hprev := ih hj'
        push_cast at hprev ⊢; linarith
    have hsum_eq : ∑ a ∈ F, ((a : ℝ))⁻¹ = ∑ j : Fin F.card, ((e j : ℝ))⁻¹ := by
      calc
        ∑ a ∈ F, ((a : ℝ))⁻¹
          = ∑ a ∈ Finset.univ.map e.toEmbedding, ((a : ℝ))⁻¹ := by
              rw [F.map_orderEmbOfFin_univ rfl]
        _ = ∑ j : Fin F.card, ((e j : ℝ))⁻¹ := Finset.sum_map _ _ _
    have hsum_le : ∑ j : Fin F.card, ((e j : ℝ))⁻¹ ≤
        (S : ℝ)⁻¹ * ∑ j ∈ Finset.range F.card, ((j : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) * (S : ℝ) := by positivity
      have hinv := inv_anti₀ hj_pos (he_step j.1 j.2)
      rw [mul_inv, mul_comm] at hinv
      simpa [Nat.cast_add, Nat.cast_one] using hinv
    have hF_card : (F.card : ℝ) ≤ 2 * (B : ℝ) / (S : ℝ) + 1 := by
      refine card_Icc_int_zmod_le_of_nonneg hS u fun a ha ↦ ?_
      rcases Finset.mem_filter.mp ha with ⟨ha_Icc, ha_mod⟩
      rcases Finset.mem_Icc.mp ha_Icc with ⟨ha1, ha2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha2⟩, ha_mod⟩
    have hlog_mono : Real.log (max 1 (F.card : ℝ)) ≤
        Real.log (max 1 (2 * (B : ℝ) / (S : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (max_le_max_left 1 hF_card)
    rw [hsum_eq]
    calc
      ∑ j : Fin F.card, ((e j : ℝ))⁻¹
        ≤ (S : ℝ)⁻¹ * ∑ j ∈ Finset.range F.card, ((j : ℝ) + 1)⁻¹ := hsum_le
      _ ≤ (S : ℝ)⁻¹ * (1 + Real.log (max 1 (F.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_range_le F.card) (by positivity)
      _ ≤ (S : ℝ)⁻¹ * (1 + Real.log (max 1 (2 * (B : ℝ) / (S : ℝ) + 1))) := by gcongr

private lemma card_hyperbola_pos_a_le {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {T : ℝ} (hT : 1 ≤ T) {S : ℕ} (hS1 : 1 ≤ S) (_hST : (S : ℝ) ≤ C₁ * T) (u v P : ℤ) :
    (((Finset.Icc ((S : ℤ) + 1) ⌊C₁ * T⌋ ×ˢ Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
        (fun p ↦ (p.1 : ZMod S) = (u : ZMod S) ∧ (p.2 : ZMod S) = (v : ZMod S) ∧
          |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * S)).card : ℝ) ≤
      (2 * C₂ + 2 * C₁) * (T / S) * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1))) := by
  let _ : NeZero S := ⟨by omega⟩
  have hS_pos : (0 : ℝ) < S := by positivity
  set B : ℕ := ⌊C₁ * T⌋₊
  have hB_eq : (B : ℤ) = ⌊C₁ * T⌋ := Int.natCast_floor_eq_floor (by positivity)
  have hB_le : (B : ℝ) ≤ C₁ * T := Nat.floor_le (by positivity)
  set Fa := (Finset.Icc ((S : ℤ) + 1) (B : ℤ)).filter
    (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))
  set G := (Finset.Icc ((S : ℤ) + 1) ⌊C₁ * T⌋ ×ˢ Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
    (fun p ↦ (p.1 : ZMod S) = (u : ZMod S) ∧ (p.2 : ZMod S) = (v : ZMod S) ∧
      |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * S)
  have hG_eq : G.card = ∑ a ∈ Fa,
      ((Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
        (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S) ∧
          |(a : ℝ) * b + 4 * P| ≤ C₂ * T * S)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr (by rw [hB_eq]) fun a _ ↦ ?_
    by_cases ha : (a : ZMod S) = (u : ZMod S)
    · simp [ha]
    · simp [ha]
  have hfiber : ∀ a ∈ Fa,
      (((Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
          (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S) ∧
            |(a : ℝ) * b + 4 * P| ≤ C₂ * T * S)).card : ℝ) ≤
        2 * C₂ * T * ((a : ℝ))⁻¹ + 1 := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have : (S : ℝ) + 1 ≤ (a : ℝ) :=
        by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      linarith
    let L : ℝ := (-C₂ * T * (S : ℝ) - 4 * (P : ℝ)) / (a : ℝ)
    let R : ℝ := (C₂ * T * (S : ℝ) - 4 * (P : ℝ)) / (a : ℝ)
    have hLR : L ≤ R := by
      dsimp [L, R]
      rw [div_le_div_iff_of_pos_right ha_pos]
      nlinarith [show 0 ≤ C₂ * T * S by positivity]
    have hsub_fib :
        (Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
          (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S) ∧ |(a : ℝ) * b + 4 * P| ≤ C₂ * T * S) ⊆
        (Finset.Icc ⌈L⌉ ⌊R⌋).filter (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hbv, hab⟩
      rw [abs_le] at hab
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, hbv⟩
      · dsimp [L]; rw [div_le_iff₀ ha_pos]; linarith
      · dsimp [R]; rw [le_div_iff₀ ha_pos]; linarith
    have hle1 :
        (((Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
            (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S) ∧
              |(a : ℝ) * b + 4 * P| ≤ C₂ * T * S)).card : ℝ) ≤
          (((Finset.Icc ⌈L⌉ ⌊R⌋).filter (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_fib
    have hle2 := card_Icc_int_zmod_eq_le hLR hS1 v
    have hRL_eq : (R - L) / (S : ℝ) = 2 * C₂ * T * ((a : ℝ))⁻¹ := by
      dsimp [L, R]; field_simp [ha_pos.ne', hS_pos.ne']; ring
    linarith
  have hFa_card : (Fa.card : ℝ) ≤ 2 * C₁ * (T / S) := by
    rcases Fa.eq_empty_or_nonempty with hFa | ⟨a₀, ha₀⟩
    · rw [hFa, Finset.card_empty, Nat.cast_zero]; positivity
    · have ha₀_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1
      have hSB : (S : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : S ≤ B)
      have hsub_Fa : Fa ⊆ (Finset.Icc ⌈(S : ℝ)⌉ ⌊(B : ℝ)⌋).filter
          (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S)) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_Icc, ha_mod⟩
        rcases Finset.mem_Icc.mp ha_Icc with ⟨ha1, ha2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ha_mod⟩
        · rw [Int.ceil_natCast]; omega
        · rwa [Int.floor_natCast]
      have hle1 : (Fa.card : ℝ) ≤
          (((Finset.Icc ⌈(S : ℝ)⌉ ⌊(B : ℝ)⌋).filter
            (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_Fa
      have hle2 := card_Icc_int_zmod_eq_le hSB hS1 u
      have hB_div : (B : ℝ) / (S : ℝ) ≤ C₁ * (T / S) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hB_le hS_pos.le
      have hBS_eq : ((B : ℝ) - (S : ℝ)) / (S : ℝ) + 1 = (B : ℝ) / (S : ℝ) := by
        field_simp [hS_pos.ne']; ring
      linarith
  have hB_div2 : 2 * (B : ℝ) / (S : ℝ) + 1 ≤ 2 * C₁ * (T / S) + 1 := by
    have h1 : (B : ℝ) / (S : ℝ) ≤ C₁ * (T / S) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hB_le hS_pos.le
    have h2 : 2 * (B : ℝ) / (S : ℝ) = 2 * ((B : ℝ) / (S : ℝ)) := mul_div_assoc _ _ _
    linarith
  have hlog_ge_one : 1 ≤ 1 + Real.log (max 1 (2 * C₁ * (T / S) + 1)) := by
    linarith [Real.log_nonneg (le_max_left 1 (2 * C₁ * (T / S) + 1))]
  rw [hG_eq, Nat.cast_sum]
  calc
    ∑ a ∈ Fa,
        (((Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
            (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S) ∧
              |(a : ℝ) * b + 4 * P| ≤ C₂ * T * S)).card : ℝ)
      ≤ ∑ a ∈ Fa, (2 * C₂ * T * ((a : ℝ))⁻¹ + 1) := Finset.sum_le_sum hfiber
    _ = 2 * C₂ * T * (∑ a ∈ Fa, ((a : ℝ))⁻¹) + (Fa.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 * C₂ * T * ((S : ℝ)⁻¹ * (1 + Real.log (max 1 (2 * (B : ℝ) / (S : ℝ) + 1)))) +
          2 * C₁ * (T / S) := by
        gcongr
        exact sum_inv_pos_int_zmod_eq_le (B := B) hS1 u
    _ ≤ 2 * C₂ * T * ((S : ℝ)⁻¹ * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1)))) +
          2 * C₁ * (T / S) * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1))) :=
        add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hlog_ge_one)
    _ = (2 * C₂ + 2 * C₁) * (T / S) * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1))) := by
        rw [div_eq_mul_inv]; ring

/-- **Modular hyperbola residue-class bound** (Lemma 4.1): for
$1 \le S \le C_1 T$ and arbitrary $u, v, P \in \mathbb{Z}$, the number of pairs
$(a, b) \in [-\lfloor C_1 T \rfloor, \lfloor C_1 T \rfloor]^2$ satisfying $(a, b) \equiv (u, v)
\pmod{S}$ and $|ab + 4P| \le C_2 T S$ is $O((T / S) \log(2 + T / S))$. -/
theorem exists_hyperbola_congr_card_le {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {T : ℝ}, 1 ≤ T → ∀ {S : ℕ}, 1 ≤ S → (S : ℝ) ≤ C₁ * T → ∀ (u v P : ℤ),
        (((Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋ ×ˢ Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋).filter
            (fun p ↦ (p.1 : ZMod S) = (u : ZMod S) ∧ (p.2 : ZMod S) = (v : ZMod S) ∧
              |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * S)).card : ℝ) ≤
          K * (T / S) * Real.log (2 + T / S) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L₀ : ℝ := (1 + Real.log (1 + 2 * C₁)) / Real.log 2 + 1
  have hL₀_pos : 0 < L₀ := by
    have : 0 < Real.log (1 + 2 * C₁) := Real.log_pos (by linarith)
    positivity
  let K : ℝ := (9 * C₁ + 2 * (2 * C₂ + 2 * C₁) * L₀) / Real.log 2
  refine ⟨K, by positivity, ?_⟩
  intro T hT S hS1 hST u v P
  let _ : NeZero S := ⟨by omega⟩
  have hS_pos : (0 : ℝ) < S := by positivity
  have hTS_nn : 0 ≤ T / (S : ℝ) := div_nonneg (by linarith) hS_pos.le
  have hlog_ge : Real.log 2 ≤ Real.log (2 + T / (S : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.log (2 + T / (S : ℝ)) := lt_of_lt_of_le hlog2_pos hlog_ge
  set I := Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋
  let pred : ℤ × ℤ → Prop := fun p ↦
    (p.1 : ZMod S) = (u : ZMod S) ∧ (p.2 : ZMod S) = (v : ZMod S) ∧
      |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * S
  set All := (I ×ˢ I).filter pred
  set Small := (Finset.Icc (-(S : ℤ)) (S : ℤ) ×ˢ I).filter pred
  set Pos := (Finset.Icc ((S : ℤ) + 1) ⌊C₁ * T⌋ ×ˢ I).filter pred
  set Neg := (Finset.Icc (-⌊C₁ * T⌋) (-(S : ℤ) - 1) ×ˢ I).filter pred
  have hsub_union : All ⊆ Small ∪ (Pos ∪ Neg) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_pred⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨ha1, ha2⟩
    dsimp only [Small, Pos, Neg]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    by_cases h1 : p.1 ≤ -(S : ℤ) - 1
    · exact Or.inr (Or.inr ⟨⟨⟨ha1, h1⟩, hp2⟩, hp_pred⟩)
    · by_cases h2 : (S : ℤ) + 1 ≤ p.1
      · exact Or.inr (Or.inl ⟨⟨⟨h2, ha2⟩, hp2⟩, hp_pred⟩)
      · exact Or.inl ⟨⟨⟨by omega, by omega⟩, hp2⟩, hp_pred⟩
  have hsmall_bd : (Small.card : ℝ) ≤ 9 * C₁ * (T / S) := by
    have hsub_prod : Small ⊆
        (Finset.Icc ⌈(-(S : ℝ))⌉ ⌊(S : ℝ)⌋).filter (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S)) ×ˢ
        (Finset.Icc ⌈(-(C₁ * T))⌉ ⌊C₁ * T⌋).filter (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hpu, hpv, _⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      rw [Int.ceil_neg, Int.ceil_neg, Int.floor_natCast]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, hpu⟩,
        Finset.mem_filter.mpr ⟨hp2, hpv⟩⟩
    have hle1 : (Small.card : ℝ) ≤
        (((Finset.Icc ⌈(-(S : ℝ))⌉ ⌊(S : ℝ)⌋).filter
          (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))).card : ℝ) *
        (((Finset.Icc ⌈(-(C₁ * T))⌉ ⌊C₁ * T⌋).filter
          (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S))).card : ℝ) := by
      rw [← Nat.cast_mul, ← Finset.card_product]
      exact_mod_cast Finset.card_le_card hsub_prod
    have ha_bd := card_Icc_int_zmod_eq_le (by linarith : -(S : ℝ) ≤ (S : ℝ)) hS1 u
    have hb_bd := card_Icc_int_zmod_eq_le
      (by linarith [mul_nonneg hC₁.le (show 0 ≤ T by linarith)] : -(C₁ * T) ≤ C₁ * T) hS1 v
    have h1_le : (1 : ℝ) ≤ C₁ * (T / S) := by rw [← mul_div_assoc, one_le_div hS_pos]; exact hST
    have ha_bd' : (((Finset.Icc ⌈(-(S : ℝ))⌉ ⌊(S : ℝ)⌋).filter
        (fun a : ℤ ↦ (a : ZMod S) = (u : ZMod S))).card : ℝ) ≤ 3 := by
      have : ((S : ℝ) - -(S : ℝ)) / (S : ℝ) = 2 := by field_simp [hS_pos.ne']; ring
      linarith
    have hb_bd' : (((Finset.Icc ⌈(-(C₁ * T))⌉ ⌊C₁ * T⌋).filter
        (fun b : ℤ ↦ (b : ZMod S) = (v : ZMod S))).card : ℝ) ≤ 3 * C₁ * (T / S) := by
      have : (C₁ * T - -(C₁ * T)) / (S : ℝ) = 2 * C₁ * (T / S) := by field_simp [hS_pos.ne']; ring
      linarith
    nlinarith [div_nonneg (show 0 ≤ T by linarith) hS_pos.le]
  have hpos_bd := card_hyperbola_pos_a_le hC₁ hC₂ hT hS1 hST u v P
  have hneg_bd : (Neg.card : ℝ) ≤
      (2 * C₂ + 2 * C₁) * (T / S) * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1))) := by
    let flip : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-p.1, -p.2)
    have hflip_map : ∀ p ∈ Neg, flip p ∈
        (Finset.Icc ((S : ℤ) + 1) ⌊C₁ * T⌋ ×ˢ I).filter
          (fun q ↦ (q.1 : ZMod S) = ((-u : ℤ) : ZMod S) ∧
            (q.2 : ZMod S) = ((-v : ℤ) : ZMod S) ∧
            |(q.1 : ℝ) * q.2 + 4 * P| ≤ C₂ * T * S) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hpu, hpv, hpabs⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      rcases Finset.mem_Icc.mp hp1 with ⟨ha1, ha2⟩
      rcases Finset.mem_Icc.mp hp2 with ⟨hb1, hb2⟩
      dsimp only [flip]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by simp [hpu], by simp [hpv], ?_⟩
      simpa [Int.cast_neg] using hpabs
    have hflip_inj : Set.InjOn flip (Neg : Set (ℤ × ℤ)) := fun p₁ _ p₂ _ h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [flip] at h1 h2
      ext <;> omega
    have hle : (Neg.card : ℝ) ≤
        (((Finset.Icc ((S : ℤ) + 1) ⌊C₁ * T⌋ ×ˢ I).filter
          (fun q ↦ (q.1 : ZMod S) = ((-u : ℤ) : ZMod S) ∧
            (q.2 : ZMod S) = ((-v : ℤ) : ZMod S) ∧
            |(q.1 : ℝ) * q.2 + 4 * P| ≤ C₂ * T * S)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn flip hflip_map hflip_inj
    exact hle.trans (card_hyperbola_pos_a_le hC₁ hC₂ hT hS1 hST (-u) (-v) P)
  have hlog_factor :
      1 + Real.log (max 1 (2 * C₁ * (T / S) + 1)) ≤ L₀ * Real.log (2 + T / S) := by
    have hmax_eq : max 1 (2 * C₁ * (T / S) + 1) = 2 * C₁ * (T / S) + 1 :=
      max_eq_right (by linarith [mul_nonneg hC₁.le hTS_nn])
    have hlog_le : Real.log (max 1 (2 * C₁ * (T / S) + 1)) ≤
        Real.log (1 + 2 * C₁) + Real.log (2 + T / S) := by
      rw [hmax_eq]
      calc Real.log (2 * C₁ * (T / S) + 1)
          ≤ Real.log ((1 + 2 * C₁) * (2 + T / S)) :=
            Real.log_le_log (by positivity) (by nlinarith)
        _ = Real.log (1 + 2 * C₁) + Real.log (2 + T / S) :=
            Real.log_mul (by positivity) (by positivity)
    have h1_le_log : 1 ≤ Real.log (2 + T / S) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
    have hconst_nn : 0 ≤ 1 + Real.log (1 + 2 * C₁) := by
      linarith [Real.log_pos (by linarith : (1 : ℝ) < 1 + 2 * C₁)]
    dsimp [L₀]
    nlinarith [show ((1 + Real.log (1 + 2 * C₁)) / Real.log 2 + 1) * Real.log (2 + T / S) =
      (1 + Real.log (1 + 2 * C₁)) * (Real.log (2 + T / S) / Real.log 2) + Real.log (2 + T / S) by
      ring]
  have hcard_union : (All.card : ℝ) ≤ (Small.card : ℝ) + ((Pos.card : ℝ) + (Neg.card : ℝ)) := by
    have h1 : All.card ≤ (Small ∪ (Pos ∪ Neg)).card := Finset.card_le_card hsub_union
    have h2 : (Small ∪ (Pos ∪ Neg)).card ≤ Small.card + (Pos ∪ Neg).card := Finset.card_union_le _ _
    have h3 : (Pos ∪ Neg).card ≤ Pos.card + Neg.card := Finset.card_union_le _ _
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
  have h1_le_log : 1 ≤ Real.log (2 + T / S) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    (All.card : ℝ)
      ≤ (Small.card : ℝ) + ((Pos.card : ℝ) + (Neg.card : ℝ)) := hcard_union
    _ ≤ 9 * C₁ * (T / S) +
          2 * ((2 * C₂ + 2 * C₁) * (T / S) * (1 + Real.log (max 1 (2 * C₁ * (T / S) + 1)))) := by
        linarith
    _ ≤ 9 * C₁ * (T / S) * (Real.log (2 + T / S) / Real.log 2) +
          2 * ((2 * C₂ + 2 * C₁) * (T / S) * (L₀ * Real.log (2 + T / S))) :=
        add_le_add (le_mul_of_one_le_right (by positivity) h1_le_log) (by gcongr)
    _ ≤ K * (T / S) * Real.log (2 + T / S) := by
        dsimp [K]
        have hpos_term : 0 ≤ 2 * (2 * C₂ + 2 * C₁) * L₀ * (T / S) * Real.log (2 + T / S) := by
          positivity
        have hdiv_ge : 2 * (2 * C₂ + 2 * C₁) * L₀ * (T / S) * Real.log (2 + T / S) ≤
            (2 * (2 * C₂ + 2 * C₁) * L₀ / Real.log 2) * (T / S) * Real.log (2 + T / S) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          nlinarith
        linarith [show ((9 * C₁ + 2 * (2 * C₂ + 2 * C₁) * L₀) / Real.log 2) * (T / S) *
            Real.log (2 + T / S) =
          9 * C₁ * (T / S) * (Real.log (2 + T / S) / Real.log 2) +
            (2 * (2 * C₂ + 2 * C₁) * L₀ / Real.log 2) * (T / S) * Real.log (2 + T / S) by ring]

/-- **Reduction of $N_{S,P}(T)$ to $N(-4P, |S|)$** (Lemma 4.1):
for $1 \le T$, $0 < |S| \le C_S T$, and $|P| \le C_P T^2$,
$N_{S,P}(T) \ll (T / |S|) \log(2 + T / |S|) N(-4P, |S|)$. -/
theorem exists_pointCountSP_le_congrMulCount {C_box C_S C_P : ℝ}
    (hC_box : 0 < C_box) (hC_S : 0 < C_S) (_hC_P : 0 < C_P) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {T : ℝ}, 1 ≤ T → ∀ {S P : ℤ}, S ≠ 0 → |(S : ℝ)| ≤ C_S * T →
        |(P : ℝ)| ≤ C_P * T ^ 2 →
        (pointCountSP C_box T S P : ℝ) ≤
          K * (T / |(S : ℝ)|) * Real.log (2 + T / |(S : ℝ)|) *
            (congrMulCount (-4 * P) S.natAbs : ℝ) := by
  let C₁ : ℝ := max C_box C_S
  let C₂ : ℝ := C_S + 2 * C_box
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_box (le_max_left _ _)
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨K, hK_pos, hK⟩ := exists_hyperbola_congr_card_le hC₁ hC₂
  refine ⟨K, hK_pos, ?_⟩
  intro T hT S P hS_ne hS_bd _hP_bd
  set q : ℕ := S.natAbs
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hS_ne)
  let _ : NeZero q := ⟨by omega⟩
  have hq_real : (q : ℝ) = |(S : ℝ)| := by
    dsimp [q]; rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hq_le : (q : ℝ) ≤ C₁ * T := by
    rw [hq_real]; exact hS_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hfl_le : ⌊C_box * T⌋ ≤ ⌊C₁ * T⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set Box := Finset.Icc (-⌊C_box * T⌋) ⌊C_box * T⌋
  set Box₁ := Finset.Icc (-⌊C₁ * T⌋) ⌊C₁ * T⌋
  set Sols := ((Box ×ˢ Box) ×ˢ Box).filter (fun t ↦ t.1.1 * t.1.2 + 2 * t.2 * S = S ^ 2 - 4 * P)
  set Pairs := (Box₁ ×ˢ Box₁).filter
    (fun p ↦ (p.1 : ZMod q) * (p.2 : ZMod q) = ((-4 * P : ℤ) : ZMod q) ∧
      |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * q)
  have hproj_map : ∀ t ∈ Sols, t.1 ∈ Pairs := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_mem, heq⟩
    rcases Finset.mem_product.mp ht_mem with ⟨ht1, hc_mem⟩
    rcases Finset.mem_product.mp ht1 with ⟨ha_mem, hb_mem⟩
    have ha1 : t.1.1 ∈ Box₁ := Finset.Icc_subset_Icc (neg_le_neg hfl_le) hfl_le ha_mem
    have hb1 : t.1.2 ∈ Box₁ := Finset.Icc_subset_Icc (neg_le_neg hfl_le) hfl_le hb_mem
    have hfac : t.1.1 * t.1.2 + 4 * P = S * (S - 2 * t.2) := by linarith
    have hmod : (t.1.1 : ZMod q) * (t.1.2 : ZMod q) = ((-4 * P : ℤ) : ZMod q) := by
      have hdvd : (q : ℤ) ∣ t.1.1 * t.1.2 + 4 * P :=
        dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) ⟨S - 2 * t.2, hfac⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul] at hdvd
      push_cast; rw [neg_mul, eq_neg_iff_add_eq_zero]; simpa [mul_assoc] using hdvd
    have hc_abs : |(t.2 : ℝ)| ≤ C_box * T := mem_Icc_floor_abs_le hc_mem
    have habs : |(t.1.1 : ℝ) * t.1.2 + 4 * P| ≤ C₂ * T * q := by
      have hfac_r : (t.1.1 : ℝ) * t.1.2 + 4 * P = (S : ℝ) * ((S : ℝ) - 2 * (t.2 : ℝ)) := by
        exact_mod_cast hfac
      rw [hfac_r, abs_mul, ← hq_real, mul_comm (q : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)
      have htri : |(S : ℝ) - 2 * (t.2 : ℝ)| ≤ |(S : ℝ)| + 2 * |(t.2 : ℝ)| := by
        calc |(S : ℝ) - 2 * (t.2 : ℝ)|
            ≤ |(S : ℝ)| + |2 * (t.2 : ℝ)| := abs_sub _ _
          _ = |(S : ℝ)| + 2 * |(t.2 : ℝ)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [C₂]; linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, hmod, habs⟩
  have hproj_inj : Set.InjOn Prod.fst (Sols : Set ((ℤ × ℤ) × ℤ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    rw [heq] at h1
    have hc_eq : t₁.2 = t₂.2 := mul_right_cancel₀ (by positivity : (2 : ℤ) ≠ 0)
      (mul_right_cancel₀ hS_ne (by linarith))
    exact Prod.ext heq hc_eq
  have hcard_le_pairs : pointCountSP C_box T S P ≤ Pairs.card := by
    rw [pointCountSP_def]
    exact Finset.card_le_card_of_injOn Prod.fst hproj_map hproj_inj
  set U := (Finset.univ (α := ZMod q × ZMod q)).filter
    (fun r : ZMod q × ZMod q ↦ r.1 * r.2 = ((-4 * P : ℤ) : ZMod q))
  have hU_card : U.card = congrMulCount (-4 * P) q := (congrMulCount_def (-4 * P) q).symm
  have hpairs_eq : Pairs.card = ∑ r ∈ U,
      ((Box₁ ×ˢ Box₁).filter (fun p ↦
        (p.1 : ZMod q) = ((r.1.val : ℤ) : ZMod q) ∧
        (p.2 : ZMod q) = ((r.2.val : ℤ) : ZMod q) ∧
        |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * q)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hpart : ∀ p ∈ Box₁ ×ˢ Box₁,
        (if (p.1 : ZMod q) * (p.2 : ZMod q) = ((-4 * P : ℤ) : ZMod q) ∧
            |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * q then 1 else 0) =
        ∑ r ∈ U, if (p.1 : ZMod q) = ((r.1.val : ℤ) : ZMod q) ∧
            (p.2 : ZMod q) = ((r.2.val : ℤ) : ZMod q) ∧
            |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * q then 1 else 0 := by
      intro p _
      by_cases hmod : (p.1 : ZMod q) * (p.2 : ZMod q) = ((-4 * P : ℤ) : ZMod q)
      · have hr_mem : ((p.1 : ZMod q), (p.2 : ZMod q)) ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩
        rw [Finset.sum_eq_single ((p.1 : ZMod q), (p.2 : ZMod q))]
        · simp [hmod]
        · intro r _ hr_ne
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hnot : ¬ ((p.1 : ZMod q) = r.1 ∧ (p.2 : ZMod q) = r.2) := by
            rintro ⟨h1, h2⟩; exact hr_ne (Prod.ext h1.symm h2.symm)
          rw [ite_eq_right (fun h ↦ hnot ⟨h.1, h.2.1⟩)]
        · intro hnot; exact absurd hr_mem hnot
      · simp only [hmod, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_eq : r.1 * r.2 = ((-4 * P : ℤ) : ZMod q) := (Finset.mem_filter.mp hr).2
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hnot : ¬ ((p.1 : ZMod q) = r.1 ∧ (p.2 : ZMod q) = r.2) := by
          rintro ⟨h1, h2⟩; apply hmod; rw [h1, h2, hr_eq]
        rw [ite_eq_right (fun h ↦ hnot ⟨h.1, h.2.1⟩)]
    rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsum_bd : (Pairs.card : ℝ) ≤
      (U.card : ℝ) * (K * (T / q) * Real.log (2 + T / q)) := by
    rw [hpairs_eq, Nat.cast_sum]
    calc
      ∑ r ∈ U,
          (((Box₁ ×ˢ Box₁).filter (fun p ↦
            (p.1 : ZMod q) = ((r.1.val : ℤ) : ZMod q) ∧
            (p.2 : ZMod q) = ((r.2.val : ℤ) : ZMod q) ∧
            |(p.1 : ℝ) * p.2 + 4 * P| ≤ C₂ * T * q)).card : ℝ)
        ≤ ∑ _r ∈ U, K * (T / q) * Real.log (2 + T / q) :=
          Finset.sum_le_sum fun r _ ↦ hK hT hq1 hq_le (r.1.val : ℤ) (r.2.val : ℤ) P
      _ = (U.card : ℝ) * (K * (T / q) * Real.log (2 + T / q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (pointCountSP C_box T S P : ℝ)
      ≤ (Pairs.card : ℝ) := by exact_mod_cast hcard_le_pairs
    _ ≤ (U.card : ℝ) * (K * (T / q) * Real.log (2 + T / q)) := hsum_bd
    _ = K * (T / |(S : ℝ)|) * Real.log (2 + T / |(S : ℝ)|) *
          (congrMulCount (-4 * P) S.natAbs : ℝ) := by
        rw [hU_card, hq_real]; dsimp [q]; ring

/-! ### 3. Local congruence counting and divisor bound (Lemma 4.2) -/

/-- **Chinese remainder multiplicativity of $N(d, q)$** (Lemma 4.2):
if $\gcd(q_1, q_2) = 1$ with $q_1, q_2 \ge 1$, then $N(d, q_1 q_2) = N(d, q_1) N(d, q_2)$. -/
theorem congrMulCount_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (d : ℤ) :
    congrMulCount d (q₁ * q₂) = congrMulCount d q₁ * congrMulCount d q₂ := by
  let _ : NeZero q₁ := ⟨by omega⟩
  let _ : NeZero q₂ := ⟨by omega⟩
  let _ : NeZero (q₁ * q₂) := ⟨by positivity⟩
  rw [congrMulCount_def d (q₁ * q₂), congrMulCount_def d q₁, congrMulCount_def d q₂,
    ← Finset.card_product]
  let crt := ZMod.chineseRemainder hcop
  let φ : ZMod (q₁ * q₂) × ZMod (q₁ * q₂) ≃ (ZMod q₁ × ZMod q₁) × (ZMod q₂ × ZMod q₂) :=
    { toFun := fun p ↦ (((crt p.1).1, (crt p.2).1), ((crt p.1).2, (crt p.2).2))
      invFun := fun q ↦ (crt.symm (q.1.1, q.2.1), crt.symm (q.1.2, q.2.2))
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · intro p hp
    have hcrt : crt (p.1 * p.2) = crt (d : ZMod (q₁ * q₂)) :=
      congrArg crt (Finset.mem_filter.mp hp).2
    rw [map_mul, map_intCast] at hcrt
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hcrt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hcrt⟩⟩
  · intro p₁ _ p₂ _ heq
    exact φ.injective heq
  · intro q hq
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    refine ⟨φ.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply q⟩
    apply crt.injective
    rw [map_mul, map_intCast]
    ext
    · simpa [φ] using (Finset.mem_filter.mp hq1).2
    · simpa [φ] using (Finset.mem_filter.mp hq2).2

private lemma card_mul_zmod_prime_pow_layer {p m t j : ℕ} [NeZero (p ^ t)] (hp : p.Prime)
    (hjm : j ≤ m) (hmt : m ≤ t) (d : ℤ) :
    (((Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
        (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)) ∧ Nat.gcd q.1.val (p ^ t) = p ^ j)).card) ≤
      p ^ t := by
  have hjt : j ≤ t := hjm.trans hmt
  set A := (Finset.univ (α := ZMod (p ^ t))).filter (fun a ↦ Nat.gcd a.val (p ^ t) = p ^ j)
  have hA_card : A.card ≤ p ^ (t - j) := by
    have hmap : ∀ a ∈ A, a.val / p ^ j ∈ Finset.range (p ^ (t - j)) := fun a _ ↦ by
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (pow_pos hp.pos j), ← pow_add,
        Nat.sub_add_cancel hjt]
      exact ZMod.val_lt a
    have hinj : Set.InjOn (fun a : ZMod (p ^ t) ↦ a.val / p ^ j) (A : Set (ZMod (p ^ t))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have hdvd₁ : p ^ j ∣ a₁.val :=
        (Finset.mem_filter.mp ha₁).2 ▸ Nat.gcd_dvd_left a₁.val (p ^ t)
      have hdvd₂ : p ^ j ∣ a₂.val :=
        (Finset.mem_filter.mp ha₂).2 ▸ Nat.gcd_dvd_left a₂.val (p ^ t)
      apply ZMod.val_injective (p ^ t)
      rw [← Nat.div_mul_cancel hdvd₁, ← Nat.div_mul_cancel hdvd₂, heq]
    exact (Finset.card_le_card_of_injOn (s := A) (t := Finset.range (p ^ (t - j)))
      (fun a ↦ a.val / p ^ j) hmap hinj).trans_eq (Finset.card_range _)
  have hS_eq :
      (((Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
        (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)) ∧ Nat.gcd q.1.val (p ^ t) = p ^ j)).card) =
      ∑ a ∈ A,
        ((Finset.univ (α := ZMod (p ^ t))).filter (fun b ↦ a * b = (d : ZMod (p ^ t)))).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : Nat.gcd a.val (p ^ t) = p ^ j
    · simp only [ha, and_true, ↓reduceIte, Finset.card_filter]
    · simp only [ha, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hfiber : ∀ a ∈ A,
      ((Finset.univ (α := ZMod (p ^ t))).filter (fun b ↦ a * b = (d : ZMod (p ^ t)))).card ≤
        p ^ j := by
    intro a ha
    have ha_gcd : Nat.gcd a.val (p ^ t) = p ^ j := (Finset.mem_filter.mp ha).2
    have hpj_dvd_a : p ^ j ∣ a.val := ha_gcd ▸ Nat.gcd_dvd_left a.val (p ^ t)
    set B := (Finset.univ (α := ZMod (p ^ t))).filter (fun b ↦ a * b = (d : ZMod (p ^ t)))
    have hmap : ∀ b ∈ B, b.val / p ^ (t - j) ∈ Finset.range (p ^ j) := fun b _ ↦ by
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (pow_pos hp.pos (t - j)), ← pow_add,
        Nat.add_sub_of_le hjt]
      exact ZMod.val_lt b
    have hinj :
        Set.InjOn (fun b : ZMod (p ^ t) ↦ b.val / p ^ (t - j)) (B : Set (ZMod (p ^ t))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp only at heq
      have hdiff_mod : a * (b₁ - b₂) = 0 := by
        rw [mul_sub, (Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2, sub_self]
      have hdvd_prod : (p ^ t : ℤ) ∣ (a.val : ℤ) * ((b₁.val : ℤ) - (b₂.val : ℤ)) := by
        have h0 : (((a.val : ℤ) * ((b₁.val : ℤ) - (b₂.val : ℤ)) : ℤ) : ZMod (p ^ t)) = 0 := by
          push_cast; simpa using hdiff_mod
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hcop : Nat.Coprime (a.val / p ^ j) (p ^ (t - j)) := by
        have h1 : Nat.gcd (a.val / p ^ j) (p ^ t / p ^ j) = 1 := by
          rw [Nat.gcd_div hpj_dvd_a (pow_dvd_pow p hjt), ha_gcd, Nat.div_self (pow_pos hp.pos j)]
        rwa [Nat.pow_div hjt hp.pos] at h1
      have hdvd_diff : (p ^ (t - j) : ℤ) ∣ (b₁.val : ℤ) - (b₂.val : ℤ) := by
        have hfac_a : (a.val : ℤ) = (p ^ j : ℤ) * ((a.val / p ^ j : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hpj_dvd_a).symm
        have hfac_pt : (p ^ t : ℤ) = (p ^ j : ℤ) * (p ^ (t - j) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le hjt]
        rw [hfac_pt, hfac_a, mul_assoc] at hdvd_prod
        have hpj_ne : (p ^ j : ℤ) ≠ 0 := by
          exact_mod_cast (pow_pos hp.pos j).ne'
        have hdvd2 := (mul_dvd_mul_iff_left hpj_ne).mp hdvd_prod
        exact (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_left hdvd2
      have hmod_eq : b₁.val ≡ b₂.val [MOD p ^ (t - j)] :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd_diff))
      have hdiv_eq : p ^ (t - j) * (b₁.val / p ^ (t - j)) + b₁.val % p ^ (t - j) =
          p ^ (t - j) * (b₂.val / p ^ (t - j)) + b₂.val % p ^ (t - j) := by
        rw [heq, hmod_eq]
      rw [Nat.div_add_mod, Nat.div_add_mod] at hdiv_eq
      exact ZMod.val_injective (p ^ t) hdiv_eq
    exact (Finset.card_le_card_of_injOn (s := B) (t := Finset.range (p ^ j))
      (fun b ↦ b.val / p ^ (t - j)) hmap hinj).trans_eq (Finset.card_range _)
  rw [hS_eq]
  calc
    ∑ a ∈ A, ((Finset.univ (α := ZMod (p ^ t))).filter (fun b ↦ a * b = (d : ZMod (p ^ t)))).card
      ≤ ∑ _a ∈ A, p ^ j := Finset.sum_le_sum hfiber
    _ = A.card * p ^ j := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ p ^ (t - j) * p ^ j := Nat.mul_le_mul_right _ hA_card
    _ = p ^ t := by rw [← pow_add, Nat.sub_add_cancel hjt]

/-- **Prime-power modular hyperbola bound** (Lemma 4.2): if $p$ is
prime, $0 \le m \le t$, and $\gcd(d, p^t) = p^m$, then $N(d, p^t) \le (m + 1) p^t$. -/
theorem congrMulCount_prime_pow_le {p m t : ℕ} (hp : p.Prime) (hmt : m ≤ t) {d : ℤ}
    (hgcd : Nat.gcd d.natAbs (p ^ t) = p ^ m) :
    congrMulCount d (p ^ t) ≤ (m + 1) * p ^ t := by
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  let _ : NeZero (p ^ t) := ⟨hpt_pos.ne'⟩
  rw [congrMulCount_def]
  set All := (Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
    (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)))
  have hpart : All ⊆ (Finset.Icc 0 m).biUnion fun j ↦
      (Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
        (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)) ∧ Nat.gcd q.1.val (p ^ t) = p ^ j) := by
    intro q hq
    have hmul : q.1 * q.2 = (d : ZMod (p ^ t)) := (Finset.mem_filter.mp hq).2
    have hdvd_pt : Nat.gcd q.1.val (p ^ t) ∣ p ^ t := Nat.gcd_dvd_right _ _
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pt
    have hdvd_diff : (p ^ t : ℤ) ∣ (q.1.val : ℤ) * (q.2.val : ℤ) - d := by
      have h0 : (((q.1.val : ℤ) * (q.2.val : ℤ) - d : ℤ) : ZMod (p ^ t)) = 0 := by
        push_cast; simpa [sub_eq_zero] using hmul
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hpj_dvd_prod : (p ^ j : ℤ) ∣ (q.1.val : ℤ) * (q.2.val : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (hj_eq ▸ Nat.gcd_dvd_left _ _)) _
    have hpj_dvd_pt : (p ^ j : ℤ) ∣ (p ^ t : ℤ) := Int.natCast_dvd.mpr (hj_eq ▸ hdvd_pt)
    have hpj_dvd_d : (p ^ j : ℤ) ∣ d := by
      simpa using dvd_sub hpj_dvd_prod (dvd_trans hpj_dvd_pt hdvd_diff)
    have hpj_dvd_pm : p ^ j ∣ p ^ m := by
      rw [← hgcd]; exact Nat.dvd_gcd (Int.natCast_dvd.mp hpj_dvd_d) (hj_eq ▸ hdvd_pt)
    have hjm : j ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpj_dvd_pm
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul, hj_eq⟩⟩
  calc
    All.card ≤ ((Finset.Icc 0 m).biUnion fun j ↦
        (Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
          (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)) ∧ Nat.gcd q.1.val (p ^ t) = p ^ j)).card :=
      Finset.card_le_card hpart
    _ ≤ ∑ j ∈ Finset.Icc 0 m,
        ((Finset.univ (α := ZMod (p ^ t) × ZMod (p ^ t))).filter
          (fun q ↦ q.1 * q.2 = (d : ZMod (p ^ t)) ∧ Nat.gcd q.1.val (p ^ t) = p ^ j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc 0 m, p ^ t :=
      Finset.sum_le_sum fun j hj ↦
        card_mul_zmod_prime_pow_layer hp (Finset.mem_Icc.mp hj).2 hmt d
    _ = (m + 1) * p ^ t := by rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, smul_eq_mul]

/-- **Divisor-function bound for $N(d, q)$** (Lemma 4.2): for all
$d \in \mathbb{Z}$ and $q \ge 1$, $N(d, q) \le \tau(\gcd(d, q)) q$. -/
theorem congrMulCount_le_divisor_mul (d : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    congrMulCount d q ≤ (Nat.gcd d.natAbs q).divisors.card * q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp
    · let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let t := q.factorization p
      have ht_pos : 1 ≤ t := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd q)
      obtain ⟨q', hq_eq⟩ := Nat.ordProj_dvd q p
      have hq'_pos : 1 ≤ q' := by
        rcases eq_or_ne q' 0 with rfl | hne
        · simp at hq_eq; omega
        · exact Nat.one_le_iff_ne_zero.mpr hne
      have hp_not_dvd_q' : ¬ (p ∣ q') := by
        intro hdvd
        have h1 : p ^ (t + 1) ∣ q := by
          rw [hq_eq, pow_succ]; exact mul_dvd_mul_left (p ^ t) hdvd
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp h1
        dsimp [t] at hle; omega
      have hcop : Nat.Coprime (p ^ t) q' := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_q').pow_left t
      have hq'_lt : q' < q := by
        have hpt_gt : 1 < p ^ t := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      obtain ⟨m, hmt, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d.natAbs (p ^ t))
      have hgcd_split : Nat.gcd d.natAbs q = Nat.gcd d.natAbs (p ^ t) * Nat.gcd d.natAbs q' := by
        rw [hq_eq]; exact Nat.Coprime.gcd_mul d.natAbs hcop
      have hgcd_cop : Nat.Coprime (Nat.gcd d.natAbs (p ^ t)) (Nat.gcd d.natAbs q') :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hdiv_split : (Nat.gcd d.natAbs q).divisors.card =
          (m + 1) * (Nat.gcd d.natAbs q').divisors.card := by
        rw [hgcd_split, hgcd_cop.card_divisors_mul, hm_eq, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      calc
        congrMulCount d q
          = congrMulCount d (p ^ t) * congrMulCount d q' := by
            rw [hq_eq]
            exact congrMulCount_mul_of_coprime (Nat.one_le_pow t p hp.pos) hq'_pos hcop d
        _ ≤ ((m + 1) * p ^ t) * ((Nat.gcd d.natAbs q').divisors.card * q') :=
            Nat.mul_le_mul (congrMulCount_prime_pow_le hp hmt hm_eq) (ih q' hq'_lt hq'_pos)
        _ = (Nat.gcd d.natAbs q).divisors.card * q := by
            rw [hdiv_split, hq_eq]; ring

/-! ### 4. Pigeonhole Diophantine bounds on modular lines (Lemma 4.3) -/

private lemma injOn_fst_congr_line {r : ℕ} (hr : 2 ≤ r) (k : ℤ) {M N : ℝ}
    (hMr : M < (r : ℝ) / 2) :
    Set.InjOn Prod.fst
      (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
        (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))) : Set (ℤ × ℤ)) := by
  let _ : NeZero r := ⟨by omega⟩
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := (Finset.mem_filter.mp hp₁).2
  have h2 := (Finset.mem_filter.mp hp₂).2
  rw [heq] at h1
  have hmod : ((p₁.2 - p₂.2 : ℤ) : ZMod r) = 0 := by
    rw [Int.cast_sub, ← h1, ← h2, sub_self]
  have hdvd : (r : ℤ) ∣ p₁.2 - p₂.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hp₁_bd : |(p₁.2 : ℝ)| ≤ M :=
    mem_Icc_floor_abs_le (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
  have hp₂_bd : |(p₂.2 : ℝ)| ≤ M :=
    mem_Icc_floor_abs_le (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
  have hdiff_zero : p₁.2 - p₂.2 = 0 := by
    by_contra hne
    have habs_r : (r : ℝ) ≤ |(p₁.2 : ℝ) - (p₂.2 : ℝ)| := by
      exact_mod_cast Int.le_abs_of_dvd hne hdvd
    have htri : |(p₁.2 : ℝ) - (p₂.2 : ℝ)| ≤ |(p₁.2 : ℝ)| + |(p₂.2 : ℝ)| := abs_sub _ _
    linarith
  exact Prod.ext heq (sub_eq_zero.mp hdiff_zero)

private lemma exists_small_diff_zmod_eq {r : ℕ} (hr : 2 ≤ r) (k : ℤ) {M N : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hMr : M < (r : ℝ) / 2)
    (hK : 1 ≤ (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
      (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card)) :
    ∃ q : ℕ, ∃ d : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ N ∧
      (q : ℝ) ≤ N / (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
        (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ) ∧
      |(d : ℝ)| ≤ 2 * M ∧ ((k : ZMod r) * (q : ZMod r)) = (d : ZMod r) := by
  let _ : NeZero r := ⟨by omega⟩
  set A := (Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
    (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))
  set K := A.card
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rcases eq_or_lt_of_le hK with hK1 | hK2
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_mod⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨hs1, hs2⟩
    have hq_eq : ((p.1.toNat : ℕ) : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hp1_le : (p.1 : ℝ) ≤ N :=
      (by exact_mod_cast hs2 : (p.1 : ℝ) ≤ (⌊N⌋ : ℝ)).trans (Int.floor_le N)
    refine ⟨p.1.toNat, p.2, by omega, ?_, ?_, (mem_Icc_floor_abs_le hp2).trans (by linarith), ?_⟩
    · linarith
    · rw [hq_eq, ← hK1, Nat.cast_one, div_one]; exact hp1_le
    · have hq_z : ((p.1.toNat : ℕ) : ZMod r) = (p.1 : ZMod r) := by
        rw [← Int.cast_natCast (R := ZMod r), Int.toNat_of_nonneg (by omega)]
      rwa [hq_z]
  · set B := A.image Prod.fst
    have hB_card : B.card = K := Finset.card_image_of_injOn (injOn_fst_congr_line hr k hMr)
    let e : Fin K ↪o ℤ := B.orderEmbOfFin hB_card
    have he_mem : ∀ j : Fin K, e j ∈ B := fun j ↦ B.orderEmbOfFin_mem hB_card j
    have he_bd : ∀ j : Fin K, 1 ≤ e j ∧ (e j : ℝ) ≤ N := by
      intro j
      obtain ⟨p, hp, hp_fst⟩ := Finset.mem_image.mp (he_mem j)
      rw [← hp_fst]
      rcases Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 with ⟨h1, h2⟩
      exact ⟨h1, (by exact_mod_cast h2 : (p.1 : ℝ) ≤ (⌊N⌋ : ℝ)).trans (Int.floor_le N)⟩
    by_cases h0_le : (e ⟨0, by omega⟩ : ℝ) ≤ N / (K : ℝ)
    · obtain ⟨p₀, hp₀, hp₀_fst⟩ := Finset.mem_image.mp (he_mem ⟨0, by omega⟩)
      have hp₀_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
      have hp₀_1 : 1 ≤ p₀.1 := (Finset.mem_Icc.mp hp₀_prod.1).1
      have hp₀_abs : |(p₀.2 : ℝ)| ≤ M := mem_Icc_floor_abs_le hp₀_prod.2
      let q : ℕ := p₀.1.toNat
      have hq_eq : (q : ℝ) = (e ⟨0, by omega⟩ : ℝ) := by
        dsimp [q]; rw [← hp₀_fst]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      refine ⟨q, p₀.2, by dsimp [q]; omega, hq_eq ▸ (he_bd ⟨0, by omega⟩).2,
        hq_eq ▸ h0_le, hp₀_abs.trans (by linarith), ?_⟩
      have hq_z : ((q : ℕ) : ZMod r) = (p₀.1 : ZMod r) := by
        dsimp [q]; rw [← Int.cast_natCast (R := ZMod r), Int.toNat_of_nonneg (by omega)]
      rw [hq_z, (Finset.mem_filter.mp hp₀).2]
    · push Not at h0_le
      let diff : ℕ → ℝ := fun j ↦
        if hj : j < K - 1 then (e ⟨j + 1, by omega⟩ : ℝ) - (e ⟨j, by omega⟩ : ℝ) else 0
      have hdiff_eq : ∀ (j : ℕ) (hj : j < K - 1),
          diff j = (e ⟨j + 1, by omega⟩ : ℝ) - (e ⟨j, by omega⟩ : ℝ) := by
        intro j hj; simp [diff, hj]
      have hK1_eq : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsum_diffs : ∑ j ∈ Finset.range (K - 1), diff j ≤ ((K - 1 : ℕ) : ℝ) * (N / (K : ℝ)) := by
        have htele : ∀ (m : ℕ) (hm : m ≤ K - 1),
            ∑ j ∈ Finset.range m, diff j = (e ⟨m, by omega⟩ : ℝ) - (e ⟨0, by omega⟩ : ℝ) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [Finset.sum_range_succ, ihm (by omega), hdiff_eq m (by omega)]
            ring
        rw [htele (K - 1) le_rfl, hK1_eq]
        have hmul_id : ((K : ℝ) - 1) * (N / (K : ℝ)) = N - N / (K : ℝ) := by
          field_simp [hK_pos.ne']
        linarith [(he_bd ⟨K - 1, by omega⟩).2]
      have hex_step : ∃ j : ℕ, ∃ hj : j < K - 1, diff j ≤ N / (K : ℝ) := by
        by_contra hall
        push Not at hall
        have hgt : ∑ _j ∈ Finset.range (K - 1), (N / (K : ℝ)) <
            ∑ j ∈ Finset.range (K - 1), diff j :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
            fun j hj ↦ hall j (Finset.mem_range.mp hj)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
        linarith
      obtain ⟨j, hj, hstep_le⟩ := hex_step
      have hlt_int : e ⟨j, by omega⟩ < e ⟨j + 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      let q : ℕ := (e ⟨j + 1, by omega⟩ - e ⟨j, by omega⟩).toNat
      have hq_real : (q : ℝ) = (e ⟨j + 1, by omega⟩ : ℝ) - (e ⟨j, by omega⟩ : ℝ) := by
        dsimp [q]; exact_mod_cast Int.toNat_of_nonneg (by omega)
      obtain ⟨p₁, hp₁, hp₁_fst⟩ := Finset.mem_image.mp (he_mem ⟨j, by omega⟩)
      obtain ⟨p₂, hp₂, hp₂_fst⟩ := Finset.mem_image.mp (he_mem ⟨j + 1, by omega⟩)
      rw [hdiff_eq j hj, ← hq_real] at hstep_le
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      refine ⟨q, p₂.2 - p₁.2, by dsimp [q]; omega,
        hstep_le.trans (div_le_self (by linarith) hK_ge1), hstep_le, ?_, ?_⟩
      · have hp₁_bd := mem_Icc_floor_abs_le (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
        have hp₂_bd := mem_Icc_floor_abs_le (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
        push_cast
        calc |(p₂.2 : ℝ) - (p₁.2 : ℝ)| ≤ |(p₂.2 : ℝ)| + |(p₁.2 : ℝ)| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      · have hq_z : ((q : ℕ) : ℤ) = p₂.1 - p₁.1 := by
          dsimp [q]; rw [Int.toNat_of_nonneg (by omega), hp₁_fst, hp₂_fst]
        rw [← Int.cast_natCast (R := ZMod r), hq_z, Int.cast_sub, mul_sub,
          (Finset.mem_filter.mp hp₂).2, (Finset.mem_filter.mp hp₁).2, Int.cast_sub]

/-- **Dirichlet pigeonhole Diophantine inequality** (Lemma 4.3): if
$\|q\theta\| \ge C \Upsilon(q)$ for a nonnegative antitone function $\Upsilon$, $k = \lfloor r\theta
\rfloor$, and $1 \le N \le M < r / 2$, then $C \Upsilon(N / K) \le 3M / r$ where $K$ counts
$(S, P) \in [1, N] \times [-M, M]$ with $kS \equiv P \pmod{r}$. -/
theorem pigeonhole_diophantine_bound (θ : ℝ) {C : ℝ} (hC : 0 < C) {Υ : ℝ → ℝ}
    (hanti : AntitoneOn Υ (Set.Ici (0 : ℝ)))
    (_hΥ_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ Υ x)
    (hdioph : ∀ q : ℕ, 1 ≤ q → C * Υ q ≤ Real.distInt ((q : ℝ) * θ))
    {r : ℕ} (hr : 2 ≤ r) {k : ℤ} (hk : k = ⌊(r : ℝ) * θ⌋) {M N : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hMr : M < (r : ℝ) / 2)
    (hK : 1 ≤ (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
      (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card)) :
    C * Υ (N / (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
      (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
      3 * M / (r : ℝ) := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨q, d, hq1, hq_le_N, hq_le, hd_le, hmod⟩ := exists_small_diff_zmod_eq hr k hN hNM hMr hK
  have hr_pos : (0 : ℝ) < r := by positivity
  obtain ⟨a, ha⟩ : (r : ℤ) ∣ k * (q : ℤ) - d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simpa [sub_eq_zero] using hmod
  have hk_bd : |(r : ℝ) * θ - (k : ℝ)| ≤ 1 := by
    rw [hk, abs_le]
    exact ⟨by linarith [Int.floor_le ((r : ℝ) * θ)],
      by linarith [Int.lt_floor_add_one ((r : ℝ) * θ)]⟩
  have ha_r : (k : ℝ) * (q : ℝ) - (d : ℝ) = (r : ℝ) * (a : ℝ) := by exact_mod_cast ha
  have hqr_bd : |(q : ℝ) * (r : ℝ) * θ - (r : ℝ) * (a : ℝ)| ≤ 3 * M := by
    have hid : (q : ℝ) * (r : ℝ) * θ - (r : ℝ) * (a : ℝ) =
        (q : ℝ) * ((r : ℝ) * θ - (k : ℝ)) + (d : ℝ) := by linarith
    rw [hid]
    calc
      |(q : ℝ) * ((r : ℝ) * θ - (k : ℝ)) + (d : ℝ)|
        ≤ |(q : ℝ) * ((r : ℝ) * θ - (k : ℝ))| + |(d : ℝ)| := abs_add_le _ _
      _ = (q : ℝ) * |(r : ℝ) * θ - (k : ℝ)| + |(d : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      _ ≤ (q : ℝ) * 1 + 2 * M := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      _ ≤ 3 * M := by linarith
  have hqa_bd : |(q : ℝ) * θ - (a : ℝ)| ≤ 3 * M / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    have hfac : |(q : ℝ) * θ - (a : ℝ)| * (r : ℝ) =
        |(q : ℝ) * (r : ℝ) * θ - (r : ℝ) * (a : ℝ)| := by
      calc |(q : ℝ) * θ - (a : ℝ)| * (r : ℝ)
          = |(q : ℝ) * θ - (a : ℝ)| * |(r : ℝ)| := by rw [abs_of_pos hr_pos]
        _ = |(q : ℝ) * (r : ℝ) * θ - (r : ℝ) * (a : ℝ)| := by rw [← abs_mul]; congr 1; ring
    rwa [hfac]
  have hΥ_mono : Υ (N / (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
      (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤ Υ q :=
    hanti (Nat.cast_nonneg q) (div_nonneg (by linarith) (by positivity)) hq_le
  calc
    C * Υ (N / (((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
        (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ))
      ≤ C * Υ q := mul_le_mul_of_nonneg_left hΥ_mono hC.le
    _ ≤ Real.distInt ((q : ℝ) * θ) := hdioph q hq1
    _ ≤ |(q : ℝ) * θ - (a : ℝ)| := Real.distInt_le_abs_sub_int ((q : ℝ) * θ) a
    _ ≤ 3 * M / (r : ℝ) := hqa_bd

/-- **Logarithmic savings for modular lines** (Lemma 4.3): if
$\|q\theta\| \ge C \exp(-q^c)$ with $C, c > 0$, $k = \lfloor r\theta \rfloor$, and
$1 \le N \le M < r / 2$, then $\#\{(S, P) \in [1, N] \times [-M, M] : kS \equiv P \pmod{r}\}
\ll N / (\log(2 + r / M))^{1 / c}$. -/
theorem exists_congr_line_card_le_of_exp_rpow (θ : ℝ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hdioph : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ c) ≤ Real.distInt ((q : ℝ) * θ)) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℤ}, k = ⌊(r : ℝ) * θ⌋ → ∀ {M N : ℝ},
        1 ≤ N → N ≤ M → M < (r : ℝ) / 2 →
        ((((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
          (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
          K₀ * N / (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) := by
  let R₀ : ℝ := max 2 ((3 / C) ^ 2)
  have hlog_R₀_pos : 0 < Real.log (2 + R₀) :=
    Real.log_pos (by linarith [le_max_left 2 ((3 / C) ^ 2)])
  let K₁ : ℝ := (Real.log (2 + R₀)) ^ (1 / c)
  let K₂ : ℝ := (4 : ℝ) ^ (1 / c)
  refine ⟨max K₁ K₂, lt_of_lt_of_le (Real.rpow_pos_of_pos hlog_R₀_pos _) (le_max_left _ _), ?_⟩
  intro r hr k hk M N hN hNM hMr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hM_pos : 0 < M := by linarith
  have hrM_pos : 0 < (r : ℝ) / M := div_pos hr_pos hM_pos
  have hlog_pos : 0 < Real.log (2 + (r : ℝ) / M) := Real.log_pos (by linarith)
  have hden_pos : 0 < (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) := Real.rpow_pos_of_pos hlog_pos _
  set A := (Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
    (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))
  rcases eq_or_ne A.card 0 with hcard0 | hcard_ne
  · rw [hcard0, Nat.cast_zero]; positivity
  · have hK1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hcard_ne
    have hK_pos : (0 : ℝ) < A.card := by exact_mod_cast hK1
    have hK_le_N : (A.card : ℝ) ≤ N := by
      have hsub : A.image Prod.fst ⊆ Finset.Icc 1 ⌊N⌋ := fun s hs ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hcard_Icc : (Finset.Icc 1 ⌊N⌋).card ≤ ⌊N⌋₊ := by
        have hfl_eq : ⌊N⌋ = (⌊N⌋₊ : ℤ) := (Int.natCast_floor_eq_floor (by linarith)).symm
        rw [hfl_eq, Int.card_Icc]; omega
      calc
        (A.card : ℝ) = ((A.image Prod.fst).card : ℝ) := by
          rw [Finset.card_image_of_injOn (injOn_fst_congr_line hr k hMr)]
        _ ≤ ((Finset.Icc 1 ⌊N⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast hcard_Icc
        _ ≤ N := Nat.floor_le (by linarith)
    by_cases hrM_small : (r : ℝ) / M ≤ R₀
    · have hden_le : (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) ≤ K₁ :=
        Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith) (by linarith)) (by positivity)
      rw [le_div_iff₀ hden_pos]
      nlinarith [le_max_left K₁ K₂]
    · push Not at hrM_small
      have hrM_ge2 : 2 ≤ (r : ℝ) / M := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hrM_small)
      have hrM_ge_sq : (3 / C) ^ 2 ≤ (r : ℝ) / M :=
        le_of_lt (lt_of_le_of_lt (le_max_right _ _) hrM_small)
      let Υ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ c)
      have hanti : AntitoneOn Υ (Set.Ici (0 : ℝ)) := fun x hx y _ hxy ↦ by
        dsimp [Υ]; rw [Real.exp_le_exp]; linarith [Real.rpow_le_rpow hx hxy hc.le]
      have hpig := pigeonhole_diophantine_bound θ hC hanti
        (fun x _ ↦ (Real.exp_pos _).le) hdioph hr hk hN hNM hMr hK1
      dsimp [Υ] at hpig
      have hexp_ge : (C / 3) * ((r : ℝ) / M) ≤ Real.exp ((N / (A.card : ℝ)) ^ c) := by
        rw [Real.exp_neg] at hpig
        have hpos1 : 0 < Real.exp ((N / (A.card : ℝ)) ^ c) := Real.exp_pos _
        have h1 : C ≤ (3 * M / (r : ℝ)) * Real.exp ((N / (A.card : ℝ)) ^ c) := by
          have := mul_le_mul_of_nonneg_right hpig hpos1.le
          rwa [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos] at h1
        rw [mul_div_assoc', div_le_iff₀ hM_pos]
        linarith
      have hsqrt : ((r : ℝ) / M) ^ ((1 : ℝ) / 2) * ((r : ℝ) / M) ^ ((1 : ℝ) / 2) = (r : ℝ) / M := by
        rw [← Real.rpow_add hrM_pos]; norm_num
      have h3C_le : 3 / C ≤ ((r : ℝ) / M) ^ ((1 : ℝ) / 2) := by
        have hsq_le : (3 / C) ^ 2 ≤ (((r : ℝ) / M) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [sq (((r : ℝ) / M) ^ ((1 : ℝ) / 2)), hsqrt]; exact hrM_ge_sq
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hC,
          Real.rpow_nonneg hrM_pos.le ((1 : ℝ) / 2)]
      have h2 : ((r : ℝ) / M) ^ ((1 : ℝ) / 2) ≤ (C / 3) * ((r : ℝ) / M) := by
        calc ((r : ℝ) / M) ^ ((1 : ℝ) / 2)
            = (C / 3) * ((3 / C) * ((r : ℝ) / M) ^ ((1 : ℝ) / 2)) := by
              field_simp [hC.ne']
          _ ≤ (C / 3) * (((r : ℝ) / M) ^ ((1 : ℝ) / 2) * ((r : ℝ) / M) ^ ((1 : ℝ) / 2)) := by
              gcongr
          _ = (C / 3) * ((r : ℝ) / M) := by rw [hsqrt]
      have hlog_lb : (1 / 4 : ℝ) * Real.log (2 + (r : ℝ) / M) ≤ (N / (A.card : ℝ)) ^ c := by
        have h1 : Real.log ((C / 3) * ((r : ℝ) / M)) ≤ (N / (A.card : ℝ)) ^ c := by
          simpa using Real.log_le_log (by positivity) hexp_ge
        have h3 : (1 / 2 : ℝ) * Real.log ((r : ℝ) / M) ≤ Real.log ((C / 3) * ((r : ℝ) / M)) := by
          rw [← Real.log_rpow hrM_pos ((1 : ℝ) / 2)]
          exact Real.log_le_log (by positivity) h2
        have h4 : Real.log (2 + (r : ℝ) / M) ≤ 2 * Real.log ((r : ℝ) / M) := by
          calc Real.log (2 + (r : ℝ) / M)
              ≤ Real.log (((r : ℝ) / M) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
            _ = (2 : ℕ) * Real.log ((r : ℝ) / M) := Real.log_pow ((r : ℝ) / M) 2
            _ = 2 * Real.log ((r : ℝ) / M) := by norm_num
        linarith
      have hpow_inv : ((1 / 4 : ℝ) * Real.log (2 + (r : ℝ) / M)) ^ (1 / c) ≤
          N / (A.card : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hlog_lb (by positivity : 0 ≤ 1 / c)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hc.ne', Real.rpow_one] at h1
      rw [one_div, Real.mul_rpow (by positivity) hlog_pos.le, le_div_iff₀ hK_pos] at hpow_inv
      rw [le_div_iff₀ hden_pos]
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (1 / c) := Real.rpow_pos_of_pos (by norm_num) _
      have hinv_4 : (4 : ℝ)⁻¹ ^ (1 / c) * (4 : ℝ) ^ (1 / c) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity), inv_mul_cancel₀ (by norm_num),
          Real.one_rpow]
      have hK_le_K2 : (A.card : ℝ) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) ≤ K₂ * N := by
        dsimp [K₂]
        calc
          (A.card : ℝ) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c)
            = ((4 : ℝ)⁻¹ ^ (1 / c) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) * (A.card : ℝ)) *
                (4 : ℝ) ^ (1 / c) := by
              calc
                (A.card : ℝ) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c)
                  = ((4 : ℝ)⁻¹ ^ (1 / c) * (4 : ℝ) ^ (1 / c)) *
                      ((A.card : ℝ) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c)) := by
                    rw [hinv_4, one_mul]
                _ = ((4 : ℝ)⁻¹ ^ (1 / c) * (Real.log (2 + (r : ℝ) / M)) ^ (1 / c) *
                      (A.card : ℝ)) * (4 : ℝ) ^ (1 / c) := by ring
          _ ≤ N * (4 : ℝ) ^ (1 / c) := mul_le_mul_of_nonneg_right hpow_inv h4_pos.le
          _ = (4 : ℝ) ^ (1 / c) * N := by ring
      exact hK_le_K2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

/-! ### 5. Dyadic numerical series (Lemma 4.5) -/

/-- **Summability of the dyadic numerical series** (Lemma 4.5). -/
theorem summable_dyadicGNumerics (s : ℤ) :
    Summable (fun j : ℕ ↦
      if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) := by
  let J₀ : ℕ := 2 * s.toNat + 2
  rw [← summable_nat_add_iff J₀]
  have hdom : Summable (fun k : ℕ ↦ 8 * (((k + J₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      (add_left_injective J₀) |>.mul_left 8
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hdom
  split_ifs with hcond
  · have hs_le : s ≤ (s.toNat : ℤ) := Int.self_le_toNat s
    have hjk : (2 * s.toNat + 2 : ℤ) ≤ ((k + J₀ : ℕ) : ℤ) := by dsimp [J₀]; omega
    rw [max_eq_right (by omega : (1 : ℤ) ≤ ((k + J₀ : ℕ) : ℤ) - s)]
    have h2diff : (((k + J₀ : ℕ) : ℝ)) ≤ 2 * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) := by
      push_cast
      have hs_r : (s : ℝ) ≤ (s.toNat : ℝ) := by exact_mod_cast hs_le
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [J₀]; push_cast; linarith
    have hj_pos : (0 : ℝ) < ((k + J₀ : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) := by linarith
    have hcube : ((k + J₀ : ℕ) : ℝ) ^ 3 ≤ 8 * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) ^ 3 := by
      calc ((k + J₀ : ℕ) : ℝ) ^ 3
          ≤ (2 * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ)) ^ 3 := pow_le_pow_left₀ hj_pos.le h2diff 3
        _ = 8 * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) ^ 3 := by ring
    rw [div_le_iff₀ (pow_pos hden_pos 3)]
    calc
      ((k + J₀ : ℕ) : ℝ)
        = ((k + J₀ : ℕ) : ℝ) ^ 3 * (((k + J₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [Real.rpow_two, pow_succ', mul_assoc,
            mul_inv_cancel₀ (sq_pos_of_pos hj_pos).ne', mul_one]
      _ ≤ (8 * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) ^ 3) *
            (((k + J₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = 8 * (((k + J₀ : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * ((((k + J₀ : ℕ) : ℤ) - s : ℤ) : ℝ) ^ 3 := by
          ring
  · positivity

/-- **Uniform linear bound for the dyadic numerical series** (Lemma 4.5): $\sum_{j \ge \max(1,
s)} j / \max(1, j - s)^3 \ll \max(1, s)$
uniformly for all $s \in \mathbb{Z}$. -/
theorem exists_tsum_dyadicGNumerics_le :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ s : ℤ,
        (∑' j : ℕ,
          if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) ≤
          C_D * ((max 1 s : ℤ) : ℝ) := by
  let f : ℤ → ℕ → ℝ := fun s j ↦
    if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0
  let C_D : ℝ := max 1 (∑' j : ℕ, f 1 j)
  refine ⟨C_D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s
  have hsum1 : Summable (f 1) := summable_dyadicGNumerics 1
  have hsums : Summable (f s) := summable_dyadicGNumerics s
  by_cases hs1 : s ≤ 1
  · have hmax1 : max 1 s = 1 := max_eq_left hs1
    have hpt : ∀ j : ℕ, f s j ≤ f 1 j := by
      intro j; dsimp [f]; rw [hmax1, max_self]
      split_ifs with hj
      · have hden_le : (1 : ℝ) ≤ ((max 1 ((j : ℤ) - 1) : ℤ) : ℝ) := by
          exact_mod_cast le_max_left 1 ((j : ℤ) - 1)
        have hden_mono : ((max 1 ((j : ℤ) - 1) : ℤ) : ℝ) ≤
            ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) := by
          exact_mod_cast max_le_max_left 1 (by omega : (j : ℤ) - 1 ≤ (j : ℤ) - s)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity)
          (pow_le_pow_left₀ (by positivity) hden_mono 3)
      · exact le_rfl
    calc ∑' j : ℕ, f s j ≤ ∑' j : ℕ, f 1 j := hsums.tsum_le_tsum hpt hsum1
      _ ≤ C_D * ((max 1 s : ℤ) : ℝ) := by
          rw [hmax1]; push_cast; rw [mul_one]; exact le_max_right _ _
  · push Not at hs1
    have hmaxs : max 1 s = s := max_eq_right hs1.le
    let s₀ : ℕ := s.toNat
    have hs₀_eq : (s₀ : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have hsplit_s : ∑' j : ℕ, f s j = ∑' k : ℕ, f s (k + s₀) := by
      rw [← hsums.sum_add_tsum_nat_add s₀]
      have hzero : ∑ j ∈ Finset.range s₀, f s j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hj_lt : j < s₀ := Finset.mem_range.mp hj
        dsimp [f]
        split_ifs with h
        · omega
        · rfl
      rw [hzero, zero_add]
    have hsplit_1 : ∑' j : ℕ, f 1 j = ∑' k : ℕ, f 1 (k + 1) := by
      rw [← hsum1.sum_add_tsum_nat_add 1]; simp [f]
    have hpt_shift : ∀ k : ℕ, f s (k + s₀) ≤ f 1 (k + 1) * (s : ℝ) := by
      intro k; dsimp [f]; rw [hmaxs, max_self]
      split_ifs with h1 h2 h3
      · have hsub_s : (k : ℤ) + (s₀ : ℤ) - s = (k : ℤ) := by omega
        have hsub_1 : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
        rw [hsub_s, hsub_1, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by
          have : (1 : ℝ) ≤ ((max 1 (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast le_max_left 1 (k : ℤ)
          positivity)
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1.le
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hs₀_r : (s₀ : ℝ) = (s : ℝ) := by exact_mod_cast hs₀_eq
        push_cast; rw [hs₀_r]; nlinarith
      · omega
      · omega
      · omega
    have hsum_shift : Summable (fun k : ℕ ↦ f 1 (k + 1)) :=
      hsum1.comp_injective (add_left_injective 1)
    have hsum_shifts : Summable (fun k : ℕ ↦ f s (k + s₀)) :=
      hsums.comp_injective (add_left_injective s₀)
    rw [hsplit_s, hmaxs]
    calc
      ∑' k : ℕ, f s (k + s₀)
        ≤ ∑' k : ℕ, f 1 (k + 1) * (s : ℝ) :=
          hsum_shifts.tsum_le_tsum hpt_shift (hsum_shift.mul_right _)
      _ = (∑' k : ℕ, f 1 (k + 1)) * (s : ℝ) := tsum_mul_right
      _ = (∑' j : ℕ, f 1 j) * (s : ℝ) := by rw [hsplit_1]
      _ ≤ C_D * (s : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by exact_mod_cast (by omega : 0 ≤ s))

end Papers.arxiv_2411_14181
