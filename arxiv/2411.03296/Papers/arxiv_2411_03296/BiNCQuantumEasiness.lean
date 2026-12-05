module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DualCodeDecoding
public import Papers.arxiv_2411_03296.QuantumFourier

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum SMP Easiness of Bipartite NullCodeword (`BiNC`)

This module proves `claim: 6.6 first`, `claim: 6.6 second`, `claim 6.4`,
`lem: correctness of SMP protocol`, and `thm: quantum easiness` (`alg:smp_protocol`) of
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal ComplexConjugate

/-! ### 3. Oracle Fourier moments (`claim: 6.6 first`, `claim: 6.6 second`, `claim 6.4`) -/

section OracleFourierMoments

variable {pChar : ℕ} [Fact pChar.Prime] {F : Type*} [Field F] [Fintype F]
  [Algebra (ZMod pChar) F]

/-- Single-block oracle amplitude `W_i(e) = 1[H_i(e) = 0] / √|T_i|` (and `0` if `T_i = ∅`). -/
@[expose] def oracleSingleAmp {m : ℕ} (h : (Fin m → F) → Bool) (e : Fin m → F) : ℂ :=
  let T := Finset.univ.filter fun a : Fin m → F => h a = false
  if h e = false then ((Real.sqrt T.card)⁻¹ : ℂ) else 0

omit [Field F] in
theorem oracleSingleAmp_apply {m : ℕ} (h : (Fin m → F) → Bool) (e : Fin m → F) :
    oracleSingleAmp h e =
      if h e = false then
        ((Real.sqrt (Finset.univ.filter fun a : Fin m → F => h a = false).card)⁻¹ : ℂ)
      else 0 := rfl

/-- Full oracle product amplitude `W(e) = ∏ i, W_i(e i)`. -/
@[expose] def oracleAmp {n m : ℕ} (H : Fin n → (Fin m → F) → Bool) (e : Fin n → Fin m → F) : ℂ :=
  ∏ i : Fin n, oracleSingleAmp (H i) (e i)

omit [Field F] in
theorem oracleAmp_apply {n m : ℕ} (H : Fin n → (Fin m → F) → Bool) (e : Fin n → Fin m → F) :
    oracleAmp H e = ∏ i : Fin n, oracleSingleAmp (H i) (e i) := rfl

theorem qftSpace_oracleAmp {n m : ℕ} (H : Fin n → (Fin m → F) → Bool) (e : Fin n → Fin m → F) :
    qftSpace pChar (oracleAmp H) e = ∏ i : Fin n, qftSingle pChar (oracleSingleAmp (H i)) (e i) :=
  qftSpace_prod (p := pChar) (fun i => oracleSingleAmp (H i)) e

theorem norm_sq_qftSingle_zero {m : ℕ} (h : (Fin m → F) → Bool) :
    ‖qftSingle pChar (oracleSingleAmp h) 0‖ ^ 2 =
      ((Finset.univ.filter fun a : Fin m → F => h a = false).card : ℝ) /
        (Fintype.card (Fin m → F) : ℝ) := by
  set T := Finset.univ.filter fun a : Fin m → F => h a = false
  set M := Fintype.card (Fin m → F)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : qftSingle pChar (oracleSingleAmp h) 0 =
      ((Real.sqrt M)⁻¹ : ℂ) * ((Real.sqrt T.card : ℝ) : ℂ) := by
    rw [qftSingle_apply]; unfold oracleSingleAmp
    congr 1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero, omegaP_zero, one_mul]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    by_cases hT : T.card = 0
    · simp [T, hT]
    · have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have hreal : (T.card : ℝ) * (Real.sqrt T.card)⁻¹ = Real.sqrt T.card := by
        rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hTpos).ne', Real.mul_self_sqrt hTpos.le]
      exact_mod_cast hreal
  rw [hsum, norm_mul, mul_pow, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, inv_pow, sq_abs, sq_abs, Real.sq_sqrt hMpos.le,
    Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]

/-- **Claim `claim: 6.6 first`** (`main.tex:1184-1196`): for `H_i` drawn from the `p`-biased
distribution, `E[|Ŵ_i(0)|^2] = 1 - p`. -/
theorem claim_6_6_first [DecidableEq F] {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ h : (Fin m → F) → Bool,
      (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
        ‖qftSingle pChar (oracleSingleAmp h) 0‖ ^ 2 = 1 - p := by
  simp_rw [norm_sq_qftSingle_zero]
  set M := Fintype.card (Fin m → F)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : ∀ h : (Fin m → F) → Bool,
      ((Finset.univ.filter fun a : Fin m → F => h a = false).card : ℝ) =
        ∑ a : Fin m → F, if h a = false then (1 : ℝ) else 0 := by
    intro h
    simp
  simp_rw [hcard_eq, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ a : Fin m → F,
      ∑ h : (Fin m → F) → Bool,
        (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
          ((if h a = false then (1 : ℝ) else 0) / M) = (1 - p) / M := by
    intro a
    have hmap := Cslib.Probability.PMF.sum_map_mul (pBiasedSingleOracle (Fin m → F) p hp1)
      (fun h => h a) (fun b => (if b = false then (1 : ℝ) else 0) / M)
    rw [← hmap, pBiasedSingleOracle_eq_pi, Cslib.Probability.PMF.pi_map_eval, Fintype.sum_bool]
    simp [pBiasedBit_false hp0 hp1, div_eq_mul_inv]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (M : ℝ) * ((1 - p) / M) = 1 - p
  field_simp

/-- Shifting an oracle `h ↦ (fun a => h (a + s))` preserves `pBiasedSingleOracle`. -/
private theorem pBiasedSingleOracle_shift {m : ℕ} {p : ℝ} (hp1 : p ≤ 1)
    (s : Fin m → F) (h : (Fin m → F) → Bool) :
    pBiasedSingleOracle (Fin m → F) p hp1 (fun a => h (a + s)) =
      pBiasedSingleOracle (Fin m → F) p hp1 h := by
  simp only [pBiasedSingleOracle_apply]
  exact Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ => rfl

/-- Shifting an oracle multiplies its QFT at `e` by `ω_p^{Tr(-s · e)}`. -/
private theorem qftSingle_oracleSingleAmp_shift {m : ℕ}
    (s : Fin m → F) (h : (Fin m → F) → Bool) (e : Fin m → F) :
    qftSingle pChar (oracleSingleAmp fun a => h (a + s)) e =
      omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * e j)) *
        qftSingle pChar (oracleSingleAmp h) e := by
  rw [qftSingle_apply, qftSingle_apply]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  have hcard_shift :
      (Finset.univ.filter fun a : Fin m → F => h (a + s) = false).card =
        (Finset.univ.filter fun a : Fin m → F => h a = false).card := by
    refine Finset.card_nbij' (· + s) (· - s)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp ha).2⟩)
      (fun a _ => by simp) (fun a _ => by simp)
  refine Fintype.sum_equiv (Equiv.addRight s)
    (fun a => omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, a j * e j)) *
      oracleSingleAmp (fun a => h (a + s)) a)
    (fun b => omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * e j)) *
      (omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, b j * e j)) *
        oracleSingleAmp h b)) fun a => ?_
  have hamp : oracleSingleAmp (fun x => h (x + s)) a = oracleSingleAmp h (a + s) := by
    unfold oracleSingleAmp
    simp only [hcard_shift]
  rw [hamp]
  have hdot : ∑ j : Fin m, (a + s) j * e j = (∑ j : Fin m, a j * e j) + ∑ j : Fin m, s j * e j := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hphase :
      omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, a j * e j)) =
        omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * e j)) *
          omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (a + s) j * e j)) := by
    rw [hdot, map_add, add_comm, ← omegaP_add, neg_add_cancel_left]
  change omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, a j * e j)) *
      oracleSingleAmp h (a + s) =
    omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * e j)) *
      (omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (a + s) j * e j)) *
        oracleSingleAmp h (a + s))
  rw [hphase]
  ring

/-- Translation-invariance orthogonality: for `a ≠ b`, `E[Ŵ_i(a) * conj(Ŵ_i(b))] = 0`. -/
theorem expect_qftSingleAmp_mul_conj_eq_zero [DecidableEq F] {m : ℕ} {p : ℝ}
    (hp1 : p ≤ 1) {a b : Fin m → F} (hab : a ≠ b) :
    ∑ h : (Fin m → F) → Bool,
      ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
        (qftSingle pChar (oracleSingleAmp h) a * conj (qftSingle pChar (oracleSingleAmp h) b)) =
      0 := by
  classical
  set S : ℂ :=
    ∑ h : (Fin m → F) → Bool,
      ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
        (qftSingle pChar (oracleSingleAmp h) a * conj (qftSingle pChar (oracleSingleAmp h) b))
  have hshift : ∀ s : Fin m → F,
      S = omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (b - a) j * s j)) * S := by
    intro s
    let σ : ((Fin m → F) → Bool) ≃ ((Fin m → F) → Bool) :=
      { toFun := fun h x => h (x + s)
        invFun := fun h x => h (x - s)
        left_inv := fun h => by funext x; simp
        right_inv := fun h => by funext x; simp }
    calc S = ∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 (σ h)).toReal : ℂ) *
            (qftSingle pChar (oracleSingleAmp (σ h)) a *
              conj (qftSingle pChar (oracleSingleAmp (σ h)) b)) :=
          (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
      _ = omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (b - a) j * s j)) * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [show pBiasedSingleOracle (Fin m → F) p hp1 (σ h) =
                pBiasedSingleOracle (Fin m → F) p hp1 h from pBiasedSingleOracle_shift hp1 s h]
          change ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            (qftSingle pChar (oracleSingleAmp fun x => h (x + s)) a *
              conj (qftSingle pChar (oracleSingleAmp fun x => h (x + s)) b)) = _
          rw [qftSingle_oracleSingleAmp_shift s h a, qftSingle_oracleSingleAmp_shift s h b,
            map_mul, conj_omegaP, neg_neg]
          have hphase :
              omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * a j)) *
                omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * b j)) =
              omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (b - a) j * s j)) := by
            rw [← omegaP_add, ← sub_eq_neg_add, ← map_sub]
            congr 2
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
          calc ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                (omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * a j)) *
                  qftSingle pChar (oracleSingleAmp h) a *
                  (omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * b j)) *
                    conj (qftSingle pChar (oracleSingleAmp h) b)))
              = (omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * a j)) *
                  omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, s j * b j))) *
                  (((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                    (qftSingle pChar (oracleSingleAmp h) a *
                      conj (qftSingle pChar (oracleSingleAmp h) b))) := by ring
            _ = _ := by rw [hphase]
  have hsum : (Fintype.card (Fin m → F) : ℂ) * S = 0 := by
    calc (Fintype.card (Fin m → F) : ℂ) * S
        = ∑ _s : Fin m → F, S := by simp
      _ = ∑ s : Fin m → F,
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (b - a) j * s j)) * S :=
          Finset.sum_congr rfl fun s _ => hshift s
      _ = (∑ s : Fin m → F,
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (b - a) j * s j))) * S :=
          (Finset.sum_mul _ _ _).symm
      _ = 0 := by
          simp only [sum_omegaP_trace_dot (p := pChar) (b - a), sub_ne_zero.mpr hab.symm,
            ↓reduceIte, zero_mul]
  have hcard_ne : (Fintype.card (Fin m → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum).resolve_left hcard_ne

/-- **Claim `claim: 6.6 second`** (`main.tex:1199-1204`) with exact formula: for every nonzero
`e ∈ Σ \ {0}`, `E[|Ŵ_i(e)|^2]` is independent of `e` and equals `(p - p^{|Σ|}) / (|Σ| - 1)`. -/
theorem claim_6_6_second_exact [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e : Fin m → F} (he : e ≠ 0) :
    ∑ h : (Fin m → F) → Bool,
      (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
        ‖qftSingle pChar (oracleSingleAmp h) e‖ ^ 2 =
      (p - p ^ Fintype.card (Fin m → F)) / ((Fintype.card (Fin m → F) - 1 : ℕ) : ℝ) := by
  classical
  set M := Fintype.card (Fin m → F)
  have hM2 : 2 ≤ M := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have : M = Fintype.card F ^ m := by simp [M]
    rw [this]
    exact le_trans hF2 (Nat.le_self_pow (by omega) _)
  -- Step 1: prove `E[|Ŵ_i(e)|^2]` is identical for all `e ≠ 0` by expanding into diagonal +
  -- permutation-symmetric off-diagonal terms.
  have heq_const : ∀ e₁ e₂ : Fin m → F, e₁ ≠ 0 → e₂ ≠ 0 →
      ∑ h : (Fin m → F) → Bool,
        (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
          ‖qftSingle pChar (oracleSingleAmp h) e₁‖ ^ 2 =
      ∑ h : (Fin m → F) → Bool,
        (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
          ‖qftSingle pChar (oracleSingleAmp h) e₂‖ ^ 2 := by
    intro e₁ e₂ he₁ he₂
    -- Express the expectation over `ℂ` as `(1/M) * (diag + c_off * (-M))`.
    have hexpand : ∀ e' : Fin m → F, e' ≠ 0 →
        (∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            ((‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 : ℝ) : ℂ)) =
        (M : ℂ)⁻¹ *
          ((∑ h : (Fin m → F) → Bool,
              ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                ∑ z : Fin m → F, oracleSingleAmp h z * conj (oracleSingleAmp h z)) +
            (-(M : ℂ)) *
              (∑ h : (Fin m → F) → Bool,
                ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                  (oracleSingleAmp h 0 * conj (oracleSingleAmp h e')))) := by
      intro e' he'
      have hsq : ∀ h, ((‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 : ℝ) : ℂ) =
          (M : ℂ)⁻¹ * ∑ z₁, ∑ z₂,
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
              (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) := by
        intro h
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        rw [qftSingle_apply]
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr Fintype.card_pos
        have hmul_inv : ((Real.sqrt M)⁻¹ : ℂ) * ((Real.sqrt M)⁻¹ : ℂ) = (M : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hMpos.le, Complex.ofReal_natCast]
        rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, mul_mul_mul_comm, hmul_inv,
          Finset.sum_mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        rw [map_mul, conj_omegaP]
        have hphase :
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₁ j * e' j)) *
              omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₂ j * e' j)) =
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) := by
          rw [← omegaP_add, ← sub_eq_add_neg, ← map_sub, ← Finset.sum_sub_distrib]
          congr 2; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
        calc omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₁ j * e' j)) *
              oracleSingleAmp h z₁ *
              (omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₂ j * e' j)) *
                conj (oracleSingleAmp h z₂))
            = (omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₁ j * e' j)) *
                omegaP pChar (-Algebra.trace (ZMod pChar) F (∑ j : Fin m, z₂ j * e' j))) *
                (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) := by ring
          _ = _ := by rw [hphase]
      -- Permutation invariance: for any `z₁ ≠ z₂`, `E[W(z₁) conj(W(z₂))] = E[W(0) conj(W(e'))]`.
      have hoff_symm : ∀ z₁ z₂ : Fin m → F, z₁ ≠ z₂ →
          (∑ h : (Fin m → F) → Bool,
            ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
              (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂))) =
          (∑ h : (Fin m → F) → Bool,
            ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
              (oracleSingleAmp h 0 * conj (oracleSingleAmp h e'))) := by
        intro z₁ z₂ hz
        -- Swap `0 ↔ z₁` and then `e' ↔ z₂` (or pick a permutation `π` sending `0 ↦ z₁` and `e' ↦
        -- z₂`).
        let π₁ : Equiv.Perm (Fin m → F) := Equiv.swap 0 z₁
        let π₂ : Equiv.Perm (Fin m → F) := Equiv.swap (π₁ e') z₂
        let π : Equiv.Perm (Fin m → F) := π₁.trans π₂
        have hπ0 : π 0 = z₁ := by
          have hne_swap : π₁ e' ≠ z₁ := by
            intro h
            have : e' = 0 := π₁.injective (by simpa [π₁] using h)
            exact he' this
          simp [π, π₁, π₂, Equiv.swap_apply_of_ne_of_ne hne_swap.symm hz]
        have hπe : π e' = z₂ := by simp [π, π₂]
        let σ : ((Fin m → F) → Bool) ≃ ((Fin m → F) → Bool) :=
          Equiv.arrowCongr π (Equiv.refl Bool)
        -- Actually simpler: `h ↦ h ∘ π`!
        let σ' : ((Fin m → F) → Bool) ≃ ((Fin m → F) → Bool) :=
          { toFun := fun h a => h (π a)
            invFun := fun h a => h (π.symm a)
            left_inv := fun h => by funext a; simp
            right_inv := fun h => by funext a; simp }
        refine Fintype.sum_equiv σ' _ _ fun h => ?_
        have hp_eq : pBiasedSingleOracle (Fin m → F) p hp1 (σ' h) =
            pBiasedSingleOracle (Fin m → F) p hp1 h := by
          simp only [pBiasedSingleOracle_apply]
          exact Fintype.prod_equiv π _ _ fun _ => rfl
        have hcard_eq :
            (Finset.univ.filter fun a : Fin m → F => h (π a) = false).card =
              (Finset.univ.filter fun a : Fin m → F => h a = false).card :=
          Finset.card_nbij' (fun a => π a) (fun a => π.symm a)
            (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
            (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp ha).2⟩)
            (fun a _ => by simp) (fun a _ => by simp)
        have hamp0 : oracleSingleAmp (σ' h) 0 = oracleSingleAmp h z₁ := by
          change oracleSingleAmp (fun a => h (π a)) 0 = oracleSingleAmp h z₁
          unfold oracleSingleAmp
          simp only [hcard_eq, hπ0]
        have hampe : oracleSingleAmp (σ' h) e' = oracleSingleAmp h z₂ := by
          change oracleSingleAmp (fun a => h (π a)) e' = oracleSingleAmp h z₂
          unfold oracleSingleAmp
          simp only [hcard_eq, hπe]
        rw [hp_eq, hamp0, hampe]
      simp_rw [hsq, mul_left_comm _ (M : ℂ)⁻¹, ← Finset.mul_sum]
      congr 1
      -- Swap `∑ h` inside `∑ z₁, ∑ z₂` and split into `z₁ = z₂` and `z₁ ≠ z₂`.
      have hswap :
          ∑ h : (Fin m → F) → Bool,
            ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
              ∑ z₁, ∑ z₂,
                omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
                  (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) =
          ∑ z₁, ∑ z₂,
            omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
              ∑ h : (Fin m → F) → Bool,
                ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                  (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) := by
        calc _ = ∑ h, ∑ z₁, ∑ z₂,
              omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
                (((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                  (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂))) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z₂ _ => by ring
          _ = ∑ z₁, ∑ h, ∑ z₂, _ := Finset.sum_comm
          _ = ∑ z₁, ∑ z₂, ∑ h, _ := Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ =>
              (Finset.mul_sum _ _ _).symm
      rw [hswap]
      -- Split each inner sum `∑ z₂` into `z₂ = z₁` and `z₂ ≠ z₁`.
      set offVal : ℂ :=
        ∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            (oracleSingleAmp h 0 * conj (oracleSingleAmp h e'))
      have hsplit_z : ∀ z₁,
          ∑ z₂, omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
            ∑ h : (Fin m → F) → Bool,
              ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) =
          (∑ h : (Fin m → F) → Bool,
            ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
              (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₁))) +
            (-1 : ℂ) * offVal := by
        intro z₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₁)]
        congr 1
        · simp [omegaP_zero]
        · have hconst :
              ∑ z₂ ∈ Finset.univ.erase z₁,
                omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) *
                  ∑ h : (Fin m → F) → Bool,
                    ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
                      (oracleSingleAmp h z₁ * conj (oracleSingleAmp h z₂)) =
              (∑ z₂ ∈ Finset.univ.erase z₁,
                omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j))) *
                offVal := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z₂ hz₂ => ?_
            rw [hoff_symm z₁ z₂ (Finset.mem_erase.mp hz₂).1.symm]
          rw [hconst]
          congr 1
          have htot :
              ∑ z₂ : Fin m → F,
                omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, (z₁ - z₂) j * e' j)) =
                  0 := by
            calc _ = ∑ d : Fin m → F,
                  omegaP pChar (Algebra.trace (ZMod pChar) F (∑ j : Fin m, e' j * d j)) :=
                  Fintype.sum_equiv (Equiv.subLeft z₁) _ _ fun z₂ => by
                    congr 2; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
              _ = 0 := by simp only [sum_omegaP_trace_dot (p := pChar) e', he', ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₁)] at htot
          simp only [sub_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, map_zero,
            omegaP_zero] at htot
          linear_combination htot
      simp_rw [hsplit_z, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      · ring
    -- Notice `offVal` is independent of `e'` too!
    have hoff_eq :
        (∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            (oracleSingleAmp h 0 * conj (oracleSingleAmp h e₁))) =
        (∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            (oracleSingleAmp h 0 * conj (oracleSingleAmp h e₂))) := by
      let π : Equiv.Perm (Fin m → F) := Equiv.swap e₁ e₂
      have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne he₁.symm he₂.symm
      have hπ2 : π e₂ = e₁ := Equiv.swap_apply_right e₁ e₂
      let σ' : ((Fin m → F) → Bool) ≃ ((Fin m → F) → Bool) :=
        { toFun := fun h a => h (π a)
          invFun := fun h a => h (π.symm a)
          left_inv := fun h => by funext a; simp
          right_inv := fun h => by funext a; simp }
      refine Fintype.sum_equiv σ' _ _ fun h => ?_
      have hp_eq : pBiasedSingleOracle (Fin m → F) p hp1 (σ' h) =
          pBiasedSingleOracle (Fin m → F) p hp1 h := by
        simp only [pBiasedSingleOracle_apply]
        exact Fintype.prod_equiv π _ _ fun _ => rfl
      have hcard_eq :
          (Finset.univ.filter fun a : Fin m → F => h (π a) = false).card =
            (Finset.univ.filter fun a : Fin m → F => h a = false).card :=
        Finset.card_nbij' (fun a => π a) (fun a => π.symm a)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp ha).2⟩)
          (fun a _ => by simp) (fun a _ => by simp)
      have hamp0 : oracleSingleAmp (σ' h) 0 = oracleSingleAmp h 0 := by
        change oracleSingleAmp (fun a => h (π a)) 0 = oracleSingleAmp h 0
        unfold oracleSingleAmp
        simp only [hcard_eq, hπ0]
      have hampe : oracleSingleAmp (σ' h) e₂ = oracleSingleAmp h e₁ := by
        change oracleSingleAmp (fun a => h (π a)) e₂ = oracleSingleAmp h e₁
        unfold oracleSingleAmp
        simp only [hcard_eq, hπ2]
      rw [hp_eq, hamp0, hampe]
    have hCeq :
        (∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            ((‖qftSingle pChar (oracleSingleAmp h) e₁‖ ^ 2 : ℝ) : ℂ)) =
        (∑ h : (Fin m → F) → Bool,
          ((pBiasedSingleOracle (Fin m → F) p hp1 h).toReal : ℂ) *
            ((‖qftSingle pChar (oracleSingleAmp h) e₂‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hexpand e₁ he₁, hexpand e₂ he₂, hoff_eq]
    exact_mod_cast hCeq
  -- Step 2: compute total Parseval sum `∑_e E[|Ŵ_i(e)|^2] = 1 - p^M`, subtract `e = 0` (`1 - p`),
  -- and divide by `M - 1`.
  have hparseval_single : ∀ h : (Fin m → F) → Bool,
      ∑ e' : Fin m → F, ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 =
        if h = fun _ => true then 0 else 1 := by
    intro h
    have h1 := qftSpace_parseval (p := pChar) (n := 1) (m := m)
      (fun x => oracleSingleAmp h (x 0))
    have hlhs : ∑ z : Fin 1 → Fin m → F,
        ‖qftSpace pChar (fun x => oracleSingleAmp h (x 0)) z‖ ^ 2 =
        ∑ e' : Fin m → F, ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 := by
      have hprod : ∀ z : Fin 1 → Fin m → F,
          qftSpace pChar (fun x => oracleSingleAmp h (x 0)) z =
            qftSingle pChar (oracleSingleAmp h) (z 0) := by
        intro z
        simpa using qftSpace_prod (p := pChar) (n := 1) (m := m) (fun _ => oracleSingleAmp h) z
      simp_rw [hprod]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m → F)) _ _ fun _ => rfl
    have hrhs : ∑ x : Fin 1 → Fin m → F, ‖oracleSingleAmp h (x 0)‖ ^ 2 =
        if h = fun _ => true then 0 else 1 := by
      have hsum_eq : ∑ x : Fin 1 → Fin m → F, ‖oracleSingleAmp h (x 0)‖ ^ 2 =
          ∑ a : Fin m → F, ‖oracleSingleAmp h a‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m → F)) _ _ fun _ => rfl
      rw [hsum_eq]
      set T := Finset.univ.filter fun a : Fin m → F => h a = false
      have hsum : ∑ a : Fin m → F, ‖oracleSingleAmp h a‖ ^ 2 =
          ∑ a ∈ T, ((Real.sqrt T.card)⁻¹) ^ 2 := by
        symm
        rw [Finset.sum_filter]
        symm
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold oracleSingleAmp
        split_ifs with ha
        · simp [T]
        · simp
      rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      by_cases hall : h = fun _ => true
      · simp only [hall, ↓reduceIte]
        have hT0 : T = ∅ := by
          ext a; simp [T, hall]
        simp [hT0]
      · simp only [hall, ↓reduceIte]
        have hTne : T.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          apply hall
          funext a
          have : a ∉ T := h0 ▸ Finset.notMem_empty a
          have hne : h a ≠ false := by simpa [T] using this
          exact Bool.eq_true_of_not_eq_false hne
        have hTpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hTne).ne'
        exact mul_inv_cancel₀ hTpos
    rw [← hlhs, h1, hrhs]
  have htotal :
      ∑ e' : Fin m → F, ∑ h : (Fin m → F) → Bool,
        (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
          ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 =
        1 - p ^ M := by
    rw [Finset.sum_comm]
    have hstep :
        ∑ h : (Fin m → F) → Bool, ∑ e' : Fin m → F,
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
            ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 =
        ∑ h : (Fin m → F) → Bool,
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
            (if h = fun _ => true then 0 else 1) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, hparseval_single]
    rw [hstep]
    have hsum1 : ∑ h : (Fin m → F) → Bool, (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin m → F => true))] at hsum1 ⊢
    simp only [↓reduceIte, mul_zero, zero_add]
    have herase :
        ∑ h ∈ Finset.univ.erase (fun _ : Fin m → F => true),
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
            (if h = fun _ => true then 0 else 1) =
        ∑ h ∈ Finset.univ.erase (fun _ : Fin m → F => true),
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal := by
      refine Finset.sum_congr rfl fun h hh => ?_
      simp [(Finset.mem_erase.mp hh).1]
    rw [herase]
    have hall_true :
        (pBiasedSingleOracle (Fin m → F) p hp1 (fun _ => true)).toReal = p ^ M := by
      simp only [pBiasedSingleOracle_apply, Finset.prod_const,
        Finset.card_univ, ENNReal.toReal_pow, pBiasedBit_true hp0 hp1, M]
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m →
    F)), claim_6_6_first hp0 hp1] at htotal
  have hconst_sum :
      ∑ e' ∈ Finset.univ.erase (0 : Fin m → F),
        ∑ h : (Fin m → F) → Bool,
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
            ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 =
      ((M - 1 : ℕ) : ℝ) *
        ∑ h : (Fin m → F) → Bool,
          (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
            ‖qftSingle pChar (oracleSingleAmp h) e‖ ^ 2 := by
    calc _ = ∑ _e' ∈ Finset.univ.erase (0 : Fin m → F),
            ∑ h : (Fin m → F) → Bool,
              (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
                ‖qftSingle pChar (oracleSingleAmp h) e‖ ^ 2 :=
          Finset.sum_congr rfl fun e' he' => heq_const e' e (Finset.mem_erase.mp he').1 he
      _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul]
  rw [hconst_sum] at htotal
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hM1]
  linarith

/-- **Claim `claim: 6.6 second`** (`main.tex:1199-1204`): symmetry of `E[|Ŵ_i(e)|^2]` over
nonzero `e, e' ∈ Σ \ {0}`. -/
theorem claim_6_6_second [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e e' : Fin m → F} (he : e ≠ 0) (he' : e' ≠ 0) :
    ∑ h : (Fin m → F) → Bool,
      (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
        ‖qftSingle pChar (oracleSingleAmp h) e‖ ^ 2 =
    ∑ h : (Fin m → F) → Bool,
      (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
        ‖qftSingle pChar (oracleSingleAmp h) e'‖ ^ 2 := by
  rw [claim_6_6_second_exact (pChar := pChar) hm hp0 hp1 he,
    claim_6_6_second_exact (pChar := pChar) hm hp0 hp1 he']

/-- Pointwise dominance `E[|Ŵ(e)|^2] ≤ D_n(e)` for every `e ∈ Σ^n` (with strict inequality on
nonzero coordinates when `p > 0`, as noted in `## Formalization Notes` for `main.tex:1210`). -/
theorem expect_norm_sq_qft_le_dualErrorDist [DecidableEq F] {n m : ℕ} (hm : 1 ≤ m)
    (hcard : 2 ≤ Fintype.card (Fin m → F)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Fin n → Fin m → F) :
    ∑ H : Fin n → (Fin m → F) → Bool,
      (pBiasedOracle n (Fin m → F) p hp1 H).toReal * ‖qftSpace pChar (oracleAmp H) e‖ ^ 2 ≤
    (dualErrorDist n (Fin m → F) hcard p hp0 hp1 e).toReal := by
  have hprod :
      ∑ H : Fin n → (Fin m → F) → Bool,
        (pBiasedOracle n (Fin m → F) p hp1 H).toReal * ‖qftSpace pChar (oracleAmp H) e‖ ^ 2 =
      ∏ i : Fin n, ∑ h : (Fin m → F) → Bool,
        (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
          ‖qftSingle pChar (oracleSingleAmp h) (e i)‖ ^ 2 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.prod_mul_distrib, qftSpace_oracleAmp, norm_prod, Finset.prod_pow]
    congr 1
    simp only [pBiasedOracle_apply, ENNReal.toReal_prod]
  rw [hprod]
  simp only [dualErrorDist_apply, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun h _ => by positivity) fun i _ => ?_
  by_cases hei : e i = 0
  · rw [hei, claim_6_6_first hp0 hp1, dualSingleErrorDist_zero hcard hp0 hp1]
  · rw [claim_6_6_second_exact (pChar := pChar) hm hp0 hp1 hei,
      dualSingleErrorDist_ne_zero hcard hp0 hp1 hei]
    have hden : (0 : ℝ) < (Fintype.card (Fin m → F) - 1 : ℕ) :=
      Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hp0 (Fintype.card (Fin m →
      F))]) hden.le

/-- **Formalization Note witness (`main.tex:1210`)**: for `p > 0`, the exact single-block Fourier
expectation on any nonzero `e ≠ 0` is strictly smaller than `D_1(e)` by `p^{|Σ|} / (|Σ| - 1)`. -/
theorem expect_norm_sq_qftSingle_lt_dualSingleErrorDist [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hcard : 2 ≤ Fintype.card (Fin m → F)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {e : Fin m → F} (he : e ≠ 0) :
    ∑ h : (Fin m → F) → Bool,
      (pBiasedSingleOracle (Fin m → F) p hp1 h).toReal *
        ‖qftSingle pChar (oracleSingleAmp h) e‖ ^ 2 <
    (dualSingleErrorDist (Fin m → F) hcard p hp0.le hp1 e).toReal := by
  rw [claim_6_6_second_exact (pChar := pChar) hm hp0.le hp1 he,
    dualSingleErrorDist_ne_zero hcard hp0.le hp1 he]
  have hden : (0 : ℝ) < (Fintype.card (Fin m → F) - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (by linarith [pow_pos hp0 (Fintype.card (Fin m → F))]) hden

/-- **Claim `claim 6.4` (expected bounds, `eq:hatV_hatW_exp` and `eq:hatV_hatW_two_exp`)**:
both expected error terms in `lem: main technical` for `GOOD = C^⊥ × 𝒢` are bounded by
`exp (-n / 2700)` whenever `p ≤ 0.04`. -/
theorem claim_6_4_expected_bounds (P : CodeParams) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04) :
    let GOOD : Finset ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
      @Finset.filter _ (fun q => q.1 ∈ dualFoldedCode P.code ∧ q.2 ∈ goodErrors p 0.01)
        (Classical.decPred _) Finset.univ
    (∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          ∑ q ∈ GOODᶜ,
            ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 ≤
      Real.exp (-(P.n : ℝ) / 2700)) ∧
    (∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          ∑ z : Fin P.n → P.Alphabet,
            ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 ≤
      Real.exp (-(P.n : ℝ) / 2700)) := by
  classical
  intro GOOD
  have hcard : 2 ≤ Fintype.card P.Alphabet := by
    rw [P.card_alphabet]
    have hq : 16 ≤ P.q := by
      have : 4 ≤ 2 * P.t := by have := P.ht; omega
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * P.t) := Nat.pow_le_pow_right (by norm_num) this
    exact le_trans (by norm_num) ((Nat.le_self_pow P.m_pos.ne' P.q).trans' hq)
  set BADerr : Finset (Fin P.n → P.Alphabet) :=
    Finset.univ.filter fun e => e ∉ goodErrors p 0.01
  -- Norm squared of `V̂ = qftSpace 2 (codeAmp P.code) = codeAmp (dualFoldedCode P.code)` sums to
  -- `1`.
  have hVhat : qftSpace 2 (codeAmp P.code) = codeAmp (dualFoldedCode P.code) :=
    qftSpace_codeAmp_eq_dual (p := 2) P.code
  have hVhat_norm : ∑ x : Fin P.n → P.Alphabet, ‖qftSpace 2 (codeAmp P.code) x‖ ^ 2 = 1 := by
    rw [hVhat]
    let : Fintype (dualFoldedCode P.code) := Fintype.ofFinite _
    have hsum : ∑ x : Fin P.n → P.Alphabet, ‖codeAmp (dualFoldedCode P.code) x‖ ^ 2 =
        ∑ x ∈ Finset.univ.filter (· ∈ dualFoldedCode P.code),
          ((Real.sqrt (Nat.card (dualFoldedCode P.code)))⁻¹) ^ 2 := by
      symm
      rw [Finset.sum_filter]
      symm
      refine Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ dualFoldedCode P.code <;> simp [codeAmp_of_mem, codeAmp_of_not_mem, hx]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcard_eq : (Finset.univ.filter (· ∈ dualFoldedCode P.code)).card =
        Nat.card (dualFoldedCode P.code) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]
    have hpos : (Nat.card (dualFoldedCode P.code) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := dualFoldedCode P.code)).ne'
    exact mul_inv_cancel₀ hpos
  -- Core bound: `E[∑_{e ∈ BADerr} ‖Ŵ(e)‖^2] ≤ exp (-n / 2700)`.
  have hbad_exp :
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          ∑ e ∈ BADerr, ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 ≤
      Real.exp (-(P.n : ℝ) / 2700) := by
    calc ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            ∑ e ∈ BADerr, ‖qftSpace 2 (oracleAmp H) e‖ ^ 2
        = ∑ e ∈ BADerr, ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ e ∈ BADerr, (dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith) e).toReal :=
          Finset.sum_le_sum fun e _ =>
            expect_norm_sq_qft_le_dualErrorDist (pChar := 2) P.m_pos hcard hp0 (by linarith) e
      _ = ((dualErrorDist P.n P.Alphabet hcard p hp0 (by linarith)).toOuterMeasure
            (goodErrors p 0.01)ᶜ).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => by simp [Set.mem_compl_iff]
      _ ≤ Real.exp (-(P.n : ℝ) / 2700) :=
          prob_not_goodErrors_le P.n P.Alphabet hcard hp0 hp
  -- First inequality: `∑_{q ∈ GOODᶜ} ‖V̂(q.1) Ŵ(q.2)‖^2 = ∑_{e ∈ BADerr} ‖Ŵ(e)‖^2`.
  have hfirst_eq : ∀ H : Fin P.n → P.Alphabet → Bool,
      ∑ q ∈ GOODᶜ, ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 =
        ∑ e ∈ BADerr, ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 := by
    intro H
    have hsplit :
        ∑ q ∈ GOODᶜ, ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 =
          ∑ x : Fin P.n → P.Alphabet, ∑ e : Fin P.n → P.Alphabet,
            if (x, e) ∈ GOODᶜ then
              ‖qftSpace 2 (codeAmp P.code) x‖ ^ 2 * ‖qftSpace 2 (oracleAmp H) e‖ ^ 2
            else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (· ∈ GOODᶜ) = GOODᶜ := by ext q; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun q _ => by rw [norm_mul, mul_pow]
    rw [hsplit]
    have hterm : ∀ x e,
        (if (x, e) ∈ GOODᶜ then
          ‖qftSpace 2 (codeAmp P.code) x‖ ^ 2 * ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 else 0) =
        ‖qftSpace 2 (codeAmp P.code) x‖ ^ 2 *
          (if e ∈ BADerr then ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 else 0) := by
      intro x e
      by_cases hx : x ∈ dualFoldedCode P.code
      · by_cases he : e ∈ goodErrors p 0.01
        · simp [GOOD, BADerr, hx, he]
        · simp [GOOD, BADerr, hx, he]
      · have h0 : qftSpace 2 (codeAmp P.code) x = 0 := by
          rw [hVhat, codeAmp_of_not_mem hx]
        simp [h0]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hVhat_norm, one_mul, ← Finset.sum_filter]
    congr 1; ext e; simp
  -- Second inequality: cross-terms vanish in expectation because `E[Ŵ(e₁) conj(Ŵ(e₂))] = 0` for `e₁
  -- ≠ e₂`!
  have horth_full : ∀ e₁ e₂ : Fin P.n → P.Alphabet, e₁ ≠ e₂ →
      ∑ H : Fin P.n → P.Alphabet → Bool,
        ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
          (qftSpace 2 (oracleAmp H) e₁ * conj (qftSpace 2 (oracleAmp H) e₂)) = 0 := by
    intro e₁ e₂ hne
    have hprod :
        ∑ H : Fin P.n → P.Alphabet → Bool,
          ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
            (qftSpace 2 (oracleAmp H) e₁ * conj (qftSpace 2 (oracleAmp H) e₂)) =
        ∏ i : Fin P.n, ∑ h : P.Alphabet → Bool,
          ((pBiasedSingleOracle P.Alphabet p (by linarith) h).toReal : ℂ) *
            (qftSingle 2 (oracleSingleAmp h) (e₁ i) *
              conj (qftSingle 2 (oracleSingleAmp h) (e₂ i))) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.prod_mul_distrib, qftSpace_oracleAmp, qftSpace_oracleAmp, map_prod,
        Finset.prod_mul_distrib]
      congr 1
      simp only [pBiasedOracle_apply, ENNReal.toReal_prod,
        Complex.ofReal_prod]
    rw [hprod]
    obtain ⟨i, hi⟩ : ∃ i : Fin P.n, e₁ i ≠ e₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (expect_qftSingleAmp_mul_conj_eq_zero (pChar := 2) (by linarith) hi)
  have hsecond_eq :
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          ∑ z : Fin P.n → P.Alphabet,
            ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 =
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          ∑ e ∈ BADerr, ‖qftSpace 2 (oracleAmp H) e‖ ^ 2 := by
    -- Compute both sides in `ℂ` so cross-terms vanish cleanly by `horth_full`.
    have hC :
        (∑ H : Fin P.n → P.Alphabet → Bool,
          ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
            ∑ z : Fin P.n → P.Alphabet,
              ((‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 : ℝ) : ℂ)) =
        (∑ H : Fin P.n → P.Alphabet → Bool,
          ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
            ∑ q ∈ GOODᶜ,
              ((‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 : ℝ) : ℂ))
                := by
      have hexp : ∀ H z,
          ((‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 : ℝ) : ℂ) =
          ∑ q₁ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
            ∑ q₂ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              (qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₂.1)) *
                (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₂.2)) := by
        intro H z
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [map_mul]; ring
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ z, ∑ H, ∑ q₁ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              ∑ q₂ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                  ((qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₂.1)) *
                    (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₂.2)))
          = ∑ z, ∑ q₁ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              ∑ q₂ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                (qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₂.1)) *
                  ∑ H, ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                    (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₂.2)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun H _ => by ring
        _ = ∑ z, ∑ q₁ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
              (qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₁.1)) *
                ∑ H, ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                  (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₁.2)) := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun q₁ hq₁ => ?_
            refine Finset.sum_eq_single q₁ (fun q₂ hq₂ hne => ?_) (fun h => absurd hq₁ h)
            have he_ne : q₁.2 ≠ q₂.2 := by
              intro heq
              apply hne
              have h1 := (Finset.mem_filter.mp hq₁).2
              have h2 := (Finset.mem_filter.mp hq₂).2
              exact Prod.ext (add_right_cancel (h2.trans (heq.symm ▸ h1).symm)) heq.symm
            rw [horth_full q₁.2 q₂.2 he_ne, mul_zero]
        _ = ∑ q₁ ∈ GOODᶜ,
              ∑ H, ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                ((‖qftSpace 2 (codeAmp P.code) q₁.1 * qftSpace 2 (oracleAmp H) q₁.2‖ ^ 2 : ℝ) : ℂ)
                  := by
            have hbi :
                ∑ z : Fin P.n → P.Alphabet, ∑ q₁ ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                  ((qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₁.1)) *
                    ∑ H, ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                      (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₁.2))) =
                ∑ q₁ ∈ GOODᶜ,
                  ((qftSpace 2 (codeAmp P.code) q₁.1 * conj (qftSpace 2 (codeAmp P.code) q₁.1)) *
                    ∑ H, ((pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal : ℂ) *
                      (qftSpace 2 (oracleAmp H) q₁.2 * conj (qftSpace 2 (oracleAmp H) q₁.2))) := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := fun q : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) => q.1 + q.2)
                (t := (Finset.univ : Finset (Fin P.n → P.Alphabet))) (fun _ _ => Finset.mem_univ _)]
            rw [hbi]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul]
            ring
        _ = _ := Finset.sum_comm
    have hR :
        ∑ H : Fin P.n → P.Alphabet → Bool,
          (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            ∑ z : Fin P.n → P.Alphabet,
              ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
                qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 =
        ∑ H : Fin P.n → P.Alphabet → Bool,
          (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            ∑ q ∈ GOODᶜ,
              ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2 := by
      have := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at this
      exact this
    rw [hR]
    exact Finset.sum_congr rfl fun H _ => by rw [hfirst_eq H]
  refine ⟨?_, ?_⟩
  · simpa only [hfirst_eq] using hbad_exp
  · rw [hsecond_eq]
    exact hbad_exp

end OracleFourierMoments

/-! ### 4. Algorithm 2 (`alg:smp_protocol`) and `thm: quantum easiness` -/

section QuantumEasinessBiNC

/-- Normalized single-block oracle state `|φ_i⟩`: uniform superposition over `{e | h e = false}`,
or `|0⟩` if that set is empty (ensuring unit norm unconditionally). -/
def oracleSingleUnitVec {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (h : (Fin m → F) → Bool) : EuclideanSpace ℂ (Fin m → F) :=
  if (Finset.univ.filter fun a : Fin m → F => h a = false).Nonempty then
    WithLp.toLp 2 (oracleSingleAmp h)
  else
    ket 0

theorem norm_oracleSingleUnitVec {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (h : (Fin m → F) → Bool) : ‖oracleSingleUnitVec h‖ = 1 := by
  unfold oracleSingleUnitVec
  split_ifs with hne
  · have hsq : ‖WithLp.toLp 2 (oracleSingleAmp h)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      set T := Finset.univ.filter fun a : Fin m → F => h a = false
      have hsum : ∑ a : Fin m → F, ‖oracleSingleAmp h a‖ ^ 2 =
          ∑ _a ∈ T, ((Real.sqrt T.card)⁻¹) ^ 2 := by
        symm; rw [Finset.sum_filter]; symm
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold oracleSingleAmp
        split_ifs <;> simp [T, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · linarith [norm_nonneg (WithLp.toLp 2 (oracleSingleAmp h))]
  · exact norm_ket 0

/-- Product of `k` single-block unit states as a unit vector on `Fin k → Fin m → F`. -/
def oracleTupleUnitVec {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (H : Fin k → (Fin m → F) → Bool) : EuclideanSpace ℂ (Fin k → Fin m → F) :=
  WithLp.toLp 2 fun x => ∏ i : Fin k, (oracleSingleUnitVec (H i)).ofLp (x i)

theorem norm_oracleTupleUnitVec {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (H : Fin k → (Fin m → F) → Bool) : ‖oracleTupleUnitVec H‖ = 1 := by
  have hsq : ‖oracleTupleUnitVec H‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [oracleTupleUnitVec, WithLp.ofLp_toLp]
    have h1 : ∑ x : Fin k → Fin m → F, ‖∏ i : Fin k, (oracleSingleUnitVec (H i)).ofLp (x i)‖ ^ 2 =
        ∏ i : Fin k, ∑ a : Fin m → F, ‖(oracleSingleUnitVec (H i)).ofLp a‖ ^ 2 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [norm_prod, Finset.prod_pow]
    rw [h1]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← EuclideanSpace.norm_sq_eq, norm_oracleSingleUnitVec, one_pow]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (oracleTupleUnitVec H)]

/-- Transport a unit vector along a finite-type bijection `e : α ≃ β` as a linear isometry. -/
def reindexIsometry {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 fun b => ψ.ofLp (e.symm b)
      invFun := fun φ => WithLp.toLp 2 fun a => φ.ofLp (e a)
      left_inv := fun ψ => by ext a; simp
      right_inv := fun φ => by ext b; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_equiv e.symm (fun b => ‖ψ.ofLp (e.symm b)‖ ^ 2)
        (fun a => ‖ψ.ofLp a‖ ^ 2) fun _ => rfl).le)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact (Fintype.sum_equiv e (fun a => ‖φ.ofLp (e a)‖ ^ 2)
        (fun b => ‖φ.ofLp b‖ ^ 2) fun _ => rfl).le)

theorem reindexIsometry_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) :
    (reindexIsometry e ψ).ofLp b = ψ.ofLp (e.symm b) := by
  unfold reindexIsometry
  rfl

private def bincESplit (P : CodeParams) :
    (Fin (P.n / 2) → P.Alphabet) × (Fin (P.n - P.n / 2) → P.Alphabet) ≃
      (Fin P.n → P.Alphabet) where
  toFun ab i :=
    if hi : (i : ℕ) < P.n / 2 then ab.1 ⟨i, hi⟩ else ab.2 ⟨(i : ℕ) - P.n / 2, by omega⟩
  invFun x := (fun i => x ⟨i, by omega⟩, fun j => x ⟨P.n / 2 + j, by omega⟩)
  left_inv := fun ⟨a, b⟩ => by
    ext i j
    · simp
    · simp [show ¬(P.n / 2 + (i : ℕ) < P.n / 2) by omega]
  right_inv x := by
    funext i
    dsimp only
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

private def bincEAll (P : CodeParams) :
    ((Fin (Fintype.card (Fin (P.n / 2) → P.Alphabet)) ×
      Fin (Fintype.card (Fin (P.n - P.n / 2) → P.Alphabet))) ×
      Fin (Fintype.card (Fin P.n → P.Alphabet))) ≃
    ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
  let eA := Fintype.equivFin (Fin (P.n / 2) → P.Alphabet)
  let eB := Fintype.equivFin (Fin (P.n - P.n / 2) → P.Alphabet)
  let eC := Fintype.equivFin (Fin P.n → P.Alphabet)
  ((eA.symm.prodCongr eB.symm).trans (bincESplit P)).prodCongr eC.symm |>.trans
    (Equiv.prodComm _ _)

/-- **Algorithm 2 (`alg:smp_protocol`, `main.tex:579-623`)**: explicit quantum SMP protocol for
`BiNC` using `2 * t * m * n = O(n^2 log n)` qubits. -/
def bincQSMPProtocol (P : CodeParams) (p : ℝ) :
    QSMPProtocol (Fin (P.n / 2) → P.Alphabet → Bool) (Fin (P.n - P.n / 2) → P.Alphabet → Bool)
      (Fin P.n → P.Alphabet) :=
  let eA := Fintype.equivFin (Fin (P.n / 2) → P.Alphabet)
  let eB := Fintype.equivFin (Fin (P.n - P.n / 2) → P.Alphabet)
  let eC := Fintype.equivFin (Fin P.n → P.Alphabet)
  let eAll := bincEAll P
  let F_dec : (Fin P.n → P.Alphabet) → (Fin P.n → P.Alphabet) :=
    fun z => (dualDecode P p z).getD 0
  let U_core :
      EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
    (qftTensorQft 2 P.Field P.n P.m).trans
      ((unitaryAdd P.Field P.n P.m).trans
        ((unitaryDecode F_dec).trans (idTensorQftInv 2 P.Field P.n P.m)))
  { aliceQubits := 2 * P.t * P.m * (P.n / 2)
    bobQubits := 2 * P.t * P.m * (P.n - P.n / 2)
    aliceDim := Fintype.card (Fin (P.n / 2) → P.Alphabet)
    bobDim := Fintype.card (Fin (P.n - P.n / 2) → P.Alphabet)
    ancDim := Fintype.card (Fin P.n → P.Alphabet)
    aliceDim_le := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        P.card_alphabet, CodeParams.q_eq, ← pow_mul]
      exact le_of_eq (congrArg (2 ^ ·) (by ring))
    bobDim_le := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        P.card_alphabet, CodeParams.q_eq, ← pow_mul]
      exact le_of_eq (congrArg (2 ^ ·) (by ring))
    aliceState := fun hA => reindexIsometry eA (oracleTupleUnitVec hA)
    bobState := fun hB => reindexIsometry eB (oracleTupleUnitVec hB)
    charlieAnc := reindexIsometry eC (WithLp.toLp 2 (codeAmp P.code))
    norm_aliceState := fun hA => by rw [LinearIsometryEquiv.norm_map, norm_oracleTupleUnitVec]
    norm_bobState := fun hB => by rw [LinearIsometryEquiv.norm_map, norm_oracleTupleUnitVec]
    norm_charlieAnc := by
      classical
      rw [LinearIsometryEquiv.norm_map]
      have hsq : ‖WithLp.toLp 2 (codeAmp P.code)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        let : Fintype P.code := Fintype.ofFinite _
        have hsum : ∑ x : Fin P.n → P.Alphabet, ‖codeAmp P.code x‖ ^ 2 =
            ∑ _x ∈ Finset.univ.filter (· ∈ P.code), ((Real.sqrt (Nat.card P.code))⁻¹) ^ 2 := by
          symm; rw [Finset.sum_filter]; symm
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : x ∈ P.code <;> simp [codeAmp_of_mem, codeAmp_of_not_mem, hx]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcard_eq : (Finset.univ.filter (· ∈ P.code)).card = Nat.card P.code := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hcard_eq]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := P.code)).ne')
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact h1
      · linarith [norm_nonneg (WithLp.toLp 2 (codeAmp P.code))]
    charlieUnitary := (reindexIsometry eAll).trans (U_core.trans (reindexIsometry eAll).symm)
    charlieDecode := fun q => (eAll q).2 }

theorem bincQSMPProtocol_cost_le (P : CodeParams) (p : ℝ) :
    (bincQSMPProtocol P p).cost ≤ 6 * P.n ^ 3 := by
  have hcost : (bincQSMPProtocol P p).cost = 2 * P.t * P.m * P.n := by
    rw [QSMPProtocol.cost_eq]; unfold bincQSMPProtocol
    dsimp only
    rw [← mul_add, Nat.add_sub_of_le (Nat.div_le_self P.n 2)]
  rw [hcost]
  have ht_le_n : P.t ≤ P.n := by
    have hpow : P.t + 1 ≤ 2 ^ P.t := by
      induction P.t with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
    rw [CodeParams.n_eq]
    omega
  have hm_le : P.m ≤ 3 * P.n := by
    have hn3 : 3 ≤ P.n := by
      have : 4 ≤ 2 ^ P.t := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
      rw [CodeParams.n_eq]; omega
    rw [CodeParams.m_eq, CodeParams.n_eq] at *
    omega
  calc 2 * P.t * P.m * P.n ≤ 2 * P.n * (3 * P.n) * P.n := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht_le_n) hm_le)
    _ = 6 * P.n ^ 3 := by ring

/-- **Lemma `lem: correctness of SMP protocol`** (`main.tex:1064-1066`): over the `p`-biased
distribution (`0 ≤ p ≤ 0.04`), `bincQSMPProtocol P p` solves `BiNC` with distributional success
probability at least `1 - 4 * exp (-n / 2700) - n * p ^ |Σ|`. -/
theorem binc_smp_correctness (P : CodeParams) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04) :
    1 - 4 * Real.exp (-(P.n : ℝ) / 2700) - (P.n : ℝ) * p ^ Fintype.card P.Alphabet ≤
      (bincQSMPProtocol P p).distributionalSuccess
        (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)))
        (pBiasedBipartiteOracle (P.n / 2) (P.n - P.n / 2) P.Alphabet p (by linarith)) := by
  classical
  let proto := bincQSMPProtocol P p
  let R := BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet))
  let μ := pBiasedBipartiteOracle (P.n / 2) (P.n - P.n / 2) P.Alphabet p (by linarith)
  -- Move expectation from bipartite `(hA, hB) ~ μ` to `H ~ pBiasedOracle P.n`.
  have hdist_eq :
      proto.distributionalSuccess R μ =
        ∑ H : Fin P.n → P.Alphabet → Bool,
          (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            proto.successProb R (splitOracles H).1 (splitOracles H).2 := by
    rw [QSMPProtocol.distributionalSuccess_eq_sum]
    dsimp only [μ]
    rw [← map_splitOracles_pBiasedOracle P.n P.Alphabet p (by linarith)]
    exact Cslib.Probability.PMF.sum_map_mul (pBiasedOracle P.n P.Alphabet p (by linarith))
      splitOracles (fun xy => proto.successProb R xy.1 xy.2)
  change proto.distributionalSuccess R μ ≥ _
  rw [ge_iff_le, hdist_eq]
  -- Define `GOOD` and the two per-oracle error functionals `ε(H)` and `δ(H)`.
  let GOOD : Finset ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
    Finset.univ.filter fun q => q.1 ∈ dualFoldedCode P.code ∧ q.2 ∈ goodErrors p 0.01
  let epsOf : (Fin P.n → P.Alphabet → Bool) → ℝ := fun H =>
    ∑ q ∈ GOODᶜ, ‖qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2
  let delOf : (Fin P.n → P.Alphabet → Bool) → ℝ := fun H =>
    ∑ z : Fin P.n → P.Alphabet,
      ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
        qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2
  let hasEmpty : (Fin P.n → P.Alphabet → Bool) → Prop :=
    fun H => ∃ i : Fin P.n, ∀ a : P.Alphabet, H i a = true
  -- Pointwise lower bound on `proto.successProb R (splitOracles H).1 (splitOracles H).2`:
  -- when `¬hasEmpty H`, `1 - successProb ≤ 2 * epsOf H + 2 * delOf H` by `yz_main_technical_lemma`!
  have hpt : ∀ H : Fin P.n → P.Alphabet → Bool,
      1 - proto.successProb R (splitOracles H).1 (splitOracles H).2 ≤
        2 * epsOf H + 2 * delOf H + (if hasEmpty H then 1 else 0) := by
    intro H
    by_cases hemp : hasEmpty H
    · simp only [hemp, ↓reduceIte]
      have h1 : 0 ≤ epsOf H := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ delOf H := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 := proto.successProb_nonneg R (splitOracles H).1 (splitOracles H).2
      linarith
    · simp only [hemp, ↓reduceIte, add_zero]
      -- Since `¬hasEmpty H`, every `T_i` is nonempty, so Alice+Bob's state equals `oracleAmp H`.
      have hne_all : ∀ i : Fin P.n, (Finset.univ.filter fun a : P.Alphabet => H i a =
        false).Nonempty := by
        intro i
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        apply hemp
        refine ⟨i, fun a => ?_⟩
        have hnot : a ∉ Finset.univ.filter (fun a : P.Alphabet => H i a = false) :=
          h0 ▸ Finset.notMem_empty a
        exact Bool.eq_true_of_not_eq_false (by simpa using hnot)
      let F_dec : (Fin P.n → P.Alphabet) → (Fin P.n → P.Alphabet) :=
        fun z => (dualDecode P p z).getD 0
      have hGOOD_dec : ∀ q ∈ GOOD, F_dec (q.1 + q.2) = q.1 := by
        intro q hq
        obtain ⟨hx, he⟩ := (Finset.mem_filter.mp hq).2
        simp [F_dec, dualDecode_eq_of_mem_goodErrors P hp0 hp hx he]
      have hyz := yz_main_technical_lemma (p := 2) (codeAmp P.code) (oracleAmp H) F_dec GOOD
        hGOOD_dec (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl le_rfl
      -- Connect `proto.finalState (splitOracles H).1 (splitOracles H).2` to the YZ output state.
      let ψout : EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
        idTensorQftInv 2 P.Field P.n P.m
          (unitaryDecode F_dec (unitaryAdd P.Field P.n P.m
            (qftTensorQft 2 P.Field P.n P.m
              (prodState (WithLp.toLp 2 (codeAmp P.code)) (WithLp.toLp 2 (oracleAmp H))))))
      let target : EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
        WithLp.toLp 2 fun q =>
          if q.1 = 0 then (Real.sqrt (Fintype.card (Fin P.n → P.Alphabet)) : ℂ) *
            (codeAmp P.code q.2 * oracleAmp H q.2)
          else 0
      -- Show `1 - proto.successProb = measureProb ψout {q | ¬NullCodewordRel P.code H q.2}`.
      have hfail_eq :
          1 - proto.successProb R (splitOracles H).1 (splitOracles H).2 =
            Cslib.Quantum.measureProb ψout
              (Finset.univ.filter fun q : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H q.2) := by
        rw [QSMPProtocol.successProb_eq_measureProb,
          show 1 = ‖proto.finalState (splitOracles H).1 (splitOracles H).2‖ ^ 2 by
            rw [proto.norm_finalState, one_pow],
          ← Cslib.Quantum.measureProb_compl]
        -- Transport via `eAll` bijection from `proto`'s basis to `Σ^n × Σ^n`.
        let eA := Fintype.equivFin (Fin (P.n / 2) → P.Alphabet)
        let eB := Fintype.equivFin (Fin (P.n - P.n / 2) → P.Alphabet)
        let eC := Fintype.equivFin (Fin P.n → P.Alphabet)
        let eSplit := bincESplit P
        let eAll := bincEAll P
        let eProto : ((Fin proto.aliceDim × Fin proto.bobDim) × Fin proto.ancDim) ≃
            (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) := eAll
        have hinput :
            reindexIsometry eAll
              (prodState (prodState (proto.aliceState (splitOracles H).1)
                (proto.bobState (splitOracles H).2)) proto.charlieAnc) =
            prodState (WithLp.toLp 2 (codeAmp P.code)) (WithLp.toLp 2 (oracleAmp H)) := by
          ext ⟨x, e⟩
          rw [reindexIsometry_apply]
          dsimp only [proto, bincQSMPProtocol, eAll, bincEAll, eSplit, eA, eB, eC]
          simp only [prodState_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm,
            Equiv.prodComm_apply, Prod.swap, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_fst, Prod.map_snd, Equiv.symm_symm, reindexIsometry_apply,
            Equiv.symm_apply_apply]
          rw [mul_comm _ (codeAmp P.code x)]
          congr 1
          change (∏ i : Fin (P.n / 2), (oracleSingleUnitVec ((splitOracles H).1 i)).ofLp
              ((eSplit.symm e).1 i)) *
            (∏ j : Fin (P.n - P.n / 2), (oracleSingleUnitVec ((splitOracles H).2 j)).ofLp
              ((eSplit.symm e).2 j)) =
            ∏ i : Fin P.n, oracleSingleAmp (H i) (e i)
          let idxE : Fin (P.n / 2) ⊕ Fin (P.n - P.n / 2) ≃ Fin P.n :=
            (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le (Nat.div_le_self P.n 2)))
          rw [← Fintype.prod_equiv idxE (fun k => oracleSingleAmp (H (idxE k)) (e (idxE k)))
            (fun i => oracleSingleAmp (H i) (e i)) (fun _ => rfl), Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            unfold oracleSingleUnitVec
            have hne_i :
                (Finset.univ.filter fun a : P.Alphabet => (splitOracles H).1 i a =
                  false).Nonempty :=
              hne_all ⟨i, by omega⟩
            simp only [hne_i, ↓reduceIte, WithLp.ofLp_toLp]
            have hidx : idxE (Sum.inl i) = ⟨i, by omega⟩ := Fin.ext (by simp [idxE])
            rw [hidx]; rfl
          · refine Finset.prod_congr rfl fun j _ => ?_
            unfold oracleSingleUnitVec
            have hne_j :
                (Finset.univ.filter fun a : P.Alphabet => (splitOracles H).2 j a =
                  false).Nonempty :=
              hne_all ⟨P.n / 2 + j, by omega⟩
            simp only [hne_j, ↓reduceIte, WithLp.ofLp_toLp]
            have hidx : idxE (Sum.inr j) = ⟨P.n / 2 + j, by omega⟩ := Fin.ext (by simp [idxE])
            rw [hidx]; rfl
        have hfinal :
            reindexIsometry eProto (proto.finalState (splitOracles H).1 (splitOracles H).2) =
              ψout := by
          rw [QSMPProtocol.finalState_eq]
          change reindexIsometry eAll ((reindexIsometry eAll).symm
            (idTensorQftInv 2 P.Field P.n P.m (unitaryDecode F_dec (unitaryAdd P.Field P.n P.m
              (qftTensorQft 2 P.Field P.n P.m
                (reindexIsometry eAll (prodState (prodState (proto.aliceState (splitOracles H).1)
                  (proto.bobState (splitOracles H).2)) proto.charlieAnc))))))) = ψout
          rw [LinearIsometryEquiv.apply_symm_apply, hinput]
        unfold Cslib.Quantum.measureProb
        refine Finset.sum_nbij' (fun z => eProto z) (fun q => eProto.symm q) ?_ ?_ ?_ ?_ ?_
        · intro z hz
          have hnot : ¬R (splitOracles H).1 (splitOracles H).2 (proto.charlieDecode z) := by
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hnot' : ¬R (splitOracles H).1 (splitOracles H).2 (eProto z).2 := hnot
          simpa [R, bipartiteNullCodewordRel_iff_nullCodewordRel,
            combineOracles_splitOracles] using hnot'
        · intro q hq
          have hnot : ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H q.2 :=
            (Finset.mem_filter.mp hq).2
          rw [Finset.mem_compl, Finset.mem_filter]
          intro hmem
          apply hnot
          have h1 : R (splitOracles H).1 (splitOracles H).2 (eProto (eProto.symm q)).2 := hmem.2
          rw [eProto.apply_symm_apply] at h1
          simpa [R, bipartiteNullCodewordRel_iff_nullCodewordRel,
            combineOracles_splitOracles] using h1
        · intro z _; exact eProto.symm_apply_apply z
        · intro q _; exact eProto.apply_symm_apply q
        · intro z _
          have hamp : ψout.ofLp (eProto z) =
              (proto.finalState (splitOracles H).1 (splitOracles H).2).ofLp z := by
            rw [← hfinal, reindexIsometry_apply, eProto.symm_apply_apply]
          rw [hamp]
      -- On every invalid output `q` (`¬NullCodewordRel P.code H q.2`), `target.ofLp q = 0`!
      have htarget_zero : ∀ q : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet),
          ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H q.2 → target.ofLp q = 0 := by
        intro ⟨u, z⟩ hnot
        change (if u = 0 then (Real.sqrt (Fintype.card (Fin P.n → P.Alphabet)) : ℂ) *
            (codeAmp P.code z * oracleAmp H z) else 0) = 0
        split_ifs with hu
        · by_cases hzC : z ∈ P.code
          · have hfail : ∃ i : Fin P.n, H i (z i) ≠ false := by
              by_contra hall
              push Not at hall
              exact hnot ⟨hzC, hall⟩
            obtain ⟨i, hi⟩ := hfail
            have hor : oracleAmp H z = 0 := by
              unfold oracleAmp
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp [oracleSingleAmp, hi]
            simp [hor]
          · simp [codeAmp_of_not_mem hzC]
        · rfl
      rw [hfail_eq]
      calc Cslib.Quantum.measureProb ψout
              (Finset.univ.filter fun q => ¬NullCodewordRel (P.code : Set (Fin P.n →
                P.Alphabet)) H q.2)
          = ∑ q ∈ Finset.univ.filter
              (fun q : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet) =>
                ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) H q.2),
              ‖(ψout - target).ofLp q‖ ^ 2 := by
            unfold Cslib.Quantum.measureProb
            refine Finset.sum_congr rfl fun q hq => ?_
            have h0 := htarget_zero q (Finset.mem_filter.mp hq).2
            simp [h0]
        _ ≤ ∑ q : (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet), ‖(ψout - target).ofLp q‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = ‖ψout - target‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        _ ≤ (Real.sqrt (epsOf H) + Real.sqrt (delOf H)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hyz 2
        _ ≤ 2 * epsOf H + 2 * delOf H := by
            have hsq1 : Real.sqrt (epsOf H) ^ 2 = epsOf H :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hsq2 : Real.sqrt (delOf H) ^ 2 = delOf H :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            nlinarith [sq_nonneg (Real.sqrt (epsOf H) - Real.sqrt (delOf H))]
  -- Bound `Pr[hasEmpty H] ≤ n * p ^ |Σ|` by union bound.
  have hemp_bound :
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          (if hasEmpty H then (1 : ℝ) else 0) ≤
      (P.n : ℝ) * p ^ Fintype.card P.Alphabet := by
    calc ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            (if hasEmpty H then (1 : ℝ) else 0)
        ≤ ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            ∑ i : Fin P.n, if (∀ a : P.Alphabet, H i a = true) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hemp
          · obtain ⟨i, hi⟩ := hemp
            calc (1 : ℝ) = if (∀ a : P.Alphabet, H i a = true) then 1 else 0 := by simp [hi]
              _ ≤ ∑ j : Fin P.n, if (∀ a : P.Alphabet, H j a = true) then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun j : Fin P.n => if (∀ a : P.Alphabet, H j a = true) then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      _ = ∑ i : Fin P.n, ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            (if (∀ a : P.Alphabet, H i a = true) then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _i : Fin P.n, p ^ Fintype.card P.Alphabet := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmap := Cslib.Probability.PMF.sum_map_mul
            (pBiasedOracle P.n P.Alphabet p (by linarith))
            (fun H => H i) (fun h => if (∀ a : P.Alphabet, h a = true) then (1 : ℝ) else 0)
          rw [← hmap, pBiasedOracle_eq_pi, Cslib.Probability.PMF.pi_map_eval]
          rw [Finset.sum_eq_single (fun _ : P.Alphabet => true)]
          · simp only [forall_const, ↓reduceIte, mul_one, pBiasedSingleOracle_apply,
              Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
              pBiasedBit_true hp0 (by linarith)]
          · intro h _ hne
            have hnot : ¬∀ a : P.Alphabet, h a = true := fun hall => hne (funext hall)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (P.n : ℝ) * p ^ Fintype.card P.Alphabet := by simp
  -- Combine `hpt`, `claim_6_4_expected_bounds`, and `hemp_bound`!
  obtain ⟨h64_1, h64_2⟩ := claim_6_4_expected_bounds P hp0 hp
  have h64_1' :
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal * epsOf H ≤
      Real.exp (-(P.n : ℝ) / 2700) := by
    refine le_trans (le_of_eq ?_) h64_1
    refine Finset.sum_congr rfl fun H _ => congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext q; simp [GOOD]
  have h64_2' :
      ∑ H : Fin P.n → P.Alphabet → Bool,
        (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal * delOf H ≤
      Real.exp (-(P.n : ℝ) / 2700) := by
    refine le_trans (le_of_eq ?_) h64_2
    refine Finset.sum_congr rfl fun H _ => congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    refine congrArg
      (fun s : Finset ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) =>
        ‖∑ q ∈ s, qftSpace 2 (codeAmp P.code) q.1 * qftSpace 2 (oracleAmp H) q.2‖ ^ 2) ?_
    ext q; simp [GOOD]
  have hsum1 : ∑ H : Fin P.n → P.Alphabet → Bool,
      (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hfail_total :
      1 - ∑ H : Fin P.n → P.Alphabet → Bool,
          (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            proto.successProb R (splitOracles H).1 (splitOracles H).2 ≤
        2 * (∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal * epsOf H) +
        2 * (∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal * delOf H) +
        ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
          (if hasEmpty H then (1 : ℝ) else 0) := by
    calc 1 - ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
              proto.successProb R (splitOracles H).1 (splitOracles H).2
        = ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            (1 - proto.successProb R (splitOracles H).1 (splitOracles H).2) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
      _ ≤ ∑ H, (pBiasedOracle P.n P.Alphabet p (by linarith) H).toReal *
            (2 * epsOf H + 2 * delOf H + (if hasEmpty H then 1 else 0)) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hpt H) ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun H _ => by ring
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun H _ => by ring
  linarith

/-- **Theorem `thm: quantum easiness`** (`main.tex:574-577`): for `0 ≤ p ≤ 0.04` (in particular
`p = 2^{-6}`), `BiNC` admits a quantum SMP protocol using at most `6 * n ^ 3` (`poly(n)`) qubits
whose error probability over the `p`-biased distribution is at most `5 * exp(-n / 2700)`. -/
theorem thm_quantum_easiness (P : CodeParams) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 0.04) :
    ∃ proto : QSMPProtocol (Fin (P.n / 2) → P.Alphabet → Bool)
        (Fin (P.n - P.n / 2) → P.Alphabet → Bool) (Fin P.n → P.Alphabet),
      proto.cost ≤ 6 * P.n ^ 3 ∧
      1 - 5 * Real.exp (-(P.n : ℝ) / 2700) ≤
        proto.distributionalSuccess
          (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)))
          (pBiasedBipartiteOracle (P.n / 2) (P.n - P.n / 2) P.Alphabet p (by linarith)) := by
  refine ⟨bincQSMPProtocol P p, bincQSMPProtocol_cost_le P p, ?_⟩
  have hcorr := binc_smp_correctness P hp0 hp
  -- Show `n * p ^ |Σ| ≤ exp (-n / 2700)` since `p ≤ 0.04 < e^{-3}` and `|Σ| = q^m ≥ 16^5 ≥ n`.
  have htiny : (P.n : ℝ) * p ^ Fintype.card P.Alphabet ≤ Real.exp (-(P.n : ℝ) / 2700) := by
    have hcard_ge : 2 * P.n ≤ Fintype.card P.Alphabet := by
      rw [P.card_alphabet]
      have hq : 16 ≤ P.q := by
        have : 4 ≤ 2 * P.t := by have := P.ht; omega
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 * P.t) := Nat.pow_le_pow_right (by norm_num) this
      have hm5 : 5 ≤ P.m := by
        have : 4 ≤ 2 ^ P.t := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
        rw [CodeParams.m_eq]; omega
      have h2m : 2 * P.n ≤ P.q ^ 2 := by
        have hq_ge : P.n ≤ P.q := by
          have : P.n ≤ P.N := by rw [← P.n_mul_m_eq_N]; exact Nat.le_mul_of_pos_right _ P.m_pos
          rw [CodeParams.N_eq] at this; omega
        nlinarith
      exact h2m.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hp_exp : p ≤ Real.exp (-1) := by
      have hexp1 : (1 : ℝ) + 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [h1]
      have h3 : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9
        linarith
      calc p ≤ (1 : ℝ) / 25 := by linarith
        _ ≤ (3 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h3
    calc (P.n : ℝ) * p ^ Fintype.card P.Alphabet
        ≤ (P.n : ℝ) * (Real.exp (-1)) ^ (2 * P.n) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc p ^ Fintype.card P.Alphabet
              ≤ p ^ (2 * P.n) := pow_le_pow_of_le_one hp0 (by linarith) hcard_ge
            _ ≤ (Real.exp (-1)) ^ (2 * P.n) := pow_le_pow_left₀ hp0 hp_exp _
      _ = (P.n : ℝ) * Real.exp (-(2 * (P.n : ℝ))) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (P.n : ℝ) * Real.exp (-(2 * (P.n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (P.n : ℝ)])
            (Real.exp_pos _).le
      _ = Real.exp (-(P.n : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(P.n : ℝ) / 2700) :=
          Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _; linarith)
  linarith

end QuantumEasinessBiNC

end Papers.arxiv_2411_03296
