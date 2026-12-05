module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.KretschmerOracleDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kretschmer Oracle PRS State Generator and BBBV Query-Weight Bound

Constructs the uniform `λ`-qubit PRS state generator `kretschmerPRSGen` for Kretschmer's quantum
oracle `kretschmerOracle C Ψ`, proves that it cleanly prepares `|Ψ_{λ, k}⟩` for every unit-norm
state family `Ψ`, and proves the BBBV single-key query-weight bound
`sum_abs_acceptProb_update_sub_le` used in `KretschmerOracle.lean` to prove almost-sure multi-copy
PRS security.

## Main definitions

* `kretschmerPRSGen`: uniform QPT state generator preparing `|Ψ_{λ, k}⟩` cleanly on the first `λ`
  qubits with `λ + 3` clean zero ancillas.

## Main results

* `prepares_kretschmerPRSGen`: `kretschmerPRSGen` cleanly prepares `Ψ ⟨λ, k⟩` for every unit-norm
  `Ψ`.
* `sum_abs_acceptProb_update_sub_le`: BBBV summed acceptance-probability sensitivity over all `2^λ`
  level-`λ` keys.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators NNReal

/-! ### Elementary growth, polynomial countability, and NOT-gate helpers -/

/-- Exponential growth `2 ^ (λ / 4)` eventually dominates any polynomial `C * (λ + 1) ^ d`. -/
theorem poly_le_two_pow_div_four (C d : ℕ) :
    ∀ᶠ lam : ℕ in Filter.atTop,
      (C : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ (lam / 4) := by
  let N := max 8 (C * 16 ^ (d + 1) * (d + 1).factorial)
  filter_upwards [Filter.eventually_ge_atTop N] with lam hlam
  have h8 : 8 ≤ lam := le_trans (le_max_left _ _) hlam
  have hbig : C * 16 ^ (d + 1) * (d + 1).factorial ≤ lam := le_trans (le_max_right _ _) hlam
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_le : Real.exp (((lam / 4 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (lam / 4) := by
    have heq : ((lam / 4 : ℕ) : ℝ) / 2 = ((lam / 4 : ℕ) : ℝ) * (1 / 2 : ℝ) := by ring
    rw [heq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half (lam / 4)
  have htaylor : ((((lam / 4 : ℕ) : ℝ) / 2) ^ (d + 1)) / ((d + 1).factorial : ℝ) ≤
      Real.exp (((lam / 4 : ℕ) : ℝ) / 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) (d + 1)
  have hdiv_ge : ((lam + 1 : ℕ) : ℝ) / 16 ≤ ((lam / 4 : ℕ) : ℝ) / 2 := by
    have hnat : lam + 1 ≤ 8 * (lam / 4) := by omega
    have hR : ((lam + 1 : ℕ) : ℝ) ≤ 8 * ((lam / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_ge : (((lam + 1 : ℕ) : ℝ) / 16) ^ (d + 1) ≤ (((lam / 4 : ℕ) : ℝ) / 2) ^ (d + 1) :=
    pow_le_pow_left₀ (by positivity) hdiv_ge (d + 1)
  have hfact_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
  have hstep1 : (((lam + 1 : ℕ) : ℝ) / 16) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (lam / 4) :=
    (div_le_div_of_nonneg_right hpow_ge hfact_pos.le).trans (htaylor.trans hexp_le)
  have hC_le : (C : ℝ) * ((lam + 1 : ℕ) : ℝ) ^ d ≤
      (((lam + 1 : ℕ) : ℝ) / 16) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    have hden : (0 : ℝ) < (16 : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) := by positivity
    rw [div_pow, div_div, le_div_iff₀ hden, pow_succ ((lam + 1 : ℕ) : ℝ) d]
    have hbigR : (C : ℝ) * (16 : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) ≤ ((lam + 1 : ℕ) : ℝ) := by
      have : C * 16 ^ (d + 1) * (d + 1).factorial ≤ lam + 1 := by omega
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hbigR (pow_nonneg (Nat.cast_nonneg (lam + 1)) d)
    nlinarith [hmul]
  exact hC_le.trans hstep1

/-- The sequence `λ ↦ 2 * (2 ^ (λ / 4))⁻¹` is negligible. -/
theorem negligible_two_mul_inv_two_pow_div_four :
    Negligible fun lam : ℕ => Real.toNNReal (2 * ((2 : ℝ) ^ (lam / 4))⁻¹) := by
  rw [negligible_iff]
  intro k δ hδ
  obtain ⟨C, hC⟩ := exists_nat_gt (2 / (δ : ℝ))
  have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
  have hCpos : (0 : ℝ) < (C : ℝ) := lt_trans (by positivity) hC
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (poly_le_two_pow_div_four C k)
  refine ⟨max m 1, fun n hn => ?_⟩
  have hge_m : m ≤ n := le_trans (le_max_left _ _) hn
  have hge_1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hbd := hm n hge_m
  have hpow_le : (n : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) k
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n / 4) := by positivity
  have hreal : (n : ℝ) ^ k * (2 * ((2 : ℝ) ^ (n / 4))⁻¹) < (δ : ℝ) := by
    have h1 : (C : ℝ) * (n : ℝ) ^ k ≤ (2 : ℝ) ^ (n / 4) :=
      (mul_le_mul_of_nonneg_left hpow_le hCpos.le).trans hbd
    have h2 : (n : ℝ) ^ k * (2 * ((2 : ℝ) ^ (n / 4))⁻¹) ≤ 2 / (C : ℝ) := by
      rw [le_div_iff₀ hCpos,
        show (n : ℝ) ^ k * (2 * ((2 : ℝ) ^ (n / 4))⁻¹) * (C : ℝ) =
          2 * ((C : ℝ) * (n : ℝ) ^ k / (2 : ℝ) ^ (n / 4)) by ring]
      have hdiv : (C : ℝ) * (n : ℝ) ^ k / (2 : ℝ) ^ (n / 4) ≤ 1 :=
        (div_le_one h2pos).mpr h1
      linarith
    have h3 : 2 / (C : ℝ) < (δ : ℝ) := by
      rw [div_lt_iff₀ hCpos]
      have := (div_lt_iff₀ hδpos).mp hC
      linarith
    exact lt_of_le_of_lt h2 h3
  have hcoe : (((n : ℝ≥0) ^ k * Real.toNNReal (2 * ((2 : ℝ) ^ (n / 4))⁻¹) : ℝ≥0) : ℝ) =
      (n : ℝ) ^ k * (2 * ((2 : ℝ) ^ (n / 4))⁻¹) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
  exact_mod_cast hcoe.symm ▸ hreal

/-- Every `Polynomial ℕ` is bounded by `C * (n + 1) ^ d` for suitable `C, d : ℕ`. -/
theorem poly_nat_eval_le (t : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, t.eval n ≤ C * (n + 1) ^ d := by
  refine ⟨∑ i ∈ Finset.range (t.natDegree + 1), t.coeff i, t.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hle : i ≤ t.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : n ^ i ≤ (n + 1) ^ t.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hle)
  exact Nat.mul_le_mul_left _ hpow

/-- `Polynomial ℕ` is countable. -/
theorem countable_polynomial_nat : Countable (Polynomial ℕ) := by
  let f : Polynomial ℕ → List ℕ := fun p => (List.range (p.natDegree + 1)).map p.coeff
  refine Function.Injective.countable (f := f) ?_
  intro p q hpq
  have hlen : p.natDegree = q.natDegree := by
    have := congrArg List.length hpq
    simp only [f, List.length_map, List.length_range] at this
    omega
  ext i
  by_cases hi : i < p.natDegree + 1
  · have hget := congrArg (fun l : List ℕ => l.getD i 0) hpq
    have hp_lt : i < (f p).length := by simp [f, hi]
    have hq_lt : i < (f q).length := by simp [f, ← hlen, hi]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hp_lt, List.getElem?_eq_getElem hq_lt] at hget
    simpa [f] using hget
  · have hp0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq0 : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0, hq0]

private theorem applyPhaseGate_not_ofLp {w i : ℕ} (hi : i < w) (v : Qubits w) (y : Fin w → Bool) :
    (applyPhaseGate w (false, false, i, []) v).ofLp y =
      v.ofLp (Function.update y ⟨i, hi⟩ (!(y ⟨i, hi⟩))) := by
  have hv : v = ∑ x : Fin w → Bool, v.ofLp x • ket x := by ext z; simp [ket_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, applyPhaseGate_not_ket hi, ket_apply]
  let y' : Fin w → Bool := Function.update y ⟨i, hi⟩ (!(y ⟨i, hi⟩))
  have hiff : ∀ x : Fin w → Bool,
      y = Function.update x ⟨i, hi⟩ (!(x ⟨i, hi⟩)) ↔ x = y' := fun x => by
    constructor
    · intro h
      funext j
      by_cases hj : j = ⟨i, hi⟩
      · subst hj
        have h0 := congrFun h ⟨i, hi⟩
        rw [Function.update_self] at h0
        simp only [y', Function.update_self, h0, Bool.not_not]
      · have h0 := congrFun h j
        rw [Function.update_of_ne hj] at h0
        simp only [y', Function.update_of_ne hj, h0]
    · rintro rfl
      funext j
      by_cases hj : j = ⟨i, hi⟩
      · subst hj
        simp [y']
      · simp [y', Function.update_of_ne hj]
  rw [Finset.sum_eq_single y']
  · simp [hiff y']; rfl
  · intro x _ hx
    simp [hiff x, hx]
  · intro h; exact (h (Finset.mem_univ y')).elim

/-! ### PRS state generator `kretschmerPRSGen` -/

private def prsOracleWires (lam : ℕ) : List ℕ :=
  [lam + 1, lam + 2] ++ (List.range lam).map (· + (lam + 3)) ++ [lam] ++ List.range lam

private def prsKeyNots (k : List Bool) : List QUnitaryOp :=
  (List.range k.length).flatMap fun i =>
    if k.getD i false then [Sum.inl (false, false, i + k.length + 3, [])] else []

private def prsOps (k : List Bool) : List QUnitaryOp :=
  let lam := k.length
  [Sum.inl (false, false, lam + 1, []), Sum.inl (false, false, lam + 2, [])] ++
    prsKeyNots k ++
    [Sum.inr (prsOracleWires lam)] ++
    [Sum.inl (false, false, lam, []), Sum.inl (false, false, lam + 1, []),
      Sum.inl (false, false, lam + 2, [])] ++
    prsKeyNots k

private theorem computableInPolyTime_notOp {γ : Type} {encIn : γ ↪ List Bool}
    {tgt : γ → ℕ} (htgt : ComputableInPolyTime tgt encIn encUnary) :
    ComputableInPolyTime (fun a => (Sum.inl (false, false, tgt a, []) : QUnitaryOp))
      encIn encQUnitaryOp := by
  have hcode : ComputableInPolyTime (fun a => ((false, false, tgt a, []) : PhaseGateCode))
      encIn encPhaseGateCode := by
    have h1 : ComputableInPolyTime (fun a => (false, false, tgt a, ([] : List ℕ)))
        encIn (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
      fun_prop
    exact h1.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.sumInl encPhaseGateCode (encList encUnary)).comp hcode

private theorem computableInPolyTime_prsKeyNots :
    ComputableInPolyTime prsKeyNots encBits (encList encQUnitaryOp) := by
  unfold prsKeyNots
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hget : ComputableInPolyTime
      (fun p : List Bool × ℕ => decide (p.1.getD p.2 false = true))
      (encPair encBits encUnary) encBool :=
    (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _) false).of_enc_eq fun p => by
      cases p.1.getD p.2 false <;> rfl
  have hnot : ComputableInPolyTime
      (fun p : List Bool × ℕ => [Sum.inl (false, false, p.2 + p.1.length + 3, [])])
      (encPair encBits encUnary) (encList encQUnitaryOp) := by
    have htgt : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 + p.1.length + 3)
        (encPair encBits encUnary) encUnary := by fun_prop
    have hop := computableInPolyTime_notOp htgt
    exact (ComputableInPolyTime.cons encQUnitaryOp).comp (hop.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite_decide hget hnot (ComputableInPolyTime.const [])

/-- Uniform QPT pure-state generator preparing `|Ψ_{λ, k}⟩` cleanly on the first `λ` qubits with
`λ + 3` clean zero ancillas relative to `kretschmerOracle C Ψ`. -/
def kretschmerPRSGen : QPTStateGenerator where
  width lam := 2 * lam + 3
  outQubits := id
  ops := prsOps
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_outQubits := ComputableInPolyTime.id'
  computableInPolyTime_ops := by
    unfold prsOps
    dsimp only
    have hlen : ComputableInPolyTime (fun k : List Bool => k.length) encBits encUnary := by fun_prop
    have hn0 := computableInPolyTime_notOp (tgt := fun k : List Bool => k.length) hlen
    have hn1 := computableInPolyTime_notOp (tgt := fun k : List Bool => k.length + 1) (by fun_prop)
    have hn2 := computableInPolyTime_notOp (tgt := fun k : List Bool => k.length + 2) (by fun_prop)
    have hpre : ComputableInPolyTime
        (fun k : List Bool =>
          [Sum.inl (false, false, k.length + 1, []), Sum.inl (false, false, k.length + 2, [])])
        encBits (encList encQUnitaryOp) := by
      have h2 := (ComputableInPolyTime.cons encQUnitaryOp).comp
        (hn2.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.cons encQUnitaryOp).comp (hn1.prod h2)
    have hpost : ComputableInPolyTime
        (fun k : List Bool =>
          [Sum.inl (false, false, k.length, []), Sum.inl (false, false, k.length + 1, []),
            Sum.inl (false, false, k.length + 2, [])])
        encBits (encList encQUnitaryOp) := by
      have h2 := (ComputableInPolyTime.cons encQUnitaryOp).comp
        (hn2.prod (ComputableInPolyTime.const []))
      have h1 := (ComputableInPolyTime.cons encQUnitaryOp).comp (hn1.prod h2)
      exact (ComputableInPolyTime.cons encQUnitaryOp).comp (hn0.prod h1)
    have hwires : ComputableInPolyTime (fun k : List Bool => prsOracleWires k.length)
        encBits (encList encUnary) := by
      unfold prsOracleWires
      have hmap : ComputableInPolyTime
          (fun k : List Bool => (List.range k.length).map (· + (k.length + 3)))
          encBits (encList encUnary) :=
        ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) (by fun_prop)
      have h12 : ComputableInPolyTime (fun k : List Bool => [k.length + 1, k.length + 2])
          encBits (encList encUnary) := by fun_prop
      have h0 : ComputableInPolyTime (fun k : List Bool => [k.length])
          encBits (encList encUnary) := by fun_prop
      have hr : ComputableInPolyTime (fun k : List Bool => List.range k.length)
          encBits (encList encUnary) := ComputableInPolyTime.range.comp hlen
      have ha1 := (ComputableInPolyTime.listAppend encUnary).comp (h12.prod hmap)
      have ha2 := (ComputableInPolyTime.listAppend encUnary).comp (ha1.prod h0)
      exact (ComputableInPolyTime.listAppend encUnary).comp (ha2.prod hr)
    have hor : ComputableInPolyTime
        (fun k : List Bool => [Sum.inr (prsOracleWires k.length)])
        encBits (encList encQUnitaryOp) := by
      have hinr := (ComputableInPolyTime.sumInr encPhaseGateCode (encList encUnary)).comp hwires
      exact (ComputableInPolyTime.cons encQUnitaryOp).comp
        (hinr.prod (ComputableInPolyTime.const []))
    have h1 := (ComputableInPolyTime.listAppend encQUnitaryOp).comp
      (hpre.prod computableInPolyTime_prsKeyNots)
    have h2 := (ComputableInPolyTime.listAppend encQUnitaryOp).comp (h1.prod hor)
    have h3 := (ComputableInPolyTime.listAppend encQUnitaryOp).comp (h2.prod hpost)
    exact (ComputableInPolyTime.listAppend encQUnitaryOp).comp
      (h3.prod computableInPolyTime_prsKeyNots)
  outQubits_le_width lam := by dsimp; omega

/-- `kretschmerPRSGen` outputs `λ` qubits on key length `λ`. -/
theorem kretschmerPRSGen_outQubits : kretschmerPRSGen.outQubits = id := by
  rfl

private theorem length_prsOracleWires (lam : ℕ) : (prsOracleWires lam).length = 2 * lam + 3 := by
  simp [prsOracleWires]
  omega

private theorem nodup_prsOracleWires (lam : ℕ) : (prsOracleWires lam).Nodup := by
  unfold prsOracleWires
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨by simp, (List.nodup_range).map fun a b h => by omega, ?_⟩,
    by simp, ?_⟩, List.nodup_range, ?_⟩
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [List.mem_map, List.mem_range] at hb
    rcases hb with ⟨i, _, rfl⟩
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with (rfl | rfl) | ⟨i, _, rfl⟩ <;> omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at ha
    simp only [List.mem_range] at hb
    rcases ha with ((rfl | rfl) | ⟨i, _, rfl⟩) | rfl <;> omega

private theorem lt_prsOracleWires (lam : ℕ) :
    ∀ i ∈ prsOracleWires lam, i < 2 * lam + 3 := by
  intro i hi
  simp only [prsOracleWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hi
  rcases hi with (((rfl | rfl) | ⟨j, hj, rfl⟩) | rfl) | hj <;> omega

private theorem getElem_prsOracleWires (lam : ℕ) {i : ℕ} (hi : i < (prsOracleWires lam).length) :
    (prsOracleWires lam)[i] =
      if i = 0 then lam + 1
      else if i = 1 then lam + 2
      else if i < lam + 2 then (i - 2) + (lam + 3)
      else if i = lam + 2 then lam
      else i - (lam + 3) := by
  have hlen : (prsOracleWires lam).length = 2 * lam + 3 := length_prsOracleWires lam
  have hi' : i < 2 * lam + 3 := hlen ▸ hi
  unfold prsOracleWires at hi ⊢
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h1 : i = 1
    · subst h1; simp
    · by_cases h2 : i < lam + 2
      · simp only [h0, h1, h2, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp
      · by_cases h3 : i = lam + 2
        · subst h3
          simp only [h0, h1, h2, ↓reduceIte]
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by simp)]
          simp
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp [show lam + 2 + 1 = lam + 3 by omega]

private theorem evalUnitaryOps_prsKeyNots (O : QuantumOracle) {lam : ℕ} (k : Fin lam → Bool)
    (v : Qubits (2 * lam + 3)) (y : Fin (2 * lam + 3) → Bool) :
    (evalUnitaryOps O (2 * lam + 3) (prsKeyNots (List.ofFn k)) v).ofLp y =
      v.ofLp fun j =>
        if h : lam + 3 ≤ j.val then xor (y j) (k ⟨j.val - (lam + 3), by omega⟩) else y j := by
  unfold prsKeyNots
  rw [List.length_ofFn]
  have hgen : ∀ r ≤ lam, ∀ u : Qubits (2 * lam + 3), ∀ z : Fin (2 * lam + 3) → Bool,
      (evalUnitaryOps O (2 * lam + 3)
        ((List.range r).flatMap fun i =>
          if (List.ofFn k).getD i false then [Sum.inl (false, false, i + lam + 3, [])] else [])
        u).ofLp z =
      u.ofLp fun j =>
        if h : lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r then
          xor (z j) (k ⟨j.val - (lam + 3), by omega⟩)
        else z j := by
    intro r hr
    induction r with
    | zero =>
      intro u z
      simp only [List.range_zero, List.flatMap_nil, evalUnitaryOps_nil]
      refine congrArg u.ofLp (funext fun j => ?_)
      simp
    | succ r ih =>
      intro u z
      rw [List.range_succ, List.flatMap_append, evalUnitaryOps_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      have hget : (List.ofFn k).getD r false = k ⟨r, hr⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [hget]
      cases hk : k ⟨r, hr⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, evalUnitaryOps_nil, ih (Nat.le_of_succ_le hr)]
        refine congrArg u.ofLp (funext fun j => ?_)
        by_cases hj : lam + 3 ≤ j.val ∧ j.val - (lam + 3) = r
        · have h2 : lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r + 1 := by omega
          have hfin : (⟨j.val - (lam + 3), by omega⟩ : Fin lam) = ⟨r, hr⟩ := Fin.ext hj.2
          simp [h2, hfin, hk]
        · have hiff : (lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r) ↔
              (lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r + 1) := by omega
          simp only [hiff]
      · simp only [↓reduceIte, evalUnitaryOps_cons, evalUnitaryOps_nil, applyUnitaryOp_inl]
        rw [applyPhaseGate_not_ofLp (by omega : r + lam + 3 < 2 * lam + 3),
          ih (Nat.le_of_succ_le hr)]
        refine congrArg u.ofLp (funext fun j => ?_)
        by_cases hj : j = ⟨r + lam + 3, by omega⟩
        · subst hj
          have h2 : lam + 3 ≤ r + lam + 3 ∧ r + lam + 3 - (lam + 3) < r + 1 := by omega
          simp [h2, hk]
        · have hne : j.val ≠ r + lam + 3 := fun h => hj (Fin.ext h)
          have hiff : (lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r) ↔
              (lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r + 1) := by omega
          rw [Function.update_of_ne hj]
          by_cases hc : lam + 3 ≤ j.val ∧ j.val - (lam + 3) < r
          · simp only [hc, hiff.mp hc]
          · simp only [hc, mt hiff.mpr hc, ↓reduceDIte]
  rw [hgen lam le_rfl v y]
  refine congrArg v.ofLp (funext fun j => ?_)
  by_cases h1 : lam + 3 ≤ j.val
  · have h2 : j.val - (lam + 3) < lam := by omega
    simp [h1, h2]
  · simp [h1]

/-- For every unit-norm state family `Ψ` and classical oracle `C`, `kretschmerPRSGen` cleanly
prepares the `λ`-qubit state `Ψ ⟨λ, k⟩`. -/
theorem prepares_kretschmerPRSGen (C : List Bool → Bool) (Ψ : StateSpace)
    (hΨ : ∀ p : StateIdx, ‖Ψ p‖ = 1) :
    kretschmerPRSGen.Prepares (kretschmerOracle C Ψ) fun lam k =>
      castQubits (congrFun kretschmerPRSGen_outQubits lam).symm (Ψ ⟨lam, k⟩) := by
  rw [QPTStateGenerator.prepares_iff]
  intro lam k
  let O := kretschmerOracle C Ψ
  let m := 2 * lam + 3
  have hm : 2 * lam + 3 = m := rfl
  rw [QPTStateGenerator.runKey_eq]
  change evalUnitaryOps O m (prsOps (List.ofFn k)) (ket fun _ => false) =
    embedState (blockEmb 0 (by omega : 0 + lam ≤ m)) (fun _ => false)
      (castQubits (rfl : lam = lam) (Ψ ⟨lam, k⟩))
  rw [castQubits_refl]
  unfold prsOps
  rw [List.length_ofFn, evalUnitaryOps_append, evalUnitaryOps_append, evalUnitaryOps_append,
    evalUnitaryOps_append]
  -- Step 1: prepare basis state `b₀` before oracle call.
  let b₀ : Fin m → Bool := fun j =>
    if j.val = lam + 1 ∨ j.val = lam + 2 then true
    else if h : lam + 3 ≤ j.val then k ⟨j.val - (lam + 3), by omega⟩
    else false
  have hpre : evalUnitaryOps O m (prsKeyNots (List.ofFn k))
      (evalUnitaryOps O m
        [Sum.inl (false, false, lam + 1, []), Sum.inl (false, false, lam + 2, [])]
        (ket fun _ => false)) = ket b₀ := by
    ext y
    rw [evalUnitaryOps_prsKeyNots]
    simp only [evalUnitaryOps_cons, evalUnitaryOps_nil, applyUnitaryOp_inl]
    rw [applyPhaseGate_not_ofLp (by omega : lam + 2 < m),
      applyPhaseGate_not_ofLp (by omega : lam + 1 < m), ket_apply, ket_apply]
    have hiff : Function.update
          (Function.update
            (fun j : Fin m =>
              if h : lam + 3 ≤ j.val then xor (y j) (k ⟨j.val - (lam + 3), by omega⟩) else y j)
            ⟨lam + 2, by omega⟩
            (!(if h : lam + 3 ≤ lam + 2 then
                xor (y ⟨lam + 2, by omega⟩) (k ⟨lam + 2 - (lam + 3), by omega⟩)
              else y ⟨lam + 2, by omega⟩)))
          ⟨lam + 1, by omega⟩
          (!(Function.update
            (fun j : Fin m =>
              if h : lam + 3 ≤ j.val then xor (y j) (k ⟨j.val - (lam + 3), by omega⟩) else y j)
            ⟨lam + 2, by omega⟩
            (!(if h : lam + 3 ≤ lam + 2 then
                xor (y ⟨lam + 2, by omega⟩) (k ⟨lam + 2 - (lam + 3), by omega⟩)
              else y ⟨lam + 2, by omega⟩))
            ⟨lam + 1, by omega⟩)) = (fun _ => false) ↔ y = b₀ := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun j => ?_
      by_cases h1 : j = ⟨lam + 1, by omega⟩
      · subst h1
        have hlt : ¬ lam + 3 ≤ lam + 1 := by omega
        simp [b₀, hlt]
      · by_cases h2 : j = ⟨lam + 2, by omega⟩
        · subst h2
          have hlt : ¬ lam + 3 ≤ lam + 2 := by omega
          simp [b₀, hlt]
        · have hne1 : j.val ≠ lam + 1 := fun h => h1 (Fin.ext h)
          have hne2 : j.val ≠ lam + 2 := fun h => h2 (Fin.ext h)
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          by_cases h3 : lam + 3 ≤ j.val
          · simp only [b₀, hne1, hne2, or_self, ↓reduceIte, h3, ↓reduceDIte]
            cases y j <;> cases k ⟨j.val - (lam + 3), by omega⟩ <;> simp
          · simp [b₀, hne1, hne2, h3]
    exact if_congr hiff rfl rfl
  rw [hpre]
  -- Step 2: evaluate the oracle call on `prsOracleWires lam`.
  have hnd := nodup_prsOracleWires lam
  have hlt := lt_prsOracleWires lam
  have hlen := length_prsOracleWires lam
  let emb : Fin (prsOracleWires lam).length ↪ Fin m := wiresEmb (prsOracleWires lam) hnd hlt
  let embM : Fin m ↪ Fin m :=
    ⟨fun i => emb (Fin.cast hlen.symm i), fun a b h => by
      have := emb.injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  have hembM_surj : Function.Surjective embM :=
    Finite.injective_iff_surjective.mp embM.injective
  have hembM_val : ∀ i : Fin m, (embM i).val =
      if i.val = 0 then lam + 1
      else if i.val = 1 then lam + 2
      else if i.val < lam + 2 then (i.val - 2) + (lam + 3)
      else if i.val = lam + 2 then lam
      else i.val - (lam + 3) := fun i => by
    change (wiresEmb (prsOracleWires lam) hnd hlt (Fin.cast hlen.symm i)).val = _
    rw [wiresEmb_apply]
    exact getElem_prsOracleWires lam (Fin.cast hlen.symm i).isLt
  have hb₀_comp : b₀ ∘ embM = mkStateBitstring hm k (fun _ => false) := by
    funext i
    rw [Function.comp_apply, mkStateBitstring_apply]
    dsimp only [b₀]
    by_cases h0 : i.val = 0
    · have hv : (embM i).val = lam + 1 := by rw [hembM_val i]; simp [h0]
      simp [h0, hv]
    · by_cases h1 : i.val = 1
      · have hv : (embM i).val = lam + 2 := by rw [hembM_val i]; simp [h1]
        simp [h1, hv]
      · by_cases h2 : i.val < lam + 2
        · have hv : (embM i).val = (i.val - 2) + (lam + 3) := by
            rw [hembM_val i]; simp [h0, h1, h2]
          have hge : lam + 3 ≤ (embM i).val := by omega
          have hne : ¬ ((embM i).val = lam + 1 ∨ (embM i).val = lam + 2) := by omega
          simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, hne, hge]
          congr 1; ext; dsimp; omega
        · by_cases h3 : i.val = lam + 2
          · have hv : (embM i).val = lam := by rw [hembM_val i]; simp [h3]
            have hne : ¬ ((embM i).val = lam + 1 ∨ (embM i).val = lam + 2) := by omega
            have hlt3 : ¬ lam + 3 ≤ (embM i).val := by omega
            simp [h3, hne, hlt3]
          · have hv : (embM i).val = i.val - (lam + 3) := by
              rw [hembM_val i]; simp [h0, h1, h2, h3]
            have hne : ¬ ((embM i).val = lam + 1 ∨ (embM i).val = lam + 2) := by omega
            have hlt3 : ¬ lam + 3 ≤ (embM i).val := by omega
            simp [h0, h1, h2, hne, hlt3]
  have horacle_ofLp : ∀ y : Fin m → Bool,
      (applyUnitaryOp O m (Sum.inr (prsOracleWires lam)) (ket b₀)).ofLp y =
        (unitaryEquiv (O m) (ket (b₀ ∘ embM))).ofLp (y ∘ embM) := fun y => by
    rw [applyUnitaryOp_inr, applyOracle_eq_of_nodup_lt O hnd hlt]
    simp only [PlacedGate.eval, PlacedGate.matrix, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single b₀, Finset.sum_eq_single (b₀ ∘ embM)]
    · rw [ket_apply, ket_apply, ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one, place_apply]
      have hall : ∀ j : Fin m, (¬∃ i, emb i = j) → y j = b₀ j := fun j hj => by
        obtain ⟨i, hi⟩ := hembM_surj j
        exact (hj ⟨Fin.cast hlen.symm i, hi⟩).elim
      rw [ite_eq_left hall]
      have hcast_mat : ∀ {n : ℕ} (hn : n = m) (e : Fin n ↪ Fin m)
          (he : ∀ i : Fin m, e (Fin.cast hn.symm i) = embM i),
          (O n : Matrix _ _ ℂ) (y ∘ e) (b₀ ∘ e) = (O m : Matrix _ _ ℂ) (y ∘ embM) (b₀ ∘ embM) := by
        intro n hn e he
        subst hn
        have he' : e = embM := by ext i; exact congrArg Fin.val (he i)
        rw [he']
      exact hcast_mat hlen emb (fun _ => rfl)
    · intro x _ hx; rw [ket_apply, ite_eq_right hx, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; rw [ket_apply, ite_eq_right hx, mul_zero]
    · intro h; exact (h (Finset.mem_univ b₀)).elim
  -- Step 3: uncompute ancillas `lam, lam+1, lam+2` and `prsKeyNots`.
  ext y
  rw [evalUnitaryOps_prsKeyNots]
  simp only [evalUnitaryOps_cons, evalUnitaryOps_nil, applyUnitaryOp_inl]
  rw [applyPhaseGate_not_ofLp (by omega : lam + 2 < m),
    applyPhaseGate_not_ofLp (by omega : lam + 1 < m),
    applyPhaseGate_not_ofLp (by omega : lam < m),
    horacle_ofLp, hb₀_comp, kretschmerOracle_ket_state_zero C Ψ hm k (hΨ ⟨lam, k⟩)]
  let y1 : Fin m → Bool := fun j =>
    if h : lam + 3 ≤ j.val then xor (y j) (k ⟨j.val - (lam + 3), by omega⟩) else y j
  let y2 : Fin m → Bool := Function.update y1 ⟨lam + 2, by omega⟩ (!(y1 ⟨lam + 2, by omega⟩))
  let y3 : Fin m → Bool := Function.update y2 ⟨lam + 1, by omega⟩ (!(y2 ⟨lam + 1, by omega⟩))
  let y4 : Fin m → Bool := Function.update y3 ⟨lam, by omega⟩ (!(y3 ⟨lam, by omega⟩))
  have hy4_lt : ∀ j : Fin m, j.val < lam → y4 j = y j := fun j hj => by
    have h1 : j ≠ ⟨lam, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : j ≠ ⟨lam + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : j ≠ ⟨lam + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h4 : ¬ lam + 3 ≤ j.val := by omega
    simp [y4, y3, y2, y1, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, h4]
  have hy4_lam : y4 ⟨lam, by omega⟩ = !(y ⟨lam, by omega⟩) := by
    have h4 : ¬ lam + 3 ≤ lam := by omega
    simp [y4, y3, y2, y1, h4]
  have hy4_lam1 : y4 ⟨lam + 1, by omega⟩ = !(y ⟨lam + 1, by omega⟩) := by
    have h4 : ¬ lam + 3 ≤ lam + 1 := by omega
    simp [y4, y3, y2, y1, h4]
  have hy4_lam2 : y4 ⟨lam + 2, by omega⟩ = !(y ⟨lam + 2, by omega⟩) := by
    have h4 : ¬ lam + 3 ≤ lam + 2 := by omega
    simp [y4, y3, y2, y1, h4]
  have hy4_ge : ∀ (j : Fin m) (_hj : lam + 3 ≤ j.val),
      y4 j = xor (y j) (k ⟨j.val - (lam + 3), by omega⟩) := fun j hj => by
    have h1 : j ≠ ⟨lam, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have h2 : j ≠ ⟨lam + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : j ≠ ⟨lam + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [y4, y3, y2, y1, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, hj]
  have hcomp0 : (y4 ∘ embM) ⟨0, by omega⟩ = !(y ⟨lam + 1, by omega⟩) := by
    rw [Function.comp_apply]
    have he : embM ⟨0, by omega⟩ = ⟨lam + 1, by omega⟩ := Fin.ext (by simp [hembM_val])
    rw [he, hy4_lam1]
  have hcomp1 : (y4 ∘ embM) ⟨1, by omega⟩ = !(y ⟨lam + 2, by omega⟩) := by
    rw [Function.comp_apply]
    have he : embM ⟨1, by omega⟩ = ⟨lam + 2, by omega⟩ := Fin.ext (by rw [hembM_val]; rfl)
    rw [he, hy4_lam2]
  have hkey_iff : stateKeyBits hm (y4 ∘ embM) = k ↔
      ∀ i : Fin lam, y ⟨i.val + (lam + 3), by omega⟩ = false := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [stateKeyBits_apply, Function.comp_apply]
    have he : embM ⟨i.val + 2, by omega⟩ = ⟨i.val + (lam + 3), by omega⟩ := by
      ext; rw [hembM_val]; simp [show i.val + 2 ≠ 1 by omega, show i.val + 2 < lam + 2 by omega]
    rw [he, hy4_ge _ (by dsimp; omega)]
    have hfin : (⟨i.val + (lam + 3) - (lam + 3), by omega⟩ : Fin lam) = i := by
      ext; dsimp; omega
    rw [hfin]
    cases y ⟨i.val + (lam + 3), by omega⟩ <;> cases k i <;> simp
  have htgt0 : stateTargetBits hm (y4 ∘ embM) 0 = !(y ⟨lam, by omega⟩) := by
    rw [stateTargetBits_apply, Function.comp_apply]
    have he : embM ⟨(0 : Fin (lam + 1)).val + lam + 2, by omega⟩ = ⟨lam, by omega⟩ := by
      ext; rw [hembM_val]; simp [show lam + 2 ≠ 1 by omega]
    rw [he, hy4_lam]
  have hcond_iff :
      ((y4 ∘ embM) ⟨0, by omega⟩ = true ∧ (y4 ∘ embM) ⟨1, by omega⟩ = true ∧
        stateKeyBits hm (y4 ∘ embM) = k ∧ stateTargetBits hm (y4 ∘ embM) 0 = true) ↔
      AgreeOff (blockEmb 0 (by omega : 0 + lam ≤ m)) y (fun _ => false) := by
    rw [hcomp0, hcomp1, hkey_iff, htgt0]
    constructor
    · rintro ⟨h0, h1, hkeys, ht0⟩ j hj
      have hjge : lam ≤ j.val := by
        by_contra hltj
        push Not at hltj
        exact hj ⟨j.val, hltj⟩ (Fin.ext (by simp [blockEmb]))
      by_cases hA : j.val = lam
      · have hj' : j = ⟨lam, by omega⟩ := Fin.ext hA
        rw [hj']; cases hy : y ⟨lam, by omega⟩ <;> simp [hy] at ht0 ⊢
      · by_cases hB : j.val = lam + 1
        · have hj' : j = ⟨lam + 1, by omega⟩ := Fin.ext hB
          rw [hj']; cases hy : y ⟨lam + 1, by omega⟩ <;> simp [hy] at h0 ⊢
        · by_cases hC : j.val = lam + 2
          · have hj' : j = ⟨lam + 2, by omega⟩ := Fin.ext hC
            rw [hj']; cases hy : y ⟨lam + 2, by omega⟩ <;> simp [hy] at h1 ⊢
          · have hfin : j = ⟨(j.val - (lam + 3)) + (lam + 3), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; exact hkeys ⟨j.val - (lam + 3), by omega⟩
    · intro hagree
      have hoff : ∀ w : ℕ, (hw : w < m) → lam ≤ w → y ⟨w, hw⟩ = false := fun w hw hge =>
        hagree ⟨w, hw⟩ fun i hi => by
          have := congrArg Fin.val hi; simp [blockEmb] at this; omega
      refine ⟨by simp [hoff (lam + 1) (by omega) (by omega)],
        by simp [hoff (lam + 2) (by omega) (by omega)],
        fun i => hoff (i.val + (lam + 3)) (by omega) (by omega),
        by simp [hoff lam (by omega) le_rfl]⟩
  rw [embedState_apply]
  change (if (y4 ∘ embM) ⟨0, by omega⟩ = true ∧ (y4 ∘ embM) ⟨1, by omega⟩ = true ∧
      stateKeyBits hm (y4 ∘ embM) = k ∧ stateTargetBits hm (y4 ∘ embM) 0 = true then
      (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm (y4 ∘ embM) i.succ
    else 0) = _
  refine if_congr hcond_iff ?_ rfl
  refine congrArg (Ψ ⟨lam, k⟩).ofLp (funext fun i => ?_)
  have hi : i.val < lam := i.isLt
  have his : i.succ.val = i.val + 1 := rfl
  rw [stateTargetBits_apply, Function.comp_apply]
  have he : embM ⟨i.succ.val + lam + 2, by omega⟩ = ⟨i.val, by omega⟩ := by
    ext
    rw [hembM_val]
    dsimp only
    simp only [show i.succ.val + lam + 2 ≠ 0 by omega,
      show i.succ.val + lam + 2 ≠ 1 by omega,
      show ¬ (i.succ.val + lam + 2 < lam + 2) by omega,
      show i.succ.val + lam + 2 ≠ lam + 2 by omega, ↓reduceIte]
    omega
  rw [he, hy4_lt _ hi]
  rfl

/-! ### BBBV single-key query-weight bound -/

private noncomputable def keyProj (W : ℕ) (ws : List ℕ) (lam : ℕ) (k : Fin lam → Bool)
    (v : Qubits W) : Qubits W :=
  if h : ws.Nodup ∧ (∀ i ∈ ws, i < W) ∧ ws.length = 2 * lam + 3 then
    let A := wiresEmb ws h.1 h.2.1
    have hlam : 2 * lam + 3 = ws.length := h.2.2.symm
    WithLp.toLp 2 fun y =>
      if (y ∘ A) ⟨0, by omega⟩ = true ∧ (y ∘ A) ⟨1, by omega⟩ = true ∧
          stateKeyBits hlam (y ∘ A) = k then v.ofLp y else 0
  else 0

private theorem sum_norm_sq_keyProj_le (W : ℕ) (ws : List ℕ) (lam : ℕ) (v : Qubits W) :
    ∑ k : Fin lam → Bool, ‖keyProj W ws lam k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  by_cases h : ws.Nodup ∧ (∀ i ∈ ws, i < W) ∧ ws.length = 2 * lam + 3
  · set A := wiresEmb ws h.1 h.2.1
    have hlam : 2 * lam + 3 = ws.length := h.2.2.symm
    simp_rw [keyProj, dite_eq_left h, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : (y ∘ A) ⟨0, by omega⟩ = true ∧ (y ∘ A) ⟨1, by omega⟩ = true
    · rw [Finset.sum_eq_single (stateKeyBits hlam (y ∘ A))]
      · rw [ite_eq_left ⟨hy.1, hy.2, rfl⟩]
      · intro k _ hk
        rw [ite_eq_right (fun hc => hk hc.2.2.symm), norm_zero, zero_pow two_ne_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right (fun hc => hy ⟨hc.1, hc.2.1⟩), norm_zero, zero_pow two_ne_zero]]
      exact sq_nonneg _
  · simp_rw [keyProj, dite_eq_right h]
    simp

private theorem norm_applyOracle_update_sub_le (C : List Bool → Bool) {Ψ₁ Ψ₂ : StateSpace}
    {lam : ℕ} {k : Fin lam → Bool} (hagree : ∀ p : StateIdx, p ≠ ⟨lam, k⟩ → Ψ₁ p = Ψ₂ p)
    (W : ℕ) (ws : List ℕ) (v : Qubits W) :
    ‖applyOracle (kretschmerOracle C Ψ₁) W ws v - applyOracle (kretschmerOracle C Ψ₂) W ws v‖ ≤
      2 * ‖keyProj W ws lam k v‖ := by
  by_cases hvalid : ws.Nodup ∧ ∀ i ∈ ws, i < W
  · by_cases hlen : ws.length = 2 * lam + 3
    · have hcond : ws.Nodup ∧ (∀ i ∈ ws, i < W) ∧ ws.length = 2 * lam + 3 :=
        ⟨hvalid.1, hvalid.2, hlen⟩
      have hlam : 2 * lam + 3 = ws.length := hlen.symm
      have h3 : 3 ≤ ws.length := by omega
      have hodd : ws.length % 2 = 1 := by omega
      rw [applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2,
        applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2]
      set A : Fin ws.length ↪ Fin W := wiresEmb ws hvalid.1 hvalid.2
      let slice : ({j // ¬∃ i, A i = j} → Bool) → Qubits ws.length := fun r =>
        WithLp.toLp 2 fun b => v.ofLp ((splitEquiv A).symm (b, r))
      have hplace_eval : ∀ (O : QuantumOracle) (b : Fin ws.length → Bool)
          (r : {j // ¬∃ i, A i = j} → Bool),
          ((PlacedGate.mk ws.length (O ws.length) A).eval v).ofLp
              ((splitEquiv A).symm (b, r)) =
            (unitaryEquiv (O ws.length) (slice r)).ofLp b := fun O b r => by
        simp only [PlacedGate.eval, PlacedGate.matrix, unitaryEquiv_apply, Matrix.mulVec,
          dotProduct]
        rw [← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type]
        have hrow : ∀ p : (Fin ws.length → Bool) × ({j // ¬∃ i, A i = j} → Bool),
            (place A (O ws.length) : Matrix _ _ ℂ)
                ((splitEquiv A).symm (b, r)) ((splitEquiv A).symm p) =
              if p.2 = r then (O ws.length : Matrix _ _ ℂ) b p.1 else 0 := fun p => by
          rw [place_apply]
          have hcomp1 : ((splitEquiv A).symm (b, r)) ∘ A = b := by
            funext i; exact splitEquiv_symm_apply_wire A b r i
          have hcomp2 : ((splitEquiv A).symm p) ∘ A = p.1 := by
            funext i; exact splitEquiv_symm_apply_wire A p.1 p.2 i
          have hiff : (∀ j, (¬∃ i, A i = j) →
              (splitEquiv A).symm (b, r) j = (splitEquiv A).symm p j) ↔ p.2 = r := by
            constructor
            · intro h; funext ⟨j, hj⟩
              have hj' := h j hj
              rw [splitEquiv_symm_apply_of_not A b r j hj,
                splitEquiv_symm_apply_of_not A p.1 p.2 j hj] at hj'
              exact hj'.symm
            · intro h j hj
              rw [splitEquiv_symm_apply_of_not A b r j hj,
                splitEquiv_symm_apply_of_not A p.1 p.2 j hj, h]
          rw [hcomp1, hcomp2]
          by_cases hp : p.2 = r
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (hiff.mp h)), ite_eq_right hp]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [hrow (b', r)]; simp [slice]
        · intro r' _ hr'; rw [hrow (b', r')]; simp [hr']
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      have hgate_diff : ∀ u : Qubits ws.length,
          ‖unitaryEquiv (kretschmerOracle C Ψ₁ ws.length) u -
              unitaryEquiv (kretschmerOracle C Ψ₂ ws.length) u‖ ^ 2 ≤
            4 * ‖stateSlice hlam k u‖ ^ 2 := fun u => by
        rw [unitaryEquiv_kretschmerOracle, unitaryEquiv_kretschmerOracle, EuclideanSpace.norm_sq_eq]
        have hzero_off : ∀ z : Fin ws.length → Bool,
            ¬ (z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true) →
            ‖(kretschmerOracleFun C Ψ₁ ws.length u -
                kretschmerOracleFun C Ψ₂ ws.length u).ofLp z‖ ^ 2 = 0 := fun z hnot => by
          simp only [WithLp.ofLp_sub, Pi.sub_apply,
            kretschmerOracleFun_ofLp_of_ge_three C _ h3]
          by_cases hz0 : z ⟨0, by omega⟩ = false
          · simp [hz0]
          · have hz0t : z ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false hz0
            have hz1 : z ⟨1, by omega⟩ = false := by
              by_contra h1
              exact hnot ⟨hz0t, Bool.eq_true_of_not_eq_false h1⟩
            simp [hz0, hz1]
        have honly : ∑ z : Fin ws.length → Bool,
              ‖(kretschmerOracleFun C Ψ₁ ws.length u -
                  kretschmerOracleFun C Ψ₂ ws.length u).ofLp z‖ ^ 2 =
            ∑ z : Fin ws.length → Bool,
              if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then
                ‖(kretschmerOracleFun C Ψ₁ ws.length u -
                    kretschmerOracleFun C Ψ₂ ws.length u).ofLp z‖ ^ 2
              else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs with h
          · rfl
          · exact hzero_off z h
        rw [honly, sum_stateBlock_norm_sq hlam]
        have hsum_k : ∑ k' : Fin lam → Bool,
              ‖stateSlice hlam k' (kretschmerOracleFun C Ψ₁ ws.length u -
                  kretschmerOracleFun C Ψ₂ ws.length u)‖ ^ 2 =
            ‖swapReflection (Ψ₁ ⟨lam, k⟩) (stateSlice hlam k u) -
              swapReflection (Ψ₂ ⟨lam, k⟩) (stateSlice hlam k u)‖ ^ 2 := by
          rw [Finset.sum_eq_single k]
          · rw [map_sub, stateSlice_kretschmerOracleFun C Ψ₁ hlam k u,
              stateSlice_kretschmerOracleFun C Ψ₂ hlam k u]
          · intro k' _ hk'
            rw [map_sub, stateSlice_kretschmerOracleFun C Ψ₁ hlam k' u,
              stateSlice_kretschmerOracleFun C Ψ₂ hlam k' u]
            have hne : (⟨lam, k'⟩ : StateIdx) ≠ ⟨lam, k⟩ := fun h =>
              hk' (eq_of_heq (Sigma.mk.inj h).2)
            rw [hagree _ hne, sub_self, norm_zero, sq, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k)).elim
        rw [hsum_k]
        have htri : ‖swapReflection (Ψ₁ ⟨lam, k⟩) (stateSlice hlam k u) -
              swapReflection (Ψ₂ ⟨lam, k⟩) (stateSlice hlam k u)‖ ≤
            2 * ‖stateSlice hlam k u‖ := by
          calc _ ≤ ‖swapReflection (Ψ₁ ⟨lam, k⟩) (stateSlice hlam k u)‖ +
                  ‖swapReflection (Ψ₂ ⟨lam, k⟩) (stateSlice hlam k u)‖ := norm_sub_le _ _
            _ = ‖stateSlice hlam k u‖ + ‖stateSlice hlam k u‖ := by
                rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
            _ = 2 * ‖stateSlice hlam k u‖ := by ring
        nlinarith [norm_nonneg (swapReflection (Ψ₁ ⟨lam, k⟩) (stateSlice hlam k u) -
            swapReflection (Ψ₂ ⟨lam, k⟩) (stateSlice hlam k u)),
          norm_nonneg (stateSlice hlam k u)]
      have hproj_sq : ∑ r : {j // ¬∃ i, A i = j} → Bool, ‖stateSlice hlam k (slice r)‖ ^ 2 =
          ‖keyProj W ws lam k v‖ ^ 2 := by
        rw [keyProj, dite_eq_left hcond, EuclideanSpace.norm_sq_eq,
          ← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcomp : ∀ b : Fin ws.length → Bool,
            ((splitEquiv A).symm (b, r)) ∘ wiresEmb ws hcond.1 hcond.2.1 = b := fun b => by
          funext i; exact splitEquiv_symm_apply_wire A b r i
        simp_rw [hcomp]
        have hzero : ∀ b : Fin ws.length → Bool,
            ¬ (b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true) →
            ‖if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k then
              v.ofLp ((splitEquiv A).symm (b, r)) else 0‖ ^ 2 = 0 := fun b hb => by
          have : ¬ (b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k) :=
            fun hc => hb ⟨hc.1, hc.2.1⟩
          simp [this]
        have honly : ∑ b : Fin ws.length → Bool,
              ‖if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k then
                v.ofLp ((splitEquiv A).symm (b, r)) else 0‖ ^ 2 =
            ∑ b : Fin ws.length → Bool,
              if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true then
                ‖if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k then
                  v.ofLp ((splitEquiv A).symm (b, r)) else 0‖ ^ 2
              else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true
          · rw [ite_eq_left hb]
          · rw [ite_eq_right hb]; exact hzero b hb
        rw [honly, sum_stateBlock_norm_sq hlam (v := WithLp.toLp 2 fun b =>
          if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k then
            v.ofLp ((splitEquiv A).symm (b, r)) else 0)]
        rw [Finset.sum_eq_single k]
        · congr 2
          ext w
          simp only [stateSlice_ofLp, slice, mkStateBitstring_zero, mkStateBitstring_one,
            stateKeyBits_mkStateBitstring, and_self, ↓reduceIte]
        · intro k' _ hk'
          have h0 : stateSlice hlam k' (WithLp.toLp 2 fun b =>
              if b ⟨0, by omega⟩ = true ∧ b ⟨1, by omega⟩ = true ∧ stateKeyBits hlam b = k then
                v.ofLp ((splitEquiv A).symm (b, r)) else 0) = 0 := by
            ext w
            simp [stateSlice_ofLp, stateKeyBits_mkStateBitstring, hk']
          rw [h0, norm_zero, sq, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      have hsq : ‖(PlacedGate.mk ws.length (kretschmerOracle C Ψ₁ ws.length) A).eval v -
            (PlacedGate.mk ws.length (kretschmerOracle C Ψ₂ ws.length) A).eval v‖ ^ 2 ≤
          (2 * ‖keyProj W ws lam k v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← (splitEquiv A).symm.sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        have hterm : ∀ r : {j // ¬∃ i, A i = j} → Bool,
            (∑ b : Fin ws.length → Bool,
              ‖((PlacedGate.mk ws.length (kretschmerOracle C Ψ₁ ws.length) A).eval v -
                (PlacedGate.mk ws.length (kretschmerOracle C Ψ₂ ws.length) A).eval v).ofLp
                  ((splitEquiv A).symm (b, r))‖ ^ 2) =
            ‖unitaryEquiv (kretschmerOracle C Ψ₁ ws.length) (slice r) -
              unitaryEquiv (kretschmerOracle C Ψ₂ ws.length) (slice r)‖ ^ 2 := fun r => by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [WithLp.ofLp_sub, Pi.sub_apply, hplace_eval]
        simp_rw [hterm]
        calc ∑ r, ‖unitaryEquiv (kretschmerOracle C Ψ₁ ws.length) (slice r) -
                unitaryEquiv (kretschmerOracle C Ψ₂ ws.length) (slice r)‖ ^ 2
            ≤ ∑ r, 4 * ‖stateSlice hlam k (slice r)‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => hgate_diff (slice r)
          _ = 4 * ∑ r, ‖stateSlice hlam k (slice r)‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = (2 * ‖keyProj W ws lam k v‖) ^ 2 := by rw [hproj_sq]; ring
      nlinarith [norm_nonneg ((PlacedGate.mk ws.length (kretschmerOracle C Ψ₁ ws.length) A).eval v -
          (PlacedGate.mk ws.length (kretschmerOracle C Ψ₂ ws.length) A).eval v),
        norm_nonneg (keyProj W ws lam k v)]
    · have heq : kretschmerOracle C Ψ₁ ws.length = kretschmerOracle C Ψ₂ ws.length := by
        apply Subtype.ext; ext y x
        rw [kretschmerOracle_matrix_apply, kretschmerOracle_matrix_apply,
          unitaryEquiv_kretschmerOracle, unitaryEquiv_kretschmerOracle]
        by_cases h3 : 3 ≤ ws.length
        · rw [kretschmerOracleFun_ofLp_of_ge_three C _ h3,
            kretschmerOracleFun_ofLp_of_ge_three C _ h3]
          by_cases hy0 : y ⟨0, by omega⟩ = false
          · simp [hy0]
          · by_cases hy1 : y ⟨1, by omega⟩ = false
            · simp [hy0, hy1]
            · by_cases hodd : ws.length % 2 = 1
              · simp only [hy0, hy1, hodd, ↓reduceDIte]
                have hne : (⟨(ws.length - 3) / 2, stateKeyBits (by omega) y⟩ : StateIdx) ≠
                    ⟨lam, k⟩ := fun h => hlen (by have := (Sigma.mk.inj h).1; omega)
                rw [hagree _ hne]
              · simp [hy0, hy1, hodd]
        · rw [kretschmerOracleFun_of_lt_three C _ h3, kretschmerOracleFun_of_lt_three C _ h3]
      rw [applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2,
        applyOracle_eq_of_nodup_lt _ hvalid.1 hvalid.2, heq, sub_self, norm_zero]
      positivity
  · rw [applyOracle_eq_refl_of_not _ hvalid, applyOracle_eq_refl_of_not _ hvalid, sub_self,
      norm_zero]
    positivity

/-- BBBV-style summed sensitivity bound when replacing a single level-`λ` oracle state `Ψ ⟨λ, k⟩`
by `ν`: summing over all `2^λ` keys `k` gives at most `4 * T * √(2^λ)`. -/
theorem sum_abs_acceptProb_update_sub_le (A : QPTAlgorithm) (C : List Bool → Bool)
    (Ψ : StateSpace) (lam : ℕ) (x : List Bool) {ψ : Qubits (A.qWidth x.length)} (hψ : ‖ψ‖ = 1)
    (ν : Qubits lam) :
    ∑ k : Fin lam → Bool,
        |A.acceptProb (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) x ψ -
          A.acceptProb (kretschmerOracle C Ψ) x ψ| ≤
      4 * (A.steps x.length : ℝ) * Real.sqrt ((2 : ℝ) ^ lam) := by
  let O := kretschmerOracle C Ψ
  let T := A.steps x.length
  let W := A.width x.length
  let Q : Fin T → (Fin lam → Bool) → ℝ := fun r k =>
    ∑ h : Fin r.val → Bool,
      match A.stepOp (x, List.ofFn h) with
      | .oracle ws => ‖keyProj W ws lam k (A.evalBranch O x ψ r.val h)‖ ^ 2
      | _ => 0
  have hQ_nn : ∀ r k, 0 ≤ Q r k := fun r k =>
    Finset.sum_nonneg fun h _ => by cases A.stepOp (x, List.ofFn h) <;> positivity
  have hstep_le : ∀ (k : Fin lam → Bool) (r : Fin T),
      A.stepOracleDiff (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) O x ψ r.val ≤
        2 * Real.sqrt (Q r k) := fun k r => by
    rw [QPTAlgorithm.stepOracleDiff_eq]
    have hsum_le : (∑ h : Fin r.val → Bool,
          match A.stepOp (x, List.ofFn h) with
          | .oracle ws =>
            ‖applyOracle (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) W ws
                (A.evalBranch O x ψ r.val h) -
              applyOracle O W ws (A.evalBranch O x ψ r.val h)‖ ^ 2
          | _ => 0) ≤ 4 * Q r k := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      cases A.stepOp (x, List.ofFn h) with
      | oracle ws =>
        have hbd := norm_applyOracle_update_sub_le C
          (Ψ₁ := Function.update Ψ ⟨lam, k⟩ ν) (Ψ₂ := Ψ)
          (fun p hp => Function.update_of_ne hp _ _) W ws (A.evalBranch O x ψ r.val h)
        nlinarith [norm_nonneg (applyOracle (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) W ws
            (A.evalBranch O x ψ r.val h) - applyOracle O W ws (A.evalBranch O x ψ r.val h)),
          norm_nonneg (keyProj W ws lam k (A.evalBranch O x ψ r.val h))]
      | gate _ | measure _ | noop => simp
    calc Real.sqrt _ ≤ Real.sqrt (4 * Q r k) := Real.sqrt_le_sqrt hsum_le
      _ = 2 * Real.sqrt (Q r k) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  have hsingle : ∀ k : Fin lam → Bool,
      |A.acceptProb (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) x ψ -
          A.acceptProb O x ψ| ≤
        4 * ∑ r : Fin T, Real.sqrt (Q r k) := fun k => by
    calc |A.acceptProb (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) x ψ -
            A.acceptProb O x ψ|
        ≤ 2 * A.branchDist (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) O x ψ T :=
          A.abs_acceptProb_sub_le_two_mul_branchDist _ _ x hψ
      _ ≤ 2 * ∑ r : Fin T,
            A.stepOracleDiff (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) O x ψ r.val :=
          mul_le_mul_of_nonneg_left (A.branchDist_le_sum_stepOracleDiff _ _ x ψ _) (by norm_num)
      _ ≤ 2 * ∑ r : Fin T, 2 * Real.sqrt (Q r k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hstep_le k r) (by norm_num)
      _ = 4 * ∑ r : Fin T, Real.sqrt (Q r k) := by rw [← Finset.mul_sum]; ring
  have hQ_sum : ∀ r : Fin T, ∑ k : Fin lam → Bool, Q r k ≤ 1 := fun r => by
    dsimp only [Q]
    rw [Finset.sum_comm]
    calc ∑ h : Fin r.val → Bool, (∑ k : Fin lam → Bool,
            match A.stepOp (x, List.ofFn h) with
            | .oracle ws => ‖keyProj W ws lam k (A.evalBranch O x ψ r.val h)‖ ^ 2
            | _ => 0)
        ≤ ∑ h : Fin r.val → Bool, ‖A.evalBranch O x ψ r.val h‖ ^ 2 := by
          refine Finset.sum_le_sum fun h _ => ?_
          cases A.stepOp (x, List.ofFn h) with
          | oracle ws => exact sum_norm_sq_keyProj_le W ws lam _
          | gate _ | measure _ | noop => simp
      _ = 1 := by rw [A.sum_norm_sq_evalBranch, hψ, one_pow]
  have hcs_r : ∀ r : Fin T, ∑ k : Fin lam → Bool, Real.sqrt (Q r k) ≤ Real.sqrt ((2 : ℝ) ^ lam) :=
    fun r => by
      have hsq : (∑ k : Fin lam → Bool, Real.sqrt (Q r k)) ^ 2 ≤ (2 : ℝ) ^ lam := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin lam → Bool))
          (fun _ => (1 : ℝ)) (fun k => Real.sqrt (Q r k))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
        have hsq_rt : ∑ k : Fin lam → Bool, (Real.sqrt (Q r k)) ^ 2 = ∑ k, Q r k :=
          Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hQ_nn r k)
        rw [hsq_rt] at hcs
        push_cast at hcs
        exact hcs.trans (mul_le_of_le_one_right (by positivity) (hQ_sum r))
      exact Real.le_sqrt_of_sq_le hsq
  calc ∑ k : Fin lam → Bool,
          |A.acceptProb (kretschmerOracle C (Function.update Ψ ⟨lam, k⟩ ν)) x ψ -
            A.acceptProb O x ψ|
      ≤ ∑ k : Fin lam → Bool, 4 * ∑ r : Fin T, Real.sqrt (Q r k) :=
        Finset.sum_le_sum fun k _ => hsingle k
    _ = 4 * ∑ r : Fin T, ∑ k : Fin lam → Bool, Real.sqrt (Q r k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ _r : Fin T, Real.sqrt ((2 : ℝ) ^ lam) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hcs_r r) (by norm_num)
    _ = 4 * (T : ℝ) * Real.sqrt ((2 : ℝ) ^ lam) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Papers.arxiv_2402_13324
