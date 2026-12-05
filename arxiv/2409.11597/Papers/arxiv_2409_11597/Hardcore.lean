module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.HardCore
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.Juntas
public import Papers.arxiv_2409_11597.Lifting

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of Impagliazzo's Hardcore Theorem (Section 7 & Section 1)

Formalization of `thm:impagliazzo intro` (`intro.tex`) and `thm:impagliazzo formal`
(`Lifting.tex`, Section 7) of `arXiv:2409.11597`, together with the direct negation of
`Cslib.Circuits.Boolean.IsHardCoreMeasure`:
* `thm_impagliazzo_of_lifting`: the paper's lifting construction `Lift_n(Maj_k)` (giving the
  tightness of the hardcore theorem for all sufficiently large `s`, specifically
  `s ≥ Ω_c(1 / (γ⁴ log(1 / γ)))`, proving `thm:impagliazzo intro`).
* `thm_impagliazzo_formal`: full-range tightness (`s ≥ Ω_c(1 / γ²)` for every `0 < γ ≤ 1 / 2` and
  density `c ∈ (0, 1]`), taking `F = Maj_K` (`K = 4 * s + 3`) and approximating `F` on every
  density-`c` distribution `H` by subsampled majority circuits built with
  `Cslib.Circuits.Boolean.linearThresholdCircuit` (size `O_c(γ² s)`).
* `not_isHardCoreMeasure_of_impagliazzo`: direct bridge showing that `F` admits no
  `Cslib.Circuits.Boolean.IsHardCoreMeasure` of density `c` against circuits of size `O_c(γ² s)`
  with advantage `γ / 2`.

## Main results

* `thm_impagliazzo_of_lifting`
* `thm_impagliazzo_formal`
* `not_isHardCoreMeasure_of_impagliazzo`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.Probability.PMF PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Part 1: Lifting proof of `thm:impagliazzo intro` -/

/-- **Theorem 1.1 (`thm:impagliazzo intro`, lifting proof)**: for any constant density `c ∈ (0, 1]`,
there exist constants `C_up, c_lo > 0` such that for all `γ ∈ (0, c / 320]` and odd
`k = 2 * ⌊(c / (32 * γ))²⌋₊ + 1` and `n ≥ 1` with `k ≤ 2^(n - 1)`, letting
`s = ⌊c_lo * (k / 2) * 2^n / n⌋₊`, there exists `F : BooleanFunction (k * n)` such that:
1. Every De Morgan circuit of size at most `s` agrees with `F` on at most `0.99` of inputs;
2. For every density-`c` distribution `H`, some circuit of size at most
   `C_up * (γ² * (s + 1) + 1)` agrees with `F` on at least `1 / 2 + γ` of `H`. -/
theorem thm_impagliazzo_of_lifting {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ (C_up : ℝ) (c_lo : ℝ), 0 < C_up ∧ 0 < c_lo ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ c / 320 →
      let k := 2 * ⌊(c / (32 * γ)) ^ 2⌋₊ + 1
      ∀ {n : ℕ}, k ≤ 2 ^ (n - 1) → 1 ≤ n →
        let s : ℕ := ⌊c_lo * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ n / (n : ℝ)⌋₊
        ∃ F : BooleanFunction (k * n),
          (∀ C : BooleanFunction (k * n), complexity interpretation (single C) ≤ s →
            unifAgree F C ≤ 99 / 100) ∧
          (∀ H : PMF (BitString (k * n)), HasDensity c H →
            ∃ C_F : BooleanFunction (k * n),
              1 / 2 + γ ≤ agreement H F C_F ∧
              (complexity interpretation (single C_F) : ℝ) ≤
                C_up * (γ ^ 2 * ((s : ℝ) + 1) + 1)) := by
  obtain ⟨C_lup, hClup1, hup⟩ := claim_circuit_upper_bound
  obtain ⟨c₀, hc₀, hlo⟩ := thm_lift_formal
  have hCup_pos : 0 < (2048 * (C_lup : ℝ) / (c₀ * c ^ 2)) + 2 * (C_lup : ℝ) := by positivity
  refine ⟨(2048 * (C_lup : ℝ) / (c₀ * c ^ 2)) + 2 * (C_lup : ℝ), c₀, hCup_pos, hc₀,
    fun {γ} hγ0 hγhi => ?_⟩
  intro k n hk hn s
  have hk_odd : Odd k := ⟨⌊(c / (32 * γ)) ^ 2⌋₊, rfl⟩
  have h10 : (10 : ℝ) ≤ c / (32 * γ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h100 : (100 : ℝ) ≤ (c / (32 * γ)) ^ 2 := by nlinarith
  have hk2_ge100 : 100 ≤ k / 2 := by
    have hfl : 100 ≤ ⌊(c / (32 * γ)) ^ 2⌋₊ := Nat.le_floor h100
    dsimp [k]; omega
  have hk200 : 200 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  -- `k ≤ (c / (16 γ))²`, so `γ ≤ c / (16 √k)`.
  have hk_le_sq : (k : ℝ) ≤ (c / (16 * γ)) ^ 2 := by
    have hfl : (⌊(c / (32 * γ)) ^ 2⌋₊ : ℝ) ≤ (c / (32 * γ)) ^ 2 := Nat.floor_le (by positivity)
    have hkR : (k : ℝ) = 2 * (⌊(c / (32 * γ)) ^ 2⌋₊ : ℝ) + 1 := by dsimp [k]; push_cast; ring
    have h4 : (c / (16 * γ)) ^ 2 = 4 * (c / (32 * γ)) ^ 2 := by ring
    linarith
  have hγ_le_dict : γ ≤ c / (16 * Real.sqrt k) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsqrt_le : Real.sqrt k ≤ c / (16 * γ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c / (16 * γ))]
      exact Real.sqrt_le_sqrt hk_le_sq
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 16 * γ by positivity)
    have hR : 16 * γ * (c / (16 * γ)) = c := by field_simp
    linarith
  -- `J(Maj_k, 1/5) ≥ k / 2 ≥ 100 ≥ 1`, so `thm_lift_formal` gives `F ∈ Lift_n(Maj_k)` with
  -- `unifAgree F C ≤ 1 - (1/5)/8 = 39/40 ≤ 99/100` for all circuits of size `≤ s`.
  have hJ : k / 2 ≤ juntaComplexity (majFun k) (1 / 5) := by
    have hc1' : (2 : ℝ) ≤ (1 : ℝ) * Real.sqrt ((k : ℝ) + 1) := by
      have : (4 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
        linarith
      have hs : (2 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact Real.sqrt_le_sqrt this
      linarith
    exact (claim_junta_size_loss hk200 hc1').2.1
  obtain ⟨F, hF, hhard⟩ :=
    hlo hn hk (by omega : 1 ≤ k / 2) (majFun k) (by norm_num : (0 : ℝ) ≤ 1 / 5) hJ
  refine ⟨F, fun C hC => ?_, fun H hH => ?_⟩
  · have hC_real : (complexity interpretation (single C) : ℝ) ≤
        c₀ * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ n / (n : ℝ) :=
      (Nat.cast_le.mpr hC).trans (Nat.floor_le (by positivity))
    exact (hhard C hC_real).trans (by norm_num)
  · -- Upper bound via `claim_circuit_upper_bound` with `r = 1`.
    have hγ_half : γ ≤ 1 / 2 := by linarith
    have hjunta1 : ∀ H_g : PMF (BitString k), HasDensity c H_g →
        juntaComplexityOn H_g (majFun k) (1 / 2 - γ) ≤ 1 := by
      intro H_g hHg
      obtain ⟨i, -, hagr⟩ := exists_dictator_advantage_ge_of_hasDensity hk1 H_g hHg (Or.inl hk_odd)
      refine Nat.sInf_le ⟨fun x => x i, ⟨{i}, by simp, fun x y hxy => hxy i (by simp)⟩, ?_⟩
      have hsum := agreement_add_distPMF H_g (majFun k) (fun x => x i)
      linarith
    obtain ⟨C_F, hagr, hsz⟩ := hup hn (majFun k) hγ_half hjunta1 F hF H hH
    refine ⟨C_F, hagr, hsz.trans ?_⟩
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, pow_one, div_one]
    -- Show `2^n / n ≤ (2048 / (c₀ * c²)) * γ² * (s + 1)`.
    have hk2_lb : c ^ 2 / (2048 * γ ^ 2) ≤ ((k / 2 : ℕ) : ℝ) := by
      have h1 : (c / (32 * γ)) ^ 2 - 1 < (⌊(c / (32 * γ)) ^ 2⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one ((c / (32 * γ)) ^ 2); linarith
      have hk2_eq : ((k / 2 : ℕ) : ℝ) = (⌊(c / (32 * γ)) ^ 2⌋₊ : ℝ) := by
        have : k / 2 = ⌊(c / (32 * γ)) ^ 2⌋₊ := by dsimp [k]; omega
        rw [this]
      rw [hk2_eq]
      have hhalf : (c / (32 * γ)) ^ 2 / 2 = c ^ 2 / (2048 * γ ^ 2) := by ring
      linarith
    have hs1 : c₀ * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ n / (n : ℝ) ≤ (s : ℝ) + 1 :=
      le_of_lt (Nat.lt_floor_add_one _)
    have h2n_n : (2 : ℝ) ^ n / (n : ℝ) ≤ (2048 / (c₀ * c ^ 2)) * (γ ^ 2 * ((s : ℝ) + 1)) := by
      have h1 : c₀ * (c ^ 2 / (2048 * γ ^ 2)) * ((2 : ℝ) ^ n / (n : ℝ)) ≤ (s : ℝ) + 1 := by
        have h2 : c₀ * (c ^ 2 / (2048 * γ ^ 2)) * ((2 : ℝ) ^ n / (n : ℝ)) ≤
            c₀ * ((k / 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_lb hc₀.le) (by positivity)
        have h3 : c₀ * ((k / 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) =
            c₀ * ((k / 2 : ℕ) : ℝ) * (2 : ℝ) ^ n / (n : ℝ) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2048 * γ ^ 2 / (c₀ * c ^ 2) by positivity)
      have hL :
          (2048 * γ ^ 2 / (c₀ * c ^ 2)) *
            (c₀ * (c ^ 2 / (2048 * γ ^ 2)) * ((2 : ℝ) ^ n / (n : ℝ))) =
          (2 : ℝ) ^ n / (n : ℝ) := by field_simp
      have hR : (2048 * γ ^ 2 / (c₀ * c ^ 2)) * ((s : ℝ) + 1) =
          (2048 / (c₀ * c ^ 2)) * (γ ^ 2 * ((s : ℝ) + 1)) := by ring
      linarith
    have hClup_nn : (0 : ℝ) ≤ (C_lup : ℝ) := Nat.cast_nonneg C_lup
    have hγs_nn : 0 ≤ γ ^ 2 * ((s : ℝ) + 1) := by positivity
    calc (C_lup : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) + 2)
        ≤ (C_lup : ℝ) * ((2048 / (c₀ * c ^ 2)) * (γ ^ 2 * ((s : ℝ) + 1)) + 2) := by
          gcongr
      _ = (2048 * (C_lup : ℝ) / (c₀ * c ^ 2)) * (γ ^ 2 * ((s : ℝ) + 1)) + 2 * (C_lup : ℝ) := by
          ring
      _ ≤ (2048 * (C_lup : ℝ) / (c₀ * c ^ 2) + 2 * (C_lup : ℝ)) * (γ ^ 2 * ((s : ℝ) + 1) + 1) := by
          have h1 : 0 ≤ 2048 * (C_lup : ℝ) / (c₀ * c ^ 2) := by positivity
          have h2 : 0 ≤ 2 * (C_lup : ℝ) * (γ ^ 2 * ((s : ℝ) + 1)) := by positivity
          linarith

/-! ### Part 2: Full-range proof of `thm:impagliazzo formal` (`s ≥ Ω_c(1 / γ²)`) -/

/-- Every De Morgan circuit of size `s` on `K` inputs depends on at most `2 * s + 1` input
coordinates (so it is a `(2 * s + 1)`-junta). -/
theorem isJunta_of_complexity_le {K s : ℕ} (C : BooleanFunction K)
    (hC : complexity interpretation (single C) ≤ s) :
    IsJunta (2 * s + 1) C := by
  obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single C)
  have hcs_le : c.size ≤ s := hcs ▸ hC
  have hprog : ∀ {g : ℕ} (p : Program signature K g),
      (Finset.univ.biUnion fun j : Fin g => p.wireSupport (.gate j)).card ≤ 2 * g := by
    intro g p
    induction p with
    | empty => simp
    | @gate g₀ p₀ line ih =>
      have harity : signature.Arity line.op ≤ 2 := by
        cases line.op <;> simp
      let newInputs : Finset (Fin K) :=
        Finset.univ.biUnion fun a : Fin (signature.Arity line.op) =>
          match line.wires a with
          | .input i => {i}
          | .gate _ => ∅
      have hnew_card : newInputs.card ≤ 2 := by
        calc newInputs.card
            ≤ ∑ a : Fin (signature.Arity line.op),
                (match line.wires a with
                  | .input i => ({i} : Finset (Fin K)) | .gate _ => ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a : Fin (signature.Arity line.op), 1 := by
              refine Finset.sum_le_sum fun a _ => ?_
              cases line.wires a <;> simp
          _ = signature.Arity line.op := by simp
          _ ≤ 2 := harity
      have hsub :
          (Finset.univ.biUnion fun j : Fin (g₀ + 1) =>
              (Program.gate p₀ line).wireSupport (.gate j)) ⊆
            (Finset.univ.biUnion fun j : Fin g₀ => p₀.wireSupport (.gate j)) ∪ newInputs := by
        intro i hi
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hj⟩ := hi
        refine Fin.lastCases ?_ (fun j' => ?_) j hj
        · intro hlast
          rw [Program.wireSupport_gate_last] at hlast
          simp only [Line.inputSupport, Finset.mem_biUnion, Finset.mem_univ, true_and] at hlast
          obtain ⟨a, ha⟩ := hlast
          cases harg : line.wires a with
          | input i' =>
            rw [harg, Program.wireSupport_input] at ha
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [harg, ha]⟩)
          | gate j' =>
            rw [harg] at ha
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', ha⟩)
        · intro hcast
          change i ∈ (p₀.gate line).wireSupport (Wire.castSucc (Wire.gate j')) at hcast
          rw [Program.wireSupport_gate_castSucc] at hcast
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', hcast⟩)
      calc (Finset.univ.biUnion fun j : Fin (g₀ + 1) =>
              (Program.gate p₀ line).wireSupport (.gate j)).card
          ≤ ((Finset.univ.biUnion fun j : Fin g₀ => p₀.wireSupport (.gate j)) ∪ newInputs).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.biUnion fun j : Fin g₀ => p₀.wireSupport (.gate j)).card +
              newInputs.card :=
            Finset.card_union_le _ _
        _ ≤ 2 * g₀ + 2 := Nat.add_le_add ih hnew_card
        _ = 2 * (g₀ + 1) := by ring
  have hcard : c.inputSupport.card ≤ 2 * s + 1 := by
    have hout : c.inputSupport = c.program.wireSupport (c.outputs 0) := by
      ext i; simp [Circuit.inputSupport]
    rw [hout]
    cases ho : c.outputs 0 with
    | input i =>
      rw [Program.wireSupport_input]; simp
    | gate j =>
      have hsub : c.program.wireSupport (.gate j) ⊆
          Finset.univ.biUnion fun l : Fin c.size => c.program.wireSupport (.gate l) :=
        Finset.subset_biUnion_of_mem (fun l => c.program.wireSupport (.gate l)) (Finset.mem_univ j)
      have := (Finset.card_le_card hsub).trans (hprog c.program)
      omega
  refine ⟨c.inputSupport, hcard, fun x y hxy => ?_⟩
  have hdep := Circuit.dependsOn_eval c interpretation hxy
  have h0 := congrFun hdep 0
  rw [hc x, hc y, single_apply, single_apply] at h0
  exact h0

/-- Binomial tail derivative identity (Bernstein polynomial telescoping): for
`B(q) = ∑_{j = r + 1}^{2r + 1} C(2r + 1, j) q^j (1 - q)^{2r + 1 - j}`,
`HasDerivAt B ((2r + 1) * C(2r, r) * (q * (1 - q)) ^ r) q`. -/
private theorem hasDerivAt_binom_maj_tail (r : ℕ) (q : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
        ((2 * r + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j))
      (((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose r : ℝ) * (q * (1 - q)) ^ r) q := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (r + 1) (2 * r + 1)) :
      HasDerivAt
        (fun t : ℝ => ((2 * r + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j))
        (((2 * r + 1 : ℕ) : ℝ) * (((2 * r).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (2 * r +
          1 - j) -
          ((2 * r).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r - j))) q := by
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_le : j ≤ 2 * r + 1 := (Finset.mem_Icc.mp hj).2
    have hpow1 : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * q ^ (j - 1)) q := by
      simpa using hasDerivAt_pow j q
    have hpow2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (2 * r + 1 - j))
        (-(((2 * r + 1 - j : ℕ) : ℝ) * (1 - q) ^ (2 * r + 1 - j - 1))) q := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) q :=
        ((hasDerivAt_id q).const_sub (1 : ℝ))
      have h2 := (hasDerivAt_pow (2 * r + 1 - j) (1 - q)).comp q h1
      refine h2.congr_deriv ?_
      ring
    have hmul := (hpow1.const_mul (((2 * r + 1).choose j : ℝ))).mul hpow2
    refine hmul.congr_deriv ?_
    have hident1 : (j : ℝ) * ((2 * r + 1).choose j : ℝ) =
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose (j - 1) : ℝ) := by
      have hn : j * (2 * r + 1).choose j = (2 * r + 1) * (2 * r).choose (j - 1) := by
        cases j with
        | zero => omega
        | succ j' =>
          rw [Nat.succ_sub_one, mul_comm (j' + 1), ← Nat.add_one_mul_choose_eq]
      exact_mod_cast hn
    have hident2 : ((2 * r + 1 - j : ℕ) : ℝ) * ((2 * r + 1).choose j : ℝ) =
        ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose j : ℝ) := by
      by_cases htop : j = 2 * r + 1
      · subst htop; simp
      · have hjlt : j ≤ 2 * r := by omega
        have hn : (2 * r + 1 - j) * (2 * r + 1).choose j = (2 * r + 1) * (2 * r).choose j := by
          have hs1 := Nat.choose_symm (show j ≤ 2 * r + 1 by omega)
          have hs2 := Nat.choose_symm hjlt
          rw [← hs1, ← hs2]
          have hsub : 2 * r + 1 - j = (2 * r - j) + 1 := by omega
          rw [hsub, mul_comm ((2 * r - j) + 1), ← Nat.add_one_mul_choose_eq]
        exact_mod_cast hn
    by_cases htop : j = 2 * r + 1
    · subst htop
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, neg_zero,
        Nat.choose_self, Nat.cast_one, one_mul,
        Nat.choose_eq_zero_of_lt (by omega : 2 * r < 2 * r + 1), sub_zero,
        show 2 * r + 1 - 1 = 2 * r by omega]
      ring
    · have hsub : 2 * r + 1 - j - 1 = 2 * r - j := by omega
      rw [hsub]
      calc ((2 * r + 1).choose j : ℝ) * ((j : ℝ) * q ^ (j - 1)) * (1 - q) ^ (2 * r + 1 - j) +
            ((2 * r + 1).choose j : ℝ) * q ^ j * -(((2 * r +
              1 - j : ℕ) : ℝ) * (1 - q) ^ (2 * r - j))
          = ((j : ℝ) * ((2 * r + 1).choose j : ℝ)) * q ^ (j - 1) * (1 - q) ^ (2 * r + 1 - j) -
            (((2 * r + 1 - j : ℕ) : ℝ) * ((2 * r +
              1).choose j : ℝ)) * q ^ j * (1 - q) ^ (2 * r - j) := by
            ring
        _ = ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (2 * r +
          1 - j) -
            ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r - j) := by
            rw [hident1, hident2]
        _ = _ := by ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [← Finset.mul_sum]
  let a : ℕ → ℝ := fun j => ((2 * r).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r - j)
  have htele :
      (∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
        (((2 * r).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (2 * r + 1 - j) -
          ((2 * r).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r - j))) =
      a r - a (2 * r + 1) := by
    have hshift :
        (∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
          (((2 * r).choose (j - 1) : ℝ) * q ^ (j - 1) * (1 - q) ^ (2 * r + 1 - j) -
            ((2 * r).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r - j))) =
        ∑ i ∈ Finset.range (r + 1), (a (r + i) - a (r + i + 1)) := by
      refine Finset.sum_bij (fun j _ => j - (r + 1)) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ h1 j₂ h2 hEq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨r + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : r + (j - (r + 1)) = j - 1 := by omega
        have h2 : r + (j - (r + 1)) + 1 = j := by omega
        have h3 : 2 * r - (j - 1) = 2 * r + 1 - j := by omega
        rw [h2, h1]; dsimp [a]; rw [h3]
    rw [hshift]
    have hrec : ∀ m : ℕ, ∑ i ∈ Finset.range m, (a (r + i) - a (r + i + 1)) = a r - a (r + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : r + (m + 1) = r + m + 1 := by omega
        rw [this]; ring
    rw [hrec (r + 1), show r + (r + 1) = 2 * r + 1 by omega]
  rw [htele]
  have ha0 : a (2 * r + 1) = 0 := by
    dsimp [a]
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 * r < 2 * r + 1), Nat.cast_zero, zero_mul, zero_mul]
  rw [ha0, sub_zero]
  dsimp [a]
  rw [show 2 * r - r = r by omega, mul_pow]
  ring

/-- Subsampled majority advantage lower bound: for `r : ℕ`, `p ∈ [0, 1]`, letting
`f_r(p) = 2 * Pr[Bin(2r + 1, (1 + p) / 2) ≥ r + 1] - 1`, we have
`(1 / 4) * min (p * √(2r + 1)) 1 ≤ f_r(p)`. -/
private theorem binom_maj_adv_ge (r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let B (q : ℝ) : ℝ := ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
      ((2 * r + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (2 * r + 1 - j)
    (1 / 4 : ℝ) * min (p * Real.sqrt (2 * r + 1)) 1 ≤ 2 * B ((1 + p) / 2) - 1 := by
  intro B
  let f : ℝ → ℝ := fun u => 2 * B ((1 + u) / 2) - 1
  have hf_deriv (u : ℝ) :
      HasDerivAt f (((2 * r +
        1 : ℕ) : ℝ) * (((2 * r).choose r : ℝ) / (4 : ℝ) ^ r) * (1 - u ^ 2) ^ r) u := by
    have hlin : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).div_const 2
    have hcomp := (hasDerivAt_binom_maj_tail r ((1 + u) / 2)).comp u hlin
    have h2 := (hcomp.const_mul 2).sub_const 1
    refine h2.congr_deriv ?_
    have hprod : ((1 + u) / 2) * (1 - (1 + u) / 2) = (1 - u ^ 2) / 4 := by ring
    rw [hprod, div_pow]
    ring
  have hf0 : f 0 = 0 := by
    have hsum1 : ∑ j ∈ Finset.range (2 * r + 2), ((2 * r + 1).choose j : ℝ) =
      (2 : ℝ) ^ (2 * r + 1) := by
      exact_mod_cast Nat.sum_range_choose (2 * r + 1)
    have hsplit : (2 : ℝ) ^ (2 * r + 1) =
        (∑ j ∈ Finset.Icc 0 r, ((2 * r + 1).choose j : ℝ)) +
          (∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), ((2 * r + 1).choose j : ℝ)) := by
      rw [← hsum1]
      have hu : Finset.Icc 0 r ∪ Finset.Icc (r + 1) (2 * r + 1) = Finset.range (2 * r + 2) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]; omega
      have hdisj : Disjoint (Finset.Icc 0 r) (Finset.Icc (r + 1) (2 * r + 1)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hu]
    have hsym : (∑ j ∈ Finset.Icc 0 r, ((2 * r + 1).choose j : ℝ)) =
        ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), ((2 * r + 1).choose j : ℝ) := by
      refine Finset.sum_bij (fun j _ => 2 * r + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ h1 j₂ h2 hEq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨2 * r + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact_mod_cast (Nat.choose_symm (by omega : j ≤ 2 * r + 1)).symm
    have hhalf : (∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), ((2 * r + 1).choose j : ℝ)) =
        (2 : ℝ) ^ (2 * r + 1) / 2 := by linarith
    have hB0 : B (1 / 2) = 1 / 2 := by
      dsimp [B]
      have hterm (j : ℕ) (hj : j ∈ Finset.Icc (r + 1) (2 * r + 1)) :
          ((2 * r + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (2 * r + 1 - j) =
            ((2 * r + 1).choose j : ℝ) / (2 : ℝ) ^ (2 * r + 1) := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
          show j + (2 * r + 1 - j) = 2 * r + 1 by have := (Finset.mem_Icc.mp hj).2; omega,
          one_div, inv_pow, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hhalf]
      have hpow : (2 : ℝ) ^ (2 * r + 1) ≠ 0 := by positivity
      field_simp
    dsimp [f]
    rw [show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, hB0]
    norm_num
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
    · exact (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hf_deriv u).deriv]
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2.le
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      positivity
  set a : ℝ := min p (1 / Real.sqrt (2 * r + 1))
  have ha0 : 0 ≤ a := le_min hp0 (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans hp1
  have hap : a ≤ p := min_le_left _ _
  have hderiv_lb : ∀ u ∈ Set.Icc 0 a, Real.sqrt (2 * r + 1) / 4 ≤ deriv f u := by
    intro u hu
    rw [(hf_deriv u).deriv]
    have hcb := centralBinom_div_four_pow_ge r
    have hsqrt_le : Real.sqrt (2 * r + 1) / 2 ≤ ((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (4 * r + 1) := by
      have hpos1 : (0 : ℝ) < Real.sqrt (4 * r + 1) := Real.sqrt_pos.mpr (by positivity)
      have hpos2 : (0 : ℝ) < Real.sqrt (2 * r + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ (by norm_num) hpos1]
      have hsq : (Real.sqrt (2 * r + 1) * Real.sqrt (4 * r + 1)) ^ 2 ≤
          (2 * ((2 * r + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; nlinarith
      nlinarith [sq_nonneg (Real.sqrt (2 * r + 1) * Real.sqrt (4 * r + 1) - 2 * ((2 * r +
        1 : ℕ) : ℝ)),
        mul_nonneg hpos2.le hpos1.le]
    have hcoef : Real.sqrt (2 * r + 1) / 2 ≤
        ((2 * r + 1 : ℕ) : ℝ) * (((2 * r).choose r : ℝ) / (4 : ℝ) ^ r) := by
      calc Real.sqrt (2 * r + 1) / 2
          ≤ ((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (4 * r + 1) := hsqrt_le
        _ = ((2 * r + 1 : ℕ) : ℝ) * (1 / Real.sqrt (4 * r + 1)) := by ring
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * (((2 * r).choose r : ℝ) / (4 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hcb (by positivity)
    have hu_sq : (r : ℝ) * u ^ 2 ≤ 1 / 2 := by
      have hua : u ≤ 1 / Real.sqrt (2 * r + 1) := hu.2.trans (min_le_right _ _)
      have hu2 : u ^ 2 ≤ 1 / (2 * (r : ℝ) + 1) := by
        calc u ^ 2 ≤ (1 / Real.sqrt (2 * r + 1)) ^ 2 := pow_le_pow_left₀ hu.1 hua 2
          _ = 1 / (2 * (r : ℝ) + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      calc (r : ℝ) * u ^ 2 ≤ (r : ℝ) * (1 / (2 * (r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - u ^ 2) ^ r := by
      have hu1 : u ^ 2 ≤ 1 := by
        have : u ≤ 1 := hu.2.trans ha1
        nlinarith [hu.1]
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u ^ 2 by linarith) r
      have h2 : (1 : ℝ) + (r : ℝ) * (-u ^ 2) = 1 - (r : ℝ) * u ^ 2 := by ring
      have h3 : (1 : ℝ) + (-u ^ 2) = 1 - u ^ 2 := by ring
      rw [h2, h3] at h1
      linarith
    nlinarith [Real.sqrt_nonneg (2 * r + 1)]
  have hfa : (Real.sqrt (2 * r + 1) / 4) * a ≤ f a := by
    rcases ha0.eq_or_lt with h0 | hpos
    · rw [← h0, hf0, mul_zero]
    · have hcont : ContinuousOn f (Set.Icc 0 a) :=
        fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 a) :=
        fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hpos hcont hdiff
      have hlb := hderiv_lb c ⟨hc.1.le, hc.2.le⟩
      rw [hslope, hf0, sub_zero, sub_zero, le_div_iff₀ hpos] at hlb
      linarith
  have hfp : f a ≤ f p := hf_mono ⟨ha0, ha1⟩ ⟨hp0, hp1⟩ hap
  have hmin : (1 / 4 : ℝ) * min (p * Real.sqrt (2 * r + 1)) 1 =
    (Real.sqrt (2 * r + 1) / 4) * a := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * r + 1) := Real.sqrt_pos.mpr (by positivity)
    dsimp [a]
    rw [show (Real.sqrt (2 * r + 1) / 4) * min p (1 / Real.sqrt (2 * r + 1)) =
        (1 / 4 : ℝ) * (Real.sqrt (2 * r + 1) * min p (1 / Real.sqrt (2 * r + 1))) by ring,
      mul_min_of_nonneg _ _ hsqrt_pos.le, mul_comm (Real.sqrt (2 * r + 1)) p,
      mul_one_div_cancel hsqrt_pos.ne']
  change (1 / 4 : ℝ) * min (p * Real.sqrt (2 * r + 1)) 1 ≤ f p
  linarith

/-- **Theorem 7.1 (`thm:impagliazzo formal`, full stated range `s ≥ Ω_c(1 / γ²)`)**:
for every density `c ∈ (0, 1]`, every `γ ∈ (0, 1 / 2]`, and every `s : ℕ`, taking
`K = 4 * s + 3` and `F = Maj_K`:
1. Every De Morgan circuit of size at most `s` agrees with `F` on at most `3 / 4 ≤ 0.99` of inputs;
2. For every density-`c` distribution `H` over `BitString K`, there exists a De Morgan circuit of
   size `≤ 476 * min (K + 1) (2 * ((64 * γ / c)² * K) + 4) = O_c(γ² * s)` agreeing with `F` on
   at least `1 / 2 + γ` of `H`. -/
theorem thm_impagliazzo_formal {c γ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (s : ℕ) :
    let K := 4 * s + 3
    let F : BooleanFunction K := majFun K
    (∀ C : BooleanFunction K, complexity interpretation (single C) ≤ s →
      unifAgree F C ≤ 99 / 100) ∧
    (∀ H : PMF (BitString K), HasDensity c H →
      ∃ C_F : BooleanFunction K,
        1 / 2 + γ ≤ agreement H F C_F ∧
        (complexity interpretation (single C_F) : ℝ) ≤
          476 * (min ((K : ℝ) + 1) (2 * ((64 * γ / c) ^ 2 * (K : ℝ)) + 4))) := by
  intro K F
  have hK_odd : Odd K := ⟨2 * s + 1, by dsimp [K]; omega⟩
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  -- Helper: `majFun m = threshold m (m / 2 + 1)`.
  have hmaj_eq_thresh (m : ℕ) : majFun m = threshold m (m / 2 + 1) := by
    funext x
    simp only [majFun_eq_strictMajority, strictMajority, threshold]
  refine ⟨fun C hC => ?_, fun H hH => ?_⟩
  · -- Part 1: every size-`s` circuit is a `(2 * s + 1) = (K / 2)`-junta, so `unifAgree ≤ 3 / 4`.
    have hjunta : IsJunta (K / 2) C := by
      have hK2 : K / 2 = 2 * s + 1 := by dsimp [K]; omega
      rw [hK2]
      exact isJunta_of_complexity_le C hC
    exact (claim_maj_mildly_hard_odd hK_odd C hjunta).trans (by norm_num)
  · -- Part 2: subsampled majority circuit of size `O_c(γ² * s)`!
    set r : ℕ := ⌈(64 * γ / c) ^ 2 * (K : ℝ) / 2⌉₊
    set k' : ℕ := 2 * r + 1
    by_cases hbig : (1 / 16 : ℝ) < γ ∨ K ≤ k'
    · -- Output `Maj_K` itself via `linearThresholdCircuit K (K / 2 + 1)`.
      refine ⟨F, ?_, ?_⟩
      · have hagr1 : agreement H F F = 1 := by
          simp only [agreement_eq_pmfProb, pmfProb_eq_sum]; simp [Cslib.Probability.PMF.sum_toReal]
        linarith
      · have hcomp : complexity interpretation (single F) ≤ 476 * (K + 1) := by
          have h1 : complexity interpretation (single F) ≤
              (linearThresholdCircuit K (K / 2 + 1)).size := by
            apply complexity_le_of_computes
            intro x
            rw [eval_linearThresholdCircuit, ← hmaj_eq_thresh]
          exact h1.trans (size_linearThresholdCircuit_le K (K / 2 + 1))
        have hmin_eq : min ((K : ℝ) + 1) (2 * ((64 * γ / c) ^ 2 * (K : ℝ)) + 4) = (K : ℝ) + 1 := by
          refine min_eq_left ?_
          rcases hbig with hγ16 | hKk'
          · have h64 : (4 : ℝ) ≤ 64 * γ / c := by
              rw [le_div_iff₀ hc0]; linarith
            have hsq : (16 : ℝ) ≤ (64 * γ / c) ^ 2 := by nlinarith
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
            nlinarith
          · have hr_lt : (r : ℝ) < (64 * γ / c) ^ 2 * (K : ℝ) / 2 + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have hKk'R : (K : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hKk'
            have h0 : (0 : ℝ) ≤ (64 * γ / c) ^ 2 * (K : ℝ) := by positivity
            linarith
        rw [hmin_eq]
        have hcompR : (complexity interpretation (single F) : ℝ) ≤ 476 * ((K : ℝ) + 1) := by
          exact_mod_cast hcomp
        exact hcompR
    · -- Small regime: `γ ≤ 1 / 16` and `k' < K`.
      push Not at hbig
      obtain ⟨hγ16, hk'K⟩ := hbig
      -- Define subsampled majority `h_I(x) = Maj_{k'}(x ∘ I)` for `I : Fin k' → Fin K`.
      let hSub (I : Fin k' → Fin K) : BooleanFunction K := fun x => majFun k' (fun a => x (I a))
      -- Every `hSub I` has complexity `≤ 476 * (k' + 1)`.
      have hsz (I : Fin k' → Fin K) :
          (complexity interpretation (single (hSub I)) : ℝ) ≤
            476 * min ((K : ℝ) + 1) (2 * ((64 * γ / c) ^ 2 * (K : ℝ)) + 4) := by
        let circ : Circuit signature K 1 :=
          (linearThresholdCircuit k' (k' / 2 + 1)).comp (Circuit.wiring signature I)
        have hcomp : complexity interpretation (single (hSub I)) ≤ 476 * (k' + 1) := by
          have h1 : complexity interpretation (single (hSub I)) ≤ circ.size := by
            apply complexity_le_of_computes
            intro x
            dsimp [circ, hSub]
            rw [Circuit.eval_comp, eval_linearThresholdCircuit, ← hmaj_eq_thresh]
            rfl
          have h2 : circ.size = (linearThresholdCircuit k' (k' / 2 + 1)).size := by
            simp [circ]
          exact (h1.trans_eq h2).trans (size_linearThresholdCircuit_le k' (k' / 2 + 1))
        have hle1 : (k' : ℝ) + 1 ≤ (K : ℝ) + 1 := by
          have : k' + 1 ≤ K + 1 := by omega
          exact_mod_cast this
        have hle2 : (k' : ℝ) + 1 ≤ 2 * ((64 * γ / c) ^ 2 * (K : ℝ)) + 4 := by
          have hr_lt : (r : ℝ) < (64 * γ / c) ^ 2 * (K : ℝ) / 2 + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have h0 : (0 : ℝ) ≤ (64 * γ / c) ^ 2 * (K : ℝ) := by positivity
          have hk'R : (k' : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [k']; push_cast; ring
          linarith
        have hcompR : (complexity interpretation (single (hSub I)) : ℝ) ≤ 476 * ((k' : ℝ) + 1) := by
          exact_mod_cast hcomp
        exact hcompR.trans (mul_le_mul_of_nonneg_left (le_min hle1 hle2) (by norm_num))
      -- For every fixed `x : BitString K`, compute `𝔼_I[signVal (F x) * signVal (hSub I x)]`.
      have hpoint (x : BitString K) :
          let p := |∑ j : Fin K, signVal (x j)| / (K : ℝ)
          (1 / 4 : ℝ) * min (p * Real.sqrt (k' : ℝ)) 1 ≤
            𝔼 I : Fin k' → Fin K, signVal (F x) * signVal (hSub I x) := by
        intro p
        set b : Bool := F x
        set q : ℝ := ((Finset.univ.filter fun j : Fin K => x j = b).card : ℝ) / (K : ℝ)
        have hp0 : 0 ≤ p := by positivity
        have hp1 : p ≤ 1 := by
          dsimp [p]
          rw [div_le_one (by positivity)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simp [abs_signVal]
        have hq_eq : q = (1 + p) / 2 := by
          dsimp [q, p, b, F]
          have hK_posR : (0 : ℝ) < (K : ℝ) := by positivity
          rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
          rcases Bool.eq_false_or_eq_true (majFun K x) with hb | hb
          · -- `majFun K x = true`: `2 * weight x > K` and `#{j | x j = true} = weight x`.
            simp only [hb]
            have hw : K < 2 * weight x := by
              have : K / 2 + 1 ≤ weight x := by
                simpa [majFun_eq_strictMajority, strictMajority, threshold_apply] using hb
              omega
            have hcard_t : (Finset.univ.filter fun j : Fin K => x j = true).card = weight x := rfl
            have h2w : (K : ℝ) < 2 * (weight x : ℝ) := by exact_mod_cast hw
            rw [hcard_t, abs_of_neg (by linarith)]
            field_simp; ring
          · -- `majFun K x = false`: `2 * weight x ≤ K` and `#{j | x j = false} = K - weight x`.
            simp only [hb]
            have hw : 2 * weight x ≤ K := by
              have : ¬ K / 2 + 1 ≤ weight x := by
                simpa [majFun_eq_strictMajority, strictMajority, threshold_apply] using hb
              omega
            have hcard_f : (Finset.univ.filter fun j : Fin K => x j = false).card =
              K - weight x := by
              have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                (fun j : Fin K => x j = true)
              simp only [Finset.card_univ, Fintype.card_fin] at hsplit
              have htrue : (Finset.univ.filter fun j : Fin K => x j = true).card = weight x := rfl
              have hfalse : (Finset.univ.filter fun j : Fin K => ¬ x j = true) =
                  Finset.univ.filter fun j : Fin K => x j = false := by
                ext j; simp
              rw [htrue, hfalse] at hsplit
              omega
            have h2w : (2 : ℝ) * (weight x : ℝ) ≤ (K : ℝ) := by exact_mod_cast hw
            rw [hcard_f, Nat.cast_sub (weight_le_length x), abs_of_nonneg (by linarith)]
            field_simp; ring
        -- Express `𝔼_I[signVal b * signVal (hSub I x)]` as `2 * B q - 1`.
        let B (t : ℝ) : ℝ := ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1),
          ((2 * r + 1).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * r + 1 - j)
        have hexp_eq :
            (𝔼 I : Fin k' → Fin K, signVal (F x) * signVal (hSub I x)) = 2 * B q - 1 := by
          have hvote (I : Fin k' → Fin K) :
              signVal (F x) * signVal (hSub I x) =
                2 * (if r + 1 ≤ (Finset.univ.filter fun a : Fin k' => x (I a) = b).card
                    then (1 : ℝ) else 0) - 1 := by
            have hiff : hSub I x = b ↔
                r + 1 ≤ (Finset.univ.filter fun a : Fin k' => x (I a) = b).card := by
              dsimp [hSub, b]; simp only [majFun_eq_strictMajority, strictMajority]
              have hk'2 : k' / 2 = r := by dsimp [k']; omega
              rw [hk'2]
              rcases Bool.eq_false_or_eq_true (F x) with hb | hb
              · simp only [hb, threshold_apply, decide_eq_true_eq]
                unfold weight
                rfl
              · simp only [hb, threshold_apply, decide_eq_false_iff_not, not_le]
                have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (fun a : Fin k' => x (I a) = true)
                simp only [Finset.card_univ, Fintype.card_fin] at hsplit
                have hfalse : (Finset.univ.filter fun a : Fin k' => ¬ x (I a) = true) =
                    Finset.univ.filter fun a : Fin k' => x (I a) = false := by ext a; simp
                have hsum : (Finset.univ.filter fun a : Fin k' => x (I a) = true).card +
                    (Finset.univ.filter fun a : Fin k' => x (I a) = false).card = 2 * r + 1 := by
                  rw [← hfalse]
                  exact hsplit
                have htrue : weight (fun a => x (I a)) =
                    (Finset.univ.filter fun a : Fin k' => x (I a) = true).card := rfl
                rw [htrue]
                omega
            change signVal b * signVal (hSub I x) = _
            by_cases h : hSub I x = b
            · simp only [hiff.mp h, ↓reduceIte, h, signVal_mul_self]
              ring
            · have hne : hSub I x = !b := by
                rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                  rcases Bool.eq_false_or_eq_true (hSub I x) with hs | hs <;> simp_all
              simp only [mt hiff.mpr h, ↓reduceIte, hne, signVal_not]
              rw [mul_neg, signVal_mul_self]
              ring
          simp_rw [hvote, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
          congr 2
          -- Compute `𝔼_I[if r + 1 ≤ #{a | x (I a) = b} then 1 else 0] = B q` by fiberwise sum over
          -- `A`.
          have hprob_A (A : Finset (Fin k')) :
              (𝔼 I : Fin k' → Fin K,
                if (Finset.univ.filter fun a : Fin k' => x (I a) = b) = A then (1 : ℝ) else 0) =
              q ^ A.card * (1 - q) ^ (k' - A.card) := by
            have hpt (I : Fin k' → Fin K) :
                (if (Finset.univ.filter fun a : Fin k' => x (I a) = b) = A then (1 : ℝ) else 0) =
                  ∏ a : Fin k', if a ∈ A then (if x (I a) = b then 1 else 0)
                    else (if x (I a) ≠ b then 1 else 0) := by
              by_cases hA : (Finset.univ.filter fun a : Fin k' => x (I a) = b) = A
              · simp only [hA, ↓reduceIte]
                symm
                refine Finset.prod_eq_one fun a _ => ?_
                have ha : x (I a) = b ↔ a ∈ A := by
                  rw [← hA]; simp
                by_cases hm : a ∈ A
                · simp [hm, ha.mpr hm]
                · simp [hm, mt ha.mp hm]
              · simp only [hA, ↓reduceIte]
                symm
                have hex : ∃ a : Fin k', ¬ (x (I a) = b ↔ a ∈ A) := by
                  by_contra hall
                  push Not at hall
                  apply hA; ext a; simp [hall a]
                obtain ⟨a, ha⟩ := hex
                refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
                by_cases hm : a ∈ A
                · have hne : x (I a) ≠ b := fun h => ha ⟨fun _ => hm, fun _ => h⟩
                  simp [hm, hne]
                · have heq : x (I a) = b := by
                    by_contra hne
                    exact ha ⟨fun h' => absurd h' hne, fun hm' => absurd hm' hm⟩
                  simp [hm, heq]
            simp_rw [hpt]
            rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Nat.cast_prod,
              ← Fintype.prod_sum (fun (a : Fin k') (j : Fin K) =>
                if a ∈ A then (if x j = b then (1 : ℝ) else 0)
                else (if x j ≠ b then 1 else 0)),
              ← Finset.prod_div_distrib]
            simp_rw [Finset.sum_div]
            have hfac (a : Fin k') :
                (∑ j : Fin K, (if a ∈ A then (if x j = b then (1 : ℝ) else 0)
                  else (if x j ≠ b then 1 else 0)) / (Fintype.card (Fin K) : ℝ)) =
                if a ∈ A then q else 1 - q := by
              rw [← Finset.sum_div, Fintype.card_fin]
              by_cases hm : a ∈ A
              · simp only [hm, ↓reduceIte, Finset.sum_boole]; rfl
              · simp only [hm, ↓reduceIte, Finset.sum_boole]
                have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (fun j : Fin K => x j = b)
                simp only [Finset.card_univ, Fintype.card_fin] at hsplit
                have hspR : ((Finset.univ.filter fun j : Fin K => x j = b).card : ℝ) +
                    ((Finset.univ.filter fun j : Fin K => ¬ x j = b).card : ℝ) = (K : ℝ) := by
                  exact_mod_cast hsplit
                dsimp [q]
                have hK_ne : (K : ℝ) ≠ 0 := by positivity
                field_simp; linarith
            simp_rw [hfac, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
            congr 2
            have hcomp := Finset.card_filter_add_card_filter_not (s :=
              Finset.univ) (fun a : Fin k' => a ∈ A)
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
              Fintype.card_fin] at hcomp
            omega
          have hsum_A :
              (𝔼 I : Fin k' → Fin K,
                if r + 1 ≤ (Finset.univ.filter fun a : Fin k' => x (I a) =
                  b).card then (1 : ℝ) else 0) =
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin k') => r + 1 ≤ A.card),
                𝔼 I : Fin k' → Fin K,
                  if (Finset.univ.filter fun a : Fin k' => x (I a) = b) =
                    A then (1 : ℝ) else 0 := by
            rw [← Finset.expect_sum_comm]
            refine Finset.expect_congr rfl fun I _ => ?_
            set S := Finset.univ.filter fun a : Fin k' => x (I a) = b
            by_cases hS : r + 1 ≤ S.card
            · simp only [hS, ↓reduceIte]
              rw [Finset.sum_eq_single S]
              · simp
              · intro A _ hAS; simp only [Ne.symm hAS, ↓reduceIte]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hnot
            · simp only [hS, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun A hA => ?_
              have hne : S ≠ A := fun hEq => hS (hEq ▸ (Finset.mem_filter.mp hA).2)
              simp only [hne, ↓reduceIte]
          rw [hsum_A]
          simp_rw [hprob_A]
          -- Group fiberwise by `A.card = j ∈ Icc (r + 1) k'`.
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun A : Finset (Fin k') => A.card) (t := Finset.Icc (r + 1) (2 * r + 1))
            (fun A hA => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hA).2,
              (Finset.card_le_univ A).trans_eq (Fintype.card_fin k')⟩)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hconst : ∀ A ∈ (Finset.univ.filter fun A : Finset (Fin k') => r + 1 ≤
            A.card).filter
              (fun A => A.card = j), q ^ A.card * (1 - q) ^ (k' - A.card) =
              q ^ j * (1 - q) ^ (2 * r + 1 - j) := by
            intro A hA; rw [(Finset.mem_filter.mp hA).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hfilt :
              ((Finset.univ.filter fun A : Finset (Fin k') => r + 1 ≤ A.card).filter
                (fun A => A.card = j)) =
              Finset.powersetCard j (Finset.univ : Finset (Fin k')) := by
            ext A
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
              Finset.subset_univ]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_Icc.mp hj).1, h⟩⟩
          rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          dsimp [k']
          ring
        rw [hexp_eq, hq_eq]
        have hba := binom_maj_adv_ge r hp0 hp1
        simpa [B, k'] using hba
      -- Average over `x ~ H` using `prob_abs_sum_gt_ge_half`.
      have havg : 2 * γ ≤ 𝔼 I : Fin k' → Fin K, advantage H F (hSub I) := by
        have hswap : (𝔼 I : Fin k' → Fin K, advantage H F (hSub I)) =
            pmfExpect H (fun x => 𝔼 I : Fin k' → Fin K, signVal (F x) * signVal (hSub I x)) := by
          simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun I _ => by ring
        rw [hswap]
        have hprob := prob_abs_sum_gt_ge_half hK_pos H hH (Or.inl hK_odd)
        -- Pointwise lower bound: on `{|∑ x_j| ≥ c * √(K + 1) / 4}`, the inner expectation is `≥ 4 *
        -- γ`,
        -- and everywhere it is `≥ 0`!
        have hinner_ge (x : BitString K) :
            (if c * Real.sqrt ((K : ℝ) + 1) / 4 ≤ |∑ j : Fin K, signVal (x j)| then 4 * γ else 0) ≤
              𝔼 I : Fin k' → Fin K, signVal (F x) * signVal (hSub I x) := by
          have hpt := hpoint x
          set p := |∑ j : Fin K, signVal (x j)| / (K : ℝ)
          have hnn : 0 ≤ (1 / 4 : ℝ) * min (p * Real.sqrt (k' : ℝ)) 1 := by
            have : 0 ≤ p := by positivity
            exact mul_nonneg (by norm_num) (le_min (by positivity) zero_le_one)
          split_ifs with hx
          · refine le_trans ?_ hpt
            have hK_posR : (0 : ℝ) < (K : ℝ) := by positivity
            have hp_lb : c / (4 * Real.sqrt K) ≤ p := by
              dsimp [p]
              have h1 : c * Real.sqrt K / 4 ≤ |∑ j : Fin K, signVal (x j)| := by
                have := mul_le_mul_of_nonneg_left
                  (Real.sqrt_le_sqrt (show (K : ℝ) ≤ (K : ℝ) + 1 by linarith)) hc0.le
                linarith
              have hsq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hK_posR.le
              have hsp : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr hK_posR
              rw [le_div_iff₀ hK_posR]
              have : c / (4 * Real.sqrt K) * (K : ℝ) = c * Real.sqrt K / 4 := by
                field_simp; linarith
              linarith
            have hk'_lb : (64 * γ / c) * Real.sqrt K ≤ Real.sqrt (k' : ℝ) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ (64 * γ / c) * Real.sqrt K)]
              refine Real.sqrt_le_sqrt ?_
              rw [mul_pow, Real.sq_sqrt hK_posR.le]
              have hr_ge : (64 * γ / c) ^ 2 * (K : ℝ) / 2 ≤ (r : ℝ) := Nat.le_ceil _
              have hk'R : (k' : ℝ) = 2 * (r : ℝ) + 1 := by dsimp [k']; push_cast; ring
              linarith
            have hprod_lb : 16 * γ ≤ p * Real.sqrt (k' : ℝ) := by
              calc 16 * γ = (c / (4 * Real.sqrt K)) * ((64 * γ / c) * Real.sqrt K) := by
                    have hsp : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_posR).ne'
                    field_simp; ring
                _ ≤ p * Real.sqrt (k' : ℝ) :=
                  mul_le_mul hp_lb hk'_lb (by positivity) (by positivity)
            have hmin_lb : 16 * γ ≤ min (p * Real.sqrt (k' : ℝ)) 1 :=
              le_min hprod_lb (by linarith)
            linarith
          · exact hnn.trans hpt
        calc 2 * γ = (4 * γ) * (1 / 2) := by ring
          _ ≤ (4 * γ) * pmfProb H (fun x => c * Real.sqrt ((K : ℝ) + 1) / 4 ≤
            |∑ j : Fin K, signVal (x j)|) :=
              mul_le_mul_of_nonneg_left hprob (by positivity)
          _ = pmfExpect H (fun x =>
                if c * Real.sqrt ((K : ℝ) + 1) / 4 ≤
                  |∑ j : Fin K, signVal (x j)| then 4 * γ else 0) := by
              simp only [pmfProb_eq_sum, pmfExpect_eq_sum]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> ring
          _ ≤ pmfExpect H (fun x => 𝔼 I : Fin k' → Fin K, signVal (F x) * signVal (hSub I x)) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hinner_ge x) ENNReal.toReal_nonneg
      -- Pigeonhole over `I : Fin k' → Fin K`.
      have hexI : ∃ I : Fin k' → Fin K, 2 * γ ≤ advantage H F (hSub I) := by
        by_contra hall
        push Not at hall
        have hlt : (𝔼 I : Fin k' → Fin K, advantage H F (hSub I)) <
            𝔼 _I : Fin k' → Fin K, (2 * γ) :=
          Finset.expect_lt_expect (fun I _ => (hall I).le)
            ⟨fun _ => ⟨0, hK_pos⟩, Finset.mem_univ _, hall _⟩
        rw [Fintype.expect_const] at hlt
        linarith
      obtain ⟨I₀, hI₀⟩ := hexI
      refine ⟨hSub I₀, ?_, hsz I₀⟩
      rw [agreement_eq_half_mul_one_add_advantage]
      linarith

/-- Direct bridge to `Cslib.Circuits.Boolean.IsHardCoreMeasure`: for every density `c ∈ (0, 1]`,
every `γ ∈ (0, 1 / 2]`, and every `s : ℕ`, the function `F = Maj_{4s + 3}` of
`thm_impagliazzo_formal` is `0.99`-hard for De Morgan circuits of size `s`, yet admits NO
`IsHardCoreMeasure` of density `c` against circuits of size
`s' = ⌊476 * min (4s + 4) (2 * ((64 γ / c)² * (4s + 3)) + 4)⌋₊` with advantage `γ / 2`. -/
theorem not_isHardCoreMeasure_of_impagliazzo {c γ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (s : ℕ) :
    let K := 4 * s + 3
    let F : BooleanFunction K := majFun K
    let s' : ℕ := ⌊476 * min ((K : ℝ) + 1) (2 * ((64 * γ / c) ^ 2 * (K : ℝ)) + 4)⌋₊
    (∀ C : BooleanFunction K, complexity interpretation (single C) ≤ s →
      unifAgree F C ≤ 99 / 100) ∧
    (∀ M : BitString K → ℝ, ¬ IsHardCoreMeasure F s' c (γ / 2) M) := by
  intro K F s'
  obtain ⟨hhard, happrox⟩ := thm_impagliazzo_formal hc0 hc1 hγ0 hγ1 s
  refine ⟨hhard, fun M hM => ?_⟩
  -- Normalize `M` to a density-`c` PMF `H`.
  have hsum_pos : 0 < ∑ x : BitString K, M x :=
    lt_of_lt_of_le (by positivity) hM.mul_two_pow_le_sum
  have hM_nn : ∀ x : BitString K, 0 ≤ M x := fun x => (hM.mem_Icc x).1
  let H : PMF (BitString K) :=
    PMF.ofFintype (fun x => ENNReal.ofReal (M x / ∑ y, M y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hM_nn x) hsum_pos.le),
        ← Finset.sum_div, div_self hsum_pos.ne', ENNReal.ofReal_one])
  have hH_apply (x : BitString K) : (H x).toReal = M x / ∑ y, M y := by
    simp [H, ENNReal.toReal_ofReal (div_nonneg (hM_nn x) hsum_pos.le)]
  have hH_dens : HasDensity c H := by
    refine ⟨hc0, fun x => ?_⟩
    rw [hH_apply x, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    have hM1 : M x ≤ 1 := (hM.mem_Icc x).2
    have hmass : c * (2 : ℝ) ^ K ≤ ∑ y : BitString K, M y := hM.mul_two_pow_le_sum
    rw [div_le_div_iff₀ hsum_pos (by positivity)]
    calc M x * (c * (2 : ℝ) ^ K) ≤ 1 * (c * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ ≤ 1 * ∑ y : BitString K, M y := by linarith
  obtain ⟨C_F, hagr, hsz⟩ := happrox H hH_dens
  have hsz_nat : complexity interpretation (single C_F) ≤ s' := Nat.le_floor hsz
  have hle := hM.sum_agree_le C_F hsz_nat
  have hagr_eq : agreement H F C_F = (∑ x with C_F x = F x, M x) / ∑ y, M y := by
    simp only [agreement_eq_pmfProb, pmfProb_eq_sum]
    rw [Finset.sum_div]
    have h1 :
        (∑ x : BitString K, (H x).toReal * if C_F x = F x then (1 : ℝ) else 0) =
          ∑ x with C_F x = F x, (H x).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by simp
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => hH_apply x
  rw [hagr_eq, le_div_iff₀ hsum_pos] at hagr
  nlinarith

end Papers.arxiv_2409_11597
