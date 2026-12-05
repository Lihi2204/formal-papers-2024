module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Papers.arxiv_2408_09165.LipschitzErrataBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Counterexamples to Literal Semigroup Difference Bounds (`\label{eq18.1}` and `\label{eq29}`)

Constructs explicit `d = 1`, `α = 0` counterexamples refuting the literal missing-factor forms of
Proposition 3.3 (`\label{pro3.3}`, `main.tex:639-651`) and Proposition
(`\label{eq29}`, `main.tex:1034-1037`), under standard Lean axioms only:

* `Papers.arxiv_2408_09165.proposition_3_3_counterexample`: refutes literal `\label{eq18.1}` via
  `f(y) = exp (-y 0)`, `β = 1 / 400`, `t₀ = 16`.
* `Papers.arxiv_2408_09165.proposition_eq29_counterexample`: refutes literal `\label{eq29}` via
  `f(y) = exp (-4 * y 0)`, `β = 201 / 200`, `n = laguerreLipOrder (201 / 200) = 2`, `t₀ = 1 / 2`.

## Source correspondence

* Literal Proposition 3.3 (`main.tex:639-651`): `\label{eq18.1}`.
* Literal Proposition (`main.tex:1034-1037`): `\label{eq29}`.

## Formalization Notes

* Literal `\label{eq18.1}` omits the factor `1 / β` from `∫_0^t s^{-1 + β} ds`.
* Literal `\label{eq29}` omits the factor `n / β` from `∫_0^t n s^{β - 1} ds`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Computable Fixed-Point Evaluator for the `β = 201 / 200` Mesh -/

private def fpScale : ℕ := 1000000

private def natSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natSum f n + f n

private def expTerm (x : ℕ) : ℕ → ℕ
  | 0 => fpScale
  | j + 1 => expTerm x j * x / ((j + 1) * fpScale)

private def expLoAux (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (fpScale, fpScale)
  | j + 1 =>
      let p := expLoAux x j
      let t := p.2 * x / ((j + 1) * fpScale)
      (p.1 + t, t)

private def expLoScaled (x : ℕ) : ℕ :=
  (expLoAux x 6).1

private lemma expLoAux_eq (x : ℕ) :
    ∀ j : ℕ, (expLoAux x j).1 = natSum (expTerm x) (j + 1) ∧ (expLoAux x j).2 = expTerm x j
  | 0 => ⟨by simp [expLoAux, natSum, expTerm], rfl⟩
  | j + 1 => by
      obtain ⟨ih1, ih2⟩ := expLoAux_eq x j
      dsimp only [expLoAux, natSum, expTerm]
      rw [ih1, ih2]
      exact ⟨rfl, rfl⟩

private lemma expLoScaled_eq (x : ℕ) : expLoScaled x = natSum (expTerm x) 7 :=
  (expLoAux_eq x 6).1

private def expNegUbScaled (x : ℕ) : ℕ :=
  (fpScale * fpScale - 1) / expLoScaled x + 1

private def sqrtLoList : List ℕ :=
  [0, 1000000, 1414213, 1732050, 2000000, 2236067, 2449489, 2645751, 2828427, 3000000, 3162277,
    3316624, 3464101, 3605551, 3741657, 3872983, 4000000, 4123105, 4242640, 4358898, 4472135,
    4582575, 4690415, 4795831, 4898979, 5000000, 5099019, 5196152, 5291502, 5385164, 5477225]

private def sqrtLo (k : ℕ) : ℕ :=
  sqrtLoList.getD k 0

private def sqrtLoAllOk : ℕ → Bool
  | 0 => true
  | k + 1 => decide (sqrtLo k * sqrtLo k ≤ k * fpScale * fpScale) && sqrtLoAllOk k

private lemma sqrtLoAllOk_true : sqrtLoAllOk 31 = true := by decide

private def poly16Scaled (m : ℕ) : ℕ :=
  if m < 16 then (m + 1) * 4 ^ m * 5 ^ (15 - m) else 21 * 4 ^ 16

private def meshCoeffNum (k : ℕ) : ℕ :=
  (if k ≤ 16 then 2 * poly16Scaled k else 0) +
    (if 2 ≤ k then 2 * poly16Scaled (k - 2) else 0)

private def meshCoeffDen : ℕ := 5 ^ 17

private def meshCoeffUbList : List ℕ :=
  [80000, 128000, 233600, 291840, 317440, 321127, 310641, 291505, 267597, 241592, 215286,
    189838, 165958, 144037, 124245, 106609, 289216, 45036, 236439]

private def meshCoeffUb (k : ℕ) : ℕ :=
  meshCoeffUbList.getD k 0

private def meshCoeffUbAllOk : ℕ → Bool
  | 0 => true
  | k + 1 =>
      decide (meshCoeffNum k * fpScale ≤ meshCoeffUb k * meshCoeffDen) && meshCoeffUbAllOk k

private lemma meshCoeffUbAllOk_true : meshCoeffUbAllOk 19 = true := by decide

private def meshSumUb (a : ℕ) : ℕ :=
  natSum (fun k ↦ meshCoeffUb k * expNegUbScaled (a * sqrtLo k / fpScale)) 19

private def meshIntervalUbAux (S s b : ℕ) : ℕ :=
  let ubB := (b * s + S * S - 1) / (S * S)
  if S ≤ b then ubB else (ubB * 101 + 99) / 100

private def meshIntervalUb (a b : ℕ) : ℕ :=
  meshIntervalUbAux fpScale (meshSumUb a) b

private def meshTail : List ℕ :=
  [225000, 278000, 317000, 349000, 377000, 403000, 429000, 455000,
    484000, 516000, 555000, 605000, 673000, 776000, 951000, 1307000, 2230000, 2500000]

private def checkMeshPairs : List ℕ → Bool
  | a :: b :: rest => decide (meshIntervalUb a b ≤ 621072) && checkMeshPairs (b :: rest)
  | _ => true

private lemma checkMeshPairs_step {a b : ℕ} {rest : List ℕ}
    (h1 : meshIntervalUb a b ≤ 621072) (h2 : checkMeshPairs (b :: rest) = true) :
    checkMeshPairs (a :: b :: rest) = true := by
  simp only [checkMeshPairs, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

private lemma meshPair_00 : meshIntervalUb 142857 225000 ≤ 621072 := by decide
private lemma meshPair_01 : meshIntervalUb 225000 278000 ≤ 621072 := by decide
private lemma meshPair_02 : meshIntervalUb 278000 317000 ≤ 621072 := by decide
private lemma meshPair_03 : meshIntervalUb 317000 349000 ≤ 621072 := by decide
private lemma meshPair_04 : meshIntervalUb 349000 377000 ≤ 621072 := by decide
private lemma meshPair_05 : meshIntervalUb 377000 403000 ≤ 621072 := by decide
private lemma meshPair_06 : meshIntervalUb 403000 429000 ≤ 621072 := by decide
private lemma meshPair_07 : meshIntervalUb 429000 455000 ≤ 621072 := by decide
private lemma meshPair_08 : meshIntervalUb 455000 484000 ≤ 621072 := by decide
private lemma meshPair_09 : meshIntervalUb 484000 516000 ≤ 621072 := by decide
private lemma meshPair_10 : meshIntervalUb 516000 555000 ≤ 621072 := by decide
private lemma meshPair_11 : meshIntervalUb 555000 605000 ≤ 621072 := by decide
private lemma meshPair_12 : meshIntervalUb 605000 673000 ≤ 621072 := by decide
private lemma meshPair_13 : meshIntervalUb 673000 776000 ≤ 621072 := by decide
private lemma meshPair_14 : meshIntervalUb 776000 951000 ≤ 621072 := by decide
private lemma meshPair_15 : meshIntervalUb 951000 1307000 ≤ 621072 := by decide
private lemma meshPair_16 : meshIntervalUb 1307000 2230000 ≤ 621072 := by decide
private lemma meshPair_17 : meshIntervalUb 2230000 2500000 ≤ 621072 := by decide

private lemma checkMeshPairs_true : checkMeshPairs (142857 :: meshTail) = true :=
  checkMeshPairs_step meshPair_00 <| checkMeshPairs_step meshPair_01 <|
  checkMeshPairs_step meshPair_02 <| checkMeshPairs_step meshPair_03 <|
  checkMeshPairs_step meshPair_04 <| checkMeshPairs_step meshPair_05 <|
  checkMeshPairs_step meshPair_06 <| checkMeshPairs_step meshPair_07 <|
  checkMeshPairs_step meshPair_08 <| checkMeshPairs_step meshPair_09 <|
  checkMeshPairs_step meshPair_10 <| checkMeshPairs_step meshPair_11 <|
  checkMeshPairs_step meshPair_12 <| checkMeshPairs_step meshPair_13 <|
  checkMeshPairs_step meshPair_14 <| checkMeshPairs_step meshPair_15 <|
  checkMeshPairs_step meshPair_16 <| checkMeshPairs_step meshPair_17 rfl

private def lowerTermScaled (m : ℕ) : ℕ :=
  let cm := fpScale * 4 ^ m / 5 ^ (m + 1)
  let eub := expNegUbScaled (sqrtLo m / 2)
  let diff := fpScale - eub
  cm * diff * diff / (fpScale * fpScale)

private def lowerSumScaled : ℕ :=
  natSum (fun m ↦ if m = 0 then 0 else lowerTermScaled m) 31

private lemma lowerSumScaled_ge : 312900 ≤ lowerSumScaled := by decide

noncomputable section

/-! ### 2. Counterexample to Literal Proposition 3.3 -/

/-- **Refutation of literal Proposition 3.3 (`\label{pro3.3}`,
`main.tex:639-651`)**: for `d = 1`, `α = 0`, `β = 1 / 400`, `f(y) = exp (-y 0)`,
`f ∈ Lip_{1/400}(μ_0)`, yet `‖P_16^0 f - f‖_{L^∞(μ_0)} > A_{1/400}(f) * 16^{1/400}`. -/
theorem proposition_3_3_counterexample :
    ∃ f : (Fin 1 → ℝ) → ℝ, IsLaguerreLipschitz (fun _ ↦ 0) (1 / 400) f ∧ ∃ t > 0,
      ENNReal.ofReal (laguerreLipschitzConst (fun _ ↦ 0) (1 / 400) f * t ^ (1 / 400 : ℝ)) <
        eLpNorm (fun x ↦ poissonLaguerreSemigroup (fun _ ↦ 0) t f x - f x) ⊤
          (laguerreMeasureMulti (fun _ ↦ 0)) := by
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ := fun y ↦ Real.exp (-y 0)
  have hα : ∀ i, -1 < α i := fun _ ↦ by norm_num
  have hf_eq : f = fun y ↦ Real.exp (-1 * y 0) := funext fun y ↦ by simp [f]
  have hf_mem : MemLp f ⊤ (laguerreMeasureMulti α) := hf_eq ▸ memLp_top_exp_neg_mul zero_le_one
  have hord : laguerreLipOrder (1 / 400 : ℝ) = 1 := laguerreLipOrder_eq_one (by norm_num)
  have hbound :
      HasLaguerreDerivBound α (1 / 400) (laguerreLipOrder (1 / 400)) f (487 / 1000) := by
    rw [hord]; exact hasLaguerreDerivBound_exp_neg_one
  have hlip : IsLaguerreLipschitz α (1 / 400) f :=
    (isLaguerreLipschitz_def _ _ _).mpr ⟨hf_mem, 487 / 1000, hbound⟩
  have hA_le := laguerreLipschitzConst_le hbound
  have h16_le : (16 : ℝ) ^ (1 / 400 : ℝ) ≤ 101 / 100 := by
    have hpow : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ 100 := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 100) 100; norm_num at h ⊢
    have h2 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 101 / 100 := by
      simpa using rpow_one_div_le_of_le_pow (by norm_num) (by norm_num) (by norm_num : 0 < 100) hpow
    calc (16 : ℝ) ^ (1 / 400 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 400 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; norm_num
      _ ≤ 101 / 100 := h2
  have hB_le : laguerreLipschitzConst α (1 / 400) f * (16 : ℝ) ^ (1 / 400 : ℝ) < 499 / 1000 := by
    calc laguerreLipschitzConst α (1 / 400) f * (16 : ℝ) ^ (1 / 400 : ℝ)
        ≤ (487 / 1000) * (101 / 100) := mul_le_mul hA_le h16_le (by positivity) (by norm_num)
      _ < 499 / 1000 := by norm_num
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) (1 / 10000)
  have hU_sub : U ⊆ posOrthant 1 :=
    fun x hx ↦ mem_posOrthant_iff.mpr fun i ↦ (hx i (Set.mem_univ i)).1
  have hmeas : AEStronglyMeasurable (fun x ↦ poissonLaguerreSemigroup α 16 f x - f x)
      (laguerreMeasureMulti α) :=
    (memLp_top_poissonLaguerreSemigroup hα (by norm_num) hf_mem).aestronglyMeasurable.sub
      hf_mem.aestronglyMeasurable
  have hexp16 : Real.exp (-16) ≤ 1 / 10000 := by
    have h2 : (10000 : ℝ) ≤ Real.exp 16 := by
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 16
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
      linarith [show (10000 : ℝ) ≤ 2 ^ 16 by norm_num]
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  have hP16_le : ∀ x ∈ U, poissonLaguerreSemigroup α 16 f x ≤ 10001 / 20000 := by
    intro x hx; have hx_pos := hU_sub hx; have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx_pos 0
    rw [poissonLaguerreSemigroup_of_pos' α (by norm_num : (0 : ℝ) < 16)]
    have hi1 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * subordinatorDensity 16 s) (Set.Ioi 0) :=
      (integrableOn_subordinatorDensity (t := 16) (by norm_num)).const_mul _
    have hi2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (subordinatorDensity 16 s * Real.exp (-1 * s)))
        (Set.Ioi 0) :=
      (integrableOn_subordinatorDensity_mul_exp (t := 16) (a := 1) (by norm_num)
        zero_le_one).const_mul _
    have heq_split : Set.EqOn (fun s ↦ subordinatorDensity 16 s * (1 / 2 + Real.exp (-s) / 2))
        (fun s ↦ (1 / 2 : ℝ) * subordinatorDensity 16 s +
          (1 / 2 : ℝ) * (subordinatorDensity 16 s * Real.exp (-1 * s))) (Set.Ioi 0) :=
      fun s _ ↦ by dsimp only; rw [neg_one_mul]; ring
    have hmono : ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity 16 s * tExp 1 (x 0) s ≤
        ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity 16 s * (1 / 2 + Real.exp (-s) / 2) := by
      refine setIntegral_mono_on
        (integrableOn_subordinatorDensity_mul_tExp (t := 16) (by norm_num) zero_le_one hx0.le)
        ((hi1.add hi2).congr_fun (fun s hs ↦ (heq_split hs).symm) measurableSet_Ioi)
        measurableSet_Ioi fun s (hs : 0 < s) ↦ mul_le_mul_of_nonneg_left ?_
          (subordinatorDensity_nonneg 16 s)
      set r := Real.exp (-s); have hr0 : 0 < r := Real.exp_pos (-s)
      have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
      exact (tExp_le_inv zero_le_one hx0.le hs.le).trans
        (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith)
    have hP_eq : ∫ s in Set.Ioi (0 : ℝ),
          subordinatorDensity 16 s * laguerreHeatSemigroup α s f x =
        ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity 16 s * tExp 1 (x 0) s :=
      setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [laguerreHeatSemigroup_exp_neg_one_eq hs hx_pos]
    rw [hP_eq]
    refine hmono.trans ?_
    rw [setIntegral_congr_fun measurableSet_Ioi heq_split, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_subordinatorDensity_eq_one (by norm_num),
      integral_subordinatorDensity_mul_exp (by norm_num : (0 : ℝ) < 16) zero_le_one]
    norm_num; linarith
  refine ⟨f, hlip, 16, by norm_num, ?_⟩
  refine eLpNorm_top_gt_of_open_nonempty_posOrthant hα hmeas hU_sub
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    ⟨fun _ ↦ 1 / 20000, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
    (mul_nonneg (laguerreLipschitzConst_nonneg _ _ _) (by positivity)) hB_le fun x hx ↦ ?_
  have hx0 : x 0 < 1 / 10000 := (hx 0 (Set.mem_univ 0)).2
  have hfx : 9999 / 10000 ≤ f x := by
    have := Real.add_one_le_exp (-x 0); dsimp [f]; linarith
  have hPx := hP16_le x hx
  exact (by linarith : 499 / 1000 ≤ -(poissonLaguerreSemigroup α 16 f x - f x)).trans
    (neg_le_abs _)

/-! ### 3. Counterexample to Literal Proposition -/

private lemma natSum_eq_sum (f : ℕ → ℕ) :
    ∀ N : ℕ, (natSum f N : ℝ) = ∑ j ∈ Finset.range N, (f j : ℝ)
  | 0 => by simp [natSum]
  | n + 1 => by rw [natSum, Nat.cast_add, natSum_eq_sum f n, Finset.sum_range_succ]

private lemma natSum_ge_zero (f : ℕ → ℕ) : ∀ N : ℕ, 0 < N → f 0 ≤ natSum f N
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [natSum]
  | n + 2, _ => le_trans (natSum_ge_zero f (n + 1) (Nat.succ_pos _)) (Nat.le_add_right _ _)

private lemma le_ceil_div_mul (n d : ℕ) (hd : 0 < d) : n ≤ (n + d - 1) / d * d := by
  have h := Nat.div_add_mod (n + d - 1) d
  have hm := Nat.mod_lt (n + d - 1) hd
  rw [mul_comm] at h; omega

private lemma integrableOn_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    ∫ x in t, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrableOn_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma expTerm_div_le (x : ℕ) :
    ∀ j : ℕ, (expTerm x j : ℝ) / fpScale ≤ ((x : ℝ) / fpScale) ^ j / (j ! : ℝ)
  | 0 => by simp [expTerm, fpScale]
  | j + 1 => by
      have ih := expTerm_div_le x j
      have hdiv : (expTerm x (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * fpScale) ≤
          (expTerm x j : ℝ) * (x : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (expTerm x j * x) ((j + 1) * fpScale)
      have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have hfp : (0 : ℝ) < fpScale := by norm_num [fpScale]
      have h1 : (expTerm x (j + 1) : ℝ) / fpScale ≤
          ((expTerm x j : ℝ) / fpScale) * ((x : ℝ) / fpScale) / ((j + 1 : ℕ) : ℝ) := by
        calc (expTerm x (j + 1) : ℝ) / fpScale
            = ((expTerm x (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * fpScale)) /
                (fpScale * (((j + 1 : ℕ) : ℝ) * fpScale)) := by field_simp
          _ ≤ ((expTerm x j : ℝ) * (x : ℝ)) /
                (fpScale * (((j + 1 : ℕ) : ℝ) * fpScale)) :=
              div_le_div_of_nonneg_right hdiv (by positivity)
          _ = ((expTerm x j : ℝ) / fpScale) * ((x : ℝ) / fpScale) / ((j + 1 : ℕ) : ℝ) := by ring
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (x : ℝ) / fpScale)
      refine (div_le_div_of_nonneg_right h2 hj1.le).trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma fpScale_le_expLoScaled (x : ℕ) : fpScale ≤ expLoScaled x := by
  rw [expLoScaled_eq]
  simpa [expTerm] using natSum_ge_zero (expTerm x) 7 (by norm_num)

private lemma exp_neg_le_expNegUbScaled (x : ℕ) :
    Real.exp (-((x : ℝ) / fpScale)) ≤ (expNegUbScaled x : ℝ) / fpScale := by
  have he_pos : 0 < expLoScaled x :=
    lt_of_lt_of_le (by norm_num [fpScale]) (fpScale_le_expLoScaled x)
  have hfp : (0 : ℝ) < fpScale := by norm_num [fpScale]
  have hle_exp : (expLoScaled x : ℝ) / fpScale ≤ Real.exp ((x : ℝ) / fpScale) := by
    rw [expLoScaled_eq, natSum_eq_sum, Finset.sum_div]
    exact (Finset.sum_le_sum fun j _ ↦ expTerm_div_le x j).trans
      (Real.sum_le_exp_of_nonneg (by positivity) 7)
  have hdiv : (fpScale : ℝ) * fpScale ≤ (expNegUbScaled x : ℝ) * expLoScaled x := by
    have hnat : fpScale * fpScale ≤ expNegUbScaled x * expLoScaled x := by
      have hmod := Nat.div_add_mod (fpScale * fpScale - 1) (expLoScaled x)
      have hm := Nat.mod_lt (fpScale * fpScale - 1) he_pos
      have hfp0 : 0 < fpScale := by norm_num [fpScale]
      dsimp [expNegUbScaled]
      rw [mul_comm (expLoScaled x)] at hmod
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast hnat
  rw [Real.exp_neg]
  calc (Real.exp ((x : ℝ) / fpScale))⁻¹ ≤ ((expLoScaled x : ℝ) / fpScale)⁻¹ :=
        inv_anti₀ (by positivity) hle_exp
    _ ≤ (expNegUbScaled x : ℝ) / fpScale := by
        rw [inv_div, div_le_div_iff₀ (by exact_mod_cast he_pos) hfp]; linarith

private lemma expNegUbScaled_le_fpScale (x : ℕ) : expNegUbScaled x ≤ fpScale := by
  have he := fpScale_le_expLoScaled x
  have h1 : fpScale * fpScale ≤ expLoScaled x * fpScale := Nat.mul_le_mul_right fpScale he
  have hfp : 0 < fpScale := by norm_num [fpScale]
  have hlt : (fpScale * fpScale - 1) / expLoScaled x < fpScale :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) h1)
  dsimp [expNegUbScaled]; omega

private lemma sqrtLoAllOk_spec :
    ∀ N : ℕ, sqrtLoAllOk N = true → ∀ k < N, sqrtLo k * sqrtLo k ≤ k * fpScale * fpScale
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      simp only [sqrtLoAllOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact sqrtLoAllOk_spec n h.2 k hk'
      · exact h.1

private lemma sqrtLo_div_le_sqrt {k : ℕ} (hk : k ≤ 30) :
    (sqrtLo k : ℝ) / fpScale ≤ Real.sqrt k := by
  have hnat : sqrtLo k * sqrtLo k ≤ k * fpScale * fpScale :=
    sqrtLoAllOk_spec 31 sqrtLoAllOk_true k (by omega)
  have hr : ((sqrtLo k : ℝ) / fpScale) ^ 2 ≤ k := by
    rw [div_pow, div_le_iff₀ (by norm_num [fpScale])]
    have : (sqrtLo k : ℝ) * sqrtLo k ≤ (k : ℝ) * fpScale * fpScale := by exact_mod_cast hnat
    linarith
  exact Real.le_sqrt_of_sq_le hr

private lemma meshCoeffUbAllOk_spec :
    ∀ N : ℕ, meshCoeffUbAllOk N = true →
      ∀ k < N, meshCoeffNum k * fpScale ≤ meshCoeffUb k * meshCoeffDen
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      simp only [meshCoeffUbAllOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact meshCoeffUbAllOk_spec n h.2 k hk'
      · exact h.1

private lemma seven_rpow_one_div_200_le : (7 : ℝ) ^ (1 / 200 : ℝ) ≤ 101 / 100 := by
  have h25 : (128 / 100 : ℝ) ≤ (101 / 100 : ℝ) ^ 25 := by norm_num
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 128 / 100) h25 8
  have h200 : (7 : ℝ) ≤ (101 / 100 : ℝ) ^ 200 := by
    calc (7 : ℝ) ≤ (128 / 100 : ℝ) ^ 8 := by norm_num
      _ ≤ ((101 / 100 : ℝ) ^ 25) ^ 8 := h8
      _ = (101 / 100 : ℝ) ^ 200 := by ring
  simpa using rpow_one_div_le_of_le_pow (by norm_num) (by norm_num) (by norm_num : 0 < 200) h200

private lemma exists_pair_of_checkMeshPairs :
    ∀ (a : ℕ) (rest : List ℕ), checkMeshPairs (a :: rest) = true →
      ∀ last : ℕ, rest.getLast? = some last →
      ∀ t : ℝ, (a : ℝ) / fpScale ≤ t → t ≤ (last : ℝ) / fpScale →
        ∃ p q : ℕ, (p : ℝ) / fpScale ≤ t ∧ t ≤ (q : ℝ) / fpScale ∧ meshIntervalUb p q ≤ 621072
  | _, [], _, _, hlast, _, _, _ => by simp at hlast
  | a, b :: [], hchk, last, hlast, t, hat, htl => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      dsimp [checkMeshPairs] at hchk
      rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨a, b, hat, htl, hchk.1⟩
  | a, b :: c :: rest, hchk, last, hlast, t, hat, htl => by
      dsimp [checkMeshPairs] at hchk
      rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases le_or_gt t ((b : ℝ) / fpScale) with htb | hbt
      · exact ⟨a, b, hat, htb, hchk.1⟩
      · have hlast' : (c :: rest).getLast? = some last := by
          simpa [List.getLast?_cons_cons] using hlast
        exact exists_pair_of_checkMeshPairs b (c :: rest) hchk.2 last hlast' t hbt.le htl

private lemma sum_poly16_id (q : ℝ) : ∀ N : ℕ,
    (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * q ^ m) * (1 - q) ^ 2 =
      1 - ((N : ℝ) + 1 - (N : ℝ) * q) * q ^ N
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, add_mul, sum_poly16_id q n, Nat.cast_succ, pow_succ]; ring

private lemma inv_five_sub_four_mul_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (5 - 4 * r) ^ (-2 : ℤ) ≤
      ∑ m ∈ Finset.range 17, (poly16Scaled m : ℝ) / meshCoeffDen * r ^ m := by
  set q : ℝ := (4 / 5 : ℝ) * r
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := by dsimp [q]; linarith
  have h1q : 0 < 1 - q := by linarith
  have hsum := sum_poly16_id q 16
  norm_num at hsum
  have hpoly : 1 ≤ (∑ m ∈ Finset.range 16, ((m : ℝ) + 1) * q ^ m + 105 * q ^ 16) * (1 - q) ^ 2 := by
    rw [add_mul, hsum]
    have hdiff : 105 * (1 - q) ^ 2 - (17 - 16 * q) = (4 - 5 * q) * (22 - 21 * q) := by ring
    have hnn : 0 ≤ (4 - 5 * q) * (22 - 21 * q) := mul_nonneg (by linarith) (by linarith)
    nlinarith [pow_nonneg hq0 16]
  have hinv_q : (1 - q) ^ (-2 : ℤ) ≤
      ∑ m ∈ Finset.range 16, ((m : ℝ) + 1) * q ^ m + 105 * q ^ 16 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      inv_eq_one_div, div_le_iff₀ (sq_pos_of_pos h1q)]
    exact hpoly
  have h5_eq : (5 - 4 * r) ^ (-2 : ℤ) = (1 / 25 : ℝ) * (1 - q) ^ (-2 : ℤ) := by
    have h5q : 5 - 4 * r = 5 * (1 - q) := by dsimp [q]; ring
    simp only [h5q, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    field_simp [h1q.ne']; ring
  have hden : (meshCoeffDen : ℝ) = (5 : ℝ) ^ 17 := by norm_num [meshCoeffDen]
  have hrhs : ∑ m ∈ Finset.range 17, (poly16Scaled m : ℝ) / meshCoeffDen * r ^ m =
      (1 / 25 : ℝ) * (∑ m ∈ Finset.range 16, ((m : ℝ) + 1) * q ^ m + 105 * q ^ 16) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm16 : m < 16 := Finset.mem_range.mp hm
      simp only [poly16Scaled, hm16, ↓reduceIte]
      push_cast; rw [hden]
      have h5pow : (5 : ℝ) ^ (15 - m) * (5 : ℝ) ^ m = (5 : ℝ) ^ 15 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      dsimp [q]
      rw [mul_pow, div_pow, show (5 : ℝ) ^ 17 = 5 ^ 2 * 5 ^ 15 by norm_num, ← h5pow]
      field_simp; ring
    · simp only [poly16Scaled, show ¬(16 < 16) by omega, ↓reduceIte]
      push_cast; rw [hden]; dsimp [q]; rw [mul_pow, div_pow]; field_simp; ring
  rw [h5_eq, hrhs]
  exact mul_le_mul_of_nonneg_left hinv_q (by norm_num)

private lemma poly16_mul_two_add_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 + 2 * r ^ 2) / (5 - 4 * r) ^ 2 ≤
      ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * r ^ k := by
  have h1 := mul_le_mul_of_nonneg_left (inv_five_sub_four_mul_sq_le hr0 hr1)
    (by positivity : 0 ≤ 2 + 2 * r ^ 2)
  have hzpow : (2 + 2 * r ^ 2) * (5 - 4 * r) ^ (-2 : ℤ) = (2 + 2 * r ^ 2) / (5 - 4 * r) ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, div_eq_mul_inv]
  rw [hzpow] at h1
  refine h1.trans ?_
  let c : ℕ → ℝ := fun m ↦ (poly16Scaled m : ℝ) / meshCoeffDen
  have hreidx : (2 + 2 * r ^ 2) * ∑ m ∈ Finset.range 17, c m * r ^ m =
      ∑ k ∈ Finset.range 19, (meshCoeffNum k : ℝ) / meshCoeffDen * r ^ k := by
    have hsplit1 : ∑ k ∈ Finset.range 19,
        (if k ≤ 16 then (2 : ℝ) * c k else 0) * r ^ k = 2 * ∑ m ∈ Finset.range 17, c m * r ^ m := by
      rw [show (19 : ℕ) = 17 + 2 by norm_num, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range 2,
          (if 17 + x ≤ 16 then (2 : ℝ) * c (17 + x) else 0) * r ^ (17 + x) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
      rw [htail, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h)]
      ring
    have hsplit2 : ∑ k ∈ Finset.range 19,
        (if 2 ≤ k then (2 : ℝ) * c (k - 2) else 0) * r ^ k =
        2 * r ^ 2 * ∑ m ∈ Finset.range 17, c m * r ^ m := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_mul, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hle : 2 ≤ m + 1 + 1 := by omega
      simp only [hle, ↓reduceIte]
      rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 = m + 2 by omega, pow_add]
      ring
    calc (2 + 2 * r ^ 2) * ∑ m ∈ Finset.range 17, c m * r ^ m
        = 2 * ∑ m ∈ Finset.range 17, c m * r ^ m +
            2 * r ^ 2 * ∑ m ∈ Finset.range 17, c m * r ^ m := by ring
      _ = ∑ k ∈ Finset.range 19, (if k ≤ 16 then (2 : ℝ) * c k else 0) * r ^ k +
            ∑ k ∈ Finset.range 19, (if 2 ≤ k then (2 : ℝ) * c (k - 2) else 0) * r ^ k := by
          rw [hsplit1, hsplit2]
      _ = ∑ k ∈ Finset.range 19, (meshCoeffNum k : ℝ) / meshCoeffDen * r ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [meshCoeffNum]; push_cast [c]; split_ifs <;> ring
  rw [hreidx]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 k)
  have hdiv : (meshCoeffNum k * fpScale : ℝ) ≤ (meshCoeffUb k : ℝ) * meshCoeffDen := by
    exact_mod_cast meshCoeffUbAllOk_spec 19 meshCoeffUbAllOk_true k (Finset.mem_range.mp hk)
  rwa [div_le_div_iff₀ (by norm_num [meshCoeffDen]) (by norm_num [fpScale])]

private lemma abs_deriv_tExp_four_le {x₀ s : ℝ} (hx : 0 ≤ x₀) (hs : 0 ≤ s) :
    |deriv (tExp 4 x₀) s| ≤ (2 + 2 * Real.exp (-s) ^ 2) / (5 - 4 * Real.exp (-s)) ^ 2 := by
  rw [(hasDerivAt_tExp (by norm_num) hs).deriv]
  set r : ℝ := Real.exp (-s)
  set w : ℝ := 1 + 4 * (1 - r)
  set z : ℝ := 4 * r * x₀ / w
  have hr0 : 0 < r := Real.exp_pos (-s)
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hw_eq : w = 5 - 4 * r := by dsimp [w]; ring
  have hw1 : 1 ≤ w := by linarith
  have hz0 : 0 ≤ z := by positivity
  have hexpz0 : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hexpz1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0)
  have hz_exp : 5 * (z * Real.exp (-z)) ≤ 2 := by
    have he1 := Real.exp_one_gt_d9
    have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith [mul_exp_neg_le_inv_exp_one (z := z)]
  have hr_exp : 4 * r * Real.exp (-z) ≤ 2 + 2 * r ^ 2 := by
    have h4r : 4 * r ≤ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    exact (mul_le_of_le_one_right (by positivity) hexpz1).trans h4r
  have hze0 : 0 ≤ z * Real.exp (-z) := mul_nonneg hz0 hexpz0.le
  have hre0 : 0 ≤ r * Real.exp (-z) := mul_nonneg hr0.le hexpz0.le
  have hnum : |((1 + 4) * z - 4 * r) * Real.exp (-z)| ≤ 2 + 2 * r ^ 2 := by
    rw [show ((1 + 4) * z - 4 * r) * Real.exp (-z) =
        5 * (z * Real.exp (-z)) - 4 * r * Real.exp (-z) by ring, abs_le]
    constructor <;> nlinarith [sq_nonneg r]
  have hz_neg : -4 * r * x₀ / w = -z := by dsimp [z]; ring
  rw [hz_neg, ← hw_eq, abs_div, abs_of_pos (sq_pos_of_pos (by linarith : 0 < w))]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg w)

private lemma abs_deriv_tExp_four_le_four {x₀ s : ℝ} (hx : 0 ≤ x₀) (hs : 0 ≤ s) :
    |deriv (tExp 4 x₀) s| ≤ 4 := by
  refine (abs_deriv_tExp_four_le hx hs).trans ?_
  have hr1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  nlinarith [sq_nonneg (Real.exp (-s)), sq_nonneg (5 - 4 * Real.exp (-s))]

private lemma integrableOn_subordinatorDensity_mul_deriv_tExp4 {t x₀ : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x₀) :
    IntegrableOn (fun s ↦ subordinatorDensity t s * deriv (tExp 4 x₀) s) (Set.Ioi 0) := by
  refine ((integrableOn_subordinatorDensity ht).const_mul 4).mono' ?_ ?_
  · have hc : ContinuousOn (fun s ↦
        ((5 * (4 * Real.exp (-s) * x₀ / (5 - 4 * Real.exp (-s))) - 4 * Real.exp (-s)) *
            Real.exp (-4 * Real.exp (-s) * x₀ / (5 - 4 * Real.exp (-s)))) /
          (5 - 4 * Real.exp (-s)) ^ 2) (Set.Ioi 0) := by
      intro s (hs : 0 < s)
      have hw : 5 - 4 * Real.exp (-s) ≠ 0 := by
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
        linarith
      refine ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [hw]))
    have hm : AEStronglyMeasurable (deriv (tExp 4 x₀)) (volume.restrict (Set.Ioi 0)) := by
      refine (hc.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [(hasDerivAt_tExp (by norm_num) hs.le).deriv]
      rw [show (1 + 4 : ℝ) = 5 by norm_num,
        show 1 + 4 * (1 - Real.exp (-s)) = 5 - 4 * Real.exp (-s) by ring,
        show -4 * Real.exp (-s) * x₀ = -(4 * Real.exp (-s) * x₀) by ring]
    exact (measurable_subordinatorDensity t).aestronglyMeasurable.mul hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s)]
    nlinarith [subordinatorDensity_nonneg t s, abs_deriv_tExp_four_le_four hx hs.le]

private lemma integral_iteratedDeriv_two_mul_tExp {t x₀ : ℝ} (ht : 0 < t) (hx : 0 ≤ x₀) :
    ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s =
      -∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * deriv (tExp 4 x₀) s := by
  have hint_g2 := integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi ht
  have hv_int := integrableOn_subordinatorDensity_mul_deriv_tExp4 ht hx
  have hu_int : IntegrableOn
      (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s) (Set.Ioi 0) := by
    simpa only [sub_zero] using integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub
      (a := 4) (C := 0) hint_g2 (by norm_num) hx
  have hbd_zero : Tendsto (fun s ↦ subordinatorDensity t s * tExp 4 x₀ s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_subordinatorDensity_nhdsGT ht)
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s),
      abs_of_pos (tExp_pos (by norm_num) hs.le)]
    exact mul_le_of_le_one_right (subordinatorDensity_nonneg t s)
      (tExp_le_one (by norm_num) hx hs.le)
  have hbd_inf : Tendsto (fun s ↦ subordinatorDensity t s * tExp 4 x₀ s) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_subordinatorDensity_atTop ht)
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s),
      abs_of_pos (tExp_pos (by norm_num) hs.le)]
    exact mul_le_of_le_one_right (subordinatorDensity_nonneg t s)
      (tExp_le_one (by norm_num) hx hs.le)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (a' := 0) (b' := 0)
    (fun s hs ↦ hasDerivAt_subordinatorDensity_right ht hs)
    (fun s (hs : 0 < s) ↦
      (hasDerivAt_tExp (a := 4) (by norm_num) hs.le).differentiableAt.hasDerivAt)
    hv_int hu_int hbd_zero hbd_inf
  linarith

private lemma hasLaguerreDerivBound_exp_neg_four_small {t x₀ : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1 / 7) (hx0 : 0 ≤ x₀) :
    |∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s| ≤
      621072 / 1000000 * t ^ (-((2 : ℕ) : ℝ) + 201 / 200) := by
  rw [integral_iteratedDeriv_two_mul_tExp ht hx0, abs_neg]
  have hint_d := integrableOn_subordinatorDensity_mul_deriv_tExp4 ht hx0
  have hbd_int := abs_setIntegral_Ioi_le hint_d ((integrableOn_subordinatorDensity ht).mul_const 4)
    fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s)]
      exact mul_le_mul_of_nonneg_left (abs_deriv_tExp_four_le_four hx0 hs.le)
        (subordinatorDensity_nonneg t s)
  rw [integral_mul_const, integral_subordinatorDensity_eq_one ht, one_mul] at hbd_int
  have hpow : t ^ ((2 : ℝ) - 201 / 200) ≤ (1 / 7 : ℝ) * (101 / 100) := by
    have h7 : (1 / 7 : ℝ) ^ (199 / 200 : ℝ) = (1 / 7 : ℝ) * (7 : ℝ) ^ (1 / 200 : ℝ) := by
      rw [show (199 / 200 : ℝ) = 1 + -(1 / 200 : ℝ) by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    calc t ^ ((2 : ℝ) - 201 / 200) = t ^ (199 / 200 : ℝ) := by congr 1; norm_num
      _ ≤ (1 / 7 : ℝ) ^ (199 / 200 : ℝ) := Real.rpow_le_rpow ht.le ht1 (by norm_num)
      _ = (1 / 7 : ℝ) * (7 : ℝ) ^ (1 / 200 : ℝ) := h7
      _ ≤ (1 / 7 : ℝ) * (101 / 100) :=
          mul_le_mul_of_nonneg_left seven_rpow_one_div_200_le (by norm_num)
  refine abs_le_const_rpow_of_mul_le (k := 2) ht ?_
  rw [Nat.cast_ofNat]
  calc |∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * deriv (tExp 4 x₀) s| *
          t ^ ((2 : ℝ) - 201 / 200)
      ≤ 4 * ((1 / 7 : ℝ) * (101 / 100)) :=
        mul_le_mul hbd_int hpow (Real.rpow_pos_of_pos ht _).le (by norm_num)
    _ ≤ 621072 / 1000000 := by norm_num

private lemma hasLaguerreDerivBound_exp_neg_four_large {t x₀ : ℝ} (ht : 0 < t)
    (ht2 : 5 / 2 ≤ t) (hx0 : 0 ≤ x₀) :
    |∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s| ≤
      621072 / 1000000 * t ^ (-((2 : ℕ) : ℝ) + 201 / 200) := by
  have hint_g2 := integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi ht
  have hu_int : IntegrableOn
      (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s) (Set.Ioi 0) := by
    simpa only [sub_zero] using integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub
      (a := 4) (C := 0) hint_g2 (by norm_num) hx0
  have hint_sub : IntegrableOn (fun s ↦
      iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * (tExp 4 x₀ s - 1 / 5)) (Set.Ioi 0) :=
    integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub
      (a := 4) (C := 1 / 5) hint_g2 (by norm_num) hx0
  have hsub_eq : ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s =
      ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * (tExp 4 x₀ s - 1 / 5) := by
    have h0 : ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * (1 / 5 : ℝ) = 0 := by
      rw [integral_mul_const, integral_iteratedDeriv_two_subordinatorDensity_eq_zero ht, zero_mul]
    rw [show (∫ s in Set.Ioi (0 : ℝ),
          iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s) =
        (∫ s in Set.Ioi (0 : ℝ),
          iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s) -
          ∫ s in Set.Ioi (0 : ℝ),
            iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * (1 / 5 : ℝ) by rw [h0, sub_zero],
      ← integral_sub hu_int (hint_g2.mul_const _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hsub_eq]
  have hbd_int := abs_setIntegral_Ioi_le hint_sub (hint_g2.abs.mul_const (4 / 5)) fun s hs ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := tExp_pos (x₀ := x₀) (by norm_num : (0 : ℝ) ≤ 4) hs.le
    have := tExp_le_one (by norm_num : (0 : ℝ) ≤ 4) hx0 hs.le
    rw [abs_le]; constructor <;> linarith
  rw [integral_mul_const, integral_abs_iteratedDeriv_two_subordinatorDensity_eq ht] at hbd_int
  have hrt : Real.sqrt (54 / Real.pi) ≤ 415 / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]⟩
  have hexp32 : Real.exp (-(3 / 2 : ℝ)) ≤ 100 / 448 := by
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (448 / 100 : ℝ) ^ 2 ≤ Real.exp 1 ^ 3 := by
      calc (448 / 100 : ℝ) ^ 2 ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    have hsq : (448 / 100 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      refine (Real.le_sqrt_of_sq_le he3).trans_eq ?_
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hpow_t : t ^ ((2 : ℝ) - 201 / 200) / t ^ 2 ≤ 2 / 5 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht, show (2 : ℝ) - 201 / 200 - ↑(2 : ℕ) =
      -(201 / 200 : ℝ) by norm_num]
    calc t ^ (-(201 / 200 : ℝ)) ≤ (5 / 2 : ℝ) ^ (-(201 / 200 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) ht2 (by norm_num)
      _ ≤ (5 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 / 5 := by norm_num
  refine abs_le_const_rpow_of_mul_le (k := 2) ht ?_
  rw [Nat.cast_ofNat]
  calc |∫ s in Set.Ioi (0 : ℝ),
          iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * (tExp 4 x₀ s - 1 / 5)| *
          t ^ ((2 : ℝ) - 201 / 200)
      ≤ (2 * Real.sqrt (54 / Real.pi) * Real.exp (-(3 / 2 : ℝ)) / t ^ 2 * (4 / 5)) *
          t ^ ((2 : ℝ) - 201 / 200) :=
        mul_le_mul_of_nonneg_right hbd_int (Real.rpow_pos_of_pos ht _).le
    _ = (8 / 5) * Real.sqrt (54 / Real.pi) * Real.exp (-(3 / 2 : ℝ)) *
          (t ^ ((2 : ℝ) - 201 / 200) / t ^ 2) := by ring
    _ ≤ (8 / 5) * (415 / 100) * (100 / 448) * (2 / 5) := by gcongr
    _ ≤ 621072 / 1000000 := by norm_num

private lemma abs_integral_deriv_tExp4_le_meshSumUb {t x₀ : ℝ} {p : ℕ} (ht : 0 < t)
    (hx0 : 0 ≤ x₀) (hpt : (p : ℝ) / fpScale ≤ t) :
    |∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * deriv (tExp 4 x₀) s| ≤
      (meshSumUb p : ℝ) / fpScale ^ 2 := by
  have hint_d := integrableOn_subordinatorDensity_mul_deriv_tExp4 ht hx0
  have heq_sum : (fun s ↦ subordinatorDensity t s *
      ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * Real.exp (-((k : ℝ) * s))) =
      fun s ↦ ∑ k ∈ Finset.range 19, ((meshCoeffUb k : ℝ) / fpScale) *
        (subordinatorDensity t s * Real.exp (-(k : ℝ) * s)) := by
    ext s; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_mul]; ring
  have hint_terms : ∀ k ∈ Finset.range 19,
      IntegrableOn (fun s ↦ ((meshCoeffUb k : ℝ) / fpScale) *
        (subordinatorDensity t s * Real.exp (-(k : ℝ) * s))) (Set.Ioi 0) := fun k _ ↦
    (integrableOn_subordinatorDensity_mul_exp ht (Nat.cast_nonneg k)).const_mul _
  have hint_sum : IntegrableOn (fun s ↦ subordinatorDensity t s *
      ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * Real.exp (-((k : ℝ) * s)))
      (Set.Ioi 0) := by
    rw [heq_sum]; exact integrableOn_finset_sum_fun _ hint_terms
  have h1 : |∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * deriv (tExp 4 x₀) s| ≤
      ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s *
        ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * Real.exp (-((k : ℝ) * s)) := by
    refine abs_setIntegral_Ioi_le hint_d hint_sum fun s hs ↦ ?_
    rw [abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s)]
    refine mul_le_mul_of_nonneg_left ?_ (subordinatorDensity_nonneg t s)
    have hr0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have hr1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
    refine (abs_deriv_tExp_four_le hx0 hs.le).trans
      ((poly16_mul_two_add_sq_le hr0.le hr1).trans_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
  have h_eval : ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s *
        ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * Real.exp (-((k : ℝ) * s)) =
      ∑ k ∈ Finset.range 19, (meshCoeffUb k : ℝ) / fpScale * Real.exp (-t * Real.sqrt k) := by
    rw [heq_sum, integral_finset_sum_fun _ hint_terms]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_subordinatorDensity_mul_exp ht (Nat.cast_nonneg k)]
  have hsum_ub : ∑ k ∈ Finset.range 19,
        (meshCoeffUb k : ℝ) / fpScale * Real.exp (-t * Real.sqrt k) ≤
      (meshSumUb p : ℝ) / fpScale ^ 2 := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range 19) :
        (meshCoeffUb k : ℝ) / fpScale * Real.exp (-t * Real.sqrt k) ≤
          (meshCoeffUb k : ℝ) / fpScale *
            ((expNegUbScaled (p * sqrtLo k / fpScale) : ℝ) / fpScale) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hk30 : k ≤ 30 := by have := Finset.mem_range.mp hk; omega
      have hdiv : ((p * sqrtLo k / fpScale : ℕ) : ℝ) * fpScale ≤ (p : ℝ) * sqrtLo k := by
        exact_mod_cast Nat.div_mul_le_self (p * sqrtLo k) fpScale
      have harg : ((p * sqrtLo k / fpScale : ℕ) : ℝ) / fpScale ≤ t * Real.sqrt k := by
        have hfp : (0 : ℝ) < fpScale := by norm_num [fpScale]
        have hs1 : ((p * sqrtLo k / fpScale : ℕ) : ℝ) / fpScale ≤
            ((p : ℝ) / fpScale) * ((sqrtLo k : ℝ) / fpScale) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hfp (mul_pos hfp hfp)]
          linarith [mul_le_mul_of_nonneg_right hdiv hfp.le]
        exact hs1.trans (mul_le_mul hpt (sqrtLo_div_le_sqrt hk30) (by positivity) ht.le)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_expNegUbScaled _)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [meshSumUb, natSum_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
  exact (h1.trans_eq h_eval).trans hsum_ub

private lemma rpow_sub_exp_le_mesh_right {t : ℝ} {q : ℕ} (ht : 0 < t) (ht1 : 1 / 7 < t)
    (htq : t ≤ (q : ℝ) / fpScale) :
    t ^ ((2 : ℝ) - 201 / 200) ≤
      (q : ℝ) / fpScale * (if fpScale ≤ q then 1 else 101 / 100) := by
  have h199 : t ^ ((2 : ℝ) - 201 / 200) ≤ ((q : ℝ) / fpScale) ^ (199 / 200 : ℝ) := by
    rw [show (2 : ℝ) - 201 / 200 = 199 / 200 by norm_num]
    exact Real.rpow_le_rpow ht.le htq (by norm_num)
  refine h199.trans ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) / fpScale := lt_of_lt_of_le ht htq
  split_ifs with hqb
  · have h1 : (1 : ℝ) ≤ (q : ℝ) / fpScale := by
      rw [one_le_div (by norm_num [fpScale])]; exact_mod_cast hqb
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (199 / 200 : ℝ) ≤ 1)
  · have h7q : (1 / 7 : ℝ) ≤ (q : ℝ) / fpScale := le_trans ht1.le htq
    have hq_split : ((q : ℝ) / fpScale) ^ (199 / 200 : ℝ) =
        ((q : ℝ) / fpScale) * ((q : ℝ) / fpScale) ^ (-(1 / 200 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one ((q : ℝ) / fpScale)]
      rw [← Real.rpow_add hq_pos]; congr 1; norm_num
    have hq_neg : ((q : ℝ) / fpScale) ^ (-(1 / 200 : ℝ)) ≤ 101 / 100 := by
      calc ((q : ℝ) / fpScale) ^ (-(1 / 200 : ℝ)) ≤ (1 / 7 : ℝ) ^ (-(1 / 200 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h7q (by norm_num)
        _ = (7 : ℝ) ^ (1 / 200 : ℝ) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        _ ≤ 101 / 100 := seven_rpow_one_div_200_le
    rw [hq_split]; exact mul_le_mul_of_nonneg_left hq_neg hq_pos.le

private lemma meshIntervalUbAux_spec {S : ℕ} (hS : 0 < S) (s q : ℕ) :
    ((s : ℝ) / S ^ 2) *
        ((q : ℝ) / S * (if S ≤ q then 1 else 101 / 100)) ≤
      (meshIntervalUbAux S s q : ℝ) / S := by
  have hS_real : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS2 : 0 < S * S := Nat.mul_pos hS hS
  set ubB : ℕ := (q * s + S * S - 1) / (S * S)
  have hubB : (s : ℝ) / S ^ 2 * ((q : ℝ) / S) ≤ (ubB : ℝ) / S := by
    have hnat : (q * s : ℝ) ≤ (ubB : ℝ) * (S * S) := by
      exact_mod_cast le_ceil_div_mul (q * s) (S * S) hS2
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hS_real) hS_real) hS_real,
      show (ubB : ℝ) * ((S : ℝ) ^ 2 * S) = (ubB : ℝ) * ((S : ℝ) * S) * S by ring]
    exact (mul_le_mul_of_nonneg_right hnat hS_real.le).trans_eq' (by ring)
  dsimp only [meshIntervalUbAux]
  split_ifs with hqb
  · rw [mul_one]; exact hubB
  · have hub2 : (ubB * 101 : ℝ) ≤ ((ubB * 101 + 99) / 100 : ℕ) * 100 := by
      exact_mod_cast le_ceil_div_mul (ubB * 101) 100 (by norm_num)
    calc ((s : ℝ) / S ^ 2) * ((q : ℝ) / S * (101 / 100))
        = (((s : ℝ) / S ^ 2) * ((q : ℝ) / S)) * (101 / 100) := by ring
      _ ≤ ((ubB : ℝ) / S) * (101 / 100) := mul_le_mul_of_nonneg_right hubB (by norm_num)
      _ ≤ ((ubB * 101 + 99) / 100 : ℕ) / S := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS_real (by norm_num)) hS_real]
          calc (ubB : ℝ) * 101 * S
              ≤ (((ubB * 101 + 99) / 100 : ℕ) : ℝ) * 100 * S :=
                mul_le_mul_of_nonneg_right hub2 hS_real.le
            _ = (((ubB * 101 + 99) / 100 : ℕ) : ℝ) * (S * 100) := by ring

private lemma meshSumUb_mul_le_meshIntervalUb (p q : ℕ) :
    ((meshSumUb p : ℝ) / fpScale ^ 2) *
        ((q : ℝ) / fpScale * (if fpScale ≤ q then 1 else 101 / 100)) ≤
      (meshIntervalUb p q : ℝ) / fpScale :=
  meshIntervalUbAux_spec (by decide : 0 < fpScale) (meshSumUb p) q

private lemma hasLaguerreDerivBound_exp_neg_four_mesh {t x₀ : ℝ} (ht1 : 1 / 7 < t)
    (ht2 : t < 5 / 2) (hx0 : 0 ≤ x₀) :
    |∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 x₀ s| ≤
      621072 / 1000000 * t ^ (-((2 : ℕ) : ℝ) + 201 / 200) := by
  have ht : 0 < t := by linarith
  have hfp_eq : (fpScale : ℝ) = 1000000 := by norm_num [fpScale]
  have h17 : (142857 : ℝ) / fpScale ≤ t := by rw [hfp_eq]; linarith
  have h52 : t ≤ (2500000 : ℝ) / fpScale := by rw [hfp_eq]; linarith
  obtain ⟨p, q, hpt, htq, hpq⟩ := exists_pair_of_checkMeshPairs 142857
    meshTail checkMeshPairs_true 2500000 rfl t h17 h52
  rw [integral_iteratedDeriv_two_mul_tExp ht hx0, abs_neg]
  refine abs_le_const_rpow_of_mul_le (k := 2) ht ?_
  rw [Nat.cast_ofNat]
  calc |∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * deriv (tExp 4 x₀) s| *
          t ^ ((2 : ℝ) - 201 / 200)
      ≤ ((meshSumUb p : ℝ) / fpScale ^ 2) *
          ((q : ℝ) / fpScale * (if fpScale ≤ q then 1 else 101 / 100)) :=
        mul_le_mul (abs_integral_deriv_tExp4_le_meshSumUb ht hx0 hpt)
          (rpow_sub_exp_le_mesh_right ht ht1 htq) (Real.rpow_pos_of_pos ht _).le (by positivity)
    _ ≤ (meshIntervalUb p q : ℝ) / fpScale := meshSumUb_mul_le_meshIntervalUb p q
    _ ≤ 621072 / 1000000 := by
        have hle : (meshIntervalUb p q : ℝ) ≤ 621072 := by exact_mod_cast hpq
        rw [hfp_eq]; linarith

private lemma hasLaguerreDerivBound_exp_neg_four :
    HasLaguerreDerivBound (fun _ : Fin 1 ↦ 0) (201 / 200) 2
      (fun y : Fin 1 → ℝ ↦ Real.exp (-4 * y 0)) (621072 / 1000000) := by
  refine (hasLaguerreDerivBound_def _ _ _ _ _).mpr ⟨by norm_num, fun {t} ht {x} hx ↦ ?_⟩
  have hα : ∀ i : Fin 1, -1 < (fun _ : Fin 1 ↦ (0 : ℝ)) i := fun _ ↦ by norm_num
  have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
  rw [iteratedDeriv_poissonLaguerreSemigroup_eq_integral hα 2 ht
    (memLp_top_exp_neg_mul (a := 4) (by norm_num)) hx]
  have heq_tExp : Set.EqOn
      (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t *
        laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-4 * y 0)) x)
      (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t * tExp 4 (x 0) s)
      (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
    dsimp only; rw [laguerreHeatSemigroup_exp_neg_mul (by norm_num) hs hx, tExp_def]
  rw [setIntegral_congr_fun measurableSet_Ioi heq_tExp]
  rcases le_or_gt t (1 / 7 : ℝ) with ht1 | ht1
  · exact hasLaguerreDerivBound_exp_neg_four_small ht ht1 hx0.le
  · rcases le_or_gt (5 / 2 : ℝ) t with ht2 | ht2
    · exact hasLaguerreDerivBound_exp_neg_four_large ht ht2 hx0.le
    · exact hasLaguerreDerivBound_exp_neg_four_mesh ht1 ht2 hx0.le

/-- **Refutation of literal Proposition (`\label{eq29}`, `main.tex:1034-1037`)**:
for `d = 1`, `α = 0`, `β = 201 / 200`, `n = laguerreLipOrder (201 / 200) = 2`,
`f(y) = exp (-4 * y 0)`, `f ∈ Lip_{201/200}(μ_0)`, yet
`‖(P_{1/2}^0 - I)^n f‖_{L^∞(μ_0)} > A_{201/200}(f) * (1/2)^{201/200}`. -/
theorem proposition_eq29_counterexample :
    ∃ f : (Fin 1 → ℝ) → ℝ, IsLaguerreLipschitz (fun _ ↦ 0) (201 / 200) f ∧ ∃ t > 0,
      ENNReal.ofReal (laguerreLipschitzConst (fun _ ↦ 0) (201 / 200) f * t ^ (201 / 200 : ℝ)) <
        eLpNorm (fun x ↦ forwardDiff (laguerreLipOrder (201 / 200))
            (fun u ↦ poissonLaguerreSemigroup (fun _ ↦ 0) u f x) t 0)
          ⊤ (laguerreMeasureMulti (fun _ ↦ 0)) := by
  let α : Fin 1 → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ := fun y ↦ Real.exp (-4 * y 0)
  have hα : ∀ i, -1 < α i := fun _ ↦ by norm_num
  have horder : laguerreLipOrder (201 / 200 : ℝ) = 2 := by
    rw [laguerreLipOrder_def, show Nat.floor (201 / 200 : ℝ) = 1 from
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩]
  have hf_mem : MemLp f ⊤ (laguerreMeasureMulti α) := memLp_top_exp_neg_mul (by norm_num)
  have hbound : HasLaguerreDerivBound α (201 / 200) (laguerreLipOrder (201 / 200)) f
      (621072 / 1000000) := by
    rw [horder]; exact hasLaguerreDerivBound_exp_neg_four
  have hlip : IsLaguerreLipschitz α (201 / 200) f :=
    (isLaguerreLipschitz_def _ _ _).mpr ⟨hf_mem, 621072 / 1000000, hbound⟩
  have hA_le : laguerreLipschitzConst α (201 / 200) f ≤ 621072 / 1000000 :=
    laguerreLipschitzConst_le hbound
  have ht_pow : (1 / 2 : ℝ) ^ (201 / 200 : ℝ) ≤ 1 / 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 201 / 200)
  have hB_le : laguerreLipschitzConst α (201 / 200) f * (1 / 2 : ℝ) ^ (201 / 200 : ℝ) <
      312740 / 1000000 := by
    calc laguerreLipschitzConst α (201 / 200) f * (1 / 2 : ℝ) ^ (201 / 200 : ℝ)
        ≤ (621072 / 1000000) * (1 / 2) := mul_le_mul hA_le ht_pow (by positivity) (by norm_num)
      _ < 312740 / 1000000 := by norm_num
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) (1 / 100000)
  have hU_sub : U ⊆ posOrthant 1 :=
    fun x hx ↦ mem_posOrthant_iff.mpr fun i ↦ (hx i (Set.mem_univ i)).1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 1 / 200000, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hfd_eq (x : Fin 1 → ℝ) :
      forwardDiff 2 (fun u ↦ poissonLaguerreSemigroup α u f x) (1 / 2) 0 =
        poissonLaguerreSemigroup α 1 f x - 2 * poissonLaguerreSemigroup α (1 / 2) f x + f x := by
    rw [forwardDiff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]; ring
  have hmeas : AEStronglyMeasurable
      (fun x ↦ forwardDiff (laguerreLipOrder (201 / 200))
        (fun u ↦ poissonLaguerreSemigroup α u f x) (1 / 2) 0)
      (laguerreMeasureMulti α) := by
    rw [horder, show (fun x ↦ forwardDiff 2 (fun u ↦ poissonLaguerreSemigroup α u f x) (1 / 2) 0) =
        fun x ↦ poissonLaguerreSemigroup α 1 f x - 2 * poissonLaguerreSemigroup α (1 / 2) f x +
          f x from funext hfd_eq]
    exact (((memLp_top_poissonLaguerreSemigroup hα zero_le_one hf_mem).aestronglyMeasurable).sub
      (((memLp_top_poissonLaguerreSemigroup hα (by norm_num) hf_mem).aestronglyMeasurable).const_mul
        2)).add hf_mem.aestronglyMeasurable
  let P0 : ℝ → ℝ := fun t ↦ ∑' m : ℕ, (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * Real.exp (-t * Real.sqrt m)
  have hP0_sum (t : ℝ) (ht : 0 ≤ t) :
      Summable fun m : ℕ ↦ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * Real.exp (-t * Real.sqrt m) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
        (by norm_num : (4 / 5 : ℝ) < 1)).mul_left (1 / 5 : ℝ))
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
        (Real.sqrt_nonneg _)))
  have hP_close (t : ℝ) (ht : 0 < t) (x : Fin 1 → ℝ) (hx : x ∈ U) :
      |poissonLaguerreSemigroup α t f x - P0 t| ≤ 4 / 100000 := by
    have hx_pos := hU_sub hx
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx_pos 0
    have hx0_le : x 0 ≤ 1 / 100000 := (hx 0 (Set.mem_univ 0)).2.le
    have hP0_eq : P0 t =
        ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * (1 + 4 * (1 - Real.exp (-s)))⁻¹ := by
      simpa [P0, show (1 + (4 : ℝ))⁻¹ = 1 / 5 by norm_num,
        show (4 : ℝ) / (1 + 4) = 4 / 5 by norm_num] using
        (integral_subordinatorDensity_inv_one_add_eq (by norm_num : (0 : ℝ) < 4) ht).symm
    rw [poissonLaguerreSemigroup_of_pos' α ht, hP0_eq]
    have hint1 := integrableOn_subordinatorDensity_mul_tExp ht (a := 4) (by norm_num) hx0.le
    have hint2 : IntegrableOn
        (fun s ↦ subordinatorDensity t s * (1 + 4 * (1 - Real.exp (-s)))⁻¹) (Set.Ioi 0) := by
      refine (integrableOn_subordinatorDensity ht).mono' ?_ ?_
      · have hc : ContinuousOn (fun s ↦ (1 + 4 * (1 - Real.exp (-s)))⁻¹) (Set.Ioi 0) := by
          intro s (hs : 0 < s)
          have hw : 1 + 4 * (1 - Real.exp (-s)) ≠ 0 :=
            (lt_of_lt_of_le zero_lt_one (tExp_denom_ge_one (by norm_num) hs.le)).ne'
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [hw]))
        exact (measurable_subordinatorDensity t).aestronglyMeasurable.mul
          (hc.aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have h1w := tExp_denom_ge_one (a := 4) (by norm_num) hs.le
        rw [Real.norm_of_nonneg (mul_nonneg (subordinatorDensity_nonneg t s) (by positivity))]
        exact mul_le_of_le_one_right (subordinatorDensity_nonneg t s) (inv_le_one_of_one_le₀ h1w)
    have heq_f : Set.EqOn (fun s ↦ subordinatorDensity t s * laguerreHeatSemigroup α s f x)
        (fun s ↦ subordinatorDensity t s * tExp 4 (x 0) s) (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
      dsimp only; rw [laguerreHeatSemigroup_exp_neg_mul (by norm_num) hs hx_pos, tExp_def]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_f, ← integral_sub hint1 hint2]
    refine (abs_setIntegral_Ioi_le (g := fun s ↦ subordinatorDensity t s * (4 / 100000))
      (hint1.sub hint2) ((integrableOn_subordinatorDensity ht).mul_const (4 / 100000))
      fun s hs ↦ ?_).trans_eq ?_
    · rw [Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s)]
      refine mul_le_mul_of_nonneg_left ?_ (subordinatorDensity_nonneg t s)
      set r := Real.exp (-s); set w := 1 + 4 * (1 - r)
      have hw : 1 ≤ w := tExp_denom_ge_one (by norm_num) hs.le
      have hr0 : 0 < r := Real.exp_pos (-s)
      have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
      have hz0 : 0 ≤ 4 * r * x 0 / w := by positivity
      have hexp_diff : 1 - Real.exp (-(4 * r * x 0 / w)) ≤ 4 * r * x 0 / w := by
        linarith [Real.add_one_le_exp (-(4 * r * x 0 / w))]
      have hdiff_eq : |tExp 4 (x 0) s - w⁻¹| = w⁻¹ * (1 - Real.exp (-(4 * r * x 0 / w))) := by
        rw [tExp_def]; dsimp only [r, w]
        have harg : -4 * r * x 0 / w = -(4 * r * x 0 / w) := by ring
        rw [harg, show w⁻¹ * Real.exp (-(4 * r * x 0 / w)) - w⁻¹ =
            -(w⁻¹ * (1 - Real.exp (-(4 * r * x 0 / w)))) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0))))]
      rw [hdiff_eq]
      calc w⁻¹ * (1 - Real.exp (-(4 * r * x 0 / w))) ≤ 1 * (4 * r * x 0 / w) :=
            mul_le_mul (inv_le_one_of_one_le₀ hw) hexp_diff
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0))) zero_le_one
        _ = 4 * r * x 0 / w := one_mul _
        _ ≤ 4 * 1 * (1 / 100000) / 1 := by gcongr
        _ = 4 / 100000 := by norm_num
    · rw [integral_mul_const, integral_subordinatorDensity_eq_one ht, one_mul]
  have hP0_lb : 312900 / 1000000 ≤ P0 1 - 2 * P0 (1 / 2) + 1 := by
    have h1_sum : P0 0 = 1 := by
      have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
        (by norm_num : (4 / 5 : ℝ) < 1)).mul_left (1 / 5 : ℝ)
      simpa [P0] using hgeo.tsum_eq.trans (by norm_num)
    have hcomb : P0 1 - 2 * P0 (1 / 2) + 1 =
        ∑' m : ℕ, (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * (1 - Real.exp (-Real.sqrt m / 2)) ^ 2 := by
      rw [show P0 1 - 2 * P0 (1 / 2) + 1 = P0 1 - 2 * P0 (1 / 2) + P0 0 by rw [h1_sum]]
      dsimp only [P0]
      rw [← tsum_mul_left, ← (hP0_sum 1 zero_le_one).tsum_sub
          ((hP0_sum (1 / 2) (by norm_num)).mul_left 2),
        ← ((hP0_sum 1 zero_le_one).sub ((hP0_sum (1 / 2) (by norm_num)).mul_left 2)).tsum_add
          (hP0_sum 0 le_rfl)]
      refine tsum_congr fun m ↦ ?_
      have he1 : Real.exp (-(1 : ℝ) * Real.sqrt m) = Real.exp (-Real.sqrt m / 2) ^ 2 := by
        rw [neg_mul, one_mul, ← Real.exp_nat_mul]; congr 1; ring
      have he12 : Real.exp (-(1 / 2 : ℝ) * Real.sqrt m) = Real.exp (-Real.sqrt m / 2) := by
        congr 1; ring
      have he0 : Real.exp (-(0 : ℝ) * Real.sqrt m) = 1 := by simp
      rw [he1, he12, he0]; ring
    have hsum_sq : Summable fun m : ℕ ↦
        (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * (1 - Real.exp (-Real.sqrt m / 2)) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
          (by norm_num : (4 / 5 : ℝ) < 1)).mul_left (1 / 5 : ℝ))
      have h0 : 0 ≤ Real.exp (-Real.sqrt m / 2) := (Real.exp_pos _).le
      have h1 : Real.exp (-Real.sqrt m / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by norm_num))
      exact mul_le_of_le_one_right (by positivity) (by nlinarith)
    rw [hcomb]
    refine le_trans ?_ (hsum_sq.sum_le_tsum (Finset.range 31) fun _ _ ↦ by positivity)
    have hterm (m : ℕ) (hm : m ∈ Finset.range 31) :
        ((if m = 0 then 0 else lowerTermScaled m : ℕ) : ℝ) / fpScale ≤
          (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * (1 - Real.exp (-Real.sqrt m / 2)) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0.ne']
        have hm30 : m ≤ 30 := by have := Finset.mem_range.mp hm; omega
        have heub : Real.exp (-Real.sqrt m / 2) ≤
            (expNegUbScaled (sqrtLo m / 2) : ℝ) / fpScale := by
          have hdiv2 : ((sqrtLo m / 2 : ℕ) : ℝ) * 2 ≤ sqrtLo m := by
            exact_mod_cast Nat.div_mul_le_self (sqrtLo m) 2
          have harg : ((sqrtLo m / 2 : ℕ) : ℝ) / fpScale ≤ Real.sqrt m / 2 := by
            have hs := sqrtLo_div_le_sqrt hm30
            have hfp : (0 : ℝ) < fpScale := by norm_num [fpScale]
            calc ((sqrtLo m / 2 : ℕ) : ℝ) / fpScale ≤ ((sqrtLo m : ℝ) / fpScale) / 2 := by
                  rw [div_div, div_le_div_iff₀ hfp (by positivity)]; nlinarith
              _ ≤ Real.sqrt m / 2 := by linarith
          exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_expNegUbScaled _)
        have hdiff_le : ((fpScale - expNegUbScaled (sqrtLo m / 2) : ℕ) : ℝ) / fpScale ≤
            1 - Real.exp (-Real.sqrt m / 2) := by
          have hfp0 : (fpScale : ℝ) ≠ 0 := by norm_num [fpScale]
          rw [Nat.cast_sub (expNegUbScaled_le_fpScale (sqrtLo m / 2)), sub_div, div_self hfp0]
          linarith
        have hcm_le : ((fpScale * 4 ^ m / 5 ^ (m + 1) : ℕ) : ℝ) / fpScale ≤
            (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m := by
          have hdiv : ((fpScale * 4 ^ m / 5 ^ (m + 1) : ℕ) : ℝ) * (5 : ℝ) ^ (m + 1) ≤
              (fpScale : ℝ) * 4 ^ m := by
            exact_mod_cast Nat.div_mul_le_self (fpScale * 4 ^ m) (5 ^ (m + 1))
          rw [div_pow, show (1 / 5 : ℝ) * (4 ^ m / 5 ^ m) = 4 ^ m / 5 ^ (m + 1) by
              rw [pow_succ']; ring, div_le_div_iff₀ (by norm_num [fpScale]) (by positivity)]
          linarith
        have hterm_nat : ((lowerTermScaled m : ℕ) : ℝ) * (fpScale * fpScale) ≤
            ((fpScale * 4 ^ m / 5 ^ (m + 1) : ℕ) : ℝ) *
              ((fpScale - expNegUbScaled (sqrtLo m / 2) : ℕ) : ℝ) ^ 2 := by
          have hnat : lowerTermScaled m * (fpScale * fpScale) ≤
              (fpScale * 4 ^ m / 5 ^ (m + 1)) * (fpScale - expNegUbScaled (sqrtLo m / 2)) ^ 2 := by
            simpa only [lowerTermScaled, sq, mul_assoc] using
              Nat.div_mul_le_self ((fpScale * 4 ^ m / 5 ^ (m + 1)) *
                (fpScale - expNegUbScaled (sqrtLo m / 2)) *
                (fpScale - expNegUbScaled (sqrtLo m / 2))) (fpScale * fpScale)
          exact_mod_cast hnat
        have hfp : (0 : ℝ) < fpScale := by norm_num [fpScale]
        calc ((lowerTermScaled m : ℕ) : ℝ) / fpScale
            ≤ ((fpScale * 4 ^ m / 5 ^ (m + 1) : ℕ) : ℝ) / fpScale *
                (((fpScale - expNegUbScaled (sqrtLo m / 2) : ℕ) : ℝ) / fpScale) ^ 2 := by
              rw [div_pow, div_mul_div_comm,
                div_le_div_iff₀ hfp (mul_pos hfp (sq_pos_of_pos hfp))]
              have hsq : (fpScale : ℝ) * fpScale ^ 2 = (fpScale * fpScale) * fpScale := by ring
              rw [hsq, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hterm_nat hfp.le
          _ ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ m * (1 - Real.exp (-Real.sqrt m / 2)) ^ 2 := by
              gcongr
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← Finset.sum_div, ← natSum_eq_sum]
    change (312900 : ℝ) / 1000000 ≤ (lowerSumScaled : ℝ) / fpScale
    have hge : (312900 : ℝ) ≤ (lowerSumScaled : ℝ) := by exact_mod_cast lowerSumScaled_ge
    rw [show (fpScale : ℝ) = 1000000 by norm_num [fpScale]]; linarith
  refine ⟨f, hlip, 1 / 2, by norm_num, ?_⟩
  refine eLpNorm_top_gt_of_open_nonempty_posOrthant hα hmeas hU_sub hU_open hU_ne
    (mul_nonneg (laguerreLipschitzConst_nonneg _ _ _) (by positivity)) hB_le fun x hx ↦ ?_
  have hx0 : 0 < x 0 := (hx 0 (Set.mem_univ 0)).1
  have hx0_le : x 0 ≤ 1 / 100000 := (hx 0 (Set.mem_univ 0)).2.le
  have hf_close : |f x - 1| ≤ 4 / 100000 := by
    have h1 : 1 - 4 * x 0 ≤ Real.exp (-4 * x 0) := by linarith [Real.add_one_le_exp (-4 * x 0)]
    have h2 : Real.exp (-4 * x 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; dsimp [f]; constructor <;> linarith
  have hp1 := hP_close 1 zero_lt_one x hx
  have hp12 := hP_close (1 / 2) (by norm_num) x hx
  have h1' : (P0 1 - 2 * P0 (1 / 2) + 1) - (4 / 100000 + 2 * (4 / 100000) + 4 / 100000) ≤
      poissonLaguerreSemigroup α 1 f x - 2 * poissonLaguerreSemigroup α (1 / 2) f x + f x := by
    linarith [(abs_le.mp hp1).1, (abs_le.mp hp12).2, (abs_le.mp hf_close).1]
  rw [horder, hfd_eq x]
  exact le_trans (by linarith) (le_abs_self _)

end

end Papers.arxiv_2408_09165
