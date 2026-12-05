module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_02244.Multidistance.Basic

/-!
# Counterexamples to Sign-Mismatch Inequalities for Multidistance

Genuine-carrier counterexamples (proved under standard Lean axioms only) to the two literal
sign-mismatch inequalities involving entropic Ruzsa distance and multidistance under the paper's
additive Ruzsa distance convention `\eqref{ruzsa-def}`:
1. The literal statement of `Lemma \label{lem:ruzsa-multi}` (i) fails for two copies of the uniform
   distribution on $\{0, 1, 3\} \subset \mathbb{Z}/7\mathbb{Z}$, where the sumset has strictly
   smaller entropy than the difference set by $\frac{1}{3}\log(4/3)$.
2. The literal statement of `Lemma \label{lem:cool-dist-fact}` (iii) fails for two independent
   copies of the skewed distribution $\frac{19}{20}\delta_0 + \frac{1}{20}\delta_1$ on
   $\mathbb{Z}/5\mathbb{Z}$.

## Main declarations
- `Papers.arxiv_2404_02244.zmod7Uniform013PMF`: uniform distribution on
  $\{0, 1, 3\} \subset \mathbb{Z}/7\mathbb{Z}$.
- `Papers.arxiv_2404_02244.lem_ruzsa_multi_i_counterexample_zmod7`: explicit strict violation of
  the literal inequality of `Lemma \label{lem:ruzsa-multi}` (i) on $\mathbb{Z}/7\mathbb{Z}$.
- `Papers.arxiv_2404_02244.not_lem_ruzsa_multi_i_literal`: negation of the universally quantified
  literal statement of `Lemma \label{lem:ruzsa-multi}` (i).
- `Papers.arxiv_2404_02244.zmod5BernoulliPMF`: distribution
  $\frac{19}{20}\delta_0 + \frac{1}{20}\delta_1$ on $\mathbb{Z}/5\mathbb{Z}$.
- `Papers.arxiv_2404_02244.lem_cool_dist_fact_iii_counterexample_zmod5`: explicit strict violation
  of the literal inequality of `Lemma \label{lem:cool-dist-fact}` (iii) on $\mathbb{Z}/5\mathbb{Z}$.
- `Papers.arxiv_2404_02244.not_lem_cool_dist_fact_iii_literal`: negation of the universally
  quantified literal statement of `Lemma \label{lem:cool-dist-fact}` (iii).

## Source correspondence
- `main.tex`: `\eqref{ruzsa-def}` (`main.tex:189`),
  `Lemma \label{lem:ruzsa-multi}` (i) (`main.tex:376`),
  `Lemma \label{lem:cool-dist-fact}` (iii) (`main.tex:1067`).

## Formalization Notes
- Under the additive Ruzsa distance convention `\eqref{ruzsa-def}`, both
  `Lemma \label{lem:ruzsa-multi}` (i) (`main.tex:376`) and `Lemma \label{lem:cool-dist-fact}` (iii)
  (`main.tex:1067`) negate the second argument where the proof uses the unnegated argument. The
  unnegated statements and the sharp `3*`-relaxed negated statements are proved in
  `Multidistance/Basic.lean`; this module proves that the literal negated statements are false.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2404_02244

section Helpers

private lemma sum_zmod7 {M : Type*} [AddCommMonoid M] (f : ZMod 7 → M) :
    ∑ a : ZMod 7, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

private lemma sum_zmod5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    ∑ a : ZMod 5, f a = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private lemma zmod7_cases {P : ZMod 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ z : ZMod 7, P z := by
  intro z
  fin_cases z
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private lemma zmod5_cases {P : ZMod 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ z : ZMod 5, P z := by
  intro z
  fin_cases z
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma map_add_prod_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) (z : G) :
    ((p.prod q).map (fun x : G × G ↦ x.1 + x.2)) z = ∑ a : G, p a * q (z - a) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (z - a)]
  · simp [PMF.prod_apply]
  · intro b _ hb
    have hne : z ≠ a + b := fun h ↦ hb (eq_sub_of_add_eq' h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma map_add_prod_neg_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) (z : G) :
    ((p.prod (q.map Neg.neg)).map (fun x : G × G ↦ x.1 + x.2)) z = ∑ a : G, p a * q (a - z) := by
  classical
  rw [map_add_prod_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [PMF.map_apply, tsum_eq_single (a - z)]
  · simp [neg_sub]
  · intro b hb
    have hne : z - a ≠ -b := fun h ↦ hb (by rw [← neg_neg b, ← h, neg_sub])
    simp [hne]

private lemma map_add_prod_toReal {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) (z : G) :
    (((p.prod q).map (fun x : G × G ↦ x.1 + x.2)) z).toReal =
      ∑ a : G, (p a).toReal * (q (z - a)).toReal := by
  rw [map_add_prod_apply, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top _)
    (q.apply_ne_top _))]
  simp_rw [ENNReal.toReal_mul]

private lemma map_add_prod_neg_toReal {G : Type*} [AddCommGroup G] [Fintype G]
    (p q : PMF G) (z : G) :
    (((p.prod (q.map Neg.neg)).map (fun x : G × G ↦ x.1 + x.2)) z).toReal =
      ∑ a : G, (p a).toReal * (q (a - z)).toReal := by
  rw [map_add_prod_neg_apply, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top _)
    (q.apply_ne_top _))]
  simp_rw [ENNReal.toReal_mul]

private lemma map_sum_prodFinsetPMF_fin2 {G : Type*} [AddCommGroup G] [Finite G]
    (p : PMF G) :
    (prodFinsetPMF (fun _ : Fin 2 ↦ isFinSupp_of_finite p)).map
        (fun x : Fin 2 → G ↦ ∑ i, x i) =
      (p.prod p).map (fun x : G × G ↦ x.1 + x.2) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine PMF.ext fun z ↦ ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  let e : (Fin 2 → G) ≃ G × G :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun x i ↦ if i = 0 then x.1 else x.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, prodFinsetPMF_apply, Fin.prod_univ_two,
    PMF.prod_apply]

private lemma multidistPMF_const_fin2 {G : Type*} [AddCommGroup G] [Finite G]
    (p : PMF G) :
    multidistPMF (fun _ : Fin 2 ↦ p) =
      entropyPMF ((p.prod p).map (fun x : G × G ↦ x.1 + x.2)) - entropyPMF p := by
  rw [multidistPMF_eq (fun _ ↦ isFinSupp_of_finite p), map_sum_prodFinsetPMF_fin2]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two]
  ring

private lemma ruzsaDistPMF_self_neg {G : Type*} [AddCommGroup G] [Finite G]
    (p : PMF G) :
    ruzsaDistPMF p (p.map Neg.neg) =
      entropyPMF ((p.prod (p.map Neg.neg)).map (fun x : G × G ↦ x.1 + x.2)) - entropyPMF p := by
  rw [ruzsaDistPMF_def, entropyPMF_map_of_injOn (isFinSupp_of_finite p) neg_injective.injOn]
  ring

private lemma negMulLog_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a / b) = (a / b) * Real.log b - (a / b) * Real.log a := by
  rw [Real.negMulLog, Real.log_div ha.ne' hb.ne']
  ring

end Helpers

section ZMod7Counterexample

private lemma zmod7Uniform013_sum_eq_one :
    (∑ x : ZMod 7, if x ∈ ({0, 1, 3} : Finset (ZMod 7)) then (3 : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [sum_zmod7]
  simp +decide only [↓reduceIte, add_zero]
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel h3 h3t

/-- Uniform probability mass function on $\{0, 1, 3\} \subset \mathbb{Z}/7\mathbb{Z}$. -/
def zmod7Uniform013PMF : PMF (ZMod 7) :=
  PMF.ofFintype (fun x : ZMod 7 ↦ if x ∈ ({0, 1, 3} : Finset (ZMod 7)) then (3 : ℝ≥0∞)⁻¹ else 0)
    zmod7Uniform013_sum_eq_one

/-- Pointwise evaluation of `zmod7Uniform013PMF`. -/
@[simp]
theorem zmod7Uniform013PMF_apply (x : ZMod 7) :
    zmod7Uniform013PMF x = if x ∈ ({0, 1, 3} : Finset (ZMod 7)) then (3 : ℝ≥0∞)⁻¹ else 0 := by
  rw [zmod7Uniform013PMF, PMF.ofFintype_apply]

private lemma zmod7Uniform013PMF_toReal (x : ZMod 7) :
    (zmod7Uniform013PMF x).toReal =
      if x ∈ ({0, 1, 3} : Finset (ZMod 7)) then (1 : ℝ) / 3 else 0 := by
  rw [zmod7Uniform013PMF_apply]
  split_ifs <;> norm_num

private lemma zmod7_toReal_sum_values (z : ZMod 7) :
    (((zmod7Uniform013PMF.prod zmod7Uniform013PMF).map
        (fun x : ZMod 7 × ZMod 7 ↦ x.1 + x.2)) z).toReal =
      if z = 5 then 0
      else if z = 1 ∨ z = 3 ∨ z = 4 then (2 : ℝ) / 9
      else 1 / 9 := by
  rw [map_add_prod_toReal, sum_zmod7]
  revert z
  refine zmod7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp +decide only [zmod7Uniform013PMF_toReal, ↓reduceIte]
      norm_num

private lemma zmod7_toReal_diff_values (z : ZMod 7) :
    (((zmod7Uniform013PMF.prod (zmod7Uniform013PMF.map Neg.neg)).map
        (fun x : ZMod 7 × ZMod 7 ↦ x.1 + x.2)) z).toReal =
      if z = 0 then (1 : ℝ) / 3 else 1 / 9 := by
  rw [map_add_prod_neg_toReal, sum_zmod7]
  revert z
  refine zmod7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp +decide only [zmod7Uniform013PMF_toReal, ↓reduceIte]
      norm_num

private lemma entropyPMF_zmod7_sum :
    entropyPMF ((zmod7Uniform013PMF.prod zmod7Uniform013PMF).map
        (fun x : ZMod 7 × ZMod 7 ↦ x.1 + x.2)) =
      Real.log 9 - (2 / 3 : ℝ) * Real.log 2 := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp), sum_zmod7]
  simp +decide only [zmod7_toReal_sum_values, ↓reduceIte, Real.negMulLog_zero]
  rw [negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num), Real.log_one]
  ring

private lemma entropyPMF_zmod7_diff :
    entropyPMF ((zmod7Uniform013PMF.prod (zmod7Uniform013PMF.map Neg.neg)).map
        (fun x : ZMod 7 × ZMod 7 ↦ x.1 + x.2)) =
      Real.log 9 - (1 / 3 : ℝ) * Real.log 3 := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp), sum_zmod7]
  simp +decide only [zmod7_toReal_diff_values, ↓reduceIte]
  rw [negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num), Real.log_one]
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Explicit counterexample on $\mathbb{Z}/7\mathbb{Z}$ to the literal inequality of
`\label{lem:ruzsa-multi}` (i): taking two copies of the uniform distribution on $\{0, 1, 3\}$
yields a strict violation of the negated-argument bound by $\frac{2}{3}\log(4/3)$. -/
theorem lem_ruzsa_multi_i_counterexample_zmod7 :
    ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) *
        multidistRV zmod7Uniform013PMF (fun (_ : Fin 2) ↦ (id : ZMod 7 → ZMod 7)) <
      ∑ _p ∈ Finset.offDiag (Finset.univ : Finset (Fin 2)),
        ruzsaDistRV zmod7Uniform013PMF (id : ZMod 7 → ZMod 7)
          zmod7Uniform013PMF (fun ω ↦ -(id : ZMod 7 → ZMod 7) ω) := by
  have hoff : (Finset.offDiag (Finset.univ : Finset (Fin 2))).card = 2 := by decide
  have hsum :
      ∑ _p ∈ Finset.offDiag (Finset.univ : Finset (Fin 2)),
          ruzsaDistRV zmod7Uniform013PMF (id : ZMod 7 → ZMod 7)
            zmod7Uniform013PMF (fun ω ↦ -(id : ZMod 7 → ZMod 7) ω) =
        2 * ruzsaDistPMF zmod7Uniform013PMF (zmod7Uniform013PMF.map Neg.neg) := by
    rw [Finset.sum_const, hoff, nsmul_eq_mul, Nat.cast_ofNat, ruzsaDistRV_def, PMF.map_id]
    rfl
  have hmulti :
      multidistRV zmod7Uniform013PMF (fun (_ : Fin 2) ↦ (id : ZMod 7 → ZMod 7)) =
        multidistPMF (fun _ : Fin 2 ↦ zmod7Uniform013PMF) := by
    rw [multidistRV_apply]
    simp only [PMF.map_id]
  rw [hsum, hmulti, multidistPMF_const_fin2, ruzsaDistPMF_self_neg, entropyPMF_zmod7_sum,
    entropyPMF_zmod7_diff]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hlog : Real.log 3 < 2 * Real.log 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Negation of the literal universally quantified statement of `\label{lem:ruzsa-multi}` (i)
under the additive Ruzsa distance convention `\eqref{ruzsa-def}`. -/
theorem not_lem_ruzsa_multi_i_literal :
    ¬ (∀ {G : Type} [AddCommGroup G] {Ω ι : Type} [Fintype ι] [DecidableEq ι]
      (_hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (_hP : IsFinSupp P) (X : ι → Ω → G),
      ∑ p ∈ Finset.offDiag (Finset.univ : Finset ι),
          ruzsaDistRV P (X p.1) P (fun ω ↦ -X p.2 ω) ≤
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) * multidistRV P X) := by
  intro h
  have hle := h (G := ZMod 7) (Ω := ZMod 7) (ι := Fin 2) (by decide)
    (P := zmod7Uniform013PMF) (isFinSupp_of_finite zmod7Uniform013PMF)
    (fun _ ↦ (id : ZMod 7 → ZMod 7))
  exact not_lt_of_ge hle lem_ruzsa_multi_i_counterexample_zmod7

end ZMod7Counterexample

section ZMod5Counterexample

private lemma zmod5Bernoulli_sum_eq_one :
    (∑ x : ZMod 5,
      if x = 0 then (19 : ℝ≥0∞) / 20 else if x = 1 then (1 : ℝ≥0∞) / 20 else 0) = 1 := by
  rw [sum_zmod5]
  simp +decide only [↓reduceIte, add_zero]
  rw [← ENNReal.add_div, show (19 : ℝ≥0∞) + 1 = 20 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Skewed two-point probability mass function $\frac{19}{20}\delta_0 + \frac{1}{20}\delta_1$ on
$\mathbb{Z}/5\mathbb{Z}$. -/
def zmod5BernoulliPMF : PMF (ZMod 5) :=
  PMF.ofFintype
    (fun x : ZMod 5 ↦ if x = 0 then (19 : ℝ≥0∞) / 20 else if x = 1 then (1 : ℝ≥0∞) / 20 else 0)
    zmod5Bernoulli_sum_eq_one

/-- Pointwise evaluation of `zmod5BernoulliPMF`. -/
@[simp]
theorem zmod5BernoulliPMF_apply (x : ZMod 5) :
    zmod5BernoulliPMF x =
      if x = 0 then (19 : ℝ≥0∞) / 20 else if x = 1 then (1 : ℝ≥0∞) / 20 else 0 := by
  rw [zmod5BernoulliPMF, PMF.ofFintype_apply]

private lemma zmod5BernoulliPMF_toReal (x : ZMod 5) :
    (zmod5BernoulliPMF x).toReal =
      if x = 0 then (19 : ℝ) / 20 else if x = 1 then 1 / 20 else 0 := by
  rw [zmod5BernoulliPMF_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

private def zmod5Conv : PMF (ZMod 5) :=
  (zmod5BernoulliPMF.prod zmod5BernoulliPMF).map (fun x : ZMod 5 × ZMod 5 ↦ x.1 + x.2)

private lemma zmod5Conv_toReal_values (z : ZMod 5) :
    (zmod5Conv z).toReal =
      if z = 0 then (361 : ℝ) / 400
      else if z = 1 then 38 / 400
      else if z = 2 then 1 / 400
      else 0 := by
  rw [zmod5Conv, map_add_prod_toReal, sum_zmod5]
  revert z
  refine zmod5_cases ?_ ?_ ?_ ?_ ?_ <;>
    · simp +decide only [zmod5BernoulliPMF_toReal, ↓reduceIte]
      norm_num

private lemma zmod5Diff_toReal_values (z : ZMod 5) :
    (((zmod5Conv.prod (zmod5Conv.map Neg.neg)).map
        (fun x : ZMod 5 × ZMod 5 ↦ x.1 + x.2)) z).toReal =
      if z = 0 then (131766 : ℝ) / 160000
      else if z = 1 ∨ z = 4 then 13756 / 160000
      else 361 / 160000 := by
  rw [map_add_prod_neg_toReal, sum_zmod5]
  revert z
  refine zmod5_cases ?_ ?_ ?_ ?_ ?_ <;>
    · simp +decide only [zmod5Conv_toReal_values, ↓reduceIte]
      norm_num

private lemma entropyPMF_zmod5Bernoulli :
    entropyPMF zmod5BernoulliPMF = Real.log 20 - (19 / 20 : ℝ) * Real.log 19 := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp), sum_zmod5]
  simp +decide only [zmod5BernoulliPMF_toReal, ↓reduceIte, Real.negMulLog_zero]
  rw [negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num), Real.log_one]
  ring

private lemma entropyPMF_zmod5Conv :
    entropyPMF zmod5Conv =
      2 * Real.log 20 - (19 / 10 : ℝ) * Real.log 19 - (19 / 200 : ℝ) * Real.log 2 := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp), sum_zmod5]
  simp +decide only [zmod5Conv_toReal_values, ↓reduceIte, Real.negMulLog_zero]
  rw [negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num), Real.log_one]
  have hlog400 : Real.log 400 = 2 * Real.log 20 := by
    rw [show (400 : ℝ) = 20 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog361 : Real.log 361 = 2 * Real.log 19 := by
    rw [show (361 : ℝ) = 19 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog38 : Real.log 38 = Real.log 2 + Real.log 19 := by
    rw [show (38 : ℝ) = 2 * 19 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog400, hlog361, hlog38]
  ring

private lemma entropyPMF_zmod5Diff :
    entropyPMF ((zmod5Conv.prod (zmod5Conv.map Neg.neg)).map
        (fun x : ZMod 5 × ZMod 5 ↦ x.1 + x.2)) =
      4 * Real.log 20 - (152761 / 40000 : ℝ) * Real.log 19 - (3439 / 20000 : ℝ) * Real.log 2 -
        (3439 / 20000 : ℝ) * Real.log (362 / 361) -
        (65883 / 80000 : ℝ) * Real.log (131766 / 130321) := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp), sum_zmod5]
  simp +decide only [zmod5Diff_toReal_values, ↓reduceIte]
  rw [negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num),
    negMulLog_div_pos (by norm_num) (by norm_num)]
  have hlog160k : Real.log 160000 = 4 * Real.log 20 := by
    rw [show (160000 : ℝ) = 20 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog361 : Real.log 361 = 2 * Real.log 19 := by
    rw [show (361 : ℝ) = 19 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog13756 : Real.log 13756 = Real.log 2 + 3 * Real.log 19 + Real.log (362 / 361) := by
    have hmul : (13756 : ℝ) = (2 * (19 : ℝ) ^ (3 : ℕ)) * (362 / 361) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog131766 : Real.log 131766 = 4 * Real.log 19 + Real.log (131766 / 130321) := by
    have hmul : (131766 : ℝ) = (19 : ℝ) ^ (4 : ℕ) * (131766 / 130321) := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hlog160k, hlog361, hlog13756, hlog131766]
  ring

/-- Explicit counterexample on $\mathbb{Z}/5\mathbb{Z}$ to the literal inequality of
`\label{lem:cool-dist-fact}` (iii): taking two independent copies of
$\frac{19}{20}\delta_0 + \frac{1}{20}\delta_1$ yields a strict violation of the negated-argument
bound. -/
theorem lem_cool_dist_fact_iii_counterexample_zmod5 :
    2 * multidistRV
        (prodFinsetPMF (fun _ : Fin 2 ↦ isFinSupp_of_finite zmod5BernoulliPMF))
        (fun (i : Fin 2) (ω : Fin 2 → ZMod 5) ↦ ω i) <
      ruzsaDistRV
        (prodFinsetPMF (fun _ : Fin 2 ↦ isFinSupp_of_finite zmod5BernoulliPMF))
        (fun ω ↦ ∑ i : Fin 2, ω i)
        (prodFinsetPMF (fun _ : Fin 2 ↦ isFinSupp_of_finite zmod5BernoulliPMF))
        (fun ω ↦ -(∑ i : Fin 2, ω i)) := by
  let hp : ∀ _ : Fin 2, IsFinSupp zmod5BernoulliPMF := fun _ ↦ isFinSupp_of_finite _
  let P : PMF (Fin 2 → ZMod 5) := prodFinsetPMF hp
  have hmarg : ∀ i : Fin 2, P.map (fun ω ↦ ω i) = zmod5BernoulliPMF :=
    fun i ↦ prodFinsetPMF_map_eval hp i
  have hW : P.map (fun ω ↦ ∑ i : Fin 2, ω i) = zmod5Conv :=
    map_sum_prodFinsetPMF_fin2 zmod5BernoulliPMF
  have hnegW : P.map (fun ω ↦ -(∑ i : Fin 2, ω i)) = zmod5Conv.map Neg.neg := by
    rw [← hW, PMF.map_comp]
    rfl
  have hmulti : multidistRV P (fun i ω ↦ ω i) = entropyPMF zmod5Conv -
      entropyPMF zmod5BernoulliPMF := by
    rw [multidistRV_apply, funext hmarg, multidistPMF_const_fin2]
    rfl
  have hruzsa : ruzsaDistRV P (fun ω ↦ ∑ i : Fin 2, ω i) P (fun ω ↦ -(∑ i : Fin 2, ω i)) =
      entropyPMF ((zmod5Conv.prod (zmod5Conv.map Neg.neg)).map
        (fun x : ZMod 5 × ZMod 5 ↦ x.1 + x.2)) - entropyPMF zmod5Conv := by
    rw [ruzsaDistRV_def, hW, hnegW, ruzsaDistPMF_self_neg]
  change 2 * multidistRV P (fun i ω ↦ ω i) <
    ruzsaDistRV P (fun ω ↦ ∑ i : Fin 2, ω i) P (fun ω ↦ -(∑ i : Fin 2, ω i))
  rw [hmulti, hruzsa, entropyPMF_zmod5Bernoulli, entropyPMF_zmod5Conv, entropyPMF_zmod5Diff]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlog19 : Real.log 19 ≤ 4 * Real.log 2 + 3 / 16 := by
    have h19 : (19 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (19 / 16) := by norm_num
    rw [h19, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (19 : ℝ) / 16 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog362 : Real.log (362 / 361) ≤ 1 / 361 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (362 : ℝ) / 361 by norm_num)
    linarith
  have hlog131 : Real.log (131766 / 130321) ≤ 1445 / 130321 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (131766 : ℝ) / 130321 by norm_num)
    linarith
  linarith

/-- Negation of the literal universally quantified statement of `\label{lem:cool-dist-fact}` (iii)
under the additive Ruzsa distance convention `\eqref{ruzsa-def}`. -/
theorem not_lem_cool_dist_fact_iii_literal :
    ¬ (∀ {G : Type} [AddCommGroup G] {Ω ι : Type} [Fintype ι] [DecidableEq ι]
      (_hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (_hP : IsFinSupp P) (X : ι → Ω → G),
      AreJointlyIndepRV P X →
      ruzsaDistRV P (fun ω ↦ ∑ i, X i ω) P (fun ω ↦ -(∑ i, X i ω)) ≤
        2 * multidistRV P X) := by
  intro h
  let hp : ∀ _ : Fin 2, IsFinSupp zmod5BernoulliPMF := fun _ ↦ isFinSupp_of_finite _
  have hle := h (G := ZMod 5) (Ω := Fin 2 → ZMod 5) (ι := Fin 2) (by decide)
    (P := prodFinsetPMF hp) (isFinSupp_prodFinsetPMF hp) (fun i ω ↦ ω i)
    (areJointlyIndepRV_prodFinsetPMF hp)
  exact not_lt_of_ge hle lem_cool_dist_fact_iii_counterexample_zmod5

end ZMod5Counterexample

end Papers.arxiv_2404_02244
