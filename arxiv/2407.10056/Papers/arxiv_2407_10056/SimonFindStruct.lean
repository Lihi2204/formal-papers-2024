module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10056.Defs
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Relaxed Simon's Algorithm and Algorithm `FindStruct`

This module formalizes the Fourier / quantum-state analysis and probabilistic correctness proofs
for Section 2.2 (Theorem 1), Section 3.1 (Algorithm `FindStruct`, Theorem 2), and the Appendix
proof (`main.tex:122-262`, `main.tex:622-736`) of `arXiv:2407.10056`.

## Main results

* `half_sum_signVal_orthogonal`, `half_sum_signVal_pairDot_orthogonal`: Kaplan et al. Lemma 1
  (`main.tex:714-716`).
* `simon_orth_prob_eq`, `theorem_1_simon_relaxed`: exact single-sample orthogonality probability
  and Theorem 1 (`main.tex:163-168`).
* `card_findStructFiber`, `findStructFiber_eq_matches`, `findStructPostState_apply`,
  `findStructSubroutineDist_eq_step5_step6`: fiber characterization, Step 5 post-measurement
  state (Eq. 4, `main.tex:221`), and principle of deferred measurement (`main.tex:697-704`).
* `findStruct_orth_prob_eq`: exact single-sample orthogonality probability Eq. (A2)
  (`main.tex:708-727`).
* `theorem_2_findStruct_subset`, `theorem_2_findStruct_prob`: Theorem 2 (`main.tex:255-256`,
  Appendix `main.tex:623-736`).
* `two_mul_half_one_add_pow_lt_one`: exponential-decay parameter condition `c > 3 / (1 - e₀)`
  (`main.tex:261`, `main.tex:363`, `main.tex:513`).
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.Probability

/-! ### Private XOR and Constant Helpers -/

private theorem bitString_xor_cancel_mid {m : ℕ} (a b c : BitString m) :
    a + b = (a + c) + (b + c) := by
  ext i
  simp only [Pi.add_apply]
  cases a i <;> cases b i <;> cases c i <;> rfl

private theorem inv_sqrt_two_pow_mul_three (n m : ℕ) :
    (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) = (((2 ^ (n + m) : ℝ)⁻¹ : ℝ) : ℂ) := by
  norm_cast
  push_cast
  rw [pow_add, Real.sqrt_mul (by positivity)]
  have hsn : Real.sqrt (2 ^ n) ≠ 0 := by positivity
  have hsm : Real.sqrt (2 ^ m) ≠ 0 := by positivity
  have hsqn : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = 2 ^ n :=
    Real.mul_self_sqrt (by positivity)
  have hsqm : Real.sqrt (2 ^ m) * Real.sqrt (2 ^ m) = 2 ^ m :=
    Real.mul_self_sqrt (by positivity)
  field_simp [hsn, hsm]
  nlinarith

/-! ### Fourier Orthogonality (Kaplan et al. Lemma 1) and i.i.d. Event Probability -/

/-- **Kaplan et al. Lemma 1** (`main.tex:714-716`) on `BitString d`:
`(1 / 2^d) ∑_{γ · w = 0} (-1)^{γ · u} = (1 / 2) (δ_{0, u} + δ_{w, u})`. -/
theorem half_sum_signVal_orthogonal {d : ℕ} (w u : BitString d) :
    ((2 ^ d : ℝ)⁻¹) *
      ∑ γ ∈ univ.filter (fun γ : BitString d => γ ⬝ᵥ w = false), signVal (γ ⬝ᵥ u) =
      (1 / 2 : ℝ) * ((if u = 0 then (1 : ℝ) else 0) + (if u = w then 1 else 0)) := by
  have hsum :
      ∑ γ ∈ univ.filter (fun γ : BitString d => γ ⬝ᵥ w = false), signVal (γ ⬝ᵥ u) =
        ((∑ γ : BitString d, signVal (0 ⬝ᵥ γ) * signVal (u ⬝ᵥ γ)) +
          ∑ γ : BitString d, signVal (w ⬝ᵥ γ) * signVal (u ⬝ᵥ γ)) / 2 := by
    rw [sum_filter, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun γ _ => ?_
    have h0 : (0 : BitString d) ⬝ᵥ γ = false := by rw [zero_dotProduct]; rfl
    rw [h0, signVal_false, one_mul, dotProduct_comm γ u, dotProduct_comm γ w]
    cases h : w ⬝ᵥ γ
    · simp only [↓reduceIte, signVal_false, one_mul]; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, signVal_true, neg_one_mul, add_neg_cancel,
        zero_div]
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct 0 u,
    sum_signVal_dotProduct_mul_signVal_dotProduct w u, Fintype.card_fin]
  have h0eq : (0 = u) ↔ (u = 0) := eq_comm
  have hweq : (w = u) ↔ (u = w) := eq_comm
  simp only [h0eq, hweq]
  have hpow : (2 : ℝ) ^ d ≠ 0 := by positivity
  split_ifs <;> field_simp <;> ring

/-- **Kaplan et al. Lemma 1** (`main.tex:714-716`) on `BitString n × BitString m`:
`(1 / 2^{n+m}) ∑_{γ · w = 0} (-1)^{γ · u} = (1 / 2) (δ_{0, u} + δ_{w, u})`. -/
theorem half_sum_signVal_pairDot_orthogonal {n m : ℕ} (w u : BitString n × BitString m) :
    ((2 ^ (n + m) : ℝ)⁻¹) *
      ∑ γ ∈ univ.filter (fun γ : BitString n × BitString m => pairDot γ w = false),
        signVal (pairDot γ u) =
      (1 / 2 : ℝ) * ((if u = 0 then (1 : ℝ) else 0) + (if u = w then 1 else 0)) := by
  let e := pairEquiv n m
  have hsum :
      ∑ γ ∈ univ.filter (fun γ : BitString n × BitString m => pairDot γ w = false),
          signVal (pairDot γ u) =
        ∑ γ ∈ univ.filter (fun γ : BitString (n + m) => γ ⬝ᵥ e.symm w = false),
          signVal (γ ⬝ᵥ e.symm u) := by
    rw [sum_filter, sum_filter]
    symm
    refine Fintype.sum_equiv e _ _ fun γ => ?_
    have hw : γ ⬝ᵥ e.symm w = pairDot (e γ) w := by
      rw [← pairEquiv_symm_dotProduct (e γ) w, Equiv.symm_apply_apply]
    have hu : γ ⬝ᵥ e.symm u = pairDot (e γ) u := by
      rw [← pairEquiv_symm_dotProduct (e γ) u, Equiv.symm_apply_apply]
    rw [hw, hu]
  rw [hsum, half_sum_signVal_orthogonal (e.symm w) (e.symm u)]
  have hzero : e.symm 0 = 0 := by
    ext i
    change (pairEquiv n m).symm ((0 : BitString n), (0 : BitString m)) i =
      (0 : BitString (n + m)) i
    rw [pairEquiv_symm_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  have h1 : (e.symm u = 0) ↔ (u = 0) := by
    rw [← hzero, e.symm.injective.eq_iff]
  have h2 : (e.symm u = e.symm w) ↔ (u = w) := e.symm.injective.eq_iff
  simp only [h1, h2]

/-- Probability that `k` independent draws from `μ` all land in a set `S` equals `(Pr[S])^k`. -/
theorem iid_toOuterMeasure_forall_mem {α : Type*} [Finite α]
    (μ : PMF α) (S : Set α) (k : ℕ) :
    ((PMF.iid μ k).toOuterMeasure {v : Fin k → α | ∀ i : Fin k, v i ∈ S}).toReal =
      ((μ.toOuterMeasure S).toReal) ^ k := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  trans ∑ v : Fin k → α, ∏ i : Fin k, (if v i ∈ S then (μ (v i)).toReal else 0)
  · refine sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [PMF.iid_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : v i ∈ S := hv i
      simp [hi]
    · simp only [Set.mem_ofPred_eq] at hv
      push Not at hv
      obtain ⟨i₀, hi₀⟩ := hv
      symm
      exact Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
  · rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) => if a ∈ S then (μ a).toReal else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Probability of a mapped event under `PMF.map`. -/
theorem toOuterMeasure_map_toReal {α β : Type*} [Finite α] [Finite β]
    (μ : PMF α) (f : α → β) (S : Set β) :
    ((μ.map f).toOuterMeasure S).toReal = (μ.toOuterMeasure (f ⁻¹' S)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  simp only [PMF.toOuterMeasure_apply_toReal, PMF.map_apply_toReal]
  have h1 :
      ∑ b : β, (if b ∈ S then ∑ a : α, if b = f a then (μ a).toReal else 0 else 0) =
        ∑ b : β, ∑ a : α, if b = f a ∧ f a ∈ S then (μ a).toReal else 0 := by
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte]
      refine sum_congr rfl fun a _ => ?_
      by_cases hba : b = f a
      · subst hba; simp [hb]
      · simp [hba]
    · simp only [hb, ↓reduceIte]
      symm
      refine sum_eq_zero fun a _ => ?_
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) hb
      · rfl
  rw [h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : f a ∈ S
  · simp only [ha, and_true, Set.mem_preimage, ↓reduceIte]
    rw [sum_eq_single (f a) (fun b _ hba => by simp [hba]) (by simp)]
    simp
  · simp only [ha, and_false, Set.mem_preimage, ↓reduceIte]
    exact sum_eq_zero fun _ _ => rfl

/-- Monotonicity of `.toReal` outer measure for a `PMF`. -/
private theorem toOuterMeasure_toReal_mono {α : Type*} (μ : PMF α) {S T : Set α} (h : S ⊆ T) :
    (μ.toOuterMeasure S).toReal ≤ (μ.toOuterMeasure T).toReal :=
  ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top μ T) (μ.toOuterMeasure.mono h)

/-- Support-restricted monotonicity of `.toReal` outer measure for a `PMF`. -/
theorem toOuterMeasure_toReal_le_of_support {α : Type*} [Finite α]
    (μ : PMF α) {S T : Set α} (h : ∀ a ∈ μ.support, a ∈ S → a ∈ T) :
    (μ.toOuterMeasure S).toReal ≤ (μ.toOuterMeasure T).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  refine sum_le_sum fun a _ => ?_
  by_cases hsupp : a ∈ μ.support
  · by_cases haS : a ∈ S
    · simp [haS, h a hsupp haS]
    · simp only [haS, ↓reduceIte]
      split_ifs <;> positivity
  · have hzero : μ a = 0 := by simpa [_root_.PMF.mem_support_iff] using hsupp
    simp [hzero]

/-! ### Section 2.2: Simon's Subroutine Analysis and Theorem 1 -/

/-- If `s` is a period of `F` and `γ · s = true`, then the amplitude of `|γ, z⟩` in Simon's
deferred-measurement state is zero (`main.tex:149`). -/
theorem simonDeferredState_eq_zero_of_isPeriod {n m : ℕ} {F : BitString n → BitString m}
    {s : BitString n} (hs : IsPeriod F s) {γ : BitString n} (hγ : γ ⬝ᵥ s = true)
    (z : BitString m) :
    (simonDeferredState F).ofLp (γ, z) = 0 := by
  rw [simonDeferredState_apply]
  have hsum :
      ∑ x : BitString n, (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0) = 0 := by
    let e : Equiv.Perm (BitString n) :=
      { toFun := fun x => x + s
        invFun := fun x => x + s
        left_inv := fun x => BitString.add_cancel_right x s
        right_inv := fun x => BitString.add_cancel_right x s }
    have hneg :
        ∑ x : BitString n, (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0) =
          -(∑ x : BitString n, (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0)) := by
      calc ∑ x : BitString n, (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0)
          = ∑ x : BitString n, (if F (e x) = z then ((signVal (e x ⬝ᵥ γ) : ℝ) : ℂ) else 0) :=
            (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        _ = ∑ x : BitString n,
              -(if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0) := by
            refine sum_congr rfl fun x _ => ?_
            change (if F (x + s) = z then ((signVal ((x + s) ⬝ᵥ γ) : ℝ) : ℂ) else 0) = _
            rw [(isPeriod_iff F s).mp hs x, add_dotProduct, dotProduct_comm s γ, hγ]
            have hxor : (x ⬝ᵥ γ + true) = !(x ⬝ᵥ γ) := by cases (x ⬝ᵥ γ) <;> rfl
            rw [hxor, signVal_not, Complex.ofReal_neg]
            split_ifs <;> simp
        _ = -(∑ x : BitString n, (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0)) := by
            rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ x : BitString n,
        (if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsum, mul_zero]

/-- Every output `γ` in the support of Simon's subroutine is orthogonal to any period `s` of `F`
(`main.tex:149`). -/
theorem simonSubroutineDist_orthogonal_of_isPeriod {n m : ℕ} {F : BitString n → BitString m}
    {s : BitString n} (hs : IsPeriod F s) {γ : BitString n}
    (hγ : γ ∈ (simonSubroutineDist F).support) :
    γ ⬝ᵥ s = false := by
  by_contra hne
  have htrue : γ ⬝ᵥ s = true := by cases h : γ ⬝ᵥ s <;> simp_all
  have hzero : simonSubroutineDist F γ = 0 := by
    rw [simonSubroutineDist_apply]
    have hsum : ∑ z : BitString m, ‖(simonDeferredState F).ofLp (γ, z)‖ ^ 2 = 0 :=
      sum_eq_zero fun z _ => by rw [simonDeferredState_eq_zero_of_isPeriod hs htrue z]; simp
    rw [hsum, ENNReal.ofReal_zero]
  exact ((_root_.PMF.mem_support_iff _ _).mp hγ) hzero

/-- Exact single-sample orthogonality probability for Simon's subroutine on any `t ∈ 𝔽₂^n`:
`Pr[γ · t = 0] = (1 + Pr_x[F(x ⊕ t) = F(x)]) / 2`. -/
theorem simon_orth_prob_eq {n m : ℕ} (F : BitString n → BitString m) (t : BitString n) :
    ((simonSubroutineDist F).toOuterMeasure {γ : BitString n | γ ⬝ᵥ t = false}).toReal =
      (1 + matchProb F t 0) / 2 := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  have hterm (γ : BitString n) :
      ((simonSubroutineDist F) γ).toReal =
        ((2 ^ n : ℝ)⁻¹) ^ 2 *
          ∑ x : BitString n, ∑ x' : BitString n,
            if F x = F x' then signVal ((x + x') ⬝ᵥ γ) else 0 := by
    rw [simonSubroutineDist_apply,
      ENNReal.toReal_ofReal (sum_nonneg fun _ _ => sq_nonneg _)]
    have hsq (z : BitString m) :
        ‖(simonDeferredState F).ofLp (γ, z)‖ ^ 2 =
          ((2 ^ n : ℝ)⁻¹) ^ 2 *
            (∑ x : BitString n, if F x = z then signVal (x ⬝ᵥ γ) else 0) ^ 2 := by
      rw [simonDeferredState_apply]
      have hre :
          (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
              (∑ x : BitString n, if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0) =
            ((((2 ^ n : ℝ)⁻¹ *
              ∑ x : BitString n, if F x = z then signVal (x ⬝ᵥ γ) else 0) : ℝ) : ℂ) := by
        push_cast
        congr 1
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hsq]
    rw [← mul_sum]
    congr 1
    have hexpand (z : BitString m) :
        (∑ x : BitString n, if F x = z then signVal (x ⬝ᵥ γ) else 0) ^ 2 =
          ∑ x : BitString n, ∑ x' : BitString n,
            if F x = z ∧ F x' = z then signVal ((x + x') ⬝ᵥ γ) else 0 := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      rw [add_dotProduct]
      have hsign : signVal (x ⬝ᵥ γ + x' ⬝ᵥ γ) = signVal (x ⬝ᵥ γ) * signVal (x' ⬝ᵥ γ) :=
        signVal_xor _ _
      rw [hsign]
      split_ifs <;> simp_all
    simp_rw [hexpand]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [sum_eq_single (F x)
      (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    by_cases hfx : F x = F x'
    · simp [hfx]
    · simp [Ne.symm hfx, hfx]
  have hstep1 :
      (∑ γ : BitString n, if γ ⬝ᵥ t = false then ((simonSubroutineDist F) γ).toReal else 0) =
        ((2 ^ n : ℝ)⁻¹) *
          ∑ x : BitString n, ∑ x' : BitString n,
            if F x = F x' then
              ((2 ^ n : ℝ)⁻¹) *
                ∑ γ ∈ univ.filter (fun γ : BitString n => γ ⬝ᵥ t = false),
                  signVal (γ ⬝ᵥ (x + x'))
            else 0 := by
    rw [← sum_filter]
    simp_rw [hterm, ← mul_sum]
    have hpow : ((2 ^ n : ℝ)⁻¹) ^ 2 = ((2 ^ n : ℝ)⁻¹) * ((2 ^ n : ℝ)⁻¹) := sq _
    rw [hpow, mul_assoc]
    congr 1
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x' _ => ?_
    by_cases hfx : F x = F x'
    · simp only [hfx, ↓reduceIte]
      congr 1
      refine sum_congr rfl fun γ _ => ?_
      rw [dotProduct_comm]
    · simp [hfx]
  trans (∑ γ : BitString n, if γ ⬝ᵥ t = false then ((simonSubroutineDist F) γ).toReal else 0)
  · exact sum_congr rfl fun γ _ => by split_ifs <;> rfl
  rw [hstep1]
  simp_rw [half_sum_signVal_orthogonal]
  have hstep2 :
      ∑ x : BitString n, ∑ x' : BitString n,
          (if F x = F x' then
            (1 / 2 : ℝ) * ((if x + x' = 0 then (1 : ℝ) else 0) + (if x + x' = t then 1 else 0))
          else 0) =
        (1 / 2 : ℝ) *
          ((2 ^ n : ℝ) + ((univ.filter fun x : BitString n => F x + F (x + t) = 0).card : ℝ)) := by
    have hinner (x : BitString n) :
        ∑ x' : BitString n,
            (if F x = F x' then
              (1 / 2 : ℝ) * ((if x + x' = 0 then (1 : ℝ) else 0) + (if x + x' = t then 1 else 0))
            else 0) =
          (1 / 2 : ℝ) * (1 + if F x + F (x + t) = 0 then (1 : ℝ) else 0) := by
      have hsplit :
          ∑ x' : BitString n,
              (if F x = F x' then
                (1 / 2 : ℝ) *
                  ((if x + x' = 0 then (1 : ℝ) else 0) + (if x + x' = t then 1 else 0))
              else 0) =
            (1 / 2 : ℝ) *
              ((∑ x' : BitString n, if x + x' = 0 then (if F x = F x' then (1 : ℝ) else 0) else 0) +
                ∑ x' : BitString n,
                  if x + x' = t then (if F x = F x' then (1 : ℝ) else 0) else 0) := by
        rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x' _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      congr 1
      have hsum0 :
          ∑ x' : BitString n, (if x + x' = 0 then (if F x = F x' then (1 : ℝ) else 0) else 0) =
            1 := by
        rw [sum_eq_single x]
        · simp [BitString.add_self]
        · intro x' _ hx'
          have hne : x + x' ≠ 0 := by
            intro heq
            apply hx'
            calc x' = x + (x + x') := (BitString.add_cancel_left x x').symm
              _ = x + 0 := by rw [heq]
              _ = x := add_zero x
          simp [hne]
        · simp
      have hsumt :
          ∑ x' : BitString n, (if x + x' = t then (if F x = F x' then (1 : ℝ) else 0) else 0) =
            if F x + F (x + t) = 0 then 1 else 0 := by
        rw [sum_eq_single (x + t)]
        · have hxxt : x + (x + t) = t := BitString.add_cancel_left x t
          have hiff : F x = F (x + t) ↔ F x + F (x + t) = 0 := by
            constructor
            · intro h; rw [h, BitString.add_self]
            · intro h
              calc F x = F x + 0 := (add_zero _).symm
                _ = F x + (F x + F (x + t)) := by rw [h]
                _ = F (x + t) := BitString.add_cancel_left _ _
          simp [hxxt, hiff]
        · intro x' _ hx'
          have hne : x + x' ≠ t := by
            intro heq
            apply hx'
            calc x' = x + (x + x') := (BitString.add_cancel_left x x').symm
              _ = x + t := by rw [heq]
          simp [hne]
        · simp
      rw [hsum0, hsumt]
    simp_rw [hinner]
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, BitString.card, nsmul_eq_mul, mul_one,
      sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hstep2, matchProb_eq_card_div]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- **Theorem 1** (`main.tex:163-168`, Kaplan et al. [CRYPTO'16]):
If `F : 𝔽₂^n → 𝔽₂^n` has period `s ∈ 𝔽₂^n` and satisfies `ε(F, s) ≤ e₀`, then repeating
Simon's subroutine `c * n` times yields the exact period space `{0, s}` (uniquely returning `s`)
with probability at least `1 - (2 * ((1 + e₀) / 2)^c)^n`. (Holds for all `e₀ ≥ ε(F, s)`,
generalizing `e₀ < 1`.) -/
theorem theorem_1_simon_relaxed {n : ℕ} (F : BitString n → BitString n)
    (s : BitString n) (hs : IsPeriod F s) (e₀ : ℝ)
    (he₀ : simonEpsilon F s ≤ e₀) (c : ℕ) :
    1 - (2 * ((1 + e₀) / 2) ^ c) ^ n ≤
      ((simonOutputDist F (c * n)).toOuterMeasure
        {L : AddSubgroup (BitString n) | (L : Set (BitString n)) = {0, s}}).toReal := by
  have he₀_nonneg : 0 ≤ e₀ := (simonEpsilon_nonneg F s).trans he₀
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (simonOutputDist F (c * n))
    {L : AddSubgroup (BitString n) | (L : Set (BitString n)) = {0, s}}
  suffices hbad :
      ((simonOutputDist F (c * n)).toOuterMeasure
        {L : AddSubgroup (BitString n) | (L : Set (BitString n)) = {0, s}}ᶜ).toReal ≤
        (2 * ((1 + e₀) / 2) ^ c) ^ n by
    linarith
  rw [simonOutputDist_eq, toOuterMeasure_map_toReal]
  let J : Finset (BitString n) := univ.filter fun t => t ≠ 0 ∧ t ≠ s
  have hsub :
      ∀ γs ∈ (simonSampleDist F (c * n)).support,
        γs ∈ orthogonalSubgroup ⁻¹'
          {L : AddSubgroup (BitString n) | (L : Set (BitString n)) = {0, s}}ᶜ →
        γs ∈ ⋃ t ∈ J, {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false} := by
    intro γs hsupp hne
    rw [simonSampleDist_eq] at hsupp
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hne
    have h0mem : (0 : BitString n) ∈ orthogonalSubgroup γs := (orthogonalSubgroup γs).zero_mem
    have hsmem : s ∈ orthogonalSubgroup γs := by
      rw [mem_orthogonalSubgroup_iff]
      intro i
      have hi : γs i ∈ (simonSubroutineDist F).support :=
        (PMF.mem_support_iid_iff (simonSubroutineDist F) γs).mp hsupp i
      exact simonSubroutineDist_orthogonal_of_isPeriod hs hi
    have hex : ∃ t : BitString n, t ∈ orthogonalSubgroup γs ∧ t ≠ 0 ∧ t ≠ s := by
      by_contra hall
      push Not at hall
      apply hne
      ext t
      constructor
      · intro ht
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · exact Or.inr (hall t ht ht0)
      · rintro (rfl | rfl)
        · exact h0mem
        · exact hsmem
    obtain ⟨t, htmem, ht0, hts⟩ := hex
    have htJ : t ∈ J := by simp [J, ht0, hts]
    refine Set.mem_biUnion htJ ?_
    exact (mem_orthogonalSubgroup_iff γs t).mp htmem
  have hle1 :
      ((simonSampleDist F (c * n)).toOuterMeasure (orthogonalSubgroup ⁻¹'
        {L : AddSubgroup (BitString n) | (L : Set (BitString n)) = {0, s}}ᶜ)).toReal ≤
      ((simonSampleDist F (c * n)).toOuterMeasure
        (⋃ t ∈ J, {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false})).toReal :=
    toOuterMeasure_toReal_le_of_support _ hsub
  have hle2 :=
    PMF.toOuterMeasure_toReal_biUnion_finset_le (simonSampleDist F (c * n)) J
      (fun t => {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false})
  have hterm : ∀ t ∈ J,
      ((simonSampleDist F (c * n)).toOuterMeasure
        {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false}).toReal ≤
        ((1 + e₀) / 2) ^ (c * n) := by
    intro t ht
    simp only [J, mem_filter, mem_univ, true_and] at ht
    have hset :
        {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false} =
          {γs : Fin (c * n) → BitString n | ∀ i, γs i ∈ {γ : BitString n | γ ⬝ᵥ t = false}} := rfl
    rw [simonSampleDist_eq, hset,
      iid_toOuterMeasure_forall_mem (simonSubroutineDist F) {γ | γ ⬝ᵥ t = false} (c * n),
      simon_orth_prob_eq F t]
    have hmp : matchProb F t 0 ≤ e₀ :=
      (matchProb_zero_le_simonEpsilon F s t ht.1 ht.2).trans he₀
    have hnonneg : 0 ≤ (1 + matchProb F t 0) / 2 := by
      have := matchProb_nonneg F t 0
      linarith
    have hbase : (1 + matchProb F t 0) / 2 ≤ (1 + e₀) / 2 := by linarith
    exact pow_le_pow_left₀ hnonneg hbase (c * n)
  have hle3 :
      ∑ t ∈ J, ((simonSampleDist F (c * n)).toOuterMeasure
        {γs : Fin (c * n) → BitString n | ∀ i, γs i ⬝ᵥ t = false}).toReal ≤
      (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * n) := by
    calc ∑ t ∈ J, _ ≤ ∑ _t ∈ J, ((1 + e₀) / 2) ^ (c * n) := sum_le_sum hterm
      _ = (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * n) := by rw [sum_const, nsmul_eq_mul]
  have hcard : (J.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : J.card ≤ Fintype.card (BitString n) := card_filter_le _ _
    rw [BitString.card] at hle
    exact_mod_cast hle
  have hpow_nonneg : 0 ≤ ((1 + e₀) / 2) ^ (c * n) := by positivity
  have hle4 : (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * n) ≤ (2 * ((1 + e₀) / 2) ^ c) ^ n := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hcard hpow_nonneg
  exact hle1.trans (hle2.trans (hle3.trans hle4))

/-! ### Section 3.1 & Appendix: Fiber Structure, Deferred Measurement, and Theorem 2 -/

/-- Every fiber `S_z = {(x, y) | F(x) ⊕ y = z}` has cardinality exactly `2^n`
(`main.tex:220-222`). -/
theorem card_findStructFiber {n m : ℕ} (F : BitString n → BitString m) (z : BitString m) :
    (findStructFiber F z).card = 2 ^ n := by
  have heq : findStructFiber F z = univ.image (fun x : BitString n => (x, F x + z)) := by
    ext ⟨x, y⟩
    simp only [mem_findStructFiber_iff, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨x, rfl, ?_⟩
      calc F x + z = F x + (F x + y) := by rw [h]
        _ = y := BitString.add_cancel_left _ _
    · rintro ⟨x', rfl, rfl⟩
      exact BitString.add_cancel_left _ _
  rw [heq, card_image_of_injective _ (fun x₁ x₂ h => (Prod.mk.inj h).1), card_univ, BitString.card]

/-- Characterization of the fiber `S_z` in terms of matches at any base point `(x₀, y₀) ∈ S_z`
(`main.tex:634-646`). -/
theorem findStructFiber_eq_matches {n m : ℕ} (F : BitString n → BitString m)
    {z : BitString m} {x₀ : BitString n} {y₀ : BitString m}
    (h₀ : (x₀, y₀) ∈ findStructFiber F z) (x : BitString n) (y : BitString m) :
    (x, y) ∈ findStructFiber F z ↔ IsMatch F x₀ (x₀ + x) (y₀ + y) := by
  rw [mem_findStructFiber_iff] at h₀ ⊢
  rw [isMatch_iff]
  have hx : x₀ + x + x₀ = x := by
    rw [add_comm (x₀ + x) x₀, BitString.add_cancel_left]
  rw [hx]
  constructor
  · intro hxy
    calc F x₀ + F x = (F x₀ + y₀) + (F x + y) + (y₀ + y) := by
          rw [bitString_xor_cancel_mid (F x₀ + y₀) (F x + y) (y₀ + y)]
          ext i; simp only [Pi.add_apply]
          cases F x₀ i <;> cases F x i <;> cases y₀ i <;> cases y i <;> rfl
      _ = z + z + (y₀ + y) := by rw [h₀, hxy]
      _ = y₀ + y := by rw [BitString.add_self, zero_add]
  · intro hm
    calc F x + y = (F x₀ + F x) + (F x₀ + y₀) + (y₀ + y) := by
          ext i; simp only [Pi.add_apply]
          cases F x₀ i <;> cases F x i <;> cases y₀ i <;> cases y i <;> rfl
      _ = (y₀ + y) + z + (y₀ + y) := by rw [hm, h₀]
      _ = z := by rw [add_comm (y₀ + y) z, add_assoc, BitString.add_self, add_zero]

/-- Fibers `S_z` are closed under translation by the linear structure space `L_F`
(`main.tex:647-665`). -/
theorem findStructFiber_add_mem {n m : ℕ} (F : BitString n → BitString m)
    {z : BitString m} {p q : BitString n × BitString m}
    (hp : p ∈ findStructFiber F z) (hq : q ∈ linearStructureSpace F) :
    p + q ∈ findStructFiber F z := by
  rw [mem_findStructFiber_iff] at hp ⊢
  rw [mem_linearStructureSpace_iff] at hq
  have h1 := hq p.1
  calc F (p.1 + q.1) + (p.2 + q.2)
      = (F (p.1 + q.1) + F p.1) + (F p.1 + p.2) + q.2 := by
          ext i; simp only [Pi.add_apply]
          cases F (p.1 + q.1) i <;> cases F p.1 i <;> cases p.2 i <;> cases q.2 i <;> rfl
    _ = q.2 + z + q.2 := by rw [h1, hp]
    _ = z := by rw [add_comm q.2 z, add_assoc, BitString.add_self, add_zero]

/-- Conditional-state norm of register 3 in `|Ψ₃⟩`: every outcome `z ∈ 𝔽₂^m` occurs with exact
probability `2^{-m}`. -/
theorem norm_condState_findStructStep3 {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) :
    ‖condState z (findStructStep3Swapped F)‖ = (Real.sqrt (2 ^ m))⁻¹ := by
  have hsq : ‖condState z (findStructStep3Swapped F)‖ ^ 2 = (2 ^ m : ℝ)⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (p : BitString n × BitString m) :
        ‖(condState z (findStructStep3Swapped F)).ofLp p‖ ^ 2 =
          if p ∈ findStructFiber F z then (2 ^ (n + m) : ℝ)⁻¹ else 0 := by
      rcases p with ⟨x, y⟩
      rw [condState_apply, findStructStep3Swapped_apply, findStructStep3State_apply]
      simp only [mem_findStructFiber_iff]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity)]
      · simp
    simp_rw [hterm]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      show univ.filter (fun p => p ∈ findStructFiber F z) = findStructFiber F z by
        ext p; simp,
      card_findStructFiber F z, pow_add]
    have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast
    field_simp
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq, inv_pow, Real.sq_sqrt (by positivity)]

/-- Explicit formula for the Step 5 post-measurement state (Eq. 4, `main.tex:221`):
`findStructPostState F z = 2^{-n/2} ∑_{(x, y) ∈ S_z} |x⟩|y⟩`. -/
theorem findStructPostState_apply {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) (p : BitString n × BitString m) :
    (findStructPostState F z).ofLp p =
      if p ∈ findStructFiber F z then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  rcases p with ⟨x, y⟩
  rw [findStructPostState_eq, postMeasure_def, PiLp.smul_apply, smul_eq_mul, condState_apply,
    findStructStep3Swapped_apply, findStructStep3State_apply, norm_condState_findStructStep3,
    inv_inv]
  simp only [mem_findStructFiber_iff]
  split_ifs with h
  · norm_cast
    push_cast
    rw [pow_add, Real.sqrt_mul (by positivity), mul_inv, mul_comm (Real.sqrt (2 ^ n))⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · simp

/-- The Step 5 post-measurement state is a unit vector for every `z ∈ 𝔽₂^m`. -/
theorem norm_findStructPostState {n m : ℕ} (F : BitString n → BitString m) (z : BitString m) :
    ‖findStructPostState F z‖ = 1 := by
  rw [findStructPostState_eq]
  refine norm_postMeasure z (findStructStep3Swapped F) ?_
  intro hzero
  have hnorm := norm_condState_findStructStep3 F z
  rw [hzero, norm_zero] at hnorm
  have hpos : (0 : ℝ) < (Real.sqrt (2 ^ m))⁻¹ := by positivity
  linarith

/-- The Step 6 state `H^{⊗(n+m)} |post_z⟩` is a unit vector for every `z ∈ 𝔽₂^m`. -/
theorem norm_findStructStep6State {n m : ℕ} (F : BitString n → BitString m) (z : BitString m) :
    ‖findStructStep6State F z‖ = 1 := by
  rw [norm_findStructStep6State_eq_norm_post, norm_findStructPostState]

/-- Relationship between the Step 6 amplitudes and the deferred-measurement amplitudes:
`findStructDeferredState F (γ, z) = 2^{-m/2} * findStructStep6State F z γ`. -/
theorem findStructDeferredState_eq_scaled_step6 {n m : ℕ} (F : BitString n → BitString m)
    (γ : BitString n × BitString m) (z : BitString m) :
    (findStructDeferredState F).ofLp (γ, z) =
      (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (findStructStep6State F z).ofLp γ := by
  rw [findStructDeferredState_apply, findStructStep6State_apply]
  simp_rw [findStructPostState_apply, mem_findStructFiber_iff]
  rw [← inv_sqrt_two_pow_mul_three n m, mul_assoc, mul_assoc]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **Principle of deferred measurement** (`main.tex:697-704`): executing Step 5 (measuring
register 3 of `|Ψ₃⟩` to get `z`, collapsing registers 1–2 to `findStructPostState F z`) followed
by Step 6 (applying `H^{⊗(n+m)}` and measuring `γ`) produces the exact same probability
distribution as `findStructSubroutineDist F`. -/
theorem findStructSubroutineDist_eq_step5_step6 {n m : ℕ} (F : BitString n → BitString m) :
    ((PMF.uniformOfFintype (BitString m)).bind fun z =>
      Cslib.Quantum.measure (findStructStep6State F z) (norm_findStructStep6State F z)) =
      findStructSubroutineDist F := by
  ext γ
  rw [PMF.bind_apply, tsum_fintype, findStructSubroutineDist_apply]
  have hterm (z : BitString m) :
      (PMF.uniformOfFintype (BitString m) z) *
        (Cslib.Quantum.measure (findStructStep6State F z) (norm_findStructStep6State F z) γ) =
      ENNReal.ofReal (‖(findStructDeferredState F).ofLp (γ, z)‖ ^ 2) := by
    rw [PMF.uniformOfFintype_apply, Cslib.Quantum.measure_apply, BitString.card,
      findStructDeferredState_eq_scaled_step6, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

/-- If `(a, b) ∈ L_F` and `γ · (a, b) = 1`, then the amplitude of `|γ, z⟩` in
`findStructDeferredState F` (and equivalently in Step 6) is zero (`main.tex:686`). -/
theorem findStructDeferredState_eq_zero_of_mem_linearStructureSpace {n m : ℕ}
    (F : BitString n → BitString m) {p : BitString n × BitString m}
    (hp : p ∈ linearStructureSpace F) {γ : BitString n × BitString m}
    (hγ : pairDot γ p = true) (z : BitString m) :
    (findStructDeferredState F).ofLp (γ, z) = 0 := by
  rw [findStructDeferredState_apply]
  have hsum :
      ∑ q : BitString n × BitString m,
        (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0) = 0 := by
    let e : Equiv.Perm (BitString n × BitString m) :=
      { toFun := fun q => q + p
        invFun := fun q => q + p
        left_inv := fun ⟨x, y⟩ => Prod.ext (BitString.add_cancel_right x p.1)
          (BitString.add_cancel_right y p.2)
        right_inv := fun ⟨x, y⟩ => Prod.ext (BitString.add_cancel_right x p.1)
          (BitString.add_cancel_right y p.2) }
    have hneg :
        ∑ q : BitString n × BitString m,
            (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0) =
          -(∑ q : BitString n × BitString m,
            (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0)) := by
      calc ∑ q : BitString n × BitString m,
              (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0)
          = ∑ q : BitString n × BitString m,
              (if F (e q).1 + (e q).2 = z then ((signVal (pairDot (e q) γ) : ℝ) : ℂ) else 0) :=
            (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        _ = ∑ q : BitString n × BitString m,
              -(if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0) := by
            refine sum_congr rfl fun q _ => ?_
            have hcond : F (e q).1 + (e q).2 = z ↔ F q.1 + q.2 = z := by
              change F (q.1 + p.1) + (q.2 + p.2) = z ↔ F q.1 + q.2 = z
              have hqp := (mem_linearStructureSpace_iff F p).mp hp q.1
              have heq : F (q.1 + p.1) + (q.2 + p.2) = F q.1 + q.2 := by
                calc F (q.1 + p.1) + (q.2 + p.2)
                    = (F (q.1 + p.1) + F q.1) + (F q.1 + q.2) + p.2 := by
                        ext i; simp only [Pi.add_apply]
                        cases F (q.1 + p.1) i <;> cases F q.1 i <;>
                          cases q.2 i <;> cases p.2 i <;> rfl
                  _ = p.2 + (F q.1 + q.2) + p.2 := by rw [hqp]
                  _ = F q.1 + q.2 := by
                        rw [add_comm p.2, add_assoc, BitString.add_self, add_zero]
              rw [heq]
            change (if F (e q).1 + (e q).2 = z then ((signVal (pairDot (q + p) γ) : ℝ) : ℂ)
              else 0) = _
            rw [pairDot_add_left, pairDot_comm p γ, hγ]
            have hxor : (pairDot q γ + true) = !(pairDot q γ) := by
              cases pairDot q γ <;> rfl
            rw [hxor, signVal_not, Complex.ofReal_neg]
            simp only [hcond]
            split_ifs <;> simp
        _ = -(∑ q : BitString n × BitString m,
              (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0)) := by
            rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ q : BitString n × BitString m,
        (if F q.1 + q.2 = z then ((signVal (pairDot q γ) : ℝ) : ℂ) else 0) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsum, mul_zero]

/-- Every Step 6 amplitude vanishes whenever `γ` is not orthogonal to `L_F` (`main.tex:686`). -/
theorem findStructStep6State_eq_zero_of_mem_linearStructureSpace {n m : ℕ}
    (F : BitString n → BitString m) {p : BitString n × BitString m}
    (hp : p ∈ linearStructureSpace F) {γ : BitString n × BitString m}
    (hγ : pairDot γ p = true) (z : BitString m) :
    (findStructStep6State F z).ofLp γ = 0 := by
  have hdef := findStructDeferredState_eq_zero_of_mem_linearStructureSpace F hp hγ z
  rw [findStructDeferredState_eq_scaled_step6] at hdef
  have hne : (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    norm_cast
    positivity
  exact (mul_eq_zero.mp hdef).resolve_left hne

/-- Every `γ` in the support of `findStructSubroutineDist F` is orthogonal to every linear
structure duad in `L_F` (`main.tex:686`). -/
theorem findStructSubroutineDist_orthogonal_of_mem_linearStructureSpace {n m : ℕ}
    (F : BitString n → BitString m) {p : BitString n × BitString m}
    (hp : p ∈ linearStructureSpace F) {γ : BitString n × BitString m}
    (hγ : γ ∈ (findStructSubroutineDist F).support) :
    pairDot γ p = false := by
  by_contra hne
  have htrue : pairDot γ p = true := by cases h : pairDot γ p <;> simp_all
  have hzero : findStructSubroutineDist F γ = 0 := by
    rw [findStructSubroutineDist_apply]
    have hsum : ∑ z : BitString m, ‖(findStructDeferredState F).ofLp (γ, z)‖ ^ 2 = 0 :=
      sum_eq_zero fun z _ => by
        rw [findStructDeferredState_eq_zero_of_mem_linearStructureSpace F hp htrue z]; simp
    rw [hsum, ENNReal.ofReal_zero]
  exact ((_root_.PMF.mem_support_iff _ _).mp hγ) hzero

/-- **Exact single-sample orthogonality probability** (Eq. (A2), `main.tex:708-727`):
for any `(a, b) ∈ 𝔽₂^n × 𝔽₂^m`,
`Pr[γ · (a, b) = 0] = (1 + Pr_x[F(x ⊕ a) ⊕ F(x) = b]) / 2`. -/
theorem findStruct_orth_prob_eq {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) :
    ((findStructSubroutineDist F).toOuterMeasure
      {γ : BitString n × BitString m | pairDot γ (a, b) = false}).toReal =
      (1 + matchProb F a b) / 2 := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  have hterm (γ : BitString n × BitString m) :
      ((findStructSubroutineDist F) γ).toReal =
        ((2 ^ (n + m) : ℝ)⁻¹) ^ 2 *
          ∑ p : BitString n × BitString m, ∑ q : BitString n × BitString m,
            if F p.1 + p.2 = F q.1 + q.2 then signVal (pairDot (p + q) γ) else 0 := by
    rw [findStructSubroutineDist_apply,
      ENNReal.toReal_ofReal (sum_nonneg fun _ _ => sq_nonneg _)]
    have hsq (z : BitString m) :
        ‖(findStructDeferredState F).ofLp (γ, z)‖ ^ 2 =
          ((2 ^ (n + m) : ℝ)⁻¹) ^ 2 *
            (∑ p : BitString n × BitString m,
              if F p.1 + p.2 = z then signVal (pairDot p γ) else 0) ^ 2 := by
      rw [findStructDeferredState_apply]
      have hre :
          (((2 ^ (n + m) : ℝ)⁻¹ : ℝ) : ℂ) *
              (∑ p : BitString n × BitString m,
                if F p.1 + p.2 = z then ((signVal (pairDot p γ) : ℝ) : ℂ) else 0) =
            ((((2 ^ (n + m) : ℝ)⁻¹ *
              ∑ p : BitString n × BitString m,
                if F p.1 + p.2 = z then signVal (pairDot p γ) else 0) : ℝ) : ℂ) := by
        push_cast
        congr 1
        refine sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hsq]
    rw [← mul_sum]
    congr 1
    have hexpand (z : BitString m) :
        (∑ p : BitString n × BitString m,
            if F p.1 + p.2 = z then signVal (pairDot p γ) else 0) ^ 2 =
          ∑ p : BitString n × BitString m, ∑ q : BitString n × BitString m,
            if F p.1 + p.2 = z ∧ F q.1 + q.2 = z then signVal (pairDot (p + q) γ) else 0 := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [pairDot_add_left]
      have hsign : signVal (pairDot p γ + pairDot q γ) =
          signVal (pairDot p γ) * signVal (pairDot q γ) := signVal_xor _ _
      rw [hsign]
      split_ifs <;> simp_all
    simp_rw [hexpand]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single (F p.1 + p.2)
      (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    by_cases hfpq : F p.1 + p.2 = F q.1 + q.2
    · simp [hfpq]
    · simp [Ne.symm hfpq, hfpq]
  have hstep1 :
      (∑ γ : BitString n × BitString m,
          if pairDot γ (a, b) = false then ((findStructSubroutineDist F) γ).toReal else 0) =
        ((2 ^ (n + m) : ℝ)⁻¹) *
          ∑ p : BitString n × BitString m, ∑ q : BitString n × BitString m,
            if F p.1 + p.2 = F q.1 + q.2 then
              ((2 ^ (n + m) : ℝ)⁻¹) *
                ∑ γ ∈ univ.filter (fun γ : BitString n × BitString m =>
                  pairDot γ (a, b) = false), signVal (pairDot γ (p + q))
            else 0 := by
    rw [← sum_filter]
    simp_rw [hterm, ← mul_sum]
    have hpow : ((2 ^ (n + m) : ℝ)⁻¹) ^ 2 = ((2 ^ (n + m) : ℝ)⁻¹) * ((2 ^ (n + m) : ℝ)⁻¹) := sq _
    rw [hpow, mul_assoc]
    congr 1
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hfpq : F p.1 + p.2 = F q.1 + q.2
    · simp only [hfpq, ↓reduceIte]
      congr 1
      refine sum_congr rfl fun γ _ => ?_
      rw [pairDot_comm]
    · simp [hfpq]
  trans (∑ γ : BitString n × BitString m,
    if pairDot γ (a, b) = false then ((findStructSubroutineDist F) γ).toReal else 0)
  · exact sum_congr rfl fun γ _ => by split_ifs <;> rfl
  rw [hstep1]
  simp_rw [half_sum_signVal_pairDot_orthogonal]
  have hinner (p : BitString n × BitString m) :
      ∑ q : BitString n × BitString m,
          (if F p.1 + p.2 = F q.1 + q.2 then
            (1 / 2 : ℝ) *
              ((if p + q = 0 then (1 : ℝ) else 0) + (if p + q = (a, b) then 1 else 0))
          else 0) =
        (1 / 2 : ℝ) * (1 + if F p.1 + F (p.1 + a) = b then (1 : ℝ) else 0) := by
    have hsplit :
        ∑ q : BitString n × BitString m,
            (if F p.1 + p.2 = F q.1 + q.2 then
              (1 / 2 : ℝ) *
                ((if p + q = 0 then (1 : ℝ) else 0) + (if p + q = (a, b) then 1 else 0))
            else 0) =
          (1 / 2 : ℝ) *
            ((∑ q : BitString n × BitString m,
                if p + q = 0 then (if F p.1 + p.2 = F q.1 + q.2 then (1 : ℝ) else 0) else 0) +
              ∑ q : BitString n × BitString m,
                if p + q = (a, b) then
                  (if F p.1 + p.2 = F q.1 + q.2 then (1 : ℝ) else 0)
                else 0) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    have hsum0 :
        ∑ q : BitString n × BitString m,
          (if p + q = 0 then (if F p.1 + p.2 = F q.1 + q.2 then (1 : ℝ) else 0) else 0) = 1 := by
      rw [sum_eq_single p]
      · have hpp : p + p = 0 := Prod.ext (BitString.add_self p.1) (BitString.add_self p.2)
        simp [hpp]
      · intro q _ hqp
        have hne : p + q ≠ 0 := by
          intro heq
          apply hqp
          ext i
          · have h1 := congrFun (congrArg Prod.fst heq) i
            simp only [Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply] at h1
            have := congrArg (p.1 i + ·) h1
            simp only [add_zero] at this
            rw [← this]; cases p.1 i <;> cases q.1 i <;> rfl
          · have h2 := congrFun (congrArg Prod.snd heq) i
            simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply] at h2
            have := congrArg (p.2 i + ·) h2
            simp only [add_zero] at this
            rw [← this]; cases p.2 i <;> cases q.2 i <;> rfl
        simp [hne]
      · simp
    have hsumab :
        ∑ q : BitString n × BitString m,
            (if p + q = (a, b) then
              (if F p.1 + p.2 = F q.1 + q.2 then (1 : ℝ) else 0)
            else 0) =
          if F p.1 + F (p.1 + a) = b then 1 else 0 := by
      rw [sum_eq_single (p + (a, b))]
      · have hpp : p + (p + (a, b)) = (a, b) :=
          Prod.ext (BitString.add_cancel_left p.1 a) (BitString.add_cancel_left p.2 b)
        have hiff : F p.1 + p.2 = F (p.1 + a) + (p.2 + b) ↔ F p.1 + F (p.1 + a) = b := by
          constructor
          · intro h
            calc F p.1 + F (p.1 + a)
                = (F p.1 + p.2) + (F (p.1 + a) + (p.2 + b)) + b := by
                    ext i; simp only [Pi.add_apply]
                    cases F p.1 i <;> cases F (p.1 + a) i <;> cases p.2 i <;> cases b i <;> rfl
              _ = (F (p.1 + a) + (p.2 + b)) + (F (p.1 + a) + (p.2 + b)) + b := by rw [h]
              _ = b := by rw [BitString.add_self, zero_add]
          · intro h
            calc F p.1 + p.2
                = (F p.1 + F (p.1 + a)) + F (p.1 + a) + p.2 := by
                    ext i; simp only [Pi.add_apply]
                    cases F p.1 i <;> cases F (p.1 + a) i <;> cases p.2 i <;> rfl
              _ = b + F (p.1 + a) + p.2 := by rw [h]
              _ = F (p.1 + a) + (p.2 + b) := by abel
        simp [hpp, hiff]
      · intro q _ hqp
        have hne : p + q ≠ (a, b) := by
          intro heq
          apply hqp
          have h1 : p.1 + q.1 = a := congrArg Prod.fst heq
          have h2 : p.2 + q.2 = b := congrArg Prod.snd heq
          refine Prod.ext ?_ ?_
          · calc q.1 = p.1 + (p.1 + q.1) := (BitString.add_cancel_left p.1 q.1).symm
              _ = p.1 + a := by rw [h1]
          · calc q.2 = p.2 + (p.2 + q.2) := (BitString.add_cancel_left p.2 q.2).symm
              _ = p.2 + b := by rw [h2]
        simp [hne]
      · simp
    rw [hsum0, hsumab]
  simp_rw [hinner]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, BitString.card,
    BitString.card, nsmul_eq_mul, mul_one, Fintype.sum_prod_type]
  have hsum2 :
      ∑ x : BitString n, ∑ _y : BitString m,
          (if F x + F (x + a) = b then (1 : ℝ) else 0) =
        (2 ^ m : ℝ) * ((univ.filter fun x : BitString n => F x + F (x + a) = b).card : ℝ) := by
    simp_rw [sum_const, card_univ, BitString.card, nsmul_eq_mul]
    rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum2, matchProb_eq_card_div]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  rw [pow_add]
  field_simp

/-- **Theorem 2, Part 1** (`main.tex:255`, Appendix `main.tex:628-686`):
Every solution space `L` in the support of Algorithm `FindStruct` contains the linear structure
space `L_F` (`L_F ⊆ L`). -/
theorem theorem_2_findStruct_subset {n m : ℕ} (F : BitString n → BitString m) (c : ℕ)
    {L : AddSubgroup (BitString n × BitString m)} (hL : L ∈ (findStructOutputDist F c).support) :
    linearStructureSpace F ≤ L := by
  rw [findStructOutputDist_eq, PMF.mem_support_map_iff] at hL
  obtain ⟨γs, hγs, rfl⟩ := hL
  rw [findStructSampleDist_eq] at hγs
  intro p hp
  rw [mem_pairOrthogonalSubgroup_iff]
  intro i
  have hi : γs i ∈ (findStructSubroutineDist F).support :=
    (PMF.mem_support_iid_iff (findStructSubroutineDist F) γs).mp hγs i
  exact findStructSubroutineDist_orthogonal_of_mem_linearStructureSpace F hp hi

/-- **Theorem 2, Part 2** (`main.tex:255-256`, Appendix `main.tex:623-736`):
If `θ(F) ≤ e₀`, then the probability that Algorithm `FindStruct` with parameter `c` outputs
the exact linear structure space `L = L_F` is at least `1 - (2 * ((1 + e₀) / 2)^c)^{n + m}`.
(Holds for all `e₀ ≥ θ(F)`, generalizing `e₀ < 1`.) -/
theorem theorem_2_findStruct_prob {n m : ℕ} (F : BitString n → BitString m)
    (e₀ : ℝ) (he₀ : findStructTheta F ≤ e₀) (c : ℕ) :
    1 - (2 * ((1 + e₀) / 2) ^ c) ^ (n + m) ≤
      ((findStructOutputDist F c).toOuterMeasure
        {L : AddSubgroup (BitString n × BitString m) | L = linearStructureSpace F}).toReal := by
  have he₀_nonneg : 0 ≤ e₀ := (findStructTheta_nonneg F).trans he₀
  have hcompl := PMF.toOuterMeasure_toReal_add_compl (findStructOutputDist F c)
    {L : AddSubgroup (BitString n × BitString m) | L = linearStructureSpace F}
  suffices hbad :
      ((findStructOutputDist F c).toOuterMeasure
        {L : AddSubgroup (BitString n × BitString m) | L = linearStructureSpace F}ᶜ).toReal ≤
        (2 * ((1 + e₀) / 2) ^ c) ^ (n + m) by
    linarith
  rw [findStructOutputDist_eq, toOuterMeasure_map_toReal]
  let J : Finset (BitString n × BitString m) := nonLinearStructureDuads F
  have hsub :
      ∀ γs ∈ (findStructSampleDist F c).support,
        γs ∈ pairOrthogonalSubgroup ⁻¹'
          {L : AddSubgroup (BitString n × BitString m) | L = linearStructureSpace F}ᶜ →
        γs ∈ ⋃ p ∈ J, {γs : Fin (c * (n + m)) → BitString n × BitString m |
          ∀ i, pairDot (γs i) p = false} := by
    intro γs hsupp hne
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hne
    have hle : linearStructureSpace F ≤ pairOrthogonalSubgroup γs := by
      refine theorem_2_findStruct_subset F c ?_
      rw [findStructOutputDist_eq, PMF.mem_support_map_iff]
      exact ⟨γs, hsupp, rfl⟩
    have hex : ∃ p : BitString n × BitString m,
        p ∈ pairOrthogonalSubgroup γs ∧ p ∉ linearStructureSpace F := by
      by_contra hall
      push Not at hall
      apply hne
      exact le_antisymm (fun p hp => hall p hp) hle
    obtain ⟨p, hpmem, hpnot⟩ := hex
    refine Set.mem_biUnion ((mem_nonLinearStructureDuads_iff F p).mpr hpnot) ?_
    exact (mem_pairOrthogonalSubgroup_iff γs p).mp hpmem
  have hle1 :
      ((findStructSampleDist F c).toOuterMeasure (pairOrthogonalSubgroup ⁻¹'
        {L : AddSubgroup (BitString n × BitString m) | L = linearStructureSpace F}ᶜ)).toReal ≤
      ((findStructSampleDist F c).toOuterMeasure
        (⋃ p ∈ J, {γs : Fin (c * (n + m)) → BitString n × BitString m |
          ∀ i, pairDot (γs i) p = false})).toReal :=
    toOuterMeasure_toReal_le_of_support _ hsub
  have hle2 :=
    PMF.toOuterMeasure_toReal_biUnion_finset_le (findStructSampleDist F c) J
      (fun p => {γs : Fin (c * (n + m)) → BitString n × BitString m |
        ∀ i, pairDot (γs i) p = false})
  have hterm : ∀ p ∈ J,
      ((findStructSampleDist F c).toOuterMeasure
        {γs : Fin (c * (n + m)) → BitString n × BitString m |
          ∀ i, pairDot (γs i) p = false}).toReal ≤
        ((1 + e₀) / 2) ^ (c * (n + m)) := by
    intro p hp
    have hpnot : p ∉ linearStructureSpace F := (mem_nonLinearStructureDuads_iff F p).mp hp
    have hset :
        {γs : Fin (c * (n + m)) → BitString n × BitString m |
            ∀ i, pairDot (γs i) p = false} =
          {γs : Fin (c * (n + m)) → BitString n × BitString m |
            ∀ i, γs i ∈ {γ : BitString n × BitString m | pairDot γ p = false}} := rfl
    rw [findStructSampleDist_eq, hset,
      iid_toOuterMeasure_forall_mem (findStructSubroutineDist F)
        {γ | pairDot γ p = false} (c * (n + m)),
      findStruct_orth_prob_eq F p.1 p.2]
    have hmp : matchProb F p.1 p.2 ≤ e₀ := (matchProb_le_findStructTheta F hpnot).trans he₀
    have hnonneg : 0 ≤ (1 + matchProb F p.1 p.2) / 2 := by
      have := matchProb_nonneg F p.1 p.2
      linarith
    have hbase : (1 + matchProb F p.1 p.2) / 2 ≤ (1 + e₀) / 2 := by linarith
    exact pow_le_pow_left₀ hnonneg hbase (c * (n + m))
  have hle3 :
      ∑ p ∈ J, ((findStructSampleDist F c).toOuterMeasure
        {γs : Fin (c * (n + m)) → BitString n × BitString m |
          ∀ i, pairDot (γs i) p = false}).toReal ≤
      (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * (n + m)) := by
    calc ∑ p ∈ J, _ ≤ ∑ _p ∈ J, ((1 + e₀) / 2) ^ (c * (n + m)) := sum_le_sum hterm
      _ = (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * (n + m)) := by rw [sum_const, nsmul_eq_mul]
  have hcard : (J.card : ℝ) ≤ (2 : ℝ) ^ (n + m) := by
    have hle : J.card ≤ Fintype.card (BitString n × BitString m) := card_le_univ J
    rw [Fintype.card_prod, BitString.card, BitString.card, ← pow_add] at hle
    exact_mod_cast hle
  have hpow_nonneg : 0 ≤ ((1 + e₀) / 2) ^ (c * (n + m)) := by positivity
  have hle4 :
      (J.card : ℝ) * ((1 + e₀) / 2) ^ (c * (n + m)) ≤
        (2 * ((1 + e₀) / 2) ^ c) ^ (n + m) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hcard hpow_nonneg
  exact hle1.trans (hle2.trans (hle3.trans hle4))

/-- Parameter choice remark (`main.tex:261`, `main.tex:363`, `main.tex:513`):
whenever `0 ≤ e₀ < 1` and `c > 3 / (1 - e₀)`, the failure base `2 * ((1 + e₀) / 2)^c` is
strictly less than `1`, guaranteeing exponential error decay. -/
theorem two_mul_half_one_add_pow_lt_one {e₀ : ℝ} (he₀_nonneg : 0 ≤ e₀) (he₀_lt : e₀ < 1)
    {c : ℕ} (hc : 3 / (1 - e₀) < (c : ℝ)) :
    2 * ((1 + e₀) / 2) ^ c < 1 := by
  have h1 : 0 < 1 - e₀ := by linarith
  have h2 : (1 + e₀) / 2 ≤ Real.exp (-((1 - e₀) / 2)) := by
    have hexp := Real.add_one_le_exp (-((1 - e₀) / 2))
    linarith
  have hnonneg : 0 ≤ (1 + e₀) / 2 := by linarith
  have hpow : ((1 + e₀) / 2) ^ c ≤ Real.exp (-(c : ℝ) * ((1 - e₀) / 2)) := by
    calc ((1 + e₀) / 2) ^ c ≤ (Real.exp (-((1 - e₀) / 2))) ^ c :=
          pow_le_pow_left₀ hnonneg h2 c
      _ = Real.exp ((c : ℝ) * -((1 - e₀) / 2)) := (Real.exp_nat_mul _ c).symm
      _ = Real.exp (-(c : ℝ) * ((1 - e₀) / 2)) := by ring_nf
  have harg : (3 : ℝ) / 2 < (c : ℝ) * ((1 - e₀) / 2) := by
    have hc' : 3 < (c : ℝ) * (1 - e₀) := (div_lt_iff₀ h1).mp hc
    linarith
  have hexp_lt : Real.exp (-(c : ℝ) * ((1 - e₀) / 2)) < Real.exp (-(3 / 2 : ℝ)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have h2exp : 2 * Real.exp (-(3 / 2 : ℝ)) < 1 := by
    have hgt : (2 : ℝ) < Real.exp (3 / 2 : ℝ) := by
      have h15 : (1 : ℝ) + (3 / 2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    calc 2 * (Real.exp (3 / 2 : ℝ))⁻¹ = 2 / Real.exp (3 / 2 : ℝ) := (div_eq_mul_inv _ _).symm
      _ < 1 := (div_lt_one hpos).mpr hgt
  linarith [mul_lt_mul_of_pos_left (hpow.trans_lt hexp_lt) (by norm_num : (0 : ℝ) < 2)]

end Papers.arxiv_2407_10056
