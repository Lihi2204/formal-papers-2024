module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Erez, Or Ordentlich, Shlomo Shamai,
   "Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels,
   and for Information Combining", arXiv:2401.14710 (v1), https://arxiv.org/abs/2401.14710.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14710.Channels
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Appendix Lemma 1 (BEC Ratio Monotonicity) and Remark 2 (Mrs. Gerber's Lemma Comparison)

Formalizes Appendix Lemma 1 (`\label{lem:BECratiomonotone}`, lines 519–545) and Remark 2
(lines 251–270, together with Section I lines 176 & 193 and Section II line 278) of Uri Erez, Or
Ordentlich, and Shlomo Shamai (Shitz), `arXiv:2401.14710v1`:
1. **Appendix Lemma 1**: `subsetEntropyBits`, `isPolymatroidRank_subsetEntropyBits`,
   `becMutualInfo_eq_sum_subsetEntropyBits`, `mul_le_sum_bernoulliSubsetWeight_inter`
   (Shearer's Lemma `\label{eq:shearerLemma}`), `becMutualInfo_div_le_becMutualInfo_div`,
   `becMutualInfo_div_antitoneOn`, and `becMutualInfo_mono`.
2. **Remark 2**: `binEntropy2_binConv_sub_le`, `binEntropy2_binConv_sub_lt`,
   `isLessCapable_bscChannel_becChannel`, `mglPsi_le_mglPsiEnvelope`,
   `mul_mglPsi_becMutualInfo_le`, `bernoulliPMF`, `bernoulliProdPMF`,
   `becMutualInfo_bernoulliProdPMF`, `bscMutualInfo_bernoulliProdPMF`,
   `bscMutualInfo_bernoulliProdPMF_div_le`, and `bscMutualInfo_bernoulliProdPMF_div_lt`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti

namespace Papers.arxiv_2401_14710

/-! ### Section 1: Subset entropy polymatroid and Bernoulli random-subset weights -/

/-- Base-$2$ joint Shannon entropy (in bits) $H_2(X_S)$ of `S.restrict` under `p` (line 525). -/
def subsetEntropyBits {n : ℕ} (p : PMF (Fin n → ZMod 2)) (S : Finset (Fin n)) : ℝ :=
  pmfEntropyBase 2 (p.map S.restrict)
lemma subsetEntropyBits_def {n : ℕ} (p : PMF (Fin n → ZMod 2)) (S : Finset (Fin n)) :
    subsetEntropyBits p S = pmfEntropyBase 2 (p.map S.restrict) := rfl
theorem subsetEntropyBits_eq_pmfShannonEntropyReal_div {n : ℕ} (p : PMF (Fin n → ZMod 2))
    (S : Finset (Fin n)) :
    subsetEntropyBits p S = pmfShannonEntropyReal (p.map S.restrict) / Real.log 2 := by
  rw [subsetEntropyBits_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
/-- Bridge expressing `subsetEntropyBits p S` via `subsetEntropyReal` of `p.toMeasure`. -/
theorem subsetEntropyBits_eq_subsetEntropyReal_div_log_two {n : ℕ} (p : PMF (Fin n → ZMod 2))
    (S : Finset (Fin n)) :
    subsetEntropyBits p S = @subsetEntropyReal (Fin n) (fun _ ↦ ZMod 2) _ (fun _ ↦ ⊤)
      (@PMF.toMeasure (Fin n → ZMod 2) (@MeasurableSpace.pi (Fin n) (fun _ ↦ ZMod 2) (fun _ ↦ ⊤)) p)
      S / Real.log 2 := by
  let _ : MeasurableSpace (ZMod 2) := ⊤
  have _ : MeasurableSingletonClass (ZMod 2) := ⟨fun _ ↦ trivial⟩
  rw [subsetEntropyBits_eq_pmfShannonEntropyReal_div]; congr 1
  have hmeas : Measurable (S.restrict : (Fin n → ZMod 2) → (S → ZMod 2)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p hmeas,
    shannonEntropyReal_toMeasure]
/-- **Fujishige's Entropic Polymatroid Theorem in bits** for `subsetEntropyBits p`. -/
theorem isPolymatroidRank_subsetEntropyBits {n : ℕ} (p : PMF (Fin n → ZMod 2)) :
    IsPolymatroidRank (subsetEntropyBits p) := by
  let _ : MeasurableSpace (ZMod 2) := ⊤
  have _ : MeasurableSingletonClass (ZMod 2) := ⟨fun _ ↦ trivial⟩
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have hpoly := (isPolymatroidRank_subsetEntropyReal p.toMeasure).const_mul hlog2
  have heq : (fun S : Finset (Fin n) ↦ (Real.log 2)⁻¹ * subsetEntropyReal p.toMeasure S) =
      subsetEntropyBits p := funext fun S ↦ by
    rw [subsetEntropyBits_eq_subsetEntropyReal_div_log_two, div_eq_inv_mul]
  rwa [heq] at hpoly
@[simp] theorem subsetEntropyBits_empty {n : ℕ} (p : PMF (Fin n → ZMod 2)) :
    subsetEntropyBits p ∅ = 0 := (isPolymatroidRank_subsetEntropyBits p).map_empty
@[simp] theorem subsetEntropyBits_univ {n : ℕ} (p : PMF (Fin n → ZMod 2)) :
    subsetEntropyBits p Finset.univ = pmfEntropyBase 2 p := by
  rw [subsetEntropyBits_eq_pmfShannonEntropyReal_div, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def]; congr 1
  exact pmfShannonEntropyReal_map_of_injective p fun _ _ h ↦
    funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩
theorem subsetEntropyBits_nonneg {n : ℕ} (p : PMF (Fin n → ZMod 2)) (S : Finset (Fin n)) :
    0 ≤ subsetEntropyBits p S := (isPolymatroidRank_subsetEntropyBits p).nonneg S
theorem subsetEntropyBits_le_card {n : ℕ} (p : PMF (Fin n → ZMod 2)) (S : Finset (Fin n)) :
    subsetEntropyBits p S ≤ S.card := by
  rw [subsetEntropyBits_eq_pmfShannonEntropyReal_div, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hle := pmfShannonEntropyReal_le_log_card (p.map S.restrict)
  have hcard : Fintype.card (S → ZMod 2) = 2 ^ S.card := by simp
  rwa [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle
/-- Probability weight $w_t(S) = t^{|S|} (1 - t)^{|I| - |S|}$ under $\mathrm{Bern}(t)$ (p. 7). -/
def bernoulliSubsetWeight {I : Type*} [Fintype I] (t : ℝ) (S : Finset I) : ℝ :=
  t ^ S.card * (1 - t) ^ (Fintype.card I - S.card)
lemma bernoulliSubsetWeight_def {I : Type*} [Fintype I] (t : ℝ) (S : Finset I) :
    bernoulliSubsetWeight t S = t ^ S.card * (1 - t) ^ (Fintype.card I - S.card) := rfl
theorem bernoulliSubsetWeight_nonneg {I : Type*} [Fintype I] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset I) : 0 ≤ bernoulliSubsetWeight t S :=
  mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (sub_nonneg.mpr ht1) _)
/-- Coordinatewise product factorization of `bernoulliSubsetWeight t S`. -/
theorem bernoulliSubsetWeight_eq_prod {I : Type*} [Fintype I] [DecidableEq I] (t : ℝ)
    (S : Finset I) : bernoulliSubsetWeight t S = ∏ i : I, (if i ∈ S then t else 1 - t) := by
  rw [bernoulliSubsetWeight_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  congr 1
  · have h1 : (∏ i ∈ Finset.univ with i ∈ S, (if i ∈ S then t else 1 - t)) = ∏ _i ∈ S, t := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [h1, Finset.prod_const]
  · have hc : (Finset.univ.filter fun i : I ↦ i ∉ S) = Sᶜ := by ext i; simp
    have h2 : (∏ i ∈ Finset.univ with i ∉ S, (if i ∈ S then t else 1 - t)) =
        ∏ _i ∈ Sᶜ, (1 - t) := by
      rw [hc]; exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    rw [h2, Finset.prod_const, Finset.card_compl]
private def finsetEquivBool (I : Type*) [Fintype I] [DecidableEq I] : Finset I ≃ (I → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := Finset.univ.filter fun i ↦ b i = true
  left_inv S := by ext i; simp
  right_inv b := by funext i; simp
private lemma sum_finset_prod_decide {I : Type*} [Fintype I] [DecidableEq I] (F : I → Bool → ℝ) :
    (∑ S : Finset I, ∏ i : I, F i (decide (i ∈ S))) = ∏ i : I, (F i true + F i false) := by
  have h1 := (finsetEquivBool I).sum_comp (fun b : I → Bool ↦ ∏ i : I, F i (b i))
  dsimp [finsetEquivBool] at h1; rw [h1, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.sum_bool (F i)
/-- The Bernoulli subset weights over `Finset I` sum to `1`. -/
theorem sum_bernoulliSubsetWeight {I : Type*} [Fintype I] (t : ℝ) :
    (∑ S : Finset I, bernoulliSubsetWeight t S) = 1 := by
  classical
  simp_rw [bernoulliSubsetWeight_eq_prod]
  let F : I → Bool → ℝ := fun _ b ↦ if b then t else 1 - t
  have hF : ∀ S : Finset I,
      (∏ i : I, (if i ∈ S then t else 1 - t)) = ∏ i : I, F i (decide (i ∈ S)) :=
    fun S ↦ Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [F, hi]
  simp_rw [hF, sum_finset_prod_decide]; simp [F]
/-- For each element `i₀ : I`, the marginal inclusion probability under `w_t` is `t`. -/
theorem sum_bernoulliSubsetWeight_of_mem {I : Type*} [Fintype I] [DecidableEq I] (t : ℝ)
    (i₀ : I) : (∑ S : Finset I with i₀ ∈ S, bernoulliSubsetWeight t S) = t := by
  rw [Finset.sum_filter]
  let F : I → Bool → ℝ := fun i b ↦
    if i = i₀ then (if b then t else 0) else (if b then t else 1 - t)
  have hF : ∀ S : Finset I, (if i₀ ∈ S then bernoulliSubsetWeight t S else 0) =
      ∏ i : I, F i (decide (i ∈ S)) := fun S ↦ by
    rw [bernoulliSubsetWeight_eq_prod]; by_cases hi₀ : i₀ ∈ S
    · simp only [hi₀, ↓reduceIte]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [F, hi₀]
      · by_cases his : i ∈ S <;> simp [F, hi, his]
    · simp only [hi₀, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [F, hi₀])).symm
  simp_rw [hF, sum_finset_prod_decide]
  have hprod : (∏ i : I, (F i true + F i false)) = ∏ i : I, (if i = i₀ then t else 1) :=
    Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i = i₀ <;> simp [F, hi]
  rw [hprod, Finset.prod_ite_eq']; simp
/-- **Independent intersection thinning identity** for Bernoulli random subsets (line 525). -/
theorem sum_bernoulliSubsetWeight_inter {I : Type*} [Fintype I] [DecidableEq I] (t t' : ℝ)
    (A : Finset I) :
    (∑ S₁ : Finset I, ∑ S₂ : Finset I,
      if S₁ ∩ S₂ = A then bernoulliSubsetWeight t S₁ * bernoulliSubsetWeight t' S₂ else 0) =
      bernoulliSubsetWeight (t * t') A := by
  let G : I → Bool → Bool → ℝ := fun i b₁ b₂ ↦
    if (b₁ && b₂) = decide (i ∈ A) then
      (if b₁ then t else 1 - t) * (if b₂ then t' else 1 - t') else 0
  have hG : ∀ S₁ S₂ : Finset I,
      (if S₁ ∩ S₂ = A then bernoulliSubsetWeight t S₁ * bernoulliSubsetWeight t' S₂ else 0) =
        ∏ i : I, G i (decide (i ∈ S₁)) (decide (i ∈ S₂)) := fun S₁ S₂ ↦ by
    by_cases h : S₁ ∩ S₂ = A
    · simp only [h, ↓reduceIte, bernoulliSubsetWeight_eq_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [G, ← h, h1, h2]
    · simp only [h, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, ¬(i₀ ∈ S₁ ∩ S₂ ↔ i₀ ∈ A) := by
        by_contra! hall; exact h (Finset.ext hall)
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      by_cases h1 : i₀ ∈ S₁ <;> by_cases h2 : i₀ ∈ S₂ <;> by_cases hA : i₀ ∈ A <;>
        simp [G, h1, h2, hA] at hi₀ ⊢
  have hinner : ∀ S₁ : Finset I,
      (∑ S₂ : Finset I, ∏ i : I, G i (decide (i ∈ S₁)) (decide (i ∈ S₂))) =
        ∏ i : I, (G i (decide (i ∈ S₁)) true + G i (decide (i ∈ S₁)) false) :=
    fun S₁ ↦ sum_finset_prod_decide (fun i b₂ ↦ G i (decide (i ∈ S₁)) b₂)
  simp_rw [hG, hinner]
  rw [sum_finset_prod_decide (fun i b₁ ↦ G i b₁ true + G i b₁ false), bernoulliSubsetWeight_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ A <;> simp [G, hi]; ring

/-! ### Section 2: Subset-entropy expansion of $I_{\mathrm{BEC}}^{(t)}$ and Appendix Lemma 1 -/

private lemma becChannel_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    becChannel t ht0 ht1 = erasureChannel (ZMod 2) (1 - t) (sub_nonneg.mpr ht1)
      (sub_le_self 1 ht0) := rfl
private lemma becMutualInfo_def (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : PMF (Fin n → ZMod 2)) :
    becMutualInfo n t ht0 ht1 p = channelMutualInfo p (dmcExtend n (becChannel t ht0 ht1)) := rfl
private lemma bscMutualInfo_def (n : ℕ) (t : ℝ) (p : PMF (Fin n → ZMod 2)) :
    bscMutualInfo n t p = channelMutualInfo p (dmcExtend n (bscChannel t)) := rfl
/-- Non-erased coordinate set $S(y) = \{i \in \mathrm{Fin}\,n : y_i \ne \text{none}\}$ (p. 7). -/
def erasureSupport {n : ℕ} (y : Fin n → Option (ZMod 2)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (y i).isSome
lemma erasureSupport_def {n : ℕ} (y : Fin n → Option (ZMod 2)) :
    erasureSupport y = Finset.univ.filter fun i ↦ (y i).isSome := rfl
/-- Output word with non-erased coordinate set `S` and subword `z : S → ZMod 2`. -/
def becOutputWord {n : ℕ} (S : Finset (Fin n)) (z : S → ZMod 2) : Fin n → Option (ZMod 2) :=
  fun i ↦ if hi : i ∈ S then some (z ⟨i, hi⟩) else none
lemma becOutputWord_def {n : ℕ} (S : Finset (Fin n)) (z : S → ZMod 2) (i : Fin n) :
    becOutputWord S z i = if hi : i ∈ S then some (z ⟨i, hi⟩) else none := rfl
@[simp] theorem erasureSupport_becOutputWord {n : ℕ} (S : Finset (Fin n)) (z : S → ZMod 2) :
    erasureSupport (becOutputWord S z) = S := by
  ext i; by_cases hi : i ∈ S <;> simp [erasureSupport, becOutputWord, hi]
theorem becOutputWord_injective {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (becOutputWord S) := fun _ _ h ↦
  funext fun ⟨i, hi⟩ ↦ by simpa [becOutputWord, hi] using congrFun h i
private lemma filter_erasureSupport_eq_image_becOutputWord {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun y : Fin n → Option (ZMod 2) ↦ erasureSupport y = S) =
      Finset.univ.image (becOutputWord S) := by
  ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ by rw [← hz, erasureSupport_becOutputWord]⟩
  have hmem : ∀ i : S, (y i.1).isSome = true := fun i ↦ by
    have h1 : i.1 ∈ erasureSupport y := (by rw [hy]; exact i.2); exact (Finset.mem_filter.mp h1).2
  refine ⟨fun i ↦ (y i.1).get (hmem i), funext fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have his : (y i).isSome = true := hmem ⟨i, hi⟩
    cases hyi : y i <;> [simp [hyi] at his; simp [becOutputWord, hi, hyi]]
  · have hnis : i ∉ erasureSupport y := by rwa [hy]
    cases hyi : y i
    · simp [becOutputWord, hi]
    · exfalso; apply hnis; simp [erasureSupport, hyi]
theorem toReal_dmcExtend_becChannel_becOutputWord {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : Fin n → ZMod 2) (S : Finset (Fin n)) (z : S → ZMod 2) :
    (dmcExtend n (becChannel t ht0 ht1) x (becOutputWord S z)).toReal =
      if S.restrict x = z then bernoulliSubsetWeight t S else 0 := by
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, bernoulliSubsetWeight_eq_prod]
  have hfactor : ∀ i : Fin n, (becChannel t ht0 ht1 (x i) (becOutputWord S z i)).toReal =
      if h : i ∈ S then (if z ⟨i, h⟩ = x i then t else 0) else 1 - t := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [becOutputWord, hi, ↓reduceDIte, becChannel_def, toReal_erasureChannel_apply_some]
      split_ifs <;> ring
    · simp only [becOutputWord, hi, ↓reduceDIte, becChannel_def, toReal_erasureChannel_apply_none]
  simp_rw [hfactor]; by_cases hxz : S.restrict x = z
  · simp only [hxz, ↓reduceIte]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> [simp [hi, (congrFun hxz ⟨i, hi⟩).symm]; simp [hi]]
  · simp only [hxz, ↓reduceIte]
    obtain ⟨⟨i₀, hi₀⟩, hne⟩ : ∃ j : S, x j.1 ≠ z j := by by_contra! hall; exact hxz (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, Ne.symm hne])
theorem toReal_channelOutputPMF_dmcExtend_becChannel_becOutputWord {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (p : PMF (Fin n → ZMod 2)) (S : Finset (Fin n)) (z : S → ZMod 2) :
    (channelOutputPMF p (dmcExtend n (becChannel t ht0 ht1)) (becOutputWord S z)).toReal =
      bernoulliSubsetWeight t S * ((p.map S.restrict) z).toReal := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_dmcExtend_becChannel_becOutputWord ht0 ht1 _ S z]
  have h1 : (p.map S.restrict) z = ∑ x : Fin n → ZMod 2, if S.restrict x = z then p x else 0 := by
    rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : S.restrict x = z <;> [simp [h]; simp [h, Ne.symm h]]
  have hmap : ((p.map S.restrict) z).toReal =
      ∑ x : Fin n → ZMod 2, if S.restrict x = z then (p x).toReal else 0 := by
    rw [h1, ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact p.apply_ne_top x; simp]]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [hmap, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
private lemma pmfShannonEntropyReal_channelOutputPMF_dmcExtend_becChannel {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : PMF (Fin n → ZMod 2)) :
    pmfShannonEntropyReal (channelOutputPMF p (dmcExtend n (becChannel t ht0 ht1))) =
      (∑ S : Finset (Fin n), Real.negMulLog (bernoulliSubsetWeight t S)) + ∑ S : Finset (Fin n),
          bernoulliSubsetWeight t S * pmfShannonEntropyReal (p.map S.restrict) := by
  rw [pmfShannonEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := erasureSupport) (fun y _ ↦ Finset.mem_univ _)]
  have hfiber : ∀ S : Finset (Fin n), (∑ y ∈ Finset.univ with erasureSupport y = S,
        Real.negMulLog (channelOutputPMF p (dmcExtend n (becChannel t ht0 ht1)) y).toReal) =
      Real.negMulLog (bernoulliSubsetWeight t S) +
        bernoulliSubsetWeight t S * pmfShannonEntropyReal (p.map S.restrict) := fun S ↦ by
    rw [filter_erasureSupport_eq_image_becOutputWord S,
      Finset.sum_image fun _ _ _ _ h ↦ becOutputWord_injective S h]
    simp_rw [toReal_channelOutputPMF_dmcExtend_becChannel_becOutputWord ht0 ht1 p S,
      Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      (p.map S.restrict).sum_toReal_eq_one, one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hfiber, Finset.sum_add_distrib]
/-- **Subset-entropy expansion of $n$-letter BEC mutual information** (Appendix, lines 527–538). -/
theorem becMutualInfo_eq_sum_subsetEntropyBits (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : PMF (Fin n → ZMod 2)) :
    becMutualInfo n t ht0 ht1 p =
      ∑ S : Finset (Fin n), bernoulliSubsetWeight t S * subsetEntropyBits p S := by
  have hpure : ∀ x : Fin n → ZMod 2, pmfShannonEntropyReal (dmcExtend n (becChannel t ht0 ht1) x) =
        ∑ S : Finset (Fin n), Real.negMulLog (bernoulliSubsetWeight t S) := fun x ↦ by
    simpa [channelOutputPMF_pure, PMF.pure_map, pmfShannonEntropyReal_pure] using
      pmfShannonEntropyReal_channelOutputPMF_dmcExtend_becChannel ht0 ht1 (PMF.pure x)
  rw [becMutualInfo_def, channelMutualInfo_def,
    pmfShannonEntropyReal_channelOutputPMF_dmcExtend_becChannel ht0 ht1 p]
  simp_rw [hpure, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, add_sub_cancel_left,
    Finset.sum_div, subsetEntropyBits_eq_pmfShannonEntropyReal_div, mul_div_assoc]
/-- Restricting a polymatroid rank function `f` by intersecting with `U` yields a polymatroid. -/
theorem isPolymatroidRank_inter_right {I : Type*} [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (U : Finset I) :
    IsPolymatroidRank (fun S : Finset I ↦ f (S ∩ U)) :=
  ⟨by simp [hf.map_empty], fun _ _ hAB ↦ hf.mono (Finset.inter_subset_inter_right hAB), fun A B ↦ by
      dsimp only; rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
      exact hf.submodular (A ∩ U) (B ∩ U)⟩
/-- **Shearer's Lemma on random subsets of a fixed set $s_t$** (line 536, `eq:shearerLemma`). -/
theorem mul_le_sum_bernoulliSubsetWeight_inter {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) {t' : ℝ} (ht'0 : 0 ≤ t') (ht'1 : t' ≤ 1)
    (s_t : Finset I) :
    t' * f s_t ≤ ∑ S : Finset I, bernoulliSubsetWeight t' S * f (S ∩ s_t) := by
  have hsh := (isPolymatroidRank_inter_right hf s_t).mul_univ_le_sum_mul Finset.univ id
    (w := bernoulliSubsetWeight t') (fun S _ ↦ bernoulliSubsetWeight_nonneg ht'0 ht'1 S)
    (k := t') (fun i ↦ (sum_bernoulliSubsetWeight_of_mem t' i).ge)
  simpa [Finset.univ_inter] using hsh
private lemma sum_bernoulliSubsetWeight_inter_mul (n : ℕ) (t t' : ℝ) (f : Finset (Fin n) → ℝ) :
    (∑ s_t : Finset (Fin n), bernoulliSubsetWeight t s_t *
      ∑ s_t' : Finset (Fin n), bernoulliSubsetWeight t' s_t' * f (s_t' ∩ s_t)) =
    ∑ A : Finset (Fin n), bernoulliSubsetWeight (t * t') A * f A := by
  simp_rw [← sum_bernoulliSubsetWeight_inter t t', Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s_t _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun s_t' _ ↦ ?_
  rw [Finset.sum_eq_single (s_t ∩ s_t')]
  · simp [Finset.inter_comm, mul_assoc]
  · intro A _ hne; simp [Ne.symm hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
/-- **Appendix Lemma 1 (`\label{lem:BECratiomonotone}`, lines 519–545)**: for $0 < t_1 \le t \le 1$,
$I_{\mathrm{BEC}}^{(t)}(p) / t \le I_{\mathrm{BEC}}^{(t_1)}(p) / t_1$. -/
theorem becMutualInfo_div_le_becMutualInfo_div (n : ℕ) (p : PMF (Fin n → ZMod 2))
    {t₁ t : ℝ} (ht₁0 : 0 < t₁) (ht₁t : t₁ ≤ t) (ht1 : t ≤ 1) :
    becMutualInfo n t (ht₁0.le.trans ht₁t) ht1 p / t ≤
      becMutualInfo n t₁ ht₁0.le (ht₁t.trans ht1) p / t₁ := by
  have ht_pos : 0 < t := ht₁0.trans_le ht₁t; let t' : ℝ := t₁ / t
  have ht'0 : 0 ≤ t' := div_nonneg ht₁0.le ht_pos.le
  have ht'1 : t' ≤ 1 := (div_le_one ht_pos).mpr ht₁t
  have htt' : t * t' = t₁ := mul_div_cancel₀ t₁ ht_pos.ne'
  have hf := isPolymatroidRank_subsetEntropyBits p
  have hshearer : t' * becMutualInfo n t (ht₁0.le.trans ht₁t) ht1 p ≤
      becMutualInfo n t₁ ht₁0.le (ht₁t.trans ht1) p := by
    rw [becMutualInfo_eq_sum_subsetEntropyBits, becMutualInfo_eq_sum_subsetEntropyBits,
      Finset.mul_sum, ← htt', ← sum_bernoulliSubsetWeight_inter_mul]
    refine Finset.sum_le_sum fun s_t _ ↦ ?_; rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_sum_bernoulliSubsetWeight_inter hf ht'0 ht'1 s_t)
      (bernoulliSubsetWeight_nonneg (ht₁0.le.trans ht₁t) ht1 s_t)
  dsimp [t'] at hshearer; rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos] at hshearer
  rw [div_le_div_iff₀ ht_pos ht₁0]; linarith
/-- **Appendix Lemma 1 (`AntitoneOn` formulation, `\label{lem:BECratiomonotone}`)**:
$t \mapsto I_{\mathrm{BEC}}^{(t)}(p) / t$ is non-increasing on $(0, 1]$. -/
theorem becMutualInfo_div_antitoneOn (n : ℕ) (p : PMF (Fin n → ZMod 2)) : AntitoneOn
      (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) 1 then becMutualInfo n t ht.1 ht.2 p / t else 0)
      (Ioc 0 1) := by
  intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ ht₁t₂
  have h1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁0.le, ht₁1⟩; have h2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂0.le, ht₂1⟩
  simp only [h1, h2, ↓reduceDIte]; exact becMutualInfo_div_le_becMutualInfo_div n p ht₁0 ht₁t₂ ht₂1
/-- Monotonicity of $n$-letter BEC mutual information $t \mapsto I_{\mathrm{BEC}}^{(t)}(p)$. -/
theorem becMutualInfo_mono (n : ℕ) (p : PMF (Fin n → ZMod 2)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    becMutualInfo n t₁ ht₁0 (ht₁t₂.trans ht₂1) p ≤
      becMutualInfo n t₂ (ht₁0.trans ht₁t₂) ht₂1 p := by
  rcases eq_or_lt_of_le (ht₁0.trans ht₁t₂) with ht₂_eq0 | ht₂_pos
  · have ht₂0 : t₂ = 0 := ht₂_eq0.symm
    have ht₁_eq0 : t₁ = 0 := le_antisymm (ht₁t₂.trans_eq ht₂0) ht₁0
    subst ht₁_eq0; subst ht₂0; exact le_rfl
  · let t' : ℝ := t₁ / t₂
    have ht'0 : 0 ≤ t' := div_nonneg ht₁0 ht₂_pos.le
    have ht'1 : t' ≤ 1 := (div_le_one ht₂_pos).mpr ht₁t₂
    have htt' : t₂ * t' = t₁ := mul_div_cancel₀ t₁ ht₂_pos.ne'
    have hf := isPolymatroidRank_subsetEntropyBits p
    rw [becMutualInfo_eq_sum_subsetEntropyBits, becMutualInfo_eq_sum_subsetEntropyBits,
      ← htt', ← sum_bernoulliSubsetWeight_inter_mul]
    refine Finset.sum_le_sum fun s_t _ ↦ mul_le_mul_of_nonneg_left ?_
      (bernoulliSubsetWeight_nonneg (ht₁0.trans ht₁t₂) ht₂1 s_t)
    calc
      ∑ s_t' : Finset (Fin n), bernoulliSubsetWeight t' s_t' * subsetEntropyBits p (s_t' ∩ s_t)
        ≤ ∑ s_t' : Finset (Fin n), bernoulliSubsetWeight t' s_t' * subsetEntropyBits p s_t :=
          Finset.sum_le_sum fun s_t' _ ↦ mul_le_mul_of_nonneg_left
            (hf.mono Finset.inter_subset_right) (bernoulliSubsetWeight_nonneg ht'0 ht'1 s_t')
      _ = subsetEntropyBits p s_t := by rw [← Finset.sum_mul, sum_bernoulliSubsetWeight, one_mul]
/-- Continuity of the polynomial subset-entropy expansion of $I_{\mathrm{BEC}}^{(t)}(p)$. -/
@[fun_prop] theorem continuous_sum_bernoulliSubsetWeight_subsetEntropyBits (n : ℕ)
    (p : PMF (Fin n → ZMod 2)) :
    Continuous (fun t : ℝ ↦
      ∑ S : Finset (Fin n), bernoulliSubsetWeight t S * subsetEntropyBits p S) := by
  unfold bernoulliSubsetWeight; fun_prop

/-! ### Section 3: Remark 2 — Mrs. Gerber's Lemma comparison and $\mathrm{Bern}^{\otimes n}(p)$ -/

private def phiAux (x : ℝ) : ℝ := (1 + x) / 2 * Real.log (1 + x) + (1 - x) / 2 * Real.log (1 - x)
private def dPhiAux (x : ℝ) : ℝ := (Real.log (1 + x) - Real.log (1 - x)) / 2
private lemma phiAux_zero : phiAux 0 = 0 := by simp [phiAux]
private lemma phiAux_one : phiAux 1 = Real.log 2 := by unfold phiAux; norm_num
private lemma dPhiAux_zero : dPhiAux 0 = 0 := by simp [dPhiAux]
private lemma continuous_phiAux : Continuous phiAux := by
  have hc1 : Continuous (fun y : ℝ ↦ (1 + y) * Real.log (1 + y)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun y : ℝ ↦ (1 - y) * Real.log (1 - y)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hsum : Continuous (fun y : ℝ ↦
      (1 + y) * Real.log (1 + y) / 2 + (1 - y) * Real.log (1 - y) / 2) :=
    (hc1.div_const 2).add (hc2.div_const 2)
  exact hsum.congr fun y ↦ by unfold phiAux; ring
private lemma phiAux_eq_log_two_mul_one_sub_binEntropy2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiAux x = Real.log 2 * (1 - binEntropy2 ((1 - x) / 2)) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropy2_eq_binEntropy_div_log_two, mul_sub, mul_one, mul_div_cancel₀ _ hlog2,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, phiAux, show 1 - (1 - x) / 2 = (1 + x) / 2 by ring]
  rcases eq_or_lt_of_le hx1 with rfl | hlt1
  · norm_num
  · rw [Real.log_div (sub_pos.mpr hlt1).ne' (by norm_num),
      Real.log_div (by linarith : (0 : ℝ) < 1 + x).ne' (by norm_num)]; ring
private lemma hasDerivAt_phiAux {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt phiAux (dPhiAux x) x := by
  have h1 : 0 < 1 + x := (by linarith); have h2 : 0 < 1 - x := by linarith
  have ha1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have ha2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hl1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
    ((Real.hasDerivAt_log h1.ne').comp x ha1).congr_deriv (by ring)
  have hl2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
    ((Real.hasDerivAt_log h2.ne').comp x ha2).congr_deriv (by ring)
  have hb2 : HasDerivAt (fun y : ℝ ↦ (1 - y) / 2) (-1 / 2) x := by
    simpa [neg_div] using ha2.div_const 2
  refine (((ha1.div_const 2).mul hl1).add (hb2.mul hl2)).congr_deriv ?_
  unfold dPhiAux; field_simp [h1.ne', h2.ne']; ring
private lemma hasDerivAt_dPhiAux {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt dPhiAux (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := (by linarith); have h2 : 0 < 1 - x := by linarith
  have hl1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
    ((Real.hasDerivAt_log h1.ne').comp x ((hasDerivAt_id x).const_add 1)).congr_deriv (by ring)
  have hl2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
    ((Real.hasDerivAt_log h2.ne').comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)
  have hne : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]; exact mul_ne_zero h1.ne' h2.ne'
  exact ((hl1.sub hl2).div_const 2).congr_deriv (by field_simp [h1.ne', h2.ne', hne]; ring)
private lemma dPhiAux_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < dPhiAux x :=
  div_pos (sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))) two_pos
private lemma cauchy_mvt_cross_lt {f g f' g' : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hf : ContinuousOn f (Icc 0 c)) (hg : ContinuousOn g (Icc 0 c))
    (hdf : ∀ z ∈ Ioo 0 c, HasDerivAt f (f' z) z) (hdg : ∀ z ∈ Ioo 0 c, HasDerivAt g (g' z) z)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg'_pos : ∀ z ∈ Ioo 0 c, 0 < g' z)
    (hcross : ∀ u ∈ Ioo 0 b, ∀ v ∈ Ioo b c, f' v * g' u < f' u * g' v) :
    f c * g b < f b * g c := by
  have hsub1 : Icc 0 b ⊆ Icc 0 c := Icc_subset_Icc_right hbc.le
  have hsub2 : Icc b c ⊆ Icc 0 c := Icc_subset_Icc_left hb.le
  obtain ⟨u, hu, hru⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hb (hf.mono hsub1)
    (fun z hz ↦ hdf z ⟨hz.1, hz.2.trans hbc⟩) g g' (hg.mono hsub1)
    (fun z hz ↦ hdg z ⟨hz.1, hz.2.trans hbc⟩)
  obtain ⟨v, hv, hrv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hbc (hf.mono hsub2)
    (fun z hz ↦ hdf z ⟨hb.trans hz.1, hz.2⟩) g g' (hg.mono hsub2)
    (fun z hz ↦ hdg z ⟨hb.trans hz.1, hz.2⟩)
  obtain ⟨w₁, hw₁, hgw₁⟩ := exists_hasDerivAt_eq_slope g g' hb (hg.mono hsub1)
    (fun z hz ↦ hdg z ⟨hz.1, hz.2.trans hbc⟩)
  obtain ⟨w₂, hw₂, hgw₂⟩ := exists_hasDerivAt_eq_slope g g' hbc (hg.mono hsub2)
    (fun z hz ↦ hdg z ⟨hb.trans hz.1, hz.2⟩)
  rw [hf0, hg0, sub_zero, sub_zero] at hru; rw [hg0, sub_zero, sub_zero] at hgw₁
  have hgb_pos : 0 < g b := by
    rw [eq_div_iff hb.ne'] at hgw₁; nlinarith [hg'_pos w₁ ⟨hw₁.1, hw₁.2.trans hbc⟩]
  have hgcb_pos : 0 < g c - g b := by
    rw [eq_div_iff (sub_pos.mpr hbc).ne'] at hgw₂; nlinarith [hg'_pos w₂ ⟨hb.trans hw₂.1, hw₂.2⟩]
  have hgu_pos : 0 < g' u := hg'_pos u ⟨hu.1, hu.2.trans hbc⟩
  have hgv_pos : 0 < g' v := hg'_pos v ⟨hb.trans hv.1, hv.2⟩
  have hmul := mul_lt_mul_of_pos_left (hcross u hu v hv) (mul_pos hgb_pos hgcb_pos)
  have hLHS : g b * (g c - g b) * (f' v * g' u) = ((f c - f b) * g b) * (g' u * g' v) := by
    calc g b * (g c - g b) * (f' v * g' u) = g b * ((g c - g b) * f' v) * g' u := by ring
      _ = ((f c - f b) * g b) * (g' u * g' v) := by rw [hrv]; ring
  have hRHS : g b * (g c - g b) * (f' u * g' v) = ((g c - g b) * f b) * (g' u * g' v) := by
    calc g b * (g c - g b) * (f' u * g' v) = (g c - g b) * (g b * f' u) * g' v := by ring
      _ = ((g c - g b) * f b) * (g' u * g' v) := by rw [hru]; ring
  rw [hLHS, hRHS] at hmul; linarith [lt_of_mul_lt_mul_right hmul (mul_pos hgu_pos hgv_pos).le]
private lemma phiAux_mul_lt_log_two_mul_phiAux {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    phiAux a * phiAux x < Real.log 2 * phiAux (a * x) := by
  let f₀ : ℝ → ℝ := fun z ↦ phiAux (a * z)
  let f₁ : ℝ → ℝ := fun z ↦ a * dPhiAux (a * z)
  let f₂ : ℝ → ℝ := fun z ↦ a ^ 2 * (1 / (1 - (a * z) ^ 2))
  let g₂ : ℝ → ℝ := fun z ↦ 1 / (1 - z ^ 2)
  have hdf₀ : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f₀ (f₁ z) z := fun z ⟨hz0, hz1⟩ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    exact ((hasDerivAt_phiAux (by nlinarith) (by nlinarith)).comp z hlin).congr_deriv
      (by dsimp [f₁]; ring)
  have hdf₁ : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f₁ (f₂ z) z := fun z ⟨hz0, hz1⟩ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ a * w) a z := by simpa using (hasDerivAt_id z).const_mul a
    exact (((hasDerivAt_dPhiAux (by nlinarith) (by nlinarith)).comp z hlin).const_mul a).congr_deriv
      (by dsimp [f₂]; ring)
  have hcont_f₁ : ContinuousOn f₁ (Icc 0 1) := fun z ⟨hz0, hz1⟩ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    have : 1 + a * z ≠ 0 := (by nlinarith); have : 1 - a * z ≠ 0 := by nlinarith
    dsimp [f₁, dPhiAux]; fun_prop (disch := assumption)
  have hcross₂ : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo u 1, f₂ v * g₂ u < f₂ u * g₂ v :=
    fun u ⟨hu0, hu1⟩ v ⟨huv, hv1⟩ ↦ by
      dsimp [f₂, g₂]
      have hav0 : 0 < a * v := mul_pos ha0 (hu0.trans huv); have hav1 : a * v < 1 := by nlinarith
      have hau0 : 0 < a * u := mul_pos ha0 hu0; have hau1 : a * u < 1 := by nlinarith
      have h1 : 0 < 1 - (a * v) ^ 2 := (by nlinarith); have h2 : 0 < 1 - u ^ 2 := by nlinarith
      have h3 : 0 < 1 - (a * u) ^ 2 := (by nlinarith); have h4 : 0 < 1 - v ^ 2 := by nlinarith
      have hprod_eq : ∀ c d e : ℝ, c * (1 / d) * (1 / e) = c / (d * e) := fun _ _ _ ↦ by ring
      rw [hprod_eq, hprod_eq, div_lt_div_iff₀ (mul_pos h1 h2) (mul_pos h3 h4)]
      have hpos : 0 < a ^ 2 * (1 - a ^ 2) * (v ^ 2 - u ^ 2) :=
        mul_pos (mul_pos (sq_pos_of_pos ha0) (by nlinarith)) (by nlinarith)
      linarith [show a ^ 2 * ((1 - (a * v) ^ 2) * (1 - u ^ 2)) -
          a ^ 2 * ((1 - (a * u) ^ 2) * (1 - v ^ 2)) =
          a ^ 2 * (1 - a ^ 2) * (v ^ 2 - u ^ 2) by ring]
  have hcross₁ : ∀ u ∈ Ioo 0 x, ∀ v ∈ Ioo x 1, f₁ v * dPhiAux u < f₁ u * dPhiAux v :=
    fun u ⟨hu0, hux⟩ v ⟨hxv, hv1⟩ ↦ by
      have huv : u < v := hux.trans hxv
      have hcont_g₁ : ContinuousOn dPhiAux (Icc 0 v) := fun z ⟨hz0, hzv⟩ ↦ by
        refine ContinuousAt.continuousWithinAt ?_
        have : 1 + z ≠ 0 := (by linarith); have : 1 - z ≠ 0 := by linarith
        unfold dPhiAux; fun_prop (disch := assumption)
      exact cauchy_mvt_cross_lt hu0 huv (hcont_f₁.mono (Icc_subset_Icc_right hv1.le)) hcont_g₁
        (fun z hz ↦ hdf₁ z ⟨hz.1, hz.2.trans hv1⟩)
        (fun z hz ↦ hasDerivAt_dPhiAux (by linarith [hz.1]) (hz.2.trans hv1))
        (by simp [f₁, dPhiAux_zero]) dPhiAux_zero
        (fun z ⟨hz0, hzv⟩ ↦ one_div_pos.mpr (by nlinarith [hzv.trans hv1]))
        (fun w₁ hw₁ w₂ hw₂ ↦
          hcross₂ w₁ ⟨hw₁.1, hw₁.2.trans (huv.trans hv1)⟩ w₂ ⟨hw₁.2.trans hw₂.1, hw₂.2.trans hv1⟩)
  have hlt := cauchy_mvt_cross_lt hx0 hx1
    (continuous_phiAux.comp (continuous_const.mul continuous_id)).continuousOn
    continuous_phiAux.continuousOn hdf₀ (fun z ⟨hz0, hz1⟩ ↦ hasDerivAt_phiAux (by linarith) hz1)
    (by simp [phiAux_zero]) phiAux_zero (fun z ⟨hz0, hz1⟩ ↦ dPhiAux_pos hz0 hz1) hcross₁
  dsimp [f₀] at hlt; rwa [mul_one, phiAux_one, mul_comm (phiAux (a * x))] at hlt
private lemma phiAux_mul_le_log_two_mul_phiAux {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiAux a * phiAux x ≤ Real.log 2 * phiAux (a * x) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos; · simp [phiAux_zero]
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt; · simp [phiAux_one]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos; · simp [phiAux_zero]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt; · simp [phiAux_one, mul_comm]
  exact (phiAux_mul_lt_log_two_mul_phiAux ha_pos ha_lt hx_pos hx_lt).le
private lemma phiAux_abs_one_sub_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    phiAux |1 - 2 * p| = Real.log 2 * (1 - binEntropy2 p) := by
  rw [phiAux_eq_log_two_mul_one_sub_binEntropy2 (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith⟩)]; congr 2
  rcases le_total (1 - 2 * p) 0 with h | h
  · rw [abs_of_nonpos h, show (1 - -(1 - 2 * p)) / 2 = 1 - p by ring, binEntropy2_one_sub]
  · rw [abs_of_nonneg h, show (1 - (1 - 2 * p)) / 2 = p by ring]
/-- **Single-letter binary convolution entropy inequality** $h(p \star r) - h(r) \le (1 - h(r))h(p)$
(Section I line 176 and Remark 2 lines 262–268). -/
theorem binEntropy2_binConv_sub_le {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    binEntropy2 (binConv p r) - binEntropy2 r ≤ (1 - binEntropy2 r) * binEntropy2 p := by
  have hc := binConv_mem_Icc ⟨hp0, hp1⟩ ⟨hr0, hr1⟩
  have hphi := phiAux_mul_le_log_two_mul_phiAux (a := |1 - 2 * p|) (x := |1 - 2 * r|)
    (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [← abs_mul, ← one_sub_two_mul_binConv, phiAux_abs_one_sub_two_mul hp0 hp1,
    phiAux_abs_one_sub_two_mul hr0 hr1, phiAux_abs_one_sub_two_mul hc.1 hc.2] at hphi
  have hphi' : (Real.log 2) ^ 2 * ((1 - binEntropy2 p) * (1 - binEntropy2 r)) ≤
      (Real.log 2) ^ 2 * (1 - binEntropy2 (binConv p r)) := by linarith
  linarith [le_of_mul_le_mul_left hphi' (sq_pos_of_pos (Real.log_pos (by norm_num)))]
/-- **Strict single-letter binary convolution entropy inequality** on $(0, 1) \setminus \{1/2\}$. -/
theorem binEntropy2_binConv_sub_lt {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_ne : p ≠ 1 / 2)
    (hr0 : 0 < r) (hr1 : r < 1) (hr_ne : r ≠ 1 / 2) :
    binEntropy2 (binConv p r) - binEntropy2 r < (1 - binEntropy2 r) * binEntropy2 p := by
  have hc := binConv_mem_Icc ⟨hp0.le, hp1.le⟩ ⟨hr0.le, hr1.le⟩
  have hphi := phiAux_mul_lt_log_two_mul_phiAux (a := |1 - 2 * p|) (x := |1 - 2 * r|)
    (abs_pos.mpr fun h ↦ hp_ne (by linarith)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_pos.mpr fun h ↦ hr_ne (by linarith)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [← abs_mul, ← one_sub_two_mul_binConv, phiAux_abs_one_sub_two_mul hp0.le hp1.le,
    phiAux_abs_one_sub_two_mul hr0.le hr1.le, phiAux_abs_one_sub_two_mul hc.1 hc.2] at hphi
  have hphi' : (Real.log 2) ^ 2 * ((1 - binEntropy2 p) * (1 - binEntropy2 r)) <
      (Real.log 2) ^ 2 * (1 - binEntropy2 (binConv p r)) := by linarith
  linarith [lt_of_mul_lt_mul_left hphi' (sq_pos_of_pos (Real.log_pos (by norm_num))).le]
private lemma invBinEntropy2_mem_Ioo {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    invBinEntropy2 y ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨invBinEntropy2_zero ▸ invBinEntropy2_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hy0.le, hy1.le⟩ hy0,
    invBinEntropy2_one ▸ invBinEntropy2_strictMonoOn ⟨hy0.le, hy1.le⟩ ⟨zero_le_one, le_rfl⟩ hy1⟩
private lemma mglPhi_def (t x : ℝ) :
    mglPhi t x = binEntropy2 (binConv (invBinEntropy2 (1 - t)) (invBinEntropy2 x)) := rfl
private lemma mglPsi_def (t x : ℝ) : mglPsi t x = mglPhi t x - (1 - t) := rfl
private lemma mglPsiEnvelope_def (t x : ℝ) : mglPsiEnvelope t x = t * x := rfl
/-- $\mathrm{BSC}^{(t)}$ is less capable than $\mathrm{BEC}(t_1)$ for $t \le t_1$ (lines 176 & 278).
-/
theorem isLessCapable_bscChannel_becChannel {t t₁ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (htt₁ : t ≤ t₁) :
    IsLessCapable (bscChannel t) (becChannel t₁ ht₁0 ht₁1) := by
  intro q; have hq := pmf_zmod2_toReal_mem_Icc q 1; have hr := invBinEntropy2_mem_Icc (1 - t)
  have hconv := binEntropy2_binConv_sub_le hq.1 hq.2 hr.1 (hr.2.trans (by norm_num))
  rw [binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0), sub_sub_cancel] at hconv
  have hq_ent : pmfEntropyBase 2 q = binEntropy2 (q 1).toReal := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_zmod2, binEntropy2_eq_binEntropy_div_log_two]
  rw [channelMutualInfo_bscChannel q ht0 ht1, channelMutualInfo_becChannel, hq_ent]
  exact hconv.trans (mul_le_mul_of_nonneg_right htt₁ (binEntropy2_nonneg hq.1 hq.2))
/-- Monotonicity of Mrs. Gerber's function $x \mapsto \varphi_t(x)$ on $[0, 1]$. -/
theorem mglPhi_monoOn (t : ℝ) : MonotoneOn (mglPhi t) (Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hx; have hr := invBinEntropy2_mem_Icc (1 - t)
  have hp₁ := invBinEntropy2_mem_Icc x₁; have hp₂ := invBinEntropy2_mem_Icc x₂
  have hp_le := invBinEntropy2_monoOn hx₁ hx₂ hx; exact binEntropy2_strictMonoOn.monotoneOn
    ⟨(binConv_mem_Icc ⟨hr.1, hr.2.trans (by norm_num)⟩ ⟨hp₁.1, hp₁.2.trans (by norm_num)⟩).1,
      binConv_le_half hr hp₁⟩
    ⟨(binConv_mem_Icc ⟨hr.1, hr.2.trans (by norm_num)⟩ ⟨hp₂.1, hp₂.2.trans (by norm_num)⟩).1,
      binConv_le_half hr hp₂⟩
    (by rw [binConv_def, binConv_def]; nlinarith [hr.2])
/-- Strict monotonicity of $x \mapsto \varphi_t(x)$ on $[0, 1]$ for $t \in (0, 1]$ (line 193). -/
theorem mglPhi_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    StrictMonoOn (mglPhi t) (Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hx; have hr := invBinEntropy2_mem_Icc (1 - t)
  have hr_lt : invBinEntropy2 (1 - t) < 1 / 2 := invBinEntropy2_one ▸
    invBinEntropy2_strictMonoOn ⟨sub_nonneg.mpr ht1, sub_le_self 1 ht0.le⟩
      ⟨zero_le_one, le_rfl⟩ (by linarith)
  have hp₁ := invBinEntropy2_mem_Icc x₁; have hp₂ := invBinEntropy2_mem_Icc x₂
  have hp_lt := invBinEntropy2_strictMonoOn hx₁ hx₂ hx; exact binEntropy2_strictMonoOn
    ⟨(binConv_mem_Icc ⟨hr.1, hr.2.trans (by norm_num)⟩ ⟨hp₁.1, hp₁.2.trans (by norm_num)⟩).1,
      binConv_le_half hr hp₁⟩
    ⟨(binConv_mem_Icc ⟨hr.1, hr.2.trans (by norm_num)⟩ ⟨hp₂.1, hp₂.2.trans (by norm_num)⟩).1,
      binConv_le_half hr hp₂⟩
    (by rw [binConv_def, binConv_def]; nlinarith)
/-- Monotonicity of Samorodnitsky's function $x \mapsto \psi_t(x)$ on $[0, 1]$. -/
theorem mglPsi_monoOn (t : ℝ) : MonotoneOn (mglPsi t) (Icc 0 1) := fun _ hx₁ _ hx₂ hx ↦
  sub_le_sub_right (mglPhi_monoOn t hx₁ hx₂ hx) (1 - t)
/-- Strict monotonicity of $x \mapsto \psi_t(x)$ on $[0, 1]$ for $t \in (0, 1]$ (line 193). -/
theorem mglPsi_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    StrictMonoOn (mglPsi t) (Icc 0 1) := fun _ hx₁ _ hx₂ hx ↦
  sub_lt_sub_right (mglPhi_strictMonoOn ht0 ht1 hx₁ hx₂ hx) (1 - t)
theorem mglPsi_nonneg {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ mglPsi t x :=
  mglPsi_zero ht0 ht1 ▸ mglPsi_monoOn t ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
theorem mglPsi_le_self {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : mglPsi t x ≤ t := by
  conv_rhs => rw [← mglPsi_one t]
  exact mglPsi_monoOn t ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
theorem mglPsi_mem_Icc {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    mglPsi t x ∈ Icc 0 t := ⟨mglPsi_nonneg ht0 ht1 hx0 hx1, mglPsi_le_self hx0 hx1⟩
/-- **Remark 2 upper-envelope inequality (line 262)**: $\psi_t(x) \le t x = \bar{\psi}_t(x)$. -/
theorem mglPsi_le_mglPsiEnvelope {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : mglPsi t x ≤ mglPsiEnvelope t x := by
  rw [mglPsi_def, mglPhi_def, mglPsiEnvelope_def, binConv_comm]
  have hp := invBinEntropy2_mem_Icc x; have hr := invBinEntropy2_mem_Icc (1 - t)
  have hle := binEntropy2_binConv_sub_le hp.1 (hp.2.trans (by norm_num)) hr.1
    (hr.2.trans (by norm_num))
  rwa [binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0),
    binEntropy2_invBinEntropy2 hx0 hx1, sub_sub_cancel] at hle
/-- **Strict Remark 2 upper-envelope inequality**: $\psi_t(x) < t x = \bar{\psi}_t(x)$. -/
theorem mglPsi_lt_mglPsiEnvelope {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : mglPsi t x < mglPsiEnvelope t x := by
  rw [mglPsi_def, mglPhi_def, mglPsiEnvelope_def, binConv_comm]
  have hp := invBinEntropy2_mem_Ioo hx0 hx1
  have hr := invBinEntropy2_mem_Ioo (by linarith : 0 < 1 - t) (by linarith)
  have hlt := binEntropy2_binConv_sub_lt hp.1 (hp.2.trans (by norm_num)) hp.2.ne hr.1
    (hr.2.trans (by norm_num)) hr.2.ne
  rwa [binEntropy2_invBinEntropy2 (by linarith) (by linarith),
    binEntropy2_invBinEntropy2 hx0.le hx1.le, sub_sub_cancel] at hlt
/-- Normalized BEC mutual information $I_{\mathrm{BEC}}^{(t)}(p) / (n t)$ lies in $[0, 1]$. -/
theorem becMutualInfo_div_mul_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (p : PMF (Fin n → ZMod 2)) :
    becMutualInfo n t ht0.le ht1 p / ((n : ℝ) * t) ∈ Icc (0 : ℝ) 1 := by
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos (Nat.cast_pos.mpr hn) ht0
  refine ⟨div_nonneg (channelMutualInfo_nonneg p _) hnt_pos.le, (div_le_one hnt_pos).mpr ?_⟩
  rw [becMutualInfo_eq_sum_subsetEntropyBits]
  calc
    ∑ S : Finset (Fin n), bernoulliSubsetWeight t S * subsetEntropyBits p S
      ≤ ∑ S : Finset (Fin n), bernoulliSubsetWeight t S * (S.card : ℝ) :=
        Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (subsetEntropyBits_le_card p S)
          (bernoulliSubsetWeight_nonneg ht0.le ht1 S)
    _ = ∑ S : Finset (Fin n), ∑ _i ∈ S, bernoulliSubsetWeight t S :=
        Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, bernoulliSubsetWeight t S := by
        symm; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = (n : ℝ) * t := by
        simp_rw [sum_bernoulliSubsetWeight_of_mem]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- **Remark 2 Eq. (10) and Section I Footnote 1 (lines 193 and 264)**: for $t_1 \in [\eta_t, 1]$,
$n \psi_t(I_{\mathrm{BEC}}^{(t_1)}(p) / (n t_1)) \le
n \psi_t(I_{\mathrm{BEC}}^{(\eta_t)}(p) / (n \eta_t)) \le
\alpha_t I_{\mathrm{BEC}}^{(\eta_t)}(p)$. -/
theorem mul_mglPsi_becMutualInfo_le {n : ℕ} (hn : 0 < n) {t t₁ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ht₁1 : t₁ ≤ 1) (hηt₁ : bscSdpiCoeff t ≤ t₁) (p : PMF (Fin n → ZMod 2)) :
    (n : ℝ) * mglPsi t (becMutualInfo n t₁ (bscSdpiCoeff_nonneg t |>.trans hηt₁) ht₁1 p /
        ((n : ℝ) * t₁)) ≤
      (n : ℝ) * mglPsi t (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t)
        (bscSdpiCoeff_le_one t) p / ((n : ℝ) * bscSdpiCoeff t)) ∧
    (n : ℝ) * mglPsi t (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t)
        (bscSdpiCoeff_le_one t) p / ((n : ℝ) * bscSdpiCoeff t)) ≤
      bscCapSdpiRatio t *
        becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t) p := by
  have hη_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht0 ht1
  have ht₁_pos : 0 < t₁ := hη_pos.trans_le hηt₁; have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem₁ := becMutualInfo_div_mul_mem_Icc hn ht₁_pos ht₁1 p
  have hmem_η := becMutualInfo_div_mul_mem_Icc hn hη_pos (bscSdpiCoeff_le_one t) p
  refine ⟨mul_le_mul_of_nonneg_left (mglPsi_monoOn t hmem₁ hmem_η ?_) hn_pos.le, ?_⟩
  · rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right
      (becMutualInfo_div_le_becMutualInfo_div n p hη_pos hηt₁ ht₁1) hn_pos.le
  · refine (mul_le_mul_of_nonneg_left
      (mglPsi_le_mglPsiEnvelope ht0.le ht1 hmem_η.1 hmem_η.2) hn_pos.le).trans_eq ?_
    rw [mglPsiEnvelope_def, bscCapSdpiRatio_def]; field_simp [hn_pos.ne', hη_pos.ne']

/-! #### Product Bernoulli input $\mathrm{Bern}^{\otimes n}(p)$ and Remark 2 Eq. (11) -/

/-- Single-letter $\mathrm{Bern}(p)$ distribution on `ZMod 2` (Remark 2, line 266). -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ if x = 1 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]; have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel,
      ENNReal.ofReal_one])
lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) :
    bernoulliPMF p hp0 hp1 x = if x = 1 then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl
@[simp] theorem toReal_bernoulliPMF_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 1).toReal = p := by simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]
@[simp] theorem toReal_bernoulliPMF_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 0).toReal = 1 - p := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [bernoulliPMF, h01, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
@[simp] theorem pmfEntropyBase_bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfEntropyBase 2 (bernoulliPMF p hp0 hp1) = binEntropy2 p := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_zmod2, toReal_bernoulliPMF_one, binEntropy2_eq_binEntropy_div_log_two]
/-- The $n$-fold i.i.d. product distribution $\mathrm{Bern}^{\otimes n}(p)$ (line 266). -/
def bernoulliProdPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin n → ZMod 2) :=
  PMF.pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)
lemma bernoulliProdPMF_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliProdPMF n p hp0 hp1 = PMF.pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) := rfl
/-- Single-letter BSC mutual information $g_p(t) = h(p \star h^{-1}(1 - t)) - (1 - t)$ (p. 3). -/
def bscBernoulliSingleMI (p t : ℝ) : ℝ := binEntropy2 (binConv p (invBinEntropy2 (1 - t))) - (1 - t)
lemma bscBernoulliSingleMI_def (p t : ℝ) :
    bscBernoulliSingleMI p t = binEntropy2 (binConv p (invBinEntropy2 (1 - t))) - (1 - t) := rfl
@[simp] theorem bscBernoulliSingleMI_zero (p : ℝ) : bscBernoulliSingleMI p 0 = 0 := by
  rw [bscBernoulliSingleMI_def, sub_zero, invBinEntropy2_one, binConv_half_right, binEntropy2_half,
    sub_self]
@[simp] theorem bscBernoulliSingleMI_one (p : ℝ) : bscBernoulliSingleMI p 1 = binEntropy2 p := by
  simp [bscBernoulliSingleMI_def]
theorem bscBernoulliSingleMI_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : bscBernoulliSingleMI p t ≤ t * binEntropy2 p := by
  rw [bscBernoulliSingleMI_def]; have hr := invBinEntropy2_mem_Icc (1 - t)
  have hle := binEntropy2_binConv_sub_le hp0 hp1 hr.1 (hr.2.trans (by norm_num))
  rwa [binEntropy2_invBinEntropy2 (sub_nonneg.mpr ht1) (sub_le_self 1 ht0), sub_sub_cancel] at hle
theorem bscBernoulliSingleMI_lt {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_ne : p ≠ 1 / 2)
    (ht0 : 0 < t) (ht1 : t < 1) : bscBernoulliSingleMI p t < t * binEntropy2 p := by
  rw [bscBernoulliSingleMI_def]
  have hr := invBinEntropy2_mem_Ioo (by linarith : 0 < 1 - t) (by linarith)
  have hlt := binEntropy2_binConv_sub_lt hp0 hp1 hp_ne hr.1 (hr.2.trans (by norm_num)) hr.2.ne
  rwa [binEntropy2_invBinEntropy2 (by linarith) (by linarith), sub_sub_cancel] at hlt
private lemma channelMutualInfo_pi_dmcExtend {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (q : PMF X) (W : DiscreteChannel X Y)
    (c : ℝ) (hW : ∀ x : X, pmfShannonEntropyReal (W x) = c) :
    channelMutualInfo (PMF.pi fun _ : Fin n ↦ q) (dmcExtend n W) =
      (n : ℝ) * channelMutualInfo q W := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hout : channelOutputPMF (PMF.pi fun _ : Fin n ↦ q) (dmcExtend n W) =
      PMF.pi (fun _ : Fin n ↦ channelOutputPMF q W) := by
    ext y; rw [channelOutputPMF_apply_fintype, PMF.pi_apply]
    have hprod : ∀ x : Fin n → X, PMF.pi (fun _ : Fin n ↦ q) x * dmcExtend n W x y =
        ∏ i : Fin n, (q (x i) * W (x i) (y i)) :=
      fun x ↦ by rw [PMF.pi_apply, dmcExtend_apply, PMF.pi_apply, Finset.prod_mul_distrib]
    simp_rw [hprod, channelOutputPMF_apply_fintype]
    exact (Fintype.prod_sum fun (i : Fin n) (x_i : X) ↦ q x_i * W x_i (y i)).symm
  have hcond : ∀ x : Fin n → X, pmfShannonEntropyReal (dmcExtend n W x) = (n : ℝ) * c := fun x ↦ by
    have h1 := pmfEntropyBase_pi 2 (fun i : Fin n ↦ W (x i))
    simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      ← dmcExtend_apply, hW] at h1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, div_left_inj₀ hlog2] at h1
  have hout_ent : pmfShannonEntropyReal
      (channelOutputPMF (PMF.pi fun _ : Fin n ↦ q) (dmcExtend n W)) =
      (n : ℝ) * pmfShannonEntropyReal (channelOutputPMF q W) := by
    rw [hout]; have h1 := pmfEntropyBase_pi_const 2 n (channelOutputPMF q W)
    simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def] at h1
    rwa [← mul_div_assoc, div_left_inj₀ hlog2] at h1
  rw [channelMutualInfo_def, channelMutualInfo_def, hout_ent]
  simp_rw [hcond, hW, ← Finset.sum_mul, (PMF.pi fun _ : Fin n ↦ q).sum_toReal_eq_one,
    q.sum_toReal_eq_one, one_mul]; ring
/-- Exact $n$-letter BEC mutual information of $\mathrm{Bern}^{\otimes n}(p)$. -/
theorem becMutualInfo_bernoulliProdPMF (n : ℕ) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    becMutualInfo n t ht0 ht1 (bernoulliProdPMF n p hp0 hp1) = (n : ℝ) * t * binEntropy2 p := by
  rw [becMutualInfo_def, bernoulliProdPMF_def,
    channelMutualInfo_pi_dmcExtend n (bernoulliPMF p hp0 hp1) (becChannel t ht0 ht1)
      (Real.binEntropy (1 - t)) (fun x ↦ pmfShannonEntropyReal_erasureChannel_apply _ _ _ x),
    channelMutualInfo_becChannel, pmfEntropyBase_bernoulliPMF, mul_assoc]
/-- Exact $n$-letter BSC mutual information of $\mathrm{Bern}^{\otimes n}(p)$. -/
theorem bscMutualInfo_bernoulliProdPMF (n : ℕ) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bscMutualInfo n t (bernoulliProdPMF n p hp0 hp1) = (n : ℝ) * bscBernoulliSingleMI p t := by
  rw [bscMutualInfo_def, bernoulliProdPMF_def,
    channelMutualInfo_pi_dmcExtend n (bernoulliPMF p hp0 hp1) (bscChannel t)
      (Real.log 2 * (1 - t)) (fun x ↦ pmfShannonEntropyReal_bscChannel_apply ht0 ht1 x),
    channelMutualInfo_bscChannel _ ht0 ht1, toReal_bernoulliPMF_one, bscBernoulliSingleMI_def]
/-- **Remark 2 Eq. (11) (line 268)** for $X^n \sim \mathrm{Bern}^{\otimes n}(p)$. -/
theorem bscMutualInfo_bernoulliProdPMF_div_le (n : ℕ) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    bscMutualInfo n t (bernoulliProdPMF n p hp0 hp1) / t = (n : ℝ) * bscBernoulliSingleMI p t / t ∧
      (n : ℝ) * bscBernoulliSingleMI p t / t ≤ (n : ℝ) * binEntropy2 p ∧
      (n : ℝ) * binEntropy2 p =
        becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
          (bernoulliProdPMF n p hp0 hp1) / bscSdpiCoeff t := by
  have hη_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht0 ht1
  refine ⟨by rw [bscMutualInfo_bernoulliProdPMF n hp0 hp1 ht0.le ht1], ?_, ?_⟩
  · rw [div_le_iff₀ ht0]
    linarith [mul_le_mul_of_nonneg_left (bscBernoulliSingleMI_le hp0 hp1 ht0.le ht1)
      (Nat.cast_nonneg n)]
  · rw [becMutualInfo_bernoulliProdPMF n hp0 hp1 (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t),
      mul_right_comm, mul_div_cancel_right₀ _ hη_pos.ne']
/-- **Strict Remark 2 Eq. (11) counterexample to Theorem 1 without linear code hypothesis**. -/
theorem bscMutualInfo_bernoulliProdPMF_div_lt {n : ℕ} (hn : 0 < n) {p t : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hp_ne : p ≠ 1 / 2) (ht0 : 0 < t) (ht1 : t < 1) :
    bscMutualInfo n t (bernoulliProdPMF n p hp0.le hp1.le) / t <
      becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (bernoulliProdPMF n p hp0.le hp1.le) / bscSdpiCoeff t := by
  obtain ⟨heq1, _, heq2⟩ := bscMutualInfo_bernoulliProdPMF_div_le n hp0.le hp1.le ht0 ht1.le
  rw [heq1, ← heq2, div_lt_iff₀ ht0]
  linarith [mul_lt_mul_of_pos_left (bscBernoulliSingleMI_lt hp0 hp1 hp_ne ht0 ht1)
    (Nat.cast_pos.mpr hn)]

end Papers.arxiv_2401_14710
end
