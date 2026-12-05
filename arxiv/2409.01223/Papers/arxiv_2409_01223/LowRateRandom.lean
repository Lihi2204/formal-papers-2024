module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01223.LowRateNoisy
public import Papers.arxiv_2409_01223.SuperLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Rate Error Exponents Under the Random Sequencing Error Model

This module formalizes Section V.C (`eq:random_model_achievability`, `eq:random_model_converse`,
`cor:rand_exponent`) of Ling and Scarlett (`arXiv:2409.01223`) under standard Lean axioms, together
with an explicit `N = 0` boundary counterexample (Erratum 3):

1. **Coupled sampling-error-output law (`main.tex:815-848`)**:
   - `randomStepTriplePMF` and `randomCoupledLaw` coupling pre-sequencing sampled molecules `x_r`,
     i.i.d. `Bernoulli(p)` sequencing error indicators `e_r`, and channel outputs `y_r`;
   - exact marginals (`randomCoupledLaw_map_fst`, `randomCoupledLaw_map_err`,
     `randomCoupledLaw_map_fst_err`, `randomCoupledLaw_map_snd`) and triple factorization
     (`randomCoupledLaw_triple_apply`).
2. **Decoding event and non-asymptotic achievability (`eq:random_model_achievability`)**:
   - `randTopKSampleCount`, `randErrCount`, `randHitCount`, and `random_decoding_failure_imp`;
   - `optRandomErrProbNoMultiset_le_random_bound_general` (all `N : ℕ`) and
     `optRandomErrProbNoMultiset_le_random_bound` (`1 ≤ N`).
3. **Zero-read boundary counterexample (Erratum 3, `main.tex:805`)**:
   - `optErrProb_zero_reads`, `optErrProbNoMultiset_zero_reads`,
     `optRandomErrProb_zero_reads`, `optRandomErrProbNoMultiset_zero_reads`, and
     `counterexample_random_N_zero`.
4. **Converse, combined non-asymptotic bounds, and asymptotic exponent (`cor:rand_exponent`)**:
   - `quarter_mul_max_p_div_pow_le_optRandomErrProb`,
     `quarter_mul_max_p_k3_pow_le_optRandomErrProbNoMultiset`, `random_nonAsymp_bounds`,
     `separationK2_le_separationK1`, `tendsto_lowRate_random_exponent`, and
     `tendsto_lowRate_randomNoMultiset_exponent`.

## Source correspondence (`main.tex`, `arXiv:2409.01223`)

- `\label{eq:random_model_achievability}` (`main.tex:805`):
  `optRandomErrProbNoMultiset_le_random_bound`,
  `optRandomErrProbNoMultiset_le_random_bound_general`.
- `\label{eq:random_model_converse}` (`main.tex:810`):
  `quarter_mul_max_p_div_pow_le_optRandomErrProb`,
  `quarter_mul_max_p_k3_pow_le_optRandomErrProbNoMultiset`, `random_nonAsymp_bounds`.
- `\label{cor:rand_exponent}` (`main.tex:892-936`):
  `tendsto_lowRate_random_exponent`, `tendsto_lowRate_randomNoMultiset_exponent`.

## Formalization Notes

- **Erratum 3 (`eq:random_model_achievability`, `main.tex:805`)**: the paper states
  `P_e^*(M) ≤ N ^ 3 * 2 ^ (M + 3 * N) * ...` without restricting to `N ≥ 1` or stating the
  standing scaling `M ^ α ≤ Q`. At `N = 0` with `J ≥ 2`, every outer codebook and decoder suffers
  `optRandomErrProb = optRandomErrProbNoMultiset = 1 - 1 / J ≥ 1 / 2 > 0`
  (`counterexample_random_N_zero` on `(Q, M, J, N) = (4, 2, 2, 0)`), whereas the right-hand side
  evaluates to `0`. Assuming `1 ≤ N` (and `M ^ α ≤ Q`), the paper's bound holds universally, and
  replacing `N ^ 3` by `1` holds for all `N : ℕ`.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter unitInterval
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Coupled Sampling, Sequencing-Error, and Output Law -/

section CoupledLaw

/-- Single-draw coupled step on `Fin Q × Bool × Fin Q`: given sampled molecule `x : Fin Q`, sample
a sequencing-error bit `e ~ Bernoulli(p)` and emit `(x, true, y)` with `y ~ Uniform(Fin Q)` when
`e = true`, or `(x, false, x)` when `e = false`. -/
noncomputable def randomStepTriplePMF (Q : ℕ) (hQ : 0 < Q) (p : I) (x : Fin Q) :
    PMF (Fin Q × Bool × Fin Q) :=
  (bernoulliBoolPMF p).bind fun e ↦
    if e then (uniformFinPMF hQ).map fun y ↦ (x, true, y)
    else PMF.pure (x, false, x)

theorem randomStepTriplePMF_def (Q : ℕ) (hQ : 0 < Q) (p : I) (x : Fin Q) :
    randomStepTriplePMF Q hQ p x =
      (bernoulliBoolPMF p).bind fun e ↦
        if e then (uniformFinPMF hQ).map fun y ↦ (x, true, y)
        else PMF.pure (x, false, x) := by rfl

@[simp, grind =]
theorem randomStepTriplePMF_apply (Q : ℕ) (hQ : 0 < Q) (p : I) (x x' : Fin Q) (e : Bool)
    (y : Fin Q) :
    randomStepTriplePMF Q hQ p x (x', e, y) =
      (if x' = x then (1 : ℝ≥0∞) else 0) * bernoulliBoolPMF p e *
        (if e then uniformFinPMF hQ y else PMF.pure x y) := by
  rw [randomStepTriplePMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hxx' : x' = x
  · subst hxx'
    cases e
    · have h0 : ((uniformFinPMF hQ).map fun y' ↦ (x', true, y')) (x', false, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun y' _ ↦ by simp
      simp [h0, PMF.pure_apply]
    · have h0 : (PMF.pure (x', false, x')) (x', true, y) = 0 := by simp [PMF.pure_apply]
      have hmap : ((uniformFinPMF hQ).map fun y' ↦ (x', true, y')) (x', true, y) =
          uniformFinPMF hQ y := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy'.symm]
        · intro hmem; exact absurd (Finset.mem_univ y) hmem
      simp [h0, hmap]
  · have h1 : ((uniformFinPMF hQ).map fun y' ↦ (x, true, y')) (x', e, y) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      split_ifs with heq
      · exact absurd (congrArg Prod.fst heq) hxx'
      · rfl
    have h2 : (PMF.pure (x, false, x)) (x', e, y) = 0 := by
      rw [PMF.pure_apply]
      split_ifs with heq
      · exact absurd (congrArg Prod.fst heq) hxx'
      · rfl
    simp [hxx', h1, h2]

/-- Length-`N` coupled distribution on `Fin N → Fin Q × Bool × Fin Q` for `N` i.i.d. draws from
codeword `A` followed by random-replacement sequencing errors at rate `p`. -/
noncomputable def randomCoupledLaw {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) : PMF (Fin N → Fin Q × Bool × Fin Q) :=
  sampleLaw N ((singleSamplePMF A hA hM).bind (randomStepTriplePMF Q hQ p))

theorem randomCoupledLaw_def {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    randomCoupledLaw N A hA hM hQ p =
      sampleLaw N ((singleSamplePMF A hA hM).bind (randomStepTriplePMF Q hQ p)) := by rfl

/-- The first coordinate marginal of `randomCoupledLaw` is `sampleLaw N (singleSamplePMF ...)`. -/
theorem randomCoupledLaw_map_fst {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    (randomCoupledLaw N A hA hM hQ p).map (fun z r ↦ (z r).1) =
      sampleLaw N (singleSamplePMF A hA hM) := by
  rw [randomCoupledLaw_def, sampleLaw_map]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun x : Fin Q ↦ (randomStepTriplePMF Q hQ p x).map Prod.fst) = PMF.pure := by
    funext x
    rw [randomStepTriplePMF_def, PMF.map_bind]
    have hbranch : (fun e : Bool ↦
        (if e then (uniformFinPMF hQ).map fun y ↦ (x, true, y)
          else PMF.pure (x, false, x)).map Prod.fst) = fun _ ↦ PMF.pure x := by
      funext e
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      · simp only [↓reduceIte, PMF.map_comp]
        exact PMF.map_const (uniformFinPMF hQ) x
    rw [hbranch, PMF.bind_const]
  rw [hfun, PMF.bind_pure]

/-- The error-indicator marginal of `randomCoupledLaw` is `bernoulliErrorsPMF N p`. -/
theorem randomCoupledLaw_map_err {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    (randomCoupledLaw N A hA hM hQ p).map (fun z r ↦ (z r).2.1) = bernoulliErrorsPMF N p := by
  rw [randomCoupledLaw_def, bernoulliErrorsPMF_def,
    sampleLaw_map (f := fun t : Fin Q × Bool × Fin Q ↦ t.2.1)]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun x : Fin Q ↦ (randomStepTriplePMF Q hQ p x).map (fun t ↦ t.2.1)) =
      fun _ ↦ bernoulliBoolPMF p := by
    funext x
    rw [randomStepTriplePMF_def, PMF.map_bind]
    have hbranch : (fun e : Bool ↦
        (if e then (uniformFinPMF hQ).map fun y ↦ (x, true, y)
          else PMF.pure (x, false, x)).map (fun t ↦ t.2.1)) = PMF.pure := by
      funext e
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      · simp only [↓reduceIte, PMF.map_comp]
        exact PMF.map_const (uniformFinPMF hQ) true
    rw [hbranch, PMF.bind_pure]
  rw [hfun, PMF.bind_const]

/-- The joint `(x, e)` marginal of `randomCoupledLaw` factors as independent `singleSamplePMF` and
`bernoulliBoolPMF p` draws. -/
theorem randomCoupledLaw_map_fst_err {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    (randomCoupledLaw N A hA hM hQ p).map (fun z r ↦ ((z r).1, (z r).2.1)) =
      sampleLaw N
        ((singleSamplePMF A hA hM).bind fun x ↦ (bernoulliBoolPMF p).map fun e ↦ (x, e)) := by
  rw [randomCoupledLaw_def,
    sampleLaw_map (f := fun t : Fin Q × Bool × Fin Q ↦ (t.1, t.2.1))]
  congr 1
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [randomStepTriplePMF_def, PMF.map_bind]
  have hbranch : (fun e : Bool ↦
      (if e then (uniformFinPMF hQ).map fun y ↦ (x, true, y)
        else PMF.pure (x, false, x)).map fun t ↦ (t.1, t.2.1)) =
      PMF.pure ∘ fun e ↦ (x, e) := by
    funext e
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]; rfl
    · simp only [↓reduceIte, PMF.map_comp]
      exact PMF.map_const (uniformFinPMF hQ) (x, true)
  rw [hbranch, PMF.bind_pure_comp]

/-- The output-molecule marginal of `randomCoupledLaw` is
`outputLaw N A hA hM (randomChannel Q hQ p)`. -/
theorem randomCoupledLaw_map_snd {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q)) (hA : A.card = M)
    (hM : 0 < M) (hQ : 0 < Q) (p : I) :
    (randomCoupledLaw N A hA hM hQ p).map (fun z r ↦ (z r).2.2) =
      outputLaw N A hA hM (randomChannel Q hQ p) := by
  rw [randomCoupledLaw_def, outputLaw_def,
    sampleLaw_map (f := fun t : Fin Q × Bool × Fin Q ↦ t.2.2)]
  congr 1
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x ↦ ?_)
  ext y
  rw [randomStepTriplePMF_def, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    randomChannel_apply]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_map, PMF.pure_apply, bernoulliBoolPMF_true,
    bernoulliBoolPMF_false, PMF.map_comp]
  have hid : ((fun t : Fin Q × Bool × Fin Q ↦ t.2.2) ∘ fun y' ↦ (x, true, y')) = id := rfl
  rw [hid, PMF.map_id, uniformFinPMF_apply]
  by_cases hyx : y = x <;> simp [hyx, add_comm]

/-- Explicit coordinatewise factorization of `randomCoupledLaw` into pre-sequencing samples `x`,
error mask `e`, and conditional replacement kernel on `(x, e)`. -/
theorem randomCoupledLaw_triple_apply {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q))
    (hA : A.card = M) (hM : 0 < M) (hQ : 0 < Q) (p : I)
    (x : Fin N → Fin Q) (e : Fin N → Bool) (y : Fin N → Fin Q) :
    (randomCoupledLaw N A hA hM hQ p (fun r ↦ (x r, e r, y r))).toReal =
      (sampleLaw N (singleSamplePMF A hA hM) x).toReal *
        (bernoulliErrorsPMF N p e).toReal *
        (prodKernelPMF
          (fun q : Fin Q × Bool ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1)
          (fun r ↦ (x r, e r)) y).toReal := by
  have hsingle : ∀ a : Fin Q, ∀ b : Bool, ∀ c : Fin Q,
      ((singleSamplePMF A hA hM).bind (randomStepTriplePMF Q hQ p)) (a, b, c) =
        singleSamplePMF A hA hM a * bernoulliBoolPMF p b *
          (if b then uniformFinPMF hQ else PMF.pure a) c := fun a b c ↦ by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp only [randomStepTriplePMF_apply, ↓reduceIte]
      cases b <;> simp [mul_assoc]
    · intro a' _ ha'
      have hne : a ≠ a' := fun h ↦ ha' h.symm
      simp [randomStepTriplePMF_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [randomCoupledLaw_def, sampleLaw_apply]
  have hprod : (∏ r : Fin N,
      ((singleSamplePMF A hA hM).bind (randomStepTriplePMF Q hQ p)) (x r, e r, y r)) =
      sampleLaw N (singleSamplePMF A hA hM) x * bernoulliErrorsPMF N p e *
        prodKernelPMF
          (fun q : Fin Q × Bool ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1)
          (fun r ↦ (x r, e r)) y := by
    simp_rw [hsingle, Finset.prod_mul_distrib, sampleLaw_apply, prodKernelPMF_apply]
    rw [bernoulliErrorsPMF_def, sampleLaw_apply]
  rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Any realization `z` in the support of `randomCoupledLaw` draws `(z r).1` from `A` and preserves
`(z r).2.2 = (z r).1` whenever `(z r).2.1 = false`. -/
theorem randomCoupledLaw_support_mem {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q))
    (hA : A.card = M) (hM : 0 < M) (hQ : 0 < Q) (p : I)
    {z : Fin N → Fin Q × Bool × Fin Q} (hz : randomCoupledLaw N A hA hM hQ p z ≠ 0) :
    ∀ r : Fin N, (z r).1 ∈ A ∧ ((z r).2.1 = false → (z r).2.2 = (z r).1) := by
  intro r
  have hr_ne : ((singleSamplePMF A hA hM).bind (randomStepTriplePMF Q hQ p)) (z r) ≠ 0 := by
    intro h0; apply hz
    rw [randomCoupledLaw_def, sampleLaw_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ r) h0
  rcases hzr : z r with ⟨x, e, y⟩
  rw [hzr] at hr_ne
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x] at hr_ne
  · simp only [randomStepTriplePMF_apply, ↓reduceIte, one_mul] at hr_ne
    refine ⟨?_, fun he ↦ ?_⟩
    · by_contra hmem; apply hr_ne
      simp [singleSamplePMF_apply, Multiset.count_eq_zero.mpr hmem]
    · dsimp only at he ⊢
      subst he; by_contra hne; apply hr_ne
      have hpure : PMF.pure x y = 0 := by simp [PMF.pure_apply, hne]
      simp [hpure]
  · intro x' _ hx'
    have hne : x ≠ x' := fun h ↦ hx' h.symm
    exact mul_eq_zero.mpr (Or.inr (by simp [randomStepTriplePMF_apply, hne]))
  · intro hmem; exact absurd (Finset.mem_univ x) hmem

end CoupledLaw

/-! ### 2. Counting Variables and Random-Model Decoding Implication -/

section DecodingImplication

/-- Maximum number of pre-sequencing reads in `z` falling into any `K`-subset of `S` (`N₁`). -/
def randTopKSampleCount {Q N : ℕ} (K : ℕ) (S : Finset (Fin Q))
    (z : Fin N → Fin Q × Bool × Fin Q) : ℕ :=
  (S.powersetCard K).sup fun U ↦ #{r : Fin N | (z r).1 ∈ U}

theorem randTopKSampleCount_def {Q N : ℕ} (K : ℕ) (S : Finset (Fin Q))
    (z : Fin N → Fin Q × Bool × Fin Q) :
    randTopKSampleCount K S z =
      (S.powersetCard K).sup fun U ↦ #{r : Fin N | (z r).1 ∈ U} := by rfl

@[simp, grind =]
theorem randTopKSampleCount_apply {Q N : ℕ} (K : ℕ) (S : Finset (Fin Q))
    (z : Fin N → Fin Q × Bool × Fin Q) :
    randTopKSampleCount K S z =
      (S.powersetCard K).sup fun U ↦ #{r : Fin N | (z r).1 ∈ U} := by rfl

/-- Total number of sequencing errors (`(z r).2.1 = true`) in `z` (`N₂`). -/
def randErrCount {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) : ℕ :=
  #{r : Fin N | (z r).2.1 = true}

theorem randErrCount_def {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) :
    randErrCount z = #{r : Fin N | (z r).2.1 = true} := by rfl

@[simp, grind =]
theorem randErrCount_apply {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) :
    randErrCount z = #{r : Fin N | (z r).2.1 = true} := by rfl

/-- Number of sequencing errors whose random replacement lands inside `S` (`N_{3, j}`). -/
def randHitCount {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) (S : Finset (Fin Q)) : ℕ :=
  #{r : Fin N | (z r).2.1 = true ∧ (z r).2.2 ∈ S}

theorem randHitCount_def {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) (S : Finset (Fin Q)) :
    randHitCount z S = #{r : Fin N | (z r).2.1 = true ∧ (z r).2.2 ∈ S} := by rfl

@[simp, grind =]
theorem randHitCount_apply {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) (S : Finset (Fin Q)) :
    randHitCount z S = #{r : Fin N | (z r).2.1 = true ∧ (z r).2.2 ∈ S} := by rfl

/-- `randTopKSampleCount K S z` is at most `N`. -/
theorem randTopKSampleCount_le {Q N : ℕ} (K : ℕ) (S : Finset (Fin Q))
    (z : Fin N → Fin Q × Bool × Fin Q) : randTopKSampleCount K S z ≤ N :=
  Finset.sup_le fun _ _ ↦ (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

/-- `randErrCount z` is at most `N`. -/
theorem randErrCount_le {Q N : ℕ} (z : Fin N → Fin Q × Bool × Fin Q) :
    randErrCount z ≤ N :=
  (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

private lemma exists_superset_card_eq_rand {α : Type*}
    {T S : Finset α} {K : ℕ} (hTS : T ⊆ S) (hTK : T.card ≤ K) (hKS : K ≤ S.card) :
    ∃ U ∈ S.powersetCard K, T ⊆ U := by
  classical
  have hdiff : K - T.card ≤ (S \ T).card := by rw [Finset.card_sdiff_of_subset hTS]; omega
  obtain ⟨W, hWS, hWcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint T W :=
    Finset.disjoint_left.mpr fun _ hxT hxW ↦ (Finset.mem_sdiff.mp (hWS hxW)).2 hxT
  refine ⟨T ∪ W, Finset.mem_powersetCard.mpr ⟨Finset.union_subset hTS
    (hWS.trans Finset.sdiff_subset), by rw [Finset.card_union_of_disjoint hdisj, hWcard]; omega⟩,
    Finset.subset_union_left⟩

/-- Random-model decoding failure implication (`main.tex:821-826`): if
`maxMultiplicityOverlapDecoder` fails to recover transmitted message `i` on `fun r ↦ (z r).2.2`,
then some `j ≠ i` satisfies `N ≤ N₁ + N₂ + N_{3, j}`. -/
theorem random_decoding_failure_imp {Q M J N K₁ : ℕ}
    (hJ : 0 < J) {C : OuterCodebook Q M J} (hC : IsMultisetFree C) (hK : K₁ ≤ M)
    {i : Fin J} (hinter : ∀ j : Fin J, j ≠ i → codewordInterCard (C i) (C j) ≤ K₁)
    {z : Fin N → Fin Q × Bool × Fin Q}
    (hz_mem : ∀ r : Fin N, (z r).1 ∈ (C i).1)
    (hz_noerr : ∀ r : Fin N, (z r).2.1 = false → (z r).2.2 = (z r).1)
    (hfail : maxMultiplicityOverlapDecoder hJ C (fun r ↦ (z r).2.2) ≠ i) :
    ∃ j : Fin J, j ≠ i ∧
      N ≤ randTopKSampleCount K₁ (C i).1.toFinset z + randErrCount z +
        randHitCount z (C j).1.toFinset := by
  classical
  let y : Fin N → Fin Q := fun r ↦ (z r).2.2
  let j : Fin J := maxMultiplicityOverlapDecoder hJ C y
  refine ⟨j, hfail, ?_⟩
  let Si : Finset (Fin Q) := (C i).1.toFinset
  let Sj : Finset (Fin Q) := (C j).1.toFinset
  have hCi_nodup : (C i).1.Nodup := (isMultisetFree_iff C).mp hC i
  have hSi_card : Si.card = M := (Multiset.toFinset_card_of_nodup hCi_nodup).trans (C i).2
  have hN_sub_err : N ≤ #{r : Fin N | y r ∈ Si} + randErrCount z := by
    have hsplit : #{r : Fin N | y r ∈ Si} + #{r : Fin N | y r ∉ Si} = N := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun r ↦ y r ∈ Si)
    have hnotSi : #{r : Fin N | y r ∉ Si} ≤ randErrCount z := by
      rw [randErrCount_def]
      refine Finset.card_le_card fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_contra hne
      have hy_eq : y r = (z r).1 := hz_noerr r (Bool.eq_false_iff.mpr hne)
      exact hr (Multiset.mem_toFinset.mpr (hy_eq ▸ hz_mem r))
    omega
  have hij_score : #{r : Fin N | y r ∈ Si} ≤ #{r : Fin N | y r ∈ Sj} := by
    simpa only [Finset.card_filter] using
      le_multiplicityOverlap_maxMultiplicityOverlapDecoder hJ C y i
  have hSj_le : #{r : Fin N | y r ∈ Sj} ≤ #{r : Fin N | (z r).1 ∈ Si ∩ Sj} + randHitCount z Sj := by
    have hsub : Finset.univ.filter (fun r : Fin N ↦ y r ∈ Sj) ⊆
        Finset.univ.filter (fun r : Fin N ↦ (z r).1 ∈ Si ∩ Sj) ∪
          Finset.univ.filter (fun r : Fin N ↦ (z r).2.1 = true ∧ y r ∈ Sj) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      by_cases he : (z r).2.1 = true
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, he, hr.2⟩)
      · have hyx : y r = (z r).1 := hz_noerr r (Bool.eq_false_iff.mpr he)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr (hz_mem r), hyx ▸ hr.2⟩⟩)
    simpa only [randHitCount_def, y] using
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hinter_card : (Si ∩ Sj).card ≤ K₁ := by
    rw [← codewordInterCard_eq_toFinset_inter_card hCi_nodup]
    exact hinter j hfail
  obtain ⟨U, hUmem, hUsub⟩ := exists_superset_card_eq_rand (Finset.subset_inter_iff.mp
    (Finset.Subset.refl (Si ∩ Sj))).1 hinter_card (hSi_card ▸ hK)
  have hinter_le_topK : #{r : Fin N | (z r).1 ∈ Si ∩ Sj} ≤ randTopKSampleCount K₁ Si z := by
    have hcard_le : #{r : Fin N | (z r).1 ∈ Si ∩ Sj} ≤ #{r : Fin N | (z r).1 ∈ U} :=
      Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hUsub hr
    exact hcard_le.trans (Finset.le_sup (f := fun V ↦ #{r : Fin N | (z r).1 ∈ V}) hUmem)
  dsimp only [Si, Sj] at hN_sub_err hij_score hSj_le hinter_le_topK
  omega

end DecodingImplication

/-! ### 3. Tail Bounds and Non-Asymptotic Achievability (`eq:random_model_achievability`) -/

section Achievability

private lemma sum_filter_le_sum_of_imp {α β : Type*} [Fintype α]
    (s : Finset β) (p : α → Prop) [DecidablePred p]
    (q : β → α → Prop) [∀ b, DecidablePred (q b)]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (himp : ∀ a, p a → f a ≠ 0 → ∃ b ∈ s, q b a) :
    (∑ a : α with p a, f a) ≤ ∑ b ∈ s, ∑ a : α with q b a, f a := by
  classical
  have hpt : ∀ a : α, (if p a then f a else 0) ≤ ∑ b ∈ s, if q b a then f a else 0 := fun a ↦ by
    by_cases hpa : p a
    · by_cases hfa : f a = 0
      · simp [hpa, hfa]
      · obtain ⟨b, hbs, hqb⟩ := himp a hpa hfa
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpa h)]
        refine le_trans ?_ (Finset.single_le_sum
          (fun b' _ ↦ by split_ifs <;> [exact hf a; exact le_rfl]) hbs)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqb h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpa)]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hf a; exact le_rfl]
  calc (∑ a : α with p a, f a)
      = ∑ a : α, if p a then f a else 0 := Finset.sum_filter _ _
    _ ≤ ∑ a : α, ∑ b ∈ s, if q b a then f a else 0 := Finset.sum_le_sum fun a _ ↦ hpt a
    _ = ∑ b ∈ s, ∑ a : α with q b a, f a := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]

private lemma sum_sampleLaw_topK_ge_le {Q M N K₁ : ℕ} (hM : 0 < M)
    (A : OuterCodeword Q M) (hA : A.1.Nodup) (hKM : K₁ ≤ M) (n₁ : ℕ) :
    (∑ x : Fin N → Fin Q with
        n₁ ≤ (A.1.toFinset.powersetCard K₁).sup (fun U ↦ #{r : Fin N | x r ∈ U}),
      (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) ≤
        (2 : ℝ) ^ M * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := by
  classical
  have hAcard : A.1.toFinset.card = M := (Multiset.toFinset_card_of_nodup hA).trans A.2
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · have hsum_le : (∑ x : Fin N → Fin Q with
          0 ≤ (A.1.toFinset.powersetCard K₁).sup (fun U ↦ #{r : Fin N | x r ∈ U}),
        (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (sum_pmf_toReal_eq_one_noisy _)
    simpa using hsum_le.trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ M)
  · have hne : (A.1.toFinset.powersetCard K₁).Nonempty :=
      Finset.powersetCard_nonempty.mpr (hKM.trans_eq hAcard.symm)
    have hunion : (∑ x : Fin N → Fin Q with
          n₁ ≤ (A.1.toFinset.powersetCard K₁).sup (fun U ↦ #{r : Fin N | x r ∈ U}),
        (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) ≤
        ∑ U ∈ A.1.toFinset.powersetCard K₁, ∑ x : Fin N → Fin Q with n₁ ≤ #{r : Fin N | x r ∈ U},
          (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal := by
      refine sum_filter_le_sum_of_imp (A.1.toFinset.powersetCard K₁) _ _ _
        (fun _ ↦ ENNReal.toReal_nonneg) fun x hx _ ↦ ?_
      obtain ⟨U, hUmem, hUeq⟩ := Finset.exists_mem_eq_sup (A.1.toFinset.powersetCard K₁) hne
        (fun U ↦ #{r : Fin N | x r ∈ U})
      exact ⟨U, hUmem, hx.trans_eq hUeq⟩
    have hsingle : ∀ U ∈ A.1.toFinset.powersetCard K₁,
        (∑ x : Fin N → Fin Q with n₁ ≤ #{r : Fin N | x r ∈ U},
          (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) ≤
          (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := fun U hU ↦ by
      have hbin := binomial_subset_tail_le N (singleSamplePMF A.1 A.2 hM) (fun a ↦ a ∈ U) n₁
      have hprob : (∑ a : Fin Q with a ∈ U, (singleSamplePMF A.1 A.2 hM a).toReal) =
          (K₁ : ℝ) / M := by
        rw [show (Finset.univ.filter fun a : Fin Q ↦ a ∈ U) = U from by ext a; simp]
        have hterm : ∀ a ∈ U, (singleSamplePMF A.1 A.2 hM a).toReal = 1 / (M : ℝ) := fun a ha ↦ by
          have haA : a ∈ A.1 := Multiset.mem_toFinset.mp ((Finset.mem_powersetCard.mp hU).1 ha)
          simp [singleSamplePMF_apply, Multiset.count_eq_one_of_mem hA haA, ENNReal.toReal_inv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, (Finset.mem_powersetCard.mp hU).2,
          nsmul_eq_mul]
        ring
      rw [hprob] at hbin
      exact hbin
    calc (∑ x : Fin N → Fin Q with
            n₁ ≤ (A.1.toFinset.powersetCard K₁).sup (fun U ↦ #{r : Fin N | x r ∈ U}),
          (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal)
        ≤ ∑ U ∈ A.1.toFinset.powersetCard K₁,
            ∑ x : Fin N → Fin Q with n₁ ≤ #{r : Fin N | x r ∈ U},
              (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal := hunion
      _ ≤ ∑ _U ∈ A.1.toFinset.powersetCard K₁, (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ :=
          Finset.sum_le_sum hsingle
      _ = (M.choose K₁ : ℝ) * ((N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁) := by
          rw [Finset.sum_const, Finset.card_powersetCard, hAcard, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ M * ((N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁) := by
          gcongr; exact_mod_cast Nat.choose_le_two_pow M K₁
      _ = (2 : ℝ) ^ M * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := by ring

private lemma sum_bernoulliErrors_errCount_eq_le (N n₂ : ℕ) (p : I) :
    (∑ e : Fin N → Bool with #{r : Fin N | e r = true} = n₂,
      (bernoulliErrorsPMF N p e).toReal) ≤ (N.choose n₂ : ℝ) * (p : ℝ) ^ n₂ := by
  have hsub : (∑ e : Fin N → Bool with #{r : Fin N | e r = true} = n₂,
        (bernoulliErrorsPMF N p e).toReal) ≤
      ∑ e : Fin N → Bool with n₂ ≤ #{r : Fin N | e r = true},
        (bernoulliErrorsPMF N p e).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; omega)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  refine hsub.trans ?_
  have hbin := binomial_subset_tail_le N (bernoulliBoolPMF p) (fun b ↦ b = true) n₂
  have hprob : (∑ b : Bool with b = true, (bernoulliBoolPMF p b).toReal) = (p : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_bool]
    simp [bernoulliBoolPMF_true]
  rw [hprob, ← bernoulliErrorsPMF_def] at hbin
  exact hbin

private lemma sum_prodKernel_hitCount_single_le {Q M N : ℕ} (hQ : 0 < Q) (p_x : Fin N → Fin Q)
    (e : Fin N → Bool) (S : Finset (Fin Q)) (hSM : S.card ≤ M) (n₃ : ℕ) :
    (∑ y : Fin N → Fin Q with n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ S},
      (prodKernelPMF
        (fun q : Fin Q × Bool ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1)
        (fun r ↦ (p_x r, e r)) y).toReal) ≤ (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃ := by
  classical
  let K_rand : Fin Q × Bool → PMF (Fin Q) :=
    fun q ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1
  let E : Finset (Fin N) := Finset.univ.filter fun r ↦ e r = true
  let F : Finset (Finset (Fin N)) := E.powersetCard n₃
  have hE_le : E.card ≤ N := (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  have hunion : (∑ y : Fin N → Fin Q with n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ S},
        (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal) ≤
      ∑ T ∈ F, ∑ y : Fin N → Fin Q with ∀ r ∈ T, y r ∈ S,
        (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal := by
    refine sum_filter_le_sum_of_imp F _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) fun y hy _ ↦ ?_
    have hyE : n₃ ≤ #{r ∈ E | y r ∈ S} :=
      hy.trans_eq (congrArg Finset.card (by ext r; simp [E]))
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hyE
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨fun r hr ↦ (Finset.mem_filter.mp (hTsub hr)).1,
      hTcard⟩, fun r hr ↦ (Finset.mem_filter.mp (hTsub hr)).2⟩
  have hsingle : ∀ T ∈ F,
      (∑ y : Fin N → Fin Q with ∀ r ∈ T, y r ∈ S,
        (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal) ≤
        ((M : ℝ) / Q) ^ n₃ := fun T hT ↦ by
    have hterm : ∀ y : Fin N → Fin Q,
        (if ∀ r ∈ T, y r ∈ S then (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal else 0) =
          ∏ r : Fin N, if r ∈ T then
            (if y r ∈ S then (K_rand (p_x r, e r) (y r)).toReal else 0)
            else (K_rand (p_x r, e r) (y r)).toReal := fun y ↦ by
      by_cases hy : ∀ r ∈ T, y r ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), prodKernelPMF_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ T <;> simp [hr, hy]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
        push Not at hy; obtain ⟨r₀, hr₀, hyr⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀, hyr])).symm
    rw [Finset.sum_filter]; simp_rw [hterm]
    rw [← Fintype.prod_sum fun r (a : Fin Q) ↦
      if r ∈ T then (if a ∈ S then (K_rand (p_x r, e r) a).toReal else 0)
      else (K_rand (p_x r, e r) a).toReal]
    have hprod_le : (∏ r : Fin N, ∑ a : Fin Q,
        if r ∈ T then (if a ∈ S then (K_rand (p_x r, e r) a).toReal else 0)
        else (K_rand (p_x r, e r) a).toReal) ≤
        ∏ r : Fin N, if r ∈ T then ((M : ℝ) / Q) else 1 := by
      refine Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity) fun r _ ↦ ?_
      by_cases hr : r ∈ T
      · have her : e r = true := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hr)).2
        simp only [hr, ↓reduceIte, K_rand, her]
        have hsumS : (∑ a : Fin Q, if a ∈ S then (uniformFinPMF hQ a).toReal else 0) =
            (S.card : ℝ) / Q := by
          rw [← Finset.sum_filter, show (Finset.univ.filter fun a : Fin Q ↦ a ∈ S) = S from
            by ext a; simp]
          simp [uniformFinPMF_apply, ENNReal.toReal_inv, div_eq_mul_inv]
        rw [hsumS]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hSM) (by positivity)
      · simp only [hr, ↓reduceIte]
        exact (sum_pmf_toReal_eq_one_noisy (K_rand (p_x r, e r))).le
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_univ_mem,
      (Finset.mem_powersetCard.mp hT).2]
  calc (∑ y : Fin N → Fin Q with n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ S},
        (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal)
      ≤ ∑ T ∈ F, ∑ y : Fin N → Fin Q with ∀ r ∈ T, y r ∈ S,
          (prodKernelPMF K_rand (fun r ↦ (p_x r, e r)) y).toReal := hunion
    _ ≤ ∑ _T ∈ F, ((M : ℝ) / Q) ^ n₃ := Finset.sum_le_sum hsingle
    _ = (E.card.choose n₃ : ℝ) * ((M : ℝ) / Q) ^ n₃ := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ E.card * ((M : ℝ) / Q) ^ n₃ := by
        gcongr; exact_mod_cast Nat.choose_le_two_pow E.card n₃
    _ ≤ (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃ := by gcongr; norm_num

private lemma sum_prodKernel_hitCount_any_le {Q M J N : ℕ} (hQ : 0 < Q)
    (C : OuterCodebook Q M J) (i : Fin J) (p_x : Fin N → Fin Q) (e : Fin N → Bool) (n₃ : ℕ) :
    (∑ y : Fin N → Fin Q with
        ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset},
      (prodKernelPMF
        (fun q : Fin Q × Bool ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1)
        (fun r ↦ (p_x r, e r)) y).toReal) ≤
      min (1 : ℝ) ((J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃) := by
  classical
  let K_rand : Fin Q × Bool → PMF (Fin Q) :=
    fun q ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1
  let P_y := prodKernelPMF K_rand (fun r ↦ (p_x r, e r))
  let Jne : Finset (Fin J) := Finset.univ.filter fun j ↦ j ≠ i
  refine le_min ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      ENNReal.toReal_nonneg).trans_eq (sum_pmf_toReal_eq_one_noisy P_y)) ?_
  have hJne_card : (Jne.card : ℝ) ≤ J := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  calc (∑ y : Fin N → Fin Q with
          ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset},
        (P_y y).toReal)
      ≤ ∑ j ∈ Jne, ∑ y : Fin N → Fin Q with
          n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset}, (P_y y).toReal :=
        sum_filter_le_sum_of_imp Jne _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) fun y ⟨j, hji, hj⟩ _ ↦
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, hj⟩
    _ ≤ ∑ _j ∈ Jne, (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃ :=
        Finset.sum_le_sum fun j _ ↦ sum_prodKernel_hitCount_single_le hQ p_x e
          (C j).1.toFinset ((C j).1.toFinset_card_le.trans_eq (C j).2) n₃
    _ = (Jne.card : ℝ) * ((2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃ := by
        have h : (Jne.card : ℝ) * ((2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃) ≤
            (J : ℝ) * ((2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃) := by gcongr
        linarith only [h]

private lemma condErrProb_random_le_param {Q M J N : ℕ}
    (hM : 0 < M) (hQ : 0 < Q) (hJ : 1 ≤ J) (C : OuterCodebook Q M J) (hC : IsMultisetFree C)
    {K₁ : ℕ} (hKM : K₁ ≤ M)
    (hinter : ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K₁)
    (p : I) {q_err γ : ℝ} (hq_pos : 0 < q_err) (hq_le1 : q_err ≤ 1)
    (hMQ_q : (M : ℝ) / Q ≤ q_err) (hJq : (J : ℝ) * q_err ^ γ ≤ 1)
    (i : Fin J) :
    condErrProb hM (C i) (randomChannel Q hQ p)
        (detDecoder (maxMultiplicityOverlapDecoder (N := N) hJ C)) i ≤
      (2 : ℝ) ^ (M + 3 * N) *
        (max ((K₁ : ℝ) / M) (max (p : ℝ) q_err)) ^ ((N : ℝ) - γ) := by
  classical
  let d := maxMultiplicityOverlapDecoder (N := N) hJ C
  let base : ℝ := max ((K₁ : ℝ) / M) (max (p : ℝ) q_err)
  have hbase_pos : 0 < base := lt_max_of_lt_right (lt_max_of_lt_right hq_pos)
  have hbase_le1 : base ≤ 1 := max_le
    ((div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hKM)) (max_le p.2.2 hq_le1)
  have hK1_le_base : (K₁ : ℝ) / M ≤ base := le_max_left _ _
  have hp_le_base : (p : ℝ) ≤ base := (le_max_left _ _).trans (le_max_right _ _)
  have hq_le_base : q_err ≤ base := (le_max_right _ _).trans (le_max_right _ _)
  have hCi_nodup : (C i).1.Nodup := (isMultisetFree_iff C).mp hC i
  let P_cpl := randomCoupledLaw N (C i).1 (C i).2 hM hQ p
  have herr_eq : condErrProb hM (C i) (randomChannel Q hQ p) (detDecoder d) i =
      ∑ z : Fin N → Fin Q × Bool × Fin Q with d (fun r ↦ (z r).2.2) ≠ i,
        (P_cpl z).toReal := by
    rw [condErrProb_detDecoder_eq_sum_noisy, ← randomCoupledLaw_map_snd N (C i).1 (C i).2 hM hQ p]
    change ∑ y : Fin N → Fin Q with d y ≠ i, ((P_cpl.map fun z r ↦ (z r).2.2) y).toReal = _
    have hmap : ∀ y : Fin N → Fin Q,
        ((P_cpl.map fun z r ↦ (z r).2.2) y).toReal =
          ∑ z : Fin N → Fin Q × Bool × Fin Q with (fun r ↦ (z r).2.2) = y,
            (P_cpl z).toReal := fun y ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun z _ ↦ by
        split_ifs <;> simp [PMF.apply_ne_top], Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzy : y = fun r ↦ (z r).2.2
      · simp [hzy]
      · simp [hzy, Ne.symm hzy]
    simp_rw [hmap]
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl
    · intro y₁ _ y₂ _ hy
      exact Finset.disjoint_filter.mpr fun z _ h1 h2 ↦ hy (h1.symm.trans h2)
  let N₁ : (Fin N → Fin Q) → ℕ :=
    fun x ↦ ((C i).1.toFinset.powersetCard K₁).sup fun U ↦ #{r : Fin N | x r ∈ U}
  let N₂ : (Fin N → Bool) → ℕ := fun e ↦ #{r : Fin N | e r = true}
  let K_rand : Fin Q × Bool → PMF (Fin Q) :=
    fun q ↦ if q.2 then uniformFinPMF hQ else PMF.pure q.1
  let e_equiv : (Fin N → Fin Q) × (Fin N → Bool) × (Fin N → Fin Q) ≃
      (Fin N → Fin Q × Bool × Fin Q) :=
    { toFun := fun t r ↦ (t.1 r, t.2.1 r, t.2.2 r)
      invFun := fun z ↦ (fun r ↦ (z r).1, fun r ↦ (z r).2.1, fun r ↦ (z r).2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_le_decomp :
      (∑ z : Fin N → Fin Q × Bool × Fin Q with d (fun r ↦ (z r).2.2) ≠ i, (P_cpl z).toReal) ≤
        ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          ∑ z : Fin N → Fin Q × Bool × Fin Q with
            randTopKSampleCount K₁ (C i).1.toFinset z = n₁ ∧ randErrCount z = n₂ ∧
              ∃ j : Fin J, j ≠ i ∧ (N - n₁ - n₂) ≤ randHitCount z (C j).1.toFinset,
            (P_cpl z).toReal := by
    have h1 := sum_filter_le_sum_of_imp (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
      (fun z : Fin N → Fin Q × Bool × Fin Q ↦ d (fun r ↦ (z r).2.2) ≠ i)
      (fun nm z ↦ randTopKSampleCount K₁ (C i).1.toFinset z = nm.1 ∧ randErrCount z = nm.2 ∧
        ∃ j : Fin J, j ≠ i ∧ (N - nm.1 - nm.2) ≤ randHitCount z (C j).1.toFinset)
      (fun z ↦ (P_cpl z).toReal) (fun _ ↦ ENNReal.toReal_nonneg) fun z hdz hPz ↦ by
        have hsupp := randomCoupledLaw_support_mem N (C i).1 (C i).2 hM hQ p
          (fun h0 ↦ hPz (by rw [h0, ENNReal.toReal_zero]))
        obtain ⟨j, hji, hNsum⟩ := random_decoding_failure_imp hJ hC hKM
          (fun j hji ↦ hinter i j hji.symm) (fun r ↦ (hsupp r).1) (fun r ↦ (hsupp r).2) hdz
        exact ⟨(randTopKSampleCount K₁ (C i).1.toFinset z, randErrCount z),
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (randTopKSampleCount_le _ _ _)),
              Finset.mem_range.mpr (Nat.lt_succ_of_le (randErrCount_le _))⟩,
          rfl, rfl, j, hji, by omega⟩
    exact h1.trans_eq (Finset.sum_product _ _ _)
  have hterm_le : ∀ n₁ ∈ Finset.range (N + 1), ∀ n₂ ∈ Finset.range (N + 1),
      (∑ z : Fin N → Fin Q × Bool × Fin Q with
          randTopKSampleCount K₁ (C i).1.toFinset z = n₁ ∧ randErrCount z = n₂ ∧
            ∃ j : Fin J, j ≠ i ∧ (N - n₁ - n₂) ≤ randHitCount z (C j).1.toFinset,
          (P_cpl z).toReal) ≤
        (2 : ℝ) ^ M * (2 : ℝ) ^ N * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
          base ^ ((N : ℝ) - γ) := fun n₁ _ n₂ _ ↦ by
    let n₃ := N - n₁ - n₂
    let B : ℝ := min (1 : ℝ) ((J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃)
    have hB_nn : 0 ≤ B := le_min zero_le_one (by positivity)
    have hpair_le :
        (∑ z : Fin N → Fin Q × Bool × Fin Q with
            randTopKSampleCount K₁ (C i).1.toFinset z = n₁ ∧ randErrCount z = n₂ ∧
              ∃ j : Fin J, j ≠ i ∧ n₃ ≤ randHitCount z (C j).1.toFinset,
            (P_cpl z).toReal) ≤
          B * (∑ x : Fin N → Fin Q with N₁ x = n₁,
              (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal) *
            (∑ e : Fin N → Bool with N₂ e = n₂, (bernoulliErrorsPMF N p e).toReal) := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv e_equiv
        (fun t ↦ if N₁ t.1 = n₁ ∧ N₂ t.2.1 = n₂ ∧
            ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | t.2.1 r = true ∧ t.2.2 r ∈ (C j).1.toFinset}
          then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) t.1).toReal *
            (bernoulliErrorsPMF N p t.2.1).toReal *
            (prodKernelPMF K_rand (fun r ↦ (t.1 r, t.2.1 r)) t.2.2).toReal else 0)
        _ (fun ⟨x, e, y⟩ ↦ by
          change (if N₁ x = n₁ ∧ N₂ e = n₂ ∧
              ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset}
            then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal *
              (bernoulliErrorsPMF N p e).toReal *
              (prodKernelPMF K_rand (fun r ↦ (x r, e r)) y).toReal else 0) = _
          rw [← randomCoupledLaw_triple_apply N (C i).1 (C i).2 hM hQ p x e y]; rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsplit_xy : ∀ (x : Fin N → Fin Q) (e : Fin N → Bool),
          (∑ y : Fin N → Fin Q,
            if N₁ x = n₁ ∧ N₂ e = n₂ ∧
                ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset}
              then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal *
                (bernoulliErrorsPMF N p e).toReal *
                (prodKernelPMF K_rand (fun r ↦ (x r, e r)) y).toReal else 0) ≤
            (if N₁ x = n₁ then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal else 0) *
              (if N₂ e = n₂ then (bernoulliErrorsPMF N p e).toReal else 0) * B := fun x e ↦ by
        by_cases hx : N₁ x = n₁ <;> by_cases he : N₂ e = n₂
        · have h1 : (∑ y : Fin N → Fin Q,
              if N₁ x = n₁ ∧ N₂ e = n₂ ∧
                  ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset}
                then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal *
                  (bernoulliErrorsPMF N p e).toReal *
                  (prodKernelPMF K_rand (fun r ↦ (x r, e r)) y).toReal else 0) =
              (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal *
                (bernoulliErrorsPMF N p e).toReal *
                ∑ y : Fin N → Fin Q with
                  ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset},
                  (prodKernelPMF K_rand (fun r ↦ (x r, e r)) y).toReal := by
            simp only [hx, he, true_and, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
          rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
            ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
          exact mul_le_mul_of_nonneg_left (sum_prodKernel_hitCount_any_le hQ C i x e n₃)
            (by positivity)
        · simp [hx, he]
        · simp [hx, he]
        · simp [hx, he]
      calc (∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool, ∑ y : Fin N → Fin Q,
            if N₁ x = n₁ ∧ N₂ e = n₂ ∧
                ∃ j : Fin J, j ≠ i ∧ n₃ ≤ #{r : Fin N | e r = true ∧ y r ∈ (C j).1.toFinset}
              then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal *
                (bernoulliErrorsPMF N p e).toReal *
                (prodKernelPMF K_rand (fun r ↦ (x r, e r)) y).toReal else 0)
          ≤ ∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool,
              (if N₁ x = n₁ then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal
                else 0) *
              (if N₂ e = n₂ then (bernoulliErrorsPMF N p e).toReal else 0) * B :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun e _ ↦ hsplit_xy x e
        _ = B * (∑ x : Fin N → Fin Q with N₁ x = n₁,
                (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal) *
              (∑ e : Fin N → Bool with N₂ e = n₂, (bernoulliErrorsPMF N p e).toReal) := by
            simp_rw [Finset.sum_filter]
            have hfact : ∀ x : Fin N → Fin Q,
                (∑ e : Fin N → Bool,
                  (if N₁ x = n₁ then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal
                    else 0) *
                  (if N₂ e = n₂ then (bernoulliErrorsPMF N p e).toReal else 0) * B) =
                (if N₁ x = n₁ then (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal
                  else 0) * B *
                  (∑ e : Fin N → Bool,
                    if N₂ e = n₂ then (bernoulliErrorsPMF N p e).toReal else 0) :=
              fun x ↦ by
                simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]; ring
            simp_rw [hfact, ← Finset.sum_mul]; ring
    have hfactor_le :
        B * ((K₁ : ℝ) / M) ^ n₁ * (p : ℝ) ^ n₂ ≤ (2 : ℝ) ^ N * base ^ ((N : ℝ) - γ) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
      have hK1_pow : ((K₁ : ℝ) / M) ^ n₁ ≤ base ^ (n₁ : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hK1_le_base n₁
      have hp_pow : (p : ℝ) ^ n₂ ≤ base ^ (n₂ : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hp0 hp_le_base n₂
      have hn123 : (N : ℝ) - γ ≤ (n₁ : ℝ) + n₂ + (n₃ : ℝ) - γ := by
        have hnat : N ≤ n₁ + n₂ + n₃ := by dsimp [n₃]; omega
        have hreal : (N : ℝ) ≤ (n₁ : ℝ) + n₂ + n₃ := by exact_mod_cast hnat
        linarith
      by_cases hcase : (n₃ : ℝ) ≤ γ
      · have hmin : B ≤ (2 : ℝ) ^ N := (min_le_left _ _).trans (one_le_pow₀ (by norm_num))
        have hbase_exp : base ^ ((n₁ : ℝ) + n₂) ≤ base ^ ((N : ℝ) - γ) :=
          Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 (by linarith)
        calc B * ((K₁ : ℝ) / M) ^ n₁ * (p : ℝ) ^ n₂
            ≤ (2 : ℝ) ^ N * base ^ (n₁ : ℝ) * base ^ (n₂ : ℝ) := by
              have hp_nn : 0 ≤ (p : ℝ) ^ n₂ := pow_nonneg hp0 n₂
              gcongr
          _ = (2 : ℝ) ^ N * base ^ ((n₁ : ℝ) + n₂) := by rw [mul_assoc, ← Real.rpow_add hbase_pos]
          _ ≤ (2 : ℝ) ^ N * base ^ ((N : ℝ) - γ) := by gcongr
      · push Not at hcase
        have hq_pow : ((M : ℝ) / Q) ^ n₃ ≤ q_err ^ (n₃ : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hMQ_q n₃
        have hmin : B ≤ (2 : ℝ) ^ N * base ^ ((n₃ : ℝ) - γ) := by
          refine (min_le_right _ _).trans ?_
          have h1 : (J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃ ≤
              (2 : ℝ) ^ N * ((J : ℝ) * q_err ^ γ) * q_err ^ ((n₃ : ℝ) - γ) := by
            calc (J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃
                ≤ (J : ℝ) * (2 : ℝ) ^ N * q_err ^ (n₃ : ℝ) := by gcongr
              _ = (2 : ℝ) ^ N * ((J : ℝ) * (q_err ^ γ * q_err ^ ((n₃ : ℝ) - γ))) := by
                    rw [← Real.rpow_add hq_pos, add_sub_cancel]; ring
              _ = (2 : ℝ) ^ N * ((J : ℝ) * q_err ^ γ) * q_err ^ ((n₃ : ℝ) - γ) := by ring
          have h2 : q_err ^ ((n₃ : ℝ) - γ) ≤ base ^ ((n₃ : ℝ) - γ) :=
            Real.rpow_le_rpow hq_pos.le hq_le_base (by linarith)
          calc (J : ℝ) * (2 : ℝ) ^ N * ((M : ℝ) / Q) ^ n₃
              ≤ (2 : ℝ) ^ N * ((J : ℝ) * q_err ^ γ) * q_err ^ ((n₃ : ℝ) - γ) := h1
            _ ≤ (2 : ℝ) ^ N * 1 * base ^ ((n₃ : ℝ) - γ) := by gcongr
            _ = (2 : ℝ) ^ N * base ^ ((n₃ : ℝ) - γ) := by ring
        have hbase_exp : base ^ ((n₁ : ℝ) + n₂ + ((n₃ : ℝ) - γ)) ≤ base ^ ((N : ℝ) - γ) :=
          Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 (by linarith)
        calc B * ((K₁ : ℝ) / M) ^ n₁ * (p : ℝ) ^ n₂
            ≤ ((2 : ℝ) ^ N * base ^ ((n₃ : ℝ) - γ)) * base ^ (n₁ : ℝ) * base ^ (n₂ : ℝ) := by
              have hp_nn : 0 ≤ (p : ℝ) ^ n₂ := pow_nonneg hp0 n₂
              gcongr
          _ = (2 : ℝ) ^ N * base ^ ((n₁ : ℝ) + n₂ + ((n₃ : ℝ) - γ)) := by
              have hadd : base ^ ((n₁ : ℝ) + n₂ + ((n₃ : ℝ) - γ)) =
                  base ^ (n₁ : ℝ) * base ^ (n₂ : ℝ) * base ^ ((n₃ : ℝ) - γ) := by
                rw [Real.rpow_add hbase_pos, Real.rpow_add hbase_pos]
              rw [hadd]; ring
          _ ≤ (2 : ℝ) ^ N * base ^ ((N : ℝ) - γ) := by gcongr
    have hsum_x : (∑ x : Fin N → Fin Q with N₁ x = n₁,
        (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal) ≤
        (2 : ℝ) ^ M * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.ge)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans
        (sum_sampleLaw_topK_ge_le hM (C i) hCi_nodup hKM n₁)
    have hsum_e : (∑ e : Fin N → Bool with N₂ e = n₂, (bernoulliErrorsPMF N p e).toReal) ≤
        (N.choose n₂ : ℝ) * (p : ℝ) ^ n₂ := sum_bernoulliErrors_errCount_eq_le N n₂ p
    calc (∑ z : Fin N → Fin Q × Bool × Fin Q with
            randTopKSampleCount K₁ (C i).1.toFinset z = n₁ ∧ randErrCount z = n₂ ∧
              ∃ j : Fin J, j ≠ i ∧ n₃ ≤ randHitCount z (C j).1.toFinset, (P_cpl z).toReal)
        ≤ B * (∑ x : Fin N → Fin Q with N₁ x = n₁,
              (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal) *
            (∑ e : Fin N → Bool with N₂ e = n₂, (bernoulliErrorsPMF N p e).toReal) := hpair_le
      _ ≤ B * ((2 : ℝ) ^ M * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁) *
            ((N.choose n₂ : ℝ) * (p : ℝ) ^ n₂) := by
          have hxn : 0 ≤ ∑ x : Fin N → Fin Q with N₁ x = n₁,
              (sampleLaw N (singleSamplePMF (C i).1 (C i).2 hM) x).toReal :=
            Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          have hen : 0 ≤ ∑ e : Fin N → Bool with N₂ e = n₂, (bernoulliErrorsPMF N p e).toReal :=
            Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          gcongr
      _ = (2 : ℝ) ^ M * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
            (B * ((K₁ : ℝ) / M) ^ n₁ * (p : ℝ) ^ n₂) := by ring
      _ ≤ (2 : ℝ) ^ M * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
            ((2 : ℝ) ^ N * base ^ ((N : ℝ) - γ)) := by gcongr
      _ = (2 : ℝ) ^ M * (2 : ℝ) ^ N * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
            base ^ ((N : ℝ) - γ) := by ring
  have hsum_choose : ∑ n ∈ Finset.range (N + 1), (N.choose n : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  calc condErrProb hM (C i) (randomChannel Q hQ p) (detDecoder d) i
      = ∑ z : Fin N → Fin Q × Bool × Fin Q with d (fun r ↦ (z r).2.2) ≠ i, (P_cpl z).toReal :=
        herr_eq
    _ ≤ ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          (2 : ℝ) ^ M * (2 : ℝ) ^ N * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
            base ^ ((N : ℝ) - γ) :=
        hsum_le_decomp.trans (Finset.sum_le_sum fun n₁ hn₁ ↦
          Finset.sum_le_sum fun n₂ hn₂ ↦ hterm_le n₁ hn₁ n₂ hn₂)
    _ = (2 : ℝ) ^ M * (2 : ℝ) ^ N * base ^ ((N : ℝ) - γ) *
          (∑ n₁ ∈ Finset.range (N + 1), (N.choose n₁ : ℝ)) *
          (∑ n₂ ∈ Finset.range (N + 1), (N.choose n₂ : ℝ)) := by
        have hfact : ∀ n₁ : ℕ,
            (∑ n₂ ∈ Finset.range (N + 1),
              (2 : ℝ) ^ M * (2 : ℝ) ^ N * (N.choose n₁ : ℝ) * (N.choose n₂ : ℝ) *
                base ^ ((N : ℝ) - γ)) =
            (N.choose n₁ : ℝ) * ((2 : ℝ) ^ M * (2 : ℝ) ^ N * base ^ ((N : ℝ) - γ) *
                ∑ n₂ ∈ Finset.range (N + 1), (N.choose n₂ : ℝ)) := fun n₁ ↦ by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
        simp_rw [hfact, ← Finset.sum_mul]; ring
    _ = (2 : ℝ) ^ (M + 3 * N) * base ^ ((N : ℝ) - γ) := by
        rw [hsum_choose, pow_add, show (2 : ℝ) ^ (3 * N) = (2 : ℝ) ^ N * (2 : ℝ) ^ N * (2 : ℝ) ^ N
          by rw [← pow_add, ← pow_add]; ring_nf]
        ring

/-- For `2 ≤ M` and `1 < α`, `(M : ℝ) ^ α ≤ Q` implies `M ≤ Q`. -/
theorem le_of_rpow_le_nat {M Q : ℕ} {α : ℝ} (hM : 2 ≤ M) (hα : 1 < α)
    (hQ : (M : ℝ) ^ α ≤ Q) : M ≤ Q := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hpow : (M : ℝ) ≤ (M : ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 hα.le
  exact_mod_cast hpow.trans hQ

/-- General non-asymptotic achievability bound under the random sequencing error model (holding for
all `N : ℕ`, with prefactor `2 ^ (M + 3 * N)` in place of `N ^ 3 * 2 ^ (M + 3 * N)`). -/
theorem optRandomErrProbNoMultiset_le_random_bound_general {Q M J N : ℕ} {α : ℝ}
    (hα : 1 < α) (hM : 2 ≤ M) (hQ : (M : ℝ) ^ α ≤ Q) (hJ : 1 ≤ J) (p : I) :
    optRandomErrProbNoMultiset Q M J N (by omega)
        (lt_of_lt_of_le (by omega) (le_of_rpow_le_nat hM hα hQ)) p ≤
      (2 : ℝ) ^ (M + 3 * N) *
        (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
          ((N : ℝ) - Real.log J / ((α - 1) * Real.log M)) := by
  have hMpos : 0 < M := by omega
  have hMQ : M ≤ Q := le_of_rpow_le_nat hM hα hQ
  have hQpos : 0 < Q := lt_of_lt_of_le hMpos hMQ
  obtain ⟨C, hC_free, hC_inter⟩ := exists_codebook_separationK1 hMQ J
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let q_err : ℝ := (M : ℝ) ^ (1 - α)
  let γ : ℝ := Real.log J / ((α - 1) * Real.log M)
  have hq_pos : 0 < q_err := Real.rpow_pos_of_pos hMreal _
  have hq_le1 : q_err ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hMQ_q : (M : ℝ) / Q ≤ q_err := by
    have h1 : (M : ℝ) / Q ≤ (M : ℝ) / (M : ℝ) ^ α :=
      div_le_div_of_nonneg_left hMreal.le (Real.rpow_pos_of_pos hMreal α) hQ
    refine h1.trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_sub hMreal]
  have hJq : (J : ℝ) * q_err ^ γ ≤ 1 := by
    have hpow : q_err ^ γ = (J : ℝ)⁻¹ := by
      dsimp only [q_err, γ]
      rw [← Real.rpow_mul hMreal.le, Real.rpow_def_of_pos hMreal]
      have hexp : Real.log M * ((1 - α) * (Real.log J / ((α - 1) * Real.log M))) = -Real.log J := by
        field_simp [hα1.ne', hlogM.ne']; ring
      rw [hexp, Real.exp_neg, Real.exp_log (by exact_mod_cast hJ)]
    rw [hpow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  let d := maxMultiplicityOverlapDecoder (N := N) hJ C
  have hcond : ∀ i : Fin J, condErrProb hMpos (C i) (randomChannel Q hQpos p) (detDecoder d) i ≤
      (2 : ℝ) ^ (M + 3 * N) *
        (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) q_err)) ^ ((N : ℝ) - γ) :=
    condErrProb_random_le_param hMpos hQpos hJ C hC_free (separationK1_le_card hMQ J)
      hC_inter p hq_pos hq_le1 hMQ_q hJq
  have havg : avgErrProb hMpos C (randomChannel Q hQpos p) (detDecoder d) ≤
      (2 : ℝ) ^ (M + 3 * N) *
        (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) q_err)) ^ ((N : ℝ) - γ) := by
    rw [avgErrProb_def]
    have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    have hsum : ∑ i : Fin J, condErrProb hMpos (C i) (randomChannel Q hQpos p) (detDecoder d) i ≤
        (J : ℝ) * ((2 : ℝ) ^ (M + 3 * N) *
          (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) q_err)) ^ ((N : ℝ) - γ)) :=
      (Finset.sum_le_sum fun i _ ↦ hcond i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hJpos.ne'])
  rw [optRandomErrProbNoMultiset_def]
  exact (optErrProbNoMultiset_le_avgErrProb hMpos (randomChannel Q hQpos p) hC_free
    (detDecoder d)).trans havg

/-- Achievability bound `eq:random_model_achievability` (`main.tex:805`): for `1 ≤ N`, `2 ≤ M`,
`1 < α`, `(M : ℝ) ^ α ≤ Q`, `1 ≤ J`, and `p : unitInterval`,
`optRandomErrProbNoMultiset Q M J N ... p ≤`
`N ^ 3 * 2 ^ (M + 3 * N) * max (K₁ / M, p, M ^ (1 - α)) ^ (N - log J / ((α - 1) * log M))`. -/
theorem optRandomErrProbNoMultiset_le_random_bound {Q M J N : ℕ} {α : ℝ}
    (hα : 1 < α) (hM : 2 ≤ M) (hQ : (M : ℝ) ^ α ≤ Q) (hJ : 1 ≤ J) (hN : 1 ≤ N) (p : I) :
    optRandomErrProbNoMultiset Q M J N (by omega)
        (lt_of_lt_of_le (by omega) (le_of_rpow_le_nat hM hα hQ)) p ≤
      (N : ℝ) ^ 3 * (2 : ℝ) ^ (M + 3 * N) *
        (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
          ((N : ℝ) - Real.log J / ((α - 1) * Real.log M)) := by
  have hgen := optRandomErrProbNoMultiset_le_random_bound_general (N := N) hα hM hQ hJ p
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
  have hterm_nn : 0 ≤ (2 : ℝ) ^ (M + 3 * N) *
      (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
        ((N : ℝ) - Real.log J / ((α - 1) * Real.log M)) := by positivity
  calc optRandomErrProbNoMultiset Q M J N _ _ p
      ≤ 1 * ((2 : ℝ) ^ (M + 3 * N) *
          (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
            ((N : ℝ) - Real.log J / ((α - 1) * Real.log M))) := by linarith
    _ ≤ (N : ℝ) ^ 3 * ((2 : ℝ) ^ (M + 3 * N) *
          (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
            ((N : ℝ) - Real.log J / ((α - 1) * Real.log M))) :=
        mul_le_mul_of_nonneg_right hN3 hterm_nn
    _ = _ := by ring

end Achievability

/-! ### 4. Zero-Read Boundary Counterexample (Erratum 3) -/

section Erratum3

private lemma avgErrProb_zero_reads_eq {β : Type*} [Fintype β] {Q M J : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin 0 → β) → PMF (Fin J)) :
    avgErrProb hM C T dec = 1 - (J : ℝ)⁻¹ := by
  have hlaw : ∀ A : OuterCodeword Q M, outputLaw 0 A.1 A.2 hM T = PMF.pure Fin.elim0 := fun A ↦ by
    ext y
    have hy : y = Fin.elim0 := Subsingleton.elim y Fin.elim0
    subst hy
    rw [outputLaw_def, sampleLaw_apply, PMF.pure_apply]; simp
  rw [avgErrProb_def]
  have hsum : ∑ m : Fin J, condErrProb hM (C m) T dec m = (J : ℝ) - 1 := by
    have hterm : ∀ m : Fin J, condErrProb hM (C m) T dec m = 1 - (dec Fin.elim0 m).toReal :=
      fun m ↦ by rw [condErrProb_def, hlaw (C m), PMF.pure_bind]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_pmf_toReal_eq_one_noisy]
  rw [hsum, mul_sub]
  simp [(Nat.cast_pos.mpr hJ : (0 : ℝ) < J).ne']

/-- When `N = 0` reads are observed (`0 < Q, 0 < M, 0 < J`), every codebook and decoder achieves
exact average error probability `1 - (J : ℝ)⁻¹`. -/
theorem optErrProb_zero_reads {β : Type*} [Fintype β] {Q M J : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) :
    optErrProb Q M J 0 hM T = 1 - (J : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · let C₀ : OuterCodebook Q M J := fun _ ↦
      ⟨Multiset.replicate M ⟨0, hQ⟩, Multiset.card_replicate M _⟩
    exact (optErrProb_le_avgErrProb hM T C₀ (fun _ ↦ PMF.pure ⟨0, hJ⟩)).trans_eq
      (avgErrProb_zero_reads_eq hM hJ C₀ T _)
  · rw [le_optErrProb_iff hQ hM hJ T]
    intro C dec; exact (avgErrProb_zero_reads_eq hM hJ C T dec).ge

/-- Multiset-free companion to `optErrProb_zero_reads` for `M ≤ Q`. -/
theorem optErrProbNoMultiset_zero_reads {β : Type*} [Fintype β] {Q M J : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (T : Fin Q → PMF β) :
    optErrProbNoMultiset Q M J 0 hM T = 1 - (J : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · let C₀ : OuterCodebook Q M J := fun _ ↦ ⟨Finset.univ.val.map (Fin.castLE hMQ), by simp⟩
    have hC₀ : IsMultisetFree C₀ := (isMultisetFree_iff _).mpr fun _ ↦
      (Multiset.nodup_map_iff_of_injective (Fin.castLE_injective hMQ)).mpr Finset.univ.nodup
    exact (optErrProbNoMultiset_le_avgErrProb hM T hC₀ (fun _ ↦ PMF.pure ⟨0, hJ⟩)).trans_eq
      (avgErrProb_zero_reads_eq hM hJ C₀ T _)
  · rw [le_optErrProbNoMultiset_iff hMQ hM hJ T]
    intro C dec _; exact (avgErrProb_zero_reads_eq hM hJ C T dec).ge

/-- Exact optimal random-model error probability at `N = 0` reads. -/
theorem optRandomErrProb_zero_reads {Q M J : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optRandomErrProb Q M J 0 hM hQ p = 1 - (J : ℝ)⁻¹ := by
  rw [optRandomErrProb_def]; exact optErrProb_zero_reads hQ hM hJ (randomChannel Q hQ p)

/-- Exact optimal multiset-free random-model error probability at `N = 0` reads. -/
theorem optRandomErrProbNoMultiset_zero_reads {Q M J : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 0 < J) (p : I) :
    optRandomErrProbNoMultiset Q M J 0 hM (lt_of_lt_of_le hM hMQ) p = 1 - (J : ℝ)⁻¹ := by
  rw [optRandomErrProbNoMultiset_def]
  exact optErrProbNoMultiset_zero_reads hMQ hM hJ (randomChannel Q (lt_of_lt_of_le hM hMQ) p)

/-- **Erratum 3** (`eq:random_model_achievability`, `main.tex:805`): explicit counterexample at
`(Q, M, J, N) = (4, 2, 2, 0)`, `α = 2` (satisfying `2 ≤ M`, `1 < α`, `M ^ α ≤ Q`, `2 ≤ J`), for
every `p : unitInterval`: the paper's `N ^ 3 * 2 ^ (M + 3 * N) * ...` right-hand side vanishes at
`N = 0`, whereas `optRandomErrProb = optRandomErrProbNoMultiset = 1 / 2 > 0`. -/
theorem counterexample_random_N_zero (p : I) :
    (2 : ℕ) ≤ 2 ∧ (1 : ℝ) < 2 ∧ ((2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ (4 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧
      optRandomErrProb 4 2 2 0 (by decide) (by decide) p = 1 / 2 ∧
      optRandomErrProbNoMultiset 4 2 2 0 (by decide) (by decide) p = 1 / 2 ∧
      ((0 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (2 + 3 * 0) *
          (max ((separationK1 4 2 2 : ℝ) / 2) (max (p : ℝ) ((2 : ℝ) ^ (1 - (2 : ℝ))))) ^
            ((0 : ℝ) - Real.log 2 / ((2 - 1) * Real.log 2)) <
        optRandomErrProbNoMultiset 4 2 2 0 (by decide) (by decide) p := by
  have hopt : optRandomErrProb 4 2 2 0 (by decide) (by decide) p = 1 / 2 := by
    rw [optRandomErrProb_zero_reads (by decide) (by decide) (by decide) p]; norm_num
  have hopt_nm : optRandomErrProbNoMultiset 4 2 2 0 (by decide) (by decide) p = 1 / 2 := by
    rw [optRandomErrProbNoMultiset_zero_reads (by decide) (by decide) (by decide) p]; norm_num
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl, hopt, hopt_nm, ?_⟩
  rw [hopt_nm]; norm_num

end Erratum3

/-! ### 5. Converse and Combined Non-Asymptotic Random-Model Bounds -/

section ConverseAndCombined

/-- Converse bound `eq:random_model_converse` (`main.tex:810`): for `0 < Q`, `0 < M`, `4 ≤ J`,
`N : ℕ`, and `p : unitInterval`,
`(1 / 4 : ℝ) * (max (p : ℝ) (K₂ / M)) ^ N ≤ optRandomErrProb Q M J N hM hQ p`. -/
theorem quarter_mul_max_p_div_pow_le_optRandomErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 Q M J : ℝ) / M)) ^ N ≤
      optRandomErrProb Q M J N hM hQ p :=
  (quarter_mul_max_p_div_pow_le_optErasureErrProb hQ hM hJ p).trans
    (optErasureErrProb_le_optRandomErrProb hQ hM (by omega) p)

/-- Multiset-free `K₃` converse for the random replacement model (`M ≤ Q`, `0 < M`, `4 ≤ J`). -/
theorem quarter_mul_max_p_k3_pow_le_optRandomErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK3 Q M J : ℝ) / M)) ^ N ≤
      optRandomErrProbNoMultiset Q M J N hM (lt_of_lt_of_le hM hMQ) p :=
  (quarter_mul_max_p_k3_pow_le_optErasureErrProbNoMultiset hMQ hM hJ p).trans
    (optErasureErrProbNoMultiset_le_optRandomErrProbNoMultiset hMQ hM (by omega) p)

/-- Combined non-asymptotic bounds under the random sequencing error model (`main.tex:802-813`) for
`1 < α`, `2 ≤ M`, `M ^ α ≤ Q`, `4 ≤ J`, `1 ≤ N`, and `p : unitInterval`. -/
theorem random_nonAsymp_bounds {Q M J N : ℕ} {α : ℝ}
    (hα : 1 < α) (hM : 2 ≤ M) (hQ : (M : ℝ) ^ α ≤ Q) (hJ : 4 ≤ J) (hN : 1 ≤ N) (p : I) :
    let hMpos : 0 < M := by omega
    let hMQ : M ≤ Q := le_of_rpow_le_nat hM hα hQ
    let hQpos : 0 < Q := lt_of_lt_of_le hMpos hMQ
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 Q M J : ℝ) / M)) ^ N ≤
        optRandomErrProb Q M J N hMpos hQpos p ∧
      optRandomErrProb Q M J N hMpos hQpos p ≤
        optRandomErrProbNoMultiset Q M J N hMpos hQpos p ∧
      optRandomErrProbNoMultiset Q M J N hMpos hQpos p ≤
        (N : ℝ) ^ 3 * (2 : ℝ) ^ (M + 3 * N) *
          (max ((separationK1 Q M J : ℝ) / M) (max (p : ℝ) ((M : ℝ) ^ (1 - α)))) ^
            ((N : ℝ) - Real.log J / ((α - 1) * Real.log M)) := by
  intro hMpos hMQ hQpos
  refine ⟨quarter_mul_max_p_div_pow_le_optRandomErrProb hQpos hMpos hJ p, ?_,
    optRandomErrProbNoMultiset_le_random_bound hα hM hQ (by omega) hN p⟩
  rw [optRandomErrProb_def, optRandomErrProbNoMultiset_def]
  exact optErrProb_le_optErrProbNoMultiset hMQ hMpos (by omega) (randomChannel Q hQpos p)

/-- Non-vacuity witness showing that the hypotheses of `random_nonAsymp_bounds` are jointly
satisfiable on `(Q, M, J, N) = (4, 2, 4, 1)` with `α = 2` and `p = 1 / 2`. -/
theorem witness_random_nonAsymp_bounds :
    let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 4 2 4 : ℝ) / 2)) ^ 1 ≤
        optRandomErrProb 4 2 4 1 (by decide) (by decide) p ∧
      optRandomErrProb 4 2 4 1 (by decide) (by decide) p ≤
        optRandomErrProbNoMultiset 4 2 4 1 (by decide) (by decide) p ∧
      optRandomErrProbNoMultiset 4 2 4 1 (by decide) (by decide) p ≤
        (1 : ℝ) ^ 3 * (2 : ℝ) ^ (2 + 3 * 1) *
          (max ((separationK1 4 2 4 : ℝ) / 2) (max (p : ℝ) ((2 : ℝ) ^ (1 - (2 : ℝ))))) ^
            ((1 : ℝ) - Real.log 4 / ((2 - 1) * Real.log 2)) := by
  intro p
  simpa using random_nonAsymp_bounds (Q := 4) (M := 2) (J := 4) (N := 1) (α := 2)
    (by norm_num) (by decide) (by norm_num) (by decide) (by decide) p

end ConverseAndCombined

/-! ### 6. Asymptotic Error Exponent (`cor:rand_exponent`) -/

section RandomExponent

/-- Whenever `M ≤ Q` and `4 ≤ J`, `separationK2 Q M J ≤ separationK1 Q M J`. -/
theorem separationK2_le_separationK1 {Q M J : ℕ} (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) :
    separationK2 Q M J ≤ separationK1 Q M J := by
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  obtain ⟨C, _, hC_inter⟩ := exists_codebook_separationK1 hMQ J
  let C' : OuterCodebook Q M (J / 2) := fun i ↦ C ⟨i.1, by omega⟩
  obtain ⟨i, j, hij, hge⟩ := exists_pair_ge_separationK2 hQ hJ C'
  have hij' : (⟨i.1, by omega⟩ : Fin J) ≠ ⟨j.1, by omega⟩ := fun h ↦
    hij (Fin.ext (by simpa using congrArg Fin.val h))
  exact hge.trans (hC_inter _ _ hij')

private lemma random_scaling_bounds {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0)) :
    let δ : ℝ := min ((α - 1) / 2) (c / 2)
    let α' : ℝ := α - δ
    1 < α' ∧
      (∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ 1 ≤ Q M ∧ M ≤ Q M ∧ 4 ≤ J M ∧ 1 ≤ N M ∧
        (M : ℝ) ^ α' ≤ Q M ∧
        (M : ℝ) ^ (1 - α') ≤ (separationK1 (Q M) M (J M) : ℝ) / M ∧
        1 < Real.log (J M)) := by
  intro δ α'
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_α : δ ≤ (α - 1) / 2 := min_le_left _ _
  have hδ_le_c : δ ≤ c / 2 := min_le_right _ _
  have hα' : 1 < α' := by dsimp [α']; linarith
  have hα'_lt : α' < α := by dsimp [α']; linarith
  have hN_atTop : Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hN (tendsto_natCast_atTop_atTop.const_mul_atTop hcN)
  have hQ_rpow : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ α' ≤ (Q M : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hQ.eventually (Ioi_mem_nhds hα'_lt)] with M hM2 hQM
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt : α' * Real.log M < Real.log (Q M) := (lt_div_iff₀ hlogM_pos).mp hQM
    have hQpos : (0 : ℝ) < Q M := by
      by_contra h0
      have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [hQ0, Nat.cast_zero, Real.log_zero] at hlt; nlinarith
    rw [← Real.exp_log hQpos, Real.rpow_def_of_pos hMpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMQ_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ M ≤ Q M := by
    filter_upwards [eventually_ge_atTop 2, hQ_rpow] with M hM2 hpow
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hMp : (M : ℝ) ≤ (M : ℝ) ^ α' := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1R hα'.le
    have hMQ : M ≤ Q M := by exact_mod_cast hMp.trans hpow
    exact ⟨by omega, hMQ⟩
  have hJ_pos_ev : ∀ᶠ M : ℕ in atTop, 4 ≤ J M ∧ 1 < Real.log (J M) := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_hi.eventually_ge_atTop (Real.log 4 / Real.log 2 + 1)] with M hM2 hJM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlog_le : Real.log 4 ≤ (Real.log 4 / Real.log 2) * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
        (Real.log_nonneg (by norm_num))
    have hlog4 : Real.log 4 < Real.log (J M) := by nlinarith [(le_div_iff₀ hlogM_pos).mp hJM]
    have h4 : 4 ≤ J M := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos (J M) with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero] at hlog4
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      · exact absurd (Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < J M)
          (by exact_mod_cast (by omega : J M ≤ 4))) (not_le.mpr hlog4)
    have hexp1_lt4 : Real.exp 1 < 4 := by
      have hneg : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
      have hpos : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
          rw [← Real.exp_add]; ring_nf; simp
        nlinarith [Real.exp_pos (1 / 3 : ℝ)]
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [pow_le_pow_left₀ (Real.exp_pos _).le hpos 3]
    exact ⟨h4, ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hexp1_lt4)).trans
      hlog4⟩
  have hQ₂ : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (1 : ℝ) * (M : ℝ) ^ (α + 1) := by
    filter_upwards [eventually_ge_atTop 2,
      hQ.eventually (Iio_mem_nhds (by linarith : α < α + 1))] with M hM2 hQM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    rcases Nat.eq_zero_or_pos (Q M) with h0 | hQpos
    · rw [h0, Nat.cast_zero, one_mul]; positivity
    · have hlt : Real.log (Q M) < (α + 1) * Real.log M := (div_lt_iff₀ hlogM_pos).mp hQM
      rw [one_mul, ← Real.exp_log (by exact_mod_cast hQpos : (0 : ℝ) < Q M),
        Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
  have hJ_ub₂ : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ 2 * (M : ℝ) ^ ((α + 1) * M) := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_sub.eventually (Iio_mem_nhds (by linarith : 0 < α + 1))] with M hM2 hJM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt := (div_lt_iff₀ (mul_pos (by positivity) hlogM_pos)).mp hJM
    rcases Nat.eq_zero_or_pos (J M) with h0 | hJpos
    · rw [h0, Nat.cast_zero]; positivity
    · have hle : (J M : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) := by
        rw [← Real.exp_log (by exact_mod_cast hJpos : (0 : ℝ) < J M),
          Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) by positivity]
  obtain ⟨C₂, hC₂, hK2_lb⟩ := eventually_mul_log_div_log_le_separationK2
    (by linarith : 1 < α + 1) le_rfl (hMQ_ev.mono fun _ h ↦ h.1) hQ₂ hJ_hi hJ_ub₂
  have hlog_rpow : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ) ^ (c - δ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by linarith : 0 < c - δ)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  refine ⟨hα', ?_⟩
  filter_upwards [eventually_ge_atTop 2, hMQ_ev, hJ_pos_ev, hN_atTop.eventually_ge_atTop 1,
    hQ_rpow, hJ_lo, hK2_lb, hlog_rpow.eventually_le_const hC₂]
    with M hM2 ⟨hQ1, hMQ⟩ ⟨hJ4, hlogJ1⟩ hN1 hQrpow hJlo hK2 hsmall
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
  have hlogJ_ge : (M : ℝ) ^ (2 - α + c) ≤ Real.log (J M) := by
    simpa using Real.log_le_log (Real.exp_pos _) hJlo
  have hpow_le_K1 : (M : ℝ) ^ (1 - α') ≤ (separationK1 (Q M) M (J M) : ℝ) / M := by
    have hlog_le : Real.log M ≤ C₂ * (M : ℝ) ^ (c - δ) := (div_le_iff₀ (by positivity)).mp hsmall
    have hexp : (M : ℝ) ^ (1 - α') * (M : ℝ) * (M : ℝ) ^ (c - δ) = (M : ℝ) ^ (2 - α + c) := by
      calc (M : ℝ) ^ (1 - α') * (M : ℝ) * (M : ℝ) ^ (c - δ)
          = (M : ℝ) ^ (1 - α') * (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (c - δ) := by rw [Real.rpow_one]
        _ = (M : ℝ) ^ ((1 - α') + 1 + (c - δ)) := by
            rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
        _ = (M : ℝ) ^ (2 - α + c) := by dsimp [α']; ring_nf
    have h1 : (M : ℝ) ^ (1 - α') * ((M : ℝ) * Real.log M) ≤ C₂ * (M : ℝ) ^ (2 - α + c) := by
      calc (M : ℝ) ^ (1 - α') * ((M : ℝ) * Real.log M)
          = (M : ℝ) ^ (1 - α') * (M : ℝ) * Real.log M := by ring
        _ ≤ (M : ℝ) ^ (1 - α') * (M : ℝ) * (C₂ * (M : ℝ) ^ (c - δ)) := by gcongr
        _ = C₂ * (M : ℝ) ^ (2 - α + c) := by rw [← hexp]; ring
    have h2 : (M : ℝ) ^ (1 - α') ≤ C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M)) := by
      rw [show C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M)) =
          C₂ * Real.log (J M) / ((M : ℝ) * Real.log M) by ring,
        le_div_iff₀ (mul_pos hMpos hlogM_pos)]
      exact h1.trans (mul_le_mul_of_nonneg_left hlogJ_ge hC₂.le)
    have h3 : C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M)) ≤
        (separationK2 (Q M) M (J M) : ℝ) / M := by
      rw [show C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M)) =
          (C₂ * (Real.log (J M) / Real.log M)) / M by ring]
      exact div_le_div_of_nonneg_right hK2 hMpos.le
    exact h2.trans (h3.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast separationK2_le_separationK1 hMQ (by omega) hJ4) hMpos.le))
  exact ⟨hM2, hQ1, hMQ, hJ4, by exact_mod_cast hN1, hQrpow, hpow_le_K1, hlogJ1⟩

private lemma tendsto_lowRate_random_core {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0))
    (P : (M : ℕ) → 0 < M → 0 < Q M → ℝ)
    (hP_lo : ∀ᶠ M : ℕ in atTop, ∀ (hM : 0 < M) (hQM : 0 < Q M),
      (1 / 4 : ℝ) * (max (p M : ℝ) ((separationK2 (Q M) M (J M) : ℝ) / M)) ^ (N M) ≤ P M hM hQM)
    (hP_hi : ∀ᶠ M : ℕ in atTop, ∀ (hM : 0 < M) (hQM : 0 < Q M),
      P M hM hQM ≤ optRandomErrProbNoMultiset (Q M) M (J M) (N M) hM hQM (p M)) :
    Tendsto (fun M : ℕ ↦
      if h : 0 < M ∧ 0 < Q M then
        Real.log (1 / P M h.1 h.2) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨hα', hbounds⟩ := random_scaling_bounds hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  let δ : ℝ := min ((α - 1) / 2) (c / 2)
  let α' : ℝ := α - δ
  let slack : ℕ → ℝ := fun M ↦ Real.log (J M) / ((α' - 1) * Real.log M)
  have hα'1 : 0 < α' - 1 := sub_pos.mpr hα'
  have hslack_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ slack M := by
    filter_upwards [hbounds] with M ⟨hM2, _, _, _, _, _, _, hlogJ1⟩
    exact div_nonneg (by linarith) (mul_pos hα'1 (Real.log_pos (by exact_mod_cast hM2))).le
  have hslack_div : Tendsto (fun M : ℕ ↦ slack M / (N M : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun M : ℕ ↦
        (1 / (cN * (α' - 1))) * (Real.log (J M) / ((M : ℝ) * Real.log M))) atTop (𝓝 0) := by
      simpa using hJ_sub.const_mul (1 / (cN * (α' - 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hbounds, hN, hslack_nn] with M ⟨hM2, _⟩ hNM hslack0
      have hMpos : (0 : ℝ) < M := by positivity
      have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
      exact div_nonneg hslack0 hNpos.le
    · filter_upwards [hbounds, hN] with M ⟨hM2, _, _, _, _, _, _, hlogJ1⟩ hNM
      have hMpos : (0 : ℝ) < M := by positivity
      have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have hM_div_N : (M : ℝ) / (N M : ℝ) ≤ 1 / cN := by rw [div_le_div_iff₀ hNpos hcN]; linarith
      have hJ_nn : 0 ≤ Real.log (J M) / ((α' - 1) * (M : ℝ) * Real.log M) := by positivity
      calc slack M / (N M : ℝ)
          = ((M : ℝ) / (N M : ℝ)) *
              ((1 / (α' - 1)) * (Real.log (J M) / ((M : ℝ) * Real.log M))) := by
            dsimp [slack]; field_simp [hMpos.ne', hNpos.ne', hα'1.ne', hlogM.ne']
        _ ≤ (1 / cN) * ((1 / (α' - 1)) * (Real.log (J M) / ((M : ℝ) * Real.log M))) := by gcongr
        _ = (1 / (cN * (α' - 1))) * (Real.log (J M) / ((M : ℝ) * Real.log M)) := by
            field_simp [hα'1.ne', hcN.ne', hMpos.ne', hlogM.ne']
  have hconv_lim : Tendsto (fun M : ℕ ↦
      Real.log (1 / (p M : ℝ)) / Real.log (1 / (p M : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have heff_inv : Tendsto (fun M : ℕ ↦ 1 / (p M : ℝ)) atTop atTop :=
      (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, hp_pos⟩)).congr'
        (Eventually.of_forall fun M ↦ (one_div _).symm)
    filter_upwards [(Real.tendsto_log_atTop.comp heff_inv).eventually_gt_atTop 0] with M hlogp
    exact (div_self hlogp.ne').symm
  let P' : (M : ℕ) → 0 < M → ℝ := fun M hM ↦ if hQM : 0 < Q M then P M hM hQM else 0
  have hsq : Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / P' M hM) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
    refine tendsto_lowRate_noisy_squeeze hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
      hp_pos hp_lim (C_pre := 2) (C_base := 8) (d_poly := 3) (by norm_num) (by norm_num)
      hslack_nn hslack_div hp_pos hconv_lim hp_pos hconv_lim P' ?_ ?_
    · filter_upwards [hbounds, hP_lo] with M ⟨_, hQ1, _, _, _, _, _, _⟩ hPloM hM
      have hQM : 0 < Q M := by omega
      dsimp only [P']; rw [dite_eq_left hQM]; exact hPloM hM hQM
    · filter_upwards [hbounds, hP_hi, hslack_div.eventually (Iio_mem_nhds one_pos)]
        with M ⟨hM2, hQ1, _, hJ4, hN1, hQrpow, hpow_le_K1, _⟩ hPhiM hslack_lt1 hM
      have hQM : 0 < Q M := by omega
      dsimp only [P']; rw [dite_eq_left hQM]
      have h1 := (hPhiM hM hQM).trans
        (optRandomErrProbNoMultiset_le_random_bound hα' hM2 hQrpow (by omega) hN1 (p M))
      have hbase_le :
          max ((separationK1 (Q M) M (J M) : ℝ) / M) (max (p M : ℝ) ((M : ℝ) ^ (1 - α'))) ≤
            max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M) :=
        max_le (le_max_right _ _) (max_le (le_max_left _ _) (hpow_le_K1.trans (le_max_right _ _)))
      have hexp_nn : 0 ≤ (N M : ℝ) - slack M := by
        have hlt := (div_lt_one (Nat.cast_pos.mpr hN1 : (0 : ℝ) < N M)).mp hslack_lt1
        linarith
      have hrpow_le := Real.rpow_le_rpow (by positivity) hbase_le hexp_nn
      have h2pow : (2 : ℝ) ^ (M + 3 * N M) = (2 : ℝ) ^ M * (8 : ℝ) ^ (N M) := by
        rw [pow_add, pow_mul]; norm_num
      calc P M hM hQM
          ≤ (N M : ℝ) ^ 3 * (2 : ℝ) ^ (M + 3 * N M) *
              (max ((separationK1 (Q M) M (J M) : ℝ) / M)
                (max (p M : ℝ) ((M : ℝ) ^ (1 - α')))) ^ ((N M : ℝ) - slack M) := h1
        _ ≤ (N M : ℝ) ^ 3 * (2 : ℝ) ^ (M + 3 * N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^
                ((N M : ℝ) - slack M) := by gcongr
        _ = (N M : ℝ) ^ 3 * (2 : ℝ) ^ M * (8 : ℝ) ^ (N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^
                ((N M : ℝ) - slack M) := by rw [h2pow]; ring
  refine hsq.congr' ?_
  filter_upwards [hbounds] with M ⟨_, hQ1, _, _, _, _, _, _⟩
  have hQM : 0 < Q M := by omega
  by_cases hM : 0 < M
  · simp [hM, hQM, P']
  · simp [hM]

/-- Corollary `cor:rand_exponent` (`main.tex:892-936`) for general outer codes: under
`1 < α`, `0 < c`, `0 < cN` with `cN * M ≤ N M` eventually, `log (Q M) / log M → α`,
`exp (M ^ (2 - α + c)) ≤ J M` eventually, `log (J M) / log M → ∞`,
`log (J M) / (M * log M) → 0`, and `p M → 0` (`0 < p M` eventually), the normalized
random-model error exponent against `N M * log (min (1 / p M) (M * log M / log (J M)))`
converges to `1`. -/
theorem tendsto_lowRate_random_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if h : 0 < M ∧ 0 < Q M then
        Real.log (1 / optRandomErrProb (Q M) M (J M) (N M) h.1 h.2 (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨_, hbounds⟩ := random_scaling_bounds hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  refine tendsto_lowRate_random_core hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub hp_pos hp_lim
    (fun M hM hQM ↦ optRandomErrProb (Q M) M (J M) (N M) hM hQM (p M)) ?_ ?_
  · filter_upwards [hbounds] with M ⟨_, _, _, hJ4, _, _, _, _⟩ hM hQM
    exact quarter_mul_max_p_div_pow_le_optRandomErrProb hQM hM hJ4 (p M)
  · filter_upwards [hbounds] with M ⟨_, _, hMQ, hJ4, _, _, _, _⟩ hM hQM
    rw [optRandomErrProb_def, optRandomErrProbNoMultiset_def]
    exact optErrProb_le_optErrProbNoMultiset hMQ hM (by omega) (randomChannel (Q M) hQM (p M))

/-- Multiset-free companion to Corollary `cor:rand_exponent` (`main.tex:892-936`). -/
theorem tendsto_lowRate_randomNoMultiset_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if h : 0 < M ∧ 0 < Q M then
        Real.log (1 / optRandomErrProbNoMultiset (Q M) M (J M) (N M) h.1 h.2 (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨_, hbounds⟩ := random_scaling_bounds hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  refine tendsto_lowRate_random_core hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub hp_pos hp_lim
    (fun M hM hQM ↦ optRandomErrProbNoMultiset (Q M) M (J M) (N M) hM hQM (p M)) ?_ ?_
  · filter_upwards [hbounds] with M ⟨_, _, hMQ, hJ4, _, _, _, _⟩ hM hQM
    refine (quarter_mul_max_p_div_pow_le_optRandomErrProb hQM hM hJ4 (p M)).trans ?_
    rw [optRandomErrProb_def, optRandomErrProbNoMultiset_def]
    exact optErrProb_le_optErrProbNoMultiset hMQ hM (by omega) (randomChannel (Q M) hQM (p M))
  · exact Eventually.of_forall fun _ _ _ ↦ le_rfl

end RandomExponent

end Papers.arxiv_2409_01223
