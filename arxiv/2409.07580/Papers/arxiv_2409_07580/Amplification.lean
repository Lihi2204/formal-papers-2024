module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.PRCDefs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Key PRC Amplification (`lem: amplify_public`)

This module formalizes Lemma 2.18 (`lem: amplify_public`, `prelims.tex:164-208`) of Ghentiyala
and Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`), amplifying any
zero-bit public-key scheme with inverse-polynomial hypergeometric advantage into a
`(1 - negl, 1 - negl, γ)`-public-key zero-bit PRC robust to every `(p - ε)`-bounded channel.

## Main definitions

* `Papers.arxiv_2409_07580.blockEquiv`, `flattenBlocks`, `unflattenBlocks`,
  `padAndPermute`, `unpermuteAndUnpad`: block-wise one-time pad and coordinate permutation.
* `Papers.arxiv_2409_07580.amplifyPublicPRC`: the `t`-fold amplified zero-bit public-key PRC
  (`prelims.tex:190-198`).
* `Papers.arxiv_2409_07580.amplifyPostprocess`: randomized post-processing reduction for
  pseudorandomness preservation.

## Main results

* `uniformPerm_apply_eq_uniformSphere`: randomly permuting a vector of weight `d` yields the
  uniform law on `hammingSphere d N`.
* `uniformSphere_block_condition`: conditioning a uniform Hamming sphere vector on block weights
  yields independent block-uniform Hamming sphere vectors.
* `amplify_public_sound_finite`, `amplify_public_robust_finite`,
  `amplify_public_pseudorandom`, and `amplify_public` (`lem: amplify_public`).
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Block flattening, one-time pad, and random permutation (`prelims.tex:190-198`) -/

/-- Canonical flattening equivalence `Fin t × Fin n ≃ Fin (t * n)`. -/
@[expose]
def blockEquiv (t n : ℕ) : Fin t × Fin n ≃ Fin (t * n) :=
  finProdFinEquiv

/-- Flatten `t` blocks of `n` bits into a single `t * n`-bit string. -/
@[expose]
def flattenBlocks {t n : ℕ} (a : Fin t → Fin n → Bool) : Fin (t * n) → Bool :=
  fun idx => let p := (blockEquiv t n).symm idx; a p.1 p.2

/-- Unflatten a `t * n`-bit string into `t` blocks of `n` bits. -/
@[expose]
def unflattenBlocks {t n : ℕ} (x : Fin (t * n) → Bool) : Fin t → Fin n → Bool :=
  fun i j => x (blockEquiv t n (i, j))

/-- Apply a one-time pad `z` and permutation `π` to `t` blocks of `n` bits
(`prelims.tex:195`). -/
@[expose]
def padAndPermute {t n : ℕ} (z : Fin t → Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (a : Fin t → Fin n → Bool) : Fin (t * n) → Bool :=
  fun idx => flattenBlocks (fun i j => xor (a i j) (z i j)) (π.symm idx)

/-- Invert `padAndPermute`: apply `π⁻¹`, unflatten into `t` blocks, and XOR with `z`
(`prelims.tex:197`). -/
@[expose]
def unpermuteAndUnpad {t n : ℕ} (z : Fin t → Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (x : Fin (t * n) → Bool) : Fin t → Fin n → Bool :=
  fun i j => xor (unflattenBlocks (fun idx => x (π idx)) i j) (z i j)

/-- Exact cancellation: `unpermuteAndUnpad z π (padAndPermute z π a ⊕ e) = a ⊕ unflatten(e ∘ π)`. -/
theorem unpermuteAndUnpad_xor {t n : ℕ} (z : Fin t → Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (a : Fin t → Fin n → Bool) (e : Fin (t * n) → Bool) :
    unpermuteAndUnpad z π (fun idx => xor (padAndPermute z π a idx) (e idx)) =
      fun i j => xor (a i j) (unflattenBlocks (fun idx => e (π idx)) i j) := by
  funext i j
  simp only [unpermuteAndUnpad, padAndPermute, unflattenBlocks, flattenBlocks,
    Equiv.symm_apply_apply]
  cases a i j <;> cases z i j <;> cases e (π (blockEquiv t n (i, j))) <;> rfl

/-- The `t`-fold amplified zero-bit public-key PRC of Lemma 2.18 (`prelims.tex:190-198`), given
base scheme `base`, repetition count `t`, and threshold `τ`. -/
@[expose]
noncomputable def amplifyPublicPRC (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ) (τ : ℕ → ℝ) :
    ZeroBitPublicKeyPRC where
  SK lam := base.SK lam × (Fin (t lam) → Fin (base.codeLen lam) → Bool) ×
    Equiv.Perm (Fin (t lam * base.codeLen lam))
  PK lam := base.PK lam × (Fin (t lam) → Fin (base.codeLen lam) → Bool) ×
    Equiv.Perm (Fin (t lam * base.codeLen lam))
  codeLen lam := t lam * base.codeLen lam
  keyGen lam :=
    (base.keyGen lam).bind fun ⟨sk, pk⟩ =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin (t lam) → Fin (base.codeLen lam) → Bool)).bind
        fun z =>
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (t lam * base.codeLen lam)))).map
            fun π => ((sk, z, π), (pk, z, π))
  encode lam := fun ⟨pk, z, π⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk).map
      (padAndPermute z π)
  decode lam := fun ⟨sk, z, π⟩ x =>
    let blocks := unpermuteAndUnpad z π x
    (Cslib.Probability.PMF.pi fun i : Fin (t lam) => base.decode lam sk (blocks i)).map
      fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))

/-! ### Finite soundness and pseudorandomness preservation -/

private theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc _ ≤ p.toOuterMeasure Set.univ := OuterMeasure.mono _ (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]

private theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ b : β, s.indicator (p.map f) b = ∑' a : α, if b ∈ s ∧ b = f a then p a else 0 := by
    intro b
    by_cases hb : b ∈ s
    · rw [Set.indicator_of_mem hb, PMF.map_apply]
      exact tsum_congr fun a => by
        by_cases hbf : b = f a
        · subst hbf; simp [hb]
        · simp [hbf]
    · rw [Set.indicator_of_notMem hb]; simp [hb]
  simp_rw [h1]; rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · by_cases ha : f a ∈ s <;> simp [Set.indicator, ha]
  · intro b hb; simp [hb]

/-- Finite soundness bound for `amplifyPublicPRC` (`prelims.tex:205`): if on a key subset `Good`
the base decoder accepts uniform words with probability at most `δ`, then for every fixed word
`x`, `Pr[Decode'(sk', x) = 1] ≤ Pr[sk ∉ Good] + exp (-2 (τ - δ t)² / t)` whenever `δ * t ≤ τ`. -/
theorem amplify_public_sound_finite (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ) (τ : ℕ → ℝ)
    (lam : ℕ) (Good : Set (base.SK lam × base.PK lam)) (δ : ℝ)
    (hτ : δ * (t lam : ℝ) ≤ τ lam)
    (hgood : ∀ kp ∈ Good,
      (((Cslib.Probability.PMF.uniformOfFintype (Fin (base.codeLen lam) → Bool)).bind
        (base.decode lam kp.1)) true).toReal ≤ δ)
    (x : Fin (t lam * base.codeLen lam) → Bool) :
    (Game.succProbability
      (((amplifyPublicPRC base t τ).keyGen lam).bind fun ⟨sk', _⟩ =>
        (amplifyPublicPRC base t τ).decode lam sk' x) : ℝ) ≤
      ((base.keyGen lam).toOuterMeasure Goodᶜ).toReal +
        Real.exp (-2 * (τ lam - δ * (t lam : ℝ)) ^ 2 / (t lam : ℝ)) := by
  classical
  let n := base.codeLen lam
  let T := t lam
  have hfixed : ∀ (sk : base.SK lam) (π : Equiv.Perm (Fin (T * n))),
      (((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          (amplifyPublicPRC base t τ).decode lam (sk, z, π) x) true).toReal =
        ((Cslib.Probability.PMF.pi fun _ : Fin T =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind
              (base.decode lam sk)).toOuterMeasure
          {ws | τ lam ≤ (hammingWeight ws : ℝ)}).toReal := by
    intro sk π
    let e_pad : (Fin T → Fin n → Bool) ≃ (Fin T → Fin n → Bool) :=
      { toFun := fun z => unpermuteAndUnpad z π x
        invFun := fun b i j => xor (unflattenBlocks (fun idx => x (π idx)) i j) (b i j)
        left_inv := fun z => by
          funext i j; simp only [unpermuteAndUnpad]
          cases unflattenBlocks (fun idx => x (π idx)) i j <;> cases z i j <;> rfl
        right_inv := fun b => by
          funext i j; simp only [unpermuteAndUnpad]
          cases unflattenBlocks (fun idx => x (π idx)) i j <;> cases b i j <;> rfl }
    have hlaw : ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          Cslib.Probability.PMF.pi fun i : Fin T =>
            base.decode lam sk (unpermuteAndUnpad z π x i)) =
        Cslib.Probability.PMF.pi fun _ : Fin T =>
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind (base.decode lam sk) := by
      have h1 := Cslib.Probability.PMF.uniformOfFintype_bind_equiv e_pad
        (fun b : Fin T → Fin n → Bool =>
          Cslib.Probability.PMF.pi fun i : Fin T => base.decode lam sk (b i))
      change ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          Cslib.Probability.PMF.pi fun i : Fin T => base.decode lam sk (e_pad z i)) = _
      rw [h1, ← Cslib.Probability.PMF.pi_uniformOfFintype]
      ext ws
      rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
      simp_rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
      symm
      calc ∏ i : Fin T,
              ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind
                (base.decode lam sk)) (ws i)
          = ∏ i : Fin T, ∑ b : Fin n → Bool,
              Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool) b *
                base.decode lam sk b (ws i) :=
            Finset.prod_congr rfl fun _ _ => by rw [PMF.bind_apply, tsum_fintype]
        _ = ∑ b : Fin T → Fin n → Bool, ∏ i : Fin T,
              Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool) (b i) *
                base.decode lam sk (b i) (ws i) := Fintype.prod_sum _
    have hbind_map : ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          (amplifyPublicPRC base t τ).decode lam (sk, z, π) x) =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          Cslib.Probability.PMF.pi fun i : Fin T =>
            base.decode lam sk (unpermuteAndUnpad z π x i)).map
          (fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) := (PMF.map_bind _ _ _).symm
    rw [hbind_map, hlaw, PMF.map_apply, PMF.toOuterMeasure_apply]
    congr 1; refine tsum_congr fun ws => ?_
    by_cases hws : τ lam ≤ (hammingWeight ws : ℝ) <;> simp [Set.indicator, hws]
  have hgood_bound : ∀ kp ∈ Good,
      (((Cslib.Probability.PMF.pi fun _ : Fin T =>
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind
            (base.decode lam kp.1)).toOuterMeasure
        {ws | τ lam ≤ (hammingWeight ws : ℝ)}).toReal) ≤
        Real.exp (-2 * (τ lam - δ * (T : ℝ)) ^ 2 / (T : ℝ)) := by
    intro kp hkp
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · simp only [hT0, Nat.cast_zero, div_zero, Real.exp_zero]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    · let q := (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind (base.decode lam kp.1)
      let score : Fin T → Bool → ℝ := fun _ b => if b then 1 else 0
      have hscore : ∀ i b, b ∈ q.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
        intro _ b _; cases b <;> simp [score]
      have hmean : ∑ i : Fin T, ∑ b : Bool, (q b).toReal * score i b =
          (T : ℝ) * (q true).toReal := by
        have h1 : ∀ i : Fin T, ∑ b : Bool, (q b).toReal * score i b = (q true).toReal := by
          intro _; rw [Fintype.sum_bool]; simp [score]
        simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hqle : (q true).toReal ≤ δ := hgood kp hkp
      set ε' : ℝ := τ lam - (T : ℝ) * (q true).toReal
      have hε'0 : 0 ≤ ε' := by
        have h1 : (T : ℝ) * (q true).toReal ≤ (T : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hqle (Nat.cast_nonneg _)
        linarith
      have hsub : {ws : Fin T → Bool | τ lam ≤ (hammingWeight ws : ℝ)} ⊆
          {ws | (∑ i : Fin T, ∑ b : Bool, (q b).toReal * score i b) + ε' ≤
            ∑ i : Fin T, score i (ws i)} := by
        intro ws hws
        simp only [Set.mem_ofPred_eq] at hws ⊢
        rw [hmean, show ∑ i : Fin T, score i (ws i) = (hammingWeight ws : ℝ) from
          (hammingWeight_eq_sum ws).symm]
        linarith
      have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add (fun _ : Fin T => q) score
        (bound := 1) (ε := ε') (by norm_num) hscore hε'0
      have htop : (Cslib.Probability.PMF.pi fun _ : Fin T => q).toOuterMeasure
          {ws | (∑ i : Fin T, ∑ b : Bool, (q b).toReal * score i b) + ε' ≤
            ∑ i : Fin T, score i (ws i)} ≠ ⊤ := toOuterMeasure_ne_top _ _
      have hmono := ENNReal.toReal_mono htop
        ((Cslib.Probability.PMF.pi fun _ : Fin T => q).toOuterMeasure.mono hsub)
      refine hmono.trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
      rw [Fintype.card_fin]
      have hTpos' : (0 : ℝ) < T := by exact_mod_cast hTpos
      have hsq : (τ lam - δ * (T : ℝ)) ^ 2 ≤ ε' ^ 2 := by
        have hdiff : τ lam - δ * (T : ℝ) ≤ ε' := by
          have : (T : ℝ) * (q true).toReal ≤ δ * (T : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) T]
          linarith
        exact pow_le_pow_left₀ (by linarith) hdiff 2
      have hmul : -2 * ε' ^ 2 ≤ -2 * (τ lam - δ * (T : ℝ)) ^ 2 := by linarith
      have : -2 * ε' ^ 2 / ((T : ℝ) * 1 ^ 2) = -2 * ε' ^ 2 / (T : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hmul hTpos'.le
  rw [Game.coe_succProbability]
  set B := Real.exp (-2 * (τ lam - δ * (T : ℝ)) ^ 2 / (T : ℝ))
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have houter : (((amplifyPublicPRC base t τ).keyGen lam).bind fun ⟨sk', _⟩ =>
        (amplifyPublicPRC base t τ).decode lam sk' x) =
      (base.keyGen lam).bind fun kp =>
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (T * n)))).bind fun π =>
          (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
            (amplifyPublicPRC base t τ).decode lam (kp.1, z, π) x := by
    simp only [amplifyPublicPRC, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext kp
    exact PMF.bind_comm _ _ _
  rw [houter, PMF.bind_apply]
  have hle_enn : (∑' kp : base.SK lam × base.PK lam,
      base.keyGen lam kp *
        ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (T * n)))).bind fun π =>
          (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
            (amplifyPublicPRC base t τ).decode lam (kp.1, z, π) x) true) ≤
      (base.keyGen lam).toOuterMeasure Goodᶜ + ENNReal.ofReal B := by
    have hsplit : ∀ kp : base.SK lam × base.PK lam,
        base.keyGen lam kp *
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (T * n)))).bind fun π =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
              (amplifyPublicPRC base t τ).decode lam (kp.1, z, π) x) true ≤
          Goodᶜ.indicator (base.keyGen lam) kp + base.keyGen lam kp * ENNReal.ofReal B := by
      intro kp
      by_cases hkp : kp ∈ Good
      · simp only [Set.indicator_of_notMem (show kp ∉ Goodᶜ from not_not.mpr hkp), zero_add]
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        have hπ_le : ∀ π : Equiv.Perm (Fin (T * n)),
            ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
              (amplifyPublicPRC base t τ).decode lam (kp.1, z, π) x) true ≤
              ENNReal.ofReal B := by
          intro π
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal ((hfixed kp.1 π).le.trans (hgood_bound kp hkp))
        rw [PMF.bind_apply]
        calc ∑' π, (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (T * n))) π) *
                ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
                  (amplifyPublicPRC base t τ).decode lam (kp.1, z, π) x) true
            ≤ ∑' π, (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (T * n))) π) *
                ENNReal.ofReal B := tsum_le_tsum fun π =>
                  mul_le_mul le_rfl (hπ_le π) zero_le zero_le
          _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · rw [Set.indicator_of_mem (show kp ∈ Goodᶜ from hkp)]
        exact (mul_le_mul le_rfl (PMF.coe_le_one _ _) zero_le zero_le).trans
          ((mul_one _).le.trans le_self_add)
    calc ∑' kp, base.keyGen lam kp * _
        ≤ ∑' kp, (Goodᶜ.indicator (base.keyGen lam) kp + base.keyGen lam kp * ENNReal.ofReal B) :=
          tsum_le_tsum hsplit
      _ = (base.keyGen lam).toOuterMeasure Goodᶜ + ENNReal.ofReal B := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have htop_c : (base.keyGen lam).toOuterMeasure Goodᶜ ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop_c, ENNReal.ofReal_ne_top⟩) hle_enn
  rwa [ENNReal.toReal_add htop_c ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hB0] at hmono

/-- Randomized post-processing kernel mapping `q * t` base codewords into `q` amplified codewords
together with the fresh one-time pad and permutation (`prelims.tex:207`). -/
@[expose]
noncomputable def amplifyPostprocess (base : ZeroBitPublicKeyPRC) (t q : ℕ → ℕ) (lam : ℕ) :
    base.PK lam × (Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool) →
      PMF ((base.PK lam × (Fin (t lam) → Fin (base.codeLen lam) → Bool) ×
        Equiv.Perm (Fin (t lam * base.codeLen lam))) ×
        (Fin (q lam) → Fin (t lam * base.codeLen lam) → Bool)) :=
  fun ⟨pk, xs⟩ =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin (t lam) → Fin (base.codeLen lam) → Bool)).bind
      fun z =>
        (Cslib.Probability.PMF.uniformOfFintype
            (Equiv.Perm (Fin (t lam * base.codeLen lam)))).map
          fun π =>
            ((pk, z, π), fun j =>
              padAndPermute z π (fun i => xs (finProdFinEquiv (j, i))))

/-- Exact real-distribution factorization of `amplifyPublicPRC.multiSampleReal` as a post-processing
of `base.multiSampleReal (fun l => q l * t l)`. -/
theorem amplifyPublicPRC_multiSampleReal_eq (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ) (τ : ℕ → ℝ)
    (q : ℕ → ℕ) (lam : ℕ) :
    (amplifyPublicPRC base t τ).multiSampleReal q lam =
      (base.multiSampleReal (fun l => q l * t l) lam).bind
        (amplifyPostprocess base t q lam) := by
  simp only [ZeroBitPublicKeyPRC.multiSampleReal_eq_bind, amplifyPublicPRC, amplifyPostprocess,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext ⟨sk, pk⟩
  symm
  rw [PMF.bind_comm]
  congr 1; funext z
  refine Eq.trans (PMF.bind_comm _ _ (fun (a : Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool)
      (π : Equiv.Perm (Fin (t lam * base.codeLen lam))) =>
      PMF.pure ((pk, z, π), fun j => padAndPermute z π fun i => a (finProdFinEquiv (j, i))))) ?_
  congr 1; funext π
  symm
  have hpi : (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
        (Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk).map
          (padAndPermute z π)) =
      (Cslib.Probability.PMF.pi fun _ : Fin (q lam * t lam) => base.encode lam pk).map
        (fun xs j => padAndPermute z π (fun i => xs (finProdFinEquiv (j, i)))) := by
    let e := finProdFinEquiv (m := q lam) (n := t lam)
    have hsplit : (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
          Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk) =
        (Cslib.Probability.PMF.pi fun _ : Fin (q lam * t lam) => base.encode lam pk).map
          (fun xs j i => xs (e (j, i))) := by
      let φ : (Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool) ≃
          (Fin (q lam) → Fin (t lam) → Fin (base.codeLen lam) → Bool) :=
        { toFun := fun xs j i => xs (e (j, i))
          invFun := fun ys k => ys (e.symm k).1 (e.symm k).2
          left_inv := fun xs => by funext k; simp
          right_inv := fun ys => by funext j i; simp }
      ext ys
      rw [PMF.map_apply, tsum_eq_single (φ.symm ys)]
      · simp only [φ, Equiv.coe_fn_symm_mk]
        have heq : (fun j i => ys (e.symm (e (j, i))).1 (e.symm (e (j, i))).2) = ys := by
          funext j i; simp
        simp only [heq, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
        rw [← Fintype.prod_prod_type']
        exact Fintype.prod_equiv e (fun p => base.encode lam pk (ys p.1 p.2))
          (fun k => base.encode lam pk (ys (e.symm k).1 (e.symm k).2)) (fun p => by simp)
      · intro xs hxs
        have hne : ys ≠ fun j i => xs (e (j, i)) := fun h => hxs (by
          apply φ.injective; simp [φ, h.symm])
        simp [hne]
    have hmap_pi : (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
          (Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk).map
            (padAndPermute z π)) =
        (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
          Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk).map
            (fun ys j => padAndPermute z π (ys j)) := by
      ext ws
      rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
      have hfactor : ∀ j : Fin (q lam),
          ((Cslib.Probability.PMF.pi fun _ : Fin (t lam) => base.encode lam pk).map
            (padAndPermute z π)) (ws j) =
          ∑ y : Fin (t lam) → Fin (base.codeLen lam) → Bool,
            if ws j = padAndPermute z π y then
              Cslib.Probability.PMF.pi (fun _ : Fin (t lam) => base.encode lam pk) y
            else 0 := fun j => by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_congr rfl fun y _ => by
            by_cases h : ws j = padAndPermute z π y <;> simp [h]
      simp_rw [hfactor]; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ys _ => ?_
      by_cases h : ws = fun j => padAndPermute z π (ys j)
      · subst h; simp [Cslib.Probability.PMF.pi_apply]
      · simp only [h, ↓reduceIte]
        have ⟨j, hj⟩ : ∃ j, ws j ≠ padAndPermute z π (ys j) := by
          by_contra hall; push Not at hall; exact h (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hmap_pi, hsplit, PMF.map_comp]; rfl
  refine (congrArg (PMF.map fun ys => ((pk, z, π), ys)) hpi).trans ?_
  rw [PMF.map_comp]; rfl

/-- Exact uniform-distribution factorization of `amplifyPublicPRC.multiSampleUniform` as a
post-processing of `base.multiSampleUniform (fun l => q l * t l)`. -/
theorem amplifyPublicPRC_multiSampleUniform_eq (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ)
    (τ : ℕ → ℝ) (q : ℕ → ℕ) (lam : ℕ) :
    (amplifyPublicPRC base t τ).multiSampleUniform q lam =
      (base.multiSampleUniform (fun l => q l * t l) lam).bind
        (amplifyPostprocess base t q lam) := by
  simp only [ZeroBitPublicKeyPRC.multiSampleUniform_eq_bind, amplifyPublicPRC, amplifyPostprocess,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext ⟨sk, pk⟩
  symm
  rw [PMF.bind_comm]
  congr 1; funext z
  refine Eq.trans (PMF.bind_comm _ _ (fun (a : Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool)
      (π : Equiv.Perm (Fin (t lam * base.codeLen lam))) =>
      PMF.pure ((pk, z, π), fun j => padAndPermute z π fun i => a (finProdFinEquiv (j, i))))) ?_
  congr 1; funext π
  symm
  have hpi : (Cslib.Probability.PMF.pi fun _ : Fin (q lam) =>
        Cslib.Probability.PMF.uniformOfFintype (Fin (t lam * base.codeLen lam) → Bool)) =
      (Cslib.Probability.PMF.pi fun _ : Fin (q lam * t lam) =>
        Cslib.Probability.PMF.uniformOfFintype (Fin (base.codeLen lam) → Bool)).map
        (fun xs j => padAndPermute z π (fun i => xs (finProdFinEquiv (j, i)))) := by
    let ψ : (Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool) ≃
        (Fin (q lam) → Fin (t lam * base.codeLen lam) → Bool) :=
      { toFun := fun xs j => padAndPermute z π (fun i => xs (finProdFinEquiv (j, i)))
        invFun := fun ws k =>
          let p := finProdFinEquiv.symm k
          unpermuteAndUnpad z π (ws p.1) p.2
        left_inv := fun xs => by
          funext k
          have h0 := unpermuteAndUnpad_xor z π
            (fun i => xs (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
            (fun _ => false)
          have hsimp : (fun idx => xor (padAndPermute z π
              (fun i => xs (finProdFinEquiv ((finProdFinEquiv.symm k).1, i))) idx) false) =
              padAndPermute z π
                (fun i => xs (finProdFinEquiv ((finProdFinEquiv.symm k).1, i))) := by
            funext idx; simp
          rw [hsimp] at h0
          have hk := congrFun (congrFun h0 (finProdFinEquiv.symm k).2)
          simp only [unflattenBlocks, Bool.xor_false] at hk
          have hkk : finProdFinEquiv
              ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k := by
            rw [Prod.mk.eta, Equiv.apply_symm_apply]
          exact (funext hk).trans (congrArg xs hkk)
        right_inv := fun ws => by
          funext j idx
          simp only [padAndPermute, unpermuteAndUnpad, flattenBlocks, unflattenBlocks,
            Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          cases ws j idx <;> cases z (blockEquiv (t lam) (base.codeLen lam) |>.symm (π.symm idx)).1
            (blockEquiv (t lam) (base.codeLen lam) |>.symm (π.symm idx)).2 <;> rfl }
    rw [Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_uniformOfFintype]
    exact (Cslib.Probability.PMF.uniformOfFintype_map_equiv ψ).symm
  refine (congrArg (PMF.map fun ys => ((pk, z, π), ys)) hpi).trans ?_
  rw [PMF.map_comp]; rfl

/-- **Pseudorandomness preservation of `amplifyPublicPRC` (`prelims.tex:207`)**: if `q * t`
samples of `base` are `ErrorClass`-indistinguishable from uniform, then `q` samples of
`amplifyPublicPRC` are `ErrorClass`-indistinguishable from uniform against any adversary class
closed under `amplifyPostprocess`. -/
theorem amplify_public_pseudorandom (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ) (τ : ℕ → ℝ)
    (q : ℕ → ℕ)
    {AdmBase : (∀ lam, base.PK lam × (Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool) →
      PMF Bool) → Prop}
    {AdmAmp : (∀ lam, (amplifyPublicPRC base t τ).PK lam ×
      (Fin (q lam) → Fin ((amplifyPublicPRC base t τ).codeLen lam) → Bool) → PMF Bool) → Prop}
    {ErrorClass : (ℕ → ℝ≥0) → Prop}
    (hbase : EnsembleIndistinguishable
      (base.multiSampleReal (fun l => q l * t l))
      (base.multiSampleUniform (fun l => q l * t l)) AdmBase ErrorClass)
    (hclosed : ∀ B, AdmAmp B →
      AdmBase (fun lam x => (amplifyPostprocess base t q lam x).bind (B lam))) :
    EnsembleIndistinguishable
      ((amplifyPublicPRC base t τ).multiSampleReal q)
      ((amplifyPublicPRC base t τ).multiSampleUniform q) AdmAmp ErrorClass := by
  have hpost := hbase.postprocess (amplifyPostprocess base t q) hclosed
  have hR : (fun lam => (base.multiSampleReal (fun l => q l * t l) lam).bind
      (amplifyPostprocess base t q lam)) = (amplifyPublicPRC base t τ).multiSampleReal q :=
    funext fun lam => (amplifyPublicPRC_multiSampleReal_eq base t τ q lam).symm
  have hU : (fun lam => (base.multiSampleUniform (fun l => q l * t l) lam).bind
      (amplifyPostprocess base t q lam)) = (amplifyPublicPRC base t τ).multiSampleUniform q :=
    funext fun lam => (amplifyPublicPRC_multiSampleUniform_eq base t τ q lam).symm
  rwa [hR, hU] at hpost

/-! ### Random permutations, Hamming spheres, and finite robustness -/

/-- Permuting a fixed binary vector `e : Fin N → Bool` by a uniformly random permutation
`π ← Equiv.Perm (Fin N)` produces the uniform distribution on the Hamming sphere
`hammingSphere (hammingWeight e) N`. -/
theorem uniformPerm_apply_eq_uniformSphere {N : ℕ} (e : Fin N → Bool) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).map
        (fun π idx => e (π idx)) =
      Cslib.Probability.PMF.uniformOfFinset (hammingSphere (hammingWeight e) N)
        (hammingSphere_nonempty (hammingWeight_le e)) := by
  classical
  let d := hammingWeight e
  have hd : d ≤ N := hammingWeight_le e
  have hcard_fiber : ∀ f ∈ hammingSphere d N,
      (Finset.univ.filter fun π : Equiv.Perm (Fin N) => (fun idx => e (π idx)) = f).card =
        d.factorial * (N - d).factorial := by
    intro f hf
    rw [mem_hammingSphere] at hf
    let Se := Finset.univ.filter fun i : Fin N => e i = true
    let Sf := Finset.univ.filter fun i : Fin N => f i = true
    have hSe : Se.card = d := (hammingWeight_eq_card_filter e).symm
    have hSf : Sf.card = d := (hammingWeight_eq_card_filter f).symm.trans hf
    have hSec : Seᶜ.card = N - d := by rw [Finset.card_compl, Fintype.card_fin, hSe]
    have hSfc : Sfᶜ.card = N - d := by rw [Finset.card_compl, Fintype.card_fin, hSf]
    have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => (fun idx => e (π idx)) = f).card =
        Fintype.card ((↥Sf ≃ ↥Se) × (↥Sfᶜ ≃ ↥Seᶜ)) := by
      refine Finset.card_bij
        (fun π hπ => by
          have heq : ∀ i, e (π i) = f i := congrFun (Finset.mem_filter.mp hπ).2
          have hmap : ∀ i, i ∈ Sf ↔ π i ∈ Se := fun i => by
            simp only [Sf, Se, Finset.mem_filter, Finset.mem_univ, true_and, heq]
          exact
            ({ toFun := fun i => ⟨π i.1, (hmap i.1).mp i.2⟩
               invFun := fun j => ⟨π.symm j.1,
                 (hmap (π.symm j.1)).mpr (by rw [π.apply_symm_apply]; exact j.2)⟩
               left_inv := fun i => Subtype.ext (π.symm_apply_apply i.1)
               right_inv := fun j => Subtype.ext (π.apply_symm_apply j.1) },
             { toFun := fun i => ⟨π i.1,
                 Finset.mem_compl.mpr (mt (hmap i.1).mpr (Finset.mem_compl.mp i.2))⟩
               invFun := fun j => ⟨π.symm j.1,
                 Finset.mem_compl.mpr fun h => Finset.mem_compl.mp j.2
                   (by have := (hmap (π.symm j.1)).mp h; rwa [π.apply_symm_apply] at this)⟩
               left_inv := fun i => Subtype.ext (π.symm_apply_apply i.1)
               right_inv := fun j => Subtype.ext (π.apply_symm_apply j.1) }))
        (fun _ _ => Finset.mem_univ _)
        (fun π₁ _ π₂ _ h => by
          apply Equiv.ext; intro i
          by_cases hi : i ∈ Sf
          · have h1 := congrArg Prod.fst h
            dsimp only at h1
            exact congrArg Subtype.val (congrArg (fun g => g ⟨i, hi⟩) h1)
          · have h2 := congrArg Prod.snd h
            dsimp only at h2
            exact congrArg Subtype.val (congrArg (fun g => g ⟨i, Finset.mem_compl.mpr hi⟩) h2))
        (fun ⟨g₁, g₂⟩ _ => by
          let π : Equiv.Perm (Fin N) :=
            { toFun := fun i => if hi : i ∈ Sf then (g₁ ⟨i, hi⟩).1
                else (g₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
              invFun := fun j => if hj : j ∈ Se then (g₁.symm ⟨j, hj⟩).1
                else (g₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
              left_inv := fun i => by
                dsimp only; split_ifs with hi h1 h2
                · exact congrArg Subtype.val (g₁.symm_apply_apply ⟨i, hi⟩)
                · exact absurd (g₁ ⟨i, hi⟩).2 h1
                · exact absurd (g₂ ⟨i, Finset.mem_compl.mpr hi⟩).2 (Finset.notMem_compl.mpr h2)
                · exact congrArg Subtype.val (g₂.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)
              right_inv := fun j => by
                dsimp only; split_ifs with hj h1 h2
                · exact congrArg Subtype.val (g₁.apply_symm_apply ⟨j, hj⟩)
                · exact absurd (g₁.symm ⟨j, hj⟩).2 h1
                · exact absurd (g₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2 (Finset.notMem_compl.mpr h2)
                · exact congrArg Subtype.val (g₂.apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩) }
          refine ⟨π, ?_, Prod.ext (by ext ⟨i, hi⟩; simp [π])
            (by ext ⟨i, hi⟩; simp [π, Finset.mem_compl.mp hi])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext i; simp only [π, Equiv.coe_fn_mk]; split_ifs with hi
          · rw [(Finset.mem_filter.mp (g₁ ⟨i, hi⟩).2).2, (Finset.mem_filter.mp hi).2]
          · have h1 : e (g₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ≠ true := by
              simpa [Se] using Finset.mem_compl.mp (g₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
            have h2 : f i ≠ true := by simpa [Sf] using hi
            cases hx1 : e (g₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 <;> cases hx2 : f i <;> simp_all)
    rw [hbij, Fintype.card_prod]
    have e1 : ↥Sf ≃ ↥Se := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hSf, hSe])
    have e2 : ↥Sfᶜ ≃ ↥Seᶜ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hSfc, hSec])
    rw [Fintype.card_congr (Equiv.equivCongr e1 (Equiv.refl _)),
      Fintype.card_congr (Equiv.equivCongr e2 (Equiv.refl _)),
      Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hSe, hSec]
  ext f
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingSphere]
  by_cases hf : f ∈ hammingSphere (hammingWeight e) N
  · simp only [hf, ↓reduceIte]
    have hsum : (∑ π : Equiv.Perm (Fin N),
          if f = (fun idx => e (π idx)) then
            Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π else 0) =
        ((d.factorial * (N - d).factorial : ℕ) : ℝ≥0∞) / (N.factorial : ℝ≥0∞) := by
      have h1 : ∀ π : Equiv.Perm (Fin N),
          (if f = (fun idx => e (π idx)) then
            Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π else 0) =
          if π ∈ Finset.univ.filter (fun π' : Equiv.Perm (Fin N) => (fun idx => e (π' idx)) = f)
          then ((N.factorial : ℝ≥0∞))⁻¹ else 0 := by
        intro π
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm,
          Fintype.card_fin, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (fun idx => e (π idx)) = f
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        hcard_fiber f hf, div_eq_mul_inv]
    have hdec : (∑ π : Equiv.Perm (Fin N),
          @ite ℝ≥0∞ (f = fun idx => e (π idx)) (Classical.propDecidable _)
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π) 0) =
        ∑ π : Equiv.Perm (Fin N),
          if f = (fun idx => e (π idx)) then
            Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) π else 0 :=
      Finset.sum_congr rfl fun π _ => by
        by_cases h : f = (fun idx => e (π idx)) <;> simp [h]
    rw [hdec, hsum]
    have hNf : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
    have hNf_top : (N.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hch : (N.choose d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
    have hch_top : (N.choose d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [show ((N.choose (hammingWeight e) : ℝ≥0∞))⁻¹ = 1 / (N.choose d : ℝ≥0∞) from
        (one_div _).symm,
      ENNReal.div_eq_div_iff hch hch_top hNf hNf_top, mul_one]
    have hnat : N.choose d * (d.factorial * (N - d).factorial) = N.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hd
    exact_mod_cast hnat
  · simp only [hf, ↓reduceIte]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hne : f ≠ fun idx => e (π idx) := by
      intro heq
      apply hf
      rw [mem_hammingSphere, heq, hammingWeight_eq_card_filter]
      have hcard : (Finset.univ.filter fun i : Fin N => e (π i) = true).card =
          (Finset.univ.filter fun j : Fin N => e j = true).card := by
        refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h; exact π.injective h
        · intro j hj; exact ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩
      exact hcard.trans (hammingWeight_eq_card_filter e).symm
    simp [hne]

/-- Finite union bound for outer measures over a `Finset`. -/
private theorem outerMeasure_iUnion_finset_le {ι α : Type*} (μ : OuterMeasure α) (S : Finset ι)
    (f : ι → Set α) : μ (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a S, f i) = f a ∪ ⋃ i ∈ S, f i := by ext x; simp
    rw [hunion]
    exact (measure_union_le (f a) _).trans (add_le_add le_rfl ih)

private theorem hammingWeight_flattenBlocks {t n : ℕ} (b : Fin t → Fin n → Bool) :
    hammingWeight (flattenBlocks b) = ∑ i : Fin t, hammingWeight (b i) := by
  rw [hammingWeight_eq_card_filter, Finset.card_filter]
  have h1 := Fintype.sum_equiv (blockEquiv t n)
    (fun p : Fin t × Fin n => if b p.1 p.2 = true then 1 else 0)
    (fun idx : Fin (t * n) => if flattenBlocks b idx = true then 1 else 0)
    (fun p => by simp [flattenBlocks])
  rw [← h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hammingWeight_eq_card_filter, Finset.card_filter]

private theorem unflatten_flatten_eq {t n : ℕ} (b : Fin t → Fin n → Bool) :
    unflattenBlocks (flattenBlocks b) = b := by
  funext i j; simp [unflattenBlocks, flattenBlocks]

private theorem flatten_unflatten_eq {t n : ℕ} (e : Fin (t * n) → Bool) :
    flattenBlocks (unflattenBlocks e) = e := by
  funext idx; simp [flattenBlocks, unflattenBlocks]

/-- **Conditioning a uniform Hamming sphere vector on block weights yields independent
block-uniform Hamming sphere vectors**: for `e ← S_{m, t * n}`, the failure probability of any
block-wise event `F(unflatten e)` whose conditional probability given block weights `d : Fin t → ℕ`
(with `∀ i, d i ≤ cap`) is at most `η`, is bounded by
`Pr[∃ i, |block_i(e)| > cap] + η`. -/
theorem uniformSphere_block_condition {t n m cap : ℕ} (hm : m ≤ t * n)
    (F : (Fin t → Fin n → Bool) → PMF Bool) {η : ℝ} (hη0 : 0 ≤ η)
    (hblock : ∀ d : Fin t → ℕ, (∀ i, d i ≤ cap) → ∀ (hd : ∀ i, d i ≤ n),
      (((Cslib.Probability.PMF.pi fun i : Fin t =>
          Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
            (hammingSphere_nonempty (hd i))).bind F) false).toReal ≤ η) :
    (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere m (t * n))
        (hammingSphere_nonempty hm)).bind fun e => F (unflattenBlocks e)) false).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere m (t * n))
        (hammingSphere_nonempty hm)).toOuterMeasure
        {e | ∃ i : Fin t, cap < hammingWeight (unflattenBlocks e i)}).toReal + η := by
  classical
  let U := Cslib.Probability.PMF.uniformOfFinset (hammingSphere m (t * n))
    (hammingSphere_nonempty hm)
  let wt : (Fin (t * n) → Bool) → (Fin t → ℕ) := fun e i => hammingWeight (unflattenBlocks e i)
  let Bad : Set (Fin (t * n) → Bool) := {e | ∃ i : Fin t, cap < wt e i}
  have hfiber_bij : ∀ (d : Fin t → ℕ), ∑ i : Fin t, d i = m →
      ∀ (g : (Fin t → Fin n → Bool) → ℝ),
      ∑ e ∈ (hammingSphere m (t * n)).filter (fun e => wt e = d), g (unflattenBlocks e) =
        ∑ b ∈ Fintype.piFinset (fun i : Fin t => hammingSphere (d i) n), g b := by
    intro d hsum_d g
    refine Finset.sum_bij (fun e _ => unflattenBlocks e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_hammingSphere] at he ⊢
      exact fun i => congrFun he.2 i
    · intro e₁ _ e₂ _ h
      rw [← flatten_unflatten_eq e₁, ← flatten_unflatten_eq e₂, h]
    · intro b hb
      simp only [Fintype.mem_piFinset, mem_hammingSphere] at hb
      refine ⟨flattenBlocks b, ?_, unflatten_flatten_eq b⟩
      simp only [Finset.mem_filter, mem_hammingSphere]
      refine ⟨?_, funext fun i => by rw [show wt (flattenBlocks b) i = hammingWeight (b i) by
        simp [wt, unflatten_flatten_eq], hb i]⟩
      rw [hammingWeight_flattenBlocks, ← hsum_d]
      exact Finset.sum_congr rfl fun i _ => hb i
  have hfiber : ∀ (d : Fin t → ℕ) (hd : ∀ i, d i ≤ n), ∑ i : Fin t, d i = m →
      ∑ e ∈ (hammingSphere m (t * n)).filter (fun e => wt e = d),
          (F (unflattenBlocks e) false).toReal =
        (∏ i : Fin t, (n.choose (d i) : ℝ)) *
          (((Cslib.Probability.PMF.pi fun i : Fin t =>
              Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                (hammingSphere_nonempty (hd i))).bind F) false).toReal := by
    intro d hd hsum_d
    let P_d := Cslib.Probability.PMF.pi fun i : Fin t =>
      Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n) (hammingSphere_nonempty (hd i))
    have hP_rhs : ((P_d.bind F) false).toReal =
        (∑ b ∈ Fintype.piFinset (fun i : Fin t => hammingSphere (d i) n), (F b false).toReal) /
          (∏ i : Fin t, (n.choose (d i) : ℝ)) := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun b _ =>
          ENNReal.mul_ne_top (P_d.apply_ne_top b) ((F b).apply_ne_top _),
        Finset.sum_div, ← Finset.univ_inter (Fintype.piFinset _), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.toReal_mul]
      by_cases hb : b ∈ Fintype.piFinset (fun i : Fin t => hammingSphere (d i) n)
      · simp only [hb, ↓reduceIte]
        have hb' := Fintype.mem_piFinset.mp hb
        have hPb : (P_d b).toReal = (∏ i : Fin t, (n.choose (d i) : ℝ))⁻¹ := by
          rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
          have h1 : ∀ i : Fin t,
              (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                (hammingSphere_nonempty (hd i)) (b i)).toReal = (n.choose (d i) : ℝ)⁻¹ := by
            intro i
            rw [Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingSphere]
            simp only [hb' i, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          simp_rw [h1, Finset.prod_inv_distrib]
        rw [hPb, div_eq_inv_mul]
      · simp only [hb, ↓reduceIte]
        rw [Fintype.mem_piFinset] at hb; push Not at hb
        rcases hb with ⟨i, hi⟩
        have hPb0 : P_d b = 0 := by
          rw [Cslib.Probability.PMF.pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hi]
        simp [hPb0]
    have hprod_ne : (∏ i : Fin t, (n.choose (d i) : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      exact_mod_cast (Nat.choose_pos (hd i)).ne'
    rw [hP_rhs, mul_div_cancel₀ _ hprod_ne]
    exact hfiber_bij d hsum_d (fun b => (F b false).toReal)
  have hNpos : (0 : ℝ) < ((t * n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hlhs : ((U.bind fun e => F (unflattenBlocks e)) false).toReal =
      (∑ e ∈ hammingSphere m (t * n), (F (unflattenBlocks e) false).toReal) /
        ((t * n).choose m : ℝ) := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun e _ => ENNReal.mul_ne_top (U.apply_ne_top e) ((F _).apply_ne_top _),
      Finset.sum_div]
    symm
    rw [← Finset.univ_inter (hammingSphere m (t * n)), ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.toReal_mul]
    by_cases he : e ∈ hammingSphere m (t * n)
    · simp only [he, ↓reduceIte, U, Cslib.Probability.PMF.uniformOfFinset_apply,
        card_hammingSphere, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
    · simp only [he, ↓reduceIte, U, Cslib.Probability.PMF.uniformOfFinset_apply,
        ENNReal.toReal_zero, zero_mul]
  have hbad_eq : (U.toOuterMeasure Bad).toReal =
      (((hammingSphere m (t * n)).filter (fun e => e ∈ Bad)).card : ℝ) /
        ((t * n).choose m : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine (Finset.sum_congr rfl (g := fun e =>
      if e ∈ (hammingSphere m (t * n)).filter (fun e => e ∈ Bad) then
        (((t * n).choose m : ℝ))⁻¹ else 0) fun e _ => ?_).trans ?_
    · simp only [U, Cslib.Probability.PMF.uniformOfFinset_apply, card_hammingSphere,
        Finset.mem_filter]
      by_cases he : e ∈ hammingSphere m (t * n) <;> by_cases hb : e ∈ Bad <;>
        simp [he, hb, ENNReal.toReal_inv]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hlhs, hbad_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (hammingSphere m (t * n)) (fun e => e ∈ Bad),
    add_div]
  refine add_le_add ?_ ?_
  · refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc ∑ e ∈ (hammingSphere m (t * n)).filter (fun e => e ∈ Bad),
            (F (unflattenBlocks e) false).toReal
        ≤ ∑ _e ∈ (hammingSphere m (t * n)).filter (fun e => e ∈ Bad), (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            have := Cslib.Probability.PMF.toReal_true_add_toReal_false (F (unflattenBlocks e))
            linarith [@ENNReal.toReal_nonneg (F (unflattenBlocks e) true)]
      _ = (((hammingSphere m (t * n)).filter (fun e => e ∈ Bad)).card : ℝ) := by simp
  · let goodSet := (hammingSphere m (t * n)).filter (fun e => e ∉ Bad)
    let img := goodSet.image wt
    rw [← Finset.sum_fiberwise_of_maps_to (s := goodSet) (t := img) (g := wt)
      (fun e he => Finset.mem_image_of_mem wt he)]
    have hfib_le : ∀ d ∈ img,
        ∑ e ∈ goodSet.filter (fun e => wt e = d), (F (unflattenBlocks e) false).toReal ≤
          ((goodSet.filter (fun e => wt e = d)).card : ℝ) * η := by
      intro d hd_img
      rcases Finset.mem_image.mp hd_img with ⟨e₀, he₀, rfl⟩
      have he₀_sp : e₀ ∈ hammingSphere m (t * n) := (Finset.mem_filter.mp he₀).1
      have he₀_good : e₀ ∉ Bad := (Finset.mem_filter.mp he₀).2
      have hcap : ∀ i, wt e₀ i ≤ cap := by
        intro i; by_contra hgt; push Not at hgt; exact he₀_good ⟨i, hgt⟩
      have hdn : ∀ i, wt e₀ i ≤ n := fun i => hammingWeight_le (unflattenBlocks e₀ i)
      have hsum_d : ∑ i : Fin t, wt e₀ i = m := by
        have hw : hammingWeight (flattenBlocks (unflattenBlocks e₀)) = m := by
          rw [flatten_unflatten_eq]; exact mem_hammingSphere.mp he₀_sp
        simpa [wt] using (hammingWeight_flattenBlocks (unflattenBlocks e₀)).symm.trans hw
      have hsame_set : goodSet.filter (fun e => wt e = wt e₀) =
          (hammingSphere m (t * n)).filter (fun e => wt e = wt e₀) := by
        ext e
        simp only [goodSet, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          rintro ⟨i, hi⟩
          rw [h2] at hi
          exact absurd hi (not_lt.mpr (hcap i))
      rw [hsame_set, hfiber (wt e₀) hdn hsum_d]
      have hcard_eq : (((hammingSphere m (t * n)).filter (fun e => wt e = wt e₀)).card : ℝ) =
          ∏ i : Fin t, (n.choose (wt e₀ i) : ℝ) := by
        have h1 := hfiber_bij (wt e₀) hsum_d (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset] at h1
        rw [h1]
        have hnat : ∏ i : Fin t, (hammingSphere (wt e₀ i) n).card =
            ∏ i : Fin t, n.choose (wt e₀ i) :=
          Finset.prod_congr rfl fun i _ => card_hammingSphere (wt e₀ i) n
        exact_mod_cast hnat
      rw [hcard_eq]
      exact mul_le_mul_of_nonneg_left (hblock (wt e₀) hcap hdn)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have hsum_le : ∑ d ∈ img, ∑ e ∈ goodSet.filter (fun e => wt e = d),
          (F (unflattenBlocks e) false).toReal ≤
        (goodSet.card : ℝ) * η := by
      refine (Finset.sum_le_sum hfib_le).trans (le_of_eq ?_)
      rw [← Finset.sum_mul]
      congr 1
      have hcard_part : ∑ d ∈ img, (goodSet.filter (fun e => wt e = d)).card = goodSet.card := by
        simpa using Finset.sum_fiberwise_of_maps_to (s := goodSet) (t := img) (g := wt)
          (f := fun _ => (1 : ℕ)) (fun e he => Finset.mem_image_of_mem wt he)
      exact_mod_cast hcard_part
    have hgood_le : (goodSet.card : ℝ) ≤ ((t * n).choose m : ℝ) := by
      rw [← card_hammingSphere m (t * n)]
      exact_mod_cast Finset.card_filter_le _ _
    calc (∑ d ∈ img, ∑ e ∈ goodSet.filter (fun e => wt e = d),
            (F (unflattenBlocks e) false).toReal) / ((t * n).choose m : ℝ)
        ≤ ((goodSet.card : ℝ) * η) / ((t * n).choose m : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hNpos.le
      _ ≤ (((t * n).choose m : ℝ) * η) / ((t * n).choose m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgood_le hη0) hNpos.le
      _ = η := mul_div_cancel_left₀ η hNpos.ne'

/-- **Finite robustness bound for `amplifyPublicPRC` (`prelims.tex:201-203`)**:
for any channel `E`, any `p ∈ (0, 1]` and `ε ≥ 0`, if on a key subset `Good` the base scheme
decodes `d`-hypergeometric errors with probability at least `α` for all `d ≤ p * n`, and
`τ ≤ α * t`, then the decoding failure probability of `amplifyPublicPRC` under `E` is at most
`Pr[(sk, pk) ∉ Good] + Pr_{x ← {0,1}^{tn}}[|E(x) ⊕ x| > (p - ε) t n] + t * exp(-2 ε² n)`
`+ exp(-2 (α t - τ)² / t)`. -/
theorem amplify_public_robust_finite (base : ZeroBitPublicKeyPRC) (t : ℕ → ℕ) (τ : ℕ → ℝ)
    (lam : ℕ) (ht : 0 < t lam) (hn : 0 < base.codeLen lam)
    (E : BinaryChannel) (Good : Set (base.SK lam × base.PK lam))
    {p ε α : ℝ} (hε : 0 ≤ ε) (hτ : τ lam ≤ α * (t lam : ℝ))
    (hgood : ∀ kp ∈ Good, ∀ (d : ℕ) (hd : d ≤ base.codeLen lam),
      (d : ℝ) ≤ p * (base.codeLen lam : ℝ) →
      α ≤ (((base.encode lam kp.2).bind fun a =>
        (hypergeometricChannel (base.codeLen lam) d hd a).bind fun y =>
          base.decode lam kp.1 y) true).toReal) :
    (Game.failProbability
      (((amplifyPublicPRC base t τ).keyGen lam).bind fun ⟨sk', pk'⟩ =>
        ((amplifyPublicPRC base t τ).encode lam pk').bind fun x =>
          (E (t lam * base.codeLen lam) x).bind fun y =>
            (amplifyPublicPRC base t τ).decode lam sk' y) : ℝ) ≤
      ((base.keyGen lam).toOuterMeasure Goodᶜ).toReal +
      (Game.succProbability
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (t lam * base.codeLen lam) → Bool)).bind
          fun x => (E (t lam * base.codeLen lam) x).map fun y =>
            decide ((p - ε) * ((t lam * base.codeLen lam : ℕ) : ℝ) < (hammingDist x y : ℝ))) : ℝ) +
      (t lam : ℝ) * Real.exp (-2 * ε ^ 2 * (base.codeLen lam : ℝ)) +
      Real.exp (-2 * (α * (t lam : ℝ) - τ lam) ^ 2 / (t lam : ℝ)) := by
  classical
  set T := t lam
  set n := base.codeLen lam
  set N := T * n
  have hNpos : 0 < N := Nat.mul_pos ht hn
  set η_hoeff : ℝ := Real.exp (-2 * (α * (T : ℝ) - τ lam) ^ 2 / (T : ℝ))
  have hη0 : 0 ≤ η_hoeff := (Real.exp_pos _).le
  set B_hyp : ℝ := (T : ℝ) * Real.exp (-2 * ε ^ 2 * (n : ℝ))
  have hB_hyp0 : 0 ≤ B_hyp := by positivity
  set cap : ℕ := Nat.floor (p * (n : ℝ))
  have hkey_equiv : ∀ (sk : base.SK lam) (pk : base.PK lam),
      ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
          ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).map
            (padAndPermute z π)).bind fun x =>
              (E N x).bind fun y => (amplifyPublicPRC base t τ).decode lam (sk, z, π) y) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
        (E N x).bind fun y =>
          let e_out : Fin N → Bool := fun idx => xor (x idx) (y idx)
          (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (hammingWeight e_out) N)
            (hammingSphere_nonempty (hammingWeight_le e_out))).bind fun e_perm =>
            (Cslib.Probability.PMF.pi fun i : Fin T =>
              (base.encode lam pk).bind fun a_i =>
                base.decode lam sk (fun j => xor (a_i j) (unflattenBlocks e_perm i j))).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
    intro sk pk
    have h1 : ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
            ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).map
              (padAndPermute z π)).bind fun x =>
                (E N x).bind fun y => (amplifyPublicPRC base t τ).decode lam (sk, z, π) y) =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
          (Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
              (E N (padAndPermute z π a)).bind fun y =>
                (amplifyPublicPRC base t τ).decode lam (sk, z, π) y := by
      simp only [PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm]
      congr 1; funext π
      rw [PMF.bind_comm]
    rw [h1]
    have hbij_z : ∀ (π : Equiv.Perm (Fin N)) (a : Fin T → Fin n → Bool),
        ((Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun z =>
          (E N (padAndPermute z π a)).bind fun y =>
            (amplifyPublicPRC base t τ).decode lam (sk, z, π) y) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
          (E N x).bind fun y =>
            (Cslib.Probability.PMF.pi fun i : Fin T =>
              base.decode lam sk (fun j => xor (a i j)
                (unflattenBlocks (fun idx => xor (x (π idx)) (y (π idx))) i j))).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
      intro π a
      let φ : (Fin T → Fin n → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun z => padAndPermute z π a
          invFun := fun x i j => xor (a i j) (unflattenBlocks (fun idx => x (π idx)) i j)
          left_inv := fun z => by
            funext i j; simp only [padAndPermute, unflattenBlocks, flattenBlocks,
              Equiv.symm_apply_apply]
            cases a i j <;> cases z i j <;> rfl
          right_inv := fun x => by
            funext idx
            simp only [padAndPermute, unflattenBlocks, flattenBlocks, Prod.mk.eta,
              Equiv.apply_symm_apply]
            cases a ((blockEquiv T n).symm (π.symm idx)).1
              ((blockEquiv T n).symm (π.symm idx)).2 <;> cases x idx <;> rfl }
      refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective φ.bijective fun z => ?_
      congr 1; funext y
      simp only [amplifyPublicPRC]
      congr 1
      refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
      congr 1
      funext j
      have hy : y = fun idx =>
          xor (padAndPermute z π a idx) (xor (padAndPermute z π a idx) (y idx)) := by
        funext idx; cases padAndPermute z π a idx <;> cases y idx <;> rfl
      have hcancel := unpermuteAndUnpad_xor z π a (fun idx => xor (padAndPermute z π a idx) (y idx))
      rw [← hy] at hcancel
      exact congrFun (congrFun hcancel i) j
    simp_rw [hbij_z]
    let K : Equiv.Perm (Fin N) → (Fin T → Fin n → Bool) → (Fin N → Bool) → (Fin N → Bool) →
        PMF Bool := fun π a x y =>
      (Cslib.Probability.PMF.pi fun i : Fin T => base.decode lam sk (fun j => xor (a i j)
        (unflattenBlocks (fun idx => xor (x (π idx)) (y (π idx))) i j))).map
        fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))
    have h2 : ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
          (Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
              (E N x).bind fun y => K π a x y) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
          (E N x).bind fun y =>
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
              ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
                Cslib.Probability.PMF.pi fun i : Fin T => base.decode lam sk (fun j => xor (a i j)
                  (unflattenBlocks (fun idx => xor (x (π idx)) (y (π idx))) i j))).map
                fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
      have hcomm1 : ∀ π : Equiv.Perm (Fin N),
          ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
              (E N x).bind fun y => K π a x y) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
            (E N x).bind fun y =>
              (Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
                K π a x y := fun π => by
        rw [PMF.bind_comm]; congr 1; funext x; rw [PMF.bind_comm]
      simp_rw [hcomm1]; rw [PMF.bind_comm]; congr 1; funext x; rw [PMF.bind_comm]
      congr 1; funext y; congr 1; funext π; exact (PMF.map_bind _ _ _).symm
    change ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
          (Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
              (E N x).bind fun y => K π a x y) = _
    rw [h2]
    congr 1; funext x; congr 1; funext y
    let e_out : Fin N → Bool := fun idx => xor (x idx) (y idx)
    have hperm_step : ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π =>
          ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            Cslib.Probability.PMF.pi fun i : Fin T =>
              base.decode lam sk (fun j => xor (a i j)
                (unflattenBlocks (fun idx => e_out (π idx)) i j))).map
            fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) =
        ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))).map
            (fun π idx => e_out (π idx))).bind fun e_perm =>
          ((Cslib.Probability.PMF.pi fun _ : Fin T => base.encode lam pk).bind fun a =>
            Cslib.Probability.PMF.pi fun i : Fin T =>
              base.decode lam sk (fun j => xor (a i j) (unflattenBlocks e_perm i j))).map
            fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
      symm; exact PMF.bind_map _ _ _
    rw [hperm_step, uniformPerm_apply_eq_uniformSphere e_out]
    congr 1; funext e_perm; congr 1
    ext ws
    rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
    simp_rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
    symm
    calc ∏ i : Fin T,
            ((base.encode lam pk).bind fun a_i =>
              base.decode lam sk fun j => xor (a_i j) (unflattenBlocks e_perm i j)) (ws i)
        = ∏ i : Fin T, ∑ a_i : Fin n → Bool,
            base.encode lam pk a_i *
              base.decode lam sk (fun j => xor (a_i j) (unflattenBlocks e_perm i j)) (ws i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [PMF.bind_apply, tsum_fintype]
      _ = ∑ a : Fin T → Fin n → Bool, ∏ i : Fin T,
            base.encode lam pk (a i) *
              base.decode lam sk (fun j => xor (a i j) (unflattenBlocks e_perm i j)) (ws i) :=
          Fintype.prod_sum _
  have hgood_sphere : ∀ kp ∈ Good, ∀ (m : ℕ) (hm : m ≤ N),
      (m : ℝ) ≤ (p - ε) * (N : ℝ) →
      (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere m N)
          (hammingSphere_nonempty hm)).bind fun e_perm =>
            (Cslib.Probability.PMF.pi fun i : Fin T =>
              (base.encode lam kp.2).bind fun a_i =>
                base.decode lam kp.1 (fun j => xor (a_i j) (unflattenBlocks e_perm i j))).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) false).toReal ≤
        B_hyp + η_hoeff := by
    intro kp hkp m hm hm_le
    let F : (Fin T → Fin n → Bool) → PMF Bool := fun blocks =>
      (Cslib.Probability.PMF.pi fun i : Fin T =>
        (base.encode lam kp.2).bind fun a_i =>
          base.decode lam kp.1 (fun j => xor (a_i j) (blocks i j))).map
        fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))
    have hcond := uniformSphere_block_condition (t := T) (n := n) (m := m) (cap := cap) hm F hη0
      fun d hd_cap hd_n => by
        have hfact : ((Cslib.Probability.PMF.pi fun i : Fin T =>
              Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                (hammingSphere_nonempty (hd_n i))).bind F) =
            (Cslib.Probability.PMF.pi fun i : Fin T =>
              (base.encode lam kp.2).bind fun a_i =>
                (hypergeometricChannel n (d i) (hd_n i) a_i).bind fun y =>
                  base.decode lam kp.1 y).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
          dsimp only [F]
          rw [← PMF.map_bind]
          congr 1
          ext ws
          rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
          simp_rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
          symm
          calc ∏ i : Fin T,
                  ((base.encode lam kp.2).bind fun a_i =>
                    (hypergeometricChannel n (d i) (hd_n i) a_i).bind fun y =>
                      base.decode lam kp.1 y) (ws i)
              = ∏ i : Fin T, ∑ e_i : Fin n → Bool,
                  Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                    (hammingSphere_nonempty (hd_n i)) e_i *
                    ((base.encode lam kp.2).bind fun a_i =>
                      base.decode lam kp.1 (fun j => xor (a_i j) (e_i j))) (ws i) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                have hswap : ((base.encode lam kp.2).bind fun a_i =>
                    (hypergeometricChannel n (d i) (hd_n i) a_i).bind fun y =>
                      base.decode lam kp.1 y) (ws i) =
                    ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                        (hammingSphere_nonempty (hd_n i))).bind fun e_i =>
                      (base.encode lam kp.2).bind fun a_i =>
                        base.decode lam kp.1 (fun j => xor (a_i j) (e_i j))) (ws i) := by
                  simp only [hypergeometricChannel_eq_map, PMF.bind_map, Function.comp_def]
                  rw [PMF.bind_comm]
                rw [hswap, PMF.bind_apply, tsum_fintype]
            _ = ∑ e : Fin T → Fin n → Bool, ∏ i : Fin T,
                  Cslib.Probability.PMF.uniformOfFinset (hammingSphere (d i) n)
                    (hammingSphere_nonempty (hd_n i)) (e i) *
                    ((base.encode lam kp.2).bind fun a_i =>
                      base.decode lam kp.1 (fun j => xor (a_i j) (e i j))) (ws i) :=
                Fintype.prod_sum _
        rw [hfact]
        let q_i : Fin T → PMF Bool := fun i =>
          (base.encode lam kp.2).bind fun a_i =>
            (hypergeometricChannel n (d i) (hd_n i) a_i).bind fun y =>
              base.decode lam kp.1 y
        have hfalse_eq : (((Cslib.Probability.PMF.pi q_i).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) false).toReal =
            ((Cslib.Probability.PMF.pi q_i).toOuterMeasure
              {ws | (hammingWeight ws : ℝ) < τ lam}).toReal := by
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun ws => ?_
          by_cases hws : (hammingWeight ws : ℝ) < τ lam
          · rw [Set.indicator_of_mem (show ws ∈ {ws | (hammingWeight ws : ℝ) < τ lam} from hws)]
            simp [not_le.mpr hws]
          · rw [Set.indicator_of_notMem (show ws ∉ {ws | (hammingWeight ws : ℝ) < τ lam} from hws)]
            simp [not_lt.mp hws]
        rw [hfalse_eq]
        let score : Fin T → Bool → ℝ := fun _ b => if b then 1 else 0
        have hscore : ∀ i b, b ∈ (q_i i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
          intro _ b _; cases b <;> simp [score]
        have hmean_ge : α * (T : ℝ) ≤ ∑ i : Fin T, ∑ b : Bool, ((q_i i) b).toReal * score i b := by
          have h1 : ∀ i : Fin T, α ≤ ∑ b : Bool, ((q_i i) b).toReal * score i b := by
            intro i
            rw [Fintype.sum_bool]
            simp only [score, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
            have hdi_le : (d i : ℝ) ≤ p * (n : ℝ) := by
              have hpn0 : 0 ≤ p * (n : ℝ) := by
                have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
                have hp0 : 0 ≤ p := by nlinarith
                positivity
              exact (Nat.cast_le.mpr (hd_cap i)).trans (Nat.floor_le hpn0)
            exact hgood kp hkp (d i) (hd_n i) hdi_le
          calc α * (T : ℝ) = ∑ _i : Fin T, α := by simp [mul_comm]
            _ ≤ ∑ i : Fin T, ∑ b : Bool, ((q_i i) b).toReal * score i b :=
                Finset.sum_le_sum fun i _ => h1 i
        set μ := ∑ i : Fin T, ∑ b : Bool, ((q_i i) b).toReal * score i b
        set ε' := μ - τ lam
        have hε' : 0 ≤ ε' := by linarith
        have hsub : {ws : Fin T → Bool | (hammingWeight ws : ℝ) < τ lam} ⊆
            {ws | ∑ i : Fin T, score i (ws i) ≤ μ - ε'} := by
          intro ws hws
          simp only [Set.mem_ofPred_eq] at hws ⊢
          rw [show ∑ i : Fin T, score i (ws i) = (hammingWeight ws : ℝ) from
            (hammingWeight_eq_sum ws).symm]
          linarith
        have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub q_i score (bound := 1) (ε := ε')
          (by norm_num) hscore hε'
        have htop : (Cslib.Probability.PMF.pi q_i).toOuterMeasure
            {ws | ∑ i : Fin T, score i (ws i) ≤ μ - ε'} ≠ ⊤ := toOuterMeasure_ne_top _ _
        refine (ENNReal.toReal_mono htop
          ((Cslib.Probability.PMF.pi q_i).toOuterMeasure.mono hsub)).trans
          (hhoeff.trans (Real.exp_le_exp.mpr ?_))
        rw [Fintype.card_fin]
        have hTpos : (0 : ℝ) < T := by exact_mod_cast ht
        have hsq : (α * (T : ℝ) - τ lam) ^ 2 ≤ ε' ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hdiv : -2 * ε' ^ 2 / ((T : ℝ) * 1 ^ 2) = -2 * ε' ^ 2 / (T : ℝ) := by ring
        rw [hdiv]
        exact div_le_div_of_nonneg_right (by linarith) hTpos.le
    have hbad_le : ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere m N)
          (hammingSphere_nonempty hm)).toOuterMeasure
        {e | ∃ i : Fin T, cap < hammingWeight (unflattenBlocks e i)}).toReal ≤ B_hyp := by
      let U := Cslib.Probability.PMF.uniformOfFinset (hammingSphere m N)
        (hammingSphere_nonempty hm)
      have hunion : {e : Fin N → Bool | ∃ i : Fin T, cap < hammingWeight (unflattenBlocks e i)} =
          ⋃ i ∈ (Finset.univ : Finset (Fin T)),
            {e | cap < hammingWeight (unflattenBlocks e i)} := by
        ext e; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]; rfl
      rw [hunion]
      have hsub_add := outerMeasure_iUnion_finset_le U.toOuterMeasure Finset.univ
        (fun i : Fin T => {e : Fin N → Bool | cap < hammingWeight (unflattenBlocks e i)})
      have htop_i : ∀ i : Fin T,
          U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)} ≠ ⊤ :=
        fun _ => toOuterMeasure_ne_top _ _
      have hle_sum : (U.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin T)),
            {e | cap < hammingWeight (unflattenBlocks e i)})).toReal ≤
          ∑ i : Fin T,
            (U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)}).toReal := by
        rw [← ENNReal.toReal_sum fun i _ => htop_i i]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => htop_i i) hsub_add
      refine hle_sum.trans ?_
      have hi_le : ∀ i : Fin T,
          (U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)}).toReal ≤
            Real.exp (-2 * ε ^ 2 * (n : ℝ)) := by
        intro i
        let S_i : Finset (Fin N) := Finset.univ.image fun j : Fin n => blockEquiv T n (i, j)
        have hS_card : S_i.card = n := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
            (Prod.mk.inj ((blockEquiv T n).injective h)).2), Finset.card_univ, Fintype.card_fin]
        have hwt_eq : ∀ e : Fin N → Bool,
            hammingWeight (unflattenBlocks e i) = subsetWeight S_i e := by
          intro e
          rw [hammingWeight_eq_card_filter, subsetWeight_eq_card_filter]
          refine Finset.card_bij (fun j _ => blockEquiv T n (i, j))
            (fun j hj => Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => (Prod.mk.inj ((blockEquiv T n).injective h)).2) ?_
          intro idx hidx
          simp only [Finset.mem_filter, S_i, Finset.mem_image, Finset.mem_univ, true_and] at hidx
          rcases hidx.1 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hidx.2⟩, rfl⟩
        have hlaw_i := hypergeometricSphere_subsetWeight_eq hm S_i
        have hprob_eq : (U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)}).toReal =
            (hypergeometricMeasure N m n).real {k : ℕ | cap < k} := by
          have hnN : n ≤ N := (one_mul n).symm.trans_le (Nat.mul_le_mul_right n ht)
          rw [← toMeasure_hypergeometricPMF N m n hm hnN]
          have hmap_eq : U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)} =
              (U.map (subsetWeight S_i)).toOuterMeasure {k : ℕ | cap < k} := by
            rw [toOuterMeasure_map_eq]; congr 1; ext e; simp [hwt_eq e]
          rw [hmap_eq, hlaw_i]
          have hpmf_eq : hypergeometricPMF N m S_i.card hm
              (by simpa using Finset.card_le_univ S_i) = hypergeometricPMF N m n hm hnN := by
            ext k; rw [hypergeometricPMF_apply, hypergeometricPMF_apply, hS_card]
          rw [hpmf_eq, Measure.real,
            PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
        rw [hprob_eq]
        have hsub_k : {k : ℕ | cap < k} ⊆ {k : ℕ | ((m : ℝ) / N + ε) * n ≤ (k : ℝ)} := by
          intro k hk
          simp only [Set.mem_ofPred_eq] at hk ⊢
          have hk_gt : p * (n : ℝ) < (k : ℝ) := (Nat.lt_floor_add_one _).trans_le (by
            have : cap + 1 ≤ k := hk
            exact_mod_cast this)
          have hm_div : (m : ℝ) / N ≤ p - ε := (div_le_iff₀ (by exact_mod_cast hNpos)).mpr hm_le
          have hle1 : ((m : ℝ) / N + ε) * n ≤ p * n :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
          linarith
        have hmono_m : (hypergeometricMeasure N m n).real {k : ℕ | cap < k} ≤
            (hypergeometricMeasure N m n).real {k : ℕ | ((m : ℝ) / N + ε) * n ≤ (k : ℝ)} := by
          have : IsProbabilityMeasure (hypergeometricMeasure N m n) :=
            isProbabilityMeasure_hypergeometricMeasure hm (by
              calc n = 1 * n := (one_mul n).symm
                _ ≤ T * n := Nat.mul_le_mul_right n ht)
          exact measureReal_mono hsub_k
        exact hmono_m.trans (hypergeometric_hoeffding_upper hm
          (by calc n = 1 * n := (one_mul n).symm
                _ ≤ T * n := Nat.mul_le_mul_right n ht) hNpos hε)
      calc ∑ i : Fin T, (U.toOuterMeasure {e | cap < hammingWeight (unflattenBlocks e i)}).toReal
          ≤ ∑ _i : Fin T, Real.exp (-2 * ε ^ 2 * (n : ℝ)) := Finset.sum_le_sum fun i _ => hi_le i
        _ = B_hyp := by simp [B_hyp]
    exact hcond.trans (add_le_add hbad_le le_rfl)
  rw [Game.coe_failProbability, Game.coe_succProbability]
  set P_chan : ℝ≥0∞ :=
    ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
      (E N x).map fun y =>
        decide ((p - ε) * (N : ℝ) < (hammingDist x y : ℝ))) true
  have houter : (((amplifyPublicPRC base t τ).keyGen lam).bind fun ⟨sk', pk'⟩ =>
        ((amplifyPublicPRC base t τ).encode lam pk').bind fun x =>
          (E N x).bind fun y => (amplifyPublicPRC base t τ).decode lam sk' y) =
      (base.keyGen lam).bind fun kp =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
          (E N x).bind fun y =>
            let e_out : Fin N → Bool := fun idx => xor (x idx) (y idx)
            (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (hammingWeight e_out) N)
              (hammingSphere_nonempty (hammingWeight_le e_out))).bind fun e_perm =>
              (Cslib.Probability.PMF.pi fun i : Fin T =>
                (base.encode lam kp.2).bind fun a_i =>
                  base.decode lam kp.1 (fun j => xor (a_i j) (unflattenBlocks e_perm i j))).map
                fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ)) := by
    simp only [amplifyPublicPRC, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext kp
    simpa only [amplifyPublicPRC, PMF.bind_map, Function.comp_def] using hkey_equiv kp.1 kp.2
  rw [houter, PMF.bind_apply]
  have hgood_kp : ∀ kp ∈ Good,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).bind fun x =>
        (E N x).bind fun y =>
          let e_out : Fin N → Bool := fun idx => xor (x idx) (y idx)
          (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (hammingWeight e_out) N)
            (hammingSphere_nonempty (hammingWeight_le e_out))).bind fun e_perm =>
            (Cslib.Probability.PMF.pi fun i : Fin T =>
              (base.encode lam kp.2).bind fun a_i =>
                base.decode lam kp.1 (fun j => xor (a_i j) (unflattenBlocks e_perm i j))).map
              fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) false ≤
        P_chan + ENNReal.ofReal (B_hyp + η_hoeff) := by
    intro kp hkp
    rw [PMF.bind_apply]
    have hstep_x : ∀ x : Fin N → Bool,
        (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) x) *
          ((E N x).bind fun y =>
            let e_out : Fin N → Bool := fun idx => xor (x idx) (y idx)
            (Cslib.Probability.PMF.uniformOfFinset (hammingSphere (hammingWeight e_out) N)
              (hammingSphere_nonempty (hammingWeight_le e_out))).bind fun e_perm =>
              (Cslib.Probability.PMF.pi fun i : Fin T =>
                (base.encode lam kp.2).bind fun a_i =>
                  base.decode lam kp.1 (fun j => xor (a_i j) (unflattenBlocks e_perm i j))).map
                fun ws => decide (τ lam ≤ (hammingWeight ws : ℝ))) false ≤
          (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) x) *
            (((E N x).map fun y => decide ((p - ε) * (N : ℝ) < (hammingDist x y : ℝ))) true +
              ENNReal.ofReal (B_hyp + η_hoeff)) := by
      intro x
      refine mul_le_mul le_rfl ?_ zero_le zero_le
      rw [PMF.bind_apply, PMF.map_apply]
      let bad : (Fin N → Bool) → Bool := fun y =>
        decide ((p - ε) * (N : ℝ) < (hammingDist x y : ℝ))
      calc ∑' y, E N x y * _
          ≤ ∑' y, ((if true = bad y then E N x y else 0) +
              E N x y * ENNReal.ofReal (B_hyp + η_hoeff)) := by
            refine tsum_le_tsum fun y => ?_
            have hwt_dist := hammingWeight_xor_eq_hammingDist x y
            by_cases hgt : (p - ε) * (N : ℝ) < (hammingDist x y : ℝ)
            · simp only [bad, hgt, decide_true, ↓reduceIte]
              exact (mul_le_mul le_rfl (PMF.coe_le_one _ _) zero_le zero_le).trans
                ((mul_one _).le.trans le_self_add)
            · simp only [bad, hgt, decide_false, Bool.true_eq_false, ↓reduceIte, zero_add]
              refine mul_le_mul le_rfl ?_ zero_le zero_le
              rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal <| hgood_sphere kp hkp
                (hammingWeight fun idx => xor (x idx) (y idx)) (hammingWeight_le _)
                (by rw [hwt_dist]; exact not_lt.mp hgt)
        _ = (∑' y, if true = bad y then E N x y else 0) +
              ∑' y, E N x y * ENNReal.ofReal (B_hyp + η_hoeff) := tsum_add
        _ = _ := by
            rw [ENNReal.tsum_mul_right, (E N x).tsum_coe, one_mul]
            congr 1; refine tsum_congr fun y => ?_
            by_cases h : true = bad y <;> simp [bad, h]
    calc ∑' x, (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) x) * _
        ≤ ∑' x, ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) x) *
              ((E N x).map fun y => decide ((p - ε) * (N : ℝ) < (hammingDist x y : ℝ))) true +
            (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) x) *
              ENNReal.ofReal (B_hyp + η_hoeff)) :=
          tsum_le_tsum fun x => (hstep_x x).trans (le_of_eq (mul_add _ _ _))
      _ = P_chan + ENNReal.ofReal (B_hyp + η_hoeff) := by
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← PMF.bind_apply]
  have htop_c : (base.keyGen lam).toOuterMeasure Goodᶜ ≠ ⊤ := toOuterMeasure_ne_top _ _
  have htop_p : P_chan ≠ ⊤ := PMF.apply_ne_top _ _
  have htop_rhs : (base.keyGen lam).toOuterMeasure Goodᶜ + P_chan +
      ENNReal.ofReal (B_hyp + η_hoeff) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨htop_c, htop_p⟩, ENNReal.ofReal_ne_top⟩
  refine (ENNReal.toReal_mono htop_rhs ?_).trans (le_of_eq ?_)
  · calc ∑' kp, base.keyGen lam kp * _
        ≤ ∑' kp, (Goodᶜ.indicator (base.keyGen lam) kp +
            base.keyGen lam kp * (P_chan + ENNReal.ofReal (B_hyp + η_hoeff))) := by
          refine tsum_le_tsum fun kp => ?_
          by_cases hkp : kp ∈ Good
          · simp only [Set.indicator_of_notMem (show kp ∉ Goodᶜ from not_not.mpr hkp), zero_add]
            exact mul_le_mul le_rfl (hgood_kp kp hkp) zero_le zero_le
          · rw [Set.indicator_of_mem (show kp ∈ Goodᶜ from hkp)]
            exact (mul_le_mul le_rfl (PMF.coe_le_one _ _) zero_le zero_le).trans
              ((mul_one _).le.trans le_self_add)
      _ = (base.keyGen lam).toOuterMeasure Goodᶜ + P_chan + ENNReal.ofReal (B_hyp + η_hoeff) := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
            (base.keyGen lam).tsum_coe, one_mul, add_assoc]
  · rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htop_c, htop_p⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add htop_c htop_p, ENNReal.toReal_ofReal (add_nonneg hB_hyp0 hη0)]
    ring

/-! ### Lemma 2.18 (`lem: amplify_public`, `prelims.tex:164-208`) -/

/-- **Lemma 2.18 (`lem: amplify_public`, `prelims.tex:164-208`)**:
given a zero-bit public-key base scheme with `Negligible (fun λ => exp (-2 ε² n(λ)))`,
a `1 - negl(λ)` fraction of keys that decode `d`-hypergeometric errors (`d ≤ p * n(λ)`) with
probability `≥ α(λ)` and accept uniform words with probability `≤ δ(λ)`, where
`α(λ) - δ(λ) ≥ 1 / λ^c` eventually, the explicit repetition scheme `amplifyPublicPRC` with
`t(λ) = (λ + 1)^(2 c + 1)` and threshold `τ(λ) = t(λ) * (α(λ) + δ(λ)) / 2` is a zero-bit
`(1 - negl, 1 - negl, ErrorClass)`-public-key PRC robust to every `(p - ε)`-bounded channel. -/
theorem amplify_public (base : ZeroBitPublicKeyPRC)
    (α δ : ℕ → ℝ) (p ε : ℝ) (c : ℕ) (hε : 0 < ε)
    (hlen_pos : ∀ lam, 0 < base.codeLen lam)
    (hlen_neg : Negligible fun lam =>
      Real.toNNReal (Real.exp (-2 * ε ^ 2 * (base.codeLen lam : ℝ))))
    (hgap : ∀ᶠ lam : ℕ in Filter.atTop, 1 / ((lam : ℝ) ^ c) ≤ α lam - δ lam)
    (Good : ∀ lam, Set (base.SK lam × base.PK lam))
    (hGood_mass : Negligible fun lam =>
      Real.toNNReal ((base.keyGen lam).toOuterMeasure (Good lam)ᶜ).toReal)
    (hrob : ∀ lam, ∀ kp ∈ Good lam, ∀ (d : ℕ) (hd : d ≤ base.codeLen lam),
      (d : ℝ) ≤ p * (base.codeLen lam : ℝ) →
      α lam ≤ (((base.encode lam kp.2).bind fun a =>
        (hypergeometricChannel (base.codeLen lam) d hd a).bind fun y =>
          base.decode lam kp.1 y) true).toReal)
    (hsnd : ∀ lam, ∀ kp ∈ Good lam,
      (((Cslib.Probability.PMF.uniformOfFintype (Fin (base.codeLen lam) → Bool)).bind
        (base.decode lam kp.1)) true).toReal ≤ δ lam) :
    let t : ℕ → ℕ := fun lam => (lam + 1) ^ (2 * c + 1)
    let τ : ℕ → ℝ := fun lam => (t lam : ℝ) * (α lam + δ lam) / 2
    let amp := amplifyPublicPRC base t τ
    (∀ E : BinaryChannel, IsPBoundedChannel (p - ε) E → amp.IsRobust E) ∧
    amp.IsSound ∧
    (∀ (q : ℕ → ℕ)
      (AdmBase : (∀ lam, base.PK lam × (Fin (q lam * t lam) → Fin (base.codeLen lam) → Bool) →
        PMF Bool) → Prop)
      (AdmAmp : (∀ lam, amp.PK lam × (Fin (q lam) → Fin (amp.codeLen lam) → Bool) →
        PMF Bool) → Prop)
      (ErrorClass : (ℕ → ℝ≥0) → Prop),
      EnsembleIndistinguishable (base.multiSampleReal (fun l => q l * t l))
        (base.multiSampleUniform (fun l => q l * t l)) AdmBase ErrorClass →
      (∀ B, AdmAmp B →
        AdmBase (fun lam x => (amplifyPostprocess base t q lam x).bind (B lam))) →
      EnsembleIndistinguishable (amp.multiSampleReal q) (amp.multiSampleUniform q)
        AdmAmp ErrorClass) := by
  intro t τ amp
  have ht_pos : ∀ lam, 0 < t lam := fun lam => Nat.pow_pos (Nat.succ_pos lam)
  have ht_poly : Cslib.PolynomiallyBounded t := by
    change Cslib.PolynomiallyBounded (fun lam => (lam + 1) ^ (2 * c + 1))
    fun_prop
  have hexp_gap_neg : Negligible fun lam =>
      Real.toNNReal (Real.exp (-2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ))) := by
    have hlin := negligible_exp_neg_of_linear
      (f := fun lam => 2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ))
      (c := (1 / 2 : ℝ)) (by norm_num) ?_
    · convert hlin using 1; funext lam; congr 2; ring
    refine (hgap.and (Filter.eventually_ge_atTop 1)).mono fun lam ⟨hg, hlam1⟩ => ?_
    have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
    have ht_ge : (lam : ℝ) ^ (2 * c + 1) ≤ (t lam : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ lam) (2 * c + 1)
    have hTpos : (0 : ℝ) < t lam := by exact_mod_cast ht_pos lam
    rw [show 2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ) =
      (α lam - δ lam) ^ 2 * (t lam : ℝ) / 2 by field_simp]
    have hsq : (1 / (lam : ℝ) ^ c) ^ 2 ≤ (α lam - δ lam) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg 2
    have h1 : (1 / (lam : ℝ) ^ c) ^ 2 * (lam : ℝ) ^ (2 * c + 1) = (lam : ℝ) := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm c 2, pow_succ, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero _ hlam_pos.ne'), one_mul]
    have hprod2 : (lam : ℝ) ≤ (α lam - δ lam) ^ 2 * (t lam : ℝ) := by
      calc (lam : ℝ) = (1 / (lam : ℝ) ^ c) ^ 2 * (lam : ℝ) ^ (2 * c + 1) := h1.symm
        _ ≤ (1 / (lam : ℝ) ^ c) ^ 2 * (t lam : ℝ) := mul_le_mul_of_nonneg_left ht_ge (by positivity)
        _ ≤ (α lam - δ lam) ^ 2 * (t lam : ℝ) := mul_le_mul_of_nonneg_right hsq hTpos.le
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    have hlen_ge : ∀ lam, lam ≤ t lam * base.codeLen lam := fun lam =>
      (Nat.le_succ lam).trans <| (Nat.le_self_pow (by omega) (lam + 1)).trans <|
        Nat.le_mul_of_pos_right _ (hlen_pos lam)
    have hchan_neg : Negligible fun lam => Game.succProbability <|
        (Cslib.Probability.PMF.uniformOfFintype (Fin (t lam * base.codeLen lam) → Bool)).bind
          fun x => (E (t lam * base.codeLen lam) x).map fun y =>
            decide ((p - ε) * ((t lam * base.codeLen lam : ℕ) : ℝ) < (hammingDist x y : ℝ)) := by
      refine Negligible.comp_of_polynomial_bound hE
        (index := fun lam => t lam * base.codeLen lam) (bound := fun m => m)
        (Filter.tendsto_atTop_mono hlen_ge Filter.tendsto_id)
        (by fun_prop) (Filter.Eventually.of_forall hlen_ge)
    have ht_hyp_neg : Negligible fun lam =>
        (t lam : ℝ≥0) * Real.toNNReal (Real.exp (-2 * ε ^ 2 * (base.codeLen lam : ℝ))) :=
      hlen_neg.polynomiallyBounded_mul ht_poly
    have hsum_neg : Negligible fun lam =>
        Real.toNNReal ((base.keyGen lam).toOuterMeasure (Good lam)ᶜ).toReal +
        Game.succProbability
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (t lam * base.codeLen lam) → Bool)).bind
            fun x => (E (t lam * base.codeLen lam) x).map fun y =>
              decide ((p - ε) * ((t lam * base.codeLen lam : ℕ) : ℝ) < (hammingDist x y : ℝ))) +
        (t lam : ℝ≥0) * Real.toNNReal (Real.exp (-2 * ε ^ 2 * (base.codeLen lam : ℝ))) +
        Real.toNNReal (Real.exp (-2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ))) :=
      ((hGood_mass.add hchan_neg).add ht_hyp_neg).add hexp_gap_neg
    rw [ZeroBitPublicKeyPRC.isRobust_iff, negligible_iff_coe]
    rw [negligible_iff_coe] at hsum_neg
    intro d
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hsum_neg d)
    refine hgap.mono fun lam hg => ?_
    have hτ_le : τ lam ≤ α lam * (t lam : ℝ) := by
      have hpos : 0 ≤ α lam - δ lam := (by positivity : (0 : ℝ) ≤ 1 / (lam : ℝ) ^ c).trans hg
      have hT : (0 : ℝ) ≤ t lam := Nat.cast_nonneg _
      dsimp only [τ]; nlinarith
    have hfin := amplify_public_robust_finite base t τ lam (ht_pos lam) (hlen_pos lam) E
      (Good lam) hε.le hτ_le (hrob lam)
    have hdiff : α lam * (t lam : ℝ) - τ lam = (α lam - δ lam) * (t lam : ℝ) / 2 := by
      dsimp only [τ]; ring
    rw [hdiff] at hfin
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ ENNReal.toReal_nonneg, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hfin (pow_nonneg (Nat.cast_nonneg lam) d)
  · let bound : ℕ → ℝ≥0 := fun lam =>
      if δ lam * (t lam : ℝ) ≤ τ lam then
        Real.toNNReal ((base.keyGen lam).toOuterMeasure (Good lam)ᶜ).toReal +
        Real.toNNReal (Real.exp (-2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ)))
      else 1
    refine ⟨bound, ?_, ?_⟩
    · have hadd : Negligible fun lam =>
          Real.toNNReal ((base.keyGen lam).toOuterMeasure (Good lam)ᶜ).toReal +
          Real.toNNReal (Real.exp (-2 * ((α lam - δ lam) * (t lam : ℝ) / 2) ^ 2 / (t lam : ℝ))) :=
        hGood_mass.add hexp_gap_neg
      rw [negligible_iff_coe] at hadd ⊢
      intro d
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hadd d)
      refine hgap.mono fun lam hg => ?_
      have hcond : δ lam * (t lam : ℝ) ≤ τ lam := by
        have hpos : 0 ≤ α lam - δ lam := (by positivity : (0 : ℝ) ≤ 1 / (lam : ℝ) ^ c).trans hg
        dsimp only [τ]; nlinarith [Nat.cast_nonneg (α := ℝ) (t lam)]
      simp [bound, hcond]
    · intro lam x
      by_cases hcond : δ lam * (t lam : ℝ) ≤ τ lam
      · simp only [bound, hcond, ↓reduceIte]
        have hfin := amplify_public_sound_finite base t τ lam (Good lam) (δ lam) hcond (hsnd lam) x
        rw [show τ lam - δ lam * (t lam : ℝ) = (α lam - δ lam) * (t lam : ℝ) / 2 by
          dsimp only [τ]; ring] at hfin
        rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
          Real.coe_toNNReal _ (Real.exp_pos _).le]
        exact hfin
      · simp only [bound, hcond, ↓reduceIte]; exact Game.succProbability_le_one _
  · exact fun q AdmBase AdmAmp ErrorClass hbase hclosed =>
      amplify_public_pseudorandom base t τ q hbase hclosed

end Papers.arxiv_2409_07580
