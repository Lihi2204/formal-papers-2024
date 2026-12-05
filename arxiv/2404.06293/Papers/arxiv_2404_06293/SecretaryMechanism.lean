module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.SecretaryAlgo
public import Papers.arxiv_2404_06293.SecretaryCore
public import Papers.arxiv_2404_06293.SecretaryDummy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: 4e-Approximation Truthful Mechanism (Approximation Analysis)

Algorithm 4 (`algo:secretary_farsighted_mechanism`) and Theorem 5
(`thm:secretary_farsighted_mechanism`, both the finite-`n` guarantee and the exact non-asymptotic
`4e`-approximation for every `n ≥ 1` via the dummy-agent Multinomial limit) from Section 4.3 of
Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent
Values* (`arXiv:2404.06293`). Truthfulness (Lemma 4) lives in `SecretaryMechTruthful.lean`.

## Main definitions

- `secretaryMechBest`, `secretaryMechStoppingTime`, `secretaryMechWelfare`,
  `secretaryMechExpectedWelfare`, `secretaryMechSampleCutoff`, `secretaryMechObsCutoff`:
  Algorithm 4 (`algo:secretary_farsighted_mechanism`, `main.tex:629-639`).
- `secretaryMechMultinomialExpectedWelfare`: exact `M → ∞` dummy-agent limit with
  `Multinomial(n; 1/2, 1/(2e), 1/2 - 1/(2e))` cutoffs (`main.tex:520,683`).

## Main results

- `secretaryMech_finite_bound`: finite-`n` guarantee of Theorem 5 (`main.tex:641-682`),
  `(1 / (4e) - 1 / (2n)) * OPT ≤ E[ALG_myopic]`.
- `secretaryMechMultinomial_four_e_competitive`: exact non-asymptotic `4e`-approximation of
  Theorem 5 for every `n ≥ 1` via the dummy-agent limit (`main.tex:641-685`), with farsighted
  corollary `secretaryMechMultinomial_farsighted_four_e_competitive`.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Algorithm 4: Sample-and-stop secretary mechanism -/

/-- Sample-phase cutoff `t₀ = ⌊n / 2⌋` of Algorithm 4 (`main.tex:630,654`). -/
public def secretaryMechSampleCutoff (n : ℕ) : ℕ :=
  n / 2

/-- Observation-phase cutoff `t₁ = ⌊n / 2⌋ + ⌊n / (2e)⌋` of Algorithm 4 (`main.tex:630,654`). -/
public noncomputable def secretaryMechObsCutoff (n : ℕ) : ℕ :=
  n / 2 + ⌊(n : ℝ) / (2 * Real.exp 1)⌋₊

/-- The set of agents arriving at positions `t₀, ..., t` under arrival ordering `σ`. -/
public def arrivedAfter {n : ℕ} (σ : Equiv.Perm (Fin n)) (t0 : ℕ) (t : Fin n) :
    Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ t0 ≤ j.val ∧ j ≤ t).image σ

/-- Whenever `t0 ≤ t.val`, `arrivedAfter σ t0 t` contains `σ t` and is nonempty. -/
public theorem arrivedAfter_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) {t0 : ℕ} {t : Fin n}
    (ht : t0 ≤ t.val) : (arrivedAfter σ t0 t).Nonempty :=
  ⟨σ t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, le_rfl⟩, rfl⟩⟩

/-- The selector `best_R(S) = argmax_{a ∈ S} v_a(s_{R ∪ {a}})` of Algorithm 4 (`main.tex:656`),
breaking ties consistently by agent identity. -/
public noncomputable def secretaryMechBest {n : ℕ} (R : Finset (Fin n))
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) : Fin n :=
  bestBy (fun a ↦ v a (restrictSignal s (insert a R))) S hS

/-- Lift `secretaryMechBest R v s` to nonempty subsets of `{a : Fin n // a ∉ R}`. -/
private noncomputable def secretaryMechBestSub {n : ℕ} (R : Finset (Fin n))
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n))
    (S : Finset {a : Fin n // a ∉ R}) (hS : S.Nonempty) : {a : Fin n // a ∉ R} :=
  bestBy (fun a : {a : Fin n // a ∉ R} ↦ v a.1 (restrictSignal s (insert a.1 R))) S hS

/-- Suffix arrival bijection `Fin (n - t0) ≃ {a : Fin n // a ∉ arrivedPrefix σ t0}`. -/
private def suffixEquiv {n : ℕ} {t0 : ℕ} (σ : Equiv.Perm (Fin n)) (ht0 : t0 ≤ n) :
    Fin (n - t0) ≃ {a : Fin n // a ∉ arrivedPrefix σ t0} where
  toFun j :=
    ⟨σ ⟨t0 + j.val, by omega⟩, fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      have hlt : i.val < t0 := (Finset.mem_filter.mp hi).2
      have hval := congrArg Fin.val (σ.injective heq)
      dsimp at hval; omega⟩
  invFun a :=
    let i := σ.symm a.1
    have hi : t0 ≤ i.val := by
      by_contra hlt
      push Not at hlt
      exact a.2 (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σ.apply_symm_apply a.1⟩)
    ⟨i.val - t0, by omega⟩
  left_inv j := by
    apply Fin.ext
    change (σ.symm (σ ⟨t0 + j.val, _⟩)).val - t0 = j.val
    simp
  right_inv a := by
    apply Subtype.ext
    have hi : t0 ≤ (σ.symm a.1).val := by
      by_contra hlt
      push Not at hlt
      exact a.2 (Finset.mem_image.mpr
        ⟨σ.symm a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σ.apply_symm_apply a.1⟩)
    have heq : (⟨t0 + ((σ.symm a.1).val - t0), by omega⟩ : Fin n) = σ.symm a.1 :=
      Fin.ext (by dsimp; omega)
    change σ ⟨t0 + ((σ.symm a.1).val - t0), _⟩ = a.1
    rw [heq, σ.apply_symm_apply]

/-- Stopping time of Algorithm 4 (`algo:secretary_farsighted_mechanism`, `main.tex:629-639`) with
sample-phase cutoff `t0` and observation-phase cutoff `t1`: starts running `best_{A_{t0}}` at
position `t0`, skipping the next `t1 - t0` agents before accepting the first record. -/
public noncomputable def secretaryMechStoppingTime {n : ℕ} (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n))
    (σ : Equiv.Perm (Fin n)) : Option (Fin n) :=
  if ht0 : t0 ≤ n then
    match bestStoppingTime (t1 - t0) (secretaryMechBestSub (arrivedPrefix σ t0) v s)
        (suffixEquiv σ ht0) with
    | none => none
    | some j => some ⟨t0 + j.val, by omega⟩
  else
    none

/-- Realized welfare (myopic or farsighted) of Algorithm 4 under arrival ordering `σ`
(`main.tex:665`). -/
public noncomputable def secretaryMechWelfare {n : ℕ} (mode : AgentMode) (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ≥0 :=
  match secretaryMechStoppingTime t0 t1 v s σ with
  | none => 0
  | some t =>
    match mode with
    | .myopic => v (σ t) (restrictSignal s (arrivedSet σ t))
    | .farsighted => v (σ t) s

/-- Expected welfare of Algorithm 4 with cutoffs `(t0, t1)` over uniformly random arrival
orderings. -/
public noncomputable def secretaryMechExpectedWelfare {n : ℕ} (mode : AgentMode) (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) : ℝ :=
  uniformPermExpect fun σ ↦ (secretaryMechWelfare mode t0 t1 v s σ : ℝ)

/-- Expected welfare of Algorithm 4 is always nonnegative. -/
public theorem secretaryMechExpectedWelfare_nonneg {n : ℕ} (mode : AgentMode) (t0 t1 : ℕ)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    0 ≤ secretaryMechExpectedWelfare mode t0 t1 v s :=
  uniformEquivExpect_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- For monotone valuations, farsighted expected welfare dominates myopic expected welfare
(`main.tex:665`). -/
public theorem secretaryMechExpectedWelfare_myopic_le_farsighted {n : ℕ} (t0 t1 : ℕ)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a)) (s : SignalProfile (Fin n)) :
    secretaryMechExpectedWelfare .myopic t0 t1 v s ≤
      secretaryMechExpectedWelfare .farsighted t0 t1 v s := by
  refine uniformEquivExpect_mono fun σ ↦ ?_
  unfold secretaryMechWelfare
  cases secretaryMechStoppingTime t0 t1 v s σ with
  | none => exact le_rfl
  | some t => exact NNReal.coe_le_coe.mpr (hmono (σ t) (restrictSignal_le s _))

/-- Image of `arrivedSet (suffixEquiv σ ht0) j` under `Subtype.val` equals
`arrivedAfter σ t0 ⟨t0 + j.val, _⟩`. -/
private theorem image_val_arrivedSet_suffixEquiv {n t0 : ℕ} (σ : Equiv.Perm (Fin n)) (ht0 : t0 ≤ n)
    (j : Fin (n - t0)) :
    (arrivedSet (suffixEquiv σ ht0) j).image Subtype.val =
      arrivedAfter σ t0 ⟨t0 + j.val, by omega⟩ := by
  ext a
  simp only [arrivedAfter, Finset.mem_image, mem_arrivedSet, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let i := (suffixEquiv σ ht0).symm x
    have hi : i ≤ j := hx
    have hσi : σ ⟨t0 + i.val, by omega⟩ = x.1 :=
      congrArg Subtype.val ((suffixEquiv σ ht0).apply_symm_apply x)
    exact ⟨⟨t0 + i.val, by omega⟩, ⟨by dsimp; omega, Fin.le_def.mpr (by
      have := Fin.le_def.mp hi; dsimp; omega)⟩, hσi⟩
  · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
    have hle : l.val ≤ t0 + j.val := Fin.le_def.mp hl2
    let i : Fin (n - t0) := ⟨l.val - t0, by omega⟩
    refine ⟨suffixEquiv σ ht0 i, ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact Fin.le_def.mpr (by dsimp [i]; omega)
    · change σ ⟨t0 + (l.val - t0), _⟩ = σ l
      congr 1; apply Fin.ext; dsimp; omega

/-- Agreement between subtype `secretaryMechBestSub` and `secretaryMechBest`. -/
private theorem secretaryMechBestSub_val_eq {n : ℕ} (R : Finset (Fin n))
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n))
    (S : Finset {a : Fin n // a ∉ R}) (hS : S.Nonempty) :
    (secretaryMechBestSub R v s S hS).1 =
      secretaryMechBest R v s (S.image Subtype.val) (hS.image Subtype.val) := by
  unfold secretaryMechBest
  rw [eq_bestBy_iff]
  have hmem := bestBy_mem (fun a : {a : Fin n // a ∉ R} ↦ v a.1 (restrictSignal s (insert a.1 R)))
    S hS
  refine ⟨Finset.mem_image.mpr ⟨_, hmem, rfl⟩, fun b hb hne ↦ ?_⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  have hne' : y ≠ secretaryMechBestSub R v s S hS := fun h ↦ hne (congrArg Subtype.val h)
  have hspec := (eq_bestBy_iff (fun a : {a : Fin n // a ∉ R} ↦
    v a.1 (restrictSignal s (insert a.1 R))) hS (a := secretaryMechBestSub R v s S hS)).mp rfl
  rcases hspec.2 y hy hne' with hlt | ⟨heq, hlt⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hlt⟩

/-- Explicit characterization of `secretaryMechStoppingTime`: when `t0 ≤ t1`, it stops at `t` iff
`t1 ≤ t.val`, `σ t = secretaryMechBest (arrivedPrefix σ t0) v s (arrivedAfter σ t0 t)`, and no
earlier `t' < t` satisfies both conditions (`main.tex:631-634,654-657`). -/
public theorem secretaryMechStoppingTime_eq_some_iff {n t0 t1 : ℕ} (ht01 : t0 ≤ t1)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (σ : Equiv.Perm (Fin n))
    (t : Fin n) :
    secretaryMechStoppingTime t0 t1 v s σ = some t ↔
      (∃ ht1 : t1 ≤ t.val,
        σ t = secretaryMechBest (arrivedPrefix σ t0) v s (arrivedAfter σ t0 t)
          (arrivedAfter_nonempty σ (ht01.trans ht1))) ∧
      ∀ t' : Fin n, t' < t →
        ¬ (∃ ht1' : t1 ≤ t'.val,
          σ t' = secretaryMechBest (arrivedPrefix σ t0) v s (arrivedAfter σ t0 t')
            (arrivedAfter_nonempty σ (ht01.trans ht1'))) := by
  have hbest_iff : ∀ (ht0 : t0 ≤ n) (j : Fin (n - t0)),
      suffixEquiv σ ht0 j =
        secretaryMechBestSub (arrivedPrefix σ t0) v s (arrivedSet (suffixEquiv σ ht0) j)
          (arrivedSet_nonempty (suffixEquiv σ ht0) j) ↔
      σ ⟨t0 + j.val, by omega⟩ =
        secretaryMechBest (arrivedPrefix σ t0) v s
          (arrivedAfter σ t0 ⟨t0 + j.val, by omega⟩)
          (arrivedAfter_nonempty σ (by dsimp; omega)) := fun ht0 j ↦ by
    rw [Subtype.ext_iff, secretaryMechBestSub_val_eq]
    have himg := image_val_arrivedSet_suffixEquiv σ ht0 j
    change σ ⟨t0 + j.val, by omega⟩ = _ ↔ _
    constructor <;> intro h <;> simpa only [himg] using h
  unfold secretaryMechStoppingTime
  by_cases ht0 : t0 ≤ n
  · simp only [ht0, ↓reduceDIte]
    cases hB : bestStoppingTime (t1 - t0) (secretaryMechBestSub (arrivedPrefix σ t0) v s)
        (suffixEquiv σ ht0) with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨⟨ht1, hbt⟩, hmin⟩
      let j : Fin (n - t0) := ⟨t.val - t0, by omega⟩
      have htj : (⟨t0 + j.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp [j]; omega)
      have hsome : bestStoppingTime (t1 - t0) (secretaryMechBestSub (arrivedPrefix σ t0) v s)
          (suffixEquiv σ ht0) = some j := by
        rw [bestStoppingTime_eq_some_iff]
        refine ⟨⟨by dsimp [j]; omega, (hbest_iff ht0 j).mpr (by simpa only [htj] using hbt)⟩,
          fun j' hj' ↦ ?_⟩
        rintro ⟨hj1', hbj'⟩
        have ht_lt : (⟨t0 + j'.val, by omega⟩ : Fin n) < t :=
          Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hj'; dsimp [j] at this; omega)
        exact hmin ⟨t0 + j'.val, by omega⟩ ht_lt
          ⟨by dsimp; omega, (hbest_iff ht0 j').mp hbj'⟩
      rw [hB] at hsome
      cases hsome
    | some j =>
      have hspec := (bestStoppingTime_eq_some_iff (t1 - t0)
        (secretaryMechBestSub (arrivedPrefix σ t0) v s) (suffixEquiv σ ht0) j).mp hB
      simp only [Option.some.injEq]
      constructor
      · intro hteq
        subst hteq
        refine ⟨⟨by dsimp; omega, (hbest_iff ht0 j).mp hspec.1.2⟩, fun t' ht' ↦ ?_⟩
        rintro ⟨ht1', hbt'⟩
        let j' : Fin (n - t0) := ⟨t'.val - t0, by omega⟩
        have htj' : (⟨t0 + j'.val, by omega⟩ : Fin n) = t' := Fin.ext (by dsimp [j']; omega)
        have hlt : j' < j := Fin.lt_def.mpr (by
          have := Fin.lt_def.mp ht'; dsimp [j'] at *; omega)
        exact hspec.2 j' hlt
          ⟨by dsimp [j']; omega, (hbest_iff ht0 j').mpr (by simpa only [htj'] using hbt')⟩
      · rintro ⟨⟨ht1, hbt⟩, hmin⟩
        let j' : Fin (n - t0) := ⟨t.val - t0, by omega⟩
        have htj' : (⟨t0 + j'.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp [j']; omega)
        have hj'_good : t1 - t0 ≤ j'.val ∧ suffixEquiv σ ht0 j' =
            secretaryMechBestSub (arrivedPrefix σ t0) v s (arrivedSet (suffixEquiv σ ht0) j')
              (arrivedSet_nonempty (suffixEquiv σ ht0) j') :=
          ⟨by dsimp [j']; omega, (hbest_iff ht0 j').mpr (by simpa only [htj'] using hbt)⟩
        have hle1 : j ≤ j' := by
          by_contra hlt; push Not at hlt; exact hspec.2 j' hlt hj'_good
        have hle2 : j' ≤ j := by
          by_contra hlt; push Not at hlt
          have ht_lt : (⟨t0 + j.val, by omega⟩ : Fin n) < t :=
            Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; dsimp [j'] at *; omega)
          exact hmin ⟨t0 + j.val, by omega⟩ ht_lt ⟨by dsimp; omega, (hbest_iff ht0 j).mp hspec.1.2⟩
        have hjj' : j = j' := le_antisymm hle1 hle2
        rw [hjj']; exact htj'
  · simp only [ht0, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨⟨ht1, -⟩, -⟩
    omega

/-! ### Prefix-suffix permutation factorization and Theorem 5 -/

/-- Factoring permutations `σ : Perm (Fin n)` with `arrivedPrefix σ t0 = R` into
`(Fin t0 ≃ R) × (Fin (n - t0) ≃ {a : Fin n // a ∉ R})`. -/
private def equivSplitArrivedPrefix {n t0 : ℕ} (ht0 : t0 ≤ n) (R : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // arrivedPrefix σ t0 = R} ≃
      (Fin t0 ≃ R) × (Fin (n - t0) ≃ {a : Fin n // a ∉ R}) where
  toFun σ :=
    ( { toFun := fun i ↦
          ⟨σ.1 ⟨i.val, by omega⟩, by
            have hmem : σ.1 ⟨i.val, by omega⟩ ∈ arrivedPrefix σ.1 t0 :=
              Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
            exact Eq.mp (congrArg (fun T ↦ σ.1 ⟨i.val, by omega⟩ ∈ T) σ.2) hmem⟩
        invFun := fun x ↦
          let l := σ.1.symm x.1
          have hl : l.val < t0 := by
            have hx : x.1 ∈ arrivedPrefix σ.1 t0 :=
              Eq.mp (congrArg (fun T ↦ x.1 ∈ T) σ.2.symm) x.2
            rcases Finset.mem_image.mp hx with ⟨l', hl', heq⟩
            have hll' : l = l' := σ.1.injective (by simp [l, heq])
            rw [hll']; exact (Finset.mem_filter.mp hl').2
          ⟨l.val, hl⟩
        left_inv := fun i ↦ by
          apply Fin.ext; change (σ.1.symm (σ.1 ⟨i.val, _⟩)).val = i.val; simp
        right_inv := fun x ↦ by
          apply Subtype.ext; change σ.1 ⟨(σ.1.symm x.1).val, _⟩ = x.1; simp },
      { toFun := fun j ↦
          ⟨σ.1 ⟨t0 + j.val, by omega⟩, by
            have hnot := (suffixEquiv σ.1 ht0 j).2
            exact Eq.mp (congrArg (fun T ↦ σ.1 ⟨t0 + j.val, by omega⟩ ∉ T) σ.2) hnot⟩
        invFun := fun a ↦
          let a' : {x : Fin n // x ∉ arrivedPrefix σ.1 t0} :=
            ⟨a.1, Eq.mp (congrArg (fun T ↦ a.1 ∉ T) σ.2.symm) a.2⟩
          (suffixEquiv σ.1 ht0).symm a'
        left_inv := fun j ↦ by
          change (suffixEquiv σ.1 ht0).symm (suffixEquiv σ.1 ht0 j) = j
          exact (suffixEquiv σ.1 ht0).symm_apply_apply j
        right_inv := fun a ↦ by
          apply Subtype.ext
          let a' : {x : Fin n // x ∉ arrivedPrefix σ.1 t0} :=
            ⟨a.1, Eq.mp (congrArg (fun T ↦ a.1 ∉ T) σ.2.symm) a.2⟩
          change (suffixEquiv σ.1 ht0 ((suffixEquiv σ.1 ht0).symm a')).1 = a.1
          rw [(suffixEquiv σ.1 ht0).apply_symm_apply] } )
  invFun p :=
    ⟨ { toFun := fun l ↦
          if h : l.val < t0 then (p.1 ⟨l.val, h⟩).1 else (p.2 ⟨l.val - t0, by omega⟩).1
        invFun := fun a ↦
          if h : a ∈ R then ⟨(p.1.symm ⟨a, h⟩).val, by omega⟩
          else ⟨t0 + (p.2.symm ⟨a, h⟩).val, by omega⟩
        left_inv := fun l ↦ by
          by_cases h : l.val < t0
          · apply Fin.ext
            simp only [h, ↓reduceDIte, (p.1 ⟨l.val, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          · apply Fin.ext
            simp only [h, ↓reduceDIte, (p.2 ⟨l.val - t0, by omega⟩).2, Subtype.coe_eta,
              Equiv.symm_apply_apply]
            omega
        right_inv := fun a ↦ by
          by_cases h : a ∈ R
          · simp only [h, ↓reduceDIte, (p.1.symm ⟨a, h⟩).isLt]
            have : (⟨(p.1.symm ⟨a, h⟩).val, (p.1.symm ⟨a, h⟩).isLt⟩ : Fin t0) = p.1.symm ⟨a, h⟩ :=
              Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          · simp only [h, ↓reduceDIte]
            have hge : ¬ t0 + (p.2.symm ⟨a, h⟩).val < t0 := by omega
            simp only [hge, ↓reduceDIte]
            have : (⟨t0 + (p.2.symm ⟨a, h⟩).val - t0, by omega⟩ : Fin (n - t0)) =
                p.2.symm ⟨a, h⟩ := Fin.ext (by dsimp; omega)
            rw [this, Equiv.apply_symm_apply] },
      by
        ext a
        rw [mem_arrivedPrefix]
        change (if h : a ∈ R then (⟨(p.1.symm ⟨a, h⟩).val, by omega⟩ : Fin n)
          else ⟨t0 + (p.2.symm ⟨a, h⟩).val, by omega⟩).val < t0 ↔ a ∈ R
        by_cases ha : a ∈ R
        · simp only [ha, ↓reduceDIte, iff_true]
          exact (p.1.symm ⟨a, ha⟩).isLt
        · simp only [ha, ↓reduceDIte, iff_false]
          omega ⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro l
    change (if h : l.val < t0 then σ.1 ⟨l.val, _⟩ else σ.1 ⟨t0 + (l.val - t0), _⟩) = σ.1 l
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    apply Prod.ext
    · ext i; simp
    · apply Equiv.ext
      intro j
      apply Subtype.ext
      have hnot : ¬ t0 + j.val < t0 := by omega
      change (if h : t0 + j.val < t0 then (p.1 ⟨t0 + j.val, h⟩).1
        else (p.2 ⟨t0 + j.val - t0, by omega⟩).1) = (p.2 j).1
      simp only [hnot, ↓reduceDIte]
      have : (⟨t0 + j.val - t0, by omega⟩ : Fin (n - t0)) = j := Fin.ext (by dsimp; omega)
      rw [this]

/-- Core lower bound for Algorithm 4 with general cutoffs `t0 < t1 ≤ n` (`main.tex:663-680`):
`((t1 - t0) / n) * (∑ m ∈ Ico (t1 - t0) (n - t0), 1 / m) * α_{t0 + 1} ≤ E[ALG_myopic(t0, t1)]`. -/
public theorem secretaryMech_harmonic_bound {n t0 t1 : ℕ} (ht01 : t0 < t1) (ht1n : t1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a)) (s : SignalProfile (Fin n))
    (aStar : Fin n) :
    (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) *
        (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
        alphaSeq v s aStar (t0 + 1) ≤
      secretaryMechExpectedWelfare .myopic t0 t1 v s := by
  classical
  have ht0n : t0 ≤ n := by omega
  -- Group permutations by sample set `R = arrivedPrefix σ t0 ∈ powersetCard t0`.
  unfold secretaryMechExpectedWelfare
  rw [uniformPermExpect_eq]
  have hfib_sum :
      ∑ σ : Equiv.Perm (Fin n), (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard t0,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivedPrefix σ t0 = R),
          (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ arrivedPrefix σ t0)]
    intro σ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_arrivedPrefix σ ht0n⟩
  -- Lower bound each `R`-fiber with `aStar ∉ R` via Lemma 3 on `Fin (n - t0) ≃ {a // a ∉ R}`.
  have hfiber : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard t0, aStar ∉ R →
      (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
        ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
          (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
          (v aStar (restrictSignal s (insert aStar R)) : ℝ)) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivedPrefix σ t0 = R),
        (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) := by
    intro R hR haStarR
    have hRcard : R.card = t0 := (Finset.mem_powersetCard.mp hR).2
    let αR := {a : Fin n // a ∉ R}
    have hcard_αR : Fintype.card αR = n - t0 := by
      have h1 : Fintype.card αR = (Rᶜ : Finset (Fin n)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext a; simp
      rw [h1, Finset.card_compl, Fintype.card_fin, hRcard]
    let aStarSub : αR := ⟨aStar, haStarR⟩
    let bestR := secretaryMechBestSub R v s
    have hbestR_mem : ∀ S hS, bestR S hS ∈ S := fun S hS ↦ bestBy_mem _ S hS
    -- Reindex the fiber sum over `(Fin t0 ≃ R) × (Fin (n - t0) ≃ αR)`.
    have hreidx :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivedPrefix σ t0 = R),
          (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) =
        ∑ p : (Fin t0 ≃ R) × (Fin (n - t0) ≃ αR),
          (secretaryMechWelfare .myopic t0 t1 v s
            ((equivSplitArrivedPrefix ht0n R).symm p).1 : ℝ) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ ((equivSplitArrivedPrefix ht0n R).symm p).1) ?_ ?_ ?_
        (fun _ _ ↦ rfl)
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((equivSplitArrivedPrefix ht0n R).symm p).2⟩
      · intro p₁ _ p₂ _ heq
        exact (equivSplitArrivedPrefix ht0n R).symm.injective (Subtype.ext heq)
      · intro σ hσ
        refine ⟨equivSplitArrivedPrefix ht0n R ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
          ?_⟩
        exact congrArg Subtype.val ((equivSplitArrivedPrefix ht0n R).left_inv _)
    rw [hreidx, Fintype.sum_prod_type]
    -- For each `(e1, τ)`, lower bound `secretaryMechWelfare` by the Lemma 3 score on `τ`.
    have hpoint : ∀ (e1 : Fin t0 ≃ R) (τ : Fin (n - t0) ≃ αR),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n - t0) ↦ t1 - t0 ≤ j.val),
          (if bestStoppingTime (t1 - t0) bestR τ = some j then
            if aStarSub ∈ arrivedSet τ j then (v aStar (restrictSignal s (insert aStar R)) : ℝ)
            else 0
          else 0) ≤
        (secretaryMechWelfare .myopic t0 t1 v s
          ((equivSplitArrivedPrefix ht0n R).symm (e1, τ)).1 : ℝ) := by
      intro e1 τ
      set σsub := (equivSplitArrivedPrefix ht0n R).symm (e1, τ)
      set σ := σsub.1
      have hσR : arrivedPrefix σ t0 = R := σsub.2
      have hσ_suf : ∀ j : Fin (n - t0), (suffixEquiv σ ht0n j).1 = (τ j).1 := fun j ↦ by
        have hnot : ¬ t0 + j.val < t0 := by omega
        change (if h : t0 + j.val < t0 then (e1 ⟨t0 + j.val, h⟩).1
          else (τ ⟨t0 + j.val - t0, by omega⟩).1) = (τ j).1
        simp only [hnot, ↓reduceDIte]
        have : (⟨t0 + j.val - t0, by omega⟩ : Fin (n - t0)) = j := Fin.ext (by dsimp; omega)
        rw [this]
      -- Matching `bestStoppingTime` on `suffixEquiv σ ht0n` and `τ`.
      have hstop_eq :
          bestStoppingTime (t1 - t0) (secretaryMechBestSub (arrivedPrefix σ t0) v s)
            (suffixEquiv σ ht0n) =
          bestStoppingTime (t1 - t0) bestR τ := by
        have hrec : ∀ (σ' : Equiv.Perm (Fin n)) (hR' : arrivedPrefix σ' t0 = R)
            (τ' : Fin (n - t0) ≃ αR), (∀ j, (suffixEquiv σ' ht0n j).1 = (τ' j).1) →
            bestStoppingTime (t1 - t0) (secretaryMechBestSub (arrivedPrefix σ' t0) v s)
              (suffixEquiv σ' ht0n) =
            bestStoppingTime (t1 - t0) bestR τ' := by
          intro σ' hR' τ' heq
          subst hR'
          have hτeq : suffixEquiv σ' ht0n = τ' := Equiv.ext fun j ↦ Subtype.ext (heq j)
          rw [hτeq]
        exact hrec σ hσR τ hσ_suf
      unfold secretaryMechWelfare secretaryMechStoppingTime
      simp only [ht0n, ↓reduceDIte, hstop_eq]
      cases hB : bestStoppingTime (t1 - t0) bestR τ with
      | none => simp
      | some j₀ =>
        have hspec := (bestStoppingTime_eq_some_iff (t1 - t0) bestR τ j₀).mp hB
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte]
          split_ifs with ha
          · have hsub_set : insert (τ j₀).1 R ⊆ arrivedSet σ ⟨t0 + j₀.val, by omega⟩ := by
              intro x hx
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hxR
              · refine Finset.mem_image.mpr ⟨⟨t0 + j₀.val, by omega⟩, Finset.mem_Iic.mpr le_rfl,
                  ?_⟩
                exact hσ_suf j₀
              · rw [← hσR] at hxR
                rcases Finset.mem_image.mp hxR with ⟨l, hl, rfl⟩
                have hl_lt : l.val < t0 := (Finset.mem_filter.mp hl).2
                exact Finset.mem_image.mpr ⟨l, Finset.mem_Iic.mpr
                  (Fin.le_def.mpr (by dsimp; omega)), rfl⟩
            have hbest_le : v aStar (restrictSignal s (insert aStar R)) ≤
                v (τ j₀).1 (restrictSignal s (insert (τ j₀).1 R)) := by
              have hle := le_score_bestBy
                (fun a : αR ↦ v a.1 (restrictSignal s (insert a.1 R)))
                (arrivedSet_nonempty τ j₀) ha
              have hbeq : τ j₀ = bestR (arrivedSet τ j₀) (arrivedSet_nonempty τ j₀) := hspec.1.2
              unfold bestR secretaryMechBestSub at hbeq
              rw [← hbeq] at hle
              exact hle
            have hmono_le : v (τ j₀).1 (restrictSignal s (insert (τ j₀).1 R)) ≤
                v (σ ⟨t0 + j₀.val, by omega⟩)
                  (restrictSignal s (arrivedSet σ ⟨t0 + j₀.val, by omega⟩)) := by
              have hval : σ ⟨t0 + j₀.val, by omega⟩ = (τ j₀).1 := hσ_suf j₀
              rw [hval]
              exact hmono (τ j₀).1 (restrictSignal_mono_set s hsub_set)
            exact NNReal.coe_le_coe.mpr (hbest_le.trans hmono_le)
          · exact NNReal.coe_nonneg _
        · intro j _ hj; simp [hj.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hspec.1.1⟩) hnot
    -- Evaluate the sum over `τ : Fin (n - t0) ≃ αR` via Lemma 3.
    have hsum_τ :
        (Nat.factorial (n - t0) : ℝ) *
          ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ)) =
        ∑ τ : Fin (n - t0) ≃ αR,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n - t0) ↦ t1 - t0 ≤ j.val),
            (if bestStoppingTime (t1 - t0) bestR τ = some j then
              if aStarSub ∈ arrivedSet τ j then (v aStar (restrictSignal s (insert aStar R)) : ℝ)
              else 0
            else 0) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial (n - t0) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      rw [mul_comm, ← eq_div_iff hfac_pos.ne', ← uniformEquivExpect_eq]
      rw [uniformEquivExpect_sum]
      let g : Finset αR → ℝ :=
        fun S ↦ if aStarSub ∈ S then (v aStar (restrictSignal s (insert aStar R)) : ℝ) else 0
      have heval_j : ∀ j ∈ Finset.univ.filter (fun j : Fin (n - t0) ↦ t1 - t0 ≤ j.val),
          uniformEquivExpect (fun τ : Fin (n - t0) ≃ αR ↦
            if bestStoppingTime (t1 - t0) bestR τ = some j then g (arrivedSet τ j) else 0) =
          (((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) * ((1 : ℝ) / (j.val : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ) := by
        intro j hj
        have hkj : t1 - t0 ≤ j.val := (Finset.mem_filter.mp hj).2
        have h1 := secretaryStopping_expect_mul hcard_αR (show 1 ≤ t1 - t0 by omega) bestR
          hbestR_mem hkj g
        have h2 := uniformEquivExpect_arrivedSet hcard_αR j g
        have h3 := uniformSubsetExpect_filter_mem (U := (Finset.univ : Finset αR))
          (Finset.mem_univ aStarSub) (show 1 ≤ j.val + 1 by omega)
          (by rw [Finset.card_univ, hcard_αR]; omega)
          (fun _ ↦ (v aStar (restrictSignal s (insert aStar R)) : ℝ))
        have h4 := uniformSubsetExpect_const (U := (Finset.univ : Finset αR).erase aStarSub)
          (k := j.val + 1 - 1) (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ aStarSub), Finset.card_univ, hcard_αR]
            omega)
          (v aStar (restrictSignal s (insert aStar R)) : ℝ)
        rw [h1, h2, h3, h4, Finset.card_univ, hcard_αR]
        have hj1 : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
        have hj0 : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val by omega)
        have hnt0 : (0 : ℝ) < ((n - t0 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t0 by omega)
        field_simp
      rw [Finset.sum_congr rfl heval_j]
      have hreindex :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n - t0) ↦ t1 - t0 ≤ j.val),
            (((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) * ((1 : ℝ) / (j.val : ℝ)) *
              (v aStar (restrictSignal s (insert aStar R)) : ℝ) =
          (((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        symm
        refine Finset.sum_bij (fun m _ ↦ ⟨m, by
          have := (Finset.mem_Ico.mp ‹_›).2; omega⟩) ?_ ?_ ?_ ?_
        · intro m hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩
        · intro m₁ _ m₂ _ h; exact congrArg Fin.val h
        · intro j hj
          exact ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, Fin.eta j _⟩
        · intro m _; rfl
      exact hreindex.symm
    -- Sum over `e1 : Fin t0 ≃ R` (there are `t0!` such bijections).
    have hcard_e1 : (Finset.univ : Finset (Fin t0 ≃ R)).card = Nat.factorial t0 := by
      rw [Finset.card_univ]
      have hcardR : Fintype.card R = t0 := by rw [Fintype.card_coe, hRcard]
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcardR).symm, Fintype.card_fin]
    calc (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
          ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ))
        = ∑ _e1 : Fin t0 ≃ R,
            (Nat.factorial (n - t0) : ℝ) *
              ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
                (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
                (v aStar (restrictSignal s (insert aStar R)) : ℝ)) := by
          rw [Finset.sum_const, hcard_e1, nsmul_eq_mul, mul_assoc]
      _ = ∑ _e1 : Fin t0 ≃ R, ∑ τ : Fin (n - t0) ≃ αR,
            ∑ j ∈ Finset.univ.filter (fun j : Fin (n - t0) ↦ t1 - t0 ≤ j.val),
              (if bestStoppingTime (t1 - t0) bestR τ = some j then
                if aStarSub ∈ arrivedSet τ j then (v aStar (restrictSignal s (insert aStar R)) : ℝ)
                else 0
              else 0) := by
          refine Finset.sum_congr rfl fun _ _ ↦ hsum_τ
      _ ≤ ∑ e1 : Fin t0 ≃ R, ∑ τ : Fin (n - t0) ≃ αR,
            (secretaryMechWelfare .myopic t0 t1 v s
              ((equivSplitArrivedPrefix ht0n R).symm (e1, τ)).1 : ℝ) :=
          Finset.sum_le_sum fun e1 _ ↦ Finset.sum_le_sum fun τ _ ↦ hpoint e1 τ
  -- Keep only `R` with `aStar ∉ R` (i.e. `R ∈ (univ.erase aStar).powersetCard t0`).
  have hsub_R : ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0 ⊆
      (Finset.univ : Finset (Fin n)).powersetCard t0 :=
    Finset.powersetCard_mono (Finset.erase_subset _ _)
  have hsum_drop :
      ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
        (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
          ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ)) ≤
      ∑ σ : Equiv.Perm (Fin n), (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) := by
    rw [hfib_sum]
    calc ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0, _
        ≤ ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivedPrefix σ t0 = R),
              (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          have haStarR : aStar ∉ R := fun hmem ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR).1 hmem)).1 rfl
          exact hfiber R (hsub_R hR) haStarR
      _ ≤ ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard t0,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ arrivedPrefix σ t0 = R),
              (secretaryMechWelfare .myopic t0 t1 v s σ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_R fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  -- Divide by `n!` and simplify `t0! * (n - t0)! * C(n - 1, t0) / n! = (n - t0) / n`.
  have hfac_n_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hchoose_id :
      (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
        (Nat.choose (n - 1) t0 : ℝ) =
      ((n - t0 : ℕ) : ℝ) / (n : ℝ) * (Nat.factorial n : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show t0 ≤ n - 1 by omega)
    have hsub_eq : n - 1 - t0 + 1 = n - t0 := by omega
    have hfac_step : Nat.factorial (n - t0) = (n - t0) * Nat.factorial (n - 1 - t0) := by
      conv_lhs => rw [← hsub_eq, Nat.factorial_succ]
      rw [hsub_eq]
    have hfac_n : Nat.factorial n = n * Nat.factorial (n - 1) := by
      have hn1 : n - 1 + 1 = n := by omega
      conv_lhs => rw [← hn1, Nat.factorial_succ]
      rw [hn1]
    have hnat : n * (Nat.factorial t0 * Nat.factorial (n - t0) * Nat.choose (n - 1) t0) =
        (n - t0) * Nat.factorial n := by
      rw [hfac_step, hfac_n]
      calc n * (Nat.factorial t0 * ((n - t0) * Nat.factorial (n - 1 - t0)) *
              Nat.choose (n - 1) t0)
          = (n - t0) * (n * (Nat.choose (n - 1) t0 * Nat.factorial t0 *
              Nat.factorial (n - 1 - t0))) := by ring
        _ = (n - t0) * (n * Nat.factorial (n - 1)) := by rw [h1]
    have hR : (n : ℝ) * ((Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
        (Nat.choose (n - 1) t0 : ℝ)) = ((n - t0 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp [hn_pos.ne']
    linarith
  have halpha_eq :
      ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
        (v aStar (restrictSignal s (insert aStar R)) : ℝ) =
      (Nat.choose (n - 1) t0 : ℝ) * alphaSeq v s aStar (t0 + 1) := by
    rw [alphaSeq_eq, Nat.add_sub_cancel, uniformSubsetExpect_eq]
    have hUcard : ((Finset.univ : Finset (Fin n)).erase aStar).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
    rw [hUcard]
    have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) t0 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show t0 ≤ n - 1 by omega)
    field_simp [hch_pos.ne']
  have hlhs_eq :
      (∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
        (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
          ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            (v aStar (restrictSignal s (insert aStar R)) : ℝ))) /
        (Nat.factorial n : ℝ) =
      (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) *
        (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
        alphaSeq v s aStar (t0 + 1) := by
    have hpull :
        ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
          (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
            ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
              (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
              (v aStar (restrictSignal s (insert aStar R)) : ℝ)) =
        (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
          ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ))) *
          ∑ R ∈ ((Finset.univ : Finset (Fin n)).erase aStar).powersetCard t0,
            (v aStar (restrictSignal s (insert aStar R)) : ℝ) := by
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ by ring
    rw [hpull, halpha_eq]
    have hnt0_pos : (0 : ℝ) < ((n - t0 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t0 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc (Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) *
            ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
              (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ))) *
            ((Nat.choose (n - 1) t0 : ℝ) * alphaSeq v s aStar (t0 + 1)) /
          (Nat.factorial n : ℝ)
        = ((Nat.factorial t0 : ℝ) * (Nat.factorial (n - t0) : ℝ) * (Nat.choose (n - 1) t0 : ℝ)) *
            ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
              (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
              alphaSeq v s aStar (t0 + 1)) /
          (Nat.factorial n : ℝ) := by ring
      _ = (((n - t0 : ℕ) : ℝ) / (n : ℝ) * (Nat.factorial n : ℝ)) *
            ((((t1 - t0 : ℕ) : ℝ) / ((n - t0 : ℕ) : ℝ)) *
              (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
              alphaSeq v s aStar (t0 + 1)) /
          (Nat.factorial n : ℝ) := by rw [hchoose_id]
      _ = (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) *
            (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
            alphaSeq v s aStar (t0 + 1) := by
          field_simp [hfac_n_pos.ne', hnt0_pos.ne', hn_pos.ne']
  rw [← hlhs_eq]
  exact div_le_div_of_nonneg_right hsum_drop hfac_n_pos.le

/-- **Theorem 5 (`thm:secretary_farsighted_mechanism`, finite-`n` form, `main.tex:641-682`)**:
for every `n ≥ 1` and monotone subadditive valuations `v`, Algorithm 4 with cutoffs
`t0 = ⌊n / 2⌋` and `t1 = ⌊n / 2⌋ + ⌊n / (2e)⌋` achieves expected myopic welfare at least
`(1 / (4e) - 1 / (2n)) * max_i v_i(s)`. -/
public theorem secretaryMech_finite_bound {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (4 * Real.exp 1) - 1 / (2 * (n : ℝ))) * (maxFarsightedVal v s : ℝ) ≤
      secretaryMechExpectedWelfare .myopic (secretaryMechSampleCutoff n)
        (secretaryMechObsCutoff n) v s := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := by linarith only [he_gt]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hn6 : n < 6
  · have hcoef_neg : 1 / (4 * Real.exp 1) - 1 / (2 * (n : ℝ)) ≤ 0 := by
      have hn6R : (n : ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
      have h1 : (1 : ℝ) / 10 ≤ 1 / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hn6R])
      have h2 : 1 / (4 * Real.exp 1) ≤ (1 : ℝ) / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [he_gt]
      linarith only [h1, h2]
    exact (mul_nonpos_of_nonpos_of_nonneg hcoef_neg (NNReal.coe_nonneg _)).trans
      (secretaryMechExpectedWelfare_nonneg .myopic _ _ v s)
  push Not at hn6
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨aStar, -, haStar_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun a ↦ v a s)
  have hopt_eq : (maxFarsightedVal v s : ℝ) = (v aStar s : ℝ) := by exact_mod_cast haStar_eq
  set t0 := secretaryMechSampleCutoff n
  set t1 := secretaryMechObsCutoff n
  set d := ⌊(n : ℝ) / (2 * Real.exp 1)⌋₊
  have hd_eq : t1 - t0 = d := Nat.add_sub_cancel_left (n / 2) d
  have hd_le : (d : ℝ) ≤ (n : ℝ) / (2 * Real.exp 1) := Nat.floor_le (by positivity)
  have hd_gt : (n : ℝ) / (2 * Real.exp 1) - 1 < (d : ℝ) := by
    have hlt : (n : ℝ) / (2 * Real.exp 1) < (d : ℝ) + 1 :=
      Nat.lt_floor_add_one ((n : ℝ) / (2 * Real.exp 1))
    linarith only [hlt]
  have hd1 : 1 ≤ d := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) / (2 * Real.exp 1) := by
      rw [Nat.cast_one, one_le_div (by positivity)]
      linarith only [hnR, he_lt]
    exact Nat.le_floor h1
  have ht0_le_half : (t0 : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : 2 * t0 ≤ n := Nat.mul_div_le n 2
    have h2 : 2 * (t0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hnt0_ge_half : (n : ℝ) / 2 ≤ ((n - t0 : ℕ) : ℝ) := by
    have h1 : (n - t0) + t0 = n := Nat.sub_add_cancel (Nat.div_le_self n 2)
    have h2 : ((n - t0 : ℕ) : ℝ) + (t0 : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith only [h2, ht0_le_half]
  have hd_le_nt0 : d ≤ n - t0 := by
    have hreal : (d : ℝ) ≤ ((n - t0 : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (2 * Real.exp 1) ≤ (n : ℝ) / 2 :=
        div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by linarith only [he_gt])
      linarith only [hd_le, h1, hnt0_ge_half]
    exact_mod_cast hreal
  have ht01 : t0 < t1 := by omega
  have ht1n : t1 ≤ n := by omega
  -- `OPT ≤ 2 * α_{t0 + 1}` by subadditivity + monotonicity (`main.tex:673-676`).
  have hopt_le_2alpha : (v aStar s : ℝ) ≤ 2 * alphaSeq v s aStar (t0 + 1) := by
    have hsym := alphaSeq_symm_add aStar (hmono aStar) (hsub aStar) s
      (show 1 ≤ t0 + 1 by omega) (show t0 + 1 ≤ n by omega)
    have hle : alphaSeq v s aStar (n + 1 - (t0 + 1)) ≤ alphaSeq v s aStar (t0 + 1) :=
      alphaSeq_mono aStar (hmono aStar) s (show 1 ≤ n + 1 - (t0 + 1) by omega)
        (by dsimp [t0, secretaryMechSampleCutoff]; omega) (by omega)
    linarith only [hsym, hle]
  -- Harmonic sum `≥ ln((n - t0) / d) ≥ ln(e) = 1`.
  have hharm_ge1 : (1 : ℝ) ≤ ∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ) := by
    rw [hd_eq]
    have hlog := log_div_le_sum_Ico_inv hd1 hd_le_nt0
    have hratio : Real.exp 1 ≤ ((n - t0 : ℕ) : ℝ) / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [le_div_iff₀ hd_pos]
      have h1 : Real.exp 1 * (d : ℝ) ≤ (n : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hd_le he_pos.le
        have hsimp : Real.exp 1 * ((n : ℝ) / (2 * Real.exp 1)) = (n : ℝ) / 2 := by field_simp
        linarith only [hmul, hsimp]
      linarith only [h1, hnt0_ge_half]
    have hlog1 : (1 : ℝ) ≤ Real.log (((n - t0 : ℕ) : ℝ) / (d : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log he_pos hratio
    exact hlog1.trans hlog
  -- Combine with `secretaryMech_harmonic_bound`.
  have hmain := secretaryMech_harmonic_bound ht01 ht1n hmono s aStar
  have hdn_lb : 1 / (2 * Real.exp 1) - 1 / (n : ℝ) ≤ ((t1 - t0 : ℕ) : ℝ) / (n : ℝ) := by
    rw [hd_eq, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) hn_pos]
    have h1 : (n : ℝ) < ((d : ℝ) + 1) * (2 * Real.exp 1) :=
      (div_lt_iff₀ (by positivity)).mp (by linarith only [hd_gt])
    linarith only [h1]
  rw [hopt_eq]
  have halpha_nn : 0 ≤ alphaSeq v s aStar (t0 + 1) := alphaSeq_nonneg v s aStar (t0 + 1)
  have hdn_nn : 0 ≤ ((t1 - t0 : ℕ) : ℝ) / (n : ℝ) := by positivity
  calc (1 / (4 * Real.exp 1) - 1 / (2 * (n : ℝ))) * (v aStar s : ℝ)
      = (1 / (2 * Real.exp 1) - 1 / (n : ℝ)) * ((1 / 2 : ℝ) * (v aStar s : ℝ)) := by ring
    _ ≤ (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) * ((1 / 2 : ℝ) * (v aStar s : ℝ)) :=
        mul_le_mul_of_nonneg_right hdn_lb (by positivity)
    _ ≤ (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) * alphaSeq v s aStar (t0 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hopt_le_2alpha]) hdn_nn
    _ ≤ (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) *
          (∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ)) *
          alphaSeq v s aStar (t0 + 1) := by
        have hstep : (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) * 1 ≤
            (((t1 - t0 : ℕ) : ℝ) / (n : ℝ)) *
              ∑ m ∈ Finset.Ico (t1 - t0) (n - t0), (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left hharm_ge1 hdn_nn
        rw [mul_one] at hstep
        exact mul_le_mul_of_nonneg_right hstep halpha_nn
    _ ≤ secretaryMechExpectedWelfare .myopic t0 t1 v s := hmain

/-! ### Dummy-agent limit: exact non-asymptotic `4e`-approximation for every `n ≥ 1` -/

/-- Exact `M → ∞` dummy-agent limit expected welfare of Algorithm 4 (`main.tex:520,683`), drawing
`(k0, k1, n - k0 - k1) ~ Multinomial(n; 1/2, 1/(2e), 1/2 - 1/(2e))` and running Algorithm 4 with
sample cutoff `k0` and observation cutoff `k0 + k1`. -/
public noncomputable def secretaryMechMultinomialExpectedWelfare {n : ℕ} (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) : ℝ :=
  ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
    (Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
      (1 / 2 : ℝ) ^ k0 * (1 / (2 * Real.exp 1)) ^ k1 *
      (1 / 2 - 1 / (2 * Real.exp 1)) ^ (n - k0 - k1) *
      secretaryMechExpectedWelfare mode k0 (k0 + k1) v s

/-- Coupling between dummy-padded Algorithm 4 on `M + n` agents (cutoffs `r0 ≤ r1`) and the 3-bin
multivariate hypergeometric mixture of unpadded Algorithm 4 on `n` real agents
(`main.tex:520,683`). -/
private theorem secretaryMech_pad_le_multivarHypergeom {n : ℕ} (M r0 r1 : ℕ)
    (hr01 : r0 ≤ r1) (hr1 : r1 ≤ M + n)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    secretaryMechExpectedWelfare .myopic r0 r1 (padVal M v) (padSignal M s) ≤
      ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
        multivarHypergeomProb (M + n) n r0 r1 k0 k1 *
          secretaryMechExpectedWelfare .myopic k0 (k0 + k1) v s := by
  classical
  have hfiber : ∀ (P : Finset (Fin (M + n))) (hP : P.card = n),
      let k0 := (P.filter fun t ↦ t.val < r0).card
      let k1 := (P.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1).card
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + n)) ↦ realPos M σ = P),
        (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ) ≤
      (Nat.factorial M : ℝ) *
        ∑ τ : Equiv.Perm (Fin n),
          (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ) := by
    intro P hP k0 k1
    let eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
    have hk01_card : (P.filter fun t ↦ t.val < r1).card = k0 + k1 := by
      have hunion : P.filter (fun t ↦ t.val < r1) =
          P.filter (fun t ↦ t.val < r0) ∪ P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨htP, hlt⟩
          by_cases h0 : t.val < r0
          · exact Or.inl ⟨htP, h0⟩
          · exact Or.inr ⟨htP, by omega, hlt⟩
        · rintro (⟨htP, hlt⟩ | ⟨htP, _, hlt⟩)
          · exact ⟨htP, by omega⟩
          · exact ⟨htP, hlt⟩
      have hdisj : Disjoint (P.filter fun t ↦ t.val < r0)
          (P.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [sum_realPos_fiber P hP, Fintype.sum_prod_type_right]
    have hfacM : (Nat.factorial M : ℝ) =
        ((Finset.univ : Finset (Equiv.Perm (Fin M))).card : ℝ) := by
      simp [Fintype.card_perm]
    rw [hfacM, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun δ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
    let σ := mergePerm P hP τ δ
    have hσ_real : ∀ j : Fin n, σ (eP j) = ⟨M + (τ j).val, by omega⟩ :=
      mergePerm_apply_orderEmbOfFin P hP τ δ
    have hσ_dummy : ∀ t ∉ P, (σ t).val < M := fun t ht ↦
      mergePerm_apply_notMem_lt P hP τ δ ht
    have hk0_iff : ∀ j : Fin n, k0 ≤ j.val ↔ r0 ≤ (eP j).val :=
      card_filter_lt_le_iff_orderEmbOfFin P hP r0
    have hk01_iff : ∀ j : Fin n, k0 + k1 ≤ j.val ↔ r1 ≤ (eP j).val := fun j ↦ by
      rw [← hk01_card]; exact card_filter_lt_le_iff_orderEmbOfFin P hP r1 j
    have hunpad_pre : unpadSignal M (restrictSignal (padSignal M s) (arrivedPrefix σ r0)) =
        restrictSignal s (arrivedPrefix τ k0) :=
      unpadSignal_arrivedPrefix_mergePerm P hP τ δ s r0
    have hunpad_ins : ∀ i : Fin n,
        unpadSignal M (restrictSignal (padSignal M s)
          (insert (σ (eP i)) (arrivedPrefix σ r0))) =
        restrictSignal s (insert (τ i) (arrivedPrefix τ k0)) := fun i ↦ by
      ext a
      by_cases ha : a = τ i
      · subst ha
        simp [unpadSignal_apply, hσ_real i]
      · have hne : (⟨M + a.val, by omega⟩ : Fin (M + n)) ≠ σ (eP i) := by
          rw [hσ_real i]
          intro h; exact ha (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hpre := congrFun hunpad_pre a
        rw [unpadSignal_apply, restrictSignal_apply, restrictSignal_apply] at hpre ⊢
        simpa [Finset.mem_insert, ha, hne] using hpre
    have hval_real : ∀ i : Fin n,
        padVal M v (σ (eP i))
          (restrictSignal (padSignal M s) (insert (σ (eP i)) (arrivedPrefix σ r0))) =
        v (τ i) (restrictSignal s (insert (τ i) (arrivedPrefix τ k0))) := fun i ↦ by
      rw [hσ_real i, padVal_apply_of_ge M v (Nat.le_add_right M (τ i).val)]
      have h1 := hunpad_ins i
      rw [hσ_real i] at h1
      rw [h1]
      congr 1; apply Fin.ext; dsimp; omega
    -- At any real arrival `j` with `k0 ≤ j.val`, being `best_{R_pad}` of `arrivedAfter σ r0 (eP j)`
    -- is equivalent to being `best_{R_real}` of `arrivedAfter τ k0 j`.
    have hbest_iff : ∀ (j : Fin n) (hkj : k0 ≤ j.val),
        (σ (eP j) = secretaryMechBest (arrivedPrefix σ r0) (padVal M v) (padSignal M s)
          (arrivedAfter σ r0 (eP j)) (arrivedAfter_nonempty σ ((hk0_iff j).mp hkj))) ↔
        (τ j = secretaryMechBest (arrivedPrefix τ k0) v s (arrivedAfter τ k0 j)
          (arrivedAfter_nonempty τ hkj)) := by
      intro j hkj
      unfold secretaryMechBest
      rw [eq_bestBy_iff, eq_bestBy_iff]
      have hmem1 : σ (eP j) ∈ arrivedAfter σ r0 (eP j) :=
        Finset.mem_image.mpr ⟨eP j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hk0_iff j).mp hkj, le_rfl⟩, rfl⟩
      have hmem2 : τ j ∈ arrivedAfter τ k0 j :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, le_rfl⟩, rfl⟩
      simp only [hmem1, hmem2, true_and]
      constructor
      · intro hdom b hb hne
        rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
        have hi' := (Finset.mem_filter.mp hi).2
        have hb' : σ (eP i) ∈ arrivedAfter σ r0 (eP j) :=
          Finset.mem_image.mpr ⟨eP i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hk0_iff i).mp hi'.1, eP.le_iff_le.mpr hi'.2⟩, rfl⟩
        have hne' : σ (eP i) ≠ σ (eP j) := fun heq ↦ hne (by
          rw [hσ_real i, hσ_real j] at heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        rcases hdom (σ (eP i)) hb' hne' with hlt | ⟨heq, hlt⟩
        · rw [hval_real i, hval_real j] at hlt; exact Or.inl hlt
        · rw [hval_real i, hval_real j] at heq
          rw [hσ_real i, hσ_real j] at hlt
          exact Or.inr ⟨heq, Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; dsimp at this; omega)⟩
      · intro hdom x hx hne
        by_cases hxM : M ≤ x.val
        · rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have ht' := (Finset.mem_filter.mp ht).2
          have htP : t ∈ P := by
            by_contra hnot; exact not_lt.mpr hxM (hσ_dummy t hnot)
          let i := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
          have hti : eP i = t :=
            congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
          have hmem_i : τ i ∈ arrivedAfter τ k0 j :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hk0_iff i).mpr (hti.symm ▸ ht'.1),
                eP.le_iff_le.mp (show eP i ≤ eP j from hti.symm ▸ ht'.2)⟩, rfl⟩
          have hne_i : τ i ≠ τ j := fun heq ↦ hne (by
            rw [← hti, hσ_real i, hσ_real j]
            exact Fin.ext (by dsimp; rw [heq]))
          rcases hdom (τ i) hmem_i hne_i with hlt | ⟨heq, hlt⟩
          · rw [← hti, hval_real i, hval_real j]; exact Or.inl hlt
          · rw [← hti, hval_real i, hval_real j, hσ_real i, hσ_real j]
            exact Or.inr ⟨heq, Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hlt; omega)⟩
        · have hval_x : padVal M v x
              (restrictSignal (padSignal M s) (insert x (arrivedPrefix σ r0))) = 0 :=
            padVal_apply_of_lt M v (not_le.mp hxM) _
          rw [hval_x]
          rcases eq_or_lt_of_le (zero_le (a := padVal M v (σ (eP j))
              (restrictSignal (padSignal M s) (insert (σ (eP j)) (arrivedPrefix σ r0))))) with
            h0 | hpos
          · right
            refine ⟨h0, ?_⟩
            rw [hσ_real j]; exact Fin.lt_def.mpr (by dsimp; omega)
          · exact Or.inl hpos
    change (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ) ≤
      (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ)
    unfold secretaryMechWelfare
    cases hT : secretaryMechStoppingTime r0 r1 (padVal M v) (padSignal M s) σ with
    | none => exact NNReal.coe_nonneg _
    | some t =>
      dsimp only
      by_cases htP : t ∈ P
      · let j := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
        have htj : eP j = t :=
          congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
        have hTspec := (secretaryMechStoppingTime_eq_some_iff hr01 (padVal M v)
          (padSignal M s) σ t).mp hT
        have hk01j : k0 + k1 ≤ j.val := (hk01_iff j).mpr (htj.symm ▸ hTspec.1.1)
        have hbest_j := (hbest_iff j (by omega)).mp (by simpa only [htj] using hTspec.1.2)
        have hτ_stop : secretaryMechStoppingTime k0 (k0 + k1) v s τ = some j := by
          rw [secretaryMechStoppingTime_eq_some_iff (Nat.le_add_right k0 k1)]
          refine ⟨⟨hk01j, hbest_j⟩, fun i hij ↦ ?_⟩
          rintro ⟨hk01i, hbest_i⟩
          have hr1i : r1 ≤ (eP i).val := (hk01_iff i).mp hk01i
          have hlt_t : eP i < t := htj ▸ (eP.lt_iff_lt.mpr hij)
          exact hTspec.2 (eP i) hlt_t ⟨hr1i, (hbest_iff i (by omega)).mpr hbest_i⟩
        rw [hτ_stop, ← htj, hσ_real j]
        dsimp only
        have hunpad_set : unpadSignal M (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
            restrictSignal s (arrivedSet τ j) :=
          unpadSignal_arrivedSet_mergePerm P hP τ δ s j
        have hval_eq : padVal M v ⟨M + (τ j).val, by omega⟩
            (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
            v (τ j) (restrictSignal s (arrivedSet τ j)) := by
          rw [padVal_apply_of_ge M v (Nat.le_add_right M (τ j).val), hunpad_set]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hval_eq]
      · have hlt := hσ_dummy t htP
        have h0 : padVal M v (σ t) (restrictSignal (padSignal M s) (arrivedSet σ t)) = 0 :=
          padVal_apply_of_lt M v hlt _
        rw [h0]
        exact NNReal.coe_nonneg _
  -- Sum over `P ∈ powersetCard n` grouped by `(k0, k1)`.
  unfold secretaryMechExpectedWelfare
  rw [uniformPermExpect_eq]
  simp_rw [uniformPermExpect_eq]
  have hfib_sum :
      ∑ σ : Equiv.Perm (Fin (M + n)),
        (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ) =
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + n)) ↦ realPos M σ = P),
          (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := realPos M)]
    intro σ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_realPos M σ⟩
  have hle_P :
      ∑ σ : Equiv.Perm (Fin (M + n)),
        (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ) ≤
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n),
            (secretaryMechWelfare .myopic (P.filter fun t ↦ t.val < r0).card
              ((P.filter fun t ↦ t.val < r0).card +
                (P.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1).card) v s τ : ℝ) := by
    rw [hfib_sum]
    exact Finset.sum_le_sum fun P hP ↦ hfiber P (Finset.mem_powersetCard.mp hP).2
  -- Group `P` by `k0` then `k1`.
  let c0 : Finset (Fin (M + n)) → ℕ := fun P ↦ (P.filter fun t ↦ t.val < r0).card
  let c1 : Finset (Fin (M + n)) → ℕ := fun P ↦ (P.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1).card
  have hc01_le : ∀ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n, c0 P + c1 P ≤ n := by
    intro P hP
    have hdisj : Disjoint (P.filter fun t ↦ t.val < r0)
        (P.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hsub : P.filter (fun t ↦ t.val < r0) ∪ P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1) ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hP).2] at hcard
    exact hcard
  have hgroup :
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n),
            (secretaryMechWelfare .myopic (c0 P) (c0 P + c1 P) v s τ : ℝ) =
      ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
        (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
          fun P ↦ c0 P = k0 ∧ c1 P = k1).card *
          ((Nat.factorial M : ℝ) *
            ∑ τ : Equiv.Perm (Fin n),
              (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c0) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k0 _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := c1) (t := Finset.range (n - k0 + 1))]
      · refine Finset.sum_congr rfl fun k1 _ ↦ ?_
        have hfilt : (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
            fun P ↦ c0 P = k0).filter (fun P ↦ c1 P = k1) =
            ((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
              fun P ↦ c0 P = k0 ∧ c1 P = k1 := by
          ext P; simp [and_assoc]
        rw [hfilt]
        have hcongr : ∀ P ∈ ((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
            fun P ↦ c0 P = k0 ∧ c1 P = k1,
            (Nat.factorial M : ℝ) * ∑ τ : Equiv.Perm (Fin n),
              (secretaryMechWelfare .myopic (c0 P) (c0 P + c1 P) v s τ : ℝ) =
            (Nat.factorial M : ℝ) * ∑ τ : Equiv.Perm (Fin n),
              (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ) := fun P hP ↦ by
          have ⟨h0, h1⟩ := (Finset.mem_filter.mp hP).2
          rw [h0, h1]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      · intro P hP
        rw [Finset.mem_filter] at hP
        rw [Finset.mem_range]
        have := hc01_le P hP.1; omega
    · intro P hP
      rw [Finset.mem_range]
      have := hc01_le P hP; omega
  -- Count `#{P ∈ powersetCard n | c0 P = k0 ∧ c1 P = k1}` via 3-bin product bijection.
  have hcount : ∀ k0 ∈ Finset.range (n + 1), ∀ k1 ∈ Finset.range (n - k0 + 1),
      (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
        fun P ↦ c0 P = k0 ∧ c1 P = k1).card =
      Nat.choose r0 k0 * Nat.choose (r1 - r0) k1 * Nat.choose (M + n - r1) (n - k0 - k1) := by
    intro k0 hk0 k1 hk1
    have hk0n : k0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0)
    have hk1n : k1 ≤ n - k0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
    let B0 : Finset (Fin (M + n)) := Finset.univ.filter fun t ↦ t.val < r0
    let B1 : Finset (Fin (M + n)) := Finset.univ.filter fun t ↦ r0 ≤ t.val ∧ t.val < r1
    let B2 : Finset (Fin (M + n)) := Finset.univ.filter fun t ↦ r1 ≤ t.val
    have hB0 : B0.card = r0 := by
      have hB0_eq : B0 = arrivedPrefix (Equiv.refl (Fin (M + n))) r0 := by
        ext t; simp [B0]
      rw [hB0_eq]
      exact card_arrivedPrefix (Equiv.refl (Fin (M + n))) (by omega)
    have hB01_card : (B0 ∪ B1).card = r1 := by
      have hu : B0 ∪ B1 = arrivedPrefix (Equiv.refl (Fin (M + n))) r1 := by
        ext t; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_arrivedPrefix, Equiv.refl_symm, Equiv.refl_apply]
        omega
      rw [hu]
      exact card_arrivedPrefix (Equiv.refl (Fin (M + n))) hr1
    have hB01_disj : Disjoint B0 B1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hB1 : B1.card = r1 - r0 := by
      rw [Finset.card_union_of_disjoint hB01_disj, hB0] at hB01_card; omega
    have hB2 : B2.card = M + n - r1 := by
      have hd : Disjoint (B0 ∪ B1) B2 :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          omega
      have hu : (B0 ∪ B1) ∪ B2 = Finset.univ := by
        ext t
        simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      have hsum : (B0 ∪ B1).card + B2.card = M + n := by
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      omega
    have hbij :
        (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
          fun P ↦ c0 P = k0 ∧ c1 P = k1).card =
        ((B0.powersetCard k0 ×ˢ B1.powersetCard k1) ×ˢ B2.powersetCard (n - k0 - k1)).card := by
      refine Finset.card_bij
        (fun P _ ↦ ((P.filter (·.val < r0), P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1)),
          P.filter (fun t ↦ r1 ≤ t.val))) ?_ ?_ ?_
      · intro P hP
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_powersetCard, Finset.mem_powersetCard]
        have hd01 : Disjoint (P.filter (·.val < r0))
            (P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hd012 : Disjoint (P.filter (·.val < r0) ∪ P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1))
            (P.filter (fun t ↦ r1 ≤ t.val)) :=
          Finset.disjoint_left.mpr fun t h1 h2 ↦ by
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
        have hun : (P.filter (·.val < r0) ∪ P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1)) ∪
            P.filter (fun t ↦ r1 ≤ t.val) = P := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro ht; by_cases h1 : t.val < r0
            · exact Or.inl (Or.inl ⟨ht, h1⟩)
            · by_cases h2 : t.val < r1
              · exact Or.inl (Or.inr ⟨ht, by omega, h2⟩)
              · exact Or.inr ⟨ht, by omega⟩
        have hsum : (P.filter (·.val < r0)).card +
            (P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1)).card +
            (P.filter (fun t ↦ r1 ≤ t.val)).card = n := by
          rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hun,
            hP.1.2]
        refine ⟨⟨⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
            hP.2.1⟩,
          ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
            hP.2.2⟩⟩,
          ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
            by have := hP.2.1; have := hP.2.2; dsimp [c0, c1] at *; omega⟩⟩
      · intro P₁ _ P₂ _ heq
        have h0 := congrArg (fun x ↦ x.1.1) heq
        have h1 := congrArg (fun x ↦ x.1.2) heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h0 h1 h2
        ext t
        have hsplit : ∀ P : Finset (Fin (M + n)), t ∈ P ↔
            t ∈ P.filter (·.val < r0) ∨ t ∈ P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1) ∨
            t ∈ P.filter (fun t ↦ r1 ≤ t.val) := fun P ↦ by
          simp only [Finset.mem_filter]; constructor
          · intro ht; by_cases ha : t.val < r0
            · exact Or.inl ⟨ht, ha⟩
            · by_cases hb : t.val < r1
              · exact Or.inr (Or.inl ⟨ht, by omega, hb⟩)
              · exact Or.inr (Or.inr ⟨ht, by omega⟩)
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        rw [hsplit P₁, hsplit P₂, h0, h1, h2]
      · intro ⟨⟨A0, A1⟩, A2⟩ hA
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_powersetCard, Finset.mem_powersetCard] at hA
        have hA0 : ∀ t ∈ A0, t.val < r0 := fun t ht ↦ (Finset.mem_filter.mp (hA.1.1.1 ht)).2
        have hA1 : ∀ t ∈ A1, r0 ≤ t.val ∧ t.val < r1 := fun t ht ↦
          (Finset.mem_filter.mp (hA.1.2.1 ht)).2
        have hA2 : ∀ t ∈ A2, r1 ≤ t.val := fun t ht ↦ (Finset.mem_filter.mp (hA.2.1 ht)).2
        have hd01 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun t h0 h1 ↦ by
          have := hA0 t h0; have := hA1 t h1; omega
        have hd012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun t h01 h2 ↦ by
          have := hA2 t h2
          rcases Finset.mem_union.mp h01 with h0 | h1
          · have := hA0 t h0; omega
          · have := hA1 t h1; omega
        let P := (A0 ∪ A1) ∪ A2
        have hf0 : P.filter (·.val < r0) = A0 := by
          ext t; simp only [P, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨(h0 | h1) | h2, hlt⟩
            · exact h0
            · have := hA1 t h1; omega
            · have := hA2 t h2; omega
          · intro h0; exact ⟨Or.inl (Or.inl h0), hA0 t h0⟩
        have hf1 : P.filter (fun t ↦ r0 ≤ t.val ∧ t.val < r1) = A1 := by
          ext t; simp only [P, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨(h0 | h1) | h2, h⟩
            · have := hA0 t h0; omega
            · exact h1
            · have := hA2 t h2; omega
          · intro h1; exact ⟨Or.inl (Or.inr h1), hA1 t h1⟩
        have hf2 : P.filter (fun t ↦ r1 ≤ t.val) = A2 := by
          ext t; simp only [P, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨(h0 | h1) | h2, h⟩
            · have := hA0 t h0; omega
            · have := hA1 t h1; omega
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hA2 t h2⟩
        refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          dsimp only [P]
          rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
            hA.1.1.2, hA.1.2.2, hA.2.2]; omega⟩,
          ⟨by dsimp [c0]; rw [hf0, hA.1.1.2], by dsimp [c1]; rw [hf1, hA.1.2.2]⟩⟩,
          Prod.ext (Prod.ext hf0 hf1) hf2⟩
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_powersetCard, hB0, hB1, hB2]
  have hfac_eq : (Nat.factorial (M + n) : ℝ) =
      (Nat.choose (M + n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial M : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ M + n by omega)
    rw [Nat.add_sub_cancel] at h1
    exact_mod_cast h1.symm
  have hfac_pos : (0 : ℝ) < (Nat.factorial (M + n) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hch_pos : (0 : ℝ) < (Nat.choose (M + n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ M + n by omega)
  have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfM_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := by exact_mod_cast Nat.factorial_pos M
  calc (∑ σ : Equiv.Perm (Fin (M + n)),
          (secretaryMechWelfare .myopic r0 r1 (padVal M v) (padSignal M s) σ : ℝ)) /
        (Nat.factorial (M + n) : ℝ)
      ≤ (∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
          (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
            fun P ↦ c0 P = k0 ∧ c1 P = k1).card *
            ((Nat.factorial M : ℝ) *
              ∑ τ : Equiv.Perm (Fin n),
                (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ))) /
        (Nat.factorial (M + n) : ℝ) := by
          rw [← hgroup]
          exact div_le_div_of_nonneg_right hle_P hfac_pos.le
    _ = ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
          multivarHypergeomProb (M + n) n r0 r1 k0 k1 *
            ((∑ τ : Equiv.Perm (Fin n),
                (secretaryMechWelfare .myopic k0 (k0 + k1) v s τ : ℝ)) /
              (Nat.factorial n : ℝ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k0 hk0 ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k1 hk1 ↦ ?_
          rw [hcount k0 hk0 k1 hk1, multivarHypergeomProb_eq, hfac_eq]
          field_simp [hch_pos.ne', hfn_pos.ne', hfM_pos.ne']

/-- **Theorem 5 (`thm:secretary_farsighted_mechanism`, exact `4e`-approximation via the dummy-agent
limit, `main.tex:520,641-685`)**: for every `n ≥ 1` and monotone subadditive valuations `v`,
Algorithm 4 with `Multinomial(n; 1/2, 1/(2e), 1/2 - 1/(2e))` cutoffs achieves expected myopic
welfare at least `(1 / (4e)) * max_i v_i(s)`. -/
public theorem secretaryMechMultinomial_four_e_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (4 * Real.exp 1)) * (maxFarsightedVal v s : ℝ) ≤
      secretaryMechMultinomialExpectedWelfare .myopic v s := by
  let r0 : ℕ → ℕ := fun M ↦ secretaryMechSampleCutoff (M + n)
  let r1 : ℕ → ℕ := fun M ↦ secretaryMechObsCutoff (M + n)
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hr01 : ∀ M, r0 M ≤ r1 M := fun M ↦ Nat.le_add_right _ _
  have hr1 : ∀ M, r1 M ≤ M + n := fun M ↦ by
    dsimp only [r1, secretaryMechObsCutoff]
    have h1 : (⌊((M + n : ℕ) : ℝ) / (2 * Real.exp 1)⌋₊ : ℝ) ≤
        ((M + n : ℕ) : ℝ) / (2 * Real.exp 1) := Nat.floor_le (by positivity)
    have h2 : (((M + n) / 2 : ℕ) : ℝ) ≤ ((M + n : ℕ) : ℝ) / 2 := by
      have : 2 * ((M + n) / 2) ≤ M + n := Nat.mul_div_le (M + n) 2
      have hcast : 2 * (((M + n) / 2 : ℕ) : ℝ) ≤ ((M + n : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    have h3 : ((M + n : ℕ) : ℝ) / (2 * Real.exp 1) ≤ ((M + n : ℕ) : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith only [he_gt])
    have hsum : ((((M + n) / 2 + ⌊((M + n : ℕ) : ℝ) / (2 * Real.exp 1)⌋₊ : ℕ) : ℝ)) ≤
        ((M + n : ℕ) : ℝ) := by
      rw [Nat.cast_add]; linarith only [h1, h2, h3]
    exact_mod_cast hsum
  have hinv0 : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat n)
  have hr0_tend : Filter.Tendsto (fun M ↦ (r0 M : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun M ↦ (1 / 2 : ℝ) - 1 / ((M + n : ℕ) : ℝ))
      (h := fun _ ↦ (1 / 2 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hinv0
    · filter_upwards [Filter.eventually_ge_atTop 1] with M _
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hnat : M + n ≤ 2 * (r0 M) + 1 := by dsimp [r0, secretaryMechSampleCutoff]; omega
      have hR : ((M + n : ℕ) : ℝ) ≤ 2 * (r0 M : ℝ) + 1 := by exact_mod_cast hnat
      have h1 : ((M + n : ℕ) : ℝ) / 2 - 1 ≤ (r0 M : ℝ) := by linarith only [hR]
      have h2 := div_le_div_of_nonneg_right h1 hNpos.le
      rw [sub_div, div_div, mul_comm (2 : ℝ), ← div_div, div_self hNpos.ne'] at h2
      simpa [one_div] using h2
    · filter_upwards [Filter.eventually_ge_atTop 1] with M _
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hnat : 2 * r0 M ≤ M + n := Nat.mul_div_le (M + n) 2
      have hR : 2 * (r0 M : ℝ) ≤ ((M + n : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ hNpos]
      linarith only [hR]
  have hr1_tend : Filter.Tendsto (fun M ↦ ((r1 M - r0 M : ℕ) : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds (1 / (2 * Real.exp 1))) := by
    have hdiff_eq : ∀ M, r1 M - r0 M = ⌊((M + n : ℕ) : ℝ) / (2 * Real.exp 1)⌋₊ := fun M ↦
      Nat.add_sub_cancel_left _ _
    simp_rw [hdiff_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun M ↦ 1 / (2 * Real.exp 1) - 1 / ((M + n : ℕ) : ℝ))
      (h := fun _ ↦ 1 / (2 * Real.exp 1)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hinv0
    · filter_upwards [Filter.eventually_ge_atTop 1] with M _
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hlt := Nat.lt_floor_add_one (((M + n : ℕ) : ℝ) / (2 * Real.exp 1))
      have h1 : ((M + n : ℕ) : ℝ) / (2 * Real.exp 1) - 1 ≤
          (⌊((M + n : ℕ) : ℝ) / (2 * Real.exp 1)⌋₊ : ℝ) := by linarith only [hlt]
      have h2 := div_le_div_of_nonneg_right h1 hNpos.le
      conv_lhs at h2 => rw [sub_div, div_div, mul_comm (2 * Real.exp 1), ← div_div,
        div_self hNpos.ne']
      exact h2
    · filter_upwards [Filter.eventually_ge_atTop 1] with M _
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hle : (⌊((M + n : ℕ) : ℝ) / (2 * Real.exp 1)⌋₊ : ℝ) ≤
          ((M + n : ℕ) : ℝ) / (2 * Real.exp 1) := Nat.floor_le (by positivity)
      have h2 := div_le_div_of_nonneg_right hle hNpos.le
      conv_rhs at h2 => rw [div_div, mul_comm (2 * Real.exp 1), ← div_div, div_self hNpos.ne']
      exact h2
  have hlhs_tend : Filter.Tendsto
      (fun M : ℕ ↦ (1 / (4 * Real.exp 1) - 1 / (2 * ((M + n : ℕ) : ℝ))) *
        (maxFarsightedVal v s : ℝ))
      Filter.atTop (nhds ((1 / (4 * Real.exp 1)) * (maxFarsightedVal v s : ℝ))) := by
    have hhalf :
        Filter.Tendsto (fun M : ℕ ↦ 1 / (2 * ((M + n : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have := hinv0.const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using this
    simpa using (tendsto_const_nhds.sub hhalf).mul_const (maxFarsightedVal v s : ℝ)
  have hrhs_tend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k0 ∈ Finset.range (n + 1), ∑ k1 ∈ Finset.range (n - k0 + 1),
        multivarHypergeomProb (M + n) n (r0 M) (r1 M) k0 k1 *
          secretaryMechExpectedWelfare .myopic k0 (k0 + k1) v s)
      Filter.atTop (nhds (secretaryMechMultinomialExpectedWelfare .myopic v s)) := by
    unfold secretaryMechMultinomialExpectedWelfare
    refine tendsto_finsetSum _ fun k0 hk0 ↦ tendsto_finsetSum _ fun k1 hk1 ↦ ?_
    have hk0n : k0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0)
    have hk1n : k1 ≤ n - k0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
    have hlim := multivarHypergeomProb_tendsto_multinomial (show k0 + k1 ≤ n by omega)
      r0 r1 hr01 hr1 hr0_tend hr1_tend
    have hsub_eq : (1 : ℝ) - 1 / 2 - 1 / (2 * Real.exp 1) = 1 / 2 - 1 / (2 * Real.exp 1) := by ring
    rw [hsub_eq] at hlim
    exact hlim.mul_const _
  refine le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend fun M ↦ ?_
  have hfin := secretaryMech_finite_bound (show 1 ≤ M + n by omega)
    (padVal_mono M hmono) (padVal_isSubadditive M hsub) (padSignal M s)
  rw [maxFarsightedVal_padVal] at hfin
  exact hfin.trans (secretaryMech_pad_le_multivarHypergeom M (r0 M) (r1 M) (hr01 M) (hr1 M) v s)

/-- Farsighted welfare corollary of Theorem 5 (`main.tex:665`). -/
public theorem secretaryMechMultinomial_farsighted_four_e_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (4 * Real.exp 1)) * (maxFarsightedVal v s : ℝ) ≤
      secretaryMechMultinomialExpectedWelfare .farsighted v s := by
  refine (secretaryMechMultinomial_four_e_competitive hn hmono hsub s).trans ?_
  unfold secretaryMechMultinomialExpectedWelfare
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hrem_nn : 0 ≤ (1 / 2 : ℝ) - 1 / (2 * Real.exp 1) := by
    have : 1 / (2 * Real.exp 1) ≤ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [he_gt])
    linarith only [this]
  refine Finset.sum_le_sum fun k0 _ ↦ Finset.sum_le_sum fun k1 _ ↦ ?_
  have hw : 0 ≤ (Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
      (1 / 2 : ℝ) ^ k0 * (1 / (2 * Real.exp 1)) ^ k1 *
      (1 / 2 - 1 / (2 * Real.exp 1)) ^ (n - k0 - k1) := by positivity
  exact mul_le_mul_of_nonneg_left
    (secretaryMechExpectedWelfare_myopic_le_farsighted k0 (k0 + k1) hmono s) hw

end Papers.arxiv_2404_06293
