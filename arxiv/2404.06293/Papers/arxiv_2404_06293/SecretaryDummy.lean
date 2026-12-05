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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: Dummy-Agent Padding and Exact Non-Asymptotic `2e`-Approximation

Dummy-agent padding (`main.tex:520,607,683`), hypergeometric-to-binomial and
multivariate-hypergeometric-to-multinomial convergence, and the exact non-asymptotic
`2e`-approximation of Theorem 4 (`thm:secretary_farsighted_algo`) for every `n ≥ 1` in Section 4
of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent
Values* (`arXiv:2404.06293`).

## Main definitions

- `padSignal`, `unpadSignal`, `padVal`: zero-value dummy-agent padding (`main.tex:520`).
- `realPos`, `mergePerm`: fiber decomposition of permutations of `Fin (M + n)` by the `n` positions
  occupied by real agents.
- `hypergeomProb`, `multivarHypergeomProb`: 2-bin and 3-bin hypergeometric sampling weights.
- `secretaryAlgoBinomialExpectedWelfare`: Binomial(`n, 1/e`)-cutoff limit of Algorithm 3.

## Main results

- `hypergeomProb_tendsto_binomial`: convergence of 2-bin hypergeometric weights to Binomial(`n, p`).
- `multivarHypergeomProb_tendsto_multinomial`: convergence of 3-bin hypergeometric weights to
  Multinomial(`n; p0, p1, 1 - p0 - p1`).
- `secretaryAlgoBinomial_two_e_competitive`: exact non-asymptotic `2e`-approximation of Theorem 4
  for every `n ≥ 1` (`main.tex:520,538-540,607`), with farsighted corollary
  `secretaryAlgoBinomial_farsighted_two_e_competitive`.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Dummy-agent padding -/

/-- Pad a signal profile `s` with `M` dummy agents at indices `0, ..., M - 1` having signal `0`
(`main.tex:520`). Real agents occupy indices `M, ..., M + n - 1`. -/
@[expose]
public def padSignal {n : ℕ} (M : ℕ) (s : SignalProfile (Fin n)) : SignalProfile (Fin (M + n)) :=
  fun i ↦ if h : M ≤ i.val then s ⟨i.val - M, by omega⟩ else 0

/-- Extract the real-agent coordinates from a padded signal profile. -/
@[expose]
public def unpadSignal {n : ℕ} (M : ℕ) (s' : SignalProfile (Fin (M + n))) :
    SignalProfile (Fin n) :=
  fun j ↦ s' ⟨M + j.val, by omega⟩

/-- Pad valuations `v` with `M` dummy agents at indices `0, ..., M - 1` having valuation `0`
(`main.tex:520`). Real agent `M + j` evaluates `v j` on the real signals. -/
@[expose]
public def padVal {n : ℕ} (M : ℕ) (v : Fin n → Valuation (Fin n)) :
    Fin (M + n) → Valuation (Fin (M + n)) :=
  fun i s' ↦ if h : M ≤ i.val then v ⟨i.val - M, by omega⟩ (unpadSignal M s') else 0

@[simp]
public theorem padSignal_apply_of_ge {n : ℕ} (M : ℕ) (s : SignalProfile (Fin n))
    {i : Fin (M + n)} (h : M ≤ i.val) :
    padSignal M s i = s ⟨i.val - M, by omega⟩ := by
  simp [padSignal, h]

@[simp]
public theorem padSignal_apply_of_lt {n : ℕ} (M : ℕ) (s : SignalProfile (Fin n))
    {i : Fin (M + n)} (h : i.val < M) :
    padSignal M s i = 0 := by
  simp [padSignal, not_le.mpr h]

/-- Pointwise evaluation formula for `unpadSignal`. -/
public theorem unpadSignal_apply {n : ℕ} (M : ℕ) (s' : SignalProfile (Fin (M + n))) (j : Fin n) :
    unpadSignal M s' j = s' ⟨M + j.val, by omega⟩ := rfl

@[simp]
public theorem padVal_apply_of_ge {n : ℕ} (M : ℕ) (v : Fin n → Valuation (Fin n))
    {i : Fin (M + n)} (h : M ≤ i.val) (s' : SignalProfile (Fin (M + n))) :
    padVal M v i s' = v ⟨i.val - M, by omega⟩ (unpadSignal M s') := by
  simp [padVal, h]

@[simp]
public theorem padVal_apply_of_lt {n : ℕ} (M : ℕ) (v : Fin n → Valuation (Fin n))
    {i : Fin (M + n)} (h : i.val < M) (s' : SignalProfile (Fin (M + n))) :
    padVal M v i s' = 0 := by
  simp [padVal, not_le.mpr h]

/-- Padded valuations preserve monotonicity. -/
public theorem padVal_mono {n : ℕ} (M : ℕ) {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ a, Monotone (v a)) (i : Fin (M + n)) : Monotone (padVal M v i) := by
  intro s₁ s₂ hle
  unfold padVal
  split_ifs with h
  · exact hmono _ fun j ↦ hle ⟨M + j.val, by omega⟩
  · exact le_rfl

/-- Padded valuations preserve subadditivity over signals. -/
public theorem padVal_isSubadditive {n : ℕ} (M : ℕ) {v : Fin n → Valuation (Fin n)}
    (hsub : ∀ a, IsSubadditive (v a)) (i : Fin (M + n)) : IsSubadditive (padVal M v i) := by
  intro s' X
  unfold padVal
  split_ifs with h
  · let X_real : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ (⟨M + j.val, by omega⟩ : Fin (M + n)) ∈ X
    have h1 : unpadSignal M (restrictSignal s' X) =
        restrictSignal (unpadSignal M s') X_real := by
      ext j
      by_cases hj : (⟨M + j.val, by omega⟩ : Fin (M + n)) ∈ X <;>
        simp [unpadSignal_apply, X_real, hj]
    have h2 : unpadSignal M (restrictSignal s' Xᶜ) =
        restrictSignal (unpadSignal M s') X_realᶜ := by
      ext j
      by_cases hj : (⟨M + j.val, by omega⟩ : Fin (M + n)) ∈ X <;>
        simp [unpadSignal_apply, X_real, hj]
    rw [h1, h2]
    exact hsub ⟨i.val - M, by omega⟩ (unpadSignal M s') X_real
  · simp

/-- Padding with zero-value dummy agents preserves `maxFarsightedVal`. -/
public theorem maxFarsightedVal_padVal {n : ℕ} (M : ℕ) (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) :
    maxFarsightedVal (padVal M v) (padSignal M s) = maxFarsightedVal v s := by
  have hunpad : unpadSignal M (padSignal M s) = s := by
    ext j
    simp [unpadSignal, padSignal]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · unfold padVal
    split_ifs with h
    · rw [hunpad]
      exact Finset.le_sup (f := fun a ↦ v a s) (Finset.mem_univ _)
    · exact zero_le
  · have hle : padVal M v ⟨M + j.val, by omega⟩ (padSignal M s) ≤
        maxFarsightedVal (padVal M v) (padSignal M s) :=
      Finset.le_sup (f := fun i ↦ padVal M v i (padSignal M s))
        (Finset.mem_univ (⟨M + j.val, by omega⟩ : Fin (M + n)))
    have hval : padVal M v ⟨M + j.val, by omega⟩ (padSignal M s) = v j s := by
      simp only [padVal, hunpad, Nat.le_add_right, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    rwa [hval] at hle

/-! ### Permutation fiber decomposition by real-agent arrival positions -/

/-- The set of arrival positions occupied by real agents (indices `M, ..., M + n - 1`) under a
padded arrival ordering `σ : Perm (Fin (M + n))`. -/
public def realPos {n : ℕ} (M : ℕ) (σ : Equiv.Perm (Fin (M + n))) : Finset (Fin (M + n)) :=
  Finset.univ.filter fun t ↦ M ≤ (σ t).val

/-- Exactly `n` arrival positions are occupied by real agents. -/
public theorem card_realPos {n : ℕ} (M : ℕ) (σ : Equiv.Perm (Fin (M + n))) :
    (realPos M σ).card = n := by
  have heq : realPos M σ =
      Finset.univ.image (fun j : Fin n ↦ σ.symm ⟨M + j.val, by omega⟩) := by
    ext t
    simp only [realPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      exact ⟨⟨(σ t).val - M, by omega⟩, by
        apply σ.injective
        rw [σ.apply_symm_apply]
        apply Fin.ext; dsimp; omega⟩
    · rintro ⟨j, rfl⟩
      simp
  rw [heq, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ by
    have h1 := σ.symm.injective h
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)]
  simp

/-- Interleave a permutation `τ` of the `n` real agents at positions `P` (`P.card = n`) with a
permutation `δ` of the `M` dummy agents at positions `Pᶜ`. -/
public noncomputable def mergePerm {n M : ℕ} (P : Finset (Fin (M + n))) (hP : P.card = n)
    (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M)) : Equiv.Perm (Fin (M + n)) :=
  let hPc : Pᶜ.card = M := by rw [Finset.card_compl, Fintype.card_fin, hP]; omega
  let eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
  let ePc : Fin M ↪o Fin (M + n) := Pᶜ.orderEmbOfFin hPc
  { toFun := fun t ↦
      if ht : t ∈ P then
        let j := (Finset.orderIsoOfFin P hP).symm ⟨t, ht⟩
        ⟨M + (τ j).val, by omega⟩
      else
        let l := (Finset.orderIsoOfFin Pᶜ hPc).symm ⟨t, Finset.mem_compl.mpr ht⟩
        ⟨(δ l).val, by omega⟩
    invFun := fun a ↦
      if ha : M ≤ a.val then eP (τ.symm ⟨a.val - M, by omega⟩)
      else ePc (δ.symm ⟨a.val, by omega⟩)
    left_inv := fun t ↦ by
      by_cases ht : t ∈ P
      · simp only [ht, ↓reduceDIte]
        have hge : M ≤ M + (τ ((Finset.orderIsoOfFin P hP).symm ⟨t, ht⟩)).val := by omega
        simp only [hge, ↓reduceDIte]
        have hsub : (⟨M + (τ ((Finset.orderIsoOfFin P hP).symm ⟨t, ht⟩)).val - M,
            by omega⟩ : Fin n) = τ ((Finset.orderIsoOfFin P hP).symm ⟨t, ht⟩) :=
          Fin.ext (by dsimp; omega)
        rw [hsub, Equiv.symm_apply_apply]
        exact congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, ht⟩)
      · simp only [ht, ↓reduceDIte]
        have hlt : ¬ M ≤ (δ ((Finset.orderIsoOfFin Pᶜ hPc).symm
            ⟨t, Finset.mem_compl.mpr ht⟩)).val := by
          have := (δ ((Finset.orderIsoOfFin Pᶜ hPc).symm
            ⟨t, Finset.mem_compl.mpr ht⟩)).isLt
          omega
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨(δ ((Finset.orderIsoOfFin Pᶜ hPc).symm
            ⟨t, Finset.mem_compl.mpr ht⟩)).val, by omega⟩ : Fin M) =
            δ ((Finset.orderIsoOfFin Pᶜ hPc).symm ⟨t, Finset.mem_compl.mpr ht⟩) :=
          Fin.ext rfl
        rw [heq, Equiv.symm_apply_apply]
        exact congrArg Subtype.val
          ((Finset.orderIsoOfFin Pᶜ hPc).apply_symm_apply ⟨t, Finset.mem_compl.mpr ht⟩)
    right_inv := fun a ↦ by
      by_cases ha : M ≤ a.val
      · apply Fin.ext
        simp only [ha, ↓reduceDIte]
        have hmem : eP (τ.symm ⟨a.val - M, by omega⟩) ∈ P := Finset.orderEmbOfFin_mem P hP _
        simp only [hmem, ↓reduceDIte]
        have hsymm : (Finset.orderIsoOfFin P hP).symm
            ⟨eP (τ.symm ⟨a.val - M, by omega⟩), hmem⟩ = τ.symm ⟨a.val - M, by omega⟩ :=
          (Finset.orderIsoOfFin P hP).symm_apply_apply _
        rw [hsymm, Equiv.apply_symm_apply]
        dsimp; omega
      · apply Fin.ext
        simp only [ha, ↓reduceDIte]
        have hmem : ePc (δ.symm ⟨a.val, by omega⟩) ∈ Pᶜ := Finset.orderEmbOfFin_mem Pᶜ hPc _
        have hnot : ePc (δ.symm ⟨a.val, by omega⟩) ∉ P := Finset.mem_compl.mp hmem
        simp only [hnot, ↓reduceDIte]
        have hsymm : (Finset.orderIsoOfFin Pᶜ hPc).symm
            ⟨ePc (δ.symm ⟨a.val, by omega⟩), hmem⟩ = δ.symm ⟨a.val, by omega⟩ :=
          (Finset.orderIsoOfFin Pᶜ hPc).symm_apply_apply _
        rw [hsymm, Equiv.apply_symm_apply] }

/-- At the `j`-th real arrival position `P.orderEmbOfFin hP j`, `mergePerm P hP τ δ` places real
agent `M + τ j`. -/
public theorem mergePerm_apply_orderEmbOfFin {n M : ℕ} (P : Finset (Fin (M + n))) (hP : P.card = n)
    (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M)) (j : Fin n) :
    mergePerm P hP τ δ (P.orderEmbOfFin hP j) = ⟨M + (τ j).val, by omega⟩ := by
  have hmem : P.orderEmbOfFin hP j ∈ P := Finset.orderEmbOfFin_mem P hP j
  have hsymm : (Finset.orderIsoOfFin P hP).symm ⟨P.orderEmbOfFin hP j, hmem⟩ = j :=
    (Finset.orderIsoOfFin P hP).symm_apply_apply j
  simp [mergePerm, hmem, hsymm]

/-- At any dummy position `t ∉ P`, `mergePerm P hP τ δ` places a dummy agent `< M`. -/
public theorem mergePerm_apply_notMem_lt {n M : ℕ} (P : Finset (Fin (M + n))) (hP : P.card = n)
    (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M)) {t : Fin (M + n)} (ht : t ∉ P) :
    (mergePerm P hP τ δ t).val < M := by
  simp only [mergePerm, Equiv.coe_fn_mk, ht, ↓reduceDIte]
  exact (δ _).isLt

/-- The real-agent positions of `mergePerm P hP τ δ` are exactly `P`. -/
public theorem realPos_mergePerm {n M : ℕ} (P : Finset (Fin (M + n))) (hP : P.card = n)
    (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M)) :
    realPos M (mergePerm P hP τ δ) = P := by
  ext t
  simp only [realPos, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ht : t ∈ P
  · simp [mergePerm, ht]
  · simp [ht, not_le.mpr (mergePerm_apply_notMem_lt P hP τ δ ht)]

/-- Summing over permutations `σ` with `realPos M σ = P` factors over `Perm (Fin n) × Perm (Fin M)`
via `mergePerm`. -/
public theorem sum_realPos_fiber {n M : ℕ} (P : Finset (Fin (M + n))) (hP : P.card = n)
    (f : Equiv.Perm (Fin (M + n)) → ℝ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + n)) ↦ realPos M σ = P), f σ =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin M), f (mergePerm P hP p.1 p.2) := by
  let hPc : Pᶜ.card = M := by rw [Finset.card_compl, Fintype.card_fin, hP]; omega
  let eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
  let ePc : Fin M ↪o Fin (M + n) := Pᶜ.orderEmbOfFin hPc
  symm
  refine Finset.sum_bij (fun p _ ↦ mergePerm P hP p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, realPos_mergePerm P hP p.1 p.2⟩
  · intro p₁ _ p₂ _ heq
    apply Prod.ext
    · ext j
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (M + n)) ↦ (σ (eP j)).val) heq
      rw [mergePerm_apply_orderEmbOfFin, mergePerm_apply_orderEmbOfFin] at h1
      dsimp at h1; omega
    · ext l
      have hmem : ePc l ∈ Pᶜ := Finset.orderEmbOfFin_mem Pᶜ hPc l
      have hnot : ePc l ∉ P := Finset.mem_compl.mp hmem
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (M + n)) ↦ (σ (ePc l)).val) heq
      have hsymm : (Finset.orderIsoOfFin Pᶜ hPc).symm ⟨ePc l, hmem⟩ = l :=
        (Finset.orderIsoOfFin Pᶜ hPc).symm_apply_apply l
      simp only [mergePerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hsymm] at h1
      exact h1
  · intro σ hσ
    have hσP : realPos M σ = P := (Finset.mem_filter.mp hσ).2
    have hreal : ∀ t ∈ P, M ≤ (σ t).val := fun t ht ↦ by
      rw [← hσP, realPos, Finset.mem_filter] at ht; exact ht.2
    have hdummy : ∀ t ∉ P, (σ t).val < M := fun t ht ↦ by
      rw [← hσP, realPos, Finset.mem_filter] at ht; push Not at ht; exact ht (Finset.mem_univ t)
    have hreal_inv : ∀ a : Fin (M + n), M ≤ a.val → σ.symm a ∈ P := fun a ha ↦ by
      rw [← hσP, realPos, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using ha⟩
    have hdummy_inv : ∀ a : Fin (M + n), a.val < M → σ.symm a ∈ Pᶜ := fun a ha ↦ by
      rw [Finset.mem_compl, ← hσP, realPos, Finset.mem_filter]
      rintro ⟨-, hge⟩; simp only [Equiv.apply_symm_apply] at hge; omega
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun j ↦ ⟨(σ (eP j)).val - M, by
          have := hreal (eP j) (Finset.orderEmbOfFin_mem P hP j)
          have := (σ (eP j)).isLt; omega⟩
        invFun := fun b ↦ (Finset.orderIsoOfFin P hP).symm
          ⟨σ.symm ⟨M + b.val, by omega⟩, hreal_inv _ (by dsimp; omega)⟩
        left_inv := fun j ↦ by
          have hge := hreal (eP j) (Finset.orderEmbOfFin_mem P hP j)
          have h1 : (⟨M + ((σ (eP j)).val - M), by omega⟩ : Fin (M + n)) = σ (eP j) :=
            Fin.ext (by dsimp; omega)
          have h2 : σ.symm ⟨M + ((σ (eP j)).val - M), by omega⟩ = eP j := by
            rw [h1, Equiv.symm_apply_apply]
          have hsub : (⟨σ.symm ⟨M + ((σ (eP j)).val - M), by omega⟩,
              hreal_inv _ (by dsimp; omega)⟩ : P) =
              Finset.orderIsoOfFin P hP j := Subtype.ext h2
          exact (congrArg (Finset.orderIsoOfFin P hP).symm hsub).trans
            ((Finset.orderIsoOfFin P hP).symm_apply_apply j)
        right_inv := fun b ↦ by
          have h1 : eP ((Finset.orderIsoOfFin P hP).symm
              ⟨σ.symm ⟨M + b.val, by omega⟩, hreal_inv _ (by dsimp; omega)⟩) =
              σ.symm ⟨M + b.val, by omega⟩ :=
            congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply _)
          apply Fin.ext; dsimp; rw [h1, Equiv.apply_symm_apply]; dsimp; omega }
    let δ : Equiv.Perm (Fin M) :=
      { toFun := fun l ↦ ⟨(σ (ePc l)).val, hdummy (ePc l)
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Pᶜ hPc l))⟩
        invFun := fun b ↦ (Finset.orderIsoOfFin Pᶜ hPc).symm
          ⟨σ.symm ⟨b.val, by omega⟩, hdummy_inv _ (by dsimp; omega)⟩
        left_inv := fun l ↦ by
          have hlt := hdummy (ePc l) (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Pᶜ hPc l))
          have h1 : (⟨(σ (ePc l)).val, by omega⟩ : Fin (M + n)) = σ (ePc l) := Fin.ext rfl
          have h2 : σ.symm ⟨(σ (ePc l)).val, by omega⟩ = ePc l := by
            rw [h1, Equiv.symm_apply_apply]
          have hsub : (⟨σ.symm ⟨(σ (ePc l)).val, by omega⟩,
              hdummy_inv _ (by dsimp; omega)⟩ : (Pᶜ : Finset (Fin (M + n)))) =
              Finset.orderIsoOfFin Pᶜ hPc l := Subtype.ext h2
          exact (congrArg (Finset.orderIsoOfFin Pᶜ hPc).symm hsub).trans
            ((Finset.orderIsoOfFin Pᶜ hPc).symm_apply_apply l)
        right_inv := fun b ↦ by
          have h1 : ePc ((Finset.orderIsoOfFin Pᶜ hPc).symm
              ⟨σ.symm ⟨b.val, by omega⟩, hdummy_inv _ (by dsimp; omega)⟩) =
              σ.symm ⟨b.val, by omega⟩ :=
            congrArg Subtype.val ((Finset.orderIsoOfFin Pᶜ hPc).apply_symm_apply _)
          apply Fin.ext; dsimp; rw [h1, Equiv.apply_symm_apply] }
    refine ⟨(τ, δ), Finset.mem_univ _, ?_⟩
    ext t
    by_cases ht : t ∈ P
    · simp only [mergePerm, Equiv.coe_fn_mk, ht, ↓reduceDIte, τ]
      have h1 : eP ((Finset.orderIsoOfFin P hP).symm ⟨t, ht⟩) = t :=
        congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, ht⟩)
      rw [h1]
      have hge := hreal t ht
      omega
    · simp only [mergePerm, Equiv.coe_fn_mk, ht, ↓reduceDIte, δ]
      have h1 : ePc ((Finset.orderIsoOfFin Pᶜ hPc).symm ⟨t, Finset.mem_compl.mpr ht⟩) = t :=
        congrArg Subtype.val
          ((Finset.orderIsoOfFin Pᶜ hPc).apply_symm_apply ⟨t, Finset.mem_compl.mpr ht⟩)
      rw [h1]

/-- Number of real arrivals strictly before `r` is `≤ j.val` iff the `j`-th real arrival occurs at
position `≥ r`. -/
public theorem card_filter_lt_le_iff_orderEmbOfFin {n M : ℕ} (P : Finset (Fin (M + n)))
    (hP : P.card = n) (r : ℕ) (j : Fin n) :
    (P.filter fun t ↦ t.val < r).card ≤ j.val ↔ r ≤ (P.orderEmbOfFin hP j).val := by
  let eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
  have hcard_lt : (P.filter fun t ↦ t.val < (eP j).val).card = j.val := by
    have hbij_lt : (P.filter fun t ↦ t.val < (eP j).val).card = (Finset.Iio j).card := by
      refine Finset.card_bij (fun t ht ↦ (Finset.orderIsoOfFin P hP).symm
          ⟨t, (Finset.mem_filter.mp ht).1⟩) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_Iio]
        have h1 : eP ((Finset.orderIsoOfFin P hP).symm ⟨t, ht.1⟩) = t :=
          congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, ht.1⟩)
        exact eP.lt_iff_lt.mp (h1.symm ▸ ht.2)
      · intro t₁ _ t₂ _ h
        simpa using congrArg (fun x ↦ (Finset.orderIsoOfFin P hP x).1) h
      · intro i hi
        rw [Finset.mem_Iio] at hi
        refine ⟨eP i, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem P hP i,
          eP.lt_iff_lt.mpr hi⟩, (Finset.orderIsoOfFin P hP).symm_apply_apply i⟩
    rw [hbij_lt, Fin.card_Iio]
  constructor
  · intro hkj
    by_contra hlt
    push Not at hlt
    have hsub : insert (eP j) (P.filter fun t ↦ t.val < (eP j).val) ⊆
        P.filter fun t ↦ t.val < r := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem P hP j, hlt⟩
      · rw [Finset.mem_filter] at ht
        exact Finset.mem_filter.mpr ⟨ht.1, ht.2.trans hlt⟩
    have hnotmem : eP j ∉ P.filter fun t ↦ t.val < (eP j).val := by simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, hcard_lt] at hle
    omega
  · intro hrj
    have hsub : P.filter (fun t ↦ t.val < r) ⊆ P.filter (fun t ↦ t.val < (eP j).val) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, lt_of_lt_of_le ht.2 hrj⟩
    have hle := Finset.card_le_card hsub
    rwa [hcard_lt] at hle

/-- Unpadding the restricted signals observed up to the `j`-th real arrival recovers
`restrictSignal s (arrivedSet τ j)`. -/
public theorem unpadSignal_arrivedSet_mergePerm {n M : ℕ} (P : Finset (Fin (M + n)))
    (hP : P.card = n) (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M))
    (s : SignalProfile (Fin n)) (j : Fin n) :
    unpadSignal M (restrictSignal (padSignal M s)
        (arrivedSet (mergePerm P hP τ δ) (P.orderEmbOfFin hP j))) =
      restrictSignal s (arrivedSet τ j) := by
  set eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
  set σ := mergePerm P hP τ δ
  ext a
  by_cases ha : a ∈ arrivedSet τ j
  · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hmem : (⟨M + (τ i).val, by omega⟩ : Fin (M + n)) ∈ arrivedSet σ (eP j) :=
      Finset.mem_image.mpr ⟨eP i, Finset.mem_Iic.mpr (eP.le_iff_le.mpr (Finset.mem_Iic.mp hi)),
        mergePerm_apply_orderEmbOfFin P hP τ δ i⟩
    simp [unpadSignal_apply, padSignal, ha, hmem]
  · have hnot : (⟨M + a.val, by omega⟩ : Fin (M + n)) ∉ arrivedSet σ (eP j) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      have htP : t ∈ P := by
        by_contra hnotP
        have hlt : (σ t).val < M := mergePerm_apply_notMem_lt P hP τ δ hnotP
        have hval := congrArg Fin.val hteq
        dsimp at hval; omega
      let i := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
      have hti : eP i = t :=
        congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
      have hτi : τ i = a := by
        have := mergePerm_apply_orderEmbOfFin P hP τ δ i
        rw [hti, hteq] at this
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hij : i ≤ j := eP.le_iff_le.mp (hti.symm ▸ Finset.mem_Iic.mp ht)
      exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr hij, hτi⟩)
    simp [unpadSignal_apply, ha, hnot]

/-- Unpadding the restricted signals observed during the first `r` padded arrivals recovers
`restrictSignal s (arrivedPrefix τ k)` where `k = |P ∩ [0, r)|`. -/
public theorem unpadSignal_arrivedPrefix_mergePerm {n M : ℕ} (P : Finset (Fin (M + n)))
    (hP : P.card = n) (τ : Equiv.Perm (Fin n)) (δ : Equiv.Perm (Fin M))
    (s : SignalProfile (Fin n)) (r : ℕ) :
    unpadSignal M (restrictSignal (padSignal M s) (arrivedPrefix (mergePerm P hP τ δ) r)) =
      restrictSignal s (arrivedPrefix τ (P.filter fun t ↦ t.val < r).card) := by
  set eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
  set σ := mergePerm P hP τ δ
  set k := (P.filter fun t ↦ t.val < r).card
  ext a
  by_cases ha : a ∈ arrivedPrefix τ k
  · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    have hlt_r : (eP i).val < r := by
      by_contra hge
      push Not at hge
      have := (card_filter_lt_le_iff_orderEmbOfFin P hP r i).mpr hge
      omega
    have hmem : (⟨M + (τ i).val, by omega⟩ : Fin (M + n)) ∈ arrivedPrefix σ r :=
      Finset.mem_image.mpr ⟨eP i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩,
        mergePerm_apply_orderEmbOfFin P hP τ δ i⟩
    simp [unpadSignal_apply, padSignal, ha, hmem]
  · have hnot : (⟨M + a.val, by omega⟩ : Fin (M + n)) ∉ arrivedPrefix σ r := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
      have ht_r : t.val < r := (Finset.mem_filter.mp ht).2
      have htP : t ∈ P := by
        by_contra hnotP
        have hlt : (σ t).val < M := mergePerm_apply_notMem_lt P hP τ δ hnotP
        have hval := congrArg Fin.val hteq
        dsimp at hval; omega
      let i := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
      have hti : eP i = t :=
        congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
      have hτi : τ i = a := by
        have := mergePerm_apply_orderEmbOfFin P hP τ δ i
        rw [hti, hteq] at this
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hik : i.val < k := by
        by_contra hge
        push Not at hge
        have hrle := (card_filter_lt_le_iff_orderEmbOfFin P hP r i).mp hge
        rw [hti] at hrle; omega
      exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, hτi⟩)
    simp [unpadSignal_apply, ha, hnot]

/-! ### Hypergeometric-to-Binomial and 3-bin Multivariate-Hypergeometric-to-Multinomial limits -/

private theorem choose_mul_factorial_eq_prod_sub (a b : ℕ) :
    (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) =
      ∏ i ∈ Finset.range b, ((a : ℝ) - (i : ℝ)) := by
  have hnat : Nat.choose a b * Nat.factorial b = Nat.descFactorial a b := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : ((Nat.choose a b * Nat.factorial b : ℕ) : ℝ) = (Nat.descFactorial a b : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul] at hcast
  rw [hcast]
  clear hnat hcast
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ← ih]
    by_cases hab : b ≤ a
    · rw [Nat.cast_sub hab]; ring
    · have hzero : Nat.descFactorial a b = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hzero]

private theorem tendsto_prod_ratio_sub {n c k : ℕ} {p : ℝ} (r : ℕ → ℕ)
    (hr_tend : Filter.Tendsto (fun M ↦ (r M : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds p)) :
    Filter.Tendsto
      (fun M ↦ ∏ i ∈ Finset.range k,
        (((r M : ℝ) - (i : ℝ)) / (((M + n : ℕ) : ℝ) - (c : ℝ) - (i : ℝ))))
      Filter.atTop (nhds (p ^ k)) := by
  have hinv_zero : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat n)
  have hconst_div : ∀ a : ℝ,
      Filter.Tendsto (fun M : ℕ ↦ a / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds 0) := fun a ↦ by
    simpa [div_eq_mul_inv] using hinv_zero.const_mul a
  have hpow : (∏ _i ∈ Finset.range k, p) = p ^ k := by simp
  rw [← hpow]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  have hnum : Filter.Tendsto (fun M : ℕ ↦ (r M : ℝ) / ((M + n : ℕ) : ℝ) -
      (i : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds p) := by
    simpa using hr_tend.sub (hconst_div (i : ℝ))
  have hden : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) - ((c : ℝ) + (i : ℝ)) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hconst_div ((c : ℝ) + (i : ℝ)))
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (c + i + 1)] with M hM
  dsimp only [Pi.div_apply]
  have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
  calc ((r M : ℝ) / ((M + n : ℕ) : ℝ) - (i : ℝ) / ((M + n : ℕ) : ℝ)) /
        (1 - ((c : ℝ) + (i : ℝ)) / ((M + n : ℕ) : ℝ))
      = (((r M : ℝ) - (i : ℝ)) / ((M + n : ℕ) : ℝ)) /
        ((((M + n : ℕ) : ℝ) - (c : ℝ) - (i : ℝ)) / ((M + n : ℕ) : ℝ)) := by
          congr 1
          · rw [sub_div]
          · field_simp [hNpos.ne']; ring
    _ = ((r M : ℝ) - (i : ℝ)) / (((M + n : ℕ) : ℝ) - (c : ℝ) - (i : ℝ)) :=
        div_div_div_cancel_right₀ hNpos.ne' _ _

/-- Hypergeometric probability of `k` successes in `n` draws without replacement from a population
of size `N` with `r` marked items. -/
public noncomputable def hypergeomProb (N n r k : ℕ) : ℝ :=
  ((Nat.choose r k * Nat.choose (N - r) (n - k) : ℕ) : ℝ) / (Nat.choose N n : ℝ)

/-- Convergence of 2-bin hypergeometric weights to Binomial(`n, p`) as `M → ∞` with
`r_M / (M + n) → p`. -/
public theorem hypergeomProb_tendsto_binomial {n k : ℕ} (hkn : k ≤ n) {p : ℝ}
    (r : ℕ → ℕ) (hr_le : ∀ M, r M ≤ M + n)
    (hr_tend : Filter.Tendsto (fun M ↦ (r M : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun M ↦ hypergeomProb (M + n) n (r M) k) Filter.atTop
      (nhds ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))) := by
  have heq_ev : ∀ᶠ M in Filter.atTop,
      hypergeomProb (M + n) n (r M) k =
        (Nat.choose n k : ℝ) *
          (∏ i ∈ Finset.range k,
            (((r M : ℝ) - (i : ℝ)) / (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ)))) *
          (∏ j ∈ Finset.range (n - k),
            ((((M + n - r M : ℕ) : ℝ) - (j : ℝ)) /
              (((M + n : ℕ) : ℝ) - (k : ℝ) - (j : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with M hM
    unfold hypergeomProb
    have hpos_ch : (0 : ℝ) < (Nat.choose (M + n) n : ℝ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ M + n by omega)
    have hpos_fn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hch_n : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
        (Nat.factorial n : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hprod_N :
        (∏ l ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (l : ℝ))) =
          (∏ i ∈ Finset.range k, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) *
            (∏ j ∈ Finset.range (n - k), (((M + n : ℕ) : ℝ) - (k : ℝ) - (j : ℝ))) := by
      have hsplit : (∏ l ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (l : ℝ))) =
          ∏ l ∈ Finset.range (k + (n - k)), (((M + n : ℕ) : ℝ) - (l : ℝ)) := by
        rw [Nat.add_sub_of_le hkn]
      rw [hsplit, Finset.prod_range_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ by simp
      · refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    have hprod_N_ne : (∏ l ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (l : ℝ))) ≠ 0 := by
      rw [← choose_mul_factorial_eq_prod_sub (M + n) n]
      exact mul_ne_zero hpos_ch.ne' hpos_fn.ne'
    have hprod_k_ne : (∏ i ∈ Finset.range k, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) ≠ 0 := by
      rw [hprod_N] at hprod_N_ne; exact left_ne_zero_of_mul hprod_N_ne
    have hprod_nk_ne :
        (∏ j ∈ Finset.range (n - k), (((M + n : ℕ) : ℝ) - (k : ℝ) - (j : ℝ))) ≠ 0 := by
      rw [hprod_N] at hprod_N_ne; exact right_ne_zero_of_mul hprod_N_ne
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Nat.cast_mul,
      ← choose_mul_factorial_eq_prod_sub (r M) k,
      ← choose_mul_factorial_eq_prod_sub (M + n - r M) (n - k)]
    have hden : (Nat.choose (M + n) n : ℝ) * (Nat.factorial n : ℝ) =
        (∏ i ∈ Finset.range k, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) *
          (∏ j ∈ Finset.range (n - k), (((M + n : ℕ) : ℝ) - (k : ℝ) - (j : ℝ))) := by
      rw [← hprod_N, choose_mul_factorial_eq_prod_sub (M + n) n]
    field_simp [hpos_ch.ne', hprod_k_ne, hprod_nk_ne]
    linear_combination
      (Nat.choose (r M) k : ℝ) * (Nat.choose (M + n - r M) (n - k) : ℝ) *
        (-hden - (Nat.choose (M + n) n : ℝ) * hch_n)
  rw [Filter.tendsto_congr' heq_ev]
  have hcomp_tend : Filter.Tendsto (fun M ↦ ((M + n - r M : ℕ) : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds (1 - p)) := by
    have h1 : Filter.Tendsto (fun M ↦ (1 : ℝ) - (r M : ℝ) / ((M + n : ℕ) : ℝ))
        Filter.atTop (nhds (1 - p)) := tendsto_const_nhds.sub hr_tend
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
    rw [Nat.cast_sub (hr_le M), sub_div, div_self hNpos.ne']
  have hfac1 := tendsto_prod_ratio_sub (c := 0) (k := k) r hr_tend
  have hfac2 := tendsto_prod_ratio_sub (c := k) (k := n - k) (fun M ↦ M + n - r M) hcomp_tend
  simpa [mul_assoc] using (hfac1.const_mul (Nat.choose n k : ℝ)).mul hfac2

/-- 3-bin multivariate hypergeometric probability of `(k0, k1, n - k0 - k1)` items falling in
`[0, r0)`, `[r0, r1)`, `[r1, N)` among `n` draws without replacement from `[0, N)`. -/
public noncomputable def multivarHypergeomProb (N n r0 r1 k0 k1 : ℕ) : ℝ :=
  ((Nat.choose r0 k0 * Nat.choose (r1 - r0) k1 * Nat.choose (N - r1) (n - k0 - k1) : ℕ) : ℝ) /
    (Nat.choose N n : ℝ)

/-- Explicit formula for `multivarHypergeomProb`. -/
public theorem multivarHypergeomProb_eq (N n r0 r1 k0 k1 : ℕ) :
    multivarHypergeomProb N n r0 r1 k0 k1 =
      ((Nat.choose r0 k0 * Nat.choose (r1 - r0) k1 * Nat.choose (N - r1) (n - k0 - k1) : ℕ) : ℝ) /
        (Nat.choose N n : ℝ) := by
  rfl

/-- Convergence of 3-bin multivariate hypergeometric weights to
`Multinomial(n; p0, p1, 1 - p0 - p1)` as `M → ∞`. -/
public theorem multivarHypergeomProb_tendsto_multinomial {n k0 k1 : ℕ} (hk : k0 + k1 ≤ n)
    {p0 p1 : ℝ} (r0 r1 : ℕ → ℕ) (hr01 : ∀ M, r0 M ≤ r1 M) (hr1 : ∀ M, r1 M ≤ M + n)
    (hr0_tend : Filter.Tendsto (fun M ↦ (r0 M : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds p0))
    (hr1_tend : Filter.Tendsto (fun M ↦ ((r1 M - r0 M : ℕ) : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds p1)) :
    Filter.Tendsto (fun M ↦ multivarHypergeomProb (M + n) n (r0 M) (r1 M) k0 k1) Filter.atTop
      (nhds ((Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
        p0 ^ k0 * p1 ^ k1 * (1 - p0 - p1) ^ (n - k0 - k1))) := by
  have heq_ev : ∀ᶠ M in Filter.atTop,
      multivarHypergeomProb (M + n) n (r0 M) (r1 M) k0 k1 =
        (Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ) *
          (∏ i ∈ Finset.range k0,
            (((r0 M : ℝ) - (i : ℝ)) / (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ)))) *
          (∏ j ∈ Finset.range k1,
            ((((r1 M - r0 M : ℕ) : ℝ) - (j : ℝ)) / (((M + n : ℕ) : ℝ) - (k0 : ℝ) - (j : ℝ)))) *
          (∏ l ∈ Finset.range (n - k0 - k1),
            ((((M + n - r1 M : ℕ) : ℝ) - (l : ℝ)) /
              (((M + n : ℕ) : ℝ) - ((k0 + k1 : ℕ) : ℝ) - (l : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with M hM
    unfold multivarHypergeomProb
    have hpos_ch : (0 : ℝ) < (Nat.choose (M + n) n : ℝ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ M + n by omega)
    have hpos_fn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hch1 : (Nat.choose n k0 : ℝ) * (Nat.factorial k0 : ℝ) * (Nat.factorial (n - k0) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k0 ≤ n by omega)
    have hch2 : (Nat.choose (n - k0) k1 : ℝ) * (Nat.factorial k1 : ℝ) *
        (Nat.factorial (n - k0 - k1) : ℝ) = (Nat.factorial (n - k0) : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k1 ≤ n - k0 by omega)
    have hprod_N :
        (∏ m ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (m : ℝ))) =
          (∏ i ∈ Finset.range k0, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) *
          (∏ j ∈ Finset.range k1, (((M + n : ℕ) : ℝ) - (k0 : ℝ) - (j : ℝ))) *
          (∏ l ∈ Finset.range (n - k0 - k1),
            (((M + n : ℕ) : ℝ) - ((k0 + k1 : ℕ) : ℝ) - (l : ℝ))) := by
      have hsplit : (∏ m ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (m : ℝ))) =
          ∏ m ∈ Finset.range ((k0 + k1) + (n - k0 - k1)), (((M + n : ℕ) : ℝ) - (m : ℝ)) := by
        rw [show (k0 + k1) + (n - k0 - k1) = n by omega]
      rw [hsplit, Finset.prod_range_add, Finset.prod_range_add]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ by simp
        · refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      · refine Finset.prod_congr rfl fun l _ ↦ by push_cast; ring
    have hprod_N_ne : (∏ m ∈ Finset.range n, (((M + n : ℕ) : ℝ) - (m : ℝ))) ≠ 0 := by
      rw [← choose_mul_factorial_eq_prod_sub (M + n) n]
      exact mul_ne_zero hpos_ch.ne' hpos_fn.ne'
    have hprod_01_ne :
        ((∏ i ∈ Finset.range k0, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) *
          (∏ j ∈ Finset.range k1, (((M + n : ℕ) : ℝ) - (k0 : ℝ) - (j : ℝ)))) ≠ 0 := by
      rw [hprod_N] at hprod_N_ne; exact left_ne_zero_of_mul hprod_N_ne
    have hp0_ne : (∏ i ∈ Finset.range k0, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) ≠ 0 :=
      left_ne_zero_of_mul hprod_01_ne
    have hp1_ne : (∏ j ∈ Finset.range k1, (((M + n : ℕ) : ℝ) - (k0 : ℝ) - (j : ℝ))) ≠ 0 :=
      right_ne_zero_of_mul hprod_01_ne
    have hp2_ne : (∏ l ∈ Finset.range (n - k0 - k1),
        (((M + n : ℕ) : ℝ) - ((k0 + k1 : ℕ) : ℝ) - (l : ℝ))) ≠ 0 := by
      rw [hprod_N] at hprod_N_ne; exact right_ne_zero_of_mul hprod_N_ne
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib,
      Nat.cast_mul, Nat.cast_mul,
      ← choose_mul_factorial_eq_prod_sub (r0 M) k0,
      ← choose_mul_factorial_eq_prod_sub (r1 M - r0 M) k1,
      ← choose_mul_factorial_eq_prod_sub (M + n - r1 M) (n - k0 - k1)]
    have hden : (Nat.choose (M + n) n : ℝ) * (Nat.factorial n : ℝ) =
        (∏ i ∈ Finset.range k0, (((M + n : ℕ) : ℝ) - (0 : ℕ) - (i : ℝ))) *
        (∏ j ∈ Finset.range k1, (((M + n : ℕ) : ℝ) - (k0 : ℝ) - (j : ℝ))) *
        (∏ l ∈ Finset.range (n - k0 - k1),
          (((M + n : ℕ) : ℝ) - ((k0 + k1 : ℕ) : ℝ) - (l : ℝ))) := by
      rw [← hprod_N, choose_mul_factorial_eq_prod_sub (M + n) n]
    have hch_all : (Nat.factorial n : ℝ) = (Nat.choose n k0 : ℝ) * (Nat.factorial k0 : ℝ) *
        ((Nat.choose (n - k0) k1 : ℝ) * (Nat.factorial k1 : ℝ) *
          (Nat.factorial (n - k0 - k1) : ℝ)) := by
      rw [← hch1, ← hch2]
    field_simp [hpos_ch.ne', hp0_ne, hp1_ne, hp2_ne]
    linear_combination
      (Nat.choose (r0 M) k0 : ℝ) * (Nat.choose (r1 M - r0 M) k1 : ℝ) *
        (Nat.choose (M + n - r1 M) (n - k0 - k1) : ℝ) *
        (-hden + (Nat.choose (M + n) n : ℝ) * hch_all)
  rw [Filter.tendsto_congr' heq_ev]
  have hcomp_tend : Filter.Tendsto (fun M ↦ ((M + n - r1 M : ℕ) : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds (1 - p0 - p1)) := by
    have h1 : Filter.Tendsto (fun M ↦ (1 : ℝ) - (r0 M : ℝ) / ((M + n : ℕ) : ℝ) -
        ((r1 M - r0 M : ℕ) : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds (1 - p0 - p1)) :=
      (tendsto_const_nhds.sub hr0_tend).sub hr1_tend
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
    rw [Nat.cast_sub (hr1 M), Nat.cast_sub (hr01 M)]
    field_simp [hNpos.ne']
    ring
  have hf0 := tendsto_prod_ratio_sub (c := 0) (k := k0) r0 hr0_tend
  have hf1 := tendsto_prod_ratio_sub (c := k0) (k := k1) (fun M ↦ r1 M - r0 M) hr1_tend
  have hf2 := tendsto_prod_ratio_sub (c := k0 + k1) (k := n - k0 - k1)
    (fun M ↦ M + n - r1 M) hcomp_tend
  simpa [mul_assoc] using
    (((hf0.const_mul ((Nat.choose n k0 : ℝ) * (Nat.choose (n - k0) k1 : ℝ))).mul hf1).mul hf2)

/-! ### Exact non-asymptotic `2e`-approximation of Theorem 4 via dummy-agent limit -/

/-- Binomial(`n, 1/e`)-cutoff expected welfare of Algorithm 3: the exact `M → ∞` dummy-agent limit
(`main.tex:520,607`). -/
public noncomputable def secretaryAlgoBinomialExpectedWelfare {n : ℕ} (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * (Real.exp (-1)) ^ k * (1 - Real.exp (-1)) ^ (n - k) *
      secretaryAlgoExpectedWelfare mode k v s

/-- Coupling between dummy-padded Algorithm 3 on `M + n` agents (cutoff `r`) and the hypergeometric
mixture of unpadded Algorithm 3 on `n` real agents (`main.tex:520,607`). -/
private theorem secretaryAlgo_pad_le_hypergeom {n : ℕ} (M r : ℕ) (hr : r ≤ M + n)
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    secretaryAlgoExpectedWelfare .myopic r (padVal M v) (padSignal M s) ≤
      ∑ k ∈ Finset.range (n + 1),
        hypergeomProb (M + n) n r k * secretaryAlgoExpectedWelfare .myopic k v s := by
  classical
  have hfiber : ∀ (P : Finset (Fin (M + n))) (hP : P.card = n),
      let k := (P.filter fun t ↦ t.val < r).card
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + n)) ↦ realPos M σ = P),
        (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ) ≤
      (Nat.factorial M : ℝ) *
        ∑ τ : Equiv.Perm (Fin n), (secretaryAlgoWelfare .myopic k v s τ : ℝ) := by
    intro P hP k
    let eP : Fin n ↪o Fin (M + n) := P.orderEmbOfFin hP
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
    have hk_iff : ∀ j : Fin n, k ≤ j.val ↔ r ≤ (eP j).val :=
      card_filter_lt_le_iff_orderEmbOfFin P hP r
    have hunpad : ∀ j : Fin n,
        unpadSignal M (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
          restrictSignal s (arrivedSet τ j) :=
      unpadSignal_arrivedSet_mergePerm P hP τ δ s
    have hbest_real_iff : ∀ j : Fin n,
        (σ (eP j) = secretaryBest (padVal M v) (padSignal M s)
          (arrivedSet σ (eP j)) (arrivedSet_nonempty σ (eP j))) ↔
        (τ j = secretaryBest v s (arrivedSet τ j) (arrivedSet_nonempty τ j)) := by
      intro j
      rw [secretaryBest_eq, secretaryBest_eq, eq_bestBy_iff, eq_bestBy_iff]
      have hmem1 : σ (eP j) ∈ arrivedSet σ (eP j) :=
        Finset.mem_image.mpr ⟨eP j, Finset.mem_Iic.mpr le_rfl, rfl⟩
      have hmem2 : τ j ∈ arrivedSet τ j :=
        Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr le_rfl, rfl⟩
      simp only [hmem1, hmem2, true_and]
      have hval_j : padVal M v (σ (eP j)) (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
          v (τ j) (restrictSignal s (arrivedSet τ j)) := by
        rw [hσ_real j]
        simp only [padVal, hunpad j, Nat.le_add_right, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      constructor
      · intro hdom b hb hne
        rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
        have hb' : σ (eP i) ∈ arrivedSet σ (eP j) :=
          Finset.mem_image.mpr ⟨eP i, Finset.mem_Iic.mpr (eP.le_iff_le.mpr (Finset.mem_Iic.mp hi)),
            rfl⟩
        have hne' : σ (eP i) ≠ σ (eP j) := fun heq ↦ hne (by
          rw [hσ_real i, hσ_real j] at heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        have hval_i : padVal M v (σ (eP i))
            (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
            v (τ i) (restrictSignal s (arrivedSet τ j)) := by
          rw [hσ_real i]
          simp only [padVal, hunpad j, Nat.le_add_right, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        rcases hdom (σ (eP i)) hb' hne' with hlt | ⟨heq, hlt⟩
        · rw [hval_i, hval_j] at hlt; exact Or.inl hlt
        · rw [hval_i, hval_j] at heq
          rw [hσ_real i, hσ_real j] at hlt
          exact Or.inr ⟨heq, Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; dsimp at this; omega)⟩
      · intro hdom x hx hne
        by_cases hxM : M ≤ x.val
        · rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htP : t ∈ P := by
            by_contra hnot; exact not_lt.mpr hxM (hσ_dummy t hnot)
          let i := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
          have hti : eP i = t :=
            congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
          have hmem_i : τ i ∈ arrivedSet τ j :=
            Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr
              (eP.le_iff_le.mp (show eP i ≤ eP j from hti.symm ▸ Finset.mem_Iic.mp ht)), rfl⟩
          have hne_i : τ i ≠ τ j := fun heq ↦ hne (by
            rw [← hti, hσ_real i, hσ_real j]
            exact Fin.ext (by dsimp; rw [heq]))
          have hval_i : padVal M v (σ t) (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
              v (τ i) (restrictSignal s (arrivedSet τ j)) := by
            rw [← hti, hσ_real i]
            simp only [padVal, hunpad j, Nat.le_add_right, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          rcases hdom (τ i) hmem_i hne_i with hlt | ⟨heq, hlt⟩
          · rw [hval_i, hval_j]; exact Or.inl hlt
          · rw [hval_i, hval_j, ← hti, hσ_real i, hσ_real j]
            exact Or.inr ⟨heq, Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hlt; omega)⟩
        · have hval_x : padVal M v x
              (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) = 0 := by
            simp [padVal, hxM]
          rw [hval_x]
          rcases eq_or_lt_of_le (zero_le (a := padVal M v (σ (eP j))
            (restrictSignal (padSignal M s) (arrivedSet σ (eP j))))) with h0 | hpos
          · right
            refine ⟨h0, ?_⟩
            rw [hσ_real j]
            exact Fin.lt_def.mpr (by dsimp; omega)
          · exact Or.inl hpos
    change (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ) ≤
      (secretaryAlgoWelfare .myopic k v s τ : ℝ)
    rw [secretaryAlgoWelfare_eq, secretaryAlgoWelfare_eq]
    cases hT : secretaryAlgoStoppingTime r (padVal M v) (padSignal M s) σ with
    | none => exact NNReal.coe_nonneg _
    | some t =>
      dsimp only
      by_cases htP : t ∈ P
      · let j := (Finset.orderIsoOfFin P hP).symm ⟨t, htP⟩
        have htj : eP j = t :=
          congrArg Subtype.val ((Finset.orderIsoOfFin P hP).apply_symm_apply ⟨t, htP⟩)
        have hTspec := (bestStoppingTime_eq_some_iff r (secretaryBest (padVal M v) (padSignal M s))
          σ t).mp (by rwa [secretaryAlgoStoppingTime_eq] at hT)
        have hkj : k ≤ j.val := (hk_iff j).mpr (htj.symm ▸ hTspec.1.1)
        have hbest_j : τ j = secretaryBest v s (arrivedSet τ j) (arrivedSet_nonempty τ j) :=
          (hbest_real_iff j).mp (htj ▸ hTspec.1.2)
        have hτ_stop : secretaryAlgoStoppingTime k v s τ = some j := by
          rw [secretaryAlgoStoppingTime_eq, bestStoppingTime_eq_some_iff]
          refine ⟨⟨hkj, hbest_j⟩, fun i hij ↦ ?_⟩
          rintro ⟨hki, hbest_i⟩
          have hri : r ≤ (eP i).val := (hk_iff i).mp hki
          have hlt_t : eP i < t := htj ▸ (eP.lt_iff_lt.mpr hij)
          exact hTspec.2 (eP i) hlt_t ⟨hri, (hbest_real_iff i).mpr hbest_i⟩
        rw [hτ_stop, ← htj, hσ_real j]
        dsimp only
        have hval_eq : padVal M v ⟨M + (τ j).val, by omega⟩
            (restrictSignal (padSignal M s) (arrivedSet σ (eP j))) =
            v (τ j) (restrictSignal s (arrivedSet τ j)) := by
          simp only [padVal, hunpad j, Nat.le_add_right, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hval_eq]
      · have hlt := hσ_dummy t htP
        have h0 : padVal M v (σ t) (restrictSignal (padSignal M s) (arrivedSet σ t)) = 0 := by
          simp [padVal, not_le.mpr hlt]
        rw [h0]
        exact NNReal.coe_nonneg _
  rw [secretaryAlgoExpectedWelfare_eq]
  simp_rw [secretaryAlgoExpectedWelfare_eq, uniformPermExpect_eq]
  have hfib_sum :
      ∑ σ : Equiv.Perm (Fin (M + n)),
        (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ) =
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M + n)) ↦ realPos M σ = P),
          (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := realPos M)]
    intro σ _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_realPos M σ⟩
  have hle_P :
      ∑ σ : Equiv.Perm (Fin (M + n)),
        (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ) ≤
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n),
            (secretaryAlgoWelfare .myopic (P.filter fun t ↦ t.val < r).card v s τ : ℝ) := by
    rw [hfib_sum]
    exact Finset.sum_le_sum fun P hP ↦ hfiber P (Finset.mem_powersetCard.mp hP).2
  have hgroup_k :
      ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n),
            (secretaryAlgoWelfare .myopic (P.filter fun t ↦ t.val < r).card v s τ : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
          fun P ↦ (P.filter fun t ↦ t.val < r).card = k).card *
          ((Nat.factorial M : ℝ) *
            ∑ τ : Equiv.Perm (Fin n), (secretaryAlgoWelfare .myopic k v s τ : ℝ)) := by
    have hfib_k :
        ∑ P ∈ (Finset.univ : Finset (Fin (M + n))).powersetCard n,
          (Nat.factorial M : ℝ) *
            ∑ τ : Equiv.Perm (Fin n),
              (secretaryAlgoWelfare .myopic (P.filter fun t ↦ t.val < r).card v s τ : ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ P ∈ ((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
              (fun P ↦ (P.filter fun t ↦ t.val < r).card = k),
            (Nat.factorial M : ℝ) *
              ∑ τ : Equiv.Perm (Fin n),
                (secretaryAlgoWelfare .myopic (P.filter fun t ↦ t.val < r).card v s τ : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun P : Finset (Fin (M + n)) ↦ (P.filter fun t ↦ t.val < r).card)]
      intro P hP
      rw [Finset.mem_range]
      have hle := Finset.card_filter_le P (fun t ↦ t.val < r)
      rw [(Finset.mem_powersetCard.mp hP).2] at hle; omega
    rw [hfib_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : ∀ P ∈ ((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
        (fun P ↦ (P.filter fun t ↦ t.val < r).card = k),
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n),
            (secretaryAlgoWelfare .myopic (P.filter fun t ↦ t.val < r).card v s τ : ℝ) =
        (Nat.factorial M : ℝ) *
          ∑ τ : Equiv.Perm (Fin n), (secretaryAlgoWelfare .myopic k v s τ : ℝ) := fun P hP ↦ by
      rw [(Finset.mem_filter.mp hP).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcount_k : ∀ k ∈ Finset.range (n + 1),
      (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
        fun P ↦ (P.filter fun t ↦ t.val < r).card = k).card =
      Nat.choose r k * Nat.choose (M + n - r) (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let L : Finset (Fin (M + n)) := Finset.univ.filter fun t ↦ t.val < r
    let R : Finset (Fin (M + n)) := Finset.univ.filter fun t ↦ ¬ t.val < r
    have hLcard : L.card = r := by
      have hLeq : L = arrivedPrefix (Equiv.refl (Fin (M + n))) r := by
        ext t; simp [L]
      rw [hLeq]
      exact card_arrivedPrefix (Equiv.refl (Fin (M + n))) hr
    have hRcard : R.card = M + n - r := by
      have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : L ∪ R = Finset.univ := by
        ext t; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      have hsum : L.card + R.card = M + n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hbij :
        (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
          fun P ↦ (P.filter fun t ↦ t.val < r).card = k).card =
        (L.powersetCard k ×ˢ R.powersetCard (n - k)).card := by
      refine Finset.card_bij (fun P _ ↦ (P.filter (·.val < r), P.filter (fun t ↦ ¬ t.val < r)))
        ?_ ?_ ?_
      · intro P hP
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        have hdisj : Disjoint (P.filter (·.val < r)) (P.filter (fun t ↦ ¬ t.val < r)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hsum : (P.filter (·.val < r)).card + (P.filter (fun t ↦ ¬ t.val < r)).card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, hP.1.2]
        dsimp only
        exact ⟨⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩,
          hP.2⟩,
          ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩,
          by omega⟩⟩
      · intro P₁ _ P₂ _ heq
        have h1 : P₁.filter (·.val < r) = P₂.filter (·.val < r) := congrArg Prod.fst heq
        have h2 : P₁.filter (fun t ↦ ¬ t.val < r) = P₂.filter (fun t ↦ ¬ t.val < r) :=
          congrArg Prod.snd heq
        rw [← Finset.filter_union_filter_not_eq (fun t : Fin (M + n) ↦ t.val < r) P₁,
          ← Finset.filter_union_filter_not_eq (fun t : Fin (M + n) ↦ t.val < r) P₂, h1, h2]
      · intro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        have hdisj : Disjoint A B :=
          Finset.disjoint_left.mpr fun t htA htB ↦
            (Finset.mem_filter.mp (hAB.2.1 htB)).2 (Finset.mem_filter.mp (hAB.1.1 htA)).2
        have hfiltA : (A ∪ B).filter (fun t : Fin (M + n) ↦ t.val < r) = A := by
          ext t; simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨h, hlt⟩ ↦ h.elim id fun htB ↦
              absurd hlt (Finset.mem_filter.mp (hAB.2.1 htB)).2,
            fun htA ↦ ⟨Or.inl htA, (Finset.mem_filter.mp (hAB.1.1 htA)).2⟩⟩
        have hfiltB : (A ∪ B).filter (fun t : Fin (M + n) ↦ ¬ t.val < r) = B := by
          ext t; simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨h, hnlt⟩ ↦ h.elim
              (fun htA ↦ absurd (Finset.mem_filter.mp (hAB.1.1 htA)).2 hnlt) id,
            fun htB ↦ ⟨Or.inr htB, (Finset.mem_filter.mp (hAB.2.1 htB)).2⟩⟩
        refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2]; omega⟩,
          by rw [hfiltA, hAB.1.2]⟩, Prod.ext hfiltA hfiltB⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hLcard,
      hRcard]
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
          (secretaryAlgoWelfare .myopic r (padVal M v) (padSignal M s) σ : ℝ)) /
        (Nat.factorial (M + n) : ℝ)
      ≤ (∑ k ∈ Finset.range (n + 1),
          (((Finset.univ : Finset (Fin (M + n))).powersetCard n).filter
            fun P ↦ (P.filter fun t ↦ t.val < r).card = k).card *
            ((Nat.factorial M : ℝ) *
              ∑ τ : Equiv.Perm (Fin n), (secretaryAlgoWelfare .myopic k v s τ : ℝ))) /
        (Nat.factorial (M + n) : ℝ) := by
          rw [← hgroup_k]; exact div_le_div_of_nonneg_right hle_P hfac_pos.le
    _ = ∑ k ∈ Finset.range (n + 1),
          hypergeomProb (M + n) n r k *
            ((∑ τ : Equiv.Perm (Fin n), (secretaryAlgoWelfare .myopic k v s τ : ℝ)) /
              (Nat.factorial n : ℝ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hcount_k k hk, hypergeomProb, hfac_eq]
          field_simp [hch_pos.ne', hfn_pos.ne', hfM_pos.ne']

/-- **Theorem 4 (`thm:secretary_farsighted_algo`, exact `2e`-approximation via the dummy-agent
limit, `main.tex:520,538-540,607`)**: for every `n ≥ 1` and monotone subadditive valuations `v`,
Algorithm 3 with Binomial(`n, 1/e`) cutoff (the `M → ∞` dummy-agent limit) achieves expected
myopic welfare at least `(1 / (2e)) * max_i v_i(s)`. -/
public theorem secretaryAlgoBinomial_two_e_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (2 * Real.exp 1)) * (maxFarsightedVal v s : ℝ) ≤
      secretaryAlgoBinomialExpectedWelfare .myopic v s := by
  let r : ℕ → ℕ := fun M ↦ secretaryAlgoCutoff (M + n)
  have he_gt1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hr_le : ∀ M, r M ≤ M + n := fun M ↦ by
    have h1 : (r M : ℝ) ≤ ((M + n : ℕ) : ℝ) / Real.exp 1 := by
      dsimp only [r]; rw [secretaryAlgoCutoff_eq]; exact Nat.floor_le (by positivity)
    have h2 : ((M + n : ℕ) : ℝ) / Real.exp 1 ≤ ((M + n : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) he_gt1.le
    exact_mod_cast (h1.trans h2)
  have hr_tend : Filter.Tendsto (fun M ↦ (r M : ℝ) / ((M + n : ℕ) : ℝ))
      Filter.atTop (nhds (Real.exp (-1))) := by
    have hinv0 : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + n : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun M ↦ Real.exp (-1) - 1 / ((M + n : ℕ) : ℝ))
      (h := fun _ ↦ Real.exp (-1)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hinv0
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hlt : ((M + n : ℕ) : ℝ) / Real.exp 1 < (r M : ℝ) + 1 := by
        dsimp only [r]; rw [secretaryAlgoCutoff_eq]
        exact Nat.lt_floor_add_one (((M + n : ℕ) : ℝ) / Real.exp 1)
      have h1 : ((M + n : ℕ) : ℝ) / Real.exp 1 - 1 ≤ (r M : ℝ) := by linarith only [hlt]
      have h2 := div_le_div_of_nonneg_right h1 hNpos.le
      rw [sub_div, div_div, mul_comm (Real.exp 1), ← div_div, div_self hNpos.ne',
        one_div (Real.exp 1), ← Real.exp_neg] at h2
      exact h2
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hNpos : (0 : ℝ) < ((M + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < M + n by omega)
      have hle : (r M : ℝ) ≤ ((M + n : ℕ) : ℝ) / Real.exp 1 := by
        dsimp only [r]; rw [secretaryAlgoCutoff_eq]; exact Nat.floor_le (by positivity)
      have h2 := div_le_div_of_nonneg_right hle hNpos.le
      rw [div_div, mul_comm (Real.exp 1), ← div_div, div_self hNpos.ne',
        one_div (Real.exp 1), ← Real.exp_neg] at h2
      exact h2
  have hlhs_tend : Filter.Tendsto
      (fun M : ℕ ↦ (1 / (2 * Real.exp 1) - 9 / ((M + n : ℕ) : ℝ)) * (maxFarsightedVal v s : ℝ))
      Filter.atTop (nhds ((1 / (2 * Real.exp 1)) * (maxFarsightedVal v s : ℝ))) := by
    have h9 : Filter.Tendsto (fun M : ℕ ↦ (9 : ℝ) / ((M + n : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat n)).const_mul (9 : ℝ)
    simpa using (tendsto_const_nhds.sub h9).mul_const (maxFarsightedVal v s : ℝ)
  have hrhs_tend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        hypergeomProb (M + n) n (r M) k * secretaryAlgoExpectedWelfare .myopic k v s)
      Filter.atTop (nhds (secretaryAlgoBinomialExpectedWelfare .myopic v s)) := by
    unfold secretaryAlgoBinomialExpectedWelfare
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    exact (hypergeomProb_tendsto_binomial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) r hr_le
      hr_tend).mul_const _
  refine le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend fun M ↦ ?_
  have hfin := secretaryAlgo_finite_bound (show 1 ≤ M + n by omega)
    (padVal_mono M hmono) (padVal_isSubadditive M hsub) (padSignal M s)
  rw [maxFarsightedVal_padVal] at hfin
  exact hfin.trans (secretaryAlgo_pad_le_hypergeom M (r M) (hr_le M) v s)

/-- Farsighted welfare corollary of Theorem 4 (`main.tex:470-472`). -/
public theorem secretaryAlgoBinomial_farsighted_two_e_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsub : ∀ a, IsSubadditive (v a)) (s : SignalProfile (Fin n)) :
    (1 / (2 * Real.exp 1)) * (maxFarsightedVal v s : ℝ) ≤
      secretaryAlgoBinomialExpectedWelfare .farsighted v s := by
  refine (secretaryAlgoBinomial_two_e_competitive hn hmono hsub s).trans ?_
  unfold secretaryAlgoBinomialExpectedWelfare
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_d9])
  have hw : 0 ≤ (Nat.choose n k : ℝ) * (Real.exp (-1)) ^ k * (1 - Real.exp (-1)) ^ (n - k) := by
    have : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr he1
    positivity
  exact mul_le_mul_of_nonneg_left (secretaryAlgoExpectedWelfare_myopic_le_farsighted k hmono s) hw

end Papers.arxiv_2404_06293
