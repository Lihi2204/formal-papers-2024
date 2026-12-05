module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.Monotonicity
public import Papers.arxiv_2404_07994.WellDefinedness

import Mathlib.Tactic.FinCases

/-!
# Characterization of the Choquet-like Operator as an Aggregation Function

This module formalizes Remark 3.9 (`rem:3.4`) and the general Section 4 characterizations from
Boczek, Józefiak, Kaluszka, and Okolewski (`arXiv:2404.07994v1`): Theorem 4.1 (`tw:ag`),
Remark 4.2 (`rem:42`), Corollary 4.3 (`cor1:1`, Type-I operator), and Corollary 4.12 (`cor:4.12`,
Type-II operator).

## Main declarations

- `wellDefined_three_iff_of_strictCompat`, `wellDefined_ge_four_iff_of_strictCompat`:
  Remark 3.9 (`rem:3.4`), deducing `(WD3)` and `(WDn)` equivalences from strict add-compatibility.
- `chainNext`, `choquetOp_zero_boundary_iff`, `choquetOp_one_boundary_iff`:
  chain characterizations of the boundary conditions `C(0, ..., 0) = 0` and `C(1, ..., 1) = 1`.
- `isChoquetMonoBoundary_iff_chain`, `isChoquetAggregation_iff_chain`:
  Theorem 4.1 (`tw:ag`) for monotonicity plus boundary conditions and the repaired `K`-valued
  aggregation characterization (adjoining `ChoquetRangeClosed`).
- `zero_boundary_iff_forall_eq_zero`: repaired Remark 4.2 (`rem:42`, requiring `0 + 0 = 0` and
  `3 ≤ n`).
- `isChoquetMonoBoundary_I_two_iff`, `isChoquetMonoBoundary_I_three_iff`,
  `isChoquetMonoBoundary_I_ge_four_iff`, `isChoquetAggregation_I_two_iff`,
  `isChoquetAggregation_I_three_iff`, `isChoquetAggregation_I_ge_four_iff`:
  Corollary 4.3 (`cor1:1`) for the Type-I operator.
- `isChoquetMonoBoundary_II_two_iff`, `isChoquetMonoBoundary_II_ge_three_iff`,
  `isChoquetAggregation_II_two_iff`, `isChoquetAggregation_II_ge_three_iff`:
  Corollary 4.12 (`cor:4.12`) for the Type-II operator.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Remark 3.9 (`rem:3.4`): `wellDefined_three_iff_of_strictCompat`,
    `wellDefined_ge_four_iff_of_strictCompat`.
  - Theorem 4.1 (`tw:ag`): `isChoquetMonoBoundary_iff_chain`,
    `isChoquetAggregation_iff_chain`.
  - Remark 4.2 (`rem:42`): `zero_boundary_iff_forall_eq_zero`.
  - Corollary 4.3 (`cor1:1`): `isChoquetMonoBoundary_I_two_iff`,
    `isChoquetMonoBoundary_I_three_iff`, `isChoquetMonoBoundary_I_ge_four_iff`, and the
    corresponding `isChoquetAggregation_I_*_iff` theorems.
  - Corollary 4.12 (`cor:4.12`): `isChoquetMonoBoundary_II_two_iff`,
    `isChoquetMonoBoundary_II_ge_three_iff`, and `isChoquetAggregation_II_*_iff`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 2): monotonicity and boundary conditions
do not automatically imply `choquetOp ... ∈ K` when `K` is not an order interval of `leA`, and
Remark 4.2 requires `zeroK + zeroK = zeroK` (and `3 ≤ n`) rather than merely
`zeroK + zeroK ∈ K`.
-/

public section

namespace Papers.arxiv_2404_07994

section Remark34

variable {U : Type*}

/-- Remark 3.9 (`rem:3.4`, `n = 3`): under strict compatibility of `leA` with addition,
well-definedness of `choquetOp` is equivalent to `WD3`. -/
theorem wellDefined_three_iff_of_strictCompat [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (L : K → K → unitInterval → unitInterval → K) :
    WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 3) L ↔
      WD3 leA ⟨zeroK, hK.zero_mem⟩ L :=
  wellDefined_three_iff hK hadm (hasAddCancel_of_admissible_strictCompat hstrict)

/-- Remark 3.9 (`rem:3.4`, `4 ≤ n`): under strict compatibility of `leA` with addition,
well-definedness of `choquetOp` is equivalent to `WDn`. -/
theorem wellDefined_ge_four_iff_of_strictCompat [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {n : ℕ} (hn : 4 ≤ n) (L : K → K → unitInterval → unitInterval → K) :
    WellDefined leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n) L ↔ WDn leA L :=
  wellDefined_ge_four_iff hK hadm (hasAddCancel_of_admissible_strictCompat hstrict) hn

end Remark34

section BoundaryConditions

variable {U : Type*}

/-- Next element `b_{i+1}` of an `n`-element chain `b : Fin n → unitInterval`, with boundary
value `b_{n} = 0` at the last index. -/
def chainNext {n : ℕ} (b : Fin n → unitInterval) (i : Fin n) : unitInterval :=
  if h : i.val + 1 < n then b ⟨i.val + 1, h⟩ else 0

/-- Definitional equality for `chainNext`. -/
lemma chainNext_def {n : ℕ} (b : Fin n → unitInterval) (i : Fin n) :
    chainNext b i = if h : i.val + 1 < n then b ⟨i.val + 1, h⟩ else 0 := by
  rfl

/-- Evaluation of `chainNext` at an index `i` with `i.val + 1 < n`. -/
@[simp]
lemma chainNext_of_lt {n : ℕ} (b : Fin n → unitInterval) (i : Fin n) (hi : i.val + 1 < n) :
    chainNext b i = b ⟨i.val + 1, hi⟩ := by
  simp [chainNext_def, hi]

/-- Evaluation of `chainNext` at the last index `Fin.last k`. -/
@[simp]
lemma chainNext_last {k : ℕ} (b : Fin (k + 1) → unitInterval) :
    chainNext b (Fin.last k) = 0 := by
  simp [chainNext_def]

/-- For any capacity `μ` and permutation `σ`, the sequence `i ↦ μ (upperSet σ i)` starts at `1`,
is antitone, and has `chainNext` equal to `i ↦ μ (nextUpperSet σ i)`. -/
lemma chainNext_upperSet {n : ℕ} (μ : Capacity n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    chainNext (fun j ↦ μ (upperSet σ j)) i = μ (nextUpperSet σ i) := by
  rw [chainNext_def]
  split_ifs with h
  · rw [nextUpperSet_eq_upperSet_succ σ i h]
  · cases n with
    | zero => exact Fin.elim0 i
    | succ k =>
      have hilast : i = Fin.last k := by ext; simp [Fin.last]; omega
      subst hilast
      rw [nextUpperSet_last, μ.map_empty]

/-- Chain characterization of the lower boundary condition `C(0, ..., 0) = 0`. -/
theorem choquetOp_zero_boundary_iff [AddCommSemigroup U] {K : Set U} (zeroK : K)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) :
    (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
        choquetOp zeroK hn L (fun _ ↦ zeroK) μ σ = zeroK.1) ↔
      ∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
        finSum hn (fun i ↦ (L zeroK zeroK (b i) (chainNext b i) : U)) = zeroK.1 := by
  constructor
  · intro h0 b hb0 hanti
    let μ := capacityOfChain hn b hb0 hanti
    have hspec := h0 μ 1
    rw [choquetOp_def] at hspec
    rw [← hspec]
    apply finSum_congr hn
    intro i
    have hprev : prevVal zeroK (fun _ : Fin n ↦ zeroK) 1 i = zeroK := by
      rw [prevVal_def]; split_ifs <;> rfl
    have hup : μ (upperSet 1 i) = b i := capacityOfChain_upperSet_id hn b hb0 hanti i
    have hnext : μ (nextUpperSet 1 i) = chainNext b i := by
      rw [← chainNext_upperSet μ 1 i]
      rw [chainNext_def, chainNext_def]
      split_ifs with h
      · exact capacityOfChain_upperSet_id hn b hb0 hanti ⟨i.val + 1, h⟩
      · rfl
    rw [hprev, hup, hnext]
  · intro hchain μ σ
    let b : Fin n → unitInterval := fun i ↦ μ (upperSet σ i)
    have hb0 : b ⟨0, hn⟩ = 1 := by simp [b, upperSet_zero hn σ]
    have hanti : Antitone b := fun i j hij ↦ μ.mono (upperSet_subset_of_le σ hij)
    rw [choquetOp_def, ← hchain b hb0 hanti]
    apply finSum_congr hn
    intro i
    have hprev : prevVal zeroK (fun _ : Fin n ↦ zeroK) σ i = zeroK := by
      rw [prevVal_def]; split_ifs <;> rfl
    rw [hprev, chainNext_upperSet μ σ i]

/-- Chain characterization of the upper boundary condition `C(1, ..., 1) = 1`. -/
theorem choquetOp_one_boundary_iff [AddCommSemigroup U] {K : Set U} (zeroK oneK : K)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) :
    (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
        choquetOp zeroK hn L (fun _ ↦ oneK) μ σ = oneK.1) ↔
      ∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
        finSum hn (fun i ↦
          (L oneK (if i.val = 0 then zeroK else oneK) (b i) (chainNext b i) : U)) = oneK.1 := by
  constructor
  · intro h1 b hb0 hanti
    let μ := capacityOfChain hn b hb0 hanti
    have hspec := h1 μ 1
    rw [choquetOp_def] at hspec
    rw [← hspec]
    apply finSum_congr hn
    intro i
    have hprev : prevVal zeroK (fun _ : Fin n ↦ oneK) 1 i =
        if i.val = 0 then zeroK else oneK := by
      rw [prevVal_def]; split_ifs <;> rfl
    have hup : μ (upperSet 1 i) = b i := capacityOfChain_upperSet_id hn b hb0 hanti i
    have hnext : μ (nextUpperSet 1 i) = chainNext b i := by
      rw [← chainNext_upperSet μ 1 i]
      rw [chainNext_def, chainNext_def]
      split_ifs with h
      · exact capacityOfChain_upperSet_id hn b hb0 hanti ⟨i.val + 1, h⟩
      · rfl
    rw [hprev, hup, hnext]
  · intro hchain μ σ
    let b : Fin n → unitInterval := fun i ↦ μ (upperSet σ i)
    have hb0 : b ⟨0, hn⟩ = 1 := by simp [b, upperSet_zero hn σ]
    have hanti : Antitone b := fun i j hij ↦ μ.mono (upperSet_subset_of_le σ hij)
    rw [choquetOp_def, ← hchain b hb0 hanti]
    apply finSum_congr hn
    intro i
    have hprev : prevVal zeroK (fun _ : Fin n ↦ oneK) σ i =
        if i.val = 0 then zeroK else oneK := by
      rw [prevVal_def]; split_ifs <;> rfl
    rw [hprev, chainNext_upperSet μ σ i]

/-- Theorem 4.1 (`tw:ag`), monotonicity and boundary characterization: `choquetOp` satisfies
monotonicity `(M)` and the boundary conditions `(ag:2)` iff it satisfies `MonotoneCond` together
with the lower and upper chain boundary identities. -/
theorem isChoquetMonoBoundary_iff_chain [AddCommSemigroup U] {leA : LinearOrder U}
    {K : Set U} (zeroK oneK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) :
    IsChoquetMonoBoundary leA zeroK oneK hn L ↔
      MonotoneCond leA zeroK hn L ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
          finSum hn (fun i ↦ (L zeroK zeroK (b i) (chainNext b i) : U)) = zeroK.1) ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
          finSum hn (fun i ↦
            (L oneK (if i.val = 0 then zeroK else oneK) (b i) (chainNext b i) : U)) = oneK.1) := by
  rw [isChoquetMonoBoundary_iff, choquetOp_zero_boundary_iff, choquetOp_one_boundary_iff]

/-- Theorem 4.1 (`tw:ag`), repaired for `K`-valued aggregation functions: `choquetOp` is an
`n`-ary `K`-valued aggregation function iff it satisfies monotonicity `(M)`, the lower and upper
chain boundary identities, and range closure into `K`. -/
theorem isChoquetAggregation_iff_chain [AddCommSemigroup U] {leA : LinearOrder U}
    {K : Set U} (zeroK oneK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) :
    IsChoquetAggregation leA zeroK oneK hn L ↔
      (MonotoneCond leA zeroK hn L ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
          finSum hn (fun i ↦ (L zeroK zeroK (b i) (chainNext b i) : U)) = zeroK.1) ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, hn⟩ = 1 → Antitone b →
          finSum hn (fun i ↦
            (L oneK (if i.val = 0 then zeroK else oneK) (b i) (chainNext b i) : U)) = oneK.1)) ∧
      ChoquetRangeClosed leA zeroK hn L := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_iff_chain]

/-- Repaired Remark 4.2 (`rem:42`): for `3 ≤ n`, assuming `zeroK + zeroK = zeroK`, the lower
boundary chain identity is equivalent to `L(0, 0, b₁, b₂) = 0` for all `b₂ ≤ b₁`. -/
theorem zero_boundary_iff_forall_eq_zero [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) (hzz : zeroK + zeroK = zeroK)
    {n : ℕ} (hn : 3 ≤ n) (L : K → K → unitInterval → unitInterval → K) :
    (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
        finSum (by omega : 0 < n)
          (fun i ↦ (L ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ (b i) (chainNext b i) : U)) =
          zeroK) ↔
      ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        (L ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ b₁ b₂).1 = zeroK := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  constructor
  · intro hchain b₁ b₂ hb
    let b : Fin n → unitInterval := fun i ↦
      if i.val = 0 then 1 else if i.val = 1 then b₁ else if i.val = 2 then b₂ else 0
    have hb0 : b ⟨0, by omega⟩ = 1 := by simp [b]
    have hanti : Antitone b := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [b]
      split_ifs
      all_goals
        first
        | exact le_rfl | exact unitInterval.le_one _ | exact unitInterval.nonneg' | exact hb
        | omega
    have hsum := hchain b hb0 hanti
    have hzzMem : zeroK + zeroK ∈ K := by rw [hzz]; exact hK.zero_mem
    have hall := eq_zero_of_finSum_eq_zero hK hadm hstrict hzzMem
      (by omega : 0 < n) (fun i ↦ L zK zK (b i) (chainNext b i)) hsum ⟨1, by omega⟩
    have hb1 : b ⟨1, by omega⟩ = b₁ := by simp [b]
    have hnext1 : chainNext b ⟨1, by omega⟩ = b₂ := by
      rw [chainNext_of_lt b ⟨1, by omega⟩ (by dsimp only; omega)]
      simp [b]
    simpa [hb1, hnext1] using hall
  · intro hzero b hb0 hanti
    have heq : finSum (by omega : 0 < n)
        (fun i ↦ (L zK zK (b i) (chainNext b i) : U)) =
        finSum (by omega : 0 < n) (fun _ : Fin n ↦ zeroK) := by
      apply finSum_congr (by omega)
      intro i
      apply hzero
      rw [chainNext_def]
      split_ifs with h
      · exact hanti (show i ≤ ⟨i.val + 1, h⟩ by simp [Fin.le_def])
      · exact unitInterval.nonneg'
    rw [heq, finSum_const_of_idempotent hzz]

end BoundaryConditions

section TypeI

variable {U : Type*}

private lemma nondecreasing_add_const_iff [AddCommSemigroup U] {leA : LinearOrder U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {K : Set U}
    {K₀ : Set K} {H : K → U} {c : U} :
    IsNonDecreasingOn leA K₀ (fun x ↦ H x + c) ↔ IsNonDecreasingOn leA K₀ H := by
  have hcompat : IsOrderCompatAdd leA.toPartialOrder := isOrderCompatAdd_of_strict hstrict
  simp only [isNonDecreasingOn_iff]
  constructor
  · intro h x₁ x₂ hx₁ hx₂ hle
    exact le_of_add_le_add_right_of_strictCompat hstrict (h hx₁ hx₂ hle)
  · intro h x₁ x₂ hx₁ hx₂ hle
    exact hcompat.add_le_add (h hx₁ hx₂ hle) (leA.le_refl c)

/-- Corollary 4.3 (`cor1:1`), `n = 2`, monotonicity and boundary characterization for `C^I`. -/
theorem isChoquetMonoBoundary_I_two_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 2)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      (∀ (x : K) (c d : unitInterval),
        (G x 1 c : U) + (G x c 0 : U) = (G x 1 d : U) + (G x d 0 : U)) ∧
      (∀ b : unitInterval,
        IsNonDecreasingOn leA Set.univ (fun x ↦ (G x 1 b : U)) ∧
          IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b 0 : U))) ∧
      (∀ b : unitInterval,
        (G ⟨zeroK, hK.zero_mem⟩ 1 b : U) + (G ⟨zeroK, hK.zero_mem⟩ b 0 : U) = zeroK) ∧
      (∀ b : unitInterval,
        (G ⟨oneK, hK.one_mem⟩ 1 b : U) + (G ⟨oneK, hK.one_mem⟩ b 0 : U) = oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let L : K → K → unitInterval → unitInterval → K := fun x _ b₁ b₂ ↦ G x b₁ b₂
  rw [isChoquetMonoBoundary_iff_chain zK oK (by decide : 0 < 2) L,
    monotoneCond_two_iff hK hadm hstrict, wellDefined_two_iff (L := L), wd2_iff]
  constructor
  · rintro ⟨⟨hWD, hmb, hmc⟩, h0, h1⟩
    refine ⟨hWD, fun b ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
      have h1' := isNonDecreasingOn_iff.mp
        ((nondecreasing_add_const_iff hstrict (c := (G oK b 0 : U))).mp (hmb oK b))
      exact h1' (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₁.2))
        (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₂.2)) hle
    · refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
      exact isNonDecreasingOn_iff.mp (hmc zK b)
        (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₁.2))
        (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₂.2)) hle
    · intro b
      let ch : Fin 2 → unitInterval := fun i ↦ if i.val = 0 then 1 else b
      have hanti : Antitone ch := by
        intro i j hij
        have hle : i.val ≤ j.val := hij
        dsimp only [ch]
        split_ifs
        all_goals first | exact le_rfl | exact unitInterval.le_one _ | omega
      have hs := h0 ch rfl hanti
      rw [finSum_two] at hs
      have hcn0 : chainNext ch (0 : Fin 2) = b := by simp [ch]
      have hcn1 : chainNext ch (1 : Fin 2) = 0 := chainNext_last (k := 1) ch
      rw [hcn0, hcn1] at hs
      simpa [L, ch] using hs
    · intro b
      let ch : Fin 2 → unitInterval := fun i ↦ if i.val = 0 then 1 else b
      have hanti : Antitone ch := by
        intro i j hij
        have hle : i.val ≤ j.val := hij
        dsimp only [ch]
        split_ifs
        all_goals first | exact le_rfl | exact unitInterval.le_one _ | omega
      have hs := h1 ch rfl hanti
      rw [finSum_two] at hs
      have hcn0 : chainNext ch (0 : Fin 2) = b := by simp [ch]
      have hcn1 : chainNext ch (1 : Fin 2) = 0 := chainNext_last (k := 1) ch
      rw [hcn0, hcn1] at hs
      simpa [L, ch] using hs
  · rintro ⟨hWD, hmono, h0, h1⟩
    refine ⟨⟨hWD, ?_, ?_⟩, ?_, ?_⟩
    · intro v b
      exact (nondecreasing_add_const_iff hstrict (c := (G v b 0 : U))).mpr
        (isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
          isNonDecreasingOn_iff.mp (hmono b).1 trivial trivial hle)
    · intro u b
      exact isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
        isNonDecreasingOn_iff.mp (hmono b).2 trivial trivial hle
    · intro ch hch0 _
      rw [finSum_two]
      have h0eq : ch 0 = 1 := hch0
      have hc0 : chainNext ch (0 : Fin 2) = ch 1 := chainNext_of_lt ch 0 (by decide)
      have hc1 : chainNext ch (1 : Fin 2) = 0 := chainNext_last ch
      simpa [L, h0eq, hc0, hc1] using h0 (ch 1)
    · intro ch hch0 _
      rw [finSum_two]
      have h0eq : ch 0 = 1 := hch0
      have hc0 : chainNext ch (0 : Fin 2) = ch 1 := chainNext_of_lt ch 0 (by decide)
      have hc1 : chainNext ch (1 : Fin 2) = 0 := chainNext_last ch
      simpa [L, h0eq, hc0, hc1] using h1 (ch 1)

/-- Corollary 4.3 (`cor1:1`), `n = 2`, repaired `K`-valued aggregation characterization for
`C^I`. -/
theorem isChoquetAggregation_I_two_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 2)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      ((∀ (x : K) (c d : unitInterval),
          (G x 1 c : U) + (G x c 0 : U) = (G x 1 d : U) + (G x d 0 : U)) ∧
        (∀ b : unitInterval,
          IsNonDecreasingOn leA Set.univ (fun x ↦ (G x 1 b : U)) ∧
            IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b 0 : U))) ∧
        (∀ b : unitInterval,
          (G ⟨zeroK, hK.zero_mem⟩ 1 b : U) + (G ⟨zeroK, hK.zero_mem⟩ b 0 : U) = zeroK) ∧
        (∀ b : unitInterval,
          (G ⟨oneK, hK.one_mem⟩ 1 b : U) + (G ⟨oneK, hK.one_mem⟩ b 0 : U) = oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 2)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_two_iff hK hadm hstrict G]

/-- Corollary 4.3 (`cor1:1`), `n = 3`, monotonicity and boundary characterization for `C^I`. -/
theorem isChoquetMonoBoundary_I_three_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 3)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      ((∀ (x : K) (b c d : unitInterval), b ≤ c → b ≤ d →
          (G x 1 c : U) + (G x c b : U) = (G x 1 d : U) + (G x d b : U)) ∧
        (∀ (x : K) (b c d : unitInterval), c ≤ b → d ≤ b →
          (G x b c : U) + (G x c 0 : U) = (G x b d : U) + (G x d 0 : U))) ∧
      (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U))) ∧
      (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        (G ⟨zeroK, hK.zero_mem⟩ 1 b₁ : U) + (G ⟨zeroK, hK.zero_mem⟩ b₁ b₂ : U) +
          (G ⟨zeroK, hK.zero_mem⟩ b₂ 0 : U) = zeroK) ∧
      (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        (G ⟨oneK, hK.one_mem⟩ 1 b₁ : U) + (G ⟨oneK, hK.one_mem⟩ b₁ b₂ : U) +
          (G ⟨oneK, hK.one_mem⟩ b₂ 0 : U) = oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let L : K → K → unitInterval → unitInterval → K := fun x _ b₁ b₂ ↦ G x b₁ b₂
  rw [isChoquetMonoBoundary_iff_chain zK oK (by decide : 0 < 3) L,
    monotoneCond_three_iff hK hadm hstrict,
    wellDefined_three_iff_of_strictCompat hK hadm hstrict L, wd3_iff]
  constructor
  · rintro ⟨⟨⟨hWD1, hWD2⟩, _, hmc, _⟩, h0, h1⟩
    refine ⟨⟨hWD1, fun x b c d hcb hdb ↦ hWD2 x zK (hK.le_admissible hadm x.2).1 b c d hcb hdb⟩,
      ?_, ?_, ?_⟩
    · intro b₁ b₂ hb
      refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
      have h' := isNonDecreasingOn_iff.mp
        ((nondecreasing_add_const_iff hstrict (c := (G oK b₂ 0 : U))).mp
          (hmc zK oK (hK.le_admissible hadm oK.2).1 b₁ b₂ hb))
      exact h' (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₁.2))
        (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₂.2)) hle
    · intro b₁ b₂ hb
      let ch : Fin 3 → unitInterval := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then b₁ else b₂
      have hanti : Antitone ch := by
        intro i j hij
        have hle : i.val ≤ j.val := hij
        dsimp only [ch]
        split_ifs
        all_goals first | exact le_rfl | exact unitInterval.le_one _ | exact hb | omega
      have hs := h0 ch rfl hanti
      rw [finSum_three] at hs
      have hcn0 : chainNext ch (0 : Fin 3) = b₁ := by simp [ch]
      have hcn1 : chainNext ch (1 : Fin 3) = b₂ := by simp [ch]
      have hcn2 : chainNext ch (2 : Fin 3) = 0 := chainNext_last (k := 2) ch
      rw [hcn0, hcn1, hcn2] at hs
      simpa [L, ch] using hs
    · intro b₁ b₂ hb
      let ch : Fin 3 → unitInterval := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then b₁ else b₂
      have hanti : Antitone ch := by
        intro i j hij
        have hle : i.val ≤ j.val := hij
        dsimp only [ch]
        split_ifs
        all_goals first | exact le_rfl | exact unitInterval.le_one _ | exact hb | omega
      have hs := h1 ch rfl hanti
      rw [finSum_three] at hs
      have hcn0 : chainNext ch (0 : Fin 3) = b₁ := by simp [ch]
      have hcn1 : chainNext ch (1 : Fin 3) = b₂ := by simp [ch]
      have hcn2 : chainNext ch (2 : Fin 3) = 0 := chainNext_last (k := 2) ch
      rw [hcn0, hcn1, hcn2] at hs
      simpa [L, ch] using hs
  · rintro ⟨⟨hWD1, hWD2⟩, hmono, h0, h1⟩
    refine ⟨⟨⟨hWD1, fun x₁ _ _ b c d hcb hdb ↦ hWD2 x₁ b c d hcb hdb⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v b₁ _ _
      exact (nondecreasing_add_const_iff hstrict (c := (G v b₁ _ : U))).mpr
        (isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
          isNonDecreasingOn_iff.mp (hmono 1 b₁ (unitInterval.le_one b₁)) trivial trivial hle)
    · intro u v _ b₁ b₂ hb
      exact (nondecreasing_add_const_iff hstrict (c := (G v b₂ 0 : U))).mpr
        (isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
          isNonDecreasingOn_iff.mp (hmono b₁ b₂ hb) trivial trivial hle)
    · intro u b
      exact isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
        isNonDecreasingOn_iff.mp (hmono b 0 unitInterval.nonneg') trivial trivial hle
    · intro ch hch0 hanti
      rw [finSum_three]
      have h0eq : ch 0 = 1 := hch0
      have hc0 : chainNext ch (0 : Fin 3) = ch 1 := chainNext_of_lt ch 0 (by decide)
      have hc1 : chainNext ch (1 : Fin 3) = ch 2 := chainNext_of_lt ch 1 (by decide)
      have hc2 : chainNext ch (2 : Fin 3) = 0 := chainNext_last ch
      simpa [L, h0eq, hc0, hc1, hc2] using h0 (ch 1) (ch 2) (hanti (by decide : (1 : Fin 3) ≤ 2))
    · intro ch hch0 hanti
      rw [finSum_three]
      have h0eq : ch 0 = 1 := hch0
      have hc0 : chainNext ch (0 : Fin 3) = ch 1 := chainNext_of_lt ch 0 (by decide)
      have hc1 : chainNext ch (1 : Fin 3) = ch 2 := chainNext_of_lt ch 1 (by decide)
      have hc2 : chainNext ch (2 : Fin 3) = 0 := chainNext_last ch
      simpa [L, h0eq, hc0, hc1, hc2] using h1 (ch 1) (ch 2) (hanti (by decide : (1 : Fin 3) ≤ 2))

/-- Corollary 4.3 (`cor1:1`), `n = 3`, repaired `K`-valued aggregation characterization for
`C^I`. -/
theorem isChoquetAggregation_I_three_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 3)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      (((∀ (x : K) (b c d : unitInterval), b ≤ c → b ≤ d →
            (G x 1 c : U) + (G x c b : U) = (G x 1 d : U) + (G x d b : U)) ∧
          (∀ (x : K) (b c d : unitInterval), c ≤ b → d ≤ b →
            (G x b c : U) + (G x c 0 : U) = (G x b d : U) + (G x d 0 : U))) ∧
        (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U))) ∧
        (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          (G ⟨zeroK, hK.zero_mem⟩ 1 b₁ : U) + (G ⟨zeroK, hK.zero_mem⟩ b₁ b₂ : U) +
            (G ⟨zeroK, hK.zero_mem⟩ b₂ 0 : U) = zeroK) ∧
        (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          (G ⟨oneK, hK.one_mem⟩ 1 b₁ : U) + (G ⟨oneK, hK.one_mem⟩ b₁ b₂ : U) +
            (G ⟨oneK, hK.one_mem⟩ b₂ 0 : U) = oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 3)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_three_iff hK hadm hstrict G]

/-- Corollary 4.3 (`cor1:1`), `4 ≤ n`, monotonicity and boundary characterization for `C^I`. -/
theorem isChoquetMonoBoundary_I_ge_four_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 4 ≤ n)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      (∀ (x : K) (b₁ b₂ c d : unitInterval), b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
        (G x b₁ c : U) + (G x c b₂ : U) = (G x b₁ d : U) + (G x d b₂ : U)) ∧
      (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U))) ∧
      (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
        finSum (by omega : 0 < n) (fun i ↦ (G ⟨zeroK, hK.zero_mem⟩ (b i) (chainNext b i) : U)) =
          zeroK) ∧
      (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
        finSum (by omega : 0 < n) (fun i ↦ (G ⟨oneK, hK.one_mem⟩ (b i) (chainNext b i) : U)) =
          oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let L : K → K → unitInterval → unitInterval → K := fun x _ b₁ b₂ ↦ G x b₁ b₂
  rw [isChoquetMonoBoundary_iff_chain zK oK (by omega : 0 < n) L,
    monotoneCond_ge_four_iff hK hadm hstrict hn,
    wellDefined_ge_four_iff_of_strictCompat hK hadm hstrict hn L, wdn_iff]
  constructor
  · rintro ⟨⟨hWD, hmb, _⟩, h0, h1⟩
    refine ⟨fun x b₁ b₂ c d h1' h2' h3' h4' ↦
        hWD x zK (hK.le_admissible hadm x.2).1 b₁ b₂ c d h1' h2' h3' h4',
      ?_, h0, h1⟩
    intro b₁ b₂ hb
    refine isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ ?_
    have h' := isNonDecreasingOn_iff.mp
      ((nondecreasing_add_const_iff hstrict (c := (G oK b₂ 0 : U))).mp
        (hmb zK oK (hK.le_admissible hadm oK.2).1 b₁ b₂ 0 unitInterval.nonneg' hb))
    exact h' (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₁.2))
      (mem_orderIcc_iff.mpr (hK.le_admissible hadm x₂.2)) hle
  · rintro ⟨hWD, hmono, h0, h1⟩
    refine ⟨⟨fun x₁ _ _ b₁ b₂ c d h1' h2' h3' h4' ↦ hWD x₁ b₁ b₂ c d h1' h2' h3' h4',
      ?_, ?_⟩, h0, h1⟩
    · intro u v _ b₁ b₂ b₃ _ h21
      exact (nondecreasing_add_const_iff hstrict (c := (G v b₂ b₃ : U))).mpr
        (isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
          isNonDecreasingOn_iff.mp (hmono b₁ b₂ h21) trivial trivial hle)
    · intro u b
      exact isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦
        isNonDecreasingOn_iff.mp (hmono b 0 unitInterval.nonneg') trivial trivial hle

/-- Corollary 4.3 (`cor1:1`), `4 ≤ n`, repaired `K`-valued aggregation characterization for
`C^I`. -/
theorem isChoquetAggregation_I_ge_four_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 4 ≤ n)
    (G : K → unitInterval → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) ↔
      ((∀ (x : K) (b₁ b₂ c d : unitInterval), b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
          (G x b₁ c : U) + (G x c b₂ : U) = (G x b₁ d : U) + (G x d b₂ : U)) ∧
        (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U))) ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
          finSum (by omega : 0 < n) (fun i ↦ (G ⟨zeroK, hK.zero_mem⟩ (b i) (chainNext b i) : U)) =
            zeroK) ∧
        (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
          finSum (by omega : 0 < n) (fun i ↦ (G ⟨oneK, hK.one_mem⟩ (b i) (chainNext b i) : U)) =
            oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ G x b₁ b₂) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_ge_four_iff hK hadm hstrict hn G]

end TypeI

section TypeII

variable {U : Type*}

/-- Corollary 4.12 (`cor:4.12`), `n = 2`, monotonicity and boundary characterization for `C^II`. -/
theorem isChoquetMonoBoundary_II_two_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → K → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 2)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) ↔
      (∀ (x : K) (b : unitInterval), G x x b = G x x 0) ∧
      (∀ (v : K) (b : unitInterval),
        IsNonDecreasingOn leA (orderIcc leA ⟨zeroK, hK.zero_mem⟩ v)
          (fun x ↦ (G x ⟨zeroK, hK.zero_mem⟩ 1 : U) + (G v x b : U))) ∧
      (∀ (u : K) (b : unitInterval),
        IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩) (fun x ↦ (G x u b : U))) ∧
      ((G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U) +
        (G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U) = zeroK) ∧
      ((G ⟨oneK, hK.one_mem⟩ ⟨zeroK, hK.zero_mem⟩ 1 : U) +
        (G ⟨oneK, hK.one_mem⟩ ⟨oneK, hK.one_mem⟩ 0 : U) = oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let L : K → K → unitInterval → unitInterval → K := fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁
  have hcancel : HasAddCancel U := hasAddCancel_of_admissible_strictCompat hstrict
  rw [isChoquetMonoBoundary_iff_chain zK oK (by decide : 0 < 2) L,
    monotoneCond_two_iff hK hadm hstrict, wellDefined_two_iff (L := L), wd2_iff]
  constructor
  · rintro ⟨⟨hWD, hmb, hmc⟩, h0, h1⟩
    have hconst : ∀ (x : K) (b : unitInterval), G x x b = G x x 0 :=
      fun x b ↦ Subtype.ext (hcancel.cancel_left (hWD x b 0))
    refine ⟨hconst, hmb, hmc, ?_, ?_⟩
    · let ch : Fin 2 → unitInterval := fun i ↦ if i = 0 then 1 else 0
      have hanti : Antitone ch := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [ch] at hij ⊢
      have hs := h0 ch rfl hanti
      rw [finSum_two] at hs
      simpa [L, ch, hconst zK 1] using hs
    · let ch : Fin 2 → unitInterval := fun i ↦ if i = 0 then 1 else 0
      have hanti : Antitone ch := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [ch] at hij ⊢
      have hs := h1 ch rfl hanti
      rw [finSum_two] at hs
      simpa [L, ch] using hs
  · rintro ⟨hconst, hmb, hmc, h0, h1⟩
    refine ⟨⟨fun x c d ↦ by simp [L, hconst x c, hconst x d], hmb, hmc⟩, ?_, ?_⟩
    · intro ch _ _
      rw [finSum_two]
      simpa [L, hconst zK (ch 0), hconst zK (ch 1)] using h0
    · intro ch hch0 _
      rw [finSum_two]
      have h0eq : ch 0 = 1 := hch0
      simpa [L, h0eq, hconst oK (ch 1)] using h1

/-- Corollary 4.12 (`cor:4.12`), `n = 2`, repaired `K`-valued aggregation characterization for
`C^II`. -/
theorem isChoquetAggregation_II_two_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (G : K → K → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by decide : 0 < 2)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) ↔
      ((∀ (x : K) (b : unitInterval), G x x b = G x x 0) ∧
        (∀ (v : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA ⟨zeroK, hK.zero_mem⟩ v)
            (fun x ↦ (G x ⟨zeroK, hK.zero_mem⟩ 1 : U) + (G v x b : U))) ∧
        (∀ (u : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩) (fun x ↦ (G x u b : U))) ∧
        ((G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U) +
          (G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U) = zeroK) ∧
        ((G ⟨oneK, hK.one_mem⟩ ⟨zeroK, hK.zero_mem⟩ 1 : U) +
          (G ⟨oneK, hK.one_mem⟩ ⟨oneK, hK.one_mem⟩ 0 : U) = oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by decide : 0 < 2)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_II_two_iff hK hadm hstrict G]

/-- Corollary 4.12 (`cor:4.12`), `3 ≤ n`, monotonicity and boundary characterization for `C^II`. -/
theorem isChoquetMonoBoundary_II_ge_three_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (G : K → K → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) ↔
      (∀ (x : K) (b : unitInterval), G x x b = G x x 0) ∧
      (∀ (u v : K), leA.le u.1 v.1 → ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        IsNonDecreasingOn leA (orderIcc leA u v)
          (fun x ↦ (G x u b₁ : U) + (G v x b₂ : U))) ∧
      (∀ (u : K) (b : unitInterval),
        IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩) (fun x ↦ (G x u b : U))) ∧
      (finSum (by omega : 0 < n)
        (fun _ : Fin n ↦ (G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U)) = zeroK) ∧
      (finSum (by omega : 0 < n) (fun i : Fin n ↦
        if i.val = 0 then (G ⟨oneK, hK.one_mem⟩ ⟨zeroK, hK.zero_mem⟩ 1 : U)
        else (G ⟨oneK, hK.one_mem⟩ ⟨oneK, hK.one_mem⟩ 0 : U)) = oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let L : K → K → unitInterval → unitInterval → K := fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁
  have hcancel : HasAddCancel U := hasAddCancel_of_admissible_strictCompat hstrict
  have hbound : (∀ (x : K) (b : unitInterval), G x x b = G x x 0) →
      ((∀ (ch : Fin n → unitInterval), ch ⟨0, by omega⟩ = 1 → Antitone ch →
          finSum (by omega : 0 < n) (fun i ↦ (G zK zK (ch i) : U)) = zeroK) ↔
        finSum (by omega : 0 < n) (fun _ : Fin n ↦ (G zK zK 0 : U)) = zeroK) ∧
      ((∀ (ch : Fin n → unitInterval), ch ⟨0, by omega⟩ = 1 → Antitone ch →
          finSum (by omega : 0 < n)
            (fun i ↦ (G oK (if i.val = 0 then zK else oK) (ch i) : U)) = oneK) ↔
        finSum (by omega : 0 < n) (fun i : Fin n ↦
          if i.val = 0 then (G oK zK 1 : U) else (G oK oK 0 : U)) = oneK) := by
    intro hconst
    let ch0 : Fin n → unitInterval := fun i ↦ if i.val = 0 then 1 else 0
    have hch0 : ch0 ⟨0, by omega⟩ = 1 := by simp [ch0]
    have hanti0 : Antitone ch0 := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [ch0]
      split_ifs
      all_goals first | exact le_rfl | exact unitInterval.nonneg' | omega
    constructor
    · constructor
      · intro h0
        have hs := h0 ch0 hch0 hanti0
        rw [← hs]
        exact finSum_congr (by omega) fun i ↦ congrArg Subtype.val (hconst zK (ch0 i)).symm
      · intro h0 ch _ _
        rw [← h0]
        exact finSum_congr (by omega) fun i ↦ congrArg Subtype.val (hconst zK (ch i))
    · constructor
      · intro h1
        have hs := h1 ch0 hch0 hanti0
        rw [← hs]
        apply finSum_congr (by omega)
        intro i
        split_ifs with hi
        · simp [ch0, hi]
        · simp [ch0, hi]
      · intro h1 ch hch _
        rw [← h1]
        apply finSum_congr (by omega)
        intro i
        split_ifs with hi
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0, hch]
        · exact congrArg Subtype.val (hconst oK (ch i))
  rw [isChoquetMonoBoundary_iff_chain zK oK (by omega : 0 < n) L]
  by_cases hn4 : 4 ≤ n
  · rw [monotoneCond_ge_four_iff hK hadm hstrict hn4,
      wellDefined_ge_four_iff_of_strictCompat hK hadm hstrict hn4 L, wdn_iff]
    constructor
    · rintro ⟨⟨hWD, hmb, hmc⟩, h0, h1⟩
      have hconst : ∀ (x : K) (b : unitInterval), G x x b = G x x 0 :=
        fun x b ↦ Subtype.ext (hcancel.cancel_left (hWD x zK (hK.le_admissible hadm x.2).1
          1 0 b 0 unitInterval.nonneg' (unitInterval.le_one b) le_rfl (unitInterval.le_one 0)))
      exact ⟨hconst, fun u v huv b₁ b₂ hb ↦ hmb u v huv b₁ b₂ 0 unitInterval.nonneg' hb,
        hmc, (hbound hconst).1.mp h0, (hbound hconst).2.mp h1⟩
    · rintro ⟨hconst, hmb, hmc, h0, h1⟩
      refine ⟨⟨fun x₁ x₂ _ b₁ _ c d _ _ _ _ ↦ by simp [L, hconst x₁ c, hconst x₁ d],
        fun u v huv b₁ b₂ _ _ h21 ↦ hmb u v huv b₁ b₂ h21, hmc⟩,
        (hbound hconst).1.mpr h0, (hbound hconst).2.mpr h1⟩
  · have hn3 : n = 3 := by omega
    subst hn3
    rw [monotoneCond_three_iff hK hadm hstrict,
      wellDefined_three_iff_of_strictCompat hK hadm hstrict L, wd3_iff]
    constructor
    · rintro ⟨⟨⟨hWD1, _⟩, _, hmc, hmd⟩, h0, h1⟩
      have hconst : ∀ (x : K) (b : unitInterval), G x x b = G x x 0 :=
        fun x b ↦ Subtype.ext (hcancel.cancel_left
          (hWD1 x 0 b 0 unitInterval.nonneg' le_rfl))
      exact ⟨hconst, hmc, hmd, (hbound hconst).1.mp h0, (hbound hconst).2.mp h1⟩
    · rintro ⟨hconst, hmb, hmc, h0, h1⟩
      refine ⟨⟨⟨fun x _ c d _ _ ↦ by simp [L, hconst x c, hconst x d],
          fun x₁ _ _ _ c d _ _ ↦ by simp [L, hconst x₁ c, hconst x₁ d]⟩,
        fun v b₁ _ _ ↦ hmb zK v (hK.le_admissible hadm v.2).1 1 b₁ (unitInterval.le_one b₁),
        hmb, hmc⟩, (hbound hconst).1.mpr h0, (hbound hconst).2.mpr h1⟩

/-- Corollary 4.12 (`cor:4.12`), `3 ≤ n`, repaired `K`-valued aggregation characterization for
`C^II`. -/
theorem isChoquetAggregation_II_ge_three_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (G : K → K → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) ↔
      ((∀ (x : K) (b : unitInterval), G x x b = G x x 0) ∧
        (∀ (u v : K), leA.le u.1 v.1 → ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          IsNonDecreasingOn leA (orderIcc leA u v)
            (fun x ↦ (G x u b₁ : U) + (G v x b₂ : U))) ∧
        (∀ (u : K) (b : unitInterval),
          IsNonDecreasingOn leA (orderIcc leA u ⟨oneK, hK.one_mem⟩) (fun x ↦ (G x u b : U))) ∧
        (finSum (by omega : 0 < n)
          (fun _ : Fin n ↦ (G ⟨zeroK, hK.zero_mem⟩ ⟨zeroK, hK.zero_mem⟩ 0 : U)) = zeroK) ∧
        (finSum (by omega : 0 < n) (fun i : Fin n ↦
          if i.val = 0 then (G ⟨oneK, hK.one_mem⟩ ⟨zeroK, hK.zero_mem⟩ 1 : U)
          else (G ⟨oneK, hK.one_mem⟩ ⟨oneK, hK.one_mem⟩ 0 : U)) = oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n)
        (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_II_ge_three_iff hK hadm hstrict hn G]

end TypeII

end Papers.arxiv_2404_07994
