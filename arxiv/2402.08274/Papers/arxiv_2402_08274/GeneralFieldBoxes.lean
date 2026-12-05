module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Papers.arxiv_2402_08274.Preliminaries
public import Papers.arxiv_2402_08274.TensorProducts

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# General Finite Fields: Normalized Non-Self-Orthogonal Vectors and Tensor Boxes

This module formalizes Parts 1 and 2 of Section 4.3 (*Proof of Theorem 4.1*, lines 570–620) of
Dror Chawin and Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`).
All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08274.firstOneFinset`,
  `Papers.arxiv_2402_08274.nonSelfOrthogonalFirstOneFinset`: the finset of vectors in
  `Fin n → ZMod p` whose first nonzero coordinate is `1`, and the subset `V ⊆ Fin t → ZMod p`
  of non-self-orthogonal vectors with first nonzero coordinate `1`.
- `Papers.arxiv_2402_08274.card_firstOneFinset`,
  `Papers.arxiv_2402_08274.div_le_card_nonSelfOrthogonalFirstOneFinset`,
  `Papers.arxiv_2402_08274.pow_le_card_nonSelfOrthogonalFirstOneFinset`: Equation (12), showing
  `|V| ≥ (p ^ (t - 1) - 1) / (p - 1) ≥ p ^ (t - 2)`.
- `Papers.arxiv_2402_08274.tensorPowerNonSelfOrthogonalFinset`,
  `Papers.arxiv_2402_08274.isNonSelfOrthogonalVec_of_mem_tensorPowerNonSelfOrthogonalFinset`,
  `Papers.arxiv_2402_08274.card_tensorPowerNonSelfOrthogonalFinset`,
  `Papers.arxiv_2402_08274.pow_le_card_tensorPowerNonSelfOrthogonalFinset`: the tensor power
  `Q = V^{⊗ m} ⊆ Fin (t ^ m) → ZMod p` and Equation (13), showing
  `|Q| = |V| ^ m ≥ p ^ (m * (t - 2))`.
- `Papers.arxiv_2402_08274.tensorBoxPairCollection`,
  `Papers.arxiv_2402_08274.card_tensorBoxPairCollection_le`,
  `Papers.arxiv_2402_08274.card_mul_card_le_of_mem_tensorBoxPairCollection`,
  `Papers.arxiv_2402_08274.exists_mem_tensorBoxPairCollection_subset_of_forall_dotProduct_ne_zero`
  — the tensor box-pair collection `\calB`, its size and product bounds, and the box-pair covering
  lemma.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 4.3:

- Equation (12): `firstOneFinset`, `nonSelfOrthogonalFirstOneFinset`,
  `card_firstOneFinset`, `div_le_card_nonSelfOrthogonalFirstOneFinset`,
  `pow_le_card_nonSelfOrthogonalFirstOneFinset`.
- Equation (13): `tensorPowerNonSelfOrthogonalFinset`,
  `isNonSelfOrthogonalVec_of_mem_tensorPowerNonSelfOrthogonalFinset`,
  `card_tensorPowerNonSelfOrthogonalFinset`, `pow_le_card_tensorPowerNonSelfOrthogonalFinset`.
- Equations (14)–(16):
  `tensorBoxPairCollection`, `card_tensorBoxPairCollection_le`,
  `card_mul_card_le_of_mem_tensorBoxPairCollection`,
  `exists_mem_tensorBoxPairCollection_subset_of_forall_dotProduct_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Normalized Non-Self-Orthogonal Set `V` and Tensor Power `Q = V^{⊗ m}` -/

section NormalizedSetAndTensorPower

/-- The finset of vectors `u : Fin n → ZMod p` whose first nonzero coordinate is `1`
(`IsFirstNonzeroOne u`). -/
def firstOneFinset (p n : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter IsFirstNonzeroOne

/-- Definitional unfolding of `firstOneFinset`. -/
lemma firstOneFinset_def (p n : ℕ) [NeZero p] :
    firstOneFinset p n = Finset.univ.filter IsFirstNonzeroOne := by
  rfl

/-- Membership characterization for `firstOneFinset`. -/
@[simp, grind =]
lemma mem_firstOneFinset_iff {p n : ℕ} [NeZero p] {u : Fin n → ZMod p} :
    u ∈ firstOneFinset p n ↔ IsFirstNonzeroOne u := by
  simp [firstOneFinset]

/-- The finset `V ⊆ Fin t → ZMod p` of non-self-orthogonal vectors whose first nonzero coordinate
is `1` (Section 4.3, line 577). -/
def nonSelfOrthogonalFirstOneFinset (p t : ℕ) [NeZero p] :
    Finset (Fin t → ZMod p) :=
  Finset.univ.filter (fun v ↦ IsNonSelfOrthogonalVec v ∧ IsFirstNonzeroOne v)

/-- Definitional unfolding of `nonSelfOrthogonalFirstOneFinset`. -/
lemma nonSelfOrthogonalFirstOneFinset_def (p t : ℕ) [NeZero p] :
    nonSelfOrthogonalFirstOneFinset p t =
      Finset.univ.filter (fun v ↦ IsNonSelfOrthogonalVec v ∧ IsFirstNonzeroOne v) := by
  rfl

/-- Membership characterization for `nonSelfOrthogonalFirstOneFinset`. -/
@[simp, grind =]
lemma mem_nonSelfOrthogonalFirstOneFinset_iff {p t : ℕ} [NeZero p] {v : Fin t → ZMod p} :
    v ∈ nonSelfOrthogonalFirstOneFinset p t ↔
      IsNonSelfOrthogonalVec v ∧ IsFirstNonzeroOne v := by
  classical
  simp [nonSelfOrthogonalFirstOneFinset]

/-- Every vector in `nonSelfOrthogonalFirstOneFinset p t` is non-self-orthogonal. -/
theorem isNonSelfOrthogonalVec_of_mem_nonSelfOrthogonalFirstOneFinset {p t : ℕ} [NeZero p]
    {v : Fin t → ZMod p} (hv : v ∈ nonSelfOrthogonalFirstOneFinset p t) :
    IsNonSelfOrthogonalVec v :=
  (mem_nonSelfOrthogonalFirstOneFinset_iff.mp hv).1

/-- Every vector in `nonSelfOrthogonalFirstOneFinset p t` has first nonzero entry equal to `1`. -/
theorem isFirstNonzeroOne_of_mem_nonSelfOrthogonalFirstOneFinset {p t : ℕ} [NeZero p]
    {v : Fin t → ZMod p} (hv : v ∈ nonSelfOrthogonalFirstOneFinset p t) :
    IsFirstNonzeroOne v :=
  (mem_nonSelfOrthogonalFirstOneFinset_iff.mp hv).2

/-- For a prime `p` and dimension `n : ℕ`, the nonzero vectors of `Fin n → ZMod p` partition into
`(p - 1)` nonzero scalar multiples of `firstOneFinset p n`, so
`(p - 1) * (firstOneFinset p n).card = p ^ n - 1`. -/
theorem mul_card_firstOneFinset (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p - 1) * (firstOneFinset p n).card = p ^ n - 1 := by
  classical
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let N : Finset (Fin n → ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  have hN_card : N.card = p ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n → ZMod p)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let scale : ZMod p × (Fin n → ZMod p) → (Fin n → ZMod p) := fun cu ↦ cu.1 • cu.2
  have hinj : Set.InjOn scale
      ((U ×ˢ firstOneFinset p n : Finset (ZMod p × (Fin n → ZMod p))) :
        Set (ZMod p × (Fin n → ZMod p))) := by
    rintro ⟨c₁, u₁⟩ h₁ ⟨c₂, u₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, mem_firstOneFinset_iff,
      isFirstNonzeroOne_iff] at h₁ h₂
    dsimp only at h₁ h₂
    have hc₁ : c₁ ≠ 0 := h₁.1.1
    have hc₂ : c₂ ≠ 0 := h₂.1.1
    obtain ⟨i₁, hi₁1, hi₁0⟩ := h₁.2
    obtain ⟨i₂, hi₂1, hi₂0⟩ := h₂.2
    change c₁ • u₁ = c₂ • u₂ at heq
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hval := congrFun heq i₁
        change c₁ * u₁ i₁ = c₂ * u₂ i₁ at hval
        rw [hi₁1, mul_one, hi₂0 i₁ hlt, mul_zero] at hval
        exact False.elim (hc₁ hval)
      · rfl
      · have hval := congrFun heq i₂
        change c₁ * u₁ i₂ = c₂ * u₂ i₂ at hval
        rw [hi₁0 i₂ hgt, mul_zero, hi₂1, mul_one] at hval
        exact False.elim (hc₂ hval.symm)
    subst hi_eq
    have hc_eq : c₁ = c₂ := by
      have hval := congrFun heq i₁
      change c₁ * u₁ i₁ = c₂ * u₂ i₁ at hval
      rw [hi₁1, hi₂1, mul_one, mul_one] at hval
      exact hval
    subst hc_eq
    have hu_eq : u₁ = u₂ := by
      ext j
      have hval := congrFun heq j
      change c₁ * u₁ j = c₁ * u₂ j at hval
      exact mul_left_cancel₀ hc₁ hval
    exact Prod.ext rfl hu_eq
  have himg : (U ×ˢ firstOneFinset p n).image scale = N := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, scale, N, U,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_firstOneFinset_iff, isFirstNonzeroOne_iff]
    constructor
    · rintro ⟨c, u, ⟨hc, ⟨i, hi1, _⟩⟩, rfl⟩
      intro h0
      have hval := congrFun h0 i
      change c * u i = 0 at hval
      rw [hi1, mul_one] at hval
      exact hc hval
    · intro hv
      have hex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      let i₀ := Fin.find (fun i : Fin n ↦ v i ≠ 0) hex
      have hi₀ : v i₀ ≠ 0 := Fin.find_spec (p := fun i : Fin n ↦ v i ≠ 0) hex
      let c : ZMod p := v i₀
      let u : Fin n → ZMod p := c⁻¹ • v
      refine ⟨c, u, ⟨hi₀, ⟨i₀, ?_, ?_⟩⟩, ?_⟩
      · change c⁻¹ * v i₀ = 1
        exact inv_mul_cancel₀ hi₀
      · intro i' hi'
        have h0 : v i' = 0 := not_not.mp (Fin.find_min (p := fun i : Fin n ↦ v i ≠ 0) hex hi')
        change c⁻¹ * v i' = 0
        rw [h0, mul_zero]
      · ext j
        change c * (c⁻¹ * v j) = v j
        rw [← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
  rw [← hU_card, ← hN_card, ← himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- For a prime `p` and dimension `n : ℕ`, `(firstOneFinset p n).card = (p ^ n - 1) / (p - 1)`. -/
theorem card_firstOneFinset (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (firstOneFinset p n).card = (p ^ n - 1) / (p - 1) := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← mul_card_firstOneFinset p n, Nat.mul_div_right _ hpos]

/-- Appends either `1` (if `u ⬝ᵥ u = 0`) or `0` (if `u ⬝ᵥ u ≠ 0`) at the last coordinate of
`u : Fin (t - 1) → ZMod p`, producing a non-self-orthogonal vector in `Fin t → ZMod p`. -/
noncomputable def extNonSelfOrthogonalVec {p t : ℕ} (ht : 1 ≤ t) (u : Fin (t - 1) → ZMod p) :
    Fin t → ZMod p := by
  classical
  let c : ZMod p := if u ⬝ᵥ u = 0 then 1 else 0
  exact fun i ↦ Fin.snoc (α := fun _ ↦ ZMod p) u c (Fin.cast (Nat.sub_add_cancel ht).symm i)

/-- Injectivity of `extNonSelfOrthogonalVec ht`. -/
theorem extNonSelfOrthogonalVec_injective {p t : ℕ} (ht : 1 ≤ t) :
    Function.Injective
      (extNonSelfOrthogonalVec ht : (Fin (t - 1) → ZMod p) → Fin t → ZMod p) := by
  intro u v h
  ext j
  have hj := congrFun h (Fin.cast (Nat.sub_add_cancel ht) j.castSucc)
  simpa [extNonSelfOrthogonalVec] using hj

private lemma dotProduct_snoc_cast_self {p t : ℕ} (ht : 1 ≤ t)
    (u : Fin (t - 1) → ZMod p) (c : ZMod p) :
    (fun i : Fin t ↦
        Fin.snoc (α := fun _ ↦ ZMod p) u c (Fin.cast (Nat.sub_add_cancel ht).symm i)) ⬝ᵥ
      (fun i : Fin t ↦
        Fin.snoc (α := fun _ ↦ ZMod p) u c (Fin.cast (Nat.sub_add_cancel ht).symm i)) =
      u ⬝ᵥ u + c * c := by
  simp only [dotProduct]
  rw [Fintype.sum_equiv (finCongr (Nat.sub_add_cancel ht).symm)
    (fun i : Fin t ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u c (Fin.cast (Nat.sub_add_cancel ht).symm i) *
        Fin.snoc (α := fun _ ↦ ZMod p) u c (Fin.cast (Nat.sub_add_cancel ht).symm i))
    (fun j : Fin (t - 1 + 1) ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u c j * Fin.snoc (α := fun _ ↦ ZMod p) u c j)
    (fun _ ↦ rfl)]
  rw [Fin.sum_univ_castSucc]
  simp

/-- For every `u : Fin (t - 1) → ZMod p`, `extNonSelfOrthogonalVec ht u` is
non-self-orthogonal. -/
theorem isNonSelfOrthogonalVec_extNonSelfOrthogonalVec {p t : ℕ} [NeZero (1 : ZMod p)]
    (ht : 1 ≤ t) (u : Fin (t - 1) → ZMod p) :
    IsNonSelfOrthogonalVec (extNonSelfOrthogonalVec ht u) := by
  classical
  rw [isNonSelfOrthogonalVec_iff]
  change (fun i : Fin t ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u (if u ⬝ᵥ u = 0 then 1 else 0)
        (Fin.cast (Nat.sub_add_cancel ht).symm i)) ⬝ᵥ
    (fun i : Fin t ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u (if u ⬝ᵥ u = 0 then 1 else 0)
        (Fin.cast (Nat.sub_add_cancel ht).symm i)) ≠ 0
  rw [dotProduct_snoc_cast_self ht]
  by_cases hu : u ⬝ᵥ u = 0
  · simp [hu]
  · simp [hu]

/-- If `u : Fin (t - 1) → ZMod p` satisfies `IsFirstNonzeroOne u`, then
`extNonSelfOrthogonalVec ht u` also satisfies `IsFirstNonzeroOne`. -/
theorem IsFirstNonzeroOne.extNonSelfOrthogonalVec {p t : ℕ} (ht : 1 ≤ t)
    {u : Fin (t - 1) → ZMod p} (hu : IsFirstNonzeroOne u) :
    IsFirstNonzeroOne (extNonSelfOrthogonalVec ht u) := by
  classical
  obtain ⟨i, hi1, hi0⟩ := (isFirstNonzeroOne_iff u).mp hu
  rw [isFirstNonzeroOne_iff]
  let i_t : Fin t := Fin.cast (Nat.sub_add_cancel ht) i.castSucc
  refine ⟨i_t, ?_, ?_⟩
  · simpa [Papers.arxiv_2402_08274.extNonSelfOrthogonalVec, i_t] using hi1
  · intro k hk
    have hk_lt : k.1 < i.1 := hk
    have hk_bound : k.1 < t - 1 := lt_trans hk_lt i.isLt
    let k' : Fin (t - 1) := ⟨k.1, hk_bound⟩
    have hkeq : Fin.cast (Nat.sub_add_cancel ht).symm k = k'.castSucc := by
      ext
      rfl
    dsimp only [Papers.arxiv_2402_08274.extNonSelfOrthogonalVec]
    rw [hkeq, Fin.snoc_castSucc]
    exact hi0 k' hk_lt

/-- **Equation (12), first inequality**: for a prime `p` and `1 ≤ t`,
`(p ^ (t - 1) - 1) / (p - 1) ≤ (nonSelfOrthogonalFirstOneFinset p t).card`. -/
theorem div_le_card_nonSelfOrthogonalFirstOneFinset (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 1 ≤ t) :
    (p ^ (t - 1) - 1) / (p - 1) ≤ (nonSelfOrthogonalFirstOneFinset p t).card := by
  classical
  rw [← card_firstOneFinset p (t - 1)]
  let emb : (Fin (t - 1) → ZMod p) ↪ (Fin t → ZMod p) :=
    ⟨extNonSelfOrthogonalVec ht, extNonSelfOrthogonalVec_injective ht⟩
  have hsub : (firstOneFinset p (t - 1)).map emb ⊆ nonSelfOrthogonalFirstOneFinset p t := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    rw [mem_firstOneFinset_iff] at hu
    rw [mem_nonSelfOrthogonalFirstOneFinset_iff]
    exact ⟨isNonSelfOrthogonalVec_extNonSelfOrthogonalVec ht u, hu.extNonSelfOrthogonalVec ht⟩
  rw [← Finset.card_map emb]
  exact Finset.card_le_card hsub

/-- **Equation (12), second inequality**: for a prime `p` and `2 ≤ t`,
`p ^ (t - 2) ≤ (p ^ (t - 1) - 1) / (p - 1)` and
`p ^ (t - 2) ≤ (nonSelfOrthogonalFirstOneFinset p t).card`. -/
theorem pow_le_card_nonSelfOrthogonalFirstOneFinset (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t) :
    p ^ (t - 2) ≤ (nonSelfOrthogonalFirstOneFinset p t).card := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow_pos : 1 ≤ p ^ (t - 2) := Nat.one_le_pow _ _ hp.pos
  have hmul : p ^ (t - 2) * (p - 1) ≤ p ^ (t - 1) - 1 := by
    have heq : p ^ (t - 2) * (p - 1) + p ^ (t - 2) = p ^ (t - 1) := by
      have hsub : t - 2 + 1 = t - 1 := by omega
      calc p ^ (t - 2) * (p - 1) + p ^ (t - 2)
          = p ^ (t - 2) * (p - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = p ^ (t - 2) * p := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = p ^ (t - 2 + 1) := (pow_succ p (t - 2)).symm
        _ = p ^ (t - 1) := by rw [hsub]
    omega
  have hdiv : p ^ (t - 2) ≤ (p ^ (t - 1) - 1) / (p - 1) :=
    (Nat.le_div_iff_mul_le hpos).mpr hmul
  exact hdiv.trans (div_le_card_nonSelfOrthogonalFirstOneFinset p (by omega))

/-- The `m`-th tensor power `Q = V^{⊗ m} ⊆ Fin (t ^ m) → ZMod p` of
`V = nonSelfOrthogonalFirstOneFinset p t` (Section 4.3, line 585). -/
noncomputable def tensorPowerNonSelfOrthogonalFinset (p t m : ℕ) [NeZero p] :
    Finset (Fin (t ^ m) → ZMod p) :=
  finsetVecTensorPow m (nonSelfOrthogonalFirstOneFinset p t)

/-- Definitional unfolding of `tensorPowerNonSelfOrthogonalFinset`. -/
lemma tensorPowerNonSelfOrthogonalFinset_def (p t m : ℕ) [NeZero p] :
    tensorPowerNonSelfOrthogonalFinset p t m =
      finsetVecTensorPow m (nonSelfOrthogonalFirstOneFinset p t) := by
  rfl

/-- Membership characterization for `tensorPowerNonSelfOrthogonalFinset`. -/
@[simp, grind =]
lemma mem_tensorPowerNonSelfOrthogonalFinset_iff {p t m : ℕ} [NeZero p]
    {w : Fin (t ^ m) → ZMod p} :
    w ∈ tensorPowerNonSelfOrthogonalFinset p t m ↔
      ∃ v : Fin m → Fin t → ZMod p,
        (∀ j, v j ∈ nonSelfOrthogonalFirstOneFinset p t) ∧ piVecTensor v = w := by
  simp [tensorPowerNonSelfOrthogonalFinset]

/-- Every vector `w ∈ tensorPowerNonSelfOrthogonalFinset p t m` is non-self-orthogonal
(Section 4.3, line 590). -/
theorem isNonSelfOrthogonalVec_of_mem_tensorPowerNonSelfOrthogonalFinset
    {p t m : ℕ} [Fact p.Prime] {w : Fin (t ^ m) → ZMod p}
    (hw : w ∈ tensorPowerNonSelfOrthogonalFinset p t m) :
    IsNonSelfOrthogonalVec w := by
  rw [mem_tensorPowerNonSelfOrthogonalFinset_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [isNonSelfOrthogonalVec_iff, dotProduct_piVecTensor]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    (isNonSelfOrthogonalVec_iff (v j)).mp
      (isNonSelfOrthogonalVec_of_mem_nonSelfOrthogonalFirstOneFinset (hv j))

/-- Exact cardinality formula `|Q| = |V| ^ m` for `tensorPowerNonSelfOrthogonalFinset p t m`,
by Claim 2.1. -/
theorem card_tensorPowerNonSelfOrthogonalFinset (p t m : ℕ) [NeZero p] :
    (tensorPowerNonSelfOrthogonalFinset p t m).card =
      (nonSelfOrthogonalFirstOneFinset p t).card ^ m :=
  card_finsetVecTensorPow_eq_pow m
    (fun _ hv ↦ isFirstNonzeroOne_of_mem_nonSelfOrthogonalFirstOneFinset hv)

/-- **Equation (13)**: for a prime `p` and `2 ≤ t`,
`p ^ (m * (t - 2)) ≤ (tensorPowerNonSelfOrthogonalFinset p t m).card`. -/
theorem pow_le_card_tensorPowerNonSelfOrthogonalFinset (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 2 ≤ t) (m : ℕ) :
    p ^ (m * (t - 2)) ≤ (tensorPowerNonSelfOrthogonalFinset p t m).card := by
  rw [card_tensorPowerNonSelfOrthogonalFinset, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (pow_le_card_nonSelfOrthogonalFirstOneFinset p ht) m

end NormalizedSetAndTensorPower

/-! ### 2. Box-Pair Collection `\calB` and Covering Bound -/

section BoxPairsAndProbabilisticBound

/-- The collection `\calB` of pairs of `m`-fold tensor boxes
`(C₁^{(1)} ⊗ ... ⊗ C₁^{(m)}, C₂^{(1)} ⊗ ... ⊗ C₂^{(m)})` built from `m` pairs in a collection
`C : Finset (Finset (Fin t → F) × Finset (Fin t → F))`. -/
noncomputable def tensorBoxPairCollection {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (C : Finset (Finset (Fin t → F) × Finset (Fin t → F))) :
    Finset (Finset (Fin (t ^ m) → F) × Finset (Fin (t ^ m) → F)) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m ↦ C)).image
    (fun c ↦ (finsetVecTensor (fun j ↦ (c j).1), finsetVecTensor (fun j ↦ (c j).2)))

/-- Membership characterization for `tensorBoxPairCollection`. -/
@[simp, grind =]
lemma mem_tensorBoxPairCollection_iff {F : Type*} [CommSemiring F] {m t : ℕ}
    {C : Finset (Finset (Fin t → F) × Finset (Fin t → F))}
    {b : Finset (Fin (t ^ m) → F) × Finset (Fin (t ^ m) → F)} :
    b ∈ tensorBoxPairCollection m C ↔
      ∃ c : Fin m → Finset (Fin t → F) × Finset (Fin t → F),
        (∀ j, c j ∈ C) ∧
        (finsetVecTensor (fun j ↦ (c j).1), finsetVecTensor (fun j ↦ (c j).2)) = b := by
  classical
  simp [tensorBoxPairCollection]

/-- The cardinality of `tensorBoxPairCollection m C` is at most `C.card ^ m`. -/
theorem card_tensorBoxPairCollection_le {F : Type*} [CommSemiring F] {t : ℕ} (m : ℕ)
    (C : Finset (Finset (Fin t → F) × Finset (Fin t → F))) :
    (tensorBoxPairCollection m C).card ≤ C.card ^ m := by
  classical
  calc (tensorBoxPairCollection m C).card
      ≤ (Fintype.piFinset (fun _ : Fin m ↦ C)).card := Finset.card_image_le
    _ = C.card ^ m := by simp [Fintype.card_piFinset]

private lemma card_finsetVecTensor_le {F : Type*} [CommSemiring F] {m t : ℕ}
    (A : Fin m → Finset (Fin t → F)) :
    (finsetVecTensor A).card ≤ ∏ j : Fin m, (A j).card := by
  classical
  have hsub : finsetVecTensor A ⊆ (Fintype.piFinset A).image piVecTensor := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_finsetVecTensor_iff.mp hw
    exact Finset.mem_image_of_mem piVecTensor (Fintype.mem_piFinset.mpr hv)
  calc (finsetVecTensor A).card
      ≤ ((Fintype.piFinset A).image piVecTensor).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset A).card := Finset.card_image_le
    _ = ∏ j : Fin m, (A j).card := Fintype.card_piFinset _

/-- **Equation (16)**: if every pair `(c₁, c₂) ∈ C` satisfies
`c₁.card * c₂.card ≤ M`, then every box pair `(b₁, b₂) ∈ tensorBoxPairCollection m C` satisfies
`b₁.card * b₂.card ≤ M ^ m`. -/
theorem card_mul_card_le_of_mem_tensorBoxPairCollection {F : Type*} [CommSemiring F] {m t : ℕ}
    {C : Finset (Finset (Fin t → F) × Finset (Fin t → F))} {M : ℕ}
    (hC : ∀ c ∈ C, c.1.card * c.2.card ≤ M)
    {b : Finset (Fin (t ^ m) → F) × Finset (Fin (t ^ m) → F)}
    (hb : b ∈ tensorBoxPairCollection m C) :
    b.1.card * b.2.card ≤ M ^ m := by
  classical
  rw [mem_tensorBoxPairCollection_iff] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  calc (finsetVecTensor (fun j ↦ (c j).1)).card * (finsetVecTensor (fun j ↦ (c j).2)).card
      ≤ (∏ j : Fin m, (c j).1.card) * (∏ j : Fin m, (c j).2.card) :=
        Nat.mul_le_mul (card_finsetVecTensor_le _) (card_finsetVecTensor_le _)
    _ = ∏ j : Fin m, ((c j).1.card * (c j).2.card) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ _ : Fin m, M := Finset.prod_le_prod fun j _ ↦ hC (c j) (hc j)
    _ = M ^ m := by simp [Finset.prod_const]

/-- Box-pair covering lemma (Section 4.3, lines 616–620): if `C` covers every cross-non-orthogonal
pair `(A₁, A₂)` in `Fin t → F`, then `tensorBoxPairCollection m C` covers every cross-non-orthogonal
pair `(G₁, G₂)` of subsets of `finsetVecTensorPow m V`. -/
theorem exists_mem_tensorBoxPairCollection_subset_of_forall_dotProduct_ne_zero
    {F : Type*} [CommRing F] {m t : ℕ}
    {V : Finset (Fin t → F)}
    {C : Finset (Finset (Fin t → F) × Finset (Fin t → F))}
    (hcov : ∀ A₁ A₂ : Finset (Fin t → F),
      (∀ v₁ ∈ A₁, ∀ v₂ ∈ A₂, v₁ ⬝ᵥ v₂ ≠ 0) → ∃ c ∈ C, A₁ ⊆ c.1 ∧ A₂ ⊆ c.2)
    {G₁ G₂ : Finset (Fin (t ^ m) → F)}
    (hG₁Q : G₁ ⊆ finsetVecTensorPow m V) (hG₂Q : G₂ ⊆ finsetVecTensorPow m V)
    (hG : ∀ v₁ ∈ G₁, ∀ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ ≠ 0) :
    ∃ b ∈ tensorBoxPairCollection m C, G₁ ⊆ b.1 ∧ G₂ ⊆ b.2 := by
  classical
  have hfac₁ : ∀ w : G₁, ∃ v : Fin m → Fin t → F, (∀ j, v j ∈ V) ∧ piVecTensor v = w.1 :=
    fun w ↦ mem_finsetVecTensorPow_iff.mp (hG₁Q w.2)
  have hfac₂ : ∀ w : G₂, ∃ v : Fin m → Fin t → F, (∀ j, v j ∈ V) ∧ piVecTensor v = w.1 :=
    fun w ↦ mem_finsetVecTensorPow_iff.mp (hG₂Q w.2)
  choose factor₁ _hfac₁_mem hfac₁_eq using hfac₁
  choose factor₂ _hfac₂_mem hfac₂_eq using hfac₂
  let A₁ : Fin m → Finset (Fin t → F) := fun j ↦ Finset.univ.image (fun w : G₁ ↦ factor₁ w j)
  let A₂ : Fin m → Finset (Fin t → F) := fun j ↦ Finset.univ.image (fun w : G₂ ↦ factor₂ w j)
  have hA_nonorth : ∀ j : Fin m, ∀ v₁ ∈ A₁ j, ∀ v₂ ∈ A₂ j, v₁ ⬝ᵥ v₂ ≠ 0 := by
    intro j v₁ hv₁ v₂ hv₂
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hv₂
    have hne : w₁.1 ⬝ᵥ w₂.1 ≠ 0 := hG w₁.1 w₁.2 w₂.1 w₂.2
    rw [← hfac₁_eq w₁, ← hfac₂_eq w₂, dotProduct_piVecTensor] at hne
    intro h0
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  choose c hc_mem hc_sub using fun j ↦ hcov (A₁ j) (A₂ j) (hA_nonorth j)
  refine ⟨(finsetVecTensor (fun j ↦ (c j).1), finsetVecTensor (fun j ↦ (c j).2)),
    mem_tensorBoxPairCollection_iff.mpr ⟨c, hc_mem, rfl⟩, ?_, ?_⟩
  · intro w hw
    rw [mem_finsetVecTensor_iff]
    let wG : G₁ := ⟨w, hw⟩
    refine ⟨factor₁ wG, fun j ↦ (hc_sub j).1 ?_, hfac₁_eq wG⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ wG)
  · intro w hw
    rw [mem_finsetVecTensor_iff]
    let wG : G₂ := ⟨w, hw⟩
    refine ⟨factor₂ wG, fun j ↦ (hc_sub j).2 ?_, hfac₂_eq wG⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ wG)

end BoxPairsAndProbabilisticBound

end Papers.arxiv_2402_08274
