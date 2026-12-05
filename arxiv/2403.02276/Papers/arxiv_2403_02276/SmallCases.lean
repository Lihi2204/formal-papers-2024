module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Leo Douhovnikoff, "Diametric
   problem for permutations with the Ulam metric (optimal anticodes)", arXiv:2403.02276,
   https://arxiv.org/abs/2403.02276, DOI: https://doi.org/10.1016/j.jcta.2024.106002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02276.Basic

/-!
# Optimal Deletion Anticodes in Special Cases and Auxiliary Polynomial Upper Bound

This module formalizes Propositions 2 and 3 of Devlin and Douhovnikoff on optimal deletion
anticodes in `Equiv.Perm (Fin n)`:
- **Proposition 2(i)** (`maxDelAnticodeCard_self`, `maxDelAnticodeCard_sub_one`):
  $f_n(n) = f_{n-1}(n) = n!$ (alongside `maxDelAnticodeCard_zero_right` $f_0(n) = 1$ from
  `Basic.lean`).
- **Proposition 2(ii)** (`maxDelAnticodeCard_sub_two`): $f_{n-2}(n) = n! / 2$ for $2 \le n$,
  proved by pairing every permutation with its reversal `Fin.revPerm`.
- **Proposition 2(iii)** (`maxDelAnticodeCard_one_right`): $f_1(n) = n$ for $1 \le n$, proved by
  induction via the initial-symbol position partition (`Claims 1–3`).
- **Proposition 3** (`maxDelAnticodeCard_other_bounds`,
  `maxDelAnticodeCard_le_four_mul_choose_sq`, `maxDelAnticodeCard_le_four_mul_pow_div_factorial`):
  for $1 \le k \le n$,
  $f_k(n) \le 4 n (k - 1)! \binom{n - 1}{k - 1}^2 \le 4 n^{2k - 1} / (k - 1)!$, proved via
  arbitrary-symbol contraction `contractAt` along an edge of `SimpleGraph.orderDisagreementGraph`.

## Main declarations

- **Arbitrary-symbol contraction**:
  - `contractAt`, `succAbove_contractAt_apply`, `succAbove_contractAt_symm_apply`,
    `contractAtEquiv`, `del_insert_eq_iff_contractAt_del_eq`,
    `contractAt_eq_iff_del_singleton_eq`, `delDist_contractAt_le_of_del_eq`: order-preserving
    contraction of `Equiv.Perm (Fin (n + 1))` to `Equiv.Perm (Fin n)` deleting any symbol
    `w : Fin (n + 1)`.
- **Proposition 2 — exact values of $f_k(n)$ in special cases**:
  - `maxDelAnticodeCard_self`, `maxDelAnticodeCard_sub_one`: $f_n(n) = n!$ and $f_{n-1}(n) = n!$.
  - `maxDelAnticodeCard_sub_two`: $f_{n-2}(n) = n! / 2$ for $2 \le n$.
  - `maxDelAnticodeCard_one_right`: $f_1(n) = n$ for $1 \le n$.
- **Proposition 3 — four-ball contraction upper bound**:
  - `maxDelAnticodeCard_other_bounds`, `maxDelAnticodeCard_le_four_mul_choose_sq`,
    `maxDelAnticodeCard_le_four_mul_pow_div_factorial`:
    $f_k(n) \le 4 n (k - 1)! \binom{n - 1}{k - 1}^2 \le 4 n^{2k - 1} / (k - 1)!$ for
    $1 \le k \le n$.
- **Concrete `[Nontrivial]` witnesses**:
  - `maxDelAnticodeCard_three_one`, `maxDelAnticodeCard_four_two`: non-vacuity witnesses on
    `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (lines 144–164) and Section 3
(lines 201–243):
- `\label{proposition:special cases proven}` (`main.tex:144-151, 204-227`) ↔
  `maxDelAnticodeCard_self`, `maxDelAnticodeCard_sub_one`, `maxDelAnticodeCard_sub_two`,
  `maxDelAnticodeCard_one_right`.
- `\label{proposition:other bound}` (`main.tex:158-163, 229-243`) ↔
  `maxDelAnticodeCard_other_bounds`, `maxDelAnticodeCard_le_four_mul_choose_sq`,
  `maxDelAnticodeCard_le_four_mul_pow_div_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_02276

open Equiv.Perm

section ContractAt

/-- Order-preserving contraction of `γ : Equiv.Perm (Fin (n + 1))` to `Equiv.Perm (Fin n)` obtained
by deleting an arbitrary symbol `w : Fin (n + 1)` from `γ`'s one-line representation and reindexing
the remaining `n` positions and symbols via `Fin.succAbove`. -/
def contractAt {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (γ.symm w)).trans
    (({ toFun := fun i ↦ ⟨γ i.1, fun h ↦ i.2 (γ.injective (by simpa using h))⟩
        invFun := fun y ↦ ⟨γ.symm y.1, fun h ↦ y.2 (by simpa using congrArg γ h)⟩
        left_inv := fun i ↦ Subtype.ext (γ.symm_apply_apply i.1)
        right_inv := fun y ↦ Subtype.ext (γ.apply_symm_apply y.1) } :
      {i : Fin (n + 1) // i ≠ γ.symm w} ≃ {y : Fin (n + 1) // y ≠ w}).trans
      (finSuccAboveEquiv w).symm)

lemma contractAt_def {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1)) :
    contractAt γ w = (finSuccAboveEquiv (γ.symm w)).trans
      (({ toFun := fun i ↦ ⟨γ i.1, fun h ↦ i.2 (γ.injective (by simpa using h))⟩
          invFun := fun y ↦ ⟨γ.symm y.1, fun h ↦ y.2 (by simpa using congrArg γ h)⟩
          left_inv := fun i ↦ Subtype.ext (γ.symm_apply_apply i.1)
          right_inv := fun y ↦ Subtype.ext (γ.apply_symm_apply y.1) } :
        {i : Fin (n + 1) // i ≠ γ.symm w} ≃ {y : Fin (n + 1) // y ≠ w}).trans
        (finSuccAboveEquiv w).symm) := rfl

/-- Evaluation rule for `contractAt` under `Fin.succAbove`. -/
@[simp, grind =] theorem succAbove_contractAt_apply {n : ℕ} (γ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1)) (j : Fin n) :
    w.succAbove (contractAt γ w j) = γ ((γ.symm w).succAbove j) := by
  dsimp only [contractAt_def, Equiv.trans_apply]
  exact congrArg Subtype.val ((finSuccAboveEquiv w).apply_symm_apply _)

/-- Inverse evaluation rule for `contractAt` under `Fin.succAbove`. -/
@[simp, grind =] theorem succAbove_contractAt_symm_apply {n : ℕ} (γ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1)) (x : Fin n) :
    (γ.symm w).succAbove ((contractAt γ w).symm x) = γ.symm (w.succAbove x) := by
  apply γ.injective
  rw [γ.apply_symm_apply, ← succAbove_contractAt_apply, Equiv.apply_symm_apply]

/-- Contracting at `Fin.last n` agrees with `contractLast`. -/
@[simp, grind =] theorem contractAt_last {n : ℕ} (γ : Equiv.Perm (Fin (n + 1))) :
    contractAt γ (Fin.last n) = contractLast γ := by
  ext1 j
  apply Fin.castSucc_injective n
  rw [← Fin.succAbove_last, succAbove_contractAt_apply, Fin.succAbove_last,
    castSucc_contractLast_apply]

/-- Bijection decomposing `γ : Equiv.Perm (Fin (n + 1))` into the position `γ.symm w : Fin (n + 1)`
of a chosen symbol `w` and the contracted permutation `contractAt γ w : Equiv.Perm (Fin n)`. -/
def contractAtEquiv {n : ℕ} (w : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun γ := (γ.symm w, contractAt γ w)
  invFun pσ := (finSuccEquiv' pσ.1).trans ((Equiv.optionCongr pσ.2).trans (finSuccEquiv' w).symm)
  left_inv γ := by
    ext i
    refine Fin.succAboveCases (γ.symm w) ?_ (fun j ↦ ?_) i
    · simp
    · simp [succAbove_contractAt_apply]
  right_inv := fun ⟨p, σ⟩ ↦ by
    let γ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' w).symm)
    have hp : γ.symm w = p := γ.injective (by simp [γ])
    refine Prod.ext hp ?_
    ext1 j
    apply Fin.succAbove_right_injective (p := w)
    change w.succAbove (contractAt γ w j) = w.succAbove (σ j)
    rw [succAbove_contractAt_apply, hp]
    simp [γ]

@[simp, grind =] theorem contractAtEquiv_apply {n : ℕ} (w : Fin (n + 1))
    (γ : Equiv.Perm (Fin (n + 1))) :
    contractAtEquiv w γ = (γ.symm w, contractAt γ w) := rfl

@[simp, grind =] theorem contractAt_contractAtEquiv_symm {n : ℕ} (w p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    contractAt ((contractAtEquiv w).symm (p, σ)) w = σ :=
  congrArg Prod.snd ((contractAtEquiv w).apply_symm_apply (p, σ))

@[simp, grind =] theorem symm_apply_contractAtEquiv_symm {n : ℕ} (w p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    ((contractAtEquiv w).symm (p, σ)).symm w = p :=
  congrArg Prod.fst ((contractAtEquiv w).apply_symm_apply (p, σ))

/-- Deleting `insert w (A.map (Fin.succAboveEmb w))` from `γ₁, γ₂` equates them if and only if
deleting `A` equates their contractions `contractAt γ₁ w` and `contractAt γ₂ w`. -/
theorem del_insert_eq_iff_contractAt_del_eq {n : ℕ} {γ₁ γ₂ : Equiv.Perm (Fin (n + 1))}
    {w : Fin (n + 1)} {A : Finset (Fin n)} :
    γ₁.del (insert w (A.map (Fin.succAboveEmb w))) =
      γ₂.del (insert w (A.map (Fin.succAboveEmb w))) ↔
      (contractAt γ₁ w).del A = (contractAt γ₂ w).del A := by
  rw [del_eq_iff_forall_lt, del_eq_iff_forall_lt]
  constructor
  · intro hord x y hx hy
    have hx' : w.succAbove x ∉ insert w (A.map (Fin.succAboveEmb w)) := by
      simp [Fin.succAbove_ne, hx]
    have hy' : w.succAbove y ∉ insert w (A.map (Fin.succAboveEmb w)) := by
      simp [Fin.succAbove_ne, hy]
    rw [← Fin.succAbove_lt_succAbove_iff (p := γ₁.symm w),
      ← Fin.succAbove_lt_succAbove_iff (p := γ₂.symm w),
      succAbove_contractAt_symm_apply γ₁ w x, succAbove_contractAt_symm_apply γ₁ w y,
      succAbove_contractAt_symm_apply γ₂ w x, succAbove_contractAt_symm_apply γ₂ w y]
    exact hord (w.succAbove x) (w.succAbove y) hx' hy'
  · intro hord x' y' hx' hy'
    have hxw : x' ≠ w := fun h ↦ hx' (h ▸ Finset.mem_insert_self _ _)
    have hyw : y' ≠ w := fun h ↦ hy' (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hxw
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hyw
    have hxA : x ∉ A := fun h ↦
      hx' (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, h, rfl⟩))
    have hyA : y ∉ A := fun h ↦
      hy' (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, h, rfl⟩))
    rw [← succAbove_contractAt_symm_apply γ₁ w x, ← succAbove_contractAt_symm_apply γ₁ w y,
      ← succAbove_contractAt_symm_apply γ₂ w x, ← succAbove_contractAt_symm_apply γ₂ w y,
      Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff]
    exact hord x y hxA hyA

/-- Two permutations have identical `w`-contractions if and only if they become equal upon
deleting `{w}`. -/
theorem contractAt_eq_iff_del_singleton_eq {n : ℕ} {γ₁ γ₂ : Equiv.Perm (Fin (n + 1))}
    {w : Fin (n + 1)} :
    contractAt γ₁ w = contractAt γ₂ w ↔ γ₁.del {w} = γ₂.del {w} := by
  have h := @del_insert_eq_iff_contractAt_del_eq n γ₁ γ₂ w ∅
  simp only [Finset.map_empty, Finset.insert_empty] at h
  rw [h, del_empty, del_empty, ← toList_toUlamString, ← toList_toUlamString,
    UlamString.toList_injective.eq_iff, (toUlamString_injective n).eq_iff]

/-- If `γ₁.del B = γ₂.del B` and `w ∈ B`, then contracting `w` leaves deletion distance at most
`B.card - 1`. -/
theorem delDist_contractAt_le_of_del_eq {n : ℕ} {γ₁ γ₂ : Equiv.Perm (Fin (n + 1))}
    {B : Finset (Fin (n + 1))} {w : Fin (n + 1)} (hw : w ∈ B) (hdel : γ₁.del B = γ₂.del B) :
    (contractAt γ₁ w).delDist (contractAt γ₂ w) ≤ B.card - 1 := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun x ↦ w.succAbove x ∈ B
  have hB_eq : insert w (A.map (Fin.succAboveEmb w)) = B := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hw
      · rcases Finset.mem_map.mp hz' with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
    · intro hz
      rcases eq_or_ne z w with rfl | hzw
      · exact Finset.mem_insert_self _ _
      · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hzw
        exact Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩, rfl⟩)
  have hw_notMem : w ∉ A.map (Fin.succAboveEmb w) := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨x, -, hx⟩
    exact Fin.succAbove_ne w x hx
  have hcard : B.card = A.card + 1 := by
    rw [← hB_eq, Finset.card_insert_of_notMem hw_notMem, Finset.card_map]
  refine delDist_le_iff.mpr ⟨A, by omega, ?_⟩
  apply del_insert_eq_iff_contractAt_del_eq.mp
  rwa [hB_eq]

end ContractAt

section SpecialCases

/-- At radius `n`, the maximum `n`-anticode size in `Equiv.Perm (Fin n)` is `n!`. -/
@[simp, grind =] theorem maxDelAnticodeCard_self (n : ℕ) :
    maxDelAnticodeCard n n = n.factorial :=
  maxDelAnticodeCard_eq_factorial_of_sub_one_le (Nat.sub_le n 1)

/-- At radius `n - 1`, the maximum `(n - 1)`-anticode size in `Equiv.Perm (Fin n)` is `n!`. -/
@[simp, grind =] theorem maxDelAnticodeCard_sub_one (n : ℕ) :
    maxDelAnticodeCard n (n - 1) = n.factorial :=
  maxDelAnticodeCard_eq_factorial_of_sub_one_le le_rfl

/-- For `2 ≤ n`, the maximum `(n - 2)`-anticode size in `Equiv.Perm (Fin n)` is `n! / 2`. -/
theorem maxDelAnticodeCard_sub_two {n : ℕ} (hn : 2 ≤ n) :
    maxDelAnticodeCard n (n - 2) = n.factorial / 2 := by
  classical
  have hdesc : 2 * Nat.descFactorial n (n - 2) = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n 2)
    rw [Nat.sub_sub_self hn] at h
    simpa using h
  refine le_antisymm ?_ ?_
  · rw [maxDelAnticodeCard_le_iff]
    intro F hF
    let revMap : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) :=
      ⟨fun σ ↦ σ * Fin.revPerm, mul_left_injective Fin.revPerm⟩
    have hdisj : _root_.Disjoint F (F.map revMap) := by
      rw [Finset.disjoint_left]
      intro τ hτF hτmap
      rcases Finset.mem_map.mp hτmap with ⟨σ, hσF, rfl⟩
      have hle : (σ * Fin.revPerm).delDist σ ≤ n - 2 := hF hτF hσF
      have hdist := delDist_mul_revPerm σ (by omega : 1 ≤ n)
      omega
    have hcard_union : 2 * F.card ≤ n.factorial := by
      calc 2 * F.card = F.card + (F.map revMap).card := by rw [Finset.card_map]; omega
        _ = (F ∪ F.map revMap).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
        _ = n.factorial := by simp [Fintype.card_perm]
    exact Nat.le_div_iff_mul_le (by omega : 0 < 2) |>.mpr (by omega)
  · have hlow := descFactorial_le_maxDelAnticodeCard (Nat.sub_le n 2)
    have hdiv : n.factorial / 2 = Nat.descFactorial n (n - 2) := by omega
    exact hdiv ▸ hlow

private lemma eq_of_apply_zero_eq_of_del_singleton_eq {m : ℕ}
    {x y : Equiv.Perm (Fin (m + 1))} {s₀ : Fin (m + 1)}
    (hx : x 0 = s₀) (hy : y 0 = s₀) (hdel : x.del {s₀} = y.del {s₀}) : x = y := by
  apply (contractAtEquiv s₀).injective
  rw [contractAtEquiv_apply, contractAtEquiv_apply]
  refine Prod.ext ?_ (contractAt_eq_iff_del_singleton_eq.mpr hdel)
  rw [← hx, x.symm_apply_apply, hx, ← hy, y.symm_apply_apply]

private lemma exists_del_singleton_eq_of_delDist_le_one {m : ℕ}
    {σ τ : Equiv.Perm (Fin (m + 1))} (hd : σ.delDist τ ≤ 1) :
    ∃ a : Fin (m + 1), σ.del {a} = τ.del {a} := by
  obtain ⟨A, hA, hdel⟩ := (delDist_le_iff_exists_card_eq (Nat.le_add_left 1 m)).mp hd
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
  exact ⟨a, hdel⟩

private lemma apply_zero_eq_or_apply_one_eq_of_isDelAnticode_one {m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Equiv.Perm (Fin (m + 1)))} (hF : IsDelAnticode (m + 1) 1 F)
    {s₀ : Fin (m + 1)} {x y γ : Equiv.Perm (Fin (m + 1))}
    (hxF : x ∈ F) (hyF : y ∈ F) (hxy : x ≠ y) (hx0 : x 0 = s₀) (hy0 : y 0 = s₀)
    (hγF : γ ∈ F) : γ 0 = s₀ ∨ γ ⟨1, by omega⟩ = s₀ := by
  by_contra! hnot
  rcases hnot with ⟨hγ0, hγ1⟩
  have hsingle : ∀ z : Equiv.Perm (Fin (m + 1)), z ∈ F → z 0 = s₀ → z.del {s₀} = γ.del {s₀} := by
    intro z hzF hz0
    obtain ⟨a, hdel⟩ := exists_del_singleton_eq_of_delDist_le_one (hF hzF hγF)
    suffices ha : a = s₀ from ha ▸ hdel
    by_contra ha_ne
    have hord := del_eq_iff_forall_lt.mp hdel
    have hs₀_not : s₀ ∉ ({a} : Finset (Fin (m + 1))) :=
      Finset.notMem_singleton.mpr (Ne.symm ha_ne)
    have hpos_ge2 : 2 ≤ (γ.symm s₀).val := by
      have h0 : (γ.symm s₀).val ≠ 0 := fun h ↦ by
        have hf : γ.symm s₀ = 0 := Fin.ext h
        exact hγ0 (by simpa using (congrArg γ hf).symm)
      have h1 : (γ.symm s₀).val ≠ 1 := fun h ↦ by
        have hf : γ.symm s₀ = ⟨1, by omega⟩ := Fin.ext h
        exact hγ1 (by simpa using (congrArg γ hf).symm)
      omega
    have h01_ne : γ 0 ≠ a ∨ γ ⟨1, by omega⟩ ≠ a := by
      by_contra! hboth
      have heq : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := γ.injective (hboth.1.trans hboth.2.symm)
      exact absurd (congrArg Fin.val heq) (by simp)
    rcases h01_ne with h0a | h1a
    · have hlt_γ : γ.symm (γ 0) < γ.symm s₀ := by
        rw [γ.symm_apply_apply, Fin.lt_def]
        change 0 < (γ.symm s₀).val
        omega
      have hlt_z :=
        (hord (γ 0) s₀ (Finset.notMem_singleton.mpr h0a) hs₀_not).mpr hlt_γ
      rw [← hz0, z.symm_apply_apply] at hlt_z
      exact Fin.not_lt_zero _ hlt_z
    · have hlt_γ : γ.symm (γ ⟨1, by omega⟩) < γ.symm s₀ := by
        rw [γ.symm_apply_apply, Fin.lt_def]
        change 1 < (γ.symm s₀).val
        omega
      have hlt_z :=
        (hord (γ ⟨1, by omega⟩) s₀ (Finset.notMem_singleton.mpr h1a) hs₀_not).mpr hlt_γ
      rw [← hz0, z.symm_apply_apply] at hlt_z
      exact Fin.not_lt_zero _ hlt_z
  have hx_del := hsingle x hxF hx0
  have hy_del := hsingle y hyF hy0
  exact hxy (eq_of_apply_zero_eq_of_del_singleton_eq hx0 hy0 (hx_del.trans hy_del.symm))

private lemma del_apply_zero_eq_of_apply_zero_of_apply_one {m : ℕ} (hm : 1 ≤ m)
    {x p : Equiv.Perm (Fin (m + 1))} {s₀ : Fin (m + 1)}
    (hx0 : x 0 = s₀) (hp1 : p ⟨1, by omega⟩ = s₀) (hd : x.delDist p ≤ 1) :
    x.del {p 0} = p.del {p 0} := by
  have hp0_ne_s₀ : p 0 ≠ s₀ := by
    intro heq
    have h01 : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := p.injective (heq.trans hp1.symm)
    exact absurd (congrArg Fin.val h01) (by simp)
  obtain ⟨a, hdel⟩ := exists_del_singleton_eq_of_delDist_le_one hd
  rcases eq_or_ne a (p 0) with ha_eq_p0 | ha_p0
  · exact ha_eq_p0 ▸ hdel
  · rcases eq_or_ne a s₀ with ha_eq_s₀ | ha_s₀
    · rw [ha_eq_s₀] at hdel
      rw [del_eq_iff_forall_lt]
      have hord := del_eq_iff_forall_lt.mp hdel
      intro u v hu hv
      have hu_ne : u ≠ p 0 := Finset.notMem_singleton.mp hu
      have hv_ne : v ≠ p 0 := Finset.notMem_singleton.mp hv
      rcases eq_or_ne u s₀ with hu_eq | hu_s₀
      · rw [hu_eq]
        rcases eq_or_ne v s₀ with hv_eq | hv_s₀
        · rw [hv_eq]; simp
        · have hx_lt : x.symm s₀ < x.symm v := by
            rw [← hx0, x.symm_apply_apply]
            have hne0 : x.symm v ≠ 0 := fun h ↦ hv_s₀ (by simpa [hx0] using congrArg x h)
            exact Fin.pos_iff_ne_zero.mpr hne0
          have hp_lt : p.symm s₀ < p.symm v := by
            rw [← hp1, p.symm_apply_apply, Fin.lt_def]
            change 1 < (p.symm v).val
            have hv0 : (p.symm v).val ≠ 0 := fun h ↦ by
              have hf : p.symm v = 0 := Fin.ext h
              exact hv_ne (by simpa using congrArg p hf)
            have hv1 : (p.symm v).val ≠ 1 := fun h ↦ by
              have hf : p.symm v = ⟨1, by omega⟩ := Fin.ext h
              exact hv_s₀ (by simpa [hp1] using congrArg p hf)
            omega
          exact ⟨fun _ ↦ hp_lt, fun _ ↦ hx_lt⟩
      · rcases eq_or_ne v s₀ with hv_eq | hv_s₀
        · rw [hv_eq]
          have hx_nlt : ¬ x.symm u < x.symm s₀ := by
            rw [← hx0, x.symm_apply_apply]
            exact Fin.not_lt_zero _
          have hp_nlt : ¬ p.symm u < p.symm s₀ := by
            rw [← hp1, p.symm_apply_apply, Fin.lt_def]
            change ¬ (p.symm u).val < 1
            have hu0 : (p.symm u).val ≠ 0 := fun h ↦ by
              have hf : p.symm u = 0 := Fin.ext h
              exact hu_ne (by simpa using congrArg p hf)
            omega
          exact ⟨fun h ↦ absurd h hx_nlt, fun h ↦ absurd h hp_nlt⟩
        · exact hord u v (Finset.notMem_singleton.mpr hu_s₀) (Finset.notMem_singleton.mpr hv_s₀)
    · exfalso
      have hord := del_eq_iff_forall_lt.mp hdel
      have hs₀_not : s₀ ∉ ({a} : Finset (Fin (m + 1))) :=
        Finset.notMem_singleton.mpr (Ne.symm ha_s₀)
      have hp0_not : p 0 ∉ ({a} : Finset (Fin (m + 1))) :=
        Finset.notMem_singleton.mpr (Ne.symm ha_p0)
      have hlt_p : p.symm (p 0) < p.symm s₀ := by
        rw [p.symm_apply_apply, ← hp1, p.symm_apply_apply, Fin.lt_def]
        exact Nat.zero_lt_one
      have hlt_x := (hord (p 0) s₀ hp0_not hs₀_not).mpr hlt_p
      rw [← hx0, x.symm_apply_apply] at hlt_x
      exact Fin.not_lt_zero _ hlt_x

private lemma not_two_le_card_zero_and_one_of_isDelAnticode_one {m : ℕ} (hm : 1 ≤ m)
    {F : Finset (Equiv.Perm (Fin (m + 1)))} (hF : IsDelAnticode (m + 1) 1 F)
    (s₀ : Fin (m + 1)) :
    ¬ (2 ≤ (F.filter fun γ ↦ γ 0 = s₀).card ∧
        2 ≤ (F.filter fun γ ↦ γ ⟨1, by omega⟩ = s₀).card) := by
  rintro ⟨hcard0, hcard1⟩
  have hcard0' : 1 < (F.filter fun γ ↦ γ 0 = s₀).card := by omega
  have hcard1' : 1 < (F.filter fun γ ↦ γ ⟨1, by omega⟩ = s₀).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard0'
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard1'
  rcases Finset.mem_filter.mp hx with ⟨hxF, hx0⟩
  rcases Finset.mem_filter.mp hy with ⟨hyF, hy0⟩
  rcases Finset.mem_filter.mp hp with ⟨hpF, hp1⟩
  rcases Finset.mem_filter.mp hq with ⟨hqF, hq1⟩
  have hxp := del_apply_zero_eq_of_apply_zero_of_apply_one hm hx0 hp1 (hF hxF hpF)
  have hxq := del_apply_zero_eq_of_apply_zero_of_apply_one hm hx0 hq1 (hF hxF hqF)
  rcases eq_or_ne (p 0) (q 0) with hpq0 | hpq0
  · have hp_del_q : p.del {p 0} = q.del {p 0} := by
      calc p.del {p 0} = x.del {p 0} := hxp.symm
        _ = x.del {q 0} := by rw [hpq0]
        _ = q.del {q 0} := hxq
        _ = q.del {p 0} := by rw [hpq0]
    exact hpq (eq_of_apply_zero_eq_of_del_singleton_eq rfl hpq0.symm hp_del_q)
  · obtain ⟨a, hpq_del⟩ := exists_del_singleton_eq_of_delDist_le_one (hF hpF hqF)
    have hp0_ne_s₀ : p 0 ≠ s₀ := fun h ↦ by
      have heq : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := p.injective (h.trans hp1.symm)
      exact absurd (congrArg Fin.val heq) (by simp)
    have hq0_ne_s₀ : q 0 ≠ s₀ := fun h ↦ by
      have heq : (0 : Fin (m + 1)) = ⟨1, by omega⟩ := q.injective (h.trans hq1.symm)
      exact absurd (congrArg Fin.val heq) (by simp)
    have hord := del_eq_iff_forall_lt.mp hpq_del
    rcases eq_or_ne a (p 0) with ha_eq_p0 | ha_p0
    · subst ha_eq_p0
      have hs₀_not : s₀ ∉ ({p 0} : Finset (Fin (m + 1))) :=
        Finset.notMem_singleton.mpr hp0_ne_s₀.symm
      have hq0_not : q 0 ∉ ({p 0} : Finset (Fin (m + 1))) :=
        Finset.notMem_singleton.mpr hpq0.symm
      have hlt_q : q.symm (q 0) < q.symm s₀ := by
        rw [q.symm_apply_apply, ← hq1, q.symm_apply_apply, Fin.lt_def]
        exact Nat.zero_lt_one
      have hlt_p := (hord (q 0) s₀ hq0_not hs₀_not).mpr hlt_q
      rw [← hp1, p.symm_apply_apply, Fin.lt_def] at hlt_p
      have hv0 : (p.symm (q 0)).val < 1 := hlt_p
      have h0 : p.symm (q 0) = 0 := Fin.ext (Nat.lt_one_iff.mp hv0)
      exact hpq0 (by simpa using (congrArg p h0).symm)
    · rcases eq_or_ne a (q 0) with ha_eq_q0 | ha_q0
      · subst ha_eq_q0
        have hs₀_not : s₀ ∉ ({q 0} : Finset (Fin (m + 1))) :=
          Finset.notMem_singleton.mpr hq0_ne_s₀.symm
        have hp0_not : p 0 ∉ ({q 0} : Finset (Fin (m + 1))) :=
          Finset.notMem_singleton.mpr hpq0
        have hlt_p : p.symm (p 0) < p.symm s₀ := by
          rw [p.symm_apply_apply, ← hp1, p.symm_apply_apply, Fin.lt_def]
          exact Nat.zero_lt_one
        have hlt_q := (hord (p 0) s₀ hp0_not hs₀_not).mp hlt_p
        rw [← hq1, q.symm_apply_apply, Fin.lt_def] at hlt_q
        have hv0 : (q.symm (p 0)).val < 1 := hlt_q
        have h0 : q.symm (p 0) = 0 := Fin.ext (Nat.lt_one_iff.mp hv0)
        exact hpq0 (by simpa using congrArg q h0)
      · have hp0_not : p 0 ∉ ({a} : Finset (Fin (m + 1))) :=
          Finset.notMem_singleton.mpr (Ne.symm ha_p0)
        have hq0_not : q 0 ∉ ({a} : Finset (Fin (m + 1))) :=
          Finset.notMem_singleton.mpr (Ne.symm ha_q0)
        have hlt_p : p.symm (p 0) < p.symm (q 0) := by
          rw [p.symm_apply_apply]
          have hne0 : p.symm (q 0) ≠ 0 := fun h ↦ hpq0 (by simpa using (congrArg p h).symm)
          exact Fin.pos_iff_ne_zero.mpr hne0
        have hlt_q := (hord (p 0) (q 0) hp0_not hq0_not).mp hlt_p
        rw [q.symm_apply_apply] at hlt_q
        exact Fin.not_lt_zero _ hlt_q

private lemma delDist_contractAt_le_one_of_delDist_le_one {m : ℕ}
    {x y : Equiv.Perm (Fin (m + 1))} (s₀ : Fin (m + 1)) (hd : x.delDist y ≤ 1) :
    (contractAt x s₀).delDist (contractAt y s₀) ≤ 1 := by
  obtain ⟨a, hdel⟩ := exists_del_singleton_eq_of_delDist_le_one hd
  rcases eq_or_ne a s₀ with ha_eq | ha_s₀
  · subst ha_eq
    have hcon : contractAt x a = contractAt y a :=
      contractAt_eq_iff_del_singleton_eq.mpr hdel
    rw [hcon, delDist_self]
    exact Nat.zero_le 1
  · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha_s₀
    refine delDist_le_iff.mpr ⟨{a'}, by simp, ?_⟩
    apply del_insert_eq_iff_contractAt_del_eq.mp
    simp only [Finset.map_singleton, Fin.succAboveEmb_apply]
    have hsub : ({s₀.succAbove a'} : Finset (Fin (m + 1))) ⊆ insert s₀ {s₀.succAbove a'} :=
      Finset.subset_insert _ _
    exact del_eq_of_subset hsub hdel

private lemma card_le_of_isDelAnticode_one :
    ∀ n : ℕ, 1 ≤ n → ∀ F : Finset (Equiv.Perm (Fin n)), IsDelAnticode n 1 F → F.card ≤ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · intro F _
      calc F.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin 1))).card := Finset.card_le_univ F
        _ = 1 := by simp
    · have hm : 1 ≤ m := hm_pos
      intro F hF
      classical
      by_contra! hgt
      have hcard_lt : (Finset.univ : Finset (Fin (m + 1))).card < F.card := by simpa using hgt
      obtain ⟨x, hxF, y, hyF, hxy, hxy0⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (f := fun γ : Equiv.Perm (Fin (m + 1)) ↦ γ 0) (fun _ _ ↦ Finset.mem_univ _)
      let s₀ : Fin (m + 1) := x 0
      have hx0 : x 0 = s₀ := rfl
      have hy0 : y 0 = s₀ := hxy0.symm
      let F₀ : Finset (Equiv.Perm (Fin (m + 1))) := F.filter fun γ ↦ γ 0 = s₀
      let F₁ : Finset (Equiv.Perm (Fin (m + 1))) := F.filter fun γ ↦ γ ⟨1, by omega⟩ = s₀
      have hF_sub : F ⊆ F₀ ∪ F₁ := by
        intro γ hγF
        rcases apply_zero_eq_or_apply_one_eq_of_isDelAnticode_one hm hF hxF hyF hxy hx0 hy0 hγF
          with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγF, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγF, h1⟩)
      have hcard0_ge2 : 2 ≤ F₀.card :=
        Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hxF, hx0⟩,
          y, Finset.mem_filter.mpr ⟨hyF, hy0⟩, hxy⟩
      have hcard1_le1 : F₁.card ≤ 1 := by
        by_contra! hcard1_gt1
        exact not_two_le_card_zero_and_one_of_isDelAnticode_one hm hF s₀ ⟨hcard0_ge2, hcard1_gt1⟩
      let G : Finset (Equiv.Perm (Fin m)) := F₀.image fun γ ↦ contractAt γ s₀
      have hG_anti : IsDelAnticode m 1 G := by
        intro σ₁ hσ₁ σ₂ hσ₂
        rcases Finset.mem_image.mp hσ₁ with ⟨γ₁, hγ₁, rfl⟩
        rcases Finset.mem_image.mp hσ₂ with ⟨γ₂, hγ₂, rfl⟩
        exact delDist_contractAt_le_one_of_delDist_le_one s₀
          (hF (Finset.mem_filter.mp hγ₁).1 (Finset.mem_filter.mp hγ₂).1)
      have hG_card_eq : G.card = F₀.card := by
        refine Finset.card_image_of_injOn fun γ₁ hγ₁ γ₂ hγ₂ hcon ↦ ?_
        have hγ₁0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ₁)).2
        have hγ₂0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ₂)).2
        exact eq_of_apply_zero_eq_of_del_singleton_eq hγ₁0 hγ₂0
          (contractAt_eq_iff_del_singleton_eq.mp hcon)
      have hF₀_le : F₀.card ≤ m := hG_card_eq ▸ ih hm G hG_anti
      have hF_le : F.card ≤ m + 1 := by
        calc F.card ≤ (F₀ ∪ F₁).card := Finset.card_le_card hF_sub
          _ ≤ F₀.card + F₁.card := Finset.card_union_le F₀ F₁
          _ ≤ m + 1 := Nat.add_le_add hF₀_le hcard1_le1
      omega

/-- For `1 ≤ n`, the maximum `1`-anticode size in `Equiv.Perm (Fin n)` is `n`. -/
theorem maxDelAnticodeCard_one_right {n : ℕ} (hn : 1 ≤ n) :
    maxDelAnticodeCard n 1 = n := by
  refine le_antisymm
    (maxDelAnticodeCard_le_iff.mpr (card_le_of_isDelAnticode_one n hn)) ?_
  simpa using descFactorial_le_maxDelAnticodeCard hn

end SpecialCases

section OtherBound

private lemma card_filter_delDist_contractAt_le {m r : ℕ} (hr : r ≤ m)
    (σ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1)) :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin (m + 1)) ↦
      (contractAt σ w).delDist (contractAt γ w) ≤ r).card ≤
      (m + 1) * r.factorial * (m.choose r) ^ 2 := by
  classical
  let S := Finset.univ.filter fun γ : Equiv.Perm (Fin (m + 1)) ↦
    (contractAt σ w).delDist (contractAt γ w) ≤ r
  let T : Finset (Fin (m + 1) × Equiv.Perm (Fin m)) :=
    (Finset.univ : Finset (Fin (m + 1))) ×ˢ delBall (contractAt σ w) r
  have hmaps : (S.map (contractAtEquiv w).toEmbedding) ⊆ T := by
    intro pσ hpσ
    rcases Finset.mem_map.mp hpσ with ⟨γ, hγ, rfl⟩
    rw [Equiv.coe_toEmbedding, contractAtEquiv_apply, Finset.mem_product]
    exact ⟨Finset.mem_univ _, mem_delBall.mpr (Finset.mem_filter.mp hγ).2⟩
  calc S.card = (S.map (contractAtEquiv w).toEmbedding).card := (Finset.card_map _).symm
    _ ≤ T.card := Finset.card_le_card hmaps
    _ = (m + 1) * (delBall (contractAt σ w) r).card := by simp [T]
    _ ≤ (m + 1) * (r.factorial * (m.choose r) ^ 2) :=
        Nat.mul_le_mul_left (m + 1) (card_delBall_le hr (contractAt σ w))
    _ = (m + 1) * r.factorial * (m.choose r) ^ 2 := by ring

/-- Four-ball contraction upper bound on the maximum `k`-anticode size: for `1 ≤ k ≤ n`,
`maxDelAnticodeCard n k ≤ 4 * n * (k - 1)! * ((n - 1).choose (k - 1)) ^ 2`. -/
theorem maxDelAnticodeCard_le_four_mul_choose_sq {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    maxDelAnticodeCard n k ≤ 4 * n * (k - 1).factorial * ((n - 1).choose (k - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (hk1.trans hk)).symm⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hr : r ≤ m := Nat.le_of_succ_le_succ hk
  simp only [Nat.add_sub_cancel]
  rw [maxDelAnticodeCard_le_iff]
  intro F hF
  classical
  by_cases hcard1 : F.card ≤ 1
  · have hch_pos : 0 < m.choose r := Nat.choose_pos hr
    have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
    have hprod_pos : 0 < 4 * (m + 1) * r.factorial * (m.choose r) ^ 2 := by positivity
    omega
  · obtain ⟨α, hαF, β, hβF, hαβ⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    have hnot_bot : SimpleGraph.orderDisagreementGraph α β ≠ ⊥ := by
      intro hbot
      have hvc : (SimpleGraph.orderDisagreementGraph α β).IsVertexCover
          ((∅ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
        intro x y hadj
        rw [hbot] at hadj
        exact False.elim hadj
      have hdel := del_eq_iff_isVertexCover_orderDisagreementGraph.mpr hvc
      have hd0 : α.delDist β = 0 :=
        Nat.eq_zero_of_le_zero (delDist_le_iff.mpr ⟨∅, le_rfl, hdel⟩)
      exact hαβ (delDist_eq_zero.mp hd0)
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin (m + 1),
        (SimpleGraph.orderDisagreementGraph α β).Adj u v := by
      by_contra! hall
      exact hnot_bot (SimpleGraph.eq_bot_iff_forall_not_adj.mpr hall)
    let Bf (σ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1)) : Finset (Equiv.Perm (Fin (m + 1))) :=
      Finset.univ.filter fun γ ↦ (contractAt σ w).delDist (contractAt γ w) ≤ r
    have hF_sub : F ⊆ (Bf α u ∪ Bf α v) ∪ (Bf β u ∪ Bf β v) := by
      intro γ hγF
      obtain ⟨A, hA_card, hA_eq⟩ := (delDist_le_iff_exists_card_eq hk).mp (hF hαF hγF)
      obtain ⟨B, hB_card, hB_eq⟩ := (delDist_le_iff_exists_card_eq hk).mp (hF hβF hγF)
      have hAB_eq : α.del (A ∪ B) = β.del (A ∪ B) :=
        (del_eq_of_subset Finset.subset_union_left hA_eq).trans
          (del_eq_of_subset Finset.subset_union_right hB_eq).symm
      have hvc := del_eq_iff_isVertexCover_orderDisagreementGraph.mp hAB_eq
      have hit : u ∈ A ∪ B ∨ v ∈ A ∪ B := by
        simpa using hvc huv
      have hmem_Bf : ∀ {σ : Equiv.Perm (Fin (m + 1))} {C : Finset (Fin (m + 1))}
          {w : Fin (m + 1)}, C.card = r + 1 → σ.del C = γ.del C → w ∈ C → γ ∈ Bf σ w := by
        intro σ C w hCc hCe hwC
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ γ, ?_⟩
        have hle := delDist_contractAt_le_of_del_eq hwC hCe
        rwa [hCc, Nat.add_sub_cancel] at hle
      rcases hit with huAB | hvAB
      · rcases Finset.mem_union.mp huAB with huA | huB
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (hmem_Bf hA_card hA_eq huA))
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (hmem_Bf hB_card hB_eq huB))
      · rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (hmem_Bf hA_card hA_eq hvA))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (hmem_Bf hB_card hB_eq hvB))
    have hb_αu := card_filter_delDist_contractAt_le hr α u
    have hb_αv := card_filter_delDist_contractAt_le hr α v
    have hb_βu := card_filter_delDist_contractAt_le hr β u
    have hb_βv := card_filter_delDist_contractAt_le hr β v
    calc F.card ≤ ((Bf α u ∪ Bf α v) ∪ (Bf β u ∪ Bf β v)).card := Finset.card_le_card hF_sub
      _ ≤ (Bf α u ∪ Bf α v).card + (Bf β u ∪ Bf β v).card := Finset.card_union_le _ _
      _ ≤ ((Bf α u).card + (Bf α v).card) + ((Bf β u).card + (Bf β v).card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ ((m + 1) * r.factorial * (m.choose r) ^ 2 + (m + 1) * r.factorial * (m.choose r) ^ 2) +
            ((m + 1) * r.factorial * (m.choose r) ^ 2 + (m + 1) * r.factorial * (m.choose r) ^ 2) :=
          Nat.add_le_add (Nat.add_le_add hb_αu hb_αv) (Nat.add_le_add hb_βu hb_βv)
      _ = 4 * (m + 1) * r.factorial * (m.choose r) ^ 2 := by ring

private lemma four_mul_choose_sq_le_four_mul_pow_div_factorial {n k : ℕ} (hk1 : 1 ≤ k) :
    ((4 * n * (k - 1).factorial * ((n - 1).choose (k - 1)) ^ 2 : ℕ) : ℝ) ≤
      4 * (n : ℝ) ^ (2 * k - 1) / ((k - 1).factorial : ℝ) := by
  let r := k - 1
  have hchoose_mul : r.factorial * (n - 1).choose r ≤ n ^ r := by
    calc r.factorial * (n - 1).choose r = Nat.descFactorial (n - 1) r :=
          (Nat.descFactorial_eq_factorial_mul_choose (n - 1) r).symm
      _ ≤ (n - 1) ^ r := Nat.descFactorial_le_pow (n - 1) r
      _ ≤ n ^ r := Nat.pow_le_pow_left (Nat.sub_le n 1) r
  have hnat : (4 * n * r.factorial * ((n - 1).choose r) ^ 2) * r.factorial ≤
      4 * n ^ (2 * r + 1) := by
    calc (4 * n * r.factorial * ((n - 1).choose r) ^ 2) * r.factorial
        = 4 * n * (r.factorial * (n - 1).choose r) ^ 2 := by ring
      _ ≤ 4 * n * (n ^ r) ^ 2 := Nat.mul_le_mul_left (4 * n) (Nat.pow_le_pow_left hchoose_mul 2)
      _ = 4 * n ^ (2 * r + 1) := by ring
  have hpow_idx : 2 * k - 1 = 2 * r + 1 := by omega
  rw [hpow_idx, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
  exact_mod_cast hnat

/-- Chained four-ball contraction upper bound on the maximum `k`-anticode size: for `1 ≤ k ≤ n`,
`maxDelAnticodeCard n k ≤ 4 * n * (k - 1)! * ((n - 1).choose (k - 1)) ^ 2` and
`4 * n * (k - 1)! * ((n - 1).choose (k - 1)) ^ 2 ≤ 4 * n ^ (2 * k - 1) / (k - 1)!`. -/
theorem maxDelAnticodeCard_other_bounds {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    maxDelAnticodeCard n k ≤ 4 * n * (k - 1).factorial * ((n - 1).choose (k - 1)) ^ 2 ∧
      ((4 * n * (k - 1).factorial * ((n - 1).choose (k - 1)) ^ 2 : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ (2 * k - 1) / ((k - 1).factorial : ℝ) :=
  ⟨maxDelAnticodeCard_le_four_mul_choose_sq hk1 hk,
    four_mul_choose_sq_le_four_mul_pow_div_factorial hk1⟩

/-- Real-power corollary of the four-ball contraction bound: for `1 ≤ k ≤ n`,
`(maxDelAnticodeCard n k : ℝ) ≤ 4 * (n : ℝ) ^ (2 * k - 1) / ((k - 1)! : ℝ)`. -/
theorem maxDelAnticodeCard_le_four_mul_pow_div_factorial {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (maxDelAnticodeCard n k : ℝ) ≤ 4 * (n : ℝ) ^ (2 * k - 1) / ((k - 1).factorial : ℝ) := by
  obtain ⟨h1, h2⟩ := maxDelAnticodeCard_other_bounds hk1 hk
  exact ((Nat.cast_le (α := ℝ)).mpr h1).trans h2

end OtherBound

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` for `maxDelAnticodeCard_one_right`:
`maxDelAnticodeCard 3 1 = 3`. -/
theorem maxDelAnticodeCard_three_one : maxDelAnticodeCard 3 1 = 3 :=
  maxDelAnticodeCard_one_right (by omega)

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 4)` for `maxDelAnticodeCard_sub_two`:
`maxDelAnticodeCard 4 2 = 12`. -/
theorem maxDelAnticodeCard_four_two : maxDelAnticodeCard 4 2 = 12 := by
  rw [maxDelAnticodeCard_sub_two (by omega : 2 ≤ 4)]
  decide

end Witnesses

end Papers.arxiv_2403_02276
