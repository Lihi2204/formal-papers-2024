module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v2, https://arxiv.org/abs/2402.05777v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05777.DihedralGroups

/-!
# Parity-Alternating Permutations and the Group $\Gamma_n^{n-1}$

This module formalizes under standard Lean axioms the parity-alternating permutation group $PAP_n$,
its cardinality formulas for even and odd $n$, the inversion-parity constancy and disjoint-union
characterization of $PAP_n = \Gamma_n^{n-1} \sqcup (-\Gamma_n^{n-1})$, the exact half-size theorem
$|\Gamma_n^{n-1}| = \frac{1}{2}|PAP_n|$ for $n \ge 3$, and the odd/even comparison between
$\Gamma_n^{n-1}$ and $\Gamma_n^n = A_n$ from Section 4 of Fernandes and Vernitski, *Groups of
permutations preserving orientation (parity) of subsets of a fixed size, and related monoids*
(`arXiv:2402.05777v2`).

## Main declarations

* `Papers.arxiv_2402_05777.IsParityAlternating`,
  `Papers.arxiv_2402_05777.parityAlternatingGroup`,
  `Papers.arxiv_2402_05777.card_parityAlternatingGroup_even`,
  `Papers.arxiv_2402_05777.card_parityAlternatingGroup_odd`: the group $PAP_n$ and its
  cardinality formulas.
* `Papers.arxiv_2402_05777.card_inversions_erase_mod_two_eq_of_mem_pap`: Lemma
  (`lem:in-PAP-all-equal`).
* `Papers.arxiv_2402_05777.negGammaSubOne`,
  `Papers.arxiv_2402_05777.parityAlternatingGroup_eq_union`: the set $-\Gamma_n^{n-1}$ and
  Lemma (`lem:Gamma-in-PAP`).
* `Papers.arxiv_2402_05777.two_mul_card_gammaGroup_sub_one`: Theorem
  $|\Gamma_n^{n-1}| = \frac{1}{2}|PAP_n|$.
* `Papers.arxiv_2402_05777.not_gammaGroup_sub_one_le_self_of_even`,
  `Papers.arxiv_2402_05777.gammaGroup_sub_one_eq_inf_of_odd`: observation for even $n$ and
  Proposition (`grnew`).

## Source correspondence

* Section 4 (lines 176–235): definition and cardinality of $PAP_n$ (line 178), Lemma
  (`lem:in-PAP-all-equal`, lines 182–191), Lemma (`lem:Gamma-in-PAP`, lines 195–206),
  Theorem ($|\Gamma_n^{n-1}| = \frac{1}{2}|PAP_n|$, lines 208–220), even-$n$ counterexample
  (line 222), and Proposition (`grnew`, lines 224–235).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Parity-alternating permutations and the group $PAP_n$ -/

/-- A permutation `α : Equiv.Perm (Fin n)` is parity-alternating if consecutive indices
`a` and `a + 1` (for `a + 1 < n`) map to elements of opposite parity. -/
def IsParityAlternating {n : ℕ} (α : Equiv.Perm (Fin n)) : Prop :=
  ∀ a : Fin n, (ha : (a : ℕ) + 1 < n) → (α a : ℕ) % 2 ≠ (α ⟨(a : ℕ) + 1, ha⟩ : ℕ) % 2

/-- Unfolding lemma for `IsParityAlternating`. -/
theorem isParityAlternating_def {n : ℕ} (α : Equiv.Perm (Fin n)) :
    IsParityAlternating α ↔
      ∀ a : Fin n, (ha : (a : ℕ) + 1 < n) → (α a : ℕ) % 2 ≠ (α ⟨(a : ℕ) + 1, ha⟩ : ℕ) % 2 := by
  rfl

/-- Computable decidability of `IsParityAlternating`. -/
instance instDecidableIsParityAlternating {n : ℕ} (α : Equiv.Perm (Fin n)) :
    Decidable (IsParityAlternating α) :=
  decidable_of_iff _ (isParityAlternating_def α).symm

/-- A permutation is parity-alternating if and only if it either preserves the parity of every
element or flips the parity of every element. -/
theorem isParityAlternating_iff_mod_two {n : ℕ} {α : Equiv.Perm (Fin n)} :
    IsParityAlternating α ↔
      (∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2) ∨
      (∀ a : Fin n, (α a : ℕ) % 2 = ((a : ℕ) + 1) % 2) := by
  rw [isParityAlternating_def]
  constructor
  · intro hα
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl fun a => a.elim0
    have hstep : ∀ k : ℕ, (hk : k < n) →
        (α ⟨k, hk⟩ : ℕ) % 2 = ((α ⟨0, hn⟩ : ℕ) + k) % 2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hne := hα ⟨k, by omega⟩ hk
        dsimp at hne; omega
    have h0 : (α ⟨0, hn⟩ : ℕ) % 2 = 0 ∨ (α ⟨0, hn⟩ : ℕ) % 2 = 1 := by omega
    rcases h0 with h0 | h0
    · left; intro a; have ha := hstep (a : ℕ) a.isLt; simp only [Fin.eta] at ha; omega
    · right; intro a; have ha := hstep (a : ℕ) a.isLt; simp only [Fin.eta] at ha; omega
  · rintro (hpres | hflip) a ha
    · have h1 := hpres a; have h2 := hpres ⟨(a : ℕ) + 1, ha⟩; dsimp at h2; omega
    · have h1 := hflip a; have h2 := hflip ⟨(a : ℕ) + 1, ha⟩; dsimp at h2; omega

private theorem perm_apply_inv {n : ℕ} (α : Equiv.Perm (Fin n)) (a : Fin n) : α (α⁻¹ a) = a := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl

/-- The subgroup $PAP_n \le S_n$ of parity-alternating permutations on `Fin n`. -/
def parityAlternatingGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {α : Equiv.Perm (Fin n) | IsParityAlternating α}
  one_mem' := isParityAlternating_iff_mod_two.mpr (Or.inl fun _ => rfl)
  mul_mem' {α β} hα hβ := by
    change IsParityAlternating α at hα
    change IsParityAlternating β at hβ
    change IsParityAlternating (α * β)
    rw [isParityAlternating_iff_mod_two] at hα hβ ⊢
    rcases hα with hα | hα <;> rcases hβ with hβ | hβ
    · exact Or.inl fun a => by rw [Equiv.Perm.mul_apply, hα, hβ]
    · exact Or.inr fun a => by rw [Equiv.Perm.mul_apply, hα, hβ]
    · exact Or.inr fun a => by rw [Equiv.Perm.mul_apply, hα]; have := hβ a; omega
    · exact Or.inl fun a => by rw [Equiv.Perm.mul_apply, hα]; have := hβ a; omega
  inv_mem' {α} hα := by
    change IsParityAlternating α at hα
    change IsParityAlternating α⁻¹
    rw [isParityAlternating_iff_mod_two] at hα ⊢
    rcases hα with hα | hα
    · exact Or.inl fun a => by
        have h := hα (α⁻¹ a); rw [perm_apply_inv] at h; exact h.symm
    · exact Or.inr fun a => by
        have h := hα (α⁻¹ a); rw [perm_apply_inv] at h; omega

/-- Membership in `parityAlternatingGroup n` coincides with `IsParityAlternating`. -/
@[simp, grind =] theorem mem_parityAlternatingGroup_iff {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ parityAlternatingGroup n ↔ IsParityAlternating α := by rfl

/-- Membership in `parityAlternatingGroup n` via global parity preservation or reversal. -/
theorem mem_parityAlternatingGroup_iff_mod_two {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ parityAlternatingGroup n ↔
      (∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2) ∨
      (∀ a : Fin n, (α a : ℕ) % 2 = ((a : ℕ) + 1) % 2) :=
  isParityAlternating_iff_mod_two

/-- Computable decidable membership in `parityAlternatingGroup n`. -/
instance instDecidablePredMemParityAlternatingGroup (n : ℕ) :
    DecidablePred (· ∈ parityAlternatingGroup n) :=
  fun α => decidable_of_iff (IsParityAlternating α) mem_parityAlternatingGroup_iff.symm

/-- `Fintype` structure on `parityAlternatingGroup n`. -/
instance instFintypeParityAlternatingGroup (n : ℕ) : Fintype (parityAlternatingGroup n) :=
  Subtype.fintype (· ∈ parityAlternatingGroup n)

private theorem card_fin_filter_mod_two (n r : ℕ) (hr : r < 2) :
    (Finset.univ.filter fun a : Fin n => (a : ℕ) % 2 = r).card = (n + 1 - r) / 2 := by
  have hbij : (Finset.univ.filter fun a : Fin n => (a : ℕ) % 2 = r).card =
      (Finset.range ((n + 1 - r) / 2)).card := by
    refine Finset.card_bij (fun a _ => (a : ℕ) / 2) (fun a ha => ?_)
      (fun a₁ ha₁ a₂ ha₂ h => ?_) (fun m hm => ?_)
    · have := a.isLt; have := (Finset.mem_filter.mp ha).2
      exact Finset.mem_range.mpr (by omega)
    · have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2
      exact Fin.ext (by omega)
    · have hm' : m < (n + 1 - r) / 2 := Finset.mem_range.mp hm
      refine ⟨⟨2 * m + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      dsimp; omega
  rw [hbij, Finset.card_range]

/-- When `n` is odd, every permutation in `parityAlternatingGroup n` preserves the parity of
every element of `Fin n`. -/
theorem val_mod_two_eq_of_mem_parityAlternatingGroup_of_odd {n : ℕ} (hn : Odd n)
    {α : Equiv.Perm (Fin n)} (hα : α ∈ parityAlternatingGroup n) (a : Fin n) :
    (α a : ℕ) % 2 = (a : ℕ) % 2 := by
  rcases mem_parityAlternatingGroup_iff_mod_two.mp hα with hpres | hflip
  · exact hpres a
  · exfalso
    let E : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (x : ℕ) % 2 = 0
    let O : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (x : ℕ) % 2 = 1
    have hsub : E.image α ⊆ O := by
      intro y hy
      obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hy
      have hx0 := (Finset.mem_filter.mp hxE).2
      have hfx := hflip x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard_le : E.card ≤ O.card := by
      rw [← Finset.card_image_of_injective E α.injective]
      exact Finset.card_le_card hsub
    rw [card_fin_filter_mod_two n 0 (by omega), card_fin_filter_mod_two n 1 (by omega)] at hcard_le
    obtain ⟨k, rfl⟩ := hn
    omega

/-- When `n` is odd, a permutation belongs to `parityAlternatingGroup n` if and only if it
preserves the parity of every element. -/
theorem mem_parityAlternatingGroup_iff_of_odd {n : ℕ} (hn : Odd n) {α : Equiv.Perm (Fin n)} :
    α ∈ parityAlternatingGroup n ↔ ∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2 :=
  ⟨val_mod_two_eq_of_mem_parityAlternatingGroup_of_odd hn,
    fun h => mem_parityAlternatingGroup_iff_mod_two.mpr (Or.inl h)⟩

private def slicePerm (n r : ℕ) (hr : r < 2) (α : Equiv.Perm (Fin n))
    (hα : ∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2) :
    Equiv.Perm (Fin ((n + 1 - r) / 2)) where
  toFun i := ⟨(α ⟨2 * (i : ℕ) + r, by omega⟩ : ℕ) / 2, by
    have hlt := (α ⟨2 * (i : ℕ) + r, by omega⟩).isLt
    have hm := hα ⟨2 * (i : ℕ) + r, by omega⟩; dsimp at hm; omega⟩
  invFun j := ⟨(α.symm ⟨2 * (j : ℕ) + r, by omega⟩ : ℕ) / 2, by
    have hlt := (α.symm ⟨2 * (j : ℕ) + r, by omega⟩).isLt
    have hm := hα (α.symm ⟨2 * (j : ℕ) + r, by omega⟩)
    rw [Equiv.apply_symm_apply] at hm; dsimp at hm; omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    have hm := hα ⟨2 * (i : ℕ) + r, by omega⟩
    have heq : (⟨2 * ((α ⟨2 * (i : ℕ) + r, by omega⟩ : ℕ) / 2) + r, by
        have := (α ⟨2 * (i : ℕ) + r, by omega⟩).isLt; dsimp at hm; omega⟩ : Fin n) =
        α ⟨2 * (i : ℕ) + r, by omega⟩ := Fin.ext (by dsimp at hm ⊢; omega)
    rw [heq, Equiv.symm_apply_apply]; dsimp; omega
  right_inv j := by
    apply Fin.ext; dsimp only
    have hm := hα (α.symm ⟨2 * (j : ℕ) + r, by omega⟩)
    rw [Equiv.apply_symm_apply] at hm
    have heq : (⟨2 * ((α.symm ⟨2 * (j : ℕ) + r, by omega⟩ : ℕ) / 2) + r, by
        have := (α.symm ⟨2 * (j : ℕ) + r, by omega⟩).isLt; dsimp at hm; omega⟩ : Fin n) =
        α.symm ⟨2 * (j : ℕ) + r, by omega⟩ := Fin.ext (by dsimp at hm ⊢; omega)
    rw [heq, Equiv.apply_symm_apply]; dsimp; omega

private def mergePerm {n : ℕ}
    (π₀ : Equiv.Perm (Fin ((n + 1) / 2))) (π₁ : Equiv.Perm (Fin (n / 2))) :
    Equiv.Perm (Fin n) where
  toFun a :=
    if h : (a : ℕ) % 2 = 0 then
      ⟨2 * (π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ), by
        have := (π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩
    else
      ⟨2 * (π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1, by
        have := (π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩
  invFun a :=
    if h : (a : ℕ) % 2 = 0 then
      ⟨2 * (π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ), by
        have := (π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩
    else
      ⟨2 * (π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1, by
        have := (π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩
  left_inv a := by
    apply Fin.ext; dsimp only
    by_cases h : (a : ℕ) % 2 = 0
    · simp only [h, ↓reduceDIte]
      have hm : (2 * (π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ)) % 2 = 0 := by omega
      simp only [hm, ↓reduceDIte]
      have hd : (⟨2 * (π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) / 2, by
          have := (π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩ :
          Fin ((n + 1) / 2)) = π₀ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hd, Equiv.symm_apply_apply]; dsimp; omega
    · simp only [h, ↓reduceDIte]
      have hm : ¬((2 * (π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1) % 2 = 0) := by omega
      simp only [hm, ↓reduceDIte]
      have hd : (⟨(2 * (π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1) / 2, by
          have := (π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩ :
          Fin (n / 2)) = π₁ ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hd, Equiv.symm_apply_apply]; dsimp; omega
  right_inv a := by
    apply Fin.ext; dsimp only
    by_cases h : (a : ℕ) % 2 = 0
    · simp only [h, ↓reduceDIte]
      have hm : (2 * (π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ)) % 2 = 0 := by omega
      simp only [hm, ↓reduceDIte]
      have hd : (⟨2 * (π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) / 2, by
          have := (π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩ :
          Fin ((n + 1) / 2)) = π₀.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hd, Equiv.apply_symm_apply]; dsimp; omega
    · simp only [h, ↓reduceDIte]
      have hm : ¬((2 * (π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1) % 2 = 0) := by
        omega
      simp only [hm, ↓reduceDIte]
      have hd : (⟨(2 * (π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ : ℕ) + 1) / 2, by
          have := (π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩).isLt; omega⟩ :
          Fin (n / 2)) = π₁.symm ⟨(a : ℕ) / 2, by have := a.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hd, Equiv.apply_symm_apply]; dsimp; omega

private def preservesParityEquiv (n : ℕ) :
    {α : Equiv.Perm (Fin n) // ∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2} ≃
      Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)) where
  toFun α := (slicePerm n 0 (by omega) α.1 α.2, slicePerm n 1 (by omega) α.1 α.2)
  invFun π :=
    ⟨mergePerm π.1 π.2, fun a => by
      dsimp [mergePerm]
      by_cases h : (a : ℕ) % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> omega⟩
  left_inv α := by
    apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
    dsimp [mergePerm, slicePerm]
    by_cases h : (a : ℕ) % 2 = 0
    · simp only [h, ↓reduceDIte]
      have ha : (⟨2 * ((a : ℕ) / 2), by have := a.isLt; omega⟩ : Fin n) = a :=
        Fin.ext (by dsimp; omega)
      have hm := α.2 a
      rw [ha]; omega
    · simp only [h, ↓reduceDIte]
      have ha : (⟨2 * ((a : ℕ) / 2) + 1, by have := a.isLt; omega⟩ : Fin n) = a :=
        Fin.ext (by dsimp; omega)
      have hm := α.2 a
      rw [ha]; omega
  right_inv π := by
    apply Prod.ext
    · apply Equiv.ext; intro i; apply Fin.ext
      dsimp [slicePerm, mergePerm]
      have hm : (2 * (i : ℕ)) % 2 = 0 := by omega
      simp only [hm, ↓reduceDIte]
      have hi : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin ((n + 1) / 2)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hi]; omega
    · apply Equiv.ext; intro i; apply Fin.ext
      dsimp [slicePerm, mergePerm]
      have hm : ¬((2 * (i : ℕ) + 1) % 2 = 0) := by omega
      simp only [hm, ↓reduceDIte]
      have hi : (⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin (n / 2)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hi]; omega

private theorem val_sigmaPerm_mod_two_of_even {n : ℕ} (hn : Even n) (hpos : 0 < n) (a : Fin n) :
    (sigmaPerm n a : ℕ) % 2 = ((a : ℕ) + 1) % 2 := by
  rw [val_sigmaPerm hpos]
  obtain ⟨k, rfl⟩ := hn
  by_cases h : (a : ℕ) + 1 < k + k
  · rw [Nat.mod_eq_of_lt h]
  · have heq : (a : ℕ) + 1 = k + k := by have := a.isLt; omega
    rw [heq, Nat.mod_self]; omega

/-- For odd `n`, `parityAlternatingGroup n` has cardinality
`((n - 1) / 2).factorial * ((n + 1) / 2).factorial`. -/
theorem card_parityAlternatingGroup_of_odd {n : ℕ} (hn : Odd n) :
    Fintype.card (parityAlternatingGroup n) =
      ((n - 1) / 2).factorial * ((n + 1) / 2).factorial := by
  let e1 : parityAlternatingGroup n ≃
      {α : Equiv.Perm (Fin n) // ∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2} :=
    Equiv.subtypeEquivRight fun _ => mem_parityAlternatingGroup_iff_of_odd hn
  have hcard : Fintype.card (parityAlternatingGroup n) =
      Fintype.card (Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2))) :=
    Fintype.card_congr (e1.trans (preservesParityEquiv n))
  rw [hcard, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, mul_comm]
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) / 2 = (2 * k + 1 - 1) / 2 by omega]

/-- For `n = 2 * k + 1`, `parityAlternatingGroup (2 * k + 1)` has cardinality
`k.factorial * (k + 1).factorial`. -/
theorem card_parityAlternatingGroup_odd (k : ℕ) :
    Fintype.card (parityAlternatingGroup (2 * k + 1)) = k.factorial * (k + 1).factorial := by
  rw [card_parityAlternatingGroup_of_odd ⟨k, rfl⟩,
    show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]

/-- For even `n` with `2 ≤ n`, `parityAlternatingGroup n` has cardinality
`2 * (n / 2).factorial ^ 2`. -/
theorem card_parityAlternatingGroup_of_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    Fintype.card (parityAlternatingGroup n) = 2 * (n / 2).factorial ^ 2 := by
  have hpos : 0 < n := by omega
  set z0 : Fin n := ⟨0, hpos⟩
  let e : parityAlternatingGroup n ≃
      Bool × {α : Equiv.Perm (Fin n) // ∀ a : Fin n, (α a : ℕ) % 2 = (a : ℕ) % 2} :=
    { toFun := fun α =>
        if h : (α.1 z0 : ℕ) % 2 = 0 then
          (false, ⟨α.1, fun a => by
            rcases mem_parityAlternatingGroup_iff_mod_two.mp α.2 with hp | hf
            · exact hp a
            · exfalso; have hfz := hf z0; dsimp [z0] at h hfz; omega⟩)
        else
          (true, ⟨α.1 * (sigmaPerm n)⁻¹, fun a => by
            rcases mem_parityAlternatingGroup_iff_mod_two.mp α.2 with hp | hf
            · exfalso; have hpz := hp z0; dsimp [z0] at h hpz; omega
            · rw [Equiv.Perm.mul_apply, hf]
              have hsig := val_sigmaPerm_mod_two_of_even hn hpos ((sigmaPerm n)⁻¹ a)
              rw [perm_apply_inv] at hsig; omega⟩)
      invFun := fun p =>
        match p with
        | (false, β) => ⟨β.1, mem_parityAlternatingGroup_iff_mod_two.mpr (Or.inl β.2)⟩
        | (true, β) => ⟨β.1 * sigmaPerm n, mem_parityAlternatingGroup_iff_mod_two.mpr
            (Or.inr fun a => by
              rw [Equiv.Perm.mul_apply, β.2, val_sigmaPerm_mod_two_of_even hn hpos])⟩
      left_inv := fun α => by
        apply Subtype.ext
        by_cases h : (α.1 z0 : ℕ) % 2 = 0
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun p => by
        rcases p with ⟨b, β⟩
        cases b
        · have h0 : (β.1 z0 : ℕ) % 2 = 0 := by have := β.2 z0; simp only [z0] at this; exact this
          simp only [h0, ↓reduceDIte]
        · have h1 : ¬((β.1 * sigmaPerm n) z0 : ℕ) % 2 = 0 := by
            rw [Equiv.Perm.mul_apply, β.2, val_sigmaPerm_mod_two_of_even hn hpos]
            simp only [z0]; omega
          simp only [h1, ↓reduceDIte, mul_assoc, mul_inv_cancel, mul_one] }
  have hcard : Fintype.card (parityAlternatingGroup n) =
      Fintype.card (Bool × (Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)))) :=
    Fintype.card_congr (e.trans (Equiv.prodCongr (Equiv.refl Bool) (preservesParityEquiv n)))
  rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega, sq]

/-- For `n = 2 * k` with `0 < k`, `parityAlternatingGroup (2 * k)` has cardinality
`2 * k.factorial ^ 2`. -/
theorem card_parityAlternatingGroup_even {k : ℕ} (hk : 0 < k) :
    Fintype.card (parityAlternatingGroup (2 * k)) = 2 * k.factorial ^ 2 := by
  rw [card_parityAlternatingGroup_of_even ⟨k, by omega⟩ (by omega), show 2 * k / 2 = k by omega]

/-! ### Constancy of inversion parity on $(n - 1)$-element subsets -/

private theorem natAbs_sub_mod_two_of_ne_mod_two {x y : ℕ} (h : x % 2 ≠ y % 2) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) % 2 = 1 ∧ 1 ≤ Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  rcases le_total x y with hle | hle
  · have hsub : (x : ℤ) - (y : ℤ) = -((y - x : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]; omega
  · have hsub : (x : ℤ) - (y : ℤ) = ((x - y : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_natCast]; omega

private theorem ne_mod_two_of_natAbs_sub_mod_two {x y : ℕ}
    (hodd : Int.natAbs ((x : ℤ) - (y : ℤ)) % 2 = 1) : x % 2 ≠ y % 2 := by
  rcases le_total x y with hle | hle
  · have hsub : (x : ℤ) - (y : ℤ) = -((y - x : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast] at hodd; omega
  · have hsub : (x : ℤ) - (y : ℤ) = ((x - y : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_natCast] at hodd; omega

/-- For any parity-alternating permutation `α ∈ parityAlternatingGroup n`, deleting any two
elements `a, b : Fin n` yields restrictions with the same inversion parity. -/
theorem card_inversions_erase_mod_two_eq_of_mem_pap {n : ℕ} {α : Equiv.Perm (Fin n)}
    (hα : α ∈ parityAlternatingGroup n) (a b : Fin n) :
    ((Finset.univ.erase a).inversions α).card % 2 =
      ((Finset.univ.erase b).inversions α).card % 2 := by
  by_cases hn2 : 2 ≤ n
  · have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
        ((Finset.univ.erase ⟨k, by omega⟩).inversions α).card % 2 =
          ((Finset.univ.erase ⟨k + 1, hk⟩).inversions α).card % 2 := by
      intro k hk
      set x : Fin n := ⟨k, by omega⟩
      have hlt : x < sigmaPerm n x := (lt_sigmaPerm_iff x).mpr hk
      have hsig : sigmaPerm n x = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [val_sigmaPerm (by omega)]; exact Nat.mod_eq_of_lt hk
      have hmod := card_inversions_erase_sigmaPerm_mod_two hn2 α x
      rw [card_filter_liesBetween_of_lt α hlt, hsig] at hmod
      have hne : (α x : ℕ) % 2 ≠ (α ⟨k + 1, hk⟩ : ℕ) % 2 :=
        (mem_parityAlternatingGroup_iff.mp hα) x hk
      have ⟨habs_odd, habs_pos⟩ := natAbs_sub_mod_two_of_ne_mod_two hne
      omega
    have hzero : ∀ k : ℕ, (hk : k < n) →
        ((Finset.univ.erase ⟨k, hk⟩).inversions α).card % 2 =
          ((Finset.univ.erase ⟨0, by omega⟩).inversions α).card % 2 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [← hstep k hk, ih (by omega)]
    have ha := hzero (a : ℕ) a.isLt
    have hb := hzero (b : ℕ) b.isLt
    simp only [Fin.eta] at ha hb
    exact ha.trans hb.symm
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact a.elim0
    · rw [Subsingleton.elim a b]

/-! ### The set $-\Gamma_n^{n-1}$ and the disjoint-union characterization of $PAP_n$ -/

/-- The set $-\Gamma_n^{n-1}$ of permutations on `Fin n` whose restriction to every
$(n - 1)$-element subset `Finset.univ.erase a` has an odd number of inversions. -/
def negGammaSubOne (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {α : Equiv.Perm (Fin n) | ∀ a : Fin n, Odd ((Finset.univ.erase a).inversions α).card}

/-- Unfolding lemma for `negGammaSubOne`. -/
theorem negGammaSubOne_def (n : ℕ) :
    negGammaSubOne n =
      {α : Equiv.Perm (Fin n) | ∀ a : Fin n, Odd ((Finset.univ.erase a).inversions α).card} := by
  rfl

/-- Membership characterization for `negGammaSubOne n`. -/
@[simp, grind =] theorem mem_negGammaSubOne_iff {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ negGammaSubOne n ↔ ∀ a : Fin n, Odd ((Finset.univ.erase a).inversions α).card := by rfl

/-- Computable decidable membership in `negGammaSubOne n`. -/
instance instDecidablePredMemNegGammaSubOne (n : ℕ) : DecidablePred (· ∈ negGammaSubOne n) :=
  fun α => decidable_of_iff
    (∀ a : Fin n, Odd ((Finset.univ.erase a).inversions α).card) mem_negGammaSubOne_iff.symm

/-- For `1 ≤ n`, membership in `gammaGroup n (n - 1)` is equivalent to every single-element
deletion `Finset.univ.erase a` having an even number of inversions. -/
theorem mem_gammaGroup_sub_one_iff {n : ℕ} {α : Equiv.Perm (Fin n)} (hn : 1 ≤ n) :
    α ∈ gammaGroup n (n - 1) ↔ ∀ a : Fin n, Even ((Finset.univ.erase a).inversions α).card := by
  rw [mem_gammaGroup_iff]
  constructor
  · intro h a
    exact h (Finset.univ.erase a) (by rw [Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin])
  · intro h S hS
    have hcompl_card : Sᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl_card
    have hSeq : S = Finset.univ.erase a := by
      ext x
      have hx : x ∈ Sᶜ ↔ x = a := by rw [ha, Finset.mem_singleton]
      simp only [Finset.mem_compl] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [hSeq]; exact h a

/-- For `1 ≤ n`, `gammaGroup n (n - 1)` and `negGammaSubOne n` are disjoint. -/
theorem disjoint_gammaGroup_sub_one_negGammaSubOne {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (gammaGroup n (n - 1) : Set (Equiv.Perm (Fin n))) (negGammaSubOne n) := by
  refine Set.disjoint_left.mpr fun α h1 h2 => ?_
  have hev := (mem_gammaGroup_sub_one_iff hn).mp h1 ⟨0, hn⟩
  have hodd := mem_negGammaSubOne_iff.mp h2 ⟨0, hn⟩
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- For `1 ≤ n`, `parityAlternatingGroup n` is the union of `gammaGroup n (n - 1)` and
`negGammaSubOne n`. -/
theorem parityAlternatingGroup_eq_union {n : ℕ} (hn : 1 ≤ n) :
    (parityAlternatingGroup n : Set (Equiv.Perm (Fin n))) =
      (gammaGroup n (n - 1) : Set (Equiv.Perm (Fin n))) ∪ negGammaSubOne n := by
  ext α
  simp only [SetLike.mem_coe, Set.mem_union]
  constructor
  · intro hα
    by_cases hev : Even ((Finset.univ.erase ⟨0, hn⟩).inversions α).card
    · left
      rw [mem_gammaGroup_sub_one_iff hn]
      intro a
      have heq := card_inversions_erase_mod_two_eq_of_mem_pap hα a ⟨0, hn⟩
      rw [Nat.even_iff] at hev ⊢; omega
    · right
      rw [mem_negGammaSubOne_iff]
      intro a
      have heq := card_inversions_erase_mod_two_eq_of_mem_pap hα a ⟨0, hn⟩
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at hev
      rw [Nat.odd_iff]; omega
  · intro hα
    rw [mem_parityAlternatingGroup_iff, isParityAlternating_def]
    intro a ha
    have hn2 : 2 ≤ n := by omega
    have hlt : a < sigmaPerm n a := (lt_sigmaPerm_iff a).mpr ha
    have hsig : sigmaPerm n a = ⟨(a : ℕ) + 1, ha⟩ := by
      apply Fin.ext; rw [val_sigmaPerm (by omega)]; exact Nat.mod_eq_of_lt ha
    have hsame : ((Finset.univ.erase a).inversions α).card % 2 =
        ((Finset.univ.erase (sigmaPerm n a)).inversions α).card % 2 := by
      rcases hα with h1 | h2
      · have he1 := (mem_gammaGroup_sub_one_iff hn).mp h1 a
        have he2 := (mem_gammaGroup_sub_one_iff hn).mp h1 (sigmaPerm n a)
        rw [Nat.even_iff] at he1 he2; omega
      · have ho1 := mem_negGammaSubOne_iff.mp h2 a
        have ho2 := mem_negGammaSubOne_iff.mp h2 (sigmaPerm n a)
        rw [Nat.odd_iff] at ho1 ho2; omega
    have hmod := card_inversions_erase_sigmaPerm_mod_two hn2 α a
    rw [card_filter_liesBetween_of_lt α hlt] at hmod
    have hαne : α a ≠ α (sigmaPerm n a) := fun h => hlt.ne (α.injective h)
    have hpos : 1 ≤ Int.natAbs ((α a : ℤ) - (α (sigmaPerm n a) : ℤ)) := by
      have hvalne : (α a : ℕ) ≠ (α (sigmaPerm n a) : ℕ) := fun h => hαne (Fin.ext h)
      omega
    have habs_odd : Int.natAbs ((α a : ℤ) - (α (sigmaPerm n a) : ℤ)) % 2 = 1 := by omega
    rw [← hsig]
    exact ne_mod_two_of_natAbs_sub_mod_two habs_odd

/-! ### Exact half-size theorem $|\Gamma_n^{n-1}| = \frac{1}{2}|PAP_n|$ -/

private def swapZeroTwo (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩

private theorem swapZeroTwo_mem_pap {n : ℕ} (hn : 3 ≤ n) :
    swapZeroTwo n hn ∈ parityAlternatingGroup n := by
  rw [mem_parityAlternatingGroup_iff_mod_two]
  left; intro a; dsimp [swapZeroTwo]
  by_cases h0 : a = ⟨0, by omega⟩
  · subst h0; simp
  · by_cases h2 : a = ⟨2, by omega⟩
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

private theorem swapZeroTwo_mul_self {n : ℕ} (hn : 3 ≤ n) :
    swapZeroTwo n hn * swapZeroTwo n hn = 1 :=
  Equiv.swap_mul_self _ _

private theorem card_inversions_erase_mul_swapZeroTwo_ne {n : ℕ} (hn : 3 ≤ n)
    (α : Equiv.Perm (Fin n)) :
    ((Finset.univ.erase ⟨0, by omega⟩).inversions α).card % 2 ≠
      ((Finset.univ.erase ⟨2, by omega⟩).inversions (α * swapZeroTwo n hn)).card % 2 := by
  set z0 : Fin n := ⟨0, by omega⟩
  set z1 : Fin n := ⟨1, by omega⟩
  set z2 : Fin n := ⟨2, by omega⟩
  set ξ : Equiv.Perm (Fin n) := swapZeroTwo n hn
  have h01 : z0 < z1 := Fin.lt_def.mpr (by dsimp [z0, z1]; omega)
  have h12 : z1 < z2 := Fin.lt_def.mpr (by dsimp [z1, z2]; omega)
  have h02 : z0 < z2 := h01.trans h12
  have hξ0 : ξ z0 = z2 := Equiv.swap_apply_left z0 z2
  have hξ2 : ξ z2 = z0 := Equiv.swap_apply_right z0 z2
  have hξ1 : ξ z1 = z1 := Equiv.swap_apply_of_ne_of_ne h01.ne' h12.ne
  have hξ_other : ∀ x : Fin n, x ≠ z0 → x ≠ z2 → ξ x = x :=
    fun x h0 h2 => Equiv.swap_apply_of_ne_of_ne h0 h2
  have hξ_inv : ∀ x : Fin n, ξ (ξ x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, swapZeroTwo_mul_self hn]; rfl
  set I₁ : Finset (Fin n × Fin n) := (Finset.univ.erase z0).inversions α
  set I₂ : Finset (Fin n × Fin n) := (Finset.univ.erase z2).inversions (α * ξ)
  set J₁ : Finset (Fin n × Fin n) := I₁.erase (z1, z2)
  set J₂ : Finset (Fin n × Fin n) := I₂.erase (z0, z1)
  have hJ : J₂.card = J₁.card := by
    refine Finset.card_bij (fun p _ => (ξ p.1, ξ p.2)) (fun ⟨x, y⟩ hp => ?_)
      (fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h => by
        have hx := congrArg ξ (Prod.mk.inj h).1
        have hy := congrArg ξ (Prod.mk.inj h).2
        rw [hξ_inv, hξ_inv] at hx hy; exact Prod.ext hx hy)
      (fun ⟨u, v⟩ hp => ?_)
    · rw [Finset.mem_erase, Finset.mem_inversions] at hp
      obtain ⟨hne01, hx2, hy2, hxy, hinv⟩ := hp
      rw [Finset.mem_erase] at hx2 hy2
      have hξx0 : ξ x ≠ z0 := fun h => hx2.1 (by have := congrArg ξ h; rwa [hξ_inv, hξ0] at this)
      have hξy0 : ξ y ≠ z0 := fun h => hy2.1 (by have := congrArg ξ h; rwa [hξ_inv, hξ0] at this)
      have hξlt : ξ x < ξ y := by
        by_cases hx0 : x = z0
        · subst hx0
          have hy1 : y ≠ z1 := fun h => hne01 (Prod.ext rfl h)
          rw [hξ0, hξ_other y hxy.ne' hy2.1, Fin.lt_def]
          have : (y : ℕ) ≠ 0 := fun h => hxy.ne' (Fin.ext h)
          have : (y : ℕ) ≠ 1 := fun h => hy1 (Fin.ext h)
          have : (y : ℕ) ≠ 2 := fun h => hy2.1 (Fin.ext h)
          dsimp [z2]; omega
        · have hy0 : y ≠ z0 := fun h => by
            subst h; rw [Fin.lt_def] at hxy; dsimp [z0] at hxy; omega
          rw [hξ_other x hx0 hx2.1, hξ_other y hy0 hy2.1]; exact hxy
      have hne12 : (ξ x, ξ y) ≠ (z1, z2) := fun h => by
        have hx1 := congrArg ξ (Prod.mk.inj h).1
        have hy2' := congrArg ξ (Prod.mk.inj h).2
        rw [hξ_inv, hξ1] at hx1; rw [hξ_inv, hξ2] at hy2'
        rw [hx1, hy2', Fin.lt_def] at hxy; dsimp [z0, z1] at hxy; omega
      exact Finset.mem_erase.mpr ⟨hne12, Finset.mem_inversions.mpr
        ⟨Finset.mem_erase.mpr ⟨hξx0, Finset.mem_univ _⟩,
         Finset.mem_erase.mpr ⟨hξy0, Finset.mem_univ _⟩, hξlt, hinv⟩⟩
    · rw [Finset.mem_erase, Finset.mem_inversions] at hp
      obtain ⟨hne12, hu0, hv0, huv, hinv⟩ := hp
      rw [Finset.mem_erase] at hu0 hv0
      have hξu2 : ξ u ≠ z2 := fun h => hu0.1 (by have := congrArg ξ h; rwa [hξ_inv, hξ2] at this)
      have hξv2 : ξ v ≠ z2 := fun h => hv0.1 (by have := congrArg ξ h; rwa [hξ_inv, hξ2] at this)
      have hξlt : ξ u < ξ v := by
        by_cases hu2 : u = z2
        · subst hu2
          rw [hξ2, hξ_other v hv0.1 huv.ne', Fin.lt_def]
          have : (v : ℕ) ≠ 0 := fun h => hv0.1 (Fin.ext h)
          dsimp [z0]; omega
        · by_cases hv2 : v = z2
          · subst hv2
            have hu1 : u = z1 := by
              apply Fin.ext; rw [Fin.lt_def] at huv
              have : (u : ℕ) ≠ 0 := fun h => hu0.1 (Fin.ext h)
              dsimp [z1, z2] at huv ⊢; omega
            exact False.elim (hne12 (Prod.ext hu1 rfl))
          · rw [hξ_other u hu0.1 hu2, hξ_other v hv0.1 hv2]; exact huv
      have hne01 : (ξ u, ξ v) ≠ (z0, z1) := fun h => by
        have hu2' := congrArg ξ (Prod.mk.inj h).1
        have hv1 := congrArg ξ (Prod.mk.inj h).2
        rw [hξ_inv, hξ0] at hu2'; rw [hξ_inv, hξ1] at hv1
        rw [hu2', hv1, Fin.lt_def] at huv; dsimp [z1, z2] at huv; omega
      refine ⟨(ξ u, ξ v), Finset.mem_erase.mpr ⟨hne01, Finset.mem_inversions.mpr
        ⟨Finset.mem_erase.mpr ⟨hξu2, Finset.mem_univ _⟩,
         Finset.mem_erase.mpr ⟨hξv2, Finset.mem_univ _⟩, hξlt, ?_⟩⟩,
        Prod.ext (hξ_inv u) (hξ_inv v)⟩
      simpa only [Equiv.Perm.mul_apply, hξ_inv] using hinv
  have hαne : α z1 ≠ α z2 := fun h => h12.ne (α.injective h)
  have h12_iff : (z1, z2) ∈ I₁ ↔ α z2 < α z1 := by
    simp only [I₁, Finset.mem_inversions, Finset.mem_erase, Finset.mem_univ, and_true]
    simp [h01.ne', h02.ne', h12]
  have h01_iff : (z0, z1) ∈ I₂ ↔ α z1 < α z2 := by
    simp only [I₂, Finset.mem_inversions, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.Perm.mul_apply, hξ0, hξ1]
    simp [h02.ne, h12.ne, h01]
  rcases lt_or_gt_of_ne hαne with hlt | hgt
  · have hm1 : (z1, z2) ∉ I₁ := fun h => lt_asymm hlt (h12_iff.mp h)
    have hm2 : (z0, z1) ∈ I₂ := h01_iff.mpr hlt
    have hc1 : J₁.card = I₁.card := by simp [J₁, Finset.erase_eq_of_notMem hm1]
    have hc2 : J₂.card + 1 = I₂.card := Finset.card_erase_add_one hm2
    omega
  · have hm1 : (z1, z2) ∈ I₁ := h12_iff.mpr hgt
    have hm2 : (z0, z1) ∉ I₂ := fun h => lt_asymm hgt (h01_iff.mp h)
    have hc1 : J₁.card + 1 = I₁.card := Finset.card_erase_add_one hm1
    have hc2 : J₂.card = I₂.card := by simp [J₂, Finset.erase_eq_of_notMem hm2]
    omega

/-- For `3 ≤ n`, `gammaGroup n (n - 1)` contains exactly half of the permutations in
`parityAlternatingGroup n`. -/
theorem two_mul_card_gammaGroup_sub_one {n : ℕ} (hn : 3 ≤ n) :
    2 * Fintype.card (gammaGroup n (n - 1)) = Fintype.card (parityAlternatingGroup n) := by
  have hn1 : 1 ≤ n := by omega
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ gammaGroup n (n - 1))
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ negGammaSubOne n)
  let P : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ parityAlternatingGroup n)
  set ξ : Equiv.Perm (Fin n) := swapZeroTwo n hn
  have hξ_mem : ξ ∈ parityAlternatingGroup n := swapZeroTwo_mem_pap hn
  have hξ_sq : ξ * ξ = 1 := swapZeroTwo_mul_self hn
  have hGH : G.card = H.card := by
    refine Finset.card_bij (fun α _ => α * ξ) (fun α hαG => ?_)
      (fun α₁ _ α₂ _ h => mul_right_cancel h) (fun β hβH => ?_)
    · have hα_gam : α ∈ gammaGroup n (n - 1) := (Finset.mem_filter.mp hαG).2
      have hα_pap : α ∈ parityAlternatingGroup n := by
        have hmem : α ∈ (gammaGroup n (n - 1) : Set (Equiv.Perm (Fin n))) ∪ negGammaSubOne n :=
          Or.inl hα_gam
        rwa [← parityAlternatingGroup_eq_union hn1] at hmem
      have hαξ_pap : α * ξ ∈ parityAlternatingGroup n := mul_mem hα_pap hξ_mem
      have hev0 := (mem_gammaGroup_sub_one_iff hn1).mp hα_gam ⟨0, by omega⟩
      have hne := card_inversions_erase_mul_swapZeroTwo_ne hn α
      have hodd2 : ((Finset.univ.erase ⟨2, by omega⟩).inversions (α * ξ)).card % 2 = 1 := by
        dsimp only [ξ]; rw [Nat.even_iff] at hev0; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_negGammaSubOne_iff.mpr fun a => ?_⟩
      have heq := card_inversions_erase_mod_two_eq_of_mem_pap hαξ_pap a ⟨2, by omega⟩
      rw [Nat.odd_iff]; omega
    · have hβ_neg : β ∈ negGammaSubOne n := (Finset.mem_filter.mp hβH).2
      have hβ_pap : β ∈ parityAlternatingGroup n := by
        have hmem : β ∈ (gammaGroup n (n - 1) : Set (Equiv.Perm (Fin n))) ∪ negGammaSubOne n :=
          Or.inr hβ_neg
        rwa [← parityAlternatingGroup_eq_union hn1] at hmem
      have hβξ_pap : β * ξ ∈ parityAlternatingGroup n := mul_mem hβ_pap hξ_mem
      have hodd2 := mem_negGammaSubOne_iff.mp hβ_neg ⟨2, by omega⟩
      have hne := card_inversions_erase_mul_swapZeroTwo_ne hn (β * ξ)
      rw [mul_assoc, hξ_sq, mul_one] at hne
      have hev0 : ((Finset.univ.erase ⟨0, by omega⟩).inversions (β * ξ)).card % 2 = 0 := by
        rw [Nat.odd_iff] at hodd2; omega
      refine ⟨β * ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_gammaGroup_sub_one_iff hn1).mpr fun a => ?_⟩, by rw [mul_assoc, hξ_sq, mul_one]⟩
      have heq := card_inversions_erase_mod_two_eq_of_mem_pap hβξ_pap a ⟨0, by omega⟩
      rw [Nat.even_iff]; omega
  have hdisj : Disjoint G H := Finset.disjoint_left.mpr fun α h1 h2 =>
    Set.disjoint_left.mp (disjoint_gammaGroup_sub_one_negGammaSubOne hn1)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : P = G ∪ H := by
    ext α
    simp only [P, G, H, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    have hset := Set.ext_iff.mp (parityAlternatingGroup_eq_union hn1) α
    simpa only [SetLike.mem_coe, Set.mem_union] using hset
  have hcardG : Fintype.card (gammaGroup n (n - 1)) = G.card :=
    Fintype.card_of_subtype G (fun _ => by simp [G])
  have hcardP : Fintype.card (parityAlternatingGroup n) = P.card :=
    Fintype.card_of_subtype P (fun _ => by simp [P])
  rw [hcardG, hcardP, hunion, Finset.card_union_of_disjoint hdisj, ← hGH, two_mul]

/-- For even `n` with `4 ≤ n`, `gammaGroup n (n - 1)` has cardinality `(n / 2).factorial ^ 2`. -/
theorem card_gammaGroup_sub_one_of_even {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    Fintype.card (gammaGroup n (n - 1)) = (n / 2).factorial ^ 2 := by
  have h := two_mul_card_gammaGroup_sub_one (n := n) (by omega)
  rw [card_parityAlternatingGroup_of_even hn (by omega)] at h
  omega

/-- For `n = 2 * k` with `2 ≤ k`, `gammaGroup (2 * k) (2 * k - 1)` has cardinality
`k.factorial ^ 2`. -/
theorem card_gammaGroup_sub_one_even {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (gammaGroup (2 * k) (2 * k - 1)) = k.factorial ^ 2 := by
  rw [card_gammaGroup_sub_one_of_even ⟨k, by omega⟩ (by omega), show 2 * k / 2 = k by omega]

/-- For odd `n` with `3 ≤ n`, twice the cardinality of `gammaGroup n (n - 1)` equals
`((n - 1) / 2).factorial * ((n + 1) / 2).factorial`. -/
theorem two_mul_card_gammaGroup_sub_one_of_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    2 * Fintype.card (gammaGroup n (n - 1)) =
      ((n - 1) / 2).factorial * ((n + 1) / 2).factorial := by
  rw [two_mul_card_gammaGroup_sub_one h3, card_parityAlternatingGroup_of_odd hn]

/-- For `n = 2 * k + 1` with `1 ≤ k`, twice the cardinality of `gammaGroup (2 * k + 1) (2 * k)`
equals `k.factorial * (k + 1).factorial`. -/
theorem two_mul_card_gammaGroup_sub_one_odd {k : ℕ} (hk : 1 ≤ k) :
    2 * Fintype.card (gammaGroup (2 * k + 1) (2 * k)) = k.factorial * (k + 1).factorial := by
  have h := two_mul_card_gammaGroup_sub_one (n := 2 * k + 1) (by omega)
  rw [Nat.add_sub_cancel, card_parityAlternatingGroup_odd] at h
  exact h

/-! ### Comparison of $\Gamma_n^{n-1}$ with $\Gamma_n^n = A_n$ -/

/-- For even `n` with `2 ≤ n`, the cyclic shift `sigmaPerm n` belongs to `gammaGroup n (n - 1)`
but not to `gammaGroup n n`. -/
theorem sigmaPerm_mem_gammaGroup_sub_one_and_notMem_self {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    sigmaPerm n ∈ gammaGroup n (n - 1) ∧ sigmaPerm n ∉ gammaGroup n n := by
  refine ⟨?_, ?_⟩
  · by_cases h4 : 4 ≤ n
    · rw [sigmaPerm_mem_gammaGroup_iff (by omega) (by omega)]
      obtain ⟨k, rfl⟩ := hn
      exact ⟨k - 1, by omega⟩
    · have hn2 : n = 2 := by obtain ⟨k, rfl⟩ := hn; omega
      subst hn2; simp
  · rw [sigmaPerm_mem_gammaGroup_iff h2 le_rfl]
    exact Nat.not_odd_iff_even.mpr hn

/-- For even `n` with `2 ≤ n`, `gammaGroup n (n - 1)` is not contained in `gammaGroup n n`. -/
theorem not_gammaGroup_sub_one_le_self_of_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    ¬ gammaGroup n (n - 1) ≤ gammaGroup n n := fun hle =>
  (sigmaPerm_mem_gammaGroup_sub_one_and_notMem_self hn h2).2
    (hle (sigmaPerm_mem_gammaGroup_sub_one_and_notMem_self hn h2).1)

/-- For `0 < n` and any permutation `α : Equiv.Perm (Fin n)`, the total number of inversions of
`α` equals the number of inversions on `Finset.univ.erase ⟨0, hn⟩` plus `(α ⟨0, hn⟩ : ℕ)`. -/
theorem card_inversions_univ_eq_erase_zero_add {n : ℕ} (hn : 0 < n) (α : Equiv.Perm (Fin n)) :
    (Finset.univ.inversions α).card =
      ((Finset.univ.erase ⟨0, hn⟩).inversions α).card + (α ⟨0, hn⟩ : ℕ) := by
  set z0 : Fin n := ⟨0, hn⟩
  have hnotmem : z0 ∉ Finset.univ.erase z0 := Finset.notMem_erase z0 Finset.univ
  have huniv : insert z0 (Finset.univ.erase z0) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ z0)
  conv_lhs => rw [← huniv]
  rw [Finset.card_inversions_insert α hnotmem]
  have hleft_empty :
      ((Finset.univ.erase z0).filter fun b => b < z0 ∧ α z0 < α b) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hlt; rw [Fin.lt_def] at hlt; dsimp [z0] at hlt; omega
  have hright_card :
      ((Finset.univ.erase z0).filter fun b => z0 < b ∧ α b < α z0).card = (α z0 : ℕ) := by
    have hbij : ((Finset.univ.erase z0).filter fun b => z0 < b ∧ α b < α z0).card =
        (Finset.range (α z0 : ℕ)).card := by
      refine Finset.card_bij (fun b _ => (α b : ℕ)) (fun b hb => ?_)
        (fun b₁ _ b₂ _ h => α.injective (Fin.ext h)) (fun y hy => ?_)
      · exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hb).2.2)
      · have hylt : y < (α z0 : ℕ) := Finset.mem_range.mp hy
        have hyn : y < n := hylt.trans (α z0).isLt
        let b : Fin n := α.symm ⟨y, hyn⟩
        have hαb : α b = ⟨y, hyn⟩ := Equiv.apply_symm_apply α _
        have hαlt : α b < α z0 := by rw [hαb, Fin.lt_def]; exact hylt
        have hne : b ≠ z0 := fun h => lt_irrefl _ (h ▸ hαlt)
        have hz0lt : z0 < b := by
          rw [Fin.lt_def]; have : (b : ℕ) ≠ 0 := fun h => hne (Fin.ext h); dsimp [z0]; omega
        refine ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hz0lt, hαlt⟩, ?_⟩
        rw [hαb]
    rw [hbij, Finset.card_range]
  rw [hleft_empty, Finset.card_empty, add_zero, hright_card]

/-- For every odd `n`, `gammaGroup n (n - 1)` equals the intersection of
`parityAlternatingGroup n` and `gammaGroup n n`. -/
theorem gammaGroup_sub_one_eq_inf_of_odd {n : ℕ} (hn : Odd n) :
    gammaGroup n (n - 1) = parityAlternatingGroup n ⊓ gammaGroup n n := by
  have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hn1 : 1 ≤ n := hn_pos
  have hmem_self : ∀ α : Equiv.Perm (Fin n),
      α ∈ gammaGroup n n ↔ Even (Finset.univ.inversions α).card := fun α => by
    rw [mem_gammaGroup_iff]
    exact ⟨fun h => h Finset.univ (by simp),
      fun h S hS => Finset.eq_univ_of_card S (by simpa using hS) ▸ h⟩
  ext α
  simp only [Subgroup.mem_inf]
  constructor
  · intro hα
    have hα_pap : α ∈ parityAlternatingGroup n := by
      have hmem : α ∈ (gammaGroup n (n - 1) : Set (Equiv.Perm (Fin n))) ∪ negGammaSubOne n :=
        Or.inl hα
      rwa [← parityAlternatingGroup_eq_union hn1] at hmem
    refine ⟨hα_pap, (hmem_self α).mpr ?_⟩
    have h0_even : (α ⟨0, hn_pos⟩ : ℕ) % 2 = 0 :=
      val_mod_two_eq_of_mem_parityAlternatingGroup_of_odd hn hα_pap ⟨0, hn_pos⟩
    have hev0 : Even ((Finset.univ.erase ⟨0, hn_pos⟩).inversions α).card :=
      (mem_gammaGroup_sub_one_iff hn1).mp hα ⟨0, hn_pos⟩
    rw [card_inversions_univ_eq_erase_zero_add hn_pos α, Nat.even_iff]
    rw [Nat.even_iff] at hev0
    omega
  · rintro ⟨hα_pap, hα_self⟩
    have h0_even : (α ⟨0, hn_pos⟩ : ℕ) % 2 = 0 :=
      val_mod_two_eq_of_mem_parityAlternatingGroup_of_odd hn hα_pap ⟨0, hn_pos⟩
    have hev_univ : Even (Finset.univ.inversions α).card := (hmem_self α).mp hα_self
    have hev0 : ((Finset.univ.erase ⟨0, hn_pos⟩).inversions α).card % 2 = 0 := by
      rw [card_inversions_univ_eq_erase_zero_add hn_pos α, Nat.even_iff] at hev_univ
      omega
    rw [mem_gammaGroup_sub_one_iff hn1]
    intro a
    have heq := card_inversions_erase_mod_two_eq_of_mem_pap hα_pap a ⟨0, hn_pos⟩
    rw [Nat.even_iff]; omega

/-- For every odd `n`, `gammaGroup n (n - 1)` is a subgroup of `gammaGroup n n`. -/
theorem gammaGroup_sub_one_le_self_of_odd {n : ℕ} (hn : Odd n) :
    gammaGroup n (n - 1) ≤ gammaGroup n n := by
  rw [gammaGroup_sub_one_eq_inf_of_odd hn]
  exact inf_le_right

end Papers.arxiv_2402_05777
