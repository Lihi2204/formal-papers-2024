module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin D. P. Zhou, Yongchun Zang, "On the
   enumeration of permutations avoiding chains of patterns", arXiv:2405.03268 (v1),
   https://arxiv.org/abs/2405.03268v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03268.Defs
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Rat.Floor

/-!
# Enumeration of Permutations Avoiding the Chain `(231, 1432 : 231)`

Complete formalization of Section 2 ("Avoiding the chain `(231, 1432 : 231)`") in Lean with
standard axioms, proving Archer and Geary's conjecture that for every `1 ≤ n`, the number of
permutations in `Equiv.Perm (Fin n)` avoiding `231` and `1432` whose square avoids `231` equals
`Nat.lucas (n + 1) - ⌈(n : ℚ) / 2⌉₊ - 1`.

For `3 ≤ n`, every permutation in `chain231And1432To231 n` satisfies one of three mutually
exclusive boundary conditions: it begins with the maximum entry `n - 1` (`P1Finset n`), ends with
`n - 1` (`P2Finset n`), or ends with the adjacent transposition `(n - 1)(n - 2)` (`P3Finset n`).
Combining Bóna and Smith's characterization of strongly `312`-avoiding permutations ending in the
minimum entry with inverse symmetry characterizes `P1Finset n` explicitly as the `⌈(n - 1) / 2⌉₊`
permutations `p1Perm n k _` for `⌈(n : ℚ) / 2⌉₊ ≤ k ≤ n - 1`, while direct-sum decompositions yield
bijections `P2Finset n ≃ chain231And1432To231 (n - 1)` and
`P3Finset n ≃ chain231And1432To231 (n - 2)`. Matching the resulting non-homogeneous Fibonacci
recurrence and initial conditions `f(1) = 1`, `f(2) = 2` against `Nat.lucas` yields the closed
formula.

## Main declarations

- `first_eq_max_or_last_eq_max_or_penult_last_of_mem_chain231`: boundary dichotomy on the position
  of the maximum entry for `π ∈ chain231And1432To231 n` (`3 ≤ n`).
- `P1Finset`, `P2Finset`, `P3Finset`, `chain231And1432To231_eq_union`,
  `card_chain231And1432To231_eq_sum_P`: disjoint three-block partition of
  `chain231And1432To231 n` for `3 ≤ n`.
- `bonaSmithPerm`, `bona_smith_stronglyAvoids_perm312_iff`, `bona_smith_one_counterexample`,
  `bona_smith_stronglyAvoids_perm312_iff_of_one_le`: Bóna and Smith's explicit characterization of
  strongly `312`-avoiding permutations ending in the minimum entry.
- `p1Perm`, `p1Perm_avoidsPattern_perm1432`, `mem_P1Finset_iff`, `P1Finset_eq`, `card_P1Finset`,
  `card_P1Finset_eq_ceil`: explicit parameterization and cardinality of `P1Finset n` (`3 ≤ n`).
- `mem_P2Finset_iff`, `p2Equiv`, `card_P2Finset`, `mem_P3Finset_iff`, `p3Equiv`, `card_P3Finset`:
  direct-sum characterizations, explicit bijections, and cardinalities of `P2Finset n` and
  `P3Finset n` (`3 ≤ n`).
- `card_chain231And1432To231_one`, `card_chain231And1432To231_two`,
  `card_chain231And1432To231_rec`, `ceil_half_add_one_le_lucas_succ`,
  `card_chain231And1432To231`, `intCast_card_chain231And1432To231`: initial values, recurrence,
  non-truncation guard, and the Lucas-number enumeration theorem (`1 ≤ n`).

## Source correspondence

Corresponds to Section 1 (, lines 153–156) and Section 2 (lines 183–425) of
`main.tex` (`arXiv:2405.03268v1`):
-  (lines 196–227):
  `first_eq_max_or_last_eq_max_or_penult_last_of_mem_chain231`.
- Partition into `\mathcal{P}_n^1, \mathcal{P}_n^2, \mathcal{P}_n^3` (lines 230–236, 408):
  `P1Finset`, `P2Finset`, `P3Finset`, `disjoint_P1Finset_P2Finset`, `disjoint_P1Finset_P3Finset`,
  `disjoint_P2Finset_P3Finset`, `chain231And1432To231_eq_union`,
  `card_chain231And1432To231_eq_sum_P`.
-  (lines 241–248, citing Bóna–Smith Theorem 3.1): `bonaSmithPerm`,
  `bona_smith_stronglyAvoids_perm312_iff`, `bona_smith_one_counterexample`,
  `bona_smith_stronglyAvoids_perm312_iff_of_one_le`.
-  (lines 250–280, 411): `p1Perm`, `p1Perm_avoidsPattern_perm1432`,
  `mem_P1Finset_iff`, `P1Finset_eq`, `card_P1Finset`, `card_P1Finset_eq_ceil`.
-  (lines 316–343, 412): `mem_P2Finset_iff`, `p2Equiv`, `card_P2Finset`.
-  (lines 345–375, 412): `mem_P3Finset_iff`, `p3Equiv`, `card_P3Finset`.
- Proof of  (lines 153–156, 405–424): `card_chain231And1432To231_one`,
  `card_chain231And1432To231_two`, `card_chain231And1432To231_rec`,
  `ceil_half_add_one_le_lucas_succ`, `card_chain231And1432To231`,
  `intCast_card_chain231And1432To231`.

## Formalization Notes

-  (`arXiv:2405.03268v1`, Section 2, lines 241–248): when restating Theorem
  3.1 of Bóna and Smith (2019),  omits Bóna and Smith's standing hypothesis
  `2 ≤ n`. At `n = 1`, the unique permutation `1` ends in `1` and strongly avoids `312`, while the
  index range `⌈1 / 2⌉ ≤ k ≤ 1 - 1` (`1 ≤ k ≤ 0`) is empty (`bona_smith_one_counterexample`). We
  prove the exact `2 ≤ n` equivalence in `bona_smith_stronglyAvoids_perm312_iff` and the uniform
  `1 ≤ n` extension in `bona_smith_stronglyAvoids_perm312_iff_of_one_le`. Within
  `arXiv:2405.03268v1`,  is applied solely in the proof of ,
  which explicitly assumes `3 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2405_03268

/-! ### 1. Ceiling, Lucas, and interval-bijection preliminaries -/

section Preliminaries

private lemma nat_ceil_half (m : ℕ) : ⌈(m : ℚ) / 2⌉₊ = (m + 1) / 2 := by
  let c := (m + 1) / 2
  have hle : ⌈(m : ℚ) / 2⌉₊ ≤ c := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have hm : m ≤ c * 2 := by omega
    exact_mod_cast hm
  rcases Nat.eq_zero_or_pos c with hc0 | hcp
  · omega
  · have hgt : c - 1 < ⌈(m : ℚ) / 2⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
      have hm : (c - 1) * 2 < m := by omega
      exact_mod_cast hm
    omega

private lemma int_ceil_half (m : ℕ) : ⌈(m : ℚ) / 2⌉ = (((m + 1) / 2 : ℕ) : ℤ) := by
  let c := (m + 1) / 2
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have h1 : (2 : ℤ) * (c : ℤ) - 2 < (m : ℤ) := by omega
    have h2 : (((c : ℤ) : ℚ) - 1) * 2 = ((2 * (c : ℤ) - 2 : ℤ) : ℚ) := by push_cast; ring
    rw [h2]
    exact_mod_cast h1
  · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have hm : m ≤ c * 2 := by omega
    exact_mod_cast hm

private lemma add_one_le_lucas_succ (n : ℕ) : n + 1 ≤ Nat.lucas (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Nat.lucas_two]; omega
  | more m ih0 ih1 =>
    have hL : Nat.lucas (m + 2 + 1) = Nat.lucas (m + 1) + Nat.lucas (m + 1 + 1) :=
      Nat.lucas_add_two (m + 1)
    change m + 2 + 1 ≤ Nat.lucas (m + 2 + 1)
    omega

/-- Non-truncation guard for the Lucas formula: `⌈(n : ℚ) / 2⌉₊ + 1 ≤ Nat.lucas (n + 1)` for every
`1 ≤ n`. -/
theorem ceil_half_add_one_le_lucas_succ {n : ℕ} (hn : 1 ≤ n) :
    ⌈(n : ℚ) / 2⌉₊ + 1 ≤ Nat.lucas (n + 1) := by
  have h1 := nat_ceil_half n
  have h2 := add_one_le_lucas_succ n
  omega

private lemma card_le_of_mapsTo {n : ℕ} (π : Equiv.Perm (Fin n)) {S T : Finset (Fin n)}
    (h : ∀ x ∈ S, π x ∈ T) : S.card ≤ T.card := by
  rw [← Finset.card_image_of_injective S π.injective]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr h)

private lemma val_eq_of_strictMono_interval {n a b c : ℕ} (π : Equiv.Perm (Fin n))
    (hab : a ≤ b) (hb : b ≤ n)
    (hbnd : ∀ x : Fin n, a ≤ x.val → x.val < b → c ≤ (π x).val ∧ (π x).val < c + (b - a))
    (hmono : ∀ x y : Fin n, a ≤ x.val → x < y → y.val < b → π x < π y) :
    ∀ x : Fin n, a ≤ x.val → x.val < b → (π x).val = c + (x.val - a) := by
  have hlow : ∀ d : ℕ, (hd : a + d < b) → c + d ≤ (π ⟨a + d, by omega⟩).val := by
    intro d
    induction d with
    | zero => intro hd; simpa using (hbnd ⟨a, by omega⟩ (by simp) hd).1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : (π ⟨a + d, by omega⟩).val < (π ⟨a + (d + 1), by omega⟩).val :=
        hmono ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega)) hd
      omega
  have hhigh : ∀ d : ℕ, (hd : d < b - a) →
      (π ⟨b - 1 - d, by omega⟩).val ≤ c + (b - a - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have h := (hbnd ⟨b - 1 - 0, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
      omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : (π ⟨b - 1 - (d + 1), by omega⟩).val < (π ⟨b - 1 - d, by omega⟩).val :=
        hmono ⟨b - 1 - (d + 1), by omega⟩ ⟨b - 1 - d, by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
      omega
  intro x hax hxb
  have h1 := hlow (x.val - a) (by omega)
  have h2 := hhigh (b - 1 - x.val) (by omega)
  have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  have hx2 : (⟨b - 1 - (b - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  rw [hx1] at h1
  rw [hx2] at h2
  omega

private lemma val_eq_of_strictAnti_interval {n a b c : ℕ} (π : Equiv.Perm (Fin n))
    (hab : a ≤ b) (hb : b ≤ n)
    (hbnd : ∀ x : Fin n, a ≤ x.val → x.val < b → c ≤ (π x).val ∧ (π x).val < c + (b - a))
    (hanti : ∀ x y : Fin n, a ≤ x.val → x < y → y.val < b → π y < π x) :
    ∀ x : Fin n, a ≤ x.val → x.val < b → (π x).val = c + (b - 1 - x.val) := by
  have hhigh : ∀ d : ℕ, (hd : a + d < b) →
      (π ⟨a + d, by omega⟩).val ≤ c + (b - a - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have h := (hbnd ⟨a + 0, by omega⟩ (by dsimp; omega) hd).2
      omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : (π ⟨a + (d + 1), by omega⟩).val < (π ⟨a + d, by omega⟩).val :=
        hanti ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega)) hd
      omega
  have hlow : ∀ d : ℕ, (hd : d < b - a) → c + d ≤ (π ⟨b - 1 - d, by omega⟩).val := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using (hbnd ⟨b - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : (π ⟨b - 1 - d, by omega⟩).val < (π ⟨b - 1 - (d + 1), by omega⟩).val :=
        hanti ⟨b - 1 - (d + 1), by omega⟩ ⟨b - 1 - d, by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
      omega
  intro x hax hxb
  have h1 := hhigh (x.val - a) (by omega)
  have h2 := hlow (b - 1 - x.val) (by omega)
  have hx1 : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  have hx2 : (⟨b - 1 - (b - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  rw [hx1] at h1
  rw [hx2] at h2
  omega

end Preliminaries

/-! ### 2. Boundary-entry dichotomy and three-block partition -/

section Partition

/-- Every permutation `π ∈ chain231And1432To231 n` of length `3 ≤ n` either starts with the maximum
entry `n - 1`, ends with `n - 1`, or ends with the adjacent swap `(n - 1)(n - 2)`. -/
theorem first_eq_max_or_last_eq_max_or_penult_last_of_mem_chain231 {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ chain231And1432To231 n) :
    π ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ ∨
      π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∨
      (π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧ π ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩) := by
  obtain ⟨h231, h1432, hsq231⟩ := mem_chain231And1432To231.mp hπ
  rw [Equiv.Perm.avoidsPattern_perm231_iff] at h231 hsq231
  rw [Equiv.Perm.avoidsPattern_perm1432_iff] at h1432
  let k : Fin n := π.symm ⟨n - 1, by omega⟩
  have hk : π k = ⟨n - 1, by omega⟩ := π.apply_symm_apply _
  by_cases hk0 : k.val = 0
  · exact Or.inl ((congrArg π (Fin.ext hk0.symm)).trans hk)
  by_cases hkn1 : k.val = n - 1
  · exact Or.inr (Or.inl ((congrArg π (Fin.ext hkn1.symm)).trans hk))
  have hk_ge1 : 1 ≤ k.val := by omega
  have hk_le : k.val ≤ n - 2 := by have := k.isLt; omega
  have hlt_max : ∀ x : Fin n, x ≠ k → π x < π k := fun x hx ↦ by
    have hne : (π x).val ≠ (π k).val := fun hv ↦ hx (π.injective (Fin.ext hv))
    rw [hk] at hne ⊢
    rw [Fin.lt_def]
    have := (π x).isLt
    dsimp at hne ⊢
    omega
  have hsep : ∀ a b : Fin n, a < k → k < b → π a < π b := fun a b hak hkb ↦ by
    by_contra hnot
    have hba : π b < π a := lt_of_le_of_ne (not_lt.mp hnot)
      (fun heq ↦ (hak.trans hkb).ne (π.injective heq.symm))
    exact h231 a k b hak hkb ⟨hba, hlt_max a hak.ne⟩
  have hlow : ∀ a : Fin n, a < k → (π a).val < k.val := fun a hak ↦ by
    have hcard := card_le_of_mapsTo π (S := Finset.Ici k) (T := Finset.Ioi (π a)) fun x hx ↦ by
      rw [Finset.mem_Ioi]
      rcases lt_or_eq_of_le (Finset.mem_Ici.mp hx) with hkx | rfl
      · exact hsep a x hak hkx
      · exact hlt_max a hak.ne
    rw [Fin.card_Ici, Fin.card_Ioi] at hcard
    have := (π a).isLt
    omega
  have hhigh : ∀ b : Fin n, k < b → k.val ≤ (π b).val ∧ (π b).val < n - 1 := fun b hkb ↦ by
    have hcard := card_le_of_mapsTo π (S := Finset.Iio k) (T := Finset.Iio (π b)) fun a ha ↦
      Finset.mem_Iio.mpr (hsep a b (Finset.mem_Iio.mp ha) hkb)
    rw [Fin.card_Iio, Fin.card_Iio] at hcard
    have hlt := hlt_max b hkb.ne'
    rw [Fin.lt_def, hk] at hlt
    exact ⟨hcard, hlt⟩
  by_cases hkn2 : k.val = n - 2
  · right; right
    have hk_eq : (⟨n - 2, by omega⟩ : Fin n) = k := Fin.ext hkn2.symm
    have hb := hhigh ⟨n - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    exact ⟨(congrArg π hk_eq).trans hk, Fin.ext (by dsimp; omega)⟩
  · exfalso
    have hk_le3 : k.val ≤ n - 3 := by omega
    have hmono : ∀ i j : Fin n, k.val + 1 ≤ i.val → i < j → j.val < n → π i < π j := by
      intro i j hi hij _
      by_contra hnot
      have hji : π j < π i :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hij.ne (π.injective heq.symm))
      let z0 : Fin n := ⟨0, by omega⟩
      have hz0k : z0 < k := Fin.lt_def.mpr (by dsimp [z0]; omega)
      have hki : k < i := Fin.lt_def.mpr (by omega)
      have hz0j : π z0 < π j :=
        Fin.lt_def.mpr (lt_of_lt_of_le (hlow z0 hz0k) (hhigh j (hki.trans hij)).1)
      exact h1432 z0 k i j hz0k hki hij ⟨hz0j, hji, hlt_max i hki.ne'⟩
    have hval := val_eq_of_strictMono_interval (a := k.val + 1) (b := n) (c := k.val) π
      (by omega) le_rfl
      (fun x hx _ ↦ by
        have hx' := hhigh x (Fin.lt_def.mpr (by omega))
        exact ⟨hx'.1, by omega⟩)
      hmono
    let k1 : Fin n := ⟨k.val + 1, by omega⟩
    let last2 : Fin n := ⟨n - 2, by omega⟩
    let last1 : Fin n := ⟨n - 1, by omega⟩
    have hpk1 : π k1 = k :=
      Fin.ext (by rw [hval k1 (by dsimp [k1]; omega) k1.isLt]; dsimp [k1]; omega)
    have hplast2 : π last2 = ⟨n - 3, by omega⟩ :=
      Fin.ext (by rw [hval last2 (by dsimp [last2]; omega) last2.isLt]; dsimp [last2]; omega)
    have hplast1 : π last1 = last2 :=
      Fin.ext (by rw [hval last1 (by dsimp [last1]; omega) last1.isLt]; dsimp [last1, last2]; omega)
    have hsq_k : (π ^ 2) k = last2 := by
      rw [sq, Equiv.Perm.mul_apply, hk]; exact hplast1
    have hsq_k1 : (π ^ 2) k1 = ⟨n - 1, by omega⟩ := by
      rw [sq, Equiv.Perm.mul_apply, hpk1, hk]
    have hsq_last1 : (π ^ 2) last1 = ⟨n - 3, by omega⟩ := by
      rw [sq, Equiv.Perm.mul_apply, hplast1, hplast2]
    exact hsq231 k k1 last1 (Fin.lt_def.mpr (by dsimp [k1]; omega))
      (Fin.lt_def.mpr (by dsimp [k1, last1]; omega))
      ⟨by rw [hsq_last1, hsq_k]; exact Fin.lt_def.mpr (by dsimp [last2]; omega),
       by rw [hsq_k, hsq_k1]; exact Fin.lt_def.mpr (by dsimp [last2]; omega)⟩

/-- The subset `P_n^1` of `chain231And1432To231 n` consisting of permutations beginning with the
maximum entry `n - 1` (`1 ≤ n`). -/
def P1Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (chain231And1432To231 n).filter fun π ↦ ∃ hn : 1 ≤ n, π ⟨0, by omega⟩ = ⟨n - 1, by omega⟩

theorem P1Finset_def (n : ℕ) :
    P1Finset n = (chain231And1432To231 n).filter
      fun π ↦ ∃ hn : 1 ≤ n, π ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := rfl

@[simp, grind =] theorem mem_P1Finset {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ P1Finset n ↔ π ∈ chain231And1432To231 n ∧ π ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  simp [P1Finset_def, hn]

/-- The subset `P_n^2` of `chain231And1432To231 n` consisting of permutations ending with the
maximum entry `n - 1` (`1 ≤ n`). -/
def P2Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (chain231And1432To231 n).filter fun π ↦ ∃ hn : 1 ≤ n, π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩

theorem P2Finset_def (n : ℕ) :
    P2Finset n = (chain231And1432To231 n).filter
      fun π ↦ ∃ hn : 1 ≤ n, π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := rfl

@[simp, grind =] theorem mem_P2Finset {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ P2Finset n ↔ π ∈ chain231And1432To231 n ∧ π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  simp [P2Finset_def, hn]

/-- The subset `P_n^3` of `chain231And1432To231 n` consisting of permutations whose last two
entries are `n - 1` followed by `n - 2` (`2 ≤ n`). -/
def P3Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (chain231And1432To231 n).filter fun π ↦
    ∃ hn : 2 ≤ n, π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧ π ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩

theorem P3Finset_def (n : ℕ) :
    P3Finset n = (chain231And1432To231 n).filter fun π ↦
      ∃ hn : 2 ≤ n, π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        π ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := rfl

@[simp, grind =] theorem mem_P3Finset {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ P3Finset n ↔
      π ∈ chain231And1432To231 n ∧
        π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧ π ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
  simp [P3Finset_def, hn]

/-- `P1Finset n` is contained in `chain231And1432To231 n`. -/
theorem P1Finset_subset (n : ℕ) : P1Finset n ⊆ chain231And1432To231 n :=
  Finset.filter_subset _ _

/-- `P2Finset n` is contained in `chain231And1432To231 n`. -/
theorem P2Finset_subset (n : ℕ) : P2Finset n ⊆ chain231And1432To231 n :=
  Finset.filter_subset _ _

/-- `P3Finset n` is contained in `chain231And1432To231 n`. -/
theorem P3Finset_subset (n : ℕ) : P3Finset n ⊆ chain231And1432To231 n :=
  Finset.filter_subset _ _

/-- `P1Finset n` and `P2Finset n` are disjoint for `2 ≤ n`. -/
theorem disjoint_P1Finset_P2Finset {n : ℕ} (hn : 2 ≤ n) : Disjoint (P1Finset n) (P2Finset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  have eq1 := (mem_P1Finset (by omega) |>.mp h1).2
  have eq2 := (mem_P2Finset (by omega) |>.mp h2).2
  have hidx := congrArg Fin.val (π.injective (eq1.trans eq2.symm))
  dsimp at hidx
  omega

/-- `P1Finset n` and `P3Finset n` are disjoint for `3 ≤ n`. -/
theorem disjoint_P1Finset_P3Finset {n : ℕ} (hn : 3 ≤ n) : Disjoint (P1Finset n) (P3Finset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h3
  have eq1 := (mem_P1Finset (by omega) |>.mp h1).2
  have eq3 := (mem_P3Finset (by omega) |>.mp h3).2.1
  have hidx := congrArg Fin.val (π.injective (eq1.trans eq3.symm))
  dsimp at hidx
  omega

/-- `P2Finset n` and `P3Finset n` are disjoint for `2 ≤ n`. -/
theorem disjoint_P2Finset_P3Finset {n : ℕ} (hn : 2 ≤ n) : Disjoint (P2Finset n) (P3Finset n) := by
  rw [Finset.disjoint_left]
  intro π h2 h3
  have eq2 := (mem_P2Finset (by omega) |>.mp h2).2
  have eq3 := (mem_P3Finset hn |>.mp h3).2.2
  have hval := congrArg Fin.val (eq2.symm.trans eq3)
  dsimp at hval
  omega

/-- For `3 ≤ n`, `chain231And1432To231 n` is the union of `P1Finset n`, `P2Finset n`, and
`P3Finset n`. -/
theorem chain231And1432To231_eq_union {n : ℕ} (hn : 3 ≤ n) :
    chain231And1432To231 n = P1Finset n ∪ P2Finset n ∪ P3Finset n := by
  ext π
  rw [Finset.mem_union, Finset.mem_union, mem_P1Finset (by omega), mem_P2Finset (by omega),
    mem_P3Finset (by omega)]
  refine ⟨fun hπ ↦ ?_, ?_⟩
  · rcases first_eq_max_or_last_eq_max_or_penult_last_of_mem_chain231 hn hπ with
      h1 | h2 | ⟨h3a, h3b⟩
    · exact Or.inl (Or.inl ⟨hπ, h1⟩)
    · exact Or.inl (Or.inr ⟨hπ, h2⟩)
    · exact Or.inr ⟨hπ, h3a, h3b⟩
  · rintro ((⟨hπ, _⟩ | ⟨hπ, _⟩) | ⟨hπ, _⟩) <;> exact hπ

/-- For `3 ≤ n`, `(chain231And1432To231 n).card` decomposes as the sum of the cardinalities of
`P1Finset n`, `P2Finset n`, and `P3Finset n`. -/
theorem card_chain231And1432To231_eq_sum_P {n : ℕ} (hn : 3 ≤ n) :
    (chain231And1432To231 n).card =
      (P1Finset n).card + (P2Finset n).card + (P3Finset n).card := by
  have hd12 := disjoint_P1Finset_P2Finset (by omega : 2 ≤ n)
  have hd123 : Disjoint (P1Finset n ∪ P2Finset n) (P3Finset n) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_P1Finset_P3Finset hn, disjoint_P2Finset_P3Finset (by omega)⟩
  rw [chain231And1432To231_eq_union hn, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]

end Partition

/-! ### 3. Bóna–Smith characterization of strongly `312`-avoiding permutations ending in `1` -/

section BonaSmith

/-- The unimodal Bóna–Smith permutation `(k + 1)(k + 2) ⋯ n k(k - 1) ⋯ 1` in 0-based `Fin n`
(`k ≤ n`), sending `i < n - k` to `k + i` and `i ≥ n - k` to `n - 1 - i`. -/
def bonaSmithPerm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val < n - k then k + i.val else n - 1 - i.val, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val < k then n - 1 - j.val else j.val - k, by split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only; split_ifs <;> omega
  right_inv j := by ext; dsimp only; split_ifs <;> omega

theorem bonaSmithPerm_def (n k : ℕ) (hk : k ≤ n) :
    bonaSmithPerm n k hk =
      { toFun := fun i ↦ ⟨if i.val < n - k then k + i.val else n - 1 - i.val,
          by split_ifs <;> omega⟩
        invFun := fun j ↦ ⟨if j.val < k then n - 1 - j.val else j.val - k,
          by split_ifs <;> omega⟩
        left_inv := fun i ↦ by ext; dsimp only; split_ifs <;> omega
        right_inv := fun j ↦ by ext; dsimp only; split_ifs <;> omega } := rfl

@[simp, grind =] theorem val_bonaSmithPerm (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    (bonaSmithPerm n k hk i).val = if i.val < n - k then k + i.val else n - 1 - i.val := rfl

@[simp, grind =] theorem val_bonaSmithPerm_symm (n k : ℕ) (hk : k ≤ n) (j : Fin n) :
    ((bonaSmithPerm n k hk).symm j).val = if j.val < k then n - 1 - j.val else j.val - k := rfl

/-- When `1 ≤ k`, `bonaSmithPerm n k hk` sends the final index `n - 1` to `0` (`1` in 1-based
indexing). -/
theorem bonaSmithPerm_last {n k : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k) :
    bonaSmithPerm n k hk ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  rw [val_bonaSmithPerm]
  dsimp only
  split_ifs <;> omega

/-- Every `bonaSmithPerm n k hk` avoids `312`. -/
theorem bonaSmithPerm_avoidsPattern_perm312 (n k : ℕ) (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern PatternPerm.perm312 := by
  rw [Equiv.Perm.avoidsPattern_perm312_iff]
  intro a b c hab hbc ⟨hbc_val, hca_val⟩
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  rw [Fin.lt_def, val_bonaSmithPerm, val_bonaSmithPerm] at hbc_val hca_val
  split_ifs at hbc_val hca_val <;> omega

/-- Pointwise value formula for `(bonaSmithPerm n k hk) ^ 2` when `⌈(n : ℚ) / 2⌉₊ ≤ k`. -/
theorem val_bonaSmithPerm_sq {n k : ℕ} (hk : k ≤ n) (hceil : ⌈(n : ℚ) / 2⌉₊ ≤ k) (i : Fin n) :
    (((bonaSmithPerm n k hk) ^ 2) i).val =
      if i.val < n - k then n - k - 1 - i.val
      else if i.val < k then i.val
      else k + (n - 1 - i.val) := by
  have hrk : n - k ≤ k := by have := nat_ceil_half n; omega
  rw [sq, Equiv.Perm.mul_apply, val_bonaSmithPerm, val_bonaSmithPerm]
  split_ifs <;> omega

/-- For `⌈(n : ℚ) / 2⌉₊ ≤ k`, `bonaSmithPerm n k hk` strongly avoids `312`. -/
theorem bonaSmithPerm_stronglyAvoids_perm312 {n k : ℕ} (hk : k ≤ n)
    (hceil : ⌈(n : ℚ) / 2⌉₊ ≤ k) :
    StronglyAvoids (bonaSmithPerm n k hk) PatternPerm.perm312 := by
  rw [stronglyAvoids_iff]
  refine ⟨bonaSmithPerm_avoidsPattern_perm312 n k hk, ?_⟩
  rw [Equiv.Perm.avoidsPattern_perm312_iff]
  intro a b c hab hbc ⟨hbc_val, hca_val⟩
  have hrk : n - k ≤ k := by have := nat_ceil_half n; omega
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rw [Fin.lt_def, val_bonaSmithPerm_sq hk hceil, val_bonaSmithPerm_sq hk hceil] at hbc_val hca_val
  split_ifs at hbc_val hca_val <;> omega

private lemma bona_smith_split_of_stronglyAvoids_perm312 {n : ℕ} (hn : 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩)
    (hstrong : StronglyAvoids π PatternPerm.perm312) {m : Fin n}
    (hm : π m = ⟨n - 1, by omega⟩) :
    m.val < n - 1 ∧
      (∀ x : Fin n, x ≠ m → π x < π m) ∧
      (∀ i j : Fin n, m ≤ i → i < j → π j < π i) ∧
      (∀ x y : Fin n, x < m → m < y → (π ^ 2) x < (π ^ 2) y) ∧
      (∀ x : Fin n, x < m → m < π x) ∧
      m.val + 1 ≤ n - 1 - m.val ∧
      ⌈(n : ℚ) / 2⌉₊ ≤ n - 1 - m.val := by
  obtain ⟨h312, hsq312⟩ := (stronglyAvoids_iff _ _).mp hstrong
  rw [Equiv.Perm.avoidsPattern_perm312_iff] at h312 hsq312
  have hm_lt : m.val < n - 1 := by
    have hne : m ≠ ⟨n - 1, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val ((congrArg π heq).symm.trans hm)
      rw [hlast] at hv; dsimp at hv; omega
    have := m.isLt
    exact lt_of_le_of_ne (by omega) (fun hv ↦ hne (Fin.ext hv))
  have hlt_m : ∀ x : Fin n, x ≠ m → π x < π m := fun x hx ↦ by
    have hne : (π x).val ≠ (π m).val := fun hv ↦ hx (π.injective (Fin.ext hv))
    rw [hm] at hne ⊢; rw [Fin.lt_def]; have := (π x).isLt; dsimp at hne ⊢; omega
  have hanti_ge : ∀ i j : Fin n, m ≤ i → i < j → π j < π i := fun i j hmi hij ↦ by
    rcases eq_or_lt_of_le hmi with rfl | hmi'
    · exact hlt_m j hij.ne'
    · by_contra hnot
      have hij_val : π i < π j :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hij.ne (π.injective heq))
      exact h312 m i j hmi' hij ⟨hij_val, hlt_m j (hmi'.trans hij).ne'⟩
  have hsq_m : (π ^ 2) m = ⟨0, by omega⟩ := by rw [sq, Equiv.Perm.mul_apply, hm, hlast]
  have hsq_sep : ∀ x y : Fin n, x < m → m < y → (π ^ 2) x < (π ^ 2) y := fun x y hxm hmy ↦ by
    by_contra hnot
    have hyx : (π ^ 2) y < (π ^ 2) x :=
      lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ (hxm.trans hmy).ne ((π ^ 2).injective heq.symm))
    have h0y : (π ^ 2) m < (π ^ 2) y := by
      have hne : ((π ^ 2) y).val ≠ ((π ^ 2) m).val :=
        fun hv ↦ hmy.ne' ((π ^ 2).injective (Fin.ext hv))
      rw [hsq_m] at hne ⊢; rw [Fin.lt_def]; dsimp at hne ⊢; omega
    exact hsq312 x m y hxm hmy ⟨h0y, hyx⟩
  have hsq_le : ∀ x : Fin n, x < m → ((π ^ 2) x).val ≤ m.val := fun x hxm ↦ by
    have hcard := card_le_of_mapsTo (π ^ 2) (S := Finset.Ioi m) (T := Finset.Ioi ((π ^ 2) x))
      fun y hy ↦ Finset.mem_Ioi.mpr (hsq_sep x y hxm (Finset.mem_Ioi.mp hy))
    rw [Fin.card_Ioi, Fin.card_Ioi] at hcard
    have := ((π ^ 2) x).isLt; omega
  have hne_m_of_lt : ∀ x : Fin n, x < m → π x ≠ m := fun x hxm hpx ↦ by
    have h := hsq_le x hxm
    rw [sq, Equiv.Perm.mul_apply, hpx, hm] at h; dsimp at h; omega
  let y0 : Fin n := π.symm m
  have hy0 : π y0 = m := π.apply_symm_apply m
  have hmy0 : m < y0 := by
    rcases lt_trichotomy y0 m with hlt | heq | hgt
    · exact (hne_m_of_lt y0 hlt hy0).elim
    · have hv := congrArg Fin.val ((congrArg π heq).trans hm)
      rw [hy0] at hv; dsimp at hv; omega
    · exact hgt
  let S : Finset (Fin n) := Finset.univ.filter fun x ↦ x < m ∧ π x < m
  have hS_maps : ∀ x ∈ S, π x ∈ S := fun x hx ↦ by
    obtain ⟨_, hxm, hpxm⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpxm, ?_⟩
    have hle : (π (π x)).val ≤ m.val := by
      simpa only [sq, Equiv.Perm.mul_apply] using hsq_le x hxm
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle fun hv ↦ hne_m_of_lt (π x) hpxm (Fin.ext hv))
  have hS_eq : S.image π = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hS_maps)
      (by rw [Finset.card_image_of_injective S π.injective])
  have hz_not_mem : (⟨0, by omega⟩ : Fin n) ∉ S := fun hz ↦ by
    rw [← hS_eq, Finset.mem_image] at hz
    obtain ⟨x, hx, hpx⟩ := hz
    have hxeq : x = ⟨n - 1, by omega⟩ := π.injective (hpx.trans hlast.symm)
    have hxm := (Finset.mem_filter.mp hx).2.1
    rw [hxeq, Fin.lt_def] at hxm; dsimp at hxm; omega
  have hgt_m : ∀ x : Fin n, x < m → m < π x := fun x hxm ↦ by
    by_contra hnot
    have hpxm : π x < m := lt_of_le_of_ne (not_lt.mp hnot) (hne_m_of_lt x hxm)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm, hpxm⟩
    let z0 : Fin n := ⟨0, by omega⟩
    have hz0x : z0 < x := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ by
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext hv
      rw [hx0] at hxS; exact hz_not_mem hxS)
    have hz0m : z0 < m := hz0x.trans hxm
    have hpz0 : m < π z0 := by
      by_contra hnot0
      have hp0m : π z0 < m := lt_of_le_of_ne (not_lt.mp hnot0) (hne_m_of_lt z0 hz0m)
      exact hz_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0m, hp0m⟩)
    exact h312 z0 x y0 hz0x (hxm.trans hmy0) ⟨hy0.symm ▸ hpxm, hy0.symm ▸ hpz0⟩
  have hm_le_k : m.val + 1 ≤ n - 1 - m.val := by
    have hcard := card_le_of_mapsTo π (S := Finset.Iic m) (T := Finset.Ioi m) fun x hx ↦ by
      rw [Finset.mem_Ioi]
      rcases eq_or_lt_of_le (Finset.mem_Iic.mp hx) with rfl | hxm
      · rw [Fin.lt_def, hm]; exact hm_lt
      · exact hgt_m x hxm
    rw [Fin.card_Iic, Fin.card_Ioi] at hcard; exact hcard
  have hk_ceil : ⌈(n : ℚ) / 2⌉₊ ≤ n - 1 - m.val := by have := nat_ceil_half n; omega
  exact ⟨hm_lt, hlt_m, hanti_ge, hsq_sep, hgt_m, hm_le_k, hk_ceil⟩

/-- **Bóna–Smith characterization (`2 ≤ n`).** A permutation `π : Equiv.Perm (Fin n)` of length
`2 ≤ n` ending in `0` (`1` in 1-based notation) strongly avoids `312` if and only if
`π = bonaSmithPerm n k _` for some `k` with `⌈(n : ℚ) / 2⌉₊ ≤ k ≤ n - 1`. -/
theorem bona_smith_stronglyAvoids_perm312_iff {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) :
    StronglyAvoids π PatternPerm.perm312 ↔
      ∃ (k : ℕ) (hk : ⌈(n : ℚ) / 2⌉₊ ≤ k ∧ k ≤ n - 1), π = bonaSmithPerm n k (by omega) := by
  refine ⟨fun hstrong ↦ ?_, ?_⟩
  · obtain ⟨_, hsq312⟩ := (stronglyAvoids_iff _ _).mp hstrong
    rw [Equiv.Perm.avoidsPattern_perm312_iff] at hsq312
    let m : Fin n := π.symm ⟨n - 1, by omega⟩
    have hm : π m = ⟨n - 1, by omega⟩ := π.apply_symm_apply _
    obtain ⟨hm_lt, hlt_m, hanti_ge, hsq_sep, hgt_m, hm_le_k, hk_ceil⟩ :=
      bona_smith_split_of_stronglyAvoids_perm312 hn hlast hstrong hm
    let k : ℕ := n - 1 - m.val
    have hk_le : k ≤ n - 1 := by omega
    have hsep : ∀ a b : Fin n, a < m → m < b → π b < π a := fun a b ham hmb ↦ by
      by_contra hnot
      have hab_val : π a < π b :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ (ham.trans hmb).ne (π.injective heq))
      have hsq_ba : (π ^ 2) b < (π ^ 2) a := by
        simpa only [sq, Equiv.Perm.mul_apply] using
          hanti_ge (π a) (π b) (le_of_lt (hgt_m a ham)) hab_val
      exact not_lt.mpr (le_of_lt hsq_ba) (hsq_sep a b ham hmb)
    have hval_upper : ∀ x : Fin n, m.val + 1 ≤ x.val → x.val < n → (π x).val = n - 1 - x.val := by
      have h := val_eq_of_strictAnti_interval (a := m.val + 1) (b := n) (c := 0) π
        (by omega) le_rfl
        (fun b hb _ ↦ by
          have hmb : m < b := Fin.lt_def.mpr (by omega)
          have hcard := card_le_of_mapsTo π (S := Finset.Iic m) (T := Finset.Ioi (π b))
            fun a ha ↦ by
              rw [Finset.mem_Ioi]
              rcases eq_or_lt_of_le (Finset.mem_Iic.mp ha) with rfl | ham
              · exact hlt_m b hmb.ne'
              · exact hsep a b ham hmb
          rw [Fin.card_Iic, Fin.card_Ioi] at hcard
          have := (π b).isLt; exact ⟨Nat.zero_le _, by omega⟩)
        (fun x y hx hxy _ ↦ hanti_ge x y (Fin.le_iff_val_le_val.mpr (by omega)) hxy)
      intro x hx hxn; have hx' := h x hx hxn; omega
    have hmono_le : ∀ i j : Fin n, i < j → j.val < m.val + 1 → π i < π j := by
      intro i j hij hj
      rcases eq_or_lt_of_le (by omega : j.val ≤ m.val) with hjm | hjm
      · rw [Fin.ext hjm]; exact hlt_m i (Fin.ext hjm ▸ hij.ne)
      · by_contra hnot
        have hji : π j < π i :=
          lt_of_le_of_ne (not_lt.mp hnot) (fun heq ↦ hij.ne (π.injective heq.symm))
        have hij' : i.val < j.val := hij
        let a : Fin n := ⟨n - 1 - m.val, by omega⟩
        let b : Fin n := ⟨n - 1 - j.val, by omega⟩
        let c : Fin n := ⟨n - 1 - i.val, by omega⟩
        have hpa : π a = m :=
          Fin.ext (by rw [hval_upper a (by dsimp [a]; omega) a.isLt]; dsimp [a]; omega)
        have hpb : π b = j :=
          Fin.ext (by rw [hval_upper b (by dsimp [b]; omega) b.isLt]; dsimp [b]; omega)
        have hpc : π c = i :=
          Fin.ext (by rw [hval_upper c (by dsimp [c]; omega) c.isLt]; dsimp [c]; omega)
        have hsqa : (π ^ 2) a = π m := by rw [sq, Equiv.Perm.mul_apply, hpa]
        have hsqb : (π ^ 2) b = π j := by rw [sq, Equiv.Perm.mul_apply, hpb]
        have hsqc : (π ^ 2) c = π i := by rw [sq, Equiv.Perm.mul_apply, hpc]
        exact hsq312 a b c (Fin.lt_def.mpr (by dsimp [a, b]; omega))
          (Fin.lt_def.mpr (by dsimp [b, c]; omega))
          ⟨by rw [hsqb, hsqc]; exact hji,
           by rw [hsqc, hsqa]; exact hlt_m i (hij.trans (Fin.lt_def.mpr hjm)).ne⟩
    have hval_lower : ∀ x : Fin n, x.val < m.val + 1 → (π x).val = k + x.val := by
      have h := val_eq_of_strictMono_interval (a := 0) (b := m.val + 1) (c := k) π
        (Nat.zero_le _) (by omega)
        (fun a _ ha ↦ by
          have ha_lt : (π a).val < n := (π a).isLt
          rcases eq_or_lt_of_le (by omega : a.val ≤ m.val) with ham | ham
          · rw [Fin.ext ham, hm]; dsimp; omega
          · have hcard := card_le_of_mapsTo π (S := Finset.Ioi m) (T := Finset.Iio (π a))
              fun b hb ↦ Finset.mem_Iio.mpr (hsep a b ham (Finset.mem_Ioi.mp hb))
            rw [Fin.card_Ioi, Fin.card_Iio] at hcard
            exact ⟨hcard, by omega⟩)
        (fun x y _ hxy hy ↦ hmono_le x y hxy hy)
      intro x hx; simpa using h x (Nat.zero_le _) hx
    refine ⟨k, ⟨hk_ceil, hk_le⟩, ?_⟩
    ext x; rw [val_bonaSmithPerm]
    have hnk : n - k = m.val + 1 := by omega
    split_ifs with hx
    · exact hval_lower x (by omega)
    · by_cases hxm : x.val = m.val
      · rw [Fin.ext hxm, hm]; dsimp; omega
      · exact hval_upper x (by omega) x.isLt
  · rintro ⟨k, ⟨hceil, _⟩, hπ⟩
    rw [hπ]
    exact bonaSmithPerm_stronglyAvoids_perm312 _ hceil

/-- Boundary counterexample at `n = 1`: `(1 : Equiv.Perm (Fin 1))` ends in `0` (`1` in 1-based
indexing) and strongly avoids `312`, whereas the parameter range `⌈1 / 2⌉ ≤ k ≤ 1 - 1` is empty in
both `ℕ` and `ℤ`. -/
theorem bona_smith_one_counterexample :
    (1 : Equiv.Perm (Fin 1)) ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      StronglyAvoids (1 : Equiv.Perm (Fin 1)) PatternPerm.perm312 ∧
      ¬ (∃ k : ℕ, ⌈((1 : ℕ) : ℚ) / 2⌉₊ ≤ k ∧ k ≤ 1 - 1) ∧
      ¬ (∃ k : ℤ, ⌈(1 : ℚ) / 2⌉ ≤ k ∧ k ≤ (1 : ℤ) - 1) := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · rintro ⟨k, h1, h2⟩; have hc := nat_ceil_half 1; omega
  · rintro ⟨k, h1, h2⟩
    have hc := int_ceil_half 1
    push_cast at hc
    rw [hc] at h1; omega

/-- Uniform `1 ≤ n` extension of Bóna and Smith's characterization: replacing the upper bound
`n - 1` by `max 1 (n - 1)` includes `(1 : Equiv.Perm (Fin 1)) = bonaSmithPerm 1 1 _` at `n = 1`
while agreeing with `n - 1` for all `2 ≤ n`. -/
theorem bona_smith_stronglyAvoids_perm312_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) :
    StronglyAvoids π PatternPerm.perm312 ↔
      ∃ (k : ℕ) (hk : ⌈(n : ℚ) / 2⌉₊ ≤ k ∧ k ≤ max 1 (n - 1)),
        π = bonaSmithPerm n k (by omega) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hc : ⌈((1 : ℕ) : ℚ) / 2⌉₊ = 1 := nat_ceil_half 1
    refine ⟨fun _ ↦ ⟨1, ⟨by omega, by omega⟩, Subsingleton.elim _ _⟩,
      fun ⟨k, ⟨hceil, _⟩, hπ⟩ ↦ hπ ▸ bonaSmithPerm_stronglyAvoids_perm312 _ hceil⟩
  · have hmax : max 1 (n - 1) = n - 1 := by omega
    simpa only [hmax] using bona_smith_stronglyAvoids_perm312_iff hn2 hlast

end BonaSmith

/-! ### 4. Explicit parameterization and cardinality of `P1Finset` -/

section P1Characterization

/-- The permutation `n(n - 1) ⋯ (n - k + 1) 1 2 ⋯ (n - k)` in 0-based `Fin n` (`k ≤ n`), defined
as the inverse of `bonaSmithPerm n k hk`. -/
def p1Perm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) :=
  (bonaSmithPerm n k hk)⁻¹

theorem p1Perm_def (n k : ℕ) (hk : k ≤ n) :
    p1Perm n k hk = (bonaSmithPerm n k hk)⁻¹ := rfl

@[simp, grind =] theorem val_p1Perm (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    (p1Perm n k hk i).val = if i.val < k then n - 1 - i.val else i.val - k := rfl

@[simp, grind =] theorem p1Perm_inv (n k : ℕ) (hk : k ≤ n) :
    (p1Perm n k hk)⁻¹ = bonaSmithPerm n k hk :=
  inv_inv (bonaSmithPerm n k hk)

@[simp, grind =] theorem bonaSmithPerm_inv (n k : ℕ) (hk : k ≤ n) :
    (bonaSmithPerm n k hk)⁻¹ = p1Perm n k hk := rfl

/-- When `1 ≤ k`, `p1Perm n k hk` starts with the maximum entry `n - 1`. -/
theorem p1Perm_first {n k : ℕ} (hk : k ≤ n) (hk1 : 1 ≤ k) :
    p1Perm n k hk ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext; rw [val_p1Perm]; dsimp only; split_ifs <;> omega

/-- When `k ≤ n - 1` and `1 ≤ n`, `p1Perm n k hk` sends index `k` to `0`. -/
theorem p1Perm_apply_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    p1Perm n k (by omega) ⟨k, by omega⟩ = ⟨0, by omega⟩ := by
  ext; rw [val_p1Perm]; dsimp only; split_ifs <;> omega

/-- Distinct parameters `k₁, k₂ ≤ n - 1` (`1 ≤ n`) produce distinct permutations `p1Perm n k _`. -/
theorem p1Perm_injective {n k₁ k₂ : ℕ} (hn : 1 ≤ n) (hk₁ : k₁ ≤ n - 1) (hk₂ : k₂ ≤ n - 1)
    (heq : p1Perm n k₁ (by omega) = p1Perm n k₂ (by omega)) : k₁ = k₂ := by
  have h1 := p1Perm_apply_eq_zero hn hk₁
  have h2 := p1Perm_apply_eq_zero hn hk₂
  rw [heq] at h1
  exact congrArg Fin.val ((p1Perm n k₂ (by omega)).injective (h1.trans h2.symm))

/-- Every `p1Perm n k hk` with `⌈(n : ℚ) / 2⌉₊ ≤ k` strongly avoids `231`. -/
theorem p1Perm_stronglyAvoids_perm231 {n k : ℕ} (hk : k ≤ n) (hceil : ⌈(n : ℚ) / 2⌉₊ ≤ k) :
    StronglyAvoids (p1Perm n k hk) PatternPerm.perm231 := by
  rw [← stronglyAvoids_inv_perm312_iff, p1Perm_inv]
  exact bonaSmithPerm_stronglyAvoids_perm312 hk hceil

/-- Every `p1Perm n k hk` avoids `1432`. -/
theorem p1Perm_avoidsPattern_perm1432 (n k : ℕ) (hk : k ≤ n) :
    (p1Perm n k hk).AvoidsPattern PatternPerm.perm1432 := by
  rw [Equiv.Perm.avoidsPattern_perm1432_iff]
  intro a b c d hab hbc hcd ⟨had_val, hdc_val, hcb_val⟩
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  rw [Fin.lt_def, val_p1Perm, val_p1Perm] at had_val hdc_val hcb_val
  split_ifs at had_val hdc_val hcb_val <;> omega

/-- Membership characterization of `P1Finset n` for `3 ≤ n`: `π ∈ P1Finset n` if and only if
`π = p1Perm n k _` for some `⌈(n : ℚ) / 2⌉₊ ≤ k ≤ n - 1`. -/
theorem mem_P1Finset_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ P1Finset n ↔
      ∃ (k : ℕ) (hk : ⌈(n : ℚ) / 2⌉₊ ≤ k ∧ k ≤ n - 1), π = p1Perm n k (by omega) := by
  rw [mem_P1Finset (by omega), mem_chain231And1432To231]
  constructor
  · rintro ⟨⟨h231, _, hsq231⟩, hfirst⟩
    have hstrong312 : StronglyAvoids π⁻¹ PatternPerm.perm312 :=
      (stronglyAvoids_inv_perm312_iff π).mpr ((stronglyAvoids_iff _ _).mpr ⟨h231, hsq231⟩)
    have hlast : π⁻¹ ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
      π.symm_apply_eq.mpr hfirst.symm
    obtain ⟨k, hk, hinv⟩ :=
      (bona_smith_stronglyAvoids_perm312_iff (by omega) hlast).mp hstrong312
    exact ⟨k, hk, by rw [← inv_inv π, hinv, bonaSmithPerm_inv]⟩
  · rintro ⟨k, ⟨hceil, hkle⟩, hπ⟩
    rw [hπ]
    have hk1 : 1 ≤ k := by have := nat_ceil_half n; omega
    obtain ⟨h231, hsq231⟩ :=
      (stronglyAvoids_iff _ _).mp (p1Perm_stronglyAvoids_perm231 (by omega) hceil)
    exact ⟨⟨h231, p1Perm_avoidsPattern_perm1432 n k (by omega), hsq231⟩,
      p1Perm_first (by omega) hk1⟩

/-- Explicit finset description of `P1Finset n` (`3 ≤ n`) as the image of
`Finset.Icc ⌈(n : ℚ) / 2⌉₊ (n - 1)` under `p1Perm n`. -/
theorem P1Finset_eq {n : ℕ} (hn : 3 ≤ n) :
    P1Finset n = (Finset.Icc ⌈(n : ℚ) / 2⌉₊ (n - 1)).attach.image
      fun x ↦ p1Perm n x.1 (by have := Finset.mem_Icc.mp x.2; omega) := by
  ext π; rw [mem_P1Finset_iff hn, Finset.mem_image]
  exact ⟨fun ⟨k, hk, hπ⟩ ↦ ⟨⟨k, Finset.mem_Icc.mpr hk⟩, Finset.mem_attach _ _, hπ.symm⟩,
    fun ⟨⟨k, hk⟩, _, hπ⟩ ↦ ⟨k, Finset.mem_Icc.mp hk, hπ.symm⟩⟩

/-- Exact cardinality `(P1Finset n).card = n - ⌈(n : ℚ) / 2⌉₊` for `3 ≤ n`. -/
theorem card_P1Finset {n : ℕ} (hn : 3 ≤ n) :
    (P1Finset n).card = n - ⌈(n : ℚ) / 2⌉₊ := by
  rw [P1Finset_eq hn, Finset.card_image_of_injOn, Finset.card_attach, Nat.card_Icc]
  · have hc := nat_ceil_half n; omega
  · intro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq
    exact Subtype.ext (p1Perm_injective (by omega)
      (Finset.mem_Icc.mp hk₁).2 (Finset.mem_Icc.mp hk₂).2 heq)

/-- Equivalent ceiling form `(P1Finset n).card = ⌈((n - 1 : ℕ) : ℚ) / 2⌉₊` for `3 ≤ n`. -/
theorem card_P1Finset_eq_ceil {n : ℕ} (hn : 3 ≤ n) :
    (P1Finset n).card = ⌈((n - 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [card_P1Finset hn, nat_ceil_half n, nat_ceil_half (n - 1)]; omega

end P1Characterization

/-! ### 5. Direct-sum characterizations of `P2Finset` and `P3Finset` -/

section DirectSumBlocks

/-- For `3 ≤ n`, `π ∈ P2Finset n` if and only if `π = σ ⊕ 1` (`permDirectSumCast`) for some
`σ ∈ chain231And1432To231 (n - 1)`. -/
theorem mem_P2Finset_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ P2Finset n ↔
      ∃ σ ∈ chain231And1432To231 (n - 1),
        π = permDirectSumCast (by omega) σ (1 : Equiv.Perm (Fin 1)) := by
  have hk : (n - 1) + 1 = n := by omega
  rw [mem_P2Finset (by omega)]
  constructor
  · rintro ⟨hπ, hfix⟩
    obtain ⟨σ, rfl⟩ := exists_eq_permDirectSumCast_one hk π hfix
    rw [mem_chain231And1432To231, permDirectSumCast_sq hk σ 1, one_pow,
      avoidsPattern_perm231_permDirectSumCast_one_iff hk σ,
      avoidsPattern_perm1432_permDirectSumCast_one_iff hk σ,
      avoidsPattern_perm231_permDirectSumCast_one_iff hk (σ ^ 2)] at hπ
    exact ⟨σ, mem_chain231And1432To231.mpr hπ, rfl⟩
  · rintro ⟨σ, hσ, hπ⟩
    rw [hπ]; rw [mem_chain231And1432To231] at hσ ⊢
    refine ⟨?_, ?_⟩
    · rw [permDirectSumCast_sq hk σ 1, one_pow,
        avoidsPattern_perm231_permDirectSumCast_one_iff hk σ,
        avoidsPattern_perm1432_permDirectSumCast_one_iff hk σ,
        avoidsPattern_perm231_permDirectSumCast_one_iff hk (σ ^ 2)]
      exact hσ
    · ext; rw [val_permDirectSumCast_ge hk σ (1 : Equiv.Perm (Fin 1)) (by dsimp; omega)]
      have hlt := ((1 : Equiv.Perm (Fin 1)) ⟨(⟨n - 1, by omega⟩ : Fin n).val - (n - 1),
        by omega⟩).isLt
      dsimp; omega

/-- Finset image description of `P2Finset n` (`3 ≤ n`). -/
theorem P2Finset_eq_image {n : ℕ} (hn : 3 ≤ n) :
    P2Finset n = (chain231And1432To231 (n - 1)).image
      fun σ ↦ permDirectSumCast (by omega) σ (1 : Equiv.Perm (Fin 1)) := by
  ext π
  rw [mem_P2Finset_iff hn, Finset.mem_image]
  exact ⟨fun ⟨σ, hσ, hπ⟩ ↦ ⟨σ, hσ, hπ.symm⟩, fun ⟨σ, hσ, hπ⟩ ↦ ⟨σ, hσ, hπ.symm⟩⟩

/-- Canonical direct-sum bijection `P2Finset n ≃ chain231And1432To231 (n - 1)` for `3 ≤ n`. -/
noncomputable def p2Equiv {n : ℕ} (hn : 3 ≤ n) :
    P2Finset n ≃ chain231And1432To231 (n - 1) :=
  (Equiv.ofBijective
    (fun σ : chain231And1432To231 (n - 1) ↦
      (⟨permDirectSumCast (by omega) σ.1 (1 : Equiv.Perm (Fin 1)),
        (mem_P2Finset_iff hn _).mpr ⟨σ.1, σ.2, rfl⟩⟩ : P2Finset n))
    ⟨fun σ₁ σ₂ heq ↦ Subtype.ext <|
      permDirectSumCast_injective_left (by omega) (1 : Equiv.Perm (Fin 1))
        (congrArg Subtype.val heq),
     fun ⟨π, hπ⟩ ↦ by
       obtain ⟨σ, hσ, hπ_eq⟩ := (mem_P2Finset_iff hn π).mp hπ
       exact ⟨⟨σ, hσ⟩, Subtype.ext hπ_eq.symm⟩⟩).symm

/-- Inverse evaluation of `p2Equiv hn` via direct sum `_ ⊕ 1`. -/
@[simp, grind =] theorem coe_p2Equiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (σ : chain231And1432To231 (n - 1)) :
    ((p2Equiv hn).symm σ : Equiv.Perm (Fin n)) =
      permDirectSumCast (by omega) σ.1 (1 : Equiv.Perm (Fin 1)) := rfl

/-- Reconstructing `π ∈ P2Finset n` from `p2Equiv hn π` via `_ ⊕ 1`. -/
@[simp, grind =] theorem permDirectSumCast_p2Equiv_apply {n : ℕ} (hn : 3 ≤ n)
    (π : P2Finset n) :
    permDirectSumCast (by omega) (p2Equiv hn π).1 (1 : Equiv.Perm (Fin 1)) = π.1 := by
  simpa only [coe_p2Equiv_symm_apply] using
    congrArg Subtype.val ((p2Equiv hn).symm_apply_apply π)

/-- Forward evaluation of `p2Equiv hn` on a direct sum `σ ⊕ 1`. -/
@[simp, grind =] theorem coe_p2Equiv_permDirectSumCast {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1)))
    (hπ : permDirectSumCast (by omega) σ (1 : Equiv.Perm (Fin 1)) ∈ P2Finset n) :
    (p2Equiv hn ⟨permDirectSumCast (by omega) σ (1 : Equiv.Perm (Fin 1)), hπ⟩ :
      Equiv.Perm (Fin (n - 1))) = σ := by
  have hσ : σ ∈ chain231And1432To231 (n - 1) := by
    obtain ⟨τ, hτ, heq⟩ := (mem_P2Finset_iff hn _).mp hπ
    exact (permDirectSumCast_injective_left (by omega) (1 : Equiv.Perm (Fin 1)) heq) ▸ hτ
  exact congrArg Subtype.val ((p2Equiv hn).apply_symm_apply ⟨σ, hσ⟩)

/-- Exact cardinality `(P2Finset n).card = (chain231And1432To231 (n - 1)).card` for `3 ≤ n`. -/
theorem card_P2Finset {n : ℕ} (hn : 3 ≤ n) :
    (P2Finset n).card = (chain231And1432To231 (n - 1)).card := by
  rw [P2Finset_eq_image hn,
    Finset.card_image_of_injective _ (permDirectSumCast_injective_left (by omega) _)]

private lemma avoidsPattern_perm231_permDirectSumCast_perm21_sq_iff {k n : ℕ} (hk : k + 2 = n)
    (σ : Equiv.Perm (Fin k)) :
    ((permDirectSumCast hk σ PatternPerm.perm21.perm) ^ 2).AvoidsPattern PatternPerm.perm231 ↔
      (σ ^ 2).AvoidsPattern PatternPerm.perm231 := by
  have hk' : k + PatternPerm.perm21.size = n := hk
  have hsq : PatternPerm.perm21.perm ^ 2 = (1 : Equiv.Perm (Fin PatternPerm.perm21.size)) := by
    decide
  change ((permDirectSumCast hk' σ PatternPerm.perm21.perm) ^ 2).AvoidsPattern
    PatternPerm.perm231 ↔ _
  rw [permDirectSumCast_sq hk' σ PatternPerm.perm21.perm, hsq]
  exact avoidsPattern_perm231_permDirectSumCast_id2_iff hk (σ ^ 2)

/-- For `3 ≤ n`, `π ∈ P3Finset n` if and only if `π = σ ⊕ 21` (`permDirectSumCast`) for some
`σ ∈ chain231And1432To231 (n - 2)`. -/
theorem mem_P3Finset_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ P3Finset n ↔
      ∃ σ ∈ chain231And1432To231 (n - 2),
        π = permDirectSumCast (by change (n - 2) + 2 = n; omega) σ PatternPerm.perm21.perm := by
  have hk : (n - 2) + 2 = n := by omega
  rw [mem_P3Finset (by omega)]
  constructor
  · rintro ⟨hπ, h1, h2⟩
    obtain ⟨σ, rfl⟩ := exists_eq_permDirectSumCast_perm21 hk π h1 h2
    rw [mem_chain231And1432To231,
      avoidsPattern_perm231_permDirectSumCast_perm21_iff hk σ,
      avoidsPattern_perm1432_permDirectSumCast_perm21_iff hk σ,
      avoidsPattern_perm231_permDirectSumCast_perm21_sq_iff hk σ] at hπ
    exact ⟨σ, mem_chain231And1432To231.mpr hπ, rfl⟩
  · rintro ⟨σ, hσ, hπ⟩
    rw [hπ]
    rw [mem_chain231And1432To231] at hσ ⊢
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨(avoidsPattern_perm231_permDirectSumCast_perm21_iff hk σ).mpr hσ.1,
        (avoidsPattern_perm1432_permDirectSumCast_perm21_iff hk σ).mpr hσ.2.1,
        (avoidsPattern_perm231_permDirectSumCast_perm21_sq_iff hk σ).mpr hσ.2.2⟩
    · ext
      have hk' : (n - 2) + PatternPerm.perm21.size = n := hk
      change (permDirectSumCast hk' σ PatternPerm.perm21.perm ⟨n - 2, by omega⟩).val = n - 1
      rw [val_permDirectSumCast_ge hk' σ PatternPerm.perm21.perm (by dsimp; omega),
        show (⟨(⟨n - 2, by omega⟩ : Fin n).val - (n - 2), by omega⟩ :
            Fin PatternPerm.perm21.size) = ⟨0, by decide⟩ from Fin.ext (by simp)]
      have hp0 : (PatternPerm.perm21.perm ⟨0, by decide⟩).val = 1 := by decide
      rw [hp0]; omega
    · ext
      have hk' : (n - 2) + PatternPerm.perm21.size = n := hk
      change (permDirectSumCast hk' σ PatternPerm.perm21.perm ⟨n - 1, by omega⟩).val = n - 2
      rw [val_permDirectSumCast_ge hk' σ PatternPerm.perm21.perm (by dsimp; omega),
        show (⟨(⟨n - 1, by omega⟩ : Fin n).val - (n - 2), by omega⟩ :
            Fin PatternPerm.perm21.size) = ⟨1, by decide⟩ from Fin.ext (by dsimp; omega)]
      have hp1 : (PatternPerm.perm21.perm ⟨1, by decide⟩).val = 0 := by decide
      rw [hp1]; omega

/-- Finset image description of `P3Finset n` (`3 ≤ n`). -/
theorem P3Finset_eq_image {n : ℕ} (hn : 3 ≤ n) :
    P3Finset n = (chain231And1432To231 (n - 2)).image
      fun σ ↦ permDirectSumCast (by change (n - 2) + 2 = n; omega) σ PatternPerm.perm21.perm := by
  ext π
  rw [mem_P3Finset_iff hn, Finset.mem_image]
  exact ⟨fun ⟨σ, hσ, hπ⟩ ↦ ⟨σ, hσ, hπ.symm⟩, fun ⟨σ, hσ, hπ⟩ ↦ ⟨σ, hσ, hπ.symm⟩⟩

/-- Canonical direct-sum bijection `P3Finset n ≃ chain231And1432To231 (n - 2)` for `3 ≤ n`. -/
noncomputable def p3Equiv {n : ℕ} (hn : 3 ≤ n) :
    P3Finset n ≃ chain231And1432To231 (n - 2) :=
  (Equiv.ofBijective
    (fun σ : chain231And1432To231 (n - 2) ↦
      (⟨permDirectSumCast (by change (n - 2) + 2 = n; omega) σ.1 PatternPerm.perm21.perm,
        (mem_P3Finset_iff hn _).mpr ⟨σ.1, σ.2, rfl⟩⟩ : P3Finset n))
    ⟨fun σ₁ σ₂ heq ↦ Subtype.ext <|
      permDirectSumCast_injective_left (m := PatternPerm.perm21.size)
        (by change (n - 2) + 2 = n; omega) PatternPerm.perm21.perm (congrArg Subtype.val heq),
     fun ⟨π, hπ⟩ ↦ by
       obtain ⟨σ, hσ, hπ_eq⟩ := (mem_P3Finset_iff hn π).mp hπ
       exact ⟨⟨σ, hσ⟩, Subtype.ext hπ_eq.symm⟩⟩).symm

/-- Inverse evaluation of `p3Equiv hn` via direct sum `_ ⊕ 21`. -/
@[simp, grind =] theorem coe_p3Equiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (σ : chain231And1432To231 (n - 2)) :
    ((p3Equiv hn).symm σ : Equiv.Perm (Fin n)) =
      permDirectSumCast (by change (n - 2) + 2 = n; omega) σ.1 PatternPerm.perm21.perm := rfl

/-- Reconstructing `π ∈ P3Finset n` from `p3Equiv hn π` via `_ ⊕ 21`. -/
@[simp, grind =] theorem permDirectSumCast_p3Equiv_apply {n : ℕ} (hn : 3 ≤ n)
    (π : P3Finset n) :
    permDirectSumCast (by change (n - 2) + 2 = n; omega) (p3Equiv hn π).1
      PatternPerm.perm21.perm = π.1 := by
  simpa only [coe_p3Equiv_symm_apply] using
    congrArg Subtype.val ((p3Equiv hn).symm_apply_apply π)

/-- Forward evaluation of `p3Equiv hn` on a direct sum `σ ⊕ 21`. -/
@[simp, grind =] theorem coe_p3Equiv_permDirectSumCast {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 2)))
    (hπ : permDirectSumCast (by change (n - 2) + 2 = n; omega) σ PatternPerm.perm21.perm ∈
      P3Finset n) :
    (p3Equiv hn ⟨permDirectSumCast (by change (n - 2) + 2 = n; omega) σ PatternPerm.perm21.perm,
      hπ⟩ : Equiv.Perm (Fin (n - 2))) = σ := by
  have hσ : σ ∈ chain231And1432To231 (n - 2) := by
    obtain ⟨τ, hτ, heq⟩ := (mem_P3Finset_iff hn _).mp hπ
    exact (permDirectSumCast_injective_left (m := PatternPerm.perm21.size)
      (by change (n - 2) + 2 = n; omega) PatternPerm.perm21.perm heq) ▸ hτ
  exact congrArg Subtype.val ((p3Equiv hn).apply_symm_apply ⟨σ, hσ⟩)

/-- Exact cardinality `(P3Finset n).card = (chain231And1432To231 (n - 2)).card` for `3 ≤ n`. -/
theorem card_P3Finset {n : ℕ} (hn : 3 ≤ n) :
    (P3Finset n).card = (chain231And1432To231 (n - 2)).card := by
  rw [P3Finset_eq_image hn,
    Finset.card_image_of_injective _
      (permDirectSumCast_injective_left (m := PatternPerm.perm21.size)
        (by change (n - 2) + 2 = n; omega) _)]

end DirectSumBlocks

/-! ### 6. Lucas enumeration of `chain231And1432To231` and concrete benchmarks -/

section MainTheorem

/-- Initial condition `(chain231And1432To231 1).card = 1`. -/
@[simp, grind =] theorem card_chain231And1432To231_one :
    (chain231And1432To231 1).card = 1 := by decide

/-- Initial condition `(chain231And1432To231 2).card = 2`. -/
@[simp, grind =] theorem card_chain231And1432To231_two :
    (chain231And1432To231 2).card = 2 := by decide

/-- Non-homogeneous second-order recurrence for `(chain231And1432To231 n).card` (`3 ≤ n`). -/
theorem card_chain231And1432To231_rec {n : ℕ} (hn : 3 ≤ n) :
    (chain231And1432To231 n).card =
      ⌈((n - 1 : ℕ) : ℚ) / 2⌉₊ +
        (chain231And1432To231 (n - 1)).card +
        (chain231And1432To231 (n - 2)).card := by
  rw [card_chain231And1432To231_eq_sum_P hn, card_P1Finset_eq_ceil hn,
    card_P2Finset hn, card_P3Finset hn]

/-- **Lucas enumeration of `(231, 1432 : 231)`-avoiding permutations.** For every `1 ≤ n`,
`(chain231And1432To231 n).card = Nat.lucas (n + 1) - ⌈(n : ℚ) / 2⌉₊ - 1`. -/
theorem card_chain231And1432To231 {n : ℕ} (hn : 1 ≤ n) :
    (chain231And1432To231 n).card = Nat.lucas (n + 1) - ⌈(n : ℚ) / 2⌉₊ - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Nat.zero_add, card_chain231And1432To231_one, Nat.lucas_two, nat_ceil_half 1]
  | one =>
    have hL3 : Nat.lucas 3 = 4 := by rw [Nat.lucas_add_two 1, Nat.lucas_one, Nat.lucas_two]
    rw [show 1 + 1 = 2 from rfl, card_chain231And1432To231_two, hL3, nat_ceil_half 2]
  | more d ih0 ih1 =>
    have hn3 : 3 ≤ d + 2 + 1 := by omega
    rw [card_chain231And1432To231_rec hn3]
    have hsub1 : d + 2 + 1 - 1 = d + 1 + 1 := by omega
    have hsub2 : d + 2 + 1 - 2 = d + 1 := by omega
    rw [hsub1, hsub2, ih1, ih0]
    have hg1 := ceil_half_add_one_le_lucas_succ (n := d + 1 + 1) (by omega)
    have hg0 := ceil_half_add_one_le_lucas_succ (n := d + 1) (by omega)
    have hL : Nat.lucas (d + 2 + 1 + 1) = Nat.lucas (d + 1 + 1) + Nat.lucas (d + 1 + 1 + 1) :=
      Nat.lucas_add_two (d + 1 + 1)
    rw [nat_ceil_half] at hg1
    rw [nat_ceil_half] at hg0
    rw [nat_ceil_half (d + 1 + 1), nat_ceil_half (d + 1), nat_ceil_half (d + 2 + 1)]
    omega

/-- Subtraction-free `ℤ`-cast formulation of the Lucas enumeration formula (`1 ≤ n`). -/
theorem intCast_card_chain231And1432To231 {n : ℕ} (hn : 1 ≤ n) :
    ((chain231And1432To231 n).card : ℤ) = (Nat.lucas (n + 1) : ℤ) - ⌈(n : ℚ) / 2⌉ - 1 := by
  have hguard := ceil_half_add_one_le_lucas_succ hn
  rw [card_chain231And1432To231 hn, int_ceil_half n]
  rw [nat_ceil_half n] at hguard ⊢
  omega

/-- Concrete verification at `n = 3`: all three partition blocks are inhabited with cardinalities
`1`, `2`, `1`, summing to `4 = L_4 - ⌈3 / 2⌉ - 1`. -/
theorem benchmark_chain231And1432To231_three :
    (P1Finset 3).card = 1 ∧ (P2Finset 3).card = 2 ∧ (P3Finset 3).card = 1 ∧
      (chain231And1432To231 3).card = 4 := by decide

/-- Concrete non-degenerate verification at `n = 4`: all three partition blocks are nonempty with
cardinalities `2`, `4`, `2`, summing to `8 = L_5 - ⌈4 / 2⌉ - 1`. -/
theorem benchmark_chain231And1432To231_four :
    (P1Finset 4).Nonempty ∧ (P2Finset 4).Nonempty ∧ (P3Finset 4).Nonempty ∧
      (P1Finset 4).card = 2 ∧ (P2Finset 4).card = 4 ∧ (P3Finset 4).card = 2 ∧
      (chain231And1432To231 4).card = 8 := by decide

end MainTheorem

end Papers.arxiv_2405_03268
