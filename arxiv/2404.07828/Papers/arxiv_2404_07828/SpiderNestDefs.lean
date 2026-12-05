module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.PhaseGadgetDiag

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spider-Nest Matrices, Inductive Maps, and Fork Characterization

This module formalizes Section 2 (Definition 2.1, Theorem 2.2) and introduces the `Clifford + (S4)`
equational theory of Section 3 of Kissinger and van de Wetering (`arXiv:2404.07828`):

* **Bitstring and spider-nest matrices (`bitstringMatrix`, `snMatrix`)**: inductive binary
  matrices `B_n` and `(1 | B_n)`, plus `isTriorthogonal_snMatrix` proving triorthogonality for
  all `n ≥ 4`.
* **Definition 2.1 (`def:sn`, Eq. `eq:sn-def`)**: inductive spider-nest maps `spiderNestMap n`.
* **Theorem 2.2 (`thm:sn-char`, Eq. `eq:sn-char`)**: `CliffordZXEq.spiderNestMap_eq_direct` and
  `CliffordZXEq.spiderNestMap_eq_scalable`, proved purely in `CliffordZXEq` by induction on `n`.
* **The `Clifford + (S4)` calculus (`CliffordS4Eq`)**: `CliffordZXEq` extended by the single
  spider-nest separation rule `s_4 ≈ zStateLayer 4 0 ∘ zSpider 1 0 0`, together with its soundness
  theorem `CliffordS4Eq.sound`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Bitstring matrices `B_n`, spider-nest matrices `snMatrix`, and triorthogonality -/

/-- The `2^n × n` matrix `B_n` whose rows are all `n`-bitstrings (Section 2). -/
@[expose] def bitstringMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin n) (ZMod 2) :=
  Matrix.of fun r j ↦ if Nat.testBit r.val j.val then 1 else 0

/-- Entry formula for `bitstringMatrix`. -/
theorem bitstringMatrix_apply (n : ℕ) (r : Fin (2 ^ n)) (j : Fin n) :
    bitstringMatrix n r j = if Nat.testBit r.val j.val then 1 else 0 := rfl

/-- The `2^n × (1 + n)` spider-nest matrix `(1 | B_n)` (Theorem 2.2, Eq. `eq:sn-char`). -/
@[expose] def snMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (1 + n)) (ZMod 2) :=
  hstack (Matrix.of fun (_ : Fin (2 ^ n)) (_ : Fin 1) ↦ (1 : ZMod 2)) (bitstringMatrix n)

/-- First column of `snMatrix n` is all ones. -/
@[simp] theorem snMatrix_castAdd (n : ℕ) (r : Fin (2 ^ n)) (c : Fin 1) :
    snMatrix n r (Fin.castAdd n c) = 1 := by simp [snMatrix]

/-- Remaining columns of `snMatrix n` agree with `bitstringMatrix n`. -/
@[simp] theorem snMatrix_natAdd (n : ℕ) (r : Fin (2 ^ n)) (j : Fin n) :
    snMatrix n r (Fin.natAdd 1 j) = bitstringMatrix n r j := by simp [snMatrix]

private theorem testBit_add_pow_two_lt {n r j : ℕ} (_hr : r < 2 ^ n) (hj : j < n) :
    Nat.testBit (2 ^ n + r) j = Nat.testBit r j := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv : (2 ^ n + r) / 2 ^ j = 2 ^ (n - j) + r / 2 ^ j := by
    have hpow : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (n - j) := dvd_pow_self 2 (by omega)
  rcases heven with ⟨q, hq⟩
  rw [hq]
  simp [Nat.add_mod]

private theorem testBit_lt_pow_two {n r : ℕ} (hr : r < 2 ^ n) :
    Nat.testBit r n = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hr]
  rfl

private theorem testBit_add_pow_two_eq {n r : ℕ} (hr : r < 2 ^ n) :
    Nat.testBit (2 ^ n + r) n = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : (2 ^ n + r) / 2 ^ n = 1 := by
    rw [show 2 ^ n + r = 2 ^ n * 1 + r by omega, Nat.mul_add_div (Nat.two_pow_pos n),
      Nat.div_eq_of_lt hr, add_zero]
  rw [hdiv]
  rfl

/-- Counting rows in `Fin (2^n)` with bit `1` on every coordinate in `S`: cardinality
`2^(n - |S|)`. -/
private theorem card_bitstring_filter {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun r : Fin (2 ^ n) ↦ ∀ j ∈ S, Nat.testBit r.val j.val = true).card =
      2 ^ (n - S.card) := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp
  | succ n ih =>
    let S' : Finset (Fin n) := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    let f : Fin (2 ^ n) → Fin (2 ^ (n + 1)) := fun r ↦ ⟨r.val, by
      have := r.isLt; rw [pow_succ]; omega⟩
    let g : Fin (2 ^ n) → Fin (2 ^ (n + 1)) := fun r ↦ ⟨2 ^ n + r.val, by
      have := r.isLt; rw [pow_succ]; omega⟩
    let A := Finset.univ.filter fun r : Fin (2 ^ n) ↦ ∀ j ∈ S', Nat.testBit r.val j.val = true
    let B := Finset.univ.filter fun r : Fin (2 ^ (n + 1)) ↦
      ∀ j ∈ S, Nat.testBit r.val j.val = true
    have hS'_mem : ∀ j : Fin n, j ∈ S' ↔ j.castSucc ∈ S := fun j ↦ Finset.mem_preimage
    have hcard_S : S.card = S'.card + (if Fin.last n ∈ S then 1 else 0) := by
      by_cases hl : Fin.last n ∈ S
      · simp only [hl, ↓reduceIte]
        have heq : S = insert (Fin.last n) (S'.map Fin.castSuccEmb) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, hS'_mem]
          by_cases hj : j = Fin.last n
          · subst hj; simp [hl]
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
            simp [Fin.castSucc_ne_last]
        have hnot : Fin.last n ∉ S'.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _; exact Fin.castSucc_ne_last k
        rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]
      · simp only [hl, ↓reduceIte, add_zero]
        have heq : S = S'.map Fin.castSuccEmb := by
          ext j
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, hS'_mem]
          constructor
          · intro hj
            have hne : j ≠ Fin.last n := fun h ↦ hl (h ▸ hj)
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact ⟨k, hj, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact hk
        rw [heq, Finset.card_map]
    have hS'_le : S'.card ≤ n := by simpa using Finset.card_le_univ S'
    by_cases hl : Fin.last n ∈ S
    · have hB : B = A.image g := by
        ext r
        simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr
          have hlast : Nat.testBit r.val n = true := hr (Fin.last n) hl
          have hge : 2 ^ n ≤ r.val := by
            by_contra hlt
            have := testBit_lt_pow_two (n := n) (r := r.val) (by omega)
            rw [hlast] at this; cases this
          have hlt2 : r.val - 2 ^ n < 2 ^ n := by
            have hlt_r : r.val < 2 ^ n * 2 := by simpa [pow_succ] using r.isLt
            omega
          refine ⟨⟨r.val - 2 ^ n, hlt2⟩, fun j hj ↦ ?_, Fin.ext (by dsimp [g]; omega)⟩
          have h1 := hr j.castSucc ((hS'_mem j).mp hj)
          have h2 := testBit_add_pow_two_lt hlt2 j.isLt
          have h3 : 2 ^ n + (r.val - 2 ^ n) = r.val := by omega
          rw [h3] at h2; simpa [h2] using h1
        · rintro ⟨r0, hr0, rfl⟩ j hj
          by_cases hjl : j = Fin.last n
          · subst hjl; exact testBit_add_pow_two_eq r0.isLt
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
            simp only [Fin.val_castSucc]
            rw [show (g r0).val = 2 ^ n + r0.val from rfl,
              testBit_add_pow_two_lt r0.isLt k.isLt]
            exact hr0 k ((hS'_mem k).mpr hj)
      have hginj : Function.Injective g := fun r₁ r₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp [g] at hv; exact Fin.ext (by omega)
      change B.card = _
      rw [hB, Finset.card_image_of_injective _ hginj, ih S']
      have hsub : n + 1 - S.card = n - S'.card := by rw [hcard_S]; simp [hl]
      rw [hsub]
    · have hB : B = A.image f ∪ A.image g := by
        ext r
        simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        constructor
        · intro hr
          by_cases hlt : r.val < 2 ^ n
          · left; exact ⟨⟨r.val, hlt⟩, fun j hj ↦ hr j.castSucc ((hS'_mem j).mp hj), Fin.ext rfl⟩
          · right
            have hlt2 : r.val - 2 ^ n < 2 ^ n := by
              have hlt_r : r.val < 2 ^ n * 2 := by simpa [pow_succ] using r.isLt
              omega
            refine ⟨⟨r.val - 2 ^ n, hlt2⟩, fun j hj ↦ ?_, Fin.ext (by dsimp [g]; omega)⟩
            have h1 := hr j.castSucc ((hS'_mem j).mp hj)
            have h2 := testBit_add_pow_two_lt hlt2 j.isLt
            have h3 : 2 ^ n + (r.val - 2 ^ n) = r.val := by omega
            rw [h3] at h2; simpa [h2] using h1
        · rintro (⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩) j hj
          · have hne : j ≠ Fin.last n := fun h ↦ hl (h ▸ hj)
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact hr0 k ((hS'_mem k).mpr hj)
          · have hne : j ≠ Fin.last n := fun h ↦ hl (h ▸ hj)
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            simp only [Fin.val_castSucc]
            rw [show (g r0).val = 2 ^ n + r0.val from rfl,
              testBit_add_pow_two_lt r0.isLt k.isLt]
            exact hr0 k ((hS'_mem k).mpr hj)
      have hdisj : Disjoint (A.image f) (A.image g) := by
        rw [Finset.disjoint_left]
        intro r hf hg
        rcases Finset.mem_image.mp hf with ⟨r1, _, rfl⟩
        rcases Finset.mem_image.mp hg with ⟨r2, _, heq⟩
        have hv := congrArg Fin.val heq; dsimp [f, g] at hv; omega
      have hfinj : Function.Injective f := fun r₁ r₂ h ↦ by
        have hv := congrArg Fin.val h; exact Fin.ext hv
      have hginj : Function.Injective g := fun r₁ r₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp [g] at hv; exact Fin.ext (by omega)
      change B.card = _
      rw [hB, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfinj,
        Finset.card_image_of_injective _ hginj, ih S']
      have hsub : n + 1 - S.card = (n - S'.card) + 1 := by rw [hcard_S]; simp [hl]; omega
      rw [hsub, pow_succ]; ring

private theorem snMatrix_apply_eq_one {n : ℕ} (r : Fin (2 ^ n)) (c : Fin (1 + n)) :
    snMatrix n r c = 1 ↔
      Fin.addCases (m := 1) (n := n) (fun _ ↦ True)
        (fun j ↦ Nat.testBit r.val j.val = true) c := by
  refine Fin.addCases (fun c₀ ↦ ?_) (fun j ↦ ?_) c
  · simp [snMatrix, Fin.addCases_left]
  · simp only [snMatrix, hstack_natAdd, bitstringMatrix, Matrix.of_apply, Fin.addCases_right]
    cases Nat.testBit r.val j.val <;> simp

/-- For every `n ≥ 4`, the spider-nest matrix `snMatrix n` is triorthogonal (Section 2). -/
theorem isTriorthogonal_snMatrix (n : ℕ) (hn : 4 ≤ n) : IsTriorthogonal (snMatrix n) := by
  have hcol_set : ∀ (T : Finset (Fin (1 + n))),
      (∑ r : Fin (2 ^ n), (∏ c ∈ T, snMatrix n r c).val) =
        2 ^ (n - (T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn).card) := by
    intro T
    let S : Finset (Fin n) := T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn
    have hprod_val : ∀ r : Fin (2 ^ n),
        (∏ c ∈ T, snMatrix n r c).val =
          if ∀ j ∈ S, Nat.testBit r.val j.val = true then 1 else 0 := by
      intro r
      split_ifs with hall
      · have h1 : (∏ c ∈ T, snMatrix n r c) = 1 := by
          refine Finset.prod_eq_one fun c hc ↦ ?_
          rw [snMatrix_apply_eq_one]
          revert hc
          refine Fin.addCases (fun _ _ ↦ ?_) (fun j hj ↦ ?_) c
          · simp [Fin.addCases_left]
          · simp only [Fin.addCases_right]; exact hall j (Finset.mem_preimage.mpr hj)
        rw [h1]; rfl
      · push Not at hall
        rcases hall with ⟨j, hjS, hjb⟩
        have hjT : Fin.natAdd 1 j ∈ T := Finset.mem_preimage.mp hjS
        have h0 : snMatrix n r (Fin.natAdd 1 j) = 0 := by simp [snMatrix, bitstringMatrix, hjb]
        rw [Finset.prod_eq_zero hjT h0]; rfl
    simp_rw [hprod_val]
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_bitstring_filter S
  have hpre_le : ∀ (T : Finset (Fin (1 + n))),
      (T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn).card ≤ T.card := by
    intro T
    have himg : (T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn).image (Fin.natAdd 1) ⊆
        T := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_preimage.mp hj
    calc (T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn).card
        = ((T.preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn).image
            (Fin.natAdd 1)).card :=
          (Finset.card_image_of_injective _ (Fin.natAdd_injective n 1)).symm
      _ ≤ T.card := Finset.card_le_card himg
  rw [isTriorthogonal_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := hcol_set {i}; simp only [Finset.prod_singleton] at h; rw [h]
    set P := ({i} : Finset (Fin (1 + n))).preimage (Fin.natAdd 1) (Fin.natAdd_injective n 1).injOn
    have hle : P.card ≤ 1 := by simpa [P] using hpre_le {i}
    have h3 : 3 ≤ n - P.card := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3; rw [hd, pow_add]; norm_num
  · intro i j hij
    have h := hcol_set {i, j}; simp_rw [Finset.prod_pair hij.ne] at h; rw [h]
    set P := ({i, j} : Finset (Fin (1 + n))).preimage (Fin.natAdd 1)
      (Fin.natAdd_injective n 1).injOn
    have hle : P.card ≤ 2 := by simpa [P, Finset.card_pair hij.ne] using hpre_le {i, j}
    have h2 : 2 ≤ n - P.card := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2; rw [hd, pow_add]; norm_num
  · intro i j l hij hjl
    have hil : i ≠ l := (lt_trans hij hjl).ne
    have hnot : i ∉ ({j, l} : Finset (Fin (1 + n))) := by
      simp [Finset.mem_insert, Finset.mem_singleton, hij.ne, hil]
    have h := hcol_set {i, j, l}
    simp_rw [Finset.prod_insert hnot, Finset.prod_pair hjl.ne, ← mul_assoc] at h
    rw [h]
    set P := ({i, j, l} : Finset (Fin (1 + n))).preimage (Fin.natAdd 1)
      (Fin.natAdd_injective n 1).injOn
    have hle : P.card ≤ 3 := by
      simpa [P, Finset.card_insert_of_notMem hnot, Finset.card_pair hjl.ne] using hpre_le {i, j, l}
    have h1 : 1 ≤ n - P.card := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1; rw [hd, pow_add]; norm_num

/-- Specialization to `n = 4`: `snMatrix 4` is triorthogonal (justifying rule `(S4)`). -/
theorem isTriorthogonal_snMatrix_four : IsTriorthogonal (snMatrix 4) :=
  isTriorthogonal_snMatrix 4 (le_refl 4)

/-! ### 2. Definition 2.1 (`spiderNestMap`) and scalable presentations -/

/-- Fork gadget `1 → (1 + 1) + 1` used in Definition 2.1 (`eq:sn-def`): copies input `a`,
prepares `x_n` via `zSpider 0 2 0`, and XORs the middle pair to output `(a, a ⊕ x_n, x_n)`. -/
@[expose] def spiderNestFork : ZXDiagram 1 ((1 + 1) + 1) :=
  comp (tens (tens (id 1) (xSpider 2 1 0)) (id 1))
    (comp (wire (finCongr (by decide : 2 + 2 = (1 + 2) + 1)))
      (comp (tens (zSpider 1 2 0) (zSpider 0 2 0))
        (wire (finCongr (Nat.add_zero 1)).symm)))

/-- One inductive step of Definition 2.1 (`def:sn`, Eq. `eq:sn-def`): given `s : 1 → n`, produces
`s' : 1 → n + 1` by forking `(a, a ⊕ x_n, x_n)`, applying `(s ⊗ s) ⊗ id 1`, and merging the two
`n`-wire registers with `zMerge n`. -/
@[expose] def spiderNestStep {n : ℕ} (s : ZXDiagram 1 n) : ZXDiagram 1 (n + 1) :=
  comp (tens (zMerge n) (id 1))
    (comp (tens (tens s s) (id 1)) spiderNestFork)

/-- Composition formula for `spiderNestStep`. -/
theorem spiderNestStep_eq_comp {n : ℕ} (s : ZXDiagram 1 n) :
    spiderNestStep s =
      comp (tens (zMerge n) (id 1))
        (comp (tens (tens s s) (id 1)) spiderNestFork) := rfl

/-- **Definition 2.1 (`def:sn`, Eq. `eq:sn-def`)**: the inductive spider-nest maps
`s_n : 1 → n`. -/
@[expose] noncomputable def spiderNestMap : (n : ℕ) → ZXDiagram 1 n
  | 0 => zSpider 1 0 (π / 4)
  | n + 1 => spiderNestStep (spiderNestMap n)

/-- Base case `n = 0` of `spiderNestMap`. -/
theorem spiderNestMap_zero : spiderNestMap 0 = zSpider 1 0 (π / 4) := rfl

/-- Inductive step of `spiderNestMap`. -/
theorem spiderNestMap_succ (n : ℕ) :
    spiderNestMap (n + 1) = spiderNestStep (spiderNestMap n) := rfl

/-- Scalable phase-gadget form of `s_n : 1 → n` (Theorem 2.2):
`(zSpider 1 0 0 ⊗ id n) ∘ D_{snMatrix n}(π / 4) ∘ (id 1 ⊗ zStateLayer n 0)`. -/
@[expose] noncomputable def spiderNestScalable (n : ℕ) : ZXDiagram 1 n :=
  comp (wire (finCongr (Nat.zero_add n)))
    (comp (tens (zSpider 1 0 0) (id n))
      (comp (phaseGadgetDiag (snMatrix n) (π / 4))
        (comp (tens (id 1) (zStateLayer n 0))
          (wire (finCongr (Nat.add_zero 1)).symm))))

/-- Composition formula for `spiderNestScalable`. -/
theorem spiderNestScalable_eq_comp (n : ℕ) :
    spiderNestScalable n =
      comp (wire (finCongr (Nat.zero_add n)))
        (comp (tens (zSpider 1 0 0) (id n))
          (comp (phaseGadgetDiag (snMatrix n) (π / 4))
            (comp (tens (id 1) (zStateLayer n 0))
              (wire (finCongr (Nat.add_zero 1)).symm)))) := rfl

/-- Canonical wire equivalence shifting the first `n` wires of `(n + n)` ahead of `m`:
`Fin (m + (n + n)) ≃ Fin (n + (m + n))`. -/
@[expose] def leftShiftWire (m n : ℕ) : Fin (m + (n + n)) ≃ Fin (n + (m + n)) :=
  ((finCongr (by omega : m + (n + n) = (0 + m) + (n + n))).trans (midSwap 0 m n n)).trans
    (finCongr (by omega : (0 + n) + (m + n) = n + (m + n)))

theorem leftShiftWire_val (m n : ℕ) (k : Fin (m + (n + n))) :
    (leftShiftWire m n k).val =
      if k.val < m then n + k.val
      else if k.val < m + n then k.val - m
      else k.val := by
  simp only [leftShiftWire, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rw [midSwap_val]
  simp only [Fin.val_cast]
  split_ifs <;> omega

/-- Direct Eq. `eq:sn-char` form of `s_n : 1 → n`:
`(id n ⊗ (zEffectLayer (2^n) (π / 4) ∘ arrow (snMatrix n)))` on `a` and `zCopy n ∘ |+⟩^n`. -/
@[expose] noncomputable def spiderNestDirect (n : ℕ) : ZXDiagram 1 n :=
  comp (wire (finCongr (Nat.add_zero n)))
    (comp (tens (id n) (comp (zEffectLayer (2 ^ n) (π / 4)) (arrow (snMatrix n))))
      (comp (wire (leftShiftWire 1 n))
        (comp (tens (id 1) (comp (zCopy n) (zStateLayer n 0)))
          (wire (finCongr (Nat.add_zero 1)).symm))))

/-- Composition formula for `spiderNestDirect`. -/
theorem spiderNestDirect_eq_comp (n : ℕ) :
    spiderNestDirect n =
      comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n) (comp (zEffectLayer (2 ^ n) (π / 4)) (arrow (snMatrix n))))
          (comp (wire (leftShiftWire 1 n))
            (comp (tens (id 1) (comp (zCopy n) (zStateLayer n 0)))
              (wire (finCongr (Nat.add_zero 1)).symm)))) := rfl

/-- `zCopy 1 ≈ zSpider 1 2 0` in `CliffordZXEq`. -/
theorem CliffordZXEq.zCopy_one : CliffordZXEq (zCopy 1) (zSpider 1 2 0) := by
  have hm0 : midSwap 0 0 1 1 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
  have htz := CliffordZXEq.tens_zero_left (zSpider 1 2 0)
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
  rw [h01, h02] at htz
  change CliffordZXEq (comp (wire (midSwap 0 0 1 1)) (tens (id 0) (zSpider 1 2 0))) _
  rw [hm0]
  exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
    (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
      (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))

/-- The `2 × 2` CNOT matrix `[[1, 0], [1, 1]]` over `ZMod 2`. -/
@[expose] def cnotMat : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

/-- `arrow cnotMat ≈ (id 1 ⊗ xSpider 2 1 0) ∘ wire (2 + 1 = 1 + 2) ∘ (zSpider 1 2 0 ⊗ id 1)`. -/
theorem CliffordZXEq.arrow_cnotMat :
    CliffordZXEq (arrow cnotMat)
      (comp (tens (id 1) (xSpider 2 1 0))
        (comp (wire (finCongr (by decide : 2 + 1 = 1 + 2)))
          (tens (zSpider 1 2 0) (id 1)))) := by
  have hrow0 : CliffordZXEq (rowArrow (cnotMat 0))
      (comp (wire (finCongr (Nat.add_zero 1))) (tens (id 1) (zSpider 1 0 0))) := by
    have h00 : cnotMat 0 (Fin.last 1) = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : cnotMat 0 (Fin.castSucc 0) = 1 := by decide
    have hr1 : CliffordZXEq (rowArrow (fun i : Fin 1 ↦ cnotMat 0 i.castSucc)) (id 1) := by
      rw [rowArrow_succ]
      have hl : (fun i : Fin 1 ↦ cnotMat 0 i.castSucc) (Fin.last 0) = 1 := h10
      simp only [hl, ↓reduceIte]
      have hzl := CliffordZXEq.xSpider_zero_left
      have he1 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      rw [he1] at hzl
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hzl
    rw [rowArrow_succ]; simp only [h00, h01, ↓reduceIte]
    exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.tens_cong hr1 (CliffordZXEq.refl _))
  have hrow1 : CliffordZXEq (rowArrow (cnotMat 1)) (xSpider 2 1 0) := by
    have h11 : cnotMat 1 (Fin.last 1) = 1 := by decide
    have h10 : cnotMat 1 (Fin.castSucc 0) = 1 := by decide
    have hr1 : CliffordZXEq (rowArrow (fun i : Fin 1 ↦ cnotMat 1 i.castSucc)) (id 1) := by
      rw [rowArrow_succ]
      have hl : (fun i : Fin 1 ↦ cnotMat 1 i.castSucc) (Fin.last 0) = 1 := h10
      simp only [hl, ↓reduceIte]
      have hzl := CliffordZXEq.xSpider_zero_left
      have he1 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      rw [he1] at hzl
      exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.comp_id _))) hzl
    rw [rowArrow_succ]; simp only [h11, ↓reduceIte]
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.trans (CliffordZXEq.tens_cong hr1 (CliffordZXEq.refl _))
        (CliffordZXEq.id_tens_id 1 1))) (CliffordZXEq.comp_id _)
  have htop1 : CliffordZXEq (arrow (fun i : Fin 1 ↦ cnotMat i.castSucc))
      (rowArrow (cnotMat 0)) := by
    change CliffordZXEq (comp (tens (zEffectLayer 2 0) (rowArrow (cnotMat 0))) (zCopy 2)) _
    have hsp : CliffordZXEq (tens (zEffectLayer 2 0) (rowArrow (cnotMat 0)))
        (comp (tens (id 0) (rowArrow (cnotMat 0))) (tens (zEffectLayer 2 0) (id 2))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
    have htz := CliffordZXEq.tens_zero_left (rowArrow (cnotMat 0))
    have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
    rw [h01] at htz
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) htz)
      (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
    exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.zCopy_delete_left 2)) (CliffordZXEq.comp_id _)
  change CliffordZXEq
    (comp (tens (arrow (fun i : Fin 1 ↦ cnotMat i.castSucc)) (rowArrow (cnotMat 1))) (zCopy 2)) _
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.trans htop1 hrow0) hrow1)
    (CliffordZXEq.zCopy_add 1 1)) ?_
  have h10 : finCongr (Nat.add_zero 1) = Equiv.refl (Fin 1) := by ext i; rfl
  rw [h10]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _))
    (CliffordZXEq.refl _)) ?_
  have hsp : CliffordZXEq (tens (tens (id 1) (zSpider 1 0 0)) (xSpider 2 1 0))
      (comp (tens (id 1) (xSpider 2 1 0))
        (comp (wire (finCongr (by decide : (1 + 0) + 2 = 1 + 2)))
          (tens (tens (id 1) (zSpider 1 0 0)) (id 2)))) := by
    have h1 : CliffordZXEq (tens (tens (id 1) (zSpider 1 0 0)) (xSpider 2 1 0))
        (comp (tens (id (1 + 0)) (xSpider 2 1 0))
          (tens (tens (id 1) (zSpider 1 0 0)) (id 2))) :=
      CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))
    have hw : finCongr (by decide : (1 + 0) + 2 = 1 + 2) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    rw [hw]
    exact CliffordZXEq.trans h1 (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hsp (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  have hnat := CliffordZXEq.midSwap_natural (id 1) (id 1) (zSpider 1 0 0) (id 1)
  have h2id : CliffordZXEq (id 2) (tens (id 1) (id 1)) :=
    CliffordZXEq.symm (CliffordZXEq.id_tens_id 1 1)
  have hwire_out : (midSwap 1 1 0 1).trans (finCongr (by decide : (1 + 0) + 2 = 1 + 2)) =
      (finAddCongr (Equiv.refl (Fin 2)) (finCongr (Nat.zero_add 1))).trans
        (finCongr (by decide : 2 + 1 = 1 + 2)) := by ext i; fin_cases i <;> decide
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) h2id) (CliffordZXEq.refl _))
          (CliffordZXEq.symm hnat))
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.trans (CliffordZXEq.wire_comp_eq hwire_out)
      (CliffordZXEq.symm (CliffordZXEq.wire_comp _ _)))
    (CliffordZXEq.tens_comp _ _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.wire_tens _ _)) (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
  exact CliffordZXEq.tens_cong
    (CliffordZXEq.trans (CliffordZXEq.id_comp _)
      (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id 1 1)
        (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.id_comp _) CliffordZXEq.zCopy_one)))
    (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.refl _) CliffordZXEq.zCopy_one))
      CliffordZXEq.zSpider_delete_left)

/-- `spiderNestFork` factors cleanly as `(arrow cnotMat ⊗ id 1)` on `a` and `zCopy 1 ∘ |+⟩`. -/
theorem CliffordZXEq.spiderNestFork_eq_cnot :
    CliffordZXEq spiderNestFork
      (comp (tens (arrow cnotMat) (id 1))
        (comp (wire (finCongr (by decide : 1 + 2 = 2 + 1)))
          (comp (tens (id 1) (comp (zCopy 1) (zSpider 0 1 0)))
            (wire (finCongr (Nat.add_zero 1)).symm)))) := by
  have hz1 : CliffordZXEq (zSpider 0 2 0) (comp (zCopy 1) (zSpider 0 1 0)) := by
    have h1 : CliffordZXEq (zCopy 1) (zSpider 1 2 0) := by
      have h00 : midSwap 0 0 1 1 = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> decide
      have htz := CliffordZXEq.tens_zero_left (zSpider 1 2 0)
      have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
      have h02 : finCongr (Nat.zero_add 2) = Equiv.refl (Fin 2) := by ext i; fin_cases i <;> rfl
      rw [h01, h02] at htz
      change CliffordZXEq (comp (wire (midSwap 0 0 1 1)) (tens (id 0) (zSpider 1 2 0))) _
      rw [h00]
      exact CliffordZXEq.trans (CliffordZXEq.id_comp _)
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
          (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))
    exact CliffordZXEq.trans CliffordZXEq.zSpider_zero_two_eq
      (CliffordZXEq.comp_cong (CliffordZXEq.symm h1) (CliffordZXEq.refl _))
  -- Expand `arrow cnotMat` on RHS and match wire-for-wire
  refine CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong CliffordZXEq.arrow_cnotMat
      (CliffordZXEq.symm (CliffordZXEq.id_comp _))) (CliffordZXEq.refl _)) ?_)
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (tens (id 1) (xSpider 2 1 0))
      (comp (wire (finCongr (by decide : 2 + 1 = 1 + 2))) (tens (zSpider 1 2 0) (id 1)))
      (id 1) (id 1))) (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.symm (CliffordZXEq.id_comp _)))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (wire (finCongr (by decide : 2 + 1 = 1 + 2))) (tens (zSpider 1 2 0) (id 1)) (id 1) (id 1)))
    (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _)
    (CliffordZXEq.comp_assoc _ _ _)) ?_
  have hta := CliffordZXEq.tens_assoc (zSpider 1 2 0) (id 1) (id 1)
  have h211 : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by
    ext i; fin_cases i <;> rfl
  have h111 : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by
    ext i; fin_cases i <;> rfl
  rw [h211, h111] at hta
  have hta' : CliffordZXEq
      (comp (tens (tens (zSpider 1 2 0) (id 1)) (id 1))
        (wire (finCongr (by decide : 1 + 2 = 2 + 1))))
      (tens (zSpider 1 2 0) (id 2) : ZXDiagram 3 4) := by
    have hfc : finCongr (by decide : 1 + 2 = 2 + 1) = Equiv.refl (Fin 3) := by
      ext i; fin_cases i <;> decide
    rw [hfc]
    exact CliffordZXEq.trans (CliffordZXEq.comp_id _)
      (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans hta (CliffordZXEq.trans (CliffordZXEq.comp_id _)
          (CliffordZXEq.tens_cong (CliffordZXEq.refl _) (CliffordZXEq.id_tens_id 1 1)))))
  have hw_eq : finAddCongr (finCongr (by decide : 2 + 1 = 1 + 2)) (Equiv.refl (Fin 1)) =
      finCongr (by decide : 2 + 2 = (1 + 2) + 1) := by ext i; fin_cases i <;> decide
  rw [hw_eq]
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong hta' (CliffordZXEq.refl _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
  exact CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
    (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
      (CliffordZXEq.trans (CliffordZXEq.id_comp _) (CliffordZXEq.symm hz1)))

/-- Equivalence between the two scalable presentations of `s_n`:
`spiderNestScalable n ≈ spiderNestDirect n`. -/
theorem CliffordZXEq.spiderNestScalable_eq_direct (n : ℕ) :
    CliffordZXEq (spiderNestScalable n) (spiderNestDirect n) := by
  let g := comp (zEffectLayer (2 ^ n) (π / 4)) (arrow (snMatrix n))
  have h1n : finCongr (Nat.add_zero (1 + n)) = Equiv.refl (Fin (1 + n)) := by ext i; rfl
  have hn0 : finCongr (Nat.add_zero n) = Equiv.refl (Fin n) := by ext i; rfl
  have h01 : finCongr (Nat.zero_add 1) = Equiv.refl (Fin 1) := by ext i; fin_cases i; rfl
  have hnat := CliffordZXEq.midSwap_natural (zSpider 1 0 0) (id 1) (id n) (id n)
  let F : ZXDiagram (1 + n) n :=
    comp (wire (finCongr (Nat.zero_add n))) (tens (zSpider 1 0 0) (id n))
  have htop : CliffordZXEq
      (comp F (tens (id (1 + n)) g : ZXDiagram ((1 + n) + (1 + n)) ((1 + n) + 0)))
      (comp (wire (finCongr (Nat.add_zero n)))
        (comp (tens (id n) g : ZXDiagram (n + (1 + n)) (n + 0))
          (comp (wire (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (1 + n)))))
            (tens (tens (zSpider 1 0 0) (id n)) (tens (id 1) (id n)))))) := by
    have htz := CliffordZXEq.tens_zero_right F
    rw [hn0, h1n] at htz; rw [hn0]
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _))
        (CliffordZXEq.trans htz (CliffordZXEq.comp_id _)))) (CliffordZXEq.refl _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _)
      (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.trans
      (CliffordZXEq.tens_comp (id n) F g (id (1 + n)))
      (CliffordZXEq.tens_cong (CliffordZXEq.id_comp _) (CliffordZXEq.comp_id _)))) ?_
    refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
    refine CliffordZXEq.trans (CliffordZXEq.tens_cong (CliffordZXEq.refl F)
      (CliffordZXEq.symm (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.id_tens_id 1 n) |>.trans (CliffordZXEq.comp_id _)))) ?_
    refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.tens_comp
      (wire (finCongr (Nat.zero_add n))) (tens (zSpider 1 0 0) (id n))
      (id (1 + n)) (tens (id 1) (id n)))) ?_
    exact CliffordZXEq.comp_cong (CliffordZXEq.wire_tens _ _) (CliffordZXEq.refl _)
  have hw_eq : (finCongr (by omega : 1 + (n + n) = (0 + 1) + (n + n))).trans
      ((midSwap 0 1 n n).trans
        (finAddCongr (finCongr (Nat.zero_add n)) (Equiv.refl (Fin (1 + n))))) =
      leftShiftWire 1 n := by
    apply Equiv.ext; intro k; apply Fin.ext
    rw [leftShiftWire_val]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finAddCongr_val]
    set x := midSwap 0 1 n n (Fin.cast (by omega) k)
    have hx : x.val = _ := midSwap_val 0 1 n n (Fin.cast (by omega) k)
    simp only [Fin.val_cast] at hx
    split_ifs at hx <;> (try omega) <;>
      (split_ifs <;> (try simp only [Equiv.refl_apply]) <;> omega)
  rw [spiderNestScalable, phaseGadgetDiag_eq_comp, h1n]
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.comp_cong (CliffordZXEq.id_comp _) (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl F)
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong htop
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong (CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.zCopy_add 1 n) (CliffordZXEq.refl _))
        (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))
          (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
            (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
              (CliffordZXEq.tens_cong (CliffordZXEq.comp_id _) (CliffordZXEq.refl _))))))
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.comp_cong (CliffordZXEq.refl _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
      (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _)
          (CliffordZXEq.comp_cong (CliffordZXEq.symm hnat) (CliffordZXEq.refl _)))
        (CliffordZXEq.refl _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) (CliffordZXEq.refl _))
      (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)))) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
  refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.wire_comp _ _)
    (CliffordZXEq.comp_cong
      (CliffordZXEq.trans (CliffordZXEq.tens_comp _ _ _ _)
        (CliffordZXEq.tens_cong
          (by
            have hdl := CliffordZXEq.zSpider_delete_left
            rw [h01] at hdl
            exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
              CliffordZXEq.zCopy_one)
              (CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) hdl))
          (CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.id_tens_id n n)
            (CliffordZXEq.refl _)) (CliffordZXEq.id_comp _))))
      (CliffordZXEq.refl _))) ?_
  refine CliffordZXEq.comp_cong ?_ (CliffordZXEq.refl _)
  have hcast : wire (finCongr (by omega : 1 + (n + n) = (0 + 1) + (n + n))) =
      id (0 + 1 + (n + n)) :=
    congrArg wire (by ext i; rfl)
  refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_id _)) ?_
  rw [← hcast]
  exact CliffordZXEq.wire_comp_eq hw_eq

/-! ### 3. Theorem 2.2 (`thm:sn-char`, Eq. `eq:sn-char`) -/

/-- Matrix identity powering the inductive step of Theorem 2.2: splitting `(a, x, x_n)` via
`cnotMat ⊗ vstack 1 1` and applying `snMatrix n ⊗ snMatrix n` gives `snMatrix (n + 1)` (up to the
canonical `2^n + 2^n = 2^(n + 1)` row reindex). -/
theorem snMatrix_step_eq (n : ℕ) :
    let e_in : Fin (1 + (n + 1)) ≃ Fin ((1 + 1) + n) :=
      (finAddCongr (Equiv.refl (Fin 1)) (blockSwap n 1)).trans
        (finCongr (Nat.add_assoc 1 1 n).symm)
    let e_row : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ n + 2 ^ n) :=
      finCongr (by rw [pow_succ]; omega)
    blockDiag (snMatrix n) (snMatrix n) * permMatrix (midSwap 1 1 n n) *
      blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1) * permMatrix e_in =
      permMatrix e_row * snMatrix (n + 1) := by
  intro e_in e_row
  -- Verify equality by checking action on every column vector `v : Fin (1 + (n + 1)) → ZMod 2`
  have hmulVec : ∀ v : Fin (1 + (n + 1)) → ZMod 2,
      (blockDiag (snMatrix n) (snMatrix n) * permMatrix (midSwap 1 1 n n) *
        blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1) * permMatrix e_in) *ᵥ v =
      (permMatrix e_row * snMatrix (n + 1)) *ᵥ v := by
    intro v
    have hrow_in : ∀ (w : Fin ((1 + 1) + n) → ZMod 2) (r : Fin (2 ^ n)),
        let a := w (Fin.castAdd n (0 : Fin 2))
        let xn := w (Fin.castAdd n (1 : Fin 2))
        let x : Fin n → ZMod 2 := fun j ↦ w (Fin.natAdd 2 j)
        ((blockDiag (snMatrix n) (snMatrix n) * permMatrix (midSwap 1 1 n n) *
          blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)) *ᵥ w)
            (Fin.castAdd (2 ^ n) r) = a + bitstringMatrix n r ⬝ᵥ x ∧
        ((blockDiag (snMatrix n) (snMatrix n) * permMatrix (midSwap 1 1 n n) *
          blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)) *ᵥ w)
            (Fin.natAdd (2 ^ n) r) = a + xn + bitstringMatrix n r ⬝ᵥ x := by
      intro w r a xn x
      set u1 := blockDiag cnotMat
        (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) (1 : Matrix (Fin n) (Fin n) (ZMod 2))) *ᵥ w
      have hu1_0 : u1 (Fin.castAdd (n + n) (0 : Fin 2)) = a := by
        dsimp only [u1]; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hL : (∑ i : Fin 2, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.castAdd (n + n) 0) (Fin.castAdd n i) * w (Fin.castAdd n i)) = a := by
          rw [Fin.sum_univ_two]
          simp [cnotMat, a]
        have hR : (∑ j : Fin n, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.castAdd (n + n) 0) (Fin.natAdd 2 j) * w (Fin.natAdd 2 j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
        rw [hL, hR, add_zero]
      have hu1_1 : u1 (Fin.castAdd (n + n) (1 : Fin 2)) = a + xn := by
        dsimp only [u1]; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hL : (∑ i : Fin 2, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.castAdd (n + n) 1) (Fin.castAdd n i) * w (Fin.castAdd n i)) = a + xn := by
          rw [Fin.sum_univ_two]
          simp [cnotMat, a, xn]
        have hR : (∑ j : Fin n, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.castAdd (n + n) 1) (Fin.natAdd 2 j) * w (Fin.natAdd 2 j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
        rw [hL, hR, add_zero]
      have hu1_xL : ∀ j : Fin n, u1 (Fin.natAdd 2 (Fin.castAdd n j)) = x j := by
        intro j
        dsimp only [u1]; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hL : (∑ i : Fin 2, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.natAdd 2 (Fin.castAdd n j)) (Fin.castAdd n i) * w (Fin.castAdd n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_; simp
        have hR : (∑ t : Fin n, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.natAdd 2 (Fin.castAdd n j)) (Fin.natAdd 2 t) * w (Fin.natAdd 2 t)) = x j := by
          rw [Finset.sum_eq_single j]
          · simp [x]
          · intro t _ ht; simp [Ne.symm ht]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, zero_add]
      have hu1_xR : ∀ j : Fin n, u1 (Fin.natAdd 2 (Fin.natAdd n j)) = x j := by
        intro j
        dsimp only [u1]; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hL : (∑ i : Fin 2, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.natAdd 2 (Fin.natAdd n j)) (Fin.castAdd n i) * w (Fin.castAdd n i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_; simp
        have hR : (∑ t : Fin n, blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1)
            (Fin.natAdd 2 (Fin.natAdd n j)) (Fin.natAdd 2 t) * w (Fin.natAdd 2 t)) = x j := by
          rw [Finset.sum_eq_single j]
          · rw [blockDiag_natAdd_natAdd, vstack_natAdd]; simp [x]
          · intro t _ ht
            rw [blockDiag_natAdd_natAdd, vstack_natAdd]; simp [Ne.symm ht]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL, hR, zero_add]
      set u2 := permMatrix (midSwap 1 1 n n) *ᵥ u1
      have hu2 : ∀ k, u2 k = u1 ((midSwap 1 1 n n).symm k) := by
        intro k; dsimp only [u2]; rw [permMatrix_mulVec]; rfl
      have hm_symm := midSwap_symm 1 1 n n
      have hmid_0 : (midSwap 1 1 n n).symm (Fin.castAdd (1 + n) (Fin.castAdd n 0)) =
          Fin.castAdd (n + n) (0 : Fin 2) := by
        apply Fin.ext; rw [hm_symm, midSwap_val]; simp
      have hmid_1 : (midSwap 1 1 n n).symm (Fin.natAdd (1 + n) (Fin.castAdd n 0)) =
          Fin.castAdd (n + n) (1 : Fin 2) := by
        apply Fin.ext; rw [hm_symm, midSwap_val]
        simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, Fin.val_one]
        split_ifs <;> omega
      have hmid_xL : ∀ j : Fin n,
          (midSwap 1 1 n n).symm (Fin.castAdd (1 + n) (Fin.natAdd 1 j)) =
            Fin.natAdd 2 (Fin.castAdd n j) := by
        intro j; apply Fin.ext; rw [hm_symm, midSwap_val]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        split_ifs <;> omega
      have hmid_xR : ∀ j : Fin n,
          (midSwap 1 1 n n).symm (Fin.natAdd (1 + n) (Fin.natAdd 1 j)) =
            Fin.natAdd 2 (Fin.natAdd n j) := by
        intro j; apply Fin.ext; rw [hm_symm, midSwap_val]
        simp only [Fin.val_natAdd]
        split_ifs <;> omega
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (blockDiag (snMatrix n) (snMatrix n) *ᵥ u2) (Fin.castAdd (2 ^ n) r) = _ ∧
        (blockDiag (snMatrix n) (snMatrix n) *ᵥ u2) (Fin.natAdd (2 ^ n) r) = _
      constructor
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hR : (∑ j : Fin (1 + n), blockDiag (snMatrix n) (snMatrix n)
            (Fin.castAdd (2 ^ n) r) (Fin.natAdd (1 + n) j) * u2 (Fin.natAdd (1 + n) j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [blockDiag_castAdd_natAdd]; simp
        rw [hR, add_zero, Fin.sum_univ_add, Fin.sum_univ_one]
        simp only [blockDiag_castAdd_castAdd, hu2, hmid_0, hmid_xL, hu1_0, hu1_xL]
        simp [snMatrix, dotProduct]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
        have hL : (∑ j : Fin (1 + n), blockDiag (snMatrix n) (snMatrix n)
            (Fin.natAdd (2 ^ n) r) (Fin.castAdd (1 + n) j) * u2 (Fin.castAdd (1 + n) j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [blockDiag_natAdd_castAdd]; simp
        rw [hL, zero_add, Fin.sum_univ_add, Fin.sum_univ_one]
        simp only [blockDiag_natAdd_natAdd, hu2, hmid_1, hmid_xR, hu1_1, hu1_xR]
        simp [snMatrix, dotProduct]
    -- Apply `hrow_in` to `w := permMatrix e_in *ᵥ v`
    rw [← Matrix.mulVec_mulVec v
      (blockDiag (snMatrix n) (snMatrix n) * permMatrix (midSwap 1 1 n n) *
        blockDiag cnotMat (vstack (1 : Matrix (Fin n) (Fin n) (ZMod 2)) 1))
      (permMatrix e_in)]
    set w := permMatrix e_in *ᵥ v
    have hw_eval : ∀ k, w k = v (e_in.symm k) := fun k ↦ by
      dsimp only [w]; rw [permMatrix_mulVec]; rfl
    have he_0 : e_in.symm (Fin.castAdd n (0 : Fin 2)) = Fin.castAdd (n + 1) 0 := by
      apply e_in.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp only [e_in, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finAddCongr_val]; simp
    have he_1 : e_in.symm (Fin.castAdd n (1 : Fin 2)) = Fin.natAdd 1 (Fin.last n) := by
      apply e_in.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [e_in, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finAddCongr_val]
      have h1 : ¬ (Fin.natAdd 1 (Fin.last n)).val < 1 := by simp
      simp only [h1, ↓reduceDIte]
      rw [blockSwap_val]
      simp only [Fin.val_natAdd, Fin.val_last, Fin.val_castAdd, Fin.val_one]
      split_ifs <;> omega
    have he_x : ∀ j : Fin n, e_in.symm (Fin.natAdd 2 j) = Fin.natAdd 1 j.castSucc := by
      intro j
      apply e_in.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [e_in, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finAddCongr_val]
      have h1 : ¬ (Fin.natAdd 1 j.castSucc).val < 1 := by simp
      simp only [h1, ↓reduceDIte]
      rw [blockSwap_val]
      simp only [Fin.val_natAdd, Fin.val_castSucc]
      split_ifs <;> omega
    ext idx
    rw [← Matrix.mulVec_mulVec v (permMatrix e_row) (snMatrix (n + 1)), permMatrix_mulVec]
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) idx
    · rw [(hrow_in w r).1]
      simp only [Function.comp_apply, hw_eval, he_0, he_x]
      have hidx : (e_row.symm (Fin.castAdd (2 ^ n) r)).val = r.val := by
        simp [e_row]
      conv_rhs => rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one,
        Fin.sum_univ_castSucc]
      simp only [snMatrix, hstack_castAdd, hstack_natAdd, Matrix.of_apply, one_mul,
        bitstringMatrix, hidx, Fin.val_castSucc, Fin.val_last, testBit_lt_pow_two r.isLt,
        Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, dotProduct]
    · rw [(hrow_in w r).2]
      simp only [Function.comp_apply, hw_eval, he_0, he_1, he_x]
      have hidx : (e_row.symm (Fin.natAdd (2 ^ n) r)).val = 2 ^ n + r.val := by
        simp [e_row]; omega
      conv_rhs => rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one,
        Fin.sum_univ_castSucc]
      simp only [snMatrix, hstack_castAdd, hstack_natAdd, Matrix.of_apply, one_mul,
        bitstringMatrix, hidx, Fin.val_castSucc, Fin.val_last, testBit_add_pow_two_eq r.isLt,
        ↓reduceIte, dotProduct]
      have hsum : (∑ x : Fin n, (if Nat.testBit (2 ^ n + r.val) x.val = true then (1 : ZMod 2)
          else 0) * v (Fin.natAdd 1 x.castSucc)) =
          ∑ x : Fin n, (if Nat.testBit r.val x.val = true then (1 : ZMod 2) else 0) *
            v (Fin.natAdd 1 x.castSucc) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [testBit_add_pow_two_lt r.isLt j.isLt]
      rw [hsum]; ring
  ext i j
  have h := congrFun (hmulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h


end ZXDiagram

end Papers.arxiv_2404_07828
