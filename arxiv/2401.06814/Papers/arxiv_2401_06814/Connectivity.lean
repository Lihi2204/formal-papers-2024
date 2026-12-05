module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnauld Mesinga Mwafise, Gi-Sang Cheon,
   Hong Joon Choi, Samuele Giraudo, "Operad Structure of Poset Matrices", arXiv:2401.06814,
   https://arxiv.org/abs/2401.06814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2401_06814.BoxOperad
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FinCases

/-!
# Connectivity, Disconnected Decompositions, Subposet Characterizations, and Pascal Matrices

Connectivity criteria under modular partial composition $\square_i$, block-diagonal and
constant-insertion decompositions of disconnected poset matrices, subposet and autonomous-interval
characterizations of $\square_i$, and binary Pascal poset matrices from *Operad Structure of Poset
Matrices* (`arXiv:2401.06814`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetBox_iff`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetBox_iff_of_two_le`,
  `Papers.arxiv_2401_06814.forall_isDisconnectedPosetMatrix_posetBox_iff_of_two_le`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetBox_iff_of_connected_right`,
  `Papers.arxiv_2401_06814.counterexample_thm211`.
* `Papers.arxiv_2401_06814.PosetMatrix.blockDiag`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_blockDiag`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetIns010`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetIns000`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetIns001`,
  `Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetIns100`,
  `Papers.arxiv_2401_06814.blockDiag_heq_posetIns000`,
  `Papers.arxiv_2401_06814.exists_isPermEquivalent_posetIns000_of_isDisconnected`,
  `Papers.arxiv_2401_06814.counterexample_lem212_boundary_001`,
  `Papers.arxiv_2401_06814.counterexample_lem212_boundary_100`,
  `Papers.arxiv_2401_06814.interleavedDisconn4`,
  `Papers.arxiv_2401_06814.counterexample_lem212_literal_subset`.
* `Papers.arxiv_2401_06814.midOrderEmb`, `Papers.arxiv_2401_06814.outerOrderEmb`,
  `Papers.arxiv_2401_06814.posetBox_subposet_midOrderEmb`,
  `Papers.arxiv_2401_06814.posetBox_subposet_outerOrderEmb`,
  `Papers.arxiv_2401_06814.isSubposetMatrix_right_posetBox`,
  `Papers.arxiv_2401_06814.isSubposetMatrix_left_posetBox`,
  `Papers.arxiv_2401_06814.IsAutonomousInterval`,
  `Papers.arxiv_2401_06814.eq_posetBox_iff_autonomous_interval`,
  `Papers.arxiv_2401_06814.counterexample_thm213_converse`,
  `Papers.arxiv_2401_06814.fenceN4`,
  `Papers.arxiv_2401_06814.counterexample_thm213_converse_connected`,
  `Papers.arxiv_2401_06814.example214A`, `Papers.arxiv_2401_06814.example214B`,
  `Papers.arxiv_2401_06814.example214C`.
* `Papers.arxiv_2401_06814.binaryPascalMatrix`,
  `Papers.arxiv_2401_06814.choose_mod_two_eq_one_iff`,
  `Papers.arxiv_2401_06814.isPosetMatrix_binaryPascalMatrix`,
  `Papers.arxiv_2401_06814.binaryPascalPosetMatrix`,
  `Papers.arxiv_2401_06814.binaryPascalPoset_two_pow_orderIso_finset`,
  `Papers.arxiv_2401_06814.exists_orderEmbedding_binaryPascalMatrix`,
  `Papers.arxiv_2401_06814.exists_orderEmbedding_binaryPascalPoset`,
  `Papers.arxiv_2401_06814.binaryPascalMinor`,
  `Papers.arxiv_2401_06814.binaryPascalPosetMatrix_eq_posetBox`,
  `Papers.arxiv_2401_06814.binaryPascalPosetMatrix_heq_posetBox`.

## Source correspondence

* Section 2, Theorem 2.11 `\label{dpm}` (lines 769–771): `isDisconnectedPosetMatrix_posetBox_iff`,
  `isDisconnectedPosetMatrix_posetBox_iff_of_two_le`,
  `forall_isDisconnectedPosetMatrix_posetBox_iff_of_two_le`,
  `isDisconnectedPosetMatrix_posetBox_iff_of_connected_right`, `counterexample_thm211`.
* Section 2, Lemma 2.12 `\label{dpmops}` (lines 773–820): `PosetMatrix.blockDiag`,
  `isDisconnectedPosetMatrix_blockDiag`, `isDisconnectedPosetMatrix_posetIns010`,
  `isDisconnectedPosetMatrix_posetIns000`, `isDisconnectedPosetMatrix_posetIns001`,
  `isDisconnectedPosetMatrix_posetIns100`, `blockDiag_heq_posetIns000`,
  `exists_isPermEquivalent_posetIns000_of_isDisconnected`,
  `counterexample_lem212_boundary_001`, `counterexample_lem212_boundary_100`,
  `interleavedDisconn4`, `counterexample_lem212_literal_subset`.
* Section 2, Theorem 2.13 `\label{inputoutputposet}` & Example 2.14 (lines 824–862):
  `midOrderEmb`, `outerOrderEmb`, `posetBox_subposet_midOrderEmb`,
  `posetBox_subposet_outerOrderEmb`, `isSubposetMatrix_right_posetBox`,
  `isSubposetMatrix_left_posetBox`, `IsAutonomousInterval`,
  `eq_posetBox_iff_autonomous_interval`, `counterexample_thm213_converse`, `fenceN4`,
  `counterexample_thm213_converse_connected`, `example214A`–`example214C`.
* Section 2, Binary Pascal matrices & Corollary 2.15 (lines 864–867): `binaryPascalMatrix`,
  `choose_mod_two_eq_one_iff`, `isPosetMatrix_binaryPascalMatrix`, `binaryPascalPosetMatrix`,
  `binaryPascalPoset_two_pow_orderIso_finset`, `exists_orderEmbedding_binaryPascalMatrix`,
  `exists_orderEmbedding_binaryPascalPoset`, `binaryPascalMinor`,
  `binaryPascalPosetMatrix_eq_posetBox`, `binaryPascalPosetMatrix_heq_posetBox`.

## Formalization Notes

* In Theorem 2.11 (`\label{dpm}`, lines 769–771), at $n = 1$ the identity poset matrix $A = [1]$
  is connected while $[1] \square_1 I_2 = I_2$ is disconnected for all $i \in [1]$
  (`counterexample_thm211`). The general equivalence is `IsDisconnectedPosetMatrix (posetBox A i B)
  ↔ IsDisconnectedPosetMatrix A ∨ (n = 1 ∧ IsDisconnectedPosetMatrix B)`
  (`isDisconnectedPosetMatrix_posetBox_iff`), which simplifies to `IsDisconnectedPosetMatrix A`
  whenever $n \ge 2$ (`isDisconnectedPosetMatrix_posetBox_iff_of_two_le`).
* In Lemma 2.12 (`\label{dpmops}`, lines 773–820), at the boundary indices $i = 1$ for
  $\circ^{001}_i$ and $i = r$ for $\circ^{100}_i$ the empty top-left or bottom-right block yields
  connected chains (`counterexample_lem212_boundary_001`, `counterexample_lem212_boundary_100`),
  requiring $i > 1$ (`0 < i.1`) and $i < r$ (`i.1 + 1 < r`); conversely, disconnected matrices
  whose components have interleaved labels are not literal constant-block insertions
  (`counterexample_lem212_literal_subset`), but every disconnected poset matrix is permutation
  equivalent to an insertion $A \circ^{000}_i B$
  (`exists_isPermEquivalent_posetIns000_of_isDisconnected`).
* In Theorem 2.13 (`\label{inputoutputposet}`, lines 824–834), having $A$ and $B$ as subposet
  matrices of $C_{n+m-1}$ does not suffice for $C_{n+m-1} = A \square_i B$ even when $n, m \ge 2$
  and $A, B, C$ are connected (`counterexample_thm213_converse`,
  `counterexample_thm213_converse_connected`); exact equality holds iff $[i, i + m)$ is an
  autonomous interval with induced subposet $B$ and quotient subposet $A$
  (`eq_posetBox_iff_autonomous_interval`).
-/

public section

namespace Papers.arxiv_2401_06814

open scoped Matrix

/-! ### 1. Connectivity under Modular Partial Composition (`\square_i`) -/

/-- Order embedding `Fin m ↪o Fin (n + m - 1)` mapping `c ↦ i.1 + c.1` onto the substituted middle
interval `[i, i + m)`. -/
@[expose] def midOrderEmb {n : ℕ} (i : Fin n) (m : ℕ) : Fin m ↪o Fin (n + m - 1) :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨i.1 + c.1, by omega⟩) fun _ _ h ↦ by
    rw [Fin.lt_def]; dsimp; exact Nat.add_lt_add_left h i.1

@[simp, grind =] theorem midOrderEmb_apply {n : ℕ} (i : Fin n) (m : ℕ) (c : Fin m) :
    midOrderEmb i m c = ⟨i.1 + c.1, by omega⟩ := rfl

/-- Order embedding `Fin n ↪o Fin (n + m - 1)` (`1 ≤ m`) selecting `{0, …, i}` and the shifted
suffix `{i + m, …, n + m - 2}`, forming an order-preserving section of `boxProj i m`. -/
@[expose] def outerOrderEmb {n m : ℕ} (i : Fin n) (hm : 1 ≤ m) : Fin n ↪o Fin (n + m - 1) :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ if x.1 ≤ i.1 then ⟨x.1, by omega⟩ else ⟨x.1 + m - 1, by omega⟩)
    fun a b hab ↦ by
      have hab' : a.1 < b.1 := hab
      rw [Fin.lt_def]; dsimp; split_ifs <;> dsimp <;> omega

@[simp] theorem outerOrderEmb_apply_of_le {n m : ℕ} (i : Fin n) (hm : 1 ≤ m) {x : Fin n}
    (hx : x.1 ≤ i.1) : outerOrderEmb i hm x = ⟨x.1, by omega⟩ := by
  change (if x.1 ≤ i.1 then _ else _) = _; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp] theorem outerOrderEmb_apply_of_gt {n m : ℕ} (i : Fin n) (hm : 1 ≤ m) {x : Fin n}
    (hx : i.1 < x.1) : outerOrderEmb i hm x = ⟨x.1 + m - 1, by omega⟩ := by
  change (if x.1 ≤ i.1 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]

@[simp] theorem boxProj_outerOrderEmb {n m : ℕ} (i : Fin n) (hm : 1 ≤ m) (x : Fin n) :
    boxProj i m (outerOrderEmb i hm x) = x := by
  apply Fin.ext; rw [boxProj_val_eq_if]
  by_cases hx : x.1 ≤ i.1
  · rw [outerOrderEmb_apply_of_le i hm hx]; dsimp; split_ifs <;> omega
  · rw [outerOrderEmb_apply_of_gt i hm (lt_of_not_ge hx)]; dsimp; split_ifs <;> omega

private theorem outerOrderEmb_not_mid_of_ne {n m : ℕ} (i : Fin n) (hm : 1 ≤ m) {k : Fin n}
    (hk : k ≠ i) : ¬ (i.1 ≤ (outerOrderEmb i hm k).1 ∧ (outerOrderEmb i hm k).1 < i.1 + m) := by
  have hkval : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
  by_cases hle : k.1 ≤ i.1
  · rw [outerOrderEmb_apply_of_le i hm hle]; dsimp; omega
  · rw [outerOrderEmb_apply_of_gt i hm (lt_of_not_ge hle)]; dsimp; omega

private theorem boxProj_eq_self_iff_mid {n m : ℕ} (i : Fin n) (x : Fin (n + m - 1)) :
    boxProj i m x = i ↔ i.1 ≤ x.1 ∧ x.1 < i.1 + m := by
  rw [Fin.ext_iff, boxProj_val_eq_if]; split_ifs <;> omega

private theorem eq_of_boxProj_eq_of_ne {n m : ℕ} (i : Fin n) {x y : Fin (n + m - 1)}
    (hxy : boxProj i m x = boxProj i m y) (hxi : boxProj i m x ≠ i) : x = y := by
  apply Fin.ext
  have hval : (boxProj i m x).1 = (boxProj i m y).1 := congr_arg Fin.val hxy
  have hne : (boxProj i m x).1 ≠ i.1 := fun h ↦ hxi (Fin.ext h)
  rw [boxProj_val_eq_if] at hne; rw [boxProj_val_eq_if, boxProj_val_eq_if] at hval
  split_ifs at hne hval <;> omega

private theorem isDisconnectedPosetMatrix_congr_heq {n₁ n₂ : ℕ} {M₁ : PosetMatrix n₁}
    {M₂ : PosetMatrix n₂} (hn : n₁ = n₂) (hM : M₁ ≍ M₂) :
    IsDisconnectedPosetMatrix M₁ ↔ IsDisconnectedPosetMatrix M₂ := by
  subst hn; cases eq_of_heq hM; rfl

/-- Complete characterization of disconnectedness of `posetBox A i B` for `1 ≤ m`: `A □_i B` is
disconnected iff `A` is disconnected or `n = 1` and `B` is disconnected. -/
theorem isDisconnectedPosetMatrix_posetBox_iff {n m : ℕ} (hm : 1 ≤ m)
    (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsDisconnectedPosetMatrix (posetBox A i B) ↔
      IsDisconnectedPosetMatrix A ∨ (n = 1 ∧ IsDisconnectedPosetMatrix B) := by
  have hn_pos : 1 ≤ n := by have := i.2; omega
  rcases eq_or_lt_of_le hn_pos with h1 | hn2
  · have hn1 : n = 1 := h1.symm; subst hn1
    rw [Subsingleton.elim A PosetMatrix.idOne, Subsingleton.elim i ⟨0, Nat.one_pos⟩]
    have hnotA : ¬ IsDisconnectedPosetMatrix PosetMatrix.idOne := isConnectedPosetMatrix_idOne
    rw [isDisconnectedPosetMatrix_congr_heq (by omega : 1 + m - 1 = m) (idOne_posetBox hm B)]
    simp [hnotA]
  · simp only [show n ≠ 1 by omega, false_and, or_false]
    refine ⟨fun ⟨S, hS_ne, hS_univ, hS_sep⟩ ↦ ?_, fun ⟨α, ⟨k₀, hk₀⟩, hα_univ, hα_sep⟩ ↦ ?_⟩
    · by_contra hA_conn
      have hex_comp : ∃ k : Fin n, k ≠ i ∧ (A k i = 1 ∨ A i k = 1) := by
        by_contra! hall
        refine hA_conn ⟨{i}, Finset.singleton_nonempty i, ?_, fun a ha b hb ↦ ?_⟩
        · intro huniv
          let j₀ : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hj₀ : j₀ = i := Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ j₀)
          have hj₀_val : j₀.1 = i.1 := congr_arg Fin.val hj₀
          dsimp [j₀] at hj₀_val; split_ifs at hj₀_val <;> dsimp at hj₀_val <;> omega
        · rw [Finset.mem_singleton] at ha hb; subst a
          obtain ⟨h1, h2⟩ := hall b hb
          exact ⟨(A.apply_eq_zero_or_one b i).resolve_right h1,
            (A.apply_eq_zero_or_one i b).resolve_right h2⟩
      obtain ⟨k, hki, hk_comp⟩ := hex_comp
      let k' : Fin (n + m - 1) := outerOrderEmb i hm k
      have hk'_proj : boxProj i m k' = k := boxProj_outerOrderEmb i hm k
      have hk'_out : ¬ (i.1 ≤ k'.1 ∧ k'.1 < i.1 + m) := outerOrderEmb_not_mid_of_ne i hm hki
      have hmid_mem : ∀ x : Fin (n + m - 1), i.1 ≤ x.1 ∧ x.1 < i.1 + m → (x ∈ S ↔ k' ∈ S) := by
        intro x ⟨hx₁, hx₂⟩
        have hx_proj : boxProj i m x = i := boxProj_eq_self_of_mid i m hx₁ hx₂
        have hkx : posetBox A i B k' x = A k i := by
          rw [posetBox_apply_of_not_mid A i B (by omega), hk'_proj, hx_proj]
        have hxk : posetBox A i B x k' = A i k := by
          rw [posetBox_apply_of_not_mid A i B (by omega), hx_proj, hk'_proj]
        constructor
        · intro hxS; by_contra hk'S
          obtain ⟨h0a, h0b⟩ := hS_sep x hxS k' hk'S
          rw [hkx] at h0a; rw [hxk] at h0b; omega
        · intro hk'S; by_contra hxS
          obtain ⟨h0a, h0b⟩ := hS_sep k' hk'S x hxS
          rw [hxk] at h0a; rw [hkx] at h0b; omega
      have hfiber : ∀ x y : Fin (n + m - 1), boxProj i m x = boxProj i m y → (x ∈ S ↔ y ∈ S) := by
        intro x y hxy
        by_cases hxi : boxProj i m x = i
        · have hyi : boxProj i m y = i := hxy.symm.trans hxi
          exact (hmid_mem x ((boxProj_eq_self_iff_mid i x).mp hxi)).trans
            (hmid_mem y ((boxProj_eq_self_iff_mid i y).mp hyi)).symm
        · rw [eq_of_boxProj_eq_of_ne i hxy hxi]
      let α : Finset (Fin n) := S.image (boxProj i m)
      have hmem_α : ∀ x : Fin (n + m - 1), boxProj i m x ∈ α ↔ x ∈ S := fun x ↦ by
        simp only [α, Finset.mem_image]
        exact ⟨fun ⟨z, hzS, hzx⟩ ↦ (hfiber x z hzx.symm).mpr hzS, fun hxS ↦ ⟨x, hxS, rfl⟩⟩
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (n + m - 1), y₀ ∉ S := by
        by_contra! hall; exact hS_univ (Finset.eq_univ_iff_forall.mpr hall)
      refine hA_conn ⟨α, hS_ne.image _,
        fun huniv ↦ hy₀ ((hmem_α y₀).mp (huniv ▸ Finset.mem_univ _)), fun a ha b hb ↦ ?_⟩
      have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      let x := outerOrderEmb i hm a
      let y := outerOrderEmb i hm b
      have hxS : x ∈ S := (hmem_α x).mp (by rwa [boxProj_outerOrderEmb])
      have hyS : y ∉ S := fun hy ↦
        hb (by rw [← boxProj_outerOrderEmb i hm b]; exact (hmem_α y).mpr hy)
      have hnot_both : ¬ (i.1 ≤ x.1 ∧ x.1 < i.1 + m ∧ i.1 ≤ y.1 ∧ y.1 < i.1 + m) := by
        by_cases hai : a = i
        · have hbi : b ≠ i := fun h ↦ hab (hai.trans h.symm)
          have := outerOrderEmb_not_mid_of_ne i hm hbi; dsimp [y] at *; omega
        · have := outerOrderEmb_not_mid_of_ne i hm hai; dsimp [x] at *; omega
      obtain ⟨hyx0, hxy0⟩ := hS_sep x hxS y hyS
      rw [posetBox_apply_of_not_mid A i B (by omega), boxProj_outerOrderEmb,
        boxProj_outerOrderEmb] at hyx0
      rw [posetBox_apply_of_not_mid A i B hnot_both, boxProj_outerOrderEmb,
        boxProj_outerOrderEmb] at hxy0
      exact ⟨hyx0, hxy0⟩
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ α := by
        by_contra! hall; exact hα_univ (Finset.eq_univ_iff_forall.mpr hall)
      let S : Finset (Fin (n + m - 1)) := Finset.univ.filter fun x ↦ boxProj i m x ∈ α
      refine ⟨S, ⟨outerOrderEmb i hm k₀, by simp [S, hk₀]⟩, fun huniv ↦ ?_, fun x hx y hy ↦ ?_⟩
      · have hmem : outerOrderEmb i hm j₀ ∈ S := huniv ▸ Finset.mem_univ _
        simp [S, hj₀] at hmem
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hnot_mid : ¬ (i.1 ≤ x.1 ∧ x.1 < i.1 + m ∧ i.1 ≤ y.1 ∧ y.1 < i.1 + m) := by
          rintro ⟨hx₁, hx₂, hy₁, hy₂⟩
          rw [boxProj_eq_self_of_mid i m hx₁ hx₂] at hx
          rw [boxProj_eq_self_of_mid i m hy₁ hy₂] at hy
          exact hy hx
        rw [posetBox_apply_of_not_mid A i B (by omega), posetBox_apply_of_not_mid A i B hnot_mid]
        exact hα_sep (boxProj i m x) hx (boxProj i m y) hy

/-- For `2 ≤ n` and `1 ≤ m`, `posetBox A i B` is disconnected iff `A` is disconnected. -/
theorem isDisconnectedPosetMatrix_posetBox_iff_of_two_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    IsDisconnectedPosetMatrix (posetBox A i B) ↔ IsDisconnectedPosetMatrix A := by
  rw [isDisconnectedPosetMatrix_posetBox_iff hm A i B]
  simp [show n ≠ 1 by omega]

/-- For `2 ≤ n` and `1 ≤ m`, `posetBox A i B` is disconnected for all `i : Fin n` iff `A` is
disconnected. -/
theorem forall_isDisconnectedPosetMatrix_posetBox_iff_of_two_le {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (A : PosetMatrix n) (B : PosetMatrix m) :
    (∀ i : Fin n, IsDisconnectedPosetMatrix (posetBox A i B)) ↔ IsDisconnectedPosetMatrix A :=
  ⟨fun h ↦ (isDisconnectedPosetMatrix_posetBox_iff_of_two_le hn hm A ⟨0, by omega⟩ B).mp
      (h ⟨0, by omega⟩),
    fun hA i ↦ (isDisconnectedPosetMatrix_posetBox_iff_of_two_le hn hm A i B).mpr hA⟩

/-- When `B` is connected and `1 ≤ m`, `posetBox A i B` is disconnected iff `A` is disconnected,
even at `n = 1`. -/
theorem isDisconnectedPosetMatrix_posetBox_iff_of_connected_right {n m : ℕ} (hm : 1 ≤ m)
    (A : PosetMatrix n) (i : Fin n) {B : PosetMatrix m} (hB : IsConnectedPosetMatrix B) :
    IsDisconnectedPosetMatrix (posetBox A i B) ↔ IsDisconnectedPosetMatrix A := by
  rw [isDisconnectedPosetMatrix_posetBox_iff hm A i B]
  have hnotB : ¬ IsDisconnectedPosetMatrix B := hB
  simp [hnotB]

/-- Explicit `n = 1` counterexample to the unrestricted connectivity equivalence for `posetBox`:
`PosetMatrix.idOne` is connected, whereas substituting `PosetMatrix.antichain 2` at every
`i : Fin 1` yields a disconnected poset matrix. -/
theorem counterexample_thm211 :
    IsConnectedPosetMatrix PosetMatrix.idOne ∧
      ∀ i : Fin 1, IsDisconnectedPosetMatrix
        (posetBox PosetMatrix.idOne i (PosetMatrix.antichain 2)) :=
  ⟨isConnectedPosetMatrix_idOne, fun i ↦ by fin_cases i; decide⟩

/-! ### 2. Block-Diagonal Decompositions and Constant Insertions of Disconnected Matrices -/

private theorem isPosetMatrix_blockDiag_aux {p q : ℕ} (G : PosetMatrix p) (H : PosetMatrix q) :
    IsPosetMatrix (Matrix.of fun r c : Fin (p + q) ↦
      if hr : r.1 < p then if hc : c.1 < p then G ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else if _ : c.1 < p then 0 else H ⟨r.1 - p, by omega⟩ ⟨c.1 - p, by omega⟩) := by
  refine ⟨fun r c ↦ ?_, fun r c hrc ↦ ?_, fun r ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
  · dsimp; split_ifs
    · exact G.apply_eq_zero_or_one _ _
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact H.apply_eq_zero_or_one _ _
  · have hlt : r.1 < c.1 := OrderDual.toDual_lt_toDual.mp hrc
    dsimp; split_ifs with hr hc hc
    · exact G.apply_eq_zero_of_lt (by rw [Fin.lt_def]; exact hlt)
    · rfl
    · omega
    · exact H.apply_eq_zero_of_lt (by rw [Fin.lt_def]; dsimp; omega)
  · dsimp; split_ifs with hr
    · exact G.apply_diag _
    · exact H.apply_diag _
  · dsimp at hxy hyz ⊢
    by_cases hx : x.1 < p <;> by_cases hy : y.1 < p <;> by_cases hz : z.1 < p <;>
      simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
    · exact G.trans hxy hyz
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact H.trans hxy hyz

/-- Block-diagonal poset matrix `diag(G, H) : PosetMatrix (p + q)` representing the disjoint union
of the posets of `G` and `H`. -/
@[expose] def PosetMatrix.blockDiag {p q : ℕ} (G : PosetMatrix p) (H : PosetMatrix q) :
    PosetMatrix (p + q) where
  toMatrix := Matrix.of fun r c ↦
    if hr : r.1 < p then if hc : c.1 < p then G ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
    else if _ : c.1 < p then 0 else H ⟨r.1 - p, by omega⟩ ⟨c.1 - p, by omega⟩
  isPosetMatrix := by exact isPosetMatrix_blockDiag_aux G H

@[simp] theorem PosetMatrix.blockDiag_apply_lt_lt {p q : ℕ} (G : PosetMatrix p)
    (H : PosetMatrix q) {r c : Fin (p + q)} (hr : r.1 < p) (hc : c.1 < p) :
    PosetMatrix.blockDiag G H r c = G ⟨r.1, hr⟩ ⟨c.1, hc⟩ := by
  simp [PosetMatrix.blockDiag, hr, hc]

@[simp] theorem PosetMatrix.blockDiag_apply_lt_ge {p q : ℕ} (G : PosetMatrix p)
    (H : PosetMatrix q) {r c : Fin (p + q)} (hr : r.1 < p) (hc : p ≤ c.1) :
    PosetMatrix.blockDiag G H r c = 0 := by
  simp [PosetMatrix.blockDiag, hr, not_lt_of_ge hc]

@[simp] theorem PosetMatrix.blockDiag_apply_ge_lt {p q : ℕ} (G : PosetMatrix p)
    (H : PosetMatrix q) {r c : Fin (p + q)} (hr : p ≤ r.1) (hc : c.1 < p) :
    PosetMatrix.blockDiag G H r c = 0 := by
  simp [PosetMatrix.blockDiag, not_lt_of_ge hr, hc]

@[simp] theorem PosetMatrix.blockDiag_apply_ge_ge {p q : ℕ} (G : PosetMatrix p)
    (H : PosetMatrix q) {r c : Fin (p + q)} (hr : p ≤ r.1) (hc : p ≤ c.1) :
    PosetMatrix.blockDiag G H r c = H ⟨r.1 - p, by omega⟩ ⟨c.1 - p, by omega⟩ := by
  simp [PosetMatrix.blockDiag, not_lt_of_ge hr, not_lt_of_ge hc]

/-- Every nontrivial block-diagonal poset matrix `PosetMatrix.blockDiag G H` (`1 ≤ p`, `1 ≤ q`) is
disconnected. -/
theorem isDisconnectedPosetMatrix_blockDiag {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (G : PosetMatrix p) (H : PosetMatrix q) :
    IsDisconnectedPosetMatrix (PosetMatrix.blockDiag G H) := by
  let α : Finset (Fin (p + q)) := Finset.univ.filter fun x ↦ x.1 < p
  refine ⟨α, ⟨⟨0, by omega⟩, by simp [α]; omega⟩, fun huniv ↦ ?_, fun k hk x hx ↦ ?_⟩
  · have hmem : (⟨p, by omega⟩ : Fin (p + q)) ∈ α := huniv ▸ Finset.mem_univ _
    simp [α] at hmem
  · simp only [α, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hx
    exact ⟨PosetMatrix.blockDiag_apply_ge_lt G H hx hk,
      PosetMatrix.blockDiag_apply_lt_ge G H hk hx⟩

private theorem isDisconnectedPosetMatrix_posetIns_false_w_false {r s : ℕ} (hr : 2 ≤ r)
    (hs : 1 ≤ s) (w : Bool) (hw : ¬ (false = true ∧ w = false ∧ false = true))
    (A : PosetMatrix r) (i : Fin r) (B : PosetMatrix s) :
    IsDisconnectedPosetMatrix (posetIns false w false hw A i B) := by
  let S : Finset (Fin (r + s - 1)) := Finset.univ.filter fun x ↦ i.1 ≤ x.1 ∧ x.1 < i.1 + s
  refine ⟨S, ⟨⟨i.1, by omega⟩, by simp [S]; omega⟩, fun huniv ↦ ?_, fun k hk x hx ↦ ?_⟩
  · let y : Fin (r + s - 1) := if i.1 = 0 then ⟨s, by omega⟩ else ⟨0, by omega⟩
    have hy : y ∈ S := huniv ▸ Finset.mem_univ y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, y] at hy
    split_ifs at hy <;> dsimp at hy <;> omega
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk hx
    change partialBlockMatrix A i B 0 _ 0 x k = 0 ∧ partialBlockMatrix A i B 0 _ 0 k x = 0
    by_cases hx₁ : x.1 < i.1
    · exact ⟨partialBlockMatrix_apply_lt_ge A i B 0 _ 0 hx₁ (by omega),
        by rw [partialBlockMatrix_apply_mid_lt A i B 0 _ 0 hk.1 hk.2 hx₁]; rfl⟩
    · have hx₂ : i.1 + s ≤ x.1 := by omega
      exact ⟨by rw [partialBlockMatrix_apply_gt_mid A i B 0 _ 0 hx₂ hk.1 hk.2]; rfl,
        partialBlockMatrix_apply_mid_gt A i B 0 _ 0 hk.1 hk.2 hx₂⟩

/-- For `2 ≤ r` and `1 ≤ s`, every insertion `posetIns010 A i B` is disconnected. -/
theorem isDisconnectedPosetMatrix_posetIns010 {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (A : PosetMatrix r) (i : Fin r) (B : PosetMatrix s) :
    IsDisconnectedPosetMatrix (posetIns010 A i B) :=
  isDisconnectedPosetMatrix_posetIns_false_w_false hr hs true (by decide) A i B

/-- For `2 ≤ r` and `1 ≤ s`, every insertion `posetIns000 A i B` is disconnected. -/
theorem isDisconnectedPosetMatrix_posetIns000 {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (A : PosetMatrix r) (i : Fin r) (B : PosetMatrix s) :
    IsDisconnectedPosetMatrix (posetIns000 A i B) :=
  isDisconnectedPosetMatrix_posetIns_false_w_false hr hs false (by decide) A i B

/-- When `0 < i.1` (`i > 1` in 1-indexed notation) and `1 ≤ s`, `posetIns001 A i B` is
disconnected (the prefix `[0, i)` is isolated from `[i, r + s - 1)`). -/
theorem isDisconnectedPosetMatrix_posetIns001 {r s : ℕ} {i : Fin r} (hi : 0 < i.1) (hs : 1 ≤ s)
    (A : PosetMatrix r) (B : PosetMatrix s) :
    IsDisconnectedPosetMatrix (posetIns001 A i B) := by
  let S : Finset (Fin (r + s - 1)) := Finset.univ.filter fun x ↦ x.1 < i.1
  refine ⟨S, ⟨⟨0, by omega⟩, by simp [S, hi]⟩, fun huniv ↦ ?_, fun k hk x hx ↦ ?_⟩
  · have hmem : (⟨i.1, by omega⟩ : Fin (r + s - 1)) ∈ S := huniv ▸ Finset.mem_univ _
    simp [S] at hmem
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk hx
    change partialBlockMatrix A i B 0 0 _ x k = 0 ∧ partialBlockMatrix A i B 0 0 _ k x = 0
    refine ⟨?_, partialBlockMatrix_apply_lt_ge A i B 0 0 _ hk hx⟩
    by_cases hx₂ : x.1 < i.1 + s
    · rw [partialBlockMatrix_apply_mid_lt A i B 0 0 _ hx hx₂ hk]; rfl
    · rw [partialBlockMatrix_apply_gt_lt A i B 0 0 _ (le_of_not_gt hx₂) hk]; rfl

/-- When `i.1 + 1 < r` (`i < r` in 1-indexed notation) and `1 ≤ s`, `posetIns100 A i B` is
disconnected (the suffix `[i + s, r + s - 1)` is isolated from `[0, i + s)`). -/
theorem isDisconnectedPosetMatrix_posetIns100 {r s : ℕ} {i : Fin r} (hi : i.1 + 1 < r) (hs : 1 ≤ s)
    (A : PosetMatrix r) (B : PosetMatrix s) :
    IsDisconnectedPosetMatrix (posetIns100 A i B) := by
  let S : Finset (Fin (r + s - 1)) := Finset.univ.filter fun x ↦ i.1 + s ≤ x.1
  refine ⟨S, ⟨⟨i.1 + s, by omega⟩, by simp [S]⟩, fun huniv ↦ ?_, fun k hk x hx ↦ ?_⟩
  · have hmem : (⟨i.1, by omega⟩ : Fin (r + s - 1)) ∈ S := huniv ▸ Finset.mem_univ _
    simp [S] at hmem; omega
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk hx
    change partialBlockMatrix A i B _ 0 0 x k = 0 ∧ partialBlockMatrix A i B _ 0 0 k x = 0
    constructor
    · by_cases hx₁ : x.1 < i.1
      · exact partialBlockMatrix_apply_lt_ge A i B _ 0 0 hx₁ (by omega)
      · exact partialBlockMatrix_apply_mid_gt A i B _ 0 0 (le_of_not_gt hx₁) hx hk
    · by_cases hx₁ : x.1 < i.1
      · rw [partialBlockMatrix_apply_gt_lt A i B _ 0 0 hk hx₁]; rfl
      · rw [partialBlockMatrix_apply_gt_mid A i B _ 0 0 hk (le_of_not_gt hx₁) hx]; rfl

/-- Every block-diagonal poset matrix `PosetMatrix.blockDiag G H` is represented as
`posetIns000 A ⟨p, _⟩ H` for `A = PosetMatrix.blockDiag G PosetMatrix.idOne : PosetMatrix (p + 1)`.
-/
theorem blockDiag_heq_posetIns000 {p q : ℕ} (G : PosetMatrix p) (H : PosetMatrix q) :
    ∃ A : PosetMatrix (p + 1),
      PosetMatrix.blockDiag G H ≍ posetIns000 A ⟨p, Nat.lt_succ_self p⟩ H := by
  let A : PosetMatrix (p + 1) := PosetMatrix.blockDiag G PosetMatrix.idOne
  have hn : p + q = (p + 1) + q - 1 := by omega
  refine ⟨A, PosetMatrix.heq_of_forall_apply hn fun r c hr hc ↦ ?_⟩
  have hr' : r < (p + 1) + q - 1 := hn ▸ hr
  have hc' : c < (p + 1) + q - 1 := hn ▸ hc
  change PosetMatrix.blockDiag G H ⟨r, hr⟩ ⟨c, hc⟩ =
    partialBlockMatrix A ⟨p, Nat.lt_succ_self p⟩ H 0 0 0 ⟨r, hr'⟩ ⟨c, hc'⟩
  by_cases hrp : r < p
  · by_cases hcp : c < p
    · rw [PosetMatrix.blockDiag_apply_lt_lt G H hrp hcp,
        partialBlockMatrix_apply_lt_lt A _ H 0 0 0 hrp hcp, blockTL_apply]
      exact (PosetMatrix.blockDiag_apply_lt_lt G PosetMatrix.idOne
        (r := ⟨r, Nat.lt_succ_of_lt hrp⟩) (c := ⟨c, Nat.lt_succ_of_lt hcp⟩) hrp hcp).symm
    · rw [PosetMatrix.blockDiag_apply_lt_ge G H hrp (le_of_not_gt hcp),
        partialBlockMatrix_apply_lt_ge A _ H 0 0 0 hrp (le_of_not_gt hcp)]
  · by_cases hcp : c < p
    · rw [PosetMatrix.blockDiag_apply_ge_lt G H (le_of_not_gt hrp) hcp,
        partialBlockMatrix_apply_mid_lt A _ H 0 0 0 (le_of_not_gt hrp) (by dsimp; omega) hcp]
      rfl
    · rw [PosetMatrix.blockDiag_apply_ge_ge G H (le_of_not_gt hrp) (le_of_not_gt hcp),
        partialBlockMatrix_apply_mid_mid A _ H 0 0 0 (le_of_not_gt hrp) (by dsimp; omega)
          (le_of_not_gt hcp) (by dsimp; omega)]

/-- Every disconnected poset matrix `M : PosetMatrix n` is permutation equivalent to a poset matrix
`M' : PosetMatrix n` represented as `posetIns000 A i B` with `2 ≤ r`, `1 ≤ s`, and
`r + s - 1 = n`. -/
theorem exists_isPermEquivalent_posetIns000_of_isDisconnected {n : ℕ} {M : PosetMatrix n}
    (hM : IsDisconnectedPosetMatrix M) :
    ∃ (r s : ℕ) (_ : 2 ≤ r) (_ : 1 ≤ s) (_ : r + s - 1 = n)
      (A : PosetMatrix r) (i : Fin r) (B : PosetMatrix s) (M' : PosetMatrix n),
      M' ≍ posetIns000 A i B ∧ IsPermEquivalent M M' := by
  obtain ⟨α, hα_ne, hα_univ, hsep⟩ := hM
  have hp : 1 ≤ α.card := Finset.card_pos.mpr hα_ne
  have hαc_ne : αᶜ.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    exact hα_univ h
  have hq : 1 ≤ αᶜ.card := Finset.card_pos.mpr hαc_ne
  have hcard : α.card + αᶜ.card = n := by simp
  let G : PosetMatrix α.card := M.subposetFinset α
  let H : PosetMatrix αᶜ.card := M.subposetFinset αᶜ
  let f : Fin (α.card + αᶜ.card) → Fin n := fun x ↦
    if hx : x.1 < α.card then α.orderEmbOfFin rfl ⟨x.1, hx⟩
    else αᶜ.orderEmbOfFin rfl ⟨x.1 - α.card, by omega⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    split_ifs at hxy with hx hy hy
    · have hsub := (α.orderEmbOfFin rfl).injective hxy
      have hval : x.1 = y.1 := congr_arg (@Fin.val α.card) hsub
      exact Fin.ext hval
    · exfalso
      have hmem₁ : α.orderEmbOfFin rfl ⟨x.1, hx⟩ ∈ α := Finset.orderEmbOfFin_mem α rfl _
      have hmem₂ : αᶜ.orderEmbOfFin rfl ⟨y.1 - α.card, by omega⟩ ∈ αᶜ :=
        Finset.orderEmbOfFin_mem αᶜ rfl _
      rw [hxy] at hmem₁; exact Finset.mem_compl.mp hmem₂ hmem₁
    · exfalso
      have hmem₁ : αᶜ.orderEmbOfFin rfl ⟨x.1 - α.card, by omega⟩ ∈ αᶜ :=
        Finset.orderEmbOfFin_mem αᶜ rfl _
      have hmem₂ : α.orderEmbOfFin rfl ⟨y.1, hy⟩ ∈ α := Finset.orderEmbOfFin_mem α rfl _
      rw [← hxy] at hmem₂; exact Finset.mem_compl.mp hmem₁ hmem₂
    · have hsub := (αᶜ.orderEmbOfFin rfl).injective hxy
      have hval : x.1 - α.card = y.1 - α.card := congr_arg Fin.val hsub
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
  let τ : Fin (α.card + αᶜ.card) ≃ Fin n := Equiv.ofBijective f hf_bij
  have hBD : (PosetMatrix.blockDiag G H).toMatrix = M.toMatrix.submatrix τ τ := by
    ext x y
    change PosetMatrix.blockDiag G H x y = M (f x) (f y)
    by_cases hx : x.1 < α.card <;> by_cases hy : y.1 < α.card
    · rw [PosetMatrix.blockDiag_apply_lt_lt G H hx hy]; simp [f, hx, hy, G]
    · rw [PosetMatrix.blockDiag_apply_lt_ge G H hx (le_of_not_gt hy)]
      have hfx : f x ∈ α := by simp [f, hx, Finset.orderEmbOfFin_mem]
      have hfy : f y ∉ α := by
        simpa [f, hy] using Finset.mem_compl.mp (Finset.orderEmbOfFin_mem αᶜ rfl
          ⟨y.1 - α.card, by omega⟩)
      exact (hsep (f x) hfx (f y) hfy).2.symm
    · rw [PosetMatrix.blockDiag_apply_ge_lt G H (le_of_not_gt hx) hy]
      have hfy : f y ∈ α := by simp [f, hy, Finset.orderEmbOfFin_mem]
      have hfx : f x ∉ α := by
        simpa [f, hx] using Finset.mem_compl.mp (Finset.orderEmbOfFin_mem αᶜ rfl
          ⟨x.1 - α.card, by omega⟩)
      exact (hsep (f y) hfy (f x) hfx).1.symm
    · rw [PosetMatrix.blockDiag_apply_ge_ge G H (le_of_not_gt hx) (le_of_not_gt hy)]
      simp [f, hx, hy, H]
  obtain ⟨A, hA_heq⟩ := blockDiag_heq_posetIns000 G H
  let D : PosetMatrix (α.card + αᶜ.card) := PosetMatrix.blockDiag G H
  let castIso : Fin n ≃o Fin (α.card + αᶜ.card) := Fin.castOrderIso hcard.symm
  let M' : PosetMatrix n := D.subposet castIso.toOrderEmbedding
  have hM'_D : M' ≍ D := PosetMatrix.heq_of_forall_apply hcard.symm fun _ _ _ _ ↦ rfl
  let σ : Equiv.Perm (Fin n) := castIso.toEquiv.trans τ
  have hM'_perm : M'.toMatrix = M.toMatrix.submatrix σ σ := by
    ext x y
    exact congr_fun (congr_fun hBD (castIso x)) (castIso y)
  exact ⟨α.card + 1, αᶜ.card, by omega, hq, by omega, A, ⟨α.card, Nat.lt_succ_self _⟩, H, M',
    hM'_D.trans hA_heq, (isPermEquivalent_iff_exists_perm.mpr ⟨σ, hM'_perm⟩).symm⟩

/-- Boundary counterexample at `i = 0` (1-indexed `i = 1`): `posetIns001 (chain 2) 0 (chain 2)`
equals `PosetMatrix.chain 3`, which is connected rather than disconnected. -/
theorem counterexample_lem212_boundary_001 :
    posetIns001 (PosetMatrix.chain 2) 0 (PosetMatrix.chain 2) = PosetMatrix.chain 3 ∧
      IsConnectedPosetMatrix (PosetMatrix.chain 3) :=
  ⟨by decide, isConnectedPosetMatrix_chain 3⟩

/-- Boundary counterexample at `i = 1` (1-indexed `i = r = 2`): `posetIns100 (chain 2) 1 (chain 2)`
equals `PosetMatrix.chain 3`, which is connected rather than disconnected. -/
theorem counterexample_lem212_boundary_100 :
    posetIns100 (PosetMatrix.chain 2) 1 (PosetMatrix.chain 2) = PosetMatrix.chain 3 ∧
      IsConnectedPosetMatrix (PosetMatrix.chain 3) :=
  ⟨by decide, isConnectedPosetMatrix_chain 3⟩

/-- Disconnected `4 × 4` poset matrix `1 0 0 0; 0 1 0 0; 1 0 1 0; 0 1 0 1` consisting of two
interleaved `2`-element chains `{0, 2}` and `{1, 3}`. -/
@[expose] def interleavedDisconn4 : PosetMatrix 4 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 2 | 3, 1 | 3, 3 => 1
    | _, _ => 0
  isPosetMatrix := by decide

private theorem posetIns_apply_mid_lt {n m : ℕ} (u w v : Bool)
    (h : ¬ (u = true ∧ w = false ∧ v = true)) (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr₁ : i.1 ≤ r.1) (hr₂ : r.1 < i.1 + m) (hc : c.1 < i.1) :
    posetIns u w v h A i B r c = if u then 1 else 0 := by
  have hmat := congr_fun (congr_fun (posetIns_toMatrix u w v h A i B) r) c
  change posetIns u w v h A i B r c = _ at hmat
  rw [hmat, partialBlockMatrix_apply_mid_lt _ _ _ _ _ _ hr₁ hr₂ hc, constBlock_apply]

private theorem posetIns_apply_gt_lt {n m : ℕ} (u w v : Bool)
    (h : ¬ (u = true ∧ w = false ∧ v = true)) (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr : i.1 + m ≤ r.1) (hc : c.1 < i.1) :
    posetIns u w v h A i B r c = if w then 1 else 0 := by
  have hmat := congr_fun (congr_fun (posetIns_toMatrix u w v h A i B) r) c
  change posetIns u w v h A i B r c = _ at hmat
  rw [hmat, partialBlockMatrix_apply_gt_lt _ _ _ _ _ _ hr hc, constBlock_apply]

private theorem posetIns_apply_gt_mid {n m : ℕ} (u w v : Bool)
    (h : ¬ (u = true ∧ w = false ∧ v = true)) (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m)
    {r c : Fin (n + m - 1)} (hr : i.1 + m ≤ r.1) (hc₁ : i.1 ≤ c.1) (hc₂ : c.1 < i.1 + m) :
    posetIns u w v h A i B r c = if v then 1 else 0 := by
  have hmat := congr_fun (congr_fun (posetIns_toMatrix u w v h A i B) r) c
  change posetIns u w v h A i B r c = _ at hmat
  rw [hmat, partialBlockMatrix_apply_gt_mid _ _ _ _ _ _ hr hc₁ hc₂, constBlock_apply]

/-- `interleavedDisconn4` is disconnected, yet is not literally equal to any of the seven
constant-block insertions `posetIns u w v h A i B` with `2 ≤ r`, `1 ≤ s`, and `r + s - 1 = 4`. -/
theorem counterexample_lem212_literal_subset :
    IsDisconnectedPosetMatrix interleavedDisconn4 ∧
      ∀ (r s : ℕ) (_ : 2 ≤ r) (_ : 1 ≤ s) (_ : r + s - 1 = 4)
        (u w v : Bool) (h : ¬ (u = true ∧ w = false ∧ v = true))
        (A : PosetMatrix r) (i : Fin r) (B : PosetMatrix s),
        ¬ (posetIns u w v h A i B ≍ interleavedDisconn4) := by
  refine ⟨by decide, fun r s hr hs hrs u w v h A i B hEq ↦ ?_⟩
  have hrs_cases : r = 2 ∧ s = 3 ∨ r = 3 ∧ s = 2 ∨ r = 4 ∧ s = 1 := by omega
  rcases hrs_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · replace hEq : posetIns u w v h A i B = interleavedDisconn4 := eq_of_heq hEq
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have e1 := posetIns_apply_gt_mid u w v h A 0 B (r := 3) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_gt_mid u w v h A 0 B (r := 3) (c := 1) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega
    · have e1 := posetIns_apply_mid_lt u w v h A 1 B (r := 1) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_mid_lt u w v h A 1 B (r := 2) (c := 0) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega
  · replace hEq : posetIns u w v h A i B = interleavedDisconn4 := eq_of_heq hEq
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · have e1 := posetIns_apply_gt_mid u w v h A 0 B (r := 2) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_gt_mid u w v h A 0 B (r := 2) (c := 1) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 1 = _ at e1; change 0 = _ at e2; omega
    · have e1 := posetIns_apply_mid_lt u w v h A 1 B (r := 1) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_mid_lt u w v h A 1 B (r := 2) (c := 0) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega
    · have e1 := posetIns_apply_mid_lt u w v h A 2 B (r := 2) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_mid_lt u w v h A 2 B (r := 2) (c := 1) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 1 = _ at e1; change 0 = _ at e2; omega
  · replace hEq : posetIns u w v h A i B = interleavedDisconn4 := eq_of_heq hEq
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · have e1 := posetIns_apply_gt_mid u w v h A 0 B (r := 1) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_gt_mid u w v h A 0 B (r := 2) (c := 0) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega
    · have e1 := posetIns_apply_gt_lt u w v h A 1 B (r := 2) (c := 0) (by decide) (by decide)
      have e2 := posetIns_apply_gt_lt u w v h A 1 B (r := 3) (c := 0) (by decide) (by decide)
      rw [hEq] at e1 e2; change 1 = _ at e1; change 0 = _ at e2; omega
    · have e1 := posetIns_apply_gt_lt u w v h A 2 B (r := 3) (c := 0) (by decide) (by decide)
      have e2 := posetIns_apply_gt_lt u w v h A 2 B (r := 3) (c := 1) (by decide) (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega
    · have e1 := posetIns_apply_mid_lt u w v h A 3 B (r := 3) (c := 0) (by decide) (by decide)
        (by decide)
      have e2 := posetIns_apply_mid_lt u w v h A 3 B (r := 3) (c := 1) (by decide) (by decide)
        (by decide)
      rw [hEq] at e1 e2; change 0 = _ at e1; change 1 = _ at e2; omega

/-! ### 3. Subposet Embeddings and Autonomous-Interval Characterization of `posetBox` -/

/-- Restricting `posetBox A i B` to `midOrderEmb i m` recovers `B`. -/
@[simp] theorem posetBox_subposet_midOrderEmb {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) : (posetBox A i B).subposet (midOrderEmb i m) = B := by
  ext r c
  rw [PosetMatrix.subposet_apply, posetBox_apply_mid A i B (by simp) (by simp) (by simp) (by simp)]
  exact B.apply_congr (by simp) (by simp)

/-- Restricting `posetBox A i B` to `outerOrderEmb i hm` (`1 ≤ m`) recovers `A`. -/
@[simp] theorem posetBox_subposet_outerOrderEmb {n m : ℕ} (hm : 1 ≤ m) (A : PosetMatrix n)
    (i : Fin n) (B : PosetMatrix m) : (posetBox A i B).subposet (outerOrderEmb i hm) = A := by
  ext r c
  rw [PosetMatrix.subposet_apply]
  by_cases hrc : r = i ∧ c = i
  · rcases hrc with ⟨hri, hci⟩; subst r c
    rw [(posetBox A i B).apply_diag, A.apply_diag]
  · have hnot_mid : ¬ (i.1 ≤ (outerOrderEmb i hm r).1 ∧ (outerOrderEmb i hm r).1 < i.1 + m ∧
        i.1 ≤ (outerOrderEmb i hm c).1 ∧ (outerOrderEmb i hm c).1 < i.1 + m) := by
      rintro ⟨hr₁, hr₂, hc₁, hc₂⟩
      refine hrc ⟨?_, ?_⟩
      · by_cases hrle : r.1 ≤ i.1
        · rw [outerOrderEmb_apply_of_le i hm hrle] at hr₁; exact Fin.ext (by dsimp at hr₁; omega)
        · rw [outerOrderEmb_apply_of_gt i hm (lt_of_not_ge hrle)] at hr₂; dsimp at hr₂; omega
      · by_cases hcle : c.1 ≤ i.1
        · rw [outerOrderEmb_apply_of_le i hm hcle] at hc₁; exact Fin.ext (by dsimp at hc₁; omega)
        · rw [outerOrderEmb_apply_of_gt i hm (lt_of_not_ge hcle)] at hc₂; dsimp at hc₂; omega
    rw [posetBox_apply_of_not_mid A i B hnot_mid, boxProj_outerOrderEmb, boxProj_outerOrderEmb]

/-- For all `A`, `i`, `B`, `B` is a subposet matrix of `posetBox A i B`. -/
theorem isSubposetMatrix_right_posetBox {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) : IsSubposetMatrix B (posetBox A i B) :=
  ⟨midOrderEmb i m, posetBox_subposet_midOrderEmb A i B⟩

/-- For `1 ≤ m`, `A` is a subposet matrix of `posetBox A i B`. -/
theorem isSubposetMatrix_left_posetBox {n m : ℕ} (hm : 1 ≤ m) (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) : IsSubposetMatrix A (posetBox A i B) :=
  ⟨outerOrderEmb i hm, posetBox_subposet_outerOrderEmb hm A i B⟩

/-- The contiguous index interval `[start, start + len)` is an *autonomous interval* (order-module
interval) in `C : PosetMatrix N` if all elements inside `[start, start + len)` have identical
comparability with every element outside `[start, start + len)`. -/
@[expose] def IsAutonomousInterval {N : ℕ} (C : PosetMatrix N) (start len : ℕ) : Prop :=
  ∀ x y z : Fin N,
    start ≤ x.1 → x.1 < start + len →
    start ≤ y.1 → y.1 < start + len →
    ¬ (start ≤ z.1 ∧ z.1 < start + len) →
    C x z = C y z ∧ C z x = C z y

theorem isAutonomousInterval_def {N : ℕ} (C : PosetMatrix N) (start len : ℕ) :
    IsAutonomousInterval C start len =
      ∀ x y z : Fin N,
        start ≤ x.1 → x.1 < start + len →
        start ≤ y.1 → y.1 < start + len →
        ¬ (start ≤ z.1 ∧ z.1 < start + len) →
        C x z = C y z ∧ C z x = C z y := rfl

@[simp, grind =] theorem isAutonomousInterval_iff {N : ℕ} {C : PosetMatrix N} {start len : ℕ} :
    IsAutonomousInterval C start len ↔
      ∀ x y z : Fin N,
        start ≤ x.1 → x.1 < start + len →
        start ≤ y.1 → y.1 < start + len →
        ¬ (start ≤ z.1 ∧ z.1 < start + len) →
        C x z = C y z ∧ C z x = C z y := Iff.rfl

theorem isAutonomousInterval_posetBox {n m : ℕ} (A : PosetMatrix n) (i : Fin n)
    (B : PosetMatrix m) : IsAutonomousInterval (posetBox A i B) i.1 m := by
  intro x y z hx₁ hx₂ hy₁ hy₂ hz
  rw [posetBox_apply_of_not_mid A i B (by omega), posetBox_apply_of_not_mid A i B (by omega),
    posetBox_apply_of_not_mid A i B (by omega), posetBox_apply_of_not_mid A i B (by omega),
    boxProj_eq_self_of_mid i m hx₁ hx₂, boxProj_eq_self_of_mid i m hy₁ hy₂]
  exact ⟨rfl, rfl⟩

private theorem outerOrderEmb_boxProj_of_not_mid {n m : ℕ} (i : Fin n) (hm : 1 ≤ m)
    {x : Fin (n + m - 1)} (hx : ¬ (i.1 ≤ x.1 ∧ x.1 < i.1 + m)) :
    outerOrderEmb i hm (boxProj i m x) = x := by
  apply Fin.ext
  by_cases hx₁ : x.1 < i.1
  · have hproj : (boxProj i m x).1 ≤ i.1 := by rw [boxProj_val_lt i m hx₁]; omega
    rw [outerOrderEmb_apply_of_le i hm hproj]; dsimp; exact boxProj_val_lt i m hx₁
  · have hx₂ : i.1 + m ≤ x.1 := by omega
    have hproj : i.1 < (boxProj i m x).1 := by rw [boxProj_val_gt i m hx₂]; omega
    rw [outerOrderEmb_apply_of_gt i hm hproj]; dsimp; rw [boxProj_val_gt i m hx₂]; omega

/-- Sharp characterization of `C = posetBox A i B` (`1 ≤ m`): `C` equals `A □_i B` iff `[i, i + m)`
is an autonomous interval in `C`, the induced subposet on `[i, i + m)` equals `B`, and the outer
section subposet along `outerOrderEmb i hm` equals `A`. -/
theorem eq_posetBox_iff_autonomous_interval {n m : ℕ} (hm : 1 ≤ m)
    (C : PosetMatrix (n + m - 1)) (A : PosetMatrix n) (i : Fin n) (B : PosetMatrix m) :
    C = posetBox A i B ↔
      IsAutonomousInterval C i.1 m ∧
        C.subposet (midOrderEmb i m) = B ∧
        C.subposet (outerOrderEmb i hm) = A := by
  refine ⟨fun hC ↦ ?_, fun ⟨hAut, hMid, hOut⟩ ↦ ?_⟩
  · subst hC
    exact ⟨isAutonomousInterval_posetBox A i B, posetBox_subposet_midOrderEmb A i B,
      posetBox_subposet_outerOrderEmb hm A i B⟩
  · subst hMid hOut
    ext r c
    by_cases hrc : i.1 ≤ r.1 ∧ r.1 < i.1 + m ∧ i.1 ≤ c.1 ∧ c.1 < i.1 + m
    · rw [posetBox_apply_mid _ i _ hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2, PosetMatrix.subposet_apply]
      exact C.apply_congr (by simp; omega) (by simp; omega)
    · rw [posetBox_apply_of_not_mid _ i _ hrc, PosetMatrix.subposet_apply]
      by_cases hr_mid : i.1 ≤ r.1 ∧ r.1 < i.1 + m
      · have hc_out : ¬ (i.1 ≤ c.1 ∧ c.1 < i.1 + m) :=
          fun hc_mid ↦ hrc ⟨hr_mid.1, hr_mid.2, hc_mid⟩
        rw [boxProj_eq_self_of_mid i m hr_mid.1 hr_mid.2,
          outerOrderEmb_boxProj_of_not_mid i hm hc_out, outerOrderEmb_apply_of_le i hm le_rfl]
        exact (hAut r ⟨i.1, by omega⟩ c hr_mid.1 hr_mid.2 le_rfl (by dsimp; omega) hc_out).1
      · rw [outerOrderEmb_boxProj_of_not_mid i hm hr_mid]
        by_cases hc_mid : i.1 ≤ c.1 ∧ c.1 < i.1 + m
        · rw [boxProj_eq_self_of_mid i m hc_mid.1 hc_mid.2, outerOrderEmb_apply_of_le i hm le_rfl]
          exact (hAut c ⟨i.1, by omega⟩ r hc_mid.1 hc_mid.2 le_rfl (by dsimp; omega) hr_mid).2
        · rw [outerOrderEmb_boxProj_of_not_mid i hm hc_mid]

/-- Counterexample (`n = m = 2`) to the naive subposet converse for `posetBox`: `A = chain 2` and
`B = antichain 2` are both subposet matrices of `C = blockDiag (chain 2) idOne`, yet
`C ≠ posetBox A i B` for every `i : Fin 2`. -/
theorem counterexample_thm213_converse :
    let C := PosetMatrix.blockDiag (PosetMatrix.chain 2) PosetMatrix.idOne
    let A := PosetMatrix.chain 2
    let B := PosetMatrix.antichain 2
    IsSubposetMatrix A C ∧ IsSubposetMatrix B C ∧ ∀ i : Fin 2, C ≠ posetBox A i B := by
  dsimp only
  let eA : Fin 2 ↪o Fin 3 := Fin.castSuccOrderEmb
  let eB : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono (fun x ↦ if x.1 = 0 then 0 else 2)
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  refine ⟨⟨eA, by decide⟩, ⟨eB, by decide⟩, fun i ↦ by fin_cases i <;> decide⟩

/-- Connected `4 × 4` fence poset matrix `1 0 0 0; 0 1 0 0; 1 1 1 0; 1 0 0 1`. -/
@[expose] def fenceN4 : PosetMatrix 4 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 3 => 1
    | _, _ => 0
  isPosetMatrix := by decide

/-- `3 × 3` V-shaped poset matrix `1 0 0; 0 1 0; 1 1 1`. -/
@[expose] def example214A : PosetMatrix 3 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => 1
    | _, _ => 0
  isPosetMatrix := by decide

/-- `2 × 2` chain poset matrix `1 0; 1 1` substituted in the `3 × 3` / `2 × 2` box example. -/
@[expose] def example214B : PosetMatrix 2 := PosetMatrix.chain 2

/-- `4 × 4` poset matrix `1 0 0 0; 0 1 0 0; 0 1 1 0; 1 1 1 1` equal to
`posetBox example214A 1 example214B`. -/
@[expose] def example214C : PosetMatrix 4 where
  toMatrix := Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
    | _, _ => 0
  isPosetMatrix := by decide

/-- Connected counterexample (`n = 3`, `m = 2`) to the naive subposet converse for `posetBox`:
`fenceN4`, `example214A`, and `PosetMatrix.chain 2` are all connected, and both `example214A` and
`PosetMatrix.chain 2` embed as subposet matrices of `fenceN4`, yet `fenceN4 ≠ posetBox example214A
i (PosetMatrix.chain 2)` for every `i : Fin 3`. -/
theorem counterexample_thm213_converse_connected :
    IsConnectedPosetMatrix fenceN4 ∧
      IsConnectedPosetMatrix example214A ∧
      IsConnectedPosetMatrix (PosetMatrix.chain 2) ∧
      IsSubposetMatrix example214A fenceN4 ∧
      IsSubposetMatrix (PosetMatrix.chain 2) fenceN4 ∧
      ∀ i : Fin 3, fenceN4 ≠ posetBox example214A i (PosetMatrix.chain 2) := by
  let eB : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono (fun x ↦ if x.1 = 0 then 0 else 2)
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  refine ⟨by decide, by decide, isConnectedPosetMatrix_chain 2,
    ⟨Fin.castSuccOrderEmb, by decide⟩, ⟨eB, by decide⟩, fun i ↦ by fin_cases i <;> decide⟩

/-- Verification of `posetBox example214A 1 example214B = example214C` (0-indexed `i = 1`,
corresponding to 1-indexed `i = 2`). -/
theorem posetBox_example214 : posetBox example214A 1 example214B = example214C := by decide

private theorem orderEmbOfFin_apply_cast_eq {n m₁ m₂ : ℕ} (α : Finset (Fin n))
    (h₁ : α.card = m₁) (h₂ : α.card = m₂) (hm : m₁ = m₂) (r : ℕ) (hr : r < m₁) :
    α.orderEmbOfFin h₁ ⟨r, hr⟩ = α.orderEmbOfFin h₂ ⟨r, hm ▸ hr⟩ := by
  subst hm; cases Subsingleton.elim h₁ h₂; rfl

/-- Restricting `example214C` to `{0, 1, 3}` (corresponding to labels `{1, 4, 3}`) recovers
`example214A`. -/
theorem subposetFinset_example214C :
    example214C.subposetFinset ({0, 1, 3} : Finset (Fin 4)) ≍ example214A := by
  let α : Finset (Fin 4) := {0, 1, 3}
  let e : Fin 3 ↪o Fin 4 := outerOrderEmb (1 : Fin 3) (by decide : 1 ≤ 2)
  have hcard : α.card = 3 := by decide
  have he : e = α.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ by fin_cases x <;> decide
  have hsub : example214C.subposet e = example214A := by
    rw [← posetBox_example214]; exact posetBox_subposet_outerOrderEmb (by decide) _ _ _
  refine PosetMatrix.heq_of_forall_apply hcard fun r c hr hc ↦ ?_
  rw [PosetMatrix.subposetFinset_apply, ← hsub, PosetMatrix.subposet_apply, he,
    orderEmbOfFin_apply_cast_eq α rfl hcard hcard r hr,
    orderEmbOfFin_apply_cast_eq α rfl hcard hcard c hc]

/-! ### 4. Binary Pascal Poset Matrices, Boolean Lattices, and Universal Embeddings -/

/-- The infinite binary Pascal matrix over `ℕ` with `(i, j)`-entry `Nat.choose i j % 2`. -/
@[expose] def binaryPascalMatrix : Matrix ℕ ℕ ℕ :=
  Matrix.of fun i j ↦ Nat.choose i j % 2

theorem binaryPascalMatrix_def :
    binaryPascalMatrix = Matrix.of fun i j ↦ Nat.choose i j % 2 := rfl

@[simp, grind =] theorem binaryPascalMatrix_apply (i j : ℕ) :
    binaryPascalMatrix i j = Nat.choose i j % 2 := rfl

private theorem choose_mod_two_bit (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    Nat.choose a b % 2 = 1 ↔ (b = 1 → a = 1) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

private theorem mul_mod_two_eq_one_iff (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    a * b % 2 = 1 ↔ a = 1 ∧ b = 1 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

/-- Bitwise Lucas criterion modulo `2`: `Nat.choose i j % 2 = 1` iff every `1`-bit of `j` is also a
`1`-bit of `i`. -/
theorem choose_mod_two_eq_one_iff (i j : ℕ) :
    Nat.choose i j % 2 = 1 ↔ ∀ k : ℕ, j.testBit k = true → i.testBit k = true := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp
      · rw [Nat.choose_eq_zero_of_lt hj_pos]
        simp only [Nat.zero_mod, zero_ne_one, Nat.zero_testBit, Bool.false_eq_true, imp_false,
          Bool.not_eq_true, false_iff, not_forall]
        by_contra! hall
        exact hj_pos.ne' (Nat.eq_of_testBit_eq fun k ↦ by simp [hall k])
    · have hlucas : Nat.choose i j % 2 =
          Nat.choose (i % 2) (j % 2) * Nat.choose (i / 2) (j / 2) % 2 :=
        @Choose.choose_modEq_choose_mod_mul_choose_div_nat i j 2 ⟨Nat.prime_two⟩
      rw [hlucas, Nat.mul_mod, mul_mod_two_eq_one_iff _ _ (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)), choose_mod_two_bit (i % 2) (j % 2) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)), ih (i / 2) (Nat.div_lt_self hi_pos (by omega)) (j / 2)]
      have hbit0 : ∀ n : ℕ, n.testBit 0 = true ↔ n % 2 = 1 := fun n ↦ by
        simp [Nat.testBit_zero]
      refine ⟨fun ⟨h0, hdiv⟩ k ↦ ?_, fun hall ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
      · cases k with
        | zero => rw [hbit0, hbit0]; exact h0
        | succ k' => rw [Nat.testBit_succ, Nat.testBit_succ]; exact hdiv k'
      · rw [← hbit0, ← hbit0]; exact hall 0
      · have h1 := hall (k + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at h1
        exact h1 hk

/-- The infinite binary Pascal matrix is a poset matrix over `ℕ`. -/
theorem isPosetMatrix_binaryPascalMatrix : IsPosetMatrix binaryPascalMatrix := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ by simp, fun i j k hij hjk ↦ ?_⟩
  · dsimp [binaryPascalMatrix]; omega
  · dsimp [binaryPascalMatrix]
    rw [Nat.choose_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)]; rfl
  · simp only [binaryPascalMatrix_apply, choose_mod_two_eq_one_iff] at hij hjk ⊢
    exact fun b hb ↦ hij b (hjk b hb)

/-- Principal `n × n` binary Pascal poset matrix `P_n` with entries `Nat.choose i j % 2`. -/
@[expose] def binaryPascalPosetMatrix (n : ℕ) : PosetMatrix n where
  toMatrix := binaryPascalMatrix.submatrix Fin.val Fin.val
  isPosetMatrix := isPosetMatrix_binaryPascalMatrix.submatrix_orderEmbedding
    (OrderEmbedding.ofStrictMono Fin.val fun _ _ h ↦ h)

@[simp] theorem binaryPascalPosetMatrix_toMatrix (n : ℕ) :
    (binaryPascalPosetMatrix n).toMatrix = binaryPascalMatrix.submatrix Fin.val Fin.val := rfl

@[simp, grind =] theorem binaryPascalPosetMatrix_apply (n : ℕ) (i j : Fin n) :
    binaryPascalPosetMatrix n i j = Nat.choose i.1 j.1 % 2 := rfl

private def bitmaskFinset {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ b ∈ S, 2 ^ b.1

private theorem sum_univ_two_pow_lt {k : ℕ} : (∑ b : Fin k, 2 ^ b.1) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; dsimp; omega

private theorem bitmaskFinset_lt_two_pow {k : ℕ} (S : Finset (Fin k)) :
    bitmaskFinset S < 2 ^ k :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) sum_univ_two_pow_lt

private theorem bitmaskFinset_succ {k : ℕ} (S : Finset (Fin (k + 1))) :
    bitmaskFinset S =
      (if (0 : Fin (k + 1)) ∈ S then 1 else 0) +
        2 * bitmaskFinset (Finset.univ.filter fun b : Fin k ↦ b.succ ∈ S) := by
  have hsum : bitmaskFinset S = ∑ b : Fin (k + 1), if b ∈ S then 2 ^ b.1 else 0 := by
    simp [bitmaskFinset, Finset.sum_ite_mem]
  have htail : bitmaskFinset (Finset.univ.filter fun b : Fin k ↦ b.succ ∈ S) =
      ∑ b : Fin k, if b.succ ∈ S then 2 ^ b.1 else 0 := by
    simp [bitmaskFinset, Finset.sum_filter]
  rw [hsum, htail, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

private theorem testBit_bitmaskFinset {k : ℕ} (S : Finset (Fin k)) (m : ℕ) :
    (bitmaskFinset S).testBit m = decide (∃ hm : m < k, ⟨m, hm⟩ ∈ S) := by
  induction k generalizing m with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp [bitmaskFinset]
  | succ k ih =>
    rw [bitmaskFinset_succ S]
    set S' : Finset (Fin k) := Finset.univ.filter fun b : Fin k ↦ b.succ ∈ S
    cases m with
    | zero =>
      by_cases h0 : (0 : Fin (k + 1)) ∈ S
      · have hmod : ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * bitmaskFinset S') % 2 = 1 := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; omega
        rw [Nat.testBit_zero, hmod]
        exact (decide_eq_true ⟨Nat.succ_pos k, h0⟩).symm
      · have hmod : ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * bitmaskFinset S') % 2 = 0 := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; omega
        rw [Nat.testBit_zero, hmod]
        exact (decide_eq_false fun ⟨_, hm⟩ ↦ h0 hm).symm
    | succ m' =>
      have hdiv : ((if (0 : Fin (k + 1)) ∈ S then 1 else 0) + 2 * bitmaskFinset S') / 2 =
          bitmaskFinset S' := by split_ifs <;> omega
      rw [Nat.testBit_succ, hdiv, ih S' m']
      congr 1; apply propext
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hm', hmem⟩ ↦ ⟨Nat.succ_lt_succ hm', hmem⟩,
        fun ⟨hm, hmem⟩ ↦ ⟨Nat.lt_of_succ_lt_succ hm, hmem⟩⟩

/-- The Pascal poset of size `2 ^ k` is order-isomorphic to the Boolean lattice `Finset (Fin k)`
ordered by inclusion. -/
def binaryPascalPoset_two_pow_orderIso_finset (k : ℕ) :
    (binaryPascalPosetMatrix (2 ^ k)).Poset ≃o Finset (Fin k) where
  toFun x := Finset.univ.filter fun b : Fin k ↦ (PosetMatrix.Poset.toFin x).1.testBit b.1 = true
  invFun S := PosetMatrix.Poset.ofFin ⟨bitmaskFinset S, bitmaskFinset_lt_two_pow S⟩
  left_inv x := by
    apply PosetMatrix.Poset.toFin.injective
    apply Fin.ext
    simp only [PosetMatrix.Poset.toFin_ofFin]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [testBit_bitmaskFinset]
    by_cases hm : m < k
    · simp [hm]
    · have hlt : (PosetMatrix.Poset.toFin x).1 < 2 ^ k := (PosetMatrix.Poset.toFin x).2
      have hfalse : (PosetMatrix.Poset.toFin x).1.testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hm, hfalse]
  right_inv S := by ext b; simp [testBit_bitmaskFinset]
  map_rel_iff' := fun {x y} ↦ by
    change (Finset.univ.filter fun b : Fin k ↦
        (PosetMatrix.Poset.toFin x).1.testBit b.1 = true) ⊆
      (Finset.univ.filter fun b : Fin k ↦
        (PosetMatrix.Poset.toFin y).1.testBit b.1 = true) ↔ x ≤ y
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      PosetMatrix.Poset.le_iff, binaryPascalPosetMatrix_apply, choose_mod_two_eq_one_iff]
    refine ⟨fun h m hm ↦ ?_, fun h ⦃b⦄ hb ↦ h b.1 hb⟩
    by_cases hmk : m < k
    · exact @h ⟨m, hmk⟩ hm
    · have hlt : (PosetMatrix.Poset.toFin x).1 < 2 ^ k := (PosetMatrix.Poset.toFin x).2
      have hfalse : (PosetMatrix.Poset.toFin x).1.testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hfalse] at hm; cases hm

/-- Principal-ideal bitmask order embedding `Fin n ↪o Fin (2 ^ n)` sending `x` to
`∑ y : Fin n, if A x y = 1 then 2 ^ y.1 else 0`, realizing any `A : PosetMatrix n` as a principal
subposet matrix of `binaryPascalPosetMatrix (2 ^ n)`. -/
def pascalSubposetOrderEmb {n : ℕ} (A : PosetMatrix n) : Fin n ↪o Fin (2 ^ n) :=
  OrderEmbedding.ofStrictMono
    (fun x : Fin n ↦ ⟨bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A x y = 1),
      bitmaskFinset_lt_two_pow _⟩)
    fun x z hxz ↦ by
      rw [Fin.lt_def]; dsimp
      let S_lt : Finset (Fin z.1) := Finset.univ.filter fun y : Fin z.1 ↦
        A x ⟨y.1, Nat.lt_trans y.2 z.2⟩ = 1
      have hEq : bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A x y = 1) =
          bitmaskFinset S_lt := by
        simp only [bitmaskFinset]
        refine Finset.sum_bij (fun y hy ↦ ⟨y.1, ?_⟩) (fun y hy ↦ ?_) (fun a _ b _ h ↦ ?_)
          (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact lt_of_le_of_lt (A.le_of_apply_eq_one hy) hxz
        · simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
        · have hval : a.1 = b.1 := congr_arg (@Fin.val z.1) h; exact Fin.ext hval
        · simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨⟨b.1, Nat.lt_trans b.2 z.2⟩, by simp [hb], rfl⟩
      have hlt_pow : bitmaskFinset S_lt < 2 ^ z.1 := bitmaskFinset_lt_two_pow S_lt
      have hpow_le : 2 ^ z.1 ≤ bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A z y = 1) := by
        have hz_mem : z ∈ (Finset.univ.filter fun y : Fin n ↦ A z y = 1) := by simp
        exact Finset.single_le_sum (f := fun b : Fin n ↦ 2 ^ b.1) (fun _ _ ↦ Nat.zero_le _) hz_mem
      omega

@[simp] theorem pascalSubposetOrderEmb_val {n : ℕ} (A : PosetMatrix n) (x : Fin n) :
    (pascalSubposetOrderEmb A x).1 = ∑ y : Fin n, if A x y = 1 then 2 ^ y.1 else 0 := by
  change bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A x y = 1) = _
  simp [bitmaskFinset, Finset.sum_filter]

@[simp] theorem binaryPascalPosetMatrix_subposet_pascalSubposetOrderEmb {n : ℕ}
    (A : PosetMatrix n) :
    (binaryPascalPosetMatrix (2 ^ n)).subposet (pascalSubposetOrderEmb A) = A := by
  ext r c
  rw [PosetMatrix.subposet_apply, binaryPascalPosetMatrix_apply]
  have hval_r : (pascalSubposetOrderEmb A r).1 =
      bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A r y = 1) := rfl
  have hval_c : (pascalSubposetOrderEmb A c).1 =
      bitmaskFinset (Finset.univ.filter fun y : Fin n ↦ A c y = 1) := rfl
  have hiff : Nat.choose (pascalSubposetOrderEmb A r).1 (pascalSubposetOrderEmb A c).1 % 2 = 1 ↔
      A r c = 1 := by
    rw [choose_mod_two_eq_one_iff, hval_r, hval_c]
    simp only [testBit_bitmaskFinset, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_exists_index]
    refine ⟨fun h ↦ ?_, fun hrc k hk hck ↦ ⟨hk, A.trans hrc hck⟩⟩
    obtain ⟨_, hrc⟩ := h c.1 c.2 (A.apply_diag c)
    exact hrc
  rcases A.apply_eq_zero_or_one r c with h0 | h1
  · rw [h0]
    have hmod : Nat.choose (pascalSubposetOrderEmb A r).1 (pascalSubposetOrderEmb A c).1 % 2 < 2 :=
      Nat.mod_lt _ (by omega)
    have hne1 : Nat.choose (pascalSubposetOrderEmb A r).1 (pascalSubposetOrderEmb A c).1 % 2 ≠ 1 :=
      fun h ↦ by rw [hiff.mp h] at h0; omega
    omega
  · rw [h1, hiff.mpr h1]

/-- Every `n × n` poset matrix `A` is a subposet matrix of `binaryPascalPosetMatrix (2 ^ n)`. -/
theorem isSubposetMatrix_binaryPascalPosetMatrix_two_pow {n : ℕ} (A : PosetMatrix n) :
    IsSubposetMatrix A (binaryPascalPosetMatrix (2 ^ n)) :=
  ⟨pascalSubposetOrderEmb A, binaryPascalPosetMatrix_subposet_pascalSubposetOrderEmb A⟩

/-- Universal submatrix theorem for the infinite binary Pascal matrix: every `A : PosetMatrix n`
admits an order embedding `e : Fin n ↪o ℕ` such that `binaryPascalMatrix.submatrix e e =
A.toMatrix`. -/
theorem exists_orderEmbedding_binaryPascalMatrix {n : ℕ} (A : PosetMatrix n) :
    ∃ e : Fin n ↪o ℕ, binaryPascalMatrix.submatrix e e = A.toMatrix := by
  let valEmb : Fin (2 ^ n) ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val fun _ _ h ↦ h
  refine ⟨(pascalSubposetOrderEmb A).trans valEmb, Matrix.ext fun r c ↦ ?_⟩
  exact congr_arg (fun M : PosetMatrix n ↦ M r c)
    (binaryPascalPosetMatrix_subposet_pascalSubposetOrderEmb A)

/-- Every finite poset `P` admits an order embedding into the Pascal poset of size
`2 ^ Fintype.card P`. -/
theorem exists_orderEmbedding_binaryPascalPoset (P : Type*) [Fintype P] [PartialOrder P] :
    Nonempty (P ↪o (binaryPascalPosetMatrix (2 ^ Fintype.card P)).Poset) := by
  obtain ⟨A, ⟨iso⟩⟩ := exists_orderIso_posetMatrix P
  let e : A.Poset ↪o (binaryPascalPosetMatrix (2 ^ Fintype.card P)).Poset :=
    { toFun := fun x ↦ PosetMatrix.Poset.ofFin
        (pascalSubposetOrderEmb A (PosetMatrix.Poset.toFin x))
      inj' := fun x y h ↦ PosetMatrix.Poset.toFin.injective
        ((pascalSubposetOrderEmb A).injective (PosetMatrix.Poset.ofFin.injective h))
      map_rel_iff' := fun {x y} ↦ Eq.to_iff (congr_arg
        (fun M : PosetMatrix (Fintype.card P) ↦
          M (PosetMatrix.Poset.toFin y) (PosetMatrix.Poset.toFin x) = 1)
        (binaryPascalPosetMatrix_subposet_pascalSubposetOrderEmb A)) }
  exact ⟨iso.toOrderEmbedding.trans e⟩

/-- The `n × n` minor `P_{n+1}(1|1)` obtained from `binaryPascalPosetMatrix (n + 1)` by deleting
its first row and first column (`0 : Fin (n + 1)`). -/
@[expose] def binaryPascalMinor (n : ℕ) : PosetMatrix n :=
  (binaryPascalPosetMatrix (n + 1)).subposet (Fin.succOrderEmb n)

theorem binaryPascalMinor_def (n : ℕ) :
    binaryPascalMinor n = (binaryPascalPosetMatrix (n + 1)).subposet (Fin.succOrderEmb n) := rfl

@[simp, grind =] theorem binaryPascalMinor_apply (n : ℕ) (r c : Fin n) :
    binaryPascalMinor n r c = Nat.choose (r.1 + 1) (c.1 + 1) % 2 := rfl

/-- Modular box decomposition of binary Pascal poset matrices (`1 ≤ n`):
`binaryPascalPosetMatrix (n + 1) ≍ posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor n)`.
-/
theorem binaryPascalPosetMatrix_heq_posetBox {n : ℕ} (hn : 1 ≤ n) :
    binaryPascalPosetMatrix (n + 1) ≍
      posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor n) := by
  have hsize : n + 1 = 2 + n - 1 := by omega
  refine PosetMatrix.heq_of_forall_apply hsize fun r c hr hc ↦ ?_
  have hr' : r < 2 + n - 1 := hsize ▸ hr
  have hc' : c < 2 + n - 1 := hsize ▸ hc
  change binaryPascalPosetMatrix (n + 1) ⟨r, hr⟩ ⟨c, hc⟩ =
    posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor n) ⟨r, hr'⟩ ⟨c, hc'⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · rw [posetBox_apply_of_not_mid _ 1 _ (by dsimp; omega)]; rfl
    · rw [posetBox_apply_of_not_mid _ 1 _ (by dsimp; omega)]
      have hproj_r : boxProj (1 : Fin 2) n ⟨0, hr'⟩ = 0 := rfl
      have hproj_c : boxProj (1 : Fin 2) n ⟨c, hc'⟩ = 1 :=
        boxProj_eq_self_of_mid (1 : Fin 2) n (by dsimp; omega) (by dsimp; omega)
      rw [hproj_r, hproj_c, binaryPascalPosetMatrix_apply, binaryPascalPosetMatrix_apply,
        Nat.choose_eq_zero_of_lt hc_pos]
      rfl
  · rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · rw [posetBox_apply_of_not_mid _ 1 _ (by dsimp; omega)]
      have hproj_r : boxProj (1 : Fin 2) n ⟨r, hr'⟩ = 1 :=
        boxProj_eq_self_of_mid (1 : Fin 2) n (by dsimp; omega) (by dsimp; omega)
      have hproj_c : boxProj (1 : Fin 2) n ⟨0, hc'⟩ = 0 := rfl
      rw [hproj_r, hproj_c, binaryPascalPosetMatrix_apply, binaryPascalPosetMatrix_apply]
      simp
    · rw [posetBox_apply_mid _ 1 _ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega), binaryPascalMinor_apply,
        binaryPascalPosetMatrix_apply]
      dsimp
      rw [Nat.sub_add_cancel hr_pos, Nat.sub_add_cancel hc_pos]

/-- Propositional-equality form of the modular box decomposition of binary Pascal poset matrices:
`binaryPascalPosetMatrix (2 + n) = posetBox (binaryPascalPosetMatrix 2) 1
(binaryPascalMinor (n + 1))` for every `n : ℕ`. -/
theorem binaryPascalPosetMatrix_eq_posetBox (n : ℕ) :
    binaryPascalPosetMatrix (2 + n) =
      posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor (n + 1)) := by
  have hheq := binaryPascalPosetMatrix_heq_posetBox (n := n + 1) (Nat.succ_pos n)
  have hsize : 2 + n = (n + 1) + 1 := by omega
  exact eq_of_heq ((PosetMatrix.heq_of_forall_apply hsize fun _ _ _ _ ↦ rfl).trans hheq)

/-- Modular box decomposition of `binaryPascalPosetMatrix n` for all `2 ≤ n`:
`binaryPascalPosetMatrix n ≍ posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor (n - 1))`.
-/
theorem binaryPascalPosetMatrix_two_le_heq_posetBox {n : ℕ} (hn : 2 ≤ n) :
    binaryPascalPosetMatrix n ≍
      posetBox (binaryPascalPosetMatrix 2) 1 (binaryPascalMinor (n - 1)) := by
  have hheq := binaryPascalPosetMatrix_heq_posetBox (n := n - 1) (by omega)
  have hsize : n = (n - 1) + 1 := by omega
  exact (PosetMatrix.heq_of_forall_apply hsize fun _ _ _ _ ↦ rfl).trans hheq

end Papers.arxiv_2401_06814
end
