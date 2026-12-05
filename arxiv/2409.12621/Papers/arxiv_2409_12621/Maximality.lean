module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Belk, Collin Bleak, Martyn Quick,
   Rachel Skipper, "The Maximality of $T$ in Thompson's group $V$", arXiv:2409.12621,
   https://arxiv.org/abs/2409.12621, DOI: https://doi.org/10.1007/s00013-025-02136-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Thompson.Swaps
public import Papers.arxiv_2409_12621.InterleavedSwaps
public import Papers.arxiv_2409_12621.ThreeCycleGeneration

/-!
# Maximality of Thompson's Group $T$ in Thompson's Group $V$

This module formalizes Theorem 3.7 (`\label{thm:max}`, lines 194–216) of J. Belk, C. Bleak,
M. Quick, and R. Skipper, *The maximality of $T$ in Thompson's group $V$* (`arXiv:2409.12621`,
*Archiv der Mathematik*, 2025, `TMaxInV.tex`):

1. **Finite-order reduction fixing a cone (`exists_finOrder_fixed_cone_of_notMem_thompsonT`)**:
   for any $a \in V \setminus T$, choosing a cyclic shift $b \in T$ matching the range tree of $a$
   to its domain tree while returning one leaf cone to itself yields a finite-order element
   $c = b a \in \langle a, T \rangle \setminus T$ fixing a basic Cantor cone pointwise.
2. **Normalization by $T$-conjugation (`exists_normalized_perm_of_notMem_thompsonT`)**:
   conjugating $c$ by elements of $T$ yields a tree permutation
   $c' = \mathrm{treePerm}\, D\, \sigma \in \langle a, T \rangle \setminus T$ fixing
   $0\mathfrak{C}$ pointwise and moving $10\mathfrak{C}$ strictly to the right (prefix $11$).
3. **Commutator $3$-cycle identity (`commutator_eq_coneThreeCycle`)**:
   taking the rightmost moved leaf $\alpha$ of $D$ together with its circular right neighbor
   $\gamma$ (necessarily fixed by $c'$) and conjugating $c'$ by $d \in T$ sending
   $\alpha \mapsto 10$ and $\gamma \mapsto 11$ yields $e = d c' d^{-1}$ fixing $11\mathfrak{C}$
   $10\mathfrak{C}$ into $0\mathfrak{C}$. Their commutator $[c', e]$ equals the cone $3$-cycle
   $(10\;\beta_3\;\beta_2)$ (equivalently $(\beta_2\;10\;\beta_3)$), which either has small
   support (generating $V$ with $T$ by `eq_top_of_thompsonT_le_of_coneThreeCycle_mem`) or forces
   $c' = (10\;11)$ (generating $V$ with $T$ by `eq_top_of_thompsonT_le_of_coneSwap_mem`).
4. **Maximality of $T$ in $V$**:
   `closure_insert_thompsonT_eq_top`, `eq_top_of_thompsonT_lt`, and `isCoatom_thompsonT`.

## Main declarations

- `Papers.arxiv_2409_12621.exists_finOrder_fixed_cone_of_notMem_thompsonT`,
- `Papers.arxiv_2409_12621.exists_normalized_perm_of_notMem_thompsonT`,
- `Papers.arxiv_2409_12621.commutator_eq_coneThreeCycle`,
- `Papers.arxiv_2409_12621.closure_insert_thompsonT_eq_top`,
- `Papers.arxiv_2409_12621.eq_top_of_thompsonT_lt`,
- `Papers.arxiv_2409_12621.isCoatom_thompsonT`.

## Source correspondence

- Source file: `TMaxInV.tex` (`arXiv:2409.12621`)
  - Section 3, lines 194–216:
    `Papers.arxiv_2409_12621.exists_finOrder_fixed_cone_of_notMem_thompsonT`,
    `Papers.arxiv_2409_12621.exists_normalized_perm_of_notMem_thompsonT`,
    `Papers.arxiv_2409_12621.commutator_eq_coneThreeCycle`,
    `Papers.arxiv_2409_12621.closure_insert_thompsonT_eq_top`,
    `Papers.arxiv_2409_12621.eq_top_of_thompsonT_lt`,
    `Papers.arxiv_2409_12621.isCoatom_thompsonT`.

## Formalization Notes

None.
-/

public section

open Set Function ThompsonGroupV PiNat BinaryTree
open scoped BinaryTree Finset

namespace Papers.arxiv_2409_12621

/-! ### 1. Finite-order reduction fixing a basic cone -/

private def shiftEquiv {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.1 + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext; dsimp
    have hk : k % n < n := Nat.mod_lt _ hn
    have hmod : ((i.1 + k) % n + (n - k % n)) % n = (i.1 + k + (n - k % n)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv := Nat.div_add_mod k n
    have hsum : i.1 + k + (n - k % n) = i.1 + n * (k / n) + n := by omega
    rw [hmod, hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  right_inv j := by
    apply Fin.ext; dsimp
    have hk : k % n < n := Nat.mod_lt _ hn
    have hmod : ((j.1 + (n - k % n)) % n + k) % n = (j.1 + (n - k % n) + k) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv := Nat.div_add_mod k n
    have hsum : j.1 + (n - k % n) + k = j.1 + n * (k / n) + n := by omega
    rw [hmod, hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

private lemma isCyclicEquiv_shiftEquiv {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsCyclicEquiv (shiftEquiv hn k) :=
  isCyclicEquiv_iff.mpr ⟨k, fun _ ↦ rfl⟩

private lemma shiftEquiv_apply_target {n : ℕ} (hn : 0 < n) (j i : Fin n) :
    shiftEquiv hn (n - j.1 + i.1) j = i := by
  apply Fin.ext; dsimp [shiftEquiv]
  have hj := j.2; have hi := i.2
  rw [show j.1 + (n - j.1 + i.1) = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma pred_mod_ne_of_succ_mod_ne {N x y : ℕ} (hx : x < N) (hy : y < N)
    (h : (y + 1) % N ≠ x) : (x + N - 1) % N ≠ y := by
  intro heq
  apply h
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at heq
    subst heq; rw [show N - 1 + 1 = N by omega, Nat.mod_self]
  · rw [show x + N - 1 = (x - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at heq
    subst heq; rw [show x - 1 + 1 = x by omega, Nat.mod_eq_of_lt hx]

/-- Given any element `a ∉ thompsonT`, left-multiplying `a` by an appropriate cyclic-shift
element `b ∈ thompsonT` yields a finite-order tree permutation `b * a = treePerm D σ ∉ thompsonT`
that fixes at least one leaf cone `wordCylinder (D.leafAddr i)` pointwise. -/
theorem exists_finOrder_fixed_cone_of_notMem_thompsonT {a : ThompsonGroupV}
    (ha : a ∉ thompsonT) :
    ∃ (b : ThompsonGroupV) (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves))
      (i : Fin D.numLeaves),
      b ∈ thompsonT ∧
      b * a = treePerm D σ ∧
      b * a ∉ thompsonT ∧
      IsOfFinOrder (b * a) ∧
      σ i = i := by
  obtain ⟨D, R, σ₀, rfl⟩ := exists_mkTreePair a
  have hcard : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ₀
  let i₀ : Fin D.numLeaves := ⟨0, D.numLeaves_pos⟩
  let j₀ : Fin D.numLeaves := finCongr hcard.symm (σ₀ i₀)
  let ρ : Fin R.numLeaves ≃ Fin D.numLeaves :=
    (finCongr hcard.symm).trans (shiftEquiv D.numLeaves_pos (D.numLeaves - j₀.1 + i₀.1))
  let b : ThompsonGroupV := mkTreePair R D ρ
  have hbT : b ∈ thompsonT := mkTreePair_mem_thompsonT_iff.mpr
    (isCyclicEquiv_iff.mpr ⟨D.numLeaves - j₀.1 + i₀.1, fun _ ↦ rfl⟩)
  let σ : Equiv.Perm (Fin D.numLeaves) := σ₀.trans ρ
  have hmul : b * mkTreePair D R σ₀ = treePerm D σ := by
    rw [treePerm_def]; exact mkTreePair_mul_same D R D σ₀ ρ
  have hcT : b * mkTreePair D R σ₀ ∉ thompsonT := by
    intro hmem
    have ha' : mkTreePair D R σ₀ = b⁻¹ * (b * mkTreePair D R σ₀) := by simp
    rw [ha'] at ha
    exact ha (thompsonT.mul_mem (thompsonT.inv_mem hbT) hmem)
  refine ⟨b, D, σ, i₀, hbT, hmul, hcT, ?_, ?_⟩
  · rw [hmul]; exact isOfFinOrder_treePerm D σ
  · dsimp [σ, ρ, Equiv.Perm.coe_mul, Equiv.trans_apply]
    exact shiftEquiv_apply_target D.numLeaves_pos j₀ i₀

/-! ### 2. Normalization by $T$-conjugation -/

private def rightComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .nil △ rightComb n

@[simp] private lemma numLeaves_rightComb (n : ℕ) : (rightComb n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightComb, ih, Nat.add_comm]

private lemma succ_mod_ne_self {N x : ℕ} (hN : 2 ≤ N) (hx : x < N) : (x + 1) % N ≠ x := by
  rcases eq_or_ne (x + 1) N with h | h
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma prefix_replicate_true_leafAddr_rightComb {n : ℕ} (j : Fin (rightComb n).numLeaves) :
    List.replicate j.1 true <+: (rightComb n).leafAddr j := by
  induction n with
  | zero =>
    obtain rfl : j = ⟨0, by simp⟩ := Fin.ext (by have := j.2; simp at this; omega)
    simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hj : j = ⟨0, (rightComb (n + 1)).numLeaves_pos⟩ := Fin.ext hj0
      subst hj; simp
    · let j' : Fin (rightComb n).numLeaves :=
        ⟨j.1 - 1, by have hj2 := j.2; simp at hj2 ⊢; omega⟩
      have hj1 : 1 ≤ j.1 := hjpos
      have hj_eq : j = Fin.natAdd (.nil : BinaryTree Unit).numLeaves j' := by
        apply Fin.ext; simp [j']; omega
      have h_step : ((.nil : BinaryTree Unit) △ rightComb n).leafAddr
          (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j') =
          true :: (rightComb n).leafAddr j' :=
        leafAddr_node_natAdd .nil (rightComb n) j'
      rw [hj_eq]
      refine Eq.subst
        (motive := fun l ↦
          List.replicate (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j').1 true <+: l)
        h_step.symm ?_
      have hsub : (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j').1 = j'.1 + 1 := by
        simp [Nat.add_comm]
      rw [hsub, List.replicate_succ]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih j'⟩

private lemma exists_min_moved_idx {N : ℕ} {σ : Equiv.Perm (Fin N)} (hne : σ ≠ 1) :
    ∃ m : Fin N, σ m ≠ m ∧ ∀ j : Fin N, j.1 < m.1 → σ j = j := by
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ σ i ≠ i
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne; ext i
    by_contra hi
    have hne_i : σ i ≠ i := fun h' ↦ hi (congrArg Fin.val h')
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    rw [h] at hmem; exact Finset.notMem_empty i hmem
  let m := S.min' hS_ne
  refine ⟨m, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2, fun j hj ↦ ?_⟩
  by_contra hjm
  have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩
  have hle : m ≤ j := Finset.min'_le S j hmem
  exact not_lt_of_ge hle hj

private lemma lt_apply_of_min_moved {N : ℕ} {σ : Equiv.Perm (Fin N)} {m : Fin N}
    (hm : σ m ≠ m) (hmin : ∀ j : Fin N, j.1 < m.1 → σ j = j) :
    m.1 < (σ m).1 := by
  rcases lt_trichotomy m.1 (σ m).1 with hlt | heq | hgt
  · exact hlt
  · exact False.elim (hm (Fin.ext heq.symm))
  · have hfix : σ (σ m) = σ m := hmin (σ m) hgt
    exact False.elim (hm (σ.injective hfix))

private lemma exists_conj_fix_zero_cone_of_notMem_thompsonT {a : ThompsonGroupV}
    (ha : a ∉ thompsonT) :
    ∃ (c : ThompsonGroupV) (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves)),
      c ∈ Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV)) ∧
      c = treePerm D σ ∧
      c ∉ thompsonT ∧
      2 ≤ D.numLeaves ∧
      D.leafAddr ⟨0, D.numLeaves_pos⟩ = [false] ∧
      σ ⟨0, D.numLeaves_pos⟩ = ⟨0, D.numLeaves_pos⟩ := by
  let H := Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV))
  have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hT : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  obtain ⟨b, D₀, τ₀, i₀, hbT, hba, hc₀T, hc₀_fin, hτ₀_fix⟩ :=
    exists_finOrder_fixed_cone_of_notMem_thompsonT ha
  let c₀ := b * a
  have hc₀H : c₀ ∈ H := H.mul_mem (hT hbT) haH
  have hτ₀_ne : τ₀ ≠ 1 := by
    rintro rfl
    apply hc₀T; rw [hba, map_one]; exact thompsonT.one_mem
  obtain ⟨m₀, hm₀, _⟩ := exists_min_moved_idx hτ₀_ne
  have hi₀_ne_m₀ : i₀ ≠ m₀ := fun h ↦ hm₀ (h ▸ hτ₀_fix)
  let S₃ : BinaryTree Unit := (.nil △ .nil) △ .nil
  let D₁ : BinaryTree Unit := D₀.graftAtLeaf i₀ S₃
  have hD₁_leaves : D₁.leaves =
      D₀.leaves.take i₀.1 ++
        [D₀.leafAddr i₀ ++ [false, false], D₀.leafAddr i₀ ++ [false, true],
          D₀.leafAddr i₀ ++ [true]] ++
        D₀.leaves.drop (i₀.1 + 1) := by
    have hS₃_leaves : S₃.leaves = [[false, false], [false, true], [true]] := by decide
    simpa [D₁, hS₃_leaves] using D₀.leaves_graftAtLeaf i₀ S₃
  have hD₁_num : D₁.numLeaves = D₀.numLeaves + 2 := by
    rw [← D₁.length_leaves, hD₁_leaves]; simp; omega
  have hgraft_num : (D₀.graftAtLeaf i₀ S₃).numLeaves = D₀.numLeaves + 2 := hD₁_num
  let u' := D₀.leafAddr i₀ ++ [false, true]
  let v := D₀.leafAddr m₀
  have htake_len : (D₀.leaves.take i₀.1).length = i₀.1 :=
    List.length_take_of_le (by rw [D₀.length_leaves]; exact i₀.2.le)
  have hu'_idx : D₁.leafAddr ⟨i₀.1 + 1, by omega⟩ = u' := by
    rw [leafAddr_def]; simp only [hD₁_leaves, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp [htake_len, u']
  have hv_idx : ∃ q : Fin D₁.numLeaves, D₁.leafAddr q = v ∧
      (q.1 + 1 < i₀.1 + 1 ∨ i₀.1 + 3 ≤ q.1) := by
    have hi₀_lt : i₀.1 < D₀.numLeaves := i₀.2
    have hm₀_lt : m₀.1 < D₀.numLeaves := m₀.2
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hi₀_ne_m₀) with hi_lt_m | hm_lt_i
    · refine ⟨⟨m₀.1 + 2, by omega⟩, ?_, Or.inr (by dsimp; omega)⟩
      rw [leafAddr_def]; simp only [hD₁_leaves]
      have hleft_len : (D₀.leaves.take i₀.1 ++
          [D₀.leafAddr i₀ ++ [false, false], D₀.leafAddr i₀ ++ [false, true],
            D₀.leafAddr i₀ ++ [true]]).length = i₀.1 + 3 := by simp [htake_len]
      rw [List.getElem_append_right (by rw [hleft_len]; omega), List.getElem_drop]
      simp only [v, leafAddr_def] at hleft_len ⊢; congr 1; omega
    · refine ⟨⟨m₀.1, by omega⟩, ?_, Or.inl (by dsimp; omega)⟩
      rw [leafAddr_def]; simp only [hD₁_leaves, List.append_assoc]
      rw [List.getElem_append_left (by rw [htake_len]; exact hm_lt_i), List.getElem_take]
      rfl
  obtain ⟨q, hq, hq_far⟩ := hv_idx
  let p : Fin D₁.numLeaves := ⟨i₀.1 + 1, by omega⟩
  have h4_D₁ : 4 ≤ D₁.numLeaves := by have := i₀.2; have := m₀.2; omega
  have hpq_ne : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hp_succ : (p.1 + 1) % D₁.numLeaves ≠ q.1 := by
    rw [Nat.mod_eq_of_lt (by dsimp [p]; omega)]; dsimp [p]; omega
  have hq_succ : (q.1 + 1) % D₁.numLeaves ≠ p.1 := by
    rcases eq_or_ne (q.1 + 1) D₁.numLeaves with hwrap | hnowrap
    · rw [hwrap, Nat.mod_self]; dsimp [p]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [p]; omega
  let B : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
  have hpair : ∀ {x y : Fin D₁.numLeaves}, x < y →
      (x.1 + 1) % D₁.numLeaves ≠ y.1 → (y.1 + 1) % D₁.numLeaves ≠ x.1 →
      IsOrderedAddrSeq ![D₁.leafAddr x, D₁.leafAddr y] ∧
        IsCircularInterleavedAddrSeq D₁ ![D₁.leafAddr x, D₁.leafAddr y] := by
    intro x y hxy hx_s hy_s
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [leafAddr_mem_leaves], ?_⟩
    · fin_cases i <;> fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact D₁.addrLt_leafAddr_iff.mpr hxy
      · exact False.elim (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hij)
      · exact False.elim (lt_irrefl _ hij)
    · intro i j hij
      fin_cases i
      · obtain rfl : x = j := (D₁.leafAddr_injective hij).symm
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> fin_cases k <;>
          have hv := congrArg Fin.val (D₁.leafAddr_injective hk) <;> dsimp at hv
        · exact succ_mod_ne_self (by omega) x.2 hv
        · exact hx_s hv
        · exact pred_mod_ne_of_succ_mod_ne x.2 x.2 (succ_mod_ne_self (by omega) x.2) hv
        · exact pred_mod_ne_of_succ_mod_ne x.2 y.2 hy_s hv
      · obtain rfl : y = j := (D₁.leafAddr_injective hij).symm
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> fin_cases k <;>
          have hv := congrArg Fin.val (D₁.leafAddr_injective hk) <;> dsimp at hv
        · exact hy_s hv
        · exact succ_mod_ne_self (by omega) y.2 hv
        · exact pred_mod_ne_of_succ_mod_ne y.2 x.2 hx_s hv
        · exact pred_mod_ne_of_succ_mod_ne y.2 y.2 (succ_mod_ne_self (by omega) y.2) hv
  have ht₁ : ∃ t₁ ∈ thompsonT, ∀ w : ℕ → Bool,
      t₁ • PiNat.prependWord u' w = PiNat.prependWord [false, false] w := by
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hpq_ne) with hpq_lt | hqp_lt
    · let α : Fin 2 → List Bool := ![u', v]
      let β : Fin 2 → List Bool := ![[false, false], [true, false]]
      obtain ⟨hord, hint⟩ := hpair hpq_lt hp_succ hq_succ
      have hα_ord : IsOrderedAddrSeq α := by simpa [α, ← hu'_idx, ← hq] using hord
      have hα_int : IsCircularInterleavedAddrSeq D₁ α := by simpa [α, ← hu'_idx, ← hq] using hint
      have hβ_ord : IsOrderedAddrSeq β := by decide
      have hβ_int : IsCircularInterleavedAddrSeq B β := by decide
      obtain ⟨t₁, ht₁T, ht₁_smul⟩ :=
        exists_thompsonT_smul_prependWord_of_circularInterleaved hα_ord hα_int hβ_ord hβ_int
      exact ⟨t₁, ht₁T, fun w ↦ ht₁_smul 0 w⟩
    · let α : Fin 2 → List Bool := ![v, u']
      let β : Fin 2 → List Bool := ![[false, false], [true, false]]
      obtain ⟨hord, hint⟩ := hpair hqp_lt hq_succ hp_succ
      have hα_ord : IsOrderedAddrSeq α := by simpa [α, ← hu'_idx, ← hq] using hord
      have hα_int : IsCircularInterleavedAddrSeq D₁ α := by simpa [α, ← hu'_idx, ← hq] using hint
      have hβ_ord : IsOrderedAddrSeq β := by decide
      have hβ_int : IsCircularInterleavedAddrSeq B β := by decide
      obtain ⟨t₀, ht₀T, ht₀_smul⟩ :=
        exists_thompsonT_smul_prependWord_of_circularInterleaved hα_ord hα_int hβ_ord hβ_int
      let rot : ThompsonGroupV := mkTreePair B B (shiftEquiv (by decide) 2)
      have hrotT : rot ∈ thompsonT :=
        mkTreePair_mem_thompsonT_iff.mpr (isCyclicEquiv_shiftEquiv _ _)
      refine ⟨rot * t₀, thompsonT.mul_mem hrotT ht₀T, fun w ↦ ?_⟩
      have h1 : t₀ • PiNat.prependWord u' w = PiNat.prependWord [true, false] w := ht₀_smul 1 w
      rw [mul_smul, h1]
      refine (mkTreePair_smul_prependWord B B (shiftEquiv (by decide) 2) ⟨2, by decide⟩ w).trans ?_
      congr 1; decide
  obtain ⟨t₁, ht₁T, ht₁_smul⟩ := ht₁
  let D_F : BinaryTree Unit := (.nil △ .nil) △ (.nil △ .nil)
  let R_F : BinaryTree Unit := .nil △ ((.nil △ .nil) △ .nil)
  let gF : ThompsonGroupV := mkTreePair D_F R_F (Equiv.refl _)
  have hgFT : gF ∈ thompsonT :=
    thompsonF_le_thompsonT (mkTreePair_mem_thompsonF_iff.mpr (isOrderEquiv_refl _))
  let t := gF * t₁
  have htT : t ∈ thompsonT := thompsonT.mul_mem hgFT ht₁T
  let c := t * c₀ * t⁻¹
  have hcH : c ∈ H := H.mul_mem (H.mul_mem (hT htT) hc₀H) (hT (thompsonT.inv_mem htT))
  have hcT : c ∉ thompsonT := by
    intro hmem
    have hba_eq : b * a = t⁻¹ * c * t := by dsimp [c, c₀]; simp [mul_assoc]
    rw [hba_eq] at hc₀T
    exact hc₀T (thompsonT.mul_mem (thompsonT.mul_mem (thompsonT.inv_mem htT) hmem) htT)
  have hc_fix0 : ∀ w : ℕ → Bool, c • PiNat.prependWord [false] w = PiNat.prependWord [false] w := by
    intro w
    have ht_u' : t • PiNat.prependWord u' w = PiNat.prependWord [false] w := by
      dsimp [t]; rw [mul_smul, ht₁_smul w]
      exact mkTreePair_smul_prependWord D_F R_F (Equiv.refl _) ⟨0, by decide⟩ w
    have ht_inv : t⁻¹ • PiNat.prependWord [false] w = PiNat.prependWord u' w := by
      rw [← ht_u', inv_smul_smul]
    have hc₀_u' : c₀ • PiNat.prependWord u' w = PiNat.prependWord u' w := by
      dsimp [c₀, u']
      rw [hba, PiNat.prependWord_append, treePerm_smul_prependWord, hτ₀_fix,
        ← PiNat.prependWord_append]
    dsimp [c]; rw [mul_smul, mul_smul, ht_inv, hc₀_u', ht_u']
  have hc_fin : IsOfFinOrder c := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hc₀_fin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    dsimp [c]
    rw [conj_pow, hpow, mul_one, mul_inv_cancel]
  obtain ⟨D₂, σ₂, hc_perm⟩ := isOfFinOrder_iff_exists_treePerm.mp hc_fin
  rcases D₂ with _ | ⟨⟨⟩, L₂, R₂⟩
  · exfalso; apply hcT
    have hσ₂_one : σ₂ = 1 := by
      ext i : 1; apply Fin.ext
      simp only [Equiv.Perm.coe_one, id_eq]
      have hi : i.1 < 1 := i.2
      have hσi : (σ₂ i).1 < 1 := (σ₂ i).2
      omega
    rw [← hc_perm, hσ₂_one, map_one]; exact thompsonT.one_mem
  · let D : BinaryTree Unit := .nil △ R₂
    have hD_num : D.numLeaves = R₂.numLeaves + 1 := by simp [D, Nat.add_comm]
    have hD_leaf0 : D.leafAddr ⟨0, D.numLeaves_pos⟩ = [false] := rfl
    have hR₂_eq : ∀ j : Fin R₂.numLeaves,
        σ₂ (Fin.natAdd L₂.numLeaves j) ≠ Fin.natAdd L₂.numLeaves j →
        L₂.numLeaves ≤ (σ₂ (Fin.natAdd L₂.numLeaves j)).1 := by
      intro j hj
      by_contra hlt
      push Not at hlt
      let iL : Fin L₂.numLeaves := ⟨(σ₂ (Fin.natAdd L₂.numLeaves j)).1, hlt⟩
      have hpt : c • PiNat.prependWord ((L₂ △ R₂).leafAddr (Fin.natAdd L₂.numLeaves j))
          (fun _ ↦ false) =
          PiNat.prependWord ((L₂ △ R₂).leafAddr (Fin.castAdd R₂.numLeaves iL)) (fun _ ↦ false) := by
        have hstep :=
          treePerm_smul_prependWord (L₂ △ R₂) σ₂ (Fin.natAdd L₂.numLeaves j) (fun _ ↦ false)
        rw [← hc_perm]
        refine hstep.trans ?_
        congr 1
      have hmem0 : PiNat.prependWord ((L₂ △ R₂).leafAddr (Fin.castAdd R₂.numLeaves iL))
          (fun _ ↦ false) ∈ PiNat.wordCylinder [false] := by
        rw [leafAddr_node_castAdd]
        exact PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
          obtain rfl : k = 0 := by simpa using hk
          exact PiNat.mem_wordCylinder_iff.mp
            (PiNat.prependWord_mem_wordCylinder (false :: L₂.leafAddr iL) (fun _ ↦ false))
            0 (by simp)
      rw [← PiNat.range_prependWord] at hmem0
      obtain ⟨w₀, hw₀⟩ := hmem0
      have hfix := hc_fix0 w₀
      rw [hw₀, ← hpt] at hfix
      have hinj := c.1.injective hfix
      rw [hpt] at hinj
      have hidx_eq : Fin.castAdd R₂.numLeaves iL = Fin.natAdd L₂.numLeaves j := by
        by_contra hne_idx
        have hdisj := PiNat.disjoint_wordCylinder_iff_incomparable.mpr
          ((L₂ △ R₂).incomparable_leafAddr_of_ne hne_idx)
        refine Set.disjoint_left.mp hdisj
          (PiNat.prependWord_mem_wordCylinder _ (fun _ ↦ false)) ?_
        rw [hinj]
        exact PiNat.prependWord_mem_wordCylinder _ (fun _ ↦ false)
      have hval := congrArg Fin.val hidx_eq
      simp [iL] at hval; omega
    let fR : Fin R₂.numLeaves → Fin R₂.numLeaves := fun j ↦
      if h : (σ₂ (Fin.natAdd L₂.numLeaves j)).1 = (Fin.natAdd L₂.numLeaves j).1 then j
      else ⟨(σ₂ (Fin.natAdd L₂.numLeaves j)).1 - L₂.numLeaves, by
        have hge := hR₂_eq j (fun h' ↦ h (congrArg Fin.val h'))
        have hlt : (σ₂ (Fin.natAdd L₂.numLeaves j)).1 < L₂.numLeaves + R₂.numLeaves :=
          (σ₂ (Fin.natAdd L₂.numLeaves j)).2
        omega⟩
    have hfR_inj : Function.Injective fR := by
      intro j₁ j₂ heq
      dsimp [fR] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact heq
      · have hge := hR₂_eq j₂ (fun h' ↦ h₂ (congrArg Fin.val h'))
        have hval := congrArg Fin.val heq; dsimp at hval
        have hidx : σ₂ (Fin.natAdd L₂.numLeaves j₂) = Fin.natAdd L₂.numLeaves j₁ := by
          apply Fin.ext; simp; omega
        have h1_eq : σ₂ (Fin.natAdd L₂.numLeaves j₁) = Fin.natAdd L₂.numLeaves j₁ := Fin.ext h₁
        have hv : L₂.numLeaves + j₂.1 = L₂.numLeaves + j₁.1 :=
          congrArg Fin.val (σ₂.injective (hidx.trans h1_eq.symm))
        exact Fin.ext (by omega)
      · have hge := hR₂_eq j₁ (fun h' ↦ h₁ (congrArg Fin.val h'))
        have hval := congrArg Fin.val heq; dsimp at hval
        have hidx : σ₂ (Fin.natAdd L₂.numLeaves j₁) = Fin.natAdd L₂.numLeaves j₂ := by
          apply Fin.ext; simp; omega
        have h2_eq : σ₂ (Fin.natAdd L₂.numLeaves j₂) = Fin.natAdd L₂.numLeaves j₂ := Fin.ext h₂
        have hv : L₂.numLeaves + j₁.1 = L₂.numLeaves + j₂.1 :=
          congrArg Fin.val (σ₂.injective (hidx.trans h2_eq.symm))
        exact Fin.ext (by omega)
      · have hge₁ := hR₂_eq j₁ (fun h' ↦ h₁ (congrArg Fin.val h'))
        have hge₂ := hR₂_eq j₂ (fun h' ↦ h₂ (congrArg Fin.val h'))
        have hval := congrArg Fin.val heq; dsimp at hval
        have hidx : σ₂ (Fin.natAdd L₂.numLeaves j₁) = σ₂ (Fin.natAdd L₂.numLeaves j₂) := by
          apply Fin.ext; simp; omega
        have hv : L₂.numLeaves + j₁.1 = L₂.numLeaves + j₂.1 :=
          congrArg Fin.val (σ₂.injective hidx)
        exact Fin.ext (by omega)
    let eR : Equiv.Perm (Fin R₂.numLeaves) :=
      Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR_inj)
    let fD : Fin D.numLeaves → Fin D.numLeaves := fun i ↦
      if hi0 : i.1 = 0 then ⟨0, D.numLeaves_pos⟩
      else ⟨(eR ⟨i.1 - 1, by have := i.2; simp [D] at this; omega⟩).1 + 1, by
        have := (eR ⟨i.1 - 1, by have := i.2; simp [D] at this; omega⟩).2; simp [D]; omega⟩
    have hfD_inj : Function.Injective fD := by
      intro i₁ i₂ heq
      dsimp [fD] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact Fin.ext (h₁.trans h₂.symm)
      · have := congrArg Fin.val heq; simp at this
      · have := congrArg Fin.val heq; simp at this
      · have hval := congrArg Fin.val heq; dsimp at hval
        have heR_eq : eR ⟨i₁.1 - 1, by have := i₁.2; simp [D] at this; omega⟩ =
            eR ⟨i₂.1 - 1, by have := i₂.2; simp [D] at this; omega⟩ :=
          Fin.ext (by omega)
        have hsub := congrArg Fin.val (eR.injective heR_eq); dsimp at hsub
        exact Fin.ext (by omega)
    let σ' : Equiv.Perm (Fin D.numLeaves) :=
      Equiv.ofBijective fD (Finite.injective_iff_bijective.mp hfD_inj)
    have hσ'0 : σ' ⟨0, D.numLeaves_pos⟩ = ⟨0, D.numLeaves_pos⟩ := by
      apply Fin.ext; simp [σ', fD]
    have hc_eq : c = treePerm D σ' := by
      refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
      change c • x = treePerm D σ' • x
      cases hx0 : x 0
      · have hmem : x ∈ PiNat.wordCylinder [false] :=
          PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
            obtain rfl : k = 0 := by simpa using hk
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨w, rfl⟩ := hmem
        rw [hc_fix0 w]
        change PiNat.prependWord [false] w =
          treePerm D σ' • PiNat.prependWord (D.leafAddr ⟨0, D.numLeaves_pos⟩) w
        rw [treePerm_smul_prependWord, hσ'0]; rfl
      · have hmem : x ∈ PiNat.wordCylinder [true] :=
          PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
            obtain rfl : k = 0 := by simpa using hk
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨y, rfl⟩ := hmem
        have hy_decomp : y = PiNat.prependWord (R₂.leafAddr (R₂.leafIdx y)) (R₂.leafTail y) :=
          (R₂.prependWord_leafAddr_leafTail y).symm
        let j := R₂.leafIdx y
        let w := R₂.leafTail y
        have hpre : PiNat.prependWord [true] y =
            PiNat.prependWord ((L₂ △ R₂).leafAddr (Fin.natAdd L₂.numLeaves j)) w := by
          rw [hy_decomp, leafAddr_node_natAdd, ← PiNat.prependWord_append]; rfl
        have hpreD : PiNat.prependWord [true] y =
            PiNat.prependWord
              ((.nil △ R₂).leafAddr (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j)) w := by
          rw [hy_decomp, leafAddr_node_natAdd, ← PiNat.prependWord_append]; rfl
        have h_lhs := treePerm_smul_prependWord (L₂ △ R₂) σ₂ (Fin.natAdd L₂.numLeaves j) w
        have h_rhs := treePerm_smul_prependWord (.nil △ R₂) σ'
          (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j) w
        conv_lhs => rw [hpre, ← hc_perm, h_lhs]
        conv_rhs =>
          rw [hpreD]
          change treePerm (.nil △ R₂) σ' •
            PiNat.prependWord
              ((.nil △ R₂).leafAddr (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j)) w
          rw [h_rhs]
        have hσ'j : σ' (Fin.natAdd (.nil : BinaryTree Unit).numLeaves j) =
            Fin.natAdd (.nil : BinaryTree Unit).numLeaves (eR j) := by
          apply Fin.ext; dsimp [σ', fD]; simp; omega
        rw [hσ'j, leafAddr_node_natAdd]
        dsimp [eR, fR]
        split_ifs with hfix
        · have hfix' : σ₂ (Fin.natAdd L₂.numLeaves j) = Fin.natAdd L₂.numLeaves j := Fin.ext hfix
          congr 1
          exact (congrArg (L₂ △ R₂).leafAddr hfix').trans (leafAddr_node_natAdd L₂ R₂ j)
        · have hge := hR₂_eq j (fun h' ↦ hfix (congrArg Fin.val h'))
          let rIdx : Fin R₂.numLeaves :=
            ⟨(σ₂ (Fin.natAdd L₂.numLeaves j)).1 - L₂.numLeaves, by
              have hlt : (σ₂ (Fin.natAdd L₂.numLeaves j)).1 < L₂.numLeaves + R₂.numLeaves :=
                (σ₂ (Fin.natAdd L₂.numLeaves j)).2
              omega⟩
          have hidx_eq : σ₂ (Fin.natAdd L₂.numLeaves j) = Fin.natAdd L₂.numLeaves rIdx := by
            apply Fin.ext; simp [rIdx]; omega
          congr 1
          exact (congrArg (L₂ △ R₂).leafAddr hidx_eq).trans (leafAddr_node_natAdd L₂ R₂ rIdx)
    have hD_ge2 : 2 ≤ D.numLeaves := by
      by_contra hlt
      have h1 : D.numLeaves = 1 := by have := D.numLeaves_pos; omega
      have hσ'_one : σ' = 1 := by
        ext i : 1; apply Fin.ext; have := i.2; have := (σ' i).2; omega
      apply hcT; rw [hc_eq, hσ'_one, map_one]; exact thompsonT.one_mem
    exact ⟨c, D, σ', hcH, hc_eq, hcT, hD_ge2, hD_leaf0, hσ'0⟩

/-- Conjugating a finite-order permutation fixing `0𝔮` pointwise by a further order-preserving
element of `thompsonF ≤ thompsonT` normalizes `c = treePerm D σ ∈ ⟨a, T⟩ \ T` so that `0` and
`10` are the first two leaves of `D`, `c` fixes `0𝔮` pointwise, and `c` moves `10𝔮` strictly to
the right (into a leaf with prefix `11`). -/
theorem exists_normalized_perm_of_notMem_thompsonT {a : ThompsonGroupV}
    (ha : a ∉ thompsonT) :
    ∃ (c : ThompsonGroupV) (D : BinaryTree Unit) (σ : Equiv.Perm (Fin D.numLeaves))
      (_ : c ∈ Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV)))
      (_ : c = treePerm D σ) (_ : c ∉ thompsonT) (h3 : 3 ≤ D.numLeaves),
      D.leafAddr ⟨0, by omega⟩ = [false] ∧
      D.leafAddr ⟨1, by omega⟩ = [true, false] ∧
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      2 ≤ (σ ⟨1, by omega⟩).1 := by
  let H := Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV))
  have hT : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  obtain ⟨c₂, D₂, σ₂, hc₂H, hc₂_perm, hc₂T, hD₂_ge2, hD₂_0, hσ₂_0⟩ :=
    exists_conj_fix_zero_cone_of_notMem_thompsonT ha
  have hσ₂_ne : σ₂ ≠ 1 := by
    rintro rfl; apply hc₂T; rw [hc₂_perm, map_one]; exact thompsonT.one_mem
  obtain ⟨m₁, hm₁_ne, hm₁_min⟩ := exists_min_moved_idx hσ₂_ne
  have hm₁_lt_apply : m₁.1 < (σ₂ m₁).1 := lt_apply_of_min_moved hm₁_ne hm₁_min
  have hm₁_ge1 : 1 ≤ m₁.1 := by
    by_contra h0
    have hm₁0 : m₁ = ⟨0, D₂.numLeaves_pos⟩ := Fin.ext (show m₁.1 = 0 by omega)
    exact hm₁_ne (hm₁0 ▸ hσ₂_0)
  let M := D₂.numLeaves
  have hM3 : 3 ≤ M := by have := (σ₂ m₁).2; dsimp [M]; omega
  rcases D₂ with _ | ⟨⟨⟩, L₂, R₂⟩
  · simp [M] at hM3
  · have hL₂_nil : L₂ = .nil := by
      rcases L₂ with _ | ⟨⟨⟩, a₁, b₁⟩
      · rfl
      · exfalso
        have h0_a : 0 < a₁.numLeaves := a₁.numLeaves_pos
        have h0_eq : (⟨0, ((a₁ △ b₁) △ R₂).numLeaves_pos⟩ : Fin ((a₁ △ b₁) △ R₂).numLeaves) =
            Fin.castAdd R₂.numLeaves (Fin.castAdd b₁.numLeaves ⟨0, h0_a⟩) := Fin.ext (by simp)
        have haddr : ((a₁ △ b₁) △ R₂).leafAddr ⟨0, ((a₁ △ b₁) △ R₂).numLeaves_pos⟩ =
            false :: false :: a₁.leafAddr ⟨0, h0_a⟩ := by
          rw [h0_eq]
          refine (leafAddr_node_castAdd (a₁ △ b₁) R₂ (Fin.castAdd b₁.numLeaves ⟨0, h0_a⟩)).trans ?_
          congr 1
          exact leafAddr_node_castAdd a₁ b₁ ⟨0, h0_a⟩
        rw [haddr] at hD₂_0; cases hD₂_0
    subst hL₂_nil
    have hM_eq : (.nil △ R₂).numLeaves = M := rfl
    have hR₂_num : R₂.numLeaves = M - 1 := by simp [M]
    let k := m₁.1
    have hk_ge1 : 1 ≤ k := hm₁_ge1
    have hk_lt_apply : k < (σ₂ m₁).1 := hm₁_lt_apply
    have hm₁_apply_lt_M : (σ₂ m₁).1 < M := hM_eq ▸ (σ₂ m₁).2
    let L_exp := rightComb (k - 1)
    have hL_exp_num : L_exp.numLeaves = k := by simp [L_exp]; omega
    let L_fix := rightComb (2 * k - 2)
    have hL_fix_num : L_fix.numLeaves = 2 * k - 1 := by simp [L_fix]; omega
    let R_sub := (.nil : BinaryTree Unit) △ rightComb (M - k - 2)
    have hR_sub_num : R_sub.numLeaves = M - k := by simp [R_sub, Nat.add_comm]; omega
    let D_exp := L_exp △ R₂
    let R_exp := L_fix △ R_sub
    have hD_exp_num : D_exp.numLeaves = k + (M - 1) := by simp [D_exp, hL_exp_num, hR₂_num]
    have hR_exp_num : R_exp.numLeaves = k + (M - 1) := by
      simp [R_exp, hL_fix_num, hR_sub_num]; omega
    let g_shift : ThompsonGroupV :=
      mkTreePair D_exp R_exp (finCongr (hD_exp_num.trans hR_exp_num.symm))
    have hg_shift_T : g_shift ∈ thompsonT :=
      thompsonF_le_thompsonT (mkTreePair_mem_thompsonF_iff.mpr (isOrderEquiv_iff.mpr fun _ ↦ rfl))
    let c := g_shift * c₂ * g_shift⁻¹
    have hcH : c ∈ H :=
      H.mul_mem (H.mul_mem (hT hg_shift_T) hc₂H) (hT (thompsonT.inv_mem hg_shift_T))
    have hcT : c ∉ thompsonT := by
      intro hmem
      have hc₂_eq : c₂ = g_shift⁻¹ * c * g_shift := by dsimp [c]; simp [mul_assoc]
      rw [hc₂_eq] at hc₂T
      exact hc₂T (thompsonT.mul_mem
        (thompsonT.mul_mem (thompsonT.inv_mem hg_shift_T) hmem) hg_shift_T)
    let D : BinaryTree Unit := .nil △ R_sub
    have hD_num : D.numLeaves = M - k + 1 := by simp [D, hR_sub_num]; omega
    have hD_0 : D.leafAddr ⟨0, by omega⟩ = [false] := rfl
    have hD_1 : D.leafAddr ⟨1, by omega⟩ = [true, false] := rfl
    let τ_exp : Equiv.Perm (Fin D_exp.numLeaves) :=
      Equiv.ofBijective
        (fun i : Fin D_exp.numLeaves ↦
          if hi : i.1 < k then i
          else
            have hi_D : i.1 < k + (M - 1) := hD_exp_num ▸ i.2
            ⟨(σ₂ ⟨i.1 - k + 1, by omega⟩).1 - 1 + k, by
              have hne1 : (⟨i.1 - k + 1, by omega⟩ : Fin (.nil △ R₂).numLeaves) ≠
                  ⟨0, (.nil △ R₂).numLeaves_pos⟩ :=
                Fin.ext_iff.not.mpr (by dsimp; omega)
              have happly_ne0 : (σ₂ ⟨i.1 - k + 1, by omega⟩).1 ≠ 0 := by
                intro h0
                have := σ₂.injective ((Fin.ext h0).trans hσ₂_0.symm)
                exact hne1 this
              have hlt : (σ₂ ⟨i.1 - k + 1, by omega⟩).1 < (.nil △ R₂).numLeaves :=
                (σ₂ ⟨i.1 - k + 1, by omega⟩).2
              have hD_M : D_exp.numLeaves = k + ((.nil △ R₂).numLeaves - 1) := hD_exp_num
              omega⟩)
        (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by
          dsimp at heq
          split_ifs at heq with h₁ h₂ h₂
          · exact heq
          · have hval := congrArg Fin.val heq; dsimp at hval; omega
          · have hval := congrArg Fin.val heq; dsimp at hval; omega
          · have hval := congrArg Fin.val heq
            have hi₁_D : i₁.1 < k + (M - 1) := hD_exp_num ▸ i₁.2
            have hi₂_D : i₂.1 < k + (M - 1) := hD_exp_num ▸ i₂.2
            let j₁ : Fin (.nil △ R₂).numLeaves := ⟨i₁.1 - k + 1, by omega⟩
            let j₂ : Fin (.nil △ R₂).numLeaves := ⟨i₂.1 - k + 1, by omega⟩
            change (σ₂ j₁).1 - 1 + k = (σ₂ j₂).1 - 1 + k at hval
            clear heq
            have hne₁ : j₁ ≠ ⟨0, (.nil △ R₂).numLeaves_pos⟩ :=
              Fin.ext_iff.not.mpr (by dsimp [j₁]; omega)
            have hne₂ : j₂ ≠ ⟨0, (.nil △ R₂).numLeaves_pos⟩ :=
              Fin.ext_iff.not.mpr (by dsimp [j₂]; omega)
            have ha₁ : (σ₂ j₁).1 ≠ 0 :=
              fun h0 ↦ hne₁ (σ₂.injective ((Fin.ext h0).trans hσ₂_0.symm))
            have ha₂ : (σ₂ j₂).1 ≠ 0 :=
              fun h0 ↦ hne₂ (σ₂.injective ((Fin.ext h0).trans hσ₂_0.symm))
            have hval' : (σ₂ j₁).1 = (σ₂ j₂).1 := by omega
            have hσ_eq : j₁ = j₂ := σ₂.injective (Fin.ext hval')
            have hidx := congrArg Fin.val hσ_eq; dsimp [j₁, j₂] at hidx
            exact Fin.ext (by omega))
    have hc₂_exp : c₂ = treePerm D_exp τ_exp := by
      refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
      change c₂ • x = treePerm D_exp τ_exp • x
      cases hx0 : x 0
      · have hmem : x ∈ PiNat.wordCylinder [false] :=
          PiNat.mem_wordCylinder_iff.mpr fun n hn ↦ by
            obtain rfl : n = 0 := by simpa using hn
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨w, rfl⟩ := hmem
        have hc₂_fix0 : c₂ • PiNat.prependWord [false] w = PiNat.prependWord [false] w := by
          rw [hc₂_perm]
          change treePerm (.nil △ R₂) σ₂ •
            PiNat.prependWord ((.nil △ R₂).leafAddr ⟨0, (.nil △ R₂).numLeaves_pos⟩) w = _
          rw [treePerm_smul_prependWord, hσ₂_0]; rfl
        rw [hc₂_fix0]
        let jL := L_exp.leafIdx w
        let wL := L_exp.leafTail w
        have hdecomp : PiNat.prependWord [false] w =
            PiNat.prependWord ((L_exp △ R₂).leafAddr (Fin.castAdd R₂.numLeaves jL)) wL := by
          rw [← L_exp.prependWord_leafAddr_leafTail w, leafAddr_node_castAdd,
            ← PiNat.prependWord_append]
          rfl
        rw [hdecomp]
        have h_step :=
          treePerm_smul_prependWord (L_exp △ R₂) τ_exp (Fin.castAdd R₂.numLeaves jL) wL
        have hfix_jL : τ_exp (Fin.castAdd R₂.numLeaves jL) = Fin.castAdd R₂.numLeaves jL := by
          apply Fin.ext
          have hjL_D : (Fin.castAdd R₂.numLeaves jL).1 < D_exp.numLeaves := by
            have := jL.2; simp [hL_exp_num, hD_exp_num] at this ⊢; omega
          change (τ_exp ⟨(Fin.castAdd R₂.numLeaves jL).1, hjL_D⟩).1 =
            (Fin.castAdd R₂.numLeaves jL).1
          dsimp [τ_exp, Equiv.ofBijective]
          split_ifs with hlt
          · rfl
          · exfalso; have := jL.2; omega
        exact (h_step.trans (by rw [hfix_jL])).symm
      · have hmem : x ∈ PiNat.wordCylinder [true] :=
          PiNat.mem_wordCylinder_iff.mpr fun n hn ↦ by
            obtain rfl : n = 0 := by simpa using hn
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨y, rfl⟩ := hmem
        let jR := R₂.leafIdx y
        let wR := R₂.leafTail y
        have hy_eq : PiNat.prependWord [true] y =
            PiNat.prependWord
              ((.nil △ R₂).leafAddr (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)) wR := by
          rw [← R₂.prependWord_leafAddr_leafTail y, leafAddr_node_natAdd,
            ← PiNat.prependWord_append]
          rfl
        have hy_exp : PiNat.prependWord [true] y =
            PiNat.prependWord ((L_exp △ R₂).leafAddr (Fin.natAdd L_exp.numLeaves jR)) wR := by
          rw [← R₂.prependWord_leafAddr_leafTail y, leafAddr_node_natAdd,
            ← PiNat.prependWord_append]
          rfl
        conv_lhs => rw [hy_eq]
        conv_rhs => rw [hy_exp]
        rw [hc₂_perm]
        have h_lhs := treePerm_smul_prependWord (.nil △ R₂) σ₂
          (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR) wR
        have h_rhs := treePerm_smul_prependWord (L_exp △ R₂) τ_exp
          (Fin.natAdd L_exp.numLeaves jR) wR
        rw [h_lhs, h_rhs]
        have hjR_ne0 :
            Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR ≠ ⟨0, (.nil △ R₂).numLeaves_pos⟩ :=
          Fin.ext_iff.not.mpr (by simp)
        have hσ_ne0 : (σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).1 ≠ 0 :=
          fun h0 ↦ hjR_ne0 (σ₂.injective ((Fin.ext h0).trans hσ₂_0.symm))
        let jR' : Fin R₂.numLeaves :=
          ⟨(σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).1 - 1, by
            have hlt := (σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).2
            simp at hlt; omega⟩
        have hσ_eq : σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR) =
            Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR' := by
          apply Fin.ext
          change (σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).1 =
            1 + ((σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).1 - 1)
          omega
        have hτ_eq : τ_exp (Fin.natAdd L_exp.numLeaves jR) = Fin.natAdd L_exp.numLeaves jR' := by
          apply Fin.ext
          have hjR_D : (Fin.natAdd L_exp.numLeaves jR).1 < D_exp.numLeaves := by
            have := jR.2; simp [hL_exp_num, hD_exp_num] at this ⊢; omega
          change (τ_exp ⟨(Fin.natAdd L_exp.numLeaves jR).1, hjR_D⟩).1 =
            (Fin.natAdd L_exp.numLeaves jR').1
          dsimp [τ_exp, Equiv.ofBijective]
          split_ifs with hlt
          · exfalso; simp [hL_exp_num] at hlt
          · have hidx : (⟨L_exp.numLeaves + jR.1 - k + 1,
                by have := jR.2; omega⟩ : Fin (.nil △ R₂).numLeaves) =
                Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR := by
              apply Fin.ext; simp [hL_exp_num]; omega
            have hval_eq := congrArg Fin.val (congrArg σ₂ hidx)
            change (σ₂ ⟨L_exp.numLeaves + jR.1 - k + 1, by have := jR.2; omega⟩).1 - 1 + k =
              L_exp.numLeaves + ((σ₂ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jR)).1 - 1)
            omega
        rw [hσ_eq, hτ_eq, leafAddr_node_natAdd, leafAddr_node_natAdd]
    let φ : Fin D_exp.numLeaves ≃ Fin R_exp.numLeaves :=
      finCongr (hD_exp_num.trans hR_exp_num.symm)
    have hc_R_exp : c = treePerm R_exp (φ.symm.trans (τ_exp.trans φ)) := by
      dsimp [c, g_shift]
      rw [hc₂_exp, treePerm_def, mkTreePair_inv, mkTreePair_mul_same, mkTreePair_mul_same,
        treePerm_def]
    let σ : Equiv.Perm (Fin D.numLeaves) :=
      Equiv.ofBijective
        (fun i : Fin D.numLeaves ↦
          if hi0 : i.1 = 0 then ⟨0, D.numLeaves_pos⟩
          else
            have hi_D : i.1 < M - k + 1 := hD_num ▸ i.2
            ⟨(σ₂ ⟨i.1 - 1 + k, by omega⟩).1 - k + 1, by
              have hge_k : k ≤ (σ₂ ⟨i.1 - 1 + k, by omega⟩).1 := by
                by_contra hlt_k
                push Not at hlt_k
                have hfix := hm₁_min _ hlt_k
                have hinj := σ₂.injective hfix
                have hval := congrArg Fin.val hinj
                change (σ₂ ⟨i.1 - 1 + k, by omega⟩).1 = i.1 - 1 + k at hval
                omega
              have hlt_M : (σ₂ ⟨i.1 - 1 + k, by omega⟩).1 < M :=
                hM_eq ▸ (σ₂ ⟨i.1 - 1 + k, by omega⟩).2
              exact lt_of_lt_of_eq (by omega) hD_num.symm⟩)
        (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by
          dsimp at heq
          split_ifs at heq with h₁ h₂ h₂
          · exact Fin.ext (h₁.trans h₂.symm)
          · have := congrArg Fin.val heq; simp at this
          · have := congrArg Fin.val heq; simp at this
          · have hval := congrArg Fin.val heq
            have hi₁_D : i₁.1 < M - k + 1 := hD_num ▸ i₁.2
            have hi₂_D : i₂.1 < M - k + 1 := hD_num ▸ i₂.2
            let idx₁ : Fin (.nil △ R₂).numLeaves := ⟨i₁.1 - 1 + k, by omega⟩
            let idx₂ : Fin (.nil △ R₂).numLeaves := ⟨i₂.1 - 1 + k, by omega⟩
            change (σ₂ idx₁).1 - k + 1 = (σ₂ idx₂).1 - k + 1 at hval
            clear heq
            have hge₁ : k ≤ (σ₂ idx₁).1 := by
              by_contra hlt_k; push Not at hlt_k
              have hlt_k' : (σ₂ ⟨i₁.1 - 1 + k, by omega⟩).1 < k := hlt_k
              have hval' := congrArg Fin.val (σ₂.injective (hm₁_min _ hlt_k'))
              change (σ₂ idx₁).1 = i₁.1 - 1 + k at hval'; omega
            have hge₂ : k ≤ (σ₂ idx₂).1 := by
              by_contra hlt_k; push Not at hlt_k
              have hlt_k' : (σ₂ ⟨i₂.1 - 1 + k, by omega⟩).1 < k := hlt_k
              have hval' := congrArg Fin.val (σ₂.injective (hm₁_min _ hlt_k'))
              change (σ₂ idx₂).1 = i₂.1 - 1 + k at hval'; omega
            have hσ_eq : idx₁ = idx₂ := σ₂.injective (Fin.ext (by omega))
            have hidx := congrArg Fin.val hσ_eq; dsimp [idx₁, idx₂] at hidx
            exact Fin.ext (by omega))
    have hc_D : c = treePerm D σ := by
      refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
      change c • x = treePerm D σ • x
      cases hx0 : x 0
      · have hmem : x ∈ PiNat.wordCylinder [false] :=
          PiNat.mem_wordCylinder_iff.mpr fun n hn ↦ by
            obtain rfl : n = 0 := by simpa using hn
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨w, rfl⟩ := hmem
        have hσ0_val : σ ⟨0, D.numLeaves_pos⟩ = ⟨0, D.numLeaves_pos⟩ := by
          apply Fin.ext; simp [σ, Equiv.ofBijective]
        have hrhs : treePerm D σ • PiNat.prependWord [false] w = PiNat.prependWord [false] w := by
          change treePerm D σ • PiNat.prependWord (D.leafAddr ⟨0, D.numLeaves_pos⟩) w = _
          rw [treePerm_smul_prependWord, hσ0_val]; rfl
        rw [hrhs]
        let jL := L_fix.leafIdx w
        let wL := L_fix.leafTail w
        have hdecomp : PiNat.prependWord [false] w =
            PiNat.prependWord ((L_fix △ R_sub).leafAddr (Fin.castAdd R_sub.numLeaves jL)) wL := by
          rw [← L_fix.prependWord_leafAddr_leafTail w, leafAddr_node_castAdd,
            ← PiNat.prependWord_append]
          rfl
        rw [hc_R_exp, hdecomp]
        have h_step := treePerm_smul_prependWord (L_fix △ R_sub)
          (φ.symm.trans (τ_exp.trans φ)) (Fin.castAdd R_sub.numLeaves jL) wL
        have hfix : (φ.symm.trans (τ_exp.trans φ)) (Fin.castAdd R_sub.numLeaves jL) =
            Fin.castAdd R_sub.numLeaves jL := by
          apply Fin.ext
          have hjL_D : (Fin.castAdd R_sub.numLeaves jL).1 < D_exp.numLeaves := by
            have := jL.2; simp [hL_fix_num, hD_exp_num] at this ⊢; omega
          change (τ_exp ⟨(Fin.castAdd R_sub.numLeaves jL).1, hjL_D⟩).1 =
            (Fin.castAdd R_sub.numLeaves jL).1
          dsimp [τ_exp, Equiv.ofBijective]
          split_ifs with hlt
          · rfl
          · have hjL_lt : jL.1 < 2 * k - 1 := hL_fix_num ▸ jL.2
            have hidx_lt : (Fin.castAdd R_sub.numLeaves jL).1 - k + 1 < k := by simp; omega
            have hfix_sub :=
              hm₁_min ⟨(Fin.castAdd R_sub.numLeaves jL).1 - k + 1, by omega⟩ hidx_lt
            have hval := congrArg Fin.val hfix_sub; dsimp at hval ⊢; omega
        exact h_step.trans (by rw [hfix])
      · have hmem : x ∈ PiNat.wordCylinder [true] :=
          PiNat.mem_wordCylinder_iff.mpr fun n hn ↦ by
            obtain rfl : n = 0 := by simpa using hn
            exact hx0
        rw [← PiNat.range_prependWord] at hmem
        obtain ⟨y, rfl⟩ := hmem
        let jS := R_sub.leafIdx y
        let wS := R_sub.leafTail y
        have hy_R_exp : PiNat.prependWord [true] y =
            PiNat.prependWord ((L_fix △ R_sub).leafAddr (Fin.natAdd L_fix.numLeaves jS)) wS := by
          rw [← R_sub.prependWord_leafAddr_leafTail y, leafAddr_node_natAdd,
            ← PiNat.prependWord_append]
          rfl
        have hy_D : PiNat.prependWord [true] y =
            PiNat.prependWord
              ((.nil △ R_sub).leafAddr (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jS)) wS := by
          rw [← R_sub.prependWord_leafAddr_leafTail y, leafAddr_node_natAdd,
            ← PiNat.prependWord_append]
          rfl
        conv_lhs => rw [hc_R_exp, hy_R_exp]
        conv_rhs => rw [hy_D]
        have h_lhs := treePerm_smul_prependWord (L_fix △ R_sub)
          (φ.symm.trans (τ_exp.trans φ)) (Fin.natAdd L_fix.numLeaves jS) wS
        have h_rhs := treePerm_smul_prependWord (.nil △ R_sub) σ
          (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jS) wS
        rw [h_lhs, h_rhs]
        have hjS_M : jS.1 < M - k := hR_sub_num ▸ jS.2
        have hge_k : k ≤ (σ₂ ⟨jS.1 + k, by omega⟩).1 := by
          by_contra hlt_k; push Not at hlt_k
          have hval' := congrArg Fin.val (σ₂.injective (hm₁_min _ hlt_k))
          change (σ₂ ⟨jS.1 + k, by omega⟩).1 = jS.1 + k at hval'; omega
        let jS' : Fin R_sub.numLeaves :=
          ⟨(σ₂ ⟨jS.1 + k, by omega⟩).1 - k, by
            have hlt : (σ₂ ⟨jS.1 + k, by omega⟩).1 < M :=
              hM_eq ▸ (σ₂ ⟨jS.1 + k, by omega⟩).2
            exact lt_of_lt_of_eq (by omega) hR_sub_num.symm⟩
        have hleft_eq : (φ.symm.trans (τ_exp.trans φ)) (Fin.natAdd L_fix.numLeaves jS) =
            Fin.natAdd L_fix.numLeaves jS' := by
          apply Fin.ext
          have hjS_D : (Fin.natAdd L_fix.numLeaves jS).1 < D_exp.numLeaves := by
            simp [hL_fix_num, hD_exp_num]; omega
          change (τ_exp ⟨(Fin.natAdd L_fix.numLeaves jS).1, hjS_D⟩).1 =
            (Fin.natAdd L_fix.numLeaves jS').1
          dsimp [τ_exp, Equiv.ofBijective]
          split_ifs with hlt
          · exfalso; simp [hL_fix_num] at hlt; omega
          · have hidx : (⟨L_fix.numLeaves + jS.1 - k + 1,
                by simp [hL_fix_num]; omega⟩ : Fin (.nil △ R₂).numLeaves) =
                ⟨jS.1 + k, by omega⟩ := by
              apply Fin.ext; simp [hL_fix_num]; omega
            have hval_eq := congrArg Fin.val (congrArg σ₂ hidx)
            change (σ₂ ⟨L_fix.numLeaves + jS.1 - k + 1, by simp [hL_fix_num]; omega⟩).1 - 1 + k =
              L_fix.numLeaves + ((σ₂ ⟨jS.1 + k, by omega⟩).1 - k)
            omega
        have hright_eq : σ (Fin.natAdd (.nil : BinaryTree Unit).numLeaves jS) =
            Fin.natAdd (.nil : BinaryTree Unit).numLeaves jS' := by
          apply Fin.ext
          dsimp [σ, Equiv.ofBijective]
          split_ifs with h0
          · exfalso; simp at h0
          · have harg : (⟨1 + jS.1 - 1 + k,
                by simp; omega⟩ : Fin (.nil △ R₂).numLeaves) = ⟨jS.1 + k, by omega⟩ := by
              apply Fin.ext; simp
            have hval_eq := congrArg Fin.val (congrArg σ₂ harg)
            change (σ₂ ⟨1 + jS.1 - 1 + k, by simp; omega⟩).1 - k + 1 =
              1 + ((σ₂ ⟨jS.1 + k, by omega⟩).1 - k)
            omega
        rw [hleft_eq, hright_eq, leafAddr_node_natAdd, leafAddr_node_natAdd]
    refine ⟨c, D, σ, hcH, hc_D, hcT, ?_, hD_0, hD_1, ?_, ?_⟩
    · exact lt_of_lt_of_eq (by omega) hD_num.symm
    · apply Fin.ext; simp [σ, Equiv.ofBijective]
    · change (σ ⟨1, by omega⟩).1 > 1
      dsimp [σ, Equiv.ofBijective]
      have harg : (⟨0 + k, by omega⟩ : Fin (.nil △ R₂).numLeaves) = m₁ :=
        Fin.ext (by dsimp [k]; omega)
      have hval_eq := congrArg Fin.val (congrArg σ₂ harg)
      exact lt_of_lt_of_eq (by omega : (σ₂ m₁).1 - k + 1 > 1)
        (congrArg (fun x ↦ x - k + 1) hval_eq.symm)

/-! ### 3. Commutator $3$-cycle computation -/

private lemma prefix_true_true_of_two_le {D : BinaryTree Unit} (h3 : 3 ≤ D.numLeaves)
    (h1 : D.leafAddr ⟨1, by omega⟩ = [true, false])
    {j : Fin D.numLeaves} (hj : 2 ≤ j.1) :
    [true, true] <+: D.leafAddr j := by
  have hlt1 : PiNat.AddrLt (D.leafAddr ⟨1, by omega⟩) (D.leafAddr j) :=
    D.addrLt_leafAddr_iff.mpr (Fin.mk_lt_mk.mpr (by omega))
  rw [h1] at hlt1
  obtain ⟨p, u', v', hp1, hpj⟩ := hlt1
  rcases p with _ | ⟨b₀, _ | ⟨b₁, p'⟩⟩
  · simp at hp1
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp1
    obtain ⟨rfl, _⟩ := hp1
    exact ⟨v', hpj.symm⟩
  · simp at hp1

private lemma cylinder_decomposition (x : ℕ → Bool) :
    x ∈ PiNat.wordCylinder [false] ∨
    x ∈ PiNat.wordCylinder [true, false] ∨
    x ∈ PiNat.wordCylinder [true, true] := by
  cases hx0 : x 0
  · exact Or.inl (PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      exact hx0)
  · cases hx1 : x 1
    · exact Or.inr (Or.inl (PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
        simp only [List.length_cons, List.length_nil] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h0 | h1
        · obtain rfl : k = 0 := by omega
          exact hx0
        · obtain rfl : k = 1 := by omega
          exact hx1))
    · exact Or.inr (Or.inr (PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ by
        simp only [List.length_cons, List.length_nil] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h0 | h1
        · obtain rfl : k = 0 := by omega
          exact hx0
        · obtain rfl : k = 1 := by omega
          exact hx1))

/-- **Commutator $3$-cycle construction**: given a normalized tree permutation `c = treePerm D σ`
fixing `0𝔮` and moving `10𝔮` to a cone with prefix `11`, choosing the rightmost moved leaf `α`
of `D` and its circular right neighbor `γ` (fixed by `c`) and conjugating `c` by `d ∈ thompsonT`
mapping `α ↦ 10` and `γ ↦ 11` produces `e = d * c * d⁻¹` such that `c * e * c⁻¹ * e⁻¹` is a
cone $3$-cycle `(10\;β₃\;β₂)` with `[false] <+: β₂` and `[true, true] <+: β₃`. Moreover, if this
$3$-cycle does not have small support, then `c = coneSwap [true, false] [true, true]`. -/
theorem commutator_eq_coneThreeCycle {D : BinaryTree Unit} (h3 : 3 ≤ D.numLeaves)
    (h0 : D.leafAddr ⟨0, by omega⟩ = [false])
    (h1 : D.leafAddr ⟨1, by omega⟩ = [true, false])
    {σ : Equiv.Perm (Fin D.numLeaves)}
    (hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hσ1 : 2 ≤ (σ ⟨1, by omega⟩).1) :
    let c := treePerm D σ
    ∃ (d : ThompsonGroupV) (β₂ β₃ : List Bool)
      (h₁₃ : PiNat.Incomparable [true, false] β₃)
      (h₁₂ : PiNat.Incomparable [true, false] β₂)
      (h₃₂ : PiNat.Incomparable β₃ β₂),
      d ∈ thompsonT ∧
      [false] <+: β₂ ∧
      [true, true] <+: β₃ ∧
      c * (d * c * d⁻¹) * c⁻¹ * (d * c * d⁻¹)⁻¹ =
        coneThreeCycle [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂ ∧
      (¬ HasSmallSupport (coneThreeCycle [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂) →
        c = coneSwap [true, false] [true, true] (by decide)) := by
  intro c
  let N := D.numLeaves
  have hm_ex : ∃ m : Fin D.numLeaves,
      σ m ≠ m ∧ 1 ≤ m.1 ∧ ∀ j : Fin D.numLeaves, m.1 < j.1 → σ j = j := by
    let S : Finset (Fin D.numLeaves) := Finset.univ.filter fun i : Fin D.numLeaves ↦ σ i ≠ i
    have h1_mem : (⟨1, by omega⟩ : Fin D.numLeaves) ∈ S :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    have hS_ne : S.Nonempty := ⟨⟨1, by omega⟩, h1_mem⟩
    refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2,
      Fin.mk_le_mk.mp (Finset.le_max' S ⟨1, by omega⟩ h1_mem), fun j hj ↦ ?_⟩
    by_contra hjm
    exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩)) hj
  obtain ⟨m, hm_ne, hm_ge1, hm_max⟩ := hm_ex
  let g_next : Fin D.numLeaves := ⟨(m.1 + 1) % D.numLeaves, Nat.mod_lt _ (by omega)⟩
  have hg_fix : σ g_next = g_next := by
    rcases eq_or_ne (m.1 + 1) D.numLeaves with hwrap | hnowrap
    · have hg0 : g_next = ⟨0, by omega⟩ := Fin.ext (by simp [g_next, hwrap])
      rw [hg0]; exact hσ0
    · apply hm_max
      dsimp [g_next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hR_ex : ∃ R : BinaryTree Unit, ∃ hR_num : R.numLeaves = N,
      R.leafAddr ⟨N - 2, hR_num ▸ by omega⟩ = [true, false] ∧
      R.leafAddr ⟨N - 1, hR_num ▸ by omega⟩ = [true, true] ∧
      ∀ k : ℕ, (hk : k < N - 2) → [false] <+: R.leafAddr ⟨k, hR_num ▸ by omega⟩ := by
    let R₀ : BinaryTree Unit := rightComb (N - 3) △ (.nil △ .nil)
    have hR₀_num : R₀.numLeaves = N := by simp [R₀, Nat.add_comm]; omega
    refine ⟨R₀, hR₀_num, ?_, ?_, ?_⟩
    · have hle : (rightComb (N - 3)).numLeaves ≤ N - 2 := by simp; omega
      rw [leafAddr_node_right hle]
      have hidx : (⟨N - 2 - (rightComb (N - 3)).numLeaves, by simp; omega⟩ :
          Fin ((.nil : BinaryTree Unit) △ .nil).numLeaves) = ⟨0, by decide⟩ := by
        apply Fin.ext; simp; omega
      rw [hidx]; rfl
    · have hle : (rightComb (N - 3)).numLeaves ≤ N - 1 := by simp; omega
      rw [leafAddr_node_right hle]
      have hidx : (⟨N - 1 - (rightComb (N - 3)).numLeaves, by simp; omega⟩ :
          Fin ((.nil : BinaryTree Unit) △ .nil).numLeaves) = ⟨1, by decide⟩ := by
        apply Fin.ext; simp; omega
      rw [hidx]; rfl
    · intro k hk
      have hlt : k < (rightComb (N - 3)).numLeaves := by simp; omega
      rw [leafAddr_node_left hlt]; exact ⟨_, rfl⟩
  obtain ⟨R, hR_num, hR_10, hR_11, hR_0_pre⟩ := hR_ex
  have hρ_ex : ∃ ρ : Fin D.numLeaves ≃ Fin R.numLeaves,
      IsCyclicEquiv ρ ∧ ρ m = ⟨N - 2, by omega⟩ ∧ ρ g_next = ⟨N - 1, by omega⟩ := by
    let ρ₀ : Fin D.numLeaves ≃ Fin R.numLeaves :=
      (shiftEquiv (by omega) (N + (N - 2) - m.1)).trans (finCongr hR_num.symm)
    refine ⟨ρ₀, ?_, ?_, ?_⟩
    · rw [isCyclicEquiv_iff]
      refine ⟨N + (N - 2) - m.1, fun i ↦ ?_⟩
      dsimp [ρ₀, shiftEquiv, finCongr]
      rw [hR_num]
    · apply Fin.ext; dsimp [ρ₀, shiftEquiv, finCongr]
      have hm_lt : m.1 < N := m.2
      rw [show m.1 + (N + (N - 2) - m.1) = (N - 2) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · apply Fin.ext; dsimp [ρ₀, shiftEquiv, finCongr, g_next]
      have hm_lt : m.1 < N := m.2
      rw [Nat.mod_add_mod]
      change (m.1 + 1 + (N + (N - 2) - m.1)) % N = N - 1
      rw [show m.1 + 1 + (N + (N - 2) - m.1) = (N - 1) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ρ, hρ_cyc, hρ_m, hρ_g⟩ := hρ_ex
  let d : ThompsonGroupV := mkTreePair D R ρ
  have hdT : d ∈ thompsonT := mkTreePair_mem_thompsonT_iff.mpr hρ_cyc
  let e := d * c * d⁻¹
  let σ_e : Equiv.Perm (Fin R.numLeaves) := ρ.symm.trans (σ.trans ρ)
  have he_perm : e = treePerm R σ_e := by
    dsimp [e, c, d, σ_e]
    rw [treePerm_def, mkTreePair_inv, mkTreePair_mul_same, mkTreePair_mul_same, treePerm_def]
  have hσe_11 : σ_e ⟨N - 1, by omega⟩ = ⟨N - 1, by omega⟩ := by
    dsimp [σ_e, Equiv.Perm.coe_mul, Equiv.trans_apply]
    have hinv : ρ.symm ⟨N - 1, by omega⟩ = g_next := ρ.symm_apply_eq.mpr hρ_g.symm
    rw [hinv, hg_fix, hρ_g]
  have hσe_10_ne : σ_e ⟨N - 2, by omega⟩ ≠ ⟨N - 2, by omega⟩ := by
    dsimp [σ_e, Equiv.Perm.coe_mul, Equiv.trans_apply]
    have hinv : ρ.symm ⟨N - 2, by omega⟩ = m := ρ.symm_apply_eq.mpr hρ_m.symm
    rw [hinv]
    intro heq
    exact hm_ne (ρ.injective (heq.trans hρ_m.symm))
  have hσe_10_lt : (σ_e ⟨N - 2, by omega⟩).1 < N - 2 := by
    have hlt : (σ_e ⟨N - 2, by omega⟩).1 < N := by have := (σ_e ⟨N - 2, by omega⟩).2; omega
    have hne1 : (σ_e ⟨N - 2, by omega⟩).1 ≠ N - 1 := by
      intro h11
      have h11_eq : σ_e ⟨N - 2, by omega⟩ = ⟨N - 1, by omega⟩ := Fin.ext h11
      have := σ_e.injective (h11_eq.trans hσe_11.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    have hne2 : (σ_e ⟨N - 2, by omega⟩).1 ≠ N - 2 :=
      fun h10 ↦ hσe_10_ne (Fin.ext h10)
    omega
  let β₂ : List Bool := R.leafAddr (σ_e ⟨N - 2, by omega⟩)
  let β₃ : List Bool := D.leafAddr (σ ⟨1, by omega⟩)
  have hβ₂_pre : [false] <+: β₂ := hR_0_pre _ hσe_10_lt
  have hβ₃_pre : [true, true] <+: β₃ := prefix_true_true_of_two_le h3 h1 hσ1
  have h₁₃ : PiNat.Incomparable [true, false] β₃ := by
    obtain ⟨u, hu⟩ := hβ₃_pre; rw [← hu]
    exact ⟨by simp, by simp⟩
  have h₁₂ : PiNat.Incomparable [true, false] β₂ := by
    obtain ⟨u, hu⟩ := hβ₂_pre; rw [← hu]
    exact ⟨by simp, by simp⟩
  have h₃₂ : PiNat.Incomparable β₃ β₂ := by
    obtain ⟨u, hu⟩ := hβ₃_pre; obtain ⟨v, hv⟩ := hβ₂_pre; rw [← hu, ← hv]
    exact ⟨by simp, by simp⟩
  have hc_fix0 : ∀ x ∈ PiNat.wordCylinder [false], c • x = x := by
    intro x hx
    rw [← PiNat.range_prependWord] at hx
    obtain ⟨w, rfl⟩ := hx
    dsimp [c]; rw [← h0, treePerm_smul_prependWord, hσ0]
  have he_fix11 : ∀ x ∈ PiNat.wordCylinder [true, true], e • x = x := by
    intro x hx
    rw [← PiNat.range_prependWord] at hx
    obtain ⟨w, rfl⟩ := hx
    rw [he_perm, ← hR_11, treePerm_smul_prependWord, hσe_11]
  have hc_10 : ∀ w : ℕ → Bool, c • PiNat.prependWord [true, false] w = PiNat.prependWord β₃ w := by
    intro w; dsimp [c]; rw [← h1, treePerm_smul_prependWord]
  have he_10 : ∀ w : ℕ → Bool, e • PiNat.prependWord [true, false] w = PiNat.prependWord β₂ w := by
    intro w; rw [he_perm, ← hR_10, treePerm_smul_prependWord]
  have hσ_inv1_ge2 : 2 ≤ (σ⁻¹ ⟨1, by omega⟩).1 := by
    have hlt := (σ⁻¹ ⟨1, by omega⟩).2
    have hne0 : (σ⁻¹ ⟨1, by omega⟩).1 ≠ 0 := by
      intro h0'
      have h0_eq : σ⁻¹ ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0'
      have h := congrArg σ h0_eq
      simp [hσ0] at h
    have hne1 : (σ⁻¹ ⟨1, by omega⟩).1 ≠ 1 := by
      intro h1'; have h := congrArg σ (Fin.ext h1' : σ⁻¹ ⟨1, by omega⟩ = ⟨1, by omega⟩)
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
      have := congrArg Fin.val h; dsimp at this; omega
    omega
  let β₃' := D.leafAddr (σ⁻¹ ⟨1, by omega⟩)
  have hβ₃'_pre : [true, true] <+: β₃' := prefix_true_true_of_two_le h3 h1 hσ_inv1_ge2
  have hc_inv_10 :
      ∀ w : ℕ → Bool, c⁻¹ • PiNat.prependWord [true, false] w = PiNat.prependWord β₃' w := by
    intro w; dsimp [c]; rw [← map_inv, ← h1, treePerm_smul_prependWord]
  have hσe_inv10_lt : (σ_e⁻¹ ⟨N - 2, by omega⟩).1 < N - 2 := by
    have hlt : (σ_e⁻¹ ⟨N - 2, by omega⟩).1 < N := by have := (σ_e⁻¹ ⟨N - 2, by omega⟩).2; omega
    have hne1 : (σ_e⁻¹ ⟨N - 2, by omega⟩).1 ≠ N - 1 := by
      intro h11
      have h11_eq : σ_e⁻¹ ⟨N - 2, by omega⟩ = ⟨N - 1, by omega⟩ := Fin.ext h11
      have h := congrArg σ_e h11_eq
      simp [hσe_11] at h; omega
    have hne2 : (σ_e⁻¹ ⟨N - 2, by omega⟩).1 ≠ N - 2 := by
      intro h10; have h := congrArg σ_e (Fin.ext h10 : σ_e⁻¹ ⟨N - 2, by omega⟩ = ⟨N - 2, by omega⟩)
      simp at h; exact hσe_10_ne h.symm
    omega
  let β₂' := R.leafAddr (σ_e⁻¹ ⟨N - 2, by omega⟩)
  have hβ₂'_pre : [false] <+: β₂' := hR_0_pre _ hσe_inv10_lt
  have he_inv_10 :
      ∀ w : ℕ → Bool, e⁻¹ • PiNat.prependWord [true, false] w = PiNat.prependWord β₂' w := by
    intro w; rw [he_perm, ← map_inv, ← hR_10, treePerm_smul_prependWord]
  have hc_inv_fix0 : ∀ x ∈ PiNat.wordCylinder [false], c⁻¹ • x = x := by
    intro x hx; conv_lhs => rw [← hc_fix0 x hx]; rw [inv_smul_smul]
  have he_inv_fix11 : ∀ x ∈ PiNat.wordCylinder [true, true], e⁻¹ • x = x := by
    intro x hx; conv_lhs => rw [← he_fix11 x hx]; rw [inv_smul_smul]
  have hcomm_eq : c * e * c⁻¹ * e⁻¹ = coneThreeCycle [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂ := by
    refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
    change (c * e * c⁻¹ * e⁻¹) • x = coneThreeCycle [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂ • x
    by_cases hx10 : x ∈ PiNat.wordCylinder [true, false]
    · rw [← PiNat.range_prependWord] at hx10
      obtain ⟨w, rfl⟩ := hx10
      rw [coneThreeCycle_smul_prependWord_one]
      have h1_step : e⁻¹ • PiNat.prependWord [true, false] w = PiNat.prependWord β₂' w :=
        he_inv_10 w
      have h2_step : c⁻¹ • PiNat.prependWord β₂' w = PiNat.prependWord β₂' w :=
        hc_inv_fix0 _ (hβ₂'_pre.wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _))
      have h3_step : e • PiNat.prependWord β₂' w = PiNat.prependWord [true, false] w := by
        rw [← h1_step, smul_inv_smul]
      rw [mul_smul, mul_smul, mul_smul, h1_step, h2_step, h3_step, hc_10 w]
    · by_cases hxβ₃ : x ∈ PiNat.wordCylinder β₃
      · rw [← PiNat.range_prependWord] at hxβ₃
        obtain ⟨w, rfl⟩ := hxβ₃
        rw [coneThreeCycle_smul_prependWord_two]
        have h1_step : e⁻¹ • PiNat.prependWord β₃ w = PiNat.prependWord β₃ w :=
          he_inv_fix11 _ (hβ₃_pre.wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _))
        have h2_step : c⁻¹ • PiNat.prependWord β₃ w = PiNat.prependWord [true, false] w := by
          rw [← hc_10 w, inv_smul_smul]
        rw [mul_smul, mul_smul, mul_smul, h1_step, h2_step, he_10 w,
          hc_fix0 _ (hβ₂_pre.wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _))]
      · by_cases hxβ₂ : x ∈ PiNat.wordCylinder β₂
        · rw [← PiNat.range_prependWord] at hxβ₂
          obtain ⟨w, rfl⟩ := hxβ₂
          rw [coneThreeCycle_smul_prependWord_three]
          have h1_step : e⁻¹ • PiNat.prependWord β₂ w = PiNat.prependWord [true, false] w := by
            rw [← he_10 w, inv_smul_smul]
          have h2_step : c⁻¹ • PiNat.prependWord [true, false] w = PiNat.prependWord β₃' w :=
            hc_inv_10 w
          have h3_step : e • PiNat.prependWord β₃' w = PiNat.prependWord β₃' w :=
            he_fix11 _ (hβ₃'_pre.wordCylinder_subset (PiNat.prependWord_mem_wordCylinder _ _))
          have h4_step : c • PiNat.prependWord β₃' w = PiNat.prependWord [true, false] w := by
            rw [← h2_step, smul_inv_smul]
          rw [mul_smul, mul_smul, mul_smul, h1_step, h2_step, h3_step, h4_step]
        · have hx_not : x ∉ PiNat.wordCylinder [true, false] ∪ PiNat.wordCylinder β₃ ∪
              PiNat.wordCylinder β₂ := by simp [hx10, hxβ₃, hxβ₂]
          rw [coneThreeCycle_smul_of_notMem [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂ hx_not]
          rcases cylinder_decomposition x with hx0 | hx10' | hx11
          · have he_inv0 : e⁻¹ • x ∈ PiNat.wordCylinder [false] := by
              rcases cylinder_decomposition (e⁻¹ • x) with h0' | h10'' | h11'
              · exact h0'
              · rw [← PiNat.range_prependWord] at h10''
                obtain ⟨w, hw⟩ := h10''
                have hx_eq : x = PiNat.prependWord β₂ w := by
                  rw [← smul_inv_smul e x, ← hw, he_10 w]
                exact False.elim (hxβ₂ (hx_eq ▸ PiNat.prependWord_mem_wordCylinder β₂ w))
              · have hx_eq : x = e⁻¹ • x := by
                  conv_lhs => rw [← smul_inv_smul e x]
                  rw [he_fix11 _ h11']
                exact False.elim (hx10 (by
                  have := hx_eq.symm ▸ h11'
                  have hdisj := PiNat.disjoint_wordCylinder_iff_incomparable.mpr
                    (show PiNat.Incomparable [false] [true, true] by decide)
                  exact False.elim (Set.disjoint_left.mp hdisj hx0 this)))
            rw [mul_smul, mul_smul, mul_smul, hc_inv_fix0 _ he_inv0, smul_inv_smul, hc_fix0 x hx0]
          · exact False.elim (hx10 hx10')
          · have hc_inv11 : c⁻¹ • x ∈ PiNat.wordCylinder [true, true] := by
              rcases cylinder_decomposition (c⁻¹ • x) with h0' | h10'' | h11'
              · have hx_eq : x = c⁻¹ • x := by
                  conv_lhs => rw [← smul_inv_smul c x]
                  rw [hc_fix0 _ h0']
                have hdisj := PiNat.disjoint_wordCylinder_iff_incomparable.mpr
                  (show PiNat.Incomparable [false] [true, true] by decide)
                exact False.elim (Set.disjoint_left.mp hdisj (hx_eq ▸ h0') hx11)
              · rw [← PiNat.range_prependWord] at h10''
                obtain ⟨w, hw⟩ := h10''
                have hx_eq : x = PiNat.prependWord β₃ w := by
                  rw [← smul_inv_smul c x, ← hw, hc_10 w]
                exact False.elim (hxβ₃ (hx_eq ▸ PiNat.prependWord_mem_wordCylinder β₃ w))
              · exact h11'
            rw [mul_smul, mul_smul, mul_smul, he_inv_fix11 x hx11,
              he_fix11 _ hc_inv11, smul_inv_smul]
  refine ⟨d, β₂, β₃, h₁₃, h₁₂, h₃₂, hdT, hβ₂_pre, hβ₃_pre, hcomm_eq, fun hnot_small ↦ ?_⟩
  rw [hasSmallSupport_coneThreeCycle_iff, not_not] at hnot_small
  have hβ₂_eq : β₂ = [false] := by
    obtain ⟨u, hu⟩ := hβ₂_pre
    cases u with
    | nil => simpa using hu.symm
    | cons b u' =>
      exfalso
      let x : ℕ → Bool := PiNat.prependWord [false, !b] (fun _ ↦ false)
      have hmem : x ∈ PiNat.wordCylinder [true, false] ∪ PiNat.wordCylinder β₃ ∪
          PiNat.wordCylinder β₂ := hnot_small ▸ Set.mem_univ x
      simp only [Set.mem_union] at hmem
      rcases hmem with (hx10 | hxβ₃) | hxβ₂
      · have := PiNat.mem_wordCylinder_iff.mp hx10 0 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
      · have := PiNat.mem_wordCylinder_iff.mp (hβ₃_pre.wordCylinder_subset hxβ₃) 0 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
      · rw [← hu] at hxβ₂
        have := PiNat.mem_wordCylinder_iff.mp hxβ₂ 1 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
  have hβ₃_eq : β₃ = [true, true] := by
    obtain ⟨u, hu⟩ := hβ₃_pre
    cases u with
    | nil => simpa using hu.symm
    | cons b u' =>
      exfalso
      let x : ℕ → Bool := PiNat.prependWord [true, true, !b] (fun _ ↦ false)
      have hmem : x ∈ PiNat.wordCylinder [true, false] ∪ PiNat.wordCylinder β₃ ∪
          PiNat.wordCylinder β₂ := hnot_small ▸ Set.mem_univ x
      simp only [Set.mem_union] at hmem
      rcases hmem with (hx10 | hxβ₃) | hxβ₂
      · have := PiNat.mem_wordCylinder_iff.mp hx10 1 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
      · rw [← hu] at hxβ₃
        have := PiNat.mem_wordCylinder_iff.mp hxβ₃ 2 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
      · have := PiNat.mem_wordCylinder_iff.mp (hβ₂_pre.wordCylinder_subset hxβ₂) 0 (by simp)
        simp [x, PiNat.prependWord_apply_of_lt] at this
  have h11_mem : [true, true] ∈ D.leaves := hβ₃_eq ▸ D.leafAddr_mem_leaves (σ ⟨1, by omega⟩)
  obtain ⟨j11, hj11⟩ := BinaryTree.mem_leaves_iff_exists_leafAddr.mp h11_mem
  have hσ1_eq : σ ⟨1, by omega⟩ = j11 := D.leafAddr_injective (hβ₃_eq.trans hj11.symm)
  have hj11_eq2 : j11 = ⟨2, by omega⟩ := by
    have hj_ge2 : 2 ≤ j11.1 := by
      rcases lt_trichotomy j11.1 1 with hlt | heq | hgt
      · have h0j : j11 = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [h0j, h0] at hj11; simp at hj11
      · have h1j : j11 = ⟨1, by omega⟩ := Fin.ext heq
        rw [h1j, h1] at hj11; simp at hj11
      · omega
    by_contra hne2
    have h2_pre := prefix_true_true_of_two_le h3 h1 (j := ⟨2, by omega⟩) le_rfl
    rw [← hj11] at h2_pre
    exact absurd h2_pre (D.incomparable_leafAddr_of_ne hne2).1
  have hD_num3 : D.numLeaves = 3 := by
    by_contra hne3
    have h4 : 3 < D.numLeaves := by omega
    have h3_pre := prefix_true_true_of_two_le h3 h1 (j := ⟨3, h4⟩) (show (2 : ℕ) ≤ 3 by decide)
    rw [← hj11] at h3_pre
    have hne : j11 ≠ ⟨3, h4⟩ := fun h ↦ by
      rw [hj11_eq2] at h; have := congrArg Fin.val h; dsimp at this; omega
    exact absurd h3_pre (D.incomparable_leafAddr_of_ne hne).1
  have hσ2_eq : σ j11 = ⟨1, by omega⟩ := by
    have hj11_val : j11.1 = 2 := congrArg Fin.val hj11_eq2
    have hne0 : σ j11 ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := σ.injective (h.trans hσ0.symm); rw [hj11_eq2] at this
      have := congrArg Fin.val this; dsimp at this; omega
    have hne2 : σ j11 ≠ j11 := fun h ↦ by
      have := σ.injective (h.trans hσ1_eq.symm); rw [hj11_eq2] at this
      have := congrArg Fin.val this; dsimp at this; omega
    apply Fin.ext
    have hlt3 : (σ j11).1 < 3 := by have := (σ j11).2; omega
    rcases hv : (σ j11).1 with _ | _ | _ | n
    · exact absurd (Fin.ext hv) hne0
    · rfl
    · exact absurd (Fin.ext (hv.trans hj11_val.symm)) hne2
    · omega
  refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
  change c • x = coneSwap [true, false] [true, true] (by decide) • x
  rcases cylinder_decomposition x with hx0 | hx10 | hx11
  · rw [hc_fix0 x hx0, coneSwap_smul_of_notMem]
    simp only [Set.mem_union]; rintro (h1 | h2)
    · have := PiNat.mem_wordCylinder_iff.mp hx0 0 (by simp)
      have := PiNat.mem_wordCylinder_iff.mp h1 0 (by simp); simp_all
    · have := PiNat.mem_wordCylinder_iff.mp hx0 0 (by simp)
      have := PiNat.mem_wordCylinder_iff.mp h2 0 (by simp); simp_all
  · rw [← PiNat.range_prependWord] at hx10
    obtain ⟨w, rfl⟩ := hx10
    rw [hc_10 w, hβ₃_eq, coneSwap_smul_prependWord_left]
  · rw [← PiNat.range_prependWord] at hx11
    obtain ⟨w, rfl⟩ := hx11
    dsimp [c]
    conv_lhs => rw [← hj11]
    rw [treePerm_smul_prependWord, hσ2_eq, h1, coneSwap_smul_prependWord_right]

/-! ### 4. Maximality of Thompson's group $T$ in $V$ -/

/-- **Theorem 3.7**: for every element `a ∈ V \ T`, the subgroup generated by
`a` and `thompsonT` is the whole group `ThompsonGroupV`. -/
theorem closure_insert_thompsonT_eq_top {a : ThompsonGroupV} (ha : a ∉ thompsonT) :
    Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV)) = ⊤ := by
  let H := Subgroup.closure (insert a (thompsonT : Set ThompsonGroupV))
  have hT : thompsonT ≤ H := fun _ ht ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ ht)
  obtain ⟨c, D, σ, hcH, hc_perm, hcT, h3, h0, h1, hσ0, hσ1⟩ :=
    exists_normalized_perm_of_notMem_thompsonT ha
  rw [hc_perm] at hcH
  obtain ⟨d, β₂, β₃, h₁₃, h₁₂, h₃₂, hdT, _, _, hcomm, hfull⟩ :=
    commutator_eq_coneThreeCycle h3 h0 h1 hσ0 hσ1
  let e := d * treePerm D σ * d⁻¹
  have heH : e ∈ H := H.mul_mem (H.mul_mem (hT hdT) hcH) (hT (thompsonT.inv_mem hdT))
  let f := treePerm D σ * e * (treePerm D σ)⁻¹ * e⁻¹
  have hfH : f ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hcH heH) (H.inv_mem hcH)) (H.inv_mem heH)
  dsimp [f] at hfH
  rw [hcomm] at hfH
  by_cases hsmall : HasSmallSupport (coneThreeCycle [true, false] β₃ β₂ h₁₃ h₁₂ h₃₂)
  · exact eq_top_of_thompsonT_le_of_coneThreeCycle_mem hT h₁₃ h₁₂ h₃₂ hsmall hfH
  · have hc_swap : treePerm D σ = coneSwap [true, false] [true, true] (by decide) := hfull hsmall
    rw [hc_swap] at hcH
    have hswap_small : HasSmallSupport (coneSwap [true, false] [true, true] (by decide)) := by
      rw [hasSmallSupport_coneSwap_iff]
      intro huniv
      have hmem : (fun _ : ℕ ↦ false) ∈
          PiNat.wordCylinder [true, false] ∪ PiNat.wordCylinder [true, true] :=
        huniv ▸ Set.mem_univ _
      rcases hmem with h10 | h11
      · have := PiNat.mem_wordCylinder_iff.mp h10 0 (by simp); simp at this
      · have := PiNat.mem_wordCylinder_iff.mp h11 0 (by simp); simp at this
    exact eq_top_of_thompsonT_le_of_coneSwap_mem hT (by decide) hswap_small hcH

/-- Any subgroup `H` of `ThompsonGroupV` strictly containing `thompsonT` equals `⊤`. -/
theorem eq_top_of_thompsonT_lt {H : Subgroup ThompsonGroupV} (hH : thompsonT < H) : H = ⊤ := by
  obtain ⟨a, haH, haT⟩ := IsConcreteLE.exists_of_lt hH
  refine eq_top_iff.mpr ?_
  rw [← closure_insert_thompsonT_eq_top haT, Subgroup.closure_le]
  rintro g (rfl | hgT)
  · exact haH
  · exact hH.le hgT

/-- **Main Theorem**: Richard Thompson's group $T$ is a maximal subgroup
(`IsCoatom`) of Thompson's group $V$. -/
theorem isCoatom_thompsonT : IsCoatom thompsonT :=
  ⟨thompsonT_ne_top, fun _ hH ↦ eq_top_of_thompsonT_lt hH⟩

end Papers.arxiv_2409_12621
