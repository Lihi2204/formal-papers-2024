module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2409_09683.Defs

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Dot Product Bounds for Perfect Binary Trees

Defines the perfect binary tree `SimpleGraph.perfectBinaryTree h` of height `h` on `2 ^ (h + 1) - 1`
vertices via 1-based heap indexing, proves that it is a tree with `2 ^ (h + 1) - 2` edges, analyzes
its maximum color-class size `SimpleGraph.perfectBinaryTreeColorMaxSize h = (2 ^ (h + 2) - 1) / 3`,
constructs explicit positive-weight lower-bound point configurations disproving the `O(n ^ (2 ^ h))`
upper bound for all `h ≥ 2`, records the cubic zero-weight construction at `h = 1`, and proves the
sharp repaired upper bound `O(n ^ perfectBinaryTreeColorMaxSize h)` for all `h ≥ 0` under nonzero
dot-product edge weights via the planar 2-star lemma `SimpleGraph.card_cherryTriples_le`.

## Main declarations

- **Perfect binary tree and color-class size (`namespace SimpleGraph`)**:
  `SimpleGraph.perfectBinaryTree`, `SimpleGraph.perfectBinaryTree_adj`,
  `SimpleGraph.perfectBinaryTree_isTree`, `SimpleGraph.card_edgeSet_perfectBinaryTree`,
  `SimpleGraph.perfectBinaryTreeColorMaxSize`, `SimpleGraph.perfectBinaryTreeColorMaxSize_def`,
  `SimpleGraph.perfectBinaryTreeColorMaxSize_zero`,
  `SimpleGraph.perfectBinaryTreeColorMaxSize_one`,
  `SimpleGraph.perfectBinaryTreeColorMaxSize_add_two`,
  `SimpleGraph.perfectBinaryTreeColorMaxSize_eq_two_pow_of_le_one`,
  `SimpleGraph.two_pow_lt_perfectBinaryTreeColorMaxSize`.
- **Positive-weight lower bounds and counterexamples**:
  `SimpleGraph.exists_perfectBinaryTree_colorClass_lowerBound`,
  `SimpleGraph.not_perfectBinaryTree_upperBound_two_pow_h`,
  `SimpleGraph.exists_perfectBinaryTree_one_zero_weight_cubic`.
- **Planar 2-star lemma and sharp repaired upper bounds**:
  `SimpleGraph.card_cherryTriples_le`, `SimpleGraph.binaryTreeUpperBoundConst`,
  `SimpleGraph.binaryTreeUpperBoundConst_zero`, `SimpleGraph.binaryTreeUpperBoundConst_one`,
  `SimpleGraph.binaryTreeUpperBoundConst_add_two`,
  `SimpleGraph.labelledDotProductCopyCount_perfectBinaryTree_le`,
  `SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le`,
  `SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one`.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Standing nonzero dot-product assumption (line 64):
  `SimpleGraph.exists_perfectBinaryTree_one_zero_weight_cubic`,
  `SimpleGraph.labelledDotProductCopyCount_perfectBinaryTree_le`.
- Perfect binary tree parameters and upper bound (`\label{old}`, lines 100–104):
  `SimpleGraph.perfectBinaryTree`, `SimpleGraph.card_edgeSet_perfectBinaryTree`,
  `SimpleGraph.not_perfectBinaryTree_upperBound_two_pow_h`,
  `SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le`,
  `SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one`.

## Formalization Notes

The cited `O(n ^ (2 ^ h))` upper bound on copies of a perfect binary tree of height `h` in `ℝ²`
holds for `h ≤ 1` under the standing nonzero-weight assumption
(`SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one`), whereas the
nonzero-weight hypothesis is essential at `h = 1` because `w = 0` admits `Ω(n ^ 3)` copies
(`SimpleGraph.exists_perfectBinaryTree_one_zero_weight_cubic`). For every `h ≥ 2`, the larger
color class has size `perfectBinaryTreeColorMaxSize h = (2 ^ (h + 2) - 1) / 3 > 2 ^ h`, so the
column-and-axis construction achieves `Ω(n ^ perfectBinaryTreeColorMaxSize h)` copies even with
strictly positive edge weights (`SimpleGraph.not_perfectBinaryTree_upperBound_two_pow_h`), matching
the repaired upper bound `O(n ^ perfectBinaryTreeColorMaxSize h)`
(`SimpleGraph.unlabelledDotProductCopyCount_perfectBinaryTree_le`).
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Perfect Binary Tree and Color-Class Bounds -/

section PerfectBinaryTree

/-- The perfect binary tree of height `h` on `2 ^ (h + 1) - 1` vertices, indexed in 1-based heap
order `u.1 + 1` where two distinct vertices are adjacent iff one is the integer floor-half of the
other. -/
def perfectBinaryTree (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1) - 1)) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) / 2 = v.1 + 1 ∨ (v.1 + 1) / 2 = u.1 + 1)
  symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨fun _ huv ↦ huv.1 rfl⟩

@[simp, grind =]
theorem perfectBinaryTree_adj {h : ℕ} {u v : Fin (2 ^ (h + 1) - 1)} :
    (perfectBinaryTree h).Adj u v ↔
      u ≠ v ∧ ((u.1 + 1) / 2 = v.1 + 1 ∨ (v.1 + 1) / 2 = u.1 + 1) :=
  Iff.rfl

/-- `perfectBinaryTree h` is a tree for every height `h`. -/
theorem perfectBinaryTree_isTree (h : ℕ) : (perfectBinaryTree h).IsTree := by
  have hpow2 : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (Nat.succ_ne_zero h) 2
  have hpos : 0 < 2 ^ (h + 1) - 1 := by omega
  let root : Fin (2 ^ (h + 1) - 1) := ⟨0, hpos⟩
  have hreach : ∀ k (hk : k < 2 ^ (h + 1) - 1),
      (perfectBinaryTree h).Reachable root ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact Reachable.refl _
      · let p : ℕ := (k + 1) / 2 - 1
        have hp_lt : p < k := by omega
        have hp_bound : p < 2 ^ (h + 1) - 1 := lt_trans hp_lt hk
        have hval : (⟨p, hp_bound⟩ : Fin (2 ^ (h + 1) - 1)).1 + 1 = (k + 1) / 2 := by
          dsimp [p]; omega
        have hadj : (perfectBinaryTree h).Adj ⟨p, hp_bound⟩ ⟨k, hk⟩ := by
          rw [perfectBinaryTree_adj]
          exact ⟨Fin.ne_of_val_ne (ne_of_lt hp_lt), Or.inr hval.symm⟩
        exact (ih p hp_lt hp_bound).trans hadj.reachable
  have : Nonempty (Fin (2 ^ (h + 1) - 1)) := ⟨root⟩
  have hconn : (perfectBinaryTree h).Connected :=
    ⟨fun u v ↦ (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩
  have hacyc : (perfectBinaryTree h).IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq (fun v : Fin (2 ^ (h + 1) - 1) ↦ v.1) ?_
    intro v u w hvu hvw huv hwv
    rw [perfectBinaryTree_adj] at hvu hvw
    ext
    rcases hvu.2 with h1 | h1 <;> rcases hvw.2 with h2 | h2 <;> omega
  exact ⟨hconn, hacyc⟩

/-- A perfect binary tree of height `h` has `2 ^ (h + 1) - 2` edges. -/
theorem card_edgeSet_perfectBinaryTree (h : ℕ) :
    Nat.card (perfectBinaryTree h).edgeSet = 2 ^ (h + 1) - 2 := by
  classical
  have htree := (perfectBinaryTree_isTree h).ncard_edgeSet_add_one
  rw [← (perfectBinaryTree h).coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card, Fintype.card_fin] at htree
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← Nat.add_sub_cancel (perfectBinaryTree h).edgeFinset.card 1, htree, Nat.sub_sub]

/-- Size `(2 ^ (h + 2) - 1) / 3` of the larger bipartition class of `perfectBinaryTree h`, equal
to the sum of `2 ^ d` over depths `0 ≤ d ≤ h` having the same parity as `h`. -/
def perfectBinaryTreeColorMaxSize (h : ℕ) : ℕ :=
  (2 ^ (h + 2) - 1) / 3

/-- Definitional expansion of `SimpleGraph.perfectBinaryTreeColorMaxSize`. -/
theorem perfectBinaryTreeColorMaxSize_def (h : ℕ) :
    perfectBinaryTreeColorMaxSize h = (2 ^ (h + 2) - 1) / 3 :=
  rfl

@[simp]
theorem perfectBinaryTreeColorMaxSize_zero : perfectBinaryTreeColorMaxSize 0 = 1 := by
  decide

@[simp]
theorem perfectBinaryTreeColorMaxSize_one : perfectBinaryTreeColorMaxSize 1 = 2 := by
  decide

/-- Two-step recurrence for `perfectBinaryTreeColorMaxSize`. -/
theorem perfectBinaryTreeColorMaxSize_add_two (h : ℕ) :
    perfectBinaryTreeColorMaxSize (h + 2) =
      perfectBinaryTreeColorMaxSize h + 2 ^ (h + 2) := by
  rw [perfectBinaryTreeColorMaxSize_def, perfectBinaryTreeColorMaxSize_def]
  have hge : 1 ≤ 2 ^ (h + 2) := Nat.one_le_pow _ _ (by norm_num)
  have hpow : 2 ^ (h + 2 + 2) - 1 = (2 ^ (h + 2) - 1) + 2 ^ (h + 2) * 3 := by
    have h4 : 2 ^ (h + 2 + 2) = 2 ^ (h + 2) * 4 := by ring
    omega
  rw [hpow, Nat.add_mul_div_right _ _ (by norm_num)]

/-- For `h ≤ 1`, `perfectBinaryTreeColorMaxSize h` equals `2 ^ h`. -/
theorem perfectBinaryTreeColorMaxSize_eq_two_pow_of_le_one {h : ℕ} (hh : h ≤ 1) :
    perfectBinaryTreeColorMaxSize h = 2 ^ h := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with rfl | rfl <;> decide

/-- For every `h ≥ 2`, `2 ^ h < perfectBinaryTreeColorMaxSize h`. -/
theorem two_pow_lt_perfectBinaryTreeColorMaxSize {h : ℕ} (hh : 2 ≤ h) :
    2 ^ h < perfectBinaryTreeColorMaxSize h := by
  rw [perfectBinaryTreeColorMaxSize_def]
  have h4 : 4 ≤ 2 ^ h := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hpow : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
  have hle : 3 * (2 ^ h + 1) ≤ 2 ^ (h + 2) - 1 := by omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))

end PerfectBinaryTree

/-! ### 2. Bipartition Lower Bounds and Counterexamples -/

section LowerBounds

private lemma two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 2)) : ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact h0
    · exact h1
    · exact hstep n (ih n (by omega))

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hx : (pt2 x₁ y₁) 0 = (pt2 x₂ y₂) 0 := congrArg (fun p ↦ p 0) h
    have hy : (pt2 x₁ y₁) 1 = (pt2 x₂ y₂) 1 := congrArg (fun p ↦ p 1) h
    simp only [pt2, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_fin_two]
  simp [pt2]

private def binaryTreeMajorClass (h : ℕ) : Finset (Fin (2 ^ (h + 1) - 1)) :=
  Finset.univ.filter fun v ↦ Nat.log 2 (v.1 + 1) % 2 = h % 2

private lemma mem_binaryTreeMajorClass_iff {h : ℕ} {v : Fin (2 ^ (h + 1) - 1)} :
    v ∈ binaryTreeMajorClass h ↔ Nat.log 2 (v.1 + 1) % 2 = h % 2 := by
  simp [binaryTreeMajorClass]

private lemma binaryTreeMajorClass_opposite_of_adj {h : ℕ} {u v : Fin (2 ^ (h + 1) - 1)}
    (hadj : (perfectBinaryTree h).Adj u v) :
    u ∈ binaryTreeMajorClass h ↔ v ∉ binaryTreeMajorClass h := by
  rw [perfectBinaryTree_adj] at hadj
  simp only [mem_binaryTreeMajorClass_iff]
  rcases hadj.2 with hdiv | hdiv
  · have hlog : Nat.log 2 (u.1 + 1) = Nat.log 2 (v.1 + 1) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), hdiv]
    rw [hlog]
    omega
  · have hlog : Nat.log 2 (v.1 + 1) = Nat.log 2 (u.1 + 1) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), hdiv]
    rw [hlog]
    omega

private lemma card_binaryTreeMajorClass_add_two (h : ℕ) :
    (binaryTreeMajorClass (h + 2)).card =
      (binaryTreeMajorClass h).card + 2 ^ (h + 2) := by
  set p : ℕ := 2 ^ (h + 1)
  have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
  have hp2 : 2 ^ (h + 2) = 2 * p := by simp [p, pow_succ']
  have hp3 : 2 ^ (h + 3) = 4 * p := by simp [p, pow_succ']; ring
  let U := binaryTreeMajorClass (h + 2)
  let A := U.filter fun v ↦ v.1 < p - 1
  let B := U.filter fun v ↦ p - 1 ≤ v.1
  have hU_eq : U = A ∪ B := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    exact ⟨fun hv ↦ if hlt : v.1 < p - 1 then Or.inl ⟨hv, hlt⟩ else
      Or.inr ⟨hv, Nat.le_of_not_lt hlt⟩, fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hA : v.1 < p - 1 := (Finset.mem_filter.mp hvA).2
    have hB : p - 1 ≤ v.1 := (Finset.mem_filter.mp hvB).2
    omega
  have hA_card : A.card = (binaryTreeMajorClass h).card := by
    have hle_pow : 2 ^ (h + 1) - 1 ≤ 2 ^ (h + 3) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
    symm
    refine Finset.card_bij (fun v _ ↦ Fin.castLE hle_pow v) ?_ ?_ ?_
    · intro v hv
      rw [mem_binaryTreeMajorClass_iff] at hv
      simp only [Finset.mem_filter, mem_binaryTreeMajorClass_iff, Fin.val_castLE, U, A]
      have hv_lt : v.1 < p - 1 := v.2
      exact ⟨by rw [hv]; omega, hv_lt⟩
    · intro v₁ _ v₂ _ heq
      exact Fin.castLE_injective hle_pow heq
    · intro v hv
      simp only [Finset.mem_filter, mem_binaryTreeMajorClass_iff, U, A] at hv
      refine ⟨⟨v.1, hv.2⟩, ?_, by ext; rfl⟩
      have hlog_eq : Nat.log 2 ((⟨v.1, hv.2⟩ : Fin (2 ^ (h + 1) - 1)).1 + 1) =
          Nat.log 2 (v.1 + 1) := rfl
      rw [mem_binaryTreeMajorClass_iff, hlog_eq, hv.1]
      omega
  have hB_card : B.card = 2 ^ (h + 2) := by
    rw [← Fintype.card_fin (2 ^ (h + 2)), ← Finset.card_univ]
    refine Finset.card_bij
        (fun (v : Fin (2 ^ (h + 3) - 1)) _ ↦
          (⟨v.1 + 1 - 2 ^ (h + 2), by
            have hv_lt : v.1 < 4 * p - 1 := by rw [← hp3]; exact v.2
            rw [hp2]
            omega⟩ : Fin (2 ^ (h + 2))))
        ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, mem_binaryTreeMajorClass_iff, U, B] at hv₁ hv₂
      have hv_ge : ∀ v : Fin (2 ^ (h + 3) - 1),
          Nat.log 2 (v.1 + 1) % 2 = (h + 2) % 2 → p - 1 ≤ v.1 → 2 ^ (h + 2) ≤ v.1 + 1 := by
        intro v hvlog hvle
        by_contra hlt
        have hlog : Nat.log 2 (v.1 + 1) = h + 1 :=
          Nat.log_eq_of_pow_le_of_lt_pow (by simpa [p] using by omega) (by omega)
        rw [hlog] at hvlog
        omega
      have h1_ge := hv_ge v₁ hv₁.1 hv₁.2
      have h2_ge := hv_ge v₂ hv₂.1 hv₂.2
      have hval : v₁.1 + 1 - 2 ^ (h + 2) = v₂.1 + 1 - 2 ^ (h + 2) := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      have hj_lt : j.1 < 2 ^ (h + 2) := j.2
      have hpow_double : 2 ^ (h + 3) = 2 * 2 ^ (h + 2) := by ring
      have hpow_pos : 1 ≤ 2 ^ (h + 2) := Nat.one_le_pow _ _ (by norm_num)
      let v : Fin (2 ^ (h + 3) - 1) := ⟨2 ^ (h + 2) - 1 + j.1, by omega⟩
      have hv_val : v.1 = 2 ^ (h + 2) - 1 + j.1 := rfl
      have hlog : Nat.log 2 (v.1 + 1) = h + 2 := by
        refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
        · rw [hv_val]; omega
        · have hj : j.1 < 2 ^ (h + 2) := j.2
          rw [hv_val, show 2 ^ (h + 2 + 1) = 2 * 2 ^ (h + 2) by ring]
          omega
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_binaryTreeMajorClass_iff, U, B]
        have hp_le : p ≤ 2 ^ (h + 2) := by rw [hp2]; omega
        exact ⟨by rw [hlog], by rw [hv_val]; omega⟩
      · ext; dsimp; rw [hv_val]; omega
  rw [show (binaryTreeMajorClass (h + 2)).card = U.card from rfl, hU_eq,
    Finset.card_union_of_disjoint hdisj, hA_card, hB_card]

private lemma card_binaryTreeMajorClass (h : ℕ) :
    (binaryTreeMajorClass h).card = perfectBinaryTreeColorMaxSize h := by
  induction h using two_step_induction with
  | h0 =>
    have hlog1 : Nat.log 2 1 = 0 := by decide
    have huniv : binaryTreeMajorClass 0 = Finset.univ := by
      ext v
      have hv0 : v.1 = 0 := by have := v.2; omega
      simp only [mem_binaryTreeMajorClass_iff, Finset.mem_univ, hv0, hlog1]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    decide
  | h1 =>
    have hlog1 : Nat.log 2 1 = 0 := by decide
    have hlog2 : Nat.log 2 2 = 1 := by decide
    have hlog3 : Nat.log 2 3 = 1 := by decide
    let v₁ : Fin (2 ^ (1 + 1) - 1) := ⟨1, by decide⟩
    let v₂ : Fin (2 ^ (1 + 1) - 1) := ⟨2, by decide⟩
    have hset : binaryTreeMajorClass 1 = {v₁, v₂} := by
      ext v
      simp only [mem_binaryTreeMajorClass_iff, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, v₁, v₂]
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by have := v.2; omega
      rcases hv with h | h | h <;> simp [h, hlog1, hlog2, hlog3]
    rw [hset, Finset.card_pair (by decide)]
    decide
  | hstep h ih =>
    rw [card_binaryTreeMajorClass_add_two, ih, perfectBinaryTreeColorMaxSize_add_two]

private lemma finite_realizations {V : Type*} [Finite V] {d : ℕ} (G : SimpleGraph V)
    (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    Finite {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} := by
  let toSub : {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} →
      (V → ↥E) := fun f u ↦ ⟨f.1 u, f.2.2.1 u⟩
  refine Finite.of_injective toSub fun f g h ↦ Subtype.ext (funext fun u ↦ ?_)
  exact congrArg Subtype.val (congrFun h u)

private noncomputable def columnPoints (k₁ m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ : Finset (Fin k₁ × Fin m)).image
    fun p ↦ pt2 ((p.1.1 : ℝ) + 1) ((p.2.1 : ℝ) + 1)

private lemma card_columnPoints (k₁ m : ℕ) : (columnPoints k₁ m).card = k₁ * m := by
  rw [columnPoints, Finset.card_image_of_injective]
  · simp
  · intro p q hpq
    rcases pt2_inj.mp hpq with ⟨hx, hy⟩
    have hx' : (p.1.1 : ℝ) = (q.1.1 : ℝ) := by linarith
    have hy' : (p.2.1 : ℝ) = (q.2.1 : ℝ) := by linarith
    exact Prod.ext (Fin.ext (Nat.cast_injective hx')) (Fin.ext (Nat.cast_injective hy'))

private noncomputable def axisShiftPoints (offset k : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ : Finset (Fin k)).image fun i ↦ pt2 ((i.1 : ℝ) + (offset : ℝ)) 0

private lemma card_axisShiftPoints (offset k : ℕ) :
    (axisShiftPoints offset k).card = k := by
  rw [axisShiftPoints, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hx : (i.1 : ℝ) = (j.1 : ℝ) := by linarith [(pt2_inj.mp hij).1]
    exact Fin.ext (Nat.cast_injective hx)

private lemma disjoint_columnPoints_axisShiftPoints (k₁ m offset k : ℕ) :
    Disjoint (columnPoints k₁ m) (axisShiftPoints offset k) := by
  rw [Finset.disjoint_left]
  intro p hpC hpA
  simp only [columnPoints, Finset.mem_image, Finset.mem_univ, true_and] at hpC
  simp only [axisShiftPoints, Finset.mem_image, Finset.mem_univ, true_and] at hpA
  obtain ⟨q, rfl⟩ := hpC
  obtain ⟨i, hi⟩ := hpA
  have hy := (pt2_inj.mp hi).2
  linarith [show (0 : ℝ) ≤ (q.2.1 : ℝ) from Nat.cast_nonneg _]

private lemma disjoint_axisShiftPoints_of_le (off₁ k₁ off₂ k₂ : ℕ) (h : off₁ + k₁ ≤ off₂) :
    Disjoint (axisShiftPoints off₁ k₁) (axisShiftPoints off₂ k₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [axisShiftPoints, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
  obtain ⟨i, rfl⟩ := hp₁
  obtain ⟨j, hj⟩ := hp₂
  have hx := (pt2_inj.mp hj).1
  have hlt_nat : i.1 + off₁ < j.1 + off₂ := by omega
  have hlt_real : (i.1 : ℝ) + (off₁ : ℝ) < (j.1 : ℝ) + (off₂ : ℝ) := by exact_mod_cast hlt_nat
  linarith

private lemma nat_le_two_pow_mul_div {n k₁ k₂ h : ℕ} (hk1 : 0 < k₁)
    (hk_sum : k₁ + k₂ = 2 ^ (h + 1) - 1) (hn : 2 ^ (h + 1) - 1 ≤ n) :
    n ≤ 2 ^ (h + 2) * ((n - k₂) / k₁) := by
  set m : ℕ := (n - k₂) / k₁
  have hm_pos : 0 < m := Nat.div_pos (by omega) hk1
  have hrem : n - k₂ < k₁ * (m + 1) := by
    simpa [m, mul_comm] using Nat.lt_mul_div_succ (n - k₂) hk1
  have hm_add : m + 1 ≤ 2 * m := by omega
  have h1 : n - k₂ ≤ 2 * k₁ * m := by
    have hmul : k₁ * (m + 1) ≤ 2 * k₁ * m := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left k₁ hm_add
    exact le_trans hrem.le hmul
  have h2 : k₂ ≤ k₂ * m := Nat.le_mul_of_pos_right k₂ hm_pos
  have h3 : 2 * k₁ + k₂ ≤ 2 ^ (h + 2) := by
    have hpow4 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
    omega
  calc
    n = (n - k₂) + k₂ := by omega
    _ ≤ 2 * k₁ * m + k₂ * m := add_le_add h1 h2
    _ = (2 * k₁ + k₂) * m := by ring
    _ ≤ 2 ^ (h + 2) * m := Nat.mul_le_mul_right m h3

private lemma lowerBound_column_witness {h m r : ℕ} (hm : 0 < m) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree h).edgeSet → ℝ),
      E.card = (binaryTreeMajorClass h).card * m + (binaryTreeMajorClass h)ᶜ.card + r ∧
      (∀ e, 0 < w e) ∧
      m ^ (binaryTreeMajorClass h).card ≤
        labelledDotProductCopyCount (perfectBinaryTree h) E w := by
  classical
  let U : Finset (Fin (2 ^ (h + 1) - 1)) := binaryTreeMajorClass h
  let V : Finset (Fin (2 ^ (h + 1) - 1)) := Uᶜ
  let k₁ : ℕ := U.card
  let k₂ : ℕ := V.card
  have hk_sum : k₁ + k₂ = 2 ^ (h + 1) - 1 := by simp [k₁, k₂, V]
  let eU : ↥U ≃ Fin k₁ := (U.orderIsoOfFin rfl).symm.toEquiv
  let eV : ↥V ≃ Fin k₂ := (V.orderIsoOfFin rfl).symm.toEquiv
  let E_U := columnPoints k₁ m
  let E_V := axisShiftPoints (k₁ + 1) k₂
  let E_pad := axisShiftPoints (2 ^ (h + 1)) r
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := E_U ∪ E_V ∪ E_pad
  have hdisj_UV : Disjoint E_U E_V := disjoint_columnPoints_axisShiftPoints k₁ m (k₁ + 1) k₂
  have hpow1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hk_le : k₁ + 1 + k₂ ≤ 2 ^ (h + 1) := by omega
  have hdisj_Upad : Disjoint (E_U ∪ E_V) E_pad :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_columnPoints_axisShiftPoints k₁ m (2 ^ (h + 1)) r,
       disjoint_axisShiftPoints_of_le (k₁ + 1) k₂ (2 ^ (h + 1)) r hk_le⟩
  have hE_card : E.card = k₁ * m + k₂ + r := by
    rw [show E = (E_U ∪ E_V) ∪ E_pad from rfl,
      Finset.card_union_of_disjoint hdisj_Upad,
      Finset.card_union_of_disjoint hdisj_UV,
      card_columnPoints, card_axisShiftPoints, card_axisShiftPoints]
  let xCoord : Fin (2 ^ (h + 1) - 1) → ℝ := fun u ↦
    if hu : u ∈ U then ((eU ⟨u, hu⟩).1 : ℝ) + 1
    else ((eV ⟨u, by simpa [V] using hu⟩).1 : ℝ) + ((k₁ + 1 : ℕ) : ℝ)
  let fOf : (↥U → Fin m) → Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) := fun g u ↦
    if hu : u ∈ U then pt2 (xCoord u) (((g ⟨u, hu⟩).1 : ℝ) + 1) else pt2 (xCoord u) 0
  let f₀ := fOf (fun _ ↦ ⟨0, hm⟩)
  let w : (perfectBinaryTree h).edgeSet → ℝ := dotProductEdgeWeights (perfectBinaryTree h) f₀
  have hxCoord_pos : ∀ u, 1 ≤ xCoord u := fun u ↦ by
    by_cases hu : u ∈ U
    · simp only [xCoord, hu, ↓reduceDIte]
      linarith [show (0 : ℝ) ≤ ((eU ⟨u, hu⟩).1 : ℝ) from Nat.cast_nonneg _]
    · simp only [xCoord, hu, ↓reduceDIte]
      have hk1_r : (1 : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k₁
      linarith [show (0 : ℝ) ≤ ((eV ⟨u, by simpa [V] using hu⟩).1 : ℝ) from Nat.cast_nonneg _]
  have hf_inner_adj : ∀ (g : ↥U → Fin m) {u v : Fin (2 ^ (h + 1) - 1)},
      (perfectBinaryTree h).Adj u v → ⟪fOf g u, fOf g v⟫_ℝ = xCoord u * xCoord v := by
    intro g u v hadj
    have hopp := binaryTreeMajorClass_opposite_of_adj hadj
    by_cases hu : u ∈ U
    · have hv : v ∉ U := hopp.mp hu
      simp only [fOf, hu, hv, ↓reduceDIte, inner_pt2, mul_zero, add_zero]
    · have hv : v ∈ U := by_contra fun hnv ↦ hu (hopp.mpr hnv)
      simp only [fOf, hu, hv, ↓reduceDIte, inner_pt2, zero_mul, add_zero]
  have hw_pos : ∀ e, 0 < w e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v
    have hadj : (perfectBinaryTree h).Adj u v := (mem_edgeSet _).mp he
    change dotProductEdgeWeights (perfectBinaryTree h) f₀ ⟨s(u, v), he⟩ > 0
    rw [dotProductEdgeWeights_mk]
    dsimp only [f₀]
    rw [hf_inner_adj (fun _ ↦ ⟨0, hm⟩) hadj]
    exact mul_pos (lt_of_lt_of_le zero_lt_one (hxCoord_pos u))
      (lt_of_lt_of_le zero_lt_one (hxCoord_pos v))
  have hf_real : ∀ g : ↥U → Fin m,
      IsDotProductRealization (perfectBinaryTree h) E w (fOf g) := by
    intro g
    rw [isDotProductRealization_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u₁ u₂ heq
      by_cases h₁ : u₁ ∈ U <;> by_cases h₂ : u₂ ∈ U
      · simp only [fOf, h₁, h₂, ↓reduceDIte] at heq
        have hx := (pt2_inj.mp heq).1
        simp only [xCoord, h₁, h₂, ↓reduceDIte] at hx
        have hx' : ((eU ⟨u₁, h₁⟩).1 : ℝ) = ((eU ⟨u₂, h₂⟩).1 : ℝ) := by linarith
        exact congrArg Subtype.val (eU.injective (Fin.ext (Nat.cast_injective hx')))
      · exfalso
        simp only [fOf, h₁, h₂, ↓reduceDIte] at heq
        linarith [(pt2_inj.mp heq).2,
          show (0 : ℝ) ≤ ((g ⟨u₁, h₁⟩).1 : ℝ) from Nat.cast_nonneg _]
      · exfalso
        simp only [fOf, h₁, h₂, ↓reduceDIte] at heq
        linarith [(pt2_inj.mp heq).2,
          show (0 : ℝ) ≤ ((g ⟨u₂, h₂⟩).1 : ℝ) from Nat.cast_nonneg _]
      · simp only [fOf, h₁, h₂, ↓reduceDIte] at heq
        have hx := (pt2_inj.mp heq).1
        simp only [xCoord, h₁, h₂, ↓reduceDIte] at hx
        have hx' : ((eV ⟨u₁, by simpa [V] using h₁⟩).1 : ℝ) =
            ((eV ⟨u₂, by simpa [V] using h₂⟩).1 : ℝ) := by linarith
        exact congrArg Subtype.val (eV.injective (Fin.ext (Nat.cast_injective hx')))
    · intro u
      by_cases hu : u ∈ U
      · refine Finset.mem_union_left E_pad (Finset.mem_union_left E_V ?_)
        simp only [fOf, xCoord, hu, ↓reduceDIte, E_U, columnPoints, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨(eU ⟨u, hu⟩, g ⟨u, hu⟩), rfl⟩
      · refine Finset.mem_union_left E_pad (Finset.mem_union_right E_U ?_)
        simp only [fOf, xCoord, hu, ↓reduceDIte, E_V, axisShiftPoints, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨eV ⟨u, by simpa [V] using hu⟩, rfl⟩
    · ext ⟨e, he⟩
      induction e using Sym2.ind with | _ u v
      have hadj : (perfectBinaryTree h).Adj u v := (mem_edgeSet _).mp he
      rw [dotProductEdgeWeights_mk, hf_inner_adj g hadj]
      change _ = dotProductEdgeWeights (perfectBinaryTree h) f₀ ⟨s(u, v), he⟩
      rw [dotProductEdgeWeights_mk]
      dsimp only [f₀]
      rw [hf_inner_adj (fun _ ↦ ⟨0, hm⟩) hadj]
  have hinj_g : Function.Injective
      (fun g : ↥U → Fin m ↦
        (⟨fOf g, hf_real g⟩ :
          {f : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
            IsDotProductRealization (perfectBinaryTree h) E w f})) := by
    intro g₁ g₂ heq
    funext u
    have hpt : fOf g₁ u.1 = fOf g₂ u.1 := congrFun (congrArg Subtype.val heq) u.1
    simp only [fOf, u.2, ↓reduceDIte] at hpt
    have hy' : ((g₁ u).1 : ℝ) = ((g₂ u).1 : ℝ) := by linarith [(pt2_inj.mp hpt).2]
    exact Fin.ext (Nat.cast_injective hy')
  have hfin : Finite {f : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
      IsDotProductRealization (perfectBinaryTree h) E w f} :=
    finite_realizations (perfectBinaryTree h) E w
  refine ⟨E, w, hE_card, hw_pos, ?_⟩
  rw [labelledDotProductCopyCount_eq_natCard]
  have hcard_dom : Nat.card (↥U → Fin m) = m ^ k₁ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← hcard_dom]
  exact @Nat.card_le_card_of_injective _ _ hfin _ hinj_g

/-- Explicit bipartite column-and-axis point configuration in `ℝ²` with strictly positive
dot-product edge weights realizing `Ω(n ^ perfectBinaryTreeColorMaxSize h)` unlabelled copies of
`perfectBinaryTree h` for every `h : ℕ` and every `n ≥ 2 ^ (h + 1) - 1`. -/
theorem exists_perfectBinaryTree_colorClass_lowerBound (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ^ (h + 1) - 1 ≤ n →
      ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree h).edgeSet → ℝ),
        E.card = n ∧ (∀ e, 0 < w e) ∧
        c * (n : ℝ) ^ perfectBinaryTreeColorMaxSize h ≤
          (unlabelledDotProductCopyCount (perfectBinaryTree h) E w : ℝ) := by
  classical
  let k₁ : ℕ := (binaryTreeMajorClass h).card
  let k₂ : ℕ := (binaryTreeMajorClass h)ᶜ.card
  have hk1_eq : k₁ = perfectBinaryTreeColorMaxSize h := card_binaryTreeMajorClass h
  have hk_sum : k₁ + k₂ = 2 ^ (h + 1) - 1 := by simp [k₁, k₂]
  have hk1_pos : 0 < k₁ := by
    rw [hk1_eq]
    rcases h with _ | _ | h
    · simp
    · simp
    · exact lt_trans (Nat.pow_pos (by norm_num))
        (two_pow_lt_perfectBinaryTreeColorMaxSize (by omega))
  let c : ℝ := 1 / (((2 ^ (h + 1) - 1).factorial : ℝ) * ((2 ^ (h + 2) : ℝ) ^ k₁))
  refine ⟨c, by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := (n - k₂) / k₁
  have hm_pos : 0 < m := Nat.div_pos (by omega) hk1_pos
  have hkm_le : k₁ * m + k₂ ≤ n := by
    have hmul : k₁ * m ≤ n - k₂ := Nat.mul_div_le (n - k₂) k₁
    omega
  obtain ⟨E, w, hE_card_raw, hw_pos, hm_pow_le_lab⟩ :=
    lowerBound_column_witness (h := h) (r := n - (k₁ * m + k₂)) hm_pos
  have hE_card : E.card = n := by
    have hE_eq : E.card = k₁ * m + k₂ + (n - (k₁ * m + k₂)) := hE_card_raw
    rw [hE_eq]
    omega
  have hlab_le_unlab :=
    labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount
      (perfectBinaryTree h) E w
  rw [Fintype.card_fin] at hlab_le_unlab
  have hn_le_mul_m := nat_le_two_pow_mul_div hk1_pos hk_sum hn
  have hn_pow_le : (n : ℝ) ^ k₁ ≤ ((2 ^ (h + 2) : ℝ) ^ k₁) * (m : ℝ) ^ k₁ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le_mul_m) k₁
  have hm_real :
      (m : ℝ) ^ k₁ ≤ ((2 ^ (h + 1) - 1).factorial : ℝ) *
        (unlabelledDotProductCopyCount (perfectBinaryTree h) E w : ℝ) := by
    exact_mod_cast le_trans hm_pow_le_lab hlab_le_unlab
  have hden_pos :
      0 < (((2 ^ (h + 1) - 1).factorial : ℝ) * ((2 ^ (h + 2) : ℝ) ^ k₁)) := by positivity
  refine ⟨E, w, hE_card, hw_pos, ?_⟩
  rw [← hk1_eq, show c * (n : ℝ) ^ k₁ =
      (n : ℝ) ^ k₁ / (((2 ^ (h + 1) - 1).factorial : ℝ) * ((2 ^ (h + 2) : ℝ) ^ k₁)) by
    simp [c, div_eq_mul_inv, mul_comm]]
  rw [div_le_iff₀ hden_pos]
  exact le_trans hn_pow_le
    (le_trans (mul_le_mul_of_nonneg_left hm_real (by positivity)) (le_of_eq (by ring)))

/-- Disproof of the `O(n ^ (2 ^ h))` upper bound on copies of `perfectBinaryTree h` in `ℝ²`
for every `h ≥ 2`, even when all edge weights are strictly positive. -/
theorem not_perfectBinaryTree_upperBound_two_pow_h {h : ℕ} (hh : 2 ≤ h) :
    ¬ ∃ (C : ℝ) (N₀ : ℕ), ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))), N₀ ≤ E.card →
      ∀ (w : (perfectBinaryTree h).edgeSet → ℝ), (∀ e, 0 < w e) →
        (unlabelledDotProductCopyCount (perfectBinaryTree h) E w : ℝ) ≤
          C * (E.card : ℝ) ^ (2 ^ h) := by
  rintro ⟨C, N₀, hupper⟩
  obtain ⟨c, hc_pos, hlower⟩ := exists_perfectBinaryTree_colorClass_lowerBound h
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  let n : ℕ := max (max (2 ^ (h + 1) - 1) N₀) (max k 1)
  have hn_tree : 2 ^ (h + 1) - 1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_N0 : N₀ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_k : k ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_one : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨E, w, hE_card, hw_pos, hE_lower⟩ := hlower n hn_tree
  have hE_upper := hupper E (hE_card ▸ hn_N0) w hw_pos
  rw [hE_card] at hE_upper
  have hk_real : C / c < (n : ℝ) := lt_of_lt_of_le hk (Nat.cast_le.mpr hn_k)
  have hC_lt : C < c * (n : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hc_pos).mp hk_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_one
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 ^ h) := pow_pos hn_pos _
  have hpow_lt : 2 ^ h + 1 ≤ perfectBinaryTreeColorMaxSize h :=
    two_pow_lt_perfectBinaryTreeColorMaxSize hh
  have hpow_le : (n : ℝ) ^ (2 ^ h + 1) ≤ (n : ℝ) ^ perfectBinaryTreeColorMaxSize h :=
    pow_le_pow_right₀ (by exact_mod_cast hn_one) hpow_lt
  have hcontra : C * (n : ℝ) ^ (2 ^ h) < c * (n : ℝ) ^ perfectBinaryTreeColorMaxSize h := by
    calc
      C * (n : ℝ) ^ (2 ^ h) < (c * (n : ℝ)) * (n : ℝ) ^ (2 ^ h) :=
        mul_lt_mul_of_pos_right hC_lt hpow_pos
      _ = c * (n : ℝ) ^ (2 ^ h + 1) := by rw [pow_succ']; ring
      _ ≤ c * (n : ℝ) ^ perfectBinaryTreeColorMaxSize h :=
        mul_le_mul_of_nonneg_left hpow_le hc_pos.le
  linarith

private lemma zeroWeight_cubic_witness (a b : ℕ) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
      E.card = a + b ∧
      b * (a * (a - 1)) ≤
        labelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0) := by
  classical
  let E_x := axisShiftPoints 1 a
  let E_y : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ : Finset (Fin b)).image fun j ↦ pt2 0 ((j.1 : ℝ) + 1)
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := E_x ∪ E_y
  have hEy_card : E_y.card = b := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hy : (i.1 : ℝ) = (j.1 : ℝ) := by linarith [(pt2_inj.mp hij).2]
      exact Fin.ext (Nat.cast_injective hy)
  have hdisj : Disjoint E_x E_y := by
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [E_x, axisShiftPoints, Finset.mem_image, Finset.mem_univ, true_and] at hpx
    simp only [E_y, Finset.mem_image, Finset.mem_univ, true_and] at hpy
    obtain ⟨i, rfl⟩ := hpx
    obtain ⟨j, hj⟩ := hpy
    have hx := (pt2_inj.mp hj).1
    norm_num at hx
    linarith [show (0 : ℝ) ≤ (i.1 : ℝ) from Nat.cast_nonneg _]
  have hE_card : E.card = a + b := by
    rw [Finset.card_union_of_disjoint hdisj, card_axisShiftPoints, hEy_card]
  let idxPairs : Finset (Fin a × Fin a) := (Finset.univ : Finset (Fin a)).offDiag
  let dom : Finset (Fin b × (Fin a × Fin a)) := Finset.univ ×ˢ idxPairs
  have hdom_card : dom.card = b * (a * (a - 1)) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  let v₀ : Fin (2 ^ (1 + 1) - 1) := ⟨0, by decide⟩
  let v₁ : Fin (2 ^ (1 + 1) - 1) := ⟨1, by decide⟩
  let v₂ : Fin (2 ^ (1 + 1) - 1) := ⟨2, by decide⟩
  let fOf : ↥dom → Fin (2 ^ (1 + 1) - 1) → EuclideanSpace ℝ (Fin 2) := fun x u ↦
    if u.1 = 0 then pt2 0 ((x.1.1.1 : ℝ) + 1)
    else if u.1 = 1 then pt2 ((x.1.2.1.1 : ℝ) + 1) 0
    else pt2 ((x.1.2.2.1 : ℝ) + 1) 0
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have hf_real : ∀ x : ↥dom,
      IsDotProductRealization (perfectBinaryTree 1) E (fun _ ↦ 0) (fOf x) := by
    intro x
    have hx_ne : x.1.2.1 ≠ x.1.2.2 :=
      (Finset.mem_offDiag.mp (Finset.mem_product.mp x.2).2).2.2
    rw [isDotProductRealization_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u v heq
      have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by have := u.2; omega
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by have := v.2; omega
      rcases hu with h0 | h1 | h2 <;> rcases hv with k0 | k1 | k2
      · exact Fin.ext (by omega)
      · exfalso; simp only [fOf, h0, k1, ↓reduceIte, h10] at heq
        linarith [(pt2_inj.mp heq).1, show (0 : ℝ) ≤ (x.1.2.1.1 : ℝ) from Nat.cast_nonneg _]
      · exfalso; simp only [fOf, h0, k2, ↓reduceIte, h20, h21] at heq
        linarith [(pt2_inj.mp heq).1, show (0 : ℝ) ≤ (x.1.2.2.1 : ℝ) from Nat.cast_nonneg _]
      · exfalso; simp only [fOf, h1, k0, ↓reduceIte, h10] at heq
        linarith [(pt2_inj.mp heq).1, show (0 : ℝ) ≤ (x.1.2.1.1 : ℝ) from Nat.cast_nonneg _]
      · exact Fin.ext (by omega)
      · exfalso; simp only [fOf, h1, k2, ↓reduceIte, h10, h20, h21] at heq
        have hx' : (x.1.2.1.1 : ℝ) = (x.1.2.2.1 : ℝ) := by linarith [(pt2_inj.mp heq).1]
        exact hx_ne (Fin.ext (Nat.cast_injective hx'))
      · exfalso; simp only [fOf, h2, k0, ↓reduceIte, h20, h21] at heq
        linarith [(pt2_inj.mp heq).1, show (0 : ℝ) ≤ (x.1.2.2.1 : ℝ) from Nat.cast_nonneg _]
      · exfalso; simp only [fOf, h2, k1, ↓reduceIte, h10, h20, h21] at heq
        have hx' : (x.1.2.2.1 : ℝ) = (x.1.2.1.1 : ℝ) := by linarith [(pt2_inj.mp heq).1]
        exact hx_ne.symm (Fin.ext (Nat.cast_injective hx'))
      · exact Fin.ext (by omega)
    · intro u
      have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by have := u.2; omega
      rcases hu with h0 | h1 | h2
      · refine Finset.mem_union_right E_x ?_
        simp only [fOf, h0, ↓reduceIte, E_y, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x.1.1, rfl⟩
      · refine Finset.mem_union_left E_y ?_
        simp only [fOf, h1, ↓reduceIte, h10, E_x, axisShiftPoints,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x.1.2.1, by simp⟩
      · refine Finset.mem_union_left E_y ?_
        simp only [fOf, h2, ↓reduceIte, h20, h21, E_x,
          axisShiftPoints, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x.1.2.2, by simp⟩
    · ext ⟨e, he⟩
      induction e using Sym2.ind with | _ u v
      have hadj : (perfectBinaryTree 1).Adj u v := (mem_edgeSet _).mp he
      rw [perfectBinaryTree_adj] at hadj
      rw [dotProductEdgeWeights_mk]
      have hu : u.1 < 3 := u.2
      have hv : v.1 < 3 := v.2
      have hcases : (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) := by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne hadj.1
        rcases hadj.2 with hdiv | hdiv <;> omega
      rcases hcases with ⟨hu0, hv1 | hv2⟩ | ⟨hv0, hu1 | hu2⟩
      · dsimp only [fOf]; rw [hu0, hv1]; simp [inner_pt2]
      · dsimp only [fOf]; rw [hu0, hv2]; simp [inner_pt2]
      · dsimp only [fOf]; rw [hv0, hu1]; simp [inner_pt2]
      · dsimp only [fOf]; rw [hv0, hu2]; simp [inner_pt2]
  have hinj_dom : Function.Injective
      (fun x : ↥dom ↦
        (⟨fOf x, hf_real x⟩ :
          {f : Fin (2 ^ (1 + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
            IsDotProductRealization (perfectBinaryTree 1) E (fun _ ↦ 0) f})) := by
    intro x y heq
    have h0 : fOf x v₀ = fOf y v₀ := congrFun (congrArg Subtype.val heq) v₀
    have h1 : fOf x v₁ = fOf y v₁ := congrFun (congrArg Subtype.val heq) v₁
    have h2 : fOf x v₂ = fOf y v₂ := congrFun (congrArg Subtype.val heq) v₂
    simp only [fOf, v₀, v₁, v₂, ↓reduceIte, h10, h20, h21] at h0 h1 h2
    have hy' : (x.1.1.1 : ℝ) = (y.1.1.1 : ℝ) := by linarith [(pt2_inj.mp h0).2]
    have hx1' : (x.1.2.1.1 : ℝ) = (y.1.2.1.1 : ℝ) := by linarith [(pt2_inj.mp h1).1]
    have hx2' : (x.1.2.2.1 : ℝ) = (y.1.2.2.1 : ℝ) := by linarith [(pt2_inj.mp h2).1]
    exact Subtype.ext (Prod.ext (Fin.ext (Nat.cast_injective hy'))
      (Prod.ext (Fin.ext (Nat.cast_injective hx1')) (Fin.ext (Nat.cast_injective hx2'))))
  have hfin : Finite {f : Fin (2 ^ (1 + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
      IsDotProductRealization (perfectBinaryTree 1) E (fun _ ↦ 0) f} :=
    finite_realizations (perfectBinaryTree 1) E (fun _ ↦ 0)
  refine ⟨E, hE_card, ?_⟩
  rw [labelledDotProductCopyCount_eq_natCard, ← hdom_card,
    ← Fintype.card_coe dom, ← Nat.card_eq_fintype_card]
  exact @Nat.card_le_card_of_injective _ _ hfin _ hinj_dom

/-- Placing points on the two coordinate axes shows why the standing nonzero-weight assumption is
essential at `h = 1`: when `w = 0`, `perfectBinaryTree 1` admits `Ω(n ^ 3)` unlabelled copies. -/
theorem exists_perfectBinaryTree_one_zero_weight_cubic :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
        E.card = n ∧
        c * (n : ℝ) ^ 3 ≤
          (unlabelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0) : ℝ) := by
  classical
  refine ⟨(1 : ℝ) / 144, by norm_num, fun n hn ↦ ?_⟩
  let a : ℕ := (n + 1) / 2
  let b : ℕ := n - a
  obtain ⟨E, hE_sum, hlab_ge⟩ := zeroWeight_cubic_witness a b
  have hE_card : E.card = n := by rw [hE_sum]; omega
  have hlab_le_unlab :=
    labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount
      (perfectBinaryTree 1) E (fun _ ↦ 0)
  have hfac : (Fintype.card (Fin (2 ^ (1 + 1) - 1))).factorial = 6 := by decide
  rw [hfac] at hlab_le_unlab
  have hn_le_3b : n ≤ 3 * b := by omega
  have hn_le_2a : n ≤ 2 * a := by omega
  have hn_le_4a : n ≤ 4 * (a - 1) := by omega
  have hcube_nat :
      n ^ 3 ≤ 144 * unlabelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0) := by
    calc
      n ^ 3 = n * n * n := by ring
      _ ≤ (3 * b) * (2 * a) * (4 * (a - 1)) := by gcongr
      _ = 24 * (b * (a * (a - 1))) := by ring
      _ ≤ 24 * (6 * unlabelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0)) :=
        Nat.mul_le_mul_left 24 (le_trans hlab_ge hlab_le_unlab)
      _ = 144 * unlabelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0) := by ring
  refine ⟨E, hE_card, ?_⟩
  have hcube_real :
      (n : ℝ) ^ 3 ≤ 144 * (unlabelledDotProductCopyCount (perfectBinaryTree 1) E (fun _ ↦ 0) : ℝ) :=
    by exact_mod_cast hcube_nat
  linarith

end LowerBounds

/-! ### 3. Planar 2-Star Lemma and Sharp Upper Bounds -/

section UpperBounds

private lemma eq_div_smul_of_mem_radialLine {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hp1 : ⟪p, q₁⟫_ℝ = α₁) (hp2 : ⟪p, q₂⟫_ℝ = α₂)
    (hrad : q₂ ∈ radialLine (K := ℝ) q₁) :
    q₂ = (α₂ / α₁) • q₁ := by
  obtain ⟨v, _, _, hv_set⟩ :=
    (isLineThroughOrigin_iff_exists_span_singleton _).mp
      (isLineThroughOrigin_radialLine (K := ℝ) hq₁)
  have hq₁_span : q₁ ∈ Submodule.span ℝ {v} := by
    rw [← SetLike.mem_coe, ← hv_set]
    exact mem_radialLine_self (K := ℝ) q₁
  have hq₂_span : q₂ ∈ Submodule.span ℝ {v} := by
    rw [← SetLike.mem_coe, ← hv_set]
    exact hrad
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hq₁_span
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hq₂_span
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hq₁ (by rw [← hc₁, h0, zero_smul])
  have hq₂_eq : q₂ = (c₂ / c₁) • q₁ := by
    rw [← hc₂, ← hc₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]
  have hc_inner : (c₂ / c₁) * α₁ = α₂ := by
    calc
      (c₂ / c₁) * α₁ = (c₂ / c₁) * ⟪p, q₁⟫_ℝ := by rw [hp1]
      _ = ⟪p, (c₂ / c₁) • q₁⟫_ℝ := by rw [inner_smul_right]
      _ = ⟪p, q₂⟫_ℝ := by rw [← hq₂_eq]
      _ = α₂ := hp2
  rw [hq₂_eq, eq_div_of_mul_eq hα₁ hc_inner]

private lemma card_cherryTriples_ne_line_le (E : Finset (EuclideanSpace ℝ (Fin 2)))
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hT_spec : ∀ t ∈ T, t ∈ E ×ˢ (E ×ˢ E) ∧ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂)
    (hT_ne : ∀ t ∈ T,
      AffineSubspace.innerEqLine t.2.1 α₁ ≠ AffineSubspace.innerEqLine t.2.2 α₂) :
    T.card ≤ E.card ^ 2 := by
  let proj : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun t ↦ (t.2.1, t.2.2)
  have hle : T.card ≤ (E ×ˢ E).card := by
    refine Finset.card_le_card_of_injOn proj (fun t ht ↦ (Finset.mem_product.mp (hT_spec t ht).1).2)
      fun t ht t' ht' heq ↦ ?_
    have ht_s := (hT_spec t ht).2
    have ht'_s := (hT_spec t' ht').2
    have hq1_eq : t.2.1 = t'.2.1 := (Prod.ext_iff.mp heq).1
    have hq2_eq : t.2.2 = t'.2.2 := (Prod.ext_iff.mp heq).2
    have hq1_ne : t.2.1 ≠ 0 := fun h0 ↦ hα₁ (by simpa [h0] using ht_s.1.symm)
    have hq2_ne : t.2.2 ≠ 0 := fun h0 ↦ hα₂ (by simpa [h0] using ht_s.2.symm)
    have hp_eq : t.1 = t'.1 := by
      by_contra hp_ne
      have hp1 : t.1 ∈ AffineSubspace.innerEqLine t.2.1 α₁ := by
        rw [AffineSubspace.mem_innerEqLine_iff, real_inner_comm]; exact ht_s.1
      have hp2 : t.1 ∈ AffineSubspace.innerEqLine t.2.2 α₂ := by
        rw [AffineSubspace.mem_innerEqLine_iff, real_inner_comm]; exact ht_s.2
      have hp1' : t'.1 ∈ AffineSubspace.innerEqLine t.2.1 α₁ := by
        rw [AffineSubspace.mem_innerEqLine_iff, hq1_eq, real_inner_comm]; exact ht'_s.1
      have hp2' : t'.1 ∈ AffineSubspace.innerEqLine t.2.2 α₂ := by
        rw [AffineSubspace.mem_innerEqLine_iff, hq2_eq, real_inner_comm]; exact ht'_s.2
      exact hT_ne t ht (AffineSubspace.eq_of_mem_of_finrank_direction_eq_one
        (AffineSubspace.finrank_direction_innerEqLine hq1_ne α₁)
        (AffineSubspace.finrank_direction_innerEqLine hq2_ne α₂) hp_ne hp1 hp1' hp2 hp2')
    exact Prod.ext hp_eq (Prod.ext hq1_eq hq2_eq)
  simpa [Finset.card_product, sq] using hle

private lemma card_cherryTriples_eq_line_le (E : Finset (EuclideanSpace ℝ (Fin 2)))
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hT_spec : ∀ t ∈ T, t ∈ E ×ˢ (E ×ˢ E) ∧ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂)
    (hT_eq : ∀ t ∈ T,
      AffineSubspace.innerEqLine t.2.1 α₁ = AffineSubspace.innerEqLine t.2.2 α₂) :
    T.card ≤ E.card ^ 2 := by
  let proj : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun t ↦ (t.1, t.2.1)
  have hq2_of : ∀ s ∈ T, s.2.2 = (α₂ / α₁) • s.2.1 := fun s hs ↦ by
    have hs_s := (hT_spec s hs).2
    have hq1_ne : s.2.1 ≠ 0 := fun h0 ↦ hα₁ (by simpa [h0] using hs_s.1.symm)
    have hq2_ne : s.2.2 ≠ 0 := fun h0 ↦ hα₂ (by simpa [h0] using hs_s.2.symm)
    exact eq_div_smul_of_mem_radialLine hα₁ hq1_ne hs_s.1 hs_s.2
      (mem_radialLine_of_innerEqLine_eq hq1_ne hq2_ne (hT_eq s hs))
  have hle : T.card ≤ (E ×ˢ E).card := by
    refine Finset.card_le_card_of_injOn proj
      (fun t ht ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (hT_spec t ht).1).1,
         (Finset.mem_product.mp (Finset.mem_product.mp (hT_spec t ht).1).2).1⟩)
      fun t ht t' ht' heq ↦ ?_
    have hp_eq : t.1 = t'.1 := (Prod.ext_iff.mp heq).1
    have hq1_eq : t.2.1 = t'.2.1 := (Prod.ext_iff.mp heq).2
    have hq2_eq : t.2.2 = t'.2.2 := by rw [hq2_of t ht, hq2_of t' ht', hq1_eq]
    exact Prod.ext hp_eq (Prod.ext hq1_eq hq2_eq)
  simpa [Finset.card_product, sq] using hle

/-- **Planar 2-star lemma**: for any finite planar point set `E` and nonzero levels `α₁, α₂ ≠ 0`,
at most `2 * E.card ^ 2` triples `(p, (q₁, q₂)) ∈ E × (E × E)` satisfy `⟪p, q₁⟫ = α₁` and
`⟪p, q₂⟫ = α₂`. -/
theorem card_cherryTriples_le (E : Finset (EuclideanSpace ℝ (Fin 2)))
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    [DecidablePred fun t : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂] :
    ((E ×ˢ (E ×ˢ E)).filter fun t ↦ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂).card ≤
      2 * E.card ^ 2 := by
  classical
  let T := (E ×ˢ (E ×ˢ E)).filter fun t ↦ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂
  have hT_congr :
      ((E ×ˢ (E ×ˢ E)).filter fun t ↦ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂) = T := by
    ext t; simp [T]
  rw [hT_congr]
  let T₁ := T.filter fun t ↦
    AffineSubspace.innerEqLine t.2.1 α₁ ≠ AffineSubspace.innerEqLine t.2.2 α₂
  let T₂ := T.filter fun t ↦
    AffineSubspace.innerEqLine t.2.1 α₁ = AffineSubspace.innerEqLine t.2.2 α₂
  have hT_sub : T ⊆ T₁ ∪ T₂ := by
    intro t ht
    by_cases heq : AffineSubspace.innerEqLine t.2.1 α₁ = AffineSubspace.innerEqLine t.2.2 α₂
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, heq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, heq⟩)
  have h1 := card_cherryTriples_ne_line_le E hα₁ hα₂ T₁
    (fun t ht ↦ by
      have hm := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      exact ⟨hm.1, hm.2⟩)
    (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h2 := card_cherryTriples_eq_line_le E hα₁ hα₂ T₂
    (fun t ht ↦ by
      have hm := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      exact ⟨hm.1, hm.2⟩)
    (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have hcard : T.card ≤ T₁.card + T₂.card :=
    le_trans (Finset.card_le_card hT_sub) (Finset.card_union_le T₁ T₂)
  omega

/-- Constant factor in the sharp repaired upper bound on labelled dot-product copies of
`perfectBinaryTree h` in `ℝ²`. -/
def binaryTreeUpperBoundConst : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | h + 2 => binaryTreeUpperBoundConst h * 2 ^ (2 ^ (h + 1))

@[simp]
theorem binaryTreeUpperBoundConst_zero : binaryTreeUpperBoundConst 0 = 1 :=
  rfl

@[simp]
theorem binaryTreeUpperBoundConst_one : binaryTreeUpperBoundConst 1 = 2 :=
  rfl

/-- Two-step recurrence for `binaryTreeUpperBoundConst`. -/
theorem binaryTreeUpperBoundConst_add_two (h : ℕ) :
    binaryTreeUpperBoundConst (h + 2) = binaryTreeUpperBoundConst h * 2 ^ (2 ^ (h + 1)) :=
  rfl

private lemma perfectBinaryTree_succ2_partition (h : ℕ)
    (v : Fin (2 ^ (h + 3) - 1)) :
    (∃ u : Fin (2 ^ (h + 1) - 1), u.1 = v.1) ∨
      ∃ j : Fin (2 ^ (h + 1)),
        v.1 = 2 ^ (h + 1) - 1 + j.1 ∨
        v.1 = 2 * (2 ^ (h + 1) + j.1) - 1 ∨
        v.1 = 2 * (2 ^ (h + 1) + j.1) := by
  set p : ℕ := 2 ^ (h + 1)
  have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
  have hp2 : 2 ^ (h + 2) = 2 * p := by simp [p, pow_succ']
  have hp3 : 2 ^ (h + 3) = 4 * p := by simp [p, pow_succ']; ring
  have hv_lt : v.1 < 4 * p - 1 := by rw [← hp3]; exact v.2
  by_cases hv1 : v.1 < p - 1
  · exact Or.inl ⟨⟨v.1, hv1⟩, rfl⟩
  · refine Or.inr ?_
    by_cases hv2 : v.1 + 1 < 2 * p
    · refine ⟨⟨v.1 + 1 - p, by omega⟩, Or.inl ?_⟩
      dsimp
      omega
    · refine ⟨⟨(v.1 + 1) / 2 - p, by omega⟩, ?_⟩
      rcases Nat.even_or_odd (v.1 + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine Or.inr (Or.inl ?_)
        dsimp
        omega
      · refine Or.inr (Or.inr ?_)
        dsimp
        omega

private lemma labelledDotProductCopyCount_perfectBinaryTree_add_two_le (h : ℕ)
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree (h + 2)).edgeSet → ℝ)
    (hw : ∀ e, w e ≠ 0)
    (ih : ∀ w' : (perfectBinaryTree h).edgeSet → ℝ, (∀ e, w' e ≠ 0) →
      labelledDotProductCopyCount (perfectBinaryTree h) E w' ≤
        binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h) :
    labelledDotProductCopyCount (perfectBinaryTree (h + 2)) E w ≤
      binaryTreeUpperBoundConst (h + 2) * E.card ^ perfectBinaryTreeColorMaxSize (h + 2) := by
  classical
  have hpow1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
  have hpow3 : 2 ^ (h + 3) = 4 * 2 ^ (h + 1) := by ring
  let ι : Fin (2 ^ (h + 1) - 1) → Fin (2 ^ (h + 3) - 1) := Fin.castLE (by omega)
  have hι_inj : Function.Injective ι := Fin.castLE_injective (by omega)
  have hι_adj : ∀ {u v : Fin (2 ^ (h + 1) - 1)},
      (perfectBinaryTree h).Adj u v → (perfectBinaryTree (h + 2)).Adj (ι u) (ι v) := by
    intro u v huv
    rw [perfectBinaryTree_adj] at huv ⊢
    exact ⟨fun h_eq ↦ huv.1 (hι_inj h_eq), huv.2⟩
  have hι_edge : ∀ e : (perfectBinaryTree h).edgeSet,
      Sym2.map ι e.1 ∈ (perfectBinaryTree (h + 2)).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v
    rw [mem_edgeSet] at he
    simpa [Sym2.map_mk, mem_edgeSet] using hι_adj he
  let w_top : (perfectBinaryTree h).edgeSet → ℝ := fun e ↦ w ⟨Sym2.map ι e.1, hι_edge e⟩
  let par : Fin (2 ^ (h + 1)) → Fin (2 ^ (h + 3) - 1) :=
    fun j ↦ ⟨2 ^ (h + 1) - 1 + j.1, by omega⟩
  let left : Fin (2 ^ (h + 1)) → Fin (2 ^ (h + 3) - 1) :=
    fun j ↦ ⟨2 * (2 ^ (h + 1) + j.1) - 1, by omega⟩
  let right : Fin (2 ^ (h + 1)) → Fin (2 ^ (h + 3) - 1) :=
    fun j ↦ ⟨2 * (2 ^ (h + 1) + j.1), by omega⟩
  have h_left_adj : ∀ j : Fin (2 ^ (h + 1)),
      s(par j, left j) ∈ (perfectBinaryTree (h + 2)).edgeSet := fun j ↦ by
    rw [mem_edgeSet, perfectBinaryTree_adj]
    exact ⟨Fin.ne_of_val_ne (by dsimp [par, left]; omega), Or.inr (by dsimp [par, left]; omega)⟩
  have h_right_adj : ∀ j : Fin (2 ^ (h + 1)),
      s(par j, right j) ∈ (perfectBinaryTree (h + 2)).edgeSet := fun j ↦ by
    rw [mem_edgeSet, perfectBinaryTree_adj]
    exact ⟨Fin.ne_of_val_ne (by dsimp [par, right]; omega), Or.inr (by dsimp [par, right]; omega)⟩
  let cherry : Fin (2 ^ (h + 1)) → Finset (EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ (E ×ˢ (E ×ˢ E)).filter fun t ↦
      ⟪t.1, t.2.1⟫_ℝ = w ⟨s(par j, left j), h_left_adj j⟩ ∧
      ⟪t.1, t.2.2⟫_ℝ = w ⟨s(par j, right j), h_right_adj j⟩
  let toTarget :
      {f : Fin (2 ^ (h + 3) - 1) → EuclideanSpace ℝ (Fin 2) //
        IsDotProductRealization (perfectBinaryTree (h + 2)) E w f} →
      {g : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
        IsDotProductRealization (perfectBinaryTree h) E w_top g} ×
      (∀ j : Fin (2 ^ (h + 1)), ↥(cherry j)) :=
    fun f ↦
      (⟨f.1 ∘ ι, by
        rw [isDotProductRealization_iff]
        refine ⟨f.2.1.comp hι_inj, fun u ↦ f.2.2.1 (ι u), ?_⟩
        ext ⟨e, he⟩
        induction e using Sym2.ind with | _ u v
        have h_edge_uv : s(ι u, ι v) ∈ (perfectBinaryTree (h + 2)).edgeSet :=
          (mem_edgeSet _).mpr (hι_adj ((mem_edgeSet _).mp he))
        have hdot := congrFun f.2.2.2 ⟨s(ι u, ι v), h_edge_uv⟩
        rw [dotProductEdgeWeights_mk] at hdot ⊢
        simpa [w_top, Sym2.map_mk] using hdot⟩,
      fun j ↦ ⟨(f.1 (par j), (f.1 (left j), f.1 (right j))), by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨f.2.2.1 (par j), ⟨f.2.2.1 (left j), f.2.2.1 (right j)⟩⟩, ?_, ?_⟩
        · simpa using congrFun f.2.2.2 ⟨s(par j, left j), h_left_adj j⟩
        · simpa using congrFun f.2.2.2 ⟨s(par j, right j), h_right_adj j⟩⟩)
  have hinj : Function.Injective toTarget := by
    intro f₁ f₂ heq
    have h_top : f₁.1 ∘ ι = f₂.1 ∘ ι := congrArg Subtype.val (congrArg Prod.fst heq)
    have h_bot : ∀ j : Fin (2 ^ (h + 1)),
        (f₁.1 (par j), (f₁.1 (left j), f₁.1 (right j))) =
        (f₂.1 (par j), (f₂.1 (left j), f₂.1 (right j))) := fun j ↦
      congrArg Subtype.val (congrFun (congrArg Prod.snd heq) j)
    apply Subtype.ext
    funext v
    rcases perfectBinaryTree_succ2_partition h v with ⟨u, hu⟩ | ⟨j, hj | hj | hj⟩
    · have huv : ι u = v := Fin.ext hu
      rw [← huv]
      exact congrFun h_top u
    · have hpv : par j = v := Fin.ext hj.symm
      rw [← hpv]
      exact congrArg Prod.fst (h_bot j)
    · have hlv : left j = v := Fin.ext hj.symm
      rw [← hlv]
      exact congrArg (fun t ↦ t.2.1) (h_bot j)
    · have hrv : right j = v := Fin.ext hj.symm
      rw [← hrv]
      exact congrArg (fun t ↦ t.2.2) (h_bot j)
  have hfin : Finite {g : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
      IsDotProductRealization (perfectBinaryTree h) E w_top g} :=
    finite_realizations (perfectBinaryTree h) E w_top
  have hfin_prod : Finite ({g : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
      IsDotProductRealization (perfectBinaryTree h) E w_top g} ×
      (∀ j : Fin (2 ^ (h + 1)), ↥(cherry j))) := inferInstance
  have hcard_le :
      labelledDotProductCopyCount (perfectBinaryTree (h + 2)) E w ≤
        Nat.card {g : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
          IsDotProductRealization (perfectBinaryTree h) E w_top g} *
        Nat.card (∀ j : Fin (2 ^ (h + 1)), ↥(cherry j)) := by
    rw [labelledDotProductCopyCount_eq_natCard, ← Nat.card_prod]
    exact @Nat.card_le_card_of_injective _ _ hfin_prod toTarget hinj
  have h_ih :
      Nat.card {g : Fin (2 ^ (h + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
          IsDotProductRealization (perfectBinaryTree h) E w_top g} ≤
        binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h := by
    rw [← labelledDotProductCopyCount_eq_natCard]
    exact ih w_top (fun e ↦ hw _)
  have h_cherries :
      Nat.card (∀ j : Fin (2 ^ (h + 1)), ↥(cherry j)) ≤
        2 ^ (2 ^ (h + 1)) * E.card ^ (2 ^ (h + 2)) := by
    rw [Nat.card_pi]
    calc
      ∏ j : Fin (2 ^ (h + 1)), Nat.card ↥(cherry j)
          = ∏ j : Fin (2 ^ (h + 1)), (cherry j).card := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ ∏ _j : Fin (2 ^ (h + 1)), (2 * E.card ^ 2) := by
            refine Finset.prod_le_prod fun j _ ↦ ?_
            exact card_cherryTriples_le E (hw _) (hw _)
      _ = (2 * E.card ^ 2) ^ (2 ^ (h + 1)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (2 ^ (h + 1)) * E.card ^ (2 * 2 ^ (h + 1)) := by
            rw [mul_pow, ← pow_mul]
      _ = 2 ^ (2 ^ (h + 1)) * E.card ^ (2 ^ (h + 2)) := by rw [← hpow2]
  calc
    labelledDotProductCopyCount (perfectBinaryTree (h + 2)) E w
        ≤ (binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h) *
            (2 ^ (2 ^ (h + 1)) * E.card ^ (2 ^ (h + 2))) :=
          le_trans hcard_le (Nat.mul_le_mul h_ih h_cherries)
    _ = (binaryTreeUpperBoundConst h * 2 ^ (2 ^ (h + 1))) *
          (E.card ^ perfectBinaryTreeColorMaxSize h * E.card ^ (2 ^ (h + 2))) := by ring
    _ = binaryTreeUpperBoundConst (h + 2) * E.card ^ perfectBinaryTreeColorMaxSize (h + 2) := by
          rw [← pow_add, ← binaryTreeUpperBoundConst_add_two,
            ← perfectBinaryTreeColorMaxSize_add_two]

/-- Sharp upper bound on labelled dot-product realizations of `perfectBinaryTree h` in any finite
planar point set `E` with nonzero edge weights: for all `h : ℕ`, at most
`binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h` labelled copies occur. -/
theorem labelledDotProductCopyCount_perfectBinaryTree_le (h : ℕ)
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree h).edgeSet → ℝ)
    (hw : ∀ e, w e ≠ 0) :
    labelledDotProductCopyCount (perfectBinaryTree h) E w ≤
      binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h := by
  classical
  revert w
  refine two_step_induction
    (P := fun n ↦ ∀ w : (perfectBinaryTree n).edgeSet → ℝ, (∀ e, w e ≠ 0) →
      labelledDotProductCopyCount (perfectBinaryTree n) E w ≤
        binaryTreeUpperBoundConst n * E.card ^ perfectBinaryTreeColorMaxSize n)
    ?_ ?_ ?_ h
  · intro w _
    rw [labelledDotProductCopyCount_eq_natCard]
    simp only [binaryTreeUpperBoundConst_zero, perfectBinaryTreeColorMaxSize_zero,
      one_mul, pow_one]
    let toE : {f : Fin (2 ^ (0 + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
        IsDotProductRealization (perfectBinaryTree 0) E w f} → ↥E :=
      fun f ↦ ⟨f.1 ⟨0, by decide⟩, f.2.2.1 ⟨0, by decide⟩⟩
    have hinj : Function.Injective toE := by
      intro f g heq
      apply Subtype.ext
      funext u
      have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.2; omega)
      rw [hu]
      exact congrArg Subtype.val heq
    have hle := Nat.card_le_card_of_injective toE hinj
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hle
  · intro w hw
    rw [labelledDotProductCopyCount_eq_natCard, binaryTreeUpperBoundConst_one,
      perfectBinaryTreeColorMaxSize_one]
    let v₀ : Fin (2 ^ (1 + 1) - 1) := ⟨0, by decide⟩
    let v₁ : Fin (2 ^ (1 + 1) - 1) := ⟨1, by decide⟩
    let v₂ : Fin (2 ^ (1 + 1) - 1) := ⟨2, by decide⟩
    have h01 : s(v₀, v₁) ∈ (perfectBinaryTree 1).edgeSet := by
      rw [mem_edgeSet, perfectBinaryTree_adj]; decide
    have h02 : s(v₀, v₂) ∈ (perfectBinaryTree 1).edgeSet := by
      rw [mem_edgeSet, perfectBinaryTree_adj]; decide
    let α₁ : ℝ := w ⟨s(v₀, v₁), h01⟩
    let α₂ : ℝ := w ⟨s(v₀, v₂), h02⟩
    let S := (E ×ˢ (E ×ˢ E)).filter fun t ↦ ⟪t.1, t.2.1⟫_ℝ = α₁ ∧ ⟪t.1, t.2.2⟫_ℝ = α₂
    let toS : {f : Fin (2 ^ (1 + 1) - 1) → EuclideanSpace ℝ (Fin 2) //
        IsDotProductRealization (perfectBinaryTree 1) E w f} → ↥S :=
      fun f ↦ ⟨(f.1 v₀, (f.1 v₁, f.1 v₂)), by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨f.2.2.1 v₀, ⟨f.2.2.1 v₁, f.2.2.1 v₂⟩⟩, ?_, ?_⟩
        · simpa [α₁] using congrFun f.2.2.2 ⟨s(v₀, v₁), h01⟩
        · simpa [α₂] using congrFun f.2.2.2 ⟨s(v₀, v₂), h02⟩⟩
    have hinj : Function.Injective toS := by
      intro f g heq
      apply Subtype.ext
      funext u
      have hp := congrArg Subtype.val heq
      have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by have := u.2; omega
      rcases hu with h0 | h1 | h2
      · rw [show u = v₀ from Fin.ext h0]; exact (Prod.ext_iff.mp hp).1
      · rw [show u = v₁ from Fin.ext h1]; exact (Prod.ext_iff.mp (Prod.ext_iff.mp hp).2).1
      · rw [show u = v₂ from Fin.ext h2]; exact (Prod.ext_iff.mp (Prod.ext_iff.mp hp).2).2
    have hle := Nat.card_le_card_of_injective toS hinj
    have hS_card : Nat.card ↥S = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hS_card] at hle
    exact le_trans hle (card_cherryTriples_le E (hw _) (hw _))
  · intro n ih w hw
    exact labelledDotProductCopyCount_perfectBinaryTree_add_two_le n E w hw ih

/-- Sharp upper bound on unlabelled dot-product copies of `perfectBinaryTree h` in any finite
planar point set `E` with nonzero edge weights: for all `h : ℕ`, at most
`binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h` unlabelled copies
occur. -/
theorem unlabelledDotProductCopyCount_perfectBinaryTree_le (h : ℕ)
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree h).edgeSet → ℝ)
    (hw : ∀ e, w e ≠ 0) :
    unlabelledDotProductCopyCount (perfectBinaryTree h) E w ≤
      binaryTreeUpperBoundConst h * E.card ^ perfectBinaryTreeColorMaxSize h :=
  le_trans (unlabelledDotProductCopyCount_le_labelledDotProductCopyCount (perfectBinaryTree h) E w)
    (labelledDotProductCopyCount_perfectBinaryTree_le h E w hw)

/-- For `h ≤ 1`, any nonzero edge-weight vector `w` admits at most `2 * E.card ^ (2 ^ h)`
unlabelled dot-product copies of `perfectBinaryTree h` in `E ⊆ ℝ²`. -/
theorem unlabelledDotProductCopyCount_perfectBinaryTree_le_two_pow_of_le_one {h : ℕ}
    (hh : h ≤ 1) (E : Finset (EuclideanSpace ℝ (Fin 2)))
    (w : (perfectBinaryTree h).edgeSet → ℝ) (hw : ∀ e, w e ≠ 0) :
    unlabelledDotProductCopyCount (perfectBinaryTree h) E w ≤ 2 * E.card ^ (2 ^ h) := by
  have hle := unlabelledDotProductCopyCount_perfectBinaryTree_le h E w hw
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hh with rfl | rfl
  · simp only [binaryTreeUpperBoundConst_zero, perfectBinaryTreeColorMaxSize_zero,
      one_mul, pow_one, pow_zero] at hle ⊢
    omega
  · simpa [binaryTreeUpperBoundConst_one, perfectBinaryTreeColorMaxSize_one] using hle

end UpperBounds

end Papers.arxiv_2409_09683
