module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04924.Defs
import Mathlib.Tactic.FinCases

/-!
# Case 2 Invariant Subspace and Reduced Walk Operators (Section 3.2 & Section 4.3)

This module formalizes the 5-dimensional invariant subspace `span{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}`
for Case 2 (only the first subset of `completeEquipartiteGraph M N` contains `n` marked vertices)
and proves exact intertwining with the full graph quantum walk operators `S`, `C(α)`, `Q(β)`,
`U(α, β)`, `walkState`, and `robustWalkState` (`main.tex:296-371, 577-591`).

## Main definitions

- `case2Type`, `case2Count`, `case2Basis`, `case2Embed`: orthonormal basis
  `{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}` and isometric embedding into `EuclideanSpace ℂ G.Dart`.
- `case2UniformVec`: exact 5D coordinates of `uniformInitialState`.
- `case2Wa`, `case2Wb`, `case2Wc`: exact coin weights `w_a, w_b, w_c` satisfying
  `w_a² + w_b² + w_c² = 1`.
- `case2Shift`, `case2Coin`, `case2Query`, `case2Search`, `case2DoubleStep`,
  `case2RobustWalkMatrix`: exact `5 × 5` reduced walk operators.

## Main results

- `uniformInitialState_eq_case2Embed`, `norm_sq_case2UniformVec_sub_cc`,
  `successProb_case2Embed`: initial state, `|ψ₀⟩ - |cc⟩` error bound `≤ 4 / M`, and exact
  success probability `‖v 0‖² + ‖v 1‖²`.
- `applyMatrix_searchMatrix_case2Embed`, `walkState_case2Embed`, `robustWalkState_case2Embed`:
  exact intertwining between the full graph walk and the 5D reduced matrices.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Case2Basis

/-- Classification of darts of `completeEquipartiteGraph M N` into the five Case 2 types:
`0 = ca`, `1 = ac`, `2 = bc`, `3 = cb`, `4 = cc` (`main.tex:312-322`). -/
def case2Type (M N n : ℕ) (d : (completeEquipartiteGraph M N).Dart) : Fin 5 :=
  if d.fst.1.val = 0 then
    if d.fst.2.val < n then 1 else 2
  else if d.snd.1.val = 0 then
    if d.snd.2.val < n then 0 else 3
  else 4

/-- Number of darts of each Case 2 type (`0 = ca`, `1 = ac`, `2 = bc`, `3 = cb`, `4 = cc`). -/
def case2Count (M N n : ℕ) : Fin 5 → ℕ
  | 0 => (M - 1) * N * n
  | 1 => (M - 1) * N * n
  | 2 => (M - 1) * N * (N - n)
  | 3 => (M - 1) * N * (N - n)
  | 4 => (M - 1) * (M - 2) * N * N

theorem case2Count_pos {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (k : Fin 5) :
    0 < case2Count M N n k := by
  fin_cases k <;> simp only [case2Count]
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

private lemma card_fin_lt' {N n : ℕ} (hn : n ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < n).card = n := by
  refine (Finset.card_bij
    (t := (Finset.univ : Finset (Fin n)))
    (fun (j : Fin N) (hj : j ∈ Finset.univ.filter fun j : Fin N ↦ j.val < n) ↦
      (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hn⟩, by simp [k.isLt], rfl⟩)).trans
    (Fintype.card_fin n)

private lemma card_fin_ge' {N n : ℕ} (hn : n ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ ¬(j.val < n)).card = N - n := by
  have hpart : (Finset.univ.filter fun j : Fin N ↦ j.val < n).card +
      (Finset.univ.filter fun j : Fin N ↦ ¬(j.val < n)).card = N := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun j : Fin N ↦ j.val < n) ∪
          (Finset.univ.filter fun j : Fin N ↦ ¬(j.val < n)) = Finset.univ := by
        ext j; by_cases hj : j.val < n <;> simp [hj]; omega
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hj2 hj1
  rw [card_fin_lt' hn] at hpart; omega

private lemma card_fin_ne_zero {M : ℕ} (hM : 1 ≤ M) :
    (Finset.univ.filter fun p : Fin M ↦ p.val ≠ 0).card = M - 1 := by
  have h1 : (Finset.univ.filter fun p : Fin M ↦ p.val = 0).card = 1 := by
    have hset : (Finset.univ.filter fun p : Fin M ↦ p.val = 0) = {⟨0, by omega⟩} := by
      ext p; simp [Fin.ext_iff]
    rw [hset, Finset.card_singleton]
  have hpart : (Finset.univ.filter fun p : Fin M ↦ p.val = 0).card +
      (Finset.univ.filter fun p : Fin M ↦ p.val ≠ 0).card = M := by
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter fun p : Fin M ↦ p.val = 0) ∪
          (Finset.univ.filter fun p : Fin M ↦ p.val ≠ 0) = Finset.univ := by
        ext p; by_cases hp : p.val = 0 <;> simp [hp]
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp2 hp1
  omega

private lemma card_fin_ne_zero_and_ne {M : ℕ} (hM : 2 ≤ M) {p : Fin M} (hp : p.val ≠ 0) :
    (Finset.univ.filter fun q : Fin M ↦ q.val ≠ 0 ∧ q ≠ p).card = M - 2 := by
  have hset : (Finset.univ.filter fun q : Fin M ↦ q.val ≠ 0 ∧ q ≠ p) =
      (Finset.univ.filter fun q : Fin M ↦ q.val ≠ 0).erase p := by
    ext q; simp [and_comm]
  rw [hset, Finset.card_erase_of_mem (by simp [hp]), card_fin_ne_zero (by omega)]
  omega

private lemma card_dart_fst_zero_and_lt {M N n : ℕ} (hM : 1 ≤ M) (hn : n ≤ N) (b : Bool) :
    (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      d.fst.1.val = 0 ∧ decide (d.fst.2.val < n) = b).card =
      (M - 1) * N * (if b then n else N - n) := by
  let S_part := Finset.univ.filter fun p : Fin M ↦ p.val ≠ 0
  let S_idx := Finset.univ.filter fun j : Fin N ↦ decide (j.val < n) = b
  refine (Finset.card_bij
    (t := (S_part ×ˢ (Finset.univ : Finset (Fin N))) ×ˢ S_idx)
    (fun d _ ↦ ((d.snd.1, d.snd.2), d.fst.2))
    (fun d hd ↦ ?_)
    (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    (fun x hx ↦ ?_)).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hne : d.snd.1.val ≠ 0 := by
      have hadj : d.fst.1 ≠ d.snd.1 := d.adj
      intro h0; exact hadj (Fin.ext (hd.1.trans h0.symm))
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by simp [S_part, hne], Finset.mem_univ _⟩,
      by simp [S_idx, hd.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 := congrArg (fun x ↦ x.1.2) h
    have h3 := congrArg (fun x ↦ x.2) h
    exact Dart.ext _ _ (Prod.ext (Prod.ext (Fin.ext (hd₁.1.trans hd₂.1.symm)) h3) (Prod.ext h1 h2))
  · rcases x with ⟨⟨q, j₂⟩, j₁⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      S_part, S_idx] at hx
    have hadj : (completeEquipartiteGraph M N).Adj (⟨0, by omega⟩, j₁) (q, j₂) := by
      change (⟨0, by omega⟩ : Fin M) ≠ q
      intro h0; exact hx.1 (congrArg Fin.val h0).symm
    refine ⟨⟨((⟨0, by omega⟩, j₁), (q, j₂)), hadj⟩, ?_, rfl⟩
    simp [hx.2]
  · rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_fin_ne_zero hM]
    cases b with
    | true => simp [S_idx, card_fin_lt' hn]
    | false =>
      have heq : S_idx = Finset.univ.filter fun j : Fin N ↦ ¬(j.val < n) := by
        ext j; simp [S_idx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heq, card_fin_ge' hn]

private lemma card_dart_cc {M N : ℕ} (hM : 2 ≤ M) :
    (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      d.fst.1.val ≠ 0 ∧ d.snd.1.val ≠ 0).card = (M - 1) * (M - 2) * N * N := by
  let S_part := Finset.univ.filter fun p : Fin M ↦ p.val ≠ 0
  let P_pair := (S_part ×ˢ S_part).filter fun pq : Fin M × Fin M ↦ pq.1 ≠ pq.2
  refine (Finset.card_bij
    (t := P_pair ×ˢ (Finset.univ : Finset (Fin N × Fin N)))
    (fun d _ ↦ ((d.fst.1, d.snd.1), (d.fst.2, d.snd.2)))
    (fun d hd ↦ ?_)
    (fun d₁ _ d₂ _ h ↦ ?_)
    (fun x hx ↦ ?_)).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hadj : d.fst.1 ≠ d.snd.1 := d.adj
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simp [S_part, hd.1], by simp [S_part, hd.2]⟩, hadj⟩,
      Finset.mem_univ _⟩
  · have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 := congrArg (fun x ↦ x.1.2) h
    have h3 := congrArg (fun x ↦ x.2.1) h
    have h4 := congrArg (fun x ↦ x.2.2) h
    exact Dart.ext _ _ (Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4))
  · rcases x with ⟨⟨p, q⟩, ⟨j₁, j₂⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      P_pair, S_part] at hx
    have hadj : (completeEquipartiteGraph M N).Adj (p, j₁) (q, j₂) := hx.2
    refine ⟨⟨((p, j₁), (q, j₂)), hadj⟩, ?_, rfl⟩
    simp [hx.1.1, hx.1.2]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hP : P_pair.card = (M - 1) * (M - 2) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := P_pair) (t := S_part) (f := Prod.fst)
        (fun x hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)
      rw [hfib]
      have hconst : ∀ p ∈ S_part, (P_pair.filter fun x ↦ x.1 = p).card = M - 2 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_part] at hp
        refine (Finset.card_bij
          (t := Finset.univ.filter fun q : Fin M ↦ q.val ≠ 0 ∧ q ≠ p)
          (fun x _ ↦ x.2)
          (fun x hx ↦ ?_)
          (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
          (fun q hq ↦ ?_)).trans (card_fin_ne_zero_and_ne hM hp)
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            P_pair, S_part] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.1.2, by
            rw [← hx.2]; exact Ne.symm hx.1.2⟩
        · simp only [Finset.mem_filter] at hx₁ hx₂
          exact Prod.ext (hx₁.2.trans hx₂.2.symm) h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨(p, q), by simp [P_pair, S_part, hp, hq.1, Ne.symm hq.2], rfl⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_fin_ne_zero (by omega), smul_eq_mul]
    rw [hP]; ring

private lemma case2Type_symm (M N n : ℕ) (d : (completeEquipartiteGraph M N).Dart) :
    case2Type M N n d.symm =
      match case2Type M N n d with
      | 0 => 1
      | 1 => 0
      | 2 => 3
      | 3 => 2
      | 4 => 4 := by
  have hadj : d.fst.1 ≠ d.snd.1 := d.adj
  unfold case2Type
  by_cases h1 : d.fst.1.val = 0
  · have h2 : d.snd.1.val ≠ 0 := fun h ↦ hadj (Fin.ext (h1.trans h.symm))
    by_cases h3 : d.fst.2.val < n <;> simp [h1, h2, h3]
  · by_cases h2 : d.snd.1.val = 0
    · by_cases h3 : d.snd.2.val < n <;> simp [h1, h2, h3]
    · simp [h1, h2]

theorem card_case2Type {M N n : ℕ} (hM : 2 ≤ M) (hn : n ≤ N) (k : Fin 5) :
    (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = k).card = case2Count M N n k := by
  have hsymm_card : ∀ a b : Fin 5,
      (∀ d : (completeEquipartiteGraph M N).Dart, case2Type M N n d = a ↔
        case2Type M N n d.symm = b) →
      (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
        case2Type M N n d = a).card =
      (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
        case2Type M N n d = b).card := by
    intro a b hiff
    exact Finset.card_bij (fun d _ ↦ d.symm)
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact (hiff d).mp hd)
      (fun d₁ _ d₂ _ h ↦ by simpa using congrArg Dart.symm h)
      (fun d hd ↦ ⟨d.symm, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact (hiff d.symm).mpr (by simpa using hd), by simp⟩)
  have h1 : (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = 1).card = (M - 1) * N * n := by
    have h := card_dart_fst_zero_and_lt (M := M) (by omega) hn true
    simp only [↓reduceIte] at h
    rw [← h]; congr 1; ext d; unfold case2Type
    by_cases ha : d.fst.1.val = 0 <;> by_cases hb : d.fst.2.val < n <;>
      by_cases hc : d.snd.1.val = 0 <;> by_cases hd : d.snd.2.val < n <;> simp [ha, hb, hc, hd]
  have h2 : (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = 2).card = (M - 1) * N * (N - n) := by
    have h := card_dart_fst_zero_and_lt (M := M) (by omega) hn false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← h]; congr 1; ext d; unfold case2Type
    by_cases ha : d.fst.1.val = 0
    · by_cases hb : d.fst.2.val < n <;> simp [ha, hb]; omega
    · by_cases hc : d.snd.1.val = 0
      · by_cases hd : d.snd.2.val < n <;> simp [ha, hc, hd]
      · simp [ha, hc]
  fin_cases k
  · change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = 0).card = (M - 1) * N * n
    rw [← h1]
    exact hsymm_card 0 1 fun d ↦ by
      have hs := case2Type_symm M N n d
      generalize case2Type M N n d = x at hs ⊢
      fin_cases x <;> simp [hs]
  · exact h1
  · exact h2
  · change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = 3).card = (M - 1) * N * (N - n)
    rw [← h2]
    exact hsymm_card 3 2 fun d ↦ by
      have hs := case2Type_symm M N n d
      generalize case2Type M N n d = x at hs ⊢
      fin_cases x <;> simp [hs]
  · change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case2Type M N n d = 4).card = (M - 1) * (M - 2) * N * N
    rw [← card_dart_cc (N := N) hM]; congr 1; ext d; unfold case2Type
    by_cases ha : d.fst.1.val = 0 <;> by_cases hb : d.fst.2.val < n <;>
      by_cases hc : d.snd.1.val = 0 <;> by_cases hd : d.snd.2.val < n <;> simp [ha, hb, hc, hd]

/-- The five normalized invariant-subspace basis vectors `|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩`
(`main.tex:312-322`). -/
noncomputable def case2Basis (M N n : ℕ) (k : Fin 5) :
    EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart :=
  WithLp.toLp 2 fun d ↦
    if case2Type M N n d = k then (((Real.sqrt (case2Count M N n k) : ℝ) : ℂ))⁻¹ else 0

@[simp]
theorem case2Basis_apply (M N n : ℕ) (k : Fin 5) (d : (completeEquipartiteGraph M N).Dart) :
    (case2Basis M N n k).ofLp d =
      if case2Type M N n d = k then (((Real.sqrt (case2Count M N n k) : ℝ) : ℂ))⁻¹ else 0 := by
  unfold case2Basis; rfl

/-- Isometric embedding of a 5-dimensional state vector into
`EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart` in `{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}`. -/
noncomputable def case2Embed (M N n : ℕ) (v : Fin 5 → ℂ) :
    EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart :=
  WithLp.toLp 2 fun d ↦
    v (case2Type M N n d) / ((Real.sqrt (case2Count M N n (case2Type M N n d)) : ℝ) : ℂ)

@[simp]
theorem case2Embed_apply (M N n : ℕ) (v : Fin 5 → ℂ) (d : (completeEquipartiteGraph M N).Dart) :
    (case2Embed M N n v).ofLp d =
      v (case2Type M N n d) / ((Real.sqrt (case2Count M N n (case2Type M N n d)) : ℝ) : ℂ) := by
  unfold case2Embed; rfl

theorem case2Embed_basis (M N n : ℕ) (k : Fin 5) :
    case2Embed M N n (Pi.single k 1) = case2Basis M N n k := by
  ext d
  rw [case2Embed_apply, case2Basis_apply]
  by_cases h : case2Type M N n d = k
  · rw [h, ite_eq_left rfl, Pi.single_eq_same, one_div]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, zero_div]

theorem case2Embed_eq_sum_basis (M N n : ℕ) (v : Fin 5 → ℂ) :
    case2Embed M N n v = ∑ k : Fin 5, v k • case2Basis M N n k := by
  ext d
  rw [case2Embed_apply]
  change v (case2Type M N n d) / _ = ∑ k : Fin 5, v k * (case2Basis M N n k).ofLp d
  rw [Finset.sum_eq_single (case2Type M N n d)]
  · rw [case2Basis_apply, ite_eq_left rfl, div_eq_mul_inv]
  · intro j _ hjk
    rw [case2Basis_apply, ite_eq_right (Ne.symm hjk), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inner_case2Basis {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (j k : Fin 5) :
    @inner ℂ _ _ (case2Basis M N n j) (case2Basis M N n k) = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    have hfilt :
        (∑ d : (completeEquipartiteGraph M N).Dart,
          @inner ℂ _ _ ((case2Basis M N n j).ofLp d) ((case2Basis M N n j).ofLp d)) =
        ∑ _d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = j),
          ((case2Count M N n j : ℂ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : case2Type M N n d = j
      · rw [ite_eq_left hd, case2Basis_apply, ite_eq_left hd, RCLike.inner_apply]
        simp only [map_inv₀, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        push_cast; rfl
      · rw [ite_eq_right hd, case2Basis_apply, ite_eq_right hd, inner_zero_right]
    rw [hfilt, Finset.sum_const, card_case2Type (by omega) hnN.le j, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (case2Count_pos hM hn hnN j).ne')
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [RCLike.inner_apply]
    by_cases h1 : case2Type M N n d = k
    · have h2 : case2Type M N n d ≠ j := h1 ▸ Ne.symm hjk
      rw [case2Basis_apply, case2Basis_apply, ite_eq_left h1, ite_eq_right h2, map_zero, mul_zero]
    · rw [case2Basis_apply, ite_eq_right h1, zero_mul]

theorem inner_case2Basis_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (k : Fin 5) (v : Fin 5 → ℂ) :
    @inner ℂ _ _ (case2Basis M N n k) (case2Embed M N n v) = v k := by
  rw [case2Embed_eq_sum_basis, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, inner_case2Basis hM hn hnN k k, ite_eq_left rfl, mul_one]
  · intro j _ hjk
    rw [inner_smul_right, inner_case2Basis hM hn hnN k j, ite_eq_right hjk.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_sq_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (v : Fin 5 → ℂ) :
    ‖case2Embed M N n v‖ ^ 2 = ∑ k : Fin 5, ‖v k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpart :
      (∑ d : (completeEquipartiteGraph M N).Dart, ‖(case2Embed M N n v).ofLp d‖ ^ 2) =
      ∑ k : Fin 5, ∑ d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
        ‖(case2Embed M N n v).ofLp d‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := case2Type M N n) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      (∑ d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
        ‖(case2Embed M N n v).ofLp d‖ ^ 2) =
      ∑ _d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
        ‖v k‖ ^ 2 / (case2Count M N n k : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [case2Embed_apply, hd, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hinner, Finset.sum_const, card_case2Type (by omega) hnN.le k, nsmul_eq_mul]
  have hpos : (case2Count M N n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (case2Count_pos hM hn hnN k).ne'
  field_simp [hpos]

theorem case2Embed_sub (M N n : ℕ) (u v : Fin 5 → ℂ) :
    case2Embed M N n (u - v) = case2Embed M N n u - case2Embed M N n v := by
  ext d; simp [sub_div]

/-- Exact 5D coordinate vector of the uniform superposition initial state `|ψ₀⟩`. -/
noncomputable def case2UniformVec (M N n : ℕ) : Fin 5 → ℂ :=
  ![((Real.sqrt ((n : ℝ) / ((M : ℝ) * (N : ℝ))) : ℝ) : ℂ),
    ((Real.sqrt ((n : ℝ) / ((M : ℝ) * (N : ℝ))) : ℝ) : ℂ),
    ((Real.sqrt (((N - n : ℕ) : ℝ) / ((M : ℝ) * (N : ℝ))) : ℝ) : ℂ),
    ((Real.sqrt (((N - n : ℕ) : ℝ) / ((M : ℝ) * (N : ℝ))) : ℝ) : ℂ),
    ((Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ)]

theorem uniformInitialState_eq_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    uniformInitialState (completeEquipartiteGraph M N) =
      case2Embed M N n (case2UniformVec M N n) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM2pos : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  ext d
  rw [uniformInitialState_apply, case2Embed_apply, card_dart_completeEquipartiteGraph]
  have hquot : ∀ a : ℕ, 0 < a →
      (((Real.sqrt ((M * (M - 1) * N ^ 2 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ =
        ((Real.sqrt ((a : ℝ) / ((M : ℝ) * (N : ℝ))) : ℝ) : ℂ) /
          ((Real.sqrt (((M - 1) * N * a : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro a ha
    have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hreal : (Real.sqrt ((M * (M - 1) * N ^ 2 : ℕ) : ℝ))⁻¹ =
        Real.sqrt ((a : ℝ) / ((M : ℝ) * (N : ℝ))) / Real.sqrt (((M - 1) * N * a : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < Real.sqrt ((a : ℝ) / ((M : ℝ) * (N : ℝ))) :=
        Real.sqrt_pos.mpr (div_pos hapos (mul_pos hMpos hNpos))
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff h1.ne', ← Real.sqrt_mul (by positivity)]
      congr 1; push_cast; field_simp [hMpos.ne', hNpos.ne', hapos.ne']
    rw [← Complex.ofReal_inv, hreal, Complex.ofReal_div]
  have hquot4 :
      (((Real.sqrt ((M * (M - 1) * N ^ 2 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ =
        ((Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) /
          ((Real.sqrt (((M - 1) * (M - 2) * N * N : ℕ) : ℝ) : ℝ) : ℂ) := by
    have hreal : (Real.sqrt ((M * (M - 1) * N ^ 2 : ℕ) : ℝ))⁻¹ =
        Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) /
          Real.sqrt (((M - 1) * (M - 2) * N * N : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos hM2pos hMpos)
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff h1.ne', ← Real.sqrt_mul (by positivity)]
      congr 1; push_cast; field_simp [hMpos.ne', hM2pos.ne']
    rw [← Complex.ofReal_inv, hreal, Complex.ofReal_div]
  generalize case2Type M N n d = k
  fin_cases k
  · exact hquot n (by omega)
  · exact hquot n (by omega)
  · exact hquot (N - n) (by omega)
  · exact hquot (N - n) (by omega)
  · exact hquot4

theorem norm_sq_case2UniformVec_sub_cc {M N n : ℕ} (hM : 3 ≤ M) (hnN : n < N) :
    (∑ k : Fin 5, ‖(case2UniformVec M N n - (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2) ≤
      4 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM2_le : ((M - 2 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]; exact_mod_cast (by omega : M - 2 ≤ M)
  have hM2_eq : ((M - 2 : ℕ) : ℝ) / (M : ℝ) = 1 - 2 / (M : ℝ) := by
    have : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      have hcast : ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) := by exact_mod_cast (by omega : M - 2 + 2 = M)
      linarith
    rw [this, sub_div, div_self hMpos.ne']
  have hsqrt_ge : 1 - 2 / (M : ℝ) ≤ Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) := by
    rw [← hM2_eq]
    have h0 : 0 ≤ ((M - 2 : ℕ) : ℝ) / (M : ℝ) := by positivity
    calc ((M - 2 : ℕ) : ℝ) / (M : ℝ)
        = Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) * Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by
            calc Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hM2_le
              _ = 1 := Real.sqrt_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) := mul_one _
  have hsum : (∑ k : Fin 5, ‖(case2UniformVec M N n - (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2) =
      2 - 2 * Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) := by
    rw [Fin.sum_univ_five]
    simp only [Pi.sub_apply, case2UniformVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, sub_zero]
    have hnrm : ∀ x : ℝ, 0 ≤ x → ‖((Real.sqrt x : ℝ) : ℂ)‖ ^ 2 = x := fun x hx ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hx]
    have h4 : ‖((Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) - 1‖ ^ 2 =
        1 + ((M - 2 : ℕ) : ℝ) / (M : ℝ) - 2 * Real.sqrt (((M - 2 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ((M - 2 : ℕ) : ℝ) / (M : ℝ) by positivity)
      nlinarith
    rw [hnrm _ (by positivity), hnrm _ (by positivity), h4, hM2_eq]
    have hnw : (n : ℝ) + ((N - n : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hnN.le
    field_simp [hMpos.ne', hNpos.ne']
    linarith
  have h42 : (4 : ℝ) / (M : ℝ) = 2 * (2 / (M : ℝ)) := by ring
  rw [hsum]; linarith

theorem successProb_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (v : Fin 5 → ℂ) :
    successProb (completeEquipartiteGraph M N) (isMarkedCase2 M N n) (case2Embed M N n v) =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [successProb_eq_norm_sq_sub_unmarked, norm_sq_case2Embed hM hn hnN]
  have hpart :
      (∑ d : (completeEquipartiteGraph M N).Dart,
        if !(isMarkedCase2 M N n d.fst || isMarkedCase2 M N n d.snd) then
          ‖(case2Embed M N n v).ofLp d‖ ^ 2 else 0) =
      ∑ k : Fin 5, ∑ d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
        if !(isMarkedCase2 M N n d.fst || isMarkedCase2 M N n d.snd) then
          ‖(case2Embed M N n v).ofLp d‖ ^ 2 else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := case2Type M N n) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart, Fin.sum_univ_five, Fin.sum_univ_five]
  have hunm : ∀ d : (completeEquipartiteGraph M N).Dart,
      (!(isMarkedCase2 M N n d.fst || isMarkedCase2 M N n d.snd)) =
        decide (case2Type M N n d = 2 ∨ case2Type M N n d = 3 ∨ case2Type M N n d = 4) := by
    intro d
    rw [isMarkedCase2_apply, isMarkedCase2_apply]
    have hadj : d.fst.1 ≠ d.snd.1 := d.adj
    unfold case2Type
    by_cases h1 : d.fst.1.val = 0
    · have h2 : d.snd.1.val ≠ 0 := fun h ↦ hadj (Fin.ext (h1.trans h.symm))
      by_cases h3 : d.fst.2.val < n <;> simp [h1, h2, h3]
    · by_cases h2 : d.snd.1.val = 0
      · by_cases h3 : d.snd.2.val < n <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hterm : ∀ k : Fin 5,
      (∑ d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
        if !(isMarkedCase2 M N n d.fst || isMarkedCase2 M N n d.snd) then
          ‖(case2Embed M N n v).ofLp d‖ ^ 2 else 0) =
      if k = 2 ∨ k = 3 ∨ k = 4 then ‖v k‖ ^ 2 else 0 := by
    intro k
    by_cases hk : k = 2 ∨ k = 3 ∨ k = 4
    · rw [ite_eq_left hk]
      have hinner :
          (∑ d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
            if !(isMarkedCase2 M N n d.fst || isMarkedCase2 M N n d.snd) then
              ‖(case2Embed M N n v).ofLp d‖ ^ 2 else 0) =
          ∑ _d ∈ Finset.univ.filter (fun d ↦ case2Type M N n d = k),
            ‖v k‖ ^ 2 / (case2Count M N n k : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [hunm, hd, decide_eq_true hk, ite_eq_left rfl, case2Embed_apply, hd, norm_div, div_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hinner, Finset.sum_const, card_case2Type (by omega) hnN.le k, nsmul_eq_mul]
      have hpos : (case2Count M N n k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (case2Count_pos hM hn hnN k).ne'
      field_simp [hpos]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [hunm, hd, decide_eq_false hk]; simp
  simp only [hterm]
  norm_num

end Case2Basis

section Case2ReducedOperators

/-- Coin weight `w_a = √(n / ((M - 1) N))` for Case 2. -/
noncomputable def case2Wa (M N n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)))

/-- Coin weight `w_b = √((N - n) / ((M - 1) N))` for Case 2. -/
noncomputable def case2Wb (M N n : ℕ) : ℝ :=
  Real.sqrt (((N - n : ℕ) : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)))

/-- Coin weight `w_c = √((M - 2) / (M - 1))` for Case 2. -/
noncomputable def case2Wc (M : ℕ) : ℝ :=
  Real.sqrt (((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ))

theorem case2Wa_sq (M N n : ℕ) :
    case2Wa M N n ^ 2 = (n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)) :=
  Real.sq_sqrt (by positivity)

theorem case2Wb_sq (M N n : ℕ) :
    case2Wb M N n ^ 2 = ((N - n : ℕ) : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)) :=
  Real.sq_sqrt (by positivity)

theorem case2Wc_sq (M : ℕ) :
    case2Wc M ^ 2 = ((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem case2Wa_nonneg (M N n : ℕ) : 0 ≤ case2Wa M N n :=
  Real.sqrt_nonneg _

theorem case2Wb_nonneg (M N n : ℕ) : 0 ≤ case2Wb M N n :=
  Real.sqrt_nonneg _

theorem case2Wc_nonneg (M : ℕ) : 0 ≤ case2Wc M :=
  Real.sqrt_nonneg _

theorem case2W_sq_sum {M N n : ℕ} (hM : 3 ≤ M) (hnN : n ≤ N) (hN : 1 ≤ N) :
    case2Wa M N n ^ 2 + case2Wb M N n ^ 2 + case2Wc M ^ 2 = 1 := by
  rw [case2Wa_sq, case2Wb_sq, case2Wc_sq]
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnw : (n : ℝ) + ((N - n : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hnN
  have hM2 : ((M - 2 : ℕ) : ℝ) + 1 = ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M - 2 + 1 = M - 1)
  field_simp [hM1, hN0]
  nlinarith

/-- Reduced `5 × 5` shift operator `S` in `{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}` (`main.tex:331-338`). -/
def case2Shift : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 1, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 0, 1]

/-- Reduced `5 × 5` parameterized query oracle `Q(β)` in `{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}`. -/
noncomputable def case2Query (β : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * (β : ℂ)), 1, 1, 1]

/-- Reduced `5 × 5` parameterized coin operator `C(α)` in `{|ca⟩, |ac⟩, |bc⟩, |cb⟩, |cc⟩}`
(`main.tex:352-360` at `α = π`). -/
noncomputable def case2Coin (M N n : ℕ) (α : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let κ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  let wa : ℂ := (case2Wa M N n : ℂ)
  let wb : ℂ := (case2Wb M N n : ℂ)
  let wc : ℂ := (case2Wc M : ℂ)
  let eα : ℂ := -Complex.exp (-Complex.I * (α : ℂ))
  !![κ * wa * wa - 1, 0, 0, κ * wa * wb, κ * wa * wc;
     0, eα, 0, 0, 0;
     0, 0, eα, 0, 0;
     κ * wb * wa, 0, 0, κ * wb * wb - 1, κ * wb * wc;
     κ * wc * wa, 0, 0, κ * wc * wb, κ * wc * wc - 1]

/-- Reduced `5 × 5` parameterized search operator `U(α, β) = S C(α) Q(β)` (`main.tex:581-589`
with corrected `(1 - e^{-iα})` off-diagonal factors). -/
noncomputable def case2Search (M N n : ℕ) (α β : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  case2Shift * case2Coin M N n α * case2Query β

theorem case2Search_eq (M N n : ℕ) (α β : ℝ) :
    case2Search M N n α β = case2Shift * case2Coin M N n α * case2Query β := by
  unfold case2Search; rfl

/-- Clean action formula of `case2Search M N n α β` on any 5-vector `v`. -/
theorem case2Search_mulVec_eval (M N n : ℕ) (α β : ℝ) (v : Fin 5 → ℂ) :
    let κ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
    let eα : ℂ := -Complex.exp (-Complex.I * (α : ℂ))
    let eβ : ℂ := Complex.exp (Complex.I * (β : ℂ))
    let wa : ℂ := (case2Wa M N n : ℂ)
    let wb : ℂ := (case2Wb M N n : ℂ)
    let wc : ℂ := (case2Wc M : ℂ)
    let s : ℂ := wa * v 0 + wb * v 3 + wc * v 4
    (case2Search M N n α β *ᵥ v) 0 = eα * eβ * v 1 ∧
    (case2Search M N n α β *ᵥ v) 1 = κ * wa * s - v 0 ∧
    (case2Search M N n α β *ᵥ v) 2 = κ * wb * s - v 3 ∧
    (case2Search M N n α β *ᵥ v) 3 = eα * v 2 ∧
    (case2Search M N n α β *ᵥ v) 4 = κ * wc * s - v 4 := by
  dsimp only
  unfold case2Search
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [case2Shift, case2Coin, case2Query, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

theorem case2Search_pi_pi_mulVec_eval (M N n : ℕ) (v : Fin 5 → ℂ) :
    let wa : ℂ := (case2Wa M N n : ℂ)
    let wb : ℂ := (case2Wb M N n : ℂ)
    let wc : ℂ := (case2Wc M : ℂ)
    let s : ℂ := wa * v 0 + wb * v 3 + wc * v 4
    (case2Search M N n Real.pi Real.pi *ᵥ v) 0 = -v 1 ∧
    (case2Search M N n Real.pi Real.pi *ᵥ v) 1 = 2 * wa * s - v 0 ∧
    (case2Search M N n Real.pi Real.pi *ᵥ v) 2 = 2 * wb * s - v 3 ∧
    (case2Search M N n Real.pi Real.pi *ᵥ v) 3 = v 2 ∧
    (case2Search M N n Real.pi Real.pi *ᵥ v) 4 = 2 * wc * s - v 4 := by
  have hneg : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hpos : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_mulVec_eval M N n Real.pi Real.pi v
  dsimp only at h0 h1 h2 h3 h4 ⊢
  rw [hneg, hpos] at h0
  rw [hneg] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]; rw [h4]] <;> ring

theorem applyMatrix_shiftMatrix_case2Embed {M N n : ℕ} (v : Fin 5 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N) (shiftMatrix (completeEquipartiteGraph M N))
        (case2Embed M N n v) =
      case2Embed M N n (case2Shift *ᵥ v) := by
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case2Embed_apply]
  have hsum : (∑ x : (completeEquipartiteGraph M N).Dart,
      shiftMatrix (completeEquipartiteGraph M N) d x * (case2Embed M N n v).ofLp x) =
      (case2Embed M N n v).ofLp d.symm := by
    rw [Finset.sum_eq_single d.symm]
    · simp
    · intro x _ hx
      have hne : d ≠ x.symm := fun h ↦ hx (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, case2Embed_apply, case2Type_symm]
  generalize case2Type M N n d = k
  fin_cases k <;>
    simp [case2Shift, case2Count, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

theorem applyMatrix_queryMatrix_case2Embed {M N n : ℕ} (β : ℝ) (v : Fin 5 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N)
        (queryMatrix (completeEquipartiteGraph M N) (isMarkedCase2 M N n) β)
        (case2Embed M N n v) =
      case2Embed M N n (case2Query β *ᵥ v) := by
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case2Embed_apply]
  have hsum : (∑ x : (completeEquipartiteGraph M N).Dart,
      queryMatrix (completeEquipartiteGraph M N) (isMarkedCase2 M N n) β d x *
        (case2Embed M N n v).ofLp x) =
      (if isMarkedCase2 M N n d.fst then Complex.exp (Complex.I * (β : ℂ)) else 1) *
        (case2Embed M N n v).ofLp d := by
    rw [Finset.sum_eq_single d]
    · rw [queryMatrix_apply, ite_eq_left rfl]
    · intro x _ hx
      rw [queryMatrix_apply, ite_eq_right (Ne.symm hx), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, case2Embed_apply, isMarkedCase2_apply]
  have hq : ∀ k : Fin 5, (case2Query β *ᵥ v) k =
      (if k = 1 then Complex.exp (Complex.I * (β : ℂ)) else 1) * v k := fun k ↦ by
    fin_cases k <;> simp [case2Query, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  rw [hq]
  have hiff : (decide (d.fst.1.val = 0 ∧ d.fst.2.val < n) = true) ↔ case2Type M N n d = 1 := by
    unfold case2Type
    by_cases h1 : d.fst.1.val = 0 <;> by_cases h2 : d.fst.2.val < n <;>
      by_cases h3 : d.snd.1.val = 0 <;> by_cases h4 : d.snd.2.val < n <;> simp [h1, h2, h3, h4]
  by_cases h : case2Type M N n d = 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_div_assoc]
  · rw [ite_eq_right (fun hm ↦ h (hiff.mp hm)), ite_eq_right h, one_mul, one_mul]

private lemma card_dart_fst_and_type {M N n : ℕ} (hM : 3 ≤ M) (hn : n ≤ N)
    (u : Fin M × Fin N) (hu : u.1.val ≠ 0) (k : Fin 5) :
    (Finset.univ.filter fun x : (completeEquipartiteGraph M N).Dart ↦
      x.fst = u ∧ case2Type M N n x = k).card =
      match k with
      | 0 => n
      | 1 => 0
      | 2 => 0
      | 3 => N - n
      | 4 => (M - 2) * N := by
  have h12 : ∀ (k' : Fin 5), (k' = 1 ∨ k' = 2) →
      (Finset.univ.filter fun x : (completeEquipartiteGraph M N).Dart ↦
        x.fst = u ∧ case2Type M N n x = k').card = 0 := by
    intro k' hk'
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hxu : x.fst.1.val ≠ 0 := hx.1 ▸ hu
    unfold case2Type at hx
    rcases hk' with rfl | rfl <;>
      (by_cases h2 : x.snd.1.val = 0 <;> by_cases h3 : x.snd.2.val < n <;>
        simp [hxu, h2, h3] at hx)
  fin_cases k
  · refine (Finset.card_bij
      (t := Finset.univ.filter fun j : Fin N ↦ j.val < n)
      (fun x _ ↦ x.snd.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun j hj ↦ ?_)).trans (card_fin_lt' hn)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxu : x.fst.1.val ≠ 0 := hx.1 ▸ hu
      unfold case2Type at hx
      by_cases h2 : x.snd.1.val = 0 <;> by_cases h3 : x.snd.2.val < n <;>
        simp [hxu, h2, h3] at hx ⊢
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hxu1 : x₁.fst.1.val ≠ 0 := hx₁.1 ▸ hu
      have hxu2 : x₂.fst.1.val ≠ 0 := hx₂.1 ▸ hu
      have hs1 : x₁.snd.1.val = 0 := by
        unfold case2Type at hx₁; by_cases h2 : x₁.snd.1.val = 0
        · exact h2
        · simp [hxu1, h2] at hx₁
      have hs2 : x₂.snd.1.val = 0 := by
        unfold case2Type at hx₂; by_cases h2 : x₂.snd.1.val = 0
        · exact h2
        · simp [hxu2, h2] at hx₂
      exact Dart.ext _ _ (Prod.ext (hx₁.1.trans hx₂.1.symm)
        (Prod.ext (Fin.ext (hs1.trans hs2.symm)) h))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hadj : (completeEquipartiteGraph M N).Adj u (⟨0, by omega⟩, j) := by
        change u.1 ≠ ⟨0, by omega⟩; intro h0; exact hu (congrArg Fin.val h0)
      refine ⟨⟨(u, (⟨0, by omega⟩, j)), hadj⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold case2Type; simp [hu, hj]
  · exact h12 1 (Or.inl rfl)
  · exact h12 2 (Or.inr rfl)
  · refine (Finset.card_bij
      (t := Finset.univ.filter fun j : Fin N ↦ ¬(j.val < n))
      (fun x _ ↦ x.snd.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun j hj ↦ ?_)).trans (card_fin_ge' hn)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxu : x.fst.1.val ≠ 0 := hx.1 ▸ hu
      unfold case2Type at hx
      by_cases h2 : x.snd.1.val = 0 <;> by_cases h3 : x.snd.2.val < n <;>
        simp [hxu, h2, h3] at hx ⊢
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hxu1 : x₁.fst.1.val ≠ 0 := hx₁.1 ▸ hu
      have hxu2 : x₂.fst.1.val ≠ 0 := hx₂.1 ▸ hu
      have hs1 : x₁.snd.1.val = 0 := by
        unfold case2Type at hx₁; by_cases h2 : x₁.snd.1.val = 0
        · exact h2
        · simp [hxu1, h2] at hx₁
      have hs2 : x₂.snd.1.val = 0 := by
        unfold case2Type at hx₂; by_cases h2 : x₂.snd.1.val = 0
        · exact h2
        · simp [hxu2, h2] at hx₂
      exact Dart.ext _ _ (Prod.ext (hx₁.1.trans hx₂.1.symm)
        (Prod.ext (Fin.ext (hs1.trans hs2.symm)) h))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hadj : (completeEquipartiteGraph M N).Adj u (⟨0, by omega⟩, j) := by
        change u.1 ≠ ⟨0, by omega⟩; intro h0; exact hu (congrArg Fin.val h0)
      refine ⟨⟨(u, (⟨0, by omega⟩, j)), hadj⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold case2Type; simp [hu, hj]
  · let S := Finset.univ.filter fun q : Fin M ↦ q.val ≠ 0 ∧ q ≠ u.1
    refine (Finset.card_bij
      (t := S ×ˢ (Finset.univ : Finset (Fin N)))
      (fun x _ ↦ x.snd)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun y hy ↦ ?_)).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxu : x.fst.1.val ≠ 0 := hx.1 ▸ hu
      have hs0 : x.snd.1.val ≠ 0 := by
        unfold case2Type at hx; intro h0
        by_cases h3 : x.snd.2.val < n <;> simp [hxu, h0, h3] at hx
      have hne : x.snd.1 ≠ u.1 := by
        have hadj : x.fst.1 ≠ x.snd.1 := x.adj
        rw [hx.1] at hadj; exact Ne.symm hadj
      exact Finset.mem_product.mpr ⟨by simp [S, hs0, hne], Finset.mem_univ _⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact Dart.ext _ _ (Prod.ext (hx₁.1.trans hx₂.1.symm) h)
    · rcases y with ⟨q, j⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        S] at hy
      have hadj : (completeEquipartiteGraph M N).Adj u (q, j) := Ne.symm hy.2
      refine ⟨⟨(u, (q, j)), hadj⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold case2Type; simp [hu, hy.1]
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
        card_fin_ne_zero_and_ne (by omega) hu]

theorem applyMatrix_coinMatrix_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α : ℝ) (v : Fin 5 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N) (coinMatrix (completeEquipartiteGraph M N) α)
        (case2Embed M N n v) =
      case2Embed M N n (case2Coin M N n α *ᵥ v) := by
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM2pos : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hwpos : (0 : ℝ) < (N - n : ℕ) := Nat.cast_pos.mpr (by omega)
  set κ : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  set wa : ℂ := (case2Wa M N n : ℂ)
  set wb : ℂ := (case2Wb M N n : ℂ)
  set wc : ℂ := (case2Wc M : ℂ)
  set s : ℂ := wa * v 0 + wb * v 3 + wc * v 4
  have hcoin_eval :
      (case2Coin M N n α *ᵥ v) 0 = κ * wa * s - v 0 ∧
      (case2Coin M N n α *ᵥ v) 1 = -Complex.exp (-Complex.I * (α : ℂ)) * v 1 ∧
      (case2Coin M N n α *ᵥ v) 2 = -Complex.exp (-Complex.I * (α : ℂ)) * v 2 ∧
      (case2Coin M N n α *ᵥ v) 3 = κ * wb * s - v 3 ∧
      (case2Coin M N n α *ᵥ v) 4 = κ * wc * s - v 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [case2Coin, κ, wa, wb, wc, s, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      ring
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hcoin_eval
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case2Embed_apply]
  have hdeg : (completeEquipartiteGraph M N).degree d.fst = (M - 1) * N :=
    SimpleGraph.degree_completeEquipartiteGraph d.fst
  have hsum_base :
      (∑ x : (completeEquipartiteGraph M N).Dart,
        coinMatrix (completeEquipartiteGraph M N) α d x * (case2Embed M N n v).ofLp x) =
      κ * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst),
          (case2Embed M N n v).ofLp x) - (case2Embed M N n v).ofLp d := by
    have hrew :
        (∑ x : (completeEquipartiteGraph M N).Dart,
          coinMatrix (completeEquipartiteGraph M N) α d x * (case2Embed M N n v).ofLp x) =
        (∑ x : (completeEquipartiteGraph M N).Dart,
          if d.fst = x.fst then κ * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
            (case2Embed M N n v).ofLp x else 0) -
        (∑ x : (completeEquipartiteGraph M N).Dart,
          if d = x then (case2Embed M N n v).ofLp x else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [coinMatrix_apply, hdeg]
      dsimp only [κ]
      by_cases h1 : d.fst = x.fst <;> by_cases h2 : d = x <;> simp [h1, h2, sub_mul, mul_assoc]
    rw [hrew, Finset.sum_ite_eq Finset.univ d, ite_eq_left (Finset.mem_univ d)]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [eq_comm]
  rw [hsum_base]
  by_cases hd0 : d.fst.1.val = 0
  · have hsame : ∀ x ∈ Finset.univ.filter
        (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst),
        (case2Embed M N n v).ofLp x = (case2Embed M N n v).ofLp d := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have htype : case2Type M N n x = case2Type M N n d := by
        unfold case2Type; simp [hx, hd0]
      rw [case2Embed_apply, case2Embed_apply, htype]
    have hcard_fst : (Finset.univ.filter
        (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst)).card = (M - 1) * N := by
      rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_bij (fun x _ ↦ x.snd)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [SimpleGraph.mem_neighborFinset, ← hx]; exact x.adj)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          exact Dart.ext _ _ (Prod.ext (hx₁.trans hx₂.symm) h))
        (fun y hy ↦ ⟨⟨(d.fst, y),
          (SimpleGraph.mem_neighborFinset (completeEquipartiteGraph M N) d.fst y).mp hy⟩,
          by simp, rfl⟩)
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, hcard_fst, nsmul_eq_mul]
    have hdeg_ne : (((M - 1) * N : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
    have hsimp : κ * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        ((((M - 1) * N : ℕ) : ℂ) * (case2Embed M N n v).ofLp d) - (case2Embed M N n v).ofLp d =
        (-Complex.exp (-Complex.I * (α : ℂ))) * (case2Embed M N n v).ofLp d := by
      dsimp only [κ]; field_simp [hdeg_ne]; ring
    rw [hsimp, case2Embed_apply, ← mul_div_assoc]
    by_cases hlt : d.fst.2.val < n
    · have ht : case2Type M N n d = 1 := by unfold case2Type; simp [hd0, hlt]
      rw [ht, hc1]
    · have ht : case2Type M N n d = 2 := by unfold case2Type; simp [hd0, hlt]
      rw [ht, hc2]
  · have hfib :
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst),
          (case2Embed M N n v).ofLp x) =
        ∑ k : Fin 5, ∑ x ∈ (Finset.univ.filter
            (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst)).filter
            (fun x ↦ case2Type M N n x = k), (case2Embed M N n v).ofLp x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := case2Type M N n) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ k : Fin 5,
        (∑ x ∈ (Finset.univ.filter
            (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst)).filter
            (fun x ↦ case2Type M N n x = k), (case2Embed M N n v).ofLp x) =
        ((match k with | 0 => n | 1 => 0 | 2 => 0 | 3 => N - n | 4 => (M - 2) * N : ℕ) : ℂ) *
          (v k / ((Real.sqrt (case2Count M N n k) : ℝ) : ℂ)) := by
      intro k
      have hconst : ∀ x ∈ (Finset.univ.filter
            (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst)).filter
            (fun x ↦ case2Type M N n x = k),
            (case2Embed M N n v).ofLp x = v k / ((Real.sqrt (case2Count M N n k) : ℝ) : ℂ) := by
        intro x hx; simp only [Finset.mem_filter] at hx; rw [case2Embed_apply, hx.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hfilt_eq : ((Finset.univ.filter
            (fun x : (completeEquipartiteGraph M N).Dart ↦ x.fst = d.fst)).filter
            (fun x ↦ case2Type M N n x = k)) =
          Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
            x.fst = d.fst ∧ case2Type M N n x = k) := by
        ext x; simp
      rw [hfilt_eq, card_dart_fst_and_type hM hnN.le d.fst hd0 k]
    rw [hfib, Fin.sum_univ_five]
    simp only [hterm, Nat.cast_zero, zero_mul, add_zero]
    have hcoeff0 : (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        ((n : ℂ) * (v 0 / ((Real.sqrt (case2Count M N n 0) : ℝ) : ℂ))) =
        wa * v 0 / (((M - 1) * N : ℕ) : ℂ) := by
      have hr : (n : ℝ) / Real.sqrt (((M - 1) * N * n : ℕ) : ℝ) = case2Wa M N n := by
        unfold case2Wa
        have h1 : Real.sqrt (((M - 1) * N * n : ℕ) : ℝ) =
            Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) * Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring
        have h2 : Real.sqrt ((n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ))) =
            Real.sqrt (n : ℝ) / Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) :=
          Real.sqrt_div (by positivity) _
        have hsMN : Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hM1pos hNpos)).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
        rw [h1, h2]; field_simp [hsMN, hsn]
        exact (Real.sq_sqrt hnpos.le).symm
      have hc : (n : ℂ) / ((Real.sqrt (case2Count M N n 0) : ℝ) : ℂ) = wa := by
        dsimp only [wa, case2Count]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, hr]
      calc (((M - 1) * N : ℕ) : ℂ)⁻¹ * ((n : ℂ) * (v 0 / ↑√↑(case2Count M N n 0)))
          = (((n : ℂ) / ↑√↑(case2Count M N n 0)) * v 0) / (((M - 1) * N : ℕ) : ℂ) := by ring
        _ = wa * v 0 / (((M - 1) * N : ℕ) : ℂ) := by rw [hc]
    have hcoeff3 : (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        (((N - n : ℕ) : ℂ) * (v 3 / ((Real.sqrt (case2Count M N n 3) : ℝ) : ℂ))) =
        wb * v 3 / (((M - 1) * N : ℕ) : ℂ) := by
      have hr : ((N - n : ℕ) : ℝ) / Real.sqrt (((M - 1) * N * (N - n) : ℕ) : ℝ) =
          case2Wb M N n := by
        unfold case2Wb
        have h1 : Real.sqrt (((M - 1) * N * (N - n) : ℕ) : ℝ) =
            Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) * Real.sqrt ((N - n : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring
        have h2 : Real.sqrt (((N - n : ℕ) : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ))) =
            Real.sqrt ((N - n : ℕ) : ℝ) / Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) :=
          Real.sqrt_div (by positivity) _
        have hsMN : Real.sqrt (((M - 1 : ℕ) : ℝ) * (N : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hM1pos hNpos)).ne'
        have hsw : Real.sqrt ((N - n : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
        rw [h1, h2]; field_simp [hsMN, hsw]
        exact (Real.sq_sqrt hwpos.le).symm
      have hc : ((N - n : ℕ) : ℂ) / ((Real.sqrt (case2Count M N n 3) : ℝ) : ℂ) = wb := by
        dsimp only [wb, case2Count]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, hr]
      calc (((M - 1) * N : ℕ) : ℂ)⁻¹ * (((N - n : ℕ) : ℂ) * (v 3 / ↑√↑(case2Count M N n 3)))
          = ((((N - n : ℕ) : ℂ) / ↑√↑(case2Count M N n 3)) * v 3) / (((M - 1) * N : ℕ) : ℂ) := by
              ring
        _ = wb * v 3 / (((M - 1) * N : ℕ) : ℂ) := by rw [hc]
    have hcoeff4 : (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        ((((M - 2) * N : ℕ) : ℂ) * (v 4 / ((Real.sqrt (case2Count M N n 4) : ℝ) : ℂ))) =
        wc * v 4 / (((M - 1) * N : ℕ) : ℂ) := by
      have hr : (((M - 2) * N : ℕ) : ℝ) / Real.sqrt (((M - 1) * (M - 2) * N * N : ℕ) : ℝ) =
          case2Wc M := by
        unfold case2Wc
        have h1 : Real.sqrt (((M - 1) * (M - 2) * N * N : ℕ) : ℝ) =
            Real.sqrt ((M - 1 : ℕ) : ℝ) * Real.sqrt ((M - 2 : ℕ) : ℝ) * (N : ℝ) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hNpos.le,
            ← Real.sqrt_mul (by positivity)]
          congr 1; push_cast; ring
        have h2 : Real.sqrt (((M - 2 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ)) =
            Real.sqrt ((M - 2 : ℕ) : ℝ) / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
          Real.sqrt_div (by positivity) _
        have hs1 : Real.sqrt ((M - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM1pos).ne'
        have hs2 : Real.sqrt ((M - 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM2pos).ne'
        rw [h1, h2]; push_cast; field_simp [hs1, hs2, hNpos.ne']
        exact (Real.sq_sqrt hM2pos.le).symm
      have hc : (((M - 2) * N : ℕ) : ℂ) / ((Real.sqrt (case2Count M N n 4) : ℝ) : ℂ) = wc := by
        dsimp only [wc, case2Count]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, hr]
      calc (((M - 1) * N : ℕ) : ℂ)⁻¹ *
            ((((M - 2) * N : ℕ) : ℂ) * (v 4 / ↑√↑(case2Count M N n 4)))
          = (((((M - 2) * N : ℕ) : ℂ) / ↑√↑(case2Count M N n 4)) * v 4) /
              (((M - 1) * N : ℕ) : ℂ) := by ring
        _ = wc * v 4 / (((M - 1) * N : ℕ) : ℂ) := by rw [hc]
    have htotal : κ * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        ((n : ℂ) * (v 0 / ↑√↑(case2Count M N n 0)) +
          ((N - n : ℕ) : ℂ) * (v 3 / ↑√↑(case2Count M N n 3)) +
          (((M - 2) * N : ℕ) : ℂ) * (v 4 / ↑√↑(case2Count M N n 4))) =
        κ * s / (((M - 1) * N : ℕ) : ℂ) := by
      have hdist :
          (((M - 1) * N : ℕ) : ℂ)⁻¹ *
            ((n : ℂ) * (v 0 / ↑√↑(case2Count M N n 0)) +
              ((N - n : ℕ) : ℂ) * (v 3 / ↑√↑(case2Count M N n 3)) +
              (((M - 2) * N : ℕ) : ℂ) * (v 4 / ↑√↑(case2Count M N n 4))) =
          s / (((M - 1) * N : ℕ) : ℂ) := by
        rw [mul_add, mul_add, hcoeff0, hcoeff3, hcoeff4]
        dsimp only [s]; ring
      rw [mul_assoc, hdist]; ring
    rw [htotal, case2Embed_apply]
    have hscale : ∀ (k : Fin 5) (wk : ℝ)
        (hrel : wk * (((M - 1) * N : ℕ) : ℝ) = Real.sqrt (case2Count M N n k))
        (hck : (case2Coin M N n α *ᵥ v) k = κ * (wk : ℂ) * s - v k),
        case2Type M N n d = k →
        κ * s / (((M - 1) * N : ℕ) : ℂ) -
          v (case2Type M N n d) / ((Real.sqrt (case2Count M N n (case2Type M N n d)) : ℝ) : ℂ) =
        (case2Coin M N n α *ᵥ v) (case2Type M N n d) /
          ((Real.sqrt (case2Count M N n (case2Type M N n d)) : ℝ) : ℂ) := by
      intro k wk hrel hck ht
      rw [ht, hck]
      have hrelc : (wk : ℂ) * (((M - 1) * N : ℕ) : ℂ) =
          ((Real.sqrt (case2Count M N n k) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hrel]
      have hMNc : (((M - 1) * N : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
      have hskc : ((Real.sqrt (case2Count M N n k) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (case2Count_pos hM hn hnN k))).ne'
      field_simp [hMNc, hskc]
      linear_combination -(κ * s) * hrelc
    by_cases hd1 : d.snd.1.val = 0
    · by_cases hd2 : d.snd.2.val < n
      · refine hscale 0 (case2Wa M N n) ?_ hc0 (by unfold case2Type; simp [hd0, hd1, hd2])
        unfold case2Wa case2Count
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (((M - 1) * N : ℕ) : ℝ) by positivity),
          ← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; field_simp [hM1pos.ne', hNpos.ne']
      · refine hscale 3 (case2Wb M N n) ?_ hc3 (by unfold case2Type; simp [hd0, hd1, hd2])
        unfold case2Wb case2Count
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (((M - 1) * N : ℕ) : ℝ) by positivity),
          ← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; field_simp [hM1pos.ne', hNpos.ne']
    · refine hscale 4 (case2Wc M) ?_ hc4 (by unfold case2Type; simp [hd0, hd1])
      unfold case2Wc case2Count
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (((M - 1) * N : ℕ) : ℝ) by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1; push_cast; field_simp [hM1pos.ne']

theorem applyMatrix_searchMatrix_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (v : Fin 5 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N)
        (searchMatrix (completeEquipartiteGraph M N) (isMarkedCase2 M N n) α β)
        (case2Embed M N n v) =
      case2Embed M N n (case2Search M N n α β *ᵥ v) := by
  rw [applyMatrix_searchMatrix,
    applyMatrix_queryMatrix_case2Embed,
    applyMatrix_coinMatrix_case2Embed hM hn hnN,
    applyMatrix_shiftMatrix_case2Embed]
  unfold case2Search
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem walkState_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (t : ℕ) (v : Fin 5 → ℂ) :
    walkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) t (case2Embed M N n v) =
      case2Embed M N n ((case2Search M N n Real.pi Real.pi) ^ t *ᵥ v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [walkState_succ, ih, ← searchMatrix_pi_pi,
      applyMatrix_searchMatrix_case2Embed hM hn hnN, pow_succ', ← Matrix.mulVec_mulVec]

/-- Reduced `5 × 5` paired step `U(α, β₂) U(α, β₁)`. -/
noncomputable def case2DoubleStep (M N n : ℕ) (α β₁ β₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  case2Search M N n α β₂ * case2Search M N n α β₁

theorem case2DoubleStep_eq (M N n : ℕ) (α β₁ β₂ : ℝ) :
    case2DoubleStep M N n α β₁ β₂ = case2Search M N n α β₂ * case2Search M N n α β₁ := by
  unfold case2DoubleStep; rfl

/-- Reduced `5 × 5` `2t`-step robust walk operator matching `robustWalkMatrix`. -/
noncomputable def case2RobustWalkMatrix (M N n : ℕ) :
    (t : ℕ) → (Fin t → ℝ) → (Fin (t + 1) → ℝ) → Matrix (Fin 5) (Fin 5) ℂ
  | 0, _, _ => 1
  | t + 1, α, β =>
      case2DoubleStep M N n (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      case2RobustWalkMatrix M N n t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc)

theorem case2RobustWalkMatrix_zero (M N n : ℕ) (α : Fin 0 → ℝ) (β : Fin 1 → ℝ) :
    case2RobustWalkMatrix M N n 0 α β = 1 := by
  unfold case2RobustWalkMatrix; rfl

theorem case2RobustWalkMatrix_succ (M N n t : ℕ) (α : Fin (t + 1) → ℝ) (β : Fin (t + 2) → ℝ) :
    case2RobustWalkMatrix M N n (t + 1) α β =
      case2DoubleStep M N n (α (Fin.last t))
        (β (Fin.castSucc (Fin.last t))) (β (Fin.last (t + 1))) *
      case2RobustWalkMatrix M N n t (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc) := by
  rfl

theorem robustWalkState_case2Embed {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (t : ℕ) (α : Fin t → ℝ) (β : Fin (t + 1) → ℝ) (v : Fin 5 → ℂ) :
    robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) t α β
        (case2Embed M N n v) =
      case2Embed M N n (case2RobustWalkMatrix M N n t α β *ᵥ v) := by
  induction t with
  | zero =>
    rw [robustWalkState_zero, case2RobustWalkMatrix_zero, Matrix.one_mulVec]
  | succ t ih =>
    rw [robustWalkState_succ, ih, applyMatrix_robustDoubleStepMatrix,
      applyMatrix_searchMatrix_case2Embed hM hn hnN,
      applyMatrix_searchMatrix_case2Embed hM hn hnN]
    rw [case2RobustWalkMatrix_succ, case2DoubleStep_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem inner_applyMatrix_of_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Matrix G.Dart G.Dart ℂ}
    (hA : A ∈ Matrix.unitaryGroup G.Dart ℂ) (φ ψ : EuclideanSpace ℂ G.Dart) :
    @inner ℂ _ _ (applyMatrix G A φ) (applyMatrix G A ψ) = @inner ℂ _ _ φ ψ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, applyMatrix_ofLp, Matrix.star_mulVec]
  have hU : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_comm]

theorem norm_sq_case2Search_mulVec {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (v : Fin 5 → ℂ) :
    (∑ k : Fin 5, ‖(case2Search M N n α β *ᵥ v) k‖ ^ 2) = ∑ k : Fin 5, ‖v k‖ ^ 2 := by
  rw [← norm_sq_case2Embed hM hn hnN, ← applyMatrix_searchMatrix_case2Embed hM hn hnN,
    norm_applyMatrix_of_mem_unitaryGroup _ (searchMatrix_mem_unitaryGroup _ _ α β),
    norm_sq_case2Embed hM hn hnN]

theorem norm_sq_case2Search_pow_mulVec {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (t : ℕ) (v : Fin 5 → ℂ) :
    (∑ k : Fin 5, ‖((case2Search M N n α β) ^ t *ᵥ v) k‖ ^ 2) = ∑ k : Fin 5, ‖v k‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, norm_sq_case2Search_mulVec hM hn hnN, ih]

end Case2ReducedOperators

end Papers.arxiv_2410_04924
