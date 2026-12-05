module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06924.Example7DimBasic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 7-Dimensional Nilpotent Lie Algebra $\mathfrak{g}_I(\alpha)$: Master Decomposition

This module formalizes the master block decomposition and closed-form dimension formula for
$\mathcal{D}(s, 1, 1)(\mathfrak{g}_I(\alpha))$ (`main.tex:570-647`) of Edison Alberto
Fernández-Culma, *Extended derivations of algebras* (`arXiv:2402.06924`), over any field $K$ of
characteristic $0$:

* **Parameterized endomorphism (`paramEnd`) and kernel subspaces (`w0Sub`, `w1Sub`, `w2Sub`)**:
  Explicit linear isomorphism `masterEquiv` between
  $\mathcal{D}(s, 1, 1)(\mathfrak{g}_I(\alpha))$ and $K^7 \times W_0(s) \times W_1(\alpha, s)
  \times W_2(\alpha, s)$.
* **Master dimension formula (`finrank_D_s_one_one_gI`)**: Closed-form dimension across all
  $\alpha, s \in K$.
-/

public section

namespace Papers.arxiv_2402_06924

section MasterDecomposition

variable {K : Type*} [Field K] [CharZero K]

private def diagChain (s d00 d66 : K) : Fin 5 → K
  | 0 => s * d66 - d00
  | 1 => s * (s * d66 - d00) - d00
  | 2 => s * (s * (s * d66 - d00) - d00) - d00
  | 3 => s * (s * (s * (s * d66 - d00) - d00) - d00) - d00
  | 4 => s * (s * (s * (s * (s * d66 - d00) - d00) - d00) - d00) - d00

private def paramEnd (α s : K) (f : Fin 7 → K) (d00 d66 d43 d54 d65 d20 d64 : K) :
    Module.End K (Fin 7 → K) where
  toFun x := ![
    d00 * x 0,
    (s * d43 - s * d54) * x 0 + diagChain s d00 d66 4 * x 1,
    d20 * x 0 + (s * s * d54) * x 1 + diagChain s d00 d66 3 * x 2,
    f 0 * x 0 + (d20 + s * s * (s * d64 - α * d20)) * x 1 + (s * d54) * x 2 +
      diagChain s d00 d66 2 * x 3,
    f 1 * x 0 + (f 0 + s * (α * f 0 + s * f 6)) * x 1 + (s * (s * d64 - α * d20)) * x 2 +
      d43 * x 3 + diagChain s d00 d66 1 * x 4,
    f 2 * x 0 + ((1 - α) * f 1 + s * f 5) * x 1 + (α * f 0 + s * f 6) * x 2 +
      (s * d64 - α * d20) * x 3 + d54 * x 4 + diagChain s d00 d66 0 * x 5,
    f 3 * x 0 + f 4 * x 1 + f 5 * x 2 + f 6 * x 3 + d64 * x 4 + d65 * x 5 + d66 * x 6]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

omit [CharZero K] in
@[simp]
private theorem paramEnd_apply (α s : K) (f : Fin 7 → K) (d00 d66 d43 d54 d65 d20 d64 : K)
    (x : Fin 7 → K) :
    paramEnd α s f d00 d66 d43 d54 d65 d20 d64 x = ![
      d00 * x 0,
      (s * d43 - s * d54) * x 0 + diagChain s d00 d66 4 * x 1,
      d20 * x 0 + (s * s * d54) * x 1 + diagChain s d00 d66 3 * x 2,
      f 0 * x 0 + (d20 + s * s * (s * d64 - α * d20)) * x 1 + (s * d54) * x 2 +
        diagChain s d00 d66 2 * x 3,
      f 1 * x 0 + (f 0 + s * (α * f 0 + s * f 6)) * x 1 + (s * (s * d64 - α * d20)) * x 2 +
        d43 * x 3 + diagChain s d00 d66 1 * x 4,
      f 2 * x 0 + ((1 - α) * f 1 + s * f 5) * x 1 + (α * f 0 + s * f 6) * x 2 +
        (s * d64 - α * d20) * x 3 + d54 * x 4 + diagChain s d00 d66 0 * x 5,
      f 3 * x 0 + f 4 * x 1 + f 5 * x 2 + f 6 * x 3 + d64 * x 4 + d65 * x 5 + d66 * x 6] := rfl

private def w0Pred (s d00 d66 : K) : Prop :=
  d00 * (s ^ 4 + 2 * s ^ 3 + s ^ 2 + s + 2) + d66 * (-s ^ 5 - s ^ 4 + s ^ 3) = 0 ∧
  d00 * (s ^ 4 + s ^ 3 + 2 * s ^ 2 + s + 2) + d66 * (-s ^ 5 - s ^ 3 + s ^ 2) = 0

private def w1Pred (α s d43 d54 d65 : K) : Prop :=
  -(s + 1) * d43 + 2 * s * d54 = 0 ∧
  (α - 1) * s * d43 + (-α * s + s - 1) * d54 + s * d65 = 0 ∧
  (α - 1) * d43 - α * s ^ 2 * d54 + s * d65 = 0

private def w2Pred (α s d20 d64 : K) : Prop :=
  (-α * (s + 1) * (α * s - 1)) * d20 + (s * (α * s ^ 2 + α * s - s + 1)) * d64 = 0

private def w0Sub (s : K) : Submodule K (K × K) where
  carrier := {p | w0Pred s p.1 p.2}
  add_mem' {p q} hp hq := ⟨by dsimp [w0Pred] at hp hq ⊢; linear_combination hp.1 + hq.1,
    by dsimp [w0Pred] at hp hq ⊢; linear_combination hp.2 + hq.2⟩
  zero_mem' := ⟨by dsimp [w0Pred]; ring, by dsimp [w0Pred]; ring⟩
  smul_mem' c {p} hp := ⟨by dsimp [w0Pred] at hp ⊢; linear_combination c * hp.1,
    by dsimp [w0Pred] at hp ⊢; linear_combination c * hp.2⟩

private def w1Sub (α s : K) : Submodule K (K × K × K) where
  carrier := {q | w1Pred α s q.1 q.2.1 q.2.2}
  add_mem' {p q} hp hq := ⟨by dsimp [w1Pred] at hp hq ⊢; linear_combination hp.1 + hq.1,
    by dsimp [w1Pred] at hp hq ⊢; linear_combination hp.2.1 + hq.2.1,
    by dsimp [w1Pred] at hp hq ⊢; linear_combination hp.2.2 + hq.2.2⟩
  zero_mem' := ⟨by dsimp [w1Pred]; ring, by dsimp [w1Pred]; ring, by dsimp [w1Pred]; ring⟩
  smul_mem' c {p} hp := ⟨by dsimp [w1Pred] at hp ⊢; linear_combination c * hp.1,
    by dsimp [w1Pred] at hp ⊢; linear_combination c * hp.2.1,
    by dsimp [w1Pred] at hp ⊢; linear_combination c * hp.2.2⟩

private def w2Sub (α s : K) : Submodule K (K × K) where
  carrier := {r | w2Pred α s r.1 r.2}
  add_mem' {p q} hp hq := by dsimp [w2Pred] at hp hq ⊢; linear_combination hp + hq
  zero_mem' := by dsimp [w2Pred]; ring
  smul_mem' c {p} hp := by dsimp [w2Pred] at hp ⊢; linear_combination c * hp

private theorem w0Pred_extra1 {α s d00 d66 : K} (h : w0Pred s d00 d66) :
    (α - 1) * (-d00 * (s ^ 4 + s ^ 3 + s ^ 2 + 2 * s + 2) +
      d66 * (s ^ 5 + s ^ 2 - s)) = 0 := by
  by_cases hs : s = 0
  · subst hs; have h1 : 2 * d00 = 0 := by linear_combination h.1
    have hd0 : d00 = 0 := (mul_eq_zero.mp h1).resolve_left two_ne_zero
    subst hd0; ring
  · have hmul : s * ((α - 1) * (-d00 * (s ^ 4 + s ^ 3 + s ^ 2 + 2 * s + 2) +
        d66 * (s ^ 5 + s ^ 2 - s))) = 0 := by
      linear_combination (α - 1) * h.1 - (α - 1) * (s + 1) * h.2
    exact (mul_eq_zero.mp hmul).resolve_left hs

private theorem w0Pred_extra2 {α s d00 d66 : K} (h : w0Pred s d00 d66) :
    -α * (-d00 * (s ^ 3 + 2 * s ^ 2 + 2 * s + 2) + d66 * (s ^ 4 + s ^ 3 - s)) = 0 := by
  by_cases hs : s = 0
  · subst hs; have h1 : 2 * d00 = 0 := by linear_combination h.1
    have hd0 : d00 = 0 := (mul_eq_zero.mp h1).resolve_left two_ne_zero
    subst hd0; ring
  · have hmul : s * (-α * (-d00 * (s ^ 3 + 2 * s ^ 2 + 2 * s + 2) +
        d66 * (s ^ 4 + s ^ 3 - s))) = 0 := by
      linear_combination -α * (s ^ 2 + s + 1) * h.1 + α * (s + 1) ^ 2 * h.2
    exact (mul_eq_zero.mp hmul).resolve_left hs

omit [CharZero K] in
private theorem mem_alphaBetaGamma_gI_of_basis {α s₁ s₂ : K} {D : Module.End K (Fin 7 → K)}
    (h : ∀ i j : Fin 7, i < j →
      s₁ • D (gI α (Pi.single i 1) (Pi.single j 1)) =
        s₂ • gI α (D (Pi.single i 1)) (Pi.single j 1) +
        s₂ • gI α (Pi.single i 1) (D (Pi.single j 1))) :
    D ∈ alphaBetaGammaDerivationSubmodule (gI α) s₁ s₂ s₂ := by
  rw [mem_alphaBetaGammaDerivationSubmodule_iff]
  have hall : ∀ i j : Fin 7,
      s₁ • D (gI α (Pi.single i 1) (Pi.single j 1)) =
        s₂ • gI α (D (Pi.single i 1)) (Pi.single j 1) +
        s₂ • gI α (Pi.single i 1) (D (Pi.single j 1)) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · have hself : ∀ v : Fin 7 → K, gI α v v = 0 := fun v ↦ by
        ext k; fin_cases k <;> simp <;> ring
      have hcomm := isAnticommutative_iff.mp (isAnticommutative_gI α)
        (D (Pi.single i 1)) (Pi.single i 1)
      rw [hself, map_zero, smul_zero, hcomm, smul_neg, neg_add_cancel]
    · have hij := h j i hji
      have h1 : gI α (Pi.single i 1) (Pi.single j 1) =
          -gI α (Pi.single j 1) (Pi.single i 1) :=
        isAnticommutative_iff.mp (isAnticommutative_gI α) _ _
      have h2 : gI α (D (Pi.single i 1)) (Pi.single j 1) =
          -gI α (Pi.single j 1) (D (Pi.single i 1)) :=
        isAnticommutative_iff.mp (isAnticommutative_gI α) _ _
      have h3 : gI α (Pi.single i 1) (D (Pi.single j 1)) =
          -gI α (D (Pi.single j 1)) (Pi.single i 1) :=
        isAnticommutative_iff.mp (isAnticommutative_gI α) _ _
      rw [h1, h2, h3, map_neg, smul_neg, smul_neg, smul_neg, hij]
      abel
  intro x y
  have hx : x = ∑ i : Fin 7, x i • Pi.single i (1 : K) := by ext i; simp [Pi.single_apply]
  have hy : y = ∑ j : Fin 7, y j • Pi.single j (1 : K) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij := hall i j
  rw [smul_comm s₁ (y j), smul_comm s₁ (x i), hij, smul_add, smul_add]
  simp only [smul_comm (y j) s₂, smul_comm (x i) s₂]

omit [CharZero K] in
private theorem gI_zero_brackets (α : K) :
    gI α (Pi.single 1 1) (Pi.single 5 1) = 0 ∧
    gI α (Pi.single 2 1) (Pi.single 4 1) = 0 ∧
    gI α (Pi.single 2 1) (Pi.single 5 1) = 0 ∧
    gI α (Pi.single 3 1) (Pi.single 4 1) = 0 ∧
    gI α (Pi.single 3 1) (Pi.single 5 1) = 0 ∧
    gI α (Pi.single 4 1) (Pi.single 5 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> simp)

omit [CharZero K] in
private theorem paramEnd_mem_i0 {α s : K} (f : Fin 7 → K)
    {d00 d66 d43 d54 d65 d20 d64 : K}
    (hw1 : w1Pred α s d43 d54 d65) (j : Fin 7) (hij : (0 : Fin 7) < j) :
    s • paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (gI α (Pi.single 0 1) (Pi.single j 1)) =
      (1 : K) • gI α (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single 0 1)) (Pi.single j 1) +
      (1 : K) • gI α (Pi.single 0 1)
        (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single j 1)) := by
  rcases hw1 with ⟨h1A, h1B, _⟩
  fin_cases j
  · simp at hij
  all_goals
    ext k; fin_cases k <;>
      simp only [Fin.reduceFinMk, Fin.isValue, gI_basis_brackets, paramEnd_apply,
        Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, Fin.reduceEq, not_false_eq_true,
        Pi.single_eq_of_ne, mul_zero, zero_mul, diagChain, add_zero, zero_add, sub_zero,
        Pi.single_eq_same, mul_one, one_mul, smul_eq_mul, Fin.zero_eta, Pi.smul_apply,
        Pi.add_apply, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        gI_apply_0, gI_apply_1, gI_apply_2, gI_apply_3, gI_apply_4, gI_apply_5, gI_apply_6]
  all_goals first
    | linear_combination h1A
    | linear_combination h1B
    | ring1

omit [CharZero K] in
private theorem paramEnd_mem_i1 {α s : K} (f : Fin 7 → K)
    {d00 d66 d43 d54 d65 d20 d64 : K}
    (hw0 : w0Pred s d00 d66) (hw1 : w1Pred α s d43 d54 d65) (hw2 : w2Pred α s d20 d64)
    (he1 : (α - 1) * (-d00 * (s ^ 4 + s ^ 3 + s ^ 2 + 2 * s + 2) +
      d66 * (s ^ 5 + s ^ 2 - s)) = 0)
    (j : Fin 7) (hij : (1 : Fin 7) < j) :
    s • paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (gI α (Pi.single 1 1) (Pi.single j 1)) =
      (1 : K) • gI α (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single 1 1)) (Pi.single j 1) +
      (1 : K) • gI α (Pi.single 1 1)
        (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single j 1)) := by
  rcases hw0 with ⟨h0A, h0B⟩
  rcases hw1 with ⟨_, _, h1C⟩
  dsimp [w2Pred] at hw2
  fin_cases j
  · simp at hij
  · simp at hij
  all_goals
    ext k; fin_cases k <;>
      simp only [Fin.reduceFinMk, Fin.isValue, gI_basis_brackets, gI_zero_brackets, map_zero,
        map_smul, paramEnd_apply, Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq,
        Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, Pi.zero_apply, mul_zero, zero_mul,
        diagChain, add_zero, zero_add, sub_zero, Pi.single_eq_same, mul_one, one_mul,
        Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Fin.zero_eta, Pi.smul_apply,
        Pi.add_apply, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        gI_apply_0, gI_apply_1, gI_apply_2, gI_apply_3, gI_apply_4, gI_apply_5, gI_apply_6]
  all_goals first
    | linear_combination h0A
    | linear_combination hw2
    | linear_combination h0B
    | linear_combination h1C
    | linear_combination he1

omit [CharZero K] in
private theorem paramEnd_mem_i_ge2 {α s : K} (f : Fin 7 → K)
    {d00 d66 d43 d54 d65 d20 d64 : K}
    (he2 : -α * (-d00 * (s ^ 3 + 2 * s ^ 2 + 2 * s + 2) + d66 * (s ^ 4 + s ^ 3 - s)) = 0)
    (i j : Fin 7) (hi : 2 ≤ i.val) (hij : i < j) :
    s • paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (gI α (Pi.single i 1) (Pi.single j 1)) =
      (1 : K) • gI α (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single i 1)) (Pi.single j 1) +
      (1 : K) • gI α (Pi.single i 1)
        (paramEnd α s f d00 d66 d43 d54 d65 d20 d64 (Pi.single j 1)) := by
  fin_cases i
  · simp at hi
  · simp at hi
  all_goals
    fin_cases j <;> simp at hij
    all_goals
      ext k; fin_cases k <;>
        simp only [Fin.reduceFinMk, Fin.isValue, gI_basis_brackets, gI_zero_brackets,
          map_zero, map_smul, paramEnd_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
          ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, Pi.zero_apply,
          mul_zero, zero_mul, diagChain, add_zero, zero_add, sub_zero, Pi.single_eq_same,
          mul_one, one_mul, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Fin.zero_eta,
          Pi.smul_apply, Pi.add_apply, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, gI_apply_0, gI_apply_1, gI_apply_2, gI_apply_3, gI_apply_4,
          gI_apply_5, gI_apply_6]
  linear_combination he2

private theorem paramEnd_mem {α s : K} (f : Fin 7 → K)
    {d00 d66 : K} (hw0 : w0Pred s d00 d66)
    {d43 d54 d65 : K} (hw1 : w1Pred α s d43 d54 d65)
    {d20 d64 : K} (hw2 : w2Pred α s d20 d64) :
    paramEnd α s f d00 d66 d43 d54 d65 d20 d64 ∈
      alphaBetaGammaDerivationSubmodule (gI α) s 1 1 := by
  refine mem_alphaBetaGamma_gI_of_basis fun i j hij ↦ ?_
  have he1 := w0Pred_extra1 (α := α) hw0
  have he2 := w0Pred_extra2 (α := α) hw0
  rcases hw0 with ⟨h0A, h0B⟩
  rcases hw1 with ⟨h1A, h1B, h1C⟩
  dsimp [w2Pred] at hw2
  fin_cases i
  · exact paramEnd_mem_i0 f ⟨h1A, h1B, h1C⟩ j hij
  · exact paramEnd_mem_i1 f ⟨h0A, h0B⟩ ⟨h1A, h1B, h1C⟩ hw2 he1 j hij
  · exact paramEnd_mem_i_ge2 f he2 2 j (by decide) hij
  · exact paramEnd_mem_i_ge2 f he2 3 j (by decide) hij
  · exact paramEnd_mem_i_ge2 f he2 4 j (by decide) hij
  · exact paramEnd_mem_i_ge2 f he2 5 j (by decide) hij
  · exact paramEnd_mem_i_ge2 f he2 6 j (by decide) hij

omit [CharZero K] in
private theorem deriv_eq_at {α s : K} {D : Module.End K (Fin 7 → K)}
    (hD : D ∈ alphaBetaGammaDerivationSubmodule (gI α) s 1 1) (a b k : Fin 7) :
    s * D (gI α (Pi.single a 1) (Pi.single b 1)) k =
      gI α (D (Pi.single a 1)) (Pi.single b 1) k +
      gI α (Pi.single a 1) (D (Pi.single b 1)) k := by
  simpa only [LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, one_mul] using
    congr_fun (mem_alphaBetaGammaDerivationSubmodule_iff.mp hD (Pi.single a 1) (Pi.single b 1)) k

omit [CharZero K] in
private theorem upper_entries_zero {α s : K} {D : Module.End K (Fin 7 → K)}
    (hD : D ∈ alphaBetaGammaDerivationSubmodule (gI α) s 1 1) :
    ∀ i j : Fin 7, i < j → D (Pi.single j 1) i = 0 := by
  let d : Fin 7 → Fin 7 → K := fun i j ↦ D (Pi.single j 1) i
  have eq_at := deriv_eq_at hD
  have h06 : d 0 6 = 0 := by
    have h := eq_at 5 6 6; simp at h; dsimp [d]; linear_combination h
  have h16 : d 1 6 = 0 := by have h := eq_at 0 6 2; simp at h; exact h.symm
  have h26 : d 2 6 = 0 := by have h := eq_at 0 6 3; simp at h; exact h.symm
  have h36 : d 3 6 = 0 := by have h := eq_at 0 6 4; simp at h; exact h.symm
  have h46 : d 4 6 = 0 := by have h := eq_at 0 6 5; simp at h; exact h.symm
  have h56 : d 5 6 = 0 := by have h := eq_at 0 6 6; simp at h; exact h.symm
  have h45 : d 4 5 = 0 := by
    have h : (0 : K) = d 4 5 := by simpa [d, gI_basis_brackets, h56] using eq_at 0 5 5
    exact h.symm
  have h05 : d 0 5 = 0 := by
    have h := eq_at 1 5 2; simp [gI_zero_brackets] at h; dsimp [d]; linear_combination h
  have h25 : d 2 5 = 0 := by
    have h := eq_at 1 5 4; simp [gI_zero_brackets] at h; exact h.symm
  have h35 : d 3 5 = 0 := by
    have h := eq_at 1 5 5; simp [gI_zero_brackets] at h; exact h.symm
  have h15 : d 1 5 = 0 := by
    have h := eq_at 3 5 5; simp [gI_zero_brackets] at h; dsimp [d]; linear_combination h
  have h34 : d 3 4 = 0 := by
    have h : (0 : K) = d 3 4 := by simpa [d, gI_basis_brackets, h45] using eq_at 0 4 4
    exact h.symm
  have h24 : d 2 4 = 0 := by
    have h : (0 : K) = d 2 4 := by simpa [d, gI_basis_brackets, h35] using eq_at 0 4 3
    exact h.symm
  have h04 : d 0 4 = 0 := by
    have h := eq_at 2 4 3; simp [gI_zero_brackets] at h; dsimp [d]; linear_combination h
  have h14 : d 1 4 = 0 := by
    have h := eq_at 2 4 4; simp [gI_zero_brackets] at h; dsimp [d]; linear_combination h
  have h03 : d 0 3 = 0 := by
    have h : (0 : K) = d 0 3 := by simpa [d, gI_zero_brackets, h14] using eq_at 3 4 5
    exact h.symm
  have h23 : d 2 3 = 0 := by
    have h : (0 : K) = d 2 3 := by simpa [d, gI_basis_brackets, h34] using eq_at 0 3 3
    exact h.symm
  have h13 : d 1 3 = 0 := by
    have h : (0 : K) = d 1 3 := by simpa [d, gI_basis_brackets, h24] using eq_at 0 3 2
    exact h.symm
  have h02 : d 0 2 = 0 := by
    have h := eq_at 2 4 5; simp [gI_zero_brackets] at h; exact h.symm
  have h12 : d 1 2 = 0 := by
    have h : (0 : K) = d 1 2 := by simpa [d, gI_basis_brackets, h23] using eq_at 0 2 2
    exact h.symm
  have h01 : d 0 1 = 0 := by
    have h : (0 : K) = d 0 1 := by simpa [d, gI_zero_brackets, h45] using eq_at 1 5 6
    exact h.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h34
  · exact h35
  · exact h36
  · exact h45
  · exact h46
  · exact h56

omit [CharZero K] in
private theorem mem_w0Sub_of_deriv {α s : K} {D : Module.End K (Fin 7 → K)}
    (hD : D ∈ alphaBetaGammaDerivationSubmodule (gI α) s 1 1) :
    (D (Pi.single 0 1) 0, D (Pi.single 6 1) 6) ∈ w0Sub s := by
  let d : Fin 7 → Fin 7 → K := fun i j ↦ D (Pi.single j 1) i
  have eq_at := deriv_eq_at hD
  have hu := upper_entries_zero hD
  have e01_2 : s * d 2 2 = d 0 0 + d 1 1 := by
    simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 2
  have e02_3 : s * d 3 3 = d 0 0 + d 2 2 := by
    simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 3
  have e03_4 : s * d 4 4 = d 0 0 + d 3 3 := by
    simpa [d, gI_basis_brackets, hu 0 3 (by decide), hu 1 3 (by decide),
      hu 2 3 (by decide)] using eq_at 0 3 4
  have e04_5 : s * d 5 5 = d 0 0 + d 4 4 := by
    simpa [d, gI_basis_brackets, hu 0 4 (by decide), hu 1 4 (by decide),
      hu 3 4 (by decide)] using eq_at 0 4 5
  have e05_6 : s * d 6 6 = d 0 0 + d 5 5 := by
    simpa [d, gI_basis_brackets, hu 0 5 (by decide), hu 1 5 (by decide),
      hu 2 5 (by decide), hu 3 5 (by decide), hu 4 5 (by decide)] using eq_at 0 5 6
  have e12_4 : s * d 4 4 = d 1 1 + d 2 2 := by
    simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 2 (by decide),
      hu 1 2 (by decide)] using eq_at 1 2 4
  have e13_5 : s * d 5 5 = d 1 1 + d 3 3 := by
    simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 3 (by decide),
      hu 1 3 (by decide)] using eq_at 1 3 5
  refine ⟨?_, ?_⟩
  · linear_combination -e01_2 - (s + 1) * e02_3 - (s ^ 2 + s) * e03_4 -
      (s ^ 3 + s ^ 2 - s) * e04_5 - (s ^ 4 + s ^ 3 - s ^ 2) * e05_6 + e12_4
  · linear_combination -e01_2 - s * e02_3 - (s ^ 2 + 1) * e03_4 -
      (s ^ 3 + s) * e04_5 - (s ^ 4 + s ^ 2 - s) * e05_6 + e13_5

omit [CharZero K] in
private theorem mem_w1Sub_of_deriv {α s : K} {D : Module.End K (Fin 7 → K)}
    (hD : D ∈ alphaBetaGammaDerivationSubmodule (gI α) s 1 1) :
    (D (Pi.single 3 1) 4, D (Pi.single 4 1) 5, D (Pi.single 5 1) 6) ∈ w1Sub α s := by
  let d : Fin 7 → Fin 7 → K := fun i j ↦ D (Pi.single j 1) i
  have eq_at := deriv_eq_at hD
  have hu := upper_entries_zero hD
  have e01_3 : s * d 3 2 = d 2 1 := by
    simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 3
  have e12_5 : s * d 5 4 = d 3 2 := by
    simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 2 (by decide),
      hu 1 2 (by decide)] using eq_at 1 2 5
  have e02_4 : s * d 4 3 = d 1 0 + d 3 2 := by
    simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 4
  have e03_5 : s * d 5 4 = d 1 0 + d 4 3 := by
    simpa [d, gI_basis_brackets, hu 0 3 (by decide), hu 1 3 (by decide),
      hu 2 3 (by decide)] using eq_at 0 3 5
  have e04_6 : s * d 6 5 = d 5 4 + (1 - α) * d 1 0 := by
    have h : s * d 6 5 = (1 - α) * d 1 0 + d 5 4 := by
      simpa [d, gI_basis_brackets, hu 0 4 (by decide), hu 1 4 (by decide),
        hu 2 4 (by decide), hu 3 4 (by decide)] using eq_at 0 4 6
    linear_combination h
  have e13_6 : s * d 6 5 = (1 - α) * d 4 3 + α * d 2 1 := by
    have h : s * d 6 5 = α * d 2 1 + (1 - α) * d 4 3 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 3 (by decide),
        hu 1 3 (by decide)] using eq_at 1 3 6
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e12_5 - e02_4 + e03_5
  · linear_combination (1 - α) * e12_5 + (α - 1) * e02_4 + e04_6
  · linear_combination -α * e01_3 - α * s * e12_5 + e13_6

omit [CharZero K] in
private theorem mem_w2Sub_of_deriv {α s : K} {D : Module.End K (Fin 7 → K)}
    (hD : D ∈ alphaBetaGammaDerivationSubmodule (gI α) s 1 1) :
    (D (Pi.single 0 1) 2, D (Pi.single 4 1) 6) ∈ w2Sub α s := by
  let d : Fin 7 → Fin 7 → K := fun i j ↦ D (Pi.single j 1) i
  have eq_at := deriv_eq_at hD
  have hu := upper_entries_zero hD
  have e02_5 : s * d 5 3 = d 4 2 := by
    simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 5
  have e01_4 : s * d 4 2 = d 3 1 - d 2 0 := by
    have h : s * d 4 2 = -d 2 0 + d 3 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 4
    linear_combination h
  have e03_6 : s * d 6 4 = d 5 3 + α * d 2 0 := by
    have h : s * d 6 4 = α * d 2 0 + d 5 3 := by
      simpa [d, gI_basis_brackets, hu 0 3 (by decide), hu 1 3 (by decide),
        hu 2 3 (by decide)] using eq_at 0 3 6
    linear_combination h
  have e12_6 : s * d 6 4 = (1 - α) * d 4 2 - α * d 3 1 := by
    have h : s * d 6 4 = -(α * d 3 1) + (1 - α) * d 4 2 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 2 (by decide),
        hu 1 2 (by decide)] using eq_at 1 2 6
    linear_combination h
  change (-α * (s + 1) * (α * s - 1)) * d 2 0 + (s * (α * s ^ 2 + α * s - s + 1)) * d 6 4 = 0
  linear_combination (α * s + α - 1) * e02_5 + α * e01_4 +
    (α * s ^ 2 + α * s - s) * e03_6 + e12_6

omit [CharZero K] in
private theorem masterEquiv_left_inv {α s : K}
    (D : alphaBetaGammaDerivationSubmodule (gI α) s 1 1) :
    paramEnd α s
      ![D.1 (Pi.single 0 1) 3, D.1 (Pi.single 0 1) 4, D.1 (Pi.single 0 1) 5,
        D.1 (Pi.single 0 1) 6, D.1 (Pi.single 1 1) 6, D.1 (Pi.single 2 1) 6,
        D.1 (Pi.single 3 1) 6]
      (D.1 (Pi.single 0 1) 0) (D.1 (Pi.single 6 1) 6)
      (D.1 (Pi.single 3 1) 4) (D.1 (Pi.single 4 1) 5) (D.1 (Pi.single 5 1) 6)
      (D.1 (Pi.single 0 1) 2) (D.1 (Pi.single 4 1) 6) = D.1 := by
  apply endMat_ext; intro i j
  have hu := upper_entries_zero D.2
  have eq_at := deriv_eq_at D.2
  let d : Fin 7 → Fin 7 → K := fun p q ↦ D.1 (Pi.single q 1) p
  have hd55 : d 5 5 = diagChain s (d 0 0) (d 6 6) 0 := by
    have h : s * d 6 6 = d 0 0 + d 5 5 := by
      simpa [d, gI_basis_brackets, hu 0 5 (by decide), hu 1 5 (by decide), hu 2 5 (by decide),
        hu 3 5 (by decide), hu 4 5 (by decide)] using eq_at 0 5 6
    dsimp [diagChain]; linear_combination -h
  have hd44 : d 4 4 = diagChain s (d 0 0) (d 6 6) 1 := by
    have h : s * d 5 5 = d 0 0 + d 4 4 := by
      simpa [d, gI_basis_brackets, hu 0 4 (by decide), hu 1 4 (by decide),
        hu 3 4 (by decide)] using eq_at 0 4 5
    rw [hd55] at h; dsimp [diagChain] at h ⊢; linear_combination -h
  have hd33 : d 3 3 = diagChain s (d 0 0) (d 6 6) 2 := by
    have h : s * d 4 4 = d 0 0 + d 3 3 := by
      simpa [d, gI_basis_brackets, hu 0 3 (by decide), hu 1 3 (by decide),
        hu 2 3 (by decide)] using eq_at 0 3 4
    rw [hd44] at h; dsimp [diagChain] at h ⊢; linear_combination -h
  have hd22 : d 2 2 = diagChain s (d 0 0) (d 6 6) 3 := by
    have h : s * d 3 3 = d 0 0 + d 2 2 := by
      simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 3
    rw [hd33] at h; dsimp [diagChain] at h ⊢; linear_combination -h
  have hd11 : d 1 1 = diagChain s (d 0 0) (d 6 6) 4 := by
    have h : s * d 2 2 = d 0 0 + d 1 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 2
    rw [hd22] at h; dsimp [diagChain] at h ⊢; linear_combination -h
  have hd32 : d 3 2 = s * d 5 4 := by
    have h : s * d 5 4 = d 3 2 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide), hu 0 2 (by decide),
        hu 1 2 (by decide)] using eq_at 1 2 5
    exact h.symm
  have hd21 : d 2 1 = s * s * d 5 4 := by
    have h : s * d 3 2 = d 2 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 3
    rw [hd32] at h; linear_combination -h
  have hd10 : d 1 0 = s * d 4 3 - s * d 5 4 := by
    have h : s * d 4 3 = d 1 0 + d 3 2 := by
      simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 4
    rw [hd32] at h; linear_combination -h
  have hd53 : d 5 3 = s * d 6 4 - α * d 2 0 := by
    have h : s * d 6 4 = α * d 2 0 + d 5 3 := by
      simpa [d, gI_basis_brackets, hu 0 3 (by decide), hu 1 3 (by decide),
        hu 2 3 (by decide)] using eq_at 0 3 6
    linear_combination -h
  have hd42 : d 4 2 = s * (s * d 6 4 - α * d 2 0) := by
    have h : s * d 5 3 = d 4 2 := by
      simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 5
    rw [hd53] at h; exact h.symm
  have hd31 : d 3 1 = d 2 0 + s * s * (s * d 6 4 - α * d 2 0) := by
    have h : s * d 4 2 = -d 2 0 + d 3 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 4
    rw [hd42] at h; linear_combination -h
  have hd52 : d 5 2 = α * d 3 0 + s * d 6 3 := by
    have h : s * d 6 3 = -(α * d 3 0) + d 5 2 := by
      simpa [d, gI_basis_brackets, hu 0 2 (by decide), hu 1 2 (by decide)] using eq_at 0 2 6
    linear_combination -h
  have hd41 : d 4 1 = d 3 0 + s * (α * d 3 0 + s * d 6 3) := by
    have h : s * d 5 2 = -d 3 0 + d 4 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 5
    rw [hd52] at h; linear_combination -h
  have hd51 : d 5 1 = (1 - α) * d 4 0 + s * d 6 2 := by
    have h : s * d 6 2 = -((1 - α) * d 4 0) + d 5 1 := by
      simpa [d, gI_basis_brackets, hu 0 1 (by decide)] using eq_at 0 1 6
    linear_combination -h
  fin_cases j <;> fin_cases i
  all_goals simp only [endMat_apply, paramEnd_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.single_apply]
  all_goals norm_num
  all_goals first
    | exact hd10.symm | exact hd11.symm
    | exact hd21.symm | exact hd22.symm | exact hd31.symm | exact hd32.symm | exact hd33.symm
    | exact hd41.symm | exact hd42.symm | exact hd44.symm | exact hd51.symm | exact hd52.symm
    | exact hd53.symm | exact hd55.symm
    | (refine (hu _ _ ?_).symm; decide)

omit [CharZero K] in
private def masterEquiv (α s : K) :
    alphaBetaGammaDerivationSubmodule (gI α) s 1 1 ≃ₗ[K]
      (Fin 7 → K) × w0Sub s × w1Sub α s × w2Sub α s where
  toFun D :=
    let d : Fin 7 → Fin 7 → K := fun i j ↦ D.1 (Pi.single j 1) i
    (![d 3 0, d 4 0, d 5 0, d 6 0, d 6 1, d 6 2, d 6 3],
     ⟨(d 0 0, d 6 6), mem_w0Sub_of_deriv D.2⟩,
     ⟨(d 4 3, d 5 4, d 6 5), mem_w1Sub_of_deriv D.2⟩,
     ⟨(d 2 0, d 6 4), mem_w2Sub_of_deriv D.2⟩)
  invFun X :=
    ⟨paramEnd α s X.1 X.2.1.1.1 X.2.1.1.2 X.2.2.1.1.1 X.2.2.1.1.2.1 X.2.2.1.1.2.2
      X.2.2.2.1.1 X.2.2.2.1.2, paramEnd_mem X.1 X.2.1.2 X.2.2.1.2 X.2.2.2.2⟩
  map_add' D₁ D₂ := by
    refine Prod.ext (by ext i; fin_cases i <;> rfl)
      (Prod.ext (Subtype.ext <| Prod.ext rfl rfl)
        (Prod.ext (Subtype.ext <| Prod.ext rfl (Prod.ext rfl rfl))
          (Subtype.ext <| Prod.ext rfl rfl)))
  map_smul' c D := by
    refine Prod.ext (by ext i; fin_cases i <;> rfl)
      (Prod.ext (Subtype.ext <| Prod.ext rfl rfl)
        (Prod.ext (Subtype.ext <| Prod.ext rfl (Prod.ext rfl rfl))
          (Subtype.ext <| Prod.ext rfl rfl)))
  left_inv D := Subtype.ext (masterEquiv_left_inv D)
  right_inv X := by
    rcases X with ⟨f, ⟨⟨d00, d66⟩, hw0⟩, ⟨⟨d43, d54, d65⟩, hw1⟩, ⟨⟨d20, d64⟩, hw2⟩⟩
    refine Prod.ext (by ext i; fin_cases i <;> simp)
      (Prod.ext (Subtype.ext <| Prod.ext (by simp) (by simp))
        (Prod.ext (Subtype.ext <| Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
          (Subtype.ext <| Prod.ext (by simp) (by simp))))

omit [CharZero K] in
theorem ite_nat_of_true {P : Prop} {d : Decidable P} (h : P) (a b : ℕ) :
    @ite ℕ P d a b = a :=
  dite_eq_left h

omit [CharZero K] in
theorem ite_nat_of_false {P : Prop} {d : Decidable P} (h : ¬ P) (a b : ℕ) :
    @ite ℕ P d a b = b :=
  dite_eq_right h

private theorem finrank_w0Sub (s : K) :
    Module.finrank K (w0Sub s) =
      @ite ℕ (s = 0 ∨ s = 1 ∨ s = 2) (Classical.propDecidable _) 1 0 := by
  by_cases h0 : s = 0
  · subst h0
    have hmem (u : K) : (0, u) ∈ w0Sub (0 : K) := by
      change w0Pred (K := K) 0 0 u
      exact ⟨by ring, by ring⟩
    let e : w0Sub (0 : K) ≃ₗ[K] K :=
      { toFun := fun p ↦ p.1.2
        invFun := fun u ↦ ⟨(0, u), hmem u⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨d00, d66⟩, h⟩ ↦ by
          change w0Pred (K := K) 0 d00 d66 at h
          dsimp [w0Pred] at h
          have h1 : 2 * d00 = 0 := by linear_combination h.1
          have hd00 : 0 = d00 := ((mul_eq_zero.mp h1).resolve_left two_ne_zero).symm
          exact Subtype.ext <| Prod.ext hd00 rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]; simp
  · by_cases h1 : s = 1
    · subst h1
      have hmem (u : K) : (u, 7 * u) ∈ w0Sub (1 : K) := by
        change w0Pred (K := K) 1 u (7 * u)
        exact ⟨by ring, by ring⟩
      let e : w0Sub (1 : K) ≃ₗ[K] K :=
        { toFun := fun p ↦ p.1.1
          invFun := fun u ↦ ⟨(u, 7 * u), hmem u⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨d00, d66⟩, h⟩ ↦ by
            change w0Pred (K := K) 1 d00 d66 at h
            dsimp [w0Pred] at h
            have h1' : 7 * d00 - d66 = 0 := by linear_combination h.1
            have hd66 : 7 * d00 = d66 := by linear_combination h1'
            exact Subtype.ext <| Prod.ext rfl hd66
          right_inv := fun _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp
    · by_cases h2 : s = 2
      · subst h2
        have hmem (u : K) : (u, u) ∈ w0Sub (2 : K) := by
          change w0Pred (K := K) 2 u u
          exact ⟨by ring, by ring⟩
        let e : w0Sub (2 : K) ≃ₗ[K] K :=
          { toFun := fun p ↦ p.1.1
            invFun := fun u ↦ ⟨(u, u), hmem u⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun ⟨⟨d00, d66⟩, h⟩ ↦ by
              change w0Pred (K := K) 2 d00 d66 at h
              dsimp [w0Pred] at h
              have h2' : 36 * (d00 - d66) = 0 := by linear_combination h.2
              have hsub : d00 - d66 = 0 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
              have hd66 : d00 = d66 := by linear_combination hsub
              exact Subtype.ext <| Prod.ext rfl hd66
            right_inv := fun _ ↦ rfl }
        rw [e.finrank_eq, Module.finrank_self]; simp
      · have hne : ¬ (s = 0 ∨ s = 1 ∨ s = 2) := by tauto
        have hdet : s ^ 2 * (s - 1) * (s - 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
        let e : w0Sub s ≃ₗ[K] (Fin 0 → K) :=
          { toFun := fun _ ↦ Fin.elim0
            invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ by ext i; exact i.elim0
            map_smul' := fun _ _ ↦ by ext i; exact i.elim0
            left_inv := fun ⟨⟨d00, d66⟩, h⟩ ↦ by
              change w0Pred s d00 d66 at h
              dsimp [w0Pred] at h
              have hd00 : 0 = d00 := (mul_eq_zero.mp
                (show s ^ 2 * (s - 1) * (s - 2) * d00 = 0 by
                  linear_combination (-s ^ 5 - s ^ 3 + s ^ 2) * h.1 -
                    (-s ^ 5 - s ^ 4 + s ^ 3) * h.2)).resolve_left hdet |>.symm
              have hd66 : 0 = d66 := (mul_eq_zero.mp
                (show s ^ 2 * (s - 1) * (s - 2) * d66 = 0 by
                  linear_combination -(s ^ 4 + s ^ 3 + 2 * s ^ 2 + s + 2) * h.1 +
                    (s ^ 4 + 2 * s ^ 3 + s ^ 2 + s + 2) * h.2)).resolve_left hdet |>.symm
              exact Subtype.ext <| Prod.ext hd00 hd66
            right_inv := fun _ ↦ by ext i; exact i.elim0 }
        rw [e.finrank_eq, Module.finrank_fin_fun]; simp [hne]

private theorem finrank_w1Sub (α s : K) :
    Module.finrank K (w1Sub α s) =
      @ite ℕ (s = 0 ∨ s = 1 ∨ α * s ^ 2 + 3 * α * s - s + 1 = 0)
        (Classical.propDecidable _) 1 0 := by
  by_cases h0 : s = 0
  · subst h0
    have hmem (u : K) : (0, 0, u) ∈ w1Sub α (0 : K) := by
      change w1Pred α 0 0 0 u
      exact ⟨by ring, by ring, by ring⟩
    let e : w1Sub α (0 : K) ≃ₗ[K] K :=
      { toFun := fun q ↦ q.1.2.2
        invFun := fun u ↦ ⟨(0, 0, u), hmem u⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨d43, d54, d65⟩, h⟩ ↦ by
          change w1Pred α 0 d43 d54 d65 at h
          dsimp [w1Pred] at h
          have hd43 : 0 = d43 := by linear_combination h.1
          have hd54 : 0 = d54 := by linear_combination h.2.1
          exact Subtype.ext <| Prod.ext hd43 (Prod.ext hd54 rfl)
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]; simp
  · by_cases h1 : s = 1
    · subst h1
      have hmem (u : K) : (u, u, u) ∈ w1Sub α (1 : K) := by
        change w1Pred α 1 u u u
        exact ⟨by ring, by ring, by ring⟩
      let e : w1Sub α (1 : K) ≃ₗ[K] K :=
        { toFun := fun q ↦ q.1.1
          invFun := fun u ↦ ⟨(u, u, u), hmem u⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨d43, d54, d65⟩, h⟩ ↦ by
            change w1Pred α 1 d43 d54 d65 at h
            dsimp [w1Pred] at h
            have h1' : 2 * (d43 - d54) = 0 := by linear_combination -h.1
            have hsub : d43 - d54 = 0 := (mul_eq_zero.mp h1').resolve_left two_ne_zero
            have hd54 : d43 = d54 := by linear_combination hsub
            have hd65 : d43 = d65 := by linear_combination -h.2.1 - α / 2 * h.1
            exact Subtype.ext <| Prod.ext rfl <| Prod.ext hd54 hd65
          right_inv := fun _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp
    · have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero h0
      by_cases hp : α * s ^ 2 + 3 * α * s - s + 1 = 0
      · let c54 : K := (s + 1) / (2 * s)
        let c65 : K := s⁻¹ * ((1 - α) + α * s ^ 2 * c54)
        have hc1 : -(s + 1) + 2 * s * c54 = 0 := by dsimp [c54]; field_simp [h2s]; ring
        have hc2 : (α - 1) * s + (-α * s + s - 1) * c54 + s * c65 = 0 := by
          dsimp [c65, c54]; field_simp [h0, h2s]
          linear_combination (s - 1) * hp
        have hc3 : (α - 1) - α * s ^ 2 * c54 + s * c65 = 0 := by
          dsimp [c65, c54]; field_simp [h0, h2s]; ring
        have hmem (u : K) : (u, c54 * u, c65 * u) ∈ w1Sub α s := by
          change w1Pred α s u (c54 * u) (c65 * u)
          refine ⟨?_, ?_, ?_⟩
          · calc -(s + 1) * u + 2 * s * (c54 * u)
                = (-(s + 1) + 2 * s * c54) * u := by ring
              _ = 0 := by rw [hc1, zero_mul]
          · calc (α - 1) * s * u + (-α * s + s - 1) * (c54 * u) + s * (c65 * u)
                = ((α - 1) * s + (-α * s + s - 1) * c54 + s * c65) * u := by ring
              _ = 0 := by rw [hc2, zero_mul]
          · calc (α - 1) * u - α * s ^ 2 * (c54 * u) + s * (c65 * u)
                = ((α - 1) - α * s ^ 2 * c54 + s * c65) * u := by ring
              _ = 0 := by rw [hc3, zero_mul]
        let e : w1Sub α s ≃ₗ[K] K :=
          { toFun := fun q ↦ q.1.1
            invFun := fun u ↦ ⟨(u, c54 * u, c65 * u), hmem u⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun ⟨⟨d43, d54, d65⟩, h⟩ ↦ by
              change w1Pred α s d43 d54 d65 at h
              dsimp [w1Pred] at h
              have hd54 : d54 = c54 * d43 := by
                dsimp [c54]; field_simp [h2s]; linear_combination h.1
              have hd65 : d65 = c65 * d43 := by
                dsimp [c65, c54]; field_simp [h0, h2s]
                linear_combination 2 * h.2.2 + α * s * h.1
              exact Subtype.ext <| Prod.ext rfl <| Prod.ext hd54.symm hd65.symm
            right_inv := fun _ ↦ rfl }
        rw [e.finrank_eq, Module.finrank_self]; simp [hp]
      · have hne : ¬ (s = 0 ∨ s = 1 ∨ α * s ^ 2 + 3 * α * s - s + 1 = 0) := by tauto
        have hdet : -(s - 1) * (α * s ^ 2 + 3 * α * s - s + 1) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1)) hp
        let e : w1Sub α s ≃ₗ[K] (Fin 0 → K) :=
          { toFun := fun _ ↦ Fin.elim0
            invFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ by ext i; exact i.elim0
            map_smul' := fun _ _ ↦ by ext i; exact i.elim0
            left_inv := fun ⟨⟨d43, d54, d65⟩, h⟩ ↦ by
              change w1Pred α s d43 d54 d65 at h
              dsimp [w1Pred] at h
              have hd43 : d43 = 0 := (mul_eq_zero.mp
                (show -(s - 1) * (α * s ^ 2 + 3 * α * s - s + 1) * d43 = 0 by
                  linear_combination (s - 1) * (α * s + 1) * h.1 -
                    2 * s * (h.2.1 - h.2.2))).resolve_left hdet
              have hd54 : d54 = 0 := (mul_eq_zero.mp
                (show -(s - 1) * (α * s ^ 2 + 3 * α * s - s + 1) * d54 = 0 by
                  linear_combination -(s - 1) * (α - 1) * h.1 -
                    (s + 1) * (h.2.1 - h.2.2))).resolve_left hdet
              have hs65 : s * d65 = 0 := by
                linear_combination h.2.2 + α * s ^ 2 * hd54 - (α - 1) * hd43
              have hd65 : d65 = 0 := (mul_eq_zero.mp hs65).resolve_left h0
              exact Subtype.ext <| Prod.ext hd43.symm <| Prod.ext hd54.symm hd65.symm
            right_inv := fun _ ↦ by ext i; exact i.elim0 }
        rw [e.finrank_eq, Module.finrank_fin_fun]; simp [hne]

private theorem finrank_w2Sub (α s : K) :
    Module.finrank K (w2Sub α s) =
      @ite ℕ (α = 0 ∧ (s = 0 ∨ s = 1)) (Classical.propDecidable _) 2 1 := by
  by_cases ha : α = 0
  · subst ha
    by_cases hs : s = 0 ∨ s = 1
    · have hzero : s * (1 - s) = 0 := by rcases hs with rfl | rfl <;> ring
      have hmem (v : Fin 2 → K) : (v 0, v 1) ∈ w2Sub (0 : K) s := by
        change w2Pred (0 : K) s (v 0) (v 1)
        dsimp [w2Pred]
        calc (-0 * (s + 1) * (0 * s - 1)) * v 0 + (s * (0 * s ^ 2 + 0 * s - s + 1)) * v 1
            = (s * (1 - s)) * v 1 := by ring
          _ = 0 := by rw [hzero, zero_mul]
      let e : w2Sub (0 : K) s ≃ₗ[K] (Fin 2 → K) :=
        { toFun := fun r ↦ ![r.1.1, r.1.2]
          invFun := fun v ↦ ⟨(v 0, v 1), hmem v⟩
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          left_inv := fun _ ↦ Subtype.ext <| Prod.ext rfl rfl
          right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }
      rw [e.finrank_eq, Module.finrank_fin_fun]; simp [hs]
    · push Not at hs
      have hB : s * (1 - s) ≠ 0 := mul_ne_zero hs.1 (sub_ne_zero.mpr hs.2.symm)
      have hmem (u : K) : (u, 0) ∈ w2Sub (0 : K) s := by
        change w2Pred (0 : K) s u 0
        dsimp [w2Pred]; ring
      let e : w2Sub (0 : K) s ≃ₗ[K] K :=
        { toFun := fun r ↦ r.1.1
          invFun := fun u ↦ ⟨(u, 0), hmem u⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨d20, d64⟩, h⟩ ↦ by
            change w2Pred (0 : K) s d20 d64 at h
            dsimp [w2Pred] at h
            have hd64 : 0 = d64 := ((mul_eq_zero.mp (show s * (1 - s) * d64 = 0 by
              linear_combination h)).resolve_left hB).symm
            exact Subtype.ext <| Prod.ext rfl hd64
          right_inv := fun _ ↦ rfl }
      have hcond : ¬ (s = 0 ∨ s = 1) := by tauto
      rw [e.finrank_eq, Module.finrank_self]; simp [hcond]
  · set A2 : K := -α * (s + 1) * (α * s - 1)
    set B2 : K := s * (α * s ^ 2 + α * s - s + 1)
    by_cases hA : A2 ≠ 0
    · have hmem (u : K) : (-(B2 / A2) * u, u) ∈ w2Sub α s := by
        change w2Pred α s (-(B2 / A2) * u) u
        dsimp [w2Pred]; change A2 * (-(B2 / A2) * u) + B2 * u = 0
        field_simp [hA]; ring
      let e : w2Sub α s ≃ₗ[K] K :=
        { toFun := fun r ↦ r.1.2
          invFun := fun u ↦ ⟨(-(B2 / A2) * u, u), hmem u⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨d20, d64⟩, h⟩ ↦ by
            change w2Pred α s d20 d64 at h
            dsimp [w2Pred] at h
            have h' : A2 * d20 + B2 * d64 = 0 := h
            have hd20 : -(B2 / A2) * d64 = d20 := by field_simp [hA]; linear_combination -h'
            exact Subtype.ext <| Prod.ext hd20 rfl
          right_inv := fun _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp [ha]
    · push Not at hA
      have hB : B2 ≠ 0 := by
        have hfac : (s + 1) * (α * s - 1) = 0 :=
          (mul_eq_zero.mp (show -α * ((s + 1) * (α * s - 1)) = 0 by
            dsimp [A2] at hA; linear_combination hA)).resolve_left (neg_ne_zero.mpr ha)
        rcases mul_eq_zero.mp hfac with hs1 | has1
        · have hs' : s = -1 := eq_neg_of_add_eq_zero_left hs1
          have hBval : B2 = -2 := by dsimp [B2]; rw [hs']; ring
          rw [hBval]; exact neg_ne_zero.mpr two_ne_zero
        · have has' : α * s = 1 := sub_eq_zero.mp has1
          have hs0 : s ≠ 0 := fun h0 ↦ (one_ne_zero (α := K)) (by simpa [h0] using has'.symm)
          have hBval : B2 = 2 * s := by
            dsimp [B2]
            calc s * (α * s ^ 2 + α * s - s + 1)
                = s * ((α * s) * s + (α * s) - s + 1) := by ring
              _ = s * (1 * s + 1 - s + 1) := by rw [has']
              _ = 2 * s := by ring
          rw [hBval]; exact mul_ne_zero two_ne_zero hs0
      have hmem (u : K) : (u, 0) ∈ w2Sub α s := by
        change w2Pred α s u 0
        dsimp [w2Pred]; change A2 * u + B2 * 0 = 0; rw [hA, zero_mul, mul_zero, add_zero]
      let e : w2Sub α s ≃ₗ[K] K :=
        { toFun := fun r ↦ r.1.1
          invFun := fun u ↦ ⟨(u, 0), hmem u⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨d20, d64⟩, h⟩ ↦ by
            change w2Pred α s d20 d64 at h
            dsimp [w2Pred] at h; change A2 * d20 + B2 * d64 = 0 at h
            rw [hA, zero_mul, zero_add] at h
            exact Subtype.ext <| Prod.ext rfl ((mul_eq_zero.mp h).resolve_left hB).symm
          right_inv := fun _ ↦ rfl }
      rw [e.finrank_eq, Module.finrank_self]; simp [ha]

/-- **Master dimension formula for $\mathcal{D}(s, 1, 1)(\mathfrak{g}_I(\alpha))$
(`main.tex:591-647`)**:
Over any field $K$ of characteristic $0$, for every $\alpha, s \in K$,
$$\dim \mathcal{D}(s, 1, 1)(\mathfrak{g}_I(\alpha)) = 7 + \mathbf{1}_{s \in \{0, 1, 2\}} +
  \mathbf{1}_{s = 0 \lor s = 1 \lor \alpha s^2 + 3\alpha s - s + 1 = 0} +
  (1 + \mathbf{1}_{\alpha = 0 \land s \in \{0, 1\}}).$$ -/
theorem finrank_D_s_one_one_gI (α s : K) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) s 1 1) =
      7 + (@ite ℕ (s = 0 ∨ s = 1 ∨ s = 2) (Classical.propDecidable _) 1 0) +
        (@ite ℕ (s = 0 ∨ s = 1 ∨ α * s ^ 2 + 3 * α * s - s + 1 = 0)
          (Classical.propDecidable _) 1 0) +
        (@ite ℕ (α = 0 ∧ (s = 0 ∨ s = 1)) (Classical.propDecidable _) 2 1) := by
  rw [(masterEquiv α s).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_fin_fun, finrank_w0Sub, finrank_w1Sub, finrank_w2Sub]
  ring

end MasterDecomposition

end Papers.arxiv_2402_06924

end
