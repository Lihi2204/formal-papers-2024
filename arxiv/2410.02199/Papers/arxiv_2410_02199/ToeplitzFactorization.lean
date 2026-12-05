module

/-
Source paper attribution (adapted work):
  Title: Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices
  Authors: Yuka Hashimoto, Tomoharu Iwata
  Source: https://arxiv.org/abs/2410.02199 (arXiv:2410.02199v1)
  Copyright: Copyright (c) 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
  Disclaimer: Provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode)
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs. No
    endorsement by the original authors is implied. See Papers/arxiv-2410.02199/README.md.
-/

public import Papers.arxiv_2410_02199.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Order.PiLex

/-!
# Multi-Index Toeplitz Factorization, Lie Generation, and Generator Family Surjectivity

This module establishes the linear-algebraic and Lie-theoretic foundations of universality for the
deep Koopman-layered model of Hashimoto–Iwata (`arXiv:2410.02199v1`), strictly inside
`namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».lem_transitive`: transitivity of `GL(N, ℂ)` on nonzero vectors
  (`lem:transitive`).
- `Papers.«arxiv-2410.02199».lem_lie_algebra`, `lem_lie_algebra_nonempty`: characterization of
  `GL(N, ℂ)` as finite (and nonempty) products of matrix exponentials (`lem:lie_algebra`).
- `Papers.«arxiv-2410.02199».exists_toeplitz_prod_eq`: repaired multi-index Toeplitz factorization
  showing every `B : Matrix N N ℂ` over an arbitrary finite index set `N ⊂ ℤ^d` is a finite product
  of multi-index Toeplitz matrices (`prop:toeplitz`).
- `Papers.«arxiv-2410.02199».lem_toeplitz_diagonal`, `koopmanGenSet_eq_univ`,
  `zero_mem_koopmanGenSet_ne_univ`, `koopmanGenSet_eq_univ_iff`: surjectivity
  `T(N, ℂ) = ℂ^{N × N}` iff `0 ∉ N` (`lem:toeplitz_diagonal`).
- `Papers.«arxiv-2410.02199».prop_toeplitz_counterexample`: `3 × 3` zero-free counterexample
  refuting the literal factor-count bound `R = ⌊|N|/2⌋ + 1` in `prop:toeplitz`.

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 4 (L462–479) & Appendix A (L827–855): `exists_toeplitz_prod_eq` (`prop:toeplitz`),
  `lem_toeplitz_diagonal`, `koopmanGenSet_eq_univ_iff` (`lem:toeplitz_diagonal`),
  `lem_lie_algebra`, `lem_lie_algebra_nonempty` (`lem:lie_algebra`), `lem_transitive`
  (`lem:transitive`).

## Formalization notes

In `prop:toeplitz` (`arXiv:2410.02199v1`, L462–464), the literal factor-count bound
`R = ⌊|N|/2⌋ + 1` (quoted from 1D generic-rank bounds) fails for singular `3 × 3` matrices
(`R = 2`): `prop_toeplitz_counterexample` exhibits `B = E_{1,2} + E_{2,1}` on
`N = {![1], ![2], ![3]}` (`0 ∉ N`), which cannot be written as `A₁ * A₂` for Toeplitz `A₁, A₂`.
Allowing an arbitrary finite product length (`exists_toeplitz_prod_eq`) holds unconditionally for
all finite `N ⊂ ℤ^d` and all `B ∈ ℂ^{N × N}`, preserving `lem:toeplitz_diagonal` and
`thm:universality`. See `## Formalization Notes` in `Papers/arxiv-2410.02199/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_02199

open scoped BigOperators Matrix RightActions Topology
open Complex Filter MeasureTheory Set Submodule

/-! ### 1. Transitivity of `GL(N, ℂ)` and Exponential Generation -/

section TransitiveAndLie

private lemma exists_unit_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℂ) (j₀ : α) (hj₀ : v j₀ ≠ 0) :
    ∃ U : Matrix α α ℂ, IsUnit U ∧ U *ᵥ v = Pi.single j₀ 1 := by
  let D : Matrix α α ℂ := Matrix.diagonal fun i ↦ if i = j₀ then (v j₀)⁻¹ else 1
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    split_ifs with h
    · exact inv_ne_zero hj₀
    · exact one_ne_zero
  let w : α → ℂ := D *ᵥ v
  have hw_j₀ : w j₀ = 1 := by
    simp [w, D, Matrix.mulVec_diagonal, inv_mul_cancel₀ hj₀]
  let S : Matrix α α ℂ := Matrix.of fun i j ↦ if j = j₀ ∧ i ≠ j₀ then w i else 0
  have hS_sq : S * S = 0 := by
    ext i k
    simp only [Matrix.mul_apply, S, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = j₀
    · subst hm; simp
    · simp [hm]
  have h1S : IsUnit (1 - S) := by
    refine ⟨⟨1 - S, 1 + S, ?_, ?_⟩, rfl⟩
    · calc (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
        _ = 1 := by rw [hS_sq, sub_zero]
    · calc (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
        _ = 1 := by rw [hS_sq, sub_zero]
  refine ⟨(1 - S) * D, h1S.mul hD, ?_⟩
  rw [← Matrix.mulVec_mulVec]
  change (1 - S) *ᵥ w = Pi.single j₀ 1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, S, Matrix.of_apply]
  by_cases hi : i = j₀
  · subst hi
    have hsum0 : (∑ x : α, (if x = i ∧ i ≠ i then w i else 0) * w x) = 0 := by simp
    rw [hsum0, sub_zero, hw_j₀, Pi.single_eq_same]
  · have hsum : (∑ x : α, (if x = j₀ ∧ i ≠ j₀ then w i else 0) * w x) = w i * w j₀ := by
      refine (Finset.sum_eq_single j₀ ?_ (by simp)).trans ?_
      · intro b _ hb; simp [hb]
      · simp [hi]
    rw [hsum, hw_j₀, mul_one, sub_self, Pi.single_eq_of_ne hi]

/-- For any two nonzero vectors `u, v ∈ ℂ^N \ {0}`, there exists an invertible matrix
`A ∈ GL(N, ℂ)` such that `A *ᵥ v = u`. -/
theorem lem_transitive {d : ℕ} (N : Finset (Fin d → ℤ)) (u v : ↥N → ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : Matrix N N ℂ, IsUnit A ∧ A *ᵥ v = u := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  obtain ⟨U₁, hU₁, hUv⟩ := exists_unit_mulVec_single v j₀ hj₀
  obtain ⟨U₂, hU₂, hUu⟩ := exists_unit_mulVec_single u i₀ hi₀
  obtain ⟨u₂, rfl⟩ := hU₂
  let Q : Matrix N N ℂ := (1 : Matrix N N ℂ).submatrix (Equiv.swap i₀ j₀) id
  have hQ_unit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Q.det = Equiv.Perm.sign (Equiv.swap i₀ j₀) := by
      simpa [Q] using Matrix.det_permute (Equiv.swap i₀ j₀) (1 : Matrix N N ℂ)
    rw [hdet, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hQ_single : Q *ᵥ Pi.single j₀ (1 : ℂ) = Pi.single i₀ 1 := by
    ext k
    simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one]
    by_cases hk : k = i₀
    · subst hk; simp
    · have hswap : Equiv.swap i₀ j₀ k ≠ j₀ := by
        intro h
        apply hk
        have := congrArg (Equiv.swap i₀ j₀) h
        simpa using this
      simp [hk, hswap]
  let u₂inv : Matrix N N ℂ := (u₂⁻¹ : (Matrix N N ℂ)ˣ)
  refine ⟨u₂inv * Q * U₁, (Units.isUnit u₂⁻¹).mul hQ_unit |>.mul hU₁, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv, hQ_single, ← hUu,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private lemma exp_eq_one_add_of_sq_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {Z : Matrix α α ℂ} (hZ : Z ^ 2 = 0) :
    NormedSpace.exp Z = 1 + Z := by
  open scoped Matrix.Norms.L2Operator in
  have hpow : ∀ n : ℕ, 2 ≤ n → Z ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hZ, zero_mul]
  rw [NormedSpace.exp_eq_tsum ℂ]
  have hsum : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • Z ^ n) (1 + Z) := by
    have h01 : (∑ n ∈ ({0, 1} : Finset ℕ), (Nat.factorial n : ℂ)⁻¹ • Z ^ n) = 1 + Z := by
      simp
    rw [← h01]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hpow n (by omega), smul_zero]
  exact hsum.tsum_eq

/-- A matrix `A ∈ ℂ^{N × N}` is invertible (`IsUnit A`) if and only if it is a finite product of
matrix exponentials `(L.map NormedSpace.exp).prod`. -/
theorem lem_lie_algebra {d : ℕ} (N : Finset (Fin d → ℤ)) (A : Matrix N N ℂ) :
    IsUnit A ↔ ∃ L : List (Matrix N N ℂ), A = (L.map NormedSpace.exp).prod := by
  classical
  constructor
  · intro hA
    have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M ↦ ∃ L : List (Matrix N N ℂ), M = (L.map NormedSpace.exp).prod) A hdet ?_ ?_ ?_
    · intro D hD
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
      refine ⟨[Matrix.diagonal fun i ↦ Complex.log (D i)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (hD i (Finset.mem_univ i))]
    · intro t
      let Z : Matrix N N ℂ := Matrix.single t.i t.j t.c
      have hZ : Z ^ 2 = 0 := by
        rw [sq]
        ext a b
        simp only [Z, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd (h2.1.trans h1.2.symm) t.hij
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      refine ⟨[Z], ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        exp_eq_one_add_of_sq_eq_zero hZ]
      rfl
    · rintro M₁ M₂ _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
      exact ⟨L₁ ++ L₂, by simp⟩
  · rintro ⟨L, rfl⟩
    induction L with
    | nil => simp
    | cons M Ms ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (Matrix.isUnit_exp M).mul ih

/-- Positive-length (`J ≥ 1`) equivalence form of `lem_lie_algebra` (`lem:lie_algebra`, L474). -/
theorem lem_lie_algebra_nonempty {d : ℕ} (N : Finset (Fin d → ℤ)) (A : Matrix N N ℂ) :
    IsUnit A ↔ ∃ L : List (Matrix N N ℂ), L ≠ [] ∧ A = (L.map NormedSpace.exp).prod := by
  rw [lem_lie_algebra]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨0 :: L, List.cons_ne_nil _ _, by simp [hL]⟩, fun ⟨L, _, hL⟩ ↦ ⟨L, hL⟩⟩

end TransitiveAndLie

/-! ### 2. Lie Algebra Generation by Multi-Index Toeplitz Matrices -/

section LieAlgebraGeneration

private def lieSubmoduleOfPred {α : Type*}
    (P : Matrix α α ℂ → Prop) (h0 : P 0) (hadd : ∀ {A B}, P A → P B → P (A + B))
    (hsmul : ∀ (c : ℂ) {A}, P A → P (c • A)) : Submodule ℂ (Matrix α α ℂ) :=
  { carrier := {A | P A}, zero_mem' := h0, add_mem' := hadd, smul_mem' := hsmul }

private lemma add_ne_add_of_lex_lt {d : ℕ} {x y u v : Fin d → ℤ}
    (h1 : toLex x ≤ toLex u) (h2 : toLex y < toLex v) : x + y ≠ u + v := by
  intro heq
  obtain ⟨k, hk_eq, hk_lt⟩ := h2
  rcases lt_or_eq_of_le h1 with ⟨i, hi_eq, hi_lt⟩ | h1_eq
  · rcases lt_trichotomy i k with hik | rfl | hki
    · have h := congrFun heq i; have hc : y i = v i := hk_eq i hik
      have ha : x i < u i := hi_lt; simp only [Pi.add_apply] at h; omega
    · have h := congrFun heq i; have ha : x i < u i := hi_lt
      have hc : y i < v i := hk_lt; simp only [Pi.add_apply] at h; omega
    · have h := congrFun heq k; have ha : x k = u k := hi_eq k hki
      have hc : y k < v k := hk_lt; simp only [Pi.add_apply] at h; omega
  · have hxu : x = u := congrArg ofLex h1_eq
    have h := congrFun heq k; have hc : y k < v k := hk_lt
    rw [hxu] at h; simp only [Pi.add_apply] at h; omega

private lemma single_mul_single_same {α : Type*} [Fintype α] [DecidableEq α] (i j k : α) :
    (Matrix.single i j (1 : ℂ)) * (Matrix.single j k 1) = Matrix.single i k 1 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hia : i = a <;> by_cases hkb : k = b <;> simp [hia, hkb]

private lemma single_mul_single_diff {α : Type*} [Fintype α] [DecidableEq α]
    {i j k l : α} (h : j ≠ k) :
    (Matrix.single i j (1 : ℂ)) * (Matrix.single k l 1) = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs with h1 h2
  · exact absurd (h1.2.trans h2.1.symm) h
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

private lemma mul_single_one_left {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (M : Matrix α α ℂ) (x y : α) :
    (Matrix.single a b (1 : ℂ) * M) x y = if x = a then M b y else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hxa : x = a <;> simp [hxa, Ne.symm]

private lemma mul_single_one_right {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (M : Matrix α α ℂ) (x y : α) :
    (M * Matrix.single a b (1 : ℂ)) x y = if y = b then M x a else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hyb : y = b <;> simp [hyb, Ne.symm]

private lemma exists_lex_extrema {d : ℕ} (N : Finset (Fin d → ℤ)) (hcard : 2 ≤ Fintype.card N) :
    ∃ nmin nmax : N, nmin ≠ nmax ∧
      (∀ x : N, toLex nmin.1 ≤ toLex x.1) ∧ (∀ x : N, toLex x.1 ≤ toLex nmax.1) := by
  let Slex : Finset (Lex (Fin d → ℤ)) := N.map toLex.toEmbedding
  have hScard : Slex.card = Fintype.card N := by simp [Slex, Fintype.card_coe]
  have hSne : Slex.Nonempty := Finset.card_pos.mp (by omega)
  let nmin : N := ⟨ofLex (Slex.min' hSne), by simpa [Slex] using Slex.min'_mem hSne⟩
  let nmax : N := ⟨ofLex (Slex.max' hSne), by simpa [Slex] using Slex.max'_mem hSne⟩
  refine ⟨nmin, nmax, ?_, fun x ↦ Slex.min'_le _ (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩),
    fun x ↦ Slex.le_max' _ (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
  intro heq
  have hmm : Slex.min' hSne = Slex.max' hSne := by
    simpa [nmin, nmax] using congrArg (toLex ∘ Subtype.val) heq
  have hle1 : Slex.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    le_antisymm ((Slex.le_max' a ha).trans (hmm.symm.trans_le (Slex.min'_le b hb)))
      ((Slex.le_max' b hb).trans (hmm.symm.trans_le (Slex.min'_le a ha)))
  omega

private lemma multiToeplitz_extreme_single {d : ℕ} (N : Finset (Fin d → ℤ))
    {nmin nmax : N} (hle_min : ∀ x : N, toLex nmin.1 ≤ toLex x.1)
    (hle_max : ∀ x : N, toLex x.1 ≤ toLex nmax.1) :
    multiToeplitz N (fun k ↦ if k = nmax.1 - nmin.1 then (1 : ℂ) else 0) =
        Matrix.single nmax nmin 1 ∧
      multiToeplitz N (fun k ↦ if k = nmin.1 - nmax.1 then (1 : ℂ) else 0) =
        Matrix.single nmin nmax 1 := by
  have hlt_min : ∀ {x : N}, x ≠ nmin → toLex nmin.1 < toLex x.1 := fun hx ↦
    lt_of_le_of_ne (hle_min _) fun h ↦ hx (Subtype.ext (congrArg ofLex h.symm))
  have hlt_max : ∀ {x : N}, x ≠ nmax → toLex x.1 < toLex nmax.1 := fun hx ↦
    lt_of_le_of_ne (hle_max _) fun h ↦ hx (Subtype.ext (congrArg ofLex h))
  refine ⟨?_, ?_⟩
  · ext x y; simp only [multiToeplitz_apply, Matrix.single_apply]
    by_cases hxy : nmax = x ∧ nmin = y
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · simp only [hxy, ↓reduceIte, ite_eq_right_iff]; intro h1; exfalso; apply hxy
      have hx : x = nmax := by
        by_contra hne
        refine add_ne_add_of_lex_lt (hle_min y) (hlt_max hne) (funext fun i ↦ ?_)
        have hi := congrFun h1 i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
      subst hx; exact ⟨rfl, Subtype.ext (sub_right_inj.mp h1).symm⟩
  · ext x y; simp only [multiToeplitz_apply, Matrix.single_apply]
    by_cases hxy : nmin = x ∧ nmax = y
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · simp only [hxy, ↓reduceIte, ite_eq_right_iff]; intro h1; exfalso; apply hxy
      have hx : x = nmin := by
        by_contra hne
        refine add_ne_add_of_lex_lt (hle_max y) (hlt_min hne) (funext fun i ↦ ?_)
        have hi := congrFun h1 i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
      subst hx; exact ⟨rfl, Subtype.ext (sub_right_inj.mp h1).symm⟩

private lemma lie_closure_of_isMultiToeplitz {d : ℕ} (N : Finset (Fin d → ℤ))
    (hcard : 2 ≤ Fintype.card N) (P : Matrix N N ℂ → Prop)
    (htoeplitz : ∀ {A : Matrix N N ℂ}, IsMultiToeplitz A → P A)
    (hadd : ∀ {A B}, P A → P B → P (A + B))
    (hsmul : ∀ (c : ℂ) {A}, P A → P (c • A))
    (hlie : ∀ {A B}, P A → P B → P (A * B - B * A)) :
    ∀ X : Matrix N N ℂ, P X := by
  classical
  let Lsub := lieSubmoduleOfPred P (htoeplitz isMultiToeplitz_zero) hadd hsmul
  obtain ⟨nmin, nmax, _, hle_min, hle_max⟩ := exists_lex_extrema N hcard
  have hlt_min : ∀ {x : N}, x ≠ nmin → toLex nmin.1 < toLex x.1 := fun hx ↦
    lt_of_le_of_ne (hle_min _) fun h ↦ hx (Subtype.ext (congrArg ofLex h.symm))
  have hlt_max : ∀ {x : N}, x ≠ nmax → toLex x.1 < toLex nmax.1 := fun hx ↦
    lt_of_le_of_ne (hle_max _) fun h ↦ hx (Subtype.ext (congrArg ofLex h))
  let T : (Fin d → ℤ) → Matrix N N ℂ := fun m ↦ multiToeplitz N (fun k ↦ if k = m then 1 else 0)
  have hT_mem : ∀ m, T m ∈ Lsub := fun m ↦ htoeplitz (isMultiToeplitz_multiToeplitz N _)
  obtain ⟨hE_max_min, hE_min_max⟩ := multiToeplitz_extreme_single N hle_min hle_max
  have hmem_max_min : Matrix.single nmax nmin (1 : ℂ) ∈ Lsub := hE_max_min ▸ hT_mem _
  have hmem_min_max : Matrix.single nmin nmax (1 : ℂ) ∈ Lsub := hE_min_max ▸ hT_mem _
  let H : Matrix N N ℂ := Matrix.single nmax nmax (1 : ℂ) - Matrix.single nmin nmin 1
  have hH_mem : H ∈ Lsub := by
    have := hlie hmem_max_min hmem_min_max
    rwa [single_mul_single_same, single_mul_single_same] at this
  have h_row_max : ∀ k : N, k ≠ nmax → Matrix.single nmax k (1 : ℂ) ∈ Lsub := by
    intro k hk_max
    by_cases hk_min : k = nmin
    · subst hk_min; exact hmem_max_min
    · have hsum_eq : (H * T (nmax.1 - k.1) - T (nmax.1 - k.1) * H) +
          (Matrix.single nmax nmin (1 : ℂ) * T (nmin.1 - k.1) -
            T (nmin.1 - k.1) * Matrix.single nmax nmin 1) = (2 : ℂ) • Matrix.single nmax k 1 := by
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, H,
          Matrix.sub_mul, Matrix.mul_sub, mul_single_one_left, mul_single_one_right]
        have hz1 : T (nmax.1 - k.1) nmin y = 0 := by
          simp only [T, multiToeplitz_apply, ite_eq_right_iff]; intro heq; exfalso
          refine add_ne_add_of_lex_lt (hle_min y) (hlt_max hk_max) (funext fun i ↦ ?_)
          have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
        have hz4 : T (nmax.1 - k.1) x nmax = 0 := by
          simp only [T, multiToeplitz_apply, ite_eq_right_iff]; intro heq; exfalso
          refine add_ne_add_of_lex_lt (hle_max x) (hlt_max hk_max) (funext fun i ↦ ?_)
          have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
        have hTc : T (nmin.1 - k.1) x nmax = T (nmax.1 - k.1) x nmin := by
          simp only [T, multiToeplitz_apply]; congr 1
          refine propext ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
            (have hi := congrFun h i; simp only [Pi.sub_apply] at hi ⊢; omega)
        have hT1 : T (nmax.1 - k.1) nmax y = if y = k then 1 else 0 := by
          simp only [T, multiToeplitz_apply, sub_right_inj, Subtype.val_inj]
        have hT2 : T (nmin.1 - k.1) nmin y = if y = k then 1 else 0 := by
          simp only [T, multiToeplitz_apply, sub_right_inj, Subtype.val_inj]
        rw [hz1, hz4, hTc, hT1, hT2]; simp only [Matrix.single_apply]
        by_cases hx : x = nmax <;> by_cases hyk : y = k <;> by_cases hym : y = nmin <;>
          simp [hx, hyk, hym, hk_min, Ne.symm] <;> ring
      have h2 := Lsub.add_mem (hlie hH_mem (hT_mem (nmax.1 - k.1)))
        (hlie hmem_max_min (hT_mem (nmin.1 - k.1)))
      rw [hsum_eq] at h2
      have hhalf := Lsub.smul_mem (2 : ℂ)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf
  have h_col_min : ∀ k : N, k ≠ nmin → Matrix.single k nmin (1 : ℂ) ∈ Lsub := by
    intro k hk_min
    let extra : Matrix N N ℂ := ∑ w : N, T (k.1 - nmin.1) nmax w • Matrix.single nmax w 1
    have hextra : extra ∈ Lsub := Lsub.sum_mem fun w _ ↦ by
      by_cases hw : w = nmax
      · subst hw
        have h0 : T (k.1 - nmin.1) w w = 0 := by
          simp only [T, multiToeplitz_apply, sub_self, ite_eq_right_iff]
          intro heq; exact absurd (Subtype.ext (eq_of_sub_eq_zero heq.symm)) hk_min
        rw [h0, zero_smul]; exact Lsub.zero_mem
      · exact Lsub.smul_mem _ (h_row_max w hw)
    have hdiff_eq : (H * T (k.1 - nmin.1) - T (k.1 - nmin.1) * H) - extra =
        Matrix.single k nmin 1 := by
      ext x y
      simp only [Matrix.sub_apply, H, Matrix.sub_mul, Matrix.mul_sub, mul_single_one_left,
        mul_single_one_right, extra, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      have hz2 : T (k.1 - nmin.1) nmin y = 0 := by
        simp only [T, multiToeplitz_apply, ite_eq_right_iff]; intro heq; exfalso
        refine add_ne_add_of_lex_lt (hle_min y) (hlt_min hk_min) (funext fun i ↦ ?_)
        have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
      have hz3 : T (k.1 - nmin.1) x nmax = 0 := by
        simp only [T, multiToeplitz_apply, ite_eq_right_iff]; intro heq; exfalso
        refine add_ne_add_of_lex_lt (hle_max x) (hlt_min hk_min) (funext fun i ↦ ?_)
        have hi := congrFun heq i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
      have hT1 : T (k.1 - nmin.1) x nmin = if x = k then 1 else 0 := by
        simp only [T, multiToeplitz_apply, sub_left_inj, Subtype.val_inj]
      have hsum_w : (∑ w : N, T (k.1 - nmin.1) nmax w * (if nmax = x ∧ w = y then 1 else 0)) =
          if x = nmax then T (k.1 - nmin.1) nmax y else 0 := by
        rw [Finset.sum_eq_single y (fun w _ hw ↦ by simp [hw]) (by simp)]
        by_cases hx : x = nmax <;> simp [hx, Ne.symm]
      rw [hz2, hz3, hT1, hsum_w, ite_self, ite_self, sub_zero, zero_sub, sub_neg_eq_add,
        add_sub_cancel_left]
      by_cases hxk : x = k
      · subst hxk; by_cases hym : y = nmin <;> simp [hym, Ne.symm]
      · by_cases hym : y = nmin <;> simp [hxk, hym, Ne.symm]
    exact hdiff_eq ▸ Lsub.sub_mem (hlie hH_mem (hT_mem _)) hextra
  have h_col_max : ∀ i : N, i ≠ nmax → Matrix.single i nmax (1 : ℂ) ∈ Lsub := fun i hi ↦ by
    by_cases him : i = nmin
    · subst him; exact hmem_min_max
    · have hbr := hlie (h_col_min i him) hmem_min_max
      rwa [single_mul_single_same, single_mul_single_diff (Ne.symm hi), sub_zero] at hbr
  have h_offdiag : ∀ i j : N, i ≠ j → Matrix.single i j (1 : ℂ) ∈ Lsub := fun i j hij ↦ by
    by_cases him : i = nmax
    · subst him; exact h_row_max j (Ne.symm hij)
    · by_cases hjm : j = nmax
      · subst hjm; exact h_col_max i him
      · have hbr := hlie (h_col_max i him) (h_row_max j hjm)
        rwa [single_mul_single_same, single_mul_single_diff (Ne.symm hij), sub_zero] at hbr
  have h_diag_diff : ∀ i : N, Matrix.single i i (1 : ℂ) - Matrix.single nmin nmin 1 ∈ Lsub := by
    intro i
    by_cases hi : i = nmin
    · subst hi; rw [sub_self]; exact Lsub.zero_mem
    · have hbr := hlie (h_offdiag i nmin hi) (h_offdiag nmin i (Ne.symm hi))
      rwa [single_mul_single_same, single_mul_single_same] at hbr
  have h_single_diag : Matrix.single nmin nmin (1 : ℂ) ∈ Lsub := by
    have hsum : (∑ i : N, (Matrix.single i i (1 : ℂ) - Matrix.single nmin nmin 1)) =
        (1 : Matrix N N ℂ) - (Fintype.card N : ℂ) • Matrix.single nmin nmin 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      congr 1; ext a b; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun m _ hm ↦ by simp [hm]) (by simp)]
      by_cases hab : a = b <;> simp [hab]
    have hmem_sum := Lsub.sum_mem fun i (_ : i ∈ Finset.univ) ↦ h_diag_diff i
    rw [hsum] at hmem_sum
    have hcard_mem := Lsub.sub_mem (htoeplitz isMultiToeplitz_one) hmem_sum
    rw [sub_sub_cancel] at hcard_mem
    have hinv := Lsub.smul_mem (Fintype.card N : ℂ)⁻¹ hcard_mem
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul] at hinv
  have h_all_single : ∀ i j : N, Matrix.single i j (1 : ℂ) ∈ Lsub := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [sub_add_cancel] using Lsub.add_mem (h_diag_diff i) h_single_diag
    · exact h_offdiag i j hij
  intro X
  have hX : X = ∑ i : N, ∑ j : N, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [← show X ∈ Lsub ↔ P X from Iff.rfl, hX]
  exact Lsub.sum_mem fun i _ ↦ Lsub.sum_mem fun j _ ↦ Lsub.smul_mem (X i j) (h_all_single i j)

end LieAlgebraGeneration

/-! ### 3. Multi-Index Toeplitz Factorization (`exists_toeplitz_prod_eq`) -/

section ToeplitzFactorization
open scoped Matrix.Norms.L2Operator

private def toeplitzProdSet {d : ℕ} (N : Finset (Fin d → ℤ)) : Set (Matrix N N ℂ) :=
  {M | ∃ L : List (Matrix N N ℂ), (∀ A ∈ L, IsMultiToeplitz A) ∧ M = L.prod}

private lemma one_mem_toeplitzProdSet {d : ℕ} (N : Finset (Fin d → ℤ)) :
    (1 : Matrix N N ℂ) ∈ toeplitzProdSet N := ⟨[], by simp, by simp⟩

private lemma mem_toeplitzProdSet_of_isMultiToeplitz {d : ℕ} {N : Finset (Fin d → ℤ)}
    {A : Matrix N N ℂ} (hA : IsMultiToeplitz A) : A ∈ toeplitzProdSet N :=
  ⟨[A], by simp [hA], by simp⟩

private lemma mul_mem_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)} {M₁ M₂ : Matrix N N ℂ}
    (h₁ : M₁ ∈ toeplitzProdSet N) (h₂ : M₂ ∈ toeplitzProdSet N) : M₁ * M₂ ∈ toeplitzProdSet N := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩; rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, fun A hA ↦ ?_, by simp⟩
  rcases List.mem_append.mp hA with h | h
  · exact hL₁ A h
  · exact hL₂ A h

private lemma pow_mem_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)} {M : Matrix N N ℂ}
    (hM : M ∈ toeplitzProdSet N) : ∀ m : ℕ, M ^ m ∈ toeplitzProdSet N
  | 0 => by simpa using one_mem_toeplitzProdSet N
  | m + 1 => by rw [pow_succ]; exact mul_mem_toeplitzProdSet (pow_mem_toeplitzProdSet hM m) hM

private lemma mul_mem_closure_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)}
    {M₁ M₂ : Matrix N N ℂ} (h₁ : M₁ ∈ closure (toeplitzProdSet N))
    (h₂ : M₂ ∈ closure (toeplitzProdSet N)) : M₁ * M₂ ∈ closure (toeplitzProdSet N) := by
  have hmem : (M₁, M₂) ∈ closure (toeplitzProdSet N ×ˢ toeplitzProdSet N) := by
    rw [closure_prod_eq]; exact ⟨h₁, h₂⟩
  refine closure_minimal ?_ isClosed_closure
    (image_closure_subset_closure_image continuous_mul ⟨(M₁, M₂), hmem, rfl⟩)
  rintro _ ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩; exact subset_closure (mul_mem_toeplitzProdSet hA hB)

private lemma pow_mem_closure_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)} {M : Matrix N N ℂ}
    (hM : M ∈ closure (toeplitzProdSet N)) : ∀ m : ℕ, M ^ m ∈ closure (toeplitzProdSet N)
  | 0 => subset_closure (one_mem_toeplitzProdSet N)
  | m + 1 => by
    rw [pow_succ]; exact mul_mem_closure_toeplitzProdSet (pow_mem_closure_toeplitzProdSet hM m) hM

private lemma norm_one_matrix_le {d : ℕ} (N : Finset (Fin d → ℤ)) : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le

private lemma norm_pow_matrix_le {d : ℕ} {N : Finset (Fin d → ℤ)} (Z : Matrix N N ℂ) :
    ∀ k : ℕ, ‖Z ^ k‖ ≤ ‖Z‖ ^ k
  | 0 => by simpa using norm_one_matrix_le N
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_matrix_le Z k) (norm_nonneg _))

private lemma norm_pow_sub_pow_le {d : ℕ} {N : Finset (Fin d → ℤ)}
    (u v : Matrix N N ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hR : 0 ≤ R) :
    ∀ k : ℕ, ‖u ^ k - v ^ k‖ ≤ k * R ^ (k - 1) * ‖u - v‖
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := norm_pow_sub_pow_le u v R hu hv hR (k + 1)
    rw [show u ^ (k + 2) - v ^ (k + 2) = u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1) by
      simp only [pow_succ']; noncomm_ring]
    calc ‖u * (u ^ (k + 1) - v ^ (k + 1)) + (u - v) * v ^ (k + 1)‖
        ≤ ‖u‖ * ‖u ^ (k + 1) - v ^ (k + 1)‖ + ‖u - v‖ * ‖v‖ ^ (k + 1) :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_pow_matrix_le v _) (norm_nonneg _))))
      _ ≤ R * ((↑(k + 1) : ℝ) * R ^ k * ‖u - v‖) + ‖u - v‖ * R ^ (k + 1) :=
          add_le_add (mul_le_mul hu ih (norm_nonneg _) hR)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (norm_nonneg _))
      _ = (↑(k + 2) : ℝ) * R ^ (k + 1) * ‖u - v‖ := by push_cast; ring

private lemma norm_exp_sub_sum_range_le {d : ℕ} {N : Finset (Fin d → ℤ)}
    (Z : Matrix N N ℂ) (k : ℕ) :
    ‖NormedSpace.exp Z - ∑ j ∈ Finset.range k, (Nat.factorial j : ℂ)⁻¹ • Z ^ j‖ ≤
      ‖Z‖ ^ k * Real.exp ‖Z‖ := by
  let f : ℕ → Matrix N N ℂ := fun j ↦ (Nat.factorial j : ℂ)⁻¹ • Z ^ j
  have hnorm_summ : Summable (fun j ↦ ‖f j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      dsimp only [f]
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_pow_matrix_le Z j) (by positivity))
      (Real.summable_pow_div_factorial ‖Z‖)
  rw [NormedSpace.exp_eq_tsum ℂ]
  change ‖(∑' j : ℕ, f j) - ∑ j ∈ Finset.range k, f j‖ ≤ ‖Z‖ ^ k * Real.exp ‖Z‖
  rw [← Summable.sum_add_tsum_nat_add k hnorm_summ.of_norm, add_sub_cancel_left]
  have hsumm : Summable (fun m : ℕ ↦ ‖f (m + k)‖) := (summable_nat_add_iff k).mpr hnorm_summ
  calc ‖∑' m : ℕ, f (m + k)‖
      ≤ ∑' m : ℕ, ‖f (m + k)‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' m : ℕ, ‖Z‖ ^ k * (‖Z‖ ^ m / (Nat.factorial m : ℝ)) := by
        refine hsumm.tsum_le_tsum (fun m ↦ ?_)
          ((Real.summable_pow_div_factorial ‖Z‖).mul_left (‖Z‖ ^ k))
        dsimp only [f]
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        have hfac : (Nat.factorial m : ℝ) ≤ Nat.factorial (m + k) := by
          exact_mod_cast Nat.factorial_le (Nat.le_add_right m k)
        have hpow : ‖Z ^ (m + k)‖ ≤ ‖Z‖ ^ k * ‖Z‖ ^ m := by
          rw [add_comm, pow_add]
          exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_matrix_le Z k)
            (norm_pow_matrix_le Z m) (norm_nonneg _) (by positivity))
        exact (mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)) hfac) hpow
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = ‖Z‖ ^ k * Real.exp ‖Z‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma norm_exp_sub_one_le_of_le_one {d : ℕ} {N : Finset (Fin d → ℤ)}
    {Z : Matrix N N ℂ} (hZ : ‖Z‖ ≤ 1) : ‖NormedSpace.exp Z - 1‖ ≤ Real.exp 1 * ‖Z‖ := by
  have h1 := norm_exp_sub_sum_range_le Z 1
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul, pow_one] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hZ) (norm_nonneg _)).trans_eq
    (mul_comm _ _))

private lemma norm_exp_sub_linear_le {d : ℕ} {N : Finset (Fin d → ℤ)}
    {Z : Matrix N N ℂ} (hZ : ‖Z‖ ≤ 1) : ‖NormedSpace.exp Z - (1 + Z)‖ ≤ Real.exp 1 * ‖Z‖ ^ 2 := by
  have h2 := norm_exp_sub_sum_range_le Z 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
    pow_one] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hZ) (by positivity)).trans_eq
    (mul_comm _ _))

private lemma norm_exp_le_one_add_of_le_one {d : ℕ} {N : Finset (Fin d → ℤ)}
    {Z : Matrix N N ℂ} (hZ : ‖Z‖ ≤ 1) : ‖NormedSpace.exp Z‖ ≤ 1 + Real.exp 1 * ‖Z‖ := by
  calc ‖NormedSpace.exp Z‖ = ‖(1 : Matrix N N ℂ) + (NormedSpace.exp Z - 1)‖ := by abel_nf
    _ ≤ 1 + Real.exp 1 * ‖Z‖ := (norm_add_le _ _).trans
        (add_le_add (norm_one_matrix_le N) (norm_exp_sub_one_le_of_le_one hZ))

private lemma exp_smul_inv_pow {d : ℕ} {N : Finset (Fin d → ℤ)}
    (Z : Matrix N N ℂ) {k : ℕ} (hk : k ≠ 0) :
    NormedSpace.exp ((k : ℂ)⁻¹ • Z) ^ k = NormedSpace.exp Z := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul]

private lemma tendsto_const_div_succ (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c / (m + 1 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv, mul_zero] using h1.const_mul c

private lemma eventually_norm_smul_inv_le_one {d : ℕ} {N : Finset (Fin d → ℤ)}
    (Z : Matrix N N ℂ) : ∀ᶠ m : ℕ in atTop, ‖((m + 1 : ℕ) : ℂ)⁻¹ • Z‖ ≤ 1 :=
  ((tendsto_const_div_succ ‖Z‖).eventually (ge_mem_nhds zero_lt_one)).mono fun m hm ↦ by
    rwa [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, Nat.cast_add, Nat.cast_one]

private lemma tendsto_exp_smul_inv_one {d : ℕ} {N : Finset (Fin d → ℤ)} (Z : Matrix N N ℂ) :
    Tendsto (fun m : ℕ ↦ NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ • Z)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_norm_smul_inv_le_one Z).mono fun m hm ↦ (norm_exp_sub_one_le_of_le_one hm).trans_eq
      (by rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, Nat.cast_add, Nat.cast_one]
          ring)) (tendsto_const_div_succ (Real.exp 1 * ‖Z‖))

private lemma tendsto_pow_of_approx_one_add {d : ℕ} {N : Finset (Fin d → ℤ)}
    (u : ℕ → Matrix N N ℂ) (Z : Matrix N N ℂ) {K : ℝ} (hK : 0 ≤ K)
    (happrox : ∀ᶠ m : ℕ in atTop,
      ‖u m - (1 + ((m + 1 : ℕ) : ℂ)⁻¹ • Z)‖ ≤ K / (m + 1 : ℝ) ^ 2) :
    Tendsto (fun m ↦ u m ^ (m + 1)) atTop (𝓝 (NormedSpace.exp Z)) := by
  let p : ℕ → ℕ := fun m ↦ m + 1
  let v : ℕ → Matrix N N ℂ := fun m ↦ NormedSpace.exp (((p m : ℕ) : ℂ)⁻¹ • Z)
  let C : ℝ := Real.exp 1 * ‖Z‖ + K
  have hC : 0 ≤ C := by positivity
  have hnorm_smul : ∀ m, ‖((p m : ℕ) : ℂ)⁻¹ • Z‖ = ‖Z‖ / (p m : ℝ) := fun m ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun m : ℕ ↦ Real.exp C * ((K + Real.exp 1 * ‖Z‖ ^ 2) / (m + 1 : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_div_succ (K + Real.exp 1 * ‖Z‖ ^ 2)).const_mul (Real.exp C)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((happrox.and (eventually_norm_smul_inv_le_one Z)).mono fun m ⟨hm, hZ1⟩ ↦ ?_) hlim0
  rw [← exp_smul_inv_pow Z (Nat.succ_ne_zero m)]
  have hp_pos : (0 : ℝ) < p m := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hp1 : (1 : ℝ) ≤ p m := by exact_mod_cast Nat.succ_pos m
  have hm' : ‖u m - (1 + ((p m : ℕ) : ℂ)⁻¹ • Z)‖ ≤ K / (p m : ℝ) ^ 2 := by simpa [p] using hm
  have hu_le : ‖u m‖ ≤ 1 + C / (p m : ℝ) := by
    have := div_le_div_of_nonneg_left hK hp_pos (by nlinarith : (p m : ℝ) ≤ (p m : ℝ) ^ 2)
    have h1 := norm_add_le (1 + ((p m : ℕ) : ℂ)⁻¹ • Z) (u m - (1 + ((p m : ℕ) : ℂ)⁻¹ • Z))
    rw [add_sub_cancel] at h1
    have h2 := norm_add_le (1 : Matrix N N ℂ) (((p m : ℕ) : ℂ)⁻¹ • Z); rw [hnorm_smul] at h2
    have := norm_one_matrix_le N
    have := div_le_div_of_nonneg_right ((one_mul ‖Z‖).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) (norm_nonneg Z))) hp_pos.le
    have : (Real.exp 1 * ‖Z‖) / (p m : ℝ) + K / (p m : ℝ) = C / (p m : ℝ) := by dsimp [C]; ring
    linarith
  have hv_le : ‖v m‖ ≤ 1 + C / (p m : ℝ) := by
    have h1 := norm_exp_le_one_add_of_le_one hZ1; rw [hnorm_smul] at h1
    have : 0 ≤ K / (p m : ℝ) := div_nonneg hK hp_pos.le
    have : Real.exp 1 * (‖Z‖ / (p m : ℝ)) + K / (p m : ℝ) = C / (p m : ℝ) := by dsimp [C]; ring
    dsimp only [v]; linarith
  have hpow : (1 + C / (p m : ℝ)) ^ (p m - 1) ≤ Real.exp C := by
    calc (1 + C / (p m : ℝ)) ^ (p m - 1)
        ≤ (Real.exp (C / (p m : ℝ))) ^ (p m - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C / (p m : ℝ))]) _
      _ = Real.exp ((p m - 1 : ℕ) * (C / (p m : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp C := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le (p m) 1) (div_nonneg hC hp_pos.le)).trans_eq
          (mul_div_cancel₀ C hp_pos.ne'))
  have hdiff : ‖u m - v m‖ ≤ (K + Real.exp 1 * ‖Z‖ ^ 2) / (p m : ℝ) ^ 2 := by
    have hlin := norm_exp_sub_linear_le hZ1; rw [hnorm_smul] at hlin
    have hsub := norm_sub_le (u m - (1 + ((p m : ℕ) : ℂ)⁻¹ • Z))
      (v m - (1 + ((p m : ℕ) : ℂ)⁻¹ • Z))
    rw [sub_sub_sub_cancel_right] at hsub
    have : K / (p m : ℝ) ^ 2 + Real.exp 1 * (‖Z‖ / (p m : ℝ)) ^ 2 =
        (K + Real.exp 1 * ‖Z‖ ^ 2) / (p m : ℝ) ^ 2 := by rw [div_pow]; ring
    linarith
  calc ‖u m ^ p m - v m ^ p m‖
      ≤ (p m : ℝ) * (1 + C / (p m : ℝ)) ^ (p m - 1) * ‖u m - v m‖ :=
        norm_pow_sub_pow_le (u m) (v m) (1 + C / (p m : ℝ)) hu_le hv_le (by positivity) (p m)
    _ ≤ (p m : ℝ) * Real.exp C * ((K + Real.exp 1 * ‖Z‖ ^ 2) / (p m : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hp_pos.le) hdiff (norm_nonneg _) (by positivity)
    _ = Real.exp C * ((K + Real.exp 1 * ‖Z‖ ^ 2) / (m + 1 : ℝ)) := by
        simp only [p, Nat.cast_add, Nat.cast_one]; field_simp

private lemma exp_mem_closure_of_isMultiToeplitz {d : ℕ} {N : Finset (Fin d → ℤ)}
    {X : Matrix N N ℂ} (hX : IsMultiToeplitz X) :
    NormedSpace.exp X ∈ closure (toeplitzProdSet N) :=
  mem_closure_of_tendsto (tendsto_pow_of_approx_one_add
    (fun m ↦ (1 : Matrix N N ℂ) + ((m + 1 : ℕ) : ℂ)⁻¹ • X) X le_rfl
    (Eventually.of_forall fun _ ↦ by simp))
    (Eventually.of_forall fun m ↦ pow_mem_toeplitzProdSet
      (mem_toeplitzProdSet_of_isMultiToeplitz (isMultiToeplitz_one.add (hX.smul _))) (m + 1))

private lemma exp_add_mem_closure_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)}
    {A B : Matrix N N ℂ}
    (hA : ∀ t : ℂ, NormedSpace.exp (t • A) ∈ closure (toeplitzProdSet N))
    (hB : ∀ t : ℂ, NormedSpace.exp (t • B) ∈ closure (toeplitzProdSet N)) :
    NormedSpace.exp (A + B) ∈ closure (toeplitzProdSet N) := by
  let u : ℕ → Matrix N N ℂ := fun m ↦
    NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ • A) * NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ • B)
  let K : ℝ := Real.exp 1 * ((1 + Real.exp 1) * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2) + ‖A‖ * ‖B‖
  have happrox : ∀ᶠ m : ℕ in atTop,
      ‖u m - (1 + ((m + 1 : ℕ) : ℂ)⁻¹ • (A + B))‖ ≤ K / (m + 1 : ℝ) ^ 2 :=
    ((eventually_norm_smul_inv_le_one A).and (eventually_norm_smul_inv_le_one B)).mono
      fun m ⟨hmA, hmB⟩ ↦ by
        let a := ((m + 1 : ℕ) : ℂ)⁻¹ • A
        let b := ((m + 1 : ℕ) : ℂ)⁻¹ • B
        let rA := NormedSpace.exp a - (1 + a)
        let rB := NormedSpace.exp b - (1 + b)
        have h_alg : u m - (1 + ((m + 1 : ℕ) : ℂ)⁻¹ • (A + B)) =
            rA * NormedSpace.exp b + (1 + a) * rB + a * b := by
          rw [smul_add]
          dsimp only [u, rA, rB]
          noncomm_ring
        have ha : ‖a‖ = ‖A‖ / (m + 1 : ℝ) := by
          simp only [a, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          norm_cast
        have hb : ‖b‖ = ‖B‖ / (m + 1 : ℝ) := by
          simp only [b, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          norm_cast
        have hrA : ‖rA‖ ≤ Real.exp 1 * (‖A‖ / (m + 1 : ℝ)) ^ 2 := by
          have := norm_exp_sub_linear_le hmA; rwa [ha] at this
        have hrB : ‖rB‖ ≤ Real.exp 1 * (‖B‖ / (m + 1 : ℝ)) ^ 2 := by
          have := norm_exp_sub_linear_le hmB; rwa [hb] at this
        have hexpB : ‖NormedSpace.exp b‖ ≤ 1 + Real.exp 1 := by
          have := norm_exp_le_one_add_of_le_one hmB
          have := mul_le_mul_of_nonneg_left hmB (Real.exp_pos 1).le; linarith
        have h1a : ‖1 + a‖ ≤ 2 := by
          have := norm_add_le (1 : Matrix N N ℂ) a
          have := norm_one_matrix_le N; linarith
        rw [h_alg]
        have t1 := norm_add_le (rA * NormedSpace.exp b + (1 + a) * rB) (a * b)
        have t2 := norm_add_le (rA * NormedSpace.exp b) ((1 + a) * rB)
        have t3 := (norm_mul_le rA (NormedSpace.exp b)).trans
          (mul_le_mul hrA hexpB (norm_nonneg _) (by positivity))
        have t4 := (norm_mul_le (1 + a) rB).trans
          (mul_le_mul h1a hrB (norm_nonneg _) (by positivity))
        have t5 : ‖a * b‖ ≤ (‖A‖ * ‖B‖) / (m + 1 : ℝ) ^ 2 :=
          (norm_mul_le a b).trans_eq (by rw [ha, hb, div_mul_div_comm, sq])
        have hid : Real.exp 1 * (‖A‖ / (m + 1 : ℝ)) ^ 2 * (1 + Real.exp 1) +
            2 * (Real.exp 1 * (‖B‖ / (m + 1 : ℝ)) ^ 2) + (‖A‖ * ‖B‖) / (m + 1 : ℝ) ^ 2 =
            K / (m + 1 : ℝ) ^ 2 := by
          dsimp [K]; rw [div_pow, div_pow]; ring
        linarith
  have htend := tendsto_pow_of_approx_one_add u (A + B) (by positivity) happrox
  exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall fun m ↦
    pow_mem_closure_toeplitzProdSet (mul_mem_closure_toeplitzProdSet (hA _) (hB _)) (m + 1))

private lemma isUnit_list_prod {α : Type*} [Monoid α] {l : List α}
    (hl : ∀ x ∈ l, IsUnit x) : IsUnit l.prod := by
  induction l with
  | nil => exact isUnit_one
  | cons a as ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private lemma isUnit_mem_closure_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)}
    (hcard : 2 ≤ Fintype.card N) {G : Matrix N N ℂ} (hG : IsUnit G) :
    G ∈ closure (toeplitzProdSet N) := by
  let Psub : Submodule ℂ (Matrix N N ℂ) :=
    lieSubmoduleOfPred (fun X ↦ ∀ t : ℂ, NormedSpace.exp (t • X) ∈ closure (toeplitzProdSet N))
      (fun _ ↦ by simp [subset_closure (one_mem_toeplitzProdSet N)])
      (fun hA hB t ↦ by
        rw [smul_add]
        exact exp_add_mem_closure_toeplitzProdSet
          (fun s ↦ by rw [smul_smul]; exact hA (s * t))
          (fun s ↦ by rw [smul_smul]; exact hB (s * t)))
      (fun c _ hA t ↦ by rw [smul_smul]; exact hA (t * c))
  have hclosed : IsClosed (Psub : Set (Matrix N N ℂ)) := Psub.isClosed_of_finiteDimensional
  have hlie : ∀ {A B : Matrix N N ℂ}, A ∈ Psub → B ∈ Psub → A * B - B * A ∈ Psub := by
    intro A B hA hB
    let t : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ)⁻¹
    let E : ℕ → Matrix N N ℂ := fun m ↦ NormedSpace.exp (t m • A)
    let Einv : ℕ → Matrix N N ℂ := fun m ↦ NormedSpace.exp ((-(t m)) • A)
    have hE_mul : ∀ m, E m * Einv m = 1 := fun m ↦ by
      dsimp only [E, Einv]
      rw [← Matrix.exp_add_of_commute (t m • A) ((-(t m)) • A)
        (by rw [neg_smul]; exact (Commute.refl _).neg_right)]
      simp [neg_smul]
    have hE_mul' : ∀ m, Einv m * E m = 1 := fun m ↦ by
      dsimp only [E, Einv]
      rw [← Matrix.exp_add_of_commute ((-(t m)) • A) (t m • A)
        (by rw [neg_smul]; exact (Commute.refl _).neg_left)]
      simp [neg_smul]
    let seq : ℕ → Matrix N N ℂ := fun m ↦ (t m)⁻¹ • (E m * B * Einv m - B)
    have hseq_mem : ∀ m, seq m ∈ Psub := fun m ↦ by
      let u : (Matrix N N ℂ)ˣ := ⟨E m, Einv m, hE_mul m, hE_mul' m⟩
      have hconj : E m * B * Einv m ∈ Psub := fun s ↦ by
        have hsmul : s • ((u : Matrix N N ℂ) * B * (u⁻¹ : (Matrix N N ℂ)ˣ)) =
            (u : Matrix N N ℂ) * (s • B) * (u⁻¹ : (Matrix N N ℂ)ˣ) := by
          rw [← smul_mul_assoc, ← mul_smul_comm]
        change NormedSpace.exp (s • ((u : Matrix N N ℂ) * B * (u⁻¹ : (Matrix N N ℂ)ˣ))) ∈
          closure (toeplitzProdSet N)
        rw [hsmul, Matrix.exp_units_conj u (s • B)]
        exact mul_mem_closure_toeplitzProdSet
          (mul_mem_closure_toeplitzProdSet (hA (t m)) (hB s)) (hA (-(t m)))
      exact Psub.smul_mem (t m)⁻¹ (Psub.sub_mem hconj hB)
    have htend : Tendsto seq atTop (𝓝 (A * B - B * A)) := by
      let rem : ℕ → Matrix N N ℂ := fun m ↦ (t m)⁻¹ • (E m - (1 + t m • A))
      have hrem_zero : Tendsto rem atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_norm_smul_inv_le_one A).mono fun m hm ↦ ?_)
          (tendsto_const_div_succ (Real.exp 1 * ‖A‖ ^ 2))
        have hlin := norm_exp_sub_linear_le hm
        have hpos : (0 : ℝ) < m + 1 := by positivity
        have hta : ‖t m • A‖ = ‖A‖ / (m + 1 : ℝ) := by
          simp only [t, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          norm_cast
        have htinv : ‖(t m)⁻¹‖ = (m + 1 : ℝ) := by
          simp only [t, inv_inv, Complex.norm_natCast]; norm_cast
        rw [hta] at hlin
        calc ‖rem m‖ = (m + 1 : ℝ) * ‖E m - (1 + t m • A)‖ := by
              rw [show rem m = (t m)⁻¹ • (E m - (1 + t m • A)) from rfl, norm_smul, htinv]
          _ ≤ (m + 1 : ℝ) * (Real.exp 1 * (‖A‖ / (m + 1 : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hlin hpos.le
          _ = Real.exp 1 * ‖A‖ ^ 2 / (m + 1 : ℝ) := by field_simp
      have hEinv_one : Tendsto Einv atTop (𝓝 1) := by
        simpa only [Einv, t, neg_smul, ← smul_neg] using tendsto_exp_smul_inv_one (-A)
      have hseq_eq : ∀ m, seq m = (rem m * B - B * rem m + (A * B - B * A)) * Einv m := fun m ↦ by
        have ht_ne : t m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        have hB1 : B = B * E m * Einv m := by rw [mul_assoc, hE_mul m, mul_one]
        have hsub : E m * B - B * E m =
            (E m - (1 + t m • A)) * B - B * (E m - (1 + t m • A)) +
              t m • (A * B - B * A) := by
          rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]; noncomm_ring
        calc seq m = (t m)⁻¹ • ((E m * B - B * E m) * Einv m) := by
              dsimp only [seq]; conv_lhs => rhs; rhs; rw [hB1]
              rw [← sub_mul]
          _ = ((t m)⁻¹ • (E m * B - B * E m)) * Einv m := (smul_mul_assoc _ _ _).symm
          _ = (rem m * B - B * rem m + (A * B - B * A)) * Einv m := by
              congr 1; rw [hsub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
                inv_mul_cancel₀ ht_ne, one_smul]
      have hlim : Tendsto (fun m ↦ (rem m * B - B * rem m + (A * B - B * A)) * Einv m)
          atTop (𝓝 (A * B - B * A)) := by
        simpa using (((hrem_zero.mul_const B).sub (hrem_zero.const_mul B)).add
          tendsto_const_nhds).mul hEinv_one
      exact hlim.congr fun m ↦ (hseq_eq m).symm
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
  have hexp_all : ∀ X : Matrix N N ℂ, X ∈ Psub :=
    lie_closure_of_isMultiToeplitz N hcard (fun X ↦ X ∈ Psub)
      (fun hA t ↦ exp_mem_closure_of_isMultiToeplitz (hA.smul t))
      (fun hA hB ↦ Psub.add_mem hA hB) (fun c _ hA ↦ Psub.smul_mem c hA) hlie
  obtain ⟨L, rfl⟩ := (lem_lie_algebra N G).mp hG
  clear hG
  induction L with
  | nil => simpa using subset_closure (one_mem_toeplitzProdSet N)
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem_closure_toeplitzProdSet (by simpa using hexp_all M 1) ih

private def toeplitzSubmodule {d : ℕ} (N : Finset (Fin d → ℤ)) : Submodule ℂ (Matrix N N ℂ) where
  carrier := {A | IsMultiToeplitz A}
  zero_mem' := isMultiToeplitz_zero
  add_mem' := IsMultiToeplitz.add
  smul_mem' := IsMultiToeplitz.smul

private lemma exists_unit_mem_interior_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)}
    (hcard : 2 ≤ Fintype.card N) :
    ∃ M : Matrix N N ℂ, IsUnit M ∧ M ∈ interior (toeplitzProdSet N) := by
  let 𝒯 := toeplitzSubmodule N
  let valCLM : 𝒯 →L[ℂ] Matrix N N ℂ := 𝒯.subtypeL
  let prodMap (K : ℕ) (x : Fin K → 𝒯) : Matrix N N ℂ :=
    ((List.finRange K).map fun j ↦ (x j).1).prod
  let diffMap (K : ℕ) (A : Fin K → 𝒯) : (Fin K → 𝒯) →L[ℂ] Matrix N N ℂ :=
    ∑ i : Fin K, (((List.finRange K).take i).map fun j ↦ (A j).1).prod •
      (valCLM.comp (ContinuousLinearMap.proj (R := ℂ) i)) <•
        (((List.finRange K).drop (Fin.succ i)).map fun j ↦ (A j).1).prod
  have hderiv : ∀ (K : ℕ) (A : Fin K → 𝒯),
      HasStrictFDerivAt (prodMap K) (diffMap K A) A := fun K A ↦ by
    let inc : (Fin K → 𝒯) →L[ℂ] (Fin K → Matrix N N ℂ) :=
      ContinuousLinearMap.pi fun j ↦ valCLM.comp (ContinuousLinearMap.proj (R := ℂ) j)
    have hcomp : HasStrictFDerivAt (fun x : Fin K → 𝒯 ↦ ((List.finRange K).map (inc x)).prod)
        ((∑ i : Fin K, (((List.finRange K).take i).map (inc A)).prod •
          ContinuousLinearMap.proj (R := ℂ) i <•
            (((List.finRange K).drop (Fin.succ i)).map (inc A)).prod).comp inc) A :=
      hasStrictFDerivAt_list_prod_finRange'.comp A inc.hasStrictFDerivAt
    refine hcomp.congr_fderiv ?_
    ext h
    simp [diffMap, inc, valCLM, ContinuousLinearMap.comp_apply]
  let good : Set ℕ := {r | ∃ (K : ℕ) (A : Fin K → 𝒯),
    (∀ j, IsUnit (A j).1) ∧ Module.finrank ℂ (LinearMap.range (diffMap K A).toLinearMap) = r}
  have hgood_ne : good.Nonempty := ⟨0, 0, Fin.elim0, fun j ↦ j.elim0, by
    have : LinearMap.range (diffMap 0 Fin.elim0).toLinearMap = ⊥ := by
      ext X; simp [diffMap]
    rw [this]; simp⟩
  have hgood_bdd : BddAbove good :=
    ⟨Module.finrank ℂ (Matrix N N ℂ), by
      rintro r ⟨K, A, _, rfl⟩; exact Submodule.finrank_le _⟩
  let rmax := sSup good
  have hrmax_mem : rmax ∈ good := Nat.sSup_mem hgood_ne hgood_bdd
  have hle_rmax : ∀ (K : ℕ) (A : Fin K → 𝒯), (∀ j, IsUnit (A j).1) →
      Module.finrank ℂ (LinearMap.range (diffMap K A).toLinearMap) ≤ rmax :=
    fun K A hA ↦ le_csSup hgood_bdd ⟨K, A, hA, rfl⟩
  have hlist_snoc : ∀ {n : ℕ} (f : Fin n → 𝒯) (y : 𝒯),
      (List.finRange (n + 1)).map (fun j ↦ ((Fin.snoc (α := fun _ ↦ 𝒯) f y j)).1) =
        ((List.finRange n).map fun j ↦ (f j).1) ++ [y.1] := by
    intro n f y
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun j _ ↦ ?_
      change (Fin.snoc (α := fun _ ↦ 𝒯) f y j.castSucc).1 = (f j).1
      rw [Fin.snoc_castSucc]
    · simp
  have hsnoc : ∀ {K : ℕ} {A : Fin K → 𝒯} (hA : ∀ j, IsUnit (A j).1)
      (hmax : Module.finrank ℂ (LinearMap.range (diffMap K A).toLinearMap) = rmax)
      (g : 𝒯) (hg : IsUnit g.1),
      let A' : Fin (K + 1) → 𝒯 := Fin.snoc A g
      (∀ j, IsUnit (A' j).1) ∧
      Module.finrank ℂ (LinearMap.range (diffMap (K + 1) A').toLinearMap) = rmax ∧
      (∀ Z : 𝒯, prodMap K A * Z.1 ∈
        LinearMap.range (diffMap (K + 1) A').toLinearMap) ∧
      (LinearMap.range (diffMap (K + 1) A').toLinearMap =
        Submodule.map (LinearMap.mulRight ℂ g.1)
          (LinearMap.range (diffMap K A).toLinearMap)) := by
    intro K A hA hmax g hg A'
    have hA' : ∀ j, IsUnit (A' j).1 := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [A'] using hg
      · simpa [A'] using hA i
    have h_eval : ∀ (h : Fin K → 𝒯) (z : 𝒯),
        diffMap (K + 1) A' (Fin.snoc h z) = diffMap K A h * g.1 + prodMap K A * z.1 := by
      intro h z
      have hmap_snoc := hlist_snoc A g
      dsimp only [diffMap]
      rw [Fin.sum_univ_castSucc, add_apply, sum_apply, sum_apply, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htake : ((List.finRange (K + 1)).take (i.castSucc : ℕ)).map (fun j ↦ (A' j).1) =
            ((List.finRange K).take i).map (fun j ↦ (A j).1) := by
          rw [List.map_take, List.map_take, show A' = Fin.snoc A g from rfl, hmap_snoc,
            Fin.val_castSucc, List.take_append_of_le_length (by simp)]
        have hdrop : ((List.finRange (K + 1)).drop (Fin.succ i.castSucc : ℕ)).map
            (fun j ↦ (A' j).1) =
            (((List.finRange K).drop (Fin.succ i : ℕ)).map (fun j ↦ (A j).1)) ++ [g.1] := by
          rw [List.map_drop, List.map_drop, show A' = Fin.snoc A g from rfl, hmap_snoc,
            List.drop_append_of_le_length (by simp)]
          rfl
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          valCLM, Submodule.subtypeL_apply, Fin.snoc_castSucc, smul_eq_mul, op_smul_eq_mul]
        rw [htake, hdrop, List.prod_append, List.prod_singleton]
        noncomm_ring
      · have htake : ((List.finRange (K + 1)).take (Fin.last K : ℕ)).map (fun j ↦ (A' j).1) =
            (List.finRange K).map (fun j ↦ (A j).1) := by
          rw [List.map_take, show A' = Fin.snoc A g from rfl, hmap_snoc, Fin.val_last,
            List.take_left' (by simp)]
        have hdrop : ((List.finRange (K + 1)).drop (Fin.succ (Fin.last K) : ℕ)) = [] := by simp
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          valCLM, Submodule.subtypeL_apply, Fin.snoc_last, smul_eq_mul, op_smul_eq_mul, htake,
          hdrop, List.map_nil, List.prod_nil, mul_one, prodMap]
    let W := LinearMap.range (diffMap K A).toLinearMap
    let W' := LinearMap.range (diffMap (K + 1) A').toLinearMap
    have hle_sub : Submodule.map (LinearMap.mulRight ℂ g.1) W ≤ W' := by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨Fin.snoc h 0, ?_⟩
      change diffMap (K + 1) A' (Fin.snoc h 0) = diffMap K A h * g.1
      rw [h_eval h 0]; simp
    obtain ⟨ug, hug⟩ := hg
    let mulEqv : Matrix N N ℂ ≃ₗ[ℂ] Matrix N N ℂ :=
      { toLinearMap := LinearMap.mulRight ℂ g.1
        invFun := fun X ↦ X * (ug⁻¹ : (Matrix N N ℂ)ˣ).1
        left_inv := fun X ↦ by dsimp; rw [← hug, mul_assoc, Units.mul_inv, mul_one]
        right_inv := fun X ↦ by dsimp; rw [← hug, mul_assoc, Units.inv_mul, mul_one] }
    have hfin_eq : Module.finrank ℂ (Submodule.map (LinearMap.mulRight ℂ g.1) W) = rmax := by
      have h1 : Module.finrank ℂ (Submodule.map (mulEqv : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) W) =
          Module.finrank ℂ W := LinearEquiv.finrank_map_eq mulEqv W
      exact h1.trans hmax
    have hW'_le : Module.finrank ℂ W' ≤ rmax := hle_rmax (K + 1) A' hA'
    have hW'_eq : Submodule.map (LinearMap.mulRight ℂ g.1) W = W' :=
      Submodule.eq_of_le_of_finrank_le hle_sub (by rw [hfin_eq]; exact hW'_le)
    refine ⟨hA', ?_, fun Z ↦ ⟨Fin.snoc 0 Z, ?_⟩, hW'_eq.symm⟩
    · change Module.finrank ℂ W' = rmax; rw [← hW'_eq, hfin_eq]
    · change diffMap (K + 1) A' (Fin.snoc 0 Z) = prodMap K A * Z.1
      rw [h_eval 0 Z]; simp
  obtain ⟨K, A, hA, hmax⟩ := hrmax_mem
  let M : Matrix N N ℂ := prodMap K A
  have hM_unit : IsUnit M := by
    change IsUnit ((List.finRange K).map fun j ↦ (A j).1).prod
    refine isUnit_list_prod fun X hX ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX; exact hA j
  obtain ⟨uM, huM⟩ := hM_unit
  let W := LinearMap.range (diffMap K A).toLinearMap
  let U : Submodule ℂ (Matrix N N ℂ) := Submodule.comap (LinearMap.mulLeft ℂ M) W
  have hconj_in_U : ∀ (gs : List 𝒯), (∀ g ∈ gs, IsUnit g.1) → ∀ Z : 𝒯,
      (gs.map fun g ↦ g.1).prod * Z.1 * Ring.inverse (gs.map fun g ↦ g.1).prod ∈ U := by
    have hchain : ∀ (gs : List 𝒯), (∀ g ∈ gs, IsUnit g.1) →
        ∃ (K' : ℕ) (A' : Fin K' → 𝒯),
          (∀ j, IsUnit (A' j).1) ∧
          Module.finrank ℂ (LinearMap.range (diffMap K' A').toLinearMap) = rmax ∧
          prodMap K' A' = M * (gs.map fun g ↦ g.1).prod ∧
          LinearMap.range (diffMap K' A').toLinearMap =
            Submodule.map (LinearMap.mulRight ℂ (gs.map fun g ↦ g.1).prod) W := by
      intro gs hgs
      induction gs using List.reverseRecOn with
      | nil =>
        refine ⟨K, A, hA, hmax, by simp [M], ?_⟩
        ext X; simp [W]
      | append_singleton gs g ih =>
        obtain ⟨K₁, A₁, hA₁, hmax₁, hprod₁, hrange₁⟩ :=
          ih fun x hx ↦ hgs x (List.mem_append_left _ hx)
        have hg : IsUnit g.1 := hgs g (List.mem_append_right _ (List.mem_singleton_self g))
        obtain ⟨hA₂, hmax₂, _, hrange₂⟩ := hsnoc hA₁ hmax₁ g hg
        let A₂ : Fin (K₁ + 1) → 𝒯 := Fin.snoc A₁ g
        refine ⟨K₁ + 1, A₂, hA₂, hmax₂, ?_, ?_⟩
        · have h_snoc_prod : prodMap (K₁ + 1) A₂ = prodMap K₁ A₁ * g.1 := by
            simp only [prodMap, A₂, hlist_snoc A₁ g, List.prod_append, List.prod_singleton]
          rw [h_snoc_prod, hprod₁, List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton, mul_assoc]
        · rw [hrange₂, hrange₁, List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton]
          ext X
          simp only [Submodule.mem_map, LinearMap.mulRight_apply, exists_exists_and_eq_and,
            mul_assoc]
    intro gs hgs Z
    obtain ⟨K₁, A₁, hA₁, hmax₁, hprod₁, hrange₁⟩ := hchain gs hgs
    let g1 : 𝒯 := ⟨1, isMultiToeplitz_one⟩
    obtain ⟨_, _, hZmem, hrange₂⟩ := hsnoc hA₁ hmax₁ g1 isUnit_one
    have hZin := hZmem Z
    rw [hrange₂, hrange₁, hprod₁] at hZin
    rcases hZin with ⟨_, ⟨Y, hYW, rfl⟩, hEq⟩
    simp only [LinearMap.mulRight_apply, g1, mul_one] at hEq
    have hPunit : IsUnit (gs.map fun g ↦ g.1).prod :=
      isUnit_list_prod fun X hX ↦ by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hX; exact hgs g hg
    obtain ⟨uP, huP⟩ := hPunit
    change M * ((gs.map fun g ↦ g.1).prod * Z.1 * Ring.inverse (gs.map fun g ↦ g.1).prod) ∈ W
    rw [← huP, Ring.inverse_unit]
    have hEq' : Y * (uP : Matrix N N ℂ) = M * (uP : Matrix N N ℂ) * Z.1 := by
      simpa [huP, mul_assoc] using hEq
    have hY_eq : M * ((uP : Matrix N N ℂ) * Z.1 * (uP⁻¹ : (Matrix N N ℂ)ˣ).1) = Y := by
      calc M * ((uP : Matrix N N ℂ) * Z.1 * (uP⁻¹ : (Matrix N N ℂ)ˣ).1)
          = (M * (uP : Matrix N N ℂ) * Z.1) * (uP⁻¹ : (Matrix N N ℂ)ˣ).1 := by noncomm_ring
        _ = (Y * (uP : Matrix N N ℂ)) * (uP⁻¹ : (Matrix N N ℂ)ˣ).1 := by rw [← hEq']
        _ = Y := by rw [mul_assoc, Units.mul_inv, mul_one]
    rw [hY_eq]; exact hYW
  let U₀ : Submodule ℂ (Matrix N N ℂ) :=
    Submodule.span ℂ {Y | ∃ (gs : List 𝒯), (∀ g ∈ gs, IsUnit g.1) ∧ ∃ Z : 𝒯,
      Y = (gs.map fun g ↦ g.1).prod * Z.1 * Ring.inverse (gs.map fun g ↦ g.1).prod}
  have hU₀_le : U₀ ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨gs, hgs, Z, rfl⟩; exact hconj_in_U gs hgs Z)
  have h𝒯_le_U₀ : 𝒯 ≤ U₀ := fun Z hZ ↦ Submodule.subset_span ⟨[], by simp, ⟨Z, hZ⟩, by simp⟩
  have hU₀_conj : ∀ (g : 𝒯), IsUnit g.1 → ∀ Y ∈ U₀, g.1 * Y * Ring.inverse g.1 ∈ U₀ := by
    intro g hg Y hY
    obtain ⟨ug, hug⟩ := hg
    refine Submodule.span_induction (p := fun Y _ ↦ g.1 * Y * Ring.inverse g.1 ∈ U₀)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [mul_add, add_mul]; exact U₀.add_mem hx hy)
      (fun c x _ hx ↦ by
        rw [mul_smul_comm, smul_mul_assoc]; exact U₀.smul_mem c hx) hY
    rintro _ ⟨gs, hgs, Z, rfl⟩
    have hPunit : IsUnit (gs.map fun g ↦ g.1).prod :=
      isUnit_list_prod fun X hX ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hX; exact hgs x hx
    obtain ⟨uP, huP⟩ := hPunit
    have hinv : Ring.inverse ((g :: gs).map fun x ↦ x.1).prod =
        Ring.inverse (gs.map fun x ↦ x.1).prod * Ring.inverse g.1 := by
      simp only [List.map_cons, List.prod_cons, ← hug, ← huP]
      rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
        mul_inv_rev, Units.val_mul]
    have heq : g.1 * ((gs.map fun x ↦ x.1).prod * Z.1 * Ring.inverse (gs.map fun x ↦ x.1).prod) *
        Ring.inverse g.1 = ((g :: gs).map fun x ↦ x.1).prod * Z.1 *
          Ring.inverse ((g :: gs).map fun x ↦ x.1).prod := by
      rw [hinv]; simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [heq]
    refine Submodule.subset_span ⟨g :: gs, fun x hx ↦ ?_, Z, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨ug, hug⟩
    · exact hgs x hx'
  have hU₀_ad : ∀ {X : Matrix N N ℂ}, IsMultiToeplitz X → ∀ Y ∈ U₀, X * Y - Y * X ∈ U₀ := by
    intro X hX Y hY
    have hclosed : IsClosed (U₀ : Set (Matrix N N ℂ)) := U₀.isClosed_of_finiteDimensional
    let seq : ℕ → Matrix N N ℂ := fun m ↦
      (X * Y - Y * X) * Ring.inverse (1 + ((m + 1 : ℕ) : ℂ)⁻¹ • X)
    have htend : Tendsto seq atTop (𝓝 (X * Y - Y * X)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : Matrix N N ℂ) + ((m + 1 : ℕ) : ℂ)⁻¹ • X) atTop (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (tendsto_const_div_succ ‖X‖)
        rw [add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div,
          Nat.cast_add, Nat.cast_one]
      have hinv : Tendsto (fun m : ℕ ↦ Ring.inverse ((1 : Matrix N N ℂ) +
          ((m + 1 : ℕ) : ℂ)⁻¹ • X)) atTop (𝓝 1) := by
        have hc : Tendsto Ring.inverse (𝓝 (1 : Matrix N N ℂ)) (𝓝 1) := by
          simpa using (NormedRing.inverse_continuousAt (1 : (Matrix N N ℂ)ˣ)).tendsto
        exact hc.comp h1
      simpa [seq] using hinv.const_mul (X * Y - Y * X)
    have hev_mem : ∀ᶠ m : ℕ in atTop, seq m ∈ U₀ := by
      have ht := (tendsto_const_div_succ ‖X‖).eventually (gt_mem_nhds zero_lt_one)
      refine ht.mono fun m hm ↦ ?_
      let t : ℂ := ((m + 1 : ℕ) : ℂ)⁻¹
      have ht_ne : t ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      have hnorm_lt : ‖-(t • X)‖ < 1 := by
        rw [norm_neg, norm_smul, show ‖t‖ = ((m : ℝ) + 1)⁻¹ by
          simp only [t, norm_inv, Complex.norm_natCast]; norm_cast, inv_mul_eq_div]
        exact hm
      have hunit : IsUnit (1 + t • X) := by
        simpa [sub_neg_eq_add] using (Units.oneSub (-(t • X)) hnorm_lt).isUnit
      obtain ⟨ug, hug⟩ := hunit
      have hconj := hU₀_conj ⟨1 + t • X, isMultiToeplitz_one.add (hX.smul t)⟩ ⟨ug, hug⟩ Y hY
      have hdiff_mem : t⁻¹ • ((1 + t • X) * Y * Ring.inverse (1 + t • X) - Y) ∈ U₀ :=
        U₀.smul_mem t⁻¹ (U₀.sub_mem hconj hY)
      have heq_seq : t⁻¹ • ((1 + t • X) * Y * Ring.inverse (1 + t • X) - Y) = seq m := by
        have hY1 : Y = Y * (1 + t • X) * Ring.inverse (1 + t • X) := by
          rw [← hug, Ring.inverse_unit, mul_assoc, Units.mul_inv, mul_one]
        calc t⁻¹ • ((1 + t • X) * Y * Ring.inverse (1 + t • X) - Y)
            = t⁻¹ • (((1 + t • X) * Y - Y * (1 + t • X)) * Ring.inverse (1 + t • X)) := by
              conv_lhs => rhs; rhs; rw [hY1]
              rw [← sub_mul]
          _ = t⁻¹ • ((t • (X * Y - Y * X)) * Ring.inverse (1 + t • X)) := by
              congr 2; rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]; noncomm_ring
          _ = seq m := by rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      rwa [← heq_seq]
    exact hclosed.mem_of_tendsto htend hev_mem
  have hU₀_all : ∀ X : Matrix N N ℂ, X ∈ U₀ := by
    have hall := lie_closure_of_isMultiToeplitz N hcard
      (fun X ↦ X ∈ U₀ ∧ ∀ Y ∈ U₀, X * Y - Y * X ∈ U₀)
      (fun hX ↦ ⟨h𝒯_le_U₀ hX, fun Y hY ↦ hU₀_ad hX Y hY⟩)
      (fun {X₁ X₂} h₁ h₂ ↦ ⟨U₀.add_mem h₁.1 h₂.1, fun Y hY ↦ by
        rw [show (X₁ + X₂) * Y - Y * (X₁ + X₂) = (X₁ * Y - Y * X₁) + (X₂ * Y - Y * X₂) by
          noncomm_ring]
        exact U₀.add_mem (h₁.2 Y hY) (h₂.2 Y hY)⟩)
      (fun c {X₁} h₁ ↦ ⟨U₀.smul_mem c h₁.1, fun Y hY ↦ by
        rw [show (c • X₁) * Y - Y * (c • X₁) = c • (X₁ * Y - Y * X₁) by
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]]
        exact U₀.smul_mem c (h₁.2 Y hY)⟩)
      (fun {X₁ X₂} h₁ h₂ ↦ ⟨h₁.2 _ h₂.1, fun Y hY ↦ by
        rw [show (X₁ * X₂ - X₂ * X₁) * Y - Y * (X₁ * X₂ - X₂ * X₁) =
          (X₁ * (X₂ * Y - Y * X₂) - (X₂ * Y - Y * X₂) * X₁) -
            (X₂ * (X₁ * Y - Y * X₁) - (X₁ * Y - Y * X₁) * X₂) by noncomm_ring]
        exact U₀.sub_mem (h₁.2 _ (h₂.2 Y hY)) (h₂.2 _ (h₁.2 Y hY))⟩)
    exact fun X ↦ (hall X).1
  have hsurj : (diffMap K A).range = ⊤ := by
    ext Z
    simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    have hmemU : (uM⁻¹ : (Matrix N N ℂ)ˣ) * Z ∈ U := hU₀_le (hU₀_all _)
    have hmemW : M * ((uM⁻¹ : (Matrix N N ℂ)ˣ) * Z) ∈ W := hmemU
    rw [← huM, ← mul_assoc, Units.mul_inv, one_mul] at hmemW
    exact hmemW
  have hmap_nhds : Filter.map (prodMap K) (𝓝 A) = 𝓝 M :=
    (hderiv K A).map_nhds_eq_of_surj hsurj
  have hM_nhds : toeplitzProdSet N ∈ 𝓝 M := by
    rw [← hmap_nhds, Filter.mem_map]
    refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
    refine ⟨(List.finRange K).map fun j ↦ (x j).1, fun X hX ↦ ?_, rfl⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hX; exact (x j).2
  exact ⟨M, ⟨uM, huM⟩, mem_interior_iff_mem_nhds.mpr hM_nhds⟩

private lemma isUnit_mem_toeplitzProdSet {d : ℕ} {N : Finset (Fin d → ℤ)}
    (hcard : 2 ≤ Fintype.card N) {G : Matrix N N ℂ} (hG : IsUnit G) :
    G ∈ toeplitzProdSet N := by
  obtain ⟨M, hM_unit, hM_int⟩ := exists_unit_mem_interior_toeplitzProdSet hcard
  obtain ⟨uM, huM⟩ := hM_unit
  have hMinv_clos : (uM⁻¹ : (Matrix N N ℂ)ˣ).1 ∈ closure (toeplitzProdSet N) :=
    isUnit_mem_closure_toeplitzProdSet hcard (Units.isUnit uM⁻¹)
  have h1_int : (1 : Matrix N N ℂ) ∈ interior (toeplitzProdSet N) := by
    let V := interior (toeplitzProdSet N)
    have hV_open : IsOpen V := isOpen_interior
    let W₀ : Set (Matrix N N ℂ) := {X | IsUnit X ∧ Ring.inverse X ∈ V}
    have hW₀_open : IsOpen W₀ := by
      rw [isOpen_iff_mem_nhds]
      intro X ⟨⟨uX, huX⟩, hXV⟩
      have h1 : {Y : Matrix N N ℂ | IsUnit Y} ∈ 𝓝 X :=
        Units.isOpen.mem_nhds ⟨uX, huX⟩
      have h2 : Ring.inverse ⁻¹' V ∈ 𝓝 X := by
        have hc : ContinuousAt Ring.inverse X := huX ▸ NormedRing.inverse_continuousAt uX
        exact hc.preimage_mem_nhds (hV_open.mem_nhds hXV)
      exact Filter.inter_mem h1 h2
    have hMinv_mem : (uM⁻¹ : (Matrix N N ℂ)ˣ).1 ∈ W₀ := by
      refine ⟨Units.isUnit uM⁻¹, ?_⟩
      rw [Ring.inverse_unit, inv_inv, huM]
      exact hM_int
    obtain ⟨M', hM'W, hM'S⟩ := mem_closure_iff.mp hMinv_clos W₀ hW₀_open hMinv_mem
    obtain ⟨uM', huM'⟩ := hM'W.1
    have hM'inv_int : (uM'⁻¹ : (Matrix N N ℂ)ˣ).1 ∈ V := by
      simpa [← huM', Ring.inverse_unit] using hM'W.2
    have hmul_open : IsOpen ((M' * ·) '' V) := by
      let hhomeo : Homeomorph (Matrix N N ℂ) (Matrix N N ℂ) :=
        { toFun := fun X ↦ M' * X
          invFun := fun X ↦ (uM'⁻¹ : (Matrix N N ℂ)ˣ) * X
          left_inv := fun X ↦ by dsimp; rw [← huM', ← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun X ↦ by dsimp; rw [← huM', ← mul_assoc, Units.mul_inv, one_mul]
          continuous_toFun := continuous_const.mul continuous_id
          continuous_invFun := continuous_const.mul continuous_id }
      exact hhomeo.isOpenMap V hV_open
    have hsub : (M' * ·) '' V ⊆ toeplitzProdSet N := by
      rintro _ ⟨X, hXV, rfl⟩
      exact mul_mem_toeplitzProdSet hM'S (interior_subset hXV)
    have h1_in : (1 : Matrix N N ℂ) ∈ (M' * ·) '' V :=
      ⟨(uM'⁻¹ : (Matrix N N ℂ)ˣ), hM'inv_int, by dsimp; rw [← huM', Units.mul_inv]⟩
    exact interior_maximal hsub hmul_open h1_in
  have hexp_mem : ∀ X : Matrix N N ℂ, NormedSpace.exp X ∈ toeplitzProdSet N := by
    intro X
    obtain ⟨m, hm⟩ := ((tendsto_exp_smul_inv_one X).eventually
      (mem_interior_iff_mem_nhds.mp h1_int)).exists
    rw [← exp_smul_inv_pow X (Nat.succ_ne_zero m)]
    exact pow_mem_toeplitzProdSet hm (m + 1)
  obtain ⟨L, rfl⟩ := (lem_lie_algebra N G).mp hG
  clear hG
  induction L with
  | nil => simpa using one_mem_toeplitzProdSet N
  | cons X Xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem_toeplitzProdSet (hexp_mem X) ih

/-- Every complex matrix `B ∈ ℂ^{N × N}` indexed by an arbitrary finite subset `N ⊂ ℤ^d` can be
factorized as a finite product `B = L.prod` of multi-index Toeplitz matrices. -/
theorem exists_toeplitz_prod_eq {d : ℕ} (N : Finset (Fin d → ℤ)) (B : Matrix N N ℂ) :
    ∃ L : List (Matrix N N ℂ), (∀ A ∈ L, IsMultiToeplitz A) ∧ B = L.prod := by
  classical
  change B ∈ toeplitzProdSet N
  by_cases hcard0 : Fintype.card N = 0
  · have hEmpty : IsEmpty N := Fintype.card_eq_zero_iff.mp hcard0
    have hB1 : B = 1 := by ext i; exact hEmpty.elim i
    rw [hB1]; exact one_mem_toeplitzProdSet N
  by_cases hcard1 : Fintype.card N = 1
  · have hSub : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    refine mem_toeplitzProdSet_of_isMultiToeplitz fun n₁ l₁ n₂ l₂ _ ↦ ?_
    rw [hSub.elim n₁ n₂, hSub.elim l₁ l₂]
  have hcard2 : 2 ≤ Fintype.card N := by omega
  obtain ⟨L₁, L₂, D, hB⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec B
  have hU_mem : ∀ ts : List (Matrix.TransvectionStruct N ℂ),
      (ts.map Matrix.TransvectionStruct.toMatrix).prod ∈ toeplitzProdSet N := fun ts ↦ by
    refine isUnit_mem_toeplitzProdSet hcard2 (isUnit_list_prod fun M hM ↦ ?_)
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.TransvectionStruct.det]
    exact isUnit_one
  obtain ⟨nmin, nmax, hn_ne, hle_min, hle_max⟩ := exists_lex_extrema N hcard2
  let M₀ : Matrix N N ℂ :=
    1 + multiToeplitz N (fun k ↦ if k = nmax.1 - nmin.1 then 1 else 0) +
      multiToeplitz N (fun k ↦ if k = nmin.1 - nmax.1 then 1 else 0)
  have hM₀_toep : IsMultiToeplitz M₀ :=
    (isMultiToeplitz_one.add (isMultiToeplitz_multiToeplitz N _)).add
      (isMultiToeplitz_multiToeplitz N _)
  obtain ⟨hE1, hE2⟩ := multiToeplitz_extreme_single N hle_min hle_max
  have hM₀_eq : M₀ = 1 + Matrix.single nmax nmin (1 : ℂ) + Matrix.single nmin nmax 1 := by
    simp only [M₀, hE1, hE2]
  have hkill_max : Matrix.diagonal (fun j : N ↦ if j = nmax then (0 : ℂ) else 1) ∈
      toeplitzProdSet N := by
    have hunit_sub : ∀ {i j : N}, i ≠ j → IsUnit (1 - Matrix.single i j (1 : ℂ)) :=
      fun {i j} h ↦ by
        refine ⟨⟨1 - Matrix.single i j 1, 1 + Matrix.single i j 1, ?_, ?_⟩, rfl⟩ <;>
          exact (by noncomm_ring : _ = 1 - Matrix.single i j (1 : ℂ) * Matrix.single i j 1).trans
            (by rw [single_mul_single_diff h.symm, sub_zero])
    let UL : Matrix N N ℂ := 1 - Matrix.single nmax nmin 1
    let UR : Matrix N N ℂ := 1 - Matrix.single nmin nmax 1
    have hUL_unit : IsUnit UL := hunit_sub hn_ne.symm
    have hUR_unit : IsUnit UR := hunit_sub hn_ne
    have hprod_eq : UL * M₀ * UR =
        Matrix.diagonal fun j : N ↦ if j = nmax then (0 : ℂ) else 1 := by
      rw [hM₀_eq]
      have h1 : UL * (1 + Matrix.single nmax nmin (1 : ℂ) + Matrix.single nmin nmax 1) =
          1 + Matrix.single nmin nmax 1 - Matrix.single nmax nmax 1 := by
        dsimp [UL]
        calc (1 - Matrix.single nmax nmin (1 : ℂ)) *
              (1 + Matrix.single nmax nmin 1 + Matrix.single nmin nmax 1)
            = 1 + Matrix.single nmin nmax 1 -
                Matrix.single nmax nmin 1 * Matrix.single nmax nmin 1 -
                Matrix.single nmax nmin 1 * Matrix.single nmin nmax 1 := by noncomm_ring
          _ = 1 + Matrix.single nmin nmax 1 - Matrix.single nmax nmax 1 := by
              rw [single_mul_single_diff hn_ne, single_mul_single_same, sub_zero]
      rw [h1]
      have h2 : (1 + Matrix.single nmin nmax (1 : ℂ) - Matrix.single nmax nmax 1) * UR =
          1 - Matrix.single nmax nmax 1 := by
        dsimp [UR]
        calc (1 + Matrix.single nmin nmax (1 : ℂ) - Matrix.single nmax nmax 1) *
              (1 - Matrix.single nmin nmax 1)
            = 1 - Matrix.single nmax nmax 1 -
                Matrix.single nmin nmax 1 * Matrix.single nmin nmax 1 +
                Matrix.single nmax nmax 1 * Matrix.single nmin nmax 1 := by noncomm_ring
          _ = 1 - Matrix.single nmax nmax 1 := by
              rw [single_mul_single_diff (Ne.symm hn_ne), single_mul_single_diff (Ne.symm hn_ne),
                sub_zero, add_zero]
      rw [h2]
      ext x y
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; by_cases hx : x = nmax <;> simp [hx, Ne.symm]
      · simp [hxy, show ¬ (nmax = x ∧ nmax = y) by rintro ⟨rfl, rfl⟩; exact hxy rfl]
    rw [← hprod_eq]
    exact mul_mem_toeplitzProdSet
      (mul_mem_toeplitzProdSet (isUnit_mem_toeplitzProdSet hcard2 hUL_unit)
        (mem_toeplitzProdSet_of_isMultiToeplitz hM₀_toep))
      (isUnit_mem_toeplitzProdSet hcard2 hUR_unit)
  have hkill_any : ∀ i : N,
      Matrix.diagonal (fun j : N ↦ if j = i then (0 : ℂ) else 1) ∈ toeplitzProdSet N := by
    intro i
    let σ := Equiv.swap i nmax
    let P : Matrix N N ℂ := (1 : Matrix N N ℂ).submatrix σ id
    have hP_unit : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : P.det = Equiv.Perm.sign σ := by
        simpa [P] using Matrix.det_permute σ (1 : Matrix N N ℂ)
      rw [hdet, isUnit_iff_ne_zero]; exact Int.cast_ne_zero.mpr (Units.ne_zero _)
    have hconj : P * Matrix.diagonal (fun j : N ↦ if j = nmax then (0 : ℂ) else 1) * P =
        Matrix.diagonal (fun j : N ↦ if j = i then (0 : ℂ) else 1) := by
      ext x y
      simp only [Matrix.mul_apply, P, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (σ y)]
      · have hsy : σ (σ y) = y := Equiv.swap_apply_self i nmax y
        rw [hsy]
        simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (σ x) (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
        simp only [↓reduceIte, one_mul]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          by_cases hxi : x = i
          · subst hxi; simp [σ]
          · have hne : σ x ≠ nmax := fun h ↦ hxi (by simpa [σ] using congrArg σ h)
            simp [hxi, hne]
        · have hne : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
          simp [hxy, hne]
      · intro m _ hm
        have hne : σ m ≠ y := fun h ↦ hm (by simpa [σ] using congrArg σ h)
        simp [hne]
      · simp
    rw [← hconj]
    exact mul_mem_toeplitzProdSet
      (mul_mem_toeplitzProdSet (isUnit_mem_toeplitzProdSet hcard2 hP_unit) hkill_max)
      (isUnit_mem_toeplitzProdSet hcard2 hP_unit)
  have hdiag_mem : Matrix.diagonal D ∈ toeplitzProdSet N := by
    let D' : N → ℂ := fun i ↦ if D i = 0 then 1 else D i
    have hD'_unit : IsUnit (Matrix.diagonal D') := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      intro i _; dsimp [D']; split_ifs with h
      · exact one_ne_zero
      · exact h
    let zeros : List N := (Finset.univ.filter fun i : N ↦ D i = 0).toList
    have hzeros_prod :
        (zeros.map fun i ↦ Matrix.diagonal (fun j : N ↦ if j = i then (0 : ℂ) else 1)).prod =
        Matrix.diagonal (fun j : N ↦ if D j = 0 then (0 : ℂ) else 1) := by
      have hfold : ∀ (l : List N),
          (l.map fun i ↦ Matrix.diagonal (fun j : N ↦ if j = i then (0 : ℂ) else 1)).prod =
            Matrix.diagonal (fun j : N ↦ if j ∈ l then (0 : ℂ) else 1) := by
        intro l; induction l with
        | nil => ext x y; by_cases h : x = y <;> simp [h]
        | cons a ls ih =>
          simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
          congr 1; funext j; by_cases hja : j = a <;> by_cases hjl : j ∈ ls <;> simp [hja, hjl]
      rw [hfold]
      congr 1; funext j
      simp [zeros]
    have hD_eq : Matrix.diagonal D = Matrix.diagonal D' *
        (zeros.map fun i ↦ Matrix.diagonal (fun j : N ↦ if j = i then (0 : ℂ) else 1)).prod := by
      rw [hzeros_prod, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; dsimp [D']; by_cases h : D j = 0 <;> simp [h]
    rw [hD_eq]
    refine mul_mem_toeplitzProdSet (isUnit_mem_toeplitzProdSet hcard2 hD'_unit) ?_
    induction zeros with
    | nil => simpa using one_mem_toeplitzProdSet N
    | cons a ls ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_mem_toeplitzProdSet (hkill_any a) ih
  rw [hB]
  exact mul_mem_toeplitzProdSet (mul_mem_toeplitzProdSet (hU_mem L₁) hdiag_mem) (hU_mem L₂)

end ToeplitzFactorization

/-! ### 4. Generator Family Surjectivity and `3 × 3` Counterexample -/

section GeneratorFamilyAndCounterexample

/-- When `0 ∉ N`, every matrix `B ∈ ℂ^{N × N}` belongs to the generator family
`T(N, ℂ) = KoopmanGenSet d N`. -/
theorem lem_toeplitz_diagonal {d : ℕ} (N : Finset (Fin d → ℤ)) (hN : ∀ n ∈ N, n ≠ 0)
    (B : Matrix N N ℂ) :
    B ∈ KoopmanGenSet d N := by
  classical
  let pick : N → Fin d := fun l ↦
    Classical.choose (Function.ne_iff.mp (hN l.1 l.2))
  have hpick : ∀ l : N, l.1 (pick l) ≠ 0 := fun l ↦
    Classical.choose_spec (Function.ne_iff.mp (hN l.1 l.2))
  let C : Fin d → Matrix N N ℂ := fun k ↦
    Matrix.of fun n l ↦
      if pick l = k then B n l * (Complex.I * (l.1 k : ℂ))⁻¹ else 0
  have hfact : ∀ k : Fin d, ∃ L : List (Matrix N N ℂ),
      (∀ A ∈ L, IsMultiToeplitz A) ∧ C k = L.prod := fun k ↦
    exists_toeplitz_prod_eq N (C k)
  rw [koopmanGenSet_def]
  refine ⟨fun k ↦ Classical.choose (hfact k), fun k ↦ (Classical.choose_spec (hfact k)).1, ?_⟩
  ext n l
  simp only [Matrix.sum_apply]
  have hterm : ∀ k : Fin d,
      ((Classical.choose (hfact k)).prod * diagFreqMat d N k) n l =
        if pick l = k then B n l else 0 := fun k ↦ by
    rw [← (Classical.choose_spec (hfact k)).2, diagFreqMat_def, Matrix.mul_diagonal]
    simp only [C, Matrix.of_apply]
    split_ifs with hk
    · subst hk
      have hne : Complex.I * (l.1 (pick l) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (hpick l))
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · rw [zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (pick l) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp

/-- Equivalence form of `lem_toeplitz_diagonal`: when `0 ∉ N`, `KoopmanGenSet d N = Set.univ`. -/
theorem koopmanGenSet_eq_univ {d : ℕ} (N : Finset (Fin d → ℤ)) (hN : ∀ n ∈ N, n ≠ 0) :
    KoopmanGenSet d N = Set.univ :=
  Set.eq_univ_of_forall (lem_toeplitz_diagonal N hN)

/-- Sharpness of `0 ∉ N`: whenever `0 ∈ N`, the identity matrix does not lie in
`KoopmanGenSet d N` because every generator vanishes on column `0`. -/
theorem zero_mem_koopmanGenSet_ne_univ {d : ℕ} (N : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∈ N) :
    (1 : Matrix N N ℂ) ∉ KoopmanGenSet d N := by
  rw [koopmanGenSet_def]
  rintro ⟨A, _, h1⟩
  let z : N := ⟨0, h0⟩
  have hev := congrFun (congrFun h1 z) z
  simp only [Matrix.one_apply_eq, Matrix.sum_apply, diagFreqMat_def, Matrix.mul_diagonal] at hev
  have hzero : (∑ k : Fin d, (A k).prod z z * (Complex.I * ((z.1 k : ℤ) : ℂ))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [z]
  exact one_ne_zero (hzero ▸ hev)

/-- Necessary and sufficient characterization of `KoopmanGenSet d N = Set.univ`
(`lem:toeplitz_diagonal`): equality holds if and only if `0 ∉ N`. -/
theorem koopmanGenSet_eq_univ_iff {d : ℕ} (N : Finset (Fin d → ℤ)) :
    KoopmanGenSet d N = Set.univ ↔ (0 : Fin d → ℤ) ∉ N :=
  ⟨fun h h0 ↦ zero_mem_koopmanGenSet_ne_univ N h0 (h ▸ Set.mem_univ _),
    fun h0 ↦ koopmanGenSet_eq_univ N fun _ hn heq ↦ h0 (heq ▸ hn)⟩

/-- Counterexample refuting the universal factor-count bound `R = ⌊|N|/2⌋ + 1` in `prop:toeplitz`:
on the zero-free 1D consecutive set `N = {![1], ![2], ![3]}` (`|N| = 3`, `R = 2`), the singular
`3 × 3` matrix `B = E_{1,2} + E_{2,1}` is not a product `A₁ * A₂` of Toeplitz matrices. -/
theorem prop_toeplitz_counterexample :
    ∃ (N : Finset (Fin 1 → ℤ)) (B : Matrix N N ℂ),
      (∀ n ∈ N, n ≠ 0) ∧ N.card = 3 ∧
      ¬ ∃ A₁ A₂ : Matrix N N ℂ, IsMultiToeplitz A₁ ∧ IsMultiToeplitz A₂ ∧ A₁ * A₂ = B := by
  let v0 : Fin 1 → ℤ := ![1]
  let v1 : Fin 1 → ℤ := ![2]
  let v2 : Fin 1 → ℤ := ![3]
  have hv01 : v0 ≠ v1 := fun h ↦ by have := congrFun h 0; simp [v0, v1] at this
  have hv02 : v0 ≠ v2 := fun h ↦ by have := congrFun h 0; simp [v0, v2] at this
  have hv12 : v1 ≠ v2 := fun h ↦ by have := congrFun h 0; simp [v1, v2] at this
  let N : Finset (Fin 1 → ℤ) := {v0, v1, v2}
  let B : Matrix N N ℂ := Matrix.of fun i j ↦
    if (i.1 0 = 1 ∧ j.1 0 = 2) ∨ (i.1 0 = 2 ∧ j.1 0 = 1) then 1 else 0
  have hN0 : ∀ n ∈ N, n ≠ 0 := fun n hn h0 ↦ by
    have hz := congrFun h0 0
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · simp [v0] at hz
    · rcases Finset.mem_insert.mp hn' with rfl | hn''
      · simp [v1] at hz
      · rw [Finset.mem_singleton.mp hn''] at hz; simp [v2] at hz
  refine ⟨N, B, hN0, by simp [N, hv01, hv02, hv12], ?_⟩
  rintro ⟨A₁, A₂, hT₁, hT₂, hmul⟩
  let i0 : N := ⟨v0, by simp [N]⟩; let i1 : N := ⟨v1, by simp [N]⟩; let i2 : N := ⟨v2, by simp [N]⟩
  have huniv : (Finset.univ : Finset N) = {i0, i1, i2} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp x.2 with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · rcases Finset.mem_insert.mp hx with hx | hx
      · exact Or.inr (Or.inl (Subtype.ext hx))
      · exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp hx)))
  have hi01 : i0 ≠ i1 := fun h ↦ hv01 (congrArg Subtype.val h)
  have hi02 : i0 ≠ i2 := fun h ↦ hv02 (congrArg Subtype.val h)
  have hi12 : i1 ≠ i2 := fun h ↦ hv12 (congrArg Subtype.val h)
  have hsum3 : ∀ f : N → ℂ, (∑ m : N, f m) = f i0 + f i1 + f i2 := fun f ↦ by
    rw [huniv, Finset.sum_insert (by simp [hi01, hi02]),
      Finset.sum_insert (by simp [hi12]), Finset.sum_singleton, add_assoc]
  have hT_rel : ∀ {A : Matrix N N ℂ}, IsMultiToeplitz A →
      A i1 i1 = A i0 i0 ∧ A i2 i2 = A i0 i0 ∧ A i1 i2 = A i0 i1 ∧ A i2 i1 = A i1 i0 :=
    fun hT ↦ ⟨hT i1 i1 i0 i0 (by ext k; fin_cases k; simp [i0, i1, v0, v1]),
      hT i2 i2 i0 i0 (by ext k; fin_cases k; simp [i0, i2, v0, v2]),
      hT i1 i2 i0 i1 (by ext k; fin_cases k; simp [i0, i1, i2, v0, v1, v2]),
      hT i2 i1 i1 i0 (by ext k; fin_cases k; simp [i0, i1, i2, v0, v1, v2])⟩
  obtain ⟨ha01, ha02, ham1, hap1⟩ := hT_rel hT₁
  obtain ⟨hb01, hb02, hbm1, hbp1⟩ := hT_rel hT₂
  let a0 := A₁ i0 i0; let am1 := A₁ i0 i1; let am2 := A₁ i0 i2
  let a1 := A₁ i1 i0; let a2 := A₁ i2 i0
  let b0 := A₂ i0 i0; let bm1 := A₂ i0 i1; let bm2 := A₂ i0 i2
  let b1 := A₂ i1 i0; let b2 := A₂ i2 i0
  have hev : ∀ x y : N, A₁ x i0 * A₂ i0 y + A₁ x i1 * A₂ i1 y + A₁ x i2 * A₂ i2 y = B x y :=
    fun x y ↦ by rw [← hsum3 fun m ↦ A₁ x m * A₂ m y, ← Matrix.mul_apply, hmul]
  have e00 : a0 * b0 + am1 * b1 + am2 * b2 = 0 := by
    simpa [B, i0, v0, a0, am1, am2, b0, b1, b2] using hev i0 i0
  have e01 : a0 * bm1 + am1 * b0 + am2 * b1 = 1 := by
    simpa [B, i0, i1, v0, v1, hb01, hbp1, a0, am1, am2, b0, bm1, b1] using hev i0 i1
  have e02 : a0 * bm2 + am1 * bm1 + am2 * b0 = 0 := by
    simpa [B, i0, i2, v0, v2, hbm1, hb02, a0, am1, am2, b0, bm1, bm2] using hev i0 i2
  have e10 : a1 * b0 + a0 * b1 + am1 * b2 = 1 := by
    simpa [B, i0, i1, v0, v1, ha01, ham1, a0, a1, am1, b0, b1, b2] using hev i1 i0
  have e11 : a1 * bm1 + a0 * b0 + am1 * b1 = 0 := by
    simpa [B, i1, v1, ha01, ham1, hb01, hbp1, a0, a1, am1, b0, bm1, b1] using hev i1 i1
  have e12 : a1 * bm2 + a0 * bm1 + am1 * b0 = 0 := by
    simpa [B, i1, i2, v1, v2, ha01, ham1, hbm1, hb02, a0, a1, am1, b0, bm1, bm2] using hev i1 i2
  have e20 : a2 * b0 + a1 * b1 + a0 * b2 = 0 := by
    simpa [B, i0, i2, v0, v2, hap1, ha02, a0, a1, a2, b0, b1, b2] using hev i2 i0
  have e21 : a2 * bm1 + a1 * b0 + a0 * b1 = 0 := by
    simpa [B, i1, i2, v1, v2, hap1, ha02, hb01, hbp1, a0, a1, a2, b0, bm1, b1] using hev i2 i1
  have e22 : a2 * bm2 + a1 * bm1 + a0 * b0 = 0 := by
    simpa [B, i2, v2, hap1, ha02, hbm1, hb02, a0, a1, a2, b0, bm1, bm2] using hev i2 i2
  grind

end GeneratorFamilyAndCounterexample
end Papers.arxiv_2410_02199
