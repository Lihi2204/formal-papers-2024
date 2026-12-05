module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PierceBirkhoff
public import PaperLib.NumericalAnalysis.Approximation.SemialgebraicSpline
public import Mathlib.Data.Matrix.Basic

import Mathlib.Basic.Real.Basic

/-!
# Affine Veronese Map and Pierce–Birkhoff Reduction (`arXiv:2408.09624v1`, Section 4.2)

This module formalizes Section 4.2 of Lai, Lim, and Liu
(*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`):

1. **Affine Veronese map (`MonomialExp`, `veroneseOn`, `veronese`, `veroneseMat`)**: maps
   `x ∈ ℝ^n` (or `X ∈ ℝ^{n × p}`) to all monomials in the input coordinates of total degree at
   most `k`.
2. **Iterated Veronese coordinate containment (`lem:comp1`, `veronese_comp_coord`,
   `veronese_iterate_two_coord`)**: every coordinate of `v_{k * k'}(X)` occurs as a coordinate of
   `v_k(v_{k'}(X))`; consequently, every coordinate of `v_s(X)` occurs in the `t`-fold
   iterated quadratic Veronese map `v_2 ∘ ⋯ ∘ v_2` whenever `1 ≤ t` and `s ≤ 2 ^ t`.
3. **Veronese formulation of the Pierce–Birkhoff conjecture (`lem:PB`,
   `pierceBirkhoff_iff_veronese`, `pierceBirkhoff_matrix_iff_veronese`)**:
   the Pierce–Birkhoff conjecture holds if and only if every spline `f : ℝ^n → ℝ` (equivalently
   `f : ℝ^{n × p} → ℝ`) factors as `f = ℓ ∘ v_k` for some `k ∈ ℕ` and some degree-`1` spline `ℓ`.

## Source correspondence

- `\label{eq:ver}`: `MonomialExp`, `veroneseOn`, `veronese`, `veroneseMat`.
- `\label{lem:comp1}`: `veronese_comp_coord`, `veronese_iterate_two_coord`.
- `\label{lem:PB}`, `\label{eq:vl}`:
  `pierceBirkhoff_iff_veronese`, `pierceBirkhoff_matrix_iff_veronese`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NumericalAnalysis PaperLib.NumericalAnalysis

/-! ### Affine Veronese Map -/

section VeroneseDef

/-- Multi-indices `α : σ → Fin (k + 1)` of total degree `∑ s, α s ≤ k` indexing the affine
Veronese coordinates of degree at most `k`. -/
abbrev MonomialExp (σ : Type*) [Fintype σ] (k : ℕ) :=
  { α : σ → Fin (k + 1) // ∑ s : σ, (α s).val ≤ k }

/-- Affine degree-`k` Veronese map `v_k` on `σ → ℝ` sending `x` to the tuple of all monomials
`∏ s, x s ^ α s` of total degree at most `k`. -/
def veroneseOn (σ : Type*) [Fintype σ] (k : ℕ) (x : σ → ℝ) : MonomialExp σ k → ℝ :=
  fun α ↦ ∏ s : σ, x s ^ (α.1 s).val

lemma veroneseOn_def (σ : Type*) [Fintype σ] (k : ℕ) (x : σ → ℝ) :
    veroneseOn σ k x = fun α ↦ ∏ s : σ, x s ^ (α.1 s).val :=
  rfl

/-- Affine degree-`k` Veronese map `v_k : ℝ^n → ℝ^{N(n, k)}`. -/
def veronese (n k : ℕ) (x : Fin n → ℝ) : MonomialExp (Fin n) k → ℝ :=
  veroneseOn (Fin n) k x

lemma veronese_def (n k : ℕ) (x : Fin n → ℝ) :
    veronese n k x = veroneseOn (Fin n) k x :=
  rfl

/-- Matrix-variate degree-`k` Veronese map `v_k : ℝ^{n × p} → ℝ^{N(n * p, k)}` treating an
`n × p` matrix as `n * p` variables. -/
def veroneseMat (n p k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    MonomialExp (Fin (n * p)) k → ℝ :=
  veronese (n * p) k (fun idx ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)

lemma veroneseMat_def (n p k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    veroneseMat n p k X =
      veronese (n * p) k (fun idx ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2) :=
  rfl

/-- Zero multi-index `0 ∈ MonomialExp σ k`. -/
def zeroMonomialExp (σ : Type*) [Fintype σ] (k : ℕ) : MonomialExp σ k :=
  ⟨fun _ ↦ 0, by simp⟩

@[simp]
lemma veroneseOn_zero (σ : Type*) [Fintype σ] (k : ℕ) (x : σ → ℝ) :
    veroneseOn σ k x (zeroMonomialExp σ k) = 1 := by
  simp [veroneseOn, zeroMonomialExp]

/-- Degree-`1` coordinate multi-index `e_r ∈ MonomialExp σ k` when `1 ≤ k`. -/
def singleMonomialExp {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 1 ≤ k) (r : σ) :
    MonomialExp σ k :=
  ⟨Pi.single r ⟨1, Nat.lt_succ_of_le hk⟩, by
    rw [Finset.sum_eq_single r]
    · simp [hk]
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · intro hr
      exact absurd (Finset.mem_univ r) hr⟩

@[simp]
lemma veroneseOn_single {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 1 ≤ k)
    (r : σ) (x : σ → ℝ) :
    veroneseOn σ k x (singleMonomialExp hk r) = x r := by
  dsimp only [veroneseOn, singleMonomialExp]
  rw [Finset.prod_eq_single r]
  · simp
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Degree-`2` product multi-index `e_r + e_q ∈ MonomialExp σ k` when `2 ≤ k`. -/
def pairMonomialExp {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 2 ≤ k) (r q : σ) :
    MonomialExp σ k :=
  have hlt : ∀ s : σ, (if s = r then 1 else 0) + (if s = q then 1 else 0) < k + 1 := by
    intro s; split_ifs <;> omega
  have hsum : ∑ s : σ, ((if s = r then 1 else 0) + (if s = q then 1 else 0)) ≤ k := by
    rw [Finset.sum_add_distrib]
    simp [hk]
  ⟨fun s ↦ ⟨(if s = r then 1 else 0) + (if s = q then 1 else 0), hlt s⟩, hsum⟩

@[simp]
lemma veroneseOn_pair {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℕ} (hk : 2 ≤ k)
    (r q : σ) (x : σ → ℝ) :
    veroneseOn σ k x (pairMonomialExp hk r q) = x r * x q := by
  dsimp only [veroneseOn, pairMonomialExp]
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  have hr : (∏ s : σ, x s ^ (if s = r then 1 else 0)) = x r := by
    rw [Finset.prod_eq_single r]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hq : (∏ s : σ, x s ^ (if s = q then 1 else 0)) = x q := by
    rw [Finset.prod_eq_single q]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ q) h
  rw [hr, hq]

/-- Every coordinate of `veroneseOn σ k` is a polynomial of degree at most `k`, hence a
degree-`k` semialgebraic spline. -/
theorem isSemialgebraicSpline_veroneseOn (σ : Type*) [Fintype σ] (k : ℕ) (α : MonomialExp σ k) :
    IsSemialgebraicSpline k (fun x : σ → ℝ ↦ veroneseOn σ k x α) := by
  let p : MvPolynomial σ ℝ := ∏ s : σ, (MvPolynomial.X s) ^ (α.1 s).val
  have hpdeg : p.totalDegree ≤ k := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ s : σ, ((MvPolynomial.X s : MvPolynomial σ ℝ) ^ (α.1 s).val).totalDegree
        ≤ ∑ s : σ, (α.1 s).val * (MvPolynomial.X s : MvPolynomial σ ℝ).totalDegree :=
          Finset.sum_le_sum fun s _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ s : σ, (α.1 s).val * 1 :=
          Finset.sum_le_sum fun s _ ↦
            Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_X s).le
      _ = ∑ s : σ, (α.1 s).val := by simp
      _ ≤ k := α.2
  have heval : (fun x : σ → ℝ ↦ veroneseOn σ k x α) = fun x ↦ MvPolynomial.eval x p := by
    funext x
    simp [veroneseOn, p]
  rw [heval]
  exact IsSemialgebraicSpline.of_totalDegree_le p hpdeg

end VeroneseDef

/-! ### Lemma `lem:comp1`: Iterated Veronese Coordinate Containment -/

section VeroneseComp

private lemma exists_greedy_exp_piece :
    ∀ (n k' : ℕ) (e : Fin n → ℕ),
      ∃ (β : MonomialExp (Fin n) k') (e' : Fin n → ℕ),
        (∀ i, e i = (β.1 i).val + e' i) ∧
        (∑ i : Fin n, e' i = 0 ∨ (∑ i : Fin n, e i = (∑ i : Fin n, e' i) + k'))
  | 0, k', e =>
    ⟨⟨Fin.elim0, by simp⟩, Fin.elim0, fun i ↦ Fin.elim0 i, Or.inl (by simp)⟩
  | n + 1, k', e => by
    let d₀ := min (e 0) k'
    rcases exists_greedy_exp_piece n (k' - d₀) (fun j : Fin n ↦ e j.succ) with
      ⟨β_tail, e'_tail, hsplit_t, hsum_t⟩
    have hd₀_lt : d₀ < k' + 1 := by omega
    have htail_lt : ∀ j : Fin n, (β_tail.1 j).val < k' + 1 := by
      intro j; have := (β_tail.1 j).isLt; omega
    let β_fn : Fin (n + 1) → Fin (k' + 1) :=
      Fin.cases ⟨d₀, hd₀_lt⟩ (fun j ↦ ⟨(β_tail.1 j).val, htail_lt j⟩)
    have hβ_sum : ∑ s : Fin (n + 1), (β_fn s).val ≤ k' := by
      rw [Fin.sum_univ_succ]
      change d₀ + ∑ j : Fin n, (β_tail.1 j).val ≤ k'
      have hbt := β_tail.2
      omega
    let β : MonomialExp (Fin (n + 1)) k' := ⟨β_fn, hβ_sum⟩
    let e' : Fin (n + 1) → ℕ := Fin.cases (e 0 - d₀) e'_tail
    refine ⟨β, e', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change e 0 = d₀ + (e 0 - d₀)
        dsimp only [d₀]
        omega
      · change e j.succ = (β_tail.1 j).val + e'_tail j
        exact hsplit_t j
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (e 0 - d₀) + ∑ j : Fin n, e'_tail j = 0 ∨
        e 0 + ∑ j : Fin n, e j.succ = ((e 0 - d₀) + ∑ j : Fin n, e'_tail j) + k'
      dsimp only [d₀] at hsum_t ⊢
      have hbt := β_tail.2
      rcases hsum_t with hzero | hfull
      · by_cases he0 : e 0 ≤ k'
        · left; omega
        · right
          have htail_eq : ∑ j : Fin n, e j.succ = 0 := by
            have h1 : ∀ j : Fin n, e j.succ = (β_tail.1 j).val + e'_tail j := hsplit_t
            have h2 : ∑ j : Fin n, e j.succ =
                (∑ j : Fin n, (β_tail.1 j).val) + ∑ j : Fin n, e'_tail j := by
              simp_rw [h1, Finset.sum_add_distrib]
            omega
          omega
      · right; omega

private lemma exists_k_piece_decomposition :
    ∀ (n k k' : ℕ) (e : Fin n → ℕ),
      (∑ i : Fin n, e i ≤ k * k') →
      ∃ γ : Fin k → MonomialExp (Fin n) k',
        ∀ i : Fin n, e i = ∑ r : Fin k, ((γ r).1 i).val
  | n, 0, k', e, he => by
    refine ⟨Fin.elim0, fun i ↦ ?_⟩
    simp at he
    simp [he i]
  | n, k + 1, k', e, he => by
    rcases exists_greedy_exp_piece n k' e with ⟨β₀, e', hsplit, hsum⟩
    have he'_bound : ∑ i : Fin n, e' i ≤ k * k' := by
      rcases hsum with h0 | hfull
      · omega
      · have hmul : (k + 1) * k' = k * k' + k' := Nat.succ_mul k k'
        omega
    rcases exists_k_piece_decomposition n k k' e' he'_bound with ⟨γ_tail, hγ⟩
    refine ⟨Fin.cons β₀ γ_tail, fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ, hsplit i, hγ i]
    rfl

/-- Lemma `\label{lem:comp1}`: for all `k, k' ∈ ℕ`, every coordinate of `v_{k * k'}(x)` occurs as
a coordinate of `v_k(v_{k'}(x))`. -/
theorem veronese_comp_coord (n k k' : ℕ) (α : MonomialExp (Fin n) (k * k')) :
    ∃ β : MonomialExp (MonomialExp (Fin n) k') k,
      ∀ x : Fin n → ℝ,
        veroneseOn (MonomialExp (Fin n) k') k (veronese n k' x) β =
          veronese n (k * k') x α := by
  classical
  rcases exists_k_piece_decomposition n k k' (fun i ↦ (α.1 i).val) α.2 with ⟨γ, hγ⟩
  let mult : MonomialExp (Fin n) k' → ℕ :=
    fun u ↦ (Finset.univ.filter (fun r : Fin k ↦ γ r = u)).card
  have hmult_sum : ∑ u : MonomialExp (Fin n) k', mult u = k := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := γ) (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (MonomialExp (Fin n) k')))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [mult] using hpart.symm
  let β : MonomialExp (MonomialExp (Fin n) k') k :=
    ⟨fun u ↦ ⟨mult u, by
        have hle : mult u ≤ ∑ v : MonomialExp (Fin n) k', mult v :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        omega⟩,
      by simp [hmult_sum]⟩
  refine ⟨β, fun x ↦ ?_⟩
  dsimp only [veroneseOn, veronese, β]
  have hprod_fib : (∏ u : MonomialExp (Fin n) k',
      (∏ i : Fin n, x i ^ ((u.1 i).val)) ^ mult u) =
      ∏ r : Fin k, ∏ i : Fin n, x i ^ ((γ r).1 i).val := by
    have h1 := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (MonomialExp (Fin n) k')))
      (g := γ) (fun _ _ ↦ Finset.mem_univ _)
      (f := fun r : Fin k ↦ ∏ i : Fin n, x i ^ ((γ r).1 i).val)
    rw [← h1]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hcongr : (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ γ r = u),
        ∏ i : Fin n, x i ^ ((γ r).1 i).val) =
        ∏ _ ∈ Finset.univ.filter (fun r : Fin k ↦ γ r = u),
          ∏ i : Fin n, x i ^ ((u.1 i).val) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hru : γ r = u := (Finset.mem_filter.mp hr).2
      rw [hru]
    rw [hcongr, Finset.prod_const]
  rw [hprod_fib, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, hγ i]

/-- Output dimension of the `t`-fold iterated quadratic Veronese map on `Fin n → ℝ`. -/
def iterQuadVeroneseDim : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, t + 1 => Fintype.card (MonomialExp (Fin (iterQuadVeroneseDim n t)) 2)

/-- The `t`-fold iterated quadratic Veronese map `v_2^[t]` on `Fin n → ℝ`. -/
noncomputable def iterQuadVeronese : (n t : ℕ) → (Fin n → ℝ) → (Fin (iterQuadVeroneseDim n t) → ℝ)
  | _, 0, x => x
  | n, t + 1, x =>
    let y := iterQuadVeronese n t x
    let e := Fintype.equivFin (MonomialExp (Fin (iterQuadVeroneseDim n t)) 2)
    fun idx ↦ veronese (iterQuadVeroneseDim n t) 2 y (e.symm idx)

/-- Every coordinate of `v_s(x)` occurs as a coordinate of the `t`-fold iterated quadratic
Veronese map `v_2^[t](x)` whenever `1 ≤ t` and `s ≤ 2 ^ t` (`\label{lem:comp1}`, iterated form). -/
theorem veronese_iterate_two_coord (n : ℕ) :
    ∀ (t s : ℕ), 1 ≤ t → s ≤ 2 ^ t → ∀ (α : MonomialExp (Fin n) s),
      ∃ idx : Fin (iterQuadVeroneseDim n t),
        ∀ x : Fin n → ℝ, iterQuadVeronese n t x idx = veronese n s x α
  | 0, s, ht, _, _ => by omega
  | 1, s, _, hs, α => by
    have hs2 : s ≤ 2 := by simpa using hs
    let α' : MonomialExp (Fin n) 2 := ⟨fun i ↦ ⟨(α.1 i).val, by omega⟩, α.2.trans hs2⟩
    let e := Fintype.equivFin (MonomialExp (Fin n) 2)
    refine ⟨e α', fun x ↦ ?_⟩
    change veronese n 2 x (e.symm (e α')) = veronese n s x α
    rw [e.symm_apply_apply]
    rfl
  | t + 2, s, _, hs, α => by
    classical
    have hs' : s ≤ 2 * 2 ^ (t + 1) := by
      have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
      omega
    let α' : MonomialExp (Fin n) (2 * 2 ^ (t + 1)) :=
      ⟨fun i ↦ ⟨(α.1 i).val, by omega⟩, α.2.trans hs'⟩
    rcases veronese_comp_coord n 2 (2 ^ (t + 1)) α' with ⟨β, hβ⟩
    have hih : ∀ u : MonomialExp (Fin n) (2 ^ (t + 1)),
        ∃ idx : Fin (iterQuadVeroneseDim n (t + 1)),
          ∀ x : Fin n → ℝ, iterQuadVeronese n (t + 1) x idx = veronese n (2 ^ (t + 1)) x u :=
      fun u ↦ veronese_iterate_two_coord n (t + 1) (2 ^ (t + 1)) (by omega) le_rfl u
    choose f hf using hih
    let d := iterQuadVeroneseDim n (t + 1)
    have hsum_le : ∀ r : Fin d,
        ∑ u ∈ Finset.univ.filter (fun u : MonomialExp (Fin n) (2 ^ (t + 1)) ↦ f u = r),
          (β.1 u).val ≤ 2 := by
      intro r
      have hle1 : (∑ u ∈ Finset.univ.filter (fun u : MonomialExp (Fin n) (2 ^ (t + 1)) ↦ f u = r),
          (β.1 u).val) ≤ ∑ u : MonomialExp (Fin n) (2 ^ (t + 1)), (β.1 u).val :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
      exact hle1.trans β.2
    let γ : MonomialExp (Fin d) 2 :=
      ⟨fun r ↦ ⟨∑ u ∈ Finset.univ.filter (fun u ↦ f u = r), (β.1 u).val,
          Nat.lt_succ_of_le (hsum_le r)⟩, by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (MonomialExp (Fin n) (2 ^ (t + 1)))))
          (t := (Finset.univ : Finset (Fin d)))
          (g := f) (fun _ _ ↦ Finset.mem_univ _)
          (f := fun u : MonomialExp (Fin n) (2 ^ (t + 1)) ↦ (β.1 u).val)
        simpa [hfib] using β.2⟩
    let e := Fintype.equivFin (MonomialExp (Fin d) 2)
    refine ⟨e γ, fun x ↦ ?_⟩
    have heval : iterQuadVeronese n (t + 2) x (e γ) =
        veronese d 2 (iterQuadVeronese n (t + 1) x) γ := by
      simp [iterQuadVeronese, d, e]
    rw [heval]
    have hprod : veronese d 2 (iterQuadVeronese n (t + 1) x) γ =
        veroneseOn (MonomialExp (Fin n) (2 ^ (t + 1))) 2 (veronese n (2 ^ (t + 1)) x) β := by
      dsimp only [veronese, veroneseOn, γ]
      have h1 : (∏ r : Fin d, (iterQuadVeronese n (t + 1) x r) ^
          (∑ u ∈ Finset.univ.filter (fun u ↦ f u = r), (β.1 u).val)) =
          ∏ r : Fin d, ∏ u ∈ Finset.univ.filter (fun u ↦ f u = r),
            (iterQuadVeronese n (t + 1) x (f u)) ^ (β.1 u).val := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hfu : f u = r := (Finset.mem_filter.mp hu).2
        rw [hfu]
      rw [h1]
      have hfib := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (MonomialExp (Fin n) (2 ^ (t + 1)))))
        (t := (Finset.univ : Finset (Fin d)))
        (g := f) (fun _ _ ↦ Finset.mem_univ _)
        (f := fun u : MonomialExp (Fin n) (2 ^ (t + 1)) ↦
          (iterQuadVeronese n (t + 1) x (f u)) ^ (β.1 u).val)
      rw [hfib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [hf u x]
      rfl
    rw [hprod, hβ x]
    simp [veronese, veroneseOn, α']

end VeroneseComp

/-! ### Lemma `lem:PB`: Veronese Formulation of the Pierce–Birkhoff Conjecture -/

section PierceBirkhoffVeronese

private noncomputable def linearizePolyOnVeronese (n k : ℕ) (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (MonomialExp (Fin n) k) ℝ :=
  q.support.sum fun mExp ↦
    if hm : ∑ i : Fin n, mExp i ≤ k then
      MvPolynomial.C (q.coeff mExp) *
        MvPolynomial.X ⟨fun i ↦ ⟨mExp i, Nat.lt_succ_of_le ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hm)⟩, hm⟩
    else 0

private lemma totalDegree_linearizePolyOnVeronese (n k : ℕ) (q : MvPolynomial (Fin n) ℝ) :
    (linearizePolyOnVeronese n k q).totalDegree ≤ 1 := by
  classical
  unfold linearizePolyOnVeronese
  induction q.support using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    split_ifs with hm
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp

private lemma eval_linearizePolyOnVeronese {n k : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : q.totalDegree ≤ k) (x : Fin n → ℝ) :
    MvPolynomial.eval (veronese n k x) (linearizePolyOnVeronese n k q) = MvPolynomial.eval x q := by
  classical
  unfold linearizePolyOnVeronese
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun mExp hmExp ↦ ?_
  have hsum_le : ∑ i : Fin n, mExp i ≤ k := by
    have hdeg : mExp.sum (fun _ e ↦ e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hmExp
    have hsum_eq : (∑ i : Fin n, mExp i) = mExp.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype]
      intro _; rfl
    omega
  simp only [hsum_le, ↓reduceDIte, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    veronese, veroneseOn]

private lemma isSemialgebraicSpline_inf'_eval {σ : Type*} {d : ℕ} :
    ∀ (p : ℕ) (f : Fin (p + 1) → MvPolynomial σ ℝ),
      (∀ j, (f j).totalDegree ≤ d) →
      IsSemialgebraicSpline d (fun x : σ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ MvPolynomial.eval x (f j))
  | 0, f, hf => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin 1 ↦
        MvPolynomial.eval x (f j)) = fun x ↦ MvPolynomial.eval x (f 0) := by
      funext x; simp
    rw [h]
    exact IsSemialgebraicSpline.of_totalDegree_le (f 0) (hf 0)
  | p + 1, f, hf => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1 + 1) ↦
        MvPolynomial.eval x (f j)) =
        fun x ↦ min
          (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦
            MvPolynomial.eval x (f j.castSucc))
          (MvPolynomial.eval x (f (Fin.last (p + 1)))) := by
      funext x
      refine le_antisymm ?_ ?_
      · rw [le_min_iff]
        refine ⟨Finset.le_inf' _ _ fun (j₀ : Fin (p + 1)) _ ↦ ?_, ?_⟩
        · exact Finset.inf'_le (fun r : Fin (p + 1 + 1) ↦ MvPolynomial.eval x (f r))
            (Finset.mem_univ j₀.castSucc)
        · exact Finset.inf'_le (fun r : Fin (p + 1 + 1) ↦ MvPolynomial.eval x (f r))
            (Finset.mem_univ (Fin.last (p + 1)))
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        refine Fin.lastCases (min_le_right _ _) (fun j₀ ↦ ?_) j
        exact le_trans (min_le_left _ _)
          (Finset.inf'_le (fun r : Fin (p + 1) ↦ MvPolynomial.eval x (f r.castSucc))
            (Finset.mem_univ j₀))
    rw [h]
    exact (isSemialgebraicSpline_inf'_eval p (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)).min
      (IsSemialgebraicSpline.of_totalDegree_le _ (hf (Fin.last (p + 1))))

private lemma isSemialgebraicSpline_sup' {σ : Type*} {d : ℕ} :
    ∀ (m : ℕ) (g : Fin (m + 1) → (σ → ℝ) → ℝ),
      (∀ i, IsSemialgebraicSpline d (g i)) →
      IsSemialgebraicSpline d (fun x : σ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ g i x)
  | 0, g, hg => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦ g i x) =
        g 0 := by
      funext x; simp
    rw [h]
    exact hg 0
  | m + 1, g, hg => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1 + 1) ↦
        g i x) =
        fun x ↦ max
          (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ g i.castSucc x)
          (g (Fin.last (m + 1)) x) := by
      funext x
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        refine Fin.lastCases (le_max_right _ _) (fun i₀ ↦ ?_) i
        exact le_trans
          (Finset.le_sup' (fun r : Fin (m + 1) ↦ g r.castSucc x) (Finset.mem_univ i₀))
          (le_max_left _ _)
      · rw [max_le_iff]
        refine ⟨Finset.sup'_le _ _ fun (i₀ : Fin (m + 1)) _ ↦ ?_, ?_⟩
        · exact Finset.le_sup' (fun r : Fin (m + 1 + 1) ↦ g r x) (Finset.mem_univ i₀.castSucc)
        · exact Finset.le_sup' (fun r : Fin (m + 1 + 1) ↦ g r x)
            (Finset.mem_univ (Fin.last (m + 1)))
    rw [h]
    exact IsSemialgebraicSpline.max
      (isSemialgebraicSpline_sup' m (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc))
      (hg (Fin.last (m + 1)))

private lemma isSemialgebraicSpline_sup'_inf'_eval {σ : Type*} {d m p : ℕ}
    (ξ : Fin (m + 1) → Fin (p + 1) → MvPolynomial σ ℝ)
    (hξ : ∀ i j, (ξ i j).totalDegree ≤ d) :
    IsSemialgebraicSpline d (fun x : σ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦
          MvPolynomial.eval x (ξ i j)) :=
  isSemialgebraicSpline_sup' m _ fun i ↦ isSemialgebraicSpline_inf'_eval p (ξ i) (hξ i)

private lemma eval_bind₁_veronese (n k : ℕ) (q : MvPolynomial (MonomialExp (Fin n) k) ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x
      (MvPolynomial.bind₁ (fun α : MonomialExp (Fin n) k ↦
        ∏ s : Fin n, (MvPolynomial.X s) ^ (α.1 s).val) q) =
      MvPolynomial.eval (veronese n k x) q := by
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | monomial mExp c =>
    simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_monomial]
    congr 1
    rw [MvPolynomial.eval_prod]
    change (∏ α ∈ mExp.support,
        (MvPolynomial.eval x) ((∏ s, MvPolynomial.X s ^ (α.1 s).val) ^ mExp α)) =
      ∏ α ∈ mExp.support, veronese n k x α ^ mExp α
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    simp [veronese, veroneseOn]

/-- Lemma `\label{lem:PB}`: the Pierce–Birkhoff conjecture holds if and only if
every semialgebraic spline `f : ℝ^n → ℝ` factors as `f = ℓ ∘ v_k` for some `k ∈ ℕ` and some
degree-`1` semialgebraic spline `ℓ`. -/
theorem pierceBirkhoff_iff_veronese :
    PierceBirkhoffConjecture ↔
      ∀ (n d : ℕ) (f : (Fin n → ℝ) → ℝ), IsSemialgebraicSpline d f →
        ∃ (k : ℕ) (ℓ : (MonomialExp (Fin n) k → ℝ) → ℝ),
          IsSemialgebraicSpline 1 ℓ ∧ f = ℓ ∘ veronese n k := by
  constructor
  · intro hPB n d f hf
    rcases hPB n d f hf with ⟨m, p, ξ, hξ⟩
    let k : ℕ := Finset.univ.sup fun ij : Fin (m + 1) × Fin (p + 1) ↦ (ξ ij.1 ij.2).totalDegree
    let ζ : Fin (m + 1) → Fin (p + 1) → MvPolynomial (MonomialExp (Fin n) k) ℝ :=
      fun i j ↦ linearizePolyOnVeronese n k (ξ i j)
    let ℓ : (MonomialExp (Fin n) k → ℝ) → ℝ := fun y ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ MvPolynomial.eval y (ζ i j)
    refine ⟨k, ℓ, isSemialgebraicSpline_sup'_inf'_eval ζ fun i j ↦
      totalDegree_linearizePolyOnVeronese n k (ξ i j), ?_⟩
    funext x
    dsimp only [Function.comp_apply, ℓ, ζ]
    rw [hξ x]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    have hdeg : (ξ i j).totalDegree ≤ k :=
      Finset.le_sup (f := fun ij : Fin (m + 1) × Fin (p + 1) ↦ (ξ ij.1 ij.2).totalDegree)
        (Finset.mem_univ (i, j))
    exact (eval_linearizePolyOnVeronese hdeg x).symm
  · intro hVer n d f hf
    rcases hVer n d f hf with ⟨k, ℓ, hℓ, hf_eq⟩
    rcases isSemialgebraicSpline_one_isMaxMinPoly hℓ with ⟨m, p, ζ, hζ⟩
    let subst : MonomialExp (Fin n) k → MvPolynomial (Fin n) ℝ :=
      fun α ↦ ∏ s : Fin n, (MvPolynomial.X s) ^ (α.1 s).val
    refine ⟨m, p, fun i j ↦ MvPolynomial.bind₁ subst (ζ i j), fun x ↦ ?_⟩
    rw [hf_eq, Function.comp_apply, hζ (veronese n k x)]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    exact (eval_bind₁_veronese n k (ζ i j) x).symm

/-- Matrix-variate Veronese formulation of the Pierce–Birkhoff conjecture:
`PierceBirkhoffConjecture` holds if and only if every matrix-variate spline `f : ℝ^{n × p} → ℝ`
factors as `f = ℓ ∘ v_k` for some `k ∈ ℕ` and some degree-`1` spline `ℓ`. -/
theorem pierceBirkhoff_matrix_iff_veronese :
    PierceBirkhoffConjecture ↔
      ∀ (n p d : ℕ) (f : Matrix (Fin n) (Fin p) ℝ → ℝ),
        IsSemialgebraicSpline d (fun v : Fin (n * p) → ℝ ↦
          f (Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)))) →
        ∃ (k : ℕ) (ℓ : (MonomialExp (Fin (n * p)) k → ℝ) → ℝ),
          IsSemialgebraicSpline 1 ℓ ∧ f = ℓ ∘ veroneseMat n p k := by
  rw [pierceBirkhoff_iff_veronese]
  constructor
  · intro hVec n p d f hf
    rcases hVec (n * p) d
      (fun v : Fin (n * p) → ℝ ↦ f (Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)))) hf with
      ⟨k, ℓ, hℓ, hfeq⟩
    refine ⟨k, ℓ, hℓ, ?_⟩
    funext X
    have hX : (Matrix.of fun i j ↦
        (fun idx : Fin (n * p) ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)
          (finProdFinEquiv (i, j))) = X := by
      ext i j; simp
    have hval := congrFun hfeq
      (fun idx : Fin (n * p) ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)
    dsimp only [Function.comp_apply] at hval
    rw [hX] at hval
    exact hval
  · intro hMat n d f hf
    have hf' : IsSemialgebraicSpline d (fun v : Fin (n * 1) → ℝ ↦
        (fun X : Matrix (Fin n) (Fin 1) ℝ ↦ f (fun i ↦ X i 0))
          (Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)))) := by
      have heq : (fun v : Fin (n * 1) → ℝ ↦
          (fun X : Matrix (Fin n) (Fin 1) ℝ ↦ f (fun i ↦ X i 0))
            (Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)))) =
          fun v : Fin (n * 1) → ℝ ↦ f (fun i ↦ v (finProdFinEquiv (i, 0))) := by
        funext v; simp
      rw [heq]
      exact (hf.comp (g := fun (i : Fin n) (v : Fin (n * 1) → ℝ) ↦ v (finProdFinEquiv (i, 0)))
        (fun i ↦ by
          simpa using IsSemialgebraicSpline.of_totalDegree_le
            (MvPolynomial.X (finProdFinEquiv (i, 0)))
            (MvPolynomial.totalDegree_X _).le)).mono (by omega)
    rcases hMat n 1 d (fun X : Matrix (Fin n) (Fin 1) ℝ ↦ f (fun i ↦ X i 0)) hf' with
      ⟨k, ℓ, hℓ, hfeq⟩
    let e : MonomialExp (Fin n) k ≃ MonomialExp (Fin (n * 1)) k :=
      { toFun := fun α ↦ ⟨fun idx ↦ α.1 (finProdFinEquiv.symm idx).1, by
          calc ∑ idx : Fin (n * 1), (α.1 (finProdFinEquiv.symm idx).1).val
              = ∑ rc : Fin n × Fin 1, (α.1 rc.1).val := by
                refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
            _ = ∑ i : Fin n, (α.1 i).val := by simp [Fintype.sum_prod_type]
            _ ≤ k := α.2⟩
        invFun := fun β ↦ ⟨fun i ↦ β.1 (finProdFinEquiv (i, 0)), by
          calc ∑ i : Fin n, (β.1 (finProdFinEquiv (i, 0))).val
              = ∑ rc : Fin n × Fin 1, (β.1 (finProdFinEquiv rc)).val := by
                simp [Fintype.sum_prod_type]
            _ = ∑ idx : Fin (n * 1), (β.1 idx).val := by
                refine Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
            _ ≤ k := β.2⟩
        left_inv := fun α ↦ by ext i; simp
        right_inv := fun β ↦ by
          ext idx
          have h0 : (finProdFinEquiv.symm idx).2 = 0 := Subsingleton.elim _ _
          have hidx : finProdFinEquiv (idx.divNat, (0 : Fin 1)) = idx := by
            have hpair : (idx.divNat, (0 : Fin 1)) = finProdFinEquiv.symm idx :=
              Prod.ext rfl h0.symm
            rw [hpair, Equiv.apply_symm_apply]
          simp [hidx] }
    let ℓ' : (MonomialExp (Fin n) k → ℝ) → ℝ := fun y ↦ ℓ (y ∘ e.symm)
    let fEquiv := Fintype.equivFin (MonomialExp (Fin (n * 1)) k)
    let ℓ_fin : (Fin (Fintype.card (MonomialExp (Fin (n * 1)) k)) → ℝ) → ℝ :=
      fun z ↦ ℓ (z ∘ fEquiv)
    have hℓ_fin : IsSemialgebraicSpline 1 ℓ_fin := by
      rcases hℓ with ⟨hcont, b, π, hπ, hpiece⟩
      refine ⟨hcont.comp (continuous_pi fun β ↦ continuous_apply (fEquiv β)), b,
        fun i ↦ MvPolynomial.rename fEquiv (π i),
        fun i ↦ (MvPolynomial.totalDegree_rename_le fEquiv (π i)).trans (hπ i), fun θ ↦ ?_⟩
      rcases hpiece θ with ⟨ξ, hξ, hxeq⟩
      refine ⟨MvPolynomial.rename fEquiv ξ, (MvPolynomial.totalDegree_rename_le fEquiv ξ).trans hξ,
        fun z hz ↦ ?_⟩
      have hzθ : (z ∘ fEquiv) ∈ semialgSignCell π θ := fun i ↦ by
        have hi := hz i
        simpa [MvPolynomial.eval_rename] using hi
      simpa [ℓ_fin, MvPolynomial.eval_rename] using hxeq (z ∘ fEquiv) hzθ
    have hℓ' : IsSemialgebraicSpline 1 ℓ' := by
      have hcomp := hℓ_fin.comp
        (g := fun (r : Fin (Fintype.card (MonomialExp (Fin (n * 1)) k)))
            (y : MonomialExp (Fin n) k → ℝ) ↦ y (e.symm (fEquiv.symm r)))
        (fun r ↦ by
          simpa using IsSemialgebraicSpline.of_totalDegree_le
            (MvPolynomial.X (e.symm (fEquiv.symm r)))
            (MvPolynomial.totalDegree_X _).le)
      have heq : (fun y : MonomialExp (Fin n) k → ℝ ↦
          ℓ_fin (fun r ↦ y (e.symm (fEquiv.symm r)))) = ℓ' := by
        funext y
        dsimp [ℓ_fin, ℓ']
        congr 1
        funext β
        simp
      rw [← heq]
      simpa using hcomp
    refine ⟨k, ℓ', hℓ', ?_⟩
    funext x
    have hval := congrFun hfeq (Matrix.of fun i (_ : Fin 1) ↦ x i)
    have hcomp : veroneseMat n 1 k (Matrix.of fun i (_ : Fin 1) ↦ x i) =
        (veronese n k x) ∘ e.symm := by
      funext β
      dsimp only [veroneseMat, veronese, veroneseOn, Function.comp_apply, e]
      calc ∏ idx : Fin (n * 1), (x (finProdFinEquiv.symm idx).1) ^ (β.1 idx).val
          = ∏ rc : Fin n × Fin 1, (x rc.1) ^ (β.1 (finProdFinEquiv rc)).val := by
            refine Fintype.prod_equiv finProdFinEquiv.symm _ _ fun idx ↦ ?_
            have hidx : finProdFinEquiv (finProdFinEquiv.symm idx) = idx :=
              finProdFinEquiv.apply_symm_apply idx
            rw [hidx]
        _ = ∏ i : Fin n, (x i) ^ (β.1 (finProdFinEquiv (i, 0))).val := by
            simp only [Fintype.prod_prod_type, Finset.univ_unique, Fin.default_eq_zero,
              Finset.prod_singleton]
    simpa [ℓ', hcomp] using hval

end PierceBirkhoffVeronese

end Papers.arxiv_2408_09624
