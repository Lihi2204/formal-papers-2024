module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.Composition
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of Random Matrices and Almost `ℓ`-wise Matrix Samplers

This module proves the matrix trace-moment and concentration results of `arXiv:2411.10870`
(Section 4.4 / `sec:matrix_lemma_proof`):

- `bound_with_Rad` (`lem:bound_with_Rad`): pairing bound
  `𝔼_ε [Re Tr ((∑ ε_i X_i)^q)] ≤ d * (q - 1)!! * t^(q/2) ≤ d * (q * t)^(q/2)` for even `q ≥ 2`
  and Hermitian matrices with `‖X_i‖ ≤ 1`.
- `trace_pow_convex` and `trace_pow_jensen`: elementary spectral proof that `A ↦ Re Tr(A^q)` is
  convex on Hermitian matrices for every even `q ≥ 2`.
- `trace_moment_no_rad` (`lem:trace_moment_no_rad`): symmetrized trace-moment bound
  `𝔼 [Re Tr ((∑ X_i)^q)] ≤ d * (4 * q * t)^(q/2)` for independent mean-zero Hermitian matrices.
- `matrix_k_wise_concentration_step_counterexample` and `matrix_k_wise_concentration_repaired`
  (`lem:matrix_k_wise_concentration`): concrete `2 × 2` counterexample showing that the
  intermediate span bound `main.tex:1224` (`≤ ... + γ d t^ℓ`) fails at `d = 2, ℓ = 2` (span
  `7/4 + √3/4 > 2`), together with the repaired concentration bound
  `1 - d * (4 ℓ / (ε² t))^(ℓ/2) - 2^(ℓ+1) γ d / ε^ℓ`.
- `matrix_ell_wise_sampler` (`lem:matrix_ell_wise_sampler`): `d`-dimensional `(δ, ε)` matrix
  sampler from almost `ℓ`-wise independence for any `2 ≤ s < d / δ`.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Helper Matrix Spectral & Trace Bounds -/

/-- Rademacher sign `±1` associated with a Boolean bit (`true ↦ -1`, `false ↦ 1`). -/
@[expose] def radSign (b : Bool) : ℝ := if b then -1 else 1

/-- The complex modulus of the trace of a `d × d` matrix is at most `d * ‖A‖`. -/
theorem norm_trace_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.trace‖ ≤ (d : ℝ) * ‖A‖ := by
  have htr : A.trace = ∑ i : Fin d, A i i := by simp [Matrix.trace]
  rw [htr]
  calc ‖∑ i : Fin d, A i i‖
      ≤ ∑ i : Fin d, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖A‖ := Finset.sum_le_sum fun i _ => norm_entry_le_l2_opNorm A i i
    _ = (d : ℝ) * ‖A‖ := by simp

/-- The real part of the trace of a `d × d` matrix is at most `d * ‖A‖`. -/
theorem re_trace_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.trace.re ≤ (d : ℝ) * ‖A‖ :=
  (Complex.re_le_norm _).trans (norm_trace_le A)

/-- For a Hermitian matrix `A` and positive even `q = 2 * k`, `‖A‖ ^ q ≤ (A ^ q).trace.re`, and
`(A ^ q).trace.re ≥ 0`. -/
theorem norm_pow_le_re_trace_pow_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    ‖A‖ ^ (2 * k) ≤ (A ^ (2 * k)).trace.re := by
  -- Use the spectral theorem: `A = U * diag(λ) * Uᴴ` with real eigenvalues `λ : Fin d → ℝ`.
  -- Then `A^(2k) = U * diag(λ^(2k)) * Uᴴ`, so `Tr(A^(2k)) = ∑ i, λ_i^(2k) ≥ max_i |λ_i|^(2k) =
  -- ‖A‖^(2k)`!
  have hspec := hA.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let ev : Fin d → ℝ := hA.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  have hApow (m : ℕ) : A ^ m = U * (D ^ m) * Uᴴ := by
    induction m with
    | zero => simp [hU_mul']
    | succ m ih =>
      rw [pow_succ, ih, hA_eq, pow_succ]
      calc U * D ^ m * Uᴴ * (U * D * Uᴴ)
          = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDpow (m : ℕ) : D ^ m = Matrix.diagonal (fun i => ((ev i : ℂ) ^ m)) := by
    dsimp only [D]
    rw [Matrix.diagonal_pow]
    rfl
  have htr : (A ^ (2 * k)).trace.re = ∑ i : Fin d, (ev i) ^ (2 * k) := by
    rw [hApow (2 * k), Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, hDpow (2 * k),
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  -- Show `‖A‖ ≤ max_i |ev i|` via unitary invariance of `l2_opNorm`: `‖A‖ = ‖U * D * Uᴴ‖ ≤ ‖D‖`!
  have hnorm_U : ‖U‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU_mul] at h1
    have hnorm_one : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
      rcases eq_or_ne d 0 with rfl | hd
      · have h0 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
        rw [h0, norm_zero]; exact zero_le_one
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        rw [norm_one]
    nlinarith [norm_nonneg U]
  have hnorm_Uh : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnorm_A_le_D : ‖A‖ ≤ ‖D‖ := by
    rw [hA_eq]
    calc ‖U * D * Uᴴ‖ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 := by gcongr
      _ = ‖D‖ := by ring
  have hD_norm : ‖D‖ = ‖(fun i => (ev i : ℂ))‖ := by
    dsimp only [D]
    simp [Function.comp_def]
  -- For every `i : Fin d`, `|ev i|^(2k) = (ev i)^(2k) ≤ ∑ j, (ev j)^(2k)`!
  have hnonneg_ev (j : Fin d) : 0 ≤ (ev j) ^ (2 * k) := by
    rw [pow_mul]; positivity
  rcases eq_or_ne d 0 with rfl | hd
  · have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0, norm_zero, zero_pow (by omega)]
    simp
  · have hle_pi : ‖D‖ ^ (2 * k) ≤ ∑ i : Fin d, (ev i) ^ (2 * k) := by
      rw [hD_norm, Pi.norm_def]
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin d)) univ_nonempty
        (fun i => ‖(ev i : ℂ)‖₊)
      rw [hi₀, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      exact Finset.single_le_sum (fun j _ => hnonneg_ev j) (mem_univ i₀)
    exact (pow_le_pow_left₀ (norm_nonneg A) hnorm_A_le_D (2 * k)).trans hle_pi

/-! ### Pairing Bound with Rademacher Signs (`lem:bound_with_Rad`) -/

/-- The set of `q`-tuples in `Fin t` in which every index occurs an even number of times. -/
private def evenCountWords (t q : ℕ) : Finset (Fin q → Fin t) :=
  univ.filter fun v => ∀ i : Fin t, Even #(univ.filter fun r : Fin q => v r = i)

/-- Counting bound: `#(evenCountWords t (2 * k)) ≤ (2 * k - 1)!! * t ^ k` (and hence
`≤ (2 * k * t) ^ k`). -/
private lemma card_evenCountWords_le (t k : ℕ) :
    #(evenCountWords t (2 * k)) ≤ (2 * k - 1).doubleFactorial * t ^ k := by
  classical
  induction k with
  | zero =>
    simp [evenCountWords]
  | succ k ih =>
    -- Every `v ∈ evenCountWords t (2 * (k + 1))` has `v 0` occurring at least twice, so there is
    -- a least `j : Fin (2 * k + 1)` with `v j.succ = v 0`. Deleting positions `0` and `j.succ`
    -- injects `evenCountWords t (2 * (k + 1))` into
    -- `Fin (2 * k + 1) × Fin t × evenCountWords t (2 * k)`!
    let delTwo (j : Fin (2 * k + 1)) (v : Fin (2 * (k + 1)) → Fin t) : Fin (2 * k) → Fin t :=
      fun r =>
        let r' : Fin (2 * k + 1) := j.succAbove r
        v r'.succ
    have hfind (v : Fin (2 * (k + 1)) → Fin t) (hv : v ∈ evenCountWords t (2 * (k + 1))) :
        ∃ j : Fin (2 * k + 1), v j.succ = v 0 := by
      have hev := (mem_filter.mp hv).2 (v 0)
      have hpos : 0 < #(univ.filter fun r : Fin (2 * (k + 1)) => v r = v 0) :=
        Finset.card_pos.mpr ⟨0, by simp⟩
      have hge2 : 2 ≤ #(univ.filter fun r : Fin (2 * (k + 1)) => v r = v 0) := by
        obtain ⟨c, hc⟩ := hev; omega
      obtain ⟨r, hr, hr0⟩ := Finset.exists_mem_ne
        (s := univ.filter fun r : Fin (2 * (k + 1)) => v r = v 0) (by omega) 0
      refine ⟨r.pred hr0, ?_⟩
      simpa using (mem_filter.mp hr).2
    -- Map `evenCountWords t (2 * (k + 1))` injectively into `Fin (2 * k + 1) ×ˢ univ ×ˢ
    -- evenCountWords t (2 * k)`.
    let target : Finset (Fin (2 * k + 1) × Fin t × (Fin (2 * k) → Fin t)) :=
      (univ : Finset (Fin (2 * k + 1))) ×ˢ ((univ : Finset (Fin t)) ×ˢ evenCountWords t (2 * k))
    have hcard_le : #(evenCountWords t (2 * (k + 1))) ≤ #target := by
      refine Finset.card_le_card_of_injOn
        (fun v => if h : ∃ j : Fin (2 * k + 1), v j.succ = v 0 then
          (Classical.choose h, v 0, delTwo (Classical.choose h) v)
          else (⟨0, by omega⟩, v 0, delTwo ⟨0, by omega⟩ v)) ?_ ?_
      · intro v hv
        have hex := hfind v hv
        simp only [hex, ↓reduceDIte, target, Finset.mem_coe, mem_product, mem_univ, true_and]
        set j := Classical.choose hex
        have hj : v j.succ = v 0 := Classical.choose_spec hex
        simp only [Finset.mem_coe, evenCountWords, mem_filter, mem_univ, true_and] at hv ⊢
        intro a
        -- Count occurrences of `a` in `v` vs `delTwo j v`:
        -- `Fin (2 * (k + 1))` partitions into `{0}`, `{j.succ}`, and `{r.succ | r ≠ j}` (image of
        -- `j.succAbove`).
        have hcount :
            #(univ.filter fun r : Fin (2 * (k + 1)) => v r = a) =
              #(univ.filter fun r : Fin (2 * k) => delTwo j v r = a) +
                (if v 0 = a then 2 else 0) := by
          have hpart :
              (univ.filter fun r : Fin (2 * (k + 1)) => v r = a) =
                ((univ.filter fun r : Fin (2 * k) => delTwo j v r = a).map
                  ⟨fun r => (j.succAbove r).succ, fun _ _ h =>
                    Fin.succAbove_right_injective (Fin.succ_injective _ h)⟩) ∪
                (if v 0 = a then {0, j.succ} else ∅) := by
            ext r
            simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
            · split_ifs with h0
              · simp [h0]
              · simp only [h0, Finset.notMem_empty, or_false, false_iff, not_exists]
                intro x hx; exact Fin.succ_ne_zero _ hx.2
            · by_cases hrj : r' = j
              · subst hrj
                split_ifs with h0
                · simp [hj, h0]
                · simp only [hj, h0, Finset.notMem_empty, or_false, false_iff, not_exists]
                  intro x hx
                  exact Fin.succAbove_ne j x (Fin.succ_injective _ hx.2)
              · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hrj
                have hne0 : (j.succAbove x).succ ≠ 0 := Fin.succ_ne_zero _
                have hnej : (j.succAbove x).succ ≠ j.succ :=
                  fun h => Fin.succAbove_ne j x (Fin.succ_injective _ h)
                split_ifs with h0
                · simp only [mem_insert, mem_singleton, hne0, hnej, or_self, or_false]
                  constructor
                  · intro h; exact ⟨x, h, rfl⟩
                  · rintro ⟨x', hx', heq⟩
                    have : x' = x := Fin.succAbove_right_injective (Fin.succ_injective _ heq)
                    rwa [← this]
                · simp only [Finset.notMem_empty, or_false]
                  constructor
                  · intro h; exact ⟨x, h, rfl⟩
                  · rintro ⟨x', hx', heq⟩
                    have : x' = x := Fin.succAbove_right_injective (Fin.succ_injective _ heq)
                    rwa [← this]
          rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
          · congr 1
            split_ifs
            · rw [Finset.card_pair (Fin.succ_ne_zero j).symm]
            · simp
          · rw [Finset.disjoint_left]
            intro r hr₁ hr₂
            obtain ⟨x, _, rfl⟩ := mem_map.mp hr₁
            split_ifs at hr₂ with h0
            · simp only [mem_insert, mem_singleton] at hr₂
              rcases hr₂ with h | h
              · exact Fin.succ_ne_zero _ h
              · exact Fin.succAbove_ne j x (Fin.succ_injective _ h)
            · simp at hr₂
        have hev_v := hv a
        rw [hcount] at hev_v
        split_ifs at hev_v
        · obtain ⟨c, hc⟩ := hev_v; exact ⟨c - 1, by omega⟩
        · simpa using hev_v
      · intro v₁ hv₁ v₂ hv₂ heq
        have hex₁ := hfind v₁ hv₁
        have hex₂ := hfind v₂ hv₂
        simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
        obtain ⟨hj_eq, h0_eq, hdel_eq⟩ := heq
        set j₁ := Classical.choose hex₁
        set j₂ := Classical.choose hex₂
        have hj₁ : v₁ j₁.succ = v₁ 0 := Classical.choose_spec hex₁
        have hj₂ : v₂ j₂.succ = v₂ 0 := Classical.choose_spec hex₂
        funext r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · exact h0_eq
        · by_cases hrj : r' = j₁
          · rw [hrj, hj₁, hj_eq, hj₂, h0_eq]
          · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hrj
            have hstep := congrFun hdel_eq x
            dsimp only [delTwo] at hstep
            rwa [← hj_eq] at hstep
    calc #(evenCountWords t (2 * (k + 1)))
        ≤ #target := hcard_le
      _ = (2 * k + 1) * (t * #(evenCountWords t (2 * k))) := by
          simp [target, Finset.card_product]
      _ ≤ (2 * k + 1) * (t * ((2 * k - 1).doubleFactorial * t ^ k)) := by
          gcongr
      _ = (2 * (k + 1) - 1).doubleFactorial * t ^ (k + 1) := by
          have hdf : (2 * (k + 1) - 1).doubleFactorial =
              (2 * k + 1) * (2 * k - 1).doubleFactorial := by
            rcases k with _ | k
            · decide
            · change (2 * k + 3).doubleFactorial = (2 * k + 3) * (2 * k + 1).doubleFactorial
              rw [Nat.doubleFactorial_add_two]
          rw [hdf, pow_succ]
          ring

/-- `(2 * k - 1)!! ≤ (2 * k) ^ k` for all `k`. -/
private lemma doubleFactorial_le_pow (k : ℕ) :
    (2 * k - 1).doubleFactorial ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdf : (2 * (k + 1) - 1).doubleFactorial =
        (2 * k + 1) * (2 * k - 1).doubleFactorial := by
      rcases k with _ | k
      · decide
      · change (2 * k + 3).doubleFactorial = (2 * k + 3) * (2 * k + 1).doubleFactorial
        rw [Nat.doubleFactorial_add_two]
    rw [hdf, pow_succ']
    refine Nat.mul_le_mul (by omega) ?_
    exact ih.trans (Nat.pow_le_pow_left (by omega) k)

/-- Ordered product of `q` matrices `A (v 0) * ... * A (v (q - 1))`. -/
@[expose] def matWordProd {d t q : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ)
    (v : Fin q → Fin t) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn fun r : Fin q => A (v r)).prod

/-- `matWordProd A v` equals the list product of `r ↦ A (v r)`. -/
theorem matWordProd_eq_ofFn_prod {d t q : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ)
    (v : Fin q → Fin t) :
    matWordProd A v = (List.ofFn fun r : Fin q => A (v r)).prod :=
  rfl

/-- `matWordProd` depends only on the values of `A` along the word `v`. -/
theorem matWordProd_congr {d t q : ℕ} {A B : Fin t → Matrix (Fin d) (Fin d) ℂ}
    {v : Fin q → Fin t} (h : ∀ r : Fin q, A (v r) = B (v r)) :
    matWordProd A v = matWordProd B v := by
  unfold matWordProd
  congr 2
  funext r
  exact h r

/-- Norm of an ordered product of norm-`≤ 1` matrices is at most `1`. -/
theorem matWordProd_norm_le {d t q : ℕ} {A : Fin t → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, ‖A i‖ ≤ 1) (v : Fin q → Fin t) :
    ‖matWordProd A v‖ ≤ 1 := by
  unfold matWordProd
  have hlist (L : List (Matrix (Fin d) (Fin d) ℂ)) (hL : ∀ M ∈ L, ‖M‖ ≤ 1) :
      ‖L.prod‖ ≤ 1 := by
    induction L with
    | nil =>
      rcases eq_or_ne d 0 with rfl | hd
      · have h0 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
        rw [List.prod_nil, h0, norm_zero]; exact zero_le_one
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        simp
    | cons M Ms ih =>
      rw [List.prod_cons]
      have hM := hL M (by simp)
      have hMs := ih (fun N hN => hL N (by simp [hN]))
      calc ‖M * Ms.prod‖ ≤ ‖M‖ * ‖Ms.prod‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hM hMs (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  refine hlist _ fun M hM => ?_
  rw [List.mem_ofFn] at hM
  obtain ⟨r, rfl⟩ := hM
  exact hA (v r)

/-- Expansion of `(∑ i, c i • A i)^q` as a sum over `q`-tuples `v : Fin q → Fin t`. -/
theorem sum_smul_pow_eq_sum_matWordProd {d t : ℕ} (q : ℕ)
    (c : Fin t → ℝ) (A : Fin t → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i : Fin t, c i • A i) ^ q =
      ∑ v : Fin q → Fin t, (∏ r : Fin q, c (v r)) • matWordProd A v := by
  induction q with
  | zero =>
    simp [matWordProd]
  | succ q ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    -- Reindex `(i : Fin t) × (v : Fin q → Fin t)` to `w : Fin (q + 1) → Fin t` via `Fin.cons`.
    let e : Fin t × (Fin q → Fin t) ≃ (Fin (q + 1) → Fin t) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun r => w r.succ)
        left_inv := fun ⟨i, v⟩ => by ext <;> simp
        right_inv := fun w => by ext r; refine Fin.cases ?_ ?_ r <;> simp }
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv e (by simp) fun ⟨i, v⟩ _ => ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp [matWordProd, List.ofFn_succ]

/-- Expected product of Rademacher signs along a tuple `v : Fin q → Fin t`: equals `1` if
`v ∈ evenCountWords t q`, and `0` otherwise. -/
private lemma expect_prod_radSign_eq {t q : ℕ} (v : Fin q → Fin t) :
    (∑ ε : BitString t, ∏ r : Fin q, radSign (ε (v r))) / (2 : ℝ) ^ t =
      if v ∈ evenCountWords t q then 1 else 0 := by
  have hgroup (ε : BitString t) :
      ∏ r : Fin q, radSign (ε (v r)) =
        ∏ i : Fin t, (radSign (ε i)) ^ #(univ.filter fun r : Fin q => v r = i) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := v) (t := (univ : Finset (Fin t)))
      (fun _ _ => mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hconst : ∀ r ∈ univ.filter (fun r : Fin q => v r = i),
        radSign (ε (v r)) = radSign (ε i) := fun r hr => by rw [(mem_filter.mp hr).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  simp_rw [hgroup]
  rw [← Fintype.prod_sum (fun i b => (radSign b) ^ #(univ.filter fun r : Fin q => v r = i))]
  have hfactor (i : Fin t) :
      ∑ b : Bool, (radSign b) ^ #(univ.filter fun r : Fin q => v r = i) =
        if Even #(univ.filter fun r : Fin q => v r = i) then 2 else 0 := by
    rw [Fintype.sum_bool]
    simp only [radSign, ↓reduceIte, Bool.false_eq_true, one_pow]
    by_cases hev : Even #(univ.filter fun r : Fin q => v r = i)
    · rw [hev.neg_one_pow]; simp only [hev, ↓reduceIte]; norm_num
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; simp only [hev, ↓reduceIte]; norm_num
  simp_rw [hfactor]
  by_cases hv : v ∈ evenCountWords t q
  · simp only [hv, ↓reduceIte]
    have hall : ∀ i : Fin t, Even #(univ.filter fun r : Fin q => v r = i) :=
      (mem_filter.mp hv).2
    have hprod : ∏ i : Fin t, (if Even #(univ.filter fun r : Fin q => v r = i) then
        (2 : ℝ) else 0) = (2 : ℝ) ^ t := by
      simp [hall]
    rw [hprod, div_self (by positivity)]
  · simp only [hv, ↓reduceIte]
    simp only [evenCountWords, mem_filter, mem_univ, true_and, not_forall] at hv
    obtain ⟨i₀, hi₀⟩ := hv
    have hprod : ∏ i : Fin t, (if Even #(univ.filter fun r : Fin q => v r = i) then
        (2 : ℝ) else 0) = 0 := Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    rw [hprod, zero_div]

/-- **Deterministic Rademacher Trace-Moment Bound (`lem:bound_with_Rad`, double-factorial form)**:
for any `d × d` complex matrices `A₁, ..., Aₜ` with `‖A_i‖ ≤ 1` and any positive even `q = 2 * k`,
`𝔼_ε [Re Tr ((∑ radSign (ε i) • A i)^(2k))] ≤ d * (2k - 1)!! * t^k ≤ d * (2 k * t)^k`. -/
theorem bound_with_Rad_det {d t : ℕ} (A : Fin t → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (k : ℕ) :
    (∑ ε : BitString t,
        ((∑ i : Fin t, radSign (ε i) • A i) ^ (2 * k)).trace.re) / (2 : ℝ) ^ t ≤
      (d : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (t : ℝ) ^ k := by
  classical
  have hexp (ε : BitString t) :
      ((∑ i : Fin t, radSign (ε i) • A i) ^ (2 * k)).trace.re =
        ∑ v : Fin (2 * k) → Fin t,
          (∏ r : Fin (2 * k), radSign (ε (v r))) * (matWordProd A v).trace.re := by
    rw [sum_smul_pow_eq_sum_matWordProd, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_div]
  have hinner (v : Fin (2 * k) → Fin t) :
      (∑ ε : BitString t, (∏ r : Fin (2 * k), radSign (ε (v r))) * (matWordProd A v).trace.re) /
          (2 : ℝ) ^ t =
        (if v ∈ evenCountWords t (2 * k) then 1 else 0) * (matWordProd A v).trace.re := by
    rw [← Finset.sum_mul, mul_div_right_comm, expect_prod_radSign_eq]
  simp_rw [hinner]
  calc ∑ v : Fin (2 * k) → Fin t,
          (if v ∈ evenCountWords t (2 * k) then (1 : ℝ) else 0) * (matWordProd A v).trace.re
      ≤ ∑ v : Fin (2 * k) → Fin t,
          (if v ∈ evenCountWords t (2 * k) then (1 : ℝ) else 0) * (d : ℝ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · rw [one_mul, one_mul]
          exact (re_trace_le _).trans (by
            have h1 := matWordProd_norm_le hA v
            calc (d : ℝ) * ‖matWordProd A v‖ ≤ (d : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
              _ = (d : ℝ) := mul_one _)
        · simp
    _ = (#(evenCountWords t (2 * k)) : ℝ) * (d : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_boole]; simp
    _ ≤ (((2 * k - 1).doubleFactorial * t ^ k : ℕ) : ℝ) * (d : ℝ) := by
        gcongr
        exact_mod_cast card_evenCountWords_le t k
    _ = (d : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (t : ℝ) ^ k := by
        push_cast; ring

/-- **Rademacher Trace-Moment Bound (`lem:bound_with_Rad`)**: for independent random `d × d`
matrices `X_i` on a finite product space with `‖X_i‖ ≤ 1` and even `q = 2 * k ≥ 2`,
`𝔼_{X, ε} [Re Tr ((∑ radSign (ε i) • X i)^q)] ≤ d * (q * t)^(q / 2)`. -/
theorem bound_with_Rad {d t : ℕ} {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (X : Fin t → α → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i a, ‖X i a‖ ≤ 1) {q : ℕ} (hq_even : Even q) :
    ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
        ((∑ ε : BitString t, ((∑ i : Fin t, radSign (ε i) • X i (ω i)) ^ q).trace.re) /
          (2 : ℝ) ^ t) ≤
      (d : ℝ) * ((q : ℝ) * (t : ℝ)) ^ (q / 2) := by
  obtain ⟨k, rfl⟩ := hq_even
  have hhalf : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hhalf, h2k]
  have hprod_sum : ∑ ω : Fin t → α, ∏ i : Fin t, (μ i (ω i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun i a => (μ i a).toReal)]
    exact Finset.prod_eq_one fun i _ => sum_toReal (μ i)
  have hdf : ((2 * k - 1).doubleFactorial : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k := by
    exact_mod_cast doubleFactorial_le_pow k
  calc ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
          ((∑ ε : BitString t, ((∑ i : Fin t, radSign (ε i) • X i (ω i)) ^ (2 * k)).trace.re) /
            (2 : ℝ) ^ t)
      ≤ ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
          ((d : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (t : ℝ) ^ k) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (bound_with_Rad_det (fun i => X i (ω i)) (fun i => hX i _) k)
            (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    _ = (d : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (t : ℝ) ^ k := by
        rw [← Finset.sum_mul, hprod_sum, one_mul]
    _ ≤ (d : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (t : ℝ) ^ k := by gcongr
    _ = (d : ℝ) * (((2 * k : ℕ) : ℝ) * (t : ℝ)) ^ k := by rw [mul_pow]; ring

/-! ### Convexity of `A ↦ Re Tr (A ^ (2 * k))` on Hermitian Matrices -/

/-- For every `k ≥ 1` and real `x, y`,
`∑ r ∈ range (2 * k - 1), x ^ r * y ^ (2 * k - 2 - r) ≥ 0`. -/
private lemma sum_pow_even_nonneg (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) :
    0 ≤ ∑ r ∈ Finset.range (2 * k - 1), x ^ r * y ^ (2 * k - 2 - r) := by
  by_cases hxy : x = y
  · subst hxy
    have hterm (r : ℕ) (hr : r ∈ Finset.range (2 * k - 1)) :
        x ^ r * x ^ (2 * k - 2 - r) = x ^ (2 * k - 2) := by
      rw [← pow_add]
      congr 1
      have : r < 2 * k - 1 := Finset.mem_range.mp hr
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hexp : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [hexp, pow_mul]
    positivity
  · -- `(x - y) * ∑ r, x^r y^(2k-2-r) = x^(2k-1) - y^(2k-1)` has the same sign as `x - y`!
    have hgeom : (x - y) * ∑ r ∈ Finset.range (2 * k - 1), x ^ r * y ^ (2 * k - 2 - r) =
        x ^ (2 * k - 1) - y ^ (2 * k - 1) := by
      have h := geom_sum₂_mul x y (2 * k - 1)
      rw [mul_comm] at h
      convert h using 2
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpow_lt : x ^ (2 * k - 1) < y ^ (2 * k - 1) := hodd.strictMono_pow hlt
      nlinarith
    · have hpow_gt : y ^ (2 * k - 1) < x ^ (2 * k - 1) := hodd.strictMono_pow hgt
      nlinarith

/-- For Hermitian `A, H` and `k ≥ 1`,
`∑ r ∈ range (2 * k - 1), Re Tr (H * A^r * H * A^(2k-2-r)) ≥ 0`. -/
private lemma re_trace_sum_quad_nonneg {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ∑ r ∈ Finset.range (2 * k - 1),
      (H * A ^ r * H * A ^ (2 * k - 2 - r)).trace.re := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let ev : Fin d → ℝ := hA.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hApow (m : ℕ) : A ^ m = U * (D ^ m) * Uᴴ := by
    induction m with
    | zero => simp [hU_mul']
    | succ m ih =>
      rw [pow_succ, ih, hA_eq, pow_succ]
      calc U * D ^ m * Uᴴ * (U * D * Uᴴ)
          = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * H * U
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have hterm (r : ℕ) :
      (H * A ^ r * H * A ^ (2 * k - 2 - r)).trace.re =
        ∑ i : Fin d, ∑ j : Fin d, ‖B i j‖ ^ 2 * (ev i) ^ r * (ev j) ^ (2 * k - 2 - r) := by
    have htr_eq :
        (H * A ^ r * H * A ^ (2 * k - 2 - r)).trace =
          (B * D ^ r * B * D ^ (2 * k - 2 - r)).trace := by
      rw [hApow r, hApow (2 * k - 2 - r)]
      calc (H * (U * D ^ r * Uᴴ) * H * (U * D ^ (2 * k - 2 - r) * Uᴴ)).trace
          = (Uᴴ * (H * (U * D ^ r * Uᴴ) * H * (U * D ^ (2 * k - 2 - r)))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (B * D ^ r * B * D ^ (2 * k - 2 - r)).trace := by
            simp only [B, Matrix.mul_assoc]
    rw [htr_eq]
    have hDpow (m : ℕ) : D ^ m = Matrix.diagonal (fun i => ((ev i : ℂ) ^ m)) := by
      dsimp only [D]; rw [Matrix.diagonal_pow]; rfl
    rw [hDpow r, hDpow (2 * k - 2 - r)]
    have htr_diag :
        (B * Matrix.diagonal (fun i => (ev i : ℂ) ^ r) * B *
            Matrix.diagonal (fun i => (ev i : ℂ) ^ (2 * k - 2 - r))).trace.re =
          ∑ j : Fin d, ∑ i : Fin d,
            (B j i * (ev i : ℂ) ^ r * B i j * (ev j : ℂ) ^ (2 * k - 2 - r)).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]
    rw [htr_diag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hBij : B j i = starRingEnd ℂ (B i j) := by
      have := congrFun (congrFun hB.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hmul : B j i * ((ev i : ℂ) ^ r) * B i j * ((ev j : ℂ) ^ (2 * k - 2 - r)) =
        (((‖B i j‖ ^ 2 * (ev i) ^ r * (ev j) ^ (2 * k - 2 - r) : ℝ)) : ℂ) := by
      rw [hBij]
      have hnorm : starRingEnd ℂ (B i j) * B i j = ((‖B i j‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      push_cast
      linear_combination (ev i : ℂ) ^ r * (ev j : ℂ) ^ (2 * k - 2 - r) * hnorm
    rw [hmul, Complex.ofReal_re]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ => ?_
  have hfac :
      ∑ r ∈ Finset.range (2 * k - 1),
          ‖B i j‖ ^ 2 * (ev i) ^ r * (ev j) ^ (2 * k - 2 - r) =
        ‖B i j‖ ^ 2 * ∑ r ∈ Finset.range (2 * k - 1), (ev i) ^ r * (ev j) ^ (2 * k - 2 - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfac]
  exact mul_nonneg (sq_nonneg _) (sum_pow_even_nonneg k hk (ev i) (ev j))

/-- Derivative of `s ↦ (A + s • H) ^ m` at `s`. -/
private lemma hasDerivAt_add_smul_pow {d : ℕ} (A H : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => (A + x • H) ^ m)
      (∑ r ∈ Finset.range m, (A + s • H) ^ r * H * (A + s • H) ^ (m - 1 - r)) s := by
  induction m with
  | zero =>
    simp [hasDerivAt_const]
  | succ m ih =>
    have hbase : HasDerivAt (fun x : ℝ => A + x • H) H s := by
      simpa using ((hasDerivAt_id s).smul_const H).const_add A
    have hprod := ih.mul hbase
    have hrew : (fun x : ℝ => (A + x • H) ^ (m + 1)) =
        fun x => (A + x • H) ^ m * (A + x • H) := by
      ext x; rw [pow_succ]
    rw [hrew]
    convert hprod using 1
    rw [Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hexp : m - r = (m - 1 - r) + 1 := by omega
    simp only [hexp, pow_succ, Matrix.mul_assoc]

/-- First derivative of `s ↦ Re Tr ((A + s • H) ^ q)` is `q * Re Tr (H * (A + s • H) ^ (q - 1))`. -/
private lemma hasDerivAt_re_trace_pow {d : ℕ} (A H : Matrix (Fin d) (Fin d) ℂ)
    {q : ℕ} (hq : 1 ≤ q) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ((A + x • H) ^ q).trace.re)
      ((q : ℝ) * (H * (A + s • H) ^ (q - 1)).trace.re) s := by
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => M.trace.re
          map_add' := fun M N => by simp
          map_smul' := fun c M => by simp [Complex.real_smul] }
      cont := by
        have h : (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) =
            fun M => ∑ i : Fin d, (M i i).re := by ext M; simp [Matrix.trace]
        rw [h]
        fun_prop }
  have hcomp : HasDerivAt (fun x : ℝ => ((A + x • H) ^ q).trace.re)
      (L (∑ r ∈ Finset.range q, (A + s • H) ^ r * H * (A + s • H) ^ (q - 1 - r))) s :=
    L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_add_smul_pow A H q s)
  convert hcomp using 1
  change ((q : ℝ) * (H * (A + s • H) ^ (q - 1)).trace.re) =
    (∑ r ∈ Finset.range q, (A + s • H) ^ r * H * (A + s • H) ^ (q - 1 - r)).trace.re
  rw [Matrix.trace_sum, Complex.re_sum]
  have hterm (r : ℕ) (hr : r ∈ Finset.range q) :
      ((A + s • H) ^ r * H * (A + s • H) ^ (q - 1 - r)).trace.re =
        (H * (A + s • H) ^ (q - 1)).trace.re := by
    have hrq : r < q := Finset.mem_range.mp hr
    have htr : ((A + s • H) ^ r * H * (A + s • H) ^ (q - 1 - r)).trace =
        (H * (A + s • H) ^ (q - 1)).trace := by
      rw [Matrix.trace_mul_comm ((A + s • H) ^ r * H), ← Matrix.mul_assoc, ← pow_add,
        show q - 1 - r + r = q - 1 by omega, Matrix.trace_mul_comm]
    rw [htr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Trace-Power Convexity**: for any Hermitian matrices `A, H` and positive even `q = 2 * k`,
the function `s ↦ Re Tr ((A + s • H) ^ (2 * k))` is convex on `ℝ`. -/
theorem trace_pow_convex_line {d : ℕ} {A H : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    ConvexOn ℝ Set.univ (fun s : ℝ => ((A + s • H) ^ (2 * k)).trace.re) := by
  let f : ℝ → ℝ := fun s => ((A + s • H) ^ (2 * k)).trace.re
  let f' : ℝ → ℝ := fun s => ((2 * k : ℕ) : ℝ) * (H * (A + s • H) ^ (2 * k - 1)).trace.re
  have hf_deriv : ∀ s, HasDerivAt f (f' s) s :=
    fun s => hasDerivAt_re_trace_pow A H (by omega) s
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => ((2 * k : ℕ) : ℝ) * (H * M).trace.re
          map_add' := fun M N => by simp [mul_add]
          map_smul' := fun c M => by simp [Complex.real_smul]; ring }
      cont := by
        have h : (fun M : Matrix (Fin d) (Fin d) ℂ => ((2 * k : ℕ) : ℝ) * (H * M).trace.re) =
            fun M => ((2 * k : ℕ) : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (H i j * M j i).re := by
          ext M; simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum]
        rw [h]; fun_prop }
  have hf'_deriv (s : ℝ) :
      HasDerivAt f'
        (((2 * k : ℕ) : ℝ) * ∑ r ∈ Finset.range (2 * k - 1),
          (H * (A + s • H) ^ r * H * (A + s • H) ^ (2 * k - 2 - r)).trace.re) s := by
    have hcomp : HasDerivAt f'
        (L (∑ r ∈ Finset.range (2 * k - 1),
          (A + s • H) ^ r * H * (A + s • H) ^ (2 * k - 1 - 1 - r))) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_add_smul_pow A H (2 * k - 1) s)
    convert hcomp using 1
    change (((2 * k : ℕ) : ℝ) * ∑ r ∈ Finset.range (2 * k - 1),
        (H * (A + s • H) ^ r * H * (A + s • H) ^ (2 * k - 2 - r)).trace.re) =
      ((2 * k : ℕ) : ℝ) * (H * ∑ r ∈ Finset.range (2 * k - 1),
        (A + s • H) ^ r * H * (A + s • H) ^ (2 * k - 1 - 1 - r)).trace.re
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_assoc]
    congr 2
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (hf_deriv s).hasDerivWithinAt)
    (fun s _ => (hf'_deriv s).hasDerivWithinAt) fun s _ => ?_
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have hAsH : (A + s • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      hA.eq, hH.eq]
  exact re_trace_sum_quad_nonneg hAsH hH k hk

/-- Two-point convexity of `M ↦ Re Tr (M ^ (2 * k))` on Hermitian matrices. -/
theorem trace_pow_two_point_convex {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) (hk : 1 ≤ k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • A + b • B) ^ (2 * k)).trace.re ≤
      a * (A ^ (2 * k)).trace.re + b * (B ^ (2 * k)).trace.re := by
  have hH : (B - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hA.eq, hB.eq]
  have hconv := (trace_pow_convex_line hA hH k hk).2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 : ℝ)) ha hb hab
  have hcomb : A + b • (B - A) = a • A + b • B := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  simpa [smul_eq_mul, hcomb] using hconv

/-- **Jensen's Inequality for Trace Powers**: for any finite convex combination of Hermitian
matrices `M ω` and positive even `q = 2 * k`,
`Re Tr ((∑ w ω • M ω) ^ (2 * k)) ≤ ∑ w ω * Re Tr ((M ω) ^ (2 * k))`. -/
theorem trace_pow_jensen {d : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hM : ∀ i ∈ s, (M i).IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    ((∑ i ∈ s, w i • M i) ^ (2 * k)).trace.re ≤
      ∑ i ∈ s, w i * ((M i) ^ (2 * k)).trace.re := by
  classical
  induction s using Finset.induction generalizing w with
  | empty => simp at hsum
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    rw [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (mem_insert_self a t)
    set rest : ℝ := ∑ i ∈ t, w i
    have hrest_nonneg : 0 ≤ rest := Finset.sum_nonneg fun i hi => hw i (mem_insert_of_mem hi)
    rcases eq_or_lt_of_le hrest_nonneg with hrest0 | hrest_pos
    · have hwi0 : ∀ i ∈ t, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi => hw i (mem_insert_of_mem hi)).mp hrest0.symm
      have hwa1 : w a = 1 := by linarith
      have hz1 : ∑ i ∈ t, w i • M i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_smul]
      have hz2 : ∑ i ∈ t, w i * ((M i) ^ (2 * k)).trace.re = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul]
      rw [hwa1, one_smul, one_mul, hz1, hz2, add_zero, add_zero]
    · let w' : ι → ℝ := fun i => w i / rest
      have hw' : ∀ i ∈ t, 0 ≤ w' i := fun i hi =>
        div_nonneg (hw i (mem_insert_of_mem hi)) hrest_pos.le
      have hsum' : ∑ i ∈ t, w' i = 1 := by
        simp only [w', ← Finset.sum_div]; exact div_self hrest_pos.ne'
      let R : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ t, w' i • M i
      have hR_herm : R.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Matrix.conjTranspose_smul, star_trivial, (hM i (mem_insert_of_mem hi)).eq]
      have hR_scale : ∑ i ∈ t, w i • M i = rest • R := by
        simp only [R, Finset.smul_sum, smul_smul, w']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_cancel₀ _ hrest_pos.ne']
      rw [hR_scale]
      have htwo := trace_pow_two_point_convex (hM a (mem_insert_self a t)) hR_herm k hk
        hwa hrest_pos.le hsum
      have hih := ih w' hw' hsum' (fun i hi => hM i (mem_insert_of_mem hi))
      calc ((w a • M a + rest • R) ^ (2 * k)).trace.re
          ≤ w a * ((M a) ^ (2 * k)).trace.re + rest * (R ^ (2 * k)).trace.re := htwo
        _ ≤ w a * ((M a) ^ (2 * k)).trace.re +
              rest * ∑ i ∈ t, w' i * ((M i) ^ (2 * k)).trace.re := by gcongr
        _ = w a * ((M a) ^ (2 * k)).trace.re +
              ∑ i ∈ t, w i * ((M i) ^ (2 * k)).trace.re := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [w']; field_simp [hrest_pos.ne']

/-! ### Symmetrized Trace Moment Without Rademacher Signs (`lem:trace_moment_no_rad`) -/

/-- Marginal expectation of the `i`-th coordinate under a product PMF on `Fin t → α`. -/
private lemma sum_prod_toReal_smul_coord {d t : ℕ} {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (X : Fin t → α → Matrix (Fin d) (Fin d) ℂ) (i : Fin t) :
    ∑ ω' : Fin t → α, (∏ j : Fin t, (μ j (ω' j)).toReal) • X i (ω' i) =
      ∑ a : α, (μ i a).toReal • X i a := by
  let _ : DecidableEq α := Classical.decEq α
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin t → α => ω' i)
    (t := (univ : Finset α)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfix : ∀ ω' ∈ univ.filter (fun ω' : Fin t → α => ω' i = a),
      (∏ j : Fin t, (μ j (ω' j)).toReal) • X i (ω' i) =
        (∏ j : Fin t, (μ j (ω' j)).toReal) • X i a := fun ω' hω' => by
    rw [(mem_filter.mp hω').2]
  rw [Finset.sum_congr rfl hfix, ← Finset.sum_smul]
  congr 1
  have hfib :
      ∑ ω' ∈ univ.filter (fun ω' : Fin t → α => ω' i = a),
          ∏ j : Fin t, (μ j (ω' j)).toReal =
        ∑ ω' : Fin t → α,
          ∏ j : Fin t, (if j = i then (if ω' j = a then (μ j a).toReal else 0)
            else (μ j (ω' j)).toReal) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hω' : ω' i = a
    · simp only [hω', ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hω']
      · simp [hji]
    · simp only [hω', ↓reduceIte]
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hω'])).symm
  have hps := Fintype.prod_sum
    (fun j b => if j = i then (if b = a then (μ j a).toReal else 0) else (μ j b).toReal)
  rw [hfib, ← hps, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have hrest :
      ∏ j ∈ univ.erase i, ∑ b : α,
          (if j = i then (if b = a then (μ j a).toReal else 0) else (μ j b).toReal) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, sum_toReal]
  rw [hrest, mul_one]
  simp

/-- **Symmetrized Trace-Moment Inequality (`lem:trace_moment_no_rad`, general scale)**:
for independent mean-zero Hermitian random matrices `X_i` with `‖X i a - X i b‖ ≤ 2 * B` and even
`q = 2 * k ≥ 2`, `𝔼 [Re Tr ((∑ X_i)^q)] ≤ d * B^q * (4 * q * t)^(q/2)` (and if `‖X i a - X i b‖ ≤ 2`
directly, e.g. `X i a = (f a - E f)/2` with `‖f a‖ ≤ 1`, then `≤ d * (q * t)^(q/2)`!). -/
theorem trace_moment_no_rad_of_diff_le {d t : ℕ} {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (X : Fin t → α → Matrix (Fin d) (Fin d) ℂ)
    (hHerm : ∀ i a, (X i a).IsHermitian)
    (hmean : ∀ i : Fin t, ∑ a : α, (μ i a).toReal • X i a = 0)
    {B : ℝ} (hB : 0 < B) (hdiff : ∀ i a b, ‖X i a - X i b‖ ≤ B)
    {q : ℕ} (hq_pos : 2 ≤ q) (hq_even : Even q) :
    ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) * ((∑ i : Fin t, X i (ω i)) ^ q).trace.re ≤
      (d : ℝ) * B ^ q * ((q : ℝ) * (t : ℝ)) ^ (q / 2) := by
  obtain ⟨k, rfl⟩ := hq_even
  have hk : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  have hhalf : (2 * k) / 2 = k := by omega
  rw [h2k, hhalf]
  have hprod_nn (ω : Fin t → α) : 0 ≤ ∏ i : Fin t, (μ i (ω i)).toReal :=
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hprod_sum : ∑ ω : Fin t → α, ∏ i : Fin t, (μ i (ω i)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun i a => (μ i a).toReal)]
    exact Finset.prod_eq_one fun i _ => sum_toReal (μ i)
  -- Step 1: Jensen over independent copy `ω'`.
  have hjensen (ω : Fin t → α) :
      ((∑ i : Fin t, X i (ω i)) ^ (2 * k)).trace.re ≤
        ∑ ω' : Fin t → α, (∏ i : Fin t, (μ i (ω' i)).toReal) *
          ((∑ i : Fin t, (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re := by
    let w : (Fin t → α) → ℝ := fun ω' => ∏ i : Fin t, (μ i (ω' i)).toReal
    let M : (Fin t → α) → Matrix (Fin d) (Fin d) ℂ :=
      fun ω' => ∑ i : Fin t, (X i (ω i) - X i (ω' i))
    have hcenter : ∑ ω' : Fin t → α, w ω' • M ω' = ∑ i : Fin t, X i (ω i) := by
      dsimp only [w, M]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hprod_sum, one_smul]
      rw [sum_prod_toReal_smul_coord μ X i, hmean i, sub_zero]
    have hM_herm : ∀ ω' ∈ (univ : Finset (Fin t → α)), (M ω').IsHermitian := fun ω' _ => by
      dsimp only [M]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_sub, (hHerm i (ω i)).eq, (hHerm i (ω' i)).eq]
    have hstep := trace_pow_jensen (univ : Finset (Fin t → α)) w M (fun ω' _ => hprod_nn ω')
      hprod_sum hM_herm k hk
    rw [hcenter] at hstep
    exact hstep
  -- Step 2: Rademacher sign symmetry on `(ω, ω')`.
  have hsign_eq (ε : BitString t) :
      ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
          (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((∑ i : Fin t, (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re =
        ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
          (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re := by
    let sw : (Fin t → α) × (Fin t → α) ≃ (Fin t → α) × (Fin t → α) :=
      { toFun := fun p =>
          (fun i => if ε i then p.2 i else p.1 i, fun i => if ε i then p.1 i else p.2 i)
        invFun := fun p =>
          (fun i => if ε i then p.2 i else p.1 i, fun i => if ε i then p.1 i else p.2 i)
        left_inv := fun ⟨ω, ω'⟩ => by
          refine Prod.ext ?_ ?_ <;> funext i <;> cases h : ε i <;> simp [h]
        right_inv := fun ⟨ω, ω'⟩ => by
          refine Prod.ext ?_ ?_ <;> funext i <;> cases h : ε i <;> simp [h] }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_equiv sw (by simp) fun ⟨ω, ω'⟩ _ => ?_
    have hwt :
        (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) =
          (∏ i : Fin t, (μ i (if ε i then ω' i else ω i)).toReal) *
            (∏ i : Fin t, (μ i (if ε i then ω i else ω' i)).toReal) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by cases ε i <;> simp [mul_comm]
    have hdiff_eq (i : Fin t) :
        X i (ω i) - X i (ω' i) =
          radSign (ε i) • (X i (if ε i then ω' i else ω i) - X i (if ε i then ω i else ω' i)) := by
      cases ε i <;> simp [radSign]
    have hsum :
        ∑ i : Fin t, (X i (ω i) - X i (ω' i)) =
          ∑ i : Fin t,
            radSign (ε i) •
              (X i (if ε i then ω' i else ω i) - X i (if ε i then ω i else ω' i)) :=
      Finset.sum_congr rfl fun i _ => hdiff_eq i
    simp only [sw, Equiv.coe_fn_mk]
    rw [hwt, hsum]
  -- Step 3: Average over `ε`, factor out `B ^ (2 * k)`, and apply `bound_with_Rad_det`.
  have hscaled (ω ω' : Fin t → α) :
      (∑ ε : BitString t,
          ((∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re) /
          (2 : ℝ) ^ t ≤
        (d : ℝ) * B ^ (2 * k) * (((2 * k : ℕ) : ℝ) * (t : ℝ)) ^ k := by
    let A : Fin t → Matrix (Fin d) (Fin d) ℂ := fun i => B⁻¹ • (X i (ω i) - X i (ω' i))
    have hA : ∀ i, ‖A i‖ ≤ 1 := fun i => by
      dsimp only [A]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
      exact (inv_mul_le_one₀ hB).mpr (hdiff i (ω i) (ω' i))
    have hpull (ε : BitString t) :
        ((∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re =
          B ^ (2 * k) * ((∑ i : Fin t, radSign (ε i) • A i) ^ (2 * k)).trace.re := by
      have hsum_eq :
          ∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i)) =
            B • ∑ i : Fin t, radSign (ε i) • A i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [A]
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [hB.ne']
      rw [hsum_eq, smul_pow, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hpull, ← Finset.mul_sum, mul_div_assoc]
    have hdet := bound_with_Rad_det A hA k
    have hdf : ((2 * k - 1).doubleFactorial : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ k := by
      exact_mod_cast doubleFactorial_le_pow k
    calc B ^ (2 * k) * ((∑ ε : BitString t,
            ((∑ i : Fin t, radSign (ε i) • A i) ^ (2 * k)).trace.re) / (2 : ℝ) ^ t)
        ≤ B ^ (2 * k) * ((d : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (t : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hdet (by positivity)
      _ ≤ B ^ (2 * k) * ((d : ℝ) * ((2 * k : ℕ) : ℝ) ^ k * (t : ℝ) ^ k) := by gcongr
      _ = (d : ℝ) * B ^ (2 * k) * (((2 * k : ℕ) : ℝ) * (t : ℝ)) ^ k := by rw [mul_pow]; ring
  calc ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
          ((∑ i : Fin t, X i (ω i)) ^ (2 * k)).trace.re
      ≤ ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) *
          ∑ ω' : Fin t → α, (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((∑ i : Fin t, (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hjensen ω) (hprod_nn ω)
    _ = ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
          (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((∑ i : Fin t, (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ => by ring
    _ = ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
          (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((∑ ε : BitString t,
              ((∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re) /
              (2 : ℝ) ^ t) := by
        have havg :
            (∑ ω : Fin t → α, ∑ ω' : Fin t → α,
              (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
                ((∑ i : Fin t, (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re) =
            (∑ ε : BitString t, ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
              (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
                ((∑ i : Fin t, radSign (ε i) • (X i (ω i) - X i (ω' i))) ^ (2 * k)).trace.re) /
              (2 : ℝ) ^ t := by
          simp_rw [← hsign_eq]
          rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
          push_cast; field_simp [show (2 : ℝ) ^ t ≠ 0 by positivity]
        rw [havg, Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (univ : Finset (BitString t)))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω' _ => by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
          (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) *
            ((d : ℝ) * B ^ (2 * k) * (((2 * k : ℕ) : ℝ) * (t : ℝ)) ^ k) :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
          mul_le_mul_of_nonneg_left (hscaled ω ω') (mul_nonneg (hprod_nn ω) (hprod_nn ω'))
    _ = (d : ℝ) * B ^ (2 * k) * (((2 * k : ℕ) : ℝ) * (t : ℝ)) ^ k := by
        simp_rw [← Finset.sum_mul]
        have h1 : ∑ ω : Fin t → α, ∑ ω' : Fin t → α,
            (∏ i : Fin t, (μ i (ω i)).toReal) * (∏ i : Fin t, (μ i (ω' i)).toReal) = 1 := by
          simp_rw [← Finset.mul_sum, hprod_sum, mul_one]
          exact hprod_sum
        rw [h1, one_mul]

/-- **Trace-Moment Inequality Without Rademacher Signs (`lem:trace_moment_no_rad`)**:
for independent mean-zero Hermitian `d × d` random matrices `X_i` with `‖X_i‖ ≤ 1` and even
`q ≥ 2`, `𝔼 [Re Tr ((∑ X_i)^q)] ≤ d * (4 * q * t)^(q / 2)`. -/
theorem trace_moment_no_rad {d t : ℕ} {α : Type*} [Fintype α]
    (μ : Fin t → PMF α) (X : Fin t → α → Matrix (Fin d) (Fin d) ℂ)
    (hHerm : ∀ i a, (X i a).IsHermitian)
    (hmean : ∀ i : Fin t, ∑ a : α, (μ i a).toReal • X i a = 0)
    (hX : ∀ i a, ‖X i a‖ ≤ 1)
    {q : ℕ} (hq_pos : 2 ≤ q) (hq_even : Even q) :
    ∑ ω : Fin t → α, (∏ i : Fin t, (μ i (ω i)).toReal) * ((∑ i : Fin t, X i (ω i)) ^ q).trace.re ≤
      (d : ℝ) * (4 * (q : ℝ) * (t : ℝ)) ^ (q / 2) := by
  have h := trace_moment_no_rad_of_diff_le μ X hHerm hmean (B := 2) two_pos
    (fun i a b => (norm_sub_le _ _).trans (by linarith [hX i a, hX i b])) hq_pos hq_even
  refine h.trans_eq ?_
  obtain ⟨k, rfl⟩ := hq_even
  have h2k : k + k = 2 * k := by omega
  have hhalf : (2 * k) / 2 = k := by omega
  rw [h2k, hhalf]
  have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
  rw [h4, mul_assoc, ← mul_pow]
  congr 2; ring


end Papers.arxiv_2411_10870
