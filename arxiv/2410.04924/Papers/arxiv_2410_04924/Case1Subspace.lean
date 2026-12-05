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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2410_04924.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Case 1 Invariant Subspace and Non-Robust Search Analysis (Section 3.1)

This module formalizes the 4-dimensional invariant subspace `span{|aa⟩, |ab⟩, |ba⟩, |bb⟩}`
for Case 1 (every subset of `completeEquipartiteGraph M N` contains `n` marked vertices and
`w = N - n` unmarked vertices), proves exact intertwining with the full coined quantum walk
operators `S`, `C(α)`, `Q(β)`, `U(α, β)`, and establishes the exact spectral decomposition,
`t`-step amplitude formulas, and quadratic speedup of Section 3.1 (`main.tex:173-295`).

## Main definitions

- `case1Type`, `case1Count`, `case1Basis`, `case1Embed`: orthonormal basis `{|aa⟩, |ab⟩, |ba⟩,
  |bb⟩}` and isometric embedding `Fin 4 → ℂ ↪ EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart`.
- `case1Shift`, `case1Coin`, `case1Query`, `case1Search`: exact `4 × 4` reduced walk matrices.
- `case1Omega`, `case1Eigenvector₁`–`case1Eigenvector₄`: exact eigenangle `ω = arccos((w-n)/N)`
  and orthonormal eigenstates (`eq:3_1_eigen`, `main.tex:248-253`).

## Main results

- `applyMatrix_searchMatrix_case1Embed`: exact intertwining of `U(α, β)` with `case1Search`.
- `case1Search_pi_pi_eq`: explicit `4 × 4` matrix matching `main.tex:231-238`.
- `case1Search_eigenvector₁`–`case1Search_eigenvector₄`: exact eigenvalue equations for `U`.
- `case1_bb_amplitude_from_bb`, `case1_bb_amplitude_from_uniform`: exact `t`-step amplitudes
  `⟨bb | U^t | bb⟩` (`main.tex:275-281`) and `⟨bb | U^t | ψ₀⟩`.
- `case1_nonrobust_quadratic_speedup`: at the nearest odd integer `t` to `π / ω`,
  `t ≤ (π / 2) * √(N / n) + 1` and `p_succ(t) ≥ 1 - ω^4 / 16` (`→ 1` as `n / N → 0`).
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Case1Basis

/-- Classification of darts of `completeEquipartiteGraph M N` into the four Case 1 types:
`0 = aa`, `1 = ab`, `2 = ba`, `3 = bb`. -/
def case1Type (M N n : ℕ) (d : (completeEquipartiteGraph M N).Dart) : Fin 4 :=
  if d.fst.2.val < n then
    if d.snd.2.val < n then 0 else 1
  else
    if d.snd.2.val < n then 2 else 3

/-- Number of darts of each Case 1 type (`0 = aa`, `1 = ab`, `2 = ba`, `3 = bb`). -/
def case1Count (M N n : ℕ) : Fin 4 → ℕ
  | 0 => M * (M - 1) * n * n
  | 1 => M * (M - 1) * n * (N - n)
  | 2 => M * (M - 1) * (N - n) * n
  | 3 => M * (M - 1) * (N - n) * (N - n)

theorem case1Count_pos {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (k : Fin 4) :
    0 < case1Count M N n k := by
  fin_cases k <;> simp only [case1Count] <;>
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2; exact hx2.2 hx1.2

private lemma card_fin_lt {N n : ℕ} (hn : n ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < n).card = n := by
  have h : (Finset.univ.filter fun j : Fin N ↦ j.val < n).card = (Finset.range n).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [h, Finset.card_range]

private lemma card_fin_not_lt {N n : ℕ} (hn : n ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ ¬j.val < n).card = N - n := by
  have hcompl := card_filter_add_not (Finset.univ : Finset (Fin N)) (fun j : Fin N ↦ j.val < n)
  rw [card_fin_lt hn, Finset.card_univ, Fintype.card_fin] at hcompl
  omega

private lemma card_dart_case1_filter {M N n : ℕ} (hn : n ≤ N) (p q : Bool) :
    (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      decide (d.fst.2.val < n) = p ∧ decide (d.snd.2.val < n) = q).card =
      M * (M - 1) * (if p then n else N - n) * (if q then n else N - n) := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun j ↦ decide (j.val < n) = p
  let S₂ : Finset (Fin N) := Finset.univ.filter fun j ↦ decide (j.val < n) = q
  let P : Finset (Fin M × Fin M) := Finset.univ.filter fun ab ↦ ab.1 ≠ ab.2
  have hbij : (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      decide (d.fst.2.val < n) = p ∧ decide (d.snd.2.val < n) = q).card =
      (P ×ˢ (S₁ ×ˢ S₂)).card := by
    refine Finset.card_bij
      (fun d _ ↦ ((d.fst.1, d.snd.1), (d.fst.2, d.snd.2)))
      (fun d hd ↦ ?_)
      (fun d₁ _ d₂ _ h ↦ ?_)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, P, S₁, S₂]
      exact ⟨d.adj, hd.1, hd.2⟩
    · simp only [Prod.mk.injEq] at h
      exact Dart.ext _ _ (Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2))
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, P, S₁, S₂] at hx
      refine ⟨⟨((x.1.1, x.2.1), (x.1.2, x.2.2)), hx.1⟩, ?_, rfl⟩
      simp [hx.2.1, hx.2.2]
  rw [hbij, Finset.card_product, Finset.card_product]
  have hP : P.card = M * (M - 1) := by
    have hdiag : (Finset.univ.filter fun ab : Fin M × Fin M ↦ ab.1 = ab.2).card = M := by
      have hc : (Finset.univ.filter fun ab : Fin M × Fin M ↦ ab.1 = ab.2).card =
          (Finset.univ : Finset (Fin M)).card :=
        Finset.card_bij (fun ab _ ↦ ab.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Prod.ext h (ha.symm.trans (h.trans hb)))
          (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hc, Finset.card_univ, Fintype.card_fin]
    have htot := card_filter_add_not (Finset.univ : Finset (Fin M × Fin M)) (fun ab ↦ ab.1 = ab.2)
    rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    change (Finset.univ.filter fun ab : Fin M × Fin M ↦ ¬ab.1 = ab.2).card = M * (M - 1)
    cases M with
    | zero => simp
    | succ m =>
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub]
      have hmul : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by ring
      omega
  have hS : ∀ b : Bool, (Finset.univ.filter fun j : Fin N ↦ decide (j.val < n) = b).card =
      if b then n else N - n := by
    intro b
    cases b with
    | true => simpa using card_fin_lt hn
    | false => simpa using card_fin_not_lt hn
  rw [hP, hS p, hS q]
  ring

theorem card_case1Type {M N n : ℕ} (hn : n ≤ N) (k : Fin 4) :
    (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case1Type M N n d = k).card = case1Count M N n k := by
  fin_cases k
  · have h := card_dart_case1_filter (M := M) hn true true
    simp only [↓reduceIte] at h
    change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case1Type M N n d = 0).card = M * (M - 1) * n * n
    rw [← h]; congr 1; ext d; unfold case1Type
    by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]
  · have h := card_dart_case1_filter (M := M) hn true false
    simp only [↓reduceIte, Bool.false_eq_true] at h
    change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case1Type M N n d = 1).card = M * (M - 1) * n * (N - n)
    rw [← h]; congr 1; ext d; unfold case1Type
    by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]; omega
  · have h := card_dart_case1_filter (M := M) hn false true
    simp only [↓reduceIte, Bool.false_eq_true] at h
    change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case1Type M N n d = 2).card = M * (M - 1) * (N - n) * n
    rw [← h]; congr 1; ext d; unfold case1Type
    by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]; omega
  · have h := card_dart_case1_filter (M := M) hn false false
    simp only [↓reduceIte, Bool.false_eq_true] at h
    change (Finset.univ.filter fun d : (completeEquipartiteGraph M N).Dart ↦
      case1Type M N n d = 3).card = M * (M - 1) * (N - n) * (N - n)
    rw [← h]; congr 1; ext d; unfold case1Type
    by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]; omega

/-- The four normalized invariant-subspace basis vectors `|aa⟩, |ab⟩, |ba⟩, |bb⟩`
(`main.tex:186-199`). -/
noncomputable def case1Basis (M N n : ℕ) (k : Fin 4) :
    EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart :=
  WithLp.toLp 2 fun d ↦
    if case1Type M N n d = k then (((Real.sqrt (case1Count M N n k) : ℝ) : ℂ))⁻¹ else 0

@[simp]
theorem case1Basis_apply (M N n : ℕ) (k : Fin 4) (d : (completeEquipartiteGraph M N).Dart) :
    (case1Basis M N n k).ofLp d =
      if case1Type M N n d = k then (((Real.sqrt (case1Count M N n k) : ℝ) : ℂ))⁻¹ else 0 := by
  unfold case1Basis; rfl

/-- Isometric embedding of a 4-dimensional state vector into
`EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart` in the `{|aa⟩, |ab⟩, |ba⟩, |bb⟩}` basis. -/
noncomputable def case1Embed (M N n : ℕ) (v : Fin 4 → ℂ) :
    EuclideanSpace ℂ (completeEquipartiteGraph M N).Dart :=
  WithLp.toLp 2 fun d ↦
    v (case1Type M N n d) / ((Real.sqrt (case1Count M N n (case1Type M N n d)) : ℝ) : ℂ)

@[simp]
theorem case1Embed_apply (M N n : ℕ) (v : Fin 4 → ℂ)
    (d : (completeEquipartiteGraph M N).Dart) :
    (case1Embed M N n v).ofLp d =
      v (case1Type M N n d) / ((Real.sqrt (case1Count M N n (case1Type M N n d)) : ℝ) : ℂ) := by
  unfold case1Embed; rfl

theorem case1Embed_eq_sum_basis (M N n : ℕ) (v : Fin 4 → ℂ) :
    case1Embed M N n v = ∑ k : Fin 4, v k • case1Basis M N n k := by
  ext d
  rw [case1Embed_apply]
  change v (case1Type M N n d) / _ = ∑ k : Fin 4, v k * (case1Basis M N n k).ofLp d
  rw [Finset.sum_eq_single (case1Type M N n d)]
  · rw [case1Basis_apply, ite_eq_left rfl, div_eq_mul_inv]
  · intro k _ hk
    rw [case1Basis_apply, ite_eq_right hk.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inner_case1Basis {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (j k : Fin 4) :
    @inner ℂ _ _ (case1Basis M N n j) (case1Basis M N n k) = if j = k then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    have hsum :
        (∑ d : (completeEquipartiteGraph M N).Dart,
          (case1Basis M N n j).ofLp d * star ((case1Basis M N n j).ofLp d)) =
        ∑ d ∈ Finset.univ.filter (fun d ↦ case1Type M N n d = j),
          ((case1Count M N n j : ℂ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : case1Type M N n d = j
      · rw [case1Basis_apply, ite_eq_left hd, ite_eq_left hd, star_inv₀, Complex.star_def,
          Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      · rw [case1Basis_apply, ite_eq_right hd, ite_eq_right hd, zero_mul]
    have hrew : (∑ i : (completeEquipartiteGraph M N).Dart,
        (case1Basis M N n j).ofLp i * (star (case1Basis M N n j).ofLp) i) =
        ∑ d : (completeEquipartiteGraph M N).Dart,
        (case1Basis M N n j).ofLp d * star ((case1Basis M N n j).ofLp d) := rfl
    rw [hrew, hsum, Finset.sum_const, card_case1Type hnN.le j, nsmul_eq_mul]
    have hpos : (case1Count M N n j : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (case1Count_pos hM hn hnN j).ne'
    exact mul_inv_cancel₀ hpos
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    change (case1Basis M N n k).ofLp d * star ((case1Basis M N n j).ofLp d) = 0
    by_cases h1 : case1Type M N n d = k
    · have h2 : case1Type M N n d ≠ j := h1 ▸ Ne.symm hjk
      rw [case1Basis_apply, case1Basis_apply, ite_eq_left h1, ite_eq_right h2, star_zero, mul_zero]
    · rw [case1Basis_apply, ite_eq_right h1, zero_mul]

theorem inner_case1Basis_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (k : Fin 4) (v : Fin 4 → ℂ) :
    @inner ℂ _ _ (case1Basis M N n k) (case1Embed M N n v) = v k := by
  rw [case1Embed_eq_sum_basis, inner_sum]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_right, inner_case1Basis hM hn hnN k k, ite_eq_left rfl, mul_one]
  · intro j _ hjk
    rw [inner_smul_right, inner_case1Basis hM hn hnN k j, ite_eq_right hjk.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_sq_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (v : Fin 4 → ℂ) :
    ‖case1Embed M N n v‖ ^ 2 = ∑ k : Fin 4, ‖v k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hpart :
      (∑ d : (completeEquipartiteGraph M N).Dart, ‖(case1Embed M N n v).ofLp d‖ ^ 2) =
      ∑ k : Fin 4, ∑ d ∈ Finset.univ.filter (fun d ↦ case1Type M N n d = k),
        ‖(case1Embed M N n v).ofLp d‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := case1Type M N n) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner :
      (∑ d ∈ Finset.univ.filter (fun d ↦ case1Type M N n d = k),
        ‖(case1Embed M N n v).ofLp d‖ ^ 2) =
      ∑ _d ∈ Finset.univ.filter (fun d ↦ case1Type M N n d = k),
        ‖v k‖ ^ 2 / (case1Count M N n k : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [case1Embed_apply, hd, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hinner, Finset.sum_const, card_case1Type hnN.le k, nsmul_eq_mul]
  have hpos : (case1Count M N n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (case1Count_pos hM hn hnN k).ne'
  field_simp [hpos]

/-- Exact 4D coordinate vector of the uniform superposition initial state (`main.tex:203-206`). -/
noncomputable def case1UniformVec (N n : ℕ) : Fin 4 → ℂ :=
  ![((n : ℝ) / (N : ℝ) : ℂ),
    ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ),
    ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ),
    (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)]

theorem case1UniformVec_entries (N n : ℕ) :
    case1UniformVec N n 0 = ((n : ℝ) / (N : ℝ) : ℂ) ∧
    case1UniformVec N n 1 = ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) ∧
    case1UniformVec N n 2 = ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) ∧
    case1UniformVec N n 3 = (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [case1UniformVec]

theorem uniformInitialState_eq_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    uniformInitialState (completeEquipartiteGraph M N) =
      case1Embed M N n (case1UniformVec N n) := by
  ext d
  rw [uniformInitialState_apply, case1Embed_apply, card_dart_completeEquipartiteGraph]
  have hMpos : (0 : ℝ) < (M * (M - 1) : ℕ) := by
    have : 0 < M * (M - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw_pos : (0 : ℝ) < (N - n : ℕ) := by exact_mod_cast (by omega : 0 < N - n)
  have htot :
      Real.sqrt ((M * (M - 1) * N ^ 2 : ℕ) : ℝ) = Real.sqrt ((M * (M - 1) : ℕ) : ℝ) * N := by
    have hcast : ((M * (M - 1) * N ^ 2 : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast, Real.sqrt_mul hMpos.le, Real.sqrt_sq hNpos.le]
  have hsqrt_prod : ∀ a b : ℕ,
      Real.sqrt ((M * (M - 1) * a * b : ℕ) : ℝ) =
        Real.sqrt ((M * (M - 1) : ℕ) : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    intro a b
    have hcast : ((M * (M - 1) * a * b : ℕ) : ℝ) =
        ((M * (M - 1) : ℕ) : ℝ) * ((a : ℝ) * (b : ℝ)) := by push_cast; ring
    rw [hcast, Real.sqrt_mul hMpos.le]
  have hsM : (Real.sqrt ((M * (M - 1) : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hMpos).ne'
  have hsNW : (Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hn_pos hw_pos)).ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwc : ((N - n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  generalize hk : case1Type M N n d = k
  fin_cases k
  · dsimp [case1UniformVec, case1Count]
    rw [htot, hsqrt_prod n n, Real.sqrt_mul_self hn_pos.le]
    push_cast; field_simp [hsM, hNc, hnc]
  · dsimp [case1UniformVec, case1Count]
    rw [htot, hsqrt_prod n (N - n)]
    push_cast; field_simp [hsM, hsNW, hNc]
  · dsimp [case1UniformVec, case1Count]
    rw [htot, hsqrt_prod (N - n) n, mul_comm ((N - n : ℕ) : ℝ) (n : ℝ)]
    push_cast; field_simp [hsM, hsNW, hNc]
  · dsimp [case1UniformVec, case1Count]
    rw [htot, hsqrt_prod (N - n) (N - n), Real.sqrt_mul_self hw_pos.le]
    push_cast; field_simp [hsM, hNc, hwc]

theorem successProb_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (v : Fin 4 → ℂ) :
    successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n) (case1Embed M N n v) =
      ‖case1Embed M N n v‖ ^ 2 - ‖v 3‖ ^ 2 := by
  rw [successProb_eq_norm_sq_sub_unmarked]
  congr 1
  have hfilt :
      (∑ d : (completeEquipartiteGraph M N).Dart,
        if !(isMarkedCase1 M N n d.fst || isMarkedCase1 M N n d.snd) then
          ‖(case1Embed M N n v).ofLp d‖ ^ 2 else 0) =
      ∑ d ∈ Finset.univ.filter (fun d ↦ case1Type M N n d = 3),
        ‖v 3‖ ^ 2 / (case1Count M N n 3 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    set flag : Bool := !(isMarkedCase1 M N n d.fst || isMarkedCase1 M N n d.snd)
    have hiff : (flag = true) ↔ case1Type M N n d = 3 := by
      dsimp only [flag]
      have hm1 : isMarkedCase1 M N n d.fst = decide (d.fst.2.val < n) :=
        isMarkedCase1_apply M N n d.fst.1 d.fst.2
      have hm2 : isMarkedCase1 M N n d.snd = decide (d.snd.2.val < n) :=
        isMarkedCase1_apply M N n d.snd.1 d.snd.2
      rw [hm1, hm2]; unfold case1Type
      by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]
    by_cases h : case1Type M N n d = 3
    · have h' : flag = true := hiff.mpr h
      rw [ite_eq_left h', ite_eq_left h, case1Embed_apply, h, norm_div, div_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    · have h' : ¬(flag = true) := fun ht ↦ h (hiff.mp ht)
      rw [ite_eq_right h', ite_eq_right h]
  rw [hfilt, Finset.sum_const, card_case1Type hnN.le 3, nsmul_eq_mul]
  have hpos : (case1Count M N n 3 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (case1Count_pos hM hn hnN 3).ne'
  field_simp [hpos]

end Case1Basis

section Case1ReducedOperators

/-- Reduced `4 × 4` shift operator `S` in `{|aa⟩, |ab⟩, |ba⟩, |bb⟩}` (`main.tex:210-216`). -/
def case1Shift : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

/-- Reduced `4 × 4` parameterized coin operator `C(α)` in `{|aa⟩, |ab⟩, |ba⟩, |bb⟩}`
(`main.tex:435-438`). -/
noncomputable def case1Coin (N n : ℕ) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  let a : ℂ := ((n : ℝ) / (N : ℝ) : ℂ)
  let b : ℂ := (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)
  let s : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ)
  !![c * a - 1, c * s, 0, 0;
     c * s, c * b - 1, 0, 0;
     0, 0, c * a - 1, c * s;
     0, 0, c * s, c * b - 1]

/-- Reduced `4 × 4` parameterized query oracle `Q(β)` in `{|aa⟩, |ab⟩, |ba⟩, |bb⟩}`
(`main.tex:446-453`). -/
noncomputable def case1Query (β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (β : ℂ)), Complex.exp (Complex.I * (β : ℂ)), 1, 1]

/-- Reduced `4 × 4` parameterized search operator `U(α, β) = S C(α) Q(β)`. -/
noncomputable def case1Search (N n : ℕ) (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  case1Shift * case1Coin N n α * case1Query β

theorem case1Search_eq (N n : ℕ) (α β : ℝ) :
    case1Search N n α β = case1Shift * case1Coin N n α * case1Query β := by
  unfold case1Search; rfl

theorem case1Shift_apply (i j : Fin 4) :
    case1Shift i j =
      (!![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  unfold case1Shift; rfl

theorem case1Coin_apply (N n : ℕ) (α : ℝ) (i j : Fin 4) :
    case1Coin N n α i j =
      (let c : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
       let a : ℂ := ((n : ℝ) / (N : ℝ) : ℂ)
       let b : ℂ := (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)
       let s : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ)
       !![c * a - 1, c * s, 0, 0;
          c * s, c * b - 1, 0, 0;
          0, 0, c * a - 1, c * s;
          0, 0, c * s, c * b - 1]) i j := by
  unfold case1Coin; rfl

theorem case1Query_apply (β : ℝ) (i j : Fin 4) :
    case1Query β i j =
      Matrix.diagonal ![Complex.exp (Complex.I * (β : ℂ)), Complex.exp (Complex.I * (β : ℂ)), 1, 1]
        i j := by
  unfold case1Query; rfl

theorem case1Search_pi_pi_eq (N n : ℕ) :
    case1Search N n Real.pi Real.pi =
      let a : ℂ := ((n : ℝ) / (N : ℝ) : ℂ)
      let b : ℂ := (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ)
      !![1 - 2 * a, -2 * s, 0, 0;
         0, 0, 2 * a - 1, 2 * s;
         -2 * s, 1 - 2 * b, 0, 0;
         0, 0, 2 * s, 2 * b - 1] := by
  have hneg : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  have hpos : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [case1Search, case1Shift, case1Coin, case1Query, Matrix.mul_apply, Fin.sum_univ_four,
      hneg, hpos] <;> norm_num

private lemma case1Type_symm (M N n : ℕ) (d : (completeEquipartiteGraph M N).Dart) :
    case1Type M N n d.symm =
      match case1Type M N n d with
      | 0 => 0
      | 1 => 2
      | 2 => 1
      | 3 => 3 := by
  unfold case1Type
  by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;> simp [h1, h2]

theorem applyMatrix_shiftMatrix_case1Embed {M N n : ℕ} (v : Fin 4 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N) (shiftMatrix (completeEquipartiteGraph M N))
        (case1Embed M N n v) =
      case1Embed M N n (case1Shift *ᵥ v) := by
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case1Embed_apply]
  rw [Finset.sum_eq_single d.symm]
  · simp only [shiftMatrix_apply, Dart.symm_symm, ↓reduceIte, one_mul, case1Embed_apply]
    rw [case1Type_symm]
    generalize hk : case1Type M N n d = k
    fin_cases k
    · simp [case1Shift, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [case1Shift, case1Count, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [case1Shift, case1Count, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [case1Shift, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro c _ hc
    have hne : d ≠ c.symm := fun h ↦ hc (by simp [h])
    simp [shiftMatrix_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem applyMatrix_queryMatrix_case1Embed {M N n : ℕ} (β : ℝ) (v : Fin 4 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N)
        (queryMatrix (completeEquipartiteGraph M N) (isMarkedCase1 M N n) β)
        (case1Embed M N n v) =
      case1Embed M N n (case1Query β *ᵥ v) := by
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case1Embed_apply]
  rw [Finset.sum_eq_single d]
  · rw [queryMatrix_apply, ite_eq_left rfl, case1Embed_apply]
    have hm1 : isMarkedCase1 M N n d.fst = decide (d.fst.2.val < n) :=
      isMarkedCase1_apply M N n d.fst.1 d.fst.2
    rw [hm1]; unfold case1Type
    by_cases h1 : d.fst.2.val < n <;> by_cases h2 : d.snd.2.val < n <;>
      simp [h1, h2, case1Query, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_div_assoc]
  · intro c _ hc
    rw [queryMatrix_apply, ite_eq_right hc.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_dart_fst_and_snd_lt {M N n : ℕ} (hn : n ≤ N) (u : Fin M × Fin N) (q : Bool) :
    (Finset.univ.filter fun c : (completeEquipartiteGraph M N).Dart ↦
      c.fst = u ∧ decide (c.snd.2.val < n) = q).card =
      (M - 1) * (if q then n else N - n) := by
  let S₁ : Finset (Fin M) := Finset.univ.filter fun i ↦ i ≠ u.1
  let S₂ : Finset (Fin N) := Finset.univ.filter fun j ↦ decide (j.val < n) = q
  have hbij : (Finset.univ.filter fun c : (completeEquipartiteGraph M N).Dart ↦
      c.fst = u ∧ decide (c.snd.2.val < n) = q).card = (S₁ ×ˢ S₂).card := by
    refine Finset.card_bij (fun c _ ↦ c.snd) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
      (fun w hw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
      have hadj : u.1 ≠ c.snd.1 := hc.1 ▸ c.adj
      exact ⟨hadj.symm, hc.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact Dart.ext _ _ (Prod.ext (hc₁.1.trans hc₂.1.symm) h)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hw
      refine ⟨⟨(u, w), hw.1.symm⟩, ?_, rfl⟩
      simp [hw.2]
  rw [hbij, Finset.card_product]
  have hS₁ : S₁.card = M - 1 := by
    have hcomp : S₁ = ({u.1} : Finset (Fin M))ᶜ := by ext i; simp [S₁]
    rw [hcomp, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hS₂ : S₂.card = if q then n else N - n := by
    cases q with
    | true => simpa [S₂] using card_fin_lt hn
    | false => simpa [S₂] using card_fin_not_lt hn
  rw [hS₁, hS₂]

private lemma case1Coin_mulVec_eval (N n : ℕ) (α : ℝ) (v : Fin 4 → ℂ) :
    let c : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
    let a : ℂ := ((n : ℝ) / (N : ℝ) : ℂ)
    let b : ℂ := (((N - n : ℕ) : ℝ) / (N : ℝ) : ℂ)
    let s : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) : ℝ) : ℂ)
    (case1Coin N n α *ᵥ v) 0 = (c * a - 1) * v 0 + (c * s) * v 1 ∧
    (case1Coin N n α *ᵥ v) 1 = (c * s) * v 0 + (c * b - 1) * v 1 ∧
    (case1Coin N n α *ᵥ v) 2 = (c * a - 1) * v 2 + (c * s) * v 3 ∧
    (case1Coin N n α *ᵥ v) 3 = (c * s) * v 2 + (c * b - 1) * v 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [case1Coin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem applyMatrix_coinMatrix_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α : ℝ) (v : Fin 4 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N) (coinMatrix (completeEquipartiteGraph M N) α)
        (case1Embed M N n v) =
      case1Embed M N n (case1Coin N n α *ᵥ v) := by
  have hMM1_pos : (0 : ℝ) < (M * (M - 1) : ℕ) := by
    have : 0 < M * (M - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hw_pos : (0 : ℝ) < (N - n : ℕ) := by exact_mod_cast (by omega : 0 < N - n)
  have hsqrt_prod : ∀ a b : ℕ,
      Real.sqrt ((M * (M - 1) * a * b : ℕ) : ℝ) =
        Real.sqrt ((M * (M - 1) : ℕ) : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    intro a b
    have hcast : ((M * (M - 1) * a * b : ℕ) : ℝ) =
        ((M * (M - 1) : ℕ) : ℝ) * ((a : ℝ) * (b : ℝ)) := by push_cast; ring
    rw [hcast, Real.sqrt_mul hMM1_pos.le]
  have hsM_ne : (Real.sqrt ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h2 : (0 : ℝ) < (M - 1 : ℕ) := by exact_mod_cast (by omega : 0 < M - 1)
      exact mul_pos h1 h2
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hsNW_ne : (Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hn_pos hw_pos)).ne'
  have hM1c : ((M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwc : ((N - n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_nw : ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ) ^ 2 =
      (n : ℂ) * ((N - n : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hw_pos.le)]
    push_cast; rfl
  obtain ⟨hc0, hc1, hc2, hc3⟩ := case1Coin_mulVec_eval N n α v
  ext d
  rw [applyMatrix_ofLp, Matrix.mulVec, dotProduct, case1Embed_apply]
  set c_fac : ℂ := 1 - Complex.exp (-Complex.I * (α : ℂ))
  have hsum_split :
      (∑ x : (completeEquipartiteGraph M N).Dart,
        coinMatrix (completeEquipartiteGraph M N) α d x * (case1Embed M N n v).ofLp x) =
      c_fac * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
        ((∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
            x.fst = d.fst ∧ decide (x.snd.2.val < n) = true), (case1Embed M N n v).ofLp x) +
         (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
            x.fst = d.fst ∧ decide (x.snd.2.val < n) = false), (case1Embed M N n v).ofLp x)) -
        (case1Embed M N n v).ofLp d := by
    have hdeg : (completeEquipartiteGraph M N).degree d.fst = (M - 1) * N :=
      SimpleGraph.degree_completeEquipartiteGraph d.fst
    have hrew :
        (∑ x : (completeEquipartiteGraph M N).Dart,
          coinMatrix (completeEquipartiteGraph M N) α d x * (case1Embed M N n v).ofLp x) =
        (∑ x : (completeEquipartiteGraph M N).Dart,
          (if d.fst = x.fst then c_fac * (((M - 1) * N : ℕ) : ℂ)⁻¹ *
            (case1Embed M N n v).ofLp x else 0)) -
        (∑ x : (completeEquipartiteGraph M N).Dart,
          if d = x then (case1Embed M N n v).ofLp x else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [coinMatrix_apply, hdeg]
      dsimp only [c_fac]
      by_cases h1 : d.fst = x.fst <;> by_cases h2 : d = x <;> simp [h1, h2, sub_mul, mul_assoc]
    rw [hrew, Finset.sum_ite_eq Finset.univ d, ite_eq_left (Finset.mem_univ d)]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_union]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hlt : x.snd.2.val < n
        · left; exact ⟨h.symm, by simp [hlt]⟩
        · right; exact ⟨h.symm, by simp [hlt]⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.symm
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have : true = false := hx1.2.symm.trans hx2.2
      exact Bool.noConfusion this
  rw [hsum_split]
  by_cases h1 : d.fst.2.val < n
  · have hsum_true :
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = true), (case1Embed M N n v).ofLp x) =
        ((M - 1 : ℕ) : ℂ) * (n : ℂ) * (v 0 / (Real.sqrt (case1Count M N n 0) : ℂ)) := by
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = true),
          (case1Embed M N n v).ofLp x = v 0 / (Real.sqrt (case1Count M N n 0) : ℂ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
        have hx1 : x.fst.2.val < n := hx.1 ▸ h1
        have ht : case1Type M N n x = 0 := by unfold case1Type; simp [hx1, hx.2]
        rw [case1Embed_apply, ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_dart_fst_and_snd_lt hnN.le d.fst true]
      simp only [↓reduceIte, nsmul_eq_mul]
      push_cast; ring
    have hsum_false :
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = false), (case1Embed M N n v).ofLp x) =
        ((M - 1 : ℕ) : ℂ) * ((N - n : ℕ) : ℂ) * (v 1 / (Real.sqrt (case1Count M N n 1) : ℂ)) := by
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = false),
          (case1Embed M N n v).ofLp x = v 1 / (Real.sqrt (case1Count M N n 1) : ℂ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hx
        have hx1 : x.fst.2.val < n := hx.1 ▸ h1
        have ht : case1Type M N n x = 1 := by unfold case1Type; simp [hx1, hx.2]
        rw [case1Embed_apply, ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_dart_fst_and_snd_lt hnN.le d.fst false]
      simp only [Bool.false_eq_true, ↓reduceIte, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_true, hsum_false]
    by_cases h2 : d.snd.2.val < n
    · have ht : case1Type M N n d = 0 := by unfold case1Type; simp [h1, h2]
      rw [case1Embed_apply, ht, hc0]
      change _ = _
      simp only [case1Count]
      rw [hsqrt_prod n n, Real.sqrt_mul_self hn_pos.le, hsqrt_prod n (N - n)]
      push_cast; field_simp [hsM_ne, hsNW_ne, hM1c, hNc, hnc]
      ring_nf; rw [hsq_nw]; ring
    · have ht : case1Type M N n d = 1 := by unfold case1Type; simp [h1, h2]
      rw [case1Embed_apply, ht, hc1]
      simp only [case1Count]
      rw [hsqrt_prod n n, Real.sqrt_mul_self hn_pos.le, hsqrt_prod n (N - n)]
      push_cast; field_simp [hsM_ne, hsNW_ne, hM1c, hNc, hnc]
      ring
  · have hsum_true :
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = true), (case1Embed M N n v).ofLp x) =
        ((M - 1 : ℕ) : ℂ) * (n : ℂ) * (v 2 / (Real.sqrt (case1Count M N n 2) : ℂ)) := by
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = true),
          (case1Embed M N n v).ofLp x = v 2 / (Real.sqrt (case1Count M N n 2) : ℂ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
        have hx1 : ¬x.fst.2.val < n := hx.1 ▸ h1
        have ht : case1Type M N n x = 2 := by unfold case1Type; simp [hx1, hx.2]
        rw [case1Embed_apply, ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_dart_fst_and_snd_lt hnN.le d.fst true]
      simp only [↓reduceIte, nsmul_eq_mul]
      push_cast; ring
    have hsum_false :
        (∑ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = false), (case1Embed M N n v).ofLp x) =
        ((M - 1 : ℕ) : ℂ) * ((N - n : ℕ) : ℂ) * (v 3 / (Real.sqrt (case1Count M N n 3) : ℂ)) := by
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : (completeEquipartiteGraph M N).Dart ↦
          x.fst = d.fst ∧ decide (x.snd.2.val < n) = false),
          (case1Embed M N n v).ofLp x = v 3 / (Real.sqrt (case1Count M N n 3) : ℂ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hx
        have hx1 : ¬x.fst.2.val < n := hx.1 ▸ h1
        have ht : case1Type M N n x = 3 := by unfold case1Type; simp [hx1, hx.2]
        rw [case1Embed_apply, ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_dart_fst_and_snd_lt hnN.le d.fst false]
      simp only [Bool.false_eq_true, ↓reduceIte, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_true, hsum_false]
    by_cases h2 : d.snd.2.val < n
    · have ht : case1Type M N n d = 2 := by unfold case1Type; simp [h1, h2]
      rw [case1Embed_apply, ht, hc2]
      simp only [case1Count]
      rw [hsqrt_prod (N - n) n, mul_comm ((N - n : ℕ) : ℝ) (n : ℝ),
        hsqrt_prod (N - n) (N - n), Real.sqrt_mul_self hw_pos.le]
      push_cast; field_simp [hsM_ne, hsNW_ne, hM1c, hNc, hwc]
      ring
    · have ht : case1Type M N n d = 3 := by unfold case1Type; simp [h1, h2]
      rw [case1Embed_apply, ht, hc3]
      simp only [case1Count]
      rw [hsqrt_prod (N - n) n, mul_comm ((N - n : ℕ) : ℝ) (n : ℝ),
        hsqrt_prod (N - n) (N - n), Real.sqrt_mul_self hw_pos.le]
      push_cast; field_simp [hsM_ne, hsNW_ne, hM1c, hNc, hwc]
      ring_nf; rw [hsq_nw]; ring

theorem applyMatrix_searchMatrix_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (α β : ℝ) (v : Fin 4 → ℂ) :
    applyMatrix (completeEquipartiteGraph M N)
        (searchMatrix (completeEquipartiteGraph M N) (isMarkedCase1 M N n) α β)
        (case1Embed M N n v) =
      case1Embed M N n (case1Search N n α β *ᵥ v) := by
  rw [applyMatrix_searchMatrix,
    applyMatrix_queryMatrix_case1Embed,
    applyMatrix_coinMatrix_case1Embed hM hn hnN,
    applyMatrix_shiftMatrix_case1Embed]
  unfold case1Search
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem walkState_case1Embed {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (t : ℕ) (v : Fin 4 → ℂ) :
    walkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t (case1Embed M N n v) =
      case1Embed M N n ((case1Search N n Real.pi Real.pi) ^ t *ᵥ v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [walkState_succ, ih, ← searchMatrix_pi_pi,
      applyMatrix_searchMatrix_case1Embed hM hn hnN, Matrix.mulVec_mulVec, ← pow_succ']

end Case1ReducedOperators

section Case1NonRobustSpectrum

/-- Eigenangle `ω = arccos((w - n) / (n + w))` of the Case 1 non-robust walk (`main.tex:246`). -/
noncomputable def case1Omega (N n : ℕ) : ℝ :=
  Real.arccos ((((N - n : ℕ) : ℝ) - (n : ℝ)) / (N : ℝ))

theorem cos_case1Omega {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    Real.cos (case1Omega N n) = (((N - n : ℕ) : ℝ) - (n : ℝ)) / (N : ℝ) := by
  unfold case1Omega
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hwn : ((N - n : ℕ) : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hnN.le
  apply Real.cos_arccos
  · rw [le_div_iff₀ hN]; linarith [show (0 : ℝ) ≤ (N - n : ℕ) from Nat.cast_nonneg _]
  · rw [div_le_iff₀ hN]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]

theorem sin_case1Omega {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    Real.sin (case1Omega N n) = 2 * Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hwn : ((N - n : ℕ) : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hnN.le
  have hsin_nn : 0 ≤ Real.sin (case1Omega N n) := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hrhs_nn : 0 ≤ 2 * Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) := by positivity
  have hsq : Real.sin (case1Omega N n) ^ 2 =
      (2 * Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ)) ^ 2 := by
    rw [Real.sin_sq, cos_case1Omega hn hnN, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((N - n : ℕ) : ℝ))]
    field_simp [hN.ne']
    nlinarith [hwn]
  nlinarith

theorem case1Omega_eq_two_mul_arcsin {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Omega N n = 2 * Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hwn : ((N - n : ℕ) : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hnN.le
  have hr_le : Real.sqrt ((n : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hN]; exact_mod_cast hnN.le
  have hr_nn : 0 ≤ Real.sqrt ((n : ℝ) / (N : ℝ)) := Real.sqrt_nonneg _
  have hθ_mem : 2 * Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ))) ∈ Set.Icc 0 Real.pi := by
    constructor
    · linarith [Real.arcsin_nonneg.mpr hr_nn]
    · linarith [Real.arcsin_le_pi_div_two (Real.sqrt ((n : ℝ) / (N : ℝ)))]
  have hcos : Real.cos (2 * Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ)))) =
      (((N - n : ℕ) : ℝ) - (n : ℝ)) / (N : ℝ) := by
    rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) hr_le,
      Real.cos_sq', Real.sin_arcsin (by linarith) hr_le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))]
    field_simp [hN.ne']
    linarith [hwn]
  unfold case1Omega
  rw [← hcos, Real.arccos_cos hθ_mem.1 hθ_mem.2]

theorem case1Omega_pos {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    0 < case1Omega N n := by
  rw [case1Omega_eq_two_mul_arcsin hn hnN]
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < Real.sqrt ((n : ℝ) / (N : ℝ)) := Real.sqrt_pos.mpr (div_pos hn' hN)
  linarith [Real.arcsin_pos.mpr hpos]

theorem case1Omega_lt_pi {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Omega N n < Real.pi := by
  rw [case1Omega_eq_two_mul_arcsin hn hnN]
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt : Real.sqrt ((n : ℝ) / (N : ℝ)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hN]; exact_mod_cast hnN
  have harc : Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ))) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg ((n : ℝ) / (N : ℝ))]) hlt le_rfl
  linarith

theorem two_mul_sqrt_le_case1Omega {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    2 * Real.sqrt ((n : ℝ) / (N : ℝ)) ≤ case1Omega N n := by
  rw [case1Omega_eq_two_mul_arcsin hn hnN]
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle : Real.sqrt ((n : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hN]; exact_mod_cast hnN.le
  have hsin : Real.sin (Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ)))) ≤
      Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ))) :=
    Real.sin_le (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((n : ℝ) / (N : ℝ))]) hle] at hsin
  linarith

theorem case1Omega_le_pi_mul_sqrt {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Omega N n ≤ Real.pi * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
  rw [case1Omega_eq_two_mul_arcsin hn hnN]
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnn : 0 ≤ Real.sqrt ((n : ℝ) / (N : ℝ)) := Real.sqrt_nonneg _
  have hle : Real.sqrt ((n : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hN]; exact_mod_cast hnN.le
  set θ : ℝ := Real.arcsin (Real.sqrt ((n : ℝ) / (N : ℝ)))
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hnn
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθpi
  rw [Real.sin_arcsin (by linarith) hle] at hsin
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hsin hpi.le
  field_simp [hpi.ne'] at hmul
  linarith

/-- Eigenstate `|v₁⟩` of `U` with eigenvalue `-1` (`eq:3_1_eigen`, `main.tex:249`). -/
noncomputable def case1Eigenvector₁ (N n : ℕ) : Fin 4 → ℂ :=
  let sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  let sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  ![-sn, -sw, -sw, sn]

/-- Eigenstate `|v₂⟩` of `U` with eigenvalue `1` (`eq:3_1_eigen`, `main.tex:250`). -/
noncomputable def case1Eigenvector₂ (N n : ℕ) : Fin 4 → ℂ :=
  let sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  let sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  ![-sw, sn, sn, sw]

/-- Eigenstate `|v₃⟩` of `U` with eigenvalue `e^{-iω}` (`eq:3_1_eigen`, `main.tex:251`). -/
noncomputable def case1Eigenvector₃ : Fin 4 → ℂ :=
  ![1 / 2, Complex.I / 2, -Complex.I / 2, 1 / 2]

/-- Eigenstate `|v₄⟩` of `U` with eigenvalue `e^{iω}` (`eq:3_1_eigen`, `main.tex:252`). -/
noncomputable def case1Eigenvector₄ : Fin 4 → ℂ :=
  ![1 / 2, -Complex.I / 2, Complex.I / 2, 1 / 2]

private lemma sqrt_div_twoN_identities {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    let sn : ℝ := Real.sqrt ((n : ℝ) / (2 * (N : ℝ)))
    let sw : ℝ := Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ)))
    let sr : ℝ := Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ))
    sr * sn = (n : ℝ) * sw ∧ sr * sw = ((N - n : ℕ) : ℝ) * sn ∧
      sn ^ 2 = (n : ℝ) / (2 * (N : ℝ)) ∧ sw ^ 2 = ((N - n : ℕ) : ℝ) / (2 * (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw' : (0 : ℝ) < (N - n : ℕ) := by exact_mod_cast (by omega : 0 < N - n)
  dsimp only
  refine ⟨?_, ?_, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)⟩
  · rw [← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) * ((N - n : ℕ) : ℝ) * ((n : ℝ) / (2 * (N : ℝ))) =
        ((n : ℝ) ^ 2) * (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  · rw [← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) * ((N - n : ℕ) : ℝ) * (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) =
        (((N - n : ℕ) : ℝ) ^ 2) * ((n : ℝ) / (2 * (N : ℝ))) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw'.le]

private lemma case1Search_pi_pi_mulVec_eval (N n : ℕ) (v : Fin 4 → ℂ) :
    let a : ℂ := (n : ℂ) / (N : ℂ)
    let b : ℂ := ((N - n : ℕ) : ℂ) / (N : ℂ)
    let s : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ) / (N : ℂ)
    (case1Search N n Real.pi Real.pi *ᵥ v) 0 = (1 - 2 * a) * v 0 + (-2 * s) * v 1 ∧
    (case1Search N n Real.pi Real.pi *ᵥ v) 1 = (2 * a - 1) * v 2 + (2 * s) * v 3 ∧
    (case1Search N n Real.pi Real.pi *ᵥ v) 2 = (-2 * s) * v 0 + (1 - 2 * b) * v 1 ∧
    (case1Search N n Real.pi Real.pi *ᵥ v) 3 = (2 * s) * v 2 + (2 * b - 1) * v 3 := by
  rw [case1Search_pi_pi_eq]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem case1Search_eigenvector₁ {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₁ N n =
      (-1 : ℂ) • case1Eigenvector₁ N n := by
  obtain ⟨h1, h2, _, _⟩ := sqrt_div_twoN_identities hn hnN
  set sr : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ)
  set sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  set sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  have h1c : sr * sn = (n : ℂ) * sw := by
    dsimp only [sr, sn, sw]; rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have h2c : sr * sw = ((N - n : ℕ) : ℂ) * sn := by
    dsimp only [sr, sn, sw]; rw [← Complex.ofReal_mul, h2]; push_cast; rfl
  have hN_eq : (N : ℂ) = ((N - n : ℕ) : ℂ) + (n : ℂ) := by
    exact_mod_cast (Nat.sub_add_cancel hnN.le).symm
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := case1Search_pi_pi_mulVec_eval N n (case1Eigenvector₁ N n)
  have hv0 : case1Eigenvector₁ N n 0 = -sn := rfl
  have hv1 : case1Eigenvector₁ N n 1 = -sw := rfl
  have hv2 : case1Eigenvector₁ N n 2 = -sw := rfl
  have hv3 : case1Eigenvector₁ N n 3 = sn := rfl
  ext i
  fin_cases i
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₁ N n) 0 =
        (-1 : ℂ) * case1Eigenvector₁ N n 0
    rw [hr0, hv0, hv1]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h2c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₁ N n) 1 =
        (-1 : ℂ) * case1Eigenvector₁ N n 1
    rw [hr1, hv1, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h1c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₁ N n) 2 =
        (-1 : ℂ) * case1Eigenvector₁ N n 2
    rw [hr2, hv0, hv1, hv2]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h1c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₁ N n) 3 =
        (-1 : ℂ) * case1Eigenvector₁ N n 3
    rw [hr3, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    linear_combination -2 * h2c

theorem case1Search_eigenvector₂ {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₂ N n = (1 : ℂ) • case1Eigenvector₂ N n := by
  obtain ⟨h1, h2, _, _⟩ := sqrt_div_twoN_identities hn hnN
  set sr : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ)
  set sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  set sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  have h1c : sr * sn = (n : ℂ) * sw := by
    dsimp only [sr, sn, sw]; rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have h2c : sr * sw = ((N - n : ℕ) : ℂ) * sn := by
    dsimp only [sr, sn, sw]; rw [← Complex.ofReal_mul, h2]; push_cast; rfl
  have hN_eq : (N : ℂ) = ((N - n : ℕ) : ℂ) + (n : ℂ) := by
    exact_mod_cast (Nat.sub_add_cancel hnN.le).symm
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := case1Search_pi_pi_mulVec_eval N n (case1Eigenvector₂ N n)
  have hv0 : case1Eigenvector₂ N n 0 = -sw := rfl
  have hv1 : case1Eigenvector₂ N n 1 = sn := rfl
  have hv2 : case1Eigenvector₂ N n 2 = sn := rfl
  have hv3 : case1Eigenvector₂ N n 3 = sw := rfl
  ext i
  fin_cases i
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₂ N n) 0 =
        (1 : ℂ) * case1Eigenvector₂ N n 0
    rw [hr0, hv0, hv1]; field_simp [hNc]; rw [hN_eq]
    linear_combination -2 * h1c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₂ N n) 1 =
        (1 : ℂ) * case1Eigenvector₂ N n 1
    rw [hr1, hv1, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h2c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₂ N n) 2 =
        (1 : ℂ) * case1Eigenvector₂ N n 2
    rw [hr2, hv0, hv1, hv2]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h2c
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₂ N n) 3 =
        (1 : ℂ) * case1Eigenvector₂ N n 3
    rw [hr3, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    linear_combination 2 * h1c

theorem case1Search_eigenvector₃ {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₃ =
      Complex.exp (-Complex.I * (case1Omega N n : ℂ)) • case1Eigenvector₃ := by
  have hN_eq : (N : ℂ) = ((N - n : ℕ) : ℂ) + (n : ℂ) := by
    exact_mod_cast (Nat.sub_add_cancel hnN.le).symm
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set sr : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ)
  have hexp : Complex.exp (-Complex.I * (case1Omega N n : ℂ)) =
      ((((N - n : ℕ) : ℂ) - (n : ℂ)) / (N : ℂ)) - Complex.I * (2 * sr / (N : ℂ)) := by
    rw [show -Complex.I * (case1Omega N n : ℂ) = ((-(case1Omega N n) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, cos_case1Omega hn hnN, sin_case1Omega hn hnN]
    dsimp only [sr]; push_cast; ring
  obtain ⟨hr0, hr1, hr2, hr3⟩ := case1Search_pi_pi_mulVec_eval N n case1Eigenvector₃
  have hv0 : case1Eigenvector₃ 0 = 1 / 2 := rfl
  have hv1 : case1Eigenvector₃ 1 = Complex.I / 2 := rfl
  have hv2 : case1Eigenvector₃ 2 = -Complex.I / 2 := rfl
  have hv3 : case1Eigenvector₃ 3 = 1 / 2 := rfl
  ext i
  fin_cases i
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₃) 0 =
        Complex.exp (-Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₃ 0
    rw [hr0, hexp, hv0, hv1]; field_simp [hNc]; rw [hN_eq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₃) 1 =
        Complex.exp (-Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₃ 1
    rw [hr1, hexp, hv1, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    ring_nf; rw [Complex.I_sq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₃) 2 =
        Complex.exp (-Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₃ 2
    rw [hr2, hexp, hv0, hv1, hv2]; field_simp [hNc]; rw [hN_eq]
    ring_nf; rw [Complex.I_sq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₃) 3 =
        Complex.exp (-Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₃ 3
    rw [hr3, hexp, hv2, hv3]; field_simp [hNc]; rw [hN_eq]; ring

theorem case1Search_eigenvector₄ {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₄ =
      Complex.exp (Complex.I * (case1Omega N n : ℂ)) • case1Eigenvector₄ := by
  have hN_eq : (N : ℂ) = ((N - n : ℕ) : ℂ) + (n : ℂ) := by
    exact_mod_cast (Nat.sub_add_cancel hnN.le).symm
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set sr : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ)
  have hexp : Complex.exp (Complex.I * (case1Omega N n : ℂ)) =
      ((((N - n : ℕ) : ℂ) - (n : ℂ)) / (N : ℂ)) + Complex.I * (2 * sr / (N : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_case1Omega hn hnN, sin_case1Omega hn hnN]
    dsimp only [sr]; push_cast; ring
  obtain ⟨hr0, hr1, hr2, hr3⟩ := case1Search_pi_pi_mulVec_eval N n case1Eigenvector₄
  have hv0 : case1Eigenvector₄ 0 = 1 / 2 := rfl
  have hv1 : case1Eigenvector₄ 1 = -Complex.I / 2 := rfl
  have hv2 : case1Eigenvector₄ 2 = Complex.I / 2 := rfl
  have hv3 : case1Eigenvector₄ 3 = 1 / 2 := rfl
  ext i
  fin_cases i
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₄) 0 =
        Complex.exp (Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₄ 0
    rw [hr0, hexp, hv0, hv1]; field_simp [hNc]; rw [hN_eq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₄) 1 =
        Complex.exp (Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₄ 1
    rw [hr1, hexp, hv1, hv2, hv3]; field_simp [hNc]; rw [hN_eq]
    ring_nf; rw [Complex.I_sq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₄) 2 =
        Complex.exp (Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₄ 2
    rw [hr2, hexp, hv0, hv1, hv2]; field_simp [hNc]; rw [hN_eq]
    ring_nf; rw [Complex.I_sq]; ring
  · change (case1Search N n Real.pi Real.pi *ᵥ case1Eigenvector₄) 3 =
        Complex.exp (Complex.I * (case1Omega N n : ℂ)) * case1Eigenvector₄ 3
    rw [hr3, hexp, hv2, hv3]; field_simp [hNc]; rw [hN_eq]; ring

private lemma mulVec_pow_of_eigenvector {A : Matrix (Fin 4) (Fin 4) ℂ} {v : Fin 4 → ℂ} {μ : ℂ}
    (hv : A *ᵥ v = μ • v) (t : ℕ) : (A ^ t) *ᵥ v = (μ ^ t) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
      ← pow_succ']

private lemma sqrt_div_twoN_complex {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) *
      ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) = (n : ℂ) / (2 * (N : ℂ)) ∧
    ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) *
      ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) =
      ((N - n : ℕ) : ℂ) / (2 * (N : ℂ)) ∧
    (N : ℂ) = ((N - n : ℕ) : ℂ) + (n : ℂ) ∧
    (N : ℂ) ≠ 0 := by
  obtain ⟨_, _, hsn2, hsw2⟩ := sqrt_div_twoN_identities hn hnN
  refine ⟨?_, ?_, ?_, Nat.cast_ne_zero.mpr (by omega)⟩
  · rw [← sq, ← Complex.ofReal_pow, hsn2]; push_cast; rfl
  · rw [← sq, ← Complex.ofReal_pow, hsw2]; push_cast; rfl
  · exact_mod_cast (Nat.sub_add_cancel hnN.le).symm

/-- Exact decomposition of `|bb⟩ = (0, 0, 0, 1)^⊤` into the four eigenstates
(`main.tex:258-259`). -/
theorem case1_bb_decomp {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    (![0, 0, 0, 1] : Fin 4 → ℂ) =
      ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) • case1Eigenvector₁ N n +
      ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) • case1Eigenvector₂ N n +
      (1 / 2 : ℂ) • case1Eigenvector₃ +
      (1 / 2 : ℂ) • case1Eigenvector₄ := by
  obtain ⟨hsn_mul, hsw_mul, hN_eq, hNc⟩ := sqrt_div_twoN_complex hn hnN
  set sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  set sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  have h10 : case1Eigenvector₁ N n 0 = -sn := rfl
  have h11 : case1Eigenvector₁ N n 1 = -sw := rfl
  have h12 : case1Eigenvector₁ N n 2 = -sw := rfl
  have h13 : case1Eigenvector₁ N n 3 = sn := rfl
  have h20 : case1Eigenvector₂ N n 0 = -sw := rfl
  have h21 : case1Eigenvector₂ N n 1 = sn := rfl
  have h22 : case1Eigenvector₂ N n 2 = sn := rfl
  have h23 : case1Eigenvector₂ N n 3 = sw := rfl
  have h30 : case1Eigenvector₃ 0 = 1 / 2 := rfl
  have h31 : case1Eigenvector₃ 1 = Complex.I / 2 := rfl
  have h32 : case1Eigenvector₃ 2 = -Complex.I / 2 := rfl
  have h33 : case1Eigenvector₃ 3 = 1 / 2 := rfl
  have h40 : case1Eigenvector₄ 0 = 1 / 2 := rfl
  have h41 : case1Eigenvector₄ 1 = -Complex.I / 2 := rfl
  have h42 : case1Eigenvector₄ 2 = Complex.I / 2 := rfl
  have h43 : case1Eigenvector₄ 3 = 1 / 2 := rfl
  ext i
  fin_cases i
  · change (0 : ℂ) = sn * case1Eigenvector₁ N n 0 + sw * case1Eigenvector₂ N n 0 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 0 + (1 / 2 : ℂ) * case1Eigenvector₄ 0
    rw [h10, h20, h30, h40, mul_neg, mul_neg, hsn_mul, hsw_mul]
    field_simp [hNc]; rw [hN_eq]; ring
  · change (0 : ℂ) = sn * case1Eigenvector₁ N n 1 + sw * case1Eigenvector₂ N n 1 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 1 + (1 / 2 : ℂ) * case1Eigenvector₄ 1
    rw [h11, h21, h31, h41]; ring
  · change (0 : ℂ) = sn * case1Eigenvector₁ N n 2 + sw * case1Eigenvector₂ N n 2 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 2 + (1 / 2 : ℂ) * case1Eigenvector₄ 2
    rw [h12, h22, h32, h42]; ring
  · change (1 : ℂ) = sn * case1Eigenvector₁ N n 3 + sw * case1Eigenvector₂ N n 3 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 3 + (1 / 2 : ℂ) * case1Eigenvector₄ 3
    rw [h13, h23, h33, h43, hsn_mul, hsw_mul]
    field_simp [hNc]; rw [hN_eq]; ring

/-- Exact decomposition of the true uniform superposition `|ψ₀⟩` into the four eigenstates. -/
theorem case1_uniform_decomp {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    case1UniformVec N n =
      (-((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)) • case1Eigenvector₁ N n +
      ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) • case1Eigenvector₂ N n +
      (1 / 2 : ℂ) • case1Eigenvector₃ +
      (1 / 2 : ℂ) • case1Eigenvector₄ := by
  obtain ⟨hsn_mul, hsw_mul, hN_eq, hNc⟩ := sqrt_div_twoN_complex hn hnN
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set sn : ℂ := ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  set sw : ℂ := ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ)
  set sr : ℂ := ((Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) : ℝ) : ℂ)
  have hprod : Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) *
      Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) =
      Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (2 * (N : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) / (2 * (N : ℝ)) * (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) =
        ((n : ℝ) * ((N - n : ℕ) : ℝ)) / ((2 * (N : ℝ)) ^ 2) := by ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  have hprodc : sn * sw = sr / (2 * (N : ℂ)) := by
    dsimp only [sn, sw, sr]; rw [← Complex.ofReal_mul, hprod]; push_cast; rfl
  have hu0 : case1UniformVec N n 0 = (n : ℂ) / (N : ℂ) := by
    unfold case1UniformVec; simp
  have hu1 : case1UniformVec N n 1 = sr / (N : ℂ) := by
    unfold case1UniformVec; simp [sr]
  have hu2 : case1UniformVec N n 2 = sr / (N : ℂ) := by
    unfold case1UniformVec; simp [sr]
  have hu3 : case1UniformVec N n 3 = ((N - n : ℕ) : ℂ) / (N : ℂ) := by
    unfold case1UniformVec; simp
  have h10 : case1Eigenvector₁ N n 0 = -sn := rfl
  have h11 : case1Eigenvector₁ N n 1 = -sw := rfl
  have h12 : case1Eigenvector₁ N n 2 = -sw := rfl
  have h13 : case1Eigenvector₁ N n 3 = sn := rfl
  have h20 : case1Eigenvector₂ N n 0 = -sw := rfl
  have h21 : case1Eigenvector₂ N n 1 = sn := rfl
  have h22 : case1Eigenvector₂ N n 2 = sn := rfl
  have h23 : case1Eigenvector₂ N n 3 = sw := rfl
  have h30 : case1Eigenvector₃ 0 = 1 / 2 := rfl
  have h31 : case1Eigenvector₃ 1 = Complex.I / 2 := rfl
  have h32 : case1Eigenvector₃ 2 = -Complex.I / 2 := rfl
  have h33 : case1Eigenvector₃ 3 = 1 / 2 := rfl
  have h40 : case1Eigenvector₄ 0 = 1 / 2 := rfl
  have h41 : case1Eigenvector₄ 1 = -Complex.I / 2 := rfl
  have h42 : case1Eigenvector₄ 2 = Complex.I / 2 := rfl
  have h43 : case1Eigenvector₄ 3 = 1 / 2 := rfl
  ext i
  fin_cases i
  · change case1UniformVec N n 0 = (-sn) * case1Eigenvector₁ N n 0 + sw * case1Eigenvector₂ N n 0 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 0 + (1 / 2 : ℂ) * case1Eigenvector₄ 0
    rw [hu0, h10, h20, h30, h40, neg_mul_neg, mul_neg, hsn_mul, hsw_mul]
    field_simp [hNc]; rw [hN_eq]; ring
  · change case1UniformVec N n 1 = (-sn) * case1Eigenvector₁ N n 1 + sw * case1Eigenvector₂ N n 1 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 1 + (1 / 2 : ℂ) * case1Eigenvector₄ 1
    rw [hu1, h11, h21, h31, h41, neg_mul_neg, mul_comm sw sn, hprodc]
    field_simp [hNc]; ring
  · change case1UniformVec N n 2 = (-sn) * case1Eigenvector₁ N n 2 + sw * case1Eigenvector₂ N n 2 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 2 + (1 / 2 : ℂ) * case1Eigenvector₄ 2
    rw [hu2, h12, h22, h32, h42, neg_mul_neg, mul_comm sw sn, hprodc]
    field_simp [hNc]; ring
  · change case1UniformVec N n 3 = (-sn) * case1Eigenvector₁ N n 3 + sw * case1Eigenvector₂ N n 3 +
        (1 / 2 : ℂ) * case1Eigenvector₃ 3 + (1 / 2 : ℂ) * case1Eigenvector₄ 3
    rw [hu3, h13, h23, h33, h43, neg_mul, hsn_mul, hsw_mul]
    field_simp [hNc]; rw [hN_eq]; ring

private lemma exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  have h1 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h1, h2]; ring

private lemma case1_eigenspan_eval_three {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) (t : ℕ) (c₁ c₂ : ℂ) :
    (((case1Search N n Real.pi Real.pi) ^ t) *ᵥ
        (c₁ • case1Eigenvector₁ N n + c₂ • case1Eigenvector₂ N n +
          (1 / 2 : ℂ) • case1Eigenvector₃ + (1 / 2 : ℂ) • case1Eigenvector₄)) 3 =
      (-1 : ℂ) ^ t * c₁ * ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) +
      c₂ * ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
    mulVec_pow_of_eigenvector (case1Search_eigenvector₁ hn hnN) t,
    mulVec_pow_of_eigenvector (case1Search_eigenvector₂ hn hnN) t,
    mulVec_pow_of_eigenvector (case1Search_eigenvector₃ hn hnN) t,
    mulVec_pow_of_eigenvector (case1Search_eigenvector₄ hn hnN) t,
    one_pow, smul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hv13 : case1Eigenvector₁ N n 3 = ((Real.sqrt ((n : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) := rfl
  have hv23 : case1Eigenvector₂ N n 3 =
      ((Real.sqrt (((N - n : ℕ) : ℝ) / (2 * (N : ℝ))) : ℝ) : ℂ) := rfl
  have hv33 : case1Eigenvector₃ 3 = 1 / 2 := rfl
  have hv43 : case1Eigenvector₄ 3 = 1 / 2 := rfl
  rw [hv13, hv23, hv33, hv43]
  have hp1 : Complex.exp (-Complex.I * (case1Omega N n : ℂ)) ^ t =
      Complex.exp (-Complex.I * ((case1Omega N n * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp2 : Complex.exp (Complex.I * (case1Omega N n : ℂ)) ^ t =
      Complex.exp (Complex.I * ((case1Omega N n * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hp1, hp2]
  linear_combination (1 / 4 : ℂ) * exp_add_exp_neg_eq_two_cos (case1Omega N n * t)

/-- Exact `|bb⟩` amplitude after `t` steps starting from `|bb⟩` (`main.tex:275-281`). -/
theorem case1_bb_amplitude_from_bb {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) (t : ℕ) :
    (((case1Search N n Real.pi Real.pi) ^ t) *ᵥ (![0, 0, 0, 1] : Fin 4 → ℂ)) 3 =
      if Even t then
        (1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) + 1 / 2
      else
        (1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) +
          ((((N - n : ℕ) : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) : ℂ) := by
  obtain ⟨hsn_mul, hsw_mul, hN_eq, hNc⟩ := sqrt_div_twoN_complex hn hnN
  rw [case1_bb_decomp hn hnN, case1_eigenspan_eval_three hn hnN]
  by_cases ht : Even t
  · rw [ite_eq_left ht, ht.neg_one_pow, one_mul, hsn_mul, hsw_mul]
    field_simp [hNc]; linear_combination -hN_eq
  · rw [ite_eq_right ht, (Nat.not_even_iff_odd.mp ht).neg_one_pow, neg_one_mul, neg_mul,
      hsn_mul, hsw_mul]
    push_cast; ring

/-- Exact `|bb⟩` amplitude after `t` steps starting from the true uniform superposition `|ψ₀⟩`. -/
theorem case1_bb_amplitude_from_uniform {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) (t : ℕ) :
    (((case1Search N n Real.pi Real.pi) ^ t) *ᵥ case1UniformVec N n) 3 =
      if Even t then
        (1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) +
          ((((N - n : ℕ) : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) : ℂ)
      else
        (1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) + 1 / 2 := by
  obtain ⟨hsn_mul, hsw_mul, hN_eq, hNc⟩ := sqrt_div_twoN_complex hn hnN
  rw [case1_uniform_decomp hn hnN, case1_eigenspan_eval_three hn hnN]
  by_cases ht : Even t
  · rw [ite_eq_left ht, ht.neg_one_pow, one_mul, neg_mul, hsn_mul, hsw_mul]
    push_cast; ring
  · rw [ite_eq_right ht, (Nat.not_even_iff_odd.mp ht).neg_one_pow, neg_mul_neg, one_mul,
      hsn_mul, hsw_mul]
    field_simp [hNc]; linear_combination -hN_eq

/-- Exact non-robust Case 1 success probability on `completeEquipartiteGraph M N` starting from
the uniform superposition initial state (`main.tex:272-281`). -/
theorem case1_nonrobust_successProb {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N)
    (t : ℕ) :
    successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n)
        (walkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t
          (uniformInitialState (completeEquipartiteGraph M N))) =
      1 - (if Even t then
          ((1 / 2 : ℝ) * Real.cos (case1Omega N n * t) +
            (((N - n : ℕ) : ℝ) - (n : ℝ)) / (2 * (N : ℝ))) ^ 2
        else
          ((1 / 2 : ℝ) * Real.cos (case1Omega N n * t) + 1 / 2) ^ 2) := by
  have hψ : walkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t
        (uniformInitialState (completeEquipartiteGraph M N)) =
      case1Embed M N n ((case1Search N n Real.pi Real.pi) ^ t *ᵥ case1UniformVec N n) := by
    rw [uniformInitialState_eq_case1Embed hM hn hnN, walkState_case1Embed hM hn hnN]
  have hnorm : ‖case1Embed M N n
      ((case1Search N n Real.pi Real.pi) ^ t *ᵥ case1UniformVec N n)‖ = 1 := by
    rw [← hψ, norm_walkState,
      norm_uniformInitialState _ (nonempty_dart_completeEquipartiteGraph hM (by omega))]
  rw [hψ, successProb_case1Embed hM hn hnN, hnorm, one_pow,
    case1_bb_amplitude_from_uniform hn hnN t]
  by_cases ht : Even t
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hre : ((1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) +
        ((((N - n : ℕ) : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) : ℂ)) =
        (((1 / 2 : ℝ) * Real.cos (case1Omega N n * t) +
          (((N - n : ℕ) : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hre : ((1 / 2 : ℂ) * (Real.cos (case1Omega N n * t) : ℂ) + 1 / 2) =
        (((1 / 2 : ℝ) * Real.cos (case1Omega N n * t) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

/-- **Section 3.1 Quadratic Speedup (`main.tex:283-294`)**: for every complete `M`-partite graph
with `n` marked vertices in each `N`-vertex subset (`2 ≤ M`, `1 ≤ n < N`), there is an odd step
count `t` satisfying `t ≤ (π / 2) √(N / n) + 1` whose success probability from `|ψ₀⟩` satisfies
`p_succ(t) ≥ 1 - ω⁴ / 16 ≥ 1 - (π⁴ / 16) (n / N)²` (approaching `1` as `n / N → 0`). -/
theorem case1_nonrobust_quadratic_speedup {M N n : ℕ} (hM : 2 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    ∃ t : ℕ, Odd t ∧
      (t : ℝ) ≤ (Real.pi / 2) * Real.sqrt ((N : ℝ) / (n : ℝ)) + 1 ∧
      1 - (case1Omega N n) ^ 4 / 16 ≤
        successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n)
          (walkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t
            (uniformInitialState (completeEquipartiteGraph M N))) := by
  set ω : ℝ := case1Omega N n
  have hω_pos : 0 < ω := case1Omega_pos hn hnN
  set k : ℕ := ⌊Real.pi / (2 * ω)⌋₊
  let t : ℕ := 2 * k + 1
  have ht_odd : Odd t := ⟨k, rfl⟩
  have hk_le : (k : ℝ) ≤ Real.pi / (2 * ω) := Nat.floor_le (by positivity)
  have hlt_k1 : Real.pi / (2 * ω) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω_lb : 2 * Real.sqrt ((n : ℝ) / (N : ℝ)) ≤ ω := two_mul_sqrt_le_case1Omega hn hnN
  have hinv_sqrt : (Real.sqrt ((n : ℝ) / (N : ℝ)))⁻¹ = Real.sqrt ((N : ℝ) / (n : ℝ)) := by
    rw [Real.sqrt_div hn'.le, Real.sqrt_div hN.le, inv_div]
  have ht_bound : (t : ℝ) ≤ (Real.pi / 2) * Real.sqrt ((N : ℝ) / (n : ℝ)) + 1 := by
    have h1 : (t : ℝ) ≤ Real.pi / ω + 1 := by
      have : (t : ℝ) = 2 * (k : ℝ) + 1 := by push_cast [t]; ring
      have h2k : 2 * (k : ℝ) ≤ Real.pi / ω := by
        have := mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 2)
        have heq : 2 * (Real.pi / (2 * ω)) = Real.pi / ω := by field_simp [hω_pos.ne']
        linarith
      linarith
    have h2 : Real.pi / ω ≤ (Real.pi / 2) * Real.sqrt ((N : ℝ) / (n : ℝ)) := by
      have hspos : 0 < 2 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by positivity
      have hdiv : Real.pi / ω ≤ Real.pi / (2 * Real.sqrt ((n : ℝ) / (N : ℝ))) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hspos hω_lb
      calc Real.pi / ω ≤ Real.pi / (2 * Real.sqrt ((n : ℝ) / (N : ℝ))) := hdiv
        _ = (Real.pi / 2) * (Real.sqrt ((n : ℝ) / (N : ℝ)))⁻¹ := by ring
        _ = (Real.pi / 2) * Real.sqrt ((N : ℝ) / (n : ℝ)) := by rw [hinv_sqrt]
    linarith
  have hdiff : |ω * (t : ℝ) - Real.pi| ≤ ω := by
    have ht_eq : (t : ℝ) = 2 * (k : ℝ) + 1 := by push_cast [t]; ring
    rw [abs_le]
    have h1 : 2 * ω * (k : ℝ) ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 2 * ω)
      have heq : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω_pos.ne']
      linarith
    have h2 : Real.pi < 2 * ω * ((k : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt_k1 (by positivity : 0 < 2 * ω)
      have heq : 2 * ω * (Real.pi / (2 * ω)) = Real.pi := by field_simp [hω_pos.ne']
      linarith
    constructor <;> nlinarith [ht_eq]
  have hprob : 1 - ω ^ 4 / 16 ≤
      successProb (completeEquipartiteGraph M N) (isMarkedCase1 M N n)
        (walkState (completeEquipartiteGraph M N) (isMarkedCase1 M N n) t
          (uniformInitialState (completeEquipartiteGraph M N))) := by
    rw [case1_nonrobust_successProb hM hn hnN t,
      ite_eq_right (Nat.not_even_iff_odd.mpr ht_odd)]
    have hcos_shift : Real.cos (ω * (t : ℝ)) = -Real.cos (ω * (t : ℝ) - Real.pi) := by
      rw [Real.cos_sub_pi, neg_neg]
    have hterm_nn : 0 ≤ (1 / 2 : ℝ) * Real.cos (ω * (t : ℝ)) + 1 / 2 := by
      linarith [Real.neg_one_le_cos (ω * (t : ℝ))]
    have hterm_le : (1 / 2 : ℝ) * Real.cos (ω * (t : ℝ)) + 1 / 2 ≤ ω ^ 2 / 4 := by
      rw [hcos_shift]
      have h1 := one_sub_cos_le_sq_div_two (ω * (t : ℝ) - Real.pi)
      have h2 : (ω * (t : ℝ) - Real.pi) ^ 2 ≤ ω ^ 2 := by
        rw [← sq_abs (ω * (t : ℝ) - Real.pi), ← sq_abs ω]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_pos hω_pos]; exact hdiff) 2
      linarith
    have hsq : ((1 / 2 : ℝ) * Real.cos (ω * (t : ℝ)) + 1 / 2) ^ 2 ≤ (ω ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ hterm_nn hterm_le 2
    nlinarith
  exact ⟨t, ht_odd, ht_bound, hprob⟩

end Case1NonRobustSpectrum

end Papers.arxiv_2410_04924

end
