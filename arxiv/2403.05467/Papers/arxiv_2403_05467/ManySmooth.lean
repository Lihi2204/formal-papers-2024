/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, Julien M.
   Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions",
   arXiv:2403.05467, https://arxiv.org/abs/2403.05467. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05467.Prelim

/-!
# Section 4: Sums of `m` Smooth or All-but-One Smooth Convex Functions

Formalization under standard Lean axioms of Theorem 4.1 (`Theorem \ref{Theo.1}`),
`\eqref{Cor1.inq}`, and Corollary 4.2 (`Corollary \ref{Coro.3_2}`) of Zamani, Glineur, and
Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions" (`arXiv:2403.05467`).

## Main declarations

- `Papers.arxiv_2403_05467.thm_4_1_many_smooth`,
  `Papers.arxiv_2403_05467.thm_4_1_many_smooth_fin`: exact characterization of potential
  minimizers for `m` smooth strongly convex summands.
- `Papers.arxiv_2403_05467.thm_4_1_closed`: closedness of the potential minimizer set.
- `Papers.arxiv_2403_05467.thm_4_1_bounded`: explicit norm bound and `Bornology.IsBounded` for
  the potential minimizer set when `0 < ∑ i ∈ s, μ i`.
- `Papers.arxiv_2403_05467.thm_4_1_focal_strict_and_nonempty_interior`: strict feasibility and
  nonempty interior at the weighted focal point when at least two minimizers are distinct.
- `Papers.arxiv_2403_05467.eq_cor1_inq_iff_th1_inq`,
  `Papers.arxiv_2403_05467.eq_cor1_inq_iff_th1_inq_fin`: quadratic expansion equivalence for
  `\eqref{Cor1.inq}`.
- `Papers.arxiv_2403_05467.cor_4_2_one_nonsmooth`,
  `Papers.arxiv_2403_05467.cor_4_2_one_nonsmooth_fin`: exact characterization when one summand
  is nonsmooth (`L_last = ⊤`).
- `Papers.arxiv_2403_05467.cor1_inq_tendsto_cor_4_2`: `L_last → ∞` limit of normalized
  `\eqref{Cor1.inq}` converging to Corollary 4.2 and asymptotic implication.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 4
(`Theorem \ref{Theo.1}`, `\eqref{Cor1.inq}`, `Corollary \ref{Coro.3_2}`, lines 586–648).

## Formalization Notes

None in this module (the subscript typo `x_1^\star` on line 610 inside the proof of
`Theorem \ref{Theo.1}` does not affect the theorem statement).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma sum_product_eq_sum_offDiag_add_diag
    {ι : Type*} (s : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i j =
      ∑ p ∈ s.offDiag, f p.1 p.2 + ∑ i ∈ s, f i i := by
  classical
  have hsplit : ∀ i j : ι,
      f i j = (if i ≠ j then f i j else 0) + (if i = j then f i j else 0) := fun i j ↦ by
    by_cases h : i = j <;> simp [h]
  calc ∑ i ∈ s, ∑ j ∈ s, f i j
      = ∑ i ∈ s, ∑ j ∈ s, ((if i ≠ j then f i j else 0) + (if i = j then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i ∈ s, ∑ j ∈ s, if i ≠ j then f i j else 0) +
          (∑ i ∈ s, ∑ j ∈ s, if i = j then f i j else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = ∑ p ∈ s.offDiag, f p.1 p.2 + ∑ i ∈ s, f i i := by
        congr 1
        · rw [← Finset.sum_product']
          have hoff : s.offDiag = (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 ≠ p.2) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
            tauto
          rw [hoff, Finset.sum_filter]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_ite_eq, ite_eq_left hi]

private lemma norm_sum_smul_sq_eq_offDiag
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (a : ι → ℝ) (v : ι → H) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 =
      ∑ i ∈ s, a i ^ 2 * ‖v i‖ ^ 2 +
        ∑ p ∈ s.offDiag, a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [sum_product_eq_sum_offDiag_add_diag s (fun i j ↦ a i * (a j * ⟪v i, v j⟫_ℝ))]
  have hdiag : ∑ i ∈ s, a i * (a i * ⟪v i, v i⟫_ℝ) = ∑ i ∈ s, a i ^ 2 * ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    ring
  have hoff : ∑ p ∈ s.offDiag, a p.1 * (a p.2 * ⟪v p.1, v p.2⟫_ℝ) =
      ∑ p ∈ s.offDiag, a p.1 * a p.2 * ⟪v p.1, v p.2⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, hoff, add_comm]

private lemma sum_mul_sq_eq_offDiag
    {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∑ i ∈ s, b i) ^ 2 =
      ∑ i ∈ s, b i ^ 2 + ∑ p ∈ s.offDiag, b p.1 * b p.2 := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sum_product_eq_sum_offDiag_add_diag s (fun i j ↦ b i * b j)]
  have hdiag : ∑ i ∈ s, b i * b i = ∑ i ∈ s, b i ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hdiag, add_comm]

private lemma sum_offDiag_fin_symm (m : ℕ) (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j : Fin m, f i j = f j i) :
    ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.1 p.2 =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j := by
  have hlt : ∀ i j : Fin m,
      (if i ≠ j then f i j else 0) =
        (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij, lt_asymm hij]
    · simp
    · simp [hij.ne', hij, lt_asymm hij]
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.1 p.2 =
      ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then f i j else 0 := by
    have hset : (Finset.univ : Finset (Fin m)).offDiag =
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) := by
      ext ⟨a, b⟩
      simp [Finset.mem_offDiag]
    rw [hset, Finset.sum_filter, ← Finset.sum_product']
  have hioi : ∀ i : Fin m,
      ∑ j ∈ Finset.Ioi i, f i j = ∑ j : Fin m, if i < j then f i j else 0 := fun i ↦ by
    have hset : Finset.Ioi i = (Finset.univ : Finset (Fin m)).filter (fun j ↦ i < j) := by
      ext j
      simp
    rw [hset, Finset.sum_filter]
  rw [hoff]
  calc ∑ i : Fin m, ∑ j : Fin m, (if i ≠ j then f i j else 0)
      = ∑ i : Fin m, ∑ j : Fin m,
          ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hlt i j
    _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0) +
          (∑ j : Fin m, ∑ i : Fin m, if j < i then f j i else 0) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [hsymm]
    _ = 2 * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j := by
        simp_rw [hioi]
        ring

private lemma sum_ioi_fin_succ {m : ℕ} (F : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, F i j =
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, F i.castSucc j.castSucc) +
        ∑ i : Fin m, F i.castSucc (Fin.last m) := by
  have hioi : ∀ k : ℕ, ∀ (G : Fin k → Fin k → ℝ) (i : Fin k),
      ∑ j ∈ Finset.Ioi i, G i j = ∑ j : Fin k, if i < j then G i j else 0 := by
    intro k G i
    have hset : Finset.Ioi i = (Finset.univ : Finset (Fin k)).filter (fun j ↦ i < j) := by
      ext j; simp
    rw [hset, Finset.sum_filter]
  simp_rw [hioi (m + 1) F, hioi m (fun i j ↦ F i.castSucc j.castSucc)]
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (m + 1), if Fin.last m < j then F (Fin.last m) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [not_lt_of_ge (Fin.le_last j)]
  rw [hlast, add_zero]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin (m + 1), if i.castSucc < j then F i.castSucc j else 0) =
        (∑ j : Fin m, if i < j then F i.castSucc j.castSucc else 0) +
          F i.castSucc (Fin.last m) := fun i ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
  simp_rw [hinner, Finset.sum_add_distrib]

end Helpers

/-! ### Section 4: Sums of `m` Smooth Strongly Convex Functions (Theorem 4.1) -/

section ManySmooth

/-- **Theorem 4.1 (`Theorem \ref{Theo.1}`)**: for `0 ≤ μ i < L i` (`i ∈ s`), a point `xStar`
globally minimizes `∑ i ∈ s, f i` for some `f i ∈ IsSmoothStronglyConvexMin (μ i) ↑(L i)
(xStar_i i)` if and only if
`‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤ ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖`.
-/
theorem thm_4_1_many_smooth
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ L : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμL : ∀ i ∈ s, μ i < L i)
    (xStar_i : ι → H) (xStar : H) :
    (∃ f : ι → H → EReal,
      (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar) ↔
    ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
      ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ := by
  classical
  have hL_nn : ∀ i ∈ s, 0 ≤ L i := fun i hi ↦ (hμ i hi).trans (hμL i hi).le
  have hr_nn : ∀ i ∈ s, 0 ≤ ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ := fun i hi ↦
    mul_nonneg (div_nonneg (sub_nonneg.2 (hμL i hi).le) (by norm_num)) (norm_nonneg _)
  have hball := exists_sum_eq_zero_ball_iff
    (c := fun i ↦ ((L i + μ i) / 2) • (xStar - xStar_i i))
    (r := fun i ↦ ((L i - μ i) / 2) * ‖xStar - xStar_i i‖) hr_nn
  have hineq_iff :
      ‖∑ i ∈ s, ((L i + μ i) / 2) • (xStar - xStar_i i)‖ ≤
          ∑ i ∈ s, ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ ↔
        ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
          ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ := by
    have hc : ∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i) =
        (2 : ℝ) • ∑ i ∈ s, ((L i + μ i) / 2) • (xStar - xStar_i i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ two_ne_zero]
    have hr : ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ =
        2 * ∑ i ∈ s, ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hc, hr, norm_smul, Real.norm_ofNat]
    constructor <;> intro h <;> linarith
  rw [← hineq_iff, ← hball]
  constructor
  · rintro ⟨f, hf, hmin⟩
    obtain ⟨g, hg, hsum⟩ := (isMinOn_sum_iff_exists_mem_subdifferential
      (fun i hi ↦ (hf i hi).toIsSmoothStronglyConvex) hL_nn).1 hmin
    refine ⟨g, fun i hi ↦ ?_, hsum⟩
    exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
      (hμ i hi) (hμL i hi) xStar (xStar_i i) (g i)).1 ⟨f i, hf i hi, hg i hi⟩
  · rintro ⟨g, hg, hsum⟩
    have hex : ∀ i ∈ s, ∃ φ : H → EReal,
        IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) φ ∧
          g i ∈ TauCeti.subdifferential (innerₗ H) φ xStar := fun i hi ↦
      (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        (hμ i hi) (hμL i hi) xStar (xStar_i i) (g i)).2 (hg i hi)
    let f : ι → H → EReal := fun i ↦
      if hi : i ∈ s then (hex i hi).choose else fun _ ↦ 0
    have hf : ∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i) :=
      fun i hi ↦ by dsimp only [f]; split_ifs; exact (hex i hi).choose_spec.1
    have hg_sub : ∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) (f i) xStar :=
      fun i hi ↦ by dsimp only [f]; split_ifs; exact (hex i hi).choose_spec.2
    refine ⟨f, hf, ?_⟩
    exact (isMinOn_sum_iff_exists_mem_subdifferential
      (fun i hi ↦ (hf i hi).toIsSmoothStronglyConvex) hL_nn).2 ⟨g, hg_sub, hsum⟩

/-- Finite-index (`Fin m`) specialization of `thm_4_1_many_smooth`. -/
theorem thm_4_1_many_smooth_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) {μ L : Fin m → ℝ} (hμ : ∀ i : Fin m, 0 ≤ μ i) (hμL : ∀ i : Fin m, μ i < L i)
    (xStar_i : Fin m → H) (xStar : H) :
    (∃ f : Fin m → H → EReal,
      (∀ i : Fin m, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsMinOn (fun x ↦ ∑ i : Fin m, f i x) Set.univ xStar) ↔
    ‖∑ i : Fin m, (L i + μ i) • (xStar - xStar_i i)‖ ≤
      ∑ i : Fin m, (L i - μ i) * ‖xStar - xStar_i i‖ := by
  simpa only [Finset.mem_univ, forall_true_left] using
    thm_4_1_many_smooth (s := Finset.univ) (fun i _ ↦ hμ i) (fun i _ ↦ hμL i) xStar_i xStar

/-- Closedness of the potential minimizer set in Theorem 4.1 (line 630). -/
theorem thm_4_1_closed
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ L : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμL : ∀ i ∈ s, μ i < L i)
    (xStar_i : ι → H) :
    IsClosed {xStar : H | ∃ f : ι → H → EReal,
      (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar} := by
  have heq : {xStar : H | ∃ f : ι → H → EReal,
        (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
        IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar} =
      {xStar : H |
        ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
          ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖} := by
    ext xStar
    exact thm_4_1_many_smooth hμ hμL xStar_i xStar
  rw [heq]
  have hlhs : Continuous (fun x : H ↦ ‖∑ i ∈ s, (L i + μ i) • (x - xStar_i i)‖) := by fun_prop
  have hrhs : Continuous (fun x : H ↦ ∑ i ∈ s, (L i - μ i) * ‖x - xStar_i i‖) := by fun_prop
  exact isClosed_le hlhs hrhs

/-- Boundedness of the potential minimizer set in Theorem 4.1 when `0 < ∑ i ∈ s, μ i` (line 630):
every solution of `\eqref{Th1.inq}` obeys `(∑ i ∈ s, μ i) * ‖xStar‖ ≤ ∑ i ∈ s, L i * ‖xStar_i i‖`,
and both the `\eqref{Th1.inq}` set and the potential minimizer set are `Bornology.IsBounded`. -/
theorem thm_4_1_bounded
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ L : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμL : ∀ i ∈ s, μ i < L i)
    (hμ_sum : 0 < ∑ i ∈ s, μ i) (xStar_i : ι → H) :
    (∀ xStar : H,
      ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
        ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ →
      (∑ i ∈ s, μ i) * ‖xStar‖ ≤ ∑ i ∈ s, L i * ‖xStar_i i‖) ∧
    Bornology.IsBounded {xStar : H |
      ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
        ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖} ∧
    Bornology.IsBounded {xStar : H | ∃ f : ι → H → EReal,
      (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar} := by
  have hbound : ∀ xStar : H,
      ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
        ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ →
      (∑ i ∈ s, μ i) * ‖xStar‖ ≤ ∑ i ∈ s, L i * ‖xStar_i i‖ := by
    intro xStar hx
    set S_L : ℝ := ∑ i ∈ s, L i
    set S_μ : ℝ := ∑ i ∈ s, μ i
    have hSL_nn : 0 ≤ S_L + S_μ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun i hi ↦ add_nonneg ((hμ i hi).trans (hμL i hi).le) (hμ i hi)
    have hlhs_split : ∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i) =
        (S_L + S_μ) • xStar - ∑ i ∈ s, (L i + μ i) • xStar_i i := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, Finset.sum_add_distrib]
    have hlhs_lb : (S_L + S_μ) * ‖xStar‖ - ∑ i ∈ s, (L i + μ i) * ‖xStar_i i‖ ≤
        ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ := by
      rw [hlhs_split]
      have hrev : ‖(S_L + S_μ) • xStar‖ - ‖∑ i ∈ s, (L i + μ i) • xStar_i i‖ ≤
          ‖(S_L + S_μ) • xStar - ∑ i ∈ s, (L i + μ i) • xStar_i i‖ :=
        norm_sub_norm_le _ _
      have hnorm_smul : ‖(S_L + S_μ) • xStar‖ = (S_L + S_μ) * ‖xStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg hSL_nn]
      have htri : ‖∑ i ∈ s, (L i + μ i) • xStar_i i‖ ≤
          ∑ i ∈ s, (L i + μ i) * ‖xStar_i i‖ := by
        refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hi_nn : 0 ≤ L i + μ i := add_nonneg ((hμ i hi).trans (hμL i hi).le) (hμ i hi)
        rw [norm_smul, Real.norm_of_nonneg hi_nn]
      linarith
    have hrhs_ub : ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ ≤
        (S_L - S_μ) * ‖xStar‖ + ∑ i ∈ s, (L i - μ i) * ‖xStar_i i‖ := by
      have hterm : ∀ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ ≤
          (L i - μ i) * ‖xStar‖ + (L i - μ i) * ‖xStar_i i‖ := fun i hi ↦ by
        have hdiff_nn : 0 ≤ L i - μ i := sub_nonneg.2 (hμL i hi).le
        have htri : ‖xStar - xStar_i i‖ ≤ ‖xStar‖ + ‖xStar_i i‖ := norm_sub_le xStar (xStar_i i)
        nlinarith
      calc ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖
          ≤ ∑ i ∈ s, ((L i - μ i) * ‖xStar‖ + (L i - μ i) * ‖xStar_i i‖) :=
            Finset.sum_le_sum hterm
        _ = (S_L - S_μ) * ‖xStar‖ + ∑ i ∈ s, (L i - μ i) * ‖xStar_i i‖ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have hsum_combine :
        ∑ i ∈ s, (L i + μ i) * ‖xStar_i i‖ + ∑ i ∈ s, (L i - μ i) * ‖xStar_i i‖ =
          2 * ∑ i ∈ s, L i * ‖xStar_i i‖ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hbd_ineq : Bornology.IsBounded {xStar : H |
      ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
        ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖} := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(∑ i ∈ s, L i * ‖xStar_i i‖) / (∑ i ∈ s, μ i), fun xStar hx ↦ ?_⟩
    rw [le_div_iff₀ hμ_sum, mul_comm]
    exact hbound xStar hx
  have heq : {xStar : H | ∃ f : ι → H → EReal,
        (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
        IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar} =
      {xStar : H |
        ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
          ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖} := by
    ext xStar
    exact thm_4_1_many_smooth hμ hμL xStar_i xStar
  exact ⟨hbound, hbd_ineq, heq ▸ hbd_ineq⟩

/-- Focal point strict feasibility and nonempty interior (line 630): when at least two minimizers
`xStar_i i ≠ xStar_i j` (`i, j ∈ s`) are distinct, the focal point
`x_f = (∑ i ∈ s, (L i + μ i))⁻¹ • ∑ i ∈ s, (L i + μ i) • xStar_i i` strictly satisfies
`\eqref{Th1.inq}` and lies in `interior` of the potential minimizer set. -/
theorem thm_4_1_focal_strict_and_nonempty_interior
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ L : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμL : ∀ i ∈ s, μ i < L i)
    (xStar_i : ι → H) (hne : ∃ i ∈ s, ∃ j ∈ s, xStar_i i ≠ xStar_i j) :
    let xf : H := (∑ i ∈ s, (L i + μ i))⁻¹ • ∑ i ∈ s, (L i + μ i) • xStar_i i
    ‖∑ i ∈ s, (L i + μ i) • (xf - xStar_i i)‖ <
        ∑ i ∈ s, (L i - μ i) * ‖xf - xStar_i i‖ ∧
      xf ∈ interior {xStar : H | ∃ f : ι → H → EReal,
        (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
        IsMinOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ xStar} := by
  intro xf
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := hne
  have hW_pos : 0 < ∑ i ∈ s, (L i + μ i) :=
    Finset.sum_pos' (fun i hi ↦ add_nonneg ((hμ i hi).trans (hμL i hi).le) (hμ i hi))
      ⟨i₀, hi₀, by linarith [hμ i₀ hi₀, hμL i₀ hi₀]⟩
  have hlhs_zero : ∑ i ∈ s, (L i + μ i) • (xf - xStar_i i) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    dsimp only [xf]
    rw [smul_smul, mul_inv_cancel₀ hW_pos.ne', one_smul, sub_self]
  have hrhs_pos : 0 < ∑ i ∈ s, (L i - μ i) * ‖xf - xStar_i i‖ := by
    have hterm_nn : ∀ i ∈ s, 0 ≤ (L i - μ i) * ‖xf - xStar_i i‖ := fun i hi ↦
      mul_nonneg (sub_nonneg.2 (hμL i hi).le) (norm_nonneg _)
    have hex_ne : xf ≠ xStar_i i₀ ∨ xf ≠ xStar_i j₀ := by
      by_contra hcon
      push Not at hcon
      exact hij (hcon.1.symm.trans hcon.2)
    rcases hex_ne with hne_i | hne_j
    · exact Finset.sum_pos' hterm_nn ⟨i₀, hi₀,
        mul_pos (sub_pos.2 (hμL i₀ hi₀)) (norm_sub_pos_iff.2 hne_i)⟩
    · exact Finset.sum_pos' hterm_nn ⟨j₀, hj₀,
        mul_pos (sub_pos.2 (hμL j₀ hj₀)) (norm_sub_pos_iff.2 hne_j)⟩
  have hstrict : ‖∑ i ∈ s, (L i + μ i) • (xf - xStar_i i)‖ <
      ∑ i ∈ s, (L i - μ i) * ‖xf - xStar_i i‖ := by
    rw [hlhs_zero, norm_zero]
    exact hrhs_pos
  refine ⟨hstrict, ?_⟩
  let gap : H → ℝ := fun x ↦
    ∑ i ∈ s, (L i - μ i) * ‖x - xStar_i i‖ - ‖∑ i ∈ s, (L i + μ i) • (x - xStar_i i)‖
  have hcont : Continuous gap := by
    dsimp only [gap]
    fun_prop
  refine mem_interior.2 ⟨gap ⁻¹' Set.Ioi 0, fun x hx ↦ ?_, isOpen_Ioi.preimage hcont,
    sub_pos.2 hstrict⟩
  simp only [Set.mem_preimage, Set.mem_Ioi, gap] at hx
  rw [Set.mem_ofPred_eq, thm_4_1_many_smooth hμ hμL]
  linarith

/-- Quadratic expansion equivalence (`\eqref{Cor1.inq}`) for `\eqref{Th1.inq}` over `s : Finset ι`
using `Finset.offDiag`. -/
theorem eq_cor1_inq_iff_th1_inq
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Finset ι} {μ L : ι → ℝ} (hμL : ∀ i ∈ s, μ i < L i)
    (xStar_i : ι → H) (xStar : H) :
    (∑ i ∈ s, μ i * L i * ‖xStar - xStar_i i‖ ^ 2 +
        ∑ p ∈ s.offDiag, ((L p.1 + μ p.1) / 2) * ((L p.2 + μ p.2) / 2) *
          ⟪xStar - xStar_i p.1, xStar - xStar_i p.2⟫_ℝ ≤
      ∑ p ∈ s.offDiag, ((L p.1 - μ p.1) / 2) * ((L p.2 - μ p.2) / 2) *
        ‖xStar - xStar_i p.1‖ * ‖xStar - xStar_i p.2‖) ↔
    ‖∑ i ∈ s, (L i + μ i) • (xStar - xStar_i i)‖ ≤
      ∑ i ∈ s, (L i - μ i) * ‖xStar - xStar_i i‖ := by
  let v : ι → H := fun i ↦ xStar - xStar_i i
  let a : ι → ℝ := fun i ↦ (L i + μ i) / 2
  let b : ι → ℝ := fun i ↦ (L i - μ i) / 2
  have hb_nn : 0 ≤ ∑ i ∈ s, b i * ‖v i‖ :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (div_nonneg (sub_nonneg.2 (hμL i hi).le) (by norm_num)) (norm_nonneg _)
  have hhalf : ‖∑ i ∈ s, (L i + μ i) • v i‖ ≤ ∑ i ∈ s, (L i - μ i) * ‖v i‖ ↔
      ‖∑ i ∈ s, a i • v i‖ ≤ ∑ i ∈ s, b i * ‖v i‖ := by
    have hc : ∑ i ∈ s, (L i + μ i) • v i = (2 : ℝ) • ∑ i ∈ s, a i • v i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [a]
      rw [smul_smul, mul_div_cancel₀ _ two_ne_zero]
    have hr : ∑ i ∈ s, (L i - μ i) * ‖v i‖ = 2 * ∑ i ∈ s, b i * ‖v i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      ring
    rw [hc, hr, norm_smul, Real.norm_ofNat]
    constructor <;> intro h <;> linarith
  rw [hhalf, ← sq_le_sq₀ (norm_nonneg _) hb_nn, norm_sum_smul_sq_eq_offDiag,
    sum_mul_sq_eq_offDiag]
  have hdiag_diff : ∑ i ∈ s, a i ^ 2 * ‖v i‖ ^ 2 - ∑ i ∈ s, (b i * ‖v i‖) ^ 2 =
      ∑ i ∈ s, μ i * L i * ‖v i‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]
    ring
  have hoff_r : ∑ p ∈ s.offDiag, (b p.1 * ‖v p.1‖) * (b p.2 * ‖v p.2‖) =
      ∑ p ∈ s.offDiag, b p.1 * b p.2 * ‖v p.1‖ * ‖v p.2‖ :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hoff_r]
  dsimp only [a, b, v] at hdiag_diff ⊢
  constructor <;> intro h <;> linarith

/-- Finite-index (`Fin m`, `i < j`) quadratic expansion equivalence (`\eqref{Cor1.inq}`) for
`\eqref{Th1.inq}`. -/
theorem eq_cor1_inq_iff_th1_inq_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) {μ L : Fin m → ℝ} (hμL : ∀ i : Fin m, μ i < L i)
    (xStar_i : Fin m → H) (xStar : H) :
    ((1 / 2 : ℝ) * ∑ i : Fin m, μ i * L i * ‖xStar - xStar_i i‖ ^ 2 +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          ((L i + μ i) / 2) * ((L j + μ j) / 2) * ⟪xStar - xStar_i i, xStar - xStar_i j⟫_ℝ ≤
      ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        ((L i - μ i) / 2) * ((L j - μ j) / 2) *
          ‖xStar - xStar_i i‖ * ‖xStar - xStar_i j‖) ↔
    ‖∑ i : Fin m, (L i + μ i) • (xStar - xStar_i i)‖ ≤
      ∑ i : Fin m, (L i - μ i) * ‖xStar - xStar_i i‖ := by
  have h1 := eq_cor1_inq_iff_th1_inq (s := Finset.univ) (fun i _ ↦ hμL i) xStar_i xStar
  have hsymm1 : ∀ i j : Fin m,
      ((L i + μ i) / 2) * ((L j + μ j) / 2) * ⟪xStar - xStar_i i, xStar - xStar_i j⟫_ℝ =
      ((L j + μ j) / 2) * ((L i + μ i) / 2) * ⟪xStar - xStar_i j, xStar - xStar_i i⟫_ℝ :=
    fun i j ↦ by rw [real_inner_comm]; ring
  have hsymm2 : ∀ i j : Fin m,
      ((L i - μ i) / 2) * ((L j - μ j) / 2) * ‖xStar - xStar_i i‖ * ‖xStar - xStar_i j‖ =
      ((L j - μ j) / 2) * ((L i - μ i) / 2) * ‖xStar - xStar_i j‖ * ‖xStar - xStar_i i‖ :=
    fun i j ↦ by ring
  rw [sum_offDiag_fin_symm m _ hsymm1, sum_offDiag_fin_symm m _ hsymm2] at h1
  rw [← h1]
  constructor <;> intro h <;> linarith

end ManySmooth

/-! ### Section 4: Sums with One Nonsmooth Function (`Corollary \ref{Coro.3_2}`) -/

section OneNonsmooth

/-- **Corollary 4.2 (`Corollary \ref{Coro.3_2}`)**: characterization of global minimizers of
`(∑ i ∈ s, f i) + fLast` when `f i ∈ IsSmoothStronglyConvexMin (μ i) ↑(L i) (xStar_i i)`
(`0 ≤ μ i < L i`) and `fLast ∈ IsSmoothStronglyConvexMin μLast ⊤ xStarLast` (`0 ≤ μLast`). -/
theorem cor_4_2_one_nonsmooth
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ L : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) (hμL : ∀ i ∈ s, μ i < L i)
    {μLast : ℝ} (hμLast : 0 ≤ μLast) (xStar_i : ι → H) (xStarLast xStar : H) :
    (∃ (f : ι → H → EReal) (fLast : H → EReal),
      (∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i)) ∧
      IsSmoothStronglyConvexMin μLast ⊤ xStarLast fLast ∧
      IsMinOn (fun x ↦ (∑ i ∈ s, f i x) + fLast x) Set.univ xStar) ↔
    (∑ i ∈ s, ((L i + μ i) / 2) * ⟪xStar - xStar_i i, xStar - xStarLast⟫_ℝ) +
        μLast * ‖xStar - xStarLast‖ ^ 2 ≤
      ∑ i ∈ s, ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ * ‖xStar - xStarLast‖ := by
  classical
  have hL_nn : ∀ i ∈ s, 0 ≤ L i := fun i hi ↦ (hμ i hi).trans (hμL i hi).le
  have hr_nn : ∀ i ∈ s, 0 ≤ ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ := fun i hi ↦
    mul_nonneg (div_nonneg (sub_nonneg.2 (hμL i hi).le) (by norm_num)) (norm_nonneg _)
  have hhs := exists_ball_sum_halfspace_iff
    (c := fun i ↦ ((L i + μ i) / 2) • (xStar - xStar_i i))
    (r := fun i ↦ ((L i - μ i) / 2) * ‖xStar - xStar_i i‖) hr_nn
    (xStar - xStarLast) (μLast * ‖xStar - xStarLast‖ ^ 2)
  have halg : μLast * ‖xStar - xStarLast‖ ^ 2 +
        ⟪∑ i ∈ s, ((L i + μ i) / 2) • (xStar - xStar_i i), xStar - xStarLast⟫_ℝ =
      (∑ i ∈ s, ((L i + μ i) / 2) * ⟪xStar - xStar_i i, xStar - xStarLast⟫_ℝ) +
        μLast * ‖xStar - xStarLast‖ ^ 2 := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    ring
  have hrhs_alg :
      (∑ i ∈ s, ((L i - μ i) / 2) * ‖xStar - xStar_i i‖) * ‖xStar - xStarLast‖ =
        ∑ i ∈ s, ((L i - μ i) / 2) * ‖xStar - xStar_i i‖ * ‖xStar - xStarLast‖ :=
    Finset.sum_mul _ _ _
  rw [halg, hrhs_alg] at hhs
  rw [← hhs]
  constructor
  · rintro ⟨f, fLast, hf, hfLast, hmin⟩
    obtain ⟨g, hg, hgLast⟩ := (isMinOn_sum_add_iff_exists_mem_subdifferential
      (fun i hi ↦ (hf i hi).toIsSmoothStronglyConvex) hL_nn
      hfLast.toIsSmoothStronglyConvex).1 hmin
    refine ⟨g, fun i hi ↦ ?_, ?_⟩
    · exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        (hμ i hi) (hμL i hi) xStar (xStar_i i) (g i)).1 ⟨f i, hf i hi, hg i hi⟩
    · have hcond := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
        hμLast (WithTop.coe_lt_top μLast) xStar xStarLast (-(∑ i ∈ s, g i))).1
        ⟨fLast, hfLast, hgLast⟩
      simpa only [interpolableMinCond_top_iff] using hcond
  · rintro ⟨g, hg, hgLast⟩
    have hex : ∀ i ∈ s, ∃ φ : H → EReal,
        IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) φ ∧
          g i ∈ TauCeti.subdifferential (innerₗ H) φ xStar := fun i hi ↦
      (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        (hμ i hi) (hμL i hi) xStar (xStar_i i) (g i)).2 (hg i hi)
    have hexLast : ∃ φLast : H → EReal,
        IsSmoothStronglyConvexMin μLast ⊤ xStarLast φLast ∧
          -(∑ i ∈ s, g i) ∈ TauCeti.subdifferential (innerₗ H) φLast xStar :=
      (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
        hμLast (WithTop.coe_lt_top μLast) xStar xStarLast (-(∑ i ∈ s, g i))).2
        (interpolableMinCond_top_iff.2 hgLast)
    let f : ι → H → EReal := fun i ↦
      if hi : i ∈ s then (hex i hi).choose else fun _ ↦ 0
    have hf : ∀ i ∈ s, IsSmoothStronglyConvexMin (μ i) (L i : WithTop ℝ) (xStar_i i) (f i) :=
      fun i hi ↦ by dsimp only [f]; split_ifs; exact (hex i hi).choose_spec.1
    have hg_sub : ∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) (f i) xStar :=
      fun i hi ↦ by dsimp only [f]; split_ifs; exact (hex i hi).choose_spec.2
    obtain ⟨fLast, hfLast, hgLast_sub⟩ := hexLast
    refine ⟨f, fLast, hf, hfLast, ?_⟩
    exact (isMinOn_sum_add_iff_exists_mem_subdifferential
      (fun i hi ↦ (hf i hi).toIsSmoothStronglyConvex) hL_nn
      hfLast.toIsSmoothStronglyConvex).2 ⟨g, hg_sub, hgLast_sub⟩

/-- Finite-index (`Fin (m + 1)`) specialization of `cor_4_2_one_nonsmooth`. -/
theorem cor_4_2_one_nonsmooth_fin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) {μ : Fin (m + 1) → ℝ} {L : Fin m → ℝ}
    (hμ : ∀ i : Fin (m + 1), 0 ≤ μ i) (hμL : ∀ i : Fin m, μ i.castSucc < L i)
    (xStar_i : Fin (m + 1) → H) (xStar : H) :
    (∃ f : Fin (m + 1) → H → EReal,
      (∀ i : Fin m,
        IsSmoothStronglyConvexMin (μ i.castSucc) (L i : WithTop ℝ)
          (xStar_i i.castSucc) (f i.castSucc)) ∧
      IsSmoothStronglyConvexMin (μ (Fin.last m)) ⊤
        (xStar_i (Fin.last m)) (f (Fin.last m)) ∧
      IsMinOn (fun x ↦ ∑ i : Fin (m + 1), f i x) Set.univ xStar) ↔
    (∑ i : Fin m, ((L i + μ i.castSucc) / 2) *
        ⟪xStar - xStar_i i.castSucc, xStar - xStar_i (Fin.last m)⟫_ℝ) +
      μ (Fin.last m) * ‖xStar - xStar_i (Fin.last m)‖ ^ 2 ≤
      ∑ i : Fin m, ((L i - μ i.castSucc) / 2) *
        ‖xStar - xStar_i i.castSucc‖ * ‖xStar - xStar_i (Fin.last m)‖ := by
  have hcor := cor_4_2_one_nonsmooth (s := (Finset.univ : Finset (Fin m)))
    (μ := fun i ↦ μ i.castSucc) (L := L) (fun i _ ↦ hμ i.castSucc) (fun i _ ↦ hμL i)
    (hμ (Fin.last m)) (fun i ↦ xStar_i i.castSucc) (xStar_i (Fin.last m)) xStar
  simp only [Finset.mem_univ, forall_true_left] at hcor
  rw [← hcor]
  constructor
  · rintro ⟨f, hfInit, hfLast, hmin⟩
    refine ⟨fun i ↦ f i.castSucc, f (Fin.last m), hfInit, hfLast, ?_⟩
    simpa only [Fin.sum_univ_castSucc] using hmin
  · rintro ⟨fInit, fLast, hfInit, hfLast, hmin⟩
    refine ⟨Fin.snoc fInit fLast, fun i ↦ by simpa only [Fin.snoc_castSucc] using hfInit i,
      by simpa only [Fin.snoc_last] using hfLast, ?_⟩
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hmin

/-- **Limiting correspondence as `L_last → ∞` (`\eqref{Cor1.inq}` → `Corollary \ref{Coro.3_2}`)**:
multiplying the quadratic inequality `\eqref{Cor1.inq}` on `Fin (m + 1)` by `2 / L_last` yields
LHS and RHS functions converging along `atTop` (`L_last → ∞`) to the LHS and RHS of
`cor_4_2_one_nonsmooth_fin`, so frequent feasibility in `thm_4_1_many_smooth_fin` implies
feasibility in `cor_4_2_one_nonsmooth_fin`. -/
theorem cor1_inq_tendsto_cor_4_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) {μ : Fin (m + 1) → ℝ} {LInit : Fin m → ℝ}
    (hμ : ∀ i : Fin (m + 1), 0 ≤ μ i) (hμL : ∀ i : Fin m, μ i.castSucc < LInit i)
    (xStar_i : Fin (m + 1) → H) (xStar : H) :
    let v : Fin (m + 1) → H := fun i ↦ xStar - xStar_i i
    let cor1LHS : ℝ → ℝ := fun LLast ↦
      let L : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) LInit LLast
      (1 / 2 : ℝ) * ∑ i : Fin (m + 1), μ i * L i * ‖v i‖ ^ 2 +
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i,
          ((L i + μ i) / 2) * ((L j + μ j) / 2) * ⟪v i, v j⟫_ℝ
    let cor1RHS : ℝ → ℝ := fun LLast ↦
      let L : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) LInit LLast
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i,
        ((L i - μ i) / 2) * ((L j - μ j) / 2) * ‖v i‖ * ‖v j‖
    Tendsto (fun LLast : ℝ ↦ (2 * cor1LHS LLast) / LLast) atTop
      (𝓝 ((∑ i : Fin m, ((LInit i + μ i.castSucc) / 2) *
          ⟪xStar - xStar_i i.castSucc, xStar - xStar_i (Fin.last m)⟫_ℝ) +
        μ (Fin.last m) * ‖xStar - xStar_i (Fin.last m)‖ ^ 2)) ∧
    Tendsto (fun LLast : ℝ ↦ (2 * cor1RHS LLast) / LLast) atTop
      (𝓝 (∑ i : Fin m, ((LInit i - μ i.castSucc) / 2) *
        ‖xStar - xStar_i i.castSucc‖ * ‖xStar - xStar_i (Fin.last m)‖)) ∧
    ((∃ᶠ LLast : ℝ in atTop,
        ∃ f : Fin (m + 1) → H → EReal,
          (∀ i : Fin (m + 1), IsSmoothStronglyConvexMin (μ i)
            ((Fin.snoc (α := fun _ ↦ ℝ) LInit LLast i : ℝ) : WithTop ℝ)
            (xStar_i i) (f i)) ∧
          IsMinOn (fun x ↦ ∑ i : Fin (m + 1), f i x) Set.univ xStar) →
      ∃ f : Fin (m + 1) → H → EReal,
        (∀ i : Fin m,
          IsSmoothStronglyConvexMin (μ i.castSucc) (LInit i : WithTop ℝ)
            (xStar_i i.castSucc) (f i.castSucc)) ∧
        IsSmoothStronglyConvexMin (μ (Fin.last m)) ⊤
          (xStar_i (Fin.last m)) (f (Fin.last m)) ∧
        IsMinOn (fun x ↦ ∑ i : Fin (m + 1), f i x) Set.univ xStar) := by
  intro v cor1LHS cor1RHS
  let limL : ℝ :=
    (∑ i : Fin m, ((LInit i + μ i.castSucc) / 2) * ⟪v i.castSucc, v (Fin.last m)⟫_ℝ) +
      μ (Fin.last m) * ‖v (Fin.last m)‖ ^ 2
  let limR : ℝ :=
    ∑ i : Fin m, ((LInit i - μ i.castSucc) / 2) * ‖v i.castSucc‖ * ‖v (Fin.last m)‖
  let remL : ℝ :=
    (∑ i : Fin m, μ i.castSucc * LInit i * ‖v i.castSucc‖ ^ 2) +
      2 * (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
        ((LInit i + μ i.castSucc) / 2) * ((LInit j + μ j.castSucc) / 2) *
          ⟪v i.castSucc, v j.castSucc⟫_ℝ) +
      μ (Fin.last m) * (∑ i : Fin m, ((LInit i + μ i.castSucc) / 2) *
        ⟪v i.castSucc, v (Fin.last m)⟫_ℝ)
  let remR : ℝ :=
    2 * (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
      ((LInit i - μ i.castSucc) / 2) * ((LInit j - μ j.castSucc) / 2) *
        ‖v i.castSucc‖ * ‖v j.castSucc‖) -
      μ (Fin.last m) * (∑ i : Fin m, ((LInit i - μ i.castSucc) / 2) *
        ‖v i.castSucc‖ * ‖v (Fin.last m)‖)
  have hLHS_decomp : ∀ LLast : ℝ,
      2 * cor1LHS LLast = LLast * limL + remL := fun LLast ↦ by
    dsimp only [cor1LHS, limL, remL]
    rw [Fin.sum_univ_castSucc, sum_ioi_fin_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hpair : ∑ i : Fin m, ((LInit i + μ i.castSucc) / 2) *
          ((LLast + μ (Fin.last m)) / 2) * ⟪v i.castSucc, v (Fin.last m)⟫_ℝ =
        ((LLast + μ (Fin.last m)) / 2) * ∑ i : Fin m,
          ((LInit i + μ i.castSucc) / 2) * ⟪v i.castSucc, v (Fin.last m)⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpair]
    ring
  have hRHS_decomp : ∀ LLast : ℝ,
      2 * cor1RHS LLast = LLast * limR + remR := fun LLast ↦ by
    dsimp only [cor1RHS, limR, remR]
    rw [sum_ioi_fin_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hpair : ∑ i : Fin m, ((LInit i - μ i.castSucc) / 2) *
          ((LLast - μ (Fin.last m)) / 2) * ‖v i.castSucc‖ * ‖v (Fin.last m)‖ =
        ((LLast - μ (Fin.last m)) / 2) * ∑ i : Fin m,
          ((LInit i - μ i.castSucc) / 2) * ‖v i.castSucc‖ * ‖v (Fin.last m)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpair]
    ring
  have hLHS_eq : ∀ᶠ LLast : ℝ in atTop,
      (2 * cor1LHS LLast) / LLast = remL * LLast⁻¹ + limL := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LLast hL
    rw [hLHS_decomp LLast]
    field_simp [hL.ne']
    ring
  have hRHS_eq : ∀ᶠ LLast : ℝ in atTop,
      (2 * cor1RHS LLast) / LLast = remR * LLast⁻¹ + limR := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with LLast hL
    rw [hRHS_decomp LLast]
    field_simp [hL.ne']
    ring
  have hLimL : Tendsto (fun LLast : ℝ ↦ (2 * cor1LHS LLast) / LLast) atTop (𝓝 limL) := by
    refine Tendsto.congr' (hLHS_eq.mono fun _ h ↦ h.symm) ?_
    simpa using (Tendsto.mul (tendsto_const_nhds (x := remL)) tendsto_inv_atTop_zero).add
      (tendsto_const_nhds (x := limL))
  have hLimR : Tendsto (fun LLast : ℝ ↦ (2 * cor1RHS LLast) / LLast) atTop (𝓝 limR) := by
    refine Tendsto.congr' (hRHS_eq.mono fun _ h ↦ h.symm) ?_
    simpa using (Tendsto.mul (tendsto_const_nhds (x := remR)) tendsto_inv_atTop_zero).add
      (tendsto_const_nhds (x := limR))
  refine ⟨hLimL, hLimR, fun hfreq ↦ ?_⟩
  rw [cor_4_2_one_nonsmooth_fin m hμ hμL]
  have hle_freq : ∃ᶠ LLast : ℝ in atTop,
      (2 * cor1LHS LLast) / LLast ≤ (2 * cor1RHS LLast) / LLast := by
    have hev_gt : ∀ᶠ LLast : ℝ in atTop, max (μ (Fin.last m)) 0 < LLast :=
      eventually_gt_atTop (max (μ (Fin.last m)) 0)
    refine (hfreq.and_eventually hev_gt).mono fun LLast ⟨hex, hL⟩ ↦ ?_
    have hμL_all : ∀ i : Fin (m + 1),
        μ i < Fin.snoc (α := fun _ ↦ ℝ) LInit LLast i := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using lt_of_le_of_lt (le_max_left _ _) hL
      · simpa only [Fin.snoc_castSucc] using hμL j
    have hL_pos : 0 < LLast := lt_of_le_of_lt (le_max_right _ _) hL
    have hth1 := (thm_4_1_many_smooth_fin (m + 1) hμ hμL_all xStar_i xStar).mp hex
    have hcor1 := (eq_cor1_inq_iff_th1_inq_fin (m + 1) hμL_all xStar_i xStar).mpr hth1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcor1 (by norm_num)) hL_pos.le
  by_contra! hlt
  have hev_lt : ∀ᶠ LLast : ℝ in atTop,
      (2 * cor1RHS LLast) / LLast < (2 * cor1LHS LLast) / LLast :=
    hLimR.eventually_lt hLimL hlt
  obtain ⟨LLast, hle, hlt'⟩ := (hle_freq.and_eventually hev_lt).exists
  linarith

end OneNonsmooth

end Papers.arxiv_2403_05467

end
