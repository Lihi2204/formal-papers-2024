module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v2),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import Papers.arxiv_2410_05247.Defs

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Chebyshev Equioscillation Theorems for `arXiv:2410.05247`

Formalization of `equiosc.tex` from Morozov–Zheltkov–Osinsky,
*Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm*,
under standard Lean axioms:

* `classical_equioscillation_theorem`: classical polynomial Chebyshev equioscillation criterion
  (`theorem:classical_equioscillation_theorem`).
* `isBestUniformApprox_of_residual_alternating_signs_succ` and
  `isBestUniformApprox_iff_residual_alternating_signs_succ`: discrete equioscillation criterion for
  `(r + 1) × r` Chebyshev matrices (`lemma:residual_alternating_signs`).
* `isBestUniformApprox_of_residual_alternating_signs`,
  `isBestUniformApprox_iff_residual_alternating_signs`, and
  `exists_submatrix_alternating_of_isBestUniformApprox`: discrete equioscillation criterion for
  general `n × r` Chebyshev matrices (`theorem:residual_alternating_signs`).
* `vandermondeRect`, `isChebyshev_vandermondeRect`, `omitRowDet_vandermondeRect_pos`,
  `vandermondeRect_residual_alternating_iff`, `vandermondeRect_mulVec_coeff`, and
  `vandermondeRect_isBestUniformApprox_iff`: reduction of discrete equioscillation on rectangular
  Vandermonde matrices to classical sign alternation (`equiosc.tex:158-166`).
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix

/-! ### Classical Chebyshev equioscillation theorem -/

/-- Classical Chebyshev equioscillation theorem (`theorem:classical_equioscillation_theorem`,
`equiosc.tex:2-9`): on a compact interval `[a, b]` with `a < b`, a polynomial `g` of degree at
most `d` attains `Polynomial.bestUniformError a b d f` if and only if there exist `d + 2` strictly
increasing points `x_0 < ... < x_{d+1}` in `[a, b]` and a sign `σ ∈ {1, -1}` such that
`f(x_j) - g(x_j) = σ * (-1)^j * ‖f - g‖` for all `j`. -/
theorem classical_equioscillation_theorem {a b : ℝ} (hab : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) {g : Polynomial ℝ} (hg : g ∈ Polynomial.degreeLE ℝ d) :
    ‖f - g.toContinuousMapOn (Set.Icc a b)‖ = Polynomial.bestUniformError a b d f ↔
      ∃ (x : Fin (d + 2) → ℝ) (hx : ∀ j : Fin (d + 2), x j ∈ Set.Icc a b) (σ : ℝ),
        StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin (d + 2),
            f ⟨x j, hx j⟩ - g.eval (x j) =
              σ * (-1 : ℝ) ^ (j : ℕ) * ‖f - g.toContinuousMapOn (Set.Icc a b)‖ := by
  rw [Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn hab d f hg,
    Polynomial.isEquioscillatingOn_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hg, h⟩⟩

/-! ### Discrete equioscillation for `(r + 1) × r` Chebyshev matrices -/

private lemma real_sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma real_sign_mul_abs_eq_self (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma real_sign_neg_one_pow (k : ℕ) : Real.sign ((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h]
  · exact Real.sign_one
  · rw [Real.sign_neg, Real.sign_one]

private lemma alternatingSigns_neg_one_pow (k : ℕ) :
    AlternatingSigns (fun j : Fin k ↦ (-1 : ℝ) ^ (j : ℕ)) :=
  (alternatingSigns_def _).mpr ⟨1, Or.inl rfl, fun j ↦ by rw [real_sign_neg_one_pow, one_mul]⟩

/-- Sufficient condition for `(r + 1) × r` discrete equioscillation (converse direction of
`lemma:residual_alternating_signs`, `equiosc.tex:77-108`): if `V ∈ ℝ^{(r + 1) × r}` is Chebyshev,
every coordinate of `w = a - V *ᵥ u` attains `‖w‖`, and `j ↦ w j * D_j(V)` has strictly
alternating signs, then `u` is the best uniform approximant to `a` in the column space of `V`. -/
theorem isBestUniformApprox_of_residual_alternating_signs_succ {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev)
    {a : Fin (r + 1) → ℝ} {u : Fin r → ℝ}
    (habs : ∀ j : Fin (r + 1), |(a - V *ᵥ u) j| = ‖a - V *ᵥ u‖)
    (halt : AlternatingSigns fun j : Fin (r + 1) ↦ (a - V *ᵥ u) j * V.omitRowDet j) :
    V.IsBestUniformApprox a u := by
  obtain ⟨σ, _, hsign⟩ := (alternatingSigns_def _).mp halt
  rw [Matrix.isBestUniformApprox_iff_remez_sum]
  have hact_mem : ∀ j : Fin (r + 1), j ∈ Matrix.activeIndices V a u := fun j ↦
    Matrix.mem_activeIndices_iff.mpr (habs j)
  have hact_univ : Matrix.activeIndices V a u = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr hact_mem
  refine ⟨fun j ↦ |V.omitRowDet j.1|, fun j ↦ abs_nonneg _,
    ⟨⟨0, hact_mem 0⟩, abs_ne_zero.mpr (hV.omitRowDet_ne_zero 0)⟩, ?_⟩
  have hterm : ∀ j : Fin (r + 1),
      Real.sign (a j - (V *ᵥ u) j) * |V.omitRowDet j| = σ * V.signedOmitRowDet j := by
    intro j
    calc Real.sign (a j - (V *ᵥ u) j) * |V.omitRowDet j|
        = Real.sign (a j - (V *ᵥ u) j) * (Real.sign (V.omitRowDet j) * V.omitRowDet j) := by
            rw [real_sign_mul_self_eq_abs]
      _ = (Real.sign (a j - (V *ᵥ u) j) * Real.sign (V.omitRowDet j)) * V.omitRowDet j := by
            ring
      _ = Real.sign ((a - V *ᵥ u) j * V.omitRowDet j) * V.omitRowDet j := by
            rw [← real_sign_mul]; rfl
      _ = (σ * (-1 : ℝ) ^ (j : ℕ)) * V.omitRowDet j := by rw [hsign j]
      _ = σ * V.signedOmitRowDet j := by rw [Matrix.signedOmitRowDet_apply]; ring
  have hsum_eq :
      ∑ j : Matrix.activeIndices V a u,
        (Real.sign (a j.1 - (V *ᵥ u) j.1) * |V.omitRowDet j.1|) • V j.1 =
      ∑ j : Fin (r + 1), (σ * V.signedOmitRowDet j) • V j := by
    rw [Finset.sum_coe_sort (Matrix.activeIndices V a u)
      (fun j ↦ (Real.sign (a j - (V *ᵥ u) j) * |V.omitRowDet j|) • V j), hact_univ]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
  rw [hsum_eq]
  ext c
  have horth := congr_fun (Matrix.transpose_mulVec_signedOmitRowDet V) c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at horth
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  calc ∑ j : Fin (r + 1), σ * V.signedOmitRowDet j * V j c
      = σ * ∑ j : Fin (r + 1), V j c * V.signedOmitRowDet j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = σ * 0 := by rw [horth]
    _ = 0 := mul_zero σ

/-- Discrete equioscillation criterion for `(r + 1) × r` Chebyshev matrices
(`lemma:residual_alternating_signs`, `equiosc.tex:17-110`): when `V ∈ ℝ^{(r + 1) × r}` is Chebyshev
and `a ∉ Set.range V.mulVec`, a vector `u ∈ ℝ^r` minimizes `‖a - V *ᵥ u‖` if and only if every
entry of `w = a - V *ᵥ u` satisfies `|w j| = ‖w‖` and the weighted residual sequence
`j ↦ w j * D_j(V)` has strictly alternating signs. -/
theorem isBestUniformApprox_iff_residual_alternating_signs_succ {r : ℕ}
    {V : Matrix (Fin (r + 1)) (Fin r) ℝ} (hV : V.IsChebyshev)
    {a : Fin (r + 1) → ℝ} (ha : a ∉ Set.range V.mulVec) {u : Fin r → ℝ} :
    V.IsBestUniformApprox a u ↔
      (∀ j : Fin (r + 1), |(a - V *ᵥ u) j| = ‖a - V *ᵥ u‖) ∧
        AlternatingSigns fun j : Fin (r + 1) ↦ (a - V *ᵥ u) j * V.omitRowDet j := by
  constructor
  · intro hu
    have hu_eq : u = V.dzyadykSol a :=
      (hV.bestUniformApprox_eq hu).symm.trans (hV.bestUniformApprox_eq_dzyadykSol a)
    rw [hu_eq]
    set S : ℝ := ∑ k : Fin (r + 1), (-1 : ℝ) ^ (k : ℕ) * V.omitRowDet k * a k
    set W : ℝ := ∑ k : Fin (r + 1), |V.omitRowDet k|
    have hWpos : 0 < W := hV.sum_abs_omitRowDet_pos
    have hnorm : ‖a - V *ᵥ V.dzyadykSol a‖ = |S| / W := hV.norm_sub_mulVec_dzyadykSol a
    have hpos : 0 < |S| / W := by
      rw [← hV.uniformApproxError_eq_dzyadyk a]
      exact Matrix.uniformApproxError_pos_iff.mpr ha
    have hS_ne : S ≠ 0 := by
      intro h0
      rw [h0, abs_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hSW_ne : S / W ≠ 0 := div_ne_zero hS_ne hWpos.ne'
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hprod := hV.sub_mulVec_dzyadykSol_mul_omitRowDet a j
      have hDj_pos : 0 < |V.omitRowDet j| := abs_pos.mpr (hV.omitRowDet_ne_zero j)
      have habs_prod : |(a - V *ᵥ V.dzyadykSol a) j| * |V.omitRowDet j| =
          (|S| / W) * |V.omitRowDet j| := by
        calc |(a - V *ᵥ V.dzyadykSol a) j| * |V.omitRowDet j|
            = |(a j - (V *ᵥ V.dzyadykSol a) j) * V.omitRowDet j| := (abs_mul _ _).symm
          _ = |(S / W) * ((-1 : ℝ) ^ (j : ℕ) * |V.omitRowDet j|)| := by rw [hprod]
          _ = |S / W| * (|(-1 : ℝ) ^ (j : ℕ)| * |V.omitRowDet j|) := by
                rw [abs_mul, abs_mul, abs_abs]
          _ = (|S| / W) * |V.omitRowDet j| := by
                rw [abs_div, abs_of_pos hWpos, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hnorm]
      exact mul_right_cancel₀ hDj_pos.ne' habs_prod
    · have hfun :
          (fun j : Fin (r + 1) ↦ (a - V *ᵥ V.dzyadykSol a) j * V.omitRowDet j) =
            fun j : Fin (r + 1) ↦
              ((S / W) • fun i : Fin (r + 1) ↦ (-1 : ℝ) ^ (i : ℕ)) j * |V.omitRowDet j| := by
        funext j
        change (a j - (V *ᵥ V.dzyadykSol a) j) * V.omitRowDet j = _
        rw [hV.sub_mulVec_dzyadykSol_mul_omitRowDet a j]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfun, alternatingSigns_mul_pos_iff (fun j ↦ abs_pos.mpr (hV.omitRowDet_ne_zero j)),
        alternatingSigns_smul_iff hSW_ne]
      exact alternatingSigns_neg_one_pow (r + 1)
  · rintro ⟨habs, halt⟩
    exact isBestUniformApprox_of_residual_alternating_signs_succ hV habs halt

/-! ### Discrete equioscillation for general `n × r` Chebyshev matrices -/

private lemma submatrix_mulVec_apply {m₁ m₂ k : Type*} [Fintype k]
    (V : Matrix m₂ k ℝ) (J : m₁ → m₂) (u : k → ℝ) (i : m₁) :
    (V.submatrix J id *ᵥ u) i = (V *ᵥ u) (J i) := by
  rfl

private lemma uniformApproxError_submatrix_orderEmbOfFin {n r : ℕ}
    (V : Matrix (Fin n) (Fin r) ℝ) (a : Fin n → ℝ)
    (J' : Finset (Fin n)) (hcard : J'.card = r + 1) :
    Matrix.uniformApproxError (V.submatrix (J'.orderEmbOfFin hcard) id)
        (a ∘ J'.orderEmbOfFin hcard) =
      V.subUniformApproxError a J' := by
  set emb : Fin (r + 1) ↪o Fin n := J'.orderEmbOfFin hcard
  set iso : Fin (r + 1) ≃o J' := J'.orderIsoOfFin hcard
  have hnorm_eq : ∀ u : Fin r → ℝ,
      ‖a ∘ emb - V.submatrix emb id *ᵥ u‖ =
        ‖(fun j : J' ↦ a j.1) - V.submatrix (Subtype.val : J' → Fin n) id *ᵥ u‖ := by
    intro u
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      have hval : (a ∘ emb - V.submatrix emb id *ᵥ u) k =
          ((fun j : J' ↦ a j.1) - V.submatrix (Subtype.val : J' → Fin n) id *ᵥ u) (iso k) := by
        rfl
      rw [hval]
      exact norm_le_pi_norm _ (iso k)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      have hval :
          ((fun j : J' ↦ a j.1) - V.submatrix (Subtype.val : J' → Fin n) id *ᵥ u) j =
            (a ∘ emb - V.submatrix emb id *ᵥ u) (iso.symm j) := by
        have hcoe : emb (iso.symm j) = j.1 := by
          change (iso (iso.symm j)).1 = j.1
          simp
        simp only [Pi.sub_apply, Function.comp_apply, submatrix_mulVec_apply, hcoe]
      rw [hval]
      exact norm_le_pi_norm _ (iso.symm j)
  rw [Matrix.subUniformApproxError_def, Matrix.uniformApproxError_def,
    Matrix.uniformApproxError_def]
  congr 1
  ext y
  simp only [Set.mem_range, hnorm_eq]

/-- Sufficient condition for general `n × r` discrete equioscillation (converse direction of
`theorem:residual_alternating_signs`, `equiosc.tex:132-155`): if `V ∈ ℝ^{n × r}` is Chebyshev and
there exists a strictly increasing `J : Fin (r + 1) → Fin n` on which `|(a - V *ᵥ u) (J k)| =
‖a - V *ᵥ u‖` and `k ↦ (a - V *ᵥ u) (J k) * D_k(V(J))` alternates in sign, then `u` is a best
uniform approximant to `a` in the column space of `V`. -/
theorem isBestUniformApprox_of_residual_alternating_signs {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    {a : Fin n → ℝ} {u : Fin r → ℝ}
    {J : Fin (r + 1) → Fin n} (hJ_mono : StrictMono J)
    (hJ_abs : ∀ k : Fin (r + 1), |(a - V *ᵥ u) (J k)| = ‖a - V *ᵥ u‖)
    (hJ_alt : AlternatingSigns fun k : Fin (r + 1) ↦
      (a - V *ᵥ u) (J k) * (V.submatrix J id).omitRowDet k) :
    V.IsBestUniformApprox a u := by
  classical
  have : Nonempty (Fin n) := ⟨J 0⟩
  set VJ : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix J id
  set aJ : Fin (r + 1) → ℝ := a ∘ J
  have hVJ : VJ.IsChebyshev :=
    hV.submatrix_rows ⟨J, hJ_mono.injective⟩ ⟨Fin.castLEEmb (Nat.le_succ r)⟩
  have hres_eq : ∀ k : Fin (r + 1), (aJ - VJ *ᵥ u) k = (a - V *ᵥ u) (J k) := fun _ ↦ rfl
  have hnorm_eq : ‖aJ - VJ *ᵥ u‖ = ‖a - V *ᵥ u‖ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      rw [Real.norm_eq_abs, hres_eq k, hJ_abs k]
    · calc ‖a - V *ᵥ u‖ = |(aJ - VJ *ᵥ u) 0| := (hJ_abs 0).symm
        _ = ‖(aJ - VJ *ᵥ u) 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖aJ - VJ *ᵥ u‖ := norm_le_pi_norm _ 0
  have hJ_abs' : ∀ k : Fin (r + 1), |(aJ - VJ *ᵥ u) k| = ‖aJ - VJ *ᵥ u‖ := fun k ↦ by
    rw [hres_eq k, hnorm_eq, hJ_abs k]
  have huJ : VJ.IsBestUniformApprox aJ u :=
    isBestUniformApprox_of_residual_alternating_signs_succ hVJ hJ_abs' hJ_alt
  obtain ⟨δ, hδ_nonneg, ⟨k₀, hk₀_ne⟩, hδ_sum⟩ :=
    (Matrix.isBestUniformApprox_iff_remez_sum VJ aJ u).mp huJ
  rw [Matrix.isBestUniformApprox_iff_remez_sum]
  let δhat : Matrix.activeIndices V a u → ℝ :=
    fun j ↦ ∑ k : Matrix.activeIndices VJ aJ u, if J k.1 = j.1 then δ k else 0
  have hJk_mem : ∀ k : Fin (r + 1), J k ∈ Matrix.activeIndices V a u := fun k ↦
    Matrix.mem_activeIndices_iff.mpr (hJ_abs k)
  refine ⟨δhat, fun j ↦ Finset.sum_nonneg fun k _ ↦ ?_, ?_, ?_⟩
  · split_ifs
    · exact hδ_nonneg k
    · exact le_rfl
  · refine ⟨⟨J k₀.1, hJk_mem k₀.1⟩, ?_⟩
    have hval : δhat ⟨J k₀.1, hJk_mem k₀.1⟩ = δ k₀ := by
      simp only [δhat]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        have hne : J k.1 ≠ J k₀.1 := fun h ↦ hk (Subtype.ext (hJ_mono.injective h))
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    rw [hval]
    exact hk₀_ne
  · calc ∑ j : Matrix.activeIndices V a u,
          (Real.sign (a j.1 - (V *ᵥ u) j.1) * δhat j) • V j.1
        = ∑ j : Matrix.activeIndices V a u,
            ∑ k : Matrix.activeIndices VJ aJ u,
              (if J k.1 = j.1 then
                (Real.sign (a j.1 - (V *ᵥ u) j.1) * δ k) • V j.1
              else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [δhat, Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ k : Matrix.activeIndices VJ aJ u,
            ∑ j : Matrix.activeIndices V a u,
              (if J k.1 = j.1 then
                (Real.sign (a j.1 - (V *ᵥ u) j.1) * δ k) • V j.1
              else 0) := Finset.sum_comm
      _ = ∑ k : Matrix.activeIndices VJ aJ u,
            (Real.sign (aJ k.1 - (VJ *ᵥ u) k.1) * δ k) • VJ k.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single ⟨J k.1, hJk_mem k.1⟩]
          · have hrow : V (J k.1) = VJ k.1 := by ext c; rfl
            simp [aJ, VJ, submatrix_mulVec_apply, hrow]
          · intro j _ hj
            have hne : J k.1 ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
            simp [hne]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = 0 := hδ_sum

/-- Discrete equioscillation theorem for Chebyshev matrices (`theorem:residual_alternating_signs`,
`equiosc.tex:113-157`): when `V ∈ ℝ^{n × r}` is Chebyshev and `a ∉ Set.range V.mulVec`, a vector
`u ∈ ℝ^r` minimizes `‖a - V *ᵥ u‖` if and only if there exists a strictly increasing selection
`J : Fin (r + 1) → Fin n` such that `|(a - V *ᵥ u) (J k)| = ‖a - V *ᵥ u‖` for all `k` and the
weighted residual sequence `k ↦ (a - V *ᵥ u) (J k) * D_k(V(J))` has strictly alternating signs. -/
theorem isBestUniformApprox_iff_residual_alternating_signs {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    {a : Fin n → ℝ} (ha : a ∉ Set.range V.mulVec) {u : Fin r → ℝ} :
    V.IsBestUniformApprox a u ↔
      ∃ J : Fin (r + 1) → Fin n,
        StrictMono J ∧
        (∀ k : Fin (r + 1), |(a - V *ᵥ u) (J k)| = ‖a - V *ᵥ u‖) ∧
        AlternatingSigns fun k : Fin (r + 1) ↦
          (a - V *ᵥ u) (J k) * (V.submatrix J id).omitRowDet k := by
  constructor
  · intro hu
    obtain ⟨J', hJ'_char, hJ'_card⟩ := hV.exists_isCharacteristicSet_card_eq ha
    have hcard : J'.card = r + 1 := by simpa using hJ'_card
    let emb : Fin (r + 1) ↪o Fin n := J'.orderEmbOfFin hcard
    set VJ : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix emb id
    set aJ : Fin (r + 1) → ℝ := a ∘ emb
    have hVJ : VJ.IsChebyshev :=
      hV.submatrix_rows emb.toEmbedding ⟨Fin.castLEEmb (Nat.le_succ r)⟩
    have herr_eq : VJ.uniformApproxError aJ = V.uniformApproxError a := by
      rw [uniformApproxError_submatrix_orderEmbOfFin V a J' hcard,
        (Matrix.isCharacteristicSet_iff.mp hJ'_char).1]
    have haJ : aJ ∉ Set.range VJ.mulVec := by
      rw [← Matrix.uniformApproxError_pos_iff, herr_eq]
      exact Matrix.uniformApproxError_pos_iff.mpr ha
    have hnorm_le : ‖aJ - VJ *ᵥ u‖ ≤ ‖a - V *ᵥ u‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      exact norm_le_pi_norm (a - V *ᵥ u) (emb k)
    have hnorm_ge : ‖a - V *ᵥ u‖ ≤ ‖aJ - VJ *ᵥ u‖ := by
      rw [Matrix.isBestUniformApprox_iff_norm_eq.mp hu, ← herr_eq]
      exact Matrix.uniformApproxError_le VJ aJ u
    have hnorm_eq : ‖aJ - VJ *ᵥ u‖ = ‖a - V *ᵥ u‖ := le_antisymm hnorm_le hnorm_ge
    have huJ : VJ.IsBestUniformApprox aJ u := by
      rw [Matrix.isBestUniformApprox_iff_norm_eq, hnorm_eq, herr_eq]
      exact Matrix.isBestUniformApprox_iff_norm_eq.mp hu
    obtain ⟨habs, halt⟩ :=
      (isBestUniformApprox_iff_residual_alternating_signs_succ hVJ haJ).mp huJ
    refine ⟨emb, emb.strictMono, fun k ↦ ?_, halt⟩
    simpa [aJ, VJ, submatrix_mulVec_apply, hnorm_eq] using habs k
  · rintro ⟨J, hJ_mono, hJ_abs, hJ_alt⟩
    exact isBestUniformApprox_of_residual_alternating_signs hV hJ_mono hJ_abs hJ_alt

/-- Forward corollary of `isBestUniformApprox_iff_residual_alternating_signs` stated directly from
a positive residual norm `0 < ‖a - V *ᵥ u‖`. -/
theorem exists_submatrix_alternating_of_isBestUniformApprox {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    {a : Fin n → ℝ} {u : Fin r → ℝ}
    (hu : V.IsBestUniformApprox a u) (hpos : 0 < ‖a - V *ᵥ u‖) :
    ∃ J : Fin (r + 1) → Fin n,
      StrictMono J ∧
      (∀ k : Fin (r + 1), |(a - V *ᵥ u) (J k)| = ‖a - V *ᵥ u‖) ∧
      AlternatingSigns fun k : Fin (r + 1) ↦
        (a - V *ᵥ u) (J k) * (V.submatrix J id).omitRowDet k := by
  have ha : a ∉ Set.range V.mulVec := by
    rw [← Matrix.uniformApproxError_pos_iff, ← Matrix.isBestUniformApprox_iff_norm_eq.mp hu]
    exact hpos
  exact (isBestUniformApprox_iff_residual_alternating_signs hV ha).mp hu

/-! ### Vandermonde reduction to classical equioscillation -/

/-- Rectangular `(d + 2) × (d + 1)` Vandermonde matrix `W(x_0, ..., x_{d+1})` with `(i, j)` entry
`x_i ^ j` (`equiosc.tex:162`). -/
def vandermondeRect {d : ℕ} (x : Fin (d + 2) → ℝ) : Matrix (Fin (d + 2)) (Fin (d + 1)) ℝ :=
  Matrix.of fun (i : Fin (d + 2)) (j : Fin (d + 1)) ↦ x i ^ (j : ℕ)

/-- Definitional unfolding of `vandermondeRect`. -/
theorem vandermondeRect_def {d : ℕ} (x : Fin (d + 2) → ℝ) :
    vandermondeRect x = Matrix.of fun (i : Fin (d + 2)) (j : Fin (d + 1)) ↦ x i ^ (j : ℕ) := by
  rfl

/-- Entrywise evaluation of `vandermondeRect`. -/
@[simp]
theorem vandermondeRect_apply {d : ℕ} (x : Fin (d + 2) → ℝ)
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    vandermondeRect x i j = x i ^ (j : ℕ) := by
  rfl

private lemma vandermondeRect_submatrix_eq_vandermonde {d : ℕ} (x : Fin (d + 2) → ℝ)
    (s : Fin (d + 1) → Fin (d + 2)) :
    (vandermondeRect x).submatrix s id = Matrix.vandermonde (x ∘ s) := by
  ext i j
  simp [Matrix.vandermonde_apply]

/-- A rectangular Vandermonde matrix on strictly increasing nodes is Chebyshev. -/
theorem isChebyshev_vandermondeRect {d : ℕ} {x : Fin (d + 2) → ℝ} (hx : StrictMono x) :
    (vandermondeRect x).IsChebyshev := by
  rw [Matrix.isChebyshev_iff]
  refine ⟨⟨Fin.castLEEmb (Nat.le_succ (d + 1))⟩, fun s ↦ ?_⟩
  rw [vandermondeRect_submatrix_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  exact hx.injective.comp s.injective

/-- Every row-omission minor of `vandermondeRect x` on strictly increasing nodes `x` is strictly
positive (`equiosc.tex:162-166`). -/
theorem omitRowDet_vandermondeRect_pos {d : ℕ} {x : Fin (d + 2) → ℝ} (hx : StrictMono x) :
    ∀ j : Fin (d + 2), 0 < (vandermondeRect x).omitRowDet j := by
  intro j
  rw [Matrix.omitRowDet_def, Matrix.omitRow_def, vandermondeRect_submatrix_eq_vandermonde,
    Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun k hk ↦ ?_
  have hmono : StrictMono (x ∘ j.succAbove) := hx.comp (Fin.strictMono_succAbove j)
  exact sub_pos.mpr (hmono (Finset.mem_Ioi.mp hk))

/-- Because all row-omission minors of `vandermondeRect x` are strictly positive for strictly
increasing nodes `x`, alternating signs of `j ↦ w j * D_j(W(x))` reduce directly to alternating
signs of `w` (`equiosc.tex:158-166`). -/
theorem vandermondeRect_residual_alternating_iff {d : ℕ} {x : Fin (d + 2) → ℝ}
    (hx : StrictMono x) (w : Fin (d + 2) → ℝ) :
    AlternatingSigns (fun j : Fin (d + 2) ↦ w j * (vandermondeRect x).omitRowDet j) ↔
      AlternatingSigns w :=
  alternatingSigns_mul_pos_iff (omitRowDet_vandermondeRect_pos hx)

/-- Multiplying `vandermondeRect x` by the coefficients of a polynomial `g` of degree at most `d`
evaluates `g` at the nodes `x`. -/
theorem vandermondeRect_mulVec_coeff {d : ℕ} (x : Fin (d + 2) → ℝ)
    {g : Polynomial ℝ} (hg : g ∈ Polynomial.degreeLE ℝ d) (j : Fin (d + 2)) :
    (vandermondeRect x *ᵥ fun k : Fin (d + 1) ↦ g.coeff (k : ℕ)) j = g.eval (x j) := by
  have hdeg : g.natDegree < d + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hg))
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ x j ^ k * g.coeff k) (d + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Discrete equioscillation for `vandermondeRect x` on strictly increasing nodes
(`equiosc.tex:158-166`): `u` minimizes `‖a - W(x) *ᵥ u‖` if and only if the residual
`w = a - W(x) *ᵥ u` takes the values `σ * (-1)^j * ‖w‖` for a fixed sign `σ ∈ {1, -1}`. -/
theorem vandermondeRect_isBestUniformApprox_iff {d : ℕ} {x : Fin (d + 2) → ℝ} (hx : StrictMono x)
    {a : Fin (d + 2) → ℝ} (ha : a ∉ Set.range (vandermondeRect x).mulVec) {u : Fin (d + 1) → ℝ} :
    (vandermondeRect x).IsBestUniformApprox a u ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ j : Fin (d + 2),
          (a - vandermondeRect x *ᵥ u) j =
            σ * (-1 : ℝ) ^ (j : ℕ) * ‖a - vandermondeRect x *ᵥ u‖ := by
  rw [isBestUniformApprox_iff_residual_alternating_signs_succ (isChebyshev_vandermondeRect hx) ha,
    vandermondeRect_residual_alternating_iff hx, alternatingSigns_def]
  set w : Fin (d + 2) → ℝ := a - vandermondeRect x *ᵥ u
  constructor
  · rintro ⟨habs, ⟨σ, hσ, hsign⟩⟩
    refine ⟨σ, hσ, fun j ↦ ?_⟩
    calc w j = Real.sign (w j) * |w j| := (real_sign_mul_abs_eq_self (w j)).symm
      _ = σ * (-1 : ℝ) ^ (j : ℕ) * ‖w‖ := by rw [hsign j, habs j]
  · rintro ⟨σ, hσ, hval⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ ha ⟨u, (sub_eq_zero.mp h0).symm⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hsign_σ : Real.sign σ = σ := by
      rcases hσ with rfl | rfl
      · exact Real.sign_one
      · rw [Real.sign_neg, Real.sign_one]
    refine ⟨fun j ↦ ?_, ⟨σ, hσ, fun j ↦ ?_⟩⟩
    · rw [hval j, abs_mul, abs_mul, habs_σ, one_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos hw_pos]
    · rw [hval j, real_sign_mul, real_sign_mul, hsign_σ, real_sign_neg_one_pow,
        Real.sign_of_pos hw_pos, mul_one]

end Papers.arxiv_2410_05247
