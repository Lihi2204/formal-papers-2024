module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.PLaplacian

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete $p$-Laplacian Comparison Principle and First Eigenpair Characterization

This module formalizes the discrete $p$-Laplacian comparison principle
(Appendix Lemma `\label{maximum_principle}`) and the characterization, simplicity, and canonical
normalization of the first $p$-Laplacian eigenpair of Deidda–Segala–Putti, *Graph
$p$-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy Functions*
(`arXiv:2405.07056`, `Main.tex`).

## Main declarations

- **Comparison principle**: `pLaplacianTotal_comparison`,
  `pLaplacian_comparison`.
- **First $p$-Laplacian eigenpair**:
  `exists_first_pLaplacianEigenpair`, `eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair`,
  `exists_ne_zero_smul_of_isPLaplacianEigenpair_eq`, `first_pLaplacianEigenpair_characterization`,
  `first_pLaplacianEigenvalue_pos`, `firstPLaplacianEigenvalue`, `firstPLaplacianEigenfunction`,
  `firstPLaplacianEigenpair_spec`, `firstPLaplacianEigenfunction_unique_of_pos_norm`.

## Source correspondence

- `Main.tex:290-297`: simplicity and
  strict positivity characterization of the first $p$-Laplacian eigenpair.
- `Main.tex:1866-1869`: discrete $p$-Laplacian comparison principle.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2405_07056

/-! ### 1. Discrete $p$-Laplacian Comparison Principle -/

section ComparisonPrinciple
variable {V : Type*}

private lemma mul_signedPow_sub_one {p t : ℝ} (hp : 0 < p) :
    t * WeightedGraph.signedPow (p - 1) t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hp.ne']
  · rw [WeightedGraph.signedPow_def]
    calc t * (|t| ^ (p - 1 - 1) * t) = |t| ^ (p - 1 - 1) * |t| ^ (2 : ℝ) := by
          rw [mul_left_comm, ← sq, ← sq_abs, Real.rpow_two]
      _ = |t| ^ ((p - 1 - 1) + 2) := (Real.rpow_add (abs_pos.mpr ht) _ _).symm
      _ = |t| ^ p := by ring_nf

private lemma signedPow_mul (β c t : ℝ) : WeightedGraph.signedPow β (c * t) =
    WeightedGraph.signedPow β c * WeightedGraph.signedPow β t := by
  rw [WeightedGraph.signedPow_def, WeightedGraph.signedPow_def, WeightedGraph.signedPow_def,
    abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg t)]; ring

private lemma signedPow_pos_of_pos {β t : ℝ} (ht : 0 < t) : 0 < WeightedGraph.signedPow β t :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') _) ht

private lemma signedPow_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMono (WeightedGraph.signedPow (p - 1)) := by
  have hβ : 0 < p - 1 := sub_pos.mpr hp; intro x y hxy; rcases le_or_gt 0 x with hx | hx
  · rw [WeightedGraph.signedPow_of_nonneg hβ hx,
      WeightedGraph.signedPow_of_nonneg hβ (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hβ
  · rcases le_or_gt 0 y with hy | hy
    · have hx_neg : WeightedGraph.signedPow (p - 1) x < 0 := by
        rw [← neg_neg x, WeightedGraph.signedPow_neg, neg_lt_zero]
        exact signedPow_pos_of_pos (neg_pos.mpr hx)
      exact hx_neg.trans_le (by rw [WeightedGraph.signedPow_of_nonneg hβ hy]; positivity)
    · have hpow (z : ℝ) (hz : z < 0) : WeightedGraph.signedPow (p - 1) z = -((-z) ^ (p - 1)) := by
        conv_lhs => rw [← neg_neg z]
        rw [WeightedGraph.signedPow_neg, WeightedGraph.signedPow_of_nonneg hβ (neg_pos.mpr hz).le]
      rw [hpow x hx, hpow y hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg hxy) hβ

private lemma signedPow_mono {p : ℝ} (hp : 1 < p) :
    Monotone (WeightedGraph.signedPow (p - 1)) := (signedPow_strictMono hp).monotone

private lemma comparison_edge_nonneg {p w gx gy fx fy : ℝ} (hp : 1 < p) (hw : 0 ≤ w) :
    0 ≤ (max (gx - fx) 0 - max (gy - fy) 0) * w *
      (WeightedGraph.signedPow (p - 1) (w * (gx - gy)) -
        WeightedGraph.signedPow (p - 1) (w * (fx - fy))) := by
  rcases le_or_gt (gx - fx) 0 with hax | hax <;> rcases le_or_gt (gy - fy) 0 with hay | hay
  · simp [max_eq_right hax, max_eq_right hay]
  · have hs := signedPow_mono hp (mul_le_mul_of_nonneg_left (show gx - gy ≤ fx - fy by linarith) hw)
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [max_eq_right hax, le_max_right (gy - fy) 0]) hw) (sub_nonpos.mpr hs)
  · have hs := signedPow_mono hp (mul_le_mul_of_nonneg_left (show fx - fy ≤ gx - gy by linarith) hw)
    exact mul_nonneg (mul_nonneg
      (by linarith [max_eq_right hay, le_max_right (gx - fx) 0]) hw) (sub_nonneg.mpr hs)
  · rw [max_eq_left hax.le, max_eq_left hay.le,
      show (gx - fx) - (gy - fy) = (gx - gy) - (fx - fy) by ring]
    rcases le_total (fx - fy) (gx - gy) with hle | hle
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hw)
        (sub_nonneg.mpr (signedPow_mono hp (mul_le_mul_of_nonneg_left hle hw)))
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw)
        (sub_nonpos.mpr (signedPow_mono hp (mul_le_mul_of_nonneg_left hle hw)))

/-- **Discrete $p$-Laplacian Comparison Principle** (`\label{maximum_principle}`, Park 2011): if
`p > 1`, `ω` is a positive symmetric edge weight, `g ≤ f` on `B`, and `Δ_p^{tot} g < Δ_p^{tot} f`
on `InternalNode B`, then `g ≤ f` on `InternalNode B`. -/
theorem pLaplacianTotal_comparison [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 1 < p)
    {f g : V → ℝ} (hb : ∀ b ∈ B, g b ≤ f b)
    (hlt : ∀ u : InternalNode B, pLaplacianTotal G ω p g u.1 < pLaplacianTotal G ω p f u.1) :
    ∀ u : InternalNode B, g u.1 ≤ f u.1 := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨u₀, hu₀⟩ := hnot
  let φ : V → ℝ := fun v ↦ max (g v - f v) 0
  have hsum_neg :
      (∑ v : V, φ v * (pLaplacianTotal G ω p g v - pLaplacianTotal G ω p f v)) < 0 := by
    have hterm : ∀ v : V, φ v * (pLaplacianTotal G ω p g v - pLaplacianTotal G ω p f v) ≤ 0 :=
      fun v ↦ by
        by_cases hv : v ∈ B
        · simp [φ, max_eq_right (sub_nonpos.mpr (hb v hv))]
        · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr (hlt ⟨v, hv⟩).le)
    have hφ_u0 : 0 < φ u₀.1 := lt_max_of_lt_left (sub_pos.mpr hu₀)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀.1)]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hφ_u0 (sub_neg.mpr (hlt u₀)))
      (Finset.sum_nonpos fun v _ ↦ hterm v)
  have hsum_nonneg :
      0 ≤ ∑ v : V, φ v * (pLaplacianTotal G ω p g v - pLaplacianTotal G ω p f v) := by
    have hsplit : (∑ v : V, φ v * (pLaplacianTotal G ω p g v - pLaplacianTotal G ω p f v)) =
        (∑ v : V, φ v * pLaplacianTotal G ω p g v) -
          ∑ v : V, φ v * pLaplacianTotal G ω p f v := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, sum_mul_pLaplacianTotal_eq G hω.symm p φ g,
      sum_mul_pLaplacianTotal_eq G hω.symm p φ f, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun y _ ↦ ?_; by_cases hadj : G.Adj x y
    · simp only [hadj, ite_true]
      rw [show (φ x - φ y) * ω x y * WeightedGraph.signedPow (p - 1) (ω x y * (g x - g y)) -
          (φ x - φ y) * ω x y * WeightedGraph.signedPow (p - 1) (ω x y * (f x - f y)) =
        (φ x - φ y) * ω x y * (WeightedGraph.signedPow (p - 1) (ω x y * (g x - g y)) -
          WeightedGraph.signedPow (p - 1) (ω x y * (f x - f y))) by ring]
      exact comparison_edge_nonneg hp (hω.nonneg hadj)
    · simp [hadj]
  linarith

/-- Dirichlet internal-node version of the discrete $p$-Laplacian comparison principle. -/
theorem pLaplacian_comparison [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 1 < p)
    {f g : InternalNode B → ℝ}
    (hlt : ∀ u : InternalNode B, pLaplacian G B ω p g u < pLaplacian G B ω p f u) :
    ∀ u : InternalNode B, g u ≤ f u := fun u ↦ by
  simpa only [extendZero_apply_coe] using
    pLaplacianTotal_comparison G B hω hp (f := extendZero B f) (g := extendZero B g)
      (fun b hb ↦ by simp [hb])
      (fun v ↦ by simpa only [← pLaplacian_eq_pLaplacianTotal] using hlt v) u

end ComparisonPrinciple

/-! ### 2. Characterization of the First $p$-Laplacian Eigenpair -/

section FirstEigenpair
variable {V : Type*}

private lemma picone_eq_iff {p a b fx fy : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfx : 0 < fx) (hfy : 0 < fy) :
    (a ^ p / fx ^ (p - 1) - b ^ p / fy ^ (p - 1)) *
        WeightedGraph.signedPow (p - 1) (fx - fy) = |a - b| ^ p ↔ a / fx = b / fy := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro heq; wlog hfyx : fy ≤ fx generalizing a b fx fy
    · have heq' : (b ^ p / fy ^ (p - 1) - a ^ p / fx ^ (p - 1)) *
          WeightedGraph.signedPow (p - 1) (fy - fx) = |b - a| ^ p := by
        rw [show fy - fx = -(fx - fy) by ring, WeightedGraph.signedPow_neg, abs_sub_comm]
        linarith [heq]
      exact (this hb ha hfy hfx heq' (not_le.mp hfyx).le).symm
    rcases eq_or_lt_of_le hfyx with rfl | hlt
    · simp only [sub_self, WeightedGraph.signedPow_zero, mul_zero] at heq
      have hab0 : |a - b| = 0 := by
        by_contra hne; linarith [Real.rpow_pos_of_pos (abs_pos.mpr (abs_ne_zero.mp hne)) p]
      rw [sub_eq_zero.mp (abs_eq_zero.mp hab0)]
    have hdiff : 0 < fx - fy := sub_pos.mpr hlt
    rw [WeightedGraph.signedPow_of_nonneg hp1 hdiff.le] at heq
    have hba : b ≤ a := by
      by_contra hlt_ab; push Not at hlt_ab
      have hdiv : a ^ p / fx ^ (p - 1) < b ^ p / fy ^ (p - 1) :=
        (div_lt_div_of_pos_right (Real.rpow_lt_rpow ha hlt_ab hp0)
          (Real.rpow_pos_of_pos hfx _)).trans_le (div_le_div_of_nonneg_left
            (Real.rpow_nonneg hb _) (Real.rpow_pos_of_pos hfy _)
            (Real.rpow_lt_rpow hfy.le hlt hp1).le)
      linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hdiv) (Real.rpow_pos_of_pos hdiff (p - 1)),
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hlt_ab.ne)) p]
    have hsum_w : (fx - fy) / fx + fy / fx = 1 := by field_simp [hfx.ne']; ring
    let t₁ : ℝ := (a - b) / (fx - fy); let t₂ : ℝ := b / fy
    have hcomb : ((fx - fy) / fx) * t₁ + (fy / fx) * t₂ = a / fx := by
      dsimp [t₁, t₂]; field_simp [hfx.ne', hfy.ne', hdiff.ne']; ring
    have hsplit : ∀ {z : ℝ}, 0 < z → z ^ p = z ^ (p - 1) * z := fun hz ↦ by
      rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
    have hdiff1 : (fx - fy) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hdiff (p - 1)).ne'
    have hfx1 : fx ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hfx (p - 1)).ne'
    have hconv_eq : ((fx - fy) / fx * t₁ + fy / fx * t₂) ^ p =
        (fx - fy) / fx * t₁ ^ p + fy / fx * t₂ ^ p := by
      rw [hcomb, Real.div_rpow ha hfx.le, Real.div_rpow (sub_nonneg.mpr hba) hdiff.le,
        Real.div_rpow hb hfy.le]
      have hmid : a ^ p / fx ^ (p - 1) =
          (a - b) ^ p / (fx - fy) ^ (p - 1) + b ^ p / fy ^ (p - 1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at heq
        have heq' := congrArg (· / (fx - fy) ^ (p - 1)) heq
        rw [mul_div_cancel_right₀ _ hdiff1] at heq'; linarith
      calc a ^ p / fx ^ p
          = (a ^ p / fx ^ (p - 1)) * (fx ^ (p - 1) / fx ^ p) := by
              field_simp [(Real.rpow_pos_of_pos hfx p).ne', hfx1]
        _ = ((a - b) ^ p / (fx - fy) ^ (p - 1) + b ^ p / fy ^ (p - 1)) *
              (fx ^ (p - 1) / fx ^ p) := congrArg (· * (fx ^ (p - 1) / fx ^ p)) hmid
        _ = (fx - fy) / fx * ((a - b) ^ p / (fx - fy) ^ p) + fy / fx * (b ^ p / fy ^ p) := by
            rw [hsplit hfx, hsplit hdiff, hsplit hfy]
            field_simp [hfx.ne', hfy.ne', hdiff.ne', hfx1,
              (Real.rpow_pos_of_pos hfy (p - 1)).ne', hdiff1]
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hstrict := (strictConvexOn_rpow hp).2 (div_nonneg (sub_nonneg.mpr hba) hdiff.le)
        (div_nonneg hb hfy.le) hne (div_pos hdiff hfx) (div_pos hfy hfx) hsum_w
      simp only [smul_eq_mul] at hstrict; linarith
    dsimp [t₁, t₂] at ht_eq; field_simp [hfy.ne', hdiff.ne', hfx.ne'] at ht_eq ⊢; linarith
  · intro hratio; have h_ab : a = (b / fy) * fx := by rw [← hratio]; field_simp [hfx.ne']
    have h_abp : a ^ p / fx ^ (p - 1) - b ^ p / fy ^ (p - 1) = (b / fy) ^ p * (fx - fy) := by
      rw [h_ab, Real.mul_rpow (div_nonneg hb hfy.le) hfx.le, Real.div_rpow hb hfy.le,
        show fx ^ p = fx ^ (p - 1) * fx by rw [← Real.rpow_add_one hfx.ne', sub_add_cancel],
        show fy ^ p = fy ^ (p - 1) * fy by rw [← Real.rpow_add_one hfy.ne', sub_add_cancel]]
      field_simp [(Real.rpow_pos_of_pos hfx _).ne', (Real.rpow_pos_of_pos hfy _).ne', hfy.ne']
    rw [h_abp, mul_assoc, mul_signedPow_sub_one hp0,
      show a - b = (b / fy) * (fx - fy) by rw [h_ab]; field_simp [hfy.ne'],
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (div_nonneg hb hfy.le)]

private lemma pos_of_nonneg_isPLaplacianEigenpair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) {lam : ℝ}
    {f : InternalNode B → ℝ} (hf_eig : IsPLaplacianEigenpair G B ω p lam f)
    (hf_nn : ∀ u : InternalNode B, 0 ≤ f u) : ∀ u : InternalNode B, 0 < f u := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hprop : ∀ u : InternalNode B, f u = 0 → ∀ v : InternalNode B,
      (G.induce Bᶜ).Adj u v → f v = 0 := fun u hu v huv ↦ by
    have hlap0 : pLaplacian G B ω p f u = 0 := by
      rw [hf_eig.eq u, hu, WeightedGraph.signedPow_zero, mul_zero]
    rw [pLaplacian_def] at hlap0
    have hnonpos : ∀ w : V, (if G.Adj u.1 w then ω u.1 w * WeightedGraph.signedPow (p - 1)
        (ω u.1 w * (extendZero B f u.1 - extendZero B f w)) else 0) ≤ 0 := fun w ↦ by
      split_ifs with hadj
      · have hfw : 0 ≤ extendZero B f w := by
          by_cases hw : w ∈ B <;> [rw [extendZero_apply_mem f hw];
            exact (extendZero_apply_notMem f hw) ▸ hf_nn ⟨w, hw⟩]
        have harg : ω u.1 w * (extendZero B f u.1 - extendZero B f w) ≤ 0 := by
          rw [extendZero_apply_coe f u, hu, zero_sub, mul_neg]
          exact neg_nonpos.mpr (mul_nonneg (hω.nonneg hadj) hfw)
        exact mul_nonpos_of_nonneg_of_nonpos (hω.nonneg hadj)
          (by simpa using signedPow_mono hp harg)
      · exact le_rfl
    have hneg_sum : (∑ w : V, -(if G.Adj u.1 w then ω u.1 w * WeightedGraph.signedPow (p - 1)
        (ω u.1 w * (extendZero B f u.1 - extendZero B f w)) else 0)) = 0 := by
      rw [Finset.sum_neg_distrib, hlap0, neg_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ neg_nonneg.mpr (hnonpos w)).mp
      hneg_sum v.1 (Finset.mem_univ v.1)
    have hadj_uv : G.Adj u.1 v.1 := huv
    simp only [hadj_uv, ite_true, extendZero_apply_coe, hu, zero_sub, mul_neg,
      WeightedGraph.signedPow_neg, mul_neg, neg_eq_zero, mul_eq_zero,
      WeightedGraph.signedPow_of_nonneg hp1 (mul_nonneg (hω.nonneg hadj_uv) (hf_nn v))] at hterm
    have hpow := hterm.resolve_left (hω.pos hadj_uv).ne'
    rw [Real.rpow_eq_zero (mul_nonneg (hω.nonneg hadj_uv) (hf_nn v)) hp1.ne', mul_eq_zero] at hpow
    exact hpow.resolve_left (hω.pos hadj_uv).ne'
  by_contra hnot; push Not at hnot; obtain ⟨u₀, hu₀⟩ := hnot
  apply hf_eig.ne_zero; ext u; obtain ⟨w⟩ := hconn.reachable u₀ u
  have hwalk : ∀ {a b : InternalNode B}, (G.induce Bᶜ).Walk a b → f a = 0 → f b = 0 := fun w' ↦ by
    induction w' with | nil => exact id | cons hadj _ ih => exact fun ha ↦ ih (hprop _ ha _ hadj)
  exact hwalk w (le_antisymm hu₀ (hf_nn u₀))

private lemma picone_edge_le {B : Set V} {ω : V → V → ℝ} {p : ℝ} (hp : 1 < p)
    {u₁ f₂ : InternalNode B → ℝ} (hu₁ : ∀ u, 0 ≤ u₁ u) (hf₂ : ∀ u, 0 < f₂ u)
    {x y : V} (hω_pos : 0 < ω x y) :
    let h : InternalNode B → ℝ := fun u ↦ (u₁ u) ^ p / (f₂ u) ^ (p - 1)
    (extendZero B h x - extendZero B h y) * ω x y *
        WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f₂ x - extendZero B f₂ y)) ≤
      |ω x y * (extendZero B u₁ x - extendZero B u₁ y)| ^ p ∧
      ((extendZero B h x - extendZero B h y) * ω x y *
          WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f₂ x - extendZero B f₂ y)) =
        |ω x y * (extendZero B u₁ x - extendZero B u₁ y)| ^ p ↔
        ∀ (hx : x ∉ B) (hy : y ∉ B), u₁ ⟨x, hx⟩ / f₂ ⟨x, hx⟩ = u₁ ⟨y, hy⟩ / f₂ ⟨y, hy⟩) := by
  intro h; have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hω_pow : ω x y * WeightedGraph.signedPow (p - 1)
      (ω x y * (extendZero B f₂ x - extendZero B f₂ y)) =
      ω x y ^ p * WeightedGraph.signedPow (p - 1) (extendZero B f₂ x - extendZero B f₂ y) := by
    rw [signedPow_mul, ← mul_assoc, mul_signedPow_sub_one hp0, abs_of_pos hω_pos]
  have hR_eq : |ω x y * (extendZero B u₁ x - extendZero B u₁ y)| ^ p =
      ω x y ^ p * |extendZero B u₁ x - extendZero B u₁ y| ^ p := by
    rw [abs_mul, abs_of_pos hω_pos, Real.mul_rpow hω_pos.le (abs_nonneg _)]
  rw [mul_assoc, hω_pow, ← mul_assoc, mul_comm (extendZero B h x - extendZero B h y), mul_assoc,
    hR_eq]
  have hωp : 0 < ω x y ^ p := Real.rpow_pos_of_pos hω_pos p
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · simp only [extendZero_apply_mem _ hx, extendZero_apply_mem _ hy, sub_self,
      WeightedGraph.signedPow_zero, mul_zero, abs_zero, Real.zero_rpow hp0.ne']
    exact ⟨le_rfl, ⟨fun _ hnx ↦ absurd hx hnx, fun _ ↦ trivial⟩⟩
  · suffices (extendZero B h x - extendZero B h y) * WeightedGraph.signedPow (p - 1)
        (extendZero B f₂ x - extendZero B f₂ y) = |extendZero B u₁ x - extendZero B u₁ y| ^ p by
      rw [this]; exact ⟨le_rfl, ⟨fun _ hnx ↦ absurd hx hnx, fun _ ↦ rfl⟩⟩
    simp only [extendZero_apply_mem _ hx, extendZero_apply_notMem _ hy, zero_sub,
      WeightedGraph.signedPow_neg, mul_neg, abs_neg]; dsimp [h]
    rw [neg_mul, neg_neg, WeightedGraph.signedPow_of_nonneg hp1 (hf₂ ⟨y, hy⟩).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hf₂ ⟨y, hy⟩) _).ne', abs_of_nonneg (hu₁ ⟨y, hy⟩)]
  · suffices (extendZero B h x - extendZero B h y) * WeightedGraph.signedPow (p - 1)
        (extendZero B f₂ x - extendZero B f₂ y) = |extendZero B u₁ x - extendZero B u₁ y| ^ p by
      rw [this]; exact ⟨le_rfl, ⟨fun _ _ hny ↦ absurd hy hny, fun _ ↦ rfl⟩⟩
    simp only [extendZero_apply_notMem _ hx, extendZero_apply_mem _ hy, sub_zero]; dsimp [h]
    rw [WeightedGraph.signedPow_of_nonneg hp1 (hf₂ ⟨x, hx⟩).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hf₂ ⟨x, hx⟩) _).ne', abs_of_nonneg (hu₁ ⟨x, hx⟩)]
  · simp only [extendZero_apply_notMem _ hx, extendZero_apply_notMem _ hy]; dsimp [h]
    have hpic := WeightedGraph.picone_inequality hp (u₁ ⟨x, hx⟩) (u₁ ⟨y, hy⟩)
      (f₂ ⟨x, hx⟩) (f₂ ⟨y, hy⟩) (hf₂ ⟨x, hx⟩) (hf₂ ⟨y, hy⟩)
    rw [abs_of_nonneg (hu₁ ⟨x, hx⟩), abs_of_nonneg (hu₁ ⟨y, hy⟩)] at hpic
    refine ⟨mul_le_mul_of_nonneg_left hpic hωp.le, ?_⟩
    rw [mul_left_cancel_iff_of_pos hωp, picone_eq_iff hp (hu₁ ⟨x, hx⟩) (hu₁ ⟨y, hy⟩)
      (hf₂ ⟨x, hx⟩) (hf₂ ⟨y, hy⟩)]
    exact ⟨fun heq _ _ ↦ heq, fun H ↦ H hx hy⟩

private lemma picone_pairing_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : G.IsPosEdgeWeight ω) {p : ℝ} (hp : 1 < p) {u₁ f₂ : InternalNode B → ℝ}
    (hu₁ : ∀ u : InternalNode B, 0 ≤ u₁ u) (hf₂ : ∀ u : InternalNode B, 0 < f₂ u) :
    let h : InternalNode B → ℝ := fun u ↦ (u₁ u) ^ p / (f₂ u) ^ (p - 1)
    h ⬝ᵥ pLaplacian G B ω p f₂ ≤ gradLpNormPow G B ω p u₁ ∧
      (h ⬝ᵥ pLaplacian G B ω p f₂ = gradLpNormPow G B ω p u₁ ↔
        ∀ x y : InternalNode B, G.Adj x.1 y.1 → u₁ x / f₂ x = u₁ y / f₂ y) := by
  intro h
  rw [dotProduct_pLaplacian_eq_sum G B hω.symm p h f₂,
    gradLpNormPow_eq_half_sum_adj G B hω.symm p u₁]
  let L (x y : V) : ℝ := if G.Adj x y then (extendZero B h x - extendZero B h y) * ω x y *
    WeightedGraph.signedPow (p - 1) (ω x y * (extendZero B f₂ x - extendZero B f₂ y)) else 0
  let R (x y : V) : ℝ :=
    if G.Adj x y then |ω x y * (extendZero B u₁ x - extendZero B u₁ y)| ^ p else 0
  have hterm : ∀ x y : V, L x y ≤ R x y := fun x y ↦ by
    by_cases hadj : G.Adj x y
    · simp only [L, R, hadj, ite_true]; exact (picone_edge_le hp hu₁ hf₂ (hω.pos hadj)).1
    · simp only [L, R, hadj, ite_false, le_rfl]
  refine ⟨mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y) (by norm_num),
    ⟨fun heq ↦ ?_, fun hratio ↦ ?_⟩⟩
  · have hrow := (Finset.sum_eq_sum_iff_of_le fun x _ ↦
      Finset.sum_le_sum fun y _ ↦ hterm x y).mp (by linarith)
    intro x y hadj
    have hcol := (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hterm x.1 y).mp
      (hrow x.1 (Finset.mem_univ _)) y.1 (Finset.mem_univ _)
    simp only [L, R, hadj, ite_true] at hcol
    exact (picone_edge_le hp hu₁ hf₂ (hω.pos hadj)).2.mp hcol x.2 y.2
  · congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · simp only [hadj, ite_true]
      exact (picone_edge_le hp hu₁ hf₂ (hω.pos hadj)).2.mpr fun hx hy ↦ hratio ⟨x, hx⟩ ⟨y, hy⟩ hadj
    · simp only [hadj, ite_false]

private lemma picone_dot_of_pos_eigenpair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) [Fintype (InternalNode B)] {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {p lam₁ lam₂ : ℝ} (hp : 1 < p) {f₁ f₂ : InternalNode B → ℝ}
    (hf₁ : IsPLaplacianEigenpair G B ω p lam₁ f₁) (hf₁_pos : ∀ u, 0 < f₁ u)
    (hf₂ : IsPLaplacianEigenpair G B ω p lam₂ f₂) (hf₂_pos : ∀ u, 0 < f₂ u) :
    (fun u ↦ f₁ u ^ p / f₂ u ^ (p - 1)) ⬝ᵥ pLaplacian G B ω p f₂ =
      lam₂ * nodeLpNormPow B p f₁ ∧ gradLpNormPow G B ω p f₁ = lam₁ * nodeLpNormPow B p f₁ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, ?_⟩
  · rw [dotProduct, nodeLpNormPow_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hf₂.eq u, WeightedGraph.signedPow_of_nonneg (sub_pos.mpr hp) (hf₂_pos u).le,
      abs_of_pos (hf₁_pos u)]
    field_simp [(Real.rpow_pos_of_pos (hf₂_pos u) _).ne']
  · rw [← dotProduct_pLaplacian_eq_gradLpNormPow G B hω hp0 f₁, dotProduct,
      nodeLpNormPow_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hf₁.eq u, ← mul_assoc, mul_comm (f₁ u) lam₁, mul_assoc, mul_signedPow_sub_one hp0]

private lemma pos_eigenpair_of_global_min [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) {f : InternalNode B → ℝ}
    (hf_ne : f ≠ 0) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_min : ∀ g : InternalNode B → ℝ, g ≠ 0 → pRayleigh G B ω p f ≤ pRayleigh G B ω p g) :
    IsPLaplacianEigenpair G B ω p (pRayleigh G B ω p f) f ∧ ∀ u, 0 < f u := by
  classical
  have hlocal : IsLocalMin (pRayleigh G B ω p) f :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hf_ne) fun g hg ↦ hf_min g hg
  have hfderiv0 : HasFDerivAt (pRayleigh G B ω p) 0 f :=
    (hlocal.hasFDerivAt_eq_zero (hasFDerivAt_pRayleigh G B hω.symm hp hf_ne)) ▸
      (hasFDerivAt_pRayleigh G B hω.symm hp hf_ne)
  have heig := (pRayleigh_critical_iff_isPLaplacianEigenpair G B hω.symm hp hf_ne).mp hfderiv0
  exact ⟨heig, pos_of_nonneg_isPLaplacianEigenpair G B hω hconn hp heig hf_nn⟩

/-- Existence of a unit-$\ell^p$ first $p$-Laplacian eigenpair `(lam₁, f₁)` minimizing
`pRayleigh G B ω p` over nonzero internal-node functions, with `0 < f₁ u` for every
`u : InternalNode B`. -/
theorem exists_first_pLaplacianEigenpair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) :
    ∃ (lam₁ : ℝ) (f₁ : InternalNode B → ℝ),
      IsPLaplacianEigenpair G B ω p lam₁ f₁ ∧ (∀ u : InternalNode B, 0 < f₁ u) ∧
      nodeLpNormPow B p f₁ = 1 ∧
      (∀ g : InternalNode B → ℝ, g ≠ 0 → lam₁ ≤ pRayleigh G B ω p g) ∧
      pRayleigh G B ω p f₁ = lam₁ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  let S : Set (InternalNode B → ℝ) := {f | nodeLpNormPow B p f = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀⟩ := hconn.nonempty
    refine ⟨Pi.single u₀ 1, ?_⟩
    rw [Set.mem_ofPred_eq, nodeLpNormPow_eq_sum, Finset.sum_eq_single u₀]
    · simp
    · intro u _ hu; simp [hu, Real.zero_rpow hp0.ne']
    · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
  have hS_sub : S ⊆ Metric.closedBall (0 : InternalNode B → ℝ) 1 := fun f hf ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro u; rw [Real.norm_eq_abs]; by_contra hgt; push Not at hgt
    have hpow : 1 < |f u| ^ p := by
      have h1 : (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
      rw [h1]; exact Real.rpow_lt_rpow zero_le_one hgt hp0
    have hle : |f u| ^ p ≤ nodeLpNormPow B p f := by
      rw [nodeLpNormPow_eq_sum]
      exact Finset.single_le_sum (fun v _ ↦ Real.rpow_nonneg (abs_nonneg (f v)) p)
        (Finset.mem_univ u)
    rw [Set.mem_ofPred_eq] at hf; linarith
  have hS_compact : IsCompact S := (isCompact_closedBall _ 1).of_isClosed_subset
    (isClosed_singleton.preimage (continuous_iff_continuousAt.mpr fun f ↦
      (hasFDerivAt_nodeLpNormPow B hp f).continuousAt)) hS_sub
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := hS_compact.exists_isMinOn hS_ne
    (continuous_iff_continuousAt.mpr fun f ↦
      (hasFDerivAt_gradLpNormPow G B hω.symm hp f).continuousAt).continuousOn
  let f₁ : InternalNode B → ℝ := fun u ↦ |f₀ u|
  have hf₁_mem : f₁ ∈ S := by rw [Set.mem_ofPred_eq, nodeLpNormPow_abs]; exact hf₀_mem
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by
    rw [Set.mem_ofPred_eq, h0, nodeLpNormPow_zero B hp0.ne'] at hf₁_mem; norm_num at hf₁_mem
  have hf₁_min_all : ∀ g : InternalNode B → ℝ, g ≠ 0 →
      pRayleigh G B ω p f₁ ≤ pRayleigh G B ω p g := fun g hg ↦ by
    have hgn : 0 < nodeLpNormPow B p g := (nodeLpNormPow_pos_iff hp0).mpr hg
    let c : ℝ := (nodeLpNormPow B p g) ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hgn _
    have hcg_mem : c • g ∈ S := by
      rw [Set.mem_ofPred_eq, nodeLpNormPow_smul, abs_of_pos hc_pos]; dsimp [c]
      rw [← Real.rpow_mul hgn.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one, inv_mul_cancel₀ hgn.ne']
    rw [← pRayleigh_smul G B ω p hc_pos.ne' g, pRayleigh_def, pRayleigh_def,
      show nodeLpNormPow B p f₁ = 1 from hf₁_mem,
      show nodeLpNormPow B p (c • g) = 1 from hcg_mem, div_one, div_one]
    exact (gradLpNormPow_abs_le G B hω hp0.le f₀).trans (hf₀_min hcg_mem)
  obtain ⟨hf₁_eig, hf₁_pos⟩ := pos_eigenpair_of_global_min G B hω hconn hp hf₁_ne
    (fun u ↦ abs_nonneg (f₀ u)) hf₁_min_all
  exact ⟨pRayleigh G B ω p f₁, f₁, hf₁_eig, hf₁_pos, hf₁_mem, hf₁_min_all, rfl⟩

/-- Uniqueness of strictly positive $p$-Laplacian eigenpairs: if `(lam₁, f₁)` and `(lam₂, f₂)`
are both strictly positive eigenpairs on `InternalNode B`, then `lam₂ = lam₁` and `f₂ = c • f₁` for
some `c > 0`. -/
theorem eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) {lam₁ lam₂ : ℝ}
    {f₁ f₂ : InternalNode B → ℝ} (hf₁ : IsPLaplacianEigenpair G B ω p lam₁ f₁)
    (hf₁_pos : ∀ u : InternalNode B, 0 < f₁ u) (hf₂ : IsPLaplacianEigenpair G B ω p lam₂ f₂)
    (hf₂_pos : ∀ u : InternalNode B, 0 < f₂ u) :
    lam₂ = lam₁ ∧ ∃ c : ℝ, 0 < c ∧ f₂ = c • f₁ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hdot12, hgrad1⟩ := picone_dot_of_pos_eigenpair G B hω.symm hp hf₁ hf₁_pos hf₂ hf₂_pos
  obtain ⟨hdot21, hgrad2⟩ := picone_dot_of_pos_eigenpair G B hω.symm hp hf₂ hf₂_pos hf₁ hf₁_pos
  have hle12 : lam₂ ≤ lam₁ := by
    have hpic := (picone_pairing_le G B hω hp (fun u ↦ (hf₁_pos u).le) hf₂_pos).1
    rw [hdot12, hgrad1] at hpic
    exact le_of_mul_le_mul_right hpic ((nodeLpNormPow_pos_iff hp0).mpr hf₁.ne_zero)
  have hle21 : lam₁ ≤ lam₂ := by
    have hpic := (picone_pairing_le G B hω hp (fun u ↦ (hf₂_pos u).le) hf₁_pos).1
    rw [hdot21, hgrad2] at hpic
    exact le_of_mul_le_mul_right hpic ((nodeLpNormPow_pos_iff hp0).mpr hf₂.ne_zero)
  have hlam : lam₂ = lam₁ := le_antisymm hle12 hle21
  have hratio_edge := (picone_pairing_le G B hω hp (fun u ↦ (hf₁_pos u).le) hf₂_pos).2.mp
    (by rw [hdot12, hgrad1, hlam])
  obtain ⟨u₀⟩ := hconn.nonempty; refine ⟨hlam, f₂ u₀ / f₁ u₀, div_pos (hf₂_pos u₀) (hf₁_pos u₀), ?_⟩
  ext u; obtain ⟨w⟩ := hconn.reachable u₀ u
  have hwalk : ∀ {a b : InternalNode B}, (G.induce Bᶜ).Walk a b → f₁ a / f₂ a = f₁ b / f₂ b :=
    fun w' ↦ by
      induction w' with | nil => rfl | cons hadj _ ih => exact (hratio_edge _ _ hadj).trans ih
  have hratio := hwalk w; rw [Pi.smul_apply, smul_eq_mul]
  field_simp [(hf₁_pos u₀).ne', (hf₂_pos u₀).ne', (hf₁_pos u).ne', (hf₂_pos u).ne'] at hratio ⊢
  linarith

/-- Simplicity of the first $p$-Laplacian eigenvalue: if `(lam₁, f₁)` is a positive eigenpair and
`(lam₁, f)` is any eigenpair with the same eigenvalue `lam₁`, then `f = c • f₁` for some `c ≠ 0`. -/
theorem exists_ne_zero_smul_of_isPLaplacianEigenpair_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) {lam₁ : ℝ}
    {f₁ f : InternalNode B → ℝ} (hf₁ : IsPLaplacianEigenpair G B ω p lam₁ f₁)
    (hf₁_pos : ∀ u : InternalNode B, 0 < f₁ u) (hf : IsPLaplacianEigenpair G B ω p lam₁ f) :
    ∃ c : ℝ, c ≠ 0 ∧ f = c • f₁ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨lam_m, fm, hfm_eig, hfm_pos, _, hfm_min, _⟩ :=
    exists_first_pLaplacianEigenpair G B hω hconn hp
  obtain ⟨hlam_eq, _⟩ :=
    eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω hconn hp hfm_eig hfm_pos hf₁ hf₁_pos
  let fabs : InternalNode B → ℝ := fun u ↦ |f u|
  have hf_ray : pRayleigh G B ω p f = lam₁ := hf.pRayleigh_eq hω.symm hp0
  have hfabs_ne : fabs ≠ 0 := fun h0 ↦ hf.ne_zero (by ext u; exact abs_eq_zero.mp (congrFun h0 u))
  have hray_fabs : pRayleigh G B ω p fabs = lam₁ := le_antisymm
    ((pRayleigh_abs_le G B hω hp0.le f).trans_eq hf_ray) (hlam_eq ▸ hfm_min fabs hfabs_ne)
  obtain ⟨hfabs_eig', hfabs_pos⟩ := pos_eigenpair_of_global_min G B hω hconn hp hfabs_ne
    (fun u ↦ abs_nonneg (f u)) fun g hg ↦ by linarith [hfm_min g hg, hlam_eq, hray_fabs]
  have hfabs_eig : IsPLaplacianEigenpair G B ω p lam₁ fabs := hray_fabs ▸ hfabs_eig'
  have hgrad_eq : gradLpNormPow G B ω p fabs = gradLpNormPow G B ω p f := by
    have hnorm := ((nodeLpNormPow_pos_iff hp0).mpr hf.ne_zero).ne'
    have h1 := hfabs_eig.pRayleigh_eq hω.symm hp0; rw [pRayleigh_def, nodeLpNormPow_abs] at h1
    have h2 : gradLpNormPow G B ω p f / nodeLpNormPow B p f = lam₁ := by
      rwa [← pRayleigh_def]
    rw [(div_eq_iff hnorm).mp h1, (div_eq_iff hnorm).mp h2]
  have hedge_eq : ∀ e : G.edgeSet, (edgeGradAbs G B ω fabs e) ^ p = (edgeGradAbs G B ω f e) ^ p :=
    fun e ↦ by
      rw [gradLpNormPow_def, gradLpNormPow_def] at hgrad_eq
      exact (Finset.sum_eq_sum_iff_of_le fun e' _ ↦ Real.rpow_le_rpow
        (edgeGradAbs_nonneg G B ω fabs e') (edgeGradAbs_abs_le G B hω f e') hp0.le).mp
        hgrad_eq e (Finset.mem_univ e)
  have hsame_sign : ∀ x y : InternalNode B, (G.induce Bᶜ).Adj x y → (0 < f x ↔ 0 < f y) := by
    intro x y hxy; have hadj : G.Adj x.1 y.1 := hxy
    have hpow_inj : edgeGradAbs G B ω fabs ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩ =
        edgeGradAbs G B ω f ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.rpow_lt_rpow (edgeGradAbs_nonneg G B ω fabs _) hlt hp0).ne
          (hedge_eq ⟨s(x.1, y.1), G.mem_edgeSet.mpr hadj⟩)
      · exact (edgeGradAbs_abs_le G B hω f _).not_gt hgt
    rw [edgeGradAbs_mk_of_pos G B hω fabs hadj, edgeGradAbs_mk_of_pos G B hω f hadj,
      extendZero_apply_coe, extendZero_apply_coe, extendZero_apply_coe,
      extendZero_apply_coe] at hpow_inj
    have hsq := congrArg (· ^ 2) (mul_left_cancel₀ (hω.pos hadj).ne' hpow_inj)
    rw [sq_abs, sq_abs] at hsq
    have hprod_nn : 0 ≤ f x * f y := by
      have h1 : (|f x| - |f y|) ^ 2 = (f x) ^ 2 - 2 * |f x * f y| + (f y) ^ 2 := by
        rw [sub_sq, sq_abs, sq_abs, abs_mul]; ring
      have h2 : (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := by ring
      rw [h1, h2] at hsq; have habs_eq : |f x * f y| = f x * f y := by linarith
      rw [← habs_eq]; exact abs_nonneg _
    exact ⟨fun hx ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_right hprod_nn hx)
        (abs_pos.mp (hfabs_pos y)).symm,
      fun hy ↦ lt_of_le_of_ne (nonneg_of_mul_nonneg_left hprod_nn hy)
        (abs_pos.mp (hfabs_pos x)).symm⟩
  obtain ⟨u₀⟩ := hconn.nonempty
  have hsign_all : ∀ u : InternalNode B, 0 < f u ↔ 0 < f u₀ := fun u ↦ by
    obtain ⟨w⟩ := hconn.reachable u₀ u
    have hwalk : ∀ {a b : InternalNode B}, (G.induce Bᶜ).Walk a b → (0 < f a ↔ 0 < f b) :=
      fun w' ↦ by
        induction w' with
        | nil => exact Iff.rfl
        | cons hadj _ ih => exact (hsame_sign _ _ hadj).trans ih
    exact (hwalk w).symm
  rcases lt_or_gt_of_ne (abs_pos.mp (hfabs_pos u₀)) with hu0_neg | hu0_pos
  · have hneg_pos : ∀ u : InternalNode B, 0 < (-f) u := fun u ↦ by
      rw [Pi.neg_apply, neg_pos]; by_contra hle; push Not at hle
      exact hu0_neg.not_gt ((hsign_all u).mp (lt_of_le_of_ne hle (abs_pos.mp (hfabs_pos u)).symm))
    obtain ⟨_, c, hc_pos, hceq⟩ := eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω
      hconn hp hf₁ hf₁_pos hf.neg hneg_pos
    exact ⟨-c, neg_ne_zero.mpr hc_pos.ne', by rw [neg_smul, ← hceq, neg_neg]⟩
  · obtain ⟨_, c, hc_pos, hceq⟩ := eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω
      hconn hp hf₁ hf₁_pos hf fun u ↦ (hsign_all u).mpr hu0_pos
    exact ⟨c, hc_pos.ne', hceq⟩

/-- **Characterization of the first $p$-Laplacian eigenpair**
(`\label{Thm:Characterization_of_the_first_eigenvalues}`, Hua–Wang): on a Dirichlet-connected graph
`(G, B)` with positive symmetric edge weights `ω` and `1 < p`, there exists a first $p$-Laplacian
eigenpair `(lam₁, f₁)` minimizing `pRayleigh` on `{f | f ≠ 0}` with `∀ u, 0 < f₁ u`, such that
`lam₁` is simple and `f₁` is the unique positive eigenfunction up to positive scaling. -/
theorem first_pLaplacianEigenpair_characterization [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) :
    ∃ (lam₁ : ℝ) (f₁ : InternalNode B → ℝ),
      IsPLaplacianEigenpair G B ω p lam₁ f₁ ∧ (∀ u : InternalNode B, 0 < f₁ u) ∧
      (∀ g : InternalNode B → ℝ, g ≠ 0 → lam₁ ≤ pRayleigh G B ω p g) ∧
      pRayleigh G B ω p f₁ = lam₁ ∧
      (∀ f : InternalNode B → ℝ, IsPLaplacianEigenpair G B ω p lam₁ f →
        ∃ c : ℝ, c ≠ 0 ∧ f = c • f₁) ∧
      (∀ (lam : ℝ) (f : InternalNode B → ℝ), IsPLaplacianEigenpair G B ω p lam f →
        (∀ u, 0 < f u) → lam = lam₁ ∧ ∃ c : ℝ, 0 < c ∧ f = c • f₁) := by
  obtain ⟨lam₁, f₁, hf₁_eig, hf₁_pos, _, hf₁_min, hf₁_ray⟩ :=
    exists_first_pLaplacianEigenpair G B hω hconn hp
  exact ⟨lam₁, f₁, hf₁_eig, hf₁_pos, hf₁_min, hf₁_ray,
    fun f hf ↦ exists_ne_zero_smul_of_isPLaplacianEigenpair_eq G B hω hconn hp hf₁_eig hf₁_pos hf,
    fun lam f hf hf_pos ↦
      eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω hconn hp hf₁_eig hf₁_pos hf hf_pos⟩

/-- Strict positivity of the first $p$-Laplacian eigenvalue under boundary connectivity. -/
theorem first_pLaplacianEigenvalue_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) (hconn : IsDirichletConnected G B)
    (hbd : HasBoundaryEdge G B) {p : ℝ} (hp : 1 < p) {lam₁ : ℝ} {f₁ : InternalNode B → ℝ}
    (hf₁ : IsPLaplacianEigenpair G B ω p lam₁ f₁) : 0 < lam₁ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← hf₁.pRayleigh_eq hω.symm hp0, pRayleigh_def]
  have hgrad_pos : 0 < gradLpNormPow G B ω p f₁ := by
    rw [lt_iff_le_and_ne, and_iff_right (gradLpNormPow_nonneg G B ω p f₁), ne_comm, ne_eq,
      gradLpNormPow_eq_zero_iff hω hconn hbd hp0]; exact hf₁.ne_zero
  exact div_pos hgrad_pos ((nodeLpNormPow_pos_iff hp0).mpr hf₁.ne_zero)

/-- Canonical first $p$-Laplacian eigenvalue `λ_{[p,p],1}`: the infimum of `pRayleigh G B ω p` over
nonzero internal-node functions. -/
noncomputable def firstPLaplacianEigenvalue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) : ℝ :=
  sInf (pRayleigh G B ω p '' {g : InternalNode B → ℝ | g ≠ 0})

lemma firstPLaplacianEigenvalue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) :
    firstPLaplacianEigenvalue G B ω p =
      sInf (pRayleigh G B ω p '' {g : InternalNode B → ℝ | g ≠ 0}) := by rfl

/-- Canonical positive unit-$\ell^p$ first $p$-Laplacian eigenfunction `f_{[p,p],1}` (`0` outside
the domain hypotheses). -/
noncomputable def firstPLaplacianEigenfunction [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ) (p : ℝ) : InternalNode B → ℝ := by
  classical
  exact if h : G.IsPosEdgeWeight ω ∧ IsDirichletConnected G B ∧ 1 < p then
    (exists_first_pLaplacianEigenpair G B h.1 h.2.1 h.2.2).choose_spec.choose
  else 0

/-- Complete specification of `(firstPLaplacianEigenvalue, firstPLaplacianEigenfunction)`. -/
theorem firstPLaplacianEigenpair_spec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω) (hconn : IsDirichletConnected G B)
    {p : ℝ} (hp : 1 < p) :
    IsPLaplacianEigenpair G B ω p (firstPLaplacianEigenvalue G B ω p)
      (firstPLaplacianEigenfunction G B ω p) ∧
    (∀ u : InternalNode B, 0 < firstPLaplacianEigenfunction G B ω p u) ∧
    nodeLpNormPow B p (firstPLaplacianEigenfunction G B ω p) = 1 ∧
    (∀ g : InternalNode B → ℝ, g ≠ 0 →
      firstPLaplacianEigenvalue G B ω p ≤ pRayleigh G B ω p g) ∧
    pRayleigh G B ω p (firstPLaplacianEigenfunction G B ω p) =
      firstPLaplacianEigenvalue G B ω p := by
  classical
  have hcond : G.IsPosEdgeWeight ω ∧ IsDirichletConnected G B ∧ 1 < p := ⟨hω, hconn, hp⟩
  let lam₁ := (exists_first_pLaplacianEigenpair G B hcond.1 hcond.2.1 hcond.2.2).choose
  have hspec :=
    (exists_first_pLaplacianEigenpair G B hcond.1 hcond.2.1 hcond.2.2).choose_spec.choose_spec
  have hf_eq : firstPLaplacianEigenfunction G B ω p =
      (exists_first_pLaplacianEigenpair G B hcond.1 hcond.2.1 hcond.2.2).choose_spec.choose := by
    dsimp only [firstPLaplacianEigenfunction]; split_ifs; rfl
  obtain ⟨heig, hpos, hnorm, hmin, hray⟩ := hspec
  have hlam_eq : firstPLaplacianEigenvalue G B ω p = lam₁ := by
    rw [firstPLaplacianEigenvalue_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact pRayleigh_nonneg G B ω p g⟩
        ⟨_, heig.ne_zero, hray⟩
    · exact le_csInf ⟨_, _, heig.ne_zero, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hmin g hg)
  rw [hf_eq, hlam_eq]
  exact ⟨heig, hpos, hnorm, hmin, hray⟩

/-- Uniqueness of the positive unit-$\ell^p$ first $p$-Laplacian eigenfunction: any strictly
positive eigenpair `(lam, f)` with `nodeLpNormPow B p f = 1` equals
`(firstPLaplacianEigenvalue G B ω p, firstPLaplacianEigenfunction G B ω p)`. -/
theorem firstPLaplacianEigenfunction_unique_of_pos_norm [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ} (hω : G.IsPosEdgeWeight ω)
    (hconn : IsDirichletConnected G B) {p : ℝ} (hp : 1 < p) {lam : ℝ} {f : InternalNode B → ℝ}
    (hf : IsPLaplacianEigenpair G B ω p lam f) (hf_pos : ∀ u, 0 < f u)
    (hf_norm : nodeLpNormPow B p f = 1) :
    lam = firstPLaplacianEigenvalue G B ω p ∧ f = firstPLaplacianEigenfunction G B ω p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨heig₁, hpos₁, hnorm₁, _, _⟩ := firstPLaplacianEigenpair_spec G B hω hconn hp
  obtain ⟨hlam, c, hc_pos, rfl⟩ :=
    eq_and_exists_pos_smul_of_pos_isPLaplacianEigenpair G B hω hconn hp heig₁ hpos₁ hf hf_pos
  have hc1 : c = 1 := by
    rw [nodeLpNormPow_smul, hnorm₁, mul_one, abs_of_pos hc_pos] at hf_norm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [Real.rpow_lt_rpow hc_pos.le hlt hp0, Real.one_rpow p]
    · linarith [Real.rpow_lt_rpow zero_le_one hgt hp0, Real.one_rpow p]
  exact ⟨hlam, by rw [hc1, one_smul]⟩

end FirstEigenpair

end Papers.arxiv_2405_07056
