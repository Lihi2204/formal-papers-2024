module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v1),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06143.Defs
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paraboloid Lipschitz Bounds and Box Vertex Lower Bound

Formalization of Lemma `le:p-Lipschitz` and Lemma `le:g-lower-bound` from `approximation.tex`
(proofs in `appendix.tex`) of Göß, Burlacu, and Martin (`arXiv:2407.06143v1`), together with the
convex hull and Carathéodory representation of a hyperrectangle by its vertices.

## Main declarations

- `Papers.arxiv_2407_06143.Paraboloid.partialDeriv_abs_le_of_endpoints`: endpoint gradient
  bounds for a paraboloid propagate across the entire box `[a', b']`.
- `Papers.arxiv_2407_06143.Paraboloid.l1LipschitzOn_of_endpoints`: `ℓ¹`-Lipschitz continuity
  with constant `C` on `[a', b']`.
- `Papers.arxiv_2407_06143.Paraboloid.linfLipschitzOn_of_endpoints`: `ℓ∞`-Lipschitz continuity
  with constant `n * C` on `[a', b']`.
- `Papers.arxiv_2407_06143.boxVertices_convexHull_eq_Icc`: `convexHull ℝ (boxVertices a' b')`
  equals `Set.Icc a' b'`.
- `Papers.arxiv_2407_06143.exists_caratheodory_boxVertices`: `(n + 1)`-vertex Carathéodory
  representation of any point in `[a', b']`.
- `Papers.arxiv_2407_06143.min_ge_neg_l1Lipschitz_box` and `min_ge_neg_l1Lipschitz_boxIcc`:
  vertex-nonnegativity lower bound `-(L_g * n / (n + 1)) * ‖b' - a'‖₁` for `ℓ¹`-Lipschitz
  functions on a box, proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open Set
open scoped NNReal

/-! ### Paraboloid Derivative and Lipschitz Bounds (`le:p-Lipschitz`) -/

/-- If the partial derivatives of a paraboloid `p` are bounded in absolute value by `C` at both
endpoints `a'` and `b'`, then `|p.partialDeriv i x| ≤ C` for every `x ∈ Set.Icc a' b'`. -/
theorem Paraboloid.partialDeriv_abs_le_of_endpoints {n : ℕ} (p : Paraboloid n)
    {a' b' : Fin n → ℝ} {C : ℝ}
    (hbound : ∀ i : Fin n, |p.partialDeriv i a'| ≤ C ∧ |p.partialDeriv i b'| ≤ C)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc a' b') (i : Fin n) :
    |p.partialDeriv i x| ≤ C := by
  have ha : a' i ≤ x i := hx.1 i
  have hb : x i ≤ b' i := hx.2 i
  have hba := (abs_le.mp (hbound i).1)
  have hbb := (abs_le.mp (hbound i).2)
  rw [Paraboloid.partialDeriv_def] at hba hbb ⊢
  rcases le_total 0 (p.quad i) with hq | hq
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  · refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith

/-- If `0 ≤ C` and the partial derivatives of a paraboloid `p` are bounded by `C` at `a'` and
`b'`, then `p` is `ℓ¹`-Lipschitz on `Set.Icc a' b'` with constant `C`. -/
theorem Paraboloid.l1LipschitzOn_of_endpoints {n : ℕ} (p : Paraboloid n)
    {a' b' : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i : Fin n, |p.partialDeriv i a'| ≤ C ∧ |p.partialDeriv i b'| ≤ C) :
    l1LipschitzOn (NNReal.mk C hC) p (Set.Icc a' b') := by
  rw [l1LipschitzOn_iff]
  intro x hx y hy
  let m : Fin n → ℝ := fun j ↦ (x j + y j) / 2
  have hm : m ∈ Set.Icc a' b' := by
    dsimp only [m]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · linarith [hx.1 j, hy.1 j]
    · linarith [hx.2 j, hy.2 j]
  rw [Paraboloid.sub_eq_sum_midpoint]
  calc |∑ i : Fin n, (x i - y i) * p.partialDeriv i m|
      ≤ ∑ i : Fin n, |(x i - y i) * p.partialDeriv i m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |x i - y i| * |p.partialDeriv i m| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin n, |x i - y i| * C := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (p.partialDeriv_abs_le_of_endpoints hbound hm i) (abs_nonneg _)
    _ = (NNReal.mk C hC : ℝ) * l1Norm (x - y) := by
        rw [l1Norm_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [NNReal.coe_mk, Pi.sub_apply]
        ring

/-- If `0 ≤ C` and the partial derivatives of a paraboloid `p` are bounded by `C` at `a'` and
`b'`, then `p` is `ℓ∞`-Lipschitz on `Set.Icc a' b'` with constant `n * C`. -/
theorem Paraboloid.linfLipschitzOn_of_endpoints {n : ℕ} (p : Paraboloid n)
    {a' b' : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i : Fin n, |p.partialDeriv i a'| ≤ C ∧ |p.partialDeriv i b'| ≤ C) :
    LipschitzOnWith (NNReal.mk ((n : ℝ) * C) (mul_nonneg (Nat.cast_nonneg n) hC))
      p (Set.Icc a' b') := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hl1 := l1LipschitzOn_iff.mp (p.l1LipschitzOn_of_endpoints hC hbound) x hx y hy
  have hnorm : l1Norm (x - y) ≤ (n : ℝ) * dist x y := by
    rw [l1Norm_def]
    calc ∑ i : Fin n, |(x - y) i|
        ≤ ∑ _i : Fin n, dist x y := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact norm_le_pi_norm (x - y) i
      _ = (n : ℝ) * dist x y := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.dist_eq]
  calc |p x - p y|
      ≤ C * l1Norm (x - y) := hl1
    _ ≤ C * ((n : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hnorm hC
    _ = (NNReal.mk ((n : ℝ) * C) (mul_nonneg (Nat.cast_nonneg n) hC) : ℝ) * dist x y := by
        simp only [NNReal.coe_mk]
        ring

/-! ### Box Convex Hull and Carathéodory Representation -/

private lemma mem_convexHull_boxVertices_of_finset {n : ℕ} (a' b' : Fin n → ℝ)
    (s : Finset (Fin n)) :
    ∀ x : Fin n → ℝ, (∀ i ∈ s, x i ∈ Set.Icc (a' i) (b' i)) →
      (∀ i ∉ s, x i = a' i ∨ x i = b' i) → x ∈ convexHull ℝ (boxVertices a' b') := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx_vert
    refine subset_convexHull ℝ (boxVertices a' b') ?_
    rw [mem_boxVertices_iff]
    exact fun i ↦ hx_vert i (Finset.notMem_empty i)
  | @insert j s hjs ih =>
    intro x hx_icc hx_vert
    have hj_mem : x j ∈ Set.Icc (a' j) (b' j) := hx_icc j (Finset.mem_insert_self j s)
    let x₀ : Fin n → ℝ := Function.update x j (a' j)
    let x₁ : Fin n → ℝ := Function.update x j (b' j)
    have hx₀_hull : x₀ ∈ convexHull ℝ (boxVertices a' b') := by
      refine ih x₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
        simp only [x₀, Function.update_of_ne hij]
        exact hx_icc i (Finset.mem_insert_of_mem hi)
      · by_cases hij : i = j
        · subst hij
          left
          simp only [x₀, Function.update_self]
        · simp only [x₀, Function.update_of_ne hij]
          exact hx_vert i (fun h ↦ hi (Finset.mem_insert.mp h |>.resolve_left hij))
    have hx₁_hull : x₁ ∈ convexHull ℝ (boxVertices a' b') := by
      refine ih x₁ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
        simp only [x₁, Function.update_of_ne hij]
        exact hx_icc i (Finset.mem_insert_of_mem hi)
      · by_cases hij : i = j
        · subst hij
          right
          simp only [x₁, Function.update_self]
        · simp only [x₁, Function.update_of_ne hij]
          exact hx_vert i (fun h ↦ hi (Finset.mem_insert.mp h |>.resolve_left hij))
    rcases eq_or_lt_of_le (hj_mem.1.trans hj_mem.2) with hab_eq | hab_lt
    · have hxeq : x = x₀ := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [x₀, Function.update_self]
          exact le_antisymm (hj_mem.2.trans hab_eq.symm.le) hj_mem.1
        · simp only [x₀, Function.update_of_ne hij]
      exact hxeq ▸ hx₀_hull
    · let t : ℝ := (x j - a' j) / (b' j - a' j)
      have hden : 0 < b' j - a' j := sub_pos.mpr hab_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_mem.1) hden.le
      have ht1 : t ≤ 1 := by
        rw [div_le_one hden]
        exact sub_le_sub_right hj_mem.2 (a' j)
      have hcomb : (1 - t) • x₀ + t • x₁ = x := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp only [x₀, x₁, Function.update_self, t]
          field_simp [hden.ne']
          ring
        · simp only [x₀, x₁, Function.update_of_ne hij]
          ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (boxVertices a' b')) hx₀_hull hx₁_hull
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- For `a' ≤ b'`, the convex hull of the box vertices `boxVertices a' b'` equals
`Set.Icc a' b'`. -/
theorem boxVertices_convexHull_eq_Icc {n : ℕ} {a' b' : Fin n → ℝ} (hab : a' ≤ b') :
    convexHull ℝ (boxVertices a' b') = Set.Icc a' b' := by
  refine Subset.antisymm ?_ ?_
  · exact convexHull_min (boxVertices_subset_Icc hab) (convex_Icc a' b')
  · intro x hx
    exact mem_convexHull_boxVertices_of_finset a' b' Finset.univ x
      (fun i _ ↦ ⟨hx.1 i, hx.2 i⟩) (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- Carathéodory representation: for `a' ≤ b'`, every `x ∈ Set.Icc a' b'` is a convex
combination of `n + 1` vertices in `boxVertices a' b'`. -/
theorem exists_caratheodory_boxVertices {n : ℕ} {a' b' x : Fin n → ℝ} (hab : a' ≤ b')
    (hx : x ∈ Set.Icc a' b') :
    ∃ (v : Fin (n + 1) → Fin n → ℝ) (lam : Fin (n + 1) → ℝ),
      (∀ j, v j ∈ boxVertices a' b') ∧ (∀ j, 0 ≤ lam j) ∧
      ∑ j, lam j = 1 ∧ ∑ j, lam j • v j = x := by
  classical
  have hxhull : x ∈ convexHull ℝ (boxVertices a' b') := by
    rwa [boxVertices_convexHull_eq_Icc hab]
  rw [convexHull_eq_union] at hxhull
  simp only [Set.mem_iUnion, exists_prop] at hxhull
  obtain ⟨t, ht_sub, ht_ind, hx_t⟩ := hxhull
  rw [Finset.mem_convexHull'] at hx_t
  obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := hx_t
  have ht_ne : t.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hw_sum
    exact zero_ne_one hw_sum
  obtain ⟨v₀, hv₀⟩ := ht_ne
  have hcard : Fintype.card t ≤ n + 1 := by
    have h1 := ht_ind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Fin n → ℝ))) ≤
        Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fin_fun ℝ] at h2
    omega
  let k : ℕ := Fintype.card t
  let e : Fin k ≃ t := (Fintype.equivFin t).symm
  let v : Fin (n + 1) → Fin n → ℝ := fun j ↦
    if hj : (j : ℕ) < k then (e ⟨j, hj⟩ : Fin n → ℝ) else v₀
  let lam : Fin (n + 1) → ℝ := fun j ↦
    if hj : (j : ℕ) < k then w (e ⟨j, hj⟩ : Fin n → ℝ) else 0
  refine ⟨v, lam, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [v]
    split_ifs with hj
    · exact ht_sub (e ⟨j, hj⟩).2
    · exact ht_sub hv₀
  · intro j
    dsimp only [lam]
    split_ifs with hj
    · exact hw_nonneg _ (e ⟨j, hj⟩).2
    · exact le_rfl
  · have himg : ∑ j : Fin (n + 1), lam j =
        ∑ j ∈ Finset.univ.image (Fin.castLE hcard), lam j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      have hj_ge : ¬ (j : ℕ) < k := by
        intro hj_lt
        apply hj_not
        refine Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, ?_⟩
        ext
        rfl
      simp [lam, hj_ge]
    rw [himg, Finset.sum_image]
    · have hsimp : ∑ i : Fin k, lam (Fin.castLE hcard i) =
          ∑ i : Fin k, w (e i : Fin n → ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [lam, i.isLt]
      rw [hsimp, Equiv.sum_comp e (fun y : t ↦ w (y : Fin n → ℝ)),
        Finset.sum_coe_sort t w, hw_sum]
    · intro a _ b _ hab_eq
      exact Fin.castLE_inj.mp hab_eq
  · have himg : ∑ j : Fin (n + 1), lam j • v j =
        ∑ j ∈ Finset.univ.image (Fin.castLE hcard), lam j • v j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      have hj_ge : ¬ (j : ℕ) < k := by
        intro hj_lt
        apply hj_not
        refine Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, ?_⟩
        ext
        rfl
      simp [lam, hj_ge]
    rw [himg, Finset.sum_image]
    · have hsimp : ∑ i : Fin k, lam (Fin.castLE hcard i) • v (Fin.castLE hcard i) =
          ∑ i : Fin k, w (e i : Fin n → ℝ) • (e i : Fin n → ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [lam, v, i.isLt]
      rw [hsimp, Equiv.sum_comp e (fun y : t ↦ w (y : Fin n → ℝ) • (y : Fin n → ℝ)),
        Finset.sum_coe_sort t (fun y ↦ w y • y), hw_comb]
    · intro a _ b _ hab_eq
      exact Fin.castLE_inj.mp hab_eq

/-! ### Vertex Lower Bound for `ℓ¹`-Lipschitz Functions (`le:g-lower-bound`) -/

private lemma abs_sum_eq_sum_abs_of_same_sign {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : (∀ j ∈ s, 0 ≤ f j) ∨ (∀ j ∈ s, f j ≤ 0)) :
    |∑ j ∈ s, f j| = ∑ j ∈ s, |f j| := by
  rcases hf with hpos | hneg
  · rw [abs_of_nonneg (Finset.sum_nonneg hpos)]
    exact Finset.sum_congr rfl fun j hj ↦ (abs_of_nonneg (hpos j hj)).symm
  · rw [abs_of_nonpos (Finset.sum_nonpos hneg), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ (abs_of_nonpos (hneg j hj)).symm

/-- Lower bound (`le:g-lower-bound`) for an `ℓ¹`-Lipschitz function `g` on `Set.Icc a' b'`
that is non-negative on all vertices of `[a', b']`. Proves both the pointwise lower bound
across `Set.Icc a' b'` and the existence of an `IsMinOn` witness satisfying the bound. -/
theorem min_ge_neg_l1Lipschitz_box {n : ℕ} {a' b' : Fin n → ℝ} (hab : a' ≤ b')
    {L_g : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : l1LipschitzOn L_g g (Set.Icc a' b'))
    (hv : ∀ v ∈ boxVertices a' b', 0 ≤ g v) :
    (∀ x ∈ Set.Icc a' b',
      -((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (b' - a') ≤ g x) ∧
    (∃ xStar ∈ Set.Icc a' b', IsMinOn g (Set.Icc a' b') xStar ∧
      -((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (b' - a') ≤ g xStar) := by
  have hne : (Set.Icc a' b').Nonempty := ⟨a', Set.left_mem_Icc.mpr hab⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    isCompact_Icc.exists_isMinOn hne hg.continuousOn
  obtain ⟨v, lam, hv_mem, hlam_nonneg, hlam_sum, hlam_comb⟩ :=
    exists_caratheodory_boxVertices hab hxStar_mem
  have hdiff (k : Fin (n + 1)) :
      v k - xStar = ∑ j : Fin (n + 1), lam j • (v k - v j) := by
    calc v k - xStar
        = (∑ j : Fin (n + 1), lam j) • v k - ∑ j : Fin (n + 1), lam j • v j := by
            rw [hlam_sum, one_smul, hlam_comb]
      _ = ∑ j : Fin (n + 1), lam j • v k - ∑ j : Fin (n + 1), lam j • v j := by
            rw [Finset.sum_smul]
      _ = ∑ j : Fin (n + 1), lam j • (v k - v j) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hcoord_abs (k : Fin (n + 1)) (i : Fin n) :
      |(v k - xStar) i| = ∑ j : Fin (n + 1), lam j * |v k i - v j i| := by
    have hsum_eval : (v k - xStar) i = ∑ j : Fin (n + 1), lam j * (v k i - v j i) := by
      rw [hdiff k]
      simp [Finset.sum_apply]
    rw [hsum_eval]
    have hsame : (∀ j ∈ Finset.univ, 0 ≤ lam j * (v k i - v j i)) ∨
        (∀ j ∈ Finset.univ, lam j * (v k i - v j i) ≤ 0) := by
      rcases (mem_boxVertices_iff.mp (hv_mem k)) i with hka | hkb
      · right
        intro j _
        refine mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg j) (sub_nonpos.mpr ?_)
        rcases (mem_boxVertices_iff.mp (hv_mem j)) i with hja | hjb
        · rw [hka, hja]
        · rw [hka, hjb]
          exact hab i
      · left
        intro j _
        refine mul_nonneg (hlam_nonneg j) (sub_nonneg.mpr ?_)
        rcases (mem_boxVertices_iff.mp (hv_mem j)) i with hja | hjb
        · rw [hkb, hja]
          exact hab i
        · rw [hkb, hjb]
    rw [abs_sum_eq_sum_abs_of_same_sign Finset.univ _ hsame]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hlam_nonneg j)]
  have hk_bound (k : Fin (n + 1)) :
      -g xStar ≤ (L_g : ℝ) * ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i| := by
    have hvk_icc : v k ∈ Set.Icc a' b' := boxVertices_subset_Icc hab (hv_mem k)
    have hvk_nonneg : 0 ≤ g (v k) := hv (v k) (hv_mem k)
    have hlip := hg.abs_sub_le hvk_icc hxStar_mem
    have hl1_eq : l1Norm (v k - xStar) =
        ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i| := by
      rw [l1Norm_def]
      exact Finset.sum_congr rfl fun i _ ↦ hcoord_abs k i
    calc -g xStar
        ≤ g (v k) - g xStar := by linarith
      _ ≤ |g (v k) - g xStar| := le_abs_self _
      _ ≤ (L_g : ℝ) * l1Norm (v k - xStar) := hlip
      _ = (L_g : ℝ) * ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i| := by
            rw [hl1_eq]
  have hsum_k :
      ∑ k : Fin (n + 1), (-g xStar) ≤
        ∑ k : Fin (n + 1),
          (L_g : ℝ) * ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i| :=
    Finset.sum_le_sum fun k _ ↦ hk_bound k
  have hvertex_diff_le (k j : Fin (n + 1)) (i : Fin n) :
      |v k i - v j i| ≤ b' i - a' i := by
    have hvk_icc := boxVertices_subset_Icc hab (hv_mem k)
    have hvj_icc := boxVertices_subset_Icc hab (hv_mem j)
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;>
      linarith [hvk_icc.1 i, hvk_icc.2 i, hvj_icc.1 i, hvj_icc.2 i]
  have hsum_diff_k (j : Fin (n + 1)) (i : Fin n) :
      ∑ k : Fin (n + 1), |v k i - v j i| ≤ (n : ℝ) * (b' i - a' i) := by
    have h_erase : ∑ k : Fin (n + 1), |v k i - v j i| =
        ∑ k ∈ Finset.univ.erase j, |v k i - v j i| := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |v k i - v j i|) (Finset.mem_univ j)]
      simp
    rw [h_erase]
    calc ∑ k ∈ Finset.univ.erase j, |v k i - v j i|
        ≤ ∑ _k ∈ Finset.univ.erase j, (b' i - a' i) :=
          Finset.sum_le_sum fun k _ ↦ hvertex_diff_le k j i
      _ = (n : ℝ) * (b' i - a' i) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  have hrhs_bound :
      (∑ k : Fin (n + 1),
        (L_g : ℝ) * ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i|) ≤
          (L_g : ℝ) * ((n : ℝ) * l1Norm (b' - a')) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ L_g.coe_nonneg
    have hswap :
        (∑ k : Fin (n + 1), ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i|) =
          ∑ j : Fin (n + 1), lam j * ∑ i : Fin n, ∑ k : Fin (n + 1), |v k i - v j i| := by
      calc (∑ k : Fin (n + 1), ∑ i : Fin n, ∑ j : Fin (n + 1), lam j * |v k i - v j i|)
          = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), ∑ i : Fin n, lam j * |v k i - v j i| := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), ∑ i : Fin n, lam j * |v k i - v j i| :=
              Finset.sum_comm
        _ = ∑ j : Fin (n + 1), ∑ i : Fin n, ∑ k : Fin (n + 1), lam j * |v k i - v j i| := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j : Fin (n + 1), lam j * ∑ i : Fin n, ∑ k : Fin (n + 1), |v k i - v j i| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hl1_ba : l1Norm (b' - a') = ∑ i : Fin n, (b' i - a' i) := by
      rw [l1Norm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hab i))]
    calc ∑ j : Fin (n + 1), lam j * ∑ i : Fin n, ∑ k : Fin (n + 1), |v k i - v j i|
        ≤ ∑ j : Fin (n + 1), lam j * ((n : ℝ) * l1Norm (b' - a')) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg j)
          calc ∑ i : Fin n, ∑ k : Fin (n + 1), |v k i - v j i|
              ≤ ∑ i : Fin n, (n : ℝ) * (b' i - a' i) :=
                Finset.sum_le_sum fun i _ ↦ hsum_diff_k j i
            _ = (n : ℝ) * l1Norm (b' - a') := by
                rw [hl1_ba, Finset.mul_sum]
      _ = (n : ℝ) * l1Norm (b' - a') := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
  have hlhs_eq : ∑ _k : Fin (n + 1), (-g xStar) = ((n : ℝ) + 1) * (-g xStar) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcombined : ((n : ℝ) + 1) * (-g xStar) ≤ (L_g : ℝ) * ((n : ℝ) * l1Norm (b' - a')) :=
    hlhs_eq ▸ hsum_k.trans hrhs_bound
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hxStar_bound : -((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (b' - a') ≤ g xStar := by
    have hdiv : -g xStar ≤ ((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (b' - a') := by
      have hmul : -g xStar ≤ ((L_g : ℝ) * ((n : ℝ) * l1Norm (b' - a'))) / ((n : ℝ) + 1) :=
        (le_div_iff₀ hn1_pos).mpr (by linarith)
      calc -g xStar
          ≤ ((L_g : ℝ) * ((n : ℝ) * l1Norm (b' - a'))) / ((n : ℝ) + 1) := hmul
        _ = ((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (b' - a') := by ring
    linarith
  refine ⟨fun x hx ↦ hxStar_bound.trans (hxStar_min hx),
    ⟨xStar, hxStar_mem, hxStar_min, hxStar_bound⟩⟩

/-- `BoxIntegral.Box.Icc` wrapper for `min_ge_neg_l1Lipschitz_box`. -/
theorem min_ge_neg_l1Lipschitz_boxIcc {n : ℕ} {D' : BoxIntegral.Box (Fin n)}
    {L_g : ℝ≥0} {g : (Fin n → ℝ) → ℝ}
    (hg : l1LipschitzOn L_g g (BoxIntegral.Box.Icc D'))
    (hv : ∀ v ∈ boxVertices D'.lower D'.upper, 0 ≤ g v) :
    (∀ x ∈ BoxIntegral.Box.Icc D',
      -((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (D'.upper - D'.lower) ≤ g x) ∧
    (∃ xStar ∈ BoxIntegral.Box.Icc D', IsMinOn g (BoxIntegral.Box.Icc D') xStar ∧
      -((L_g : ℝ) * (n : ℝ) / ((n : ℝ) + 1)) * l1Norm (D'.upper - D'.lower) ≤ g xStar) := by
  rw [BoxIntegral.Box.Icc_def] at hg ⊢
  exact min_ge_neg_l1Lipschitz_box D'.lower_le_upper hg hv

end Papers.arxiv_2407_06143
