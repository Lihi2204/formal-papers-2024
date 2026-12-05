module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.Basic
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Outer Polytope Approximation and Monotone Continuity of Width and Diameter

Formalizes the outer polytope approximation and monotone convergence step at the beginning of the
proof of Theorem 2 (`main.tex`, lines 157–159):

* Every convex body $K \subset \mathbb{R}^n$ with nonempty interior is the intersection of a
  decreasing sequence of convex polytopes $K_0 \supset K_1 \supset K_2 \supset \cdots$ containing
  $K$ (`exists_antitone_polytope_iInter_eq`), constructed by translating an interior point to the
  origin and taking the one-sided polars of finite polytope approximations to $K^\circ$.
* Along any such antitone intersection sequence $K_j \downarrow K$, the directional width
  $w_{K_j}(u)$ converges uniformly on $S^{n-1}$ to $w_K(u)$, $d_{K_j}(u) \downarrow d_K(u)$,
  $\delta_{K_j} \downarrow \delta_K$, $\omega_{K_j} \downarrow \omega_K$, $M_{K_j} \to M_K$,
  and $N_{K_j} \to N_K$.

## Main declarations

* `Papers.arxiv_2406_12537.exists_antitone_polytope_iInter_eq`: existence of an antitone sequence
  of convex polytopes intersecting to a given convex body with nonempty interior.
* `Papers.arxiv_2406_12537.tendsto_dirWidth_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.tendsto_dirDiam_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.tendsto_maxDiam_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.tendsto_thickness_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.tendsto_widthLipConst_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.tendsto_diamLipConst_of_antitone_iInter`: monotone convergence of
  width, directional diameter, maximum diameter, thickness, and Lipschitz constants.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 2, lines 157–159):
  - Outer polytope approximation $K = \bigcap_{j=0}^\infty K_j$ with
    $K_0 \supset K_1 \supset \cdots$: `exists_antitone_polytope_iInter_eq`.
  - Monotone convergences $w_{K_j} \downarrow w_K$, $d_{K_j} \downarrow d_K$,
    $\delta_{K_j} \downarrow \delta_K$, $\omega_{K_j} \downarrow \omega_K$,
    $M_{K_j} \to M_K$, $N_{K_j} \to N_K$:
    `tendsto_dirWidth_of_antitone_iInter`, `tendsto_dirDiam_of_antitone_iInter`,
    `tendsto_maxDiam_of_antitone_iInter`, `tendsto_thickness_of_antitone_iInter`,
    `tendsto_widthLipConst_of_antitone_iInter`, `tendsto_diamLipConst_of_antitone_iInter`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Private translation, polar-polytope, and nested-compact helpers -/

private def translateBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (K : ConvexBody E) : ConvexBody E where
  carrier := v +ᵥ (K : Set E)
  convex' := K.convex.vadd v
  isCompact' := (Homeomorph.addLeft v).isCompact_image.mpr K.isCompact
  nonempty' := K.nonempty.vadd_set

private lemma coe_translateBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (K : ConvexBody E) :
    (translateBody v K : Set E) = v +ᵥ (K : Set E) := rfl

private lemma isPolytope_vadd_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) {P : Set E} (hP : Convex.IsPolytope P) :
    Convex.IsPolytope (v +ᵥ P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine ⟨S.image (fun x ↦ v + x), ?_⟩
  rw [Finset.coe_image, ← convexHull_vadd]
  rfl

private lemma zero_mem_interior_translateBody_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ConvexBody E} {x₀ : E} (hx₀ : x₀ ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (translateBody (-x₀) K : Set E) := by
  rw [coe_translateBody]
  have heq : (-x₀) +ᵥ interior (K : Set E) = interior ((-x₀) +ᵥ (K : Set E)) :=
    (Homeomorph.addLeft (-x₀)).image_interior (K : Set E)
  rw [← heq]
  exact ⟨x₀, hx₀, neg_add_cancel x₀⟩

private lemma exists_finset_zero_mem_interior_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ∃ B₀ : Finset E, (∀ y ∈ B₀, y ∈ Metric.closedBall (0 : E) r) ∧
      (0 : E) ∈ interior (convexHull ℝ (B₀ : Set E)) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  let b : Module.Basis (Fin n) ℝ E := Module.finBasis ℝ E
  let M : ℝ := 1 + ∑ i : Fin n, ‖b i‖
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i))
  let c : ℝ := r / M
  have hc_pos : 0 < c := div_pos hr hM_pos
  let B₀ : Finset E :=
    Finset.univ.image (fun i : Fin n ↦ c • b i) ∪
      Finset.univ.image (fun i : Fin n ↦ -(c • b i))
  refine ⟨B₀, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hle : ‖b i‖ ≤ M := by
        have h1 : ‖b i‖ ≤ ∑ j : Fin n, ‖b j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
        dsimp [M]; linarith
      calc c * ‖b i‖ ≤ c * M := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = r := div_mul_cancel₀ r hM_pos.ne'
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy2
      rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hle : ‖b i‖ ≤ M := by
        have h1 : ‖b i‖ ≤ ∑ j : Fin n, ‖b j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
        dsimp [M]; linarith
      calc c * ‖b i‖ ≤ c * M := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = r := div_mul_cancel₀ r hM_pos.ne'
  · let η : ℝ := c / (2 * (n : ℝ))
    have hη_pos : 0 < η := div_pos hc_pos (by positivity)
    let U : Set E := {x : E | ∀ i : Fin n, |b.equivFun x i| < η}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ i : Fin n, {x : E | |b.equivFun x i| < η} := by ext x; simp [U]
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hcont : Continuous fun x : E ↦ |b.equivFun x i| := by
        have h1 : Continuous fun x : E ↦ b.equivFun x :=
          b.equivFun.toContinuousLinearEquiv.continuous
        exact continuous_abs.comp ((continuous_apply i).comp h1)
      exact isOpen_lt hcont continuous_const
    have h0U : (0 : E) ∈ U := fun i ↦ by simp [hη_pos]
    have hsub : U ⊆ convexHull ℝ (B₀ : Set E) := by
      intro x hx
      let a : Fin n → ℝ := fun i ↦ b.equivFun x i / c
      let p : Fin n → ℝ := fun i ↦ max (a i) 0
      let q : Fin n → ℝ := fun i ↦ max (-a i) 0
      have ha_lt : ∀ i : Fin n, |a i| < (2 * (n : ℝ))⁻¹ := fun i ↦ by
        have h1 : |b.equivFun x i| < η := hx i
        rw [abs_div, abs_of_pos hc_pos, div_lt_iff₀ hc_pos]
        calc |b.equivFun x i| < c / (2 * (n : ℝ)) := h1
          _ = (2 * (n : ℝ))⁻¹ * c := by ring
      have hpq_eq : ∀ i : Fin n, p i - q i = a i := fun i ↦ by
        dsimp [p, q]
        rcases le_total 0 (a i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
      have hpq_sum : ∀ i : Fin n, p i + q i = |a i| := fun i ↦ by
        dsimp [p, q]
        rcases le_total 0 (a i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      let S_tot : ℝ := ∑ i : Fin n, (p i + q i)
      have hS_lt : S_tot < 1 := by
        have hsum_le : S_tot ≤ ∑ _i : Fin n, (2 * (n : ℝ))⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ (hpq_sum i).symm ▸ (ha_lt i).le
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hhalf : (n : ℝ) * (2 * (n : ℝ))⁻¹ = 1 / 2 := by field_simp [hn_ne]
        linarith
      let rem : ℝ := 1 - S_tot
      have hrem_pos : 0 < rem := sub_pos.mpr hS_lt
      let i₀ : Fin n := ⟨0, hn_pos⟩
      have hmem_pos : ∀ i : Fin n, c • b i ∈ convexHull ℝ (B₀ : Set E) := fun i ↦
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have hmem_neg : ∀ i : Fin n, -(c • b i) ∈ convexHull ℝ (B₀ : Set E) := fun i ↦
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have hconv := convex_convexHull ℝ (B₀ : Set E)
      have hdecomp : x =
          (∑ i : Fin n, p i • (c • b i)) + (∑ i : Fin n, q i • (-(c • b i))) +
            (rem / 2) • (c • b i₀) + (rem / 2) • (-(c • b i₀)) := by
        have hcancel : (rem / 2) • (c • b i₀) + (rem / 2) • (-(c • b i₀)) = 0 := by
          rw [smul_neg, add_neg_cancel]
        rw [add_assoc, hcancel, add_zero, ← Finset.sum_add_distrib]
        conv_lhs => rw [← b.sum_equivFun x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hpq_eq i, smul_smul]
        dsimp [a]
        rw [div_mul_cancel₀ _ hc_pos.ne']
      rw [hdecomp]
      let w_pos : Fin n → ℝ := fun i ↦ if i = i₀ then p i + rem / 2 else p i
      let w_neg : Fin n → ℝ := fun i ↦ if i = i₀ then q i + rem / 2 else q i
      have hrewrite :
          (∑ i : Fin n, p i • (c • b i)) + (∑ i : Fin n, q i • (-(c • b i))) +
            (rem / 2) • (c • b i₀) + (rem / 2) • (-(c • b i₀)) =
          (∑ i : Fin n, w_pos i • (c • b i)) + (∑ i : Fin n, w_neg i • (-(c • b i))) := by
        have hp_sum : ∑ i : Fin n, w_pos i • (c • b i) =
            (∑ i : Fin n, p i • (c • b i)) + (rem / 2) • (c • b i₀) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [w_pos, ↓reduceIte, add_smul]
          have herase : ∑ x ∈ Finset.univ.erase i₀,
              (if x = i₀ then p x + rem / 2 else p x) • (c • b x) =
              ∑ x ∈ Finset.univ.erase i₀, p x • (c • b x) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx)]
          rw [herase]; abel
        have hq_sum : ∑ i : Fin n, w_neg i • (-(c • b i)) =
            (∑ i : Fin n, q i • (-(c • b i))) + (rem / 2) • (-(c • b i₀)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [w_neg, ↓reduceIte, add_smul]
          have herase : ∑ x ∈ Finset.univ.erase i₀,
              (if x = i₀ then q x + rem / 2 else q x) • (-(c • b x)) =
              ∑ x ∈ Finset.univ.erase i₀, q x • (-(c • b x)) :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx)]
          rw [herase]; abel
        rw [hp_sum, hq_sum]; abel
      rw [hrewrite]
      let g : Fin n ⊕ Fin n → E := Sum.elim (fun i ↦ c • b i) (fun i ↦ -(c • b i))
      let w : Fin n ⊕ Fin n → ℝ := Sum.elim w_pos w_neg
      have hsum_univ : ∑ z : Fin n ⊕ Fin n, w z • g z =
          (∑ i : Fin n, w_pos i • (c • b i)) + (∑ i : Fin n, w_neg i • (-(c • b i))) := by
        rw [Fintype.sum_sum_type]; rfl
      rw [← hsum_univ]
      refine hconv.sum_mem (fun z _ ↦ ?_) ?_ (fun z _ ↦ ?_)
      · rcases z with i | i
        · dsimp [w, w_pos]; split_ifs <;> linarith [le_max_right (a i) (0 : ℝ)]
        · dsimp [w, w_neg]; split_ifs <;> linarith [le_max_right (-a i) (0 : ℝ)]
      · rw [Fintype.sum_sum_type]
        have hp_w : ∑ i : Fin n, w_pos i = (∑ i : Fin n, p i) + rem / 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [w_pos, ↓reduceIte]
          have herase : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then p x + rem / 2 else p x) =
              ∑ x ∈ Finset.univ.erase i₀, p x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx)]
          rw [herase]; ring
        have hq_w : ∑ i : Fin n, w_neg i = (∑ i : Fin n, q i) + rem / 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [w_neg, ↓reduceIte]
          have herase : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then q x + rem / 2 else q x) =
              ∑ x ∈ Finset.univ.erase i₀, q x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx)]
          rw [herase]; ring
        change (∑ i : Fin n, w_pos i) + (∑ i : Fin n, w_neg i) = 1
        have hS_eq : (∑ i : Fin n, p i) + (∑ i : Fin n, q i) = S_tot := by
          rw [← Finset.sum_add_distrib]
        rw [hp_w, hq_w]
        dsimp [rem]
        linarith
      · rcases z with i | i
        · exact hmem_pos i
        · exact hmem_neg i
    exact interior_maximal hsub hU_open h0U

private lemma exists_antitone_polytope_iInter_eq_of_zero_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ K_seq : ℕ → ConvexBody E,
      (∀ j, Convex.IsPolytope (K_seq j : Set E)) ∧
      (∀ j, (K : Set E) ⊆ K_seq (j + 1)) ∧
      (∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j) ∧
      (⋂ j, (K_seq j : Set E)) = (K : Set E) := by
  classical
  let K' : ConvexBody E := K.polarBody h0
  have h0' : (0 : E) ∈ interior (K' : Set E) := K.zero_mem_interior_polarBody h0
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0')
  have hcb_sub : Metric.closedBall (0 : E) (r / 2) ⊆ (K' : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
  obtain ⟨B₀, hB₀_ball, hB₀_int⟩ :=
    exists_finset_zero_mem_interior_convexHull (E := E) (half_pos hr_pos)
  have hB₀_K' : ∀ y ∈ B₀, y ∈ (K' : Set E) := fun y hy ↦ hcb_sub (hB₀_ball y hy)
  have : Nonempty (K' : Set E) := ⟨⟨0, interior_subset h0'⟩⟩
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq (K' : Set E)
  let F : ℕ → Finset E := fun j ↦ B₀ ∪ (Finset.range (j + 1)).image (fun k ↦ (s k : E))
  let Q : ℕ → Set E := fun j ↦ convexHull ℝ (F j : Set E)
  have hQ_poly : ∀ j, Convex.IsPolytope (Q j) := fun j ↦ ⟨F j, rfl⟩
  have hQ_mono : ∀ j, Q j ⊆ Q (j + 1) := fun j ↦ convexHull_mono (by
    intro y hy
    simp only [Finset.mem_coe, F, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hy ⊢
    rcases hy with hyB | ⟨k, hk, rfl⟩
    · exact Or.inl hyB
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, rfl⟩)
  have hQ_sub_K' : ∀ j, Q j ⊆ (K' : Set E) := fun j ↦ convexHull_min (fun y hy ↦ by
    simp only [Finset.mem_coe, F, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with hyB | ⟨k, _, rfl⟩
    · exact hB₀_K' y hyB
    · exact (s k).2) K'.convex
  have hQ_zero_int : ∀ j, (0 : E) ∈ interior (Q j) := fun j ↦
    interior_mono (convexHull_mono (by
      intro y hy
      simp only [Finset.mem_coe, F, Finset.mem_union]
      exact Or.inl hy)) hB₀_int
  have hpolar_props : ∀ j,
      Convex.IsPolytope (InnerProductSpace.oneSidedPolar (Q j)) ∧
        (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar (Q j)) ∧
        InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar (Q j)) = Q j :=
    fun j ↦ Convex.isPolytope_oneSidedPolar_of_zero_mem_interior (hQ_poly j) (hQ_zero_int j)
  let K_seq : ℕ → ConvexBody E := fun j ↦
    { carrier := InnerProductSpace.oneSidedPolar (Q j)
      convex' := InnerProductSpace.convex_oneSidedPolar (Q j)
      isCompact' := (hpolar_props j).1.isCompact
      nonempty' := ⟨0, InnerProductSpace.zero_mem_oneSidedPolar (Q j)⟩ }
  refine ⟨K_seq, fun j ↦ (hpolar_props j).1, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h1 := InnerProductSpace.oneSidedPolar_antitone (hQ_sub_K' (j + 1))
    rwa [K.oneSidedPolar_polarBody h0] at h1
  · exact InnerProductSpace.oneSidedPolar_antitone (hQ_mono j)
  · refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ mem_iInter.mpr fun j ↦ ?_)
    · rw [← K.oneSidedPolar_polarBody h0, InnerProductSpace.mem_oneSidedPolar]
      intro y hyK'
      let y' : (K' : Set E) := ⟨y, hyK'⟩
      have hcont : Continuous fun z : (K' : Set E) ↦ inner ℝ (z : E) x :=
        (continuous_id.inner continuous_const).comp continuous_subtype_val
      have hle_s : ∀ k : ℕ, inner ℝ ((s k : (K' : Set E)) : E) x ≤ 1 := fun k ↦ by
        have hxk : x ∈ (K_seq k : Set E) := mem_iInter.mp hx k
        have hsk_mem : ((s k : (K' : Set E)) : E) ∈ Q k :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.self_mem_range_succ k, rfl⟩)))
        exact InnerProductSpace.mem_oneSidedPolar.mp hxk _ hsk_mem
      have hclosed : IsClosed {z : (K' : Set E) | inner ℝ (z : E) x ≤ 1} :=
        isClosed_le hcont continuous_const
      have hsub_range : Set.range s ⊆ {z : (K' : Set E) | inner ℝ (z : E) x ≤ 1} := by
        rintro _ ⟨k, rfl⟩; exact hle_s k
      have hy'_mem : y' ∈ {z : (K' : Set E) | inner ℝ (z : E) x ≤ 1} := by
        rw [← hclosed.closure_eq]
        exact closure_mono hsub_range (hs_dense y')
      exact hy'_mem
    · have h1 := InnerProductSpace.oneSidedPolar_antitone (hQ_sub_K' j)
      rw [K.oneSidedPolar_polarBody h0] at h1
      exact h1 hx

private lemma eventually_subset_open_of_antitone_iInter {E : Type*} [TopologicalSpace E] [T2Space E]
    {C : ℕ → Set E} (hC_cpt : ∀ j, IsCompact (C j)) (hC_anti : ∀ j, C (j + 1) ⊆ C j)
    {U : Set E} (hU : IsOpen U) (hiInter : (⋂ j, C j) ⊆ U) :
    ∃ J : ℕ, ∀ j ≥ J, C j ⊆ U := by
  have hC_antitone : Antitone C := antitone_nat_of_succ_le hC_anti
  let D : ℕ → Set E := fun j ↦ C j \ U
  have hD_cpt : ∀ j, IsCompact (D j) := fun j ↦ (hC_cpt j).diff hU
  have hD_anti : ∀ j, D (j + 1) ⊆ D j := fun j x hx ↦ ⟨hC_anti j hx.1, hx.2⟩
  have hD_iInter : (⋂ j, D j) = ∅ := by
    ext x
    simp only [D, mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro h
    exact (h 0).2 (hiInter (mem_iInter.mpr fun j ↦ (h j).1))
  by_contra hall
  push Not at hall
  have hD_ne : ∀ j, (D j).Nonempty := fun j ↦ by
    obtain ⟨k, hjk, hk_not⟩ := hall j
    rw [Set.not_subset] at hk_not
    obtain ⟨x, hxCk, hxU⟩ := hk_not
    exact ⟨x, hC_antitone hjk hxCk, hxU⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    D hD_anti hD_ne (hD_cpt 0) (fun j ↦ (hD_cpt j).isClosed)
  rw [hD_iInter] at hx
  exact hx

private lemma coe_subset_of_antitone_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (j : ℕ) : (K : Set E) ⊆ K_seq j := by
  cases j with
  | zero => exact (hsub 0).trans (hanti 0)
  | succ k => exact hsub k

/-! ### Outer polytope approximation theorem -/

/-- Any convex body $K \subset E$ with nonempty interior in a nontrivial finite-dimensional real
inner product space is the intersection of a decreasing sequence of convex polytopes
$K_0 \supset K_1 \supset K_2 \supset \cdots$ containing $K$. -/
theorem exists_antitone_polytope_iInter_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    ∃ K_seq : ℕ → ConvexBody E,
      (∀ j, Convex.IsPolytope (K_seq j : Set E)) ∧
      (∀ j, (K : Set E) ⊆ K_seq (j + 1)) ∧
      (∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j) ∧
      (⋂ j, (K_seq j : Set E)) = (K : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hK
  let K₀ : ConvexBody E := translateBody (-x₀) K
  have h0 : (0 : E) ∈ interior (K₀ : Set E) := zero_mem_interior_translateBody_neg hx₀
  obtain ⟨P_seq, hP_poly, hP_sub, hP_anti, hP_iInter⟩ :=
    exists_antitone_polytope_iInter_eq_of_zero_mem_interior h0
  let K_seq : ℕ → ConvexBody E := fun j ↦ translateBody x₀ (P_seq j)
  refine ⟨K_seq, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [coe_translateBody]
    exact isPolytope_vadd_set x₀ (hP_poly j)
  · intro y hy
    rw [coe_translateBody, mem_vadd_set]
    refine ⟨-x₀ + y, hP_sub j ?_, by simp⟩
    rw [coe_translateBody, mem_vadd_set]
    exact ⟨y, hy, by simp⟩
  · intro y hy
    rw [coe_translateBody, mem_vadd_set] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hP_anti j hz, rfl⟩
  · ext y
    simp only [mem_iInter]
    constructor
    · intro hy
      have hmem : -x₀ + y ∈ ⋂ j, (P_seq j : Set E) := mem_iInter.mpr fun j ↦ by
        obtain ⟨z, hz, hzy⟩ := hy j
        have hzeq : z = -x₀ + y := by
          have := congrArg (-x₀ + ·) hzy
          simpa using this
        rwa [← hzeq]
      rw [hP_iInter] at hmem
      obtain ⟨w, hw, hwy⟩ := hmem
      have hweq : w = y := by
        have := congrArg (x₀ + ·) hwy
        simpa using this
      rwa [← hweq]
    · intro hy j
      refine ⟨-x₀ + y, ?_, by simp⟩
      have hmem : -x₀ + y ∈ (K₀ : Set E) := ⟨y, hy, rfl⟩
      rw [← hP_iInter, mem_iInter] at hmem
      exact hmem j

/-! ### Monotone convergence along outer polytope approximations -/

section MonotoneConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional width is monotone with respect to inclusion of convex bodies. -/
theorem dirWidth_mono {K L : ConvexBody E} (hKL : (K : Set E) ⊆ L) (u : E) :
    dirWidth K u ≤ dirWidth L u := by
  rw [dirWidth_def, dirWidth_def, K.innerWidth_def, L.innerWidth_def]
  exact add_le_add
    (K.innerSupportFun_le_iff.mpr fun x hx ↦ L.inner_le_innerSupportFun u (hKL hx))
    (K.innerSupportFun_le_iff.mpr fun x hx ↦ L.inner_le_innerSupportFun (-u) (hKL hx))

/-- Directional diameter is monotone with respect to inclusion of convex bodies. -/
theorem dirDiam_mono {K L : ConvexBody E} (hKL : (K : Set E) ⊆ L) (u : E) :
    dirDiam K u ≤ dirDiam L u := by
  by_cases hu : u = 0
  · subst hu; rw [dirDiam_def, dirDiam_def]
    have heq : ∀ A : ConvexBody E,
        {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (A : Set E), x + t • (0 : E) ∈ (A : Set E)} = Set.Ici 0 := by
      intro A; ext t
      simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_Ici, and_iff_left_iff_imp]
      exact fun _ ↦ let ⟨x, hx⟩ := A.nonempty; ⟨x, hx, hx⟩
    rw [heq K, heq L]
  · rw [dirDiam_def]
    refine csSup_le ⟨0, le_rfl, K.nonempty.some, K.nonempty.some_mem,
      by simpa using K.nonempty.some_mem⟩ ?_
    rintro t ⟨ht, x, hx, hxt⟩
    exact le_dirDiam_of_mem hu ht (hKL hx) (hKL hxt)

/-- Along an antitone sequence of convex bodies intersecting to $K$, directional width converges
uniformly on the unit sphere $S^{n-1}$ to $w_K$. -/
theorem tendsto_dirWidth_uniformOn_sphere_of_antitone_iInter {K : ConvexBody E}
    {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ u ∈ sphere (0 : E) 1,
      dirWidth K u ≤ dirWidth (K_seq j) u ∧ dirWidth (K_seq j) u ≤ dirWidth K u + ε := by
  intro ε hε
  let U : Set E := (K : Set E) + Metric.ball (0 : E) (ε / 4)
  have hU_open : IsOpen U := Metric.isOpen_ball.add_left
  have hK_sub_U : (K : Set E) ⊆ U := fun x hx ↦
    ⟨x, hx, 0, Metric.mem_ball_self (by positivity), add_zero x⟩
  obtain ⟨J, hJ⟩ := eventually_subset_open_of_antitone_iInter
    (fun j ↦ (K_seq j).isCompact) hanti hU_open (hiInter ▸ hK_sub_U)
  refine ⟨J, fun j hj u hu ↦ ⟨dirWidth_mono (coe_subset_of_antitone_succ hsub hanti j) u, ?_⟩⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hsupp_le : ∀ w ∈ sphere (0 : E) 1,
      (K_seq j).innerSupportFun w ≤ K.innerSupportFun w + ε / 2 := by
    intro w hw
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    refine (K_seq j).innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    have hyU : y ∈ U := hJ j hj hy
    obtain ⟨x, hx, z, hz, rfl⟩ := hyU
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [inner_add_left]
    have h1 : inner ℝ x w ≤ K.innerSupportFun w := K.inner_le_innerSupportFun w hx
    have h2 : inner ℝ z w ≤ ε / 2 := by
      calc inner ℝ z w ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
        _ = ‖z‖ := by rw [hw_norm, mul_one]
        _ ≤ ε / 2 := by linarith
    linarith
  have hneg_u : -u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, hu_norm]
  rw [dirWidth_def, dirWidth_def, (K_seq j).innerWidth_def, K.innerWidth_def]
  linarith [hsupp_le u hu, hsupp_le (-u) hneg_u]

/-- Along an antitone sequence of convex bodies intersecting to $K$, directional width
$w_{K_j}(u) \to w_K(u)$ for every direction $u$. -/
theorem tendsto_dirWidth_of_antitone_iInter {K : ConvexBody E} {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) (u : E) :
    Tendsto (fun j ↦ dirWidth (K_seq j) u) atTop (nhds (dirWidth K u)) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ∀ L : ConvexBody E, dirWidth L 0 = 0 := fun L ↦ by
      simp [dirWidth_def, L.innerWidth_def]
    simp [h0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u₀ : E := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hu₀_sph : u₀ ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hu₀_norm
    have hscale : ∀ L : ConvexBody E, dirWidth L u = ‖u‖ * dirWidth L u₀ := fun L ↦ by
      have hu_eq : u = ‖u‖ • u₀ := by
        dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hneg_eq : (-u) = ‖u‖ • (-u₀) := by
        dsimp [u₀]; rw [smul_neg, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [dirWidth_def, dirWidth_def, L.innerWidth_def, L.innerWidth_def]
      calc L.innerSupportFun u + L.innerSupportFun (-u)
          = L.innerSupportFun (‖u‖ • u₀) + L.innerSupportFun (‖u‖ • (-u₀)) := by
              rw [← hu_eq, ← hneg_eq]
        _ = ‖u‖ * (L.innerSupportFun u₀ + L.innerSupportFun (-u₀)) := by
              rw [L.innerSupportFun_smul_of_nonneg u₀ hu_pos.le,
                L.innerSupportFun_smul_of_nonneg (-u₀) hu_pos.le, mul_add]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := tendsto_dirWidth_uniformOn_sphere_of_antitone_iInter hsub hanti hiInter
      (ε / (2 * ‖u‖)) (by positivity)
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hJ j hj u₀ hu₀_sph
    rw [Real.dist_eq, hscale (K_seq j), hscale K,
      abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h1 hu_pos.le))]
    have hmul : ‖u‖ * (ε / (2 * ‖u‖)) = ε / 2 := by field_simp [hu_pos.ne']
    nlinarith

/-- Along an antitone sequence of convex bodies intersecting to $K$, directional diameter
$d_{K_j}(u) \to d_K(u)$ for every direction $u$. -/
theorem tendsto_dirDiam_of_antitone_iInter {K : ConvexBody E} {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) (u : E) :
    Tendsto (fun j ↦ dirDiam (K_seq j) u) atTop (nhds (dirDiam K u)) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ∀ L : ConvexBody E, dirDiam L 0 = sSup (Set.Ici (0 : ℝ)) := fun L ↦ by
      rw [dirDiam_def]; congr 1; ext t
      simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_Ici, and_iff_left_iff_imp]
      exact fun _ ↦ let ⟨x, hx⟩ := L.nonempty; ⟨x, hx, hx⟩
    simp [h0]
  · have h_anti : Antitone (fun j ↦ dirDiam (K_seq j) u) :=
      antitone_nat_of_succ_le fun j ↦ dirDiam_mono (hanti j) u
    have h_bdd : BddBelow (Set.range fun j ↦ dirDiam (K_seq j) u) :=
      ⟨dirDiam K u, by
        rintro _ ⟨j, rfl⟩
        exact dirDiam_mono (coe_subset_of_antitone_succ hsub hanti j) u⟩
    have htend_inf := tendsto_atTop_ciInf h_anti h_bdd
    set L : ℝ := ⨅ j, dirDiam (K_seq j) u
    have hL_ge : dirDiam K u ≤ L :=
      le_ciInf fun j ↦ dirDiam_mono (coe_subset_of_antitone_succ hsub hanti j) u
    have hL_nonneg : 0 ≤ L := (dirDiam_nonneg K u).trans hL_ge
    have hx_ex : ∀ j : ℕ,
        ∃ x ∈ (K_seq j : Set E), x + dirDiam (K_seq j) u • u ∈ (K_seq j : Set E) :=
      fun j ↦ exists_chord_eq_dirDiam (K_seq j) hu
    choose x hx_mem hxt_mem using hx_ex
    have hK_seq_antitone : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
    have hx_in_0 : ∀ j : ℕ, x j ∈ (K_seq 0 : Set E) := fun j ↦
      hK_seq_antitone (Nat.zero_le j) (hx_mem j)
    obtain ⟨x₀, _, φ, hφ_mono, hxφ⟩ := (K_seq 0).isCompact.tendsto_subseq hx_in_0
    have hd_sub : Tendsto (fun k ↦ dirDiam (K_seq (φ k)) u) atTop (nhds L) :=
      htend_inf.comp hφ_mono.tendsto_atTop
    have hlim_sub : Tendsto (fun k ↦ x (φ k) + dirDiam (K_seq (φ k)) u • u) atTop
        (nhds (x₀ + L • u)) :=
      hxφ.add (hd_sub.smul tendsto_const_nhds)
    have hx₀_K : x₀ ∈ (K : Set E) := by
      rw [← hiInter, mem_iInter]
      intro m
      refine (K_seq m).isClosed.mem_of_tendsto hxφ ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      exact hK_seq_antitone (hk.trans (hφ_mono.id_le k)) (hx_mem (φ k))
    have hxt₀_K : x₀ + L • u ∈ (K : Set E) := by
      rw [← hiInter, mem_iInter]
      intro m
      refine (K_seq m).isClosed.mem_of_tendsto hlim_sub ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      exact hK_seq_antitone (hk.trans (hφ_mono.id_le k)) (hxt_mem (φ k))
    have hL_le : L ≤ dirDiam K u := le_dirDiam_of_mem hu hL_nonneg hx₀_K hxt₀_K
    rwa [le_antisymm hL_le hL_ge] at htend_inf

/-- Along an antitone sequence of convex bodies intersecting to $K$, maximum diameter
$\delta_{K_j} \to \delta_K$. -/
theorem tendsto_maxDiam_of_antitone_iInter [Nontrivial E] {K : ConvexBody E}
    {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) :
    Tendsto (fun j ↦ maxDiam (K_seq j)) atTop (nhds (maxDiam K)) := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := tendsto_dirWidth_uniformOn_sphere_of_antitone_iInter hsub hanti hiInter
    (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj ↦ ?_⟩
  have hbdd_K : BddAbove (dirWidth K '' sphere (0 : E) 1) := by
    refine ⟨maxDiam K, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [dirWidth_def, maxDiam_def]
    exact (K.innerWidth_le_maxWidth hu).trans_eq K.maxWidth_eq_diam
  have hge : maxDiam K ≤ maxDiam (K_seq j) := by
    rw [maxDiam_eq_sSup_dirWidth, maxDiam_eq_sSup_dirWidth]
    refine csSup_le (hs_ne.image (dirWidth K)) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hJ j hj u hu).1.trans (le_csSup (by
      refine ⟨maxDiam (K_seq j), ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [dirWidth_def, maxDiam_def]
      exact ((K_seq j).innerWidth_le_maxWidth hv).trans_eq (K_seq j).maxWidth_eq_diam)
      ⟨u, hu, rfl⟩)
  have hle : maxDiam (K_seq j) ≤ maxDiam K + ε / 2 := by
    rw [maxDiam_eq_sSup_dirWidth, maxDiam_eq_sSup_dirWidth]
    refine csSup_le (hs_ne.image (dirWidth (K_seq j))) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hsup := le_csSup hbdd_K ⟨u, hu, rfl⟩
    linarith [(hJ j hj u hu).2]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Along an antitone sequence of convex bodies intersecting to $K$, thickness
$\omega_{K_j} \to \omega_K$. -/
theorem tendsto_thickness_of_antitone_iInter [Nontrivial E] {K : ConvexBody E}
    {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) :
    Tendsto (fun j ↦ thickness (K_seq j)) atTop (nhds (thickness K)) := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := tendsto_dirWidth_uniformOn_sphere_of_antitone_iInter hsub hanti hiInter
    (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj ↦ ?_⟩
  have hge : thickness K ≤ thickness (K_seq j) := by
    nth_rw 2 [thickness_def]
    refine le_csInf (hs_ne.image (dirWidth (K_seq j))) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (thickness_le_dirWidth K hu).trans (hJ j hj u hu).1
  have hle : thickness (K_seq j) ≤ thickness K + ε / 2 := by
    have hsub_le : thickness (K_seq j) - ε / 2 ≤ thickness K := by
      nth_rw 2 [thickness_def]
      refine le_csInf (hs_ne.image (dirWidth K)) ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [thickness_le_dirWidth (K_seq j) hu, (hJ j hj u hu).2]
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Along an antitone sequence of convex bodies intersecting to $K$, the width Lipschitz constant
$M_{K_j} \to M_K$. -/
theorem tendsto_widthLipConst_of_antitone_iInter [Nontrivial E] {K : ConvexBody E}
    {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) :
    Tendsto (fun j ↦ widthLipConst (K_seq j)) atTop (nhds (widthLipConst K)) := by
  have hd := tendsto_maxDiam_of_antitone_iInter hsub hanti hiInter
  have hw := tendsto_thickness_of_antitone_iInter hsub hanti hiInter
  simp only [widthLipConst_def]
  exact ((hd.pow 2).sub (hw.pow 2)).sqrt

/-- Along an antitone sequence of convex bodies intersecting to $K$ (with nonempty interior), the
diameter Lipschitz constant $N_{K_j} \to N_K$. -/
theorem tendsto_diamLipConst_of_antitone_iInter [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E)) :
    Tendsto (fun j ↦ diamLipConst (K_seq j)) atTop (nhds (diamLipConst K)) := by
  have hd := tendsto_maxDiam_of_antitone_iInter hsub hanti hiInter
  have hw := tendsto_thickness_of_antitone_iInter hsub hanti hiInter
  have hM := tendsto_widthLipConst_of_antitone_iInter hsub hanti hiInter
  simp only [diamLipConst_def, widthLipConst_def] at hM ⊢
  exact (hd.div hw (thickness_pos hK).ne').mul hM

end MonotoneConvergence

/-! ### Geodesic and orthogonal-decomposition Lipschitz helpers -/

private lemma finite_slerp_mem_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : sphere (0 : E) 1} (huv : 0 ≤ inner ℝ (u : E) (v : E))
    {M : Submodule ℝ E} (huM : (u : E) ∉ M) :
    {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp u v t : E) ∈ M}.Finite := by
  have hneg : u ≠ -v := by
    intro h
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff u v).2 h
    linarith
  refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
  by_contra hne
  set θ := Real.arccos (inner ℝ (u : E) (v : E))
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_pi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 huv
  have hθ_ne : θ ≠ 0 := by
    intro hθz
    have huv1 : (u : E) = (v : E) := by
      have hc : inner ℝ (u : E) (v : E) = 1 := by
        have habs := abs_le.mp (abs_real_inner_le_norm (u : E) (v : E))
        have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        have hv1 : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
        rw [hu1, hv1, mul_one] at habs
        have := congrArg Real.cos hθz
        rwa [Real.cos_arccos (by linarith [habs.1]) (by linarith [habs.2]),
          Real.cos_zero] at this
      have hsq : ‖(u : E) - (v : E)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 u.2, mem_sphere_zero_iff_norm.1 v.2, hc]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hst₁ := ht₁.2
    have huv_sub : u = v := Subtype.ext huv1
    rw [huv_sub, Metric.slerp_self] at hst₁
    exact huM (huv1 ▸ hst₁)
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ_ne)) hθ_lt_pi
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have h1 := ht₁.2
  have h2 := ht₂.2
  rw [Metric.coe_slerp_of_ne_neg hneg t₁, Metric.slerpCoeff₀_eq_sin_div hθ_ne,
    Metric.slerpCoeff₁_eq_sin_div hθ_ne] at h1
  rw [Metric.coe_slerp_of_ne_neg hneg t₂, Metric.slerpCoeff₀_eq_sin_div hθ_ne,
    Metric.slerpCoeff₁_eq_sin_div hθ_ne] at h2
  let c₁ := Real.sin ((1 - t₁) * θ) / Real.sin θ
  let d₁ := Real.sin (t₁ * θ) / Real.sin θ
  let c₂ := Real.sin ((1 - t₂) * θ) / Real.sin θ
  let d₂ := Real.sin (t₂ * θ) / Real.sin θ
  have hlin : (c₁ * d₂ - c₂ * d₁) • (u : E) ∈ M := by
    have heq : (c₁ * d₂ - c₂ * d₁) • (u : E) =
        d₂ • (c₁ • (u : E) + d₁ • (v : E)) - d₁ • (c₂ • (u : E) + d₂ • (v : E)) := by
      module
    rw [heq]
    exact M.sub_mem (M.smul_mem d₂ h1) (M.smul_mem d₁ h2)
  have hdet_ne : c₁ * d₂ - c₂ * d₁ ≠ 0 := by
    have htrig : Real.sin ((1 - t₁) * θ) * Real.sin (t₂ * θ) -
        Real.sin ((1 - t₂) * θ) * Real.sin (t₁ * θ) =
        Real.sin θ * Real.sin ((t₂ - t₁) * θ) := by
      rw [show (1 - t₁) * θ = θ - t₁ * θ by ring, show (1 - t₂) * θ = θ - t₂ * θ by ring,
        show (t₂ - t₁) * θ = t₂ * θ - t₁ * θ by ring, Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    have hdet_eq : c₁ * d₂ - c₂ * d₁ = Real.sin ((t₂ - t₁) * θ) / Real.sin θ := by
      dsimp [c₁, d₁, c₂, d₂]
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, htrig, mul_div_mul_left _ _ hsin_ne]
    rw [hdet_eq, div_ne_zero_iff]
    refine ⟨?_, hsin_ne⟩
    have habs_lt : |(t₂ - t₁) * θ| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hθ0]
      have h1 : |t₂ - t₁| ≤ 1 :=
        abs_sub_le_iff.2 ⟨by linarith [ht₂.1.2, ht₁.1.1], by linarith [ht₁.1.2, ht₂.1.1]⟩
      calc |t₂ - t₁| * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right h1 hθ0
        _ < Real.pi := by simpa [one_mul] using hθ_lt_pi
    have harg_ne : (t₂ - t₁) * θ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hθ_ne
    intro hsin0
    exact harg_ne (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.mp habs_lt])
      (abs_lt.mp habs_lt).2 |>.mp hsin0)
  have hu_mem : (u : E) ∈ M := by
    have := M.smul_mem (c₁ * d₂ - c₂ * d₁)⁻¹ hlin
    rwa [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul] at this
  exact huM hu_mem

private lemma dense_compl_iUnion_proper_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Finite ι] (M : ι → Submodule ℝ E) (hM : ∀ i, M i ≠ ⊤) :
    Dense ((⋃ i, (M i : Set E))ᶜ) := by
  classical
  cases nonempty_fintype ι
  rw [Metric.dense_iff]
  intro x r hr
  suffices h : ∀ S : Finset ι, ∀ y : E, ∀ ε > 0,
      ∃ z ∈ Metric.ball y ε, ∀ i ∈ S, z ∉ M i by
    obtain ⟨z, hz_ball, hz_not⟩ := h Finset.univ x r hr
    use z
    refine ⟨hz_ball, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists]
    exact fun i ↦ hz_not i (Finset.mem_univ i)
  intro S
  induction S using Finset.induction_on with
  | empty => intro y ε hε; exact ⟨y, Metric.mem_ball_self hε, fun _ hi ↦ by simp at hi⟩
  | @insert a S ha ih =>
    intro y ε hε
    obtain ⟨z₁, hz₁_ball, hz₁_not⟩ := ih y (ε / 2) (half_pos hε)
    by_cases hza : z₁ ∈ M a
    · have hex : ∃ w : E, w ∉ M a := by
        by_contra hall; push Not at hall
        exact hM a (eq_top_iff.mpr fun w _ ↦ hall w)
      obtain ⟨w, hw⟩ := hex
      have hw_ne : w ≠ 0 := fun h0 ↦ hw (h0 ▸ (M a).zero_mem)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let r₀ : ℝ := ε / (4 * ‖w‖)
      have hr₀ : 0 < r₀ := div_pos hε (by positivity)
      let bad : ι → Set ℝ := fun i ↦ {s : ℝ | z₁ + s • w ∈ M i}
      have hbad_fin : ∀ i ∈ S, (bad i).Finite := by
        intro i hiS
        refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
        by_contra hne
        have hsw : (s₁ - s₂) • w ∈ M i := by
          have heq : (s₁ - s₂) • w = (z₁ + s₁ • w) - (z₁ + s₂ • w) := by module
          rw [heq]; exact (M i).sub_mem hs₁ hs₂
        have hwM : w ∈ M i := by
          have := (M i).smul_mem (s₁ - s₂)⁻¹ hsw
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        exact hz₁_not i hiS (by
          simpa [add_sub_cancel_right] using (M i).sub_mem hs₁ ((M i).smul_mem s₁ hwM))
      have hinf : ((Ioo (0 : ℝ) r₀) \ ⋃ i ∈ S, bad i).Nonempty :=
        ((Set.Ioo_infinite hr₀).sdiff (S.finite_toSet.biUnion hbad_fin)).nonempty
      obtain ⟨t, ht_Ioo, ht_not_bad⟩ := hinf
      simp only [mem_iUnion, exists_prop, not_exists, not_and] at ht_not_bad
      refine ⟨z₁ + t • w, ?_, fun i hi ↦ ?_⟩
      · rw [Metric.mem_ball] at hz₁_ball ⊢
        calc dist (z₁ + t • w) y ≤ dist (z₁ + t • w) z₁ + dist z₁ y := dist_triangle _ _ _
          _ = ‖t • w‖ + dist z₁ y := by rw [dist_eq_norm, add_sub_cancel_left]
          _ = t * ‖w‖ + dist z₁ y := by rw [norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
          _ < r₀ * ‖w‖ + dist z₁ y := by gcongr; exact ht_Ioo.2
          _ = ε / 4 + dist z₁ y := by dsimp [r₀]; field_simp [hw_pos.ne']
          _ < ε := by linarith
      · rcases Finset.mem_insert.mp hi with hia | hiS
        · subst hia
          intro hmem
          have htw : t • w ∈ M i := by
            simpa [add_sub_cancel_left] using (M i).sub_mem hmem hza
          have hw_mem : w ∈ M i := by
            have := (M i).smul_mem t⁻¹ htw
            rwa [smul_smul, inv_mul_cancel₀ ht_Ioo.1.ne', one_smul] at this
          exact hw hw_mem
        · exact ht_not_bad i hiS
    · refine ⟨z₁, ?_, fun i hi ↦ ?_⟩
      · rw [Metric.mem_ball] at hz₁_ball ⊢; linarith
      · rcases Finset.mem_insert.mp hi with hia | hiS
        · subst hia; exact hza
        · exact hz₁_not i hiS

private lemma exists_mem_sphere_sdiff_iUnion_close {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Finite ι] (M : ι → Submodule ℝ E) (hM : ∀ i, M i ≠ ⊤)
    {u : E} (hu : u ∈ sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u' ∈ sphere (0 : E) 1 \ ⋃ i, (M i : Set E), ‖u' - u‖ < δ := by
  let r : ℝ := min (δ / 3) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨x, hx_ball, hx_compl⟩ :=
    Metric.dense_iff.mp (dense_compl_iUnion_proper_submodule M hM) u r hr
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hx_ge : 1 / 2 ≤ ‖x‖ := by
    have htri : ‖u‖ ≤ ‖x - u‖ + ‖x‖ := by
      have h := norm_add_le (u - x) x
      rw [sub_add_cancel, norm_sub_rev u x] at h
      exact h
    linarith [min_le_right (δ / 3) (1 / 2 : ℝ)]
  have hx_pos : 0 < ‖x‖ := by linarith
  let u' : E := ‖x‖⁻¹ • x
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hu'_not : u' ∉ ⋃ i, (M i : Set E) := by
    simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists] at hx_compl ⊢
    intro i hmem
    have hx_mem : x ∈ M i := by
      have := (M i).smul_mem ‖x‖ hmem
      rwa [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul] at this
    exact hx_compl i hx_mem
  have hnorm_diff : |‖x‖ - 1| ≤ ‖x - u‖ := by
    simpa [hu_norm] using abs_norm_sub_norm_le x u
  have hu'_dist : ‖u' - u‖ < δ := by
    have hdecomp : u' - u = (x - u) + (‖x‖⁻¹ - 1) • x := by
      dsimp [u']; rw [sub_smul, one_smul]; abel
    have hsmul_norm : ‖(‖x‖⁻¹ - 1) • x‖ = |1 - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |‖x‖⁻¹ - 1| * ‖x‖ = |‖x‖⁻¹ - 1| * |‖x‖| := by rw [abs_of_pos hx_pos]
        _ = |(‖x‖⁻¹ - 1) * ‖x‖| := (abs_mul _ _).symm
        _ = |1 - ‖x‖| := by congr 1; field_simp [hx_pos.ne']
    calc ‖u' - u‖ ≤ ‖x - u‖ + ‖(‖x‖⁻¹ - 1) • x‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖x - u‖ + |‖x‖ - 1| := by rw [hsmul_norm, abs_sub_comm]
      _ ≤ 2 * ‖x - u‖ := by linarith
      _ < 2 * (δ / 3) := by linarith [min_le_left (δ / 3) (1 / 2 : ℝ)]
      _ < δ := by linarith
  exact ⟨u', ⟨mem_sphere_zero_iff_norm.mpr hu'_norm, hu'_not⟩, hu'_dist⟩

/-- Global projective Lipschitz bound on $S(E)$ for an antipodally even continuous function that
is locally $(L + \varepsilon)$-Lipschitz outside a finite union of proper linear subspaces. -/
theorem abs_sub_le_mul_projSphereDist_of_even_of_sdiff_iUnion_local {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
    (hf_cont : ContinuousOn f (sphere (0 : E) 1))
    (hf_even : ∀ w ∈ sphere (0 : E) 1, f (-w) = f w)
    {ι : Type*} [Finite ι] (M : ι → Submodule ℝ E) (hM : ∀ i, M i ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ w ∈ sphere (0 : E) 1 \ ⋃ i, (M i : Set E), ∀ ε > 0, ∃ δ > 0,
      ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
        ‖w' - w‖ < δ → ‖w'' - w‖ < δ →
          |f w' - f w''| ≤ (L + ε) * Metric.projSphereDist w' w'')
    {x y : E} (hx : x ∈ sphere (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    |f x - f y| ≤ L * Metric.projSphereDist x y := by
  let H : Set E := ⋃ i, (M i : Set E)
  have hreg : ∀ {a b : E} (ha : a ∈ sphere (0 : E) 1 \ H) (hb : b ∈ sphere (0 : E) 1),
      0 ≤ inner ℝ a b → |f a - f b| ≤ L * Metric.projSphereDist a b := by
    intro a b ha hb hab
    let u : sphere (0 : E) 1 := ⟨a, ha.1⟩
    let v : sphere (0 : E) 1 := ⟨b, hb⟩
    have hneg : u ≠ -v := by
      intro h
      have h1 := (Metric.inner_unitSphere_eq_neg_one_iff u v).2 h
      linarith
    have himg : ((fun t : ℝ ↦ (Metric.slerp u v t : E)) '' Icc 0 1) ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨t, _, rfl⟩
      exact (Metric.slerp u v t).2
    let F_exc : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp u v t : E) ∈ H}
    have hF_fin : F_exc.Finite := by
      have heq : F_exc = ⋃ i : ι, {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp u v t : E) ∈ M i} := by
        ext t; simp [F_exc, H]
      rw [heq]
      refine Set.finite_iUnion fun i ↦ finite_slerp_mem_submodule hab fun huM ↦ ha.2 ?_
      exact mem_iUnion.mpr ⟨i, huM⟩
    refine Metric.abs_sub_le_mul_projSphereDist_of_slerp_local_bound (u := u) (v := v) hab
      (hf_cont.mono himg) hF_fin hL ?_
    intro t ht ε hε
    have ht_reg : (Metric.slerp u v t : E) ∈ sphere (0 : E) 1 \ H :=
      ⟨(Metric.slerp u v t).2, fun htH ↦ ht.2 ⟨ht.1, htH⟩⟩
    obtain ⟨δ₀, hδ₀, hlip⟩ := hloc (Metric.slerp u v t : E) ht_reg ε hε
    have hmap : Continuous (fun s : ℝ ↦ (u, v, s)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hcont_t : ContinuousAt (fun s : ℝ ↦ (Metric.slerp u v s : E)) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (u, v, s))
        (Metric.continuousAt_coe_slerp hneg t) (hmap.continuousAt (x := t))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont_t δ₀ hδ₀
    refine ⟨δ, hδ, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
    have hw' : ‖(Metric.slerp u v t' : E) - (Metric.slerp u v t : E)‖ < δ₀ := by
      simpa [dist_eq_norm] using hball (by simpa [Real.dist_eq] using d1)
    have hw'' : ‖(Metric.slerp u v t'' : E) - (Metric.slerp u v t : E)‖ < δ₀ := by
      simpa [dist_eq_norm] using hball (by simpa [Real.dist_eq] using d2)
    exact hlip (Metric.slerp u v t' : E) (Metric.slerp u v t').2
      (Metric.slerp u v t'' : E) (Metric.slerp u v t'').2 hw' hw''
  have hreg_any : ∀ {a b : E} (ha : a ∈ sphere (0 : E) 1 \ H) (hb : b ∈ sphere (0 : E) 1),
      |f a - f b| ≤ L * Metric.projSphereDist a b := by
    intro a b ha hb
    rcases le_total 0 (inner ℝ a b) with hab | hab
    · exact hreg ha hb hab
    · have hnb : -b ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hb
      have h1 := hreg ha hnb (by rw [inner_neg_right]; linarith)
      rwa [hf_even b hb, Metric.projSphereDist_neg_right] at h1
  have hseq : ∀ k : ℕ, ∃ x' ∈ sphere (0 : E) 1 \ H, ‖x' - x‖ < (1 : ℝ) / (k + 1) :=
    fun k ↦ exists_mem_sphere_sdiff_iUnion_close M hM hx (by positivity)
  choose x' hx'_reg hx'_dist using hseq
  have hx'_tend : Tendsto x' atTop (nhdsWithin x (sphere (0 : E) 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x' ?_
      (Eventually.of_forall fun k ↦ (hx'_reg k).1)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hx'_dist k).trans ?_
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith
  have hlhs : Tendsto (fun k ↦ |f (x' k) - f y|) atTop (nhds |f x - f y|) :=
    (((hf_cont.continuousWithinAt hx).tendsto.comp hx'_tend).sub tendsto_const_nhds).abs
  have hrhs : Tendsto (fun k ↦ L * Metric.projSphereDist (x' k) y) atTop
      (nhds (L * Metric.projSphereDist x y)) := by
    refine tendsto_const_nhds.mul ?_
    have hpair : Tendsto (fun k ↦ (x' k, y)) atTop (nhds (x, y)) := by
      rw [nhds_prod_eq]
      exact (hx'_tend.mono_right nhdsWithin_le_nhds).prodMk tendsto_const_nhds
    exact (Metric.continuous_projSphereDist.continuousAt (x := (x, y))).tendsto.comp hpair
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun k ↦ hreg_any (hx'_reg k) hy)

private lemma inner_ortho_decomp_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u z w' w'' : E} {c : ℝ}
    (hw' : w' ∈ sphere (0 : E) 1) (hw'' : w'' ∈ sphere (0 : E) 1) :
    |inner ℝ (z + c • u) (w' - w'')| ≤
      (‖z‖ + |c| * (1 / 2 * (‖w' - u‖ + ‖w'' - u‖))) * ‖w' - w''‖ := by
  have hw'_norm : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.mp hw'
  have hw''_norm : ‖w''‖ = 1 := mem_sphere_zero_iff_norm.mp hw''
  have horth_diff : inner ℝ (w' + w'') (w' - w'') = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm w'' w',
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw'_norm, hw''_norm]
    ring
  have hu_diff : inner ℝ u (w' - w'') =
      inner ℝ (u - (1 / 2 : ℝ) • (w' + w'')) (w' - w'') := by
    rw [inner_sub_left, real_inner_smul_left, horth_diff, mul_zero, sub_zero]
  have hmid_norm : ‖u - (1 / 2 : ℝ) • (w' + w'')‖ ≤ 1 / 2 * (‖w' - u‖ + ‖w'' - u‖) := by
    have h1 : u - (1 / 2 : ℝ) • (w' + w'') = (1 / 2 : ℝ) • ((u - w') + (u - w'')) := by
      simp only [smul_add, smul_sub]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(u - w') + (u - w'')‖
        ≤ (1 / 2 : ℝ) * (‖u - w'‖ + ‖u - w''‖) := by gcongr; exact norm_add_le _ _
      _ = 1 / 2 * (‖w' - u‖ + ‖w'' - u‖) := by rw [norm_sub_rev u w', norm_sub_rev u w'']
  calc |inner ℝ (z + c • u) (w' - w'')|
      = |inner ℝ z (w' - w'') + c * inner ℝ u (w' - w'')| := by
          rw [inner_add_left, real_inner_smul_left]
    _ ≤ |inner ℝ z (w' - w'')| + |c * inner ℝ u (w' - w'')| := abs_add_le _ _
    _ = |inner ℝ z (w' - w'')| + |c| * |inner ℝ (u - (1 / 2 : ℝ) • (w' + w'')) (w' - w'')| := by
          rw [abs_mul, hu_diff]
    _ ≤ ‖z‖ * ‖w' - w''‖ + |c| * (‖u - (1 / 2 : ℝ) • (w' + w'')‖ * ‖w' - w''‖) :=
          add_le_add (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c))
    _ ≤ ‖z‖ * ‖w' - w''‖ + |c| * (1 / 2 * (‖w' - u‖ + ‖w'' - u‖) * ‖w' - w''‖) := by
          gcongr
    _ = (‖z‖ + |c| * (1 / 2 * (‖w' - u‖ + ‖w'' - u‖))) * ‖w' - w''‖ := by ring

/-- Local projective Lipschitz bound around $u \in S(E)$ from an orthogonal linear increment
bound $|f(w') - f(w'')| \le g(w') g(w'') |\langle z + c u, w' - w'' \rangle|$ with
$\langle z, u \rangle = 0$. -/
theorem local_projSphereDist_bound_of_ortho_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → ℝ} {u z : E} {c : ℝ}
    (hg_cont : ContinuousWithinAt g (sphere (0 : E) 1) u)
    (hg_nonneg : ∀ w ∈ sphere (0 : E) 1, 0 ≤ g w)
    (hdiff : ∀ᶠ p : E × E in nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |f p.1 - f p.2| ≤ g p.1 * g p.2 * |inner ℝ (z + c • u) (p.1 - p.2)|) :
    ∀ ε > 0, ∃ δ > 0, ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
      ‖w' - u‖ < δ → ‖w'' - u‖ < δ →
        |f w' - f w''| ≤ (g u ^ 2 * ‖z‖ + ε) * Metric.projSphereDist w' w'' := by
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hfst : ContinuousWithinAt (fun p : E × E ↦ p.1)
      (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1) (u, u) := continuous_fst.continuousWithinAt
  have hsnd : ContinuousWithinAt (fun p : E × E ↦ p.2)
      (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1) (u, u) := continuous_snd.continuousWithinAt
  have hprod_cont : ContinuousWithinAt (fun p : E × E ↦ g p.1 * g p.2)
      (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1) (u, u) :=
    (hg_cont.comp hfst (fun _ hp ↦ hp.1)).mul (hg_cont.comp hsnd (fun _ hp ↦ hp.2))
  let M_g : ℝ := g u ^ 2 + 1
  have hM_g_pos : 0 < M_g := by positivity
  let η₁ : ℝ := ε' / (3 * (‖z‖ + 1))
  have hη₁_pos : 0 < η₁ := div_pos hε' (by positivity)
  have hη₁_le1 : η₁ ≤ 1 := by
    dsimp [η₁]; rw [div_le_one (by positivity)]; nlinarith [norm_nonneg z, min_le_right ε 1]
  let η₂ : ℝ := ε' / (3 * M_g * (|c| + 1))
  have hη₂_pos : 0 < η₂ := div_pos hε' (by positivity)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp hprod_cont η₁ hη₁_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdiff)
  let δ : ℝ := min (min δ₁ δ₂) (min η₂ (1 / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hη₂_pos (by norm_num))
  refine ⟨δ, hδ_pos, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  have hw'_norm : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.mp hw'
  have hw''_norm : ‖w''‖ = 1 := mem_sphere_zero_iff_norm.mp hw''
  have hpair_mem : (w', w'') ∈ sphere (0 : E) 1 ×ˢ sphere (0 : E) 1 := ⟨hw', hw''⟩
  have hpair_dist : dist (w', w'') (u, u) < min δ₁ δ₂ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (dw'.trans_le (min_le_left _ _)) (dw''.trans_le (min_le_left _ _))
  have hfg_le : |f w' - f w''| ≤ g w' * g w'' * |inner ℝ (z + c • u) (w' - w'')| :=
    hball₂ (hpair_dist.trans_le (min_le_right _ _)) hpair_mem
  have hg_close : |g w' * g w'' - g u ^ 2| < η₁ := by
    have h := hball₁ hpair_mem (hpair_dist.trans_le (min_le_left _ _))
    dsimp only at h
    rwa [Real.dist_eq, ← sq (g u)] at h
  have hg_nn : 0 ≤ g w' * g w'' := mul_nonneg (hg_nonneg w' hw') (hg_nonneg w'' hw'')
  have hg_le1 : g w' * g w'' ≤ g u ^ 2 + η₁ := by linarith [(abs_lt.mp hg_close).2]
  have hg_le_Mg : g w' * g w'' ≤ M_g := by dsimp [M_g]; linarith
  have hmid_lt : 1 / 2 * (‖w' - u‖ + ‖w'' - u‖) ≤ η₂ := by
    have h1 : ‖w' - u‖ ≤ η₂ := (dw'.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have h2 : ‖w'' - u‖ ≤ η₂ := (dw''.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    linarith
  have hinner_le : |inner ℝ (z + c • u) (w' - w'')| ≤ (‖z‖ + |c| * η₂) * ‖w' - w''‖ := by
    refine (inner_ortho_decomp_sub_le hw' hw'').trans ?_
    gcongr
  have h1 : η₁ * ‖z‖ ≤ ε' / 3 := by
    dsimp [η₁]
    calc ε' / (3 * (‖z‖ + 1)) * ‖z‖ ≤ ε' / (3 * (‖z‖ + 1)) * (‖z‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε' / 3 := by field_simp [show ‖z‖ + 1 ≠ 0 by positivity]
  have h2 : M_g * (|c| * η₂) ≤ ε' / 3 := by
    dsimp [η₂]
    calc M_g * (|c| * (ε' / (3 * M_g * (|c| + 1))))
        ≤ M_g * ((|c| + 1) * (ε' / (3 * M_g * (|c| + 1)))) := by gcongr; linarith
      _ = ε' / 3 := by field_simp [hM_g_pos.ne', show |c| + 1 ≠ 0 by positivity]
  have hconst_le : g w' * g w'' * (‖z‖ + |c| * η₂) ≤ g u ^ 2 * ‖z‖ + ε := by
    calc g w' * g w'' * (‖z‖ + |c| * η₂)
        = g w' * g w'' * ‖z‖ + g w' * g w'' * (|c| * η₂) := by ring
      _ ≤ (g u ^ 2 + η₁) * ‖z‖ + M_g * (|c| * η₂) :=
          add_le_add (mul_le_mul_of_nonneg_right hg_le1 (norm_nonneg z))
            (mul_le_mul_of_nonneg_right hg_le_Mg (mul_nonneg (abs_nonneg c) hη₂_pos.le))
      _ = g u ^ 2 * ‖z‖ + η₁ * ‖z‖ + M_g * (|c| * η₂) := by ring
      _ ≤ g u ^ 2 * ‖z‖ + ε' / 3 + ε' / 3 := by linarith
      _ ≤ g u ^ 2 * ‖z‖ + ε := by linarith [min_le_left ε 1]
  have hinner_nn : 0 ≤ inner ℝ w' w'' := by
    have hw_diff_lt : ‖w' - w''‖ < 1 := by
      have hw'_half : ‖w' - u‖ < 1 / 2 :=
        (dw'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      have hw''_half : ‖w'' - u‖ < 1 / 2 :=
        (dw''.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      calc ‖w' - w''‖ = ‖(w' - u) - (w'' - u)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖w' - u‖ + ‖w'' - u‖ := norm_sub_le _ _
        _ < 1 := by linarith
    have hsq : ‖w' - w''‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w' - w'')]
    rw [norm_sub_sq_real, hw'_norm, hw''_norm] at hsq
    linarith
  calc |f w' - f w''|
      ≤ g w' * g w'' * |inner ℝ (z + c • u) (w' - w'')| := hfg_le
    _ ≤ g w' * g w'' * ((‖z‖ + |c| * η₂) * ‖w' - w''‖) :=
          mul_le_mul_of_nonneg_left hinner_le hg_nn
    _ = (g w' * g w'' * (‖z‖ + |c| * η₂)) * ‖w' - w''‖ := by ring
    _ ≤ (g u ^ 2 * ‖z‖ + ε) * ‖w' - w''‖ :=
          mul_le_mul_of_nonneg_right hconst_le (norm_nonneg _)
    _ ≤ (g u ^ 2 * ‖z‖ + ε) * Metric.projSphereDist w' w'' :=
          mul_le_mul_of_nonneg_left
            (Metric.norm_sub_le_projSphereDist_of_inner_nonneg hw' hw'' hinner_nn)
            (by positivity)

/-- Upper projective directional derivative formula from an exact local orthogonal linear
increment identity $|f(w') - f(w'')| = g(w') g(w'') |\langle z + c u, w' - w'' \rangle|$. -/
theorem limsup_eq_of_ortho_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {u z : E} {c : ℝ}
    (hdim : 2 ≤ Module.finrank ℝ E) (hu : u ∈ sphere (0 : E) 1) (hzu : inner ℝ z u = 0)
    (hg_cont : ContinuousWithinAt g (sphere (0 : E) 1) u)
    (hg_nonneg : ∀ w ∈ sphere (0 : E) 1, 0 ≤ g w)
    (heq_near : ∀ᶠ p : E × E in nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |f p.1 - f p.2| = g p.1 * g p.2 * |inner ℝ (z + c • u) (p.1 - p.2)|) :
    Filter.limsup (fun p : E × E ↦ |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)) = g u ^ 2 * ‖z‖ := by
  have hneBot : (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)).NeBot :=
    Metric.nhdsWithin_sphereOffAntipodalPairs_neBot hdim hu
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
      (fun p : E × E ↦ |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2) :=
    Filter.isCoboundedUnder_le_of_le _ fun p ↦
      div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
  have hdiff_le : ∀ᶠ p : E × E in nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |f p.1 - f p.2| ≤ g p.1 * g p.2 * |inner ℝ (z + c • u) (p.1 - p.2)| :=
    heq_near.mono fun _ hp ↦ hp.le
  have hupper : Filter.limsup (fun p : E × E ↦ |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)) ≤ g u ^ 2 * ‖z‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hlip⟩ := local_projSphereDist_bound_of_ortho_decomp hg_cont hg_nonneg
      hdiff_le ε hε
    have hev : ∀ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
        |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2 ≤ g u ^ 2 * ‖z‖ + ε := by
      have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
      filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
      obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
      have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
        (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
      rw [div_le_iff₀ hd_pos]
      exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
    exact Filter.limsup_le_of_le hcobdd hev
  have hbdd : Filter.IsBoundedUnder (· ≤ ·)
      (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
      (fun p : E × E ↦ |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2) := by
    obtain ⟨δ, hδ, hlip⟩ := local_projSphereDist_bound_of_ortho_decomp hg_cont hg_nonneg
      hdiff_le 1 zero_lt_one
    refine Filter.isBoundedUnder_of_eventually_le (a := g u ^ 2 * ‖z‖ + 1) ?_
    have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
    filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
    obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
    have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
      (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
    rw [div_le_iff₀ hd_pos]
    exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
  refine le_antisymm hupper ?_
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, mul_zero]
    exact Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Eventually.of_forall fun p ↦
        div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)))
      hbdd
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let w : E := ‖z‖⁻¹ • z
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have huw : inner ℝ u w = 0 := by
      dsimp [w]; rw [real_inner_smul_right, real_inner_comm, hzu, mul_zero]
    have hzw : inner ℝ z w = ‖z‖ := by
      dsimp [w]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hz_pos.ne']
    let v : ℝ → E := fun t ↦ Real.cos t • u + Real.sin t • w
    let γ : ℝ → E × E := fun t ↦ (u, v t)
    have hv_sph : ∀ t : ℝ, v t ∈ sphere (0 : E) 1 := fun t ↦
      mem_sphere_zero_iff_norm.mpr
        (norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one hu_norm hw_norm huw t)
    have hv_tend : Tendsto v (𝓝[>] (0 : ℝ)) (nhdsWithin u (sphere (0 : E) 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v ?_
        (Eventually.of_forall hv_sph)
      have hc : Continuous v := by dsimp [v]; fun_prop
      simpa [v] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 4),
        γ t ∈ Metric.sphereOffAntipodalPairs E := by
      intro t ht
      have hpi2 : t < Real.pi / 2 := by linarith [ht.2, Real.pi_pos]
      have hcos_lt : Real.cos t < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht.1
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], hpi2⟩
      have hinner : inner ℝ u (v t) = Real.cos t := by
        dsimp [v]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, huw]; ring
      simp only [Metric.mem_sphereOffAntipodalPairs, γ]
      refine ⟨hu, hv_sph t, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h1 : inner ℝ u (v t) = 1 := by
          rw [← heq, real_inner_self_eq_norm_sq, hu_norm, one_pow]
        linarith
      · have h1 : inner ℝ u (v t) = -1 := by
          have hv_neg : v t = -u := neg_eq_iff_eq_neg.mp heq.symm
          rw [hv_neg, inner_neg_right, real_inner_self_eq_norm_sq, hu_norm, one_pow]
        linarith
    have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ))
        (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
      · rw [nhds_prod_eq]
        exact (tendsto_const_nhds (x := u)).prodMk (hv_tend.mono_right nhdsWithin_le_nhds)
      · have hIoo : Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (by positivity)
        filter_upwards [hIoo] with t ht using hγ_mem t ht
    have hratio_tend : Tendsto (fun t : ℝ ↦ |f u - f (v t)| / Metric.projSphereDist u (v t))
        (𝓝[>] (0 : ℝ)) (nhds (g u ^ 2 * ‖z‖)) := by
      have hev_eq : (fun t : ℝ ↦ |f u - f (v t)| / Metric.projSphereDist u (v t)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t : ℝ ↦ (g u * g (v t)) *
            |((1 - Real.cos t) / t) * c - (Real.sin t / t) * ‖z‖| := by
        have hpair_tend : Tendsto (fun t : ℝ ↦ (u, v t)) (𝓝[>] (0 : ℝ))
            (nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ (u, v t)) ?_
            (Eventually.of_forall fun t ↦ ⟨hu, hv_sph t⟩)
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds (x := u)).prodMk (hv_tend.mono_right nhdsWithin_le_nhds)
        have hIoo : Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
        filter_upwards [hpair_tend.eventually heq_near, hIoo] with t hft ht
        have hinner_uv : inner ℝ u (v t) = Real.cos t := by
          dsimp [v]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hu_norm, huw]; ring
        have hcos_pos : 0 < Real.cos t :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
        have hdist : Metric.projSphereDist u (v t) = t := by
          rw [Metric.projSphereDist_of_inner_nonneg (hinner_uv ▸ hcos_pos.le), hinner_uv,
            Real.arccos_cos ht.1.le (by linarith [ht.2, Real.pi_pos])]
        have hinner_z : inner ℝ (z + c • u) (u - v t) =
            (1 - Real.cos t) * c - Real.sin t * ‖z‖ := by
          have hsub : u - v t = (1 - Real.cos t) • u - Real.sin t • w := by
            dsimp [v]; rw [sub_smul, one_smul]; abel
          simp only [hsub, inner_add_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, hzu, hzw, real_inner_self_eq_norm_sq, hu_norm, huw]
          ring
        rw [hft, hdist, hinner_z, mul_div_assoc]
        congr 1
        calc |((1 - Real.cos t) * c - Real.sin t * ‖z‖)| / t
            = |((1 - Real.cos t) * c - Real.sin t * ‖z‖)| / |t| := by rw [abs_of_pos ht.1]
          _ = |((1 - Real.cos t) * c - Real.sin t * ‖z‖) / t| := (abs_div _ _).symm
          _ = |((1 - Real.cos t) / t) * c - (Real.sin t / t) * ‖z‖| := by congr 1; ring
      have hg_tend : Tendsto (fun t : ℝ ↦ g u * g (v t)) (𝓝[>] (0 : ℝ)) (nhds (g u ^ 2)) := by
        have h1 := (tendsto_const_nhds (x := g u)).mul (hg_cont.tendsto.comp hv_tend)
        rwa [← sq (g u)] at h1
      have hnhds_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
      have hcos_slope : Tendsto (fun t : ℝ ↦ (1 - Real.cos t) / t) (𝓝[>] (0 : ℝ)) (nhds 0) := by
        have h1 := ((Real.hasDerivAt_cos 0).tendsto_slope_zero).mono_left hnhds_le
        simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_add, smul_eq_mul] at h1
        have h2 : Tendsto (fun t : ℝ ↦ -(t⁻¹ * (Real.cos t - 1))) (𝓝[>] (0 : ℝ)) (nhds 0) := by
          simpa using h1.neg
        refine h2.congr fun t ↦ ?_
        field_simp; ring
      have hsin_slope : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] (0 : ℝ)) (nhds 1) := by
        have h1 := ((Real.hasDerivAt_sin 0).tendsto_slope_zero).mono_left hnhds_le
        simp only [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul] at h1
        refine h1.congr fun t ↦ ?_
        field_simp
      have habs_tend : Tendsto (fun t : ℝ ↦ |((1 - Real.cos t) / t) * c - (Real.sin t / t) * ‖z‖|)
          (𝓝[>] (0 : ℝ)) (nhds ‖z‖) := by
        have h1 := ((hcos_slope.mul (tendsto_const_nhds (x := c))).sub
          (hsin_slope.mul (tendsto_const_nhds (x := ‖z‖)))).abs
        simpa [abs_of_nonneg (norm_nonneg z)] using h1
      exact (hg_tend.mul habs_tend).congr' (hev_eq.mono fun _ h ↦ h.symm)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        g u ^ 2 * ‖z‖ - ε ≤ |f (γ t).1 - f (γ t).2| / Metric.projSphereDist (γ t).1 (γ t).2 := by
      have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          g u ^ 2 * ‖z‖ - ε < |f u - f (v t)| / Metric.projSphereDist u (v t) :=
        hratio_tend.eventually (Ioi_mem_nhds (by linarith))
      exact hlt.mono fun _ h ↦ h.le
    have hfreq : ∃ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
        g u ^ 2 * ‖z‖ - ε ≤ |f p.1 - f p.2| / Metric.projSphereDist p.1 p.2 :=
      hγ_tend.frequently hev_t.frequently
    have hle := Filter.le_limsup_of_frequently_le hfreq hbdd
    linarith

end Papers.arxiv_2406_12537
