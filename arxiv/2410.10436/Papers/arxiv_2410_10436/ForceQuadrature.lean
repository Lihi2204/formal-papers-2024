module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10436.PolygonQuadrature
public import Papers.arxiv_2410_10436.TriangleQuadrature

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Order-r Surface Force Quadrature Interface and Midpoint/Centroid Bridges

Order-$r$ vector-valued surface force quadrature predicate `IsForceQuadratureOrder`, operator-valued
kernel error bounds, and $r = 2$ bridges from 2D polygonal composite midpoint quadrature and 3D
triangulated composite centroid quadrature (`sn-article.tex`,
`\label{sec:3}`).

## Main declarations

* Force quadrature predicate & operator-valued kernel bounds:
  `Papers.arxiv_2410_10436.IsForceQuadratureOrder`,
  `Papers.arxiv_2410_10436.isForceQuadratureOrder_def`,
  `Papers.arxiv_2410_10436.IsForceQuadratureOrder.nonneg_h`,
  `Papers.arxiv_2410_10436.IsForceQuadratureOrder.node_mem`,
  `Papers.arxiv_2410_10436.norm_integral_sub_sum_clm_le_of_isForceQuadratureOrder`,
  `Papers.arxiv_2410_10436.norm_integral_sub_sum_clm_clm_le_of_isForceQuadratureOrder`,
  `Papers.arxiv_2410_10436.norm_integral_sub_sum_flip_clm_le_of_isForceQuadratureOrder`.
* Surface integrability & $r = 2$ midpoint/centroid bridges:
  `Papers.arxiv_2410_10436.integrableOn_polygon_of_ae_const`,
  `Papers.arxiv_2410_10436.integrableOn_triangulation_of_ae_const`,
  `Papers.arxiv_2410_10436.exists_isForceQuadratureOrder_polygonMidpoint`,
  `Papers.arxiv_2410_10436.exists_isForceQuadratureOrder_triangleCentroid`.

## Source correspondence

* `sn-article.tex`: Section 3 general order-$r$ quadrature
  interface (`\label{sec:3}`, lines 397–402) and `\label{lemma:midpoint}` vector-valued normal
  force quadrature.

-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Measure Set Module
open scoped BigOperators ENNReal InnerProductSpace Topology

private lemma exists_uniform_iteratedFDeriv_bound_force
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} {f : E → F} {k : ℕ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m f y‖ ≤ M := by
  have hbound : ∀ m : Fin (k + 1), ∃ B : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ (m : ℕ) f y‖ ≤ B := by
    intro m
    have hm : ((m : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
    have hcont : ContinuousOn (iteratedFDeriv ℝ (m : ℕ) f) U := fun y hy ↦
      ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := (0 : ℕ))
        (by simpa using hm)).continuousAt.continuousWithinAt
    exact hK.exists_bound_of_continuousOn (hcont.mono hKU)
  choose B hB using hbound
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (k + 1) ↦ max (B m) 0),
    (le_max_right _ _).trans
      (Finset.le_sup' (fun m : Fin (k + 1) ↦ max (B m) 0) (Finset.mem_univ 0)),
    fun m hm y hy ↦ ?_⟩
  let idx : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact (show ‖iteratedFDeriv ℝ m f y‖ ≤ B idx from hB idx y hy).trans
    ((le_max_left _ _).trans
      (Finset.le_sup' (fun i : Fin (k + 1) ↦ max (B i) 0) (Finset.mem_univ idx)))

private lemma euclid_basis_expand {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ β : Fin d, (v β) • EuclideanSpace.single β (1 : ℝ) := by
  ext i
  change v i = EuclideanSpace.proj i (∑ β : Fin d, (v β) • EuclideanSpace.single β (1 : ℝ))
  rw [_root_.map_sum (EuclideanSpace.proj i)]; simp [PiLp.single_apply]

private lemma sum_weighted_sq_le_force {ι : Type*} [Fintype ι] {c h : ℝ} {a b : ι → ℝ}
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hbh : ∀ i, b i ≤ h) :
    c * ∑ i : ι, a i * b i ^ 2 ≤ c * (∑ i : ι, a i) * h ^ 2 := by
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb0 i) (hbh i) 2) (ha i)) hc

/-- General order-$r$ quadrature accuracy predicate for the surface traction distribution
$y \mapsto Q(y)\,n(y)$ on an interface $\Gamma \subseteq \mathbb{R}^d$ against smooth scalar test
weights $g \in C^k(U)$ whose Fréchet derivatives up to order $k$ are bounded by $M$ on $K$:
the quadrature nodes lie on $\Gamma$, the mesh parameter $h$ is nonnegative, and the vector-valued
quadrature error is bounded by $C M h^r$. -/
def IsForceQuadratureOrder {d : ℕ} {ι : Type*} (Γ K U : Set (EuclideanSpace ℝ (Fin d)))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (r C h : ℝ) (s : Finset ι) (w : ι → ℝ)
    (node : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ h ∧ (∀ j ∈ s, node j ∈ Γ) ∧
    ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
      ContDiffOn ℝ k g U → 0 ≤ M →
      (∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m g y‖ ≤ M) →
      ‖(∫ y in Γ, (g y * Q y) • n y ∂μHE[d - 1]) -
        ∑ j ∈ s, (w j * g (node j) * Q (node j)) • n (node j)‖ ≤ C * M * h ^ r

theorem isForceQuadratureOrder_def {d : ℕ} {ι : Type*} (Γ K U : Set (EuclideanSpace ℝ (Fin d)))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (r C h : ℝ) (s : Finset ι) (w : ι → ℝ)
    (node : ι → EuclideanSpace ℝ (Fin d)) :
    IsForceQuadratureOrder Γ K U Q n k r C h s w node ↔
      0 ≤ h ∧ (∀ j ∈ s, node j ∈ Γ) ∧
        ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
          ContDiffOn ℝ k g U → 0 ≤ M →
          (∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m g y‖ ≤ M) →
          ‖(∫ y in Γ, (g y * Q y) • n y ∂μHE[d - 1]) -
            ∑ j ∈ s, (w j * g (node j) * Q (node j)) • n (node j)‖ ≤ C * M * h ^ r := by rfl

theorem IsForceQuadratureOrder.nonneg_h {d : ℕ} {ι : Type*}
    {Γ K U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node) : 0 ≤ h := hq.1

theorem IsForceQuadratureOrder.node_mem {d : ℕ} {ι : Type*}
    {Γ K U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node) {j : ι} (hj : j ∈ s) :
    node j ∈ Γ := hq.2.1 j hj

private lemma norm_integral_sub_sum_clm_frame_le
    {d : ℕ} {ι α : Type*} [Fintype α]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Γ K U : Set (EuclideanSpace ℝ (Fin d))} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h M : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F)}
    (ev : α → (F →L[ℝ] ℝ)) (emb : α → F)
    (hframe : ∀ z : F, z = ∑ a : α, (ev a z) • emb a)
    (hev : ∀ a : α, ‖ev a‖ ≤ 1) (hemb : ∀ a : α, ‖emb a‖ ≤ 1)
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node)
    (hU : IsOpen U) (hΓ_meas : MeasurableSet Γ) (hΓK : Γ ⊆ K) (hKU : K ⊆ U)
    (hint : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hT : ContDiffOn ℝ k T U) (hM0 : 0 ≤ M)
    (hTM : ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m T y‖ ≤ M) :
    ‖(∫ y in Γ, T y (Q y • n y) ∂μHE[d - 1]) -
      ∑ j ∈ s, w j • T (node j) (Q (node j) • n (node j))‖ ≤
      (Fintype.card α : ℝ) * (d : ℝ) * C * M * h ^ r := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun β ↦ EuclideanSpace.single β 1
  have he_norm : ∀ β : Fin d, ‖e β‖ ≤ 1 := fun β ↦ by simp [e, PiLp.norm_single]
  let L_ev : α → Fin d → ((EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] ℝ) :=
    fun a β ↦ (ev a).comp (ContinuousLinearMap.apply ℝ F (e β))
  have hL_ev_norm : ∀ a β, ‖L_ev a β‖ ≤ 1 := fun a β ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    simp only [L_ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, one_mul]
    calc ‖ev a (A (e β))‖ ≤ ‖ev a‖ * ‖A (e β)‖ := (ev a).le_opNorm _
      _ ≤ 1 * (‖A‖ * ‖e β‖) := mul_le_mul (hev a) (A.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * 1) := by gcongr; exact he_norm β
      _ = ‖A‖ := by ring
  let Φ : α → Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] F) :=
    fun a β ↦ (EuclideanSpace.proj β).smulRight (emb a)
  have hΦ_norm : ∀ a β, ‖Φ a β‖ ≤ 1 := fun a β ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    simp only [Φ, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, norm_smul,
      Real.norm_eq_abs, one_mul]
    exact (mul_le_mul (by simpa using PiLp.norm_apply_le u β) (hemb a)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  let g : α → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a β y ↦ L_ev a β (T y)
  have hg_cd : ∀ a β, ContDiffOn ℝ k (g a β) U := fun a β ↦ (L_ev a β).contDiff.comp_contDiffOn hT
  have hg_bound : ∀ a β, ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (g a β) y‖ ≤ M := by
    intro a β m hm y hy
    have hcd_at : ContDiffAt ℝ k T y := hT.contDiffAt (hU.mem_nhds (hKU hy))
    exact ((L_ev a β).norm_iteratedFDeriv_comp_left hcd_at (by exact_mod_cast hm)).trans
      ((mul_le_mul (hL_ev_norm a β) (hTM m hm y hy) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul M))
  have hg_int : ∀ a β, IntegrableOn (fun y ↦ (g a β y * Q y) • n y) Γ μHE[d - 1] := fun a β ↦ by
    rw [show (fun y ↦ (g a β y * Q y) • n y) = fun y ↦ g a β y • (Q y • n y) by
      ext y; rw [mul_smul]]
    refine hint.bdd_smul M (((hg_cd a β).continuousOn.mono (hΓK.trans hKU)).aestronglyMeasurable
      hΓ_meas) (ae_restrict_of_forall_mem hΓ_meas fun y hy ↦ ?_)
    simpa [norm_iteratedFDeriv_zero] using hg_bound a β 0 (Nat.zero_le k) y (hΓK hy)
  have hpoint : ∀ (y : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      c • T y (Q y • n y) = ∑ a : α, ∑ β : Fin d, Φ a β ((c * g a β y * Q y) • n y) := fun y c ↦ by
    rw [hframe (T y (Q y • n y)), Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hexp : T y (Q y • n y) = ∑ β : Fin d, ((Q y • n y) β) • T y (e β) := by
      conv_lhs => rw [euclid_basis_expand (Q y • n y), _root_.map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ map_smul (T y) _ _
    rw [hexp, _root_.map_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Φ, g, L_ev, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul, PiLp.smul_apply,
      smul_eq_mul, smul_smul]; congr 1; ring
  have hint_Φ : ∀ a β, IntegrableOn (fun y ↦ Φ a β ((g a β y * Q y) • n y)) Γ μHE[d - 1] :=
    fun a β ↦ (Φ a β).integrable_comp (hg_int a β)
  have hint_lhs : ∫ y in Γ, T y (Q y • n y) ∂μHE[d - 1] =
      ∑ a : α, ∑ β : Fin d, Φ a β (∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1]) := by
    rw [show (fun y ↦ T y (Q y • n y)) =
        fun y ↦ ∑ a : α, ∑ β : Fin d, Φ a β ((g a β y * Q y) • n y) by
      ext y; simpa [one_smul, one_mul] using hpoint y 1,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun β _ ↦ hint_Φ a β]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun β _ ↦ hint_Φ a β]
    exact Finset.sum_congr rfl fun β _ ↦ (Φ a β).integral_comp_comm (hg_int a β)
  have hsum_rhs : (∑ j ∈ s, w j • T (node j) (Q (node j) • n (node j))) =
      ∑ a : α, ∑ β : Fin d,
        Φ a β (∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j)) := by
    simp_rw [hpoint _ (w _)]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ (_root_.map_sum (Φ a β) _ _).symm
  rw [hint_lhs, hsum_rhs, ← Finset.sum_sub_distrib]
  have hsub_inner : ∀ a : α,
      (∑ β : Fin d, Φ a β (∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1])) -
        (∑ β : Fin d, Φ a β (∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j))) =
      ∑ β : Fin d, Φ a β ((∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1]) -
        ∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j)) := fun a ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun β _ ↦ (map_sub (Φ a β) _ _).symm
  simp_rw [hsub_inner]
  have hterm : ∀ a β,
      ‖Φ a β ((∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1]) -
        ∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j))‖ ≤ C * M * h ^ r :=
    fun a β ↦ ((Φ a β).le_opNorm _).trans
      ((mul_le_mul (hΦ_norm a β) (hq.2.2 (g a β) M (hg_cd a β) hM0 (hg_bound a β))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc ‖∑ a : α, ∑ β : Fin d, Φ a β ((∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1]) -
          ∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j))‖
      ≤ ∑ a : α, ‖∑ β : Fin d, Φ a β ((∫ y in Γ, (g a β y * Q y) • n y ∂μHE[d - 1]) -
          ∑ j ∈ s, (w j * g a β (node j) * Q (node j)) • n (node j))‖ := norm_sum_le _ _
    _ ≤ ∑ _a : α, ∑ _β : Fin d, (C * M * h ^ r) :=
        Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ hterm a β)
    _ = (Fintype.card α : ℝ) * (d : ℝ) * C * M * h ^ r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Continuous-linear-operator kernel quadrature bound: if `IsForceQuadratureOrder` holds on
$\Gamma \subseteq K \subseteq U$ ($U$ open, $\Gamma$ measurable, $y \mapsto Q(y)\,n(y)$ integrable
on $\Gamma$) and $T : \mathbb{R}^d \to (\mathbb{R}^d \to_L \mathbb{R}^p)$ is $C^k$ on $U$ with
Fréchet derivatives up to order $k$ bounded by $M$ on $K$, then the quadrature error of
$y \mapsto T(y)(Q(y)\,n(y))$ is at most $p \cdot d \cdot C \cdot M \cdot h^r$. -/
theorem norm_integral_sub_sum_clm_le_of_isForceQuadratureOrder
    {d p : ℕ} {ι : Type*} {Γ K U : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h M : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node)
    (hU : IsOpen U) (hΓ_meas : MeasurableSet Γ) (hΓK : Γ ⊆ K) (hKU : K ⊆ U)
    (hint : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hT : ContDiffOn ℝ k T U) (hM0 : 0 ≤ M)
    (hTM : ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m T y‖ ≤ M) :
    ‖(∫ y in Γ, T y (Q y • n y) ∂μHE[d - 1]) -
      ∑ j ∈ s, w j • T (node j) (Q (node j) • n (node j))‖ ≤
      (p : ℝ) * (d : ℝ) * C * M * h ^ r := by
  simpa [Fintype.card_fin] using norm_integral_sub_sum_clm_frame_le
    (ev := fun α : Fin p ↦ EuclideanSpace.proj α)
    (emb := fun α : Fin p ↦ EuclideanSpace.single α 1) euclid_basis_expand
    (fun α ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [one_mul] using PiLp.norm_apply_le z α)
    (fun α ↦ by simp [PiLp.norm_single]) hq hU hΓ_meas hΓK hKU hint hT hM0 hTM

/-- Curried operator-valued kernel quadrature bound for
$T : \mathbb{R}^d \to (\mathbb{R}^d \to_L (\mathbb{R}^p \to_L \mathbb{R}^q))$ acting on the force
vector $Q(y)\,n(y)$ in its first argument, with error bound
$q \cdot p \cdot d \cdot C \cdot M \cdot h^r$. -/
theorem norm_integral_sub_sum_clm_clm_le_of_isForceQuadratureOrder
    {d p q : ℕ} {ι : Type*} {Γ K U : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h M : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)))}
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node)
    (hU : IsOpen U) (hΓ_meas : MeasurableSet Γ) (hΓK : Γ ⊆ K) (hKU : K ⊆ U)
    (hint : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hT : ContDiffOn ℝ k T U) (hM0 : 0 ≤ M)
    (hTM : ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m T y‖ ≤ M) :
    ‖(∫ y in Γ, T y (Q y • n y) ∂μHE[d - 1]) -
      ∑ j ∈ s, w j • T (node j) (Q (node j) • n (node j))‖ ≤
      (q : ℝ) * (p : ℝ) * (d : ℝ) * C * M * h ^ r := by
  let ep : Fin p → EuclideanSpace ℝ (Fin p) := fun γ ↦ EuclideanSpace.single γ 1
  let eq_vec : Fin q → EuclideanSpace ℝ (Fin q) := fun α ↦ EuclideanSpace.single α 1
  let ev : Fin q × Fin p →
      ((EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)) →L[ℝ] ℝ) :=
    fun idx ↦ (EuclideanSpace.proj idx.1).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q)) (ep idx.2))
  let emb : Fin q × Fin p → (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
    fun idx ↦ (EuclideanSpace.proj idx.2).smulRight (eq_vec idx.1)
  have hframe : ∀ B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q),
      B = ∑ idx : Fin q × Fin p, (ev idx B) • emb idx := by
    intro B; ext v α
    change B v α = EuclideanSpace.proj α ((∑ idx : Fin q × Fin p, (ev idx B) • emb idx) v)
    rw [sum_apply, _root_.map_sum (EuclideanSpace.proj α), Fintype.sum_prod_type]
    conv_lhs =>
      rw [euclid_basis_expand v, _root_.map_sum]
      change EuclideanSpace.proj α (∑ γ : Fin p, B ((v γ) • ep γ))
      rw [_root_.map_sum (EuclideanSpace.proj α)]
    simp only [ev, emb, eq_vec, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      EuclideanSpace.coe_proj, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.single_apply,
      smul_eq_mul, map_smul]
    rw [Finset.sum_eq_single α
      (fun α' _ hne ↦ Finset.sum_eq_zero fun γ _ ↦ by simp [hne.symm])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hev : ∀ idx : Fin q × Fin p, ‖ev idx‖ ≤ 1 := fun idx ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      EuclideanSpace.coe_proj, Real.norm_eq_abs, one_mul]
    have h1 : |B (ep idx.2) idx.1| ≤ ‖B (ep idx.2)‖ := by
      simpa using PiLp.norm_apply_le (B (ep idx.2)) idx.1
    have h2 : ‖ep idx.2‖ ≤ 1 := by simp [ep, PiLp.norm_single]
    calc |B (ep idx.2) idx.1| ≤ ‖B‖ * ‖ep idx.2‖ := h1.trans (B.le_opNorm _)
      _ ≤ ‖B‖ * 1 := by gcongr
      _ = ‖B‖ := mul_one _
  have hemb : ∀ idx : Fin q × Fin p, ‖emb idx‖ ≤ 1 := fun idx ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [emb, eq_vec, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
      norm_smul, Real.norm_eq_abs, one_mul]
    exact (mul_le_mul (by simpa using PiLp.norm_apply_le v idx.2)
      (by simp [PiLp.norm_single] : ‖EuclideanSpace.single idx.1 (1 : ℝ)‖ ≤ 1)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have h := norm_integral_sub_sum_clm_frame_le ev emb hframe hev hemb
    hq hU hΓ_meas hΓK hKU hint hT hM0 hTM
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h; linarith

/-- Flipped operator-valued kernel quadrature bound for spatial Fréchet derivatives
$T : \mathbb{R}^d \to (\mathbb{R}^p \to_L (\mathbb{R}^d \to_L \mathbb{R}^q))$ (such as
$y \mapsto D_x G(x, y)$, whose first linear argument is the spatial direction and second linear
argument is the force vector $Q(y)\,n(y)$), with error bound
$q \cdot p \cdot d \cdot C \cdot M \cdot h^r$. -/
theorem norm_integral_sub_sum_flip_clm_le_of_isForceQuadratureOrder
    {d p q : ℕ} {ι : Type*} {Γ K U : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {k : ℕ} {r C h M : ℝ}
    {s : Finset ι} {w : ι → ℝ} {node : ι → EuclideanSpace ℝ (Fin d)}
    {T : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q)))}
    (hq : IsForceQuadratureOrder Γ K U Q n k r C h s w node)
    (hU : IsOpen U) (hΓ_meas : MeasurableSet Γ) (hΓK : Γ ⊆ K) (hKU : K ⊆ U)
    (hint : IntegrableOn (fun y ↦ Q y • n y) Γ μHE[d - 1])
    (hT : ContDiffOn ℝ k T U) (hM0 : 0 ≤ M)
    (hTM : ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m T y‖ ≤ M) :
    ‖(∫ y in Γ, (T y).flip (Q y • n y) ∂μHE[d - 1]) -
      ∑ j ∈ s, w j • (T (node j)).flip (Q (node j) • n (node j))‖ ≤
      (q : ℝ) * (p : ℝ) * (d : ℝ) * C * M * h ^ r := by
  let fl := ContinuousLinearMap.flipₗᵢ ℝ
    (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin q))
  have hfl_M : ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun y ↦ fl (T y)) y‖ ≤ M := fun m hm y hy ↦ by
    rw [show (fun y ↦ fl (T y)) = fl ∘ T from rfl, fl.norm_iteratedFDeriv_comp_left T y m]
    exact hTM m hm y hy
  exact norm_integral_sub_sum_clm_clm_le_of_isForceQuadratureOrder
    hq hU hΓ_meas hΓK hKU hint (fl.contDiff.comp_contDiffOn hT) hM0 hfl_M

private lemma integrableOn_iUnion_of_ae_const {d m k : ℕ}
    {Γ_p : Set (EuclideanSpace ℝ (Fin d))} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Γ_p) (hE_comp : ∀ j, IsCompact (E j)) (hE_fin : ∀ j, μHE[k] (E j) < ⊤)
    (hcover : (⋃ j : Fin m, E j) = Γ_p)
    (hn : ∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin d), ∀ᵐ y ∂(μHE[k]).restrict (E j), n y = nj) :
    IntegrableOn (fun y ↦ f y • n y) Γ_p μHE[k] := by
  rw [← hcover, integrableOn_finite_iUnion]; intro j
  obtain ⟨nj, hnj⟩ := hn j
  have hsub : E j ⊆ Γ_p := hcover ▸ subset_iUnion E j
  have hc : ContinuousOn (fun y ↦ f y • nj) (E j) :=
    (hf.mono hsub).smul (continuousOn_const : ContinuousOn (fun _ ↦ nj) (E j))
  refine (hc.integrableOn_of_subset_isCompact (hE_comp j) (hE_comp j).isClosed.measurableSet
    Subset.rfl (hE_fin j).ne).congr_fun_ae ?_
  filter_upwards [hnj] with y hy; rw [hy]

/-- Surface integrability of $y \mapsto Q(y)\,n(y)$ on a 2D polygon $\Gamma_p$ when $Q$ is
continuous on $\Gamma_p$ and $n$ is $\mu_{\mathrm{HE}}^1$-almost everywhere constant on each
polygon edge. -/
theorem integrableOn_polygon_of_ae_const {m : ℕ} {Γ_p : Set (EuclideanSpace ℝ (Fin 2))}
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ} {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQ : ContinuousOn Q Γ_p) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hcover : (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p)
    (hn : ∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2),
      ∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj) :
    IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[1] :=
  integrableOn_iUnion_of_ae_const hQ (fun _ ↦ isCompact_segment_euclid _ _)
    (fun _ ↦ euclideanHausdorffMeasure_one_segment_lt_top _ _) hcover hn

/-- Surface integrability of $y \mapsto Q(y)\,n(y)$ on a 3D triangulated surface $\Gamma_p$ when
$Q$ is continuous on $\Gamma_p$ and $n$ is $\mu_{\mathrm{HE}}^2$-almost everywhere constant on each
triangular element. -/
theorem integrableOn_triangulation_of_ae_const {m : ℕ} {Γ_p : Set (EuclideanSpace ℝ (Fin 3))}
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hQ : ContinuousOn Q Γ_p) (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
    (hcover : (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p)
    (hn : ∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3),
      ∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj) :
    IntegrableOn (fun y ↦ Q y • n y) Γ_p μHE[2] :=
  integrableOn_iUnion_of_ae_const hQ (fun _ ↦ isCompact_triangleElem _ _ _)
    (fun _ ↦ euclideanHausdorffMeasure_two_triangleElem_lt_top _ _ _) hcover hn

private lemma norm_facet_vector_quadrature_le {d m k : ℕ}
    {Γ_p : Set (EuclideanSpace ℝ (Fin d))} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w B : Fin m → ℝ} {node : Fin m → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f Γ_p) (hE_comp : ∀ j, IsCompact (E j)) (hE_fin : ∀ j, μHE[k] (E j) < ⊤)
    (hcover : (⋃ j : Fin m, E j) = Γ_p) (hdisj : Pairwise fun i j : Fin m ↦ μHE[k] (E i ∩ E j) = 0)
    (hn : ∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin d),
      ‖nj‖ ≤ 1 ∧ n (node j) = nj ∧ ∀ᵐ y ∂(μHE[k]).restrict (E j), n y = nj)
    (herr : ∀ j : Fin m, |(∫ y in E j, f y ∂μHE[k]) - w j * f (node j)| ≤ B j) :
    ‖(∫ y in Γ_p, f y • n y ∂μHE[k]) - ∑ j : Fin m, (w j * f (node j)) • n (node j)‖ ≤
      ∑ j : Fin m, B j := by
  choose nj hnj_norm hnj_node hnj_ae using hn
  have hint : IntegrableOn (fun y ↦ f y • n y) (⋃ j : Fin m, E j) μHE[k] := hcover ▸
    integrableOn_iUnion_of_ae_const hf hE_comp hE_fin hcover fun j ↦ ⟨nj j, hnj_ae j⟩
  have hdecomp : ∫ y in Γ_p, f y • n y ∂μHE[k] =
      ∑ j : Fin m, (∫ y in E j, f y ∂μHE[k]) • nj j := by
    rw [← hcover, integral_iUnion_ae
      (fun j ↦ (hE_comp j).isClosed.measurableSet.nullMeasurableSet) hdisj hint, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hae : (fun y ↦ f y • n y) =ᵐ[(μHE[k]).restrict (E j)] fun y ↦ f y • nj j := by
      filter_upwards [hnj_ae j] with y hy; rw [hy]
    rw [integral_congr_ae hae, integral_smul_const]
  rw [hdecomp, Finset.sum_congr rfl fun j _ ↦ show (w j * f (node j)) • n (node j) =
    (w j * f (node j)) • nj j by rw [hnj_node j], ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hnj_norm j) (abs_nonneg _)).trans
    ((mul_one _).trans_le (herr j))

private lemma norm_iteratedFDeriv_two_mul_le_of_isOpen {d : ℕ}
    {U Γ_p : Set (EuclideanSpace ℝ (Fin d))} {g Q : EuclideanSpace ℝ (Fin d) → ℝ} {M KQ : ℝ}
    (hU : IsOpen U) (hΓU : Γ_p ⊆ U) (hg : ContDiffOn ℝ 2 g U) (hQ : ContDiffOn ℝ 2 Q U)
    (hM0 : 0 ≤ M) (hgM : ∀ m ≤ 2, ∀ y ∈ Γ_p, ‖iteratedFDeriv ℝ m g y‖ ≤ M)
    (hQK : ∀ m ≤ 2, ∀ y ∈ Γ_p, ‖iteratedFDeriv ℝ m Q y‖ ≤ KQ) :
    ∀ y ∈ Γ_p, ‖iteratedFDeriv ℝ 2 (fun z ↦ g z * Q z) y‖ ≤ 4 * KQ * M := by
  intro y hy
  have hyU : y ∈ U := hΓU hy
  have hle := norm_iteratedFDerivWithin_mul_le hg hQ hU.uniqueDiffOn hyU
    (le_rfl : ((2 : ℕ) : WithTop ℕ∞) ≤ 2)
  rw [iteratedFDerivWithin_of_isOpen 2 hU hyU] at hle; refine hle.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedFDerivWithin_of_isOpen _ hU hyU]
  have hp0 := mul_le_mul (hgM 0 (by omega) y hy) (hQK 2 (by omega) y hy) (norm_nonneg _) hM0
  have hp1 := mul_le_mul (hgM 1 (by omega) y hy) (hQK 1 (by omega) y hy) (norm_nonneg _) hM0
  have hp2 := mul_le_mul (hgM 2 (by omega) y hy) (hQK 0 (by omega) y hy) (norm_nonneg _) hM0
  have hc0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
  have hc1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  rw [hc0, hc1, hc2]; linarith

/-- **2D polygon composite midpoint bridge to `IsForceQuadratureOrder` ($r = 2$)**: for any open
$U \subseteq \mathbb{R}^2$, compact contour $\Gamma_p \subseteq U$, and $Q \in C^2(U)$, there
exists a constant $C > 0$ depending only on $(\Gamma_p, U, Q)$ such that every closed polygonal
partition of $\Gamma_p$ and every facetwise-constant unit/bounded normal field $n$ satisfies
`IsForceQuadratureOrder` with smoothness $k = 2$ and convergence order $r = 2$. -/
theorem exists_isForceQuadratureOrder_polygonMidpoint
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 2))} {Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) :
    ∃ C > 0, ∀ (m : ℕ) (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
      (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 →
      (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩
          segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 2),
        ‖nj‖ ≤ 1 ∧ n ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) = nj ∧
          (∀ᵐ y ∂(μHE[1]).restrict (segment ℝ (x j.castSucc) (x j.succ)), n y = nj)) →
      IsForceQuadratureOrder Γ_p Γ_p U Q n 2 2 C (polygonMeshSize hm x)
        (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)
        (fun j : Fin m ↦ (1 / 2 : ℝ) • (x j.castSucc + x j.succ)) := by
  obtain ⟨KQ, hKQ0, hQK⟩ := exists_uniform_iteratedFDeriv_bound_force hU hΓ_comp hΓU hQ
  refine ⟨(1 / 6 : ℝ) * KQ * (μHE[1] Γ_p).toReal + 1, ?_, fun m hm x n _ hcover hdisj hn ↦ ?_⟩
  · have hlen : 0 ≤ (μHE[1] Γ_p).toReal := ENNReal.toReal_nonneg; positivity
  · rw [isForceQuadratureOrder_def]
    let seg : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ segment ℝ (x i.castSucc) (x i.succ)
    refine ⟨polygonMeshSize_nonneg hm x, fun j _ ↦ ?_, fun g M hg hM0 hgM ↦ ?_⟩
    · rw [← hcover]
      refine mem_iUnion.mpr ⟨j, segment_eq_image' ℝ (x j.castSucc) (x j.succ) ▸
        ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    · let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g y * Q y
      have hf_cd : ContDiffOn ℝ 2 f U := hg.mul hQ
      have hf_K := norm_iteratedFDeriv_two_mul_le_of_isOpen hU hΓU hg hQ hM0 hgM hQK
      have hsub : ∀ j : Fin m, seg j ⊆ Γ_p := fun j ↦ hcover ▸ subset_iUnion seg j
      have hvec := norm_facet_vector_quadrature_le (hf_cd.continuousOn.mono hΓU)
        (fun _ ↦ isCompact_segment_euclid _ _)
        (fun _ ↦ euclideanHausdorffMeasure_one_segment_lt_top _ _) hcover hdisj hn
        fun j ↦ abs_integral_segment_sub_midpoint_le hU hf_cd ((hsub j).trans hΓU)
          fun y hy ↦ hf_K y (hsub j hy)
      simp only [f, ← mul_assoc] at hvec
      rw [show (polygonMeshSize hm x) ^ (2 : ℝ) = polygonMeshSize hm x ^ (2 : ℕ) by norm_cast]
      refine hvec.trans ?_
      calc ∑ j : Fin m, (4 * KQ * M) * ‖x j.succ - x j.castSucc‖ ^ 3 / 24
          = ((1 / 6 : ℝ) * KQ * M) *
              ∑ j : Fin m, ‖x j.succ - x j.castSucc‖ * ‖x j.succ - x j.castSucc‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ((1 / 6 : ℝ) * KQ * M) * (∑ j : Fin m, ‖x j.succ - x j.castSucc‖) *
              polygonMeshSize hm x ^ 2 :=
            sum_weighted_sq_le_force (by positivity) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
              (norm_sub_le_polygonMeshSize hm x)
        _ = ((1 / 6 : ℝ) * KQ * (μHE[1] Γ_p).toReal) * M * polygonMeshSize hm x ^ 2 := by
            rw [← toReal_euclideanHausdorffMeasure_one_iUnion_segment x hcover hdisj]; ring
        _ ≤ ((1 / 6 : ℝ) * KQ * (μHE[1] Γ_p).toReal + 1) * M * polygonMeshSize hm x ^ 2 := by
            nlinarith [mul_nonneg hM0 (sq_nonneg (polygonMeshSize hm x))]

/-- **3D triangulation composite centroid bridge to `IsForceQuadratureOrder` ($r = 2$)**: for any
open $U \subseteq \mathbb{R}^3$, compact surface $\Gamma_p \subseteq U$, and $Q \in C^2(U)$, there
exists a constant $C > 0$ depending only on $(\Gamma_p, U, Q)$ such that every triangulation of
$\Gamma_p$ and every facetwise-constant unit/bounded normal field $n$ satisfies
`IsForceQuadratureOrder` with smoothness $k = 2$ and convergence order $r = 2$. -/
theorem exists_isForceQuadratureOrder_triangleCentroid
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 3))} {Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hQ : ContDiffOn ℝ 2 Q U) :
    ∃ C > 0, ∀ (m : ℕ) (hm : 0 < m) (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩
          triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      (∀ j : Fin m, ∃ nj : EuclideanSpace ℝ (Fin 3),
        ‖nj‖ ≤ 1 ∧ n (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) = nj ∧
          (∀ᵐ y ∂(μHE[2]).restrict (triangleElem (v₁ j) (v₂ j) (v₃ j)), n y = nj)) →
      IsForceQuadratureOrder Γ_p Γ_p U Q n 2 2 C (triangulationMeshSize hm v₁ v₂ v₃)
        (Finset.univ : Finset (Fin m))
        (fun j : Fin m ↦ triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2)
        (fun j : Fin m ↦ triangleCentroid (v₁ j) (v₂ j) (v₃ j)) := by
  obtain ⟨KQ, hKQ0, hQK⟩ := exists_uniform_iteratedFDeriv_bound_force hU hΓ_comp hΓU hQ
  refine ⟨2 * KQ * (μHE[2] Γ_p).toReal + 1, ?_, fun m hm v₁ v₂ v₃ n hcover hdisj hn ↦ ?_⟩
  · have harea : 0 ≤ (μHE[2] Γ_p).toReal := ENNReal.toReal_nonneg; positivity
  · rw [isForceQuadratureOrder_def]
    let tri : Fin m → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ triangleElem (v₁ i) (v₂ i) (v₃ i)
    refine ⟨triangulationMeshSize_nonneg hm v₁ v₂ v₃, fun j _ ↦ ?_, fun g M hg hM0 hgM ↦ ?_⟩
    · rw [← hcover]; exact mem_iUnion.mpr ⟨j, triangleCentroid_mem_triangleElem _ _ _⟩
    · let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g y * Q y
      have hf_cd : ContDiffOn ℝ 2 f U := hg.mul hQ
      have hf_K := norm_iteratedFDeriv_two_mul_le_of_isOpen hU hΓU hg hQ hM0 hgM hQK
      have hsub : ∀ j : Fin m, tri j ⊆ Γ_p := fun j ↦ hcover ▸ subset_iUnion tri j
      have hvec := norm_facet_vector_quadrature_le (hf_cd.continuousOn.mono hΓU)
        (fun _ ↦ isCompact_triangleElem _ _ _)
        (fun _ ↦ euclideanHausdorffMeasure_two_triangleElem_lt_top _ _ _) hcover hdisj hn
        fun j ↦ abs_integral_triangleElem_sub_centroid_le hU hf_cd ((hsub j).trans hΓU)
          fun y hy ↦ hf_K y (hsub j hy)
      simp only [f, ← mul_assoc] at hvec
      rw [show (triangulationMeshSize hm v₁ v₂ v₃) ^ (2 : ℝ) =
        triangulationMeshSize hm v₁ v₂ v₃ ^ (2 : ℕ) by norm_cast]
      refine hvec.trans ?_
      calc ∑ j : Fin m, triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 4 * 4 * KQ * M *
              Metric.diam (tri j) ^ 2
          = (2 * KQ * M) * ∑ j : Fin m, (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) *
              Metric.diam (tri j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 * KQ * M) * (∑ j : Fin m, triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) *
              triangulationMeshSize hm v₁ v₂ v₃ ^ 2 :=
            sum_weighted_sq_le_force (by positivity)
              (fun _ ↦ div_nonneg (triangleAreaDouble_nonneg _ _ _) zero_le_two)
              (fun _ ↦ Metric.diam_nonneg) (diam_le_triangulationMeshSize hm v₁ v₂ v₃)
        _ = (2 * KQ * (μHE[2] Γ_p).toReal) * M * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
            rw [← toReal_euclideanHausdorffMeasure_two_iUnion_triangleElem v₁ v₂ v₃ hcover hdisj]
            ring
        _ ≤ (2 * KQ * (μHE[2] Γ_p).toReal + 1) * M * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
            nlinarith [mul_nonneg hM0 (sq_nonneg (triangulationMeshSize hm v₁ v₂ v₃))]

end Papers.arxiv_2410_10436
