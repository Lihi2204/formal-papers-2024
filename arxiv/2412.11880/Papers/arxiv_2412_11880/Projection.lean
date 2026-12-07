module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v3 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.ChambollePock

/-!
# Projections Involving Primal and Dual Solution Sets in EFPR Duality

Formalization of Section 8 of `arXiv:2412.11880v3` (`arxivFinal.tex`, October 28, 2025):
Hilbert-space nearest-point projections and resolvent evaluations involving the primal solution set
$Z$ and dual solution set $K$ for paramonotone composite monotone inclusions, together with
closure-free specializations and preconditioned Chambolle–Pock fixed-point projections in the
scaled-isometry regime $\sigma \tau L L^* = \mathrm{Id}_Y$.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Hilbert-space nearest-point projection calculus for orthogonal convex sums**:
  `nearestPointProj_vadd`, `isClosed_smul_of_nonempty`, `isClosed_add_of_orthogonal`,
  `convex_add_of_convex`, `nearestPointProj_add_of_orthogonal`.
- **General paramonotone projections and resolvent evaluations**:
  `isClosed_sub_smul_closure_adjoint_dualSol_of_mem`,
  `isClosed_sub_smul_closure_adjoint_dualSol`,
  `convex_sub_smul_closure_adjoint_dualSol`,
  `nearestPointProj_sub_smul_closure_adjoint_dualSol`,
  `nearestPointProj_sub_smul_closure_adjoint_dualSol_of_sub_orthogonal`,
  `nearestPointProj_sub_smul_closure_adjoint_dualSol_of_orthogonal_sub`,
  `resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol`,
  `resolvent_nearestPointProj_sub_smul_closure_of_sub_orthogonal`,
  `resolvent_nearestPointProj_sub_smul_closure_of_inter_ker_nonempty`.
- **Scaled-isometry regime ($\sigma \tau L L^* = \mathrm{Id}_Y$) and $\mathbf{M}$-projection onto
  Chambolle–Pock fixed points**:
  `closure_image_adjoint_dualSol_of_scaledIso`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso_of_mem`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso_all`,
  `convex_sub_smul_adjoint_dualSol`,
  `nearestPointProj_sub_smul_adjoint_dualSol_eq_add`,
  `nearestPointProj_sub_smul_adjoint_dualSol_of_sub_orthogonal`,
  `nearestPointProj_sub_smul_adjoint_dualSol_of_orthogonal_sub`,
  `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_mem_dualSol`,
  `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_sub_orthogonal`,
  `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_inter_ker_nonempty`,
  `chambollePockMetricProj`, `nearestPointProj_fixedPoints_bclnReducedOp_initial`,
  `chambollePockMetricProj_eq_bclnInvAdd`, `chambollePockMetricProj_mem_fixedPoints`,
  `metricNorm_sub_chambollePockMetricProj_eq_metricInfDist`,
  `eq_chambollePockMetricProj_of_metricNorm_eq_metricInfDist`,
  `existsUnique_fixedPoint_metricNorm_eq_metricInfDist`.
- **Planar-to-line non-vacuity benchmark**:
  `planarFirstCoordCLM`, `scaledIso_planarFirstCoordCLM`, `gukeshwon_planar_to_line_benchmark`.

## Source correspondence

Formalizes Section 8 (`\label{s:projsols}`, lines 1790–2080) of `arXiv:2412.11880v3`
(`arxivFinal.tex`, October 28, 2025):
- Orthogonal convex sum calculus (`[BC2017, Proposition 29.6]`): `nearestPointProj_vadd`,
  `isClosed_smul_of_nonempty`, `isClosed_add_of_orthogonal`, `convex_add_of_convex`,
  `nearestPointProj_add_of_orthogonal`.
- Subsection 8.1: `isClosed_sub_smul_closure_adjoint_dualSol_of_mem`,
  `isClosed_sub_smul_closure_adjoint_dualSol`,
  `convex_sub_smul_closure_adjoint_dualSol`, `nearestPointProj_sub_smul_closure_adjoint_dualSol`,
  `nearestPointProj_sub_smul_closure_adjoint_dualSol_of_sub_orthogonal`,
  `nearestPointProj_sub_smul_closure_adjoint_dualSol_of_orthogonal_sub`.
- Subsection 8.1: `resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol`,
  `resolvent_nearestPointProj_sub_smul_closure_of_sub_orthogonal`,
  `resolvent_nearestPointProj_sub_smul_closure_of_inter_ker_nonempty`.
- Subsection 8.2: `closure_image_adjoint_dualSol_of_scaledIso`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso_of_mem`,
  `isClosed_sub_smul_adjoint_dualSol_of_scaledIso_all`,
  `convex_sub_smul_adjoint_dualSol`,
  `nearestPointProj_sub_smul_adjoint_dualSol_eq_add`,
  `nearestPointProj_sub_smul_adjoint_dualSol_of_sub_orthogonal`,
  `nearestPointProj_sub_smul_adjoint_dualSol_of_orthogonal_sub`.
- Subsection 8.2: `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_mem_dualSol`,
  `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_sub_orthogonal`,
  `resolvent_nearestPointProj_sub_smul_of_scaledIso_of_inter_ker_nonempty`.
- Subsection 8.2: `chambollePockMetricProj`,
  `nearestPointProj_fixedPoints_bclnReducedOp_initial`,
  `chambollePockMetricProj_eq_bclnInvAdd`, `chambollePockMetricProj_mem_fixedPoints`,
  `metricNorm_sub_chambollePockMetricProj_eq_metricInfDist`,
  `eq_chambollePockMetricProj_of_metricNorm_eq_metricInfDist`,
  `existsUnique_fixedPoint_metricNorm_eq_metricInfDist`,
  `gukeshwon_planar_to_line_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open Filter MonotoneOperator Set Submodule Topology
open scoped InnerProductSpace Pointwise

/-! ### Nearest-Point Projection Calculus and Orthogonal Convex Sums -/

section NormedAddCommGroupHelpers

variable {X : Type*} [NormedAddCommGroup X]

private lemma isClosed_vadd_of_isClosed (a : X) {S : Set X} (hS : IsClosed S) :
    IsClosed (a +ᵥ S) := by
  have heq : a +ᵥ S = (fun y : X ↦ -a + y) ⁻¹' S := by
    ext y
    simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
    exact ⟨fun ⟨s, hs, h⟩ ↦ by rwa [← h, neg_add_cancel_left],
      fun hy ↦ ⟨-a + y, hy, add_neg_cancel_left a y⟩⟩
  rw [heq]
  exact hS.preimage (continuous_const.add continuous_id)

/-- For any nonempty closed subset $S$ of a real normed space and any scalar $\rho \in \mathbb{R}$
(including $\rho = 0$, where $0 \cdot S = \{0\}$), the scaled set $\rho \cdot S$ is closed. -/
theorem isClosed_smul_of_nonempty [NormedSpace ℝ X] {S : Set X} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (ρ : ℝ) : IsClosed (ρ • S) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · rw [zero_smul_set hS_ne]
    exact isClosed_singleton
  · have heq : ρ • S = (fun x : X ↦ ρ⁻¹ • x) ⁻¹' S := by
      ext x
      simp only [mem_smul_set, mem_preimage]
      exact ⟨fun ⟨s, hs, h⟩ ↦ by rwa [← h, inv_smul_smul₀ hρ],
        fun hx ↦ ⟨ρ⁻¹ • x, hx, smul_inv_smul₀ hρ x⟩⟩
    rw [heq]
    exact hS_closed.preimage (continuous_const_smul ρ⁻¹)

end NormedAddCommGroupHelpers

section ConvexSumHelper

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The Minkowski sum of two convex subsets of a real module is convex. -/
theorem convex_add_of_convex {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    Convex ℝ (C + D) :=
  hC.add hD

private lemma sub_smul_eq_vadd_add {S T : Set X} (z₀ w₀ : X) (ρ : ℝ) :
    S - ρ • T = (z₀ - ρ • w₀) +ᵥ (((-z₀) +ᵥ S) + ((ρ • w₀) +ᵥ ((-ρ) • T))) := by
  ext x
  simp only [Set.mem_sub, mem_smul_set, mem_vadd_set, Set.mem_add]
  constructor
  · rintro ⟨s, hs, _, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨(-z₀ + s) + (ρ • w₀ + (-ρ) • t),
      ⟨-z₀ + s, ⟨s, hs, rfl⟩, ρ • w₀ + (-ρ) • t, ⟨(-ρ) • t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change (z₀ - ρ • w₀) + ((-z₀ + s) + (ρ • w₀ + (-ρ) • t)) = s - ρ • t
    rw [neg_smul]
    abel
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, _, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨s, hs, ρ • t, ⟨t, ht, rfl⟩, ?_⟩
    change s - ρ • t = (z₀ - ρ • w₀) + ((-z₀ + s) + (ρ • w₀ + (-ρ) • t))
    rw [neg_smul]
    abel

end ConvexSumHelper

section OrthogonalProjectionCalculus

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Translation equivariance of `Metric.nearestPointProj` on a nonempty closed convex subset of a
real Hilbert space: $P_{a + S}(x) = a + P_S(x - a)$. -/
theorem nearestPointProj_vadd {S : Set X} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (a x : X) :
    Metric.nearestPointProj (a +ᵥ S) x = a + Metric.nearestPointProj S (x - a) := by
  have haS_ne : (a +ᵥ S).Nonempty := hS_ne.vadd_set
  have haS_closed : IsClosed (a +ᵥ S) := isClosed_vadd_of_isClosed a hS_closed
  have haS_conv : Convex ℝ (a +ᵥ S) := hS_conv.vadd a
  have hx_unp : x ∈ Metric.unpSet (a +ᵥ S) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex haS_ne haS_closed haS_conv]; trivial
  have hxa_unp : x - a ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  set p : X := Metric.nearestPointProj S (x - a)
  obtain ⟨hp_mem, hp_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hxa_unp)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hx_unp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero haS_conv]
  refine ⟨⟨p, hp_mem, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hsub1 : x - (a + p) = (x - a) - p := by abel
  have hsub2 : (a + q) - (a + p) = q - p := by abel
  change ⟪x - (a + p), (a + q) - (a + p)⟫_ℝ ≤ 0
  rw [hsub1, hsub2]
  exact hp_vi q hq

/-- If $C$ and $D$ are closed subsets of a real Hilbert space that are mutually orthogonal
($\langle c, d \rangle = 0$ for all $c \in C$ and $d \in D$), then the Minkowski sum $C + D$ is
closed. -/
theorem isClosed_add_of_orthogonal {C D : Set X} (hC_closed : IsClosed C)
    (hD_closed : IsClosed D) (horth : ∀ c ∈ C, ∀ d ∈ D, ⟪c, d⟫_ℝ = 0) :
    IsClosed (C + D) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hw
  have hex : ∀ n, ∃ p : X × X, p.1 ∈ C ∧ p.2 ∈ D ∧ p.1 + p.2 = u n := fun n ↦ by
    obtain ⟨c, hc, d, hd, hcd⟩ := Set.mem_add.mp (hu n)
    exact ⟨(c, d), hc, hd, hcd⟩
  choose p hpC hpD hpu using hex
  set c : ℕ → X := fun n ↦ (p n).1
  set d : ℕ → X := fun n ↦ (p n).2
  have hpyth : ∀ n m : ℕ, ‖c n - c m‖ ^ 2 + ‖d n - d m‖ ^ 2 = ‖u n - u m‖ ^ 2 := fun n m ↦ by
    have hinner : ⟪c n - c m, d n - d m⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        horth (c n) (hpC n) (d n) (hpD n), horth (c n) (hpC n) (d m) (hpD m),
        horth (c m) (hpC m) (d n) (hpD n), horth (c m) (hpC m) (d m) (hpD m)]
      ring
    have hsum : u n - u m = (c n - c m) + (d n - d m) := by
      rw [← hpu n, ← hpu m]; dsimp only [c, d]; abel
    rw [hsum, norm_add_sq_real, hinner]
    ring
  have hu_cauchy : CauchySeq u := hw.cauchySeq
  have hc_cauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hsq : ‖c n - c m‖ ^ 2 ≤ ‖u n - u m‖ ^ 2 := by
      linarith [hpyth n m, sq_nonneg ‖d n - d m‖]
    have hle : ‖c n - c m‖ ≤ ‖u n - u m‖ := by
      nlinarith [norm_nonneg (c n - c m), norm_nonneg (u n - u m)]
    rw [dist_eq_norm]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
  have hd_cauchy : CauchySeq d := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hsq : ‖d n - d m‖ ^ 2 ≤ ‖u n - u m‖ ^ 2 := by
      linarith [hpyth n m, sq_nonneg ‖c n - c m‖]
    have hle : ‖d n - d m‖ ≤ ‖u n - u m‖ := by
      nlinarith [norm_nonneg (d n - d m), norm_nonneg (u n - u m)]
    rw [dist_eq_norm]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn m hm)
  obtain ⟨cLim, hc_lim⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  obtain ⟨dLim, hd_lim⟩ := cauchySeq_tendsto_of_complete hd_cauchy
  have hc_mem : cLim ∈ C := hC_closed.mem_of_tendsto hc_lim (Eventually.of_forall hpC)
  have hd_mem : dLim ∈ D := hD_closed.mem_of_tendsto hd_lim (Eventually.of_forall hpD)
  have hcd_lim : Tendsto (fun n ↦ c n + d n) atTop (𝓝 (cLim + dLim)) := hc_lim.add hd_lim
  have hcd_eq : (fun n ↦ c n + d n) = u := funext hpu
  rw [hcd_eq] at hcd_lim
  have hw_eq : w = cLim + dLim := tendsto_nhds_unique hw hcd_lim
  rw [hw_eq]
  exact Set.add_mem_add hc_mem hd_mem

/-- Nearest-point projection onto an orthogonal sum of nonempty closed convex sets in a real
Hilbert space: if $C \perp D$, then $P_{C + D}(x) = P_C(x) + P_D(x)$. -/
theorem nearestPointProj_add_of_orthogonal {C D : Set X} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (horth : ∀ c ∈ C, ∀ d ∈ D, ⟪c, d⟫_ℝ = 0) (x : X) :
    Metric.nearestPointProj (C + D) x =
      Metric.nearestPointProj C x + Metric.nearestPointProj D x := by
  have hCD_ne : (C + D).Nonempty := hC_ne.add hD_ne
  have hCD_closed : IsClosed (C + D) := isClosed_add_of_orthogonal hC_closed hD_closed horth
  have hCD_conv : Convex ℝ (C + D) := hC_conv.add hD_conv
  have hxCD_unp : x ∈ Metric.unpSet (C + D) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hCD_ne hCD_closed hCD_conv]; trivial
  have hxC_unp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hxD_unp : x ∈ Metric.unpSet D := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hD_ne hD_closed hD_conv]; trivial
  set p : X := Metric.nearestPointProj C x
  set q : X := Metric.nearestPointProj D x
  obtain ⟨hp_mem, hp_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hxC_unp)
  obtain ⟨hq_mem, hq_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hD_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hxD_unp)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hxCD_unp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hCD_conv]
  refine ⟨Set.add_mem_add hp_mem hq_mem, ?_⟩
  rintro _ ⟨c, hc, d, hd, rfl⟩
  have hq_c : ⟪q, c - p⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_comm c q, horth c hc q hq_mem,
      real_inner_comm p q, horth p hp_mem q hq_mem, sub_zero]
  have hp_d : ⟪p, d - q⟫_ℝ = 0 := by
    rw [inner_sub_right, horth p hp_mem d hd, horth p hp_mem q hq_mem, sub_zero]
  have hdecomp : ⟪x - (p + q), (c + d) - (p + q)⟫_ℝ =
      ⟪x - p, c - p⟫_ℝ - ⟪q, c - p⟫_ℝ + ⟪x - q, d - q⟫_ℝ - ⟪p, d - q⟫_ℝ := by
    have h1 : (c + d) - (p + q) = (c - p) + (d - q) := by abel
    have h2 : x - (p + q) = (x - p) - q := by abel
    have h3 : x - (p + q) = (x - q) - p := by abel
    rw [h1, inner_add_right]
    conv_lhs =>
      arg 1
      rw [h2, inner_sub_left]
    conv_lhs =>
      arg 2
      rw [h3, inner_sub_left]
    ring
  rw [hdecomp, hq_c, hp_d]
  linarith [hp_vi c hc, hq_vi d hd]

end OrthogonalProjectionCalculus

/-! ### Subsection 8.1: The General Paramonotone Case -/

section GeneralParamonotone

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma inner_sub_smul_closure_adjoint_dualSol_eq_zero {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA : IsParamonotone A) (hB : IsParamonotone B)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B) (ρ : ℝ)
    {u : X} (hu : u ∈ (-z₀) +ᵥ primalSol A L B)
    {v : X} (hv : v ∈ (ρ • L.adjoint k₀) +ᵥ (-ρ) • closure (L.adjoint '' dualSol A L B)) :
    ⟪u, v⟫_ℝ = 0 := by
  obtain ⟨z, hz, rfl⟩ := mem_vadd_set.mp hu
  obtain ⟨w, ⟨q, hq_cl, rfl⟩, rfl⟩ := mem_vadd_set.mp hv
  change ⟪-z₀ + z, ρ • L.adjoint k₀ + (-ρ) • q⟫_ℝ = 0
  have h1 : -z₀ + z = z - z₀ := by abel
  have h2 : ρ • L.adjoint k₀ + (-ρ) • q = (-ρ) • (q - L.adjoint k₀) := by
    rw [neg_smul, neg_smul, smul_sub]
    abel
  rw [h1, h2, real_inner_smul_right]
  have hmem_z : z - z₀ ∈ (span ℝ (primalSol A L B - primalSol A L B)).topologicalClosure :=
    le_topologicalClosure _ (subset_span (Set.sub_mem_sub hz hz₀))
  have hsub_cl : closure (L.adjoint '' dualSol A L B) ⊆
      (L.adjoint k₀) +ᵥ ((span ℝ ((L.adjoint '' dualSol A L B) -
        (L.adjoint '' dualSol A L B))).topologicalClosure : Set X) := by
    refine closure_minimal (fun r hr ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := hr
      refine ⟨L.adjoint k - L.adjoint k₀,
        le_topologicalClosure _ (subset_span
          (Set.sub_mem_sub (mem_image_of_mem L.adjoint hk) (mem_image_of_mem L.adjoint hk₀))),
        ?_⟩
      change L.adjoint k₀ + (L.adjoint k - L.adjoint k₀) = L.adjoint k
      abel
    · exact isClosed_vadd_of_isClosed (L.adjoint k₀) (Submodule.isClosed_topologicalClosure _)
  obtain ⟨d, hd, hqd⟩ := mem_vadd_set.mp (hsub_cl hq_cl)
  have hq_sub : q - L.adjoint k₀ = d := by
    change L.adjoint k₀ + d = q at hqd
    rw [← hqd]
    abel
  rw [hq_sub, (inner_span_diff_eq_zero_of_isParamonotone hA hB).1 (z - z₀) hmem_z d hd, mul_zero]

/-- For maximally monotone paramonotone operators $A$ and $B$, any $(z_0, k_0) \in Z \times K$, and
any $\rho \in \mathbb{R}$, the set $Z - \rho \overline{L^* K}$ is closed in $X$. -/
theorem isClosed_sub_smul_closure_adjoint_dualSol_of_mem {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B) (ρ : ℝ) :
    IsClosed (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) := by
  rw [sub_smul_eq_vadd_add z₀ (L.adjoint k₀) ρ]
  have hC_closed : IsClosed ((-z₀) +ᵥ primalSol A L B) :=
    isClosed_vadd_of_isClosed (-z₀) (isClosed_primalSol_of_isParamonotone L hA_max hB_max
      hA_para hB_para)
  have hcl_ne : (closure (L.adjoint '' dualSol A L B)).Nonempty :=
    ⟨L.adjoint k₀, subset_closure (mem_image_of_mem L.adjoint hk₀)⟩
  have hD_closed : IsClosed ((ρ • L.adjoint k₀) +ᵥ (-ρ) • closure (L.adjoint '' dualSol A L B)) :=
    isClosed_vadd_of_isClosed (ρ • L.adjoint k₀)
      (isClosed_smul_of_nonempty hcl_ne isClosed_closure (-ρ))
  exact isClosed_vadd_of_isClosed (z₀ - ρ • L.adjoint k₀)
    (isClosed_add_of_orthogonal hC_closed hD_closed fun u hu v hv ↦
      inner_sub_smul_closure_adjoint_dualSol_eq_zero hA_para hB_para hz₀ hk₀ ρ hu hv)

/-- Unconditional closedness of $Z - \rho \overline{L^* K}$ for maximally monotone paramonotone
$A$ and $B$ and any $\rho \in \mathbb{R}$ (holding whether $Z \times K$ is nonempty or empty). -/
theorem isClosed_sub_smul_closure_adjoint_dualSol {A : X → Set X} (L : X →L[ℝ] Y)
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B) (ρ : ℝ) :
    IsClosed (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) := by
  rcases (primalSol A L B).eq_empty_or_nonempty with hZ | ⟨z₀, hz₀⟩
  · rw [hZ, empty_sub]
    exact isClosed_empty
  · obtain ⟨k₀, hk₀⟩ := nonempty_traverseK_iff.mpr hz₀
    exact isClosed_sub_smul_closure_adjoint_dualSol_of_mem hA_max hB_max hA_para hB_para hz₀
      (traverseK_subset_dualSol A L B z₀ hk₀) ρ

/-- Convexity of $Z - \rho \overline{L^* K}$ for maximally monotone $A$ and $B$ and any
$\rho \in \mathbb{R}$. -/
theorem convex_sub_smul_closure_adjoint_dualSol {A : X → Set X} (L : X →L[ℝ] Y)
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B) (ρ : ℝ) :
    Convex ℝ (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) :=
  (convex_primalSol L hA_max hB_max).sub
    (((convex_dualSol L hA_max hB_max).linear_image L.adjoint.toLinearMap).closure.smul ρ)

/-- Decomposition of the nearest-point projection onto $Z - \rho \overline{L^* K}$ for maximally
monotone paramonotone $A$ and $B$, $(z_0, k_0) \in Z \times K$, $x \in X$, and $\rho \in
\mathbb{R}$:
$P_{Z - \rho \overline{L^* K}}(x) = P_Z(x + \rho L^* k_0) + P_{-\rho \overline{L^* K}}(x - z_0)$. -/
theorem nearestPointProj_sub_smul_closure_adjoint_dualSol {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) (ρ : ℝ) :
    Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) +
        Metric.nearestPointProj ((-ρ) • closure (L.adjoint '' dualSol A L B)) (x - z₀) := by
  have hZ_ne : (primalSol A L B).Nonempty := ⟨z₀, hz₀⟩
  have hZ_closed : IsClosed (primalSol A L B) :=
    isClosed_primalSol_of_isParamonotone L hA_max hB_max hA_para hB_para
  have hZ_conv : Convex ℝ (primalSol A L B) := convex_primalSol L hA_max hB_max
  have hcl_ne : (closure (L.adjoint '' dualSol A L B)).Nonempty :=
    ⟨L.adjoint k₀, subset_closure (mem_image_of_mem L.adjoint hk₀)⟩
  have hcl_conv : Convex ℝ (closure (L.adjoint '' dualSol A L B)) :=
    ((convex_dualSol L hA_max hB_max).linear_image L.adjoint.toLinearMap).closure
  have hsmul_ne : ((-ρ) • closure (L.adjoint '' dualSol A L B)).Nonempty := hcl_ne.smul_set
  have hsmul_closed : IsClosed ((-ρ) • closure (L.adjoint '' dualSol A L B)) :=
    isClosed_smul_of_nonempty hcl_ne isClosed_closure (-ρ)
  have hsmul_conv : Convex ℝ ((-ρ) • closure (L.adjoint '' dualSol A L B)) := hcl_conv.smul (-ρ)
  set C : Set X := (-z₀) +ᵥ primalSol A L B
  set D : Set X := (ρ • L.adjoint k₀) +ᵥ ((-ρ) • closure (L.adjoint '' dualSol A L B))
  have hC_ne : C.Nonempty := hZ_ne.vadd_set
  have hC_closed : IsClosed C := isClosed_vadd_of_isClosed (-z₀) hZ_closed
  have hC_conv : Convex ℝ C := hZ_conv.vadd (-z₀)
  have hD_ne : D.Nonempty := hsmul_ne.vadd_set
  have hD_closed : IsClosed D := isClosed_vadd_of_isClosed (ρ • L.adjoint k₀) hsmul_closed
  have hD_conv : Convex ℝ D := hsmul_conv.vadd (ρ • L.adjoint k₀)
  have horth : ∀ u ∈ C, ∀ v ∈ D, ⟪u, v⟫_ℝ = 0 := fun u hu v hv ↦
    inner_sub_smul_closure_adjoint_dualSol_eq_zero hA_para hB_para hz₀ hk₀ ρ hu hv
  have hCD_closed : IsClosed (C + D) := isClosed_add_of_orthogonal hC_closed hD_closed horth
  have hdecomp : primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B) =
      (z₀ - ρ • L.adjoint k₀) +ᵥ (C + D) :=
    sub_smul_eq_vadd_add z₀ (L.adjoint k₀) ρ
  rw [hdecomp,
    nearestPointProj_vadd (hC_ne.add hD_ne) hCD_closed (hC_conv.add hD_conv)
      (z₀ - ρ • L.adjoint k₀) x,
    nearestPointProj_add_of_orthogonal hC_ne hC_closed hC_conv hD_ne hD_closed hD_conv horth,
    nearestPointProj_vadd hZ_ne hZ_closed hZ_conv (-z₀),
    nearestPointProj_vadd hsmul_ne hsmul_closed hsmul_conv (ρ • L.adjoint k₀)]
  have hx1 : x - (z₀ - ρ • L.adjoint k₀) - -z₀ = x + ρ • L.adjoint k₀ := by abel
  have hx2 : x - (z₀ - ρ • L.adjoint k₀) - ρ • L.adjoint k₀ = x - z₀ := by abel
  rw [hx1, hx2]
  abel

/-- Projection onto $Z - \rho \overline{L^* K}$ when $(Z - z_0) \perp \rho L^* K$:
$P_{Z - \rho \overline{L^* K}}(x) = P_Z(x) + P_{-\rho \overline{L^* K}}(x - z_0)$. -/
theorem nearestPointProj_sub_smul_closure_adjoint_dualSol_of_sub_orthogonal
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) {ρ : ℝ}
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B, ⟪z - z₀, ρ • L.adjoint k⟫_ℝ = 0) :
    Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) x +
        Metric.nearestPointProj ((-ρ) • closure (L.adjoint '' dualSol A L B)) (x - z₀) := by
  rw [nearestPointProj_sub_smul_closure_adjoint_dualSol hA_max hB_max hA_para hB_para hz₀ hk₀ x ρ]
  congr 1
  have hZ_ne : (primalSol A L B).Nonempty := ⟨z₀, hz₀⟩
  have hZ_closed : IsClosed (primalSol A L B) :=
    isClosed_primalSol_of_isParamonotone L hA_max hB_max hA_para hB_para
  have hZ_conv : Convex ℝ (primalSol A L B) := convex_primalSol L hA_max hB_max
  have hx1_unp : x + ρ • L.adjoint k₀ ∈ Metric.unpSet (primalSol A L B) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hZ_ne hZ_closed hZ_conv]; trivial
  have hx_unp : x ∈ Metric.unpSet (primalSol A L B) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hZ_ne hZ_closed hZ_conv]; trivial
  set p : X := Metric.nearestPointProj (primalSol A L B) x
  obtain ⟨hp_mem, hp_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hZ_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hx1_unp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hZ_conv]
  refine ⟨hp_mem, fun z hz ↦ ?_⟩
  have horth_zp : ⟪ρ • L.adjoint k₀, z - p⟫_ℝ = 0 := by
    have hzp : z - p = (z - z₀) - (p - z₀) := by abel
    rw [real_inner_comm, hzp, inner_sub_left, horth z hz k₀ hk₀, horth p hp_mem k₀ hk₀, sub_zero]
  rw [show x + ρ • L.adjoint k₀ - p = (x - p) + ρ • L.adjoint k₀ by abel,
    inner_add_left, horth_zp, add_zero]
  exact hp_vi z hz

/-- Projection onto $Z - \rho \overline{L^* K}$ when $Z \perp \rho (L^* K - L^* k_0)$:
$P_{Z - \rho \overline{L^* K}}(x) = P_Z(x + \rho L^* k_0) + P_{-\rho \overline{L^* K}}(x)$. -/
theorem nearestPointProj_sub_smul_closure_adjoint_dualSol_of_orthogonal_sub
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) {ρ : ℝ}
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B,
      ⟪z, ρ • (L.adjoint k - L.adjoint k₀)⟫_ℝ = 0) :
    Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) +
        Metric.nearestPointProj ((-ρ) • closure (L.adjoint '' dualSol A L B)) x := by
  rw [nearestPointProj_sub_smul_closure_adjoint_dualSol hA_max hB_max hA_para hB_para hz₀ hk₀ x ρ]
  congr 1
  have hcl_ne : (closure (L.adjoint '' dualSol A L B)).Nonempty :=
    ⟨L.adjoint k₀, subset_closure (mem_image_of_mem L.adjoint hk₀)⟩
  have hcl_conv : Convex ℝ (closure (L.adjoint '' dualSol A L B)) :=
    ((convex_dualSol L hA_max hB_max).linear_image L.adjoint.toLinearMap).closure
  set S : Set X := (-ρ) • closure (L.adjoint '' dualSol A L B)
  have hS_ne : S.Nonempty := hcl_ne.smul_set
  have hS_closed : IsClosed S := isClosed_smul_of_nonempty hcl_ne isClosed_closure (-ρ)
  have hS_conv : Convex ℝ S := hcl_conv.smul (-ρ)
  have hx1_unp : x - z₀ ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  have hx_unp : x ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  set q : X := Metric.nearestPointProj S x
  obtain ⟨hq_mem, hq_vi⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hx1_unp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hS_conv]
  refine ⟨hq_mem, fun s hs ↦ ?_⟩
  have horth_cl : ∀ w ∈ closure (L.adjoint '' dualSol A L B),
      ⟪z₀, (-ρ) • (w - L.adjoint k₀)⟫_ℝ = 0 := by
    have hclosed : IsClosed {w : X | ⟪z₀, (-ρ) • (w - L.adjoint k₀)⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner
        (continuous_const.smul (continuous_id.sub continuous_const))) continuous_const
    refine closure_minimal (fun w hw ↦ ?_) hclosed
    obtain ⟨k, hk, rfl⟩ := hw
    change ⟪z₀, (-ρ) • (L.adjoint k - L.adjoint k₀)⟫_ℝ = 0
    rw [neg_smul, inner_neg_right, horth z₀ hz₀ k hk, neg_zero]
  obtain ⟨w₁, hw₁, rfl⟩ := mem_smul_set.mp hs
  obtain ⟨w₂, hw₂, hqw₂⟩ := mem_smul_set.mp hq_mem
  have hqw₂' : (-ρ) • w₂ = q := hqw₂
  have horth_diff : ⟪z₀, (-ρ) • w₁ - q⟫_ℝ = 0 := by
    rw [← hqw₂', ← smul_sub,
      show w₁ - w₂ = (w₁ - L.adjoint k₀) - (w₂ - L.adjoint k₀) by abel,
      smul_sub, inner_sub_right, horth_cl w₁ hw₁, horth_cl w₂ hw₂, sub_zero]
  rw [show x - z₀ - q = (x - q) - z₀ by abel, inner_sub_left, horth_diff, sub_zero]
  exact hq_vi ((-ρ) • w₁) ⟨w₁, hw₁, rfl⟩

/-- Resolvent-projection formula for maximally monotone paramonotone $A$ and $B$: if $\rho > 0$ and
$k_0 \in K$, then
$J_{\rho A}(P_{Z - \rho \overline{L^* K}}(x)) = P_Z(x + \rho L^* k_0)$. -/
theorem resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) := by
  obtain ⟨z₀, hz₀_trav⟩ := nonempty_traverseZ_iff.mpr hk₀
  have hz₀ : z₀ ∈ primalSol A L B := traverseZ_subset_primalSol A L B k₀ hz₀_trav
  have hZ_ne : (primalSol A L B).Nonempty := ⟨z₀, hz₀⟩
  have hZ_closed : IsClosed (primalSol A L B) :=
    isClosed_primalSol_of_isParamonotone L hA_max hB_max hA_para hB_para
  have hZ_conv : Convex ℝ (primalSol A L B) := convex_primalSol L hA_max hB_max
  set z : X := Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀)
  have hz_mem : z ∈ primalSol A L B := by
    refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hZ_ne hZ_closed hZ_conv]; trivial
  have hcl_ne : (closure (L.adjoint '' dualSol A L B)).Nonempty :=
    ⟨L.adjoint k₀, subset_closure (mem_image_of_mem L.adjoint hk₀)⟩
  set S : Set X := (-ρ) • closure (L.adjoint '' dualSol A L B)
  have hS_ne : S.Nonempty := hcl_ne.smul_set
  have hS_closed : IsClosed S := isClosed_smul_of_nonempty hcl_ne isClosed_closure (-ρ)
  have hS_conv : Convex ℝ S :=
    (((convex_dualSol L hA_max hB_max).linear_image L.adjoint.toLinearMap).closure).smul (-ρ)
  have hq_mem : Metric.nearestPointProj S (x - z₀) ∈ S := by
    refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; trivial
  obtain ⟨w, hw_cl, hqw⟩ := mem_smul_set.mp hq_mem
  have hcl_sub : closure (L.adjoint '' dualSol A L B) ⊆ -A z := by
    rw [← traverseK_eq_dualSol hA_para hB_para hz_mem]
    refine closure_minimal (fun u hu ↦ ?_) ((hA_max.isClosed_apply z).neg)
    rw [image_adjoint_traverseK] at hu
    exact hu.1
  have hw_Az : -w ∈ A z := Set.mem_neg.mp (hcl_sub hw_cl)
  symm
  rw [hA_max.eq_resolvent_iff_mem hρ,
    nearestPointProj_sub_smul_closure_adjoint_dualSol hA_max hB_max hA_para hB_para hz₀ hk₀ x ρ,
    add_sub_cancel_left]
  change ρ⁻¹ • Metric.nearestPointProj S (x - z₀) ∈ A z
  rw [← hqw, neg_smul, smul_neg, inv_smul_smul₀ hρ.ne']
  exact hw_Az

/-- Resolvent-projection formula when $(Z - z_0) \perp \rho L^* K$ for $\rho > 0$ and $z_0 \in Z$:
$J_{\rho A}(P_{Z - \rho \overline{L^* K}}(x)) = P_Z(x)$. -/
theorem resolvent_nearestPointProj_sub_smul_closure_of_sub_orthogonal
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X) {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B)
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B, ⟪z - z₀, ρ • L.adjoint k⟫_ℝ = 0) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) x := by
  obtain ⟨k₀, hk₀_trav⟩ := nonempty_traverseK_iff.mpr hz₀
  have hk₀ : k₀ ∈ dualSol A L B := traverseK_subset_dualSol A L B z₀ hk₀_trav
  rw [resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol hA_max hB_max hA_para hB_para
    hρ x hk₀]
  have h1 := nearestPointProj_sub_smul_closure_adjoint_dualSol hA_max hB_max hA_para hB_para
    hz₀ hk₀ x ρ
  have h2 := nearestPointProj_sub_smul_closure_adjoint_dualSol_of_sub_orthogonal hA_max hB_max
    hA_para hB_para hz₀ hk₀ x horth
  exact add_right_cancel (h1.symm.trans h2)

/-- Resolvent-projection formula when $K \cap \ker L^* \neq \varnothing$ and $\rho > 0$:
$J_{\rho A}(P_{Z - \rho \overline{L^* K}}(x)) = P_Z(x)$. -/
theorem resolvent_nearestPointProj_sub_smul_closure_of_inter_ker_nonempty
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • closure (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) x := by
  obtain ⟨k₀, hk₀, hk₀_ker⟩ := hker
  have hk₀_zero : L.adjoint k₀ = 0 := hk₀_ker
  rw [resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol hA_max hB_max hA_para hB_para
    hρ x hk₀, hk₀_zero, smul_zero, add_zero]

end GeneralParamonotone

/-! ### Subsection 8.2: Revisiting the Scaled-Isometry Case -/

section ScaledIsometryProjections

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- In the scaled-isometry regime $\sigma \tau L L^* = \mathrm{Id}_Y$ ($\sigma, \tau > 0$) with
maximally monotone paramonotone $A$ and $B$, the image $L^* K$ is already closed, so
$\overline{L^* K} = L^* K$. -/
theorem closure_image_adjoint_dualSol_of_scaledIso {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    closure (L.adjoint '' dualSol A L B) = L.adjoint '' dualSol A L B :=
  (isClosed_image_adjoint_of_scaledIso hσ hτ hiso
    (isClosed_dualSol_of_isParamonotone L hA_max hB_max hA_para hB_para)).closure_eq

/-- Under maximally monotone paramonotone $A$ and $B$ and $\sigma \tau L L^* = \mathrm{Id}_Y$
($\sigma, \tau > 0$), for any $(z_0, k_0) \in Z \times K$ and any $\rho \in \mathbb{R}$ (including
$\rho \le 0$), the set $Z - \rho L^* K$ is closed in $X$. -/
theorem isClosed_sub_smul_adjoint_dualSol_of_scaledIso_of_mem {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B) (ρ : ℝ) :
    IsClosed (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact isClosed_sub_smul_closure_adjoint_dualSol_of_mem hA_max hB_max hA_para hB_para hz₀ hk₀ ρ

/-- Under maximally monotone paramonotone $A$ and $B$ and $\sigma \tau L L^* = \mathrm{Id}_Y$
($\sigma, \tau > 0$), $Z - \rho L^* K$ is closed in $X$ for every $\rho \in \mathbb{R}$ without
assuming nonemptiness of $Z \times K$. -/
theorem isClosed_sub_smul_adjoint_dualSol_of_scaledIso_all {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (ρ : ℝ) :
    IsClosed (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact isClosed_sub_smul_closure_adjoint_dualSol L hA_max hB_max hA_para hB_para ρ

/-- For maximally monotone $A$ and $B$ and every $\rho \in \mathbb{R}$, $Z - \rho L^* K$ is convex
in $X$. -/
theorem convex_sub_smul_adjoint_dualSol {A : X → Set X} (L : X →L[ℝ] Y)
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B) (ρ : ℝ) :
    Convex ℝ (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) :=
  (convex_primalSol L hA_max hB_max).sub
    (((convex_dualSol L hA_max hB_max).linear_image L.adjoint.toLinearMap).smul ρ)

/-- Closure-free projection decomposition in the scaled-isometry regime $\sigma \tau L L^* =
\mathrm{Id}_Y$: for $(z_0, k_0) \in Z \times K$, $x \in X$, and $\rho \in \mathbb{R}$,
$P_{Z - \rho L^* K}(x) = P_Z(x + \rho L^* k_0) + P_{-\rho L^* K}(x - z_0)$. -/
theorem nearestPointProj_sub_smul_adjoint_dualSol_eq_add {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) (ρ : ℝ) :
    Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) +
        Metric.nearestPointProj ((-ρ) • (L.adjoint '' dualSol A L B)) (x - z₀) := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact nearestPointProj_sub_smul_closure_adjoint_dualSol hA_max hB_max hA_para hB_para hz₀ hk₀ x ρ

/-- Closure-free projection formula in the scaled-isometry regime when $(Z - z_0) \perp \rho L^* K$:
$P_{Z - \rho L^* K}(x) = P_Z(x) + P_{-\rho L^* K}(x - z_0)$. -/
theorem nearestPointProj_sub_smul_adjoint_dualSol_of_sub_orthogonal {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) {ρ : ℝ}
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B, ⟪z - z₀, ρ • L.adjoint k⟫_ℝ = 0) :
    Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) x +
        Metric.nearestPointProj ((-ρ) • (L.adjoint '' dualSol A L B)) (x - z₀) := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact nearestPointProj_sub_smul_closure_adjoint_dualSol_of_sub_orthogonal hA_max hB_max
    hA_para hB_para hz₀ hk₀ x horth

/-- Closure-free projection formula in the scaled-isometry regime when
$Z \perp \rho (L^* K - L^* k_0)$:
$P_{Z - \rho L^* K}(x) = P_Z(x + \rho L^* k_0) + P_{-\rho L^* K}(x)$. -/
theorem nearestPointProj_sub_smul_adjoint_dualSol_of_orthogonal_sub {A : X → Set X} {L : X →L[ℝ] Y}
    {B : Y → Set Y} (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B)
    (x : X) {ρ : ℝ}
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B,
      ⟪z, ρ • (L.adjoint k - L.adjoint k₀)⟫_ℝ = 0) :
    Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) +
        Metric.nearestPointProj ((-ρ) • (L.adjoint '' dualSol A L B)) x := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact nearestPointProj_sub_smul_closure_adjoint_dualSol_of_orthogonal_sub hA_max hB_max
    hA_para hB_para hz₀ hk₀ x horth

/-- Closure-free resolvent-projection identity in the scaled-isometry regime: if $\rho > 0$ and
$k_0 \in K$, then $J_{\rho A}(P_{Z - \rho L^* K}(x)) = P_Z(x + \rho L^* k_0)$. -/
theorem resolvent_nearestPointProj_sub_smul_of_scaledIso_of_mem_dualSol
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X) {k₀ : Y} (hk₀ : k₀ ∈ dualSol A L B) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) (x + ρ • L.adjoint k₀) := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact resolvent_nearestPointProj_sub_smul_closure_of_mem_dualSol hA_max hB_max hA_para hB_para
    hρ x hk₀

/-- Closure-free resolvent-projection identity in the scaled-isometry regime when $z_0 \in Z$,
$\rho > 0$, and $(Z - z_0) \perp \rho L^* K$:
$J_{\rho A}(P_{Z - \rho L^* K}(x)) = P_Z(x)$. -/
theorem resolvent_nearestPointProj_sub_smul_of_scaledIso_of_sub_orthogonal
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X) {z₀ : X} (hz₀ : z₀ ∈ primalSol A L B)
    (horth : ∀ z ∈ primalSol A L B, ∀ k ∈ dualSol A L B, ⟪z - z₀, ρ • L.adjoint k⟫_ℝ = 0) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) x := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact resolvent_nearestPointProj_sub_smul_closure_of_sub_orthogonal hA_max hB_max hA_para hB_para
    hρ x hz₀ horth

/-- Closure-free resolvent-projection identity in the scaled-isometry regime when
$K \cap \ker L^* \neq \varnothing$ and $\rho > 0$:
$J_{\rho A}(P_{Z - \rho L^* K}(x)) = P_Z(x)$. -/
theorem resolvent_nearestPointProj_sub_smul_of_scaledIso_of_inter_ker_nonempty
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    {ρ : ℝ} (hρ : 0 < ρ) (x : X)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty) :
    resolvent A ρ
        (Metric.nearestPointProj (primalSol A L B - ρ • (L.adjoint '' dualSol A L B)) x) =
      Metric.nearestPointProj (primalSol A L B) x := by
  rw [← closure_image_adjoint_dualSol_of_scaledIso hA_max hB_max hA_para hB_para hσ hτ hiso]
  exact resolvent_nearestPointProj_sub_smul_closure_of_inter_ker_nonempty hA_max hB_max
    hA_para hB_para hρ x hker

/-! ### Explicit $\mathbf{M}$-Projection onto Chambolle–Pock Fixed Points -/

/-- Explicit primal-dual vector in `WithLp 2 (X × Y)` representing the $\mathbf{M}$-projection of
$(x_0, y_0)$ onto $\mathrm{Fix}(\mathbf{T})$ in the scaled-isometry regime when
$K \cap \ker L^* \neq \varnothing$:
$(P_Z(x_0 - \sigma L^* y_0),\, J_{\tau B^{-1}}(2 \tau L P_Z(x_0 - \sigma L^* y_0) -
\tau L P_{Z - \sigma L^* K}(\sqrt{\sigma} w_0)))$
where $w_0 = \sigma^{-1/2}(x_0 - \sigma L^* y_0)$. -/
noncomputable def chambollePockMetricProj (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (x₀ : X) (y₀ : Y) : WithLp 2 (X × Y) :=
  let w₀ : X := (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)
  let zStar : X := Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀)
  WithLp.toLp 2 (zStar,
    resolvent (opInv B) τ
      ((2 * τ) • L zStar -
        τ • L (Metric.nearestPointProj
          (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) (Real.sqrt σ • w₀))))

theorem chambollePockMetricProj_def (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (x₀ : X) (y₀ : Y) :
    chambollePockMetricProj A L B σ τ x₀ y₀ =
      WithLp.toLp 2 (Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀),
        resolvent (opInv B) τ
          ((2 * τ) • L (Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀)) -
            τ • L (Metric.nearestPointProj
              (primalSol A L B - σ • (L.adjoint '' dualSol A L B))
              (Real.sqrt σ • ((1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)))))) := rfl

@[simp, grind =]
theorem chambollePockMetricProj_fst (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (x₀ : X) (y₀ : Y) :
    (chambollePockMetricProj A L B σ τ x₀ y₀).fst =
      Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀) := rfl

@[simp, grind =]
theorem chambollePockMetricProj_snd (A : X → Set X) (L : X →L[ℝ] Y) (B : Y → Set Y)
    (σ τ : ℝ) (x₀ : X) (y₀ : Y) :
    (chambollePockMetricProj A L B σ τ x₀ y₀).snd =
      resolvent (opInv B) τ
        ((2 * τ) • L (Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀)) -
          τ • L (Metric.nearestPointProj
            (primalSol A L B - σ • (L.adjoint '' dualSol A L B))
            (Real.sqrt σ • ((1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀))))) := rfl

/-- Reduced fixed-point projection identity at $w_0 := \sigma^{-1/2}(x_0 - \sigma L^* y_0)$ under
paramonotonicity and $\sigma \tau L L^* = \mathrm{Id}_Y$:
$P_{\mathrm{Fix}(\widetilde{T})}(w_0) = \sigma^{-1/2} P_{Z - \sigma L^* K}(\sqrt{\sigma} w_0)$. -/
theorem nearestPointProj_fixedPoints_bclnReducedOp_initial
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (x₀ : X) (y₀ : Y) :
    let w₀ : X := (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)
    Metric.nearestPointProj
        (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀ =
      (1 / Real.sqrt σ) •
        Metric.nearestPointProj
          (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) (Real.sqrt σ • w₀) :=
  nearestPointProj_fixedPoints_bclnReducedOp_bclnIsoC hA_max hB_max hA_para hB_para hσ hτ hiso _

private lemma metricNorm_bclnM_eq_norm_adjoint_bclnIsoC
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {L : X →L[ℝ] Y}
    (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) (p : WithLp 2 (X × Y)) :
    metricNorm (bclnM σ τ L) p = ‖(bclnIsoC σ L).adjoint p‖ := by
  have hCC : bclnIsoC σ L ((bclnIsoC σ L).adjoint p) = bclnM σ τ L p :=
    DFunLike.congr_fun (bclnIsoC_comp_adjoint hσ hτ hiso) p
  rw [metricNorm_def, ← hCC, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private lemma adjoint_bclnIsoC_injOn_fixedPoints
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y) :
    InjOn (bclnIsoC σ L).adjoint (Function.fixedPoints (bclnT A L B σ τ)) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hs₁ : u₁.ofLp ∈ saddleSet A L B := (mem_fixedPoints_bclnT_iff hA_max hB_max hσ hτ).mp hu₁
  have hs₂ : u₂.ofLp ∈ saddleSet A L B := (mem_fixedPoints_bclnT_iff hA_max hB_max hσ hτ).mp hu₂
  rw [saddleSet_eq_graph_traverseK, mem_graph_iff] at hs₁ hs₂
  have hs_pos : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hlin : u₁.fst - σ • L.adjoint u₁.snd = u₂.fst - σ • L.adjoint u₂.snd := by
    have hsmul := congrArg (fun v : X ↦ Real.sqrt σ • v) heq
    rw [adjoint_bclnIsoC_apply, adjoint_bclnIsoC_apply, smul_smul, smul_smul,
      mul_one_div_cancel hs_pos, one_smul, one_smul] at hsmul
    exact hsmul
  have hdiff : u₁.fst - u₂.fst = σ • (L.adjoint u₁.snd - L.adjoint u₂.snd) := by
    rw [smul_sub]
    calc u₁.fst - u₂.fst
        = (u₁.fst - σ • L.adjoint u₁.snd) + σ • L.adjoint u₁.snd - u₂.fst := by abel
      _ = (u₂.fst - σ • L.adjoint u₂.snd) + σ • L.adjoint u₁.snd - u₂.fst := by rw [hlin]
      _ = σ • L.adjoint u₁.snd - σ • L.adjoint u₂.snd := by abel
  have horth := (inner_sub_traverseK_eq_zero hA_max.isSetMonotone hB_max.isSetMonotone hs₁ hs₂).2
  change ⟪u₁.fst - u₂.fst, L.adjoint u₁.snd - L.adjoint u₂.snd⟫_ℝ = 0 at horth
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
  have hnorm_zero : ‖L.adjoint u₁.snd - L.adjoint u₂.snd‖ ^ 2 = 0 :=
    (mul_eq_zero.mp horth).resolve_left hσ.ne'
  have hadj_eq : L.adjoint u₁.snd = L.adjoint u₂.snd :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))
  have hfst_eq : u₁.fst = u₂.fst :=
    sub_eq_zero.mp (by rw [hdiff, hadj_eq, sub_self, smul_zero])
  have hsnd_eq : u₁.snd = u₂.snd := by
    have h1 : (σ * τ) • L (L.adjoint u₁.snd) = u₁.snd := DFunLike.congr_fun hiso u₁.snd
    have h2 : (σ * τ) • L (L.adjoint u₂.snd) = u₂.snd := DFunLike.congr_fun hiso u₂.snd
    rw [← h1, ← h2, hadj_eq]
  exact WithLp.ofLp_injective 2 (Prod.ext hfst_eq hsnd_eq)

/-- Under maximally monotone paramonotone $A$ and $B$, $\sigma \tau L L^* = \mathrm{Id}_Y$
($\sigma, \tau > 0$), and $K \cap \ker L^* \neq \varnothing$, `chambollePockMetricProj` coincides
with $(\mathbf{A} + \mathbf{M})^{-1}(C P_{\mathrm{Fix}(\widetilde{T})}(w_0))$ where
$w_0 = \sigma^{-1/2}(x_0 - \sigma L^* y_0)$. -/
theorem chambollePockMetricProj_eq_bclnInvAdd
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty)
    (x₀ : X) (y₀ : Y) :
    let w₀ : X := (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)
    chambollePockMetricProj A L B σ τ x₀ y₀ =
      bclnInvAdd A L B σ τ
        (bclnIsoC σ L
          (Metric.nearestPointProj
            (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀)) := by
  dsimp only
  set w₀ : X := (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)
  set w : X := Metric.nearestPointProj
    (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀
  have hs_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hw_eq : Real.sqrt σ • w =
      Metric.nearestPointProj
        (primalSol A L B - σ • (L.adjoint '' dualSol A L B)) (Real.sqrt σ • w₀) := by
    dsimp only [w]
    rw [nearestPointProj_fixedPoints_bclnReducedOp_bclnIsoC hA_max hB_max hA_para hB_para
      hσ hτ hiso w₀, smul_smul, mul_one_div_cancel hs_ne, one_smul]
  have hsqrt_w₀ : Real.sqrt σ • w₀ = x₀ - σ • L.adjoint y₀ := by
    dsimp only [w₀]
    rw [smul_smul, mul_one_div_cancel hs_ne, one_smul]
  have hsigma_fst : σ • (bclnIsoC σ L w).fst = Real.sqrt σ • w := by
    rw [bclnIsoC_apply, WithLp.toLp_fst, smul_smul]
    congr 1
    calc σ * (1 / Real.sqrt σ) = (Real.sqrt σ * Real.sqrt σ) * (1 / Real.sqrt σ) := by
          rw [Real.mul_self_sqrt hσ.le]
      _ = Real.sqrt σ := by field_simp [hs_ne]
  have hres_eq : resolvent A σ (σ • (bclnIsoC σ L w).fst) =
      Metric.nearestPointProj (primalSol A L B) (x₀ - σ • L.adjoint y₀) := by
    rw [hsigma_fst, hw_eq,
      resolvent_nearestPointProj_sub_smul_of_scaledIso_of_inter_ker_nonempty hA_max hB_max
        hA_para hB_para hσ hτ hiso hσ (Real.sqrt σ • w₀) hker,
      hsqrt_w₀]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, chambollePockMetricProj_fst, bclnInvAdd_fst, hres_eq]
  · simp only [WithLp.ofLp_snd, chambollePockMetricProj_snd, bclnInvAdd_snd, hres_eq]
    congr 1
    rw [bclnIsoC_apply, WithLp.toLp_snd, neg_smul, smul_neg, ← sub_eq_add_neg]
    congr 1
    rw [← map_smul L (Real.sqrt σ) w, hw_eq]

/-- Under maximally monotone paramonotone $A$ and $B$, $\sigma \tau L L^* = \mathrm{Id}_Y$
($\sigma, \tau > 0$), and $K \cap \ker L^* \neq \varnothing$, `chambollePockMetricProj` belongs to
$\mathrm{Fix}(\mathbf{T})$. -/
theorem chambollePockMetricProj_mem_fixedPoints
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty)
    (x₀ : X) (y₀ : Y) :
    chambollePockMetricProj A L B σ τ x₀ y₀ ∈ Function.fixedPoints (bclnT A L B σ τ) := by
  have hcomp := bclnIsoC_comp_adjoint hσ hτ hiso
  obtain ⟨k₀, hk₀, hk₀_ker⟩ := hker
  have hker' : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty :=
    ⟨k₀, hk₀, hk₀_ker⟩
  obtain ⟨z₀, hz₀_trav⟩ := nonempty_traverseZ_iff.mpr hk₀
  have hz₀ : z₀ ∈ primalSol A L B := traverseZ_subset_primalSol A L B k₀ hz₀_trav
  have hu_fix : WithLp.toLp 2 (z₀, k₀) ∈ Function.fixedPoints (bclnT A L B σ τ) := by
    rw [fixedPoints_bclnT_of_isParamonotone L hA_max hB_max hA_para hB_para hσ hτ]
    exact ⟨hz₀, hk₀⟩
  have hfix_ne : (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))).Nonempty := by
    rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp]
    exact ⟨(bclnIsoC σ L).adjoint (WithLp.toLp 2 (z₀, k₀)),
      mem_image_of_mem _ hu_fix⟩
  set w₀ : X := (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀)
  set w : X := Metric.nearestPointProj
    (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀
  have hw_fix : w ∈ Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)) := by
    refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix_ne
      (isClosed_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)
      (convex_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)]
    trivial
  have hw_eq : (bclnIsoC σ L).adjoint (bclnInvAdd A L B σ τ (bclnIsoC σ L w)) = w := hw_fix
  set u : WithLp 2 (X × Y) := bclnInvAdd A L B σ τ (bclnIsoC σ L w)
  have hu_mem : u ∈ opInv (opAdd (bclnA A L B) (ofFun (bclnM σ τ L))) (bclnIsoC σ L w) := by
    rw [opInv_opAdd_bclnA_bclnM L hA_max hB_max hσ hτ, mem_ofFun_iff]
  rw [mem_opInv_iff, mem_opAdd_iff] at hu_mem
  obtain ⟨v, hv, _, rfl, hv_eq⟩ := hu_mem
  have hMu : bclnM σ τ L u = bclnIsoC σ L w := by
    rw [← DFunLike.congr_fun hcomp u, ContinuousLinearMap.comp_apply, hw_eq]
  have hv0 : v = 0 := add_right_cancel (by rw [hv_eq, hMu, zero_add])
  rw [chambollePockMetricProj_eq_bclnInvAdd hA_max hB_max hA_para hB_para hσ hτ hiso hker' x₀ y₀,
    fixedPoints_bclnT_eq_zeroSet_bclnA L hA_max hB_max hσ hτ, mem_zeroSet_iff]
  exact hv0 ▸ hv

/-- `chambollePockMetricProj` attains the $\mathbf{M}$-seminorm infimal distance from
$u_0 = (x_0, y_0)$ to $\mathrm{Fix}(\mathbf{T})$ in the scaled-isometry regime with
$K \cap \ker L^* \neq \varnothing$. -/
theorem metricNorm_sub_chambollePockMetricProj_eq_metricInfDist
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty)
    (x₀ : X) (y₀ : Y) :
    let u₀ : WithLp 2 (X × Y) := WithLp.toLp 2 (x₀, y₀)
    metricNorm (bclnM σ τ L) (u₀ - chambollePockMetricProj A L B σ τ x₀ y₀) =
      metricInfDist (bclnM σ τ L) u₀ (Function.fixedPoints (bclnT A L B σ τ)) := by
  dsimp only
  set u₀ : WithLp 2 (X × Y) := WithLp.toLp 2 (x₀, y₀)
  set uStar : WithLp 2 (X × Y) := chambollePockMetricProj A L B σ τ x₀ y₀
  have huStar_fix : uStar ∈ Function.fixedPoints (bclnT A L B σ τ) :=
    chambollePockMetricProj_mem_fixedPoints hA_max hB_max hA_para hB_para hσ hτ hiso hker x₀ y₀
  refine le_antisymm ?_ (metricInfDist_le_metricNorm (bclnM σ τ L) huStar_fix)
  refine le_metricInfDist (bclnM σ τ L) ⟨uStar, huStar_fix⟩ fun u hu ↦ ?_
  rw [metricNorm_bclnM_eq_norm_adjoint_bclnIsoC hσ hτ hiso,
    metricNorm_bclnM_eq_norm_adjoint_bclnIsoC hσ hτ hiso, map_sub, map_sub]
  have hcomp := bclnIsoC_comp_adjoint hσ hτ hiso
  set w₀ : X := (bclnIsoC σ L).adjoint u₀
  have hw₀_def : w₀ = (1 / Real.sqrt σ) • (x₀ - σ • L.adjoint y₀) := by
    simp [w₀, u₀]
  set w : X := Metric.nearestPointProj
    (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀
  have hfix_ne : (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))).Nonempty := by
    rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp]
    exact ⟨(bclnIsoC σ L).adjoint uStar, mem_image_of_mem _ huStar_fix⟩
  have hw_proj : w ∈ Metric.metricProjSet
      (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) w₀ := by
    refine Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix_ne
      (isClosed_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)
      (convex_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)]
    trivial
  obtain ⟨hw_mem, hw_le⟩ := Metric.mem_metricProjSet_iff_norm.mp hw_proj
  have huStar_adj : (bclnIsoC σ L).adjoint uStar = w := by
    have hu_eq : uStar = bclnInvAdd A L B σ τ (bclnIsoC σ L w) := by
      dsimp only [w]
      rw [hw₀_def]
      exact chambollePockMetricProj_eq_bclnInvAdd hA_max hB_max hA_para hB_para hσ hτ hiso hker
        x₀ y₀
    rw [hu_eq]
    exact hw_mem
  have hu_adj_mem : (bclnIsoC σ L).adjoint u ∈
      Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)) := by
    rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp]
    exact mem_image_of_mem _ hu
  rw [huStar_adj]
  exact hw_le ((bclnIsoC σ L).adjoint u) hu_adj_mem

/-- Uniqueness of the $\mathbf{M}$-projection onto $\mathrm{Fix}(\mathbf{T})$ in the
scaled-isometry regime with $K \cap \ker L^* \neq \varnothing$ (remarkable because
$\sigma \tau \|L\|^2 = 1$ when $Y \neq \{0\}$, so $\|\cdot\|_{\mathbf{M}}$ is only a seminorm on
$X \times Y$, yet $C^*$ is injective on $\mathrm{Fix}(\mathbf{T}) = Z \times K$). -/
theorem eq_chambollePockMetricProj_of_metricNorm_eq_metricInfDist
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty)
    (x₀ : X) (y₀ : Y) {u : WithLp 2 (X × Y)}
    (hu_fix : u ∈ Function.fixedPoints (bclnT A L B σ τ))
    (hu_dist : metricNorm (bclnM σ τ L) (WithLp.toLp 2 (x₀, y₀) - u) =
      metricInfDist (bclnM σ τ L) (WithLp.toLp 2 (x₀, y₀))
        (Function.fixedPoints (bclnT A L B σ τ))) :
    u = chambollePockMetricProj A L B σ τ x₀ y₀ := by
  set u₀ : WithLp 2 (X × Y) := WithLp.toLp 2 (x₀, y₀)
  set uStar : WithLp 2 (X × Y) := chambollePockMetricProj A L B σ τ x₀ y₀
  have huStar_fix : uStar ∈ Function.fixedPoints (bclnT A L B σ τ) :=
    chambollePockMetricProj_mem_fixedPoints hA_max hB_max hA_para hB_para hσ hτ hiso hker x₀ y₀
  have huStar_dist : metricNorm (bclnM σ τ L) (u₀ - uStar) =
      metricInfDist (bclnM σ τ L) u₀ (Function.fixedPoints (bclnT A L B σ τ)) :=
    metricNorm_sub_chambollePockMetricProj_eq_metricInfDist hA_max hB_max hA_para hB_para
      hσ hτ hiso hker x₀ y₀
  have hcomp := bclnIsoC_comp_adjoint hσ hτ hiso
  have hF_ne : (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))).Nonempty := by
    rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp]
    exact ⟨(bclnIsoC σ L).adjoint uStar, mem_image_of_mem _ huStar_fix⟩
  have hunp : (bclnIsoC σ L).adjoint u₀ ∈
      Metric.unpSet (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L))) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hF_ne
      (isClosed_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)
      (convex_fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp)]
    trivial
  have hmem_proj : ∀ v ∈ Function.fixedPoints (bclnT A L B σ τ),
      metricNorm (bclnM σ τ L) (u₀ - v) =
        metricInfDist (bclnM σ τ L) u₀ (Function.fixedPoints (bclnT A L B σ τ)) →
      (bclnIsoC σ L).adjoint v ∈
        Metric.metricProjSet (Function.fixedPoints (bclnReducedOp A L B σ τ (bclnIsoC σ L)))
          ((bclnIsoC σ L).adjoint u₀) := by
    intro v hv hv_dist
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp]
      exact mem_image_of_mem _ hv
    · rw [fixedPoints_bclnReducedOp hA_max hB_max hσ hτ hcomp] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [← map_sub, ← map_sub,
        ← metricNorm_bclnM_eq_norm_adjoint_bclnIsoC hσ hτ hiso (u₀ - v),
        ← metricNorm_bclnM_eq_norm_adjoint_bclnIsoC hσ hτ hiso (u₀ - p),
        hv_dist]
      exact metricInfDist_le_metricNorm (bclnM σ τ L) hp
  have hadj_u := Metric.eq_nearestPointProj_of_mem_unpSet hunp (hmem_proj u hu_fix hu_dist)
  have hadj_uStar := Metric.eq_nearestPointProj_of_mem_unpSet hunp
    (hmem_proj uStar huStar_fix huStar_dist)
  exact adjoint_bclnIsoC_injOn_fixedPoints hA_max hB_max hσ hτ hiso hu_fix huStar_fix
    (hadj_u.trans hadj_uStar.symm)

/-- Complete bundled existence, uniqueness, and closed-form identification of the
$\mathbf{M}$-projection of $(x_0, y_0)$ onto $\mathrm{Fix}(\mathbf{T})$ in the scaled-isometry
regime when $K \cap \ker L^* \neq \varnothing$. -/
theorem existsUnique_fixedPoint_metricNorm_eq_metricInfDist
    {A : X → Set X} {L : X →L[ℝ] Y} {B : Y → Set Y}
    (hA_max : IsMaximalMonotone A) (hB_max : IsMaximalMonotone B)
    (hA_para : IsParamonotone A) (hB_para : IsParamonotone B)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hiso : (σ * τ) • (L.comp L.adjoint) = .id ℝ Y)
    (hker : (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set Y)).Nonempty)
    (x₀ : X) (y₀ : Y) :
    let u₀ : WithLp 2 (X × Y) := WithLp.toLp 2 (x₀, y₀)
    (∃! u : WithLp 2 (X × Y),
      u ∈ Function.fixedPoints (bclnT A L B σ τ) ∧
        metricNorm (bclnM σ τ L) (u₀ - u) =
          metricInfDist (bclnM σ τ L) u₀ (Function.fixedPoints (bclnT A L B σ τ))) ∧
      chambollePockMetricProj A L B σ τ x₀ y₀ ∈ Function.fixedPoints (bclnT A L B σ τ) ∧
      metricNorm (bclnM σ τ L) (u₀ - chambollePockMetricProj A L B σ τ x₀ y₀) =
        metricInfDist (bclnM σ τ L) u₀ (Function.fixedPoints (bclnT A L B σ τ)) := by
  dsimp only
  have hmem := chambollePockMetricProj_mem_fixedPoints hA_max hB_max hA_para hB_para
    hσ hτ hiso hker x₀ y₀
  have hdist := metricNorm_sub_chambollePockMetricProj_eq_metricInfDist hA_max hB_max hA_para
    hB_para hσ hτ hiso hker x₀ y₀
  refine ⟨⟨chambollePockMetricProj A L B σ τ x₀ y₀, ⟨hmem, hdist⟩, fun u ⟨hu1, hu2⟩ ↦
    eq_chambollePockMetricProj_of_metricNorm_eq_metricInfDist hA_max hB_max hA_para hB_para
      hσ hτ hiso hker x₀ y₀ hu1 hu2⟩, hmem, hdist⟩

end ScaledIsometryProjections

/-! ### Non-Square Scaled-Isometry Benchmark on `ℝ² → ℝ¹` -/

section PlanarToLineBenchmark

/-- Non-square coordinate projection $L : \mathbb{R}^2 \to \mathbb{R}^1$ mapping
$(x_0, x_1) \mapsto (x_0)$ between distinct Euclidean spaces `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def planarFirstCoordCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (WithLp.toLp 2 ![1])

theorem planarFirstCoordCLM_def :
    planarFirstCoordCLM =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (WithLp.toLp 2 ![1]) := rfl

@[simp, grind =]
theorem planarFirstCoordCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planarFirstCoordCLM x).ofLp 0 = x.ofLp 0 := by
  rw [planarFirstCoordCLM_def]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    smul_eq_mul, mul_one]
  rfl

private lemma adjoint_planarFirstCoordCLM :
    planarFirstCoordCLM.adjoint =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).smulRight (WithLp.toLp 2 ![1, 0]) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ planarFirstCoordCLM).mpr fun y x ↦ ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp

@[simp, grind =]
theorem adjoint_planarFirstCoordCLM_apply_zero (y : EuclideanSpace ℝ (Fin 1)) :
    (planarFirstCoordCLM.adjoint y).ofLp 0 = y.ofLp 0 := by
  rw [adjoint_planarFirstCoordCLM]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    smul_eq_mul, mul_one]
  rfl

@[simp, grind =]
theorem adjoint_planarFirstCoordCLM_apply_one (y : EuclideanSpace ℝ (Fin 1)) :
    (planarFirstCoordCLM.adjoint y).ofLp 1 = 0 := by
  rw [adjoint_planarFirstCoordCLM]
  simp

private lemma isParamonotone_convexNormalCone_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) :
    IsParamonotone (VariationalAnalysis.convexNormalCone C) := by
  refine ⟨isSetMonotone_convexNormalCone C, fun x y u v hu hv h0 ↦ ?_⟩
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu hv ⊢
  have h1 : ⟪u, y - x⟫_ℝ ≤ 0 := hu.2 y hv.1
  have h2 : ⟪v, x - y⟫_ℝ ≤ 0 := hv.2 x hu.1
  have hexp : ⟪x - y, u - v⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪v, x - y⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm u (x - y), real_inner_comm v (x - y),
      show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hu_eq : ⟪u, y - x⟫_ℝ = 0 := by linarith
  have hv_eq : ⟪v, x - y⟫_ℝ = 0 := by linarith
  refine ⟨⟨hu.1, fun z hz ↦ ?_⟩, ⟨hv.1, fun z hz ↦ ?_⟩⟩
  · have hv_yx : ⟪v, y - x⟫_ℝ = 0 := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, hv_eq, neg_zero]
    rw [show z - x = (z - y) + (y - x) by abel, inner_add_right, hv_yx, add_zero]
    exact hv.2 z hz
  · have hu_xy : ⟪u, x - y⟫_ℝ = 0 := by
      rw [show x - y = -(y - x) by abel, inner_neg_right, hu_eq, neg_zero]
    rw [show z - y = (z - x) + (x - y) by abel, inner_add_right, hu_xy, add_zero]
    exact hu.2 z hz

/-- `planarFirstCoordCLM` satisfies the scaled-isometry identity $\sigma \tau L L^* =
\mathrm{Id}_{\mathbb{R}^1}$ for $\sigma = 2$ and $\tau = 1 / 2$ ($\sigma \neq \tau$). -/
theorem scaledIso_planarFirstCoordCLM :
    ((2 : ℝ) * (1 / 2)) • (planarFirstCoordCLM.comp planarFirstCoordCLM.adjoint) =
      .id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext y i
  fin_cases i
  simp

/-- Concrete non-square intended-domain benchmark on $X = \mathbb{R}^2$ and $Y = \mathbb{R}^1$:
for $L(x_0, x_1) = (x_0)$, $\sigma = 2$, $\tau = 1 / 2$, $A = N_{\{0\} \times [-1, 1]}$, and
$B = N_{[0, \infty)}$, all hypotheses of the scaled-isometry $\mathbf{M}$-projection theorem hold
simultaneously with infinite non-singleton solution sets $Z = \{0\} \times [-1, 1]$ and
$K = (-\infty, 0]$, nontrivial $\ker L \neq \{0\}$, and exact closed-form evaluation
`chambollePockMetricProj A L B 2 (1 / 2) (3, 2) (-1) = ((0, 1), (-5 / 2))`. -/
theorem gukeshwon_planar_to_line_benchmark :
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1}
    let V : Set (EuclideanSpace ℝ (Fin 1)) :=
      {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y.ofLp 0}
    let A := VariationalAnalysis.convexNormalCone U
    let B := VariationalAnalysis.convexNormalCone V
    let L := planarFirstCoordCLM
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsParamonotone A ∧ IsParamonotone B ∧
      ((2 : ℝ) * (1 / 2)) • (L.comp L.adjoint) = .id ℝ (EuclideanSpace ℝ (Fin 1)) ∧
      Set.Nonempty
        (dualSol A L B ∩ (LinearMap.ker L.adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      primalSol A L B = U ∧
      dualSol A L B = {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ≤ 0} ∧
      chambollePockMetricProj A L B 2 (1 / 2) x₀ y₀ =
        WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-5 / 2]) ∧
      ∃! u : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
        u ∈ Function.fixedPoints (bclnT A L B 2 (1 / 2)) ∧
          metricNorm (bclnM 2 (1 / 2) L) (WithLp.toLp 2 (x₀, y₀) - u) =
            metricInfDist (bclnM 2 (1 / 2) L) (WithLp.toLp 2 (x₀, y₀))
              (Function.fixedPoints (bclnT A L B 2 (1 / 2))) := by
  dsimp only
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1}
  set V : Set (EuclideanSpace ℝ (Fin 1)) :=
    {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y.ofLp 0}
  set A := VariationalAnalysis.convexNormalCone U
  set B := VariationalAnalysis.convexNormalCone V
  set L := planarFirstCoordCLM
  have hU_ne : U.Nonempty := ⟨0, by simp [U]⟩
  have hU_closed : IsClosed U := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
    exact (isClosed_eq h0 continuous_const).inter (isClosed_Icc.preimage h1)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, convex_Icc (-1 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
    change a * x.ofLp 0 + b * y.ofLp 0 = 0
    rw [hx.1, hy.1]
    ring
  have hV_ne : V.Nonempty := ⟨0, by simp [V]⟩
  have hV_closed : IsClosed V :=
    isClosed_le continuous_const
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).continuous)
  have hV_conv : Convex ℝ V := by
    intro x hx y hy a b ha hb _
    change 0 ≤ a * x.ofLp 0 + b * y.ofLp 0
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hA_max : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone hU_ne hU_closed hU_conv
  have hB_max : IsMaximalMonotone B := isMaximalMonotone_convexNormalCone hV_ne hV_closed hV_conv
  have hA_para : IsParamonotone A := isParamonotone_convexNormalCone_aux U
  have hB_para : IsParamonotone B := isParamonotone_convexNormalCone_aux V
  have hiso := scaledIso_planarFirstCoordCLM
  have h0V : (0 : EuclideanSpace ℝ (Fin 1)) ∈ V := by simp [V]
  have h0K : (0 : EuclideanSpace ℝ (Fin 1)) ∈ dualSol A L B := by
    rw [mem_dualSol_iff]
    refine ⟨0, ?_, ?_⟩
    · simp only [map_zero, neg_zero]
      exact ⟨⟨rfl, by norm_num⟩, fun _ _ ↦ by simp⟩
    · rw [mem_opInv_iff, map_zero]
      exact ⟨h0V, fun _ _ ↦ by simp⟩
  have hker : Set.Nonempty
      (dualSol A L B ∩
        (LinearMap.ker L.adjoint.toLinearMap : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨0, h0K, map_zero _⟩
  have hZ : primalSol A L B = U := by
    rw [primalSol_eq_preimage_inter_of_mem_dualSol hA_para hB_para h0K]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_opInv_iff, map_zero, neg_zero]
    refine ⟨fun h ↦ h.2.1, fun hx ↦ ⟨⟨?_, fun _ _ ↦ by simp⟩, ⟨hx, fun _ _ ↦ by simp⟩⟩⟩
    change 0 ≤ (L x).ofLp 0
    rw [planarFirstCoordCLM_apply_zero, hx.1]
  have hK : dualSol A L B = {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ≤ 0} := by
    have h0Z : (0 : EuclideanSpace ℝ (Fin 2)) ∈ primalSol A L B := by
      rw [hZ]; exact ⟨rfl, by norm_num⟩
    rw [dualSol_eq_inter_of_mem_primalSol hA_para hB_para h0Z]
    ext y
    simp only [mem_inter_iff, Set.mem_neg, mem_preimage, map_neg, map_zero, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hBV⟩
      have he := hBV (WithLp.toLp 2 ![1]) (by simp [V])
      rw [PiLp.inner_apply, Fin.sum_univ_one] at he
      simpa using he
    · intro hy0
      refine ⟨⟨⟨rfl, by norm_num⟩, fun z hz ↦ ?_⟩, ⟨h0V, fun w hw ↦ ?_⟩⟩
      · rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
        simp [hz.1, L]
      · rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos hw hy0
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  set y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hshift : x₀ - (2 : ℝ) • L.adjoint y₀ = WithLp.toLp 2 ![5, 2] := by
    ext i
    fin_cases i
    · simp only [Fin.mk_zero, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, adjoint_planarFirstCoordCLM_apply_zero, x₀, y₀, L]
      norm_num
    · simp [x₀, y₀, L]
  have hpZ : Metric.nearestPointProj (primalSol A L B) (WithLp.toLp 2 ![5, 2]) =
      WithLp.toLp 2 ![0, 1] := by
    rw [hZ]
    have hunp : WithLp.toLp 2 ![5, 2] ∈ Metric.unpSet U := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hU_ne hU_closed hU_conv]; trivial
    refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hU_conv]
    refine ⟨⟨by simp, by simp⟩, fun q hq ↦ ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, hq.1]
    linarith [hq.2.2]
  have hZK_eq : primalSol A L B - (2 : ℝ) • (L.adjoint '' dualSol A L B) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1} := by
    rw [hZ, hK]
    ext x
    simp only [Set.mem_sub, mem_smul_set, mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, _, ⟨_, ⟨k, hk0, rfl⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, adjoint_planarFirstCoordCLM_apply_zero,
          hu0, smul_eq_mul, L]
        linarith
      · simpa [L, adjoint_planarFirstCoordCLM_apply_one] using hu1
    · rintro ⟨hx0, hx1⟩
      refine ⟨WithLp.toLp 2 ![0, x.ofLp 1], ⟨by simp, by simpa using hx1⟩,
        WithLp.toLp 2 ![-x.ofLp 0, 0],
        ⟨WithLp.toLp 2 ![-(x.ofLp 0 / 2), 0],
          ⟨WithLp.toLp 2 ![-(x.ofLp 0 / 2)], by simp; linarith, ?_⟩, ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [L]
      · ext i
        fin_cases i
        · simp only [Fin.mk_zero, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
          ring
        · simp
      · ext i; fin_cases i <;> simp
  have hpZK : Metric.nearestPointProj
      (primalSol A L B - (2 : ℝ) • (L.adjoint '' dualSol A L B)) (WithLp.toLp 2 ![5, 2]) =
      WithLp.toLp 2 ![5, 1] := by
    have hZK_ne : (primalSol A L B - (2 : ℝ) • (L.adjoint '' dualSol A L B)).Nonempty :=
      ⟨0, by rw [hZK_eq]; exact ⟨le_rfl, by norm_num⟩⟩
    have hZK_closed := isClosed_sub_smul_adjoint_dualSol_of_scaledIso_all hA_max hB_max
      hA_para hB_para (by norm_num) (by norm_num) hiso 2
    have hZK_conv := convex_sub_smul_adjoint_dualSol L hA_max hB_max 2
    have hunp : WithLp.toLp 2 ![5, 2] ∈
        Metric.unpSet (primalSol A L B - (2 : ℝ) • (L.adjoint '' dualSol A L B)) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hZK_ne hZK_closed hZK_conv]; trivial
    refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hZK_conv]
    refine ⟨by rw [hZK_eq]; exact ⟨by simp, by simp⟩, fun q hq ↦ ?_⟩
    rw [hZK_eq] at hq
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    linarith [hq.2.2]
  have hsqrt2_52 : Real.sqrt 2 • ((1 / Real.sqrt 2) • (WithLp.toLp 2 ![5, 2] :
      EuclideanSpace ℝ (Fin 2))) = WithLp.toLp 2 ![5, 2] := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [smul_smul, mul_one_div_cancel hs2, one_smul]
  have hresB : resolvent (opInv B) (1 / 2) (WithLp.toLp 2 ![-5 / 2]) =
      WithLp.toLp 2 ![-5 / 2] := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    rw [hB_max.resolvent_opInv_eq hhalf,
      resolvent_convexNormalCone_eq_nearestPointProj hV_ne hV_closed hV_conv
        (inv_pos.mpr hhalf)]
    set qArg : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ)⁻¹ • WithLp.toLp 2 ![-5 / 2]
    have hprojV : Metric.nearestPointProj V qArg = 0 := by
      have hunp : qArg ∈ Metric.unpSet V := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex hV_ne hV_closed hV_conv]; trivial
      refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
      rw [Metric.mem_metricProjSet_iff_inner_le_zero hV_conv]
      refine ⟨h0V, fun v hv ↦ ?_⟩
      rw [sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [qArg, PiLp.smul_apply, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]
      linarith [show 0 ≤ v.ofLp 0 from hv]
    rw [hprojV, smul_zero, sub_zero]
  have hu_eval : chambollePockMetricProj A L B 2 (1 / 2) x₀ y₀ =
      WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-5 / 2]) := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_fst, chambollePockMetricProj_fst, hshift, hpZ]
    · simp only [WithLp.ofLp_snd, chambollePockMetricProj_snd]
      rw [hshift, hpZ, hsqrt2_52, hpZK]
      have harg : (2 * (1 / 2 : ℝ)) • L (WithLp.toLp 2 ![0, 1]) -
          (1 / 2 : ℝ) • L (WithLp.toLp 2 ![5, 1]) = WithLp.toLp 2 ![-5 / 2] := by
        ext i
        fin_cases i
        simp only [Fin.mk_zero, PiLp.sub_apply, PiLp.smul_apply, planarFirstCoordCLM_apply_zero,
          Matrix.cons_val_zero, smul_eq_mul, L]
        norm_num
      rw [harg, hresB]
  have hexu := (existsUnique_fixedPoint_metricNorm_eq_metricInfDist hA_max hB_max hA_para hB_para
    zero_lt_two (by norm_num) hiso hker x₀ y₀).1
  exact ⟨hA_max, hB_max, hA_para, hB_para, hiso, hker, hZ, hK, hu_eval, hexu⟩

end PlanarToLineBenchmark

end Papers.arxiv_2412_11880
