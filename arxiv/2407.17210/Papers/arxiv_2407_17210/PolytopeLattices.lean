module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_17210.Spatial
public import Papers.arxiv_2407_17210.SmallConfigs

/-!
# Polytope-Generated Convex Hull Lattices $\mathscr{K}_k^d(S)$

Formalization of the Section 5 generalization of convex hull lattices to families of bounded convex
polytopes of affine dimension at most $k$ from Carles Cardó, *Convex hull lattices point generated*
(`arXiv:2407.17210v1`):

* Extreme-point union `polytopeExtremePoints` and finite-dimensional Krein-Milman identity
  `convexHull_eq_convexHull_extremePoints_finset` for convex hulls of finite point sets.
* Specialization $\mathscr{K}_0^d(X) = \mathscr{K}^d(X)$ (`isBoundedPolytopeAtMost_zero_singleton`,
  `chLatticePolytopes_singletons`) and the triangle segment example
  $\mathscr{K}_1^2(\{ab, \{c\}\}) \le \mathscr{K}_0^2(\{a, b, c\})$
  (`triangle_segment_chLatticePolytopes_le`).
* General sublattice inclusion $\mathscr{K}_k^d(S) \le \mathscr{K}_0^d(\mathrm{Extrem}(S))$
  (`chLatticePolytopes_le_chLattice_extremePoints`) and finiteness transfer
  (`finite_chLatticePolytopes_of_finite_extremePoints`).
* Separation of converse finiteness on $V_5$: $\mathscr{K}_1^2(\{ad, \{e\}, bc\})$ is finite (of
  exact cardinality $9$) whereas $\mathscr{K}_0^2(\mathrm{Extrem}(\{ad, \{e\}, bc\})) =
  \mathscr{K}_0^2(V_5)$ is infinite (`v5_polytopes_finite_vs_extremePoints_infinite`).
* Bergman's regular hexagon main-diagonals example: for consecutive vertices $a_0, \dots, a_5$ of
  the regular hexagon, $\mathscr{K}_1^2(\{a_0a_3, a_1a_4, a_2a_5\})$ is infinite
  (`regularHexagon_diagonals_chLatticePolytopes_infinite`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Extreme points of bounded polytopes and sublattice inclusion -/

section PolytopeSublatticeInclusion

/-- Union of the extreme points $\mathrm{Extrem}(\mathcal{F}) = \bigcup_{P \in \mathcal{F}}
\mathrm{ext}(P)$ of a family $\mathcal{F}$ of convex sets. -/
def polytopeExtremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℱ : Set (ConvexLattice E)) : Set E :=
  ⋃ P ∈ ℱ, (P : Set E).extremePoints ℝ

lemma mem_polytopeExtremePoints_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ℱ : Set (ConvexLattice E)} {x : E} :
    x ∈ polytopeExtremePoints ℱ ↔ ∃ P ∈ ℱ, x ∈ (P : Set E).extremePoints ℝ := by
  simp [polytopeExtremePoints]

private lemma finrank_vectorSpan_singleton_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) : Module.finrank ℝ (vectorSpan ℝ (({x} : Finset E) : Set E)) = 0 := by
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

private lemma finrank_vectorSpan_pair_le_one {E : Type*} [DecidableEq E] [AddCommGroup E]
    [Module ℝ E] (x y : E) :
    Module.finrank ℝ (vectorSpan ℝ (({x, y} : Finset E) : Set E)) ≤ 1 := by
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact collinear_iff_finrank_le_one.mp (collinear_pair ℝ x y)

/-- Every singleton convex set is a bounded convex polytope of affine dimension at most $0$. -/
lemma isBoundedPolytopeAtMost_zero_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    IsBoundedPolytopeAtMost 0 (singletonConvex x) := by
  classical
  rw [isBoundedPolytopeAtMost_iff]
  exact ⟨{x}, by simp [coe_singletonConvex], (finrank_vectorSpan_singleton_eq_zero x).le⟩

/-- Finite-point Krein-Milman theorem in an arbitrary real vector space: the convex hull of any
finite set `S` equals the convex hull of the extreme points of `convexHull ℝ S`. -/
theorem convexHull_eq_convexHull_extremePoints_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) :
    convexHull ℝ (S : Set E) = convexHull ℝ ((convexHull ℝ (S : Set E)).extremePoints ℝ) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    let P : Set E := convexHull ℝ (S : Set E)
    by_cases hred : ∃ x₀ ∈ S, x₀ ∈ convexHull ℝ ((S.erase x₀ : Finset E) : Set E)
    · obtain ⟨x₀, hx₀S, hx₀_ch⟩ := hred
      have hP_eq : convexHull ℝ ((S.erase x₀ : Finset E) : Set E) = P :=
        Subset.antisymm
          (convexHull_mono fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_erase hz))
          (convexHull_min (fun z hz ↦ by
            by_cases hzx : z = x₀
            · exact hzx ▸ hx₀_ch
            · exact subset_convexHull ℝ _
                (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hz⟩)))
            (convex_convexHull ℝ _))
      have hstep := ih (S.erase x₀) (Finset.erase_ssubset hx₀S)
      rwa [hP_eq] at hstep
    · push Not at hred
      refine Subset.antisymm (convexHull_min (fun x hxS ↦ ?_) (convex_convexHull ℝ _))
        (convexHull_min extremePoints_subset (convex_convexHull ℝ _))
      refine subset_convexHull ℝ _ ?_
      rw [(convex_convexHull ℝ (S : Set E)).mem_extremePoints_iff_convex_sdiff]
      refine ⟨subset_convexHull ℝ _ hxS, ?_⟩
      intro y ⟨hyP, hyx⟩ z ⟨hzP, hzx⟩ a b ha hb hab
      refine ⟨convex_convexHull ℝ _ hyP hzP ha hb hab, ?_⟩
      rw [mem_singleton_iff]
      intro hcomb_x
      have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 ↦ by
        subst h0; simp only [zero_add] at hab; subst hab
        exact hzx (by simpa using hcomb_x)
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ by
        subst h0; simp only [add_zero] at hab; subst hab
        exact hyx (by simpa using hcomb_x)
      obtain ⟨wy, hwy0, hwy1, hwy_eq⟩ := Finset.mem_convexHull'.mp hyP
      obtain ⟨wz, hwz0, hwz1, hwz_eq⟩ := Finset.mem_convexHull'.mp hzP
      let w : E → ℝ := fun u ↦ a * wy u + b * wz u
      have hw0 : ∀ u ∈ S, 0 ≤ w u := fun u hu ↦
        add_nonneg (mul_nonneg ha (hwy0 u hu)) (mul_nonneg hb (hwz0 u hu))
      have hw1 : ∑ u ∈ S, w u = 1 := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hwy1, hwz1, mul_one, hab]
      have hw_sum : ∑ u ∈ S, w u • u = x := by
        calc ∑ u ∈ S, w u • u
            = a • (∑ u ∈ S, wy u • u) + b • (∑ u ∈ S, wz u • u) := by
                simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          _ = x := by rw [hwy_eq, hwz_eq, hcomb_x]
      have hwy_le1 : wy x ≤ 1 := by
        rw [← hwy1]; exact Finset.single_le_sum hwy0 hxS
      have hwz_le1 : wz x ≤ 1 := by
        rw [← hwz1]; exact Finset.single_le_sum hwz0 hxS
      have hwx_le1 : w x ≤ 1 := by dsimp [w]; nlinarith
      rcases eq_or_lt_of_le hwx_le1 with hwx_eq1 | hwx_lt1
      · have hwy_x1 : wy x = 1 := by dsimp [w] at hwx_eq1; nlinarith
        have herase0 : ∑ u ∈ S.erase x, wy u = 0 := by
          have hsplit := Finset.add_sum_erase S wy hxS
          linarith
        have hall0 : ∀ u ∈ S.erase x, wy u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
            hwy0 u (Finset.mem_of_mem_erase hu)).mp herase0
        have hy_eq_x : y = x := by
          rw [← hwy_eq, ← Finset.add_sum_erase S (fun u ↦ wy u • u) hxS, hwy_x1, one_smul,
            Finset.sum_eq_zero fun u hu ↦ by rw [hall0 u hu, zero_smul], add_zero]
        exact hyx hy_eq_x
      · have h1w : 0 < 1 - w x := sub_pos.mpr hwx_lt1
        refine hred x hxS (Finset.mem_convexHull'.mpr ⟨fun u ↦ w u / (1 - w x),
          fun u hu ↦ div_nonneg (hw0 u (Finset.mem_of_mem_erase hu)) h1w.le, ?_, ?_⟩)
        · have hsplit := Finset.add_sum_erase S w hxS
          rw [← Finset.sum_div, show ∑ u ∈ S.erase x, w u = 1 - w x by linarith, div_self h1w.ne']
        · have hsplit := Finset.add_sum_erase S (fun u ↦ w u • u) hxS
          rw [hw_sum] at hsplit
          have herase_x : ∑ u ∈ S.erase x, w u • u = (1 - w x) • x := by
            calc ∑ u ∈ S.erase x, w u • u
                = x - w x • x := eq_sub_of_add_eq' hsplit
              _ = (1 - w x) • x := by rw [sub_smul, one_smul]
          calc ∑ u ∈ S.erase x, (w u / (1 - w x)) • u
              = (1 - w x)⁻¹ • ∑ u ∈ S.erase x, w u • u := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [div_eq_inv_mul, mul_smul]
            _ = x := by rw [herase_x, inv_smul_smul₀ h1w.ne']

/-- Triangle segment example: for any three points $a, b, c$ (in particular non-collinear in the
plane), the lattice $\mathscr{K}_1(\{ab, \{c\}\})$ is a sublattice of
$\mathscr{K}_0(\{a, b, c\})$. -/
theorem triangle_segment_chLatticePolytopes_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c : E) :
    let segAB : ConvexLattice E := mkConvex (segment ℝ a b) (convex_segment a b)
    IsBoundedPolytopeAtMost 1 segAB ∧
    IsBoundedPolytopeAtMost 1 (singletonConvex c) ∧
    chLatticePolytopes {segAB, singletonConvex c} ≤ chLattice ({a, b, c} : Set E) := by
  classical
  intro segAB
  refine ⟨?_, ?_, ?_⟩
  · rw [isBoundedPolytopeAtMost_iff]
    exact ⟨{a, b}, by simp [segAB, coe_mkConvex, convexHull_pair],
      finrank_vectorSpan_pair_le_one a b⟩
  · rw [isBoundedPolytopeAtMost_iff]
    exact ⟨{c}, by simp [coe_singletonConvex],
      (finrank_vectorSpan_singleton_eq_zero c).le.trans (Nat.zero_le 1)⟩
  · rw [chLatticePolytopes_def]
    refine sInf_le ⟨bot_mem_chLattice _, ?_⟩
    rintro P (rfl | rfl)
    · have heq : segAB = singletonConvex a ⊔ singletonConvex b := by
        apply SetLike.coe_injective
        dsimp only [segAB]
        rw [coe_mkConvex, coe_sup_convex, coe_singletonConvex, coe_singletonConvex,
          singleton_union, convexHull_pair]
      rw [heq]
      exact sup_mem_chLattice
        (singleton_mem_chLattice (by simp))
        (singleton_mem_chLattice (by simp))
    · exact singleton_mem_chLattice (by simp)

/-- For any family $\mathcal{F}$ of bounded convex polytopes of affine dimension at most $k$,
$\mathscr{K}_k(\mathcal{F})$ is a sublattice of the point-generated convex hull lattice
$\mathscr{K}_0(\mathrm{Extrem}(\mathcal{F}))$. -/
theorem chLatticePolytopes_le_chLattice_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {ℱ : Set (ConvexLattice E)} (hℱ : ∀ P ∈ ℱ, IsBoundedPolytopeAtMost k P) :
    chLatticePolytopes ℱ ≤ chLattice (polytopeExtremePoints ℱ) := by
  classical
  rw [chLatticePolytopes_def]
  refine sInf_le ⟨bot_mem_chLattice _, fun P hP ↦ ?_⟩
  obtain ⟨S, hPS, _⟩ := isBoundedPolytopeAtMost_iff.mp (hℱ P hP)
  have hext_sub : (P : Set E).extremePoints ℝ ⊆ (S : Set E) := by
    rw [hPS]; exact extremePoints_convexHull_subset
  have hext_fin : ((P : Set E).extremePoints ℝ).Finite := S.finite_toSet.subset hext_sub
  let F_ext : Finset E := hext_fin.toFinset
  have hF_coe : (F_ext : Set E) = (P : Set E).extremePoints ℝ := hext_fin.coe_toFinset
  have hP_eq : P = mkConvex (convexHull ℝ (F_ext : Set E)) (convex_convexHull ℝ _) := by
    apply SetLike.coe_injective
    rw [coe_mkConvex, hF_coe, hPS]
    exact convexHull_eq_convexHull_extremePoints_finset S
  rw [hP_eq]
  refine mkConvex_convexHull_finset_mem_chLattice fun x hx ↦ ?_
  rw [hF_coe] at hx
  exact mem_polytopeExtremePoints_iff.mpr ⟨P, hP, hx⟩

/-- Finiteness of the extreme-point lattice $\mathscr{K}_0(\mathrm{Extrem}(\mathcal{F}))$ implies
finiteness of the polytope-generated lattice $\mathscr{K}_k(\mathcal{F})$. -/
theorem finite_chLatticePolytopes_of_finite_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {ℱ : Set (ConvexLattice E)} (hℱ : ∀ P ∈ ℱ, IsBoundedPolytopeAtMost k P)
    (hfin : Finite (chLattice (polytopeExtremePoints ℱ))) :
    Finite (chLatticePolytopes ℱ) := by
  have hfin_set : (chLattice (polytopeExtremePoints ℱ) : Set (ConvexLattice E)).Finite :=
    Set.toFinite _
  exact (hfin_set.subset (chLatticePolytopes_le_chLattice_extremePoints hℱ)).to_subtype

end PolytopeSublatticeInclusion

/-! ### Converse failure on $V_5$: $\mathscr{K}_1^2(\{ad, \{e\}, bc\})$ is finite -/

section V5PolytopeCounterexample

private lemma segment_extremePoints_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {x y : E} :
    (segment ℝ x y).extremePoints ℝ = {x, y} := by
  rw [← convexHull_pair]
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  by_cases hxy : x = y
  · subst hxy
    simp [convexHull_singleton]
  · rintro z (rfl | rfl)
    · rw [(convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff]
      refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
      have hsub : convexHull ℝ ({z, y} : Set E) \ {z} =
          {q | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) • z + t • y = q} := by
        rw [convexHull_pair, segment_eq_image]
        ext q; simp only [mem_sdiff, mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
          refine ⟨t, lt_of_le_of_ne ht0 fun h0 ↦ hne (by simp [← h0]), ht1, rfl⟩
        · rintro ⟨t, ht0, ht1, rfl⟩
          refine ⟨⟨t, ⟨ht0.le, ht1⟩, rfl⟩, fun h ↦ ?_⟩
          have hsub0 : t • (y - z) = 0 := by
            calc t • (y - z) = ((1 - t) • z + t • y) - z := by module
              _ = 0 := sub_eq_zero.mpr h
          exact hxy (eq_of_sub_eq_zero ((smul_eq_zero.mp hsub0).resolve_left ht0.ne')).symm
      rw [hsub]
      rintro q₁ ⟨t₁, ht₁0, ht₁1, rfl⟩ q₂ ⟨t₂, ht₂0, ht₂1, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, by nlinarith, by
        rw [show (1 : ℝ) - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) by linarith]
        module⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        nlinarith
      · positivity
    · rw [pair_comm, (convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff]
      refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
      have hsub : convexHull ℝ ({z, x} : Set E) \ {z} =
          {q | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) • z + t • x = q} := by
        rw [convexHull_pair, segment_eq_image]
        ext q; simp only [mem_sdiff, mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
          refine ⟨t, lt_of_le_of_ne ht0 fun h0 ↦ hne (by simp [← h0]), ht1, rfl⟩
        · rintro ⟨t, ht0, ht1, rfl⟩
          refine ⟨⟨t, ⟨ht0.le, ht1⟩, rfl⟩, fun h ↦ ?_⟩
          have hsub0 : t • (x - z) = 0 := by
            calc t • (x - z) = ((1 - t) • z + t • x) - z := by module
              _ = 0 := sub_eq_zero.mpr h
          exact hxy (eq_of_sub_eq_zero ((smul_eq_zero.mp hsub0).resolve_left ht0.ne'))
      rw [hsub]
      rintro q₁ ⟨t₁, ht₁0, ht₁1, rfl⟩ q₂ ⟨t₂, ht₂0, ht₂1, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, by nlinarith, by
        rw [show (1 : ℝ) - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) by linarith]
        module⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        nlinarith
      · positivity

/-- Converse failure on $V_5 = \{a, b, c, d, e\}$: there exists a $V_5$ configuration such that for
$\mathcal{F} = \{ad, \{e\}, bc\}$, every element of $\mathcal{F}$ has affine dimension at most $1$,
$\mathrm{Extrem}(\mathcal{F}) = V_5$, $\mathscr{K}_1^2(\mathcal{F})$ is finite (of cardinality at
most $9$), yet $\mathscr{K}_0^2(\mathrm{Extrem}(\mathcal{F})) = \mathscr{K}^2(V_5)$ is infinite. -/
theorem v5_polytopes_finite_vs_extremePoints_infinite :
    ∃ (a b c d e : EuclideanPlane),
      let V₅ : Set EuclideanPlane := {a, b, c, d, e}
      let segAD : ConvexLattice EuclideanPlane := mkConvex (segment ℝ a d) (convex_segment a d)
      let ptE : ConvexLattice EuclideanPlane := singletonConvex e
      let segBC : ConvexLattice EuclideanPlane := mkConvex (segment ℝ b c) (convex_segment b c)
      let ℱ : Set (ConvexLattice EuclideanPlane) := {segAD, ptE, segBC}
      IsV5Config V₅ ∧
      (∀ P ∈ ℱ, IsBoundedPolytopeAtMost 1 P) ∧
      polytopeExtremePoints ℱ = V₅ ∧
      Finite (chLatticePolytopes ℱ) ∧
      Infinite (chLattice (polytopeExtremePoints ℱ)) := by
  let a : EuclideanPlane := planePt 0 0
  let b : EuclideanPlane := planePt 1 0
  let c : EuclideanPlane := planePt 2 0
  let d : EuclideanPlane := planePt 0 1
  let e : EuclideanPlane := planePt 0 2
  refine ⟨a, b, c, d, e, ?_⟩
  intro V₅ segAD ptE segBC ℱ
  have hs_abc : Sbtw ℝ a b c :=
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [a, b, c, AffineMap.lineMap_apply_module]⟩,
     by simp [a, b, planePt_ext_iff], by simp [b, c, planePt_ext_iff]⟩
  have hs_ade : Sbtw ℝ a d e :=
    ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp [a, d, e, AffineMap.lineMap_apply_module]⟩,
     by simp [a, d, planePt_ext_iff], by simp [d, e, planePt_ext_iff]⟩
  have hV5 : IsV5Config V₅ := isV5Config_iff.mpr ⟨a, b, c, d, e, rfl, hs_abc, hs_ade,
    fun hcol ↦ not_collinear_of_det_ne_zero (a := a) (b := b) (c := d)
      (by simp [a, b, d]) (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
  have hdim1 : ∀ P ∈ ℱ, IsBoundedPolytopeAtMost 1 P := by
    classical
    rintro P (rfl | rfl | rfl)
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{a, d},
        by simp [segAD, coe_mkConvex, convexHull_pair],
        finrank_vectorSpan_pair_le_one a d⟩
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{e}, by simp [ptE, coe_singletonConvex],
        (finrank_vectorSpan_singleton_eq_zero e).le.trans (Nat.zero_le 1)⟩
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{b, c},
        by simp [segBC, coe_mkConvex, convexHull_pair],
        finrank_vectorSpan_pair_le_one b c⟩
  have hext_eq : polytopeExtremePoints ℱ = V₅ := by
    ext z
    simp only [mem_polytopeExtremePoints_iff, ℱ, mem_insert_iff, mem_singleton_iff]
    have hptE_ext : (ptE : Set EuclideanPlane).extremePoints ℝ = {e} := by
      rw [show (ptE : Set EuclideanPlane) = segment ℝ e e by simp [ptE, coe_singletonConvex],
        segment_extremePoints_pair, pair_eq_singleton]
    constructor
    · rintro ⟨_, rfl | rfl | rfl, hz⟩
      · rw [coe_mkConvex, segment_extremePoints_pair] at hz
        rcases hz with rfl | rfl <;> simp [V₅]
      · rw [hptE_ext, mem_singleton_iff] at hz
        subst hz; simp [V₅]
      · rw [coe_mkConvex, segment_extremePoints_pair] at hz
        rcases hz with rfl | rfl <;> simp [V₅]
    · simp only [V₅, mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨segAD, Or.inl rfl, by rw [coe_mkConvex, segment_extremePoints_pair]; simp⟩
      · exact ⟨segBC, Or.inr (Or.inr rfl),
          by rw [coe_mkConvex, segment_extremePoints_pair]; simp⟩
      · exact ⟨segBC, Or.inr (Or.inr rfl),
          by rw [coe_mkConvex, segment_extremePoints_pair]; simp⟩
      · exact ⟨segAD, Or.inl rfl, by rw [coe_mkConvex, segment_extremePoints_pair]; simp⟩
      · exact ⟨ptE, Or.inr (Or.inl rfl), by rw [hptE_ext]; simp⟩
  -- Explicit 9-element sublattice closed under `⊔` and `⊓` via linear inequalities!
  have hconv₅ : Convex ℝ {p : EuclideanPlane |
      0 ≤ p 1 ∧ 2 ≤ 2 * p 0 + p 1 ∧ p 0 + 2 * p 1 ≤ 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hconv₆ : Convex ℝ {p : EuclideanPlane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + 2 * p 1 ≤ 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hconv₇ : Convex ℝ {p : EuclideanPlane |
      0 ≤ p 1 ∧ 2 ≤ 2 * p 0 + p 1 ∧ p 0 + p 1 ≤ 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hconv₈ : Convex ℝ {p : EuclideanPlane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  let E₀ : ConvexLattice EuclideanPlane := ⊥
  let E₁ : ConvexLattice EuclideanPlane := segAD
  let E₂ : ConvexLattice EuclideanPlane := ptE
  let E₃ : ConvexLattice EuclideanPlane := mkConvex (segment ℝ a e) (convex_segment a e)
  let E₄ : ConvexLattice EuclideanPlane := segBC
  let E₅ : ConvexLattice EuclideanPlane := mkConvex _ hconv₅
  let E₆ : ConvexLattice EuclideanPlane := mkConvex _ hconv₆
  let E₇ : ConvexLattice EuclideanPlane := mkConvex _ hconv₇
  let E₈ : ConvexLattice EuclideanPlane := mkConvex _ hconv₈
  -- Explicit coordinate characterizations of `E₁ .. E₈`
  have hE₁_mem (p : EuclideanPlane) :
      p ∈ (E₁ : Set EuclideanPlane) ↔ p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
    simp only [E₁, segAD, coe_mkConvex, segment_eq_image, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp [a, d, ht0, ht1]
    · rintro ⟨hp0, hp10, hp11⟩
      exact ⟨p 1, ⟨hp10, hp11⟩, PiLp.ext fun k ↦ by fin_cases k <;> simp [a, d, hp0]⟩
  have hE₂_mem (p : EuclideanPlane) :
      p ∈ (E₂ : Set EuclideanPlane) ↔ p 0 = 0 ∧ p 1 = 2 := by
    simp only [E₂, ptE, coe_singletonConvex, mem_singleton_iff]
    exact ⟨fun h ↦ by subst h; simp [e],
      fun ⟨h0, h1⟩ ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp [e, h0, h1]⟩
  have hE₃_mem (p : EuclideanPlane) :
      p ∈ (E₃ : Set EuclideanPlane) ↔ p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 := by
    simp only [E₃, coe_mkConvex, segment_eq_image, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [a, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero,
        planePt_apply_one]
      exact ⟨by ring, by linarith, by linarith⟩
    · rintro ⟨hp0, hp10, hp12⟩
      exact ⟨p 1 / 2, ⟨by linarith, by linarith⟩,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [a, e, hp0]⟩
  have hE₄_mem (p : EuclideanPlane) :
      p ∈ (E₄ : Set EuclideanPlane) ↔ 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = 0 := by
    simp only [E₄, segBC, coe_mkConvex, segment_eq_image, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [b, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero,
        planePt_apply_one]
      exact ⟨by linarith, by linarith, by ring⟩
    · rintro ⟨hp01, hp02, hp1⟩
      exact ⟨p 0 - 1, ⟨by linarith, by linarith⟩,
        PiLp.ext fun k ↦ by fin_cases k <;> simp [b, c, hp1]; ring⟩
  have hE₅_mem (p : EuclideanPlane) :
      p ∈ (E₅ : Set EuclideanPlane) ↔ 0 ≤ p 1 ∧ 2 ≤ 2 * p 0 + p 1 ∧ p 0 + 2 * p 1 ≤ 2 := by
    dsimp only [E₅]; rw [coe_mkConvex]; rfl
  have hE₆_mem (p : EuclideanPlane) :
      p ∈ (E₆ : Set EuclideanPlane) ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + 2 * p 1 ≤ 2 := by
    dsimp only [E₆]; rw [coe_mkConvex]; rfl
  have hE₇_mem (p : EuclideanPlane) :
      p ∈ (E₇ : Set EuclideanPlane) ↔ 0 ≤ p 1 ∧ 2 ≤ 2 * p 0 + p 1 ∧ p 0 + p 1 ≤ 2 := by
    dsimp only [E₇]; rw [coe_mkConvex]; rfl
  have hE₈_mem (p : EuclideanPlane) :
      p ∈ (E₈ : Set EuclideanPlane) ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 2 := by
    dsimp only [E₈]; rw [coe_mkConvex]; rfl
  -- Key lattice relations among `E₀ .. E₈`
  have h12_sup : E₁ ⊔ E₂ = E₃ := by
    apply SetLike.coe_injective
    rw [coe_sup_convex]
    refine Subset.antisymm (convexHull_min (fun p hp ↦ ?_) (convex_coe E₃)) fun p hp ↦ ?_
    · rcases hp with hp1 | hp2
      · rw [hE₁_mem] at hp1; rw [hE₃_mem]; exact ⟨hp1.1, hp1.2.1, by linarith⟩
      · rw [hE₂_mem] at hp2; rw [hE₃_mem]; exact ⟨hp2.1, by linarith, by linarith⟩
    · rw [hE₃_mem] at hp
      have hp_seg : p ∈ segment ℝ a e := by
        have h := (hE₃_mem p).mpr hp
        dsimp only [E₃] at h
        rwa [coe_mkConvex] at h
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Or.inl ((hE₁_mem a).mpr (by simp [a]))))
        (subset_convexHull ℝ _ (Or.inr ((hE₂_mem e).mpr (by simp [e])))) hp_seg
  have h14_sup : E₁ ⊔ E₄ = E₆ := by
    apply SetLike.coe_injective
    rw [coe_sup_convex]
    refine Subset.antisymm (convexHull_min (fun p hp ↦ ?_) (convex_coe E₆)) fun p hp ↦ ?_
    · rw [hE₆_mem]
      rcases hp with hp1 | hp4
      · rw [hE₁_mem] at hp1; exact ⟨by linarith, hp1.2.1, by linarith⟩
      · rw [hE₄_mem] at hp4; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [hE₆_mem] at hp
      have hp_comb : (1 - p 0 / 2 - p 1) • a + p 1 • d + (p 0 / 2) • c = p :=
        PiLp.ext fun k ↦ by fin_cases k <;> simp [a, d, c]
      refine mem_convexHull_of_exists_fintype ![1 - p 0 / 2 - p 1, p 1, p 0 / 2] ![a, d, c]
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (by rw [Fin.sum_univ_three]; dsimp; ring)
        (fun i ↦ ?_) (by simpa [Fin.sum_univ_three] using hp_comb)
      fin_cases i
      · exact Or.inl ((hE₁_mem a).mpr (by simp [a]))
      · exact Or.inl ((hE₁_mem d).mpr (by simp [d]))
      · exact Or.inr ((hE₄_mem c).mpr (by simp [c]))
  have h24_sup : E₂ ⊔ E₄ = E₇ := by
    apply SetLike.coe_injective
    rw [coe_sup_convex]
    refine Subset.antisymm (convexHull_min (fun p hp ↦ ?_) (convex_coe E₇)) fun p hp ↦ ?_
    · rw [hE₇_mem]
      rcases hp with hp2 | hp4
      · rw [hE₂_mem] at hp2; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [hE₄_mem] at hp4; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [hE₇_mem] at hp
      have hp_comb :
          (p 1 / 2) • e + (2 - p 0 - p 1) • b + (p 0 + p 1 / 2 - 1) • c = p :=
        PiLp.ext fun k ↦ by
          fin_cases k
          · simp [e, b, c]; ring
          · simp [e, b, c]
      refine mem_convexHull_of_exists_fintype
        ![p 1 / 2, 2 - p 0 - p 1, p 0 + p 1 / 2 - 1] ![e, b, c]
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (by rw [Fin.sum_univ_three]; dsimp; ring)
        (fun i ↦ ?_) (by simpa [Fin.sum_univ_three] using hp_comb)
      fin_cases i
      · exact Or.inl ((hE₂_mem e).mpr (by simp [e]))
      · exact Or.inr ((hE₄_mem b).mpr (by simp [b]))
      · exact Or.inr ((hE₄_mem c).mpr (by simp [c]))
  have h34_sup : E₃ ⊔ E₄ = E₈ := by
    apply SetLike.coe_injective
    rw [coe_sup_convex]
    refine Subset.antisymm (convexHull_min (fun p hp ↦ ?_) (convex_coe E₈)) fun p hp ↦ ?_
    · rw [hE₈_mem]
      rcases hp with hp3 | hp4
      · rw [hE₃_mem] at hp3; exact ⟨by linarith, hp3.2.1, by linarith⟩
      · rw [hE₄_mem] at hp4; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [hE₈_mem] at hp
      have hp_comb :
          (1 - p 0 / 2 - p 1 / 2) • a + (p 1 / 2) • e + (p 0 / 2) • c = p :=
        PiLp.ext fun k ↦ by fin_cases k <;> simp [a, e, c]
      refine mem_convexHull_of_exists_fintype
        ![1 - p 0 / 2 - p 1 / 2, p 1 / 2, p 0 / 2] ![a, e, c]
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (by rw [Fin.sum_univ_three]; dsimp; ring)
        (fun i ↦ ?_) (by simpa [Fin.sum_univ_three] using hp_comb)
      fin_cases i
      · exact Or.inl ((hE₃_mem a).mpr (by simp [a]))
      · exact Or.inl ((hE₃_mem e).mpr (by simp [e]))
      · exact Or.inr ((hE₄_mem c).mpr (by simp [c]))
  -- Order inclusions among `E₀ .. E₈`
  have h1_le_3 : E₁ ≤ E₃ := le_sup_left.trans h12_sup.le
  have h2_le_3 : E₂ ≤ E₃ := le_sup_right.trans h12_sup.le
  have h4_le_5 : E₄ ≤ E₅ := coe_le_coe.mp fun p hp ↦ by
    rw [hE₄_mem] at hp; rw [hE₅_mem]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h5_le_6 : E₅ ≤ E₆ := coe_le_coe.mp fun p hp ↦ by
    rw [hE₅_mem] at hp; rw [hE₆_mem]
    exact ⟨by linarith, hp.1, hp.2.2⟩
  have h5_le_7 : E₅ ≤ E₇ := coe_le_coe.mp fun p hp ↦ by
    rw [hE₅_mem] at hp; rw [hE₇_mem]
    exact ⟨hp.1, hp.2.1, by linarith⟩
  have h6_le_8 : E₆ ≤ E₈ := by rw [← h14_sup, ← h34_sup]; exact sup_le_sup_right h1_le_3 E₄
  have h7_le_8 : E₇ ≤ E₈ := by rw [← h24_sup, ← h34_sup]; exact sup_le_sup_right h2_le_3 E₄
  have h1_le_6 : E₁ ≤ E₆ := le_sup_left.trans h14_sup.le
  have h2_le_7 : E₂ ≤ E₇ := le_sup_left.trans h24_sup.le
  have h3_le_8 : E₃ ≤ E₈ := le_sup_left.trans h34_sup.le
  have h67_sup : E₆ ⊔ E₇ = E₈ := by
    rw [← h14_sup, ← h24_sup, sup_sup_sup_comm, sup_idem, h12_sup, h34_sup]
  have h67_inf : E₆ ⊓ E₇ = E₅ := by
    apply SetLike.coe_injective
    ext p; simp only [coe_inf_convex, mem_inter_iff, hE₅_mem, hE₆_mem, hE₇_mem]
    exact ⟨fun ⟨h6, h7⟩ ↦ ⟨h6.2.1, h7.2.1, h6.2.2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, h1, h3⟩, ⟨h1, h2, by linarith⟩⟩⟩
  let elem : Fin 9 → ConvexLattice EuclideanPlane := fun i ↦
    match i.1 with
    | 0 => E₀ | 1 => E₁ | 2 => E₂ | 3 => E₃ | 4 => E₄
    | 5 => E₅ | 6 => E₆ | 7 => E₇ | _ => E₈
  have hsup_closed : ∀ i j : Fin 9, ∃ k : Fin 9, elem i ⊔ elem j = elem k := by
    have h15 : E₁ ⊔ E₅ = E₆ := le_antisymm (sup_le h1_le_6 h5_le_6)
      (h14_sup ▸ sup_le_sup_left h4_le_5 E₁)
    have h17 : E₁ ⊔ E₇ = E₈ := by
      rw [← h24_sup, ← sup_assoc, h12_sup, h34_sup]
    have h25 : E₂ ⊔ E₅ = E₇ := le_antisymm (sup_le h2_le_7 h5_le_7)
      (h24_sup ▸ sup_le_sup_left h4_le_5 E₂)
    have h26 : E₂ ⊔ E₆ = E₈ := by
      rw [← h14_sup, ← sup_assoc, sup_comm E₂ E₁, h12_sup, h34_sup]
    have h35 : E₃ ⊔ E₅ = E₈ := le_antisymm (sup_le h3_le_8 (h5_le_6.trans h6_le_8))
      (h34_sup ▸ sup_le_sup_left h4_le_5 E₃)
    have h36 : E₃ ⊔ E₆ = E₈ := le_antisymm (sup_le h3_le_8 h6_le_8)
      (h34_sup ▸ sup_le_sup_left (le_sup_right.trans h14_sup.le) E₃)
    have h37 : E₃ ⊔ E₇ = E₈ := le_antisymm (sup_le h3_le_8 h7_le_8)
      (h34_sup ▸ sup_le_sup_left (le_sup_right.trans h24_sup.le) E₃)
    suffices hord : ∀ a' b' : Fin 9, a' ≤ b' → ∃ k : Fin 9, elem a' ⊔ elem b' = elem k by
      intro i j
      rcases le_total i j with hij | hji
      · exact hord i j hij
      · obtain ⟨k, hk⟩ := hord j i hji
        exact ⟨k, (sup_comm _ _).trans hk⟩
    intro a' b' hab
    exact match a', b', hab with
      | ⟨0, _⟩, b, _ => ⟨b, bot_sup_eq _⟩
      | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨1, sup_idem _⟩
      | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨3, h12_sup⟩
      | ⟨1, _⟩, ⟨3, _⟩, _ => ⟨3, sup_eq_right.mpr h1_le_3⟩
      | ⟨1, _⟩, ⟨4, _⟩, _ => ⟨6, h14_sup⟩
      | ⟨1, _⟩, ⟨5, _⟩, _ => ⟨6, h15⟩
      | ⟨1, _⟩, ⟨6, _⟩, _ => ⟨6, sup_eq_right.mpr h1_le_6⟩
      | ⟨1, _⟩, ⟨7, _⟩, _ => ⟨8, h17⟩
      | ⟨1, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr (h1_le_3.trans h3_le_8)⟩
      | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨2, sup_idem _⟩
      | ⟨2, _⟩, ⟨3, _⟩, _ => ⟨3, sup_eq_right.mpr h2_le_3⟩
      | ⟨2, _⟩, ⟨4, _⟩, _ => ⟨7, h24_sup⟩
      | ⟨2, _⟩, ⟨5, _⟩, _ => ⟨7, h25⟩
      | ⟨2, _⟩, ⟨6, _⟩, _ => ⟨8, h26⟩
      | ⟨2, _⟩, ⟨7, _⟩, _ => ⟨7, sup_eq_right.mpr h2_le_7⟩
      | ⟨2, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr (h2_le_3.trans h3_le_8)⟩
      | ⟨3, _⟩, ⟨3, _⟩, _ => ⟨3, sup_idem _⟩
      | ⟨3, _⟩, ⟨4, _⟩, _ => ⟨8, h34_sup⟩
      | ⟨3, _⟩, ⟨5, _⟩, _ => ⟨8, h35⟩
      | ⟨3, _⟩, ⟨6, _⟩, _ => ⟨8, h36⟩
      | ⟨3, _⟩, ⟨7, _⟩, _ => ⟨8, h37⟩
      | ⟨3, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr h3_le_8⟩
      | ⟨4, _⟩, ⟨4, _⟩, _ => ⟨4, sup_idem _⟩
      | ⟨4, _⟩, ⟨5, _⟩, _ => ⟨5, sup_eq_right.mpr h4_le_5⟩
      | ⟨4, _⟩, ⟨6, _⟩, _ => ⟨6, sup_eq_right.mpr (h4_le_5.trans h5_le_6)⟩
      | ⟨4, _⟩, ⟨7, _⟩, _ => ⟨7, sup_eq_right.mpr (h4_le_5.trans h5_le_7)⟩
      | ⟨4, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr (h4_le_5.trans (h5_le_6.trans h6_le_8))⟩
      | ⟨5, _⟩, ⟨5, _⟩, _ => ⟨5, sup_idem _⟩
      | ⟨5, _⟩, ⟨6, _⟩, _ => ⟨6, sup_eq_right.mpr h5_le_6⟩
      | ⟨5, _⟩, ⟨7, _⟩, _ => ⟨7, sup_eq_right.mpr h5_le_7⟩
      | ⟨5, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr (h5_le_6.trans h6_le_8)⟩
      | ⟨6, _⟩, ⟨6, _⟩, _ => ⟨6, sup_idem _⟩
      | ⟨6, _⟩, ⟨7, _⟩, _ => ⟨8, h67_sup⟩
      | ⟨6, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr h6_le_8⟩
      | ⟨7, _⟩, ⟨7, _⟩, _ => ⟨7, sup_idem _⟩
      | ⟨7, _⟩, ⟨8, _⟩, _ => ⟨8, sup_eq_right.mpr h7_le_8⟩
      | ⟨8, _⟩, ⟨8, _⟩, _ => ⟨8, sup_idem _⟩
      | ⟨_ + 9, ha⟩, _, _ => absurd ha (by omega)
      | _, ⟨_ + 9, hb⟩, _ => absurd hb (by omega)
      | ⟨n + 1, _⟩, ⟨0, _⟩, h => by change n + 1 ≤ 0 at h; omega
      | ⟨n + 2, _⟩, ⟨1, _⟩, h => by change n + 2 ≤ 1 at h; omega
      | ⟨n + 3, _⟩, ⟨2, _⟩, h => by change n + 3 ≤ 2 at h; omega
      | ⟨n + 4, _⟩, ⟨3, _⟩, h => by change n + 4 ≤ 3 at h; omega
      | ⟨n + 5, _⟩, ⟨4, _⟩, h => by change n + 5 ≤ 4 at h; omega
      | ⟨n + 6, _⟩, ⟨5, _⟩, h => by change n + 6 ≤ 5 at h; omega
      | ⟨n + 7, _⟩, ⟨6, _⟩, h => by change n + 7 ≤ 6 at h; omega
      | ⟨n + 8, _⟩, ⟨7, _⟩, h => by change n + 8 ≤ 7 at h; omega
  have hinf_closed : ∀ i j : Fin 9, ∃ k : Fin 9, elem i ⊓ elem j = elem k := by
    have h12_inf : E₁ ⊓ E₂ = E₀ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₁_mem, hE₂_mem, E₀, coe_bot_convex, mem_inter_iff,
        mem_empty_iff_false, iff_false, not_and]; intros; linarith
    have h35_inf : E₃ ⊓ E₅ = E₀ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₃_mem, hE₅_mem, E₀, coe_bot_convex,
        mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intros; linarith
    have h34_inf : E₃ ⊓ E₄ = E₀ := le_bot_iff.mp
      ((inf_le_inf_left E₃ h4_le_5).trans h35_inf.le)
    have h14_inf : E₁ ⊓ E₄ = E₀ := le_bot_iff.mp
      ((inf_le_inf_right E₄ h1_le_3).trans h34_inf.le)
    have h15_inf : E₁ ⊓ E₅ = E₀ := le_bot_iff.mp
      ((inf_le_inf_right E₅ h1_le_3).trans h35_inf.le)
    have h24_inf : E₂ ⊓ E₄ = E₀ := le_bot_iff.mp
      ((inf_le_inf_right E₄ h2_le_3).trans h34_inf.le)
    have h25_inf : E₂ ⊓ E₅ = E₀ := le_bot_iff.mp
      ((inf_le_inf_right E₅ h2_le_3).trans h35_inf.le)
    have h26_inf : E₂ ⊓ E₆ = E₀ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₂_mem, hE₆_mem, E₀, coe_bot_convex,
        mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intros; linarith
    have h17_inf : E₁ ⊓ E₇ = E₀ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₁_mem, hE₇_mem, E₀, coe_bot_convex,
        mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intros; linarith
    have h36_inf : E₃ ⊓ E₆ = E₁ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₃_mem, hE₁_mem, hE₆_mem, mem_inter_iff]
      exact ⟨fun ⟨⟨h0, h1, _⟩, ⟨_, _, h2⟩⟩ ↦ ⟨h0, h1, by linarith⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1, by linarith⟩, ⟨by linarith, h1, by linarith⟩⟩⟩
    have h37_inf : E₃ ⊓ E₇ = E₂ := SetLike.coe_injective <| by
      ext p; simp only [coe_inf_convex, hE₃_mem, hE₂_mem, hE₇_mem, mem_inter_iff]
      exact ⟨fun ⟨⟨h0, _, h2⟩, ⟨_, h3, _⟩⟩ ↦ ⟨h0, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩⟩
    suffices hord : ∀ a' b' : Fin 9, a' ≤ b' → ∃ k : Fin 9, elem a' ⊓ elem b' = elem k by
      intro i j
      rcases le_total i j with hij | hji
      · exact hord i j hij
      · obtain ⟨k, hk⟩ := hord j i hji
        exact ⟨k, (inf_comm _ _).trans hk⟩
    intro a' b' hab
    exact match a', b', hab with
      | ⟨0, _⟩, _, _ => ⟨0, bot_inf_eq _⟩
      | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨1, inf_idem _⟩
      | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨0, h12_inf⟩
      | ⟨1, _⟩, ⟨3, _⟩, _ => ⟨1, inf_eq_left.mpr h1_le_3⟩
      | ⟨1, _⟩, ⟨4, _⟩, _ => ⟨0, h14_inf⟩
      | ⟨1, _⟩, ⟨5, _⟩, _ => ⟨0, h15_inf⟩
      | ⟨1, _⟩, ⟨6, _⟩, _ => ⟨1, inf_eq_left.mpr h1_le_6⟩
      | ⟨1, _⟩, ⟨7, _⟩, _ => ⟨0, h17_inf⟩
      | ⟨1, _⟩, ⟨8, _⟩, _ => ⟨1, inf_eq_left.mpr (h1_le_3.trans h3_le_8)⟩
      | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨2, inf_idem _⟩
      | ⟨2, _⟩, ⟨3, _⟩, _ => ⟨2, inf_eq_left.mpr h2_le_3⟩
      | ⟨2, _⟩, ⟨4, _⟩, _ => ⟨0, h24_inf⟩
      | ⟨2, _⟩, ⟨5, _⟩, _ => ⟨0, h25_inf⟩
      | ⟨2, _⟩, ⟨6, _⟩, _ => ⟨0, h26_inf⟩
      | ⟨2, _⟩, ⟨7, _⟩, _ => ⟨2, inf_eq_left.mpr h2_le_7⟩
      | ⟨2, _⟩, ⟨8, _⟩, _ => ⟨2, inf_eq_left.mpr (h2_le_3.trans h3_le_8)⟩
      | ⟨3, _⟩, ⟨3, _⟩, _ => ⟨3, inf_idem _⟩
      | ⟨3, _⟩, ⟨4, _⟩, _ => ⟨0, h34_inf⟩
      | ⟨3, _⟩, ⟨5, _⟩, _ => ⟨0, h35_inf⟩
      | ⟨3, _⟩, ⟨6, _⟩, _ => ⟨1, h36_inf⟩
      | ⟨3, _⟩, ⟨7, _⟩, _ => ⟨2, h37_inf⟩
      | ⟨3, _⟩, ⟨8, _⟩, _ => ⟨3, inf_eq_left.mpr h3_le_8⟩
      | ⟨4, _⟩, ⟨4, _⟩, _ => ⟨4, inf_idem _⟩
      | ⟨4, _⟩, ⟨5, _⟩, _ => ⟨4, inf_eq_left.mpr h4_le_5⟩
      | ⟨4, _⟩, ⟨6, _⟩, _ => ⟨4, inf_eq_left.mpr (h4_le_5.trans h5_le_6)⟩
      | ⟨4, _⟩, ⟨7, _⟩, _ => ⟨4, inf_eq_left.mpr (h4_le_5.trans h5_le_7)⟩
      | ⟨4, _⟩, ⟨8, _⟩, _ => ⟨4, inf_eq_left.mpr (h4_le_5.trans (h5_le_6.trans h6_le_8))⟩
      | ⟨5, _⟩, ⟨5, _⟩, _ => ⟨5, inf_idem _⟩
      | ⟨5, _⟩, ⟨6, _⟩, _ => ⟨5, inf_eq_left.mpr h5_le_6⟩
      | ⟨5, _⟩, ⟨7, _⟩, _ => ⟨5, inf_eq_left.mpr h5_le_7⟩
      | ⟨5, _⟩, ⟨8, _⟩, _ => ⟨5, inf_eq_left.mpr (h5_le_6.trans h6_le_8)⟩
      | ⟨6, _⟩, ⟨6, _⟩, _ => ⟨6, inf_idem _⟩
      | ⟨6, _⟩, ⟨7, _⟩, _ => ⟨5, h67_inf⟩
      | ⟨6, _⟩, ⟨8, _⟩, _ => ⟨6, inf_eq_left.mpr h6_le_8⟩
      | ⟨7, _⟩, ⟨7, _⟩, _ => ⟨7, inf_idem _⟩
      | ⟨7, _⟩, ⟨8, _⟩, _ => ⟨7, inf_eq_left.mpr h7_le_8⟩
      | ⟨8, _⟩, ⟨8, _⟩, _ => ⟨8, inf_idem _⟩
      | ⟨_ + 9, ha⟩, _, _ => absurd ha (by omega)
      | _, ⟨_ + 9, hb⟩, _ => absurd hb (by omega)
      | ⟨n + 1, _⟩, ⟨0, _⟩, h => by change n + 1 ≤ 0 at h; omega
      | ⟨n + 2, _⟩, ⟨1, _⟩, h => by change n + 2 ≤ 1 at h; omega
      | ⟨n + 3, _⟩, ⟨2, _⟩, h => by change n + 3 ≤ 2 at h; omega
      | ⟨n + 4, _⟩, ⟨3, _⟩, h => by change n + 4 ≤ 3 at h; omega
      | ⟨n + 5, _⟩, ⟨4, _⟩, h => by change n + 5 ≤ 4 at h; omega
      | ⟨n + 6, _⟩, ⟨5, _⟩, h => by change n + 6 ≤ 5 at h; omega
      | ⟨n + 7, _⟩, ⟨6, _⟩, h => by change n + 7 ≤ 6 at h; omega
      | ⟨n + 8, _⟩, ⟨7, _⟩, h => by change n + 8 ≤ 7 at h; omega
  let L₉ : Sublattice (ConvexLattice EuclideanPlane) :=
    { carrier := range elem
      supClosed' := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := hsup_closed i j
        exact ⟨k, hk.symm⟩
      infClosed' := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := hinf_closed i j
        exact ⟨k, hk.symm⟩ }
  have hle_L₉ : chLatticePolytopes ℱ ≤ L₉ := by
    rw [chLatticePolytopes_def]
    refine sInf_le ⟨⟨0, rfl⟩, ?_⟩
    rintro P (rfl | rfl | rfl)
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩]
  have hfin_ℱ : Finite (chLatticePolytopes ℱ) :=
    ((Set.finite_range elem).subset (SetLike.coe_subset_coe.mpr hle_L₉)).to_subtype
  have hinf_ext : Infinite (chLattice (polytopeExtremePoints ℱ)) := by
    rw [hext_eq]
    exact infinite_chLattice_of_isV5Config hV5
  exact ⟨hV5, hdim1, hext_eq, hfin_ℱ, hinf_ext⟩

end V5PolytopeCounterexample

/-! ### Bergman's regular hexagon main-diagonals example -/

section RegularHexagonDiagonals

/-- Consecutive vertex `k` of the regular hexagon on the unit circle in `EuclideanPlane`. -/
noncomputable def regularHexagonVertex (k : Fin 6) : EuclideanPlane :=
  planePt (Real.cos (2 * Real.pi * k / 6)) (Real.sin (2 * Real.pi * k / 6))

lemma range_regularHexagonVertex :
    range regularHexagonVertex = regularPolygonVertices 6 := by
  rw [regularPolygonVertices_def]; rfl

private lemma regularHexagonVertex_coords :
    let s := Real.sqrt 3 / 2
    regularHexagonVertex 0 = planePt 1 0 ∧
    regularHexagonVertex 1 = planePt (1 / 2) s ∧
    regularHexagonVertex 2 = planePt (-1 / 2) s ∧
    regularHexagonVertex 3 = planePt (-1) 0 ∧
    regularHexagonVertex 4 = planePt (-1 / 2) (-s) ∧
    regularHexagonVertex 5 = planePt (1 / 2) (-s) := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [regularHexagonVertex]
  · have h1 : (2 * Real.pi * (1 : Fin 6) / 6 : ℝ) = Real.pi / 3 := by simp; ring
    rw [regularHexagonVertex, h1, Real.cos_pi_div_three, Real.sin_pi_div_three]
  · have h2 : (2 * Real.pi * (2 : Fin 6) / 6 : ℝ) = Real.pi - Real.pi / 3 := by simp; ring
    rw [regularHexagonVertex, h2, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    exact PiLp.ext fun k ↦ by fin_cases k <;> simp [s]; ring
  · have h3 : (2 * Real.pi * (3 : Fin 6) / 6 : ℝ) = Real.pi := by simp; ring
    rw [regularHexagonVertex, h3, Real.cos_pi, Real.sin_pi]
  · have h4 : (2 * Real.pi * (4 : Fin 6) / 6 : ℝ) = Real.pi / 3 + Real.pi := by simp; ring
    rw [regularHexagonVertex, h4, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    exact PiLp.ext fun k ↦ by fin_cases k <;> simp [s]; ring
  · have h5 : (2 * Real.pi * (5 : Fin 6) / 6 : ℝ) = 2 * Real.pi - Real.pi / 3 := by simp; ring
    rw [regularHexagonVertex, h5, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]

private noncomputable def segSym (v : EuclideanPlane) (r : ℝ) : ConvexLattice EuclideanPlane :=
  mkConvex (segment ℝ (r • v) (-(r • v))) (convex_segment _ _)

private lemma halve_sym {u w₁ w₂ : EuclideanPlane} {r : ℝ} (hr : 0 < r)
    (hu_norm : inner ℝ u u = 1) (hsum_u : w₁ + w₂ = u)
    (hw₁_in : |inner ℝ u w₁| ≤ 1 / 2) (hw₂_in : |inner ℝ u w₂| ≤ 1 / 2) :
    (segSym w₁ r ⊔ segSym w₂ r) ⊓ segSym u r = segSym u (r / 2) := by
  apply SetLike.coe_injective
  rw [coe_inf_convex, coe_sup_convex]
  have hleft :
      convexHull ℝ ((segSym w₁ r : Set EuclideanPlane) ∪ (segSym w₂ r : Set EuclideanPlane)) ∩
        (segSym u r : Set EuclideanPlane) ⊆ (segSym u (r / 2) : Set EuclideanPlane) := by
    intro p ⟨hp12, hpu⟩
    let φ : EuclideanPlane →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ inner ℝ u q
        map_add' := fun x y ↦ inner_add_right u x y
        map_smul' := fun c x ↦ by simp [inner_smul_right] }
    have seg_bound {w : EuclideanPlane} (hw : |inner ℝ u w| ≤ 1 / 2) :
        (segSym w r : Set EuclideanPlane) ⊆ φ ⁻¹' Icc (-(r / 2)) (r / 2) := by
      rintro q hq
      dsimp only [segSym] at hq
      rw [coe_mkConvex] at hq
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image ℝ (r • w) (-(r • w))).subset hq
      have hφq : φ ((1 - t) • (r • w) + t • -(r • w)) = (1 - 2 * t) * r * inner ℝ u w := by
        simp [φ, inner_add_right, inner_smul_right, inner_neg_right]; ring
      have habs1 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod : |(1 - 2 * t) * r * inner ℝ u w| ≤ r / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hr]
        calc |1 - 2 * t| * r * |inner ℝ u w|
            ≤ 1 * r * (1 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right habs1 hr.le) hw
                (abs_nonneg _) (by positivity)
          _ = r / 2 := by ring
      rw [mem_preimage, hφq]
      exact abs_le.mp hprod
    have hsub_band :
        ((segSym w₁ r : Set EuclideanPlane) ∪ (segSym w₂ r : Set EuclideanPlane)) ⊆
          φ ⁻¹' Icc (-(r / 2)) (r / 2) :=
      union_subset (seg_bound hw₁_in) (seg_bound hw₂_in)
    have hp_band : p ∈ φ ⁻¹' Icc (-(r / 2)) (r / 2) :=
      convexHull_min hsub_band ((convex_Icc _ _).linear_preimage φ) hp12
    dsimp only [segSym] at hpu
    rw [coe_mkConvex] at hpu
    obtain ⟨t, _, rfl⟩ := (segment_eq_image ℝ (r • u) (-(r • u))).subset hpu
    dsimp only at hp_band ⊢
    have hlin_p : ((1 - t) • (r • u) + t • -(r • u)) = ((1 - 2 * t) * r) • u := by module
    have hval_φ : φ (((1 - 2 * t) * r) • u) = (1 - 2 * t) * r := by
      change inner ℝ u (((1 - 2 * t) * r) • u) = (1 - 2 * t) * r
      rw [inner_smul_right, hu_norm, mul_one]
    rw [mem_preimage, hlin_p, hval_φ, mem_Icc] at hp_band
    rw [hlin_p]
    simp only [segSym, coe_mkConvex, segment_eq_image, mem_image, mem_Icc]
    exact ⟨1 / 2 - (1 - 2 * t), ⟨by nlinarith, by nlinarith⟩, by module⟩
  have hright1 :
      (segSym u (r / 2) : Set EuclideanPlane) ⊆
        convexHull ℝ ((segSym w₁ r : Set EuclideanPlane) ∪ (segSym w₂ r : Set EuclideanPlane)) := by
    simp only [segSym, coe_mkConvex]
    have hend1 : (r / 2) • u ∈
        convexHull ℝ (segment ℝ (r • w₁) (-(r • w₁)) ∪ segment ℝ (r • w₂) (-(r • w₂))) := by
      have hmid : (r / 2) • u = (1 / 2 : ℝ) • (r • w₁) + (1 / 2 : ℝ) • (r • w₂) := by
        rw [← hsum_u]; module
      rw [hmid]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Or.inl (left_mem_segment ℝ _ _)))
        (subset_convexHull ℝ _ (Or.inr (left_mem_segment ℝ _ _)))
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hend2 : -((r / 2) • u) ∈
        convexHull ℝ (segment ℝ (r • w₁) (-(r • w₁)) ∪ segment ℝ (r • w₂) (-(r • w₂))) := by
      have hmid : -((r / 2) • u) = (1 / 2 : ℝ) • -(r • w₁) + (1 / 2 : ℝ) • -(r • w₂) := by
        rw [← hsum_u]; module
      rw [hmid]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Or.inl (right_mem_segment ℝ _ _)))
        (subset_convexHull ℝ _ (Or.inr (right_mem_segment ℝ _ _)))
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact (convex_convexHull ℝ _).segment_subset hend1 hend2
  have hright2 :
      (segSym u (r / 2) : Set EuclideanPlane) ⊆ (segSym u r : Set EuclideanPlane) := by
    simp only [segSym, coe_mkConvex]
    have hu1 : (r / 2) • u ∈ segment ℝ (r • u) (-(r • u)) := by
      rw [segment_eq_image]
      exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by module⟩
    have hu2 : -((r / 2) • u) ∈ segment ℝ (r • u) (-(r • u)) := by
      rw [segment_eq_image]
      exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by module⟩
    exact (convex_segment _ _).segment_subset hu1 hu2
  exact Subset.antisymm hleft (subset_inter hright1 hright2)

/-- Bergman's regular hexagon main-diagonals example: for the consecutive vertices $a_0, \dots, a_5$
of the regular hexagon, the three main diagonals $D_0 = a_0a_3$, $D_1 = a_1a_4$, $D_2 = a_2a_5$ are
bounded polytopes of dimension $1$ whose polytope-generated convex hull lattice
$\mathscr{K}_1^2(\{D_0, D_1, D_2\})$ is infinite. -/
theorem regularHexagon_diagonals_chLatticePolytopes_infinite :
    let a := regularHexagonVertex
    let D₀ : ConvexLattice EuclideanPlane := mkConvex (segment ℝ (a 0) (a 3)) (convex_segment _ _)
    let D₁ : ConvexLattice EuclideanPlane := mkConvex (segment ℝ (a 1) (a 4)) (convex_segment _ _)
    let D₂ : ConvexLattice EuclideanPlane := mkConvex (segment ℝ (a 2) (a 5)) (convex_segment _ _)
    (∀ P ∈ ({D₀, D₁, D₂} : Set (ConvexLattice EuclideanPlane)), IsBoundedPolytopeAtMost 1 P) ∧
    Infinite (chLatticePolytopes {D₀, D₁, D₂}) := by
  classical
  intro a D₀ D₁ D₂
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := regularHexagonVertex_coords
  have hs_mul : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  refine ⟨?_, ?_⟩
  · rintro P (rfl | rfl | rfl)
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{a 0, a 3},
        by simp [D₀, coe_mkConvex, convexHull_pair],
        finrank_vectorSpan_pair_le_one (a 0) (a 3)⟩
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{a 1, a 4},
        by simp [D₁, coe_mkConvex, convexHull_pair],
        finrank_vectorSpan_pair_le_one (a 1) (a 4)⟩
    · exact isBoundedPolytopeAtMost_iff.mpr ⟨{a 2, a 5},
        by simp [D₂, coe_mkConvex, convexHull_pair],
        finrank_vectorSpan_pair_le_one (a 2) (a 5)⟩
  · have hneg0 : a 3 = -a 0 := PiLp.ext fun k ↦ by fin_cases k <;> simp [a, ha0, ha3]
    have hneg1 : a 4 = -a 1 := PiLp.ext fun k ↦ by fin_cases k <;> simp [a, ha1, ha4]; ring
    have hneg2 : a 5 = -a 2 := PiLp.ext fun k ↦ by fin_cases k <;> simp [a, ha2, ha5]; ring
    let S₀ (r : ℝ) := segSym (a 0) r
    let S₁ (r : ℝ) := segSym (a 1) r
    let S₂ (r : ℝ) := segSym (a 2) r
    have hS_init : S₀ 1 = D₀ ∧ S₁ 1 = D₁ ∧ S₂ 1 = D₂ := by
      refine ⟨?_, ?_, ?_⟩ <;> apply SetLike.coe_injective
      · simp [S₀, segSym, D₀, hneg0]
      · simp [S₁, segSym, D₁, hneg1]
      · simp [S₂, segSym, D₂, hneg2]
    -- Verify the inner product hypotheses for `a 0, a 1, a 2`
    have inner2 (p q : EuclideanPlane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    have hstep_all {r : ℝ} (hr : 0 < r)
        (h0 : S₀ r ∈ chLatticePolytopes {D₀, D₁, D₂})
        (h1 : S₁ r ∈ chLatticePolytopes {D₀, D₁, D₂})
        (h2 : S₂ r ∈ chLatticePolytopes {D₀, D₁, D₂}) :
        S₀ (r / 2) ∈ chLatticePolytopes {D₀, D₁, D₂} ∧
        S₁ (r / 2) ∈ chLatticePolytopes {D₀, D₁, D₂} ∧
        S₂ (r / 2) ∈ chLatticePolytopes {D₀, D₁, D₂} := by
      have eq0 : (S₁ r ⊔ S₂ r) ⊓ S₀ r = S₀ (r / 2) := by
        have hw : a 1 + -a 2 = a 0 := PiLp.ext fun k ↦ by
          fin_cases k <;> simp [a, ha0, ha1, ha2]; ring
        have hsym_neg : segSym (-a 2) r = S₂ r := SetLike.coe_injective <| by
          simp [S₂, segSym, coe_mkConvex, segment_symm]
        rw [← hsym_neg]
        exact halve_sym hr
          (by rw [inner2]; simp [a, ha0])
          hw
          (by rw [inner2]; simp only [a, ha0, ha1, planePt_apply_zero, planePt_apply_one]; norm_num)
          (by rw [inner2]; simp only [a, ha0, ha2, PiLp.neg_apply, planePt_apply_zero,
            planePt_apply_one]; norm_num)
      have eq1 : (S₀ r ⊔ S₂ r) ⊓ S₁ r = S₁ (r / 2) :=
        halve_sym hr
          (by rw [inner2]; simp only [a, ha1, planePt_apply_zero, planePt_apply_one, hs_mul]
              norm_num)
          (PiLp.ext fun k ↦ by fin_cases k <;> simp [a, ha0, ha1, ha2]; ring)
          (by rw [inner2]; simp only [a, ha1, ha0, planePt_apply_zero, planePt_apply_one]; norm_num)
          (by rw [inner2]; simp only [a, ha1, ha2, planePt_apply_zero, planePt_apply_one, hs_mul]
              norm_num)
      have eq2 : (S₁ r ⊔ S₀ r) ⊓ S₂ r = S₂ (r / 2) := by
        have hw : a 1 + -a 0 = a 2 := PiLp.ext fun k ↦ by
          fin_cases k <;> simp [a, ha0, ha1, ha2]; ring
        have hsym_neg : segSym (-a 0) r = S₀ r := SetLike.coe_injective <| by
          simp [S₀, segSym, coe_mkConvex, segment_symm]
        rw [← hsym_neg]
        exact halve_sym hr
          (by rw [inner2]; simp only [a, ha2, planePt_apply_zero, planePt_apply_one, hs_mul]
              norm_num)
          hw
          (by rw [inner2]; simp only [a, ha2, ha1, planePt_apply_zero, planePt_apply_one, hs_mul]
              norm_num)
          (by rw [inner2]; simp only [a, ha2, ha0, PiLp.neg_apply, planePt_apply_zero,
            planePt_apply_one]; norm_num)
      let L := chLatticePolytopes {D₀, D₁, D₂}
      exact ⟨eq0 ▸ L.inf_mem (L.sup_mem h1 h2) h0,
        eq1 ▸ L.inf_mem (L.sup_mem h0 h2) h1,
        eq2 ▸ L.inf_mem (L.sup_mem h1 h0) h2⟩
    have hmem_D {P : ConvexLattice EuclideanPlane}
        (hP : P ∈ ({D₀, D₁, D₂} : Set (ConvexLattice EuclideanPlane))) :
        P ∈ chLatticePolytopes {D₀, D₁, D₂} := by
      rw [chLatticePolytopes_def]
      exact Sublattice.mem_sInf.mpr fun L hL ↦ hL.2 hP
    have hseq : ∀ n : ℕ,
        S₀ ((1 / 2 : ℝ) ^ n) ∈ chLatticePolytopes {D₀, D₁, D₂} ∧
        S₁ ((1 / 2 : ℝ) ^ n) ∈ chLatticePolytopes {D₀, D₁, D₂} ∧
        S₂ ((1 / 2 : ℝ) ^ n) ∈ chLatticePolytopes {D₀, D₁, D₂} := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, hS_init.1, hS_init.2.1, hS_init.2.2]
        exact ⟨hmem_D (by simp), hmem_D (by simp), hmem_D (by simp)⟩
      | succ n ih =>
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
        rw [hpow]
        exact hstep_all (by positivity) ih.1 ih.2.1 ih.2.2
    let seq (n : ℕ) : chLatticePolytopes {D₀, D₁, D₂} :=
      ⟨S₀ ((1 / 2 : ℝ) ^ n), (hseq n).1⟩
    have hseq_inj : Function.Injective seq := by
      have hstrict {m n : ℕ} (hmn : m < n) : seq m ≠ seq n := fun h ↦ by
        have hset :
            (S₀ ((1 / 2 : ℝ) ^ m) : Set EuclideanPlane) =
              (S₀ ((1 / 2 : ℝ) ^ n) : Set EuclideanPlane) :=
          congrArg (fun C : chLatticePolytopes {D₀, D₁, D₂} ↦ (C.1 : Set EuclideanPlane)) h
        have hm_in : ((1 / 2 : ℝ) ^ m) • a 0 ∈ (S₀ ((1 / 2 : ℝ) ^ n) : Set EuclideanPlane) := by
          rw [← hset]; dsimp only [S₀, segSym]; rw [coe_mkConvex]; exact left_mem_segment ℝ _ _
        dsimp only [S₀, segSym] at hm_in
        rw [coe_mkConvex] at hm_in
        obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := (segment_eq_image ℝ _ _).subset hm_in
        dsimp only at hpt
        have hx := congrArg (· 0) hpt
        simp only [a, ha0, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
          planePt_apply_zero, mul_one] at hx
        have hle : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ n := by
          nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ n by positivity]
        have hlt : (1 / 2 : ℝ) ^ n < (1 / 2 : ℝ) ^ m :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn
        linarith
      intro m n h
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact absurd h (hstrict hlt)
      · rfl
      · exact absurd h.symm (hstrict hgt)
    exact Infinite.of_injective seq hseq_inj

end RegularHexagonDiagonals

end Papers.arxiv_2407_17210
