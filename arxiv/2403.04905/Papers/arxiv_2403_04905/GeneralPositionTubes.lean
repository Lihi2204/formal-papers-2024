module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.OffsetLanes
public import Papers.arxiv_2403_04905.CircleChords
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# General-Position Circle Points and Disjoint Edge Tubes for Plane Graphs

Geometric infrastructure for Lemma 2.7 (`ProperPathSet.lean`) of `arXiv:2403.04905`:

- Rational stereographic parameterization `circleParam` of `Metric.sphere z r` (`sphere_infinite`);
- `InGeneralPosition z r S`: no three distinct chords with endpoints in `S ⊆ sphere z r` concur at
  an interior point, with single-point and paired-offset extension theorems
  (`exists_general_position_ext`, `exists_general_position_pair_ext`);
- `PlaneGraphRadialSkeleton` and `exists_planeGraphRadialSkeleton`: given any finite plane graph
  drawing `G₀.IsPlanarDrawing z₀ c₀`, produces a vertex ball radius `r > 0` and pairwise-disjoint
  `SimpleRadialPolyline`s for all edges of `G₀`, plus `exists_tube_width_avoiding` producing a
  uniform offset width `ε > 0` avoiding any finite set of disk-vertex placements on the vertex
  circles.
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace PolylineTubes

/-! ### 1. Rational Circle Parameterization and General Position -/

/-- Rational stereographic parameterization of `sphere z r` (omitting `z - r`). -/
@[expose] noncomputable def circleParam (z : ℂ) (r t : ℝ) : ℂ :=
  z + ⟨r * (1 - t ^ 2) / (1 + t ^ 2), 2 * r * t / (1 + t ^ 2)⟩

lemma circleParam_on_sphere {z : ℂ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖circleParam z r t - z‖ = r := by
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsub : circleParam z r t - z =
      ⟨r * (1 - t ^ 2) / (1 + t ^ 2), 2 * r * t / (1 + t ^ 2)⟩ := by
    simp [circleParam]
  rw [hsub]
  have hsq : ‖(⟨r * (1 - t ^ 2) / (1 + t ^ 2), 2 * r * t / (1 + t ^ 2)⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only
    field_simp [ne_of_gt hden]; ring
  nlinarith [norm_nonneg (⟨r * (1 - t ^ 2) / (1 + t ^ 2), 2 * r * t / (1 + t ^ 2)⟩ : ℂ)]

lemma circleParam_injective {z : ℂ} {r : ℝ} (hr : 0 < r) :
    Function.Injective (circleParam z r) := by
  intro t₁ t₂ h
  have hsub : (⟨r * (1 - t₁ ^ 2) / (1 + t₁ ^ 2), 2 * r * t₁ / (1 + t₁ ^ 2)⟩ : ℂ) =
      ⟨r * (1 - t₂ ^ 2) / (1 + t₂ ^ 2), 2 * r * t₂ / (1 + t₂ ^ 2)⟩ :=
    add_left_cancel h
  have hre : r * (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = r * (1 - t₂ ^ 2) / (1 + t₂ ^ 2) :=
    congrArg Complex.re hsub
  have him : 2 * r * t₁ / (1 + t₁ ^ 2) = 2 * r * t₂ / (1 + t₂ ^ 2) :=
    congrArg Complex.im hsub
  have hd1 : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  have hadd : r + r * (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = 2 * r / (1 + t₁ ^ 2) := by
    field_simp [ne_of_gt hd1]; ring
  have hadd2 : r + r * (1 - t₂ ^ 2) / (1 + t₂ ^ 2) = 2 * r / (1 + t₂ ^ 2) := by
    field_simp [ne_of_gt hd2]; ring
  have hinv_eq : 2 * r / (1 + t₁ ^ 2) = 2 * r / (1 + t₂ ^ 2) := by
    rw [← hadd, ← hadd2, hre]
  have hpos : (0 : ℝ) < 2 * r / (1 + t₁ ^ 2) := div_pos (by linarith) hd1
  have ht1 : t₁ = (2 * r * t₁ / (1 + t₁ ^ 2)) / (2 * r / (1 + t₁ ^ 2)) := by
    field_simp [ne_of_gt hd1, ne_of_gt hr]
  have ht2 : t₂ = (2 * r * t₂ / (1 + t₂ ^ 2)) / (2 * r / (1 + t₂ ^ 2)) := by
    field_simp [ne_of_gt hd2, ne_of_gt hr]
  rw [ht1, ht2, him, hinv_eq]

lemma sphere_infinite {z : ℂ} {r : ℝ} (hr : 0 < r) :
    { w : ℂ | ‖w - z‖ = r }.Infinite :=
  (Set.infinite_univ.image (circleParam_injective hr).injOn).mono
    (by rintro _ ⟨t, _, rfl⟩; exact circleParam_on_sphere hr t)

/-- A finite set `S` of points on `sphere z r` is in **general position** when no three distinct
open chords with endpoints in `S` share a common intersection point. -/
@[expose] def InGeneralPosition (z : ℂ) (r : ℝ) (S : Finset ℂ) : Prop :=
  (∀ p ∈ S, ‖p - z‖ = r) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
      a ≠ b → c ≠ d → e ≠ f →
      ({a, b} : Set ℂ) ≠ {c, d} → ({a, b} : Set ℂ) ≠ {e, f} → ({c, d} : Set ℂ) ≠ {e, f} →
      openSegSet a b ∩ openSegSet c d ∩ openSegSet e f = ∅

lemma inGeneralPosition_empty (z : ℂ) (r : ℝ) : InGeneralPosition z r ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- The finite set of points `p ∈ sphere z r` that would create a triple chord concurrence when
added to a general-position set `S`. -/
lemma forbidden_general_position_finite {z : ℂ} {r : ℝ} (hr : 0 < r) {S : Finset ℂ}
    (hS : InGeneralPosition z r S) :
    ∃ B : Set ℂ, B.Finite ∧
      ∀ p : ℂ, ‖p - z‖ = r → p ∉ B → p ∉ S → InGeneralPosition z r (insert p S) := by
  classical
  -- For each 5-tuple `(q, a, b, c, d)` in `S` with `(openSegSet a b ∩ openSegSet c d).Nonempty`,
  -- take its unique intersection `x` and forbid `{w | ‖w - z‖ = r ∧ cross2 (x - q) (w - q) = 0}`.
  let T5 := S ×ˢ (S ×ˢ (S ×ˢ (S ×ˢ S)))
  let badTuple : ℂ × ℂ × ℂ × ℂ × ℂ → Set ℂ := fun t ↦
    let q := t.1; let a := t.2.1; let b := t.2.2.1; let c := t.2.2.2.1; let d := t.2.2.2.2
    if h : a ≠ b ∧ c ≠ d ∧ ({a, b} : Set ℂ) ≠ {c, d} ∧
        (openSegSet a b ∩ openSegSet c d).Nonempty then
      let x := h.2.2.2.choose
      { w : ℂ | ‖w - z‖ = r ∧ cross2 (x - q) (w - q) = 0 }
    else ∅
  have hbad_fin : ∀ t ∈ T5, (badTuple t).Finite := by
    intro t ht
    dsimp only [badTuple]
    split_ifs with h
    · set q := t.1; set a := t.2.1; set b := t.2.2.1
      set x := h.2.2.2.choose
      have hx_ab : x ∈ openSegSet a b := h.2.2.2.choose_spec.1
      have haS : a ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
      have hbS : b ∈ S := (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2).1
      have hqS : q ∈ S := (Finset.mem_product.mp ht).1
      have hx_ball : ‖x - z‖ < r := by
        have := openSeg_subset_ball hr (hS.1 a haS) (hS.1 b hbS) h.1 hx_ab
        rwa [Metric.mem_ball, dist_eq_norm] at this
      have hqx : q ≠ x := fun heq ↦ by rw [heq] at hqS; linarith [hS.1 x hqS]
      exact line_inter_sphere_finite hqx
    · exact Set.finite_empty
  refine ⟨⋃ t ∈ T5, badTuple t, T5.finite_toSet.biUnion hbad_fin, ?_⟩
  intro p hp hpB hpS
  refine ⟨fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · exact hp
    · exact hS.1 w hwS, ?_⟩
  intro a ha b hb c hc d hd e he f hf hab hcd hef h12 h13 h23
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨hxab, hxcd⟩, hxef⟩
  -- If one chord has endpoint `p` and the other two lie in `S`, this contradicts `p ∉ B`.
  have hcore : ∀ {q u₁ v₁ u₂ v₂ : ℂ}, q ∈ S → u₁ ∈ S → v₁ ∈ S → u₂ ∈ S → v₂ ∈ S →
      p ≠ q → u₁ ≠ v₁ → u₂ ≠ v₂ → ({u₁, v₁} : Set ℂ) ≠ {u₂, v₂} →
      x ∈ openSegSet p q → x ∈ openSegSet u₁ v₁ → x ∈ openSegSet u₂ v₂ → False := by
    intro q u₁ v₁ u₂ v₂ hq hu₁ hv₁ hu₂ hv₂ hpq hu12 hu34 hne hxp hxu1 hxu2
    have ht : (q, u₁, v₁, u₂, v₂) ∈ T5 :=
      Finset.mem_product.mpr ⟨hq, Finset.mem_product.mpr ⟨hu₁, Finset.mem_product.mpr ⟨hv₁,
        Finset.mem_product.mpr ⟨hu₂, hv₂⟩⟩⟩⟩
    have hcond : u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ ({u₁, v₁} : Set ℂ) ≠ {u₂, v₂} ∧
        (openSegSet u₁ v₁ ∩ openSegSet u₂ v₂).Nonempty := ⟨hu12, hu34, hne, ⟨x, hxu1, hxu2⟩⟩
    apply hpB
    refine Set.mem_iUnion₂.mpr ⟨(q, u₁, v₁, u₂, v₂), ht, ?_⟩
    dsimp only [badTuple]
    rw [dite_eq_left hcond]
    have hx_eq' : hcond.2.2.2.choose = x :=
      openSeg_inter_subsingleton (hS.1 u₁ hu₁) (hS.1 v₁ hv₁) (hS.1 u₂ hu₂) (hS.1 v₂ hv₂)
        hu12 hu34 hne hcond.2.2.2.choose_spec ⟨hxu1, hxu2⟩
    refine ⟨hp, ?_⟩
    rw [hx_eq']
    rcases hxp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h1 : seg p q t - q = (1 - t) • (p - q) := by
      rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
    rw [h1, cross2_smul_left, cross2_self, mul_zero]
  -- Helper: two distinct chords sharing endpoint `p` are disjoint!
  have htwo_p : ∀ {u v : ℂ}, u ∈ S → v ∈ S → ({p, u} : Set ℂ) ≠ {p, v} →
      x ∈ openSegSet p u → x ∈ openSegSet p v → False := by
    intro u v hu hv hne hxu hxv
    have huv : u ≠ v := fun h ↦ hne (by rw [h])
    have hpu : p ≠ u := fun h ↦ hpS (h ▸ hu)
    have hpv : p ≠ v := fun h ↦ hpS (h ▸ hv)
    exact Set.disjoint_left.mp
      (openSeg_disjoint_of_shared_endpoint hp (hS.1 u hu) (hS.1 v hv) hpu hpv huv) hxu hxv
  -- Normalize each chord: either both endpoints in `S`, or one is `p` and the other in `S`
  have hnorm : ∀ {u v : ℂ}, u ∈ insert p S → v ∈ insert p S → u ≠ v →
      (u ∈ S ∧ v ∈ S) ∨ (∃ w ∈ S, openSegSet u v = openSegSet p w ∧ ({u, v} : Set ℂ) = {p, w}) := by
    intro u v hu hv huv
    rcases Finset.mem_insert.mp hu with hu_eq | huS
    · rcases Finset.mem_insert.mp hv with hv_eq | hvS
      · exact (huv (hu_eq.trans hv_eq.symm)).elim
      · exact Or.inr ⟨v, hvS, by rw [hu_eq], by rw [hu_eq]⟩
    · rcases Finset.mem_insert.mp hv with hv_eq | hvS
      · exact Or.inr ⟨u, huS, by rw [hv_eq, openSegSet_symm], by rw [hv_eq, Set.pair_comm]⟩
      · exact Or.inl ⟨huS, hvS⟩
  rcases hnorm ha hb hab with ⟨haS, hbS⟩ | ⟨w₁, hw₁, hseg1, hpair1⟩
  · rcases hnorm hc hd hcd with ⟨hcS, hdS⟩ | ⟨w₂, hw₂, hseg2, hpair2⟩
    · rcases hnorm he hf hef with ⟨heS, hfS⟩ | ⟨w₃, hw₃, hseg3, hpair3⟩
      · have hemp := hS.2 a haS b hbS c hcS d hdS e heS f hfS hab hcd hef h12 h13 h23
        rw [Set.eq_empty_iff_forall_notMem] at hemp
        exact hemp x ⟨⟨hxab, hxcd⟩, hxef⟩
      · rw [hseg3] at hxef
        exact hcore hw₃ haS hbS hcS hdS (fun h ↦ hpS (h ▸ hw₃)) hab hcd h12 hxef hxab hxcd
    · rcases hnorm he hf hef with ⟨heS, hfS⟩ | ⟨w₃, hw₃, hseg3, hpair3⟩
      · rw [hseg2] at hxcd
        exact hcore hw₂ haS hbS heS hfS (fun h ↦ hpS (h ▸ hw₂)) hab hef h13 hxcd hxab hxef
      · rw [hseg2] at hxcd; rw [hseg3] at hxef; rw [hpair2, hpair3] at h23
        exact htwo_p hw₂ hw₃ h23 hxcd hxef
  · rcases hnorm hc hd hcd with ⟨hcS, hdS⟩ | ⟨w₂, hw₂, hseg2, hpair2⟩
    · rcases hnorm he hf hef with ⟨heS, hfS⟩ | ⟨w₃, hw₃, hseg3, hpair3⟩
      · rw [hseg1] at hxab
        exact hcore hw₁ hcS hdS heS hfS (fun h ↦ hpS (h ▸ hw₁)) hcd hef h23 hxab hxcd hxef
      · rw [hseg1] at hxab; rw [hseg3] at hxef; rw [hpair1, hpair3] at h13
        exact htwo_p hw₁ hw₃ h13 hxab hxef
    · rw [hseg1] at hxab; rw [hseg2] at hxcd; rw [hpair1, hpair2] at h12
      exact htwo_p hw₁ hw₂ h12 hxab hxcd

/-- Single-point general-position extension: any infinite subset `A ⊆ sphere z r` contains a point
outside any finite forbidden set `F` preserving `InGeneralPosition z r (insert p S)`. -/
theorem exists_general_position_ext {z : ℂ} {r : ℝ} (hr : 0 < r) {S : Finset ℂ}
    (hS : InGeneralPosition z r S) {A F : Set ℂ} (hA_inf : A.Infinite)
    (hA_sub : A ⊆ { w : ℂ | ‖w - z‖ = r }) (hF_fin : F.Finite) :
    ∃ p ∈ A, p ∉ F ∧ p ∉ S ∧ InGeneralPosition z r (insert p S) := by
  obtain ⟨B, hB_fin, hB⟩ := forbidden_general_position_finite hr hS
  have hforb_fin : (B ∪ F ∪ (S : Set ℂ)).Finite :=
    (hB_fin.union hF_fin).union S.finite_toSet
  obtain ⟨p, hpA, hpNot⟩ := (hA_inf.sdiff hforb_fin).nonempty
  have hpB : p ∉ B := fun h ↦ hpNot (Or.inl (Or.inl h))
  have hpF : p ∉ F := fun h ↦ hpNot (Or.inl (Or.inr h))
  have hpS : p ∉ S := fun h ↦ hpNot (Or.inr h)
  exact ⟨p, hpA, hpF, hpS, hB p (hA_sub hpA) hpB hpS⟩

/-- Paired-offset general-position extension: given two circles `sphere z₁ r`, `sphere z₂ r` and
injective maps `f₁, f₂ : ℝ → ℂ` landing on them, any infinite interval `T ⊆ ℝ` contains a
parameter `s ∈ T \ F` whose images extend general position on BOTH circles simultaneously! -/
theorem exists_general_position_pair_ext {z₁ z₂ : ℂ} {r : ℝ} (hr : 0 < r)
    {S₁ S₂ : Finset ℂ} (hS₁ : InGeneralPosition z₁ r S₁) (hS₂ : InGeneralPosition z₂ r S₂)
    {f₁ f₂ : ℝ → ℂ} (hf₁_inj : Function.Injective f₁) (hf₂_inj : Function.Injective f₂)
    {T F : Set ℝ} (hT_inf : T.Infinite) (hF_fin : F.Finite)
    (hf₁_sph : ∀ s ∈ T, ‖f₁ s - z₁‖ = r) (hf₂_sph : ∀ s ∈ T, ‖f₂ s - z₂‖ = r) :
    ∃ s ∈ T, s ∉ F ∧ f₁ s ∉ S₁ ∧ f₂ s ∉ S₂ ∧
      InGeneralPosition z₁ r (insert (f₁ s) S₁) ∧
      InGeneralPosition z₂ r (insert (f₂ s) S₂) := by
  obtain ⟨B₁, hB₁_fin, hB₁⟩ := forbidden_general_position_finite hr hS₁
  obtain ⟨B₂, hB₂_fin, hB₂⟩ := forbidden_general_position_finite hr hS₂
  have hpre1 : (f₁ ⁻¹' (B₁ ∪ (S₁ : Set ℂ))).Finite :=
    (hB₁_fin.union S₁.finite_toSet).preimage hf₁_inj.injOn
  have hpre2 : (f₂ ⁻¹' (B₂ ∪ (S₂ : Set ℂ))).Finite :=
    (hB₂_fin.union S₂.finite_toSet).preimage hf₂_inj.injOn
  have hforb : (F ∪ f₁ ⁻¹' (B₁ ∪ (S₁ : Set ℂ)) ∪ f₂ ⁻¹' (B₂ ∪ (S₂ : Set ℂ))).Finite :=
    (hF_fin.union hpre1).union hpre2
  obtain ⟨s, hsT, hsNot⟩ := (hT_inf.sdiff hforb).nonempty
  have hsF : s ∉ F := fun h ↦ hsNot (Or.inl (Or.inl h))
  have hs1B : f₁ s ∉ B₁ := fun h ↦ hsNot (Or.inl (Or.inr (Or.inl h)))
  have hs1S : f₁ s ∉ S₁ := fun h ↦ hsNot (Or.inl (Or.inr (Or.inr h)))
  have hs2B : f₂ s ∉ B₂ := fun h ↦ hsNot (Or.inr (Or.inl h))
  have hs2S : f₂ s ∉ S₂ := fun h ↦ hsNot (Or.inr (Or.inr h))
  exact ⟨s, hsT, hsF, hs1S, hs2S,
    hB₁ (f₁ s) (hf₁_sph s hsT) hs1B hs1S,
    hB₂ (f₂ s) (hf₂_sph s hsT) hs2B hs2S⟩

/-! ### 2. Disjoint Radial-Stubbed Polyline Skeleton for Any Finite Plane Graph -/

/-- Canonical edge orientation and disjoint radial-stubbed simple polyline skeleton for a finite
topological planar drawing `G₀.IsPlanarDrawing z₀ c₀`. -/
structure PlaneGraphRadialSkeleton {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) (z₀ : V₀ → ℂ) where
  /-- Thick-vertex disk radius `r > 0`. -/
  r : ℝ
  /-- Positivity of `r`. -/
  r_pos : 0 < r
  /-- Vertex centers are separated by more than `3 * r`. -/
  vtx_sep : ∀ u v : V₀, u ≠ v → 3 * r < dist (z₀ u) (z₀ v)
  /-- Canonical source vertex of each undirected edge `e ∈ G₀.edgeSet`. -/
  src : { e : Sym2 V₀ // e ∈ G₀.edgeSet } → V₀
  /-- Canonical target vertex of each undirected edge `e ∈ G₀.edgeSet`. -/
  dst : { e : Sym2 V₀ // e ∈ G₀.edgeSet } → V₀
  /-- `src e` and `dst e` are adjacent in `G₀`. -/
  adj : ∀ e, G₀.Adj (src e) (dst e)
  /-- `s(src e, dst e) = e.1`. -/
  edge_eq : ∀ e, s(src e, dst e) = e.1
  /-- Radial-stubbed simple polyline for each canonical edge `e`. -/
  poly : ∀ e, SimpleRadialPolyline (z₀ (src e)) (z₀ (dst e)) r
  /-- Distinct edges have completely disjoint skeletons. -/
  poly_disjoint : ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (polyRange (poly e₁).L) (polyRange (poly e₂).L)
  /-- Every edge skeleton stays at distance `> (5/4) * r` from all non-incident vertices. -/
  poly_avoids_noninc : ∀ e (w : V₀), w ∉ e.1 →
    ∀ x ∈ polyRange (poly e).L, (5 / 4) * r < ‖x - z₀ w‖

/-- Helper: reparameterize a sub-interval `[a, b] ⊆ I` (`a ≤ b`) of `c` as a `_root_.Path`. -/
private noncomputable def subPathOfIcc {p q : ℂ} (c : _root_.Path p q) {a b : I} (_hab : a ≤ b) :
    _root_.Path (c a) (c b) where
  toFun t := c ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1], by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩
  continuous_toFun := by
    refine c.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

private lemma subPathOfIcc_range {p q : ℂ} (c : _root_.Path p q) {a b : I} (hab : a < b) :
    Set.range (subPathOfIcc c (le_of_lt hab)) = c '' Set.Icc a b := by
  ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
      ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1], by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩,
      ⟨?_, ?_⟩, rfl⟩
    · change (a : ℝ) ≤ (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)
      have : (a : ℝ) < (b : ℝ) := hab; nlinarith [t.2.1]
    · change (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ≤ (b : ℝ)
      have : (a : ℝ) < (b : ℝ) := hab; nlinarith [t.2.2]
  · rintro ⟨s, ⟨has, hsb⟩, rfl⟩
    have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
    let t : I := ⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
      div_nonneg (sub_nonneg.mpr has) (le_of_lt hba),
      (div_le_one hba).mpr (by linarith [show (s : ℝ) ≤ (b : ℝ) from hsb])⟩
    refine ⟨t, ?_⟩
    change c _ = c s
    congr 1; apply Subtype.ext
    dsimp [t]; field_simp [ne_of_gt hba]; ring

/-- Clip a continuous path `c : _root_.Path z_u z_v` (`3 * r < dist z_u z_v`) to `[t_out, t_in]`,
where `t_out` is the last parameter in `closedBall z_u R` and `t_in` is the first parameter
`≥ t_out` in `closedBall z_v R` (`R = (5/4) * r`). -/
private lemma clip_path_to_collars {z_u z_v : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : 3 * r < dist z_u z_v) (c : _root_.Path z_u z_v) :
    ∃ (t_out t_in : I), (0 : I) < t_out ∧ t_out < t_in ∧ t_in < (1 : I) ∧
      ‖c t_out - z_u‖ = (5 / 4) * r ∧ ‖c t_in - z_v‖ = (5 / 4) * r := by
  set R := (5 / 4 : ℝ) * r
  have hR_pos : 0 < R := by positivity
  let Au : Set I := { t : I | ‖c t - z_u‖ ≤ R }
  have hAu_ne : Au.Nonempty := ⟨0, by simp [Au, c.source, le_of_lt hR_pos]⟩
  have hAu_cl : IsClosed Au :=
    isClosed_le (c.continuous.sub continuous_const).norm continuous_const
  let t_out : I := sSup Au
  have ht_out_mem : t_out ∈ Au := hAu_cl.csSup_mem hAu_ne (OrderTop.bddAbove Au)
  have ht_out_lt1 : t_out < 1 := by
    rcases lt_or_eq_of_le t_out.2.2 with hlt | heq
    · exact hlt
    · exfalso
      have h1 : t_out = 1 := Subtype.ext heq
      have hm := ht_out_mem; rw [h1] at hm
      change ‖c 1 - z_u‖ ≤ R at hm; rw [c.target] at hm
      rw [dist_comm, dist_eq_norm] at hsep; dsimp [R] at hm; linarith
  have ht_out_gt : ∀ t : I, t_out < t → R < ‖c t - z_u‖ := by
    intro t ht; by_contra hle; push Not at hle
    exact (not_lt_of_ge (le_csSup (OrderTop.bddAbove Au) hle)) ht
  have ht_out_eq : ‖c t_out - z_u‖ = R := by
    apply le_antisymm ht_out_mem
    have hcont : Continuous (fun t : I ↦ ‖c t - z_u‖) :=
      (c.continuous.sub continuous_const).norm
    let seq : ℕ → I := fun n ↦ ⟨t_out.1 + (1 - t_out.1) / ((n : ℝ) + 2),
      by have := t_out.2.1; have := t_out.2.2; positivity,
      by have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
         have hle1 : (1 - t_out.1) / ((n : ℝ) + 2) ≤ 1 - t_out.1 :=
           div_le_self (by linarith [t_out.2.2]) (by linarith)
         linarith⟩
    have htend : Filter.Tendsto seq Filter.atTop (nhds t_out) := by
      rw [tendsto_subtype_rng]
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 - t_out.1) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.add h0
    have hge : ∀ n : ℕ, R ≤ ‖c (seq n) - z_u‖ := by
      intro n
      apply le_of_lt; apply ht_out_gt
      change t_out.1 < t_out.1 + (1 - t_out.1) / ((n : ℝ) + 2)
      have h1 : (0 : ℝ) < 1 - t_out.1 := sub_pos.mpr ht_out_lt1
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [div_pos h1 h2]
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hge)
  have ht_out_pos : (0 : I) < t_out := by
    rcases eq_or_lt_of_le t_out.2.1 with h0 | h0
    · exfalso
      have heq0 : t_out = 0 := Subtype.ext h0.symm
      rw [heq0, c.source, sub_self, norm_zero] at ht_out_eq; linarith
    · exact h0
  -- Now `t_in := sInf { t : I | t_out ≤ t ∧ ‖c t - z_v‖ ≤ R }`
  let Av : Set I := { t : I | t_out ≤ t ∧ ‖c t - z_v‖ ≤ R }
  have hAv_ne : Av.Nonempty := ⟨1, le_of_lt ht_out_lt1, by simp [c.target, le_of_lt hR_pos]⟩
  have hAv_cl : IsClosed Av :=
    isClosed_Ici.inter (isClosed_le (c.continuous.sub continuous_const).norm continuous_const)
  let t_in : I := sInf Av
  have ht_in_mem : t_in ∈ Av := hAv_cl.csInf_mem hAv_ne (OrderBot.bddBelow Av)
  have ht_out_lt_in : t_out < t_in := by
    rcases eq_or_lt_of_le ht_in_mem.1 with heq | hlt
    · exfalso
      have hm := ht_in_mem.2; rw [← heq] at hm
      have htri : dist z_u z_v ≤ dist z_u (c t_out) + dist (c t_out) z_v := dist_triangle _ _ _
      rw [dist_comm z_u (c t_out), dist_eq_norm (c t_out) z_u,
        dist_eq_norm (c t_out) z_v, ht_out_eq] at htri
      dsimp [R] at hm htri; linarith
    · exact hlt
  have ht_in_lt1 : t_in < 1 := by
    rcases lt_or_eq_of_le t_in.2.2 with hlt | heq
    · exact hlt
    · exfalso
      have h1 : t_in = 1 := Subtype.ext heq
      -- Since `c` is continuous at `1` and `‖c 1 - z_v‖ = 0 < R`, nearby `t < 1` are in `Av`!
      have hcont : ContinuousAt (fun t : I ↦ ‖c t - z_v‖) 1 :=
        (c.continuous.sub continuous_const).norm.continuousAt
      have hnhds : ∀ᶠ t : I in nhds 1, ‖c t - z_v‖ < R :=
        hcont.eventually (gt_mem_nhds (by simpa [c.target] using hR_pos))
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      have hmin_pos : 0 < min (δ / 2) ((1 - t_out.1) / 2) :=
        lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht_out_lt1))
      let s : I := ⟨max t_out.1 (1 - min (δ / 2) ((1 - t_out.1) / 2)),
        le_trans t_out.2.1 (le_max_left _ _),
        max_le t_out.2.2 (by linarith)⟩
      have hs_lt1 : s < 1 := by
        change max t_out.1 (1 - min (δ / 2) ((1 - t_out.1) / 2)) < 1
        exact max_lt ht_out_lt1 (by linarith)
      have hs_ge : t_out ≤ s := by
        change t_out.1 ≤ max t_out.1 _; exact le_max_left _ _
      have hs_dist : dist s 1 < δ := by
        have h1_coe : ((1 : I) : ℝ) = 1 := rfl
        rw [Subtype.dist_eq, Real.dist_eq, h1_coe]
        have h1s : (s : ℝ) < 1 := hs_lt1
        rw [abs_of_neg (by linarith)]
        have hge2 : 1 - min (δ / 2) ((1 - t_out.1) / 2) ≤ (s : ℝ) := le_max_right _ _
        linarith [min_le_left (δ / 2) ((1 - t_out.1) / 2)]
      have hs_mem : s ∈ Av := ⟨hs_ge, le_of_lt (hδ hs_dist)⟩
      have hle : t_in ≤ s := csInf_le (OrderBot.bddBelow Av) hs_mem
      rw [h1] at hle
      exact not_lt_of_ge hle hs_lt1
  have ht_in_eq : ‖c t_in - z_v‖ = R := by
    apply le_antisymm ht_in_mem.2
    have hcont : Continuous (fun t : I ↦ ‖c t - z_v‖) :=
      (c.continuous.sub continuous_const).norm
    have hdiff_pos : (0 : ℝ) < t_in.1 - t_out.1 := sub_pos.mpr ht_out_lt_in
    let seq : ℕ → I := fun n ↦ ⟨t_in.1 - (t_in.1 - t_out.1) / ((n : ℝ) + 2),
      by have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
         have hle1 : (t_in.1 - t_out.1) / ((n : ℝ) + 2) ≤ t_in.1 - t_out.1 :=
           div_le_self (le_of_lt hdiff_pos) (by linarith)
         linarith [t_out.2.1],
      by have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
         linarith [t_in.2.2, div_pos hdiff_pos hpos]⟩
    have htend : Filter.Tendsto seq Filter.atTop (nhds t_in) := by
      rw [tendsto_subtype_rng]
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (t_in.1 - t_out.1) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.sub h0
    have hge : ∀ n : ℕ, R ≤ ‖c (seq n) - z_v‖ := by
      intro n
      by_contra hlt; push Not at hlt
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle1 : (t_in.1 - t_out.1) / ((n : ℝ) + 2) ≤ t_in.1 - t_out.1 :=
        div_le_self (le_of_lt hdiff_pos) (by linarith)
      let s : I := seq n
      have hs_mem : s ∈ Av := ⟨by change t_out.1 ≤ _; dsimp [s, seq]; linarith, le_of_lt hlt⟩
      have hs_lt : s < t_in := by
        change t_in.1 - (t_in.1 - t_out.1) / ((n : ℝ) + 2) < t_in.1
        linarith [div_pos hdiff_pos hpos]
      exact (not_lt_of_ge (csInf_le (OrderBot.bddBelow Av) hs_mem)) hs_lt
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hge)
  exact ⟨t_out, t_in, ht_out_pos, ht_out_lt_in, ht_in_lt1, ht_out_eq, ht_in_eq⟩

/-- Every finite topological planar graph drawing admits a `PlaneGraphRadialSkeleton`. -/
theorem exists_planeGraphRadialSkeleton {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} {z₀ : V₀ → ℂ}
    {c₀ : ∀ ⦃u v : V₀⦄, G₀.Adj u v → _root_.Path (z₀ u) (z₀ v)}
    (hPlan : G₀.IsPlanarDrawing z₀ c₀) :
    Nonempty (PlaneGraphRadialSkeleton G₀ z₀) := by
  classical
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  -- Canonical orientation for every edge `e : E₀`
  have horient : ∀ e : E₀, ∃ p : V₀ × V₀, G₀.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), he, rfl⟩
  choose orient hadj hedge_eq using horient
  let src : E₀ → V₀ := fun e ↦ (orient e).1
  let dst : E₀ → V₀ := fun e ↦ (orient e).2
  -- Step 1: positive vertex-vertex and vertex-nonincident-edge separation radius `r > 0`
  have hvtx_pos : ∃ r₁ > 0, ∀ u v : V₀, u ≠ v → 3 * r₁ < dist (z₀ u) (z₀ v) := by
    let pairs := (Finset.univ : Finset (V₀ × V₀)).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hne : pairs.Nonempty
    · let dmin := pairs.inf' hne (fun p ↦ dist (z₀ p.1) (z₀ p.2))
      have hdpos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        dist_pos.mpr (hPlan.injective_vertex.ne (Finset.mem_filter.mp hp).2)
      refine ⟨dmin / 4, by positivity, fun u v huv ↦ ?_⟩
      have hle : dmin ≤ dist (z₀ u) (z₀ v) :=
        Finset.inf'_le (fun p : V₀ × V₀ ↦ dist (z₀ p.1) (z₀ p.2))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)
      linarith
    · refine ⟨1, one_pos, fun u v huv ↦ ?_⟩
      exact (hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩).elim
  have hedge_pos : ∃ r₂ > 0, ∀ (e : E₀) (w : V₀), w ∉ e.1 →
      ∀ t : I, 2 * r₂ < dist (z₀ w) (c₀ (hadj e) t) := by
    let pairs := (Finset.univ : Finset (E₀ × V₀)).filter (fun p ↦ p.2 ∉ p.1.1)
    have hdist_one : ∀ p ∈ pairs, ∃ δ > 0, ∀ t : I, δ ≤ dist (z₀ p.2) (c₀ (hadj p.1) t) := by
      intro p hp
      have hw : p.2 ∉ p.1.1 := (Finset.mem_filter.mp hp).2
      have hdisj : Disjoint ({z₀ p.2} : Set ℂ) (Set.range (c₀ (hadj p.1))) := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨t, ht⟩
        rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · have ht0 : t = 0 := Subtype.ext h0.symm
          rw [ht0, (c₀ (hadj p.1)).source] at ht
          have hweq : src p.1 = p.2 := hPlan.injective_vertex ht
          exact hw (by rw [← hedge_eq p.1, ← hweq]; exact Sym2.mem_mk_left _ _)
        · rcases eq_or_lt_of_le t.2.2 with h1 | h1
          · have ht1 : t = 1 := Subtype.ext h1
            rw [ht1, (c₀ (hadj p.1)).target] at ht
            have hweq : dst p.1 = p.2 := hPlan.injective_vertex ht
            exact hw (by rw [← hedge_eq p.1, ← hweq]; exact Sym2.mem_mk_right _ _)
          · exact hPlan.vertex_notMem_image_Ioo (hadj p.1) p.2 ⟨t, ⟨h0, h1⟩, ht⟩
      obtain ⟨δ, hδ, hle⟩ := exists_pos_dist_of_disjoint_compact
        isCompact_singleton (isCompact_range (c₀ (hadj p.1)).continuous) hdisj
      exact ⟨δ, hδ, fun t ↦ hle _ rfl _ ⟨t, rfl⟩⟩
    by_cases hne : pairs.Nonempty
    · choose f hf_pos hf_le using fun p (hp : p ∈ pairs) ↦ hdist_one p hp
      let dmin := pairs.inf' hne (fun p ↦ if hp : p ∈ pairs then f p hp else 1)
      have hdpos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun p hp ↦ by
        simp only [hp, ↓reduceDIte]; exact hf_pos p hp
      refine ⟨dmin / 3, by positivity, fun e w hw t ↦ ?_⟩
      have hp : (e, w) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      have hle := Finset.inf'_le (fun p ↦ if hp : p ∈ pairs then f p hp else 1) hp
      simp only [hp, ↓reduceDIte] at hle
      linarith [hf_le (e, w) hp t]
    · refine ⟨1, one_pos, fun e w hw _ ↦ ?_⟩
      exact (hne ⟨(e, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩).elim
  obtain ⟨r₁, hr₁, hvsep⟩ := hvtx_pos
  obtain ⟨r₂, hr₂, hesep⟩ := hedge_pos
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  have hvtx_r : ∀ u v : V₀, u ≠ v → 3 * r < dist (z₀ u) (z₀ v) := fun u v huv ↦
    lt_of_le_of_lt (by linarith [min_le_left r₁ r₂]) (hvsep u v huv)
  have hedge_r : ∀ (e : E₀) (w : V₀), w ∉ e.1 → ∀ t : I, 2 * r < dist (z₀ w) (c₀ (hadj e) t) :=
    fun e w hw t ↦ lt_of_le_of_lt (by linarith [min_le_right r₁ r₂]) (hesep e w hw t)
  -- Step 2: clip each edge to its collar `[t_out e, t_in e]`
  have hclip : ∀ e : E₀, ∃ (t_out t_in : I), (0 : I) < t_out ∧ t_out < t_in ∧ t_in < (1 : I) ∧
      ‖c₀ (hadj e) t_out - z₀ (src e)‖ = (5 / 4) * r ∧
      ‖c₀ (hadj e) t_in - z₀ (dst e)‖ = (5 / 4) * r := fun e ↦
    clip_path_to_collars hr_pos (hvtx_r _ _ (hadj e).ne) (c₀ (hadj e))
  choose t_out t_in ht_out_pos ht_lt ht_in_lt1 ht_out_eq ht_in_eq using hclip
  let K : E₀ → Set ℂ := fun e ↦ c₀ (hadj e) '' Set.Icc (t_out e) (t_in e)
  have hK_comp : ∀ e : E₀, IsCompact (K e) := fun e ↦
    isCompact_Icc.image (c₀ (hadj e)).continuous
  have hK_disj : ∀ e₁ e₂ : E₀, e₁ ≠ e₂ → Disjoint (K e₁) (K e₂) := by
    intro e₁ e₂ hne
    have hsub1 : K e₁ ⊆ c₀ (hadj e₁) '' Set.Ioo (0 : I) 1 :=
      Set.image_mono fun t ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le (ht_out_pos e₁) h1,
        lt_of_le_of_lt h2 (ht_in_lt1 e₁)⟩
    have hsub2 : K e₂ ⊆ c₀ (hadj e₂) '' Set.Ioo (0 : I) 1 :=
      Set.image_mono fun t ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le (ht_out_pos e₂) h1,
        lt_of_le_of_lt h2 (ht_in_lt1 e₂)⟩
    have hed_ne : s(src e₁, dst e₁) ≠ s(src e₂, dst e₂) := by
      rw [hedge_eq e₁, hedge_eq e₂]; exact Subtype.coe_ne_coe.mpr hne
    exact (hPlan.disjoint_image_Ioo (hadj e₁) (hadj e₂) hed_ne).mono hsub1 hsub2
  -- Step 3: positive exterior separation `δ_ext > 0` between distinct clipped curves `K e₁, K e₂`
  have hex_ext : ∃ δ_ext > 0, ∀ e₁ e₂ : E₀, e₁ ≠ e₂ →
      ∀ x ∈ K e₁, ∀ y ∈ K e₂, δ_ext ≤ dist x y := by
    let pairs := (Finset.univ : Finset (E₀ × E₀)).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hne : pairs.Nonempty
    · choose f hf_pos hf_le using fun p (hp : p ∈ pairs) ↦
        exists_pos_dist_of_disjoint_compact (hK_comp p.1) (hK_comp p.2)
          (hK_disj p.1 p.2 (Finset.mem_filter.mp hp).2)
      refine ⟨pairs.inf' hne (fun p ↦ if hp : p ∈ pairs then f p hp else 1), ?_, ?_⟩
      · change 0 < pairs.inf' hne _
        rw [Finset.lt_inf'_iff]; intro p hp; simp only [hp, ↓reduceDIte]; exact hf_pos p hp
      · intro e₁ e₂ h12 x hx y hy
        have hp : (e₁, e₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
        have hle := Finset.inf'_le (fun p ↦ if hp : p ∈ pairs then f p hp else 1) hp
        simp only [hp, ↓reduceDIte] at hle
        exact hle.trans (hf_le (e₁, e₂) hp x hx y hy)
    · refine ⟨1, one_pos, fun e₁ e₂ h12 _ _ _ _ ↦ ?_⟩
      exact (hne ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩⟩).elim
  obtain ⟨δ_ext, hδext_pos, hδext⟩ := hex_ext
  let μ : ℝ := min (δ_ext / 4) (r / 8)
  have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
  let U : E₀ → Set ℂ := fun e ↦ ⋃ y ∈ K e, Metric.ball y μ
  have hU_open : ∀ e : E₀, IsOpen (U e) := fun e ↦
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_disj : ∀ e₁ e₂ : E₀, e₁ ≠ e₂ → Disjoint (U e₁) (U e₂) := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨y₁, hy₁, hxy₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨y₂, hy₂, hxy₂⟩
    rw [Metric.mem_ball] at hxy₁ hxy₂
    have htri := dist_triangle y₁ x y₂
    rw [dist_comm y₁ x] at htri
    linarith [hδext e₁ e₂ hne y₁ hy₁ y₂ hy₂, min_le_left (δ_ext / 4) (r / 8)]
  -- Step 4: approximate each clipped curve by a `SimpleRadialPolyline`!
  have hpoly_ex : ∀ e : E₀, ∃ P : SimpleRadialPolyline (z₀ (src e)) (z₀ (dst e)) r,
      ∀ (j : ℕ) (hj : j + 2 < P.L.length), 1 ≤ j →
        segSet (P.L[j]'(by omega)) (P.L[j + 1]'(by omega)) ⊆ U e := by
    intro e
    refine exists_simpleRadialPolyline hr_pos (hvtx_r _ _ (hadj e).ne)
      (ht_out_eq e) (ht_in_eq e) (subPathOfIcc (c₀ (hadj e)) (le_of_lt (ht_lt e)))
      (hU_open e) ?_
    rw [subPathOfIcc_range (c₀ (hadj e)) (ht_lt e)]
    intro y hy; exact Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hμ_pos⟩
  choose poly hpoly_U using hpoly_ex
  -- Step 5: verify `poly_avoids_noninc` and `poly_disjoint`!
  have hU_noninc : ∀ (e : E₀) (w : V₀), w ∉ e.1 → ∀ x ∈ U e, (3 / 2) * r < ‖x - z₀ w‖ := by
    intro e w hw x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, ⟨t, _, rfl⟩, hxy⟩
    rw [Metric.mem_ball] at hxy
    have hfar := hedge_r e w hw t
    have htri := dist_triangle (z₀ w) x (c₀ (hadj e) t)
    rw [dist_comm (z₀ w) x, dist_eq_norm x (z₀ w)] at htri
    linarith [min_le_right (δ_ext / 4) (r / 8)]
  have hstub_bound : ∀ (e : E₀) (x : ℂ),
      (x ∈ segSet ((poly e).L[0]'(by have := (poly e).length_ge; omega))
          ((poly e).L[1]'(by have := (poly e).length_ge; omega)) →
        ∃ lam ∈ Set.Icc ((4 : ℝ) / 5) 1,
          x - z₀ (src e) =
            lam • ((poly e).L[1]'(by have := (poly e).length_ge; omega) - z₀ (src e)) ∧
          ‖x - z₀ (src e)‖ ≤ (5 / 4) * r ∧
          (‖x - z₀ (src e)‖ = (5 / 4) * r →
            x = (poly e).L[1]'(by have := (poly e).length_ge; omega))) ∧
      (x ∈ segSet ((poly e).L[(poly e).L.length - 2]'(by have := (poly e).length_ge; omega))
          ((poly e).L[(poly e).L.length - 1]'(by have := (poly e).length_ge; omega)) →
        ∃ lam ∈ Set.Icc ((4 : ℝ) / 5) 1,
          x - z₀ (dst e) =
            lam • ((poly e).L[(poly e).L.length - 2]'(by have := (poly e).length_ge; omega) -
              z₀ (dst e)) ∧
          ‖x - z₀ (dst e)‖ ≤ (5 / 4) * r ∧
          (‖x - z₀ (dst e)‖ = (5 / 4) * r →
            x = (poly e).L[(poly e).L.length - 2]'(by have := (poly e).length_ge; omega))) := by
    intro e x
    have hge4 := (poly e).length_ge
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨4 / 5 + t / 5, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
      · have hvec : seg ((poly e).L[0]'(by omega)) ((poly e).L[1]'(by omega)) t - z₀ (src e) =
            (1 - t) • ((poly e).L[0]'(by omega) - z₀ (src e)) +
            t • ((poly e).L[1]'(by omega) - z₀ (src e)) := by
          rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
        rw [hvec, (poly e).start_radial]; apply Complex.ext <;> simp <;> ring
      · have hvec : seg ((poly e).L[0]'(by omega)) ((poly e).L[1]'(by omega)) t - z₀ (src e) =
            (4 / 5 + t / 5) • ((poly e).L[1]'(by omega) - z₀ (src e)) := by
          have h1 : seg ((poly e).L[0]'(by omega)) ((poly e).L[1]'(by omega)) t - z₀ (src e) =
              (1 - t) • ((poly e).L[0]'(by omega) - z₀ (src e)) +
              t • ((poly e).L[1]'(by omega) - z₀ (src e)) := by
            rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
          rw [h1, (poly e).start_radial]; apply Complex.ext <;> simp <;> ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), (poly e).second_on_collar]
        nlinarith
      · intro heq
        have hvec : seg ((poly e).L[0]'(by omega)) ((poly e).L[1]'(by omega)) t - z₀ (src e) =
            (4 / 5 + t / 5) • ((poly e).L[1]'(by omega) - z₀ (src e)) := by
          have h1 : seg ((poly e).L[0]'(by omega)) ((poly e).L[1]'(by omega)) t - z₀ (src e) =
              (1 - t) • ((poly e).L[0]'(by omega) - z₀ (src e)) +
              t • ((poly e).L[1]'(by omega) - z₀ (src e)) := by
            rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
          rw [h1, (poly e).start_radial]; apply Complex.ext <;> simp <;> ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), (poly e).second_on_collar] at heq
        have ht1' : t = 1 := by nlinarith
        rw [ht1', seg_one]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨1 - t / 5, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
      · have hvec : seg ((poly e).L[(poly e).L.length - 2]'(by omega))
              ((poly e).L[(poly e).L.length - 1]'(by omega)) t - z₀ (dst e) =
            (1 - t) • ((poly e).L[(poly e).L.length - 2]'(by omega) - z₀ (dst e)) +
            t • ((poly e).L[(poly e).L.length - 1]'(by omega) - z₀ (dst e)) := by
          rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
        rw [hvec, (poly e).end_radial]; apply Complex.ext <;> simp <;> ring
      · have hvec : seg ((poly e).L[(poly e).L.length - 2]'(by omega))
              ((poly e).L[(poly e).L.length - 1]'(by omega)) t - z₀ (dst e) =
            (1 - t / 5) • ((poly e).L[(poly e).L.length - 2]'(by omega) - z₀ (dst e)) := by
          have h1 : seg ((poly e).L[(poly e).L.length - 2]'(by omega))
                ((poly e).L[(poly e).L.length - 1]'(by omega)) t - z₀ (dst e) =
              (1 - t) • ((poly e).L[(poly e).L.length - 2]'(by omega) - z₀ (dst e)) +
              t • ((poly e).L[(poly e).L.length - 1]'(by omega) - z₀ (dst e)) := by
            rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
          rw [h1, (poly e).end_radial]; apply Complex.ext <;> simp <;> ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), (poly e).penult_on_collar]
        nlinarith
      · intro heq
        have hvec : seg ((poly e).L[(poly e).L.length - 2]'(by omega))
              ((poly e).L[(poly e).L.length - 1]'(by omega)) t - z₀ (dst e) =
            (1 - t / 5) • ((poly e).L[(poly e).L.length - 2]'(by omega) - z₀ (dst e)) := by
          have h1 : seg ((poly e).L[(poly e).L.length - 2]'(by omega))
                ((poly e).L[(poly e).L.length - 1]'(by omega)) t - z₀ (dst e) =
              (1 - t) • ((poly e).L[(poly e).L.length - 2]'(by omega) - z₀ (dst e)) +
              t • ((poly e).L[(poly e).L.length - 1]'(by omega) - z₀ (dst e)) := by
            rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
          rw [h1, (poly e).end_radial]; apply Complex.ext <;> simp <;> ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith), (poly e).penult_on_collar] at heq
        have ht0' : t = 0 := by nlinarith
        rw [ht0', seg_zero]
  have hpoly_noninc : ∀ e (w : V₀), w ∉ e.1 →
      ∀ x ∈ polyRange (poly e).L, (5 / 4) * r < ‖x - z₀ w‖ := by
    intro e w hw x hx
    have hge4 := (poly e).length_ge
    have hwu : w ≠ src e := fun h ↦ hw (by rw [← hedge_eq e, h]; exact Sym2.mem_mk_left _ _)
    have hwv : w ≠ dst e := fun h ↦ hw (by rw [← hedge_eq e, h]; exact Sym2.mem_mk_right _ _)
    rcases Set.mem_iUnion.mp hx with ⟨⟨j, hj⟩, hxj⟩
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨_, _, _, hle, _⟩ := (hstub_bound e x).1 hxj
      have htri := dist_triangle (z₀ (src e)) x (z₀ w)
      rw [dist_comm (z₀ (src e)) x, dist_eq_norm x (z₀ (src e)), dist_eq_norm x (z₀ w)] at htri
      linarith [hvtx_r (src e) w hwu.symm]
    · by_cases hjl : j = (poly e).L.length - 2
      · subst hjl
        have hidx : (poly e).L.length - 2 + 1 = (poly e).L.length - 1 := by omega
        simp only [hidx] at hxj
        obtain ⟨_, _, _, hle, _⟩ := (hstub_bound e x).2 hxj
        have htri := dist_triangle (z₀ (dst e)) x (z₀ w)
        rw [dist_comm (z₀ (dst e)) x, dist_eq_norm x (z₀ (dst e)), dist_eq_norm x (z₀ w)] at htri
        linarith [hvtx_r (dst e) w hwv.symm]
      · have hxU : x ∈ U e := hpoly_U e j (by omega) (by omega) hxj
        linarith [hU_noninc e w hw x hxU]
  -- Helper: collar endpoints of `poly e` lie in `U e`!
  have hcollar_U : ∀ e : E₀,
      (poly e).L[1]'(by have := (poly e).length_ge; omega) ∈ U e ∧
      (poly e).L[(poly e).L.length - 2]'(by have := (poly e).length_ge; omega) ∈ U e := by
    intro e; have hge4 := (poly e).length_ge
    constructor
    · exact hpoly_U e 1 (by omega) (le_refl 1) ⟨0, ⟨le_refl 0, zero_le_one⟩, seg_zero _ _⟩
    · have hidx : (poly e).L.length - 3 + 1 = (poly e).L.length - 2 := by omega
      have := hpoly_U e ((poly e).L.length - 3) (by omega) (by omega)
        ⟨1, ⟨zero_le_one, le_refl 1⟩, seg_one _ _⟩
      simpa only [hidx] using this
  -- Disjointness of two stubs: radial separation if same center, ball separation if distinct!
  have hstub_stub_disj : ∀ {e₁ e₂ : E₀} (hne : e₁ ≠ e₂) {w₁ w₂ : V₀} {a₁ a₂ x : ℂ}
      {l₁ l₂ : ℝ}, l₁ ∈ Set.Icc ((4 : ℝ) / 5) 1 → l₂ ∈ Set.Icc ((4 : ℝ) / 5) 1 →
      ‖a₁ - z₀ w₁‖ = (5 / 4) * r → ‖a₂ - z₀ w₂‖ = (5 / 4) * r →
      a₁ ∈ U e₁ → a₂ ∈ U e₂ →
      x - z₀ w₁ = l₁ • (a₁ - z₀ w₁) → x - z₀ w₂ = l₂ • (a₂ - z₀ w₂) → False := by
    intro e₁ e₂ hne w₁ w₂ a₁ a₂ x l₁ l₂ hl₁ hl₂ ha₁ ha₂ ha1U ha2U hx1 hx2
    by_cases hw : w₁ = w₂
    · subst hw
      have ha_ne : a₁ ≠ a₂ := fun heq ↦ Set.disjoint_left.mp (hU_disj e₁ e₂ hne) ha1U (heq ▸ ha2U)
      have hdiff0 : l₁ • (a₁ - z₀ w₁) - l₂ • (a₂ - z₀ w₁) = 0 := by rw [← hx1, ← hx2, sub_self]
      have hsq := radial_sep_sq ha₁ ha₂ (l₁ := l₁) (l₂ := l₂)
      rw [hdiff0, norm_zero, zero_pow two_ne_zero] at hsq
      have hpos : 0 < l₁ * l₂ * ‖(a₁ - z₀ w₁) - (a₂ - z₀ w₁)‖ ^ 2 := by
        have hsub : (a₁ - z₀ w₁) - (a₂ - z₀ w₁) = a₁ - a₂ := by ring
        rw [hsub]
        exact mul_pos (mul_pos (by linarith [hl₁.1]) (by linarith [hl₂.1]))
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha_ne)))
      nlinarith [sq_nonneg (l₁ - l₂), sq_nonneg ((5 / 4 : ℝ) * r)]
    · have h1 : ‖x - z₀ w₁‖ ≤ (5 / 4) * r := by
        rw [hx1, norm_smul, Real.norm_of_nonneg (by linarith [hl₁.1]), ha₁]; nlinarith [hl₁.2]
      have h2 : ‖x - z₀ w₂‖ ≤ (5 / 4) * r := by
        rw [hx2, norm_smul, Real.norm_of_nonneg (by linarith [hl₂.1]), ha₂]; nlinarith [hl₂.2]
      have htri := dist_triangle (z₀ w₁) x (z₀ w₂)
      rw [dist_comm (z₀ w₁) x, dist_eq_norm x (z₀ w₁), dist_eq_norm x (z₀ w₂)] at htri
      linarith [hvtx_r w₁ w₂ hw]
  -- Disjointness of a stub of `e₁` from an interior segment of `e₂` (`e₁ ≠ e₂`):
  have hstub_int_disj : ∀ {e₁ e₂ : E₀} (hne : e₁ ≠ e₂) {w₁ : V₀} {a₁ x : ℂ},
      a₁ ∈ U e₁ → ‖x - z₀ w₁‖ ≤ (5 / 4) * r → (‖x - z₀ w₁‖ = (5 / 4) * r → x = a₁) →
      ∀ (j : ℕ) (hj : j + 2 < (poly e₂).L.length), 1 ≤ j →
        x ∈ segSet ((poly e₂).L[j]'(by omega)) ((poly e₂).L[j + 1]'(by omega)) → False := by
    intro e₁ e₂ hne w₁ a₁ x ha1U hxle hxeq j hj hj1 hx2
    have hxU2 : x ∈ U e₂ := hpoly_U e₂ j hj hj1 hx2
    by_cases hw : w₁ ∈ e₂.1
    · have hge : (5 / 4) * r ≤ ‖x - z₀ w₁‖ := by
        rw [← hedge_eq e₂, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact (poly e₂).interior_outside_u j hj hj1 x hx2
        · exact (poly e₂).interior_outside_v j hj hj1 x hx2
      have hxa : x = a₁ := hxeq (le_antisymm hxle hge)
      exact Set.disjoint_left.mp (hU_disj e₁ e₂ hne) (hxa ▸ ha1U) hxU2
    · linarith [hU_noninc e₂ w₁ hw x hxU2]
  have hpoly_disj : ∀ e₁ e₂ : E₀, e₁ ≠ e₂ →
      Disjoint (polyRange (poly e₁).L) (polyRange (poly e₂).L) := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hge1 := (poly e₁).length_ge; have hge2 := (poly e₂).length_ge
    rcases Set.mem_iUnion.mp hx₁ with ⟨⟨i, hi⟩, hxi⟩
    rcases Set.mem_iUnion.mp hx₂ with ⟨⟨j, hj⟩, hxj⟩
    -- Classify segment `i` of `e₁`: start stub, end stub, or interior
    have hclass : ∀ (e : E₀) (k : ℕ) (hk : k < (poly e).L.length - 1),
        x ∈ segSet ((poly e).L[k]'(by omega)) ((poly e).L[k + 1]'(by omega)) →
        (∃ (w : V₀) (a : ℂ) (l : ℝ), l ∈ Set.Icc ((4 : ℝ) / 5) 1 ∧ ‖a - z₀ w‖ = (5 / 4) * r ∧
          a ∈ U e ∧ x - z₀ w = l • (a - z₀ w) ∧ ‖x - z₀ w‖ ≤ (5 / 4) * r ∧
          (‖x - z₀ w‖ = (5 / 4) * r → x = a)) ∨
        (∃ (m : ℕ) (hm : m + 2 < (poly e).L.length), 1 ≤ m ∧
          x ∈ segSet ((poly e).L[m]'(by omega)) ((poly e).L[m + 1]'(by omega))) := by
      intro e k hk hxk
      have hge := (poly e).length_ge
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨l, hl, hvec, hle, heq⟩ := (hstub_bound e x).1 hxk
        exact Or.inl ⟨src e, _, l, hl, (poly e).second_on_collar, (hcollar_U e).1, hvec, hle, heq⟩
      · by_cases hkl : k = (poly e).L.length - 2
        · subst hkl
          have hidx : (poly e).L.length - 2 + 1 = (poly e).L.length - 1 := by omega
          simp only [hidx] at hxk
          obtain ⟨l, hl, hvec, hle, heq⟩ := (hstub_bound e x).2 hxk
          exact Or.inl ⟨dst e, _, l, hl, (poly e).penult_on_collar, (hcollar_U e).2, hvec, hle, heq⟩
        · exact Or.inr ⟨k, by omega, by omega, hxk⟩
    rcases hclass e₁ i hi hxi with
      ⟨w₁, a₁, l₁, hl₁, ha₁, ha1U, hx1, hle1, heq1⟩ | ⟨m₁, hm₁, hm1, hxm1⟩
    · rcases hclass e₂ j hj hxj with
        ⟨w₂, a₂, l₂, hl₂, ha₂, ha2U, hx2, _, _⟩ | ⟨m₂, hm₂, hm2, hxm2⟩
      · exact hstub_stub_disj hne hl₁ hl₂ ha₁ ha₂ ha1U ha2U hx1 hx2
      · exact hstub_int_disj hne ha1U hle1 heq1 m₂ hm₂ hm2 hxm2
    · rcases hclass e₂ j hj hxj with
        ⟨w₂, a₂, l₂, hl₂, ha₂, ha2U, _, hle2, heq2⟩ | ⟨m₂, hm₂, hm2, hxm2⟩
      · exact hstub_int_disj hne.symm ha2U hle2 heq2 m₁ hm₁ hm1 hxm1
      · exact Set.disjoint_left.mp (hU_disj e₁ e₂ hne)
          (hpoly_U e₁ m₁ hm₁ hm1 hxm1) (hpoly_U e₂ m₂ hm₂ hm2 hxm2)
  exact ⟨⟨r, hr_pos, hvtx_r, src, dst, hadj, hedge_eq, poly, hpoly_disj, hpoly_noninc⟩⟩

/-- Given a `PlaneGraphRadialSkeleton` and any finite set `Vpts : Finset ℂ` of points on vertex
circles `⋃ w, sphere (z₀ w) r` that avoid all skeleton endpoints `L[0]` and `L[last]`, there exists
a uniform positive offset width `ε > 0` (`ε ≤ r / 4`) such that for all canonical edges `e` and
offsets `|s| ≤ ε`:
1. `offsetLanePath (S.poly e) s` is injective;
2. its entire range is disjoint from `Vpts`;
3. its open interior (`t ∈ Ioo 0 1`) lies strictly outside `⋃ w : V₀, closedBall (z₀ w) S.r`;
4. any two distinct pairs `(e₁, s₁) ≠ (e₂, s₂)` have completely disjoint `offsetLanePath` ranges. -/
theorem exists_tube_width_avoiding {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} {z₀ : V₀ → ℂ} (S : PlaneGraphRadialSkeleton G₀ z₀)
    (Vpts : Finset ℂ)
    (hVpts_sph : ∀ p ∈ Vpts, ∃ w : V₀, ‖p - z₀ w‖ = S.r)
    (hVpts_avoid : ∀ e,
      (S.poly e).L[0]'(by have := (S.poly e).length_ge; omega) ∉ Vpts ∧
      (S.poly e).L[(S.poly e).L.length - 1]'(by have := (S.poly e).length_ge; omega) ∉ Vpts) :
    ∃ ε > 0, ε ≤ S.r / 4 ∧
      (∀ e s, |s| ≤ ε → Function.Injective (offsetLanePath (S.poly e) s)) ∧
      (∀ e s, |s| ≤ ε → ∀ p ∈ Vpts, p ∉ Set.range (offsetLanePath (S.poly e) s)) ∧
      (∀ e s, |s| ≤ ε → ∀ t ∈ Set.Ioo (0 : I) 1, ∀ w : V₀,
        S.r < ‖offsetLanePath (S.poly e) s t - z₀ w‖) ∧
      (∀ e₁ e₂ s₁ s₂, |s₁| ≤ ε → |s₂| ≤ ε → (e₁ ≠ e₂ ∨ s₁ ≠ s₂) →
        Disjoint (Set.range (offsetLanePath (S.poly e₁) s₁))
          (Set.range (offsetLanePath (S.poly e₂) s₂))) := by
  classical
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  have hcomp_poly : ∀ e : E₀, IsCompact (polyRange (S.poly e).L) := fun e ↦
    isCompact_iUnion fun j ↦ isCompact_segSet _ _
  -- Every point `p ∈ Vpts` is disjoint from `polyRange (S.poly e).L`!
  have hVpts_disj : ∀ (e : E₀) (p : ℂ), p ∈ Vpts → p ∉ polyRange (S.poly e).L := by
    intro e p hp hp_in
    obtain ⟨w, hw_sph⟩ := hVpts_sph p hp
    by_cases hwe : w ∈ e.1
    · have hge4 := (S.poly e).length_ge
      rcases Set.mem_iUnion.mp hp_in with ⟨⟨j, hj⟩, ⟨t, ht, hpt⟩⟩
      rw [← S.edge_eq e, Sym2.mem_iff] at hwe
      by_cases hj0 : j = 0
      · subst hj0
        rcases hwe with rfl | rfl
        · -- `p` on start stub with `‖p - z₀ (src e)‖ = S.r` forces `t = 0`, `p = L[0]`.
          have hvec :
              seg ((S.poly e).L[0]'(by omega)) ((S.poly e).L[1]'(by omega)) t - z₀ (S.src e) =
              (4 / 5 + t / 5) • ((S.poly e).L[1]'(by omega) - z₀ (S.src e)) := by
            have h1 :
                seg ((S.poly e).L[0]'(by omega)) ((S.poly e).L[1]'(by omega)) t - z₀ (S.src e) =
                (1 - t) • ((S.poly e).L[0]'(by omega) - z₀ (S.src e)) +
                t • ((S.poly e).L[1]'(by omega) - z₀ (S.src e)) := by
              rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
            rw [h1, (S.poly e).start_radial]; apply Complex.ext <;> simp <;> ring
          rw [← hpt, hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]),
            (S.poly e).second_on_collar] at hw_sph
          have ht0 : t = 0 := by nlinarith [S.r_pos]
          rw [ht0, seg_zero] at hpt
          exact (hVpts_avoid e).1 (hpt ▸ hp)
        · -- `‖p - z₀ (src e)‖ ≤ 5/4 r` while `‖p - z₀ (dst e)‖ = r`, contradicts `3r < dist`!
          have hle : ‖p - z₀ (S.src e)‖ ≤ (5 / 4) * S.r := by
            have hvec : p - z₀ (S.src e) =
                (4 / 5 + t / 5) • ((S.poly e).L[1]'(by omega) - z₀ (S.src e)) := by
              rw [← hpt]
              have h1 :
                  seg ((S.poly e).L[0]'(by omega)) ((S.poly e).L[1]'(by omega)) t - z₀ (S.src e) =
                  (1 - t) • ((S.poly e).L[0]'(by omega) - z₀ (S.src e)) +
                  t • ((S.poly e).L[1]'(by omega) - z₀ (S.src e)) := by
                rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
              rw [h1, (S.poly e).start_radial]; apply Complex.ext <;> simp <;> ring
            rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]),
              (S.poly e).second_on_collar]; nlinarith [ht.2, S.r_pos]
          have htri := dist_triangle (z₀ (S.src e)) p (z₀ (S.dst e))
          rw [dist_comm (z₀ (S.src e)) p, dist_eq_norm p (z₀ (S.src e)),
            dist_eq_norm p (z₀ (S.dst e))] at htri
          linarith [S.vtx_sep (S.src e) (S.dst e) (S.adj e).ne, S.r_pos]
      · by_cases hjl : j = (S.poly e).L.length - 2
        · subst hjl
          have hidx : (S.poly e).L.length - 2 + 1 = (S.poly e).L.length - 1 := by omega
          simp only [hidx] at hpt
          rcases hwe with rfl | rfl
          · have hle : ‖p - z₀ (S.dst e)‖ ≤ (5 / 4) * S.r := by
              have hvec : p - z₀ (S.dst e) = (1 - t / 5) •
                  ((S.poly e).L[(S.poly e).L.length - 2]'(by omega) - z₀ (S.dst e)) := by
                rw [← hpt]; have h1 : seg ((S.poly e).L[(S.poly e).L.length - 2]'(by omega))
                      ((S.poly e).L[(S.poly e).L.length - 1]'(by omega)) t - z₀ (S.dst e) =
                    (1 - t) • ((S.poly e).L[(S.poly e).L.length - 2]'(by omega) - z₀ (S.dst e)) +
                    t • ((S.poly e).L[(S.poly e).L.length - 1]'(by omega) - z₀ (S.dst e)) := by
                  rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
                rw [h1, (S.poly e).end_radial]; apply Complex.ext <;> simp <;> ring
              rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                (S.poly e).penult_on_collar]; nlinarith [ht.1, S.r_pos]
            have htri := dist_triangle (z₀ (S.src e)) p (z₀ (S.dst e))
            rw [dist_comm (z₀ (S.src e)) p, dist_eq_norm p (z₀ (S.src e)),
              dist_eq_norm p (z₀ (S.dst e))] at htri
            linarith [S.vtx_sep (S.src e) (S.dst e) (S.adj e).ne, S.r_pos]
          · have hvec : seg ((S.poly e).L[(S.poly e).L.length - 2]'(by omega))
                  ((S.poly e).L[(S.poly e).L.length - 1]'(by omega)) t - z₀ (S.dst e) =
                (1 - t / 5) •
                  ((S.poly e).L[(S.poly e).L.length - 2]'(by omega) - z₀ (S.dst e)) := by
              have h1 : seg ((S.poly e).L[(S.poly e).L.length - 2]'(by omega))
                    ((S.poly e).L[(S.poly e).L.length - 1]'(by omega)) t - z₀ (S.dst e) =
                  (1 - t) • ((S.poly e).L[(S.poly e).L.length - 2]'(by omega) - z₀ (S.dst e)) +
                  t • ((S.poly e).L[(S.poly e).L.length - 1]'(by omega) - z₀ (S.dst e)) := by
                rw [seg_eq_add_smul]; apply Complex.ext <;> simp <;> ring
              rw [h1, (S.poly e).end_radial]; apply Complex.ext <;> simp <;> ring
            rw [← hpt, hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              (S.poly e).penult_on_collar] at hw_sph
            have ht1 : t = 1 := by nlinarith [S.r_pos]
            rw [ht1, seg_one] at hpt
            exact (hVpts_avoid e).2 (hpt ▸ hp)
        · rcases hwe with rfl | rfl
          · have := (S.poly e).interior_outside_u j (by omega) (by omega) p ⟨t, ht, hpt⟩
            linarith [S.r_pos]
          · have := (S.poly e).interior_outside_v j (by omega) (by omega) p ⟨t, ht, hpt⟩
            linarith [S.r_pos]
    · linarith [S.poly_avoids_noninc e w hwe p hp_in, S.r_pos]
  -- Positive distance `d_edge > 0` between distinct skeletons `polyRange (S.poly e₁).L` and `e₂`
  have hex_ed : ∃ d_ed > 0, ∀ e₁ e₂ : E₀, e₁ ≠ e₂ →
      ∀ x ∈ polyRange (S.poly e₁).L, ∀ y ∈ polyRange (S.poly e₂).L, d_ed ≤ dist x y := by
    let pairs := (Finset.univ : Finset (E₀ × E₀)).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hne : pairs.Nonempty
    · choose f hf_pos hf_le using fun p (hp : p ∈ pairs) ↦
        exists_pos_dist_of_disjoint_compact (hcomp_poly p.1) (hcomp_poly p.2)
          (S.poly_disjoint p.1 p.2 (Finset.mem_filter.mp hp).2)
      refine ⟨pairs.inf' hne (fun p ↦ if hp : p ∈ pairs then f p hp else 1), ?_, ?_⟩
      · change 0 < pairs.inf' hne _
        rw [Finset.lt_inf'_iff]; intro p hp; simp only [hp, ↓reduceDIte]; exact hf_pos p hp
      · intro e₁ e₂ h12 x hx y hy
        have hp : (e₁, e₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
        have hle := Finset.inf'_le (fun p ↦ if hp : p ∈ pairs then f p hp else 1) hp
        simp only [hp, ↓reduceDIte] at hle; exact hle.trans (hf_le (e₁, e₂) hp x hx y hy)
    · refine ⟨1, one_pos, fun e₁ e₂ h12 _ _ _ _ ↦ ?_⟩
      exact (hne ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩⟩).elim
  -- Positive distance `d_vp > 0` between `Vpts` and every `polyRange (S.poly e).L`
  have hex_vp : ∃ d_vp > 0, ∀ (e : E₀) (p : ℂ), p ∈ Vpts →
      ∀ y ∈ polyRange (S.poly e).L, d_vp ≤ dist p y := by
    let pairs := (Finset.univ : Finset E₀) ×ˢ Vpts
    by_cases hne : pairs.Nonempty
    · choose f hf_pos hf_le using fun q (hq : q ∈ pairs) ↦
        exists_pos_dist_of_disjoint_compact isCompact_singleton (hcomp_poly q.1)
          (Set.disjoint_singleton_left.mpr (hVpts_disj q.1 q.2 (Finset.mem_product.mp hq).2))
      refine ⟨pairs.inf' hne (fun q ↦ if hq : q ∈ pairs then f q hq else 1), ?_, ?_⟩
      · change 0 < pairs.inf' hne _
        rw [Finset.lt_inf'_iff]; intro q hq; simp only [hq, ↓reduceDIte]; exact hf_pos q hq
      · intro e p hp y hy
        have hq : (e, p) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩
        have hle := Finset.inf'_le (fun q ↦ if hq : q ∈ pairs then f q hq else 1) hq
        simp only [hq, ↓reduceDIte] at hle; exact hle.trans (hf_le (e, p) hq p rfl y hy)
    · refine ⟨1, one_pos, fun e p hp _ _ ↦ ?_⟩
      exact (hne ⟨(e, p), Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩⟩).elim
  obtain ⟨d_ed, hded_pos, hded⟩ := hex_ed
  obtain ⟨d_vp, hdvp_pos, hdvp⟩ := hex_vp
  have hr_pos := S.r_pos
  let ρ : ℝ := min (d_ed / 3) (min (d_vp / 2) (S.r / 8))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Apply `exists_offset_lane_width` to every canonical edge `e : E₀`
  choose ε_e hεe_pos hεe_max hεe_r4 hεe_simp hεe_rho hεe_out hεe_disj using
    fun e : E₀ ↦ exists_offset_lane_width S.r_pos hρ_pos (by positivity : 0 < S.r / 4) (S.poly e)
  by_cases hE_ne : (Finset.univ : Finset E₀).Nonempty
  · let ε : ℝ := (Finset.univ : Finset E₀).inf' hE_ne ε_e
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hE_ne).mpr fun e _ ↦ hεe_pos e
    have hε_le : ∀ e : E₀, ε ≤ ε_e e := fun e ↦ Finset.inf'_le ε_e (Finset.mem_univ e)
    refine ⟨ε, hε_pos, (hε_le hE_ne.choose).trans (hεe_r4 hE_ne.choose), ?_, ?_, ?_, ?_⟩
    · intro e s hs
      exact offsetLanePath_injective (hεe_simp e s (hs.trans (hε_le e)))
    · intro e s hs p hp hp_in
      rw [offsetLanePath_range] at hp_in
      obtain ⟨y, hy, hdist⟩ := hεe_rho e s (hs.trans (hε_le e)) p hp_in
      have := hdvp e p hp y hy
      have hρ_vp : ρ ≤ d_vp / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · intro e s hs t ht w
      by_cases hwe : w ∈ e.1
      · rw [← S.edge_eq e, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact (hεe_out e s (hs.trans (hε_le e)) t ht).1
        · exact (hεe_out e s (hs.trans (hε_le e)) t ht).2
      · have hx_in : offsetLanePath (S.poly e) s t ∈ polyRange (offsetVertices (S.poly e) s) := by
          rw [← offsetLanePath_range]; exact ⟨t, rfl⟩
        obtain ⟨y, hy, hdist⟩ := hεe_rho e s (hs.trans (hε_le e)) _ hx_in
        have hfar := S.poly_avoids_noninc e w hwe y hy
        have htri := dist_triangle y (offsetLanePath (S.poly e) s t) (z₀ w)
        rw [dist_comm y (offsetLanePath (S.poly e) s t), dist_eq_norm y (z₀ w),
          dist_eq_norm (offsetLanePath (S.poly e) s t) (z₀ w)] at htri
        have hρ_r : ρ ≤ S.r / 8 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    · intro e₁ e₂ s₁ s₂ hs₁ hs₂ hor
      rw [offsetLanePath_range, offsetLanePath_range]
      rcases hor with hene | hsne
      · rw [Set.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨y₁, hy₁, hd₁⟩ := hεe_rho e₁ s₁ (hs₁.trans (hε_le e₁)) x hx₁
        obtain ⟨y₂, hy₂, hd₂⟩ := hεe_rho e₂ s₂ (hs₂.trans (hε_le e₂)) x hx₂
        have htri := dist_triangle y₁ x y₂
        rw [dist_comm y₁ x] at htri
        have hρ_ed : ρ ≤ d_ed / 3 := min_le_left _ _
        linarith [hded e₁ e₂ hene y₁ hy₁ y₂ hy₂]
      · by_cases heq : e₁ = e₂
        · subst heq
          exact hεe_disj e₁ s₁ s₂ (hs₁.trans (hε_le e₁)) (hs₂.trans (hε_le e₁)) hsne
        · rw [Set.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, hy₁, hd₁⟩ := hεe_rho e₁ s₁ (hs₁.trans (hε_le e₁)) x hx₁
          obtain ⟨y₂, hy₂, hd₂⟩ := hεe_rho e₂ s₂ (hs₂.trans (hε_le e₂)) x hx₂
          have htri := dist_triangle y₁ x y₂
          rw [dist_comm y₁ x] at htri
          have hρ_ed : ρ ≤ d_ed / 3 := min_le_left _ _
          linarith [hded e₁ e₂ heq y₁ hy₁ y₂ hy₂]
  · refine ⟨S.r / 4, by positivity, le_refl _, ?_, ?_, ?_, ?_⟩
    · intro e; exact (hE_ne ⟨e, Finset.mem_univ e⟩).elim
    · intro e; exact (hE_ne ⟨e, Finset.mem_univ e⟩).elim
    · intro e; exact (hE_ne ⟨e, Finset.mem_univ e⟩).elim
    · intro e₁; exact (hE_ne ⟨e₁, Finset.mem_univ e₁⟩).elim

end PolylineTubes

end

end Papers.arxiv_2403_04905
