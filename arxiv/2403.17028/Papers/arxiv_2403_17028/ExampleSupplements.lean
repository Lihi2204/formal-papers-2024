module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2403_17028.SemipolytopeExamples

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Supplementary Section 2.3 and Section 4 Statements

Formalizes Section 2.3 (`main.tex:299–301`, `352`, `357–359`) and Section 4 (`main.tex:666–668`,
`676`, `737`) supplements of `arXiv:2403.17028v1` under standard Lean axioms: vertex lower
bound (`extremePoints_ncard_ge_dyadicDim_add_one`), 1D polytope interval equality
(`dyadicPolytope_dim_one_eq_dyadicConvHull_pair`), triangle walls (`tri301_walls_td_and_ta`),
real/dyadic quasipolytopes (`IsRealQuasipolytope`, `IsDyadicQuasipolytope`,
`dyadicInterior_isDyadicQuasipolytope_not_semipolytope`), and `Ex:qpol` / Ex. 4.6 supplements.
-/

public section

namespace Papers.arxiv_2403_17028

open Finset Function Set
open scoped BigOperators Pointwise Affine

private lemma vec1Equiv_apply (t : DyadicRat) (i : Fin 1) : vec1Equiv t i = t := rfl
private lemma det2_eq (u v : Fin 2 → DyadicRat) : det2 u v = u 0 * v 1 - v 0 * u 1 := rfl
private lemma dyadicToReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    dyadicToReal ofNat(n) = OfNat.ofNat n := map_ofNat dyadicToReal n
private lemma dyadic_three_rat : ((3 : DyadicRat) : ℚ) = 3 := rfl

/-! ### Vertex count bound (Section 2.3) -/

/-- Any nonempty algebraic dyadic convex set $D \le \mathbb{D}^n$ with polytopal convex
$\mathbb{D}$-hull has at least $\dim(D) + 1$ vertices (`main.tex:352`). -/
theorem extremePoints_ncard_ge_dyadicDim_add_one {n : ℕ}
    {D : DyadicGroupoid (Fin n → DyadicRat)}
    (hDne : (D : Set (Fin n → DyadicRat)).Nonempty)
    (hE : IsDyadicPolytope (dyadicConvHull (D : Set (Fin n → DyadicRat)))) :
    dyadicDim (D : Set (Fin n → DyadicRat)) + 1 ≤
      ((realConvHull (D : Set (Fin n → DyadicRat))).extremePoints ℝ).ncard := by
  classical
  let D_set : Set (Fin n → DyadicRat) := D
  let V : Set (Fin n → ℝ) := (realConvHull D_set).extremePoints ℝ
  have hPoly : Convex.IsPolytope (realConvHull D_set) :=
    realConvHull_dyadicConvHull D_set ▸ hE.isPolytope_realConvHull
  have hVfin : V.Finite := hPoly.extremePoints_finite
  have hVne : V.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    have hrc : realConvHull D_set = ∅ := by
      rw [hPoly.convexHull_extremePoints]; change convexHull ℝ V = ∅; rw [hem, convexHull_empty]
    obtain ⟨x₀, hx₀⟩ := hDne
    exact (hrc ▸ subset_convexHull ℝ _ ⟨x₀, hx₀, rfl⟩ : dyadicToRealVec n x₀ ∈ (∅ : Set _))
  obtain ⟨v₀, hv₀⟩ := hVne
  let S_fin : Finset (Fin n → ℝ) := hVfin.toFinset
  have hv₀S : v₀ ∈ S_fin := hVfin.mem_toFinset.mpr hv₀
  have hsp_le : vectorSpan ℝ (dyadicToRealVec n '' D_set) ≤ vectorSpan ℝ V := by
    have h1 := vectorSpan_mono ℝ (subset_convexHull ℝ (dyadicToRealVec n '' D_set))
    have h2 : vectorSpan ℝ (realConvHull D_set) = vectorSpan ℝ V := by
      dsimp only [V]; conv_lhs => rw [hPoly.convexHull_extremePoints]
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact h2 ▸ h1
  let T : Finset (Fin n → ℝ) := (S_fin.erase v₀).image (fun x ↦ x - v₀)
  have hsp_span : vectorSpan ℝ V ≤ Submodule.span ℝ (T : Set (Fin n → ℝ)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hmem : ∀ z ∈ V, z - v₀ ∈ Submodule.span ℝ (T : Set (Fin n → ℝ)) := fun z hz ↦ by
      by_cases hzv : z = v₀
      · subst hzv; rw [sub_self]; exact (Submodule.span ℝ _).zero_mem
      · refine Submodule.subset_span ?_
        rw [Finset.coe_image]
        exact ⟨z, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzv, hVfin.mem_toFinset.mpr hz⟩),
          rfl⟩
    dsimp only; rw [vsub_eq_sub, show a - b = (a - v₀) - (b - v₀) by abel]
    exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
  have hle_fr : dyadicDim D_set ≤ (S_fin.erase v₀).card := by
    rw [dyadicDim_def]
    calc Module.finrank ℝ (vectorSpan ℝ (dyadicToRealVec n '' D_set))
        ≤ Module.finrank ℝ (Submodule.span ℝ (T : Set (Fin n → ℝ))) :=
          Submodule.finrank_mono (hsp_le.trans hsp_span)
      _ ≤ T.card := by simpa using finrank_span_le_card (R := ℝ) (s := (T : Set (Fin n → ℝ)))
      _ ≤ (S_fin.erase v₀).card := Finset.card_image_le
  have hcard_erase : (S_fin.erase v₀).card + 1 = S_fin.card := Finset.card_erase_add_one hv₀S
  have hncard : S_fin.card = V.ncard := (Set.ncard_eq_toFinset_card V hVfin).symm
  change dyadicDim D_set + 1 ≤ V.ncard; omega

/-! ### 1D polytope interval equality (`L:3walls`) -/

private lemma left_mem_extremePoints_convexHull_pair {n : ℕ} {x₀ x₁ : Fin n → ℝ}
    (hne : x₀ ≠ x₁) :
    x₀ ∈ (convexHull ℝ ({x₀, x₁} : Set (Fin n → ℝ))).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (by simp), fun a ha b hb hseg ↦ ?_⟩
  have hrep : ∀ p ∈ convexHull ℝ ({x₀, x₁} : Set (Fin n → ℝ)),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • x₀ + t • x₁ := fun p hp ↦ by
    rw [convexHull_pair, segment_eq_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp; exact ⟨t, ht.1, ht.2, rfl⟩
  obtain ⟨t₁, ht₁0, _, rfl⟩ := hrep a ha; obtain ⟨t₂, ht₂0, _, rfl⟩ := hrep b hb
  obtain ⟨c₁, c₂, hc₁, hc₂, hcomb⟩ := mem_openSegment_iff_div.mp hseg
  let s₁ := c₁ / (c₁ + c₂); let s₂ := c₂ / (c₁ + c₂)
  have hs₁ : 0 < s₁ := div_pos hc₁ (add_pos hc₁ hc₂)
  have hs₂ : 0 < s₂ := div_pos hc₂ (add_pos hc₁ hc₂)
  have hs12 : s₁ + s₂ = 1 := by
    dsimp [s₁, s₂]; rw [← add_div, div_self (add_pos hc₁ hc₂).ne']
  have hsub : s₁ • ((1 - t₁) • x₀ + t₁ • x₁) + s₂ • ((1 - t₂) • x₀ + t₂ • x₁) -
      (s₁ + s₂) • x₀ = 0 := by
    change (c₁ / (c₁ + c₂)) • _ + (c₂ / (c₁ + c₂)) • _ - _ = 0
    rw [hcomb, hs12, one_smul, sub_self]
  have hlin : (s₁ * t₁ + s₂ * t₂) • (x₁ - x₀) = 0 := by rw [← hsub]; module
  have hst0 : s₁ * t₁ + s₂ * t₂ = 0 :=
    (smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hne.symm)
  have ht₁_eq : t₁ = 0 :=
    (mul_eq_zero.mp (by nlinarith [mul_nonneg hs₁.le ht₁0, mul_nonneg hs₂.le ht₂0])).resolve_left
      hs₁.ne'
  have ht₂_eq : t₂ = 0 :=
    (mul_eq_zero.mp (by nlinarith [mul_nonneg hs₁.le ht₁0, mul_nonneg hs₂.le ht₂0])).resolve_left
      hs₂.ne'
  simp [ht₁_eq, ht₂_eq]

private lemma extremePoints_convexHull_pair_eq {n : ℕ} {x₀ x₁ : Fin n → ℝ} (hne : x₀ ≠ x₁) :
    (convexHull ℝ ({x₀, x₁} : Set (Fin n → ℝ))).extremePoints ℝ = {x₀, x₁} := by
  ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ extremePoints_convexHull_subset hy, ?_⟩
  rintro (rfl | rfl)
  · exact left_mem_extremePoints_convexHull_pair hne
  · rw [Set.pair_comm]; exact left_mem_extremePoints_convexHull_pair hne.symm

/-- Every 1-dimensional dyadic polytope $P \subseteq \mathbb{D}^n$ equals
$\mathrm{conv}_{\mathbb{D}}\{v_0, v_1\}$ for two distinct vertices $v_0 \ne v_1$ in $P$, and the
extreme points of $\mathrm{conv}_{\mathbb{R}}(P)$ are the images of $v_0, v_1$ (`L:3walls`). -/
theorem dyadicPolytope_dim_one_eq_dyadicConvHull_pair {n : ℕ}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) (hdim : dyadicDim P = 1) :
    ∃ v₀ v₁ : Fin n → DyadicRat, v₀ ≠ v₁ ∧ v₀ ∈ P ∧ v₁ ∈ P ∧
      P = dyadicConvHull {v₀, v₁} ∧
      (realConvHull P).extremePoints ℝ = dyadicToRealVec n '' {v₀, v₁} := by
  obtain ⟨d, f, Q, hd, hf_inj, hfQ, hQdp, hQdim⟩ := isDyadicPolytope_pullback_affine hP
  have hd1 : d = 1 := hd.trans hdim; subst hd1
  obtain ⟨a, b, hab, hQ_eq⟩ :=
    dyadicSemipolytope_dim_one_eq_closedInterval Q hQdp.isDyadicSemipolytope hQdim
  let u₀ := vec1Equiv a; let u₁ := vec1Equiv b; let v₀ := f u₀; let v₁ := f u₁
  have hu_ne : u₀ ≠ u₁ := fun heq ↦
    hab.ne (by simpa [u₀, u₁, vec1Equiv_apply] using congrFun heq 0)
  have hv_ne : v₀ ≠ v₁ := fun heq ↦ hu_ne (hf_inj heq)
  have hv₀P : v₀ ∈ P := hfQ ▸ ⟨u₀, hQ_eq.symm ▸ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, rfl⟩
  have hv₁P : v₁ ∈ P := hfQ ▸ ⟨u₁, hQ_eq.symm ▸ ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, rfl⟩
  have hQ_conv : Q = dyadicConvHull ({u₀, u₁} : Set (Fin 1 → DyadicRat)) := by
    ext u
    rw [hQ_eq, mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair, segment_eq_image]
    constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      have hdiff : 0 < dyadicToReal b - dyadicToReal a :=
        sub_pos.mpr (dyadicToReal_lt_iff.mpr hab)
      let s := (dyadicToReal t - dyadicToReal a) / (dyadicToReal b - dyadicToReal a)
      refine ⟨s, ⟨div_nonneg (sub_nonneg.mpr (dyadicToReal_le_iff.mpr hta)) hdiff.le,
        (div_le_one hdiff).mpr (sub_le_sub_right (dyadicToReal_le_iff.mpr htb) _)⟩, ?_⟩
      ext i; rw [Fin.eq_zero i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
        u₀, u₁, vec1Equiv_apply, s]
      field_simp [hdiff.ne']; ring
    · rintro ⟨s, ⟨hs0, hs1⟩, hseq⟩
      have h0 := congrFun hseq 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
        u₀, u₁, vec1Equiv_apply] at h0
      have habR : dyadicToReal a ≤ dyadicToReal b := dyadicToReal_le_iff.mpr hab.le
      refine ⟨u 0, ⟨dyadicToReal_le_iff.mp (by nlinarith),
        dyadicToReal_le_iff.mp (by nlinarith)⟩,
        funext fun i ↦ by rw [Fin.eq_zero i, vec1Equiv_apply]⟩
  have hP_eq : P = dyadicConvHull ({v₀, v₁} : Set (Fin n → DyadicRat)) := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · intro x hxP; obtain ⟨u, huQ, rfl⟩ := hfQ.symm ▸ hxP
      rw [hQ_conv, mem_dyadicConvHull_iff] at huQ
      rw [mem_dyadicConvHull_iff, realConvHull_def, ← dyadicAffineMapToReal_comp_vec f u]
      have himg : dyadicAffineMapToReal f '' realConvHull ({u₀, u₁} : Set (Fin 1 → DyadicRat)) =
          convexHull ℝ (dyadicToRealVec n '' ({v₀, v₁} : Set (Fin n → DyadicRat))) := by
        rw [realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
          show (dyadicAffineMapToReal f ∘ dyadicToRealVec 1) = dyadicToRealVec n ∘ f from
            funext fun z ↦ dyadicAffineMapToReal_comp_vec f z,
          Set.image_comp, Set.image_insert_eq, Set.image_singleton]
      rw [← himg]; exact ⟨dyadicToRealVec 1 u, huQ, rfl⟩
    · have hsub : dyadicConvHull ({v₀, v₁} : Set (Fin n → DyadicRat)) ⊆ dyadicConvHull P :=
        fun z hz ↦ by
          rw [mem_dyadicConvHull_iff, realConvHull_def] at hz ⊢
          exact convexHull_mono (Set.image_mono (by rintro w (rfl | rfl) <;> assumption)) hz
      have hxP := hsub hx; rwa [← hP.2.1] at hxP
  refine ⟨v₀, v₁, hv_ne, hv₀P, hv₁P, hP_eq, ?_⟩
  have hrc : realConvHull P =
      convexHull ℝ ({dyadicToRealVec n v₀, dyadicToRealVec n v₁} : Set (Fin n → ℝ)) := by
    conv_lhs => rw [hP_eq]
    rw [realConvHull_dyadicConvHull, realConvHull_def, Set.image_insert_eq, Set.image_singleton]
  rw [hrc, extremePoints_convexHull_pair_eq (fun h ↦ hv_ne (dyadicToRealVec_injective n h)),
    Set.image_insert_eq, Set.image_singleton]

/-! ### Walls of $T_d$ and $T_a$ (Section 2.3) -/

private lemma isDyadicWall_inter {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {G : DyadicGroupoid E} {W₁ W₂ : Set E} (h₁ : IsDyadicWall G W₁) (h₂ : IsDyadicWall G W₂) :
    IsDyadicWall G (W₁ ∩ W₂) := by
  refine ⟨Set.inter_subset_left.trans h₁.subset, fun a ha b hb ↦ ?_⟩
  simp only [Set.mem_inter_iff]; rw [h₁.mid_mem_iff ha hb, h₂.mid_mem_iff ha hb]; tauto

private lemma isDyadicWall_congr_set {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {G₁ G₂ : DyadicGroupoid E} (h : (G₁ : Set E) = (G₂ : Set E)) {W : Set E}
    (hW : IsDyadicWall G₁ W) : IsDyadicWall G₂ W :=
  SetLike.coe_injective h ▸ hW

private lemma tri301_edge_walls_and_coords :
    let Td := isDyadicPolytope_tri301Polytope.1.toDyadicGroupoid
    (IsDyadicWall Td (dyadicConvHull {tri301VertA, tri301VertB}) ∧
      IsDyadicWall Td (dyadicConvHull {tri301VertB, tri301VertC}) ∧
      IsDyadicWall Td (dyadicConvHull {tri301VertA, tri301VertC})) ∧
    ((∀ p ∈ dyadicConvHull ({tri301VertA, tri301VertB} : Set (Fin 2 → DyadicRat)), p 1 = 0) ∧
      (∀ p ∈ dyadicConvHull ({tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)),
        p 0 + 3 * p 1 = 3) ∧
      (∀ p ∈ dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat)), p 0 = 0)) := by
  intro Td
  have hABC_det : det2 (tri301VertB - tri301VertA) (tri301VertC - tri301VertA) ≠ 0 := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) h; rw [det2_eq] at hq
    norm_num [tri301VertA_def, tri301VertB_def, tri301VertC_def, dyadic_three_rat] at hq
  have hBCA_det : det2 (tri301VertC - tri301VertB) (tri301VertA - tri301VertB) ≠ 0 := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) h; rw [det2_eq] at hq
    norm_num [tri301VertA_def, tri301VertB_def, tri301VertC_def, dyadic_three_rat] at hq
  have hACB_det : det2 (tri301VertC - tri301VertA) (tri301VertB - tri301VertA) ≠ 0 := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) h; rw [det2_eq] at hq
    norm_num [tri301VertA_def, tri301VertB_def, tri301VertC_def, dyadic_three_rat] at hq
  have hAB := isDyadicWall_triangle_side hABC_det
  have hBC := isDyadicWall_triangle_side hBCA_det
  have hAC := isDyadicWall_triangle_side hACB_det
  have hS1 : ({tri301VertB, tri301VertC, tri301VertA} : Set (Fin 2 → DyadicRat)) =
      {tri301VertA, tri301VertB, tri301VertC} := by ext x; simp; tauto
  have hS2 : ({tri301VertA, tri301VertC, tri301VertB} : Set (Fin 2 → DyadicRat)) =
      {tri301VertA, tri301VertB, tri301VertC} := by ext x; simp; tauto
  rw [hS1] at hBC; rw [hS2] at hAC
  have hG : (dyadicConvHullGroupoid
      ({tri301VertA, tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)) :
      Set (Fin 2 → DyadicRat)) = (Td : Set (Fin 2 → DyadicRat)) := by
    change dyadicConvHull _ = tri301Polytope; rw [tri301Polytope_def]
  refine ⟨⟨isDyadicWall_congr_set hG hAB, isDyadicWall_congr_set hG hBC,
      isDyadicWall_congr_set hG hAC⟩,
    ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have hK : Convex ℝ {y : Fin 2 → ℝ | y 1 = 0} := fun x hx y hy a b _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy, mul_zero, mul_zero, add_zero]
    have hmem := convexHull_min (by
      rintro _ ⟨z, rfl | rfl, rfl⟩ <;>
        simp [tri301VertA_def, tri301VertB_def, dyadicToRealVec_apply]) hK hp
    exact dyadicToReal_injective (by simpa [dyadicToRealVec_apply] using hmem)
  · have hK : Convex ℝ {y : Fin 2 → ℝ | y 0 + 3 * y 1 = 3} :=
      fun x hx y hy a b _ _ hab ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        linear_combination a * hx + b * hy + 3 * hab
    have hmem := convexHull_min (by
      rintro _ ⟨z, rfl | rfl, rfl⟩ <;>
        simp [tri301VertB_def, tri301VertC_def, dyadicToRealVec_apply,
          dyadicToReal_ofNat, -dyadicToReal_apply]) hK hp
    exact dyadicToReal_injective (by
      simpa [dyadicToRealVec_apply, map_add, map_mul, dyadicToReal_ofNat,
        -dyadicToReal_apply] using hmem)
  · have hK : Convex ℝ {y : Fin 2 → ℝ | y 0 = 0} := fun x hx y hy a b _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy, mul_zero, mul_zero, add_zero]
    have hmem := convexHull_min (by
      rintro _ ⟨z, rfl | rfl, rfl⟩ <;>
        simp [tri301VertA_def, tri301VertC_def, dyadicToRealVec_apply]) hK hp
    exact dyadicToReal_injective (by simpa [dyadicToRealVec_apply] using hmem)

/-- **Section 2.3 Example (`main.tex:357–359`)**: the vertices $A, B, C$ form $0$-dimensional walls
of $T_d$ and $T_a$; the three edges $[A, B], [B, C], [A, C]$ are proper nontrivial walls of
$T_d$; and their intersections with $T_a$ are proper nontrivial walls of $T_a$. -/
theorem tri301_walls_td_and_ta :
    let Td := isDyadicPolytope_tri301Polytope.1.toDyadicGroupoid
    let W_AB := dyadicConvHull ({tri301VertA, tri301VertB} : Set (Fin 2 → DyadicRat))
    let W_BC := dyadicConvHull ({tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat))
    let W_AC := dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat))
    (IsDyadicWall Td {tri301VertA} ∧ IsDyadicWall Td {tri301VertB} ∧
      IsDyadicWall Td {tri301VertC}) ∧
    (IsDyadicWall tri301Algebraic {tri301VertA} ∧
      IsDyadicWall tri301Algebraic {tri301VertB} ∧
      IsDyadicWall tri301Algebraic {tri301VertC}) ∧
    (IsDyadicWall Td W_AB ∧ W_AB.Nonempty ∧ W_AB ≠ tri301Polytope) ∧
    (IsDyadicWall Td W_BC ∧ W_BC.Nonempty ∧ W_BC ≠ tri301Polytope) ∧
    (IsDyadicWall Td W_AC ∧ W_AC.Nonempty ∧ W_AC ≠ tri301Polytope) ∧
    (IsDyadicWall tri301Algebraic (W_AB ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))) ∧
      (W_AB ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))).Nonempty ∧
      W_AB ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat)) ≠
        (tri301Algebraic : Set (Fin 2 → DyadicRat))) ∧
    (IsDyadicWall tri301Algebraic (W_BC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))) ∧
      (W_BC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))).Nonempty ∧
      W_BC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat)) ≠
        (tri301Algebraic : Set (Fin 2 → DyadicRat))) ∧
    (IsDyadicWall tri301Algebraic (W_AC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))) ∧
      (W_AC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))).Nonempty ∧
      W_AC ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat)) ≠
        (tri301Algebraic : Set (Fin 2 → DyadicRat))) := by
  intro Td W_AB W_BC W_AC
  obtain ⟨⟨hW_AB, hW_BC, hW_AC⟩, ⟨hcAB, hcBC, hcAC⟩⟩ := tri301_edge_walls_and_coords
  have mkV : ∀ (v : Fin 2 → DyadicRat) (S₁ S₂ : Set (Fin 2 → DyadicRat)),
      v ∈ S₁ → v ∈ S₂ → (∀ p ∈ dyadicConvHull S₁, p ∈ dyadicConvHull S₂ → p = v) →
      dyadicConvHull S₁ ∩ dyadicConvHull S₂ = {v} := fun v S₁ S₂ h₁ h₂ hq ↦ by
    ext p; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨p₁, p₂⟩ ↦ hq p p₁ p₂, fun hp ↦ hp ▸
      ⟨dyadicClosure_subset_dyadicConvHull _ (subset_dyadicClosure _ h₁),
       dyadicClosure_subset_dyadicConvHull _ (subset_dyadicClosure _ h₂)⟩⟩
  have hI_A : W_AB ∩ W_AC = {tri301VertA} :=
    mkV tri301VertA _ _ (by simp) (by simp) fun p h₁ h₂ ↦ by
    ext i; fin_cases i <;> simp [hcAC p h₂, hcAB p h₁, tri301VertA_def]
  have hI_B : W_AB ∩ W_BC = {tri301VertB} :=
    mkV tri301VertB _ _ (by simp) (by simp) fun p h₁ h₂ ↦ by
    have hp0 : p 0 = 3 := by linear_combination hcBC p h₂ - 3 * hcAB p h₁
    ext i; fin_cases i <;> simp [hp0, hcAB p h₁, tri301VertB_def]
  have hI_C : W_BC ∩ W_AC = {tri301VertC} :=
    mkV tri301VertC _ _ (by simp) (by simp) fun p h₁ h₂ ↦ by
    have hp1 : p 1 = 1 := dyadicToReal_injective (by
      have h := congrArg dyadicToReal (hcBC p h₁)
      rw [hcAC p h₂, zero_add, map_mul, dyadicToReal_ofNat] at h; rw [map_one]; linarith)
    ext i; fin_cases i <;> simp [hcAC p h₂, hp1, tri301VertC_def]
  have hW_A : IsDyadicWall Td {tri301VertA} := hI_A ▸ isDyadicWall_inter hW_AB hW_AC
  have hW_B : IsDyadicWall Td {tri301VertB} := hI_B ▸ isDyadicWall_inter hW_AB hW_BC
  have hW_C : IsDyadicWall Td {tri301VertC} := hI_C ▸ isDyadicWall_inter hW_BC hW_AC
  have heq_conv : dyadicConvHull (tri301Algebraic : Set (Fin 2 → DyadicRat)) = tri301Polytope := by
    rw [tri301Algebraic_def, dyadicConvHull_dyadicClosure, ← tri301Polytope_def]
  have hE_tri : IsDyadicPolytope (dyadicConvHull (tri301Algebraic : Set (Fin 2 → DyadicRat))) :=
    heq_conv ▸ isDyadicPolytope_tri301Polytope.1
  have hTa_inter : ∀ {W : Set (Fin 2 → DyadicRat)}, IsDyadicWall Td W →
      IsDyadicWall tri301Algebraic (W ∩ (tri301Algebraic : Set (Fin 2 → DyadicRat))) := fun hW ↦ by
    refine (isDyadicWall_iff_inter_wall_of_polytopal_convHull tri301Algebraic hE_tri _).mpr
      ⟨_, ?_, Set.inter_comm _ _⟩
    rw [isDyadicWall_def] at hW ⊢; simpa only [heq_conv] using hW
  have hV_Ta : ∀ v ∈ ({tri301VertA, tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)),
      v ∈ (tri301Algebraic : Set (Fin 2 → DyadicRat)) := fun v hv ↦ by
    rw [tri301Algebraic_def]; exact subset_dyadicClosure _ hv
  have hV_Td : ∀ v ∈ ({tri301VertA, tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)),
      v ∈ tri301Polytope := fun v hv ↦ by
    rw [tri301Polytope_def]; exact dyadicClosure_subset_dyadicConvHull _ (subset_dyadicClosure _ hv)
  have hA_Ta := hV_Ta tri301VertA (by simp); have hB_Ta := hV_Ta tri301VertB (by simp)
  have hC_Ta := hV_Ta tri301VertC (by simp)
  have hA_Td := hV_Td tri301VertA (by simp); have hB_Td := hV_Td tri301VertB (by simp)
  have hC_Td := hV_Td tri301VertC (by simp)
  have hC_not_AB : tri301VertC ∉ W_AB := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) (hcAB tri301VertC h)
    norm_num [tri301VertC_def] at hq
  have hA_not_BC : tri301VertA ∉ W_BC := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) (hcBC tri301VertA h)
    norm_num [tri301VertA_def, dyadic_three_rat] at hq
  have hB_not_AC : tri301VertB ∉ W_AC := fun h ↦ by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) (hcAC tri301VertB h)
    norm_num [tri301VertB_def, dyadic_three_rat] at hq
  have memEdge : ∀ {u v : Fin 2 → DyadicRat},
      u ∈ dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat)) := fun {_ _} ↦
    dyadicClosure_subset_dyadicConvHull _ (subset_dyadicClosure _ (by simp))
  refine ⟨⟨hW_A, hW_B, hW_C⟩,
    ⟨Set.singleton_inter_of_mem hA_Ta ▸ hTa_inter hW_A,
      Set.singleton_inter_of_mem hB_Ta ▸ hTa_inter hW_B,
      Set.singleton_inter_of_mem hC_Ta ▸ hTa_inter hW_C⟩,
    ⟨hW_AB, ⟨tri301VertA, memEdge⟩, fun h ↦ hC_not_AB (h.symm ▸ hC_Td)⟩,
    ⟨hW_BC, ⟨tri301VertB, memEdge⟩, fun h ↦ hA_not_BC (h.symm ▸ hA_Td)⟩,
    ⟨hW_AC, ⟨tri301VertA, memEdge⟩, fun h ↦ hB_not_AC (h.symm ▸ hB_Td)⟩,
    ⟨hTa_inter hW_AB, ⟨tri301VertA, memEdge, hA_Ta⟩, fun h ↦ hC_not_AB (h.symm ▸ hC_Ta).1⟩,
    ⟨hTa_inter hW_BC, ⟨tri301VertB, memEdge, hB_Ta⟩, fun h ↦ hA_not_BC (h.symm ▸ hA_Ta).1⟩,
    ⟨hTa_inter hW_AC, ⟨tri301VertA, memEdge, hA_Ta⟩, fun h ↦ hB_not_AC (h.symm ▸ hB_Ta).1⟩⟩

/-! ### Real and dyadic quasipolytopes (Section 4) -/

/-- A subset $A \subseteq \mathbb{R}^n$ is a **real quasipolytope** if it is convex and its
Euclidean closure is a real polytope (`main.tex:666–668`). -/
@[expose] def IsRealQuasipolytope {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ A ∧ ∃ P : Set (Fin n → ℝ), Convex.IsPolytope P ∧ closure A = P

theorem isRealQuasipolytope_def {n : ℕ} (A : Set (Fin n → ℝ)) :
    IsRealQuasipolytope A =
      (Convex ℝ A ∧ ∃ P : Set (Fin n → ℝ), Convex.IsPolytope P ∧ closure A = P) := rfl

theorem isRealQuasipolytope_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsRealQuasipolytope A ↔
      Convex ℝ A ∧ ∃ P : Set (Fin n → ℝ), Convex.IsPolytope P ∧ closure A = P := Iff.rfl

/-- A subset $S \subseteq \mathbb{D}^n$ is a **dyadic quasipolytope** if it is closed under
`dyadicMid` (forms a `DyadicGroupoid`) and the preimage of the Euclidean closure of
`dyadicToRealVec n '' S` is a dyadic polytope (`main.tex:666–668`). -/
@[expose] def IsDyadicQuasipolytope {n : ℕ} (S : Set (Fin n → DyadicRat)) : Prop :=
  ∃ G : DyadicGroupoid (Fin n → DyadicRat), (G : Set _) = S ∧
    IsDyadicPolytope ((dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' S))

theorem isDyadicQuasipolytope_def {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    IsDyadicQuasipolytope S =
      (∃ G : DyadicGroupoid (Fin n → DyadicRat), (G : Set _) = S ∧
        IsDyadicPolytope ((dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' S))) := rfl

theorem isDyadicQuasipolytope_iff {n : ℕ} {S : Set (Fin n → DyadicRat)} :
    IsDyadicQuasipolytope S ↔
      ∃ G : DyadicGroupoid (Fin n → DyadicRat), (G : Set _) = S ∧
        IsDyadicPolytope ((dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' S)) := Iff.rfl

/-- Every dyadic semipolytope is a dyadic quasipolytope (`main.tex:667`). -/
theorem IsDyadicSemipolytope.isDyadicQuasipolytope {n : ℕ}
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S) :
    IsDyadicQuasipolytope S := by
  refine ⟨hS.toDyadicGroupoid, rfl, ?_⟩
  rw [hS.closure_image_eq_realConvHull]; exact hS.isDyadicPolytope_convHull

/-- The Euclidean closure of the image of `dyadicInterior P` for any dyadic polytope $P$
equals `realConvHull P`. -/
theorem closure_image_dyadicInterior_eq_realConvHull {n : ℕ}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) :
    closure (dyadicToRealVec n '' dyadicInterior P) = realConvHull P := by
  refine Set.Subset.antisymm (closure_minimal
    ((Set.image_mono (dyadicInterior_subset_of_isGeometric hP.2.1)).trans
      (subset_convexHull ℝ _)) hP.isPolytope_realConvHull.isCompact.isClosed) fun y hy ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨p₁, hp₁⟩ := hP.1
  have hrc_ne : (realConvHull P).Nonempty :=
    ⟨dyadicToRealVec n p₁, subset_convexHull ℝ _ ⟨p₁, hp₁, rfl⟩⟩
  obtain ⟨p₀, hp₀int⟩ := hrc_ne.intrinsicInterior (convex_convexHull ℝ _)
  let d₀ := dist p₀ y; let t := min (1 / 2) (ε / (4 * (d₀ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z : Fin n → ℝ := (1 - t) • y + t • p₀
  have hz_int : z ∈ intrinsicInterior ℝ (realConvHull P) :=
    Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ _) hp₀int (subset_intrinsicClosure hy)
      ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt1, by ring, by simp [z, add_comm]⟩
  have hzy : dist z y < ε / 2 := by
    have hzy_eq : z - y = t • (p₀ - y) := by
      ext i; simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hzy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have ht_le : t ≤ ε / (4 * (d₀ + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < d₀ + 1 := by positivity
    calc t * ‖p₀ - y‖ ≤ (ε / (4 * (d₀ + 1))) * d₀ := by gcongr; exact (dist_eq_norm p₀ y).le
      _ ≤ (ε / (4 * (d₀ + 1))) * (d₀ + 1) := by gcongr; linarith
      _ = ε / 4 := by field_simp [hpos.ne']
      _ < ε / 2 := by linarith
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hz_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hz_int.2
  obtain ⟨q, hqP, hqz⟩ := exists_mem_dyadicGroupoid_near_convexHull (W := hP.toDyadicGroupoid)
    (intrinsicInterior_subset (TauCeti.mem_intrinsicInterior_iff_eventually.mpr hz_int))
    (lt_min (half_pos hε) (half_pos hr_pos))
  have hq_int : q ∈ dyadicInterior P := by
    rw [mem_dyadicInterior_iff, TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan DyadicRat P hqP,
      subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨q, hqP, rfl⟩),
      Metric.mem_nhds_iff.mpr ⟨r / 2, half_pos hr_pos, fun w hw hw_aff ↦ ?_⟩⟩
    exact hr_ball (Metric.mem_ball.mpr ((dist_triangle w (dyadicToRealVec n q) z).trans_lt
      (by linarith [Metric.mem_ball.mp hw, lt_of_lt_of_le hqz (min_le_right _ _)]))) hw_aff
  have hq_dist : dist (dyadicToRealVec n q) z < ε / 2 := lt_of_lt_of_le hqz (min_le_left _ _)
  have htri : dist y (dyadicToRealVec n q) ≤ dist y z + dist z (dyadicToRealVec n q) :=
    dist_triangle _ _ _
  rw [dist_comm y z, dist_comm z (dyadicToRealVec n q)] at htri
  exact ⟨dyadicToRealVec n q, ⟨q, hq_int, rfl⟩, by linarith⟩

/-- For any dyadic polytope $P \subseteq \mathbb{D}^n$ with $0 < \dim(P)$, `dyadicInterior P`
is a `DyadicGroupoid` and a dyadic quasipolytope whose inverse closure equals $P$, yet is not
a dyadic semipolytope because it contains no extreme point of $\mathrm{conv}_{\mathbb{R}}(P)$
(`main.tex:667–668`). -/
theorem dyadicInterior_isDyadicQuasipolytope_not_semipolytope {n : ℕ}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) (hdim : 0 < dyadicDim P) :
    (∀ a b, a ∈ dyadicInterior P → b ∈ dyadicInterior P →
      dyadicMid a b ∈ dyadicInterior P) ∧
    (dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' dyadicInterior P) = P ∧
    IsDyadicQuasipolytope (dyadicInterior P) ∧
    ¬ IsDyadicSemipolytope (dyadicInterior P) := by
  have hmid : ∀ a b, a ∈ dyadicInterior P → b ∈ dyadicInterior P →
      dyadicMid a b ∈ dyadicInterior P := fun a b ha hb ↦ by
    rw [mem_dyadicInterior_iff] at ha hb ⊢
    refine ⟨?_, ?_⟩
    · rw [dyadicMid_eq_affineCombo]
      have hline : (1 - dyadicHalf) • a + dyadicHalf • b = AffineMap.lineMap a b dyadicHalf := by
        rw [AffineMap.lineMap_apply_module]
      exact hline ▸ AffineMap.lineMap_mem dyadicHalf ha.1 hb.1
    · let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
      rw [dyadicToRealVec_map_dyadicMid]
      exact
        Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          (convex_convexHull ℝ _) ha.2 (subset_intrinsicClosure (intrinsicInterior_subset hb.2))
          (midpoint_mem_openSegment _ _)
  have hpre : (dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' dyadicInterior P) = P := by
    rw [closure_image_dyadicInterior_eq_realConvHull hP]; exact hP.2.1.symm
  let G : DyadicGroupoid (Fin n → DyadicRat) := ⟨dyadicInterior P, hmid _ _⟩
  have hqpol : IsDyadicQuasipolytope (dyadicInterior P) := ⟨G, rfl, by
    change IsDyadicPolytope
      ((dyadicToRealVec n) ⁻¹' closure (dyadicToRealVec n '' dyadicInterior P))
    rwa [hpre]⟩
  have hnot_semi : ¬ IsDyadicSemipolytope (dyadicInterior P) := fun hsemi ↦ by
    have hrc_eq : realConvHull (dyadicInterior P) = realConvHull P := by
      rw [← hsemi.closure_image_eq_realConvHull, closure_image_dyadicInterior_eq_realConvHull hP]
    have hext_ne : ((realConvHull P).extremePoints ℝ).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have hrc : realConvHull P = ∅ :=
        hP.isPolytope_realConvHull.convexHull_extremePoints.trans (by rw [hem, convexHull_empty])
      obtain ⟨p₀, hp₀⟩ := hP.1
      exact (hrc ▸ subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩ : dyadicToRealVec n p₀ ∈ (∅ : Set _))
    obtain ⟨y, hy_ext⟩ := hext_ne
    obtain ⟨v, hv_int, rfl⟩ := hsemi.extremePoints_subset (hrc_eq ▸ hy_ext)
    have hne_bot : (affineSpan ℝ (realConvHull P)).direction ≠ ⊥ := fun hbot ↦ by
      have h0 : dyadicDim P = 0 := by
        rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← realConvHull_def,
          hbot, finrank_bot]
      omega
    obtain ⟨w, hw_dir, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
      (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior
        (mem_dyadicInterior_iff.mp hv_int).2 hw_dir)
    have hmem_p : dyadicToRealVec n v + (δ / 2) • w ∈ realConvHull P := hδball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith)
    have hmem_m : dyadicToRealVec n v + (-(δ / 2)) • w ∈ realConvHull P := hδball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδpos)]
      linarith)
    have hseg : dyadicToRealVec n v ∈ openSegment ℝ (dyadicToRealVec n v + (δ / 2) • w)
        (dyadicToRealVec n v + (-(δ / 2)) • w) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have heq := (mem_extremePoints.mp hy_ext).2 _ hmem_p _ hmem_m hseg
    have hzw : (δ / 2) • w = 0 := by
      simpa using congrArg (· - dyadicToRealVec n v) heq.1
    exact hw_ne ((smul_eq_zero.mp hzw).resolve_left (half_pos hδpos).ne')
  exact ⟨hmid, hpre, hqpol, hnot_semi⟩

/-- Non-vacuity witness for `IsDyadicQuasipolytope`: the relative interior of
`stdDyadicSimplex 2` is a dyadic quasipolytope that is not a semipolytope. -/
theorem nonvacuity_isDyadicQuasipolytope :
    IsDyadicQuasipolytope (dyadicInterior (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat))) ∧
    ¬ IsDyadicSemipolytope (dyadicInterior (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat))) := by
  have hdim : 0 < dyadicDim (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) := by
    rw [nonvacuity_isFinitelyGenerated_iff_equiv_semipolytope.2.1]; norm_num
  have h := dyadicInterior_isDyadicQuasipolytope_not_semipolytope
    (isDyadicPolytope_stdDyadicSimplex 2) hdim
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Non-vacuity witness for `IsRealQuasipolytope`: the intrinsic interior of
`realConvHull (stdDyadicSimplex 2)` is a real quasipolytope. -/
theorem nonvacuity_isRealQuasipolytope :
    IsRealQuasipolytope
      (intrinsicInterior ℝ (realConvHull (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)))) := by
  let C : Set (Fin 2 → ℝ) := realConvHull (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat))
  have hPoly : Convex.IsPolytope C := (isDyadicPolytope_stdDyadicSimplex 2).isPolytope_realConvHull
  have hconv : Convex ℝ (intrinsicInterior ℝ C) := fun x hx y hy a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hx
      · exact
          Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            (convex_convexHull ℝ _) hx (subset_intrinsicClosure (intrinsicInterior_subset hy))
            ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
  have hclos : closure (intrinsicInterior ℝ C) = C := by
    refine Set.Subset.antisymm
      (closure_minimal intrinsicInterior_subset hPoly.isCompact.isClosed) ?_
    have hsub : dyadicToRealVec 2 ''
        dyadicInterior (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) ⊆ intrinsicInterior ℝ C :=
      fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ (mem_dyadicInterior_iff.mp hx).2
    have hcl := closure_image_dyadicInterior_eq_realConvHull (isDyadicPolytope_stdDyadicSimplex 2)
    calc C = closure (dyadicToRealVec 2 ''
          dyadicInterior (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat))) := hcl.symm
      _ ⊆ closure (intrinsicInterior ℝ C) := closure_mono hsub
  exact ⟨hconv, C, hPoly, hclos⟩

/-! ### Explicit `Ex:qpol` and Example 4.6 supplements (`main.tex:676, 737`) -/

/-- Combined properties of `exQPolBottomWall` together with its explicit 3-generator closure
`dyadicClosure {exQPolA₀, exQPolA₂, exQPolD}` (`Ex:qpol`, `main.tex:676`). -/
theorem exQPolBottomWall_properties_with_closure :
    (IsDyadicWall exQPolSGroupoid exQPolBottomWall ∧ ¬ IsDyadicPolytope exQPolBottomWall ∧
      ¬ IsDyadicPolytopeIn exQPolXAxis exQPolBottomWall ∧
      ¬ IsDyadicPolytopeIn (dyadicAffineHull {exQPolA₀, exQPolA₂}) exQPolBottomWall ∧
      (dyadicAffineHull exQPolBottomWall : Set (Fin 2 → DyadicRat)) =
        {p : Fin 2 → DyadicRat | p 1 = 0 ∧ ∃ d : DyadicRat, p 0 = 3 * d} ∧
      IsDyadicPolytopeIn (dyadicAffineHull exQPolBottomWall) exQPolBottomWall) ∧
    (dyadicClosure {exQPolA₀, exQPolA₂, exQPolD} : Set (Fin 2 → DyadicRat)) =
      exQPolBottomWall :=
  ⟨exQPolBottomWall_properties, exQPol_bottom_closure_eq⟩

/-- The image $\kappa(T)$ of $T = \mathrm{conv}_{\mathbb{D}}\{A_0, A_1, A_2\}$ under `exKappa` is
closed under `dyadicMid` (Example 4.6, `main.tex:737`). -/
theorem exKappa_triangle_mid_closed :
    let T := dyadicConvHull {exQPolA₀, exQPolA₁, exQPolA₂}
    ∀ a ∈ exKappa '' T, ∀ b ∈ exKappa '' T, dyadicMid a b ∈ exKappa '' T := by
  intro T a ha b hb
  dsimp only [T] at ha hb ⊢
  rw [← coe_exKappaTriGroupoid] at ha hb ⊢
  exact exKappaTriGroupoid.mid_mem ha hb

end Papers.arxiv_2403_17028
