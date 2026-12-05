module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2411_06114.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Hyperplane Distance Depth: Geometric Properties

Formal proofs of the core positive geometric properties of Hyperplane Distance Depth from
Section 3.2 of *Hyperplane Distance Depth* (Amirhossein Mashghdoust and Stephane Durocher,
`arXiv:2411.06114`).

## Main results

- `hddMedian_iff_univariateMedian_1D`: Theorem `\label{1D}` (`main.tex:130-135`), coincidence of
  HDD medians with usual univariate medians in `ℝ^1`.
- `convexOn_hdd`: Theorem `\label{convexity}` (`main.tex:138-143`), convexity of `D_P(q)`.
- `isHddMedian_of_centralSymmetry`: Theorem `\label{simmetry}` (`main.tex:194-199`), a center of
  point symmetry is always an HDD median.
- `tendsto_hdd_cocompact_atTop`: Theorem `\label{vanishing}` (`main.tex:201-208`), coercivity
  `D_P(q) → +∞` as `‖q‖ → ∞`.
- `exists_isHddMedian`: existence of a global HDD median under `HyperplanesSpanning P`.
- `hdd_image_of_similarity` and `isHddMedian_iff_of_similarity`: Theorem `\label{similarity}`
  (`main.tex:280-288`), equivariance of HDD and HDD medians under similarity transformations.
-/

public section

namespace Papers.arxiv_2411_06114

/-- Predicate asserting that the directions of all hyperplanes in `H_P` intersect trivially
(equivalently, their unit normals span `ℝ^d`). This holds whenever `P` affinely spans `ℝ^d`
(in particular for any general-position set with `d + 1 ≤ P.card`) or when `d = 1` and `P` is
nonempty. -/
public def HyperplanesSpanning {d : ℕ} (P : Finset (Point d)) : Prop :=
  ⨅ H ∈ hyperplanesOf P, H.direction = ⊥

/-- Characterization of `HyperplanesSpanning P`. -/
public theorem hyperplanesSpanning_iff {d : ℕ} {P : Finset (Point d)} :
    HyperplanesSpanning P ↔ ⨅ H ∈ hyperplanesOf P, H.direction = ⊥ := by
  rfl

/-! ### Helper Lemmas on Affine Spaces and Distances -/

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun x => ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x => ∑ b ∈ s, f b x :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (Continuous.add hfa hfs).congr fun x => by
      change f a x + ∑ b ∈ s, f b x = ∑ b ∈ insert a s, f b x
      exact (Finset.sum_insert (f := fun b => f b x) ha).symm

private lemma infDist_affineSubspace_convexOn {d : ℕ} (hd : 1 ≤ d)
    {H : AffineSubspace ℝ (Point d)} (hne : (H : Set (Point d)).Nonempty)
    (hdim : Module.finrank ℝ H.direction = d - 1) :
    ConvexOn ℝ Set.univ (fun q : Point d => Metric.infDist q (H : Set (Point d))) := by
  obtain ⟨rep, rfl⟩ := exists_hyperplaneRep_of_finrank hd H hne hdim
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [HyperplaneRep.infDist_eq_abs_signedDist, HyperplaneRep.signedDist_eq, smul_eq_mul]
  have hlin : inner ℝ rep.normal (a • x + b • y) - rep.offset =
      a * (inner ℝ rep.normal x - rep.offset) + b * (inner ℝ rep.normal y - rep.offset) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      a * inner ℝ rep.normal x + b * inner ℝ rep.normal y - rep.offset
          = a * inner ℝ rep.normal x + b * inner ℝ rep.normal y - (a + b) * rep.offset := by
            rw [hab, one_mul]
      _ = a * (inner ℝ rep.normal x - rep.offset) + b * (inner ℝ rep.normal y - rep.offset) := by
            ring
  rw [hlin]
  calc
    |a * (inner ℝ rep.normal x - rep.offset) + b * (inner ℝ rep.normal y - rep.offset)|
        ≤ |a * (inner ℝ rep.normal x - rep.offset)| +
            |b * (inner ℝ rep.normal y - rep.offset)| := abs_add_le _ _
    _ = a * |inner ℝ rep.normal x - rep.offset| + b * |inner ℝ rep.normal y - rep.offset| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma hyperplanesOf_image_affineEquiv {d : ℕ} (P : Finset (Point d))
    (e : Point d ≃ᵃ[ℝ] Point d) :
    (by classical exact hyperplanesOf (P.image e)) =
      (by classical exact (hyperplanesOf P).image (fun H => H.map e.toAffineMap)) := by
  classical
  ext H
  simp only [mem_hyperplanesOf_iff, Finset.mem_image]
  constructor
  · rintro ⟨T, hTsub, hTcard, hTind, rfl⟩
    let S : Finset (Point d) := T.image e.symm
    have hSsub : S ⊆ P := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hyT, rfl⟩ := hx
      have hyP := hTsub hyT
      rw [Finset.mem_image] at hyP
      obtain ⟨z, hzP, hze⟩ := hyP
      have : e.symm y = z := by rw [← hze, AffineEquiv.symm_apply_apply]
      rwa [this]
    have hScard : S.card = d := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hTcard]
    have hSim : S.image e = T := by
      ext y
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hzT, rfl⟩, rfl⟩
        simpa only [AffineEquiv.apply_symm_apply] using hzT
      · intro hyT
        exact ⟨e.symm y, ⟨y, hyT, rfl⟩, e.apply_symm_apply y⟩
    have hSind : AffineIndependent ℝ (Subtype.val : S → Point d) := by
      let hequiv : S ≃ T :=
        { toFun := fun x => ⟨e x.1, by rw [← hSim]; exact Finset.mem_image_of_mem _ x.2⟩
          invFun := fun y => ⟨e.symm y.1, Finset.mem_image_of_mem _ y.2⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      have hcomp : (Subtype.val : S → Point d) =
          e.symm.toAffineMap ∘ (Subtype.val : T → Point d) ∘ hequiv := by
        funext x
        simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap, hequiv,
          Equiv.coe_fn_mk, AffineEquiv.symm_apply_apply]
      rw [hcomp]
      exact (hTind.comp_embedding hequiv.toEmbedding).map' e.symm.toAffineMap e.symm.injective
    refine ⟨affineSpan ℝ (S : Set (Point d)), ⟨S, hSsub, hScard, hSind, rfl⟩, ?_⟩
    rw [AffineSubspace.map_span]
    congr 1
    rw [← hSim, Finset.coe_image]
    ext z
    simp [S]
  · rintro ⟨H₀, ⟨S, hSsub, hScard, hSind, rfl⟩, rfl⟩
    let T : Finset (Point d) := S.image e
    have hTsub : T ⊆ P.image e := Finset.image_subset_image hSsub
    have hTcard : T.card = d := by
      rw [Finset.card_image_of_injective _ e.injective, hScard]
    have hTind : AffineIndependent ℝ (Subtype.val : T → Point d) := by
      let hequiv : T ≃ S :=
        { toFun := fun y => ⟨e.symm y.1, by
            obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp y.2
            simpa [← hxe] using hxS⟩
          invFun := fun x => ⟨e x.1, Finset.mem_image_of_mem _ x.2⟩
          left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }
      have hcomp : (Subtype.val : T → Point d) =
          e.toAffineMap ∘ (Subtype.val : S → Point d) ∘ hequiv := by
        funext y
        simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap, hequiv,
          Equiv.coe_fn_mk, AffineEquiv.apply_symm_apply]
      rw [hcomp]
      exact (hSind.comp_embedding hequiv.toEmbedding).map' e.toAffineMap e.injective
    refine ⟨T, hTsub, hTcard, hTind, ?_⟩
    rw [AffineSubspace.map_span]
    congr 1
    simp only [T, Finset.coe_image]
    rfl

private lemma affineSubspace_map_injective {d : ℕ} (e : Point d ≃ᵃ[ℝ] Point d) :
    Function.Injective (fun H : AffineSubspace ℝ (Point d) => H.map e.toAffineMap) := by
  intro H₁ H₂ hEq
  dsimp only at hEq
  have h1 : (H₁.map e.toAffineMap).map e.symm.toAffineMap = H₁ := by
    rw [AffineSubspace.map_map]
    ext x
    simp
  have h2 : (H₂.map e.toAffineMap).map e.symm.toAffineMap = H₂ := by
    rw [AffineSubspace.map_map]
    ext x
    simp
  rw [← h1, ← h2, hEq]

private lemma infDist_image_scale {d : ℕ} (f : Similarity d) (q : Point d) (S : Set (Point d)) :
    Metric.infDist (f.toAffineEquiv q) (f.toAffineEquiv '' S) =
      f.scale * Metric.infDist q S := by
  by_cases hne : S.Nonempty
  · have hne' : (f.toAffineEquiv '' S).Nonempty := hne.image _
    apply le_antisymm
    · rw [← div_le_iff₀' f.scale_pos, Metric.le_infDist hne]
      intro y hy
      rw [div_le_iff₀' f.scale_pos, ← f.dist_map q y]
      exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)
    · rw [Metric.le_infDist hne']
      rintro _ ⟨y, hy, rfl⟩
      rw [f.dist_map q y]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) f.scale_pos.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Metric.infDist_empty,
      Metric.infDist_empty, mul_zero]

/-! ### Theorem 1 (`\label{1D}`, `main.tex:130-135`): Univariate Coincidence -/

/-- In `ℝ^1`, `hdd P q = ∑ p ∈ P, |q 0 - p 0|`. -/
public theorem hdd_1D_eq_sum_abs (P : Finset (Point 1)) (q : Point 1) :
    hdd P q = ∑ p ∈ P, |q 0 - p 0| := by
  classical
  have hgp : InGeneralPosition P := by
    rw [inGeneralPosition_iff]
    intro S _ hScard
    by_cases h0 : S.card ≤ 1
    · have : Subsingleton S := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]
        exact h0
      exact affineIndependent_of_subsingleton ℝ _
    · have h2 : S.card = 2 := by omega
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      have hpair : AffineIndepOn ℝ id ({a, b} : Set (Point 1)) := affineIndepOn_pair ℝ a b
      rw [← Finset.coe_singleton, ← Finset.coe_insert] at hpair
      exact hpair
  rw [hdd_eq_sum_powersetCard_of_generalPosition hgp]
  have hbij : P.powersetCard 1 = P.image (fun p : Point 1 => ({p} : Finset (Point 1))) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨hsub, ⟨p, rfl⟩⟩
      exact ⟨p, hsub (Finset.mem_singleton_self p), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr hp, p, rfl⟩
  rw [hbij, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hspan : (affineSpan ℝ (({p} : Finset (Point 1)) : Set (Point 1)) : Set (Point 1)) =
      {p} := by
    ext x
    simp only [Finset.coe_singleton, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hle : affineSpan ℝ ({p} : Set (Point 1)) ≤ AffineSubspace.mk' p ⊥ :=
        affineSpan_le.mpr (Set.singleton_subset_iff.mpr (AffineSubspace.self_mem_mk' p ⊥))
      have hx' : x ∈ AffineSubspace.mk' p ⊥ := hle hx
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hx'
      exact hx'
    · intro hxp
      rw [hxp]
      exact subset_affineSpan ℝ _ (Set.mem_singleton p)
  rw [hspan, Metric.infDist_singleton, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_filter]
    intro _ _ hp hnp
    exact hnp hp
  rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]

/-- **Theorem `\label{1D}`** (`main.tex:130-135`): In `ℝ^1`, `q` is an HDD median relative to `P`
if and only if `q` is a univariate median of `P`. -/
public theorem hddMedian_iff_univariateMedian_1D (P : Finset (Point 1)) (q : Point 1) :
    IsHddMedian P q ↔ IsUnivariateMedian P q := by
  classical
  rw [isHddMedian_iff, isUnivariateMedian_iff]
  constructor
  · intro hmed
    constructor
    · by_contra hlt
      push Not at hlt
      set L := P.filter fun p => p 0 < q 0
      have hLne : L.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : L.card = 0 := by rw [hempty, Finset.card_empty]
        omega
      let m : ℝ := (L.image fun p : Point 1 => (p 0 : ℝ)).max' (hLne.image _)
      have hm_lt : m < q 0 := by
        obtain ⟨p₀, hp₀L, hp₀m⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (L.image fun p : Point 1 => (p 0 : ℝ))
            (hLne.image _))
        have hm_eq : p₀ 0 = m := hp₀m
        rw [← hm_eq]
        exact (Finset.mem_filter.mp hp₀L).2
      let δ : ℝ := (q 0 - m) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let x : Point 1 := WithLp.toLp 2 (fun _ : Fin 1 => q 0 - δ)
      have hx0 : x 0 = q 0 - δ := rfl
      have hdiff : hdd P x - hdd P q =
          δ * (((P.filter fun p => ¬ p 0 < q 0).card : ℝ) - (L.card : ℝ)) := by
        rw [hdd_1D_eq_sum_abs, hdd_1D_eq_sum_abs, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not P (fun p => p 0 < q 0)]
        have hsum1 : ∑ p ∈ L, (|x 0 - p 0| - |q 0 - p 0|) = -(L.card : ℝ) * δ := by
          have hterm : ∀ p ∈ L, |x 0 - p 0| - |q 0 - p 0| = -δ := by
            intro p hp
            have hp_le : (p 0 : ℝ) ≤ m :=
              Finset.le_max' (L.image fun r : Point 1 => (r 0 : ℝ)) (p 0)
                (Finset.mem_image_of_mem _ hp)
            have hp_lt_q : (p 0 : ℝ) < q 0 := (Finset.mem_filter.mp hp).2
            rw [hx0, abs_of_nonneg (by dsimp only [δ]; linarith), abs_of_nonneg (by linarith)]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          ring
        have hsum2 : ∑ p ∈ P.filter (fun p => ¬ p 0 < q 0), (|x 0 - p 0| - |q 0 - p 0|) =
            ((P.filter fun p => ¬ p 0 < q 0).card : ℝ) * δ := by
          have hterm : ∀ p ∈ P.filter (fun p => ¬ p 0 < q 0),
              |x 0 - p 0| - |q 0 - p 0| = δ := by
            intro p hp
            have hq_le : (q 0 : ℝ) ≤ p 0 := not_lt.mp (Finset.mem_filter.mp hp).2
            rw [hx0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        change (∑ p ∈ L, _) + (∑ p ∈ P.filter (fun p => ¬ p 0 < q 0), _) = _
        rw [hsum1, hsum2]
        ring
      have hcard_sum : L.card + (P.filter fun p => ¬ p 0 < q 0).card = P.card :=
        card_filter_add_not P (fun p => p 0 < q 0)
      have hneg : ((P.filter fun p => ¬ p 0 < q 0).card : ℝ) - (L.card : ℝ) < 0 := by
        have hnat : (P.filter fun p => ¬ p 0 < q 0).card < L.card := by omega
        exact sub_neg.mpr (Nat.cast_lt.mpr hnat)
      have hlt_hdd : hdd P x < hdd P q := by
        have : hdd P x - hdd P q < 0 := by
          rw [hdiff]
          exact mul_neg_of_pos_of_neg hδ hneg
        linarith
      linarith [hmed x]
    · by_contra hlt
      push Not at hlt
      set R := P.filter fun p => q 0 < p 0
      have hRne : R.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : R.card = 0 := by rw [hempty, Finset.card_empty]
        omega
      let m : ℝ := (R.image fun p : Point 1 => (p 0 : ℝ)).min' (hRne.image _)
      have hq_lt_m : (q 0 : ℝ) < m := by
        obtain ⟨p₀, hp₀R, hp₀m⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (R.image fun p : Point 1 => (p 0 : ℝ))
            (hRne.image _))
        have hm_eq : p₀ 0 = m := hp₀m
        rw [← hm_eq]
        exact (Finset.mem_filter.mp hp₀R).2
      let δ : ℝ := (m - q 0) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let x : Point 1 := WithLp.toLp 2 (fun _ : Fin 1 => q 0 + δ)
      have hx0 : x 0 = q 0 + δ := rfl
      have hdiff : hdd P x - hdd P q =
          δ * (((P.filter fun p => ¬ q 0 < p 0).card : ℝ) - (R.card : ℝ)) := by
        rw [hdd_1D_eq_sum_abs, hdd_1D_eq_sum_abs, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not P (fun p => q 0 < p 0)]
        have hsum1 : ∑ p ∈ R, (|x 0 - p 0| - |q 0 - p 0|) = -(R.card : ℝ) * δ := by
          have hterm : ∀ p ∈ R, |x 0 - p 0| - |q 0 - p 0| = -δ := by
            intro p hp
            have hm_le : m ≤ p 0 :=
              Finset.min'_le (R.image fun r : Point 1 => (r 0 : ℝ)) (p 0)
                (Finset.mem_image_of_mem _ hp)
            have hq_lt_p : (q 0 : ℝ) < p 0 := (Finset.mem_filter.mp hp).2
            rw [hx0, abs_of_nonpos (by dsimp only [δ]; linarith), abs_of_nonpos (by linarith)]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          ring
        have hsum2 : ∑ p ∈ P.filter (fun p => ¬ q 0 < p 0), (|x 0 - p 0| - |q 0 - p 0|) =
            ((P.filter fun p => ¬ q 0 < p 0).card : ℝ) * δ := by
          have hterm : ∀ p ∈ P.filter (fun p => ¬ q 0 < p 0),
              |x 0 - p 0| - |q 0 - p 0| = δ := by
            intro p hp
            have hp_le : (p 0 : ℝ) ≤ q 0 := not_lt.mp (Finset.mem_filter.mp hp).2
            rw [hx0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        change (∑ p ∈ R, _) + (∑ p ∈ P.filter (fun p => ¬ q 0 < p 0), _) = _
        rw [hsum1, hsum2]
        ring
      have hcard_sum : R.card + (P.filter fun p => ¬ q 0 < p 0).card = P.card :=
        card_filter_add_not P (fun p => q 0 < p 0)
      have hneg : ((P.filter fun p => ¬ q 0 < p 0).card : ℝ) - (R.card : ℝ) < 0 := by
        have hnat : (P.filter fun p => ¬ q 0 < p 0).card < R.card := by omega
        exact sub_neg.mpr (Nat.cast_lt.mpr hnat)
      have hlt_hdd : hdd P x < hdd P q := by
        have : hdd P x - hdd P q < 0 := by
          rw [hdiff]
          exact mul_neg_of_pos_of_neg hδ hneg
        linarith
      linarith [hmed x]
  · rintro ⟨hL, hR⟩ x
    rw [hdd_1D_eq_sum_abs, hdd_1D_eq_sum_abs]
    have hsub_nonneg : 0 ≤ ∑ p ∈ P, (|x 0 - p 0| - |q 0 - p 0|) := by
      rcases le_total (q 0) (x 0) with hqx | hxq
      · let δ : ℝ := x 0 - q 0
        have hδ : 0 ≤ δ := sub_nonneg.mpr hqx
        rw [← Finset.sum_filter_add_sum_filter_not P (fun p => q 0 < p 0)]
        have h1 : ∑ p ∈ P.filter (fun p => q 0 < p 0), (-δ) ≤
            ∑ p ∈ P.filter (fun p => q 0 < p 0), (|x 0 - p 0| - |q 0 - p 0|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have htri : |q 0 - p 0| ≤ |x 0 - p 0| + |x 0 - q 0| := by
            have := abs_sub_le (q 0) (x 0) (p 0)
            rw [abs_sub_comm (q 0) (x 0)] at this
            linarith
          rw [abs_of_nonneg hδ] at htri
          linarith
        have h2 : ∑ p ∈ P.filter (fun p => ¬ q 0 < p 0), δ ≤
            ∑ p ∈ P.filter (fun p => ¬ q 0 < p 0), (|x 0 - p 0| - |q 0 - p 0|) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpq : p 0 ≤ q 0 := not_lt.mp (Finset.mem_filter.mp hp).2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        have hsum_card : (P.filter fun p => q 0 < p 0).card +
            (P.filter fun p => ¬ q 0 < p 0).card = P.card :=
          card_filter_add_not P (fun p => q 0 < p 0)
        have hge_card : (P.filter fun p => q 0 < p 0).card ≤
            (P.filter fun p => ¬ q 0 < p 0).card := by omega
        have hconst : 0 ≤ (∑ _p ∈ P.filter (fun p => q 0 < p 0), (-δ)) +
            (∑ _p ∈ P.filter (fun p => ¬ q 0 < p 0), δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcast : ((P.filter fun p => q 0 < p 0).card : ℝ) ≤
              ((P.filter fun p => ¬ q 0 < p 0).card : ℝ) := Nat.cast_le.mpr hge_card
          nlinarith
        linarith
      · let δ : ℝ := q 0 - x 0
        have hδ : 0 ≤ δ := sub_nonneg.mpr hxq
        rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p 0 < q 0)]
        have h1 : ∑ p ∈ P.filter (fun p => p 0 < q 0), (-δ) ≤
            ∑ p ∈ P.filter (fun p => p 0 < q 0), (|x 0 - p 0| - |q 0 - p 0|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have htri : |q 0 - p 0| ≤ |q 0 - x 0| + |x 0 - p 0| := abs_sub_le (q 0) (x 0) (p 0)
          rw [abs_of_nonneg hδ] at htri
          linarith
        have h2 : ∑ p ∈ P.filter (fun p => ¬ p 0 < q 0), δ ≤
            ∑ p ∈ P.filter (fun p => ¬ p 0 < q 0), (|x 0 - p 0| - |q 0 - p 0|) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hqp : q 0 ≤ p 0 := not_lt.mp (Finset.mem_filter.mp hp).2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        have hsum_card : (P.filter fun p => p 0 < q 0).card +
            (P.filter fun p => ¬ p 0 < q 0).card = P.card :=
          card_filter_add_not P (fun p => p 0 < q 0)
        have hge_card : (P.filter fun p => p 0 < q 0).card ≤
            (P.filter fun p => ¬ p 0 < q 0).card := by omega
        have hconst : 0 ≤ (∑ _p ∈ P.filter (fun p => p 0 < q 0), (-δ)) +
            (∑ _p ∈ P.filter (fun p => ¬ p 0 < q 0), δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcast : ((P.filter fun p => p 0 < q 0).card : ℝ) ≤
              ((P.filter fun p => ¬ p 0 < q 0).card : ℝ) := Nat.cast_le.mpr hge_card
          nlinarith
        linarith
    rw [Finset.sum_sub_distrib] at hsub_nonneg
    linarith

/-! ### Theorem 2 (`\label{convexity}`, `main.tex:138-143`): Convexity -/

/-- **Theorem `\label{convexity}`** (`main.tex:138-143`): For every finite point set `P ⊂ ℝ^d`,
the HDD function `D_P` is convex over `ℝ^d`. -/
public theorem convexOn_hdd {d : ℕ} (P : Finset (Point d)) :
    ConvexOn ℝ Set.univ (hdd P) := by
  by_cases hd : 1 ≤ d
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [hdd_eq_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H hH => ?_
    obtain ⟨hne, hdim⟩ := mem_hyperplanesOf_nonempty_and_finrank hd hH
    have hconv := infDist_affineSubspace_convexOn hd hne hdim
    simpa only [smul_eq_mul] using hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  · have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    have hx : x = 0 := Subsingleton.elim _ _
    have hy : y = 0 := Subsingleton.elim _ _
    subst hx; subst hy
    simp only [smul_zero, add_zero, smul_eq_mul]
    nlinarith [hdd_nonneg P 0]

/-- The HDD function `D_P : ℝ^d → ℝ` is continuous. -/
@[fun_prop] public theorem continuous_hdd {d : ℕ} (P : Finset (Point d)) :
    Continuous (hdd P) := by
  have heq : hdd P = fun q => ∑ H ∈ hyperplanesOf P, Metric.infDist q (H : Set (Point d)) := by
    funext q; exact hdd_eq_sum P q
  rw [heq]
  exact continuous_sum_finset (hyperplanesOf P)
    (fun H q => Metric.infDist q (H : Set (Point d)))
    fun H _ => Metric.continuous_infDist_pt (H : Set (Point d))

/-! ### Theorem 10 (`\label{similarity}`, `main.tex:280-288`): Similarity Equivariance -/

/-- **Theorem `\label{similarity}`** (`main.tex:280-288`, depth scaling): Under any similarity
transformation `f` with positive scale `f.scale`, `D_{f(P)}(f(q)) = f.scale * D_P(q)`. -/
public theorem hdd_image_of_similarity {d : ℕ} (P : Finset (Point d)) (f : Similarity d)
    (q : Point d) :
    hdd (by classical exact P.image f.toAffineEquiv) (f.toAffineEquiv q) =
      f.scale * hdd P q := by
  classical
  rw [hdd_eq_sum, hyperplanesOf_image_affineEquiv P f.toAffineEquiv,
    Finset.sum_image (fun H₁ _ H₂ _ h => affineSubspace_map_injective f.toAffineEquiv h),
    hdd_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hcoe : ((H.map f.toAffineEquiv.toAffineMap : AffineSubspace ℝ (Point d)) : Set (Point d)) =
      f.toAffineEquiv '' (H : Set (Point d)) := rfl
  rw [hcoe]
  exact infDist_image_scale f q (H : Set (Point d))

/-- **Theorem `\label{similarity}`** (`main.tex:280-288`, median equivariance): `q` is an HDD
median of `P` if and only if `f(q)` is an HDD median of `f(P)` for every similarity `f`. -/
public theorem isHddMedian_iff_of_similarity {d : ℕ} (P : Finset (Point d)) (f : Similarity d)
    (q : Point d) :
    IsHddMedian P q ↔
      IsHddMedian (by classical exact P.image f.toAffineEquiv) (f.toAffineEquiv q) := by
  classical
  rw [isHddMedian_iff, isHddMedian_iff]
  constructor
  · intro hmed y
    have hy : y = f.toAffineEquiv (f.toAffineEquiv.symm y) :=
      (f.toAffineEquiv.apply_symm_apply y).symm
    rw [hy, hdd_image_of_similarity, hdd_image_of_similarity]
    exact mul_le_mul_of_nonneg_left (hmed _) f.scale_pos.le
  · intro hmed x
    have h := hmed (f.toAffineEquiv x)
    rw [hdd_image_of_similarity, hdd_image_of_similarity] at h
    exact le_of_mul_le_mul_left h f.scale_pos

/-! ### Theorem 5 (`\label{simmetry}`, `main.tex:194-199`): Center of Symmetry -/

/-- Point reflection across a center `c ∈ ℝ^d` (`x ↦ 2 • c - x`) as a `Similarity d`. -/
public def pointReflection {d : ℕ} (c : Point d) : Similarity d where
  toAffineEquiv :=
    { toFun := fun x => (2 : ℝ) • c - x
      invFun := fun x => (2 : ℝ) • c - x
      left_inv := fun x => by simp [sub_sub_cancel]
      right_inv := fun x => by simp [sub_sub_cancel]
      linear :=
        { toFun := fun v => -v
          invFun := fun v => -v
          left_inv := neg_neg
          right_inv := neg_neg
          map_add' := neg_add
          map_smul' := fun r v => by simp }
      map_vadd' := fun p v => by
        change (2 : ℝ) • c - (v + p) = (-v) + ((2 : ℝ) • c - p)
        abel }
  scale := 1
  scale_pos := one_pos
  dist_map := fun x y => by
    simp only [one_mul, dist_eq_norm]
    change ‖((2 : ℝ) • c - x) - ((2 : ℝ) • c - y)‖ = ‖x - y‖
    have h : ((2 : ℝ) • c - x) - ((2 : ℝ) • c - y) = -(x - y) := by abel
    rw [h, norm_neg]

/-- Action of `pointReflection c` on points. -/
public theorem pointReflection_apply {d : ℕ} (c x : Point d) :
    (pointReflection c).toAffineEquiv x = (2 : ℝ) • c - x := by
  rfl

/-- Scale of `pointReflection c` is `1`. -/
public theorem pointReflection_scale {d : ℕ} (c : Point d) :
    (pointReflection c).scale = 1 := by
  rfl

/-- If `P` is centrally symmetric about `c`, then `D_P(2c - q) = D_P(q)` for all `q ∈ ℝ^d`. -/
public theorem hdd_pointReflection_eq {d : ℕ} {P : Finset (Point d)} {c : Point d}
    (hsym : ∀ p ∈ P, (2 : ℝ) • c - p ∈ P) (q : Point d) :
    hdd P ((2 : ℝ) • c - q) = hdd P q := by
  classical
  have himg : P.image (pointReflection c).toAffineEquiv = P := by
    ext x
    simp only [Finset.mem_image, pointReflection_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hsym p hp
    · intro hx
      refine ⟨(2 : ℝ) • c - x, hsym x hx, ?_⟩
      simp [sub_sub_cancel]
  have h := hdd_image_of_similarity P (pointReflection c) q
  rw [himg, pointReflection_apply, pointReflection_scale, one_mul] at h
  exact h

/-- **Theorem `\label{simmetry}`** (`main.tex:194-199`): If `P` is centrally symmetric about `c`,
then `c` is always an HDD median of `P`. -/
public theorem isHddMedian_of_centralSymmetry {d : ℕ} {P : Finset (Point d)} {c : Point d}
    (hsym : ∀ p ∈ P, (2 : ℝ) • c - p ∈ P) :
    IsHddMedian P c := by
  rw [isHddMedian_iff]
  intro q
  have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • ((2 : ℝ) • c - q) = c := by
    rw [smul_sub, smul_smul]
    norm_num
  have hconv := (convexOn_hdd P).2 (Set.mem_univ q) (Set.mem_univ ((2 : ℝ) • c - q))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul, hdd_pointReflection_eq hsym q] at hconv
  linarith

/-- Segment corollary in the proof of Theorem `\label{simmetry}` (`main.tex:198`): if `m` is an
HDD median of a centrally symmetric set `P`, then every point on the segment between `m` and
`2c - m` is also an HDD median. -/
public theorem isHddMedian_segment_of_centralSymmetry {d : ℕ} {P : Finset (Point d)} {c m : Point d}
    (hsym : ∀ p ∈ P, (2 : ℝ) • c - p ∈ P) (hm : IsHddMedian P m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsHddMedian P ((1 - t) • m + t • ((2 : ℝ) • c - m)) := by
  rw [isHddMedian_iff] at hm ⊢
  intro x
  have hconv := (convexOn_hdd P).2 (Set.mem_univ m) (Set.mem_univ ((2 : ℝ) • c - m))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by linarith)
  rw [smul_eq_mul, smul_eq_mul, hdd_pointReflection_eq hsym m] at hconv
  have hle : hdd P ((1 - t) • m + t • ((2 : ℝ) • c - m)) ≤ hdd P m := by linarith
  exact le_trans hle (hm x)

/-! ### Theorem 6 (`\label{vanishing}`, `main.tex:201-208`): Vanishing at Infinity (Coercivity) -/

/-- If `d = 1` and `P` is nonempty, `HyperplanesSpanning P` holds. -/
public theorem hyperplanesSpanning_1D {P : Finset (Point 1)} (hne : P.Nonempty) :
    HyperplanesSpanning P := by
  classical
  obtain ⟨p, hp⟩ := hne
  rw [hyperplanesSpanning_iff, eq_bot_iff]
  have hH : affineSpan ℝ ({p} : Set (Point 1)) ∈ hyperplanesOf P := by
    rw [mem_hyperplanesOf_iff]
    refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, Finset.card_singleton p,
      affineIndependent_of_subsingleton ℝ _, by simp⟩
  calc
    ⨅ H ∈ hyperplanesOf P, H.direction ≤ (affineSpan ℝ ({p} : Set (Point 1))).direction :=
      iInf₂_le _ hH
    _ = ⊥ := by rw [direction_affineSpan, vectorSpan_singleton]

/-- Whenever `1 ≤ d` and `P` affinely spans `ℝ^d` (in particular, any general-position set with
`d + 1 ≤ P.card`), `HyperplanesSpanning P` holds. -/
public theorem hyperplanesSpanning_of_affineSpan_eq_top {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (Point d)} (hspan : affineSpan ℝ (P : Set (Point d)) = ⊤) :
    HyperplanesSpanning P := by
  classical
  obtain ⟨T, hTsub, hTspan, hTind⟩ :=
    exists_affineIndependent (k := ℝ) (V := Point d) (P := Point d) (s := (P : Set (Point d)))
  have hTfin : T.Finite := P.finite_toSet.subset hTsub
  let B : Finset (Point d) := hTfin.toFinset
  have hBcoe : (B : Set (Point d)) = T := hTfin.coe_toFinset
  have hBsub : B ⊆ P := fun x hx => hTsub (hBcoe ▸ hx)
  have hBspan : affineSpan ℝ (B : Set (Point d)) = ⊤ := by rw [hBcoe, hTspan, hspan]
  have hBind : AffineIndependent ℝ (Subtype.val : B → Point d) := by
    let heq : B ≃ T :=
      { toFun := fun x => ⟨x.1, hTfin.mem_toFinset.mp x.2⟩
        invFun := fun y => ⟨y.1, hTfin.mem_toFinset.mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp : (Subtype.val : B → Point d) = (Subtype.val : T → Point d) ∘ heq := by
      funext x; rfl
    rw [hcomp]
    exact hTind.comp_embedding heq.toEmbedding
  have hBne : B.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.coe_empty] at hBspan
    have hle : affineSpan ℝ (∅ : Set (Point d)) ≤ ⊥ := affineSpan_le.mpr (Set.empty_subset _)
    rw [hBspan] at hle
    exact Set.notMem_empty (0 : Point d) (hle trivial)
  have hBcard : B.card = d + 1 := by
    have : Nonempty B := hBne.to_subtype
    have h1 := hBind.finrank_vectorSpan_add_one
    have hrange : Set.range (Subtype.val : B → Point d) = (B : Set (Point d)) := Subtype.range_coe
    rw [hrange, ← direction_affineSpan, hBspan, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace, Fintype.card_fin, Fintype.card_coe] at h1
    omega
  obtain ⟨b₀, hb₀B⟩ := hBne
  let B₀ : Finset (Point d) := B.erase b₀
  have hB₀card : B₀.card = d := by rw [Finset.card_erase_of_mem hb₀B, hBcard]; omega
  have hmem_H : ∀ b ∈ B₀, affineSpan ℝ ((B.erase b : Finset (Point d)) : Set (Point d)) ∈
      hyperplanesOf P := by
    intro b hb
    rw [mem_hyperplanesOf_iff]
    refine ⟨B.erase b, Finset.Subset.trans (Finset.erase_subset _ _) hBsub,
      by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hb), hBcard]; omega, ?_, rfl⟩
    let emb : (B.erase b : Finset (Point d)) ↪ B :=
      ⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
        fun x y h => Subtype.ext (congrArg (fun z : B => z.1) h)⟩
    exact hBind.comp_embedding emb
  let bvec : B₀ → Point d := fun x => x.1 - b₀
  have hlin : LinearIndependent ℝ bvec := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : B → Point d)
      ⟨b₀, hb₀B⟩).mp hBind
    let eqv : B₀ ≃ {x : B // x ≠ ⟨b₀, hb₀B⟩} :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun heq =>
          (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val heq)⟩
        invFun := fun y => ⟨y.1.1, Finset.mem_erase.mpr
          ⟨fun h0 => y.2 (Subtype.ext h0), y.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp : bvec = (fun x : {y : B // y ≠ ⟨b₀, hb₀B⟩} => x.1.1 -ᵥ b₀) ∘ eqv := by
      funext x; rfl
    rw [hcomp]
    exact h.comp eqv eqv.injective
  have : Nonempty B₀ := (Finset.card_pos.mp (by omega : 0 < B₀.card)).to_subtype
  let hbasis : Module.Basis B₀ ℝ (Point d) :=
    basisOfLinearIndependentOfCardEqFinrank hlin
      (by rw [Fintype.card_coe, hB₀card, finrank_euclideanSpace, Fintype.card_fin])
  rw [hyperplanesSpanning_iff, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  suffices hzero : ∀ x : B₀, hbasis.repr v x = 0 by
    apply hbasis.repr.injective
    ext x
    simp [hzero x]
  intro x₀
  have hv_dir : v ∈ (affineSpan ℝ ((B.erase x₀.1 : Finset (Point d)) : Set (Point d))).direction :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv _) (hmem_H x₀.1 x₀.2)
  rw [direction_affineSpan] at hv_dir
  have hsub_span : vectorSpan ℝ ((B.erase x₀.1 : Finset (Point d)) : Set (Point d)) ≤
      Submodule.span ℝ (bvec '' {y : B₀ | y ≠ x₀}) := by
    have hb₀_in : b₀ ∈ ((B.erase x₀.1 : Finset (Point d)) : Set (Point d)) := by
      simp only [Finset.mem_coe, Finset.mem_erase]
      exact ⟨(Finset.ne_of_mem_erase x₀.2).symm, hb₀B⟩
    rw [vectorSpan_eq_span_vsub_set_right ℝ hb₀_in, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_erase] at hp
    by_cases hpb₀ : p = b₀
    · subst hpb₀
      simp
    · have hpB₀ : p ∈ B₀ := Finset.mem_erase.mpr ⟨hpb₀, hp.2⟩
      have hne : (⟨p, hpB₀⟩ : B₀) ≠ x₀ := fun heq => hp.1 (congrArg Subtype.val heq)
      exact Submodule.subset_span ⟨⟨p, hpB₀⟩, hne, rfl⟩
  have hv_span : v ∈ Submodule.span ℝ (bvec '' {y : B₀ | y ≠ x₀}) := hsub_span hv_dir
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
  · rintro _ ⟨y, hy_ne, rfl⟩
    have hy_eq : bvec y = hbasis y := by
      simp [hbasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hy_eq, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hy_ne)]
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    simp [map_add, h₁, h₂]
  · intro r u _ hu
    simp [map_smul, hu]

/-- General-position sets of cardinality `≥ d + 1` in `ℝ^d` affinely span `ℝ^d`. -/
public theorem affineSpan_eq_top_of_generalPosition {d : ℕ} {P : Finset (Point d)}
    (hgp : InGeneralPosition P) (hcard : d + 1 ≤ P.card) :
    affineSpan ℝ (P : Set (Point d)) = ⊤ := by
  obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hSind := (inGeneralPosition_iff.mp hgp) S hSP (by omega)
  have : Nonempty S := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
  have hfin : Module.finrank ℝ (affineSpan ℝ (S : Set (Point d))).direction = d := by
    have h1 := hSind.finrank_vectorSpan_add_one
    have hrange : Set.range (Subtype.val : S → Point d) = (S : Set (Point d)) := Subtype.range_coe
    rw [direction_affineSpan, ← hrange]
    rw [Fintype.card_coe, hScard] at h1
    omega
  have htop_S : affineSpan ℝ (S : Set (Point d)) = ⊤ := by
    have hdir_top : (affineSpan ℝ (S : Set (Point d))).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin, finrank_euclideanSpace, Fintype.card_fin])
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hmem := AffineSubspace.vsub_right_mem_direction_iff_mem
      (subset_affineSpan ℝ (S : Set (Point d)) hs₀) x
    rw [hdir_top] at hmem
    exact hmem.mp trivial
  exact top_unique (htop_S ▸ affineSpan_mono ℝ (Finset.coe_subset.mpr hSP))

/-- Coercive linear lower bound: under `HyperplanesSpanning P` (`1 ≤ d`), there exist `c > 0` and
`C : ℝ` such that `c * ‖q‖ - C ≤ hdd P q` for every `q ∈ ℝ^d`. -/
public theorem exists_linear_lower_bound_hdd {d : ℕ} (hd : 1 ≤ d) {P : Finset (Point d)}
    (hspan : HyperplanesSpanning P) :
    ∃ c > 0, ∃ C : ℝ, ∀ q : Point d, c * ‖q‖ - C ≤ hdd P q := by
  classical
  let rep : ∀ H : AffineSubspace ℝ (Point d), H ∈ hyperplanesOf P → HyperplaneRep d :=
    fun H hH => (exists_hyperplaneRep_of_mem_hyperplanesOf hd hH).choose
  have hrep_eq : ∀ (H : AffineSubspace ℝ (Point d)) (hH : H ∈ hyperplanesOf P),
      (rep H hH).toAffineSubspace = H :=
    fun H hH => (exists_hyperplaneRep_of_mem_hyperplanesOf hd hH).choose_spec
  let φ : Point d → ℝ := fun v =>
    ∑ H ∈ (hyperplanesOf P).attach, |inner ℝ (rep H.1 H.2).normal v|
  have hφ_cont : Continuous φ :=
    continuous_sum_finset (hyperplanesOf P).attach
      (fun H v => |inner ℝ (rep H.1 H.2).normal v|)
      fun H _ => continuous_abs.comp (continuous_const.inner continuous_id)
  have hφ_pos : ∀ v ∈ Metric.sphere (0 : Point d) 1, 0 < φ v := by
    intro v hv
    rw [Metric.mem_sphere, dist_zero_right] at hv
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
    have hnot_mem : ¬ v ∈ ⨅ H ∈ hyperplanesOf P, H.direction := by
      rw [hyperplanesSpanning_iff.mp hspan, Submodule.mem_bot]
      exact hv_ne
    simp only [Submodule.mem_iInf, not_forall] at hnot_mem
    obtain ⟨H, hH, hvH⟩ := hnot_mem
    have hinner_ne : inner ℝ (rep H hH).normal v ≠ 0 := by
      intro h0
      apply hvH
      rw [← hrep_eq H hH]
      exact (rep H hH).mem_direction_iff v |>.mpr h0
    have hterm_pos : 0 < |inner ℝ (rep H hH).normal v| := abs_pos.mpr hinner_ne
    have hle : |inner ℝ (rep H hH).normal v| ≤ φ v :=
      Finset.single_le_sum (f := fun H' : {x // x ∈ hyperplanesOf P} =>
        |inner ℝ (rep H'.1 H'.2).normal v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_attach _ ⟨H, hH⟩)
    linarith
  have hsphere_ne : (Metric.sphere (0 : Point d) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : Point d) 1).exists_isMinOn hsphere_ne hφ_cont.continuousOn
  refine ⟨φ v₀, hφ_pos v₀ hv₀_mem,
    ∑ H ∈ (hyperplanesOf P).attach, |(rep H.1 H.2).offset|, ?_⟩
  intro q
  have hφ_scale : φ v₀ * ‖q‖ ≤ φ q := by
    by_cases hq : q = 0
    · subst hq
      simp [φ]
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hunit : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : Point d) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hqn.ne'
      have hmin : φ v₀ ≤ φ (‖q‖⁻¹ • q) := hv₀_min hunit
      have hhom : φ (‖q‖⁻¹ • q) = ‖q‖⁻¹ * φ q := by
        simp only [φ, inner_smul_right, abs_mul, abs_inv, abs_norm, ← Finset.mul_sum]
      rw [hhom] at hmin
      have := mul_le_mul_of_nonneg_right hmin hqn.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hqn.ne'] at this
  have hhdd_eq : hdd P q = ∑ H ∈ (hyperplanesOf P).attach,
      |inner ℝ (rep H.1 H.2).normal q - (rep H.1 H.2).offset| := by
    rw [hdd_eq_sum, ← Finset.sum_attach (hyperplanesOf P)]
    refine Finset.sum_congr rfl fun H _ => ?_
    conv_lhs => rw [← hrep_eq H.1 H.2]
    rw [(rep H.1 H.2).infDist_eq_abs_signedDist, HyperplaneRep.signedDist_eq]
  rw [hhdd_eq]
  have htri : φ q - ∑ H ∈ (hyperplanesOf P).attach, |(rep H.1 H.2).offset| ≤
      ∑ H ∈ (hyperplanesOf P).attach, |inner ℝ (rep H.1 H.2).normal q - (rep H.1 H.2).offset| := by
    simp only [φ, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun H _ => ?_
    have := abs_sub_abs_le_abs_sub (inner ℝ (rep H.1 H.2).normal q) (rep H.1 H.2).offset
    linarith
  linarith

/-- **Theorem `\label{vanishing}`** (`main.tex:201-208`): For `1 ≤ d` and any point set `P` with
`HyperplanesSpanning P` (e.g., general position with `d + 1 ≤ P.card`, or nonempty in `ℝ^1`),
`D_P(q) → +∞` as `q → ∞` along `Filter.cocompact (Point d)`. -/
public theorem tendsto_hdd_cocompact_atTop {d : ℕ} (hd : 1 ≤ d) {P : Finset (Point d)}
    (hspan : HyperplanesSpanning P) :
    Filter.Tendsto (hdd P) (Filter.cocompact (Point d)) Filter.atTop := by
  obtain ⟨c, hc, C, hlb⟩ := exists_linear_lower_bound_hdd hd hspan
  rw [Filter.tendsto_atTop]
  intro M
  have hcomp : IsCompact (Metric.closedBall (0 : Point d) ((max M 0 + C) / c)) :=
    isCompact_closedBall _ _
  have hmem : (Metric.closedBall (0 : Point d) ((max M 0 + C) / c))ᶜ ∈
      Filter.cocompact (Point d) := hcomp.compl_mem_cocompact
  refine Filter.mem_of_superset hmem fun q hq => ?_
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hq
  have h1 : max M 0 + C < c * ‖q‖ := (div_lt_iff₀' hc).mp hq
  have h2 := hlb q
  have h3 : M ≤ max M 0 := le_max_left M 0
  change M ≤ hdd P q
  linarith

/-- Existence of a global HDD median under `HyperplanesSpanning P` (`1 ≤ d`). -/
public theorem exists_isHddMedian {d : ℕ} (hd : 1 ≤ d) {P : Finset (Point d)}
    (hspan : HyperplanesSpanning P) :
    ∃ q : Point d, IsHddMedian P q := by
  obtain ⟨c, hc, C, hlb⟩ := exists_linear_lower_bound_hdd hd hspan
  let R : ℝ := (hdd P 0 + C) / c + 1
  have hR_pos : 0 < R := by
    have hC : 0 ≤ hdd P 0 + C := by
      have := hlb 0
      rw [norm_zero, mul_zero] at this
      linarith
    have : 0 ≤ (hdd P 0 + C) / c := div_nonneg hC hc.le
    linarith
  have hball_ne : (Metric.closedBall (0 : Point d) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨q₀, _, hq₀_min⟩ :=
    (isCompact_closedBall (0 : Point d) R).exists_isMinOn hball_ne (continuous_hdd P).continuousOn
  refine ⟨q₀, isHddMedian_iff.mpr fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Point d) R
  · exact hq₀_min hx
  · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hq₀_le_0 : hdd P q₀ ≤ hdd P 0 := hq₀_min (Metric.mem_closedBall_self hR_pos.le)
    have h1 : hdd P 0 + C < c * ‖x‖ := by
      have : (hdd P 0 + C) / c < ‖x‖ := by linarith
      exact (div_lt_iff₀' hc).mp this
    have h2 := hlb x
    linarith

end Papers.arxiv_2411_06114
