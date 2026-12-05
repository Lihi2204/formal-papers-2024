module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05446.MainTheorem
public import PaperLib.Analysis.InnerProductSpace.Kirszbraun
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Factorization of Invariant Lipschitz and Continuous Maps Through Sorting Embeddings

This module formalizes Section 1.2 and Section 2 of Balan, Tsoukanis, and Wellershoff,
*Stability of sorting based embeddings* (`arXiv:2410.05446`), establishing that every
$G$-invariant Lipschitz map into a Hilbert space and every $G$-invariant continuous map into a
locally convex real topological vector space factors through any orbit-separating sorting-based
embedding, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2410_05446.exists_lipschitz_factor_of_lower_lipschitz`:
  general factorization through a lower-Lipschitz map between metric and Hilbert spaces via
  Kirszbraun--Valentine extension (`InnerProductSpace.exists_dist_le_mul_extension`).
* `Papers.arxiv_2410_05446.exists_lipschitz_factor_sortEmbedding_of_lower_bound`,
  `Papers.arxiv_2410_05446.exists_lipschitz_factor_sortEmbedding_uniform`,
  `Papers.arxiv_2410_05446.exists_lipschitz_factor_sortEmbedding`,
  `Papers.arxiv_2410_05446.isGroupInvariant_and_lipschitz_comp_sortEmbedding`,
  `Papers.arxiv_2410_05446.isGroupInvariant_and_orbit_lipschitz_comp_sortEmbedding`:
  factorization of $G$-invariant Lipschitz maps into Hilbert spaces through a sorting-based
  embedding (both from an explicit orbital lower bound `c > 0` and from orbit separation),
  together with the Euclidean and orbital Lipschitz converses.
* `Papers.arxiv_2410_05446.exists_continuous_factor_of_isOpenMap_rangeFactorization`:
  general factorization of continuous maps through an injective, relatively open map with closed
  range via Dugundji--Tietze extension (`TopologicalSpace.dugundji_extension_space`).
* `Papers.arxiv_2410_05446.exists_continuous_factor_sortEmbedding`,
  `Papers.arxiv_2410_05446.continuous_and_isGroupInvariant_comp_sortEmbedding`:
  factorization of $G$-invariant continuous maps into locally convex spaces through an
  orbit-separating sorting-based embedding, together with the continuous converse.
* `Papers.arxiv_2410_05446.factoring_nondegenerate_witness`:
  non-degenerate intended-domain witness instantiating both
  `exists_lipschitz_factor_sortEmbedding_uniform` and `exists_continuous_factor_sortEmbedding`
  on `G = Equiv.Perm (Fin 2)` acting by coordinate swaps on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* Section 2 (Kirszbraun--Valentine extension theorem):
  `InnerProductSpace.exists_dist_le_mul_extension`.
* `\label{cor:kirszbraun}`: `exists_lipschitz_factor_of_lower_lipschitz` (generalized to any inner
  product space $H_1$ and $C_f \ge 0$).
* `\label{thm:cor_kirszbraun}`: `exists_lipschitz_factor_sortEmbedding_of_lower_bound`,
  `exists_lipschitz_factor_sortEmbedding_uniform`, `exists_lipschitz_factor_sortEmbedding`
  (generalized to $C_f \ge 0$).
* Section 1.2 (Lipschitz converse remark): `isGroupInvariant_and_lipschitz_comp_sortEmbedding`,
  `isGroupInvariant_and_orbit_lipschitz_comp_sortEmbedding`.
* Section 2 (Dugundji--Tietze extension theorem):
  `TopologicalSpace.dugundji_extension_space`.
* `\label{cor:dugundji}`: `exists_continuous_factor_of_isOpenMap_rangeFactorization` (with explicit
  `[Nonempty X]` for convex-hull containment).
* `\label{thm:cor_dugundji}`: `exists_continuous_factor_sortEmbedding`.
* Section 1.2 (continuous converse remark): `continuous_and_isGroupInvariant_comp_sortEmbedding`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace NNReal Topology
open Filter Function PaperLib Set

namespace Papers.arxiv_2410_05446

/-! ### Kirszbraun--Valentine Factorization -/

section KirszbraunFactoring

/-- **Lipschitz factorization via Kirszbraun--Valentine**: if $h : X \to H_1$ is lower Lipschitz
with constant $c_h > 0$ and $f : X \to H_2$ is Lipschitz with constant $C_f \ge 0$ into a real
Hilbert space $H_2$, then $f = g \circ h$ for a $(C_f / c_h)$-Lipschitz map $g : H_1 \to H_2$. -/
theorem exists_lipschitz_factor_of_lower_lipschitz
    {X : Type*} {H₁ : Type*} {H₂ : Type*}
    [MetricSpace X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {h : X → H₁} {f : X → H₂} {c_h C_f : ℝ}
    (hc_h : 0 < c_h) (hC_f : 0 ≤ C_f)
    (hh : ∀ x₁ x₂ : X, c_h * dist x₁ x₂ ≤ dist (h x₁) (h x₂))
    (hf : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ C_f * dist x₁ x₂) :
    ∃ g : H₁ → H₂,
      (∀ y₁ y₂ : H₁, dist (g y₁) (g y₂) ≤ (C_f / c_h) * dist y₁ y₂) ∧
      f = g ∘ h := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ ?_, funext fun x ↦ isEmptyElim x⟩
    simpa only [dist_self] using mul_nonneg (div_nonneg hC_f hc_h.le) dist_nonneg
  · have hh_inj : Function.Injective h := fun x₁ x₂ heq ↦ by
      have hle : c_h * dist x₁ x₂ ≤ 0 := by simpa only [heq, dist_self] using hh x₁ x₂
      exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := x₁) (y := x₂)])
        dist_nonneg)
    let g₀ : H₁ → H₂ := f ∘ Function.invFun h
    have hg₀ : ∀ y₁ ∈ Set.range h, ∀ y₂ ∈ Set.range h,
        dist (g₀ y₁) (g₀ y₂) ≤ (C_f / c_h) * dist y₁ y₂ := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
      simp only [g₀, Function.comp_apply, Function.leftInverse_invFun hh_inj x₁,
        Function.leftInverse_invFun hh_inj x₂]
      calc
        dist (f x₁) (f x₂) ≤ C_f * dist x₁ x₂ := hf x₁ x₂
        _ = (C_f / c_h) * (c_h * dist x₁ x₂) := by field_simp [hc_h.ne']
        _ ≤ (C_f / c_h) * dist (h x₁) (h x₂) :=
            mul_le_mul_of_nonneg_left (hh x₁ x₂) (div_nonneg hC_f hc_h.le)
    obtain ⟨g, hg_lip, hg_eq⟩ :=
      InnerProductSpace.exists_dist_le_mul_extension (div_nonneg hC_f hc_h.le) hg₀
    refine ⟨g, hg_lip, funext fun x ↦ ?_⟩
    simpa only [Function.comp_apply, g₀, Function.leftInverse_invFun hh_inj x] using
      (hg_eq (Set.mem_range_self x)).symm

private lemma quotientLift_lipschitz_of_invariant
    {G V H : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [MulAction G V] [IsIsometricSMul G V]
    [PseudoMetricSpace H] {f : V → H} {C_f : ℝ}
    (hinv : IsGroupInvariant G f)
    (hf : ∀ v w : V, dist (f v) (f w) ≤ C_f * ‖v - w‖)
    (q₁ q₂ : MulAction.orbitRel.Quotient G V) :
    dist (Quotient.lift f (fun _ _ hr ↦ hinv _ _ hr) q₁)
         (Quotient.lift f (fun _ _ hr ↦ hinv _ _ hr) q₂) ≤
      C_f * @dist (MulAction.orbitRel.Quotient G V) (orbitMetric G V).toDist q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun v w ↦ ?_
  obtain ⟨g, hg⟩ := exists_norm_sub_smul_eq_orbitDist (G := G) v w
  have heq : f (g • w) = f w := (isGroupInvariant_iff_smul f).mp hinv g w
  rw [Quotient.lift_mk, Quotient.lift_mk, orbitMetric_dist, ← hg, ← heq]
  exact hf v (g • w)

/-- **Explicit-constant Hilbert-space Lipschitz factorization through sorting embeddings**: given
any explicit lower Lipschitz constant `c > 0` of `sortEmbedding e α Φ` with respect to the
quotient orbital metric `MulAction.orbitDist G`, every $G$-invariant `C_f`-Lipschitz map
`f : V → H` into a real Hilbert space `H` factors as `f = g ∘ sortEmbedding e α Φ` for a
`(C_f / c)`-Lipschitz map `g : EuclideanSpace ℝ (Fin D) → H`. -/
theorem exists_lipschitz_factor_sortEmbedding_of_lower_bound
    {G V H : Type*} {M N D : ℕ}
    [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v w : V,
      c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) ≤
        ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖)
    {f : V → H} {C_f : ℝ} (hC_f : 0 ≤ C_f) (hinv : IsGroupInvariant G f)
    (hf : ∀ v w : V, dist (f v) (f w) ≤ C_f * ‖v - w‖) :
    ∃ g : EuclideanSpace ℝ (Fin D) → H,
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin D), dist (g y₁) (g y₂) ≤ (C_f / c) * dist y₁ y₂) ∧
      f = g ∘ sortEmbedding e α Φ := by
  let _ := orbitMetric G V
  have hh_low : ∀ q₁ q₂ : MulAction.orbitRel.Quotient G V,
      c * dist q₁ q₂ ≤ dist (quotientEmbedding e α Φ q₁) (quotientEmbedding e α Φ q₂) :=
    Quotient.ind₂ fun v w ↦ by
      simpa only [orbitMetric_dist, quotientEmbedding_mk, dist_eq_norm] using hlow v w
  obtain ⟨g, hg_lip, hcomp⟩ := exists_lipschitz_factor_of_lower_lipschitz hc hC_f hh_low
    (quotientLift_lipschitz_of_invariant hinv hf)
  refine ⟨g, hg_lip, funext fun v ↦ ?_⟩
  exact congrArg (fun k ↦ k (Quotient.mk (MulAction.orbitRel G V) v)) hcomp

/-- **Uniform Hilbert-space Lipschitz factorization through sorting embeddings**: if
`sortEmbedding e α Φ` separates $G$-orbits, there exists a positive lower Lipschitz constant `c > 0`
(depending only on `e`, `α`, `Φ`) such that every $G$-invariant `C_f`-Lipschitz map `f : V → H`
into any real Hilbert space `H` factors as `f = g ∘ sortEmbedding e α Φ` for a
`(C_f / c)`-Lipschitz map `g : EuclideanSpace ℝ (Fin D) → H`. -/
theorem exists_lipschitz_factor_sortEmbedding_uniform
    {G V : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (hsep : SeparatesOrbits G (sortEmbedding e α Φ)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ v w : V,
        c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) ≤
          ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (f : V → H) (C_f : ℝ), 0 ≤ C_f → IsGroupInvariant G f →
        (∀ v w : V, dist (f v) (f w) ≤ C_f * ‖v - w‖) →
        ∃ g : EuclideanSpace ℝ (Fin D) → H,
          (∀ y₁ y₂ : EuclideanSpace ℝ (Fin D), dist (g y₁) (g y₂) ≤ (C_f / c) * dist y₁ y₂) ∧
          f = g ∘ sortEmbedding e α Φ := by
  have : Finite G := Finite.of_equiv (Fin M) e
  obtain ⟨c, hc, hlow⟩ :=
    (satisfiesBiLipschitz_iff_exists_lower_bound e α Φ).mp
      ((separatesOrbits_iff_satisfiesBiLipschitz e α Φ).mp hsep)
  exact ⟨c, hc, hlow, fun {H} _ _ _ f C_f hC_f hinv hf ↦
    exists_lipschitz_factor_sortEmbedding_of_lower_bound e α Φ hc hlow hC_f hinv hf⟩

/-- **Hilbert-space Lipschitz factorization through sorting embeddings**: for any $G$-invariant
`C_f`-Lipschitz map `f : V → H` into a real Hilbert space `H` and any orbit-separating
`sortEmbedding e α Φ`, there exist a lower Lipschitz constant `c > 0` of `sortEmbedding e α Φ` and
a `(C_f / c)`-Lipschitz map `g : EuclideanSpace ℝ (Fin D) → H` satisfying
`f = g ∘ sortEmbedding e α Φ`. -/
theorem exists_lipschitz_factor_sortEmbedding
    {G V H : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {f : V → H} {C_f : ℝ}
    (hC_f : 0 ≤ C_f) (hinv : IsGroupInvariant G f)
    (hf : ∀ v w : V, dist (f v) (f w) ≤ C_f * ‖v - w‖)
    (hsep : SeparatesOrbits G (sortEmbedding e α Φ)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ v w : V,
        c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) ≤
          ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖) ∧
      ∃ g : EuclideanSpace ℝ (Fin D) → H,
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin D), dist (g y₁) (g y₂) ≤ (C_f / c) * dist y₁ y₂) ∧
        f = g ∘ sortEmbedding e α Φ := by
  obtain ⟨c, hc, hlow, hfact⟩ := exists_lipschitz_factor_sortEmbedding_uniform e α Φ hsep
  exact ⟨c, hc, hlow, hfact f C_f hC_f hinv hf⟩

/-- **Lipschitz converse**: composing any Lipschitz map `g : EuclideanSpace ℝ (Fin D) → M` into a
metric space `M` with `sortEmbedding e α Φ` produces a $G$-invariant Lipschitz map on `V`. -/
theorem isGroupInvariant_and_lipschitz_comp_sortEmbedding
    {G V M_tgt : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [PseudoMetricSpace M_tgt]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {g : EuclideanSpace ℝ (Fin D) → M_tgt} {C_g : ℝ}
    (hC_g : 0 ≤ C_g)
    (hg : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin D), dist (g y₁) (g y₂) ≤ C_g * dist y₁ y₂) :
    IsGroupInvariant G (g ∘ sortEmbedding e α Φ) ∧
      ∀ v w : V,
        dist ((g ∘ sortEmbedding e α Φ) v) ((g ∘ sortEmbedding e α Φ) w) ≤
          C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖) * ‖v - w‖ := by
  refine ⟨fun v w hvw ↦ ?_, fun v w ↦ ?_⟩
  · simp only [Function.comp_apply, sortEmbedding_eq_of_orbitRel e α Φ hvw]
  · calc
      dist (g (sortEmbedding e α Φ v)) (g (sortEmbedding e α Φ w))
        ≤ C_g * dist (sortEmbedding e α Φ v) (sortEmbedding e α Φ w) := hg _ _
      _ ≤ C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ * ‖v - w‖) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (norm_sortEmbedding_sub_le_norm_sub e α Φ v w) hC_g
      _ = C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖) * ‖v - w‖ := by ring

/-- **Orbital Lipschitz converse**: composing any `C_g`-Lipschitz map
`g : EuclideanSpace ℝ (Fin D) → M` into a metric space `M` with `sortEmbedding e α Φ` produces a
$G$-invariant map satisfying the orbital Lipschitz bound with constant
`C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖)`. -/
theorem isGroupInvariant_and_orbit_lipschitz_comp_sortEmbedding
    {G V M_tgt : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [PseudoMetricSpace M_tgt]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {g : EuclideanSpace ℝ (Fin D) → M_tgt} {C_g : ℝ}
    (hC_g : 0 ≤ C_g)
    (hg : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin D), dist (g y₁) (g y₂) ≤ C_g * dist y₁ y₂) :
    IsGroupInvariant G (g ∘ sortEmbedding e α Φ) ∧
      ∀ v w : V,
        dist ((g ∘ sortEmbedding e α Φ) v) ((g ∘ sortEmbedding e α Φ) w) ≤
          C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖) *
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
              (Quotient.mk (MulAction.orbitRel G V) w) := by
  refine ⟨fun v w hvw ↦ ?_, fun v w ↦ ?_⟩
  · simp only [Function.comp_apply, sortEmbedding_eq_of_orbitRel e α Φ hvw]
  · calc
      dist (g (sortEmbedding e α Φ v)) (g (sortEmbedding e α Φ w))
        ≤ C_g * dist (sortEmbedding e α Φ v) (sortEmbedding e α Φ w) := hg _ _
      _ ≤ C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖ *
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
              (Quotient.mk (MulAction.orbitRel G V) w)) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (norm_sortEmbedding_sub_le e α Φ v w) hC_g
      _ = C_g * (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖) *
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
              (Quotient.mk (MulAction.orbitRel G V) w) := by ring

end KirszbraunFactoring

/-! ### Dugundji--Tietze Factorization -/

section DugundjiFactoring

/-- **Continuous factorization via Dugundji--Tietze**: if $h : X \to Y$ is an injective,
relatively open map from a nonempty topological space $X$ into a metric space $Y$ with closed range,
and $f : X \to Z$ is continuous into a locally convex real topological vector space $Z$, then
$f = g \circ h$ for a continuous map $g : Y \to Z$ satisfying
$\mathrm{range}(g) \subseteq \mathrm{conv}(\mathrm{range}(f))$. -/
theorem exists_continuous_factor_of_isOpenMap_rangeFactorization
    {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [Nonempty X] [MetricSpace Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] [LocallyConvexSpace ℝ Z]
    {h : X → Y} {f : X → Z}
    (hh_inj : Function.Injective h)
    (hh_open : IsOpenMap (Set.rangeFactorization h))
    (hh_closed : IsClosed (Set.range h))
    (hf : Continuous f) :
    ∃ g : Y → Z, Continuous g ∧
      Set.range g ⊆ convexHull ℝ (Set.range f) ∧
      f = g ∘ h := by
  let e : X ≃ Set.range h := Equiv.ofBijective (Set.rangeFactorization h)
    ⟨fun _ _ hxy ↦ hh_inj (congrArg Subtype.val hxy), Set.rangeFactorization_surjective⟩
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    rw [← Equiv.image_eq_preimage_symm]
    exact hh_open U hU
  let g₀ : C(Set.range h, Z) := ⟨f ∘ e.symm, hf.comp he_symm_cont⟩
  obtain ⟨G, hG_rest, hG_hull⟩ := TopologicalSpace.dugundji_extension_space hh_closed g₀
  have hrange_eq : Set.range g₀ = Set.range f := by
    ext z
    simp only [Set.mem_range, g₀, ContinuousMap.coe_mk, Function.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨e.symm y, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨e x, by simp⟩
  have hne : (Set.range h).Nonempty := ⟨h (Classical.arbitrary X), Set.mem_range_self _⟩
  refine ⟨G, G.continuous, (hG_hull hne).trans_eq (congrArg (convexHull ℝ) hrange_eq),
    funext fun x ↦ ?_⟩
  have hx := congrArg (fun k : C(Set.range h, Z) ↦ k (e x)) hG_rest
  change G (h x) = g₀ (e x) at hx
  simpa only [Function.comp_apply, g₀, ContinuousMap.coe_mk, Equiv.symm_apply_apply] using
    hx.symm

/-- **Locally convex continuous factorization through sorting embeddings**: every $G$-invariant
continuous map $f : V \to Z$ into a locally convex real topological vector space $Z$ factors as
$f = g \circ \gamma$ through an orbit-separating sorting embedding
$\gamma = \alpha \circ \beta_\Phi$ for a continuous map $g : \mathbb{R}^D \to Z$ satisfying
$g(\mathbb{R}^D) \subseteq \mathrm{conv}(f(V))$. -/
theorem exists_continuous_factor_sortEmbedding
    {G V Z : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] [LocallyConvexSpace ℝ Z]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {f : V → Z}
    (hinv : IsGroupInvariant G f) (hf : Continuous f)
    (hsep : SeparatesOrbits G (sortEmbedding e α Φ)) :
    ∃ g : EuclideanSpace ℝ (Fin D) → Z,
      Continuous g ∧
      Set.range g ⊆ convexHull ℝ (Set.range f) ∧
      f = g ∘ sortEmbedding e α Φ := by
  have : Finite G := Finite.of_equiv (Fin M) e
  let _ := orbitMetric G V
  have : Nonempty (MulAction.orbitRel.Quotient G V) :=
    ⟨Quotient.mk (MulAction.orbitRel G V) 0⟩
  have : CompleteSpace (MulAction.orbitRel.Quotient G V) := completeSpace_orbitMetric
  obtain ⟨K₁, K₂, hbl⟩ := (injective_quotientEmbedding_iff_biLipschitzWith e α Φ).mp
    ((separatesOrbits_sortEmbedding_iff_injective_quotientEmbedding e α Φ).mp hsep)
  have h_inj : Function.Injective (quotientEmbedding e α Φ) := hbl.injective
  have h_emb : Topology.IsEmbedding (quotientEmbedding e α Φ) := hbl.isEmbedding
  have h_open : IsOpenMap (Set.rangeFactorization (quotientEmbedding e α Φ)) := by
    intro U hU
    obtain ⟨t, ht_open, ht_pre⟩ := h_emb.isInducing.isOpen_iff.mp hU
    have him : Set.rangeFactorization (quotientEmbedding e α Φ) '' U =
        (Subtype.val : Set.range (quotientEmbedding e α Φ) → _) ⁻¹' t := by
      ext ⟨y, x, rfl⟩
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x', hx', hxx'⟩
        have hval : quotientEmbedding e α Φ x' = quotientEmbedding e α Φ x :=
          congrArg Subtype.val hxx'
        rw [← hval]
        change x' ∈ quotientEmbedding e α Φ ⁻¹' t
        rw [ht_pre]
        exact hx'
      · intro hx
        exact ⟨x, ht_pre ▸ hx, rfl⟩
    rw [him]
    exact ht_open.preimage continuous_subtype_val
  have h_closed : IsClosed (Set.range (quotientEmbedding e α Φ)) :=
    hbl.isUniformInducing.isComplete_range.isClosed
  let fHat : MulAction.orbitRel.Quotient G V → Z :=
    Quotient.lift f fun _ _ hr ↦ hinv _ _ hr
  have hfHat_cont : Continuous fHat := by
    change @Continuous _ _ (orbitMetric G V).toUniformSpace.toTopologicalSpace _ fHat
    rw [orbitMetric_toTopologicalSpace]
    exact hf.quotient_lift _
  obtain ⟨g, hg_cont, hg_hull, hg_comp⟩ :=
    exists_continuous_factor_of_isOpenMap_rangeFactorization h_inj h_open h_closed hfHat_cont
  have hrange_fHat : Set.range fHat = Set.range f := by
    ext z
    simp only [Set.mem_range, fHat]
    exact ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun v hv ↦ ⟨v, hv⟩) hq,
      fun ⟨v, hv⟩ ↦ ⟨Quotient.mk _ v, hv⟩⟩
  refine ⟨g, hg_cont, hrange_fHat ▸ hg_hull, funext fun v ↦ ?_⟩
  exact congrArg (fun k ↦ k (Quotient.mk (MulAction.orbitRel G V) v)) hg_comp

/-- **Continuous converse**: composing any continuous map `g : EuclideanSpace ℝ (Fin D) → Z` into
a topological space `Z` with `sortEmbedding e α Φ` produces a continuous $G$-invariant map on `V`.
-/
theorem continuous_and_isGroupInvariant_comp_sortEmbedding
    {G V Z : Type*} {M N D : ℕ}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    [TopologicalSpace Z]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {g : EuclideanSpace ℝ (Fin D) → Z} (hg : Continuous g) :
    Continuous (g ∘ sortEmbedding e α Φ) ∧ IsGroupInvariant G (g ∘ sortEmbedding e α Φ) :=
  ⟨hg.comp (continuous_sortEmbedding e α Φ), fun v w hvw ↦ by
    simp only [Function.comp_apply, sortEmbedding_eq_of_orbitRel e α Φ hvw]⟩

end DugundjiFactoring

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

open scoped Witness

/-- **Non-degenerate intended-domain witness**: for `G = Equiv.Perm (Fin 2)` acting by coordinate
swaps on `V = EuclideanSpace ℝ (Fin 2)`, with `M = 2, N = 1, D = 2`, `e`, `α`, `Φ` as in
`thm_main_nondegenerate_witness`, and the $G$-invariant $1$-Lipschitz norm functional
`f v = ‖v‖` into `ℝ`, both `exists_lipschitz_factor_sortEmbedding_uniform` and
`exists_continuous_factor_sortEmbedding` yield explicit factorizations
`f = g_lip ∘ sortEmbedding e α Φ` and `f = g_cont ∘ sortEmbedding e α Φ`. -/
theorem factoring_nondegenerate_witness :
    let e : Fin 2 ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun i ↦ if i = 0 then 1 else Equiv.swap 0 1
        invFun := fun σ ↦ if σ 0 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun σ ↦ by
          ext i
          have h0 : σ 0 = 0 ∨ σ 0 = 1 := by have := (σ 0).isLt; omega
          have h1 : σ 1 = 0 ∨ σ 1 = 1 := by have := (σ 1).isLt; omega
          fin_cases i
          · rcases h0 with h0 | h0 <;> simp [h0]
          · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
            · simp [h0, h1]
            · simp [h0, h1]
            · exact absurd (σ.injective (h0.trans h1.symm)) (by decide) }
    let α : Matrix (Fin 2) (Fin 1) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun A ↦ WithLp.toLp 2 fun i ↦ A i 0
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    let Φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 (1 : ℝ)]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v‖
    (∃ c : ℝ, 0 < c ∧
      ∃ g_lip : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
          dist (g_lip y₁) (g_lip y₂) ≤ (1 / c) * dist y₁ y₂) ∧
        f = g_lip ∘ sortEmbedding e α Φ) ∧
    (∃ g_cont : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous g_cont ∧
      Set.range g_cont ⊆ convexHull ℝ (Set.range f) ∧
      f = g_cont ∘ sortEmbedding e α Φ) := by
  intro e α Φ f
  have hsep : SeparatesOrbits (Equiv.Perm (Fin 2)) (sortEmbedding e α Φ) :=
    thm_main_nondegenerate_witness.1
  have hinv : IsGroupInvariant (Equiv.Perm (Fin 2)) f :=
    (isGroupInvariant_iff_smul f).mpr fun σ v ↦ norm_smul_of_isIsometricSMul σ v
  have hf_lip : ∀ v w : EuclideanSpace ℝ (Fin 2), dist (f v) (f w) ≤ 1 * ‖v - w‖ :=
    fun v w ↦ by simpa only [f, Real.dist_eq, one_mul] using abs_norm_sub_norm_le v w
  obtain ⟨c, hc, _, hfact⟩ := exists_lipschitz_factor_sortEmbedding_uniform e α Φ hsep
  obtain ⟨g_lip, hg_lip, hg_lip_eq⟩ := hfact f 1 zero_le_one hinv hf_lip
  obtain ⟨g_cont, hg_cont, hg_cont_hull, hg_cont_eq⟩ :=
    exists_continuous_factor_sortEmbedding e α Φ hinv continuous_norm hsep
  exact ⟨⟨c, hc, g_lip, hg_lip, hg_lip_eq⟩, ⟨g_cont, hg_cont, hg_cont_hull, hg_cont_eq⟩⟩

end Witness

end Papers.arxiv_2410_05446
