module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Marín-Aragón, R. Tapia-Ramos,
   "C-semigroups with its induced order", arXiv:2409.02299 (v1),
   https://arxiv.org/abs/2409.02299.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import Papers.arxiv_2409_02299.FrobeniusInvariants

import PaperLib.NumberTheory.NumericalSemigroup.Rigidity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Idemaxial $\mathcal{C}$-Semigroups and Hyperplane Bounds

This module formalizes idemaxial $\mathcal{C}$-semigroups and their Frobenius and pseudo-Frobenius
hyperplane bounds from Section 4 of *C-semigroups with its induced order* (`arXiv:2409.02299v1`) in
standard Lean axioms: additive isomorphism rigidity of numerical semigroups, axial hyperplane
functionals $\alpha \in (\mathbb{Q}^p)^*$, idemaxial $\mathcal{C}$-semigroups, two-dimensional
$\langle 3, 5 \rangle$ instantiations, Frobenius slab and cone-order bounds together with concrete
sharpness counterexamples, and pseudo-Frobenius hyperplane characterizations.

## Main declarations

- `Papers.arxiv_2409_02299.forall_apply_eq_of_isNumericalSemigroup_addEquiv`,
  `Papers.arxiv_2409_02299.eq_of_isNumericalSemigroup_addEquiv`,
  `Papers.arxiv_2409_02299.rayNumericalSemigroup_eq_of_addEquiv`: rigidity of numerical semigroup
  additive equivalences, forcing $S_1 = \cdots = S_k$ whenever $S_1 \simeq \cdots \simeq S_k$.
- `Papers.arxiv_2409_02299.IsAxialFunctional`, `Papers.arxiv_2409_02299.axialHyperplane`,
  `Papers.arxiv_2409_02299.idemaxialSemigroup`, `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup`:
  axial functionals taking value $1$ on every primitive extremal-ray generator (unique when
  $\dim \mathcal{C} = p$ via `IsAxialFunctional.unique_of_dim_eq`), level hyperplanes $\pi_t$, and
  idemaxial $\mathcal{C}$-semigroups (`isCSemigroup_idemaxialSemigroup`,
  `rayNumericalSemigroup_idemaxialSemigroup`).
- `Papers.arxiv_2409_02299.threeFiveSemigroup`,
  `Papers.arxiv_2409_02299.figureTwoOrthantSemigroup`,
  `Papers.arxiv_2409_02299.figureTwoDiagSemigroup`,
  `Papers.arxiv_2409_02299.dot_product_existential_discrepancy_figureTwo`,
  `Papers.arxiv_2409_02299.dot_product_universal_discrepancy_figureTwo`: concrete idemaxial
  $\mathcal{C}$-semigroups with ray semigroup $\langle 3, 5 \rangle$ on $\mathbb{N}^2$ and on the
  cone spanned by $(1, 0)$ and $(1, 1)$, and witnesses for the inner-product discrepancy in
  Definition 5.
- `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup.frobeniusSet_subset_slab`,
  `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup.exists_cone_ge_conductor_of_integral`,
  `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup.exists_cone_bounds_of_unitStep`,
  `Papers.arxiv_2409_02299.figureTwoOrthant_semigroupLE_counterexample`,
  `Papers.arxiv_2409_02299.exists_integral_not_exists_cone_le_sub_multiplicity`: unconditional
  slab bound $c_i - m_i \leq \alpha(x) \leq c_i$ for $\mathfrak{F}(S)$, cone-order bounds under
  degree-$1$ decomposition, failure of the literal $\leq_S$ relation on $\mathbb{N}^2$, and a
  $5$-dimensional Reeve-style counterexample to the lower cone-order bound without degree-$1$
  peeling.
- `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup.pseudoFrobenius_hyperplanes_subset`,
  `Papers.arxiv_2409_02299.IsIdemaxialCSemigroup.pseudoFrobeniusSet_eq_of_integral`,
  `Papers.arxiv_2409_02299.pseudoFrobeniusSet_figureTwoOrthantSemigroup`,
  `Papers.arxiv_2409_02299.pseudoFrobeniusSet_figureTwoDiagSemigroup`,
  `Papers.arxiv_2409_02299.pseudoFrobenius_hyperplanes_ssubset_nonintegral`: unconditional
  inclusion $\bigcup_{q \in \mathrm{PF}(S_i)} (\pi_q \cap \mathcal{C}) \subseteq \mathrm{PF}(S)$,
  exact equality when $\alpha(\mathcal{C}) \subseteq \mathbb{N}$, and strict inclusion when $\alpha$
  takes non-integer values on $\mathcal{C}$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2409.02299v1`), Section 4
(`s:idemaxial`, lines 240--274):
- Ray isomorphisms $\phi_i : S \cap \tau_i \simeq S_i$ (line 242):
  `forall_apply_eq_of_isNumericalSemigroup_addEquiv`, `eq_of_isNumericalSemigroup_addEquiv`,
  `rayNumericalSemigroup_eq_of_addEquiv`.
- Definition 5 and Figure 2 (`e:idem`, lines 245--256): `IsAxialFunctional`, `axialHyperplane`,
  `idemaxialSemigroup`, `isCSemigroup_idemaxialSemigroup`, `IsIdemaxialCSemigroup`,
  `threeFiveSemigroup`, `figureTwoOrthantSemigroup`, `figureTwoDiagSemigroup`.
- Proposition 5 (lines 257--263): `IsIdemaxialCSemigroup.frobeniusSet_subset_slab`,
  `IsIdemaxialCSemigroup.exists_cone_ge_conductor_of_integral`,
  `IsIdemaxialCSemigroup.exists_cone_bounds_of_unitStep`, `exists_cone_bounds_figureTwoOrthant`,
  `exists_cone_bounds_figureTwoDiag`.
- Proposition 6 (lines 267--273): `IsIdemaxialCSemigroup.pseudoFrobenius_hyperplanes_subset`,
  `IsIdemaxialCSemigroup.pseudoFrobeniusSet_eq_of_integral`,
  `pseudoFrobeniusSet_figureTwoOrthantSemigroup`, `pseudoFrobeniusSet_figureTwoDiagSemigroup`.

## Formalization Notes

In `template.tex` (`arXiv:2409.02299v1`), Section 4 (`s:idemaxial`):
1. Definition 5 (line 246) writes the open halfspace beyond $\pi_F$ as
   $\{x \in \mathcal{C} : x \cdot y > 0,\, y \in \pi_F\}$ using the standard inner product. On
   $\mathbb{N}^2$ with $S_1 = S_2 = \langle 3, 5 \rangle$, $F = 7$, and
   $\pi_7 = \{y \in \mathbb{Q}^2 \mid y_0 + y_1 = 7\}$, the existential quantifier over
   $y \in \pi_7$ includes the gap $(1, 0)$ via $y = (7, 0)$
   (`dot_product_existential_discrepancy_figureTwo`), while the universal quantifier excludes
   $(8, 0) \in S$ via $y = (-1, 8)$ (`dot_product_universal_discrepancy_figureTwo`). Expressing
   the open halfspace via the axial functional $\alpha(x) > F$ (`idemaxialSemigroup`) matches
   Figure 2 (`e:idem`) and Propositions 5--6.
2. Proposition 5 (lines 257--263) states
   $\mathfrak{F}(S) \subseteq \{x \in \mathcal{C} \setminus S : x \geq_S \pi_1,\, x \leq_S \pi_2\}$
   using the semigroup order $\leq_S$. On $\mathbb{N}^2$ with $S_1 = S_2 = \langle 3, 5 \rangle$
   (`c_i = 8`, `m_i = 3`), the Frobenius gap $f = (7, 0) \in \mathfrak{F}(S)$ admits neither
   $z \in \pi_5 \cap \mathbb{N}^2$ with $z \leq_S f$ nor $y \in \pi_8 \cap \mathbb{N}^2$ with
   $f \leq_S y$ (`figureTwoOrthant_semigroupLE_counterexample`), because $(1, 0), (2, 0) \notin S$.
   Replacing the order by the hyperplane slab inequality $c_i - m_i \leq \alpha(x) \leq c_i$ holds
   unconditionally (`IsIdemaxialCSemigroup.frobeniusSet_subset_slab`); for the cone order
   $\leq_{\mathcal{C}}$, the upper bound holds whenever $\alpha(\mathcal{C}) \subseteq \mathbb{N}$,
   whereas a $5$-dimensional Reeve-style cone shows the lower cone-order bound also requires
   degree-$1$ decomposition (`exists_integral_not_exists_cone_le_sub_multiplicity`,
   `IsIdemaxialCSemigroup.exists_cone_bounds_of_unitStep`).
-/

@[expose] public section

namespace Papers.arxiv_2409_02299

/-! ### Shared Extremal-Ray and Hull Helpers -/

private def coordDual {p : ℕ} (i : Fin p) : Module.Dual ℚ (Fin p → ℚ) :=
  { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def diffDual : Module.Dual ℚ (Fin 2 → ℚ) :=
  { toFun := fun x ↦ x 0 - x 1, map_add' := fun x y ↦ by simp; ring
    map_smul' := fun r x ↦ by simp; ring }

private lemma mem_ray_of_mem_hull_rayGenerator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {g : Fin p → ℕ}
    (hg : natToRat p g ∈ ℚ ∙₊ natToRat p (rayGenerator hC hτ)) : g ∈ τ := by
  obtain ⟨u, -, -, hτ_eq⟩ := isExtremalRay_def C τ |>.mp hτ
  have hv_mem : natToRat p (rayGenerator hC hτ) ∈ ℚ ∙₊ u :=
    PointedCone.mem_latticePoints.mp (hτ_eq ▸ rayGenerator_mem hC hτ)
  rw [hτ_eq, PointedCone.mem_latticePoints]
  exact (Submodule.span_le.mpr (by rintro _ rfl; exact hv_mem)) hg

private lemma eq_closure_of_isExtremalRay_mem_coord0_one {C τ : AddSubmonoid (Fin 2 → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {g : Fin 2 → ℕ}
    (hgτ : g ∈ τ) (hg0 : g 0 = 1) : τ = AddSubmonoid.closure {g} := by
  obtain ⟨n, hn⟩ := (mem_extremalRay_iff hC hτ).mp hgτ
  have hn0 : n * rayGenerator hC hτ 0 = 1 := by simpa [hg0] using (congrFun hn 0).symm
  rw [← closure_singleton_rayGenerator hC hτ, show rayGenerator hC hτ = g by
    simpa [Nat.eq_one_of_mul_eq_one_right hn0] using hn.symm]

private lemma isFaceOf_ray_of_dual {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (v : Fin p → ℕ) (hvC : v ∈ C) (f : Module.Dual ℚ (Fin p → ℚ))
    (hfv : f (natToRat p v) = 0) (hf_nn : ∀ x ∈ rationalCone C, 0 ≤ f x)
    (hf_ker : ∀ x ∈ rationalCone C, f x = 0 → x ∈ ℚ ∙₊ natToRat p v) :
    (ℚ ∙₊ natToRat p v).IsFaceOf (rationalCone C) := by
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (by rintro _ rfl; exact mem_rationalCone_of_mem hvC))
    fun {x y} hx hy hxy ↦ hf_ker x hx ?_
  obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.mp hxy
  have hsum : f x + f y = 0 := by rw [← map_add, ← hr, map_smul, smul_eq_mul, hfv, mul_zero]
  linarith [hf_nn x hx, hf_nn y hy]

private lemma rationalCone_hull_nat_eq {p : ℕ} (G : Finset (Fin p → ℕ)) :
    rationalCone ((PointedCone.hull ℚ (↑(G.image (natToRat p)) :
      Set (Fin p → ℚ))).latticePoints (natToRat p)) =
      PointedCone.hull ℚ (↑(G.image (natToRat p)) : Set (Fin p → ℚ)) := by
  refine rationalCone_eq_of_latticePoints ⟨G.image (natToRat p), rfl⟩ (fun v hv ↦ ?_) rfl
  induction hv using Submodule.span_induction with
  | mem u hu => obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
                exact fun i ↦ Nat.cast_nonneg (g i)
  | zero => exact fun _ ↦ le_rfl
  | add _ _ _ _ ih1 ih2 => exact fun i ↦ add_nonneg (ih1 i) (ih2 i)
  | smul c _ _ ih => exact fun i ↦ mul_nonneg c.2 (ih i)

private lemma exists_mem_finset_mem_extremalRay_of_hull {p : ℕ} (G : Finset (Fin p → ℕ))
    {τ : AddSubmonoid (Fin p → ℕ)} (hτ : IsExtremalRay ((PointedCone.hull ℚ
      (↑(G.image (natToRat p)) : Set (Fin p → ℚ))).latticePoints (natToRat p)) τ) :
    ∃ g ∈ G, g ∈ τ := by
  let C := (PointedCone.hull ℚ (↑(G.image (natToRat p)) :
    Set (Fin p → ℚ))).latticePoints (natToRat p)
  have hC : IsIntegerPolyhedralCone C := isIntegerPolyhedralCone_of_hull_nat G
  have hσ := rationalCone_hull_nat_eq G
  obtain ⟨c, hsupp, hc0, hcsum⟩ :=
    PointedCone.mem_hull_set.mp (hσ ▸ mem_rationalCone_of_mem (rayGenerator_mem_cone hC hτ))
  obtain ⟨u, hu, hcu_pos⟩ : ∃ u ∈ c.support, 0 < c u := by
    by_contra! hall; apply rayGenerator_ne_zero hC hτ; apply natToRat_injective p
    rw [map_zero, ← hcsum, Finsupp.sum]
    exact Finset.sum_eq_zero fun u hu ↦ by rw [le_antisymm (hall u hu) (hc0 u), zero_smul]
  have hsum_mem : ∑ z : ↥c.support, c z.1 • z.1 ∈ ℚ ∙₊ natToRat p (rayGenerator hC hτ) := by
    rw [show ∑ z : ↥c.support, c z.1 • z.1 = c.sum (fun m r ↦ r • m) by
      rw [Finsupp.sum, Finset.univ_eq_attach]; exact Finset.sum_attach c.support (fun m ↦ c m • m),
      hcsum]; exact PointedCone.subset_hull rfl
  have hu_cone := (isFaceOf_rayGenerator hC hτ).mem_of_sum_smul_mem (ι := ↥c.support)
    (f := fun z : ↥c.support ↦ z.1) (c := fun z : ↥c.support ↦ c z.1)
    (fun z ↦ hσ ▸ PointedCone.subset_hull (hsupp z.2)) (fun z ↦ hc0 z.1) hsum_mem ⟨u, hu⟩ hcu_pos
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hu))
  exact ⟨g, hg, mem_ray_of_mem_hull_rayGenerator hC hτ hu_cone⟩

/-! ### Rigidity of Numerical Semigroup Isomorphisms -/

section Rigidity

/-- Every additive equivalence between numerical semigroups acts pointwise as the identity. -/
theorem forall_apply_eq_of_isNumericalSemigroup_addEquiv {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup) (e : S₁ ≃+ S₂) (x : S₁) :
    (e x : ℕ) = (x : ℕ) :=
  AddSubmonoid.IsNumericalSemigroup.addEquiv_apply_eq h₁ h₂ e x

/-- Two additively isomorphic numerical semigroups are equal as additive submonoids of `ℕ`. -/
theorem eq_of_isNumericalSemigroup_addEquiv {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup) (e : S₁ ≃+ S₂) : S₁ = S₂ :=
  AddSubmonoid.IsNumericalSemigroup.eq_of_addEquiv h₁ h₂ e

/-- Any additive equivalence `↥(S ⊓ τ) ≃+ S₀` onto a numerical semigroup `S₀` forces
`rayNumericalSemigroup S hC hτ = S₀`. -/
theorem rayNumericalSemigroup_eq_of_addEquiv {p : ℕ} {C τ S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hτ : IsExtremalRay C τ) {S₀ : AddSubmonoid ℕ}
    (hS₀ : S₀.IsNumericalSemigroup) (Φ : ↥(S ⊓ τ) ≃+ S₀) :
    rayNumericalSemigroup S hS.isIntegerPolyhedralCone hτ = S₀ :=
  eq_of_isNumericalSemigroup_addEquiv (hS.isNumericalSemigroup_rayNumericalSemigroup hτ) hS₀
    ((rayInterAddEquiv S hS.isIntegerPolyhedralCone hτ).symm.trans Φ)

end Rigidity

/-! ### Axial Hyperplane Functionals and Idemaxial $\mathcal{C}$-Semigroups -/

section AxialAndIdemaxial

/-- `α` is an *axial functional* for `C` if it takes value `1` on every primitive extremal-ray
generator of `C`. -/
def IsAxialFunctional {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (hC : IsIntegerPolyhedralCone C) (α : Module.Dual ℚ (Fin p → ℚ)) : Prop :=
  ∀ τ (hτ : IsExtremalRay C τ), α (natToRat p (rayGenerator hC hτ)) = 1

lemma isAxialFunctional_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (hC : IsIntegerPolyhedralCone C) (α : Module.Dual ℚ (Fin p → ℚ)) :
    IsAxialFunctional C hC α ↔
      ∀ τ (hτ : IsExtremalRay C τ), α (natToRat p (rayGenerator hC hτ)) = 1 := Iff.rfl

/-- An axial functional evaluates to `1` on every primitive extremal-ray generator. -/
@[simp]
theorem IsAxialFunctional.apply_rayGenerator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) (hτ : IsExtremalRay C τ) :
    α (natToRat p (rayGenerator hC hτ)) = 1 := hα τ hτ

/-- The affine hyperplane `{y : Fin p → ℚ | α y = t}` at level `t` of `α`. -/
def axialHyperplane {p : ℕ} (α : Module.Dual ℚ (Fin p → ℚ)) (t : ℚ) : Set (Fin p → ℚ) :=
  {y : Fin p → ℚ | α y = t}

lemma axialHyperplane_def {p : ℕ} (α : Module.Dual ℚ (Fin p → ℚ)) (t : ℚ) :
    axialHyperplane α t = {y : Fin p → ℚ | α y = t} := rfl

@[simp, grind =]
lemma mem_axialHyperplane_iff {p : ℕ} {α : Module.Dual ℚ (Fin p → ℚ)} {t : ℚ}
    {y : Fin p → ℚ} : y ∈ axialHyperplane α t ↔ α y = t := Iff.rfl

/-- Every axial functional for `C` is nonnegative on the rational cone spanned by `C`. -/
theorem IsAxialFunctional.nonneg_on_rationalCone {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) {v : Fin p → ℚ} (hv : v ∈ rationalCone C) : 0 ≤ α v := by
  rw [rationalCone_eq_hull_extremalRays hC] at hv
  induction hv using Submodule.span_induction with
  | mem u hu => obtain ⟨τ, hτ, rfl⟩ := hu; rw [hα.apply_rayGenerator hτ]; exact zero_le_one
  | zero => simp
  | add _ _ _ _ ihu ihv => rw [map_add]; exact add_nonneg ihu ihv
  | smul c w _ ihw =>
    change 0 ≤ α ((c : ℚ) • w); rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 ihw

/-- Every axial functional for `C` is nonnegative on lattice points of `C`. -/
theorem IsAxialFunctional.nonneg_of_mem {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) {x : Fin p → ℕ} (hx : x ∈ C) : 0 ≤ α (natToRat p x) :=
  hα.nonneg_on_rationalCone (mem_rationalCone_of_mem hx)

/-- Every axial functional for `C` is strictly positive on nonzero lattice points of `C`. -/
theorem IsAxialFunctional.pos_of_mem_ne_zero {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) {x : Fin p → ℕ} (hx : x ∈ C) (hx0 : x ≠ 0) :
    0 < α (natToRat p x) := by
  have hmem := mem_rationalCone_of_mem hx; rw [rationalCone_eq_hull_extremalRays hC] at hmem
  obtain ⟨c, hsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hmem
  have hval : α (natToRat p x) = ∑ w ∈ c.support, c w := by
    rw [← hcsum, Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨τ, hτ, rfl⟩ := hsupp (Finset.mem_coe.mpr hw)
    rw [map_smul, smul_eq_mul, hα.apply_rayGenerator hτ, mul_one]
  obtain ⟨w, hw, hcw⟩ : ∃ w ∈ c.support, 0 < c w := by
    by_contra! hall; apply hx0 (natToRat_injective p _); rw [map_zero, ← hcsum, Finsupp.sum]
    exact Finset.sum_eq_zero fun w hw ↦ by rw [le_antisymm (hall w hw) (hc0 w), zero_smul]
  rw [hval]; exact Finset.sum_pos' (fun u _ ↦ hc0 u) ⟨w, hw, hcw⟩

/-- On a full-dimensional cone (`dim C = p`), an axial functional is uniquely determined. -/
theorem IsAxialFunctional.unique_of_dim_eq {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : AffineAddMonoid.dim C = p)
    {α₁ α₂ : Module.Dual ℚ (Fin p → ℚ)} (h₁ : IsAxialFunctional C hC α₁)
    (h₂ : IsAxialFunctional C hC α₂) : α₁ = α₂ := by
  let _ : IsAffineAddMonoid C := hC.isAffineAddMonoid
  have h_cone : ∀ v ∈ rationalCone C, α₁ v = α₂ v := fun v hv ↦ by
    rw [rationalCone_eq_hull_extremalRays hC] at hv
    induction hv using Submodule.span_induction with
    | mem u hu => obtain ⟨τ, hτ, rfl⟩ := hu; rw [h₁.apply_rayGenerator hτ, h₂.apply_rayGenerator hτ]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | smul c w _ ihw => change α₁ ((c : ℚ) • w) = α₂ ((c : ℚ) • w); simp [ihw]
  let intToRat : (Fin p → ℤ) →+ (Fin p → ℚ) :=
    { toFun := fun z i ↦ (z i : ℚ)
      map_zero' := by ext i; simp, map_add' := fun _ _ ↦ by ext i; simp }
  have hint_inj : Function.Injective intToRat :=
    fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)
  let φ : C →+ (Fin p → ℤ) := (natToInt p).comp C.subtype
  let Φ := Algebra.GrothendieckAddGroup.lift φ
  have hΦ_of : ∀ a : C, Φ (Algebra.GrothendieckAddGroup.of a) = φ a := fun a ↦
    DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv φ) a
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun z hz ↦ by
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_of_sub_of z
    rw [map_sub, hΦ_of, hΦ_of, sub_eq_zero] at hz
    rw [Subtype.ext (natToInt_injective p hz), sub_self]
  let e := AffineAddMonoid.grothendieckAddEquivPiInt C
  let v : Fin p → (Fin p → ℚ) :=
    fun i ↦ intToRat (Φ (e.symm (Pi.single (Fin.cast hdim.symm i) (1 : ℤ))))
  have hv_agree : ∀ i : Fin p, α₁ (v i) = α₂ (v i) := fun i ↦ by
    obtain ⟨a, b, hab⟩ := Algebra.GrothendieckAddGroup.exists_eq_of_sub_of
      (e.symm (Pi.single (Fin.cast hdim.symm i) (1 : ℤ)))
    have hvi : v i = natToRat p a.1 - natToRat p b.1 := by
      dsimp only [v]; rw [hab, map_sub, hΦ_of, hΦ_of, map_sub]; ext j; simp [intToRat, φ]
    rw [hvi, map_sub, map_sub, h_cone _ (mem_rationalCone_of_mem a.2),
      h_cone _ (mem_rationalCone_of_mem b.2)]
  have hv_indep : LinearIndependent ℚ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    let D : ℕ := ∏ j : Fin p, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).den_pos
    choose m hm using fun j : Fin p ↦
      Finset.dvd_prod_of_mem (fun k ↦ (c k).den) (Finset.mem_univ j)
    let z : Fin p → ℤ := fun j ↦ (c j).num * (m j : ℤ)
    have hz_rat : ∀ j : Fin p, (z j : ℚ) = (D : ℚ) * c j := fun j ↦ by
      have hD_eq : (D : ℚ) = ((c j).den : ℚ) * (m j : ℚ) := by exact_mod_cast hm j
      dsimp only [z]; push_cast; rw [← Rat.mul_den_eq_num, hD_eq]; ring
    have hsum_z : (∑ j : Fin p, (z j : ℚ) • v j) = 0 := by
      simp only [hz_rat, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have h_int_sum :
        ∑ j : Fin p, z j • e.symm (Pi.single (Fin.cast hdim.symm j) (1 : ℤ)) = 0 := by
      apply hΦ_inj; apply hint_inj; rw [map_zero, map_zero, map_sum, map_sum]
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by
        simp only [v, map_zsmul, Int.cast_smul_eq_zsmul ℚ]) hsum_z
    have he_sum := congrArg e h_int_sum; rw [map_zero, map_sum] at he_sum
    have he' : ∑ j : Fin p, z j • (Pi.single (Fin.cast hdim.symm j) (1 : ℤ) :
        Fin (AffineAddMonoid.dim C) → ℤ) = 0 := by
      simpa only [map_zsmul, AddEquiv.apply_symm_apply] using he_sum
    have hzi : z i = 0 := by
      simpa [Finset.sum_apply, Pi.single_apply] using congrFun he' (Fin.cast hdim.symm i)
    exact (mul_eq_zero.mp (by rw [← hz_rat i, hzi, Int.cast_zero] : (D : ℚ) * c i = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv_indep).trans (by simp))
  refine LinearMap.ext fun w ↦ ?_
  have hw : w ∈ Submodule.span ℚ (Set.range v) := hspan ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem u hu => obtain ⟨i, rfl⟩ := hu; exact hv_agree i
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  | smul r u _ ihu => simp [ihu]

private lemma idemaxial_add_mem {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) {S₀ : AddSubmonoid ℕ} {a b : Fin p → ℕ}
    (ha : a ∈ {x : Fin p → ℕ | x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
      (S₀.numericalFrobenius : ℚ) < α (natToRat p x))})
    (hb : b ∈ {x : Fin p → ℕ | x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
      (S₀.numericalFrobenius : ℚ) < α (natToRat p x))}) :
    a + b ∈ {x : Fin p → ℕ | x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
      (S₀.numericalFrobenius : ℚ) < α (natToRat p x))} := by
  obtain ⟨haC, ha_c⟩ := ha; obtain ⟨hbC, hb_c⟩ := hb; refine ⟨C.add_mem haC hbC, ?_⟩
  rw [map_add, map_add]; have ha0 := hα.nonneg_of_mem haC; have hb0 := hα.nonneg_of_mem hbC
  rcases ha_c with ⟨s, hs, has⟩ | ha_gt
  · rcases hb_c with ⟨t, ht, hbt⟩ | hb_gt
    · exact Or.inl ⟨s + t, S₀.add_mem hs ht, by rw [has, hbt, Nat.cast_add]⟩
    · exact Or.inr (by linarith)
  · exact Or.inr (by linarith)

/-- The idemaxial additive submonoid of `C` associated to an axial functional `α` and a numerical
semigroup `S₀`. -/
def idemaxialSemigroup {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C)
    {α : Module.Dual ℚ (Fin p → ℚ)} (hα : IsAxialFunctional C hC α) (S₀ : AddSubmonoid ℕ) :
    AddSubmonoid (Fin p → ℕ) where
  carrier := {x : Fin p → ℕ | x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
    (S₀.numericalFrobenius : ℚ) < α (natToRat p x))}
  zero_mem' := ⟨C.zero_mem, Or.inl ⟨0, S₀.zero_mem, by simp⟩⟩
  add_mem' ha hb := by exact idemaxial_add_mem hα ha hb

lemma idemaxialSemigroup_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (hC : IsIntegerPolyhedralCone C) {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) (S₀ : AddSubmonoid ℕ) :
    idemaxialSemigroup C hC hα S₀ =
      { carrier := {x : Fin p → ℕ | x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
          (S₀.numericalFrobenius : ℚ) < α (natToRat p x))}
        zero_mem' := ⟨C.zero_mem, Or.inl ⟨0, S₀.zero_mem, by simp⟩⟩
        add_mem' := fun ha hb ↦ by exact idemaxial_add_mem hα ha hb } := rfl

@[simp, grind =]
lemma mem_idemaxialSemigroup_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    {hα : IsAxialFunctional C hC α} {S₀ : AddSubmonoid ℕ} {x : Fin p → ℕ} :
    x ∈ idemaxialSemigroup C hC hα S₀ ↔ x ∈ C ∧ ((∃ s ∈ S₀, α (natToRat p x) = (s : ℚ)) ∨
      (S₀.numericalFrobenius : ℚ) < α (natToRat p x)) := Iff.rfl

/-- Every idemaxial submonoid constructed from `S₀` on an integer polyhedral cone `C` is a
`C`-semigroup. -/
theorem isCSemigroup_idemaxialSemigroup {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) (S₀ : AddSubmonoid ℕ) :
    IsCSemigroup C (idemaxialSemigroup C hC hα S₀) := by
  classical
  refine isCSemigroup_of_finite_gapSet hC (fun _ hx ↦ (mem_idemaxialSemigroup_iff.mp hx).1) ?_
  let B : ℕ := (finite_setOf_isExtremalRay hC).toFinset.sup fun τ ↦
    if hτ : IsExtremalRay C τ then coordWeight (rayGenerator hC hτ) else 0
  let wsum : Module.Dual ℚ (Fin p → ℚ) :=
    { toFun := fun v ↦ ∑ i : Fin p, v i, map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum] }
  have hw_le : ∀ v ∈ rationalCone C, wsum v ≤ (B : ℚ) * α v := fun v hv ↦ by
    rw [rationalCone_eq_hull_extremalRays hC] at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨τ, hτ, rfl⟩ := hu; have hsup := Finset.le_sup (f := fun τ ↦
        if h : IsExtremalRay C τ then coordWeight (rayGenerator hC h) else 0)
        ((finite_setOf_isExtremalRay hC).mem_toFinset.mpr hτ)
      split_ifs at hsup
      rw [show wsum (natToRat p (rayGenerator hC hτ)) = (coordWeight (rayGenerator hC hτ) : ℚ) by
        simp [wsum, coordWeight_apply], hα.apply_rayGenerator hτ, mul_one]; exact_mod_cast hsup
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, mul_add]; exact add_le_add ih1 ih2
    | smul c v _ ihv =>
      change wsum ((c : ℚ) • v) ≤ (B : ℚ) * α ((c : ℚ) • v)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc (c : ℚ) * wsum v ≤ (c : ℚ) * ((B : ℚ) * α v) := mul_le_mul_of_nonneg_left ihv c.2
        _ = (B : ℚ) * ((c : ℚ) * α v) := by ring
  refine (finite_coordWeight_le p (B * S₀.numericalConductor)).subset fun x hx ↦ ?_
  obtain ⟨hxC, hxS⟩ := mem_gapSet_iff.mp hx
  have hα_le : α (natToRat p x) ≤ (S₀.numericalConductor : ℚ) := by
    have hnot : ¬ (S₀.numericalFrobenius : ℚ) < α (natToRat p x) := fun hgt ↦
      hxS (mem_idemaxialSemigroup_iff.mpr ⟨hxC, Or.inr hgt⟩)
    have hadd := AddSubmonoid.numericalFrobenius_add_one S₀
    exact (not_lt.mp hnot).trans (by exact_mod_cast (by omega : S₀.numericalFrobenius ≤ _))
  have hw_rat : (coordWeight x : ℚ) ≤ (B : ℚ) * (S₀.numericalConductor : ℚ) := by
    have h1 := hw_le (natToRat p x) (mem_rationalCone_of_mem hxC)
    rw [show wsum (natToRat p x) = (coordWeight x : ℚ) by simp [wsum, coordWeight_apply]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg B))
  change coordWeight x ≤ B * S₀.numericalConductor; exact_mod_cast hw_rat

/-- Restricting `idemaxialSemigroup C hC hα S₀` to any extremal ray `τ` of `C` recovers `S₀`. -/
theorem rayNumericalSemigroup_idemaxialSemigroup {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) {α : Module.Dual ℚ (Fin p → ℚ)}
    (hα : IsAxialFunctional C hC α) {S₀ : AddSubmonoid ℕ} (hS₀ : S₀.IsNumericalSemigroup)
    (hτ : IsExtremalRay C τ) :
    rayNumericalSemigroup (idemaxialSemigroup C hC hα S₀) hC hτ = S₀ := by
  ext n; rw [mem_rayNumericalSemigroup_iff, mem_idemaxialSemigroup_iff]
  have hα_val : α (natToRat p (n • rayGenerator hC hτ)) = (n : ℚ) := by
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, hα.apply_rayGenerator hτ, mul_one]
  refine ⟨?_, fun hn ↦ ⟨C.nsmul_mem (rayGenerator_mem_cone hC hτ) n, Or.inl ⟨n, hn, hα_val⟩⟩⟩
  rintro ⟨_, (⟨s, hs, hns⟩ | hgt)⟩
  · rw [hα_val] at hns; exact (Nat.cast_injective hns) ▸ hs
  · rw [hα_val] at hgt; exact AddSubmonoid.mem_of_numericalFrobenius_lt hS₀ (by exact_mod_cast hgt)

/-- Predicate asserting that `S` is an idemaxial `C`-semigroup with respect to `α` on a
nontrivial integer polyhedral cone `C`. -/
def IsIdemaxialCSemigroup {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (α : Module.Dual ℚ (Fin p → ℚ)) (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∃ (hC : IsIntegerPolyhedralCone C) (hα : IsAxialFunctional C hC α)
    (S₀ : AddSubmonoid ℕ), S₀.IsNumericalSemigroup ∧ (∃ τ, IsExtremalRay C τ) ∧
    S = idemaxialSemigroup C hC hα S₀

lemma isIdemaxialCSemigroup_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (α : Module.Dual ℚ (Fin p → ℚ)) (S : AddSubmonoid (Fin p → ℕ)) :
    IsIdemaxialCSemigroup C α S ↔
      ∃ (hC : IsIntegerPolyhedralCone C) (hα : IsAxialFunctional C hC α)
        (S₀ : AddSubmonoid ℕ), S₀.IsNumericalSemigroup ∧ (∃ τ, IsExtremalRay C τ) ∧
        S = idemaxialSemigroup C hC hα S₀ := Iff.rfl

/-- Every idemaxial `C`-semigroup is a `C`-semigroup. -/
theorem IsIdemaxialCSemigroup.isCSemigroup {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {α : Module.Dual ℚ (Fin p → ℚ)} (hS : IsIdemaxialCSemigroup C α S) : IsCSemigroup C S := by
  obtain ⟨hC, hα, S₀, -, -, rfl⟩ := hS; exact isCSemigroup_idemaxialSemigroup hC hα S₀

/-- Extracting the axial functional witness from `IsIdemaxialCSemigroup C α S`. -/
theorem IsIdemaxialCSemigroup.isAxialFunctional {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {α : Module.Dual ℚ (Fin p → ℚ)} (hS : IsIdemaxialCSemigroup C α S) :
    IsAxialFunctional C hS.isCSemigroup.isIntegerPolyhedralCone α := by
  obtain ⟨-, hα, -, -, -, -⟩ := hS; exact hα

/-- Membership in an idemaxial `C`-semigroup characterized via any extremal ray `τ` of `C`. -/
theorem IsIdemaxialCSemigroup.mem_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {α : Module.Dual ℚ (Fin p → ℚ)} (hS : IsIdemaxialCSemigroup C α S)
    {τ : AddSubmonoid (Fin p → ℕ)} (hτ : IsExtremalRay C τ) {x : Fin p → ℕ} :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    x ∈ S ↔ x ∈ C ∧ ((∃ s ∈ S_i, α (natToRat p x) = (s : ℚ)) ∨
        (S_i.numericalFrobenius : ℚ) < α (natToRat p x)) := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS
  dsimp only; rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ, mem_idemaxialSemigroup_iff]

/-- All extremal rays of an idemaxial `C`-semigroup have equal associated numerical semigroups. -/
theorem IsIdemaxialCSemigroup.rayNumericalSemigroup_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {α : Module.Dual ℚ (Fin p → ℚ)} (hS : IsIdemaxialCSemigroup C α S)
    {τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)} (hτ₁ : IsExtremalRay C τ₁)
    (hτ₂ : IsExtremalRay C τ₂) :
    rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ₁ =
      rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ₂ := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ₁,
    rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ₂]

end AxialAndIdemaxial

/-! ### Two-Dimensional $\langle 3, 5 \rangle$ Examples and Inner-Product Discrepancy -/

section FigureTwo

/-- The numerical semigroup $\langle 3, 5 \rangle \subseteq \mathbb{N}$. -/
def threeFiveSemigroup : AddSubmonoid ℕ := AddSubmonoid.closure ({3, 5} : Set ℕ)

lemma threeFiveSemigroup_def : threeFiveSemigroup = AddSubmonoid.closure ({3, 5} : Set ℕ) := rfl

@[simp, grind =]
theorem mem_threeFiveSemigroup_iff {n : ℕ} :
    n ∈ threeFiveSemigroup ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  rw [threeFiveSemigroup_def]; refine ⟨fun hn ↦ AddSubmonoid.closure_induction
    (fun _ hx ↦ by rcases hx with rfl | rfl <;> omega) (Or.inl rfl)
    (fun _ _ _ _ ha hb ↦ by rcases ha with rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | hb <;> omega) hn, fun hn ↦ ?_⟩
  induction n using Nat.strong_induction_on with | ind k ih =>
    let S := AddSubmonoid.closure ({3, 5} : Set ℕ)
    have h3 : (3 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
    have h5 : (5 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
    rcases hn with rfl | rfl | rfl | rfl | hk
    · exact S.zero_mem
    · exact h3
    · exact h5
    · exact S.add_mem h3 h3
    · rcases (by omega : k = 8 ∨ k = 9 ∨ k = 10 ∨ 11 ≤ k) with rfl | rfl | rfl | h11
      · exact S.add_mem h3 h5
      · exact S.add_mem (S.add_mem h3 h3) h3
      · exact S.add_mem h5 h5
      · rw [show k = (k - 3) + 3 by omega]
        exact S.add_mem (ih (k - 3) (by omega) (by omega)) h3

/-- The submonoid $\langle 3, 5 \rangle$ is a numerical semigroup. -/
theorem isNumericalSemigroup_threeFiveSemigroup : threeFiveSemigroup.IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)

/-- The Frobenius number of $\langle 3, 5 \rangle$ is $7$. -/
theorem numericalFrobenius_threeFiveSemigroup : threeFiveSemigroup.numericalFrobenius = 7 := by
  change threeFiveSemigroup.numericalFrobenius = ((7 : ℕ) : ℤ)
  rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  simp only [mem_threeFiveSemigroup_iff]; exact ⟨by omega, fun k hk ↦ by omega⟩

/-- The conductor of $\langle 3, 5 \rangle$ is $8$. -/
theorem numericalConductor_threeFiveSemigroup : threeFiveSemigroup.numericalConductor = 8 := by
  have h1 := AddSubmonoid.numericalFrobenius_add_one threeFiveSemigroup
  rw [numericalFrobenius_threeFiveSemigroup] at h1; omega

/-- The multiplicity of $\langle 3, 5 \rangle$ is $3$. -/
theorem numericalMultiplicity_threeFiveSemigroup :
    threeFiveSemigroup.numericalMultiplicity = 3 := by
  refine le_antisymm (AddSubmonoid.numericalMultiplicity_le
    (mem_threeFiveSemigroup_iff.mpr (by decide)) (by decide)) ?_
  have hm := AddSubmonoid.numericalMultiplicity_mem isNumericalSemigroup_threeFiveSemigroup
  have hp := AddSubmonoid.numericalMultiplicity_pos isNumericalSemigroup_threeFiveSemigroup
  rw [mem_threeFiveSemigroup_iff] at hm; omega

/-- The pseudo-Frobenius set of $\langle 3, 5 \rangle$ is $\{7\}$. -/
theorem pseudoFrobeniusSet_threeFiveSemigroup : threeFiveSemigroup.pseudoFrobeniusSet = {7} := by
  ext q; rw [Set.mem_singleton_iff]; refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ ?_⟩
  · have hne : threeFiveSemigroup ≠ ⊤ := fun ht ↦ by
      have h1 : (1 : ℕ) ∈ threeFiveSemigroup := ht ▸ trivial
      rw [mem_threeFiveSemigroup_iff] at h1; omega
    have hpos := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet
      isNumericalSemigroup_threeFiveSemigroup hne hq
    have hle := AddSubmonoid.le_numericalFrobenius_of_mem_pseudoFrobeniusSet
      isNumericalSemigroup_threeFiveSemigroup hq
    rw [numericalFrobenius_threeFiveSemigroup] at hle
    have hq_mem := AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hq
    have hnot : q.toNat ∉ threeFiveSemigroup :=
      fun hm ↦ hq_mem.1 q.toNat hm (Int.toNat_of_nonneg hpos.le)
    obtain ⟨t₃, ht₃, hqt₃⟩ := hq_mem.2 3 (by simp) (by decide)
    obtain ⟨t₅, ht₅, hqt₅⟩ := hq_mem.2 5 (by simp) (by decide)
    rw [mem_threeFiveSemigroup_iff] at hnot ht₃ ht₅; omega
  · rw [← numericalFrobenius_threeFiveSemigroup]
    exact AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet
      isNumericalSemigroup_threeFiveSemigroup

/-- The linear functional `(x₀, x₁) ↦ x₀ + x₁` on `Fin 2 → ℚ`. -/
def topSumFunctional : Module.Dual ℚ (Fin 2 → ℚ) where
  toFun x := x 0 + x 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

lemma topSumFunctional_def : topSumFunctional =
    { toFun := fun (x : Fin 2 → ℚ) ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring } := rfl

@[simp, grind =]
lemma topSumFunctional_apply (x : Fin 2 → ℚ) : topSumFunctional x = x 0 + x 1 := rfl

/-- The linear functional `(x₀, x₁) ↦ x₀` on `Fin 2 → ℚ`. -/
def diagFstFunctional : Module.Dual ℚ (Fin 2 → ℚ) where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma diagFstFunctional_def : diagFstFunctional =
    { toFun := fun (x : Fin 2 → ℚ) ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
lemma diagFstFunctional_apply (x : Fin 2 → ℚ) : diagFstFunctional x = x 0 := rfl

private lemma rationalCone_top_fin2_nonneg {v : Fin 2 → ℚ}
    (hv : v ∈ rationalCone (⊤ : AddSubmonoid (Fin 2 → ℕ))) : 0 ≤ v 0 ∧ 0 ≤ v 1 :=
  ⟨(isIntegerPolyhedralCone_top 2).nonneg_rationalCone v hv 0,
   (isIntegerPolyhedralCone_top 2).nonneg_rationalCone v hv 1⟩

private lemma rationalCone_diagCone_ineq {v : Fin 2 → ℚ} (hv : v ∈ rationalCone diagCone) :
    0 ≤ v 1 ∧ v 1 ≤ v 0 := by
  rw [rationalCone_def] at hv; induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨Nat.cast_nonneg (x 1), Nat.cast_le.mpr (mem_diagCone_iff.mp hx)⟩
  | zero => exact ⟨le_rfl, le_rfl⟩
  | add _ _ _ _ ih1 ih2 => exact ⟨add_nonneg ih1.1 ih2.1, add_le_add ih1.2 ih2.2⟩
  | smul c _ _ ih => exact ⟨mul_nonneg c.2 ih.1, mul_le_mul_of_nonneg_left ih.2 c.2⟩

private lemma latticePoints_ray_fin2 {v : Fin 2 → ℕ} (hv : v 0 = 1 ∨ v 1 = 1) :
    (ℚ ∙₊ natToRat 2 v).latticePoints (natToRat 2) = AddSubmonoid.closure {v} := by
  ext x; rw [PointedCone.mem_latticePoints, PointedCone.mem_hull_singleton,
    AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨r, -, hr⟩; rcases hv with h0 | h1
    · refine ⟨x 0, ?_⟩; ext i; have hi := congrFun hr i
      simp only [natToRat_apply, Pi.smul_apply, smul_eq_mul,
        (by simpa [h0] using congrFun hr 0 : r = (x 0 : ℚ))] at hi
      rw [Pi.smul_apply, smul_eq_mul]; exact_mod_cast hi
    · refine ⟨x 1, ?_⟩; ext i; have hi := congrFun hr i
      simp only [natToRat_apply, Pi.smul_apply, smul_eq_mul,
        (by simpa [h1] using congrFun hr 1 : r = (x 1 : ℚ))] at hi
      rw [Pi.smul_apply, smul_eq_mul]; exact_mod_cast hi
  · rintro ⟨n, rfl⟩; exact ⟨(n : ℚ), Nat.cast_nonneg n, by ext i; simp⟩

/-- The extremal rays of the nonnegative orthant `⊤ : AddSubmonoid (Fin 2 → ℕ)` are the coordinate
axes generated by `(1, 0)` and `(0, 1)`. -/
theorem isExtremalRay_top_fin2_iff {τ : AddSubmonoid (Fin 2 → ℕ)} :
    IsExtremalRay (⊤ : AddSubmonoid (Fin 2 → ℕ)) τ ↔
      τ = AddSubmonoid.closure {![1, 0]} ∨ τ = AddSubmonoid.closure {![0, 1]} := by
  constructor
  · intro hτ; let G : Finset (Fin 2 → ℕ) := {![1, 0], ![0, 1]}
    have htop : (⊤ : AddSubmonoid (Fin 2 → ℕ)) = (PointedCone.hull ℚ (↑(G.image (natToRat 2)) :
        Set (Fin 2 → ℚ))).latticePoints (natToRat 2) := by
      rw [eq_comm, eq_top_iff]; intro x _; rw [PointedCone.mem_latticePoints, show natToRat 2 x =
        (x 0 : ℚ) • natToRat 2 ![1, 0] + (x 1 : ℚ) • natToRat 2 ![0, 1] by
          ext i; fin_cases i <;> simp]
      refine Submodule.add_mem _ ?_ ?_ <;> exact PointedCone.smul_mem _ (Nat.cast_nonneg _)
        (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [G]))))
    rw [htop] at hτ; obtain ⟨g, hg, hgτ⟩ := exists_mem_finset_mem_extremalRay_of_hull G hτ
    have hC := isIntegerPolyhedralCone_of_hull_nat G
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg; rcases hg with rfl | rfl
    · exact Or.inl (eq_closure_of_isExtremalRay_mem_coord0_one hC hτ hgτ rfl)
    · right; obtain ⟨n, hn⟩ := (mem_extremalRay_iff hC hτ).mp hgτ
      rw [← closure_singleton_rayGenerator hC hτ, show rayGenerator hC hτ = ![0, 1] by
        simpa [Nat.eq_one_of_mul_eq_one_right (by simpa using (congrFun hn 1).symm)] using hn.symm]
  · rintro (rfl | rfl)
    · exact ⟨natToRat 2 ![1, 0], ne_of_apply_ne (fun f ↦ f 0) (by simp),
        isFaceOf_ray_of_dual ![1, 0] trivial (coordDual 1) (by simp [coordDual])
          (fun x hx ↦ (rationalCone_top_fin2_nonneg hx).2) fun x hx hx1 ↦
          PointedCone.mem_hull_singleton.mpr ⟨x 0, (rationalCone_top_fin2_nonneg hx).1,
            by ext i; fin_cases i <;> simp [show x 1 = 0 by exact hx1]⟩,
        (latticePoints_ray_fin2 (Or.inl rfl)).symm⟩
    · exact ⟨natToRat 2 ![0, 1], ne_of_apply_ne (fun f ↦ f 1) (by simp),
        isFaceOf_ray_of_dual ![0, 1] trivial (coordDual 0) (by simp [coordDual])
          (fun x hx ↦ (rationalCone_top_fin2_nonneg hx).1) fun x hx hx0 ↦
          PointedCone.mem_hull_singleton.mpr ⟨x 1, (rationalCone_top_fin2_nonneg hx).2,
            by ext i; fin_cases i <;> simp [show x 0 = 0 by exact hx0]⟩,
        (latticePoints_ray_fin2 (Or.inr rfl)).symm⟩

/-- `topSumFunctional` (`x₀ + x₁`) is the axial functional of `⊤ : AddSubmonoid (Fin 2 → ℕ)`. -/
theorem isAxialFunctional_topSumFunctional :
    IsAxialFunctional (⊤ : AddSubmonoid (Fin 2 → ℕ)) (isIntegerPolyhedralCone_top 2)
      topSumFunctional := by
  intro τ hτ; rcases isExtremalRay_top_fin2_iff.mp hτ with rfl | rfl <;>
    · rw [← (rayGenerator_eq_of_closure_eq (isIntegerPolyhedralCone_top 2) hτ (by decide) rfl)]
      norm_num

/-- The extremal rays of `diagCone` are the rays generated by `(1, 0)` and `(1, 1)`. -/
theorem isExtremalRay_diagCone_iff {τ : AddSubmonoid (Fin 2 → ℕ)} :
    IsExtremalRay diagCone τ ↔
      τ = AddSubmonoid.closure {![1, 0]} ∨ τ = AddSubmonoid.closure {![1, 1]} := by
  constructor
  · intro hτ; let G : Finset (Fin 2 → ℕ) := {![1, 0], ![1, 1]}
    have hdiag : diagCone = (PointedCone.hull ℚ (↑(G.image (natToRat 2)) :
        Set (Fin 2 → ℚ))).latticePoints (natToRat 2) := by rw [diagCone_def]; simp [G]
    rw [hdiag] at hτ; obtain ⟨g, hg, hgτ⟩ := exists_mem_finset_mem_extremalRay_of_hull G hτ
    have hC := isIntegerPolyhedralCone_of_hull_nat G
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg; rcases hg with rfl | rfl
    · exact Or.inl (eq_closure_of_isExtremalRay_mem_coord0_one hC hτ hgτ rfl)
    · exact Or.inr (eq_closure_of_isExtremalRay_mem_coord0_one hC hτ hgτ rfl)
  · rintro (rfl | rfl)
    · exact ⟨natToRat 2 ![1, 0], ne_of_apply_ne (fun f ↦ f 0) (by simp),
        isFaceOf_ray_of_dual ![1, 0] (by simp) (coordDual 1) (by simp [coordDual])
          (fun x hx ↦ (rationalCone_diagCone_ineq hx).1) fun x hx hx1 ↦
          PointedCone.mem_hull_singleton.mpr ⟨x 0,
            (rationalCone_diagCone_ineq hx).1.trans (rationalCone_diagCone_ineq hx).2,
            by ext i; fin_cases i <;> simp [show x 1 = 0 by exact hx1]⟩,
        (latticePoints_ray_fin2 (Or.inl rfl)).symm⟩
    · exact ⟨natToRat 2 ![1, 1], ne_of_apply_ne (fun f ↦ f 0) (by simp),
        isFaceOf_ray_of_dual ![1, 1] (by simp) diffDual (by simp [diffDual])
          (fun x hx ↦ sub_nonneg.mpr (rationalCone_diagCone_ineq hx).2) fun x hx hsub ↦
          PointedCone.mem_hull_singleton.mpr ⟨x 1, (rationalCone_diagCone_ineq hx).1,
            by ext i; fin_cases i <;> simp [show x 0 = x 1 by
              have hs : x 0 - x 1 = 0 := hsub; linarith]⟩,
        (latticePoints_ray_fin2 (Or.inl rfl)).symm⟩

/-- `diagFstFunctional` (`x₀`) is the axial functional of `diagCone`. -/
theorem isAxialFunctional_diagFstFunctional :
    IsAxialFunctional diagCone isIntegerPolyhedralCone_diagCone diagFstFunctional := by
  intro τ hτ; rcases isExtremalRay_diagCone_iff.mp hτ with rfl | rfl <;>
    · rw [← (rayGenerator_eq_of_closure_eq isIntegerPolyhedralCone_diagCone hτ (by decide) rfl)]
      norm_num

/-- The idemaxial `ℕ²`-semigroup `{x ∈ ℕ² | x₀ + x₁ ∈ ⟨3, 5⟩}` on the full orthant. -/
noncomputable def figureTwoOrthantSemigroup : AddSubmonoid (Fin 2 → ℕ) :=
  idemaxialSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) (isIntegerPolyhedralCone_top 2)
    isAxialFunctional_topSumFunctional threeFiveSemigroup

lemma figureTwoOrthantSemigroup_def : figureTwoOrthantSemigroup =
    idemaxialSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) (isIntegerPolyhedralCone_top 2)
      isAxialFunctional_topSumFunctional threeFiveSemigroup := rfl

@[simp, grind =]
theorem mem_figureTwoOrthantSemigroup_iff {x : Fin 2 → ℕ} :
    x ∈ figureTwoOrthantSemigroup ↔ x 0 + x 1 ∈ threeFiveSemigroup := by
  rw [figureTwoOrthantSemigroup_def, mem_idemaxialSemigroup_iff]
  simp only [AddSubmonoid.mem_top, true_and, topSumFunctional_apply, natToRat_apply,
    numericalFrobenius_threeFiveSemigroup, Int.cast_ofNat]
  refine ⟨?_, fun hx ↦ Or.inl ⟨x 0 + x 1, hx, by push_cast; rfl⟩⟩; rintro (⟨s, hs, hsum⟩ | hgt)
  · exact (by exact_mod_cast hsum : x 0 + x 1 = s) ▸ hs
  · have hgt' : 7 < x 0 + x 1 := by exact_mod_cast hgt
    exact mem_threeFiveSemigroup_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- `figureTwoOrthantSemigroup` is an idemaxial `C`-semigroup on `⊤ : AddSubmonoid (Fin 2 → ℕ)`. -/
theorem isIdemaxialCSemigroup_figureTwoOrthantSemigroup :
    IsIdemaxialCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) topSumFunctional
      figureTwoOrthantSemigroup :=
  ⟨isIntegerPolyhedralCone_top 2, isAxialFunctional_topSumFunctional, threeFiveSemigroup,
    isNumericalSemigroup_threeFiveSemigroup,
    ⟨AddSubmonoid.closure {![1, 0]}, isExtremalRay_top_fin2_iff.mpr (Or.inl rfl)⟩, rfl⟩

/-- The idemaxial `diagCone`-semigroup `{x ∈ diagCone | x₀ ∈ ⟨3, 5⟩}` on the cone spanned by
`(1, 0)` and `(1, 1)`. -/
noncomputable def figureTwoDiagSemigroup : AddSubmonoid (Fin 2 → ℕ) :=
  idemaxialSemigroup diagCone isIntegerPolyhedralCone_diagCone
    isAxialFunctional_diagFstFunctional threeFiveSemigroup

lemma figureTwoDiagSemigroup_def : figureTwoDiagSemigroup =
    idemaxialSemigroup diagCone isIntegerPolyhedralCone_diagCone
      isAxialFunctional_diagFstFunctional threeFiveSemigroup := rfl

@[simp, grind =]
theorem mem_figureTwoDiagSemigroup_iff {x : Fin 2 → ℕ} :
    x ∈ figureTwoDiagSemigroup ↔ x 1 ≤ x 0 ∧ x 0 ∈ threeFiveSemigroup := by
  rw [figureTwoDiagSemigroup_def, mem_idemaxialSemigroup_iff, mem_diagCone_iff]
  simp only [diagFstFunctional_apply, natToRat_apply, numericalFrobenius_threeFiveSemigroup,
    Int.cast_ofNat]
  refine and_congr_right fun _ ↦ ⟨?_, fun hx ↦ Or.inl ⟨x 0, hx, rfl⟩⟩; rintro (⟨s, hs, h0⟩ | hgt)
  · exact (Nat.cast_injective h0) ▸ hs
  · have hgt' : 7 < x 0 := by exact_mod_cast hgt
    exact mem_threeFiveSemigroup_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- `figureTwoDiagSemigroup` is an idemaxial `C`-semigroup on `diagCone`. -/
theorem isIdemaxialCSemigroup_figureTwoDiagSemigroup :
    IsIdemaxialCSemigroup diagCone diagFstFunctional figureTwoDiagSemigroup :=
  ⟨isIntegerPolyhedralCone_diagCone, isAxialFunctional_diagFstFunctional, threeFiveSemigroup,
    isNumericalSemigroup_threeFiveSemigroup,
    ⟨AddSubmonoid.closure {![1, 0]}, isExtremalRay_diagCone_iff.mpr (Or.inl rfl)⟩, rfl⟩

/-- Under existential quantification over `y ∈ π₇`, the inner-product condition `x · y > 0` holds at
the gap `(1, 0) ∉ figureTwoOrthantSemigroup` via `y = (7, 0)`. -/
theorem dot_product_existential_discrepancy_figureTwo :
    (∃ y ∈ axialHyperplane topSumFunctional 7,
        0 < ∑ i : Fin 2, ((![1, 0] : Fin 2 → ℕ) i : ℚ) * y i) ∧
      1 ∉ threeFiveSemigroup ∧ ![1, 0] ∉ figureTwoOrthantSemigroup := by
  refine ⟨⟨![7, 0], by rw [mem_axialHyperplane_iff, topSumFunctional_apply]; norm_num,
    by rw [Fin.sum_univ_two]; norm_num⟩, by rw [mem_threeFiveSemigroup_iff]; omega, ?_⟩
  rw [mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd]; omega

/-- Under universal quantification over `y ∈ π₇`, the inner-product condition `x · y > 0` fails at
`(8, 0) ∈ figureTwoOrthantSemigroup` via `y = (-1, 8)`. -/
theorem dot_product_universal_discrepancy_figureTwo :
    (¬ ∀ y ∈ axialHyperplane topSumFunctional 7,
        0 < ∑ i : Fin 2, ((![8, 0] : Fin 2 → ℕ) i : ℚ) * y i) ∧
      8 ∈ threeFiveSemigroup ∧ ![8, 0] ∈ figureTwoOrthantSemigroup := by
  refine ⟨fun h ↦ ?_, mem_threeFiveSemigroup_iff.mpr (by decide), ?_⟩
  · have hpos := h ![-1, 8] (by rw [mem_axialHyperplane_iff, topSumFunctional_apply]; norm_num)
    rw [Fin.sum_univ_two] at hpos; simp at hpos; norm_num at hpos
  · rw [mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff]; decide

end FigureTwo

/-! ### Frobenius Hyperplane Bounds for Idemaxial $\mathcal{C}$-Semigroups -/

section FrobeniusBounds

private lemma two_le_numericalMultiplicity_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 2 ≤ S.numericalMultiplicity := by
  have hp := AddSubmonoid.numericalMultiplicity_pos hS
  have hm := AddSubmonoid.numericalMultiplicity_mem hS; by_contra! hl
  refine hne (top_unique fun n _ ↦ ?_)
  have h1 := S.nsmul_mem ((by omega : S.numericalMultiplicity = 1) ▸ hm) n
  simp only [smul_eq_mul, mul_one] at h1; exact h1

private lemma numericalMultiplicity_le_numericalConductor_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalMultiplicity ≤ S.numericalConductor :=
  AddSubmonoid.numericalMultiplicity_le (AddSubmonoid.mem_of_numericalConductor_le hS le_rfl)
    (Nat.pos_of_ne_zero ((AddSubmonoid.numericalConductor_eq_zero_iff hS).not.mpr hne))

private lemma ne_top_of_mem_gapSet_idemaxial {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {α : Module.Dual ℚ (Fin p → ℚ)}
    {hα : IsAxialFunctional C hC α} {S₀ : AddSubmonoid ℕ} {f : Fin p → ℕ}
    (hf : f ∈ gapSet C (idemaxialSemigroup C hC hα S₀)) : S₀ ≠ ⊤ := by
  rintro rfl; obtain ⟨hfC, hfS⟩ := mem_gapSet_iff.mp hf
  refine hfS (mem_idemaxialSemigroup_iff.mpr ⟨hfC, Or.inr ?_⟩)
  rw [AddSubmonoid.numericalFrobenius_top]; simp only [Int.cast_neg, Int.cast_one]
  linarith [hα.nonneg_of_mem hfC]

private lemma nat_level_eq_numericalFrobenius_of_mem_frobeniusSet {p : ℕ}
    {C τ : AddSubmonoid (Fin p → ℕ)} {hC : IsIntegerPolyhedralCone C}
    {α : Module.Dual ℚ (Fin p → ℚ)} {hα : IsAxialFunctional C hC α}
    {S₀ : AddSubmonoid ℕ} (hS₀ : S₀.IsNumericalSemigroup) (hτ : IsExtremalRay C τ)
    {f : Fin p → ℕ} (hf : f ∈ frobeniusSet C (idemaxialSemigroup C hC hα S₀))
    {n : ℕ} (hn : α (natToRat p f) = (n : ℚ)) : (n : ℤ) = S₀.numericalFrobenius := by
  obtain ⟨hf_gap, hf_max⟩ := mem_frobeniusSet_iff.mp hf
  obtain ⟨hfC, hfS⟩ := mem_gapSet_iff.mp hf_gap; have hne := ne_top_of_mem_gapSet_idemaxial hf_gap
  have hF₀_int := Int.toNat_of_nonneg (AddSubmonoid.numericalFrobenius_nonneg hS₀ hne)
  let F₀ := S₀.numericalFrobenius.toNat
  have hF₀_not := AddSubmonoid.numericalFrobenius_toNat_notMem hS₀ hne
  have hn_le : n ≤ F₀ := by by_contra! hgt; exact hfS (mem_idemaxialSemigroup_iff.mpr
    ⟨hfC, Or.inl ⟨n, AddSubmonoid.mem_of_numericalFrobenius_lt hS₀ (by omega), hn⟩⟩)
  let v := rayGenerator hC hτ; have hvC := rayGenerator_mem_cone hC hτ; let f' := f + (F₀ - n) • v
  have hα_f' : α (natToRat p f') = (F₀ : ℚ) := by
    dsimp only [f']
    rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, hα.apply_rayGenerator hτ, mul_one, hn]
    exact_mod_cast (by omega : n + (F₀ - n) = F₀)
  have hf'_notS : f' ∉ idemaxialSemigroup C hC hα S₀ := by
    rintro ⟨-, (⟨t, ht, ht_eq⟩ | ht_gt)⟩
    · rw [hα_f'] at ht_eq
      have h_eq : t = S₀.numericalFrobenius.toNat := (Nat.cast_injective ht_eq).symm
      exact hF₀_not (h_eq ▸ ht)
    · rw [hα_f'] at ht_gt; have : S₀.numericalFrobenius < (F₀ : ℤ) := by exact_mod_cast ht_gt
      omega
  have hf'_eq := hf_max f' (mem_gapSet_iff.mpr ⟨C.add_mem hfC (C.nsmul_mem hvC _), hf'_notS⟩)
    (semigroupLE_iff.mpr ⟨(F₀ - n) • v, C.nsmul_mem hvC (F₀ - n), rfl⟩)
  have hα_eq := congrArg (fun x ↦ α (natToRat p x)) hf'_eq
  rw [hα_f', hn] at hα_eq; have hFn : F₀ = n := Nat.cast_injective hα_eq; omega

/-- Every Frobenius element `x ∈ frobeniusSet C S` of an idemaxial `C`-semigroup satisfies the
hyperplane slab inequality `c_i - m_i ≤ α(x) ≤ c_i`. -/
theorem IsIdemaxialCSemigroup.frobeniusSet_subset_slab {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)} (hτ : IsExtremalRay C τ) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    frobeniusSet C S ⊆
      {x ∈ gapSet C S |
        ((S_i.numericalConductor : ℚ) - (S_i.numericalMultiplicity : ℚ)) ≤ α (natToRat p x) ∧
        α (natToRat p x) ≤ (S_i.numericalConductor : ℚ)} := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS; dsimp only; intro f hf
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  obtain ⟨hf_gap, hf_max⟩ := mem_frobeniusSet_iff.mp hf
  obtain ⟨hfC, hfS⟩ := mem_gapSet_iff.mp hf_gap; have hne := ne_top_of_mem_gapSet_idemaxial hf_gap
  have hadd1 := AddSubmonoid.numericalFrobenius_add_one S₀
  have hm2 : (2 : ℚ) ≤ (S₀.numericalMultiplicity : ℚ) := by
    exact_mod_cast two_le_numericalMultiplicity_of_ne_top hS₀ hne
  have hle_frob : α (natToRat p f) ≤ (S₀.numericalFrobenius : ℚ) := by
    by_contra! hgt; exact hfS (mem_idemaxialSemigroup_iff.mpr ⟨hfC, Or.inr hgt⟩)
  let v := rayGenerator hC hτ; have hvC := rayGenerator_mem_cone hC hτ
  have hfv_memS : f + v ∈ idemaxialSemigroup C hC hα S₀ := by
    by_contra hfv_not
    have hfv_eq := hf_max (f + v) (mem_gapSet_iff.mpr ⟨C.add_mem hfC hvC, hfv_not⟩)
      (semigroupLE_iff.mpr ⟨v, hvC, rfl⟩)
    exact rayGenerator_ne_zero hC hτ (funext fun i ↦ by
      have hi : f i + v i = f i := congrFun hfv_eq i
      change rayGenerator hC hτ i = 0; dsimp [v] at hi; omega)
  have hα_fv : α (natToRat p (f + v)) = α (natToRat p f) + 1 := by
    rw [map_add, map_add, hα.apply_rayGenerator hτ]
  refine ⟨hf_gap, ?_, hle_frob.trans (by exact_mod_cast (by omega : S₀.numericalFrobenius ≤ _))⟩
  obtain ⟨-, (⟨s, -, hfv_s⟩ | hfv_gt)⟩ := mem_idemaxialSemigroup_iff.mp hfv_memS
  · have hf_nn := hα.nonneg_of_mem hfC
    have hs_pos : 1 ≤ s := by exact_mod_cast (by linarith : (1 : ℚ) ≤ (s : ℚ))
    have hα_f : α (natToRat p f) = ((s - 1 : ℕ) : ℚ) := by
      have hsn : (s : ℚ) = ((s - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (by omega : s = s - 1 + 1)
      linarith
    have hfn := nat_level_eq_numericalFrobenius_of_mem_frobeniusSet hS₀ hτ hf hα_f
    have hsub : ((s - 1 : ℕ) : ℚ) = (S₀.numericalConductor : ℚ) - 1 := by
      exact_mod_cast (by omega : ((s - 1 : ℕ) : ℤ) = (S₀.numericalConductor : ℤ) - 1)
    linarith
  · have hsub : (S₀.numericalFrobenius : ℚ) = (S₀.numericalConductor : ℚ) - 1 := by
      exact_mod_cast (by omega : S₀.numericalFrobenius = (S₀.numericalConductor : ℤ) - 1)
    linarith

/-- When `α` takes integer values on `C`, every Frobenius element lies on the Frobenius hyperplane
`α(f) = F(S_i)`. -/
theorem IsIdemaxialCSemigroup.alpha_eq_numericalFrobenius_of_mem_frobeniusSet_of_integral
    {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)}
    (hτ : IsExtremalRay C τ) (hint : ∀ x ∈ C, ∃ n : ℕ, α (natToRat p x) = (n : ℚ))
    {f : Fin p → ℕ} (hf : f ∈ frobeniusSet C S) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    α (natToRat p f) = (S_i.numericalFrobenius : ℚ) := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS; dsimp only
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  obtain ⟨n, hn⟩ := hint f (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet _ _ hf)).1
  rw [hn]; exact_mod_cast nat_level_eq_numericalFrobenius_of_mem_frobeniusSet hS₀ hτ hf hn

/-- When `α` takes integer values on `C`, every Frobenius element `f` is bounded above in the cone
order `SemigroupLE C` by a lattice point on the conductor hyperplane `α(y) = c_i`. -/
theorem IsIdemaxialCSemigroup.exists_cone_ge_conductor_of_integral {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)}
    (hτ : IsExtremalRay C τ) (hint : ∀ x ∈ C, ∃ n : ℕ, α (natToRat p x) = (n : ℚ))
    {f : Fin p → ℕ} (hf : f ∈ frobeniusSet C S) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    ∃ y ∈ C, α (natToRat p y) = (S_i.numericalConductor : ℚ) ∧ SemigroupLE C f y := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS; dsimp only
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  have hfC := (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet _ _ hf)).1
  obtain ⟨n, hn⟩ := hint f hfC
  have hfn := nat_level_eq_numericalFrobenius_of_mem_frobeniusSet hS₀ hτ hf hn
  let v := rayGenerator hC hτ; have hvC := rayGenerator_mem_cone hC hτ
  refine ⟨f + v, C.add_mem hfC hvC, ?_, semigroupLE_iff.mpr ⟨v, hvC, rfl⟩⟩
  rw [map_add, map_add, hn, hα.apply_rayGenerator hτ]
  have hadd := AddSubmonoid.numericalFrobenius_add_one S₀
  exact_mod_cast (by omega : (n : ℤ) + 1 = S₀.numericalConductor)

/-- When `α` is integral on `C` and nonzero elements of `C` peel off a degree-`1` element in the
cone order `SemigroupLE C`, every Frobenius element `f` lies between lattice points on the
hyperplanes `α(z) = c_i - m_i` and `α(y) = c_i` with respect to `SemigroupLE C`. -/
theorem IsIdemaxialCSemigroup.exists_cone_bounds_of_unitStep {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)}
    (hτ : IsExtremalRay C τ) (hint : ∀ x ∈ C, ∃ n : ℕ, α (natToRat p x) = (n : ℚ))
    (hstep : ∀ x ∈ C, 1 ≤ α (natToRat p x) → ∃ v ∈ C, α (natToRat p v) = 1 ∧ SemigroupLE C v x)
    {f : Fin p → ℕ} (hf : f ∈ frobeniusSet C S) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    (∃ z ∈ C, α (natToRat p z) = (S_i.numericalConductor : ℚ) - (S_i.numericalMultiplicity : ℚ) ∧
        SemigroupLE C z f) ∧
      (∃ y ∈ C, α (natToRat p y) = (S_i.numericalConductor : ℚ) ∧ SemigroupLE C f y) := by
  intro S_i; refine ⟨?_, hS.exists_cone_ge_conductor_of_integral hτ hint hf⟩
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS; dsimp only [S_i]
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  obtain ⟨hf_gap, -⟩ := mem_frobeniusSet_iff.mp hf; obtain ⟨hfC, -⟩ := mem_gapSet_iff.mp hf_gap
  obtain ⟨n, hn⟩ := hint f hfC
  have hfn := nat_level_eq_numericalFrobenius_of_mem_frobeniusSet hS₀ hτ hf hn
  have hne := ne_top_of_mem_gapSet_idemaxial hf_gap
  have hm2 := two_le_numericalMultiplicity_of_ne_top hS₀ hne
  have hmc := numericalMultiplicity_le_numericalConductor_of_ne_top hS₀ hne
  have hadd1 := AddSubmonoid.numericalFrobenius_add_one S₀
  have hf_val : α (natToRat p f) = ((S₀.numericalConductor - 1 : ℕ) : ℚ) := by
    rw [hn]; exact_mod_cast (by omega : (n : ℤ) = (S₀.numericalConductor - 1 : ℕ))
  let target : ℕ := S₀.numericalConductor - S₀.numericalMultiplicity
  have hpeel : ∀ k : ℕ, ∀ x ∈ C, α (natToRat p x) = ((k + target : ℕ) : ℚ) →
      ∃ z ∈ C, α (natToRat p z) = (target : ℚ) ∧ SemigroupLE C z x := fun k ↦ by
    induction k with
    | zero => intro x hx hx_val; exact ⟨x, hx, by simpa using hx_val, SemigroupLE.refl C x⟩
    | succ k ih =>
      intro x hx hx_val; obtain ⟨v, hvC, hv1, hvx⟩ := hstep x hx
        (hx_val ▸ by exact_mod_cast (by omega : 1 ≤ k + 1 + target))
      obtain ⟨w, hwC, hwx⟩ := semigroupLE_iff.mp hvx
      have hw_val : α (natToRat p w) = ((k + target : ℕ) : ℚ) := by
        have hadd_x := congrArg (fun u ↦ α (natToRat p u)) hwx
        rw [map_add, map_add, hv1, hx_val] at hadd_x; push_cast at hadd_x ⊢; linarith
      obtain ⟨z, hzC, hz_val, hzw⟩ := ih w hwC hw_val
      exact ⟨z, hzC, hz_val, hzw.trans (semigroupLE_iff.mpr ⟨v, hvC, by rw [add_comm, hwx]⟩)⟩
  obtain ⟨z, hzC, hz_val, hzf⟩ := hpeel (S₀.numericalMultiplicity - 1) f hfC
    ((by omega : S₀.numericalConductor - 1 = (S₀.numericalMultiplicity - 1) + target) ▸ hf_val)
  exact ⟨z, hzC, by rw [hz_val, Nat.cast_sub hmc], hzf⟩

/-- Both lower and upper cone-order hyperplane bounds hold for `figureTwoOrthantSemigroup`. -/
theorem exists_cone_bounds_figureTwoOrthant {f : Fin 2 → ℕ}
    (hf : f ∈ frobeniusSet (⊤ : AddSubmonoid (Fin 2 → ℕ)) figureTwoOrthantSemigroup) :
    let S_i := rayNumericalSemigroup figureTwoOrthantSemigroup (isIntegerPolyhedralCone_top 2)
      (isExtremalRay_top_fin2_iff.mpr (Or.inl rfl))
    (∃ z : Fin 2 → ℕ, topSumFunctional (natToRat 2 z) =
        (S_i.numericalConductor : ℚ) - (S_i.numericalMultiplicity : ℚ) ∧
        SemigroupLE (⊤ : AddSubmonoid (Fin 2 → ℕ)) z f) ∧
      (∃ y : Fin 2 → ℕ, topSumFunctional (natToRat 2 y) = (S_i.numericalConductor : ℚ) ∧
        SemigroupLE (⊤ : AddSubmonoid (Fin 2 → ℕ)) f y) := by
  have hb := isIdemaxialCSemigroup_figureTwoOrthantSemigroup.exists_cone_bounds_of_unitStep
    (isExtremalRay_top_fin2_iff.mpr (Or.inl rfl)) (fun x _ ↦ ⟨x 0 + x 1, by simp⟩) (fun x _ hx ↦ by
      have hpos : 1 ≤ x 0 + x 1 := by
        simp only [topSumFunctional_apply, natToRat_apply] at hx; exact_mod_cast hx
      by_cases hx0 : 0 < x 0
      · exact ⟨![1, 0], trivial, by simp, semigroupLE_iff.mpr ⟨![x 0 - 1, x 1], trivial,
          by funext i; fin_cases i <;> (dsimp; omega)⟩⟩
      · exact ⟨![0, 1], trivial, by simp, semigroupLE_iff.mpr ⟨![x 0, x 1 - 1], trivial,
          by funext i; fin_cases i <;> (dsimp; omega)⟩⟩) hf
  exact ⟨⟨hb.1.choose, hb.1.choose_spec.2⟩, ⟨hb.2.choose, hb.2.choose_spec.2⟩⟩

/-- Both lower and upper cone-order hyperplane bounds hold for `figureTwoDiagSemigroup`. -/
theorem exists_cone_bounds_figureTwoDiag {f : Fin 2 → ℕ}
    (hf : f ∈ frobeniusSet diagCone figureTwoDiagSemigroup) :
    let S_i := rayNumericalSemigroup figureTwoDiagSemigroup isIntegerPolyhedralCone_diagCone
      (isExtremalRay_diagCone_iff.mpr (Or.inl rfl))
    (∃ z ∈ diagCone, diagFstFunctional (natToRat 2 z) =
        (S_i.numericalConductor : ℚ) - (S_i.numericalMultiplicity : ℚ) ∧
        SemigroupLE diagCone z f) ∧
      (∃ y ∈ diagCone, diagFstFunctional (natToRat 2 y) = (S_i.numericalConductor : ℚ) ∧
        SemigroupLE diagCone f y) := by
  refine isIdemaxialCSemigroup_figureTwoDiagSemigroup.exists_cone_bounds_of_unitStep
    (isExtremalRay_diagCone_iff.mpr (Or.inl rfl)) (fun x _ ↦ ⟨x 0, by simp⟩) (fun x hx hx1 ↦ ?_) hf
  rw [mem_diagCone_iff] at hx; have hx0 : 1 ≤ x 0 := by
    simp only [diagFstFunctional_apply, natToRat_apply] at hx1; exact_mod_cast hx1
  by_cases hlt : x 1 < x 0
  · exact ⟨![1, 0], by simp, by simp, semigroupLE_iff.mpr ⟨![x 0 - 1, x 1],
      mem_diagCone_iff.mpr (by simp; omega), by funext i; fin_cases i <;> (dsimp; omega)⟩⟩
  · exact ⟨![1, 1], by simp, by simp, semigroupLE_iff.mpr ⟨![x 0 - 1, x 1 - 1],
      mem_diagCone_iff.mpr (by simp; omega), by funext i; fin_cases i <;> (dsimp; omega)⟩⟩

/-- On `figureTwoOrthantSemigroup`, the Frobenius element `(7, 0)` is comparable in the semigroup
order `SemigroupLE S` neither to any lattice point of weight `8 - 3 = 5` nor to any lattice point
of weight `8`. -/
theorem figureTwoOrthant_semigroupLE_counterexample :
    ![7, 0] ∈ frobeniusSet (⊤ : AddSubmonoid (Fin 2 → ℕ)) figureTwoOrthantSemigroup ∧
      (¬ ∃ z : Fin 2 → ℕ, topSumFunctional (natToRat 2 z) = 5 ∧
        SemigroupLE figureTwoOrthantSemigroup z ![7, 0]) ∧
      (¬ ∃ y : Fin 2 → ℕ, topSumFunctional (natToRat 2 y) = 8 ∧
        SemigroupLE figureTwoOrthantSemigroup ![7, 0] y) := by
  refine ⟨mem_frobeniusSet_iff.mpr ⟨?_, fun y hy hle ↦ ?_⟩, ?_, ?_⟩
  · rw [mem_gapSet_iff, mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff]; simp
  · obtain ⟨-, hyS⟩ := mem_gapSet_iff.mp hy
    rw [mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff] at hyS
    obtain ⟨c, -, hsum⟩ := semigroupLE_iff.mp hle
    have h0 : 7 + c 0 = y 0 := by simpa using congrFun hsum 0
    have h1 : 0 + c 1 = y 1 := by simpa using congrFun hsum 1
    ext i; fin_cases i <;> simp <;> omega
  · rintro ⟨z, hz5, s, hs, hsum⟩
    have hz_nat : z 0 + z 1 = 5 := by exact_mod_cast (by simpa using hz5 : (z 0 : ℚ) + z 1 = 5)
    have h0 : z 0 + s 0 = 7 := by simpa using congrFun hsum 0
    have h1 : z 1 + s 1 = 0 := by simpa using congrFun hsum 1
    rw [mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff] at hs; omega
  · rintro ⟨y, hy8, s, hs, hsum⟩
    have hy_nat : y 0 + y 1 = 8 := by exact_mod_cast (by simpa using hy8 : (y 0 : ℚ) + y 1 = 8)
    have h0 : 7 + s 0 = y 0 := by simpa using congrFun hsum 0
    have h1 : 0 + s 1 = y 1 := by simpa using congrFun hsum 1
    rw [mem_figureTwoOrthantSemigroup_iff, mem_threeFiveSemigroup_iff] at hs; omega

private lemma reeve_hull_ineqs {w : Fin 5 → ℚ}
    (hw : w ∈ PointedCone.hull ℚ (↑(({![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0],
      ![1, 0, 0, 1, 0], ![1, 1, 1, 1, 4]} : Finset (Fin 5 → ℕ)).image (natToRat 5)) :
      Set (Fin 5 → ℚ))) :
    2 * (w 1 + w 2 + w 3) ≤ 2 * w 0 + w 4 ∧ w 4 ≤ 4 * w 1 ∧ w 4 ≤ 4 * w 2 ∧ w 4 ≤ 4 * w 3 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> norm_num
  | zero => simp
  | add x y _ _ ih1 ih2 =>
    exact ⟨by simp; linarith [ih1.1, ih2.1], by simp; linarith [ih1.2.1, ih2.2.1],
      by simp; linarith [ih1.2.2.1, ih2.2.2.1], by simp; linarith [ih1.2.2.2, ih2.2.2.2]⟩
  | smul c x _ ih =>
    change 2 * ((c : ℚ) * x 1 + (c : ℚ) * x 2 + (c : ℚ) * x 3) ≤ 2 * ((c : ℚ) * x 0) +
      (c : ℚ) * x 4 ∧ (c : ℚ) * x 4 ≤ 4 * ((c : ℚ) * x 1) ∧ (c : ℚ) * x 4 ≤ 4 * ((c : ℚ) * x 2) ∧
      (c : ℚ) * x 4 ≤ 4 * ((c : ℚ) * x 3)
    exact ⟨by nlinarith [c.2, ih.1], by nlinarith [c.2, ih.2.1],
      by nlinarith [c.2, ih.2.2.1], by nlinarith [c.2, ih.2.2.2]⟩

/-- Counterexample in `Fin 5 → ℕ` showing that even for an integral axial functional `α`,
`f ∈ frobeniusSet C S` need not admit `z ∈ C` with `α z = c_i - m_i` and `SemigroupLE C z f`. -/
theorem exists_integral_not_exists_cone_le_sub_multiplicity :
    ∃ (C S : AddSubmonoid (Fin 5 → ℕ)) (α : Module.Dual ℚ (Fin 5 → ℚ))
      (hS : IsIdemaxialCSemigroup C α S) (τ : AddSubmonoid (Fin 5 → ℕ))
      (hτ : IsExtremalRay C τ),
      (∀ x ∈ C, ∃ n : ℕ, α (natToRat 5 x) = (n : ℚ)) ∧
        ∃ f ∈ frobeniusSet C S,
          let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
          ¬ ∃ z ∈ C, α (natToRat 5 z) =
              (S_i.numericalConductor : ℚ) - (S_i.numericalMultiplicity : ℚ) ∧
              SemigroupLE C z f := by
  let v₁ : Fin 5 → ℕ := ![1, 0, 0, 0, 0]; let v₂ : Fin 5 → ℕ := ![1, 1, 0, 0, 0]
  let v₃ : Fin 5 → ℕ := ![1, 0, 1, 0, 0]; let v₄ : Fin 5 → ℕ := ![1, 0, 0, 1, 0]
  let v₅ : Fin 5 → ℕ := ![1, 1, 1, 1, 4]; let G : Finset (Fin 5 → ℕ) := {v₁, v₂, v₃, v₄, v₅}
  let σ := PointedCone.hull ℚ (↑(G.image (natToRat 5)) : Set (Fin 5 → ℚ))
  let C : AddSubmonoid (Fin 5 → ℕ) := σ.latticePoints (natToRat 5)
  have hC : IsIntegerPolyhedralCone C := isIntegerPolyhedralCone_of_hull_nat G
  have hσ_eq := rationalCone_hull_nat_eq G
  have hv_mem : ∀ g ∈ G, natToRat 5 g ∈ σ := fun g hg ↦
    PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem (natToRat 5) hg))
  let α : Module.Dual ℚ (Fin 5 → ℚ) := coordDual 0
  have hcone_ineqs : ∀ x ∈ C, 2 * (x 1 + x 2 + x 3) ≤ 2 * x 0 + x 4 ∧
      x 4 ≤ 4 * x 1 ∧ x 4 ≤ 4 * x 2 ∧ x 4 ≤ 4 * x 3 := fun x hx ↦ by
    obtain ⟨h1, h41, h42, h43⟩ := reeve_hull_ineqs (PointedCone.mem_latticePoints.mp hx)
    simp only [natToRat_apply] at h1 h41 h42 h43
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h41, by exact_mod_cast h42,
      by exact_mod_cast h43⟩
  have hα_zero : ∀ w ∈ rationalCone C, w 0 = 0 → w = 0 := fun w hw hw0 ↦ by
    have hnn := hC.nonneg_rationalCone w hw
    obtain ⟨h1, h41, h42, h43⟩ := reeve_hull_ineqs (hσ_eq ▸ hw)
    ext i; fin_cases i <;> simp [hw0, show w 1 = 0 by linarith [hnn 1, hnn 2, hnn 3, hnn 4],
      show w 2 = 0 by linarith [hnn 1, hnn 2, hnn 3, hnn 4],
      show w 3 = 0 by linarith [hnn 1, hnn 2, hnn 3, hnn 4], show w 4 = 0 by linarith [hnn 4]]
  let φ : Module.Dual ℚ (Fin 5 → ℚ) := coordDual 1 + coordDual 2 + coordDual 3 + coordDual 4
  have hface1 : (ℚ ∙₊ natToRat 5 v₁).IsFaceOf (rationalCone C) :=
    isFaceOf_ray_of_dual v₁ (PointedCone.mem_latticePoints.mpr (hv_mem v₁ (by simp [G]))) φ
      (by simp [φ, coordDual, v₁]) (fun x hx ↦ by
        have h := hC.nonneg_rationalCone x hx
        exact add_nonneg (add_nonneg (add_nonneg (h 1) (h 2)) (h 3)) (h 4))
      fun x hx h0 ↦ PointedCone.mem_hull_singleton.mpr ⟨x 0, hC.nonneg_rationalCone x hx 0, by
        have h := hC.nonneg_rationalCone x hx
        have hs : x 1 + x 2 + x 3 + x 4 = 0 := by simpa [φ, coordDual] using h0
        ext i; fin_cases i <;> simp [v₁] <;> linarith [hs, h 1, h 2, h 3, h 4]⟩
  let τ₁ := (ℚ ∙₊ natToRat 5 v₁).latticePoints (natToRat 5)
  have hτ₁ : IsExtremalRay C τ₁ :=
    ⟨natToRat 5 v₁, ne_of_apply_ne (fun x ↦ x 0) (by simp [v₁]), hface1, rfl⟩
  have hα_ax : IsAxialFunctional C hC α := fun τ hτ ↦ by
    obtain ⟨g, hg, hgτ⟩ := exists_mem_finset_mem_extremalRay_of_hull G hτ
    have hg0 : g 0 = 1 := by
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨n, hn⟩ := (mem_extremalRay_iff hC hτ).mp hgτ
    have hn0 : n * rayGenerator hC hτ 0 = 1 := by simpa [hg0] using (congrFun hn 0).symm
    have hn_eq : n = 1 := Nat.eq_one_of_mul_eq_one_right hn0
    simp [α, coordDual, (by nlinarith : rayGenerator hC hτ 0 = 1)]
  let S₀ : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 5} : Set ℕ)
  have hS₀_not3 : ∀ n ∈ S₀, n = 0 ∨ n = 2 ∨ 4 ≤ n := fun n hn ↦
    AddSubmonoid.closure_induction (fun _ hx ↦ by rcases hx with rfl | rfl <;> omega)
      (Or.inl rfl) (fun _ _ _ _ ha hb ↦ by rcases ha with rfl | rfl | ha <;>
        rcases hb with rfl | rfl | hb <;> omega) hn
  have hS₀_ge4 : ∀ n : ℕ, 4 ≤ n → n ∈ S₀ := fun n hn ↦ by
    induction n using Nat.strong_induction_on with | ind k ih =>
      have h2 : (2 : ℕ) ∈ S₀ := AddSubmonoid.subset_closure (by simp)
      rcases (by omega : k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | h6
      · exact S₀.add_mem h2 h2
      · exact AddSubmonoid.subset_closure (by simp)
      · rw [show k = (k - 2) + 2 by omega]; exact S₀.add_mem (ih (k - 2) (by omega) (by omega)) h2
  have hS₀ := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 2 5).mpr (by decide)
  have hS₀_frob : S₀.numericalFrobenius = 3 := by
    change S₀.numericalFrobenius = ((3 : ℕ) : ℤ)
    rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
    exact ⟨fun h ↦ by have := hS₀_not3 3 h; omega, fun k hk ↦ hS₀_ge4 k (by omega)⟩
  have hS₀_cond : S₀.numericalConductor = 4 := by
    have h1 := AddSubmonoid.numericalFrobenius_add_one S₀; rw [hS₀_frob] at h1; omega
  have hS₀_mult : S₀.numericalMultiplicity = 2 := by
    have h2 : (2 : ℕ) ∈ S₀ := AddSubmonoid.subset_closure (by simp)
    refine le_antisymm (AddSubmonoid.numericalMultiplicity_le h2 (by decide)) ?_
    have hp := AddSubmonoid.numericalMultiplicity_pos hS₀
    have hm := hS₀_not3 S₀.numericalMultiplicity (AddSubmonoid.numericalMultiplicity_mem hS₀)
    dsimp only [S₀] at hp hm ⊢; rcases hm with hm | hm | hm <;> omega
  let S := idemaxialSemigroup C hC hα_ax S₀; let f : Fin 5 → ℕ := ![3, 1, 1, 1, 1]
  have hf0 : f 0 = 3 := rfl
  have hfσ : natToRat 5 f ∈ σ := by
    rw [show natToRat 5 f = (1 / 2 : ℚ) • natToRat 5 v₁ + (3 / 4 : ℚ) • natToRat 5 v₂ +
        (3 / 4 : ℚ) • natToRat 5 v₃ + (3 / 4 : ℚ) • natToRat 5 v₄ +
        (1 / 4 : ℚ) • natToRat 5 v₅ by ext i; fin_cases i <;> norm_num [f, v₁, v₂, v₃, v₄, v₅]]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      ?_ ?_) ?_) ?_) ?_ <;> exact PointedCone.smul_mem _ (by norm_num) (hv_mem _ (by simp [G]))
  have hfS : f ∉ S := by
    rintro ⟨-, (⟨s, hs, hs3⟩ | hgt)⟩
    · have hs' : s = 3 := Nat.cast_injective (by simpa [α, coordDual, hf0] using hs3.symm)
      have := hS₀_not3 3 (hs' ▸ hs); omega
    · rw [hS₀_frob] at hgt; simp [α, coordDual, hf0] at hgt
  have hf_frob : f ∈ frobeniusSet C S := by
    refine mem_frobeniusSet_iff.mpr ⟨mem_gapSet_iff.mpr ⟨PointedCone.mem_latticePoints.mpr hfσ,
      hfS⟩, fun y hy hle ↦ ?_⟩
    obtain ⟨hyC, hyS⟩ := mem_gapSet_iff.mp hy; obtain ⟨c, hcC, hfc⟩ := semigroupLE_iff.mp hle
    have hy_le3 : y 0 ≤ 3 := by
      by_contra! hgt; exact hyS (mem_idemaxialSemigroup_iff.mpr ⟨hyC, Or.inr
        (by rw [hS₀_frob]; simpa [α, coordDual] using (by exact_mod_cast hgt : (3 : ℚ) < y 0))⟩)
    have hc0 : c 0 = 0 := by have h0 : f 0 + c 0 = y 0 := congrFun hfc 0; omega
    rw [← hfc, natToRat_injective 5 ((hα_zero (natToRat 5 c) (mem_rationalCone_of_mem hcC)
      (by simp [hc0])).trans (map_zero (natToRat 5)).symm), add_zero]
  refine ⟨C, S, α, ⟨hC, hα_ax, S₀, hS₀, ⟨τ₁, hτ₁⟩, rfl⟩, τ₁, hτ₁,
    fun x _ ↦ ⟨x 0, by simp [α, coordDual]⟩, f, hf_frob, ?_⟩
  dsimp only; rw [rayNumericalSemigroup_idemaxialSemigroup hC hα_ax hS₀ hτ₁, hS₀_cond, hS₀_mult]
  rintro ⟨z, hzC, hz2, a, haC, haz⟩
  have hz0 : z 0 = 2 := by
    have hq : (z 0 : ℚ) = 4 - 2 := by simpa [α, coordDual] using hz2
    exact_mod_cast (by norm_num at hq; exact hq : (z 0 : ℚ) = 2)
  have ha0 : a 0 = 1 := by have h0 : z 0 + a 0 = f 0 := congrFun haz 0; omega
  have h1 : z 1 + a 1 = 1 := congrFun haz 1; have h2 : z 2 + a 2 = 1 := congrFun haz 2
  have h3 : z 3 + a 3 = 1 := congrFun haz 3; have h4 : z 4 + a 4 = 1 := congrFun haz 4
  obtain ⟨ha_sum, ha41, ha42, ha43⟩ := hcone_ineqs a haC
  obtain ⟨hz_sum, hz41, hz42, hz43⟩ := hcone_ineqs z hzC; omega

end FrobeniusBounds

/-! ### Pseudo-Frobenius Hyperplane Theorems -/

section PseudoFrobeniusBounds

/-- Every lattice point in `C` lying on a ray pseudo-Frobenius hyperplane `α(x) = q` for
`q ∈ S_i.pseudoFrobeniusSet` belongs to `pseudoFrobeniusSet C S`. -/
theorem IsIdemaxialCSemigroup.pseudoFrobenius_hyperplanes_subset {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)} (hτ : IsExtremalRay C τ) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    {x ∈ (C : Set (Fin p → ℕ)) |
      ∃ q ∈ S_i.pseudoFrobeniusSet, α (natToRat p x) = (q : ℚ)} ⊆ pseudoFrobeniusSet C S := by
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS; dsimp only
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  intro x ⟨hxC, q, hq, hxq⟩; by_cases htop : S₀ = ⊤
  · subst htop; rw [AddSubmonoid.pseudoFrobeniusSet_top, Set.mem_singleton_iff] at hq
    rw [hq] at hxq; simp only [Int.cast_neg, Int.cast_one] at hxq; linarith [hα.nonneg_of_mem hxC]
  · have hq_pos := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet hS₀ htop hq
    have hq_le := AddSubmonoid.le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS₀ hq
    have hq_mem := AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hq
    refine mem_pseudoFrobeniusSet_iff.mpr ⟨mem_gapSet_iff.mpr ⟨hxC, ?_⟩, fun s hs hs0 ↦ ?_⟩
    · rintro ⟨-, (⟨m, hm, hxm⟩ | hgt)⟩
      · exact hq_mem.1 m hm (by exact_mod_cast (hxm.symm.trans hxq))
      · have : S₀.numericalFrobenius < q := by exact_mod_cast (hxq ▸ hgt)
        omega
    · have hs_m := mem_idemaxialSemigroup_iff.mp hs
      have hs_p : 0 < α (natToRat p s) := hα.pos_of_mem_ne_zero hs_m.1 hs0
      refine mem_idemaxialSemigroup_iff.mpr ⟨C.add_mem hxC hs_m.1, ?_⟩
      rw [map_add, map_add, hxq]; rcases hs_m.2 with ⟨m, hm, hsm⟩ | hgt
      · obtain ⟨t, ht, hqt⟩ := hq_mem.2 m hm (by exact_mod_cast (hsm ▸ hs_p) : 0 < m).ne'
        exact Or.inl ⟨t, ht, by rw [hsm]; exact_mod_cast hqt.symm⟩
      · exact Or.inr (by linarith [(by exact_mod_cast hq_pos : (0 : ℚ) < (q : ℚ))])

/-- When `α` takes integer values on `C`, `pseudoFrobeniusSet C S` equals the union of the cone
slices `α(x) = q` as `q` ranges over `S_i.pseudoFrobeniusSet`. -/
theorem IsIdemaxialCSemigroup.pseudoFrobeniusSet_eq_of_integral {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} {α : Module.Dual ℚ (Fin p → ℚ)}
    (hS : IsIdemaxialCSemigroup C α S) {τ : AddSubmonoid (Fin p → ℕ)} (hτ : IsExtremalRay C τ)
    (hint : ∀ x ∈ C, ∃ n : ℕ, α (natToRat p x) = (n : ℚ)) :
    let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
    pseudoFrobeniusSet C S =
      {x ∈ (C : Set (Fin p → ℕ)) |
        ∃ q ∈ S_i.pseudoFrobeniusSet, α (natToRat p x) = (q : ℚ)} := by
  dsimp only; refine Set.Subset.antisymm ?_ (hS.pseudoFrobenius_hyperplanes_subset hτ)
  obtain ⟨hC, hα, S₀, hS₀, -, rfl⟩ := hS
  rw [rayNumericalSemigroup_idemaxialSemigroup hC hα hS₀ hτ]
  intro x hx; obtain ⟨hx_gap, hx_add⟩ := mem_pseudoFrobeniusSet_iff.mp hx
  obtain ⟨hxC, hxS⟩ := mem_gapSet_iff.mp hx_gap; obtain ⟨q, hxq⟩ := hint x hxC
  refine ⟨hxC, (q : ℤ), AddSubmonoid.mem_pseudoFrobeniusSet_iff.mpr ⟨fun m hm hqm ↦
    hxS (mem_idemaxialSemigroup_iff.mpr ⟨hxC, Or.inl ⟨m, hm, (by omega : q = m) ▸ hxq⟩⟩),
    fun m hm hm0 ↦ ?_⟩, hxq⟩
  let s := m • rayGenerator hC hτ; have hsC : s ∈ C := C.nsmul_mem (rayGenerator_mem_cone hC hτ) m
  have hα_s : α (natToRat p s) = (m : ℚ) := by
    dsimp only [s]; rw [map_nsmul, map_nsmul, nsmul_eq_mul, hα.apply_rayGenerator hτ, mul_one]
  have hs0 : s ≠ 0 := fun h ↦ hm0 (Nat.cast_injective
    (by rw [← hα_s, h, map_zero, map_zero]; exact Nat.cast_zero.symm))
  have hxs := mem_idemaxialSemigroup_iff.mp (hx_add s ⟨hsC, Or.inl ⟨m, hm, hα_s⟩⟩ hs0)
  have hα_xs : α (natToRat p (x + s)) = ((q + m : ℕ) : ℚ) := by
    rw [map_add, map_add, hxq, hα_s, Nat.cast_add]
  rcases hxs.2 with ⟨t, ht, hxt⟩ | hgt
  · exact ⟨t, ht, by have : q + m = t := Nat.cast_injective (hα_xs.symm.trans hxt); omega⟩
  · exact ⟨q + m, AddSubmonoid.mem_of_numericalFrobenius_lt hS₀
      (by exact_mod_cast (hα_xs ▸ hgt)), by omega⟩

/-- The pseudo-Frobenius set of `figureTwoOrthantSemigroup` is `{x ∈ ℕ² | x₀ + x₁ = 7}`. -/
theorem pseudoFrobeniusSet_figureTwoOrthantSemigroup :
    pseudoFrobeniusSet (⊤ : AddSubmonoid (Fin 2 → ℕ)) figureTwoOrthantSemigroup =
      {x : Fin 2 → ℕ | x 0 + x 1 = 7} := by
  have heq := isIdemaxialCSemigroup_figureTwoOrthantSemigroup.pseudoFrobeniusSet_eq_of_integral
    (isExtremalRay_top_fin2_iff.mpr (Or.inl rfl)) (fun x _ ↦ ⟨x 0 + x 1, by simp⟩)
  dsimp only at heq; rw [heq]
  have hSi : rayNumericalSemigroup figureTwoOrthantSemigroup (isIntegerPolyhedralCone_top 2)
      (isExtremalRay_top_fin2_iff.mpr (Or.inl rfl)) = threeFiveSemigroup :=
    rayNumericalSemigroup_idemaxialSemigroup (isIntegerPolyhedralCone_top 2)
      isAxialFunctional_topSumFunctional isNumericalSemigroup_threeFiveSemigroup _
  ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubmonoid.mem_top, true_and, hSi,
    pseudoFrobeniusSet_threeFiveSemigroup, Set.mem_singleton_iff, exists_eq_left,
    topSumFunctional_apply, natToRat_apply, Int.cast_ofNat]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- The pseudo-Frobenius set of `figureTwoDiagSemigroup` is `{x ∈ ℕ² | x₁ ≤ x₀ ∧ x₀ = 7}`. -/
theorem pseudoFrobeniusSet_figureTwoDiagSemigroup :
    pseudoFrobeniusSet diagCone figureTwoDiagSemigroup =
      {x : Fin 2 → ℕ | x 1 ≤ x 0 ∧ x 0 = 7} := by
  have heq := isIdemaxialCSemigroup_figureTwoDiagSemigroup.pseudoFrobeniusSet_eq_of_integral
    (isExtremalRay_diagCone_iff.mpr (Or.inl rfl)) (fun x _ ↦ ⟨x 0, by simp⟩)
  dsimp only at heq; rw [heq]
  have hSi : rayNumericalSemigroup figureTwoDiagSemigroup isIntegerPolyhedralCone_diagCone
      (isExtremalRay_diagCone_iff.mpr (Or.inl rfl)) = threeFiveSemigroup :=
    rayNumericalSemigroup_idemaxialSemigroup isIntegerPolyhedralCone_diagCone
      isAxialFunctional_diagFstFunctional isNumericalSemigroup_threeFiveSemigroup _
  ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_diagCone_iff, hSi,
    pseudoFrobeniusSet_threeFiveSemigroup, Set.mem_singleton_iff, exists_eq_left,
    diagFstFunctional_apply, natToRat_apply, Int.cast_ofNat]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Nat.cast_injective h, fun h ↦ congrArg Nat.cast h⟩

/-- On the cone in `ℕ²` generated by `(1, 0)` and `(2, 3)` with `α(x) = x₀ - x₁ / 3` and ray
semigroup `⟨3, 5⟩`, the union of ray pseudo-Frobenius hyperplanes is a strict subset of
`pseudoFrobeniusSet C S` because `(7, 1) ∈ frobeniusSet C S` has `α(7, 1) = 20 / 3 ∉ ℤ`. -/
theorem pseudoFrobenius_hyperplanes_ssubset_nonintegral :
    ∃ (C S : AddSubmonoid (Fin 2 → ℕ)) (α : Module.Dual ℚ (Fin 2 → ℚ))
      (hS : IsIdemaxialCSemigroup C α S) (τ : AddSubmonoid (Fin 2 → ℕ))
      (hτ : IsExtremalRay C τ),
      let S_i := rayNumericalSemigroup S hS.isCSemigroup.isIntegerPolyhedralCone hτ
      {x ∈ (C : Set (Fin 2 → ℕ)) |
        ∃ q ∈ S_i.pseudoFrobeniusSet, α (natToRat 2 x) = (q : ℚ)} ⊂ pseudoFrobeniusSet C S := by
  let G : Finset (Fin 2 → ℕ) := {![1, 0], ![2, 3]}
  let σ := PointedCone.hull ℚ (↑(G.image (natToRat 2)) : Set (Fin 2 → ℚ))
  let C : AddSubmonoid (Fin 2 → ℕ) := σ.latticePoints (natToRat 2)
  have hC := isIntegerPolyhedralCone_of_hull_nat G
  have hv_mem : ∀ g ∈ G, natToRat 2 g ∈ σ := fun g hg ↦
    PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem (natToRat 2) hg))
  have hσ_ineq : ∀ w ∈ σ, 0 ≤ w 1 ∧ 2 * w 1 ≤ 3 * w 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem u hu => obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
                  simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
                  rcases hg with rfl | rfl <;> norm_num
    | zero => simp
    | add x y _ _ ih1 ih2 => exact ⟨add_nonneg ih1.1 ih2.1, by simp; linarith [ih1.2, ih2.2]⟩
    | smul c x _ ih =>
      exact ⟨mul_nonneg c.2 ih.1,
        by change 2 * ((c : ℚ) * x 1) ≤ 3 * ((c : ℚ) * x 0); nlinarith [c.2, ih.2]⟩
  have hface1 : (ℚ ∙₊ natToRat 2 ![1, 0]).IsFaceOf (rationalCone C) :=
    isFaceOf_ray_of_dual ![1, 0] (PointedCone.mem_latticePoints.mpr (hv_mem ![1, 0] (by simp [G])))
      (coordDual 1) (by simp [coordDual]) (fun x hx ↦ hC.nonneg_rationalCone x hx 1)
      fun x hx hx1 ↦ PointedCone.mem_hull_singleton.mpr ⟨x 0, hC.nonneg_rationalCone x hx 0,
        by ext i; fin_cases i <;> simp [show x 1 = 0 by exact hx1]⟩
  let τ₁ := (ℚ ∙₊ natToRat 2 ![1, 0]).latticePoints (natToRat 2)
  have hτ₁ : IsExtremalRay C τ₁ :=
    ⟨natToRat 2 ![1, 0], ne_of_apply_ne (fun x ↦ x 0) (by simp), hface1, rfl⟩
  let α : Module.Dual ℚ (Fin 2 → ℚ) := coordDual 0 - (1 / 3 : ℚ) • coordDual 1
  have hα_ax : IsAxialFunctional C hC α := fun τ hτ ↦ by
    obtain ⟨g, hg, hgτ⟩ := exists_mem_finset_mem_extremalRay_of_hull G hτ
    obtain ⟨n, hn⟩ := (mem_extremalRay_iff hC hτ).mp hgτ
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg; rcases hg with rfl | rfl
    · have hn0 : n * rayGenerator hC hτ 0 = 1 := by simpa using (congrFun hn 0).symm
      rw [show rayGenerator hC hτ = ![1, 0] by
        simpa [Nat.eq_one_of_mul_eq_one_right hn0] using hn.symm]; norm_num [α, coordDual]
    · have h0 : n * rayGenerator hC hτ 0 = 2 := by simpa using (congrFun hn 0).symm
      have h1 : n * rayGenerator hC hτ 1 = 3 := by simpa using (congrFun hn 1).symm
      have hn1 : n = 1 := Nat.dvd_one.mp (by simpa using Nat.dvd_gcd ⟨_, h0.symm⟩ ⟨_, h1.symm⟩)
      rw [show rayGenerator hC hτ = ![2, 3] by simpa [hn1] using hn.symm]; norm_num [α, coordDual]
  let S := idemaxialSemigroup C hC hα_ax threeFiveSemigroup
  have hS_idem : IsIdemaxialCSemigroup C α S :=
    ⟨hC, hα_ax, threeFiveSemigroup, isNumericalSemigroup_threeFiveSemigroup, ⟨τ₁, hτ₁⟩, rfl⟩
  have hxσ : natToRat 2 ![7, 1] ∈ σ := by
    rw [show natToRat 2 ![7, 1] = (19 / 3 : ℚ) • natToRat 2 ![1, 0] +
        (1 / 3 : ℚ) • natToRat 2 ![2, 3] by ext i; fin_cases i <;> norm_num]
    refine Submodule.add_mem _ ?_ ?_ <;>
      exact PointedCone.smul_mem _ (by norm_num) (hv_mem _ (by simp [G]))
  have hxα : α (natToRat 2 ![7, 1]) = 20 / 3 := by norm_num [α, coordDual]
  have hxS : (![7, 1] : Fin 2 → ℕ) ∉ S := by
    rintro ⟨-, (⟨s, -, hs⟩ | hgt)⟩
    · rw [hxα] at hs; have : 20 = 3 * s := by exact_mod_cast (by linarith : (20 : ℚ) = 3 * s)
      omega
    · rw [hxα, numericalFrobenius_threeFiveSemigroup] at hgt; norm_num at hgt
  have hx_frob : (![7, 1] : Fin 2 → ℕ) ∈ frobeniusSet C S := by
    refine mem_frobeniusSet_iff.mpr ⟨mem_gapSet_iff.mpr ⟨PointedCone.mem_latticePoints.mpr hxσ,
      hxS⟩, fun y hy hle ↦ ?_⟩
    obtain ⟨hyC, hyS⟩ := mem_gapSet_iff.mp hy; obtain ⟨c, hcC, hfc⟩ := semigroupLE_iff.mp hle
    have hy_le : α (natToRat 2 y) ≤ 7 := by
      by_contra! hgt; exact hyS (mem_idemaxialSemigroup_iff.mpr
        ⟨hyC, Or.inr (by rw [numericalFrobenius_threeFiveSemigroup]; exact hgt)⟩)
    have hcy : α (natToRat 2 y) = 20 / 3 + (c 0 : ℚ) - (1 / 3 : ℚ) * (c 1 : ℚ) := by
      rw [← hfc, map_add, map_add, hxα]; simp only [α, LinearMap.sub_apply, LinearMap.smul_apply,
        coordDual, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, natToRat_apply]; ring
    have hc1 : 3 * c 0 ≤ c 1 + 1 := by exact_mod_cast (by linarith : (3 : ℚ) * c 0 ≤ c 1 + 1)
    have hc2 : 2 * c 1 ≤ 3 * c 0 := by
      have hq := (hσ_ineq (natToRat 2 c) (PointedCone.mem_latticePoints.mp hcC)).2
      simp only [natToRat_apply] at hq; exact_mod_cast hq
    have hc0 : c = 0 := by ext i; fin_cases i <;> (dsimp; omega)
    rw [← hfc, hc0, add_zero]
  have hx_pf := hS_idem.isCSemigroup.frobeniusSet_subset_pseudoFrobeniusSet hx_frob
  have hx_nh : (![7, 1] : Fin 2 → ℕ) ∉ {x ∈ (C : Set (Fin 2 → ℕ)) |
      ∃ q ∈ (rayNumericalSemigroup S hS_idem.isCSemigroup.isIntegerPolyhedralCone
        hτ₁).pseudoFrobeniusSet, α (natToRat 2 x) = (q : ℚ)} := by
    rintro ⟨-, q, -, hq⟩; rw [hxα] at hq
    have : (20 : ℤ) = 3 * q := by exact_mod_cast (by linarith : (20 : ℚ) = 3 * (q : ℚ))
    omega
  exact ⟨C, S, α, hS_idem, τ₁, hτ₁, Set.ssubset_iff_subset_ne.mpr
    ⟨hS_idem.pseudoFrobenius_hyperplanes_subset hτ₁, fun heq ↦ hx_nh (heq ▸ hx_pf)⟩⟩

end PseudoFrobeniusBounds

end Papers.arxiv_2409_02299
