module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2411_15141.Defs
public import Papers.arxiv_2411_15141.MetricNormCarriers
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Exponential Vector Space Structures on Metrics and Norms

Formalizes the algebraic and topological exponential vector space structures on the space
$\mathcal{N}(\mathcal{X})$ of norms with zero (`NormOrZero`) and the space $\mathcal{D}(\mathbf{X})$
of metrics with zero (`MetricOrZero`), together with the canonical embedding
$\psi : \mathcal{N}(\mathcal{X}) \to \mathcal{D}(\mathcal{X})$ (`arXiv:2411.15141`, Example
`e:spofnorms` and Section 3).

## Main declarations

- `NormOrZero.instExponentialVectorSpace`, `NormOrZero.instTopologicalEVS`: algebraic and
  pointwise-convergence topological exponential vector space structures on `NormOrZero 𝕜 X`, with
  primitive space `{0}`, zero/single/additive primitivity, balance, homogeneity, convexity, and
  basic open set characterization (`e:spofnorms`).
- `metricOrZero_nonempty`, `metricOrZero_uncountable`: nonemptiness and continuum cardinality lower
  bound for `MetricOrZero X` when `Nontrivial X`.
- `MetricOrZero.instExponentialVectorSpace`, `MetricOrZero.instTopologicalEVS`: algebraic and
  pointwise-convergence topological exponential vector space structures on `MetricOrZero X`
  (`t:D_pro`, `ch5:t:metric_top`), basic open sets, and uniformity base characterization.
- `metricOrZero_real_prod_not_complete`: failure of uniform completeness for `MetricOrZero (ℝ × ℝ)`.
- `normToMetricHom`, `normToMetricHom_injective`, `normToMetricRangeSubEVS`,
  `normToMetricHom_continuous`, `normToMetricRange_isOpenMap`, `normToMetricTopOrderIso`:
  the canonical injective order-morphism and topological order-isomorphism onto its image subevs
  (`t:injective`, `l:normcont`, `l:normopen`, `t:normtopmor`).

## Source correspondence

- `main.tex`: Example `e:spofnorms` (Section 2); Section 3
  (Theorems `t:D_pro`, `ch5:t:metric_top`, `t:injective`, `t:normtopmor`; Lemmas `l:normcont`,
  `l:normopen`; Example for $\mathcal{D}(\mathbb{R}^2)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15141

open Filter Topology
open scoped Cardinal Uniformity

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
section NormOrZeroEVS

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Exponential vector space structure on `NormOrZero 𝕜 X` (`e:spofnorms`). -/
instance NormOrZero.instExponentialVectorSpace :
    ExponentialVectorSpace 𝕜 (NormOrZero 𝕜 X) where
  add_assoc f g h := NormOrZero.ext (Seminorm.ext fun x => add_assoc (f x) (g x) (h x))
  zero_add f := NormOrZero.ext (Seminorm.ext fun x => zero_add (f x))
  add_zero f := NormOrZero.ext (Seminorm.ext fun x => add_zero (f x))
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm f g := NormOrZero.ext (Seminorm.ext fun x => add_comm (f x) (g x))
  add_le_add_right h g x := add_le_add_left (h x) (g x)
  smul_le_smul h α x := mul_le_mul_of_nonneg_left (h x) (norm_nonneg α)
  smul_add α f g := NormOrZero.ext (Seminorm.ext fun x => mul_add ‖α‖ (f x) (g x))
  mul_smul α β f := NormOrZero.ext (Seminorm.ext fun x => by simp [norm_mul, mul_assoc])
  add_smul_le α β f x := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right (norm_add_le α β) (f.apply_nonneg x)
  one_smul f := NormOrZero.ext (Seminorm.ext fun x => by simp)
  smul_eq_zero_iff α f := by
    constructor
    · intro h
      by_cases hα : α = 0
      · exact Or.inl hα
      · right; rw [NormOrZero.eq_zero_iff]; intro x
        have hx : ‖α‖ * f x = 0 := congrArg (fun g : NormOrZero 𝕜 X => g x) h
        exact (mul_eq_zero.mp hx).resolve_left (norm_ne_zero_iff.mpr hα)
    · rintro (rfl | rfl) <;> ext x <;> simp
  add_neg_one_smul_eq_zero_iff f := by
    constructor
    · intro h
      have hf0 : f = 0 := by
        rw [NormOrZero.eq_zero_iff]; intro x
        have hx : f x + ‖(-1 : 𝕜)‖ * f x = 0 := congrArg (fun g : NormOrZero 𝕜 X => g x) h
        simp only [norm_neg, norm_one, one_mul] at hx
        linarith [f.apply_nonneg x]
      subst hf0; rw [mem_primitiveSpace]; intro g hg; ext x
      exact le_antisymm (hg x) (g.apply_nonneg x)
    · intro hf
      have hf0 : f = 0 := by
        have h2 : (2 : 𝕜) = ((2 : ℝ) : 𝕜) := (RCLike.ofReal_ofNat 2).symm
        have hnorm : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
          rw [norm_inv, h2, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hle : ((2 : 𝕜)⁻¹ • f) ≤ f := fun x => by
          calc
            ((2 : 𝕜)⁻¹ • f) x = (2 : ℝ)⁻¹ * f x := by simp [hnorm]
            _ ≤ f x := by linarith [f.apply_nonneg x]
        have heq : (2 : 𝕜)⁻¹ • f = f := mem_primitiveSpace.mp hf _ hle
        rw [NormOrZero.eq_zero_iff]; intro x
        have hx := congrArg (fun g : NormOrZero 𝕜 X => g x) heq
        simp only [NormOrZero.smul_apply, hnorm] at hx; linarith
      subst hf0; ext x; simp
  exists_primitive_le f :=
    ⟨0, mem_primitiveSpace.mpr fun g hg =>
      NormOrZero.ext (Seminorm.ext fun x => le_antisymm (hg x) (g.apply_nonneg x)),
      fun x => f.apply_nonneg x⟩

/-- The primitive space of `NormOrZero 𝕜 X` is `{0}` (`e:spofnorms`). -/
theorem normOrZero_primitiveSpace : primitiveSpace (NormOrZero 𝕜 X) = {0} := by
  ext f; simp only [Set.mem_singleton_iff]
  refine ⟨fun hf => ?_, fun h => h ▸ zero_mem_primitiveSpace (K := 𝕜) (X := NormOrZero 𝕜 X)⟩
  have h0 := (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := 𝕜) f).mpr hf
  rw [NormOrZero.eq_zero_iff]; intro x
  have hx : f x + ‖(-1 : 𝕜)‖ * f x = 0 := congrArg (fun g : NormOrZero 𝕜 X => g x) h0
  simp only [norm_neg, norm_one, one_mul] at hx; linarith [f.apply_nonneg x]

/-- Every element of `NormOrZero 𝕜 X` has primitive set `{0}` (`e:spofnorms`). -/
theorem normOrZero_primitiveSet (f : NormOrZero 𝕜 X) : primitiveSet 𝕜 f = {0} := by
  ext p; simp only [mem_primitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]
  exact ⟨fun hp => hp.1, fun h => ⟨h, fun x => h ▸ f.apply_nonneg x⟩⟩

/-- Every element of `NormOrZero 𝕜 X` has subsingleton primitive set (`e:spofnorms`). -/
theorem normOrZero_primitiveSet_subsingleton (f : NormOrZero 𝕜 X) :
    (primitiveSet 𝕜 f).Subsingleton := by
  rw [normOrZero_primitiveSet]; exact Set.subsingleton_singleton

/-- Primitive sets in `NormOrZero 𝕜 X` are additive (`e:spofnorms`). -/
theorem normOrZero_primitiveSet_add (f g : NormOrZero 𝕜 X) :
    primitiveSet 𝕜 (f + g) =
      {h : NormOrZero 𝕜 X | ∃ p ∈ primitiveSet 𝕜 f, ∃ q ∈ primitiveSet 𝕜 g, h = p + q} := by
  ext h; simp only [normOrZero_primitiveSet, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    exists_eq_left, add_zero]

/-- Every element of `NormOrZero 𝕜 X` is balanced (`e:spofnorms`). -/
theorem normOrZero_balanced (f : NormOrZero 𝕜 X) {α : 𝕜} (hα : ‖α‖ ≤ 1) : α • f ≤ f :=
  fun x => by simpa using mul_le_mul_of_nonneg_right hα (f.apply_nonneg x)

/-- Every element of `NormOrZero 𝕜 X` is homogeneous (`e:spofnorms`). -/
theorem normOrZero_homogeneous (f : NormOrZero 𝕜 X) (α : 𝕜) : α • f = (‖α‖ : 𝕜) • f := by
  ext x; simp

/-- Every element of `NormOrZero 𝕜 X` is convex (`e:spofnorms`). -/
theorem normOrZero_convex (f : NormOrZero 𝕜 X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ((r : 𝕜) + (s : 𝕜)) • f = (r : 𝕜) • f + (s : 𝕜) • f := by
  ext x
  have hrs : ‖(r : 𝕜) + (s : 𝕜)‖ = r + s := by
    rw [← RCLike.ofReal_add, RCLike.norm_ofReal, abs_of_nonneg (add_nonneg hr hs)]
  simp only [NormOrZero.smul_apply, NormOrZero.add_apply, hrs, RCLike.norm_ofReal,
    abs_of_nonneg hr, abs_of_nonneg hs, add_mul]

/-- Topological exponential vector space structure on `NormOrZero 𝕜 X` (`e:spofnorms`). -/
instance NormOrZero.instTopologicalEVS : TopologicalEVS 𝕜 (NormOrZero 𝕜 X) where
  continuousAdd := by
    refine ⟨NormOrZero.isInducing_eval.continuous_iff.mpr (continuous_pi fun x => ?_)⟩
    have hx : Continuous (fun f : NormOrZero 𝕜 X => f x) :=
      (continuous_apply x).comp NormOrZero.isInducing_eval.continuous
    exact (hx.comp continuous_fst).add (hx.comp continuous_snd)
  continuousSMul := by
    refine ⟨NormOrZero.isInducing_eval.continuous_iff.mpr (continuous_pi fun x => ?_)⟩
    have hx : Continuous (fun f : NormOrZero 𝕜 X => f x) :=
      (continuous_apply x).comp NormOrZero.isInducing_eval.continuous
    exact (continuous_norm.comp continuous_fst).mul (hx.comp continuous_snd)
  orderClosedTopology := by
    refine ⟨?_⟩
    have heq : {p : NormOrZero 𝕜 X × NormOrZero 𝕜 X | p.1 ≤ p.2} =
        ⋂ x : X, {p : NormOrZero 𝕜 X × NormOrZero 𝕜 X | p.1 x ≤ p.2 x} := by
      ext p; simp [NormOrZero.le_iff]
    rw [heq]; refine isClosed_iInter fun x => ?_
    have hx : Continuous (fun f : NormOrZero 𝕜 X => f x) :=
      (continuous_apply x).comp NormOrZero.isInducing_eval.continuous
    exact isClosed_le (hx.comp continuous_fst) (hx.comp continuous_snd)

/-- Any finite intersection of subbasic sets `{f | f (x i) ∈ U i}` is open in `NormOrZero 𝕜 X`
(`e:spofnorms`). -/
theorem normOrZero_isOpen_basic {n : ℕ} (x : Fin n → X) (U : Fin n → Set ℝ)
    (hU : ∀ i : Fin n, IsOpen (U i)) :
    IsOpen (⋂ i : Fin n, {f : NormOrZero 𝕜 X | f (x i) ∈ U i}) := by
  refine isOpen_iInter_of_finite fun i => ?_
  exact (hU i).preimage ((continuous_apply (x i)).comp NormOrZero.isInducing_eval.continuous)

/-- Characterization of open sets in `NormOrZero 𝕜 X` via finite intersections of subbasic sets
(`e:spofnorms`). -/
theorem normOrZero_isOpen_iff {S : Set (NormOrZero 𝕜 X)} :
    IsOpen S ↔ ∀ f ∈ S, ∃ (n : ℕ) (x : Fin n → X) (U : Fin n → Set ℝ),
      (∀ i : Fin n, IsOpen (U i)) ∧
      f ∈ (⋂ i : Fin n, {g : NormOrZero 𝕜 X | g (x i) ∈ U i}) ∧
      (⋂ i : Fin n, {g : NormOrZero 𝕜 X | g (x i) ∈ U i}) ⊆ S := by
  constructor
  · intro hS f hfS
    rcases NormOrZero.isInducing_eval.isOpen_iff.mp hS with ⟨T, hT, rfl⟩
    rcases isOpen_pi_iff.mp hT (fun x => f x) hfS with ⟨I, u, hu, hIsub⟩
    let e : Fin I.card ≃ I := (Finset.equivFin I).symm
    refine ⟨I.card, fun i => (e i).1, fun i => u (e i).1, fun i => (hu (e i).1 (e i).2).1, ?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun i => (hu (e i).1 (e i).2).2
    · intro g hg; apply hIsub; intro x hxI
      let i : Fin I.card := Finset.equivFin I ⟨x, hxI⟩
      have hi : (e i).1 = x := by simp [e, i]
      have hgi : g (e i).1 ∈ u (e i).1 := Set.mem_iInter.mp hg i
      simpa [hi] using hgi
  · intro h; refine isOpen_iff_mem_nhds.mpr fun f hfS => ?_
    rcases h f hfS with ⟨n, x, U, hU, hfB, hBsub⟩
    exact Filter.mem_of_superset ((normOrZero_isOpen_basic x U hU).mem_nhds hfB) hBsub

end NormOrZeroEVS

section MetricOrZeroEVS

/-- `MetricOrZero X` is nonempty for any type `X`, containing `0` and the discrete metric. -/
theorem metricOrZero_nonempty (X : Type*) : Nonempty (MetricOrZero X) :=
  ⟨0⟩

/-- For any nontrivial type `X`, `MetricOrZero X` has cardinality at least the continuum. -/
theorem metricOrZero_uncountable {X : Type*} [Nontrivial X] :
    𝔠 ≤ #(MetricOrZero X) := by
  let φ : ULift.{_} (Set.Ioi (0 : ℝ)) → MetricOrZero X :=
    fun r => r.down.1 • MetricOrZero.discrete X
  have hinj : Function.Injective φ := by
    intro r s hrs
    rcases exists_pair_ne X with ⟨x, y, hxy⟩
    have hval := congrArg (fun ρ : MetricOrZero X => ρ x y) hrs
    simp only [φ, MetricOrZero.smul_apply, MetricOrZero.discrete_apply_of_ne hxy, mul_one,
      Real.norm_eq_abs] at hval
    rw [abs_of_pos r.down.2, abs_of_pos s.down.2] at hval
    exact ULift.ext (Subtype.ext hval)
  calc
    𝔠 = Cardinal.lift #(Set.Ioi (0 : ℝ)) := by simp [Cardinal.mk_Ioi_real]
    _ = #(ULift (Set.Ioi (0 : ℝ))) := (Cardinal.mk_uLift _).symm
    _ ≤ #(MetricOrZero X) := Cardinal.mk_le_of_injective hinj

section MetricEVSProps

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- Exponential vector space structure on `MetricOrZero X` (`t:D_pro`). -/
instance MetricOrZero.instExponentialVectorSpace :
    ExponentialVectorSpace 𝕜 (MetricOrZero X) where
  add_assoc ρ η ζ := MetricOrZero.ext (funext₂ fun x y => add_assoc (ρ x y) (η x y) (ζ x y))
  zero_add ρ := MetricOrZero.ext (funext₂ fun x y => zero_add (ρ x y))
  add_zero ρ := MetricOrZero.ext (funext₂ fun x y => add_zero (ρ x y))
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm ρ η := MetricOrZero.ext (funext₂ fun x y => add_comm (ρ x y) (η x y))
  add_le_add_right h ζ x y := add_le_add_left (h x y) (ζ x y)
  smul_le_smul h α x y := mul_le_mul_of_nonneg_left (h x y) (norm_nonneg α)
  smul_add α ρ η := MetricOrZero.ext (funext₂ fun x y => mul_add ‖α‖ (ρ x y) (η x y))
  mul_smul α β ρ := MetricOrZero.ext (funext₂ fun x y => by simp [norm_mul, mul_assoc])
  add_smul_le α β ρ x y := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right (norm_add_le α β) (ρ.nonneg x y)
  one_smul ρ := MetricOrZero.ext (funext₂ fun x y => by simp)
  smul_eq_zero_iff α ρ := by
    constructor
    · intro h
      by_cases hα : α = 0
      · exact Or.inl hα
      · right; rw [MetricOrZero.eq_zero_iff]; intro x y
        have hx : ‖α‖ * ρ x y = 0 := congrArg (fun η : MetricOrZero X => η x y) h
        exact (mul_eq_zero.mp hx).resolve_left (norm_ne_zero_iff.mpr hα)
    · rintro (rfl | rfl) <;> ext x y <;> simp
  add_neg_one_smul_eq_zero_iff ρ := by
    constructor
    · intro h
      have hρ0 : ρ = 0 := by
        rw [MetricOrZero.eq_zero_iff]; intro x y
        have hx : ρ x y + ‖(-1 : 𝕜)‖ * ρ x y = 0 := congrArg (fun η : MetricOrZero X => η x y) h
        simp only [norm_neg, norm_one, one_mul] at hx; linarith [ρ.nonneg x y]
      subst hρ0; rw [mem_primitiveSpace]; intro η hη; ext x y
      exact le_antisymm (hη x y) (η.nonneg x y)
    · intro hρ
      have hρ0 : ρ = 0 := by
        have h2 : (2 : 𝕜) = ((2 : ℝ) : 𝕜) := (RCLike.ofReal_ofNat 2).symm
        have hnorm : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
          rw [norm_inv, h2, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hle : ((2 : 𝕜)⁻¹ • ρ) ≤ ρ := fun x y => by
          calc
            ((2 : 𝕜)⁻¹ • ρ) x y = (2 : ℝ)⁻¹ * ρ x y := by simp [hnorm]
            _ ≤ ρ x y := by linarith [ρ.nonneg x y]
        have heq : (2 : 𝕜)⁻¹ • ρ = ρ := mem_primitiveSpace.mp hρ _ hle
        rw [MetricOrZero.eq_zero_iff]; intro x y
        have hx := congrArg (fun η : MetricOrZero X => η x y) heq
        simp only [MetricOrZero.smul_apply, hnorm] at hx; linarith
      subst hρ0; ext x y; simp
  exists_primitive_le ρ :=
    ⟨0, mem_primitiveSpace.mpr fun η hη =>
      MetricOrZero.ext (funext₂ fun x y => le_antisymm (hη x y) (η.nonneg x y)),
      fun x y => ρ.nonneg x y⟩

/-- The primitive space of `MetricOrZero X` is `{0}`. -/
theorem metricOrZero_primitiveSpace : primitiveSpace (MetricOrZero X) = {0} := by
  ext ρ; simp only [Set.mem_singleton_iff]
  refine ⟨fun hρ => ?_, fun h => h ▸ zero_mem_primitiveSpace (K := ℝ) (X := MetricOrZero X)⟩
  have h0 := (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := ℝ) ρ).mpr hρ
  rw [MetricOrZero.eq_zero_iff]; intro x y
  have hx : ρ x y + ‖(-1 : ℝ)‖ * ρ x y = 0 := congrArg (fun η : MetricOrZero X => η x y) h0
  simp only [norm_neg, norm_one, one_mul] at hx; linarith [ρ.nonneg x y]

/-- Every element of `MetricOrZero X` has primitive set `{0}` (`t:D_pro`). -/
theorem metricOrZero_primitiveSet (ρ : MetricOrZero X) : primitiveSet 𝕜 ρ = {0} := by
  ext p; simp only [mem_primitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff]
  exact ⟨fun hp => hp.1, fun h => ⟨h, fun x y => h ▸ ρ.nonneg x y⟩⟩

/-- Every element of `MetricOrZero X` has subsingleton primitive set (`t:D_pro`). -/
theorem metricOrZero_primitiveSet_subsingleton (ρ : MetricOrZero X) :
    (primitiveSet 𝕜 ρ).Subsingleton := by
  rw [metricOrZero_primitiveSet]; exact Set.subsingleton_singleton

/-- Primitive sets in `MetricOrZero X` are additive (`t:D_pro`). -/
theorem metricOrZero_primitiveSet_add (ρ η : MetricOrZero X) :
    primitiveSet 𝕜 (ρ + η) =
      {ζ : MetricOrZero X | ∃ p ∈ primitiveSet 𝕜 ρ, ∃ q ∈ primitiveSet 𝕜 η, ζ = p + q} := by
  ext ζ; simp only [metricOrZero_primitiveSet, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    exists_eq_left, add_zero]

/-- Every element of `MetricOrZero X` is balanced (`t:D_pro`). -/
theorem metricOrZero_balanced (ρ : MetricOrZero X) {α : 𝕜} (hα : ‖α‖ ≤ 1) : α • ρ ≤ ρ :=
  fun x y => by simpa using mul_le_mul_of_nonneg_right hα (ρ.nonneg x y)

/-- Every element of `MetricOrZero X` is homogeneous (`t:D_pro`). -/
theorem metricOrZero_homogeneous (ρ : MetricOrZero X) (α : 𝕜) : α • ρ = (‖α‖ : 𝕜) • ρ := by
  ext x y; simp

/-- Every element of `MetricOrZero X` is convex (`t:D_pro`). -/
theorem metricOrZero_convex (ρ : MetricOrZero X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ((r : 𝕜) + (s : 𝕜)) • ρ = (r : 𝕜) • ρ + (s : 𝕜) • ρ := by
  ext x y
  have hrs : ‖(r : 𝕜) + (s : 𝕜)‖ = r + s := by
    rw [← RCLike.ofReal_add, RCLike.norm_ofReal, abs_of_nonneg (add_nonneg hr hs)]
  simp only [MetricOrZero.smul_apply, MetricOrZero.add_apply, hrs, RCLike.norm_ofReal,
    abs_of_nonneg hr, abs_of_nonneg hs, add_mul]

/-- Topological exponential vector space structure on `MetricOrZero X` (`ch5:t:metric_top`). -/
instance MetricOrZero.instTopologicalEVS : TopologicalEVS 𝕜 (MetricOrZero X) where
  continuousAdd := by
    refine ⟨MetricOrZero.isInducing_eval.continuous_iff.mpr (continuous_pi fun q => ?_)⟩
    have hq : Continuous (fun ρ : MetricOrZero X => ρ q.1 q.2) :=
      (continuous_apply q).comp MetricOrZero.isInducing_eval.continuous
    exact (hq.comp continuous_fst).add (hq.comp continuous_snd)
  continuousSMul := by
    refine ⟨MetricOrZero.isInducing_eval.continuous_iff.mpr (continuous_pi fun q => ?_)⟩
    have hq : Continuous (fun ρ : MetricOrZero X => ρ q.1 q.2) :=
      (continuous_apply q).comp MetricOrZero.isInducing_eval.continuous
    exact (continuous_norm.comp continuous_fst).mul (hq.comp continuous_snd)
  orderClosedTopology := by
    refine ⟨?_⟩
    have heq : {p : MetricOrZero X × MetricOrZero X | p.1 ≤ p.2} =
        ⋂ q : X × X, {p : MetricOrZero X × MetricOrZero X | p.1 q.1 q.2 ≤ p.2 q.1 q.2} := by
      ext p; simp [MetricOrZero.le_iff]
    rw [heq]; refine isClosed_iInter fun q => ?_
    have hq : Continuous (fun ρ : MetricOrZero X => ρ q.1 q.2) :=
      (continuous_apply q).comp MetricOrZero.isInducing_eval.continuous
    exact isClosed_le (hq.comp continuous_fst) (hq.comp continuous_snd)

end MetricEVSProps

/-- Any finite intersection of subbasic sets `{ρ | ρ (x i) (y i) ∈ U i}` is open in
`MetricOrZero X` (`ch5:t:metric_top`). -/
theorem metricOrZero_isOpen_basic {X : Type*} {n : ℕ} (x y : Fin n → X) (U : Fin n → Set ℝ)
    (hU : ∀ i : Fin n, IsOpen (U i)) :
    IsOpen (⋂ i : Fin n, {ρ : MetricOrZero X | ρ (x i) (y i) ∈ U i}) := by
  refine isOpen_iInter_of_finite fun i => ?_
  exact (hU i).preimage ((continuous_apply (x i, y i)).comp MetricOrZero.isInducing_eval.continuous)

/-- Characterization of open sets in `MetricOrZero X` via finite intersections of subbasic sets
(`ch5:t:metric_top`). -/
theorem metricOrZero_isOpen_iff {X : Type*} {S : Set (MetricOrZero X)} :
    IsOpen S ↔ ∀ ρ ∈ S, ∃ (n : ℕ) (x y : Fin n → X) (U : Fin n → Set ℝ),
      (∀ i : Fin n, IsOpen (U i)) ∧
      ρ ∈ (⋂ i : Fin n, {η : MetricOrZero X | η (x i) (y i) ∈ U i}) ∧
      (⋂ i : Fin n, {η : MetricOrZero X | η (x i) (y i) ∈ U i}) ⊆ S := by
  constructor
  · intro hS ρ hρS
    rcases MetricOrZero.isInducing_eval.isOpen_iff.mp hS with ⟨T, hT, rfl⟩
    rcases isOpen_pi_iff.mp hT (fun q : X × X => ρ q.1 q.2) hρS with ⟨I, u, hu, hIsub⟩
    let e : Fin I.card ≃ I := (Finset.equivFin I).symm
    refine ⟨I.card, fun i => (e i).1.1, fun i => (e i).1.2, fun i => u (e i).1,
      fun i => (hu (e i).1 (e i).2).1, ?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun i => (hu (e i).1 (e i).2).2
    · intro η hη; apply hIsub; intro q hqI
      let i : Fin I.card := Finset.equivFin I ⟨q, hqI⟩
      have hi : (e i).1 = q := by simp [e, i]
      have hηi : η (e i).1.1 (e i).1.2 ∈ u (e i).1 := Set.mem_iInter.mp hη i
      simpa [hi] using hηi
  · intro h; refine isOpen_iff_mem_nhds.mpr fun ρ hρS => ?_
    rcases h ρ hρS with ⟨n, x, y, U, hU, hρB, hBsub⟩
    exact Filter.mem_of_superset ((metricOrZero_isOpen_basic x y U hU).mem_nhds hρB) hBsub

/-- Characterization of entourages in `MetricOrZero X` by finite point-pair tolerances
`V((x_1,y_1), ..., (x_n,y_n); ε)` (`ch5:t:metric_top`). -/
theorem metricOrZero_mem_uniformity_iff {X : Type*} {S : Set (MetricOrZero X × MetricOrZero X)} :
    S ∈ 𝓤 (MetricOrZero X) ↔
      ∃ (n : ℕ) (x y : Fin n → X) (ε : ℝ), 0 < ε ∧
        {p : MetricOrZero X × MetricOrZero X |
          ∀ i : Fin n, |p.1 (x i) (y i) - p.2 (x i) (y i)| < ε} ⊆ S := by
  have hunif : 𝓤 (MetricOrZero X) =
      ⨅ q : X × X, Filter.comap (fun p : MetricOrZero X × MetricOrZero X =>
        (p.1 q.1 q.2, p.2 q.1 q.2)) (𝓤 ℝ) := by
    change Filter.comap (fun p : MetricOrZero X × MetricOrZero X =>
      (fun q : X × X => p.1 q.1 q.2, fun q : X × X => p.2 q.1 q.2)) (𝓤 (X × X → ℝ)) = _
    rw [Pi.uniformity, Filter.comap_iInf]; refine iInf_congr fun q => ?_
    rw [Filter.comap_comap]; rfl
  rw [hunif]
  constructor
  · intro hS
    rcases Filter.mem_iInf.mp hS with ⟨I, hI, V, hV, rfl⟩
    have hfin : Finite I := hI.to_subtype
    let n := Nat.card I
    let e : Fin n ≃ I := (Finite.equivFin I).symm
    have hex : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧
        {p : MetricOrZero X × MetricOrZero X |
          |p.1 (e i).1.1 (e i).1.2 - p.2 (e i).1.1 (e i).1.2| < ε} ⊆ V (e i) := fun i => by
      simpa [Real.dist_eq] using (Metric.uniformity_basis_dist.comap _).mem_iff.mp (hV (e i))
    choose εs hεs_pos hεs_sub using hex
    by_cases hn : 0 < n
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
      let ε := (Finset.univ.image εs).min' (Finset.image_nonempty.mpr hne)
      have hε_pos : 0 < ε := by
        rw [Finset.lt_min'_iff]; rintro r hr
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact hεs_pos i
      refine ⟨n, fun i => (e i).1.1, fun i => (e i).1.2, ε, hε_pos, fun p hp => ?_⟩
      simp only [Set.mem_iInter]; intro q
      let i : Fin n := e.symm q
      rw [← e.apply_symm_apply q]
      exact hεs_sub i (lt_of_lt_of_le (hp i)
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      have hemp : IsEmpty I := ⟨fun q => Nat.ne_of_gt (Finite.card_pos_iff.mpr ⟨q⟩) hn0⟩
      refine ⟨0, Fin.elim0, Fin.elim0, 1, zero_lt_one, fun _ _ => ?_⟩
      simp [Set.iInter_of_empty]
  · rintro ⟨n, x, y, ε, hε, hsub⟩
    have hsub' : (⋂ i : Fin n, {p : MetricOrZero X × MetricOrZero X |
        |p.1 (x i) (y i) - p.2 (x i) (y i)| < ε}) ⊆ S :=
      fun p hp => hsub fun i => Set.mem_iInter.mp hp i
    refine Filter.mem_of_superset (Filter.iInter_mem.mpr fun i : Fin n => ?_) hsub'
    refine Filter.mem_iInf_of_mem (x i, y i) ?_
    rw [(Metric.uniformity_basis_dist.comap _).mem_iff]
    exact ⟨ε, hε, fun _ hp => by simpa [Real.dist_eq] using hp⟩

/-- Sequence of approximating metrics `d_n((u, u'), (v, v')) = |u - v| + (1/(n+1)) |u' - v'|`
on `ℝ × ℝ` witnessing incompleteness of `MetricOrZero (ℝ × ℝ)`. -/
@[expose]
noncomputable def realProdApproxMetric (n : ℕ) : MetricOrZero (ℝ × ℝ) where
  toFun x y := |x.1 - y.1| + (1 / ((n : ℝ) + 1)) * |x.2 - y.2|
  nonneg' x y := by positivity
  self' x := by simp
  symm' x y := by rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]
  triangle' x y z := by
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h1 := abs_sub_le x.1 y.1 z.1
    have h2m := mul_le_mul_of_nonneg_left (abs_sub_le x.2 y.2 z.2) hpos
    linarith
  zero_or_eq_of_zero' := by
    right; intro x y hxy
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have ha1 := abs_nonneg (x.1 - y.1)
    have hprod : 0 ≤ (1 / ((n : ℝ) + 1)) * |x.2 - y.2| := mul_nonneg hpos.le (abs_nonneg _)
    have h1 : |x.1 - y.1| = 0 := by linarith
    have h2mul : (1 / ((n : ℝ) + 1)) * |x.2 - y.2| = 0 := by linarith
    have h2 : |x.2 - y.2| = 0 := (mul_eq_zero.mp h2mul).resolve_left hpos.ne'
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1)) (sub_eq_zero.mp (abs_eq_zero.mp h2))

@[simp]
theorem realProdApproxMetric_apply (n : ℕ) (x y : ℝ × ℝ) :
    realProdApproxMetric n x y = |x.1 - y.1| + (1 / ((n : ℝ) + 1)) * |x.2 - y.2| :=
  rfl

/-- Pointwise convergence of `realProdApproxMetric n x y` to `|x.1 - y.1|` as `n → ∞`. -/
theorem tendsto_realProdApproxMetric_apply (x y : ℝ × ℝ) :
    Tendsto (fun n : ℕ => realProdApproxMetric n x y) atTop (𝓝 |x.1 - y.1|) := by
  have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * |x.2 - y.2|) atTop (𝓝 (0 * |x.2 - y.2|)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |x.2 - y.2|
  rw [zero_mul] at h1
  simpa using tendsto_const_nhds.add h1

/-- The sequence `realProdApproxMetric` is Cauchy in `MetricOrZero (ℝ × ℝ)`. -/
theorem realProdApproxMetric_cauchySeq : CauchySeq realProdApproxMetric := by
  change Cauchy (Filter.map realProdApproxMetric atTop)
  rw [← MetricOrZero.isUniformInducing_eval.cauchy_map_iff, Filter.map_map, cauchy_pi_iff']
  exact fun q => (tendsto_realProdApproxMetric_apply q.1 q.2).cauchySeq

/-- The Cauchy sequence `realProdApproxMetric` has no limit in `MetricOrZero (ℝ × ℝ)`. -/
theorem not_exists_tendsto_realProdApproxMetric :
    ¬ ∃ d : MetricOrZero (ℝ × ℝ), Tendsto realProdApproxMetric atTop (𝓝 d) := by
  rintro ⟨d, hd⟩
  rw [MetricOrZero.tendsto_iff_pointwise] at hd
  have hlim : ∀ x y : ℝ × ℝ, d x y = |x.1 - y.1| :=
    fun x y => tendsto_nhds_unique (hd x y) (tendsto_realProdApproxMetric_apply x y)
  have hd0 : d ≠ 0 := by
    intro h0; have hval := hlim (0, 0) (1, 0)
    rw [h0, MetricOrZero.zero_apply] at hval; norm_num at hval
  have hzero : d (0, 0) (0, 1) = 0 := by rw [hlim]; norm_num
  have h1 := congrArg Prod.snd (d.eq_of_apply_eq_zero hd0 hzero)
  norm_num at h1

/-- `MetricOrZero (ℝ × ℝ)` is not a complete uniform space. -/
theorem metricOrZero_real_prod_not_complete : ¬ CompleteSpace (MetricOrZero (ℝ × ℝ)) := fun h =>
  not_exists_tendsto_realProdApproxMetric (h.complete realProdApproxMetric_cauchySeq)

end MetricOrZeroEVS

section NormToMetricEmbedding

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The canonical order-morphism `ψ : NormOrZero 𝕜 X → MetricOrZero X` sending `f` to
`(x, y) ↦ f (x - y)` (`t:injective`). -/
@[expose]
def normToMetricHom :
    EVSOrderHom 𝕜 (NormOrZero 𝕜 X) (MetricOrZero X) where
  toFun f :=
    { toFun := fun x y => f (x - y)
      nonneg' := fun x y => f.apply_nonneg (x - y)
      self' := fun x => by simp
      symm' := fun x y => f.map_sub_rev x y
      triangle' := fun x y z => by
        calc
          f (x - z) = f ((x - y) + (y - z)) := by abel_nf
          _ ≤ f (x - y) + f (y - z) := f.map_add_le _ _
      zero_or_eq_of_zero' := by
        by_cases hf : f = 0
        · left; intro x y; simp [hf]
        · right; intro x y hxy; exact sub_eq_zero.mp (f.eq_zero_of_apply_eq_zero hf hxy) }
  map_add' _ _ := MetricOrZero.ext (funext₂ fun _ _ => rfl)
  map_smul' _ _ := MetricOrZero.ext (funext₂ fun _ _ => rfl)
  monotone' _ _ hfg x y := hfg (x - y)
  lift_le' _ g hfg := ⟨g, rfl, fun x => by simpa using hfg x 0⟩
  lift_ge' f _ hfg := ⟨f, rfl, fun x => by simpa using hfg x 0⟩

@[simp]
theorem normToMetricHom_apply (f : NormOrZero 𝕜 X) (x y : X) :
    (normToMetricHom (𝕜 := 𝕜) (X := X)) f x y = f (x - y) :=
  rfl

/-- `normToMetricHom` is injective (`t:injective`). -/
theorem normToMetricHom_injective :
    Function.Injective (normToMetricHom (𝕜 := 𝕜) (X := X)) := by
  intro f g hfg; ext x
  simpa using congrArg (fun ρ : MetricOrZero X => ρ x 0) hfg

/-- Order reflection of `normToMetricHom` (`t:injective`). -/
theorem normToMetricHom_le_iff {f g : NormOrZero 𝕜 X} :
    (normToMetricHom (𝕜 := 𝕜) (X := X)) f ≤ (normToMetricHom (𝕜 := 𝕜) (X := X)) g ↔ f ≤ g :=
  ⟨fun h x => by simpa using h x 0, fun h x y => h (x - y)⟩

/-- The image sub-exponential vector space `ψ(𝒩(𝒳))` inside `MetricOrZero X`. -/
@[expose]
def normToMetricRangeSubEVS : SubEVS 𝕜 (MetricOrZero X) where
  carrier := Set.range (normToMetricHom (𝕜 := 𝕜) (X := X))
  zero_mem' := ⟨0, (normToMetricHom (𝕜 := 𝕜) (X := X)).map_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, (normToMetricHom (𝕜 := 𝕜) (X := X)).map_add' f g⟩
  smul_mem' := by
    rintro α _ ⟨f, rfl⟩
    exact ⟨α • f, (normToMetricHom (𝕜 := 𝕜) (X := X)).map_smul' α f⟩
  primitive_iff' := by
    rintro _ ⟨f, rfl⟩
    refine ⟨fun h0 y hy hgf => ?_, fun hmin => ?_⟩
    · rcases hy with ⟨g, rfl⟩
      exact mem_primitiveSpace.mp
        ((ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := 𝕜)
          ((normToMetricHom (𝕜 := 𝕜) (X := X)) f)).mp h0)
        ((normToMetricHom (𝕜 := 𝕜) (X := X)) g) hgf
    · have h0le : (normToMetricHom (𝕜 := 𝕜) (X := X)) 0 ≤ (normToMetricHom (𝕜 := 𝕜) (X := X)) f :=
        fun x y => f.apply_nonneg (x - y)
      rw [← hmin _ ⟨0, (normToMetricHom (𝕜 := 𝕜) (X := X)).map_zero⟩ h0le]
      simp
  exists_primitive_le' := by
    rintro _ ⟨f, rfl⟩
    refine ⟨0, ⟨0, (normToMetricHom (𝕜 := 𝕜) (X := X)).map_zero⟩, ?_,
      fun x y => ((normToMetricHom (𝕜 := 𝕜) (X := X)) f).nonneg x y⟩
    rintro _ ⟨g, rfl⟩ hg0; ext x y
    exact le_antisymm (hg0 x y) (((normToMetricHom (𝕜 := 𝕜) (X := X)) g).nonneg x y)

@[simp]
theorem mem_normToMetricRangeSubEVS {ρ : MetricOrZero X} :
    ρ ∈ (normToMetricRangeSubEVS (𝕜 := 𝕜) (X := X)) ↔
      ∃ f : NormOrZero 𝕜 X, (normToMetricHom (𝕜 := 𝕜) (X := X)) f = ρ :=
  Iff.rfl

/-- `normToMetricHom` is continuous (`l:normcont`). -/
theorem normToMetricHom_continuous :
    Continuous (normToMetricHom (𝕜 := 𝕜) (X := X)) := by
  refine MetricOrZero.isInducing_eval.continuous_iff.mpr (continuous_pi fun q => ?_)
  exact (continuous_apply (q.1 - q.2)).comp NormOrZero.isInducing_eval.continuous

/-- `normToMetricHom` is a topological embedding (`IsInducing`). -/
theorem normToMetricHom_isInducing :
    IsInducing (normToMetricHom (𝕜 := 𝕜) (X := X)) := by
  refine isInducing_iff_nhds.mpr fun f => le_antisymm
    (normToMetricHom_continuous (𝕜 := 𝕜) (X := X)).continuousAt.tendsto.le_comap fun S hS => ?_
  rw [NormOrZero.isInducing_eval.nhds_eq_comap, Filter.mem_comap] at hS
  rcases hS with ⟨T, hT, hTsub⟩
  let π : (X × X → ℝ) → (X → ℝ) := fun u x => u (x, 0)
  have hπ : Continuous π := continuous_pi fun x => continuous_apply (x, 0)
  have hT' : T ∈ 𝓝 (π fun q : X × X => (normToMetricHom (𝕜 := 𝕜) (X := X)) f q.1 q.2) := by
    simpa [π] using hT
  rw [MetricOrZero.isInducing_eval.nhds_eq_comap, Filter.comap_comap, Filter.mem_comap]
  refine ⟨π ⁻¹' T, hπ.continuousAt hT', fun g hg => hTsub ?_⟩
  simpa [π] using hg

/-- Image of a basic open set under `normToMetricHom` (`l:normopen`). -/
theorem normToMetricHom_image_basic_open {n : ℕ} (x : Fin n → X) (U : Fin n → Set ℝ) :
    (normToMetricHom (𝕜 := 𝕜) (X := X)) ''
        (⋂ i : Fin n, {f : NormOrZero 𝕜 X | f (x i) ∈ U i}) =
      (⋂ i : Fin n, {ρ : MetricOrZero X | ρ (x i) 0 ∈ U i}) ∩
        Set.range (normToMetricHom (𝕜 := 𝕜) (X := X)) := by
  ext ρ
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range]
  exact ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨fun i => by simpa using hf i, f, rfl⟩,
    by rintro ⟨hρ, f, rfl⟩; exact ⟨f, fun i => by simpa using hρ i, rfl⟩⟩

/-- Bijection between `NormOrZero 𝕜 X` and `normToMetricRangeSubEVS`. -/
@[expose]
noncomputable def normToMetricRangeEquiv :
    NormOrZero 𝕜 X ≃ (normToMetricRangeSubEVS (𝕜 := 𝕜) (X := X)) where
  toFun f := ⟨(normToMetricHom (𝕜 := 𝕜) (X := X)) f, mem_normToMetricRangeSubEVS.mpr ⟨f, rfl⟩⟩
  invFun ρ := Classical.choose (mem_normToMetricRangeSubEVS.mp ρ.2)
  left_inv f := normToMetricHom_injective
    (Classical.choose_spec (mem_normToMetricRangeSubEVS.mp
      (mem_normToMetricRangeSubEVS.mpr ⟨f, rfl⟩)))
  right_inv ρ := Subtype.ext (Classical.choose_spec (mem_normToMetricRangeSubEVS.mp ρ.2))

@[simp]
theorem normToMetricRangeEquiv_apply (f : NormOrZero 𝕜 X) :
    ((normToMetricRangeEquiv (𝕜 := 𝕜) (X := X)) f : MetricOrZero X) =
      (normToMetricHom (𝕜 := 𝕜) (X := X)) f :=
  rfl

@[simp]
theorem normToMetricHom_normToMetricRangeEquiv_symm
    (ρ : normToMetricRangeSubEVS (𝕜 := 𝕜) (X := X)) :
    (normToMetricHom (𝕜 := 𝕜) (X := X))
      ((normToMetricRangeEquiv (𝕜 := 𝕜) (X := X)).symm ρ) = ρ :=
  Classical.choose_spec (mem_normToMetricRangeSubEVS.mp ρ.2)

/-- Homeomorphism between `NormOrZero 𝕜 X` and `normToMetricRangeSubEVS` (`t:normtopmor`). -/
@[expose]
noncomputable def normToMetricRangeHomeomorph :
    NormOrZero 𝕜 X ≃ₜ (normToMetricRangeSubEVS (𝕜 := 𝕜) (X := X)) :=
  (normToMetricRangeEquiv (𝕜 := 𝕜) (X := X)).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.mp (normToMetricHom_isInducing (𝕜 := 𝕜) (X := X)))

/-- `normToMetricRangeEquiv` is an open map onto `normToMetricRangeSubEVS` (`l:normopen`). -/
theorem normToMetricRange_isOpenMap :
    IsOpenMap (normToMetricRangeEquiv (𝕜 := 𝕜) (X := X)) :=
  (normToMetricRangeHomeomorph (𝕜 := 𝕜) (X := X)).isOpenMap

/-- Topological order-isomorphism between `NormOrZero 𝕜 X` and `normToMetricRangeSubEVS`
(`t:normtopmor`). -/
@[expose]
noncomputable def normToMetricTopOrderIso :
    EVSTopOrderIso 𝕜 (NormOrZero 𝕜 X) (normToMetricRangeSubEVS (𝕜 := 𝕜) (X := X)) where
  toHomeomorph := normToMetricRangeHomeomorph (𝕜 := 𝕜) (X := X)
  map_add' f g := Subtype.ext ((normToMetricHom (𝕜 := 𝕜) (X := X)).map_add' f g)
  map_smul' α f := Subtype.ext ((normToMetricHom (𝕜 := 𝕜) (X := X)).map_smul' α f)
  map_le_map_iff' := by
    intro f g
    change (normToMetricHom (𝕜 := 𝕜) (X := X)) f ≤
      (normToMetricHom (𝕜 := 𝕜) (X := X)) g ↔ f ≤ g
    exact normToMetricHom_le_iff

end NormToMetricEmbedding

end Papers.arxiv_2411_15141
end
