module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Bornology.Absorbs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Convex Intersection Duality, Key Lemmas, and Approximability Support Functions

This module formalizes under standard Lean axioms the convex-analytic foundations for optimal
recovery of multivalued functions from `arXiv:2412.09894v1`: support functions, the polar-set
Minkowski gauge identity, dual cones, approximability sets and their support functions, Fenchel-type
duality for finite convex intersections, linear equality and cone intersection duality, and rotated
Lorentz cone counterexamples in $\mathbb{R}^3$ witnessing the need for constraint qualification.

## Main declarations

* `Papers.«arxiv-2412.09894».supportFun`, `Papers.«arxiv-2412.09894».polarSet`,
  `Papers.«arxiv-2412.09894».supportFun_iInter_pi`, and
  `Papers.«arxiv-2412.09894».supportFun_toENNReal_eq_iInf_polarSet`.
* `Papers.«arxiv-2412.09894».dualCone`, `Papers.«arxiv-2412.09894».strongDualCone`, and
  `Papers.«arxiv-2412.09894».supportFun_cone_eq`.
* `Papers.«arxiv-2412.09894».approxSet`, `Papers.«arxiv-2412.09894».epsApproxSet`,
  `Papers.«arxiv-2412.09894».supportFun_approxSet`, and
  `Papers.«arxiv-2412.09894».supportFun_epsApproxSet`.
* `Papers.«arxiv-2412.09894».thmMainDuality_weak`,
  `Papers.«arxiv-2412.09894».thmMainDuality_strongDual_weak`,
  `Papers.«arxiv-2412.09894».thmMainDuality_algebraic`, and
  `Papers.«arxiv-2412.09894».thmMainDuality_topological`.
* `Papers.«arxiv-2412.09894».lem1_weak`, `Papers.«arxiv-2412.09894».lem1_strongDual_weak`,
  `Papers.«arxiv-2412.09894».lem1_algebraic`, `Papers.«arxiv-2412.09894».lem1_matrix_algebraic`,
  `Papers.«arxiv-2412.09894».lem1_matrix_topological`, `Papers.«arxiv-2412.09894».lem2_weak`,
  `Papers.«arxiv-2412.09894».lem2_strongDual_weak`, `Papers.«arxiv-2412.09894».lem2_algebraic`,
  and `Papers.«arxiv-2412.09894».lem2_topological`.
* `Papers.«arxiv-2412.09894».thmMainDuality_lorentz_counterexample`,
  `Papers.«arxiv-2412.09894».lem1_lorentz_counterexample`, and
  `Papers.«arxiv-2412.09894».lem2_lorentz_counterexample`.

## Source correspondence

* Subsection `\label{SubSecLem}` (`main.tex`, lines 824–976):
  `\label{Lem1}` -> `lem1_*`; `\label{Lem2}` -> `dualCone`, `strongDualCone`, `supportFun_cone_eq`,
  `lem2_*`; `\label{ThmMainDuality}` and `\label{MainDuality}` -> `thmMainDuality_*`.
* Subsection `\label{SubSecAbs}` (`main.tex`, lines 984–993): `supportFun`, `polarSet`,
  `supportFun_toENNReal_eq_iInf_polarSet`, `supportFun_iInter_pi`.
* Subsection `\label{SubSecTwoPart}` (`main.tex`, lines 1103–1133): `\label{GenApproxSets}` and
  `\label{SupFunAppSet}` -> `approxSet`, `epsApproxSet`, `supportFun_approxSet`,
  `supportFun_epsApproxSet`.
-/

public section

open scoped BigOperators NNReal Pointwise Topology

namespace Papers.arxiv_2412_09894

/-! ### Internal helpers -/

private theorem ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private theorem ereal_sum_ne_bot {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem ereal_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf_bot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot fun i hi ↦ hf_bot i (Finset.mem_of_mem_erase hi))
private theorem sub_image_eq_setOf_add_mem {F : Type*} [AddCommGroup F] (S : Set F) (f₀ : F) :
    ((· - f₀) '' S) = {h : F | h + f₀ ∈ S} := by
  ext h; exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ by simpa using hx,
    fun hh ↦ ⟨h + f₀, hh, add_sub_cancel_right h f₀⟩⟩

private theorem sum_erase_eq_sum_subtype {M : Type*} [AddCommMonoid M] {K : ℕ} (k₀ : Fin K)
    (g : {k : Fin K // k ≠ k₀} → M) (f : Fin K → M)
    (hf : ∀ (k : Fin K) (hk : k ≠ k₀), f k = g ⟨k, hk⟩) :
    (∑ k ∈ Finset.univ.erase k₀, f k) = ∑ i : {k : Fin K // k ≠ k₀}, g i :=
  Finset.sum_bij (fun k hk ↦ ⟨k, Finset.ne_of_mem_erase hk⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨k, hk⟩ _ ↦ ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩)
    (fun k hk ↦ hf k (Finset.ne_of_mem_erase hk))

private theorem continuous_sum_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Support functions -/

section AlgebraicSupportFun
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The support function $\eta \mapsto \sup_{f \in S} \eta(f)$ of a subset $S \subseteq F$
evaluated at an algebraic linear functional $\eta \in F^*$, valued in `EReal`. -/
noncomputable def supportFun (S : Set F) (η : Module.Dual ℝ F) : EReal :=
  sSup ((fun f ↦ (η f : EReal)) '' S)

/-- Unfolding identity for `supportFun`. -/
theorem supportFun_def (S : Set F) (η : Module.Dual ℝ F) :
    supportFun S η = sSup ((fun f ↦ (η f : EReal)) '' S) := by rfl

/-- The support function of the empty set is `⊥` ($-\infty$). -/
@[simp, grind =]
theorem supportFun_empty (η : Module.Dual ℝ F) : supportFun (∅ : Set F) η = ⊥ := by
  simp [supportFun]

/-- Pointwise evaluation at any member of $S$ is bounded above by `supportFun S η`. -/
theorem le_supportFun_of_mem {S : Set F} {η : Module.Dual ℝ F} {f : F} (hf : f ∈ S) :
    (η f : EReal) ≤ supportFun S η := by exact le_sSup ⟨f, hf, rfl⟩

/-- Upper-bound characterization of `supportFun S η`. -/
theorem supportFun_le_iff {S : Set F} {η : Module.Dual ℝ F} {b : EReal} :
    supportFun S η ≤ b ↔ ∀ f ∈ S, (η f : EReal) ≤ b := by simp [supportFun, sSup_le_iff]

/-- Set-inclusion monotonicity of `supportFun`. -/
theorem supportFun_mono {S T : Set F} (hST : S ⊆ T) (η : Module.Dual ℝ F) :
    supportFun S η ≤ supportFun T η := by exact sSup_le_sSup (Set.image_mono hST)

/-- The support function of any nonempty set at the zero functional is `0`. -/
@[simp]
theorem supportFun_zero_of_nonempty {S : Set F} (hS : S.Nonempty) : supportFun S 0 = 0 := by
  refine le_antisymm (supportFun_le_iff.mpr fun _ _ ↦ by simp) ?_
  rcases hS with ⟨f₀, hf₀⟩
  simpa using le_supportFun_of_mem (η := 0) hf₀

/-- The support function of a nonempty set never takes the value `⊥`. -/
theorem supportFun_ne_bot_of_nonempty {S : Set F} (hS : S.Nonempty) (η : Module.Dual ℝ F) :
    supportFun S η ≠ ⊥ := by
  rcases hS with ⟨f₀, hf₀⟩
  exact fun hbot ↦ EReal.coe_ne_bot (η f₀) (le_bot_iff.mp (hbot ▸ le_supportFun_of_mem hf₀))

/-- If $0 \in S$, then `supportFun S η` is nonnegative for every $\eta \in F^*$. -/
theorem supportFun_nonneg_of_zero_mem {S : Set F} (h0 : (0 : F) ∈ S) (η : Module.Dual ℝ F) :
    0 ≤ supportFun S η := by simpa using le_supportFun_of_mem (η := η) h0

private theorem supportFun_eq_top_of_forall_gt {S : Set F} {η : Module.Dual ℝ F}
    (h : ∀ r : ℝ, ∃ f ∈ S, r < η f) : supportFun S η = ⊤ := by
  rcases h 0 with ⟨f₀, hf₀, -⟩
  by_contra hntop
  lift supportFun S η to ℝ using ⟨hntop, supportFun_ne_bot_of_nonempty ⟨f₀, hf₀⟩ η⟩ with M hM
  rcases h M with ⟨f, hf, hgt⟩
  linarith [EReal.coe_le_coe_iff.mp (hM ▸ le_supportFun_of_mem (η := η) hf)]

private theorem supportFun_eq_top_of_ray {S : Set F} {η : Module.Dual ℝ F} (f₀ v : F)
    (hmem : ∀ t : ℝ, 0 < t → f₀ + t • v ∈ S) (hv : 0 < η v) : supportFun S η = ⊤ := by
  refine supportFun_eq_top_of_forall_gt fun r ↦ ?_
  let t : ℝ := (max (r - η f₀) 0 + 1) / η v
  refine ⟨f₀ + t • v, hmem t (div_pos (by positivity) hv), ?_⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne']
  linarith [le_max_left (r - η f₀) 0]

private theorem supportFun_eq_top_of_line {S : Set F} {η : Module.Dual ℝ F} (f₀ v : F)
    (hmem : ∀ t : ℝ, f₀ + t • v ∈ S) (hv : η v ≠ 0) : supportFun S η = ⊤ := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · refine supportFun_eq_top_of_ray f₀ (-v) (fun t _ ↦ ?_) (by simpa using hneg)
    simpa [smul_neg, ← neg_smul] using hmem (-t)
  · exact supportFun_eq_top_of_ray f₀ v (fun t _ ↦ hmem t) hpos

/-- Subadditivity of `supportFun` with respect to the dual functional. -/
theorem supportFun_add_le (S : Set F) (η₁ η₂ : Module.Dual ℝ F) :
    supportFun S (η₁ + η₂) ≤ supportFun S η₁ + supportFun S η₂ :=
  supportFun_le_iff.mpr fun _ hf ↦ by
    simp only [LinearMap.add_apply, EReal.coe_add]
    exact add_le_add (le_supportFun_of_mem hf) (le_supportFun_of_mem hf)

/-- Positive homogeneity of `supportFun` for positive real scalars. -/
theorem supportFun_smul_of_pos (S : Set F) (η : Module.Dual ℝ F) {t : ℝ} (ht : 0 < t) :
    supportFun S (t • η) = (t : EReal) * supportFun S η := by
  have h_le : ∀ (c : ℝ), 0 < c → ∀ (ξ : Module.Dual ℝ F),
      supportFun S (c • ξ) ≤ (c : EReal) * supportFun S ξ := fun c hc ξ ↦
    supportFun_le_iff.mpr fun _ hf ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_supportFun_of_mem hf) (EReal.coe_nonneg.mpr hc.le)
  apply le_antisymm (h_le t ht η)
  have h_inv := h_le t⁻¹ (inv_pos.mpr ht) (t • η)
  rw [inv_smul_smul₀ ht.ne'] at h_inv
  refine (mul_le_mul_of_nonneg_left h_inv (EReal.coe_nonneg.mpr ht.le)).trans ?_
  rcases eq_bot_or_bot_lt (supportFun S (t • η)) with hbot | hnbot
  · simp [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr ht),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))]
  · rcases eq_top_or_lt_top (supportFun S (t • η)) with htop | hntop
    · simp [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr ht),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))]
    · lift supportFun S (t • η) to ℝ using ⟨hntop.ne, hnbot.ne'⟩ with r
      norm_cast; rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- The support function of a singleton `{f}` evaluates $\eta$ at $f$. -/
@[simp]
theorem supportFun_singleton (f : F) (η : Module.Dual ℝ F) :
    supportFun ({f} : Set F) η = (η f : EReal) := by simp [supportFun]

/-- Product-set summation identity for `supportFun`: over a Cartesian product of nonempty sets
$K_n \subseteq F$, the support function of $\sum_n \eta_n \circ \mathrm{proj}_n$ equals the sum of
the component support functions. -/
theorem supportFun_iInter_pi {N : ℕ} (K : Fin N → Set F) (hK : ∀ n, (K n).Nonempty)
    (η : Fin N → Module.Dual ℝ F) :
    supportFun {f : Fin N → F | ∀ n, f n ∈ K n}
      (∑ n, (η n).comp (LinearMap.proj n)) = ∑ n, supportFun (K n) (η n) := by
  classical
  set P : Set (Fin N → F) := {f | ∀ n, f n ∈ K n}
  set Φ : Module.Dual ℝ (Fin N → F) := ∑ n, (η n).comp (LinearMap.proj n)
  have hΦ_apply : ∀ f : Fin N → F, Φ f = ∑ n, η n (f n) := fun f ↦ by simp [Φ, LinearMap.sum_apply]
  let g₀ : Fin N → F := fun n ↦ (hK n).some
  have hg₀ : g₀ ∈ P := fun n ↦ (hK n).some_mem
  apply le_antisymm
  · refine supportFun_le_iff.mpr fun f hf ↦ ?_
    rw [hΦ_apply, EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun n _ ↦ le_supportFun_of_mem (hf n)
  · have h_ne_bot : ∀ n, supportFun (K n) (η n) ≠ ⊥ :=
      fun n ↦ supportFun_ne_bot_of_nonempty (hK n) (η n)
    by_cases htop : ∃ n₀, supportFun (K n₀) (η n₀) = ⊤
    · rcases htop with ⟨n₀, hn₀⟩
      suffices hP_top : supportFun P Φ = ⊤ by simp [hP_top]
      refine supportFun_eq_top_of_forall_gt fun r ↦ ?_
      let rest : ℝ := ∑ n ∈ Finset.univ.erase n₀, η n (g₀ n)
      have hnotle : ¬ supportFun (K n₀) (η n₀) ≤ ((r - rest : ℝ) : EReal) :=
        hn₀ ▸ not_le_of_gt (EReal.coe_lt_top (r - rest))
      rw [supportFun_le_iff] at hnotle; push Not at hnotle
      rcases hnotle with ⟨v, hvK, hv_gt⟩
      let f : Fin N → F := Function.update g₀ n₀ v
      have hfP : f ∈ P := fun n ↦ by
        by_cases hn : n = n₀
        · subst hn; simpa [f] using hvK
        · simpa [f, hn] using hg₀ n
      refine ⟨f, hfP, ?_⟩
      rw [hΦ_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
      have hrest_eq : (∑ n ∈ Finset.univ.erase n₀, η n (f n)) = rest :=
        Finset.sum_congr rfl fun n hn ↦ by simp [f, Finset.ne_of_mem_erase hn]
      rw [hrest_eq]; simp only [f, Function.update_self]
      linarith [EReal.coe_lt_coe_iff.mp hv_gt]
    · push Not at htop
      let r : Fin N → ℝ := fun n ↦ (supportFun (K n) (η n)).toReal
      have hr : ∀ n, supportFun (K n) (η n) = (r n : EReal) :=
        fun n ↦ (EReal.coe_toReal (htop n) (h_ne_bot n)).symm
      simp_rw [hr, ← EReal.coe_finsetSum]
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simpa [hΦ_apply] using le_supportFun_of_mem (η := Φ) hg₀
      · by_cases hP_top : supportFun P Φ = ⊤
        · simp [hP_top]
        · lift supportFun P Φ to ℝ using ⟨hP_top, supportFun_ne_bot_of_nonempty ⟨g₀, hg₀⟩ Φ⟩
            with L hL_eq
          rw [EReal.coe_le_coe_iff]
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          have hex : ∀ n, ∃ v ∈ K n, r n - ε / (N : ℝ) < η n v := fun n ↦ by
            have hlt : ((r n - ε / (N : ℝ) : ℝ) : EReal) < supportFun (K n) (η n) := by
              rw [hr n, EReal.coe_lt_coe_iff]
              linarith [div_pos hε (Nat.cast_pos.mpr hN_pos)]
            by_contra! hle
            exact not_le_of_gt hlt (supportFun_le_iff.mpr fun v hv ↦
              EReal.coe_le_coe_iff.mpr (hle v hv))
          choose f hfK hf_gt using hex
          have hf_le : Φ f ≤ L :=
            EReal.coe_le_coe_iff.mp (hL_eq ▸ le_supportFun_of_mem (η := Φ) (S := P) hfK)
          have h1 : ∑ n : Fin N, (r n - ε / (N : ℝ)) < Φ f := by
            rw [hΦ_apply]
            exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
              fun n _ ↦ hf_gt n
          have h2 : (∑ n : Fin N, (r n - ε / (N : ℝ))) = (∑ n, r n) - ε := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
          linarith

/-- Formulation of `supportFun_iInter_pi` using `LinearMap.lsum`. -/
theorem supportFun_pi_lsum {N : ℕ} (K : Fin N → Set F) (hK : ∀ n, (K n).Nonempty)
    (η : Fin N → Module.Dual ℝ F) :
    supportFun {f : Fin N → F | ∀ n, f n ∈ K n}
      (LinearMap.lsum ℝ (fun _ : Fin N ↦ F) ℝ η) = ∑ n, supportFun (K n) (η n) := by
  have h_eq : LinearMap.lsum ℝ (fun _ : Fin N ↦ F) ℝ η =
      ∑ n, (η n).comp (LinearMap.proj n) :=
    LinearMap.ext fun f ↦ by simp [LinearMap.lsum_apply]
  rw [h_eq, supportFun_iInter_pi K hK η]

/-! ### Polar sets and Minkowski gauge identity -/

/-- The algebraic polar set $S^\circ = \{\eta \in F^* : \forall f \in S,\, \eta(f) \le 1\}$. -/
def polarSet (S : Set F) : Set (Module.Dual ℝ F) := {η | ∀ f ∈ S, η f ≤ 1}

/-- Membership in `polarSet S`. -/
@[simp, grind =]
theorem mem_polarSet_iff {S : Set F} {η : Module.Dual ℝ F} :
    η ∈ polarSet S ↔ ∀ f ∈ S, η f ≤ 1 := by rfl

/-- The polar set of any subset $S \subseteq F$ is convex. -/
theorem convex_polarSet (S : Set F) : Convex ℝ (polarSet S) := by
  intro η₁ hη₁ η₂ hη₂ a b ha hb hab f hf
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hη₁ f hf) ha, mul_le_mul_of_nonneg_left (hη₂ f hf) hb]

/-- The origin always belongs to `polarSet S`. -/
theorem zero_mem_polarSet (S : Set F) : (0 : Module.Dual ℝ F) ∈ polarSet S := by simp [polarSet]

private theorem mem_smul_polarSet_iff {S : Set F} {η : Module.Dual ℝ F} {t : ℝ} (ht : 0 < t) :
    η ∈ t • polarSet S ↔ supportFun S η ≤ (t : EReal) := by
  rw [supportFun_le_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ f hf
    exact EReal.coe_le_coe_iff.mpr
      (by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hξ f hf) ht.le)
  · intro hle
    refine ⟨t⁻¹ • η, fun f hf ↦ ?_, smul_inv_smul₀ ht.ne' η⟩
    simpa [smul_eq_mul, inv_mul_le_iff₀ ht] using EReal.coe_le_coe_iff.mp (hle f hf)

/-- When `0 ≤ supportFun S η`, the nonnegative support function coincides with the Minkowski
functional $\inf \{t > 0 : \eta \in t S^\circ\}$ of `polarSet S`. -/
theorem supportFun_toENNReal_eq_iInf_polarSet {S : Set F} {η : Module.Dual ℝ F}
    (h_nonneg : 0 ≤ supportFun S η) :
    (supportFun S η).toENNReal =
      ⨅ (t : {t : ℝ // 0 < t ∧ η ∈ t • polarSet S}), ENNReal.ofReal t.1 := by
  apply le_antisymm
  · refine le_iInf fun ⟨t, ht, hηt⟩ ↦ ?_
    simpa using EReal.toENNReal_le_toENNReal ((mem_smul_polarSet_iff ht).mp hηt)
  · by_cases htop : supportFun S η = ⊤
    · simp [htop]
    · have hbot : supportFun S η ≠ ⊥ := fun hb ↦
        not_le_of_gt EReal.bot_lt_zero (hb ▸ h_nonneg)
      lift supportFun S η to ℝ using ⟨htop, hbot⟩ with r hr_eq
      have hr : 0 ≤ r := EReal.coe_nonneg.mp h_nonneg
      rw [EReal.real_coe_toENNReal]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have ht_pos : 0 < r + (ε : ℝ) := add_pos_of_nonneg_of_pos hr (NNReal.coe_pos.mpr hε)
      have hηt : η ∈ (r + (ε : ℝ)) • polarSet S := by
        rw [mem_smul_polarSet_iff ht_pos, ← hr_eq, EReal.coe_le_coe_iff]
        linarith [(ε : ℝ≥0).coe_nonneg]
      let idx : {t : ℝ // 0 < t ∧ η ∈ t • polarSet S} := ⟨r + (ε : ℝ), ht_pos, hηt⟩
      calc (⨅ (t : {t : ℝ // 0 < t ∧ η ∈ t • polarSet S}), ENNReal.ofReal t.1)
          ≤ ENNReal.ofReal idx.1 := iInf_le _ idx
        _ = ENNReal.ofReal r + ε := by
          change ENNReal.ofReal (r + (ε : ℝ)) = ENNReal.ofReal r + ε
          rw [ENNReal.ofReal_add hr (ε : ℝ≥0).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- When $0 \in S$, `supportFun S η` is nonnegative for every $\eta \in F^*$ and coincides with
the Minkowski functional of `polarSet S`. -/
theorem supportFun_toENNReal_eq_iInf_polarSet_of_zero_mem {S : Set F} (h0 : (0 : F) ∈ S)
    (η : Module.Dual ℝ F) :
    (supportFun S η).toENNReal =
      ⨅ (t : {t : ℝ // 0 < t ∧ η ∈ t • polarSet S}), ENNReal.ofReal t.1 :=
  supportFun_toENNReal_eq_iInf_polarSet (supportFun_nonneg_of_zero_mem h0 η)

/-! ### Dual cones -/

/-- Algebraic dual cone $\mathcal{C}^{\mathrm{dual}} = \{\mu \in F^* : \forall f \in \mathcal{C},\,
\mu(f) \ge 0\}$. -/
def dualCone (C : Set F) : Set (Module.Dual ℝ F) := {μ | ∀ f ∈ C, 0 ≤ μ f}

/-- Membership characterization for `dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {C : Set F} {μ : Module.Dual ℝ F} :
    μ ∈ dualCone C ↔ ∀ f ∈ C, 0 ≤ μ f := by rfl

/-- The support function of a nonempty positively homogeneous cone takes the value `0` on
$-\mathcal{C}^{\mathrm{dual}}$ and `⊤` everywhere else. -/
theorem supportFun_cone_eq {C : Set F} (hC_ne : C.Nonempty)
    (hC_cone : ∀ (t : ℝ), 0 < t → ∀ f ∈ C, t • f ∈ C) (μ : Module.Dual ℝ F) :
    supportFun C μ = @ite _ (-μ ∈ dualCone C) (Classical.propDecidable _) 0 ⊤ := by
  split_ifs with h
  · refine le_antisymm (supportFun_le_iff.mpr fun f hf ↦
      EReal.coe_nonpos.mpr (by simpa using h f hf)) ?_
    rcases hC_ne with ⟨f₀, hf₀⟩
    by_cases htop : supportFun C μ = ⊤
    · simp [htop]
    · lift supportFun C μ to ℝ using ⟨htop, supportFun_ne_bot_of_nonempty ⟨f₀, hf₀⟩ μ⟩
        with r hr_eq
      rw [EReal.coe_nonneg]
      by_contra! hr_neg
      rcases eq_or_lt_of_le (show μ f₀ ≤ 0 by simpa using h f₀ hf₀) with hzero | hneg
      · have hle := le_supportFun_of_mem (η := μ) hf₀
        rw [← hr_eq, hzero] at hle
        exact not_lt_of_ge (EReal.coe_nonneg.mp hle) hr_neg
      · let t : ℝ := (-r / 2) / (-μ f₀)
        have htf : t • f₀ ∈ C := hC_cone t (div_pos (by linarith) (by linarith)) f₀ hf₀
        have hle := le_supportFun_of_mem (η := μ) htf
        have hval : μ (t • f₀) = r / 2 := by
          rw [map_smul, smul_eq_mul]; dsimp only [t]
          field_simp [ne_of_gt (neg_pos.mpr hneg)]
          exact mul_inv_cancel_right₀ hneg.ne r
        rw [← hr_eq, hval, EReal.coe_le_coe_iff] at hle; linarith
  · rw [mem_dualCone_iff] at h; push Not at h
    rcases h with ⟨f₀, hf₀, hf₀_neg⟩
    refine supportFun_eq_top_of_ray 0 f₀ (fun t ht ↦ ?_) (by simpa using hf₀_neg)
    simpa using hC_cone t ht f₀ hf₀

end AlgebraicSupportFun

/-- Continuous dual cone $\{\mu \in F' : \forall f \in \mathcal{C},\, \mu(f) \ge 0\}$. -/
def strongDualCone {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (C : Set F) : Set (StrongDual ℝ F) := {μ | ∀ f ∈ C, 0 ≤ μ f}

/-- Membership characterization for `strongDualCone`. -/
@[simp, grind =]
theorem mem_strongDualCone_iff {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {C : Set F} {μ : StrongDual ℝ F} : μ ∈ strongDualCone C ↔ ∀ f ∈ C, 0 ≤ μ f := by rfl

/-- Compatibility between `strongDualCone` and `dualCone` under coercion to `LinearMap`. -/
theorem mem_strongDualCone_iff_toLinearMap {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {C : Set F} {μ : StrongDual ℝ F} :
    μ ∈ strongDualCone C ↔ μ.toLinearMap ∈ dualCone C := by rfl

/-! ### Approximability sets and their support functions -/

section SeminormedApprox

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- General operator-weighted approximability set
$\mathcal{K}_{V,T} = \{f \in F : \mathrm{dist}_F(T f, V) \le 1\}$. -/
def approxSet (V : Submodule ℝ F) (T : F ≃L[ℝ] F) : Set F :=
  {f : F | Metric.infDist (T f) (V : Set F) ≤ 1}

/-- $\varepsilon$-approximability set $\{f \in F : \mathrm{dist}_F(f, V) \le \varepsilon\}$. -/
def epsApproxSet (V : Submodule ℝ F) (ε : ℝ) : Set F :=
  {f : F | Metric.infDist f (V : Set F) ≤ ε}

/-- Membership characterization for `approxSet`. -/
@[simp, grind =]
theorem mem_approxSet_iff {V : Submodule ℝ F} {T : F ≃L[ℝ] F} {f : F} :
    f ∈ approxSet V T ↔ Metric.infDist (T f) (V : Set F) ≤ 1 := by rfl

/-- Membership characterization for `epsApproxSet`. -/
@[simp, grind =]
theorem mem_epsApproxSet_iff {V : Submodule ℝ F} {ε : ℝ} {f : F} :
    f ∈ epsApproxSet V ε ↔ Metric.infDist f (V : Set F) ≤ ε := by rfl

private theorem infDist_submodule_combo_le (V : Submodule ℝ F) {x₁ x₂ : F} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.infDist (a • x₁ + b • x₂) (V : Set F) ≤
      a * Metric.infDist x₁ (V : Set F) + b * Metric.infDist x₂ (V : Set F) := by
  have hVne : (V : Set F).Nonempty := ⟨0, V.zero_mem⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases (Metric.infDist_lt_iff hVne).mp (lt_add_of_pos_right _ hδ) with ⟨v₁, hv₁, hdv₁⟩
  rcases (Metric.infDist_lt_iff hVne).mp (lt_add_of_pos_right _ hδ) with ⟨v₂, hv₂, hdv₂⟩
  calc Metric.infDist (a • x₁ + b • x₂) (V : Set F)
      ≤ dist (a • x₁ + b • x₂) (a • v₁ + b • v₂) :=
        Metric.infDist_le_dist_of_mem (V.add_mem (V.smul_mem a hv₁) (V.smul_mem b hv₂))
    _ = ‖a • (x₁ - v₁) + b • (x₂ - v₂)‖ := by rw [dist_eq_norm]; congr 1; module
    _ ≤ a * ‖x₁ - v₁‖ + b * ‖x₂ - v₂‖ := (norm_add_le _ _).trans <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (Metric.infDist x₁ (V : Set F) + δ) + b * (Metric.infDist x₂ (V : Set F) + δ) := by
      rw [← dist_eq_norm x₁ v₁, ← dist_eq_norm x₂ v₂]
      exact add_le_add (mul_le_mul_of_nonneg_left hdv₁.le ha)
        (mul_le_mul_of_nonneg_left hdv₂.le hb)
    _ = a * Metric.infDist x₁ (V : Set F) + b * Metric.infDist x₂ (V : Set F) + δ := by
      nlinarith

/-- `approxSet V T` is convex for every submodule $V$ and continuous linear equivalence $T$. -/
theorem convex_approxSet (V : Submodule ℝ F) (T : F ≃L[ℝ] F) : Convex ℝ (approxSet V T) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  simp only [mem_approxSet_iff, map_add, map_smul] at hf₁ hf₂ ⊢
  linarith [infDist_submodule_combo_le V (x₁ := T f₁) (x₂ := T f₂) ha hb hab,
    mul_le_mul_of_nonneg_left hf₁ ha, mul_le_mul_of_nonneg_left hf₂ hb]

/-- `epsApproxSet V ε` is convex for every submodule $V$ and radius $\varepsilon \in \mathbb{R}$. -/
theorem convex_epsApproxSet (V : Submodule ℝ F) (ε : ℝ) : Convex ℝ (epsApproxSet V ε) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  simp only [mem_epsApproxSet_iff] at hf₁ hf₂ ⊢
  have hsum : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith [infDist_submodule_combo_le V (x₁ := f₁) (x₂ := f₂) ha hb hab,
    mul_le_mul_of_nonneg_left hf₁ ha, mul_le_mul_of_nonneg_left hf₂ hb]

/-- The zero vector always belongs to `approxSet V T`. -/
theorem zero_mem_approxSet (V : Submodule ℝ F) (T : F ≃L[ℝ] F) : (0 : F) ∈ approxSet V T := by
  simp [approxSet, Metric.infDist_zero_of_mem V.zero_mem]

/-- When $0 \le \varepsilon$, the zero vector belongs to `epsApproxSet V ε`. -/
theorem zero_mem_epsApproxSet (V : Submodule ℝ F) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : F) ∈ epsApproxSet V ε := by
  simpa [epsApproxSet, Metric.infDist_zero_of_mem V.zero_mem] using hε

/-- For $\varepsilon > 0$, `epsApproxSet V ε` coincides with `approxSet` for the scaling
automorphism $\varepsilon^{-1} \mathrm{id}_F$. -/
theorem epsApproxSet_eq_approxSet (V : Submodule ℝ F) {ε : ℝ} (hε : 0 < ε) :
    epsApproxSet V ε =
      approxSet V (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne'))) := by
  have hVne : (V : Set F).Nonempty := ⟨0, V.zero_mem⟩
  ext f
  simp only [mem_epsApproxSet_iff, mem_approxSet_iff, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0]
  constructor
  · intro hf
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases (Metric.infDist_lt_iff hVne).mp (hf.trans_lt (by nlinarith : ε < ε * (1 + δ)))
      with ⟨v, hvV, hdv⟩
    calc Metric.infDist (ε⁻¹ • f) (V : Set F)
        ≤ dist (ε⁻¹ • f) (ε⁻¹ • v) := Metric.infDist_le_dist_of_mem (V.smul_mem ε⁻¹ hvV)
      _ = ε⁻¹ * dist f v := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      _ ≤ 1 + δ := (inv_mul_le_iff₀ hε).mpr hdv.le
  · intro hf
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases (Metric.infDist_lt_iff hVne).mp (hf.trans_lt (lt_add_of_pos_right 1 (div_pos hδ hε)))
      with ⟨w, hwV, hdw⟩
    calc Metric.infDist f (V : Set F)
        ≤ dist f (ε • w) := Metric.infDist_le_dist_of_mem (V.smul_mem ε hwV)
      _ = ε * dist (ε⁻¹ • f) w := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : f - ε • w = ε • (ε⁻¹ • f - w) := by rw [smul_sub, smul_inv_smul₀ hε.ne']
        rw [heq, norm_smul, Real.norm_of_nonneg hε.le]
      _ ≤ ε + δ := by
        have := mul_le_mul_of_nonneg_left hdw.le hε.le
        rwa [mul_add, mul_one, mul_div_cancel₀ _ hε.ne'] at this

/-- Strict distance bound $\mathrm{dist}_F(T f, V) < 1$ implies
$f \in \mathrm{int}(\mathcal{K}_{V,T})$. -/
theorem mem_interior_approxSet_of_infDist_lt_one {V : Submodule ℝ F} {T : F ≃L[ℝ] F} {f : F}
    (hf : Metric.infDist (T f) (V : Set F) < 1) : f ∈ interior (approxSet V T) :=
  interior_maximal (fun _ hg ↦ le_of_lt hg)
    (isOpen_lt ((Metric.continuous_infDist_pt (V : Set F)).comp T.continuous) continuous_const) hf

/-- Strict distance bound $\mathrm{dist}_F(f, V) < \varepsilon$ implies
$f \in \mathrm{int}(\mathrm{epsApproxSet}\, V\, \varepsilon)$. -/
theorem mem_interior_epsApproxSet_of_infDist_lt {V : Submodule ℝ F} {ε : ℝ} {f : F}
    (hf : Metric.infDist f (V : Set F) < ε) : f ∈ interior (epsApproxSet V ε) :=
  interior_maximal (fun _ hg ↦ le_of_lt hg)
    (isOpen_lt (Metric.continuous_infDist_pt (V : Set F)) continuous_const) hf

/-- Closed-form support function of `epsApproxSet V ε` for any subspace $V \subseteq F$,
$\varepsilon \ge 0$, and continuous linear functional $\eta \in F'$: it equals
$\varepsilon \|\eta\|$ when $\eta|_V = 0$ and $+\infty$ otherwise. -/
theorem supportFun_epsApproxSet (V : Submodule ℝ F) {ε : ℝ} (hε : 0 ≤ ε) (η : StrongDual ℝ F) :
    supportFun (epsApproxSet V ε) η.toLinearMap =
      @ite _ (∀ v ∈ V, η v = 0) (Classical.propDecidable _) ((ε * ‖η‖ : ℝ) : EReal) ⊤ := by
  have hVne : (V : Set F).Nonempty := ⟨0, V.zero_mem⟩
  split_ifs with hV
  · apply le_antisymm
    · refine supportFun_le_iff.mpr fun f hf ↦ EReal.coe_le_coe_iff.mpr ?_
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let δ' : ℝ := δ / (‖η‖ + 1)
      have hlt : Metric.infDist f (V : Set F) < ε + δ' :=
        (mem_epsApproxSet_iff.mp hf).trans_lt (lt_add_of_pos_right ε (div_pos hδ (by positivity)))
      rcases (Metric.infDist_lt_iff hVne).mp hlt with ⟨v, hvV, hdv⟩
      have hη_sub : η.toLinearMap f = η (f - v) := by
        change η f = η (f - v); rw [map_sub, hV v hvV, sub_zero]
      calc η.toLinearMap f = η (f - v) := hη_sub
        _ ≤ ‖η‖ * ‖f - v‖ := (Real.le_norm_self _).trans (η.le_opNorm (f - v))
        _ ≤ ‖η‖ * (ε + δ') := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hdv.le (norm_nonneg η)
        _ ≤ ε * ‖η‖ + δ := by
          have h1 : ‖η‖ * δ' ≤ δ := by
            simp only [δ']; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg η]
          linarith
    · rcases eq_or_lt_of_le hε with rfl | hε_pos
      · simpa using supportFun_nonneg_of_zero_mem (zero_mem_epsApproxSet V le_rfl) η.toLinearMap
      · by_cases htop : supportFun (epsApproxSet V ε) η.toLinearMap = ⊤
        · simp [htop]
        · have h0 : (0 : F) ∈ epsApproxSet V ε := zero_mem_epsApproxSet V hε
          lift supportFun (epsApproxSet V ε) η.toLinearMap to ℝ using
            ⟨htop, supportFun_ne_bot_of_nonempty ⟨0, h0⟩ η.toLinearMap⟩ with M hM_eq
          have hM_nonneg : 0 ≤ M :=
            EReal.coe_nonneg.mp (hM_eq ▸ supportFun_nonneg_of_zero_mem h0 η.toLinearMap)
          rw [EReal.coe_le_coe_iff]
          refine (le_div_iff₀' hε_pos).mp (η.opNorm_le_bound (div_nonneg hM_nonneg hε) fun g ↦ ?_)
          rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
          · rw [← hg0, mul_zero, norm_le_zero_iff]
            by_contra hηg
            have hline : supportFun (epsApproxSet V ε) η.toLinearMap = ⊤ :=
              supportFun_eq_top_of_line 0 g (fun t ↦ by
                rw [zero_add, mem_epsApproxSet_iff]
                calc Metric.infDist (t • g) (V : Set F)
                    ≤ dist (t • g) 0 := Metric.infDist_le_dist_of_mem V.zero_mem
                  _ = |t| * ‖g‖ := by rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
                  _ ≤ ε := by rw [← hg0, mul_zero]; exact hε) hηg
            exact EReal.coe_ne_top M (hM_eq.trans hline)
          · let u : F := (ε / ‖g‖) • g
            have hu_norm : ‖u‖ = ε := by
              simp [u, norm_smul, Real.norm_of_nonneg (div_nonneg hε hg_pos.le),
                div_mul_cancel₀ ε hg_pos.ne']
            have hu_mem : u ∈ epsApproxSet V ε := (Metric.infDist_le_dist_of_mem V.zero_mem).trans
              (by rw [dist_zero_right, hu_norm])
            have hnu_mem : -u ∈ epsApproxSet V ε :=
              (Metric.infDist_le_dist_of_mem V.zero_mem).trans
                (by rw [dist_zero_right, norm_neg, hu_norm])
            have h1 : η u ≤ M :=
              EReal.coe_le_coe_iff.mp (hM_eq ▸ le_supportFun_of_mem (η := η.toLinearMap) hu_mem)
            have h2_raw :=
              EReal.coe_le_coe_iff.mp (hM_eq ▸ le_supportFun_of_mem (η := η.toLinearMap) hnu_mem)
            have h2 : -η u ≤ M := by simpa using h2_raw
            have habs : ‖η u‖ ≤ M := by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
            have hηu : ‖η u‖ = (ε / ‖g‖) * ‖η g‖ := by
              simp [u, map_smul, Real.norm_of_nonneg (div_nonneg hε hg_pos.le)]
            rw [hηu, div_mul_eq_mul_div, div_le_iff₀ hg_pos] at habs
            rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]; linarith
  · push Not at hV
    rcases hV with ⟨v₀, hv₀, hηv₀⟩
    refine supportFun_eq_top_of_line 0 v₀ (fun t ↦ ?_) hηv₀
    rw [zero_add, mem_epsApproxSet_iff, Metric.infDist_zero_of_mem (V.smul_mem t hv₀)]
    exact hε

/-- Closed-form support function of `approxSet V T` for any subspace $V \subseteq F$, continuous
linear equivalence $T : F \simeq_L F$, and $\eta \in F'$: it equals $\|\eta \circ T^{-1}\|_{F'}$
when $(\eta \circ T^{-1})|_V = 0$ and $+\infty$ otherwise. -/
theorem supportFun_approxSet (V : Submodule ℝ F) (T : F ≃L[ℝ] F) (η : StrongDual ℝ F) :
    supportFun (approxSet V T) η.toLinearMap =
      @ite _ (∀ v ∈ V, (η.comp (T.symm : F →L[ℝ] F)) v = 0) (Classical.propDecidable _)
        ((‖η.comp (T.symm : F →L[ℝ] F)‖ : ℝ) : EReal) ⊤ := by
  set ξ : StrongDual ℝ F := η.comp (T.symm : F →L[ℝ] F)
  have himg : ((fun f ↦ (η.toLinearMap f : EReal)) '' approxSet V T) =
      ((fun g ↦ (ξ.toLinearMap g : EReal)) '' epsApproxSet V 1) := by
    ext z
    exact ⟨fun ⟨f, hf, he⟩ ↦ ⟨T f, hf, he ▸ by simp [ξ]⟩,
      fun ⟨g, hg, he⟩ ↦ ⟨T.symm g, by simpa [mem_approxSet_iff] using hg, he ▸ by simp [ξ]⟩⟩
  have hsup : supportFun (approxSet V T) η.toLinearMap =
      supportFun (epsApproxSet V 1) ξ.toLinearMap := congrArg sSup himg
  rw [hsup, supportFun_epsApproxSet V zero_le_one ξ, one_mul]

end SeminormedApprox

private theorem exists_mem_submodule_infDist_eq_norm_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : Submodule ℝ F) [FiniteDimensional ℝ V] (x : F) :
    ∃ v ∈ V, Metric.infDist x (V : Set F) = ‖x - v‖ := by
  let K₀ : Set V := {v : V | dist (v : F) x ≤ dist (0 : F) x}
  have hK₀_closed : IsClosed K₀ :=
    isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const
  have hK₀_bdd : Bornology.IsBounded K₀ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V)]
    refine ⟨2 * ‖x‖, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(v : F)‖ ≤ 2 * ‖x‖
    have hv' : ‖(v : F) - x‖ ≤ ‖x‖ := by simpa [K₀, dist_eq_norm] using hv
    calc ‖(v : F)‖ = ‖((v : F) - x) + x‖ := by abel_nf
      _ ≤ ‖(v : F) - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 2 * ‖x‖ := by linarith
  have himg_eq : Subtype.val '' K₀ = (V : Set F) ∩ Metric.closedBall x (dist (0 : F) x) := by
    ext y
    exact ⟨fun ⟨⟨y, hyV⟩, hyK, he⟩ ↦ he ▸ ⟨hyV, Metric.mem_closedBall.mpr hyK⟩,
      fun ⟨hyV, hyB⟩ ↦ ⟨⟨y, hyV⟩, Metric.mem_closedBall.mp hyB, rfl⟩⟩
  have ht_compact : IsCompact ((V : Set F) ∩ Metric.closedBall x (dist (0 : F) x)) :=
    himg_eq ▸ (Metric.isCompact_of_isClosed_isBounded hK₀_closed hK₀_bdd).image
      continuous_subtype_val
  rcases ht_compact.exists_infDist_eq_dist ⟨0, V.zero_mem, Metric.mem_closedBall.mpr le_rfl⟩ x
    with ⟨v, ⟨hvV, -⟩, hdist⟩
  rw [Metric.infDist_inter_closedBall_of_mem V.zero_mem, dist_eq_norm] at hdist
  exact ⟨v, hvV, hdist⟩

/-- When $V$ is finite-dimensional in a normed space $F$, membership in `approxSet V T` is
attained by an element $v \in V$ satisfying $\|T f - v\| \le 1$. -/
theorem mem_approxSet_iff_exists_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ F) [FiniteDimensional ℝ V] (T : F ≃L[ℝ] F) (f : F) :
    f ∈ approxSet V T ↔ ∃ v ∈ V, ‖T f - v‖ ≤ 1 := by
  rw [mem_approxSet_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨v, hvV, hnorm⟩ ↦
    (Metric.infDist_le_dist_of_mem hvV).trans (by rwa [dist_eq_norm])⟩
  rcases exists_mem_submodule_infDist_eq_norm_sub V (T f) with ⟨v, hvV, hv_eq⟩
  exact ⟨v, hvV, hv_eq ▸ hf⟩

/-- When $V$ is finite-dimensional in a normed space $F$, membership in `epsApproxSet V ε` is
attained by an element $v \in V$ satisfying $\|f - v\| \le \varepsilon$. -/
theorem mem_epsApproxSet_iff_exists_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : Submodule ℝ F) [FiniteDimensional ℝ V] (ε : ℝ) (f : F) :
    f ∈ epsApproxSet V ε ↔ ∃ v ∈ V, ‖f - v‖ ≤ ε := by
  rw [mem_epsApproxSet_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨v, hvV, hnorm⟩ ↦
    (Metric.infDist_le_dist_of_mem hvV).trans (by rwa [dist_eq_norm])⟩
  rcases exists_mem_submodule_infDist_eq_norm_sub V f with ⟨v, hvV, hv_eq⟩
  exact ⟨v, hvV, hv_eq ▸ hf⟩

/-! ### Convex intersection duality -/

/-- Unconditional weak duality for the support function of a finite intersection
$\bigcap_{k=1}^K \mathcal{C}_k$ over the algebraic dual $F^*$. -/
theorem thmMainDuality_weak {F : Type*} [AddCommGroup F] [Module ℝ F] {K : ℕ}
    (C : Fin K → Set F) (η : Module.Dual ℝ F) :
    supportFun (⋂ k, C k) η ≤
      ⨅ μ : {μ : Fin K → Module.Dual ℝ F // ∑ k, μ k = η},
        ∑ k, supportFun (C k) (μ.1 k) := by
  refine le_iInf fun ⟨μ, hμ⟩ ↦ supportFun_le_iff.mpr fun f hf ↦ ?_
  rw [show (η f : EReal) = ∑ k, (μ k f : EReal) by
    rw [← hμ, LinearMap.sum_apply, EReal.coe_finsetSum]]
  exact Finset.sum_le_sum fun k _ ↦ le_supportFun_of_mem (Set.mem_iInter.mp hf k)

/-- Unconditional weak duality for the support function of a finite intersection
$\bigcap_{k=1}^K \mathcal{C}_k$ over the continuous dual $F'$. -/
theorem thmMainDuality_strongDual_weak {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {K : ℕ} (C : Fin K → Set F) (η : StrongDual ℝ F) :
    supportFun (⋂ k, C k) η.toLinearMap ≤
      ⨅ μ : {μ : Fin K → StrongDual ℝ F // ∑ k, μ k = η},
        ∑ k, supportFun (C k) (μ.1 k).toLinearMap := by
  refine le_iInf fun ⟨μ, hμ⟩ ↦ supportFun_le_iff.mpr fun f hf ↦ ?_
  have happly : η f = ∑ k, μ k f := by rw [← hμ, FunLike.coe_sum, Finset.sum_apply]
  have hηf : (η.toLinearMap f : EReal) = ∑ k, ((μ k).toLinearMap f : EReal) := by
    simpa [EReal.coe_finsetSum] using congrArg (fun r : ℝ ↦ (r : EReal)) happly
  exact hηf ▸ Finset.sum_le_sum fun k _ ↦ le_supportFun_of_mem (Set.mem_iInter.mp hf k)

private def intersectionCone {F : Type*} [AddCommGroup F] [Module ℝ F] {K : ℕ} (k₀ : Fin K)
    (D : Fin K → Set F) (hD_conv : ∀ k, Convex ℝ (D k)) (η : Module.Dual ℝ F) (L₀ : ℝ) :
    PointedCone ℝ (({k : Fin K // k ≠ k₀} → F) × ℝ) where
  carrier := {p | (p.1 = 0 ∧ 0 ≤ p.2) ∨
    ∃ (t : ℝ) (h₀ : F) (h : {k : Fin K // k ≠ k₀} → F),
      0 < t ∧ h₀ ∈ D k₀ ∧ (∀ i, h i ∈ D i.1) ∧
      p.1 = t • (fun i ↦ h i - h₀) ∧ t * (L₀ - η h₀) ≤ p.2}
  zero_mem' := Or.inl ⟨rfl, le_rfl⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ ⟨u, r⟩ hp
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · exact Or.inl ⟨by simp, by simp⟩
    · rcases hp with ⟨rfl, hr⟩ | ⟨t, h₀, h, ht, hh₀, hh, rfl, hr⟩
      · exact Or.inl ⟨by simp, mul_nonneg hc_pos.le hr⟩
      · refine Or.inr ⟨c * t, h₀, h, mul_pos hc_pos ht, hh₀, hh, ?_, ?_⟩
        · change c • (t • fun i ↦ h i - h₀) = (c * t) • fun i ↦ h i - h₀; rw [mul_smul]
        · change (c * t) * (L₀ - η h₀) ≤ c * r
          exact mul_assoc c t _ ▸ mul_le_mul_of_nonneg_left hr hc_pos.le
  add_mem' := by
    rintro ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ hp₁ hp₂
    rcases hp₁ with ⟨rfl, hr₁⟩ | ⟨t₁, h₀₁, h₁, ht₁, hh₀₁, hh₁, rfl, hr₁⟩
    · rcases hp₂ with ⟨rfl, hr₂⟩ | ⟨t₂, h₀₂, h₂, ht₂, hh₀₂, hh₂, rfl, hr₂⟩
      · exact Or.inl ⟨by simp, add_nonneg hr₁ hr₂⟩
      · exact Or.inr ⟨t₂, h₀₂, h₂, ht₂, hh₀₂, hh₂, by simp,
          by change t₂ * (L₀ - η h₀₂) ≤ r₁ + r₂; linarith⟩
    · rcases hp₂ with ⟨rfl, hr₂⟩ | ⟨t₂, h₀₂, h₂, ht₂, hh₀₂, hh₂, rfl, hr₂⟩
      · exact Or.inr ⟨t₁, h₀₁, h₁, ht₁, hh₀₁, hh₁, by simp,
          by change t₁ * (L₀ - η h₀₁) ≤ r₁ + r₂; linarith⟩
      · let t : ℝ := t₁ + t₂
        have ht : 0 < t := add_pos ht₁ ht₂
        let a : ℝ := t₁ / t
        let b : ℝ := t₂ / t
        have ha : 0 ≤ a := div_nonneg ht₁.le ht.le
        have hb : 0 ≤ b := div_nonneg ht₂.le ht.le
        have hab : a + b = 1 := by simp only [a, b, ← add_div]; exact div_self ht.ne'
        have hta : t * a = t₁ := mul_div_cancel₀ t₁ ht.ne'
        have htb : t * b = t₂ := mul_div_cancel₀ t₂ ht.ne'
        have hh₀_mem : a • h₀₁ + b • h₀₂ ∈ D k₀ := hD_conv k₀ hh₀₁ hh₀₂ ha hb hab
        have hh_mem : ∀ i : {k : Fin K // k ≠ k₀}, a • h₁ i + b • h₂ i ∈ D i.1 :=
          fun i ↦ hD_conv i.1 (hh₁ i) (hh₂ i) ha hb hab
        refine Or.inr ⟨t, a • h₀₁ + b • h₀₂, fun i ↦ a • h₁ i + b • h₂ i, ht,
          hh₀_mem, hh_mem, ?_, ?_⟩
        · ext i
          simp only [Prod.fst_add, Pi.add_apply, Pi.smul_apply]
          calc t₁ • (h₁ i - h₀₁) + t₂ • (h₂ i - h₀₂)
              = (t * a) • (h₁ i - h₀₁) + (t * b) • (h₂ i - h₀₂) := by rw [hta, htb]
            _ = t • (a • h₁ i + b • h₂ i - (a • h₀₁ + b • h₀₂)) := by module
        · change t * (L₀ - η (a • h₀₁ + b • h₀₂)) ≤ r₁ + r₂
          have hη : η (a • h₀₁ + b • h₀₂) = a * η h₀₁ + b * η h₀₂ := by
            simp [map_add, map_smul, smul_eq_mul]
          have hid : t * (L₀ - η (a • h₀₁ + b • h₀₂)) =
              t₁ * (L₀ - η h₀₁) + t₂ * (L₀ - η h₀₂) := by
            calc t * (L₀ - η (a • h₀₁ + b • h₀₂))
                = t * ((a + b) * L₀ - (a * η h₀₁ + b * η h₀₂)) := by rw [hab, one_mul, hη]
              _ = (t * a) * (L₀ - η h₀₁) + (t * b) * (L₀ - η h₀₂) := by ring
              _ = t₁ * (L₀ - η h₀₁) + t₂ * (L₀ - η h₀₂) := by rw [hta, htb]
          linarith

/-- Algebraic strong convex intersection duality: if $f_0 \in \bigcap_k \mathcal{C}_k$ and
$\mathcal{C}_k - f_0$ is absorbent for every $k \ne k_0$, then there exist linear functionals
$\mu_1, \ldots, \mu_K \in F^*$ summing to $\eta$ whose support function sum attains
`supportFun (⋂ k, C k) η`. -/
theorem thmMainDuality_algebraic {F : Type*} [AddCommGroup F] [Module ℝ F] {K : ℕ}
    (C : Fin K → Set F) (hC : ∀ k, Convex ℝ (C k)) (η : Module.Dual ℝ F)
    {f₀ : F} (hf₀ : f₀ ∈ ⋂ k, C k) (k₀ : Fin K)
    (h_abs : ∀ k ≠ k₀, Absorbent ℝ ((· - f₀) '' C k)) :
    ∃ μ : Fin K → Module.Dual ℝ F,
      (∑ k, μ k = η) ∧ ∑ k, supportFun (C k) (μ k) = supportFun (⋂ k, C k) η := by
  classical
  have hf₀k : ∀ k, f₀ ∈ C k := fun k ↦ Set.mem_iInter.mp hf₀ k
  by_cases htop : supportFun (⋂ k, C k) η = ⊤
  · let μ : Fin K → Module.Dual ℝ F := fun k ↦ if k = k₀ then η else 0
    refine ⟨μ, by simp [μ], ?_⟩
    rw [htop]
    refine ereal_sum_eq_top_of_mem
      (fun k _ ↦ supportFun_ne_bot_of_nonempty ⟨f₀, hf₀k k⟩ (μ k)) (Finset.mem_univ k₀) ?_
    simp only [μ, ↓reduceIte]
    exact eq_top_iff.mpr (htop ▸ supportFun_mono (Set.iInter_subset C k₀) η)
  · lift supportFun (⋂ k, C k) η to ℝ using
      ⟨htop, supportFun_ne_bot_of_nonempty ⟨f₀, hf₀⟩ η⟩ with M hM_eq
    let L₀ : ℝ := M - η f₀
    let I := {k : Fin K // k ≠ k₀}
    let D : Fin K → Set F := fun k ↦ {h : F | h + f₀ ∈ C k}
    have hD0 : ∀ k, (0 : F) ∈ D k := fun k ↦ by simpa [D] using hf₀k k
    have hD_conv : ∀ k, Convex ℝ (D k) := fun k h₁ hh₁ h₂ hh₂ a b ha hb hab ↦ by
      change (a • h₁ + b • h₂) + f₀ ∈ C k
      have heq : (a • h₁ + b • h₂) + f₀ = a • (h₁ + f₀) + b • (h₂ + f₀) := by
        calc (a • h₁ + b • h₂) + f₀ = a • h₁ + b • h₂ + (a + b) • f₀ := by rw [hab, one_smul]
          _ = a • (h₁ + f₀) + b • (h₂ + f₀) := by module
      exact heq ▸ hC k hh₁ hh₂ ha hb hab
    have hD_abs : ∀ i : I, Absorbent ℝ (D i.1) := fun i ↦ by
      rw [show D i.1 = ((· - f₀) '' C i.1) from (sub_image_eq_setOf_add_mem (C i.1) f₀).symm]
      exact h_abs i.1 i.2
    let s := intersectionCone k₀ D hD_conv η L₀
    let p_dom : Submodule ℝ ((I → F) × ℝ) := LinearMap.ker (LinearMap.fst ℝ (I → F) ℝ)
    let f_pmap : ((I → F) × ℝ) →ₗ.[ℝ] ℝ :=
      ⟨p_dom, (LinearMap.snd ℝ (I → F) ℝ).comp p_dom.subtype⟩
    have hf_nonneg : ∀ x : f_pmap.domain, (x : (I → F) × ℝ) ∈ s → 0 ≤ f_pmap x := by
      rintro ⟨⟨u, r⟩, hu0 : u = 0⟩ hs
      change 0 ≤ r
      rcases hs with ⟨_, hr⟩ | ⟨t, h₀, h, ht, hh₀, hh, hu_eq, hr⟩
      · exact hr
      · subst hu0
        have hh_eq : ∀ i : I, h i = h₀ := fun i ↦ by
          simpa [ht.ne', sub_eq_zero] using congr_fun hu_eq.symm i
        have hmem_inter : h₀ + f₀ ∈ ⋂ k, C k := Set.mem_iInter.mpr fun k ↦ by
          by_cases hk : k = k₀
          · subst hk; exact hh₀
          · exact hh_eq ⟨k, hk⟩ ▸ hh ⟨k, hk⟩
        have hle := EReal.coe_le_coe_iff.mp (hM_eq ▸ le_supportFun_of_mem (η := η) hmem_inter)
        rw [map_add] at hle
        exact le_trans (mul_nonneg ht.le (by dsimp only [L₀]; linarith)) hr
    have hf_dense : ∀ y : (I → F) × ℝ, ∃ x : f_pmap.domain, (x : (I → F) × ℝ) + y ∈ s := by
      rintro ⟨u, r⟩
      choose b hb_pos hb_mem using fun i : I ↦ (hD_abs i (u i)).exists_pos
      let t : ℝ := 1 + ∑ i : I, b i
      have ht_pos : 0 < t := add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ ↦ (hb_pos i).le)
      have hex_h : ∀ i : I, ∃ w ∈ D i.1, t • w = u i := fun i ↦ by
        refine hb_mem i t ?_ rfl
        rw [Real.norm_of_nonneg ht_pos.le]
        linarith [Finset.single_le_sum (fun j _ ↦ (hb_pos j).le) (Finset.mem_univ i)]
      choose h hhD hth using hex_h
      exact ⟨⟨(0, t * L₀ - r), rfl⟩,
        Or.inr ⟨t, 0, h, ht_pos, hD0 k₀, hhD, funext fun i ↦ by simp [hth i], by simp⟩⟩
    rcases riesz_extension s f_pmap hf_nonneg hf_dense with ⟨g, hg_dom, hg_nonneg⟩
    have hg0 : ∀ r : ℝ, g (0, r) = r := fun r ↦ hg_dom ⟨(0, r), rfl⟩
    let μ_I : I → Module.Dual ℝ F :=
      fun i ↦ -g.comp ((LinearMap.inl ℝ (I → F) ℝ).comp (LinearMap.single ℝ (fun _ : I ↦ F) i))
    have hg_fst : ∀ u : I → F, g (u, 0) = -∑ i : I, μ_I i (u i) := fun u ↦ by
      have hu : u = ∑ i : I, LinearMap.single ℝ (fun _ : I ↦ F) i (u i) := by
        ext j; simp [Pi.single_apply]
      change (g.comp (LinearMap.inl ℝ (I → F) ℝ)) u = -∑ i : I, μ_I i (u i)
      rw [hu, map_sum]; simp [μ_I]
    let μ : Fin K → Module.Dual ℝ F :=
      fun k ↦ if hk : k = k₀ then η - ∑ i : I, μ_I i else μ_I ⟨k, hk⟩
    have hμ_k₀ : μ k₀ = η - ∑ i : I, μ_I i := by simp [μ]
    have hμ_sum : ∑ k, μ k = η := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hμ_k₀,
        sum_erase_eq_sum_subtype k₀ μ_I μ (fun k hk ↦ by simp [μ, hk]), sub_add_cancel]
    have hge : supportFun (⋂ k, C k) η ≤ ∑ k, supportFun (C k) (μ k) :=
      (thmMainDuality_weak C η).trans
        (iInf_le (fun ν : {ν : Fin K → Module.Dual ℝ F // ∑ k, ν k = η} ↦
          ∑ k, supportFun (C k) (ν.1 k)) ⟨μ, hμ_sum⟩)
    refine ⟨μ, hμ_sum, le_antisymm ?_ (by rwa [hM_eq])⟩
    rw [← supportFun_iInter_pi C (fun k ↦ ⟨f₀, hf₀k k⟩) μ, supportFun_le_iff]
    intro x hx
    let h₀ : F := x k₀ - f₀
    let h : I → F := fun i ↦ x i.1 - f₀
    have hp_mem : (fun i : I ↦ h i - h₀, L₀ - η h₀) ∈ s :=
      Or.inr ⟨1, h₀, h, one_pos, by simpa [D, h₀] using hx k₀,
        fun i ↦ by simpa [D, h] using hx i.1, (one_smul ℝ _).symm, (one_mul _).le⟩
    have hgnonneg : 0 ≤ g (fun i : I ↦ h i - h₀, L₀ - η h₀) := hg_nonneg _ hp_mem
    rw [show g (fun i : I ↦ h i - h₀, L₀ - η h₀) =
      g (fun i : I ↦ h i - h₀, 0) + g (0, L₀ - η h₀) by rw [← map_add]; simp,
      hg_fst, hg0] at hgnonneg
    have hbound_D : μ k₀ h₀ + ∑ i : I, μ_I i (h i) ≤ L₀ := by
      have h1 : (η - ∑ i : I, μ_I i) h₀ + ∑ i : I, μ_I i (h i) =
          η h₀ + ∑ i : I, μ_I i (h i - h₀) := by
        simp [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, Finset.sum_sub_distrib]; ring
      rw [hμ_k₀, h1]; linarith
    have hsum_h : (∑ k, μ k (x k - f₀)) = μ k₀ h₀ + ∑ i : I, μ_I i (h i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      exact congrArg (μ k₀ h₀ + ·) (sum_erase_eq_sum_subtype k₀ (fun i ↦ μ_I i (h i))
        (fun k ↦ μ k (x k - f₀)) fun k hk ↦ by simp [μ, hk, h])
    have hsub : (∑ k, μ k (x k - f₀)) = (∑ k, μ k (x k)) - η f₀ := by
      simp_rw [map_sub, Finset.sum_sub_distrib]; rw [← LinearMap.sum_apply, hμ_sum]
    dsimp only [L₀] at hbound_D
    rw [EReal.coe_le_coe_iff]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    linarith

private theorem continuous_of_bounded_above_nhds_zero {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (φ : Module.Dual ℝ F) {U : Set F} (hU : U ∈ 𝓝 (0 : F)) {B : ℝ}
    (hB : ∀ x ∈ U, φ x ≤ B) : Continuous φ := by
  refine continuous_of_tendsto_nhds_zero φ (Metric.nhds_basis_ball.tendsto_right_iff.mpr ?_)
  intro ε hε
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by positivity
  have hB_lt : ∀ x ∈ U, φ x < M := fun x hx ↦
    (hB x hx).trans_lt (by linarith [le_max_left B 0])
  let c : ℝ := M / ε
  have hc_pos : 0 < c := div_pos hM_pos hε
  have hV₁ : (fun x : F ↦ c • x) ⁻¹' U ∈ 𝓝 (0 : F) :=
    (continuous_const_smul c).continuousAt.preimage_mem_nhds (by simpa using hU)
  have hV₂ : (fun x : F ↦ (-c) • x) ⁻¹' U ∈ 𝓝 (0 : F) :=
    (continuous_const_smul (-c)).continuousAt.preimage_mem_nhds (by simpa using hU)
  refine Filter.mem_of_superset (Filter.inter_mem hV₁ hV₂) ?_
  rintro x ⟨hx₁, hx₂⟩
  have hcM : M = c * ε := (div_mul_cancel₀ M hε.ne').symm
  have h1 : φ x < ε := by
    have := hB_lt (c • x) hx₁; rw [map_smul, smul_eq_mul] at this; nlinarith
  have h2 : -φ x < ε := by
    have := hB_lt ((-c) • x) hx₂; rw [map_smul, smul_eq_mul] at this; nlinarith
  change φ x ∈ Metric.ball 0 ε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith, h1⟩

private theorem shift_mem_nhds_zero_of_mem_interior {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [IsTopologicalAddGroup F] {S : Set F} {f₀ : F} (hf₀ : f₀ ∈ interior S) :
    {h : F | h + f₀ ∈ S} ∈ 𝓝 (0 : F) :=
  (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.mp hf₀)

/-- Topological strong convex intersection duality: in any real topological vector space $F$, if
$f_0 \in \bigcap_k \mathcal{C}_k$ and $f_0 \in \mathrm{int}(\mathcal{C}_k)$ for every $k \ne k_0$,
then there exist continuous linear functionals $\mu_1, \ldots, \mu_K \in F'$ summing to $\eta$
whose support function sum attains `supportFun (⋂ k, C k) η.toLinearMap`. -/
theorem thmMainDuality_topological {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {K : ℕ}
    (C : Fin K → Set F) (hC : ∀ k, Convex ℝ (C k)) (η : StrongDual ℝ F)
    {f₀ : F} (hf₀ : f₀ ∈ ⋂ k, C k) (k₀ : Fin K)
    (h_int : ∀ k ≠ k₀, f₀ ∈ interior (C k)) :
    ∃ μ : Fin K → StrongDual ℝ F,
      (∑ k, μ k = η) ∧
        ∑ k, supportFun (C k) (μ k).toLinearMap = supportFun (⋂ k, C k) η.toLinearMap := by
  classical
  have hf₀k : ∀ k, f₀ ∈ C k := fun k ↦ Set.mem_iInter.mp hf₀ k
  by_cases htop : supportFun (⋂ k, C k) η.toLinearMap = ⊤
  · let μ : Fin K → StrongDual ℝ F := fun k ↦ if k = k₀ then η else 0
    refine ⟨μ, by simp [μ], ?_⟩
    rw [htop]
    refine ereal_sum_eq_top_of_mem
      (fun k _ ↦ supportFun_ne_bot_of_nonempty ⟨f₀, hf₀k k⟩ (μ k).toLinearMap)
      (Finset.mem_univ k₀) ?_
    simp only [μ, ↓reduceIte]
    exact eq_top_iff.mpr (htop ▸ supportFun_mono (Set.iInter_subset C k₀) η.toLinearMap)
  · have h_nhds : ∀ k ≠ k₀, ((· - f₀) '' C k) ∈ 𝓝 (0 : F) := fun k hk ↦ by
      rw [sub_image_eq_setOf_add_mem]; exact shift_mem_nhds_zero_of_mem_interior (h_int k hk)
    rcases thmMainDuality_algebraic C hC η.toLinearMap hf₀ k₀
      (fun k hk ↦ absorbent_nhds_zero (h_nhds k hk)) with ⟨μ_alg, hsum_alg, heq_alg⟩
    have h_ne_bot : ∀ k ∈ Finset.univ, supportFun (C k) (μ_alg k) ≠ ⊥ :=
      fun k _ ↦ supportFun_ne_bot_of_nonempty ⟨f₀, hf₀k k⟩ (μ_alg k)
    have h_ne_top : ∀ k, supportFun (C k) (μ_alg k) ≠ ⊤ := fun k hk_top ↦
      htop (heq_alg ▸ ereal_sum_eq_top_of_mem h_ne_bot (Finset.mem_univ k) hk_top)
    have h_cont_ne : ∀ k ≠ k₀, Continuous (μ_alg k) := fun k hk ↦ by
      let M_k : ℝ := (supportFun (C k) (μ_alg k)).toReal
      have hM_k : supportFun (C k) (μ_alg k) = (M_k : EReal) :=
        (EReal.coe_toReal (h_ne_top k) (h_ne_bot k (Finset.mem_univ k))).symm
      refine continuous_of_bounded_above_nhds_zero (μ_alg k) (h_nhds k hk)
        (B := M_k - μ_alg k f₀) fun h ⟨x, hx, he⟩ ↦ ?_
      have hle := EReal.coe_le_coe_iff.mp (hM_k ▸ le_supportFun_of_mem (η := μ_alg k) hx)
      subst he; rw [map_sub]; linarith
    have h_cont : ∀ k, Continuous (μ_alg k) := fun k ↦ by
      by_cases hk : k = k₀
      · subst hk
        have hk₀_eq : μ_alg k = η.toLinearMap - ∑ j ∈ Finset.univ.erase k, μ_alg j := by
          rw [← hsum_alg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right]
        have hfn : (μ_alg k : F → ℝ) = fun x ↦ η x - ∑ j ∈ Finset.univ.erase k, μ_alg j x := by
          ext x; rw [hk₀_eq, LinearMap.sub_apply, LinearMap.sum_apply]; rfl
        rw [hfn]
        exact η.continuous.sub (continuous_sum_finset _ _ fun j hj ↦
          h_cont_ne j (Finset.ne_of_mem_erase hj))
      · exact h_cont_ne k hk
    let μ : Fin K → StrongDual ℝ F := fun k ↦ ⟨μ_alg k, h_cont k⟩
    refine ⟨μ, ?_, heq_alg⟩
    ext x; simpa [μ, FunLike.coe_sum, Finset.sum_apply, LinearMap.sum_apply] using
      LinearMap.congr_fun hsum_alg x

/-! ### Linear equality constraint duality -/

/-- Unconditional weak duality for maximizing $\eta(f)$ subject to $f \in \mathcal{C}$ and
$A f = b$ over algebraic dual spaces. -/
theorem lem1_weak {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (C : Set F) (A : F →ₗ[ℝ] G) (b : G) (η : Module.Dual ℝ F) :
    supportFun (C ∩ A ⁻¹' {b}) η ≤
      ⨅ μ : Module.Dual ℝ G, (μ b : EReal) + supportFun C (η - μ.comp A) := by
  refine le_iInf fun μ ↦ supportFun_le_iff.mpr fun f ⟨hfC, hfA⟩ ↦ ?_
  have hdecomp : (η f : EReal) = (μ b : EReal) + ((η - μ.comp A) f : EReal) := by
    rw [← EReal.coe_add]; congr 1; simp [show A f = b from hfA]
  exact hdecomp ▸ add_le_add le_rfl (le_supportFun_of_mem hfC)

/-- Unconditional weak duality for maximizing $\eta(f)$ subject to $f \in \mathcal{C}$ and
$A f = b$ over continuous dual spaces. -/
theorem lem1_strongDual_weak {F G : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace G] [AddCommGroup G] [Module ℝ G]
    (C : Set F) (A : F →L[ℝ] G) (b : G) (η : StrongDual ℝ F) :
    supportFun (C ∩ A ⁻¹' {b}) η.toLinearMap ≤
      ⨅ μ : StrongDual ℝ G, (μ b : EReal) + supportFun C (η - μ.comp A).toLinearMap :=
  (lem1_weak C A.toLinearMap b η.toLinearMap).trans <| le_iInf fun μ ↦
    iInf_le (fun ξ : Module.Dual ℝ G ↦
      (ξ b : EReal) + supportFun C (η.toLinearMap - ξ.comp A.toLinearMap)) μ.toLinearMap

private theorem affine_preimage_ker_and_supportFun {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (A : F →ₗ[ℝ] G) {b : G} {f₀ : F} (hf₀A : A f₀ = b)
    {ξ : Module.Dual ℝ F} (h_ntop : supportFun (A ⁻¹' {b}) ξ ≠ ⊤) :
    LinearMap.ker A ≤ LinearMap.ker ξ ∧ supportFun (A ⁻¹' {b}) ξ = (ξ f₀ : EReal) := by
  have hker : LinearMap.ker A ≤ LinearMap.ker ξ := fun h hhA ↦ by
    rw [LinearMap.mem_ker] at hhA ⊢
    by_contra hξh
    exact h_ntop (supportFun_eq_top_of_line f₀ h
      (fun t ↦ by simp [map_add, map_smul, hhA, hf₀A]) hξh)
  refine ⟨hker, le_antisymm (supportFun_le_iff.mpr fun f hf ↦ ?_)
    (le_supportFun_of_mem (S := A ⁻¹' {b}) hf₀A)⟩
  have hsub : f - f₀ ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, show A f = b from hf, hf₀A, sub_self]
  have hξ_eq : ξ f = ξ f₀ := sub_eq_zero.mp (map_sub ξ f f₀ ▸ hker hsub)
  rw [hξ_eq]

/-- Algebraic strong duality for linear equality constraints $f \in \mathcal{C},\, A f = b$ under
absorbency of $\mathcal{C} - f_0$ at a feasible point $f_0$. -/
theorem lem1_algebraic {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {C : Set F} (hC : Convex ℝ C) (A : F →ₗ[ℝ] G) (b : G) (η : Module.Dual ℝ F)
    {f₀ : F} (hf₀C : f₀ ∈ C) (hf₀A : A f₀ = b)
    (h_abs : Absorbent ℝ {h : F | h + f₀ ∈ C}) :
    ∃ μ : Module.Dual ℝ G,
      (μ b : EReal) + supportFun C (η - μ.comp A) = supportFun (C ∩ A ⁻¹' {b}) η := by
  by_cases htop : supportFun (C ∩ A ⁻¹' {b}) η = ⊤
  · refine ⟨0, ?_⟩
    have hC_top : supportFun C η = ⊤ :=
      eq_top_iff.mpr (htop ▸ supportFun_mono Set.inter_subset_left η)
    simp [htop, hC_top]
  · let C_fam : Fin 2 → Set F := ![A ⁻¹' {b}, C]
    have hC_fam : ∀ k, Convex ℝ (C_fam k) := fun k ↦ by
      fin_cases k
      · exact (convex_singleton b).linear_preimage A
      · exact hC
    have hinter : (⋂ k, C_fam k) = C ∩ A ⁻¹' {b} := by
      ext x; simp [C_fam, Fin.forall_fin_two, and_comm]
    have h_abs_fam : ∀ k ≠ (0 : Fin 2), Absorbent ℝ ((· - f₀) '' C_fam k) := fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · simpa [C_fam, sub_image_eq_setOf_add_mem] using h_abs
    rcases thmMainDuality_algebraic C_fam hC_fam η (hinter.symm ▸ ⟨hf₀C, hf₀A⟩) 0 h_abs_fam
      with ⟨ν, hν_sum, hν_eq⟩
    rw [Fin.sum_univ_two] at hν_sum hν_eq
    rw [hinter] at hν_eq
    have hν1 : ν 1 = η - ν 0 := eq_sub_of_add_eq' hν_sum
    have hν0_ne_top : supportFun (A ⁻¹' {b}) (ν 0) ≠ ⊤ := fun h0_top ↦ htop <| by
      rw [← hν_eq]
      change supportFun (A ⁻¹' {b}) (ν 0) + supportFun C (ν 1) = ⊤
      exact h0_top ▸ EReal.top_add_of_ne_bot (supportFun_ne_bot_of_nonempty ⟨f₀, hf₀C⟩ (ν 1))
    rcases affine_preimage_ker_and_supportFun A hf₀A hν0_ne_top with ⟨hker, hsup_aff⟩
    let μ_range : LinearMap.range A →ₗ[ℝ] ℝ :=
      ((LinearMap.ker A).liftQ (ν 0) hker).comp A.quotKerEquivRange.symm.toLinearMap
    rcases μ_range.exists_extend with ⟨μ, hμ_ext⟩
    have hμA : μ.comp A = ν 0 := LinearMap.ext fun x ↦ by
      have hx := LinearMap.congr_fun hμ_ext (A.rangeRestrict x)
      have hq : A.quotKerEquivRange.symm (A.rangeRestrict x) = Submodule.Quotient.mk x :=
        A.quotKerEquivRange.symm_apply_eq.mpr
          (Subtype.ext (LinearMap.quotKerEquivRange_apply_mk A x).symm)
      change μ (A x) = ν 0 x
      change μ (A x) = ((LinearMap.ker A).liftQ (ν 0) hker)
        (A.quotKerEquivRange.symm (A.rangeRestrict x)) at hx
      rwa [hq, Submodule.liftQ_apply] at hx
    have hμb : μ b = ν 0 f₀ := by rw [← hf₀A, ← LinearMap.comp_apply, hμA]
    exact ⟨μ, by rw [hμb, ← hsup_aff, hμA, ← hν1]; exact hν_eq⟩

/-- Block-matrix algebraic strong duality on $F^N$ for constraints $f \in \mathcal{C}$ and
$\sum_n A_{\ell, n} f_n = b_\ell$ ($\ell \in \mathrm{Fin}\, L$). -/
theorem lem1_matrix_algebraic {F : Type*} [AddCommGroup F] [Module ℝ F] {L N : ℕ}
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) {C : Set (Fin N → F)} (hC : Convex ℝ C)
    (η : Module.Dual ℝ (Fin N → F)) {f₀ : Fin N → F} (hf₀C : f₀ ∈ C)
    (hf₀A : ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (h_abs : Absorbent ℝ {h : Fin N → F | h + f₀ ∈ C}) :
    ∃ μ : Fin L → Module.Dual ℝ F,
      ((∑ ℓ, μ ℓ (b ℓ) : ℝ) : EReal) +
          supportFun C
            (η - ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).comp (LinearMap.proj n)) =
        supportFun {f ∈ C | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} η := by
  let A_lin : (Fin N → F) →ₗ[ℝ] (Fin L → F) :=
    LinearMap.pi fun ℓ ↦ ∑ n, A ℓ n • LinearMap.proj n
  have hf₀A' : A_lin f₀ = b := funext fun ℓ ↦ by simpa [A_lin, LinearMap.sum_apply] using hf₀A ℓ
  rcases lem1_algebraic hC A_lin b η hf₀C hf₀A' h_abs with ⟨μ_G, hμ_G⟩
  let μ : Fin L → Module.Dual ℝ F :=
    fun ℓ ↦ μ_G.comp (LinearMap.single ℝ (fun _ : Fin L ↦ F) ℓ)
  have hμ_apply : ∀ g : Fin L → F, μ_G g = ∑ ℓ, μ ℓ (g ℓ) := fun g ↦ by
    have hg : g = ∑ ℓ, LinearMap.single ℝ (fun _ : Fin L ↦ F) ℓ (g ℓ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hg, map_sum]
    rfl
  have hcomp : μ_G.comp A_lin = ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).comp (LinearMap.proj n) :=
    LinearMap.ext fun f ↦ by
      rw [LinearMap.comp_apply, hμ_apply]
      simp [A_lin, LinearMap.sum_apply, map_sum, map_smul, smul_eq_mul]
  have hset : (C ∩ A_lin ⁻¹' {b}) = {f ∈ C | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} := by
    ext f; simp [A_lin, funext_iff, LinearMap.sum_apply]
  exact ⟨μ, by rw [← hμ_apply b, ← hcomp, ← hset]; exact hμ_G⟩

private theorem exists_generalized_inverse {L N : ℕ} (A : Matrix (Fin L) (Fin N) ℝ) :
    ∃ B : Matrix (Fin N) (Fin L) ℝ, A * B * A = A := by
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin L → ℝ) := A.mulVecLin
  rcases T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict with ⟨g, hg⟩
  rcases g.exists_extend with ⟨S, hS⟩
  refine ⟨LinearMap.toMatrix' S, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun x ↦ ?_
  change T (S (T x)) = T x
  have hSx : S (T x) = g (T.rangeRestrict x) := by
    simpa using LinearMap.congr_fun hS (T.rangeRestrict x)
  exact hSx ▸ congrArg Subtype.val (LinearMap.congr_fun hg (T.rangeRestrict x))

/-- Block-matrix topological strong duality on $F^N$ for constraints $f \in \mathcal{C}$ and
$\sum_n A_{\ell, n} f_n = b_\ell$ ($\ell \in \mathrm{Fin}\, L$) under
$f_0 \in \mathrm{int}(\mathcal{C})$, requiring zero rank assumptions on $A$. -/
theorem lem1_matrix_topological {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {L N : ℕ}
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) {C : Set (Fin N → F)} (hC : Convex ℝ C)
    (η : StrongDual ℝ (Fin N → F)) {f₀ : Fin N → F} (hf₀_int : f₀ ∈ interior C)
    (hf₀A : ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ) :
    ∃ μ : Fin L → StrongDual ℝ F,
      ((∑ ℓ, μ ℓ (b ℓ) : ℝ) : EReal) +
          supportFun C
            (η.toLinearMap -
              ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).toLinearMap.comp (LinearMap.proj n)) =
        supportFun {f ∈ C | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} η.toLinearMap := by
  have hf₀C : f₀ ∈ C := interior_subset hf₀_int
  set S_feas : Set (Fin N → F) := {f ∈ C | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ}
  by_cases htop : supportFun S_feas η.toLinearMap = ⊤
  · refine ⟨0, ?_⟩
    have hC_top : supportFun C η.toLinearMap = ⊤ :=
      eq_top_iff.mpr (htop ▸ supportFun_mono (S := S_feas) (T := C) (fun _ hf ↦ hf.1) η.toLinearMap)
    simp [htop, hC_top]
  · rcases exists_generalized_inverse A with ⟨B, hABA⟩
    let A_op : (Fin N → F) →L[ℝ] (Fin L → F) :=
      ContinuousLinearMap.pi fun ℓ ↦ ∑ n, A ℓ n • ContinuousLinearMap.proj n
    let B_op : (Fin L → F) →L[ℝ] (Fin N → F) :=
      ContinuousLinearMap.pi fun n ↦ ∑ ℓ, B n ℓ • ContinuousLinearMap.proj ℓ
    have hABA_op : ∀ f : Fin N → F, A_op (B_op (A_op f)) = A_op f := fun f ↦ by
      ext ℓ
      simp only [A_op, B_op, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply]
      have step1 : (∑ n, A ℓ n • ∑ j, B n j • ∑ m, A j m • f m) =
          ∑ m, (∑ j, ∑ n, A ℓ n * B n j * A j m) • f m := by
        simp_rw [Finset.smul_sum, smul_smul, ← mul_assoc, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      have step2 : ∀ m, (∑ j, ∑ n, A ℓ n * B n j * A j m) = A ℓ m := fun m ↦ by
        simpa [Matrix.mul_apply, Finset.sum_mul] using congr_fun (congr_fun hABA ℓ) m
      rw [step1]; simp_rw [step2]
    have hf₀A' : A_op f₀ = b := funext fun ℓ ↦ by
      simpa [A_op, FunLike.coe_sum, Finset.sum_apply] using hf₀A ℓ
    have hset : (C ∩ A_op.toLinearMap ⁻¹' {b}) = S_feas := by
      ext f; simp [S_feas, A_op, funext_iff]
    have hU : {h : Fin N → F | h + f₀ ∈ C} ∈ 𝓝 (0 : Fin N → F) :=
      shift_mem_nhds_zero_of_mem_interior hf₀_int
    rcases lem1_algebraic hC A_op.toLinearMap b η.toLinearMap hf₀C hf₀A'
      (absorbent_nhds_zero hU) with ⟨μ_alg, hμ_alg⟩
    rw [hset] at hμ_alg
    set ξ_alg : Module.Dual ℝ (Fin N → F) := η.toLinearMap - μ_alg.comp A_op.toLinearMap
    have hξ_ntop : supportFun C ξ_alg ≠ ⊤ := fun hc_top ↦ htop <| by
      rw [← hμ_alg, hc_top, add_comm]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot (μ_alg b))
    let M : ℝ := (supportFun C ξ_alg).toReal
    have hM : supportFun C ξ_alg = (M : EReal) :=
      (EReal.coe_toReal hξ_ntop (supportFun_ne_bot_of_nonempty ⟨f₀, hf₀C⟩ ξ_alg)).symm
    have hξ_cont : Continuous ξ_alg :=
      continuous_of_bounded_above_nhds_zero ξ_alg hU (B := M - ξ_alg f₀) fun h hh ↦ by
        have hmemC : h + f₀ ∈ C := hh
        have hle := EReal.coe_le_coe_iff.mp (hM ▸ le_supportFun_of_mem (η := ξ_alg) hmemC)
        rw [map_add] at hle; linarith
    have hν0_cont : Continuous (μ_alg.comp A_op.toLinearMap) := by
      have hfn : (μ_alg.comp A_op.toLinearMap : (Fin N → F) → ℝ) = fun x ↦ η x - ξ_alg x := by
        ext x; simp [ξ_alg]
      exact hfn ▸ η.continuous.sub hξ_cont
    let ν₀ : StrongDual ℝ (Fin N → F) := ⟨μ_alg.comp A_op.toLinearMap, hν0_cont⟩
    let μ : Fin L → StrongDual ℝ F :=
      fun ℓ ↦ (ν₀.comp B_op).comp (ContinuousLinearMap.single ℝ (fun _ : Fin L ↦ F) ℓ)
    have hμ_decomp : ∀ g : Fin L → F, ν₀ (B_op g) = ∑ ℓ, μ ℓ (g ℓ) := fun g ↦ by
      conv_lhs => rw [show g = ∑ ℓ, ContinuousLinearMap.single ℝ (fun _ : Fin L ↦ F) ℓ (g ℓ)
        from funext fun j ↦ by simp [Pi.single_apply], map_sum, map_sum]
      rfl
    have hν0_factor : ∀ f : Fin N → F, μ_alg (A_op f) = ∑ ℓ, μ ℓ ((A_op f) ℓ) := fun f ↦ by
      rw [← hμ_decomp (A_op f)]
      change μ_alg (A_op f) = μ_alg (A_op (B_op (A_op f))); rw [hABA_op f]
    have hν0_lin : μ_alg.comp A_op.toLinearMap =
        ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).toLinearMap.comp (LinearMap.proj n) := LinearMap.ext fun f ↦ by
      rw [LinearMap.comp_apply, show A_op.toLinearMap f = A_op f from rfl, hν0_factor f]
      simp [A_op, LinearMap.sum_apply, map_sum, map_smul, smul_eq_mul]
    have hb_val : ∑ ℓ, μ ℓ (b ℓ) = μ_alg b := by rw [← hf₀A', hν0_factor f₀]
    exact ⟨μ, by rw [hb_val, ← hν0_lin]; exact hμ_alg⟩

/-! ### Convex cone intersection duality -/

/-- Unconditional weak duality for maximizing $\eta(f)$ over $K \cap \mathcal{C}$ where
$\mathcal{C}$ is a subset with algebraic dual cone `dualCone C_cone`. -/
theorem lem2_weak {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K_set C_cone : Set F) (η : Module.Dual ℝ F) :
    supportFun (K_set ∩ C_cone) η ≤
      ⨅ ν : {ν : Module.Dual ℝ F // ν - η ∈ dualCone C_cone}, supportFun K_set ν.1 := by
  refine le_iInf fun ⟨ν, hν⟩ ↦ supportFun_le_iff.mpr fun f ⟨hfK, hfC⟩ ↦ ?_
  have hle : η f ≤ ν f := by have := hν f hfC; simp only [LinearMap.sub_apply] at this; linarith
  exact (EReal.coe_le_coe_iff.mpr hle).trans (le_supportFun_of_mem hfK)

/-- Unconditional weak duality for maximizing $\eta(f)$ over $K \cap \mathcal{C}$ over the
continuous dual $F'$. -/
theorem lem2_strongDual_weak {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (K_set C_cone : Set F) (η : StrongDual ℝ F) :
    supportFun (K_set ∩ C_cone) η.toLinearMap ≤
      ⨅ ν : {ν : StrongDual ℝ F // ν - η ∈ strongDualCone C_cone},
        supportFun K_set ν.1.toLinearMap :=
  (lem2_weak K_set C_cone η.toLinearMap).trans <| le_iInf fun ⟨ν, hν⟩ ↦
    iInf_le (fun ξ : {ξ : Module.Dual ℝ F // ξ - η.toLinearMap ∈ dualCone C_cone} ↦
      supportFun K_set ξ.1) ⟨ν.toLinearMap, hν⟩

/-- Algebraic strong duality for intersecting a convex set $K$ with a convex cone $\mathcal{C}$
when either $K - f_0$ or $\mathcal{C} - f_0$ is absorbent at $f_0 \in K \cap \mathcal{C}$. -/
theorem lem2_algebraic {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K_set C_cone : Set F} (hK : Convex ℝ K_set) (hC : Convex ℝ C_cone)
    (hC_cone : ∀ (t : ℝ), 0 < t → ∀ f ∈ C_cone, t • f ∈ C_cone)
    (η : Module.Dual ℝ F) {f₀ : F} (hf₀ : f₀ ∈ K_set ∩ C_cone)
    (h_abs : Absorbent ℝ {h : F | h + f₀ ∈ K_set} ∨ Absorbent ℝ {h : F | h + f₀ ∈ C_cone}) :
    ∃ ν : Module.Dual ℝ F,
      ν - η ∈ dualCone C_cone ∧ supportFun K_set ν = supportFun (K_set ∩ C_cone) η := by
  by_cases htop : supportFun (K_set ∩ C_cone) η = ⊤
  · exact ⟨η, by simp [dualCone],
      by rw [htop, eq_top_iff, ← htop]; exact supportFun_mono Set.inter_subset_left η⟩
  · let C_fam : Fin 2 → Set F := ![K_set, C_cone]
    have hC_fam : ∀ k, Convex ℝ (C_fam k) := fun k ↦ by fin_cases k <;> assumption
    have hinter : (⋂ k, C_fam k) = K_set ∩ C_cone := by ext x; simp [C_fam, Fin.forall_fin_two]
    have hf₀_inter : f₀ ∈ ⋂ k, C_fam k := hinter.symm ▸ hf₀
    have hex_μ : ∃ μ : Fin 2 → Module.Dual ℝ F,
        (∑ k, μ k = η) ∧ ∑ k, supportFun (C_fam k) (μ k) = supportFun (K_set ∩ C_cone) η := by
      rcases h_abs with h_absK | h_absC
      · rcases thmMainDuality_algebraic C_fam hC_fam η hf₀_inter 1 (fun k hk ↦ by
          fin_cases k
          · simpa [C_fam, sub_image_eq_setOf_add_mem] using h_absK
          · exact absurd rfl hk) with ⟨μ, h1, h2⟩
        exact ⟨μ, h1, hinter ▸ h2⟩
      · rcases thmMainDuality_algebraic C_fam hC_fam η hf₀_inter 0 (fun k hk ↦ by
          fin_cases k
          · exact absurd rfl hk
          · simpa [C_fam, sub_image_eq_setOf_add_mem] using h_absC) with ⟨μ, h1, h2⟩
        exact ⟨μ, h1, hinter ▸ h2⟩
    rcases hex_μ with ⟨μ, hμ_sum, hμ_eq⟩
    rw [Fin.sum_univ_two] at hμ_sum hμ_eq
    change supportFun K_set (μ 0) + supportFun C_cone (μ 1) = supportFun (K_set ∩ C_cone) η at hμ_eq
    have hcone_val := supportFun_cone_eq ⟨f₀, hf₀.2⟩ hC_cone (μ 1)
    rw [show -μ 1 = μ 0 - η by rw [eq_sub_of_add_eq' hμ_sum, neg_sub]] at hcone_val
    split_ifs at hcone_val with hmem_dual
    · rw [hcone_val, add_zero] at hμ_eq
      exact ⟨μ 0, hmem_dual, hμ_eq⟩
    · exact absurd (hμ_eq ▸ hcone_val ▸ (add_comm (supportFun K_set (μ 0)) ⊤).trans
        (EReal.top_add_of_ne_bot (supportFun_ne_bot_of_nonempty ⟨f₀, hf₀.1⟩ (μ 0)))) htop

/-- Topological strong duality for intersecting a convex set $K$ with a convex cone $\mathcal{C}$
when $f_0 \in K \cap \mathcal{C}$ belongs to $\mathrm{int}(K)$ or $\mathrm{int}(\mathcal{C})$. -/
theorem lem2_topological {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {K_set C_cone : Set F} (hK : Convex ℝ K_set) (hC : Convex ℝ C_cone)
    (hC_cone : ∀ (t : ℝ), 0 < t → ∀ f ∈ C_cone, t • f ∈ C_cone)
    (η : StrongDual ℝ F) {f₀ : F} (hf₀ : f₀ ∈ K_set ∩ C_cone)
    (h_int : f₀ ∈ interior K_set ∨ f₀ ∈ interior C_cone) :
    ∃ ν : StrongDual ℝ F, ν - η ∈ strongDualCone C_cone ∧
      supportFun K_set ν.toLinearMap = supportFun (K_set ∩ C_cone) η.toLinearMap := by
  by_cases htop : supportFun (K_set ∩ C_cone) η.toLinearMap = ⊤
  · exact ⟨η, by simp [strongDualCone],
      by rw [htop, eq_top_iff, ← htop]; exact supportFun_mono Set.inter_subset_left η.toLinearMap⟩
  · have h_abs : Absorbent ℝ {h : F | h + f₀ ∈ K_set} ∨ Absorbent ℝ {h : F | h + f₀ ∈ C_cone} :=
      h_int.imp (fun h ↦ absorbent_nhds_zero (shift_mem_nhds_zero_of_mem_interior h))
        (fun h ↦ absorbent_nhds_zero (shift_mem_nhds_zero_of_mem_interior h))
    rcases lem2_algebraic hK hC hC_cone η.toLinearMap hf₀ h_abs with ⟨ν_alg, hν_dual, hν_eq⟩
    have hcont : Continuous ν_alg := by
      rcases h_int with hK_int | hC_int
      · have hntop : supportFun K_set ν_alg ≠ ⊤ := fun ht ↦ htop (hν_eq ▸ ht)
        let M : ℝ := (supportFun K_set ν_alg).toReal
        have hM : supportFun K_set ν_alg = (M : EReal) :=
          (EReal.coe_toReal hntop (supportFun_ne_bot_of_nonempty ⟨f₀, hf₀.1⟩ ν_alg)).symm
        refine continuous_of_bounded_above_nhds_zero ν_alg
          (shift_mem_nhds_zero_of_mem_interior hK_int) (B := M - ν_alg f₀) fun h hh ↦ ?_
        have hmemK : h + f₀ ∈ K_set := hh
        have hle := EReal.coe_le_coe_iff.mp (hM ▸ le_supportFun_of_mem (η := ν_alg) hmemK)
        rw [map_add] at hle; linarith
      · have hφ_cont : Continuous (η.toLinearMap - ν_alg) :=
          continuous_of_bounded_above_nhds_zero (η.toLinearMap - ν_alg)
            (shift_mem_nhds_zero_of_mem_interior hC_int) (B := (ν_alg - η.toLinearMap) f₀)
            fun h hh ↦ by
              have h0 := hν_dual (h + f₀) hh
              simp only [LinearMap.sub_apply, map_add] at h0 ⊢; linarith
        have hfn : (ν_alg : F → ℝ) = fun x ↦ η x - (η.toLinearMap - ν_alg) x := by ext x; simp
        exact hfn ▸ η.continuous.sub hφ_cont
    exact ⟨⟨ν_alg, hcont⟩, hν_dual, hν_eq⟩

/-! ### Rotated Lorentz cone counterexamples in $\mathbb{R}^3$ -/

/-- The hyperplane $\{p \in \mathbb{R}^3 : p_2 = 0\}$. -/
def lorentzSubspace : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = 0}

/-- The rotated Lorentz cone $\{p \in \mathbb{R}^3 : p_2 \ge 0,\, p_3 \ge 0,\,
p_1^2 \le 2 p_2 p_3\}$. -/
def lorentzCone : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 ^ 2 ≤ 2 * p.2.1 * p.2.2}

/-- The first-coordinate continuous linear functional $\eta_0(x, y, z) = x$ on $\mathbb{R}^3$. -/
def lorentzFunctional : StrongDual ℝ (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- `lorentzSubspace` is convex in $\mathbb{R}^3$. -/
theorem convex_lorentzSubspace : Convex ℝ lorentzSubspace := by
  rintro p hp q hq a b _ _ _; change a * p.2.1 + b * q.2.1 = 0; rw [hp, hq]; ring

private theorem lorentzCone_smul_mem_nonneg {t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ lorentzCone) : t • p ∈ lorentzCone := by
  rcases hp with ⟨hy, hz, hsq⟩
  refine ⟨mul_nonneg ht hy, mul_nonneg ht hz, ?_⟩
  change (t * p.1) ^ 2 ≤ 2 * (t * p.2.1) * (t * p.2.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]

/-- Positive homogeneity of `lorentzCone`. -/
theorem lorentzCone_smul_mem : ∀ t : ℝ, 0 < t → ∀ p ∈ lorentzCone, t • p ∈ lorentzCone :=
  fun _ ht _ hp ↦ lorentzCone_smul_mem_nonneg ht.le hp

/-- `lorentzCone` is convex in $\mathbb{R}^3$. -/
theorem convex_lorentzCone : Convex ℝ lorentzCone := by
  intro p hp q hq a b ha hb _
  suffices h_add : ∀ u ∈ lorentzCone, ∀ v ∈ lorentzCone, u + v ∈ lorentzCone from
    h_add (a • p) (lorentzCone_smul_mem_nonneg ha hp) (b • q) (lorentzCone_smul_mem_nonneg hb hq)
  rintro ⟨x₁, y₁, z₁⟩ ⟨hy₁, hz₁, hsq₁⟩ ⟨x₂, y₂, z₂⟩ ⟨hy₂, hz₂, hsq₂⟩
  refine ⟨add_nonneg hy₁ hy₂, add_nonneg hz₁ hz₂, ?_⟩
  change (x₁ + x₂) ^ 2 ≤ 2 * (y₁ + y₂) * (z₁ + z₂)
  rcases eq_or_lt_of_le hy₁ with rfl | hy₁_pos
  · have hx₁ : x₁ = 0 := by nlinarith [sq_nonneg x₁]
    subst hx₁; nlinarith
  · rcases eq_or_lt_of_le hy₂ with rfl | hy₂_pos
    · have hx₂ : x₂ = 0 := by nlinarith [sq_nonneg x₂]
      subst hx₂; nlinarith
    · have hid : (y₁ * y₂) * (2 * (y₁ + y₂) * (z₁ + z₂) - (x₁ + x₂) ^ 2) =
          y₂ * (y₁ + y₂) * (2 * y₁ * z₁ - x₁ ^ 2) + y₁ * (y₁ + y₂) * (2 * y₂ * z₂ - x₂ ^ 2) +
            (y₂ * x₁ - y₁ * x₂) ^ 2 := by ring
      have hrhs : 0 ≤ (y₁ * y₂) * (2 * (y₁ + y₂) * (z₁ + z₂) - (x₁ + x₂) ^ 2) := by
        rw [hid]
        have h1 : 0 ≤ y₂ * (y₁ + y₂) * (2 * y₁ * z₁ - x₁ ^ 2) :=
          mul_nonneg (mul_nonneg hy₂ (by linarith)) (by linarith)
        have h2 : 0 ≤ y₁ * (y₁ + y₂) * (2 * y₂ * z₂ - x₂ ^ 2) :=
          mul_nonneg (mul_nonneg hy₁ (by linarith)) (by linarith)
        nlinarith [sq_nonneg (y₂ * x₁ - y₁ * x₂)]
      linarith [nonneg_of_mul_nonneg_right hrhs (mul_pos hy₁_pos hy₂_pos)]

/-- The origin belongs to `lorentzSubspace ∩ lorentzCone`. -/
theorem zero_mem_lorentzSubspace_inter_lorentzCone :
    (0 : ℝ × ℝ × ℝ) ∈ lorentzSubspace ∩ lorentzCone := ⟨rfl, le_rfl, le_rfl, by norm_num⟩

/-- Primal support function on `lorentzSubspace ∩ lorentzCone` for `lorentzFunctional` is `0`. -/
theorem supportFun_lorentz_inter :
    supportFun (lorentzSubspace ∩ lorentzCone) lorentzFunctional.toLinearMap = 0 := by
  refine le_antisymm (supportFun_le_iff.mpr ?_)
    (supportFun_nonneg_of_zero_mem zero_mem_lorentzSubspace_inter_lorentzCone
      lorentzFunctional.toLinearMap)
  rintro ⟨x, y, z⟩ ⟨hy0 : y = 0, _, _, hsq : x ^ 2 ≤ 2 * y * z⟩
  subst hy0; have hx0 : x = 0 := by nlinarith [sq_nonneg x]
  simp [lorentzFunctional, hx0]

private theorem lorentz_ray_mem (t : ℝ) : (t, (1 : ℝ), t ^ 2 / 2) ∈ lorentzCone :=
  ⟨zero_le_one, by positivity, by change t ^ 2 ≤ 2 * 1 * (t ^ 2 / 2); linarith⟩

private theorem supportFun_lorentzCone_sub_coord_top (b : ℝ) (ν : Module.Dual ℝ (ℝ × ℝ × ℝ))
    (hν : ∀ x z : ℝ, ν (x, 1, z) = b) :
    supportFun lorentzCone (lorentzFunctional.toLinearMap - ν) = ⊤ := by
  refine supportFun_eq_top_of_forall_gt fun w ↦ ?_
  let t : ℝ := max (w + b) 0 + 1
  refine ⟨(t, 1, t ^ 2 / 2), lorentz_ray_mem t, ?_⟩
  change w < t - ν (t, 1, t ^ 2 / 2); rw [hν]; linarith [le_max_left (w + b) 0]

private theorem lorentzSubspace_finite_imp_coord {ν : Module.Dual ℝ (ℝ × ℝ × ℝ)}
    (hfin : supportFun lorentzSubspace ν ≠ ⊤) : ∀ x z : ℝ, ν (x, 1, z) = ν (0, 1, 0) := by
  have ha0 : ν (1, 0, 0) = 0 := by
    by_contra ha
    exact hfin (supportFun_eq_top_of_line 0 (1, 0, 0) (fun _ ↦ by simp [lorentzSubspace]) ha)
  have hc0 : ν (0, 0, 1) = 0 := by
    by_contra hc
    exact hfin (supportFun_eq_top_of_line 0 (0, 0, 1) (fun _ ↦ by simp [lorentzSubspace]) hc)
  intro x z
  have hdecomp : (x, (1 : ℝ), z) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, ha0, hc0]; simp

/-- Counterexample to unqualified convex intersection duality on $\mathbb{R}^3$: for
$C_0 = \mathrm{lorentzSubspace}$ and $C_1 = \mathrm{lorentzCone}$ (both convex with $0 \in C_0 \cap
C_1$), the primal supremum is `0` while both algebraic and continuous dual infima equal `⊤`. -/
theorem thmMainDuality_lorentz_counterexample :
    supportFun (⋂ k : Fin 2, (![lorentzSubspace, lorentzCone] : Fin 2 → Set (ℝ × ℝ × ℝ)) k)
        lorentzFunctional.toLinearMap = 0 ∧
      (⨅ μ : {μ : Fin 2 → Module.Dual ℝ (ℝ × ℝ × ℝ) //
          ∑ k, μ k = lorentzFunctional.toLinearMap},
        ∑ k, supportFun ((![lorentzSubspace, lorentzCone] : Fin 2 → Set (ℝ × ℝ × ℝ)) k)
          (μ.1 k)) = ⊤ ∧
      (⨅ μ : {μ : Fin 2 → StrongDual ℝ (ℝ × ℝ × ℝ) // ∑ k, μ k = lorentzFunctional},
        ∑ k, supportFun ((![lorentzSubspace, lorentzCone] : Fin 2 → Set (ℝ × ℝ × ℝ)) k)
          (μ.1 k).toLinearMap) = ⊤ := by
  have hinter : (⋂ k : Fin 2, (![lorentzSubspace, lorentzCone] : Fin 2 → Set (ℝ × ℝ × ℝ)) k) =
      lorentzSubspace ∩ lorentzCone := by ext p; simp [Fin.forall_fin_two]
  have h_alg_each : ∀ μ : Fin 2 → Module.Dual ℝ (ℝ × ℝ × ℝ),
      ∑ k, μ k = lorentzFunctional.toLinearMap →
        (∑ k, supportFun ((![lorentzSubspace, lorentzCone] : Fin 2 → Set (ℝ × ℝ × ℝ)) k)
          (μ k)) = ⊤ := by
    intro μ hμ; rw [Fin.sum_univ_two] at hμ ⊢
    change supportFun lorentzSubspace (μ 0) + supportFun lorentzCone (μ 1) = ⊤
    have hbot0 := supportFun_ne_bot_of_nonempty
      ⟨0, zero_mem_lorentzSubspace_inter_lorentzCone.1⟩ (μ 0)
    have hbot1 := supportFun_ne_bot_of_nonempty
      ⟨0, zero_mem_lorentzSubspace_inter_lorentzCone.2⟩ (μ 1)
    by_cases htop0 : supportFun lorentzSubspace (μ 0) = ⊤
    · exact htop0 ▸ EReal.top_add_of_ne_bot hbot1
    · have htop1 : supportFun lorentzCone (μ 1) = ⊤ := by
        rw [eq_sub_of_add_eq' hμ]
        exact supportFun_lorentzCone_sub_coord_top (μ 0 (0, 1, 0)) (μ 0)
          (lorentzSubspace_finite_imp_coord htop0)
      exact htop1 ▸ (add_comm (supportFun lorentzSubspace (μ 0)) ⊤).trans
        (EReal.top_add_of_ne_bot hbot0)
  refine ⟨hinter ▸ supportFun_lorentz_inter, eq_top_iff.mpr (le_iInf fun ⟨μ, hμ⟩ ↦
    (h_alg_each μ hμ).ge), eq_top_iff.mpr (le_iInf fun ⟨μ, hμ⟩ ↦ ?_)⟩
  have hμ_lin : (∑ k, (μ k).toLinearMap) = lorentzFunctional.toLinearMap :=
    LinearMap.ext fun p ↦ by
      simpa [FunLike.coe_sum, Finset.sum_apply, LinearMap.sum_apply] using DFunLike.congr_fun hμ p
  exact (h_alg_each (fun k ↦ (μ k).toLinearMap) hμ_lin).ge

/-- Counterexample to unqualified linear-equality Lagrangian duality on $\mathbb{R}^3$: for
$C = \mathrm{lorentzCone}$, $A(x, y, z) = y$, and $b = 0$, the primal supremum is `0` while both
algebraic and continuous dual infima equal `⊤`. -/
theorem lem1_lorentz_counterexample :
    let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    supportFun (lorentzCone ∩ A ⁻¹' {0}) lorentzFunctional.toLinearMap = 0 ∧
      (⨅ μ : Module.Dual ℝ ℝ, (μ 0 : EReal) + supportFun lorentzCone
        (lorentzFunctional.toLinearMap - μ.comp A.toLinearMap)) = ⊤ ∧
      (⨅ μ : StrongDual ℝ ℝ, (μ 0 : EReal) + supportFun lorentzCone
        (lorentzFunctional - μ.comp A).toLinearMap) = ⊤ := by
  intro A
  have hinter : lorentzCone ∩ A ⁻¹' {0} = lorentzSubspace ∩ lorentzCone := by
    ext ⟨x, y, z⟩; simp [A, lorentzSubspace, and_comm]
  have h_alg_each : ∀ μ : Module.Dual ℝ ℝ, (μ 0 : EReal) + supportFun lorentzCone
      (lorentzFunctional.toLinearMap - μ.comp A.toLinearMap) = ⊤ := fun μ ↦ by
    have htop := supportFun_lorentzCone_sub_coord_top (μ 1) (μ.comp A.toLinearMap)
      (fun _ _ ↦ by simp [A])
    simp [htop]
  exact ⟨hinter ▸ supportFun_lorentz_inter,
    eq_top_iff.mpr (le_iInf fun μ ↦ (h_alg_each μ).ge),
    eq_top_iff.mpr (le_iInf fun μ ↦ (h_alg_each μ.toLinearMap).ge)⟩

/-- Counterexample to unqualified convex-cone intersection duality on $\mathbb{R}^3$: for
$K = \mathrm{lorentzSubspace}$ and $C = \mathrm{lorentzCone}$, the primal supremum is `0` while
both algebraic and continuous dual infima equal `⊤`. -/
theorem lem2_lorentz_counterexample :
    supportFun (lorentzSubspace ∩ lorentzCone) lorentzFunctional.toLinearMap = 0 ∧
      (⨅ ν : {ν : Module.Dual ℝ (ℝ × ℝ × ℝ) //
          ν - lorentzFunctional.toLinearMap ∈ dualCone lorentzCone},
        supportFun lorentzSubspace ν.1) = ⊤ ∧
      (⨅ ν : {ν : StrongDual ℝ (ℝ × ℝ × ℝ) //
          ν - lorentzFunctional ∈ strongDualCone lorentzCone},
        supportFun lorentzSubspace ν.1.toLinearMap) = ⊤ := by
  have h_alg_each : ∀ ν : Module.Dual ℝ (ℝ × ℝ × ℝ),
      ν - lorentzFunctional.toLinearMap ∈ dualCone lorentzCone →
        supportFun lorentzSubspace ν = ⊤ := fun ν hν ↦ by
    by_contra hfin
    have htop := supportFun_lorentzCone_sub_coord_top (ν (0, 1, 0)) ν
      (lorentzSubspace_finite_imp_coord hfin)
    have hcone := supportFun_cone_eq ⟨0, zero_mem_lorentzSubspace_inter_lorentzCone.2⟩
      lorentzCone_smul_mem (lorentzFunctional.toLinearMap - ν)
    rw [neg_sub lorentzFunctional.toLinearMap ν, htop] at hcone
    split_ifs at hcone with hmem
    · exact EReal.top_ne_zero hcone
    · exact hmem hν
  exact ⟨supportFun_lorentz_inter,
    eq_top_iff.mpr (le_iInf fun ⟨ν, hν⟩ ↦ (h_alg_each ν hν).ge),
    eq_top_iff.mpr (le_iInf fun ⟨ν, hν⟩ ↦ (h_alg_each ν.toLinearMap hν).ge)⟩

end Papers.arxiv_2412_09894
