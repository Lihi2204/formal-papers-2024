module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Basic
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence

/-!
# Section 1 Definitions: Lattice Isometry Groups, SOT, Renormings, and Displays

This module formalizes the foundational definitions of Section 1 and Section 6 of Timur Oikhberg
and Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`:

- **Lattice isometry and automorphism groups (`LatticeIsometry`, `LatticeEquiv`)**:
  $\mathrm{ISO}(E)$ and $\mathrm{ISO}^{\approx}(E)$ equipped with the strong operator topology (SOT)
  induced from `E →Lₚₜ[ℝ] E`, the topological-group structure on `LatticeIsometry E`, realization
  as `latticeIsometrySubgroup E`, and the SOT embedding `LatticeIsometry.toLatticeEquiv`.
- **Equivalent lattice norms and renormings (`IsLatticeEquivNorm`, `RenormedLattice`)**: solid
  bi-Lipschitz equivalent seminorms, renormed Banach lattices via `NormedAddCommGroup.ofCore` and
  `NormedSpace.ofCore`, conjugation of `LatticeEquiv E`, and the $N$-invariance criterion
  `RenormedLattice.mem_range_latticeIsometry_conj_iff`.
- **Representations and displays (`IsTopologicallyFaithful`, `HasDisplay`, `IsDisplayableOn`)**:
  SOT representations `ρ : G →ₜ* LatticeIsometry E`, topological faithfulness, and displays via
  equivalent lattice norms.

## Main declarations

- `LatticeIsometry`, `LatticeIsometry.tendsto_sot_iff`, `LatticeIsometry.instIsTopologicalGroup`,
  `latticeIsometrySubgroup`, `LatticeIsometry.equivSubgroup`
- `LatticeEquiv`, `LatticeEquiv.tendsto_sot_iff`, `LatticeIsometry.toLatticeEquiv`,
  `LatticeIsometry.isEmbedding_toLatticeEquiv`
- `IsLatticeEquivNorm`, `RenormedLattice`, `RenormedLattice.equiv`,
  `RenormedLattice.continuousLinearEquiv`, `RenormedLattice.orderIso`,
  `RenormedLattice.latticeEquivConj`, `RenormedLattice.mem_range_latticeIsometry_conj_iff`
- `IsTopologicallyFaithful`, `subgroupInclusion`, `HasDisplay`, `hasDisplay_iff_exists_seminorm`,
  `HasDisplay.exists_continuousMulEquiv`, `IsDisplayableOn`

## Source correspondence

- `\label{s:intro}` / `\label{s:displayable}` (`arXiv:2405.11148v1`, Section 1, lines 205–210)
  and Section 6 $\mathrm{ISO}^{\approx}(E)$ (line 1908): all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric TopologicalSpace UniformSpace
open scoped Topology Uniformity

/-! ### 1. Group `ISO(E)` of surjective linear lattice isometries and SOT -/

/-- The group `ISO(E)` of surjective `ℝ`-linear lattice isometries of a real normed lattice `E`. -/
structure LatticeIsometry (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] where
  /-- The underlying surjective `ℝ`-linear isometry `E ≃ₗᵢ[ℝ] E`. -/
  toLinearIsometryEquiv : E ≃ₗᵢ[ℝ] E
  /-- Preservation of binary suprema `x ⊔ y`. -/
  map_sup' : ∀ x y : E,
    toLinearIsometryEquiv (x ⊔ y) = toLinearIsometryEquiv x ⊔ toLinearIsometryEquiv y

namespace LatticeIsometry

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- `toLinearIsometryEquiv` is injective on `LatticeIsometry E`. -/
theorem toLinearIsometryEquiv_injective :
    Function.Injective (toLinearIsometryEquiv : LatticeIsometry E → E ≃ₗᵢ[ℝ] E)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance on `LatticeIsometry E`. -/
instance instEquivLike : EquivLike (LatticeIsometry E) E E where
  coe T := T.toLinearIsometryEquiv
  inv T := T.toLinearIsometryEquiv.symm
  left_inv T := T.toLinearIsometryEquiv.left_inv
  right_inv T := T.toLinearIsometryEquiv.right_inv
  coe_injective' _ _ h _ := toLinearIsometryEquiv_injective (DFunLike.coe_injective h)

/-- `SemilinearIsometryEquivClass` instance on `LatticeIsometry E`. -/
instance instSemilinearIsometryEquivClass :
    SemilinearIsometryEquivClass (LatticeIsometry E) (RingHom.id ℝ) E E where
  map_add T := map_add T.toLinearIsometryEquiv
  map_smulₛₗ T := map_smul T.toLinearIsometryEquiv
  norm_map T := T.toLinearIsometryEquiv.norm_map

/-- Direct function coercion on `LatticeIsometry E`. -/
instance instCoeFun : CoeFun (LatticeIsometry E) fun _ ↦ E → E := ⟨DFunLike.coe⟩

@[simp]
theorem coe_toLinearIsometryEquiv (T : LatticeIsometry E) :
    ⇑T.toLinearIsometryEquiv = ⇑T := rfl

@[simp, grind =]
theorem toLinearIsometryEquiv_apply (T : LatticeIsometry E) (x : E) :
    T.toLinearIsometryEquiv x = T x := rfl

@[simp]
theorem coe_mk (e : E ≃ₗᵢ[ℝ] E) (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    ⇑(mk e hsup) = ⇑e := rfl

/-- Pointwise extensionality for `LatticeIsometry E`. -/
@[ext]
theorem ext {S T : LatticeIsometry E} (h : ∀ x : E, S x = T x) : S = T := DFunLike.ext S T h

/-- Group structure on `LatticeIsometry E` under composition (`(S * T) x = S (T x)`). -/
instance instGroup : Group (LatticeIsometry E) where
  one := ⟨1, fun _ _ ↦ rfl⟩
  mul S T := ⟨S.toLinearIsometryEquiv * T.toLinearIsometryEquiv, fun x y ↦ by
    change S.toLinearIsometryEquiv (T.toLinearIsometryEquiv (x ⊔ y)) =
      S.toLinearIsometryEquiv (T.toLinearIsometryEquiv x) ⊔
        S.toLinearIsometryEquiv (T.toLinearIsometryEquiv y)
    rw [T.map_sup', S.map_sup']⟩
  inv T := ⟨T.toLinearIsometryEquiv⁻¹,
    T.toLinearIsometryEquiv.toLinearEquiv.map_sup_symm T.map_sup'⟩
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  inv_mul_cancel T := ext fun x ↦ T.toLinearIsometryEquiv.symm_apply_apply x

theorem one_def : (1 : LatticeIsometry E) = ⟨1, fun _ _ ↦ rfl⟩ := rfl

theorem mul_def (S T : LatticeIsometry E) :
    S * T = ⟨S.toLinearIsometryEquiv * T.toLinearIsometryEquiv, (S * T).map_sup'⟩ := rfl

theorem inv_def (T : LatticeIsometry E) :
    T⁻¹ = ⟨T.toLinearIsometryEquiv⁻¹, T⁻¹.map_sup'⟩ := rfl

@[simp]
theorem toLinearIsometryEquiv_one :
    (1 : LatticeIsometry E).toLinearIsometryEquiv = 1 := rfl

@[simp]
theorem toLinearIsometryEquiv_mul (S T : LatticeIsometry E) :
    (S * T).toLinearIsometryEquiv = S.toLinearIsometryEquiv * T.toLinearIsometryEquiv := rfl

@[simp]
theorem toLinearIsometryEquiv_inv (T : LatticeIsometry E) :
    T⁻¹.toLinearIsometryEquiv = T.toLinearIsometryEquiv⁻¹ := rfl

@[simp] theorem coe_one : ⇑(1 : LatticeIsometry E) = id := rfl

@[simp] theorem coe_mul (S T : LatticeIsometry E) : ⇑(S * T) = ⇑S ∘ ⇑T := rfl

theorem coe_inv (T : LatticeIsometry E) : ⇑T⁻¹ = ⇑T.toLinearIsometryEquiv.symm := rfl

@[simp, grind =] theorem one_apply (x : E) : (1 : LatticeIsometry E) x = x := rfl

@[simp, grind =] theorem mul_apply (S T : LatticeIsometry E) (x : E) : (S * T) x = S (T x) := rfl

@[simp, grind =]
theorem inv_apply_self (T : LatticeIsometry E) (x : E) : T⁻¹ (T x) = x :=
  T.toLinearIsometryEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_inv_self (T : LatticeIsometry E) (x : E) : T (T⁻¹ x) = x :=
  T.toLinearIsometryEquiv.apply_symm_apply x

/-- Every `T : LatticeIsometry E` preserves binary suprema. -/
@[simp, grind =]
theorem map_sup (T : LatticeIsometry E) (x y : E) : T (x ⊔ y) = T x ⊔ T y :=
  T.map_sup' x y

/-- Order isomorphism `E ≃o E` induced by `T : LatticeIsometry E`. -/
def toOrderIso (T : LatticeIsometry E) : E ≃o E where
  toEquiv := T.toLinearIsometryEquiv.toEquiv
  map_rel_iff' := by
    intro x y
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have h := congrArg (⇑(T⁻¹ : LatticeIsometry E)) (sup_of_le_right hle)
      change T⁻¹ (T x ⊔ T y) = T⁻¹ (T y) at h
      rw [map_sup, inv_apply_self, inv_apply_self] at h
      exact le_of_sup_eq h
    · have h := congrArg (⇑T) (sup_of_le_right hle)
      rw [map_sup] at h
      exact le_of_sup_eq h

@[simp] theorem toOrderIso_apply (T : LatticeIsometry E) (x : E) : T.toOrderIso x = T x := rfl

@[simp, grind =]
theorem map_le_map_iff (T : LatticeIsometry E) {x y : E} : T x ≤ T y ↔ x ≤ y :=
  T.toOrderIso.map_rel_iff

/-- Every `T : LatticeIsometry E` preserves binary infima. -/
@[simp, grind =]
theorem map_inf (T : LatticeIsometry E) (x y : E) : T (x ⊓ y) = T x ⊓ T y :=
  T.toOrderIso.map_inf x y

/-- Every `T : LatticeIsometry E` preserves lattice modulus `|x| = x ⊔ -x`. -/
@[simp, grind =]
theorem map_abs (T : LatticeIsometry E) (x : E) : T |x| = |T x| := by
  change T (x ⊔ -x) = T x ⊔ -T x; rw [map_sup, map_neg]

/-- Every `T : LatticeIsometry E` preserves the norm. -/
@[grind =]
theorem norm_map (T : LatticeIsometry E) (x : E) : ‖T x‖ = ‖x‖ :=
  T.toLinearIsometryEquiv.norm_map x

end Basic

end LatticeIsometry

/-- The subgroup of `E ≃ₗᵢ[ℝ] E` consisting of `⊔`-preserving surjective linear isometries. -/
def latticeIsometrySubgroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] :
    Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {e : E ≃ₗᵢ[ℝ] E | ∀ x y : E, e (x ⊔ y) = e x ⊔ e y}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := by change a (b (x ⊔ y)) = a (b x) ⊔ a (b y); rw [hb, ha]
  inv_mem' {a} ha := a.toLinearEquiv.map_sup_symm ha

@[simp, grind =]
theorem mem_latticeIsometrySubgroup_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] {e : E ≃ₗᵢ[ℝ] E} :
    e ∈ latticeIsometrySubgroup E ↔ ∀ x y : E, e (x ⊔ y) = e x ⊔ e y := Iff.rfl

namespace LatticeIsometry

section SOT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- Canonical multiplicative equivalence `LatticeIsometry E ≃* latticeIsometrySubgroup E`. -/
def equivSubgroup : LatticeIsometry E ≃* latticeIsometrySubgroup E where
  toFun T := ⟨T.toLinearIsometryEquiv, T.map_sup'⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_equivSubgroup_apply (T : LatticeIsometry E) :
    (equivSubgroup T : E ≃ₗᵢ[ℝ] E) = T.toLinearIsometryEquiv := rfl

@[simp]
theorem equivSubgroup_symm_apply (e : latticeIsometrySubgroup E) :
    (equivSubgroup.symm e).toLinearIsometryEquiv = (e : E ≃ₗᵢ[ℝ] E) := rfl

/-- Canonical embedding of `LatticeIsometry E` into `E →Lₚₜ[ℝ] E`. -/
noncomputable def toPointwiseCLM (T : LatticeIsometry E) : E →Lₚₜ[ℝ] E :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) E E
    (T.toLinearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E)

@[simp]
theorem toPointwiseCLM_apply (T : LatticeIsometry E) (x : E) :
    T.toPointwiseCLM x = T x := rfl

/-- Strong operator topology (SOT) on `LatticeIsometry E`, induced from `E →Lₚₜ[ℝ] E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (LatticeIsometry E) :=
  TopologicalSpace.induced toPointwiseCLM inferInstance

/-- `toPointwiseCLM : LatticeIsometry E → (E →Lₚₜ[ℝ] E)` is a topological embedding. -/
theorem isEmbedding_toPointwiseCLM :
    Topology.IsEmbedding (toPointwiseCLM : LatticeIsometry E → (E →Lₚₜ[ℝ] E)) where
  eq_induced := rfl
  injective _ _ h := ext fun x ↦ DFunLike.congr_fun h x

/-- `LatticeIsometry E` is Hausdorff under the strong operator topology. -/
instance instT2Space : T2Space (LatticeIsometry E) :=
  isEmbedding_toPointwiseCLM.t2Space

/-- Point evaluation `T ↦ T x` on `LatticeIsometry E` is SOT-continuous for every `x : E`. -/
instance instContinuousEvalConst : ContinuousEvalConst (LatticeIsometry E) E E where
  continuous_eval_const x :=
    (continuous_eval_const (F := E →Lₚₜ[ℝ] E) x).comp isEmbedding_toPointwiseCLM.continuous

/-- SOT convergence in `LatticeIsometry E` is point-norm convergence on every `x : E`. -/
theorem tendsto_sot_iff {ι : Type*} {u : ι → LatticeIsometry E} {l : Filter ι}
    {T : LatticeIsometry E} :
    Tendsto u l (𝓝 T) ↔ ∀ x : E, Tendsto (fun i ↦ u i x) l (𝓝 (T x)) := by
  rw [isEmbedding_toPointwiseCLM.tendsto_nhds_iff,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]; rfl

/-- A map into `LatticeIsometry E` is SOT-continuous iff every orbit map `a ↦ f a x` is
continuous. -/
theorem continuous_iff_forall_continuous_eval {α : Type*} [TopologicalSpace α]
    {f : α → LatticeIsometry E} :
    Continuous f ↔ ∀ x : E, Continuous (fun a ↦ f a x) :=
  ⟨fun hf x ↦ (continuous_eval_const x).comp hf, fun h ↦
    isEmbedding_toPointwiseCLM.continuous_iff.mpr
      (PointwiseConvergenceCLM.continuous_of_continuous_eval h)⟩

/-- Composition `(S, T) ↦ S * T` on `LatticeIsometry E` is jointly SOT-continuous. -/
instance instContinuousMul : ContinuousMul (LatticeIsometry E) where
  continuous_mul := by
    rw [continuous_iff_forall_continuous_eval]; intro x; rw [continuous_iff_continuousAt]
    rintro ⟨S, T⟩
    change Tendsto (fun p : LatticeIsometry E × LatticeIsometry E ↦ p.1 (p.2 x))
      (𝓝 (S, T)) (𝓝 (S (T x)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun p : LatticeIsometry E × LatticeIsometry E ↦ ‖p.2 x - T x‖)
        (𝓝 (S, T)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((continuous_eval_const x).comp continuous_snd).continuousAt (x := (S, T)))
    have h2 : Tendsto (fun p : LatticeIsometry E × LatticeIsometry E ↦ ‖p.1 (T x) - S (T x)‖)
        (𝓝 (S, T)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((continuous_eval_const (T x)).comp continuous_fst).continuousAt (x := (S, T)))
    have hsum : Tendsto
        (fun p : LatticeIsometry E × LatticeIsometry E ↦ ‖p.2 x - T x‖ + ‖p.1 (T x) - S (T x)‖)
        (𝓝 (S, T)) (𝓝 0) := by simpa only [add_zero] using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum
    calc ‖p.1 (p.2 x) - S (T x)‖
        = ‖(p.1 (p.2 x) - p.1 (T x)) + (p.1 (T x) - S (T x))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p.1 (p.2 x) - p.1 (T x)‖ + ‖p.1 (T x) - S (T x)‖ := norm_add_le _ _
      _ = ‖p.2 x - T x‖ + ‖p.1 (T x) - S (T x)‖ := by rw [← map_sub, p.1.norm_map]

/-- Inversion `S ↦ S⁻¹` on `LatticeIsometry E` is SOT-continuous. -/
instance instContinuousInv : ContinuousInv (LatticeIsometry E) where
  continuous_inv := by
    rw [continuous_iff_forall_continuous_eval]; intro x; rw [continuous_iff_continuousAt]; intro T
    change Tendsto (fun S : LatticeIsometry E ↦ S⁻¹ x) (𝓝 T) (𝓝 (T⁻¹ x))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heval : Tendsto (fun S : LatticeIsometry E ↦ ‖S (T⁻¹ x) - T (T⁻¹ x)‖) (𝓝 T) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_eval_const (T⁻¹ x)).continuousAt (x := T))
    refine heval.congr fun S ↦ ?_
    calc ‖S (T⁻¹ x) - T (T⁻¹ x)‖
        = ‖x - S (T⁻¹ x)‖ := by rw [apply_inv_self, norm_sub_rev]
      _ = ‖S (S⁻¹ x - T⁻¹ x)‖ := by rw [map_sub, apply_inv_self]
      _ = ‖S⁻¹ x - T⁻¹ x‖ := S.norm_map _

/-- `LatticeIsometry E` is a topological group under the strong operator topology. -/
instance instIsTopologicalGroup : IsTopologicalGroup (LatticeIsometry E) := {}

/-- When `E` is second-countable, `LatticeIsometry E` is second-countable under SOT via pointwise
evaluation on a countable dense sequence in `E`. -/
instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (LatticeIsometry E) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  let ev : LatticeIsometry E → (ℕ → E) := fun T n ↦ T (u n)
  have hev_cont : Continuous ev := continuous_pi fun n ↦ continuous_eval_const (u n)
  have hev_inj : Function.Injective ev := fun S T hST ↦ ext fun x ↦
    congrFun (Continuous.ext_on hu S.toLinearIsometryEquiv.continuous
      T.toLinearIsometryEquiv.continuous (by rintro y ⟨n, rfl⟩; exact congrFun hST n)) x
  have hev_ind : Topology.IsInducing ev := by
    refine Topology.isInducing_iff_nhds.mpr fun T ↦
      le_antisymm (hev_cont.tendsto T).le_comap ?_
    change Tendsto id (Filter.comap ev (𝓝 (ev T))) (𝓝 T)
    rw [tendsto_sot_iff]
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := hu.exists_dist_lt x (by positivity : 0 < ε / 3)
    have hnhds :
        (fun f : ℕ → E ↦ f n) ⁻¹' Metric.ball (T (u n)) (ε / 3) ∈ 𝓝 (ev T) :=
      ((continuous_apply n).continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [Filter.mem_comap.mpr ⟨_, hnhds, fun _ h ↦ h⟩] with S hS
    have hSn : dist (S (u n)) (T (u n)) < ε / 3 := Metric.mem_ball.mp hS
    have hSx : dist (S x) (S (u n)) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, S.norm_map, ← dist_eq_norm]; exact hn
    have hTx : dist (T (u n)) (T x) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub, T.norm_map, ← dist_eq_norm, dist_comm]; exact hn
    exact (dist_triangle4 (S x) (S (u n)) (T (u n)) (T x)).trans_lt (by linarith)
  exact Topology.IsEmbedding.secondCountableTopology ⟨hev_ind, hev_inj⟩

end SOT

end LatticeIsometry

/-! ### 2. Group `ISO^≈(E)` of continuous linear lattice automorphisms and SOT -/

/-- The group `ISO^≈(E)` of continuous `ℝ`-linear lattice automorphisms of a real normed lattice
`E`. -/
structure LatticeEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] where
  /-- The underlying continuous linear equivalence `E ≃L[ℝ] E`. -/
  toContinuousLinearEquiv : E ≃L[ℝ] E
  /-- Preservation of binary suprema `x ⊔ y`. -/
  map_sup' : ∀ x y : E,
    toContinuousLinearEquiv (x ⊔ y) = toContinuousLinearEquiv x ⊔ toContinuousLinearEquiv y

namespace LatticeEquiv

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- `toContinuousLinearEquiv` is injective on `LatticeEquiv E`. -/
theorem toContinuousLinearEquiv_injective :
    Function.Injective (toContinuousLinearEquiv : LatticeEquiv E → E ≃L[ℝ] E)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance on `LatticeEquiv E`. -/
instance instEquivLike : EquivLike (LatticeEquiv E) E E where
  coe T := T.toContinuousLinearEquiv
  inv T := T.toContinuousLinearEquiv.symm
  left_inv T := T.toContinuousLinearEquiv.left_inv
  right_inv T := T.toContinuousLinearEquiv.right_inv
  coe_injective' _ _ h _ := toContinuousLinearEquiv_injective (DFunLike.coe_injective h)

/-- `ContinuousSemilinearEquivClass` instance on `LatticeEquiv E`. -/
instance instContinuousSemilinearEquivClass :
    ContinuousSemilinearEquivClass (LatticeEquiv E) (RingHom.id ℝ) E E where
  map_add T := map_add T.toContinuousLinearEquiv
  map_smulₛₗ T := map_smul T.toContinuousLinearEquiv
  map_continuous T := T.toContinuousLinearEquiv.continuous_toFun
  inv_continuous T := T.toContinuousLinearEquiv.continuous_invFun

/-- Direct function coercion on `LatticeEquiv E`. -/
instance instCoeFun : CoeFun (LatticeEquiv E) fun _ ↦ E → E := ⟨DFunLike.coe⟩

@[simp]
theorem coe_toContinuousLinearEquiv (T : LatticeEquiv E) :
    ⇑T.toContinuousLinearEquiv = ⇑T := rfl

@[simp, grind =]
theorem toContinuousLinearEquiv_apply (T : LatticeEquiv E) (x : E) :
    T.toContinuousLinearEquiv x = T x := rfl

@[simp]
theorem coe_mk (e : E ≃L[ℝ] E) (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    ⇑(mk e hsup) = ⇑e := rfl

/-- Pointwise extensionality for `LatticeEquiv E`. -/
@[ext]
theorem ext {S T : LatticeEquiv E} (h : ∀ x : E, S x = T x) : S = T :=
  DFunLike.ext S T h

/-- Group structure on `LatticeEquiv E` under composition (`(S * T) x = S (T x)`). -/
instance instGroup : Group (LatticeEquiv E) where
  one := ⟨1, fun _ _ ↦ rfl⟩
  mul S T := ⟨S.toContinuousLinearEquiv * T.toContinuousLinearEquiv, fun x y ↦ by
    change S.toContinuousLinearEquiv (T.toContinuousLinearEquiv (x ⊔ y)) =
      S.toContinuousLinearEquiv (T.toContinuousLinearEquiv x) ⊔
        S.toContinuousLinearEquiv (T.toContinuousLinearEquiv y)
    rw [T.map_sup', S.map_sup']⟩
  inv T := ⟨T.toContinuousLinearEquiv⁻¹,
    T.toContinuousLinearEquiv.toLinearEquiv.map_sup_symm T.map_sup'⟩
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  inv_mul_cancel T := ext fun x ↦ T.toContinuousLinearEquiv.symm_apply_apply x

theorem one_def : (1 : LatticeEquiv E) = ⟨1, fun _ _ ↦ rfl⟩ := rfl

theorem mul_def (S T : LatticeEquiv E) :
    S * T = ⟨S.toContinuousLinearEquiv * T.toContinuousLinearEquiv, (S * T).map_sup'⟩ := rfl

theorem inv_def (T : LatticeEquiv E) :
    T⁻¹ = ⟨T.toContinuousLinearEquiv⁻¹, T⁻¹.map_sup'⟩ := rfl

@[simp]
theorem toContinuousLinearEquiv_one :
    (1 : LatticeEquiv E).toContinuousLinearEquiv = 1 := rfl

@[simp]
theorem toContinuousLinearEquiv_mul (S T : LatticeEquiv E) :
    (S * T).toContinuousLinearEquiv =
      S.toContinuousLinearEquiv * T.toContinuousLinearEquiv := rfl

@[simp]
theorem toContinuousLinearEquiv_inv (T : LatticeEquiv E) :
    T⁻¹.toContinuousLinearEquiv = T.toContinuousLinearEquiv⁻¹ := rfl

@[simp] theorem coe_one : ⇑(1 : LatticeEquiv E) = id := rfl

@[simp] theorem coe_mul (S T : LatticeEquiv E) : ⇑(S * T) = ⇑S ∘ ⇑T := rfl

theorem coe_inv (T : LatticeEquiv E) : ⇑T⁻¹ = ⇑T.toContinuousLinearEquiv.symm := rfl

@[simp, grind =] theorem one_apply (x : E) : (1 : LatticeEquiv E) x = x := rfl

@[simp, grind =] theorem mul_apply (S T : LatticeEquiv E) (x : E) : (S * T) x = S (T x) := rfl

@[simp, grind =]
theorem inv_apply_self (T : LatticeEquiv E) (x : E) : T⁻¹ (T x) = x :=
  T.toContinuousLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_inv_self (T : LatticeEquiv E) (x : E) : T (T⁻¹ x) = x :=
  T.toContinuousLinearEquiv.apply_symm_apply x

/-- Every `T : LatticeEquiv E` preserves binary suprema. -/
@[simp, grind =]
theorem map_sup (T : LatticeEquiv E) (x y : E) : T (x ⊔ y) = T x ⊔ T y :=
  T.map_sup' x y

/-- Order isomorphism `E ≃o E` induced by `T : LatticeEquiv E`. -/
def toOrderIso (T : LatticeEquiv E) : E ≃o E where
  toEquiv := T.toContinuousLinearEquiv.toEquiv
  map_rel_iff' := by
    intro x y
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have h := congrArg (⇑(T⁻¹ : LatticeEquiv E)) (sup_of_le_right hle)
      change T⁻¹ (T x ⊔ T y) = T⁻¹ (T y) at h
      rw [map_sup, inv_apply_self, inv_apply_self] at h
      exact le_of_sup_eq h
    · have h := congrArg (⇑T) (sup_of_le_right hle)
      rw [map_sup] at h
      exact le_of_sup_eq h

@[simp] theorem toOrderIso_apply (T : LatticeEquiv E) (x : E) : T.toOrderIso x = T x := rfl

@[simp, grind =]
theorem map_le_map_iff (T : LatticeEquiv E) {x y : E} : T x ≤ T y ↔ x ≤ y :=
  T.toOrderIso.map_rel_iff

/-- Every `T : LatticeEquiv E` preserves binary infima. -/
@[simp, grind =]
theorem map_inf (T : LatticeEquiv E) (x y : E) : T (x ⊓ y) = T x ⊓ T y :=
  T.toOrderIso.map_inf x y

/-- Every `T : LatticeEquiv E` preserves lattice modulus `|x| = x ⊔ -x`. -/
@[simp, grind =]
theorem map_abs (T : LatticeEquiv E) (x : E) : T |x| = |T x| := by
  change T (x ⊔ -x) = T x ⊔ -T x; rw [map_sup, map_neg]

/-- Canonical embedding of `LatticeEquiv E` into `E →Lₚₜ[ℝ] E`. -/
noncomputable def toPointwiseCLM (T : LatticeEquiv E) : E →Lₚₜ[ℝ] E :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) E E
    (T.toContinuousLinearEquiv : E →L[ℝ] E)

@[simp]
theorem toPointwiseCLM_apply (T : LatticeEquiv E) (x : E) :
    T.toPointwiseCLM x = T x := rfl

/-- Strong operator topology (SOT) on `LatticeEquiv E`, induced from `E →Lₚₜ[ℝ] E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (LatticeEquiv E) :=
  TopologicalSpace.induced toPointwiseCLM inferInstance

/-- `toPointwiseCLM : LatticeEquiv E → (E →Lₚₜ[ℝ] E)` is a topological embedding. -/
theorem isEmbedding_toPointwiseCLM :
    Topology.IsEmbedding (toPointwiseCLM : LatticeEquiv E → (E →Lₚₜ[ℝ] E)) where
  eq_induced := rfl
  injective _ _ h := ext fun x ↦ DFunLike.congr_fun h x

/-- `LatticeEquiv E` is Hausdorff under the strong operator topology. -/
instance instT2Space : T2Space (LatticeEquiv E) :=
  isEmbedding_toPointwiseCLM.t2Space

/-- Point evaluation `T ↦ T x` on `LatticeEquiv E` is SOT-continuous for every `x : E`. -/
instance instContinuousEvalConst : ContinuousEvalConst (LatticeEquiv E) E E where
  continuous_eval_const x :=
    (continuous_eval_const (F := E →Lₚₜ[ℝ] E) x).comp isEmbedding_toPointwiseCLM.continuous

/-- SOT convergence in `LatticeEquiv E` is point-norm convergence on every `x : E`. -/
theorem tendsto_sot_iff {ι : Type*} {u : ι → LatticeEquiv E} {l : Filter ι}
    {T : LatticeEquiv E} :
    Tendsto u l (𝓝 T) ↔ ∀ x : E, Tendsto (fun i ↦ u i x) l (𝓝 (T x)) := by
  rw [isEmbedding_toPointwiseCLM.tendsto_nhds_iff,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]; rfl

/-- A map into `LatticeEquiv E` is SOT-continuous iff every orbit map `a ↦ f a x` is continuous. -/
theorem continuous_iff_forall_continuous_eval {α : Type*} [TopologicalSpace α]
    {f : α → LatticeEquiv E} :
    Continuous f ↔ ∀ x : E, Continuous (fun a ↦ f a x) :=
  ⟨fun hf x ↦ (continuous_eval_const x).comp hf, fun h ↦
    isEmbedding_toPointwiseCLM.continuous_iff.mpr
      (PointwiseConvergenceCLM.continuous_of_continuous_eval h)⟩

end Basic

end LatticeEquiv

namespace LatticeIsometry

section ToLatticeEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- Forgetful group homomorphism `ISO(E) →* ISO^≈(E)`. -/
def toLatticeEquiv : LatticeIsometry E →* LatticeEquiv E where
  toFun T := ⟨T.toLinearIsometryEquiv.toContinuousLinearEquiv, T.map_sup'⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toLatticeEquiv_apply (T : LatticeIsometry E) (x : E) :
    T.toLatticeEquiv x = T x := rfl

@[simp]
theorem toContinuousLinearEquiv_toLatticeEquiv (T : LatticeIsometry E) :
    T.toLatticeEquiv.toContinuousLinearEquiv =
      T.toLinearIsometryEquiv.toContinuousLinearEquiv := rfl

/-- `LatticeIsometry.toLatticeEquiv` is injective. -/
theorem toLatticeEquiv_injective :
    Function.Injective (toLatticeEquiv : LatticeIsometry E → LatticeEquiv E) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- `LatticeIsometry.toLatticeEquiv` is a topological embedding for the strong operator
topologies. -/
theorem isEmbedding_toLatticeEquiv :
    Topology.IsEmbedding (toLatticeEquiv : LatticeIsometry E → LatticeEquiv E) where
  eq_induced := (induced_compose (f := toLatticeEquiv) (g := LatticeEquiv.toPointwiseCLM)).symm
  injective := toLatticeEquiv_injective

/-- `LatticeIsometry.toLatticeEquiv` is SOT-continuous. -/
theorem continuous_toLatticeEquiv :
    Continuous (toLatticeEquiv : LatticeIsometry E → LatticeEquiv E) :=
  isEmbedding_toLatticeEquiv.continuous

end ToLatticeEquiv

end LatticeIsometry

/-! ### 3. Equivalent lattice norms and renormed Banach lattices -/

/-- A real seminorm `N` on a normed lattice `E` is an *equivalent lattice norm* if `N` is solid
(`|x| ≤ |y| → N x ≤ N y`) and bi-Lipschitz equivalent to the ambient norm on `E`. -/
def IsLatticeEquivNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (N : Seminorm ℝ E) : Prop :=
  (∀ x y : E, |x| ≤ |y| → N x ≤ N y) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖

theorem isLatticeEquivNorm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (N : Seminorm ℝ E) :
    IsLatticeEquivNorm N =
      ((∀ x y : E, |x| ≤ |y| → N x ≤ N y) ∧
        ∃ c C : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) := rfl

@[simp, grind =]
theorem isLatticeEquivNorm_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    {N : Seminorm ℝ E} :
    IsLatticeEquivNorm N ↔
      (∀ x y : E, |x| ≤ |y| → N x ≤ N y) ∧
        ∃ c C : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ := Iff.rfl

/-- An equivalent lattice norm vanishes only at `0`. -/
theorem IsLatticeEquivNorm.eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] {N : Seminorm ℝ E} (hN : IsLatticeEquivNorm N) (x : E) :
    N x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_zero N⟩
  obtain ⟨c, _, hc, hbounds⟩ := hN.2
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (hx ▸ (hbounds x).1) hc)

/-- Type copy of a real normed lattice `E` equipped with an equivalent lattice norm `N`. -/
@[ext]
structure RenormedLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (N : Seminorm ℝ E) (hN : IsLatticeEquivNorm N) where
  /-- Wrap an element `val : E` in `RenormedLattice N hN`. -/
  ofVal ::
  /-- Underlying vector in `E`. -/
  val : E

namespace RenormedLattice

section Instances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  (N : Seminorm ℝ E) (hN : IsLatticeEquivNorm N)

/-- `RenormedLattice.val` is injective. -/
theorem val_injective : Function.Injective (val : RenormedLattice N hN → E)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

@[simp] theorem ofVal_val (x : RenormedLattice N hN) : ofVal x.val = x := rfl

@[simp] theorem val_ofVal (x : E) : (ofVal x : RenormedLattice N hN).val = x := rfl

/-- Additive group structure on `RenormedLattice N hN` inherited from `E`. -/
instance instAddCommGroup : AddCommGroup (RenormedLattice N hN) where
  zero := ofVal 0
  add x y := ofVal (x.val + y.val)
  neg x := ofVal (-x.val)
  sub x y := ofVal (x.val - y.val)
  nsmul n x := ofVal (n • x.val)
  zsmul z x := ofVal (z • x.val)
  add_assoc x y z := RenormedLattice.ext (add_assoc x.val y.val z.val)
  zero_add x := RenormedLattice.ext (zero_add x.val)
  add_zero x := RenormedLattice.ext (add_zero x.val)
  nsmul_zero x := RenormedLattice.ext (zero_smul ℕ x.val)
  nsmul_succ n x := RenormedLattice.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := RenormedLattice.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := RenormedLattice.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := RenormedLattice.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := RenormedLattice.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := RenormedLattice.ext (neg_add_cancel x.val)
  add_comm x y := RenormedLattice.ext (add_comm x.val y.val)

@[simp, grind =] theorem val_zero : (0 : RenormedLattice N hN).val = 0 := rfl

@[simp, grind =]
theorem val_add (x y : RenormedLattice N hN) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : RenormedLattice N hN) : (-x).val = -x.val := rfl

@[simp, grind =]
theorem val_sub (x y : RenormedLattice N hN) : (x - y).val = x.val - y.val := rfl

/-- Real module structure on `RenormedLattice N hN` inherited from `E`. -/
instance instModule : Module ℝ (RenormedLattice N hN) where
  smul r x := ofVal (r • x.val)
  one_smul x := RenormedLattice.ext (one_smul ℝ x.val)
  mul_smul r s x := RenormedLattice.ext (mul_smul r s x.val)
  smul_zero r := RenormedLattice.ext (smul_zero r)
  smul_add r x y := RenormedLattice.ext (smul_add r x.val y.val)
  add_smul r s x := RenormedLattice.ext (add_smul r s x.val)
  zero_smul x := RenormedLattice.ext (zero_smul ℝ x.val)

@[simp, grind =]
theorem val_smul (r : ℝ) (x : RenormedLattice N hN) : (r • x).val = r • x.val := rfl

/-- Order relation on `RenormedLattice N hN` inherited from `E`. -/
instance instLE : LE (RenormedLattice N hN) where le x y := x.val ≤ y.val

/-- Strict order relation on `RenormedLattice N hN` inherited from `E`. -/
instance instLT : LT (RenormedLattice N hN) where lt x y := x.val < y.val

/-- Supremum on `RenormedLattice N hN` inherited from `E`. -/
instance instMax : Max (RenormedLattice N hN) where max x y := ofVal (x.val ⊔ y.val)

/-- Infimum on `RenormedLattice N hN` inherited from `E`. -/
instance instMin : Min (RenormedLattice N hN) where min x y := ofVal (x.val ⊓ y.val)

/-- Lattice structure on `RenormedLattice N hN` inherited from `E`. -/
instance instLattice : Lattice (RenormedLattice N hN) :=
  (val_injective N hN).lattice val (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem val_le_val {x y : RenormedLattice N hN} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =]
theorem val_sup (x y : RenormedLattice N hN) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =]
theorem val_inf (x y : RenormedLattice N hN) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp, grind =] theorem val_abs (x : RenormedLattice N hN) : |x|.val = |x.val| := rfl

/-- Ordered additive group compatibility on `RenormedLattice N hN`. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid E] :
    IsOrderedAddMonoid (RenormedLattice N hN) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ ↦ rfl) .rfl

/-- Nonnegative scalar monotonicity on `RenormedLattice N hN`. -/
instance instPosSMulMono [PosSMulMono ℝ E] : PosSMulMono ℝ (RenormedLattice N hN) :=
  PosSMulMono.lift val .rfl (fun _ _ ↦ rfl)

/-- Norm instance on `RenormedLattice N hN` given by `‖x‖ = N x.val`. -/
instance instNorm : Norm (RenormedLattice N hN) where norm x := N x.val

@[simp, grind =] theorem norm_eq (x : RenormedLattice N hN) : ‖x‖ = N x.val := rfl

/-- `NormedSpace.Core` bundle on `RenormedLattice N hN`. -/
lemma normedSpaceCore : NormedSpace.Core ℝ (RenormedLattice N hN) where
  norm_nonneg x := apply_nonneg N x.val
  norm_smul c x := map_smul_eq_mul N c x.val
  norm_triangle x y := map_add_le_add N x.val y.val
  norm_eq_zero_iff x := (hN.eq_zero_iff x.val).trans RenormedLattice.ext_iff.symm

/-- Normed additive commutative group structure on `RenormedLattice N hN`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RenormedLattice N hN) :=
  NormedAddCommGroup.ofCore (normedSpaceCore N hN)

/-- Real normed space structure on `RenormedLattice N hN`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (RenormedLattice N hN) :=
  NormedSpace.ofCore (normedSpaceCore N hN)

/-- Solid norm instance on `RenormedLattice N hN`. -/
instance instHasSolidNorm : HasSolidNorm (RenormedLattice N hN) where
  solid _ _ h := hN.1 _ _ h

/-- Canonical `ℝ`-linear equivalence `E ≃ₗ[ℝ] RenormedLattice N hN`. -/
def equiv : E ≃ₗ[ℝ] RenormedLattice N hN where
  toFun := ofVal
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equiv_def : (equiv N hN : E → RenormedLattice N hN) = ofVal := rfl

@[simp] theorem equiv_apply (x : E) : equiv N hN x = ofVal x := rfl

@[simp] theorem equiv_symm_apply (x : RenormedLattice N hN) : (equiv N hN).symm x = x.val := rfl

/-- Canonical continuous `ℝ`-linear equivalence `E ≃L[ℝ] RenormedLattice N hN`. -/
noncomputable def continuousLinearEquiv : E ≃L[ℝ] RenormedLattice N hN where
  toLinearEquiv := equiv N hN
  continuous_toFun := by
    obtain ⟨_, C, _, hbounds⟩ := hN.2
    exact ((equiv N hN).toLinearMap.mkContinuous (max C 0) fun x ↦
      (hbounds x).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x))).continuous
  continuous_invFun := by
    obtain ⟨c, _, hc, hbounds⟩ := hN.2
    refine ((equiv N hN).symm.toLinearMap.mkContinuous c⁻¹ fun y ↦ ?_).continuous
    have hle : c * ‖y.val‖ ≤ ‖y‖ := (hbounds y.val).1
    calc ‖(equiv N hN).symm y‖ = c⁻¹ * (c * ‖y.val‖) := by
          rw [equiv_symm_apply, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le

@[simp]
theorem continuousLinearEquiv_apply (x : E) :
    continuousLinearEquiv N hN x = ofVal x := rfl

@[simp]
theorem continuousLinearEquiv_symm_apply (x : RenormedLattice N hN) :
    (continuousLinearEquiv N hN).symm x = x.val := rfl

/-- Canonical order isomorphism `E ≃o RenormedLattice N hN`. -/
def orderIso : E ≃o RenormedLattice N hN where
  toEquiv := (equiv N hN).toEquiv
  map_rel_iff' := Iff.rfl

@[simp] theorem orderIso_apply (x : E) : orderIso N hN x = ofVal x := rfl

@[simp]
theorem orderIso_symm_apply (x : RenormedLattice N hN) :
    (orderIso N hN).symm x = x.val := rfl

/-- `RenormedLattice N hN` is complete whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (RenormedLattice N hN) := by
  let e := continuousLinearEquiv N hN
  let u : E ≃ᵤ RenormedLattice N hN :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mp ‹CompleteSpace E›

/-- `RenormedLattice N hN` inherits second-countability from `E`. -/
instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (RenormedLattice N hN) :=
  (continuousLinearEquiv N hN).symm.toHomeomorph.isEmbedding.secondCountableTopology

/-- Group isomorphism `ISO^≈(E) ≃* ISO^≈(RenormedLattice N hN)` given by conjugation. -/
noncomputable def latticeEquivConj :
    LatticeEquiv E ≃* LatticeEquiv (RenormedLattice N hN) where
  toFun T :=
    { toContinuousLinearEquiv := (continuousLinearEquiv N hN).symm.trans
        (T.toContinuousLinearEquiv.trans (continuousLinearEquiv N hN))
      map_sup' := fun x y ↦ RenormedLattice.ext (T.map_sup x.val y.val) }
  invFun U :=
    { toContinuousLinearEquiv := (continuousLinearEquiv N hN).trans
        (U.toContinuousLinearEquiv.trans (continuousLinearEquiv N hN).symm)
      map_sup' := fun x y ↦ congrArg val (U.map_sup (ofVal x) (ofVal y)) }
  left_inv _ := LatticeEquiv.ext fun _ ↦ rfl
  right_inv _ := LatticeEquiv.ext fun _ ↦ RenormedLattice.ext rfl
  map_mul' _ _ := LatticeEquiv.ext fun _ ↦ rfl

@[simp]
theorem latticeEquivConj_apply (T : LatticeEquiv E) (x : RenormedLattice N hN) :
    latticeEquivConj N hN T x = ofVal (T x.val) := rfl

@[simp]
theorem latticeEquivConj_symm_apply (U : LatticeEquiv (RenormedLattice N hN)) (x : E) :
    (latticeEquivConj N hN).symm U x = (U (ofVal x)).val := rfl

/-- `latticeEquivConj N hN` is SOT-continuous. -/
theorem continuous_latticeEquivConj : Continuous (latticeEquivConj N hN) := by
  rw [LatticeEquiv.continuous_iff_forall_continuous_eval]; intro y
  exact (continuousLinearEquiv N hN).continuous.comp
    (continuous_eval_const (F := LatticeEquiv E) y.val)

/-- `(latticeEquivConj N hN).symm` is SOT-continuous. -/
theorem continuous_latticeEquivConj_symm : Continuous (latticeEquivConj N hN).symm := by
  rw [LatticeEquiv.continuous_iff_forall_continuous_eval]; intro x
  exact (continuousLinearEquiv N hN).symm.continuous.comp
    (continuous_eval_const (F := LatticeEquiv (RenormedLattice N hN)) (ofVal x))

/-- Topological group isomorphism `ISO^≈(E) ≃ₜ* ISO^≈(RenormedLattice N hN)` under SOT. -/
noncomputable def latticeEquivConjContinuousMulEquiv :
    LatticeEquiv E ≃ₜ* LatticeEquiv (RenormedLattice N hN) where
  toMulEquiv := latticeEquivConj N hN
  continuous_toFun := continuous_latticeEquivConj N hN
  continuous_invFun := continuous_latticeEquivConj_symm N hN

/-- Lift an `N`-preserving `T : LatticeEquiv E` to `LatticeIsometry (RenormedLattice N hN)`. -/
noncomputable def mkLatticeIsometry (T : LatticeEquiv E) (hT : ∀ x : E, N (T x) = N x) :
    LatticeIsometry (RenormedLattice N hN) where
  toLinearIsometryEquiv :=
    { toLinearEquiv := (latticeEquivConj N hN T).toContinuousLinearEquiv.toLinearEquiv
      norm_map' := fun y ↦ hT y.val }
  map_sup' x y := RenormedLattice.ext (T.map_sup x.val y.val)

@[simp]
theorem mkLatticeIsometry_apply (T : LatticeEquiv E) (hT : ∀ x : E, N (T x) = N x)
    (y : RenormedLattice N hN) : mkLatticeIsometry N hN T hT y = ofVal (T y.val) := rfl

@[simp]
theorem toLatticeEquiv_mkLatticeIsometry (T : LatticeEquiv E)
    (hT : ∀ x : E, N (T x) = N x) :
    (mkLatticeIsometry N hN T hT).toLatticeEquiv = latticeEquivConj N hN T :=
  LatticeEquiv.ext fun _ ↦ rfl

/-- `T : LatticeEquiv E` conjugates into `ISO(RenormedLattice N hN)` iff `T` preserves `N`. -/
theorem mem_range_latticeIsometry_conj_iff (T : LatticeEquiv E) :
    latticeEquivConj N hN T ∈
      Set.range (LatticeIsometry.toLatticeEquiv :
        LatticeIsometry (RenormedLattice N hN) → LatticeEquiv (RenormedLattice N hN)) ↔
      ∀ x : E, N (T x) = N x := by
  refine ⟨?_, fun hT ↦ ⟨mkLatticeIsometry N hN T hT, toLatticeEquiv_mkLatticeIsometry N hN T hT⟩⟩
  rintro ⟨S, hS⟩ x
  have hx : S (ofVal x) = ofVal (T x) := DFunLike.congr_fun hS (ofVal x)
  calc N (T x) = ‖(ofVal (T x) : RenormedLattice N hN)‖ := rfl
    _ = ‖S (ofVal x)‖ := by rw [← hx]
    _ = ‖(ofVal x : RenormedLattice N hN)‖ := S.norm_map (ofVal x)
    _ = N x := rfl

end Instances

end RenormedLattice

/-! ### 4. Representations, topological faithfulness, and displays -/

section Displays

variable {G H E : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- A representation `ρ : G →ₜ* LatticeIsometry E` is *topologically faithful* if `ρ` is a
topological embedding into `LatticeIsometry E` equipped with the strong operator topology. -/
def IsTopologicallyFaithful (ρ : G →ₜ* LatticeIsometry E) : Prop :=
  Topology.IsEmbedding ρ

theorem isTopologicallyFaithful_def (ρ : G →ₜ* LatticeIsometry E) :
    IsTopologicallyFaithful ρ = Topology.IsEmbedding ρ := rfl

@[simp, grind =]
theorem isTopologicallyFaithful_iff (ρ : G →ₜ* LatticeIsometry E) :
    IsTopologicallyFaithful ρ ↔ Topology.IsEmbedding ρ := Iff.rfl

/-- Subgroup inclusion `K →ₜ* LatticeIsometry E` for `K : Subgroup (LatticeIsometry E)`. -/
def subgroupInclusion (K : Subgroup (LatticeIsometry E)) : K →ₜ* LatticeIsometry E where
  toMonoidHom := K.subtype
  continuous_toFun := continuous_subtype_val

@[simp]
theorem subgroupInclusion_apply (K : Subgroup (LatticeIsometry E)) (g : K) :
    subgroupInclusion K g = (g : LatticeIsometry E) := rfl

/-- Subgroup inclusion `subgroupInclusion K` is topologically faithful. -/
theorem isTopologicallyFaithful_subgroupInclusion (K : Subgroup (LatticeIsometry E)) :
    IsTopologicallyFaithful (subgroupInclusion K) :=
  Topology.IsEmbedding.subtypeVal

/-- A representation `ρ : G →ₜ* LatticeIsometry E` *has a display* if `ρ` is topologically
faithful and `E` admits an equivalent lattice norm `N` with `ISO(RenormedLattice N hN) = ρ(G)`. -/
def HasDisplay (ρ : G →ₜ* LatticeIsometry E) : Prop :=
  IsTopologicallyFaithful ρ ∧
    ∃ (N : Seminorm ℝ E) (hN : IsLatticeEquivNorm N),
      Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN (ρ g).toLatticeEquiv) =
        Set.range (LatticeIsometry.toLatticeEquiv :
          LatticeIsometry (RenormedLattice N hN) → LatticeEquiv (RenormedLattice N hN))

theorem hasDisplay_def (ρ : G →ₜ* LatticeIsometry E) :
    HasDisplay ρ =
      (IsTopologicallyFaithful ρ ∧
        ∃ (N : Seminorm ℝ E) (hN : IsLatticeEquivNorm N),
          Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN (ρ g).toLatticeEquiv) =
            Set.range (LatticeIsometry.toLatticeEquiv :
              LatticeIsometry (RenormedLattice N hN) →
                LatticeEquiv (RenormedLattice N hN))) := rfl

/-- Intrinsic `E`-side characterization of `HasDisplay ρ` in terms of `{T | ∀ x, N (T x) = N x}`. -/
theorem hasDisplay_iff_exists_seminorm {ρ : G →ₜ* LatticeIsometry E} :
    HasDisplay ρ ↔
      IsTopologicallyFaithful ρ ∧
        ∃ N : Seminorm ℝ E, IsLatticeEquivNorm N ∧
          Set.range (fun g : G ↦ (ρ g).toLatticeEquiv) =
            {T : LatticeEquiv E | ∀ x : E, N (T x) = N x} := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hrange⟩
    refine ⟨N, hN, Set.ext fun T ↦ ?_⟩
    rw [← (RenormedLattice.latticeEquivConj N hN).injective.mem_set_image,
      ← Set.range_comp, Function.comp_def, hrange,
      RenormedLattice.mem_range_latticeIsometry_conj_iff]
    rfl
  · rintro ⟨N, hN, hrange⟩
    refine ⟨N, hN, Set.ext fun U ↦ ?_⟩
    obtain ⟨T, rfl⟩ := (RenormedLattice.latticeEquivConj N hN).surjective U
    rw [RenormedLattice.mem_range_latticeIsometry_conj_iff]
    change (∃ g : G, RenormedLattice.latticeEquivConj N hN (ρ g).toLatticeEquiv =
      RenormedLattice.latticeEquivConj N hN T) ↔
      T ∈ {S : LatticeEquiv E | ∀ x : E, N (S x) = N x}
    rw [← hrange]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, (RenormedLattice.latticeEquivConj N hN).injective hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨g, congrArg (RenormedLattice.latticeEquivConj N hN) hg⟩⟩

/-- Every display `HasDisplay ρ` induces a topological group isomorphism
`G ≃ₜ* LatticeIsometry (RenormedLattice N hN)`. -/
theorem HasDisplay.exists_continuousMulEquiv {ρ : G →ₜ* LatticeIsometry E} (hρ : HasDisplay ρ) :
    ∃ (N : Seminorm ℝ E) (hN : IsLatticeEquivNorm N),
      Nonempty (G ≃ₜ* LatticeIsometry (RenormedLattice N hN)) := by
  obtain ⟨hfaith, N, hN, hrange⟩ := hasDisplay_iff_exists_seminorm.mp hρ
  have hpres : ∀ g : G, ∀ x : E, N ((ρ g).toLatticeEquiv x) = N x := fun g x ↦ by
    have hmem : (ρ g).toLatticeEquiv ∈ {T : LatticeEquiv E | ∀ y : E, N (T y) = N y} := by
      rw [← hrange]; exact ⟨g, rfl⟩
    exact hmem x
  let φ : G →* LatticeIsometry (RenormedLattice N hN) :=
    { toFun := fun g ↦ RenormedLattice.mkLatticeIsometry N hN (ρ g).toLatticeEquiv (hpres g)
      map_one' := LatticeIsometry.ext fun y ↦ by
        rw [RenormedLattice.mkLatticeIsometry_apply]; ext; simp
      map_mul' := fun g₁ g₂ ↦ LatticeIsometry.ext fun y ↦ by
        rw [RenormedLattice.mkLatticeIsometry_apply]; ext
        simp [RenormedLattice.mkLatticeIsometry_apply, map_mul] }
  have hcomp : LatticeIsometry.toLatticeEquiv ∘ φ =
      RenormedLattice.latticeEquivConj N hN ∘ LatticeIsometry.toLatticeEquiv ∘ ρ :=
    funext fun g ↦ RenormedLattice.toLatticeEquiv_mkLatticeIsometry N hN _ (hpres g)
  have hemb_φ : Topology.IsEmbedding φ :=
    LatticeIsometry.isEmbedding_toLatticeEquiv.of_comp_iff.mp (hcomp ▸
      ((RenormedLattice.latticeEquivConjContinuousMulEquiv N hN).toHomeomorph.isEmbedding.comp
        (LatticeIsometry.isEmbedding_toLatticeEquiv.comp hfaith)))
  have hsurj_φ : Function.Surjective φ := fun S ↦ by
    let T : LatticeEquiv E := (RenormedLattice.latticeEquivConj N hN).symm S.toLatticeEquiv
    have hT_conj : RenormedLattice.latticeEquivConj N hN T = S.toLatticeEquiv :=
      (RenormedLattice.latticeEquivConj N hN).apply_symm_apply S.toLatticeEquiv
    have hT_range : T ∈ Set.range (fun g : G ↦ (ρ g).toLatticeEquiv) := by
      rw [hrange]
      exact (RenormedLattice.mem_range_latticeIsometry_conj_iff N hN T).mp ⟨S, hT_conj.symm⟩
    obtain ⟨g, hg⟩ := hT_range
    refine ⟨g, LatticeIsometry.toLatticeEquiv_injective ?_⟩
    have h1 : (φ g).toLatticeEquiv = RenormedLattice.latticeEquivConj N hN (ρ g).toLatticeEquiv :=
      RenormedLattice.toLatticeEquiv_mkLatticeIsometry N hN (ρ g).toLatticeEquiv (hpres g)
    have h2 : (ρ g).toLatticeEquiv = T := hg
    rw [h1, h2, hT_conj]
  let homeo : G ≃ₜ LatticeIsometry (RenormedLattice N hN) :=
    (Equiv.ofBijective φ ⟨hemb_φ.injective, hsurj_φ⟩).toHomeomorphOfIsInducing hemb_φ.isInducing
  exact ⟨N, hN, ⟨{ homeo with map_mul' := φ.map_mul' }⟩⟩

/-- Precomposing a display with `e : G ≃ₜ* H` yields a display of `G` on `E`. -/
theorem HasDisplay.comp_continuousMulEquiv {ρ : H →ₜ* LatticeIsometry E} (hρ : HasDisplay ρ)
    (e : G ≃ₜ* H) : HasDisplay (ρ.comp (e : G →ₜ* H)) := by
  rw [hasDisplay_iff_exists_seminorm] at hρ ⊢
  obtain ⟨hfaith, N, hN, hrange⟩ := hρ
  refine ⟨hfaith.comp e.toHomeomorph.isEmbedding, N, hN, ?_⟩
  rw [← hrange]; ext T
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨e g, hg⟩, fun ⟨h, hh⟩ ↦ ⟨e.symm h, by simpa using hh⟩⟩

variable (G E) in
/-- A topological group `G` is *displayable on `E`* if some representation `ρ : G →ₜ* ISO(E)` is a
display. -/
def IsDisplayableOn : Prop :=
  ∃ ρ : G →ₜ* LatticeIsometry E, HasDisplay ρ

theorem isDisplayableOn_def :
    IsDisplayableOn G E = (∃ ρ : G →ₜ* LatticeIsometry E, HasDisplay ρ) := rfl

@[simp, grind =]
theorem isDisplayableOn_iff :
    IsDisplayableOn G E ↔ ∃ ρ : G →ₜ* LatticeIsometry E, HasDisplay ρ := Iff.rfl

/-- Displayability on `E` is invariant under topological group isomorphism `G ≃ₜ* H`. -/
theorem IsDisplayableOn.of_continuousMulEquiv (e : G ≃ₜ* H) (hH : IsDisplayableOn H E) :
    IsDisplayableOn G E :=
  let ⟨ρ, hρ⟩ := hH; ⟨ρ.comp (e : G →ₜ* H), hρ.comp_continuousMulEquiv e⟩

end Displays

end Papers.arxiv_2405_11148

end
