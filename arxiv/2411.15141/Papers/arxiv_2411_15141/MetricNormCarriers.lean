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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.UniformSpace.Pi

/-!
# Metric and Norm Carriers for Exponential Vector Spaces

Defines the space $\mathcal{D}(\mathbf{X})$ of metrics on a set $\mathbf{X}$ together with the
constant zero function (`MetricOrZero`), and the space $\mathcal{N}(\mathcal{X})$ of norms on a
vector space $\mathcal{X}$ together with the zero function (`NormOrZero`), along with their order,
algebraic operations, pointwise convergence topologies, and conversions to/from Mathlib
`MetricSpace`, `NormedAddCommGroup`, and `NormedSpace` structures.

## Main declarations

- `MetricOrZero`: space $\mathcal{D}(\mathbf{X})$ of metrics on `X` or `0`, with `UniformSpace`,
  `MetricOrZero.discrete`, `MetricOrZero.IsBounded`, and `MetricOrZero.pairSpread`.
- `NormOrZero`: space $\mathcal{N}(\mathcal{X})$ of norms on `X` or `0` (`e:spofnorms`), with
  `NormOrZero.toNormedAddCommGroup`, `NormOrZero.toNormedSpace`, and `NormOrZero.inducedTopology`.

## Source correspondence

- `main.tex`: Example `e:spofnorms` (Section 2), Section 3
  ($\mathcal{D}(\mathbf{X})$), Section 4 (`MetricOrZero.discrete`, boundedness, `pairSpread`),
  Section 6 (`NormOrZero.inducedTopology`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15141

open Filter Topology

section MetricCarrier

/-- The collection `𝒟(X)` of all metrics on `X` together with the constant zero function `O`. -/
@[ext]
structure MetricOrZero (X : Type*) where
  /-- The underlying distance function on `X × X`. -/
  toFun : X → X → ℝ
  /-- Nonnegativity of distance. -/
  nonneg' : ∀ x y : X, 0 ≤ toFun x y
  /-- Zero self-distance. -/
  self' : ∀ x : X, toFun x x = 0
  /-- Symmetry. -/
  symm' : ∀ x y : X, toFun x y = toFun y x
  /-- Triangle inequality. -/
  triangle' : ∀ x y z : X, toFun x z ≤ toFun x y + toFun y z
  /-- Either `toFun` is identically zero or it separates distinct points. -/
  zero_or_eq_of_zero' : (∀ x y : X, toFun x y = 0) ∨ (∀ x y : X, toFun x y = 0 → x = y)

instance {X : Type*} : CoeFun (MetricOrZero X) (fun _ => X → X → ℝ) :=
  ⟨MetricOrZero.toFun⟩

section MetricOrZeroAPI

variable {X : Type*}

@[simp]
theorem MetricOrZero.coe_mk (f : X → X → ℝ) (h1 : ∀ x y, 0 ≤ f x y) (h2 : ∀ x, f x x = 0)
    (h3 : ∀ x y, f x y = f y x) (h4 : ∀ x y z, f x z ≤ f x y + f y z)
    (h5 : (∀ x y, f x y = 0) ∨ (∀ x y, f x y = 0 → x = y)) :
    ⇑(MetricOrZero.mk f h1 h2 h3 h4 h5) = f :=
  rfl

theorem MetricOrZero.nonneg (ρ : MetricOrZero X) (x y : X) : 0 ≤ ρ x y :=
  ρ.nonneg' x y

@[simp]
theorem MetricOrZero.self (ρ : MetricOrZero X) (x : X) : ρ x x = 0 :=
  ρ.self' x

theorem MetricOrZero.symm (ρ : MetricOrZero X) (x y : X) : ρ x y = ρ y x :=
  ρ.symm' x y

theorem MetricOrZero.triangle (ρ : MetricOrZero X) (x y z : X) : ρ x z ≤ ρ x y + ρ y z :=
  ρ.triangle' x y z

instance : Zero (MetricOrZero X) where
  zero :=
    { toFun := fun _ _ => 0
      nonneg' := fun _ _ => le_rfl
      self' := fun _ => rfl
      symm' := fun _ _ => rfl
      triangle' := fun _ _ _ => by simp
      zero_or_eq_of_zero' := Or.inl fun _ _ => rfl }

@[simp]
theorem MetricOrZero.zero_apply (x y : X) : (0 : MetricOrZero X) x y = 0 :=
  rfl

theorem MetricOrZero.eq_zero_iff (ρ : MetricOrZero X) : ρ = 0 ↔ ∀ x y : X, ρ x y = 0 := by
  constructor
  · rintro rfl _ _; rfl
  · intro h; ext x y; exact h x y

theorem MetricOrZero.eq_of_apply_eq_zero {ρ : MetricOrZero X} (hρ : ρ ≠ 0) {x y : X}
    (hxy : ρ x y = 0) : x = y := by
  rcases ρ.zero_or_eq_of_zero' with h0 | hsep
  · exact absurd ((ρ.eq_zero_iff).mpr h0) hρ
  · exact hsep x y hxy

theorem MetricOrZero.pos_of_ne {ρ : MetricOrZero X} (hρ : ρ ≠ 0) {x y : X} (hxy : x ≠ y) :
    0 < ρ x y :=
  lt_of_le_of_ne (ρ.nonneg x y) fun h => hxy (ρ.eq_of_apply_eq_zero hρ h.symm)

theorem MetricOrZero.nontrivial_of_ne_zero {ρ : MetricOrZero X} (hρ : ρ ≠ 0) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hρ
  ext x y
  rw [Subsingleton.elim x y, ρ.self, MetricOrZero.zero_apply]

instance : Add (MetricOrZero X) where
  add ρ η :=
    { toFun := fun x y => ρ x y + η x y
      nonneg' := fun x y => add_nonneg (ρ.nonneg x y) (η.nonneg x y)
      self' := fun x => by simp
      symm' := fun x y => by rw [ρ.symm x y, η.symm x y]
      triangle' := fun x y z => by
        linarith [ρ.triangle x y z, η.triangle x y z]
      zero_or_eq_of_zero' := by
        by_cases hρ : ρ = 0
        · subst hρ
          simpa using η.zero_or_eq_of_zero'
        · right
          intro x y hsum
          have h0 : ρ x y = 0 := by
            linarith [ρ.nonneg x y, η.nonneg x y]
          exact ρ.eq_of_apply_eq_zero hρ h0 }

@[simp]
theorem MetricOrZero.add_apply (ρ η : MetricOrZero X) (x y : X) :
    (ρ + η) x y = ρ x y + η x y :=
  rfl

instance {𝕜 : Type*} [RCLike 𝕜] : SMul 𝕜 (MetricOrZero X) where
  smul α ρ :=
    { toFun := fun x y => ‖α‖ * ρ x y
      nonneg' := fun x y => mul_nonneg (norm_nonneg α) (ρ.nonneg x y)
      self' := fun x => by simp
      symm' := fun x y => by rw [ρ.symm x y]
      triangle' := fun x y z => by
        calc
          ‖α‖ * ρ x z ≤ ‖α‖ * (ρ x y + ρ y z) :=
            mul_le_mul_of_nonneg_left (ρ.triangle x y z) (norm_nonneg α)
          _ = ‖α‖ * ρ x y + ‖α‖ * ρ y z := mul_add _ _ _
      zero_or_eq_of_zero' := by
        by_cases hα : α = 0
        · left; intro x y; simp [hα]
        · by_cases hρ : ρ = 0
          · left; intro x y; simp [hρ]
          · right
            intro x y hmul
            have h0 : ρ x y = 0 :=
              (mul_eq_zero.mp hmul).resolve_left (norm_ne_zero_iff.mpr hα)
            exact ρ.eq_of_apply_eq_zero hρ h0 }

@[simp]
theorem MetricOrZero.smul_apply {𝕜 : Type*} [RCLike 𝕜] (α : 𝕜) (ρ : MetricOrZero X) (x y : X) :
    (α • ρ) x y = ‖α‖ * ρ x y :=
  rfl

instance : PartialOrder (MetricOrZero X) where
  le ρ η := ∀ x y : X, ρ x y ≤ η x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 x y := (h1 x y).trans (h2 x y)
  le_antisymm _ _ h1 h2 := MetricOrZero.ext (funext₂ fun x y => le_antisymm (h1 x y) (h2 x y))

theorem MetricOrZero.le_iff {ρ η : MetricOrZero X} : ρ ≤ η ↔ ∀ x y : X, ρ x y ≤ η x y :=
  Iff.rfl

instance : UniformSpace (MetricOrZero X) :=
  UniformSpace.comap (fun ρ : MetricOrZero X => fun p : X × X => ρ p.1 p.2) inferInstance

theorem MetricOrZero.isUniformInducing_eval :
    IsUniformInducing (fun ρ : MetricOrZero X => fun p : X × X => ρ p.1 p.2) :=
  ⟨rfl⟩

theorem MetricOrZero.isInducing_eval :
    IsInducing (fun ρ : MetricOrZero X => fun p : X × X => ρ p.1 p.2) :=
  MetricOrZero.isUniformInducing_eval.isInducing

theorem MetricOrZero.tendsto_iff_pointwise {ι : Type*} {l : Filter ι}
    {u : ι → MetricOrZero X} {ρ : MetricOrZero X} :
    Tendsto u l (𝓝 ρ) ↔ ∀ x y : X, Tendsto (fun i => u i x y) l (𝓝 (ρ x y)) := by
  rw [MetricOrZero.isInducing_eval.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h x y => h (x, y), fun h p => h p.1 p.2⟩

/-- Embed a `MetricSpace` structure as an element of `MetricOrZero X`. -/
def MetricOrZero.ofMetricSpace [MetricSpace X] : MetricOrZero X where
  toFun := dist
  nonneg' := fun _ _ => dist_nonneg
  self' := dist_self
  symm' := dist_comm
  triangle' := dist_triangle
  zero_or_eq_of_zero' := Or.inr fun _ _ => dist_eq_zero.mp

@[simp]
theorem MetricOrZero.ofMetricSpace_apply [MetricSpace X] (x y : X) :
    (MetricOrZero.ofMetricSpace (X := X)) x y = dist x y := by
  rfl

theorem MetricOrZero.ofMetricSpace_ne_zero [MetricSpace X] [Nontrivial X] :
    (MetricOrZero.ofMetricSpace (X := X)) ≠ 0 := by
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  intro h0
  have h1 := congrArg (fun ρ : MetricOrZero X => ρ x y) h0
  simp [dist_eq_zero, hxy] at h1

/-- Reconstruct a `MetricSpace` from a non-zero element of `MetricOrZero X`. -/
@[instance_reducible]
def MetricOrZero.toMetricSpace {ρ : MetricOrZero X} (hρ : ρ ≠ 0) : MetricSpace X where
  dist := ρ
  dist_self := ρ.self
  dist_comm := ρ.symm
  dist_triangle := ρ.triangle
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := ρ.eq_of_apply_eq_zero hρ h

@[simp]
theorem MetricOrZero.toMetricSpace_dist {ρ : MetricOrZero X} (hρ : ρ ≠ 0) (x y : X) :
    @dist X (ρ.toMetricSpace hρ).toDist x y = ρ x y := by
  rfl

/-- The discrete metric `ρ_d` on `X`. -/
noncomputable def MetricOrZero.discrete (X : Type*) : MetricOrZero X where
  toFun x y := by
    classical
    exact if x = y then 0 else 1
  nonneg' x y := by
    classical
    split_ifs <;> norm_num
  self' x := by
    classical
    simp
  symm' x y := by
    classical
    by_cases h : x = y <;> simp [h, eq_comm]
  triangle' x y z := by
    classical
    by_cases hxz : x = z
    · subst hxz; simp; split_ifs <;> norm_num
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp [hxz, hxy]
        split_ifs <;> norm_num
  zero_or_eq_of_zero' := by
    classical
    right
    intro x y h
    by_contra hne
    simp [hne] at h

theorem MetricOrZero.discrete_apply_self (x : X) : MetricOrZero.discrete X x x = 0 := by
  classical
  simp [MetricOrZero.discrete]

theorem MetricOrZero.discrete_apply_of_ne {x y : X} (h : x ≠ y) :
    MetricOrZero.discrete X x y = 1 := by
  classical
  simp [MetricOrZero.discrete, h]

theorem MetricOrZero.discrete_ne_zero [Nontrivial X] : MetricOrZero.discrete X ≠ 0 := by
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  intro h0
  have h1 := MetricOrZero.discrete_apply_of_ne hxy
  rw [h0] at h1
  norm_num at h1

/-- Boundedness of a metric in `𝒟(X)`. -/
def MetricOrZero.IsBounded (ρ : MetricOrZero X) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, ρ x y ≤ M

@[simp]
theorem MetricOrZero.isBounded_iff (ρ : MetricOrZero X) :
    ρ.IsBounded ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, ρ x y ≤ M :=
  Iff.rfl

theorem MetricOrZero.isBounded_zero : (0 : MetricOrZero X).IsBounded :=
  ⟨0, le_rfl, fun _ _ => le_rfl⟩

theorem MetricOrZero.isBounded_discrete : (MetricOrZero.discrete X).IsBounded := by
  classical
  refine ⟨1, zero_le_one, fun x y => ?_⟩
  by_cases h : x = y
  · rw [h, MetricOrZero.discrete_apply_self]; exact zero_le_one
  · rw [MetricOrZero.discrete_apply_of_ne h]

theorem MetricOrZero.IsBounded.mono {ρ η : MetricOrZero X} (hle : ρ ≤ η)
    (hη : η.IsBounded) : ρ.IsBounded := by
  rcases hη with ⟨M, hM, hbd⟩
  exact ⟨M, hM, fun x y => (hle x y).trans (hbd x y)⟩

/-- Off-diagonal infimum `inf_{x ≠ y} ρ(x, y)` of a metric in `𝒟(X)`. -/
noncomputable def MetricOrZero.pairSpread (ρ : MetricOrZero X) : ℝ :=
  sInf {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ρ x y}

theorem MetricOrZero.pairSpread_nonneg (ρ : MetricOrZero X) : 0 ≤ ρ.pairSpread := by
  apply Real.sInf_nonneg
  rintro r ⟨x, y, _, rfl⟩
  exact ρ.nonneg x y

theorem MetricOrZero.pairSpread_le_of_ne (ρ : MetricOrZero X) {x y : X} (h : x ≠ y) :
    ρ.pairSpread ≤ ρ x y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨u, v, _, rfl⟩
    exact ρ.nonneg u v
  · exact ⟨x, y, h, rfl⟩

theorem MetricOrZero.le_pairSpread_iff [Nontrivial X] (ρ : MetricOrZero X) {c : ℝ} :
    c ≤ ρ.pairSpread ↔ ∀ x y : X, x ≠ y → c ≤ ρ x y := by
  rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
  refine ⟨fun h x y hxy => h.trans (ρ.pairSpread_le_of_ne hxy), fun h => ?_⟩
  refine le_csInf ⟨ρ x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro r ⟨x, y, hxy, rfl⟩
  exact h x y hxy

theorem MetricOrZero.pairSpread_discrete [Nontrivial X] :
    (MetricOrZero.discrete X).pairSpread = 1 := by
  apply le_antisymm
  · rcases exists_pair_ne X with ⟨x, y, hxy⟩
    calc
      (MetricOrZero.discrete X).pairSpread ≤ MetricOrZero.discrete X x y :=
        (MetricOrZero.discrete X).pairSpread_le_of_ne hxy
      _ = 1 := MetricOrZero.discrete_apply_of_ne hxy
  · rw [MetricOrZero.le_pairSpread_iff]
    intro x y hxy
    rw [MetricOrZero.discrete_apply_of_ne hxy]

end MetricOrZeroAPI

end MetricCarrier

section NormCarrier

/-- The collection `𝒩(𝒳)` of all norms on `𝒳` together with the zero function `O`
(`e:spofnorms`). -/
@[ext]
structure NormOrZero (𝕜 : Type*) (X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The underlying seminorm on `X`. -/
  toSeminorm : Seminorm 𝕜 X
  /-- Either the seminorm is zero or it vanishes only at `0`. -/
  zero_or_eq_zero' : toSeminorm = 0 ∨ ∀ x : X, toSeminorm x = 0 → x = 0

instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    CoeFun (NormOrZero 𝕜 X) (fun _ => X → ℝ) :=
  ⟨fun f => f.toSeminorm⟩

section NormOrZeroAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

@[simp]
theorem NormOrZero.coe_mk (p : Seminorm 𝕜 X) (h : p = 0 ∨ ∀ x : X, p x = 0 → x = 0) :
    ⇑(NormOrZero.mk p h) = p :=
  rfl

theorem NormOrZero.apply_nonneg (f : NormOrZero 𝕜 X) (x : X) : 0 ≤ f x := by
  have h := f.toSeminorm.add_le' x (-x)
  rw [add_neg_cancel, f.toSeminorm.map_zero', f.toSeminorm.neg'] at h
  change 0 ≤ f.toSeminorm.toFun x
  linarith

@[simp]
theorem NormOrZero.map_zero' (f : NormOrZero 𝕜 X) : f 0 = 0 :=
  f.toSeminorm.map_zero'

theorem NormOrZero.map_add_le (f : NormOrZero 𝕜 X) (x y : X) : f (x + y) ≤ f x + f y :=
  f.toSeminorm.add_le' x y

theorem NormOrZero.map_smul_eq_mul (f : NormOrZero 𝕜 X) (α : 𝕜) (x : X) :
    f (α • x) = ‖α‖ * f x :=
  f.toSeminorm.smul' α x

theorem NormOrZero.map_neg_eq (f : NormOrZero 𝕜 X) (x : X) : f (-x) = f x :=
  f.toSeminorm.neg' x

theorem NormOrZero.map_sub_rev (f : NormOrZero 𝕜 X) (x y : X) : f (x - y) = f (y - x) := by
  rw [← f.map_neg_eq]
  congr 1
  abel

instance : Zero (NormOrZero 𝕜 X) where
  zero := ⟨0, Or.inl rfl⟩

@[simp]
theorem NormOrZero.zero_apply (x : X) : (0 : NormOrZero 𝕜 X) x = 0 :=
  rfl

theorem NormOrZero.eq_zero_iff (f : NormOrZero 𝕜 X) : f = 0 ↔ ∀ x : X, f x = 0 := by
  constructor
  · rintro rfl _; rfl
  · intro h
    ext x
    exact h x

theorem NormOrZero.eq_zero_of_apply_eq_zero {f : NormOrZero 𝕜 X} (hf : f ≠ 0) {x : X}
    (hx : f x = 0) : x = 0 := by
  rcases f.zero_or_eq_zero' with h0 | hsep
  · exfalso
    apply hf
    ext y
    change f.toSeminorm y = 0
    rw [h0]
    rfl
  · exact hsep x hx

theorem NormOrZero.pos_of_ne_zero {f : NormOrZero 𝕜 X} (hf : f ≠ 0) {x : X} (hx : x ≠ 0) :
    0 < f x :=
  lt_of_le_of_ne (f.apply_nonneg x) fun h => hx (f.eq_zero_of_apply_eq_zero hf h.symm)

theorem NormOrZero.nontrivial_of_ne_zero {f : NormOrZero 𝕜 X} (hf : f ≠ 0) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hf
  ext x
  rw [Subsingleton.elim x 0, f.map_zero', NormOrZero.zero_apply]

instance : Add (NormOrZero 𝕜 X) where
  add f g :=
    { toSeminorm := f.toSeminorm + g.toSeminorm
      zero_or_eq_zero' := by
        by_cases hf : f = 0
        · subst hf
          rcases g.zero_or_eq_zero' with hg0 | hgsep
          · left
            ext x
            change (0 : Seminorm 𝕜 X) x + g.toSeminorm x = (0 : Seminorm 𝕜 X) x
            rw [hg0]
            simp
          · right
            intro x hx
            apply hgsep x
            change (0 : Seminorm 𝕜 X) x + g.toSeminorm x = 0 at hx
            simpa using hx
        · right
          intro x hx
          have hfx : f x = 0 := by
            have hsum : f x + g x = 0 := hx
            linarith [f.apply_nonneg x, g.apply_nonneg x]
          exact f.eq_zero_of_apply_eq_zero hf hfx }

@[simp]
theorem NormOrZero.add_apply (f g : NormOrZero 𝕜 X) (x : X) : (f + g) x = f x + g x :=
  rfl

instance : SMul 𝕜 (NormOrZero 𝕜 X) where
  smul α f :=
    { toSeminorm := ‖α‖₊ • f.toSeminorm
      zero_or_eq_zero' := by
        by_cases hα : α = 0
        · left
          ext x
          simp [hα]
        · by_cases hf : f = 0
          · left
            ext x
            change ‖α‖ * f x = 0
            simp [hf]
          · right
            intro x hx
            have hmul : ‖α‖ * f x = 0 := hx
            have hfx : f x = 0 :=
              (mul_eq_zero.mp hmul).resolve_left (norm_ne_zero_iff.mpr hα)
            exact f.eq_zero_of_apply_eq_zero hf hfx }

@[simp]
theorem NormOrZero.smul_apply (α : 𝕜) (f : NormOrZero 𝕜 X) (x : X) :
    (α • f) x = ‖α‖ * f x :=
  rfl

instance : PartialOrder (NormOrZero 𝕜 X) where
  le f g := ∀ x : X, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 x := (h1 x).trans (h2 x)
  le_antisymm _ _ h1 h2 := NormOrZero.ext (Seminorm.ext fun x => le_antisymm (h1 x) (h2 x))

theorem NormOrZero.le_iff {f g : NormOrZero 𝕜 X} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

instance : TopologicalSpace (NormOrZero 𝕜 X) :=
  TopologicalSpace.induced (fun f : NormOrZero 𝕜 X => (f : X → ℝ)) inferInstance

theorem NormOrZero.isInducing_eval :
    IsInducing (fun f : NormOrZero 𝕜 X => (f : X → ℝ)) :=
  ⟨rfl⟩

theorem NormOrZero.tendsto_iff_pointwise {ι : Type*} {l : Filter ι}
    {u : ι → NormOrZero 𝕜 X} {f : NormOrZero 𝕜 X} :
    Tendsto u l (𝓝 f) ↔ ∀ x : X, Tendsto (fun i => u i x) l (𝓝 (f x)) := by
  rw [NormOrZero.isInducing_eval.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- Embed a `NormedAddCommGroup` structure as an element of `NormOrZero 𝕜 X`. -/
def NormOrZero.ofNormedAddCommGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormOrZero 𝕜 E where
  toSeminorm :=
    { toFun := norm
      map_zero' := norm_zero
      add_le' := norm_add_le
      neg' := norm_neg
      smul' := fun a x => by simp [norm_smul] }
  zero_or_eq_zero' := Or.inr fun _ h => norm_eq_zero.mp h

@[simp]
theorem NormOrZero.ofNormedAddCommGroup_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : E) :
    (NormOrZero.ofNormedAddCommGroup (𝕜 := 𝕜) (E := E)) x = ‖x‖ := by
  rfl

/-- Reconstruct a `NormedAddCommGroup` from a non-zero element of `NormOrZero 𝕜 X`. -/
@[instance_reducible]
def NormOrZero.toNormedAddCommGroup {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    NormedAddCommGroup X where
  norm := f
  dist x y := f (x - y)
  dist_self x := by simp
  dist_comm x y := f.map_sub_rev x y
  dist_triangle x y z := by
    calc
      f (x - z) = f ((x - y) + (y - z)) := by abel_nf
      _ ≤ f (x - y) + f (y - z) := f.map_add_le _ _
  edist_dist _ _ := rfl
  dist_eq x y := by
    change f (x - y) = f (-x + y)
    rw [← f.map_neg_eq]
    congr 1
    abel
  eq_of_dist_eq_zero h := sub_eq_zero.mp (f.eq_zero_of_apply_eq_zero hf h)

@[simp]
theorem NormOrZero.toNormedAddCommGroup_norm {f : NormOrZero 𝕜 X} (hf : f ≠ 0) (x : X) :
    @norm X (f.toNormedAddCommGroup hf).toNorm x = f x := by
  rfl

/-- Reconstruct a `NormedSpace` from a non-zero element of `NormOrZero 𝕜 X`. -/
@[instance_reducible]
def NormOrZero.toNormedSpace {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    @NormedSpace 𝕜 X _ (f.toNormedAddCommGroup hf).toSeminormedAddCommGroup :=
  @NormedSpace.mk 𝕜 X _ (f.toNormedAddCommGroup hf).toSeminormedAddCommGroup inferInstance
    fun a x => by
      change f (a • x) ≤ ‖a‖ * f x
      exact (f.map_smul_eq_mul a x).le

/-- The pseudometric structure on `X` induced by `f ∈ 𝒩(𝒳)` via `(x, y) ↦ f (x - y)`. -/
@[instance_reducible]
def NormOrZero.toPseudoMetricSpace (f : NormOrZero 𝕜 X) : PseudoMetricSpace X where
  dist x y := f (x - y)
  dist_self x := by simp
  dist_comm x y := f.map_sub_rev x y
  dist_triangle x y z := by
    calc
      f (x - z) = f ((x - y) + (y - z)) := by abel_nf
      _ ≤ f (x - y) + f (y - z) := f.map_add_le _ _
  edist_dist _ _ := rfl

@[simp]
theorem NormOrZero.toPseudoMetricSpace_dist (f : NormOrZero 𝕜 X) (x y : X) :
    @dist X f.toPseudoMetricSpace.toDist x y = f (x - y) := by
  rfl

/-- The topology on `X` induced by `f ∈ 𝒩(𝒳)` via the seminorm pseudometric `(x, y) ↦ f (x - y)`. -/
@[instance_reducible]
def NormOrZero.inducedTopology (f : NormOrZero 𝕜 X) : TopologicalSpace X :=
  f.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem NormOrZero.mem_nhds_inducedTopology (f : NormOrZero 𝕜 X) {x : X} {s : Set X} :
    s ∈ @nhds X f.inducedTopology x ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ y : X, f (y - x) < ε → y ∈ s := by
  let _ : PseudoMetricSpace X := f.toPseudoMetricSpace
  exact Metric.nhds_basis_ball.mem_iff

theorem NormOrZero.inducedTopology_eq_toNormedAddCommGroup {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    (f.toNormedAddCommGroup hf).toUniformSpace.toTopologicalSpace = f.inducedTopology := by
  let pm₁ : PseudoMetricSpace X :=
    (f.toNormedAddCommGroup hf).toSeminormedAddCommGroup.toPseudoMetricSpace
  let pm₂ : PseudoMetricSpace X := f.toPseudoMetricSpace
  change pm₁.toUniformSpace.toTopologicalSpace = pm₂.toUniformSpace.toTopologicalSpace
  congr 1

end NormOrZeroAPI

end NormCarrier

end Papers.arxiv_2411_15141
end
