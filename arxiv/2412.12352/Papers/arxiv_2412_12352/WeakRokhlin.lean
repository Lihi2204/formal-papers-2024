module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2412_12352.Conjugation

/-!
# Product Factor Approximation, Weak Rokhlin Property of `ℳ_{G,Γ}`, and Witnesses

This module formalizes product factor approximation (Section 3, Lemma 3), the weak Rokhlin
property of $\mathcal{M}_{\mathcal{G},\Gamma}$ (Section 3, Claim 6), a non-degenerate Bernoulli
shift witness in $\mathcal{M}_{\mathbb{Z},\Gamma}$ together with a counterexample to the unscaled
inequality $\mathrm{w}_{\mathcal{G},\Gamma}^{(n,k)} \le \mathrm{s}^{(n,k)}$ from the proof of
Theorem 4, and the noncommutative two-generator group from Introduction Remark 3 of S. V. Tikhonov,
*On mixing actions of locally compact groups* (`main.tex`,
`arXiv:2412.12352v1`).

## Main declarations

- `Papers.«arxiv-2412.12352».conjIsoAction`,
  `Papers.«arxiv-2412.12352».conjIsoMixingAction`,
  `Papers.«arxiv-2412.12352».mem_closure_conjOrbit_prod_left`,
  `Papers.«arxiv-2412.12352».mem_closure_conjOrbit_prod_right`,
  `Papers.«arxiv-2412.12352».exists_mixingAction_infinitePi_dense_factors`:
  transport along measure-algebra isomorphisms and approximation of each factor by the
  conjugation orbit of a binary or countable diagonal product on an atomless standard Borel
  probability space (Section 3, Lemma 3).
- `Papers.«arxiv-2412.12352».hasWeakRokhlinProperty_mixingAction`,
  `Papers.«arxiv-2412.12352».mem_residual_dense_conjOrbit_mixingAction`:
  the weak Rokhlin property of `ℳ_{G,Γ}` and comeagerness of actions with dense conjugation
  orbits (Section 3, Claim 6).
- `Papers.«arxiv-2412.12352».bernoulliMeasure`, `Papers.«arxiv-2412.12352».bernoulliShiftAction`,
  `Papers.«arxiv-2412.12352».exists_nontrivial_mixingAction_bernoulli`,
  `Papers.«arxiv-2412.12352».exists_sLeashDist_lt_wLeashDistPartial₂`,
  `Papers.«arxiv-2412.12352».RemarkThreeGroup`,
  `Papers.«arxiv-2412.12352».hasWeakRokhlinProperty_remarkThreeGroup`:
  concrete intended-domain Bernoulli shift witness on `(ℤ → Bool)`, counterexample to
  `w_{G,Γ}^{(0,0)} ≤ s^{(0,0)}` from Theorem 4's proof display, and the noncommutative
  two-generator group $\mathcal{H}_n = \mathbb{Z}^n \rtimes \mathbb{Z}/n\mathbb{Z}$ from
  Introduction Remark 3.

## Source correspondence

`main.tex` (`arXiv:2412.12352v1`):
- Introduction, Remark 3 (`lines 166–175`): `RemarkThreeGroup`, `remarkThreeGen₀`,
  `remarkThreeGen₁`, `remarkThreeGamma`, `remarkThreeGen₀_pow`, `remarkThreeGen₁_conj_comm`,
  `subgroup_closure_remarkThreeGens`, `remarkThreeGen₀_mul_gen₁_ne_of_two_le`,
  `hasWeakRokhlinProperty_remarkThreeGroup`.
- Section 2, Theorem 4 proof display (`line 800`): `exists_sLeashDist_lt_wLeashDistPartial₂`.
- Section 3, Lemma 3 (`lines 912–942`): `conjIsoAction`, `conjIsoMixingAction`,
  `mem_closure_conjOrbit_prod_left`, `mem_closure_conjOrbit_prod_right`,
  `exists_mixingAction_infinitePi_dense_factors`.
- Section 3, Claim 6 (`lines 943–962`): `hasWeakRokhlinProperty_mixingAction`,
  `mem_residual_dense_conjOrbit_mixingAction`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff Topology

namespace Papers.arxiv_2412_12352

/-! ### Private Elementary Helpers -/

section PrivateHelpers

private lemma sSup_image_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Set α) :
    0 ≤ sSup (f '' s) := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x

private lemma sSup_image_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) {s : Set α}
    (hf : ∀ x ∈ s, f x ≤ C) : sSup (f '' s) ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx) hC

private lemma le_sSup_image_of_mem {α : Type*} {f : α → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C)
    {s : Set α} {x : α} (hx : x ∈ s) : f x ≤ sSup (f '' s) :=
  le_csSup ⟨C, fun _ ⟨y, _, hfy⟩ ↦ hfy ▸ hf y⟩ (Set.mem_image_of_mem f hx)

end PrivateHelpers

/-! ### 1. Product Factor Approximation (Lemma 3) -/

section ProductApproximation

variable {G : Type*} [Group G] [TopologicalSpace G]

section Transport

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- Transport a `MeasureAction G μ₁` along `v : MeasureAlgebraIso μ₁ μ₂` via
`conjIsoAction v T g b = v (T g (v.symm b))`. -/
noncomputable def conjIsoAction (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MeasureAction G μ₁) : MeasureAction G μ₂ :=
  MeasureAction.ofContinuousHom (v.conjAut.toMonoidHom.comp T.toMonoidHom)
    (v.continuous_conjAut.comp T.continuous)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».conjIsoAction`. -/
theorem conjIsoAction_def (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MeasureAction G μ₁) (g : G) :
    conjIsoAction v T g = v.conjAut (T g) := rfl

@[simp, grind =]
theorem conjIsoAction_apply (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MeasureAction G μ₁) (g : G) (b : MeasureAlgebra μ₂) :
    conjIsoAction v T g b = v (T g (v.symm b)) := rfl

/-- Transport along `MeasureAlgebraIso` preserves `IsGammaMixing`. -/
theorem IsGammaMixing.conjIso {Γ : Set G} {T : MeasureAction G μ₁} (hT : IsGammaMixing Γ T)
    (v : MeasureAlgebraIso μ₁ μ₂) : IsGammaMixing Γ (conjIsoAction v T) := by
  intro a b
  have heq : (fun g : G ↦ (conjIsoAction v T g a ⊓ b).measure.toReal) =
      fun g : G ↦ (T g (v.symm a) ⊓ v.symm b).measure.toReal := by
    ext g
    have h1 : conjIsoAction v T g a ⊓ b = v (T g (v.symm a) ⊓ v.symm b) := by
      rw [v.map_inf, v.apply_symm_apply, conjIsoAction_apply]
    rw [h1, v.measure_apply]
  have hm : a.measure.toReal * b.measure.toReal =
      (v.symm a).measure.toReal * (v.symm b).measure.toReal := by
    simp
  rw [heq, hm]
  exact hT (v.symm a) (v.symm b)

/-- Transport a `MixingAction G Γ μ₁` along `v : MeasureAlgebraIso μ₁ μ₂`. -/
noncomputable def conjIsoMixingAction {Γ : Set G} (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MixingAction G Γ μ₁) : MixingAction G Γ μ₂ :=
  ⟨conjIsoAction v T.1, T.2.conjIso v⟩

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».conjIsoMixingAction`. -/
theorem conjIsoMixingAction_def {Γ : Set G} (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MixingAction G Γ μ₁) :
    conjIsoMixingAction v T = ⟨conjIsoAction v T.1, T.2.conjIso v⟩ := rfl

@[simp, grind =]
theorem conjIsoMixingAction_apply {Γ : Set G} (v : MeasureAlgebraIso μ₁ μ₂)
    (T : MixingAction G Γ μ₁) (g : G) (b : MeasureAlgebra μ₂) :
    (conjIsoMixingAction v T).1 g b = v (T.1 g (v.symm b)) := rfl

end Transport

private def isoSelfToAut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (w : MeasureAlgebraIso μ μ) : MeasureAlgebraAut μ where
  toOrderIso := w.toOrderIso
  measure_map := w.measure_map

private lemma conjMixingAction_isoSelfToAut_conjIsoMixingAction {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Γ : Set G}
    (v₀ v : MeasureAlgebraIso μ μ') (Q : MixingAction G Γ μ') :
    conjMixingAction (isoSelfToAut (v₀.trans v.symm)) (conjIsoMixingAction v₀.symm Q) =
      conjIsoMixingAction v.symm Q := by
  ext g a
  change v.symm (v₀ (v₀.symm (Q.1 g (v₀ (v₀.symm (v a)))))) = v.symm (Q.1 g (v a))
  simp

section LemmaThree

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]

omit [Group G] [TopologicalSpace G] [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] in
private lemma sSup_wotDistPartial_eq_zero (A : ℕ → MeasureAlgebra μ) (k : ℕ) (S : Set G)
    (φ ψ : G → MeasureAlgebraAut μ) (hzero : ∀ g : G, wotDistPartial A k (φ g) (ψ g) = 0) :
    sSup ((fun g ↦ wotDistPartial A k (φ g) (ψ g)) '' S) = 0 :=
  le_antisymm (sSup_image_le le_rfl fun g _ ↦ (hzero g).le)
    (sSup_image_nonneg (fun _ ↦ wotDistPartial_nonneg A k _ _) _)

omit [Group G] [TopologicalSpace G] [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] in
private lemma wotDistPartial_eq_zero_of_measure_eq (A : ℕ → MeasureAlgebra μ) (k : ℕ)
    (φ ψ : MeasureAlgebraAut μ)
    (hm : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      (ψ (A i) ⊓ A j).measure = (φ (A i) ⊓ A j).measure) :
    wotDistPartial A k φ ψ = 0 := by
  rw [wotDistPartial_def]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hm i hi j hj, sub_self, abs_zero, mul_zero]

/-- **Section 3, Lemma 3 (left factor)**: on an atomless standard Borel probability space `(Ω, μ)`,
for any `T, S : MixingAction G Γ μ` and any isomorphism `v₀ : MeasureAlgebraIso μ (μ.prod μ)`,
the conjugation orbit of `P := conjIsoMixingAction v₀.symm (T.prod S)` contains `T` in its closure
in the leash topology. -/
theorem mem_closure_conjOrbit_prod_left (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T S : MixingAction G Γ μ)
    (v₀ : MeasureAlgebraIso μ (μ.prod μ)) :
    @Membership.mem (MixingAction G Γ μ) (Set (MixingAction G Γ μ)) _
      (@closure (MixingAction G Γ μ)
        (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
        (conjOrbit (conjIsoMixingAction v₀.symm (T.prod S)))) T := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen T)]
  rintro ⟨⟨n, k⟩, ε⟩ hε
  obtain ⟨v, hv⟩ := exists_measureAlgebraIso_prod_map_eq μ (fun i : Fin (k + 1) ↦ A i.1)
  let U : MeasureAlgebraAut μ := isoSelfToAut (v₀.trans v.symm)
  refine ⟨conjMixingAction U (conjIsoMixingAction v₀.symm (T.prod S)),
    Set.mem_range_self U, ?_⟩
  rw [conjMixingAction_isoSelfToAut_conjIsoMixingAction, mem_pball, sLeashDist_def,
    sSup_wotDistPartial_eq_zero]
  · exact hε
  · refine fun g ↦ wotDistPartial_eq_zero_of_measure_eq A k _ _ fun i hi j hj ↦ ?_
    have hvi : v (A i) = MeasureAlgebra.prodClass (A i) ⊤ := hv ⟨i, Finset.mem_range.mp hi⟩
    have hvj : v (A j) = MeasureAlgebra.prodClass (A j) ⊤ := hv ⟨j, Finset.mem_range.mp hj⟩
    calc ((conjIsoMixingAction v.symm (T.prod S)).1 g (A i) ⊓ A j).measure
        = (v ((conjIsoMixingAction v.symm (T.prod S)).1 g (A i) ⊓ A j)).measure :=
            (v.measure_apply _).symm
      _ = (MeasureAlgebra.prodClass (T.1 g (A i)) ⊤ ⊓
            MeasureAlgebra.prodClass (A j) ⊤).measure := by
            rw [v.map_inf, conjIsoMixingAction_apply, v.symm_symm,
              v.apply_symm_apply, hvi, hvj, MixingAction.prod_apply,
              MeasureAlgebraAut.prod_apply_prodClass, MeasureAlgebraAut.map_top]
      _ = (MeasureAlgebra.prodClass (T.1 g (A i) ⊓ A j) ⊤).measure := by
            rw [← MeasureAlgebra.prodClass_inf, top_inf_eq]
      _ = (T.1 g (A i) ⊓ A j).measure := by
            rw [MeasureAlgebra.measure_prodClass, MeasureAlgebra.measure_top, measure_univ,
              mul_one]

/-- **Section 3, Lemma 3 (right factor)**: on an atomless standard Borel probability space `(Ω, μ)`,
for any `T, S : MixingAction G Γ μ` and any isomorphism `v₀ : MeasureAlgebraIso μ (μ.prod μ)`,
the conjugation orbit of `P := conjIsoMixingAction v₀.symm (T.prod S)` also contains `S` in its
closure in the leash topology. -/
theorem mem_closure_conjOrbit_prod_right (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T S : MixingAction G Γ μ)
    (v₀ : MeasureAlgebraIso μ (μ.prod μ)) :
    @Membership.mem (MixingAction G Γ μ) (Set (MixingAction G Γ μ)) _
      (@closure (MixingAction G Γ μ)
        (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
        (conjOrbit (conjIsoMixingAction v₀.symm (T.prod S)))) S := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen S)]
  rintro ⟨⟨n, k⟩, ε⟩ hε
  obtain ⟨v, hv⟩ := exists_measureAlgebraIso_prod_map_eq μ (fun i : Fin (k + 1) ↦ A i.1)
  have hswap_meas : ∀ E : Set (Ω × Ω), MeasurableSet E →
      (μ.prod μ) (Prod.swap ⁻¹' E) = (μ.prod μ) E := fun E hE ↦ by
    rw [← Measure.map_apply measurable_swap hE, Measure.prod_swap]
  let swapFn : MeasureAlgebra (μ.prod μ) → MeasureAlgebra (μ.prod μ) :=
    Quotient.map (fun E ↦ ⟨Prod.swap ⁻¹' E.1, E.2.preimage measurable_swap⟩) fun E₁ E₂ h ↦ by
      change (μ.prod μ) ((Prod.swap ⁻¹' E₁.1) ∆ (Prod.swap ⁻¹' E₂.1)) = 0
      rwa [← preimage_symmDiff, hswap_meas _ (E₁.2.symmDiff E₂.2)]
  have hswap_inv : Function.LeftInverse swapFn swapFn := Quotient.ind fun E ↦ Quotient.sound <| by
    change (μ.prod μ) ((Prod.swap ⁻¹' (Prod.swap ⁻¹' E.1)) ∆ E.1) = 0
    have hpre : Prod.swap ⁻¹' (Prod.swap ⁻¹' E.1) = E.1 := by ext ⟨x, y⟩; simp
    rw [hpre]; simp
  let swapIso : MeasureAlgebraIso (μ.prod μ) (μ.prod μ) :=
    { toOrderIso :=
        { toFun := swapFn, invFun := swapFn, left_inv := hswap_inv, right_inv := hswap_inv
          map_rel_iff' := by
            intro q₁ q₂
            induction q₁ using Quotient.ind with | _ E₁ =>
            induction q₂ using Quotient.ind with | _ E₂ =>
            change (μ.prod μ) ((Prod.swap ⁻¹' E₁.1) \ (Prod.swap ⁻¹' E₂.1)) = 0 ↔
              (μ.prod μ) (E₁.1 \ E₂.1) = 0
            rw [← preimage_sdiff, hswap_meas _ (E₁.2.diff E₂.2)] }
      measure_map := by
        intro q
        induction q using MeasureAlgebra.ind with | _ E hE =>
        change (MeasureAlgebra.mk (μ.prod μ) (Prod.swap ⁻¹' E)
          (hE.preimage measurable_swap)).measure = (MeasureAlgebra.mk (μ.prod μ) E hE).measure
        rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, hswap_meas E hE] }
  have hswap_prod : ∀ a b : MeasureAlgebra μ,
      swapIso (MeasureAlgebra.prodClass a b) = MeasureAlgebra.prodClass b a := fun a b ↦ by
    induction a using MeasureAlgebra.ind with | _ A₁ hA₁ =>
    induction b using MeasureAlgebra.ind with | _ B₁ hB₁ =>
    rw [MeasureAlgebra.prodClass_mk, MeasureAlgebra.prodClass_mk]
    change MeasureAlgebra.mk (μ.prod μ) (Prod.swap ⁻¹' (A₁ ×ˢ B₁)) _ =
      MeasureAlgebra.mk (μ.prod μ) (B₁ ×ˢ A₁) _
    congr 1; ext ⟨y, x⟩; simp [and_comm]
  let w : MeasureAlgebraIso μ (μ.prod μ) := v.trans swapIso
  have hw : ∀ i : Fin (k + 1), w (A i.1) = MeasureAlgebra.prodClass ⊤ (A i.1) := fun i ↦ by
    change swapIso (v (A i.1)) = MeasureAlgebra.prodClass ⊤ (A i.1)
    rw [hv i, hswap_prod]
  let U : MeasureAlgebraAut μ := isoSelfToAut (v₀.trans w.symm)
  refine ⟨conjMixingAction U (conjIsoMixingAction v₀.symm (T.prod S)),
    Set.mem_range_self U, ?_⟩
  rw [conjMixingAction_isoSelfToAut_conjIsoMixingAction, mem_pball, sLeashDist_def,
    sSup_wotDistPartial_eq_zero]
  · exact hε
  · refine fun g ↦ wotDistPartial_eq_zero_of_measure_eq A k _ _ fun i hi j hj ↦ ?_
    have hwi : w (A i) = MeasureAlgebra.prodClass ⊤ (A i) := hw ⟨i, Finset.mem_range.mp hi⟩
    have hwj : w (A j) = MeasureAlgebra.prodClass ⊤ (A j) := hw ⟨j, Finset.mem_range.mp hj⟩
    calc ((conjIsoMixingAction w.symm (T.prod S)).1 g (A i) ⊓ A j).measure
        = (w ((conjIsoMixingAction w.symm (T.prod S)).1 g (A i) ⊓ A j)).measure :=
            (w.measure_apply _).symm
      _ = (MeasureAlgebra.prodClass ⊤ (S.1 g (A i)) ⊓
            MeasureAlgebra.prodClass ⊤ (A j)).measure := by
            rw [w.map_inf, conjIsoMixingAction_apply, w.symm_symm,
              w.apply_symm_apply, hwi, hwj, MixingAction.prod_apply,
              MeasureAlgebraAut.prod_apply_prodClass, MeasureAlgebraAut.map_top]
      _ = (MeasureAlgebra.prodClass ⊤ (S.1 g (A i) ⊓ A j)).measure := by
            rw [← MeasureAlgebra.prodClass_inf, inf_top_eq]
      _ = (S.1 g (A i) ⊓ A j).measure := by
            rw [MeasureAlgebra.measure_prodClass, MeasureAlgebra.measure_top, measure_univ,
              one_mul]

/-- **Section 3, Lemma 3 (countable product)**: on an atomless standard Borel probability space
`(Ω, μ)`, for any countable nonempty family `T : ι → MixingAction G Γ μ`, there exists
`P : MixingAction G Γ μ` (a measure-algebra copy of `MixingAction.infinitePi T`) whose conjugation
orbit contains every factor `T i` in its closure in the leash topology. -/
theorem exists_mixingAction_infinitePi_dense_factors {ι : Type*} [Countable ι] [Nonempty ι]
    (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤)
    (T : ι → MixingAction G Γ μ) :
    ∃ P : MixingAction G Γ μ, ∀ i : ι,
      @Membership.mem (MixingAction G Γ μ) (Set (MixingAction G Γ μ)) _
        (@closure (MixingAction G Γ μ)
          (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
          (conjOrbit P)) (T i) := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  obtain ⟨v₀⟩ := exists_measureAlgebraIso_infinitePi (ι := ι) μ
  let P : MixingAction G Γ μ := conjIsoMixingAction v₀.symm (MixingAction.infinitePi T)
  refine ⟨P, fun i₀ ↦ ?_⟩
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_sLeashDist A K Γ hA hK_compact hK_gen (T i₀))]
  rintro ⟨⟨n, k⟩, ε⟩ hε
  obtain ⟨v, hv⟩ := exists_measureAlgebraIso_infinitePi_map_eq μ i₀ (fun r : Fin (k + 1) ↦ A r.1)
  let U : MeasureAlgebraAut μ := isoSelfToAut (v₀.trans v.symm)
  refine ⟨conjMixingAction U P, Set.mem_range_self U, ?_⟩
  dsimp [P]
  rw [conjMixingAction_isoSelfToAut_conjIsoMixingAction, mem_pball, sLeashDist_def,
    sSup_wotDistPartial_eq_zero]
  · exact hε
  · refine fun g ↦ wotDistPartial_eq_zero_of_measure_eq A k _ _ fun r hr s hs ↦ ?_
    have hvr : v (A r) = MeasureAlgebra.evalClass μ i₀ (A r) := hv ⟨r, Finset.mem_range.mp hr⟩
    have hvs : v (A s) = MeasureAlgebra.evalClass μ i₀ (A s) := hv ⟨s, Finset.mem_range.mp hs⟩
    calc ((conjIsoMixingAction v.symm (MixingAction.infinitePi T)).1 g (A r) ⊓ A s).measure
        = (v ((conjIsoMixingAction v.symm
            (MixingAction.infinitePi T)).1 g (A r) ⊓ A s)).measure :=
            (v.measure_apply _).symm
      _ = (MeasureAlgebra.evalClass μ i₀ ((T i₀).1 g (A r)) ⊓
            MeasureAlgebra.evalClass μ i₀ (A s)).measure := by
            rw [v.map_inf, conjIsoMixingAction_apply, v.symm_symm,
              v.apply_symm_apply, hvr, hvs, MixingAction.infinitePi_apply,
              MeasureAlgebraAut.infinitePi_apply_evalClass]
      _ = (MeasureAlgebra.evalClass μ i₀ ((T i₀).1 g (A r) ⊓ A s)).measure := by
            rw [← MeasureAlgebra.evalClass_inf]
      _ = ((T i₀).1 g (A r) ⊓ A s).measure := MeasureAlgebra.measure_evalClass (μ := μ) i₀ _

end LemmaThree

end ProductApproximation

/-! ### 2. The Weak Rokhlin Property of `ℳ_{G,Γ}` (Claim 6) -/

section WeakRokhlinMixingAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- **Section 3, Claim 6**: for any locally compact second-countable Hausdorff topological group
`G`, subset `Γ ⊆ G`, and atomless standard Borel probability space `(Ω, μ)`, the conjugation
action of `MeasureAlgebraAut μ` on `MixingAction G Γ μ` (`ℳ_{G,Γ}`) has the weak Rokhlin
property in the leash topology. -/
theorem hasWeakRokhlinProperty_mixingAction (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_int : ∃ i, (interior (K i)).Nonempty) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @HasWeakRokhlinProperty (MixingAction G Γ μ) (MeasureAlgebraAut μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (fun U T ↦ conjMixingAction U T) := by
  let _ : MetricSpace (MixingAction G Γ μ) := leashMetricSpace A K Γ hA hK_gen
  have _ : PolishSpace (MixingAction G Γ μ) :=
    polishSpace_leashMetricSpace A K Γ hA hK_compact hK_int hK_gen
  refine hasWeakRokhlinProperty_of_exists_dense_orbit
    (continuous_conjMixingAction_right A K Γ hA hK_compact hK_gen)
    (fun U₁ U₂ ↦ ⟨U₂⁻¹ * U₁, fun T ↦ by
      rw [← conjMixingAction_mul, mul_inv_cancel_left]⟩) ?_
  rcases isEmpty_or_nonempty (MixingAction G Γ μ) with hEmpty | hNonempty
  · exact Or.inl hEmpty
  · refine Or.inr ?_
    obtain ⟨Tseq, hTseq⟩ := TopologicalSpace.exists_dense_seq (MixingAction G Γ μ)
    obtain ⟨P, hP⟩ := exists_mixingAction_infinitePi_dense_factors (ι := ℕ) A K Γ hA hK_compact
      hK_gen Tseq
    refine ⟨P, ?_⟩
    have hcl : closure (Set.range Tseq) ⊆ closure (conjOrbit P) :=
      isClosed_closure.closure_subset_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hP i)
    exact fun T ↦ hcl (hTseq.closure_eq ▸ mem_univ T)

/-- **Section 3, Claim 6 (comeagerness)**: the set of `Γ`-mixing `G`-actions with a dense
conjugation orbit belongs to the residual filter of `(MixingAction G Γ μ, leashDist)`. -/
theorem mem_residual_dense_conjOrbit_mixingAction (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_int : ∃ i, (interior (K i)).Nonempty) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    let _ : TopologicalSpace (MixingAction G Γ μ) :=
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
    {T : MixingAction G Γ μ | Dense (conjOrbit T)} ∈ residual (MixingAction G Γ μ) := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  exact mem_residual_of_hasWeakRokhlinProperty
    (hasWeakRokhlinProperty_mixingAction A K Γ hA hK_compact hK_int hK_gen)

end WeakRokhlinMixingAction

/-! ### 3. Intended-Domain Bernoulli Witness and Introduction Remark 3 Group -/

section Witnesses

/-- The infinite-product fair Bernoulli measure on `ℤ → Bool`. -/
noncomputable abbrev bernoulliMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure

instance instNullSingletonClass_bernoulliMeasure :
    NullSingletonClass bernoulliMeasure where
  measure_singleton f := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (NNReal.coe_pos.mpr hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let S : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ (k : ℤ))
    have hsub : ({f} : Set (ℤ → Bool)) ⊆ (S : Set ℤ).pi (fun k ↦ {f k}) := by
      intro g hg; simp only [mem_singleton_iff] at hg; subst hg; exact fun _ _ ↦ mem_singleton _
    have hmeas : bernoulliMeasure ((S : Set ℤ).pi (fun k ↦ {f k})) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
      simp only [uniformBoolMeasure_singleton]
      rw [Finset.prod_const, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [hhalf, ENNReal.ofReal_pow (by norm_num)]
    calc bernoulliMeasure {f}
        ≤ bernoulliMeasure ((S : Set ℤ).pi (fun k ↦ {f k})) := measure_mono hsub
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := hmeas
      _ ≤ 0 + (ε : ℝ≥0∞) := by
            rw [zero_add, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hN.le

/-- The Bernoulli shift action of `Multiplicative ℤ` on `(ℤ → Bool, bernoulliMeasure)`, sending
`Multiplicative.ofAdd k` to the measure-algebra automorphism induced by `coordShift (· + k)`. -/
noncomputable def bernoulliShiftAction : MeasureAction (Multiplicative ℤ) bernoulliMeasure :=
  MeasureAction.ofContinuousHom
    { toFun := fun g ↦
        let k : ℤ := Multiplicative.toAdd g
        MeasureAlgebraAut.ofMeasurePreserving
          (coordShift (α := Bool) (· + k))
          (coordShift (α := Bool) (· + (-k)))
          (measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective k))
          (measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (-k)))
          (Eventually.of_forall fun f ↦ by ext x; simp [coordShift_apply])
          (Eventually.of_forall fun f ↦ by ext x; simp [coordShift_apply])
      map_one' := by
        ext a; induction a using MeasureAlgebra.ind with | _ A hA =>
        change MeasureAlgebra.mk bernoulliMeasure (coordShift (· + (0 : ℤ)) ⁻¹' A) _ =
          MeasureAlgebra.mk bernoulliMeasure A hA
        congr 1; ext f; simp only [mem_preimage]
        suffices h : coordShift (α := Bool) (· + (0 : ℤ)) f = f by rw [h]
        ext x; simp [coordShift_apply]
      map_mul' := fun g₁ g₂ ↦ by
        ext a; induction a using MeasureAlgebra.ind with | _ A hA =>
        let k₁ : ℤ := Multiplicative.toAdd g₁
        let k₂ : ℤ := Multiplicative.toAdd g₂
        change MeasureAlgebra.mk bernoulliMeasure (coordShift (· + (k₁ + k₂)) ⁻¹' A) _ =
          MeasureAlgebra.mk bernoulliMeasure
            (coordShift (· + k₂) ⁻¹' (coordShift (· + k₁) ⁻¹' A)) _
        congr 1; ext f; simp only [mem_preimage]
        suffices h : coordShift (α := Bool) (· + (k₁ + k₂)) f =
            coordShift (α := Bool) (· + k₁) (coordShift (α := Bool) (· + k₂) f) by rw [h]
        ext x; simp [coordShift_apply, add_assoc, add_comm k₁ k₂] }
    continuous_of_discreteTopology

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».bernoulliShiftAction`. -/
theorem bernoulliShiftAction_def (g : Multiplicative ℤ) :
    bernoulliShiftAction g =
      let k : ℤ := Multiplicative.toAdd g
      MeasureAlgebraAut.ofMeasurePreserving
        (coordShift (α := Bool) (· + k))
        (coordShift (α := Bool) (· + (-k)))
        (measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective k))
        (measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (-k)))
        (Eventually.of_forall fun f ↦ by ext x; simp [coordShift_apply])
        (Eventually.of_forall fun f ↦ by ext x; simp [coordShift_apply]) := rfl

@[simp, grind =]
theorem bernoulliShiftAction_apply (g : Multiplicative ℤ) (A : Set (ℤ → Bool))
    (hA : MeasurableSet A) :
    bernoulliShiftAction g (MeasureAlgebra.mk bernoulliMeasure A hA) =
      MeasureAlgebra.mk bernoulliMeasure
        (coordShift (α := Bool) (· + Multiplicative.toAdd g) ⁻¹' A)
        ((measurable_coordShift (· + Multiplicative.toAdd g)) hA) := rfl

private lemma int_nsmul_one_ne_zero (n : ℕ) (hn : n ≠ 0) : n • (1 : ℤ) ≠ 0 := by
  simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn

private lemma add_one_iterate_eq (m : ℕ) (x : ℤ) : ((· + (1 : ℤ))^[m]) x = x + (m : ℤ) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih]; push_cast; ring

/-- The Bernoulli shift `bernoulliShiftAction` is strongly mixing on `Multiplicative ℤ`. -/
theorem isStronglyMixingAction_bernoulliShiftAction :
    IsStronglyMixingAction bernoulliShiftAction := by
  rw [isStronglyMixingAction_iff_tendsto_cocompact]
  intro a b
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  have hsm : IsStronglyMixing (coordShift (α := Bool) (· + (1 : ℤ))) bernoulliMeasure :=
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure int_nsmul_one_ne_zero
  rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hsm.tendsto_measureReal_inter hA hB) ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hsm.tendsto_measureReal_inter hB hA) ε hε
  let M : ℕ := max N₁ N₂
  let S : Finset (Multiplicative ℤ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).image Multiplicative.ofAdd
  rw [Filter.eventually_cofinite]
  refine (S.finite_toSet).subset fun g hg ↦ ?_
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot
  push Not at hnot
  let k : ℤ := Multiplicative.toAdd g
  have hnot_Icc : ¬ (-(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)) := fun hIcc ↦
    hnot k (Finset.mem_Icc.mpr hIcc) rfl
  have hk_ne : k ≠ 0 := fun hk0 ↦ hnot_Icc ⟨by omega, by omega⟩
  have hiter_shift (z : ℤ) (hz : 0 ≤ z) (C : Set (ℤ → Bool)) :
      (coordShift (α := Bool) (· + (1 : ℤ)))^[z.toNat] ⁻¹' C =
      coordShift (α := Bool) (· + z) ⁻¹' C := by
    ext f; simp only [mem_preimage, coordShift_iterate]
    have hshift : ((· + (1 : ℤ))^[z.toNat]) = (· + z) :=
      funext fun x ↦ by rw [add_one_iterate_eq, Int.toNat_of_nonneg hz]
    rw [hshift]
  rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, ← measureReal_def,
    ← measureReal_def] at hg
  rcases lt_or_gt_of_ne hk_ne with hneg | hpos
  · have hmeas_eq : (bernoulliShiftAction g (MeasureAlgebra.mk bernoulliMeasure A hA) ⊓
        MeasureAlgebra.mk bernoulliMeasure B hB).measure.toReal =
        bernoulliMeasure.real ((coordShift (α := Bool) (· + (1 : ℤ)))^[(-k).toNat] ⁻¹' B ∩ A) := by
      rw [bernoulliShiftAction_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
        ← measureReal_def, hiter_shift (-k) (by omega) B]
      have hmp : MeasurePreserving (coordShift (α := Bool) (· + (-k)))
          bernoulliMeasure bernoulliMeasure :=
        measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (-k))
      rw [← hmp.measureReal_preimage
        (((measurable_coordShift (· + Multiplicative.toAdd g)) hA).inter hB).nullMeasurableSet]
      congr 1; ext f; simp only [mem_inter_iff, mem_preimage]
      have h1 : coordShift (α := Bool) (· + Multiplicative.toAdd g)
          (coordShift (α := Bool) (· + (-k)) f) = f := by
        ext x; simp [k, coordShift_apply]
      rw [h1, and_comm]
    have hdist := hN₂ (-k).toNat ((le_max_right N₁ N₂).trans (by omega : M ≤ (-k).toNat))
    rw [probReal_univ, mul_one] at hdist
    exact hg (by rw [hmeas_eq, mul_comm]; exact hdist)
  · have hmeas_eq : (bernoulliShiftAction g (MeasureAlgebra.mk bernoulliMeasure A hA) ⊓
        MeasureAlgebra.mk bernoulliMeasure B hB).measure.toReal =
        bernoulliMeasure.real ((coordShift (α := Bool) (· + (1 : ℤ)))^[k.toNat] ⁻¹' A ∩ B) := by
      rw [bernoulliShiftAction_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
        ← measureReal_def, hiter_shift k (by omega) A]
    have hdist := hN₁ k.toNat ((le_max_left N₁ N₂).trans (by omega : M ≤ k.toNat))
    rw [probReal_univ, mul_one] at hdist
    exact hg (hmeas_eq.symm ▸ hdist)

/-- The Bernoulli shift `bernoulliShiftAction` is `Γ`-mixing for every subset
`Γ ⊆ Multiplicative ℤ` (in particular `Γ = Set.univ` and the even subgroup
`Γ = Set.range (fun n : ℤ ↦ Multiplicative.ofAdd (2 * n))`). -/
theorem isGammaMixing_bernoulliShiftAction (Γ : Set (Multiplicative ℤ)) :
    IsGammaMixing Γ bernoulliShiftAction :=
  isStronglyMixingAction_bernoulliShiftAction.mono (Set.subset_univ Γ)

/-- **Intended-domain non-vacuity witness**: on the atomless standard Borel probability space
`(ℤ → Bool, bernoulliMeasure)`, for every subset `Γ ⊆ Multiplicative ℤ` (including `Γ = Set.univ`
and the even integers `Γ = Set.range (fun n : ℤ ↦ Multiplicative.ofAdd (2 * n))`),
`MixingAction (Multiplicative ℤ) Γ bernoulliMeasure` is nonempty, witnessed by
`bernoulliShiftAction` acting on an event `E` of measure `1 / 2` (`E ≠ ⊥` and `E ≠ ⊤`). -/
theorem exists_nontrivial_mixingAction_bernoulli (Γ : Set (Multiplicative ℤ)) :
    ∃ (_ : MixingAction (Multiplicative ℤ) Γ bernoulliMeasure)
      (E : MeasureAlgebra bernoulliMeasure),
      E ≠ ⊥ ∧ E ≠ ⊤ ∧ E.measure = (2 : ℝ≥0∞)⁻¹ := by
  let E : MeasureAlgebra bernoulliMeasure :=
    MeasureAlgebra.mk bernoulliMeasure (Function.eval (0 : ℤ) ⁻¹' {true})
      ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true))
  have hE_meas : E.measure = (2 : ℝ≥0∞)⁻¹ := by
    rw [MeasureAlgebra.measure_mk,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  exact ⟨⟨bernoulliShiftAction, isGammaMixing_bernoulliShiftAction Γ⟩, E,
    fun h ↦ by
      have h0 : E.measure = 0 := by rw [h, MeasureAlgebra.measure_bot]
      rw [hE_meas] at h0; norm_num at h0,
    fun h ↦ by
      have h1 : E.measure = 1 := by rw [h, MeasureAlgebra.measure_top, measure_univ]
      rw [hE_meas] at h1; norm_num at h1,
    hE_meas⟩

/-- **Counterexample to the unscaled lower bound in Section 2, Theorem 4 (`line 800`)**: on the
atomless standard Borel probability space `(ℤ → Bool, bernoulliMeasure)` with discrete group
`G = Multiplicative ℤ`, `Γ = Set.univ`, a compact generating cover `K` with `K 0 = {1, ofAdd 1}`,
and a dense sequence `A` in `MeasureAlgebra bernoulliMeasure`, there exist two `Γ`-mixing actions
`T` (speed-1 Bernoulli shift) and `S` (speed-2 Bernoulli shift) such that
`sLeashDist A K Set.univ 0 0 T S < wLeashDistPartial₂ A K Set.univ 0 0 T S`, refuting
`w_{G,Γ}^{(0,0)}(T, S) ≤ s^{(0,0)}(T, S)` while confirming
`wLeashDistPartial₂_le_two_mul_sLeashDist`. -/
theorem exists_sLeashDist_lt_wLeashDistPartial₂ :
    ∃ (A : ℕ → MeasureAlgebra bernoulliMeasure) (K : ℕ → Set (Multiplicative ℤ))
      (T S : MixingAction (Multiplicative ℤ) Set.univ bernoulliMeasure),
      DenseRange A ∧ (∀ i, IsCompact (K i)) ∧ Subgroup.closure (⋃ i, K i) = ⊤ ∧
      sLeashDist A K Set.univ 0 0 T S < wLeashDistPartial₂ A K Set.univ 0 0 T S := by
  let E₀ : Set (ℤ → Bool) := (({0, 1} : Finset ℤ) : Set ℤ).pi (fun _ ↦ {true})
  have hE₀ : MeasurableSet E₀ :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton true
  let E : MeasureAlgebra bernoulliMeasure := MeasureAlgebra.mk bernoulliMeasure E₀ hE₀
  obtain ⟨A₀, hA₀⟩ := TopologicalSpace.exists_dense_seq (MeasureAlgebra bernoulliMeasure)
  let A : ℕ → MeasureAlgebra bernoulliMeasure := fun n ↦ Nat.casesOn n E A₀
  have hA : DenseRange A := by
    rw [denseRange_iff_closure_range]
    have hsub : Set.range A₀ ⊆ Set.range A := by
      rintro x ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
    exact Set.univ_subset_iff.mp (hA₀.closure_eq ▸ closure_mono hsub)
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let K : ℕ → Set (Multiplicative ℤ) := fun _ ↦ ({1, g₁} : Set (Multiplicative ℤ))
  have hK_compact : ∀ i, IsCompact (K i) := fun _ ↦ Set.Finite.isCompact (by simp [K])
  have hK_gen : Subgroup.closure (⋃ i, K i) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have hg₁_mem : g₁ ∈ Subgroup.closure (⋃ i, K i) :=
      Subgroup.subset_closure (mem_iUnion.mpr ⟨0, by simp [K]⟩)
    let k : ℤ := Multiplicative.toAdd g
    have hg_pow : g = g₁ ^ k := by
      dsimp [g₁]; rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; rfl
    rw [hg_pow]; exact zpow_mem hg₁_mem k
  let dbl : Multiplicative ℤ →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (2 * Multiplicative.toAdd g)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (2 * (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
          Multiplicative.ofAdd (2 * Multiplicative.toAdd a) *
          Multiplicative.ofAdd (2 * Multiplicative.toAdd b)
        rw [← ofAdd_add, mul_add] }
  let S_act : MeasureAction (Multiplicative ℤ) bernoulliMeasure :=
    MeasureAction.ofContinuousHom (bernoulliShiftAction.toMonoidHom.comp dbl)
      continuous_of_discreteTopology
  have hS_mix : IsGammaMixing Set.univ S_act := by
    intro a b
    rw [Filter.principal_univ, inf_top_eq]
    have hsm := (isStronglyMixingAction_iff_tendsto_cocompact.mp
      isStronglyMixingAction_bernoulliShiftAction) a b
    have hproper : Tendsto dbl (cocompact (Multiplicative ℤ)) (cocompact (Multiplicative ℤ)) := by
      simpa only [cocompact_eq_cofinite] using
        Function.Injective.tendsto_cofinite (f := dbl) fun x y hxy ↦
          Multiplicative.toAdd.injective <| by
            have h2 : 2 * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y :=
              congrArg Multiplicative.toAdd hxy
            omega
    exact hsm.comp hproper
  let T : MixingAction (Multiplicative ℤ) Set.univ bernoulliMeasure :=
    ⟨bernoulliShiftAction, isGammaMixing_bernoulliShiftAction Set.univ⟩
  let S : MixingAction (Multiplicative ℤ) Set.univ bernoulliMeasure := ⟨S_act, hS_mix⟩
  have hcyl_meas (F : Finset ℤ) :
      bernoulliMeasure ((F : Set ℤ).pi (fun _ ↦ {true})) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ F.card) := by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
    simp only [uniformBoolMeasure_singleton, Finset.prod_const]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hhalf, ENNReal.ofReal_pow (by norm_num)]
  have hT_g₁ : (T.1 g₁ E ⊓ E).measure.toReal = 1 / 8 := by
    change (bernoulliShiftAction g₁ (MeasureAlgebra.mk bernoulliMeasure E₀ hE₀) ⊓
      MeasureAlgebra.mk bernoulliMeasure E₀ hE₀).measure.toReal = 1 / 8
    rw [bernoulliShiftAction_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
    have hset : coordShift (α := Bool) (· + Multiplicative.toAdd g₁) ⁻¹' E₀ ∩ E₀ =
        (({0, 1, 2} : Finset ℤ) : Set ℤ).pi (fun _ ↦ {true}) := by
      ext f
      simp only [E₀, g₁, mem_inter_iff, mem_preimage, toAdd_ofAdd, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_pi, mem_insert_iff, mem_singleton_iff,
        forall_eq_or_imp, forall_eq, coordShift_apply]
      tauto
    have hcard : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
    rw [hset, hcyl_meas, hcard, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hS_g₁ : (S.1 g₁ E ⊓ E).measure.toReal = 1 / 16 := by
    change (bernoulliShiftAction (dbl g₁) (MeasureAlgebra.mk bernoulliMeasure E₀ hE₀) ⊓
      MeasureAlgebra.mk bernoulliMeasure E₀ hE₀).measure.toReal = 1 / 16
    rw [bernoulliShiftAction_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
    have hset : coordShift (α := Bool) (· + Multiplicative.toAdd (dbl g₁)) ⁻¹' E₀ ∩ E₀ =
        (({0, 1, 2, 3} : Finset ℤ) : Set ℤ).pi (fun _ ↦ {true}) := by
      ext f
      simp only [E₀, dbl, g₁, MonoidHom.coe_mk, OneHom.coe_mk, mem_inter_iff, mem_preimage,
        toAdd_ofAdd, Finset.coe_insert, Finset.coe_singleton, Set.mem_pi, mem_insert_iff,
        mem_singleton_iff, forall_eq_or_imp, forall_eq, coordShift_apply]
      norm_num
      tauto
    have hcard : ({0, 1, 2, 3} : Finset ℤ).card = 4 := by decide
    rw [hset, hcyl_meas, hcard, ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hwot_g₁ : wotDistPartial A 0 (T.1 g₁) (S.1 g₁) = 1 / 64 := by
    rw [wotDistPartial_def]
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, A]
    change (1 / 2 : ℝ) * (1 / 2) *
      |(T.1 g₁ E ⊓ E).measure.toReal - (S.1 g₁ E ⊓ E).measure.toReal| = 1 / 64
    rw [hT_g₁, hS_g₁]
    norm_num
  have hsupK : (1 / 64 : ℝ) ≤ sSup ((fun g ↦ wotDistPartial A 0 (T.1 g) (S.1 g)) '' K 0) :=
    hwot_g₁ ▸ le_sSup_image_of_mem (fun h ↦ (wotDistPartial_le_wotDist A 0 (T.1 h) (S.1 h)).trans
      (wotDist_le_one A (T.1 h) (S.1 h))) (by simp [K])
  have hs_eq : sLeashDist A K Set.univ 0 0 T S =
      sSup ((fun g ↦ wotDistPartial A 0 (T.1 g) (S.1 g)) '' Set.univ) := by
    rw [sLeashDist_def, Set.univ_union]
  refine ⟨A, K, T, S, hA, hK_compact, hK_gen, ?_⟩
  rw [wLeashDistPartial₂_def, groupWotDistPartial₂_def, hs_eq]
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
  linarith

/-- Cyclic coordinate shift automorphism on `Multiplicative (ZMod n → ℤ)` sending
`v i ↦ v (i + 1)`. -/
def remarkThreeCyclicAut (n : ℕ) :
    MulAut (Multiplicative (ZMod n → ℤ)) where
  toFun x := Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i + 1))
  invFun x := Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i - 1))
  left_inv x := by
    change Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i - 1 + 1)) = x; simp
  right_inv x := by
    change Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i + 1 - 1)) = x; simp
  map_mul' x y := by
    change Multiplicative.ofAdd (fun i : ZMod n ↦
      Multiplicative.toAdd x (i + 1) + Multiplicative.toAdd y (i + 1)) =
      Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i + 1)) *
      Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd y (i + 1))
    rw [← ofAdd_add]; rfl

private lemma remarkThreeCyclicAut_pow_apply (n : ℕ) (k : ℕ)
    (x : Multiplicative (ZMod n → ℤ)) :
    ((remarkThreeCyclicAut n) ^ k) x =
      Multiplicative.ofAdd (fun i : ZMod n ↦ Multiplicative.toAdd x (i + (k : ZMod n))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change Multiplicative.ofAdd
      (fun i : ZMod n ↦ Multiplicative.toAdd x (i + 1 + (k : ZMod n))) = _
    congr 1; ext i; push_cast; rw [add_assoc, add_comm (1 : ZMod n)]

private lemma remarkThreeCyclicAut_pow_n (n : ℕ) :
    (remarkThreeCyclicAut n) ^ n = 1 := by
  ext x; rw [remarkThreeCyclicAut_pow_apply, ZMod.natCast_self]; simp

private lemma remarkThreeCyclicAut_pow_mod (n : ℕ) (m : ℕ) :
    (remarkThreeCyclicAut n) ^ (m % n) = (remarkThreeCyclicAut n) ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, remarkThreeCyclicAut_pow_n, one_pow,
    mul_one]

/-- Action homomorphism `Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod n → ℤ))` used in
Introduction Remark 3. -/
def remarkThreeHom (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod n → ℤ)) where
  toFun y := (remarkThreeCyclicAut n) ^ (ZMod.val (Multiplicative.toAdd y))
  map_one' := by
    have h0 : ZMod.val (Multiplicative.toAdd (1 : Multiplicative (ZMod n))) = 0 := ZMod.val_zero
    rw [h0, pow_zero]
  map_mul' y₁ y₂ := by
    change (remarkThreeCyclicAut n) ^
      (ZMod.val (Multiplicative.toAdd y₁ + Multiplicative.toAdd y₂)) =
      (remarkThreeCyclicAut n) ^ (ZMod.val (Multiplicative.toAdd y₁)) *
      (remarkThreeCyclicAut n) ^ (ZMod.val (Multiplicative.toAdd y₂))
    rw [ZMod.val_add, remarkThreeCyclicAut_pow_mod, pow_add]

private lemma remarkThreeHom_ofAdd_natCast (n : ℕ) [NeZero n] (k : ℕ) :
    remarkThreeHom n (Multiplicative.ofAdd (k : ZMod n)) = (remarkThreeCyclicAut n) ^ k := by
  change (remarkThreeCyclicAut n) ^ (ZMod.val (k : ZMod n)) = (remarkThreeCyclicAut n) ^ k
  rw [ZMod.val_natCast, remarkThreeCyclicAut_pow_mod]

/-- **Introduction, Remark 3**: the noncommutative semidirect product group
`ℋ_n = (ZMod n → ℤ) ⋊ ZMod n` with cyclic shift action of `ZMod n` on `ZMod n → ℤ`. -/
abbrev RemarkThreeGroup (n : ℕ) [NeZero n] : Type :=
  Multiplicative (ZMod n → ℤ) ⋊[remarkThreeHom n] Multiplicative (ZMod n)

/-- First generator `g₀` of `RemarkThreeGroup n` (the cyclic generator of order `n`). -/
def remarkThreeGen₀ (n : ℕ) [NeZero n] : RemarkThreeGroup n :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod n))

/-- Second generator `g₁` of `RemarkThreeGroup n` (the `0`-th standard basis vector of `ℤ^n`). -/
def remarkThreeGen₁ (n : ℕ) [NeZero n] : RemarkThreeGroup n :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)))

/-- The infinite cyclic subgroup `Γ = ⟨(g₀ * g₁)^n⟩` of `RemarkThreeGroup n` from Remark 3. -/
def remarkThreeGamma (n : ℕ) [NeZero n] : Subgroup (RemarkThreeGroup n) :=
  Subgroup.zpowers ((remarkThreeGen₀ n * remarkThreeGen₁ n) ^ n)

/-- Relation `g₀ ^ n = 1` in `RemarkThreeGroup n` (**Introduction, Remark 3**). -/
theorem remarkThreeGen₀_pow (n : ℕ) [NeZero n] :
    (remarkThreeGen₀ n) ^ n = 1 := by
  dsimp [remarkThreeGen₀]
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]

private lemma remarkThreeGen₀_inv_pow_mul_gen₁_mul_pow (n : ℕ) [NeZero n] (k : ℕ) :
    (remarkThreeGen₀ n)⁻¹ ^ k * remarkThreeGen₁ n * (remarkThreeGen₀ n) ^ k =
      SemidirectProduct.inl
        (((remarkThreeHom n) (Multiplicative.ofAdd (k : ZMod n)))⁻¹
          (Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)))) := by
  have hk : (k : ZMod n) = k • (1 : ZMod n) := by rw [nsmul_eq_mul, mul_one]
  have hpow : (remarkThreeGen₀ n) ^ k =
      SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod n)) := by
    dsimp [remarkThreeGen₀]; rw [← map_pow, hk, ofAdd_nsmul]
  dsimp [remarkThreeGen₁]
  rw [inv_pow, hpow, ← map_inv, ← SemidirectProduct.inl_aut_inv, MulAut.inv_def]

/-- Pairwise commutativity of the conjugates `g₀⁻¹ ^ j * g₁ * g₀ ^ j` and
`g₀⁻¹ ^ k * g₁ * g₀ ^ k` for all `j, k : ℕ` (**Introduction, Remark 3**). -/
theorem remarkThreeGen₁_conj_comm (n : ℕ) [NeZero n] (j k : ℕ) :
    Commute ((remarkThreeGen₀ n)⁻¹ ^ j * remarkThreeGen₁ n * (remarkThreeGen₀ n) ^ j)
      ((remarkThreeGen₀ n)⁻¹ ^ k * remarkThreeGen₁ n * (remarkThreeGen₀ n) ^ k) := by
  rw [remarkThreeGen₀_inv_pow_mul_gen₁_mul_pow, remarkThreeGen₀_inv_pow_mul_gen₁_mul_pow]
  dsimp [Commute, SemiconjBy]; rw [← map_mul, ← map_mul, mul_comm]

/-- The elements `g₀` and `g₁` generate `RemarkThreeGroup n` (**Introduction, Remark 3**). -/
theorem subgroup_closure_remarkThreeGens (n : ℕ) [NeZero n] :
    Subgroup.closure ({remarkThreeGen₀ n, remarkThreeGen₁ n} : Set (RemarkThreeGroup n)) = ⊤ := by
  let H := Subgroup.closure ({remarkThreeGen₀ n, remarkThreeGen₁ n} : Set (RemarkThreeGroup n))
  have hg₀ : remarkThreeGen₀ n ∈ H := Subgroup.subset_closure (by simp)
  have hg₁ : remarkThreeGen₁ n ∈ H := Subgroup.subset_closure (by simp)
  have hinr_all : ∀ y : Multiplicative (ZMod n), SemidirectProduct.inr y ∈ H := by
    intro y
    let m : ℕ := ZMod.val (Multiplicative.toAdd y)
    have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ m := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    rw [hy, map_pow]; exact pow_mem hg₀ m
  have hinl_single : ∀ i : ZMod n,
      SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ∈ H := by
    intro i
    let k : ℕ := ZMod.val (-i)
    have hk_eq : (k : ZMod n) = -i := ZMod.natCast_zmod_val (-i)
    have hk_cast : (k : ZMod n) = k • (1 : ZMod n) := by rw [nsmul_eq_mul, mul_one]
    have hpow : SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod n)) =
        (remarkThreeGen₀ n) ^ k := by
      dsimp [remarkThreeGen₀]; rw [hk_cast, ofAdd_nsmul, map_pow]
    have hconj :
        SemidirectProduct.inl
          (((remarkThreeHom n) (Multiplicative.ofAdd (k : ZMod n)))
            (Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)))) ∈ H := by
      rw [SemidirectProduct.inl_aut, map_inv, hpow]
      exact mul_mem (mul_mem (pow_mem hg₀ k) hg₁) (inv_mem (pow_mem hg₀ k))
    rw [remarkThreeHom_ofAdd_natCast, remarkThreeCyclicAut_pow_apply] at hconj
    have hvec : (fun j : ZMod n ↦
        (Pi.single (0 : ZMod n) (1 : ℤ) : ZMod n → ℤ) (j + (k : ZMod n))) =
        (Pi.single i (1 : ℤ) : ZMod n → ℤ) := by
      ext j; simp only [Pi.single_apply, hk_eq]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j + -i ≠ 0 := fun h ↦ hji (add_neg_eq_zero.mp h)
        simp [hji, hne]
    change SemidirectProduct.inl (Multiplicative.ofAdd (fun j : ZMod n ↦
      (Pi.single (0 : ZMod n) (1 : ℤ) : ZMod n → ℤ) (j + (k : ZMod n)))) ∈ H at hconj
    rwa [hvec] at hconj
  have hinl_all : ∀ x : Multiplicative (ZMod n → ℤ), SemidirectProduct.inl x ∈ H := by
    intro x
    let v : ZMod n → ℤ := Multiplicative.toAdd x
    have hx_sum : x = ∏ i : ZMod n, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (v i) := by
      simp_rw [← ofAdd_zsmul, ← ofAdd_sum]
      have hv : ∑ i : ZMod n, v i • (Pi.single i (1 : ℤ) : ZMod n → ℤ) = v := by
        ext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
      rw [hv]; rfl
    have hprod_mem : ∀ s : Finset (ZMod n),
        SemidirectProduct.inl
          (∏ i ∈ s, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (v i)) ∈ H := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [H.one_mem]
      | insert i s his ih =>
        rw [Finset.prod_insert his, map_mul, map_zpow]
        exact mul_mem (zpow_mem (hinl_single i) (v i)) ih
    rw [hx_sum]; exact hprod_mem Finset.univ
  refine eq_top_iff.mpr fun h _ ↦ ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right h]
  exact mul_mem (hinl_all h.left) (hinr_all h.right)

/-- For `n ≥ 2`, `RemarkThreeGroup n` is noncommutative (`g₀ * g₁ ≠ g₁ * g₀`)
(**Introduction, Remark 3**). -/
theorem remarkThreeGen₀_mul_gen₁_ne_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    remarkThreeGen₀ n * remarkThreeGen₁ n ≠ remarkThreeGen₁ n * remarkThreeGen₀ n := by
  intro hcomm
  have hconj : remarkThreeGen₀ n * remarkThreeGen₁ n * (remarkThreeGen₀ n)⁻¹ =
      remarkThreeGen₁ n := by rw [hcomm, mul_inv_cancel_right]
  have hhom_one : (remarkThreeHom n) (Multiplicative.ofAdd (1 : ZMod n)) =
      remarkThreeCyclicAut n := by
    have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
    rw [h1, remarkThreeHom_ofAdd_natCast, pow_one]
  have hlhs : remarkThreeGen₀ n * remarkThreeGen₁ n * (remarkThreeGen₀ n)⁻¹ =
      SemidirectProduct.inl
        (remarkThreeCyclicAut n (Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)))) := by
    dsimp [remarkThreeGen₀, remarkThreeGen₁]
    rw [← map_inv, ← SemidirectProduct.inl_aut, hhom_one]
  rw [hlhs] at hconj
  have hinj := SemidirectProduct.inl_injective (φ := remarkThreeHom n) hconj
  have hval := congrArg
    (fun x : Multiplicative (ZMod n → ℤ) ↦ Multiplicative.toAdd x (-1 : ZMod n)) hinj
  change (Pi.single (0 : ZMod n) (1 : ℤ) : ZMod n → ℤ) ((-1 : ZMod n) + 1) =
    (Pi.single (0 : ZMod n) (1 : ℤ) : ZMod n → ℤ) (-1) at hval
  simp only [neg_add_cancel, Pi.single_eq_same] at hval
  have hneg_ne : (-1 : ZMod n) ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod n) = 0 := neg_eq_zero.mp h0
    have hval1 : ZMod.val ((1 : ℕ) : ZMod n) = 1 % n := ZMod.val_natCast n 1
    rw [Nat.cast_one, h1, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval1; omega
  rw [Pi.single_eq_of_ne hneg_ne] at hval; norm_num at hval

/-- For every `n ≥ 1`, the space `MixingAction (RemarkThreeGroup n) (remarkThreeGamma n) μ` on an
atomless standard Borel probability space `(Ω, μ)` has the weak Rokhlin property in the leash
topology (**Introduction, Remark 3** and **Section 3, Claim 6**). -/
theorem hasWeakRokhlinProperty_remarkThreeGroup (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : ℕ → MeasureAlgebra μ) (hA : DenseRange A) :
    let _ : TopologicalSpace (RemarkThreeGroup n) := ⊥
    ∃ K : ℕ → Set (RemarkThreeGroup n),
      ∃ (_ : ∀ i, IsCompact (K i))
        (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤),
      @HasWeakRokhlinProperty
        (MixingAction (RemarkThreeGroup n) (remarkThreeGamma n : Set (RemarkThreeGroup n)) μ)
        (MeasureAlgebraAut μ)
        (leashMetricSpace A K (remarkThreeGamma n : Set (RemarkThreeGroup n)) hA hK_gen
          ).toUniformSpace.toTopologicalSpace
        (fun U T ↦ conjMixingAction U T) := by
  let _ : TopologicalSpace (RemarkThreeGroup n) := ⊥
  have _ : DiscreteTopology (RemarkThreeGroup n) := ⟨rfl⟩
  have _ : Countable (Multiplicative (ZMod n → ℤ)) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  have _ : Countable (Multiplicative (ZMod n)) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  have _ : Countable (RemarkThreeGroup n) :=
    Function.Injective.countable (f := fun x : RemarkThreeGroup n ↦ (x.left, x.right))
      fun a b h ↦ by cases a; cases b; cases h; rfl
  obtain ⟨g, hK_compact, hK_int, _, hK_gen⟩ :=
    exists_compact_singleton_generating_family (RemarkThreeGroup n)
  exact ⟨fun i ↦ {g i}, hK_compact, hK_gen,
    hasWeakRokhlinProperty_mixingAction A (fun i ↦ {g i})
      (remarkThreeGamma n : Set (RemarkThreeGroup n)) hA hK_compact ⟨0, hK_int 0⟩ hK_gen⟩

end Witnesses

end Papers.arxiv_2412_12352
