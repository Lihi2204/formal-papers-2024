module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Feller
public import Papers.arxiv_2406_16800.HalfLineResolvent
public import Papers.arxiv_2406_16800.LinearSystem

import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Feller Generators and Resolvents for Snapping-Out and Walsh's Sticky Processes

Formalization of Section 1.1–1.2 and Section 2 (Propositions `\label{tgt:prop1}` and
`\label{tgt:prop2}`) of Bobrowski–Ratajczyk (`arXiv:2406.16800`):

1. **Snapping-out generator $A^{\mathrm{s\text{-}o}}_p$** on both $\mathfrak{F}_k = C([0,\infty])^k$
   (`snappingOutGenerator`) and $C(S_k)$ (`snappingOutGeneratorOnRay`), with boundary condition
   `\eqref{intro:1}` for arbitrary parameters $a_i \ge 0$, $b_i > 0$, $c_i \ge 0$ ($k \ge 2$).
2. **Proposition 2.2 (`\label{tgt:prop1}`)**: $A^{\mathrm{s\text{-}o}}_p$ is a Feller generator
   generating a unique conservative positive contraction semigroup (`snappingOutSemigroup`,
   `snappingOutFkSemigroup`), with explicit resolvent formula `\eqref{tgt:6}`–`\eqref{tgt:8}`
   (`snappingOutResolventFun`, `resolvent_snappingOutGenerator_eq`).
3. **Walsh's sticky generator $A^{\mathrm{sp}}_q$** on both $\mathfrak{F}_k^0$ (`walshGenerator`)
   and $C(K_{1,k})$ (`walshGeneratorOnStarGraph`) for $\beta \ge 0$, $\alpha_i \ge 0$,
   $\beta + \sum_i \alpha_i = 1$ ($k \ge 2$).
4. **Proposition 2.3 (`\label{tgt:prop2}`)**: $A^{\mathrm{sp}}_q$ is a Feller generator generating
   a unique conservative positive contraction semigroup (`walshSemigroup`, `walshF0Semigroup`),
   with explicit resolvent formula `\eqref{sec1:3}`–`\eqref{sec1:4}` (`walshResolventFun`,
   `resolvent_walshGenerator_eq`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `conjLinearPMap`, `snappingOutDomain`, `snappingOutGenerator`, `snappingOutGeneratorOnRay`,
  `dense_snappingOutGenerator_domain`, `snappingOutGeneratorOnRay_satisfiesPositiveMaxPrinciple`,
  `snappingOutResolventFun`, `snappingOutGeneratorOnRay_isFellerGenerator`,
  `snappingOutSemigroup`, `snappingOutSemigroup_isPositive`,
  `snappingOutSemigroup_isConservative`, `snappingOutSemigroup_generator_eq`,
  `snappingOutFkSemigroup`, `snappingOutFkSemigroup_generator_eq`,
  `resolvent_snappingOutGenerator_eq`.
* `walshDomain`, `walshGenerator`, `walshGeneratorOnStarGraph`,
  `dense_walshGenerator_domain`, `walshGeneratorOnStarGraph_satisfiesPositiveMaxPrinciple`,
  `walshResolventCenterVal`, `walshResolventFun`, `walshGeneratorOnStarGraph_isFellerGenerator`,
  `walshSemigroup`, `walshSemigroup_isPositive`, `walshSemigroup_isConservative`,
  `walshSemigroup_generator_eq`, `walshF0Semigroup`, `walshF0Semigroup_generator_eq`,
  `resolvent_walshGenerator_eq`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Section 1.1 & eq. `\eqref{intro:1}`: `snappingOutDomain`, `snappingOutGenerator`,
  `snappingOutGeneratorOnRay`.
* Section 1.2: `walshDomain`, `walshGenerator`, `walshGeneratorOnStarGraph`.
* Proposition `\label{tgt:prop1}` & eqs `\eqref{tgt:6}`–`\eqref{tgt:8}`:
  `snappingOutGeneratorOnRay_isFellerGenerator`, `snappingOutSemigroup`,
  `snappingOutFkSemigroup`, `resolvent_snappingOutGenerator_eq`.
* Proposition `\label{tgt:prop2}` & eqs `\eqref{sec1:3}`–`\eqref{sec1:4}`:
  `walshGeneratorOnStarGraph_isFellerGenerator`, `walshSemigroup`, `walshF0Semigroup`,
  `resolvent_walshGenerator_eq`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2406_16800
open Filter Finset Semigroups Set TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2406_16800

/-! ### 0. Conjugation of partial linear maps and semigroups by linear isometries -/

section Conjugation

/-- Transport a partial linear map `A` on `Y` back along a linear isometric equivalence
`e : X ≃ₗᵢ[ℝ] Y`. -/
def conjLinearPMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (A : Y →ₗ.[ℝ] Y) :
    X →ₗ.[ℝ] X where
  domain :=
    { carrier := {x : X | e x ∈ A.domain}
      zero_mem' := by change e 0 ∈ A.domain; rw [map_zero]; exact A.domain.zero_mem
      add_mem' := fun {x y} hx hy ↦ by
        change e (x + y) ∈ A.domain; rw [map_add]; exact A.domain.add_mem hx hy
      smul_mem' := fun r {x} hx ↦ by
        change e (r • x) ∈ A.domain; rw [map_smul]; exact A.domain.smul_mem r hx }
  toFun :=
    { toFun := fun x ↦ e.symm (A ⟨e x.1, x.2⟩)
      map_add' := fun x y ↦ by
        have h : (⟨e (x + y).1, (x + y).2⟩ : A.domain) = ⟨e x.1, x.2⟩ + ⟨e y.1, y.2⟩ :=
          Subtype.ext (map_add e x.1 y.1)
        rw [h, LinearPMap.map_add, map_add]
      map_smul' := fun r x ↦ by
        have h : (⟨e (r • x).1, (r • x).2⟩ : A.domain) = r • ⟨e x.1, x.2⟩ :=
          Subtype.ext (map_smul e r x.1)
        rw [h, LinearPMap.map_smul, map_smul, RingHom.id_apply] }

private lemma similarIsometry_generator_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (A : Y →ₗ.[ℝ] Y)
    (hgen : S.toStronglyContinuousSemigroup.generator = conjLinearPMap e A) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.generator = A := by
  have hsim_gen : (S.similarIsometry e).toStronglyContinuousSemigroup.generator =
      (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv).generator :=
    congrArg StronglyContinuousSemigroup.generator
      (ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup S e)
  rw [hsim_gen]
  have hdom :
      (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv).generator.domain =
        A.domain := by
    ext y
    rw [StronglyContinuousSemigroup.generator_domain,
      S.toStronglyContinuousSemigroup.mem_similar_domain_iff e.toContinuousLinearEquiv y,
      ← S.toStronglyContinuousSemigroup.generator_domain, hgen]
    change e (e.symm y) ∈ A.domain ↔ y ∈ A.domain
    rw [e.apply_symm_apply]
  refine LinearPMap.ext hdom fun y hy hyA ↦ ?_
  have hy_dom : y ∈ (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv).domain := by
    simpa only [StronglyContinuousSemigroup.generator_domain] using hy
  have hsim := S.toStronglyContinuousSemigroup.similar_generator_apply e.toContinuousLinearEquiv
    hy_dom
  have hmemS : e.symm y ∈ S.toStronglyContinuousSemigroup.generator.domain := by
    rw [S.toStronglyContinuousSemigroup.generator_domain]
    exact (S.toStronglyContinuousSemigroup.mem_similar_domain_iff
      e.toContinuousLinearEquiv y).mp hy_dom
  have hmemC : e.symm y ∈ (conjLinearPMap e A).domain := by rwa [← hgen]
  have hval := LinearPMap.congr_fun hgen hmemS hmemC
  have hsub : (⟨e (e.symm y), hmemC⟩ : A.domain) = ⟨y, hyA⟩ := Subtype.ext (e.apply_symm_apply y)
  calc (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv).generator ⟨y, hy⟩
      = e.toContinuousLinearEquiv (S.toStronglyContinuousSemigroup.generator
          ⟨e.toContinuousLinearEquiv.symm y, by
            rw [S.toStronglyContinuousSemigroup.generator_domain]
            exact (S.toStronglyContinuousSemigroup.mem_similar_domain_iff
              e.toContinuousLinearEquiv y).mp hy_dom⟩) := hsim
    _ = e (S.toStronglyContinuousSemigroup.generator ⟨e.symm y, hmemS⟩) := rfl
    _ = e (conjLinearPMap e A ⟨e.symm y, hmemC⟩) := congrArg e hval
    _ = A ⟨y, hyA⟩ := by
        change e (e.symm (A ⟨e (e.symm y), hmemC⟩)) = A ⟨y, hyA⟩
        rw [e.apply_symm_apply, hsub]

private lemma resolvent_eq_of_smul_sub_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : ContractionSemigroup X) {A : X →ₗ.[ℝ] X}
    (hgen : S.toStronglyContinuousSemigroup.generator = A) {lam : ℝ} (hlam : 0 < lam)
    {g : X} {f : A.domain} (hf : lam • (f : X) - A f = g) :
    LinearPMap.resolvent A lam g = f := by
  have hres : lam ∈ LinearPMap.resolventSet A := by
    rw [← hgen]
    exact S.toStronglyContinuousSemigroup.mem_resolventSet_generator S.hasGrowthBound hlam
  rw [← hf, LinearPMap.resolvent_smul_sub_apply hres f]

end Conjugation

/-! ### 1. Snapping-out generator $A^{\mathrm{s\text{-}o}}_p$ and Proposition 2.2 -/

section SnappingOut

/-- Domain $D(A^{\mathrm{s\text{-}o}}_p) \subseteq \mathfrak{F}_k$: tuples of $C^2([0,\infty])$
functions satisfying the transmission condition `\eqref{intro:1}` at `0`. -/
def snappingOutDomain (k : ℕ) (a b c : Fin k → ℝ) : Submodule ℝ (FkSpace k) where
  carrier := {f : FkSpace k |
    (∀ i : Fin k, IsHalfLineC2 (f i)) ∧
      ∀ i : Fin k, a i * halfLineSecondDeriv (f i) 0 - b i * halfLineDeriv (f i) 0 =
        c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, f j 0) - f i 0)}
  zero_mem' := ⟨fun _ ↦ isHalfLineC2_zero, fun i ↦ by
    have h1 : halfLineDeriv (0 : C(ℝ≥0∞, ℝ)) 0 = 0 := halfLineDeriv_const 0 0 le_rfl
    have h2 : halfLineSecondDeriv (0 : C(ℝ≥0∞, ℝ)) 0 = 0 := halfLineSecondDeriv_const 0 0 le_rfl
    simp [h1, h2]⟩
  add_mem' := fun {f g} hf hg ↦ ⟨fun i ↦ isHalfLineC2_add (hf.1 i) (hg.1 i), fun i ↦ by
    rw [Pi.add_apply, halfLineSecondDeriv_add (hf.1 i) (hg.1 i) le_rfl,
      halfLineDeriv_add (hf.1 i) (hg.1 i) le_rfl]
    have hsum : ∑ j ∈ Finset.univ.erase i, (f + g) j 0 =
        (∑ j ∈ Finset.univ.erase i, f j 0) + ∑ j ∈ Finset.univ.erase i, g j 0 := by
      simp [Finset.sum_add_distrib]
    rw [hsum, ContinuousMap.add_apply]
    linarith [hf.2 i, hg.2 i]⟩
  smul_mem' := fun r {f} hf ↦ ⟨fun i ↦ isHalfLineC2_smul (hf.1 i) r, fun i ↦ by
    rw [Pi.smul_apply, halfLineSecondDeriv_smul (hf.1 i) r le_rfl,
      halfLineDeriv_smul (hf.1 i) r le_rfl]
    have hsum : ∑ j ∈ Finset.univ.erase i, (r • f) j 0 =
        r * ∑ j ∈ Finset.univ.erase i, f j 0 := by
      simp [← Finset.mul_sum]
    rw [hsum, ContinuousMap.smul_apply, smul_eq_mul]
    have hfi := congrArg (r * ·) (hf.2 i)
    linarith⟩

@[simp, grind =]
theorem mem_snappingOutDomain_iff {k : ℕ} (a b c : Fin k → ℝ) (f : FkSpace k) :
    f ∈ snappingOutDomain k a b c ↔
      (∀ i : Fin k, IsHalfLineC2 (f i)) ∧
        ∀ i : Fin k, a i * halfLineSecondDeriv (f i) 0 - b i * halfLineDeriv (f i) 0 =
          c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, f j 0) - f i 0) :=
  Iff.rfl

/-- The snapping-out Brownian motion generator $A^{\mathrm{s\text{-}o}}_p$ on $\mathfrak{F}_k$. -/
def snappingOutGenerator (k : ℕ) (a b c : Fin k → ℝ) : FkSpace k →ₗ.[ℝ] FkSpace k where
  domain := snappingOutDomain k a b c
  toFun :=
    { toFun := fun f i ↦ halfLineLaplacian (f.2.1 i)
      map_add' := fun f g ↦ funext fun i ↦ halfLineLaplacian_add (f.2.1 i) (g.2.1 i)
      map_smul' := fun r f ↦ funext fun i ↦ halfLineLaplacian_smul (f.2.1 i) r }

@[simp, grind =]
theorem snappingOutGenerator_domain (k : ℕ) (a b c : Fin k → ℝ) :
    (snappingOutGenerator k a b c).domain = snappingOutDomain k a b c :=
  rfl

@[simp, grind =]
theorem snappingOutGenerator_apply {k : ℕ} (a b c : Fin k → ℝ)
    (f : (snappingOutGenerator k a b c).domain) (i : Fin k) :
    snappingOutGenerator k a b c f i = halfLineLaplacian (f.2.1 i) :=
  rfl

/-- The snapping-out Brownian motion generator $A^{\mathrm{s\text{-}o}}_p$ realized on $C(S_k)$
via the canonical isometry `rayContinuousEquivFk k : C(RayUnion k, ℝ) ≃ₗᵢ[ℝ] FkSpace k`. -/
def snappingOutGeneratorOnRay (k : ℕ) (a b c : Fin k → ℝ) :
    C(RayUnion k, ℝ) →ₗ.[ℝ] C(RayUnion k, ℝ) :=
  conjLinearPMap (rayContinuousEquivFk k) (snappingOutGenerator k a b c)

@[simp, grind =]
theorem mem_snappingOutGeneratorOnRay_domain_iff {k : ℕ} (a b c : Fin k → ℝ)
    (f : C(RayUnion k, ℝ)) :
    f ∈ (snappingOutGeneratorOnRay k a b c).domain ↔
      rayContinuousEquivFk k f ∈ snappingOutDomain k a b c :=
  Iff.rfl

@[simp, grind =]
theorem snappingOutGeneratorOnRay_apply {k : ℕ} (a b c : Fin k → ℝ)
    (f : (snappingOutGeneratorOnRay k a b c).domain) (i : Fin k) (x : ℝ≥0∞) :
    snappingOutGeneratorOnRay k a b c f (i, x) = halfLineLaplacian (f.2.1 i) x :=
  rfl

/-- For `2 ≤ k`, the constant function `1` lies in `D(A^{s-o}_p)` and is annihilated. -/
theorem snappingOutGeneratorOnRay_one_mem {k : ℕ} (hk : 2 ≤ k) (a b c : Fin k → ℝ) :
    (1 : C(RayUnion k, ℝ)) ∈ (snappingOutGeneratorOnRay k a b c).domain := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1eq : ∀ i : Fin k, rayContinuousEquivFk k 1 i = ContinuousMap.const ℝ≥0∞ 1 := fun i ↦ by
    ext x; rfl
  refine ⟨fun i ↦ h1eq i ▸ isHalfLineC2_const 1, fun i ↦ ?_⟩
  rw [h1eq i, halfLineSecondDeriv_const 1 0 le_rfl, halfLineDeriv_const 1 0 le_rfl]
  have hsum : ∑ j ∈ Finset.univ.erase i, (rayContinuousEquivFk k 1 j) 0 = (k : ℝ) - 1 := by
    have hcard : ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    calc ∑ j ∈ Finset.univ.erase i, (rayContinuousEquivFk k 1 j) 0
        = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ rfl
      _ = (k : ℝ) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [hsum, inv_mul_cancel₀ hk1.ne']
  simp

theorem snappingOutGeneratorOnRay_one_eq_zero {k : ℕ} (hk : 2 ≤ k) (a b c : Fin k → ℝ) :
    snappingOutGeneratorOnRay k a b c ⟨1, snappingOutGeneratorOnRay_one_mem hk a b c⟩ = 0 := by
  ext ⟨i, x⟩
  rw [snappingOutGeneratorOnRay_apply, ContinuousMap.zero_apply]
  have h1eq : rayContinuousEquivFk k 1 i = ContinuousMap.const ℝ≥0∞ 1 := by ext y; rfl
  have hzero : halfLineLaplacian ((snappingOutGeneratorOnRay_one_mem hk a b c).1 i) = 0 :=
    halfLineLaplacian_eq _ fun y hy ↦ by
      rw [h1eq, halfLineSecondDeriv_const 1 y hy, ContinuousMap.zero_apply]
  rw [hzero, ContinuousMap.zero_apply]

/-- Density of `D(A^{s-o}_p)` in `FkSpace k` whenever `b i ≠ 0` for all `i`. -/
theorem dense_snappingOutGenerator_domain {k : ℕ} {a b c : Fin k → ℝ} (hb : ∀ i, b i ≠ 0) :
    Dense ((snappingOutGenerator k a b c).domain : Set (FkSpace k)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let v : Fin k → ℝ := fun i ↦
    -(b i)⁻¹ * (c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, f j 0) - f i 0))
  have hex : ∀ i : Fin k, ∃ h : C(ℝ≥0∞, ℝ), IsHalfLineC2 h ∧ h 0 = f i 0 ∧
      halfLineDeriv h 0 = v i ∧ halfLineSecondDeriv h 0 = 0 ∧ ‖h - f i‖ < ε :=
    fun i ↦ exists_isHalfLineC2_approx_boundary (f i) (v i) 0 hε
  choose h hc2 h0 hd1 hd2 hnorm using hex
  refine ⟨h, ?_, (snappingOutGenerator_domain k a b c ▸ (mem_snappingOutDomain_iff a b c h).mpr
    ⟨hc2, fun i ↦ ?_⟩)⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (pi_norm_lt_iff hε).mpr fun i ↦ hnorm i
  · rw [hd2 i, hd1 i, mul_zero, zero_sub]
    have hsum : ∑ j ∈ Finset.univ.erase i, h j 0 = ∑ j ∈ Finset.univ.erase i, f j 0 :=
      Finset.sum_congr rfl fun j _ ↦ h0 j
    rw [hsum, h0 i]
    dsimp only [v]
    field_simp [hb i]

theorem dense_snappingOutGeneratorOnRay_domain {k : ℕ} {a b c : Fin k → ℝ} (hb : ∀ i, b i ≠ 0) :
    Dense ((snappingOutGeneratorOnRay k a b c).domain : Set C(RayUnion k, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨h, hball, hmem⟩ :=
    Metric.dense_iff.mp (dense_snappingOutGenerator_domain hb) (rayContinuousEquivFk k f) ε hε
  refine ⟨(rayContinuousEquivFk k).symm h, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
    simpa [map_sub] using (show ‖(rayContinuousEquivFk k).symm (h - rayContinuousEquivFk k f)‖ < ε
      by rw [(rayContinuousEquivFk k).symm.norm_map]; exact hball)
  · simp only [SetLike.mem_coe, mem_snappingOutGeneratorOnRay_domain_iff,
      (rayContinuousEquivFk k).apply_symm_apply]
    exact hmem

/-- **Positive maximum principle** for `snappingOutGeneratorOnRay` when `2 ≤ k`, `a_i ≥ 0`,
`b_i > 0`, `c_i ≥ 0`. -/
theorem snappingOutGeneratorOnRay_satisfiesPositiveMaxPrinciple {k : ℕ} (hk : 2 ≤ k)
    {a b c : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    SatisfiesPositiveMaxPrinciple (snappingOutGeneratorOnRay k a b c) := by
  intro f ⟨i₀, x₀⟩ _ hmax
  rw [snappingOutGeneratorOnRay_apply]
  set fi : C(ℝ≥0∞, ℝ) := rayContinuousEquivFk k (f : C(RayUnion k, ℝ)) i₀
  have hfi_c2 : IsHalfLineC2 fi := f.2.1 i₀
  cases x₀ with
  | top => rw [halfLineLaplacian_top hfi_c2]
  | coe y =>
      have hmax_i : ∀ x : ℝ≥0∞, fi x ≤ fi (y : ℝ≥0∞) := fun x ↦ hmax (i₀, x)
      rcases eq_or_lt_of_le y.coe_nonneg with hy0 | hypos
      · have hyz : y = 0 := NNReal.coe_eq_zero.mp hy0.symm
        subst hyz
        have hlap0 : halfLineLaplacian hfi_c2 0 = halfLineSecondDeriv fi 0 := by
          simpa using halfLineLaplacian_ofReal hfi_c2 le_rfl
        rw [ENNReal.coe_zero, hlap0]
        have hd1_le : halfLineDeriv fi 0 ≤ 0 := halfLineDeriv_zero_nonpos_of_isMax hfi_c2 hmax_i
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have havg_le : ((k : ℝ) - 1)⁻¹ *
            (∑ j ∈ Finset.univ.erase i₀, rayContinuousEquivFk k (f : C(RayUnion k, ℝ)) j 0) -
            fi 0 ≤ 0 := by
          have hsum_le : ∑ j ∈ Finset.univ.erase i₀,
              rayContinuousEquivFk k (f : C(RayUnion k, ℝ)) j 0 ≤ ((k : ℝ) - 1) * fi 0 := by
            have hcard : ((Finset.univ.erase i₀).card : ℝ) = (k : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            calc ∑ j ∈ Finset.univ.erase i₀, rayContinuousEquivFk k (f : C(RayUnion k, ℝ)) j 0
                ≤ ∑ _j ∈ Finset.univ.erase i₀, fi 0 :=
                  Finset.sum_le_sum fun j _ ↦ hmax (j, 0)
              _ = ((k : ℝ) - 1) * fi 0 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
          have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk1.le)
          rw [inv_mul_cancel_left₀ hk1.ne'] at hmul
          linarith
        have hbc := f.2.2 i₀
        have hrhs_le : c i₀ * (((k : ℝ) - 1)⁻¹ *
            (∑ j ∈ Finset.univ.erase i₀, rayContinuousEquivFk k (f : C(RayUnion k, ℝ)) j 0) -
            fi 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hc i₀) havg_le
        have hbd_le : a i₀ * halfLineSecondDeriv fi 0 - b i₀ * halfLineDeriv fi 0 ≤ 0 :=
          hbc ▸ hrhs_le
        rcases eq_or_lt_of_le (ha i₀) with ha0 | hapos
        · rw [← ha0, zero_mul, zero_sub, neg_nonpos] at hbd_le
          have hd1_ge : 0 ≤ halfLineDeriv fi 0 := nonneg_of_mul_nonneg_right hbd_le (hb i₀)
          have hd1_eq : halfLineDeriv fi 0 = 0 := le_antisymm hd1_le hd1_ge
          exact halfLineSecondDeriv_zero_nonpos_of_isMax hfi_c2 hmax_i hd1_eq
        · have hbd' : a i₀ * halfLineSecondDeriv fi 0 ≤ 0 :=
            le_trans (by linarith) (mul_nonpos_of_nonneg_of_nonpos (hb i₀).le hd1_le)
          exact nonpos_of_mul_nonpos_right hbd' hapos
      · have hlap_y : halfLineLaplacian hfi_c2 (y : ℝ≥0∞) = halfLineSecondDeriv fi (y : ℝ) := by
          simpa [ENNReal.ofReal_coe_nnreal] using halfLineLaplacian_ofReal hfi_c2 y.coe_nonneg
        rw [hlap_y]
        refine halfLineSecondDeriv_nonpos_of_isMax_pos hfi_c2 hypos fun x ↦ ?_
        simpa [ENNReal.ofReal_coe_nnreal] using hmax_i x

/-- Explicit resolvent candidate `(λ - A^{s-o}_p)⁻¹ g` on `FkSpace k` given by
`\eqref{tgt:6}`–`\eqref{tgt:8}`. -/
def snappingOutResolventFun {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) : FkSpace k :=
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g j)
  let D : Fin k → ℝ := boundarySystemSol hk ha hb hc hlam C (fun j ↦ g j 0)
  fun i ↦ halfLineResolventFun hlam (g i) (D i)

theorem snappingOutResolventFun_mem_domain {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) :
    snappingOutResolventFun hk ha hb hc hlam g ∈ (snappingOutGenerator k a b c).domain := by
  rw [snappingOutGenerator_domain, mem_snappingOutDomain_iff]
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g j)
  let D : Fin k → ℝ := boundarySystemSol hk ha hb hc hlam C (fun j ↦ g j 0)
  refine ⟨fun i ↦ isHalfLineC2_halfLineResolventFun hlam (g i) (D i), fun i ↦ ?_⟩
  have hf0 : ∀ j : Fin k, snappingOutResolventFun hk ha hb hc hlam g j 0 = C j + D j :=
    fun j ↦ halfLineResolventFun_zero hlam (g j) (D j)
  have hd1 : halfLineDeriv (snappingOutResolventFun hk ha hb hc hlam g i) 0 =
      Real.sqrt lam * (C i - D i) :=
    halfLineDeriv_halfLineResolventFun_zero hlam (g i) (D i)
  have hd2 : halfLineSecondDeriv (snappingOutResolventFun hk ha hb hc hlam g i) 0 =
      lam * (C i + D i) - g i 0 := by
    have hlap := congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ 0)
      (halfLineLaplacian_halfLineResolventFun hlam (g i) (D i))
    have h0 := halfLineLaplacian_ofReal (isHalfLineC2_halfLineResolventFun hlam (g i) (D i)) le_rfl
    simp only [ENNReal.ofReal_zero] at h0
    change halfLineSecondDeriv (halfLineResolventFun hlam (g i) (D i)) 0 = _
    rw [← h0, hlap, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      halfLineResolventFun_zero]
  simp_rw [hf0, hd1, hd2]
  exact boundarySystemSol_spec hk ha hb hc hlam C (fun j ↦ g j 0) i

theorem smul_sub_snappingOutGenerator_resolventFun {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) :
    lam • snappingOutResolventFun hk ha hb hc hlam g -
      snappingOutGenerator k a b c
        ⟨snappingOutResolventFun hk ha hb hc hlam g,
          snappingOutResolventFun_mem_domain hk ha hb hc hlam g⟩ = g := by
  ext i x
  simp only [Pi.sub_apply, Pi.smul_apply, snappingOutGenerator_apply, snappingOutResolventFun,
    halfLineLaplacian_halfLineResolventFun, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

theorem snappingOutGeneratorOnRay_smul_sub_surjective {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun f : (snappingOutGeneratorOnRay k a b c).domain ↦
      lam • (f : C(RayUnion k, ℝ)) - snappingOutGeneratorOnRay k a b c f := by
  intro g
  let fFk := snappingOutResolventFun hk ha hb hc hlam (rayContinuousEquivFk k g)
  have hfFk : fFk ∈ (snappingOutGenerator k a b c).domain :=
    snappingOutResolventFun_mem_domain hk ha hb hc hlam (rayContinuousEquivFk k g)
  let f : C(RayUnion k, ℝ) := (rayContinuousEquivFk k).symm fFk
  have hf : f ∈ (snappingOutGeneratorOnRay k a b c).domain := by
    rw [mem_snappingOutGeneratorOnRay_domain_iff]
    simpa [f] using hfFk
  refine ⟨⟨f, hf⟩, ?_⟩
  apply (rayContinuousEquivFk k).injective
  rw [map_sub, map_smul]
  have h1 : rayContinuousEquivFk k f = fFk := (rayContinuousEquivFk k).apply_symm_apply fFk
  have h2 : rayContinuousEquivFk k (snappingOutGeneratorOnRay k a b c ⟨f, hf⟩) =
      snappingOutGenerator k a b c ⟨fFk, hfFk⟩ := by
    change rayContinuousEquivFk k ((rayContinuousEquivFk k).symm
      (snappingOutGenerator k a b c ⟨rayContinuousEquivFk k f, hf⟩)) = _
    rw [(rayContinuousEquivFk k).apply_symm_apply]
    exact congrArg (snappingOutGenerator k a b c) (Subtype.ext h1)
  rw [h1, h2]
  exact smul_sub_snappingOutGenerator_resolventFun hk ha hb hc hlam (rayContinuousEquivFk k g)

/-- **Proposition 2.2 (`\label{tgt:prop1}`)**: for any `k ≥ 2` and parameters `a_i ≥ 0`, `b_i > 0`,
`c_i ≥ 0`, the snapping-out operator $A^{\mathrm{s\text{-}o}}_p$ on $C(S_k)$ is a Feller
generator. -/
theorem snappingOutGeneratorOnRay_isFellerGenerator {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    IsFellerGenerator (snappingOutGeneratorOnRay k a b c) :=
  (snappingOutGeneratorOnRay_satisfiesPositiveMaxPrinciple hk ha hb hc
    ).isFellerGenerator_of_dense_surjective
    (dense_snappingOutGeneratorOnRay_domain fun i ↦ (hb i).ne')
    ⟨1, one_pos, snappingOutGeneratorOnRay_smul_sub_surjective hk ha hb hc one_pos⟩

/-- The unique Feller contraction semigroup on $C(S_k)$ generated by
`snappingOutGeneratorOnRay k a b c`. -/
def snappingOutSemigroup {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    ContractionSemigroup C(RayUnion k, ℝ) :=
  (snappingOutGeneratorOnRay_isFellerGenerator hk ha hb hc).existsUnique.choose

theorem snappingOutSemigroup_isPositive {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    IsPositiveSemigroup (snappingOutSemigroup hk ha hb hc).toStronglyContinuousSemigroup :=
  (snappingOutGeneratorOnRay_isFellerGenerator hk ha hb hc).existsUnique.choose_spec.1.1

theorem snappingOutSemigroup_generator_eq {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    (snappingOutSemigroup hk ha hb hc).toStronglyContinuousSemigroup.generator =
      snappingOutGeneratorOnRay k a b c :=
  (snappingOutGeneratorOnRay_isFellerGenerator hk ha hb hc).existsUnique.choose_spec.1.2

theorem snappingOutSemigroup_isConservative {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    IsConservativeSemigroup (snappingOutSemigroup hk ha hb hc).toStronglyContinuousSemigroup := by
  have hgen := snappingOutSemigroup_generator_eq hk ha hb hc
  have h1 : (1 : C(RayUnion k, ℝ)) ∈
      (snappingOutSemigroup hk ha hb hc).toStronglyContinuousSemigroup.generator.domain := by
    rw [hgen]; exact snappingOutGeneratorOnRay_one_mem hk a b c
  refine isConservativeSemigroup_of_generator_one_eq_zero h1 ?_
  rw [LinearPMap.congr_fun hgen h1 (snappingOutGeneratorOnRay_one_mem hk a b c)]
  exact snappingOutGeneratorOnRay_one_eq_zero hk a b c

/-- The snapping-out contraction semigroup transported to $\mathfrak{F}_k$ via
`rayContinuousEquivFk k`. -/
def snappingOutFkSemigroup {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    ContractionSemigroup (FkSpace k) :=
  (snappingOutSemigroup hk ha hb hc).similarIsometry (rayContinuousEquivFk k)

theorem snappingOutFkSemigroup_generator_eq {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i) :
    (snappingOutFkSemigroup hk ha hb hc).toStronglyContinuousSemigroup.generator =
      snappingOutGenerator k a b c :=
  similarIsometry_generator_eq (snappingOutSemigroup hk ha hb hc) (rayContinuousEquivFk k)
    (snappingOutGenerator k a b c) (snappingOutSemigroup_generator_eq hk ha hb hc)

/-- Explicit formula `\eqref{tgt:6}`–`\eqref{tgt:8}` for the resolvent of
`snappingOutGenerator k a b c` at every `lam > 0`. -/
theorem resolvent_snappingOutGenerator_eq {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : FkSpace k) :
    LinearPMap.resolvent (snappingOutGenerator k a b c) lam g =
      snappingOutResolventFun hk ha hb hc hlam g :=
  resolvent_eq_of_smul_sub_eq (snappingOutFkSemigroup hk ha hb hc)
    (snappingOutFkSemigroup_generator_eq hk ha hb hc) hlam
    (f := ⟨snappingOutResolventFun hk ha hb hc hlam g,
      snappingOutResolventFun_mem_domain hk ha hb hc hlam g⟩)
    (smul_sub_snappingOutGenerator_resolventFun hk ha hb hc hlam g)

theorem resolvent_snappingOutGeneratorOnRay_eq {k : ℕ} (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (g : C(RayUnion k, ℝ)) :
    LinearPMap.resolvent (snappingOutGeneratorOnRay k a b c) lam g =
      (rayContinuousEquivFk k).symm
        (snappingOutResolventFun hk ha hb hc hlam (rayContinuousEquivFk k g)) := by
  let fFk := snappingOutResolventFun hk ha hb hc hlam (rayContinuousEquivFk k g)
  have hfFk := snappingOutResolventFun_mem_domain hk ha hb hc hlam (rayContinuousEquivFk k g)
  have hf : (rayContinuousEquivFk k).symm fFk ∈ (snappingOutGeneratorOnRay k a b c).domain := by
    rw [mem_snappingOutGeneratorOnRay_domain_iff]; simpa using hfFk
  refine resolvent_eq_of_smul_sub_eq (snappingOutSemigroup hk ha hb hc)
    (snappingOutSemigroup_generator_eq hk ha hb hc) hlam
    (f := ⟨(rayContinuousEquivFk k).symm fFk, hf⟩) ?_
  apply (rayContinuousEquivFk k).injective
  rw [map_sub, map_smul, (rayContinuousEquivFk k).apply_symm_apply]
  have h2 : rayContinuousEquivFk k
      (snappingOutGeneratorOnRay k a b c ⟨(rayContinuousEquivFk k).symm fFk, hf⟩) =
      snappingOutGenerator k a b c ⟨fFk, hfFk⟩ := by
    change rayContinuousEquivFk k ((rayContinuousEquivFk k).symm
      (snappingOutGenerator k a b c ⟨rayContinuousEquivFk k ((rayContinuousEquivFk k).symm fFk),
        hf⟩)) = _
    rw [(rayContinuousEquivFk k).apply_symm_apply]
    exact congrArg (snappingOutGenerator k a b c)
      (Subtype.ext ((rayContinuousEquivFk k).apply_symm_apply fFk))
  rw [h2]
  exact smul_sub_snappingOutGenerator_resolventFun hk ha hb hc hlam (rayContinuousEquivFk k g)

end SnappingOut

/-! ### 2. Walsh's sticky generator $A^{\mathrm{sp}}_q$ and Proposition 2.3 -/

section Walsh

/-- Domain $D(A^{\mathrm{sp}}_q) \subseteq \mathfrak{F}_k^0$: tuples in $\mathfrak{F}_k^0$ whose
coordinates lie in $C^2([0,\infty])$ with equal second derivatives at `0` and satisfying
$\beta f''(0) = \sum_j \alpha_j f_j'(0)$. -/
def walshDomain (k : ℕ) (β : ℝ) (α : Fin k → ℝ) : Submodule ℝ (F0Submodule k) where
  carrier := {f : F0Submodule k |
    (∀ i : Fin k, IsHalfLineC2 (f.1 i)) ∧
      (∀ i j : Fin k, halfLineSecondDeriv (f.1 i) 0 = halfLineSecondDeriv (f.1 j) 0) ∧
      (∀ i : Fin k, β * halfLineSecondDeriv (f.1 i) 0 =
        ∑ j : Fin k, α j * halfLineDeriv (f.1 j) 0)}
  zero_mem' := ⟨fun _ ↦ isHalfLineC2_zero, fun _ _ ↦ rfl, fun _ ↦ by
    have h1 : halfLineDeriv (0 : C(ℝ≥0∞, ℝ)) 0 = 0 := halfLineDeriv_const 0 0 le_rfl
    have h2 : halfLineSecondDeriv (0 : C(ℝ≥0∞, ℝ)) 0 = 0 := halfLineSecondDeriv_const 0 0 le_rfl
    change β * halfLineSecondDeriv (0 : C(ℝ≥0∞, ℝ)) 0 =
      ∑ j : Fin k, α j * halfLineDeriv (0 : C(ℝ≥0∞, ℝ)) 0
    simp [h1, h2]⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun i ↦ isHalfLineC2_add (hf.1 i) (hg.1 i),
     fun i j ↦ by
       change halfLineSecondDeriv (f.1 i + g.1 i) 0 = halfLineSecondDeriv (f.1 j + g.1 j) 0
       rw [halfLineSecondDeriv_add (hf.1 i) (hg.1 i) le_rfl,
         halfLineSecondDeriv_add (hf.1 j) (hg.1 j) le_rfl, hf.2.1 i j, hg.2.1 i j],
     fun i ↦ by
       change β * halfLineSecondDeriv (f.1 i + g.1 i) 0 =
         ∑ j : Fin k, α j * halfLineDeriv (f.1 j + g.1 j) 0
       rw [halfLineSecondDeriv_add (hf.1 i) (hg.1 i) le_rfl]
       have hsum : ∑ j : Fin k, α j * halfLineDeriv (f.1 j + g.1 j) 0 =
           (∑ j : Fin k, α j * halfLineDeriv (f.1 j) 0) +
           ∑ j : Fin k, α j * halfLineDeriv (g.1 j) 0 := by
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [halfLineDeriv_add (hf.1 j) (hg.1 j) le_rfl, mul_add]
       rw [hsum, mul_add, hf.2.2 i, hg.2.2 i]⟩
  smul_mem' := fun r {f} hf ↦
    ⟨fun i ↦ isHalfLineC2_smul (hf.1 i) r,
     fun i j ↦ by
       change halfLineSecondDeriv (r • f.1 i) 0 = halfLineSecondDeriv (r • f.1 j) 0
       rw [halfLineSecondDeriv_smul (hf.1 i) r le_rfl,
         halfLineSecondDeriv_smul (hf.1 j) r le_rfl, hf.2.1 i j],
     fun i ↦ by
       change β * halfLineSecondDeriv (r • f.1 i) 0 =
         ∑ j : Fin k, α j * halfLineDeriv (r • f.1 j) 0
       rw [halfLineSecondDeriv_smul (hf.1 i) r le_rfl]
       have hsum : ∑ j : Fin k, α j * halfLineDeriv (r • f.1 j) 0 =
           r * ∑ j : Fin k, α j * halfLineDeriv (f.1 j) 0 := by
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [halfLineDeriv_smul (hf.1 j) r le_rfl]; ring
       rw [hsum, ← hf.2.2 i]; ring⟩

@[simp, grind =]
theorem mem_walshDomain_iff {k : ℕ} (β : ℝ) (α : Fin k → ℝ) (f : F0Submodule k) :
    f ∈ walshDomain k β α ↔
      (∀ i : Fin k, IsHalfLineC2 (f.1 i)) ∧
        (∀ i j : Fin k, halfLineSecondDeriv (f.1 i) 0 = halfLineSecondDeriv (f.1 j) 0) ∧
        (∀ i : Fin k, β * halfLineSecondDeriv (f.1 i) 0 =
          ∑ j : Fin k, α j * halfLineDeriv (f.1 j) 0) :=
  Iff.rfl

/-- Walsh's sticky spider generator $A^{\mathrm{sp}}_q$ on $\mathfrak{F}_k^0$. -/
def walshGenerator (k : ℕ) (β : ℝ) (α : Fin k → ℝ) : F0Submodule k →ₗ.[ℝ] F0Submodule k where
  domain := walshDomain k β α
  toFun :=
    { toFun := fun f ↦ ⟨fun i ↦ halfLineLaplacian (f.2.1 i), fun i j ↦ by
        have hi := halfLineLaplacian_ofReal (f.2.1 i) le_rfl
        have hj := halfLineLaplacian_ofReal (f.2.1 j) le_rfl
        simp only [ENNReal.ofReal_zero] at hi hj
        rw [hi, hj, f.2.2.1 i j]⟩
      map_add' := fun f g ↦ Subtype.ext <| funext fun i ↦
        halfLineLaplacian_add (f.2.1 i) (g.2.1 i)
      map_smul' := fun r f ↦ Subtype.ext <| funext fun i ↦
        halfLineLaplacian_smul (f.2.1 i) r }

@[simp, grind =]
theorem walshGenerator_domain (k : ℕ) (β : ℝ) (α : Fin k → ℝ) :
    (walshGenerator k β α).domain = walshDomain k β α :=
  rfl

@[simp, grind =]
theorem walshGenerator_apply {k : ℕ} (β : ℝ) (α : Fin k → ℝ)
    (f : (walshGenerator k β α).domain) (i : Fin k) :
    (walshGenerator k β α f : FkSpace k) i = halfLineLaplacian (f.2.1 i) :=
  rfl

/-- Walsh's sticky spider generator $A^{\mathrm{sp}}_q$ realized on $C(K_{1,k})$ via
`starGraphContinuousEquivF0 hk : C(StarGraph k, ℝ) ≃ₗᵢ[ℝ] F0Submodule k`. -/
def walshGeneratorOnStarGraph {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ) :
    C(StarGraph k, ℝ) →ₗ.[ℝ] C(StarGraph k, ℝ) :=
  conjLinearPMap (starGraphContinuousEquivF0 hk) (walshGenerator k β α)

@[simp, grind =]
theorem mem_walshGeneratorOnStarGraph_domain_iff {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ)
    (f : C(StarGraph k, ℝ)) :
    f ∈ (walshGeneratorOnStarGraph hk β α).domain ↔
      starGraphContinuousEquivF0 hk f ∈ walshDomain k β α :=
  Iff.rfl

@[simp, grind =]
theorem walshGeneratorOnStarGraph_apply_incl {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ)
    (f : (walshGeneratorOnStarGraph hk β α).domain) (i : Fin k) (x : ℝ≥0∞) :
    walshGeneratorOnStarGraph hk β α f (WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) i x) =
      halfLineLaplacian (f.2.1 i) x := by
  change (starGraphContinuousEquivF0 hk).symm
    (walshGenerator k β α ⟨starGraphContinuousEquivF0 hk f.1, f.2⟩)
    (WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) i x) = _
  rw [starGraphContinuousEquivF0_symm_incl hk, walshGenerator_apply]

theorem walshGeneratorOnStarGraph_one_mem {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ) :
    (1 : C(StarGraph k, ℝ)) ∈ (walshGeneratorOnStarGraph hk β α).domain := by
  have h1eq : ∀ i : Fin k, (starGraphContinuousEquivF0 hk 1 : FkSpace k) i =
      ContinuousMap.const ℝ≥0∞ 1 := fun i ↦ by ext x; rfl
  refine ⟨fun i ↦ h1eq i ▸ isHalfLineC2_const 1, fun i j ↦ by
    rw [h1eq i, h1eq j, halfLineSecondDeriv_const 1 0 le_rfl], fun i ↦ by
    rw [h1eq i, halfLineSecondDeriv_const 1 0 le_rfl]
    simp_rw [h1eq, halfLineDeriv_const 1 0 le_rfl]
    simp⟩

theorem walshGeneratorOnStarGraph_one_eq_zero {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ) :
    walshGeneratorOnStarGraph hk β α ⟨1, walshGeneratorOnStarGraph_one_mem hk β α⟩ = 0 := by
  refine ContinuousMap.ext fun w ↦ ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := rayToStarGraph_surjective hk w
  rw [rayToStarGraph_apply, walshGeneratorOnStarGraph_apply_incl, ContinuousMap.zero_apply]
  have h1eq : (starGraphContinuousEquivF0 hk 1 : FkSpace k) i = ContinuousMap.const ℝ≥0∞ 1 := by
    ext y; rfl
  have hzero : halfLineLaplacian ((walshGeneratorOnStarGraph_one_mem hk β α).1 i) = 0 :=
    halfLineLaplacian_eq _ fun y hy ↦ by
      rw [h1eq, halfLineSecondDeriv_const 1 y hy, ContinuousMap.zero_apply]
  rw [hzero, ContinuousMap.zero_apply]

/-- Density of `D(A^{sp}_q)` in `F0Submodule k` for any `β` and `α`. -/
theorem dense_walshGenerator_domain {k : ℕ} (β : ℝ) (α : Fin k → ℝ) :
    Dense ((walshGenerator k β α).domain : Set (F0Submodule k)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hex : ∀ i : Fin k, ∃ h : C(ℝ≥0∞, ℝ), IsHalfLineC2 h ∧ h 0 = f.1 i 0 ∧
      halfLineDeriv h 0 = 0 ∧ halfLineSecondDeriv h 0 = 0 ∧ ‖h - f.1 i‖ < ε :=
    fun i ↦ exists_isHalfLineC2_approx_boundary (f.1 i) 0 0 hε
  choose h hc2 h0 hd1 hd2 hnorm using hex
  let hF0 : F0Submodule k := ⟨h, fun i j ↦ by rw [h0 i, h0 j, f.2 i j]⟩
  refine ⟨hF0, ?_, ⟨hc2, fun i j ↦ by rw [hd2 i, hd2 j], fun i ↦ by
    change β * halfLineSecondDeriv (h i) 0 = ∑ j : Fin k, α j * halfLineDeriv (h j) 0
    simp [hd2 i, hd1]⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (pi_norm_lt_iff hε).mpr fun i ↦ hnorm i

theorem dense_walshGeneratorOnStarGraph_domain {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ) :
    Dense ((walshGeneratorOnStarGraph hk β α).domain : Set C(StarGraph k, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨h, hball, hmem⟩ :=
    Metric.dense_iff.mp (dense_walshGenerator_domain β α) (starGraphContinuousEquivF0 hk f) ε hε
  refine ⟨(starGraphContinuousEquivF0 hk).symm h, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
    simpa [map_sub] using
      (show ‖(starGraphContinuousEquivF0 hk).symm (h - starGraphContinuousEquivF0 hk f)‖ < ε by
        rw [(starGraphContinuousEquivF0 hk).symm.norm_map]; exact hball)
  · simp only [SetLike.mem_coe, mem_walshGeneratorOnStarGraph_domain_iff,
      (starGraphContinuousEquivF0 hk).apply_symm_apply]
    exact hmem

/-- **Positive maximum principle** for `walshGeneratorOnStarGraph` when `1 ≤ k`, `β ≥ 0`,
`α_i ≥ 0`, and `β + ∑ i, α_i = 1`. -/
theorem walshGeneratorOnStarGraph_satisfiesPositiveMaxPrinciple {k : ℕ} (hk : 1 ≤ k)
    {β : ℝ} {α : Fin k → ℝ} (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    SatisfiesPositiveMaxPrinciple (walshGeneratorOnStarGraph hk β α) := by
  intro f w₀ _ hmax
  obtain ⟨⟨i₀, x₀⟩, rfl⟩ := rayToStarGraph_surjective hk w₀
  rw [rayToStarGraph_apply, walshGeneratorOnStarGraph_apply_incl]
  set F : F0Submodule k := starGraphContinuousEquivF0 hk (f : C(StarGraph k, ℝ))
  have hFi_c2 : IsHalfLineC2 (F.1 i₀) := f.2.1 i₀
  cases x₀ with
  | top => rw [halfLineLaplacian_top hFi_c2]
  | coe y =>
      have hmax_i : ∀ x : ℝ≥0∞, F.1 i₀ x ≤ F.1 i₀ (y : ℝ≥0∞) := fun x ↦
        hmax (WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) i₀ x)
      rcases eq_or_lt_of_le y.coe_nonneg with hy0 | hypos
      · have hyz : y = 0 := NNReal.coe_eq_zero.mp hy0.symm
        subst hyz
        have hlap0 : halfLineLaplacian hFi_c2 0 = halfLineSecondDeriv (F.1 i₀) 0 := by
          simpa using halfLineLaplacian_ofReal hFi_c2 le_rfl
        rw [ENNReal.coe_zero, hlap0]
        have hmax_all : ∀ j : Fin k, ∀ x : ℝ≥0∞, F.1 j x ≤ F.1 j 0 := fun j x ↦ by
          rw [F.2 j i₀]
          exact hmax (WedgeSum.incl (fun _ : Fin k ↦ (0 : ℝ≥0∞)) j x)
        have hd1_le : ∀ j : Fin k, halfLineDeriv (F.1 j) 0 ≤ 0 := fun j ↦
          halfLineDeriv_zero_nonpos_of_isMax (f.2.1 j) (hmax_all j)
        have hsum_le : ∑ j : Fin k, α j * halfLineDeriv (F.1 j) 0 ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα j) (hd1_le j)
        have hbc := f.2.2.2 i₀
        rcases eq_or_lt_of_le hβ with hβ0 | hβpos
        · have hsum_α : ∑ j : Fin k, α j = 1 := by linarith
          have hpos_ex : ∃ j₀ : Fin k, 0 < α j₀ := by
            by_contra hall
            push Not at hall
            have h0 : ∑ j : Fin k, α j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
            linarith
          obtain ⟨j₀, hj₀⟩ := hpos_ex
          have hsum_zero : ∑ j : Fin k, α j * halfLineDeriv (F.1 j) 0 = 0 := by
            have h0 : β * halfLineSecondDeriv (F.1 i₀) 0 = 0 := by rw [← hβ0, zero_mul]
            exact hbc.symm.trans h0
          have hterm_zero : α j₀ * halfLineDeriv (F.1 j₀) 0 = 0 := by
            have hneg : ∑ j : Fin k, -(α j * halfLineDeriv (F.1 j) 0) = 0 := by
              rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
            have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)),
                0 ≤ -(α j * halfLineDeriv (F.1 j) 0) := fun j _ ↦
              neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hα j) (hd1_le j))
            have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg j₀ (Finset.mem_univ j₀)
            linarith
          have hd1_j0 : halfLineDeriv (F.1 j₀) 0 = 0 :=
            (mul_eq_zero.mp hterm_zero).resolve_left hj₀.ne'
          rw [f.2.2.1 i₀ j₀]
          exact halfLineSecondDeriv_zero_nonpos_of_isMax (f.2.1 j₀) (hmax_all j₀) hd1_j0
        · exact nonpos_of_mul_nonpos_right (hbc ▸ hsum_le) hβpos
      · have hlap_y :
            halfLineLaplacian hFi_c2 (y : ℝ≥0∞) = halfLineSecondDeriv (F.1 i₀) (y : ℝ) := by
          simpa [ENNReal.ofReal_coe_nnreal] using halfLineLaplacian_ofReal hFi_c2 y.coe_nonneg
        rw [hlap_y]
        refine halfLineSecondDeriv_nonpos_of_isMax_pos hFi_c2 hypos fun x ↦ ?_
        simpa [ENNReal.ofReal_coe_nnreal] using hmax_i x

/-- Center value $f(0)$ of the Walsh resolvent `(λ - A^{sp}_q)⁻¹ g` from `\eqref{sec1:3}`–
`\eqref{sec1:4}`. -/
def walshResolventCenterVal {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ) (lam : ℝ)
    (g : F0Submodule k) : ℝ :=
  (β * g.1 ⟨0, hk⟩ 0 +
      2 * Real.sqrt lam * ∑ j : Fin k, α j * halfLineResolventConst lam (g.1 j)) /
    (lam * β + Real.sqrt lam * (1 - β))

/-- Explicit resolvent candidate `(λ - A^{sp}_q)⁻¹ g` on `F0Submodule k` given by
`\eqref{sec1:3}`–`\eqref{sec1:4}`. -/
def walshResolventFun {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (α : Fin k → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : F0Submodule k) : F0Submodule k :=
  let f0 := walshResolventCenterVal hk β α lam g
  ⟨fun i ↦ halfLineResolventFun hlam (g.1 i) (f0 - halfLineResolventConst lam (g.1 i)),
    fun i j ↦ by simp only [halfLineResolventFun_zero, add_sub_cancel]⟩

theorem walshResolventFun_mem_domain {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1)
    {lam : ℝ} (hlam : 0 < lam) (g : F0Submodule k) :
    walshResolventFun hk β α hlam g ∈ (walshGenerator k β α).domain := by
  rw [walshGenerator_domain, mem_walshDomain_iff]
  let f0 := walshResolventCenterVal hk β α lam g
  let C : Fin k → ℝ := fun j ↦ halfLineResolventConst lam (g.1 j)
  have hden : 0 < lam * β + Real.sqrt lam * (1 - β) := by
    have h1β : 0 ≤ 1 - β := by
      have : 0 ≤ ∑ j : Fin k, α j := Finset.sum_nonneg fun j _ ↦ hα j
      linarith
    have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    rcases eq_or_lt_of_le hβ with hβ0 | hβpos
    · rw [← hβ0]; nlinarith
    · nlinarith
  have hd2_eq : ∀ i : Fin k,
      halfLineSecondDeriv ((walshResolventFun hk β α hlam g).1 i) 0 =
        lam * f0 - g.1 ⟨0, hk⟩ 0 := fun i ↦ by
    have hlap := congrArg (fun φ : C(ℝ≥0∞, ℝ) ↦ φ 0)
      (halfLineLaplacian_halfLineResolventFun hlam (g.1 i) (f0 - C i))
    have h0 := halfLineLaplacian_ofReal
      (isHalfLineC2_halfLineResolventFun hlam (g.1 i) (f0 - C i)) le_rfl
    simp only [ENNReal.ofReal_zero] at h0
    change halfLineSecondDeriv (halfLineResolventFun hlam (g.1 i) (f0 - C i)) 0 = _
    rw [← h0, hlap, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      halfLineResolventFun_zero, add_sub_cancel, g.2 i ⟨0, hk⟩]
  refine ⟨fun i ↦ isHalfLineC2_halfLineResolventFun hlam (g.1 i) (f0 - C i),
    fun i j ↦ by rw [hd2_eq i, hd2_eq j], fun i ↦ ?_⟩
  rw [hd2_eq i]
  have hsum_d1 : ∑ j : Fin k, α j * halfLineDeriv ((walshResolventFun hk β α hlam g).1 j) 0 =
      2 * Real.sqrt lam * (∑ j : Fin k, α j * C j) - Real.sqrt lam * (1 - β) * f0 := by
    have h1 : ∀ j : Fin k, α j * halfLineDeriv ((walshResolventFun hk β α hlam g).1 j) 0 =
        2 * Real.sqrt lam * (α j * C j) - Real.sqrt lam * f0 * α j := fun j ↦ by
      change α j * halfLineDeriv (halfLineResolventFun hlam (g.1 j) (f0 - C j)) 0 = _
      rw [halfLineDeriv_halfLineResolventFun_zero]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ j : Fin k, α j = 1 - β by linarith]
    ring
  rw [hsum_d1]
  have hf0_mul : (lam * β + Real.sqrt lam * (1 - β)) * f0 =
      β * g.1 ⟨0, hk⟩ 0 + 2 * Real.sqrt lam * ∑ j : Fin k, α j * C j := by
    dsimp only [f0, walshResolventCenterVal, C]
    exact mul_div_cancel₀ _ hden.ne'
  linarith

theorem smul_sub_walshGenerator_resolventFun {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1)
    {lam : ℝ} (hlam : 0 < lam) (g : F0Submodule k) :
    lam • walshResolventFun hk β α hlam g -
      walshGenerator k β α
        ⟨walshResolventFun hk β α hlam g,
          walshResolventFun_mem_domain hk hβ hα hsum hlam g⟩ = g := by
  ext i x
  change (lam • (walshResolventFun hk β α hlam g : FkSpace k) i -
      halfLineLaplacian ((walshResolventFun_mem_domain hk hβ hα hsum hlam g).1 i)) x = g.1 i x
  simp only [walshResolventFun, halfLineLaplacian_halfLineResolventFun, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem walshGeneratorOnStarGraph_smul_sub_surjective {k : ℕ} (hk : 1 ≤ k) {β : ℝ}
    {α : Fin k → ℝ} (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun f : (walshGeneratorOnStarGraph hk β α).domain ↦
      lam • (f : C(StarGraph k, ℝ)) - walshGeneratorOnStarGraph hk β α f := by
  intro g
  let fF0 := walshResolventFun hk β α hlam (starGraphContinuousEquivF0 hk g)
  have hfF0 := walshResolventFun_mem_domain hk hβ hα hsum hlam (starGraphContinuousEquivF0 hk g)
  let f : C(StarGraph k, ℝ) := (starGraphContinuousEquivF0 hk).symm fF0
  have hf : f ∈ (walshGeneratorOnStarGraph hk β α).domain := by
    rw [mem_walshGeneratorOnStarGraph_domain_iff]; simpa [f] using hfF0
  refine ⟨⟨f, hf⟩, ?_⟩
  apply (starGraphContinuousEquivF0 hk).injective
  rw [map_sub, map_smul]
  have h1 : starGraphContinuousEquivF0 hk f = fF0 :=
    (starGraphContinuousEquivF0 hk).apply_symm_apply fF0
  have h2 : starGraphContinuousEquivF0 hk (walshGeneratorOnStarGraph hk β α ⟨f, hf⟩) =
      walshGenerator k β α ⟨fF0, hfF0⟩ := by
    change starGraphContinuousEquivF0 hk ((starGraphContinuousEquivF0 hk).symm
      (walshGenerator k β α ⟨starGraphContinuousEquivF0 hk f, hf⟩)) = _
    rw [(starGraphContinuousEquivF0 hk).apply_symm_apply]
    exact congrArg (walshGenerator k β α) (Subtype.ext h1)
  rw [h1, h2]
  exact smul_sub_walshGenerator_resolventFun hk hβ hα hsum hlam (starGraphContinuousEquivF0 hk g)

/-- **Proposition 2.3 (`\label{tgt:prop2}`)**: for `k ≥ 1` (in particular `k ≥ 2`) and parameters
`β ≥ 0`, `α_i ≥ 0` with `β + ∑ i, α_i = 1`, Walsh's sticky operator $A^{\mathrm{sp}}_q$ on
$C(K_{1,k})$ is a Feller generator. -/
theorem walshGeneratorOnStarGraph_isFellerGenerator {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    IsFellerGenerator (walshGeneratorOnStarGraph hk β α) :=
  (walshGeneratorOnStarGraph_satisfiesPositiveMaxPrinciple hk hβ hα hsum
    ).isFellerGenerator_of_dense_surjective
    (dense_walshGeneratorOnStarGraph_domain hk β α)
    ⟨1, one_pos, walshGeneratorOnStarGraph_smul_sub_surjective hk hβ hα hsum one_pos⟩

/-- The unique Feller contraction semigroup on $C(K_{1,k})$ generated by
`walshGeneratorOnStarGraph hk β α`. -/
def walshSemigroup {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    ContractionSemigroup C(StarGraph k, ℝ) :=
  (walshGeneratorOnStarGraph_isFellerGenerator hk hβ hα hsum).existsUnique.choose

theorem walshSemigroup_isPositive {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    IsPositiveSemigroup (walshSemigroup hk hβ hα hsum).toStronglyContinuousSemigroup :=
  (walshGeneratorOnStarGraph_isFellerGenerator hk hβ hα hsum).existsUnique.choose_spec.1.1

theorem walshSemigroup_generator_eq {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    (walshSemigroup hk hβ hα hsum).toStronglyContinuousSemigroup.generator =
      walshGeneratorOnStarGraph hk β α :=
  (walshGeneratorOnStarGraph_isFellerGenerator hk hβ hα hsum).existsUnique.choose_spec.1.2

theorem walshSemigroup_isConservative {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    IsConservativeSemigroup (walshSemigroup hk hβ hα hsum).toStronglyContinuousSemigroup := by
  have hgen := walshSemigroup_generator_eq hk hβ hα hsum
  have h1 : (1 : C(StarGraph k, ℝ)) ∈
      (walshSemigroup hk hβ hα hsum).toStronglyContinuousSemigroup.generator.domain := by
    rw [hgen]; exact walshGeneratorOnStarGraph_one_mem hk β α
  refine isConservativeSemigroup_of_generator_one_eq_zero h1 ?_
  rw [LinearPMap.congr_fun hgen h1 (walshGeneratorOnStarGraph_one_mem hk β α)]
  exact walshGeneratorOnStarGraph_one_eq_zero hk β α

/-- Walsh's sticky contraction semigroup transported to $\mathfrak{F}_k^0$ via
`starGraphContinuousEquivF0 hk`. -/
def walshF0Semigroup {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    ContractionSemigroup (F0Submodule k) :=
  (walshSemigroup hk hβ hα hsum).similarIsometry (starGraphContinuousEquivF0 hk)

theorem walshF0Semigroup_generator_eq {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1) :
    (walshF0Semigroup hk hβ hα hsum).toStronglyContinuousSemigroup.generator =
      walshGenerator k β α :=
  similarIsometry_generator_eq (walshSemigroup hk hβ hα hsum) (starGraphContinuousEquivF0 hk)
    (walshGenerator k β α) (walshSemigroup_generator_eq hk hβ hα hsum)

/-- Explicit formula `\eqref{sec1:3}`–`\eqref{sec1:4}` for the resolvent of `walshGenerator k β α`
at every `lam > 0`. -/
theorem resolvent_walshGenerator_eq {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {α : Fin k → ℝ}
    (hβ : 0 ≤ β) (hα : ∀ i, 0 ≤ α i) (hsum : β + ∑ i, α i = 1)
    {lam : ℝ} (hlam : 0 < lam) (g : F0Submodule k) :
    LinearPMap.resolvent (walshGenerator k β α) lam g =
      walshResolventFun hk β α hlam g := by
  have : CompleteSpace (F0Submodule k) := (isClosed_F0Submodule k).completeSpace_coe
  exact resolvent_eq_of_smul_sub_eq (walshF0Semigroup hk hβ hα hsum)
    (walshF0Semigroup_generator_eq hk hβ hα hsum) hlam
    (f := ⟨walshResolventFun hk β α hlam g,
      walshResolventFun_mem_domain hk hβ hα hsum hlam g⟩)
    (smul_sub_walshGenerator_resolventFun hk hβ hα hsum hlam g)

end Walsh

/-! ### 3. Concrete non-vacuity witnesses on $k = 2$ and $k = 3$ rays -/

section Witnesses

/-- Non-vacuity witness on $k = 3$ rays: sticky snapping-out Brownian motion with asymmetric
parameters generates a conservative Feller semigroup. -/
theorem exists_snappingOut_feller_witness_fin_three :
    ∃ (a b c : Fin 3 → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 ≤ c i) ∧
      IsFellerGenerator (snappingOutGeneratorOnRay 3 a b c) :=
  ⟨![0, 1, 2], ![1, 2, 1], ![1, 3, 2],
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num,
    snappingOutGeneratorOnRay_isFellerGenerator (by omega)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)⟩

/-- Non-vacuity witness on $k = 3$ rays: sticky Walsh spider process with $\beta = 1/4$,
$\alpha = (1/4, 1/4, 1/4)$ generates a conservative Feller semigroup. -/
theorem exists_walsh_feller_witness_fin_three :
    ∃ (β : ℝ) (α : Fin 3 → ℝ), 0 ≤ β ∧ (∀ i, 0 ≤ α i) ∧ β + ∑ i, α i = 1 ∧
      IsFellerGenerator (walshGeneratorOnStarGraph (k := 3) (by omega) β α) :=
  ⟨1 / 4, fun _ ↦ 1 / 4, by norm_num, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three],
    walshGeneratorOnStarGraph_isFellerGenerator (by omega) (by norm_num) (fun _ ↦ by norm_num)
      (by norm_num [Fin.sum_univ_three])⟩

end Witnesses

end Papers.arxiv_2406_16800
