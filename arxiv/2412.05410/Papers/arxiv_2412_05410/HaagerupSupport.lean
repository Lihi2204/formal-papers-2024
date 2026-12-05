/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Amenability
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.FreeGroup
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.HaagerupProperty
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2412_05410.MultiplierSupport

/-!
# The Haagerup Property, Haagerup Length Functions, and Non-Amenable Support Recovery

Formalization of Section 4 of Fuller--Karmakar (`arXiv:2412.05410v1`),
*"Fourier coefficients and rapid decay in reduced groupoid C*-algebras"*, together with complete
joint non-vacuity witnesses on non-amenable groupoids, under standard Lean axioms:

1. **Locally proper negative type and Haagerup properties (`IsLocallyProperNegativeType`,
   `HasGroupoidHaagerupProperty`, `HasSequentialGroupoidHaagerupProperty`)**:
   Locally proper conditionally negative definite functions $\psi \colon G \to \mathbb{R}$,
   directed-net and sequential Haagerup properties, and the equivalence of Proposition 4.3 and
   Corollary 4.4 in the $\sigma$-compact and
   second-countable regimes.
2. **Gromov product positivity and Haagerup length functions (`gromovProduct_posSemidef`,
   `locallyProperNegativeType_sqrt_isLengthFunction`)**:
   Every normalized conditionally negative definite function produces positive semidefinite
   Gromov product matrices $[\psi(\gamma_i) + \psi(\gamma_j) - \psi(\gamma_i \gamma_j^{-1})]$,
   so $L = \sqrt{\psi}$ is a continuous length function on $G$.
3. **Open-support recovery for Haagerup rapid decay
   (`locallyProperNegativeType_rapidDecay_openSupport_approx`,
   `haagerup_rapidDecay_openSupport_approx`,
   `exists_locallyProperNegativeType_rapidDecay_openSupport_approx`,
   `locallyProperNegativeType_rapidDecay_prod_openSupport_approx`)**:
   If $\Sigma \to G$ has the rapid decay property with respect to $L = \sqrt{\psi}$, then every
   $a \in C_r^*(\Sigma; G)$ belongs to $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where
   $U = \mathrm{supp}(a)$, with product permanence $G \times H$ for compact étale $H$.
4. **Joint non-vacuity on non-amenable groupoids**:
   Full verification of every hypothesis of Theorems 3.13, 4.6, and 4.7 on the non-amenable
   free group groupoid $\mathbb{F}_2$ (`SingleObj (FreeGroup (Fin 2))`) and the non-discrete,
   non-amenable product groupoid $\mathbb{F}_2 \times \mathbb{N}^+$ (`Discrete (OnePoint ℕ)`).
-/

public section

open scoped Topology InnerProductSpace ComplexOrder
open Filter CategoryTheory Topology

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

/-! ### Locally Proper Negative Type and Haagerup Properties (Defs 4.1–4.2, Prop 4.3, Cor 4.4) -/

section HaagerupDefinitionsAndEquivalences

/-- A *locally proper negative type* function on a locally compact Hausdorff étale groupoid $G$:
a continuous, normalized ($\psi|_{G^{(0)}} = 0$), symmetric, conditionally negative definite
function $\psi \colon G \to \mathbb{R}$ such that $(\psi, r, s) \colon G \to \mathbb{R} \times
G^{(0)} \times G^{(0)}$ is proper (Definition 4.1 of Fuller--Karmakar). -/
abbrev IsLocallyProperNegativeType {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (ψ : Quiver.Total G → ℝ) : Prop :=
  CStarAlgebra.EtaleGroupoid.IsLocallyProperNegativeType ψ

/-- The *Haagerup property* for a locally compact étale groupoid $G$: existence of a directed net
of normalized locally $C_0$ positive-definite functions converging uniformly to $1$ on compact
subsets of $G$ (Definition 4.2 of Fuller--Karmakar). -/
abbrev HasGroupoidHaagerupProperty (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  CStarAlgebra.EtaleGroupoid.HasGroupoidHaagerupProperty G

/-- The *sequential Haagerup property* for a locally compact étale groupoid $G$: existence of a
sequence of normalized locally $C_0$ positive-definite functions converging uniformly to $1$ on
compact subsets of $G$ (Definition 4.2 of Fuller--Karmakar). -/
abbrev HasSequentialGroupoidHaagerupProperty (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop :=
  CStarAlgebra.EtaleGroupoid.HasSequentialGroupoidHaagerupProperty G

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
/-- **Proposition 4.3 (`prop: HAP equivalence`, `(i) => (ii)`)**: if $G$ admits a non-zero locally
proper negative type function, then $G$ has the sequential Haagerup property. -/
theorem exists_ne_zero_locallyProperNegativeType_imp_sequentialHaagerup
    (h : ∃ ψ : Quiver.Total G → ℝ, ψ ≠ 0 ∧ IsLocallyProperNegativeType ψ) :
    HasSequentialGroupoidHaagerupProperty G :=
  let ⟨_, _, hψ⟩ := h
  hψ.hasSequentialGroupoidHaagerupProperty

/-- **Proposition 4.3 (`prop: HAP equivalence`, $\sigma$-compact equivalence with `ψ ≠ 0`)**:
on a $\sigma$-compact locally compact Hausdorff étale groupoid $G$ with $G^{(0)} \neq G$,
existence of a non-zero locally proper negative type function is equivalent to the sequential
Haagerup property. -/
theorem sequentialHaagerup_iff_exists_ne_zero_locallyProperNegativeType
    [SigmaCompactSpace (Quiver.Total G)]
    (hne : Set.range (gunit : G → Quiver.Total G) ≠ Set.univ) :
    (∃ ψ : Quiver.Total G → ℝ, ψ ≠ 0 ∧ IsLocallyProperNegativeType ψ) ↔
      HasSequentialGroupoidHaagerupProperty G := by
  constructor
  · exact exists_ne_zero_locallyProperNegativeType_imp_sequentialHaagerup
  · intro hseq
    obtain ⟨ψ, hψ, hne0⟩ :=
      CStarAlgebra.EtaleGroupoid.exists_ne_zero_isLocallyProperNegativeType
        (CStarAlgebra.EtaleGroupoid.haagerup_iff_locallyProperNegativeType.mp hseq) hne
    exact ⟨ψ, hne0, hψ⟩

/-- On a $\sigma$-compact locally compact Hausdorff étale groupoid $G$, the Haagerup property
holds if and only if $G$ admits a locally proper negative type function. -/
theorem haagerup_iff_locallyProperNegativeType [SigmaCompactSpace (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔
      ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ :=
  CStarAlgebra.EtaleGroupoid.hasGroupoidHaagerupProperty_iff_locallyProperNegativeType

/-- **Corollary 4.4**: on a second-countable locally compact Hausdorff étale groupoid $G$ with
$G^{(0)} \neq G$, existence of a non-zero locally proper negative type function is equivalent to
the sequential Haagerup property. -/
theorem secondCountable_sequentialHaagerup_iff_exists_ne_zero_locallyProperNegativeType
    [SecondCountableTopology (Quiver.Total G)]
    (hne : Set.range (gunit : G → Quiver.Total G) ≠ Set.univ) :
    (∃ ψ : Quiver.Total G → ℝ, ψ ≠ 0 ∧ IsLocallyProperNegativeType ψ) ↔
      HasSequentialGroupoidHaagerupProperty G :=
  sequentialHaagerup_iff_exists_ne_zero_locallyProperNegativeType hne

/-- **Corollary 4.4 (net formulation)**: on a second-countable locally compact Hausdorff étale
groupoid $G$, the Haagerup property holds if and only if $G$ admits a locally proper negative type
function. -/
theorem secondCountable_haagerup_iff_locallyProperNegativeType
    [SecondCountableTopology (Quiver.Total G)] :
    HasGroupoidHaagerupProperty G ↔
      ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ :=
  haagerup_iff_locallyProperNegativeType

end HaagerupDefinitionsAndEquivalences

/-- **Counterexample to Proposition 4.3 (`(ii) => (i)`) and Corollary 4.4 (`⇐`)** when
$G = G^{(0)}$: the one-object trivial groupoid `SingleObj Unit` is locally compact, Hausdorff,
second-countable, $\sigma$-compact, and étale, and satisfies
`HasSequentialGroupoidHaagerupProperty`, yet every locally proper negative type function vanishes
identically (`ψ = 0`). -/
theorem singleObj_unit_sequentialHaagerup_and_no_ne_zero_locallyProperNegativeType :
    let G := SingleObj Unit
    IsEtaleGroupoid G ∧
    T2Space (Quiver.Total G) ∧
    LocallyCompactSpace (Quiver.Total G) ∧
    SecondCountableTopology (Quiver.Total G) ∧
    SigmaCompactSpace (Quiver.Total G) ∧
    HasSequentialGroupoidHaagerupProperty G ∧
    ¬ ∃ ψ : Quiver.Total G → ℝ, ψ ≠ 0 ∧ IsLocallyProperNegativeType ψ := by
  let G := SingleObj Unit
  let ah := TauCeti.OneObjectGroupoid.arrowHomeomorph Unit
  have : T2Space (Quiver.Total G) := ah.symm.t2Space
  have : CompactSpace (Quiver.Total G) := ah.symm.compactSpace
  have : SecondCountableTopology (Quiver.Total G) := ah.secondCountableTopology
  have hψ0 : IsLocallyProperNegativeType (0 : Quiver.Total G → ℝ) :=
    { continuous := continuous_const
      unit_zero := fun _ ↦ rfl
      cnd :=
        { symm := fun _ ↦ rfl
          cnd := fun _ _ _ _ _ ↦ by simp }
      locallyProper := by
        rw [isProperMap_iff_isCompact_preimage]
        exact ⟨continuous_const.prodMk (continuous_source.prodMk continuous_target),
          fun _ hCc ↦ (hCc.isClosed.preimage
            (continuous_const.prodMk (continuous_source.prodMk continuous_target))).isCompact⟩ }
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hψ0.hasSequentialGroupoidHaagerupProperty, ?_⟩
  rintro ⟨ψ, _, hψ⟩
  apply ‹ψ ≠ 0›
  funext γ
  obtain ⟨l, r, h⟩ := γ
  obtain rfl : l = SingleObj.star Unit := Subsingleton.elim _ _
  obtain rfl : r = SingleObj.star Unit := Subsingleton.elim _ _
  have h1 : h = 𝟙 (SingleObj.star Unit) := Subsingleton.elim (α := Unit) h ()
  rw [h1]
  exact hψ.unit_zero (SingleObj.star Unit)

/-! ### Gromov Product Positivity and Haagerup Length Functions (Lemma 4.5 & Theorem 4.6) -/

section HaagerupLengthFunction

variable {G : Type*} [Category G] [IsGroupoid G]

private lemma gmul_gunit_ginv_gunit_eq (x : G) :
    gmul (gunit x) (ginv (gunit x)) (by rw [ginv_right, gunit_left]) = gunit x := by
  simp [gmul_def, ginv_def, gunit_def]

/-- **Lemma 4.5 of Fuller--Karmakar (`ndl`)**: for any normalized conditionally negative definite
function $\psi \colon G \to \mathbb{R}$ (in particular, any locally proper negative type
function), $x \in G^{(0)}$, and $\gamma_1, \dots, \gamma_n \in G_x$, the Gromov product matrix
$[\psi(\gamma_i) + \psi(\gamma_j) - \psi(\gamma_i \gamma_j^{-1})]_{1 \le i,j \le n}$ is
positive semidefinite. -/
theorem gromovProduct_posSemidef {ψ : Quiver.Total G → ℝ}
    (hψ : IsGroupoidConditionallyNegDef ψ) (hunit : ∀ x : G, ψ (gunit x) = 0)
    (x : G) (n : ℕ) (γ : Fin n → SourceFiber G x) :
    Matrix.PosSemidef fun i j : Fin n ↦
      ψ (γ i).1 + ψ (γ j).1 -
        ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])) := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩
  · ext i j
    change star (ψ (γ j).1 + ψ (γ i).1 -
        ψ (gmul (γ j).1 (ginv (γ i).1) (by rw [ginv_right, (γ j).2, (γ i).2]))) =
      ψ (γ i).1 + ψ (γ j).1 -
        ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))
    have hinv : ginv (gmul (γ j).1 (ginv (γ i).1) (by rw [ginv_right, (γ j).2, (γ i).2])) =
        gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]) :=
      (ginv_gmul (γ j).1 (ginv (γ i).1) _).trans (gmul_congr (ginv_ginv (γ i).1) rfl _ _)
    rw [star_trivial, ← hinv, hψ.symm]
    ring
  let γ_ext : Fin (n + 1) → SourceFiber G x := Fin.cases ⟨gunit x, gunit_left x⟩ γ
  let c_ext : Fin (n + 1) → ℝ := Fin.cases (-∑ i : Fin n, c i) c
  have hc_sum : ∑ k : Fin (n + 1), c_ext k = 0 := by
    rw [Fin.sum_univ_succ]
    simp [c_ext]
  have hcnd := hψ.cnd x (n + 1) γ_ext c_ext hc_sum
  have h00 := gmul_gunit_ginv_gunit_eq x
  have h0j : ∀ j : Fin n,
      ψ (gmul (gunit x) (ginv (γ j).1) (by rw [ginv_right, gunit_left, (γ j).2])) =
        ψ (γ j).1 := fun j ↦ by
    rw [gunit_gmul (ginv (γ j).1) (by rw [ginv_right, (γ j).2]), hψ.symm]
  have hi0 : ∀ i : Fin n,
      ψ (gmul (γ i).1 (ginv (gunit x)) (by rw [ginv_right, (γ i).2, gunit_left])) =
        ψ (γ i).1 := fun i ↦ by
    have harg : gmul (γ i).1 (ginv (gunit x)) (by rw [ginv_right, (γ i).2, gunit_left]) =
        (γ i).1 := by
      calc gmul (γ i).1 (ginv (gunit x)) (by rw [ginv_right, (γ i).2, gunit_left])
          = gmul (γ i).1 (gunit x) (by rw [gunit_right]; exact (γ i).2) :=
            gmul_congr rfl (ginv_gunit x) _ _
        _ = (γ i).1 := gmul_gunit (γ i).1 (γ i).2
    rw [harg]
  have hexpand :
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        c_ext p * c_ext q *
          ψ (gmul (γ_ext p).1 (ginv (γ_ext q).1)
            (by rw [ginv_right, (γ_ext p).2, (γ_ext q).2])) =
      -∑ i : Fin n, ∑ j : Fin n,
        c i * c j *
          (ψ (γ i).1 + ψ (γ j).1 -
            ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))) := by
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, γ_ext, c_ext, h00, hunit x, h0j, hi0,
      mul_zero, zero_add]
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j : Fin n, (-∑ i : Fin n, c i) * c j * ψ (γ j).1 =
        -∑ i : Fin n, ∑ j : Fin n, c i * c j * ψ (γ j).1 := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hs2 : ∑ i : Fin n, c i * (-∑ j : Fin n, c j) * ψ (γ i).1 =
        -∑ i : Fin n, ∑ j : Fin n, c i * c j * ψ (γ i).1 := by
      simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [hs1, hs2]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hexpand] at hcnd
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hmul_assoc : ∑ i : Fin n, ∑ j : Fin n,
        c i * ((ψ (γ i).1 + ψ (γ j).1 -
          ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))) * c j) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * c j *
          (ψ (γ i).1 + ψ (γ j).1 -
            ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul_assoc]
  linarith

/-- **Theorem 4.6 of Fuller--Karmakar (`thm: neg to length`)**: if $\psi \colon G \to \mathbb{R}$
is a normalized conditionally negative definite function on a groupoid $G$ (in particular, a
locally proper negative type function), then $L := \sqrt{\psi}$ is a length function on $G$. -/
theorem locallyProperNegativeType_sqrt_isLengthFunction {ψ : Quiver.Total G → ℝ}
    (hψ : IsGroupoidConditionallyNegDef ψ) (hunit : ∀ x : G, ψ (gunit x) = 0) :
    IsLengthFunction (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)) where
  nonneg _ := Real.sqrt_nonneg _
  unit_zero x := by simp [hunit x]
  symm γ := by simp [hψ.symm γ]
  subadd α β h := by
    let x := α.left
    let γ₁ : SourceFiber G x := ⟨α, rfl⟩
    let γ₂ : SourceFiber G x := ⟨ginv β, by rw [ginv_left]; exact h.symm⟩
    have hprod : gmul γ₁.1 (ginv γ₂.1) (by rw [ginv_right, γ₁.2, γ₂.2]) = gmul α β h := by
      dsimp [γ₁, γ₂]
      exact gmul_congr rfl (ginv_ginv β) _ _
    have hpsd := gromovProduct_posSemidef hψ hunit x 2 ![γ₁, γ₂]
    have hquad := fun c₀ c₁ : ℝ ↦
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![c₀, c₁]
    have hq_simp : ∀ c₀ c₁ : ℝ,
        0 ≤ 2 * ψ α * c₀ ^ 2 + 2 * (ψ α + ψ β - ψ (gmul α β h)) * c₀ * c₁ +
          2 * ψ β * c₁ ^ 2 := fun c₀ c₁ ↦ by
      have hq := hquad c₀ c₁
      have h00 : gmul γ₁.1 (ginv γ₁.1) (by rw [ginv_right]) = gunit γ₁.1.right :=
        gmul_ginv_cancel γ₁.1
      have h11 : gmul γ₂.1 (ginv γ₂.1) (by rw [ginv_right]) = gunit γ₂.1.right :=
        gmul_ginv_cancel γ₂.1
      have h10 : gmul γ₂.1 (ginv γ₁.1) (by rw [ginv_right, γ₂.2, γ₁.2]) =
          ginv (gmul α β h) := by
        rw [← hprod]
        exact ((ginv_gmul γ₁.1 (ginv γ₂.1) _).trans
          (gmul_congr (ginv_ginv γ₂.1) rfl _ _)).symm
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, hprod, h10, hunit,
        hψ.symm (gmul α β h)] at hq
      have hψγ₁ : ψ γ₁.1 = ψ α := rfl
      have hψγ₂ : ψ γ₂.1 = ψ β := hψ.symm β
      rw [hψγ₁, hψγ₂] at hq
      linarith
    have hα0 : 0 ≤ ψ α := hψ.nonneg hunit α
    have hβ0 : 0 ≤ ψ β := hψ.nonneg hunit β
    set a := Real.sqrt (ψ α)
    set b := Real.sqrt (ψ β)
    have ha2 : a ^ 2 = ψ α := Real.sq_sqrt hα0
    have hb2 : b ^ 2 = ψ β := Real.sq_sqrt hβ0
    have hab_bound : ψ (gmul α β h) ≤ (a + b) ^ 2 := by
      by_cases ha0 : a = 0
      · have hψα0 : ψ α = 0 := by rw [← ha2, ha0]; ring
        have hq := fun t : ℝ ↦ hq_simp t 1
        rw [hψα0] at hq
        by_contra hlt
        push Not at hlt
        have hdiff_ne : ψ β - ψ (gmul α β h) ≠ 0 := by
          linarith [show (a + b) ^ 2 = ψ β by rw [ha0, zero_add, hb2]]
        have hbad := hq (-(ψ β + 1) / (ψ β - ψ (gmul α β h)))
        have hcancel : 2 * (0 + ψ β - ψ (gmul α β h)) *
              (-(ψ β + 1) / (ψ β - ψ (gmul α β h))) * 1 + 2 * ψ β * 1 ^ 2 = -2 := by
          rw [zero_add]
          field_simp [hdiff_ne]
          ring
        linarith
      · by_cases hb0 : b = 0
        · have hψβ0 : ψ β = 0 := by rw [← hb2, hb0]; ring
          have hq := fun t : ℝ ↦ hq_simp 1 t
          rw [hψβ0] at hq
          by_contra hlt
          push Not at hlt
          have hdiff_ne : ψ α - ψ (gmul α β h) ≠ 0 := by
            linarith [show (a + b) ^ 2 = ψ α by rw [hb0, add_zero, ha2]]
          have hbad := hq (-(ψ α + 1) / (ψ α - ψ (gmul α β h)))
          have hcancel : 2 * ψ α * 1 ^ 2 + 2 * (ψ α + 0 - ψ (gmul α β h)) * 1 *
                (-(ψ α + 1) / (ψ α - ψ (gmul α β h))) +
              2 * 0 * (-(ψ α + 1) / (ψ α - ψ (gmul α β h))) ^ 2 = -2 := by
            rw [add_zero]
            field_simp [hdiff_ne]
            ring
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
          have hq := hq_simp b a
          rw [← ha2, ← hb2] at hq
          have hfac : 2 * a ^ 2 * b ^ 2 + 2 * (a ^ 2 + b ^ 2 - ψ (gmul α β h)) * b * a +
              2 * b ^ 2 * a ^ 2 = 2 * a * b * ((a + b) ^ 2 - ψ (gmul α β h)) := by ring
          rw [hfac] at hq
          by_contra hlt
          push Not at hlt
          have hneg : 2 * a * b * ((a + b) ^ 2 - ψ (gmul α β h)) < 0 :=
            mul_neg_of_pos_of_neg (by positivity) (by linarith)
          linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hab_bound⟩

/-- Continuity of the induced Haagerup length function $L = \sqrt{\psi}$. -/
theorem continuous_sqrt_locallyProperNegativeType [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] {ψ : Quiver.Total G → ℝ}
    (hψ : IsLocallyProperNegativeType ψ) :
    Continuous (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)) :=
  hψ.continuous.sqrt

end HaagerupLengthFunction

/-! ### Main Support Recovery Theorems and Compact-Product Permanence (Theorem 4.7) -/

section MainTheorem

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

/-- **Theorem 4.7 of Fuller--Karmakar (`thm: main`, locally proper negative type formulation)**:
if $\psi$ is a locally proper negative type function on $G$ and $\Sigma \to G$ has the rapid decay
property with respect to the Haagerup length function $L = \sqrt{\psi}$, then every
$a \in C_r^*(\Sigma; G)$ belongs to $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where
$U = \mathrm{supp}(a)$. -/
theorem locallyProperNegativeType_rapidDecay_openSupport_approx {E : Twist G}
    {ψ : Quiver.Total G → ℝ} (hψ : IsLocallyProperNegativeType ψ)
    (hrd : HasRapidDecay E (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)))
    (a : ReducedGroupoidCStar E) :
    a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  let L : Quiver.Total G → ℝ := fun γ ↦ Real.sqrt (ψ γ)
  have hL : IsLengthFunction L :=
    locallyProperNegativeType_sqrt_isLengthFunction hψ.cnd hψ.unit_zero
  have hLcont : Continuous L := continuous_sqrt_locallyProperNegativeType hψ
  let k : ℕ → Quiver.Total G → ℂ := fun n γ ↦
    (Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) : ℂ)
  have hkpd : ∀ n : ℕ, IsGroupoidPositiveDefinite (k n) := fun n ↦
    isGroupoidPositiveDefinite_exp_neg hψ.cnd (by positivity)
  have hkcont : ∀ n : ℕ, Continuous (k n) := fun n ↦
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hψ.continuous))
  have hkbdd : ∀ (n : ℕ) (γ : Quiver.Total G), ‖k n γ‖ ≤ 1 := fun n γ ↦ by
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    nlinarith [hψ.cnd.nonneg hψ.unit_zero γ, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hunif : ∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K :=
    exp_neg_tendstoUniformlyOn_one (hψ.cnd.nonneg hψ.unit_zero) hψ.continuous
  have hsqrt_le_two : ∀ γ : Quiver.Total G, 1 + L γ ≤ 2 * (1 + ψ γ) := fun γ ↦ by
    have h0 : 0 ≤ ψ γ := hψ.cnd.nonneg hψ.unit_zero γ
    have hsq : Real.sqrt (ψ γ) ≤ 1 + ψ γ := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    dsimp [L]
    linarith
  have hsch_sub : ∀ (p : ℕ) (u : VanishingAtInfinitySection E),
      u ∈ SchwartzSobolevSpace E ψ p → u ∈ SchwartzSobolevSpace E L p := by
    intro p u hu
    have hpt : ∀ (v : VanishingAtInfinitySection E) (γ : Quiver.Total G),
        ‖v γ‖ ^ 2 * (1 + L γ) ^ (2 * p) ≤ 2 ^ (2 * p) * (‖v γ‖ ^ 2 * (1 + ψ γ) ^ (2 * p)) :=
      fun v γ ↦ by
        have hw : (1 + L γ) ^ (2 * p) ≤ 2 ^ (2 * p) * (1 + ψ γ) ^ (2 * p) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith [hL.nonneg γ]) (hsqrt_le_two γ) _
        calc ‖v γ‖ ^ 2 * (1 + L γ) ^ (2 * p)
            ≤ ‖v γ‖ ^ 2 * (2 ^ (2 * p) * (1 + ψ γ) ^ (2 * p)) :=
              mul_le_mul_of_nonneg_left hw (sq_nonneg _)
          _ = 2 ^ (2 * p) * (‖v γ‖ ^ 2 * (1 + ψ γ) ^ (2 * p)) := by ring
    have hfin_L : ∀ v : VanishingAtInfinitySection E,
        HasFiniteSchwartzNorm E ψ p v →
        HasFiniteSchwartzNorm E L p v ∧
          CStarAlgebra.EtaleGroupoid.schwartzNorm E L p v ≤
            2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v := fun v hv ↦ by
      have hs_sum : ∀ x : G,
          Summable fun η : SourceFiber G x ↦ ‖v η.1‖ ^ 2 * (1 + L η.1) ^ (2 * p) := fun x ↦
        Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
          (fun η ↦ hpt v η.1) ((hv.1 x).mul_left (2 ^ (2 * p)))
      have hr_sum : ∀ x : G,
          Summable fun α : RangeFiber G x ↦ ‖v α.1‖ ^ 2 * (1 + L α.1) ^ (2 * p) := fun x ↦
        Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
          (fun α ↦ hpt v α.1) ((hv.2.1 x).mul_left (2 ^ (2 * p)))
      have hfib : ∀ x : G,
          schwartzFiberNorm E L p v x ≤ 2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v :=
        fun x ↦ by
          have hs : schwartzSourceSum E L p v x ≤ 2 ^ (2 * p) * schwartzSourceSum E ψ p v x := by
            rw [schwartzSourceSum_def, schwartzSourceSum_def, ← tsum_mul_left]
            exact (hs_sum x).tsum_le_tsum (fun η ↦ hpt v η.1) ((hv.1 x).mul_left (2 ^ (2 * p)))
          have hr : schwartzRangeSum E L p v x ≤ 2 ^ (2 * p) * schwartzRangeSum E ψ p v x := by
            rw [schwartzRangeSum_def, schwartzRangeSum_def, ← tsum_mul_left]
            exact (hr_sum x).tsum_le_tsum (fun α ↦ hpt v α.1) ((hv.2.1 x).mul_left (2 ^ (2 * p)))
          have hx := schwartzFiberNorm_le_schwartzNorm hv x
          rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hx ⊢
          refine ⟨mul_nonneg (by positivity) (schwartzNorm_nonneg _ _ _ _), max_le ?_ ?_⟩
          · calc schwartzSourceSum E L p v x
                ≤ 2 ^ (2 * p) * schwartzSourceSum E ψ p v x := hs
              _ ≤ 2 ^ (2 * p) * max (schwartzSourceSum E ψ p v x)
                    (schwartzRangeSum E ψ p v x) :=
                  mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
              _ ≤ 2 ^ (2 * p) * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v ^ 2 :=
                  mul_le_mul_of_nonneg_left hx.2 (by positivity)
              _ = (2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v) ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm p 2]
          · calc schwartzRangeSum E L p v x
                ≤ 2 ^ (2 * p) * schwartzRangeSum E ψ p v x := hr
              _ ≤ 2 ^ (2 * p) * max (schwartzSourceSum E ψ p v x)
                    (schwartzRangeSum E ψ p v x) :=
                  mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
              _ ≤ 2 ^ (2 * p) * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v ^ 2 :=
                  mul_le_mul_of_nonneg_left hx.2 (by positivity)
              _ = (2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v) ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm p 2]
      refine ⟨⟨hs_sum, hr_sum, ⟨(2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p v) ^ 2,
        ?_⟩⟩, schwartzNorm_le_of_forall_fiberNorm_le
          (mul_nonneg (by positivity) (schwartzNorm_nonneg _ _ _ _)) hfib⟩
      rintro _ ⟨x, rfl⟩
      have hx := hfib x
      rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hx
      exact hx.2
    rw [schwartzSobolevSpace_def, mem_schwartzSobolevSpace_iff] at hu ⊢
    refine ⟨(hfin_L u hu.1).1, fun ε hε ↦ ?_⟩
    obtain ⟨g, hg⟩ := hu.2 (ε / (2 ^ p)) (by positivity)
    refine ⟨g, ?_⟩
    have hdiff := hfin_L (u - g.toVanishingAtInfinitySection)
      (hasFiniteSchwartzNorm_sub hu.1 (g.hasFiniteSchwartzNorm hψ.continuous p))
    calc CStarAlgebra.EtaleGroupoid.schwartzNorm E L p (u - g.toVanishingAtInfinitySection)
        ≤ 2 ^ p * CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p
            (u - g.toVanishingAtInfinitySection) := hdiff.2
      _ < 2 ^ p * (ε / (2 ^ p)) := mul_lt_mul_of_pos_left hg (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hmem_clos : ∀ n : ℕ,
      schurMultiplier E (k n) (hkpd n) (hkcont n) ⟨1, hkbdd n⟩ a ∈
        closure (sectionsSupportedIn E (openSupport a)) := fun n ↦ by
    let a_n := schurMultiplier E (k n) (hkpd n) (hkcont n) ⟨1, hkbdd n⟩ a
    have hsch : fourierCoeff a_n ∈ SchwartzSpace E L := by
      rw [schwartzSpace_def, mem_schwartzSpace_iff]
      intro p
      exact hsch_sub p _ (exp_schurMultiplier_mem_schwartzSobolev hψ.cnd hψ.continuous
        hψ.unit_zero (by positivity) p a)
    have hsupp_sub : openSupport a_n ⊆ openSupport a := fun γ hγ ha0 ↦ by
      rw [mem_openSupport_iff, show a_n = schurMultiplier E (k n) (hkpd n) (hkcont n)
        ⟨1, hkbdd n⟩ a from rfl, fourierCoeff_schurMultiplier,
        VanishingAtInfinitySection.smulFun_apply, ha0, smul_zero] at hγ
      exact hγ rfl
    exact closure_mono (sectionsSupportedIn_mono hsupp_sub)
      (rapidDecay_schwartzSpace_openSupport_approx hL hLcont hrd hsch)
  exact isClosed_closure.mem_of_tendsto
    (schurMultiplier_net_tendsto E k hkpd hkcont hkbdd hunif a)
    (Filter.Eventually.of_forall hmem_clos)

/-- **Theorem 4.7 of Fuller--Karmakar (`thm: main`, Haagerup-length existential form)**:
if $G$ admits a locally proper negative type function $\psi$ (equivalently, on a
second-countable locally compact Hausdorff étale groupoid, $G$ satisfies the Haagerup property by
Corollary 4.4) such that $\Sigma \to G$ has the rapid decay property with respect to the induced
Haagerup length function $L = \sqrt{\psi}$, then $G$ satisfies the Haagerup property and every
$a \in C_r^*(\Sigma; G)$ belongs to $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where
$U = \mathrm{supp}(a)$. -/
theorem haagerup_rapidDecay_openSupport_approx {E : Twist G}
    (h : ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ ∧
      HasRapidDecay E (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)))
    (a : ReducedGroupoidCStar E) :
    HasGroupoidHaagerupProperty G ∧
      a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  obtain ⟨ψ, hψ, hrd⟩ := h
  exact ⟨hψ.hasSequentialGroupoidHaagerupProperty.hasGroupoidHaagerupProperty,
    locallyProperNegativeType_rapidDecay_openSupport_approx hψ hrd a⟩

/-- **Theorem 4.7 of Fuller--Karmakar (`thm: main`, non-zero existential form)**:
if $G$ admits a non-zero locally proper negative type function $\psi$ such that $\Sigma \to G$
has the rapid decay property with respect to the Haagerup length function $L = \sqrt{\psi}$,
then $G$ satisfies the Haagerup property and every $a \in C_r^*(\Sigma; G)$ belongs to
$\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where $U = \mathrm{supp}(a)$. -/
theorem exists_locallyProperNegativeType_rapidDecay_openSupport_approx {E : Twist G}
    (h : ∃ ψ : Quiver.Total G → ℝ, IsLocallyProperNegativeType ψ ∧ ψ ≠ 0 ∧
      HasRapidDecay E (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)))
    (a : ReducedGroupoidCStar E) :
    HasGroupoidHaagerupProperty G ∧
      a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  obtain ⟨ψ, hψ, _, hrd⟩ := h
  exact haagerup_rapidDecay_openSupport_approx ⟨ψ, hψ, hrd⟩ a

/-- **Product permanence for Theorem 4.7 (`main.tex:843`)**: if $G$ admits a locally proper
negative type function $\psi$ such that $G$ has the rapid decay property with respect to
$L = \sqrt{\psi}$, and $H$ is a compact Hausdorff étale groupoid, then for every twist $E'$
over $G \times H$ every $a \in C_r^*(E'; G \times H)$ lies in
$\overline{C_c(E'|_U; U)}^{\|\cdot\|_r}$ where $U = \mathrm{supp}(a)$. -/
theorem locallyProperNegativeType_rapidDecay_prod_openSupport_approx
    {H : Type*} [Category H] [IsGroupoid H] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total H)] [IsEtaleGroupoid H] [T2Space (Quiver.Total H)]
    [CompactSpace (Quiver.Total H)] [LocallyCompactSpace (Quiver.Total (G × H))]
    {ψ : Quiver.Total G → ℝ} (hψ : IsLocallyProperNegativeType ψ)
    (hrd : HasRapidDecay (Twist.trivial G) (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)))
    (E' : Twist (G × H)) (a : ReducedGroupoidCStar E') :
    a ∈ closure (sectionsSupportedIn E' (openSupport a)) := by
  have : T2Space (Quiver.Total (G × H)) :=
    (TauCeti.totalProdHomeomorph G H).symm.t2Space
  let ψ_prod : Quiver.Total (G × H) → ℝ := fun q ↦ ψ ⟨q.left.1, q.right.1, q.hom.1⟩
  have hψ_prod : IsLocallyProperNegativeType ψ_prod := isLocallyProperNegativeType_fst hψ
  have hrd_prod : HasRapidDecay E' (fun q : Quiver.Total (G × H) ↦ Real.sqrt (ψ_prod q)) :=
    hasRapidDecay_prod_of_compactSpace (continuous_sqrt_locallyProperNegativeType hψ) hrd E'
  exact locallyProperNegativeType_rapidDecay_openSupport_approx hψ_prod hrd_prod a

end MainTheorem

/-! ### Joint Non-Vacuity on Non-Amenable Intended Domains ($\mathbb{F}_2$ and Product) -/

section NonVacuityWitnesses

private noncomputable def fgTrivialLift {K : Type*} [Category K] [IsGroupoid K]
    [TopologicalSpace K] [TopologicalSpace (Quiver.Total K)] [IsEtaleGroupoid K]
    [T2Space (Quiver.Total K)] [LocallyCompactSpace (Quiver.Total K)]
    (γ : Quiver.Total K) : (Twist.trivial K).Fiber γ :=
  ⟨(1, γ), rfl⟩

private lemma norm_coord_fgTrivialLift {K : Type*} [Category K] [IsGroupoid K]
    [TopologicalSpace K] [TopologicalSpace (Quiver.Total K)] [IsEtaleGroupoid K]
    [T2Space (Quiver.Total K)] [LocallyCompactSpace (Quiver.Total K)]
    (γ : Quiver.Total K) (v : LineFiber (Twist.trivial K) γ) :
    ‖LineFiber.coord (fgTrivialLift γ) v‖ = ‖v‖ := by
  conv_rhs => rw [← LineFiber.mk_coord (fgTrivialLift γ) v, LineFiber.norm_mk]

private lemma fgTrivialCoord_eq_zero_iff {K : Type*} [Category K] [IsGroupoid K]
    [TopologicalSpace K] [TopologicalSpace (Quiver.Total K)] [IsEtaleGroupoid K]
    [T2Space (Quiver.Total K)] [LocallyCompactSpace (Quiver.Total K)]
    (f : ∀ γ : Quiver.Total K, LineFiber (Twist.trivial K) γ) (γ : Quiver.Total K) :
    LineFiber.coord (fgTrivialLift γ) (f γ) = 0 ↔ f γ = 0 := by
  rw [← norm_eq_zero, norm_coord_fgTrivialLift, norm_eq_zero]

private lemma freeGroup_secondCountable {α : Type*} [Finite α]
    [TopologicalSpace (FreeGroup α)] [DiscreteTopology (FreeGroup α)] :
    SecondCountableTopology (FreeGroup α) :=
  let _ : ∀ n : ℕ, SecondCountableTopology {g : FreeGroup α | FreeGroup.wordLength g ≤ n} :=
    fun n ↦ let _ := (FreeGroup.finite_wordLength_le (α := α) n).to_subtype; inferInstance
  TopologicalSpace.secondCountableTopology_of_countable_cover (α := FreeGroup α)
    (U := fun n : ℕ ↦ {g : FreeGroup α | FreeGroup.wordLength g ≤ n})
    (fun _ ↦ isOpen_discrete _)
    (Set.eq_univ_iff_forall.mpr fun g ↦
      Set.mem_iUnion.mpr ⟨FreeGroup.wordLength g, (le_rfl : FreeGroup.wordLength g ≤ _)⟩)

private lemma discrete_locallyCompactSpace {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] : LocallyCompactSpace α :=
  ⟨fun x _ hn ↦ ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

private lemma singleObj_t2Space {α : Type*} [TopologicalSpace α] [T2Space α] :
    T2Space (Quiver.Total (SingleObj α)) :=
  (TauCeti.OneObjectGroupoid.arrowHomeomorph α).symm.t2Space

private lemma singleObj_locallyCompactSpace {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] :
    LocallyCompactSpace (Quiver.Total (SingleObj α)) :=
  let _ : LocallyCompactSpace α := discrete_locallyCompactSpace
  (TauCeti.OneObjectGroupoid.arrowHomeomorph α).isClosedEmbedding.locallyCompactSpace

private lemma singleObj_discreteTopology {α : Type*} [TopologicalSpace α] [DiscreteTopology α] :
    DiscreteTopology (Quiver.Total (SingleObj α)) :=
  (TauCeti.OneObjectGroupoid.arrowHomeomorph α).discreteTopology_iff.mpr inferInstance

/-- **Intended-domain non-vacuity on $\mathbb{F}_2$ (part 1)**: the non-amenable discrete groupoid
`SingleObj (FreeGroup (Fin 2))` is locally compact, Hausdorff, second-countable, and étale, has
the Haagerup property, is not topologically amenable, and carries the non-zero locally proper
negative type and conditionally negative definite length function $\psi(g) = |g|$, together with
the Haagerup length function $\sqrt{|g|}$. -/
theorem freeGroupFinTwoWordLength_isLocallyProperNegativeType_and_cnd
    (tFG : TopologicalSpace (FreeGroup (Fin 2)))
    (htg : @IsTopologicalGroup (FreeGroup (Fin 2)) tFG _)
    (hdisc : @DiscreteTopology (FreeGroup (Fin 2)) tFG) :
    let _ := tFG; let _ := htg; let _ := hdisc
    let G := SingleObj (FreeGroup (Fin 2))
    let ψ : Quiver.Total G → ℝ := fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
    IsEtaleGroupoid G ∧ ¬ IsTopologicallyAmenable G ∧ HasGroupoidHaagerupProperty G ∧
      IsLocallyProperNegativeType ψ ∧ ψ ≠ 0 ∧
      IsLengthFunction ψ ∧ IsGroupoidConditionallyNegDef ψ ∧
      IsLengthFunction (fun γ ↦ Real.sqrt (ψ γ)) ∧
      SecondCountableTopology (Quiver.Total G) := by
  let _ := tFG; let _ := htg; let _ := hdisc
  let _ : DiscreteTopology (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) :=
    singleObj_discreteTopology
  let _ : SecondCountableTopology (FreeGroup (Fin 2)) := freeGroup_secondCountable
  let _ : SecondCountableTopology (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))).secondCountableTopology
  let _ : T2Space (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) := singleObj_t2Space
  let _ : LocallyCompactSpace (Quiver.Total (SingleObj (FreeGroup (Fin 2)))) :=
    singleObj_locallyCompactSpace
  let toFG : Quiver.Total (SingleObj (FreeGroup (Fin 2))) → FreeGroup (Fin 2) :=
    TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))
  let ψ : Quiver.Total (SingleObj (FreeGroup (Fin 2))) → ℝ :=
    fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
  have hψ_eq : ∀ γ : Quiver.Total (SingleObj (FreeGroup (Fin 2))),
      ψ γ = (FreeGroup.wordLength (toFG γ) : ℝ) := fun γ ↦ by
    dsimp only [ψ, toFG]
    rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply]
  have hunit : ∀ x : SingleObj (FreeGroup (Fin 2)), ψ (gunit x) = 0 := fun x ↦ by
    have h1 : toFG (gunit x) = 1 := by
      dsimp only [toFG]
      rw [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply, gunit_hom, SingleObj.id_as_one]
    rw [hψ_eq, h1, FreeGroup.wordLength_one, Nat.cast_zero]
  have hcnd : IsGroupoidConditionallyNegDef ψ := by
    refine ⟨fun γ ↦ ?_, fun x n γ c hc ↦ ?_⟩
    · have hinv : toFG (ginv γ) = (toFG γ)⁻¹ := by
        dsimp only [toFG]
        rw [ginv_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse]
      rw [hψ_eq, hψ_eq, hinv, FreeGroup.wordLength_inv]
    · have hfg := (FreeGroup.isConditionallyNegDef_wordLength (α := Fin 2)).fin_sum_nonpos
        (fun i : Fin n ↦ toFG (γ i).1) hc
      have hterm : ∀ i j : Fin n,
          ψ (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])) =
            (FreeGroup.wordLength (toFG (γ i).1 * (toFG (γ j).1)⁻¹) : ℝ) := fun i j ↦ by
        have hmul : toFG (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])) =
            toFG (γ i).1 * (toFG (γ j).1)⁻¹ := by
          dsimp only [toFG]
          rw [gmul_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
            ginv_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse]
        rw [hψ_eq, hmul]
      simpa [hterm] using hfg
  have hproper : IsProperMap
      fun γ : Quiver.Total (SingleObj (FreeGroup (Fin 2))) ↦ (ψ γ, γ.left, γ.right) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨continuous_of_discreteTopology, fun C hCc ↦ ?_⟩
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ C, p.1 ≤ R := by
      by_cases hCne : C.Nonempty
      · obtain ⟨p₀, hp₀C, hmax⟩ := hCc.exists_isMaxOn hCne continuous_fst.continuousOn
        exact ⟨max p₀.1 0, le_max_right _ 0, fun p hpC ↦ (hmax hpC).trans (le_max_left _ 0)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        exact ⟨0, le_rfl, fun p hpC ↦ by simp [hCne] at hpC⟩
    let N := Nat.floor R
    have hfin_ball : {g : FreeGroup (Fin 2) | FreeGroup.wordLength g ≤ N}.Finite :=
      FreeGroup.finite_wordLength_le N
    have hsub :
        ((fun γ : Quiver.Total (SingleObj (FreeGroup (Fin 2))) ↦
          (ψ γ, γ.left, γ.right)) ⁻¹' C) ⊆
        (TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))).symm ''
          {g : FreeGroup (Fin 2) | FreeGroup.wordLength g ≤ N} := by
      intro γ hgC
      refine ⟨toFG γ, Nat.le_floor ?_,
        (TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))).symm_apply_apply γ⟩
      rw [← hψ_eq]
      exact hR.2 _ hgC
    exact (hfin_ball.image _).isCompact.of_isClosed_subset (isClosed_discrete _) hsub
  have hψ : IsLocallyProperNegativeType ψ :=
    ⟨continuous_of_discreteTopology, hunit, hcnd, hproper⟩
  have hne : ψ ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨SingleObj.star _, SingleObj.star _, FreeGroup.of 0⟩
    simp [ψ] at hval
  have hL : IsLengthFunction ψ :=
    ⟨fun _ ↦ Nat.cast_nonneg _, hunit, hcnd.symm, fun α β h ↦ by
      have hmul : toFG (gmul α β h) = toFG α * toFG β := by
        dsimp only [toFG]
        rw [gmul_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp]
      rw [hψ_eq, hψ_eq, hψ_eq, hmul]
      exact_mod_cast FreeGroup.wordLength_mul_le (toFG α) (toFG β)⟩
  exact ⟨inferInstance, not_isTopologicallyAmenable_singleObj_freeGroup (Fin 2),
    hψ.hasSequentialGroupoidHaagerupProperty.hasGroupoidHaagerupProperty,
    hψ, hne, hL, hcnd, locallyProperNegativeType_sqrt_isLengthFunction hcnd hunit, inferInstance⟩

/-- **Theorem 3.13 joint non-vacuity witness on $\mathbb{F}_2$**: for every twist `E` over the
non-amenable discrete groupoid `SingleObj (FreeGroup (Fin 2))`, `HasRapidDecay E ψ` holds for the
CND length function $\psi(g) = |g|$ (with constants $c = 2, p = 2$), hence Theorem 3.13 applies
jointly on a non-amenable groupoid. -/
theorem freeGroupFinTwo_cnd_rapidDecay_witness
    (tFG : TopologicalSpace (FreeGroup (Fin 2)))
    (htg : @IsTopologicalGroup (FreeGroup (Fin 2)) tFG _)
    (hdisc : @DiscreteTopology (FreeGroup (Fin 2)) tFG) :
    let _ := tFG; let _ := htg; let _ := hdisc
    ∀ (E : Twist (SingleObj (FreeGroup (Fin 2)))),
      let G := SingleObj (FreeGroup (Fin 2))
      let ψ : Quiver.Total G → ℝ := fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
      let ah := TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))
      let _ : T2Space (Quiver.Total G) := ah.symm.t2Space
      let _ : LocallyCompactSpace (Quiver.Total G) := ah.isClosedEmbedding.locallyCompactSpace
      HasRapidDecay E ψ := by
  classical
  intro _tFG _htg _hdisc E
  let _ := tFG; let _ := htg; let _ := hdisc
  let G := SingleObj (FreeGroup (Fin 2))
  let ψ : Quiver.Total G → ℝ := fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
  let _ : T2Space (Quiver.Total G) := singleObj_t2Space
  let _ : LocallyCompactSpace (Quiver.Total G) := singleObj_locallyCompactSpace
  let _ : DiscreteTopology (Quiver.Total G) := singleObj_discreteTopology
  refine hasRapidDecay_of_trivialTwist (E := E) ⟨2, 2, by positivity, by norm_num, fun g ↦ ?_⟩
  rw [CompactlySupportedSection.reducedNorm_def]
  refine norm_le_of_forall_norm_fiberRepOfCStar_le
    (mul_nonneg (by positivity) (g.schwartzNorm_nonneg ψ 2)) fun x ↦ ?_
  rw [fiberRepOfCStar_toReducedGroupoidCStar]
  let e_src : SourceFiber G x ≃ FreeGroup (Fin 2) :=
    { toFun := fun γ ↦ γ.1.hom
      invFun := fun h ↦ ⟨⟨x, x, h⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨a, b, h⟩, ha⟩; cases Subsingleton.elim a x; cases Subsingleton.elim b x; rfl
      right_inv := fun _ ↦ rfl }
  have hfin_supp : {h : FreeGroup (Fin 2) | g (e_src.symm h).1 ≠ 0}.Finite := by
    have hcomp_supp : (sectionSupport (Twist.trivial G) g.toFun).Finite :=
      g.hasCompactSupport_toFun.finite_of_discrete
    have hinj : Function.Injective (fun h : FreeGroup (Fin 2) ↦ (e_src.symm h).1) :=
      fun h₁ h₂ h ↦ e_src.symm.injective (Subtype.ext h)
    exact (hcomp_supp.preimage (Set.injOn_of_injective hinj)).subset fun h hh ↦
      subset_closure hh
  let f : FreeGroup (Fin 2) →₀ ℂ :=
    Finsupp.ofSupportFinite
      (fun h ↦ LineFiber.coord (fgTrivialLift (e_src.symm h).1) (g (e_src.symm h).1))
      (hfin_supp.subset fun h hh ↦ by simpa [fgTrivialCoord_eq_zero_iff] using hh)
  let toL2 : FiberL2 (Twist.trivial G) x → lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 :=
    fun ξ ↦ ⟨fun h ↦ LineFiber.coord (fgTrivialLift (e_src.symm h).1) (ξ (e_src.symm h)), by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
      have hsum := ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective
        e_src.symm.injective
      exact hsum.congr fun h ↦ by
        simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two]
        exact (congrArg (· ^ 2)
          (norm_coord_fgTrivialLift (e_src.symm h).1 (ξ (e_src.symm h)))).symm⟩
  have hnorm_toL2 : ∀ ξ : FiberL2 (Twist.trivial G) x, ‖toL2 ξ‖ = ‖ξ‖ := fun ξ ↦ by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hpos (toL2 ξ)
    have h2 := lp.norm_rpow_eq_tsum hpos ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have heq : ∑' h : FreeGroup (Fin 2), ‖toL2 ξ h‖ ^ 2 = ∑' γ : SourceFiber G x, ‖ξ γ‖ ^ 2 := by
      have hpt : (fun h : FreeGroup (Fin 2) ↦ ‖toL2 ξ h‖ ^ 2) =
          fun h : FreeGroup (Fin 2) ↦ ‖ξ (e_src.symm h)‖ ^ 2 := funext fun h ↦ by
        change ‖LineFiber.coord (fgTrivialLift (e_src.symm h).1) (ξ (e_src.symm h))‖ ^ 2 = _
        rw [norm_coord_fgTrivialLift]
      rw [hpt, e_src.symm.tsum_eq (fun γ ↦ ‖ξ γ‖ ^ 2)]
    have hsq : ‖toL2 ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [h1, heq, ← h2]
    nlinarith [norm_nonneg (toL2 ξ), norm_nonneg ξ]
  have hconv_eq : ∀ (ξ : FiberL2 (Twist.trivial G) x) (y : FreeGroup (Fin 2)),
      toL2 (fiberRepCLM g x ξ) y = leftConvFreeGroup f (toL2 ξ) y := fun ξ y ↦ by
    rw [leftConvFreeGroup_apply]
    dsimp only [toL2]
    rw [fiberRepCLM_apply]
    let e_rng : RangeFiber G x ≃ FreeGroup (Fin 2) :=
      { toFun := fun α ↦ α.1.hom
        invFun := fun h ↦ ⟨⟨x, x, h⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨a, b, h⟩, ha⟩; cases Subsingleton.elim a x; cases Subsingleton.elim b x; rfl
        right_inv := fun _ ↦ rfl }
    let F_rng : Finset (RangeFiber G x) :=
      CompactlySupportedSection.rangeSupportFinset g x ∪ f.support.image e_rng.symm
    have hsub_rng : CompactlySupportedSection.rangeSupportFinset g (e_src.symm y).1.right ⊆
        F_rng := by
      have hr_eq : (e_src.symm y).1.right = x := rfl
      rw [hr_eq]
      exact Finset.subset_union_left
    rw [fiberRepFun_eq_sum_of_subset g x ξ (e_src.symm y) (F := F_rng) hsub_rng]
    let φ := (LineFiber.equivOfLift (fgTrivialLift (e_src.symm y).1)).symm
    change φ (∑ α ∈ F_rng, _) = _
    rw [map_sum φ]
    have hterm : ∀ α ∈ F_rng,
        φ (LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
          (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (g α.1)
            (ξ ⟨gmul (ginv α.1) (e_src.symm y).1 (by rw [ginv_left]; exact α.2),
              by rw [gmul_left]; exact (e_src.symm y).2⟩))) =
          f (e_rng α) * (toL2 ξ) ((e_rng α)⁻¹ * y) := fun α _ ↦ by
      have hα_eq : α.1 = (e_src.symm (e_rng α)).1 := by
        obtain ⟨⟨a, b, h⟩, ha⟩ := α
        cases Subsingleton.elim a x; cases Subsingleton.elim b x; rfl
      have harg_eq : gmul (ginv α.1) (e_src.symm y).1 (by rw [ginv_left]; exact α.2) =
          (e_src.symm ((e_rng α)⁻¹ * y)).1 := by
        apply (TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))).injective
        rw [gmul_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
          ginv_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse,
          TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
          TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
          TauCeti.OneObjectGroupoid.arrowHomeomorph_apply]
        rfl
      let ξ_arg : SourceFiber G x :=
        ⟨gmul (ginv α.1) (e_src.symm y).1 (by rw [ginv_left]; exact α.2),
          by rw [gmul_left]; exact (e_src.symm y).2⟩
      have hsub_arg : ξ_arg = e_src.symm ((e_rng α)⁻¹ * y) := Subtype.ext harg_eq
      have hcoord_ξ : LineFiber.coord (fgTrivialLift ξ_arg.1) (ξ ξ_arg) =
          LineFiber.coord (fgTrivialLift (e_src.symm ((e_rng α)⁻¹ * y)).1)
            (ξ (e_src.symm ((e_rng α)⁻¹ * y))) :=
        congrArg (fun r : SourceFiber G x ↦ LineFiber.coord (fgTrivialLift r.1) (ξ r)) hsub_arg
      have hg_mk : g α.1 = LineFiber.mk (LineFiber.coord (fgTrivialLift α.1) (g α.1))
          (fgTrivialLift α.1) := (LineFiber.mk_coord _ _).symm
      have hξ_mk : ξ ξ_arg = LineFiber.mk (LineFiber.coord (fgTrivialLift ξ_arg.1) (ξ ξ_arg))
          (fgTrivialLift ξ_arg.1) := (LineFiber.mk_coord _ _).symm
      change LineFiber.coord (fgTrivialLift (e_src.symm y).1)
        (LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
          (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (g α.1) (ξ ξ_arg))) = _
      rw [hg_mk, hξ_mk, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk]
      have hL_lift : ∀ h1 h2,
          (⟨(Twist.trivial G).mul (fgTrivialLift α.1).1 (fgTrivialLift ξ_arg.1).1 h1, h2⟩ :
            (Twist.trivial G).Fiber (e_src.symm y).1) = fgTrivialLift (e_src.symm y).1 :=
        fun _ h2 ↦ Subtype.ext (Prod.ext (one_mul (1 : Circle)) h2)
      rw [hL_lift, LineFiber.coord_mk, hcoord_ξ]
      have hf_val : LineFiber.coord (fgTrivialLift α.1) (g α.1) = f (e_rng α) := by
        dsimp only [f, Finsupp.ofSupportFinite_coe]
        exact congrArg (fun r : Quiver.Total G ↦ LineFiber.coord (fgTrivialLift r) (g r)) hα_eq
      rw [hf_val]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun h : FreeGroup (Fin 2) ↦
      f h * (toL2 ξ) (h⁻¹ * y)) (g := e_rng) fun a _ b _ hab ↦ e_rng.injective hab]
    symm
    refine Finset.sum_subset (fun h hh ↦ Finset.mem_image.mpr
      ⟨e_rng.symm h, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh),
        e_rng.apply_symm_apply h⟩) fun h _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  have hnorm_op : ‖fiberRepCLM g x‖ ≤
      2 * Real.sqrt (∑ h ∈ f.support, ‖f h‖ ^ 2 * (1 + (FreeGroup.wordLength h : ℝ)) ^ 4) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    have heq_l2 : toL2 (fiberRepCLM g x ξ) = leftConvFreeGroup f (toL2 ξ) :=
      lp.ext (funext (hconv_eq ξ))
    calc ‖fiberRepCLM g x ξ‖ = ‖toL2 (fiberRepCLM g x ξ)‖ := (hnorm_toL2 _).symm
      _ = ‖leftConvFreeGroup f (toL2 ξ)‖ := by rw [heq_l2]
      _ ≤ ‖leftConvFreeGroup f‖ * ‖toL2 ξ‖ := (leftConvFreeGroup f).le_opNorm _
      _ = ‖leftConvFreeGroup f‖ * ‖ξ‖ := by rw [hnorm_toL2]
      _ ≤ (2 * Real.sqrt (∑ h ∈ f.support,
            ‖f h‖ ^ 2 * (1 + (FreeGroup.wordLength h : ℝ)) ^ 4)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (haagerup_ineq_freeGroup_finTwo f) (norm_nonneg ξ)
  refine hnorm_op.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hfin_src := g.hasFiniteSchwartzNorm (continuous_of_discreteTopology : Continuous ψ) 2
  have hle_src : ∑ h ∈ f.support, ‖f h‖ ^ 2 * (1 + (FreeGroup.wordLength h : ℝ)) ^ 4 ≤
      schwartzSourceSum (Twist.trivial G) ψ 2 g.toVanishingAtInfinitySection x := by
    rw [schwartzSourceSum_def]
    have hpt : ∀ h ∈ f.support,
        ‖f h‖ ^ 2 * (1 + (FreeGroup.wordLength h : ℝ)) ^ 4 =
          ‖g.toVanishingAtInfinitySection (e_src.symm h).1‖ ^ 2 *
            (1 + ψ (e_src.symm h).1) ^ (2 * 2) := fun h _ ↦ by
      have hf_norm : ‖f h‖ = ‖g (e_src.symm h).1‖ := by
        dsimp only [f, Finsupp.ofSupportFinite_coe]
        exact norm_coord_fgTrivialLift (e_src.symm h).1 (g (e_src.symm h).1)
      rw [hf_norm]
      rfl
    rw [Finset.sum_congr rfl hpt]
    have hinj : Function.Injective (fun h : FreeGroup (Fin 2) ↦ e_src.symm h) :=
      e_src.symm.injective
    rw [← Finset.sum_image (f := fun η : SourceFiber G x ↦
      ‖g.toVanishingAtInfinitySection η.1‖ ^ 2 * (1 + ψ η.1) ^ (2 * 2))
      fun a _ b _ hab ↦ hinj hab]
    exact (hfin_src.1 x).sum_le_tsum _ fun _ _ ↦ by positivity
  have hx_le := schwartzFiberNorm_le_schwartzNorm hfin_src x
  rw [schwartzFiberNorm_def, Real.sqrt_le_iff,
    ← CompactlySupportedSection.schwartzNorm_def] at hx_le
  refine Real.sqrt_le_iff.mpr ⟨g.schwartzNorm_nonneg ψ 2, ?_⟩
  exact hle_src.trans ((le_max_left _ _).trans hx_le.2)

/-- **Theorem 4.7 joint non-vacuity witness on $\mathbb{F}_2$**: for every twist `E` over the
non-amenable discrete groupoid `SingleObj (FreeGroup (Fin 2))`, `HasRapidDecay E (√ψ)` holds for
the Haagerup square-root length function $\sqrt{|g|}$ (with constants $c = 2, p = 4$), because
$1 + x \le (1 + \sqrt{x})^2$ for all $x \ge 0$. -/
theorem freeGroupFinTwo_haagerup_sqrt_rapidDecay_witness
    (tFG : TopologicalSpace (FreeGroup (Fin 2)))
    (htg : @IsTopologicalGroup (FreeGroup (Fin 2)) tFG _)
    (hdisc : @DiscreteTopology (FreeGroup (Fin 2)) tFG) :
    let _ := tFG; let _ := htg; let _ := hdisc
    ∀ (E : Twist (SingleObj (FreeGroup (Fin 2)))),
      let G := SingleObj (FreeGroup (Fin 2))
      let ah := TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))
      let _ : T2Space (Quiver.Total G) := ah.symm.t2Space
      let _ : LocallyCompactSpace (Quiver.Total G) := ah.isClosedEmbedding.locallyCompactSpace
      HasRapidDecay E (fun γ : Quiver.Total G ↦ Real.sqrt (FreeGroup.wordLength γ.hom : ℝ)) := by
  intro _tFG _htg _hdisc E
  let _ := tFG; let _ := htg; let _ := hdisc
  let G := SingleObj (FreeGroup (Fin 2))
  let ψ : Quiver.Total G → ℝ := fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
  let L_sqrt : Quiver.Total G → ℝ := fun γ ↦ Real.sqrt (ψ γ)
  let _ : T2Space (Quiver.Total G) := singleObj_t2Space
  let _ : LocallyCompactSpace (Quiver.Total G) := singleObj_locallyCompactSpace
  let _ : DiscreteTopology (Quiver.Total G) := singleObj_discreteTopology
  obtain ⟨c, p, hc, _, hrd⟩ := freeGroupFinTwo_cnd_rapidDecay_witness tFG htg hdisc E
  have _ := p
  -- Use the concrete `(2, 2)` rapid-decay bound on `ψ` or lift the `c, p` bound via `p' = 2 * p`:
  refine ⟨c, 2 * p, hc, by omega, fun g ↦ ?_⟩
  refine (hrd g).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hfin_p := g.hasFiniteSchwartzNorm (continuous_of_discreteTopology : Continuous ψ) p
  have hfin_2p :=
    g.hasFiniteSchwartzNorm (continuous_of_discreteTopology : Continuous L_sqrt) (2 * p)
  have hpow_le : ∀ γ : Quiver.Total G,
      (1 + ψ γ) ^ (2 * p) ≤ (1 + L_sqrt γ) ^ (2 * (2 * p)) := fun γ ↦ by
    have h0 : 0 ≤ ψ γ := Nat.cast_nonneg _
    have h1 : 1 + ψ γ ≤ (1 + L_sqrt γ) ^ 2 := by
      have hsq : L_sqrt γ ^ 2 = ψ γ := Real.sq_sqrt h0
      nlinarith [Real.sqrt_nonneg (ψ γ)]
    calc (1 + ψ γ) ^ (2 * p)
        ≤ ((1 + L_sqrt γ) ^ 2) ^ (2 * p) := pow_le_pow_left₀ (by linarith) h1 _
      _ = (1 + L_sqrt γ) ^ (2 * (2 * p)) := by rw [← pow_mul]
  rw [CompactlySupportedSection.schwartzNorm_def, CompactlySupportedSection.schwartzNorm_def]
  refine schwartzNorm_le_of_forall_fiberNorm_le (schwartzNorm_nonneg _ _ _ _) fun x ↦ ?_
  have hs : schwartzSourceSum E ψ p g.toVanishingAtInfinitySection x ≤
      schwartzSourceSum E L_sqrt (2 * p) g.toVanishingAtInfinitySection x := by
    rw [schwartzSourceSum_def, schwartzSourceSum_def]
    exact (hfin_p.1 x).tsum_le_tsum (fun η ↦
      mul_le_mul_of_nonneg_left (hpow_le η.1) (sq_nonneg _)) (hfin_2p.1 x)
  have hr : schwartzRangeSum E ψ p g.toVanishingAtInfinitySection x ≤
      schwartzRangeSum E L_sqrt (2 * p) g.toVanishingAtInfinitySection x := by
    rw [schwartzRangeSum_def, schwartzRangeSum_def]
    exact (hfin_p.2.1 x).tsum_le_tsum (fun α ↦
      mul_le_mul_of_nonneg_left (hpow_le α.1) (sq_nonneg _)) (hfin_2p.2.1 x)
  have hx := schwartzFiberNorm_le_schwartzNorm hfin_2p x
  rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hx ⊢
  exact ⟨schwartzNorm_nonneg _ _ _ _, max_le (hs.trans ((le_max_left _ _).trans hx.2))
    (hr.trans ((le_max_right _ _).trans hx.2))⟩

private lemma isTopologicallyAmenable_of_prod_discrete
    {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace (Quiver.Total G)] [T2Space (Quiver.Total G)]
    {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : IsTopologicallyAmenable (G × Discrete X)) : IsTopologicallyAmenable G := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let y₀ : Discrete X := Discrete.mk x₀
  rw [isTopologicallyAmenable_iff] at h ⊢
  intro K hKc ε hε
  let emb : Quiver.Total G → Quiver.Total (G × Discrete X) := fun γ ↦
    (TauCeti.totalProdHomeomorph G (Discrete X)).symm (γ, gunit y₀)
  have hemb_cont : Continuous emb :=
    (TauCeti.totalProdHomeomorph G (Discrete X)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hemb_apply : ∀ γ : Quiver.Total G,
      emb γ = ⟨(γ.left, y₀), (γ.right, y₀), (γ.hom, 𝟙 y₀)⟩ := fun γ ↦
    TauCeti.totalProdHomeomorph_symm_apply (γ, gunit y₀)
  obtain ⟨ξ, hξ_cont, hξ_supp, hξ_nonneg, hξ_norm, hξ_conv⟩ :=
    h (emb '' K) (hKc.image hemb_cont) ε hε
  let ξ' : Quiver.Total G → ℝ := fun γ ↦ ξ (emb γ)
  have hξ'_supp : HasCompactSupport ξ' := by
    let K_G : Set (Quiver.Total G) :=
      Prod.fst '' ((TauCeti.totalProdHomeomorph G (Discrete X)) '' tsupport ξ)
    have hK_G : IsCompact K_G :=
      (hξ_supp.image (TauCeti.totalProdHomeomorph G (Discrete X)).continuous).image continuous_fst
    refine hK_G.of_isClosed_subset isClosed_closure
      (closure_minimal (fun γ hγ ↦ ?_) hK_G.isClosed)
    refine ⟨(γ, gunit y₀), ⟨emb γ, subset_tsupport ξ hγ, ?_⟩, rfl⟩
    exact (TauCeti.totalProdHomeomorph G (Discrete X)).apply_symm_apply (γ, gunit y₀)
  have hconv_eq : ∀ γ : Quiver.Total G, groupoidConvSymm ξ' γ = groupoidConvSymm ξ (emb γ) :=
    fun γ ↦ by
      rw [groupoidConvSymm_apply, groupoidConvSymm_apply]
      have hr : (emb γ).right = (γ.right, y₀) := by rw [hemb_apply]
      let e_rng : RangeFiber (G × Discrete X) (emb γ).right ≃ RangeFiber G γ.right :=
        { toFun := fun η ↦ ⟨⟨η.1.left.1, η.1.right.1, η.1.hom.1⟩,
            congrArg Prod.fst (η.2.trans hr)⟩
          invFun := fun α ↦ ⟨emb α.1, by rw [hemb_apply, hr]; exact Prod.ext α.2 rfl⟩
          left_inv := by
            rintro ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨f₁, f₂⟩⟩, hη⟩
            have hη' : (a₂, b₂) = (γ.right, y₀) := hη.trans hr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hη'
            obtain rfl : b₁ = y₀ := Discrete.ext (Discrete.eq_of_hom f₂)
            have hf₂ : f₂ = 𝟙 y₀ := Subsingleton.elim _ _
            rw [hf₂]
            exact Subtype.ext (hemb_apply ⟨a₁, γ.right, f₁⟩)
          right_inv := fun α ↦ Subtype.ext <| by
            have h1 := TauCeti.totalProdHomeomorph_apply (C := G) (D := Discrete X) (emb α.1)
            have h2 := congrArg Prod.fst
              ((TauCeti.totalProdHomeomorph G (Discrete X)).apply_symm_apply (α.1, gunit y₀))
            exact (congrArg Prod.fst h1).symm.trans h2 }
      have hmul_emb : ∀ (γ₁ γ₂ : Quiver.Total G) (h' : (ginv γ₁).left = γ₂.right),
          gmul (ginv (emb γ₁)) (emb γ₂)
            (by rw [ginv_left, hemb_apply, hemb_apply]; exact Prod.ext h' rfl) =
          emb (gmul (ginv γ₁) γ₂ h') := by
        rintro ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩ h'
        dsimp only [ginv_left] at h'
        subst h'
        have h_eq1 : ginv (emb ⟨x₁, y₁, f₁⟩) =
            ⟨(y₁, y₀), (x₁, y₀), CategoryTheory.Prod.mkHom (inv f₁) (𝟙 y₀)⟩ := by
          rw [hemb_apply, ginv_def]
          dsimp only
          have hinv : inv (CategoryTheory.Prod.mkHom f₁ (𝟙 y₀)) =
              CategoryTheory.Prod.mkHom (inv f₁) (𝟙 y₀) := by
            apply IsIso.inv_eq_of_hom_inv_id
            exact CategoryTheory.Prod.hom_ext (IsIso.hom_inv_id f₁) (Category.id_comp _)
          rw [hinv]
        have h_eq2 : emb ⟨x₂, y₁, f₂⟩ =
            ⟨(x₂, y₀), (y₁, y₀), CategoryTheory.Prod.mkHom f₂ (𝟙 y₀)⟩ :=
          hemb_apply ⟨x₂, y₁, f₂⟩
        refine (gmul_congr h_eq1 h_eq2 _ rfl).trans ?_
        rw [gmul_mk]
        have hrhs : emb (gmul (ginv ⟨x₁, y₁, f₁⟩) ⟨x₂, y₁, f₂⟩ (by rw [ginv_left])) =
            ⟨(x₂, y₀), (x₁, y₀), CategoryTheory.Prod.mkHom (f₂ ≫ inv f₁) (𝟙 y₀)⟩ := by
          rw [gmul_congr (ginv_def ⟨x₁, y₁, f₁⟩) rfl (by rw [ginv_left]) rfl, gmul_mk, hemb_apply]
        rw [hrhs]
        congr 1
      rw [← e_rng.symm.tsum_eq]
      refine tsum_congr fun α ↦ ?_
      have h1 : (e_rng.symm α).1 = emb α.1 := rfl
      have hmul : gmul (ginv (emb γ)) (e_rng.symm α).1
            (by rw [ginv_left]; exact (e_rng.symm α).2.symm) =
          emb (gmul (ginv γ) α.1 (by rw [ginv_left]; exact α.2.symm)) :=
        (gmul_congr rfl h1 _ _).trans (hmul_emb γ α.1 (by rw [ginv_left]; exact α.2.symm))
      exact congrArg₂ (· * ·) (congrArg ξ h1).symm (congrArg ξ hmul).symm
  refine ⟨ξ', hξ_cont.comp hemb_cont, hξ'_supp, fun γ ↦ hξ_nonneg (emb γ), fun z ↦ ?_,
    fun γ hγ ↦ ?_⟩
  · have h_unit : groupoidConvSymm ξ' (gunit z) = groupoidConvSymm ξ (gunit (z, y₀)) := by
      have hemb_unit : emb (gunit z) = gunit (z, y₀) := by
        rw [hemb_apply, gunit_def, gunit_def]
        rfl
      rw [hconv_eq (gunit z), hemb_unit]
    rw [← groupoidConvSymm_gunit ξ' z, h_unit, groupoidConvSymm_gunit]
    exact hξ_norm (z, y₀)
  · rw [hconv_eq γ]
    exact hξ_conv (emb γ) ⟨γ, hγ, rfl⟩

/-- **Non-discrete, non-amenable product witness (`SingleObj (FreeGroup (Fin 2)) × Discrete
(OnePoint ℕ)`)**: exhibits a non-discrete, non-amenable locally compact Hausdorff étale groupoid
satisfying the Haagerup property, possessing a non-zero locally proper negative type function
$\psi_{\mathrm{prod}}$, and satisfying `HasRapidDecay E' (√ψ_prod)` and Theorem 4.7 for every
twist $E'$. -/
theorem freeGroupFinTwo_prod_compact_witness.{u} :
    ∃ (tFG : TopologicalSpace (FreeGroup (Fin 2)))
      (_ : IsTopologicalGroup (FreeGroup (Fin 2)))
      (_ : DiscreteTopology (FreeGroup (Fin 2)))
      (tNat : TopologicalSpace ℕ)
      (_ : DiscreteTopology ℕ),
      let G := SingleObj (FreeGroup (Fin 2))
      let H := Discrete (OnePoint ℕ)
      let _ := tFG; let _ := tNat
      let eG := TauCeti.OneObjectGroupoid.arrowHomeomorph (FreeGroup (Fin 2))
      let eH := TauCeti.UnitGroupoid.arrowHomeomorph (OnePoint ℕ)
      let _ : T2Space (Quiver.Total G) := eG.symm.t2Space
      let _ : LocallyCompactSpace (Quiver.Total G) := eG.isClosedEmbedding.locallyCompactSpace
      let _ : T2Space (Quiver.Total H) := eH.symm.t2Space
      let _ : CompactSpace (Quiver.Total H) := eH.symm.compactSpace
      let _ : T2Space (Quiver.Total (G × H)) := (TauCeti.totalProdHomeomorph G H).symm.t2Space
      let _ : LocallyCompactSpace (Quiver.Total (G × H)) := locallyCompactSpace_total_prod
      let ψ_prod : Quiver.Total (G × H) → ℝ :=
        fun q ↦ (FreeGroup.wordLength q.hom.1 : ℝ)
      IsEtaleGroupoid (G × H) ∧ ¬ DiscreteTopology H ∧ ¬ IsTopologicallyAmenable (G × H) ∧
        HasGroupoidHaagerupProperty (G × H) ∧ IsLocallyProperNegativeType ψ_prod ∧ ψ_prod ≠ 0 ∧
        (∀ E' : Twist.{0, 0, u} (G × H),
          HasRapidDecay E' (fun q ↦ Real.sqrt (ψ_prod q))) ∧
        (∀ (E' : Twist.{0, 0, u} (G × H)) (a : ReducedGroupoidCStar E'),
          a ∈ closure (sectionsSupportedIn E' (openSupport a))) := by
  let tFG : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  let hdisc_FG : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  let htop_FG : IsTopologicalGroup (FreeGroup (Fin 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let tNat : TopologicalSpace ℕ := ⊥
  let hdisc_Nat : DiscreteTopology ℕ := ⟨rfl⟩
  let _ := tFG; let _ := tNat
  let _ : LocallyCompactSpace ℕ := discrete_locallyCompactSpace
  let _ : T2Space ℕ := DiscreteTopology.toT2Space
  let G := SingleObj (FreeGroup (Fin 2))
  let H := Discrete (OnePoint ℕ)
  let _ : T2Space (Quiver.Total G) := singleObj_t2Space
  let _ : LocallyCompactSpace (Quiver.Total G) := singleObj_locallyCompactSpace
  let _ : T2Space (Quiver.Total H) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph (OnePoint ℕ)).symm.t2Space
  let _ : CompactSpace (Quiver.Total H) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph (OnePoint ℕ)).symm.compactSpace
  let _ : T2Space (Quiver.Total (G × H)) := (TauCeti.totalProdHomeomorph G H).symm.t2Space
  let _ : LocallyCompactSpace (Quiver.Total (G × H)) := locallyCompactSpace_total_prod
  let ψ : Quiver.Total G → ℝ := fun γ ↦ (FreeGroup.wordLength γ.hom : ℝ)
  let ψ_prod : Quiver.Total (G × H) → ℝ := fun q ↦ (FreeGroup.wordLength q.hom.1 : ℝ)
  have hψ : IsLocallyProperNegativeType ψ :=
    (freeGroupFinTwoWordLength_isLocallyProperNegativeType_and_cnd
      tFG htop_FG hdisc_FG).2.2.2.1
  have hψ_prod : IsLocallyProperNegativeType ψ_prod := isLocallyProperNegativeType_fst hψ
  have hnot_disc_H : ¬ DiscreteTopology H := by
    intro hdiscH
    have hdisc_op : DiscreteTopology (OnePoint ℕ) :=
      (TauCeti.UnitGroupoid.objectHomeomorph (OnePoint ℕ)).symm.discreteTopology_iff.mpr hdiscH
    have hopen : IsOpen ({OnePoint.infty} : Set (OnePoint ℕ)) := isOpen_discrete _
    rw [OnePoint.isOpen_iff_of_mem rfl] at hopen
    have hcomp_univ : IsCompact (Set.univ : Set ℕ) := by
      simpa using hopen.2
    have hfin_nat : Finite ℕ := Set.finite_univ_iff.mp hcomp_univ.finite_of_discrete
    exact not_finite ℕ
  have hnot_amen : ¬ IsTopologicallyAmenable (G × H) := fun hamen ↦
    not_isTopologicallyAmenable_singleObj_freeGroup (Fin 2)
      (isTopologicallyAmenable_of_prod_discrete hamen)
  have hne_prod : ψ_prod ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0
      ⟨(SingleObj.star _, Discrete.mk OnePoint.infty),
       (SingleObj.star _, Discrete.mk OnePoint.infty),
       (FreeGroup.of 0, 𝟙 (Discrete.mk OnePoint.infty))⟩
    simp [ψ_prod] at hval
  have hrd_G : HasRapidDecay (Twist.trivial G) (fun γ : Quiver.Total G ↦ Real.sqrt (ψ γ)) :=
    freeGroupFinTwo_haagerup_sqrt_rapidDecay_witness tFG htop_FG hdisc_FG (Twist.trivial G)
  have hrd_prod : ∀ E' : Twist.{0, 0, u} (G × H),
      HasRapidDecay E' (fun q ↦ Real.sqrt (ψ_prod q)) :=
    fun E' ↦ hasRapidDecay_prod_of_compactSpace (continuous_sqrt_locallyProperNegativeType hψ)
      hrd_G E'
  have hhaag_prod : HasGroupoidHaagerupProperty (G × H) :=
    (exists_locallyProperNegativeType_rapidDecay_openSupport_approx
      ⟨ψ_prod, hψ_prod, hne_prod,
        hasRapidDecay_prod_of_compactSpace (continuous_sqrt_locallyProperNegativeType hψ)
          hrd_G (Twist.trivial (G × H))⟩ 0).1
  refine ⟨tFG, htop_FG, hdisc_FG, tNat, hdisc_Nat, inferInstance, hnot_disc_H, hnot_amen,
    hhaag_prod, hψ_prod, hne_prod, hrd_prod,
    fun E' a ↦ locallyProperNegativeType_rapidDecay_prod_openSupport_approx hψ hrd_G E' a⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_05410
