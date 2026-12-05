module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2407_15372.BalancedCore
public import Papers.arxiv_2407_15372.Kohlberg

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Generalized Lexicographic Center, Nonemptiness, and Unicity

This module formalizes the generalized lexicographic center algorithm (Section 5), sufficiency of
balancedness for a nonempty `u`-prenucleolus (Section 6), and the rank characterization of
single-valuedness (Section 7) from Dornai and Pintér (`arXiv:2407.15372v1`):

- Section 5 (`\label{sec:lexi}`): `minMaxUExcessVal`, `fixedCoalitionsAt`, recursive steps
  `lexiSet` (`X_k`), `lexiFixed` (`W_k`), `lexiCumFixed` (`⋃_{r=1}^k W_r`), `lexiRem`, and
  `lexiOptVal` (`t_k`); monotonicity (`lexiSet_antitone`, `lexiOptVal_antitone`), strict growth
  of fixed coalitions (`exists_mem_lexiFixed_succ_of_nonempty_rem`), finite-step stabilization and
  repaired `thm:charupren` (`uPrenucleolus_eq_lexiSet_of_isBalancedSystem`), plus an explicit
  counterexample (`exists_counterexample_thm_charupren`) when `𝒜*` is not balanced.
- Section 6 (`\label{sec:existence}`): `uPrenucleolus_nonempty_of_isBalancedSystem`
  (`\label{th:Katsev2}`) and `uPrenucleolus_nonempty_iff_isBalancedSystem` (`\label{th:Katsew}`).
- Section 7 (`\label{sec:unicity}`): characteristic matrix `charMatrix` (`X(𝒜)`), equivalence
  `isBalancedSystem_iff_nontrivialCoalitions`, and the rank unicity theorem
  `existsUnique_mem_uPrenucleolus_iff_rank_eq_card`.

## Main declarations

- `Papers.«arxiv-2407.15372».minMaxUExcessVal`,
  `Papers.«arxiv-2407.15372».fixedCoalitionsAt`, `Papers.«arxiv-2407.15372».lexiSet`,
  `Papers.«arxiv-2407.15372».lexiFixed`, `Papers.«arxiv-2407.15372».lexiCumFixed`,
  `Papers.«arxiv-2407.15372».lexiRem`, `Papers.«arxiv-2407.15372».lexiOptVal`.
- `Papers.«arxiv-2407.15372».lexiSet_stabilizes`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_eq_lexiSet_of_isBalancedSystem`,
  `Papers.«arxiv-2407.15372».exists_counterexample_thm_charupren`.
- `Papers.«arxiv-2407.15372».uPrenucleolus_nonempty_of_isBalancedSystem`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_nonempty_iff_isBalancedSystem`.
- `Papers.«arxiv-2407.15372».charMatrix`,
  `Papers.«arxiv-2407.15372».existsUnique_mem_uPrenucleolus_iff_rank_eq_card`,
  `Papers.«arxiv-2407.15372».existsUnique_mem_uPrenucleolus_iff_rank_eq_card_nontrivial`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`):
- Section 5 (`\label{sec:lexi}`), `\eqref{LP1}`, `\eqref{LPk}`, lines 458–523
  (`\label{thm:charupren}`).
- Section 6 (`\label{sec:existence}`), `\label{th:Katsev2}` (lines 555–605) and
  `\label{th:Katsew}` (lines 609–611).
- Section 7 (`\label{sec:unicity}`), lines 613–680.

Note: In Section 5 (`main.tex:510` and `\label{thm:charupren}`, lines 516–522), the paper states
unconditionally that `X_{k^*} ≠ ∅` and `N^*_u(v) = X_{k^*}` for every game and utility function,
assuming each optimization problem `LP1`/`LPk` attains an optimum. This fails when `𝒜*` is not
balanced (`exists_counterexample_thm_charupren`) and holds cleanly under
`IsBalancedSystem (nontrivialCoalitions 𝒜)`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators Matrix

section CoalitionSubsetMinMax

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Any subcollection `U ⊆ nontrivialCoalitions 𝒜` has `nontrivialCoalitions U = U`. -/
theorem nontrivialCoalitions_eq_self {𝒜 U : Finset (Finset N)}
    (hU : U ⊆ nontrivialCoalitions 𝒜) : nontrivialCoalitions U = U := by
  ext S
  simp only [mem_nontrivialCoalitions_iff, and_iff_left_iff_imp]
  intro hSU
  have hS := mem_nontrivialCoalitions_iff.mp (hU hSU)
  exact hS.2

/-- Restricting a utility family `u` on `𝒜` to `U ⊆ nontrivialCoalitions 𝒜` yields a utility
family on `U`. -/
theorem IsUtilityFn.subset {𝒜 U : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hU : U ⊆ nontrivialCoalitions 𝒜) : IsUtilityFn U u := by
  rw [isUtilityFn_iff, nontrivialCoalitions_eq_self hU]
  have hu' := isUtilityFn_iff.mp hu
  exact ⟨fun S hS ↦ hu'.1 S (hU hS), fun S hS T hT ↦ hu'.2 S (hU hS) T (hU hT)⟩

/-- On a nonempty subcollection `U ⊆ nontrivialCoalitions 𝒜`, `utilityRange U u` equals
`utilityRange 𝒜 u`. -/
theorem utilityRange_subset_eq {𝒜 U : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hU : U ⊆ nontrivialCoalitions 𝒜) (hUne : U.Nonempty) :
    utilityRange U u = utilityRange 𝒜 u := by
  obtain ⟨S, hS⟩ := hUne
  have hS_U : S ∈ nontrivialCoalitions U := (nontrivialCoalitions_eq_self hU).symm ▸ hS
  rw [utilityRange_eq_range (hu.subset hU) hS_U, utilityRange_eq_range hu (hU hS)]

private noncomputable def projNCLM (N : Type*) : (Option N → ℝ) →L[ℝ] (N → ℝ) :=
  ContinuousLinearMap.pi fun i : N ↦ ContinuousLinearMap.proj (some i)

private noncomputable def dotCLM {κ : Type*} [Fintype κ] (c : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j : κ, c j • ContinuousLinearMap.proj j

private noncomputable def excessSlackZeroMap (v : Finset N → ℝ) (S : Finset N) :
    (Option N → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (Option N → ℝ) (v S) -
    ((dotCLM (charVec S)).comp (projNCLM N)).toContinuousAffineMap -
    (ContinuousLinearMap.proj (R := ℝ) (none : Option N)).toContinuousAffineMap

private lemma excessSlackZeroMap_apply (v : Finset N → ℝ) (S : Finset N) (z : Option N → ℝ) :
    excessSlackZeroMap v S z = excess v S (projNCLM N z) - z none := by
  simp only [excessSlackZeroMap, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.comp_apply, dotCLM, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, excess_apply]
  rw [← coalitionSum_eq_dotProduct_charVec]

/-- Polyhedral min-max linear excess existence: if `X ⊆ N → ℝ` is a nonempty convex polyhedron,
`U ⊆ nontrivialCoalitions 𝒜` is nonempty, and feasible values `t` for `excess v S x ≤ t`
(`S ∈ U, x ∈ X`) are bounded below by `L`, then `HasMinMaxUExcess U v idUtility X`. -/
theorem hasMinMaxUExcess_id_of_bddBelow {𝒜 U : Finset (Finset N)} (hU : U ⊆ nontrivialCoalitions 𝒜)
    (hUne : U.Nonempty) (v : Finset N → ℝ) {X : Set (N → ℝ)}
    (hXpoly : TauCeti.IsConvexPolyhedron X) (hXne : X.Nonempty)
    (hbdd : ∃ L : ℝ, ∀ x ∈ X, ∀ t : ℝ, (∀ S ∈ U, excess v S x ≤ t) → L ≤ t) :
    HasMinMaxUExcess U v idUtility X := by
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨L, hL⟩ := hbdd
  let g : U → ((Option N → ℝ) →ᴬ[ℝ] ℝ) := fun S ↦ excessSlackZeroMap v S.1
  let P : Set (Option N → ℝ) :=
    ((projNCLM N).toContinuousAffineMap ⁻¹' X) ∩ {z | ∀ S, g S z ≤ 0}
  have hPpoly : TauCeti.IsConvexPolyhedron P :=
    (hXpoly.preimage (projNCLM N).toContinuousAffineMap).inter
      (TauCeti.isConvexPolyhedron_setOf_forall g)
  have hPne : P.Nonempty := by
    let δ₀ : ℝ := U.sup' hUne fun S ↦ excess v S x₀
    refine ⟨Option.elim' δ₀ x₀, hx₀, fun S ↦ ?_⟩
    rw [show g S (Option.elim' δ₀ x₀) = excess v S.1 x₀ - δ₀ from
      excessSlackZeroMap_apply v S.1 (Option.elim' δ₀ x₀)]
    exact sub_nonpos.mpr (Finset.le_sup' (fun T ↦ excess v T x₀) S.2)
  let c : Option N → ℝ := Option.elim' 1 (fun _ ↦ 0)
  have hcdot (z : Option N → ℝ) : c ⬝ᵥ z = z none := by
    simp [c, dotProduct, Fintype.sum_option]
  have hP_bdd : ∀ z ∈ P, L ≤ c ⬝ᵥ z := fun z ⟨hzX, hzg⟩ ↦ by
    rw [hcdot]
    exact hL (projNCLM N z) hzX (z none) fun S hS ↦
      sub_nonpos.mp (excessSlackZeroMap_apply v S z ▸ hzg ⟨S, hS⟩)
  obtain ⟨zStar, hzStar, hzStar_min⟩ :=
    exists_min_dotProduct_of_isConvexPolyhedron hPpoly hPne c ⟨L, hP_bdd⟩
  rw [hasMinMaxUExcess_iff]
  refine ⟨projNCLM N zStar, zStar none, isOptimalMinMaxUExcess_iff.mpr
    ⟨hzStar.1, fun S hS ↦ ?_, fun x hx t ht ↦ ?_⟩⟩
  · rw [nontrivialCoalitions_eq_self hU] at hS
    rw [uExcess_apply, idUtility_apply]
    exact sub_nonpos.mp (excessSlackZeroMap_apply v S zStar ▸ hzStar.2 ⟨S, hS⟩)
  · let z : Option N → ℝ := Option.elim' t x
    have hproj : projNCLM N z = x := by
      ext i
      simp [projNCLM, z]
    have hnone : z none = t := rfl
    have hzP : z ∈ P := ⟨hx, fun S ↦ by
      have hS := ht S.1 ((nontrivialCoalitions_eq_self hU).symm ▸ S.2)
      rw [uExcess_apply, idUtility_apply] at hS
      rw [excessSlackZeroMap_apply v S.1 z, hproj, hnone]
      exact sub_nonpos.mpr hS⟩
    have hmin_le := hzStar_min z hzP
    simpa [hcdot, z] using hmin_le

end CoalitionSubsetMinMax

section LexiCenterDefs

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The optimal value `sInf {t | ∃ x ∈ X, ∀ S ∈ U*, uExcess v u S x ≤ t}` of the min-max
`u`-excess problem on `U` over `X`. -/
noncomputable def minMaxUExcessVal (U : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) : ℝ :=
  sInf {t : ℝ | ∃ x ∈ X, ∀ S ∈ nontrivialCoalitions U, uExcess v u S x ≤ t}

theorem minMaxUExcessVal_def (U : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) :
    minMaxUExcessVal U v u X =
      sInf {t : ℝ | ∃ x ∈ X, ∀ S ∈ nontrivialCoalitions U, uExcess v u S x ≤ t} := by
  rfl

theorem minMaxUExcessVal_eq_of_isOptimal {U : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {x₀ : N → ℝ} {t₀ : ℝ}
    (h : IsOptimalMinMaxUExcess U v u X x₀ t₀) :
    minMaxUExcessVal U v u X = t₀ := by
  obtain ⟨hx₀, hle, hmin⟩ := isOptimalMinMaxUExcess_iff.mp h
  exact le_antisymm (csInf_le ⟨t₀, fun _ ⟨x, hx, ht⟩ ↦ hmin x hx _ ht⟩ ⟨x₀, hx₀, hle⟩)
    (le_csInf ⟨t₀, ⟨x₀, hx₀, hle⟩⟩ fun _ ⟨x, hx, ht⟩ ↦ hmin x hx _ ht)

theorem exists_isOptimal_minMaxUExcessVal {U : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (h : HasMinMaxUExcess U v u X) :
    ∃ x₀, IsOptimalMinMaxUExcess U v u X x₀ (minMaxUExcessVal U v u X) := by
  obtain ⟨x₀, t₀, hopt⟩ := hasMinMaxUExcess_iff.mp h
  rw [minMaxUExcessVal_eq_of_isOptimal hopt]
  exact ⟨x₀, hopt⟩

/-- The coalitions in `𝒜*` whose `u`-excess is constant across `X`. -/
noncomputable def fixedCoalitionsAt (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) : Finset (Finset N) := by
  classical exact (nontrivialCoalitions 𝒜).filter fun S ↦ ∃ c : ℝ, ∀ x ∈ X, uExcess v u S x = c

theorem fixedCoalitionsAt_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) :
    fixedCoalitionsAt 𝒜 v u X =
      @Finset.filter (Finset N) (fun S ↦ ∃ c : ℝ, ∀ x ∈ X, uExcess v u S x = c)
        (Classical.decPred _) (nontrivialCoalitions 𝒜) := by
  rfl

@[simp]
theorem mem_fixedCoalitionsAt_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {S : Finset N} :
    S ∈ fixedCoalitionsAt 𝒜 v u X ↔
      S ∈ nontrivialCoalitions 𝒜 ∧ ∃ c : ℝ, ∀ x ∈ X, uExcess v u S x = c := by
  classical
  simp [fixedCoalitionsAt]

theorem fixedCoalitionsAt_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) :
    fixedCoalitionsAt 𝒜 v u X ⊆ nontrivialCoalitions 𝒜 := by
  classical
  exact Finset.filter_subset _ _

theorem fixedCoalitionsAt_mono {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X₁ X₂ : Set (N → ℝ)} (hsub : X₁ ⊆ X₂) :
    fixedCoalitionsAt 𝒜 v u X₂ ⊆ fixedCoalitionsAt 𝒜 v u X₁ := by
  intro S hS
  rw [mem_fixedCoalitionsAt_iff] at hS ⊢
  rcases hS with ⟨hSA, c, hc⟩
  exact ⟨hSA, c, fun x hx ↦ hc x (hsub hx)⟩

private noncomputable def lexiRec (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) :
    ℕ → Set (N → ℝ) × Finset (Finset N) × Finset (Finset N) × ℝ
  | 0 => (preimputations v, ∅, ∅, 0)
  | k + 1 => by
      classical
      let st := lexiRec 𝒜 v u k
      let rem := nontrivialCoalitions 𝒜 \ st.2.1
      exact if rem = ∅ then st
      else if HasMinMaxUExcess rem v u st.1 then
        let t := minMaxUExcessVal rem v u st.1
        let X' := {x ∈ st.1 | ∀ S ∈ rem, uExcess v u S x ≤ t}
        let W' := fixedCoalitionsAt 𝒜 v u X'
        (X', st.2.1 ∪ W', W', t)
      else
        (∅, nontrivialCoalitions 𝒜, nontrivialCoalitions 𝒜, 0)

/-- The `k`-th feasible set `X_k` of the generalized lexicographic center algorithm
(`X_0 = I*(v)`). -/
noncomputable def lexiSet (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) : Set (N → ℝ) :=
  (lexiRec 𝒜 v u k).1

/-- The cumulative fixed coalition set `⋃_{r=1}^k W_r` after step `k` (`∅` when `k = 0`). -/
noncomputable def lexiCumFixed (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) : Finset (Finset N) :=
  (lexiRec 𝒜 v u k).2.1

/-- The fixed coalition set `W_k` at step `k` (`∅` when `k = 0`). -/
noncomputable def lexiFixed (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) : Finset (Finset N) :=
  (lexiRec 𝒜 v u k).2.2.1

/-- The remaining unfixed coalitions `𝒜* \ ⋃_{r=1}^k W_r` entering step `k + 1`. -/
noncomputable def lexiRem (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) : Finset (Finset N) :=
  nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u k

/-- The optimal objective value `t_k` of `LP_k` at step `k ≥ 1`. -/
noncomputable def lexiOptVal (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) : ℝ :=
  (lexiRec 𝒜 v u k).2.2.2

@[simp]
theorem lexiSet_zero (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    lexiSet 𝒜 v u 0 = preimputations v := by
  rfl

@[simp]
theorem lexiCumFixed_zero (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    lexiCumFixed 𝒜 v u 0 = ∅ := by
  rfl

@[simp]
theorem lexiFixed_zero (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    lexiFixed 𝒜 v u 0 = ∅ := by
  rfl

theorem lexiRem_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (k : ℕ) : lexiRem 𝒜 v u k = nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u k := by
  rfl

@[simp]
theorem mem_lexiRem_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {k : ℕ} {S : Finset N} :
    S ∈ lexiRem 𝒜 v u k ↔ S ∈ nontrivialCoalitions 𝒜 ∧ S ∉ lexiCumFixed 𝒜 v u k := by
  rw [lexiRem_def, Finset.mem_sdiff]

@[simp]
theorem lexiRem_zero (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    lexiRem 𝒜 v u 0 = nontrivialCoalitions 𝒜 := by
  simp [lexiRem]

theorem lexiRem_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (k : ℕ) : lexiRem 𝒜 v u k ⊆ nontrivialCoalitions 𝒜 :=
  Finset.sdiff_subset

private lemma lexiRec_succ_of_empty_rem {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : lexiRem 𝒜 v u k = ∅) :
    lexiRec 𝒜 v u (k + 1) = lexiRec 𝒜 v u k := by
  dsimp only [lexiRec]
  split_ifs with h1 h2
  · rfl
  · exact False.elim (h1 (by simpa [lexiRem, lexiCumFixed] using hrem))
  · exact False.elim (h1 (by simpa [lexiRem, lexiCumFixed] using hrem))

private lemma lexiRec_succ_of_hasMinMax {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : (lexiRem 𝒜 v u k).Nonempty)
    (hopt : HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)) :
    lexiRec 𝒜 v u (k + 1) =
      let t := minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)
      let X' := {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k, uExcess v u S x ≤ t}
      (X', lexiCumFixed 𝒜 v u k ∪ fixedCoalitionsAt 𝒜 v u X',
        fixedCoalitionsAt 𝒜 v u X', t) := by
  have hne : lexiRem 𝒜 v u k ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hrem
  dsimp only [lexiRec]
  split_ifs with h1 h2
  · exact False.elim (hne (by simpa [lexiRem, lexiCumFixed] using h1))
  · rfl
  · exact False.elim (h2 (by simpa [lexiRem, lexiCumFixed, lexiSet] using hopt))

private lemma lexiRec_succ_of_not_hasMinMax {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : (lexiRem 𝒜 v u k).Nonempty)
    (hopt : ¬ HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)) :
    lexiRec 𝒜 v u (k + 1) =
      (∅, nontrivialCoalitions 𝒜, nontrivialCoalitions 𝒜, 0) := by
  have hne : lexiRem 𝒜 v u k ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hrem
  dsimp only [lexiRec]
  split_ifs with h1 h2
  · exact False.elim (hne (by simpa [lexiRem, lexiCumFixed] using h1))
  · exact False.elim (hopt (by simpa [lexiRem, lexiCumFixed, lexiSet] using h2))
  · rfl

private lemma lexiSet_succ_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiSet 𝒜 v u (k + 1) ⊆ lexiSet 𝒜 v u k := by
  by_cases hrem : lexiRem 𝒜 v u k = ∅
  · change (lexiRec 𝒜 v u (k + 1)).1 ⊆ (lexiRec 𝒜 v u k).1
    rw [lexiRec_succ_of_empty_rem hrem]
  · have hremne : (lexiRem 𝒜 v u k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
    by_cases hopt : HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)
    · change (lexiRec 𝒜 v u (k + 1)).1 ⊆ lexiSet 𝒜 v u k
      rw [lexiRec_succ_of_hasMinMax hremne hopt]
      exact Set.sep_subset _ _
    · change (lexiRec 𝒜 v u (k + 1)).1 ⊆ lexiSet 𝒜 v u k
      rw [lexiRec_succ_of_not_hasMinMax hremne hopt]
      exact Set.empty_subset _

private lemma lexiCumFixed_subset_and_fixed_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiCumFixed 𝒜 v u k ⊆ nontrivialCoalitions 𝒜 ∧
      lexiFixed 𝒜 v u k ⊆ lexiCumFixed 𝒜 v u k ∧
      ∀ S ∈ lexiCumFixed 𝒜 v u k, ∃ c : ℝ, ∀ x ∈ lexiSet 𝒜 v u k, uExcess v u S x = c := by
  induction k with
  | zero =>
      exact ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ h ↦ by simp at h⟩
  | succ k ih =>
      rcases ih with ⟨hcum_sub, hfix_sub, hconst⟩
      by_cases hrem : lexiRem 𝒜 v u k = ∅
      · change (lexiRec 𝒜 v u (k + 1)).2.1 ⊆ nontrivialCoalitions 𝒜 ∧
          (lexiRec 𝒜 v u (k + 1)).2.2.1 ⊆ (lexiRec 𝒜 v u (k + 1)).2.1 ∧
          ∀ S ∈ (lexiRec 𝒜 v u (k + 1)).2.1,
            ∃ c : ℝ, ∀ x ∈ (lexiRec 𝒜 v u (k + 1)).1, uExcess v u S x = c
        rw [lexiRec_succ_of_empty_rem hrem]
        exact ⟨hcum_sub, hfix_sub, hconst⟩
      · have hremne : (lexiRem 𝒜 v u k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
        by_cases hopt : HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)
        · change (lexiRec 𝒜 v u (k + 1)).2.1 ⊆ nontrivialCoalitions 𝒜 ∧
            (lexiRec 𝒜 v u (k + 1)).2.2.1 ⊆ (lexiRec 𝒜 v u (k + 1)).2.1 ∧
            ∀ S ∈ (lexiRec 𝒜 v u (k + 1)).2.1,
              ∃ c : ℝ, ∀ x ∈ (lexiRec 𝒜 v u (k + 1)).1, uExcess v u S x = c
          rw [lexiRec_succ_of_hasMinMax hremne hopt]
          refine ⟨Finset.union_subset hcum_sub (fixedCoalitionsAt_subset _ _ _ _),
            Finset.subset_union_right, fun S hS ↦ ?_⟩
          rcases Finset.mem_union.mp hS with hS | hS
          · obtain ⟨c, hc⟩ := hconst S hS
            exact ⟨c, fun x hx ↦ hc x hx.1⟩
          · exact (mem_fixedCoalitionsAt_iff.mp hS).2
        · change (lexiRec 𝒜 v u (k + 1)).2.1 ⊆ nontrivialCoalitions 𝒜 ∧
            (lexiRec 𝒜 v u (k + 1)).2.2.1 ⊆ (lexiRec 𝒜 v u (k + 1)).2.1 ∧
            ∀ S ∈ (lexiRec 𝒜 v u (k + 1)).2.1,
              ∃ c : ℝ, ∀ x ∈ (lexiRec 𝒜 v u (k + 1)).1, uExcess v u S x = c
          rw [lexiRec_succ_of_not_hasMinMax hremne hopt]
          exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ ↦ ⟨0, fun _ hx ↦ False.elim hx⟩⟩

theorem lexiCumFixed_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiCumFixed 𝒜 v u k ⊆ nontrivialCoalitions 𝒜 :=
  (lexiCumFixed_subset_and_fixed_subset 𝒜 v u k).1

theorem lexiFixed_subset_cum (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiFixed 𝒜 v u k ⊆ lexiCumFixed 𝒜 v u k :=
  (lexiCumFixed_subset_and_fixed_subset 𝒜 v u k).2.1

theorem lexiFixed_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiFixed 𝒜 v u k ⊆ nontrivialCoalitions 𝒜 :=
  (lexiFixed_subset_cum 𝒜 v u k).trans (lexiCumFixed_subset 𝒜 v u k)

theorem exists_const_on_lexiSet_of_mem_cumFixed {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} {S : Finset N} (hS : S ∈ lexiCumFixed 𝒜 v u k) :
    ∃ c : ℝ, ∀ x ∈ lexiSet 𝒜 v u k, uExcess v u S x = c :=
  (lexiCumFixed_subset_and_fixed_subset 𝒜 v u k).2.2 S hS

/-- The feasible sets `X_k` are antitone: `k ≤ l → X_l ⊆ X_k`. -/
theorem lexiSet_antitone (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    ∀ {k l : ℕ}, k ≤ l → lexiSet 𝒜 v u l ⊆ lexiSet 𝒜 v u k := by
  intro k l hkl
  induction l with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkl
      subst hk
      exact Set.Subset.rfl
  | succ l ih =>
      rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
      · exact Set.Subset.rfl
      · exact (lexiSet_succ_subset 𝒜 v u l).trans (ih (Nat.lt_succ_iff.mp hlt))

theorem lexiSet_subset_preimputations (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiSet 𝒜 v u k ⊆ preimputations v := by
  simpa using lexiSet_antitone 𝒜 v u (Nat.zero_le k)

/-- `lexiCumFixed 𝒜 v u k = ⋃ r ∈ Finset.Icc 1 k, lexiFixed 𝒜 v u r`. -/
theorem lexiCumFixed_eq_biUnion (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiCumFixed 𝒜 v u k = (Finset.Icc 1 k).biUnion (lexiFixed 𝒜 v u) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.biUnion_insert, ← ih]
      change (lexiRec 𝒜 v u (k + 1)).2.1 =
        (lexiRec 𝒜 v u (k + 1)).2.2.1 ∪ (lexiRec 𝒜 v u k).2.1
      by_cases hrem : lexiRem 𝒜 v u k = ∅
      · rw [lexiRec_succ_of_empty_rem hrem]
        exact (Finset.union_eq_right.mpr (lexiFixed_subset_cum 𝒜 v u k)).symm
      · have hremne : (lexiRem 𝒜 v u k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
        by_cases hopt : HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)
        · rw [lexiRec_succ_of_hasMinMax hremne hopt]
          exact Finset.union_comm _ _
        · rw [lexiRec_succ_of_not_hasMinMax hremne hopt]
          exact (Finset.union_eq_left.mpr (lexiCumFixed_subset 𝒜 v u k)).symm

theorem lexiCumFixed_mono (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    {k l : ℕ} (hkl : k ≤ l) :
    lexiCumFixed 𝒜 v u k ⊆ lexiCumFixed 𝒜 v u l := by
  rw [lexiCumFixed_eq_biUnion, lexiCumFixed_eq_biUnion]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_right hkl)

theorem lexiRem_antitone (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    {k l : ℕ} (hkl : k ≤ l) :
    lexiRem 𝒜 v u l ⊆ lexiRem 𝒜 v u k :=
  Finset.sdiff_subset_sdiff Finset.Subset.rfl (lexiCumFixed_mono 𝒜 v u hkl)

end LexiCenterDefs

section LexiCenterMain

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma lexLT_of_const_on_cumFixed_aux {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {U : Finset (Finset N)} (hU : U ⊆ nontrivialCoalitions 𝒜)
    {x y : N → ℝ}
    (hconst : ∀ S ∈ nontrivialCoalitions 𝒜 \ U, uExcess v u S x = uExcess v u S y) :
    lexLT (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) ↔
      ∃ t₀ : ℝ,
        (∀ t : ℝ, t₀ < t →
          (U.filter fun S ↦ t ≤ uExcess v u S x).card =
            (U.filter fun S ↦ t ≤ uExcess v u S y).card) ∧
        (U.filter fun S ↦ t₀ ≤ uExcess v u S x).card <
          (U.filter fun S ↦ t₀ ≤ uExcess v u S y).card := by
  have hsplit (z : N → ℝ) (t : ℝ) :
      ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S z).card =
        (U.filter fun S ↦ t ≤ uExcess v u S z).card +
          ((nontrivialCoalitions 𝒜 \ U).filter fun S ↦ t ≤ uExcess v u S z).card := by
    have hunion : U ∪ (nontrivialCoalitions 𝒜 \ U) = nontrivialCoalitions 𝒜 :=
      Finset.union_sdiff_of_subset hU
    have hdisj : Disjoint (U.filter fun S ↦ t ≤ uExcess v u S z)
        ((nontrivialCoalitions 𝒜 \ U).filter fun S ↦ t ≤ uExcess v u S z) :=
      Finset.disjoint_filter_filter disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]
  have htail (t : ℝ) :
      ((nontrivialCoalitions 𝒜 \ U).filter fun S ↦ t ≤ uExcess v u S x).card =
        ((nontrivialCoalitions 𝒜 \ U).filter fun S ↦ t ≤ uExcess v u S y).card := by
    congr 1
    exact Finset.filter_congr fun S hS ↦ by rw [hconst S hS]
  rw [uExcessVec_lexLT_iff_card]
  refine exists_congr fun t₀ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun t _ ↦ ?_
    rw [hsplit x t, hsplit y t, htail t]
    exact Nat.add_right_cancel_iff
  · rw [hsplit x t₀, hsplit y t₀, htail t₀]
    exact Nat.add_lt_add_iff_right

private lemma lexiStep_polyhedral_nonempty_and_opt [Nonempty N]
    {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) :
    ∀ k : ℕ,
      TauCeti.IsConvexPolyhedron (lexiSet 𝒜 v u k) ∧
      (lexiSet 𝒜 v u k).Nonempty ∧
      ((lexiRem 𝒜 v u k).Nonempty →
        HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)) := by
  obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
  obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
  have hstep_opt (k : ℕ) (hk_poly : TauCeti.IsConvexPolyhedron (lexiSet 𝒜 v u k))
      (hk_ne : (lexiSet 𝒜 v u k).Nonempty) (hrem : (lexiRem 𝒜 v u k).Nonempty) :
      HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) := by
    let U := lexiRem 𝒜 v u k
    let W := lexiCumFixed 𝒜 v u k
    have hUsub : U ⊆ nontrivialCoalitions 𝒜 := lexiRem_subset 𝒜 v u k
    have hWsub : W ⊆ nontrivialCoalitions 𝒜 := lexiCumFixed_subset 𝒜 v u k
    have hc_ex : ∀ S : nontrivialCoalitions 𝒜, ∃ d : ℝ,
        S.1 ∈ W → ∀ x ∈ lexiSet 𝒜 v u k, excess v S.1 x = d := by
      intro S
      by_cases hSW : S.1 ∈ W
      · obtain ⟨c, hc⟩ := exists_const_on_lexiSet_of_mem_cumFixed hSW
        refine ⟨uInv u S.1 c, fun _ x hx ↦ ?_⟩
        rw [← uInv_u hu S.2 (excess v S.1 x), ← uExcess_apply v u S.1 x, hc x hx]
      · exact ⟨0, fun h ↦ False.elim (hSW h)⟩
    choose d hd using hc_ex
    let lamU : ℝ := ∑ S ∈ U, lam S
    have hlamU_pos : 0 < lamU := by
      obtain ⟨S₀, hS₀⟩ := hrem
      have hterm_nn : ∀ S ∈ U, 0 ≤ lam S := fun S hS ↦ (hlam_pos S (hUsub hS)).le
      exact lt_of_lt_of_le (hlam_pos S₀ (hUsub hS₀)) (Finset.single_le_sum hterm_nn hS₀)
    let Cw : ℝ := ∑ S ∈ W, lam S * if hS : S ∈ nontrivialCoalitions 𝒜 then d ⟨S, hS⟩ else 0
    let L : ℝ := ((∑ S ∈ nontrivialCoalitions 𝒜, lam S * v S) - v Finset.univ - Cw) / lamU
    refine (lemma_lin2u_repaired (hu.subset hUsub) hk_poly).mp
      (hasMinMaxUExcess_id_of_bddBelow hUsub hrem v hk_poly hk_ne ⟨L, fun x hx t ht ↦ ?_⟩)
    have hxpre : coalitionSum x Finset.univ = v Finset.univ :=
      mem_preimputations_iff.mp (lexiSet_subset_preimputations 𝒜 v u k hx)
    have hbal_x : ∑ S ∈ nontrivialCoalitions 𝒜, lam S * coalitionSum x S = v Finset.univ := by
      calc ∑ S ∈ nontrivialCoalitions 𝒜, lam S * coalitionSum x S
          = ∑ S ∈ nontrivialCoalitions 𝒜, lam S * ∑ i : N, charVec S i * x i := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [coalitionSum_eq_dotProduct_charVec]
        _ = ∑ S ∈ nontrivialCoalitions 𝒜, ∑ i : N, (lam S * charVec S i) * x i := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ i : N, (∑ S ∈ nontrivialCoalitions 𝒜, lam S * charVec S i) * x i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
        _ = ∑ i : N, charVec Finset.univ i * x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi := congrFun hlam_sum i
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
              rw [hi]
        _ = coalitionSum x Finset.univ := (coalitionSum_eq_dotProduct_charVec x Finset.univ).symm
        _ = v Finset.univ := hxpre
    have hsum_excess : ∑ S ∈ nontrivialCoalitions 𝒜, lam S * excess v S x =
        (∑ S ∈ nontrivialCoalitions 𝒜, lam S * v S) - v Finset.univ := by
      simp only [excess_apply, mul_sub, Finset.sum_sub_distrib, hbal_x]
    have hsplit : ∑ S ∈ nontrivialCoalitions 𝒜, lam S * excess v S x =
        (∑ S ∈ U, lam S * excess v S x) + ∑ S ∈ W, lam S * excess v S x := by
      have hunion : U ∪ W = nontrivialCoalitions 𝒜 := Finset.sdiff_union_of_subset hWsub
      have hdisj : Disjoint U W := disjoint_sdiff_self_left
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have hU_le : ∑ S ∈ U, lam S * excess v S x ≤ lamU * t := by
      calc ∑ S ∈ U, lam S * excess v S x
          ≤ ∑ S ∈ U, lam S * t :=
            Finset.sum_le_sum fun S hS ↦
              mul_le_mul_of_nonneg_left (ht S hS) (hlam_pos S (hUsub hS)).le
        _ = lamU * t := by rw [← Finset.sum_mul]
    have hW_eq : ∑ S ∈ W, lam S * excess v S x = Cw := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSA := hWsub hS
      simp only [hSA, ↓reduceDIte]
      rw [hd ⟨S, hSA⟩ hS x hx]
    rw [hsplit, hW_eq] at hsum_excess
    exact (div_le_iff₀' hlamU_pos).mpr (by linarith)
  intro k
  induction k with
  | zero =>
      have hk_poly := isConvexPolyhedron_preimputations (N := N) v
      have hk_ne := preimputations_nonempty (N := N) v
      exact ⟨hk_poly, hk_ne, fun hrem ↦ hstep_opt 0 hk_poly hk_ne hrem⟩
  | succ k ih =>
      rcases ih with ⟨hk_poly, hk_ne, hk_opt⟩
      have hsucc_poly_ne : TauCeti.IsConvexPolyhedron (lexiSet 𝒜 v u (k + 1)) ∧
          (lexiSet 𝒜 v u (k + 1)).Nonempty := by
        by_cases hrem : lexiRem 𝒜 v u k = ∅
        · have heq : lexiSet 𝒜 v u (k + 1) = lexiSet 𝒜 v u k := by
            change (lexiRec 𝒜 v u (k + 1)).1 = (lexiRec 𝒜 v u k).1
            rw [lexiRec_succ_of_empty_rem hrem]
          rw [heq]
          exact ⟨hk_poly, hk_ne⟩
        · have hremne : (lexiRem 𝒜 v u k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
          have hmin := hk_opt hremne
          obtain ⟨x₀, hx₀⟩ := exists_isOptimal_minMaxUExcessVal hmin
          obtain ⟨hx₀_mem, hx₀_le, _⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
          have heq : lexiSet 𝒜 v u (k + 1) =
              {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k,
                uExcess v u S x ≤ minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} := by
            change (lexiRec 𝒜 v u (k + 1)).1 = _
            rw [lexiRec_succ_of_hasMinMax hremne hmin]
          rw [heq]
          refine ⟨?_, ⟨x₀, hx₀_mem, fun S hS ↦ hx₀_le S ?_⟩⟩
          · have hUsub := lexiRem_subset 𝒜 v u k
            have hrem_nt : nontrivialCoalitions (lexiRem 𝒜 v u k) = lexiRem 𝒜 v u k :=
              nontrivialCoalitions_eq_self hUsub
            have htrange : minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) ∈
                utilityRange 𝒜 u := by
              rw [← utilityRange_subset_eq hu hUsub hremne]
              exact hx₀.mem_utilityRange (hrem_nt.symm ▸ hremne) (hu.subset hUsub)
            have hpoly_all :
                TauCeti.IsConvexPolyhedron
                  {x : N → ℝ | ∀ S ∈ lexiRem 𝒜 v u k,
                    uExcess v u S x ≤
                      minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} := by
              have hpoly_fin (U : Finset (Finset N)) (hU' : U ⊆ nontrivialCoalitions 𝒜) :
                  TauCeti.IsConvexPolyhedron
                    {x : N → ℝ | ∀ S ∈ U,
                      uExcess v u S x ≤
                        minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} := by
                classical
                induction U using Finset.induction_on with
                | empty =>
                    simpa using
                      (TauCeti.isConvexPolyhedron_univ : TauCeti.IsConvexPolyhedron Set.univ)
                | insert S U _ ih =>
                    have hSmem : S ∈ nontrivialCoalitions 𝒜 := hU' (Finset.mem_insert_self S U)
                    have hU'' : U ⊆ nontrivialCoalitions 𝒜 :=
                      fun T hT ↦ hU' (Finset.mem_insert_of_mem hT)
                    have heq_inter :
                        {x : N → ℝ | ∀ T ∈ insert S U,
                          uExcess v u T x ≤
                            minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} =
                        {x : N → ℝ | uExcess v u S x ≤
                          minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} ∩
                        {x : N → ℝ | ∀ T ∈ U,
                          uExcess v u T x ≤
                            minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} := by
                      ext x
                      simp
                    rw [heq_inter]
                    exact (isConvexPolyhedron_uExcess_le v hu hSmem htrange).inter (ih hU'')
              exact hpoly_fin _ hUsub
            have hset_eq :
                {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k,
                  uExcess v u S x ≤ minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} =
                lexiSet 𝒜 v u k ∩
                  {x : N → ℝ | ∀ S ∈ lexiRem 𝒜 v u k,
                    uExcess v u S x ≤
                      minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)} := by
              ext x
              simp
            rw [hset_eq]
            exact hk_poly.inter hpoly_all
          · rwa [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u k)]
      exact ⟨hsucc_poly_ne.1, hsucc_poly_ne.2,
        fun hrem ↦ hstep_opt (k + 1) hsucc_poly_ne.1 hsucc_poly_ne.2 hrem⟩

theorem isConvexPolyhedron_lexiSet [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ) :
    TauCeti.IsConvexPolyhedron (lexiSet 𝒜 v u k) :=
  (lexiStep_polyhedral_nonempty_and_opt hu hbal k).1

theorem lexiSet_nonempty [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ) :
    (lexiSet 𝒜 v u k).Nonempty :=
  (lexiStep_polyhedral_nonempty_and_opt hu hbal k).2.1

theorem hasMinMaxUExcess_lexiStep [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) :=
  (lexiStep_polyhedral_nonempty_and_opt hu hbal k).2.2 hrem

theorem lexiSet_succ_eq_of_hasMinMax {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : (lexiRem 𝒜 v u k).Nonempty)
    (hopt : HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)) :
    lexiSet 𝒜 v u (k + 1) =
      {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k,
        uExcess v u S x ≤ lexiOptVal 𝒜 v u (k + 1)} ∧
    lexiOptVal 𝒜 v u (k + 1) =
      minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) ∧
    lexiFixed 𝒜 v u (k + 1) = fixedCoalitionsAt 𝒜 v u (lexiSet 𝒜 v u (k + 1)) := by
  have hrec := lexiRec_succ_of_hasMinMax hrem hopt
  have hval : lexiOptVal 𝒜 v u (k + 1) =
      minMaxUExcessVal (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) := by
    change (lexiRec 𝒜 v u (k + 1)).2.2.2 = _
    rw [hrec]
  have hset : lexiSet 𝒜 v u (k + 1) =
      {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k,
        uExcess v u S x ≤ lexiOptVal 𝒜 v u (k + 1)} := by
    rw [hval]
    change (lexiRec 𝒜 v u (k + 1)).1 = _
    rw [hrec]
  have hfix : lexiFixed 𝒜 v u (k + 1) = fixedCoalitionsAt 𝒜 v u (lexiSet 𝒜 v u (k + 1)) := by
    change (lexiRec 𝒜 v u (k + 1)).2.2.1 = _
    rw [hrec, hset, hval]
  exact ⟨hset, hval, hfix⟩

theorem lexiSet_succ_eq_of_empty_rem {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : lexiRem 𝒜 v u k = ∅) :
    lexiSet 𝒜 v u (k + 1) = lexiSet 𝒜 v u k := by
  change (lexiRec 𝒜 v u (k + 1)).1 = (lexiRec 𝒜 v u k).1
  rw [lexiRec_succ_of_empty_rem hrem]

theorem lexiSet_succ_eq_empty_of_not_hasMinMax {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : (lexiRem 𝒜 v u k).Nonempty)
    (hopt : ¬ HasMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k)) :
    lexiSet 𝒜 v u (k + 1) = ∅ := by
  change (lexiRec 𝒜 v u (k + 1)).1 = ∅
  rw [lexiRec_succ_of_not_hasMinMax hrem hopt]

theorem lexiFixed_succ_of_empty_rem {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {k : ℕ} (hrem : lexiRem 𝒜 v u k = ∅) :
    lexiFixed 𝒜 v u (k + 1) = lexiFixed 𝒜 v u k := by
  change (lexiRec 𝒜 v u (k + 1)).2.2.1 = (lexiRec 𝒜 v u k).2.2.1
  rw [lexiRec_succ_of_empty_rem hrem]

theorem lexiCumFixed_succ_eq_union (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (k : ℕ) :
    lexiCumFixed 𝒜 v u (k + 1) = lexiCumFixed 𝒜 v u k ∪ lexiFixed 𝒜 v u (k + 1) := by
  rw [lexiCumFixed_eq_biUnion, lexiCumFixed_eq_biUnion]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.biUnion_insert, Finset.union_comm]

theorem exists_isOptimal_lexiStep [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    ∃ x₀, IsOptimalMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) x₀
      (lexiOptVal 𝒜 v u (k + 1)) := by
  have hmin := hasMinMaxUExcess_lexiStep hu hbal k hrem
  obtain ⟨_, hval, _⟩ := lexiSet_succ_eq_of_hasMinMax hrem hmin
  rw [hval]
  exact exists_isOptimal_minMaxUExcessVal hmin

theorem lexiOptVal_mem_utilityRange [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    lexiOptVal 𝒜 v u (k + 1) ∈ utilityRange 𝒜 u := by
  obtain ⟨x₀, hx₀⟩ := exists_isOptimal_lexiStep hu hbal k hrem
  have hUsub := lexiRem_subset 𝒜 v u k
  rw [← utilityRange_subset_eq hu hUsub hrem]
  exact hx₀.mem_utilityRange ((nontrivialCoalitions_eq_self hUsub).symm ▸ hrem) (hu.subset hUsub)

/-- Monotonicity of optimal LP values (`t_{k+1} ≤ t_k` for `1 ≤ k`, `main.tex:510`). -/
theorem lexiOptVal_antitone [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {k : ℕ} (hk : 1 ≤ k)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    lexiOptVal 𝒜 v u (k + 1) ≤ lexiOptVal 𝒜 v u k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hrem_m : (lexiRem 𝒜 v u m).Nonempty :=
    hrem.mono (lexiRem_antitone 𝒜 v u (Nat.le_succ m))
  obtain ⟨x₂, hx₂⟩ := exists_isOptimal_lexiStep hu hbal (m + 1) hrem
  obtain ⟨hx₂_mem, _, hx₂_min⟩ := isOptimalMinMaxUExcess_iff.mp hx₂
  have hx₂_in_succ : x₂ ∈ lexiSet 𝒜 v u (m + 1) := hx₂_mem
  have hmin_m := hasMinMaxUExcess_lexiStep hu hbal m hrem_m
  obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hrem_m hmin_m
  rw [hXeq] at hx₂_in_succ
  refine hx₂_min x₂ hx₂_mem (lexiOptVal 𝒜 v u (m + 1)) fun S hS ↦ ?_
  rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u (m + 1))] at hS
  exact hx₂_in_succ.2 S (lexiRem_antitone 𝒜 v u (Nat.le_succ m) hS)

/-- Every nonempty step `k + 1` fixes at least one previously unfixed coalition from `lexiRem k`. -/
theorem exists_mem_lexiFixed_succ_of_nonempty_rem [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    ∃ S ∈ lexiRem 𝒜 v u k, S ∈ lexiFixed 𝒜 v u (k + 1) := by
  by_contra hno
  push Not at hno
  have hmin := hasMinMaxUExcess_lexiStep hu hbal k hrem
  obtain ⟨x₀, hx₀⟩ := exists_isOptimal_lexiStep hu hbal k hrem
  obtain ⟨_, _, hx₀_min⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
  obtain ⟨hXeq, _, hWeq⟩ := lexiSet_succ_eq_of_hasMinMax hrem hmin
  let t := lexiOptVal 𝒜 v u (k + 1)
  have hUsub := lexiRem_subset 𝒜 v u k
  have htrange : t ∈ utilityRange 𝒜 u := lexiOptVal_mem_utilityRange hu hbal k hrem
  have hXsucc_conv : Convex ℝ (lexiSet 𝒜 v u (k + 1)) :=
    (isConvexPolyhedron_lexiSet hu hbal (k + 1)).convex
  have hXsucc_all_le : ∀ x ∈ lexiSet 𝒜 v u (k + 1), ∀ S ∈ lexiRem 𝒜 v u k,
      uExcess v u S x ≤ t := fun x hx S hS ↦ by
    rw [hXeq] at hx
    exact hx.2 S hS
  have hex_strict : ∀ S ∈ lexiRem 𝒜 v u k,
      ∃ w ∈ lexiSet 𝒜 v u (k + 1), uExcess v u S w < t := by
    intro S hS
    by_contra hnone
    push Not at hnone
    have hconst : ∀ x ∈ lexiSet 𝒜 v u (k + 1), uExcess v u S x = t := fun x hx ↦
      le_antisymm (hXsucc_all_le x hx S hS) (hnone x hx)
    exact hno S hS (hWeq ▸ mem_fixedCoalitionsAt_iff.mpr ⟨hUsub hS, t, hconst⟩)
  choose w hw_mem hw_lt using hex_strict
  let m : ℝ := ((lexiRem 𝒜 v u k).card : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hrem.card_pos
  let wAvg : N → ℝ :=
    fun i ↦ (∑ S ∈ lexiRem 𝒜 v u k, if hS : S ∈ lexiRem 𝒜 v u k then w S hS i else 0) / m
  have hwAvg_eq : wAvg = ∑ S ∈ lexiRem 𝒜 v u k,
      (m⁻¹) • (if hS : S ∈ lexiRem 𝒜 v u k then w S hS else 0) := by
    dsimp only [wAvg]
    ext i
    simp only [div_eq_inv_mul, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S ∈ lexiRem 𝒜 v u k
    · simp [hS]
    · simp [hS]
  have hwAvg_mem : wAvg ∈ lexiSet 𝒜 v u (k + 1) := by
    rw [hwAvg_eq]
    refine hXsucc_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_ (fun S hS ↦ ?_)
    · dsimp only [m]
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    · simpa [hS] using hw_mem S hS
  have hwAvg_in_k : wAvg ∈ lexiSet 𝒜 v u k := lexiSet_antitone 𝒜 v u (Nat.le_succ k) hwAvg_mem
  have hwAvg_lt : ∀ S ∈ lexiRem 𝒜 v u k, uExcess v u S wAvg < t := by
    intro S hS
    have hexc_eq : excess v S wAvg =
        (∑ T ∈ lexiRem 𝒜 v u k,
          excess v S (if hT : T ∈ lexiRem 𝒜 v u k then w T hT else 0)) / m := by
      have hsum_v : ∑ _T ∈ lexiRem 𝒜 v u k, v S = m * v S := by
        simp [Finset.sum_const, nsmul_eq_mul, m]
      have hsum_x : coalitionSum wAvg S =
          (∑ T ∈ lexiRem 𝒜 v u k,
            coalitionSum (if hT : T ∈ lexiRem 𝒜 v u k then w T hT else 0) S) / m := by
        dsimp only [wAvg]
        simp only [coalitionSum_apply, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hT : T ∈ lexiRem 𝒜 v u k
        · simp [hT]
        · simp [hT]
      simp only [excess_apply, hsum_x, Finset.sum_sub_distrib, hsum_v, sub_div,
        mul_div_cancel_left₀ _ hm_pos.ne']
    have hexc_lt : excess v S wAvg < uInv u S t := by
      rw [hexc_eq, div_lt_iff₀ hm_pos]
      have hle_each : ∀ T ∈ lexiRem 𝒜 v u k,
          excess v S (if hT : T ∈ lexiRem 𝒜 v u k then w T hT else 0) ≤ uInv u S t := by
        intro T hT
        simp only [hT, ↓reduceDIte]
        exact (u_le_iff_le_uInv hu (hUsub hS) htrange).mp
          (uExcess_apply v u S (w T hT) ▸ hXsucc_all_le (w T hT) (hw_mem T hT) S hS)
      have hlt_S :
          excess v S (if hT : S ∈ lexiRem 𝒜 v u k then w S hT else 0) < uInv u S t := by
        simp only [hS, ↓reduceDIte]
        have hu_lt := hw_lt S hS
        rw [uExcess_apply, ← u_uInv hu (hUsub hS) htrange] at hu_lt
        exact (hu.strictMono (hUsub hS)).lt_iff_lt.mp hu_lt
      calc ∑ T ∈ lexiRem 𝒜 v u k,
              excess v S (if hT : T ∈ lexiRem 𝒜 v u k then w T hT else 0)
          < ∑ _T ∈ lexiRem 𝒜 v u k, uInv u S t := Finset.sum_lt_sum hle_each ⟨S, hS, hlt_S⟩
        _ = uInv u S t * m := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm, m]
    rw [uExcess_apply, ← u_uInv hu (hUsub hS) htrange]
    exact hu.strictMono (hUsub hS) hexc_lt
  let t' : ℝ := (lexiRem 𝒜 v u k).sup' hrem fun S ↦ uExcess v u S wAvg
  obtain ⟨S₁, hS₁, hS₁eq⟩ :=
    Finset.exists_mem_eq_sup' hrem fun S ↦ uExcess v u S wAvg
  have ht_le : t ≤ t' := hx₀_min wAvg hwAvg_in_k t' fun S hS ↦ by
    rw [nontrivialCoalitions_eq_self hUsub] at hS
    exact Finset.le_sup' (fun T ↦ uExcess v u T wAvg) hS
  have ht'_lt : t' < t := by
    dsimp only [t']
    rw [hS₁eq]
    exact hwAvg_lt S₁ hS₁
  linarith

theorem lexiRem_card_succ_lt [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ)
    (hrem : (lexiRem 𝒜 v u k).Nonempty) :
    (lexiRem 𝒜 v u (k + 1)).card < (lexiRem 𝒜 v u k).card := by
  obtain ⟨S, hSrem, hSfix⟩ := exists_mem_lexiFixed_succ_of_nonempty_rem hu hbal k hrem
  have hSnot : S ∉ lexiRem 𝒜 v u (k + 1) := fun hmem ↦
    (Finset.mem_sdiff.mp hmem).2 (lexiFixed_subset_cum 𝒜 v u (k + 1) hSfix)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨lexiRem_antitone 𝒜 v u (Nat.le_succ k), fun heq ↦ hSnot (heq ▸ hSrem)⟩)

theorem lexiRem_card_le [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (k : ℕ) :
    (lexiRem 𝒜 v u k).card ≤ (nontrivialCoalitions 𝒜).card - k := by
  induction k with
  | zero => simp [lexiRem_zero]
  | succ k ih =>
      by_cases hrem : (lexiRem 𝒜 v u k).Nonempty
      · have hlt := lexiRem_card_succ_lt hu hbal k hrem
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hrem
        have hsub := lexiRem_antitone 𝒜 v u (Nat.le_succ k)
        rw [hrem, Finset.subset_empty] at hsub
        simp [hsub]

theorem lexiRem_eq_empty_of_le_card [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {k : ℕ}
    (hk : (nontrivialCoalitions 𝒜).card ≤ k) :
    lexiRem 𝒜 v u k = ∅ := by
  have hle := lexiRem_card_le (v := v) hu hbal k
  have hzero : (lexiRem 𝒜 v u k).card = 0 := by omega
  exact Finset.card_eq_zero.mp hzero

/-- **Stabilization characterization of the `u`-prenucleolus**: if `lexiRem 𝒜 v u k = ∅` (so every
coalition in `𝒜*` is already constant on `X_k`) and `X_k` is nonempty, then `N^*_u(v) = X_k`. -/
theorem uPrenucleolus_eq_lexiSet_of_stabilizes [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {k : ℕ}
    (hk : lexiRem 𝒜 v u k = ∅) :
    uPrenucleolus 𝒜 v u = lexiSet 𝒜 v u k := by
  have hk_ne : (lexiSet 𝒜 v u k).Nonempty := lexiSet_nonempty hu hbal k
  have hstep_sub : ∀ r ≤ k, ∀ x ∈ uPrenucleolus 𝒜 v u, x ∈ lexiSet 𝒜 v u r := by
    intro r hr x hxpren
    induction r with
    | zero => exact (mem_uPrenucleolus_iff.mp hxpren).1
    | succ r ih =>
        have hx_in_r : x ∈ lexiSet 𝒜 v u r := ih (Nat.le_of_succ_le hr)
        by_cases hrem : lexiRem 𝒜 v u r = ∅
        · rwa [lexiSet_succ_eq_of_empty_rem hrem]
        · have hremne : (lexiRem 𝒜 v u r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
          have hmin := hasMinMaxUExcess_lexiStep hu hbal r hremne
          obtain ⟨y, hy⟩ := exists_isOptimal_lexiStep hu hbal r hremne
          obtain ⟨hy_mem, hy_le, _⟩ := isOptimalMinMaxUExcess_iff.mp hy
          obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hremne hmin
          rw [hXeq]
          refine ⟨hx_in_r, fun S hS ↦ ?_⟩
          have hy_pre : y ∈ preimputations v := lexiSet_subset_preimputations 𝒜 v u r hy_mem
          have hle_lex : lexLE (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) :=
            (mem_uPrenucleolus_iff.mp hxpren).2 y hy_pre
          by_contra hgt
          rw [not_le] at hgt
          have hconst : ∀ T ∈ nontrivialCoalitions 𝒜 \ lexiRem 𝒜 v u r,
              uExcess v u T y = uExcess v u T x := by
            intro T hT
            have hTcum : T ∈ lexiCumFixed 𝒜 v u r := by
              have hsdiff := Finset.mem_sdiff.mp hT
              by_contra hnot
              exact hsdiff.2 (Finset.mem_sdiff.mpr ⟨hsdiff.1, hnot⟩)
            obtain ⟨c, hc⟩ := exists_const_on_lexiSet_of_mem_cumFixed hTcum
            rw [hc y hy_mem, hc x hx_in_r]
          let t₁ := lexiOptVal 𝒜 v u (r + 1)
          have ht_gt : t₁ < (lexiRem 𝒜 v u r).sup' hremne fun T ↦ uExcess v u T x :=
            lt_of_lt_of_le hgt (Finset.le_sup' (fun T ↦ uExcess v u T x) hS)
          obtain ⟨S₁, hS₁rem, hS₁eq⟩ :=
            Finset.exists_mem_eq_sup' hremne fun T ↦ uExcess v u T x
          let tₓ := (lexiRem 𝒜 v u r).sup' hremne fun T ↦ uExcess v u T x
          have hlt_yx : lexLT (uExcessVec 𝒜 v u y) (uExcessVec 𝒜 v u x) := by
            rw [lexLT_of_const_on_cumFixed_aux (lexiRem_subset 𝒜 v u r) hconst]
            refine ⟨tₓ, fun t ht ↦ ?_, ?_⟩
            · have hy_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ t ≤ uExcess v u T y) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro T hT
                have hT' : T ∈ nontrivialCoalitions (lexiRem 𝒜 v u r) := by
                  rwa [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u r)]
                linarith [hy_le T hT']
              have hx_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ t ≤ uExcess v u T x) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro T hT
                have hle := Finset.le_sup' (fun R ↦ uExcess v u R x) hT
                linarith
              rw [hy_empty, hx_empty]
            · have hy_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ tₓ ≤ uExcess v u T y) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro T hT
                have hT' : T ∈ nontrivialCoalitions (lexiRem 𝒜 v u r) := by
                  rwa [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u r)]
                linarith [hy_le T hT']
              have hS₁_mem : S₁ ∈ (lexiRem 𝒜 v u r).filter (fun T ↦ tₓ ≤ uExcess v u T x) := by
                refine Finset.mem_filter.mpr ⟨hS₁rem, ?_⟩
                dsimp only [tₓ]
                linarith [hS₁eq]
              rw [hy_empty, Finset.card_empty]
              exact Finset.card_pos.mpr ⟨S₁, hS₁_mem⟩
          exact not_lexLT_of_lexLE hle_lex hlt_yx
  apply Set.Subset.antisymm
  · exact fun x hx ↦ hstep_sub k le_rfl x hx
  · intro x hx
    rw [mem_uPrenucleolus_iff]
    refine ⟨lexiSet_subset_preimputations 𝒜 v u k hx, fun y hy ↦ ?_⟩
    by_contra hnot
    have hyx : lexLE (uExcessVec 𝒜 v u y) (uExcessVec 𝒜 v u x) :=
      (lexLE_total _ _).resolve_left hnot
    rcases lexLE_iff.mp hyx with heq_vec | hlt_yx
    · exact hnot (heq_vec ▸ lexLE_refl _)
    have hy_all : ∀ r ≤ k, y ∈ lexiSet 𝒜 v u r := by
      intro r hr
      induction r with
      | zero => exact hy
      | succ r ih =>
          have hy_r : y ∈ lexiSet 𝒜 v u r := ih (Nat.le_of_succ_le hr)
          by_cases hrem : lexiRem 𝒜 v u r = ∅
          · rwa [lexiSet_succ_eq_of_empty_rem hrem]
          · have hremne : (lexiRem 𝒜 v u r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
            have hmin := hasMinMaxUExcess_lexiStep hu hbal r hremne
            obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hremne hmin
            rw [hXeq]
            refine ⟨hy_r, fun S hS ↦ ?_⟩
            have hx_r1 : x ∈ lexiSet 𝒜 v u (r + 1) :=
              lexiSet_antitone 𝒜 v u hr hx
            rw [hXeq] at hx_r1
            have hx_r : x ∈ lexiSet 𝒜 v u r := hx_r1.1
            have hconst : ∀ T ∈ nontrivialCoalitions 𝒜 \ lexiRem 𝒜 v u r,
                uExcess v u T y = uExcess v u T x := by
              intro T hT
              have hTcum : T ∈ lexiCumFixed 𝒜 v u r := by
                have hsdiff := Finset.mem_sdiff.mp hT
                by_contra hnot'
                exact hsdiff.2 (Finset.mem_sdiff.mpr ⟨hsdiff.1, hnot'⟩)
              obtain ⟨c, hc⟩ := exists_const_on_lexiSet_of_mem_cumFixed hTcum
              rw [hc y hy_r, hc x hx_r]
            by_contra hgt
            rw [not_le] at hgt
            let t₁ := lexiOptVal 𝒜 v u (r + 1)
            let t_y := (lexiRem 𝒜 v u r).sup' hremne fun T ↦ uExcess v u T y
            obtain ⟨S₁, hS₁rem, hS₁eq⟩ :=
              Finset.exists_mem_eq_sup' hremne fun T ↦ uExcess v u T y
            have hlt_xy : lexLT (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) := by
              rw [lexLT_of_const_on_cumFixed_aux (lexiRem_subset 𝒜 v u r)
                fun T hT ↦ (hconst T hT).symm]
              refine ⟨t_y, fun t ht ↦ ?_, ?_⟩
              · have hx_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ t ≤ uExcess v u T x) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro T hT
                  have ht₁_lt_t : t₁ < t :=
                    lt_of_lt_of_le (lt_of_lt_of_le hgt
                      (Finset.le_sup' (fun R ↦ uExcess v u R y) hS)) ht.le
                  linarith [hx_r1.2 T hT]
                have hy_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ t ≤ uExcess v u T y) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro T hT
                  have hle := Finset.le_sup' (fun R ↦ uExcess v u R y) hT
                  linarith
                rw [hx_empty, hy_empty]
              · have hx_empty : (lexiRem 𝒜 v u r).filter (fun T ↦ t_y ≤ uExcess v u T x) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro T hT
                  have ht₁_lt_ty : t₁ < t_y :=
                    lt_of_lt_of_le hgt (Finset.le_sup' (fun R ↦ uExcess v u R y) hS)
                  linarith [hx_r1.2 T hT]
                have hS₁_mem : S₁ ∈ (lexiRem 𝒜 v u r).filter (fun T ↦ t_y ≤ uExcess v u T y) := by
                  refine Finset.mem_filter.mpr ⟨hS₁rem, ?_⟩
                  dsimp only [t_y]
                  linarith [hS₁eq]
                rw [hx_empty, Finset.card_empty]
                exact Finset.card_pos.mpr ⟨S₁, hS₁_mem⟩
            exact not_lexLT_of_lexLE hyx hlt_xy
    have hy_k : y ∈ lexiSet 𝒜 v u k := hy_all k le_rfl
    have heq_vec : uExcessVec 𝒜 v u y = uExcessVec 𝒜 v u x := by
      rw [uExcessVec_eq_iff_card]
      intro t
      congr 1
      refine Finset.filter_congr fun S hS ↦ ?_
      have hScum : S ∈ lexiCumFixed 𝒜 v u k := by
        by_contra hnot'
        have hmem : S ∈ lexiRem 𝒜 v u k := Finset.mem_sdiff.mpr ⟨hS, hnot'⟩
        rw [hk] at hmem
        exact Finset.notMem_empty S hmem
      obtain ⟨c, hc⟩ := exists_const_on_lexiSet_of_mem_cumFixed hScum
      rw [hc y hy_k, hc x hx]
    rw [heq_vec] at hlt_yx
    exact not_lexLT_of_lexLE (lexLE_refl _) hlt_yx

/-- **Repaired lexicographic center stabilization and `thm:charupren`**: for any game `v` on
`[Nonempty N]` with utility function family `u` and balanced `𝒜*`, the sequence `lexiSet`
stabilizes at some `kStar ≤ |𝒜*|` to a nonempty set equal to `uPrenucleolus 𝒜 v u`. -/
theorem lexiSet_stabilizes [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) :
    ∃ kStar ≤ (nontrivialCoalitions 𝒜).card,
      (∀ l ≥ kStar, lexiSet 𝒜 v u l = lexiSet 𝒜 v u kStar) ∧
      (lexiSet 𝒜 v u kStar).Nonempty ∧
      uPrenucleolus 𝒜 v u = lexiSet 𝒜 v u kStar := by
  let kStar := (nontrivialCoalitions 𝒜).card
  have hrem0 : lexiRem 𝒜 v u kStar = ∅ := lexiRem_eq_empty_of_le_card hu hbal le_rfl
  refine ⟨kStar, le_rfl, fun l hl ↦ ?_, lexiSet_nonempty hu hbal kStar,
    uPrenucleolus_eq_lexiSet_of_stabilizes hu hbal hrem0⟩
  induction l with
  | zero =>
      have hk0 : kStar = 0 := Nat.le_zero.mp hl
      simp [hk0]
  | succ l ih =>
      rcases Nat.eq_or_lt_of_le hl with heq | hlt
      · rw [← heq]
      · have hle : kStar ≤ l := Nat.lt_succ_iff.mp hlt
        have hrem_l : lexiRem 𝒜 v u l = ∅ :=
          Finset.subset_empty.mp ((lexiRem_antitone 𝒜 v u hle).trans_eq hrem0)
        rw [lexiSet_succ_eq_of_empty_rem hrem_l, ih hle]

theorem uPrenucleolus_eq_lexiSet_of_isBalancedSystem [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) :
    uPrenucleolus 𝒜 v u = lexiSet 𝒜 v u (nontrivialCoalitions 𝒜).card :=
  uPrenucleolus_eq_lexiSet_of_stabilizes hu hbal (lexiRem_eq_empty_of_le_card hu hbal le_rfl)

/-- **Erratum counterexample to unconditional `main.tex:510` and `thm:charupren`**: when `𝒜*` is
not balanced, `LP1` has no optimal solution (`lexiSet 𝒜 v u k = ∅` for all `k ≥ 1`) and
`uPrenucleolus 𝒜 v u = ∅`, even though `𝒜` is feasible, `v` is a TU-game, and `u = idUtility`. -/
theorem exists_counterexample_thm_charupren :
    ∃ (𝒜 : Finset (Finset (Fin 2))) (v : Finset (Fin 2) → ℝ) (u : Finset (Fin 2) → ℝ → ℝ),
      IsFeasibleCoalitions 𝒜 ∧ IsTUGame v ∧ IsUtilityFn 𝒜 u ∧
        ¬ IsBalancedSystem (nontrivialCoalitions 𝒜) ∧
        ¬ HasMinMaxUExcess 𝒜 v u (preimputations v) ∧
        (∀ k : ℕ, 1 ≤ k → lexiSet 𝒜 v u k = ∅) ∧
        uPrenucleolus 𝒜 v u = ∅ := by
  let 𝒜 : Finset (Finset (Fin 2)) := {∅, {0}, Finset.univ}
  let v : Finset (Fin 2) → ℝ := fun _ ↦ 0
  let u : Finset (Fin 2) → ℝ → ℝ := idUtility
  have h𝒜nt : nontrivialCoalitions 𝒜 = {{0}} := by
    rw [nontrivialCoalitions_def]
    decide
  have h0mem : ({0} : Finset (Fin 2)) ∈ nontrivialCoalitions 𝒜 := by rw [h𝒜nt]; simp
  refine ⟨𝒜, v, u, by rw [isFeasibleCoalitions_iff]; decide, by rw [isTUGame_iff],
    idUtility_isUtilityFn 𝒜, ?_, ?_, ?_, ?_⟩
  · intro hbal
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
    obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
    have h1 := congrFun hlam_sum 1
    simp only [h𝒜nt, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Finset.mem_singleton, Fin.one_eq_zero_iff, Finset.mem_univ, ↓reduceIte] at h1
    norm_num at h1
  · intro hhas
    obtain ⟨x₀, t₀, hx₀⟩ := hasMinMaxUExcess_iff.mp hhas
    obtain ⟨_, _, hmin⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
    have hle := hmin ![1 - t₀, t₀ - 1] (by
      rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_two]
      simp [v]) (t₀ - 1) fun S hS ↦ by
        rw [h𝒜nt, Finset.mem_singleton] at hS
        subst hS
        simp only [uExcess_apply, excess_apply, u, idUtility_apply, coalitionSum_singleton, v]
        change 0 - (1 - t₀) ≤ t₀ - 1
        linarith
    linarith
  · intro k hk
    have hstep1 : lexiSet 𝒜 v u 1 = ∅ := by
      have hremne : (lexiRem 𝒜 v u 0).Nonempty := by
        rw [lexiRem_zero, h𝒜nt]
        exact ⟨{0}, Finset.mem_singleton_self _⟩
      have hno : ¬ HasMinMaxUExcess (lexiRem 𝒜 v u 0) v u (lexiSet 𝒜 v u 0) := by
        rw [lexiRem_zero, lexiSet_zero, hasMinMaxUExcess_iff]
        rintro ⟨x₀, t₀, hx₀⟩
        obtain ⟨_, _, hmin⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
        have hle := hmin ![1 - t₀, t₀ - 1] (by
          rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_two]
          simp [v]) (t₀ - 1) fun S hS ↦ by
            rw [nontrivialCoalitions_eq_self (Finset.Subset.rfl : nontrivialCoalitions 𝒜 ⊆ _),
              h𝒜nt, Finset.mem_singleton] at hS
            subst hS
            simp only [uExcess_apply, excess_apply, u, idUtility_apply, coalitionSum_singleton, v]
            change 0 - (1 - t₀) ≤ t₀ - 1
            linarith
        linarith
      change (lexiRec 𝒜 v u 1).1 = ∅
      rw [lexiRec_succ_of_not_hasMinMax hremne hno]
    exact Set.subset_empty_iff.mp ((lexiSet_antitone 𝒜 v u hk).trans_eq hstep1)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hxpren
    have hbal := isBalancedSystem_of_uPrenucleolus_nonempty ⟨{0}, h0mem⟩
      (idUtility_isUtilityFn 𝒜) ⟨x, hxpren⟩
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
    have h1 := congrFun (isBalancingWeights_iff.mp hlam).2 1
    simp only [h𝒜nt, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Finset.mem_singleton, Fin.one_eq_zero_iff, Finset.mem_univ, ↓reduceIte] at h1
    norm_num at h1

end LexiCenterMain

section ExistenceTheorems

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **Sufficient condition for nonempty `u`-prenucleolus** (`\label{th:Katsev2}`): if `𝒜*` is a
balanced coalition system and `[Nonempty N]`, then `uPrenucleolus 𝒜 v u` is nonempty. -/
theorem uPrenucleolus_nonempty_of_isBalancedSystem [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) :
    (uPrenucleolus 𝒜 v u).Nonempty := by
  rw [uPrenucleolus_eq_lexiSet_of_isBalancedSystem hu hbal]
  exact lexiSet_nonempty hu hbal _

/-- **Generalized Katsev–Yanovskaya nonemptiness characterization** (`\label{th:Katsew}`): when
`𝒜*` is nonempty on `[Nonempty N]`, `uPrenucleolus 𝒜 v u` is nonempty if and only if `𝒜*` is a
balanced coalition system. -/
theorem uPrenucleolus_nonempty_iff_isBalancedSystem [Nonempty N] {𝒜 : Finset (Finset N)}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) :
    (uPrenucleolus 𝒜 v u).Nonempty ↔ IsBalancedSystem (nontrivialCoalitions 𝒜) :=
  ⟨isBalancedSystem_of_uPrenucleolus_nonempty h𝒜ne hu,
    uPrenucleolus_nonempty_of_isBalancedSystem hu⟩

end ExistenceTheorems

section UnicityTheorem

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The `|𝒜| × |N|` characteristic matrix `X(𝒜)` whose rows are `charVec S` for `S ∈ 𝒜`. -/
def charMatrix (𝒜 : Finset (Finset N)) : Matrix ↥𝒜 N ℝ :=
  fun S i ↦ charVec S.1 i

omit [Fintype N] in
theorem charMatrix_apply (𝒜 : Finset (Finset N)) (S : ↥𝒜) (i : N) :
    charMatrix 𝒜 S i = charVec S.1 i := by
  rfl

/-- For a feasible collection `𝒜` with `𝒜* ≠ ∅`, `𝒜` is balanced if and only if `𝒜*` is
balanced. -/
theorem isBalancedSystem_iff_nontrivialCoalitions {𝒜 : Finset (Finset N)}
    (h𝒜feas : IsFeasibleCoalitions 𝒜) (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) :
    IsBalancedSystem 𝒜 ↔ IsBalancedSystem (nontrivialCoalitions 𝒜) := by
  obtain ⟨h_empty_mem, huniv_mem⟩ := isFeasibleCoalitions_iff.mp h𝒜feas
  have huniv_not_nt : Finset.univ ∉ nontrivialCoalitions 𝒜 := by simp
  have h_empty_not_nt : (∅ : Finset N) ∉ nontrivialCoalitions 𝒜 := by simp
  have h_empty_ne_univ : (∅ : Finset N) ≠ Finset.univ := by
    intro h
    obtain ⟨S₀, hS₀⟩ := h𝒜ne
    exact (mem_nontrivialCoalitions_iff.mp hS₀).2.1
      (Finset.subset_empty.mp ((Finset.subset_univ S₀).trans_eq h.symm))
  have h𝒜_eq : 𝒜 = insert ∅ (insert Finset.univ (nontrivialCoalitions 𝒜)) := by
    ext S
    simp only [Finset.mem_insert, mem_nontrivialCoalitions_iff]
    by_cases h0 : S = ∅
    · simp [h0, h_empty_mem]
    · by_cases h1 : S = Finset.univ
      · simp [h1, huniv_mem]
      · simp [h0, h1]
  constructor
  · intro hbal
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
    obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
    obtain ⟨S₀, hS₀⟩ := h𝒜ne
    have hS₀_ne : S₀.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS₀).2.1
    obtain ⟨i₀, hi₀S₀⟩ := hS₀_ne
    have hsum_i₀ := congrFun hlam_sum i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_i₀
    have hsub_le : lam Finset.univ * charVec Finset.univ i₀ + lam S₀ * charVec S₀ i₀ ≤
        ∑ S ∈ 𝒜, lam S * charVec S i₀ := by
      have hne_univ_S₀ : Finset.univ ≠ S₀ := fun h ↦ by
        apply huniv_not_nt
        rw [h]
        exact hS₀
      have hpair : lam Finset.univ * charVec Finset.univ i₀ + lam S₀ * charVec S₀ i₀ =
          ∑ S ∈ ({Finset.univ, S₀} : Finset (Finset N)), lam S * charVec S i₀ := by
        rw [Finset.sum_pair hne_univ_S₀]
      rw [hpair]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S hS _ ↦ mul_nonneg (hlam_pos S hS).le
        (by simp [charVec_apply]; split_ifs <;> norm_num)
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact huniv_mem
      · exact nontrivialCoalitions_subset 𝒜 hS₀
    have huniv_i₀ : charVec Finset.univ i₀ = 1 := by simp [charVec_apply]
    have hS₀_i₀ : charVec S₀ i₀ = 1 := by simp [charVec_apply, hi₀S₀]
    rw [huniv_i₀, mul_one, hS₀_i₀, mul_one] at hsub_le
    rw [huniv_i₀] at hsum_i₀
    have hS₀_pos : 0 < lam S₀ := hlam_pos S₀ (nontrivialCoalitions_subset 𝒜 hS₀)
    have hdenom_pos : 0 < 1 - lam Finset.univ := by linarith
    refine isBalancedSystem_iff.mpr
      ⟨fun S ↦ lam S / (1 - lam Finset.univ), isBalancingWeights_iff.mpr ⟨fun S hS ↦
        div_pos (hlam_pos S (nontrivialCoalitions_subset 𝒜 hS)) hdenom_pos, ?_⟩⟩
    have hsplit : ∑ S ∈ 𝒜, lam S • charVec S =
        lam Finset.univ • charVec Finset.univ +
          ∑ S ∈ nontrivialCoalitions 𝒜, lam S • charVec S := by
      conv_lhs => rw [h𝒜_eq]
      rw [Finset.sum_insert (by simp [h_empty_not_nt, h_empty_ne_univ]),
        Finset.sum_insert huniv_not_nt]
      have hchar0 : charVec (∅ : Finset N) = 0 := by ext i; simp [charVec_apply]
      rw [hchar0, smul_zero, zero_add]
    rw [hsplit] at hlam_sum
    have hnt_sum : ∑ S ∈ nontrivialCoalitions 𝒜, lam S • charVec S =
        (1 - lam Finset.univ) • charVec Finset.univ := by
      ext i
      have hi := congrFun hlam_sum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    calc ∑ S ∈ nontrivialCoalitions 𝒜, (lam S / (1 - lam Finset.univ)) • charVec S
        = (1 - lam Finset.univ)⁻¹ • ∑ S ∈ nontrivialCoalitions 𝒜, lam S • charVec S := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [div_eq_inv_mul, smul_smul]
      _ = charVec Finset.univ := by
            rw [hnt_sum, smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
  · intro hbal
    obtain ⟨μ, hμ⟩ := isBalancedSystem_iff.mp hbal
    obtain ⟨hμ_pos, hμ_sum⟩ := isBalancingWeights_iff.mp hμ
    let lam : Finset N → ℝ := fun S ↦
      if S = ∅ then 1 else if S = Finset.univ then 1 / 2 else μ S / 2
    refine isBalancedSystem_iff.mpr ⟨lam, isBalancingWeights_iff.mpr ⟨fun S hS ↦ ?_, ?_⟩⟩
    · dsimp only [lam]
      split_ifs with h0 h1
      · exact zero_lt_one
      · positivity
      · exact half_pos (hμ_pos S (mem_nontrivialCoalitions_iff.mpr ⟨hS, h0, h1⟩))
    · conv_lhs => rw [h𝒜_eq]
      rw [Finset.sum_insert (by simp [h_empty_not_nt, h_empty_ne_univ]),
        Finset.sum_insert huniv_not_nt]
      have hchar0 : charVec (∅ : Finset N) = 0 := by ext i; simp [charVec_apply]
      rw [hchar0, smul_zero, zero_add]
      have hlam_univ : lam Finset.univ = 1 / 2 := by
        simp [lam, h_empty_ne_univ.symm]
      have hlam_nt : ∑ S ∈ nontrivialCoalitions 𝒜, lam S • charVec S =
          (1 / 2 : ℝ) • ∑ S ∈ nontrivialCoalitions 𝒜, μ S • charVec S := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hS' := mem_nontrivialCoalitions_iff.mp hS
        simp only [lam, hS'.2.1, hS'.2.2, ↓reduceIte]
        have hdiv : μ S / 2 = (1 / 2 : ℝ) * μ S := by ring
        rw [hdiv, smul_smul]
      rw [hlam_univ, hlam_nt, hμ_sum, ← add_smul]
      norm_num

private lemma rank_charMatrix_eq_card_iff_ker_eq_bot (𝒜 : Finset (Finset N)) :
    (charMatrix 𝒜).rank = Fintype.card N ↔
      ∀ z : N → ℝ, (∀ S ∈ 𝒜, coalitionSum z S = 0) → z = 0 := by
  have hrk := (charMatrix 𝒜).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at hrk
  have hle : (charMatrix 𝒜).rank ≤ Fintype.card N := Matrix.rank_le_card_width _
  have hker_eq : LinearMap.ker (charMatrix 𝒜).mulVecLin = ⊥ ↔
      ∀ z : N → ℝ, (∀ S ∈ 𝒜, coalitionSum z S = 0) → z = 0 := by
    rw [LinearMap.ker_eq_bot']
    refine forall_congr' fun z ↦ ?_
    have hz : (charMatrix 𝒜).mulVecLin z = 0 ↔ ∀ S ∈ 𝒜, coalitionSum z S = 0 := by
      simp only [funext_iff, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, charMatrix_apply,
        Pi.zero_apply, Subtype.forall]
      refine forall₂_congr fun S _ ↦ ?_
      rw [coalitionSum_eq_dotProduct_charVec]
    rw [hz]
  rw [← hker_eq, ← Submodule.finrank_eq_zero]
  omega

/-- **Unicity characterization of the `u`-prenucleolus** (`\label{sec:unicity}`, Section 7):
given `[Nonempty N]`, `IsFeasibleCoalitions 𝒜`, balanced `𝒜`, and utility family `u`,
`uPrenucleolus 𝒜 v u` is a singleton if and only if `rank (charMatrix 𝒜) = |N|`. -/
theorem existsUnique_mem_uPrenucleolus_iff_rank_eq_card [Nonempty N] {𝒜 : Finset (Finset N)}
    (h𝒜feas : IsFeasibleCoalitions 𝒜) (hbal : IsBalancedSystem 𝒜)
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) :
    (∃! x, x ∈ uPrenucleolus 𝒜 v u) ↔ (charMatrix 𝒜).rank = Fintype.card N := by
  have huniv_mem : Finset.univ ∈ 𝒜 := (isFeasibleCoalitions_iff.mp h𝒜feas).2
  have hne : (uPrenucleolus 𝒜 v u).Nonempty := by
    by_cases h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty
    · exact uPrenucleolus_nonempty_of_isBalancedSystem hu
        ((isBalancedSystem_iff_nontrivialCoalitions h𝒜feas h𝒜ne).mp hbal)
    · rw [Finset.not_nonempty_iff_eq_empty] at h𝒜ne
      obtain ⟨x₀, hx₀⟩ := preimputations_nonempty (N := N) v
      refine ⟨x₀, mem_uPrenucleolus_iff.mpr ⟨hx₀, fun y _ ↦ ?_⟩⟩
      rw [show uExcessVec 𝒜 v u x₀ = uExcessVec 𝒜 v u y from funext fun k ↦
        Fin.elim0 (k.cast (by rw [h𝒜ne, Finset.card_empty]))]
      exact lexLE_refl _
  rw [rank_charMatrix_eq_card_iff_ker_eq_bot]
  constructor
  · rintro ⟨x, hx, huniq⟩ z hz
    by_contra hz0
    let y : N → ℝ := x + z
    have hypre : y ∈ preimputations v := by
      rw [mem_preimputations_iff, coalitionSum_add,
        mem_preimputations_iff.mp (mem_uPrenucleolus_iff.mp hx).1, hz _ huniv_mem, add_zero]
    have hy_vec : uExcessVec 𝒜 v u y = uExcessVec 𝒜 v u x := by
      rw [uExcessVec_eq_iff_card]
      intro t
      congr 1
      refine Finset.filter_congr fun S hS ↦ ?_
      have hS_sum : coalitionSum y S = coalitionSum x S := by
        rw [coalitionSum_add, hz S (nontrivialCoalitions_subset 𝒜 hS), add_zero]
      simp only [uExcess_apply, excess_apply, hS_sum]
    have hypren : y ∈ uPrenucleolus 𝒜 v u := mem_uPrenucleolus_iff.mpr ⟨hypre, fun w hw ↦
      hy_vec ▸ (mem_uPrenucleolus_iff.mp hx).2 w hw⟩
    have hyx : y = x := huniq y hypren
    exact hz0 (by simpa [y] using sub_eq_zero.mpr hyx)
  · intro hker
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    by_contra hne_yx
    have hxpre := (mem_uPrenucleolus_iff.mp hx).1
    have hypre := (mem_uPrenucleolus_iff.mp hy).1
    have hdiff : ∃ S ∈ nontrivialCoalitions 𝒜, coalitionSum y S ≠ coalitionSum x S := by
      by_contra hnone
      push Not at hnone
      apply hne_yx
      have hz0 : y - x = 0 := hker (y - x) fun S hS ↦ by
        rw [coalitionSum_sub, sub_eq_zero]
        by_cases h_empty : S = ∅
        · subst h_empty; simp
        · by_cases huniv : S = Finset.univ
          · subst huniv
            rw [mem_preimputations_iff.mp hypre, mem_preimputations_iff.mp hxpre]
          · exact hnone S (mem_nontrivialCoalitions_iff.mpr ⟨hS, h_empty, huniv⟩)
      exact sub_eq_zero.mp hz0
    let z : N → ℝ := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x
    have hzpre : z ∈ preimputations v := by
      rw [mem_preimputations_iff, coalitionSum_add, coalitionSum_smul, coalitionSum_smul,
        mem_preimputations_iff.mp hypre, mem_preimputations_iff.mp hxpre]
      ring
    have heq_vec : uExcessVec 𝒜 v u y = uExcessVec 𝒜 v u x :=
      lexLE_antisymm ((mem_uPrenucleolus_iff.mp hy).2 x hxpre)
        ((mem_uPrenucleolus_iff.mp hx).2 y hypre)
    have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    have heq_val : ∀ S ∈ nontrivialCoalitions 𝒜,
        uExcess v u S y = uExcess v u S x → uExcess v u S z = uExcess v u S y := by
      intro S hS hxy
      rw [uExcess_apply, uExcess_apply] at hxy
      have hex_eq : excess v S y = excess v S x := (hu.strictMono hS).injective hxy
      have hcomb : (1 / 2 : ℝ) * excess v S y + (1 / 2 : ℝ) * excess v S x = excess v S y := by
        rw [hex_eq]; ring
      dsimp only [z]
      rw [uExcess_apply, uExcess_apply, excess_affine_comb v S y x hhalf, hcomb]
    have hstrict : ∀ S ∈ nontrivialCoalitions 𝒜,
        uExcess v u S y ≠ uExcess v u S x →
          uExcess v u S z < max (uExcess v u S y) (uExcess v u S x) := by
      intro S hS hxy
      have hex_ne : excess v S y ≠ excess v S x := fun h ↦ by
        rw [uExcess_apply, uExcess_apply, h] at hxy
        exact hxy rfl
      dsimp only [z]
      rw [uExcess_apply, uExcess_apply, uExcess_apply, excess_affine_comb v S y x hhalf]
      rcases lt_or_gt_of_ne hex_ne with hlt | hgt
      · have hex_lt : (1 / 2 : ℝ) * excess v S y + (1 / 2 : ℝ) * excess v S x < excess v S x := by
          linarith
        exact lt_max_of_lt_right (hu.strictMono hS hex_lt)
      · have hex_lt : (1 / 2 : ℝ) * excess v S y + (1 / 2 : ℝ) * excess v S x < excess v S y := by
          linarith
        exact lt_max_of_lt_left (hu.strictMono hS hex_lt)
    obtain ⟨S₀, hS₀, hS₀ne⟩ := hdiff
    have hu_diff : ∃ S ∈ nontrivialCoalitions 𝒜, uExcess v u S y ≠ uExcess v u S x :=
      ⟨S₀, hS₀, fun h ↦ hS₀ne (by
        rw [uExcess_apply, uExcess_apply] at h
        have hex := (hu.strictMono hS₀).injective h
        simp only [excess_apply] at hex
        linarith)⟩
    have hlt_lex := uExcessVec_strict_midpoint_lexLT heq_vec heq_val hstrict hu_diff
    rw [heq_vec] at hlt_lex
    exact not_lexLT_of_lexLE ((mem_uPrenucleolus_iff.mp hx).2 z hzpre) hlt_lex

theorem existsUnique_mem_uPrenucleolus_iff_rank_eq_card_nontrivial [Nonempty N]
    {𝒜 : Finset (Finset N)} (h𝒜feas : IsFeasibleCoalitions 𝒜)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) :
    (∃! x, x ∈ uPrenucleolus 𝒜 v u) ↔ (charMatrix 𝒜).rank = Fintype.card N :=
  existsUnique_mem_uPrenucleolus_iff_rank_eq_card h𝒜feas
    ((isBalancedSystem_iff_nontrivialCoalitions h𝒜feas (isBalancedSystem_nonempty hbal)).mpr hbal)
    hu

end UnicityTheorem

end Papers.arxiv_2407_15372
