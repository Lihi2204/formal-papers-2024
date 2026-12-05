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

public import Papers.arxiv_2407_15372.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith

/-!
# Generalized Bondareva–Shapley Theorem and Min-Max $\mathbf{u}$-Excess Attainment

This module formalizes Sections 4 and 5 (initial lemmas) of Dornai and Pintér
(`arXiv:2407.15372v1`):

- Polyhedral linear-programming attainment (`exists_min_dotProduct_of_isConvexPolyhedron`) and
  convex-polyhedron representations of half-spaces, preimputations, and excess level sets.
- Section 4 (`\label{sec:balanced}`): characterization of nonempty $\mathbf{u}$-cores via
  $\mathbf{u}$-balancedness (`uCore_nonempty_iff_isUBalanced`), together with degenerate range
  cases (`uCore_eq_preimputations_of_utilityRange_neg`, `uCore_eq_empty_of_utilityRange_pos`).
- Section 5 (`\label{sec:lexi}`): repaired polyhedral equivalence of min-max $\mathbf{u}$-excess
  existence (`lemma_lin2u_repaired`, `lemma_lexi_repaired`), together with a counterexample
  (`exists_counterexample_lemma_lin2u_lexi`) showing that the original statements fail on
  closed convex subsets `X ⊆ preimputations v` without polyhedrality.

## Main declarations

- `Papers.«arxiv-2407.15372».exists_min_dotProduct_of_isConvexPolyhedron`
- `Papers.«arxiv-2407.15372».isConvexPolyhedron_preimputations`,
  `Papers.«arxiv-2407.15372».isConvexPolyhedron_uExcess_le`
- `Papers.«arxiv-2407.15372».uCore_nonempty_iff_isUBalanced`
- `Papers.«arxiv-2407.15372».IsOptimalMinMaxUExcess`,
  `Papers.«arxiv-2407.15372».HasMinMaxUExcess`
- `Papers.«arxiv-2407.15372».lemma_lin2u_repaired`,
  `Papers.«arxiv-2407.15372».lemma_lexi_repaired`,
  `Papers.«arxiv-2407.15372».exists_counterexample_lemma_lin2u_lexi`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`):
- Section 4 (`\label{sec:balanced}`), lines 287–369.
- Section 5 (`\label{sec:lexi}`), `\label{lemma:lin2u}` and `\label{lemma:lexi}`, lines 371–456.

Note: `lemma:lin2u` and `lemma:lexi` are stated in the paper for arbitrary subsets `X ⊆ I*(v)`
(without polyhedrality); `exists_counterexample_lemma_lin2u_lexi` refutes that general claim even
for nonempty closed convex `X`, and `lemma_lin2u_repaired` / `lemma_lexi_repaired` establish
the sharp polyhedral repair under `TauCeti.IsConvexPolyhedron X`. All results use standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators Matrix

section PolyhedralLP

private noncomputable def dotProductCLM {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j : κ, c j • ContinuousLinearMap.proj j

private lemma dotProductCLM_apply {κ : Type*} [Fintype κ] (c x : κ → ℝ) :
    dotProductCLM c x = c ⬝ᵥ x := by simp [dotProductCLM, dotProduct]

private noncomputable def optionProjNCLM (N : Type*) : (Option N → ℝ) →L[ℝ] (N → ℝ) :=
  ContinuousLinearMap.pi fun i : N ↦ ContinuousLinearMap.proj (some i)

/-- A closed half-space `{x : κ → ℝ | c ⬝ᵥ x ≤ r}` is a convex polyhedron. -/
theorem isConvexPolyhedron_dotProduct_le {κ : Type*} [Fintype κ] (c : κ → ℝ) (r : ℝ) :
    TauCeti.IsConvexPolyhedron {x : κ → ℝ | c ⬝ᵥ x ≤ r} := by
  let g : (κ → ℝ) →ᴬ[ℝ] ℝ :=
    (dotProductCLM c).toContinuousAffineMap - ContinuousAffineMap.const ℝ (κ → ℝ) r
  rw [show {x : κ → ℝ | c ⬝ᵥ x ≤ r} = {x | g x ≤ 0} by ext x; simp [g, dotProductCLM_apply]]
  exact TauCeti.isConvexPolyhedron_setOf_le g

/-- An affine hyperplane `{x : κ → ℝ | c ⬝ᵥ x = r}` is a convex polyhedron. -/
theorem isConvexPolyhedron_dotProduct_eq {κ : Type*} [Fintype κ] (c : κ → ℝ) (r : ℝ) :
    TauCeti.IsConvexPolyhedron {x : κ → ℝ | c ⬝ᵥ x = r} := by
  have heq : {x : κ → ℝ | c ⬝ᵥ x = r} =
      {x : κ → ℝ | c ⬝ᵥ x ≤ r} ∩ {x : κ → ℝ | (-c) ⬝ᵥ x ≤ -r} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, neg_dotProduct, neg_le_neg_iff]
    exact le_antisymm_iff
  rw [heq]
  exact (isConvexPolyhedron_dotProduct_le c r).inter (isConvexPolyhedron_dotProduct_le (-c) (-r))

/-- The set of preimputations `preimputations v` is a convex polyhedron. -/
theorem isConvexPolyhedron_preimputations {N : Type*} [Fintype N] (v : Finset N → ℝ) :
    TauCeti.IsConvexPolyhedron (preimputations v) := by
  rw [show preimputations v = {x : N → ℝ | (fun _ : N ↦ (1 : ℝ)) ⬝ᵥ x = v Finset.univ} by
    ext x; simp [dotProduct]]
  exact isConvexPolyhedron_dotProduct_eq (fun _ ↦ 1) (v Finset.univ)

/-- A classical excess sublevel set `{x : N → ℝ | excess v S x ≤ r}` is a convex polyhedron. -/
theorem isConvexPolyhedron_excess_le {N : Type*} (v : Finset N → ℝ) (S : Finset N) (r : ℝ) :
    TauCeti.IsConvexPolyhedron {x : N → ℝ | excess v S x ≤ r} := by
  let ℓ : (N → ℝ) →L[ℝ] ℝ := ∑ i ∈ S, ContinuousLinearMap.proj i
  let g : (N → ℝ) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ (N → ℝ) (v S - r) - ℓ.toContinuousAffineMap
  have hg (x : N → ℝ) : g x = v S - r - coalitionSum x S := by simp [g, ℓ]
  rw [show {x : N → ℝ | excess v S x ≤ r} = {x | g x ≤ 0} by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hg, excess_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact TauCeti.isConvexPolyhedron_setOf_le g

/-- A `u`-excess sublevel set `{x : N → ℝ | uExcess v u S x ≤ t}` for `t ∈ utilityRange 𝒜 u`
is a convex polyhedron. -/
theorem isConvexPolyhedron_uExcess_le {N : Type*} [Fintype N] [DecidableEq N]
    {𝒜 : Finset (Finset N)} (v : Finset N → ℝ) {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    {t : ℝ} (ht : t ∈ utilityRange 𝒜 u) :
    TauCeti.IsConvexPolyhedron {x : N → ℝ | uExcess v u S x ≤ t} := by
  have heq : {x : N → ℝ | uExcess v u S x ≤ t} = {x : N → ℝ | excess v S x ≤ uInv u S t} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, uExcess_apply]
    exact u_le_iff_le_uInv hu hS ht
  rw [heq]; exact isConvexPolyhedron_excess_le v S (uInv u S t)

/-- A linear objective `c ⬝ᵥ x` bounded below on a nonempty convex polyhedron `P ⊆ (κ → ℝ)`
attains its minimum on `P`. -/
theorem exists_min_dotProduct_of_isConvexPolyhedron {κ : Type*} [Fintype κ]
    {P : Set (κ → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (c : κ → ℝ) (hbdd : ∃ L : ℝ, ∀ x ∈ P, L ≤ c ⬝ᵥ x) :
    ∃ xStar ∈ P, ∀ x ∈ P, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by
  classical
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let A : Matrix (Fin m) κ ℝ := Matrix.of fun i j ↦ (g i).contLinear (Pi.single j 1)
  let b : Fin m → ℝ := fun i ↦ -(g i 0)
  have hg_eval (i : Fin m) (x : κ → ℝ) : g i x = (A *ᵥ x) i + g i 0 := by
    have hxsum : x = ∑ j : κ, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : (g i).contLinear x = (A *ᵥ x) i := by
      conv_lhs => rw [hxsum]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A,
        Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hv : (g i).contLinear (x - 0) = g i x - g i 0 := by
      simpa [vsub_eq_sub] using (g i).contLinear_apply_vsub x 0
    rw [sub_zero] at hv; linarith
  have hmem : ∀ x : κ → ℝ, (∀ i, g i x ≤ 0) ↔ ∀ i, (A *ᵥ x) i ≤ b i := fun x ↦
    forall_congr' fun i ↦ by
      rw [hg_eval i x]; dsimp [b]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let M : Matrix (Fin m) (κ ⊕ κ) ℝ := Matrix.of fun i k ↦ match k with
    | .inl j => -A i j | .inr j => A i j
  let rhs : Fin m → ℝ := -b; let obj : κ ⊕ κ → ℝ := Sum.elim c (-c)
  let split : (κ → ℝ) → (κ ⊕ κ → ℝ) :=
    fun x ↦ Sum.elim (fun j ↦ max (x j) 0) (fun j ↦ max (-x j) 0)
  let join : (κ ⊕ κ → ℝ) → (κ → ℝ) := fun z j ↦ z (.inl j) - z (.inr j)
  have hjoin_split (x : κ → ℝ) : join (split x) = x := by
    ext j; exact max_zero_sub_max_neg_zero_eq_self (x j)
  have hM_mulVec (z : κ ⊕ κ → ℝ) (i : Fin m) : (M *ᵥ z) i = -(A *ᵥ join z) i := by
    simp only [M, join, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
  have hobj_dot (z : κ ⊕ κ → ℝ) : obj ⬝ᵥ z = c ⬝ᵥ join z := by
    simp only [obj, join, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
  have hfeas (x : κ → ℝ) (hx : ∀ i, g i x ≤ 0) :
      LinearProgramming.IsIneqPrimalFeasible M rhs (split x) :=
    ⟨fun i ↦ by rw [hM_mulVec, hjoin_split]; exact neg_le_neg ((hmem x).mp hx i),
      fun k ↦ by cases k with | inl j => exact le_max_right _ 0 | inr j => exact le_max_right _ 0⟩
  have hjoin_mem (z : κ ⊕ κ → ℝ) (hz : LinearProgramming.IsIneqPrimalFeasible M rhs z) :
      ∀ i, g i (join z) ≤ 0 := (hmem (join z)).mpr fun i ↦ by
    have hi := hz.le_mulVec i; rw [hM_mulVec] at hi; exact neg_le_neg_iff.mp hi
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨L, hL⟩ := hbdd
  have hbdd' : BddBelow ((obj ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible M rhs z}) :=
    ⟨L, by rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hobj_dot]; exact hL (join z) (hjoin_mem z hz)⟩
  obtain ⟨zStar, _, hzStar, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨split x₀, hfeas x₀ hx₀⟩ hbdd'
  refine ⟨join zStar, hjoin_mem zStar hzStar.isIneqPrimalFeasible, fun x hx ↦ ?_⟩
  have hle := hzStar.le_dotProduct (hfeas x hx); rwa [hobj_dot, hobj_dot, hjoin_split] at hle

end PolyhedralLP

section BondarevaShapley

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- When `utilityRange 𝒜 u ⊆ Set.Iio 0`, every preimputation lies in the `u`-core. -/
theorem uCore_eq_preimputations_of_utilityRange_neg {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hneg : utilityRange 𝒜 u ⊆ Set.Iio 0) :
    uCore 𝒜 v u = preimputations v := by
  ext x; simp only [mem_uCore_iff, and_iff_left_iff_imp]; intro _ S hS; rw [uExcess_apply]
  exact (hneg (u_mem_utilityRange hu hS (excess v S x))).le

/-- When `utilityRange 𝒜 u ⊆ Set.Ioi 0`, the `u`-core is empty. -/
theorem uCore_eq_empty_of_utilityRange_pos {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hpos : utilityRange 𝒜 u ⊆ Set.Ioi 0) :
    uCore 𝒜 v u = ∅ := by
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact lt_irrefl (0 : ℝ) (hpos (by rw [utilityRange_def, hne]; simp))
  obtain ⟨S, hS⟩ := h𝒜ne; ext x
  simp only [mem_uCore_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro _ hle
  exact not_lt_of_ge (hle S hS) (uExcess_apply v u S x ▸ hpos (u_mem_utilityRange hu hS _))

private lemma sum_filter_balanced_eval {𝒜 : Finset (Finset N)}
    (μ : nontrivialCoalitions 𝒜 → ℝ) (hμ0 : ∀ S, 0 ≤ μ S) (α β : ℝ) (hβ0 : 0 ≤ β)
    (fUniv : ℝ) (fS : Finset N → ℝ) :
    let μ' : Finset N → ℝ := fun T ↦ if hT : T ∈ nontrivialCoalitions 𝒜 then μ ⟨T, hT⟩ else 0
    let lam : Finset N → ℝ := fun T ↦ (if T = Finset.univ then β else μ' T) / α
    let ℬ : Finset (Finset N) :=
      (nontrivialCoalitions 𝒜).filter (0 < μ' ·) ∪ if 0 < β then {Finset.univ} else ∅
    (if Finset.univ ∈ ℬ then lam Finset.univ * fUniv else 0) +
        ∑ T ∈ ℬ.erase Finset.univ, lam T * fS T =
      (β * fUniv + ∑ S : nontrivialCoalitions 𝒜, μ S * fS S.1) / α := by
  intro μ' lam ℬ
  have huniv_notMem : Finset.univ ∉ nontrivialCoalitions 𝒜 := by simp
  have hℬ_erase : ℬ.erase Finset.univ = (nontrivialCoalitions 𝒜).filter (0 < μ' ·) := by
    ext T; simp only [ℬ, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ⟨hTne, h | h⟩
      · exact h
      · split_ifs at h; exacts [False.elim (hTne (Finset.mem_singleton.mp h)), by simp at h]
    · rintro ⟨hTA, hμ⟩; exact ⟨fun heq ↦ huniv_notMem (heq ▸ hTA), Or.inl ⟨hTA, hμ⟩⟩
  have huniv_mem : Finset.univ ∈ ℬ ↔ 0 < β := by
    simp only [ℬ, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨hTA, _⟩ | h)
      · exact False.elim (huniv_notMem hTA)
      · split_ifs at h with hβ; exacts [hβ, by simp at h]
    · intro hβ; exact Or.inr (by simp [hβ])
  have hhead : (if Finset.univ ∈ ℬ then lam Finset.univ * fUniv else 0) = (β * fUniv) / α := by
    by_cases hβ : 0 < β
    · simp [huniv_mem, hβ, lam, div_mul_eq_mul_div]
    · simp [huniv_mem, le_antisymm (not_lt.mp hβ) hβ0]
  have htail : ∑ T ∈ ℬ.erase Finset.univ, lam T * fS T =
      (∑ S : nontrivialCoalitions 𝒜, μ S * fS S.1) / α := by
    rw [hℬ_erase, Finset.sum_filter]
    have hfilter : ∑ T ∈ nontrivialCoalitions 𝒜, (if 0 < μ' T then lam T * fS T else 0) =
        ∑ T ∈ nontrivialCoalitions 𝒜, (μ' T * fS T) / α :=
      Finset.sum_congr rfl fun T hTA ↦ by
        have hne : T ≠ Finset.univ := fun heq ↦ huniv_notMem (heq ▸ hTA)
        by_cases hpos : 0 < μ' T
        · simp [hpos, lam, hne, div_mul_eq_mul_div]
        · have hge : 0 ≤ μ' T := by dsimp [μ']; split_ifs; exact hμ0 _
          simp [le_antisymm (not_lt.mp hpos) hge]
    rw [hfilter, ← Finset.sum_div,
      ← Finset.sum_coe_sort (nontrivialCoalitions 𝒜) (fun T ↦ μ' T * fS T)]
    exact congrArg (· / α) (Finset.sum_congr rfl fun S _ ↦ by dsimp [μ']; simp [S.2])
  rw [hhead, htail, add_div]

private lemma uCore_nonempty_iff_isUBalanced_of_empty [Nonempty N]
    {𝒜 : Finset (Finset N)} (hempty : nontrivialCoalitions 𝒜 = ∅)
    (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    (uCore 𝒜 v u).Nonempty ↔ IsUBalanced 𝒜 v u := by
  have hcore : (uCore 𝒜 v u).Nonempty := by
    obtain ⟨x, hx⟩ := preimputations_nonempty v
    exact ⟨x, mem_uCore_iff.mpr ⟨hx, fun S hS ↦ by simp [hempty] at hS⟩⟩
  have h0 : (0 : ℝ) ∈ utilityRange 𝒜 u := by rw [utilityRange_def, hempty]; simp
  refine ⟨fun _ ↦ ?_, fun _ ↦ hcore⟩
  rw [isUBalanced_def]; refine Or.inr ⟨h0, fun ℬ lam hℬsub hℬw ↦ ?_⟩
  have hℬsub' : ℬ ⊆ {Finset.univ} := fun T hT ↦ by
    have := hℬsub hT; simp only [hempty, Finset.mem_insert, Finset.notMem_empty, or_false] at this
    exact Finset.mem_singleton.mpr this
  obtain ⟨U, hU⟩ := isBalancedSystem_nonempty (isBalancedSystem_iff.mpr ⟨lam, hℬw⟩)
  have hℬeq : ℬ = {Finset.univ} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(Finset.mem_singleton.mp (hℬsub' hU)) ▸ hU, fun T hT ↦ Finset.mem_singleton.mp (hℬsub' hT)⟩
  subst hℬeq; obtain ⟨i₀⟩ := ‹Nonempty N›
  have hlam_eq : lam Finset.univ = 1 := by
    simpa using congrFun (isBalancingWeights_iff.mp hℬw).2 i₀
  simp [hlam_eq]

private lemma uCore_nonempty_iff_isUBalanced_of_zero_mem [Nonempty N]
    {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (h0 : (0 : ℝ) ∈ utilityRange 𝒜 u) :
    (uCore 𝒜 v u).Nonempty ↔ IsUBalanced 𝒜 v u := by
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨hxN, hxS⟩ := mem_uCore_iff.mp hx
    rw [mem_preimputations_iff] at hxN; rw [isUBalanced_def]
    refine Or.inr ⟨h0, fun ℬ lam hℬsub hℬw ↦ ?_⟩
    obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hℬw
    have hterm_le : ∀ S ∈ ℬ.erase Finset.univ,
        lam S * (v S - uInv u S 0) ≤ lam S * coalitionSum x S := fun S hS ↦ by
      have hS_mem := Finset.mem_of_mem_erase hS
      have hSA := (Finset.mem_insert.mp (hℬsub hS_mem)).resolve_left (Finset.ne_of_mem_erase hS)
      have hle := (u_le_iff_le_uInv hu hSA h0).mp (uExcess_apply v u S x ▸ hxS S hSA)
      rw [excess_apply] at hle
      exact mul_le_mul_of_nonneg_left (by linarith) (hlam_pos S hS_mem).le
    have hsum_le :
        (if Finset.univ ∈ ℬ then lam Finset.univ * v Finset.univ else 0) +
            ∑ S ∈ ℬ.erase Finset.univ, lam S * (v S - uInv u S 0) ≤
          ∑ S ∈ ℬ, lam S * coalitionSum x S := by
      split_ifs with huniv
      · rw [← Finset.add_sum_erase ℬ (fun S ↦ lam S * coalitionSum x S) huniv, hxN]
        exact add_le_add le_rfl (Finset.sum_le_sum hterm_le)
      · rw [zero_add]
        exact (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.erase_eq_of_notMem huniv])
    have hbal_eval : ∑ S ∈ ℬ, lam S * coalitionSum x S = coalitionSum x Finset.univ := by
      simp_rw [coalitionSum_eq_dotProduct_charVec, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := congrFun hlam_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp_rw [← mul_assoc, ← Finset.sum_mul, h1]
    linarith [hsum_le, hbal_eval, hxN]
  · intro hbal; rw [isUBalanced_def] at hbal
    have hcond := (hbal.resolve_left fun h ↦ lt_irrefl (0 : ℝ) (h h0)).2
    by_contra hcore_empty
    let D : Matrix (Bool ⊕ nontrivialCoalitions 𝒜) N ℝ := Matrix.of fun r j ↦
      match r with | .inl true => 1 | .inl false => -1 | .inr S => -charVec S.1 j
    let d : Bool ⊕ nontrivialCoalitions 𝒜 → ℝ := fun r ↦ match r with
      | .inl true => v Finset.univ | .inl false => -v Finset.univ
      | .inr S => -(v S.1 - uInv u S.1 0)
    have hno_sol : ¬ ∃ x : N → ℝ, D *ᵥ x ≤ d := by
      rintro ⟨x, hx⟩; apply hcore_empty; refine ⟨x, mem_uCore_iff.mpr ⟨?_, fun S hS ↦ ?_⟩⟩
      · have h1 := hx (.inl true); have h2 := hx (.inl false)
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, neg_mul,
          Finset.sum_neg_distrib] at h1 h2
        rw [mem_preimputations_iff, coalitionSum_apply]
        exact le_antisymm h1 (neg_le_neg_iff.mp h2)
      · have hS' := hx (.inr ⟨S, hS⟩)
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
          Finset.sum_neg_distrib] at hS'
        rw [← coalitionSum_eq_dotProduct_charVec] at hS'; rw [uExcess_apply]
        exact (u_le_iff_le_uInv hu hS h0).mpr (by rw [excess_apply]; linarith)
    obtain ⟨w, hw0, hDw, hwd⟩ :=
      not_not.mp ((D.exists_mulVec_le_iff_not_exists_dual d).not.mp hno_sol)
    let α : ℝ := w (.inl true); let β : ℝ := w (.inl false)
    let μ : nontrivialCoalitions 𝒜 → ℝ := fun S ↦ w (.inr S)
    have hα0 : 0 ≤ α := hw0 (.inl true); have hβ0 : 0 ≤ β := hw0 (.inl false)
    have hμ0 : ∀ S, 0 ≤ μ S := fun S ↦ hw0 (.inr S)
    have hrow : ∀ j : N, α = β + ∑ S : nontrivialCoalitions 𝒜, μ S * charVec S.1 j := fun j ↦ by
      have hj := congrFun hDw j
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_bool, one_mul, neg_mul, Finset.sum_neg_distrib,
        Pi.zero_apply] at hj
      change α + -β + -∑ S : nontrivialCoalitions 𝒜, charVec S.1 j * μ S = 0 at hj
      simp_rw [mul_comm (charVec _ j) (μ _)] at hj; linarith
    have hobj : α * v Finset.univ <
        β * v Finset.univ + ∑ S : nontrivialCoalitions 𝒜, μ S * (v S.1 - uInv u S.1 0) := by
      simp only [d, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, mul_neg,
        Finset.sum_neg_distrib] at hwd
      change α * v Finset.univ + -(β * v Finset.univ) +
        -∑ S : nontrivialCoalitions 𝒜, μ S * (v S.1 - uInv u S.1 0) < 0 at hwd; linarith
    have hα_pos : 0 < α := by
      by_contra hle; have hαeq0 : α = 0 := le_antisymm (not_lt.mp hle) hα0
      obtain ⟨j₀⟩ := ‹Nonempty N›
      have hchar_nonneg {T : Finset N} {j : N} : 0 ≤ charVec T j := by
        simp only [charVec_apply]; split_ifs <;> norm_num
      have hsum_nonneg := Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) ↦
        mul_nonneg (hμ0 S) (hchar_nonneg (T := S.1) (j := j₀))
      have hβeq0 : β = 0 := by linarith [hrow j₀]
      have hμeq0 : ∀ S : nontrivialCoalitions 𝒜, μ S = 0 := fun S ↦ by
        obtain ⟨j, hjS⟩ :=
          Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp S.2).2.1
        have hle_sum := Finset.single_le_sum (fun T _ ↦
          mul_nonneg (hμ0 T) (hchar_nonneg (T := T.1) (j := j))) (Finset.mem_univ S)
        have hchar1 : charVec S.1 j = 1 := by simp [hjS]
        rw [hchar1, mul_one] at hle_sum; linarith [hrow j, hμ0 S]
      rw [hαeq0, hβeq0, zero_mul,
        Finset.sum_eq_zero fun S _ ↦ by rw [hμeq0 S, zero_mul]] at hobj
      linarith
    let μ' : Finset N → ℝ := fun T ↦ if hT : T ∈ nontrivialCoalitions 𝒜 then μ ⟨T, hT⟩ else 0
    have huniv_notMem : Finset.univ ∉ nontrivialCoalitions 𝒜 := by simp
    let lam : Finset N → ℝ := fun T ↦ (if T = Finset.univ then β else μ' T) / α
    let ℬ : Finset (Finset N) :=
      (nontrivialCoalitions 𝒜).filter (0 < μ' ·) ∪ if 0 < β then {Finset.univ} else ∅
    have hℬsub : ℬ ⊆ insert Finset.univ (nontrivialCoalitions 𝒜) := fun T hT ↦ by
      simp only [ℬ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert] at hT ⊢
      rcases hT with ⟨hTA, _⟩ | hT
      · exact Or.inr hTA
      · split_ifs at hT; exacts [Or.inl (Finset.mem_singleton.mp hT), by simp at hT]
    have hℬw : IsBalancingWeights ℬ lam := by
      rw [isBalancingWeights_iff]; refine ⟨fun T hT ↦ ?_, ?_⟩
      · simp only [ℬ, Finset.mem_union, Finset.mem_filter] at hT
        rcases hT with ⟨hTA, hμpos⟩ | hT
        · have hne : T ≠ Finset.univ := fun heq ↦ huniv_notMem (heq ▸ hTA)
          simp only [lam, hne, ↓reduceIte]; exact div_pos hμpos hα_pos
        · split_ifs at hT with hβ
          · rw [Finset.mem_singleton.mp hT]; simp [lam, div_pos hβ hα_pos]
          · simp at hT
      · ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsplit : ∑ T ∈ ℬ, lam T * charVec T j =
            (if Finset.univ ∈ ℬ then lam Finset.univ * charVec Finset.univ j else 0) +
              ∑ T ∈ ℬ.erase Finset.univ, lam T * charVec T j := by
          split_ifs with huniv
          · rw [← Finset.add_sum_erase ℬ (fun T ↦ lam T * charVec T j) huniv]
          · rw [zero_add, Finset.erase_eq_of_notMem huniv]
        rw [hsplit, sum_filter_balanced_eval μ hμ0 α β hβ0 (charVec Finset.univ j) (charVec · j)]
        have hrow' : β * charVec Finset.univ j +
            ∑ S : nontrivialCoalitions 𝒜, μ S * charVec S.1 j = α * charVec Finset.univ j := by
          simpa using (hrow j).symm
        rw [hrow', mul_div_cancel_left₀ _ hα_pos.ne']
    have hineq := hcond ℬ lam hℬsub hℬw
    rw [sum_filter_balanced_eval μ hμ0 α β hβ0 (v Finset.univ) (fun T ↦ v T - uInv u T 0)]
      at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq hα_pos.le
    rw [div_mul_cancel₀ _ hα_pos.ne', mul_comm (v Finset.univ) α] at hmul; linarith

/-- **Generalized Bondareva–Shapley theorem**: for any utility function family `u` and
nonempty finite player set `N`, the `u`-core is nonempty if and only if `v` is `u`-balanced. -/
theorem uCore_nonempty_iff_isUBalanced [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) :
    (uCore 𝒜 v u).Nonempty ↔ IsUBalanced 𝒜 v u := by
  by_cases hempty : nontrivialCoalitions 𝒜 = ∅
  · exact uCore_nonempty_iff_isUBalanced_of_empty hempty v u
  · have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases utilityRange_trichotomy h𝒜ne hu with hneg | h0 | hpos
    · have hcore : (uCore 𝒜 v u).Nonempty := by
        rw [uCore_eq_preimputations_of_utilityRange_neg hu hneg]; exact preimputations_nonempty v
      exact ⟨fun _ ↦ by rw [isUBalanced_def]; exact Or.inl hneg, fun _ ↦ hcore⟩
    · exact uCore_nonempty_iff_isUBalanced_of_zero_mem hu h0
    · have hcore : ¬ (uCore 𝒜 v u).Nonempty := by
        rw [uCore_eq_empty_of_utilityRange_pos hu hpos]; simp
      have hbal : ¬ IsUBalanced 𝒜 v u := by
        rw [isUBalanced_def]; rintro (hneg | ⟨h0, _⟩)
        · obtain ⟨y, hy⟩ := utilityRange_nonempty h𝒜ne hu
          linarith [Set.mem_Iio.mp (hneg hy), Set.mem_Ioi.mp (hpos hy)]
        · exact lt_irrefl (0 : ℝ) (hpos h0)
      exact ⟨fun h ↦ False.elim (hcore h), fun h ↦ False.elim (hbal h)⟩

end BondarevaShapley

section MinMaxUExcess

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- `(x₀, t₀)` is optimal for the min-max `u`-excess problem over `X`: `x₀ ∈ X`,
`uExcess v u S x₀ ≤ t₀` for all `S ∈ nontrivialCoalitions 𝒜`, and `t₀ ≤ t` for every feasible
`(x, t)` with `x ∈ X`. -/
def IsOptimalMinMaxUExcess (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) (x₀ : N → ℝ) (t₀ : ℝ) : Prop :=
  x₀ ∈ X ∧ (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x₀ ≤ t₀) ∧
    ∀ x ∈ X, ∀ t : ℝ, (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ t) → t₀ ≤ t

theorem isOptimalMinMaxUExcess_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) (x₀ : N → ℝ) (t₀ : ℝ) :
    IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀ =
      (x₀ ∈ X ∧ (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x₀ ≤ t₀) ∧
        ∀ x ∈ X, ∀ t : ℝ, (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ t) → t₀ ≤ t) := by rfl

@[simp]
theorem isOptimalMinMaxUExcess_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {x₀ : N → ℝ} {t₀ : ℝ} :
    IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀ ↔
      x₀ ∈ X ∧ (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x₀ ≤ t₀) ∧
        ∀ x ∈ X, ∀ t : ℝ, (∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ t) → t₀ ≤ t := by rfl

/-- `HasMinMaxUExcess 𝒜 v u X` holds when the min-max `u`-excess problem over `X` admits an
optimal solution `(x₀, t₀)`. -/
def HasMinMaxUExcess (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) : Prop :=
  ∃ x₀ t₀, IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀

theorem hasMinMaxUExcess_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (X : Set (N → ℝ)) :
    HasMinMaxUExcess 𝒜 v u X = ∃ x₀ t₀, IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀ := by rfl

@[simp]
theorem hasMinMaxUExcess_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} :
    HasMinMaxUExcess 𝒜 v u X ↔ ∃ x₀ t₀, IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀ := by rfl

theorem IsOptimalMinMaxUExcess.nonempty_nontrivialCoalitions {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {x₀ : N → ℝ} {t₀ : ℝ}
    (h : IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀) : (nontrivialCoalitions 𝒜).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  linarith [h.2.2 x₀ h.1 (t₀ - 1) fun S hS ↦ by simp [hne] at hS]

theorem IsOptimalMinMaxUExcess.eq_sup' {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {x₀ : N → ℝ} {t₀ : ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (h : IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀) :
    t₀ = (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x₀) :=
  le_antisymm (h.2.2 x₀ h.1 _ fun _ hS ↦ Finset.le_sup' (fun T ↦ uExcess v u T x₀) hS)
    (Finset.sup'_le _ _ h.2.1)

theorem IsOptimalMinMaxUExcess.mem_utilityRange {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} {x₀ : N → ℝ} {t₀ : ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u)
    (h : IsOptimalMinMaxUExcess 𝒜 v u X x₀ t₀) : t₀ ∈ utilityRange 𝒜 u := by
  rw [h.eq_sup' h𝒜ne]
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' h𝒜ne (fun S ↦ uExcess v u S x₀)
  rw [hEq, uExcess_apply]; exact u_mem_utilityRange hu hS (excess v S x₀)

theorem hasMinMaxUExcess_iff_exists_min_sup' {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) :
    HasMinMaxUExcess 𝒜 v u X ↔ ∃ x₀ ∈ X, ∀ x ∈ X,
      (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x₀) ≤
        (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x) := by
  constructor
  · rintro ⟨x₀, t₀, hx₀⟩; refine ⟨x₀, hx₀.1, fun x hx ↦ ?_⟩
    rw [← hx₀.eq_sup' h𝒜ne]
    exact hx₀.2.2 x hx _ fun _ hS ↦ Finset.le_sup' (fun T ↦ uExcess v u T x) hS
  · rintro ⟨x₀, hx₀, hmin⟩
    refine ⟨x₀, (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x₀),
      hx₀, fun _ hS ↦ Finset.le_sup' (fun T ↦ uExcess v u T x₀) hS,
      fun x hx t ht ↦ (hmin x hx).trans (Finset.sup'_le _ _ ht)⟩

private noncomputable def excessSlackMap
    (v : Finset N → ℝ) (S : Finset N) (a : ℝ) : (Option N → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ (Option N → ℝ) (v S - a) -
    ((dotProductCLM (charVec S)).comp (optionProjNCLM N)).toContinuousAffineMap -
    (ContinuousLinearMap.proj (R := ℝ) (none : Option N)).toContinuousAffineMap

private lemma excessSlackMap_apply
    (v : Finset N → ℝ) (S : Finset N) (a : ℝ) (z : Option N → ℝ) :
    excessSlackMap v S a z = excess v S (optionProjNCLM N z) - a - z none := by
  simp only [excessSlackMap, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousLinearMap.comp_apply, dotProductCLM_apply, ContinuousLinearMap.proj_apply,
    excess_apply, dotProduct]
  rw [← coalitionSum_eq_dotProduct_charVec]; ring

private lemma exists_option_min_excessSlack {𝒜 : Finset (Finset N)}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (v : Finset N → ℝ) {X : Set (N → ℝ)}
    (hXpoly : TauCeti.IsConvexPolyhedron X) (x₀ : N → ℝ) (hx₀ : x₀ ∈ X)
    (a : Finset N → ℝ) (L : ℝ)
    (hLbdd : ∀ x ∈ X, ∀ δ : ℝ, (∀ S ∈ nontrivialCoalitions 𝒜, excess v S x - a S ≤ δ) → L ≤ δ) :
    ∃ xStar ∈ X, ∃ δStar : ℝ, L ≤ δStar ∧
      (∀ S ∈ nontrivialCoalitions 𝒜, excess v S xStar - a S ≤ δStar) ∧
      ∀ x ∈ X, ∀ δ : ℝ, (∀ S ∈ nontrivialCoalitions 𝒜, excess v S x - a S ≤ δ) → δStar ≤ δ := by
  let g : nontrivialCoalitions 𝒜 → ((Option N → ℝ) →ᴬ[ℝ] ℝ) :=
    fun S ↦ excessSlackMap v S.1 (a S.1)
  let P : Set (Option N → ℝ) :=
    ((optionProjNCLM N).toContinuousAffineMap ⁻¹' X) ∩ {z | ∀ S, g S z ≤ 0}
  have hPpoly : TauCeti.IsConvexPolyhedron P :=
    (hXpoly.preimage (optionProjNCLM N).toContinuousAffineMap).inter
      (TauCeti.isConvexPolyhedron_setOf_forall g)
  have hPne : P.Nonempty := by
    let δ₀ : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ excess v S x₀ - a S)
    refine ⟨Option.elim' δ₀ x₀, hx₀, fun S ↦ ?_⟩
    rw [show g S (Option.elim' δ₀ x₀) = excess v S.1 x₀ - a S.1 - δ₀ from
      excessSlackMap_apply v S.1 (a S.1) (Option.elim' δ₀ x₀)]
    exact sub_nonpos.mpr (Finset.le_sup' (fun T ↦ excess v T x₀ - a T) S.2)
  let c : Option N → ℝ := Option.elim' 1 (fun _ ↦ 0)
  have hcdot (z : Option N → ℝ) : c ⬝ᵥ z = z none := by simp [c, dotProduct, Fintype.sum_option]
  have hP_bdd : ∀ z ∈ P, L ≤ c ⬝ᵥ z := fun z ⟨hzX, hzg⟩ ↦ by
    rw [hcdot]; exact hLbdd (optionProjNCLM N z) hzX (z none) fun S hS ↦
      sub_nonpos.mp (excessSlackMap_apply v S (a S) z ▸ hzg ⟨S, hS⟩)
  obtain ⟨zStar, hzStar, hzStar_min⟩ :=
    exists_min_dotProduct_of_isConvexPolyhedron hPpoly hPne c ⟨L, hP_bdd⟩
  refine ⟨optionProjNCLM N zStar, hzStar.1, zStar none, ?_, fun S hS ↦ ?_, fun x hx δ hδ ↦ ?_⟩
  · simpa [hcdot] using hP_bdd zStar hzStar
  · exact sub_nonpos.mp (excessSlackMap_apply v S (a S) zStar ▸ hzStar.2 ⟨S, hS⟩)
  · let z : Option N → ℝ := Option.elim' δ x
    have hzP : z ∈ P := ⟨hx, fun S ↦ by
      rw [excessSlackMap_apply v S.1 (a S.1) z]; exact sub_nonpos.mpr (hδ S.1 S.2)⟩
    have hmin_le := hzStar_min z hzP; rw [hcdot, hcdot] at hmin_le; exact hmin_le

private theorem lemma_lin2u_forward {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)}
    (hu : IsUtilityFn 𝒜 u) (hXpoly : TauCeti.IsConvexPolyhedron X)
    (hlin : HasMinMaxUExcess 𝒜 v idUtility X) : HasMinMaxUExcess 𝒜 v u X := by
  obtain ⟨x₀, k₀, hx₀⟩ := hlin
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := hx₀.nonempty_nontrivialCoalitions
  let m₀ : ℝ := (nontrivialCoalitions 𝒜).inf' h𝒜ne (fun S ↦ u S k₀)
  have hm₀_mem : m₀ ∈ utilityRange 𝒜 u := by
    obtain ⟨S_min, hS_min, hEq⟩ := Finset.exists_mem_eq_inf' h𝒜ne (fun S ↦ u S k₀)
    dsimp only [m₀]; rw [hEq]; exact u_mem_utilityRange hu hS_min k₀
  let S_obj : Set ℝ := {t : ℝ | ∃ x ∈ X, ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ t}
  let t_test : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x₀)
  have ht_test_mem : t_test ∈ S_obj :=
    ⟨x₀, hx₀.1, fun _ hS ↦ Finset.le_sup' (fun T ↦ uExcess v u T x₀) hS⟩
  have ht_test_range : t_test ∈ utilityRange 𝒜 u := by
    obtain ⟨S_max, hS_max, hEq⟩ := Finset.exists_mem_eq_sup' h𝒜ne (fun S ↦ uExcess v u S x₀)
    dsimp only [t_test]; rw [hEq, uExcess_apply]; exact u_mem_utilityRange hu hS_max _
  have hm₀_bdd : ∀ t ∈ S_obj, m₀ ≤ t := fun t ⟨x, hx, hxt⟩ ↦ by
    let k' : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun T ↦ excess v T x)
    have hk₀_le : k₀ ≤ k' := hx₀.2.2 x hx k' fun _ hT ↦ by
      rw [uExcess_apply, idUtility_apply]; exact Finset.le_sup' (fun T' ↦ excess v T' x) hT
    obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' h𝒜ne (fun T ↦ excess v T x)
    dsimp only [k'] at hk₀_le; rw [hEq] at hk₀_le
    calc m₀ ≤ u S k₀ := Finset.inf'_le (fun T ↦ u T k₀) hS
      _ ≤ u S (excess v S x) := (hu.strictMono hS).monotone hk₀_le
      _ ≤ t := uExcess_apply v u S x ▸ hxt S hS
  let t_inf : ℝ := sInf S_obj; have hbdd_S : BddBelow S_obj := ⟨m₀, hm₀_bdd⟩
  have ht_inf_range : t_inf ∈ utilityRange 𝒜 u :=
    (ordConnected_utilityRange h𝒜ne hu).out hm₀_mem ht_test_range
      ⟨le_csInf ⟨t_test, ht_test_mem⟩ hm₀_bdd, csInf_le hbdd_S ht_test_mem⟩
  have h0bdd : ∀ x ∈ X, ∀ δ : ℝ,
      (∀ S ∈ nontrivialCoalitions 𝒜, excess v S x - uInv u S t_inf ≤ δ) → (0 : ℝ) ≤ δ := by
    intro x hx δ hδ; by_contra hlt; rw [not_le] at hlt
    have hx_lt : ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x < t_inf := fun S hS ↦ by
      calc uExcess v u S x = u S (excess v S x) := uExcess_apply v u S x
        _ < u S (uInv u S t_inf) := hu.strictMono hS (by linarith [hδ S hS])
        _ = t_inf := u_uInv hu hS ht_inf_range
    let t_max : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x)
    have ht_max_mem : t_max ∈ S_obj :=
      ⟨x, hx, fun _ hS ↦ Finset.le_sup' (fun T ↦ uExcess v u T x) hS⟩
    obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' h𝒜ne (fun T ↦ uExcess v u T x)
    exact not_lt_of_ge (csInf_le hbdd_S ht_max_mem)
      (by dsimp only [t_max]; rw [hEq]; exact hx_lt S hS)
  obtain ⟨xStar, hxStar, δStar, hδStar_nonneg, hδStar_feas, hδStar_min⟩ :=
    exists_option_min_excessSlack h𝒜ne v hXpoly x₀ hx₀.1 (fun S ↦ uInv u S t_inf) 0 h0bdd
  have hδStar_eq0 : δStar = 0 := by
    by_contra hne0; have hδStar_pos : 0 < δStar := lt_of_le_of_ne hδStar_nonneg (Ne.symm hne0)
    have hnhds_range : ∀ᶠ t in nhds t_inf, t ∈ utilityRange 𝒜 u :=
      (isOpen_utilityRange h𝒜ne hu).mem_nhds ht_inf_range
    have hnhds_inv : ∀ S : nontrivialCoalitions 𝒜,
        ∀ᶠ t in nhds t_inf, uInv u S.1 t - uInv u S.1 t_inf < δStar := fun S ↦ by
      have hcont := (continuousOn_uInv hu S.2).continuousAt hnhds_range
      filter_upwards [hcont.eventually (Metric.ball_mem_nhds (uInv u S.1 t_inf) hδStar_pos)] with
        t ht
      rw [Real.dist_eq, abs_lt] at ht; exact ht.2
    obtain ⟨ε, hεpos, hε⟩ :=
      Metric.mem_nhds_iff.mp (hnhds_range.and (Filter.eventually_all.mpr hnhds_inv))
    obtain ⟨t', ht'_mem, ht'_lt⟩ : ∃ t' ∈ S_obj, t' < t_inf + ε / 2 := by
      by_contra hno; push Not at hno
      have : t_inf + ε / 2 ≤ t_inf := le_csInf ⟨t_test, ht_test_mem⟩ hno; linarith
    have ht'_ge : t_inf ≤ t' := csInf_le hbdd_S ht'_mem
    have ht'_ball : t' ∈ Metric.ball t_inf ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨ht'_range, ht'_inv⟩ := hε ht'_ball; obtain ⟨x', hx', hx't'⟩ := ht'_mem
    let δ' : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uInv u S t' - uInv u S t_inf)
    have hδ'_lt : δ' < δStar := by
      obtain ⟨S₁, hS₁, hEq⟩ :=
        Finset.exists_mem_eq_sup' h𝒜ne (fun S ↦ uInv u S t' - uInv u S t_inf)
      dsimp only [δ']; rw [hEq]; exact ht'_inv ⟨S₁, hS₁⟩
    have hle' := hδStar_min x' hx' δ' fun S hS ↦ by
      have hex_le := (u_le_iff_le_uInv hu hS ht'_range).mp (uExcess_apply v u S x' ▸ hx't' S hS)
      linarith [Finset.le_sup' (fun T ↦ uInv u T t' - uInv u T t_inf) hS]
    exact not_lt_of_ge hle' hδ'_lt
  refine ⟨xStar, t_inf, hxStar, fun S hS ↦ ?_, fun x hx t ht ↦ csInf_le hbdd_S ⟨x, hx, ht⟩⟩
  rw [uExcess_apply]
  exact (u_le_iff_le_uInv hu hS ht_inf_range).mpr (by linarith [hδStar_feas S hS, hδStar_eq0])

private theorem lemma_lin2u_backward {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)}
    (hu : IsUtilityFn 𝒜 u) (hXpoly : TauCeti.IsConvexPolyhedron X)
    (hu_opt : HasMinMaxUExcess 𝒜 v u X) : HasMinMaxUExcess 𝒜 v idUtility X := by
  obtain ⟨x₀, t₀, hx₀⟩ := hu_opt
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := hx₀.nonempty_nontrivialCoalitions
  have ht₀_range : t₀ ∈ utilityRange 𝒜 u := hx₀.mem_utilityRange h𝒜ne hu
  let k_lower : ℝ := (nontrivialCoalitions 𝒜).inf' h𝒜ne (fun S ↦ uInv u S t₀)
  have hkbdd : ∀ x ∈ X, ∀ k : ℝ,
      (∀ S ∈ nontrivialCoalitions 𝒜, excess v S x - 0 ≤ k) → k_lower ≤ k := by
    intro x hx k hk; by_contra hlt; rw [not_le] at hlt
    have hx_lt : ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x < t₀ := fun S hS ↦ by
      have hk_le := Finset.inf'_le (fun T ↦ uInv u T t₀) hS
      calc uExcess v u S x = u S (excess v S x) := uExcess_apply v u S x
        _ < u S (uInv u S t₀) := hu.strictMono hS (by linarith [hk S hS])
        _ = t₀ := u_uInv hu hS ht₀_range
    let t_max : ℝ := (nontrivialCoalitions 𝒜).sup' h𝒜ne (fun S ↦ uExcess v u S x)
    obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' h𝒜ne (fun T ↦ uExcess v u T x)
    have ht_le := hx₀.2.2 x hx t_max fun _ hS' ↦ Finset.le_sup' (fun T ↦ uExcess v u T x) hS'
    exact not_lt_of_ge ht_le (by dsimp only [t_max]; rw [hEq]; exact hx_lt S hS)
  obtain ⟨xStar, hxStar, kStar, _, hkStar_feas, hkStar_min⟩ :=
    exists_option_min_excessSlack h𝒜ne v hXpoly x₀ hx₀.1 (fun _ ↦ 0) k_lower hkbdd
  refine ⟨xStar, kStar, hxStar, fun S hS ↦ ?_, fun x hx k hk ↦ hkStar_min x hx k fun S hS ↦ ?_⟩
  · rw [uExcess_apply, idUtility_apply]; linarith [hkStar_feas S hS]
  · have hS' := hk S hS; rw [uExcess_apply, idUtility_apply] at hS'; linarith

/-- **Repaired `lemma:lin2u`**: when `X ⊆ N → ℝ` is a convex polyhedron and `u` is a utility
function family, the min-max linear excess problem over `X` attains an optimum if and only if
the min-max `u`-excess problem over `X` attains an optimum. -/
theorem lemma_lin2u_repaired {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)}
    (hu : IsUtilityFn 𝒜 u) (hXpoly : TauCeti.IsConvexPolyhedron X) :
    HasMinMaxUExcess 𝒜 v idUtility X ↔ HasMinMaxUExcess 𝒜 v u X :=
  ⟨lemma_lin2u_forward hu hXpoly, lemma_lin2u_backward hu hXpoly⟩

/-- **Repaired `lemma:lexi`**: when `X ⊆ N → ℝ` is a convex polyhedron and `u₁, u₂` are utility
function families, the min-max `u₁`-excess problem over `X` attains an optimum if and only if
the min-max `u₂`-excess problem over `X` attains an optimum. -/
theorem lemma_lexi_repaired {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u₁ u₂ : Finset N → ℝ → ℝ} {X : Set (N → ℝ)}
    (hu₁ : IsUtilityFn 𝒜 u₁) (hu₂ : IsUtilityFn 𝒜 u₂)
    (hXpoly : TauCeti.IsConvexPolyhedron X) :
    HasMinMaxUExcess 𝒜 v u₁ X ↔ HasMinMaxUExcess 𝒜 v u₂ X :=
  (lemma_lin2u_repaired hu₁ hXpoly).symm.trans (lemma_lin2u_repaired hu₂ hXpoly)

/-- **Erratum counterexample to un-repaired `lemma:lin2u` and `lemma:lexi`**: even when
`𝒜` is feasible, `nontrivialCoalitions 𝒜` is balanced, `v` is a TU-game, `u₁, u₂` are utility
functions, and `X ⊆ preimputations v` is nonempty, closed, and convex, min-max `u₂`-excess
can attain its optimum while min-max `u₁`-excess (`idUtility`) fails to attain an optimum. -/
theorem exists_counterexample_lemma_lin2u_lexi :
    ∃ (𝒜 : Finset (Finset (Fin 3))) (v : Finset (Fin 3) → ℝ)
      (u₁ u₂ : Finset (Fin 3) → ℝ → ℝ) (X : Set (Fin 3 → ℝ)),
      IsFeasibleCoalitions 𝒜 ∧ IsBalancedSystem (nontrivialCoalitions 𝒜) ∧
        IsTUGame v ∧ IsUtilityFn 𝒜 u₁ ∧ IsUtilityFn 𝒜 u₂ ∧
        X ⊆ preimputations v ∧ X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
        HasMinMaxUExcess 𝒜 v u₂ X ∧ ¬ HasMinMaxUExcess 𝒜 v u₁ X := by
  let 𝒜 : Finset (Finset (Fin 3)) := {∅, {0}, {1, 2}, Finset.univ}
  let v : Finset (Fin 3) → ℝ := fun _ ↦ 0
  let u₁ : Finset (Fin 3) → ℝ → ℝ := idUtility
  let u₂ : Finset (Fin 3) → ℝ → ℝ := fun S r ↦ if S = {0} then r + 1 else r
  let X : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 1 ≤ x 0 * x 1 ∧ x 0 + x 1 + x 2 = 0}
  have h𝒜nt : nontrivialCoalitions 𝒜 = {{0}, {1, 2}} := by
    rw [nontrivialCoalitions_def]; decide
  have h0_mem : ({0} : Finset (Fin 3)) ∈ nontrivialCoalitions 𝒜 := by rw [h𝒜nt]; simp
  have h12_mem : ({1, 2} : Finset (Fin 3)) ∈ nontrivialCoalitions 𝒜 := by rw [h𝒜nt]; simp
  have hsum_0 (x : Fin 3 → ℝ) : coalitionSum x {0} = x 0 := by simp
  have hsum_12 (x : Fin 3 → ℝ) : coalitionSum x {1, 2} = x 1 + x 2 := by
    simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  refine ⟨𝒜, v, u₁, u₂, X, ?_, ?_, ?_, idUtility_isUtilityFn 𝒜, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFeasibleCoalitions_iff]; decide
  · rw [isBalancedSystem_iff]
    refine ⟨fun _ ↦ 1, isBalancingWeights_iff.mpr ⟨fun _ _ ↦ zero_lt_one, ?_⟩⟩
    rw [h𝒜nt]; ext i
    fin_cases i <;>
      simp [Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1, 2}), charVec_apply]
  · rw [isTUGame_iff]
  · rw [isUtilityFn_iff]
    refine ⟨fun S _ ↦ ?_, fun S _ T _ ↦ ?_⟩
    · dsimp [u₂]; split_ifs
      · exact ⟨strictMono_id.add_const 1, continuous_id.add continuous_const⟩
      · exact ⟨strictMono_id, continuous_id⟩
    · have hrange : ∀ U : Finset (Fin 3), Set.range (u₂ U) = Set.univ := fun U ↦ by
        ext y; simp only [u₂, Set.mem_range, Set.mem_univ, iff_true]
        split_ifs; exacts [⟨y - 1, by ring⟩, ⟨y, rfl⟩]
      rw [hrange S, hrange T]
  · intro x hx
    rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_three]; exact hx.2.2.2
  · exact ⟨![1 / 2, 2, -5 / 2], by norm_num [X]⟩
  · have hXeq : X = {x : Fin 3 → ℝ | 0 ≤ x 0} ∩ {x : Fin 3 → ℝ | 0 ≤ x 1} ∩
        {x : Fin 3 → ℝ | 1 ≤ x 0 * x 1} ∩ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
      ext x; simp only [X, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      refine ⟨fun ⟨h0, h1, h01, hsum⟩ ↦ ⟨h0.le, h1.le, h01, hsum⟩,
        fun ⟨h0, h1, h01, hsum⟩ ↦ ⟨?_, ?_, h01, hsum⟩⟩ <;>
        exact lt_of_le_of_ne ‹_› fun h ↦ by nlinarith
    rw [hXeq]
    refine (((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le continuous_const (continuous_apply 1))).inter
      (isClosed_le continuous_const ((continuous_apply 0).mul (continuous_apply 1)))).inter
      (isClosed_eq (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
        continuous_const)
  · rintro x ⟨hx0, hx1, hx01, hxsum⟩ y ⟨hy0, hy1, hy01, hysum⟩ a b ha hb hab
    have hcomb {u₀ v₀ : ℝ} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) : 0 < a * u₀ + b * v₀ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have : b = 1 := by linarith
        simpa [this] using hv₀
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu₀) (mul_nonneg hb hv₀.le)
    refine ⟨hcomb hx0 hy0, hcomb hx1 hy1, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcross : 2 ≤ x 0 * y 1 + y 0 * x 1 := by
        nlinarith [show 0 < x 0 * y 1 + y 0 * x 1 by positivity,
          mul_le_mul hx01 hy01 (by positivity) (by positivity),
          sq_nonneg (x 0 * y 1 - y 0 * x 1),
          show (x 0 * y 1 + y 0 * x 1) ^ 2 =
            4 * (x 0 * x 1) * (y 0 * y 1) + (x 0 * y 1 - y 0 * x 1) ^ 2 by ring]
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb,
        show (a * x 0 + b * y 0) * (a * x 1 + b * y 1) =
          a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + y 0 * x 1) by ring,
        show (a + b) ^ 2 = 1 by rw [hab, one_pow]]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hxsum + b * hysum
  · refine ⟨![1 / 2, 2, -5 / 2], 1 / 2, by norm_num [X], fun S hS ↦ ?_, fun x hx t ht ↦ ?_⟩
    · have hne : ({1, 2} : Finset (Fin 3)) ≠ {0} := by decide
      rw [h𝒜nt] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · simp only [uExcess_apply, excess_apply, u₂, ↓reduceIte, hsum_0, v]; norm_num
      · simp only [uExcess_apply, excess_apply, u₂, hne, ↓reduceIte, hsum_12, v]; norm_num
    · have h0 := ht {0} h0_mem; have h12 := ht {1, 2} h12_mem
      have hne : ({1, 2} : Finset (Fin 3)) ≠ {0} := by decide
      simp only [uExcess_apply, excess_apply, u₂, ↓reduceIte, hsum_0, hsum_12, v, hne] at h0 h12
      linarith [hx.2.2.2]
  · rintro ⟨x, k, hx, hxk, hmin⟩
    have h12 := hxk {1, 2} h12_mem
    simp only [uExcess_apply, excess_apply, u₁, idUtility_apply, hsum_12, v] at h12
    have hk_pos : 0 < k := by linarith [hx.1, hx.2.2.2]
    let x' : Fin 3 → ℝ := ![k / 2, 2 / k, -k / 2 - 2 / k]
    have hx' : x' ∈ X := ⟨by change 0 < k / 2; linarith, by change 0 < 2 / k; positivity,
      by change 1 ≤ (k / 2) * (2 / k); field_simp; norm_num,
      by change k / 2 + 2 / k + (-k / 2 - 2 / k) = 0; ring⟩
    have hk_half : k ≤ k / 2 := hmin x' hx' (k / 2) fun S hS ↦ by
      rw [h𝒜nt] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · simp only [uExcess_apply, excess_apply, u₁, idUtility_apply, hsum_0, v]
        change 0 - k / 2 ≤ k / 2; linarith
      · simp only [uExcess_apply, excess_apply, u₁, idUtility_apply, hsum_12, v]
        change 0 - (2 / k + (-k / 2 - 2 / k)) ≤ k / 2; linarith
    linarith

end MinMaxUExcess

end Papers.arxiv_2407_15372
