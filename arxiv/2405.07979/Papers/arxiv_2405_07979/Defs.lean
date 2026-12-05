module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SetFamily.Trace
import TauCeti.Data.Finset.Basic

/-!
# Low-Order Outcome Models and Total Treatment Effect

Interference digraph neighborhoods and degrees, binary treatment indicators, exposure and
monomial polynomial representations of potential outcomes under neighborhood interference,
low-order interaction assumptions, low-order feature vectors, and the total treatment effect
estimand.

## Main declarations

* `Papers.arxiv_2405_07979.inNbhd`, `outNbhd`, `maxInDegree`, `maxOutDegree` — finite
  in-neighborhoods, out-neighborhoods, and maximum degrees of an interference digraph.
* `Papers.arxiv_2405_07979.HasNeighborhoodInterference`, `HasLowOrderInteractions`,
  `HasBoundedOutcomes` — standing and boundedness assumptions on potential outcomes.
* `Papers.arxiv_2405_07979.exposureCoeff`, `monomialCoeff`,
  `outcome_eq_sum_exposureCoeff`, `outcome_eq_sum_monomialCoeff`,
  `monomialCoeff_eq_of_outcome_eq_sum` — exposure and Möbius monomial representations.
* `Papers.arxiv_2405_07979.nbhdSubsets`, `nbhdSubsetsGt`, `zTilde`, `zTildeGt`, `cVec`,
  `cVecGt`, `thetaVec`, `totalTreatmentEffect` — low-order feature vectors and TTE estimand.

## Source correspondence

* `2_model.tex` (`arXiv:2405.07979v1`): `sec:model`,
  `ass:neighborhood_interference`, `eq:general_pom_a`, `eq:general_pom_c`, `ass:low_deg`,
  `eq:pom_beta`, `ass:bounded`, `subsec:estimand`, `eq:tte_c`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2405_07979

open scoped Finset

/-! ### Interference Graph Neighborhoods and Degrees -/

section GraphSetup

variable {V : Type*} [Fintype V]

/-- Finite in-neighborhood `{j : V | G.Adj j i}` of individual `i` in a directed interference
graph `G`. -/
def inNbhd (G : Digraph V) [DecidableRel G.Adj] (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ G.Adj j i

lemma inNbhd_def (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    inNbhd G i = Finset.univ.filter fun j ↦ G.Adj j i := by rfl

@[simp, grind =]
theorem mem_inNbhd_iff {G : Digraph V} [DecidableRel G.Adj] {i j : V} :
    j ∈ inNbhd G i ↔ G.Adj j i := by
  simp [inNbhd]

@[simp]
theorem card_inNbhd (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    #(inNbhd G i) = G.inDegree i :=
  (G.inDegree_eq_card_filter i).symm

/-- Finite out-neighborhood `{j : V | G.Adj u j}` of individual `u` in a directed interference
graph `G`, i.e., those individuals whose in-neighborhood contains `u`. -/
def outNbhd (G : Digraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun j ↦ G.Adj u j

lemma outNbhd_def (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    outNbhd G u = Finset.univ.filter fun j ↦ G.Adj u j := by rfl

@[simp, grind =]
theorem mem_outNbhd_iff {G : Digraph V} [DecidableRel G.Adj] {u j : V} :
    j ∈ outNbhd G u ↔ G.Adj u j := by
  simp [outNbhd]

@[simp]
theorem card_outNbhd (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    #(outNbhd G u) = G.outDegree u :=
  (G.outDegree_eq_card_filter u).symm

/-- Maximum in-neighborhood size `sup_i |N_i|` across all individuals in `G`. -/
noncomputable def maxInDegree (G : Digraph V) : ℕ :=
  Finset.univ.sup G.inDegree

lemma maxInDegree_def (G : Digraph V) : maxInDegree G = Finset.univ.sup G.inDegree := by rfl

theorem inDegree_le_maxInDegree (G : Digraph V) (i : V) :
    G.inDegree i ≤ maxInDegree G :=
  Finset.le_sup (Finset.mem_univ i)

theorem card_inNbhd_le_maxInDegree (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    #(inNbhd G i) ≤ maxInDegree G := by
  simpa using inDegree_le_maxInDegree G i

/-- Maximum out-neighborhood size `sup_u |{j : u ∈ N_j}|` across all individuals in `G`. -/
noncomputable def maxOutDegree (G : Digraph V) : ℕ :=
  Finset.univ.sup G.outDegree

lemma maxOutDegree_def (G : Digraph V) : maxOutDegree G = Finset.univ.sup G.outDegree := by rfl

theorem outDegree_le_maxOutDegree (G : Digraph V) (u : V) :
    G.outDegree u ≤ maxOutDegree G :=
  Finset.le_sup (Finset.mem_univ u)

theorem card_outNbhd_le_maxOutDegree (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    #(outNbhd G u) ≤ maxOutDegree G := by
  simpa using outDegree_le_maxOutDegree G u

/-- On a symmetric (undirected) interference graph, `maxOutDegree G = maxInDegree G`. -/
theorem maxOutDegree_eq_maxInDegree_of_isSymmetric {G : Digraph V} (hG : G.IsSymmetric) :
    maxOutDegree G = maxInDegree G := by
  rw [maxOutDegree, maxInDegree]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  rw [← G.inDegree_reverse, G.isSymmetric_iff_reverse_eq.mp hG]

/-- Subsets `S_i^β = {S ⊆ N_i : |S| ≤ β}` of an individual's in-neighborhood of cardinality at
most `β`. -/
def nbhdSubsets (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) : Finset (Finset V) :=
  (inNbhd G i).powersetCardLe β

lemma nbhdSubsets_def (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) :
    nbhdSubsets G β i = (inNbhd G i).powersetCardLe β := by rfl

@[simp, grind =]
theorem mem_nbhdSubsets_iff {G : Digraph V} [DecidableRel G.Adj] {β : ℕ} {i : V}
    {S : Finset V} :
    S ∈ nbhdSubsets G β i ↔ S ⊆ inNbhd G i ∧ #S ≤ β := by
  simp [nbhdSubsets]

theorem empty_mem_nbhdSubsets (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) :
    ∅ ∈ nbhdSubsets G β i := by
  simp [nbhdSubsets]

end GraphSetup

/-! ### Binary Treatment Indicators and Assignment Vectors -/

section TreatmentIndicators

/-- Real `{0, 1}` value associated with a binary treatment indicator `b : Bool`. -/
def treatInd (b : Bool) : ℝ :=
  if b then 1 else 0

lemma treatInd_def (b : Bool) : treatInd b = if b then 1 else 0 := by rfl

@[simp] theorem treatInd_true : treatInd true = 1 := by rfl
@[simp] theorem treatInd_false : treatInd false = 0 := by rfl

@[simp]
theorem treatInd_sq (b : Bool) : treatInd b ^ 2 = treatInd b := by
  cases b <;> simp [treatInd]

@[simp]
theorem treatInd_mul_self (b : Bool) : treatInd b * treatInd b = treatInd b := by
  cases b <;> simp [treatInd]

theorem treatInd_nonneg (b : Bool) : 0 ≤ treatInd b := by
  cases b <;> simp [treatInd]

theorem treatInd_le_one (b : Bool) : treatInd b ≤ 1 := by
  cases b <;> simp [treatInd]

theorem abs_treatInd_le_one (b : Bool) : |treatInd b| ≤ 1 := by
  cases b <;> simp [treatInd]

end TreatmentIndicators

section Assignments

variable {V : Type*}

/-- Global control assignment `0` in which every individual receives `false`. -/
def allControl : V → Bool := fun _ ↦ false

lemma allControl_def : (allControl : V → Bool) = fun _ ↦ false := by rfl

@[simp] theorem allControl_apply (i : V) : (allControl : V → Bool) i = false := by rfl

/-- Global treatment assignment `1` in which every individual receives `true`. -/
def allTreat : V → Bool := fun _ ↦ true

lemma allTreat_def : (allTreat : V → Bool) = fun _ ↦ true := by rfl

@[simp] theorem allTreat_apply (i : V) : (allTreat : V → Bool) i = true := by rfl

/-- Uniform boundedness assumption (`ass:bounded`): `|Y_i(z)| ≤ B` for all `i` and `z`. -/
def HasBoundedOutcomes (Y : V → (V → Bool) → ℝ) (B : ℝ) : Prop :=
  ∀ i z, |Y i z| ≤ B

lemma hasBoundedOutcomes_def (Y : V → (V → Bool) → ℝ) (B : ℝ) :
    HasBoundedOutcomes Y B = ∀ i z, |Y i z| ≤ B := by rfl

@[simp]
theorem hasBoundedOutcomes_iff {Y : V → (V → Bool) → ℝ} {B : ℝ} :
    HasBoundedOutcomes Y B ↔ ∀ i z, |Y i z| ≤ B := by rfl

theorem HasBoundedOutcomes.nonneg [Nonempty V] {Y : V → (V → Bool) → ℝ} {B : ℝ}
    (hB : HasBoundedOutcomes Y B) : 0 ≤ B := by
  inhabit V
  exact (abs_nonneg _).trans (hB default allControl)

end Assignments

section SubsetTreat

variable {V : Type*} [DecidableEq V]

/-- Treatment vector `1_T` assigning treatment to `T` and control outside `T`. -/
def subsetTreat (T : Finset V) : V → Bool :=
  fun j ↦ decide (j ∈ T)

lemma subsetTreat_def (T : Finset V) : subsetTreat T = fun j ↦ decide (j ∈ T) := by rfl

@[simp]
theorem subsetTreat_apply (T : Finset V) (j : V) : subsetTreat T j = decide (j ∈ T) := by rfl

@[simp]
theorem subsetTreat_empty : subsetTreat (∅ : Finset V) = allControl := by
  ext j; simp [subsetTreat, allControl]

/-- Exact neighborhood exposure parameter `a_{i, T} = Y_i(1_T)` for `T ⊆ N_i`. -/
def exposureCoeff (Y : V → (V → Bool) → ℝ) (i : V) (T : Finset V) : ℝ :=
  Y i (subsetTreat T)

lemma exposureCoeff_def (Y : V → (V → Bool) → ℝ) (i : V) (T : Finset V) :
    exposureCoeff Y i T = Y i (subsetTreat T) := by rfl

@[simp]
theorem exposureCoeff_apply (Y : V → (V → Bool) → ℝ) (i : V) (T : Finset V) :
    exposureCoeff Y i T = Y i (subsetTreat T) := by rfl

end SubsetTreat

@[simp]
theorem subsetTreat_univ {V : Type*} [Fintype V] [DecidableEq V] :
    subsetTreat (Finset.univ : Finset V) = allTreat := by
  ext j; simp [subsetTreat, allTreat]

/-! ### Neighborhood Interference and Polynomial Reparametrization -/

section NeighborhoodInterference

variable {V : Type*} [Fintype V]

/-- Restriction `z_{N_i}` of a treatment assignment `z : V → Bool` to `inNbhd G i`. -/
def nbhdRestrict (G : Digraph V) [DecidableRel G.Adj] (i : V) (z : V → Bool) :
    inNbhd G i → Bool :=
  fun j ↦ z j.1

lemma nbhdRestrict_def (G : Digraph V) [DecidableRel G.Adj] (i : V) (z : V → Bool) :
    nbhdRestrict G i z = fun j ↦ z j.1 := by rfl

@[simp]
theorem nbhdRestrict_apply (G : Digraph V) [DecidableRel G.Adj] (i : V) (z : V → Bool)
    (j : inNbhd G i) : nbhdRestrict G i z j = z j.1 := by rfl

/-- Neighborhood interference (`ass:neighborhood_interference`): individual `i`'s outcome
depends on `z` only through treatment assignments in `inNbhd G i`. -/
def HasNeighborhoodInterference (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) : Prop :=
  ∀ i z z', (∀ j ∈ inNbhd G i, z j = z' j) → Y i z = Y i z'

lemma hasNeighborhoodInterference_def (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) :
    HasNeighborhoodInterference G Y =
      ∀ i z z', (∀ j ∈ inNbhd G i, z j = z' j) → Y i z = Y i z' := by rfl

@[simp]
theorem hasNeighborhoodInterference_iff {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} :
    HasNeighborhoodInterference G Y ↔
      ∀ i z z', (∀ j ∈ inNbhd G i, z j = z' j) → Y i z = Y i z' := by rfl

/-- Low-order monomial feature vector `z̃_i^β` with entries `(z̃_i^β)_S = ∏_{j ∈ S} z_j`. -/
def zTilde (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) (z : V → Bool) :
    nbhdSubsets G β i → ℝ :=
  fun S ↦ ∏ j ∈ S.1, treatInd (z j)

lemma zTilde_def (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) (z : V → Bool) :
    zTilde G β i z = fun S ↦ ∏ j ∈ S.1, treatInd (z j) := by rfl

@[simp]
theorem zTilde_apply (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) (z : V → Bool)
    (S : nbhdSubsets G β i) :
    zTilde G β i z S = ∏ j ∈ S.1, treatInd (z j) := by rfl

/-- Total treatment effect `TTE = (1 / |V|) ∑_i (Y_i(1) - Y_i(0))`. -/
noncomputable def totalTreatmentEffect (Y : V → (V → Bool) → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (Y i allTreat - Y i allControl)

lemma totalTreatmentEffect_def (Y : V → (V → Bool) → ℝ) :
    totalTreatmentEffect Y = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (Y i allTreat - Y i allControl) := by
  rfl

end NeighborhoodInterference

section MonomialBasis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact neighborhood configuration polynomial representation (`eq:general_pom_a`): under
neighborhood interference,
`Y_i(z) = ∑_{T ⊆ N_i} a_{i,T} (∏_{j ∈ T} z_j) (∏_{j' ∈ N_i \ T} (1 - z_{j'}))`. -/
theorem outcome_eq_sum_exposureCoeff {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} (hNI : HasNeighborhoodInterference G Y) (i : V) (z : V → Bool) :
    Y i z = ∑ T ∈ (inNbhd G i).powerset, exposureCoeff Y i T *
      (∏ j ∈ T, treatInd (z j)) * (∏ j ∈ inNbhd G i \ T, (1 - treatInd (z j))) := by
  let Z : Finset V := (inNbhd G i).filter fun j ↦ z j = true
  have hZ : Z ∈ (inNbhd G i).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single Z]
  · have hprod1 : ∏ j ∈ Z, treatInd (z j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    have hprod2 : ∏ j ∈ inNbhd G i \ Z, (1 - treatInd (z j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      obtain ⟨hji, hjZ⟩ := Finset.mem_sdiff.mp hj
      have hzf : z j = false := by
        cases hzj : z j
        · rfl
        · exact False.elim (hjZ (Finset.mem_filter.mpr ⟨hji, hzj⟩))
      simp [hzf]
    rw [hprod1, hprod2, mul_one, mul_one, exposureCoeff_apply]
    refine hNI i z (subsetTreat Z) fun j hji ↦ ?_
    simp only [subsetTreat_apply, Z, Finset.mem_filter, hji, true_and]
    cases z j <;> simp
  · intro T hT hTZ
    have hsub : T ⊆ inNbhd G i := Finset.mem_powerset.mp hT
    by_cases hTZsub : T ⊆ Z
    · have hZT : ¬ Z ⊆ T := fun h ↦ hTZ (Finset.Subset.antisymm hTZsub h)
      obtain ⟨j, hjZ, hjT⟩ := Finset.not_subset.mp hZT
      have hji : j ∈ inNbhd G i \ T :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hjZ).1, hjT⟩
      have hzero : ∏ k ∈ inNbhd G i \ T, (1 - treatInd (z k)) = 0 :=
        Finset.prod_eq_zero hji (by simp [(Finset.mem_filter.mp hjZ).2])
      rw [hzero, mul_zero]
    · obtain ⟨j, hjT, hjZ⟩ := Finset.not_subset.mp hTZsub
      have hzf : z j = false := by
        cases hzj : z j
        · rfl
        · exact False.elim (hjZ (Finset.mem_filter.mpr ⟨hsub hjT, hzj⟩))
      have hzero : ∏ k ∈ T, treatInd (z k) = 0 :=
        Finset.prod_eq_zero hjT (by simp [hzf])
      rw [hzero, mul_zero, zero_mul]
  · intro h; exact False.elim (h hZ)

/-- Monomial interaction coefficient `c_{i, S} = ∑_{T ⊆ S} (-1)^{|S \ T|} a_{i, T}` supported on
subsets `S ⊆ N_i` (`eq:general_pom_c`). -/
def monomialCoeff (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (i : V) (S : Finset V) : ℝ :=
  if S ⊆ inNbhd G i then
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * exposureCoeff Y i T
  else 0

lemma monomialCoeff_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (i : V) (S : Finset V) :
    monomialCoeff G Y i S =
      if S ⊆ inNbhd G i then
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * exposureCoeff Y i T
      else 0 := by rfl

theorem monomialCoeff_of_subset {G : Digraph V} [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (i : V) {S : Finset V} (hS : S ⊆ inNbhd G i) :
    monomialCoeff G Y i S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * exposureCoeff Y i T := by
  simp [monomialCoeff, hS]

theorem monomialCoeff_of_not_subset {G : Digraph V} [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (i : V) {S : Finset V} (hS : ¬ S ⊆ inNbhd G i) :
    monomialCoeff G Y i S = 0 := by
  simp [monomialCoeff, hS]

@[simp]
theorem monomialCoeff_empty (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (i : V) :
    monomialCoeff G Y i ∅ = Y i allControl := by
  simp [monomialCoeff]

private lemma sum_interval_neg_one_pow {α : Type*} [DecidableEq α] (T Z : Finset α)
    (hTZ : T ⊆ Z) :
    (∑ S ∈ Z.powerset with T ⊆ S, (-1 : ℝ) ^ #(S \ T)) = if T = Z then 1 else 0 := by
  have hbij : (∑ S ∈ Z.powerset with T ⊆ S, (-1 : ℝ) ^ #(S \ T)) =
      ∑ U ∈ (Z \ T).powerset, (-1 : ℝ) ^ #U := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 subset_rfl)
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq]
    · intro U hU
      refine ⟨U ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset) hTZ,
          Finset.subset_union_right⟩
      · have hdisj : Disjoint U T :=
          Disjoint.mono_left (Finset.mem_powerset.mp hU) Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
    · intro _ _; rfl
  rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
  have hiff : Z \ T = ∅ ↔ T = Z := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm hTZ h, fun h ↦ h ▸ subset_rfl⟩
  simp [hiff]

/-- Monomial basis representation (`eq:general_pom_c`): under neighborhood interference,
`Y_i(z) = ∑_{S ⊆ N_i} c_{i, S} ∏_{j ∈ S} z_j`. -/
theorem outcome_eq_sum_monomialCoeff {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} (hNI : HasNeighborhoodInterference G Y) (i : V) (z : V → Bool) :
    Y i z = ∑ S ∈ (inNbhd G i).powerset,
      monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j) := by
  let Z : Finset V := (inNbhd G i).filter fun j ↦ z j = true
  have hZN : Z ⊆ inNbhd G i := Finset.filter_subset _ _
  have hprod_ind : ∀ S ∈ (inNbhd G i).powerset,
      (∏ j ∈ S, treatInd (z j)) = if S ⊆ Z then 1 else 0 := by
    intro S hS
    have hSN : S ⊆ inNbhd G i := Finset.mem_powerset.mp hS
    by_cases hSZ : S ⊆ Z
    · simp only [hSZ, ↓reduceIte]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp (hSZ hj)).2]
    · simp only [hSZ, ↓reduceIte]
      obtain ⟨j, hjS, hjZ⟩ := Finset.not_subset.mp hSZ
      have hzf : z j = false := by
        cases hzj : z j
        · rfl
        · exact False.elim (hjZ (Finset.mem_filter.mpr ⟨hSN hjS, hzj⟩))
      exact Finset.prod_eq_zero hjS (by simp [hzf])
  calc
    Y i z = exposureCoeff Y i Z := by
      rw [exposureCoeff_apply]
      refine hNI i z (subsetTreat Z) fun j hji ↦ ?_
      simp only [subsetTreat_apply, Z, Finset.mem_filter, hji, true_and]
      cases z j <;> simp
    _ = ∑ T ∈ Z.powerset, exposureCoeff Y i T * (if T = Z then 1 else 0) := by
      rw [Finset.sum_eq_single Z]
      · simp
      · intro T _ hTZ; simp [hTZ]
      · intro h; exact False.elim (h (Finset.mem_powerset.mpr subset_rfl))
    _ = ∑ T ∈ Z.powerset, exposureCoeff Y i T *
          (∑ S ∈ Z.powerset with T ⊆ S, (-1 : ℝ) ^ #(S \ T)) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [sum_interval_neg_one_pow T Z (Finset.mem_powerset.mp hT)]
    _ = ∑ S ∈ Z.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * exposureCoeff Y i T := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨T, S⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
        exact ⟨hp.2.1, hp.2.2⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
        simp only [Sigma.mk.injEq] at h
        rcases h with ⟨rfl, h2⟩
        cases h2; rfl
      · intro ⟨S, T⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
        exact ⟨⟨T, S⟩, ⟨hp.2.trans hp.1, hp.1, hp.2⟩, rfl⟩
      · intro ⟨T, S⟩ _; ring
    _ = ∑ S ∈ Z.powerset, monomialCoeff G Y i S := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [monomialCoeff_of_subset Y i ((Finset.mem_powerset.mp hS).trans hZN)]
    _ = ∑ S ∈ (inNbhd G i).powerset,
          monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j) := by
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr hZN)]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSN : S ∈ (inNbhd G i).powerset := Finset.powerset_mono.mpr hZN hS
        have hSZ : S ⊆ Z := Finset.mem_powerset.mp hS
        simp only [hprod_ind S hSN, hSZ, ↓reduceIte, mul_one]
      · intro S hSN hSZ
        have hnot : ¬ S ⊆ Z := fun h ↦ hSZ (Finset.mem_powerset.mpr h)
        simp only [hprod_ind S hSN, hnot, ↓reduceIte, mul_zero]

/-- Uniqueness of the monomial coefficients: if `Y_i(z) = ∑_{S ⊆ N_i} c_S ∏_{j ∈ S} z_j` for all
`z : V → Bool`, then `c_S = monomialCoeff G Y i S` for every `S ⊆ N_i`. -/
theorem monomialCoeff_eq_of_outcome_eq_sum {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {i : V} {c : Finset V → ℝ}
    (hY : ∀ z, Y i z = ∑ S ∈ (inNbhd G i).powerset, c S * ∏ j ∈ S, treatInd (z j))
    {S : Finset V} (hS : S ⊆ inNbhd G i) :
    monomialCoeff G Y i S = c S := by
  rw [monomialCoeff_of_subset Y i hS]
  have hexp : ∀ T ∈ S.powerset,
      exposureCoeff Y i T = ∑ U ∈ T.powerset, c U := by
    intro T hT
    have hTN : T ⊆ inNbhd G i := (Finset.mem_powerset.mp hT).trans hS
    rw [exposureCoeff_apply, hY (subsetTreat T)]
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr hTN)]
    · refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hprod : (∏ j ∈ U, treatInd (subsetTreat T j)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        simp [Finset.mem_powerset.mp hU hj]
      rw [hprod, mul_one]
    · intro U _ hUT
      rw [Finset.mem_powerset] at hUT
      obtain ⟨j, hjU, hjT⟩ := Finset.not_subset.mp hUT
      have hzero : (∏ k ∈ U, treatInd (subsetTreat T k)) = 0 :=
        Finset.prod_eq_zero hjU (by simp [hjT])
      rw [hzero, mul_zero]
  calc
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * exposureCoeff Y i T
        = ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) * ∑ U ∈ T.powerset, c U := by
          refine Finset.sum_congr rfl fun T hT ↦ by rw [hexp T hT]
    _ = ∑ U ∈ S.powerset, c U * ∑ T ∈ S.powerset with U ⊆ T, (-1 : ℝ) ^ #(S \ T) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨T, U⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
            exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
          · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
            simp only [Sigma.mk.injEq] at h
            rcases h with ⟨rfl, h2⟩
            cases h2; rfl
          · intro ⟨U, T⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
            exact ⟨⟨T, U⟩, ⟨hp.2.1, hp.2.2⟩, rfl⟩
          · intro ⟨T, U⟩ _; ring
    _ = c S := by
          rw [Finset.sum_eq_single S]
          · have hflt : {T ∈ S.powerset | S ⊆ T} = {S} := by
              ext T; simp [Finset.Subset.antisymm_iff]
            rw [hflt]; simp
          · intro U hU hUS
            have h0 : (∑ T ∈ S.powerset with U ⊆ T, (-1 : ℝ) ^ #(S \ T)) = 0 := by
              have hbij : (∑ T ∈ S.powerset with U ⊆ T, (-1 : ℝ) ^ #(S \ T)) =
                  ∑ W ∈ (S \ U).powerset, (-1 : ℝ) ^ #W := by
                refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
                · intro T hT
                  rw [Finset.mem_filter] at hT
                  exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff subset_rfl hT.2)
                · intro T₁ hT₁ T₂ hT₂ hEq
                  rw [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
                  have h1 := congrArg (S \ ·) hEq
                  simpa [Finset.sdiff_sdiff_eq_self hT₁.1,
                    Finset.sdiff_sdiff_eq_self hT₂.1] using h1
                · intro W hW
                  have hWSU : W ⊆ S \ U := Finset.mem_powerset.mp hW
                  refine ⟨S \ W, ?_, ?_⟩
                  · rw [Finset.mem_filter, Finset.mem_powerset]
                    exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.mpr
                      ⟨Finset.mem_powerset.mp hU,
                        Disjoint.mono_right hWSU disjoint_sdiff_self_right⟩⟩
                  · exact Finset.sdiff_sdiff_eq_self (hWSU.trans Finset.sdiff_subset)
                · intro _ _; rfl
              rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
              have hne : S \ U ≠ ∅ := by
                rw [Ne, Finset.sdiff_eq_empty_iff_subset]
                exact fun h ↦ hUS (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) h)
              simp [hne]
            rw [h0, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_powerset.mpr subset_rfl))

/-- `β`-order interactions assumption (`ass:low_deg`): `c_{i, S} = 0` whenever `|S| > β`. -/
def HasLowOrderInteractions (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (β : ℕ) : Prop :=
  ∀ i S, S ⊆ inNbhd G i → β < #S → monomialCoeff G Y i S = 0

lemma hasLowOrderInteractions_def (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) (β : ℕ) :
    HasLowOrderInteractions G Y β =
      ∀ i S, S ⊆ inNbhd G i → β < #S → monomialCoeff G Y i S = 0 := by rfl

@[simp]
theorem hasLowOrderInteractions_iff {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} :
    HasLowOrderInteractions G Y β ↔
      ∀ i S, S ⊆ inNbhd G i → β < #S → monomialCoeff G Y i S = 0 := by rfl

theorem HasLowOrderInteractions.mono {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β₁ β₂ : ℕ} (h : HasLowOrderInteractions G Y β₁) (hβ : β₁ ≤ β₂) :
    HasLowOrderInteractions G Y β₂ :=
  fun i S hS hcard ↦ h i S hS (lt_of_le_of_lt hβ hcard)

/-- Every neighborhood-interference outcome model has interactions of order at most
`maxInDegree G`. -/
theorem hasLowOrderInteractions_maxInDegree (G : Digraph V) [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) :
    HasLowOrderInteractions G Y (maxInDegree G) := by
  intro i S hS hlt
  exact absurd (Finset.card_le_card hS) (not_le_of_gt (lt_of_le_of_lt
    (card_inNbhd_le_maxInDegree G i) hlt))

/-! ### Low-Order Feature Vectors and Total Treatment Effect Representation -/

/-- Higher-order subset slice `S_i^{β*} \ S_i^β = {S ⊆ N_i : β < |S| ≤ β*}`. -/
def nbhdSubsetsGt (G : Digraph V) [DecidableRel G.Adj] (β βStar : ℕ) (i : V) :
    Finset (Finset V) :=
  nbhdSubsets G βStar i \ nbhdSubsets G β i

lemma nbhdSubsetsGt_def (G : Digraph V) [DecidableRel G.Adj] (β βStar : ℕ) (i : V) :
    nbhdSubsetsGt G β βStar i = nbhdSubsets G βStar i \ nbhdSubsets G β i := by rfl

@[simp, grind =]
theorem mem_nbhdSubsetsGt_iff {G : Digraph V} [DecidableRel G.Adj] {β βStar : ℕ} {i : V}
    {S : Finset V} :
    S ∈ nbhdSubsetsGt G β βStar i ↔ S ⊆ inNbhd G i ∧ β < #S ∧ #S ≤ βStar := by
  simp only [nbhdSubsetsGt, Finset.mem_sdiff, mem_nbhdSubsets_iff, not_and, not_le]
  tauto

@[simp]
theorem nbhdSubsetsGt_eq_empty_of_le (G : Digraph V) [DecidableRel G.Adj] {β βStar : ℕ}
    (h : βStar ≤ β) (i : V) :
    nbhdSubsetsGt G β βStar i = ∅ := by
  ext S; simp; omega

/-- Higher-order monomial feature vector `z̃_i^{>β}` indexed by `S_i^{β*} \ S_i^β`. -/
def zTildeGt (G : Digraph V) [DecidableRel G.Adj] (β βStar : ℕ) (i : V) (z : V → Bool) :
    nbhdSubsetsGt G β βStar i → ℝ :=
  fun S ↦ ∏ j ∈ S.1, treatInd (z j)

lemma zTildeGt_def (G : Digraph V) [DecidableRel G.Adj] (β βStar : ℕ) (i : V) (z : V → Bool) :
    zTildeGt G β βStar i z = fun S ↦ ∏ j ∈ S.1, treatInd (z j) := by rfl

@[simp]
theorem zTildeGt_apply (G : Digraph V) [DecidableRel G.Adj] (β βStar : ℕ) (i : V)
    (z : V → Bool) (S : nbhdSubsetsGt G β βStar i) :
    zTildeGt G β βStar i z S = ∏ j ∈ S.1, treatInd (z j) := by rfl

/-- Low-order coefficient vector `c_i^β` indexed by `S ∈ S_i^β`. -/
def cVec (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V) :
    nbhdSubsets G β i → ℝ :=
  fun S ↦ monomialCoeff G Y i S.1

lemma cVec_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V) :
    cVec G Y β i = fun S ↦ monomialCoeff G Y i S.1 := by rfl

@[simp]
theorem cVec_apply (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V)
    (S : nbhdSubsets G β i) :
    cVec G Y β i S = monomialCoeff G Y i S.1 := by rfl

/-- Higher-order coefficient vector `c_i^{>β}` indexed by `S ∈ S_i^{β*} \ S_i^β`. -/
def cVecGt (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ) (β βStar : ℕ)
    (i : V) : nbhdSubsetsGt G β βStar i → ℝ :=
  fun S ↦ monomialCoeff G Y i S.1

lemma cVecGt_def (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ) (β βStar : ℕ)
    (i : V) : cVecGt G Y β βStar i = fun S ↦ monomialCoeff G Y i S.1 := by rfl

@[simp]
theorem cVecGt_apply (G : Digraph V) [DecidableRel G.Adj] (Y : V → (V → Bool) → ℝ)
    (β βStar : ℕ) (i : V) (S : nbhdSubsetsGt G β βStar i) :
    cVecGt G Y β βStar i S = monomialCoeff G Y i S.1 := by rfl

/-- Unit estimand contrast vector `θ_i^β` with `0` at `∅` and `1` at every nonempty `S ∈ S_i^β`. -/
def thetaVec (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) :
    nbhdSubsets G β i → ℝ :=
  fun S ↦ if S.1 = ∅ then 0 else 1

lemma thetaVec_def (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V) :
    thetaVec G β i = fun S ↦ if S.1 = ∅ then 0 else 1 := by rfl

@[simp]
theorem thetaVec_apply (G : Digraph V) [DecidableRel G.Adj] (β : ℕ) (i : V)
    (S : nbhdSubsets G β i) :
    thetaVec G β i S = if S.1 = ∅ then 0 else 1 := by rfl

/-- Low-order inner-product representation (`eq:pom_beta`): under neighborhood interference and
`β`-order interactions, `Y_i(z) = ⟨z̃_i^β, c_i^β⟩`. -/
theorem outcome_eq_dotProduct_zTilde {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y β) (i : V) (z : V → Bool) :
    Y i z = zTilde G β i z ⬝ᵥ cVec G Y β i := by
  rw [outcome_eq_sum_monomialCoeff hNI i z]
  have hrhs : zTilde G β i z ⬝ᵥ cVec G Y β i =
      ∑ S ∈ nbhdSubsets G β i, (∏ j ∈ S, treatInd (z j)) * monomialCoeff G Y i S := by
    simp only [dotProduct, Finset.univ_eq_attach, zTilde_apply, cVec_apply]
    exact Finset.sum_attach (nbhdSubsets G β i)
      (fun S ↦ (∏ j ∈ S, treatInd (z j)) * monomialCoeff G Y i S)
  rw [hrhs]
  have hsub : nbhdSubsets G β i ⊆ (inNbhd G i).powerset :=
    fun S hS ↦ Finset.mem_powerset.mpr (mem_nbhdSubsets_iff.mp hS).1
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  · intro S hSN hSβ
    have hcard : β < #S := by
      rw [mem_nbhdSubsets_iff, not_and_or, not_le] at hSβ
      exact hSβ.resolve_left (not_not.mpr (Finset.mem_powerset.mp hSN))
    rw [hLow i S (Finset.mem_powerset.mp hSN) hcard, zero_mul]

/-- Mixed-order decomposition of `Y_i(z)` under `β*`-order interactions for any practitioner
choice of `β`: `Y_i(z) = ⟨c_i^β, z̃_i^β⟩ + ⟨c_i^{>β}, z̃_i^{>β}⟩`. -/
theorem outcome_eq_dotProduct_add_gt {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β βStar : ℕ} (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y βStar) (i : V) (z : V → Bool) :
    Y i z = cVec G Y β i ⬝ᵥ zTilde G β i z + cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i z := by
  rw [outcome_eq_sum_monomialCoeff hNI i z]
  have h1 : cVec G Y β i ⬝ᵥ zTilde G β i z =
      ∑ S ∈ nbhdSubsets G β i, monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j) := by
    simp only [dotProduct, Finset.univ_eq_attach, cVec_apply, zTilde_apply]
    exact Finset.sum_attach (nbhdSubsets G β i)
      (fun S ↦ monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j))
  have h2 : cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i z =
      ∑ S ∈ nbhdSubsetsGt G β βStar i, monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j) := by
    simp only [dotProduct, Finset.univ_eq_attach, cVecGt_apply, zTildeGt_apply]
    exact Finset.sum_attach (nbhdSubsetsGt G β βStar i)
      (fun S ↦ monomialCoeff G Y i S * ∏ j ∈ S, treatInd (z j))
  rw [h1, h2, ← Finset.sum_union disjoint_sdiff_self_right]
  have hunion : nbhdSubsets G β i ∪ nbhdSubsetsGt G β βStar i =
      nbhdSubsets G (max β βStar) i := by
    ext S
    simp only [Finset.mem_union, mem_nbhdSubsets_iff, mem_nbhdSubsetsGt_iff]
    constructor
    · rintro (⟨hS, hle⟩ | ⟨hS, _, hle⟩)
      · exact ⟨hS, hle.trans (le_max_left _ _)⟩
      · exact ⟨hS, hle.trans (le_max_right _ _)⟩
    · rintro ⟨hS, hle⟩
      by_cases hβ : #S ≤ β
      · left; exact ⟨hS, hβ⟩
      · right
        exact ⟨hS, Nat.lt_of_not_le hβ, (le_max_iff.mp hle).resolve_left hβ⟩
  rw [hunion]
  symm
  refine Finset.sum_subset
    (fun S hS ↦ Finset.mem_powerset.mpr (mem_nbhdSubsets_iff.mp hS).1) ?_
  intro S hSN hSmax
  have hgt : βStar < #S := by
    simp only [mem_nbhdSubsets_iff, Finset.mem_powerset.mp hSN, true_and, not_le] at hSmax
    exact lt_of_le_of_lt (le_max_right β βStar) hSmax
  rw [hLow i S (Finset.mem_powerset.mp hSN) hgt, zero_mul]

/-- Coefficient representation of `TTE` (`eq:tte_c`): under neighborhood interference and
`β`-order interactions, `TTE = (1 / |V|) ∑_i ⟨θ_i^β, c_i^β⟩`. -/
theorem totalTreatmentEffect_eq_dotProduct_thetaVec {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {β : ℕ} (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y β) :
    totalTreatmentEffect Y = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, thetaVec G β i ⬝ᵥ cVec G Y β i := by
  rw [totalTreatmentEffect_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outcome_eq_dotProduct_zTilde hNI hLow i allTreat,
    outcome_eq_dotProduct_zTilde hNI hLow i allControl, ← sub_dotProduct]
  congr 1
  ext ⟨S, hS⟩
  simp only [Pi.sub_apply, zTilde_apply, thetaVec_apply]
  by_cases hS0 : S = ∅
  · subst hS0; simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have h0 : (∏ k ∈ S, treatInd (allControl k)) = 0 :=
      Finset.prod_eq_zero hj (by simp)
    have h1 : (∏ k ∈ S, treatInd (allTreat k)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp
    simp only [hS0, ↓reduceIte, h1, h0, sub_zero]

end MonomialBasis

end Papers.arxiv_2405_07979
