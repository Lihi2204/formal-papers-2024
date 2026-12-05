module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Papers.arxiv_2405_15353.MultipleTarget
public import Papers.arxiv_2405_15353.ReachableSpace

/-!
# Duality for Tea Sharing on Graphs

Duality relations for tea-sharing move sequences and reachable weight spaces on arbitrary (possibly
infinite) and finite simple graphs, formalizing Section 5 of J. P. Gollin, K. Hendrey, H. Huang,
T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu, *Sharing tea on a graph*
(`arXiv:2405.15353v2`).

Because each sharing move averages over a finite connected vertex subset, the single-step sharing
operator is self-adjoint with respect to vertexwise inner products. Reversing the order of any
finite sequence of sharing moves therefore transposes the induced linear operator: for any weight
distribution `w` and real functional `c`, applying a move sequence `ms` to `w` and pairing with `c`
coincides with applying `ms.reverse` to `c` and pairing with `w`. Taking suprema over all finite
move sequences yields role-interchange duality between $\mathcal{R}(w)$ and $\mathcal{R}(c)$, links
maximizing tea at `v` from $\mathds{1}_X$ to maximizing total tea on `X` from $\mathds{1}_{\{v\}}$,
and combines with compactness on finite graphs to guarantee attainment of linear functionals on
$\mathcal{R}(w)$.

All declarations live in `namespace Papers.arxiv_2405_15353

open SimpleGraph`.

## Main declarations

- **Inner product pairings**:
  - `weightInnerENNReal`: unconditional `[0, ∞]`-valued inner product
    $\langle c, u \rangle = \sum_{v \in V} c(v) u(v)$ on arbitrary vertex types, with
    `weightInnerENNReal_comm`, `weightInnerENNReal_unitWeight_left`,
    `weightInnerENNReal_setIndicatorWeight_left`, and
    `weightInnerENNReal_fintype`.
  - `weightInnerFintype`, `weightInnerFinite`: real-valued inner product
    pairings $\sum_{v \in V} c(v) u(v) \in \mathbb{R}$ for `[Fintype V]` and `[Finite V]`, with
    continuity `continuous_weightInnerFinite`.
- **Move-reversal duality**:
  - `sum_mul_shareOnReal_eq`: finite-set single-step self-adjointness of `shareOnReal`.
  - `summable_mul_applyMoves_iff`,
    `summable_mul_applyMovesReal_reverse_iff`,
    `hasSum_mul_applyMoves_iff`, `hasSum_mul_applyMoves_of_summable`,
    `tsum_mul_applyMoves_of_summable`, `tsum_mul_applyMoves`:
    arbitrary-graph `Summable`, `HasSum`, and `tsum` move-reversal duality for signed `c : V → ℝ`
    and `w : V → ℝ≥0`.
  - `weightInnerENNReal_applyMoves`: unconditional `[0, ∞]` move-reversal duality on
    arbitrary graphs.
  - `movesMatrix_reverse`, `dotProduct_applyMoves_eq`,
    `weightInnerFinite_applyMoves_comm`: finite-graph matrix-transpose, `dotProduct`,
    and `weightInnerFinite` move-reversal duality.
- **Role-interchange supremum duality**:
  - `iSup_weightInnerENNReal_shareReachableSet_comm`: unconditional `[0, ∞]` supremum
    duality $\sup_{w' \in \mathcal{R}(w)} \langle c, w' \rangle =
    \sup_{c' \in \mathcal{R}(c)} \langle w, c' \rangle$ on arbitrary graphs.
  - `sSup_weightInnerFinite_shareReachableSet_comm`,
    `sSup_weightInnerFintype_shareReachableSet_comm`,
    `sSup_dotProduct_shareReachableSet_comm`: real `sSup` role-interchange duality on
    finite graphs.
- **Indicator-source / subset-target duality and distance-product upper bounds**:
  - `maxWeightENNReal_setIndicatorWeight_eq`,
    `maxWeight_setIndicatorWeight_eq`: unconditional `[0, ∞]` and real `sSup` duality
    $(\mathds{1}_X)^*(v) = \sup \{ u(X) \mid u \in \mathcal{R}(\mathds{1}_{\{v\}}) \}$ on arbitrary
    graphs for any subset `X : Set V`.
  - `maxWeight_setIndicatorWeight_finset_le_one_sub`,
    `maxWeight_setIndicatorWeight_finset_le`,
    `maxWeight_setIndicatorWeight_le_one_sub_of_finite`,
    `maxWeight_setIndicatorWeight_le_of_finite`: sharp upper bound
    $w^*(v) \le 1 - \rho_v(X)$ and the paper's stated bound $w^*(v) \le |X| (1 - \rho_v(X))$ for
    finite `X` on connected graphs.
- **Attainment of linear functionals on finite graphs**:
  - `exists_mem_shareReachableSet_weightInnerFinite_eq_sSup`,
    `exists_mem_shareReachableSet_weightInnerFintype_eq_sSup`,
    `exists_mem_shareReachableSet_dotProduct_eq_sSup`: attainment of
    $\sup_{u \in \mathcal{R}(w)} \langle c, u \rangle$ on $\mathcal{R}(w)$ for finite graphs.

## Source correspondence

- `arXivVersion2.tex`, §5 (`\label{sec:duality}`, `lines 916–988`):
  - Inner product pairing (`lines 921–924`): `weightInnerENNReal`,
    `weightInnerFintype`, `weightInnerFinite`.
  - `\label{thm:duality}` (`lines 926–944`): `hasSum_mul_applyMoves_iff`,
    `summable_mul_applyMoves_iff`,
    `summable_mul_applyMovesReal_reverse_iff`,
    `hasSum_mul_applyMoves_of_summable`, `tsum_mul_applyMoves_of_summable`,
    `tsum_mul_applyMoves`, `weightInnerENNReal_applyMoves`,
    `movesMatrix_reverse`, `dotProduct_applyMoves_eq`.
  - `\label{cor:switch}` (`lines 948–955`):
    `iSup_weightInnerENNReal_shareReachableSet_comm`,
    `sSup_weightInnerFinite_shareReachableSet_comm`,
    `sSup_dotProduct_shareReachableSet_comm`.
  - Indicator-weight duality and connected upper bound (`lines 960–976`):
    `maxWeightENNReal_setIndicatorWeight_eq`,
    `maxWeight_setIndicatorWeight_eq`,
    `maxWeight_setIndicatorWeight_finset_le_one_sub`,
    `maxWeight_setIndicatorWeight_finset_le`,
    `maxWeight_setIndicatorWeight_le_one_sub_of_finite`,
    `maxWeight_setIndicatorWeight_le_of_finite`.
  - Attainment of linear functionals on finite graphs (`lines 980–987`):
    `exists_mem_shareReachableSet_weightInnerFinite_eq_sSup`,
    `exists_mem_shareReachableSet_weightInnerFintype_eq_sSup`,
    `exists_mem_shareReachableSet_dotProduct_eq_sSup`.

## Formalization Notes

- Formalization note on `line 970`: for every $u \in \mathcal{R}(\mathds{1}_{\{v\}})$, total weight
  conservation gives $u(G) = \mathds{1}_{\{v\}}(G) = 1$ (whereas $w(G) = |X|$ for
  $w = \mathds{1}_X$). Thus $v$-feasibility yields the stronger bound
  $w^*(v) \le 1 - \prod_{x \in X} \frac{d_G(v, x)}{d_G(v, x) + 1}$
  (`maxWeight_setIndicatorWeight_finset_le_one_sub`), which immediately implies the
  stated bound $w^*(v) \le |X| \left(1 - \prod_{x \in X} \frac{d_G(v, x)}{d_G(v, x) + 1}\right)$
  (`maxWeight_setIndicatorWeight_finset_le`) for all finite $X$. Both bounds are
  formalized.
-/

@[expose] public section

open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Inner Product Pairings on Weight Spaces -/

section WeightInnerENNReal

variable {V : Type*}

/-- Extended nonnegative inner product
$\langle c, u \rangle = \sum_{v \in V} c(v) u(v) \in [0, \infty]$ between two weight distributions
`c u : V → ℝ≥0`, well-defined unconditionally on arbitrary (finite or infinite) vertex types without
summability side-conditions. -/
noncomputable def weightInnerENNReal (c u : V → ℝ≥0) : ℝ≥0∞ :=
  ∑' v : V, (c v : ℝ≥0∞) * (u v : ℝ≥0∞)

lemma weightInnerENNReal_def (c u : V → ℝ≥0) :
    weightInnerENNReal c u = ∑' v : V, (c v : ℝ≥0∞) * (u v : ℝ≥0∞) := rfl

/-- Symmetry of the extended nonnegative inner product `weightInnerENNReal`. -/
theorem weightInnerENNReal_comm (c u : V → ℝ≥0) :
    weightInnerENNReal c u = weightInnerENNReal u c :=
  tsum_congr fun v ↦ mul_comm (c v : ℝ≥0∞) (u v : ℝ≥0∞)

@[simp, grind =]
lemma weightInnerENNReal_zero_left (u : V → ℝ≥0) : weightInnerENNReal 0 u = 0 := by
  simp [weightInnerENNReal_def]
@[simp, grind =]
lemma weightInnerENNReal_zero_right (c : V → ℝ≥0) : weightInnerENNReal c 0 = 0 := by
  simp [weightInnerENNReal_def]
@[simp] lemma weightInnerENNReal_one_left (u : V → ℝ≥0) :
    weightInnerENNReal 1 u = totalWeightENNReal u := by
  simp [weightInnerENNReal_def, totalWeightENNReal_def]
@[simp] lemma weightInnerENNReal_one_right (c : V → ℝ≥0) :
    weightInnerENNReal c 1 = totalWeightENNReal c := by
  rw [weightInnerENNReal_comm, weightInnerENNReal_one_left]
lemma weightInnerENNReal_add_left (c₁ c₂ u : V → ℝ≥0) :
    weightInnerENNReal (c₁ + c₂) u = weightInnerENNReal c₁ u + weightInnerENNReal c₂ u := by
  simp only [weightInnerENNReal_def, Pi.add_apply, ENNReal.coe_add, add_mul, tsum_add]
lemma weightInnerENNReal_add_right (c u₁ u₂ : V → ℝ≥0) :
    weightInnerENNReal c (u₁ + u₂) = weightInnerENNReal c u₁ + weightInnerENNReal c u₂ := by
  simp only [weightInnerENNReal_def, Pi.add_apply, ENNReal.coe_add, mul_add, tsum_add]
lemma weightInnerENNReal_smul_left (a : ℝ≥0) (c u : V → ℝ≥0) :
    weightInnerENNReal (a • c) u = (a : ℝ≥0∞) * weightInnerENNReal c u := by
  simp only [weightInnerENNReal_def, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_assoc,
    ENNReal.tsum_mul_left]
lemma weightInnerENNReal_smul_right (a : ℝ≥0) (c u : V → ℝ≥0) :
    weightInnerENNReal c (a • u) = (a : ℝ≥0∞) * weightInnerENNReal c u := by
  rw [weightInnerENNReal_comm, weightInnerENNReal_smul_left, weightInnerENNReal_comm]

/-- Pairing `unitWeight v` on the left with `u` extracts `(u v : ℝ≥0∞)`. -/
@[simp, grind =]
theorem weightInnerENNReal_unitWeight_left (v : V) (u : V → ℝ≥0) :
    weightInnerENNReal (unitWeight v) u = (u v : ℝ≥0∞) := by
  rw [weightInnerENNReal_def, tsum_eq_single v]
  · simp
  · intro x hxv; rw [unitWeight_of_ne hxv]; simp

/-- Pairing `unitWeight v` on the right with `c` extracts `(c v : ℝ≥0∞)`. -/
@[simp, grind =]
theorem weightInnerENNReal_unitWeight_right (c : V → ℝ≥0) (v : V) :
    weightInnerENNReal c (unitWeight v) = (c v : ℝ≥0∞) := by
  rw [weightInnerENNReal_comm, weightInnerENNReal_unitWeight_left]

/-- Pairing `setIndicatorWeight X` on the left with `u` computes `setWeightENNReal u X`. -/
@[simp, grind =]
theorem weightInnerENNReal_setIndicatorWeight_left (X : Set V) (u : V → ℝ≥0) :
    weightInnerENNReal (setIndicatorWeight X) u = setWeightENNReal u X := by
  rw [weightInnerENNReal_def, setWeightENNReal_eq_tsum_indicator]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ X
  · rw [setIndicatorWeight_apply_of_mem hx, Set.indicator_of_mem hx]; simp
  · rw [setIndicatorWeight_apply_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-- Pairing `setIndicatorWeight X` on the right with `c` computes `setWeightENNReal c X`. -/
@[simp, grind =]
theorem weightInnerENNReal_setIndicatorWeight_right (c : V → ℝ≥0) (X : Set V) :
    weightInnerENNReal c (setIndicatorWeight X) = setWeightENNReal c X := by
  rw [weightInnerENNReal_comm, weightInnerENNReal_setIndicatorWeight_left]

end WeightInnerENNReal

section WeightInnerFintype

variable {V : Type*} [Fintype V]

/-- Finite-type real inner product $\langle c, u \rangle = \sum_{v \in V} c(v) u(v) \in \mathbb{R}$
between a real functional `c : V → ℝ` and a weight distribution `u : V → ℝ≥0`. -/
def weightInnerFintype (c : V → ℝ) (u : V → ℝ≥0) : ℝ :=
  ∑ v : V, c v * (u v : ℝ)

lemma weightInnerFintype_def (c : V → ℝ) (u : V → ℝ≥0) :
    weightInnerFintype c u = ∑ v : V, c v * (u v : ℝ) := rfl

/-- `weightInnerFintype c u` coincides with the standard vector dot product
`c ⬝ᵥ fun v ↦ (u v : ℝ)`. -/
theorem weightInnerFintype_eq_dotProduct (c : V → ℝ) (u : V → ℝ≥0) :
    weightInnerFintype c u = c ⬝ᵥ fun v ↦ (u v : ℝ) := rfl

@[simp, grind =]
lemma weightInnerFintype_zero_left (u : V → ℝ≥0) : weightInnerFintype 0 u = 0 := by
  simp [weightInnerFintype_def]
@[simp, grind =]
lemma weightInnerFintype_zero_right (c : V → ℝ) : weightInnerFintype c 0 = 0 := by
  simp [weightInnerFintype_def]
lemma weightInnerFintype_add_left (c₁ c₂ : V → ℝ) (u : V → ℝ≥0) :
    weightInnerFintype (c₁ + c₂) u = weightInnerFintype c₁ u + weightInnerFintype c₂ u := by
  simp only [weightInnerFintype_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma weightInnerFintype_smul_left (a : ℝ) (c : V → ℝ) (u : V → ℝ≥0) :
    weightInnerFintype (a • c) u = a * weightInnerFintype c u := by
  simp only [weightInnerFintype_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
lemma weightInnerFintype_add_right (c : V → ℝ) (u₁ u₂ : V → ℝ≥0) :
    weightInnerFintype c (u₁ + u₂) = weightInnerFintype c u₁ + weightInnerFintype c u₂ := by
  simp only [weightInnerFintype_def, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
lemma weightInnerFintype_smul_right (c : V → ℝ) (a : ℝ≥0) (u : V → ℝ≥0) :
    weightInnerFintype c (a • u) = (a : ℝ) * weightInnerFintype c u := by
  rw [weightInnerFintype_def, weightInnerFintype_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

@[simp] lemma weightInnerFintype_unitWeight_left (v : V) (u : V → ℝ≥0) :
    weightInnerFintype (fun x ↦ (unitWeight v x : ℝ)) u = (u v : ℝ) := by
  rw [weightInnerFintype_def, Finset.sum_eq_single v]
  · simp
  · intro x _ hxv; rw [unitWeight_of_ne hxv]; simp
  · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
@[simp] lemma weightInnerFintype_unitWeight_right (c : V → ℝ) (v : V) :
    weightInnerFintype c (unitWeight v) = c v := by
  rw [weightInnerFintype_def, Finset.sum_eq_single v]
  · simp
  · intro x _ hxv; rw [unitWeight_of_ne hxv]; simp
  · exact fun hv ↦ False.elim (hv (Finset.mem_univ v))
@[simp] lemma weightInnerFintype_setIndicatorWeight_left (X : Set V) (u : V → ℝ≥0) :
    weightInnerFintype (fun x ↦ (setIndicatorWeight X x : ℝ)) u = setWeightReal u X := by
  rw [weightInnerFintype_def, setWeightReal_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ X
  · rw [setIndicatorWeight_apply_of_mem hx, Set.indicator_of_mem hx]; simp
  · rw [setIndicatorWeight_apply_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-- On a `Fintype` vertex type `V`, `weightInnerENNReal c u` reduces to the finite sum
`∑ v : V, (c v : ℝ≥0∞) * (u v : ℝ≥0∞)`. -/
theorem weightInnerENNReal_fintype (c u : V → ℝ≥0) :
    weightInnerENNReal c u = ∑ v : V, (c v : ℝ≥0∞) * (u v : ℝ≥0∞) := by
  rw [weightInnerENNReal_def, tsum_fintype]

/-- For nonnegative `c u : V → ℝ≥0` on `[Fintype V]`, `ENNReal.ofReal` of `weightInnerFintype`
equals `weightInnerENNReal c u`. -/
theorem ennreal_ofReal_weightInnerFintype (c u : V → ℝ≥0) :
    ENNReal.ofReal (weightInnerFintype (fun v ↦ (c v : ℝ)) u) = weightInnerENNReal c u := by
  rw [weightInnerFintype_def, weightInnerENNReal_fintype,
    ENNReal.ofReal_sum_of_nonneg fun v _ ↦ by positivity]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

end WeightInnerFintype

section WeightInnerFiniteDefs

variable {V : Type*}

/-- Real inner product $\langle c, u \rangle = \sum_{v \in V} c(v) u(v) \in \mathbb{R}$ defined via
`finsum`, equal to the exact finite sum on any `[Finite V]` vertex type without requiring a fixed
`Fintype V` instance in signatures. -/
noncomputable def weightInnerFinite (c : V → ℝ) (u : V → ℝ≥0) : ℝ :=
  ∑ᶠ v : V, c v * (u v : ℝ)

lemma weightInnerFinite_def (c : V → ℝ) (u : V → ℝ≥0) :
    weightInnerFinite c u = ∑ᶠ v : V, c v * (u v : ℝ) := rfl

@[simp, grind =]
lemma weightInnerFinite_zero_left (u : V → ℝ≥0) : weightInnerFinite 0 u = 0 := by
  simp [weightInnerFinite_def]
@[simp, grind =]
lemma weightInnerFinite_zero_right (c : V → ℝ) : weightInnerFinite c 0 = 0 := by
  simp [weightInnerFinite_def]
@[simp] lemma weightInnerFinite_unitWeight_left (v : V) (u : V → ℝ≥0) :
    weightInnerFinite (fun x ↦ (unitWeight v x : ℝ)) u = (u v : ℝ) := by
  rw [weightInnerFinite_def, finsum_eq_single _ v]
  · simp
  · intro x hxv; rw [unitWeight_of_ne hxv]; simp
@[simp] lemma weightInnerFinite_unitWeight_right (c : V → ℝ) (v : V) :
    weightInnerFinite c (unitWeight v) = c v := by
  rw [weightInnerFinite_def, finsum_eq_single _ v]
  · simp
  · intro x hxv; rw [unitWeight_of_ne hxv]; simp
@[simp] lemma weightInnerFinite_setIndicatorWeight_left (X : Set V) (u : V → ℝ≥0) :
    weightInnerFinite (fun x ↦ (setIndicatorWeight X x : ℝ)) u = setWeightReal u X := by
  rw [weightInnerFinite_def, setWeightReal_def, finsum_mem_def]
  congr 1; ext x
  by_cases hx : x ∈ X
  · rw [setIndicatorWeight_apply_of_mem hx, Set.indicator_of_mem hx]; simp
  · rw [setIndicatorWeight_apply_of_notMem hx, Set.indicator_of_notMem hx]; simp

end WeightInnerFiniteDefs

section WeightInnerFinite

variable {V : Type*} [Finite V]

private lemma continuous_sum_univ_real {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i : ι, f i x) := by
  classical
  have hmem : ∀ s : Finset ι, Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact hmem Finset.univ

/-- On a `[Finite V]` vertex type, `u ↦ weightInnerFinite c u` is continuous in the product
topology on `V → ℝ≥0`. -/
theorem continuous_weightInnerFinite (c : V → ℝ) :
    Continuous (fun u : V → ℝ≥0 ↦ weightInnerFinite c u) := by
  let _ := Fintype.ofFinite V
  have hfun : (fun u : V → ℝ≥0 ↦ weightInnerFinite c u) =
      fun u ↦ ∑ v : V, c v * (u v : ℝ) :=
    funext fun _ ↦ finsum_eq_sum_of_fintype _
  rw [hfun]
  exact continuous_sum_univ_real fun v ↦
    continuous_const.mul (NNReal.continuous_coe.comp (continuous_apply v))

/-- For nonnegative `c u : V → ℝ≥0` on `[Finite V]`, `ENNReal.ofReal` of `weightInnerFinite`
equals `weightInnerENNReal c u`. -/
theorem ennreal_ofReal_weightInnerFinite (c u : V → ℝ≥0) :
    ENNReal.ofReal (weightInnerFinite (fun v ↦ (c v : ℝ)) u) = weightInnerENNReal c u := by
  let _ := Fintype.ofFinite V
  rw [weightInnerFinite_def, finsum_eq_sum_of_fintype]
  exact ennreal_ofReal_weightInnerFintype c u

end WeightInnerFinite

section WeightInnerFiniteBridge

/-- Whenever `[Fintype V]` is available, `weightInnerFinite c u` agrees with
`weightInnerFintype c u`. -/
@[simp]
theorem weightInnerFinite_eq_weightInnerFintype {V : Type*} [Fintype V] (c : V → ℝ)
    (u : V → ℝ≥0) :
    weightInnerFinite c u = weightInnerFintype c u :=
  finsum_eq_sum_of_fintype _

end WeightInnerFiniteBridge

/-! ### 2. Move-Reversal Duality -/

section MoveReversalDuality

variable {V : Type*}

/-- Single-step finite-set symmetry of `shareOnReal`: on any finite subset `T : Set V` and for any
functions `c d : V → ℝ`, the finite sum of `c v * shareOnReal T d v` over `hT.toFinset` equals the
finite sum of `d v * shareOnReal T c v`. -/
theorem sum_mul_shareOnReal_eq {T : Set V} (hT : T.Finite) (c d : V → ℝ) :
    ∑ v ∈ hT.toFinset, c v * shareOnReal T d v =
      ∑ v ∈ hT.toFinset, d v * shareOnReal T c v := by
  have hl : ∀ v ∈ hT.toFinset,
      c v * shareOnReal T d v = c v * ((∑ x ∈ hT.toFinset, d x) / (hT.toFinset.card : ℝ)) :=
    fun v hv ↦ by rw [shareOnReal_apply_of_mem hT d (hT.mem_toFinset.mp hv)]
  have hr : ∀ v ∈ hT.toFinset,
      d v * shareOnReal T c v = d v * ((∑ x ∈ hT.toFinset, c x) / (hT.toFinset.card : ℝ)) :=
    fun v hv ↦ by rw [shareOnReal_apply_of_mem hT c (hT.mem_toFinset.mp hv)]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

private lemma summable_of_eq_off_finset {f g : V → ℝ} (F : Finset V) (hout : ∀ v ∉ F, f v = g v)
    (hf : Summable f) : Summable g := by
  have hd : HasSum (fun v ↦ g v - f v) (∑ v ∈ F, (g v - f v)) :=
    hasSum_sum_of_ne_finset_zero fun v hv ↦ sub_eq_zero.mpr (hout v hv).symm
  have heq : (fun v ↦ f v + (g v - f v)) = g := funext fun v ↦ add_sub_cancel (f v) (g v)
  exact heq ▸ hf.add hd.summable

private lemma hasSum_of_eq_off_finset_of_sum_eq {f g : V → ℝ} (F : Finset V)
    (hout : ∀ v ∉ F, f v = g v) (hsum : ∑ v ∈ F, f v = ∑ v ∈ F, g v) {s : ℝ}
    (hf : HasSum f s) : HasSum g s := by
  have hd : HasSum (fun v ↦ g v - f v) (∑ v ∈ F, (g v - f v)) :=
    hasSum_sum_of_ne_finset_zero fun v hv ↦ sub_eq_zero.mpr (hout v hv).symm
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hd
  have hfg := hf.add hd
  have heq : (fun v ↦ f v + (g v - f v)) = g := funext fun v ↦ add_sub_cancel (f v) (g v)
  rwa [heq, add_zero] at hfg

/-- Single-step `HasSum` self-adjointness of `shareOnReal` on any subset `T : Set V`. -/
theorem hasSum_mul_shareOnReal_iff (T : Set V) (c d : V → ℝ) (s : ℝ) :
    HasSum (fun v : V ↦ c v * shareOnReal T d v) s ↔
      HasSum (fun v : V ↦ d v * shareOnReal T c v) s := by
  classical
  by_cases hT : T.Finite
  · have hout : ∀ v ∉ hT.toFinset, c v * shareOnReal T d v = d v * shareOnReal T c v := by
      intro v hv
      have hvT : v ∉ T := fun h ↦ hv (hT.mem_toFinset.mpr h)
      rw [shareOnReal_apply_of_notMem d hvT, shareOnReal_apply_of_notMem c hvT, mul_comm]
    have hsum := sum_mul_shareOnReal_eq hT c d
    exact ⟨hasSum_of_eq_off_finset_of_sum_eq hT.toFinset hout hsum,
      hasSum_of_eq_off_finset_of_sum_eq hT.toFinset (fun v hv ↦ (hout v hv).symm) hsum.symm⟩
  · have hd : shareOnReal T d = d := by
      rw [shareOnReal_def T d]; split_ifs with h; exacts [False.elim (hT h.1), rfl]
    have hc : shareOnReal T c = c := by
      rw [shareOnReal_def T c]; split_ifs with h; exacts [False.elim (hT h.1), rfl]
    have hcomm : (fun v : V ↦ c v * d v) = fun v : V ↦ d v * c v := funext fun v ↦ mul_comm _ _
    rw [hd, hc, hcomm]

/-- Move-reversal `HasSum` duality for two real functions `c d : V → ℝ` on an arbitrary (possibly
infinite) graph `G`: `∑ v, c v * (applyMovesReal G ms d v)` converges to `s` if and only if
`∑ v, d v * (applyMovesReal G ms.reverse c v)` converges to `s`. -/
theorem hasSum_mul_applyMovesReal_iff {G : SimpleGraph V} (c d : V → ℝ)
    (ms : List (SharingMove G)) (s : ℝ) :
    HasSum (fun v : V ↦ c v * applyMovesReal G ms d v) s ↔
      HasSum (fun v : V ↦ d v * applyMovesReal G ms.reverse c v) s := by
  induction ms generalizing c d with
  | nil =>
    have hcomm : (fun v : V ↦ c v * d v) = fun v : V ↦ d v * c v := funext fun v ↦ mul_comm _ _
    simp only [List.reverse_nil, applyMovesReal_nil, hcomm]
  | cons T rest ih =>
    have hcomm :
        (fun v : V ↦ shareOnReal T.1 d v * applyMovesReal G rest.reverse c v) =
          fun v : V ↦ applyMovesReal G rest.reverse c v * shareOnReal T.1 d v :=
      funext fun v ↦ mul_comm _ _
    rw [applyMovesReal_cons, ih c (shareOnReal T.1 d), hcomm,
      hasSum_mul_shareOnReal_iff T.1 (applyMovesReal G rest.reverse c) d s,
      List.reverse_cons, applyMovesReal_append, applyMovesReal_cons, applyMovesReal_nil]

/-- **Move-Reversal Duality (`HasSum` Form)**: on any (finite or infinite) graph `G`, for any
functional `c : V → ℝ`, weight distribution `w : V → ℝ≥0`, finite move sequence
`ms : List (SharingMove G)`, and `s : ℝ`, the series $\sum_{v \in V} c(v) w'(v)$ has sum `s` (where
`w' = applyMoves G ms w`) if and only if $\sum_{v \in V} w(v) c'(v)$ has sum `s` (where
`c' = applyMovesReal G ms.reverse c`). -/
theorem hasSum_mul_applyMoves_iff {G : SimpleGraph V} (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) (s : ℝ) :
    HasSum (fun v : V ↦ c v * (applyMoves G ms w v : ℝ)) s ↔
      HasSum (fun v : V ↦ (w v : ℝ) * applyMovesReal G ms.reverse c v) s := by
  have hcoe :
      (fun v : V ↦ c v * (applyMoves G ms w v : ℝ)) =
        fun v : V ↦ c v * applyMovesReal G ms (fun x ↦ (w x : ℝ)) v :=
    funext fun v ↦ by rw [coe_applyMoves_apply]
  rw [hcoe]
  exact hasSum_mul_applyMovesReal_iff c (fun x ↦ (w x : ℝ)) ms s

/-- Summability invariance of `v ↦ c v * (applyMoves G ms w v : ℝ)` under finite sequences of
sharing moves on an arbitrary graph `G`. -/
theorem summable_mul_applyMoves_iff {G : SimpleGraph V} (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    Summable (fun v : V ↦ c v * (applyMoves G ms w v : ℝ)) ↔
      Summable (fun v : V ↦ c v * (w v : ℝ)) := by
  induction ms generalizing w with
  | nil => rfl
  | cons T rest ih =>
    rw [applyMoves_cons, ih (shareOn T.1 w)]
    have hout : ∀ v ∉ T.finite.toFinset,
        c v * (shareOn T.1 w v : ℝ) = c v * (w v : ℝ) := fun v hv ↦ by
      rw [shareOn_apply_of_notMem w (fun h ↦ hv (T.finite.mem_toFinset.mpr h))]
    exact ⟨summable_of_eq_off_finset T.finite.toFinset hout,
      summable_of_eq_off_finset T.finite.toFinset fun v hv ↦ (hout v hv).symm⟩

/-- Summability invariance of `v ↦ (w v : ℝ) * applyMovesReal G ms.reverse c v` under finite
sequences of sharing moves on an arbitrary graph `G`. -/
@[simp]
theorem summable_mul_applyMovesReal_reverse_iff {G : SimpleGraph V} (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    Summable (fun v : V ↦ (w v : ℝ) * applyMovesReal G ms.reverse c v) ↔
      Summable (fun v : V ↦ c v * (w v : ℝ)) := by
  have heq : Summable (fun v : V ↦ (w v : ℝ) * applyMovesReal G ms.reverse c v) ↔
      Summable (fun v : V ↦ c v * (applyMoves G ms w v : ℝ)) :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨s, (hasSum_mul_applyMoves_iff c w ms s).mpr hs⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, (hasSum_mul_applyMoves_iff c w ms s).mp hs⟩⟩
  exact heq.trans (summable_mul_applyMoves_iff c w ms)

/-- Under `Summable (fun v ↦ c v * (w v : ℝ))`, `v ↦ c v * (applyMoves G ms w v : ℝ)` is summable
with `HasSum` equal to `∑' v : V, (w v : ℝ) * applyMovesReal G ms.reverse c v`. -/
theorem hasSum_mul_applyMoves_of_summable {G : SimpleGraph V} {c : V → ℝ} {w : V → ℝ≥0}
    (hsum : Summable fun v : V ↦ c v * (w v : ℝ)) (ms : List (SharingMove G)) :
    HasSum (fun v : V ↦ c v * (applyMoves G ms w v : ℝ))
      (∑' v : V, (w v : ℝ) * applyMovesReal G ms.reverse c v) :=
  (hasSum_mul_applyMoves_iff c w ms _).mpr
    ((summable_mul_applyMovesReal_reverse_iff c w ms).mpr hsum).hasSum

/-- Summable `tsum` move-reversal duality on an arbitrary graph `G`: when `v ↦ c v * (w v : ℝ)` is
summable, both dual pairings converge and have the same `tsum`. -/
theorem tsum_mul_applyMoves_of_summable {G : SimpleGraph V} {c : V → ℝ} {w : V → ℝ≥0}
    (hsum : Summable fun v : V ↦ c v * (w v : ℝ)) (ms : List (SharingMove G)) :
    (∑' v : V, c v * (applyMoves G ms w v : ℝ)) =
      ∑' v : V, (w v : ℝ) * applyMovesReal G ms.reverse c v :=
  (hasSum_mul_applyMoves_of_summable hsum ms).tsum_eq

/-- Unconditional `tsum` move-reversal duality on an arbitrary graph `G` (since summability of both
sides is simultaneously equivalent to `Summable (fun v ↦ c v * (w v : ℝ))`). -/
theorem tsum_mul_applyMoves {G : SimpleGraph V} (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    (∑' v : V, c v * (applyMoves G ms w v : ℝ)) =
      ∑' v : V, (w v : ℝ) * applyMovesReal G ms.reverse c v := by
  by_cases hsum : Summable fun v : V ↦ c v * (w v : ℝ)
  · exact tsum_mul_applyMoves_of_summable hsum ms
  · have h₁ : ¬ Summable fun v : V ↦ c v * (applyMoves G ms w v : ℝ) :=
      fun h ↦ hsum ((summable_mul_applyMoves_iff c w ms).mp h)
    have h₂ : ¬ Summable fun v : V ↦ (w v : ℝ) * applyMovesReal G ms.reverse c v :=
      fun h ↦ hsum ((summable_mul_applyMovesReal_reverse_iff c w ms).mp h)
    rw [tsum_eq_zero_of_not_summable h₁, tsum_eq_zero_of_not_summable h₂]

private lemma ennreal_tsum_split_finset (F : Finset V) (f : V → ℝ≥0∞) :
    (∑' v : V, f v) =
      (∑ v ∈ F, f v) + ∑' v : V, (F : Set V)ᶜ.indicator f v := by
  classical
  have hpt : ∀ v : V, f v = (F : Set V).indicator f v + (F : Set V)ᶜ.indicator f v :=
    fun v ↦ (congr_fun (Set.indicator_self_add_compl (F : Set V) f) v).symm
  rw [tsum_congr hpt, tsum_add]
  congr 1
  rw [tsum_eq_sum (s := F)]
  · exact Finset.sum_congr rfl fun _ hv ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hv) f
  · exact fun _ hv ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hv) f

/-- Single-step `[0, ∞]` self-adjointness of `shareOn` on any subset `T : Set V`. -/
theorem weightInnerENNReal_shareOn (T : Set V) (c w : V → ℝ≥0) :
    weightInnerENNReal c (shareOn T w) = weightInnerENNReal w (shareOn T c) := by
  classical
  by_cases hT : T.Finite
  · let F : Finset V := hT.toFinset
    rw [weightInnerENNReal_def, weightInnerENNReal_def,
      ennreal_tsum_split_finset F (fun v ↦ (c v : ℝ≥0∞) * (shareOn T w v : ℝ≥0∞)),
      ennreal_tsum_split_finset F (fun v ↦ (w v : ℝ≥0∞) * (shareOn T c v : ℝ≥0∞))]
    congr 1
    · have hreal : ∑ v ∈ F, (c v : ℝ) * (shareOn T w v : ℝ) =
          ∑ v ∈ F, (w v : ℝ) * (shareOn T c v : ℝ) := by
        simpa only [coe_shareOn_apply] using
          sum_mul_shareOnReal_eq hT (fun v ↦ (c v : ℝ)) (fun v ↦ (w v : ℝ))
      have hnnreal : ∑ v ∈ F, c v * shareOn T w v = ∑ v ∈ F, w v * shareOn T c v := by
        exact_mod_cast hreal
      have henn := congr_arg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) hnnreal
      push_cast at henn; exact henn
    · refine tsum_congr fun v ↦ ?_
      by_cases hv : v ∈ (F : Set V)
      · have hvc : v ∉ (F : Set V)ᶜ := by simp [hv]
        rw [Set.indicator_of_notMem hvc, Set.indicator_of_notMem hvc]
      · have hvc : v ∈ (F : Set V)ᶜ := hv
        have hvT : v ∉ T := fun h ↦ hv (Finset.mem_coe.mpr (hT.mem_toFinset.mpr h))
        rw [Set.indicator_of_mem hvc, Set.indicator_of_mem hvc,
          shareOn_apply_of_notMem w hvT, shareOn_apply_of_notMem c hvT, mul_comm]
  · have hw : shareOn T w = w := by
      rw [shareOn_def T w]; split_ifs with h; exacts [False.elim (hT h.1), rfl]
    have hc : shareOn T c = c := by
      rw [shareOn_def T c]; split_ifs with h; exacts [False.elim (hT h.1), rfl]
    rw [hw, hc, weightInnerENNReal_comm]

/-- **Move-Reversal Duality (`ℝ≥0∞` Form)**: on any (finite or infinite) graph `G`, for all weight
distributions `c w : V → ℝ≥0` and any finite sequence `ms` of sharing moves,
$\langle c, A_{T_k} \cdots A_{T_1} w \rangle = \langle w, A_{T_1} \cdots A_{T_k} c \rangle$ in
`[0, ∞]`. -/
theorem weightInnerENNReal_applyMoves (G : SimpleGraph V) (c w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    weightInnerENNReal c (applyMoves G ms w) =
      weightInnerENNReal w (applyMoves G ms.reverse c) := by
  induction ms generalizing c w with
  | nil => exact weightInnerENNReal_comm c w
  | cons T rest ih =>
    calc weightInnerENNReal c (applyMoves G (T :: rest) w)
        = weightInnerENNReal c (applyMoves G rest (shareOn T.1 w)) := rfl
      _ = weightInnerENNReal (shareOn T.1 w) (applyMoves G rest.reverse c) :=
          ih c (shareOn T.1 w)
      _ = weightInnerENNReal (applyMoves G rest.reverse c) (shareOn T.1 w) :=
          weightInnerENNReal_comm _ _
      _ = weightInnerENNReal w (shareOn T.1 (applyMoves G rest.reverse c)) :=
          weightInnerENNReal_shareOn T.1 _ w
      _ = weightInnerENNReal w (applyMoves G (T :: rest).reverse c) := by
          rw [List.reverse_cons, applyMoves_append, applyMoves_cons, applyMoves_nil]

end MoveReversalDuality

section MoveReversalFintypeMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reversing a sequence `ms` of sharing moves transposes its product matrix:
`movesMatrix G ms.reverse = (movesMatrix G ms)ᵀ`. -/
@[simp]
theorem movesMatrix_reverse (G : SimpleGraph V) (ms : List (SharingMove G)) :
    movesMatrix G ms.reverse = (movesMatrix G ms)ᵀ := by
  induction ms with
  | nil => simp
  | cons T rest ih =>
    rw [List.reverse_cons, movesMatrix_append, movesMatrix_singleton, ih,
      movesMatrix_cons, Matrix.transpose_mul, sharingMatrix_transpose]

end MoveReversalFintypeMatrix

section MoveReversalFintype
variable {V : Type*} [Fintype V]

/-- Finite-graph `dotProduct` move-reversal duality for two real functions `c d : V → ℝ`. -/
theorem dotProduct_applyMovesReal_eq (G : SimpleGraph V) (c d : V → ℝ) (ms : List (SharingMove G)) :
    c ⬝ᵥ applyMovesReal G ms d = d ⬝ᵥ applyMovesReal G ms.reverse c :=
  ((hasSum_mul_applyMovesReal_iff c d ms _).mp (hasSum_fintype _)).unique (hasSum_fintype _)

/-- **Move-Reversal Duality (`dotProduct` Form)**: on a finite graph `[Fintype V]`, for any
`c : V → ℝ`, `w : V → ℝ≥0`, and `ms : List (SharingMove G)`,
`c ⬝ᵥ (applyMoves G ms w ·) = (w ·) ⬝ᵥ applyMovesReal G ms.reverse c`. -/
theorem dotProduct_applyMoves_eq (G : SimpleGraph V) (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    c ⬝ᵥ (fun v ↦ (applyMoves G ms w v : ℝ)) =
      (fun v ↦ (w v : ℝ)) ⬝ᵥ applyMovesReal G ms.reverse c :=
  ((hasSum_mul_applyMoves_iff c w ms _).mp (hasSum_fintype _)).unique (hasSum_fintype _)

/-- `weightInnerFintype` move-reversal duality for nonnegative `c w : V → ℝ≥0` on `[Fintype V]`. -/
theorem weightInnerFintype_applyMoves_comm (G : SimpleGraph V) (c w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    weightInnerFintype (fun v ↦ (c v : ℝ)) (applyMoves G ms w) =
      weightInnerFintype (fun v ↦ (w v : ℝ)) (applyMoves G ms.reverse c) := by
  rw [weightInnerFintype_eq_dotProduct, dotProduct_applyMoves_eq, weightInnerFintype_eq_dotProduct]
  congr 1; ext v; exact (coe_applyMoves_apply G ms.reverse c v).symm

end MoveReversalFintype

section MoveReversalFinite
variable {V : Type*} [Finite V]

/-- `weightInnerFinite` move-reversal duality for signed `c : V → ℝ` and `w : V → ℝ≥0` on
`[Finite V]`. -/
theorem weightInnerFinite_applyMoves_eq (G : SimpleGraph V) (c : V → ℝ) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    weightInnerFinite c (applyMoves G ms w) =
      ∑ᶠ v : V, (w v : ℝ) * applyMovesReal G ms.reverse c v := by
  let _ := Fintype.ofFinite V
  rw [weightInnerFinite_eq_weightInnerFintype, weightInnerFintype_eq_dotProduct,
    finsum_eq_sum_of_fintype]
  exact dotProduct_applyMoves_eq G c w ms

/-- `weightInnerFinite` move-reversal duality for nonnegative `c w : V → ℝ≥0` on `[Finite V]`. -/
theorem weightInnerFinite_applyMoves_comm (G : SimpleGraph V) (c w : V → ℝ≥0)
    (ms : List (SharingMove G)) :
    weightInnerFinite (fun v ↦ (c v : ℝ)) (applyMoves G ms w) =
      weightInnerFinite (fun v ↦ (w v : ℝ)) (applyMoves G ms.reverse c) := by
  let _ := Fintype.ofFinite V
  simp only [weightInnerFinite_eq_weightInnerFintype]
  exact weightInnerFintype_applyMoves_comm G c w ms

end MoveReversalFinite

/-! ### 3. Role-Interchange Supremum Duality -/

section SwitchDualityArbitrary
variable {V : Type*}

/-- Image-set equality in `[0, ∞]`: the set of inner products `⟨c, w'⟩` as `w'` ranges over
`shareReachableSet G w` equals the set of inner products `⟨w, c'⟩` as `c'` ranges over
`shareReachableSet G c`. -/
theorem image_weightInnerENNReal_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    (fun w' ↦ weightInnerENNReal c w') '' shareReachableSet G w =
      (fun c' ↦ weightInnerENNReal w c') '' shareReachableSet G c := by
  have hsub : ∀ a b : V → ℝ≥0,
      (fun b' ↦ weightInnerENNReal a b') '' shareReachableSet G b ⊆
        (fun a' ↦ weightInnerENNReal b a') '' shareReachableSet G a := by
    rintro a b _ ⟨b', hb', rfl⟩
    obtain ⟨ms, rfl⟩ := (isShareReachable_def G b b').mp (mem_shareReachableSet_iff.mp hb')
    exact ⟨applyMoves G ms.reverse a,
      mem_shareReachableSet_iff.mpr ((isShareReachable_def G a _).mpr ⟨ms.reverse, rfl⟩),
      (weightInnerENNReal_applyMoves G a b ms).symm⟩
  exact Set.Subset.antisymm (hsub c w) (hsub w c)

/-- **Role-Interchange Duality (`ℝ≥0∞` Form)**: for any (finite or infinite) graph `G` and any
weight distributions `c w : V → ℝ≥0`,
$\sup_{w' \in \mathcal{R}(w)} \langle c, w' \rangle =
\sup_{c' \in \mathcal{R}(c)} \langle w, c' \rangle$ in `[0, ∞]`. -/
theorem iSup_weightInnerENNReal_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    (⨆ w' ∈ shareReachableSet G w, weightInnerENNReal c w') =
      ⨆ c' ∈ shareReachableSet G c, weightInnerENNReal w c' := by
  rw [← sSup_image, image_weightInnerENNReal_shareReachableSet_comm G c w, sSup_image]

end SwitchDualityArbitrary

section SwitchDualityFinite
variable {V : Type*} [Finite V]

/-- On a finite graph `[Finite V]`, the image of `shareReachableSet G w` under any linear functional
`weightInnerFinite c` is bounded above. -/
theorem bddAbove_weightInnerFinite_shareReachableSet (G : SimpleGraph V) (c : V → ℝ) (w : V → ℝ≥0) :
    BddAbove ((fun u : V → ℝ≥0 ↦ weightInnerFinite c u) '' shareReachableSet G w) :=
  ((isCompact_shareReachableSet G w).image (continuous_weightInnerFinite c)).bddAbove

/-- Image-set equality of real inner products on `[Finite V]` under interchanging `(c, w)`. -/
theorem image_weightInnerFinite_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    (fun w' ↦ weightInnerFinite (fun v ↦ (c v : ℝ)) w') '' shareReachableSet G w =
      (fun c' ↦ weightInnerFinite (fun v ↦ (w v : ℝ)) c') '' shareReachableSet G c := by
  have hsub : ∀ a b : V → ℝ≥0,
      (fun b' ↦ weightInnerFinite (fun v ↦ (a v : ℝ)) b') '' shareReachableSet G b ⊆
        (fun a' ↦ weightInnerFinite (fun v ↦ (b v : ℝ)) a') '' shareReachableSet G a := by
    rintro a b _ ⟨b', hb', rfl⟩
    obtain ⟨ms, rfl⟩ := (isShareReachable_def G b b').mp (mem_shareReachableSet_iff.mp hb')
    exact ⟨applyMoves G ms.reverse a,
      mem_shareReachableSet_iff.mpr ((isShareReachable_def G a _).mpr ⟨ms.reverse, rfl⟩),
      (weightInnerFinite_applyMoves_comm G a b ms).symm⟩
  exact Set.Subset.antisymm (hsub c w) (hsub w c)

/-- **Role-Interchange Duality (`[Finite V]` Real `sSup` Form)**: on any finite graph `G` and for
all `c w : V → ℝ≥0`, `sSup { ⟨c, w'⟩ | w' ∈ ℛ(w) } = sSup { ⟨w, c'⟩ | c' ∈ ℛ(c) }`. -/
theorem sSup_weightInnerFinite_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    sSup ((fun w' ↦ weightInnerFinite (fun v ↦ (c v : ℝ)) w') '' shareReachableSet G w) =
      sSup ((fun c' ↦ weightInnerFinite (fun v ↦ (w v : ℝ)) c') '' shareReachableSet G c) := by
  rw [image_weightInnerFinite_shareReachableSet_comm G c w]

end SwitchDualityFinite

section SwitchDualityFintype
variable {V : Type*} [Fintype V]

/-- On a `[Fintype V]` graph, the image of `shareReachableSet G w` under `c ⬝ᵥ (·)` is bounded
above. -/
theorem bddAbove_dotProduct_shareReachableSet (G : SimpleGraph V) (c : V → ℝ) (w : V → ℝ≥0) :
    BddAbove ((fun u : V → ℝ≥0 ↦ c ⬝ᵥ fun v ↦ (u v : ℝ)) '' shareReachableSet G w) := by
  have heq : (fun u : V → ℝ≥0 ↦ c ⬝ᵥ fun v ↦ (u v : ℝ)) = weightInnerFinite c :=
    funext fun u ↦ (weightInnerFinite_eq_weightInnerFintype c u).symm
  rw [heq]; exact bddAbove_weightInnerFinite_shareReachableSet G c w

/-- **Role-Interchange Duality (`[Fintype V]` `weightInnerFintype` Form)**. -/
theorem sSup_weightInnerFintype_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    sSup ((fun w' ↦ weightInnerFintype (fun v ↦ (c v : ℝ)) w') '' shareReachableSet G w) =
      sSup ((fun c' ↦ weightInnerFintype (fun v ↦ (w v : ℝ)) c') '' shareReachableSet G c) := by
  simpa only [weightInnerFinite_eq_weightInnerFintype] using
    sSup_weightInnerFinite_shareReachableSet_comm G c w

/-- **Role-Interchange Duality (`[Fintype V]` `dotProduct` Form)**. -/
theorem sSup_dotProduct_shareReachableSet_comm (G : SimpleGraph V) (c w : V → ℝ≥0) :
    sSup ((fun w' : V → ℝ≥0 ↦ (fun v ↦ (c v : ℝ)) ⬝ᵥ fun v ↦ (w' v : ℝ)) ''
        shareReachableSet G w) =
      sSup ((fun c' : V → ℝ≥0 ↦ (fun v ↦ (w v : ℝ)) ⬝ᵥ fun v ↦ (c' v : ℝ)) ''
        shareReachableSet G c) :=
  sSup_weightInnerFintype_shareReachableSet_comm G c w

end SwitchDualityFintype

/-! ### 4. Indicator-Source / Subset-Target Duality and Distance-Product Bounds -/

section IndicatorSubsetDuality
variable {V : Type*}

/-- **Indicator-Subset Duality (`ℝ≥0∞` Form)**: for any (finite or infinite) graph `G`, vertex
`v : V`, and subset `X : Set V`, maximizing the weight at `v` starting from `setIndicatorWeight X`
coincides with maximizing `setWeightENNReal u X` over `u ∈ shareReachableSet G (unitWeight v)`. -/
theorem maxWeightENNReal_setIndicatorWeight_eq (G : SimpleGraph V) (v : V) (X : Set V) :
    maxWeightENNReal G (setIndicatorWeight X) v =
      ⨆ u ∈ shareReachableSet G (unitWeight v), setWeightENNReal u X := by
  rw [maxWeightENNReal_def]
  simp_rw [← weightInnerENNReal_unitWeight_left v,
    iSup_weightInnerENNReal_shareReachableSet_comm G (unitWeight v) (setIndicatorWeight X),
    weightInnerENNReal_setIndicatorWeight_left]

/-- Every distribution `u` reachable from `unitWeight v` on any (possibly infinite) graph `G` has
finite support. -/
theorem finite_support_of_mem_shareReachableSet_unitWeight {G : SimpleGraph V} {v : V}
    {u : V → ℝ≥0} (hu : u ∈ shareReachableSet G (unitWeight v)) :
    (Function.support u).Finite := by
  obtain ⟨ms, rfl⟩ := (isShareReachable_def G _ _).mp (mem_shareReachableSet_iff.mp hu)
  let U : Set V := insert v (⋃ T ∈ ms, T.1)
  have hU : U.Finite :=
    (Set.Finite.biUnion (List.finite_toSet ms) fun T _ ↦ T.finite).insert v
  refine hU.subset fun x hx ↦ ?_
  by_contra hxU
  have hxv : x ≠ v := fun h ↦ hxU (h ▸ Set.mem_insert v _)
  have hxms : ∀ T ∈ ms, x ∉ T.1 :=
    fun T hT h ↦ hxU (Set.mem_insert_of_mem v (Set.mem_iUnion₂.mpr ⟨T, hT, h⟩))
  exact hx ((applyMoves_apply_of_forall_notMem (unitWeight v) hxms).trans (unitWeight_of_ne hxv))

private lemma indicator_inter_support_eq {α : Type*} [Zero α] (u : V → ℝ≥0) (X : Set V)
    {f : V → α} (hf : ∀ x, u x = 0 → f x = 0) :
    X.indicator f = (X ∩ Function.support u).indicator f := by
  ext x
  by_cases hxX : x ∈ X
  · by_cases hxu : u x = 0
    · have hxS : x ∉ X ∩ Function.support u := fun h ↦ h.2 hxu
      rw [Set.indicator_of_mem hxX, hf x hxu, Set.indicator_of_notMem hxS]
    · have hxS : x ∈ X ∩ Function.support u := ⟨hxX, hxu⟩
      rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxS]
  · have hxS : x ∉ X ∩ Function.support u := fun h ↦ hxX h.1
    rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxS]

private lemma setWeightReal_eq_finsetWeight_inter_support {u : V → ℝ≥0}
    (hu : (Function.support u).Finite) (X : Set V) :
    setWeightReal u X = (finsetWeight u (hu.inter_of_right X).toFinset : ℝ) := by
  have hS : (X ∩ Function.support u).Finite := hu.inter_of_right X
  rw [setWeightReal_def, finsum_mem_def,
    indicator_inter_support_eq u X (fun _ hx ↦ by simp [hx]),
    ← finsum_mem_def, ← setWeightReal_def, setWeightReal_of_finite hS u]

private lemma setWeightENNReal_eq_finsetWeight_inter_support {u : V → ℝ≥0}
    (hu : (Function.support u).Finite) (X : Set V) :
    setWeightENNReal u X = (finsetWeight u (hu.inter_of_right X).toFinset : ℝ≥0∞) := by
  have hS : (X ∩ Function.support u).Finite := hu.inter_of_right X
  rw [setWeightENNReal_eq_tsum_indicator,
    indicator_inter_support_eq u X (fun _ hx ↦ by simp [hx]),
    ← setWeightENNReal_eq_tsum_indicator, ← setWeightENNReal_coe_finset u hS.toFinset,
    hS.coe_toFinset]

/-- Whenever `u : V → ℝ≥0` has finite support, `ENNReal.ofReal (setWeightReal u X)` coincides with
`setWeightENNReal u X` for every (possibly infinite) subset `X : Set V`. -/
theorem ennreal_ofReal_setWeightReal_of_finite_support {u : V → ℝ≥0}
    (hu : (Function.support u).Finite) (X : Set V) :
    ENNReal.ofReal (setWeightReal u X) = setWeightENNReal u X := by
  rw [setWeightReal_eq_finsetWeight_inter_support hu X,
    setWeightENNReal_eq_finsetWeight_inter_support hu X, ENNReal.ofReal_coe_nnreal]

/-- For every `u ∈ shareReachableSet G (unitWeight v)` and any subset `X : Set V`,
`setWeightReal u X ≤ 1`. -/
theorem setWeightReal_le_one_of_mem_shareReachableSet_unitWeight {G : SimpleGraph V} {v : V}
    {u : V → ℝ≥0} (hu : u ∈ shareReachableSet G (unitWeight v)) (X : Set V) :
    setWeightReal u X ≤ 1 := by
  have hfin := finite_support_of_mem_shareReachableSet_unitWeight hu
  have hle : ENNReal.ofReal (setWeightReal u X) ≤ ENNReal.ofReal 1 := by
    rw [ennreal_ofReal_setWeightReal_of_finite_support hfin X, ENNReal.ofReal_one]
    calc setWeightENNReal u X ≤ totalWeightENNReal u := setWeightENNReal_le_totalWeightENNReal u X
      _ = totalWeightENNReal (unitWeight v) :=
          (mem_shareReachableSet_iff.mp hu).totalWeightENNReal_eq
      _ = 1 := totalWeightENNReal_unitWeight v
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

/-- Pointwise evaluation at `v` is bounded above (by `1`) on
`shareReachableSet G (setIndicatorWeight X)` for any graph `G` and subset `X : Set V`. -/
theorem bddAbove_eval_shareReachableSet_setIndicatorWeight (G : SimpleGraph V) (v : V) (X : Set V) :
    BddAbove ((fun w' : V → ℝ≥0 ↦ (w' v : ℝ)) '' shareReachableSet G (setIndicatorWeight X)) :=
  bddAbove_eval_shareReachableSet_of_bddAbove G
    ⟨1, by rintro _ ⟨x, rfl⟩; exact setIndicatorWeight_le_one X x⟩ v

/-- Subset weight `setWeightReal · X` is bounded above (by `1`) on
`shareReachableSet G (unitWeight v)` for any graph `G`, vertex `v : V`, and subset `X : Set V`. -/
theorem bddAbove_setWeightReal_shareReachableSet_unitWeight (G : SimpleGraph V) (v : V)
    (X : Set V) :
    BddAbove ((fun u : V → ℝ≥0 ↦ setWeightReal u X) '' shareReachableSet G (unitWeight v)) :=
  ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact setWeightReal_le_one_of_mem_shareReachableSet_unitWeight hu X⟩

/-- **Indicator-Subset Duality (Real `sSup` Form)**: for any (finite or infinite) graph `G`, vertex
`v : V`, and subset `X : Set V`,
`maxWeight G (setIndicatorWeight X) v = sSup { setWeightReal u X | u ∈ ℛ(unitWeight v) }`
(with both `sSup`s bounded in `[0, 1]` and each `setWeightReal u X` an exact finite sum). -/
theorem maxWeight_setIndicatorWeight_eq (G : SimpleGraph V) (v : V) (X : Set V) :
    maxWeight G (setIndicatorWeight X) v =
      sSup ((fun u : V → ℝ≥0 ↦ setWeightReal u X) '' shareReachableSet G (unitWeight v)) := by
  have hbdd_lhs := bddAbove_eval_shareReachableSet_setIndicatorWeight G v X
  have hne_top : maxWeightENNReal G (setIndicatorWeight X) v ≠ ⊤ :=
    (maxWeightENNReal_ne_top_iff_bddAbove G (setIndicatorWeight X) v).mpr hbdd_lhs
  have hbdd_rhs := bddAbove_setWeightReal_shareReachableSet_unitWeight G v X
  let R : ℝ := sSup ((fun u : V → ℝ≥0 ↦ setWeightReal u X) '' shareReachableSet G (unitWeight v))
  have hR_nonneg : 0 ≤ R :=
    (setWeightReal_nonneg (unitWeight v) X).trans
      (le_csSup hbdd_rhs ⟨unitWeight v, self_mem_shareReachableSet G (unitWeight v), rfl⟩)
  have hofReal_R :
      ENNReal.ofReal R = ⨆ u ∈ shareReachableSet G (unitWeight v), setWeightENNReal u X := by
    apply le_antisymm
    · let M : ℝ≥0∞ := ⨆ u ∈ shareReachableSet G (unitWeight v), setWeightENNReal u X
      have hM_le_one : M ≤ 1 := by
        dsimp only [M]
        rw [← maxWeightENNReal_setIndicatorWeight_eq G v X, maxWeightENNReal_le_iff]
        intro w' hw'
        obtain ⟨ms, rfl⟩ := (isShareReachable_def G _ _).mp (mem_shareReachableSet_iff.mp hw')
        exact_mod_cast applyMoves_le_of_forall_le ms (setIndicatorWeight_le_one X) v
      have hM_ne_top : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le_one
      have hR_le : R ≤ M.toReal := by
        refine csSup_le ((shareReachableSet_nonempty G (unitWeight v)).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have huM : ENNReal.ofReal (setWeightReal u X) ≤ M := by
          rw [ennreal_ofReal_setWeightReal_of_finite_support
            (finite_support_of_mem_shareReachableSet_unitWeight hu) X]
          exact le_iSup₂_of_le u hu le_rfl
        rw [← ENNReal.ofReal_toReal hM_ne_top] at huM
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp huM
      exact (ENNReal.ofReal_le_ofReal hR_le).trans_eq (ENNReal.ofReal_toReal hM_ne_top)
    · refine iSup₂_le fun u hu ↦ ?_
      rw [← ennreal_ofReal_setWeightReal_of_finite_support
        (finite_support_of_mem_shareReachableSet_unitWeight hu) X]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd_rhs ⟨u, hu, rfl⟩)
  have heq_enn : ENNReal.ofReal (maxWeight G (setIndicatorWeight X) v) = ENNReal.ofReal R := by
    rw [ennreal_ofReal_maxWeight_eq_maxWeightENNReal hne_top,
      maxWeightENNReal_setIndicatorWeight_eq G v X, hofReal_R]
  have htoReal := congr_arg ENNReal.toReal heq_enn
  rwa [ENNReal.toReal_ofReal (maxWeight_nonneg G (setIndicatorWeight X) v),
    ENNReal.toReal_ofReal hR_nonneg] at htoReal

/-- **Sharp Connected Upper Bound (`Finset` Form)**: on any connected (finite or infinite) graph
`G`, for any vertex `v : V` and finite subset `X : Finset V`,
$(\mathds{1}_X)^*(v) \le 1 - \prod_{x \in X} \frac{d_G(v, x)}{d_G(v, x) + 1}$. -/
theorem maxWeight_setIndicatorWeight_finset_le_one_sub {G : SimpleGraph V} (hG : Connected G)
    (v : V) (X : Finset V) :
    maxWeight G (setIndicatorWeight (X : Set V)) v ≤ 1 - distProd G v X := by
  rw [maxWeight_setIndicatorWeight_eq G v (X : Set V)]
  refine csSup_le ((shareReachableSet_nonempty G (unitWeight v)).image _) ?_
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  have hreach : IsShareReachable G (unitWeight v) u := mem_shareReachableSet_iff.mp hu
  have hfeas : IsFeasible G v u := (isFeasible_unitWeight G v).of_isShareReachable hG hreach
  have htot : totalWeightENNReal u = 1 := by
    rw [hreach.totalWeightENNReal_eq, totalWeightENNReal_unitWeight]
  have htot_ne : totalWeightENNReal u ≠ ⊤ := by simp [htot]
  have hbound := (isFeasible_iff_of_totalWeightENNReal_ne_top htot_ne).mp hfeas X
  rw [setWeightReal_coe_finset]; simpa [htot] using hbound

/-- **Connected Upper Bound (`Finset` Form)**: on any connected (finite or infinite) graph `G`, for
any vertex `v : V` and finite subset `X : Finset V`,
$(\mathds{1}_X)^*(v) \le |X| \left(1 - \prod_{x \in X} \frac{d_G(v, x)}{d_G(v, x) + 1}\right)$. -/
theorem maxWeight_setIndicatorWeight_finset_le {G : SimpleGraph V} (hG : Connected G) (v : V)
    (X : Finset V) :
    maxWeight G (setIndicatorWeight (X : Set V)) v ≤ (X.card : ℝ) * (1 - distProd G v X) := by
  refine (maxWeight_setIndicatorWeight_finset_le_one_sub hG v X).trans ?_
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne
    have hnonneg : 0 ≤ 1 - distProd G v X := sub_nonneg.mpr (distProd_le_one G v X)
    nlinarith

/-- **Sharp Connected Upper Bound (`Set.Finite` Form)**: on any connected graph `G`, for any vertex
`v : V` and finite subset `X : Set V` (`hX : X.Finite`),
`maxWeight G (setIndicatorWeight X) v ≤ 1 - distProd G v hX.toFinset`. -/
theorem maxWeight_setIndicatorWeight_le_one_sub_of_finite {G : SimpleGraph V} (hG : Connected G)
    (v : V) {X : Set V} (hX : X.Finite) :
    maxWeight G (setIndicatorWeight X) v ≤ 1 - distProd G v hX.toFinset := by
  simpa only [hX.coe_toFinset] using
    maxWeight_setIndicatorWeight_finset_le_one_sub hG v hX.toFinset

/-- **Connected Upper Bound (`Set.Finite` Form)**: on any connected graph `G`, for any vertex
`v : V` and finite subset `X : Set V` (`hX : X.Finite`),
`maxWeight G (setIndicatorWeight X) v ≤ (X.ncard : ℝ) * (1 - distProd G v hX.toFinset)`. -/
theorem maxWeight_setIndicatorWeight_le_of_finite {G : SimpleGraph V} (hG : Connected G)
    (v : V) {X : Set V} (hX : X.Finite) :
    maxWeight G (setIndicatorWeight X) v ≤ (X.ncard : ℝ) * (1 - distProd G v hX.toFinset) := by
  rw [Set.ncard_eq_toFinset_card X hX]
  simpa only [hX.coe_toFinset] using maxWeight_setIndicatorWeight_finset_le hG v hX.toFinset

/-- When `v ∈ X`, the maximum weight achievable at `v` starting from `setIndicatorWeight X` is `1`
in `[0, ∞]` on any graph `G`. -/
@[simp]
theorem maxWeightENNReal_setIndicatorWeight_of_mem (G : SimpleGraph V) {v : V} {X : Set V}
    (hv : v ∈ X) :
    maxWeightENNReal G (setIndicatorWeight X) v = 1 := by
  apply le_antisymm
  · rw [maxWeightENNReal_le_iff]; intro w' hw'
    obtain ⟨ms, rfl⟩ := (isShareReachable_def G _ _).mp (mem_shareReachableSet_iff.mp hw')
    exact_mod_cast applyMoves_le_of_forall_le ms (setIndicatorWeight_le_one X) v
  · have hmem := le_maxWeightENNReal_of_isShareReachable
      (IsShareReachable.refl (G := G) (setIndicatorWeight X)) v
    rwa [setIndicatorWeight_apply_of_mem hv, ENNReal.coe_one] at hmem

/-- When `v ∈ X`, the maximum weight achievable at `v` starting from `setIndicatorWeight X` is `1`
on any graph `G` (showing that `1 - distProd G v X` holds with equality whenever `v ∈ X`, whereas
`|X| * (1 - distProd G v X) = |X|` is strictly larger for `|X| ≥ 2`). -/
@[simp]
theorem maxWeight_setIndicatorWeight_of_mem (G : SimpleGraph V) {v : V} {X : Set V} (hv : v ∈ X) :
    maxWeight G (setIndicatorWeight X) v = 1 := by
  have hne_top : maxWeightENNReal G (setIndicatorWeight X) v ≠ ⊤ := by
    rw [maxWeightENNReal_setIndicatorWeight_of_mem G hv]; exact ENNReal.one_ne_top
  have henn := ennreal_ofReal_maxWeight_eq_maxWeightENNReal hne_top
  rw [maxWeightENNReal_setIndicatorWeight_of_mem G hv] at henn
  have htoReal := congr_arg ENNReal.toReal henn
  rwa [ENNReal.toReal_ofReal (maxWeight_nonneg G (setIndicatorWeight X) v), ENNReal.toReal_one]
    at htoReal

end IndicatorSubsetDuality

/-! ### 5. Attainment of Linear Functionals on Finite Graphs -/

section AttainmentFinite
variable {V : Type*} [Finite V]

/-- For every finite graph `G`, weight distribution `w : V → ℝ≥0`, and linear functional
`c : V → ℝ`, there exists `w' ∈ shareReachableSet G w` maximizing `weightInnerFinite c` on
`shareReachableSet G w`. -/
theorem exists_isMaxOn_shareReachableSet_weightInnerFinite (G : SimpleGraph V) (w : V → ℝ≥0)
    (c : V → ℝ) :
    ∃ w' ∈ shareReachableSet G w, IsMaxOn (weightInnerFinite c) (shareReachableSet G w) w' :=
  exists_isMaxOn_shareReachableSet_of_continuous G w (continuous_weightInnerFinite c)

/-- **Attainment of Linear Functionals (`[Finite V]` Form)**: on any finite graph `G`, for every
weight distribution `w : V → ℝ≥0` and real vector `c : V → ℝ`, there exists
`w' ∈ shareReachableSet G w` attaining
`weightInnerFinite c w' = sSup ((weightInnerFinite c) '' shareReachableSet G w)`. -/
theorem exists_mem_shareReachableSet_weightInnerFinite_eq_sSup (G : SimpleGraph V) (w : V → ℝ≥0)
    (c : V → ℝ) :
    ∃ w' ∈ shareReachableSet G w, weightInnerFinite c w' =
      sSup ((fun u : V → ℝ≥0 ↦ weightInnerFinite c u) '' shareReachableSet G w) := by
  obtain ⟨w', hw', hsup⟩ :=
    exists_mem_shareReachableSet_eq_sSup_of_continuous G w (continuous_weightInnerFinite c)
  exact ⟨w', hw', hsup.symm⟩

end AttainmentFinite

section AttainmentFintype

variable {V : Type*} [Fintype V]

/-- **Attainment of Linear Functionals (`[Fintype V]` `weightInnerFintype` Form)**. -/
theorem exists_mem_shareReachableSet_weightInnerFintype_eq_sSup (G : SimpleGraph V) (w : V → ℝ≥0)
    (c : V → ℝ) :
    ∃ w' ∈ shareReachableSet G w, weightInnerFintype c w' =
      sSup ((fun u : V → ℝ≥0 ↦ weightInnerFintype c u) '' shareReachableSet G w) := by
  simpa only [weightInnerFinite_eq_weightInnerFintype] using
    exists_mem_shareReachableSet_weightInnerFinite_eq_sSup G w c

/-- **Attainment of Linear Functionals (`[Fintype V]` `dotProduct` Form)**: on any finite graph
`[Fintype V]`, for every `w : V → ℝ≥0` and `c : V → ℝ`, there exists `w' ∈ shareReachableSet G w`
attaining `c ⬝ᵥ (w' ·) = sSup { c ⬝ᵥ (u ·) | u ∈ shareReachableSet G w }`. -/
theorem exists_mem_shareReachableSet_dotProduct_eq_sSup (G : SimpleGraph V) (w : V → ℝ≥0)
    (c : V → ℝ) :
    ∃ w' ∈ shareReachableSet G w, c ⬝ᵥ (fun v ↦ (w' v : ℝ)) =
      sSup ((fun u : V → ℝ≥0 ↦ c ⬝ᵥ fun v ↦ (u v : ℝ)) '' shareReachableSet G w) :=
  exists_mem_shareReachableSet_weightInnerFintype_eq_sSup G w c

end AttainmentFintype

end Papers.arxiv_2405_15353
