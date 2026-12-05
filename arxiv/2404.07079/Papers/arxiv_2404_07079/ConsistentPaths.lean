module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v1), https://arxiv.org/abs/2404.07079v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.RandomCurrent
public import Papers.arxiv_2404_07079.LatticeIsing

/-!
# Random Current Representation and Consistent Paths

Random current weights $W_U(\eta)$, source sets $\partial\eta$, partition functions
$Z_U^A(J_d, J_s)$, spin-to-current identities $Z_U(J_d, J_s) = Z_U^\emptyset(J_d, J_s)$ and
$\langle \sigma_x \sigma_y \rangle_U = Z_U^{\{x\} \triangle \{y\}} / Z_U^\emptyset$, step orderings
and canceled edge sets $\Gamma_{(x, z)}$, and consistent paths $C_{xy}(U)$.

## Main declarations
- `Papers.arxiv_2404_07079.subCurrentWeight`,
  `Papers.arxiv_2404_07079.subCurrentSources`,
  `Papers.arxiv_2404_07079.subCurrentPartition`,
  `Papers.arxiv_2404_07079.subPartition_eq_subCurrentPartition`,
  `Papers.arxiv_2404_07079.subTwoPointCorr_eq_div_subCurrentPartition`.
- `Papers.arxiv_2404_07079.edgePairSet`,
  `Papers.arxiv_2404_07079.pairCurrent`,
  `Papers.arxiv_2404_07079.canceledBy`,
  `Papers.arxiv_2404_07079.pathEdges`,
  `Papers.arxiv_2404_07079.pathCanceled`,
  `Papers.arxiv_2404_07079.IsConsistentPath`,
  `Papers.arxiv_2404_07079.consistentPaths`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v1`):
- Section 3: random-current weight $W(\eta)$, source set $\partial\eta$,
  two-point current expansion, step order $\preceq$, canceled edges $\Gamma_{(x, z)}$, and
  consistent paths $C_{xy}(\Lambda_N)$.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

/-! ### Random current representation on edge subsets $U \subseteq E_N$ -/

section SubCurrents

/-- Current weight $W_U(\eta)$ on edge subset $U \subseteq E_N$ with couplings $(J_d, J_s)$. -/
noncomputable def subCurrentWeight {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (η : Edge d s N → ℕ) : ℝ :=
  currentWeight (restrictCoupling (anisoCoupling J_d J_s) U) η

/-- Definitional unfolding of `subCurrentWeight`. -/
lemma subCurrentWeight_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (η : Edge d s N → ℕ) :
    subCurrentWeight U J_d J_s η =
      currentWeight (restrictCoupling (anisoCoupling J_d J_s) U) η := rfl

/-- Nonnegativity of `subCurrentWeight` for nonnegative couplings. -/
lemma subCurrentWeight_nonneg {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (η : Edge d s N → ℕ) :
    0 ≤ subCurrentWeight U J_d J_s η :=
  currentWeight_nonneg (restrictCoupling_nonneg (anisoCoupling_nonneg hJd hJs) U) η

/-- Any current with nonzero `subCurrentWeight U J_d J_s η` vanishes outside $U$. -/
lemma eq_zero_of_notMem_of_subCurrentWeight_ne_zero {d s N : ℕ} {U : Finset (Edge d s N)}
    {J_d J_s : ℝ} {η : Edge d s N → ℕ} (h : subCurrentWeight U J_d J_s η ≠ 0)
    {e : Edge d s N} (he : e ∉ U) : η e = 0 := by
  by_contra hne
  apply h
  rw [subCurrentWeight_def, currentWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [restrictCoupling_def, he, hne])

/-- Source set $\partial\eta = \{x \in \Lambda_N : \sum_{b \ni x} \eta_b \text{ odd}\}$ of a
current configuration $\eta : E_N \to \mathbb{N}$. -/
noncomputable def subCurrentSources {d s N : ℕ} (η : Edge d s N → ℕ) : Finset (BoxSite d s N) :=
  currentSources Edge.ends η

/-- Definitional unfolding of `subCurrentSources`. -/
lemma subCurrentSources_def {d s N : ℕ} (η : Edge d s N → ℕ) :
    subCurrentSources η = currentSources Edge.ends η := rfl

/-- Additivity of `subCurrentSources` modulo $2$: $\partial(\eta_1 + \eta_2) =
\partial\eta_1 \triangle \partial\eta_2$. -/
lemma subCurrentSources_add {d s N : ℕ} (η₁ η₂ : Edge d s N → ℕ) :
    subCurrentSources (η₁ + η₂) = symmDiff (subCurrentSources η₁) (subCurrentSources η₂) :=
  currentSources_add Edge.ends η₁ η₂

/-- Random-current partition function $Z_U^A(J_d, J_s) = \sum_{\partial\eta = A} W_U(\eta)$ on
edge subset $U \subseteq E_N$ with source set $A \subseteq \Lambda_N$. -/
noncomputable def subCurrentPartition {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (A : Finset (BoxSite d s N)) : ℝ :=
  currentPartition Edge.ends (restrictCoupling (anisoCoupling J_d J_s) U) A

/-- Definitional unfolding of `subCurrentPartition`. -/
lemma subCurrentPartition_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (A : Finset (BoxSite d s N)) :
    subCurrentPartition U J_d J_s A =
      currentPartition Edge.ends (restrictCoupling (anisoCoupling J_d J_s) U) A := rfl

/-- Positivity of the sourceless partition function $Z_U^\emptyset(J_d, J_s) > 0$ for $J_d, J_s
\ge 0$. -/
lemma subCurrentPartition_empty_pos {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) : 0 < subCurrentPartition U J_d J_s ∅ :=
  currentPartition_empty_pos Edge.ends (restrictCoupling_nonneg (anisoCoupling_nonneg hJd hJs) U)

private lemma subBoltzmann_eq_multigraphBoltzmann {d s N : ℕ} (U : Finset (Edge d s N))
    (J_d J_s : ℝ) (σ : BoxSite d s N → Bool) :
    isingBoltzmannWeight 1 (subCouplingMatrix U J_d J_s) 0 σ =
      multigraphBoltzmannWeight Edge.ends (restrictCoupling (anisoCoupling J_d J_s) U) σ := by
  rw [isingBoltzmannWeight_def, multigraphBoltzmannWeight_def, ← subHamiltonian_def,
    subHamiltonian_eq_neg_sum]
  congr 1
  simp only [neg_one_mul, neg_neg, restrictCoupling_def]
  rw [← Finset.sum_subset (Finset.subset_univ U) fun e _ he ↦ by simp [he]]
  exact Finset.sum_congr rfl fun e he ↦ by simp only [he, ↓reduceIte]; rfl

/-- Spin-to-current identity for the partition function:
$Z_U(J_d, J_s) = Z_U^\emptyset(J_d, J_s)$. -/
theorem subPartition_eq_subCurrentPartition {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    subPartition U J_d J_s = subCurrentPartition U J_d J_s ∅ := by
  have h := sum_isingSpinProd_mul_multigraphBoltzmannWeight Edge.ends
    (restrictCoupling (anisoCoupling J_d J_s) U) (∅ : Finset (BoxSite d s N))
  simp only [isingSpinProd_def, Finset.prod_empty, one_mul] at h
  rw [subPartition_def, isingPartition_def, subCurrentPartition_def,
    Finset.sum_congr rfl fun σ _ ↦ subBoltzmann_eq_multigraphBoltzmann U J_d J_s σ,
    h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Random-current ratio representation of the two-point correlation function:
$\langle \sigma_x \sigma_y \rangle_U = \frac{Z_U^{\{x\} \triangle \{y\}}(J_d, J_s)}
{Z_U^\emptyset(J_d, J_s)}$. -/
theorem subTwoPointCorr_eq_div_subCurrentPartition {d s N : ℕ} (U : Finset (Edge d s N))
    (J_d J_s : ℝ) (x y : BoxSite d s N) :
    subTwoPointCorr U J_d J_s x y =
      subCurrentPartition U J_d J_s (symmDiff {x} {y}) / subCurrentPartition U J_d J_s ∅ := by
  rw [subTwoPointCorr_eq_isingSpinProd_symmDiff, subCurrentPartition_def, subCurrentPartition_def,
    ← multigraphIsingExpect_isingSpinProd_eq_div]
  simp only [isingExpect_eq_sum, isingPartition_def, multigraphIsingExpect_def]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [subBoltzmann_eq_multigraphBoltzmann, mul_comm]
  · exact Finset.sum_congr rfl fun σ _ ↦ subBoltzmann_eq_multigraphBoltzmann U J_d J_s σ

end SubCurrents

/-! ### Undirected edge pairs, step ordering, canceled edges, and consistent paths -/

section ConsistentPaths

/-- Undirected vertex-pair image `{e.ends | e ∈ U}` of an edge subset $U \subseteq E_N$. -/
noncomputable def edgePairSet {d s N : ℕ} (U : Finset (Edge d s N)) :
    Finset (Sym2 (BoxSite d s N)) :=
  U.image Edge.ends

/-- Definitional unfolding of `edgePairSet`. -/
lemma edgePairSet_def {d s N : ℕ} (U : Finset (Edge d s N)) :
    edgePairSet U = U.image Edge.ends := rfl

/-- Membership in `edgePairSet U`. -/
@[simp, grind =] lemma mem_edgePairSet {d s N : ℕ} {U : Finset (Edge d s N)}
    {b : Sym2 (BoxSite d s N)} : b ∈ edgePairSet U ↔ ∃ e ∈ U, e.ends = b :=
  Finset.mem_image

/-- Current value $\eta_b$ associated to an unordered vertex pair $b$ restricted to $U$:
equals $\eta(e)$ when $b = e.\mathrm{ends}$ with $e \in U$, and $0$ otherwise. -/
noncomputable def pairCurrent {d s N : ℕ} (U : Finset (Edge d s N)) (η : Edge d s N → ℕ)
    (b : Sym2 (BoxSite d s N)) : ℕ :=
  ∑ e ∈ U with e.ends = b, η e

/-- Definitional unfolding of `pairCurrent`. -/
lemma pairCurrent_def {d s N : ℕ} (U : Finset (Edge d s N)) (η : Edge d s N → ℕ)
    (b : Sym2 (BoxSite d s N)) :
    pairCurrent U η b = ∑ e ∈ U with e.ends = b, η e := rfl

/-- On an edge $e \in U$, `pairCurrent U η e.ends = η e`. -/
@[simp, grind =] lemma pairCurrent_edgeEnds {d s N : ℕ} {U : Finset (Edge d s N)}
    {e : Edge d s N} (he : e ∈ U) (η : Edge d s N → ℕ) :
    pairCurrent U η e.ends = η e := by
  rw [pairCurrent_def]
  have hfilt : (U.filter fun e' ↦ e'.ends = e.ends) = {e} := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ edgeEnds_injective h.2, fun h ↦ by subst h; exact ⟨he, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- Outside `edgePairSet U`, `pairCurrent U η b = 0`. -/
lemma pairCurrent_eq_zero_of_notMem {d s N : ℕ} {U : Finset (Edge d s N)}
    {b : Sym2 (BoxSite d s N)} (hb : b ∉ edgePairSet U) (η : Edge d s N → ℕ) :
    pairCurrent U η b = 0 := by
  rw [pairCurrent_def, Finset.sum_eq_zero]
  intro e he
  rw [Finset.mem_filter] at he
  exact (hb (mem_edgePairSet.mpr ⟨e, he.1, he.2⟩)).elim

/-- Per-vertex linear index on `BoxSite d s N` inducing a strict linear order on steps emerging
from `v`, placing vertical neighbors (`z.val.1 = v.val.1`) strictly before planar neighbors
(`z.val.1 ≠ v.val.1`). -/
noncomputable def stepOrder {d s N : ℕ} (v : BoxSite d s N) :
    BoxSite d s N ≃ Fin (Fintype.card (BoxSite d s N)) := by
  classical
  let P : BoxSite d s N → Prop := fun z ↦ z.val.1 = v.val.1
  have hcard : Fintype.card {z // P z} + Fintype.card {z // ¬ P z} =
      Fintype.card (BoxSite d s N) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl P)
  exact (Equiv.sumCompl P).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin {z // P z}) (Fintype.equivFin {z // ¬ P z})).trans
      (finSumFinEquiv.trans (finCongr hcard)))

/-- At any vertex `v`, every vertical neighbor `z_vert` (`z_vert.val.1 = v.val.1`) precedes every
planar neighbor `z_plan` (`z_plan.val.1 ≠ v.val.1`) under `stepOrder v`. -/
lemma stepOrder_lt_of_vertical_of_planar {d s N : ℕ} {v z_vert z_plan : BoxSite d s N}
    (hvert : z_vert.val.1 = v.val.1) (hplan : z_plan.val.1 ≠ v.val.1) :
    stepOrder v z_vert < stepOrder v z_plan := by
  classical
  let P : BoxSite d s N → Prop := fun z ↦ z.val.1 = v.val.1
  have hcard : Fintype.card {z // P z} + Fintype.card {z // ¬ P z} =
      Fintype.card (BoxSite d s N) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl P)
  have h1 : (Equiv.sumCompl P).symm z_vert = Sum.inl ⟨z_vert, hvert⟩ :=
    @Equiv.sumCompl_symm_apply_of_pos _ P _ _ hvert
  have h2 : (Equiv.sumCompl P).symm z_plan = Sum.inr ⟨z_plan, hplan⟩ :=
    @Equiv.sumCompl_symm_apply_of_neg _ P _ _ hplan
  change ((finCongr hcard)
      (finSumFinEquiv ((Equiv.sumCongr (Fintype.equivFin {z // P z})
        (Fintype.equivFin {z // ¬ P z})) ((Equiv.sumCompl P).symm z_vert)))).val <
    ((finCongr hcard)
      (finSumFinEquiv ((Equiv.sumCongr (Fintype.equivFin {z // P z})
        (Fintype.equivFin {z // ¬ P z})) ((Equiv.sumCompl P).symm z_plan)))).val
  rw [h1, h2]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)

/-- Set $\Gamma_{(v, w)}$ of edges incident to $v$ canceled by the step $(v, w)$:
edges $\{v, z\}$ with $\mathrm{stepOrder}(v, z) \le \mathrm{stepOrder}(v, w)$. -/
noncomputable def canceledBy {d s N : ℕ} (v w : BoxSite d s N) : Finset (Sym2 (BoxSite d s N)) :=
  Finset.univ.filter fun b ↦ ∃ z : BoxSite d s N, b = s(v, z) ∧ stepOrder v z ≤ stepOrder v w

/-- Definitional unfolding of `canceledBy`. -/
lemma canceledBy_def {d s N : ℕ} (v w : BoxSite d s N) :
    canceledBy v w =
      Finset.univ.filter fun b ↦
        ∃ z : BoxSite d s N, b = s(v, z) ∧ stepOrder v z ≤ stepOrder v w := rfl

/-- Membership characterization for `canceledBy`. -/
@[simp, grind =] lemma mem_canceledBy {d s N : ℕ} {v w : BoxSite d s N}
    {b : Sym2 (BoxSite d s N)} :
    b ∈ canceledBy v w ↔ ∃ z : BoxSite d s N, b = s(v, z) ∧ stepOrder v z ≤ stepOrder v w := by
  simp [canceledBy_def]

/-- Every step $(v, w)$ cancels its own edge $\{v, w\} \in \Gamma_{(v, w)}$. -/
lemma self_mem_canceledBy {d s N : ℕ} (v w : BoxSite d s N) : s(v, w) ∈ canceledBy v w :=
  mem_canceledBy.mpr ⟨w, rfl, le_rfl⟩

/-- If $s(v, z) \in \Gamma_{(v, w)}$ and $s(v, z) \ne s(v, w)$, then $\mathrm{stepOrder}(v, z) <
\mathrm{stepOrder}(v, w)$ strictly. -/
lemma stepOrder_lt_of_mem_canceledBy_ne {d s N : ℕ} {v w z : BoxSite d s N}
    (hmem : s(v, z) ∈ canceledBy v w) (hne : s(v, z) ≠ s(v, w)) :
    stepOrder v z < stepOrder v w := by
  obtain ⟨z', hz', hle⟩ := mem_canceledBy.mp hmem
  rcases Sym2.eq_iff.mp hz' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  · exact lt_of_le_of_ne hle fun heq ↦
      hne (congrArg (fun u ↦ s(v, u)) ((stepOrder v).injective heq))
  · exact lt_of_le_of_ne hle fun heq ↦
      hne (congrArg (fun u ↦ s(z, u)) ((stepOrder z).injective heq))

/-- Sequence of undirected edges `[s(x_0, x_1), ..., s(x_{n-1}, x_n)]` traversed by a vertex path
`p = [x_0, ..., x_n]`. -/
def pathEdges {d s N : ℕ} (p : List (BoxSite d s N)) : List (Sym2 (BoxSite d s N)) :=
  p.zipWith (fun a b ↦ s(a, b)) p.tail

/-- Definitional unfolding of `pathEdges`. -/
lemma pathEdges_def {d s N : ℕ} (p : List (BoxSite d s N)) :
    pathEdges p = p.zipWith (fun a b ↦ s(a, b)) p.tail := rfl

/-- Set $p^* = \bigcup_{i=1}^n \Gamma_{(x_{i-1}, x_i)}$ of all edges canceled by a path `p`. -/
noncomputable def pathCanceled {d s N : ℕ} (p : List (BoxSite d s N)) :
    Finset (Sym2 (BoxSite d s N)) :=
  (p.zipWith canceledBy p.tail).foldr (· ∪ ·) ∅

/-- Definitional unfolding of `pathCanceled`. -/
lemma pathCanceled_def {d s N : ℕ} (p : List (BoxSite d s N)) :
    pathCanceled p = (p.zipWith canceledBy p.tail).foldr (· ∪ ·) ∅ := rfl

private lemma mem_foldr_union {α : Type*} [DecidableEq α] (L : List (Finset α)) (a : α) :
    a ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, a ∈ S := by
  induction L with
  | nil => simp
  | cons S tl ih => simp [ih]

/-- Membership characterization for `pathCanceled p`: $b \in p^*$ iff
$b \in \Gamma_{(p[i], p[i+1])}$ for some step $i + 1 < \mathrm{length}(p)$. -/
lemma mem_pathCanceled_iff {d s N : ℕ} (p : List (BoxSite d s N)) (b : Sym2 (BoxSite d s N)) :
    b ∈ pathCanceled p ↔
      ∃ (i : ℕ) (hi : i + 1 < p.length), b ∈ canceledBy p[i] p[i + 1] := by
  rw [pathCanceled_def, mem_foldr_union]
  cases p with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, List.mem_iff_getElem, List.length_zipWith, List.length_cons,
      Nat.min_eq_right (Nat.le_succ _), List.getElem_zipWith, List.getElem_cons_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨i, hi, rfl⟩, hb⟩
      exact ⟨i, Nat.succ_lt_succ hi, hb⟩
    · rintro ⟨i, hi, hb⟩
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      exact ⟨canceledBy ((x :: xs)[i]'(by simp; omega)) xs[i], ⟨i, hi', rfl⟩, hb⟩

/-- Membership characterization for `pathEdges p`. -/
lemma mem_pathEdges_iff {d s N : ℕ} (p : List (BoxSite d s N)) (b : Sym2 (BoxSite d s N)) :
    b ∈ pathEdges p ↔
      ∃ (i : ℕ) (hi : i + 1 < p.length), b = s(p[i], p[i + 1]) := by
  rw [pathEdges_def]
  cases p with
  | nil => simp
  | cons x xs =>
    simp only [List.tail_cons, List.mem_iff_getElem, List.length_zipWith, List.length_cons,
      Nat.min_eq_right (Nat.le_succ _), List.getElem_zipWith, List.getElem_cons_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩

/-- Every edge of `p` belongs to `pathCanceled p`. -/
lemma mem_pathCanceled_of_mem_pathEdges {d s N : ℕ} {p : List (BoxSite d s N)}
    {b : Sym2 (BoxSite d s N)} (hb : b ∈ pathEdges p) : b ∈ pathCanceled p := by
  obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff p b).mp hb
  exact (mem_pathCanceled_iff p _).mpr ⟨i, hi, self_mem_canceledBy p[i] p[i + 1]⟩

/-- A vertex list `p` is a *consistent path* from $x$ to $y$ in edge subset $U \subseteq E_N$ if:
1. `p` starts at $x$ and ends at $y$,
2. `p` hits $y$ only at its terminal vertex (`∀ i, i + 1 < p.length → p[i] ≠ y`),
3. Every step `(p[k], p[k+1])` uses an edge in $U$ not canceled by any earlier step
   `p.take (k + 1)`. -/
noncomputable def IsConsistentPath {d s N : ℕ} (U : Finset (Edge d s N))
    (x y : BoxSite d s N) (p : List (BoxSite d s N)) : Prop :=
  p.head? = some x ∧
  p.getLast? = some y ∧
  (∀ (i : ℕ) (hi : i + 1 < p.length), p[i] ≠ y) ∧
  ∀ (k : ℕ) (hk : k + 1 < p.length),
    s(p[k], p[k + 1]) ∈ edgePairSet U ∧
    s(p[k], p[k + 1]) ∉ pathCanceled (p.take (k + 1))

/-- Definitional unfolding of `IsConsistentPath`. -/
lemma isConsistentPath_def {d s N : ℕ} (U : Finset (Edge d s N))
    (x y : BoxSite d s N) (p : List (BoxSite d s N)) :
    IsConsistentPath U x y p ↔
      p.head? = some x ∧
      p.getLast? = some y ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length), p[i] ≠ y) ∧
      ∀ (k : ℕ) (hk : k + 1 < p.length),
        s(p[k], p[k + 1]) ∈ edgePairSet U ∧
        s(p[k], p[k + 1]) ∉ pathCanceled (p.take (k + 1)) := Iff.rfl

/-- The trivial single-vertex path `[x]` is consistent from $x$ to $x$ in any $U$. -/
lemma isConsistentPath_singleton {d s N : ℕ} (U : Finset (Edge d s N)) (x : BoxSite d s N) :
    IsConsistentPath U x x [x] := by
  simp [isConsistentPath_def]

/-- Any consistent path from $x$ to $x$ must be the trivial path `[x]`. -/
lemma eq_singleton_of_isConsistentPath_self {d s N : ℕ} {U : Finset (Edge d s N)}
    {x : BoxSite d s N} {p : List (BoxSite d s N)} (hp : IsConsistentPath U x x p) :
    p = [x] := by
  obtain ⟨hh, _, hnoty, _⟩ := hp
  cases p with
  | nil => simp at hh
  | cons a tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases tl with
    | nil => rfl
    | cons b tl' => exact (hnoty 0 (by simp) rfl).elim

/-- Every consistent path is edge-self-avoiding (`(pathEdges p).Nodup`). -/
lemma nodup_pathEdges_of_isConsistentPath {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {p : List (BoxSite d s N)} (hp : IsConsistentPath U x y p) :
    (pathEdges p).Nodup := by
  obtain ⟨_, _, _, hstep⟩ := hp
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨k, hk⟩ heq
  simp only at heq
  have hlen : (pathEdges p).length = p.length - 1 := by cases p <;> simp [pathEdges_def]
  have hi' : i + 1 < p.length := by omega
  have hk' : k + 1 < p.length := by omega
  have hget : ∀ (m : ℕ) (hm : m + 1 < p.length) (hm' : m < (pathEdges p).length),
      (pathEdges p)[m]'hm' = s(p[m], p[m + 1]) := by
    intro m hm _; cases p with
    | nil => simp at hm
    | cons a tl => simp [pathEdges_def]
  rw [hget i hi' hi, hget k hk' hk] at heq
  suffices h : ∀ a b : ℕ, ∀ (ha : a + 1 < p.length) (hb : b + 1 < p.length),
      a < b → s(p[a], p[a + 1]) ≠ s(p[b], p[b + 1]) by
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact (h i k hi' hk' hlt heq).elim
    · rfl
    · exact (h k i hk' hi' hgt heq.symm).elim
  intro a b _ hb hab heq'
  apply (hstep b hb).2
  rw [mem_pathCanceled_iff]
  refine ⟨a, by simp [List.length_take]; omega, ?_⟩
  simp only [List.getElem_take]
  rw [← heq']
  exact self_mem_canceledBy p[a] p[a + 1]

/-- Every consistent path in $U$ has at most $|U| + 1$ vertices. -/
lemma length_le_of_isConsistentPath {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {p : List (BoxSite d s N)} (hp : IsConsistentPath U x y p) :
    p.length ≤ U.card + 1 := by
  have hnodup := nodup_pathEdges_of_isConsistentPath hp
  have hsub : (pathEdges p).toFinset ⊆ edgePairSet U := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff p b).mp (List.mem_toFinset.mp hb)
    exact (hp.2.2.2 i hi).1
  have hcard : (pathEdges p).length ≤ U.card := by
    calc (pathEdges p).length = (pathEdges p).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (edgePairSet U).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
  have hlen : (pathEdges p).length = p.length - 1 := by cases p <;> simp [pathEdges_def]
  omega

/-- Finite set $C_{xy}(U)$ of all consistent paths from $x$ to $y$ in edge subset
$U \subseteq E_N$. -/
noncomputable def consistentPaths {d s N : ℕ} (U : Finset (Edge d s N))
    (x y : BoxSite d s N) : Finset (List (BoxSite d s N)) := by
  classical
  exact ((Finset.range (U.card + 2)).biUnion fun len ↦
      (Fintype.piFinset fun _ : Fin len ↦
        (Finset.univ : Finset (BoxSite d s N))).image List.ofFn).filter
    (IsConsistentPath U x y)

/-- Membership characterization for `consistentPaths U x y`. -/
@[simp, grind =] lemma mem_consistentPaths {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {p : List (BoxSite d s N)} :
    p ∈ consistentPaths U x y ↔ IsConsistentPath U x y p := by
  classical
  simp only [consistentPaths, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and]
  refine ⟨And.right, fun hp ↦ ⟨⟨p.length, Nat.lt_succ_of_le (length_le_of_isConsistentPath hp),
    fun i ↦ p[i], List.ofFn_getElem⟩, hp⟩⟩

/-- When $x = y$, `consistentPaths U x x = {[x]}`. -/
lemma consistentPaths_self {d s N : ℕ} (U : Finset (Edge d s N)) (x : BoxSite d s N) :
    consistentPaths U x x = {[x]} := by
  ext p
  rw [mem_consistentPaths, Finset.mem_singleton]
  exact ⟨eq_singleton_of_isConsistentPath_self, fun h ↦ h ▸ isConsistentPath_singleton U x⟩

end ConsistentPaths

end Papers.arxiv_2404_07079
