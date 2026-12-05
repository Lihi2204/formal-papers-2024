module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.Constructible

/-!
# Motivating Example (`MO₂ × 2` and `MO₂`) and Closed-Form Two-Step MLE

Formalization of Section 2, Section 3 (Fig. 1 `\label{f:MO2x2}`, Eqs. `(3)`–`(5)`), Section 6
(`\label{s:motivating_cont}`, Fig. 2 `\label{f:MO2}`), and Sections 7 & 9 (lines 605–607, 635) of
`arXiv:2401.11253v1`: `MotivatingOutcome` (`outcomeA`–`outcomeE`),
`motivatingHypergraph` (`MO₂ × 2`) and `mo2Hypergraph` (`MO₂`) with horizontal-sum/product
decompositions, Greechie OML and constructibility proofs, orthomodular poset event/state laws on
`Bool × ModularM (Fin 2 ⊕ Fin 2)`, and closed-form MLEs (`n outcomeE > 0`, `n outcomeE = 0`,
bundled uniqueness, and constant frequency-to-probability ratios).
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

/-- Five outcomes in Section 2 (`\label{s:motivating}`, lines 147–154): `a, b, c, d, e`. -/
structure MotivatingOutcome where
  /-- Canonical `Fin 5` index (`0..4` for `a..e`). -/
  toFin : Fin 5
  deriving DecidableEq

/-- Extensionality for `MotivatingOutcome`. -/
@[ext] theorem MotivatingOutcome.ext {x y : MotivatingOutcome} (h : x.toFin = y.toFin) : x = y := by
  cases x; cases y; exact congrArg MotivatingOutcome.mk h

/-- Canonical equivalence between `MotivatingOutcome` and `Fin 5`. -/
def motivatingOutcomeEquivFin5 : MotivatingOutcome ≃ Fin 5 :=
  ⟨MotivatingOutcome.toFin, MotivatingOutcome.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
/-- Forward evaluation of `motivatingOutcomeEquivFin5`. -/ @[simp, grind =]
theorem motivatingOutcomeEquivFin5_apply (x : MotivatingOutcome) :
    motivatingOutcomeEquivFin5 x = x.toFin := by rfl
/-- Inverse evaluation of `motivatingOutcomeEquivFin5`. -/ @[simp, grind =]
theorem motivatingOutcomeEquivFin5_symm_apply (i : Fin 5) :
    motivatingOutcomeEquivFin5.symm i = ⟨i⟩ := by rfl
/-- Canonical `Fintype` instance on `MotivatingOutcome`. -/
instance instFintypeMotivatingOutcome : Fintype MotivatingOutcome :=
  Fintype.ofEquiv (Fin 5) motivatingOutcomeEquivFin5.symm

/-- Outcome `a`: A won. -/ def outcomeA : MotivatingOutcome := ⟨0⟩
/-- Outcome `b`: B won. -/ def outcomeB : MotivatingOutcome := ⟨1⟩
/-- Outcome `c`: A lost. -/ def outcomeC : MotivatingOutcome := ⟨2⟩
/-- Outcome `d`: B lost. -/ def outcomeD : MotivatingOutcome := ⟨3⟩
/-- Outcome `e`: cancelled. -/ def outcomeE : MotivatingOutcome := ⟨4⟩
/-- Index of `a`. -/ @[simp, grind =] theorem toFin_outcomeA : outcomeA.toFin = 0 := by rfl
/-- Index of `b`. -/ @[simp, grind =] theorem toFin_outcomeB : outcomeB.toFin = 1 := by rfl
/-- Index of `c`. -/ @[simp, grind =] theorem toFin_outcomeC : outcomeC.toFin = 2 := by rfl
/-- Index of `d`. -/ @[simp, grind =] theorem toFin_outcomeD : outcomeD.toFin = 3 := by rfl
/-- Index of `e`. -/ @[simp, grind =] theorem toFin_outcomeE : outcomeE.toFin = 4 := by rfl

/-- Exhaustive case split on `MotivatingOutcome`. -/
theorem motivatingOutcome_eq_or (x : MotivatingOutcome) :
    x = outcomeA ∨ x = outcomeB ∨ x = outcomeC ∨ x = outcomeD ∨ x = outcomeE := by
  rcases x with ⟨i⟩; fin_cases i <;> simp [MotivatingOutcome.ext_iff]

private lemma ne_of_toFin_ne {x y : MotivatingOutcome} (h : x.toFin ≠ y.toFin) : x ≠ y :=
  fun hxy ↦ h (congrArg MotivatingOutcome.toFin hxy)
/-- `a ≠ b`. -/ theorem outcomeA_ne_outcomeB : outcomeA ≠ outcomeB := ne_of_toFin_ne (by decide)
/-- `a ≠ c`. -/ theorem outcomeA_ne_outcomeC : outcomeA ≠ outcomeC := ne_of_toFin_ne (by decide)
/-- `a ≠ d`. -/ theorem outcomeA_ne_outcomeD : outcomeA ≠ outcomeD := ne_of_toFin_ne (by decide)
/-- `a ≠ e`. -/ theorem outcomeA_ne_outcomeE : outcomeA ≠ outcomeE := ne_of_toFin_ne (by decide)
/-- `b ≠ c`. -/ theorem outcomeB_ne_outcomeC : outcomeB ≠ outcomeC := ne_of_toFin_ne (by decide)
/-- `b ≠ d`. -/ theorem outcomeB_ne_outcomeD : outcomeB ≠ outcomeD := ne_of_toFin_ne (by decide)
/-- `b ≠ e`. -/ theorem outcomeB_ne_outcomeE : outcomeB ≠ outcomeE := ne_of_toFin_ne (by decide)
/-- `c ≠ d`. -/ theorem outcomeC_ne_outcomeD : outcomeC ≠ outcomeD := ne_of_toFin_ne (by decide)
/-- `c ≠ e`. -/ theorem outcomeC_ne_outcomeE : outcomeC ≠ outcomeE := ne_of_toFin_ne (by decide)
/-- `d ≠ e`. -/ theorem outcomeD_ne_outcomeE : outcomeD ≠ outcomeE := ne_of_toFin_ne (by decide)

/-- `Finset.univ` on `MotivatingOutcome` equals `{a, b, c, d, e}`. -/
theorem univ_motivatingOutcome : (Finset.univ : Finset MotivatingOutcome) =
    {outcomeA, outcomeB, outcomeC, outcomeD, outcomeE} := by ext x; simp [motivatingOutcome_eq_or x]

/-- Operation `A = {a, c, e}` (Section 2 & Fig. 1). -/
def motivatingBlockA : Set MotivatingOutcome := {outcomeA, outcomeC, outcomeE}
/-- Operation `B = {b, d, e}` (Section 2 & Fig. 1). -/
def motivatingBlockB : Set MotivatingOutcome := {outcomeB, outcomeD, outcomeE}
/-- Unfolding `motivatingBlockA`. -/
lemma motivatingBlockA_def : motivatingBlockA = {outcomeA, outcomeC, outcomeE} := by rfl
/-- Unfolding `motivatingBlockB`. -/
lemma motivatingBlockB_def : motivatingBlockB = {outcomeB, outcomeD, outcomeE} := by rfl
/-- The motivating hypergraph `({a, b, c, d, e}, {{a, c, e}, {b, d, e}})` (Section 3, Fig. 1). -/
def motivatingHypergraph : Hypergraph MotivatingOutcome :=
  ⟨Set.univ, {motivatingBlockA, motivatingBlockB}, fun _ _ ↦ Set.subset_univ _⟩
/-- Unfolding `motivatingHypergraph`. -/ lemma motivatingHypergraph_def :
    V(motivatingHypergraph) = Set.univ ∧
      E(motivatingHypergraph) = {motivatingBlockA, motivatingBlockB} := ⟨rfl, rfl⟩
/-- Vertex set of `motivatingHypergraph`. -/ @[simp, grind =]
theorem motivatingHypergraph_vertexSet : V(motivatingHypergraph) = Set.univ := by rfl
/-- Edge set of `motivatingHypergraph`. -/ @[simp, grind =] theorem motivatingHypergraph_edgeSet :
    E(motivatingHypergraph) = {motivatingBlockA, motivatingBlockB} := by rfl

/-- Reduced operation `C₁ = {a, c}` (Section 6, Fig. 2 `\label{f:MO2}`). -/
def mo2BlockC1 : Set MotivatingOutcome := {outcomeA, outcomeC}
/-- Reduced operation `C₂ = {b, d}` (Section 6, Fig. 2 `\label{f:MO2}`). -/
def mo2BlockC2 : Set MotivatingOutcome := {outcomeB, outcomeD}
/-- Non-cancelled subset `C = {a, b, c, d}` (Section 6, line 434). -/
def mo2SetC : Set MotivatingOutcome := {outcomeA, outcomeB, outcomeC, outcomeD}
/-- Unfolding `mo2BlockC1`. -/ lemma mo2BlockC1_def : mo2BlockC1 = {outcomeA, outcomeC} := by rfl
/-- Unfolding `mo2BlockC2`. -/ lemma mo2BlockC2_def : mo2BlockC2 = {outcomeB, outcomeD} := by rfl
/-- Unfolding `mo2SetC`. -/
lemma mo2SetC_def : mo2SetC = {outcomeA, outcomeB, outcomeC, outcomeD} := by rfl
/-- The reduced `MO₂` hypergraph `(C, {C₁, C₂})` (Section 6, Fig. 2 `\label{f:MO2}`). -/
def mo2Hypergraph : Hypergraph MotivatingOutcome :=
  ⟨mo2SetC, {mo2BlockC1, mo2BlockC2}, by
    rintro B (rfl | rfl) x (rfl | rfl) <;> simp [mo2SetC_def]⟩
/-- Unfolding `mo2Hypergraph`. -/ lemma mo2Hypergraph_def :
    V(mo2Hypergraph) = mo2SetC ∧ E(mo2Hypergraph) = {mo2BlockC1, mo2BlockC2} := ⟨rfl, rfl⟩
/-- Vertex set of `mo2Hypergraph`. -/
@[simp, grind =] theorem mo2Hypergraph_vertexSet : V(mo2Hypergraph) = mo2SetC := by rfl
/-- Edge set of `mo2Hypergraph`. -/ @[simp, grind =] theorem mo2Hypergraph_edgeSet :
    E(mo2Hypergraph) = {mo2BlockC1, mo2BlockC2} := by rfl

private lemma mem_mo2SetC_iff {x : MotivatingOutcome} :
    x ∈ mo2SetC ↔ x = outcomeA ∨ x = outcomeB ∨ x = outcomeC ∨ x = outcomeD := by simp [mo2SetC_def]
private lemma outcomeE_notMem_mo2SetC : outcomeE ∉ mo2SetC := by
  simp [mo2SetC_def, MotivatingOutcome.ext_iff]
private lemma mem_mo2SetC_iff_ne_outcomeE {x : MotivatingOutcome} : x ∈ mo2SetC ↔ x ≠ outcomeE := by
  rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;>
    simp [mo2SetC_def, MotivatingOutcome.ext_iff]
private lemma disjoint_mo2BlockC1_mo2BlockC2 : Disjoint mo2BlockC1 mo2BlockC2 := by
  rw [Set.disjoint_left]; rintro x (rfl | rfl) hy <;>
    simp [mo2BlockC2_def, MotivatingOutcome.ext_iff] at hy
private lemma disjoint_singleton_outcomeE_mo2SetC : Disjoint {outcomeE} mo2SetC :=
  Set.disjoint_singleton_left.mpr outcomeE_notMem_mo2SetC

/-- `mo2Hypergraph` is the horizontal sum of `(C₁, {C₁})` and `(C₂, {C₂})` (Sections 6 & 7). -/
theorem mo2Hypergraph_eq_horizontalSum : mo2Hypergraph = horizontalSum Finset.univ
    ![classicalHypergraph mo2BlockC1, classicalHypergraph mo2BlockC2] := by
  ext x
  · simp only [mo2Hypergraph_vertexSet, horizontalSum_vertexSet, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      classicalHypergraph_vertexSet, mem_mo2SetC_iff, mo2BlockC1_def, mo2BlockC2_def,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [mo2Hypergraph_edgeSet, horizontalSum_edgeSet, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      classicalHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
/-- `motivatingHypergraph` is the direct product of `singleOutcome e` and `mo2Hypergraph`
(Section 7, lines 605–607). -/
theorem motivatingHypergraph_eq_directProd : motivatingHypergraph =
    directProd Finset.univ ![singleOutcome outcomeE, mo2Hypergraph] := by
  ext x
  · simp only [motivatingHypergraph_vertexSet, directProd_vertexSet, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, singleOutcome_vertexSet, mo2Hypergraph_vertexSet, Set.mem_univ,
      Set.mem_singleton_iff, mem_mo2SetC_iff_ne_outcomeE, true_iff]; exact eq_or_ne x outcomeE
  · simp only [motivatingHypergraph_edgeSet, mem_directProd_edgeSet_iff, Finset.mem_univ,
      Set.iUnion_true, true_imp_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, singleOutcome_edgeSet, mo2Hypergraph_edgeSet, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl <;> [refine ⟨![{outcomeE}, mo2BlockC1], ⟨rfl, Or.inl rfl⟩, ?_⟩;
        refine ⟨![{outcomeE}, mo2BlockC2], ⟨rfl, Or.inr rfl⟩, ?_⟩] <;> ext y <;>
        rcases motivatingOutcome_eq_or y with rfl | rfl | rfl | rfl | rfl <;>
        simp [motivatingBlockA_def, motivatingBlockB_def, mo2BlockC1_def, mo2BlockC2_def,
          MotivatingOutcome.ext_iff]
    · rcases h with ⟨C, ⟨hC0, hC1 | hC1⟩, rfl⟩ <;> [left; right] <;> ext y <;>
        rcases motivatingOutcome_eq_or y with rfl | rfl | rfl | rfl | rfl <;>
        simp [hC0, hC1, motivatingBlockA_def, motivatingBlockB_def, mo2BlockC1_def, mo2BlockC2_def,
          MotivatingOutcome.ext_iff]

private lemma isLinearGreechieOML_of_pair_edges {α : Type*} {H : Hypergraph α} {B₁ B₂ : Set α}
    (hOut : IsOutcomeHypergraph H) (hE : E(H) = {B₁, B₂}) (hinter : (B₁ ∩ B₂).Subsingleton)
    (hs1 : (B₁ \ B₂).ncard = 2) (hs2 : (B₂ \ B₁).ncard = 2) : IsLinearGreechieOML H := by
  have hlin : H.IsLinear := by
    rw [Hypergraph.isLinear_def]; intro A hA B hB hne x hx y hy; rw [hE] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    exacts [(hne rfl).elim, hinter hx hy, hinter hx.symm hy.symm, (hne rfl).elim]
  have hg1 : HasBlockDiffTwo H := by
    rw [hasBlockDiffTwo_iff]; intro A hA B hB hne; rw [hE] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    exacts [(hne rfl).elim, hs1.ge, hs2.ge, (hne rfl).elim]
  have hacyc : H.IsAcyclic := by
    rw [Hypergraph.isAcyclic_def]; intro u w hw
    have h3 : 3 ≤ w.edges.length := by
      rw [w.length_edges]
      exact_mod_cast Hypergraph.le_egirth.mp (Hypergraph.three_le_egirth_iff_isLinear.mpr hlin) u
        w hw
    rcases he : w.edges with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _⟩⟩⟩ <;>
      try (simp only [he, List.length_cons, List.length_nil] at h3; omega)
    have hnd := hw.2.2; rw [he] at hnd; simp only [List.nodup_cons, List.mem_cons] at hnd
    have he₁ : e₁ ∈ E(H) := w.mem_edgeSet_of_mem_edges (by simp [he])
    have he₂ : e₂ ∈ E(H) := w.mem_edgeSet_of_mem_edges (by simp [he])
    have he₃ : e₃ ∈ E(H) := w.mem_edgeSet_of_mem_edges (by simp [he])
    rw [hE] at he₁ he₂ he₃
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;>
      simp at hnd
  exact isLinearGreechieOML_iff.mpr
    ⟨hOut, hlin, hg1, Hypergraph.egirth_eq_top_iff_isAcyclic.mpr hacyc ▸ le_top⟩

/-- `mo2Hypergraph` satisfies `IsLinearGreechieOML` (Section 6, Fig. 2 `\label{f:MO2}`). -/
theorem isLinearGreechieOML_mo2Hypergraph : IsLinearGreechieOML mo2Hypergraph := by
  have hOut : IsOutcomeHypergraph mo2Hypergraph := by
    rw [mo2Hypergraph_eq_horizontalSum]
    exact isOutcomeHypergraph_horizontalSum Finset.univ_nonempty (Fin.forall_fin_two.mpr ⟨fun _ ↦
      isOutcomeHypergraph_classical (Set.toFinite _) ⟨outcomeA, by simp [mo2BlockC1_def]⟩,
      fun _ ↦ isOutcomeHypergraph_classical (Set.toFinite _) ⟨outcomeB, by simp [mo2BlockC2_def]⟩⟩)
  exact isLinearGreechieOML_of_pair_edges hOut mo2Hypergraph_edgeSet
    (disjoint_mo2BlockC1_mo2BlockC2.inter_eq ▸ Set.subsingleton_empty)
    (by rw [disjoint_mo2BlockC1_mo2BlockC2.sdiff_eq_left, mo2BlockC1_def,
      Set.ncard_pair outcomeA_ne_outcomeC])
    (by rw [disjoint_mo2BlockC1_mo2BlockC2.symm.sdiff_eq_left, mo2BlockC2_def,
      Set.ncard_pair outcomeB_ne_outcomeD])

/-- `mo2Hypergraph` is constructible (Section 6, line 458 & Section 9, lines 630–635). -/
theorem isConstructible_mo2Hypergraph : IsConstructible mo2Hypergraph :=
  isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two isLinearGreechieOML_mo2Hypergraph
    (by rw [mo2Hypergraph_edgeSet]; exact (Set.ncard_insert_le _ _).trans (by simp))
/-- `motivatingHypergraph` satisfies `IsLinearGreechieOML` (Section 3, Fig. 1). -/
theorem isLinearGreechieOML_motivatingHypergraph : IsLinearGreechieOML motivatingHypergraph := by
  have hOut : IsOutcomeHypergraph motivatingHypergraph := by
    rw [motivatingHypergraph_eq_directProd]
    exact isOutcomeHypergraph_directProd Finset.univ_nonempty (Fin.forall_fin_two.mpr
      ⟨fun _ ↦ (isLinearGreechieOML_singleOutcome outcomeE).isOutcomeHypergraph,
        fun _ ↦ isLinearGreechieOML_mo2Hypergraph.isOutcomeHypergraph⟩)
  refine isLinearGreechieOML_of_pair_edges hOut motivatingHypergraph_edgeSet ?_ ?_ ?_
  · rw [show motivatingBlockA ∩ motivatingBlockB = {outcomeE} by
      ext x; rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;>
        simp [motivatingBlockA_def, motivatingBlockB_def, MotivatingOutcome.ext_iff]]
    exact Set.subsingleton_singleton
  · rw [show motivatingBlockA \ motivatingBlockB = {outcomeA, outcomeC} by
      ext x; rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;>
        simp [motivatingBlockA_def, motivatingBlockB_def, MotivatingOutcome.ext_iff],
      Set.ncard_pair outcomeA_ne_outcomeC]
  · rw [show motivatingBlockB \ motivatingBlockA = {outcomeB, outcomeD} by
      ext x; rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;>
        simp [motivatingBlockA_def, motivatingBlockB_def, MotivatingOutcome.ext_iff],
      Set.ncard_pair outcomeB_ne_outcomeD]
/-- `motivatingHypergraph` is constructible (Section 9, line 635). -/
theorem isConstructible_motivatingHypergraph : IsConstructible motivatingHypergraph :=
  isConstructible_of_isLinearGreechieOML_of_edgeSet_ncard_le_two
    isLinearGreechieOML_motivatingHypergraph
    (by rw [motivatingHypergraph_edgeSet]; exact (Set.ncard_insert_le _ _).trans (by simp))
/-- `motivatingHypergraph` admits a strictly positive probability assignment. -/
theorem exists_pos_isProb_motivatingHypergraph :
    ∃ p : MotivatingOutcome → ℝ,
      IsProb motivatingHypergraph p ∧ ∀ x : MotivatingOutcome, 0 < p x :=
  let ⟨p, hp, hpos⟩ := isConstructible_motivatingHypergraph.exists_pos_isProb
  ⟨p, hp, fun x ↦ hpos x (by simp)⟩

private lemma mo2SetC_finite : mo2SetC.Finite := Set.toFinite _
private lemma sum_triple {M : Type*} [AddCommMonoid M] {x y z : MotivatingOutcome}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {S : Set MotivatingOutcome} (hS : S.Finite)
    (hEq : S = {x, y, z}) (f : MotivatingOutcome → M) :
    ∑ u ∈ hS.toFinset, f u = f x + f y + f z := by
  rw [show hS.toFinset = {x, y, z} by ext u; simp [hEq], Finset.sum_insert (by simp [hxy, hxz]),
    Finset.sum_insert (by simp [hyz]), Finset.sum_singleton, add_assoc]
private lemma sum_pair {M : Type*} [AddCommMonoid M] {x y : MotivatingOutcome} (hxy : x ≠ y)
    {S : Set MotivatingOutcome} (hS : S.Finite) (hEq : S = {x, y}) (f : MotivatingOutcome → M) :
    ∑ u ∈ hS.toFinset, f u = f x + f y := by
  rw [show hS.toFinset = {x, y} by ext u; simp [hEq], Finset.sum_insert (by simp [hxy]),
    Finset.sum_singleton]
private lemma sum_mo2SetC {M : Type*} [AddCommMonoid M] (f : MotivatingOutcome → M) :
    ∑ x ∈ mo2SetC_finite.toFinset, f x = f outcomeA + f outcomeB + f outcomeC + f outcomeD := by
  rw [show mo2SetC_finite.toFinset = {outcomeA, outcomeB, outcomeC, outcomeD} by
      ext x; simp [mo2SetC_def], Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, ← add_assoc, ← add_assoc]
  all_goals simp [MotivatingOutcome.ext_iff]

/-- Characterization of probability assignments on `motivatingHypergraph` (Section 2 Eq. `(1)`). -/
theorem isProb_motivatingHypergraph_iff {p : MotivatingOutcome → ℝ} :
    IsProb motivatingHypergraph p ↔
      (∀ x : MotivatingOutcome, p x ∈ Set.Icc (0 : ℝ) 1) ∧
        p outcomeA + p outcomeC + p outcomeE = 1 ∧ p outcomeB + p outcomeD + p outcomeE = 1 := by
  rw [isProb_iff_sum_toFinset (Set.toFinite _)]
  simp only [motivatingHypergraph_vertexSet, Set.mem_univ, forall_const,
    motivatingHypergraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  have sA (hS : motivatingBlockA.Finite) := sum_triple outcomeA_ne_outcomeC outcomeA_ne_outcomeE
    outcomeC_ne_outcomeE hS motivatingBlockA_def p
  have sB (hS : motivatingBlockB.Finite) := sum_triple outcomeB_ne_outcomeD outcomeB_ne_outcomeE
    outcomeD_ne_outcomeE hS motivatingBlockB_def p
  refine and_congr_right' ⟨fun h ↦ ⟨by simpa [sA] using h _ (Or.inl rfl),
      by simpa [sB] using h _ (Or.inr rfl)⟩, fun ⟨hA, hB⟩ B hB' ↦ ?_⟩
  rcases hB' with rfl | rfl <;> [rwa [sA]; rwa [sB]]

/-- Compatibility identity from Eq. `(1)`: `p outcomeA + p outcomeC = p outcomeB + p outcomeD`. -/
theorem add_eq_add_of_isProb_motivatingHypergraph {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) :
    p outcomeA + p outcomeC = p outcomeB + p outcomeD := by
  obtain ⟨_, hA, hB⟩ := isProb_motivatingHypergraph_iff.mp hp; linarith

/-- Characterization of probability assignments on `mo2Hypergraph` (Section 6). -/
theorem isProb_mo2Hypergraph_iff {p : MotivatingOutcome → ℝ} :
    IsProb mo2Hypergraph p ↔ (∀ x ∈ mo2SetC, p x ∈ Set.Icc (0 : ℝ) 1) ∧
      p outcomeA + p outcomeC = 1 ∧ p outcomeB + p outcomeD = 1 := by
  rw [isProb_iff_sum_toFinset (Set.toFinite _)]
  simp only [mo2Hypergraph_vertexSet, mo2Hypergraph_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have s1 (hS : mo2BlockC1.Finite) := sum_pair outcomeA_ne_outcomeC hS mo2BlockC1_def p
  have s2 (hS : mo2BlockC2.Finite) := sum_pair outcomeB_ne_outcomeD hS mo2BlockC2_def p
  refine and_congr_right' ⟨fun h ↦ ⟨by simpa [s1] using h _ (Or.inl rfl),
      by simpa [s2] using h _ (Or.inr rfl)⟩, fun ⟨h1, h2⟩ B hB ↦ ?_⟩
  rcases hB with rfl | rfl <;> [rwa [s1]; rwa [s2]]

private lemma fin2_eq_one_of_ne_zero {i : Fin 2} (hi : i ≠ 0) : i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩; exacts [(hi rfl).elim, rfl, by omega]
private lemma pair_disjoint_fin2 {α : Type*} {S₀ S₁ : Set α} (hd : Disjoint S₀ S₁) :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint ![S₀, S₁] := by
  intro i _ j _ hij; by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; exact (hij rfl).elim
  · subst hi; rw [fin2_eq_one_of_ne_zero hj]; exact hd
  · subst hj; rw [fin2_eq_one_of_ne_zero hi]; exact hd.symm
  · exact (hij ((fin2_eq_one_of_ne_zero hi).trans (fin2_eq_one_of_ne_zero hj).symm)).elim
private lemma motivatingFactors_isOutcome :
    ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      IsOutcomeHypergraph (![singleOutcome outcomeE, mo2Hypergraph] j) :=
  Fin.forall_fin_two.mpr ⟨fun _ ↦ (isLinearGreechieOML_singleOutcome outcomeE).isOutcomeHypergraph,
    fun _ ↦ isLinearGreechieOML_mo2Hypergraph.isOutcomeHypergraph⟩
private lemma motivatingFactors_pairwiseDisjoint :
    ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint
      (fun j ↦ V(![singleOutcome outcomeE, mo2Hypergraph] j)) := by
  have hEq : (fun j ↦ V(![singleOutcome outcomeE, mo2Hypergraph] j)) = ![{outcomeE}, mo2SetC] := by
    funext j; by_cases hj : j = 0 <;> [subst hj; rw [fin2_eq_one_of_ne_zero hj]] <;> simp
  rw [hEq]; exact pair_disjoint_fin2 disjoint_singleton_outcomeE_mo2SetC

/-- Factor probability of `mo2Hypergraph` inside `motivatingHypergraph` equals `1 - p outcomeE`. -/
theorem factorProb_motivating_one_eq {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) :
    factorProb ![singleOutcome outcomeE, mo2Hypergraph] p 1 = 1 - p outcomeE := by
  rw [factorProb_eq_finsum motivatingFactors_isOutcome motivatingFactors_pairwiseDisjoint
      (motivatingHypergraph_eq_directProd ▸ hp) (Finset.mem_univ (1 : Fin 2))
      (C := mo2BlockC1) (by simp [mo2Hypergraph_edgeSet]),
    finsum_mem_eq_finite_toFinset_sum p (Set.toFinite _),
    sum_pair outcomeA_ne_outcomeC _ mo2BlockC1_def]
  linarith [(isProb_motivatingHypergraph_iff.mp hp).2.1]

/-- Conditional probability `p(· | C)` on `C = {a, b, c, d}` satisfies `IsProb mo2Hypergraph`
whenever `p outcomeE < 1` (Section 6 `\label{eq.motivating3}`). -/
theorem isProb_condProb_mo2Hypergraph {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) (hlt : p outcomeE < 1) :
    IsProb mo2Hypergraph (condProb ![singleOutcome outcomeE, mo2Hypergraph] p 1) :=
  isProb_condProb motivatingFactors_isOutcome motivatingFactors_pairwiseDisjoint
    (motivatingHypergraph_eq_directProd ▸ hp) (Finset.mem_univ 1)
    (by rw [factorProb_motivating_one_eq hp]; linarith)

/-- Canonical embedding of `MotivatingOutcome` as the five atoms of
`Bool × ModularM (Fin 2 ⊕ Fin 2)` (`2 × MO₂`, Section 3 `\label{f:MO2x2}` & Eqs. `(3)`–`(5)`). -/
def motivatingAtom : MotivatingOutcome → Bool × ModularM (Fin 2 ⊕ Fin 2)
  | ⟨0⟩ => (false, ModularM.atom (.inl 0)) | ⟨1⟩ => (false, ModularM.atom (.inl 1))
  | ⟨2⟩ => (false, ModularM.atom (.inr 0)) | ⟨3⟩ => (false, ModularM.atom (.inr 1))
  | ⟨4⟩ => (true, ModularM.bot)
/-- Atom of `a`. -/ @[simp, grind =] theorem motivatingAtom_outcomeA :
    motivatingAtom outcomeA = (false, ModularM.atom (.inl 0)) := by rfl
/-- Atom of `b`. -/ @[simp, grind =] theorem motivatingAtom_outcomeB :
    motivatingAtom outcomeB = (false, ModularM.atom (.inl 1)) := by rfl
/-- Atom of `c`. -/ @[simp, grind =] theorem motivatingAtom_outcomeC :
    motivatingAtom outcomeC = (false, ModularM.atom (.inr 0)) := by rfl
/-- Atom of `d`. -/ @[simp, grind =] theorem motivatingAtom_outcomeD :
    motivatingAtom outcomeD = (false, ModularM.atom (.inr 1)) := by rfl
/-- Atom of `e`. -/ @[simp, grind =] theorem motivatingAtom_outcomeE :
    motivatingAtom outcomeE = (true, ModularM.bot) := by rfl

private lemma orthogonal_atom_pair (i : Fin 2) :
    Orthoposet.Orthogonal ((false, ModularM.atom (.inl i)) : Bool × ModularM (Fin 2 ⊕ Fin 2))
      (false, ModularM.atom (.inr i)) := by
  rw [Prod.orthogonal_iff, Orthoposet.orthogonal_iff, Orthoposet.orthogonal_iff]
  dsimp only; rw [ModularM.compl_atom_inr]; exact ⟨by decide, le_rfl⟩
/-- Orthogonality of `motivatingAtom outcomeA` and `motivatingAtom outcomeC`. -/
theorem orthogonal_motivatingAtom_A_C :
    Orthoposet.Orthogonal (motivatingAtom outcomeA) (motivatingAtom outcomeC) :=
  orthogonal_atom_pair 0
/-- Orthogonality of `motivatingAtom outcomeB` and `motivatingAtom outcomeD`. -/
theorem orthogonal_motivatingAtom_B_D :
    Orthoposet.Orthogonal (motivatingAtom outcomeB) (motivatingAtom outcomeD) :=
  orthogonal_atom_pair 1
private lemma orthogonal_atom_false_E (m : ModularM (Fin 2 ⊕ Fin 2)) :
    Orthoposet.Orthogonal ((false, m) : Bool × ModularM (Fin 2 ⊕ Fin 2))
      (motivatingAtom outcomeE) := by
  rw [motivatingAtom_outcomeE, Prod.orthogonal_iff, Orthoposet.orthogonal_iff,
    Orthoposet.orthogonal_iff]; dsimp only; rw [ModularM.compl_bot_sum]; exact ⟨by decide, le_top⟩
private lemma isLUB_motivatingTriple_top (i : Fin 2) :
    IsLUB ({(false, (ModularM.atom (.inl i) : ModularM (Fin 2 ⊕ Fin 2))),
      (false, ModularM.atom (.inr i)), (true, ModularM.bot)} :
      Set (Bool × ModularM (Fin 2 ⊕ Fin 2))) ⊤ := by
  refine ⟨fun _ _ ↦ le_top, fun ⟨u₁, u₂⟩ hu ↦ ⟨(Bool.eq_true_of_true_le
    (hu (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))).1).ge, ?_⟩⟩
  rcases ModularM.le_def.mp (hu (Set.mem_insert _ _)).2 with h | h | h1eq
  · nomatch h
  · exact h.ge
  · rcases ModularM.le_def.mp (hu (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).2 with
      h | h | h2eq
    · nomatch h
    · exact h.ge
    · exact absurd (h1eq.trans h2eq.symm) (by simp)

/-- In `Bool × ModularM (Fin 2 ⊕ Fin 2)`, `a ∨ c = eᶜ = b ∨ d` (Section 3 Eqs. `(3)`–`(5)`). -/
theorem motivatingAtom_orthJoin_eq :
    OrthomodularPoset.orthJoin orthogonal_motivatingAtom_A_C = (motivatingAtom outcomeE)ᶜ ∧
      OrthomodularPoset.orthJoin orthogonal_motivatingAtom_A_C =
        OrthomodularPoset.orthJoin orthogonal_motivatingAtom_B_D :=
  ⟨orthJoin_eq_compl_of_isLUB_triple_top orthogonal_motivatingAtom_A_C
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 0),
    orthJoin_eq_orthJoin_of_shared_top_triple orthogonal_motivatingAtom_A_C
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 0)
      orthogonal_motivatingAtom_B_D (orthogonal_atom_false_E _) (orthogonal_atom_false_E _)
      (isLUB_motivatingTriple_top 1)⟩

private noncomputable def mo2Eval (p : MotivatingOutcome → ℝ) : ModularM (Fin 2 ⊕ Fin 2) → ℝ
  | .bot => 0 | .atom (.inl 0) => p outcomeA | .atom (.inr 0) => p outcomeC
  | .atom (.inl 1) => p outcomeB | .atom (.inr 1) => p outcomeD | .top => 1 - p outcomeE
private lemma mo2Eval_add_of_orthogonal {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) {x y : ModularM (Fin 2 ⊕ Fin 2)}
    (hxy : Orthoposet.Orthogonal x y) : mo2Eval p (x ⊔ y) = mo2Eval p x + mo2Eval p y := by
  obtain ⟨_, hA, hB⟩ := isProb_motivatingHypergraph_iff.mp hp
  have hc : x = .bot ∨ y = .bot ∨
      (∃ i : Fin 2, x = .atom (.inl i) ∧ y = .atom (.inr i)) ∨
      (∃ i : Fin 2, x = .atom (.inr i) ∧ y = .atom (.inl i)) := by
    rw [Orthoposet.orthogonal_iff] at hxy
    rcases x with _ | (i | i) | _ <;> rcases y with _ | (j | j) | _
    all_goals first
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
      | (rcases ModularM.le_def.mp hxy with h | h | h <;>
          first | (cases ModularM.atom.inj h; simp) | nomatch h)
  rcases hc with rfl | rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · rw [ModularM.bot_sup]; simp [mo2Eval]
  · rw [ModularM.sup_bot]; simp [mo2Eval]
  · rw [ModularM.atom_sup_atom_of_ne Sum.inl_ne_inr]; fin_cases i <;> simp [mo2Eval] <;> linarith
  · rw [ModularM.atom_sup_atom_of_ne Sum.inr_ne_inl]; fin_cases i <;> simp [mo2Eval] <;> linarith

/-- Canonical extension of `IsProb motivatingHypergraph p` to an `OrthoposetProbState` on
`Bool × ModularM (Fin 2 ⊕ Fin 2)` (Section 3, line 252). -/
noncomputable def toOrthoposetProbState {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) :
    OrthoposetProbState (Bool × ModularM (Fin 2 ⊕ Fin 2)) where
  toFun x := (if x.1 then p outcomeE else 0) + mo2Eval p x.2
  apply_nonneg' x := by
    obtain ⟨hIcc, _, _⟩ := isProb_motivatingHypergraph_iff.mp hp
    have hmo : 0 ≤ mo2Eval p x.2 := by
      rcases x.2 with _ | (i | i) | _
      · exact le_rfl
      · fin_cases i <;> exact (hIcc _).1
      · fin_cases i <;> exact (hIcc _).1
      · dsimp only [mo2Eval]; linarith [(hIcc outcomeE).2]
    cases x.1 <;> simp <;> linarith [(hIcc outcomeE).1]
  map_top' := by
    change (if true then p outcomeE else 0) + mo2Eval p ModularM.top = 1
    simp only [↓reduceIte, mo2Eval, add_sub_cancel]
  map_orthogonal_isLUB' {x y z} hxy hz := by
    obtain rfl := hz.unique isLUB_pair; rw [Prod.orthogonal_iff] at hxy
    have hbool : (if (x.1 ⊔ y.1) then p outcomeE else 0) =
        (if x.1 then p outcomeE else 0) + (if y.1 then p outcomeE else 0) := by
      have hb := (Orthoposet.orthogonal_iff x.1 y.1).mp hxy.1
      rcases x with ⟨b₁, _⟩; rcases y with ⟨b₂, _⟩; dsimp only at hb ⊢
      cases b₁ <;> cases b₂
      exacts [(add_zero 0).symm, (zero_add _).symm, (add_zero _).symm, absurd hb (by decide)]
    have hmod := mo2Eval_add_of_orthogonal hp hxy.2
    change (if (x.1 ⊔ y.1) then p outcomeE else 0) + mo2Eval p (x.2 ⊔ y.2) =
      ((if x.1 then p outcomeE else 0) + mo2Eval p x.2) +
        ((if y.1 then p outcomeE else 0) + mo2Eval p y.2); linarith

/-- Evaluation of `toOrthoposetProbState` on `motivatingAtom x`. -/ @[simp, grind =]
theorem toOrthoposetProbState_atom {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) (x : MotivatingOutcome) :
    toOrthoposetProbState hp (motivatingAtom x) = p x := by
  rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl
  exacts [zero_add _, zero_add _, zero_add _, zero_add _, add_zero _]

/-- Equations `(3)`–`(5)` (Section 3, lines 253–264) for any `OrthoposetProbState` on
`Bool × ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem orthoposetProbState_motivating_eqs
    (s : OrthoposetProbState (Bool × ModularM (Fin 2 ⊕ Fin 2))) :
    (s (OrthomodularPoset.orthJoin orthogonal_motivatingAtom_A_C) =
        s (motivatingAtom outcomeA) + s (motivatingAtom outcomeC) ∧
      s (motivatingAtom outcomeA) + s (motivatingAtom outcomeC) =
        1 - s (motivatingAtom outcomeE) ∧
      1 - s (motivatingAtom outcomeE) = s (motivatingAtom outcomeE)ᶜ) ∧
    (s (OrthomodularPoset.orthJoin orthogonal_motivatingAtom_B_D) =
        s (motivatingAtom outcomeB) + s (motivatingAtom outcomeD) ∧
      s (motivatingAtom outcomeB) + s (motivatingAtom outcomeD) =
        1 - s (motivatingAtom outcomeE) ∧
      1 - s (motivatingAtom outcomeE) = s (motivatingAtom outcomeE)ᶜ) ∧
    s (motivatingAtom outcomeA) + s (motivatingAtom outcomeC) =
      s (motivatingAtom outcomeB) + s (motivatingAtom outcomeD) :=
  ⟨s.map_orthJoin_triple_eq_compl orthogonal_motivatingAtom_A_C
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 0),
    s.map_orthJoin_triple_eq_compl orthogonal_motivatingAtom_B_D
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 1),
    s.add_eq_add_of_shared_top_triple orthogonal_motivatingAtom_A_C
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 0)
      orthogonal_motivatingAtom_B_D
      (orthogonal_atom_false_E _) (orthogonal_atom_false_E _) (isLUB_motivatingTriple_top 1)⟩

/-- Restriction of any `OrthoposetProbState (Bool × ModularM (Fin 2 ⊕ Fin 2))` along
`motivatingAtom` satisfies `IsProb motivatingHypergraph`. -/
theorem isProb_of_orthoposetProbState
    (s : OrthoposetProbState (Bool × ModularM (Fin 2 ⊕ Fin 2))) :
    IsProb motivatingHypergraph (fun x ↦ s (motivatingAtom x)) := by
  have h := orthoposetProbState_motivating_eqs s
  exact isProb_motivatingHypergraph_iff.mpr
    ⟨fun x ↦ s.mem_Icc _, by linarith [h.1.2.1], by linarith [h.2.1.2.1]⟩

/-- **Unique extension of a probability assignment on `motivatingHypergraph`** (Section 3). -/
theorem existsUnique_orthoposetProbState_of_isProb {p : MotivatingOutcome → ℝ}
    (hp : IsProb motivatingHypergraph p) :
    ∃! s : OrthoposetProbState (Bool × ModularM (Fin 2 ⊕ Fin 2)),
      ∀ x : MotivatingOutcome, s (motivatingAtom x) = p x := by
  refine ⟨toOrthoposetProbState hp, fun x ↦ toOrthoposetProbState_atom hp x, fun s hs ↦ ?_⟩
  have heq (x) : s (motivatingAtom x) = toOrthoposetProbState hp (motivatingAtom x) :=
    (hs x).trans (toOrthoposetProbState_atom hp x).symm
  have hceq (x) : s (motivatingAtom x)ᶜ = toOrthoposetProbState hp (motivatingAtom x)ᶜ := by
    rw [s.map_compl, (toOrthoposetProbState hp).map_compl, heq x]
  ext ⟨b, m⟩; cases b <;> rcases m with _ | (i | i) | _
  · exact (s.map_bot).trans (toOrthoposetProbState hp).map_bot.symm
  · fin_cases i <;> [exact heq outcomeA; exact heq outcomeB]
  · fin_cases i <;> [exact heq outcomeC; exact heq outcomeD]
  · exact hceq outcomeE
  · exact heq outcomeE
  · fin_cases i <;> [exact hceq outcomeC; exact hceq outcomeD]
  · fin_cases i <;> [exact hceq outcomeA; exact hceq outcomeB]
  · exact (s.map_top).trans (toOrthoposetProbState hp).map_top.symm

private noncomputable def mo2Emp (n : MotivatingOutcome → ℕ) : MotivatingOutcome → ℝ
  | ⟨0⟩ => (n outcomeA : ℝ) / ((n outcomeA : ℝ) + (n outcomeC : ℝ))
  | ⟨1⟩ => (n outcomeB : ℝ) / ((n outcomeB : ℝ) + (n outcomeD : ℝ))
  | ⟨2⟩ => (n outcomeC : ℝ) / ((n outcomeA : ℝ) + (n outcomeC : ℝ))
  | ⟨3⟩ => (n outcomeD : ℝ) / ((n outcomeB : ℝ) + (n outcomeD : ℝ))
  | ⟨4⟩ => 0

/-- **Closed-form MLE on `mo2Hypergraph`** (Section 6, lines 462–472, Fig. 2 `\label{f:MO2}`). -/
theorem isMLE_mo2Hypergraph_iff {n : MotivatingOutcome → ℕ}
    (hac : 0 < n outcomeA + n outcomeC) (hbd : 0 < n outcomeB + n outcomeD)
    {p : MotivatingOutcome → ℝ} :
    IsMLE mo2Hypergraph n p ↔
      p outcomeA = (n outcomeA : ℝ) / ((n outcomeA : ℝ) + (n outcomeC : ℝ)) ∧
        p outcomeC = (n outcomeC : ℝ) / ((n outcomeA : ℝ) + (n outcomeC : ℝ)) ∧
        p outcomeB = (n outcomeB : ℝ) / ((n outcomeB : ℝ) + (n outcomeD : ℝ)) ∧
        p outcomeD = (n outcomeD : ℝ) / ((n outcomeB : ℝ) + (n outcomeD : ℝ)) := by
  let A : Fin 2 → Set MotivatingOutcome := ![mo2BlockC1, mo2BlockC2]
  have hAf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (A i).Finite := fun _ _ ↦ Set.toFinite _
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∃ y ∈ A i, 0 < n y :=
    Fin.forall_fin_two.mpr ⟨fun _ ↦ (Nat.add_pos_iff_pos_or_pos.mp hac).elim
      (fun h ↦ ⟨outcomeA, by simp [A, mo2BlockC1_def], h⟩)
      (fun h ↦ ⟨outcomeC, by simp [A, mo2BlockC1_def], h⟩),
    fun _ ↦ (Nat.add_pos_iff_pos_or_pos.mp hbd).elim
      (fun h ↦ ⟨outcomeB, by simp [A, mo2BlockC2_def], h⟩)
      (fun h ↦ ⟨outcomeD, by simp [A, mo2BlockC2_def], h⟩)⟩
  have hEqH : mo2Hypergraph = horizontalSum Finset.univ (fun i ↦ classicalHypergraph (A i)) := by
    rw [mo2Hypergraph_eq_horizontalSum]; congr 1; funext i; fin_cases i <;> rfl
  rw [hEqH, isMLE_horizontalSum_classical_iff (pair_disjoint_fin2 disjoint_mo2BlockC1_mo2BlockC2)
    hAf hn]
  have s0 : ∑ y ∈ (hAf 0 (Finset.mem_univ 0)).toFinset, (n y : ℝ) =
      (n outcomeA : ℝ) + (n outcomeC : ℝ) := sum_pair outcomeA_ne_outcomeC _ mo2BlockC1_def _
  have s1 : ∑ y ∈ (hAf 1 (Finset.mem_univ 1)).toFinset, (n y : ℝ) =
      (n outcomeB : ℝ) + (n outcomeD : ℝ) := sum_pair outcomeB_ne_outcomeD _ mo2BlockC2_def _
  refine ⟨fun h ↦ ?_, fun ⟨hpA, hpC, hpB, hpD⟩ i _ x hx ↦ ?_⟩
  · exact ⟨by simpa only [s0] using h 0 (Finset.mem_univ 0) outcomeA (by simp [mo2BlockC1_def]),
      by simpa only [s0] using h 0 (Finset.mem_univ 0) outcomeC (by simp [mo2BlockC1_def]),
      by simpa only [s1] using h 1 (Finset.mem_univ 1) outcomeB (by simp [mo2BlockC2_def]),
      by simpa only [s1] using h 1 (Finset.mem_univ 1) outcomeD (by simp [mo2BlockC2_def])⟩
  · by_cases hi : i = 0
    · subst hi; rcases (by simpa [mo2BlockC1_def] using hx : x = outcomeA ∨ x = outcomeC) with
        rfl | rfl <;> simpa only [s0]
    · have hi1 : i = 1 := fin2_eq_one_of_ne_zero hi; subst hi1
      rcases (by simpa [mo2BlockC2_def] using hx : x = outcomeB ∨ x = outcomeD) with
        rfl | rfl <;> simpa only [s1]

/-- **Closed-form MLE on `motivatingHypergraph`** (Section 6 `\label{eq.p(e)}`, lines 430–485). -/
theorem isMLE_motivatingHypergraph_iff {n : MotivatingOutcome → ℕ} (he : 0 < n outcomeE)
    (hac : 0 < n outcomeA + n outcomeC) (hbd : 0 < n outcomeB + n outcomeD)
    {p : MotivatingOutcome → ℝ} :
    IsMLE motivatingHypergraph n p ↔
      let total : ℝ := (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE
      p outcomeE = (n outcomeE : ℝ) / total ∧
        p outcomeA = (1 - p outcomeE) * ((n outcomeA : ℝ) / (n outcomeA + n outcomeC)) ∧
        p outcomeC = (1 - p outcomeE) * ((n outcomeC : ℝ) / (n outcomeA + n outcomeC)) ∧
        p outcomeB = (1 - p outcomeE) * ((n outcomeB : ℝ) / (n outcomeB + n outcomeD)) ∧
        p outcomeD = (1 - p outcomeE) * ((n outcomeD : ℝ) / (n outcomeB + n outcomeD)) := by
  have hn : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ∃ x ∈ V(![singleOutcome outcomeE, mo2Hypergraph] j), 0 < n x :=
    Fin.forall_fin_two.mpr ⟨fun _ ↦ ⟨outcomeE, by simp, he⟩, fun _ ↦
      (Nat.add_pos_iff_pos_or_pos.mp hac).elim (fun h ↦ ⟨outcomeA, by simp [mo2SetC_def], h⟩)
        (fun h ↦ ⟨outcomeC, by simp [mo2SetC_def], h⟩)⟩
  have hex : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∃ q₀ : MotivatingOutcome → ℝ,
      IsProb (![singleOutcome outcomeE, mo2Hypergraph] j) q₀ ∧
        ∀ x ∈ V(![singleOutcome outcomeE, mo2Hypergraph] j), 0 < n x → 0 < q₀ x := by
    rw [Fin.forall_fin_two]; refine ⟨fun _ ↦ ⟨fun _ ↦ 1, ?_, fun _ _ _ ↦ zero_lt_one⟩, fun _ ↦ ?_⟩
    · rw [Matrix.cons_val_zero, isProb_singleOutcome_iff]
    · obtain ⟨q₀, hq₀, hpos⟩ := isConstructible_mo2Hypergraph.exists_pos_isProb
      exact ⟨q₀, by simpa using hq₀, fun x hx _ ↦ hpos x (by simpa using hx)⟩
  have hc0 : (subsetCount V(![singleOutcome outcomeE, mo2Hypergraph] 0) n : ℝ) = n outcomeE := by
    have hf : V(![singleOutcome outcomeE, mo2Hypergraph] 0).Finite := Set.toFinite _
    rw [subsetCount_cast_eq_sum_toFinset hf, show hf.toFinset = {outcomeE} by ext x; simp,
      Finset.sum_singleton]
  have hc1 : (subsetCount V(![singleOutcome outcomeE, mo2Hypergraph] 1) n : ℝ) =
      (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD := by
    have hf : V(![singleOutcome outcomeE, mo2Hypergraph] 1).Finite := Set.toFinite _
    rw [subsetCount_cast_eq_sum_toFinset hf,
      show hf.toFinset = mo2SetC_finite.toFinset by ext x; simp, sum_mo2SetC]
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (subsetCount V(![singleOutcome outcomeE, mo2Hypergraph] i) n : ℝ) =
      (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE := by
    rw [Fin.sum_univ_two, hc0, hc1]; ring
  have htot : (0 : ℝ) < (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE := by
    linarith [show (0 : ℝ) < n outcomeE by exact_mod_cast he,
      show (0 : ℝ) ≤ (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD by positivity]
  have hsub : 1 - (n outcomeE : ℝ) /
      ((n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE) =
      ((n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD) /
        ((n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE) := by
    field_simp [htot.ne']; ring
  rw [motivatingHypergraph_eq_directProd, isMLE_directProd_iff_eq_mul Finset.univ_nonempty
    motivatingFactors_isOutcome motivatingFactors_pairwiseDisjoint hn hex]
  dsimp only; refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, hp_eq⟩
    have hq0E := isProb_singleOutcome_iff.mp (hq 0 (Finset.mem_univ 0)).isProb
    have hq1 := (isMLE_mo2Hypergraph_iff hac hbd).mp (hq 1 (Finset.mem_univ 1))
    have hpE : p outcomeE = (n outcomeE : ℝ) /
        ((n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD + n outcomeE) := by
      have h := hp_eq 0 (Finset.mem_univ 0) outcomeE (by simp); rwa [hsum, hc0, hq0E, mul_one] at h
    have hs (x) (hx : x ∈ mo2SetC) := hp_eq 1 (Finset.mem_univ 1) x hx
    exact ⟨hpE,
      by simpa only [hsum, hc1, ← hsub, ← hpE, hq1.1] using hs outcomeA (by simp [mo2SetC_def]),
      by simpa only [hsum, hc1, ← hsub, ← hpE, hq1.2.1] using hs outcomeC (by simp [mo2SetC_def]),
      by simpa only [hsum, hc1, ← hsub, ← hpE, hq1.2.2.1] using hs outcomeB (by simp [mo2SetC_def]),
      by simpa only [hsum, hc1, ← hsub, ← hpE, hq1.2.2.2] using
        hs outcomeD (by simp [mo2SetC_def])⟩
  · rintro ⟨hpE, hpA, hpC, hpB, hpD⟩
    refine ⟨![fun _ ↦ 1, mo2Emp n], fun j _ ↦ ?_, fun j _ x hx ↦ ?_⟩
    · by_cases hj : j = 0
      · subst hj; rw [Matrix.cons_val_zero, isMLE_iff]
        refine ⟨isProb_singleOutcome_iff.mpr rfl, fun r hr ↦ (likelihood_congr fun y hy ↦ ?_).le⟩
        rw [singleOutcome_vertexSet, Set.mem_singleton_iff] at hy
        rw [hy, isProb_singleOutcome_iff.mp hr]; rfl
      · rw [fin2_eq_one_of_ne_zero hj]
        exact (isMLE_mo2Hypergraph_iff hac hbd).mpr ⟨rfl, rfl, rfl, rfl⟩
    · by_cases hj : j = 0
      · subst hj; rw [Matrix.cons_val_zero, singleOutcome_vertexSet, Set.mem_singleton_iff] at hx
        subst hx; rw [hsum, hc0]; simpa using hpE
      · have hj1 : j = 1 := fin2_eq_one_of_ne_zero hj; subst hj1; rw [hsum, hc1, ← hsub, ← hpE]
        rcases (by simpa [mo2Hypergraph_vertexSet, mem_mo2SetC_iff] using hx :
          x = outcomeA ∨ x = outcomeB ∨ x = outcomeC ∨ x = outcomeD) with rfl | rfl | rfl | rfl
        exacts [hpA, hpB, hpC, hpD]

/-- Boundary closed-form MLE on `motivatingHypergraph` when `n outcomeE = 0` (Section 4). -/
theorem isMLE_motivatingHypergraph_iff_of_countE_eq_zero {n : MotivatingOutcome → ℕ}
    (he : n outcomeE = 0) (hac : 0 < n outcomeA + n outcomeC)
    (hbd : 0 < n outcomeB + n outcomeD) {p : MotivatingOutcome → ℝ} :
    IsMLE motivatingHypergraph n p ↔
      p outcomeE = 0 ∧ p outcomeA = (n outcomeA : ℝ) / (n outcomeA + n outcomeC) ∧
        p outcomeC = (n outcomeC : ℝ) / (n outcomeA + n outcomeC) ∧
        p outcomeB = (n outcomeB : ℝ) / (n outcomeB + n outcomeD) ∧
        p outcomeD = (n outcomeD : ℝ) / (n outcomeB + n outcomeD) := by
  have hV : V(motivatingHypergraph).Finite := Set.toFinite _
  have hVm : V(mo2Hypergraph).Finite := Set.toFinite _
  have hlik (q : MotivatingOutcome → ℝ) :
      likelihood motivatingHypergraph n q = likelihood mo2Hypergraph n q := by
    rw [likelihood_eq_prod_toFinset hV, likelihood_eq_prod_toFinset hVm,
      show hV.toFinset = insert outcomeE hVm.toFinset by
        ext x; simp [mem_mo2SetC_iff_ne_outcomeE, eq_or_ne x outcomeE],
      Finset.prod_insert (by simp [outcomeE_notMem_mo2SetC]), he, pow_zero, one_mul]
  have hext {q : MotivatingOutcome → ℝ} (hq : IsProb mo2Hypergraph q) (hqE : q outcomeE = 0) :
      IsProb motivatingHypergraph q := by
    obtain ⟨hI, h1, h2⟩ := isProb_mo2Hypergraph_iff.mp hq
    refine isProb_motivatingHypergraph_iff.mpr ⟨fun x ↦ ?_, by linarith, by linarith⟩
    rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl
    exacts [hI _ (by simp [mo2SetC_def]), hI _ (by simp [mo2SetC_def]),
      hI _ (by simp [mo2SetC_def]), hI _ (by simp [mo2SetC_def]),
      by rw [hqE]; exact ⟨le_rfl, zero_le_one⟩]
  have hdiv {q : MotivatingOutcome → ℝ} (hq : IsProb motivatingHypergraph q)
      (hlt : q outcomeE < 1) : IsProb mo2Hypergraph (fun x ↦ q x / (1 - q outcomeE)) :=
    (IsProb.congr fun x _ ↦ by rw [condProb_def, factorProb_motivating_one_eq hq]).mp
      (isProb_condProb_mo2Hypergraph hq hlt)
  have hscale (q : MotivatingOutcome → ℝ) {r : ℝ} (hr : r ≠ 0) : likelihood mo2Hypergraph n q =
      r ^ (n outcomeA + n outcomeB + n outcomeC + n outcomeD) *
        likelihood mo2Hypergraph n (fun x ↦ q x / r) := by
    rw [likelihood_eq_prod_toFinset hVm, likelihood_eq_prod_toFinset hVm,
      show hVm.toFinset = {outcomeA, outcomeB, outcomeC, outcomeD} by ext x; simp [mo2SetC_def],
      Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton,
      Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · simp only [div_pow, pow_add]; field_simp [hr]
    all_goals simp [MotivatingOutcome.ext_iff]
  have hEmp : IsMLE mo2Hypergraph n (mo2Emp n) :=
    (isMLE_mo2Hypergraph_iff hac hbd).mpr ⟨rfl, rfl, rfl, rfl⟩
  have hEmp_pos : 0 < likelihood mo2Hypergraph n (mo2Emp n) := by
    rw [likelihood_pos_iff_of_isProb hVm hEmp.isProb]
    intro x hx hnx; rcases mem_mo2SetC_iff.mp hx with rfl | rfl | rfl | rfl <;>
      exact div_pos (by exact_mod_cast hnx) (by first | exact_mod_cast hac | exact_mod_cast hbd)
  refine ⟨fun hmle ↦ ?_, fun ⟨hpE0, hp_mo2⟩ ↦ ?_⟩
  · have hp := isProb_motivatingHypergraph_iff.mp hmle.isProb
    have hp_pos : 0 < likelihood motivatingHypergraph n p :=
      lt_of_lt_of_le (hlik (mo2Emp n) ▸ hEmp_pos) (hmle.le (hext hEmp.isProb rfl))
    have hpE0 : p outcomeE = 0 := by
      by_contra hne
      have hpE_lt : p outcomeE < 1 := by
        by_contra hge
        have hpE1 : p outcomeE = 1 := le_antisymm (hp.1 outcomeE).2 (not_lt.mp hge)
        have hpos := (likelihood_pos_iff_of_isProb hV hmle.isProb).mp hp_pos
        rcases Nat.add_pos_iff_pos_or_pos.mp hac with ha | hc
        · linarith [hpos outcomeA (by simp) ha, (hp.1 outcomeC).1, hp.2.1, hpE1]
        · linarith [hpos outcomeC (by simp) hc, (hp.1 outcomeA).1, hp.2.1, hpE1]
      have hr : 0 < 1 - p outcomeE := by linarith
      let q : MotivatingOutcome → ℝ := fun x ↦ if x = outcomeE then 0 else p x / (1 - p outcomeE)
      have hq_eq : Set.EqOn q (fun x ↦ p x / (1 - p outcomeE)) V(mo2Hypergraph) := fun x hx ↦ by
        simp [q, mem_mo2SetC_iff_ne_outcomeE.mp hx]
      have hq_prob := hext ((IsProb.congr hq_eq).mpr (hdiv hmle.isProb hpE_lt)) (by simp [q])
      have hsc := hscale p hr.ne'; rw [← likelihood_congr hq_eq] at hsc
      have hpow : (1 - p outcomeE) ^ (n outcomeA + n outcomeB + n outcomeC + n outcomeD) < 1 :=
        pow_lt_one₀ hr.le (by linarith [lt_of_le_of_ne (hp.1 outcomeE).1 (Ne.symm hne)]) (by omega)
      have hq_pos : 0 < likelihood mo2Hypergraph n q :=
        pos_of_mul_pos_right (hsc ▸ hlik p ▸ hp_pos) (pow_nonneg hr.le _)
      linarith [hmle.le hq_prob, show likelihood motivatingHypergraph n p <
        likelihood motivatingHypergraph n q by
          rw [hlik p, hlik q, hsc]; exact mul_lt_of_lt_one_left hq_pos hpow]
    refine ⟨hpE0, (isMLE_mo2Hypergraph_iff hac hbd).mp (isMLE_iff.mpr ⟨isProb_mo2Hypergraph_iff.mpr
      ⟨fun x _ ↦ hp.1 x, by linarith [hp.2.1, hpE0], by linarith [hp.2.2, hpE0]⟩, fun q hq ↦ ?_⟩)⟩
    let q' : MotivatingOutcome → ℝ := fun x ↦ if x = outcomeE then 0 else q x
    have hq_eq : Set.EqOn q' q V(mo2Hypergraph) := fun x hx ↦ by
      simp [q', mem_mo2SetC_iff_ne_outcomeE.mp hx]
    rw [← likelihood_congr hq_eq, ← hlik q', ← hlik p]
    exact hmle.le (hext ((IsProb.congr hq_eq).mpr hq) (by simp [q']))
  · have hm : IsMLE mo2Hypergraph n p := (isMLE_mo2Hypergraph_iff hac hbd).mpr hp_mo2
    refine isMLE_iff.mpr ⟨hext hm.isProb hpE0, fun q hq ↦ ?_⟩
    rw [hlik q, hlik p]; have hqp := isProb_motivatingHypergraph_iff.mp hq
    by_cases hqE : q outcomeE = 1
    · have hq0 : likelihood mo2Hypergraph n q = 0 := by
        rw [likelihood_eq_prod_toFinset hVm, show hVm.toFinset =
          {outcomeA, outcomeB, outcomeC, outcomeD} by ext x; simp [mo2SetC_def]]
        rcases Nat.add_pos_iff_pos_or_pos.mp hac with ha | hc
        · exact Finset.prod_eq_zero (i := outcomeA) (by simp)
            (by rw [show q outcomeA = 0 by linarith [(hqp.1 outcomeA).1, (hqp.1 outcomeC).1,
              hqp.2.1], zero_pow ha.ne'])
        · exact Finset.prod_eq_zero (i := outcomeC) (by simp)
            (by rw [show q outcomeC = 0 by linarith [(hqp.1 outcomeA).1, (hqp.1 outcomeC).1,
              hqp.2.1], zero_pow hc.ne'])
      rw [hq0]; exact likelihood_nonneg_of_isProb hVm n hm.isProb
    · have hlt : q outcomeE < 1 := lt_of_le_of_ne (hqp.1 outcomeE).2 hqE
      have hrp : 0 < 1 - q outcomeE := by linarith
      have hq' := hdiv hq hlt
      exact (hscale q hrp.ne' ▸ mul_le_of_le_one_left (likelihood_nonneg_of_isProb hVm n hq')
        (pow_le_one₀ hrp.le (by linarith [(hqp.1 outcomeE).1]))).trans (hm.le hq')

/-- **Existence and uniqueness of the bundled MLE state on `motivatingHypergraph`**. -/
theorem existsUnique_probState_isMLE_motivatingHypergraph {n : MotivatingOutcome → ℕ}
    (hac : 0 < n outcomeA + n outcomeC) (hbd : 0 < n outcomeB + n outcomeD) :
    ∃! s : ProbState motivatingHypergraph, s.IsMLE n := by
  obtain ⟨p, hp_mle⟩ := isConstructible_motivatingHypergraph.exists_isMLE n
  refine ⟨ProbState.ofIsProb hp_mle.isProb, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rwa [ProbState.isMLE_def, IsMLE.congr (ProbState.eqOn_extend_ofIsProb hp_mle.isProb)]
  · have hEq (x : MotivatingOutcome) : t.extend x = p x := by
      rcases Nat.eq_zero_or_pos (n outcomeE) with he0 | he_pos
      · have h1 := (isMLE_motivatingHypergraph_iff_of_countE_eq_zero he0 hac hbd).mp
          ((ProbState.isMLE_def n t).mp ht)
        have h2 := (isMLE_motivatingHypergraph_iff_of_countE_eq_zero he0 hac hbd).mp hp_mle
        rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;> linarith
      · have h1 := (isMLE_motivatingHypergraph_iff he_pos hac hbd).mp
          ((ProbState.isMLE_def n t).mp ht)
        have h2 := (isMLE_motivatingHypergraph_iff he_pos hac hbd).mp hp_mle
        rcases motivatingOutcome_eq_or x with rfl | rfl | rfl | rfl | rfl <;>
          simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
            h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]
    ext ⟨x, hx⟩; simpa [ProbState.ofIsProb_apply, t.extend_of_mem hx] using hEq x

/-- **Constant frequency-to-probability ratios on `motivatingHypergraph`** (Section 6, lines
487–492): `n a / p a = n c / p c` and `n b / p b = n d / p d`. -/
theorem div_eq_div_of_isMLE_motivatingHypergraph {n : MotivatingOutcome → ℕ}
    (ha : 0 < n outcomeA) (hb : 0 < n outcomeB) (hc : 0 < n outcomeC) (hd : 0 < n outcomeD)
    {p : MotivatingOutcome → ℝ} (hmle : IsMLE motivatingHypergraph n p) :
    (n outcomeA : ℝ) / p outcomeA = (n outcomeC : ℝ) / p outcomeC ∧
      (n outcomeB : ℝ) / p outcomeB = (n outcomeD : ℝ) / p outcomeD := by
  have hac : 0 < n outcomeA + n outcomeC := Nat.add_pos_left ha _
  have hbd : 0 < n outcomeB + n outcomeD := Nat.add_pos_left hb _
  have hne : (n outcomeA : ℝ) ≠ 0 ∧ (n outcomeB : ℝ) ≠ 0 ∧ (n outcomeC : ℝ) ≠ 0 ∧
      (n outcomeD : ℝ) ≠ 0 ∧ (n outcomeA : ℝ) + n outcomeC ≠ 0 ∧
      (n outcomeB : ℝ) + n outcomeD ≠ 0 :=
    ⟨by exact_mod_cast ha.ne', by exact_mod_cast hb.ne', by exact_mod_cast hc.ne',
      by exact_mod_cast hd.ne', by positivity, by positivity⟩
  rcases Nat.eq_zero_or_pos (n outcomeE) with he0 | he_pos
  · obtain ⟨_, hpA, hpC, hpB, hpD⟩ :=
      (isMLE_motivatingHypergraph_iff_of_countE_eq_zero he0 hac hbd).mp hmle
    rw [hpA, hpC, hpB, hpD]
    constructor <;> field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
      hne.2.2.2.2.2]
  · obtain ⟨hpE, hpA, hpC, hpB, hpD⟩ := (isMLE_motivatingHypergraph_iff he_pos hac hbd).mp hmle
    have h1pe : 1 - p outcomeE ≠ 0 := sub_ne_zero.mpr (ne_of_gt <| by
      rw [hpE, div_lt_one (by positivity)]
      linarith [show (0 : ℝ) < (n outcomeA : ℝ) + n outcomeB + n outcomeC + n outcomeD by
        positivity])
    rw [hpA, hpC, hpB, hpD]
    constructor <;> field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
      hne.2.2.2.2.2, h1pe]

end Papers.arxiv_2401_11253
