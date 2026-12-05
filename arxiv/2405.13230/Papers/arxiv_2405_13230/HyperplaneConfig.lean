module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.BitVecBridge
public import Papers.arxiv_2405_13230.DezaGeneral

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hyperplane Sections of $(6, 2, 1, 0; 2)$ $q$-Deza Graphs

Subsection 3.1 (`\eqref{p}`, Lemma `\label{l1}`, Example `\label{badex}`, Remark
`\label{prop-badex}`, and Lemmas `\label{l2}`–`\label{l4}`) of Crnković, De Boeck, Pavese, and
Švob, *$q$-Analogs of divisible design graphs and Deza graphs* (`arXiv:2405.13230`), formalized
under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`).

## Main declarations

- General $(6, 2, 1, 0; 2)$ properties: `ncard_edges_of_isQDeza_six`,
  `ncard_lines_through_of_isQDeza_six`, `le_nhdSubspace_symm_iff`,
  `nhdSubspace_inf_eq_sup_of_adj`, `ncard_not_le_nhdSubspace_finrank_inf_one`,
  `ncard_not_le_nhdSubspace_inf_bot`.
- Hyperplane sections and `\label{l1}`: `hyperplaneLines`, `hyperplaneSpecialPts`, `comapLines`,
  `ncard_hyperplaneLines`, `ncard_hyperplaneLines_through_eq_one_or_three`,
  `ncard_hyperplaneLines_through_eq_three_iff`, `ncard_hyperplaneSpecialPts`.
- Example `\label{badex}` and Remark `\label{prop-badex}`: `badexQ`, `badexLines`,
  `badexEll`, `badexGamma`, `badexM`, `stabilizerGL_badexLines_nonempty_mulEquiv_perm`,
  `natCard_stabilizerGL_badexLines`, `natCard_stabilizerPGL_badexLines`,
  `badexSolid1`, `badexSolid2`, `badexSolid3`, `natCard_projEquiv_orbit_badexLines`,
  `natCard_badex_flag_orbit`, `natCard_badex_solid_orbit`.
- Lemmas `\label{l2}`–`\label{l4}`: `hyperplaneSpecialPts_inter_ncard_mem`,
  `ncard_hyperplaneSpecialPts_le_solid_eq`, `projEquiv_comapLines_badexLines`.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section GeneralSixTwoOneZero

private lemma qBinom_two_right (c : ℕ) : qBinom 2 c 1 = 2 ^ c - 1 := by
  simpa using qBinom_one_right_mul_sub_one 2 c

private lemma double_count_pt_line {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (Ps : Finset (Vertex K W)) (Ls : Finset (Submodule K W))
    [∀ (P : Vertex K W) (e : Submodule K W), Decidable (P.1 ≤ e)] :
    ∑ P ∈ Ps, (Ls.filter (fun e ↦ P.1 ≤ e)).card =
      ∑ e ∈ Ls, (Ps.filter (fun P ↦ P.1 ≤ e)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

private lemma ncard_vertex_finrank_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {e : Submodule (ZMod 2) W} (he : Module.finrank (ZMod 2) e = 2) :
    ({P : Vertex (ZMod 2) W | P.1 ≤ e}).ncard = 3 := by
  have : FiniteDimensional (ZMod 2) e := Module.finite_of_finrank_pos (by omega)
  rw [Set.ncard_ofPred]
  let φ : {P : Vertex (ZMod 2) W // P.1 ≤ e} ≃
      {w : Submodule (ZMod 2) e // Module.finrank (ZMod 2) w = 1} :=
    { toFun := fun P ↦ ⟨P.1.1.comap e.subtype,
        (Submodule.comapSubtypeEquivOfLe P.2).finrank_eq.trans P.1.2⟩
      invFun := fun w ↦ ⟨⟨w.1.map e.subtype,
        (Submodule.equivMapOfInjective e.subtype e.injective_subtype _).symm.finrank_eq.trans w.2⟩,
        Submodule.map_subtype_le e w.1⟩
      left_inv := fun P ↦ Subtype.ext (Subtype.ext (by
        dsimp; rw [Submodule.map_comap_subtype, inf_eq_right.mpr P.2]))
      right_inv := fun w ↦ Subtype.ext (Submodule.comap_map_eq_of_injective e.injective_subtype _) }
  rw [Nat.card_congr φ, Submodule.natCard_finrank_eq (F := ZMod 2) (V := e) 1,
    Nat.card_zmod, he, qBinom_two_right]
  decide

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Any `(6, 2, 1, 0; 2)` $q$-Deza graph has precisely `63` edges. -/
theorem ncard_edges_of_isQDeza_six (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) : E.ncard = 63 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hmul := hE.isRegular.mul_ncard_edges_eq
  rw [ZMod.card, hW, qBinom_two_right, qBinom_two_right] at hmul
  norm_num at hmul
  omega

/-- Through every point of a `(6, 2, 1, 0; 2)` $q$-Deza graph there pass precisely `3` lines. -/
theorem ncard_lines_through_of_isQDeza_six (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (P : Vertex (ZMod 2) W) :
    ({e ∈ E | P.1 ≤ e}).ncard = 3 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hset : {e ∈ E | P.1 ≤ e} = {e : Submodule (ZMod 2) W |
      P.1 ≤ e ∧ e ≤ hE.isRegular.nhdSubspace P ∧
        Module.finrank (ZMod 2) e = Module.finrank (ZMod 2) P.1 + 1} := by
    ext e
    simp only [Set.mem_ofPred_eq, P.2]
    refine ⟨fun ⟨heE, hPe⟩ ↦ ?_, fun ⟨hPe, heP, he2⟩ ↦ ?_⟩
    · have he2 := hE.isSubspaceGraph.finrank_eq heE
      exact ⟨hPe, (hE.isRegular.mem_iff_le_nhdSubspace he2 hPe).mp heE, he2⟩
    · exact ⟨(hE.isRegular.mem_iff_le_nhdSubspace he2 hPe).mpr heP, hPe⟩
  rw [hset, Set.ncard_ofPred,
    Submodule.natCard_le_and_le_and_finrank_eq (hE.isRegular.le_nhdSubspace_self P) 1,
    Nat.card_zmod, hE.isRegular.finrank_nhdSubspace P, P.2, qBinom_two_right]
  decide

/-- Every line of a regular subspace graph containing a point `P` lies in $\pi_P$. -/
theorem le_nhdSubspace_of_mem_of_le {E : Set (Submodule (ZMod 2) W)} {k : ℕ}
    (hreg : IsRegular E k) {P : Vertex (ZMod 2) W} {e : Submodule (ZMod 2) W}
    (he : e ∈ E) (hPe : P.1 ≤ e) : e ≤ hreg.nhdSubspace P :=
  (hreg.mem_iff_le_nhdSubspace (hreg.isSubspaceGraph.finrank_eq he) hPe).mp he

/-- Equation `\eqref{p}`: $P \in \pi_Q \iff Q \in \pi_P$. -/
theorem le_nhdSubspace_symm_iff {E : Set (Submodule (ZMod 2) W)} {k : ℕ}
    (hreg : IsRegular E k) (P Q : Vertex (ZMod 2) W) :
    P.1 ≤ hreg.nhdSubspace Q ↔ Q.1 ≤ hreg.nhdSubspace P :=
  hreg.le_nhdSubspace_comm

/-- In a `(6, 2, 1, 0; 2)` $q$-Deza graph, any two adjacent vertices share `1` common neighbor. -/
theorem ncard_commonNeighbors_eq_one_of_adj (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {P Q : Vertex (ZMod 2) W} (hadj : Adj E P Q) :
    ((simpleGraph E).commonNeighbors P Q).ncard = 1 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have h2 := hE.isRegular.two_le_finrank_nhdSubspace_inf_of_adj hadj
  have hqb := hE.isRegular.ncard_commonNeighbors_add_two_of_adj hadj
  rw [ZMod.card, qBinom_two_right] at hqb
  have h4 : 4 ≤ 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
      hE.isRegular.nhdSubspace Q) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) h2)
  rcases hE.commonNeighbors_eq hadj.ne with h0 | h1
  · omega
  · exact h1

/-- If $Q \in \pi_P \setminus \{P\}$ in a `(6, 2, 1, 0; 2)` $q$-Deza graph, then
$\pi_P \cap \pi_Q = P Q \in \mathcal{E}$. -/
theorem nhdSubspace_inf_eq_sup_of_adj (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {P Q : Vertex (ZMod 2) W} (hne : Q ≠ P) (hQP : Q.1 ≤ hE.isRegular.nhdSubspace P) :
    hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q = P.1 ⊔ Q.1 ∧ P.1 ⊔ Q.1 ∈ E := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hadj : Adj E P Q := hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hne.symm, hQP⟩
  have hcn := ncard_commonNeighbors_eq_one_of_adj hW hE hadj
  have hqb := hE.isRegular.ncard_commonNeighbors_add_two_of_adj hadj
  rw [hcn, ZMod.card, qBinom_two_right] at hqb
  have hpow : 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
      hE.isRegular.nhdSubspace Q) = 2 ^ 2 := by
    have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
        hE.isRegular.nhdSubspace Q) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hdim : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
      hE.isRegular.nhdSubspace Q) = 2 :=
    (Nat.pow_right_inj (by decide : 1 < 2)).mp hpow
  have hle : P.1 ⊔ Q.1 ≤ hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q :=
    sup_le (le_inf (hE.isRegular.le_nhdSubspace_self P) (hE.isRegular.le_nhdSubspace_comm.mp hQP))
      (le_inf hQP (hE.isRegular.le_nhdSubspace_self Q))
  have : FiniteDimensional (ZMod 2)
      ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
    Module.finite_of_finrank_pos (by omega)
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_sup_vertex hne.symm).trans hdim.symm)).symm, hadj.sup_mem⟩

/-- Characterization of `finrank (π_P ⊓ π_Q) = 1` via having a unique point in `π_P ⊓ π_Q`. -/
theorem finrank_nhdSubspace_inf_eq_one_iff_ncard (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (P Q : Vertex (ZMod 2) W) :
    Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1 ↔
      ({X : Vertex (ZMod 2) W |
        X.1 ≤ hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q}).ncard = 1 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  rw [ncard_vertex_le, ZMod.card, qBinom_two_right]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hpow : 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
      hE.isRegular.nhdSubspace Q) = 2 ^ 1 := by
    have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
        hE.isRegular.nhdSubspace Q) := Nat.one_le_pow _ 2 (by decide)
    omega
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp hpow

private lemma not_le_nhdSubspace_finrank_inf_one_iff_cn (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (P Q : Vertex (ZMod 2) W)
    (hQ : ¬ Q.1 ≤ hE.isRegular.nhdSubspace P) :
    Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1 ↔
      ((simpleGraph E).commonNeighbors P Q).ncard = 1 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hne : P ≠ Q := fun h ↦ hQ (h ▸ hE.isRegular.le_nhdSubspace_self P)
  have hnadj : ¬ Adj E P Q := fun hadj ↦
    hQ (hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mp hadj).2
  rw [hE.isRegular.ncard_commonNeighbors_of_not_adj hne hnadj, ZMod.card, qBinom_two_right]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have hge : 1 ≤ 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
      hE.isRegular.nhdSubspace Q) := Nat.one_le_pow _ 2 (by decide)
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega : 2 ^ _ = 2 ^ 1)

/-- For every point `P` of a `(6, 2, 1, 0; 2)` $q$-Deza graph, there are `24` points
$Q \notin \pi_P$ such that $\dim(\pi_P \cap \pi_Q) = 1$. -/
theorem ncard_not_le_nhdSubspace_finrank_inf_one (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (P : Vertex (ZMod 2) W) :
    ({Q : Vertex (ZMod 2) W | ¬ Q.1 ≤ hE.isRegular.nhdSubspace P ∧
      Module.finrank (ZMod 2)
        ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1}).ncard = 24 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have htot : qDezaCommonNeighborCount E P 1 = 30 := by
    rw [hE.qDezaCommonNeighborCount_hi_eq (by decide) P, ZMod.card, hW]
    decide
  rw [qDezaCommonNeighborCount_def] at htot
  let A : Set (Vertex (ZMod 2) W) := {Q | Q ≠ P ∧ Q.1 ≤ hE.isRegular.nhdSubspace P}
  let B : Set (Vertex (ZMod 2) W) := {Q | ¬ Q.1 ≤ hE.isRegular.nhdSubspace P ∧
    Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) = 1}
  have hunion : {Q : Vertex (ZMod 2) W |
      Q ≠ P ∧ ((simpleGraph E).commonNeighbors P Q).ncard = 1} = A ∪ B := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    constructor
    · rintro ⟨hne, hcn⟩
      by_cases hQ : Q.1 ≤ hE.isRegular.nhdSubspace P
      · exact Or.inl ⟨hne, hQ⟩
      · exact Or.inr ⟨hQ, (not_le_nhdSubspace_finrank_inf_one_iff_cn hW hE P Q hQ).mpr hcn⟩
    · rintro (⟨hne, hQ⟩ | ⟨hQ, hdim⟩)
      · exact ⟨hne, ncard_commonNeighbors_eq_one_of_adj hW hE
          (hE.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hne.symm, hQ⟩)⟩
      · exact ⟨fun h ↦ hQ (h ▸ hE.isRegular.le_nhdSubspace_self P),
          (not_le_nhdSubspace_finrank_inf_one_iff_cn hW hE P Q hQ).mp hdim⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun Q hA hB ↦ hB.1 hA.2
  have hAcard : A.ncard = 6 := by
    have hsub : ({P} : Set (Vertex (ZMod 2) W)) ⊆ {Q | Q.1 ≤ hE.isRegular.nhdSubspace P} :=
      Set.singleton_subset_iff.mpr (hE.isRegular.le_nhdSubspace_self P)
    have hdiff : {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P} \ {P} = A := by
      ext Q; simp [A, and_comm]
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [hdiff, Set.ncard_singleton, ncard_vertex_le, ZMod.card,
      hE.isRegular.finrank_nhdSubspace P, qBinom_two_right] at hsum
    omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hAcard] at htot
  change B.ncard = 24
  omega

/-- For every point `P` of a `(6, 2, 1, 0; 2)` $q$-Deza graph, there are `32` points $Q$ such
that $\pi_P \cap \pi_Q = \bot$ (all necessarily satisfying $Q \notin \pi_P$). -/
theorem ncard_not_le_nhdSubspace_inf_bot (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) (P : Vertex (ZMod 2) W) :
    ({Q : Vertex (ZMod 2) W |
      hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q = ⊥}).ncard = 32 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have htot : qDezaCommonNeighborCount E P 0 = 32 := by
    rw [hE.qDezaCommonNeighborCount_lo_eq (by decide) P, ZMod.card, hW]
    decide
  rw [qDezaCommonNeighborCount_def] at htot
  have heq : {Q : Vertex (ZMod 2) W |
      hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q = ⊥} =
      {Q : Vertex (ZMod 2) W | Q ≠ P ∧ ((simpleGraph E).commonNeighbors P Q).ncard = 0} := by
    ext Q
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hbot
      have hne : Q ≠ P := fun h ↦ by
        rw [h, inf_idem] at hbot
        have := hE.isRegular.finrank_nhdSubspace P
        rw [hbot, finrank_bot] at this; omega
      have hnadj : ¬ Adj E P Q := fun hadj ↦ by
        have h2 := hE.isRegular.two_le_finrank_nhdSubspace_inf_of_adj hadj
        rw [hbot, finrank_bot] at h2; omega
      rw [hE.isRegular.ncard_commonNeighbors_of_not_adj hne.symm hnadj, hbot, finrank_bot,
        ZMod.card, qBinom_two_right]
      exact ⟨hne, rfl⟩
    · rintro ⟨hne, hcn⟩
      have hnadj : ¬ Adj E P Q := fun hadj ↦ by
        have := ncard_commonNeighbors_eq_one_of_adj hW hE hadj; omega
      rw [hE.isRegular.ncard_commonNeighbors_of_not_adj hne.symm hnadj, ZMod.card,
        qBinom_two_right] at hcn
      have hpow : 2 ^ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
          hE.isRegular.nhdSubspace Q) = 2 ^ 0 := by
        have hge := Nat.one_le_pow (Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓
          hE.isRegular.nhdSubspace Q)) 2 (by decide)
        omega
      have h0 := (Nat.pow_right_inj (by decide : 1 < 2)).mp hpow
      have : FiniteDimensional (ZMod 2)
          ↥(hE.isRegular.nhdSubspace P ⊓ hE.isRegular.nhdSubspace Q) :=
        Submodule.finiteDimensional_inf_left _ _
      exact Submodule.finrank_eq_zero.mp h0
  rw [heq]; exact htot

end GeneralSixTwoOneZero

section HyperplaneSection

/-- The set $\mathcal{E}_H$ of lines of $\mathcal{E}$ contained in a subspace $H$. -/
def hyperplaneLines {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (E : Set (Submodule K W)) (H : Submodule K W) : Set (Submodule K W) :=
  {e ∈ E | e ≤ H}

lemma hyperplaneLines_def {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (E : Set (Submodule K W)) (H : Submodule K W) :
    hyperplaneLines E H = {e ∈ E | e ≤ H} := by
  unfold hyperplaneLines; rfl

@[simp, grind =]
lemma mem_hyperplaneLines_iff {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} {H e : Submodule K W} :
    e ∈ hyperplaneLines E H ↔ e ∈ E ∧ e ≤ H := by
  unfold hyperplaneLines; rfl

/-- The set $\mathcal{S}_H$ of points whose closed neighborhood subspace lies in $H$. -/
def hyperplaneSpecialPts {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k) (H : Submodule K W) :
    Set (Vertex K W) :=
  {P : Vertex K W | hreg.nhdSubspace P ≤ H}

lemma hyperplaneSpecialPts_def {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k) (H : Submodule K W) :
    hyperplaneSpecialPts hreg H = {P : Vertex K W | hreg.nhdSubspace P ≤ H} := by
  unfold hyperplaneSpecialPts; rfl

@[simp, grind =]
lemma mem_hyperplaneSpecialPts_iff {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {E : Set (Submodule K W)} {k : ℕ} {hreg : IsRegular E k} {H : Submodule K W}
    {P : Vertex K W} :
    P ∈ hyperplaneSpecialPts hreg H ↔ hreg.nhdSubspace P ≤ H := by
  unfold hyperplaneSpecialPts; rfl

/-- The pulled-back line set of $\mathcal{E}_H$ inside a subspace $H \le W$. -/
def comapLines {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (E : Set (Submodule K W)) : Set (Submodule K H) :=
  {e : Submodule K H | e.map H.subtype ∈ hyperplaneLines E H}

lemma comapLines_def {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (E : Set (Submodule K W)) :
    comapLines H E = {e : Submodule K H | e.map H.subtype ∈ hyperplaneLines E H} := by
  unfold comapLines; rfl

@[simp, grind =]
lemma mem_comapLines_iff {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {H : Submodule K W} {E : Set (Submodule K W)} {e : Submodule K H} :
    e ∈ comapLines H E ↔ e.map H.subtype ∈ E := by
  unfold comapLines
  rw [Set.mem_ofPred_eq, mem_hyperplaneLines_iff, and_iff_left (Submodule.map_subtype_le H e)]

/-- Pulling back a subspace graph to a subspace $H \le W$ yields a subspace graph on $H$. -/
theorem isSubspaceGraph_comapLines {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    {H : Submodule K W} {E : Set (Submodule K W)} (hE : IsSubspaceGraph E) :
    IsSubspaceGraph (comapLines H E) := isSubspaceGraph_iff.mpr fun e he ↦ by
  rw [mem_comapLines_iff] at he
  rw [(Submodule.equivMapOfInjective H.subtype H.injective_subtype e).finrank_eq]
  exact hE.finrank_eq he

/-- Lifting a vertex of $H$ to a vertex of $W$. -/
def liftVertex {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (P : Vertex K H) : Vertex K W :=
  ⟨P.1.map H.subtype,
    (Submodule.equivMapOfInjective H.subtype H.injective_subtype _).symm.finrank_eq.trans P.2⟩

lemma liftVertex_def {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (P : Vertex K H) :
    (liftVertex H P : Submodule K W) = P.1.map H.subtype := by
  unfold liftVertex; rfl

@[simp, grind =]
lemma coe_liftVertex {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (P : Vertex K H) :
    (liftVertex H P : Submodule K W) = P.1.map H.subtype := by
  unfold liftVertex; rfl

lemma liftVertex_le {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (P : Vertex K H) : (liftVertex H P).1 ≤ H :=
  (coe_liftVertex H P) ▸ Submodule.map_subtype_le H P.1

lemma liftVertex_injective {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) : Function.Injective (liftVertex H) := fun P Q h ↦ Subtype.ext (by
  have hm : P.1.map H.subtype = Q.1.map H.subtype := by
    simpa [coe_liftVertex] using congrArg Subtype.val h
  simpa [Submodule.comap_map_eq_of_injective H.injective_subtype] using
    congrArg (Submodule.comap H.subtype) hm)

/-- Pulling back a vertex $P \le H$ of $W$ to a vertex of $H$. -/
def comapVertexH {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) {P : Vertex K W} (hPH : P.1 ≤ H) : Vertex K H :=
  ⟨P.1.comap H.subtype, (Submodule.comapSubtypeEquivOfLe hPH).finrank_eq.trans P.2⟩

@[simp, grind =]
lemma coe_comapVertexH {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) {P : Vertex K W} (hPH : P.1 ≤ H) :
    (comapVertexH H hPH : Submodule K H) = P.1.comap H.subtype := by
  unfold comapVertexH; rfl

@[simp, grind =]
lemma liftVertex_comapVertexH {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) {P : Vertex K W} (hPH : P.1 ≤ H) :
    liftVertex H (comapVertexH H hPH) = P := Subtype.ext (by
  rw [coe_liftVertex, coe_comapVertexH, Submodule.map_comap_subtype, inf_eq_right.mpr hPH])

@[simp, grind =]
lemma comapVertexH_liftVertex {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (P : Vertex K H) :
    comapVertexH H (liftVertex_le H P) = P := Subtype.ext (by
  rw [coe_comapVertexH, coe_liftVertex, Submodule.comap_map_eq_of_injective H.injective_subtype])

/-- The edge cardinality of `comapLines H E` equals `(hyperplaneLines E H).ncard`. -/
theorem ncard_comapLines_eq {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
    (H : Submodule K W) (E : Set (Submodule K W)) :
    (comapLines H E).ncard = (hyperplaneLines E H).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun e ↦ ⟨e.1.map H.subtype, by
        have h := e.2; rw [mem_comapLines_iff] at h
        exact mem_hyperplaneLines_iff.mpr ⟨h, Submodule.map_subtype_le H e.1⟩⟩
      invFun := fun u ↦ ⟨u.1.comap H.subtype, by
        have hu := mem_hyperplaneLines_iff.mp u.2
        rw [mem_comapLines_iff, Submodule.map_comap_subtype, inf_eq_right.mpr hu.2]
        exact hu.1⟩
      left_inv := fun e ↦ Subtype.ext (Submodule.comap_map_eq_of_injective H.injective_subtype e.1)
      right_inv := fun u ↦ Subtype.ext (by
        have hu := mem_hyperplaneLines_iff.mp u.2
        dsimp; rw [Submodule.map_comap_subtype, inf_eq_right.mpr hu.2]) }

section LemmaL1

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

private lemma finrank_inter_hyperplane_eq_one (hW : Module.finrank (ZMod 2) W = 6)
    {H e : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    (he : Module.finrank (ZMod 2) e = 2) (hne : ¬ e ≤ H) :
    Module.finrank (ZMod 2) ↥(e ⊓ H) = 1 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hlt : H < e ⊔ H := lt_of_le_of_ne le_sup_right fun h ↦ hne (h ▸ le_sup_left)
  have hlt_dim : Module.finrank (ZMod 2) H < Module.finrank (ZMod 2) ↥(e ⊔ H) :=
    Submodule.finrank_strictMono hlt
  have hle_dim : Module.finrank (ZMod 2) ↥(e ⊔ H) ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_le _
  have hsup : Module.finrank (ZMod 2) ↥(e ⊔ H) = 6 := by omega
  have hid := Submodule.finrank_sup_add_finrank_inf_eq e H
  omega

/-- Every point of $\mathcal{S}_H$ lies in $H$. -/
theorem hyperplaneSpecialPts_subset_le {E : Set (Submodule (ZMod 2) W)} {k : ℕ}
    {hreg : IsRegular E k} {H : Submodule (ZMod 2) W} {P : Vertex (ZMod 2) W}
    (hP : P ∈ hyperplaneSpecialPts hreg H) : P.1 ≤ H :=
  (hreg.le_nhdSubspace_self P).trans (mem_hyperplaneSpecialPts_iff.mp hP)

/-- **Lemma `\ref{l1}` (part 1)**: for any hyperplane $H$ of $\mathrm{PG}(5, 2)$,
$|\mathcal{E}_H| = 15$. -/
theorem ncard_hyperplaneLines (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5) :
    (hyperplaneLines E H).ncard = 15 := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  cases nonempty_fintype W
  let Ps : Finset (Vertex (ZMod 2) W) := Finset.univ.filter (fun P ↦ P.1 ≤ H)
  let Ef : Finset (Submodule (ZMod 2) W) := (Set.toFinite E).toFinset
  have hPs_card : Ps.card = 31 := by
    rw [← Set.ncard_coe_finset, show (Ps : Set (Vertex (ZMod 2) W)) =
        {P : Vertex (ZMod 2) W | P.1 ≤ H} from by ext; simp [Ps], ncard_vertex_le,
      ZMod.card, hH, qBinom_two_right]
    decide
  have hEf_card : Ef.card = 63 := by
    rw [← Set.ncard_coe_finset, (Set.toFinite E).coe_toFinset]
    exact ncard_edges_of_isQDeza_six hW hE
  have hlhs : ∑ P ∈ Ps, (Ef.filter (fun e ↦ P.1 ≤ e)).card = 3 * 31 := by
    have hinner : ∀ P ∈ Ps, (Ef.filter (fun e ↦ P.1 ≤ e)).card = 3 := fun P _ ↦ by
      rw [← Set.ncard_coe_finset, show ((Ef.filter (fun e ↦ P.1 ≤ e) :
          Finset (Submodule (ZMod 2) W)) : Set (Submodule (ZMod 2) W)) = {e ∈ E | P.1 ≤ e} from by
        ext e; simp [Ef]]
      exact ncard_lines_through_of_isQDeza_six hW hE P
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hPs_card, mul_comm]
  have hEH : (Ef.filter (fun e ↦ e ≤ H)).card = (hyperplaneLines E H).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [Ef]
  have hrhs : ∑ e ∈ Ef, (Ps.filter (fun P ↦ P.1 ≤ e)).card =
      3 * (hyperplaneLines E H).ncard + (63 - (hyperplaneLines E H).ncard) := by
    rw [← Finset.sum_filter_add_sum_filter_not Ef (fun e ↦ e ≤ H)]
    have h1 : ∑ e ∈ Ef.filter (fun e ↦ e ≤ H), (Ps.filter (fun P ↦ P.1 ≤ e)).card =
        3 * (hyperplaneLines E H).ncard := by
      have hin : ∀ e ∈ Ef.filter (fun e ↦ e ≤ H), (Ps.filter (fun P ↦ P.1 ≤ e)).card = 3 := by
        intro e he
        rw [Finset.mem_filter] at he
        have heE : e ∈ E := (Set.toFinite E).mem_toFinset.mp he.1
        rw [← Set.ncard_coe_finset, show ((Ps.filter (fun P ↦ P.1 ≤ e) :
            Finset (Vertex (ZMod 2) W)) : Set (Vertex (ZMod 2) W)) =
            {P : Vertex (ZMod 2) W | P.1 ≤ e} from by
          ext P; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq, Ps]; exact ⟨And.right, fun h ↦ ⟨h.trans he.2, h⟩⟩]
        exact ncard_vertex_finrank_two (hE.isSubspaceGraph.finrank_eq heE)
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hEH, mul_comm]
    have h2 : ∑ e ∈ Ef.filter (fun e ↦ ¬ e ≤ H), (Ps.filter (fun P ↦ P.1 ≤ e)).card =
        63 - (hyperplaneLines E H).ncard := by
      have hin : ∀ e ∈ Ef.filter (fun e ↦ ¬ e ≤ H), (Ps.filter (fun P ↦ P.1 ≤ e)).card = 1 := by
        intro e he
        rw [Finset.mem_filter] at he
        have heE : e ∈ E := (Set.toFinite E).mem_toFinset.mp he.1
        have he2 := hE.isSubspaceGraph.finrank_eq heE
        have hdim1 := finrank_inter_hyperplane_eq_one hW hH he2 he.2
        have : FiniteDimensional (ZMod 2) ↥(e ⊓ H) := Module.finite_of_finrank_pos (by omega)
        rw [← Set.ncard_coe_finset, show ((Ps.filter (fun P ↦ P.1 ≤ e) :
            Finset (Vertex (ZMod 2) W)) : Set (Vertex (ZMod 2) W)) =
            {P : Vertex (ZMod 2) W | P.1 ≤ e ⊓ H} from by
          ext P; simp [Ps, le_inf_iff, and_comm], ncard_vertex_le, ZMod.card, hdim1,
          qBinom_two_right]
        decide
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ef) (p := fun e ↦ e ≤ H)
      rw [hEf_card, hEH] at hsplit
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    rw [h1, h2]
  have hdc := double_count_pt_line Ps Ef
  rw [hlhs, hrhs] at hdc
  have hle : (hyperplaneLines E H).ncard ≤ 63 := by
    rw [← hEH, ← hEf_card]; exact Finset.card_filter_le _ _
  omega

/-- **Lemma `\ref{l1}` (part 2)**: through any point $P \in H$ there pass `1` or `3` lines of
$\mathcal{E}_H$, and there pass `3` iff $P \in \mathcal{S}_H$. -/
theorem ncard_hyperplaneLines_through_eq_three_iff (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W} (hPH : P.1 ≤ H) :
    ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard = 3 ↔
      P ∈ hyperplaneSpecialPts hE.isRegular H := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hset : {e ∈ hyperplaneLines E H | P.1 ≤ e} = {e : Submodule (ZMod 2) W |
      P.1 ≤ e ∧ e ≤ hE.isRegular.nhdSubspace P ⊓ H ∧
        Module.finrank (ZMod 2) e = Module.finrank (ZMod 2) P.1 + 1} := by
    ext e
    simp only [Set.mem_ofPred_eq, mem_hyperplaneLines_iff, le_inf_iff, P.2]
    refine ⟨fun ⟨⟨heE, heH⟩, hPe⟩ ↦
      ⟨hPe, ⟨le_nhdSubspace_of_mem_of_le hE.isRegular heE hPe, heH⟩,
        hE.isSubspaceGraph.finrank_eq heE⟩,
      fun ⟨hPe, ⟨heP, heH⟩, he2⟩ ↦
        ⟨⟨(hE.isRegular.mem_iff_le_nhdSubspace he2 hPe).mpr heP, heH⟩, hPe⟩⟩
  have hle_inf : P.1 ≤ hE.isRegular.nhdSubspace P ⊓ H :=
    le_inf (hE.isRegular.le_nhdSubspace_self P) hPH
  rw [hset, Set.ncard_ofPred, Submodule.natCard_le_and_le_and_finrank_eq hle_inf 1,
    Nat.card_zmod, P.2, qBinom_two_right, mem_hyperplaneSpecialPts_iff]
  have hpi : Module.finrank (ZMod 2) (hE.isRegular.nhdSubspace P) = 3 :=
    hE.isRegular.finrank_nhdSubspace P
  have hsub_le : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) ≤ 3 := by
    simpa [hpi] using Submodule.finrank_mono
      (inf_le_left : hE.isRegular.nhdSubspace P ⊓ H ≤ hE.isRegular.nhdSubspace P)
  have hsup_le : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊔ H) ≤ 6 := by
    simpa [hW] using Submodule.finrank_le (hE.isRegular.nhdSubspace P ⊔ H)
  have hid := Submodule.finrank_sup_add_finrank_inf_eq (hE.isRegular.nhdSubspace P) H
  have hge2 : 2 ≤ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) := by omega
  have : FiniteDimensional (ZMod 2) (hE.isRegular.nhdSubspace P) :=
    Module.finite_of_finrank_pos (by rw [hpi]; decide)
  have hiff : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) = 3 ↔
      hE.isRegular.nhdSubspace P ≤ H := by
    refine ⟨fun h3 ↦ ?_, fun hle ↦ by rw [inf_eq_left.mpr hle, hpi]⟩
    exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (h3.trans hpi.symm)) ▸ inf_le_right
  rw [← hiff]
  rcases (by omega : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) = 2 ∨
      Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) = 3) with h2 | h3
  · simp [h2]
  · simp [h3]

/-- **Lemma `\ref{l1}` (degree dichotomy)**: through any point $P \in H$ there pass `1` or `3`
lines of $\mathcal{E}_H$. -/
theorem ncard_hyperplaneLines_through_eq_one_or_three (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W} (hPH : P.1 ≤ H) :
    ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard = 1 ∨
      ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard = 3 := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  by_cases hS : P ∈ hyperplaneSpecialPts hE.isRegular H
  · exact Or.inr ((ncard_hyperplaneLines_through_eq_three_iff hW hE hH hPH).mpr hS)
  · left
    have hset : {e ∈ hyperplaneLines E H | P.1 ≤ e} = {e : Submodule (ZMod 2) W |
        P.1 ≤ e ∧ e ≤ hE.isRegular.nhdSubspace P ⊓ H ∧
          Module.finrank (ZMod 2) e = Module.finrank (ZMod 2) P.1 + 1} := by
      ext e
      simp only [Set.mem_ofPred_eq, mem_hyperplaneLines_iff, le_inf_iff, P.2]
      refine ⟨fun ⟨⟨heE, heH⟩, hPe⟩ ↦
        ⟨hPe, ⟨le_nhdSubspace_of_mem_of_le hE.isRegular heE hPe, heH⟩,
          hE.isSubspaceGraph.finrank_eq heE⟩,
        fun ⟨hPe, ⟨heP, heH⟩, he2⟩ ↦
          ⟨⟨(hE.isRegular.mem_iff_le_nhdSubspace he2 hPe).mpr heP, heH⟩, hPe⟩⟩
    have hle_inf : P.1 ≤ hE.isRegular.nhdSubspace P ⊓ H :=
      le_inf (hE.isRegular.le_nhdSubspace_self P) hPH
    have hpi : Module.finrank (ZMod 2) (hE.isRegular.nhdSubspace P) = 3 :=
      hE.isRegular.finrank_nhdSubspace P
    have hlt : hE.isRegular.nhdSubspace P ⊓ H < hE.isRegular.nhdSubspace P :=
      lt_of_le_of_ne inf_le_left fun h ↦ hS (by
        rw [mem_hyperplaneSpecialPts_iff]; exact h ▸ inf_le_right)
    have : FiniteDimensional (ZMod 2) (hE.isRegular.nhdSubspace P) :=
      Module.finite_of_finrank_pos (by rw [hpi]; decide)
    have hlt_dim : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) < 3 := by
      simpa [hpi] using Submodule.finrank_strictMono hlt
    have hsup_le : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊔ H) ≤ 6 := by
      simpa [hW] using Submodule.finrank_le (hE.isRegular.nhdSubspace P ⊔ H)
    have hid := Submodule.finrank_sup_add_finrank_inf_eq (hE.isRegular.nhdSubspace P) H
    have hdim2 : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ H) = 2 := by omega
    rw [hset, Set.ncard_ofPred, Submodule.natCard_le_and_le_and_finrank_eq hle_inf 1,
      Nat.card_zmod, P.2, hdim2, qBinom_two_right]
    decide

/-- **Lemma `\ref{l1}` (part 3)**: $|\mathcal{S}_H| = 7$. -/
theorem ncard_hyperplaneSpecialPts (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5) :
    (hyperplaneSpecialPts hE.isRegular H).ncard = 7 := by
  classical
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  cases nonempty_fintype W
  let Ps : Finset (Vertex (ZMod 2) W) := Finset.univ.filter (fun P ↦ P.1 ≤ H)
  let Ls : Finset (Submodule (ZMod 2) W) := (Set.toFinite (hyperplaneLines E H)).toFinset
  have hPs_card : Ps.card = 31 := by
    rw [← Set.ncard_coe_finset, show (Ps : Set (Vertex (ZMod 2) W)) =
        {P : Vertex (ZMod 2) W | P.1 ≤ H} from by ext; simp [Ps], ncard_vertex_le,
      ZMod.card, hH, qBinom_two_right]
    decide
  have hLs_card : Ls.card = 15 := by
    rw [← Set.ncard_coe_finset, (Set.toFinite (hyperplaneLines E H)).coe_toFinset]
    exact ncard_hyperplaneLines hW hE hH
  have hrhs : ∑ e ∈ Ls, (Ps.filter (fun P ↦ P.1 ≤ e)).card = 3 * 15 := by
    have hin : ∀ e ∈ Ls, (Ps.filter (fun P ↦ P.1 ≤ e)).card = 3 := fun e he ↦ by
      have heEH : e ∈ hyperplaneLines E H :=
        (Set.toFinite (hyperplaneLines E H)).mem_toFinset.mp he
      rw [← Set.ncard_coe_finset, show ((Ps.filter (fun P ↦ P.1 ≤ e) :
          Finset (Vertex (ZMod 2) W)) : Set (Vertex (ZMod 2) W)) =
          {P : Vertex (ZMod 2) W | P.1 ≤ e} from by
        ext P; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, Ps]; exact ⟨And.right, fun h ↦ ⟨h.trans heEH.2, h⟩⟩]
      exact ncard_vertex_finrank_two (hE.isSubspaceGraph.finrank_eq heEH.1)
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hLs_card, mul_comm]
  have hSH_card : (Ps.filter (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)).card =
      (hyperplaneSpecialPts hE.isRegular H).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext P
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Ps]
    exact ⟨And.right, fun h ↦ ⟨hyperplaneSpecialPts_subset_le h, h⟩⟩
  have hlhs : ∑ P ∈ Ps, (Ls.filter (fun e ↦ P.1 ≤ e)).card =
      3 * (hyperplaneSpecialPts hE.isRegular H).ncard +
        (31 - (hyperplaneSpecialPts hE.isRegular H).ncard) := by
    rw [← Finset.sum_filter_add_sum_filter_not Ps (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)]
    have hdeg : ∀ P : Vertex (ZMod 2) W, (Ls.filter (fun e ↦ P.1 ≤ e)).card =
        ({e ∈ hyperplaneLines E H | P.1 ≤ e}).ncard := fun P ↦ by
      rw [← Set.ncard_coe_finset]
      congr 1; ext e; simp [Ls]
    have h1 : ∑ P ∈ Ps.filter (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H),
        (Ls.filter (fun e ↦ P.1 ≤ e)).card =
        3 * (hyperplaneSpecialPts hE.isRegular H).ncard := by
      have hin : ∀ P ∈ Ps.filter (fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H),
          (Ls.filter (fun e ↦ P.1 ≤ e)).card = 3 := fun P hP ↦ by
        rw [Finset.mem_filter] at hP
        have hPH : P.1 ≤ H := (Finset.mem_filter.mp hP.1).2
        rw [hdeg P]
        exact (ncard_hyperplaneLines_through_eq_three_iff hW hE hH hPH).mpr hP.2
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hSH_card, mul_comm]
    have h2 : ∑ P ∈ Ps.filter (fun P ↦ P ∉ hyperplaneSpecialPts hE.isRegular H),
        (Ls.filter (fun e ↦ P.1 ≤ e)).card =
        31 - (hyperplaneSpecialPts hE.isRegular H).ncard := by
      have hin : ∀ P ∈ Ps.filter (fun P ↦ P ∉ hyperplaneSpecialPts hE.isRegular H),
          (Ls.filter (fun e ↦ P.1 ≤ e)).card = 1 := fun P hP ↦ by
        rw [Finset.mem_filter] at hP
        have hPH : P.1 ≤ H := (Finset.mem_filter.mp hP.1).2
        rw [hdeg P]
        rcases ncard_hyperplaneLines_through_eq_one_or_three hW hE hH hPH with h | h
        · exact h
        · exact absurd ((ncard_hyperplaneLines_through_eq_three_iff hW hE hH hPH).mp h) hP.2
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ps)
        (p := fun P ↦ P ∈ hyperplaneSpecialPts hE.isRegular H)
      rw [hPs_card, hSH_card] at hsplit
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    rw [h1, h2]
  have hdc := double_count_pt_line Ps Ls
  rw [hlhs, hrhs] at hdc
  have hle : (hyperplaneSpecialPts hE.isRegular H).ncard ≤ 31 := by
    rw [← hSH_card, ← hPs_card]; exact Finset.card_filter_le _ _
  omega

/-- If $\mathcal{S}_H \subseteq \pi_P$ for some $P \in \mathcal{S}_H$, then equality holds. -/
theorem hyperplaneSpecialPts_eq_nhdSubspace_of_subset (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    {H : Submodule (ZMod 2) W} (hH : Module.finrank (ZMod 2) H = 5)
    {P : Vertex (ZMod 2) W}
    (hsub : hyperplaneSpecialPts hE.isRegular H ⊆
      {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    hyperplaneSpecialPts hE.isRegular H =
      {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P} := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have : Finite W := Module.finite_of_finite (ZMod 2)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [ncard_hyperplaneSpecialPts hW hE hH, ncard_vertex_le, ZMod.card,
    hE.isRegular.finrank_nhdSubspace P, qBinom_two_right]
  decide

end LemmaL1

end HyperplaneSection

end Papers.arxiv_2405_13230
