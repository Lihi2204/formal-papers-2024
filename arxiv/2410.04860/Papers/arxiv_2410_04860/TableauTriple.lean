module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.TableauDefs

/-!
# Subshape-Chain Triple Bijection for Set-Valued Tableaux

This module proves the compatible subshape-chain triple bijection for set-valued standard Young
tableaux (`SetValuedSYT.tripleEquiv`) and establishes a counterexample to the unconstrained
formulation on shape $(2, 1)$ at $k = 1$:
1. `Papers.arxiv_2410_04860.SetValuedSYTTriple μ k` and
   `Papers.arxiv_2410_04860.SetValuedSYT.tripleEquiv`: bijection between `SetValuedSYT μ k` and
   compatible triples `(base, subshapes, corners)` where each `subshapes i` is nonempty,
   `subshapes i ≤ μ`, `corners i` is a corner of `subshapes i`, and `subshapes i` consists of the
   smallest `|(subshapes i).cells|` cells of `base`.
2. `Papers.arxiv_2410_04860.UnconstrainedSVSYTTriple`: on $\lambda = (2, 1)$ at $k = 1$,
   `card_setValuedSYT_twoRow_two_one_one` gives $8$ while
   `card_unconstrainedSVSYTTriple_twoRow_two_one_one` gives $10$, yielding
   `isEmpty_equiv_unconstrainedSVSYTTriple_twoRow_two_one_one`.

## Main declarations

- `Papers.arxiv_2410_04860.SetValuedSYTTriple`,
  `Papers.arxiv_2410_04860.SetValuedSYT.tripleEquiv`.
- `Papers.arxiv_2410_04860.UnconstrainedSVSYTTriple`,
  `Papers.arxiv_2410_04860.card_setValuedSYT_twoRow_two_one_one`,
  `Papers.arxiv_2410_04860.card_unconstrainedSVSYTTriple_twoRow_two_one_one`,
  `Papers.arxiv_2410_04860.isEmpty_equiv_unconstrainedSVSYTTriple_twoRow_two_one_one`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines 102–110, and
`\label{Set_Valued_Lin_Bijection}`, lines 783–801).

## Formalization Notes

In `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines
102–110), the introductory triple statement omits the compatibility
requirement that each subshape $\lambda_i$ consists of the cells where $S^*$ takes its smallest
$|\lambda_i|$ values (which is stated explicitly in `\label{Set_Valued_Lin_Bijection}`, line 784).
For $\lambda = (2, 1)$ and $k = 1$, there are $8$ set-valued standard Young tableaux but $10$
unconstrained triples (`isEmpty_equiv_unconstrainedSVSYTTriple_twoRow_two_one_one`);
`SetValuedSYT.tripleEquiv` proves the compatible bijection.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-- Compatible subshape-chain triple `(S*, λ_1 ≤ ... ≤ λ_k ≤ μ, u_1, ..., u_k)` for
`SetValuedSYT μ k`: every `subshapes i` is a nonempty subshape of `μ` equal to
`initialSubshape base (subshapes i).card`, and `corners i` is a corner of `subshapes i`. -/
@[ext]
structure SetValuedSYTTriple (μ : YoungDiagram) (k : ℕ) where
  /-- The underlying standard Young tableau $S^*$ of shape $\mu$. -/
  base : StandardYoungTableau μ
  /-- Weakly increasing chain $\lambda_1 \le \dots \le \lambda_k \le \mu$ of subshapes. -/
  subshapes : Fin k → YoungDiagram
  /-- Each $\lambda_i$ is nonempty. -/
  subshapes_pos : ∀ i : Fin k, 0 < (subshapes i).card
  /-- Each $\lambda_i$ is contained in $\mu$. -/
  subshapes_le : ∀ i : Fin k, subshapes i ≤ μ
  /-- The subshape chain is weakly increasing. -/
  subshapes_mono : Monotone subshapes
  /-- Compatibility condition: $\lambda_i$ consists of the smallest $|\lambda_i|$ cells of
  $S^*$. -/
  subshapes_compat : ∀ i : Fin k, subshapes i = initialSubshape base (subshapes i).card
  /-- The corner cells $u_i \in \mathrm{corners}(\lambda_i)$. -/
  corners : Fin k → ℕ × ℕ
  /-- Each $u_i$ is a corner of $\lambda_i$. -/
  corners_isCorner : ∀ i : Fin k, YoungDiagram.IsCorner (subshapes i) (corners i)

namespace SetValuedSYTTriple

/-- `SetValuedSYTTriple μ k` is finite for every Young diagram $\mu$ and $k \in \mathbb{N}$. -/
noncomputable instance instFintype (μ : YoungDiagram) (k : ℕ) :
    Fintype (SetValuedSYTTriple μ k) := by
  classical
  have hfin : Finite (Set.Iic μ) := (YoungDiagram.finite_Iic μ).to_subtype
  let instIic : Fintype (Set.Iic μ) := Fintype.ofFinite (Set.Iic μ)
  let instPiIic : Fintype (Fin k → Set.Iic μ) := @Pi.instFintype _ _ _ _ (fun _ ↦ instIic)
  let instProd : Fintype (StandardYoungTableau μ × (Fin k → Set.Iic μ) × (Fin k → ↥μ.cells)) :=
    @instFintypeProd _ _ _ (@instFintypeProd _ _ instPiIic _)
  refine @Fintype.ofInjective _ _ instProd
    (fun Y : SetValuedSYTTriple μ k ↦
      (Y.base,
       (fun i : Fin k ↦ (⟨Y.subshapes i, Set.mem_Iic.mpr (Y.subshapes_le i)⟩ : Set.Iic μ)),
       (fun i : Fin k ↦ (⟨Y.corners i, Y.subshapes_le i (Y.corners_isCorner i).mem⟩ : ↥μ.cells))))
    ?_
  intro X Y h
  rcases Prod.mk.inj h with ⟨hb, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hs, hc⟩
  ext1
  · exact hb
  · funext i
    exact congrArg Subtype.val (congrFun hs i)
  · funext i
    exact congrArg Subtype.val (congrFun hc i)

end SetValuedSYTTriple

namespace SetValuedSYT

private lemma maximal_iff_isCorner_initialSubshape {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {t : ℕ} (c : ↥μ.cells) :
    Maximal (fun d : ↥μ.cells ↦ (T d).val < t) c ↔
      YoungDiagram.IsCorner (initialSubshape T t) c.1 := by
  constructor
  · rintro ⟨hc_lt, hmax⟩
    refine (YoungDiagram.isCorner_def _ _).mpr ⟨(mem_initialSubshape T t c.2).mpr hc_lt, ?_, ?_⟩
    · intro hright
      have hmem_r : (c.1.1, c.1.2 + 1) ∈ μ := initialSubshape_le T t hright
      have hr_lt : (T ⟨(c.1.1, c.1.2 + 1), hmem_r⟩).val < t :=
        (mem_initialSubshape T t hmem_r).mp hright
      have hle := hmax hr_lt (show c ≤ ⟨(c.1.1, c.1.2 + 1), hmem_r⟩ from ⟨le_rfl, Nat.le_succ _⟩)
      have hcol : c.1.2 + 1 ≤ c.1.2 := hle.2
      omega
    · intro hbelow
      have hmem_b : (c.1.1 + 1, c.1.2) ∈ μ := initialSubshape_le T t hbelow
      have hb_lt : (T ⟨(c.1.1 + 1, c.1.2), hmem_b⟩).val < t :=
        (mem_initialSubshape T t hmem_b).mp hbelow
      have hle := hmax hb_lt (show c ≤ ⟨(c.1.1 + 1, c.1.2), hmem_b⟩ from ⟨Nat.le_succ _, le_rfl⟩)
      have hrow : c.1.1 + 1 ≤ c.1.1 := hle.1
      omega
  · intro hcor
    have hc_mem : c.1 ∈ initialSubshape T t := hcor.mem
    have hc_lt : (T c).val < t := (mem_initialSubshape T t c.2).mp hc_mem
    refine ⟨hc_lt, fun d hd_lt hcd ↦ ?_⟩
    have hd_sub : d.1 ∈ initialSubshape T t := (mem_initialSubshape T t d.2).mpr hd_lt
    have heq : d.1 = c.1 := hcor.eq_of_le hd_sub hcd
    exact le_of_eq (Subtype.ext heq)

private def tripleOfLinTriple {μ : YoungDiagram} {k : ℕ}
    (X : SetValuedLinTriple ↥μ.cells μ.card k) : SetValuedSYTTriple μ k :=
  let T' : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells :=
    (finCongr (card_cells_eq μ)).trans X.linExt
  let base := linearExtensionToStandard T'
    (by
      refine Equiv.isLinearExtension_iff_strictMono_symm.mpr fun c d hcd ↦ ?_
      have h := X.isLinearExtension.symm_lt_of_lt hcd
      change (T'.symm c).val < (T'.symm d).val
      simpa only [T', Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using
        Fin.lt_def.mp h)
  have hbase : ∀ (i : Fin k) (c : ↥μ.cells),
      (base c).val < X.thresholds i ↔ (X.linExt.symm c).val < X.thresholds i := fun _ _ ↦ by
    simp only [base, T', linearExtensionToStandard_apply, Equiv.symm_trans_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast]
  have hcard_sub : ∀ i : Fin k, (initialSubshape base (X.thresholds i)).card = X.thresholds i :=
    fun i ↦ card_initialSubshape base (X.thresholds_le i)
  { base := base
    subshapes := fun i ↦ initialSubshape base (X.thresholds i)
    subshapes_pos := fun i ↦ by
      rw [hcard_sub i]
      exact X.thresholds_pos i
    subshapes_le := fun i ↦ initialSubshape_le base (X.thresholds i)
    subshapes_mono := fun i j hij ↦ initialSubshape_mono base (X.thresholds_mono hij)
    subshapes_compat := fun i ↦ by rw [hcard_sub i]
    corners := fun i ↦ (X.cells i).1
    corners_isCorner := fun i ↦ by
      have hm : Maximal (fun d : ↥μ.cells ↦ (base d).val < X.thresholds i) (X.cells i) := by
        simpa only [hbase i] using X.cells_maximal i
      exact (maximal_iff_isCorner_initialSubshape base (X.cells i)).mp hm }

private def linTripleOfTriple {μ : YoungDiagram} {k : ℕ}
    (Y : SetValuedSYTTriple μ k) : SetValuedLinTriple ↥μ.cells μ.card k :=
  { linExt := Y.base.toTableau.symm
    isLinearExtension := by
      refine Equiv.isLinearExtension_iff_strictMono_symm.mpr fun c d hcd ↦ ?_
      have h := (standard_to_isLinearExtension Y.base).symm_lt_of_lt hcd
      change (Y.base.toTableau c).val < (Y.base.toTableau d).val
      change (((finCongr (card_cells_eq μ)).trans Y.base.toTableau.symm).symm c).val <
        (((finCongr (card_cells_eq μ)).trans Y.base.toTableau.symm).symm d).val at h
      simpa only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
        Fin.val_cast] using h
    thresholds := fun i ↦ (Y.subshapes i).card
    thresholds_pos := Y.subshapes_pos
    thresholds_le := fun i ↦ Finset.card_le_card (Y.subshapes_le i)
    thresholds_mono := fun i j hij ↦ Finset.card_le_card (Y.subshapes_mono hij)
    cells := fun i ↦ ⟨Y.corners i, Y.subshapes_le i (Y.corners_isCorner i).mem⟩
    cells_maximal := fun i ↦ by
      have hcor : YoungDiagram.IsCorner (initialSubshape Y.base (Y.subshapes i).card)
          (Y.corners i) := by
        rw [← Y.subshapes_compat i]
        exact Y.corners_isCorner i
      exact (maximal_iff_isCorner_initialSubshape Y.base
        ⟨Y.corners i, Y.subshapes_le i (Y.corners_isCorner i).mem⟩).mpr hcor }

/-- Canonical bijection between `SetValuedSYT μ k` and compatible subshape-chain triples
`SetValuedSYTTriple μ k`. -/
noncomputable def tripleEquiv (μ : YoungDiagram) (k : ℕ) :
    SetValuedSYT μ k ≃ SetValuedSYTTriple μ k :=
  let hcard : Fintype.card ↥μ.cells = μ.card := card_cells_eq μ
  let eLin := SetValuedLinearExtension.tripleEquiv hcard k
  { toFun := fun S ↦ tripleOfLinTriple (eLin S)
    invFun := fun Y ↦ eLin.symm (linTripleOfTriple Y)
    left_inv := fun S ↦ by
      dsimp only
      have hlin : linTripleOfTriple (tripleOfLinTriple (eLin S)) = eLin S := by
        set X1 := eLin S
        ext1
        · ext r
          · change ((tripleOfLinTriple X1).base.toTableau.symm r).1.1 = (X1.linExt r).1.1
            simp [tripleOfLinTriple]
          · change ((tripleOfLinTriple X1).base.toTableau.symm r).1.2 = (X1.linExt r).1.2
            simp [tripleOfLinTriple]
        · funext i
          exact card_initialSubshape _ (X1.thresholds_le i)
        · funext i
          rfl
      rw [hlin]
      exact eLin.left_inv S
    right_inv := fun Y ↦ by
      dsimp only
      have hR := eLin.right_inv (linTripleOfTriple Y)
      have hR' : eLin (eLin.symm (linTripleOfTriple Y)) = linTripleOfTriple Y := hR
      rw [hR']
      have hbase_eq : (tripleOfLinTriple (linTripleOfTriple Y)).base = Y.base := by
        ext c
        simp [tripleOfLinTriple, linTripleOfTriple, StandardYoungTableau.toTableau_apply]
      ext1
      · exact hbase_eq
      · funext i
        change initialSubshape (tripleOfLinTriple (linTripleOfTriple Y)).base
            (Y.subshapes i).card = Y.subshapes i
        rw [hbase_eq, ← Y.subshapes_compat i]
      · funext i
        rfl }

@[simp]
theorem base_tripleEquiv_apply {μ : YoungDiagram} {k : ℕ}
    (S : SetValuedSYT μ k) (c : ↥μ.cells) :
    (tripleEquiv μ k S).base c =
      (SetValuedLinearExtension.tripleEquiv (card_cells_eq μ) k S).linExt.symm c := by
  ext
  simp [tripleEquiv, tripleOfLinTriple]

theorem subshapes_tripleEquiv {μ : YoungDiagram} {k : ℕ}
    (S : SetValuedSYT μ k) (i : Fin k) :
    (tripleEquiv μ k S).subshapes i =
      initialSubshape (tripleEquiv μ k S).base
        ((SetValuedLinearExtension.tripleEquiv (card_cells_eq μ) k S).thresholds i) :=
  (rfl)

@[simp]
theorem card_subshapes_tripleEquiv {μ : YoungDiagram} {k : ℕ}
    (S : SetValuedSYT μ k) (i : Fin k) :
    ((tripleEquiv μ k S).subshapes i).card =
      (SetValuedLinearExtension.tripleEquiv (card_cells_eq μ) k S).thresholds i :=
  card_initialSubshape _
    ((SetValuedLinearExtension.tripleEquiv (card_cells_eq μ) k S).thresholds_le i)

@[simp]
theorem corners_tripleEquiv {μ : YoungDiagram} {k : ℕ}
    (S : SetValuedSYT μ k) (i : Fin k) :
    (tripleEquiv μ k S).corners i =
      ((SetValuedLinearExtension.tripleEquiv (card_cells_eq μ) k S).cells i).1 :=
  (rfl)

end SetValuedSYT

/-! ### Counterexample to the unconstrained triple formulation on shape $(2, 1)$ at $k = 1$ -/

/-- Unconstrained triple structure for shape $\mu$ and $k$ extra entries, omitting the
compatibility condition `subshapes i = initialSubshape base (subshapes i).card`. -/
@[ext]
structure UnconstrainedSVSYTTriple (μ : YoungDiagram) (k : ℕ) where
  /-- A standard Young tableau $S^*$ of shape $\mu$. -/
  base : StandardYoungTableau μ
  /-- A weakly increasing chain $\lambda_1 \le \dots \le \lambda_k \le \mu$ of nonempty
  subshapes. -/
  subshapes : Fin k → YoungDiagram
  /-- Each $\lambda_i$ is nonempty. -/
  subshapes_pos : ∀ i : Fin k, 0 < (subshapes i).card
  /-- Each $\lambda_i$ is contained in $\mu$. -/
  subshapes_le : ∀ i : Fin k, subshapes i ≤ μ
  /-- The chain is weakly increasing. -/
  subshapes_mono : Monotone subshapes
  /-- A choice of corner cell $u_i \in \mathrm{corners}(\lambda_i)$ for each $i$. -/
  corners : Fin k → ℕ × ℕ
  /-- Each $u_i$ is a corner of $\lambda_i$. -/
  corners_isCorner : ∀ i : Fin k, YoungDiagram.IsCorner (subshapes i) (corners i)

namespace UnconstrainedSVSYTTriple

/-- `UnconstrainedSVSYTTriple μ k` is finite for every Young diagram $\mu$ and $k \in \mathbb{N}$.
-/
noncomputable instance instFintype (μ : YoungDiagram) (k : ℕ) :
    Fintype (UnconstrainedSVSYTTriple μ k) := by
  classical
  have hfin : Finite (Set.Iic μ) := (YoungDiagram.finite_Iic μ).to_subtype
  let instIic : Fintype (Set.Iic μ) := Fintype.ofFinite (Set.Iic μ)
  let instPiIic : Fintype (Fin k → Set.Iic μ) := @Pi.instFintype _ _ _ _ (fun _ ↦ instIic)
  let instProd : Fintype (StandardYoungTableau μ × (Fin k → Set.Iic μ) × (Fin k → ↥μ.cells)) :=
    @instFintypeProd _ _ _ (@instFintypeProd _ _ instPiIic _)
  refine @Fintype.ofInjective _ _ instProd
    (fun Y : UnconstrainedSVSYTTriple μ k ↦
      (Y.base,
       (fun i : Fin k ↦ (⟨Y.subshapes i, Set.mem_Iic.mpr (Y.subshapes_le i)⟩ : Set.Iic μ)),
       (fun i : Fin k ↦ (⟨Y.corners i, Y.subshapes_le i (Y.corners_isCorner i).mem⟩ : ↥μ.cells))))
    ?_
  intro X Y h
  rcases Prod.mk.inj h with ⟨hb, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hs, hc⟩
  ext1
  · exact hb
  · funext i
    exact congrArg Subtype.val (congrFun hs i)
  · funext i
    exact congrArg Subtype.val (congrFun hc i)

end UnconstrainedSVSYTTriple

private abbrev shapeTwoOne : YoungDiagram :=
  twoRow 2 1 (by decide)

private def twoOneNonemptySubshapes : Fin 4 → YoungDiagram
  | 0 => twoRow 1 0 (by decide)
  | 1 => twoRow 2 0 (by decide)
  | 2 => twoRow 1 1 (by decide)
  | 3 => shapeTwoOne

private lemma mem_Iic_shapeTwoOne_iff_pos (ν : YoungDiagram) (hpos : 0 < ν.card)
    (hle : ν ≤ shapeTwoOne) :
    ∃ a : Fin 4, twoOneNonemptySubshapes a = ν := by
  have h0 : (0, 0) ∈ ν := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  have hcol : ν.colLen 0 ≤ 2 := by
    have h0' : (2, 0) ∉ shapeTwoOne := by simp [shapeTwoOne]
    by_contra h
    have h2 : (2, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h)
    exact h0' (hle h2)
  have hr0 : 1 ≤ ν.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h0
  have hr0_le : ν.rowLen 0 ≤ 2 := by
    by_contra h
    have hmem : (0, 2) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hnot : (0, 2) ∉ shapeTwoOne := by simp [shapeTwoOne]
    exact hnot (hle hmem)
  have hr1_le : ν.rowLen 1 ≤ 1 := by
    by_contra h
    have hmem : (1, 1) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hnot : (1, 1) ∉ shapeTwoOne := by simp [shapeTwoOne]
    exact hnot (hle hmem)
  have hr1_anti : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by decide)
  have hν_eq : ν = twoRow (ν.rowLen 0) (ν.rowLen 1) hr1_anti := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      mem_twoRow_iff hr1_anti, YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · intro hij
      have hmem : (i, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hij
      have hi : i < 2 := lt_of_lt_of_le (ν.lt_colLen_zero_of_mem hmem) hcol
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi0 | hi1
      · have hi0' : i = 0 := by omega
        subst hi0'
        exact Or.inl ⟨rfl, hij⟩
      · subst hi1
        exact Or.inr ⟨rfl, hij⟩
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩) <;> exact hj
  have hr0_cases : ν.rowLen 0 = 1 ∨ ν.rowLen 0 = 2 := by omega
  have hr1_cases : ν.rowLen 1 = 0 ∨ ν.rowLen 1 = 1 := by omega
  rcases hr0_cases with h0' | h0' <;> rcases hr1_cases with h1' | h1'
  · exact ⟨0, by rw [hν_eq]; simp [twoOneNonemptySubshapes, h0', h1']⟩
  · exact ⟨2, by rw [hν_eq]; simp [twoOneNonemptySubshapes, h0', h1']⟩
  · exact ⟨1, by rw [hν_eq]; simp [twoOneNonemptySubshapes, h0', h1']⟩
  · exact ⟨3, by rw [hν_eq]; simp [twoOneNonemptySubshapes, h0', h1', shapeTwoOne]⟩

private lemma corners_twoOneNonemptySubshapes (a : Fin 4) :
    (YoungDiagram.corners (twoOneNonemptySubshapes a)).card = ![1, 1, 1, 2] a := by
  fin_cases a
  · have h : YoungDiagram.corners (twoOneNonemptySubshapes 0) = {(0, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, twoOneNonemptySubshapes,
        mem_twoRow_iff, Finset.mem_singleton, Prod.ext_iff]
      omega
    change (YoungDiagram.corners (twoOneNonemptySubshapes 0)).card = 1
    rw [h, Finset.card_singleton]
  · have h : YoungDiagram.corners (twoOneNonemptySubshapes 1) = {(0, 1)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, twoOneNonemptySubshapes,
        mem_twoRow_iff, Finset.mem_singleton, Prod.ext_iff]
      omega
    change (YoungDiagram.corners (twoOneNonemptySubshapes 1)).card = 1
    rw [h, Finset.card_singleton]
  · have h : YoungDiagram.corners (twoOneNonemptySubshapes 2) = {(1, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, twoOneNonemptySubshapes,
        mem_twoRow_iff, Finset.mem_singleton, Prod.ext_iff]
      omega
    change (YoungDiagram.corners (twoOneNonemptySubshapes 2)).card = 1
    rw [h, Finset.card_singleton]
  · have h : YoungDiagram.corners (twoOneNonemptySubshapes 3) = {(0, 1), (1, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, twoOneNonemptySubshapes,
        shapeTwoOne, mem_twoRow_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      omega
    change (YoungDiagram.corners (twoOneNonemptySubshapes 3)).card = 2
    rw [h, Finset.card_pair (by decide)]

private lemma card_standardYoungTableau_twoOne :
    Fintype.card (StandardYoungTableau shapeTwoOne) = 2 := by
  let T1 : StandardYoungTableau shapeTwoOne := StandardYoungTableau.rowSuperstandard shapeTwoOne
  let T2 : StandardYoungTableau shapeTwoOne := StandardYoungTableau.colSuperstandard shapeTwoOne
  have hne : T1 ≠ T2 := StandardYoungTableau.rowSuperstandard_ne_colSuperstandard
    (by simp [shapeTwoOne]) (by
      rw [colLen_zero_twoRow_of_pos (by decide) (by decide)]
      decide)
  classical
  refine Fintype.card_eq.mpr ⟨Equiv.ofBijective (fun T ↦ if T = T1 then (0 : Fin 2) else 1) ?_⟩
  refine ⟨fun A B hAB ↦ ?_, fun x ↦ ?_⟩
  · have h12 : ∀ T : StandardYoungTableau shapeTwoOne, T = T1 ∨ T = T2 := by
      intro T
      have h01_s : (T ⟨(0, 0), by simp [shapeTwoOne]⟩).val <
          (T ⟨(0, 1), by simp [shapeTwoOne]⟩).val :=
        Fin.lt_def.mp (T.row_strict (by decide : 0 < 1)
          (by simp [shapeTwoOne] : (0, 1) ∈ shapeTwoOne))
      have h10_s : (T ⟨(0, 0), by simp [shapeTwoOne]⟩).val <
          (T ⟨(1, 0), by simp [shapeTwoOne]⟩).val :=
        Fin.lt_def.mp (T.col_strict (by decide : 0 < 1)
          (by simp [shapeTwoOne] : (1, 0) ∈ shapeTwoOne))
      have hle1 : (T ⟨(0, 1), by simp [shapeTwoOne]⟩).val < 3 := by
        simpa [shapeTwoOne] using (T ⟨(0, 1), by simp [shapeTwoOne]⟩).isLt
      have hle2 : (T ⟨(1, 0), by simp [shapeTwoOne]⟩).val < 3 := by
        simpa [shapeTwoOne] using (T ⟨(1, 0), by simp [shapeTwoOne]⟩).isLt
      have hne12 : (T ⟨(0, 1), by simp [shapeTwoOne]⟩).val ≠
          (T ⟨(1, 0), by simp [shapeTwoOne]⟩).val := fun heq ↦ by
        have := T.injective (Fin.ext heq)
        simp at this
      have h0 : (T ⟨(0, 0), by simp [shapeTwoOne]⟩).val = 0 := by omega
      have h01_val : (T ⟨(0, 1), by simp [shapeTwoOne]⟩).val = 1 ∨
          (T ⟨(0, 1), by simp [shapeTwoOne]⟩).val = 2 := by omega
      rcases h01_val with h01' | h01'
      · refine Or.inl (StandardYoungTableau.ext fun ⟨⟨i, j⟩, hij⟩ ↦ Fin.ext ?_)
        have hij' := (mem_twoRow_iff (by decide)).mp hij
        rcases hij' with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
        · rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
          · have : j = 0 := by omega
            subst this; simpa [T1] using h0
          · simpa [T1] using h01'
          · omega
        · have : j = 0 := by omega
          subst this
          have h10' : (T ⟨(1, 0), by simp [shapeTwoOne]⟩).val = 2 := by omega
          simpa [T1, shapeTwoOne] using h10'
      · refine Or.inr (StandardYoungTableau.ext fun ⟨⟨i, j⟩, hij⟩ ↦ Fin.ext ?_)
        have hij' := (mem_twoRow_iff (by decide)).mp hij
        rcases hij' with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
        · rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
          · have : j = 0 := by omega
            subst this; simpa [T2] using h0
          · have ht2 : (T2 ⟨(0, 1), by simp [shapeTwoOne]⟩).val = 2 := by
              rw [StandardYoungTableau.colSuperstandard_apply_val,
                YoungDiagram.readingIndex_def]
              simp only [Prod.swap_prod_mk, Finset.sum_range_one,
                YoungDiagram.rowLen_transpose]
              rw [colLen_zero_twoRow_of_pos (by decide) (by decide)]
            omega
          · omega
        · have : j = 0 := by omega
          subst this
          have h10' : (T ⟨(1, 0), by simp [shapeTwoOne]⟩).val = 1 := by omega
          have ht2 : (T2 ⟨(1, 0), by simp [shapeTwoOne]⟩).val = 1 := by
            rw [StandardYoungTableau.colSuperstandard_apply_val, YoungDiagram.readingIndex_def]
            simp
          omega
    rcases h12 A with rfl | rfl <;> rcases h12 B with rfl | rfl
    · rfl
    · simp only [hne.symm, ↓reduceIte] at hAB
      exact absurd hAB (by decide)
    · simp only [hne.symm, ↓reduceIte] at hAB
      exact absurd hAB (by decide)
    · rfl
  · fin_cases x
    · exact ⟨T1, by simp⟩
    · exact ⟨T2, by simp [hne.symm]⟩

/-- There are exactly $8$ set-valued standard Young tableaux of shape $(2, 1)$ with $1$ extra entry
($|\mathrm{SYT}^{+1}(2, 1)| = 8$). -/
theorem card_setValuedSYT_twoRow_two_one_one :
    Fintype.card (SetValuedSYT (twoRow 2 1 (by decide)) 1) = 8 := by
  change Fintype.card (SetValuedSYT shapeTwoOne 1) = 8
  rw [Fintype.card_congr (SetValuedSYT.tripleEquiv shapeTwoOne 1)]
  let e : SetValuedSYTTriple shapeTwoOne 1 ≃
      Σ (T : StandardYoungTableau shapeTwoOne) (t : Fin 3),
        ↥(YoungDiagram.corners (initialSubshape T (t.val + 1))) :=
    { toFun := fun Y ↦
        have hpos : 0 < (Y.subshapes 0).card := Y.subshapes_pos 0
        have hle : (Y.subshapes 0).card ≤ 3 := by
          simpa [shapeTwoOne] using Finset.card_le_card (Y.subshapes_le 0)
        ⟨Y.base, ⟨(Y.subshapes 0).card - 1, by omega⟩,
          ⟨Y.corners 0, YoungDiagram.mem_corners.mpr (by
            have hm : (Y.subshapes 0).card - 1 + 1 = (Y.subshapes 0).card := by omega
            rw [hm, ← Y.subshapes_compat 0]
            exact Y.corners_isCorner 0)⟩⟩
      invFun := fun ⟨T, t, u⟩ ↦
        have ht_le : t.val + 1 ≤ shapeTwoOne.card := by
          rw [card_twoRow]
          omega
        { base := T
          subshapes := fun _ ↦ initialSubshape T (t.val + 1)
          subshapes_pos := fun _ ↦ by
            rw [card_initialSubshape T ht_le]
            omega
          subshapes_le := fun _ ↦ initialSubshape_le T _
          subshapes_mono := fun _ _ _ ↦ le_rfl
          subshapes_compat := fun _ ↦ by
            rw [card_initialSubshape T ht_le]
          corners := fun _ ↦ u.1
          corners_isCorner := fun _ ↦ YoungDiagram.mem_corners.mp u.2 }
      left_inv := fun Y ↦ by
        have hpos : 0 < (Y.subshapes 0).card := Y.subshapes_pos 0
        ext1
        · rfl
        · funext i
          fin_cases i
          change initialSubshape Y.base ((Y.subshapes 0).card - 1 + 1) = Y.subshapes 0
          rw [show (Y.subshapes 0).card - 1 + 1 = (Y.subshapes 0).card by omega,
            ← Y.subshapes_compat 0]
        · funext i
          fin_cases i
          rfl
      right_inv := fun ⟨T, t, u⟩ ↦ by
        have ht_le : t.val + 1 ≤ shapeTwoOne.card := by
          rw [card_twoRow]
          omega
        have ht_val : (initialSubshape T (t.val + 1)).card = t.val + 1 :=
          card_initialSubshape T ht_le
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext (Fin.ext (by
          change (initialSubshape T (t.val + 1)).card - 1 = t.val
          rw [ht_val]
          omega)) ?_))
        dsimp only
        have hsub : initialSubshape T ((initialSubshape T (t.val + 1)).card - 1 + 1) =
            initialSubshape T (t.val + 1) := by
          rw [ht_val]
          rfl
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hsub])).mpr rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma]
  have hsum : ∀ T : StandardYoungTableau shapeTwoOne,
      (∑ t : Fin 3, Fintype.card ↥(YoungDiagram.corners (initialSubshape T (t.val + 1)))) = 4 := by
    intro T
    have h1 : (initialSubshape T 1).card = 1 :=
      card_initialSubshape T (by simp [shapeTwoOne])
    have h2 : (initialSubshape T 2).card = 2 :=
      card_initialSubshape T (by simp [shapeTwoOne])
    have h3 : (initialSubshape T 3).card = 3 :=
      card_initialSubshape T (by simp [shapeTwoOne])
    have hc1 : (YoungDiagram.corners (initialSubshape T 1)).card = 1 := by
      obtain ⟨a, ha⟩ := mem_Iic_shapeTwoOne_iff_pos (initialSubshape T 1) (by omega)
        (initialSubshape_le T 1)
      have hcard_a : (twoOneNonemptySubshapes a).card = 1 := ha.symm ▸ h1
      fin_cases a
      · change (initialSubshape T 1).corners.card = 1
        rw [← ha]
        exact corners_twoOneNonemptySubshapes 0
      · simp [twoOneNonemptySubshapes] at hcard_a
      · simp [twoOneNonemptySubshapes] at hcard_a
      · simp [twoOneNonemptySubshapes, shapeTwoOne] at hcard_a
    have hc2 : (YoungDiagram.corners (initialSubshape T 2)).card = 1 := by
      obtain ⟨a, ha⟩ := mem_Iic_shapeTwoOne_iff_pos (initialSubshape T 2) (by omega)
        (initialSubshape_le T 2)
      have hcard_a : (twoOneNonemptySubshapes a).card = 2 := ha.symm ▸ h2
      fin_cases a
      · simp [twoOneNonemptySubshapes] at hcard_a
      · change (initialSubshape T 2).corners.card = 1
        rw [← ha]
        exact corners_twoOneNonemptySubshapes 1
      · change (initialSubshape T 2).corners.card = 1
        rw [← ha]
        exact corners_twoOneNonemptySubshapes 2
      · simp [twoOneNonemptySubshapes, shapeTwoOne] at hcard_a
    have hc3 : (YoungDiagram.corners (initialSubshape T 3)).card = 2 := by
      obtain ⟨a, ha⟩ := mem_Iic_shapeTwoOne_iff_pos (initialSubshape T 3) (by omega)
        (initialSubshape_le T 3)
      have hcard_a : (twoOneNonemptySubshapes a).card = 3 := ha.symm ▸ h3
      fin_cases a
      · simp [twoOneNonemptySubshapes] at hcard_a
      · simp [twoOneNonemptySubshapes] at hcard_a
      · simp [twoOneNonemptySubshapes] at hcard_a
      · change (initialSubshape T 3).corners.card = 2
        rw [← ha]
        exact corners_twoOneNonemptySubshapes 3
    simp only [Fin.sum_univ_three, Fintype.card_coe]
    change (YoungDiagram.corners (initialSubshape T 1)).card +
        (YoungDiagram.corners (initialSubshape T 2)).card +
        (YoungDiagram.corners (initialSubshape T 3)).card = 4
    omega
  have hsum_univ :
      (∑ T : StandardYoungTableau shapeTwoOne,
        ∑ t : Fin 3, Fintype.card ↥(YoungDiagram.corners (initialSubshape T (t.val + 1)))) =
      ∑ _T : StandardYoungTableau shapeTwoOne, 4 :=
    Finset.sum_congr rfl fun T _ ↦ hsum T
  rw [hsum_univ, Finset.sum_const, Finset.card_univ, card_standardYoungTableau_twoOne]
  decide

/-- There are $10$ unconstrained triples `UnconstrainedSVSYTTriple (2, 1) 1`: $2$ standard Young
tableaux $S^*$ times $5$ pairs $(\lambda_1, u_1)$ where $\emptyset \subsetneq \lambda_1 \le (2,1)$
and $u_1 \in \mathrm{corners}(\lambda_1)$. -/
theorem card_unconstrainedSVSYTTriple_twoRow_two_one_one :
    Fintype.card (UnconstrainedSVSYTTriple (twoRow 2 1 (by decide)) 1) = 10 := by
  change Fintype.card (UnconstrainedSVSYTTriple shapeTwoOne 1) = 10
  have hinj : Function.Injective twoOneNonemptySubshapes := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (congrArg YoungDiagram.card hab) (by simp [twoOneNonemptySubshapes])
    · exact absurd (congrArg YoungDiagram.card hab) (by simp [twoOneNonemptySubshapes])
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · exact absurd (congrArg YoungDiagram.card hab) (by simp [twoOneNonemptySubshapes])
    · rfl
    · exact absurd (congrArg (fun ν : YoungDiagram ↦ (0, 1) ∈ ν) hab) (by
        simp [twoOneNonemptySubshapes])
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · exact absurd (congrArg YoungDiagram.card hab) (by simp [twoOneNonemptySubshapes])
    · exact absurd (congrArg (fun ν : YoungDiagram ↦ (0, 1) ∈ ν) hab) (by
        simp [twoOneNonemptySubshapes])
    · rfl
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · exact absurd (congrArg YoungDiagram.card hab) (by
        simp [twoOneNonemptySubshapes, shapeTwoOne])
    · rfl
  let e : UnconstrainedSVSYTTriple shapeTwoOne 1 ≃
      (StandardYoungTableau shapeTwoOne) ×
        Σ a : Fin 4, ↥(YoungDiagram.corners (twoOneNonemptySubshapes a)) :=
    { toFun := fun Y ↦
        have hm := mem_Iic_shapeTwoOne_iff_pos (Y.subshapes 0) (Y.subshapes_pos 0)
          (Y.subshapes_le 0)
        let a := Classical.choose hm
        have ha : twoOneNonemptySubshapes a = Y.subshapes 0 := Classical.choose_spec hm
        ⟨Y.base, ⟨a, ⟨Y.corners 0, YoungDiagram.mem_corners.mpr
          (ha.symm ▸ Y.corners_isCorner 0)⟩⟩⟩
      invFun := fun ⟨T, a, u⟩ ↦
        { base := T
          subshapes := fun _ ↦ twoOneNonemptySubshapes a
          subshapes_pos := fun _ ↦ by
            fin_cases a <;> simp [twoOneNonemptySubshapes, shapeTwoOne]
          subshapes_le := fun _ ↦ by
            fin_cases a <;> intro c hc <;>
              simp [twoOneNonemptySubshapes, shapeTwoOne] at hc ⊢ <;> omega
          subshapes_mono := fun _ _ _ ↦ le_rfl
          corners := fun _ ↦ u.1
          corners_isCorner := fun _ ↦ YoungDiagram.mem_corners.mp u.2 }
      left_inv := fun Y ↦ by
        dsimp only
        have hm := mem_Iic_shapeTwoOne_iff_pos (Y.subshapes 0) (Y.subshapes_pos 0)
          (Y.subshapes_le 0)
        have ha : twoOneNonemptySubshapes (Classical.choose hm) = Y.subshapes 0 :=
          Classical.choose_spec hm
        ext1
        · rfl
        · funext i
          fin_cases i
          exact ha
        · funext i
          fin_cases i
          rfl
      right_inv := fun ⟨T, a, u⟩ ↦ by
        dsimp only
        have hpos : 0 < (twoOneNonemptySubshapes a).card := by
          fin_cases a <;> simp [twoOneNonemptySubshapes, shapeTwoOne]
        have hle : twoOneNonemptySubshapes a ≤ shapeTwoOne := by
          fin_cases a <;> intro c hc <;>
            simp [twoOneNonemptySubshapes, shapeTwoOne] at hc ⊢ <;> omega
        have hm := mem_Iic_shapeTwoOne_iff_pos (twoOneNonemptySubshapes a) hpos hle
        have ha_eq : Classical.choose hm = a := hinj (Classical.choose_spec hm)
        refine Prod.ext rfl (Sigma.ext ha_eq ?_)
        have hcoe : ∀ (a₁ a₂ : Fin 4) (h : a₁ = a₂)
            (v : ↥(YoungDiagram.corners (twoOneNonemptySubshapes a₁)))
            (w : ↥(YoungDiagram.corners (twoOneNonemptySubshapes a₂))),
            v.1 = w.1 → HEq v w := by
          rintro a₁ _ rfl v w hvw
          exact heq_of_eq (Subtype.ext hvw)
        exact hcoe _ _ ha_eq _ _ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, card_standardYoungTableau_twoOne,
    Fintype.card_sigma]
  have hsum : (∑ a : Fin 4, Fintype.card ↥(YoungDiagram.corners (twoOneNonemptySubshapes a))) =
      5 := by
    simp only [Fintype.card_coe, corners_twoOneNonemptySubshapes, Fin.sum_univ_four]
    decide
  rw [hsum]

/-- Disproof of the unconstrained triple formulation on shape $(2, 1)$ at $k = 1$: there exists no
bijection between `SetValuedSYT (2, 1) 1` (cardinality $8$) and `UnconstrainedSVSYTTriple (2, 1) 1`
(cardinality $10$). -/
theorem isEmpty_equiv_unconstrainedSVSYTTriple_twoRow_two_one_one :
    IsEmpty
      (SetValuedSYT (twoRow 2 1 (by decide)) 1 ≃
        UnconstrainedSVSYTTriple (twoRow 2 1 (by decide)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have h := Fintype.card_congr e
  rw [card_setValuedSYT_twoRow_two_one_one, card_unconstrainedSVSYTTriple_twoRow_two_one_one] at h
  omega

end Papers.arxiv_2410_04860
