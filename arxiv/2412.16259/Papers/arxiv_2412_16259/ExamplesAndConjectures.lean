module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.SergeevVeselovFiniteness
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2412_16259.MainTheorem

/-!
# Concrete Examples, Section 4 Conjectures, Subgroupoid Finiteness, and Errata Witnesses

This module formalizes the Subsection 2.4 diagram example, Example `\ref{E2}`, Section 4
(`\label{cio}`), and compiling counterexample witnesses for source discrepancies in Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **Subsection 2.4 commutative square and Example `\ref{E2}` (`\eqref{gl9}`)**:
   verification of row-insertion / outer-corner commutativity (`example_rowIns_addCorner`),
   explicit calculation of $\Lambda_0 = (3, 0 \mid 0, 2, 4)$,
   $\Lambda_1 = \tau_{\varepsilon_2 - \delta_1}(\Lambda_0) = (3, 2 \mid 3, 2, 4)$,
   $x(3, 1) = (5, 6 \mid 6, 5, 7)$, their zero sets $Y(\Lambda)$, and
   $x(1, 0) + \mathbf{3} = \nu(x(3, 1)) = \Lambda_1 + \mathbf{3}$,
   $x(2, 0) + \mathbf{2} = \eta(x(3, 1))$.
2. **Open conjecture, $[SV101]$ finiteness theorem, and subgroupoid finiteness** (Section 4
   `\label{cio}`, Subsection 4.1 `\label{cip}`):
   integer and $\mathfrak{T}_{\mathrm{iso}}$ specializations of Conjecture `\ref{t2}` from
   `LieSuperalgebra.InfiniteOrbitConjecture` (`infiniteOrbit_int_of_conjecture`,
   `infiniteOrbit_tIso_of_conjecture`), recall of Theorem `\ref{finite}`
   (`sergeevVeselov_finiteness` from `LieSuperalgebra.sergeevVeselov_all_orbits_finite_iff`),
   parameterized action $SV^{p, q}$ (`svParamAction` aliasing `svScaledAction`), and Lemma
   `\ref{Ade}` (`subGroupoid_all_orbits_finite`, proved unconditionally via
   `LieSuperalgebra.svScaledAction_nat_all_orbits_finite_iff`).
3. **Compiling counterexample witnesses for source discrepancies**:
   explicit disproof witnesses on genuine carriers for Lemma `\ref{rhy}`, Lemmas `\ref{le1}`,
   `\ref{Th1}`, Corollary `\ref{ch1}`, and Lemma `\ref{dbc}` (documented in
   `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2412_16259.example_rowIns_addCorner` (Subsection 2.4 diagram example).
- `Papers.arxiv_2412_16259.example_E2_lambda0`,
  `Papers.arxiv_2412_16259.example_E2_lambda1`,
  `Papers.arxiv_2412_16259.example_E2_x31`,
  `Papers.arxiv_2412_16259.example_E2_row_identity`,
  `Papers.arxiv_2412_16259.example_E2_row_shift_lambda1`,
  `Papers.arxiv_2412_16259.example_E2_col_identity` (Example `\ref{E2}`).
- `Papers.arxiv_2412_16259.infiniteOrbit_int_of_conjecture`,
  `Papers.arxiv_2412_16259.infiniteOrbit_tIso_of_conjecture` (Conjecture `\ref{t2}`).
- `Papers.arxiv_2412_16259.sergeevVeselov_finiteness` (Theorem `\ref{finite}` of `[SV101]`).
- `Papers.arxiv_2412_16259.svParamAction` (`SV^{p, q}`, `\eqref{e95}`, `\eqref{e90}`).
- `Papers.arxiv_2412_16259.svSubAction`,
  `Papers.arxiv_2412_16259.subGroupoid_all_orbits_finite` (Lemma `\ref{Ade}`).
- `Papers.arxiv_2412_16259.erratum_rhy_counterexample`,
  `Papers.arxiv_2412_16259.erratum_rhy_b_counterexample`,
  `Papers.arxiv_2412_16259.rowIns_outerCorner_of_ne_bottomLeft`,
  `Papers.arxiv_2412_16259.colIns_outerCorner_of_ne_bottomLeft`,
  `Papers.arxiv_2412_16259.erratum_le1_counterexample`,
  `Papers.arxiv_2412_16259.erratum_Th1_counterexample`,
  `Papers.arxiv_2412_16259.erratum_ch1_counterexample`,
  `Papers.arxiv_2412_16259.erratum_dbc_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 2.4 diagram example,
  Example `\ref{E2}`, Section 4 `\label{cio}`, Subsection 4.1 `\label{cip}`, Conjecture
  `\ref{t2}`, Theorem `\ref{finite}`, equations `\eqref{e95}`, `\eqref{e90}`, Lemma `\ref{Ade}`,
  plus errata in Lemma `\ref{rhy}`, Corollary `\ref{ch1}`, Lemma `\ref{dbc}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section ExamplesConjectureAndSubgroupoids

/-- Partition $\lambda = (1, 0^{n-1})$ inside the $n \times 3$ rectangle. -/
def example24Part1 (n : ℕ) : RectPartition n 3 where
  parts i := if i.1 = 0 then 1 else 0
  antitone i j h := by
    have hij : i.1 ≤ j.1 := h
    dsimp only
    split_ifs <;> omega
  le_cols i := by
    split_ifs <;> omega

/-- Partition $\lambda = (2, 0^{n-1})$ inside the $n \times 3$ rectangle. -/
def example24Part2 (n : ℕ) : RectPartition n 3 where
  parts i := if i.1 = 0 then 2 else 0
  antitone i j h := by
    have hij : i.1 ≤ j.1 := h
    dsimp only
    split_ifs <;> omega
  le_cols i := by
    split_ifs <;> omega

/-- For $m = 3$, $n \ge 2$, and $\lambda = (1, 0^{n-1})$ (`example24Part1 n`), with
$\beta = \varepsilon_{n-1} - \delta_2$ and $\alpha = \varepsilon_n - \delta_2$: $\lambda$ has
an empty bottom row, $\alpha$ is an outer corner of $\lambda$, $\beta$ is an outer corner after
inserting a full row of length $3$, and adding outer corner $\alpha$ commutes with inserting a
full row of length $3$. -/
theorem example_rowIns_addCorner {n : ℕ} (hn : 2 ≤ n) :
    let hn1 : 0 < n := by omega
    let lam := example24Part1 n
    let rα : Fin n := ⟨n - 1, by omega⟩
    let rβ : Fin n := ⟨n - 2, by omega⟩
    let c : Fin 3 := ⟨1, by omega⟩
    lam.IsRowEmpty hn1 ∧
      lam.IsOuterCorner rα c ∧
      (lam.rowIns).IsOuterCorner rβ c ∧
      (lam.addCorner rα c).rowIns = (lam.rowIns).addCorner rβ c := by
  intro hn1 lam rα rβ c
  have hre : lam.IsRowEmpty hn1 := by
    simp only [RectPartition.IsRowEmpty_def, lam, example24Part1]
    split_ifs with h
    · omega
    · rfl
  have hrev_α : rα.rev = ⟨0, hn1⟩ := by
    ext; simp [rα, Fin.val_rev]; omega
  have hrev_β : rβ.rev = ⟨1, by omega⟩ := by
    ext; simp [rβ, Fin.val_rev]; omega
  have hconj1 : (RectPartition.conjPart lam).parts c = 0 := by
    simp only [RectPartition.conjPart_def]
    have hempty : Finset.univ.filter (fun q : Fin n ↦ c.1 < lam.parts q) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, lam, example24Part1, c]
      split_ifs <;> omega
    rw [hempty, Finset.card_empty]
  have hoc_α : lam.IsOuterCorner rα c := by
    refine ⟨?_, ?_⟩
    · simp [hrev_α, lam, example24Part1, c]
    · rw [hconj1]; simp [rα]
  have hoc_β : (lam.rowIns).IsOuterCorner rβ c := by
    refine ⟨?_, ?_⟩
    · rw [hrev_β, RectPartition.rowIns_parts]
      simp [lam, example24Part1, c]
    · have hconj2 : (RectPartition.conjPart lam.rowIns).parts c = 1 := by
        simp only [RectPartition.conjPart_def]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ c.1 < lam.rowIns.parts q) =
            {⟨0, hn1⟩} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            RectPartition.rowIns_parts, lam, example24Part1, c]
          split_ifs with hq0 hqm1
          · exact iff_of_true (by omega) (Fin.ext hq0)
          · constructor
            · intro hlt; omega
            · intro hq; exact absurd (congrArg Fin.val hq) hq0
          · constructor
            · intro hlt; omega
            · intro hq; exact absurd (congrArg Fin.val hq) hq0
        rw [hfilt, Finset.card_singleton]
      rw [hconj2]; simp [rβ]; omega
  refine ⟨hre, hoc_α, hoc_β, ?_⟩
  ext q
  have hadd_eq : lam.addCorner rα c = example24Part2 n := by
    ext i
    rw [RectPartition.addCorner_parts_of_isOuterCorner hoc_α]
    by_cases hi0 : i = ⟨0, hn1⟩
    · have hia : i = rα.rev := hi0.trans hrev_α.symm
      rw [hia, Function.update_self, hrev_α]
      simp [lam, example24Part1, example24Part2]
    · have hne : i ≠ rα.rev := by rwa [hrev_α]
      rw [Function.update_of_ne hne]
      have hi_val : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [lam, example24Part1, example24Part2, hi_val]
  rw [hadd_eq, RectPartition.addCorner_parts_of_isOuterCorner hoc_β]
  by_cases hq0 : q.1 = 0
  · have hne : q ≠ rβ.rev := by
      rw [hrev_β]
      intro h
      have hval : q.1 = 1 := congrArg Fin.val h
      omega
    rw [Function.update_of_ne hne, RectPartition.rowIns_parts, RectPartition.rowIns_parts]
    simp [hq0]
  · by_cases hq1 : q.1 = 1
    · have hq_eq : q = rβ.rev := Fin.ext (by rw [hrev_β]; exact hq1)
      rw [hq_eq, Function.update_self, hrev_β, RectPartition.rowIns_parts,
        RectPartition.rowIns_parts]
      simp [example24Part2, lam, example24Part1]
    · have hne : q ≠ rβ.rev := by
        rw [hrev_β]
        intro h
        have hval : q.1 = 1 := congrArg Fin.val h
        exact hq1 hval
      have hqm1 : q.1 - 1 ≠ 0 := by omega
      rw [Function.update_of_ne hne, RectPartition.rowIns_parts, RectPartition.rowIns_parts]
      simp [hq0, hqm1, example24Part2, lam, example24Part1]

/-- Partition $\lambda = (3, 1)$ inside the $2 \times 3$ rectangle. -/
def exampleE2Part31 : RectPartition 2 3 where
  parts i := if i.1 = 0 then 3 else 1
  antitone i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
  le_cols i := by
    fin_cases i <;> decide

/-- Partition $(1, 0)$ inside the $2 \times 3$ rectangle (row deletion of $(3, 1)$). -/
def exampleE2Part10 : RectPartition 2 3 where
  parts i := if i.1 = 0 then 1 else 0
  antitone i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
  le_cols i := by
    fin_cases i <;> decide

/-- Partition $(2, 0)$ inside the $2 \times 3$ rectangle (column deletion of $(3, 1)$). -/
def exampleE2Part20 : RectPartition 2 3 where
  parts i := if i.1 = 0 then 2 else 0
  antitone i j h := by
    fin_cases i <;> fin_cases j <;> simp_all
  le_cols i := by
    fin_cases i <;> decide

/-- For $(n, m) = (2, 3)$, $\Lambda_0 = (3, 0 \mid 0, 2, 4)$ and $\mathbb{A}(\Lambda_0)$ has a
unique zero entry at `0`-indexed `(1, 0)` (corresponding to $\varepsilon_2 - \delta_1$). -/
theorem example_E2_lambda0 :
    baseLambda0 2 3 =
      (fun i : Fin 2 ↦ if i.1 = 0 then (3 : ℤ) else 0,
       fun j : Fin 3 ↦ if j.1 = 0 then (0 : ℤ) else if j.1 = 1 then 2 else 4) ∧
      zeroEntrySet (baseLambda0 2 3) = {(⟨1, by omega⟩, ⟨0, by omega⟩)} := by
  refine ⟨?_, ?_⟩
  · ext idx
    · fin_cases idx <;> simp [baseLambda0_def]
    · fin_cases idx <;> simp [baseLambda0_def]
  · ext ⟨i, j⟩
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq, svHyperplane_def, IsoRoot.pos_def, ↓reduceIte,
      Set.mem_ofPred_eq, superForm_root_eq, baseLambda0_def]
    fin_cases i <;> fin_cases j <;> decide

/-- For $(n, m) = (2, 3)$, $\Lambda_1 = \tau_{\varepsilon_2 - \delta_1}(\Lambda_0) =
(3, 2 \mid 3, 2, 4)$ has zero entries at `0`-indexed `(0, 0)` and `(1, 1)`. -/
theorem example_E2_lambda1 :
    let Λ₁ := svStep (IsoRoot.pos ⟨1, by omega⟩ ⟨0, by omega⟩) (baseLambda0 2 3)
    Λ₁ =
      (fun i : Fin 2 ↦ if i.1 = 0 then (3 : ℤ) else 2,
       fun j : Fin 3 ↦ if j.1 = 0 then (3 : ℤ) else if j.1 = 1 then 2 else 4) ∧
      zeroEntrySet Λ₁ =
        {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)} := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext idx
    · fin_cases idx <;>
        simp [svStep_def, IsoRoot.pos_def, svRootVec_def, baseLambda0_def]
    · fin_cases idx <;>
        simp [svStep_def, IsoRoot.pos_def, svRootVec_def, baseLambda0_def]
  · ext ⟨i, j⟩
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, svHyperplane_def, IsoRoot.pos_def,
      ↓reduceIte, Set.mem_ofPred_eq, superForm_root_eq, svStep_def, svRootVec_def,
      baseLambda0_def]
    fin_cases i <;> fin_cases j <;> decide

/-- For $(n, m) = (2, 3)$ and $\lambda = (3, 1)$, one has $\lambda' = (2, 1, 1)$,
$x(3, 1) = (5, 6 \mid 6, 5, 7)$, zero entries at `0`-indexed `(0, 1)` and `(1, 0)`, and
$a(x(3, 1)) = (3, 1)$. -/
theorem example_E2_x31 :
    (RectPartition.conjPart exampleE2Part31).parts =
      (fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) ∧
      partToSuperVec exampleE2Part31 =
        (fun i : Fin 2 ↦ if i.1 = 0 then (5 : ℤ) else 6,
         fun j : Fin 3 ↦ if j.1 = 0 then (6 : ℤ) else if j.1 = 1 then 5 else 7) ∧
      zeroEntrySet (partToSuperVec exampleE2Part31) =
        {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)} ∧
      leftInvPart (partToSuperVec exampleE2Part31) = exampleE2Part31 := by
  have hconj : (RectPartition.conjPart exampleE2Part31).parts =
      fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1 := by
    ext j
    fin_cases j <;> decide
  have hx : partToSuperVec exampleE2Part31 =
      (fun i : Fin 2 ↦ if i.1 = 0 then (5 : ℤ) else 6,
       fun j : Fin 3 ↦ if j.1 = 0 then (6 : ℤ) else if j.1 = 1 then 5 else 7) := by
    ext idx
    · fin_cases idx <;> simp [partToSuperVec_def, exampleE2Part31]
    · fin_cases idx <;> simp [partToSuperVec_def, hconj]
  refine ⟨hconj, hx, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, svHyperplane_def, IsoRoot.pos_def,
      ↓reduceIte, Set.mem_ofPred_eq, superForm_root_eq, hx]
    fin_cases i <;> fin_cases j <;> decide
  · refine leftInvPart_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide) ?_
    intro hfull
    have := congrArg (fun p : RectPartition 2 3 ↦ p.parts ⟨1, by omega⟩) hfull
    simp [exampleE2Part31, RectPartition.full_def] at this

/-- For $(n, m) = (2, 3)$ and $\lambda = (3, 1)$, the row-rotation identity
$x(1, 0) + \mathbf{3} = \nu(x(3, 1))$ holds. -/
theorem example_E2_row_identity :
    partToSuperVec exampleE2Part10 + constSuperVec (3 : ℤ) =
      nuVecPerm (by omega : 0 < 2) (partToSuperVec exampleE2Part31) := by
  have hrow_eq : exampleE2Part31.rowDel = exampleE2Part10 := by
    ext i
    fin_cases i <;> decide
  rw [← hrow_eq]
  exact partToSuperVec_rowDel (by omega : 0 < 2) exampleE2Part31
    (by rw [RectPartition.IsRowFull_def]; decide)

/-- For $(n, m) = (2, 3)$ and $\lambda = (3, 1)$, the rotated vector $\nu(x(3, 1))$ equals
$\tau_{\varepsilon_2 - \delta_1}(\Lambda_0) + \mathbf{3}$. -/
theorem example_E2_row_shift_lambda1 :
    nuVecPerm (by omega : 0 < 2) (partToSuperVec exampleE2Part31) =
      svStep (IsoRoot.pos ⟨1, by omega⟩ ⟨0, by omega⟩) (baseLambda0 2 3) +
        constSuperVec (3 : ℤ) := by
  obtain ⟨_, hx, _, _⟩ := example_E2_x31
  obtain ⟨hlam1, _⟩ := example_E2_lambda1
  rw [hx, hlam1]
  ext idx
  · fin_cases idx <;>
      simp [nuVecPerm_def, nuIdx_def, constSuperVec_def]
  · fin_cases idx <;>
      simp [nuVecPerm_def, constSuperVec_def]

/-- For $(n, m) = (2, 3)$ and $\lambda = (3, 1)$, the column-rotation identity
$x(2, 0) + \mathbf{2} = \eta(x(3, 1))$ holds. -/
theorem example_E2_col_identity :
    partToSuperVec exampleE2Part20 + constSuperVec (2 : ℤ) =
      etaVecPerm (by omega : 0 < 3) (partToSuperVec exampleE2Part31) := by
  have hcol_eq : exampleE2Part31.colDel = exampleE2Part20 := by
    ext i
    fin_cases i <;> decide
  rw [← hcol_eq]
  exact partToSuperVec_colDel (by omega : 0 < 3) exampleE2Part31
    (by rw [RectPartition.IsColFull_def]; decide)

private def castSuperVec (𝕜 : Type*) [Ring 𝕜] {n m : ℕ}
    (v : SuperVec ℤ n m) : SuperVec 𝕜 n m :=
  (fun i ↦ (v.1 i : 𝕜), fun j ↦ (v.2 j : 𝕜))

private theorem castSuperVec_injective (𝕜 : Type*) [Ring 𝕜] [CharZero 𝕜] (n m : ℕ) :
    Function.Injective (castSuperVec 𝕜 (n := n) (m := m)) := by
  intro u v h
  ext idx
  · exact Int.cast_injective (congrFun (congrArg Prod.fst h) idx)
  · exact Int.cast_injective (congrFun (congrArg Prod.snd h) idx)

private theorem castSuperVec_baseLambda0 (𝕜 : Type*) [Ring 𝕜] (n m : ℕ) :
    castSuperVec 𝕜 (baseLambda0 n m) = baseLambda0SuperVec 𝕜 n m := by
  ext idx
  · simp [castSuperVec, baseLambda0_def, baseLambda0SuperVec_fst]
  · simp [castSuperVec, baseLambda0_def, baseLambda0SuperVec_snd]

private theorem castSuperVec_add_const (𝕜 : Type*) [Ring 𝕜] {n m : ℕ}
    (v : SuperVec ℤ n m) (c : ℤ) :
    castSuperVec 𝕜 (v + constSuperVec c) = castSuperVec 𝕜 v + constSuperVec (c : 𝕜) := by
  ext idx <;> simp [castSuperVec, constSuperVec_def]

private theorem castSuperVec_weylActVec (𝕜 : Type*) [Ring 𝕜] {n m : ℕ}
    (w : WeylGroup n m) (v : SuperVec ℤ n m) :
    castSuperVec 𝕜 (weylActVec w v) = weylActVec w (castSuperVec 𝕜 v) := by
  ext idx <;> simp [castSuperVec, weylActVec_def]

private theorem castSuperVec_mem_svScaledHyperplane_iff (𝕜 : Type*) [Ring 𝕜] [CharZero 𝕜]
    {n m p q : ℕ} (r : IsoRoot n m) (v : SuperVec ℤ n m) :
    castSuperVec 𝕜 v ∈ svScaledHyperplane 𝕜 n m (p : 𝕜) (q : 𝕜) r ↔
      v ∈ svScaledHyperplane ℤ n m (p : ℤ) (q : ℤ) r := by
  simp only [svScaledHyperplane_def, Set.mem_ofPred_eq, superForm_root_eq, castSuperVec]
  cases r.isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcast : ((v.1 r.row - v.2 r.col : ℤ) : 𝕜) = (((q : ℤ) - (p : ℤ) : ℤ) : 𝕜) ↔
        v.1 r.row - v.2 r.col = (q : ℤ) - (p : ℤ) :=
      Int.cast_inj
    simpa only [Int.cast_sub, Int.cast_natCast] using hcast
  · simp only [↓reduceIte]
    have hcast : ((v.1 r.row - v.2 r.col : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) ↔
        v.1 r.row - v.2 r.col = 0 :=
      Int.cast_inj
    simpa only [Int.cast_sub, Int.cast_zero] using hcast

private theorem castSuperVec_svScaledStep (𝕜 : Type*) [Ring 𝕜] {n m p q : ℕ}
    (r : IsoRoot n m) (v : SuperVec ℤ n m) :
    castSuperVec 𝕜 (svScaledStep (p : ℤ) (q : ℤ) r v) =
      svScaledStep (p : 𝕜) (q : 𝕜) r (castSuperVec 𝕜 v) := by
  cases hr : r.isPos
  · simp only [svScaledStep_def, svScaledRootVec_def, hr, Bool.false_eq_true, ↓reduceIte]
    ext idx
    · simp only [castSuperVec, Prod.fst_sub, Pi.sub_apply, Int.cast_sub]
      by_cases h : idx = r.row <;> simp [h]
    · simp only [castSuperVec, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      by_cases h : idx = r.col <;> simp [h]
  · simp only [svScaledStep_def, svScaledRootVec_def, hr, ↓reduceIte]
    ext idx
    · simp only [castSuperVec, Prod.fst_add, Pi.add_apply, Int.cast_add]
      by_cases h : idx = r.row <;> simp [h]
    · simp only [castSuperVec, Prod.snd_add, Pi.add_apply, Int.cast_add]
      by_cases h : idx = r.col <;> simp [h]

private theorem orbitSet_svScaledWeylAction_cast (𝕜 : Type*) [Ring 𝕜] [CharZero 𝕜]
    {n m : ℕ} (Λ : SuperVec ℤ n m) :
    orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) (castSuperVec 𝕜 Λ) =
      castSuperVec 𝕜 '' orbitSet (svWeylActionℤ n m) Λ := by
  rw [svWeylActionℤ_def]
  ext y
  rw [Set.mem_image]
  constructor
  · intro hy
    rw [mem_orbitSet_iff, orbitRel_def] at hy
    induction hy with
    | refl => exact ⟨Λ, mem_orbitSet_self _ _, rfl⟩
    | @tail u v _ hadj ih =>
      rcases ih with ⟨u₀, hu₀, rfl⟩
      rw [cayleyDigraph_adj] at hadj
      rcases hadj with ⟨X, Y, f, hu, rfl⟩
      rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
      · rw [svScaledWeylAction_map_inl_apply, ← castSuperVec_weylActVec]
        refine ⟨weylActVec (f : WeylGroup n m) u₀, ?_, rfl⟩
        rw [mem_orbitSet_iff] at hu₀ ⊢
        refine orbitRel_trans _ hu₀ ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr ?_)
        refine ⟨Sum.inl (), Sum.inl (), f, ?_, ?_⟩
        · rw [svScaledWeylAction_obj_inl]; exact Set.mem_univ _
        · rw [svScaledWeylAction_map_inl_apply]
      · rw [svScaledWeylAction_obj_inr, castSuperVec_mem_svScaledHyperplane_iff] at hu
        rw [svScaledWeylAction_map_inr_apply]
        have heq_step : (if f.2.1 then
            svScaledStep (m : 𝕜) (n : 𝕜) (weylActRoot f.1 r)
              (weylActVec f.1 (castSuperVec 𝕜 u₀))
            else weylActVec f.1 (castSuperVec 𝕜 u₀)) =
            castSuperVec 𝕜 (if f.2.1 then
              svScaledStep (m : ℤ) (n : ℤ) (weylActRoot f.1 r) (weylActVec f.1 u₀)
              else weylActVec f.1 u₀) := by
          cases f.2.1
          · simp [castSuperVec_weylActVec]
          · simp [castSuperVec_weylActVec, castSuperVec_svScaledStep]
        rw [heq_step]
        refine ⟨_, ?_, rfl⟩
        rw [mem_orbitSet_iff] at hu₀ ⊢
        refine orbitRel_trans _ hu₀ ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr ?_)
        refine ⟨Sum.inr r, Sum.inr s, f, ?_, ?_⟩
        · rw [svScaledWeylAction_obj_inr]; exact hu
        · rw [svScaledWeylAction_map_inr_apply]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_orbitSet_iff, orbitRel_def] at hv
    induction hv with
    | refl => exact mem_orbitSet_self _ _
    | @tail u w _ hadj ih =>
      rw [cayleyDigraph_adj] at hadj
      rcases hadj with ⟨X, Y, f, hu, rfl⟩
      rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
      · rw [svScaledWeylAction_map_inl_apply, castSuperVec_weylActVec]
        rw [mem_orbitSet_iff] at ih ⊢
        refine orbitRel_trans _ ih ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr ?_)
        refine ⟨Sum.inl (), Sum.inl (), f, ?_, ?_⟩
        · rw [svScaledWeylAction_obj_inl]; exact Set.mem_univ _
        · rw [svScaledWeylAction_map_inl_apply]
      · rw [svScaledWeylAction_obj_inr] at hu
        rw [svScaledWeylAction_map_inr_apply]
        have heq_step : castSuperVec 𝕜 (if f.2.1 then
            svScaledStep (m : ℤ) (n : ℤ) (weylActRoot f.1 r) (weylActVec f.1 u)
            else weylActVec f.1 u) =
            if f.2.1 then
              svScaledStep (m : 𝕜) (n : 𝕜) (weylActRoot f.1 r)
                (weylActVec f.1 (castSuperVec 𝕜 u))
            else weylActVec f.1 (castSuperVec 𝕜 u) := by
          cases f.2.1
          · simp [castSuperVec_weylActVec]
          · simp [castSuperVec_weylActVec, castSuperVec_svScaledStep]
        rw [heq_step]
        rw [mem_orbitSet_iff] at ih ⊢
        refine orbitRel_trans _ ih ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr ?_)
        refine ⟨Sum.inr r, Sum.inr s, f, ?_, ?_⟩
        · rw [svScaledWeylAction_obj_inr, castSuperVec_mem_svScaledHyperplane_iff]; exact hu
        · rw [svScaledWeylAction_map_inr_apply]

/-- Integer $\mathfrak{W}$-orbit form: for coprime positive integers $n, m$, assuming
`InfiniteOrbitConjecture 𝕜 n m` over a characteristic-zero algebraically closed field `𝕜`,
every infinite `svWeylActionℤ n m`-orbit in $\mathbb{Z}^{n|m}$ contains a constant translate
$\Lambda_0 + c\mathbf{1}$ with $c \in \mathbb{Z}$. -/
theorem infiniteOrbit_int_of_conjecture (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hConj : InfiniteOrbitConjecture 𝕜 n m)
    (Λ : SuperVec ℤ n m) (hinf : ¬ (orbitSet (svWeylActionℤ n m) Λ).Finite) :
    ∃ c : ℤ, baseLambda0 n m + constSuperVec c ∈ orbitSet (svWeylActionℤ n m) Λ := by
  have hinf_k :
      ¬ (orbitSet (svScaledWeylAction 𝕜 n m (m : 𝕜) (n : 𝕜)) (castSuperVec 𝕜 Λ)).Finite := by
    intro hfin
    rw [orbitSet_svScaledWeylAction_cast] at hfin
    exact hinf (hfin.of_finite_image (castSuperVec_injective 𝕜 n m).injOn)
  rw [infiniteOrbitConjecture_def] at hConj
  obtain ⟨c', hc'⟩ := hConj hn hm hcop (castSuperVec 𝕜 Λ) hinf_k
  rw [orbitSet_svScaledWeylAction_cast, Set.mem_image] at hc'
  rcases hc' with ⟨v, hv, hveq⟩
  let c : ℤ := v.1 ⟨0, hn⟩ - (baseLambda0 n m).1 ⟨0, hn⟩
  have hc_cast : (c : 𝕜) = c' := by
    have h0 := congrFun (congrArg Prod.fst hveq) ⟨0, hn⟩
    simp only [castSuperVec, Prod.fst_add, Pi.add_apply, constSuperVec_fst] at h0
    have hbase0 :
        (baseLambda0SuperVec 𝕜 n m).1 ⟨0, hn⟩ = ((baseLambda0 n m).1 ⟨0, hn⟩ : 𝕜) := by
      rw [← castSuperVec_baseLambda0 𝕜 n m]
      rfl
    rw [hbase0] at h0
    dsimp only [c]
    push_cast
    linear_combination h0
  have hv_eq : v = baseLambda0 n m + constSuperVec c := by
    apply castSuperVec_injective 𝕜 n m
    rw [hveq, castSuperVec_add_const, castSuperVec_baseLambda0, hc_cast]
  exact ⟨c, hv_eq ▸ hv⟩

/-- Isotropic-subgroupoid form: for coprime positive integers $n, m$, assuming
`InfiniteOrbitConjecture 𝕜 n m` over a characteristic-zero algebraically closed field `𝕜`,
every infinite $\mathfrak{T}_{\mathrm{iso}}$-orbit in $\mathbb{Z}^{n|m}$ under `svAction n m`
meets $w(\Lambda_0) + c\mathbf{1}$ for some $c \in \mathbb{Z}$ and $w \in W$. -/
theorem infiniteOrbit_tIso_of_conjecture (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hConj : InfiniteOrbitConjecture 𝕜 n m)
    (Λ : SuperVec ℤ n m) (hinf : ¬ (orbitSet (svAction n m) Λ).Finite) :
    ∃ (c : ℤ) (w : WeylGroup n m),
      weylActVec w (baseLambda0 n m) + constSuperVec c ∈ orbitSet (svAction n m) Λ := by
  have hinf_weyl : ¬ (orbitSet (svWeylActionℤ n m) Λ).Finite := by
    rw [svWeylActionℤ_def, svScaledWeylAction_orbit_finite_iff, ← svAction_eq_svScaledAction]
    exact hinf
  obtain ⟨c, hc⟩ := infiniteOrbit_int_of_conjecture 𝕜 hn hm hcop hConj Λ hinf_weyl
  rw [svWeylActionℤ_def, orbitSet_svScaledWeylAction, Set.mem_iUnion] at hc
  rcases hc with ⟨w, u, hu, hwu⟩
  rw [← svAction_eq_svScaledAction] at hu
  have hu_eq : u = weylActVec w⁻¹ (baseLambda0 n m) + constSuperVec c := by
    calc
      u = weylActVec w⁻¹ (weylActVec w u) := by
        rw [← weylActVec_mul, inv_mul_cancel, weylActVec_one]
      _ = weylActVec w⁻¹ (baseLambda0 n m + constSuperVec c) := by rw [hwu]
      _ = weylActVec w⁻¹ (baseLambda0 n m) + constSuperVec c := by
        rw [weylActVec_add, weylActVec_const]
  exact ⟨c, w⁻¹, hu_eq ▸ hu⟩

/-- Sergeev--Veselov orbit-finiteness equivalence (Sergeev and Veselov, 2017, IMRN): over an
algebraically closed field `𝕜` of characteristic zero and for $\kappa \neq 0$, all orbits of
`svWeylAction 𝕜 n m κ` on $\mathbb{k}^{n|m}$ are finite if and only if $\kappa$ is not
negative special for $(n, m)$. -/
theorem sergeevVeselov_finiteness (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]
    (n m : ℕ) {κ : 𝕜} (hκ : κ ≠ 0) :
    (∀ Λ : SuperVec 𝕜 n m, (orbitSet (svWeylAction 𝕜 n m κ) Λ).Finite) ↔
      ¬ IsNegativeSpecial 𝕜 n m κ :=
  sergeevVeselov_all_orbits_finite_iff 𝕜 n m hκ

/-- Root vector $\alpha^{p, q}$ for the parameterized Sergeev--Veselov action $SV^{p, q}$,
defined via `LieSuperalgebra.svScaledRootVec`. -/
abbrev svParamRootVec {n m : ℕ} (p q : ℕ) (r : IsoRoot n m) : SuperVec ℤ n m :=
  svScaledRootVec (𝕜 := ℤ) (p : ℤ) (q : ℤ) r

/-- Hyperplane $\Pi_{\pm\alpha}^{p, q}$ for the parameterized action $SV^{p, q}$, defined via
`LieSuperalgebra.svScaledHyperplane`. -/
abbrev svParamHyperplane (n m p q : ℕ) (r : IsoRoot n m) : Set (SuperVec ℤ n m) :=
  svScaledHyperplane ℤ n m (p : ℤ) (q : ℤ) r

/-- Hyperplane reflection step $\tau_{\pm\alpha}^{p, q}$ for the parameterized action
$SV^{p, q}$, defined via `LieSuperalgebra.svScaledStep`. -/
abbrev svParamStep {n m : ℕ} (p q : ℕ) (r : IsoRoot n m) (Λ : SuperVec ℤ n m) :
    SuperVec ℤ n m :=
  svScaledStep (𝕜 := ℤ) (p : ℤ) (q : ℤ) r Λ

/-- Parameterized Sergeev--Veselov groupoid action $SV^{p, q} : \mathfrak{T}_{\mathrm{iso}}
\to \mathcal{S}(\mathbb{Z}^{n|m})$, defined via `LieSuperalgebra.svScaledAction`. -/
abbrev svParamAction (n m p q : ℕ) : SymmGroupoidAction (IsoRoot n m) (SuperVec ℤ n m) :=
  svScaledAction ℤ n m (p : ℤ) (q : ℤ)

/-- Restriction of the action `svAction n m` (at parameter $\kappa = -m/n$) to the subgroupoid
$\mathfrak{T}_{\mathrm{iso}}^{n', m'}$ supported on the first $n' \le n$ rows and $m' \le m$
columns. -/
def svSubAction (n m n' m' : ℕ) (hn' : n' ≤ n) (hm' : m' ≤ m) :
    SymmGroupoidAction (IsoRoot n' m') (SuperVec ℤ n m) where
  obj r := (svAction n m).obj ⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩
  map {r s} f :=
    (svAction n m).map ⟨f.1, by
      rcases f with ⟨b, rfl⟩
      cases b <;> simp [IsoRoot.negate_def]⟩
  map_id r := (svAction n m).map_id _
  map_comp {r s t} f g := by
    exact (svAction n m).map_comp
      (f := (⟨f.1, by rcases f with ⟨b, rfl⟩; cases b <;> simp [IsoRoot.negate_def]⟩ :
        (⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ : IsoRoot n m) ⟶
          ⟨s.isPos, Fin.castLE hn' s.row, Fin.castLE hm' s.col⟩))
      (g := (⟨g.1, by rcases g with ⟨b, rfl⟩; cases b <;> simp [IsoRoot.negate_def]⟩ :
        (⟨s.isPos, Fin.castLE hn' s.row, Fin.castLE hm' s.col⟩ : IsoRoot n m) ⟶
          ⟨t.isPos, Fin.castLE hn' t.row, Fin.castLE hm' t.col⟩))

@[simp]
theorem svSubAction_obj (n m n' m' : ℕ) (hn' : n' ≤ n) (hm' : m' ≤ m) (r : IsoRoot n' m') :
    ((svSubAction n m n' m' hn' hm').obj r).carrier =
      svHyperplane n m ⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ := by
  rfl

@[simp]
theorem svSubAction_map_apply (n m n' m' : ℕ) (hn' : n' ≤ n) (hm' : m' ≤ m)
    {r s : IsoRoot n' m'} (f : r ⟶ s)
    (x : ↥((svSubAction n m n' m' hn' hm').obj r).carrier) :
    (symmHomApply ((svSubAction n m n' m' hn' hm').map f) x).1 =
      if f.1 then
        svStep ⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ x.1
      else x.1 := by
  exact svAction_map_apply
    (⟨f.1, by rcases f with ⟨b, rfl⟩; cases b <;> simp [IsoRoot.negate_def]⟩ :
      (⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ : IsoRoot n m) ⟶
        ⟨s.isPos, Fin.castLE hn' s.row, Fin.castLE hm' s.col⟩) x

/-- For positive coprime $n, m$ and proper subdimensions $n' \le n$, $m' \le m$ with
$n' < n$ or $m' < m$, the parameter $\kappa = -m/n$ is not negative special for $(n', m')$,
so every orbit of the restricted subgroupoid action `svSubAction n m n' m' hn' hm'` on
$\mathbb{Z}^{n|m}$ is finite (via `LieSuperalgebra.svScaledAction_nat_all_orbits_finite_iff`).
-/
theorem subGroupoid_all_orbits_finite
    {n m n' m' : ℕ} (hn : 0 < n) (hm : 0 < m) (hcop : Nat.Coprime n m)
    (hn' : n' ≤ n) (hm' : m' ≤ m) (hstrict : n' < n ∨ m' < m)
    (Λ : SuperVec ℤ n m) :
    (orbitSet (svSubAction n m n' m' hn' hm') Λ).Finite := by
  let 𝕜 := AlgebraicClosure ℚ
  let proj : SuperVec ℤ n m → SuperVec 𝕜 n' m' :=
    fun v ↦ (fun i ↦ (v.1 (Fin.castLE hn' i) : 𝕜), fun j ↦ (v.2 (Fin.castLE hm' j) : 𝕜))
  have horb_proj : ∀ w ∈ orbitSet (svSubAction n m n' m' hn' hm') Λ,
      proj w ∈ orbitSet (svScaledAction 𝕜 n' m' (m : 𝕜) (n : 𝕜)) (proj Λ) := by
    intro w hw
    rw [mem_orbitSet_iff, orbitRel_def] at hw
    induction hw with
    | refl => exact mem_orbitSet_self _ _
    | @tail u w _ hadj ih =>
      rw [cayleyDigraph_adj] at hadj
      rcases hadj with ⟨r, s, f, hu, huw⟩
      rw [svSubAction_map_apply] at huw
      rcases f with ⟨b, rfl⟩
      cases b
      · have huw_eq : u = w := huw
        rw [← huw_eq]
        exact ih
      · rw [svSubAction_obj] at hu
        have hu_proj : proj u ∈ svScaledHyperplane 𝕜 n' m' (m : 𝕜) (n : 𝕜) r := by
          rw [svScaledHyperplane_def, Set.mem_ofPred_eq, superForm_root_eq]
          rw [svHyperplane_def, Set.mem_ofPred_eq, superForm_root_eq] at hu
          dsimp only [proj]
          cases hr_pos : r.isPos <;> simp only [hr_pos, Bool.false_eq_true, ↓reduceIte] at hu ⊢
          · exact_mod_cast hu
          · exact_mod_cast hu
        have hstep_proj : proj w = svScaledStep (m : 𝕜) (n : 𝕜) r (proj u) := by
          have hstep :
              svStep ⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ u = w := huw
          rw [← hstep]
          cases hr_pos : r.isPos <;>
            ext k <;>
            simp [proj, svStep_def, svRootVec_def, svScaledStep_def, svScaledRootVec_def,
              hr_pos, Fin.castLE_inj, Pi.single_apply]
        rw [mem_orbitSet_iff] at ih ⊢
        refine orbitRel_trans _ ih ?_
        rw [orbitRel_def]
        exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
          ⟨r, r.negate, rhoMor r, by rw [svScaledAction_obj]; exact hu_proj,
            by rw [svScaledAction_map_apply, rhoMor_val]; simp [hstep_proj]⟩)
  have hfin_proj : (orbitSet (svScaledAction 𝕜 n' m' (m : 𝕜) (n : 𝕜)) (proj Λ)).Finite :=
    (svScaledAction_nat_all_orbits_finite_iff 𝕜 n' m' hm hn hcop.symm).mpr
      (by intro ⟨hpm, hqn⟩; omega) (proj Λ)
  have hinj_on : Set.InjOn proj (orbitSet (svSubAction n m n' m' hn' hm') Λ) := by
    intro w₁ hw₁ w₂ hw₂ hproj_eq
    have hconst : ∀ w ∈ orbitSet (svSubAction n m n' m' hn' hm') Λ,
        (∀ i : Fin n, (∀ i' : Fin n', Fin.castLE hn' i' ≠ i) → w.1 i = Λ.1 i) ∧
        (∀ j : Fin m, (∀ j' : Fin m', Fin.castLE hm' j' ≠ j) → w.2 j = Λ.2 j) := by
      intro w hw
      rw [mem_orbitSet_iff, orbitRel_def] at hw
      induction hw with
      | refl => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      | @tail u w _ hadj ih =>
        obtain ⟨ih1, ih2⟩ := ih
        rw [cayleyDigraph_adj] at hadj
        rcases hadj with ⟨r, s, f, _, huw⟩
        rw [svSubAction_map_apply] at huw
        rcases f with ⟨b, rfl⟩
        cases b
        · have huw_eq : u = w := huw
          rw [← huw_eq]; exact ⟨ih1, ih2⟩
        · have hstep :
              svStep ⟨r.isPos, Fin.castLE hn' r.row, Fin.castLE hm' r.col⟩ u = w := huw
          rw [← hstep]
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · have hne : i ≠ Fin.castLE hn' r.row := fun h ↦ hi r.row h.symm
            cases hr_pos : r.isPos <;>
              simp [svStep_def, svRootVec_def, hne, ih1 i hi]
          · have hne : j ≠ Fin.castLE hm' r.col := fun h ↦ hj r.col h.symm
            cases hr_pos : r.isPos <;>
              simp [svStep_def, svRootVec_def, hne, ih2 j hj]
    obtain ⟨hc1_1, hc2_1⟩ := hconst w₁ hw₁
    obtain ⟨hc1_2, hc2_2⟩ := hconst w₂ hw₂
    ext i
    · by_cases hi : ∃ i' : Fin n', Fin.castLE hn' i' = i
      · rcases hi with ⟨i', rfl⟩
        exact Int.cast_injective (congrFun (congrArg Prod.fst hproj_eq) i')
      · push Not at hi
        rw [hc1_1 i hi, hc1_2 i hi]
    · by_cases hj : ∃ j' : Fin m', Fin.castLE hm' j' = i
      · rcases hj with ⟨j', rfl⟩
        exact Int.cast_injective (congrFun (congrArg Prod.snd hproj_eq) j')
      · push Not at hj
        rw [hc2_1 i hj, hc2_2 i hj]
  exact (hfin_proj.subset (Set.mapsTo_iff_image_subset.mp horb_proj)).of_finite_image hinj_on

end ExamplesConjectureAndSubgroupoids

section ErrataWitnesses

/-- Boundary counterexample for row insertion at $(n, m) = (2, 3)$ and $\lambda = (3, 0)$:
$\lambda$ is row-empty and `0`-indexed `(nuIdxInv _ 1, 0) = (0, 0)` ($\varepsilon_1 - \delta_1$)
is an outer corner of $\lambda$, yet `(1, 0)` ($\varepsilon_2 - \delta_1$) is not an outer
corner of `lam.rowIns` (equal to `(3, 3)`). -/
theorem erratum_rhy_counterexample :
    let lam : RectPartition 2 3 :=
      { parts := fun i ↦ if i.1 = 0 then 3 else 0
        antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
        le_cols := fun i ↦ by fin_cases i <;> decide }
    lam.IsRowEmpty (by omega : 0 < 2) ∧
      lam.IsOuterCorner (nuIdxInv (by omega : 0 < 2) ⟨1, by omega⟩) ⟨0, by omega⟩ ∧
      ¬ lam.rowIns.IsOuterCorner ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  dsimp only
  refine ⟨by rw [RectPartition.IsRowEmpty_def]; decide, ⟨by decide, by decide⟩, ?_⟩
  intro h
  have h1 := h.1
  revert h1
  decide

/-- Boundary counterexample for column insertion at $(n, m) = (2, 3)$ and $\lambda = (2, 2)$:
$\lambda$ is column-empty and `0`-indexed `(1, etaIdxInv _ 0) = (1, 2)`
($\varepsilon_2 - \delta_3$) is an outer corner of $\lambda$, yet `(1, 0)`
($\varepsilon_2 - \delta_1$) is not an outer corner of `lam.colIns` (equal to `(3, 3)`). -/
theorem erratum_rhy_b_counterexample :
    let lam : RectPartition 2 3 :=
      { parts := fun _ ↦ 2
        antitone := fun _ _ _ ↦ le_refl 2
        le_cols := fun _ ↦ by decide }
    lam.IsColEmpty (by omega : 0 < 3) ∧
      lam.IsOuterCorner ⟨1, by omega⟩ (etaIdxInv (by omega : 0 < 3) ⟨0, by omega⟩) ∧
      ¬ lam.colIns.IsOuterCorner ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  dsimp only
  refine ⟨by rw [RectPartition.IsColEmpty_def]; decide, ⟨by decide, by decide⟩, ?_⟩
  intro h
  have h1 := h.1
  revert h1
  decide

/-- Row-insertion outer-corner equivariance under the sharp bottom-left exclusion
`IsoRoot.pos r s ≠ IsoRoot.pos ⟨n - 1, _⟩ ⟨0, hm⟩` ($\varepsilon_n - \delta_1$): if $\lambda$
is row-empty and `(nuIdxInv hn r, s)` is an outer corner of $\lambda$, then `(r, s)` is an
outer corner of `lam.rowIns`, adding `(nuIdxInv hn r, s)` preserves row-emptiness, and
`lam.rowIns.addCorner r s = (lam.addCorner (nuIdxInv hn r) s).rowIns`. -/
theorem rowIns_outerCorner_of_ne_bottomLeft {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {lam : RectPartition n m} (hempty : lam.IsRowEmpty hn) {r : Fin n} {s : Fin m}
    (hne : IsoRoot.pos r s ≠ IsoRoot.pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩)
    (hcorner : lam.IsOuterCorner (nuIdxInv hn r) s) :
    lam.rowIns.IsOuterCorner r s ∧
      (lam.addCorner (nuIdxInv hn r) s).IsRowEmpty hn ∧
      lam.rowIns.addCorner r s = (lam.addCorner (nuIdxInv hn r) s).rowIns := by
  by_cases hr : r.1 + 1 < n
  · exact rowIns_outerCorner hn hempty hr hcorner
  · have hr_eq : r.1 = n - 1 := by omega
    have hs_pos : 0 < s.1 := by
      by_contra hs0
      apply hne
      have hsr : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hr_eq
      have hss : s = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
      subst hsr hss
      rfl
    have hnu : nuIdxInv hn r = ⟨0, hn⟩ := by
      ext
      simp only [nuIdxInv_def, hr_eq, Nat.sub_add_cancel hn, Nat.mod_self]
    have hrev : (nuIdxInv hn r).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      rw [hnu]
      ext
      simp [Fin.val_rev]
    have hpart := hcorner.1
    rw [hrev] at hpart
    rw [RectPartition.isRowEmpty_iff_parts] at hempty
    omega

/-- Column-insertion outer-corner equivariance under the sharp bottom-left exclusion
`IsoRoot.pos r s ≠ IsoRoot.pos ⟨n - 1, _⟩ ⟨0, hm⟩` ($\varepsilon_n - \delta_1$): if $\lambda$
is column-empty and `(r, etaIdxInv hm s)` is an outer corner of $\lambda$, then `(r, s)` is
an outer corner of `lam.colIns`, adding `(r, etaIdxInv hm s)` preserves column-emptiness, and
`lam.colIns.addCorner r s = (lam.addCorner r (etaIdxInv hm s)).colIns`. -/
theorem colIns_outerCorner_of_ne_bottomLeft {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {lam : RectPartition n m} (hempty : lam.IsColEmpty hm) {r : Fin n} {s : Fin m}
    (hne : IsoRoot.pos r s ≠ IsoRoot.pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩)
    (hcorner : lam.IsOuterCorner r (etaIdxInv hm s)) :
    lam.colIns.IsOuterCorner r s ∧
      (lam.addCorner r (etaIdxInv hm s)).IsColEmpty hm ∧
      lam.colIns.addCorner r s = (lam.addCorner r (etaIdxInv hm s)).colIns := by
  by_cases hs : 0 < s.1
  · exact colIns_outerCorner hn hm hempty hs hcorner
  · have hs_eq : s.1 = 0 := by omega
    have hr_lt : r.1 + 1 < n := by
      by_contra hrn
      apply hne
      have hsr : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; have := r.2; omega)
      have hss : s = ⟨0, hm⟩ := Fin.ext hs_eq
      subst hsr hss
      rfl
    have h_eta : etaIdx hm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = s := by
      ext
      rw [etaIdx_def]
      dsimp only
      rw [hs_eq, Nat.sub_add_cancel hm, Nat.mod_self]
    have heta : etaIdxInv hm s = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
      rw [← h_eta, etaIdxInv_etaIdx]
    have hcol := hcorner.2
    rw [heta] at hcol
    rw [RectPartition.IsColEmpty_def] at hempty
    omega

/-- Full-rectangle boundary counterexample for the left inverse `leftInvPart` at
$(n, m) = (2, 3)$: for `RectPartition.full 2 3` (i.e., $(3, 3)$), one has
`leftInvPart (partToSuperVec (RectPartition.full 2 3)) = RectPartition.empty 2 3` and
`RectPartition.empty 2 3 ≠ RectPartition.full 2 3`. -/
theorem erratum_ch1_counterexample :
    leftInvPart (partToSuperVec (RectPartition.full 2 3)) = RectPartition.empty 2 3 ∧
      RectPartition.empty 2 3 ≠ RectPartition.full 2 3 := by
  refine ⟨?_, by decide⟩
  have h1 : partToSuperVec (RectPartition.full 2 3) =
      partToSuperVec (RectPartition.empty 2 3) + constSuperVec (6 : ℤ) := by
    rw [partToSuperVec_full, partToSuperVec_empty]
    norm_num
  have hzero : zeroEntrySet (partToSuperVec (RectPartition.full 2 3)) =
      zeroEntrySet (partToSuperVec (RectPartition.empty 2 3)) := by
    ext p
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, svHyperplane_add_const]
  have hscore : ∀ mu : RectPartition 2 3,
      pathSupportScore (partToSuperVec (RectPartition.full 2 3)) mu =
        pathSupportScore (partToSuperVec (RectPartition.empty 2 3)) mu := by
    intro mu
    simp only [pathSupportScore_def]
    rw [hzero]
  have hleft_eq : leftInvPart (partToSuperVec (RectPartition.full 2 3)) =
      leftInvPart (partToSuperVec (RectPartition.empty 2 3)) := by
    simp only [leftInvPart_def]
    simp only [hscore]
  rw [hleft_eq]
  exact leftInvPart_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide) (by decide)

/-- Full-rectangle boundary counterexample for the zero-support recurrence at $(n, m) = (2, 3)$,
$\lambda = (3, 2)$, and outer corner `(0, 2)` ($\alpha = \varepsilon_1 - \delta_3$): adding
`(0, 2)` reaches the full rectangle `(3, 3)`, neither upward nor rightward neighbor of `(0, 2)`
exists inside $2 \times 3$, `Z \ {(0, 2)} = ∅`, yet `(1, 0)` ($\varepsilon_2 - \delta_1$)
belongs to the stepped zero-support set `Z'`, so `¬ (Z' ⊆ Z \ {(0, 2)})`. -/
theorem erratum_le1_counterexample :
    let lam : RectPartition 2 3 :=
      { parts := fun i ↦ if i.1 = 0 then 3 else 2
        antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
        le_cols := fun i ↦ by fin_cases i <;> decide }
    let i : Fin 2 := ⟨0, by omega⟩
    let j : Fin 3 := ⟨2, by omega⟩
    let Z := zeroSupportSet (partToSuperVec lam)
    let Z' := zeroSupportSet (svStep (IsoRoot.pos i j) (partToSuperVec lam))
    lam.IsOuterCorner i j ∧
      (¬ (0 < i.1) ∧ ¬ (j.1 + 1 < 3)) ∧
      Z \ {(i, j)} = ∅ ∧
      (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ Z' ∧
      ¬ (Z' ⊆ Z \ {(i, j)}) := by
  dsimp only
  set lam : RectPartition 2 3 :=
    { parts := fun i ↦ if i.1 = 0 then 3 else 2
      antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
      le_cols := fun i ↦ by fin_cases i <;> decide }
  let i : Fin 2 := ⟨0, by omega⟩
  let j : Fin 3 := ⟨2, by omega⟩
  have houter : lam.IsOuterCorner i j := ⟨by decide, by decide⟩
  have hZ : zeroSupportSet (partToSuperVec lam) = {(i, j)} := by
    rw [zeroSupportSet_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide) (by decide)]
    decide
  have hZ_diff : zeroSupportSet (partToSuperVec lam) \ {(i, j)} = ∅ := by
    rw [hZ, Finset.sdiff_self]
  have hadd : lam.addCorner i j = RectPartition.full 2 3 := by
    ext q
    rw [RectPartition.addCorner_parts_of_isOuterCorner houter]
    fin_cases q <;> decide
  have hstep : svStep (IsoRoot.pos i j) (partToSuperVec lam) =
      partToSuperVec (RectPartition.full 2 3) := by
    have hdom : lam ∈ cornerDomain (IsoRoot.pos i j) := by
      simpa [cornerDomain_def, IsoRoot.pos_def] using houter
    have h1 := partToSuperVec_cornerStep (r := IsoRoot.pos i j) hdom
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte, hadd] at h1
    simpa [IsoRoot.pos_def] using h1.symm
  have hzero_full : zeroEntrySet (partToSuperVec (RectPartition.full 2 3)) =
      zeroEntrySet (partToSuperVec (RectPartition.empty 2 3)) := by
    have h1 : partToSuperVec (RectPartition.full 2 3) =
        partToSuperVec (RectPartition.empty 2 3) + constSuperVec (6 : ℤ) := by
      rw [partToSuperVec_full, partToSuperVec_empty]
      norm_num
    ext p
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, svHyperplane_add_const]
  have hZ'_eq : zeroSupportSet (svStep (IsoRoot.pos i j) (partToSuperVec lam)) =
      {(⟨1, by omega⟩, ⟨0, by omega⟩)} := by
    have hleft : leftInvPart (partToSuperVec (RectPartition.empty 2 3)) =
        RectPartition.empty 2 3 :=
      leftInvPart_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide)
        (by decide : RectPartition.empty 2 3 ≠ RectPartition.full 2 3)
    have hzs : zeroSupportSet (partToSuperVec (RectPartition.empty 2 3)) =
        outerCornerSet (RectPartition.empty 2 3) :=
      zeroSupportSet_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide)
        (by decide : RectPartition.empty 2 3 ≠ RectPartition.full 2 3)
    rw [zeroSupportSet_def, hleft] at hzs
    rw [hstep, zeroSupportSet_def, erratum_ch1_counterexample.1, hzero_full, hzs]
    decide
  refine ⟨houter, by decide, hZ_diff, ?_, ?_⟩
  · rw [hZ'_eq]
    simp
  · rw [hZ'_eq, hZ_diff]
    simp

/-- Full-rectangle boundary counterexample for corner-step equivariance of `leftInvPart` at
$(n, m) = (2, 3)$, $\lambda = (3, 2)$, and outer corner `(0, 2)` ($\varepsilon_1 - \delta_3$):
`(0, 2)` is an outer corner of $\lambda$ and `leftInvPart (partToSuperVec lam) = lam`, yet
`leftInvPart (svStep (IsoRoot.pos 0 2) (partToSuperVec lam)) ≠ lam.addCorner 0 2`. -/
theorem erratum_Th1_counterexample :
    let lam : RectPartition 2 3 :=
      { parts := fun i ↦ if i.1 = 0 then 3 else 2
        antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
        le_cols := fun i ↦ by fin_cases i <;> decide }
    let i : Fin 2 := ⟨0, by omega⟩
    let j : Fin 3 := ⟨2, by omega⟩
    lam.IsOuterCorner i j ∧
      leftInvPart (partToSuperVec lam) = lam ∧
      leftInvPart (svStep (IsoRoot.pos i j) (partToSuperVec lam)) ≠ lam.addCorner i j := by
  dsimp only
  set lam : RectPartition 2 3 :=
    { parts := fun i ↦ if i.1 = 0 then 3 else 2
      antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
      le_cols := fun i ↦ by fin_cases i <;> decide }
  let i : Fin 2 := ⟨0, by omega⟩
  let j : Fin 3 := ⟨2, by omega⟩
  have houter : lam.IsOuterCorner i j := ⟨by decide, by decide⟩
  have hadd : lam.addCorner i j = RectPartition.full 2 3 := by
    ext q
    rw [RectPartition.addCorner_parts_of_isOuterCorner houter]
    fin_cases q <;> decide
  have hstep : svStep (IsoRoot.pos i j) (partToSuperVec lam) =
      partToSuperVec (RectPartition.full 2 3) := by
    have hdom : lam ∈ cornerDomain (IsoRoot.pos i j) := by
      simpa [cornerDomain_def, IsoRoot.pos_def] using houter
    have h1 := partToSuperVec_cornerStep (r := IsoRoot.pos i j) hdom
    simp only [cornerStep_def, IsoRoot.pos_def, ↓reduceIte, hadd] at h1
    simpa [IsoRoot.pos_def] using h1.symm
  refine ⟨houter, ?_, ?_⟩
  · exact leftInvPart_partToSuperVec (by omega : 0 < 2) (by omega : 0 < 3) (by decide) (by decide)
  · rw [hstep, hadd, erratum_ch1_counterexample.1]
    exact erratum_ch1_counterexample.2

/-- Counterexample at $(n, m) = (3, 4)$ and $\lambda = (4, 3, 3)$: $\lambda$ has exactly one
outer corner (`(outerCornerSet lam).card = 1`), neither $4$ nor $3$ divides $|\lambda| = 10$,
and `zeroEntrySet (partToSuperVec lam)` has cardinality $2$. -/
theorem erratum_dbc_counterexample :
    let lam : RectPartition 3 4 :=
      { parts := fun i ↦ if i.1 = 0 then 4 else 3
        antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
        le_cols := fun i ↦ by fin_cases i <;> decide }
    (outerCornerSet lam).card = 1 ∧
      ¬ (4 ∣ lam.card ∨ 3 ∣ lam.card) ∧
      (zeroEntrySet (partToSuperVec lam)).card = 2 := by
  dsimp only
  set lam : RectPartition 3 4 :=
    { parts := fun i ↦ if i.1 = 0 then 4 else 3
      antitone := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all
      le_cols := fun i ↦ by fin_cases i <;> decide }
  have hcard : lam.card = 10 := by decide
  refine ⟨by decide, by rw [hcard]; decide, ?_⟩
  have hset : zeroEntrySet (partToSuperVec lam) =
      {(⟨1, by omega⟩, ⟨3, by omega⟩), (⟨2, by omega⟩, ⟨0, by omega⟩)} := by
    ext ⟨i, j⟩
    simp only [zeroEntrySet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [partToSuperVec_mem_svHyperplane_pos_iff (by omega : 0 < 3) (by omega : 0 < 4) (by decide)]
    simp only [RectPartition.IsOuterCorner_def, RectPartition.IsRowFull_def,
      RectPartition.IsColFull_def]
    fin_cases i <;> fin_cases j <;> decide
  rw [hset]
  decide

end ErrataWitnesses

end Papers.arxiv_2412_16259
