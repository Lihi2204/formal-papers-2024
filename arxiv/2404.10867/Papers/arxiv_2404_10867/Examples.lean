module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.BowenFormula
public import Papers.arxiv_2404_10867.SurjectiveBranches

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Section 8: Examples and Applications (Part 1)

Formalization of Section 8 (`main.tex:1255-1444, 1509-1522`) of *Unifying topological entropy
notions for piecewise continuous maps on the interval* (`arXiv:2404.10867`); Example `\ref{ANZIE}`
(`main.tex:1446-1507`, `fig:GABRIELA`) is formalized in `ExampleAnzie.lean`.

## Main declarations

- **Example `\ref{MAGDA}` (`main.tex:1259-1430`, `fig:JULIANA`)**:
  - `pcEntropy_eq_log_two_of_two_surj_pieces`: every 2-piece strictly monotone `PcMap` with dense
    branch images has topological entropy `log 2`.
  - `tentMap`, `tentMap_apply`, `mem_boundarySet_tentMap_iff`, `pcEntropy_tentMap`: the full tent
    map on `[0, 1]` has topological entropy `log 2`.
  - `lorenzTwoPieceMap`, `pcEntropy_lorenzTwoPieceMap`: a 2-piece nonlinear Lorenz-type map with
    unequal piece lengths (`1/3` and `2/3`) and non-uniform slope has topological entropy `log 2`.
- **Example `\ref{MOD.N}` (`main.tex:1432-1444`)**:
  - `modNMap`, `modNMap_apply_first`, `modNMap_apply_mid`, `modNMap_apply_last`,
    `pcEntropy_modNMap`, `pcEntropy_modNMap_two`: for `N ≥ 2`, the piecewise linear map
    `T_N(x) = N x - j` on `[j/N, (j+1)/N)` (`0 ≤ j ≤ N - 2`) and `N x - N + 1` on
    `[(N-1)/N, 1]` has topological entropy `log N` (and `T_2` is the discontinuous doubling map
    with entropy `log 2`).
- **Example `\ref{IET}` (`main.tex:1509-1511`)**:
  - `isPiecewiseInjective_of_injective`, `pcEntropy_eq_zero_of_bijective`,
    `not_isTopConj_of_bijective_of_pos_pcEntropy`: every bijective `PcMap` (such as a generalized
    interval exchange transformation) has zero topological entropy and cannot be topologically
    conjugate to any map of positive entropy.
  - `ietThreeMap`, `bijective_ietThreeMap`, `pcEntropy_ietThreeMap`: a concrete 3-piece
    bijective interval exchange transformation on `[0, 1]`.
- **Injective piecewise contracting interval maps (`main.tex:1513-1521`)**:
  - `IsPiecewiseInjective.lapEntropy_eq_zero`,
    `IsPiecewiseInjective.tendsto_metricSep_zero_of_homeomorph`,
    `IsPiecewiseInjective.tendsto_metricSpan_zero_of_homeomorph`: every piecewise injective
    `PcMap` has zero singular entropy, zero topological entropy, and zero Bowen entropy with
    respect to every metric generating the topology of `[a, b]`.
  - `injectiveContractingMap`, `injective_injectiveContractingMap`,
    `lipschitzOnWith_injectiveContractingMap`, `strictAntiOn_injectiveContractingMap_one`,
    `pcEntropy_injectiveContractingMap`: a concrete injective piecewise contracting map with one
    increasing and one decreasing branch.

## Source correspondence

- `main.tex:1259-1430`:
  `pcEntropy_eq_log_two_of_two_surj_pieces`, `tentMap`, `lorenzTwoPieceMap`.
- `main.tex:1432-1444`: `modNMap`, `pcEntropy_modNMap`, `pcEntropy_modNMap_two`.
- `main.tex:1509-1511`: `pcEntropy_eq_zero_of_bijective`,
  `not_isTopConj_of_bijective_of_pos_pcEntropy`, `ietThreeMap`.
- `main.tex:1513-1521`: `IsPiecewiseInjective.lapEntropy_eq_zero`,
  `IsPiecewiseInjective.tendsto_metricSep_zero_of_homeomorph`,
  `IsPiecewiseInjective.tendsto_metricSpan_zero_of_homeomorph`, `injectiveContractingMap`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped ENNReal Topology

section SubdivisionBuilder

private lemma continuousOn_Icc_of_val {S : Set (Set.Icc (0 : ℝ) 1)}
    {g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} {h : ℝ → ℝ}
    (hcont : Continuous h) (heq : ∀ x ∈ S, (g x : ℝ) = h (x : ℝ)) :
    ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk (f := fun x : S ↦ (g x.1 : ℝ)) ?_ (fun x ↦ (g x.1).2)
  exact (hcont.comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun x ↦
    (heq x.1 x.2).symm

private lemma closure_eq_univ_of_Ioo_subset {a b : ℝ} {hab : a < b}
    {S : Set (Set.Icc a b)} (hIoo : ∀ y : Set.Icc a b, a < (y : ℝ) → (y : ℝ) < b → y ∈ S) :
    closure S = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := min ((b - a) / 4) (ε / 2)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (b - a) / 4 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  by_cases hy : (y : ℝ) ≤ (a + b) / 2
  · let z : Set.Icc a b := ⟨(y : ℝ) + δ, ⟨by linarith [y.2.1], by linarith⟩⟩
    refine ⟨z, hIoo z (by dsimp [z]; linarith [y.2.1]) (by dsimp [z]; linarith), ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [z]
    rw [show (y : ℝ) - ((y : ℝ) + δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
    linarith
  · let z : Set.Icc a b := ⟨(y : ℝ) - δ, ⟨by linarith, by linarith [y.2.2]⟩⟩
    refine ⟨z, hIoo z (by dsimp [z]; linarith) (by dsimp [z]; linarith [y.2.2]), ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [z]
    rw [show (y : ℝ) - ((y : ℝ) - δ) = δ by ring, abs_of_pos hδpos]
    linarith

private def subdivPiece (N : ℕ) (s : Fin (N + 1) → ℝ) (i : Fin N) : Set (Set.Icc (0 : ℝ) 1) :=
  if i.1 = 0 then
    {x | (x : ℝ) < s i.succ}
  else if i.1 + 1 = N then
    {x | s i.castSucc < (x : ℝ)}
  else
    {x | s i.castSucc < (x : ℝ) ∧ (x : ℝ) < s i.succ}

private lemma subdivPiece_lt_succ {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs1 : s (Fin.last N) = 1) {i : Fin N} {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ subdivPiece N s i) :
    (x : ℝ) ≤ s i.succ ∧ (i.1 + 1 < N → (x : ℝ) < s i.succ) := by
  unfold subdivPiece at hx
  split_ifs at hx with h0 hL
  · exact ⟨hx.le, fun _ ↦ hx⟩
  · have hsucc : i.succ = Fin.last N := Fin.ext (by simp [Fin.last, hL])
    exact ⟨by rw [hsucc, hs1]; exact x.2.2, fun hlt ↦ by omega⟩
  · exact ⟨hx.2.le, fun _ ↦ hx.2⟩

private lemma subdivPiece_castSucc_le {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs0 : s 0 = 0) {i : Fin N} {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ subdivPiece N s i) :
    s i.castSucc ≤ (x : ℝ) ∧ (0 < i.1 → s i.castSucc < (x : ℝ)) := by
  unfold subdivPiece at hx
  split_ifs at hx with h0 hL
  · have hcast : i.castSucc = 0 := Fin.ext (by simp [h0])
    exact ⟨by rw [hcast, hs0]; exact x.2.1, fun hlt ↦ by omega⟩
  · exact ⟨hx.le, fun _ ↦ hx⟩
  · exact ⟨hx.1.le, fun _ ↦ hx.1⟩

private lemma subdivPiece_sorted {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : StrictMono s) (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1)
    {i j : Fin N} (hij : i < j) {x y : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ subdivPiece N s i) (hy : y ∈ subdivPiece N s j) : x < y := by
  have hiL : i.1 + 1 < N := by
    have := j.isLt
    rw [Fin.lt_def] at hij
    omega
  have hj0 : 0 < j.1 := by
    rw [Fin.lt_def] at hij
    omega
  have hxlt : (x : ℝ) < s i.succ := (subdivPiece_lt_succ hs1 hx).2 hiL
  have hyle : s j.castSucc < (y : ℝ) := (subdivPiece_castSucc_le hs0 hy).2 hj0
  have hle : s i.succ ≤ s j.castSucc := hs.monotone (by
    rw [Fin.le_def]; dsimp; rw [Fin.lt_def] at hij; omega)
  exact Subtype.coe_lt_coe.mp (lt_of_lt_of_le hxlt (hle.trans hyle.le))

private lemma mem_subdivPiece_of_Ioo {N : ℕ} {s : Fin (N + 1) → ℝ} {i : Fin N}
    {x : Set.Icc (0 : ℝ) 1} (h1 : s i.castSucc < (x : ℝ)) (h2 : (x : ℝ) < s i.succ) :
    x ∈ subdivPiece N s i := by
  unfold subdivPiece
  split_ifs with h0 hL
  · exact h2
  · exact h1
  · exact ⟨h1, h2⟩

private noncomputable def mkStrictMonoPcMap {N : ℕ} (hN : 2 ≤ N)
    (s : Fin (N + 1) → ℝ) (hs : StrictMono s) (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1)
    (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hcont : ∀ i : Fin N, ContinuousOn g (subdivPiece N s i))
    (hmono : ∀ i : Fin N, StrictMonoOn g (subdivPiece N s i) ∨
      StrictAntiOn g (subdivPiece N s i)) :
    PcMap (zero_lt_one' ℝ) where
  toFun := g
  numPieces := N
  one_le_numPieces := by omega
  pieces := subdivPiece N s
  isOpen_piece i := by
    unfold subdivPiece
    split_ifs with h0 hL
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
    · exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
  nonempty_piece i := by
    have hlt : s i.castSucc < s i.succ := hs (by simp [Fin.lt_def])
    have h0le : (0 : ℝ) ≤ s i.castSucc := hs0 ▸ hs.monotone (Fin.zero_le _)
    have h1ge : s i.succ ≤ (1 : ℝ) := hs1 ▸ hs.monotone (Fin.le_last _)
    let m : Set.Icc (0 : ℝ) 1 := ⟨(s i.castSucc + s i.succ) / 2, ⟨by linarith, by linarith⟩⟩
    exact ⟨m, mem_subdivPiece_of_Ioo (by dsimp [m]; linarith) (by dsimp [m]; linarith)⟩
  ordConnected_piece i := by
    unfold subdivPiece
    split_ifs with h0 hL
    · exact ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy⟩
    · exact ⟨fun _ hx _ _ _ hz ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mp hz.1)⟩
    · exact ⟨fun _ hx _ hy _ hz ↦
        ⟨lt_of_lt_of_le hx.1 (Subtype.coe_le_coe.mp hz.1),
         lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy.2⟩⟩
  pairwise_disjoint i j hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        (subdivPiece_sorted hs hs0 hs1 hlt hxi hxj).ne rfl
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        (subdivPiece_sorted hs hs0 hs1 hgt hxj hxi).ne rfl
  iUnion_closure_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx1 : (x : ℝ) = 1
    · let iL : Fin N := ⟨N - 1, by omega⟩
      refine ⟨iL, subset_closure ?_⟩
      unfold subdivPiece
      have hne0 : iL.1 ≠ 0 := by dsimp [iL]; omega
      have heqL : iL.1 + 1 = N := by dsimp [iL]; omega
      simp only [hne0, ↓reduceIte, heqL, Set.mem_ofPred_eq, hx1]
      rw [← hs1]
      exact hs (by rw [Fin.lt_def]; dsimp [iL, Fin.last]; omega)
    · have hxlt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
      let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (x : ℝ) < s k.succ
      have hSne : S.Nonempty := by
        refine ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N :=
          Fin.ext (by simp [Fin.last]; omega)
        rwa [hsucc, hs1]
      let k : Fin N := S.min' hSne
      have hk_mem : k ∈ S := Finset.min'_mem S hSne
      have hk_lt : (x : ℝ) < s k.succ := (Finset.mem_filter.mp hk_mem).2
      have hk_le : s k.castSucc ≤ (x : ℝ) := by
        by_cases hk0 : k.1 = 0
        · have hcast : k.castSucc = 0 := Fin.ext (by simp [hk0])
          rw [hcast, hs0]
          exact x.2.1
        · by_contra hgt
          push Not at hgt
          let k' : Fin N := ⟨k.1 - 1, by omega⟩
          have hk'succ : k'.succ = k.castSucc := Fin.ext (by dsimp [k']; omega)
          have hk'S : k' ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hk'succ]⟩
          have hmin : k ≤ k' := Finset.min'_le S k' hk'S
          rw [Fin.le_def] at hmin
          dsimp [k'] at hmin
          omega
      refine ⟨k, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      let δ : ℝ := min ((s k.succ - (x : ℝ)) / 2) (ε / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ (s k.succ - (x : ℝ)) / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / 2 := min_le_right _ _
      have hs1_le : s k.succ ≤ 1 := hs1 ▸ hs.monotone (Fin.le_last _)
      let z : Set.Icc (0 : ℝ) 1 := ⟨(x : ℝ) + δ, ⟨by linarith [x.2.1], by linarith⟩⟩
      refine ⟨z, mem_subdivPiece_of_Ioo (by dsimp [z]; linarith) (by dsimp [z]; linarith), ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp [z]
      rw [show (x : ℝ) - ((x : ℝ) + δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
      linarith
  continuousOn_piece := hcont
  finite_crit i := by
    refine Set.Finite.subset Set.finite_empty fun x hx ↦ ?_
    rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
    have hopen : IsOpen (subdivPiece N s i) := by
      unfold subdivPiece
      split_ifs with h0 hL
      · exact isOpen_lt continuous_subtype_val continuous_const
      · exact isOpen_lt continuous_const continuous_subtype_val
      · exact (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
    have hinj : Set.InjOn g (subdivPiece N s i) := by
      rcases hmono i with hm | ha
      · exact hm.injOn
      · exact ha.injOn
    exact hnot ⟨(hcont i).continuousAt (hopen.mem_nhds hxi),
      subdivPiece N s i, hopen.mem_nhds hxi, hinj.mono Set.inter_subset_left⟩
  sorted := fun hij _ hx _ hy ↦ subdivPiece_sorted hs hs0 hs1 hij hx hy
  continuousAt_bot := by
    let i0 : Fin N := ⟨0, by omega⟩
    have hmem : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ subdivPiece N s i0 := by
      unfold subdivPiece
      simp only [i0, ↓reduceIte, Set.mem_ofPred_eq]
      rw [← hs0]
      exact hs (by simp [Fin.lt_def])
    have hopen : IsOpen (subdivPiece N s i0) := by
      unfold subdivPiece
      simp only [i0, ↓reduceIte]
      exact isOpen_lt continuous_subtype_val continuous_const
    exact (hcont i0).continuousAt (hopen.mem_nhds hmem)
  continuousAt_top := by
    let iL : Fin N := ⟨N - 1, by omega⟩
    have hne0 : iL.1 ≠ 0 := by dsimp [iL]; omega
    have heqL : iL.1 + 1 = N := by dsimp [iL]; omega
    have hmem : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ subdivPiece N s iL := by
      unfold subdivPiece
      simp only [hne0, ↓reduceIte, heqL, Set.mem_ofPred_eq]
      rw [← hs1]
      exact hs (by rw [Fin.lt_def]; dsimp [iL, Fin.last]; omega)
    have hopen : IsOpen (subdivPiece N s iL) := by
      unfold subdivPiece
      simp only [hne0, ↓reduceIte, heqL]
      exact isOpen_lt continuous_const continuous_subtype_val
    exact (hcont iL).continuousAt (hopen.mem_nhds hmem)
  bot_mem_piece_zero := by
    unfold subdivPiece
    simp only [↓reduceIte, Set.mem_ofPred_eq]
    rw [← hs0]
    exact hs (by simp [Fin.lt_def])
  top_mem_piece_last := by
    unfold subdivPiece
    have hne0 : N - 1 ≠ 0 := by omega
    have heqL : N - 1 + 1 = N := by omega
    simp only [hne0, ↓reduceIte, heqL, Set.mem_ofPred_eq]
    rw [← hs1]
    exact hs (by rw [Fin.lt_def]; dsimp [Fin.last]; omega)

private lemma isPiecewiseStrictMono_mkStrictMonoPcMap {N : ℕ} (hN : 2 ≤ N)
    (s : Fin (N + 1) → ℝ) (hs : StrictMono s) (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1)
    (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    (hcont : ∀ i : Fin N, ContinuousOn g (subdivPiece N s i))
    (hmono : ∀ i : Fin N, StrictMonoOn g (subdivPiece N s i) ∨
      StrictAntiOn g (subdivPiece N s i)) :
    IsPiecewiseStrictMono (mkStrictMonoPcMap hN s hs hs0 hs1 g hcont hmono) :=
  isPiecewiseStrictMono_iff.mpr hmono

private def twoCutSubdiv (c : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => c
  | 2 => 1

private lemma strictMono_twoCutSubdiv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    StrictMono (twoCutSubdiv c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [twoCutSubdiv]

private lemma subdivPiece_twoCutSubdiv_zero {c : ℝ} (x : Set.Icc (0 : ℝ) 1) :
    x ∈ subdivPiece 2 (twoCutSubdiv c) 0 ↔ (x : ℝ) < c := by
  simp [subdivPiece, twoCutSubdiv]

private lemma subdivPiece_twoCutSubdiv_one {c : ℝ} (x : Set.Icc (0 : ℝ) 1) :
    x ∈ subdivPiece 2 (twoCutSubdiv c) 1 ↔ c < (x : ℝ) := by
  simp [subdivPiece, twoCutSubdiv]

end SubdivisionBuilder

section ExampleMagda

/-- `Example \ref{MAGDA}` (`main.tex:1259-1260`, `fig:JULIANA`): every 2-piece strictly monotone
`PcMap` with dense branch images (`closure (f '' f.pieces i) = Set.univ` for both pieces) has
topological entropy `log 2`. -/
theorem pcEntropy_eq_log_two_of_two_surj_pieces {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (h2 : f.numPieces = 2) (hf : IsPiecewiseStrictMono f)
    (hsurj : ∀ i : Fin f.numPieces, closure (f '' f.pieces i) = Set.univ) :
    pcEntropy f Set.univ = ((Real.log 2 : ℝ) : EReal) := by
  rw [hf.pcEntropy_eq_log_numPieces hsurj, h2]
  norm_num

private noncomputable def tentFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if h : (x : ℝ) ≤ 1 / 2 then
    ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
  else
    ⟨2 - 2 * (x : ℝ), ⟨by linarith [x.2.2], by linarith⟩⟩

/-- The full tent map on `[0, 1]` with two strictly monotone continuity pieces `[0, 1/2)` and
`(1/2, 1]` (`Example \ref{MAGDA}`, `main.tex:1259-1260`). -/
noncomputable def tentMap : PcMap (zero_lt_one' ℝ) :=
  mkStrictMonoPcMap (N := 2) le_rfl (twoCutSubdiv (1 / 2))
    (strictMono_twoCutSubdiv (by norm_num) (by norm_num)) rfl rfl tentFun
    (fun i ↦ by
      fin_cases i
      · exact continuousOn_Icc_of_val (h := fun r ↦ 2 * r) (by fun_prop) fun x hx ↦ by
          have hx' : (x : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero x).mp hx
          simp only [tentFun, hx'.le, ↓reduceDIte]
      · exact continuousOn_Icc_of_val (h := fun r ↦ 2 - 2 * r) (by fun_prop) fun x hx ↦ by
          have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
          simp only [tentFun, not_le.mpr hx', ↓reduceDIte])
    (fun i ↦ by
      fin_cases i
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : (x : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero x).mp hx
        have hy' : (y : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [tentFun, hx'.le, hy'.le, ↓reduceDIte]
        linarith
      · refine Or.inr fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
        have hy' : 1 / 2 < (y : ℝ) := (subdivPiece_twoCutSubdiv_one y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [tentFun, not_le.mpr hx', not_le.mpr hy', ↓reduceDIte]
        linarith)

/-- Value formula for `tentMap` on `[0, 1]`. -/
theorem tentMap_apply (x : Set.Icc (0 : ℝ) 1) :
    (tentMap x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 2 * (x : ℝ) else 2 - 2 * (x : ℝ) := by
  change (tentFun x : ℝ) = _
  by_cases h : (x : ℝ) ≤ 1 / 2
  · simp only [tentFun, h, ↓reduceDIte, ↓reduceIte]
  · simp only [tentFun, h, ↓reduceDIte, ↓reduceIte]

/-- Boundary set characterization for `tentMap`: `Δ_{tentMap} = {1/2}`. -/
theorem mem_boundarySet_tentMap_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ tentMap.boundarySet ↔ (x : ℝ) = 1 / 2 := by
  rw [← not_iff_not, ← PcMap.mem_iUnion_pieces_iff, Set.mem_iUnion]
  simp only [tentMap, mkStrictMonoPcMap, Fin.exists_fin_two, subdivPiece_twoCutSubdiv_zero,
    subdivPiece_twoCutSubdiv_one]
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

/-- The full tent map has topological entropy `log 2` (`Example \ref{MAGDA}`,
`main.tex:1259-1260`). -/
theorem pcEntropy_tentMap :
    pcEntropy tentMap Set.univ = ((Real.log 2 : ℝ) : EReal) := by
  refine pcEntropy_eq_log_two_of_two_surj_pieces rfl
    (isPiecewiseStrictMono_mkStrictMonoPcMap ..) fun i ↦ ?_
  fin_cases i
  · refine closure_eq_univ_of_Ioo_subset (hab := zero_lt_one' ℝ) fun y hy0 hy1 ↦ ?_
    let x : Set.Icc (0 : ℝ) 1 := ⟨(y : ℝ) / 2, ⟨by linarith, by linarith⟩⟩
    refine ⟨x, (subdivPiece_twoCutSubdiv_zero x).mpr (by dsimp [x]; linarith), Subtype.ext ?_⟩
    rw [tentMap_apply]
    have hxle : (x : ℝ) ≤ 1 / 2 := by dsimp [x]; linarith
    simp only [hxle, ↓reduceIte, x]
    ring
  · refine closure_eq_univ_of_Ioo_subset (hab := zero_lt_one' ℝ) fun y hy0 hy1 ↦ ?_
    let x : Set.Icc (0 : ℝ) 1 := ⟨1 - (y : ℝ) / 2, ⟨by linarith, by linarith⟩⟩
    refine ⟨x, (subdivPiece_twoCutSubdiv_one x).mpr (by dsimp [x]; linarith), Subtype.ext ?_⟩
    rw [tentMap_apply]
    have hxgt : ¬ (x : ℝ) ≤ 1 / 2 := by dsimp [x]; linarith
    simp only [hxgt, ↓reduceIte, x]
    ring

private noncomputable def lorenzTwoPieceFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if h : (x : ℝ) ≤ 1 / 3 then
    ⟨9 * (x : ℝ) ^ 2, ⟨by positivity, by nlinarith [x.2.1]⟩⟩
  else
    ⟨(9 / 4) * ((x : ℝ) - 1 / 3) ^ 2, ⟨by positivity, by nlinarith [x.2.2]⟩⟩

/-- A 2-piece nonlinear Lorenz-type map on `[0, 1]` with unequal piece lengths (`1/3` and `2/3`)
and non-uniform slope (`f(x) = 9 x²` on `[0, 1/3]`, `f(x) = (9/4)(x - 1/3)²` on `(1/3, 1]`),
witnessing the remark in `Example \ref{MAGDA}` (`main.tex:1259-1260`, `fig:JULIANA`). -/
noncomputable def lorenzTwoPieceMap : PcMap (zero_lt_one' ℝ) :=
  mkStrictMonoPcMap (N := 2) le_rfl (twoCutSubdiv (1 / 3))
    (strictMono_twoCutSubdiv (by norm_num) (by norm_num)) rfl rfl lorenzTwoPieceFun
    (fun i ↦ by
      fin_cases i
      · exact continuousOn_Icc_of_val (h := fun r ↦ 9 * r ^ 2) (by fun_prop) fun x hx ↦ by
          have hx' : (x : ℝ) < 1 / 3 := (subdivPiece_twoCutSubdiv_zero x).mp hx
          simp only [lorenzTwoPieceFun, hx'.le, ↓reduceDIte]
      · exact continuousOn_Icc_of_val (h := fun r ↦ (9 / 4) * (r - 1 / 3) ^ 2) (by fun_prop)
          fun x hx ↦ by
            have hx' : 1 / 3 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
            simp only [lorenzTwoPieceFun, not_le.mpr hx', ↓reduceDIte])
    (fun i ↦ by
      fin_cases i
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : (x : ℝ) < 1 / 3 := (subdivPiece_twoCutSubdiv_zero x).mp hx
        have hy' : (y : ℝ) < 1 / 3 := (subdivPiece_twoCutSubdiv_zero y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [lorenzTwoPieceFun, hx'.le, hy'.le, ↓reduceDIte]
        nlinarith [x.2.1, y.2.1]
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : 1 / 3 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
        have hy' : 1 / 3 < (y : ℝ) := (subdivPiece_twoCutSubdiv_one y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [lorenzTwoPieceFun, not_le.mpr hx', not_le.mpr hy', ↓reduceDIte]
        nlinarith)

/-- `lorenzTwoPieceMap` has topological entropy `log 2` (`Example \ref{MAGDA}`,
`main.tex:1259-1260`). -/
theorem pcEntropy_lorenzTwoPieceMap :
    pcEntropy lorenzTwoPieceMap Set.univ = ((Real.log 2 : ℝ) : EReal) := by
  refine pcEntropy_eq_log_two_of_two_surj_pieces rfl
    (isPiecewiseStrictMono_mkStrictMonoPcMap ..) fun i ↦ ?_
  fin_cases i
  · refine closure_eq_univ_of_Ioo_subset (hab := zero_lt_one' ℝ) fun y hy0 hy1 ↦ ?_
    have hsq_pos : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr hy0
    have hsq_lt : Real.sqrt (y : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    let x : Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt (y : ℝ) / 3, ⟨by linarith, by linarith⟩⟩
    refine ⟨x, (subdivPiece_twoCutSubdiv_zero x).mpr (by dsimp [x]; linarith), Subtype.ext ?_⟩
    change (lorenzTwoPieceFun x : ℝ) = (y : ℝ)
    have hxle : (x : ℝ) ≤ 1 / 3 := by dsimp [x]; linarith
    simp only [lorenzTwoPieceFun, hxle, ↓reduceDIte]
    dsimp [x]
    rw [div_pow, Real.sq_sqrt hy0.le]
    ring
  · refine closure_eq_univ_of_Ioo_subset (hab := zero_lt_one' ℝ) fun y hy0 hy1 ↦ ?_
    have hsq_pos : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr hy0
    have hsq_lt : Real.sqrt (y : ℝ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 3 + (2 / 3) * Real.sqrt (y : ℝ), ⟨by linarith, by linarith⟩⟩
    refine ⟨x, (subdivPiece_twoCutSubdiv_one x).mpr (by dsimp [x]; linarith), Subtype.ext ?_⟩
    change (lorenzTwoPieceFun x : ℝ) = (y : ℝ)
    have hxgt : ¬ (x : ℝ) ≤ 1 / 3 := by dsimp [x]; linarith
    simp only [lorenzTwoPieceFun, hxgt, ↓reduceDIte]
    dsimp [x]
    have hsub : 1 / 3 + 2 / 3 * Real.sqrt (y : ℝ) - 1 / 3 = (2 / 3) * Real.sqrt (y : ℝ) := by ring
    rw [hsub, mul_pow, Real.sq_sqrt hy0.le]
    ring

end ExampleMagda

section ExampleModN

private noncomputable def modNSubdiv (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k.1 : ℝ) / (N : ℝ)

private lemma strictMono_modNSubdiv {N : ℕ} (hN : 2 ≤ N) : StrictMono (modNSubdiv N) := by
  intro i j hij
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) hNpos

private noncomputable def modNFun (N : ℕ) (hN : 2 ≤ N) (x : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  let j : ℕ := min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1)
  ⟨(N : ℝ) * (x : ℝ) - (j : ℝ), ⟨by
      have h0 : 0 ≤ (N : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg N) x.2.1
      have hle : (j : ℝ) ≤ (N : ℝ) * (x : ℝ) :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0)
      linarith, by
      by_cases hfl : ⌊(N : ℝ) * (x : ℝ)⌋₊ ≤ N - 1
      · have hj : j = ⌊(N : ℝ) * (x : ℝ)⌋₊ := min_eq_left hfl
        have hlt : (N : ℝ) * (x : ℝ) < (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hj]
        linarith
      · have hj : j = N - 1 := min_eq_right (le_of_not_ge hfl)
        have h1N : 1 ≤ N := by omega
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub h1N, Nat.cast_one]
        have hmul : (N : ℝ) * (x : ℝ) ≤ (N : ℝ) := by
          nlinarith [x.2.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        rw [hj, hcast]
        linarith⟩⟩

private lemma modNFun_eq_on_piece {N : ℕ} (hN : 2 ≤ N) (i : Fin N) {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ subdivPiece N (modNSubdiv N) i) :
    (modNFun N hN x : ℝ) = (N : ℝ) * (x : ℝ) - (i.1 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs0 : modNSubdiv N 0 = 0 := by simp [modNSubdiv]
  have hs1 : modNSubdiv N (Fin.last N) = 1 := by
    simp [modNSubdiv, div_self hNpos.ne']
  have hlo : (i.1 : ℝ) / (N : ℝ) ≤ (x : ℝ) := (subdivPiece_castSucc_le hs0 hx).1
  have hmul_lo : (i.1 : ℝ) ≤ (N : ℝ) * (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlo hNpos.le
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  have hj : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.1 := by
    by_cases hiL : i.1 + 1 < N
    · have hhi : (x : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
        simpa [modNSubdiv] using (subdivPiece_lt_succ hs1 hx).2 hiL
      have hmul_hi : (N : ℝ) * (x : ℝ) < (i.1 : ℝ) + 1 := by
        have := mul_lt_mul_of_pos_left hhi hNpos
        rw [mul_div_cancel₀ _ hNpos.ne'] at this
        simpa [Nat.cast_add] using this
      have hfl : ⌊(N : ℝ) * (x : ℝ)⌋₊ = i.1 :=
        (Nat.floor_eq_iff (mul_nonneg hNpos.le x.2.1)).mpr ⟨hmul_lo, hmul_hi⟩
      rw [hfl]
      exact min_eq_left (by omega)
    · have hi_eq : i.1 = N - 1 := by omega
      have hge : N - 1 ≤ ⌊(N : ℝ) * (x : ℝ)⌋₊ := by
        rw [← hi_eq]
        exact Nat.le_floor hmul_lo
      rw [min_eq_right hge, hi_eq]
  change (N : ℝ) * (x : ℝ) - ((min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) : ℕ) : ℝ) = _
  rw [hj]

/-- `Example \ref{MOD.N}` (`main.tex:1432-1444`): for `N ≥ 2`, the piecewise linear expanding map
`T_N : [0, 1] → [0, 1]` with `N` continuity pieces `[0, 1/N)`, `(j/N, (j+1)/N)` (`1 ≤ j ≤ N - 2`),
`((N-1)/N, 1]`, given by `T_N(x) = N x - j` on `[j/N, (j+1)/N)` (`0 ≤ j ≤ N - 2`) and
`T_N(x) = N x - N + 1` on `[(N-1)/N, 1]`. -/
noncomputable def modNMap (N : ℕ) (hN : 2 ≤ N) : PcMap (zero_lt_one' ℝ) :=
  mkStrictMonoPcMap hN (modNSubdiv N) (strictMono_modNSubdiv hN)
    (by simp [modNSubdiv])
    (by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      simp [modNSubdiv, div_self hNpos.ne'])
    (modNFun N hN)
    (fun i ↦ continuousOn_Icc_of_val (h := fun r ↦ (N : ℝ) * r - (i.1 : ℝ)) (by fun_prop)
      fun x hx ↦ modNFun_eq_on_piece hN i hx)
    (fun i ↦ Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp (by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
      rw [modNFun_eq_on_piece hN i hx, modNFun_eq_on_piece hN i hy]
      nlinarith))

/-- Formula verification for `modNMap` on `[0, 1/N)` (`main.tex:1436`). -/
theorem modNMap_apply_first (N : ℕ) (hN : 2 ≤ N) {x : Set.Icc (0 : ℝ) 1}
    (hx : (x : ℝ) < 1 / (N : ℝ)) :
    (modNMap N hN x : ℝ) = (N : ℝ) * (x : ℝ) := by
  have hx0 : x ∈ subdivPiece N (modNSubdiv N) ⟨0, by omega⟩ := by
    simpa [subdivPiece, modNSubdiv] using hx
  change (modNFun N hN x : ℝ) = _
  simpa using modNFun_eq_on_piece hN ⟨0, by omega⟩ hx0

/-- Formula verification for `modNMap` on `[j/N, (j+1)/N)` for `0 ≤ j ≤ N - 2`
(`main.tex:1436-1438`). -/
theorem modNMap_apply_mid (N : ℕ) (hN : 2 ≤ N) {j : ℕ} (hj2 : j ≤ N - 2)
    {x : Set.Icc (0 : ℝ) 1} (hx1 : (j : ℝ) / (N : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) < ((j + 1 : ℕ) : ℝ) / (N : ℝ)) :
    (modNMap N hN x : ℝ) = (N : ℝ) * (x : ℝ) - (j : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : (j : ℝ) ≤ (N : ℝ) * (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx1 hNpos.le
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  have hhi : (N : ℝ) * (x : ℝ) < (j : ℝ) + 1 := by
    have := mul_lt_mul_of_pos_left hx2 hNpos
    rw [mul_div_cancel₀ _ hNpos.ne'] at this
    simpa [Nat.cast_add] using this
  have hfl : ⌊(N : ℝ) * (x : ℝ)⌋₊ = j :=
    (Nat.floor_eq_iff (mul_nonneg hNpos.le x.2.1)).mpr ⟨hlo, hhi⟩
  change (N : ℝ) * (x : ℝ) - ((min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) : ℕ) : ℝ) = _
  rw [hfl, min_eq_left (by omega)]

/-- Formula verification for `modNMap` on `[(N-1)/N, 1]` (`main.tex:1440`). -/
theorem modNMap_apply_last (N : ℕ) (hN : 2 ≤ N) {x : Set.Icc (0 : ℝ) 1}
    (hx : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ (x : ℝ)) :
    (modNMap N hN x : ℝ) = (N : ℝ) * (x : ℝ) - (N : ℝ) + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx hNpos.le
    rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  have hge : N - 1 ≤ ⌊(N : ℝ) * (x : ℝ)⌋₊ := Nat.le_floor hlo
  change (N : ℝ) * (x : ℝ) - ((min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) : ℕ) : ℝ) = _
  have h1N : 1 ≤ N := by omega
  rw [min_eq_right hge, Nat.cast_sub h1N, Nat.cast_one]
  ring

/-- `Example \ref{MOD.N}` (`main.tex:1432-1444`): for every `N ≥ 2`, `modNMap N hN` has
topological entropy `log N`. -/
theorem pcEntropy_modNMap (N : ℕ) (hN : 2 ≤ N) :
    pcEntropy (modNMap N hN) Set.univ = ((Real.log (N : ℝ) : ℝ) : EReal) := by
  refine (isPiecewiseStrictMono_mkStrictMonoPcMap ..).pcEntropy_eq_log_numPieces fun i ↦ ?_
  refine closure_eq_univ_of_Ioo_subset (hab := zero_lt_one' ℝ) fun y hy0 hy1 ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let xVal : ℝ := ((i.1 : ℝ) + (y : ℝ)) / (N : ℝ)
  have hx0 : 0 ≤ xVal := div_nonneg (by positivity) hNpos.le
  have hx1 : xVal ≤ 1 := by
    have hi : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    exact (div_le_one hNpos).mpr (by linarith)
  let x : Set.Icc (0 : ℝ) 1 := ⟨xVal, ⟨hx0, hx1⟩⟩
  have hx_mem : x ∈ subdivPiece N (modNSubdiv N) i := by
    refine mem_subdivPiece_of_Ioo ?_ ?_
    · change (i.1 : ℝ) / (N : ℝ) < ((i.1 : ℝ) + (y : ℝ)) / (N : ℝ)
      exact div_lt_div_of_pos_right (by linarith) hNpos
    · change ((i.1 : ℝ) + (y : ℝ)) / (N : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)
      exact div_lt_div_of_pos_right (by push_cast; linarith) hNpos
  refine ⟨x, hx_mem, Subtype.ext ?_⟩
  change (modNFun N hN x : ℝ) = (y : ℝ)
  rw [modNFun_eq_on_piece hN i hx_mem]
  change (N : ℝ) * (((i.1 : ℝ) + (y : ℝ)) / (N : ℝ)) - (i.1 : ℝ) = (y : ℝ)
  rw [mul_div_cancel₀ _ hNpos.ne']
  ring

/-- Special case `N = 2` of `Example \ref{MOD.N}` (`main.tex:1443`): the discontinuous doubling
map `T_2` has topological entropy `log 2`. -/
theorem pcEntropy_modNMap_two :
    pcEntropy (modNMap 2 le_rfl) Set.univ = ((Real.log 2 : ℝ) : EReal) := by
  simpa using pcEntropy_modNMap 2 le_rfl

end ExampleModN

section ExampleIet

/-- Every globally injective `PcMap` is piecewise injective (`IsPiecewiseInjective`). -/
theorem isPiecewiseInjective_of_injective {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Function.Injective f) :
    IsPiecewiseInjective f :=
  isPiecewiseInjective_iff.mpr (fun _ _ _ _ h ↦ hf h)

/-- `Example \ref{IET}` (`main.tex:1509-1511`): every bijective `PcMap` (in particular, any
generalized interval exchange transformation) has zero topological entropy. -/
theorem pcEntropy_eq_zero_of_bijective {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Function.Bijective f) :
    pcEntropy f Set.univ = 0 :=
  (isPiecewiseInjective_of_injective hf.injective).pcEntropy_eq_zero

/-- `Example \ref{IET}` (`main.tex:1509-1511`): combining `Corollary \ref{GIORNO-GIOVANNA}` and
`Lemma \ref{CONJ}`, no bijective `PcMap` can be topologically conjugate to a `PcMap` of positive
topological entropy. -/
theorem not_isTopConj_of_bijective_of_pos_pcEntropy {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} (hf : Function.Bijective f)
    (hg : (0 : EReal) < pcEntropy g Set.univ) :
    ¬ ∃ φ, IsTopConj f g φ := by
  rintro ⟨φ, hφ⟩
  rw [← hφ.pcEntropy_eq, pcEntropy_eq_zero_of_bijective hf] at hg
  exact lt_irrefl 0 hg

private noncomputable def threeCutSubdiv : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 / 3
  | 2 => 2 / 3
  | 3 => 1

private lemma strictMono_threeCutSubdiv : StrictMono threeCutSubdiv := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [threeCutSubdiv] <;> norm_num

private noncomputable def ietThreeFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if h1 : (x : ℝ) < 1 / 3 then
    ⟨(x : ℝ) + 2 / 3, ⟨by linarith [x.2.1], by linarith⟩⟩
  else if h2 : (x : ℝ) = 1 / 3 then
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  else if h3 : (x : ℝ) < 2 / 3 then
    x
  else if h4 : (x : ℝ) = 2 / 3 then
    ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  else
    ⟨(x : ℝ) - 2 / 3, ⟨by linarith, by linarith [x.2.2]⟩⟩

/-- A concrete 3-piece bijective interval exchange transformation on `[0, 1]` swapping `[0, 1/3)`
and `(2/3, 1]`, fixing `(1/3, 2/3)`, and mapping `1/3 ↦ 0`, `2/3 ↦ 1` (`Example \ref{IET}`). -/
noncomputable def ietThreeMap : PcMap (zero_lt_one' ℝ) :=
  mkStrictMonoPcMap (N := 3) (by norm_num) threeCutSubdiv strictMono_threeCutSubdiv rfl rfl
    ietThreeFun
    (fun i ↦ by
      fin_cases i
      · exact continuousOn_Icc_of_val (h := fun r ↦ r + 2 / 3) (by fun_prop) fun x hx ↦ by
          have hx' : (x : ℝ) < 1 / 3 := by simpa [subdivPiece, threeCutSubdiv] using hx
          simp only [ietThreeFun, hx', ↓reduceDIte]
      · exact continuousOn_Icc_of_val (h := _root_.id) continuous_id fun x hx ↦ by
          have hx' : 1 / 3 < (x : ℝ) ∧ (x : ℝ) < 2 / 3 := by
            simpa [subdivPiece, threeCutSubdiv] using hx
          have h1 : ¬ (x : ℝ) < 1 / 3 := by linarith
          have h2 : (x : ℝ) ≠ 1 / 3 := by linarith
          simp only [ietThreeFun, h1, h2, hx'.2, ↓reduceDIte, id_eq]
      · exact continuousOn_Icc_of_val (h := fun r ↦ r - 2 / 3) (by fun_prop) fun x hx ↦ by
          have hx' : 2 / 3 < (x : ℝ) := by simpa [subdivPiece, threeCutSubdiv] using hx
          have h1 : ¬ (x : ℝ) < 1 / 3 := by linarith
          have h2 : (x : ℝ) ≠ 1 / 3 := by linarith
          have h3 : ¬ (x : ℝ) < 2 / 3 := by linarith
          have h4 : (x : ℝ) ≠ 2 / 3 := by linarith
          simp only [ietThreeFun, h1, h2, h3, h4, ↓reduceDIte])
    (fun i ↦ by
      fin_cases i
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : (x : ℝ) < 1 / 3 := by simpa [subdivPiece, threeCutSubdiv] using hx
        have hy' : (y : ℝ) < 1 / 3 := by simpa [subdivPiece, threeCutSubdiv] using hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [ietThreeFun, hx', hy', ↓reduceDIte]
        linarith
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : 1 / 3 < (x : ℝ) ∧ (x : ℝ) < 2 / 3 := by
          simpa [subdivPiece, threeCutSubdiv] using hx
        have hy' : 1 / 3 < (y : ℝ) ∧ (y : ℝ) < 2 / 3 := by
          simpa [subdivPiece, threeCutSubdiv] using hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        have hx1 : ¬ (x : ℝ) < 1 / 3 := by linarith
        have hx2 : (x : ℝ) ≠ 1 / 3 := by linarith
        have hy1 : ¬ (y : ℝ) < 1 / 3 := by linarith
        have hy2 : (y : ℝ) ≠ 1 / 3 := by linarith
        simp only [ietThreeFun, hx1, hx2, hx'.2, hy1, hy2, hy'.2, ↓reduceDIte]
        exact hlt
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : 2 / 3 < (x : ℝ) := by simpa [subdivPiece, threeCutSubdiv] using hx
        have hy' : 2 / 3 < (y : ℝ) := by simpa [subdivPiece, threeCutSubdiv] using hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        have hx1 : ¬ (x : ℝ) < 1 / 3 := by linarith
        have hx2 : (x : ℝ) ≠ 1 / 3 := by linarith
        have hx3 : ¬ (x : ℝ) < 2 / 3 := by linarith
        have hx4 : (x : ℝ) ≠ 2 / 3 := by linarith
        have hy1 : ¬ (y : ℝ) < 1 / 3 := by linarith
        have hy2 : (y : ℝ) ≠ 1 / 3 := by linarith
        have hy3 : ¬ (y : ℝ) < 2 / 3 := by linarith
        have hy4 : (y : ℝ) ≠ 2 / 3 := by linarith
        simp only [ietThreeFun, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ↓reduceDIte]
        linarith)

/-- `ietThreeMap` is a bijection on `[0, 1]`. -/
theorem bijective_ietThreeMap : Function.Bijective ietThreeMap := by
  constructor
  · intro x y hxy
    have hval : (ietThreeFun x : ℝ) = (ietThreeFun y : ℝ) := congrArg Subtype.val hxy
    apply Subtype.ext
    unfold ietThreeFun at hval
    split_ifs at hval <;> (try dsimp only at hval) <;> grind [x.2.1, x.2.2, y.2.1, y.2.2]
  · intro y
    by_cases hy0 : (y : ℝ) = 0
    · refine ⟨⟨1 / 3, by norm_num⟩, Subtype.ext ?_⟩
      change (ietThreeFun ⟨1 / 3, by norm_num⟩ : ℝ) = (y : ℝ)
      have h1 : ¬ (1 / 3 : ℝ) < 1 / 3 := by norm_num
      simp only [ietThreeFun, h1, ↓reduceDIte, hy0]
    · by_cases hy1 : (y : ℝ) ≤ 1 / 3
      · refine ⟨⟨(y : ℝ) + 2 / 3, ⟨by linarith [y.2.1], by linarith⟩⟩, Subtype.ext ?_⟩
        change (ietThreeFun ⟨(y : ℝ) + 2 / 3, _⟩ : ℝ) = (y : ℝ)
        have hpos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
        have h1 : ¬ (y : ℝ) + 2 / 3 < 1 / 3 := by linarith
        have h2 : (y : ℝ) + 2 / 3 ≠ 1 / 3 := by linarith
        have h3 : ¬ (y : ℝ) + 2 / 3 < 2 / 3 := by linarith
        have h4 : (y : ℝ) + 2 / 3 ≠ 2 / 3 := by linarith
        simp only [ietThreeFun, h1, h2, h3, h4, ↓reduceDIte]
        ring
      · by_cases hy2 : (y : ℝ) < 2 / 3
        · refine ⟨y, Subtype.ext ?_⟩
          change (ietThreeFun y : ℝ) = (y : ℝ)
          have h1 : ¬ (y : ℝ) < 1 / 3 := by linarith
          have h2 : (y : ℝ) ≠ 1 / 3 := by linarith
          simp only [ietThreeFun, h1, h2, hy2, ↓reduceDIte]
        · by_cases hy3 : (y : ℝ) < 1
          · refine ⟨⟨(y : ℝ) - 2 / 3, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
            change (ietThreeFun ⟨(y : ℝ) - 2 / 3, _⟩ : ℝ) = (y : ℝ)
            have h1 : (y : ℝ) - 2 / 3 < 1 / 3 := by linarith
            simp only [ietThreeFun, h1, ↓reduceDIte]
            ring
          · have hy_eq1 : (y : ℝ) = 1 := le_antisymm y.2.2 (le_of_not_gt hy3)
            refine ⟨⟨2 / 3, by norm_num⟩, Subtype.ext ?_⟩
            change (ietThreeFun ⟨2 / 3, by norm_num⟩ : ℝ) = (y : ℝ)
            have h1 : ¬ (2 / 3 : ℝ) < 1 / 3 := by norm_num
            have h2 : (2 / 3 : ℝ) ≠ 1 / 3 := by norm_num
            have h3 : ¬ (2 / 3 : ℝ) < 2 / 3 := by norm_num
            simp only [ietThreeFun, h1, h2, h3, ↓reduceDIte, hy_eq1]

/-- `ietThreeMap` has zero topological entropy (`Example \ref{IET}`). -/
theorem pcEntropy_ietThreeMap : pcEntropy ietThreeMap Set.univ = 0 :=
  pcEntropy_eq_zero_of_bijective bijective_ietThreeMap

/-- `Example \ref{IET}` (`main.tex:1510-1511`): no bijective `PcMap` is topologically conjugate
to `tentMap`, `lorenzTwoPieceMap`, or `modNMap N hN` (`N ≥ 2`). -/
theorem not_isTopConj_of_bijective_examples {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Function.Bijective f) (N : ℕ) (hN : 2 ≤ N) :
    (¬ ∃ φ, IsTopConj f tentMap φ) ∧
      (¬ ∃ φ, IsTopConj f lorenzTwoPieceMap φ) ∧
      (¬ ∃ φ, IsTopConj f (modNMap N hN) φ) := by
  have hlog2 : (0 : EReal) < ((Real.log 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (Real.log_pos one_lt_two)
  have hlogN : (0 : EReal) < ((Real.log (N : ℝ) : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
  exact ⟨not_isTopConj_of_bijective_of_pos_pcEntropy hf (pcEntropy_tentMap.symm ▸ hlog2),
    not_isTopConj_of_bijective_of_pos_pcEntropy hf (pcEntropy_lorenzTwoPieceMap.symm ▸ hlog2),
    not_isTopConj_of_bijective_of_pos_pcEntropy hf ((pcEntropy_modNMap N hN).symm ▸ hlogN)⟩

end ExampleIet

section InjectiveContractingMaps

/-- Section 8 (`main.tex:1513-1518`): every piecewise injective `PcMap` has zero singular entropy
`lim_{n → ∞} (log c_n) / n = 0`, even when not all branches are increasing. -/
theorem IsPiecewiseInjective.lapEntropy_eq_zero {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseInjective f) :
    lapEntropy hab f = 0 := by
  have h := pcEntropy_eq_lapEntropy f
  rw [hf.pcEntropy_eq_zero] at h
  exact_mod_cast h.symm

/-- Section 8 (`main.tex:1519-1521`): by `Theorem \ref{BOWEN.MAIN}` and
`Corollary \ref{GIORNO-GIOVANNA}`, for any piecewise injective `PcMap` `f`, the separated-set
Bowen entropy vanishes under every metric generating the topology of `[a, b]`. -/
theorem IsPiecewiseInjective.tendsto_metricSep_zero_of_homeomorph {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseInjective f) {τ : Type*} [MetricSpace τ]
    (e : ↥(Set.univ : Set (Set.Icc a b)) ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥(Set.univ : Set (Set.Icc a b))), x.1 ∈ f.regularPoints →
      T (e x) = e ⟨f x.1, Set.mem_univ _⟩) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSepMaxcard T
        (e '' {x : ↥(Set.univ : Set (Set.Icc a b)) | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (0 : EReal)) := by
  have hne : (Set.univ ∩ f.regularPoints).Nonempty := by
    simpa using f.nonempty_regularPoints
  have hinv : IsInvariantOrPseudoInvariant f Set.univ :=
    isInvariantOrPseudoInvariant_iff.mpr (Or.inl fun _ _ ↦ Set.mem_univ _)
  have ht := tendsto_metricSep_pcEntropy_of_homeomorph isCompact_univ hinv hne e T hT
  rwa [hf.pcEntropy_eq_zero] at ht

/-- Section 8 (`main.tex:1519-1521`): by `Theorem \ref{BOWEN.MAIN}` and
`Corollary \ref{GIORNO-GIOVANNA}`, for any piecewise injective `PcMap` `f`, the spanning-set
Bowen entropy vanishes under every metric generating the topology of `[a, b]`. -/
theorem IsPiecewiseInjective.tendsto_metricSpan_zero_of_homeomorph {a b : ℝ} {hab : a < b}
    {f : PcMap hab} (hf : IsPiecewiseInjective f) {τ : Type*} [MetricSpace τ]
    (e : ↥(Set.univ : Set (Set.Icc a b)) ≃ₜ τ) (T : τ → τ)
    (hT : ∀ (x : ↥(Set.univ : Set (Set.Icc a b))), x.1 ∈ f.regularPoints →
      T (e x) = e ⟨f x.1, Set.mem_univ _⟩) :
    Tendsto (fun ε : ℝ ↦ ExpGrowth.expGrowthSup fun n ↦
      (Dynamics.metricSpanMincard T
        (e '' {x : ↥(Set.univ : Set (Set.Icc a b)) | x.1 ∈ f.regularPoints}) n ε : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (0 : EReal)) := by
  have hne : (Set.univ ∩ f.regularPoints).Nonempty := by
    simpa using f.nonempty_regularPoints
  have hinv : IsInvariantOrPseudoInvariant f Set.univ :=
    isInvariantOrPseudoInvariant_iff.mpr (Or.inl fun _ _ ↦ Set.mem_univ _)
  have ht := tendsto_metricSpan_pcEntropy_of_homeomorph isCompact_univ hinv hne e T hT
  rwa [hf.pcEntropy_eq_zero] at ht

private noncomputable def injectiveContractingFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if h1 : (x : ℝ) < 1 / 2 then
    ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith⟩⟩
  else if h2 : (x : ℝ) = 1 / 2 then
    ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  else
    ⟨1 - (x : ℝ) / 2, ⟨by linarith [x.2.2], by linarith⟩⟩

/-- Concrete injective piecewise contracting interval map on `[0, 1]` with one strictly
increasing branch (`x ↦ x/2` on `[0, 1/2)`) and one strictly decreasing branch (`x ↦ 1 - x/2`
on `(1/2, 1]`), both contracting with Lipschitz constant `1/2` (`main.tex:1513-1518`). -/
noncomputable def injectiveContractingMap : PcMap (zero_lt_one' ℝ) :=
  mkStrictMonoPcMap (N := 2) le_rfl (twoCutSubdiv (1 / 2))
    (strictMono_twoCutSubdiv (by norm_num) (by norm_num)) rfl rfl injectiveContractingFun
    (fun i ↦ by
      fin_cases i
      · exact continuousOn_Icc_of_val (h := fun r ↦ r / 2) (by fun_prop) fun x hx ↦ by
          have hx' : (x : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero x).mp hx
          simp only [injectiveContractingFun, hx', ↓reduceDIte]
      · exact continuousOn_Icc_of_val (h := fun r ↦ 1 - r / 2) (by fun_prop) fun x hx ↦ by
          have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
          have h1 : ¬ (x : ℝ) < 1 / 2 := by linarith
          have h2 : (x : ℝ) ≠ 1 / 2 := by linarith
          simp only [injectiveContractingFun, h1, h2, ↓reduceDIte])
    (fun i ↦ by
      fin_cases i
      · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : (x : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero x).mp hx
        have hy' : (y : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        simp only [injectiveContractingFun, hx', hy', ↓reduceDIte]
        linarith
      · refine Or.inr fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
        have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
        have hy' : 1 / 2 < (y : ℝ) := (subdivPiece_twoCutSubdiv_one y).mp hy
        have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
        have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
        have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
        have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
        have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
        simp only [injectiveContractingFun, hx1, hx2, hy1, hy2, ↓reduceDIte]
        linarith)

/-- `injectiveContractingMap` is globally injective. -/
theorem injective_injectiveContractingMap : Function.Injective injectiveContractingMap := by
  intro x y hxy
  have hval : (injectiveContractingFun x : ℝ) = (injectiveContractingFun y : ℝ) :=
    congrArg Subtype.val hxy
  apply Subtype.ext
  unfold injectiveContractingFun at hval
  split_ifs at hval <;> dsimp only at hval <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

/-- `injectiveContractingMap` is contracting with Lipschitz constant `1/2` on each continuity
piece. -/
theorem lipschitzOnWith_injectiveContractingMap (i : Fin injectiveContractingMap.numPieces) :
    LipschitzOnWith (1 / 2 : NNReal) injectiveContractingMap
      (injectiveContractingMap.pieces i) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  fin_cases i
  · have hx' : (x : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero x).mp hx
    have hy' : (y : ℝ) < 1 / 2 := (subdivPiece_twoCutSubdiv_zero y).mp hy
    change |(injectiveContractingFun x : ℝ) - (injectiveContractingFun y : ℝ)| ≤ _
    simp only [injectiveContractingFun, hx', hy', ↓reduceDIte, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [show (x : ℝ) / 2 - (y : ℝ) / 2 = (1 / 2) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
    have hy' : 1 / 2 < (y : ℝ) := (subdivPiece_twoCutSubdiv_one y).mp hy
    have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
    have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
    have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
    have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
    change |(injectiveContractingFun x : ℝ) - (injectiveContractingFun y : ℝ)| ≤ _
    simp only [injectiveContractingFun, hx1, hx2, hy1, hy2, ↓reduceDIte, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    rw [show 1 - (x : ℝ) / 2 - (1 - (y : ℝ) / 2) = -(1 / 2) * ((x : ℝ) - (y : ℝ)) by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- The second branch of `injectiveContractingMap` is strictly decreasing (not increasing). -/
theorem strictAntiOn_injectiveContractingMap_one :
    StrictAntiOn injectiveContractingMap (injectiveContractingMap.pieces ⟨1, by decide⟩) := by
  intro x hx y hy hxy
  refine Subtype.coe_lt_coe.mp ?_
  have hx' : 1 / 2 < (x : ℝ) := (subdivPiece_twoCutSubdiv_one x).mp hx
  have hy' : 1 / 2 < (y : ℝ) := (subdivPiece_twoCutSubdiv_one y).mp hy
  have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
  have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
  have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
  have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
  have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
  change (injectiveContractingFun y : ℝ) < (injectiveContractingFun x : ℝ)
  simp only [injectiveContractingFun, hx1, hx2, hy1, hy2, ↓reduceDIte]
  linarith

/-- `injectiveContractingMap` has zero singular entropy and zero topological entropy
(`main.tex:1513-1521`). -/
theorem pcEntropy_injectiveContractingMap :
    lapEntropy (zero_lt_one' ℝ) injectiveContractingMap = 0 ∧
      pcEntropy injectiveContractingMap Set.univ = 0 :=
  ⟨(isPiecewiseInjective_of_injective injective_injectiveContractingMap).lapEntropy_eq_zero,
   (isPiecewiseInjective_of_injective injective_injectiveContractingMap).pcEntropy_eq_zero⟩

end InjectiveContractingMaps

end Papers.arxiv_2404_10867
