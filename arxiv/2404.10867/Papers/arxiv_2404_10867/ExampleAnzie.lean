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

public import Papers.arxiv_2404_10867.Examples

/-!
# Section 8: Example `ANZIE` (Non-Surjective 4-Piece Map with Pseudo-Invariant Tent Subsystem)

Formalization of `Example \ref{ANZIE}` (`main.tex:1446-1507`, `fig:GABRIELA`) and its
non-conjugacy with bijective `PcMap`s (`Example \ref{IET}`, `main.tex:1510-1511`) of
*Unifying topological entropy notions for piecewise continuous maps on the interval*
(`arXiv:2404.10867`).

## Main declarations

- `anzieMap`: a 4-piece strictly monotone `PcMap` on `[0, 1]` whose first two branches
  (`[0, 1/4)` and `(1/4, 1/2)`) are not surjective while its last two branches (`(1/2, 3/4)` and
  `(3/4, 1]`) form a rescaled full tent map on `[1/2, 1]`, with `anzieMap (3/4) = 1/4 ∉ [1/2, 1]`.
- `anzieSub`, `isCompact_anzieSub`, `isPseudoInvariant_anzieSub`, `not_mapsTo_anzieSub`:
  `A = [1/2, 1]` is compact and genuinely `anzieMap`-pseudo-invariant (not invariant).
- `log_two_le_pcEntropy_anzieMap`: `log 2 ≤ pcEntropy anzieMap Set.univ`.
- `not_isTopConj_of_bijective_anzieMap`: no bijective `PcMap` is topologically conjugate to
  `anzieMap`.

## Source correspondence

- `main.tex:1446-1507`: `anzieMap`, `anzieSub`,
  `isCompact_anzieSub`, `isPseudoInvariant_anzieSub`, `not_mapsTo_anzieSub`,
  `log_two_le_pcEntropy_anzieMap`.
- `main.tex:1510-1511`: `not_isTopConj_of_bijective_anzieMap`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section AnzieConstruction

private lemma continuousOn_Icc_of_val_anzie {S : Set (Set.Icc (0 : ℝ) 1)}
    {g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} {h : ℝ → ℝ}
    (hcont : Continuous h) (heq : ∀ x ∈ S, (g x : ℝ) = h (x : ℝ)) :
    ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk (f := fun x : S ↦ (g x.1 : ℝ)) ?_ (fun x ↦ (g x.1).2)
  exact (hcont.comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun x ↦
    (heq x.1 x.2).symm

private def anziePiece : Fin 4 → Set (Set.Icc (0 : ℝ) 1)
  | 0 => {x | (x : ℝ) < 1 / 4}
  | 1 => {x | 1 / 4 < (x : ℝ) ∧ (x : ℝ) < 1 / 2}
  | 2 => {x | 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 3 / 4}
  | 3 => {x | 3 / 4 < (x : ℝ)}

private lemma isOpen_anziePiece (i : Fin 4) : IsOpen (anziePiece i) := by
  fin_cases i
  · exact isOpen_lt continuous_subtype_val continuous_const
  · exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  · exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  · exact isOpen_lt continuous_const continuous_subtype_val

private noncomputable def anzieFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if h1 : (x : ℝ) < 1 / 2 then
    ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
  else if h2 : (x : ℝ) = 1 / 2 then
    ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  else if h3 : (x : ℝ) < 3 / 4 then
    ⟨2 * (x : ℝ) - 1 / 2, ⟨by linarith, by linarith⟩⟩
  else if h4 : (x : ℝ) = 3 / 4 then
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  else
    ⟨5 / 2 - 2 * (x : ℝ), ⟨by linarith [x.2.2], by linarith⟩⟩

private lemma continuousOn_anziePiece (i : Fin 4) : ContinuousOn anzieFun (anziePiece i) := by
  fin_cases i
  · exact continuousOn_Icc_of_val_anzie (h := fun r ↦ 2 * r) (by fun_prop) fun x hx ↦ by
      have hx' : (x : ℝ) < 1 / 4 := hx
      have h1 : (x : ℝ) < 1 / 2 := by linarith
      simp only [anzieFun, h1, ↓reduceDIte]
  · exact continuousOn_Icc_of_val_anzie (h := fun r ↦ 2 * r) (by fun_prop) fun x hx ↦ by
      have hx' : 1 / 4 < (x : ℝ) ∧ (x : ℝ) < 1 / 2 := hx
      simp only [anzieFun, hx'.2, ↓reduceDIte]
  · exact continuousOn_Icc_of_val_anzie (h := fun r ↦ 2 * r - 1 / 2) (by fun_prop) fun x hx ↦ by
      have hx' : 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 3 / 4 := hx
      have h1 : ¬ (x : ℝ) < 1 / 2 := by linarith
      have h2 : (x : ℝ) ≠ 1 / 2 := by linarith
      simp only [anzieFun, h1, h2, hx'.2, ↓reduceDIte]
  · exact continuousOn_Icc_of_val_anzie (h := fun r ↦ 5 / 2 - 2 * r) (by fun_prop) fun x hx ↦ by
      have hx' : 3 / 4 < (x : ℝ) := hx
      have h1 : ¬ (x : ℝ) < 1 / 2 := by linarith
      have h2 : (x : ℝ) ≠ 1 / 2 := by linarith
      have h3 : ¬ (x : ℝ) < 3 / 4 := by linarith
      have h4 : (x : ℝ) ≠ 3 / 4 := by linarith
      simp only [anzieFun, h1, h2, h3, h4, ↓reduceDIte]

private lemma injOn_anziePiece (i : Fin 4) : Set.InjOn anzieFun (anziePiece i) := by
  fin_cases i
  · intro x hx y hy hxy
    have hx' : (x : ℝ) < 1 / 4 := hx
    have hy' : (y : ℝ) < 1 / 4 := hy
    have hval := congrArg Subtype.val hxy
    have hx1 : (x : ℝ) < 1 / 2 := by linarith
    have hy1 : (y : ℝ) < 1 / 2 := by linarith
    simp only [anzieFun, hx1, hy1, ↓reduceDIte] at hval
    exact Subtype.ext (by linarith)
  · intro x hx y hy hxy
    have hx' : 1 / 4 < (x : ℝ) ∧ (x : ℝ) < 1 / 2 := hx
    have hy' : 1 / 4 < (y : ℝ) ∧ (y : ℝ) < 1 / 2 := hy
    have hval := congrArg Subtype.val hxy
    simp only [anzieFun, hx'.2, hy'.2, ↓reduceDIte] at hval
    exact Subtype.ext (by linarith)
  · intro x hx y hy hxy
    have hx' : 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 3 / 4 := hx
    have hy' : 1 / 2 < (y : ℝ) ∧ (y : ℝ) < 3 / 4 := hy
    have hval := congrArg Subtype.val hxy
    have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
    have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
    have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
    have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
    simp only [anzieFun, hx1, hx2, hx'.2, hy1, hy2, hy'.2, ↓reduceDIte] at hval
    exact Subtype.ext (by linarith)
  · intro x hx y hy hxy
    have hx' : 3 / 4 < (x : ℝ) := hx
    have hy' : 3 / 4 < (y : ℝ) := hy
    have hval := congrArg Subtype.val hxy
    have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
    have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
    have hx3 : ¬ (x : ℝ) < 3 / 4 := by linarith
    have hx4 : (x : ℝ) ≠ 3 / 4 := by linarith
    have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
    have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
    have hy3 : ¬ (y : ℝ) < 3 / 4 := by linarith
    have hy4 : (y : ℝ) ≠ 3 / 4 := by linarith
    simp only [anzieFun, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ↓reduceDIte] at hval
    exact Subtype.ext (by linarith)

/-- `Example \ref{ANZIE}` (`main.tex:1446-1507`, `fig:GABRIELA`): a 4-piece strictly monotone
`PcMap` on `[0, 1]` whose first two branches are not surjective while its last two branches form
a rescaled full tent map on `[1/2, 1]` (with `f(3/4) = 1/4 ∉ [1/2, 1]`, so `[1/2, 1]` is
genuinely pseudo-invariant and not invariant). -/
noncomputable def anzieMap : PcMap (zero_lt_one' ℝ) where
  toFun := anzieFun
  numPieces := 4
  one_le_numPieces := by norm_num
  pieces := anziePiece
  isOpen_piece := isOpen_anziePiece
  nonempty_piece i := by
    fin_cases i
    · exact ⟨⟨1 / 8, by norm_num⟩, by dsimp [anziePiece]; norm_num⟩
    · exact ⟨⟨3 / 8, by norm_num⟩, by dsimp [anziePiece]; norm_num⟩
    · exact ⟨⟨5 / 8, by norm_num⟩, by dsimp [anziePiece]; norm_num⟩
    · exact ⟨⟨7 / 8, by norm_num⟩, by dsimp [anziePiece]; norm_num⟩
  ordConnected_piece i := by
    fin_cases i
    · exact ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy⟩
    · exact ⟨fun _ hx _ hy _ hz ↦
        ⟨lt_of_lt_of_le hx.1 (Subtype.coe_le_coe.mp hz.1),
         lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy.2⟩⟩
    · exact ⟨fun _ hx _ hy _ hz ↦
        ⟨lt_of_lt_of_le hx.1 (Subtype.coe_le_coe.mp hz.1),
         lt_of_le_of_lt (Subtype.coe_le_coe.mp hz.2) hy.2⟩⟩
    · exact ⟨fun _ hx _ _ _ hz ↦ lt_of_lt_of_le hx (Subtype.coe_le_coe.mp hz.1)⟩
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
      dsimp [anziePiece] at h1 h2
      linarith
  iUnion_closure_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have happrox : ∀ {c d : ℝ} (hc : (x : ℝ) = c) (hcd : c < d) (hd : d ≤ 1)
        (i : Fin 4) (hsub : ∀ z : Set.Icc (0 : ℝ) 1, c < (z : ℝ) → (z : ℝ) < d → z ∈ anziePiece i),
        x ∈ closure (anziePiece i) := by
      intro c d hc hcd hd i hsub
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      let δ : ℝ := min ((d - c) / 2) (ε / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ (d - c) / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / 2 := min_le_right _ _
      let z : Set.Icc (0 : ℝ) 1 := ⟨c + δ, ⟨by linarith [x.2.1], by linarith⟩⟩
      refine ⟨z, hsub z (by dsimp [z]; linarith) (by dsimp [z]; linarith), ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, hc]
      dsimp [z]
      rw [show c - (c + δ) = -δ by ring, abs_neg, abs_of_pos hδpos]
      linarith
    rcases lt_trichotomy (x : ℝ) (1 / 4) with h1 | h1 | h1
    · exact ⟨0, subset_closure h1⟩
    · exact ⟨1, happrox h1 (by norm_num) (by norm_num) 1 fun _ hz1 hz2 ↦ ⟨hz1, hz2⟩⟩
    · rcases lt_trichotomy (x : ℝ) (1 / 2) with h2 | h2 | h2
      · exact ⟨1, subset_closure ⟨h1, h2⟩⟩
      · exact ⟨2, happrox h2 (by norm_num) (by norm_num) 2 fun _ hz1 hz2 ↦ ⟨hz1, hz2⟩⟩
      · rcases lt_trichotomy (x : ℝ) (3 / 4) with h3 | h3 | h3
        · exact ⟨2, subset_closure ⟨h2, h3⟩⟩
        · exact ⟨3, happrox h3 (d := 1) (by norm_num) le_rfl 3 fun _ hz1 _ ↦ hz1⟩
        · exact ⟨3, subset_closure h3⟩
  continuousOn_piece := continuousOn_anziePiece
  finite_crit i := by
    refine Set.Finite.subset Set.finite_empty fun x hx ↦ ?_
    rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
    exact hnot ⟨(continuousOn_anziePiece i).continuousAt ((isOpen_anziePiece i).mem_nhds hxi),
      anziePiece i, (isOpen_anziePiece i).mem_nhds hxi,
      (injOn_anziePiece i).mono Set.inter_subset_left⟩
  sorted := fun {i j} hij x hx y hy ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      dsimp [anziePiece] at hx hy
      exact Subtype.coe_lt_coe.mp (by linarith)
  continuousAt_bot :=
    (continuousOn_anziePiece 0).continuousAt
      ((isOpen_anziePiece 0).mem_nhds (by dsimp [anziePiece]; norm_num))
  continuousAt_top :=
    (continuousOn_anziePiece 3).continuousAt
      ((isOpen_anziePiece 3).mem_nhds (by dsimp [anziePiece]; norm_num))
  bot_mem_piece_zero := by dsimp [anziePiece]; norm_num
  top_mem_piece_last := by dsimp [anziePiece]; norm_num

/-- `anzieMap` is piecewise strictly monotone (`Example \ref{ANZIE}`). -/
theorem isPiecewiseStrictMono_anzieMap : IsPiecewiseStrictMono anzieMap := by
  refine isPiecewiseStrictMono_iff.mpr fun i ↦ ?_
  fin_cases i
  · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
    have hx' : (x : ℝ) < 1 / 4 := hx
    have hy' : (y : ℝ) < 1 / 4 := hy
    have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
    have hx1 : (x : ℝ) < 1 / 2 := by linarith
    have hy1 : (y : ℝ) < 1 / 2 := by linarith
    change (anzieFun x : ℝ) < (anzieFun y : ℝ)
    simp only [anzieFun, hx1, hy1, ↓reduceDIte]
    linarith
  · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
    have hx' : 1 / 4 < (x : ℝ) ∧ (x : ℝ) < 1 / 2 := hx
    have hy' : 1 / 4 < (y : ℝ) ∧ (y : ℝ) < 1 / 2 := hy
    have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
    change (anzieFun x : ℝ) < (anzieFun y : ℝ)
    simp only [anzieFun, hx'.2, hy'.2, ↓reduceDIte]
    linarith
  · refine Or.inl fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
    have hx' : 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 3 / 4 := hx
    have hy' : 1 / 2 < (y : ℝ) ∧ (y : ℝ) < 3 / 4 := hy
    have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
    have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
    have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
    have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
    have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
    change (anzieFun x : ℝ) < (anzieFun y : ℝ)
    simp only [anzieFun, hx1, hx2, hx'.2, hy1, hy2, hy'.2, ↓reduceDIte]
    linarith
  · refine Or.inr fun x hx y hy hxy ↦ Subtype.coe_lt_coe.mp ?_
    have hx' : 3 / 4 < (x : ℝ) := hx
    have hy' : 3 / 4 < (y : ℝ) := hy
    have hlt : (x : ℝ) < (y : ℝ) := Subtype.coe_lt_coe.mpr hxy
    have hx1 : ¬ (x : ℝ) < 1 / 2 := by linarith
    have hx2 : (x : ℝ) ≠ 1 / 2 := by linarith
    have hx3 : ¬ (x : ℝ) < 3 / 4 := by linarith
    have hx4 : (x : ℝ) ≠ 3 / 4 := by linarith
    have hy1 : ¬ (y : ℝ) < 1 / 2 := by linarith
    have hy2 : (y : ℝ) ≠ 1 / 2 := by linarith
    have hy3 : ¬ (y : ℝ) < 3 / 4 := by linarith
    have hy4 : (y : ℝ) ≠ 3 / 4 := by linarith
    change (anzieFun y : ℝ) < (anzieFun x : ℝ)
    simp only [anzieFun, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, ↓reduceDIte]
    linarith

/-- The compact pseudo-invariant subset `A = [1/2, 1]` comprising the closures of the last two
continuity pieces of `anzieMap` (`Example \ref{ANZIE}`, `main.tex:1447`). -/
def anzieSub : Set (Set.Icc (0 : ℝ) 1) :=
  {x | 1 / 2 ≤ (x : ℝ)}

/-- Definitional expansion of `anzieSub`. -/
theorem anzieSub_def : anzieSub = {x : Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ (x : ℝ)} := by rfl

/-- Membership characterization for `anzieSub`. -/
@[simp, grind =]
theorem mem_anzieSub_iff {x : Set.Icc (0 : ℝ) 1} : x ∈ anzieSub ↔ 1 / 2 ≤ (x : ℝ) := by rfl

/-- `anzieSub` is compact (`Example \ref{ANZIE}`). -/
theorem isCompact_anzieSub : IsCompact anzieSub :=
  (isClosed_le continuous_const continuous_subtype_val).isCompact

/-- `anzieSub` is NOT `anzieMap`-invariant (`anzieMap (3/4) = 1/4 ∉ anzieSub`), witnessing genuine
pseudo-invariance in `Example \ref{ANZIE}` (`fig:GABRIELA`). -/
theorem not_mapsTo_anzieSub : ¬ MapsTo anzieMap anzieSub anzieSub := by
  intro hmap
  let p : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, ⟨by norm_num, by norm_num⟩⟩
  have hp : p ∈ anzieSub := by simp [p]; norm_num
  have hfp : anzieMap p ∈ anzieSub := hmap hp
  have hval : (anzieMap p : ℝ) = 1 / 4 := by
    change (anzieFun p : ℝ) = 1 / 4
    have h1 : ¬ (3 / 4 : ℝ) < 1 / 2 := by norm_num
    have h2 : (3 / 4 : ℝ) ≠ 1 / 2 := by norm_num
    have h3 : ¬ (3 / 4 : ℝ) < 3 / 4 := by norm_num
    simp only [anzieFun, p, h1, h2, h3, ↓reduceDIte]
  rw [mem_anzieSub_iff, hval] at hfp
  norm_num at hfp

/-- `anzieSub` is `anzieMap`-pseudo-invariant (`Example \ref{ANZIE}`, `main.tex:1447`). -/
theorem isPseudoInvariant_anzieSub : IsPseudoInvariant anzieMap anzieSub := by
  rw [isPseudoInvariant_iff]
  intro x hx
  have hxge : 1 / 2 ≤ (x : ℝ) := hx
  by_cases hlt : (x : ℝ) < 3 / 4
  · let y : Set.Icc (0 : ℝ) 1 := ⟨2 * (x : ℝ) - 1 / 2, ⟨by linarith, by linarith⟩⟩
    refine ⟨y, by simp [y]; linarith, Or.inr ⟨nhdsGT_neBot_of_lt (y := ⟨3 / 4, by norm_num⟩)
      (Subtype.coe_lt_coe.mp hlt), ?_⟩⟩
    have hcont : Continuous (fun z : Set.Icc (0 : ℝ) 1 ↦ 2 * (z : ℝ) - 1 / 2) := by fun_prop
    have htendR : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ (anzieMap z : ℝ)) (𝓝[>] x) (𝓝 (y : ℝ)) := by
      have h1 : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ 2 * (z : ℝ) - 1 / 2)
          (𝓝[>] x) (𝓝 (2 * (x : ℝ) - 1 / 2)) := hcont.continuousAt.continuousWithinAt
      refine h1.congr' ?_
      have hU : {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) < 3 / 4} ∈ 𝓝 x :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hzlt hzgt
      have hzgt' : (x : ℝ) < (z : ℝ) := Subtype.coe_lt_coe.mpr hzgt
      change 2 * (z : ℝ) - 1 / 2 = (anzieFun z : ℝ)
      have hz1 : ¬ (z : ℝ) < 1 / 2 := by linarith
      have hz2 : (z : ℝ) ≠ 1 / 2 := by linarith
      simp only [anzieFun, hz1, hz2, hzlt, ↓reduceDIte]
    exact tendsto_subtype_rng.mpr htendR
  · by_cases heq : (x : ℝ) = 3 / 4
    · let y : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      refine ⟨y, by simp [y]; norm_num, Or.inl ⟨nhdsLT_neBot_of_lt (x := ⟨1 / 2, by norm_num⟩)
        (Subtype.coe_lt_coe.mp (by linarith)), ?_⟩⟩
      have hcont : Continuous (fun z : Set.Icc (0 : ℝ) 1 ↦ 2 * (z : ℝ) - 1 / 2) := by fun_prop
      have htendR : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ (anzieMap z : ℝ))
          (𝓝[<] x) (𝓝 (y : ℝ)) := by
        have h1 : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ 2 * (z : ℝ) - 1 / 2)
            (𝓝[<] x) (𝓝 (y : ℝ)) := by
          have : (y : ℝ) = 2 * (x : ℝ) - 1 / 2 := by dsimp [y]; linarith
          rw [this]
          exact hcont.continuousAt.continuousWithinAt
        refine h1.congr' ?_
        have hU : {z : Set.Icc (0 : ℝ) 1 | 1 / 2 < (z : ℝ)} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds
            (show (1 / 2 : ℝ) < (x : ℝ) by rw [heq]; norm_num)
        filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hzgt hzlt
        have hzlt' : (z : ℝ) < 3 / 4 := heq ▸ Subtype.coe_lt_coe.mpr hzlt
        change 2 * (z : ℝ) - 1 / 2 = (anzieFun z : ℝ)
        have hz1 : ¬ (z : ℝ) < 1 / 2 := by linarith
        have hz2 : (z : ℝ) ≠ 1 / 2 := by linarith
        simp only [anzieFun, hz1, hz2, hzlt', ↓reduceDIte]
      exact tendsto_subtype_rng.mpr htendR
    · have hgt : 3 / 4 < (x : ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      let y : Set.Icc (0 : ℝ) 1 := ⟨5 / 2 - 2 * (x : ℝ), ⟨by linarith [x.2.2], by linarith⟩⟩
      refine ⟨y, by simp [y]; linarith [x.2.2],
        Or.inl ⟨nhdsLT_neBot_of_lt (x := ⟨3 / 4, by norm_num⟩) (Subtype.coe_lt_coe.mp hgt), ?_⟩⟩
      have hcont : Continuous (fun z : Set.Icc (0 : ℝ) 1 ↦ 5 / 2 - 2 * (z : ℝ)) := by fun_prop
      have htendR : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ (anzieMap z : ℝ))
          (𝓝[<] x) (𝓝 (y : ℝ)) := by
        have h1 : Tendsto (fun z : Set.Icc (0 : ℝ) 1 ↦ 5 / 2 - 2 * (z : ℝ))
            (𝓝[<] x) (𝓝 (5 / 2 - 2 * (x : ℝ))) := hcont.continuousAt.continuousWithinAt
        refine h1.congr' ?_
        have hU : {z : Set.Icc (0 : ℝ) 1 | 3 / 4 < (z : ℝ)} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt
        filter_upwards [nhdsWithin_le_nhds hU] with z hzgt
        change 5 / 2 - 2 * (z : ℝ) = (anzieFun z : ℝ)
        have hz1 : ¬ (z : ℝ) < 1 / 2 := by linarith
        have hz2 : (z : ℝ) ≠ 1 / 2 := by linarith
        have hz3 : ¬ (z : ℝ) < 3 / 4 := by linarith
        have hz4 : (z : ℝ) ≠ 3 / 4 := by linarith
        simp only [anzieFun, hz1, hz2, hz3, hz4, ↓reduceDIte]
      exact tendsto_subtype_rng.mpr htendR

private lemma mem_boundarySet_anzieMap_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ anzieMap.boundarySet ↔ (x : ℝ) = 1 / 4 ∨ (x : ℝ) = 1 / 2 ∨ (x : ℝ) = 3 / 4 := by
  rw [← not_iff_not, ← PcMap.mem_iUnion_pieces_iff, Set.mem_iUnion]
  change (∃ i : Fin 4, x ∈ anziePiece i) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    push Not
    fin_cases i
    · have : (x : ℝ) < 1 / 4 := hi; exact ⟨by linarith, by linarith, by linarith⟩
    · have : 1 / 4 < (x : ℝ) ∧ (x : ℝ) < 1 / 2 := hi; exact ⟨by linarith, by linarith, by linarith⟩
    · have : 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 3 / 4 := hi; exact ⟨by linarith, by linarith, by linarith⟩
    · have : 3 / 4 < (x : ℝ) := hi; exact ⟨by linarith, by linarith, by linarith⟩
  · intro h
    push Not at h
    rcases lt_or_gt_of_ne h.1 with h1 | h1
    · exact ⟨0, h1⟩
    · rcases lt_or_gt_of_ne h.2.1 with h2 | h2
      · exact ⟨1, ⟨h1, h2⟩⟩
      · rcases lt_or_gt_of_ne h.2.2 with h3 | h3
        · exact ⟨2, ⟨h2, h3⟩⟩
        · exact ⟨3, h3⟩

end AnzieConstruction

section AnzieEntropy

private noncomputable def anzieEmbed (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 + (t : ℝ)) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private noncomputable def anzieRetract (y : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (2 * (y : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [y.2.2])⟩⟩

private lemma anzieEmbed_injective : Function.Injective anzieEmbed := by
  intro t₁ t₂ h
  have hval : (1 + (t₁ : ℝ)) / 2 = (1 + (t₂ : ℝ)) / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

private lemma anzieRetract_anzieEmbed (t : Set.Icc (0 : ℝ) 1) :
    anzieRetract (anzieEmbed t) = t := by
  apply Subtype.ext
  change max 0 (2 * ((1 + (t : ℝ)) / 2) - 1) = (t : ℝ)
  have h : 2 * ((1 + (t : ℝ)) / 2) - 1 = (t : ℝ) := by ring
  rw [h, max_eq_right t.2.1]

private lemma anzieEmbed_anzieRetract {y : Set.Icc (0 : ℝ) 1} (hy : y ∈ anzieSub) :
    anzieEmbed (anzieRetract y) = y := by
  apply Subtype.ext
  change (1 + max 0 (2 * (y : ℝ) - 1)) / 2 = (y : ℝ)
  have h0 : 0 ≤ 2 * (y : ℝ) - 1 := by linarith [mem_anzieSub_iff.mp hy]
  rw [max_eq_right h0]
  ring

private lemma continuous_anzieRetract : Continuous anzieRetract := by
  refine Continuous.subtype_mk (f := fun y : Set.Icc (0 : ℝ) 1 ↦ max 0 (2 * (y : ℝ) - 1)) ?_
    (fun y ↦ (anzieRetract y).2)
  exact continuous_const.max (by fun_prop)

private lemma anzieEmbed_image_eq (B : Set (Set.Icc (0 : ℝ) 1)) :
    anzieEmbed '' B = anzieRetract ⁻¹' B ∩ anzieSub := by
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨t, htB, rfl⟩
    exact ⟨by simpa [anzieRetract_anzieEmbed] using htB, by
      change 1 / 2 ≤ (1 + (t : ℝ)) / 2; linarith [t.2.1]⟩
  · rintro ⟨hyB, hyA⟩
    exact ⟨anzieRetract y, hyB, anzieEmbed_anzieRetract hyA⟩

private lemma anzieMap_anzieEmbed_of_Ioo {t : Set.Icc (0 : ℝ) 1}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (hthalf : (t : ℝ) ≠ 1 / 2) :
    anzieMap (anzieEmbed t) = anzieEmbed (tentMap t) := by
  apply Subtype.ext
  change (anzieFun (anzieEmbed t) : ℝ) = (1 + (tentMap t : ℝ)) / 2
  rw [tentMap_apply]
  rcases lt_or_gt_of_ne hthalf with hlt | hgt
  · have h1 : ¬ ((1 + (t : ℝ)) / 2) < 1 / 2 := by linarith
    have h2 : (1 + (t : ℝ)) / 2 ≠ 1 / 2 := by linarith
    have h3 : (1 + (t : ℝ)) / 2 < 3 / 4 := by linarith
    simp only [anzieFun, anzieEmbed, h1, h2, h3, hlt.le, ↓reduceDIte, ↓reduceIte]
    ring
  · have h1 : ¬ ((1 + (t : ℝ)) / 2) < 1 / 2 := by linarith
    have h2 : (1 + (t : ℝ)) / 2 ≠ 1 / 2 := by linarith
    have h3 : ¬ ((1 + (t : ℝ)) / 2) < 3 / 4 := by linarith
    have h4 : (1 + (t : ℝ)) / 2 ≠ 3 / 4 := by linarith
    have h5 : ¬ (t : ℝ) ≤ 1 / 2 := by linarith
    simp only [anzieFun, anzieEmbed, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
    ring

private lemma tentMap_iterate_Ioo {t : Set.Icc (0 : ℝ) 1}
    (ht : t ∈ tentMap.regularPoints) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (k : ℕ) :
    0 < (tentMap^[k] t : ℝ) ∧ (tentMap^[k] t : ℝ) < 1 ∧ (tentMap^[k] t : ℝ) ≠ 1 / 2 := by
  induction k with
  | zero =>
    refine ⟨ht0, ht1, fun h ↦ ?_⟩
    exact (tentMap.mem_regularPoints_iff.mp ht 0)
      (mem_boundarySet_tentMap_iff.mpr (by simpa using h))
  | succ m ih =>
    obtain ⟨hm0, hm1, hmhalf⟩ := ih
    have hnext_half : (tentMap^[m + 1] t : ℝ) ≠ 1 / 2 := fun h ↦
      (tentMap.mem_regularPoints_iff.mp ht (m + 1)) (mem_boundarySet_tentMap_iff.mpr h)
    refine ⟨?_, ?_, hnext_half⟩
    · rw [Function.iterate_succ_apply', tentMap_apply]
      rcases lt_or_gt_of_ne hmhalf with hlt | hgt
      · simp only [hlt.le, ↓reduceIte]; linarith
      · simp only [not_le.mpr hgt, ↓reduceIte]; linarith
    · rw [Function.iterate_succ_apply', tentMap_apply]
      rcases lt_or_gt_of_ne hmhalf with hlt | hgt
      · simp only [hlt.le, ↓reduceIte]; linarith
      · simp only [not_le.mpr hgt, ↓reduceIte]; linarith

private lemma anzieMap_iterate_anzieEmbed {t : Set.Icc (0 : ℝ) 1}
    (ht : t ∈ tentMap.regularPoints) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (k : ℕ) :
    anzieMap^[k] (anzieEmbed t) = anzieEmbed (tentMap^[k] t) ∧
      anzieMap^[k] (anzieEmbed t) ∉ anzieMap.boundarySet := by
  have heq : anzieMap^[k] (anzieEmbed t) = anzieEmbed (tentMap^[k] t) := by
    induction k with
    | zero => rfl
    | succ m ih =>
      obtain ⟨hm0, hm1, hmhalf⟩ := tentMap_iterate_Ioo ht ht0 ht1 m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        anzieMap_anzieEmbed_of_Ioo hm0 hm1 hmhalf]
  refine ⟨heq, ?_⟩
  rw [heq, mem_boundarySet_anzieMap_iff]
  obtain ⟨hk0, hk1, hkhalf⟩ := tentMap_iterate_Ioo ht ht0 ht1 k
  change ¬ (((1 + (tentMap^[k] t : ℝ)) / 2 = 1 / 4) ∨ ((1 + (tentMap^[k] t : ℝ)) / 2 = 1 / 2) ∨
    ((1 + (tentMap^[k] t : ℝ)) / 2 = 3 / 4))
  push Not
  exact ⟨by linarith, by linarith, fun h ↦ hkhalf (by linarith)⟩

private lemma zero_mem_tentMap_regularPoints :
    (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ tentMap.regularPoints := by
  rw [PcMap.mem_regularPoints_iff]
  intro n
  have hfix : tentMap^[n] ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Subtype.ext
      rw [tentMap_apply]
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [h0, ↓reduceIte]
      norm_num
  rw [hfix, mem_boundarySet_tentMap_iff]
  norm_num

private lemma one_mem_tentMap_regularPoints :
    (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ tentMap.regularPoints := by
  rw [PcMap.mem_regularPoints_iff]
  intro n
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply, mem_boundarySet_tentMap_iff]
    norm_num
  | succ m =>
    rw [Function.iterate_succ_apply]
    have h1 : tentMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      apply Subtype.ext
      rw [tentMap_apply]
      have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [hnot, ↓reduceIte]
      norm_num
    rw [h1]
    exact tentMap.mem_regularPoints_iff.mp zero_mem_tentMap_regularPoints m

/-- `Example \ref{ANZIE}` (`main.tex:1446-1507`, `fig:GABRIELA`): the 4-piece map `anzieMap` has
topological entropy at least `log 2` (obtained from the rescaled tent map on the compact
pseudo-invariant subset `anzieSub = [1/2, 1]` and `Lemma \ref{INVARIANTENTROPY}`). -/
theorem log_two_le_pcEntropy_anzieMap :
    ((Real.log 2 : ℝ) : EReal) ≤ pcEntropy anzieMap Set.univ := by
  have hneA : (anzieSub ∩ anzieMap.regularPoints).Nonempty := by
    let p : Set.Icc (0 : ℝ) 1 := ⟨5 / 6, ⟨by norm_num, by norm_num⟩⟩
    have hpfix : anzieMap p = p := by
      apply Subtype.ext
      change (anzieFun p : ℝ) = 5 / 6
      have h1 : ¬ (5 / 6 : ℝ) < 1 / 2 := by norm_num
      have h2 : (5 / 6 : ℝ) ≠ 1 / 2 := by norm_num
      have h3 : ¬ (5 / 6 : ℝ) < 3 / 4 := by norm_num
      have h4 : (5 / 6 : ℝ) ≠ 3 / 4 := by norm_num
      simp only [anzieFun, p, h1, h2, h3, h4, ↓reduceDIte]
      norm_num
    refine ⟨p, by simp [p]; norm_num, anzieMap.mem_regularPoints_iff.mpr fun n ↦ ?_⟩
    have hiter : anzieMap^[n] p = p := by
      induction n with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hpfix]
    rw [hiter, mem_boundarySet_anzieMap_iff]
    dsimp [p]
    norm_num
  have htent_le_A : pcEntropy tentMap Set.univ ≤ pcEntropy anzieMap anzieSub := by
    classical
    rw [pcEntropy_def, entropyOf_def]
    refine iSup₂_le fun ℬ hℬ ↦ ?_
    have hℬ' := isRelOpenCover_iff.mp hℬ
    have hℬpc := isPcCover_iff.mp hℬ'.1
    let 𝒞 : Set (Set (Set.Icc (0 : ℝ) 1)) := (fun B ↦ anzieEmbed '' B) '' ℬ
    have h𝒞cov : IsRelOpenCover anzieSub anzieSub 𝒞 := by
      rw [isRelOpenCover_iff, isPcCover_iff, isCollection_iff]
      refine ⟨⟨?_, ?_, fun y hyA ↦ ?_⟩, fun C hC ↦ ?_⟩
      · rintro ⟨B, hBℬ, h0⟩
        have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hBe ↦
          (isCollection_iff.mp hℬpc.1) (hBe ▸ hBℬ)
        obtain ⟨t, htB⟩ := hBne
        have : anzieEmbed t ∈ (∅ : Set (Set.Icc (0 : ℝ) 1)) := h0 ▸ ⟨t, htB, rfl⟩
        exact this
      · obtain ⟨B, hBℬ⟩ := hℬpc.2.1
        exact ⟨anzieEmbed '' B, B, hBℬ, rfl⟩
      · obtain ⟨B, hBℬ, hretB⟩ := Set.mem_sUnion.mp (hℬpc.2.2 (Set.mem_univ (anzieRetract y)))
        exact Set.mem_sUnion.mpr ⟨anzieEmbed '' B, ⟨B, hBℬ, rfl⟩,
          ⟨anzieRetract y, hretB, anzieEmbed_anzieRetract hyA⟩⟩
      · rcases hC with ⟨B, hBℬ, rfl⟩
        obtain ⟨U, hUo, hUeq⟩ := hℬ'.2 B hBℬ
        rw [Set.inter_univ] at hUeq
        refine ⟨anzieRetract ⁻¹' U, hUo.preimage continuous_anzieRetract, ?_⟩
        dsimp only
        rw [hUeq, anzieEmbed_image_eq]
    have hle : pcCoverEntropy tentMap Set.univ ℬ ≤ pcCoverEntropy anzieMap anzieSub 𝒞 := by
      have htne : (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet).Nonempty := by
        simpa [tentMap.regularPoints_eq] using tentMap.nonempty_regularPoints
      have hane : (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet).Nonempty :=
        anzieMap.regularPoints_eq ▸ hneA
      have htmap : MapsTo tentMap (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
          (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet) := by
        simpa using mapsTo_regularPointsOf tentMap tentMap.boundarySet
      have hamap : MapsTo anzieMap (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet)
          (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet) :=
        anzieMap.regularPoints_eq ▸
          (isInvariantOrPseudoInvariant_iff.mpr
            (Or.inr isPseudoInvariant_anzieSub)).mapsTo_inter_regularPoints
      have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
          ℬ < ⊤ :=
        (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬ).trans_lt
          (hℬ.subcoverMincard_lt_top isCompact_univ)
      have h𝒞fin : Dynamics.subcoverMincard
          (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet) 𝒞 < ⊤ :=
        (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
          (h𝒞cov.subcoverMincard_lt_top isCompact_anzieSub)
      have hlim_shift : Tendsto (fun n : ℕ ↦
          Real.log ((Dynamics.subcoverMincard
            (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet)
            (pcDynCover anzieMap anzieMap.boundarySet 𝒞 n)).toNat : ℝ) / (n : ℝ) +
          Real.log 3 / (n : ℝ)) atTop
          (𝓝 (coverEntropyOf anzieMap anzieMap.boundarySet anzieSub 𝒞)) := by
        have h1 := tendsto_coverEntropyOf hane hamap h𝒞fin
        have h2 : Tendsto (fun n : ℕ ↦ Real.log 3 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa only [add_zero] using h1.add h2
      rw [pcCoverEntropy_def, pcCoverEntropy_def]
      refine le_of_tendsto_of_tendsto (tendsto_coverEntropyOf htne htmap hℬfin) hlim_shift
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hcov_a_fin : Dynamics.subcoverMincard
          (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet)
          (pcDynCover anzieMap anzieMap.boundarySet 𝒞 (m + 1)) < ⊤ := by
        have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := anzieMap.boundarySet)
          hamap h𝒞fin (m + 1)
        rwa [Set.inter_assoc, Set.inter_self] at h
      obtain ⟨G, hGC, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hcov_a_fin
      have hGpos : 1 ≤ G.card := by
        by_contra h0
        have hGe : G = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨y, hy⟩ := hane
        have := hGcov hy
        simp [hGe] at this
      have hcov_t_full : Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet ⊆
          ⋃₀ pcDynCover tentMap tentMap.boundarySet ℬ (m + 1) := by
        intro t ht
        have htreg : t ∈ tentMap.regularPoints := tentMap.regularPoints_eq ▸ ht.2
        choose B hBℬ hBt using fun k : Fin (m + 1) ↦
          Set.mem_sUnion.mp (hℬpc.2.2 (Set.mem_univ (tentMap^[k.1] t)))
        let E : Set (Set.Icc (0 : ℝ) 1) :=
          ⋂ k : Fin (m + 1), (tentMap^[k.1]) ⁻¹' (B k \ tentMap.boundarySet)
        have htE : t ∈ E := Set.mem_iInter.mpr fun k ↦
          ⟨hBt k, tentMap.mem_regularPoints_iff.mp htreg k.1⟩
        refine Set.mem_sUnion.mpr ⟨E, ?_, htE⟩
        rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
        refine ⟨⟨t, htE⟩, fun k ↦ (tentMap^[k.1]) ⁻¹' (B k \ tentMap.boundarySet), fun k ↦ ?_, rfl⟩
        exact mem_pcPreimage_iff.mpr ⟨⟨t, Set.mem_iInter.mp htE k⟩, B k \ tentMap.boundarySet,
          mem_pcSdiff_iff.mpr ⟨⟨tentMap^[k.1] t, Set.mem_iInter.mp htE k⟩, B k, hBℬ k, rfl⟩, rfl⟩
      obtain ⟨F₀, hF₀mem, h0F₀⟩ := Set.mem_sUnion.mp (hcov_t_full
        ⟨Set.mem_univ _, tentMap.regularPoints_eq ▸ zero_mem_tentMap_regularPoints⟩)
      obtain ⟨F₁, hF₁mem, h1F₁⟩ := Set.mem_sUnion.mp (hcov_t_full
        ⟨Set.mem_univ _, tentMap.regularPoints_eq ▸ one_mem_tentMap_regularPoints⟩)
      let pull : G → Set (Set.Icc (0 : ℝ) 1) := fun E ↦
        if hE : ∃ D : Fin (m + 1) → Set (Set.Icc (0 : ℝ) 1),
            (∀ k, D k ∈ ℬ) ∧
            E.1 = ⋂ k : Fin (m + 1),
              (anzieMap^[k.1]) ⁻¹' ((anzieEmbed '' D k) \ anzieMap.boundarySet) then
          let D := Classical.choose hE
          let F := ⋂ k : Fin (m + 1), (tentMap^[k.1]) ⁻¹' (D k \ tentMap.boundarySet)
          if F.Nonempty then F else F₀
        else F₀
      let H : Finset (Set (Set.Icc (0 : ℝ) 1)) := insert F₀ (insert F₁ (G.attach.image pull))
      have hHsub : (H : Set (Set (Set.Icc (0 : ℝ) 1))) ⊆
          pcDynCover tentMap tentMap.boundarySet ℬ (m + 1) := by
        intro F hF
        simp only [H, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image] at hF
        rcases hF with rfl | rfl | ⟨E, _, rfl⟩
        · exact hF₀mem
        · exact hF₁mem
        · dsimp only [pull]
          split_ifs with hE hneF
          · rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
            have hD := (Classical.choose_spec hE).1
            refine ⟨hneF, fun k ↦ (tentMap^[k.1]) ⁻¹'
              (Classical.choose hE k \ tentMap.boundarySet), fun k ↦ ?_, rfl⟩
            obtain ⟨t₀, ht₀⟩ := hneF
            exact mem_pcPreimage_iff.mpr ⟨⟨t₀, Set.mem_iInter.mp ht₀ k⟩,
              Classical.choose hE k \ tentMap.boundarySet,
              mem_pcSdiff_iff.mpr ⟨⟨tentMap^[k.1] t₀, Set.mem_iInter.mp ht₀ k⟩,
                Classical.choose hE k, hD k, rfl⟩, rfl⟩
          · exact hF₀mem
          · exact hF₀mem
      have hHcov : Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet ⊆ ⋃ F ∈ H, F := by
        intro t ht
        by_cases ht0 : (t : ℝ) = 0
        · have ht_eq : t = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext ht0
          exact Set.mem_iUnion₂.mpr ⟨F₀, Finset.mem_insert_self _ _, ht_eq ▸ h0F₀⟩
        · by_cases ht1 : (t : ℝ) = 1
          · have ht_eq : t = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext ht1
            exact Set.mem_iUnion₂.mpr
              ⟨F₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ht_eq ▸ h1F₁⟩
          · have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
            have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
            have htreg : t ∈ tentMap.regularPoints := tentMap.regularPoints_eq ▸ ht.2
            have hy_mem : anzieEmbed t ∈ anzieSub ∩
                regularPointsOf anzieMap anzieMap.boundarySet := by
              refine ⟨by change 1 / 2 ≤ (1 + (t : ℝ)) / 2; linarith, ?_⟩
              rw [← anzieMap.regularPoints_eq, PcMap.mem_regularPoints_iff]
              intro k
              exact (anzieMap_iterate_anzieEmbed htreg ht0' ht1' k).2
            obtain ⟨E, hEG, hyE⟩ := Set.mem_iUnion₂.mp (hGcov hy_mem)
            have hE_dyn : E ∈ pcDynCover anzieMap anzieMap.boundarySet 𝒞 (m + 1) := hGC hEG
            rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff] at hE_dyn
            rcases hE_dyn with ⟨_, A₀, hA₀, hEeq⟩
            choose B₀ hB₀mem hB₀eq using fun k : Fin (m + 1) ↦ (mem_pcPreimage_iff.mp (hA₀ k)).2
            choose C₀ hC₀𝒞 hC₀eq using fun k : Fin (m + 1) ↦ (mem_pcSdiff_iff.mp (hB₀mem k)).2
            choose D₀ hD₀ℬ hD₀eq using fun k : Fin (m + 1) ↦ hC₀𝒞 k
            have hEex : ∃ D : Fin (m + 1) → Set (Set.Icc (0 : ℝ) 1),
                (∀ k, D k ∈ ℬ) ∧
                E = ⋂ k : Fin (m + 1),
                  (anzieMap^[k.1]) ⁻¹' ((anzieEmbed '' D k) \ anzieMap.boundarySet) := by
              refine ⟨D₀, hD₀ℬ, ?_⟩
              rw [hEeq]
              congr 1
              funext k
              rw [← hB₀eq k, ← hC₀eq k, ← hD₀eq k]
            have htF : t ∈ ⋂ k : Fin (m + 1),
                (tentMap^[k.1]) ⁻¹' (Classical.choose hEex k \ tentMap.boundarySet) := by
              have hspec := (Classical.choose_spec hEex).2
              rw [hspec] at hyE
              refine Set.mem_iInter.mpr fun k ↦ ?_
              have hmemk := Set.mem_iInter.mp hyE k
              rw [Set.mem_preimage, (anzieMap_iterate_anzieEmbed htreg ht0' ht1' k.1).1] at hmemk
              rcases hmemk.1 with ⟨u, huD, huEq⟩
              exact ⟨anzieEmbed_injective huEq ▸ huD, tentMap.mem_regularPoints_iff.mp htreg k.1⟩
            refine Set.mem_iUnion₂.mpr ⟨pull ⟨E, hEG⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem pull (Finset.mem_attach G ⟨E, hEG⟩))), ?_⟩
            dsimp only [pull]
            simp only [hEex, ↓reduceDIte, show (⋂ k : Fin (m + 1),
              (tentMap^[k.1]) ⁻¹' (Classical.choose hEex k \ tentMap.boundarySet)).Nonempty from
              ⟨t, htF⟩, ↓reduceIte]
            exact htF
      have hcard_le : (Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
          (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1))).toNat ≤ 3 * G.card := by
        have h1 : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
            (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1)) ≤ H.card :=
          Dynamics.subcoverMincard_le_card hHsub hHcov
        have h2 : H.card ≤ G.card + 2 := by
          calc
            H.card ≤ (insert F₁ (G.attach.image pull)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ((G.attach.image pull).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ (G.attach.card + 1) + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
            _ = G.card + 2 := by rw [Finset.card_attach]
        have h3 : (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
            (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1))).toNat ≤ H.card := by
          exact_mod_cast ENat.toNat_le_of_le_natCast h1
        omega
      have hGeq : (Dynamics.subcoverMincard
          (anzieSub ∩ regularPointsOf anzieMap anzieMap.boundarySet)
          (pcDynCover anzieMap anzieMap.boundarySet 𝒞 (m + 1))).toNat = G.card := by
        rw [← hGcard, ENat.toNat_natCast]
      have hTpos : 1 ≤ (Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
          (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1))).toNat := by
        have hfinT : Dynamics.subcoverMincard
            (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
            (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1)) < ⊤ := by
          have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := tentMap.boundarySet)
            htmap hℬfin (m + 1)
          rwa [Set.inter_assoc, Set.inter_self] at h
        obtain ⟨K, _, hKcov, hKcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hfinT
        rw [← hKcard, ENat.toNat_natCast]
        by_contra h0
        have hKe : K = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨t, ht⟩ := htne
        have := hKcov ht
        simp [hKe] at this
      have hlog : Real.log ((Dynamics.subcoverMincard
            (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
            (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1))).toNat : ℝ) ≤
          Real.log ((G.card : ℝ)) + Real.log 3 := by
        have hTposR : (0 : ℝ) < ((Dynamics.subcoverMincard
            (Set.univ ∩ regularPointsOf tentMap tentMap.boundarySet)
            (pcDynCover tentMap tentMap.boundarySet ℬ (m + 1))).toNat : ℝ) :=
          Nat.cast_pos.mpr hTpos
        have hGposR : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hGpos
        have h1 := Real.log_le_log hTposR (Nat.cast_le.mpr hcard_le)
        push_cast at h1
        rw [Real.log_mul (by norm_num) hGposR.ne'] at h1
        linarith
      dsimp only
      rw [hGeq, ← add_div]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
    rw [pcCoverEntropy_def, pcCoverEntropy_def] at hle
    rw [pcEntropy_def]
    exact (EReal.coe_le_coe_iff.mpr hle).trans (coe_coverEntropyOf_le_entropyOf anzieMap _ _ h𝒞cov)
  calc
    ((Real.log 2 : ℝ) : EReal) = pcEntropy tentMap Set.univ := pcEntropy_tentMap.symm
    _ ≤ pcEntropy anzieMap anzieSub := htent_le_A
    _ ≤ pcEntropy anzieMap Set.univ :=
      pcEntropy_le_univ isCompact_anzieSub
        (isInvariantOrPseudoInvariant_iff.mpr (Or.inr isPseudoInvariant_anzieSub)) hneA

/-- `Example \ref{IET}` (`main.tex:1510-1511`): no bijective `PcMap` is topologically conjugate
to `anzieMap`. -/
theorem not_isTopConj_of_bijective_anzieMap {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Function.Bijective f) :
    ¬ ∃ φ, IsTopConj f anzieMap φ := by
  have hlog2 : (0 : EReal) < ((Real.log 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (Real.log_pos one_lt_two)
  exact not_isTopConj_of_bijective_of_pos_pcEntropy hf
    (lt_of_lt_of_le hlog2 log_two_le_pcEntropy_anzieMap)

end AnzieEntropy

end Papers.arxiv_2404_10867
