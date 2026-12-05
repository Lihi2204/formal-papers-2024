module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.PrimalRibbons

/-!
# Column (Burge) Insertion `F^col` and Symmetry of `colGrowthRules`

Forward and reverse Burge bumping on multisets, bijectivity of `colInsertBij`, and the symmetric
column insertion local growth rules `colGrowthRules` (`F^col`) for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.2 and Remark 2.12). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Burge bumping pool and steps: `colBumpingPool`, `colStepPick`, `colStepPick_spec`,
  `colBumpList`, `colBumpList_add`, `card_colBumpList_fst`, `colInsertMultiset`.
- Reverse bumping and bijection: `wtFin`, `revStepPick`, `colBumpList_reverse_step`,
  `colInsertBij`.
- Column growth rules and symmetry: `colGrowthRules`, `addMultiset_colGrowthRules`,
  `count_colInsertMultiset_congr`, `rowLen_colGrowthRules_zero`, `rowLen_colGrowthRules_succ`,
  `colGrowthRules_isSymmetric`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Column (Burge) Insertion Bijection `F^col` and `colGrowthRules` -/

/-- Available addable pool `S^∞_k` (with `k` copies of `0` and `cap t` copies of `t.succ`). -/
def colBumpingPool {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) : Multiset (Fin (d + 1)) :=
  Multiset.replicate k 0 + ∑ t : Fin d, Multiset.replicate (cap t) t.succ
theorem colBumpingPool_def {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    colBumpingPool cap k =
      Multiset.replicate k 0 + ∑ t : Fin d, Multiset.replicate (cap t) t.succ := by rfl

@[simp] theorem count_colBumpingPool_zero {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    (colBumpingPool cap k).count 0 = k := by
  rw [colBumpingPool_def, Multiset.count_add, Multiset.count_sum']
  simp [Multiset.count_replicate, Fin.succ_ne_zero]

@[simp] theorem count_colBumpingPool_succ {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) (t : Fin d) :
    (colBumpingPool cap k).count t.succ = cap t := by
  rw [colBumpingPool_def, Multiset.count_add, Multiset.count_sum']
  simp [Multiset.count_replicate, Ne.symm (Fin.succ_ne_zero t), Fin.succ_inj]

/-- Single forward Burge bumping choice: largest `y ∈ B` strictly smaller than `x`. -/
def colStepPick {d : ℕ} (B : Multiset (Fin (d + 1))) (x : WithTop (Fin (d + 1))) :
    Fin (d + 1) :=
  (B.toFinset.filter fun y ↦ WithTop.some y < x).sup id
theorem colStepPick_def {d : ℕ} (B : Multiset (Fin (d + 1))) (x : WithTop (Fin (d + 1))) :
    colStepPick B x = (B.toFinset.filter fun y ↦ WithTop.some y < x).sup id := by rfl

theorem colStepPick_spec {d : ℕ} {B : Multiset (Fin (d + 1))} {x : WithTop (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∈ B) (hx : WithTop.some (0 : Fin (d + 1)) < x) :
    colStepPick B x ∈ B ∧ WithTop.some (colStepPick B x) < x ∧
      ∀ z ∈ B, WithTop.some z < x → z ≤ colStepPick B x := by
  let F := B.toFinset.filter fun y ↦ WithTop.some y < x
  have h0F : (0 : Fin (d + 1)) ∈ F := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h0, hx⟩
  obtain ⟨w, hw, hweq⟩ := Finset.sup_mem_of_nonempty (f := id) ⟨0, h0F⟩
  have hmF : colStepPick B x ∈ F := by rw [colStepPick_def, ← hweq]; exact hw
  obtain ⟨hmB, hmx⟩ := Finset.mem_filter.mp hmF
  exact ⟨Multiset.mem_toFinset.mp hmB, hmx, fun z hzB hzx ↦
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hzB, hzx⟩)⟩

/-- Iterated forward Burge bumping along a list of upper bounds `xs`. -/
def colBumpList {d : ℕ} : Multiset (Fin (d + 1)) → List (WithTop (Fin (d + 1))) →
    Multiset (Fin (d + 1)) × Multiset (Fin (d + 1))
  | B, [] => (0, B)
  | B, x :: xs =>
    let y := colStepPick B x
    let res := colBumpList (B.erase y) xs
    (y ::ₘ res.1, res.2)

@[simp] theorem colBumpList_nil {d : ℕ} (B : Multiset (Fin (d + 1))) :
    colBumpList B [] = (0, B) := by rfl

@[simp] theorem colBumpList_cons {d : ℕ} (B : Multiset (Fin (d + 1)))
    (x : WithTop (Fin (d + 1))) (xs : List (WithTop (Fin (d + 1)))) :
    colBumpList B (x :: xs) =
      let y := colStepPick B x
      let res := colBumpList (B.erase y) xs
      (y ::ₘ res.1, res.2) := by rfl

private theorem count_zero_erase_ge {d : ℕ} (B : Multiset (Fin (d + 1))) (y : Fin (d + 1)) :
    B.count 0 - 1 ≤ (B.erase y).count 0 := by
  by_cases hy : y = 0; · subst hy; rw [Multiset.count_erase_self]
  · rw [Multiset.count_erase_of_ne (Ne.symm hy)]; omega

theorem colBumpList_add {d : ℕ} {B : Multiset (Fin (d + 1))}
    {xs : List (WithTop (Fin (d + 1)))} (hlen : xs.length ≤ B.count 0)
    (hpos : ∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) :
    (colBumpList B xs).1 + (colBumpList B xs).2 = B := by
  induction xs generalizing B with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    have h0 : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hyB := (colStepPick_spec h0 (hpos x List.mem_cons_self)).1
    have hcnt := count_zero_erase_ge B (colStepPick B x)
    simp only [colBumpList_cons, Multiset.cons_add]
    rw [ih (by omega) (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)), Multiset.cons_erase hyB]

theorem card_colBumpList_fst {d : ℕ} (B : Multiset (Fin (d + 1)))
    (xs : List (WithTop (Fin (d + 1)))) : (colBumpList B xs).1.card = xs.length := by
  induction xs generalizing B with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Multiset-level column (Burge) insertion map `F^col`. -/
def colInsertMultiset {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    (R : Multiset (Fin (d + 1))) : Multiset (Fin (d + 1)) :=
  (colBumpList (colBumpingPool cap k - R)
    ((R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·))).1
theorem colInsertMultiset_def {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) (R : Multiset (Fin (d + 1))) :
    colInsertMultiset cap k R = (colBumpList (colBumpingPool cap k - R)
      ((R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·))).1 := by rfl

/-- Finite part of a multiset in `WithTop (Fin (d + 1))`. -/
def wtFin {d : ℕ} (M : Multiset (WithTop (Fin (d + 1)))) : Multiset (Fin (d + 1)) :=
  M.filterMap (WithTop.recTopCoe none some)
theorem wtFin_def {d : ℕ} (M : Multiset (WithTop (Fin (d + 1)))) :
    wtFin M = M.filterMap (WithTop.recTopCoe none some) := by rfl

@[simp] private theorem wtFin_cons_top {d : ℕ} (M : Multiset (WithTop (Fin (d + 1)))) :
    wtFin (⊤ ::ₘ M) = wtFin M := Multiset.filterMap_cons_none ⊤ M rfl
@[simp] private theorem wtFin_cons_coe {d : ℕ} (r : Fin (d + 1))
    (M : Multiset (WithTop (Fin (d + 1)))) :
    wtFin (WithTop.some r ::ₘ M) = r ::ₘ wtFin M :=
  Multiset.filterMap_cons_some _ (WithTop.some r) M rfl
@[simp] private theorem wtFin_add {d : ℕ} (M₁ M₂ : Multiset (WithTop (Fin (d + 1)))) :
    wtFin (M₁ + M₂) = wtFin M₁ + wtFin M₂ := Multiset.filterMap_add _ _ _
private theorem wtFin_map_some {d : ℕ} (R : Multiset (Fin (d + 1))) :
    wtFin (R.map WithTop.some) = R := by
  induction R using Multiset.induction_on with
  | empty => rfl
  | cons a R ih => rw [Multiset.map_cons, wtFin_cons_coe, ih]
private theorem wtFin_replicate_top {d : ℕ} (n : ℕ) :
    wtFin (Multiset.replicate n (⊤ : WithTop (Fin (d + 1)))) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Multiset.replicate_succ, wtFin_cons_top, ih]

/-- Single reverse Burge bumping choice: smallest element in `U` strictly above `y`, or `⊤`. -/
def revStepPick {d : ℕ} (U : Multiset (Fin (d + 1))) (y : Fin (d + 1)) :
    WithTop (Fin (d + 1)) :=
  if h : (U.toFinset.filter (y < ·)).Nonempty then
    WithTop.some ((U.toFinset.filter (y < ·)).min' h)
  else ⊤
theorem revStepPick_def {d : ℕ} (U : Multiset (Fin (d + 1))) (y : Fin (d + 1)) :
    revStepPick U y = if h : (U.toFinset.filter (y < ·)).Nonempty then
      WithTop.some ((U.toFinset.filter (y < ·)).min' h) else ⊤ := by rfl

private theorem lt_revStepPick {d : ℕ} (U : Multiset (Fin (d + 1))) (y : Fin (d + 1)) :
    WithTop.some y < revStepPick U y := by
  rw [revStepPick]; split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact WithTop.coe_lt_top y

private theorem revStepPick_congr {d : ℕ} {U₁ U₂ : Multiset (Fin (d + 1))} {y : Fin (d + 1)}
    (h : ∀ z, y < z → (z ∈ U₁ ↔ z ∈ U₂)) : revStepPick U₁ y = revStepPick U₂ y := by
  have hfin : U₁.toFinset.filter (y < ·) = U₂.toFinset.filter (y < ·) := by
    ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h z h2).mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(h z h2).mpr h1, h2⟩⟩
  simp only [revStepPick, hfin]

/-- Reverse-step decomposition of forward Burge bumping. -/
theorem colBumpList_reverse_step {d : ℕ} {B : Multiset (Fin (d + 1))}
    {xs : List (WithTop (Fin (d + 1)))} (hpw : xs.Pairwise (· ≤ ·))
    (hlen : xs.length ≤ B.count 0) (hpos : ∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x)
    {ym : Fin (d + 1)} (hym_mem : ym ∈ (colBumpList B xs).1)
    (hym_max : ∀ z ∈ (colBumpList B xs).1, z ≤ ym) :
    let xm := revStepPick ((colBumpList B xs).2 + wtFin ↑xs) ym
    xm ∈ xs ∧
      colBumpList (B.erase ym) (xs.erase xm) =
        ((colBumpList B xs).1.erase ym, (colBumpList B xs).2) := by
  induction xs generalizing B with
  | nil => simp at hym_mem
  | cons x₁ xs' ih =>
    simp only [List.length_cons] at hlen; obtain ⟨hx₁_le, hpw'⟩ := List.pairwise_cons.mp hpw
    have h0B : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    obtain ⟨_, hy₁_lt, hy₁_max⟩ := colStepPick_spec h0B (hpos x₁ List.mem_cons_self)
    set y₁ := colStepPick B x₁
    have hcnt' : xs'.length ≤ (B.erase y₁).count 0 := by
      have := count_zero_erase_ge B y₁; omega
    have hpos' : ∀ x ∈ xs', WithTop.some (0 : Fin (d + 1)) < x :=
      fun x hx ↦ hpos x (List.mem_cons_of_mem x₁ hx)
    have hadd' := colBumpList_add hcnt' hpos'
    simp only [colBumpList_cons] at hym_mem hym_max ⊢
    by_cases hy₁ : y₁ = ym
    · have hall_ge : ∀ z ∈ (colBumpList (B.erase y₁) xs').2 + wtFin ↑(x₁ :: xs'),
          ym < z → x₁ ≤ WithTop.some z := by
        intro z hz hlt; rw [Multiset.mem_add] at hz; rcases hz with hzB | hzW
        · have hzB' : z ∈ B := Multiset.mem_of_mem_erase
            (by rw [← hadd']; exact Multiset.mem_add.mpr (Or.inr hzB))
          by_contra hnot; rw [not_le] at hnot
          exact not_le_of_gt (hy₁ ▸ hlt) (hy₁_max z hzB' hnot)
        · simp only [wtFin, Multiset.mem_filterMap, Multiset.mem_coe] at hzW
          obtain ⟨w, hw_mem, hw_eq⟩ := hzW; cases w using WithTop.recTopCoe with
          | top => simp at hw_eq
          | coe r =>
            simp only [WithTop.recTopCoe_coe, Option.some.injEq] at hw_eq; subst hw_eq
            rcases List.mem_cons.mp hw_mem with rfl | hr'
            · exact le_rfl
            · exact hx₁_le _ hr'
      have hxm_eq : revStepPick ((colBumpList (B.erase y₁) xs').2 + wtFin ↑(x₁ :: xs')) ym =
          x₁ := by
        cases x₁ using WithTop.recTopCoe with
        | top =>
          rw [revStepPick]; split_ifs with h
          · obtain ⟨z, hz⟩ := h; obtain ⟨hzU, hlt⟩ := Finset.mem_filter.mp hz
            exact absurd (top_le_iff.mp (hall_ge z (Multiset.mem_toFinset.mp hzU) hlt))
              WithTop.coe_ne_top
          · rfl
        | coe r₁ =>
          have hr₁_mem : r₁ ∈ (colBumpList (B.erase y₁) xs').2 +
              wtFin ↑(WithTop.some r₁ :: xs') := by
            apply Multiset.mem_add.mpr; right
            rw [← Multiset.cons_coe, wtFin_cons_coe]; exact Multiset.mem_cons_self _ _
          have hr₁_F : r₁ ∈ ((colBumpList (B.erase y₁) xs').2 +
              wtFin ↑(WithTop.some r₁ :: xs')).toFinset.filter (ym < ·) :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr₁_mem,
              WithTop.coe_lt_coe.mp (hy₁ ▸ hy₁_lt)⟩
          rw [revStepPick]; split_ifs with h; swap; · exact False.elim (h ⟨r₁, hr₁_F⟩)
          congr 1; refine le_antisymm (Finset.min'_le _ _ hr₁_F) ?_
          obtain ⟨hmU, hmlt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
          exact WithTop.coe_le_coe.mp (hall_ge _ (Multiset.mem_toFinset.mp hmU) hmlt)
      rw [hxm_eq, List.erase_cons_head, show colStepPick B x₁ = ym from hy₁,
        Multiset.erase_cons_head]
      exact ⟨List.mem_cons_self, rfl⟩
    · have hym_A' : ym ∈ (colBumpList (B.erase y₁) xs').1 := by
        rcases Multiset.mem_cons.mp hym_mem with rfl | h
        · exact (hy₁ rfl).elim
        · exact h
      have hy₁_lt_ym : y₁ < ym := lt_of_le_of_ne (hym_max y₁ (Multiset.mem_cons_self _ _)) hy₁
      have hym_max' : ∀ z ∈ (colBumpList (B.erase y₁) xs').1, z ≤ ym :=
        fun z hz ↦ hym_max z (Multiset.mem_cons_of_mem hz)
      have hx₁_le_ym : x₁ ≤ WithTop.some ym := by
        by_contra hgt; rw [not_le] at hgt
        have hym_B : ym ∈ B := Multiset.mem_of_mem_erase
          (by rw [← hadd']; exact Multiset.mem_add.mpr (Or.inl hym_A'))
        exact not_le_of_gt hy₁_lt_ym (hy₁_max ym hym_B hgt)
      have hxm_congr : revStepPick ((colBumpList (B.erase y₁) xs').2 + wtFin ↑(x₁ :: xs')) ym =
          revStepPick ((colBumpList (B.erase y₁) xs').2 + wtFin ↑xs') ym :=
        revStepPick_congr fun z hlt ↦ by
          rw [← Multiset.cons_coe]; cases x₁ using WithTop.recTopCoe with
          | top => rw [wtFin_cons_top]
          | coe r₁ =>
            rw [wtFin_cons_coe]; have : z ≠ r₁ := by have := WithTop.coe_le_coe.mp hx₁_le_ym; omega
            simp [Multiset.mem_add, this]
      obtain ⟨hxm_mem', hbump'⟩ := ih hpw' hcnt' hpos' hym_A' hym_max'
      rw [hxm_congr]
      have hxm_ne_x₁ : revStepPick ((colBumpList (B.erase y₁) xs').2 + wtFin ↑xs') ym ≠ x₁ :=
        fun heq ↦ not_lt_of_ge hx₁_le_ym
          (heq ▸ lt_revStepPick ((colBumpList (B.erase y₁) xs').2 + wtFin ↑xs') ym)
      have hpick_eq : colStepPick (B.erase ym) x₁ = y₁ := by
        have hF : (B.erase ym).toFinset.filter (fun y ↦ WithTop.some y < x₁) =
            B.toFinset.filter (fun y ↦ WithTop.some y < x₁) := by
          ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Multiset.mem_of_mem_erase h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
          exact (Multiset.mem_erase_of_ne (ne_of_lt (WithTop.coe_lt_coe.mp
            (lt_of_lt_of_le h2 hx₁_le_ym)))).mpr h1
        simp only [colStepPick_def, hF, y₁]
      refine ⟨List.mem_cons_of_mem x₁ hxm_mem', ?_⟩
      rw [List.erase_cons_tail (fun h ↦ hxm_ne_x₁ (beq_iff_eq.mp h).symm)]
      simp only [colBumpList_cons, hpick_eq]; rw [Multiset.erase_comm B ym y₁, hbump']
      exact Prod.ext (Multiset.erase_cons_tail _ hy₁).symm rfl

private def eraseOpt {d : ℕ} (U : Multiset (Fin (d + 1))) :
    WithTop (Fin (d + 1)) → Multiset (Fin (d + 1)) :=
  WithTop.recTopCoe U (fun r ↦ U.erase r)

private def colUnbumpList {d : ℕ} : Multiset (Fin (d + 1)) → List (Fin (d + 1)) →
    List (WithTop (Fin (d + 1)))
  | _, [] => []
  | U, y :: ys =>
    let x := revStepPick U y
    x :: colUnbumpList (eraseOpt U x) ys

private theorem wtFin_erase_of_mem {d : ℕ} {xs : List (WithTop (Fin (d + 1)))}
    {x : WithTop (Fin (d + 1))} (hx : x ∈ xs) (B_end : Multiset (Fin (d + 1))) :
    eraseOpt (B_end + wtFin ↑xs) x = B_end + wtFin ↑(xs.erase x) := by
  rw [← Multiset.coe_erase]
  obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.mpr hx)
  cases x using WithTop.recTopCoe with
  | top => simp [eraseOpt, hM', Multiset.erase_cons_head, wtFin_cons_top]
  | coe r =>
    simp only [eraseOpt, WithTop.recTopCoe_coe]
    rw [hM', Multiset.erase_cons_head, wtFin_cons_coe, Multiset.add_cons, Multiset.erase_cons_head]

private theorem colUnbumpList_recover {d : ℕ} :
    ∀ (ys : List (Fin (d + 1))) (B : Multiset (Fin (d + 1)))
      (xs : List (WithTop (Fin (d + 1)))),
      ys.Pairwise (· ≥ ·) → (↑ys : Multiset (Fin (d + 1))) = (colBumpList B xs).1 →
      xs.Pairwise (· ≤ ·) → xs.length ≤ B.count 0 →
      (∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) →
      (↑(colUnbumpList ((colBumpList B xs).2 + wtFin ↑xs) ys) :
        Multiset (WithTop (Fin (d + 1)))) = ↑xs
  | [], B, xs, _, hys, _, _, _ => by
    have hlen : xs.length = 0 := by rw [← card_colBumpList_fst B xs, ← hys]; rfl
    cases List.eq_nil_of_length_eq_zero hlen; rfl
  | ym :: ys', B, xs, hpw_y, hys, hpw_x, hlen, hpos => by
    obtain ⟨hym_ge, hpw_y'⟩ := List.pairwise_cons.mp hpw_y
    have hym_mem : ym ∈ (colBumpList B xs).1 := by
      rw [← hys, ← Multiset.cons_coe]; exact Multiset.mem_cons_self _ _
    have hym_max : ∀ z ∈ (colBumpList B xs).1, z ≤ ym := by
      intro z hz; rw [← hys, ← Multiset.cons_coe, Multiset.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_rfl
      · exact hym_ge z (Multiset.mem_coe.mp hz')
    obtain ⟨hxm_mem, hbump'⟩ := colBumpList_reverse_step hpw_x hlen hpos hym_mem hym_max
    set xm := revStepPick ((colBumpList B xs).2 + wtFin ↑xs) ym
    have hys' : (↑ys' : Multiset (Fin (d + 1))) = (colBumpList (B.erase ym) (xs.erase xm)).1 := by
      rw [hbump', ← hys, ← Multiset.cons_coe, Multiset.erase_cons_head]
    have hlen' : (xs.erase xm).length ≤ (B.erase ym).count 0 := by
      rw [List.length_erase_of_mem hxm_mem]
      have := List.length_pos_of_mem hxm_mem; have := count_zero_erase_ge B ym; omega
    have hpos' : ∀ x ∈ xs.erase xm, WithTop.some (0 : Fin (d + 1)) < x :=
      fun x hx ↦ hpos x (List.mem_of_mem_erase hx)
    simp only [colUnbumpList, ← Multiset.cons_coe]; rw [wtFin_erase_of_mem hxm_mem]
    have hb2 : (colBumpList B xs).2 = (colBumpList (B.erase ym) (xs.erase xm)).2 := by rw [hbump']
    rw [hb2, colUnbumpList_recover ys' (B.erase ym) (xs.erase xm) hpw_y' hys' (hpw_x.erase xm)
      hlen' hpos', ← hb2, ← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hxm_mem)]

private theorem colInsertMultiset_setup {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    {R : Multiset (Fin (d + 1))} (hk : R.card ≤ k) (h0 : (0 : Fin (d + 1)) ∉ R) :
    let xs := (R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·)
    let B₀ := colBumpingPool cap k - R
    xs.length = k ∧ B₀.count 0 = k ∧
      (∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) ∧
      (colBumpList B₀ xs).1 + (colBumpList B₀ xs).2 = B₀ := by
  let xs := (R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·)
  let B₀ := colBumpingPool cap k - R
  have hlen : xs.length = k := by
    rw [Multiset.length_sort, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
  have hB₀ : B₀.count 0 = k := by
    rw [Multiset.count_sub, count_colBumpingPool_zero, Multiset.count_eq_zero.mpr h0, Nat.sub_zero]
  have hpos : ∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x := by
    intro x hx; rw [Multiset.mem_sort, Multiset.mem_add] at hx; rcases hx with hxR | hxT
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hxR
      exact WithTop.coe_lt_coe.mpr (Fin.pos_of_ne_zero fun hr0 ↦ h0 (hr0 ▸ hr))
    · rw [Multiset.eq_of_mem_replicate hxT]; exact WithTop.coe_lt_top 0
  exact ⟨hlen, hB₀, hpos, colBumpList_add (B := B₀) (xs := xs) (by omega) hpos⟩

private def colUninsertMultiset {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    (A : Multiset (Fin (d + 1))) : Multiset (Fin (d + 1)) :=
  wtFin ↑(colUnbumpList (colBumpingPool cap k - A) (A.sort (· ≥ ·)))

private theorem colUninsertMultiset_colInsertMultiset {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    {R : Multiset (Fin (d + 1))} (hk : R.card ≤ k) (h0 : (0 : Fin (d + 1)) ∉ R)
    (hcap : ∀ t, R.count t.succ ≤ cap t) :
    colUninsertMultiset cap k (colInsertMultiset cap k R) = R := by
  obtain ⟨hlen, hB₀, hpos, hadd⟩ := colInsertMultiset_setup cap k hk h0
  let xs := (R.map WithTop.some + Multiset.replicate (k - R.card) ⊤).sort (· ≤ ·)
  let B₀ := colBumpingPool cap k - R
  have hR_le : R ≤ colBumpingPool cap k := Multiset.le_iff_count.mpr fun x ↦
    Fin.cases (by rw [Multiset.count_eq_zero.mpr h0]; exact Nat.zero_le _)
      (fun t ↦ by rw [count_colBumpingPool_succ]; exact hcap t) x
  set A := (colBumpList B₀ xs).1; set B_end := (colBumpList B₀ xs).2
  have hwt : wtFin ↑xs = R := by
    rw [Multiset.sort_eq, wtFin_add, wtFin_map_some, wtFin_replicate_top, add_zero]
  have hpool : colBumpingPool cap k - A = B_end + wtFin ↑xs := by
    rw [hwt]; ext z
    have h1 := congrArg (Multiset.count z) hadd
    have h2 := congrArg (Multiset.count z) (Multiset.sub_add_cancel hR_le)
    rw [Multiset.count_sub, Multiset.count_add]; rw [Multiset.count_add] at h1 h2; omega
  rw [colUninsertMultiset, show colInsertMultiset cap k R = A from rfl, hpool,
    colUnbumpList_recover (A.sort (· ≥ ·)) B₀ xs (Multiset.pairwise_sort _ _)
      (Multiset.sort_eq _ _) (Multiset.pairwise_sort _ _) (by rw [hlen, hB₀]) hpos, hwt]

private theorem colInsertMultiset_valid {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    {R : Multiset (Fin (d + 1))} (hk : R.card ≤ k) (h0 : (0 : Fin (d + 1)) ∉ R) :
    (colInsertMultiset cap k R).card = k ∧
      ∀ t, (colInsertMultiset cap k R).count t.succ ≤ cap t := by
  obtain ⟨hlen, _, _, hadd⟩ := colInsertMultiset_setup cap k hk h0
  refine ⟨by rw [colInsertMultiset_def, card_colBumpList_fst, hlen], fun t ↦ ?_⟩
  have hle : colInsertMultiset cap k R ≤ colBumpingPool cap k - R :=
    Multiset.le_iff_exists_add.mpr ⟨_, hadd.symm⟩
  simpa [count_colBumpingPool_succ] using
    Multiset.le_iff_count.mp (le_trans hle (Multiset.sub_le_self _ _)) t.succ

private def colDomFinset {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    Finset (Multiset (Fin (d + 1))) :=
  (colBumpingPool cap k).powerset.toFinset.filter fun R ↦
    R.card ≤ k ∧ (0 : Fin (d + 1)) ∉ R ∧ ∀ t, R.count t.succ ≤ cap t

private def colCodFinset {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    Finset (Multiset (Fin (d + 1))) :=
  (colBumpingPool cap k).powerset.toFinset.filter fun S ↦ S.card = k ∧ ∀ t, S.count t.succ ≤ cap t

private def colDomEquiv {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    {R : Multiset (Fin (d + 1)) //
      R.card ≤ k ∧ (0 : Fin (d + 1)) ∉ R ∧ ∀ t, R.count t.succ ≤ cap t} ≃
      {R // R ∈ colDomFinset cap k} where
  toFun R := ⟨R.1, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_powerset.mpr <| Multiset.le_iff_count.mpr <| by
      intro x; refine Fin.cases ?_ ?_ x
      · rw [Multiset.count_eq_zero.mpr R.2.2.1]; exact Nat.zero_le _
      · intro t; rw [count_colBumpingPool_succ]; exact R.2.2.2 t), R.2⟩⟩
  invFun R := ⟨R.1, (Finset.mem_filter.mp R.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def colCodEquiv {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    {S : Multiset (Fin (d + 1)) // S.card = k ∧ ∀ t, S.count t.succ ≤ cap t} ≃
      {S // S ∈ colCodFinset cap k} where
  toFun S := ⟨S.1, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_powerset.mpr <| Multiset.le_iff_count.mpr <| by
      intro x; refine Fin.cases ?_ ?_ x
      · rw [count_colBumpingPool_zero]; exact le_trans (Multiset.count_le_card 0 S.1)
          (le_of_eq S.2.1)
      · intro t; rw [count_colBumpingPool_succ]; exact S.2.2 t), S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_filter.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Multiset-level column (Burge) insertion bijection `F^col`. -/
noncomputable def colInsertBij {d : ℕ} (cap : Fin d → ℕ) (k : ℕ) :
    {R : Multiset (Fin (d + 1)) //
      R.card ≤ k ∧ (0 : Fin (d + 1)) ∉ R ∧ ∀ t, R.count t.succ ≤ cap t} ≃
      {S : Multiset (Fin (d + 1)) // S.card = k ∧ ∀ t, S.count t.succ ≤ cap t} :=
  let f : {R // R ∈ colDomFinset cap k} → {S // S ∈ colCodFinset cap k} := fun R ↦
    let hR := (Finset.mem_filter.mp R.2).2
    colCodEquiv cap k ⟨colInsertMultiset cap k R.1, colInsertMultiset_valid cap k hR.1 hR.2.1⟩
  have hinj : Function.Injective f := fun R₁ R₂ h ↦ by
    have h₁ := (Finset.mem_filter.mp R₁.2).2; have h₂ := (Finset.mem_filter.mp R₂.2).2
    have hval : colInsertMultiset cap k R₁.1 = colInsertMultiset cap k R₂.1 :=
      congrArg Subtype.val ((colCodEquiv cap k).injective h)
    apply Subtype.ext
    rw [← colUninsertMultiset_colInsertMultiset cap k h₁.1 h₁.2.1 h₁.2.2,
      ← colUninsertMultiset_colInsertMultiset cap k h₂.1 h₂.2.1 h₂.2.2, hval]
  have hcard : Fintype.card {R // R ∈ colDomFinset cap k} =
      Fintype.card {S // S ∈ colCodFinset cap k} :=
    Fintype.card_congr (((colDomEquiv cap k).symm.trans (rowInsertBij cap k)).trans
      (colCodEquiv cap k))
  ((colDomEquiv cap k).trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩))).trans
    (colCodEquiv cap k).symm

@[simp] theorem colInsertBij_apply_val {d : ℕ} (cap : Fin d → ℕ) (k : ℕ)
    (R : {R : Multiset (Fin (d + 1)) //
      R.card ≤ k ∧ (0 : Fin (d + 1)) ∉ R ∧ ∀ t, R.count t.succ ≤ cap t}) :
    (colInsertBij cap k R).1 = colInsertMultiset cap k R.1 := by
  dsimp [colInsertBij, colCodEquiv, colDomEquiv]; rfl

/-- Local growth rules `F^col` induced by column (Burge) insertion. -/
noncomputable def colGrowthRules : LocalGrowthRules where
  rule lam rho k :=
    if h : PrimalCompatible lam rho then
      ((remMultisetUpToEquiv h k).trans (colInsertBij (remRowCap lam rho) k)).trans
        (addMultisetEquiv h k).symm
    else emptyRuleEquiv h k

theorem addMultiset_colGrowthRules {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) :
    addMultiset lam rho (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).1 =
      colInsertMultiset (remRowCap lam rho) k (remMultiset lam rho μ) := by
  have h : PrimalCompatible lam rho := downSetUpTo_nonempty_iff.mp ⟨μ, hμ⟩
  have hrule : colGrowthRules.rule lam rho k ⟨μ, hμ⟩ =
      ((addMultisetEquiv h k).symm
        (colInsertBij (remRowCap lam rho) k (remMultisetUpToEquiv h k ⟨μ, hμ⟩))) := by
    dsimp [colGrowthRules]; split_ifs; rfl
  rw [hrule, ← addMultisetEquiv_apply_val h k]
  exact (congrArg Subtype.val ((addMultisetEquiv h k).apply_symm_apply _)).trans
    ((colInsertBij_apply_val _ _ _).trans (by rw [remMultisetUpToEquiv_apply_val]))

/-- Transport `colInsertMultiset` counts across equal `Fin` dimensions. -/
theorem count_colInsertMultiset_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {cap₁ : Fin d₁ → ℕ} {cap₂ : Fin d₂ → ℕ} (hcap : ∀ t, cap₁ t = cap₂ (t.cast hd))
    {R₁ : Multiset (Fin (d₁ + 1))} {R₂ : Multiset (Fin (d₂ + 1))}
    (hR : R₂ = R₁.map (Fin.cast (congrArg (· + 1) hd))) (k : ℕ) :
    (colInsertMultiset cap₁ k R₁).count 0 = (colInsertMultiset cap₂ k R₂).count 0 ∧
      ∀ t : Fin d₁, (colInsertMultiset cap₁ k R₁).count t.succ =
        (colInsertMultiset cap₂ k R₂).count (t.cast hd).succ := by
  subst hd
  have hc : cap₁ = cap₂ := funext hcap
  have hr : R₂ = R₁ := by simpa using hR
  subst hc; subst hr; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Row length `0` of `F^col_{lam, rho, k}(μ)` in terms of `colInsertMultiset`. -/
@[simp, grind =] theorem rowLen_colGrowthRules_zero {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) :
    (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).1.rowLen 0 =
      max (lam.rowLen 0) (rho.rowLen 0) +
        (colInsertMultiset (remRowCap lam rho) k (remMultiset lam rho μ)).count 0 := by
  obtain ⟨hν1, hν2, _⟩ := mem_upSet.mp (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  have hb := (interlacedBy_both_iff.mp ⟨hν1, hν2⟩ 0).2; rw [rowLen_sup] at hb
  have hc := congrArg (Multiset.count 0) (addMultiset_colGrowthRules hμ)
  rw [count_addMultiset_zero] at hc; omega

/-- Row length `r + 1` of `F^col_{lam, rho, k}(μ)` in terms of `colInsertMultiset`. -/
@[simp, grind =] theorem rowLen_colGrowthRules_succ {lam rho μ : YoungDiagram} {k : ℕ}
    (hμ : μ ∈ downSetUpTo lam rho k) (r : ℕ) :
    (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).1.rowLen (r + 1) =
      max (lam.rowLen (r + 1)) (rho.rowLen (r + 1)) +
        rowPosDelta lam rho (colInsertMultiset (remRowCap lam rho) k (remMultiset lam rho μ))
          r := by
  obtain ⟨hν1, hν2, _⟩ := mem_upSet.mp (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).2
  by_cases hr : r ∈ removableRows lam rho
  · obtain ⟨t, rfl⟩ := exists_remRowAt_of_mem hr
    have hc := congrArg (Multiset.count t.succ) (addMultiset_colGrowthRules hμ)
    rw [count_addMultiset_succ] at hc
    have hb1 := (interlacedBy_both_iff.mp ⟨hν1, hν2⟩ (remRowAt lam rho t + 1)).2
    rw [rowLen_sup] at hb1; rw [rowPosDelta_remRowAt]; omega
  · rw [rowLen_succ_of_mem_upSet_of_notMem (colGrowthRules.rule lam rho k ⟨μ, hμ⟩).2 hr,
      rowPosDelta_of_notMem _ hr, add_zero]

/-- Column insertion local growth rules `F^col` are symmetric (`Remark 2.9`). -/
theorem colGrowthRules_isSymmetric : colGrowthRules.IsSymmetric := by
  rw [LocalGrowthRules.isSymmetric_iff]; intro lam rho k μ hμ
  have hd : (removableRows lam rho).card = (removableRows rho lam).card :=
    congrArg Finset.card (removableRows_comm lam rho)
  have hcap : ∀ t, remRowCap lam rho t = remRowCap rho lam (t.cast hd) := fun t ↦ by
    rw [remRowCap_apply, remRowCap_apply, remRowAt_comm lam rho t, min_comm, max_comm]
  have hcast_inj : Function.Injective (Fin.cast (congrArg (· + 1) hd)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hR : remMultiset rho lam μ =
      (remMultiset lam rho μ).map (Fin.cast (congrArg (· + 1) hd)) := by
    refine Multiset.ext.mpr (Fin.cases ?_ (fun s ↦ ?_))
    · rw [count_remMultiset_zero,
        show (0 : Fin ((removableRows rho lam).card + 1)) =
          Fin.cast (congrArg (· + 1) hd) 0 from Fin.ext rfl,
        Multiset.count_map_eq_count' _ _ hcast_inj 0, count_remMultiset_zero]
    · let t : Fin (removableRows lam rho).card := s.cast hd.symm
      rw [count_remMultiset_succ,
        show s.succ = Fin.cast (congrArg (· + 1) hd) t.succ from Fin.ext rfl,
        Multiset.count_map_eq_count' _ _ hcast_inj t.succ, count_remMultiset_succ,
        remRowAt_comm lam rho t, show t.cast hd = s from Fin.ext rfl, min_comm]
  have hcc := count_colInsertMultiset_congr hd hcap hR k
  apply YoungDiagram.rowLen_injective; ext r; rcases r with _ | r
  · rw [rowLen_colGrowthRules_zero hμ, rowLen_colGrowthRules_zero (mem_downSetUpTo_comm.mp hμ),
      max_comm, hcc.1]
  · rw [rowLen_colGrowthRules_succ hμ r,
      rowLen_colGrowthRules_succ (mem_downSetUpTo_comm.mp hμ) r, max_comm]; congr 1
    rw [rowPosDelta_def, rowPosDelta_def]
    refine Fintype.sum_equiv (finCongr hd) _ _ fun t ↦ ?_
    have hcast : finCongr hd t = t.cast hd := rfl
    rw [hcast, ← remRowAt_comm lam rho t, hcc.2 t]

end Papers.arxiv_2404_04014
