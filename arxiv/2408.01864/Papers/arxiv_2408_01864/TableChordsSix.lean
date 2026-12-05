module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_01864.ChordsAndClassification

/-!
# Table 1 Chord Distance Frequencies at $r = 6$

This module formalizes the exact chord-length frequency counts in Table 1 of Cristian Cobeli,
Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant
involutive field* (`arXiv:2408.01864`, Section 2.2.2) for $r = 6$, together with a counterexample
to the swapped rows for $P = (2, 8)$ and $P = (21, 15)$, under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».chordCountSix`: number of points on
  $\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ at parabolic-taxicab distance $d$ from $P$.
- `Papers.«arxiv-2408.01864».tableChords_r6`: exact Table 1 chord distance counts for
  $P = (-6, -6)$, $P = (2, 8)$, and $P = (21, 15)$.
- `Papers.«arxiv-2408.01864».tableChords_r6_row_swap_counterexample`: disproof of the swapped
  Table 1 values for $P = (2, 8)$ and $P = (21, 15)$.

## Source correspondence
- `arXiv:2408.01864`, Section 2.2.2, Table 1 (`\label{TableChords}`).
-/

public section

namespace Papers.arxiv_2408_01864

section TableChordsExampleSix

/-- Number of points $Q \in \partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ at parabolic-taxicab distance
$d$ from a given point $P \in \mathbb{Z}^2$. -/
noncomputable def chordCountSix (p : ℤ × ℤ) (d : ℕ) : ℕ :=
  (parabolicSphere (0, 0) 6 ∩ {q : ℤ × ℤ | parabolicTaxicabDist p q = d}).ncard

private def allTR {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | true => allTR p xs
    | false => false

private lemma allTR_eq_all {α : Type} (p : α → Bool) (l : List α) :
    allTR p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [allTR, List.all_cons]
    cases p x <;> simp [ih]

private abbrev DepthEntry := (ℤ × ℤ) × ℕ
private abbrev DepthRow4 :=
  List DepthEntry × List DepthEntry × List DepthEntry × List DepthEntry
private abbrev DepthTable := DepthRow4 × DepthRow4 × DepthRow4 × DepthRow4

private def findDepthList (z : ℤ × ℤ) : List DepthEntry → Option ℕ
  | [] => none
  | (w, d) :: rest =>
    match decide (w = z) with
    | true => some d
    | false => findDepthList z rest

private lemma findDepthList_spec (z : ℤ × ℤ) (l : List DepthEntry) (d : ℕ) :
    findDepthList z l = some d → (z, d) ∈ l := by
  induction l with
  | nil => simp [findDepthList]
  | cons hd rest ih =>
    rcases hd with ⟨w, dw⟩
    simp only [findDepthList]
    by_cases hwz : w = z
    · subst hwz
      simp only [decide_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      intro h
      exact Or.inl h.symm
    · simp only [hwz, decide_false, List.mem_cons]
      intro h
      exact Or.inr (ih h)

private def getDepthRow4 (r : DepthRow4) (y : ℤ) : List DepthEntry :=
  if y % 4 = 0 then r.1
  else if y % 4 = 1 then r.2.1
  else if y % 4 = 2 then r.2.2.1
  else r.2.2.2

private def getDepthBucket (T : DepthTable) (z : ℤ × ℤ) : List DepthEntry :=
  if z.1 % 4 = 0 then getDepthRow4 T.1 z.2
  else if z.1 % 4 = 1 then getDepthRow4 T.2.1 z.2
  else if z.1 % 4 = 2 then getDepthRow4 T.2.2.1 z.2
  else getDepthRow4 T.2.2.2 z.2

private def lookupDepth (z : ℤ × ℤ) (T : DepthTable) : Option ℕ :=
  findDepthList z (getDepthBucket T z)

private def checkDepthBucket (R : ℕ) (T : DepthTable) (l : List DepthEntry) : Bool :=
  allTR (fun wd ↦
    if wd.2 < R then
      allTR (fun v ↦
        match lookupDepth v T with
        | some dv => decide (dv ≤ wd.2 + 1)
        | none => false) (parabolicNeighborsList wd.1)
    else true) l

private def checkDepthRow4 (R : ℕ) (T : DepthTable) (r : DepthRow4) : Bool :=
  checkDepthBucket R T r.1 && checkDepthBucket R T r.2.1 &&
  checkDepthBucket R T r.2.2.1 && checkDepthBucket R T r.2.2.2

private def checkDepthTable (p : ℤ × ℤ) (R : ℕ) (T : DepthTable) : Bool :=
  (match lookupDepth p T with | some 0 => true | _ => false) &&
  checkDepthRow4 R T T.1 && checkDepthRow4 R T T.2.1 &&
  checkDepthRow4 R T T.2.2.1 && checkDepthRow4 R T T.2.2.2

private lemma checkDepthRow4_mem {R : ℕ} {T : DepthTable} {r : DepthRow4} {y : ℤ}
    {wd : DepthEntry} (hr : checkDepthRow4 R T r = true) (hmem : wd ∈ getDepthRow4 r y) :
    wd.2 < R → ∀ v ∈ parabolicNeighborsList wd.1,
      ∃ dv ≤ wd.2 + 1, lookupDepth v T = some dv := by
  simp only [checkDepthRow4, Bool.and_eq_true, checkDepthBucket, allTR_eq_all,
    List.all_eq_true] at hr
  rcases hr with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hwd : (if wd.2 < R then
      (parabolicNeighborsList wd.1).all fun v ↦ match lookupDepth v T with
        | some dv => decide (dv ≤ wd.2 + 1) | none => false
      else true) = true := by
    dsimp only [getDepthRow4] at hmem
    split_ifs at hmem
    · exact h1 wd hmem
    · exact h2 wd hmem
    · exact h3 wd hmem
    · exact h4 wd hmem
  intro hlt v hv
  simp only [hlt, ↓reduceIte, List.all_eq_true] at hwd
  have hv_ok := hwd v hv
  cases hlu : lookupDepth v T with
  | none => simp [hlu] at hv_ok
  | some dv =>
    simp only [hlu, decide_eq_true_eq] at hv_ok
    exact ⟨dv, hv_ok, rfl⟩

private lemma lookupDepth_spec {p : ℤ × ℤ} {R : ℕ} {T : DepthTable}
    (hchk : checkDepthTable p R T = true) :
    ∀ k ≤ R, ∀ z : ℤ × ℤ, parabolicTaxicabDist p z ≤ k →
      ∃ d ≤ k, lookupDepth z T = some d := by
  simp only [checkDepthTable, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hp0, hr1⟩, hr2⟩, hr3⟩, hr4⟩
  have hbase : lookupDepth p T = some 0 := by
    cases h : lookupDepth p T with
    | none => simp [h] at hp0
    | some d =>
      rcases d with _ | _
      · rfl
      · simp [h] at hp0
  have hstep_nb : ∀ {y dy} (_ : dy < R) (_ : lookupDepth y T = some dy)
      {v} (_ : parabolicTaxicabGraph.Adj y v),
      ∃ dv ≤ dy + 1, lookupDepth v T = some dv := by
    intro y dy hdy hy v hadj
    have hmem_v : v ∈ parabolicNeighborsList y := mem_parabolicNeighborsList_iff.mpr hadj
    have hmem_y : (y, dy) ∈ getDepthBucket T y := findDepthList_spec y _ dy hy
    dsimp only [getDepthBucket] at hmem_y
    split_ifs at hmem_y
    · exact checkDepthRow4_mem hr1 hmem_y hdy v hmem_v
    · exact checkDepthRow4_mem hr2 hmem_y hdy v hmem_v
    · exact checkDepthRow4_mem hr3 hmem_y hdy v hmem_v
    · exact checkDepthRow4_mem hr4 hmem_y hdy v hmem_v
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hzp : z = p := (parabolicTaxicabDist_eq_zero_iff.mp (by omega)).symm
    subst hzp
    exact ⟨0, le_rfl, hbase⟩
  | succ k ih =>
    intro hk z hz
    rcases eq_or_lt_of_le hz with heq | hlt
    · obtain ⟨y, hy, hadj⟩ := exists_dist_eq_of_dist_eq_succ_aux heq
      obtain ⟨dy, hdy_le, hdy_lu⟩ := ih (by omega) y (by omega)
      obtain ⟨dv, hdv_le, hdv_lu⟩ := hstep_nb (by omega) hdy_lu hadj
      exact ⟨dv, by omega, hdv_lu⟩
    · obtain ⟨d, hd_le, hd_lu⟩ := ih (by omega) z (by omega)
      exact ⟨d, by omega, hd_lu⟩

private lemma dist_gt_of_lookupDepth {p : ℤ × ℤ} {R : ℕ} {T : DepthTable}
    (hchk : checkDepthTable p R T = true) {k : ℕ} (hk : k ≤ R) {z : ℤ × ℤ}
    (hlu : match lookupDepth z T with | some d => k < d | none => true) :
    k < parabolicTaxicabDist p z := by
  by_contra hle
  obtain ⟨d, hd_le, hd_lu⟩ := lookupDepth_spec hchk k hk z (not_lt.mp hle)
  rw [hd_lu] at hlu
  omega

private def ball2List (q : ℤ × ℤ) : List (ℤ × ℤ) :=
  let n1 := parabolicNeighborsList q
  q :: (n1 ++ n1.flatMap parabolicNeighborsList)

private lemma mem_ball2List_of_dist_le_two {q z : ℤ × ℤ}
    (hz : parabolicTaxicabDist q z ≤ 2) : z ∈ ball2List q := by
  dsimp only [ball2List]
  rcases Nat.le_iff_lt_or_eq.mp hz with hlt | heq2
  · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_iff_lt_or_eq.mp with h0 | heq1
    · have hzq : z = q := (parabolicTaxicabDist_eq_zero_iff.mp (by omega)).symm
      subst hzq
      exact List.mem_cons_self
    · have hadj : parabolicTaxicabGraph.Adj q z := parabolicTaxicabDist_eq_one_iff_adj.mp heq1
      exact List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_parabolicNeighborsList_iff.mpr hadj))
  · obtain ⟨y, hy, hadj⟩ := exists_dist_eq_of_dist_eq_succ_aux heq2
    have hadj1 : parabolicTaxicabGraph.Adj q y := parabolicTaxicabDist_eq_one_iff_adj.mp hy
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr
      ⟨y, mem_parabolicNeighborsList_iff.mpr hadj1, mem_parabolicNeighborsList_iff.mpr hadj⟩

private def checkCertRow (p : ℤ × ℤ) (R : ℕ) (T : DepthTable)
    (row : (ℤ × ℤ) × ℕ × List ℕ) : Bool :=
  let (q, d, ops) := row
  decide (applyOpSeq ops p = q ∧ ops.length = d) &&
  match d with
  | 0 => decide (q = p)
  | 2 => decide (q ≠ p)
  | 4 => match lookupDepth q T with | some dq => decide (2 < dq) | none => true
  | 6 => match lookupDepth q T with | some dq => decide (4 < dq) | none => true
  | 8 =>
    if R ≥ 6 then
      match lookupDepth q T with | some dq => decide (6 < dq) | none => true
    else
      allTR (fun z ↦ match lookupDepth z T with | some dz => decide (4 < dz) | none => true)
        (ball2List q)
  | 10 =>
    if R ≥ 6 then
      allTR (fun z ↦ match lookupDepth z T with | some dz => decide (6 < dz) | none => true)
        (ball2List q)
    else false
  | _ => false

private lemma checkCertRow_spec (p : ℤ × ℤ) (hp_even : (p.1 + p.2) % 2 = 0)
    (R : ℕ) (hR4 : 4 ≤ R) (T : DepthTable) (hT : checkDepthTable p R T = true)
    (row : (ℤ × ℤ) × ℕ × List ℕ) (hq_sphere : row.1 ∈ parabolicSphere (0, 0) 6)
    (hchk : checkCertRow p R T row = true) :
    parabolicTaxicabDist p row.1 = row.2.1 := by
  rcases row with ⟨q, d, ops⟩
  dsimp only at hq_sphere ⊢
  simp only [checkCertRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨happly, hlen⟩, hlower⟩
  have hle : parabolicTaxicabDist p q ≤ d := by
    have h := parabolicTaxicabDist_applyOpSeq_le ops p
    rw [happly, hlen] at h
    exact h
  have hq_even : (q.1 + q.2) % 2 = 0 := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (parabolicTaxicabDist_modEq_coord_sum (0, 0) q)
    rw [mem_parabolicSphere_iff] at hq_sphere
    omega
  have hpq_even : (parabolicTaxicabDist p q : ℤ) % 2 = 0 := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (parabolicTaxicabDist_modEq_coord_sum p q)
    omega
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp only [decide_eq_true_eq] at hlower
    subst hlower
    simp
  · exact absurd hlower Bool.false_ne_true
  · simp only [decide_eq_true_eq, ne_eq] at hlower
    have hpos : 0 < parabolicTaxicabDist p q := by
      by_contra h0
      exact hlower (parabolicTaxicabDist_eq_zero_iff.mp (by omega)).symm
    omega
  · exact absurd hlower Bool.false_ne_true
  · have hgt : 2 < parabolicTaxicabDist p q := by
      apply dist_gt_of_lookupDepth hT (by omega : 2 ≤ R)
      cases hlu : lookupDepth q T with
      | none => trivial
      | some dq =>
        rw [hlu] at hlower
        simpa using hlower
    omega
  · exact absurd hlower Bool.false_ne_true
  · have hgt : 4 < parabolicTaxicabDist p q := by
      apply dist_gt_of_lookupDepth hT hR4
      cases hlu : lookupDepth q T with
      | none => trivial
      | some dq =>
        rw [hlu] at hlower
        simpa using hlower
    omega
  · exact absurd hlower Bool.false_ne_true
  · have hgt : 6 < parabolicTaxicabDist p q := by
      by_cases hR6 : 6 ≤ R
      · simp only [hR6, ↓reduceIte] at hlower
        apply dist_gt_of_lookupDepth hT hR6
        cases hlu : lookupDepth q T with
        | none => trivial
        | some dq =>
          rw [hlu] at hlower
          simpa using hlower
      · simp only [hR6, ↓reduceIte, allTR_eq_all, List.all_eq_true] at hlower
        by_contra hle6
        have hle6' : parabolicTaxicabDist p q ≤ 4 + 2 := by omega
        obtain ⟨z, hz1, hz2⟩ := exists_midpoint_of_dist_le_add hle6'
        have hz_b2 : z ∈ ball2List q := mem_ball2List_of_dist_le_two hz2
        have hz_ok := hlower z hz_b2
        have hgt4 : 4 < parabolicTaxicabDist p z := by
          apply dist_gt_of_lookupDepth hT hR4
          cases hlu : lookupDepth z T with
          | none => trivial
          | some dz =>
            rw [hlu] at hz_ok
            simpa using hz_ok
        omega
    omega
  · exact absurd hlower Bool.false_ne_true
  · cases n with
    | zero =>
      by_cases hR6 : 6 ≤ R
      · simp only [hR6, ↓reduceIte, allTR_eq_all, List.all_eq_true] at hlower
        have hgt8 : 8 < parabolicTaxicabDist p q := by
          by_contra hle8
          have hle8' : parabolicTaxicabDist p q ≤ 6 + 2 := by omega
          obtain ⟨z, hz1, hz2⟩ := exists_midpoint_of_dist_le_add hle8'
          have hz_b2 : z ∈ ball2List q := mem_ball2List_of_dist_le_two hz2
          have hz_ok := hlower z hz_b2
          have hgt6 : 6 < parabolicTaxicabDist p z := by
            apply dist_gt_of_lookupDepth hT hR6
            cases hlu : lookupDepth z T with
            | none => trivial
            | some dz =>
              rw [hlu] at hz_ok
              simpa using hz_ok
          omega
        omega
      · simp [hR6] at hlower
    | succ _ => exact absurd hlower Bool.false_ne_true

private lemma chordCountSix_eq_count_cert (p : ℤ × ℤ) (hp_even : (p.1 + p.2) % 2 = 0)
    (R : ℕ) (hR4 : 4 ≤ R) (T : DepthTable) (hT : checkDepthTable p R T = true)
    (certs : List ((ℤ × ℤ) × ℕ × List ℕ))
    (hall : allTR (checkCertRow p R T) certs = true)
    (hmap : certs.map Prod.fst = sphereSixList) (d : ℕ) :
    chordCountSix p d = (certs.filter fun r ↦ decide (r.2.1 = d)).length := by
  rw [allTR_eq_all, List.all_eq_true] at hall
  have hdist : ∀ r ∈ certs, parabolicTaxicabDist p r.1 = r.2.1 := by
    intro r hr
    have hmem_s : r.1 ∈ sphereSixList := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [mem_sphereSixList_iff] at hmem_s
    exact checkCertRow_spec p hp_even R hR4 T hT r hmem_s (hall r hr)
  have hnodup_map : (certs.map Prod.fst).Nodup := by
    rw [hmap]
    exact sphereSixList_nodup
  have hnodup_filt : ((certs.filter fun r ↦ decide (r.2.1 = d)).map Prod.fst).Nodup :=
    hnodup_map.sublist (List.filter_sublist.map Prod.fst)
  have hset :
      parabolicSphere (0, 0) 6 ∩ {q : ℤ × ℤ | parabolicTaxicabDist p q = d} =
        ((((certs.filter fun r ↦ decide (r.2.1 = d)).map Prod.fst).toFinset :
          Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq, ← mem_sphereSixList_iff]
    constructor
    · rintro ⟨hq, hd⟩
      have hq_map : q ∈ certs.map Prod.fst := by rwa [hmap]
      rcases List.mem_map.mp hq_map with ⟨r, hr, rfl⟩
      have hdr := hdist r hr
      exact ⟨r, ⟨hr, hdr.symm.trans hd⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hd⟩, rfl⟩
      have hq_s : r.1 ∈ sphereSixList := by
        rw [← hmap]
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hq_s, (hdist r hr).trans hd⟩
  rw [chordCountSix, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_filt,
    List.length_map]

private def tableNeg66 : DepthTable := (
  (
    [((0, 4), 4), ((0, -4), 4), ((-4, -4), 4), ((-4, 0), 4), ((-4, -8), 4), ((-8, -8), 4),
     ((4, 0), 4), ((-8, -4), 4), ((8, 4), 6), ((0, 0), 6), ((-8, -12), 6), ((4, 8), 6),
     ((-12, -8), 6), ((-12, -12), 6)],
    [((0, -3), 3), ((-4, -3), 3), ((-4, -7), 3), ((-8, -7), 3), ((0, 5), 5), ((-8, -3), 5),
     ((-4, 1), 5), ((4, 9), 5), ((4, 1), 5), ((-8, -11), 5), ((-12, -11), 5)],
    [((-4, -6), 2), ((-8, -6), 2), ((0, -2), 4), ((-4, -2), 4), ((-8, -10), 4), ((0, 6), 6),
     ((0, 2), 6), ((12, 6), 6), ((0, -6), 6), ((-12, -10), 6), ((-8, -2), 6), ((4, -2), 6),
     ((4, 10), 6), ((-4, 2), 6), ((8, 2), 6), ((-4, -10), 6), ((-12, -14), 6), ((4, 2), 6),
     ((8, 14), 6), ((-12, -6), 6)],
    [((-4, -1), 3), ((-4, -5), 3), ((-8, -5), 3), ((-8, -9), 3), ((0, 3), 5), ((0, -1), 5),
     ((0, -5), 5), ((4, -1), 5), ((-4, -9), 5), ((-12, -9), 5), ((8, 3), 5)]
  ),
  (
    [((-3, 0), 3), ((-3, -4), 3), ((-7, -8), 3), ((-7, -4), 3), ((9, 4), 5), ((1, 4), 5),
     ((1, -4), 5), ((5, 0), 5), ((-3, -8), 5), ((-11, -8), 5), ((-11, -12), 5)],
    [((-7, -7), 2), ((1, -3), 4), ((-3, -3), 4), ((-7, -3), 4), ((-3, 1), 4), ((-3, -7), 4),
     ((9, 5), 6), ((1, 5), 6), ((-7, -11), 6), ((5, 1), 6), ((-11, -7), 6), ((-11, -11), 6),
     ((5, 9), 6), ((-11, -15), 6), ((-15, -11), 6)],
    [((-7, -6), 1), ((-3, -6), 3), ((1, 6), 5), ((1, -2), 5), ((-3, -2), 5), ((-7, -10), 5),
     ((-7, -2), 5), ((-3, 2), 5), ((-11, -10), 5), ((-11, -6), 5)],
    [((-3, -5), 2), ((-7, -5), 2), ((-3, -1), 4), ((-7, -9), 4), ((-11, -9), 4), ((9, 15), 6),
     ((9, 3), 6), ((1, -1), 6), ((1, 3), 6), ((1, 7), 6), ((1, -5), 6), ((-7, -1), 6),
     ((5, -1), 6), ((13, 7), 6), ((5, 11), 6), ((-3, 3), 6), ((-3, -9), 6), ((-11, -13), 6),
     ((-11, -5), 6), ((-15, -13), 6)]
  ),
  (
    [((-6, -4), 2), ((-6, -8), 2), ((-2, -4), 4), ((-10, -8), 4), ((-2, 0), 4), ((10, 4), 6),
     ((2, 4), 6), ((-2, 4), 6), ((2, 8), 6), ((2, -4), 6), ((-6, 0), 6), ((2, 0), 6),
     ((6, 0), 6), ((14, 8), 6), ((6, 12), 6), ((-2, -8), 6), ((-10, -12), 6), ((-14, -12), 6),
     ((-10, -4), 6), ((-6, -12), 6)],
    [((-6, -7), 1), ((-6, -3), 3), ((2, -3), 5), ((-2, -3), 5), ((-2, 1), 5), ((6, 1), 5),
     ((-2, -7), 5), ((-10, -7), 5), ((-10, -11), 5), ((-6, -11), 5)],
    [((-6, -6), 0), ((-6, -2), 4), ((2, -2), 4), ((-2, -6), 4), ((-2, 2), 4), ((-10, -6), 4),
     ((-6, -10), 4), ((2, 6), 6), ((6, 2), 6), ((-2, -2), 6), ((-10, -10), 6),
     ((-14, -10), 6), ((-10, -14), 6)],
    [((-6, -5), 1), ((-2, -5), 3), ((-6, -9), 3), ((-6, -1), 5), ((2, 7), 5), ((2, -1), 5),
     ((-2, -1), 5), ((-2, 3), 5), ((-10, -9), 5), ((-10, -5), 5), ((-10, -13), 5)]
  ),
  (
    [((-5, -4), 3), ((-5, -8), 3), ((-1, -4), 3), ((-9, -8), 3), ((-1, 4), 5), ((-5, 0), 5),
     ((3, 8), 5), ((3, 0), 5), ((-1, 0), 5), ((-9, -12), 5), ((-9, -4), 5)],
    [((-5, -3), 2), ((-5, -7), 2), ((-1, -3), 4), ((-9, -7), 4), ((-9, -11), 4), ((-1, 5), 6),
     ((11, 5), 6), ((3, -3), 6), ((-1, 1), 6), ((-9, -3), 6), ((3, 9), 6), ((-5, 1), 6),
     ((3, 1), 6), ((7, 1), 6), ((-1, -7), 6), ((-5, -11), 6), ((15, 9), 6), ((7, 13), 6),
     ((-13, -11), 6), ((-13, -15), 6)],
    [((-5, -6), 1), ((-5, -2), 3), ((-9, -6), 3), ((-1, 2), 5), ((-1, -2), 5), ((3, -2), 5),
     ((-1, -6), 5), ((-9, -10), 5), ((-5, -10), 5), ((7, 2), 5), ((-13, -10), 5)],
    [((-5, -5), 2), ((-5, -1), 4), ((3, -1), 4), ((-5, -9), 4), ((-1, -5), 4), ((-9, -5), 4),
     ((-1, 3), 4), ((-9, -9), 4), ((7, 3), 6), ((-1, -1), 6), ((3, 7), 6), ((-13, -9), 6),
     ((-9, -13), 6)]
  )
)

private def tableP28 : DepthTable := (
  (
    [((16, 8), 2), ((4, 8), 2), ((0, 8), 2), ((32, 24), 4), ((16, 24), 4), ((12, 8), 4),
     ((4, 0), 4), ((-8, -12), 4), ((-8, -4), 4), ((0, -4), 4), ((4, 12), 4), ((4, -4), 4),
     ((0, 4), 4), ((-4, 0), 4), ((0, -8), 4), ((28, 20), 4), ((12, 20), 4)],
    [((16, 25), 3), ((16, 9), 3), ((4, 9), 3), ((-8, -3), 3), ((4, -3), 3), ((0, -3), 3),
     ((4, 1), 3), ((0, -7), 3), ((0, 9), 3)],
    [((32, 42), 4), ((32, 22), 4), ((16, 10), 4), ((16, 22), 4), ((16, 26), 4), ((16, 6), 4),
     ((4, 10), 4), ((0, -6), 4), ((0, 6), 4), ((-12, -10), 4), ((-8, -10), 4), ((-8, -2), 4),
     ((4, -2), 4), ((12, 6), 4), ((0, -2), 4), ((-4, -2), 4), ((-4, -6), 4), ((4, 2), 4),
     ((4, 6), 4), ((12, 18), 4), ((-12, -6), 4), ((0, 10), 4), ((20, 10), 4), ((36, 26), 4)],
    [((32, 23), 3), ((16, 23), 3), ((16, 7), 3), ((0, 7), 3), ((-4, -1), 3), ((4, -1), 3),
     ((4, 7), 3), ((12, 7), 3), ((0, -5), 3)]
  ),
  (
    [((1, 8), 1), ((17, 8), 3), ((13, 8), 3), ((-7, -4), 3), ((1, -4), 3), ((5, 8), 3),
     ((13, 20), 3)],
    [((-7, -3), 2), ((1, -3), 2), ((1, 9), 2), ((17, 9), 2), ((17, 25), 4), ((29, 21), 4),
     ((13, 21), 4), ((13, 9), 4), ((5, 9), 4), ((-7, -11), 4), ((5, -3), 4), ((1, 5), 4),
     ((5, 1), 4), ((1, -7), 4), ((13, 5), 4), ((9, 5), 4)],
    [((-7, -10), 3), ((-7, -2), 3), ((1, 6), 3), ((1, -2), 3), ((1, -6), 3), ((1, 10), 3),
     ((17, 26), 3), ((17, 10), 3), ((13, 6), 3)],
    [((1, -5), 2), ((1, 7), 2), ((13, 7), 2), ((33, 23), 4), ((17, 23), 4), ((13, 23), 4),
     ((17, 27), 4), ((17, 7), 4), ((13, 19), 4), ((-7, -9), 4), ((-7, -1), 4), ((-7, -5), 4),
     ((1, -1), 4), ((-3, -1), 4), ((-11, -5), 4), ((5, -1), 4), ((5, 3), 4), ((5, 7), 4),
     ((1, 11), 4), ((17, 11), 4), ((21, 11), 4)]
  ),
  (
    [((2, 8), 0), ((14, 8), 2), ((2, -4), 2), ((14, 24), 4), ((34, 24), 4), ((18, 8), 4),
     ((14, 20), 4), ((-6, -8), 4), ((-6, -4), 4), ((-10, -4), 4), ((2, 0), 4), ((-2, 0), 4),
     ((6, 8), 4), ((-2, 8), 4), ((18, 28), 4), ((2, 12), 4), ((2, 4), 4)],
    [((2, -3), 1), ((2, 9), 1), ((14, 21), 3), ((14, 9), 3), ((-6, -3), 3), ((18, 9), 3),
     ((2, 5), 3)],
    [((2, -2), 2), ((2, 10), 2), ((2, 6), 2), ((14, 6), 4), ((14, 22), 4), ((30, 22), 4),
     ((14, 10), 4), ((6, 10), 4), ((-2, 6), 4), ((-6, -10), 4), ((-6, -2), 4), ((18, 10), 4),
     ((2, -6), 4), ((10, 6), 4), ((-10, -14), 4), ((-10, -6), 4), ((18, 26), 4)],
    [((2, 7), 1), ((14, 23), 3), ((14, 7), 3), ((2, -1), 3), ((2, -5), 3), ((-10, -5), 3),
     ((2, 11), 3)]
  ),
  (
    [((15, 8), 1), ((3, 8), 1), ((15, 24), 3), ((3, -4), 3), ((-9, -4), 3), ((3, 0), 3),
     ((-1, 8), 3)],
    [((15, 9), 2), ((3, -3), 2), ((3, 9), 2), ((15, 25), 4), ((15, 21), 4), ((35, 25), 4),
     ((15, 5), 4), ((-5, -3), 4), ((-9, -3), 4), ((-1, -3), 4), ((-5, -7), 4), ((3, 1), 4),
     ((-1, 1), 4), ((3, 5), 4), ((-13, -7), 4), ((-1, -7), 4), ((-1, 9), 4), ((19, 9), 4),
     ((19, 29), 4), ((11, 17), 4), ((11, 5), 4)],
    [((15, 22), 3), ((15, 10), 3), ((15, 6), 3), ((3, 10), 3), ((3, -2), 3), ((-5, -2), 3),
     ((3, 6), 3), ((19, 10), 3), ((11, 6), 3)],
    [((15, 23), 2), ((15, 7), 2), ((3, -1), 2), ((3, 7), 2), ((31, 23), 4), ((-1, 7), 4),
     ((15, 11), 4), ((3, 11), 4), ((3, -5), 4), ((-5, -1), 4), ((-9, -13), 4), ((-9, -5), 4),
     ((11, 7), 4), ((-1, -5), 4), ((-1, -9), 4), ((19, 11), 4)]
  )
)

private def tableP2115 : DepthTable := (
  (
    [((36, 28), 2), ((20, 28), 2), ((20, 16), 2), ((12, 16), 2), ((12, 8), 4), ((0, 4), 4),
     ((8, 4), 4), ((8, 16), 4), ((24, 16), 4), ((36, 44), 4), ((24, 28), 4), ((20, 12), 4),
     ((24, 32), 4), ((20, 24), 4), ((8, 12), 4), ((4, 12), 4)],
    [((36, 45), 3), ((36, 29), 3), ((20, 13), 3), ((20, 29), 3), ((20, 25), 3), ((20, 17), 3),
     ((12, 9), 3), ((12, 17), 3), ((8, 13), 3)],
    [((20, 26), 2), ((20, 14), 2), ((8, 14), 2), ((4, 6), 4), ((12, 6), 4), ((8, 6), 4),
     ((12, 10), 4), ((12, 14), 4), ((8, 2), 4), ((36, 46), 4), ((36, 30), 4), ((36, 26), 4),
     ((20, 30), 4), ((40, 30), 4), ((32, 26), 4), ((24, 30), 4), ((24, 34), 4), ((24, 14), 4),
     ((20, 18), 4), ((12, 18), 4), ((16, 18), 4)],
    [((20, 15), 1), ((12, 15), 3), ((8, 15), 3), ((36, 27), 3), ((20, 27), 3), ((24, 15), 3),
     ((8, 3), 3)]
  ),
  (
    [((21, 28), 1), ((21, 16), 1), ((9, 4), 3), ((9, 16), 3), ((37, 28), 3), ((13, 16), 3),
     ((21, 12), 3)],
    [((21, 29), 2), ((21, 17), 2), ((21, 13), 2), ((9, 13), 4), ((9, 5), 4), ((1, 5), 4),
     ((9, 17), 4), ((25, 17), 4), ((17, 13), 4), ((37, 45), 4), ((37, 29), 4), ((13, 17), 4),
     ((21, 25), 4), ((5, 13), 4), ((33, 41), 4), ((33, 25), 4), ((13, 9), 4)],
    [((21, 14), 1), ((9, 6), 3), ((9, 14), 3), ((21, 30), 3), ((21, 26), 3), ((33, 26), 3),
     ((21, 18), 3)],
    [((21, 15), 0), ((9, 15), 2), ((21, 27), 2), ((9, 7), 4), ((5, 7), 4), ((13, 15), 4),
     ((9, 3), 4), ((37, 47), 4), ((37, 27), 4), ((33, 27), 4), ((21, 31), 4), ((41, 31), 4),
     ((25, 15), 4), ((17, 15), 4), ((13, 11), 4), ((21, 19), 4), ((21, 11), 4)]
  ),
  (
    [((10, 16), 2), ((22, 28), 2), ((22, 16), 2), ((10, 8), 4), ((10, 4), 4), ((6, 8), 4),
     ((10, 12), 4), ((38, 28), 4), ((34, 28), 4), ((18, 28), 4), ((38, 48), 4), ((22, 32), 4),
     ((42, 32), 4), ((22, 12), 4), ((30, 24), 4), ((18, 24), 4), ((18, 16), 4), ((14, 16), 4),
     ((14, 12), 4), ((6, 0), 4), ((6, 12), 4)],
    [((10, 5), 3), ((10, 17), 3), ((10, 13), 3), ((22, 17), 3), ((22, 29), 3), ((38, 29), 3),
     ((22, 13), 3), ((14, 17), 3), ((6, 13), 3)],
    [((10, 6), 2), ((10, 14), 2), ((22, 30), 2), ((22, 14), 2), ((2, 6), 4), ((18, 14), 4),
     ((10, 18), 4), ((22, 18), 4), ((22, 26), 4), ((38, 30), 4), ((34, 42), 4), ((34, 26), 4),
     ((6, 14), 4), ((18, 26), 4), ((18, 22), 4), ((14, 18), 4)],
    [((10, 15), 1), ((22, 15), 1), ((10, 7), 3), ((22, 27), 3), ((34, 27), 3), ((22, 31), 3),
     ((18, 15), 3)]
  ),
  (
    [((11, 8), 3), ((11, 16), 3), ((23, 16), 3), ((35, 28), 3), ((23, 28), 3), ((19, 28), 3),
     ((23, 32), 3), ((19, 24), 3), ((19, 16), 3)],
    [((3, 1), 4), ((3, 5), 4), ((11, 17), 4), ((11, 5), 4), ((11, 9), 4), ((11, 13), 4),
     ((23, 17), 4), ((19, 25), 4), ((19, 13), 4), ((55, 45), 4), ((35, 45), 4), ((35, 29), 4),
     ((23, 29), 4), ((7, 13), 4), ((19, 29), 4), ((39, 29), 4), ((39, 49), 4), ((23, 33), 4),
     ((23, 13), 4), ((7, 1), 4), ((31, 25), 4), ((19, 17), 4), ((15, 17), 4), ((7, 9), 4)],
    [((3, 6), 3), ((11, 6), 3), ((11, 14), 3), ((19, 14), 3), ((39, 30), 3), ((23, 30), 3),
     ((23, 14), 3), ((7, 14), 3), ((19, 26), 3)],
    [((11, 15), 2), ((23, 15), 2), ((19, 15), 2), ((3, 7), 4), ((11, 7), 4), ((7, 15), 4),
     ((23, 31), 4), ((35, 43), 4), ((35, 27), 4), ((19, 27), 4), ((23, 19), 4), ((23, 27), 4),
     ((19, 11), 4), ((39, 31), 4), ((19, 23), 4), ((-1, 3), 4), ((7, 3), 4)]
  )
)

private def certNeg66 : List ((ℤ × ℤ) × ℕ × List ℕ) := [
  ((0, -6), 6, [0, 1, 0, 5, 5, 5]), ((1, -5), 6, [0, 1, 0, 2, 5, 5]),
  ((2, -4), 6, [0, 1, 0, 2, 2, 5]), ((3, -3), 6, [0, 1, 0, 2, 2, 2]),
  ((4, -2), 6, [0, 1, 3, 3, 4, 0]), ((5, -1), 6, [0, 1, 3, 4, 4, 0]),
  ((6, 0), 6, [0, 1, 4, 4, 4, 0]), ((7, 1), 6, [0, 2, 1, 4, 4, 0]),
  ((8, 2), 6, [0, 2, 2, 1, 4, 0]), ((9, 3), 6, [0, 1, 0, 1, 0, 5]),
  ((10, 4), 6, [0, 1, 0, 1, 0, 2]), ((11, 5), 6, [0, 1, 0, 1, 4, 0]),
  ((12, 6), 6, [0, 1, 0, 2, 1, 0]), ((13, 7), 6, [0, 1, 4, 0, 1, 0]),
  ((14, 8), 6, [0, 2, 1, 0, 1, 0]), ((15, 9), 6, [1, 0, 1, 0, 1, 0]),
  ((16, 10), 8, [0, 1, 3, 4, 0, 1, 0, 4]), ((17, 11), 8, [0, 1, 0, 3, 1, 0, 1, 0]),
  ((18, 12), 8, [0, 1, 0, 1, 5, 0, 1, 0]), ((19, 13), 8, [0, 1, 0, 1, 0, 3, 1, 0]),
  ((20, 14), 8, [0, 1, 0, 1, 0, 1, 5, 0]), ((21, 15), 8, [0, 1, 0, 1, 0, 1, 0, 3]),
  ((-5, -9), 4, [0, 5, 5, 5]), ((-4, -8), 4, [0, 2, 5, 5]), ((-3, -7), 4, [0, 2, 2, 5]),
  ((-2, -6), 4, [0, 2, 2, 2]), ((-1, -5), 4, [1, 0, 2, 2]),
  ((11, 7), 8, [0, 1, 0, 1, 4, 0, 4, 4]), ((12, 8), 8, [0, 1, 0, 2, 1, 0, 4, 4]),
  ((13, 9), 8, [0, 1, 4, 0, 1, 0, 4, 4]), ((14, 10), 8, [0, 2, 1, 0, 1, 0, 4, 4]),
  ((15, 11), 8, [1, 0, 1, 0, 1, 0, 4, 4]), ((-7, -9), 4, [1, 3, 1, 5]), ((-6, -8), 2, [5, 5]),
  ((-5, -7), 2, [0, 5]), ((-4, -6), 2, [0, 2]), ((7, 5), 8, [0, 1, 0, 1, 0, 3, 3, 4]),
  ((8, 6), 8, [0, 1, 0, 1, 0, 3, 4, 4]), ((9, 7), 8, [0, 1, 0, 1, 0, 4, 4, 4]),
  ((10, 8), 10, [0, 1, 0, 1, 0, 1, 2, 1, 4, 4]), ((-6, -6), 0, []), ((-5, -5), 2, [0, 4]),
  ((-4, -4), 4, [0, 1, 2, 1]), ((4, 4), 8, [0, 1, 0, 1, 2, 2, 2, 2]),
  ((5, 5), 10, [0, 1, 0, 1, 0, 3, 3, 3, 3, 4]), ((6, 6), 10, [0, 1, 0, 1, 0, 3, 3, 3, 4, 4]),
  ((-9, -7), 4, [0, 2, 5, 0]), ((-8, -6), 2, [3, 3]), ((-7, -5), 2, [1, 3]),
  ((-6, -4), 2, [1, 4]), ((5, 7), 8, [0, 1, 4, 0, 1, 2, 2, 2]),
  ((6, 8), 8, [0, 2, 1, 0, 1, 2, 2, 2]), ((7, 9), 8, [1, 0, 1, 0, 1, 2, 2, 2]),
  ((8, 10), 10, [0, 1, 0, 1, 0, 3, 1, 5, 5, 5]), ((-9, -5), 4, [1, 3, 3, 3]),
  ((-8, -4), 4, [1, 3, 3, 4]), ((-7, -3), 4, [0, 1, 3, 3]), ((-6, -2), 4, [0, 1, 3, 4]),
  ((-5, -1), 4, [0, 1, 4, 4]), ((7, 11), 8, [0, 1, 0, 1, 0, 3, 3, 1]),
  ((8, 12), 8, [0, 1, 0, 1, 0, 3, 1, 5]), ((9, 13), 8, [0, 1, 0, 1, 0, 1, 5, 5]),
  ((10, 14), 8, [0, 1, 0, 1, 0, 1, 2, 5]), ((11, 15), 8, [0, 1, 0, 1, 0, 1, 2, 2]),
  ((-6, 0), 6, [0, 1, 3, 4, 4, 4]), ((-5, 1), 6, [0, 1, 4, 4, 4, 4]),
  ((-4, 2), 6, [0, 2, 1, 4, 4, 4]), ((-3, 3), 6, [0, 2, 2, 1, 4, 4]),
  ((-2, 4), 6, [0, 1, 0, 1, 3, 3]), ((-1, 5), 6, [0, 1, 0, 1, 3, 4]),
  ((0, 6), 6, [0, 1, 0, 1, 4, 4]), ((1, 7), 6, [0, 1, 0, 2, 1, 4]),
  ((2, 8), 6, [0, 1, 0, 2, 2, 1]), ((3, 9), 6, [0, 1, 3, 4, 0, 1]),
  ((4, 10), 6, [0, 1, 4, 4, 0, 1]), ((5, 11), 6, [0, 2, 1, 4, 0, 1]),
  ((6, 12), 6, [0, 2, 2, 1, 0, 1]), ((7, 13), 6, [1, 0, 2, 1, 0, 1]),
  ((8, 14), 6, [1, 4, 0, 1, 0, 1]), ((9, 15), 6, [0, 1, 0, 1, 0, 1]),
  ((10, 16), 8, [0, 1, 0, 1, 0, 1, 2, 4]), ((11, 17), 8, [0, 1, 0, 1, 0, 2, 1, 2]),
  ((12, 18), 8, [0, 1, 0, 1, 4, 0, 1, 2]), ((13, 19), 8, [0, 1, 0, 2, 1, 0, 1, 2]),
  ((14, 20), 8, [0, 1, 4, 0, 1, 0, 1, 2]), ((15, 21), 8, [0, 2, 1, 0, 1, 0, 1, 2])
]
private def certP28 : List ((ℤ × ℤ) × ℕ × List ℕ) := [
  ((0, -6), 4, [0, 5, 0, 1]), ((1, -5), 2, [3, 1]), ((2, -4), 2, [1, 5]), ((3, -3), 2, [1, 2]),
  ((4, -2), 4, [1, 0, 4, 0]), ((5, -1), 4, [2, 1, 2, 2]), ((6, 0), 6, [0, 4, 0, 1, 2, 2]),
  ((7, 1), 6, [2, 1, 0, 4, 4, 0]), ((8, 2), 8, [0, 3, 4, 0, 1, 2, 2, 2]),
  ((9, 3), 6, [1, 3, 3, 1, 0, 5]), ((10, 4), 6, [1, 3, 1, 5, 0, 5]), ((11, 5), 4, [5, 5, 0, 5]),
  ((12, 6), 4, [1, 3, 1, 0]), ((13, 7), 2, [5, 0]), ((14, 8), 2, [0, 3]), ((15, 9), 2, [0, 4]),
  ((16, 10), 4, [0, 1, 2, 1]), ((17, 11), 4, [4, 0, 4, 4]), ((18, 12), 6, [0, 1, 2, 2, 1, 2]),
  ((19, 13), 6, [4, 0, 1, 2, 2, 1]), ((20, 14), 6, [5, 5, 5, 0, 1, 0]),
  ((21, 15), 6, [2, 5, 5, 0, 1, 0]), ((-5, -9), 6, [1, 0, 1, 0, 4, 0]),
  ((-4, -8), 6, [1, 0, 2, 1, 2, 2]), ((-3, -7), 6, [1, 4, 0, 1, 2, 2]),
  ((-2, -6), 6, [0, 5, 0, 1, 3, 3]), ((-1, -5), 4, [3, 1, 3, 3]), ((11, 7), 4, [2, 2, 5, 0]),
  ((12, 8), 4, [0, 3, 3, 3]), ((13, 9), 4, [0, 3, 3, 4]), ((14, 10), 4, [0, 3, 4, 4]),
  ((15, 11), 4, [0, 4, 4, 4]), ((-7, -9), 4, [1, 0, 1, 4]), ((-6, -8), 4, [1, 0, 2, 1]),
  ((-5, -7), 4, [1, 4, 0, 1]), ((-4, -6), 4, [2, 1, 0, 1]), ((7, 5), 6, [0, 3, 4, 4, 0, 1]),
  ((8, 6), 6, [0, 4, 4, 4, 0, 1]), ((9, 7), 6, [2, 2, 2, 2, 5, 0]),
  ((10, 8), 6, [0, 3, 3, 3, 3, 3]), ((-6, -6), 6, [1, 0, 2, 1, 4, 4]),
  ((-5, -5), 6, [1, 0, 2, 2, 1, 4]), ((-4, -4), 6, [1, 0, 2, 2, 2, 1]),
  ((4, 4), 6, [2, 2, 1, 4, 4, 4]), ((5, 5), 6, [2, 2, 2, 1, 4, 4]),
  ((6, 6), 6, [2, 2, 2, 2, 1, 4]), ((-9, -7), 6, [1, 0, 1, 3, 3, 1]),
  ((-8, -6), 6, [1, 0, 1, 3, 1, 5]), ((-7, -5), 4, [1, 0, 5, 5]), ((-6, -4), 4, [1, 0, 2, 5]),
  ((5, 7), 4, [2, 2, 2, 5]), ((6, 8), 4, [2, 2, 2, 2]), ((7, 9), 6, [0, 3, 3, 3, 4, 0]),
  ((8, 10), 6, [0, 3, 3, 4, 4, 0]), ((-9, -5), 4, [1, 5, 0, 5]), ((-8, -4), 4, [1, 0, 3, 5]),
  ((-7, -3), 2, [1, 0]), ((-6, -2), 4, [1, 0, 2, 4]), ((-5, -1), 4, [1, 4, 0, 4]),
  ((7, 11), 6, [0, 1, 2, 1, 4, 0]), ((8, 12), 6, [0, 1, 2, 2, 1, 0]),
  ((9, 13), 6, [2, 2, 5, 5, 0, 1]), ((10, 14), 6, [2, 2, 2, 5, 0, 1]),
  ((11, 15), 6, [0, 3, 3, 3, 3, 1]), ((-6, 0), 6, [1, 0, 1, 2, 1, 4]),
  ((-5, 1), 6, [1, 0, 1, 2, 2, 1]), ((-4, 2), 6, [2, 1, 0, 4, 4, 4]),
  ((-3, 3), 8, [0, 1, 3, 1, 5, 0, 5, 5]), ((-2, 4), 6, [0, 5, 5, 0, 5, 5]),
  ((-1, 5), 6, [0, 1, 3, 1, 0, 5]), ((0, 6), 4, [0, 5, 0, 5]), ((1, 7), 2, [3, 5]),
  ((2, 8), 0, []), ((3, 9), 2, [2, 4]), ((4, 10), 4, [0, 4, 0, 4]),
  ((5, 11), 6, [0, 1, 2, 1, 0, 4]), ((6, 12), 6, [0, 4, 4, 0, 4, 4]),
  ((7, 13), 8, [0, 1, 2, 1, 4, 0, 4, 4]), ((8, 14), 6, [5, 5, 5, 0, 1, 3]),
  ((9, 15), 6, [1, 3, 3, 1, 0, 1]), ((10, 16), 6, [1, 3, 1, 5, 0, 1]),
  ((11, 17), 4, [5, 5, 0, 1]), ((12, 18), 4, [2, 5, 0, 1]), ((13, 19), 4, [0, 3, 3, 1]),
  ((14, 20), 4, [0, 3, 1, 5]), ((15, 21), 4, [0, 1, 5, 5])
]
private def certP2115 : List ((ℤ × ℤ) × ℕ × List ℕ) := [
  ((0, -6), 8, [0, 1, 0, 3, 3, 3, 1, 5]), ((1, -5), 8, [0, 1, 0, 3, 3, 1, 5, 5]),
  ((2, -4), 8, [0, 1, 0, 3, 1, 5, 5, 5]), ((3, -3), 6, [5, 5, 5, 0, 1, 3]),
  ((4, -2), 6, [1, 3, 3, 1, 0, 1]), ((5, -1), 6, [1, 3, 1, 5, 0, 1]), ((6, 0), 4, [5, 5, 0, 1]),
  ((7, 1), 4, [2, 5, 0, 1]), ((8, 2), 4, [0, 3, 3, 1]), ((9, 3), 4, [0, 3, 1, 5]),
  ((10, 4), 4, [0, 1, 5, 5]), ((11, 5), 4, [0, 1, 2, 5]), ((12, 6), 4, [0, 1, 2, 2]),
  ((13, 7), 6, [0, 1, 0, 3, 4, 0]), ((14, 8), 6, [0, 1, 0, 4, 4, 0]),
  ((15, 9), 6, [4, 0, 1, 2, 2, 2]), ((16, 10), 8, [0, 1, 0, 1, 2, 2, 1, 0]),
  ((17, 11), 6, [0, 5, 5, 0, 5, 5]), ((18, 12), 6, [0, 1, 3, 1, 0, 5]),
  ((19, 13), 4, [0, 5, 0, 5]), ((20, 14), 2, [3, 5]), ((21, 15), 0, []),
  ((-5, -9), 6, [5, 5, 0, 1, 0, 1]), ((-4, -8), 6, [2, 5, 0, 1, 0, 1]),
  ((-3, -7), 6, [0, 3, 3, 1, 0, 1]), ((-2, -6), 6, [0, 3, 1, 5, 0, 1]),
  ((-1, -5), 6, [0, 1, 5, 5, 0, 1]), ((11, 7), 4, [0, 1, 2, 4]), ((12, 8), 4, [0, 2, 1, 2]),
  ((13, 9), 4, [4, 0, 1, 2]), ((14, 10), 6, [0, 2, 2, 1, 2, 2]),
  ((15, 11), 6, [0, 1, 3, 3, 1, 0]), ((-7, -9), 8, [0, 1, 2, 5, 0, 1, 0, 1]),
  ((-6, -8), 8, [0, 1, 0, 3, 3, 1, 0, 1]), ((-5, -7), 8, [0, 1, 0, 3, 1, 5, 0, 1]),
  ((-4, -6), 8, [0, 1, 0, 1, 5, 5, 0, 1]), ((7, 5), 6, [0, 1, 0, 2, 5, 0]),
  ((8, 6), 4, [0, 1, 3, 3]), ((9, 7), 4, [0, 1, 3, 4]), ((10, 8), 4, [0, 1, 4, 4]),
  ((-6, -6), 8, [0, 3, 1, 0, 1, 0, 1, 0]), ((-5, -5), 8, [0, 1, 5, 0, 1, 0, 1, 0]),
  ((-4, -4), 8, [0, 1, 0, 3, 1, 0, 1, 0]), ((4, 4), 6, [0, 1, 0, 2, 1, 4]),
  ((5, 5), 6, [0, 1, 0, 2, 2, 1]), ((6, 6), 6, [0, 1, 0, 2, 2, 2]),
  ((-9, -7), 8, [0, 3, 1, 5, 0, 1, 0, 5]), ((-8, -6), 8, [0, 1, 5, 5, 0, 1, 0, 5]),
  ((-7, -5), 8, [0, 1, 2, 5, 0, 1, 0, 5]), ((-6, -4), 6, [5, 0, 1, 0, 1, 0]),
  ((5, 7), 4, [0, 1, 4, 0]), ((6, 8), 4, [0, 2, 1, 0]), ((7, 9), 4, [4, 0, 1, 0]),
  ((8, 10), 6, [0, 1, 3, 3, 1, 5]), ((-9, -5), 8, [0, 1, 0, 3, 3, 3, 1, 0]),
  ((-8, -4), 8, [0, 1, 0, 3, 3, 1, 5, 0]), ((-7, -3), 8, [0, 1, 0, 3, 1, 5, 5, 0]),
  ((-6, -2), 8, [0, 1, 0, 1, 5, 5, 5, 0]), ((-5, -1), 6, [5, 5, 0, 1, 0, 5]),
  ((7, 11), 6, [0, 1, 3, 3, 1, 3]), ((8, 12), 4, [5, 0, 5, 5]), ((9, 13), 4, [0, 1, 3, 1]),
  ((10, 14), 2, [0, 5]), ((11, 15), 2, [0, 2]), ((-6, 0), 6, [0, 3, 3, 3, 1, 0]),
  ((-5, 1), 6, [0, 3, 3, 1, 5, 0]), ((-4, 2), 6, [0, 3, 1, 5, 5, 0]),
  ((-3, 3), 6, [0, 1, 5, 5, 5, 0]), ((-2, 4), 6, [0, 1, 2, 5, 5, 0]),
  ((-1, 5), 6, [0, 1, 2, 2, 5, 0]), ((0, 6), 6, [0, 1, 0, 3, 3, 3]),
  ((1, 7), 6, [0, 1, 0, 3, 3, 4]), ((2, 8), 6, [0, 1, 0, 3, 4, 4]),
  ((3, 9), 6, [0, 1, 0, 4, 4, 4]), ((4, 10), 6, [1, 3, 3, 1, 0, 5]),
  ((5, 11), 6, [1, 3, 1, 5, 0, 5]), ((6, 12), 4, [5, 5, 0, 5]), ((7, 13), 4, [1, 3, 1, 0]),
  ((8, 14), 2, [5, 0]), ((9, 15), 2, [0, 3]), ((10, 16), 2, [0, 4]), ((11, 17), 4, [0, 1, 2, 1]),
  ((12, 18), 4, [4, 0, 4, 4]), ((13, 19), 6, [0, 1, 2, 2, 1, 2]),
  ((14, 20), 6, [4, 0, 1, 2, 2, 1]), ((15, 21), 8, [0, 1, 0, 4, 4, 0, 1, 2])
]

private lemma tableNeg66_ok : checkDepthTable (-6, -6) 6 tableNeg66 = true := by decide
private lemma tableP28_ok : checkDepthTable (2, 8) 4 tableP28 = true := by decide
private lemma tableP2115_ok : checkDepthTable (21, 15) 4 tableP2115 = true := by decide

private lemma certNeg66_rows_ok :
    allTR (checkCertRow (-6, -6) 6 tableNeg66) certNeg66 = true := by
  decide

private lemma certNeg66_map_ok : certNeg66.map Prod.fst = sphereSixList := by decide

private lemma certP28_rows_ok :
    allTR (checkCertRow (2, 8) 4 tableP28) certP28 = true := by
  decide

private lemma certP28_map_ok : certP28.map Prod.fst = sphereSixList := by decide

private lemma certP2115_rows_ok :
    allTR (checkCertRow (21, 15) 4 tableP2115) certP2115 = true := by
  decide

private lemma certP2115_map_ok : certP2115.map Prod.fst = sphereSixList := by decide

private lemma certNeg66_counts :
    (certNeg66.filter fun r ↦ decide (r.2.1 = 2)).length = 7 ∧
    (certNeg66.filter fun r ↦ decide (r.2.1 = 4)).length = 13 ∧
    (certNeg66.filter fun r ↦ decide (r.2.1 = 6)).length = 32 ∧
    (certNeg66.filter fun r ↦ decide (r.2.1 = 8)).length = 29 ∧
    (certNeg66.filter fun r ↦ decide (r.2.1 = 10)).length = 4 := by
  decide

private lemma certP28_counts :
    (certP28.filter fun r ↦ decide (r.2.1 = 2)).length = 9 ∧
    (certP28.filter fun r ↦ decide (r.2.1 = 4)).length = 32 ∧
    (certP28.filter fun r ↦ decide (r.2.1 = 6)).length = 41 ∧
    (certP28.filter fun r ↦ decide (r.2.1 = 8)).length = 3 ∧
    (certP28.filter fun r ↦ decide (r.2.1 = 10)).length = 0 := by
  decide

private lemma certP2115_counts :
    (certP2115.filter fun r ↦ decide (r.2.1 = 2)).length = 6 ∧
    (certP2115.filter fun r ↦ decide (r.2.1 = 4)).length = 23 ∧
    (certP2115.filter fun r ↦ decide (r.2.1 = 6)).length = 37 ∧
    (certP2115.filter fun r ↦ decide (r.2.1 = 8)).length = 19 ∧
    (certP2115.filter fun r ↦ decide (r.2.1 = 10)).length = 0 := by
  decide

/-- Section 2.2.2, Table 1: exact frequency counts of points
$Q \in \partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ at parabolic-taxicab distances $2, 4, 6, 8, 10$ from
$P = (-6, -6)$, $P = (2, 8)$, and $P = (21, 15)$. (Note: in Table 1 of `arXiv:2408.01864`, the
rows for $P = (2, 8)$ and $P = (21, 15)$ were swapped.) -/
theorem tableChords_r6 :
    ((-6, -6) ∈ parabolicSphere (0, 0) 6 ∧
      (2, 8) ∈ parabolicSphere (0, 0) 6 ∧
      (21, 15) ∈ parabolicSphere (0, 0) 6) ∧
    (chordCountSix (-6, -6) 2 = 7 ∧
      chordCountSix (-6, -6) 4 = 13 ∧
      chordCountSix (-6, -6) 6 = 32 ∧
      chordCountSix (-6, -6) 8 = 29 ∧
      chordCountSix (-6, -6) 10 = 4) ∧
    (chordCountSix (2, 8) 2 = 9 ∧
      chordCountSix (2, 8) 4 = 32 ∧
      chordCountSix (2, 8) 6 = 41 ∧
      chordCountSix (2, 8) 8 = 3 ∧
      chordCountSix (2, 8) 10 = 0) ∧
    (chordCountSix (21, 15) 2 = 6 ∧
      chordCountSix (21, 15) 4 = 23 ∧
      chordCountSix (21, 15) 6 = 37 ∧
      chordCountSix (21, 15) 8 = 19 ∧
      chordCountSix (21, 15) 10 = 0) := by
  have hp1 : (-6, -6) ∈ parabolicSphere (0, 0) 6 := by
    rw [← mem_sphereSixList_iff]; decide
  have hp2 : (2, 8) ∈ parabolicSphere (0, 0) 6 := by
    rw [← mem_sphereSixList_iff]; decide
  have hp3 : (21, 15) ∈ parabolicSphere (0, 0) 6 := by
    rw [← mem_sphereSixList_iff]; decide
  refine ⟨⟨hp1, hp2, hp3⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [chordCountSix_eq_count_cert (-6, -6) (by decide) 6 (by omega) tableNeg66 tableNeg66_ok
        certNeg66 certNeg66_rows_ok certNeg66_map_ok]
    · exact certNeg66_counts.1
    · exact certNeg66_counts.2.1
    · exact certNeg66_counts.2.2.1
    · exact certNeg66_counts.2.2.2.1
    · exact certNeg66_counts.2.2.2.2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [chordCountSix_eq_count_cert (2, 8) (by decide) 4 le_rfl tableP28 tableP28_ok
        certP28 certP28_rows_ok certP28_map_ok]
    · exact certP28_counts.1
    · exact certP28_counts.2.1
    · exact certP28_counts.2.2.1
    · exact certP28_counts.2.2.2.1
    · exact certP28_counts.2.2.2.2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [chordCountSix_eq_count_cert (21, 15) (by decide) 4 le_rfl tableP2115 tableP2115_ok
        certP2115 certP2115_rows_ok certP2115_map_ok]
    · exact certP2115_counts.1
    · exact certP2115_counts.2.1
    · exact certP2115_counts.2.2.1
    · exact certP2115_counts.2.2.2.1
    · exact certP2115_counts.2.2.2.2

/-- Counterexample to the swapped Table 1 rows in `arXiv:2408.01864`, Section 2.2.2:
for $P = (2, 8)$ and $P = (21, 15)$, the numbers of points at parabolic-taxicab distance $2$ on
$\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ are $9$ and $6$ respectively, not $6$ and $9$. -/
theorem tableChords_r6_row_swap_counterexample :
    chordCountSix (2, 8) 2 ≠ 6 ∧ chordCountSix (21, 15) 2 ≠ 9 := by
  obtain ⟨_, _, h2, h3⟩ := tableChords_r6
  omega

end TableChordsExampleSix

end Papers.arxiv_2408_01864
