module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.TableauxHook

import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Marked Mesh Patterns and the Unconditional RSK `(3, 2)`-Avoidance Theorem

Formalization in Lean under standard Lean axioms of the `(3, 2)`-avoidance results and marked
mesh patterns in Section 2.3 ("Forbidden shapes in Young tableaux") of Ulfarsson's BiSC paper
(`arXiv:2411.17778v1`), including the unconditional proof of Conjecture `\label{conj:tableaux32}`
for all finite permutations:

- Encodes `tableaux32MMP1`–`tableaux32MMP4` (`tableaux32MMPSet`).
- Proves for all `π : FinPerm` that `tableaux32MMP1` expands into the nine length-`5` classical
  patterns `tableaux32MMP1Classical9` (`containsMarkedMesh_tableaux32MMP1_iff`).
- Verifies `(biscOnSet {π | AvoidsDiagramShape π youngShape32} 6 5).card = 25`.
- Proves Conjecture `\label{conj:tableaux32}` unconditionally for all `π : FinPerm`
  (`avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh`,
  `setOf_avoidsDiagramShape_youngShape32_eq`).

## Main declarations

- `tableaux32MMP1`, `tableaux32MMP2`, `tableaux32MMP3`, `tableaux32MMP4`, `tableaux32MMPSet`,
  `tableaux32MMP1Classical9`, `card_tableaux32MMP1Classical9`,
  `containsMarkedMesh_tableaux32MMP1_iff`, `avoidsMarkedMesh_tableaux32MMP1_iff`.
- `avoidsDiagramShape_youngShape32_iff_avoidsClassical_or_isHookShapedRSK`, `avoidsShape32Bool`,
  `avoidsShape32Bool_eq_true_iff`, `card_biscOnSet_youngShape32_six_five`,
  `avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh`,
  `setOf_avoidsDiagramShape_youngShape32_eq`.

## Source correspondence

- `bisc_subm.tex` Section 2.3, lines 562–576:
  `card_biscOnSet_youngShape32_six_five`, `tableaux32MMPSet`,
  `containsMarkedMesh_tableaux32MMP1_iff`, `avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

open scoped List

/-! ### 3. Marked Mesh Patterns and the RSK `(3, 2)`-Avoidance Theorem -/

/-- First marked mesh pattern for `(3, 2)`-avoidance (`2143` with `9`-box marked region). -/
def tableaux32MMP1 : MarkedMeshPattern := mkMarkedMesh hookPerm2143 []
  [([(0, 0), (4, 4), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)], 1)]
/-- Second marked mesh pattern for `(3, 2)`-avoidance (`3412` with `8`-box marked region). -/
def tableaux32MMP2 : MarkedMeshPattern := mkMarkedMesh hookPerm3412 []
  [([(0, 0), (0, 1), (1, 0), (1, 3), (3, 1), (3, 4), (4, 3), (4, 4)], 1)]
/-- Third marked mesh pattern for `(3, 2)`-avoidance (`3142`, shaded `(2, 2)`, `4`-box mark). -/
def tableaux32MMP3 : MarkedMeshPattern :=
  mkMarkedMesh hookPerm3142 [(2, 2)] [([(0, 0), (1, 0), (3, 4), (4, 4)], 1)]
/-- Fourth marked mesh pattern for `(3, 2)`-avoidance (`2413`, shaded `(2, 2)`, `4`-box mark). -/
def tableaux32MMP4 : MarkedMeshPattern :=
  mkMarkedMesh hookPerm2413 [(2, 2)] [([(0, 0), (0, 1), (4, 3), (4, 4)], 1)]
/-- The four marked mesh patterns characterizing RSK `(3, 2)`-avoiding permutations. -/
def tableaux32MMPSet : List MarkedMeshPattern :=
  [tableaux32MMP1, tableaux32MMP2, tableaux32MMP3, tableaux32MMP4]

private abbrev mmp1Coords : List (ℕ × ℕ) :=
  [(0, 0), (4, 4), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]
private abbrev mmp2Coords : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 0), (1, 3), (3, 1), (3, 4), (4, 3), (4, 4)]
private abbrev mmp3Coords : List (ℕ × ℕ) := [(0, 0), (1, 0), (3, 4), (4, 4)]
private abbrev mmp4Coords : List (ℕ × ℕ) := [(0, 0), (0, 1), (4, 3), (4, 4)]

private def subwordEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n :=
  ⟨⟨fun s ↦ (S.orderIsoOfFin rfl s).1,
    fun _ _ h ↦ (S.orderIsoOfFin rfl).injective (Subtype.ext h)⟩,
   (S.orderIsoOfFin rfl).le_iff_le⟩

private def liftSubwordEmb {k n : ℕ} (S : Finset (Fin n)) (e : Fin k ↪o Fin n)
    (he : ∀ r : Fin k, e r ∈ S) : Fin k ↪o Fin S.card :=
  OrderEmbedding.ofStrictMono (fun r ↦ (S.orderIsoOfFin rfl).symm ⟨e r, he r⟩) fun _ _ hr ↦
    (S.orderIsoOfFin rfl).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hr)

@[simp] private lemma liftSubwordEmb_trans_subwordEmb {k n : ℕ} (S : Finset (Fin n))
    (e : Fin k ↪o Fin n) (he : ∀ r : Fin k, e r ∈ S) :
    (liftSubwordEmb S e he).trans (subwordEmb S) = e :=
  DFunLike.ext _ _ fun r ↦ by
    change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨e r, he r⟩)).1 = e r
    rw [OrderIso.apply_symm_apply]

private lemma containsMarkedMesh_of_witness {π : FinPerm} (mmp : MarkedMeshPattern)
    (e : Fin mmp.patt.len ↪o Fin π.len) (hocc : IsMeshOccurrence π ⟨mmp.patt, mmp.shading⟩ e)
    {reg : Finset (Fin (mmp.patt.len + 1) × Fin (mmp.patt.len + 1))} (hm : mmp.marks = [(reg, 1)])
    (i : Fin π.len) (hne : ∀ r, e r ≠ i) (hreg : gridBox π e i ∈ reg) :
    ContainsMarkedMesh π mmp := by
  rw [containsMarkedMesh_def]
  refine ⟨e, (isMarkedMeshOccurrence_def _ _ _).mpr ⟨hocc, ?_⟩⟩
  rw [hm]; simp only [List.mem_singleton, forall_eq]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hreg⟩⟩

private lemma containsMarkedMesh_of_containsClassical {π q : FinPerm} {mmp : MarkedMeshPattern}
    (hsh : mmp.shading = ∅) (hq : ContainsMarkedMesh q mmp) (hπq : ContainsClassical π q) :
    ContainsMarkedMesh π mmp := by
  rcases (containsMarkedMesh_def _ _).mp hq with ⟨d, hd⟩
  rcases (isMarkedMeshOccurrence_def _ _ _).mp hd with ⟨hd_occ, hd_marks⟩
  rcases (isMeshOccurrence_def _ _ _).mp hd_occ with ⟨hd_sub, _⟩
  rcases (containsClassical_def _ _).mp hπq with ⟨f, hf_sub⟩
  rw [containsMarkedMesh_def]
  refine ⟨d.trans f, (isMarkedMeshOccurrence_def _ _ _).mpr
    ⟨(isMeshOccurrence_def _ _ _).mpr ⟨subpermAt_trans_of_eq d f hf_sub hd_sub,
      fun _ _ hm ↦ by simp [hsh] at hm⟩, fun mr hmr ↦ (hd_marks mr hmr).trans ?_⟩⟩
  rw [← Finset.card_map f.toEmbedding]
  refine Finset.card_le_card fun _ hi ↦ ?_
  rcases Finset.mem_map.mp hi with ⟨s, hs, rfl⟩
  rcases (Finset.mem_filter.mp hs).2 with ⟨hs_ne, hs_reg⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r h ↦ hs_ne r (f.injective h), ?_⟩
  change gridBox π (d.trans f) (f s) ∈ mr.1
  rwa [gridBox_trans_apply d f hf_sub s]

private lemma containsMarkedMesh_singleMark_iff_exists_len_succ (π : FinPerm)
    (mmp : MarkedMeshPattern) (hsh : mmp.shading = ∅)
    (reg : Finset (Fin (mmp.patt.len + 1) × Fin (mmp.patt.len + 1)))
    (hm : mmp.marks = [(reg, 1)]) :
    ContainsMarkedMesh π mmp ↔
      ∃ q ∈ (permsOfLen (mmp.patt.len + 1)).filter (fun q ↦ ContainsMarkedMesh q mmp),
        ContainsClassical π q := by
  refine ⟨fun hc ↦ ?_, fun ⟨q, hq, hπq⟩ ↦
    containsMarkedMesh_of_containsClassical hsh (Finset.mem_filter.mp hq).2 hπq⟩
  rcases (containsMarkedMesh_def _ _).mp hc with ⟨e, he⟩
  rcases (isMarkedMeshOccurrence_def _ _ _).mp he with ⟨he_occ, hmarks⟩
  rcases (isMeshOccurrence_def _ _ _).mp he_occ with ⟨hsub, _⟩
  obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp
    (Nat.lt_of_lt_of_le Nat.one_pos (hmarks (reg, 1) (by simp [hm])))
  rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hi_ne, hi_reg⟩
  let S : Finset (Fin π.len) := insert i (Finset.univ.image e)
  have hScard : S.card = mmp.patt.len + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hi_ne]),
      Finset.card_image_of_injective _ e.injective, Finset.card_fin, add_comm]
  let f := subwordEmb S; let q := π.subpermAt f
  let e_q : Fin mmp.patt.len ↪o Fin q.len := liftSubwordEmb S e fun r ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have htr : e_q.trans f = e := liftSubwordEmb_trans_subwordEmb S e _
  have htr_ap : ∀ r, f (e_q r) = e r := fun r ↦ congrArg (· r) htr
  let a : Fin q.len := (S.orderIsoOfFin rfl).symm ⟨i, Finset.mem_insert_self _ _⟩
  have hfa : f a = i := by
    change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, _⟩)).1 = i
    rw [OrderIso.apply_symm_apply]
  have hq_mmp : ContainsMarkedMesh q mmp := by
    refine containsMarkedMesh_of_witness mmp e_q ((isMeshOccurrence_def _ _ _).mpr
      ⟨(subpermAt_trans π e_q f).trans (by rw [htr, hsub]), fun _ _ h ↦ by simp [hsh] at h⟩) hm a
      (fun r hEq ↦ hi_ne r ((htr_ap r).symm.trans (by rw [hEq, hfa]))) ?_
    have hgb : gridBox q e_q a = gridBox π e i :=
      (gridBox_trans_apply e_q f rfl a).symm.trans (congr_arg₂ (gridBox π) htr hfa)
    rwa [hgb]
  exact ⟨q, Finset.mem_filter.mpr ⟨mem_permsOfLen.mpr hScard, hq_mmp⟩,
    (containsClassical_def _ _).mpr ⟨f, rfl⟩⟩

private def nthNat (w : List ℕ) (n : ℕ) : ℕ :=
  (@List.rec ℕ (fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
    (fun x _ ih k ↦ @Nat.casesOn (fun _ ↦ ℕ) k x (fun k' ↦ ih k')) w) n

private lemma nthNat_map_finRange : ∀ {n : ℕ} (fn : Fin n → ℕ) (i : Fin n),
    nthNat ((List.finRange n).map fn) i.val = fn i
  | _ + 1, fn, i => by
    rw [List.finRange_succ, List.map_cons, List.map_map]
    exact Fin.cases rfl (fun j ↦ nthNat_map_finRange (fn ∘ Fin.succ) j) i

private def permVals (q : FinPerm) : List ℕ := (List.finRange q.len).map fun i ↦ (q.perm i).val

@[simp] private lemma nthNat_permVals (q : FinPerm) (i : Fin q.len) :
    nthNat (permVals q) i.val = (q.perm i).val :=
  nthNat_map_finRange _ i

private def listAny {α : Type*} (l : List α) (p : α → Bool) : Bool :=
  @List.rec α (fun _ ↦ Bool) false (fun a _ ih ↦ p a || ih) l

private lemma listAny_eq_true_iff {α : Type*} {l : List α} {p : α → Bool} :
    listAny l p = true ↔ ∃ a ∈ l, p a = true := by
  induction l with
  | nil => simp [listAny]
  | cons a l ih => change (p a || listAny l p) = true ↔ _; simp [ih]

private def listAll {α : Type*} (l : List α) (p : α → Bool) : Bool :=
  @List.rec α (fun _ ↦ Bool) true (fun a _ ih ↦ p a && ih) l

private lemma listAll_eq_true_iff {α : Type*} {l : List α} {p : α → Bool} :
    listAll l p = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp [listAll]
  | cons a l ih => change (p a && listAll l p) = true ↔ _; simp [ih]

private def listFilter {α : Type*} (p : α → Bool) (l : List α) : List α :=
  @List.rec α (fun _ ↦ List α) [] (fun a _ ih ↦ if p a then a :: ih else ih) l

private lemma mem_listFilter {α : Type*} {p : α → Bool} {a : α} {l : List α} :
    a ∈ listFilter p l ↔ a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [listFilter]
  | cons x xs ih =>
    change a ∈ (if p x then x :: listFilter p xs else listFilter p xs) ↔ _
    by_cases h : p x = true
    · simp only [h, ↓reduceIte, List.mem_cons, ih]; constructor
      · rintro (rfl | ⟨hx, hp⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hx, hp⟩
      · rintro ⟨rfl | hx, hp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hp⟩
    · have hf : p x = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun ⟨hx, hp⟩ ↦ ⟨Or.inr hx, hp⟩, fun ⟨hmem, hp⟩ ↦
        ⟨hmem.resolve_left fun hEq ↦ h (hEq ▸ hp), hp⟩⟩

private def walkAny (P : ℕ → ℕ → Bool) (k : ℕ) (w : List ℕ) : Bool :=
  (@List.rec ℕ (fun _ ↦ ℕ → Bool) (fun _ ↦ false)
    (fun x _ ih s ↦ P s x || ih (s + 1)) w) k

private lemma walkAny_eq_true_iff (P : ℕ → ℕ → Bool) (w : List ℕ) :
    ∀ k : ℕ, walkAny P k w = true ↔ ∃ (j : ℕ) (hj : j < w.length), P (k + j) w[j] = true := by
  induction w with
  | nil => intro k; simp [walkAny]
  | cons x xs ih =>
    intro k; change (P k x || walkAny P (k + 1) xs) = true ↔ _
    rw [Bool.or_eq_true, ih (k + 1)]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨j, hj, hP⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by
          rw [Nat.add_right_comm k 1 j, Nat.add_assoc] at hP; exact hP⟩
    · rintro ⟨_ | j, hj, hP⟩
      · exact Or.inl hP
      · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, by
          rw [← Nat.add_assoc, ← Nat.add_right_comm k 1 j] at hP; exact hP⟩

private lemma walkAny_permVals_iff (P : ℕ → ℕ → Bool) (q : FinPerm) :
    walkAny P 0 (permVals q) = true ↔ ∃ s : Fin q.len, P s.val (q.perm s).val = true := by
  rw [walkAny_eq_true_iff]
  have hlen : (permVals q).length = q.len := by simp [permVals]
  exact ⟨fun ⟨j, hj, hP⟩ ↦ ⟨⟨j, hj.trans_eq hlen⟩, by simpa [permVals] using hP⟩,
    fun ⟨s, hP⟩ ↦ ⟨s.val, s.isLt.trans_eq hlen.symm, by simpa [permVals] using hP⟩⟩

private def hasMarkWalk (i0 i1 i2 i3 v0 v1 v2 v3 : ℕ) (coords : List (ℕ × ℕ))
    (w : List ℕ) : Bool :=
  walkAny (fun s ws ↦
    (i0 != s && i1 != s && i2 != s && i3 != s) &&
      let a := (if Nat.blt i0 s then 1 else 0) + (if Nat.blt i1 s then 1 else 0) +
        (if Nat.blt i2 s then 1 else 0) + (if Nat.blt i3 s then 1 else 0)
      let b := (if Nat.blt v0 ws then 1 else 0) + (if Nat.blt v1 ws then 1 else 0) +
        (if Nat.blt v2 ws then 1 else 0) + (if Nat.blt v3 ws then 1 else 0)
      listAny coords fun cd ↦ a == cd.1 && b == cd.2) 0 w

private lemma hasMarkWalk_permVals_iff {q : FinPerm} {d : Fin 4 ↪o Fin q.len}
    {coords : List (ℕ × ℕ)} :
    hasMarkWalk (d 0).val (d 1).val (d 2).val (d 3).val (q.perm (d 0)).val
        (q.perm (d 1)).val (q.perm (d 2)).val (q.perm (d 3)).val coords (permVals q) = true ↔
      ∃ s : Fin q.len, (∀ r : Fin 4, d r ≠ s) ∧ gridBox q d s ∈ mkBoxFinset 4 coords := by
  have h01 := d.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 := d.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 := d.strictMono (by decide : (2 : Fin 4) < 3)
  have hqe : ∀ r : Fin 4, quadEmb h01 h12 h23 r = d r := fun r ↦ by fin_cases r <;> rfl
  rw [hasMarkWalk, walkAny_permVals_iff]
  simp only [Bool.and_eq_true, bne_iff_ne, listAny_eq_true_iff, beq_iff_eq, Nat.blt_eq,
    ← Fin.lt_def]
  refine exists_congr fun s ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, ⟨c, c'⟩, hmem, h1, h2⟩
    refine ⟨fun r hr ↦ ?_, mem_mkBoxFinset.mpr ?_⟩
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hn0 (congrArg Fin.val hr)
      · exact hn1 (congrArg Fin.val hr)
      · exact hn2 (congrArg Fin.val hr)
      · exact hn3 (congrArg Fin.val hr)
    · rw [eq_quadEmb_of_len_four d, fst_gridBox_quadEmb h01 h12 h23,
        snd_gridBox_quadEmb h01 h12 h23]
      simpa [hqe, h1, h2] using hmem
  · rintro ⟨hne, hreg⟩
    refine ⟨⟨⟨⟨Fin.val_ne_of_ne (hne 0), Fin.val_ne_of_ne (hne 1)⟩,
        Fin.val_ne_of_ne (hne 2)⟩, Fin.val_ne_of_ne (hne 3)⟩,
      (_, _), mem_mkBoxFinset.mp hreg, ?_, ?_⟩ <;>
      · rw [eq_quadEmb_of_len_four d, fst_gridBox_quadEmb h01 h12 h23,
          snd_gridBox_quadEmb h01 h12 h23]
        simp [hqe]

private def containsUnshaded4MarkBool (q p : FinPerm) (hp : p.len = 4)
    (coords : List (ℕ × ℕ)) : Bool :=
  (orderEmbeddingsList 4 q.len).any fun d ↦
    let w := permVals q
    let i0 := (d 0).val; let i1 := (d 1).val; let i2 := (d 2).val; let i3 := (d 3).val
    matchesPatternBool q p ((Fin.castOrderIso hp).toOrderEmbedding.trans d) &&
      hasMarkWalk i0 i1 i2 i3 (nthNat w i0) (nthNat w i1) (nthNat w i2) (nthNat w i3) coords w

private lemma castOrderIso_rfl_trans {m : ℕ} (d : Fin 4 ↪o Fin m) :
    (Fin.castOrderIso (rfl : 4 = 4)).toOrderEmbedding.trans d = d :=
  DFunLike.ext _ _ fun _ ↦ rfl

private lemma matchesPatternBool_cast4_iff {q p : FinPerm} (hp : p.len = 4)
    (d : Fin 4 ↪o Fin q.len) :
    matchesPatternBool q p ((Fin.castOrderIso hp).toOrderEmbedding.trans d) = true ↔
      q.subpermAt d = p := by
  cases p with | mk m τ =>
    dsimp only at hp; subst hp
    rw [castOrderIso_rfl_trans, matchesPatternBool_eq_true_iff]

private lemma containsUnshaded4MarkBool_eq_true_iff {q p : FinPerm} (hp : p.len = 4)
    {coords : List (ℕ × ℕ)} :
    containsUnshaded4MarkBool q p hp coords = true ↔
      ContainsMarkedMesh q (mkMarkedMesh p [] [(coords, 1)]) := by
  cases p with | mk m σ =>
    dsimp only at hp; subst hp
    simp only [containsUnshaded4MarkBool, castOrderIso_rfl_trans, List.any_eq_true,
      Bool.and_eq_true, mem_orderEmbeddingsList, matchesPatternBool_eq_true_iff, nthNat_permVals,
      hasMarkWalk_permVals_iff, true_and]
    constructor
    · rintro ⟨d, hsub, s, hne, hs_reg⟩
      refine containsMarkedMesh_of_witness (mkMarkedMesh ⟨4, σ⟩ [] [(coords, 1)]) d
        ((isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun i _ hm ↦ ?_⟩) rfl s hne hs_reg
      have hm' : gridBox q d i ∈ mkBoxFinset 4 [] := hm; simp at hm'
    · intro hc
      rcases (containsMarkedMesh_def _ _).mp hc with ⟨d, hd⟩
      rcases (isMarkedMeshOccurrence_def _ _ _).mp hd with ⟨hd_occ, hd_marks⟩
      obtain ⟨s, hs⟩ := Finset.card_pos.mp
        (Nat.lt_of_lt_of_le Nat.one_pos (hd_marks _ (List.mem_singleton.mpr rfl)))
      rcases (Finset.mem_filter.mp hs).2 with ⟨hne, hreg⟩
      exact ⟨d, ((isMeshOccurrence_def _ _ _).mp hd_occ).1, s, hne, hreg⟩

private def fivePermsClassical9 : List FinPerm :=
  [ofOneLine [1, 3, 2, 5, 4] (by decide) (by decide),
   ofOneLine [2, 1, 4, 3, 5] (by decide) (by decide),
   ofOneLine [2, 3, 1, 5, 4] (by decide) (by decide),
   ofOneLine [2, 4, 1, 5, 3] (by decide) (by decide),
   ofOneLine [3, 1, 2, 5, 4] (by decide) (by decide),
   ofOneLine [2, 1, 3, 5, 4] (by decide) (by decide),
   ofOneLine [2, 1, 4, 5, 3] (by decide) (by decide),
   ofOneLine [3, 1, 5, 2, 4] (by decide) (by decide),
   ofOneLine [2, 1, 5, 3, 4] (by decide) (by decide)]

/-- The `9` classical length-`5` patterns corresponding to `tableaux32MMP1`. -/
def tableaux32MMP1Classical9 : Finset FinPerm :=
  ([ofOneLine [1, 3, 2, 5, 4] (by decide) (by decide),
    ofOneLine [2, 1, 4, 3, 5] (by decide) (by decide),
    ofOneLine [2, 3, 1, 5, 4] (by decide) (by decide),
    ofOneLine [2, 4, 1, 5, 3] (by decide) (by decide),
    ofOneLine [3, 1, 2, 5, 4] (by decide) (by decide),
    ofOneLine [2, 1, 3, 5, 4] (by decide) (by decide),
    ofOneLine [2, 1, 4, 5, 3] (by decide) (by decide),
    ofOneLine [3, 1, 5, 2, 4] (by decide) (by decide),
    ofOneLine [2, 1, 5, 3, 4] (by decide) (by decide)] : List FinPerm).toFinset

@[simp] theorem card_tableaux32MMP1Classical9 : tableaux32MMP1Classical9.card = 9 := by decide

private def insertEverywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private lemma exists_mem_insertEverywhere {x : ℕ} :
    ∀ {l : List ℕ}, x ∈ l → ∃ l', l ∈ insertEverywhere x l' ∧ l.Perm (x :: l')
  | [], hx => absurd hx (List.not_mem_nil)
  | a :: as, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine ⟨as, ?_, List.Perm.refl _⟩
      cases as <;> simp [insertEverywhere]
    · obtain ⟨l', hl', hp⟩ := exists_mem_insertEverywhere hmem
      exact ⟨a :: l', List.mem_cons.mpr (Or.inr (List.mem_map_of_mem hl')),
        (hp.cons a).trans (List.Perm.swap x a l')⟩

private def allValPerms : ℕ → (List ℕ → Bool) → Bool
  | 0, check => check []
  | n + 1, check => allValPerms n fun l ↦ listAll (insertEverywhere n l) check

private lemma allValPerms_of_perm_range :
    ∀ {n : ℕ} {check : List ℕ → Bool}, allValPerms n check = true →
      ∀ {l : List ℕ}, l.Perm (List.range n) → check l = true
  | 0, _, h, l, hp => by rw [List.perm_nil.mp (hp.trans (by simp))]; exact h
  | n + 1, check, h, l, hp => by
    have hn : n ∈ l := hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
    obtain ⟨l', hl', hpl⟩ := exists_mem_insertEverywhere hn
    have hrange : (List.range (n + 1)).Perm (n :: List.range n) := by
      rw [List.range_succ]; exact List.perm_append_singleton n (List.range n)
    have hinv : l'.Perm (List.range n) :=
      List.Perm.cons_inv ((hpl.symm.trans hp).trans hrange)
    have ih := allValPerms_of_perm_range (n := n)
      (check := fun m ↦ listAll (insertEverywhere n m) check) h hinv
    exact listAll_eq_true_iff.mp ih l hl'

private lemma permVals_perm_range (q : FinPerm) : (permVals q).Perm (List.range q.len) := by
  have hnd : (permVals q).Nodup :=
    (List.nodup_finRange q.len).map (Fin.val_injective.comp q.perm.injective)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x ↦ ?_
  simp only [permVals, List.mem_map, List.mem_finRange, true_and, List.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (q.perm i).isLt, fun hx ↦ ⟨q.perm.symm ⟨x, hx⟩, by simp⟩⟩

private def incTuplesList : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, n + 1 =>
    (incTuplesList k n).map (0 :: ·.map (· + 1)) ++ (incTuplesList (k + 1) n).map (·.map (· + 1))

private lemma mmp1_all_five_bool :
    let t4 := incTuplesList 4 5
    allValPerms 5 (fun w ↦
      (t4.any fun t ↦ match t with
        | [i0, i1, i2, i3] =>
          let v0 := nthNat w i0; let v1 := nthNat w i1
          let v2 := nthNat w i2; let v3 := nthNat w i3
          Nat.blt v1 v0 && Nat.blt v0 v3 && Nat.blt v3 v2 &&
            hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 mmp1Coords w
        | _ => false) ==
      fivePermsClassical9.any (fun p ↦ w == permVals p)) = true := by decide

private lemma chain4_permVals_iff {q p : FinPerm} (hp : p.len = 4) {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : p.perm (r₀.cast hp.symm) < p.perm (r₁.cast hp.symm))
    (hp₁₂ : p.perm (r₁.cast hp.symm) < p.perm (r₂.cast hp.symm))
    (hp₂₃ : p.perm (r₂.cast hp.symm) < p.perm (r₃.cast hp.symm))
    (d : Fin 4 ↪o Fin q.len) :
    (Nat.blt (nthNat (permVals q) (d r₀).val) (nthNat (permVals q) (d r₁).val) &&
      Nat.blt (nthNat (permVals q) (d r₁).val) (nthNat (permVals q) (d r₂).val) &&
      Nat.blt (nthNat (permVals q) (d r₂).val) (nthNat (permVals q) (d r₃).val)) = true ↔
      q.subpermAt d = p := by
  cases p with | mk m σ =>
    dsimp at hp hp₀₁ hp₁₂ hp₂₃ ⊢; subst hp; dsimp at hp₀₁ hp₁₂ hp₂₃ ⊢
    simp only [Bool.and_eq_true, Nat.blt_eq, nthNat_permVals, ← Fin.lt_def]
    refine ⟨fun ⟨⟨hv₁, hv₂⟩, hv₃⟩ ↦ ?_, fun hsub ↦ ?_⟩
    · have hqe : ∀ r : Fin 4, quadFun (d 0) (d 1) (d 2) (d 3) r = d r := fun r ↦ by
        fin_cases r <;> rfl
      rw [eq_quadEmb_of_len_four d]
      exact subpermAt_quadEmb_eq hp₀₁ hp₁₂ hp₂₃ _ _ _
        (by simpa [hqe] using hv₁) (by simpa [hqe] using hv₂) (by simpa [hqe] using hv₃)
    · have iso := isOrderIsomorphic_of_subpermAt_eq (p := ⟨4, σ⟩) d hsub
      exact ⟨⟨(iso r₀ r₁).mpr hp₀₁, (iso r₁ r₂).mpr hp₁₂⟩, (iso r₂ r₃).mpr hp₂₃⟩

private lemma list_map_finRange3 {α : Type*} (f : Fin 3 → α) :
    (List.finRange 3).map f = [f 0, f 1, f 2] := rfl

private lemma list_map_finRange4 {α : Type*} (f : Fin 4 → α) :
    (List.finRange 4).map f = [f 0, f 1, f 2, f 3] := rfl

private lemma list_map_finRange6 {α : Type*} (f : Fin 6 → α) :
    (List.finRange 6).map f = [f 0, f 1, f 2, f 3, f 4, f 5] := rfl

private lemma tuple_of_mem_incTuplesList :
    ∀ {k n : ℕ} {t : List ℕ}, t ∈ incTuplesList k n →
      ∃ e : Fin k ↪o Fin n, t = (List.finRange k).map fun r ↦ (e r).val
  | 0, _, t, ht => by
    simp only [incTuplesList, List.mem_singleton] at ht; subst ht
    exact ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun {a} ↦ Fin.elim0 a⟩, rfl⟩
  | _ + 1, 0, _, ht => by simp [incTuplesList] at ht
  | k + 1, n + 1, t, ht => by
    simp only [incTuplesList, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · rcases tuple_of_mem_incTuplesList ht' with ⟨e, rfl⟩
      refine ⟨consZeroOrderEmb e, ?_⟩
      rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
      exact congrArg₂ List.cons rfl (List.map_congr_left fun _ _ ↦ rfl)
    · rcases tuple_of_mem_incTuplesList ht' with ⟨e, rfl⟩
      refine ⟨liftSuccOrderEmb e, ?_⟩
      rw [List.map_map]
      exact List.map_congr_left fun _ _ ↦ rfl

private lemma mem_incTuplesList_of_emb :
    ∀ {k n : ℕ} (e : Fin k ↪o Fin n),
      ((List.finRange k).map fun r ↦ (e r).val) ∈ incTuplesList k n
  | 0, _, e => by simp [incTuplesList]
  | _ + 1, 0, e => Fin.elim0 (e 0)
  | k + 1, n + 1, e => by
    simp only [incTuplesList, List.mem_append, List.mem_map]
    by_cases h0 : e 0 = 0
    · left
      have hpos : ∀ r : Fin k, 0 < e r.succ := fun r ↦ h0 ▸ e.strictMono (Fin.succ_pos r)
      let e' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun r ↦ (e r.succ).pred (ne_of_gt (hpos r))) fun _ _ hr ↦ by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
          exact e.strictMono (Fin.succ_lt_succ_iff.mpr hr)
      refine ⟨_, mem_incTuplesList_of_emb e', ?_⟩
      rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
      congr 1
      · simp [h0]
      · refine List.map_congr_left fun r _ ↦ ?_
        have hr : 0 < (e r.succ).val := hpos r
        change ((e r.succ).pred (ne_of_gt (hpos r))).val + 1 = (e r.succ).val
        rw [Fin.val_pred]; omega
    · right
      have hne : ∀ i : Fin (k + 1), e i ≠ 0 := fun i ↦
        ne_of_gt ((Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)).trans_le (e.monotone (Fin.zero_le i)))
      let e' : Fin (k + 1) ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun i ↦ (e i).pred (hne i)) fun _ _ hi ↦ by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact e.strictMono hi
      refine ⟨_, mem_incTuplesList_of_emb e', ?_⟩
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      have hi : 0 < (e i).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (hne i))
      change ((e i).pred (hne i)).val + 1 = (e i).val
      rw [Fin.val_pred]; omega

private lemma permVals_inj {q p : FinPerm} (hl : q.len = p.len) (h : permVals q = permVals p) :
    q = p := by
  cases q with | mk n σ => cases p with | mk m τ =>
    dsimp only at hl h; subst hl; congr 1; ext i
    have hi := congrFun (congrArg nthNat h) i.val
    simpa [nthNat_permVals] using hi

private lemma filter_permsOfLen_five_tableaux32MMP1 :
    (permsOfLen 5).filter (fun q ↦ ContainsMarkedMesh q tableaux32MMP1) =
      tableaux32MMP1Classical9 := by
  have hc2143 := fun (q : FinPerm) (d : Fin 4 ↪o Fin q.len) ↦
    chain4_permVals_iff (p := hookPerm2143) rfl (r₀ := 1) (r₁ := 0) (r₂ := 3) (r₃ := 2)
      (by decide) (by decide) (by decide) d
  have hm5 : ∀ q : FinPerm, q.len = 5 →
      (ContainsMarkedMesh q tableaux32MMP1 ↔ q ∈ fivePermsClassical9) := fun q hq5 ↦ by
    have hval := allValPerms_of_perm_range mmp1_all_five_bool (hq5 ▸ permVals_perm_range q)
    simp only [beq_iff_eq] at hval
    have hL : ((incTuplesList 4 5).any fun t ↦ match t with
        | [i0, i1, i2, i3] =>
          let v0 := nthNat (permVals q) i0; let v1 := nthNat (permVals q) i1
          let v2 := nthNat (permVals q) i2; let v3 := nthNat (permVals q) i3
          Nat.blt v1 v0 && Nat.blt v0 v3 && Nat.blt v3 v2 &&
            hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 mmp1Coords (permVals q)
        | _ => false) = true ↔ ContainsMarkedMesh q tableaux32MMP1 := by
      cases q with | mk n σ =>
        dsimp only at hq5; subst hq5
        rw [show tableaux32MMP1 = mkMarkedMesh hookPerm2143 [] [(mmp1Coords, 1)] from rfl,
          ← containsUnshaded4MarkBool_eq_true_iff (p := hookPerm2143) rfl]
        dsimp only [containsUnshaded4MarkBool]
        rw [List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨t, ht, hm⟩
          rcases tuple_of_mem_incTuplesList ht with ⟨d, rfl⟩
          rw [list_map_finRange4] at hm
          rcases (Bool.and_eq_true _ _).mp hm with ⟨hm1, hm2⟩
          exact ⟨d, mem_orderEmbeddingsList d, (Bool.and_eq_true _ _).mpr
            ⟨(matchesPatternBool_cast4_iff (q := ofPerm σ) (p := hookPerm2143) rfl d).mpr
              ((hc2143 (ofPerm σ) d).mp hm1), hm2⟩⟩
        · rintro ⟨d, _, hm⟩
          rcases (Bool.and_eq_true _ _).mp hm with ⟨hmatch, hmk⟩
          refine ⟨_, mem_incTuplesList_of_emb d, ?_⟩
          rw [list_map_finRange4]
          exact (Bool.and_eq_true _ _).mpr
            ⟨(hc2143 (ofPerm σ) d).mpr
              ((matchesPatternBool_cast4_iff (q := ofPerm σ)
                (p := hookPerm2143) rfl d).mp hmatch), hmk⟩
    have hR : (fivePermsClassical9.any fun p ↦ permVals q == permVals p) = true ↔
        q ∈ fivePermsClassical9 := by
      simp only [List.any_eq_true, beq_iff_eq]
      refine ⟨fun ⟨p, hp, hEq⟩ ↦ ?_, fun hq ↦ ⟨q, hq, rfl⟩⟩
      have hp5 : p.len = 5 := by
        simp only [fivePermsClassical9, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (permVals_inj (hq5.trans hp5.symm) hEq) ▸ hp
    rw [← hL, ← hR, hval]
  ext q; simp only [Finset.mem_filter, mem_permsOfLen, tableaux32MMP1Classical9, List.mem_toFinset]
  change (q.len = 5 ∧ ContainsMarkedMesh q tableaux32MMP1) ↔ q ∈ fivePermsClassical9
  refine ⟨fun ⟨hl, hc⟩ ↦ (hm5 q hl).mp hc, fun hq ↦ ?_⟩
  have hlen : q.len = 5 := by
    simp only [fivePermsClassical9, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨hlen, (hm5 q hlen).mpr hq⟩

/-- For every permutation `π`, containing `tableaux32MMP1` is equivalent to containing at least one
of the `9` length-`5` classical patterns in `tableaux32MMP1Classical9`. -/
theorem containsMarkedMesh_tableaux32MMP1_iff (π : FinPerm) :
    ContainsMarkedMesh π tableaux32MMP1 ↔
      ∃ q ∈ tableaux32MMP1Classical9, ContainsClassical π q := by
  rw [containsMarkedMesh_singleMark_iff_exists_len_succ π tableaux32MMP1 (by decide)
    (mkBoxFinset hookPerm2143.len mmp1Coords) rfl]
  change (∃ q ∈ (permsOfLen 5).filter (fun q ↦ ContainsMarkedMesh q tableaux32MMP1), _) ↔ _
  rw [filter_permsOfLen_five_tableaux32MMP1]

/-- Avoiding `tableaux32MMP1` is equivalent to avoiding all `9` classical patterns in
`tableaux32MMP1Classical9`. -/
theorem avoidsMarkedMesh_tableaux32MMP1_iff (π : FinPerm) :
    AvoidsMarkedMesh π tableaux32MMP1 ↔
      ∀ q ∈ tableaux32MMP1Classical9, AvoidsClassical π q := by
  rw [avoidsMarkedMesh_iff, containsMarkedMesh_tableaux32MMP1_iff]; push Not; rfl

/-! #### RSK `(3, 2)` Decomposition and `BiSC` Count Verification -/

private lemma youngShape32_le_rskDiagram_iff (π : FinPerm) :
    youngShape32 ≤ rskDiagram π ↔ (0, 2) ∈ rskDiagram π ∧ (1, 1) ∈ rskDiagram π := by
  refine ⟨fun h ↦ ⟨h (by decide : (0, 2) ∈ youngShape32), h (by decide : (1, 1) ∈ youngShape32)⟩,
    fun ⟨h02, h11⟩ c hc ↦ ?_⟩
  have hc' : c ∈ youngShape32.cells := hc; rw [cells_youngShape32] at hc'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h02 | exact h11 |
      exact (rskDiagram π).up_left_mem (by omega) (by omega) h02 |
      exact (rskDiagram π).up_left_mem (by omega) (by omega) h11

private lemma mem_rskDiagram_zero_two_iff (π : FinPerm) :
    (0, 2) ∈ rskDiagram π ↔ ContainsClassical π (ofPatternPerm PatternPerm.perm123) := by
  let w := List.ofFn π.perm
  have hw : w.Nodup := List.nodup_ofFn.mpr π.perm.injective
  have hlen : w.length = π.len := List.length_ofFn
  have hget0 : ∀ rows : List (List (Fin π.len)), rows.getD 0 [] = rows.headD [] := by
    rintro (_ | _) <;> rfl
  rw [mem_rskDiagram_iff, hget0, Nat.lt_iff_add_one_le,
    ← TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst w hw 3,
    containsClassical_iff_containsPattern π (by simp), toPatternPerm_ofPatternPerm,
    Equiv.Perm.containsPattern_perm123_iff]
  constructor
  · rintro ⟨s, hs, hsort, hlen3⟩
    obtain ⟨J, hJsub, hJcard, _, hJmono⟩ :=
      idxFinset_of_pairwise_sublist hs (List.sortedLT_iff_pairwise.mp hsort)
    rw [hlen3] at hJcard; let f := J.orderEmbOfFin hJcard
    have hmem (r : Fin 3) : f r ∈ J := J.orderEmbOfFin_mem hJcard r
    have hf (r : Fin 3) : f r < w.length := Finset.mem_range.mp (hJsub (hmem r))
    have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : f 1 < f 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
    exact ⟨⟨f 0, (hf 0).trans_eq hlen⟩, ⟨f 1, (hf 1).trans_eq hlen⟩,
      ⟨f 2, (hf 2).trans_eq hlen⟩, h01, h12,
      by simpa [w, List.getElem_ofFn] using hJmono (f 0) (f 1) (hf 0) (hf 1) (hmem 0) (hmem 1) h01,
      by simpa [w, List.getElem_ofFn] using hJmono (f 1) (f 2) (hf 1) (hf 2) (hmem 1) (hmem 2) h12⟩
  · rintro ⟨i, j, k, hij, hjk, hv₁, hv₂⟩
    have hp : ∀ {x y : ℕ}, x ≤ y → List.range x <+: List.range y := fun h ↦ by
      induction h with
      | refl => exact List.prefix_rfl
      | step _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    have h1 : [i.val] <+ List.range j.val := List.singleton_sublist.mpr (List.mem_range.mpr hij)
    have h2 : [i.val, j.val] <+ List.range k.val :=
      (List.range_succ (n := j.val) ▸ h1.append_right [j.val]).trans (hp hjk).sublist
    have h3 : [i.val, j.val, k.val] <+ List.range π.len :=
      (List.range_succ (n := k.val) ▸ h2.append_right [k.val]).trans (hp k.isLt).sublist
    let fn : ℕ → Fin π.len := fun t ↦ if ht : t < π.len then π.perm ⟨t, ht⟩ else π.perm i
    have hmap_w : (List.range π.len).map fn = w := List.ext_getElem (by simp [w]) fun t ht _ ↦ by
      simp only [List.length_map, List.length_range] at ht; simp [fn, ht, w]
    exact ⟨[π.perm i, π.perm j, π.perm k],
      by simpa [fn, i.isLt, j.isLt, k.isLt, hmap_w] using h3.map fn,
      List.sortedLT_iff_pairwise.mpr (by simp [hv₁, hv₂, hv₁.trans hv₂]), rfl⟩

/-- Avoiding the Young diagram shape `(3, 2)` under RSK is equivalent to avoiding `123` classically
or having hook-shaped RSK tableaux. -/
theorem avoidsDiagramShape_youngShape32_iff_avoidsClassical_or_isHookShapedRSK (π : FinPerm) :
    AvoidsDiagramShape π youngShape32 ↔
      AvoidsClassical π (ofPatternPerm PatternPerm.perm123) ∨ IsHookShapedRSK π := by
  rw [avoidsDiagramShape_iff, youngShape32_le_rskDiagram_iff, not_and_or,
    mem_rskDiagram_zero_two_iff, ← avoidsClassical_iff, ← isHookShapedRSK_iff_not_mem]

/-- Fast boolean checker for `AvoidsDiagramShape π youngShape32` via `evalRS`. -/
def avoidsShape32Bool (π : FinPerm) : Bool :=
  let rows := evalRS ((List.finRange π.len).map π.perm)
  !(natLtBool 2 ((rows.getD 0 []).length) && natLtBool 1 ((rows.getD 1 []).length))

/-- `avoidsShape32Bool` decides `AvoidsDiagramShape · youngShape32`. -/
theorem avoidsShape32Bool_eq_true_iff (π : FinPerm) :
    avoidsShape32Bool π = true ↔ AvoidsDiagramShape π youngShape32 := by
  rw [avoidsDiagramShape_iff, youngShape32_le_rskDiagram_iff, mem_rskDiagram_iff,
    mem_rskDiagram_iff, ← evalRS_eq, List.ofFn_eq_map]
  simp only [avoidsShape32Bool, Bool.not_eq_true', Bool.and_eq_false_iff, natLtBool_eq_false_iff]
  omega

private lemma card_minForbiddenShadings_of_compl_singleton {k : ℕ}
    {sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    (hco : ∀ T ∈ sh, ∃ b, T = Finset.univ \ {b}) :
    (minForbiddenShadings sh).card = 1 := by
  let B := Finset.univ.filter fun b ↦ Finset.univ \ {b} ∈ sh
  have hsub : ∀ (R : Finset _) (b : Fin (k + 1) × Fin (k + 1)),
      ¬ R ⊆ Finset.univ \ {b} ↔ b ∈ R := fun R b ↦ by
    refine ⟨fun h ↦ ?_, fun hb h ↦ by simpa using h hb⟩
    by_contra hb; exact h fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr fun hEq ↦ hb (hEq ▸ hx)⟩
  have hforb : ∀ R, (∀ T ∈ sh, ¬ R ⊆ T) ↔ B ⊆ R := fun R ↦
    ⟨fun h b hb ↦ (hsub R b).mp (h _ (Finset.mem_filter.mp hb).2), fun hBR T hT ↦ by
      rcases hco T hT with ⟨b, rfl⟩
      exact (hsub R b).mpr (hBR (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hT⟩))⟩
  suffices minForbiddenShadings sh = {B} by rw [this, Finset.card_singleton]
  ext R; rw [mem_minForbiddenShadings, isMinForbiddenShading_iff, hforb, Finset.mem_singleton]
  refine ⟨fun ⟨hBR, hmin⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hne
    rcases hmin B (Finset.ssubset_iff_subset_ne.mpr ⟨hBR, Ne.symm hne⟩) with ⟨T, hT, hBT⟩
    exact (hforb B).mpr (Finset.Subset.refl B) T hT hBT
  · subst hEq; refine ⟨Finset.Subset.refl B, fun R' hR' ↦ ?_⟩
    by_contra hno; push Not at hno; exact hR'.not_subset ((hforb R').mp hno)

private lemma permsFin_nodup : ∀ n : ℕ, (permsFin n).Nodup
  | 0 => List.nodup_singleton 1
  | n + 1 => by
    refine List.nodup_flatMap.mpr ⟨fun σ _ ↦ (List.nodup_finRange _).map fun k₁ k₂ h ↦
      (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective h)).1, ?_⟩
    exact (permsFin_nodup n).pairwise_of_forall_ne fun σ₁ _ σ₂ _ hne ↦
      List.disjoint_left.mpr fun τ h₁ h₂ ↦ by
        rcases List.mem_map.mp h₁ with ⟨k₁, _, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨k₂, _, hEq⟩
        exact hne (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective hEq)).2.symm

private def shape32NonAvoiders5 : List FinPerm :=
  (permsOfLenList 5).filter fun p ↦ !avoidsShape32Bool p

private lemma nodup_shape32NonAvoiders5 : shape32NonAvoiders5.Nodup :=
  List.Nodup.filter _ (List.Nodup.map (ofPerm_injective 5) (permsFin_nodup 5))

private lemma length_shape32NonAvoiders5 : shape32NonAvoiders5.length = 25 := by decide

private lemma avoidsShape32_of_len_le4 (p : FinPerm) (hp : p.len ≤ 4) :
    AvoidsDiagramShape p youngShape32 := fun hle ↦ by
  have hc : youngShape32.card ≤ p.len := (Finset.card_le_card hle).trans_eq (card_rskDiagram p)
  rw [card_youngShape32] at hc; omega

private lemma genForb_shape32_empty {p : FinPerm} (hp5 : p.len ≤ 5)
    (hpA : AvoidsDiagramShape p youngShape32) :
    genForb (mineShadings (setRestrictLe {π : FinPerm | AvoidsDiagramShape π youngShape32} 6) 5) p =
      ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun R hR ↦ by
    have hu : Finset.univ ∈
        mineShadings (setRestrictLe {π : FinPerm | AvoidsDiagramShape π youngShape32} 6) 5 p :=
      mem_maximalShadings.mpr
        ⟨mem_rawOccShadings.mpr ⟨hp5, p, mem_setRestrictLe.mpr ⟨hpA, hp5.trans (by omega)⟩,
          FinPerm.reflEmb p.len, subpermAt_refl p, maxShading_refl p⟩,
         fun T _ hs ↦ Finset.Subset.antisymm hs (Finset.subset_univ T)⟩
    rw [mem_genForb, minForbiddenShadings_eq_empty_of_univ_mem hu] at hR
    exact Finset.notMem_empty R hR.1

private lemma card_genForb_shape32_five {p : FinPerm} (hp5 : p.len = 5)
    (hpnotA : ¬ AvoidsDiagramShape p youngShape32) :
    (genForb (mineShadings
      (setRestrictLe {π : FinPerm | AvoidsDiagramShape π youngShape32} 6) 5) p).card = 1 := by
  let B₆ := setRestrictLe {π : FinPerm | AvoidsDiagramShape π youngShape32} 6
  have heq : genForb (mineShadings B₆ 5) p = minForbiddenShadings (mineShadings B₆ 5 p) := by
    ext R; rw [mem_genForb]; exact and_iff_left fun q hqp Rq hRq ↦ by
      rw [genForb_shape32_empty (by omega) (avoidsShape32_of_len_le4 q (by omega))] at hRq
      exact absurd hRq (Finset.notMem_empty _)
  rw [heq]; refine card_minForbiddenShadings_of_compl_singleton fun T hT ↦ ?_
  rcases mem_rawOccShadings.mp (mem_maximalShadings.mp hT).1 with ⟨_, π, hπ, e, hsub, rfl⟩
  rcases mem_setRestrictLe.mp hπ with ⟨hπA, hπ6⟩
  have hge5 : 5 ≤ π.len :=
    hp5 ▸ ContainsClassical.len_le ((containsClassical_def _ _).mpr ⟨e, hsub⟩)
  have hne5 : π.len ≠ 5 := fun h5 ↦ by
    cases π with | mk n τ => cases p with | mk m σ =>
      dsimp only at hp5 h5 e hsub; subst hp5 h5
      have hid : e = FinPerm.reflEmb 5 := DFunLike.ext _ _ (congrFun e.strictMono.eq_id)
      rw [hid, subpermAt_refl] at hsub; exact hpnotA (hsub ▸ hπA)
  have hπ_eq6 : π.len = 6 := by omega
  have hUcard : (Finset.univ \ Finset.univ.map e.toEmbedding).card = 1 := by
    have hc := Finset.card_sdiff_add_card_eq_card
      (s := Finset.univ.map e.toEmbedding) (Finset.subset_univ _)
    simp [hp5, hπ_eq6] at hc; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hUcard
  refine ⟨gridBox π e i, ?_⟩
  have hfilt : Finset.univ.filter (fun j : Fin π.len ↦ j ∉ Finset.univ.map e.toEmbedding) =
      {i} := by rw [← hi]; ext j; simp
  change Finset.univ \ (Finset.univ.filter _).image (gridBox π e) = _
  rw [hfilt, Finset.image_singleton]

private lemma card_bisc_eq_card_image {B : Finset FinPerm} {m : ℕ}
    (huni : ∀ p : FinPerm, p.len ≤ m → (genForb (mineShadings B m) p).card ≤ 1) :
    (bisc B m).card = ((bisc B m).image MeshPattern.patt).card := by
  symm; refine Finset.card_image_of_injOn ?_
  rintro ⟨p₁, R₁⟩ h₁ ⟨p₂, R₂⟩ h₂ (rfl : p₁ = p₂)
  rw [Finset.mem_coe, mem_bisc] at h₁ h₂
  exact congrArg (MeshPattern.mk p₁) (Finset.card_le_one.mp (huni p₁ h₁.1) R₁ h₁.2 R₂ h₂.2)

/-- Running `BiSC(A_{≤ 6}, 5)` on the RSK `(3, 2)`-avoiding class produces `25` mesh patterns. -/
theorem card_biscOnSet_youngShape32_six_five :
    (biscOnSet {π : FinPerm | AvoidsDiagramShape π youngShape32} 6 5).card = 25 := by
  let A : Set FinPerm := {π | AvoidsDiagramShape π youngShape32}
  let B₆ := setRestrictLe A 6
  change (bisc B₆ 5).card = 25
  have hS : (bisc B₆ 5).image MeshPattern.patt = shape32NonAvoiders5.toFinset := by
    ext p
    simp only [Finset.mem_image, mem_bisc, shape32NonAvoiders5, List.mem_toFinset,
      List.mem_filter, mem_permsOfLenList, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      avoidsShape32Bool_eq_true_iff]
    constructor
    · rintro ⟨⟨q, R⟩, ⟨hq5, hRq⟩, rfl⟩
      dsimp only at hq5
      have hqnotA : q ∉ A := fun hqA ↦ by
        rw [genForb_shape32_empty hq5 hqA] at hRq; exact Finset.notMem_empty R hRq
      have hq_eq5 : q.len = 5 := by
        by_contra hne; exact hqnotA (avoidsShape32_of_len_le4 q (by omega))
      exact ⟨hq_eq5, hqnotA⟩
    · rintro ⟨hp5, hpnotA⟩
      obtain ⟨R, hR⟩ := Finset.card_pos.mp
        ((card_genForb_shape32_five hp5 hpnotA).symm ▸ Nat.one_pos)
      exact ⟨⟨p, R⟩, ⟨hp5.le, hR⟩, rfl⟩
  have huni : ∀ p : FinPerm, p.len ≤ 5 → (genForb (mineShadings B₆ 5) p).card ≤ 1 := by
    intro p hp5
    by_cases hpA : p ∈ A
    · rw [genForb_shape32_empty hp5 hpA]; exact Nat.zero_le 1
    · have hp_eq5 : p.len = 5 := by
        by_contra hne; exact hpA (avoidsShape32_of_len_le4 p (by omega))
      exact (card_genForb_shape32_five hp_eq5 hpA).le
  rw [card_bisc_eq_card_image huni, hS,
    List.toFinset_card_of_nodup nodup_shape32NonAvoiders5, length_shape32NonAvoiders5]

/-! #### Unconditional Proof of the RSK `(3, 2)`-Avoidance Characterization -/

private lemma containsMarkedMesh_unshade {π : FinPerm} {mmp : MarkedMeshPattern}
    (hc : ContainsMarkedMesh π mmp) :
    ContainsMarkedMesh π ⟨mmp.patt, ∅, mmp.marks⟩ := by
  rcases (containsMarkedMesh_def _ _).mp hc with ⟨e, he⟩
  rcases (isMarkedMeshOccurrence_def _ _ _).mp he with ⟨he_occ, hmarks⟩
  rcases (isMeshOccurrence_def _ _ _).mp he_occ with ⟨hsub, _⟩
  exact (containsMarkedMesh_def _ _).mpr ⟨e, (isMarkedMeshOccurrence_def _ _ _).mpr
    ⟨(isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun _ _ hm ↦ by simp at hm⟩, hmarks⟩⟩

private lemma unshaded_mmp_imp_perm123_bool :
    allValPerms 5 (fun w ↦
      ([mmp1Coords, mmp2Coords, mmp3Coords, mmp4Coords].zip
        [(1, 0, 3, 2), (2, 3, 0, 1), (1, 3, 0, 2), (2, 0, 3, 1)]).all fun (coords, r) ↦
          !((incTuplesList 4 5).any fun t ↦ match t with
            | [i0, i1, i2, i3] =>
              let v0 := nthNat w i0; let v1 := nthNat w i1
              let v2 := nthNat w i2; let v3 := nthNat w i3
              let vs := [v0, v1, v2, v3]
              Nat.blt (nthNat vs r.1) (nthNat vs r.2.1) &&
                Nat.blt (nthNat vs r.2.1) (nthNat vs r.2.2.1) &&
                Nat.blt (nthNat vs r.2.2.1) (nthNat vs r.2.2.2) &&
                hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 coords w
            | _ => false) ||
          (incTuplesList 3 5).any fun t ↦ match t with
            | [a, b, c] => Nat.blt (nthNat w a) (nthNat w b) &&
                Nat.blt (nthNat w b) (nthNat w c)
            | _ => false) = true := by decide

private lemma stepB_aux {π p : FinPerm} (hp4 : p.len = 4) {r₀ r₁ r₂ r₃ : Fin 4}
    (hp₀₁ : p.perm (r₀.cast hp4.symm) < p.perm (r₁.cast hp4.symm))
    (hp₁₂ : p.perm (r₁.cast hp4.symm) < p.perm (r₂.cast hp4.symm))
    (hp₂₃ : p.perm (r₂.cast hp4.symm) < p.perm (r₃.cast hp4.symm))
    {coords : List (ℕ × ℕ)} {mmp : MarkedMeshPattern}
    (hmem_pc : (coords, (r₀.val, r₁.val, r₂.val, r₃.val)) ∈
      [mmp1Coords, mmp2Coords, mmp3Coords, mmp4Coords].zip
        [(1, 0, 3, 2), (2, 3, 0, 1), (1, 3, 0, 2), (2, 0, 3, 1)])
    (hEq : (⟨mmp.patt, ∅, mmp.marks⟩ : MarkedMeshPattern) = mkMarkedMesh p [] [(coords, 1)])
    (hc : ContainsMarkedMesh π mmp) :
    ContainsClassical π (ofPatternPerm PatternPerm.perm123) := by
  cases p with | mk m σp =>
    dsimp only at hp4 hp₀₁ hp₁₂ hp₂₃ hEq ⊢; subst hp4
    have hc₀ := hEq ▸ containsMarkedMesh_unshade hc
    obtain ⟨q, hq, hπq⟩ := (containsMarkedMesh_singleMark_iff_exists_len_succ π
      (mkMarkedMesh ⟨4, σp⟩ [] [(coords, 1)]) rfl _ rfl).mp hc₀
    rcases Finset.mem_filter.mp hq with ⟨hq5, hq_mmp⟩
    have hplen : (mkMarkedMesh ⟨4, σp⟩ [] [(coords, 1)]).patt.len + 1 = 5 := rfl
    have hq_len : q.len = 5 := (mem_permsOfLen.mp hq5).trans hplen
    have hpc_b := List.all_eq_true.mp (allValPerms_of_perm_range unshaded_mmp_imp_perm123_bool
      (hq_len ▸ permVals_perm_range q)) _ hmem_pc
    rw [← containsUnshaded4MarkBool_eq_true_iff (p := ⟨4, σp⟩) rfl] at hq_mmp
    cases q with | mk n σ =>
      dsimp only at hq_len; subst hq_len
      simp only [containsUnshaded4MarkBool, castOrderIso_rfl_trans, List.any_eq_true,
        Bool.and_eq_true] at hq_mmp
      rcases hq_mmp with ⟨d, _, hmatch, hmk⟩
      have hch := (chain4_permVals_iff (q := ofPerm σ) (p := ⟨4, σp⟩) rfl hp₀₁ hp₁₂ hp₂₃ d).mpr
        (matchesPatternBool_eq_true_iff.mp hmatch)
      have hhas : ((incTuplesList 4 5).any fun t ↦ match t with
          | [i0, i1, i2, i3] =>
            let v0 := nthNat (permVals (ofPerm σ)) i0; let v1 := nthNat (permVals (ofPerm σ)) i1
            let v2 := nthNat (permVals (ofPerm σ)) i2; let v3 := nthNat (permVals (ofPerm σ)) i3
            let vs := [v0, v1, v2, v3]
            Nat.blt (nthNat vs r₀.val) (nthNat vs r₁.val) &&
              Nat.blt (nthNat vs r₁.val) (nthNat vs r₂.val) &&
              Nat.blt (nthNat vs r₂.val) (nthNat vs r₃.val) &&
              hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 coords (permVals (ofPerm σ))
          | _ => false) = true := by
        refine List.any_eq_true.mpr ⟨_, mem_incTuplesList_of_emb d, ?_⟩
        rw [list_map_finRange4]
        refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
        · have hnth_vs : ∀ r : Fin 4, nthNat [nthNat (permVals (ofPerm σ)) (d 0).val,
              nthNat (permVals (ofPerm σ)) (d 1).val, nthNat (permVals (ofPerm σ)) (d 2).val,
              nthNat (permVals (ofPerm σ)) (d 3).val] r.val =
              nthNat (permVals (ofPerm σ)) (d r).val := fun r ↦ by fin_cases r <;> rfl
          simp only [hnth_vs]; exact hch
        · exact hmk
      dsimp only at hpc_b
      rw [show permVals (ofPerm σ) = permVals ⟨5, σ⟩ from rfl] at hhas
      rw [hhas, Bool.not_true, Bool.false_or, List.any_eq_true] at hpc_b
      rcases hpc_b with ⟨t, ht, h3⟩
      rcases tuple_of_mem_incTuplesList ht with ⟨g, rfl⟩
      rw [list_map_finRange3] at h3
      simp only [Bool.and_eq_true, Nat.blt_eq, nthNat_permVals, ← Fin.lt_def] at h3
      exact hπq.trans ((containsClassical_iff_containsPattern (ofPerm σ) (by simp)).mpr (by
        rw [toPatternPerm_ofPatternPerm, Equiv.Perm.containsPattern_perm123_iff]
        exact ⟨g 0, g 1, g 2, g.strictMono (by decide), g.strictMono (by decide), h3.1, h3.2⟩))

private lemma stepB_of_containsMarkedMesh {π : FinPerm} {mmp : MarkedMeshPattern}
    (hmmp : mmp ∈ tableaux32MMPSet) (hc : ContainsMarkedMesh π mmp) :
    ContainsClassical π (ofPatternPerm PatternPerm.perm123) ∧ ¬ IsHookShapedRSK π := by
  refine ⟨?_, fun hhook ↦ ?_⟩
  · simp only [tableaux32MMPSet, List.mem_cons, List.not_mem_nil, or_false] at hmmp
    rcases hmmp with rfl | rfl | rfl | rfl
    · exact stepB_aux (p := hookPerm2143) rfl (r₀ := 1) (r₁ := 0) (r₂ := 3) (r₃ := 2)
        (by decide) (by decide) (by decide) (by simp) rfl hc
    · exact stepB_aux (p := hookPerm3412) rfl (r₀ := 2) (r₁ := 3) (r₂ := 0) (r₃ := 1)
        (by decide) (by decide) (by decide) (by simp) rfl hc
    · exact stepB_aux (p := hookPerm3142) rfl (r₀ := 1) (r₁ := 3) (r₂ := 0) (r₃ := 2)
        (by decide) (by decide) (by decide) (by simp) rfl hc
    · exact stepB_aux (p := hookPerm2413) rfl (r₀ := 2) (r₁ := 0) (r₂ := 3) (r₃ := 1)
        (by decide) (by decide) (by decide) (by simp) rfl hc
  · rcases (containsMarkedMesh_def _ _).mp hc with ⟨e, he⟩
    have hocc := ((isMarkedMeshOccurrence_def _ _ _).mp he).1
    have hmp : (⟨mmp.patt, mmp.shading⟩ : MeshPattern) ∈ hookMeshBasis := by
      simp only [tableaux32MMPSet, List.mem_cons, List.not_mem_nil, or_false] at hmmp
      rcases hmmp with rfl | rfl | rfl | rfl <;> decide
    exact (isHookShapedRSK_iff_avoids_hookMeshBasis π).mp hhook _ hmp
      ((containsMesh_def _ _).mpr ⟨e, hocc⟩)

private lemma mmp_of_chain6_361452 {π : FinPerm} (h : Fin 6 ↪o Fin π.len)
    (v25 : π.perm (h 2) < π.perm (h 5)) (v50 : π.perm (h 5) < π.perm (h 0))
    (v03 : π.perm (h 0) < π.perm (h 3)) (v34 : π.perm (h 3) < π.perm (h 4))
    (v41 : π.perm (h 4) < π.perm (h 1)) :
    ∃ mmp ∈ tableaux32MMPSet, ContainsMarkedMesh π mmp := by
  have h01 : h 0 < h 1 := h.strictMono (by decide); have h12 : h 1 < h 2 := h.strictMono (by decide)
  have h23 : h 2 < h 3 := h.strictMono (by decide); have h34 : h 3 < h 4 := h.strictMono (by decide)
  have h45 : h 4 < h 5 := h.strictMono (by decide)
  by_cases hz : ∃ z : Fin π.len, h 1 < z ∧ z < h 2 ∧ π.perm (h 0) < π.perm z ∧
      π.perm z < π.perm (h 3)
  · rcases hz with ⟨z, hz1, hz2, hvz0, hvz3⟩
    let e' := quadEmb (h01.trans hz1) hz2 (h23.trans (h34.trans h45))
    have hsub : π.subpermAt e' = hookPerm3412 := subpermAt_quadEmb_eq (r₀ := 2) (r₁ := 3) (r₂ := 0)
      (r₃ := 1) (by decide) (by decide) (by decide) _ _ _ v25 v50 hvz0
    have hocc : IsMeshOccurrence π ⟨tableaux32MMP2.patt, tableaux32MMP2.shading⟩ e' :=
      (isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun _ _ hm ↦ by
        have hm' : gridBox π e' _ ∈ mkBoxFinset 4 [] := hm; simp at hm'⟩
    have hne : ∀ r : Fin 4, e' r ≠ h 3 := fun r hEq ↦ by
      fin_cases r <;> [exact ne_of_lt (h01.trans (hz1.trans (hz2.trans h23))) hEq;
        exact ne_of_lt (hz2.trans h23) hEq; exact ne_of_lt h23 hEq;
        exact ne_of_gt (h34.trans h45) hEq]
    have hreg : gridBox π e' (h 3) ∈ mkBoxFinset 4 mmp2Coords := by
      rw [mem_mkBoxFinset, fst_gridBox_quadEmb, snd_gridBox_quadEmb]
      simp [h01.trans (hz1.trans (hz2.trans h23)), hz2.trans h23, h23, not_lt_of_gt (h34.trans h45),
        v03, hvz3, v25.trans (v50.trans v03), v50.trans v03]
    exact ⟨tableaux32MMP2, by simp [tableaux32MMPSet],
      containsMarkedMesh_of_witness tableaux32MMP2 e' hocc rfl (h 3) hne hreg⟩
  · let e' := quadEmb h01 h12 h23
    have hsub : π.subpermAt e' = hookPerm2413 := subpermAt_quadEmb_eq (r₀ := 2) (r₁ := 0) (r₂ := 3)
      (r₃ := 1) (by decide) (by decide) (by decide) _ _ _ (v25.trans v50) v03 (v34.trans v41)
    have hocc : IsMeshOccurrence π ⟨tableaux32MMP4.patt, tableaux32MMP4.shading⟩ e' :=
      (isMeshOccurrence_box22_iff (p := hookPerm2413) rfl (r₀ := 2) (r₁ := 0) (r₂ := 3)
        (r₃ := 1) (by decide) (by decide) (by decide) e').mpr
        ⟨hsub, fun z hz1 hz2 ⟨hv1, hv2⟩ ↦ hz ⟨z, hz1, hz2, hv1, hv2⟩⟩
    have hne : ∀ r : Fin 4, e' r ≠ h 4 := fun r hEq ↦ by
      fin_cases r <;> [exact ne_of_lt (h01.trans (h12.trans (h23.trans h34))) hEq;
        exact ne_of_lt (h12.trans (h23.trans h34)) hEq; exact ne_of_lt (h23.trans h34) hEq;
        exact ne_of_lt h34 hEq]
    have hreg : gridBox π e' (h 4) ∈ mkBoxFinset 4 mmp4Coords := by
      rw [mem_mkBoxFinset, fst_gridBox_quadEmb, snd_gridBox_quadEmb]
      simp [h01.trans (h12.trans (h23.trans h34)), h12.trans (h23.trans h34), h23.trans h34, h34,
        v03.trans v34, not_lt_of_gt v41, (v25.trans v50).trans (v03.trans v34), v34]
    exact ⟨tableaux32MMP4, by simp [tableaux32MMPSet],
      containsMarkedMesh_of_witness tableaux32MMP4 e' hocc rfl (h 4) hne hreg⟩

private lemma mmp_of_chain6_523614 {π : FinPerm} (h : Fin 6 ↪o Fin π.len)
    (v41 : π.perm (h 4) < π.perm (h 1)) (v12 : π.perm (h 1) < π.perm (h 2))
    (v25 : π.perm (h 2) < π.perm (h 5)) (v50 : π.perm (h 5) < π.perm (h 0))
    (v03 : π.perm (h 0) < π.perm (h 3)) :
    ∃ mmp ∈ tableaux32MMPSet, ContainsMarkedMesh π mmp := by
  have h01 : h 0 < h 1 := h.strictMono (by decide); have h12 : h 1 < h 2 := h.strictMono (by decide)
  have h23 : h 2 < h 3 := h.strictMono (by decide); have h34 : h 3 < h 4 := h.strictMono (by decide)
  have h45 : h 4 < h 5 := h.strictMono (by decide)
  by_cases hz : ∃ z : Fin π.len, h 2 < z ∧ z < h 3 ∧ π.perm (h 5) < π.perm z ∧
      π.perm z < π.perm (h 0)
  · rcases hz with ⟨z, hz2, hz3, hvz5, hvz0⟩
    have hz1 : h 1 < z := h12.trans hz2
    let e' := quadEmb hz3 h34 h45
    have hsub : π.subpermAt e' = hookPerm3412 := subpermAt_quadEmb_eq (r₀ := 2) (r₁ := 3) (r₂ := 0)
      (r₃ := 1) (by decide) (by decide) (by decide) _ _ _
      (v41.trans (v12.trans v25)) hvz5 (hvz0.trans v03)
    have hocc : IsMeshOccurrence π ⟨tableaux32MMP2.patt, tableaux32MMP2.shading⟩ e' :=
      (isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun _ _ hm ↦ by
        have hm' : gridBox π e' _ ∈ mkBoxFinset 4 [] := hm; simp at hm'⟩
    have hne : ∀ r : Fin 4, e' r ≠ h 1 := fun r hEq ↦ by
      fin_cases r <;> [exact ne_of_gt hz1 hEq; exact ne_of_gt (hz1.trans hz3) hEq;
        exact ne_of_gt (hz1.trans (hz3.trans h34)) hEq;
        exact ne_of_gt (hz1.trans (hz3.trans (h34.trans h45))) hEq]
    have hreg : gridBox π e' (h 1) ∈ mkBoxFinset 4 mmp2Coords := by
      rw [mem_mkBoxFinset, fst_gridBox_quadEmb, snd_gridBox_quadEmb]
      simp [not_lt_of_gt hz1, not_lt_of_gt (hz1.trans hz3),
        not_lt_of_gt (hz1.trans (hz3.trans h34)),
        not_lt_of_gt (hz1.trans (hz3.trans (h34.trans h45))),
        not_lt_of_gt (v12.trans (v25.trans hvz5)),
        not_lt_of_gt (v12.trans (v25.trans (hvz5.trans (hvz0.trans v03)))), v41,
        not_lt_of_gt (v12.trans v25)]
    exact ⟨tableaux32MMP2, by simp [tableaux32MMPSet],
      containsMarkedMesh_of_witness tableaux32MMP2 e' hocc rfl (h 1) hne hreg⟩
  · let e' := quadEmb (h01.trans h12) h23 (h34.trans h45)
    have hsub : π.subpermAt e' = hookPerm3142 := subpermAt_quadEmb_eq (r₀ := 1) (r₁ := 3) (r₂ := 0)
      (r₃ := 2) (by decide) (by decide) (by decide) _ _ _ v25 v50 v03
    have hocc : IsMeshOccurrence π ⟨tableaux32MMP3.patt, tableaux32MMP3.shading⟩ e' :=
      (isMeshOccurrence_box22_iff (p := hookPerm3142) rfl (r₀ := 1) (r₁ := 3) (r₂ := 0)
        (r₃ := 2) (by decide) (by decide) (by decide) e').mpr
        ⟨hsub, fun z hz2 hz3 ⟨hv1, hv2⟩ ↦ hz ⟨z, hz2, hz3, hv1, hv2⟩⟩
    have hne : ∀ r : Fin 4, e' r ≠ h 1 := fun r hEq ↦ by
      fin_cases r <;> [exact ne_of_lt h01 hEq; exact ne_of_gt h12 hEq;
        exact ne_of_gt (h12.trans h23) hEq;
        exact ne_of_gt (h12.trans (h23.trans (h34.trans h45))) hEq]
    have hreg : gridBox π e' (h 1) ∈ mkBoxFinset 4 mmp3Coords := by
      rw [mem_mkBoxFinset, fst_gridBox_quadEmb, snd_gridBox_quadEmb]
      simp [h01, not_lt_of_gt h12, not_lt_of_gt (h12.trans h23),
        not_lt_of_gt (h12.trans (h23.trans (h34.trans h45))),
        not_lt_of_gt (v12.trans (v25.trans v50)), not_lt_of_gt v12,
        not_lt_of_gt (v12.trans (v25.trans (v50.trans v03))),
        not_lt_of_gt (v12.trans v25)]
    exact ⟨tableaux32MMP3, by simp [tableaux32MMPSet],
      containsMarkedMesh_of_witness tableaux32MMP3 e' hocc rfl (h 1) hne hreg⟩

private def box22Walk (i1 i2 vlo vhi : ℕ) (w : List ℕ) : Bool :=
  walkAny (fun s ws ↦ Nat.blt i1 s && Nat.blt s i2 && Nat.blt vlo ws && Nat.blt ws vhi) 0 w

private lemma box22Walk_permVals_eq_false {q : FinPerm} {d : Fin 4 ↪o Fin q.len} {r₁ r₂ : Fin 4}
    (hem : ∀ z : Fin q.len, d 1 < z → z < d 2 →
      ¬ (q.perm (d r₁) < q.perm z ∧ q.perm z < q.perm (d r₂))) :
    box22Walk (d 1).val (d 2).val (q.perm (d r₁)).val (q.perm (d r₂)).val
      (permVals q) = false := by
  rw [Bool.eq_false_iff, ne_eq, box22Walk, walkAny_permVals_iff]
  rintro ⟨s, hs⟩; simp only [Bool.and_eq_true, Nat.blt_eq, ← Fin.lt_def] at hs
  exact hem s hs.1.1.1 hs.1.1.2 ⟨hs.1.2, hs.2⟩

private def stepCTupBool (t3 t4 t6 : List (List ℕ)) (w : List ℕ) : Bool :=
  !(listAny t3 fun t ↦ match t with
    | [a, b, c] => Nat.blt (nthNat w a) (nthNat w b) && Nat.blt (nthNat w b) (nthNat w c)
    | _ => false) ||
    (listAny t4 fun t ↦ match t with
      | [i0, i1, i2, i3] =>
        let v0 := nthNat w i0; let v1 := nthNat w i1
        let v2 := nthNat w i2; let v3 := nthNat w i3
        (Nat.blt v1 v0 && Nat.blt v0 v3 && Nat.blt v3 v2 &&
          hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 mmp1Coords w) ||
        (Nat.blt v2 v3 && Nat.blt v3 v0 && Nat.blt v0 v1 &&
          hasMarkWalk i0 i1 i2 i3 v0 v1 v2 v3 mmp2Coords w)
      | _ => false) ||
    (listAny t6 fun t ↦ match t with
      | [a, b, c, d, e, f] =>
        let va := nthNat w a; let vb := nthNat w b; let vc := nthNat w c
        let vd := nthNat w d; let ve := nthNat w e; let vf := nthNat w f
        (Nat.blt vc vf && Nat.blt vf va && Nat.blt va vd && Nat.blt vd ve && Nat.blt ve vb) ||
        (Nat.blt ve vb && Nat.blt vb vc && Nat.blt vc vf && Nat.blt vf va && Nat.blt va vd)
      | _ => false) ||
    (!(listAny t4 fun t ↦ match t with
        | [i0, i1, i2, i3] =>
          let v0 := nthNat w i0; let v1 := nthNat w i1
          let v2 := nthNat w i2; let v3 := nthNat w i3
          (Nat.blt v1 v0 && Nat.blt v0 v3 && Nat.blt v3 v2) ||
          (Nat.blt v2 v3 && Nat.blt v3 v0 && Nat.blt v0 v1)
        | _ => false) &&
     (let cand34 := listFilter (fun s ↦ match s with
        | [d0, d1, d2, d3] =>
          let v0 := nthNat w d0; let v1 := nthNat w d1
          let v2 := nthNat w d2; let v3 := nthNat w d3
          (Nat.blt v1 v3 && Nat.blt v3 v0 && Nat.blt v0 v2 &&
              hasMarkWalk d0 d1 d2 d3 v0 v1 v2 v3 mmp3Coords w) ||
            (Nat.blt v2 v0 && Nat.blt v0 v3 && Nat.blt v3 v1 &&
              hasMarkWalk d0 d1 d2 d3 v0 v1 v2 v3 mmp4Coords w)
        | _ => false) t4
      listAll t4 fun t ↦ match t with
        | [e0, e1, e2, e3] =>
          let u0 := nthNat w e0; let u1 := nthNat w e1
          let u2 := nthNat w e2; let u3 := nthNat w e3
          let is3142 := Nat.blt u1 u3 && Nat.blt u3 u0 && Nat.blt u0 u2
          let is2413 := Nat.blt u2 u0 && Nat.blt u0 u3 && Nat.blt u3 u1
          !(is3142 || is2413) ||
          (is3142 && box22Walk e1 e2 u3 u0 w) ||
          (is2413 && box22Walk e1 e2 u0 u3 w) ||
          (listAny cand34 fun s ↦ match s with
            | [d0, d1, d2, d3] =>
              let v0 := nthNat w d0; let v3 := nthNat w d3
              !Nat.blt d1 e1 && !Nat.blt e2 d2 &&
                (!Nat.blt v0 u0 || !Nat.blt v0 u3) &&
                (!Nat.blt v3 u0 || !Nat.blt v3 u3) &&
                (!Nat.blt u0 v0 || !Nat.blt u3 v0) &&
                (!Nat.blt u0 v3 || !Nat.blt u3 v3)
            | _ => false)
        | _ => true))

private def insertAt (k x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => match k with
    | 0 => x :: y :: ys
    | k' + 1 => y :: insertAt k' x ys

private lemma insertEverywhere_eq_map_finRange (x : ℕ) :
    ∀ l : List ℕ,
      insertEverywhere x l = (List.finRange (l.length + 1)).map fun k ↦ insertAt k.val x l
  | [] => rfl
  | y :: ys => by
    rw [insertEverywhere, insertEverywhere_eq_map_finRange x ys, List.length_cons]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    rw [List.map_map]
    exact congrArg₂ List.cons rfl (List.map_congr_left fun _ _ ↦ rfl)

private lemma exists_insertAt_of_perm_range_succ {n : ℕ} {l : List ℕ}
    (hl : l.Perm (List.range (n + 1))) :
    ∃ l' : List ℕ, l'.Perm (List.range n) ∧ ∃ k : Fin (n + 1), l = insertAt k.val n l' := by
  have hn : n ∈ l := hl.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨l', hl', hpl⟩ := exists_mem_insertEverywhere hn
  have hrange : (List.range (n + 1)).Perm (n :: List.range n) := by
    rw [List.range_succ]; exact List.perm_append_singleton n (List.range n)
  have hinv : l'.Perm (List.range n) :=
    List.Perm.cons_inv ((hpl.symm.trans hl).trans hrange)
  have hlen : l'.length = n := hinv.length_eq.trans List.length_range
  rw [insertEverywhere_eq_map_finRange, List.mem_map] at hl'
  rcases hl' with ⟨k, _, rfl⟩
  exact ⟨l', hinv, ⟨k.val, k.isLt.trans_eq (by rw [hlen])⟩, rfl⟩

private lemma allValPerms_six_of_thirds {check : List ℕ → Bool}
    (h01 : allValPerms 5 (fun l ↦ check (insertAt 0 5 l) && check (insertAt 1 5 l)) = true)
    (h23 : allValPerms 5 (fun l ↦ check (insertAt 2 5 l) && check (insertAt 3 5 l)) = true)
    (h45 : allValPerms 5 (fun l ↦ check (insertAt 4 5 l) && check (insertAt 5 5 l)) = true)
    {l : List ℕ} (hl : l.Perm (List.range 6)) : check l = true := by
  obtain ⟨l', hl', k, rfl⟩ := exists_insertAt_of_perm_range_succ hl
  fin_cases k
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h01 hl')).1
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h01 hl')).2
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h23 hl')).1
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h23 hl')).2
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h45 hl')).1
  · exact ((Bool.and_eq_true _ _).mp (allValPerms_of_perm_range h45 hl')).2

private lemma allValPerms_seven_of_batches {check : List ℕ → Bool}
    (h : ∀ m : Fin 7, ∀ {l : List ℕ}, l.Perm (List.range 6) → check (insertAt m.val 6 l) = true)
    {l : List ℕ} (hl : l.Perm (List.range 7)) : check l = true := by
  obtain ⟨l', hl', k, rfl⟩ := exists_insertAt_of_perm_range_succ hl
  exact h k hl'

private lemma stepCTupBool_le6 (n : Fin 7) :
    allValPerms n.val (stepCTupBool
      (incTuplesList 3 n.val) (incTuplesList 4 n.val) (incTuplesList 6 n.val)) = true := by
  fin_cases n <;> decide

private def t3_7 : List (List ℕ) := incTuplesList 3 7
private def t4_7 : List (List ℕ) := incTuplesList 4 7
private def t6_7 : List (List ℕ) := incTuplesList 6 7
private def stepCTupBool7 (k : ℕ) (l : List ℕ) : Bool :=
  stepCTupBool t3_7 t4_7 t6_7 (insertAt k 6 l)
private abbrev b7p (k a b : ℕ) : Bool :=
  allValPerms 5 fun l ↦ stepCTupBool7 k (insertAt a 5 l) && stepCTupBool7 k (insertAt b 5 l)

private lemma stepCTupBool_7_0a : b7p 0 0 1 = true := by decide
private lemma stepCTupBool_7_0b : b7p 0 2 3 = true := by decide
private lemma stepCTupBool_7_0c : b7p 0 4 5 = true := by decide
private lemma stepCTupBool_7_1a : b7p 1 0 1 = true := by decide
private lemma stepCTupBool_7_1b : b7p 1 2 3 = true := by decide
private lemma stepCTupBool_7_1c : b7p 1 4 5 = true := by decide
private lemma stepCTupBool_7_2a : b7p 2 0 1 = true := by decide
private lemma stepCTupBool_7_2b : b7p 2 2 3 = true := by decide
private lemma stepCTupBool_7_2c : b7p 2 4 5 = true := by decide
private lemma stepCTupBool_7_3a : b7p 3 0 1 = true := by decide
private lemma stepCTupBool_7_3b : b7p 3 2 3 = true := by decide
private lemma stepCTupBool_7_3c : b7p 3 4 5 = true := by decide
private lemma stepCTupBool_7_4a : b7p 4 0 1 = true := by decide
private lemma stepCTupBool_7_4b : b7p 4 2 3 = true := by decide
private lemma stepCTupBool_7_4c : b7p 4 4 5 = true := by decide
private lemma stepCTupBool_7_5a : b7p 5 0 1 = true := by decide
private lemma stepCTupBool_7_5b : b7p 5 2 3 = true := by decide
private lemma stepCTupBool_7_5c : b7p 5 4 5 = true := by decide
private lemma stepCTupBool_7_6a : b7p 6 0 1 = true := by decide
private lemma stepCTupBool_7_6b : b7p 6 2 3 = true := by decide
private lemma stepCTupBool_7_6c : b7p 6 4 5 = true := by decide

private lemma stepCTupBool_permVals {q : FinPerm} (hq : q.len ≤ 7) :
    stepCTupBool (incTuplesList 3 q.len) (incTuplesList 4 q.len) (incTuplesList 6 q.len)
      (permVals q) = true := by
  rcases Nat.lt_or_eq_of_le hq with h6 | h7
  · exact allValPerms_of_perm_range (stepCTupBool_le6 ⟨q.len, h6⟩) (permVals_perm_range q)
  · rw [h7]
    refine allValPerms_seven_of_batches (fun m l hl ↦ ?_) (h7 ▸ permVals_perm_range q)
    fin_cases m
    · exact allValPerms_six_of_thirds stepCTupBool_7_0a stepCTupBool_7_0b stepCTupBool_7_0c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_1a stepCTupBool_7_1b stepCTupBool_7_1c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_2a stepCTupBool_7_2b stepCTupBool_7_2c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_3a stepCTupBool_7_3b stepCTupBool_7_3c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_4a stepCTupBool_7_4b stepCTupBool_7_4c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_5a stepCTupBool_7_5b stepCTupBool_7_5c hl
    · exact allValPerms_six_of_thirds stepCTupBool_7_6a stepCTupBool_7_6b stepCTupBool_7_6c hl

private lemma shrinksBox22_empty_lift {π q : FinPerm} {f : Fin q.len ↪o Fin π.len}
    (hf : π.subpermAt f = q) {e_q d : Fin 4 ↪o Fin q.len}
    (h1 : (!Nat.blt (d 1).val (e_q 1).val) = true)
    (h2 : (!Nat.blt (e_q 2).val (d 2).val) = true)
    (h3 : (!Nat.blt (nthNat (permVals q) (d 0).val) (nthNat (permVals q) (e_q 0).val)) = true ∨
      (!Nat.blt (nthNat (permVals q) (d 0).val) (nthNat (permVals q) (e_q 3).val)) = true)
    (h4 : (!Nat.blt (nthNat (permVals q) (d 3).val) (nthNat (permVals q) (e_q 0).val)) = true ∨
      (!Nat.blt (nthNat (permVals q) (d 3).val) (nthNat (permVals q) (e_q 3).val)) = true)
    (h5 : (!Nat.blt (nthNat (permVals q) (e_q 0).val) (nthNat (permVals q) (d 0).val)) = true ∨
      (!Nat.blt (nthNat (permVals q) (e_q 3).val) (nthNat (permVals q) (d 0).val)) = true)
    (h6 : (!Nat.blt (nthNat (permVals q) (e_q 0).val) (nthNat (permVals q) (d 3).val)) = true ∨
      (!Nat.blt (nthNat (permVals q) (e_q 3).val) (nthNat (permVals q) (d 3).val)) = true)
    (hem : ∀ z : Fin π.len, f (e_q 1) < z → z < f (e_q 2) →
      ¬ ((π.perm (f (e_q 0)) < π.perm z ∨ π.perm (f (e_q 3)) < π.perm z) ∧
         (π.perm z < π.perm (f (e_q 0)) ∨ π.perm z < π.perm (f (e_q 3)))))
    {r₁ r₂ : Fin 4} (hr : (r₁ = 3 ∧ r₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 3)) :
    ∀ z : Fin π.len, (d.trans f) 1 < z → z < (d.trans f) 2 →
      ¬ (π.perm ((d.trans f) r₁) < π.perm z ∧ π.perm z < π.perm ((d.trans f) r₂)) := by
  have iso := isOrderIsomorphic_of_subpermAt_eq f hf
  have hle : ∀ u v : Fin q.len, ¬ (q.perm u).val < (q.perm v).val →
      (π.perm (f v)).val ≤ (π.perm (f u)).val := fun u v h ↦
    Nat.le_of_not_lt (mt (fun hlt ↦ (iso u v).mp hlt) h)
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.blt_eq, nthNat_permVals]
    at h1 h2 h3 h4 h5 h6
  have he1 : f (e_q 1) ≤ f (d 1) := f.monotone (Nat.le_of_not_lt h1)
  have he2 : f (d 2) ≤ f (e_q 2) := f.monotone (Nat.le_of_not_lt h2)
  have c1 := h3.imp (hle (d 0) (e_q 0)) (hle (d 0) (e_q 3))
  have c2 := h4.imp (hle (d 3) (e_q 0)) (hle (d 3) (e_q 3))
  have c3 := h5.imp (hle (e_q 0) (d 0)) (hle (e_q 3) (d 0))
  have c4 := h6.imp (hle (e_q 0) (d 3)) (hle (e_q 3) (d 3))
  intro z hz1 hz2 ⟨hv1, hv2⟩
  refine hem z (lt_of_le_of_lt he1 hz1) (lt_of_lt_of_le hz2 he2) ?_
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [RelEmbedding.trans_apply, Fin.lt_def] at hv1 hv2 ⊢ <;> omega

private lemma subword_le_seven_of_four_and_three {π : FinPerm} (e : Fin 4 ↪o Fin π.len)
    (g : Fin 3 ↪o Fin π.len) (hg : π.subpermAt g = ofPatternPerm PatternPerm.perm123) :
    ∃ (q : FinPerm) (f : Fin q.len ↪o Fin π.len) (e_q : Fin 4 ↪o Fin q.len),
      q.len ≤ 7 ∧ π.subpermAt f = q ∧ e_q.trans f = e ∧
        ContainsClassical q (ofPatternPerm PatternPerm.perm123) := by
  let S : Finset (Fin π.len) := Finset.univ.image e ∪ Finset.univ.image g
  have hS : S.card ≤ 7 := (Finset.card_union_le _ _).trans <| by
    have h1 : (Finset.univ.image e).card ≤ 4 := Finset.card_image_le.trans_eq (Fintype.card_fin 4)
    have h2 : (Finset.univ.image g).card ≤ 3 := Finset.card_image_le.trans_eq (Fintype.card_fin 3)
    omega
  let f := subwordEmb S; let q := π.subpermAt f
  let e_q : Fin 4 ↪o Fin q.len := liftSubwordEmb S e
    fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  let g_q : Fin 3 ↪o Fin q.len := liftSubwordEmb S g
    fun r ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have htr_g : g_q.trans f = g := liftSubwordEmb_trans_subwordEmb S g _
  refine ⟨q, f, e_q, hS, rfl, liftSubwordEmb_trans_subwordEmb S e _, ?_⟩
  exact (containsClassical_def _ _).mpr
    ⟨g_q, (subpermAt_trans π g_q f).trans ((congrArg π.subpermAt htr_g).trans hg)⟩

private lemma subpermAt_trans_left {π q : FinPerm} {k : ℕ} (d : Fin k ↪o Fin q.len)
    (f : Fin q.len ↪o Fin π.len) (hf : π.subpermAt f = q) :
    π.subpermAt (d.trans f) = q.subpermAt d :=
  flattenTuple_eq_of_isOrderIsomorphic (q.perm.injective.comp d.injective) rfl fun r₁ r₂ ↦
    (isOrderIsomorphic_subpermAt π (d.trans f) r₁ r₂).trans
      (isOrderIsomorphic_of_subpermAt_eq f hf (d r₁) (d r₂))

private lemma stepC_of_containsClassical_perm123 {π : FinPerm}
    (h123 : ContainsClassical π (ofPatternPerm PatternPerm.perm123))
    (hnhook : ¬ IsHookShapedRSK π) :
    ∃ mmp ∈ tableaux32MMPSet, ContainsMarkedMesh π mmp := by
  have hnot_all := mt (isHookShapedRSK_iff_avoids_hookMeshBasis π).mpr hnhook
  push Not at hnot_all; rcases hnot_all with ⟨mp, hmp, hcm⟩
  simp only [avoidsMesh_iff, not_not, containsMesh_def] at hcm; rcases hcm with ⟨e, he_occ⟩
  rcases (containsClassical_def _ _).mp h123 with ⟨g₀, hg_sub⟩
  let g : Fin 3 ↪o Fin π.len := g₀; rw [mem_hookMeshBasis_iff] at hmp
  have hmain : ∀ (e₄ : Fin 4 ↪o Fin π.len),
      ((π.subpermAt e₄ = hookPerm2143 ∨ π.subpermAt e₄ = hookPerm3412) ∨
       (IsMeshOccurrence π hookMesh3 e₄ ∨ IsMeshOccurrence π hookMesh4 e₄)) →
      ∃ mmp ∈ tableaux32MMPSet, ContainsMarkedMesh π mmp := by
    intro e₄ hcases
    obtain ⟨q, f, e_q, hq7, hf_sub, htr, hq123⟩ := subword_le_seven_of_four_and_three e₄ g hg_sub
    have hπq : ContainsClassical π q := (containsClassical_def _ _).mpr ⟨f, hf_sub⟩
    have hstep := stepCTupBool_permVals hq7
    have has123 : (listAny (incTuplesList 3 q.len) fun t ↦ match t with
        | [a, b, c] => Nat.blt (nthNat (permVals q) a) (nthNat (permVals q) b) &&
            Nat.blt (nthNat (permVals q) b) (nthNat (permVals q) c)
        | _ => false) = true := by
      rcases (containsClassical_def _ _).mp hq123 with ⟨gq₀, hgq⟩
      let gq : Fin 3 ↪o Fin q.len := gq₀
      have iso3 := isOrderIsomorphic_of_subpermAt_eq (p := ofPatternPerm PatternPerm.perm123) gq hgq
      have hv01 : q.perm (gq 0) < q.perm (gq 1) := (iso3 (0 : Fin 3) (1 : Fin 3)).mpr (by decide)
      have hv12 : q.perm (gq 1) < q.perm (gq 2) := (iso3 (1 : Fin 3) (2 : Fin 3)).mpr (by decide)
      refine listAny_eq_true_iff.mpr ⟨_, mem_incTuplesList_of_emb gq, ?_⟩
      rw [list_map_finRange3]
      simp [nthNat_permVals, Nat.blt_eq, Fin.lt_def.mp hv01, Fin.lt_def.mp hv12]
    dsimp only [stepCTupBool] at hstep; rw [has123, Bool.not_true, Bool.false_or] at hstep
    have hc2143 := fun d : Fin 4 ↪o Fin q.len ↦ chain4_permVals_iff (p := hookPerm2143) rfl
      (r₀ := 1) (r₁ := 0) (r₂ := 3) (r₃ := 2) (by decide) (by decide) (by decide) d
    have hc3412 := fun d : Fin 4 ↪o Fin q.len ↦ chain4_permVals_iff (p := hookPerm3412) rfl
      (r₀ := 2) (r₁ := 3) (r₂ := 0) (r₃ := 1) (by decide) (by decide) (by decide) d
    have hc3142 := fun d : Fin 4 ↪o Fin q.len ↦ chain4_permVals_iff (p := hookPerm3142) rfl
      (r₀ := 1) (r₁ := 3) (r₂ := 0) (r₃ := 2) (by decide) (by decide) (by decide) d
    have hc2413 := fun d : Fin 4 ↪o Fin q.len ↦ chain4_permVals_iff (p := hookPerm2413) rfl
      (r₀ := 2) (r₁ := 0) (r₂ := 3) (r₃ := 1) (by decide) (by decide) (by decide) d
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hstep
    rcases hstep with (hm12 | hp6) | ⟨hno, hcl2⟩
    · rcases listAny_eq_true_iff.mp hm12 with ⟨t, ht, hm_t⟩
      rcases tuple_of_mem_incTuplesList ht with ⟨d, rfl⟩; rw [list_map_finRange4] at hm_t
      rcases (Bool.or_eq_true _ _).mp hm_t with hm1 | hm2
      · rcases (Bool.and_eq_true _ _).mp hm1 with ⟨hm_pat, hm_mk⟩
        have hd_sub := (hc2143 d).mp hm_pat; simp only [nthNat_permVals] at hm_mk
        rcases hasMarkWalk_permVals_iff.mp hm_mk with ⟨s, hs_ne, hs_reg⟩
        have hocc : IsMeshOccurrence q ⟨tableaux32MMP1.patt, tableaux32MMP1.shading⟩ d :=
          (isMeshOccurrence_def _ _ _).mpr ⟨hd_sub, fun _ _ h ↦ by
            have h' : gridBox q d _ ∈ mkBoxFinset 4 [] := h; simp at h'⟩
        exact ⟨tableaux32MMP1, by simp [tableaux32MMPSet], containsMarkedMesh_of_containsClassical
          (by decide) (containsMarkedMesh_of_witness tableaux32MMP1 d hocc rfl s hs_ne hs_reg) hπq⟩
      · rcases (Bool.and_eq_true _ _).mp hm2 with ⟨hm_pat, hm_mk⟩
        have hd_sub := (hc3412 d).mp hm_pat; simp only [nthNat_permVals] at hm_mk
        rcases hasMarkWalk_permVals_iff.mp hm_mk with ⟨s, hs_ne, hs_reg⟩
        have hocc : IsMeshOccurrence q ⟨tableaux32MMP2.patt, tableaux32MMP2.shading⟩ d :=
          (isMeshOccurrence_def _ _ _).mpr ⟨hd_sub, fun _ _ h ↦ by
            have h' : gridBox q d _ ∈ mkBoxFinset 4 [] := h; simp at h'⟩
        exact ⟨tableaux32MMP2, by simp [tableaux32MMPSet], containsMarkedMesh_of_containsClassical
          (by decide) (containsMarkedMesh_of_witness tableaux32MMP2 d hocc rfl s hs_ne hs_reg) hπq⟩
    · rcases listAny_eq_true_iff.mp hp6 with ⟨t, ht, hch⟩
      rcases tuple_of_mem_incTuplesList ht with ⟨hq6, rfl⟩; rw [list_map_finRange6] at hch
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, nthNat_permVals,
        ← Fin.lt_def] at hch
      have iso := isOrderIsomorphic_of_subpermAt_eq f hf_sub
      rcases hch with ⟨⟨⟨⟨v25, v50⟩, v03⟩, v34⟩, v41⟩ | ⟨⟨⟨⟨v41, v12⟩, v25⟩, v50⟩, v03⟩
      · exact mmp_of_chain6_361452 (hq6.trans f) ((iso _ _).mpr v25) ((iso _ _).mpr v50)
          ((iso _ _).mpr v03) ((iso _ _).mpr v34) ((iso _ _).mpr v41)
      · exact mmp_of_chain6_523614 (hq6.trans f) ((iso _ _).mpr v41) ((iso _ _).mpr v12)
          ((iso _ _).mpr v25) ((iso _ _).mpr v50) ((iso _ _).mpr v03)
    have htr_ap : ∀ r, f (e_q r) = e₄ r := fun r ↦ congrArg (· r) htr
    have hsub_eq : ∀ {p : FinPerm}, π.subpermAt e₄ = p → q.subpermAt e_q = p := fun hp ↦
      (subpermAt_trans_left e_q f hf_sub).symm.trans ((congrArg π.subpermAt htr).trans hp)
    have hmem_e := mem_incTuplesList_of_emb e_q
    rcases hcases with hcl_e | hbox_e
    · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listAny_eq_true_iff] at hno
      rcases hcl_e with h1 | h2
      · exact absurd ⟨_, hmem_e, by
          rw [list_map_finRange4]; simpa using Or.inl ((hc2143 e_q).mpr (hsub_eq h1))⟩ hno
      · exact absurd ⟨_, hmem_e, by
          rw [list_map_finRange4]; simpa using Or.inr ((hc3412 e_q).mpr (hsub_eq h2))⟩ hno
    · have iso := isOrderIsomorphic_of_subpermAt_eq f hf_sub
      have hex_box :
          (let u0 := nthNat (permVals q) (e_q 0).val; let u1 := nthNat (permVals q) (e_q 1).val
           let u2 := nthNat (permVals q) (e_q 2).val; let u3 := nthNat (permVals q) (e_q 3).val
           let is3142 := Nat.blt u1 u3 && Nat.blt u3 u0 && Nat.blt u0 u2
           let is2413 := Nat.blt u2 u0 && Nat.blt u0 u3 && Nat.blt u3 u1
           !(is3142 || is2413) ||
             (is3142 && box22Walk (e_q 1).val (e_q 2).val u3 u0 (permVals q)) ||
             (is2413 && box22Walk (e_q 1).val (e_q 2).val u0 u3 (permVals q))) = false ∧
          (∀ z : Fin π.len, f (e_q 1) < z → z < f (e_q 2) →
            ¬ ((π.perm (f (e_q 0)) < π.perm z ∨ π.perm (f (e_q 3)) < π.perm z) ∧
               (π.perm z < π.perm (f (e_q 0)) ∨ π.perm z < π.perm (f (e_q 3))))) := by
        rcases hbox_e with hocc3 | hocc4
        · rcases (isMeshOccurrence_def _ _ _).mp hocc3 with ⟨hsub3, _⟩
          have hem3 := ((isMeshOccurrence_box22_iff (p := hookPerm3142) rfl (r₀ := 1) (r₁ := 3)
            (r₂ := 0) (r₃ := 2) (by decide) (by decide) (by decide) e₄).mp hocc3).2
          have hv30 := (isOrderIsomorphic_of_subpermAt_eq (p := hookPerm3142) e₄ hsub3
            (3 : Fin 4) (0 : Fin 4)).mpr (by decide)
          have h3142 := (hc3142 e_q).mpr (hsub_eq hsub3)
          have h13 : (q.perm (e_q 1)).val < (q.perm (e_q 3)).val := by
            simp only [Bool.and_eq_true, Nat.blt_eq, nthNat_permVals] at h3142; exact h3142.1.1
          have h2413 : (Nat.blt (nthNat (permVals q) (e_q 2).val)
              (nthNat (permVals q) (e_q 0).val) && Nat.blt (nthNat (permVals q) (e_q 0).val)
              (nthNat (permVals q) (e_q 3).val) && Nat.blt (nthNat (permVals q) (e_q 3).val)
              (nthNat (permVals q) (e_q 1).val)) = false := by
            simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Nat.blt_eq, nthNat_permVals]
            omega
          have hbox : box22Walk (e_q 1).val (e_q 2).val (nthNat (permVals q) (e_q 3).val)
              (nthNat (permVals q) (e_q 0).val) (permVals q) = false := by
            rw [nthNat_permVals, nthNat_permVals]
            exact box22Walk_permVals_eq_false (r₁ := 3) (r₂ := 0) fun z hz1 hz2 ⟨ha, hb⟩ ↦
              hem3 (f z) (htr_ap 1 ▸ f.strictMono hz1) (htr_ap 2 ▸ f.strictMono hz2)
                ⟨htr_ap 3 ▸ (iso _ _).mpr ha, htr_ap 0 ▸ (iso _ _).mpr hb⟩
          refine ⟨by dsimp only; rw [h3142, h2413, hbox]; rfl, fun z hz1 hz2 ⟨ha, hb⟩ ↦ by
            simp only [htr_ap] at hz1 hz2 ha hb
            exact hem3 z hz1 hz2 ⟨ha.elim (hv30.trans ·) id, hb.elim id (·.trans hv30)⟩⟩
        · rcases (isMeshOccurrence_def _ _ _).mp hocc4 with ⟨hsub4, _⟩
          have hem4 := ((isMeshOccurrence_box22_iff (p := hookPerm2413) rfl (r₀ := 2) (r₁ := 0)
            (r₂ := 3) (r₃ := 1) (by decide) (by decide) (by decide) e₄).mp hocc4).2
          have hv03 := (isOrderIsomorphic_of_subpermAt_eq (p := hookPerm2413) e₄ hsub4
            (0 : Fin 4) (3 : Fin 4)).mpr (by decide)
          have h2413 := (hc2413 e_q).mpr (hsub_eq hsub4)
          have h31 : (q.perm (e_q 3)).val < (q.perm (e_q 1)).val := by
            simp only [Bool.and_eq_true, Nat.blt_eq, nthNat_permVals] at h2413; exact h2413.2
          have h3142 : (Nat.blt (nthNat (permVals q) (e_q 1).val)
              (nthNat (permVals q) (e_q 3).val) && Nat.blt (nthNat (permVals q) (e_q 3).val)
              (nthNat (permVals q) (e_q 0).val) && Nat.blt (nthNat (permVals q) (e_q 0).val)
              (nthNat (permVals q) (e_q 2).val)) = false := by
            simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Nat.blt_eq, nthNat_permVals]
            omega
          have hbox : box22Walk (e_q 1).val (e_q 2).val (nthNat (permVals q) (e_q 0).val)
              (nthNat (permVals q) (e_q 3).val) (permVals q) = false := by
            rw [nthNat_permVals, nthNat_permVals]
            exact box22Walk_permVals_eq_false (r₁ := 0) (r₂ := 3) fun z hz1 hz2 ⟨ha, hb⟩ ↦
              hem4 (f z) (htr_ap 1 ▸ f.strictMono hz1) (htr_ap 2 ▸ f.strictMono hz2)
                ⟨htr_ap 0 ▸ (iso _ _).mpr ha, htr_ap 3 ▸ (iso _ _).mpr hb⟩
          refine ⟨by dsimp only; rw [h3142, h2413, hbox]; rfl, fun z hz1 hz2 ⟨ha, hb⟩ ↦ by
            simp only [htr_ap] at hz1 hz2 ha hb
            exact hem4 z hz1 hz2 ⟨ha.elim id (hv03.trans ·), hb.elim (·.trans hv03) id⟩⟩
      rcases hex_box with ⟨hno_box, hem_comb⟩
      have he_inst := listAll_eq_true_iff.mp hcl2 _ hmem_e
      rw [list_map_finRange4] at he_inst
      dsimp only at he_inst; rw [hno_box, Bool.false_or, listAny_eq_true_iff] at he_inst
      rcases he_inst with ⟨t, ht_cand, hd_prop⟩
      rcases mem_listFilter.mp ht_cand with ⟨ht, hcand⟩
      rcases tuple_of_mem_incTuplesList ht with ⟨d, rfl⟩
      rw [list_map_finRange4] at hd_prop hcand
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hd_prop
      rcases hd_prop with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      rcases (Bool.or_eq_true _ _).mp hcand with hcand3 | hcand4
      · rcases (Bool.and_eq_true _ _).mp hcand3 with ⟨hd_m, hd_mk⟩
        have hd_sub := (subpermAt_trans_left d f hf_sub).trans ((hc3142 d).mp hd_m)
        simp only [nthNat_permVals] at hd_mk
        rcases hasMarkWalk_permVals_iff.mp hd_mk with ⟨s, hs_ne, hs_reg⟩
        have hocc' : IsMeshOccurrence π ⟨tableaux32MMP3.patt, tableaux32MMP3.shading⟩
            (d.trans f) :=
          (isMeshOccurrence_box22_iff (p := hookPerm3142) rfl (r₀ := 1) (r₁ := 3) (r₂ := 0)
            (r₃ := 2) (by decide) (by decide) (by decide) (d.trans f)).mpr
            ⟨hd_sub, shrinksBox22_empty_lift hf_sub h1 h2 h3 h4 h5 h6 hem_comb (Or.inl ⟨rfl, rfl⟩)⟩
        exact ⟨tableaux32MMP3, by simp [tableaux32MMPSet], containsMarkedMesh_of_witness
          tableaux32MMP3 (d.trans f) hocc'
          (reg := mkBoxFinset tableaux32MMP3.patt.len mmp3Coords) rfl (f s)
          (fun r h ↦ hs_ne r (f.injective h)) (mem_mkBoxFinset.mpr <|
            congrArg (fun b ↦ (b.1.val, b.2.val)) (gridBox_trans_apply d f hf_sub s) ▸
              mem_mkBoxFinset.mp hs_reg)⟩
      · rcases (Bool.and_eq_true _ _).mp hcand4 with ⟨hd_m, hd_mk⟩
        have hd_sub := (subpermAt_trans_left d f hf_sub).trans ((hc2413 d).mp hd_m)
        simp only [nthNat_permVals] at hd_mk
        rcases hasMarkWalk_permVals_iff.mp hd_mk with ⟨s, hs_ne, hs_reg⟩
        have hocc' : IsMeshOccurrence π ⟨tableaux32MMP4.patt, tableaux32MMP4.shading⟩
            (d.trans f) :=
          (isMeshOccurrence_box22_iff (p := hookPerm2413) rfl (r₀ := 2) (r₁ := 0) (r₂ := 3)
            (r₃ := 1) (by decide) (by decide) (by decide) (d.trans f)).mpr
            ⟨hd_sub, shrinksBox22_empty_lift hf_sub h1 h2 h3 h4 h5 h6 hem_comb (Or.inr ⟨rfl, rfl⟩)⟩
        exact ⟨tableaux32MMP4, by simp [tableaux32MMPSet], containsMarkedMesh_of_witness
          tableaux32MMP4 (d.trans f) hocc'
          (reg := mkBoxFinset tableaux32MMP4.patt.len mmp4Coords) rfl (f s)
          (fun r h ↦ hs_ne r (f.injective h)) (mem_mkBoxFinset.mpr <|
            congrArg (fun b ↦ (b.1.val, b.2.val)) (gridBox_trans_apply d f hf_sub s) ▸
              mem_mkBoxFinset.mp hs_reg)⟩
  rcases hmp with rfl | rfl | rfl | rfl
  · exact hmain e (Or.inl (Or.inl ((isMeshOccurrence_def _ _ _).mp he_occ).1))
  · exact hmain e (Or.inl (Or.inr ((isMeshOccurrence_def _ _ _).mp he_occ).1))
  · exact hmain e (Or.inr (Or.inl he_occ))
  · exact hmain e (Or.inr (Or.inr he_occ))

/-- Unconditional characterization of RSK `(3, 2)`-avoidance: for every
finite permutation `π`, the RSK tableaux of `π` avoid the shape `(3, 2)` if and only if `π` avoids
all four marked mesh patterns in `tableaux32MMPSet`. -/
theorem avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh (π : FinPerm) :
    AvoidsDiagramShape π youngShape32 ↔ ∀ mmp ∈ tableaux32MMPSet, AvoidsMarkedMesh π mmp := by
  rw [avoidsDiagramShape_youngShape32_iff_avoidsClassical_or_isHookShapedRSK]
  constructor
  · intro h mmp hmmp hc
    rcases stepB_of_containsMarkedMesh hmmp hc with ⟨h123, hnhook⟩
    exact h.elim (fun hav ↦ hav h123) (fun hhook ↦ hnhook hhook)
  · intro hav; by_contra hnot; push Not at hnot; rw [avoidsClassical_iff, not_not] at hnot
    rcases stepC_of_containsClassical_perm123 hnot.1 hnot.2 with ⟨mmp, hmmp, hc⟩
    exact hav mmp hmmp hc

/-- Set-level equality between `{π | AvoidsDiagramShape π youngShape32}` and the avoiders of
`tableaux32MMPSet`. -/
theorem setOf_avoidsDiagramShape_youngShape32_eq :
    {π : FinPerm | AvoidsDiagramShape π youngShape32} =
      {π : FinPerm | ∀ mmp ∈ tableaux32MMPSet, AvoidsMarkedMesh π mmp} := by
  ext π; exact avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh π

end Papers.arxiv_2411_17778
