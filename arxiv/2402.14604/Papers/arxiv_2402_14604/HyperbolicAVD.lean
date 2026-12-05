module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.ApproximateVoronoi
import Papers.arxiv_2402_14604.HyperbolicSpanner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Approximate Voronoi Diagram (`arXiv:2402.14604`, Section 8, Corollary `cor:nnh`)

This module lifts the discrete approximate Voronoi diagram (`DiscreteAVD`, Theorem `th:nn2`) to the
Poincaré half-space $\mathbb{H}^D$ via the additive-distortion embedding `embedToDisc` (Theorem
`th:embedmain`), proving **Corollary `cor:nnh`** (`hyperbolic_avd_corollary`, `main.tex:1233-1241`),
and provides unconditional non-degenerate joint-hypothesis witnesses in $\mathbb{H}^2$ and
$\mathbb{H}^3$ exercising all five main theorems of the paper.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-- **Hyperbolic Approximate Voronoi Diagram (`arXiv:2402.14604`, Corollary `cor:nnh`)**:
pairs the discrete AVD on `b(P) ⊆ 𝒟^D` with a sorted Z-order lookup table `(keysArr, ptsArr)`
mapping each embedded discrete point back to an original input point in `P ⊆ ℍ^D`. -/
structure HyperbolicAVD (D : ℕ) where
  /-- Underlying discrete AVD built on `embedToDisc '' P`. -/
  discAVD : DiscreteAVD D
  /-- Sorted array of unique embedded Z-order keys of `P`. -/
  keysArr : Array (ZOrderKey D)
  /-- Parallel array storing a preimage in `P` for each key in `keysArr`. -/
  ptsArr : Array (PoincareHalfSpace D)

/-- Total number of regions in the hyperbolic AVD partition of `ℍ^D`. -/
def HyperbolicAVD.regionCount {D : ℕ} (havd : HyperbolicAVD D) : ℕ :=
  havd.discAVD.regionCount

/-- The `idx`-th region of `havd` in `ℍ^D`, obtained by pulling back `discAVD.regionOf idx`
along the embedding `embedToDisc : PoincareHalfSpace D → DiscPoint D`. -/
noncomputable def HyperbolicAVD.regionOf {D : ℕ} (havd : HyperbolicAVD D)
    (idx : Fin havd.regionCount) : Set (PoincareHalfSpace D) :=
  { q : PoincareHalfSpace D | embedToDisc q ∈ havd.discAVD.regionOf idx }

/-- Looks up the stored preimage in `P` for a discrete representative `r` in
`≤ Nat.clog 2 (havd.keysArr.size + 1)` ticks. -/
def HyperbolicAVD.lookupPreimageM {D : ℕ} (havd : HyperbolicAVD D) (r : DiscPoint D) :
    TimeM ℕ (Option (PoincareHalfSpace D)) := do
  let oidx ← binarySearchIndexM havd.keysArr ⟨r⟩
  match oidx with
  | none => pure none
  | some idx => pure (if h : idx.1 < havd.ptsArr.size then some (havd.ptsArr[idx.1]'h) else none)

/-- The stored hyperbolic representative list of length `≤ 3^{D-1} + 2` for region `idx`. -/
def HyperbolicAVD.repsOf {D : ℕ} (havd : HyperbolicAVD D) (idx : Fin havd.regionCount) :
    List (PoincareHalfSpace D) :=
  (havd.discAVD.repsOf idx).filterMap fun r => (havd.lookupPreimageM r).ret

/-- Builds the hyperbolic approximate Voronoi diagram for a finite point set
`P : Finset (PoincareHalfSpace D)` in `2^{O(D)} n log n` Word-RAM ticks (`main.tex:1233-1241`). -/
noncomputable def buildHyperbolicAVDM {D : ℕ} (P : Finset (PoincareHalfSpace D)) :
    TimeM ℕ (HyperbolicAVD D) := do
  TimeM.tick P.card
  let rawKeys := P.toList.map fun p => (⟨embedToDisc p⟩ : ZOrderKey D)
  let sortedKeys ← TimeM.mergeSort rawKeys
  let dedupKeys ← dedupSortedM sortedKeys
  TimeM.tick dedupKeys.length
  let ptsList := dedupKeys.filterMap fun k => P.toList.find? fun p => decide (embedToDisc p = k.pt)
  let bP := P.image embedToDisc
  let discAVD ← buildDiscreteAVDM bP
  pure { discAVD := discAVD, keysArr := dedupKeys.toArray, ptsArr := ptsList.toArray }

/-- Answers an approximate near-neighbor query on `havd` for `q ∈ ℍ^D` in
`2^{O(D)} + O(log n)` ticks (`main.tex:1233-1241`). -/
noncomputable def queryHyperbolicAVDM {D : ℕ} (havd : HyperbolicAVD D) (q : PoincareHalfSpace D) :
    TimeM ℕ (Option (PoincareHalfSpace D)) := do
  TimeM.tick 1
  let or ← queryDiscreteAVDM havd.discAVD (embedToDisc q)
  match or with
  | none => pure none
  | some r => havd.lookupPreimageM r

private theorem filterMap_find_spec {D : ℕ} (P : Finset (PoincareHalfSpace D))
    (ks : List (ZOrderKey D)) (hmem : ∀ k ∈ ks, ∃ p ∈ P, embedToDisc p = k.pt) :
    let pts := ks.filterMap fun k => P.toList.find? fun p => decide (embedToDisc p = k.pt)
    pts.length = ks.length ∧
    ∀ i (hi : i < ks.length) (hi' : i < pts.length),
      pts[i]'hi' ∈ P ∧ embedToDisc (pts[i]'hi') = (ks[i]'hi).pt := by
  induction ks with
  | nil => exact ⟨rfl, fun i hi _ => by simp at hi⟩
  | cons k ks ih =>
    have h0 := hmem k (List.mem_cons_self ..)
    have hfind_some : ∃ p, (P.toList.find? fun p => decide (embedToDisc p = k.pt)) = some p := by
      obtain ⟨p₀, hp₀, heq⟩ := h0
      cases hf : P.toList.find? (fun p => decide (embedToDisc p = k.pt)) with
      | none =>
        have := List.find?_eq_none.mp hf p₀ (Finset.mem_toList.mpr hp₀)
        simp [heq] at this
      | some p => exact ⟨p, rfl⟩
    obtain ⟨p, hp_find⟩ := hfind_some
    have hp_mem : p ∈ P := Finset.mem_toList.mp (List.mem_of_find?_eq_some hp_find)
    have hp_emb : embedToDisc p = k.pt :=
      of_decide_eq_true (List.find?_some (p := fun q => decide (embedToDisc q = k.pt)) hp_find)
    have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    dsimp only at hih ⊢
    simp only [List.filterMap_cons, hp_find, List.length_cons]
    refine ⟨by omega, fun i hi hi' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact ⟨hp_mem, hp_emb⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hih.2 j (by omega) (by omega)

/-- **Corollary `cor:nnh` (`main.tex:1233-1241`)**:
For any `2 ≤ D` and any finite nonempty point set $P \subset \mathbb{H}^D$,
`buildHyperbolicAVDM P` constructs a hyperbolic approximate Voronoi diagram `havd : HyperbolicAVD D`
with:
1. at most $2^{5D + 5} |P| = 2^{O(D)} n$ regions partitioning all of $\mathbb{H}^D$,
2. at most $3^{D-1} + 2 = O(3^D)$ representatives per region, all belonging to $P$,
3. preprocessing time at most
   $2^{9D + 16} |P| (\lceil \log_2(|P|+1) \rceil + 1) = 2^{O(D)} n \log n$,
4. query time at most $2^{2D + 6} + 4 \lceil \log_2(|P|+1) \rceil + 1 = 2^{O(D)} + O(\log n)$,
5. every region's representatives achieve additive error at most $6 \ln D + 4 + 16 \ln 2 = O(\ln D)$
   for `hypDist`, and
6. `queryHyperbolicAVDM havd q` returns $r \in P$ with
   $d_{\mathbb{H}}(q, r) \le d_{\mathbb{H}}(q, p) + (6 \ln D + 4 + 16 \ln 2)$ for all $p \in P$. -/
theorem hyperbolic_avd_corollary {D : ℕ} (hD : 2 ≤ D)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) :
    let havd := (buildHyperbolicAVDM P).ret
    havd.regionCount ≤ 2 ^ (5 * D + 5) * P.card ∧
    (∀ idx : Fin havd.regionCount,
      (havd.repsOf idx).length ≤ 3 ^ (D - 1) + 2 ∧ ∀ r ∈ havd.repsOf idx, r ∈ P) ∧
    (buildHyperbolicAVDM P).time ≤ 2 ^ (9 * D + 16) * P.card * (Nat.clog 2 (P.card + 1) + 1) ∧
    (∀ q : PoincareHalfSpace D,
      (queryHyperbolicAVDM havd q).time ≤ 2 ^ (2 * D + 6) + 4 * Nat.clog 2 (P.card + 1) + 1) ∧
    (∀ q : PoincareHalfSpace D, ∃! idx : Fin havd.regionCount, q ∈ havd.regionOf idx) ∧
    (∀ (idx : Fin havd.regionCount) (q : PoincareHalfSpace D), q ∈ havd.regionOf idx →
      ∀ p ∈ P, ∃ r ∈ havd.repsOf idx,
        hypDist q r ≤ hypDist q p + (6 * Real.log D + (4 + 16 * Real.log 2))) ∧
    (∀ q : PoincareHalfSpace D, ∃ r ∈ P,
      (queryHyperbolicAVDM havd q).ret = some r ∧
      ∀ p ∈ P, hypDist q r ≤ hypDist q p + (6 * Real.log D + (4 + 16 * Real.log 2))) := by
  set bP := P.image embedToDisc
  have hbP_ne : bP.Nonempty := hP.image embedToDisc
  have hbP_card : bP.card ≤ P.card := Finset.card_image_le
  have hdisc := discrete_avd_theorem bP hbP_ne
  dsimp only at hdisc
  obtain ⟨hd_rc, hd_reps, hd_tm, hd_qtm, hd_part, hd_opt, hd_qcor⟩ := hdisc
  set rawKeys := P.toList.map fun p => (⟨embedToDisc p⟩ : ZOrderKey D)
  set sortedKeys := (TimeM.mergeSort rawKeys).ret
  set dedupKeys := (dedupSortedM sortedKeys).ret
  set ptsList := dedupKeys.filterMap fun k => P.toList.find? fun p => decide (embedToDisc p = k.pt)
  have hraw_len : rawKeys.length = P.card := by simp [rawKeys]
  have hsort_len : sortedKeys.length = P.card := by
    dsimp only [sortedKeys]; rw [TimeM.mergeSort_same_length, hraw_len]
  have hdedup_len : dedupKeys.length ≤ P.card :=
    (dedupSortedM_length_le sortedKeys).trans hsort_len.le
  have hdedup_strict : List.Pairwise (· < ·) dedupKeys :=
    dedupSortedM_strictly_sorted sortedKeys (TimeM.mergeSort_sorted rawKeys)
  have hdedup_mem : ∀ k : ZOrderKey D, k ∈ dedupKeys ↔ k.pt ∈ bP := by
    intro k
    rw [dedupSortedM_mem]
    have hperm := (TimeM.mergeSort_perm rawKeys).mem_iff (a := k)
    rw [hperm]
    simp only [rawKeys, bP, List.mem_map, Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpk⟩; exact ⟨p, hp, congrArg ZOrderKey.pt hpk⟩
    · rintro ⟨p, hp, hpk⟩
      refine ⟨p, hp, ?_⟩
      cases k; simp only [ZOrderKey.mk.injEq]; exact hpk
  have hfm := filterMap_find_spec P dedupKeys (fun k hk => by
    have := (hdedup_mem k).mp hk; rw [Finset.mem_image] at this; exact this)
  dsimp only at hfm
  have hpts_len : ptsList.length = dedupKeys.length := hfm.1
  have havd_eq : (buildHyperbolicAVDM P).ret =
      { discAVD := (buildDiscreteAVDM bP).ret
        keysArr := dedupKeys.toArray
        ptsArr := ptsList.toArray } := by
    unfold buildHyperbolicAVDM; simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
  dsimp only
  rw [havd_eq]
  set havd : HyperbolicAVD D :=
    { discAVD := (buildDiscreteAVDM bP).ret
      keysArr := dedupKeys.toArray
      ptsArr := ptsList.toArray }
  have hlookup_of_mem : ∀ r ∈ bP, ∃ p ∈ P,
      (havd.lookupPreimageM r).ret = some p ∧ embedToDisc p = r := by
    intro r hr
    have hk_in : (⟨r⟩ : ZOrderKey D) ∈ havd.keysArr.toList := by
      dsimp only [havd]; simpa using (hdedup_mem ⟨r⟩).mpr hr
    have hstrict : List.Pairwise (· < ·) havd.keysArr.toList := by
      dsimp only [havd]; simpa using hdedup_strict
    obtain ⟨idx, hidx_ret, hidx_get⟩ := binarySearchIndexM_some_of_mem havd.keysArr hstrict hk_in
    have hi_k : idx.1 < dedupKeys.length := by simpa [havd] using idx.2
    have hi_p : idx.1 < ptsList.length := by rw [hpts_len]; exact hi_k
    have hi_p' : idx.1 < havd.ptsArr.size := by simpa [havd] using hi_p
    have hspec_i := hfm.2 idx.1 hi_k hi_p
    have hkey_eq : (dedupKeys[idx.1]'hi_k).pt = r := by
      have : dedupKeys[idx.1]'hi_k = ⟨r⟩ := by simpa [havd] using hidx_get
      exact congrArg ZOrderKey.pt this
    refine ⟨ptsList[idx.1]'hi_p, hspec_i.1, ?_, hkey_eq ▸ hspec_i.2⟩
    unfold HyperbolicAVD.lookupPreimageM
    simp only [TimeM.ret_bind, hidx_ret, TimeM.ret_pure, hi_p', ↓reduceDIte]
    rfl
  have hlookup_mem_P : ∀ r p, (havd.lookupPreimageM r).ret = some p → p ∈ P := by
    intro r p hret
    unfold HyperbolicAVD.lookupPreimageM at hret
    simp only [TimeM.ret_bind] at hret
    cases hi : (binarySearchIndexM havd.keysArr ⟨r⟩).ret with
    | none => rw [hi] at hret; simp at hret
    | some idx =>
      rw [hi] at hret; simp only [TimeM.ret_pure] at hret
      split_ifs at hret with hlt
      simp only [Option.some.injEq] at hret
      have hi_k : idx.1 < dedupKeys.length := by simpa [havd] using idx.2
      have hi_p : idx.1 < ptsList.length := by simpa [havd] using hlt
      rw [← hret]
      exact (hfm.2 idx.1 hi_k hi_p).1
  have hlookup_time : ∀ r, (havd.lookupPreimageM r).time ≤ Nat.clog 2 (P.card + 1) := by
    intro r
    unfold HyperbolicAVD.lookupPreimageM
    simp only [TimeM.time_bind]
    have hbt := binarySearchIndexM_time havd.keysArr ⟨r⟩
    have hsz : havd.keysArr.size ≤ P.card := by dsimp only [havd]; simp [hdedup_len]
    have hcl : Nat.clog 2 (havd.keysArr.size + 1) ≤ Nat.clog 2 (P.card + 1) :=
      Nat.clog_mono_right 2 (by omega)
    cases (binarySearchIndexM havd.keysArr ⟨r⟩).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some idx => simp only [TimeM.time_pure]; omega
  have hdist_transfer : ∀ (q r p : PoincareHalfSpace D),
      d2 (embedToDisc q) (embedToDisc r) ≤ d2 (embedToDisc q) (embedToDisc p) →
      hypDist q r ≤ hypDist q p + (6 * Real.log D + (4 + 16 * Real.log 2)) := by
    intro q r p hd2
    have h1 := (abs_le.mp (embed_additive_distortion_explicit hD q r).2).2
    have h2 := (abs_le.mp (embed_additive_distortion_explicit hD q p).2).1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hd2_r : (d2 (embedToDisc q) (embedToDisc r) : ℝ) ≤
        (d2 (embedToDisc q) (embedToDisc p) : ℝ) := by exact_mod_cast hd2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hd_rc.trans (Nat.mul_le_mul_left _ hbP_card)
  · intro idx
    refine ⟨(List.length_filterMap_le _ _).trans (hd_reps idx).1, fun r hr => ?_⟩
    rw [HyperbolicAVD.repsOf, List.mem_filterMap] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact hlookup_mem_P b r hb
  · unfold buildHyperbolicAVDM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have htm_sort : (TimeM.mergeSort rawKeys).time ≤ P.card * Nat.clog 2 (P.card + 1) := by
      have hm := TimeM.mergeSort_time rawKeys
      rw [hraw_len] at hm
      exact hm.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.le_succ _)))
    have htm_dedup : (dedupSortedM sortedKeys).time ≤ P.card :=
      (dedupSortedM_time sortedKeys).trans hsort_len.le
    have htm_disc : (buildDiscreteAVDM bP).time ≤
        2 ^ (9 * D + 15) * P.card * (Nat.clog 2 (P.card + 1) + 1) :=
      hd_tm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbP_card)
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (show bP.card + 1 ≤ P.card + 1 by omega)) 1))
    have hpow : 2 ^ (9 * D + 16) = 2 * 2 ^ (9 * D + 15) := by
      rw [show 9 * D + 16 = (9 * D + 15) + 1 by omega, pow_succ]; ring
    have h1_le : 3 ≤ 2 ^ (9 * D + 15) := by
      have : 2 ^ 15 ≤ 2 ^ (9 * D + 15) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpre : P.card + (P.card * Nat.clog 2 (P.card + 1) + (P.card + P.card)) ≤
        3 * P.card * (Nat.clog 2 (P.card + 1) + 1) := by
      have : 3 * P.card * (Nat.clog 2 (P.card + 1) + 1) =
          3 * P.card + 3 * (P.card * Nat.clog 2 (P.card + 1)) := by ring
      omega
    have hpre2 : 3 * P.card * (Nat.clog 2 (P.card + 1) + 1) ≤
        2 ^ (9 * D + 15) * P.card * (Nat.clog 2 (P.card + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1_le)
    have hmul : 2 ^ (9 * D + 16) * P.card * (Nat.clog 2 (P.card + 1) + 1) =
        2 ^ (9 * D + 15) * P.card * (Nat.clog 2 (P.card + 1) + 1) +
        2 ^ (9 * D + 15) * P.card * (Nat.clog 2 (P.card + 1) + 1) := by rw [hpow]; ring
    change P.card + ((TimeM.mergeSort rawKeys).time +
      ((dedupSortedM sortedKeys).time + (dedupKeys.length + ((buildDiscreteAVDM bP).time + 0)))) ≤ _
    omega
  · intro q
    unfold queryHyperbolicAVDM
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hcl_bP : Nat.clog 2 (bP.card + 1) ≤ Nat.clog 2 (P.card + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have h1 : (queryDiscreteAVDM havd.discAVD (embedToDisc q)).time ≤
        2 ^ (2 * D + 6) + 3 * Nat.clog 2 (P.card + 1) :=
      (hd_qtm (embedToDisc q)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hcl_bP) _)
    cases (queryDiscreteAVDM havd.discAVD (embedToDisc q)).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some r => dsimp only; have h2 := hlookup_time r; omega
  · intro q
    exact hd_part (embedToDisc q)
  · intro idx q hq p hp
    obtain ⟨b, hb_mem, hb_le⟩ := hd_opt idx (embedToDisc q) hq (embedToDisc p)
      (Finset.mem_image_of_mem _ hp)
    obtain ⟨r, -, hr_ret, hr_emb⟩ := hlookup_of_mem b ((hd_reps idx).2 b hb_mem)
    refine ⟨r, List.mem_filterMap.mpr ⟨b, hb_mem, hr_ret⟩, ?_⟩
    exact hdist_transfer q r p (hr_emb.symm ▸ hb_le)
  · intro q
    obtain ⟨b, hb_bP, hq_ret, hb_opt, -⟩ := hd_qcor (embedToDisc q)
    obtain ⟨r, hrP, hr_ret, hr_emb⟩ := hlookup_of_mem b hb_bP
    refine ⟨r, hrP, ?_, fun p hp => hdist_transfer q r p
      (hr_emb.symm ▸ hb_opt (embedToDisc p) (Finset.mem_image_of_mem _ hp))⟩
    unfold queryHyperbolicAVDM
    simp only [TimeM.ret_bind]
    dsimp only [havd]
    rw [hq_ret]
    exact hr_ret

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`ℍ^2` and `ℍ^3`) -/

private noncomputable def witnessPt (D : ℕ) (x z : ℝ) (hz : 0 < z) : PoincareHalfSpace D :=
  { horiz := WithLp.toLp 2 (fun _ => x), vert := z, vert_pos := hz }

private noncomputable def witnessFinset (D : ℕ) : Finset (PoincareHalfSpace D) := by
  classical
  exact { witnessPt D 0 1 (by positivity),
          witnessPt D 1 2 (by positivity),
          witnessPt D (-1) 4 (by positivity) }

private theorem witnessFinset_card (D : ℕ) : (witnessFinset D).card = 3 := by
  classical
  have h12 : witnessPt D 0 1 (by positivity) ≠ witnessPt D 1 2 (by positivity) := fun h => by
    have := congrArg PoincareHalfSpace.vert h; norm_num [witnessPt] at this
  have h13 : witnessPt D 0 1 (by positivity) ≠ witnessPt D (-1) 4 (by positivity) := fun h => by
    have := congrArg PoincareHalfSpace.vert h; norm_num [witnessPt] at this
  have h23 : witnessPt D 1 2 (by positivity) ≠ witnessPt D (-1) 4 (by positivity) := fun h => by
    have := congrArg PoincareHalfSpace.vert h; norm_num [witnessPt] at this
  unfold witnessFinset
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- Unconditional non-degenerate witness in `ℍ^2` (`|P| = 3`) simultaneously exercising
Theorems `th:spanner_d1`, `cor:embed`, `th:spannerH2`, `th:nn2`, and `cor:nnh`. -/
example :
    ∃ (P : Finset (PoincareHalfSpace 2)),
      P.card = 3 ∧
      (∃ (hP : P.Nonempty),
        (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.edges.card ≤
          500 * 2 ^ (5 * 2) * (P.image embedToDisc).card ∧
        (buildHyperbolicGraphMetricM P hP).ret.edges.card ≤
          500 * 2 ^ (5 * 2) * P.card ∧
        (buildHyperbolicSpannerM 2 P hP).ret.edges.card ≤
          10 ^ 7 * 2 ^ (11 * 2) * P.card * rowInverseAckermann 2 P.card ∧
        (buildDiscreteAVDM (P.image embedToDisc)).ret.regionCount ≤
          2 ^ (5 * 2 + 5) * (P.image embedToDisc).card ∧
        (buildHyperbolicAVDM P).ret.regionCount ≤ 2 ^ (5 * 2 + 5) * P.card) := by
  have hne : (witnessFinset 2).Nonempty := Finset.card_pos.mp (by rw [witnessFinset_card]; omega)
  have hsp := discrete_two_additive_spanner ((witnessFinset 2).image embedToDisc) (hne.image _)
  have hemb := hyperbolic_graph_metric_embedding (by omega : 2 ≤ 2) (witnessFinset 2) hne
  have hhs := hyperbolic_additive_spanner (by omega : 2 ≤ 2) 2 (by omega : 1 ≤ 2)
    (witnessFinset 2) hne
  have hdavd := discrete_avd_theorem ((witnessFinset 2).image embedToDisc) (hne.image _)
  have havd := hyperbolic_avd_corollary (by omega : 2 ≤ 2) (witnessFinset 2) hne
  exact ⟨witnessFinset 2, witnessFinset_card 2, hne, hsp.2.1, hemb.2.1, hhs.2.1, hdavd.1, havd.1⟩

/-- Unconditional non-degenerate witness in `ℍ^3` (`|P| = 3`) exercising `th:spannerH2` and
`cor:nnh`. -/
example :
    ∃ (P : Finset (PoincareHalfSpace 3)),
      P.card = 3 ∧
      (∃ (hP : P.Nonempty),
        (buildHyperbolicSpannerM 3 P hP).ret.edges.card ≤
          10 ^ 7 * 2 ^ (11 * 3) * P.card * rowInverseAckermann 3 P.card ∧
        (buildHyperbolicAVDM P).ret.regionCount ≤ 2 ^ (5 * 3 + 5) * P.card ∧
        ∀ q : PoincareHalfSpace 3, ∃ r ∈ P,
          (queryHyperbolicAVDM (buildHyperbolicAVDM P).ret q).ret = some r ∧
          ∀ p ∈ P, hypDist q r ≤ hypDist q p + (6 * Real.log 3 + (4 + 16 * Real.log 2))) := by
  have hne : (witnessFinset 3).Nonempty := Finset.card_pos.mp (by rw [witnessFinset_card]; omega)
  have hhs := hyperbolic_additive_spanner (by omega : 2 ≤ 3) 3 (by omega : 1 ≤ 3)
    (witnessFinset 3) hne
  have havd := hyperbolic_avd_corollary (by omega : 2 ≤ 3) (witnessFinset 3) hne
  exact ⟨witnessFinset 3, witnessFinset_card 3, hne, hhs.2.1, havd.1, havd.2.2.2.2.2.2⟩

end Papers.arxiv_2402_14604
