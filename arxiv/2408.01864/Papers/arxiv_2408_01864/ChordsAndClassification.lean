module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_01864.ParabolasAndChords
public import Papers.arxiv_2408_01864.AreaAndPerimeter

/-!
# Sphere Cardinality and Diameter at $r = 6$

This module formalizes the explicit $r = 6$ sphere cardinality and parabolic-taxicab diameter
from Cristian Cobeli, Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a
translation invariant involutive field* (`arXiv:2408.01864`, Section 2.2.2):
$|\partial\mathscr{B}_{\mathrm{pc}}(O, 6)| = 86$ and
$\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, 6)) = 10$, proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».parabolicSphere_origin_six_card`:
  $|\partial\mathscr{B}_{\mathrm{pc}}(O, 6)| = 86$.
- `Papers.«arxiv-2408.01864».parabolicSetDiam_parabolicSphere_origin_six`:
  $\mathrm{diam}(\partial\mathscr{B}_{\mathrm{pc}}(O, 6)) = 10$.

## Source correspondence
- `arXiv:2408.01864`, Section 2.2.2 ($r = 6$ sphere cardinality and diameter).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section ChordsExampleSix

private def memListTR (x : ℤ × ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | y :: ys =>
    match decide (x = y) with
    | true => true
    | false => memListTR x ys

private lemma memListTR_iff (x : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    memListTR x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memListTR]
  | cons y ys ih =>
    simp only [memListTR, List.mem_cons]
    by_cases hxy : x = y <;> simp [hxy, ih]

/-- The six neighbors of a point in the parabolic-taxicab graph. -/
def parabolicNeighborsList (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [parabolicLeft p, parabolicRight p, taxicabEast p, taxicabWest p, taxicabNorth p, taxicabSouth p]

lemma mem_parabolicNeighborsList_iff {p q : ℤ × ℤ} :
    q ∈ parabolicNeighborsList p ↔ parabolicTaxicabGraph.Adj p q := by
  simp only [parabolicNeighborsList, List.mem_cons, List.not_mem_nil, or_false,
    parabolicTaxicabGraph_adj]

private def addUniqueTR (qs : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ)) :
    List (ℤ × ℤ) × List (ℤ × ℤ) :=
  match qs with
  | [] => (vis, front)
  | q :: rest =>
    match memListTR q vis with
    | true => addUniqueTR rest vis front
    | false => addUniqueTR rest (q :: vis) (q :: front)

private lemma addUniqueTR_spec (qs : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ)) :
    let res := addUniqueTR qs vis front
    (∀ q, q ∈ res.1 ↔ q ∈ vis ∨ q ∈ qs) ∧
    (∀ q, q ∈ res.2 ↔ q ∈ front ∨ (q ∉ vis ∧ q ∈ qs)) := by
  induction qs generalizing vis front with
  | nil =>
    exact ⟨fun q ↦ by simp [addUniqueTR], fun q ↦ by simp [addUniqueTR]⟩
  | cons z zs ih =>
    simp only [addUniqueTR]
    split
    · rename_i hmem
      rw [memListTR_iff] at hmem
      obtain ⟨ih1, ih2⟩ := ih vis front
      refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
      · rw [ih1, List.mem_cons]
        constructor
        · rintro (hv | hzs)
          · exact Or.inl hv
          · exact Or.inr (Or.inr hzs)
        · rintro (hv | rfl | hzs)
          · exact Or.inl hv
          · exact Or.inl hmem
          · exact Or.inr hzs
      · rw [ih2, List.mem_cons]
        constructor
        · rintro (hf | ⟨hnv, hzs⟩)
          · exact Or.inl hf
          · exact Or.inr ⟨hnv, Or.inr hzs⟩
        · rintro (hf | ⟨hnv, rfl | hzs⟩)
          · exact Or.inl hf
          · exact absurd hmem hnv
          · exact Or.inr ⟨hnv, hzs⟩
    · rename_i hmem
      have hnot : z ∉ vis := by
        intro hz
        rw [← memListTR_iff] at hz
        simp [hz] at hmem
      obtain ⟨ih1, ih2⟩ := ih (z :: vis) (z :: front)
      refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
      · rw [ih1, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hv) | hzs)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hv
          · exact Or.inr (Or.inr hzs)
        · rintro (hv | rfl | hzs)
          · exact Or.inl (Or.inr hv)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hzs
      · rw [ih2, List.mem_cons, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hf) | ⟨hnv, hzs⟩)
          · exact Or.inr ⟨hnot, Or.inl rfl⟩
          · exact Or.inl hf
          · exact Or.inr ⟨fun hv ↦ hnv (Or.inr hv), Or.inr hzs⟩
        · rintro (hf | ⟨hnv, rfl | hzs⟩)
          · exact Or.inl (Or.inr hf)
          · exact Or.inl (Or.inl rfl)
          · by_cases hqz : q = z
            · exact Or.inl (Or.inl hqz)
            · exact Or.inr ⟨fun h ↦ h.elim hqz hnv, hzs⟩

private def addUniqueCPS {α : Type} (qs : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ))
    (k : List (ℤ × ℤ) → List (ℤ × ℤ) → α) : α :=
  match qs with
  | [] => k vis front
  | q :: rest =>
    match memListTR q vis with
    | true => addUniqueCPS rest vis front k
    | false => addUniqueCPS rest (q :: vis) (q :: front) k

private lemma addUniqueCPS_eq {α : Type} (qs : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ))
    (k : List (ℤ × ℤ) → List (ℤ × ℤ) → α) :
    addUniqueCPS qs vis front k =
      let res := addUniqueTR qs vis front
      k res.1 res.2 := by
  induction qs generalizing vis front with
  | nil => rfl
  | cons q rest ih =>
    simp only [addUniqueCPS, addUniqueTR]
    cases memListTR q vis <;> exact ih _ _

private def expandLayerTR (ys : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ)) :
    List (ℤ × ℤ) × List (ℤ × ℤ) :=
  match ys with
  | [] => (vis, front)
  | y :: rest =>
    addUniqueCPS (parabolicNeighborsList y) vis front fun vis' front' ↦
      expandLayerTR rest vis' front'

private lemma expandLayerTR_spec (ys : List (ℤ × ℤ)) (vis front : List (ℤ × ℤ)) :
    let res := expandLayerTR ys vis front
    (∀ q, q ∈ res.1 ↔ q ∈ vis ∨ ∃ y ∈ ys, parabolicTaxicabGraph.Adj y q) ∧
    (∀ q, q ∈ res.2 ↔ q ∈ front ∨ (q ∉ vis ∧ ∃ y ∈ ys, parabolicTaxicabGraph.Adj y q)) := by
  induction ys generalizing vis front with
  | nil =>
    exact ⟨fun q ↦ by simp [expandLayerTR], fun q ↦ by simp [expandLayerTR]⟩
  | cons y rest ih =>
    simp only [expandLayerTR, addUniqueCPS_eq]
    obtain ⟨hs1, hs2⟩ := addUniqueTR_spec (parabolicNeighborsList y) vis front
    set step := addUniqueTR (parabolicNeighborsList y) vis front
    obtain ⟨ih1, ih2⟩ := ih step.1 step.2
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [ih1, hs1]
      simp only [mem_parabolicNeighborsList_iff, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((hv | hadj) | hex)
        · exact Or.inl hv
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr hex)
      · rintro (hv | hadj | hex)
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr hadj)
        · exact Or.inr hex
    · rw [ih2, hs2]
      simp only [mem_parabolicNeighborsList_iff, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((hf | ⟨hnv, hadj⟩) | ⟨hns, hex⟩)
        · exact Or.inl hf
        · exact Or.inr ⟨hnv, Or.inl hadj⟩
        · have hnv : q ∉ vis := fun hv ↦ hns ((hs1 q).mpr (Or.inl hv))
          exact Or.inr ⟨hnv, Or.inr hex⟩
      · rintro (hf | ⟨hnv, hadj | hex⟩)
        · exact Or.inl (Or.inl hf)
        · exact Or.inl (Or.inr ⟨hnv, hadj⟩)
        · by_cases hadj : parabolicTaxicabGraph.Adj y q
          · exact Or.inl (Or.inr ⟨hnv, hadj⟩)
          · have hns : q ∉ step.1 := by
              rw [hs1, mem_parabolicNeighborsList_iff]
              rintro (hv | h)
              · exact hnv hv
              · exact hadj h
            exact Or.inr ⟨hns, hex⟩

private def ballLayers (c : ℤ × ℤ) : ℕ → List (ℤ × ℤ) × List (ℤ × ℤ)
  | 0 => ([c], [c])
  | n + 1 =>
    let st := ballLayers c n
    expandLayerTR st.2 st.1 []

private lemma ballLayers_spec (c : ℤ × ℤ) (n : ℕ) :
    (∀ q, q ∈ (ballLayers c n).1 ↔ q ∈ parabolicBallFinset c n) ∧
    (∀ q, q ∈ (ballLayers c n).2 ↔ q ∈ parabolicBallFinset c n ∧
      ∀ k < n, q ∉ parabolicBallFinset c k) := by
  induction n with
  | zero =>
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · simp [ballLayers, parabolicBallFinset_zero]
    · simp [ballLayers, parabolicBallFinset_zero]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [ballLayers]
    obtain ⟨he1, he2⟩ := expandLayerTR_spec (ballLayers c n).2 (ballLayers c n).1 []
    have hball_succ :
        ∀ q, q ∈ parabolicBallFinset c (n + 1) ↔
          q ∈ parabolicBallFinset c n ∨
            ∃ y ∈ (ballLayers c n).2, parabolicTaxicabGraph.Adj y q := by
      intro q
      rw [parabolicBallFinset_succ, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (hqn | ⟨y, hy, hadj⟩)
        · exact Or.inl hqn
        · rw [mem_parabolicNeighbors_iff] at hadj
          by_cases hqn : q ∈ parabolicBallFinset c n
          · exact Or.inl hqn
          · have hy_not_lt : ∀ k < n, y ∉ parabolicBallFinset c k := by
              intro k hk hyk
              rw [← Finset.mem_coe, coe_parabolicBallFinset, mem_parabolicBall_iff] at hyk
              have h1 := parabolicTaxicabDist_eq_one_iff_adj.mpr hadj
              have htri := parabolicTaxicabDist_triangle c y q
              have hq_in : q ∈ parabolicBallFinset c n := by
                rw [← Finset.mem_coe, coe_parabolicBallFinset, mem_parabolicBall_iff]
                omega
              exact hqn hq_in
            exact Or.inr ⟨y, (ih2 y).mpr ⟨hy, hy_not_lt⟩, hadj⟩
      · rintro (hqn | ⟨y, hy, hadj⟩)
        · exact Or.inl hqn
        · exact Or.inr ⟨y, ((ih2 y).mp hy).1, mem_parabolicNeighbors_iff.mpr hadj⟩
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [he1, ih1, hball_succ]
    · rw [he2]
      simp only [List.not_mem_nil, false_or, ih1]
      rw [hball_succ]
      constructor
      · rintro ⟨hqn, hex⟩
        refine ⟨Or.inr hex, fun k hk hqk ↦ hqn ?_⟩
        rw [← Finset.mem_coe, coe_parabolicBallFinset, mem_parabolicBall_iff] at hqk ⊢
        omega
      · rintro ⟨hqn | hex, hnot_lt⟩
        · exact absurd hqn (hnot_lt n (Nat.lt_succ_self n))
        · exact ⟨hnot_lt n (Nat.lt_succ_self n), hex⟩

lemma exists_dist_eq_of_dist_eq_succ_aux {c q : ℤ × ℤ} {n : ℕ}
    (hq : parabolicTaxicabDist c q = n + 1) :
    ∃ p : ℤ × ℤ, parabolicTaxicabDist c p = n ∧ parabolicTaxicabGraph.Adj p q := by
  rw [parabolicTaxicabDist_eq_graph_dist] at hq
  obtain ⟨w, hw⟩ := (connected_parabolicTaxicabGraph c q).exists_walk_length_eq_dist
  rw [hq] at hw
  have hrev_len : w.reverse.length = n + 1 := by
    simpa [SimpleGraph.Walk.length_reverse] using hw
  cases hrev : w.reverse with
  | nil =>
    rw [hrev] at hrev_len
    simp at hrev_len
  | @cons _ p _ hadj rest =>
    rw [hrev] at hrev_len
    simp only [SimpleGraph.Walk.length_cons] at hrev_len
    have hlen : rest.length = n := by omega
    have hle : parabolicTaxicabDist c p ≤ n := by
      rw [parabolicTaxicabDist_eq_graph_dist, ← hlen]
      simpa [SimpleGraph.Walk.length_reverse] using SimpleGraph.dist_le rest.reverse
    have hadj' : parabolicTaxicabGraph.Adj p q := hadj.symm
    have htri : parabolicTaxicabDist c q ≤ parabolicTaxicabDist c p + 1 := by
      have h1 : parabolicTaxicabDist p q = 1 := parabolicTaxicabDist_eq_one_iff_adj.mpr hadj'
      simpa [h1] using parabolicTaxicabDist_triangle c p q
    rw [parabolicTaxicabDist_eq_graph_dist, hq] at htri
    exact ⟨p, by omega, hadj'⟩

lemma exists_midpoint_of_dist_le_add {p q : ℤ × ℤ} {a b : ℕ}
    (hle : parabolicTaxicabDist p q ≤ a + b) :
    ∃ z : ℤ × ℤ, parabolicTaxicabDist p z ≤ a ∧ parabolicTaxicabDist q z ≤ b := by
  by_cases hla : parabolicTaxicabDist p q ≤ a
  · exact ⟨q, hla, by simp⟩
  · by_cases hlb : parabolicTaxicabDist p q ≤ b
    · have hsym : parabolicTaxicabDist q p = parabolicTaxicabDist p q := by
        rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_comm,
          ← parabolicTaxicabDist_eq_graph_dist]
      exact ⟨p, by simp, by omega⟩
    · have hstep :
          ∀ k ≤ parabolicTaxicabDist p q,
            ∃ z : ℤ × ℤ, parabolicTaxicabDist p z = parabolicTaxicabDist p q - k ∧
              parabolicTaxicabDist q z = k := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨q, by simp, by simp⟩
        | succ k ih =>
          intro hk
          obtain ⟨z', hz'1, hz'2⟩ := ih (by omega)
          set d' : ℕ := parabolicTaxicabDist p z' - 1
          have hd' : parabolicTaxicabDist p z' = d' + 1 := by omega
          obtain ⟨z, hz1, hadj⟩ := exists_dist_eq_of_dist_eq_succ_aux hd'
          have htri1 : parabolicTaxicabDist q z ≤ parabolicTaxicabDist q z' + 1 := by
            have h1 : parabolicTaxicabDist z' z = 1 :=
              parabolicTaxicabDist_eq_one_iff_adj.mpr hadj.symm
            simpa [h1] using parabolicTaxicabDist_triangle q z' z
          have htri2 :
              parabolicTaxicabDist p q ≤ parabolicTaxicabDist p z + parabolicTaxicabDist z q :=
            parabolicTaxicabDist_triangle p z q
          have hsym : parabolicTaxicabDist z q = parabolicTaxicabDist q z := by
            rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_comm,
              ← parabolicTaxicabDist_eq_graph_dist]
          exact ⟨z, by omega, by omega⟩
      obtain ⟨z, hz1, hz2⟩ := hstep b (by omega)
      exact ⟨z, by omega, by omega⟩

private lemma exists_midpoint_of_dist_le_two_mul {p q : ℤ × ℤ} {m : ℕ}
    (hle : parabolicTaxicabDist p q ≤ 2 * m) :
    ∃ z : ℤ × ℤ, parabolicTaxicabDist p z ≤ m ∧ parabolicTaxicabDist q z ≤ m :=
  exists_midpoint_of_dist_le_add (by omega)

private def anyTR {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
    match p x with
    | true => true
    | false => anyTR p xs

private lemma anyTR_eq_any {α : Type} (p : α → Bool) (l : List α) :
    anyTR p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyTR, List.any_cons]
    cases p x <;> simp [ih]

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

private def countFilterTR {α : Type} (p : α → Bool) (acc : ℕ) : List α → ℕ
  | [] => acc
  | x :: xs =>
    match p x with
    | true => countFilterTR p (acc + 1) xs
    | false => countFilterTR p acc xs

private lemma countFilterTR_eq {α : Type} (p : α → Bool) (acc : ℕ) (l : List α) :
    countFilterTR p acc l = acc + (l.filter p).length := by
  induction l generalizing acc with
  | nil => simp [countFilterTR]
  | cons x xs ih =>
    simp only [countFilterTR, List.filter_cons]
    cases hpx : p x
    · simp [ih]
    · simp only [↓reduceIte, List.length_cons]
      rw [ih]
      omega

private abbrev Row4 := List (ℤ × ℤ) × List (ℤ × ℤ) × List (ℤ × ℤ) × List (ℤ × ℤ)
private abbrev BucketedLayer := Row4 × Row4 × Row4 × Row4

private def emptyRow4 : Row4 := ([], [], [], [])
private def emptyBucketedLayer : BucketedLayer := (emptyRow4, emptyRow4, emptyRow4, emptyRow4)

private def insertRow4 (x : ℤ × ℤ) (r : Row4) : Row4 :=
  if x.2 % 4 = 0 then (x :: r.1, r.2.1, r.2.2.1, r.2.2.2)
  else if x.2 % 4 = 1 then (r.1, x :: r.2.1, r.2.2.1, r.2.2.2)
  else if x.2 % 4 = 2 then (r.1, r.2.1, x :: r.2.2.1, r.2.2.2)
  else (r.1, r.2.1, r.2.2.1, x :: r.2.2.2)

private def partitionBucketsTR : List (ℤ × ℤ) → BucketedLayer → BucketedLayer
  | [], acc => acc
  | x :: xs, acc =>
    if x.1 % 4 = 0 then
      partitionBucketsTR xs (insertRow4 x acc.1, acc.2.1, acc.2.2.1, acc.2.2.2)
    else if x.1 % 4 = 1 then
      partitionBucketsTR xs (acc.1, insertRow4 x acc.2.1, acc.2.2.1, acc.2.2.2)
    else if x.1 % 4 = 2 then
      partitionBucketsTR xs (acc.1, acc.2.1, insertRow4 x acc.2.2.1, acc.2.2.2)
    else partitionBucketsTR xs (acc.1, acc.2.1, acc.2.2.1, insertRow4 x acc.2.2.2)

private def getRow4 (r : Row4) (y : ℤ) : List (ℤ × ℤ) :=
  if y % 4 = 0 then r.1
  else if y % 4 = 1 then r.2.1
  else if y % 4 = 2 then r.2.2.1
  else r.2.2.2

private def getBucket (b : BucketedLayer) (z : ℤ × ℤ) : List (ℤ × ℤ) :=
  if z.1 % 4 = 0 then getRow4 b.1 z.2
  else if z.1 % 4 = 1 then getRow4 b.2.1 z.2
  else if z.1 % 4 = 2 then getRow4 b.2.2.1 z.2
  else getRow4 b.2.2.2 z.2

private lemma mem_getRow4_insertRow4 (x z : ℤ × ℤ) (r : Row4) :
    z ∈ getRow4 (insertRow4 x r) z.2 ↔ z = x ∨ z ∈ getRow4 r z.2 := by
  by_cases hzx : z = x
  · subst hzx
    dsimp only [insertRow4, getRow4]
    split_ifs <;> simp
  · dsimp only [insertRow4, getRow4]
    have hneq : ∀ l : List (ℤ × ℤ), (z ∈ x :: l) ↔ z ∈ l := fun l ↦ by
      simp [hzx]
    split_ifs <;> simp [hzx]

private lemma mem_getBucket_partitionBucketsTR (l : List (ℤ × ℤ)) (acc : BucketedLayer)
    (z : ℤ × ℤ) :
    z ∈ getBucket (partitionBucketsTR l acc) z ↔ z ∈ l ∨ z ∈ getBucket acc z := by
  induction l generalizing acc with
  | nil => simp [partitionBucketsTR]
  | cons x xs ih =>
    simp only [partitionBucketsTR, List.mem_cons]
    have hstep (acc' : BucketedLayer) :
        (∀ y, y ∈ getBucket acc' y ↔ (y = x ∨ y ∈ getBucket acc y)) →
        (z ∈ getBucket (partitionBucketsTR xs acc') z ↔
          (z = x ∨ z ∈ xs) ∨ z ∈ getBucket acc z) := by
      intro hacc'
      rw [ih, hacc']
      tauto
    split_ifs <;>
    · apply hstep
      intro y
      by_cases hy : y = x
      · subst hy
        dsimp only [getBucket]
        split_ifs; simp [mem_getRow4_insertRow4]
      · dsimp only [getBucket]
        split_ifs <;> simp [mem_getRow4_insertRow4, hy]

private def allElemsRow4 (r : Row4) : List (ℤ × ℤ) :=
  r.1 ++ r.2.1 ++ r.2.2.1 ++ r.2.2.2

private def allElemsBucketed (b : BucketedLayer) : List (ℤ × ℤ) :=
  allElemsRow4 b.1 ++ allElemsRow4 b.2.1 ++ allElemsRow4 b.2.2.1 ++ allElemsRow4 b.2.2.2

private lemma mem_allElemsRow4_insertRow4 (x z : ℤ × ℤ) (r : Row4) :
    z ∈ allElemsRow4 (insertRow4 x r) ↔ z = x ∨ z ∈ allElemsRow4 r := by
  dsimp only [insertRow4, allElemsRow4]
  split_ifs <;> simp [List.mem_append, List.mem_cons] <;> tauto

private lemma mem_allElemsBucketed_partitionBucketsTR
    (l : List (ℤ × ℤ)) (acc : BucketedLayer) (z : ℤ × ℤ) :
    z ∈ allElemsBucketed (partitionBucketsTR l acc) ↔ z ∈ l ∨ z ∈ allElemsBucketed acc := by
  induction l generalizing acc with
  | nil => simp [partitionBucketsTR]
  | cons x xs ih =>
    simp only [partitionBucketsTR, List.mem_cons]
    split_ifs <;> rw [ih] <;>
      simp only [allElemsBucketed, List.mem_append, mem_allElemsRow4_insertRow4] <;> tauto

private def sortedBallLayer (c : ℤ × ℤ) (m : ℕ) : BucketedLayer :=
  partitionBucketsTR (ballLayers c m).1 emptyBucketedLayer

private def bucketPairIntersect (l1 l2 : List (ℤ × ℤ)) : Bool :=
  anyTR (fun z ↦ memListTR z l2) l1

private lemma bucketPairIntersect_eq_true_iff (l1 l2 : List (ℤ × ℤ)) :
    bucketPairIntersect l1 l2 = true ↔ ∃ z, z ∈ l1 ∧ z ∈ l2 := by
  simp [bucketPairIntersect, anyTR_eq_any, memListTR_iff]

private def row4Intersect (r1 r2 : Row4) : Bool :=
  bucketPairIntersect r1.1 r2.1 ||
  bucketPairIntersect r1.2.1 r2.2.1 ||
  bucketPairIntersect r1.2.2.1 r2.2.2.1 ||
  bucketPairIntersect r1.2.2.2 r2.2.2.2

private lemma row4Intersect_eq_true_iff (r1 r2 : Row4) :
    row4Intersect r1 r2 = true ↔
      (∃ z, z ∈ r1.1 ∧ z ∈ r2.1) ∨ (∃ z, z ∈ r1.2.1 ∧ z ∈ r2.2.1) ∨
      (∃ z, z ∈ r1.2.2.1 ∧ z ∈ r2.2.2.1) ∨ (∃ z, z ∈ r1.2.2.2 ∧ z ∈ r2.2.2.2) := by
  simp only [row4Intersect, Bool.or_eq_true, bucketPairIntersect_eq_true_iff, or_assoc]

private def sortedListsIntersect (l1 l2 : BucketedLayer) : Bool :=
  row4Intersect l1.1 l2.1 ||
  row4Intersect l1.2.1 l2.2.1 ||
  row4Intersect l1.2.2.1 l2.2.2.1 ||
  row4Intersect l1.2.2.2 l2.2.2.2

private lemma row4Intersect_of_getRow4 {r1 r2 : Row4} {y z : ℤ × ℤ}
    (h1 : z ∈ getRow4 r1 y.2) (h2 : z ∈ getRow4 r2 y.2) : row4Intersect r1 r2 = true := by
  rw [row4Intersect_eq_true_iff]
  dsimp only [getRow4] at h1 h2
  split_ifs at h1 h2
  · exact Or.inl ⟨z, h1, h2⟩
  · exact Or.inr (Or.inl ⟨z, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨z, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z, h1, h2⟩))

private lemma row4Intersect_imp_allElems {r1 r2 : Row4} (h : row4Intersect r1 r2 = true) :
    ∃ z, z ∈ allElemsRow4 r1 ∧ z ∈ allElemsRow4 r2 := by
  rw [row4Intersect_eq_true_iff] at h
  rcases h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩ <;>
    exact ⟨z, by simp [allElemsRow4, h1], by simp [allElemsRow4, h2]⟩

private lemma sortedListsIntersect_eq_true_iff (l1 l2 : List (ℤ × ℤ)) :
    sortedListsIntersect (partitionBucketsTR l1 emptyBucketedLayer)
      (partitionBucketsTR l2 emptyBucketedLayer) = true ↔ ∃ z, z ∈ l1 ∧ z ∈ l2 := by
  set b1 := partitionBucketsTR l1 emptyBucketedLayer
  set b2 := partitionBucketsTR l2 emptyBucketedLayer
  constructor
  · intro h
    simp only [sortedListsIntersect, Bool.or_eq_true] at h
    have hex : ∃ z, z ∈ allElemsBucketed b1 ∧ z ∈ allElemsBucketed b2 := by
      rcases h with ((h | h) | h) | h
      · obtain ⟨z, h1, h2⟩ := row4Intersect_imp_allElems h
        exact ⟨z, by simp [allElemsBucketed, h1], by simp [allElemsBucketed, h2]⟩
      · obtain ⟨z, h1, h2⟩ := row4Intersect_imp_allElems h
        exact ⟨z, by simp [allElemsBucketed, h1], by simp [allElemsBucketed, h2]⟩
      · obtain ⟨z, h1, h2⟩ := row4Intersect_imp_allElems h
        exact ⟨z, by simp [allElemsBucketed, h1], by simp [allElemsBucketed, h2]⟩
      · obtain ⟨z, h1, h2⟩ := row4Intersect_imp_allElems h
        exact ⟨z, by simp [allElemsBucketed, h1], by simp [allElemsBucketed, h2]⟩
    rcases hex with ⟨z, h1, h2⟩
    rw [mem_allElemsBucketed_partitionBucketsTR] at h1 h2
    simp only [allElemsBucketed, allElemsRow4, emptyBucketedLayer, emptyRow4, List.append_nil,
      List.not_mem_nil, or_false] at h1 h2
    exact ⟨z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩
    have hb1 : z ∈ getBucket b1 z := by
      rw [mem_getBucket_partitionBucketsTR]
      exact Or.inl h1
    have hb2 : z ∈ getBucket b2 z := by
      rw [mem_getBucket_partitionBucketsTR]
      exact Or.inl h2
    dsimp only [getBucket] at hb1 hb2
    simp only [sortedListsIntersect, Bool.or_eq_true]
    split_ifs at hb1 hb2
    · exact Or.inl (Or.inl (Or.inl (row4Intersect_of_getRow4 hb1 hb2)))
    · exact Or.inl (Or.inl (Or.inr (row4Intersect_of_getRow4 hb1 hb2)))
    · exact Or.inl (Or.inr (row4Intersect_of_getRow4 hb1 hb2))
    · exact Or.inr (row4Intersect_of_getRow4 hb1 hb2)

private lemma listsIntersectAsym_eq_true_iff (p q : ℤ × ℤ) (a b : ℕ) :
    sortedListsIntersect (sortedBallLayer p a) (sortedBallLayer q b) = true ↔
      parabolicTaxicabDist p q ≤ a + b := by
  rw [sortedBallLayer, sortedBallLayer, sortedListsIntersect_eq_true_iff]
  simp only [(ballLayers_spec p a).1, (ballLayers_spec q b).1,
    ← Finset.mem_coe, coe_parabolicBallFinset, mem_parabolicBall_iff]
  constructor
  · rintro ⟨z, hpz, hqz⟩
    have htri := parabolicTaxicabDist_triangle p z q
    have hsym : parabolicTaxicabDist q z = parabolicTaxicabDist z q := by
      rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_comm,
        ← parabolicTaxicabDist_eq_graph_dist]
    omega
  · intro hle
    obtain ⟨z, hpz, hqz⟩ := exists_midpoint_of_dist_le_add hle
    exact ⟨z, by omega, by omega⟩

private lemma listsIntersect_eq_true_iff (p q : ℤ × ℤ) (m : ℕ) :
    sortedListsIntersect (sortedBallLayer p m) (sortedBallLayer q m) = true ↔
      parabolicTaxicabDist p q ≤ 2 * m := by
  simpa [two_mul] using listsIntersectAsym_eq_true_iff p q m m

/-- Integer points $(x, x + c)$ along a diagonal slice with $a \le x \le b$. -/
def slicePoints (c a b : ℤ) : List (ℤ × ℤ) :=
  (List.range (b - a + 1).toNat).map fun (i : ℕ) ↦ (a + Int.ofNat i, a + Int.ofNat i + c)

private lemma mem_slicePoints_iff (c a b : ℤ) (hab : a ≤ b) (p : ℤ × ℤ) :
    p ∈ slicePoints c a b ↔ p.2 - p.1 = c ∧ a ≤ p.1 ∧ p.1 ≤ b := by
  simp only [slicePoints, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : (i : ℤ) < b - a + 1 := by
      have := Int.ofNat_lt.mpr hi
      rwa [Int.toNat_of_nonneg (by omega)] at this
    dsimp only
    omega
  · rintro ⟨hc, ha, hb⟩
    refine ⟨(p.1 - a).toNat, ?_, ?_⟩
    · rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      omega
    · rw [Int.toNat_of_nonneg (by omega)]
      ext <;> dsimp <;> omega

/-- First half of the explicit enumeration of $\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$. -/
def sphereSixHalfA : List (ℤ × ℤ) :=
  slicePoints (-6) 0 21 ++
  slicePoints (-4) (-5) (-1) ++ slicePoints (-4) 11 15 ++
  slicePoints (-2) (-7) (-4) ++ slicePoints (-2) 7 10 ++
  slicePoints 0 (-6) (-4)

/-- Second half of the explicit enumeration of $\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$. -/
def sphereSixHalfB : List (ℤ × ℤ) :=
  slicePoints 0 4 6 ++
  slicePoints 2 (-9) (-6) ++ slicePoints 2 5 8 ++
  slicePoints 4 (-9) (-5) ++ slicePoints 4 7 11 ++
  slicePoints 6 (-6) 15

/-- Explicit enumeration of the $86$ integer points on $\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$. -/
def sphereSixList : List (ℤ × ℤ) :=
  sphereSixHalfA ++ sphereSixHalfB

lemma mem_sphereSixList_iff (p : ℤ × ℤ) :
    p ∈ sphereSixList ↔ p ∈ parabolicSphere (0, 0) 6 := by
  rw [mem_parabolicSphere_iff]
  have hs6 : p.1 ∈ frontierProj 6 (p.2 - p.1) ↔ (parabolicTaxicabDist (0, 0) p : ℤ) = 6 := by
    rw [mem_frontierProj_iff]
    have hxy : p.1 + (p.2 - p.1) = p.2 := by ring
    rw [hxy]
  rw [← hs6]
  simp only [sphereSixList, sphereSixHalfA, sphereSixHalfB, List.mem_append,
    mem_slicePoints_iff (-6) 0 21 (by omega),
    mem_slicePoints_iff (-4) (-5) (-1) (by omega),
    mem_slicePoints_iff (-4) 11 15 (by omega),
    mem_slicePoints_iff (-2) (-7) (-4) (by omega),
    mem_slicePoints_iff (-2) 7 10 (by omega),
    mem_slicePoints_iff 0 (-6) (-4) (by omega),
    mem_slicePoints_iff 0 4 6 (by omega),
    mem_slicePoints_iff 2 (-9) (-6) (by omega),
    mem_slicePoints_iff 2 5 8 (by omega),
    mem_slicePoints_iff 4 (-9) (-5) (by omega),
    mem_slicePoints_iff 4 7 11 (by omega),
    mem_slicePoints_iff 6 (-6) 15 (by omega)]
  have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by have := two_mul_choose_two 1; omega
  have hc2 : Ring.choose (2 : ℤ) 2 = 1 := by have := two_mul_choose_two 2; omega
  have hc3 : Ring.choose (3 : ℤ) 2 = 3 := by have := two_mul_choose_two 3; omega
  have hc4v : Ring.choose (4 : ℤ) 2 = 6 := by have := two_mul_choose_two 4; omega
  have hc5 : Ring.choose (5 : ℤ) 2 = 10 := by have := two_mul_choose_two 5; omega
  have hc6 : Ring.choose (6 : ℤ) 2 = 15 := by have := two_mul_choose_two 6; omega
  have hc7 : Ring.choose (7 : ℤ) 2 = 21 := by have := two_mul_choose_two 7; omega
  have hdiag : frontierProj 6 6 = Set.Icc (-6) 15 := by
    rw [frontierProj_diag (by norm_num), hc6]
  have hadiag : frontierProj 6 (-6) = Set.Icc 0 21 := by
    rw [frontierProj_antiDiag (by norm_num)]
    norm_num [hc7]
  have hc4 : frontierProj 6 4 = Set.Icc (-9) (-5) ∪ Set.Icc 7 11 := by
    rw [frontierProj_eq_of_abs_lt (k := 1) (by norm_num) (by norm_num) (by decide) (by norm_num)]
    simp only [show ¬ ((4 : ℤ) ≤ 0) by norm_num, ↓reduceIte,
      show (1 : ℤ) % 2 = 1 by norm_num, show (0 : ℤ) ≤ 4 by norm_num]
    norm_num [hc1, hc2, hc3, hc4v, hc5, hc6]
  have hcm4 : frontierProj 6 (-4) = Set.Icc (-5) (-1) ∪ Set.Icc 11 15 := by
    rw [frontierProj_eq_of_abs_lt (k := 1) (by norm_num) (by norm_num) (by decide) (by norm_num)]
    simp only [show (-4 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (1 : ℤ) % 2 = 1 by norm_num, show ¬ ((0 : ℤ) ≤ -4) by norm_num]
    norm_num [hc1, hc2, hc3, hc4v, hc5, hc6]
  have hc2s : frontierProj 6 2 = Set.Icc (-9) (-6) ∪ Set.Icc 5 8 := by
    rw [frontierProj_eq_of_abs_lt (k := 2) (by norm_num) (by norm_num) (by decide) (by norm_num)]
    simp only [show ¬ ((2 : ℤ) ≤ 0) by norm_num, ↓reduceIte,
      show ¬ ((2 : ℤ) % 2 = 1) by norm_num, show (0 : ℤ) ≤ 2 by norm_num]
    norm_num [hc1, hc2, hc3, hc4v, hc5, hc6]
  have hcm2 : frontierProj 6 (-2) = Set.Icc (-7) (-4) ∪ Set.Icc 7 10 := by
    rw [frontierProj_eq_of_abs_lt (k := 2) (by norm_num) (by norm_num) (by decide) (by norm_num)]
    simp only [show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show ¬ ((2 : ℤ) % 2 = 1) by norm_num, show ¬ ((0 : ℤ) ≤ -2) by norm_num]
    norm_num [hc1, hc2, hc3, hc4v, hc5, hc6]
  have hc0 : frontierProj 6 0 = Set.Icc (-6) (-4) ∪ Set.Icc 4 6 := by
    rw [frontierProj_eq_of_abs_lt (k := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)]
    simp only [show (0 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (3 : ℤ) % 2 = 1 by norm_num]
    norm_num [hc1, hc2, hc3, hc4v, hc5, hc6]
  constructor
  · intro hmem
    rcases hmem with (((((⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩) |
        ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩) | (((((⟨hc, ha, hb⟩ | ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩) |
        ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩) | ⟨hc, ha, hb⟩)
    · rw [hc, hadiag]; exact ⟨ha, hb⟩
    · rw [hc, hcm4]; exact Or.inl ⟨ha, hb⟩
    · rw [hc, hcm4]; exact Or.inr ⟨ha, hb⟩
    · rw [hc, hcm2]; exact Or.inl ⟨ha, hb⟩
    · rw [hc, hcm2]; exact Or.inr ⟨ha, hb⟩
    · rw [hc, hc0]; exact Or.inl ⟨ha, hb⟩
    · rw [hc, hc0]; exact Or.inr ⟨ha, hb⟩
    · rw [hc, hc2s]; exact Or.inl ⟨ha, hb⟩
    · rw [hc, hc2s]; exact Or.inr ⟨ha, hb⟩
    · rw [hc, hc4]; exact Or.inl ⟨ha, hb⟩
    · rw [hc, hc4]; exact Or.inr ⟨ha, hb⟩
    · rw [hc, hdiag]; exact ⟨ha, hb⟩
  · intro hmem
    have hne : frontierProj 6 (p.2 - p.1) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨p.1, hmem⟩
    have hpar : p.2 - p.1 ≡ 6 [ZMOD 2] := by
      by_contra hnp
      exact hne (frontierProj_eq_empty_of_not_modEq_or_abs_gt (by norm_num) (Or.inl hnp))
    have habs : |p.2 - p.1| ≤ 6 := by
      by_contra hgt
      exact hne
        (frontierProj_eq_empty_of_not_modEq_or_abs_gt (by norm_num) (Or.inr (not_le.mp hgt)))
    rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
    have hc_cases : p.2 - p.1 = 6 ∨ p.2 - p.1 = -6 ∨ p.2 - p.1 = 4 ∨ p.2 - p.1 = -4 ∨
        p.2 - p.1 = 2 ∨ p.2 - p.1 = -2 ∨ p.2 - p.1 = 0 := by
      rcases abs_cases (p.2 - p.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rcases hc_cases with hc | hc | hc | hc | hc | hc | hc
    · rw [hc, hdiag] at hmem
      simp only [Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hadiag] at hmem
      simp only [Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hc4] at hmem
      simp only [Set.mem_union, Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hcm4] at hmem
      simp only [Set.mem_union, Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hc2s] at hmem
      simp only [Set.mem_union, Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hcm2] at hmem
      simp only [Set.mem_union, Set.mem_Icc] at hmem
      simp [hc, hmem]
    · rw [hc, hc0] at hmem
      simp only [Set.mem_union, Set.mem_Icc] at hmem
      simp [hc, hmem]

private def sliceLexLt (p q : ℤ × ℤ) : Bool :=
  decide (p.2 - p.1 < q.2 - q.1 ∨ (p.2 - p.1 = q.2 - q.1 ∧ p.1 < q.1))

private def isSortedLex : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
    match sliceLexLt x y with
    | true => isSortedLex (y :: rest)
    | false => false

private lemma isSortedLex_pairwise :
    ∀ l : List (ℤ × ℤ), isSortedLex l = true →
      l.Pairwise fun p q ↦ p.2 - p.1 < q.2 - q.1 ∨ (p.2 - p.1 = q.2 - q.1 ∧ p.1 < q.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [isSortedLex] at h
    split at h
    · rename_i hxy
      simp only [sliceLexLt, decide_eq_true_eq] at hxy
      have ih := isSortedLex_pairwise (y :: rest) h
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · have hyz := List.rel_of_pairwise_cons ih hz'
        omega
    · simp at h

lemma sphereSixList_nodup : sphereSixList.Nodup := by
  have hsorted : isSortedLex sphereSixList = true := by
    decide
  exact (isSortedLex_pairwise sphereSixList hsorted).imp fun h ↦ by
    rintro rfl
    omega

/-- The central sphere $\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ has cardinality $86$. -/
theorem parabolicSphere_origin_six_card :
    (parabolicSphere (0, 0) 6).ncard = 86 := by
  have hset : parabolicSphere (0, 0) 6 = (sphereSixList.toFinset : Set (ℤ × ℤ)) := by
    ext p
    simp only [Finset.mem_coe, List.mem_toFinset, mem_sphereSixList_iff]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup sphereSixList_nodup]
  rfl

/-- Apply a single generator step code ($0..5$) to a lattice point. -/
def applyStepOp (op : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  match op with
  | 0 => parabolicLeft p
  | 1 => parabolicRight p
  | 2 => taxicabEast p
  | 3 => taxicabWest p
  | 4 => taxicabNorth p
  | _ => taxicabSouth p

private lemma parabolicTaxicabGraph_adj_applyStepOp (op : ℕ) (p : ℤ × ℤ) :
    parabolicTaxicabGraph.Adj p (applyStepOp op p) := by
  rw [parabolicTaxicabGraph_adj]
  rcases op with _ | _ | _ | _ | _ | _ <;> simp [applyStepOp]

/-- Apply a sequence of generator step codes ($0..5$) to a lattice point. -/
def applyOpSeq (ops : List ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ops.foldl (fun cur op ↦ applyStepOp op cur) p

lemma parabolicTaxicabDist_applyOpSeq_le (ops : List ℕ) (p : ℤ × ℤ) :
    parabolicTaxicabDist p (applyOpSeq ops p) ≤ ops.length := by
  induction ops generalizing p with
  | nil => simp [applyOpSeq]
  | cons op rest ih =>
    simp only [applyOpSeq, List.foldl_cons, List.length_cons]
    have hadj : parabolicTaxicabGraph.Adj p (applyStepOp op p) :=
      parabolicTaxicabGraph_adj_applyStepOp op p
    have h1 : parabolicTaxicabDist p (applyStepOp op p) = 1 :=
      parabolicTaxicabDist_eq_one_iff_adj.mpr hadj
    have htri := parabolicTaxicabDist_triangle p (applyStepOp op p)
      (applyOpSeq rest (applyStepOp op p))
    have hih := ih (applyStepOp op p)
    change parabolicTaxicabDist p (applyOpSeq rest (applyStepOp op p)) ≤ rest.length + 1
    omega

private def checkPathCerts (start : ℤ × ℤ) (bound : ℕ) (certs : List ((ℤ × ℤ) × List ℕ)) : Bool :=
  allTR (fun entry ↦ decide (applyOpSeq entry.2 start = entry.1 ∧ entry.2.length ≤ bound)) certs

private lemma checkPathCerts_spec {start : ℤ × ℤ} {bound : ℕ}
    {certs : List ((ℤ × ℤ) × List ℕ)}
    (hchk : checkPathCerts start bound certs = true)
    {q : ℤ × ℤ} (hq : q ∈ certs.map Prod.fst) :
    parabolicTaxicabDist start q ≤ bound := by
  simp only [checkPathCerts, allTR_eq_all, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [List.mem_map] at hq
  rcases hq with ⟨⟨q', ops⟩, hmem, rfl⟩
  obtain ⟨heq, hlen⟩ := hchk (q', ops) hmem
  have hle := parabolicTaxicabDist_applyOpSeq_le ops start
  rw [heq] at hle
  exact le_trans hle hlen

private def missingFrom03 : List (ℤ × ℤ) := [(10, 8), (13, 19), (-5, -9)]
private def missingFrom30 : List (ℤ × ℤ) := [(8, 10), (19, 13), (-9, -5)]

private def pathsFrom03 : List ((ℤ × ℤ) × List ℕ) := [
  ((0, -6), [1, 5, 5, 5, 5]), ((1, -5), [1, 2, 5, 5, 5]), ((2, -4), [1, 2, 2, 5, 5]),
  ((3, -3), [1, 2, 2, 2, 5]), ((4, -2), [1, 2, 2, 2, 2]), ((5, -1), [0, 1, 3, 3, 1]),
  ((6, 0), [0, 1, 3, 1, 5]), ((7, 1), [0, 5, 5]), ((8, 2), [0, 2, 5]),
  ((9, 3), [0, 2, 2]), ((10, 4), [3, 4, 0]), ((11, 5), [4, 4, 0]),
  ((12, 6), [1, 2, 1, 4, 0]), ((13, 7), [1, 2, 2, 1, 0]), ((14, 8), [5, 0, 1, 0, 5]),
  ((15, 9), [0, 3, 1, 0, 5]), ((16, 10), [0, 1, 5, 0, 5]), ((17, 11), [0, 1, 0, 3, 5]),
  ((18, 12), [0, 1, 0]), ((19, 13), [0, 1, 0, 2, 4]), ((20, 14), [0, 1, 4, 0, 4]),
  ((21, 15), [0, 2, 1, 0, 4]), ((-4, -8), [0, 5, 5, 0, 1]), ((-3, -7), [0, 2, 5, 0, 1]),
  ((-2, -6), [3, 3, 1]), ((-1, -5), [3, 1, 5]), ((11, 7), [2, 5, 0, 1, 0]),
  ((12, 8), [0, 3, 3, 1, 0]), ((13, 9), [0, 3, 1, 5, 0]), ((14, 10), [0, 1, 5, 5, 0]),
  ((15, 11), [0, 1, 2, 5, 0]), ((-7, -9), [1, 5, 5, 0, 1]), ((-6, -8), [1, 2, 5, 0, 1]),
  ((-5, -7), [1, 0, 3, 3, 1]), ((-4, -6), [1, 0, 3, 1, 5]), ((7, 5), [0, 4, 4]),
  ((8, 6), [0, 1, 2, 1, 4]), ((9, 7), [0, 1, 2, 2, 1]), ((-6, -6), [1, 5, 0, 1, 0]),
  ((-5, -5), [1, 0, 3, 1, 0]), ((-4, -4), [1, 0, 1, 3, 1]), ((4, 4), [0, 3, 3, 3, 4]),
  ((5, 5), [0, 3, 3, 4, 4]), ((6, 6), [0, 3, 4, 4, 4]), ((-9, -7), [3, 3, 1, 0, 5]),
  ((-8, -6), [3, 1, 5, 0, 5]), ((-7, -5), [0, 5, 0, 1, 0]), ((-6, -4), [3, 1, 0]),
  ((5, 7), [0, 3, 3, 1, 5]), ((6, 8), [0, 3, 1, 5, 5]), ((7, 9), [0, 1, 5, 5, 5]),
  ((8, 10), [0, 1, 2, 5, 5]), ((-9, -5), [1, 5, 5, 5, 0]), ((-8, -4), [1, 2, 5, 5, 0]),
  ((-7, -3), [1, 2, 2, 5, 0]), ((-6, -2), [1, 0, 3, 3, 3]), ((-5, -1), [1, 0, 3, 3, 4]),
  ((7, 11), [0, 1, 5]), ((8, 12), [0, 1, 2]), ((9, 13), [0, 1, 0, 4, 0]),
  ((10, 14), [0, 2, 1, 2, 2]), ((11, 15), [4, 0, 1, 2, 2]), ((-6, 0), [0, 5, 5, 5, 0]),
  ((-5, 1), [0, 2, 5, 5, 0]), ((-4, 2), [0, 2, 2, 5, 0]), ((-3, 3), [3, 3, 3]),
  ((-2, 4), [3, 3, 4]), ((-1, 5), [3, 4, 4]), ((0, 6), [4, 4, 4]),
  ((1, 7), [1, 2, 1, 4, 4]), ((2, 8), [1, 2, 2, 1, 4]), ((3, 9), [1, 2, 2, 2, 1]),
  ((4, 10), [0, 3, 1, 3, 3]), ((5, 11), [0, 1, 0, 5, 0]), ((6, 12), [0, 1, 3]),
  ((7, 13), [0, 1, 4]), ((8, 14), [0, 2, 1]), ((9, 15), [4, 0, 1]),
  ((10, 16), [0, 2, 2, 1, 2]), ((11, 17), [3, 4, 0, 1, 2]), ((12, 18), [4, 4, 0, 1, 2]),
  ((14, 20), [5, 0, 1, 0, 1]), ((15, 21), [0, 3, 1, 0, 1])
]

private def pathsFrom49 : List ((ℤ × ℤ) × List ℕ) := [
  ((10, 8), [2, 2, 2, 5, 0]),
  ((13, 19), [5, 0, 1]),
  ((-5, -9), [1, 0, 3, 3, 1]),
  ((8, 10), [0, 3, 3, 4, 0]),
  ((19, 13), [4, 4, 0, 4, 4]),
  ((-9, -5), [3, 3, 1, 0, 5])
]

private lemma pathsFrom03_ok : checkPathCerts (0, 3) 5 pathsFrom03 = true := by decide
private lemma pathsFrom49_ok : checkPathCerts (4, 9) 5 pathsFrom49 = true := by decide

private lemma sphereSixList_split03 :
    allTR (fun q ↦ memListTR q (pathsFrom03.map Prod.fst) || memListTR q missingFrom03)
      sphereSixList = true := by
  decide

private lemma sphereSixList_split30 :
    allTR (fun q ↦ memListTR q.swap (pathsFrom03.map Prod.fst) || memListTR q missingFrom30)
      sphereSixList = true := by
  decide

private lemma missing_in_paths49 :
    allTR (fun q ↦ memListTR q (pathsFrom49.map Prod.fst))
      (missingFrom03 ++ missingFrom30) = true := by
  decide

private lemma not_intersect_neg6_6_r4 :
    sortedListsIntersect (sortedBallLayer (-6, -6) 4) (sortedBallLayer (6, 6) 4) = false := by
  decide

/-- Section 2.2.2 example: at $r = 6$, there are no chords of length $2 \cdot 6 = 12$ on
$\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$, and the parabolic-taxicab diameter of
$\partial\mathscr{B}_{\mathrm{pc}}(O, 6)$ equals $10$. -/
theorem parabolicSetDiam_parabolicSphere_origin_six :
    parabolicSetDiam (parabolicSphere (0, 0) 6) = 10 := by
  apply le_antisymm
  · have hfin := finite_parabolicSphere (0, 0) 6
    have hne := nonempty_parabolicSphere (0, 0) (by norm_num : (0 : ℤ) ≤ 6)
    rw [parabolicSetDiam_le_iff hfin hne]
    have h03 : ∀ q ∈ sphereSixList, q ∈ missingFrom03 ∨ parabolicTaxicabDist (0, 3) q ≤ 5 := by
      intro q hq
      have hall := sphereSixList_split03
      simp only [allTR_eq_all, List.all_eq_true, Bool.or_eq_true, memListTR_iff] at hall
      rcases hall q hq with hin | hmiss
      · exact Or.inr (checkPathCerts_spec pathsFrom03_ok hin)
      · exact Or.inl hmiss
    have h30 : ∀ q ∈ sphereSixList, q ∈ missingFrom30 ∨ parabolicTaxicabDist (3, 0) q ≤ 5 := by
      intro q hq
      have hall := sphereSixList_split30
      simp only [allTR_eq_all, List.all_eq_true, Bool.or_eq_true, memListTR_iff] at hall
      rcases hall q hq with hin | hmiss
      · right
        have hd := checkPathCerts_spec pathsFrom03_ok hin
        have hsw : parabolicTaxicabDist (3, 0) q = parabolicTaxicabDist (0, 3) q.swap := by
          have h := parabolicTaxicabDist_swap (0, 3) q.swap
          rw [Prod.swap_swap] at h
          simpa using h
        rw [hsw]
        exact hd
      · exact Or.inl hmiss
    have h49 : ∀ q ∈ missingFrom03 ++ missingFrom30, parabolicTaxicabDist (4, 9) q ≤ 5 := by
      intro q hq
      have hall := missing_in_paths49
      simp only [allTR_eq_all, List.all_eq_true, memListTR_iff] at hall
      exact checkPathCerts_spec pathsFrom49_ok (hall q hq)
    have hsym : ∀ u v : ℤ × ℤ, parabolicTaxicabDist u v = parabolicTaxicabDist v u := fun u v ↦ by
      rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_comm,
        ← parabolicTaxicabDist_eq_graph_dist]
    intro a ha b hb
    rw [← mem_sphereSixList_iff] at ha hb
    rcases h03 a ha with haM03 | ha03
    · rcases h30 b hb with hbM30 | hb30
      · have ha49 := h49 a (List.mem_append.mpr (Or.inl haM03))
        have hb49 := h49 b (List.mem_append.mpr (Or.inr hbM30))
        have htri := parabolicTaxicabDist_triangle a (4, 9) b
        rw [hsym a (4, 9)] at htri
        omega
      · rcases h30 a ha with haM30 | ha30
        · exfalso
          exact absurd haM30 (by
            simp only [missingFrom03, missingFrom30, List.mem_cons, List.not_mem_nil, or_false]
              at haM03 ⊢
            rcases haM03 with rfl | rfl | rfl <;> decide)
        · have htri := parabolicTaxicabDist_triangle a (3, 0) b
          rw [hsym a (3, 0)] at htri
          omega
    · rcases h03 b hb with hbM03 | hb03
      · rcases h30 a ha with haM30 | ha30
        · have ha49 := h49 a (List.mem_append.mpr (Or.inr haM30))
          have hb49 := h49 b (List.mem_append.mpr (Or.inl hbM03))
          have htri := parabolicTaxicabDist_triangle a (4, 9) b
          rw [hsym a (4, 9)] at htri
          omega
        · rcases h30 b hb with hbM30 | hb30
          · exfalso
            exact absurd hbM30 (by
              simp only [missingFrom03, missingFrom30, List.mem_cons, List.not_mem_nil, or_false]
                at hbM03 ⊢
              rcases hbM03 with rfl | rfl | rfl <;> decide)
          · have htri := parabolicTaxicabDist_triangle a (3, 0) b
            rw [hsym a (3, 0)] at htri
            omega
      · have htri := parabolicTaxicabDist_triangle a (0, 3) b
        rw [hsym a (0, 3)] at htri
        omega
  · have hp : (-6, -6) ∈ parabolicSphere (0, 0) 6 := by
      rw [← mem_sphereSixList_iff]; decide
    have hq : (6, 6) ∈ parabolicSphere (0, 0) 6 := by
      rw [← mem_sphereSixList_iff]; decide
    have hnot8 : ¬ parabolicTaxicabDist (-6, -6) (6, 6) ≤ 2 * 4 := by
      rw [← listsIntersect_eq_true_iff, not_intersect_neg6_6_r4]
      decide
    have heven := even_parabolicTaxicabDist_of_mem_parabolicSphere hp hq
    have hle := parabolicTaxicabDist_le_parabolicSetDiam (finite_parabolicSphere (0, 0) 6) hp hq
    rcases heven with ⟨k, hk⟩
    omega

end ChordsExampleSix

end Papers.arxiv_2408_01864
