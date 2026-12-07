module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.Section3_2End

/-!
# Section 3.3 and Main Hindrance Theorem (Oriented Webs)

Formalizes the limit partially linked web $\mathcal{L}_\omega$ (Section 3.3) and the main web
hindrance theorem (`thm: main`) for oriented webs of Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.limitDigraph`, `limitB`, `limitP`, `limitP_isXYPath`,
  `limitP_areDisjoint`, `limitWeb`: the limit partially linked web
  $\mathcal{L}_\omega = (D_\omega, A, B_\omega, \mathcal{P}_\omega)$.
- `Papers.arxiv_2410_19583.limitWeb_hatA`, `limitWeb_card_hatB_inter_hatA_lt`,
  `exists_limitDigraph_prefix_limitB`, `limitWeb_B_separates`, `limitWeb_hatB_sdiff_hatA`,
  `limitWeb_card_hatB_sdiff_hatA_lt`, `isAugmentingTrail_limitWeb_of_eventually`,
  `limitWeb_popularSet_eq`: Section 3.3 limit lemmas.
- `Papers.arxiv_2410_19583.isHindered_of_regular_above`,
  `Papers.arxiv_2410_19583.wasteful_isHindered_oriented`: main web hindrance theorem
  (`thm: main`) for oriented webs.

## Source correspondence

- Section 3.3 (`arXiv:2410.19583v2`): `limitWeb`, `obs: hat omega` (`limitWeb_hatA`), unlabelled
  partial-linkage observation (`limitP_isXYPath`, `limitP_areDisjoint`),
  `lem: B omega in A small` (`limitWeb_card_hatB_inter_hatA_lt`), `lem: B omega separates`
  (`limitWeb_B_separates`), `lem: B hat minus A hat` (`limitWeb_hatB_sdiff_hatA`),
  `cor: B hat minus A hat omega small` (`limitWeb_card_hatB_sdiff_hatA_lt`),
  `obs: augmenting at the end` (`isAugmentingTrail_limitWeb_of_eventually`),
  `lem: popular at the end` (`limitWeb_popularSet_eq`), and `thm: main`
  (`wasteful_isHindered_oriented`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Ordinal Set

universe u

/-! ### 1. Section 3.3: The Limit Partially Linked Web -/

section LimitWeb

variable {V : Type u}

/-- The limit digraph $D_\omega = (V, \bigcap_{n < \omega} E_n)$. -/
def limitDigraph (L : PartiallyLinkedWeb V) : Digraph V where
  Adj u v := ∀ n : ℕ, (iterWeb L n).D.Adj u v

/-- Adjacency characterization in `limitDigraph L`. -/
@[simp] theorem limitDigraph_adj (L : PartiallyLinkedWeb V) (u v : V) :
    (limitDigraph L).Adj u v ↔ ∀ n : ℕ, (iterWeb L n).D.Adj u v := Iff.rfl

/-- `limitDigraph L` is oriented. -/
theorem limitDigraph_isOriented (L : PartiallyLinkedWeb V) : (limitDigraph L).IsOriented :=
  fun _ _ huv hvu ↦ L.isOriented (huv 0) (hvu 0)

/-- `limitDigraph L ≤ (iterWeb L n).D` for every `n`. -/
theorem limitDigraph_le_iterWeb (L : PartiallyLinkedWeb V) (n : ℕ) :
    limitDigraph L ≤ (iterWeb L n).D := fun _ _ h ↦ h n

/-- `limitDigraph L ≤ L.D`. -/
theorem limitDigraph_le (L : PartiallyLinkedWeb V) : limitDigraph L ≤ L.D :=
  limitDigraph_le_iterWeb L 0

/-- $B_\omega := \bigcup_{m < \omega} \bigcap_{m < n < \omega} B_n$. -/
def limitB (L : PartiallyLinkedWeb V) : Set V :=
  {v : V | ∃ m : ℕ, ∀ n : ℕ, m < n → v ∈ (iterWeb L n).B}

/-- Membership characterization for `limitB`. -/
lemma mem_limitB_iff (L : PartiallyLinkedWeb V) {v : V} :
    v ∈ limitB L ↔ ∃ m : ℕ, ∀ n : ℕ, m < n → v ∈ (iterWeb L n).B := Iff.rfl

/-- $\mathcal{P}_\omega := \bigcup_{m < \omega} \bigcap_{m < n < \omega} \mathcal{P}_n$. -/
def limitP (L : PartiallyLinkedWeb V) : Set (Trail V) :=
  {P : Trail V | ∃ m : ℕ, ∀ n : ℕ, m < n → P ∈ (iterWeb L n).P}

/-- Membership characterization for `limitP`. -/
lemma mem_limitP_iff (L : PartiallyLinkedWeb V) {P : Trail V} :
    P ∈ limitP L ↔ ∃ m : ℕ, ∀ n : ℕ, m < n → P ∈ (iterWeb L n).P := Iff.rfl

/-- The decreasing sequence of truncations starting from a path `P ∈ (iterWeb L m).P`. -/
private noncomputable def iterPathFrom (L : PartiallyLinkedWeb V) (m : ℕ)
    (P : Trail V) (hP : P ∈ (iterWeb L m).P) :
    ∀ k : ℕ, {Q : Trail V // Q ∈ (iterWeb L (m + k)).P ∧ Q.inVert = P.inVert}
  | 0 => ⟨P, by simpa using hP, rfl⟩
  | k + 1 =>
    let cur := iterPathFrom L m P hP k
    let M := iterWeb L (m + k)
    let hne : (cur.1.vertSet ∩ (stepWeb M).B).Nonempty :=
      stepWebB_isSeparator M cur.1 (M.isPartialLinkage.1 cur.1 cur.2.1)
    ⟨cur.1.initialSegmentTo (stepWeb M).B hne,
      (mem_stepWeb_P_iff M).mpr ⟨cur.1, cur.2.1, hne, rfl⟩,
      (Trail.inVert_initialSegmentTo _ _ hne).trans cur.2.2⟩

private lemma iterPathFrom_verts_length_antitone (L : PartiallyLinkedWeb V) (m : ℕ)
    (P : Trail V) (hP : P ∈ (iterWeb L m).P) :
    Antitone (fun k : ℕ ↦ (iterPathFrom L m P hP k).1.verts.length) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  let cur := (iterPathFrom L m P hP k).1
  let M := iterWeb L (m + k)
  let hne : (cur.vertSet ∩ (stepWeb M).B).Nonempty :=
    stepWebB_isSeparator M cur (M.isPartialLinkage.1 cur (iterPathFrom L m P hP k).2.1)
  change (cur.initialSegmentTo (stepWeb M).B hne).verts.length ≤ cur.verts.length
  rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.length_take]
  exact Nat.min_le_right _ _

private lemma iterPathFrom_eq_of_length_eq (L : PartiallyLinkedWeb V) (m : ℕ)
    (P : Trail V) (hP : P ∈ (iterWeb L m).P) (k : ℕ)
    (hlen : (iterPathFrom L m P hP (k + 1)).1.verts.length =
      (iterPathFrom L m P hP k).1.verts.length) :
    (iterPathFrom L m P hP (k + 1)).1 = (iterPathFrom L m P hP k).1 := by
  let cur := (iterPathFrom L m P hP k).1
  let M := iterWeb L (m + k)
  let hne : (cur.vertSet ∩ (stepWeb M).B).Nonempty :=
    stepWebB_isSeparator M cur (M.isPartialLinkage.1 cur (iterPathFrom L m P hP k).2.1)
  change (cur.initialSegmentTo (stepWeb M).B hne).verts.length = cur.verts.length at hlen
  rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.length_take] at hlen
  have htake : cur.verts.length ≤ cur.firstIndexIn (stepWeb M).B hne + 1 :=
    hlen ▸ Nat.min_le_left _ _
  apply Trail.ext_verts
  change (cur.initialSegmentTo (stepWeb M).B hne).verts = cur.verts
  rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo]
  exact List.take_of_length_le htake

private lemma iterPathFrom_prefix (L : PartiallyLinkedWeb V) (m : ℕ)
    (P : Trail V) (hP : P ∈ (iterWeb L m).P) (k : ℕ) :
    ∃ idx < P.verts.length, (iterPathFrom L m P hP k).1 = P.prefixUpTo idx := by
  induction k with
  | zero =>
    refine ⟨P.verts.length - 1, Nat.sub_lt P.verts_pos_length Nat.one_pos, ?_⟩
    apply Trail.ext_verts
    rw [Trail.verts_prefixUpTo, Nat.sub_add_cancel P.verts_pos_length]
    exact (List.take_length).symm
  | succ k ih =>
    obtain ⟨idx, hidx, heq⟩ := ih
    let cur := (iterPathFrom L m P hP k).1
    let M := iterWeb L (m + k)
    let hne : (cur.vertSet ∩ (stepWeb M).B).Nonempty :=
      stepWebB_isSeparator M cur (M.isPartialLinkage.1 cur (iterPathFrom L m P hP k).2.1)
    let j := cur.firstIndexIn (stepWeb M).B hne
    have hj_lt : j < cur.verts.length := cur.firstIndexIn_lt (stepWeb M).B hne
    have hcur_len : cur.verts.length = idx + 1 := by
      change (iterPathFrom L m P hP k).1.verts.length = idx + 1
      rw [heq, Trail.verts_prefixUpTo, List.length_take]
      omega
    have hj_le : j ≤ idx := by omega
    refine ⟨j, lt_of_le_of_lt hj_le hidx, ?_⟩
    apply Trail.ext_verts
    change (cur.initialSegmentTo (stepWeb M).B hne).verts = (P.prefixUpTo j).verts
    rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, Trail.verts_prefixUpTo]
    have hcur_v : cur.verts = P.verts.take (idx + 1) := by
      change (iterPathFrom L m P hP k).1.verts = P.verts.take (idx + 1)
      rw [heq, Trail.verts_prefixUpTo]
    rw [hcur_v, List.take_take, Nat.min_eq_left (by omega)]

private lemma exists_stable_iterPathFrom (L : PartiallyLinkedWeb V) (m : ℕ)
    (P : Trail V) (hP : P ∈ (iterWeb L m).P) :
    ∃ (k₀ : ℕ) (Q : Trail V),
      Q.inVert = P.inVert ∧
      Q.vertSet ⊆ P.vertSet ∧
      (∀ k ≥ k₀, (iterPathFrom L m P hP k).1 = Q) ∧
      Q ∈ limitP L := by
  classical
  let len : ℕ → ℕ := fun k ↦ (iterPathFrom L m P hP k).1.verts.length
  have hex_min : ∃ l : ℕ, ∃ k : ℕ, len k = l := ⟨len 0, 0, rfl⟩
  let l₀ := Nat.find hex_min
  obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex_min
  have hmin : ∀ k : ℕ, l₀ ≤ len k := fun k ↦ Nat.find_min' hex_min ⟨k, rfl⟩
  have hanti : Antitone len := iterPathFrom_verts_length_antitone L m P hP
  have hconst_len : ∀ k ≥ k₀, len k = l₀ := fun k hk ↦
    le_antisymm ((hanti hk).trans_eq hk₀) (hmin k)
  have hconst : ∀ k ≥ k₀, (iterPathFrom L m P hP k).1 = (iterPathFrom L m P hP k₀).1 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have heq := iterPathFrom_eq_of_length_eq L m P hP (k₀ + d) (by
        have h1 : len (k₀ + d + 1) = l₀ := hconst_len _ (by omega)
        have h2 : len (k₀ + d) = l₀ := hconst_len _ (by omega)
        exact h1.trans h2.symm)
      exact heq.trans (ih (by omega))
  have hsub_all : ∀ k : ℕ, (iterPathFrom L m P hP k).1.vertSet ⊆ P.vertSet := by
    intro k
    obtain ⟨idx, _, heq⟩ := iterPathFrom_prefix L m P hP k
    rw [heq]
    exact P.vertSet_prefixUpTo_subset idx
  refine ⟨k₀, (iterPathFrom L m P hP k₀).1, (iterPathFrom L m P hP k₀).2.2,
    hsub_all k₀, hconst, m + k₀, fun n hn ↦ ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hn)
  have hdn : n = m + (k₀ + d) := by omega
  rw [hdn, ← hconst (k₀ + d) (by omega)]
  exact (iterPathFrom L m P hP (k₀ + d)).2.1

/-- Every path `R ∈ (iterWeb L n).P` with `m ≤ n` is a prefix `P.prefixUpTo idx` of some path
`P ∈ (iterWeb L m).P` (in fact `R = (iterPathFrom L m P hP (n - m)).1`). -/
private lemma exists_iterPathFrom_eq (L : PartiallyLinkedWeb V) {m n : ℕ} (hmn : m ≤ n)
    {R : Trail V} (hR : R ∈ (iterWeb L n).P) :
    ∃ P ∈ (iterWeb L m).P, ∃ hP : P ∈ (iterWeb L m).P,
      R = (iterPathFrom L m P hP (n - m)).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d generalizing R with
  | zero =>
    refine ⟨R, hR, hR, ?_⟩
    have hsub : m + 0 - m = 0 := by omega
    rw [hsub]
    rfl
  | succ d ih =>
    rcases (mem_stepWeb_P_iff (iterWeb L (m + d))).mp hR with ⟨Q, hQ, hne, rfl⟩
    obtain ⟨P, hP, hP', hQeq⟩ := ih hQ
    refine ⟨P, hP, hP', ?_⟩
    have hsub : m + (d + 1) - m = d + 1 := by omega
    have hsub' : m + d - m = d := by omega
    rw [hsub]
    rw [hsub'] at hQeq
    have hcongr : ∀ {T₁ T₂ : Trail V} {S : Set V}
        {h₁ : (T₁.vertSet ∩ S).Nonempty} {h₂ : (T₂.vertSet ∩ S).Nonempty},
        T₁ = T₂ → T₁.initialSegmentTo S h₁ = T₂.initialSegmentTo S h₂ := by
      rintro T _ S h₁ h₂ rfl; rfl
    exact hcongr hQeq

private lemma mem_iterWeb_P_prefix_unique (L : PartiallyLinkedWeb V) {m n : ℕ} (hmn : m ≤ n)
    {P : Trail V} (hP : P ∈ (iterWeb L m).P) {R : Trail V} (hR : R ∈ (iterWeb L n).P)
    (hinter : (R.vertSet ∩ P.vertSet).Nonempty) :
    R = (iterPathFrom L m P hP (n - m)).1 ∧ ∃ idx < P.verts.length, R = P.prefixUpTo idx := by
  obtain ⟨P₀, hP₀, hP₀', hReq⟩ := exists_iterPathFrom_eq L hmn hR
  obtain ⟨idx₀, hidx₀, hpref₀⟩ := iterPathFrom_prefix L m P₀ hP₀' (n - m)
  have hPeq : P₀ = P := by
    by_contra hne
    rcases hinter with ⟨x, hxR, hxP⟩
    have hxP₀ : x ∈ P₀.vertSet := by
      rw [hReq, hpref₀] at hxR
      exact P₀.vertSet_prefixUpTo_subset idx₀ hxR
    exact Set.disjoint_left.mp ((iterWeb L m).isPartialLinkage.2 hP₀ hP hne) hxP₀ hxP
  rcases hPeq.symm with rfl
  obtain ⟨idx, hidx, hpref⟩ := iterPathFrom_prefix L m P hP (n - m)
  exact ⟨hReq, idx, hidx, hReq.trans hpref⟩

/-- Every path in `limitP L` is an `AB`-path from `L.A` to `limitB L` in `limitDigraph L`. -/
theorem limitP_isXYPath (L : PartiallyLinkedWeb V) {P : Trail V} (hP : P ∈ limitP L) :
    IsXYPath (limitDigraph L) L.A (limitB L) P := by
  rcases hP with ⟨m, hm⟩
  have hPm : IsXYPath (iterWeb L (m + 1)).D (iterWeb L (m + 1)).A (iterWeb L (m + 1)).B P :=
    (iterWeb L (m + 1)).isPartialLinkage.1 P (hm (m + 1) (Nat.lt_succ_self m))
  rcases isXYPath_iff.mp hPm with ⟨⟨⟨hch, hne⟩, hnodup⟩, hinA, _, hint⟩
  rw [iterWeb_A] at hinA
  have hch_lim : P.verts.IsChain (limitDigraph L).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi n
    rcases le_or_gt n (m + 1) with hle | hgt
    · exact iterWeb_D_le_of_le L hle (List.isChain_iff_getElem.mp hch i hi)
    · have hPn := isXYPath_iff.mp ((iterWeb L n).isPartialLinkage.1 P (hm n (by omega)))
      exact List.isChain_iff_getElem.mp hPn.1.1.1 i hi
  have hter_lim : P.terVert ∈ limitB L := ⟨m, fun n hn ↦
    (isXYPath_iff.mp ((iterWeb L n).isPartialLinkage.1 P (hm n hn))).2.2.1⟩
  refine isXYPath_iff.mpr ⟨⟨⟨hch_lim, hne⟩, hnodup⟩, hinA, hter_lim, fun x hx ↦ ?_⟩
  rintro (hxA | ⟨k, hk⟩)
  · exact hint x hx (Or.inl (by simpa [iterWeb_A] using hxA))
  · let n := max (m + 1) (k + 1)
    have hPn := isXYPath_iff.mp ((iterWeb L n).isPartialLinkage.1 P (hm n (by omega)))
    exact hPn.2.2.2 x hx (Or.inr (hk n (by omega)))

/-- `limitP L` is pairwise vertex-disjoint (Observation at Section 3.3, `arXiv:2410.19583`). -/
theorem limitP_areDisjoint (L : PartiallyLinkedWeb V) : AreDisjoint (limitP L) := by
  rintro P ⟨m₁, hm₁⟩ Q ⟨m₂, hm₂⟩ hne
  let n := max m₁ m₂ + 1
  exact (iterWeb L n).isPartialLinkage.2 (hm₁ n (by omega)) (hm₂ n (by omega)) hne

/-- The limit partially linked web $\mathcal{L}_\omega = (D_\omega, A, B_\omega,
\mathcal{P}_\omega)$. -/
def limitWeb (L : PartiallyLinkedWeb V) : PartiallyLinkedWeb V where
  D := limitDigraph L
  A := L.A
  B := limitB L
  isOriented := limitDigraph_isOriented L
  no_in_A _ _ hv hadj := L.no_in_A hv (hadj 0)
  no_out_B _ _ hu hadj := by
    rcases hu with ⟨m, hm⟩
    exact (iterWeb L (m + 1)).no_out_B (hm (m + 1) (Nat.lt_succ_self m)) (hadj (m + 1))
  P := limitP L
  isPartialLinkage := ⟨fun _ hP ↦ limitP_isXYPath L hP, limitP_areDisjoint L⟩

/-- Definitional simplification for `(limitWeb L).A`. -/
@[simp] theorem limitWeb_A (L : PartiallyLinkedWeb V) : (limitWeb L).A = L.A := rfl

/-- Definitional simplification for `(limitWeb L).B`. -/
@[simp] theorem limitWeb_B (L : PartiallyLinkedWeb V) : (limitWeb L).B = limitB L := rfl

/-- Definitional simplification for `(limitWeb L).D`. -/
@[simp] theorem limitWeb_D (L : PartiallyLinkedWeb V) : (limitWeb L).D = limitDigraph L := rfl

/-- Definitional simplification for `(limitWeb L).P`. -/
@[simp] theorem limitWeb_P (L : PartiallyLinkedWeb V) : (limitWeb L).P = limitP L := rfl

/-- `(limitWeb L).hatA = L.hatA` (`arXiv:2410.19583v2`, Section 3.3, `obs: hat omega`). -/
@[simp] theorem limitWeb_hatA (L : PartiallyLinkedWeb V) : (limitWeb L).hatA = L.hatA := by
  ext v
  simp only [PartiallyLinkedWeb.mem_hatA_iff, limitWeb_A, mem_inSet_iff, limitWeb_P]
  constructor
  · rintro ⟨hvA, hnot⟩
    refine ⟨hvA, ?_⟩
    rintro ⟨P, hP, rfl⟩
    obtain ⟨_, Q, hQin, _, _, hQlim⟩ := exists_stable_iterPathFrom L 0 P hP
    exact hnot ⟨Q, hQlim, hQin⟩
  · rintro ⟨hvA, hnot⟩
    refine ⟨hvA, ?_⟩
    rintro ⟨Q, ⟨m, hm⟩, rfl⟩
    have hQm := hm (m + 1) (Nat.lt_succ_self m)
    have hin : Q.inVert ∈ inSet (iterWeb L (m + 1)).P := ⟨Q, hQm, rfl⟩
    rw [iterWeb_inSet] at hin
    exact hnot hin

/-- Characterization of `(limitWeb L).hatB`: `v ∈ (limitWeb L).hatB` if and only if
`v ∈ (iterWeb L n).hatB` for all sufficiently large `n`. -/
theorem mem_limitWeb_hatB_iff (L : PartiallyLinkedWeb V) {v : V} :
    v ∈ (limitWeb L).hatB ↔ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → v ∈ (iterWeb L n).hatB := by
  constructor
  · rintro ⟨⟨m₀, hm₀⟩, hv_notP⟩
    have hm₁ : ∀ n ≥ m₀ + 1, v ∈ (iterWeb L n).B := fun n hn ↦ hm₀ n (by omega)
    by_cases hex_hat : ∃ n ≥ m₀ + 1, v ∉ terSet (iterWeb L n).P
    · rcases hex_hat with ⟨n₀, hn₀, hnot_ter⟩
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have hsub_n : ∀ d : ℕ, v ∈ (iterWeb L (n₀ + d)).hatB := by
        intro d
        induction d with
        | zero => exact ⟨hm₁ n₀ hn₀, hnot_ter⟩
        | succ d ih =>
          have hvB' : v ∈ (iterWeb L (n₀ + d + 1)).B := hm₁ _ (by omega)
          have hnotP' : v ∉ trailVertSet (iterWeb L (n₀ + d + 1)).P := fun hmem ↦
            Set.disjoint_left.mp (iterWeb L (n₀ + d)).disjoint_hatB_trailVertSet ih
              (trailVertSet_stepWeb_subset _ hmem)
          exact ⟨hvB', fun hter' ↦ hnotP' (terSet_subset_trailVertSet _ hter')⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact hsub_n d
    · push Not at hex_hat
      exfalso
      obtain ⟨P, hP, hPter⟩ := hex_hat (m₀ + 1) le_rfl
      have hP_all : ∀ k : ℕ, (iterPathFrom L (m₀ + 1) P hP k).1 = P := fun k ↦ by
        obtain ⟨R, hR, hRter⟩ := hex_hat (m₀ + 1 + k) (by omega)
        have hinter : (R.vertSet ∩ P.vertSet).Nonempty :=
          ⟨v, hRter ▸ R.terVert_mem_vertSet, hPter ▸ P.terVert_mem_vertSet⟩
        obtain ⟨hReq, idx, hidx, hRpref⟩ :=
          mem_iterWeb_P_prefix_unique L (Nat.le_add_right (m₀ + 1) k) hP hR hinter
        have hP_xy := isXYPath_iff.mp ((iterWeb L (m₀ + 1)).isPartialLinkage.1 P hP)
        have hidx_eq : P.verts[idx] = P.verts[P.verts.length - 1] := by
          have h1 : R.terVert = P.verts[idx] := by
            rw [hRpref, Trail.terVert_prefixUpTo P hidx]
          rw [← h1, hRter, ← hPter, Trail.terVert_eq_getLast_idx]
        have hidx_last : idx = P.verts.length - 1 := by
          have hinj := List.nodup_iff_injective_getElem.mp hP_xy.1.2
          exact congrArg Fin.val (hinj hidx_eq :
            (⟨idx, hidx⟩ : Fin P.verts.length) = ⟨P.verts.length - 1,
              Nat.sub_lt P.verts_pos_length Nat.one_pos⟩)
        have hm_sub : m₀ + 1 + k - (m₀ + 1) = k := by omega
        rw [← hm_sub, ← hReq, hRpref, hidx_last]
        apply Trail.ext_verts
        rw [Trail.verts_prefixUpTo, Nat.sub_add_cancel P.verts_pos_length, List.take_length]
      apply hv_notP
      refine ⟨P, ⟨m₀ + 1, fun n hn ↦ ?_⟩, hPter⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hn)
      have hdn : n = m₀ + 1 + d := by omega
      rw [hdn, ← hP_all d]
      exact (iterPathFrom L (m₀ + 1) P hP d).2.1
  · rintro ⟨m, hm⟩
    refine ⟨⟨m, fun n hn ↦ (hm n (le_of_lt hn)).1⟩, fun hter ↦ ?_⟩
    rcases mem_terSet_iff.mp hter with ⟨Q, ⟨k, hk⟩, hQter⟩
    let n := max m (k + 1)
    exact (hm n (le_max_left _ _)).2 ⟨Q, hk n (by omega), hQter⟩

/-- `(limitWeb L).hatB ∩ L.hatA = ⋃ n : ℕ, ((iterWeb L n).hatB ∩ L.hatA)`. -/
theorem limitWeb_hatB_inter_hatA (L : PartiallyLinkedWeb V) :
    (limitWeb L).hatB ∩ L.hatA = ⋃ n : ℕ, ((iterWeb L n).hatB ∩ L.hatA) := by
  ext v
  simp only [Set.mem_inter_iff, mem_limitWeb_hatB_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨m, hm⟩, hvA⟩
    exact ⟨m, hm m le_rfl, hvA⟩
  · rintro ⟨m, hvB, hvA⟩
    have hstep : ∀ d : ℕ, v ∈ (iterWeb L (m + d)).hatB := by
      intro d
      induction d with
      | zero => exact hvB
      | succ d ih =>
        have hvB' : v ∈ (iterWeb L (m + d + 1)).B :=
          Or.inl ⟨ih.1, fun ⟨_, hnotA⟩ ↦ hnotA (by simpa [iterWeb_A] using hvA.1)⟩
        have hnotP' : v ∉ terSet (iterWeb L (m + d + 1)).P := fun hter ↦
          Set.disjoint_left.mp (iterWeb L (m + d)).disjoint_hatB_trailVertSet ih
            (trailVertSet_stepWeb_subset _ (terSet_subset_trailVertSet _ hter))
        exact ⟨hvB', hnotP'⟩
    refine ⟨⟨m, fun n hn ↦ ?_⟩, hvA⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hstep d

/-- `#↥((limitWeb L).hatB ∩ L.hatA) < #↥L.hatA` when `ℵ₁ ≤ #↥L.hatA`, `(#↥L.hatA).IsRegular`,
and `#↥L.hatB < #↥L.hatA` (`arXiv:2410.19583v2`, Section 3.3, `lem: B omega in A small`). -/
theorem limitWeb_card_hatB_inter_hatA_lt (L : PartiallyLinkedWeb V)
    (h1 : ℵ₁ ≤ #↥L.hatA) (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    #(↥((limitWeb L).hatB ∩ L.hatA)) < #↥L.hatA := by
  rw [limitWeb_hatB_inter_hatA]
  have hlt_aleph0 : (ℵ₀ : Cardinal.{u}) < #↥L.hatA :=
    Cardinal.aleph0_lt_aleph_one.trans_le h1
  have hcount : (#(ULift.{u} ℕ) : Cardinal.{u}) < #↥L.hatA := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hlt_aleph0
  rw [show (⋃ n : ℕ, (iterWeb L n).hatB ∩ L.hatA) =
      ⋃ n : ULift.{u} ℕ, (iterWeb L n.down).hatB ∩ L.hatA from by ext x; simp]
  calc
    #(↥(⋃ n : ULift.{u} ℕ, (iterWeb L n.down).hatB ∩ L.hatA))
        ≤ Cardinal.sum fun n : ULift.{u} ℕ ↦ #(↥((iterWeb L n.down).hatB ∩ L.hatA)) :=
      Cardinal.mk_iUnion_le_sum_mk
    _ < #↥L.hatA :=
      Cardinal.sum_lt_of_isRegular hreg hcount fun n ↦ card_hatB_inter_hatA_lt L hreg hBA n.down

/-- Strengthened limit separation (`arXiv:2410.19583v2`, Section 3.3, `lem: B omega separates`):
every `AB`-path `P` in `L.D` has an initial segment `P.prefixUpTo k` in `limitDigraph L` that
terminates in `limitB L`. -/
theorem exists_limitDigraph_prefix_limitB (L : PartiallyLinkedWeb V) {P : Trail V}
    (hP : IsXYPath L.D L.A L.B P) :
    ∃ k < P.verts.length, IsXYPath (limitDigraph L) L.A (limitB L) (P.prefixUpTo k) := by
  classical
  have hP_xy := isXYPath_iff.mp hP
  have hne : (P.vertSet ∩ ⋃ n : ℕ, (iterWeb L n).B).Nonempty := by
    obtain ⟨v, hvP, hvB⟩ := iterWeb_separates L 0 0 le_rfl P hP
    exact ⟨v, hvP, Set.mem_iUnion.mpr ⟨0, hvB⟩⟩
  let k := P.firstIndexIn (⋃ n : ℕ, (iterWeb L n).B) hne
  have hk_lt : k < P.verts.length := P.firstIndexIn_lt _ hne
  have hk_mem := P.verts_firstIndexIn_mem _ hne
  rw [Set.mem_iUnion] at hk_mem
  rcases hk_mem with ⟨m, hm⟩
  have hk_limB : P.verts[k] ∈ limitB L := by
    refine ⟨m, fun n hn ↦ ?_⟩
    have hsep_nm := iterWeb_separates L n m (le_of_lt hn)
    have hPm : IsXYPath L.D L.A (iterWeb L m).B (P.prefixUpTo k) := by
      refine isXYPath_iff.mpr ⟨hP_xy.1.prefixUpTo k, by simpa using hP_xy.2.1,
        by rw [Trail.terVert_prefixUpTo P hk_lt]; exact hm, fun x hx ↦ ?_⟩
      rw [Trail.mem_interiorVerts_iff] at hx
      rcases hx with ⟨i, hi0, hilt, hix⟩
      rw [Trail.verts_prefixUpTo, List.length_take] at hilt
      have hik : i < k := by omega
      have hget : (P.prefixUpTo k).verts[i] = P.verts[i] := by
        simp [Trail.verts_prefixUpTo, List.getElem_take]
      rw [← hix, hget]
      rintro (hxA | hxBm)
      · exact hP_xy.2.2.2 _ (P.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, rfl⟩) (Or.inl hxA)
      · exact P.verts_notMem_of_lt_firstIndexIn _ hne hik (Set.mem_iUnion.mpr ⟨m, hxBm⟩)
    obtain ⟨v, hv_pref, hvBn⟩ := hsep_nm (P.prefixUpTo k) hPm
    rw [Trail.mem_vertSet_iff, Trail.verts_prefixUpTo, List.mem_take_iff_getElem] at hv_pref
    rcases hv_pref with ⟨i, hi, hiv⟩
    have hik : i ≤ k := by omega
    rcases hik.eq_or_lt with rfl | hlt
    · exact hiv ▸ hvBn
    · exact (P.verts_notMem_of_lt_firstIndexIn _ hne hlt (Set.mem_iUnion.mpr ⟨n, hiv ▸ hvBn⟩)).elim
  refine ⟨k, hk_lt, isXYPath_iff.mpr ⟨⟨⟨?_, (hP_xy.1.1.prefixUpTo k).2⟩,
    hP_xy.1.2.sublist (by simp [Trail.verts_prefixUpTo, List.take_sublist])⟩,
    by simpa using hP_xy.2.1, by rw [Trail.terVert_prefixUpTo P hk_lt]; exact hk_limB,
    fun x hx ↦ ?_⟩⟩
  · rw [Trail.verts_prefixUpTo, List.isChain_iff_getElem]
    intro i hi
    rw [List.length_take] at hi
    have hik : i < k := by omega
    have hiP : i + 1 < P.verts.length := by omega
    have hget1 : (P.verts.take (k + 1))[i]'(by rw [List.length_take]; omega) = P.verts[i] :=
      List.getElem_take
    have hget2 : (P.verts.take (k + 1))[i + 1]'(by rw [List.length_take]; omega) =
      P.verts[i + 1] := List.getElem_take
    rw [hget1, hget2]
    intro n
    have hD : L.D.Adj P.verts[i] P.verts[i + 1] := List.isChain_iff_getElem.mp hP_xy.1.1.1 i hiP
    by_contra hnot
    obtain ⟨j, _, hj⟩ := src_mem_biUnion_B_of_D_not_iterWeb L n hD hnot
    exact P.verts_notMem_of_lt_firstIndexIn _ hne hik (Set.mem_iUnion.mpr ⟨j, hj⟩)
  · rw [Trail.mem_interiorVerts_iff] at hx
    rcases hx with ⟨i, hi0, hilt, hix⟩
    rw [Trail.verts_prefixUpTo, List.length_take] at hilt
    have hik : i < k := by omega
    have hget : (P.prefixUpTo k).verts[i] = P.verts[i] := by
      simp [Trail.verts_prefixUpTo, List.getElem_take]
    rw [← hix, hget]
    rintro (hxA | hxB)
    · exact hP_xy.2.2.2 _ (P.mem_interiorVerts_iff.mpr ⟨i, hi0, by omega, rfl⟩) (Or.inl hxA)
    · rcases hxB with ⟨m', hm'⟩
      exact P.verts_notMem_of_lt_firstIndexIn _ hne hik
        (Set.mem_iUnion.mpr ⟨m' + 1, hm' (m' + 1) (Nat.lt_succ_self m')⟩)

/-- `limitB L` separates `L.B` from `L.A` in `L.D`
(`arXiv:2410.19583v2`, Section 3.3, `lem: B omega separates`). -/
theorem limitWeb_B_separates (L : PartiallyLinkedWeb V) :
    IsSeparator L.D L.A L.B (limitB L) := by
  intro P hP
  obtain ⟨k, _, hpref⟩ := exists_limitDigraph_prefix_limitB L hP
  exact ⟨(P.prefixUpTo k).terVert,
    P.vertSet_prefixUpTo_subset k (P.prefixUpTo k).terVert_mem_vertSet,
    (isXYPath_iff.mp hpref).2.2.1⟩

/-- `(limitWeb L).hatB \ L.hatA = ⋃ n : ℕ, (iterWeb L n).popularSet` when `#↥L.hatA` is regular and
`#↥L.hatB < #↥L.hatA` (`arXiv:2410.19583v2`, Section 3.3, `lem: B hat minus A hat`). -/
theorem limitWeb_hatB_sdiff_hatA (L : PartiallyLinkedWeb V)
    (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    (limitWeb L).hatB \ L.hatA = ⋃ n : ℕ, (iterWeb L n).popularSet := by
  have hgt1 : 1 < #↥L.hatA := Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  ext v
  simp only [Set.mem_sdiff, mem_limitWeb_hatB_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨m, hm⟩, hnotA⟩
    refine ⟨m, ?_⟩
    have hv_hatB := hm m le_rfl
    by_contra hv_notO
    have hv_U : v ∈ (iterWeb L m).unpopularSet := ⟨hv_hatB, hv_notO⟩
    have hv_notA_m : v ∉ (iterWeb L m).A := fun hvAm ↦ by
      have hv_in : v ∈ inSet (iterWeb L m).P := by
        by_contra hnot_in
        exact hnotA ⟨by simpa [iterWeb_A] using hvAm, by rwa [← iterWeb_inSet]⟩
      exact Set.disjoint_left.mp (iterWeb L m).disjoint_hatB_trailVertSet hv_hatB
        (inSet_subset_trailVertSet _ hv_in)
    have hv_B1 := (hm (m + 1) (by omega)).1
    rcases hv_B1 with ⟨_, hnotU⟩ | ⟨hnot_inU, _⟩
    · exact hnotU ⟨hv_U, hv_notA_m⟩
    · exact hnot_inU hv_U
  · rintro ⟨m, hvO⟩
    refine ⟨⟨m, fun n hn ↦ ?_⟩, fun hvA ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      have hOm : v ∈ (iterWeb L (m + d)).popularSet := by
        induction d with
        | zero => exact hvO
        | succ d' ih' => exact popularSet_mono L hreg hBA (m + d') ih'
      exact hOm.1
    · have hvAm : v ∈ (iterWeb L m).hatA := by simpa [iterWeb_hatA] using hvA
      exact Set.disjoint_left.mp (PartiallyLinkedWeb.disjoint_popularSet_hatA
        (by simpa [iterWeb_hatA] using hgt1)) hvO hvAm

/-- `#↥((limitWeb L).hatB \ L.hatA) < #↥L.hatA` when `ℵ₁ ≤ #↥L.hatA`, `(#↥L.hatA).IsRegular`, and
`#↥L.hatB < #↥L.hatA` (`arXiv:2410.19583v2`, Section 3.3, `cor: B hat minus A hat omega small`). -/
theorem limitWeb_card_hatB_sdiff_hatA_lt (L : PartiallyLinkedWeb V)
    (h1 : ℵ₁ ≤ #↥L.hatA) (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    #(↥((limitWeb L).hatB \ L.hatA)) < #↥L.hatA := by
  rw [limitWeb_hatB_sdiff_hatA L hreg hBA]
  have hlt_aleph0 : (ℵ₀ : Cardinal.{u}) < #↥L.hatA :=
    Cardinal.aleph0_lt_aleph_one.trans_le h1
  have hcount : (#(ULift.{u} ℕ) : Cardinal.{u}) < #↥L.hatA := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hlt_aleph0
  rw [show (⋃ n : ℕ, (iterWeb L n).popularSet) =
      ⋃ n : ULift.{u} ℕ, (iterWeb L n.down).popularSet from by ext x; simp]
  calc
    #(↥(⋃ n : ULift.{u} ℕ, (iterWeb L n.down).popularSet))
        ≤ Cardinal.sum fun n : ULift.{u} ℕ ↦ #(↥((iterWeb L n.down).popularSet)) :=
      Cardinal.mk_iUnion_le_sum_mk
    _ < #↥L.hatA :=
      Cardinal.sum_lt_of_isRegular hreg hcount fun n ↦ card_popularSet_lt L hreg hBA n.down

/-- If a vertex `v` belongs to `trailVertSet (iterWeb L n).P` for all `n ≥ m`, then
`v ∈ trailVertSet (limitWeb L).P`. -/
private lemma mem_limitP_trailVertSet_of_eventually (L : PartiallyLinkedWeb V) (m : ℕ) {v : V}
    (hv : ∀ n : ℕ, m ≤ n → v ∈ trailVertSet (iterWeb L n).P) :
    v ∈ trailVertSet (limitWeb L).P := by
  rcases mem_trailVertSet_iff.mp (hv m le_rfl) with ⟨P, hP, hvP⟩
  obtain ⟨k₀, Q, _, _, hconst, hQlim⟩ := exists_stable_iterPathFrom L m P hP
  refine mem_trailVertSet_iff.mpr ⟨Q, hQlim, ?_⟩
  rcases mem_trailVertSet_iff.mp (hv (m + k₀) (Nat.le_add_right m k₀)) with ⟨R, hR, hvR⟩
  obtain ⟨hReq, _⟩ := mem_iterWeb_P_prefix_unique L (Nat.le_add_right m k₀) hP hR ⟨v, hvR, hvP⟩
  have hk_sub : m + k₀ - m = k₀ := by omega
  rw [hReq, hk_sub, hconst k₀ le_rfl] at hvR
  exact hvR

/-- If an arc `(a, b)` belongs to `trailArcSet (iterWeb L n).P` for all `n ≥ m`, then
`(a, b) ∈ trailArcSet (limitWeb L).P`. -/
private lemma mem_limitP_trailArcSet_of_eventually (L : PartiallyLinkedWeb V) (m : ℕ) {a b : V}
    (hab : ∀ n : ℕ, m ≤ n → (a, b) ∈ trailArcSet (iterWeb L n).P) :
    (a, b) ∈ trailArcSet (limitWeb L).P := by
  rcases mem_trailArcSet_iff.mp (hab m le_rfl) with ⟨P, hP, habP⟩
  obtain ⟨k₀, Q, _, _, hconst, hQlim⟩ := exists_stable_iterPathFrom L m P hP
  refine mem_trailArcSet_iff.mpr ⟨Q, hQlim, ?_⟩
  rcases mem_trailArcSet_iff.mp (hab (m + k₀) (Nat.le_add_right m k₀)) with ⟨R, hR, habR⟩
  have haR : a ∈ R.vertSet := (Trail.vertSet_of_mem_arcSet habR).1
  have haP : a ∈ P.vertSet := (Trail.vertSet_of_mem_arcSet habP).1
  obtain ⟨hReq, _⟩ := mem_iterWeb_P_prefix_unique L (Nat.le_add_right m k₀) hP hR ⟨a, haR, haP⟩
  have hk_sub : m + k₀ - m = k₀ := by omega
  rw [hReq, hk_sub, hconst k₀ le_rfl] at habR
  exact habR

/-- Every vertex in `trailVertSet (limitWeb L).P` lies in `trailVertSet (iterWeb L n).P` for
all sufficiently large `n`. -/
private lemma eventually_mem_trailVertSet_of_limitP (L : PartiallyLinkedWeb V) {v : V}
    (hv : v ∈ trailVertSet (limitWeb L).P) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → v ∈ trailVertSet (iterWeb L n).P := by
  rcases mem_trailVertSet_iff.mp hv with ⟨Q, ⟨m, hm⟩, hvQ⟩
  exact ⟨m + 1, fun n hn ↦ mem_trailVertSet_iff.mpr ⟨Q, hm n (by omega), hvQ⟩⟩

/-- If `T` is `(iterWeb L n)`-augmenting for all sufficiently large `n`, then `T` is
`(limitWeb L)`-augmenting (`arXiv:2410.19583v2`, Section 3.3, `obs: augmenting at the end`). -/
theorem isAugmentingTrail_limitWeb_of_eventually (L : PartiallyLinkedWeb V) {T : Trail V}
    (h : ∃ m : ℕ, ∀ n : ℕ, m ≤ n → IsAugmentingTrail (iterWeb L n) T) :
    IsAugmentingTrail (limitWeb L) T := by
  rcases h with ⟨m, hm⟩
  have htr_lim : IsTrail (limitWeb L).revDigraph T := by
    refine ⟨?_, (hm m le_rfl).1.isTrail.2⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    by_cases hDlim : (limitDigraph L).Adj T.verts[i] T.verts[i + 1]
    · refine Or.inl ⟨hDlim, fun harc ↦ ?_⟩
      rcases mem_trailArcSet_iff.mp harc with ⟨Q, ⟨k, hk⟩, hQ⟩
      let n := max m (k + 1)
      have hadj_n : (iterWeb L n).revDigraph.Adj T.verts[i] T.verts[i + 1] :=
        List.isChain_iff_getElem.mp (hm n (le_max_left _ _)).1.isTrail.1 i hi
      rcases hadj_n with ⟨_, hnot⟩ | hback
      · exact hnot (mem_trailArcSet_iff.mpr ⟨Q, hk n (by omega), hQ⟩)
      · exact (iterWeb L n).isOriented (hDlim n) ((iterWeb L n).adj_of_mem_trailArcSet hback)
    · simp only [limitDigraph_adj, not_forall] at hDlim
      rcases hDlim with ⟨n₀, hnot_D⟩
      let n₁ := max m n₀
      refine Or.inr (mem_limitP_trailArcSet_of_eventually L n₁ fun n hn ↦ ?_)
      have hnot_Dn : ¬ (iterWeb L n).D.Adj T.verts[i] T.verts[i + 1] := fun hD ↦
        hnot_D (iterWeb_D_le_of_le L (le_trans (le_max_right m n₀) hn) hD)
      have hadj_n : (iterWeb L n).revDigraph.Adj T.verts[i] T.verts[i + 1] :=
        List.isChain_iff_getElem.mp (hm n (le_trans (le_max_left m n₀) hn)).1.isTrail.1 i hi
      rcases hadj_n with ⟨hD, _⟩ | hback
      · exact (hnot_Dn hD).elim
      · exact hback
  have hin_lim : T.inVert ∈ (limitWeb L).hatA := by
    rw [limitWeb_hatA]
    simpa [iterWeb_hatA] using (hm m le_rfl).1.inVert_mem_hatA
  have hrep_lim : AltRepeatCond (limitWeb L) T := by
    intro i j hi hj hij heq
    refine ⟨mem_limitP_trailVertSet_of_eventually L m fun n hn ↦
      ((hm n hn).1.repeatCond i j hi hj hij heq).1,
      ((hm m le_rfl).1.repeatCond i j hi hj hij heq).2⟩
  have hback_lim : AltGoBackCond (limitWeb L) T := by
    intro i hi0 hi' hvP ⟨_, hDlim⟩
    obtain ⟨m₀, hm₀⟩ := eventually_mem_trailVertSet_of_limitP L hvP
    let m₁ := max m m₀
    have hback_all : ∀ n ≥ m₁, (T.verts[i + 1], T.verts[i]) ∈ trailArcSet (iterWeb L n).P ∧
        ¬ (iterWeb L n).D.Adj T.verts[i] T.verts[i + 1] := fun n hn ↦ by
      have hadj_prev : (iterWeb L n).revDigraph.Adj T.verts[i - 1] T.verts[i] := by
        have hch := List.isChain_iff_getElem.mp (hm n (le_trans (le_max_left m m₀) hn)).1.isTrail.1
          (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi0] using hch
      have hgb := (hm n (le_trans (le_max_left m m₀) hn)).1.goBackCond i hi0 hi'
        (hm₀ n (le_trans (le_max_right m m₀) hn)) ⟨hadj_prev, hDlim n⟩
      exact ⟨((iterWeb L n).revDigraph_backward_iff _ _).mp hgb, hgb.2⟩
    have harc_lim : (T.verts[i + 1], T.verts[i]) ∈ trailArcSet (limitWeb L).P :=
      mem_limitP_trailArcSet_of_eventually L m₁ fun n hn ↦ (hback_all n hn).1
    exact ⟨Or.inr harc_lim, fun hD ↦ (hback_all m₁ le_rfl).2 (hD m₁)⟩
  have hter_lim : T.terVert ∈ (limitWeb L).hatB :=
    (mem_limitWeb_hatB_iff L).mpr ⟨m, fun n hn ↦ (hm n hn).2⟩
  exact ⟨isAlternatingTrail_iff.mpr ⟨htr_lim, hin_lim, hrep_lim, hback_lim⟩, hter_lim⟩

/-- `(limitWeb L).hatB \ L.hatA = (limitWeb L).popularSet` when `ℵ₁ ≤ #↥L.hatA`,
`(#↥L.hatA).IsRegular`, and `#↥L.hatB < #↥L.hatA`
(`arXiv:2410.19583v2`, Section 3.3, `lem: popular at the end`). -/
theorem limitWeb_popularSet_eq (L : PartiallyLinkedWeb V)
    (h1 : ℵ₁ ≤ #↥L.hatA) (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    (limitWeb L).hatB \ L.hatA = (limitWeb L).popularSet := by
  classical
  have hgt1 : 1 < #↥L.hatA :=
    (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).trans_le h1
  ext v
  constructor
  · rintro ⟨hvB, hnotA⟩
    have hvU : v ∈ ⋃ n : ℕ, (iterWeb L n).popularSet := by
      rw [← limitWeb_hatB_sdiff_hatA L hreg hBA]
      exact ⟨hvB, hnotA⟩
    rw [Set.mem_iUnion] at hvU
    rcases hvU with ⟨m, hvOm⟩
    have hmem_pop : ∀ d : ℕ, v ∈ (iterWeb L (m + d)).popularSet := fun d ↦ by
      induction d with
      | zero => exact hvOm
      | succ d' ih' => exact popularSet_mono L hreg hBA (m + d') ih'
    have hvOm' := hvOm
    obtain ⟨_, 𝒯m, h𝒯m_card, h𝒯m_aug, h𝒯m_joint⟩ := hvOm'
    let 𝒯Seq : ℕ → Set (Trail V) :=
      Nat.rec 𝒯m fun d S ↦ {T ∈ S | IsAugmentingTrail (iterWeb L (m + d + 1)) T}
    have h𝒯Seq_sub : ∀ d : ℕ, 𝒯Seq (d + 1) ⊆ 𝒯Seq d := fun d _ hT ↦ hT.1
    have h𝒯Seq_sub0 : ∀ d : ℕ, 𝒯Seq d ⊆ 𝒯m := by
      intro d
      induction d with
      | zero => exact subset_rfl
      | succ d ih => exact (h𝒯Seq_sub d).trans ih
    have h𝒯Seq_aug : ∀ d : ℕ, ∀ T ∈ 𝒯Seq d, IsAugmentingTrail (iterWeb L (m + d)) T := by
      intro d
      induction d with
      | zero => exact fun T hT ↦ h𝒯m_aug T hT
      | succ d _ => exact fun T hT ↦ hT.2
    have h𝒯Seq_card : ∀ d : ℕ, #↥(𝒯Seq d) = #↥L.hatA := by
      intro d
      induction d with
      | zero => simpa [𝒯Seq, iterWeb_hatA] using h𝒯m_card
      | succ d ih =>
        refine le_antisymm ((Cardinal.mk_le_mk_of_subset (h𝒯Seq_sub0 (d + 1))).trans_eq
          (by simpa [iterWeb_hatA] using h𝒯m_card)) ?_
        have hlose := card_lose_augmenting_lt L hreg hBA (m + d) (hmem_pop d) ih
          (h𝒯Seq_aug d) (h𝒯m_joint.mono (h𝒯Seq_sub0 d))
        let 𝒯_lose := {T ∈ 𝒯Seq d | ¬ IsAugmentingTrail (iterWeb L (m + d + 1)) T}
        have hsub_u : 𝒯Seq d ⊆ 𝒯_lose ∪ 𝒯Seq (d + 1) := fun T hT ↦ by
          by_cases ha : IsAugmentingTrail (iterWeb L (m + d + 1)) T
          · exact Or.inr ⟨hT, ha⟩
          · exact Or.inl ⟨hT, ha⟩
        by_contra hlt
        rw [not_le] at hlt
        have hle := (Cardinal.mk_le_mk_of_subset hsub_u).trans (Cardinal.mk_union_le _ _)
        rw [ih] at hle
        exact hle.not_gt (Cardinal.add_lt_of_lt hreg.aleph0_le hlose hlt)
    let 𝒯ω : Set (Trail V) := ⋂ d : ℕ, 𝒯Seq d
    have hdiff_sub : 𝒯m \ 𝒯ω ⊆ ⋃ d : ℕ, (𝒯Seq d \ 𝒯Seq (d + 1)) := by
      intro T ⟨hTm, hnot_ω⟩
      simp only [𝒯ω, Set.mem_iInter, not_forall] at hnot_ω
      let p : ℕ → Prop := fun d ↦ T ∉ 𝒯Seq d
      have hex : ∃ d : ℕ, p d := hnot_ω
      let d₀ := @Nat.find p (Classical.decPred p) hex
      have hd₀_spec : p d₀ := @Nat.find_spec p (Classical.decPred p) hex
      have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        have hspec := hd₀_spec
        rw [h0] at hspec
        exact hspec hTm
      have hprev : T ∈ 𝒯Seq (d₀ - 1) := by
        by_contra hnot
        exact @Nat.find_min p (Classical.decPred p) hex (d₀ - 1) (by omega) hnot
      have hcur : T ∉ 𝒯Seq ((d₀ - 1) + 1) := by
        have hspec : T ∉ 𝒯Seq d₀ := hd₀_spec
        rwa [← Nat.sub_add_cancel hd₀_pos] at hspec
      exact Set.mem_iUnion.mpr ⟨d₀ - 1, hprev, hcur⟩
    have hstep_lt : ∀ d : ℕ, #↥(𝒯Seq d \ 𝒯Seq (d + 1)) < #↥L.hatA := by
      intro d
      have hlose := card_lose_augmenting_lt L hreg hBA (m + d) (hmem_pop d) (h𝒯Seq_card d)
        (h𝒯Seq_aug d) (h𝒯m_joint.mono (h𝒯Seq_sub0 d))
      have hsub_s : 𝒯Seq d \ 𝒯Seq (d + 1) ⊆
          {T ∈ 𝒯Seq d | ¬ IsAugmentingTrail (iterWeb L (m + d + 1)) T} := by
        intro T ⟨hTd, hnot⟩
        exact ⟨hTd, fun haug ↦ hnot ⟨hTd, haug⟩⟩
      exact (Cardinal.mk_le_mk_of_subset hsub_s).trans_lt hlose
    have hlt_aleph0 : (ℵ₀ : Cardinal.{u}) < #↥L.hatA :=
      Cardinal.aleph0_lt_aleph_one.trans_le h1
    have hcount : (#(ULift.{u} ℕ) : Cardinal.{u}) < #↥L.hatA := by
      simpa [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hlt_aleph0
    have hdiff_lt : #↥(𝒯m \ 𝒯ω) < #↥L.hatA := by
      refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hdiff_sub) ?_
      rw [show (⋃ d : ℕ, 𝒯Seq d \ 𝒯Seq (d + 1)) =
          ⋃ d : ULift.{u} ℕ, 𝒯Seq d.down \ 𝒯Seq (d.down + 1) from by ext x; simp]
      exact (Cardinal.mk_iUnion_le_sum_mk).trans_lt
        (Cardinal.sum_lt_of_isRegular hreg hcount fun d ↦ hstep_lt d.down)
    have h𝒯ω_card : #↥𝒯ω = #↥L.hatA := by
      refine le_antisymm
        ((Cardinal.mk_le_mk_of_subset (Set.iInter_subset _ 0)).trans_eq (h𝒯Seq_card 0)) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hunion : 𝒯m ⊆ (𝒯m \ 𝒯ω) ∪ 𝒯ω := fun T hT ↦ by
        by_cases hw : T ∈ 𝒯ω <;> [exact Or.inr hw; exact Or.inl ⟨hT, hw⟩]
      have hle := (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
      rw [show #↥𝒯m = #↥L.hatA by simpa [iterWeb_hatA] using h𝒯m_card] at hle
      exact hle.not_gt (Cardinal.add_lt_of_lt hreg.aleph0_le hdiff_lt hlt)
    refine ⟨hvB, 𝒯ω, by simpa [limitWeb_hatA] using h𝒯ω_card, fun T hT ↦ ?_,
      h𝒯m_joint.mono (Set.iInter_subset _ 0)⟩
    refine isAugmentingTrail_limitWeb_of_eventually L ⟨m, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact h𝒯Seq_aug d T (Set.mem_iInter.mp hT d)
  · intro hvO
    refine ⟨hvO.1, ?_⟩
    intro hvA
    exact Set.disjoint_left.mp (PartiallyLinkedWeb.disjoint_popularSet_hatA
      (by simpa [limitWeb_hatA] using hgt1)) hvO (by simpa [limitWeb_hatA] using hvA)

end LimitWeb

/-! ### 2. Main Web Hindrance Theorem for Oriented Webs -/

section MainTheorem

variable {V : Type u}

/-- Main web hindrance theorem (`arXiv:2410.19583v2`, `thm: main`) in the regular uncountable case
(`ℵ₁ ≤ #↥L.hatA`, `(#↥L.hatA).IsRegular`, `#↥L.hatB < #↥L.hatA`). -/
theorem isHindered_of_regular_above (L : PartiallyLinkedWeb V)
    (h1 : ℵ₁ ≤ #↥L.hatA) (hreg : (#↥L.hatA).IsRegular) (hBA : #↥L.hatB < #↥L.hatA) :
    IsHindered L.toWeb := by
  let Lω := limitWeb L
  have hlt_inter := limitWeb_card_hatB_inter_hatA_lt L h1 hreg hBA
  have hlt_sdiff := limitWeb_card_hatB_sdiff_hatA_lt L h1 hreg hBA
  have hBω_lt : #↥Lω.hatB < #↥Lω.hatA := by
    rw [limitWeb_hatA]
    have hsub : Lω.hatB ⊆ (Lω.hatB ∩ L.hatA) ∪ (Lω.hatB \ L.hatA) := fun v hv ↦ by
      by_cases hvA : v ∈ L.hatA <;> [exact Or.inl ⟨hv, hvA⟩; exact Or.inr ⟨hv, hvA⟩]
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)).trans_lt
      (Cardinal.add_lt_of_lt hreg.aleph0_le hlt_inter hlt_sdiff)
  have hpop : Lω.popularSet = Lω.hatB \ Lω.hatA := by
    rw [limitWeb_hatA]
    exact (limitWeb_popularSet_eq L h1 hreg hBA).symm
  have hinfA : ℵ₀ ≤ #↥Lω.hatA := by
    rw [limitWeb_hatA]
    exact hreg.aleph0_le
  obtain ⟨_, ℋ, S, hsepω, hℋ, hdisj, hin, hter⟩ :=
    isHindered_of_everybody_popular Lω hBω_lt hinfA hpop
  refine ⟨ℋ, S, ?_, fun P hP ↦ (hℋ P hP).mono (limitDigraph_le L), hdisj, hin, hter⟩
  intro P hP
  obtain ⟨k, _, hpref⟩ := exists_limitDigraph_prefix_limitB L hP
  obtain ⟨v, hv_pref, hvS⟩ := hsepω (P.prefixUpTo k) hpref
  exact ⟨v, P.vertSet_prefixUpTo_subset k hv_pref, hvS⟩

/-- Main web hindrance theorem (`arXiv:2410.19583v2`, `thm: main`) for oriented webs:
if an oriented web `W = (D, A, B)` admits a wasteful partial linkage `P`, then `W` is hindered. -/
theorem wasteful_isHindered_oriented {W : Web V} {P : Set (Trail V)}
    (hP : IsPartialLinkage W P) (hwaste : IsWasteful W P) : IsHindered W := by
  let L : PartiallyLinkedWeb V := ⟨W, P, hP⟩
  exact isHindered_of_wasteful_of_regular_above
    (fun L' h1 hreg hBA ↦ isHindered_of_regular_above L' h1 hreg hBA) L hwaste

end MainTheorem

end Papers.arxiv_2410_19583
