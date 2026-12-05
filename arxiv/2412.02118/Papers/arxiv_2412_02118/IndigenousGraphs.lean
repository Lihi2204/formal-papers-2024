module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Papers.arxiv_2412_02118.IndigenousPresemirings

/-!
# Indigenous Graphs $\mathrm{IG}_k$

Formalization of the Indigenous graph $\mathrm{IG}_k$ on the Indigenous presemiring
$I_k = \mathbb{N}_k \cup \{m\}$ from Section 2 of Behzadipour, Koppelaar, and Nasehpour,
*Algebraic properties of Indigenous semirings* (`arXiv:2412.02118`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_02118.indigenousGraph`: the Indigenous graph $\mathrm{IG}_k$ on
  `IndigenousPresemiring k` where distinct vertices $a, b$ are adjacent iff $a \odot b = m$.
* `Papers.arxiv_2412_02118.indigenousGraph_connected`,
  `Papers.arxiv_2412_02118.indigenousGraph_ediam_one`,
  `Papers.arxiv_2412_02118.indigenousGraph_diam_one`,
  `Papers.arxiv_2412_02118.indigenousGraph_ediam_of_one_lt`, and
  `Papers.arxiv_2412_02118.indigenousGraph_diam_of_one_lt`: connectivity and diameter of
  $\mathrm{IG}_k$.
* `Papers.arxiv_2412_02118.indigenousGraph_egirth_of_three_le`,
  `Papers.arxiv_2412_02118.indigenousGraph_egirth_of_lt_three`, and
  `Papers.arxiv_2412_02118.indigenousGraph_egirth`: girth of $\mathrm{IG}_k$ ($3$ for $k \ge 3$,
  $\infty$ for $k < 3$).
* `Papers.arxiv_2412_02118.indigenousGraph_cliqueNum_one`,
  `Papers.arxiv_2412_02118.indigenousGraph_cliqueNum_two`,
  `Papers.arxiv_2412_02118.indigenousGraph_cliqueNum_three`, and
  `Papers.arxiv_2412_02118.indigenousGraph_cliqueNum_four`: exact clique numbers for $k \le 4$.
* `Papers.arxiv_2412_02118.indigenousGraph_cliqueNum_ge` and
  `Papers.arxiv_2412_02118.indigenousGraph_chromaticNumber_ge`: lower bounds
  $\omega(\mathrm{IG}_k) \ge \lfloor k / 2 \rfloor + 1$ and
  $\chi(\mathrm{IG}_k) \ge \lfloor k / 2 \rfloor + 1$ for all $k \in \mathbb{N}_+$.

## Source correspondence

* Section 2: `indigenousGraph`, `indigenousGraph_adj_iff`,
  `indigenousGraph_adj_many_of_ne`, `indigenousGraph_not_adj_one_nat`,
  `indigenousGraph_adj_nat_nat_iff`.
* Section 2: `indigenousGraph_connected`, `indigenousGraph_ediam_one`,
  `indigenousGraph_diam_one`, `indigenousGraph_ediam_of_one_lt`,
  `indigenousGraph_diam_of_one_lt`.
* Section 2: `indigenousGraph_egirth_of_three_le`,
  `indigenousGraph_egirth_of_lt_three`, `indigenousGraph_egirth`.
* Section 2: `indigenousGraph_cliqueNum_one`,
  `indigenousGraph_cliqueNum_two`, `indigenousGraph_cliqueNum_three`,
  `indigenousGraph_cliqueNum_four`.
* Section 2: `indigenousGraph_cliqueNum_ge`.
* Section 2: `indigenousGraph_chromaticNumber_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

/-! ### Definition and basic adjacency characterization -/

/-- The Indigenous graph $\mathrm{IG}_k$ whose vertices are the elements of the Indigenous
presemiring $I_k$ and in which distinct vertices $a, b$ are adjacent if and only if
$a \odot b = m$. -/
def indigenousGraph (k : ℕ+) : SimpleGraph (IndigenousPresemiring k) where
  Adj a b := a ≠ b ∧ a * b = .many
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [mul_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma indigenousGraph_adj_iff {k : ℕ+} {a b : IndigenousPresemiring k} :
    (indigenousGraph k).Adj a b ↔ a ≠ b ∧ a * b = .many :=
  Iff.rfl

/-- Decidability of adjacency in the Indigenous graph $\mathrm{IG}_k$. -/
instance instDecidableRelIndigenousGraphAdj (k : ℕ+) :
    DecidableRel (indigenousGraph k).Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b ∧ a * b = .many) indigenousGraph_adj_iff.symm

/-- Every vertex of $I_k$ distinct from $m$ is adjacent to $m$ in $\mathrm{IG}_k$. -/
lemma indigenousGraph_adj_many_of_ne {k : ℕ+} {a : IndigenousPresemiring k} (ha : a ≠ .many) :
    (indigenousGraph k).Adj a .many :=
  ⟨ha, IndigenousPresemiring.mul_many a⟩

/-- In $\mathrm{IG}_k$, the multiplicative identity $1$ is adjacent only to $m$. -/
lemma indigenousGraph_adj_one_iff {k : ℕ+} {a : IndigenousPresemiring k} :
    (indigenousGraph k).Adj 1 a ↔ a = .many := by
  rw [indigenousGraph_adj_iff, one_mul]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro rfl
  exact ⟨IndigenousPresemiring.one_ne_many, rfl⟩

/-- The multiplicative identity $1$ is never adjacent to any finite element in $\mathrm{IG}_k$. -/
lemma indigenousGraph_not_adj_one_nat {k : ℕ+} (i : Fin (k : ℕ)) :
    ¬ (indigenousGraph k).Adj 1 (.nat i) := by
  rw [indigenousGraph_adj_one_iff]
  intro h
  cases h

/-- Two finite elements $i + 1, j + 1 \in \mathbb{N}_k$ are adjacent in $\mathrm{IG}_k$ if and
only if they are distinct and $(i + 1)(j + 1) > k$. -/
lemma indigenousGraph_adj_nat_nat_iff {k : ℕ+} (i j : Fin (k : ℕ)) :
    (indigenousGraph k).Adj (.nat i) (.nat j) ↔ i ≠ j ∧ (k : ℕ) < (i.val + 1) * (j.val + 1) := by
  rw [indigenousGraph_adj_iff, IndigenousPresemiring.nat_mul_nat]
  have hne : (IndigenousPresemiring.nat i : IndigenousPresemiring k) ≠ .nat j ↔ i ≠ j :=
    ⟨fun h hij ↦ h (congrArg IndigenousPresemiring.nat hij),
     fun hij h ↦ hij (IndigenousPresemiring.nat.inj h)⟩
  rw [hne]
  refine and_congr_right fun _ ↦ ?_
  split_ifs with hle
  · constructor
    · intro h; cases h
    · intro hlt; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-! ### Connectivity and diameter -/

/-- The Indigenous presemiring $I_k$ is nontrivial, as $1 \neq m$. -/
instance instNontrivialIndigenousPresemiring (k : ℕ+) :
    Nontrivial (IndigenousPresemiring k) :=
  ⟨⟨1, .many, IndigenousPresemiring.one_ne_many⟩⟩

/-- For $k = 1$, $\mathrm{IG}_1$ is the complete graph $K_2$ on $\{1, m\}$. -/
theorem indigenousGraph_one_eq_top : indigenousGraph 1 = ⊤ := by
  ext a b
  simp only [indigenousGraph_adj_iff, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  cases a with
  | many => exact IndigenousPresemiring.many_mul b
  | nat i =>
    cases b with
    | many => exact IndigenousPresemiring.mul_many _
    | nat j =>
      exfalso
      apply hne
      congr 1
      apply Fin.ext
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega

/-- For $k = 1$, the extended diameter of $\mathrm{IG}_1$ is $1$. -/
theorem indigenousGraph_ediam_one : (indigenousGraph 1).ediam = 1 := by
  rw [indigenousGraph_one_eq_top]
  exact SimpleGraph.ediam_top

/-- For $k = 1$, the diameter of $\mathrm{IG}_1$ is $1$. -/
theorem indigenousGraph_diam_one : (indigenousGraph 1).diam = 1 := by
  rw [indigenousGraph_one_eq_top]
  exact SimpleGraph.diam_top

/-- For every $k > 1$, the extended diameter of $\mathrm{IG}_k$ is $2$. -/
theorem indigenousGraph_ediam_of_one_lt {k : ℕ+} (hk : 1 < k) :
    (indigenousGraph k).ediam = 2 := by
  have hk2 : 2 ≤ (k : ℕ) := hk
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    by_cases hum : u = .many
    · subst hum
      have hadj : (indigenousGraph k).Adj .many v :=
        (indigenousGraph_adj_many_of_ne (Ne.symm huv)).symm
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      exact one_le_two
    by_cases hvm : v = .many
    · subst hvm
      have hadj : (indigenousGraph k).Adj u .many := indigenousGraph_adj_many_of_ne hum
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      exact one_le_two
    have hadj1 : (indigenousGraph k).Adj u .many := indigenousGraph_adj_many_of_ne hum
    have hadj2 : (indigenousGraph k).Adj .many v :=
      (indigenousGraph_adj_many_of_ne hvm).symm
    calc
      (indigenousGraph k).edist u v
        ≤ (indigenousGraph k).edist u .many + (indigenousGraph k).edist .many v :=
          SimpleGraph.edist_triangle
      _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj1,
              SimpleGraph.edist_eq_one_iff_adj.mpr hadj2]
      _ = 2 := one_add_one_eq_two
  · let ik : Fin (k : ℕ) := ⟨(k : ℕ) - 1, by omega⟩
    have h1ne : (1 : IndigenousPresemiring k) ≠ .nat ik := by
      intro h
      have hr := congrArg IndigenousPresemiring.rank h
      simp only [IndigenousPresemiring.rank_one, IndigenousPresemiring.rank_nat, ik] at hr
      omega
    have hnadj : ¬ (indigenousGraph k).Adj 1 (.nat ik) :=
      indigenousGraph_not_adj_one_nat ik
    have hcommon : ((indigenousGraph k).commonNeighbors 1 (.nat ik)).Nonempty := by
      refine ⟨.many, ?_, ?_⟩
      · exact indigenousGraph_adj_many_of_ne IndigenousPresemiring.one_ne_many
      · refine indigenousGraph_adj_many_of_ne ?_
        intro h; cases h
    have hedist : (indigenousGraph k).edist 1 (.nat ik) = 2 :=
      SimpleGraph.edist_eq_two_iff.mpr ⟨h1ne, hnadj, hcommon⟩
    rw [← hedist]
    exact SimpleGraph.edist_le_ediam

/-- For every $k > 1$, the diameter of $\mathrm{IG}_k$ is $2$. -/
theorem indigenousGraph_diam_of_one_lt {k : ℕ+} (hk : 1 < k) :
    (indigenousGraph k).diam = 2 := by
  rw [SimpleGraph.diam, indigenousGraph_ediam_of_one_lt hk]
  rfl

/-- For every positive integer $k$, the Indigenous graph $\mathrm{IG}_k$ is connected. -/
theorem indigenousGraph_connected (k : ℕ+) : (indigenousGraph k).Connected := by
  apply SimpleGraph.connected_of_ediam_ne_top
  rcases lt_trichotomy 1 k with hk | rfl | hk
  · rw [indigenousGraph_ediam_of_one_lt hk]
    exact ENat.natCast_ne_top 2
  · rw [indigenousGraph_ediam_one]
    exact ENat.natCast_ne_top 1
  · exfalso
    exact not_lt_of_ge k.pos hk

/-! ### Girth -/

/-- For every $k \ge 3$, the vertices $k - 1$, $k$, and $m$ form a triangle in $\mathrm{IG}_k$,
so its extended girth is $3$. -/
theorem indigenousGraph_egirth_of_three_le {k : ℕ+} (hk : 3 ≤ k) :
    (indigenousGraph k).egirth = 3 := by
  have hk3 : 3 ≤ (k : ℕ) := hk
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  let a : Fin (k : ℕ) := ⟨(k : ℕ) - 2, by omega⟩
  let b : Fin (k : ℕ) := ⟨(k : ℕ) - 1, by omega⟩
  have hab : (indigenousGraph k).Adj (.nat a) (.nat b) := by
    rw [indigenousGraph_adj_nat_nat_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      simp only [a, b] at hv
      omega
    · have ha1 : a.val + 1 = (k : ℕ) - 1 := by simp only [a]; omega
      have hb1 : b.val + 1 = (k : ℕ) := by simp only [b]; omega
      rw [ha1, hb1]
      nlinarith
  have ham : (indigenousGraph k).Adj (.nat a) .many := by
    apply indigenousGraph_adj_many_of_ne
    intro h; cases h
  have hbm : (indigenousGraph k).Adj (.nat b) .many := by
    apply indigenousGraph_adj_many_of_ne
    intro h; cases h
  have h3 : ∃ s : Finset (IndigenousPresemiring k), (indigenousGraph k).IsNClique 3 s :=
    ⟨{.nat a, .nat b, .many}, SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, ham, hbm⟩⟩
  obtain ⟨u, w, hw, hlen⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp h3
  calc
    (indigenousGraph k).egirth ≤ (w.length : ℕ∞) := hw.egirth_le_length
    _ = 3 := by exact_mod_cast hlen

/-- For $k < 3$, every edge of $\mathrm{IG}_k$ is incident to $m$. -/
private lemma indigenousGraph_many_mem_of_adj_of_lt_three {k : ℕ+} (hk : k < 3)
    {a b : IndigenousPresemiring k} (hadj : (indigenousGraph k).Adj a b) :
    a = .many ∨ b = .many := by
  have hk3 : (k : ℕ) < 3 := hk
  cases a with
  | many => exact Or.inl rfl
  | nat i =>
    cases b with
    | many => exact Or.inr rfl
    | nat j =>
      exfalso
      rw [indigenousGraph_adj_nat_nat_iff] at hadj
      have hi : i.val ≤ 1 := by have := i.isLt; omega
      have hj : j.val ≤ 1 := by have := j.isLt; omega
      have hne : i.val ≠ j.val := fun h ↦ hadj.1 (Fin.ext h)
      have hprod : (i.val + 1) * (j.val + 1) ≤ 2 := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hi1 <;>
        rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
        · exact absurd (hi0.trans hj0.symm) hne
        · have hj' : j.val = 1 := by omega
          rw [hi0, hj']
        · have hi' : i.val = 1 := by omega
          rw [hi', hj0]
        · exfalso; omega
      omega

/-- For $k < 3$, the Indigenous graph $\mathrm{IG}_k$ is acyclic. -/
theorem indigenousGraph_isAcyclic_of_lt_three {k : ℕ+} (hk : k < 3) :
    (indigenousGraph k).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro u w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hadj0 : (indigenousGraph k).Adj (w.getVert 0) (w.getVert 1) :=
    w.adj_getVert_succ (by omega)
  have hadj1 : (indigenousGraph k).Adj (w.getVert 1) (w.getVert 2) :=
    w.adj_getVert_succ (by omega)
  have hadj2 : (indigenousGraph k).Adj (w.getVert 2) (w.getVert 3) :=
    w.adj_getVert_succ (by omega)
  have h01 : w.getVert 0 ≠ w.getVert 1 := hadj0.ne
  have h12 : w.getVert 1 ≠ w.getVert 2 := hadj1.ne
  have h23 : w.getVert 2 ≠ w.getVert 3 := hadj2.ne
  have h02 : w.getVert 0 ≠ w.getVert 2 :=
    fun h ↦ absurd (hw.getVert_injOn' (by simp) (by simp; omega) h) (by omega)
  rcases indigenousGraph_many_mem_of_adj_of_lt_three hk hadj0 with h0m | h1m
  · rcases indigenousGraph_many_mem_of_adj_of_lt_three hk hadj1 with h1m | h2m
    · exact h01 (h0m.trans h1m.symm)
    · exact h02 (h0m.trans h2m.symm)
  · rcases indigenousGraph_many_mem_of_adj_of_lt_three hk hadj2 with h2m | h3m
    · exact h12 (h1m.trans h2m.symm)
    · by_cases hlen3 : w.length = 3
      · have h30 : w.getVert 3 = w.getVert 0 := by
          rw [← hlen3, w.getVert_length, w.getVert_zero]
        exact h01 ((h30.symm.trans h3m).trans h1m.symm)
      · have h13 : w.getVert 1 ≠ w.getVert 3 :=
          fun h ↦ absurd (hw.getVert_injOn' (by simp; omega) (by simp; omega) h) (by omega)
        exact h13 (h1m.trans h3m.symm)

/-- For $k < 3$, the Indigenous graph $\mathrm{IG}_k$ has no cycles, so its extended girth is
$\infty$. -/
theorem indigenousGraph_egirth_of_lt_three {k : ℕ+} (hk : k < 3) :
    (indigenousGraph k).egirth = ⊤ :=
  SimpleGraph.egirth_eq_top.mpr (indigenousGraph_isAcyclic_of_lt_three hk)

/-- The extended girth of $\mathrm{IG}_k$ is $3$ if $k \ge 3$ and $\infty$ otherwise. -/
theorem indigenousGraph_egirth (k : ℕ+) :
    (indigenousGraph k).egirth = if 3 ≤ k then 3 else ⊤ := by
  split_ifs with hk
  · exact indigenousGraph_egirth_of_three_le hk
  · exact indigenousGraph_egirth_of_lt_three (lt_of_not_ge hk)

/-! ### Clique number and chromatic number -/

/-- The subset of $I_k$ consisting of $m$ together with all $x \in \mathbb{N}_k$ satisfying
$L \le x \le k$. -/
private def upperCliqueFinset (k : ℕ+) (L : ℕ) : Finset (IndigenousPresemiring k) :=
  Finset.univ.filter fun x ↦ L ≤ x.rank

private lemma mem_upperCliqueFinset_iff {k : ℕ+} {L : ℕ} {x : IndigenousPresemiring k} :
    x ∈ upperCliqueFinset k L ↔ L ≤ x.rank := by
  simp [upperCliqueFinset]

private lemma card_upperCliqueFinset {k : ℕ+} {L : ℕ} (h1 : 1 ≤ L) (hL : L ≤ (k : ℕ) + 1) :
    (upperCliqueFinset k L).card = (k : ℕ) + 2 - L := by
  have himg : (upperCliqueFinset k L).image IndigenousPresemiring.rank =
      Finset.Icc L ((k : ℕ) + 1) := by
    ext r
    simp only [Finset.mem_image, mem_upperCliqueFinset_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.rank_le⟩
    · rintro ⟨hrL, hrk⟩
      by_cases hrtop : r = (k : ℕ) + 1
      · refine ⟨.many, ?_, ?_⟩
        · rw [IndigenousPresemiring.rank_many]; omega
        · rw [IndigenousPresemiring.rank_many, hrtop]
      · let i : Fin (k : ℕ) := ⟨r - 1, by omega⟩
        refine ⟨.nat i, ?_, ?_⟩
        · simp only [IndigenousPresemiring.rank_nat, i]; omega
        · simp only [IndigenousPresemiring.rank_nat, i]; omega
  rw [← Finset.card_image_of_injective _ IndigenousPresemiring.rank_injective, himg, Nat.card_Icc]

private lemma isClique_upperCliqueFinset {k : ℕ+} {L : ℕ} (hprod : (k : ℕ) < L * (L + 1)) :
    (indigenousGraph k).IsClique (upperCliqueFinset k L) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_upperCliqueFinset_iff] at ha hb
  cases a with
  | many => exact (indigenousGraph_adj_many_of_ne (Ne.symm hab)).symm
  | nat i =>
    cases b with
    | many => exact indigenousGraph_adj_many_of_ne hab
    | nat j =>
      rw [indigenousGraph_adj_nat_nat_iff]
      have hij : i ≠ j := fun hij ↦ hab (congrArg IndigenousPresemiring.nat hij)
      refine ⟨hij, ?_⟩
      simp only [IndigenousPresemiring.rank_nat] at ha hb
      have hne : i.val + 1 ≠ j.val + 1 := fun h ↦ hij (Fin.ext (by omega))
      rcases lt_trichotomy (i.val + 1) (j.val + 1) with hlt | heq | hgt
      · have hj : L + 1 ≤ j.val + 1 := by omega
        exact lt_of_lt_of_le hprod (Nat.mul_le_mul ha hj)
      · exact absurd heq hne
      · have hi : L + 1 ≤ i.val + 1 := by omega
        have hmul : L * (L + 1) ≤ (i.val + 1) * (j.val + 1) := by
          calc
            L * (L + 1) = (L + 1) * L := Nat.mul_comm _ _
            _ ≤ (i.val + 1) * (j.val + 1) := Nat.mul_le_mul hi hb
        exact lt_of_lt_of_le hprod hmul

/-- Any clique of $\mathrm{IG}_k$ containing $1$ has cardinality at most $2$. -/
private lemma card_le_two_of_one_mem_isClique {k : ℕ+} {s : Finset (IndigenousPresemiring k)}
    (hs : (indigenousGraph k).IsClique s) (h1 : (1 : IndigenousPresemiring k) ∈ s) :
    s.card ≤ 2 := by
  have hsub : s ⊆ ({1, .many} : Finset (IndigenousPresemiring k)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · exact Or.inr (indigenousGraph_adj_one_iff.mp (hs h1 hx (Ne.symm hx1)))
  calc
    s.card ≤ ({1, .many} : Finset (IndigenousPresemiring k)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le _ _

/-- For every $k \ge 2$, the clique number of $\mathrm{IG}_k$ is at most $k$. -/
private lemma indigenousGraph_cliqueNum_le_of_two_le {k : ℕ+} (hk : 2 ≤ k) :
    (indigenousGraph k).cliqueNum ≤ (k : ℕ) := by
  have hk2 : 2 ≤ (k : ℕ) := hk
  obtain ⟨s, hs⟩ := (indigenousGraph k).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_cases h1 : (1 : IndigenousPresemiring k) ∈ s
  · exact le_trans (card_le_two_of_one_mem_isClique hs.isClique h1) hk2
  · have hsub : s ⊆ Finset.univ.erase (1 : IndigenousPresemiring k) := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), Finset.mem_univ x⟩
    calc
      s.card ≤ (Finset.univ.erase (1 : IndigenousPresemiring k)).card := Finset.card_le_card hsub
      _ = Fintype.card (IndigenousPresemiring k) - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ _)
      _ = (k : ℕ) := by
          rw [IndigenousPresemiring.card_eq]
          omega

/-- The clique number of $\mathrm{IG}_1$ is $2$. -/
theorem indigenousGraph_cliqueNum_one : (indigenousGraph 1).cliqueNum = 2 := by
  rw [indigenousGraph_one_eq_top, SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card,
    IndigenousPresemiring.card_eq]
  rfl

/-- The clique number of $\mathrm{IG}_2$ is $2$. -/
theorem indigenousGraph_cliqueNum_two : (indigenousGraph 2).cliqueNum = 2 := by
  refine le_antisymm (indigenousGraph_cliqueNum_le_of_two_le le_rfl) ?_
  have hcl : (indigenousGraph 2).IsClique (upperCliqueFinset 2 2) :=
    isClique_upperCliqueFinset (by change 2 < 2 * 3; decide)
  have hcard : (upperCliqueFinset 2 2).card = 2 :=
    card_upperCliqueFinset (by decide) (by change 2 ≤ 2 + 1; decide)
  rw [← hcard]
  exact hcl.card_le_cliqueNum

/-- The clique number of $\mathrm{IG}_3$ is $3$. -/
theorem indigenousGraph_cliqueNum_three : (indigenousGraph 3).cliqueNum = 3 := by
  refine le_antisymm (indigenousGraph_cliqueNum_le_of_two_le (by decide)) ?_
  have hcl : (indigenousGraph 3).IsClique (upperCliqueFinset 3 2) :=
    isClique_upperCliqueFinset (by change 3 < 2 * 3; decide)
  have hcard : (upperCliqueFinset 3 2).card = 3 :=
    card_upperCliqueFinset (by decide) (by change 2 ≤ 3 + 1; decide)
  rw [← hcard]
  exact hcl.card_le_cliqueNum

/-- The clique number of $\mathrm{IG}_4$ is $4$. -/
theorem indigenousGraph_cliqueNum_four : (indigenousGraph 4).cliqueNum = 4 := by
  refine le_antisymm (indigenousGraph_cliqueNum_le_of_two_le (by decide)) ?_
  have hcl : (indigenousGraph 4).IsClique (upperCliqueFinset 4 2) :=
    isClique_upperCliqueFinset (by change 4 < 2 * 3; decide)
  have hcard : (upperCliqueFinset 4 2).card = 4 :=
    card_upperCliqueFinset (by decide) (by change 2 ≤ 4 + 1; decide)
  rw [← hcard]
  exact hcl.card_le_cliqueNum

/-- For every positive integer $k$, the clique number of $\mathrm{IG}_k$ is at least
$\lfloor k / 2 \rfloor + 1$. -/
theorem indigenousGraph_cliqueNum_ge (k : ℕ+) :
    (k : ℕ) / 2 + 1 ≤ (indigenousGraph k).cliqueNum := by
  by_cases hk5 : 5 ≤ (k : ℕ)
  · let L : ℕ := (k : ℕ) - (k : ℕ) / 2
    have hL1 : 1 ≤ L := by simp only [L]; omega
    have hLk : L ≤ (k : ℕ) + 1 := by simp only [L]; omega
    have hprod : (k : ℕ) < L * (L + 1) := by
      rcases Nat.even_or_odd (k : ℕ) with ⟨α, hα⟩ | ⟨α, hα⟩
      · have hLα : L = α := by simp only [L]; omega
        rw [hLα, hα]
        nlinarith
      · have hLα : L = α + 1 := by simp only [L]; omega
        rw [hLα, hα]
        nlinarith
    have hcl : (indigenousGraph k).IsClique (upperCliqueFinset k L) :=
      isClique_upperCliqueFinset hprod
    have hcard : (upperCliqueFinset k L).card = (k : ℕ) / 2 + 2 := by
      rw [card_upperCliqueFinset hL1 hLk]
      simp only [L]
      omega
    have hle := hcl.card_le_cliqueNum
    rw [hcard] at hle
    omega
  · have hkpos : 1 ≤ (k : ℕ) := k.pos
    have hcases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 3 ∨ (k : ℕ) = 4 := by omega
    rcases hcases with hkv | hkv | hkv | hkv
    · have hk1 : k = 1 := PNat.eq hkv
      subst hk1
      rw [indigenousGraph_cliqueNum_one]
      decide
    · have hk2 : k = 2 := PNat.eq hkv
      subst hk2
      rw [indigenousGraph_cliqueNum_two]
      decide
    · have hk3 : k = 3 := PNat.eq hkv
      subst hk3
      rw [indigenousGraph_cliqueNum_three]
      decide
    · have hk4 : k = 4 := PNat.eq hkv
      subst hk4
      rw [indigenousGraph_cliqueNum_four]
      decide

/-- For every positive integer $k$, the chromatic number of $\mathrm{IG}_k$ is at least
$\lfloor k / 2 \rfloor + 1$. -/
theorem indigenousGraph_chromaticNumber_ge (k : ℕ+) :
    (((k : ℕ) / 2 + 1 : ℕ) : ℕ∞) ≤ (indigenousGraph k).chromaticNumber :=
  le_trans (Nat.cast_le.mpr (indigenousGraph_cliqueNum_ge k))
    SimpleGraph.cliqueNum_le_chromaticNumber

end Papers.arxiv_2412_02118
