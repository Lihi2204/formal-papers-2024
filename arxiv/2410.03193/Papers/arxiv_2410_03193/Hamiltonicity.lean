module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.HamiltonianPath
public import Papers.arxiv_2410_03193.HamiltonianCycle
public import Papers.arxiv_2410_03193.HamiltonianCycleOdd

import Mathlib.Tactic

/-!
# Hamiltonicity Summary Corollary and Metallic Specializations

This module formalizes Corollary 3 and the metallic-cube
specializations from Section 8 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under
standard Lean axioms:

* **Hamiltonian path for every dimension (`hasHamiltonianPath_horadamCube_all`,
  `hasHamiltonianPath_horadamCube_zero`)**: every Horadam cube $\Pi^{a,b}_n$ with $a \ge 1$ and
  $b \ge 0$ contains a Hamiltonian path (including the trivial one-vertex graph $\Pi^{a,b}_0$ for
  all $a, b \ge 0$);
* **Hamiltonian cycle criterion (Corollary 3, `isHamiltonian_horadamCube_of_even_card`,
  `corollary_hamiltonicity`)**: whenever $a \ge 1$, $b \ge 0$, $n > 2$, and
  `|V(Π^{a,b}_n)|` is even, $\Pi^{a,b}_n$ is Hamiltonian;
* **Metallic specializations (`b = 1`)**: `hasHamiltonianPath_metallicCube`,
  `isHamiltonian_metallicCube_even`, and `isHamiltonian_metallicCube_odd` (`main.tex` lines
  1200 and 1363);
* **Sharpness and odd-order non-Hamiltonicity**: `not_isHamiltonian_horadamCube_two_two_two`
  (showing $n = 2$ can have even order $6$ without being Hamiltonian) and
  `not_isHamiltonian_horadamCube_of_odd_card` (bipartite odd-order graphs with at least $3$
  vertices are not Hamiltonian, applying in particular to $a$ odd, $b$ even).

## Main declarations

* `Papers.arxiv_2410_03193.hasHamiltonianPath_horadamCube_zero`
* `Papers.arxiv_2410_03193.hasHamiltonianPath_horadamCube_all`
* `Papers.arxiv_2410_03193.isHamiltonian_horadamCube_of_even_card`
* `Papers.arxiv_2410_03193.corollary_hamiltonicity`
* `Papers.arxiv_2410_03193.hasHamiltonianPath_metallicCube`
* `Papers.arxiv_2410_03193.isHamiltonian_metallicCube_even`
* `Papers.arxiv_2410_03193.isHamiltonian_metallicCube_odd`
* `Papers.arxiv_2410_03193.not_isHamiltonian_horadamCube_two_two_two`
* `Papers.arxiv_2410_03193.not_isHamiltonian_horadamCube_of_odd_card`

## Source correspondence

Corresponds to Section 8 lines 1200 and 1356–1365 of `main.tex`
(`arXiv:2410.03193v1`), including Corollary 3.

## Formalization notes

Corollary 3 (`\label{cor: Hamiltonicity}`, `main.tex` line 1357) inherits the standing Section 2
condition $a, b \ge 0$, yet requires $a \ge 1$ for $n \ge 1$ (`DiscrepancyWitnesses.lean`
documents the empty graph $\Pi^{0,2}_3$ of even order $0$, which is neither traceable nor
Hamiltonian, as well as $\Pi^{0,2}_1$ and $\Pi^{0,1}_3$). For $a \ge 1$ and $b = 0$, Corollary 3
remains true via $\Pi^{a,0}_n \simeq_g P_a^{\square n}$.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Hamiltonian paths for all dimensions and Corollary 3 -/

/-- The trivial zero-dimensional Horadam cube $\Pi^{a,b}_0$ contains a Hamiltonian path for all
`a b : ℕ`. -/
theorem hasHamiltonianPath_horadamCube_zero (a b : ℕ) :
    (horadamCube a b 0).HasHamiltonianPath := by
  exact ⟨default, default, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩

/-- **Corollary 3 (Hamiltonian path part)**: for all `1 ≤ a`, `b : ℕ`, and every `n : ℕ`
(including `n = 0`), the Horadam cube $\Pi^{a,b}_n$ contains a Hamiltonian path. -/
theorem hasHamiltonianPath_horadamCube_all {a b : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (horadamCube a b n).HasHamiltonianPath := by
  by_cases hb : 1 ≤ b
  · exact ⟨hamEnd a b n ha hb, hamStart a b n ha hb, horadamHamWalk a b n ha hb,
      horadamHamWalk_isHamiltonian a b n ha hb⟩
  · have hb0 : b = 0 := by omega
    subst hb0
    exact hasHamiltonianPath_horadamCube_zero_right ha n

/-- **Corollary 3 (Hamiltonian cycle part)**: for `1 ≤ a`, `b : ℕ`, and `2 < n`, if the number
of vertices `Fintype.card (HoradamVertex a b n)` is even, then $\Pi^{a,b}_n$ is Hamiltonian. -/
theorem isHamiltonian_horadamCube_of_even_card {a b n : ℕ} (ha : 1 ≤ a)
    (hn : 2 < n) (heven : Even (Fintype.card (HoradamVertex a b n))) :
    (horadamCube a b n).IsHamiltonian := by
  rw [card_horadamVertex, horadamCount_even_iff (by omega)] at heven
  rcases heven with ⟨haE, hbE⟩ | ⟨haE, hbO, hnO⟩ | ⟨haO, hbO, hn3⟩
  · have ha2 : 2 ≤ a := by obtain ⟨t, ht⟩ := haE; omega
    exact isHamiltonian_horadamCube_even_even haE hbE ha2 (by omega)
  · have ha2 : 2 ≤ a := by obtain ⟨t, ht⟩ := haE; omega
    exact isHamiltonian_horadamCube_even_odd haE hbO ha2 hnO (by omega)
  · have hm : 3 * ((n + 1) / 3) - 1 = n ∧ 2 ≤ (n + 1) / 3 := by omega
    rw [← hm.1]
    exact isHamiltonian_horadamCube_odd_odd haO hbO hm.2

/-- **Corollary 3**: for all `1 ≤ a`, `b : ℕ`, and `n : ℕ`, the
Horadam cube $\Pi^{a,b}_n$ contains a Hamiltonian path, and if `2 < n` and
`Even (Fintype.card (HoradamVertex a b n))`, then $\Pi^{a,b}_n$ is Hamiltonian. -/
theorem corollary_hamiltonicity {a b n : ℕ} (ha : 1 ≤ a) :
    (horadamCube a b n).HasHamiltonianPath ∧
      (2 < n → Even (Fintype.card (HoradamVertex a b n)) →
        (horadamCube a b n).IsHamiltonian) :=
  ⟨hasHamiltonianPath_horadamCube_all ha n,
    fun hn heven ↦ isHamiltonian_horadamCube_of_even_card ha hn heven⟩

/-! ### 2. Metallic cube (`b = 1`) specializations -/

/-- Every metallic cube $\Pi^{a,1}_n$ with `1 ≤ a` contains a Hamiltonian path. -/
theorem hasHamiltonianPath_metallicCube {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (horadamCube a 1 n).HasHamiltonianPath :=
  hasHamiltonianPath_horadamCube_all ha n

/-- When `a` is even (`2 ≤ a`) and `3 ≤ n` is odd, the metallic cube $\Pi^{a,1}_n$ is
Hamiltonian (`main.tex` line 1200). -/
theorem isHamiltonian_metallicCube_even {a n : ℕ} (ha : Even a) (ha2 : 2 ≤ a)
    (hn_odd : Odd n) (hn3 : 3 ≤ n) :
    (horadamCube a 1 n).IsHamiltonian :=
  isHamiltonian_horadamCube_even_odd ha odd_one ha2 hn_odd hn3

/-- When `a` is odd and `2 ≤ k`, the metallic cube $\Pi^{a,1}_{3k - 1}$ is Hamiltonian
(`main.tex` line 1363). -/
theorem isHamiltonian_metallicCube_odd {a k : ℕ} (ha : Odd a) (hk : 2 ≤ k) :
    (horadamCube a 1 (3 * k - 1)).IsHamiltonian :=
  isHamiltonian_horadamCube_odd_odd ha odd_one hk

/-! ### 3. Sharpness of `2 < n` and non-Hamiltonicity for odd order -/

private lemma two_le_degree_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsHamiltonian)
    (hcard : 3 ≤ Fintype.card V) (w : V) : 2 ≤ G.degree w := by
  obtain ⟨u, p, hp⟩ := hG (by omega : Fintype.card V ≠ 1)
  have hw : w ∈ p.support := hp.mem_support w
  let q := p.rotate w hw
  have hq : q.IsCycle := hp.isCycle.rotate hw
  have hne : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
  have hadj1 : q.snd ∈ G.neighborFinset w :=
    (mem_neighborFinset G w q.snd).mpr (q.adj_snd hq.not_nil)
  have hadj2 : q.penultimate ∈ G.neighborFinset w :=
    (mem_neighborFinset G w q.penultimate).mpr (q.adj_penultimate hq.not_nil).symm
  have hsub : ({q.snd, q.penultimate} : Finset V) ⊆ G.neighborFinset w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h2 : ({q.snd, q.penultimate} : Finset V).card = 2 := Finset.card_pair hne
  rw [← card_neighborFinset_eq_degree, ← h2]
  exact Finset.card_le_card hsub

/-- Sharpness of `2 < n` in Corollary 3: $\Pi^{2,2}_2$ has even order `6`, yet vertex `03` has
degree `1`, so $\Pi^{2,2}_2$ is not Hamiltonian. -/
theorem not_isHamiltonian_horadamCube_two_two_two :
    Fintype.card (HoradamVertex 2 2 2) = 6 ∧
      Even (Fintype.card (HoradamVertex 2 2 2)) ∧
      ¬ (horadamCube 2 2 2).IsHamiltonian := by
  have hcard : Fintype.card (HoradamVertex 2 2 2) = 6 := by
    rw [card_horadamVertex, horadamCount_add_two, horadamCount_one, horadamCount_zero]
  have hev : Even (Fintype.card (HoradamVertex 2 2 2)) := by
    rw [hcard]
    decide
  refine ⟨hcard, hev, fun hH ↦ ?_⟩
  let v03 : HoradamVertex 2 2 2 :=
    ⟨![0, 3], (isHoradamList_ofFn_iff (by decide : 1 ≤ 2) _).mpr (by decide)⟩
  have hdeg2 := two_le_degree_of_isHamiltonian hH (by omega) v03
  have hdeg1 : (horadamCube 2 2 2).degree v03 = 1 := by
    let hv02 : HoradamVertex 2 2 2 :=
      ⟨![0, 2], (isHoradamList_ofFn_iff (by decide : 1 ≤ 2) _).mpr (by decide)⟩
    have hnf : (horadamCube 2 2 2).neighborFinset v03 = {hv02} := by
      ext u
      rw [mem_neighborFinset, Finset.mem_singleton, horadamCube_adj_iff_sum_natAbs_eq_one]
      constructor
      · intro hu
        apply Subtype.ext
        ext i
        have hu' := (isHoradamList_ofFn_iff (by decide : 1 ≤ 2) u.1).mp u.2
        rw [Fin.sum_univ_two] at hu
        have h0 : u.1 0 < 4 := hu'.1 0
        have h1 : u.1 1 < 4 := hu'.1 1
        have hp : 2 ≤ u.1 1 → u.1 0 = 0 := fun hle ↦ by
          obtain ⟨j, hj1, hj0⟩ := hu'.2 1 hle
          have hj : j = 0 := Fin.ext (by omega)
          exact hj ▸ hj0
        have hv03_0 : v03.1 0 = 0 := rfl
        have hv03_1 : v03.1 1 = 3 := rfl
        rw [hv03_0, hv03_1] at hu
        have hu0 : u.1 0 = 0 := by omega
        have hu1 : u.1 1 = 2 := by omega
        fin_cases i
        · exact hu0
        · exact hu1
      · intro hu_eq
        rw [hu_eq, Fin.sum_univ_two]
        decide
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  omega

private lemma even_length_closed_walk_of_coloring_fin2 {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), p.length % 2 = 0 ↔ c u = c v
  | _, _, .nil => by simp
  | u, v, .cons hadj q => by
    have hne : c u ≠ c _ := c.valid hadj
    have ih := even_length_closed_walk_of_coloring_fin2 c q
    rw [SimpleGraph.Walk.length_cons]
    have hfin : ∀ x y z : Fin 2, x ≠ y → (x = z ↔ y ≠ z) := by decide
    rw [hfin _ _ (c v) hne]
    omega

/-- Since every Horadam cube is bipartite, no Horadam cube with odd vertex count `≥ 3` is
Hamiltonian; in particular, when `a` is odd, `b` is even, and `3 ≤ horadamCount a b n`,
$\Pi^{a,b}_n$ is not Hamiltonian. -/
theorem not_isHamiltonian_horadamCube_of_odd_card {a b n : ℕ}
    (hodd : Odd (horadamCount a b n)) (h3 : 3 ≤ horadamCount a b n) :
    ¬ (horadamCube a b n).IsHamiltonian := by
  intro hH
  have hcard : Fintype.card (HoradamVertex a b n) = horadamCount a b n := card_horadamVertex a b n
  obtain ⟨u, p, hp⟩ := hH (by omega)
  have hev := (even_length_closed_walk_of_coloring_fin2 (horadamGraphColoring a b n) p).mpr rfl
  rw [hp.length_eq, hcard] at hev
  obtain ⟨t, ht⟩ := hodd
  omega

end Papers.arxiv_2410_03193
