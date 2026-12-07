module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08924.RateHalfFundamental

/-!
# Directed Graph Characterization and Non-Fundamental Recovery Recursion for $\mathcal{G}_k$

Directed-graph characterization of recovery of $E_{1,2}$ over $\mathbb{F}_2$ (Figure 3,
`main.tex:1056-1118`), its sharp two-mode span criterion together with small
counterexamples at $k = 4$ showing why the literal wording at `main.tex:1061, 1118` requires repair,
all base cases and the recursive lower bound for $\beta_N(\mathcal{G}_k, s)$ in Proposition 5.7
(`\label{prop:recN}`, `main.tex:1039-1054`), and the unified piecewise lower bound matching
`BinomialAsymptotics.rateHalf_chooseSub_pascal_reduction` from Section 5 of
*The Geometry of Codes for Random Access in DNA Storage* (`arXiv:2411.08924v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08924.recE12Vertices`, `Papers.arxiv_2411_08924.recE12BlueEdge`,
  `Papers.arxiv_2411_08924.recE12RedEdge`, `Papers.arxiv_2411_08924.RecE12BluePath`,
  `Papers.arxiv_2411_08924.RecE12RedPath`, `Papers.arxiv_2411_08924.ReachE0`,
  `Papers.arxiv_2411_08924.ReachE1`: directed graph $G_k$ for recovering $E_{1,2}$ and the two
  monochromatic target-reachability predicates.
* `Papers.arxiv_2411_08924.mem_span_e12_iff_sharp`,
  `Papers.arxiv_2411_08924.not_mem_span_e12_iff_sharp`: sharp characterization of when a subset
  $S \subseteq \mathrm{Fin}(2k)$ avoiding $E_{1,2}$ spans $E_{1,2}$ over $\mathbb{F}_2$, plus
  four concrete $k = 4$ counterexamples (`e12_span_e1_e2_four`, `e12_span_all_other_cyclic_four`,
  `e12_span_e23_e3_e4_e41_four`, `e12_not_mem_span_e23_e2_four`).
* `Papers.arxiv_2411_08924.betaNRateHalf_one`, `Papers.arxiv_2411_08924.betaNRateHalf_two_one`,
  `Papers.arxiv_2411_08924.betaNRateHalf_s_one`,
  `Papers.arxiv_2411_08924.betaNRateHalf_two_ge_two`,
  `Papers.arxiv_2411_08924.betaNRateHalf_three_two`,
  `Papers.arxiv_2411_08924.betaNRateHalf_three_three`,
  `Papers.arxiv_2411_08924.betaNRateHalf_of_ge`: exact base-case and vanishing formulas for
  $\beta_N(\mathcal{G}_k, s)$ over $\mathbb{F}_2$.
* `Papers.arxiv_2411_08924.betaNRateHalf_rec_ge`, `Papers.arxiv_2411_08924.betaNRateHalf_ge`:
  recursive lower bound for $k \ge 4$ and unified piecewise lower bound.

## Source correspondence

* Section 5: Proposition 5.7 (`\label{prop:recN}`, `main.tex:1039-1128`),
  directed graph $G_k$ and Figure 3 (`\label{fig:rece12}`, `main.tex:1056-1118`).

## Formalization Notes

* `main.tex:1061` (item `(iv)` in the description of $G_k$): writes $2 \le i \le k - 1$ (1-based,
  corresponding to $E_{2,3}$ having red edge to $E_2$), whereas Figure 3 omits an edge from
  $E_{2,3}$ to $E_2$ and `{E_{2,3}, E_2}` does not span $E_{1,2}$ (`e12_not_mem_span_e23_e2_four`);
  the red edges start at $E_{3,4}$ ($2 \le i$ in 0-based indexing).
* `main.tex:1118`: asserts a bijection with subsets avoiding monochromatic paths from
  $\{E_{2,3}, E_{k,1}\}$ to $\{E_1, E_2\}$, which misses both `{E_1, E_2}` itself and the two
  cyclic-complement recovery modes (`(∀ r ≥ 1, cycIdx r ∈ S)` and blue-prefix-to-$E_1$ plus
  red-suffix-to-$E_2$ paths); `mem_span_e12_iff_sharp` gives the sharp equivalence.
-/

public section

namespace Papers.arxiv_2411_08924

section RecE12Graph

/-- The vertex set $\mathcal{G}_k \setminus \{E_{1,2}\}$ of the directed graph $G_k$ for recovering
$E_{1,2}$, represented as indices in $\mathrm{Fin}(2k)$. -/
def recE12Vertices (k : ℕ) : Finset (Fin (2 * k)) :=
  if hk : 0 < k then Finset.univ.erase (cycIdx ⟨0, hk⟩) else ∅
theorem recE12Vertices_def (k : ℕ) :
    recE12Vertices k = if hk : 0 < k then Finset.univ.erase (cycIdx ⟨0, hk⟩) else ∅ := by rfl
theorem recE12Vertices_of_pos {k : ℕ} (hk : 0 < k) :
    recE12Vertices k = Finset.univ.erase (cycIdx ⟨0, hk⟩) := by simp [recE12Vertices_def, hk]
@[simp] theorem mem_recE12Vertices_iff {k : ℕ} (hk : 0 < k) (j : Fin (2 * k)) :
    j ∈ recE12Vertices k ↔ j ≠ cycIdx ⟨0, hk⟩ := by
  rw [recE12Vertices_of_pos hk, Finset.mem_erase, and_iff_left (Finset.mem_univ j)]
theorem card_recE12Vertices {k : ℕ} (hk : 0 < k) : (recE12Vertices k).card = 2 * k - 1 := by
  rw [recE12Vertices_of_pos hk, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Outgoing blue directed edges in the recovery graph $G_k$ for $E_{1,2}$: for $1 \le i < k - 1$,
the cyclic sum vertex $E_{i+1, i+2}$ has blue edges to $E_{i+2}$ and $E_{i+2, i+3}$, and for
$i \ge 2$, the fundamental vertex $E_{i+1}$ has a blue edge to $E_1$. -/
def recE12BlueEdge (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  (∃ (i : Fin k) (_ : 1 ≤ i.val) (h1 : i.val + 1 < k),
    u = cycIdx i ∧ (v = fundIdx ⟨i.val + 1, h1⟩ ∨ v = cycIdx ⟨i.val + 1, h1⟩)) ∨
  (∃ (i : Fin k) (_ : 2 ≤ i.val) (h0 : 0 < k), u = fundIdx i ∧ v = fundIdx ⟨0, h0⟩)
theorem recE12BlueEdge_def (k : ℕ) (u v : Fin (2 * k)) :
    recE12BlueEdge k u v ↔
      (∃ (i : Fin k) (_ : 1 ≤ i.val) (h1 : i.val + 1 < k),
        u = cycIdx i ∧ (v = fundIdx ⟨i.val + 1, h1⟩ ∨ v = cycIdx ⟨i.val + 1, h1⟩)) ∨
      (∃ (i : Fin k) (_ : 2 ≤ i.val) (h0 : 0 < k), u = fundIdx i ∧ v = fundIdx ⟨0, h0⟩) := by rfl

/-- Outgoing red directed edges in the recovery graph $G_k$ for $E_{1,2}$: for $i \ge 2$, the
cyclic sum vertex $E_{i+1, i+2}$ has red edges to $E_{i+1}$ and $E_{i, i+1}$, and the fundamental
vertex $E_{i+1}$ has a red edge to $E_2$. -/
def recE12RedEdge (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  (∃ (i : Fin k) (_ : 2 ≤ i.val),
    u = cycIdx i ∧ (v = fundIdx i ∨ v = cycIdx ⟨i.val - 1, by omega⟩)) ∨
  (∃ (i : Fin k) (_ : 2 ≤ i.val) (h1 : 1 < k), u = fundIdx i ∧ v = fundIdx ⟨1, h1⟩)
theorem recE12RedEdge_def (k : ℕ) (u v : Fin (2 * k)) :
    recE12RedEdge k u v ↔
      (∃ (i : Fin k) (_ : 2 ≤ i.val),
        u = cycIdx i ∧ (v = fundIdx i ∨ v = cycIdx ⟨i.val - 1, by omega⟩)) ∨
      (∃ (i : Fin k) (_ : 2 ≤ i.val) (h1 : 1 < k), u = fundIdx i ∧ v = fundIdx ⟨1, h1⟩) := by rfl

/-- Existence of a directed blue path from $u$ to $v$ inside a vertex subset $V$. -/
def RecE12BluePath (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) : Prop :=
  u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12BlueEdge k x y) u v
theorem recE12BluePath_def (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) :
    RecE12BluePath k V u v ↔ u ∈ V ∧ v ∈ V ∧
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12BlueEdge k x y) u v := by rfl

/-- Existence of a directed red path from $u$ to $v$ inside a vertex subset $V$. -/
def RecE12RedPath (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) : Prop :=
  u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12RedEdge k x y) u v
theorem recE12RedPath_def (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) :
    RecE12RedPath k V u v ↔ u ∈ V ∧ v ∈ V ∧
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12RedEdge k x y) u v := by rfl

/-- Reachability of $E_1$ from within $S$: either $E_1 \in S$, or $S$ contains a red suffix
$\{E_{m+1}, E_{m+1, m+2}, \dots, E_{k, 1}\}$ for some $m \ge 2$ (equivalently,
$\{E_2\} \cup S$ contains a directed red path from $E_{k,1}$ to $E_2$). -/
def ReachE0 (k : ℕ) (S : Finset (Fin (2 * k))) : Prop :=
  (∃ hk : 0 < k, fundIdx ⟨0, hk⟩ ∈ S) ∨
    ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ S
theorem reachE0_def (k : ℕ) (S : Finset (Fin (2 * k))) :
    ReachE0 k S ↔ (∃ hk : 0 < k, fundIdx ⟨0, hk⟩ ∈ S) ∨
      ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ S := by
  rfl

/-- Reachability of $E_2$ from within $S$: either $E_2 \in S$, or $S$ contains a blue prefix
$\{E_{2,3}, \dots, E_{m, m+1}, E_{m+1}\}$ for some $m \ge 2$ (equivalently, $\{E_1\} \cup S$
contains a directed blue path from $E_{2,3}$ to $E_1$). -/
def ReachE1 (k : ℕ) (S : Finset (Fin (2 * k))) : Prop :=
  (∃ hk : 1 < k, fundIdx ⟨1, hk⟩ ∈ S) ∨
    ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧ ∀ t : Fin k, 1 ≤ t.val → t.val < m.val → cycIdx t ∈ S
theorem reachE1_def (k : ℕ) (S : Finset (Fin (2 * k))) :
    ReachE1 k S ↔ (∃ hk : 1 < k, fundIdx ⟨1, hk⟩ ∈ S) ∨
      ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧
        ∀ t : Fin k, 1 ≤ t.val → t.val < m.val → cycIdx t ∈ S := by rfl

private lemma reflTransGen_e12Blue_steps {k : ℕ} (hk : 2 ≤ k) (V : Finset (Fin (2 * k))) :
    ∀ (d : ℕ) (_ : 1 ≤ d) (hd : d < k), (∀ r : Fin k, 1 ≤ r.val → r.val ≤ d → cycIdx r ∈ V) →
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12BlueEdge k x y)
        (cycIdx ⟨1, by omega⟩) (cycIdx ⟨d, hd⟩)
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, _, _ => .refl
  | d + 2, _, h, hall =>
      (reflTransGen_e12Blue_steps hk V (d + 1) (by omega) (by omega)
        fun r hr1 hr2 ↦ hall r hr1 (by omega)).tail
        ⟨hall ⟨d + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
          hall ⟨d + 2, h⟩ (by dsimp; omega) (by dsimp; omega),
          Or.inl ⟨⟨d + 1, by omega⟩, by dsimp; omega, h, rfl, Or.inr rfl⟩⟩

private lemma recE12BlueEdge_from_fundIdx_iff {k : ℕ} (u v : Fin (2 * k))
    {i : Fin k} (hu : u = fundIdx i) :
    recE12BlueEdge k u v ↔ ∃ (_ : 2 ≤ i.val) (h0 : 0 < k), v = fundIdx ⟨0, h0⟩ := by
  rw [recE12BlueEdge_def, hu]; refine ⟨?_, fun ⟨hi, h0, hv⟩ ↦ Or.inr ⟨i, hi, h0, rfl, hv⟩⟩
  rintro (⟨r, _, _, hEq, _⟩ | ⟨r, hr, h0, hEq, hv⟩)
  · exact absurd hEq (fundIdx_ne_cycIdx i r)
  · obtain rfl := fundIdx_injective hEq; exact ⟨hr, h0, hv⟩

/-- For $k \ge 3$, $S$ contains a directed blue path from $E_{2,3}$ to $E_1$ iff $S$ contains
$E_1$ together with a blue prefix $\{E_{2,3}, \dots, E_{m, m+1}, E_{m+1}\}$ for some $m \ge 2$. -/
theorem recE12BluePath_cycIdx_one_fundIdx_zero_iff {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin (2 * k))) :
    RecE12BluePath k S (cycIdx ⟨1, by omega⟩) (fundIdx ⟨0, by omega⟩) ↔
      fundIdx ⟨0, by omega⟩ ∈ S ∧
        ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧
          ∀ t : Fin k, 1 ≤ t.val → t.val < m.val → cycIdx t ∈ S := by
  rw [recE12BluePath_def]; refine ⟨fun ⟨hc1, hf0, hp⟩ ↦ ⟨hf0, ?_⟩, fun ⟨hf0, m, hm, hfm, hall⟩ ↦ ?_⟩
  · have haux : ∀ w, Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ recE12BlueEdge k x y)
        (cycIdx ⟨1, by omega⟩) w →
        (∃ b : Fin k, 1 ≤ b.val ∧ w = cycIdx b ∧
          ∀ r : Fin k, 1 ≤ r.val → r.val ≤ b.val → cycIdx r ∈ S) ∨
        (∃ m : Fin k, 2 ≤ m.val ∧ (w = fundIdx m ∨ w = fundIdx ⟨0, by omega⟩) ∧
          fundIdx m ∈ S ∧ ∀ r : Fin k, 1 ≤ r.val → r.val < m.val → cycIdx r ∈ S) := by
      intro w hpw; induction hpw with
      | refl => exact Or.inl ⟨⟨1, by omega⟩, le_rfl, rfl, fun r hr1 hr2 ↦ by
          rw [show r = ⟨1, by omega⟩ from Fin.ext (by dsimp at hr1 hr2 ⊢; omega)]; exact hc1⟩
      | @tail x y _ hstep ih =>
        rcases hstep with ⟨_, hyS, hblue⟩
        rcases ih with ⟨b, hb1, rfl, hprev⟩ | ⟨m, hm, hwm, hfm, hprev⟩
        · rcases hblue with ⟨i, hi1, hi, hbi, rfl | rfl⟩ | ⟨i, _, _, hbi, _⟩
          · obtain rfl := cycIdx_injective hbi
            exact Or.inr ⟨⟨b.val + 1, hi⟩, by dsimp; omega, Or.inl rfl, hyS,
              fun r hr1 hr2 ↦ hprev r hr1 (by dsimp at hr2; omega)⟩
          · obtain rfl := cycIdx_injective hbi
            refine Or.inl ⟨⟨b.val + 1, hi⟩, by dsimp; omega, rfl, fun r hr1 hr2 ↦ ?_⟩
            by_cases hle : r.val ≤ b.val
            · exact hprev r hr1 hle
            · exact (show r = ⟨b.val + 1, hi⟩ from Fin.ext (by dsimp at hr2 ⊢; omega)) ▸ hyS
          · exact absurd hbi (cycIdx_ne_fundIdx b i)
        · rcases hwm with rfl | rfl
          · rcases (recE12BlueEdge_from_fundIdx_iff _ y rfl).mp hblue with ⟨_, _, rfl⟩
            exact Or.inr ⟨m, hm, Or.inr rfl, hfm, hprev⟩
          · rcases (recE12BlueEdge_from_fundIdx_iff _ y rfl).mp hblue with ⟨h0, _, _⟩
            exact absurd h0 (by dsimp; omega)
    rcases haux _ hp with ⟨b, _, hEq, _⟩ | ⟨m, hm, hwm, hfm, hprev⟩
    · exact absurd hEq (fundIdx_ne_cycIdx _ b)
    · rcases hwm with hEq | _
      · have := congr_arg Fin.val (fundIdx_injective hEq); dsimp at this; omega
      · exact ⟨m, hm, hfm, hprev⟩
  · have hsteps := reflTransGen_e12Blue_steps (by omega) S (m.val - 1) (by omega) (by omega)
      fun r hr1 hr2 ↦ hall r hr1 (by omega)
    have h1 : Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ recE12BlueEdge k x y)
        (cycIdx ⟨1, by omega⟩) (fundIdx m) :=
      hsteps.tail ⟨hall ⟨m.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hfm,
        Or.inl ⟨⟨m.val - 1, by omega⟩, by dsimp; omega, by dsimp; omega, rfl,
          Or.inl (congr_arg fundIdx (Fin.ext (by dsimp; omega)))⟩⟩
    exact ⟨hall ⟨1, by omega⟩ le_rfl hm, hf0,
      h1.tail ⟨hfm, hf0, Or.inr ⟨m, hm, by omega, rfl, rfl⟩⟩⟩

private lemma reflTransGen_e12Red_steps {k : ℕ} (hk : 3 ≤ k) (V : Finset (Fin (2 * k))) :
    ∀ (d : ℕ) (_ : d ≤ k - 2), (∀ r : Fin k, k - 1 - d ≤ r.val → cycIdx r ∈ V) →
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE12RedEdge k x y)
        (cycIdx ⟨k - 1, by omega⟩) (cycIdx ⟨k - 1 - d, by omega⟩)
  | 0, _, _ => by rw [show (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from rfl]
  | d + 1, hd, hall =>
      (reflTransGen_e12Red_steps hk V d (by omega) fun r hr ↦ hall r (by omega)).tail
        ⟨hall ⟨k - 1 - d, by omega⟩ (by dsimp; omega),
          hall ⟨k - 1 - (d + 1), by omega⟩ (by dsimp; omega),
          Or.inl ⟨⟨k - 1 - d, by omega⟩, by dsimp; omega, rfl,
            Or.inr (congr_arg cycIdx (Fin.ext (by dsimp; omega)))⟩⟩

private lemma recE12RedEdge_from_fundIdx_iff {k : ℕ} (u v : Fin (2 * k))
    {i : Fin k} (hu : u = fundIdx i) :
    recE12RedEdge k u v ↔ ∃ (_ : 2 ≤ i.val) (h1 : 1 < k), v = fundIdx ⟨1, h1⟩ := by
  rw [recE12RedEdge_def, hu]; refine ⟨?_, fun ⟨hi, h1, hv⟩ ↦ Or.inr ⟨i, hi, h1, rfl, hv⟩⟩
  rintro (⟨r, _, hEq, _⟩ | ⟨r, hr, h1, hEq, hv⟩)
  · exact absurd hEq (fundIdx_ne_cycIdx i r)
  · obtain rfl := fundIdx_injective hEq; exact ⟨hr, h1, hv⟩

/-- For $k \ge 3$, $S$ contains a directed red path from $E_{k,1}$ to $E_2$ iff $S$ contains $E_2$
together with a red suffix $\{E_{m+1}, E_{m+1, m+2}, \dots, E_{k, 1}\}$ for some $m \ge 2$. -/
theorem recE12RedPath_cycIdx_last_fundIdx_one_iff {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin (2 * k))) :
    RecE12RedPath k S (cycIdx ⟨k - 1, by omega⟩) (fundIdx ⟨1, by omega⟩) ↔
      fundIdx ⟨1, by omega⟩ ∈ S ∧
        ∃ m : Fin k, 2 ≤ m.val ∧ fundIdx m ∈ S ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ S := by
  rw [recE12RedPath_def]; refine ⟨fun ⟨hcl, hf1, hp⟩ ↦ ⟨hf1, ?_⟩, fun ⟨hf1, m, hm, hfm, hall⟩ ↦ ?_⟩
  · have haux : ∀ w, Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ recE12RedEdge k x y)
        (cycIdx ⟨k - 1, by omega⟩) w →
        (∃ b : Fin k, 1 ≤ b.val ∧ w = cycIdx b ∧ ∀ r : Fin k, b.val ≤ r.val → cycIdx r ∈ S) ∨
        (∃ m : Fin k, 2 ≤ m.val ∧ (w = fundIdx m ∨ w = fundIdx ⟨1, by omega⟩) ∧
          fundIdx m ∈ S ∧ ∀ r : Fin k, m.val ≤ r.val → cycIdx r ∈ S) := by
      intro w hpw; induction hpw with
      | refl => exact Or.inl ⟨⟨k - 1, by omega⟩, by dsimp; omega, rfl, fun r hr ↦ by
          rw [show r = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp at hr ⊢; omega)]; exact hcl⟩
      | @tail x y _ hstep ih =>
        rcases hstep with ⟨_, hyS, hred⟩
        rcases ih with ⟨b, hb1, rfl, hprev⟩ | ⟨m, hm, hwm, hfm, hprev⟩
        · rcases hred with ⟨i, hi2, hbi, rfl | rfl⟩ | ⟨i, _, _, hbi, _⟩
          · obtain rfl := cycIdx_injective hbi
            exact Or.inr ⟨b, hi2, Or.inl rfl, hyS, hprev⟩
          · obtain rfl := cycIdx_injective hbi
            refine Or.inl ⟨⟨b.val - 1, by omega⟩, by dsimp; omega, rfl, fun r hr ↦ ?_⟩
            by_cases hge : b.val ≤ r.val
            · exact hprev r hge
            · exact (show r = ⟨b.val - 1, by omega⟩ from Fin.ext (by dsimp at hr ⊢; omega)) ▸ hyS
          · exact absurd hbi (cycIdx_ne_fundIdx b i)
        · rcases hwm with rfl | rfl
          · rcases (recE12RedEdge_from_fundIdx_iff _ y rfl).mp hred with ⟨_, _, rfl⟩
            exact Or.inr ⟨m, hm, Or.inr rfl, hfm, hprev⟩
          · rcases (recE12RedEdge_from_fundIdx_iff _ y rfl).mp hred with ⟨h1, _, _⟩
            exact absurd h1 (by dsimp; omega)
    rcases haux _ hp with ⟨b, _, hEq, _⟩ | ⟨m, hm, hwm, hfm, hprev⟩
    · exact absurd hEq (fundIdx_ne_cycIdx _ b)
    · rcases hwm with hEq | _
      · have := congr_arg Fin.val (fundIdx_injective hEq); dsimp at this; omega
      · exact ⟨m, hm, hfm, hprev⟩
  · have hsteps := reflTransGen_e12Red_steps hk S (k - 1 - m.val) (by omega)
      fun r hr ↦ hall r (by omega)
    rw [show (⟨k - 1 - (k - 1 - m.val), by omega⟩ : Fin k) = m from Fin.ext (by dsimp; omega)]
      at hsteps
    have h1 : Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ recE12RedEdge k x y)
        (cycIdx ⟨k - 1, by omega⟩) (fundIdx m) :=
      hsteps.tail ⟨hall m le_rfl, hfm, Or.inl ⟨m, hm, rfl, Or.inl rfl⟩⟩
    exact ⟨hall ⟨k - 1, by omega⟩ (by dsimp; omega), hf1,
      h1.tail ⟨hfm, hf1, Or.inr ⟨m, hm, by omega, rfl, rfl⟩⟩⟩

/-- For $k \ge 3$, `ReachE0 k S` holds iff $E_1 \in S$ or $\{E_2\} \cup S$ contains a directed red
path from $E_{k,1}$ to $E_2$. -/
theorem reachE0_iff_redPath {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin (2 * k))) :
    ReachE0 k S ↔ fundIdx ⟨0, by omega⟩ ∈ S ∨
      RecE12RedPath k (insert (fundIdx ⟨1, by omega⟩) S)
        (cycIdx ⟨k - 1, by omega⟩) (fundIdx ⟨1, by omega⟩) := by
  rw [reachE0_def, recE12RedPath_cycIdx_last_fundIdx_one_iff hk]; refine or_congr ?_ ?_
  · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  · rw [and_iff_right (Finset.mem_insert_self _ _)]
    refine exists_congr fun m ↦ and_congr_right fun hm ↦ and_congr ?_ ?_
    · rw [Finset.mem_insert, or_iff_right (fundIdx_injective.ne
        (Fin.ne_of_val_ne (by dsimp; omega)))]
    · exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
        by rw [Finset.mem_insert, or_iff_right (cycIdx_ne_fundIdx t _)]

/-- For $k \ge 3$, `ReachE1 k S` holds iff $E_2 \in S$ or $\{E_1\} \cup S$ contains a directed blue
path from $E_{2,3}$ to $E_1$. -/
theorem reachE1_iff_bluePath {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin (2 * k))) :
    ReachE1 k S ↔ fundIdx ⟨1, by omega⟩ ∈ S ∨
      RecE12BluePath k (insert (fundIdx ⟨0, by omega⟩) S)
        (cycIdx ⟨1, by omega⟩) (fundIdx ⟨0, by omega⟩) := by
  rw [reachE1_def, recE12BluePath_cycIdx_one_fundIdx_zero_iff hk]; refine or_congr ?_ ?_
  · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  · rw [and_iff_right (Finset.mem_insert_self _ _)]
    refine exists_congr fun m ↦ and_congr_right fun hm ↦ and_congr ?_ ?_
    · rw [Finset.mem_insert, or_iff_right (fundIdx_injective.ne
        (Fin.ne_of_val_ne (by dsimp; omega)))]
    · exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        by rw [Finset.mem_insert, or_iff_right (cycIdx_ne_fundIdx t _)]

private lemma subset_sum_rateHalfVec_apply' {k : ℕ} (hk2 : 2 ≤ k)
    (A B : Finset (Fin k)) (c : Fin k) :
    (∑ j ∈ A.image fundIdx ∪ B.image cycIdx, rateHalfVec (ZMod 2) k j) c =
      (if c ∈ A then 1 else 0) +
        ((if c ∈ B then 1 else 0) + (if cyclicPred c ∈ B then 1 else 0)) := by
  have hdisj : Disjoint (A.image fundIdx) (B.image cycIdx) := Finset.disjoint_left.mpr fun x hA hB ↦
    by rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
       rcases Finset.mem_image.mp hB with ⟨r, _, hEq⟩; exact cycIdx_ne_fundIdx r i hEq
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ fundIdx_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ cycIdx_injective h)]
  simp only [rateHalfVec_fundIdx, rateHalfVec_cycIdx hk2, Finset.sum_add_distrib, Finset.sum_apply,
    Pi.add_apply, Pi.single_apply]
  have hsum (P : Fin k → Prop) [DecidablePred P] (X : Finset (Fin k))
      (hU : ∃! i, P i) (i₀ : Fin k) (hi₀ : P i₀) :
      (∑ r ∈ X, if P r then (1 : ZMod 2) else 0) = if i₀ ∈ X then 1 else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ ite_eq_right_iff.mpr fun hPr ↦
          absurd (hU.unique hPr hi₀) hr) (absurd h), ite_eq_left_iff.mpr fun hn ↦ absurd hi₀ hn]
    · exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun hPr ↦
        absurd (hU.unique hPr hi₀ ▸ hr) h
  rw [hsum (fun i ↦ c = i) A ⟨c, rfl, fun _ h ↦ h.symm⟩ c rfl,
    hsum (fun r ↦ c = r) B ⟨c, rfl, fun _ h ↦ h.symm⟩ c rfl,
    hsum (fun r ↦ c = cyclicSucc r) B ⟨cyclicPred c, (cyclicSucc_cyclicPred c).symm,
      fun r hr ↦ by rw [hr, cyclicPred_cyclicSucc]⟩ (cyclicPred c) (cyclicSucc_cyclicPred c).symm]

private lemma cyclicPred_zero_eq' {k : ℕ} (hk : 0 < k) :
    cyclicPred (⟨0, hk⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)])

private lemma cyclicPred_of_pos' {k : ℕ} (c : Fin k) (hc : 1 ≤ c.val) :
    cyclicPred c = ⟨c.val - 1, by omega⟩ :=
  Fin.ext (by simp only [val_cyclicPred]; rw [show c.val + (k - 1) = (c.val - 1) + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])

private lemma zmod2_three_ite_eq_zero' {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] :
    (P ↔ (Q ↔ ¬R)) →
      (if P then (1 : ZMod 2) else 0) + ((if Q then 1 else 0) + (if R then 1 else 0)) = 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;> decide

private lemma reachE0_exists_sum {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (h0 : ReachE0 k S) :
    ∃ T ⊆ S, ∑ j ∈ T, rateHalfVec (ZMod 2) k j = Pi.single ⟨0, by omega⟩ (1 : ZMod 2) := by
  have hk0 : 0 < k := by omega
  rcases h0 with ⟨_, hf0⟩ | ⟨m, hm, hfm, hall⟩
  · exact ⟨{fundIdx ⟨0, hk0⟩}, Finset.singleton_subset_iff.mpr hf0, by simp⟩
  · let B := Finset.univ.filter (fun t : Fin k ↦ m.val ≤ t.val)
    refine ⟨({m} : Finset (Fin k)).image fundIdx ∪ B.image cycIdx, fun x hx ↦ ?_, funext fun c ↦ ?_⟩
    · rcases Finset.mem_union.mp hx with h | h <;>
        rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
      · exact (Finset.mem_singleton.mp hi) ▸ hfm
      · exact hall i (Finset.mem_filter.mp hi).2
    · rw [subset_sum_rateHalfVec_apply' (by omega)]
      by_cases hc0 : c.val = 0
      · rw [show c = ⟨0, hk0⟩ from Fin.ext hc0, cyclicPred_zero_eq' hk0, Pi.single_eq_same]
        have hm0 : (⟨0, hk0⟩ : Fin k) ∉ ({m} : Finset (Fin k)) := by
          simp [Fin.ext_iff]; omega
        have h0B : (⟨0, hk0⟩ : Fin k) ∉ B := fun h ↦ by
          have hmle := (Finset.mem_filter.mp h).2
          exact absurd hmle (by change ¬m.val ≤ 0; omega)
        have hlB : (⟨k - 1, by omega⟩ : Fin k) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := m.is_lt; omega⟩
        simp [hm0, h0B, hlB]
      · rw [cyclicPred_of_pos' c (by omega),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        refine zmod2_three_ite_eq_zero' ?_
        simp only [B, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]
        omega

private lemma reachE1_exists_sum {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (h1 : ReachE1 k S) :
    ∃ T ⊆ S, ∑ j ∈ T, rateHalfVec (ZMod 2) k j = Pi.single ⟨1, by omega⟩ (1 : ZMod 2) := by
  have hk0 : 0 < k := by omega
  rcases h1 with ⟨_, hf1⟩ | ⟨m, hm, hfm, hall⟩
  · exact ⟨{fundIdx ⟨1, by omega⟩}, Finset.singleton_subset_iff.mpr hf1, by simp⟩
  · let B := Finset.univ.filter (fun t : Fin k ↦ 1 ≤ t.val ∧ t.val < m.val)
    refine ⟨({m} : Finset (Fin k)).image fundIdx ∪ B.image cycIdx, fun x hx ↦ ?_, funext fun c ↦ ?_⟩
    · rcases Finset.mem_union.mp hx with h | h <;>
        rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
      · exact (Finset.mem_singleton.mp hi) ▸ hfm
      · have := Finset.mem_filter.mp hi; exact hall i this.2.1 this.2.2
    · rw [subset_sum_rateHalfVec_apply' (by omega)]
      by_cases hc0 : c.val = 0
      · rw [show c = ⟨0, hk0⟩ from Fin.ext hc0, cyclicPred_zero_eq' hk0,
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        have hm0 : (⟨0, hk0⟩ : Fin k) ∉ ({m} : Finset (Fin k)) := by
          simp [Fin.ext_iff]; omega
        have h0B : (⟨0, hk0⟩ : Fin k) ∉ B := by simp [B]
        have hlB : (⟨k - 1, by omega⟩ : Fin k) ∉ B := fun h ↦ by
          have hlt := (Finset.mem_filter.mp h).2.2
          have := m.is_lt; change k - 1 < m.val at hlt; omega
        simp [hm0, h0B, hlB]
      · rw [cyclicPred_of_pos' c (by omega)]
        by_cases hc1 : c.val = 1
        · have h_pred : (⟨c.val - 1, by omega⟩ : Fin k) = ⟨0, hk0⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h_pred, show c = ⟨1, by omega⟩ from Fin.ext hc1, Pi.single_eq_same]
          have hm1 : (⟨1, by omega⟩ : Fin k) ∉ ({m} : Finset (Fin k)) := by
            simp [Fin.ext_iff]; omega
          have h1B : (⟨1, by omega⟩ : Fin k) ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hm⟩
          have h0B : (⟨0, hk0⟩ : Fin k) ∉ B := by simp [B]
          simp [hm1, h1B, h0B]
        · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          refine zmod2_three_ite_eq_zero' ?_
          simp only [B, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff]
          omega

private lemma path_mem_powerset_sum_e0_to_e1 {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (h0 : ReachE0 k S) (h1 : ReachE1 k S) :
    ∃ T ∈ S.powerset,
      ∑ j ∈ T, rateHalfVec (ZMod 2) k j = rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) := by
  classical
  rcases reachE0_exists_sum hk h0 with ⟨T₀, hT₀S, hsum0⟩
  rcases reachE1_exists_sum hk h1 with ⟨T₁, hT₁S, hsum1⟩
  refine ⟨symmDiff T₀ T₁, Finset.mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hT₀S h
    · exact hT₁S h
  · rw [rateHalfVec_cycIdx (by omega), show cyclicSucc (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ from
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])]
    have hsym (X Y : Finset (Fin (2 * k))) (f : Fin (2 * k) → Fin k → ZMod 2) :
        ∑ j ∈ symmDiff X Y, f j = (∑ j ∈ X, f j) + (∑ j ∈ Y, f j) := by
      have hsplit (A B : Finset (Fin (2 * k))) :
          ∑ j ∈ A, f j = (∑ j ∈ A \ B, f j) + ∑ j ∈ A ∩ B, f j := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
      rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]; ext c
      have hx := congr_fun (hsplit X Y) c; have hy := congr_fun (hsplit Y X) c
      rw [Finset.inter_comm] at hy; simp only [Finset.sum_apply, Pi.add_apply] at hx hy ⊢
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [hx, hy]; calc (∑ j ∈ X \ Y, f j c) + (∑ j ∈ Y \ X, f j c)
          = (∑ j ∈ X \ Y, f j c) + (∑ j ∈ Y \ X, f j c) +
              ((∑ j ∈ X ∩ Y, f j c) + (∑ j ∈ X ∩ Y, f j c)) := by rw [h2, add_zero]
        _ = _ := by ring
    rw [hsym T₀ T₁ (rateHalfVec (ZMod 2) k), hsum0, hsum1]

/-- **Sharp characterization of recovering $E_{1,2}$ over $\mathbb{F}_2$** ($k \ge 3$): for any
subset $S \subseteq \mathrm{Fin}(2k)$ with $E_{1,2} \notin S$, $E_{1,2}$ lies in the span of
$S$ if and only if either $S$ contains all other cyclic sum points $\{E_{2,3}, \dots, E_{k,1}\}$
or $S$ satisfies both `ReachE0 k S` and `ReachE1 k S`. -/
theorem mem_span_e12_iff_sharp {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (hc0 : cycIdx ⟨0, by omega⟩ ∉ S) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∈
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      (∀ r : Fin k, 1 ≤ r.val → cycIdx r ∈ S) ∨ (ReachE0 k S ∧ ReachE1 k S) := by
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [mem_span_image_finset_zmod2_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨T, hTS, hsum⟩; rw [Finset.mem_powerset] at hTS
    let A : Finset (Fin k) := Finset.univ.filter (fundIdx · ∈ T)
    let B : Finset (Fin k) := Finset.univ.filter (cycIdx · ∈ T)
    have hT_eq : T = A.image fundIdx ∪ B.image cycIdx := by
      ext j; rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [A, B, cycIdx_ne_fundIdx, fundIdx_ne_cycIdx]
    have hcoord (c : Fin k) : (if c ∈ A then (1 : ZMod 2) else 0) +
        ((if c ∈ B then 1 else 0) + (if cyclicPred c ∈ B then 1 else 0)) =
        rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) c := by
      rw [← hsum, hT_eq, subset_sum_rateHalfVec_apply' hk2]
    have hc1 : cyclicSucc (⟨0, hk0⟩ : Fin k) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
    have hv0 : rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) ⟨0, hk0⟩ = 1 := by
      rw [rateHalfVec_cycIdx hk2, Pi.add_apply, Pi.single_eq_same, hc1,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; decide
    have hv1 : rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) ⟨1, by omega⟩ = 1 := by
      rw [rateHalfVec_cycIdx hk2, Pi.add_apply, hc1, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; decide
    have hv_gt (c : Fin k) (hc : 2 ≤ c.val) :
        rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) c = 0 := by
      rw [rateHalfVec_cycIdx hk2, Pi.add_apply, hc1,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; decide
    have h0B : (⟨0, hk0⟩ : Fin k) ∉ B := fun h0 ↦ hc0 (hTS (Finset.mem_filter.mp h0).2)
    by_cases hAll : ∀ r : Fin k, 1 ≤ r.val → r ∈ B
    · exact Or.inl fun r hr ↦ hTS (Finset.mem_filter.mp (hAll r hr)).2
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases h0A : (⟨0, hk0⟩ : Fin k) ∈ A
        · exact Or.inl ⟨hk0, hTS (Finset.mem_filter.mp h0A).2⟩
        · have hc0 := hcoord ⟨0, hk0⟩
          rw [hv0, cyclicPred_zero_eq' hk0] at hc0
          simp only [h0A, h0B, ↓reduceIte, zero_add] at hc0
          have hlastB : (⟨k - 1, by omega⟩ : Fin k) ∈ B := by
            by_contra hnot; simp [hnot] at hc0
          let M : Finset (Fin k) := Finset.univ.filter (· ∉ B)
          have hM : M.Nonempty := ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0B⟩⟩
          let r₀ := M.max' hM; have hr₀B : r₀ ∉ B := (Finset.mem_filter.mp (Finset.max'_mem M hM)).2
          have hr₀_lt : r₀.val + 1 < k := by
            by_contra hge; have := r₀.is_lt
            exact hr₀B (by
              rw [show r₀ = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hlastB)
          let m : Fin k := ⟨r₀.val + 1, hr₀_lt⟩
          have hgeB (r : Fin k) (hr : m.val ≤ r.val) : r ∈ B := by
            by_contra hrB
            have := Fin.le_def.mp
              (Finset.le_max' M r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrB⟩))
            dsimp [m] at hr; omega
          have hm2 : 2 ≤ m.val := by
            by_contra hlt
            have hm1 : m.val = 1 := by dsimp [m] at hlt ⊢; omega
            exact hAll fun r hr ↦ hgeB r (by omega)
          have hcm := hcoord m
          rw [hv_gt m hm2, cyclicPred_of_pos' m (by omega),
            show (⟨m.val - 1, by omega⟩ : Fin k) = r₀ from Fin.ext (by dsimp [m])] at hcm
          have hmA : m ∈ A := by
            by_contra hmA; simp [hmA, hgeB m le_rfl, hr₀B] at hcm
          exact Or.inr ⟨m, hm2, hTS (Finset.mem_filter.mp hmA).2,
            fun t ht ↦ hTS (Finset.mem_filter.mp (hgeB t ht)).2⟩
      · by_cases h1A : (⟨1, by omega⟩ : Fin k) ∈ A
        · exact Or.inl ⟨by omega, hTS (Finset.mem_filter.mp h1A).2⟩
        · have hc1 := hcoord ⟨1, by omega⟩
          rw [hv1, cyclicPred_of_pos' ⟨1, by omega⟩ le_rfl,
            show (⟨1 - 1, by omega⟩ : Fin k) = ⟨0, hk0⟩ from Fin.ext rfl] at hc1
          simp only [h1A, h0B, ↓reduceIte, zero_add, add_zero] at hc1
          have h1B : (⟨1, by omega⟩ : Fin k) ∈ B := by
            by_contra hnot; simp [hnot] at hc1
          let M : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ 1 ≤ r.val ∧ r ∉ B)
          have hM : M.Nonempty := by
            push Not at hAll; rcases hAll with ⟨r, hr1, hrB⟩
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hrB⟩⟩
          let m := M.min' hM; have hmM := (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
          have hmB : m ∉ B := hmM.2
          have hm2 : 2 ≤ m.val := by
            by_contra hlt
            have hm1 : m = ⟨1, by omega⟩ := Fin.ext (by dsimp [m] at hlt ⊢; have := hmM.1; omega)
            rw [hm1] at hmB; exact hmB h1B
          have hltB (r : Fin k) (hr1 : 1 ≤ r.val) (hrm : r.val < m.val) : r ∈ B := by
            by_contra hrB
            have := Fin.le_def.mp
              (Finset.min'_le M r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hrB⟩))
            omega
          have hcm := hcoord m
          rw [hv_gt m hm2, cyclicPred_of_pos' m (by omega)] at hcm
          have hpmB : (⟨m.val - 1, by omega⟩ : Fin k) ∈ B :=
            hltB _ (by dsimp; omega) (by dsimp; omega)
          have hmA : m ∈ A := by
            by_contra hmA; simp [hmA, hmB, hpmB] at hcm
          exact Or.inr ⟨m, hm2, hTS (Finset.mem_filter.mp hmA).2,
            fun t ht1 htm ↦ hTS (Finset.mem_filter.mp (hltB t ht1 htm)).2⟩
  · rintro (hall | ⟨h0, h1⟩)
    · refine ⟨(Finset.univ.filter (1 ≤ ·.val)).image cycIdx, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact hall r (Finset.mem_filter.mp hr).2
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ cycIdx_injective h)]
        ext c
        have hsumc : (∑ r ∈ Finset.univ.filter (1 ≤ ·.val), rateHalfVec (ZMod 2) k (cycIdx r) c) =
            (∑ r : Fin k, rateHalfVec (ZMod 2) k (cycIdx r) c) -
              rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) c := by
          have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin k)))
            (f := fun r : Fin k ↦ rateHalfVec (ZMod 2) k (cycIdx r) c) (a := ⟨0, hk0⟩)
            (Finset.mem_univ _)
          have hfilt : Finset.univ.erase (⟨0, hk0⟩ : Fin k) =
              Finset.univ.filter (1 ≤ ·.val) := by
            ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
              true_and, ne_eq, Fin.ext_iff]; omega
          rw [← hfilt, ← hsplit, add_sub_cancel_left]
        have htot : (∑ r : Fin k, rateHalfVec (ZMod 2) k (cycIdx r) c) = 0 := by
          have h0 := subset_sum_rateHalfVec_apply' (k := k) hk2 ∅ Finset.univ c
          simp only [Finset.image_empty, Finset.empty_union, Finset.mem_univ, ↓reduceIte,
            Finset.notMem_empty, zero_add] at h0
          rw [Finset.sum_image (fun _ _ _ _ h ↦ cycIdx_injective h)] at h0
          have hsum_eval : (∑ j ∈ Finset.univ, rateHalfVec (ZMod 2) k (cycIdx j)) c =
              ∑ j ∈ Finset.univ, rateHalfVec (ZMod 2) k (cycIdx j) c := Finset.sum_apply c _ _
          rw [← hsum_eval, h0]; decide
        rw [Finset.sum_apply, hsumc, htot, zero_sub]
        have hneg : ∀ a : ZMod 2, -a = a := by decide
        exact hneg _
    · exact path_mem_powerset_sum_e0_to_e1 hk h0 h1

/-- Sharp characterization of subsets failing to recover $E_{1,2}$ over $\mathbb{F}_2$ ($k \ge 3$)
in terms of avoiding all-cyclic sets and avoiding `ReachE0 ∧ ReachE1`. -/
theorem not_mem_span_e12_iff_sharp {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (hc0 : cycIdx ⟨0, by omega⟩ ∉ S) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      (∃ r : Fin k, 1 ≤ r.val ∧ cycIdx r ∉ S) ∧ ¬(ReachE0 k S ∧ ReachE1 k S) := by
  rw [mem_span_e12_iff_sharp hk hc0, not_or, not_forall]; simp only [not_imp]

/-- Directed-graph form of `mem_span_e12_iff_sharp` over $\mathbb{F}_2$ ($k \ge 3$) when
$E_{1,2} \notin S$. -/
theorem mem_span_e12_iff_paths {k : ℕ} (hk : 3 ≤ k) {S : Finset (Fin (2 * k))}
    (hc0 : cycIdx ⟨0, by omega⟩ ∉ S) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∈
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      (∀ r : Fin k, 1 ≤ r.val → cycIdx r ∈ S) ∨
        ((fundIdx ⟨0, by omega⟩ ∈ S ∨
            RecE12RedPath k (insert (fundIdx ⟨1, by omega⟩) S)
              (cycIdx ⟨k - 1, by omega⟩) (fundIdx ⟨1, by omega⟩)) ∧
          (fundIdx ⟨1, by omega⟩ ∈ S ∨
            RecE12BluePath k (insert (fundIdx ⟨0, by omega⟩) S)
              (cycIdx ⟨1, by omega⟩) (fundIdx ⟨0, by omega⟩))) := by
  rw [mem_span_e12_iff_sharp hk hc0, reachE0_iff_redPath hk, reachE1_iff_bluePath hk]

end RecE12Graph

section CounterexamplesFour

/-- At $k = 4$, $\{E_1, E_2\}$ spans $E_{1,2}$ despite containing neither $E_{2,3}$ nor $E_{4,1}$,
providing a counterexample to the literal monochromatic-path wording. -/
theorem e12_span_e1_e2_four :
    rateHalfVec (ZMod 2) 4 (cycIdx ⟨0, by omega⟩) ∈
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) 4 ''
        (({fundIdx (0 : Fin 4), fundIdx 1} : Finset (Fin (2 * 4))) : Set (Fin (2 * 4)))) := by
  rw [mem_span_image_finset_zmod2_iff]
  refine ⟨{fundIdx (0 : Fin 4), fundIdx 1}, Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
  rw [Finset.sum_pair (fundIdx_injective.ne (by decide)), rateHalfVec_fundIdx, rateHalfVec_fundIdx,
    rateHalfVec_cycIdx (by omega), show cyclicSucc (⟨0, by omega⟩ : Fin 4) = ⟨1, by omega⟩ from
      Fin.ext (by simp)]
  rfl

/-- At $k = 4$, $\{E_{2,3}, E_{3,4}, E_{4,1}\}$ spans $E_{1,2}$ despite containing neither $E_1$
nor $E_2$. -/
theorem e12_span_all_other_cyclic_four :
    rateHalfVec (ZMod 2) 4 (cycIdx ⟨0, by omega⟩) ∈
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) 4 ''
        (({cycIdx (1 : Fin 4), cycIdx 2, cycIdx 3} : Finset (Fin (2 * 4))) :
          Set (Fin (2 * 4)))) := by
  rw [mem_span_e12_iff_sharp (by omega) (by simp [Fin.ext_iff])]
  refine Or.inl fun r hr ↦ ?_; fin_cases r <;> simp_all

/-- At $k = 4$, $\{E_{2,3}, E_3, E_4, E_{4,1}\}$ spans $E_{1,2}$ via a blue prefix to $E_3$ and a
red suffix from $E_4$ despite containing neither $E_1$ nor $E_2$. -/
theorem e12_span_e23_e3_e4_e41_four :
    rateHalfVec (ZMod 2) 4 (cycIdx ⟨0, by omega⟩) ∈
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) 4 ''
        (({cycIdx (1 : Fin 4), fundIdx 2, fundIdx 3, cycIdx 3} : Finset (Fin (2 * 4))) :
          Set (Fin (2 * 4)))) := by
  rw [mem_span_e12_iff_sharp (by omega) (by simp [Fin.ext_iff])]
  refine Or.inr ⟨Or.inr ⟨3, by decide, by simp, fun t ht ↦ ?_⟩,
    Or.inr ⟨2, by decide, by simp, fun t ht1 ht2 ↦ ?_⟩⟩
  · fin_cases t <;> simp_all
  · fin_cases t <;> simp_all

/-- At $k = 4$, $\{E_{2,3}, E_2\}$ does not span $E_{1,2}$, confirming that the red edges from
cyclic sum vertices to fundamental points start at $E_{3,4}$ rather than $E_{2,3}$. -/
theorem e12_not_mem_span_e23_e2_four :
    rateHalfVec (ZMod 2) 4 (cycIdx ⟨0, by omega⟩) ∉
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) 4 ''
        (({cycIdx (1 : Fin 4), fundIdx 1} : Finset (Fin (2 * 4))) : Set (Fin (2 * 4)))) := by
  refine not_mem_span_of_sum_coords_eq_zero _ _ _ {0} (fun j hj ↦ ?_) ?_
  · rw [Finset.sum_singleton]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [rateHalfVec_cycIdx (by omega), Pi.add_apply,
        show cyclicSucc (1 : Fin 4) = 2 from Fin.ext (by simp),
        Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), add_zero]
    · rw [rateHalfVec_fundIdx, Pi.single_eq_of_ne (by decide)]
  · rw [Finset.sum_singleton, rateHalfVec_cycIdx (by omega), Pi.add_apply,
      show cyclicSucc (⟨0, by omega⟩ : Fin 4) = ⟨1, by omega⟩ from Fin.ext (by simp),
      show (⟨0, by omega⟩ : Fin 4) = 0 from rfl,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide), add_zero]
    exact one_ne_zero

end CounterexamplesFour

section NonFundamentalBaseCases

private abbrev AvoidsE12 (k : ℕ) (hk : 0 < k) (S : Finset (Fin (2 * k))) : Prop :=
  cycIdx ⟨0, hk⟩ ∉ S ∧ (∃ r : Fin k, 1 ≤ r.val ∧ cycIdx r ∉ S) ∧ ¬(ReachE0 k S ∧ ReachE1 k S)

private lemma not_mem_span_e12_iff_avoidsE12 {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin (2 * k))) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      AvoidsE12 k (by omega) S := by
  by_cases hc0 : cycIdx ⟨0, by omega⟩ ∈ S
  · exact ⟨fun h ↦ absurd (Submodule.subset_span (Set.mem_image_of_mem _ hc0)) h,
      fun h ↦ absurd hc0 h.1⟩
  · rw [not_mem_span_e12_iff_sharp hk hc0]; exact ⟨fun h ↦ ⟨hc0, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma betaNRateHalf_eq_card_computable {k s : ℕ} (hk : 3 ≤ k) :
    betaNRateHalf (ZMod 2) k s =
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
        (⟨k, by omega⟩ : Fin (2 * k)) ∉ S ∧
          (∃ r : Fin k, 1 ≤ r.val ∧ (⟨r.val + k, by omega⟩ : Fin (2 * k)) ∉ S) ∧
          ¬(((⟨0, by omega⟩ : Fin (2 * k)) ∈ S ∨
              ∃ m : Fin k, 2 ≤ m.val ∧ (⟨m.val, by omega⟩ : Fin (2 * k)) ∈ S ∧
                ∀ t : Fin k, m.val ≤ t.val → (⟨t.val + k, by omega⟩ : Fin (2 * k)) ∈ S) ∧
            ((⟨1, by omega⟩ : Fin (2 * k)) ∈ S ∨
              ∃ m : Fin k, 2 ≤ m.val ∧ (⟨m.val, by omega⟩ : Fin (2 * k)) ∈ S ∧
                ∀ t : Fin k, 1 ≤ t.val → t.val < m.val →
                  (⟨t.val + k, by omega⟩ : Fin (2 * k)) ∈ S)))).card := by
  classical
  rw [betaNRateHalf_zmod2_eq_card_filter (by omega)]
  refine congr_arg Finset.card (Finset.ext fun S ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  rw [not_mem_span_e12_iff_avoidsE12 hk]
  simp only [AvoidsE12, ReachE0, ReachE1, fundIdx_def, cycIdx_def, Nat.zero_add,
    show 0 < k by omega, show 1 < k by omega, exists_true_left]

private def rateHalfVecZ2 (k : ℕ) (j : Fin (2 * k)) : Fin k → ZMod 2 :=
  if h : j.val < k then Pi.single ⟨j.val, h⟩ 1
  else if 2 ≤ k then
    Pi.single ⟨j.val - k, by omega⟩ 1 +
      Pi.single ⟨(j.val - k + 1) % k, Nat.mod_lt _ (by omega)⟩ 1
  else Pi.single ⟨j.val - k, by omega⟩ 1

private lemma rateHalfVecZ2_eq (k : ℕ) (j : Fin (2 * k)) :
    rateHalfVec (ZMod 2) k j = rateHalfVecZ2 k j := by
  rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [rateHalfVec_fundIdx]; dsimp [rateHalfVecZ2]; simp [i.is_lt]
  · dsimp [rateHalfVecZ2]; by_cases hk : 2 ≤ k
    · rw [rateHalfVec_cycIdx hk]; split_ifs with h1
      · simp at h1
      · congr 2 <;> ext <;> simp [val_cyclicSucc]
    · rw [rateHalfVec_cycIdx_of_lt_two (lt_of_not_ge hk)]; split_ifs with h1
      · simp at h1
      · congr 1; ext; simp

private lemma betaNRateHalf_eq_card_zmod2_comp {k s : ℕ} (hk : 0 < k) :
    betaNRateHalf (ZMod 2) k s =
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
        ¬∃ T ∈ S.powerset,
          ∑ j ∈ T, rateHalfVecZ2 k j = rateHalfVecZ2 k ⟨k, by omega⟩)).card := by
  classical
  rw [betaNRateHalf_zmod2_eq_card_filter hk]
  have hc0 : cycIdx ⟨0, hk⟩ = ⟨k, by omega⟩ := Fin.ext (by simp)
  refine congr_arg Finset.card (Finset.filter_congr fun S _ ↦ ?_)
  rw [mem_span_image_finset_zmod2_iff, hc0]
  simp_rw [← rateHalfVecZ2_eq k]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_1, s) = 0$ for all $s \ge 1$. -/
theorem betaNRateHalf_one {s : ℕ} (hs : 1 ≤ s) : betaNRateHalf (ZMod 2) 1 s = 0 := by
  classical
  rw [betaNRateHalf_zmod2_eq_card_filter Nat.zero_lt_one, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro S hS hnot; rw [Finset.mem_powersetCard] at hS
  obtain ⟨j, hjS⟩ := Finset.card_pos.mp (by omega : 0 < S.card); refine hnot ?_
  have hjv : rateHalfVec (ZMod 2) 1 j =
      rateHalfVec (ZMod 2) 1 (cycIdx ⟨0, Nat.zero_lt_one⟩) := by
    rw [rateHalfVec_cycIdx_of_lt_two (by omega)]
    rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [rateHalfVec_fundIdx, Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]
    · rw [rateHalfVec_cycIdx_of_lt_two (by omega), Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]
  rw [← hjv]; exact Submodule.subset_span ⟨j, hjS, rfl⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_2, 1) = 2$. -/
theorem betaNRateHalf_two_one : betaNRateHalf (ZMod 2) 2 1 = 2 := by
  rw [betaNRateHalf_eq_card_zmod2_comp (by omega)]; decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_k, 1) = 2k - 1$ for all $k \ge 3$. -/
theorem betaNRateHalf_s_one {k : ℕ} (hk : 3 ≤ k) : betaNRateHalf (ZMod 2) k 1 = 2 * k - 1 := by
  classical
  have hk0 : 0 < k := by omega
  rw [betaNRateHalf_zmod2_eq_card_filter hk0]
  have hEq : (Finset.univ.powersetCard 1).filter (fun S : Finset (Fin (2 * k)) ↦
      rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk0⟩) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k))))) =
      (recE12Vertices k).powersetCard 1 := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_mem_span_e12_iff_avoidsE12 hk, AvoidsE12]
    refine ⟨fun ⟨hc, hc0, _⟩ ↦ ⟨fun x hx ↦ ?_, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨hc, ?_⟩⟩
    · rw [mem_recE12Vertices_iff hk0]; exact fun hEq ↦ hc0 (hEq ▸ hx)
    · rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
      have hxne : x ≠ cycIdx ⟨0, hk0⟩ :=
        (mem_recE12Vertices_iff hk0 x).mp (hsub (Finset.mem_singleton_self x))
      refine ⟨fun h ↦ hxne (Finset.mem_singleton.mp h).symm, ?_, ?_⟩
      · by_cases h1 : x = cycIdx ⟨1, by omega⟩
        · exact ⟨⟨2, by omega⟩, by dsimp; omega, by
            rw [Finset.mem_singleton, h1, cycIdx_eq_iff, Fin.ext_iff]; dsimp; omega⟩
        · exact ⟨⟨1, by omega⟩, le_rfl, by simpa using Ne.symm h1⟩
      · rintro ⟨h0, h1⟩
        have h0x : x = fundIdx ⟨0, hk0⟩ := by
          rcases h0 with ⟨_, h⟩ | ⟨m, _, hfm, hall⟩
          · exact (Finset.mem_singleton.mp h).symm
          · exact absurd ((Finset.mem_singleton.mp hfm).trans
              (Finset.mem_singleton.mp (hall m le_rfl)).symm) (fundIdx_ne_cycIdx m m)
        rcases h1 with ⟨_, h⟩ | ⟨m, hm, hfm, _⟩
        · have := fundIdx_injective (h0x.symm.trans (Finset.mem_singleton.mp h).symm)
          exact Fin.ne_of_val_ne (by dsimp; omega) this
        · have := fundIdx_injective (h0x.symm.trans (Finset.mem_singleton.mp hfm).symm)
          exact absurd (congr_arg Fin.val this) (by dsimp; omega)
  rw [hEq, Finset.card_powersetCard, card_recE12Vertices hk0, Nat.choose_one_right]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_2, s) = 0$ for all $s \ge 2$. -/
theorem betaNRateHalf_two_ge_two {s : ℕ} (hs : 2 ≤ s) : betaNRateHalf (ZMod 2) 2 s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · rw [betaNRateHalf_eq_card_zmod2_comp (by omega)]; decide
  · rcases eq_or_lt_of_le (by omega : 3 ≤ s) with rfl | hs4
    · rw [betaNRateHalf_eq_card_zmod2_comp (by omega)]; decide
    · classical
      rw [betaNRateHalf_zmod2_eq_card_filter (by omega), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro S hS hnot; rw [Finset.mem_powersetCard] at hS
      have hS4 : S = Finset.univ := Finset.eq_univ_of_card S (by
        rw [Fintype.card_fin]; have hle := Finset.card_le_univ S
        rw [Fintype.card_fin] at hle; omega)
      apply hnot; rw [hS4]; exact Submodule.subset_span ⟨cycIdx 0, Finset.mem_univ _, rfl⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_3, 2) = 8$. -/
theorem betaNRateHalf_three_two : betaNRateHalf (ZMod 2) 3 2 = 8 := by
  rw [betaNRateHalf_eq_card_computable (by omega)]; decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_N(\mathcal{G}_3, 3) = 2$. -/
theorem betaNRateHalf_three_three : betaNRateHalf (ZMod 2) 3 3 = 2 := by
  rw [betaNRateHalf_eq_card_computable (by omega)]; decide

/-- Vanishing branch for $k \ge 3$ and $s \ge 2k - 2$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem betaNRateHalf_of_ge {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    betaNRateHalf (ZMod 2) k s = 0 := betaNRateHalf_eq_zero_of_ge (ZMod 2) hk hs

end NonFundamentalBaseCases

section NonFundamentalRecursion

private def case3Emb {k : ℕ} (hk : 4 ≤ k) : Fin (2 * (k - 1)) ↪ Fin (2 * k) where
  toFun u :=
    if u.val = 0 then fundIdx ⟨0, by omega⟩
    else if u.val = 1 then fundIdx ⟨1, by omega⟩
    else if h : u.val < k - 1 then fundIdx ⟨u.val + 1, by omega⟩
    else if u.val = k - 1 then cycIdx ⟨0, by omega⟩
    else cycIdx ⟨u.val - (k - 1) + 1, by omega⟩
  inj' u v h := by
    have hv := congr_arg Fin.val h; dsimp only at hv
    split_ifs at hv <;> simp only [val_fundIdx, val_cycIdx] at hv <;> exact Fin.ext (by omega)

private lemma case3Emb_apply {k : ℕ} (hk : 4 ≤ k) (u : Fin (2 * (k - 1))) :
    case3Emb hk u =
      if u.val = 0 then fundIdx ⟨0, by omega⟩
      else if u.val = 1 then fundIdx ⟨1, by omega⟩
      else if h : u.val < k - 1 then fundIdx ⟨u.val + 1, by omega⟩
      else if u.val = k - 1 then cycIdx ⟨0, by omega⟩
      else cycIdx ⟨u.val - (k - 1) + 1, by omega⟩ := rfl

private lemma case3Emb_fundIdx_zero {k : ℕ} (hk : 4 ≤ k) :
    case3Emb hk (fundIdx ⟨0, by omega⟩) = fundIdx ⟨0, by omega⟩ := by ext; simp [case3Emb_apply]
private lemma case3Emb_fundIdx_one {k : ℕ} (hk : 4 ≤ k) :
    case3Emb hk (fundIdx ⟨1, by omega⟩) = fundIdx ⟨1, by omega⟩ := by ext; simp [case3Emb_apply]
private lemma case3Emb_fundIdx_ge_two {k : ℕ} (hk : 4 ≤ k) (i : Fin (k - 1)) (hi : 2 ≤ i.val) :
    case3Emb hk (fundIdx i) = fundIdx ⟨i.val + 1, by omega⟩ := by
  have hilt := i.is_lt; have hv := val_fundIdx i; ext; rw [case3Emb_apply]
  split_ifs <;> simp only [val_fundIdx, val_cycIdx] <;> omega
private lemma case3Emb_cycIdx_zero {k : ℕ} (hk : 4 ≤ k) :
    case3Emb hk (cycIdx ⟨0, by omega⟩) = cycIdx ⟨0, by omega⟩ := by
  have hv : (cycIdx (⟨0, by omega⟩ : Fin (k - 1))).val = k - 1 := by simp
  ext; rw [case3Emb_apply]; split_ifs <;> simp only [val_fundIdx, val_cycIdx] <;> omega
private lemma case3Emb_cycIdx_pos {k : ℕ} (hk : 4 ≤ k) (i : Fin (k - 1)) (hi : 1 ≤ i.val) :
    case3Emb hk (cycIdx i) = cycIdx ⟨i.val + 1, by omega⟩ := by
  have hilt := i.is_lt; have hv := val_cycIdx i; ext; rw [case3Emb_apply]
  split_ifs <;> simp only [val_fundIdx, val_cycIdx] <;> omega

private lemma case3Emb_ne_target {k : ℕ} (hk : 4 ≤ k) (u : Fin (2 * (k - 1))) :
    case3Emb hk u ≠ cycIdx ⟨1, by omega⟩ ∧ case3Emb hk u ≠ fundIdx ⟨2, by omega⟩ := by
  rw [case3Emb_apply]; split_ifs <;>
    refine ⟨Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩ <;> simp <;> omega

private def case3Proj {k : ℕ} (hk : 4 ≤ k) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k - 1) → ZMod 2) where
  toFun v j :=
    if j.val = 0 then v ⟨0, by omega⟩
    else if j.val = 1 then v ⟨1, by omega⟩ + v ⟨2, by omega⟩
    else v ⟨j.val + 1, by omega⟩
  map_add' _ _ := by ext j; dsimp; split_ifs <;> simp [add_add_add_comm]
  map_smul' _ _ := by ext j; dsimp; split_ifs <;> simp [mul_add]

private lemma case3Proj_single_eq {k : ℕ} (hk : 4 ≤ k) (i : Fin k) (j₀ : Fin (k - 1))
    (h0 : i.val = 0 ↔ j₀.val = 0) (h12 : (i.val = 1 ∨ i.val = 2) ↔ j₀.val = 1)
    (hge : 3 ≤ i.val → j₀.val = i.val - 1) :
    case3Proj hk (Pi.single i (1 : ZMod 2)) = Pi.single j₀ 1 := by
  ext j; dsimp [case3Proj]; simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | decide | omega

private lemma case3Proj_single_zero {k : ℕ} (hk : 4 ≤ k) :
    case3Proj hk (Pi.single ⟨0, by omega⟩ (1 : ZMod 2)) = Pi.single ⟨0, by omega⟩ 1 :=
  case3Proj_single_eq hk ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp) (by simp)

private lemma case3Proj_single_one {k : ℕ} (hk : 4 ≤ k) :
    case3Proj hk (Pi.single ⟨1, by omega⟩ (1 : ZMod 2)) = Pi.single ⟨1, by omega⟩ 1 :=
  case3Proj_single_eq hk ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp) (by simp)

private lemma case3Proj_single_two {k : ℕ} (hk : 4 ≤ k) :
    case3Proj hk (Pi.single ⟨2, by omega⟩ (1 : ZMod 2)) = Pi.single ⟨1, by omega⟩ 1 :=
  case3Proj_single_eq hk ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp) (by simp)

private lemma case3Proj_single_ge_three {k : ℕ} (hk : 4 ≤ k) (i : Fin k) (hi : 3 ≤ i.val) :
    case3Proj hk (Pi.single i (1 : ZMod 2)) = Pi.single ⟨i.val - 1, by omega⟩ 1 :=
  case3Proj_single_eq hk i ⟨i.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) fun _ ↦ rfl

private def case3Lift {k : ℕ} (hk : 4 ≤ k) :
    (Fin (k - 1) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun w c :=
    if c.val = 0 then w ⟨0, by omega⟩
    else if c.val = 1 then w ⟨1, by omega⟩
    else if c.val = 2 then 0
    else w ⟨c.val - 1, by omega⟩
  map_add' _ _ := by ext c; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext c; dsimp; split_ifs <;> simp

private lemma case3Lift_single_zero {k : ℕ} (hk : 4 ≤ k) :
    case3Lift hk (Pi.single ⟨0, by omega⟩ (1 : ZMod 2)) = Pi.single ⟨0, by omega⟩ 1 := by
  ext c; dsimp [case3Lift]
  by_cases h0 : c.val = 0 <;> by_cases h1 : c.val = 1 <;> by_cases h2 : c.val = 2 <;>
    simp [h0, h1, h2, Pi.single_apply, Fin.ext_iff]; omega

private lemma case3Lift_single_one {k : ℕ} (hk : 4 ≤ k) :
    case3Lift hk (Pi.single ⟨1, by omega⟩ (1 : ZMod 2)) = Pi.single ⟨1, by omega⟩ 1 := by
  ext c; dsimp [case3Lift]
  by_cases h0 : c.val = 0 <;> by_cases h1 : c.val = 1 <;> by_cases h2 : c.val = 2 <;>
    simp [h0, h1, h2, Pi.single_apply, Fin.ext_iff]

private lemma case3Lift_single_ge_two {k : ℕ} (hk : 4 ≤ k) (i : Fin (k - 1)) (hi : 2 ≤ i.val) :
    case3Lift hk (Pi.single i (1 : ZMod 2)) = Pi.single ⟨i.val + 1, by omega⟩ 1 := by
  ext c; dsimp [case3Lift]; simp only [Pi.single_apply, Fin.ext_iff]
  by_cases h0 : c.val = 0
  · simp [h0, show (0 : ℕ) ≠ i.val by omega]
  · by_cases h1 : c.val = 1
    · simp [h1, show (1 : ℕ) ≠ i.val by omega, show i.val ≠ 0 by omega]
    · by_cases h2 : c.val = 2
      · simp [h2, show i.val ≠ 1 by omega]
      · simp only [h0, h1, h2, ↓reduceIte]; congr 1; exact propext (by omega)

private lemma mem_span_case3Emb_iff {k : ℕ} (hk : 4 ≤ k) (T : Finset (Fin (2 * (k - 1)))) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∈
        Submodule.span (ZMod 2)
          (rateHalfVec (ZMod 2) k ''
            ((insert (cycIdx ⟨1, by omega⟩) (T.map (case3Emb hk)) : Finset _) : Set _)) ↔
      rateHalfVec (ZMod 2) (k - 1) (cycIdx ⟨0, by omega⟩) ∈
        Submodule.span (ZMod 2)
          (rateHalfVec (ZMod 2) (k - 1) '' (T : Set (Fin (2 * (k - 1))))) := by
  have hc0k : cyclicSucc (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
  have hc0k1 : cyclicSucc (⟨0, by omega⟩ : Fin (k - 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k - 1)])
  have hc1k : cyclicSucc (⟨1, by omega⟩ : Fin k) = ⟨2, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < k)])
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hπ_cyc1 : case3Proj hk (rateHalfVec (ZMod 2) k (cycIdx ⟨1, by omega⟩)) = 0 := by
    rw [rateHalfVec_cycIdx (by omega), hc1k, map_add, case3Proj_single_one, case3Proj_single_two]
    ext j; simp [h2]
  have hπ_emb (u : Fin (2 * (k - 1))) :
      case3Proj hk (rateHalfVec (ZMod 2) k (case3Emb hk u)) = rateHalfVec (ZMod 2) (k - 1) u := by
    rcases eq_fundIdx_or_eq_cycIdx u with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, case3Emb_fundIdx_zero hk,
          rateHalfVec_fundIdx, rateHalfVec_fundIdx, case3Proj_single_zero]
      · by_cases hi1 : i.val = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, case3Emb_fundIdx_one hk,
            rateHalfVec_fundIdx, rateHalfVec_fundIdx, case3Proj_single_one]
        · rw [case3Emb_fundIdx_ge_two hk i (by omega), rateHalfVec_fundIdx, rateHalfVec_fundIdx,
            case3Proj_single_ge_three hk _ (by dsimp; omega)]
          exact congr_arg (Pi.single · (1 : ZMod 2)) (Fin.ext (by dsimp))
    · by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, case3Emb_cycIdx_zero hk,
          rateHalfVec_cycIdx (k := k) (by omega), rateHalfVec_cycIdx (k := k - 1) (by omega),
          hc0k, hc0k1, map_add, case3Proj_single_zero, case3Proj_single_one]
      · rw [case3Emb_cycIdx_pos hk i (by omega), rateHalfVec_cycIdx (k := k) (by omega),
          rateHalfVec_cycIdx (k := k - 1) (by omega), map_add]
        have hleft : case3Proj hk (Pi.single ⟨i.val + 1, by omega⟩ (1 : ZMod 2)) =
            Pi.single i (1 : ZMod 2) := by
          by_cases hi1 : i.val = 1
          · have hi2 : (⟨i.val + 1, by omega⟩ : Fin k) = ⟨2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi2, case3Proj_single_two]; exact congr_arg (Pi.single · 1) (Fin.ext hi1.symm)
          · rw [case3Proj_single_ge_three hk _ (by dsimp; omega)]
            exact congr_arg (Pi.single · 1) (Fin.ext (by dsimp))
        rw [hleft]; congr 1
        by_cases hlast : i.val + 1 = k - 1
        · have hs1 : cyclicSucc (⟨i.val + 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by
            simp only [val_cyclicSucc]; rw [show i.val + 1 + 1 = k by omega, Nat.mod_self])
          have hs2 : cyclicSucc i = ⟨0, by omega⟩ := Fin.ext (by
            simp only [val_cyclicSucc]; rw [hlast, Nat.mod_self])
          rw [hs1, hs2, case3Proj_single_zero]
        · have hs1 : cyclicSucc (⟨i.val + 1, by omega⟩ : Fin k) = ⟨i.val + 2, by omega⟩ :=
            Fin.ext (by simp only [val_cyclicSucc]; exact Nat.mod_eq_of_lt (by omega))
          have hs2 : cyclicSucc i = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by simp only [val_cyclicSucc]; exact Nat.mod_eq_of_lt (by omega))
          rw [hs1, hs2, case3Proj_single_ge_three hk _ (by dsimp; omega)]
          exact congr_arg (Pi.single · 1) (Fin.ext (by dsimp))
  have hπ_target : case3Proj hk (rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩)) =
      rateHalfVec (ZMod 2) (k - 1) (cycIdx ⟨0, by omega⟩) := by
    simpa [case3Emb_cycIdx_zero hk] using hπ_emb (cycIdx ⟨0, by omega⟩)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := Submodule.mem_map_of_mem (f := case3Proj hk) h
    rw [hπ_target, LinearMap.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · rw [hπ_cyc1]; exact Submodule.zero_mem _
    · rcases Finset.mem_map.mp hxT with ⟨u, hu, rfl⟩
      rw [hπ_emb u]; exact Submodule.subset_span (Set.mem_image_of_mem _ hu)
  · have hdiff (u : Fin (2 * (k - 1))) :
        ∃ c : ZMod 2, case3Lift hk (rateHalfVec (ZMod 2) (k - 1) u) +
            c • rateHalfVec (ZMod 2) k (cycIdx ⟨1, by omega⟩) =
          rateHalfVec (ZMod 2) k (case3Emb hk u) := by
      rcases eq_fundIdx_or_eq_cycIdx u with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨0, ?_⟩; rw [zero_smul, add_zero]
        by_cases hi0 : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, case3Emb_fundIdx_zero hk,
            rateHalfVec_fundIdx, rateHalfVec_fundIdx, case3Lift_single_zero]
        · by_cases hi1 : i.val = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, case3Emb_fundIdx_one hk,
              rateHalfVec_fundIdx, rateHalfVec_fundIdx, case3Lift_single_one]
          · rw [case3Emb_fundIdx_ge_two hk i (by omega), rateHalfVec_fundIdx, rateHalfVec_fundIdx,
              case3Lift_single_ge_two hk i (by omega)]
      · by_cases hi0 : i.val = 0
        · refine ⟨0, ?_⟩; rw [zero_smul, add_zero]
          rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, case3Emb_cycIdx_zero hk,
            rateHalfVec_cycIdx (k := k) (by omega), rateHalfVec_cycIdx (k := k - 1) (by omega),
            hc0k, hc0k1, map_add, case3Lift_single_zero, case3Lift_single_one]
        · by_cases hi1 : i.val = 1
          · refine ⟨1, ?_⟩; rw [one_smul]
            rw [show i = ⟨1, by omega⟩ from Fin.ext hi1,
              case3Emb_cycIdx_pos hk ⟨1, by omega⟩ le_rfl,
              rateHalfVec_cycIdx (k := k) (by omega), rateHalfVec_cycIdx (k := k) (by omega),
              rateHalfVec_cycIdx (k := k - 1) (by omega), hc1k,
              show cyclicSucc (⟨1, by omega⟩ : Fin (k - 1)) = ⟨2, by omega⟩ from
                Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < k - 1)]),
              show cyclicSucc (⟨2, by omega⟩ : Fin k) = ⟨3, by omega⟩ from
                Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < k)]),
              map_add, case3Lift_single_one, case3Lift_single_ge_two hk ⟨2, by omega⟩ le_rfl]
            ext c; simp only [Pi.add_apply]
            let v1 : Fin k → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
            let v2 : Fin k → ZMod 2 := Pi.single ⟨2, by omega⟩ 1
            let v3 : Fin k → ZMod 2 := Pi.single ⟨3, by omega⟩ 1
            change (v1 c + v3 c) + (v1 c + v2 c) = v2 c + v3 c
            calc _ = (v1 c + v1 c) + (v2 c + v3 c) := by ring
              _ = _ := by rw [h2 (v1 c), zero_add]
          · refine ⟨0, ?_⟩; rw [zero_smul, add_zero]
            rw [case3Emb_cycIdx_pos hk i (by omega), rateHalfVec_cycIdx (k := k) (by omega),
              rateHalfVec_cycIdx (k := k - 1) (by omega), map_add,
              case3Lift_single_ge_two hk i (by omega)]
            congr 1
            by_cases hlast : i.val + 1 = k - 1
            · have hs1 : cyclicSucc (⟨i.val + 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by
                simp only [val_cyclicSucc]; rw [show i.val + 1 + 1 = k by omega, Nat.mod_self])
              have hs2 : cyclicSucc i = ⟨0, by omega⟩ := Fin.ext (by
                simp only [val_cyclicSucc]; rw [hlast, Nat.mod_self])
              rw [hs1, hs2, case3Lift_single_zero]
            · have hs1 : cyclicSucc (⟨i.val + 1, by omega⟩ : Fin k) = ⟨i.val + 2, by omega⟩ :=
                Fin.ext (by simp only [val_cyclicSucc]; exact Nat.mod_eq_of_lt (by omega))
              have hs2 : cyclicSucc i = ⟨i.val + 1, by omega⟩ :=
                Fin.ext (by simp only [val_cyclicSucc]; exact Nat.mod_eq_of_lt (by omega))
              rw [hs1, hs2, case3Lift_single_ge_two hk ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
    let W := Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k ''
      ((insert (cycIdx ⟨1, by omega⟩) (T.map (case3Emb hk)) : Finset _) : Set _))
    have hι_target : case3Lift hk (rateHalfVec (ZMod 2) (k - 1) (cycIdx ⟨0, by omega⟩)) =
        rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) := by
      rw [rateHalfVec_cycIdx (k := k) (by omega), rateHalfVec_cycIdx (k := k - 1) (by omega),
        hc0k, hc0k1, map_add, case3Lift_single_zero, case3Lift_single_one]
    rw [← hι_target]; have hmap := Submodule.mem_map_of_mem (f := case3Lift hk) h
    rw [LinearMap.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨u, huT, rfl⟩, rfl⟩
    rcases hdiff u with ⟨c, hc⟩
    have hsumW : rateHalfVec (ZMod 2) k (case3Emb hk u) -
        c • rateHalfVec (ZMod 2) k (cycIdx ⟨1, by omega⟩) ∈ W :=
      Submodule.sub_mem W
        (Submodule.subset_span ⟨_, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, huT, rfl⟩),
          rfl⟩)
        (Submodule.smul_mem W c (Submodule.subset_span ⟨_, Finset.mem_insert_self _ _, rfl⟩))
    rwa [← hc, add_sub_cancel_right] at hsumW

private lemma card_case3_mem {k s : ℕ} (hk : 4 ≤ k) (hs : 1 ≤ s)
    (c0 c1 f2 : Fin (2 * k))
    (hc0 : c0 = cycIdx ⟨0, by omega⟩) (hc1 : c1 = cycIdx ⟨1, by omega⟩)
    (hf2 : f2 = fundIdx ⟨2, by omega⟩)
    [DecidablePred (fun V : Finset (Fin (2 * k)) ↦
      rateHalfVec (ZMod 2) k c0 ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (V : Set (Fin (2 * k)))) ∧
      c1 ∈ V ∧ f2 ∉ V)] :
    (((Finset.univ.powersetCard s).filter (fun V : Finset (Fin (2 * k)) ↦
      rateHalfVec (ZMod 2) k c0 ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (V : Set (Fin (2 * k)))) ∧
      c1 ∈ V ∧ f2 ∉ V))).card =
      betaNRateHalf (ZMod 2) (k - 1) (s - 1) := by
  classical
  subst hc0 hc1 hf2
  have hnot_mem (T : Finset (Fin (2 * (k - 1)))) :
      cycIdx ⟨1, by omega⟩ ∉ T.map (case3Emb hk) := by
    rw [Finset.mem_map]; rintro ⟨u, _, hu⟩; exact (case3Emb_ne_target hk u).1 hu
  rw [betaNRateHalf_zmod2_eq_card_filter (by omega : 0 < k - 1)]; symm
  refine Finset.card_bij
    (fun (T : Finset (Fin (2 * (k - 1)))) _ ↦
      insert (cycIdx ⟨1, by omega⟩) (Finset.map (case3Emb hk) T))
    (fun T hT ↦ ?_) (fun T₁ _ T₂ _ hEq ↦ ?_) fun V hV ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem (hnot_mem T), Finset.card_map, hT.1]; omega,
      fun hspan ↦ hT.2 ((mem_span_case3Emb_iff hk T).mp hspan),
      Finset.mem_insert_self _ _, fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact fundIdx_ne_cycIdx _ _ h
        · rcases Finset.mem_map.mp h with ⟨u, _, hu⟩; exact (case3Emb_ne_target hk u).2 hu⟩
  · have h := congr_arg (·.erase (cycIdx ⟨1, by omega⟩)) hEq
    rw [Finset.erase_insert (hnot_mem T₁), Finset.erase_insert (hnot_mem T₂)] at h
    exact Finset.map_injective (case3Emb hk) h
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hV
    let T : Finset (Fin (2 * (k - 1))) := Finset.univ.filter fun u ↦ case3Emb hk u ∈ V
    have hmap : T.map (case3Emb hk) = V.erase (cycIdx ⟨1, by omega⟩) := by
      ext x; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨by rintro ⟨u, huV, rfl⟩; exact ⟨(case3Emb_ne_target hk u).1, huV⟩,
        fun ⟨hne, hxV⟩ ↦ ?_⟩
      have hxf2 : x ≠ fundIdx ⟨2, by omega⟩ := fun h ↦ hV.2.2.2 (h ▸ hxV)
      have hpre : ∃ u : Fin (2 * (k - 1)), case3Emb hk u = x := by
        rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · by_cases hi0 : i.val = 0
          · exact ⟨fundIdx ⟨0, by omega⟩, (case3Emb_fundIdx_zero hk).trans
              (congr_arg fundIdx (Fin.ext (by dsimp; omega)))⟩
          · by_cases hi1 : i.val = 1
            · exact ⟨fundIdx ⟨1, by omega⟩, (case3Emb_fundIdx_one hk).trans
                (congr_arg fundIdx (Fin.ext (by dsimp; omega)))⟩
            · have hi2 : i.val ≠ 2 := fun h ↦ hxf2 (congr_arg fundIdx (Fin.ext h))
              exact ⟨fundIdx ⟨i.val - 1, by omega⟩,
                (case3Emb_fundIdx_ge_two hk _ (by dsimp; omega)).trans
                  (congr_arg fundIdx (Fin.ext (by dsimp; omega)))⟩
        · by_cases hi0 : i.val = 0
          · exact ⟨cycIdx ⟨0, by omega⟩, (case3Emb_cycIdx_zero hk).trans
              (congr_arg cycIdx (Fin.ext (by dsimp; omega)))⟩
          · have hi1 : i.val ≠ 1 := fun h ↦ hne (congr_arg cycIdx (Fin.ext h))
            exact ⟨cycIdx ⟨i.val - 1, by omega⟩,
              (case3Emb_cycIdx_pos hk _ (by dsimp; omega)).trans
                (congr_arg cycIdx (Fin.ext (by dsimp; omega)))⟩
      rcases hpre with ⟨u, rfl⟩; exact ⟨u, hxV, rfl⟩
    have hV_eq : insert (cycIdx ⟨1, by omega⟩) (T.map (case3Emb hk)) = V := by
      rw [hmap, Finset.insert_erase hV.2.2.1]
    refine ⟨T, ?_, hV_eq⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨by rw [← Finset.card_map (case3Emb hk), hmap, Finset.card_erase_of_mem hV.2.2.1, hV.1],
      fun hspan ↦ hV.2.1 ((hV_eq ▸ (mem_span_case3Emb_iff hk T).mpr hspan))⟩

private lemma card_cycGeThree {k : ℕ} (hk : 4 ≤ k) :
    ((Finset.univ.filter fun t : Fin k ↦ 3 ≤ t.val).image cycIdx).card = k - 3 := by
  rw [Finset.card_image_of_injective _ cycIdx_injective]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun t : Fin k ↦ t.val < 3)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hlt3 : (Finset.univ.filter fun t : Fin k ↦ t.val < 3).card = 3 := by
    rw [← Fintype.card_fin 3]
    refine Finset.card_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩, rfl⟩
  have hcongr : Finset.univ.filter (fun t : Fin k ↦ ¬t.val < 3) =
      Finset.univ.filter (fun t : Fin k ↦ 3 ≤ t.val) := by
    ext t; simp [not_lt]
  rw [hlt3, hcongr] at hpart; omega

private lemma card_redSuffixPool3_avoid_and_not_allCyc {k : ℕ} (hk : 4 ≤ k) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), chooseSub (2 * k) (2 * j + 7) (r - j) ≤
      (((redSuffixPool k 3).powersetCard r).filter (fun W : Finset (Fin (2 * k)) ↦
        (∀ m : Fin k, 3 ≤ m.val →
          ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W)) ∧
        (∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W))).card := by
  classical
  have hbase := card_redSuffixPool_avoid_suffix (k := k) (m₀ := 3) (by omega) r
  simp only [show ∀ j, 2 * j + 2 * 3 + 1 = 2 * j + 7 by intro j; omega] at hbase
  let S₀ := ((redSuffixPool k 3).powersetCard r).filter (fun W : Finset (Fin (2 * k)) ↦
    ∀ m : Fin k, 3 ≤ m.val → ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W))
  have hS₀ : S₀.card =
      (∑ j ∈ Finset.range (r + 1), chooseSub (2 * k) (2 * j + 7) (r - j)) +
        if r = k - 3 then 1 else 0 := by
    convert hbase
  let C₃ := (Finset.univ.filter fun t : Fin k ↦ 3 ≤ t.val).image cycIdx
  have hpart := Finset.card_filter_add_card_filter_not (s := S₀)
    (p := fun W : Finset (Fin (2 * k)) ↦ ∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W)
  have hneg_sub : ∀ W ∈ S₀.filter (fun W ↦ ¬∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W), W = C₃ := by
    intro W hW
    rcases Finset.mem_filter.mp hW with ⟨hWS₀, hnot⟩
    rcases Finset.mem_filter.mp hWS₀ with ⟨hWpow, hWavoid⟩
    rcases Finset.mem_powersetCard.mp hWpow with ⟨hWsub, _⟩
    push Not at hnot
    ext x; rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [C₃, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hiW ↦ ?_, fun ⟨t, _, hEq⟩ ↦ absurd hEq (cycIdx_ne_fundIdx t i)⟩
      have hi3 : 3 ≤ i.val := fundIdx_mem_redSuffixPool_iff.mp (hWsub hiW)
      exact False.elim (hWavoid i hi3 ⟨hiW, fun t ht ↦ hnot t (by omega)⟩)
    · simp only [C₃, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hiW ↦ ⟨i, cycIdx_mem_redSuffixPool_iff.mp (hWsub hiW), rfl⟩,
        fun ⟨t, ht, hEq⟩ ↦ (cycIdx_injective hEq) ▸ hnot t ht⟩
  have hneg_card : (S₀.filter (fun W ↦ ¬∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W)).card ≤
      if r = k - 3 then 1 else 0 := by
    split_ifs with hr
    · exact Finset.card_le_one.mpr fun W₁ h₁ W₂ h₂ ↦ (hneg_sub W₁ h₁).trans (hneg_sub W₂ h₂).symm
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro W hW hnot
      have hWC := hneg_sub W (Finset.mem_filter.mpr ⟨hW, hnot⟩)
      have hcard := congr_arg Finset.card hWC
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2, card_cycGeThree hk] at hcard
      exact hr hcard
  have hEq : S₀.filter (fun W ↦ ∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W) =
      ((redSuffixPool k 3).powersetCard r).filter (fun W ↦
        (∀ m : Fin k, 3 ≤ m.val →
          ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W)) ∧
        (∃ t : Fin k, 3 ≤ t.val ∧ cycIdx t ∉ W)) := by
    rw [Finset.filter_filter]
  rw [← hEq]; omega

private lemma union_redSuffixPool3_avoidsE12 {k : ℕ} (hk : 4 ≤ k) {A W : Finset (Fin (2 * k))}
    (hdisj : Disjoint A (redSuffixPool k 3)) (hc0 : cycIdx ⟨0, by omega⟩ ∉ A)
    (hf0 : fundIdx ⟨0, by omega⟩ ∉ A)
    (hWsub : W ⊆ redSuffixPool k 3)
    (hWavoid : ∀ m : Fin k, 3 ≤ m.val →
      ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W))
    (hcyc : ∃ t : Fin k, 2 ≤ t.val ∧ cycIdx t ∉ A ∧ cycIdx t ∉ W) :
    rateHalfVec (ZMod 2) k (cycIdx ⟨0, by omega⟩) ∉
      Submodule.span (ZMod 2)
        (rateHalfVec (ZMod 2) k '' ((A ∪ W : Finset _) : Set (Fin (2 * k)))) := by
  have hc0W : cycIdx ⟨0, by omega⟩ ∉ W := fun h ↦ by
    have := cycIdx_mem_redSuffixPool_iff.mp (hWsub h); dsimp at this; omega
  have hc0U : cycIdx ⟨0, by omega⟩ ∉ A ∪ W := by simp [hc0, hc0W]
  rw [not_mem_span_e12_iff_sharp (by omega) hc0U]
  rcases hcyc with ⟨t₀, ht₀2, ht₀A, ht₀W⟩
  refine ⟨⟨t₀, by omega, by simp [ht₀A, ht₀W]⟩, fun ⟨hr0, _⟩ ↦ ?_⟩
  rcases hr0 with ⟨_, hmem⟩ | ⟨m, hm2, hfm, hall⟩
  · rcases Finset.mem_union.mp hmem with h | h
    · exact hf0 h
    · have := fundIdx_mem_redSuffixPool_iff.mp (hWsub h); dsimp at this; omega
  · rcases eq_or_lt_of_le hm2 with _ | hm3
    · rcases Finset.mem_union.mp (hall t₀ (by omega)) with ht | ht
      · exact ht₀A ht
      · exact ht₀W ht
    · have hmW : fundIdx m ∈ W := (Finset.mem_union.mp hfm).resolve_left fun hmA ↦
        Finset.disjoint_left.mp hdisj hmA (fundIdx_mem_redSuffixPool_iff.mpr hm3)
      refine hWavoid m hm3 ⟨hmW, fun t ht ↦ (Finset.mem_union.mp (hall t ht)).resolve_left fun htA ↦
        Finset.disjoint_left.mp hdisj htA (cycIdx_mem_redSuffixPool_iff.mpr (by omega))⟩

private lemma card_filter_red3_of_sub {k : ℕ} (hk : 4 ≤ k) (s r : ℕ) {A : Finset (Fin (2 * k))}
    (c0 : Fin (2 * k)) (hc0eq : c0 = cycIdx ⟨0, by omega⟩)
    (hA : ∀ x ∈ A, x = cycIdx ⟨1, by omega⟩ ∨ x = fundIdx ⟨2, by omega⟩ ∨
      x = cycIdx ⟨2, by omega⟩ ∨ x = fundIdx ⟨1, by omega⟩)
    (hAr : A.card = r) (hrs : r ≤ s) {P : Finset (Fin (2 * k)) → Prop}
    (hPA : ∀ W, W ⊆ redSuffixPool k 3 → P (A ∪ W))
    [DecidablePred (fun V : Finset (Fin (2 * k)) ↦ rateHalfVec (ZMod 2) k c0 ∉
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (V : Set (Fin (2 * k)))) ∧ P V)] :
    ∑ j ∈ Finset.range (s - r + 1), chooseSub (2 * k) (2 * j + 7) (s - j - r) ≤
      (((Finset.univ.powersetCard s).filter (fun V : Finset (Fin (2 * k)) ↦
        rateHalfVec (ZMod 2) k c0 ∉
          Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (V : Set (Fin (2 * k)))) ∧
        P V))).card := by
  classical
  subst hc0eq hAr
  have hdisj : Disjoint A (redSuffixPool k 3) := Finset.disjoint_left.mpr fun x hx hrx ↦ by
    rcases hA x hx with rfl | rfl | rfl | rfl <;>
      [have := cycIdx_mem_redSuffixPool_iff.mp hrx;
       have := fundIdx_mem_redSuffixPool_iff.mp hrx;
       have := cycIdx_mem_redSuffixPool_iff.mp hrx;
       have := fundIdx_mem_redSuffixPool_iff.mp hrx] <;>
      (dsimp at this; omega)
  have hc0 : cycIdx ⟨0, by omega⟩ ∉ A := fun h ↦ by
    rcases hA _ h with h' | h' | h' | h' <;>
      have hv := congr_arg Fin.val h' <;> simp only [val_cycIdx, val_fundIdx] at hv <;> omega
  have hf0 : fundIdx ⟨0, by omega⟩ ∉ A := fun h ↦ by
    rcases hA _ h with h' | h' | h' | h' <;>
      have hv := congr_arg Fin.val h' <;> simp only [val_cycIdx, val_fundIdx] at hv <;> omega
  simp only [show ∀ j, s - j - A.card = s - A.card - j by intro j; omega]
  refine (card_redSuffixPool3_avoid_and_not_allCyc hk (s - A.card)).trans ?_
  refine Finset.card_le_card_of_injOn (fun W ↦ A ∪ W) (fun W hW ↦ ?_) (fun W₁ h₁ W₂ h₂ hEq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hW ⊢
    refine ⟨by rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hW.1.1 hdisj),
          hW.1.2]; omega,
      union_redSuffixPool3_avoidsE12 hk hdisj hc0 hf0 hW.1.1 hW.2.1 ?_, hPA W hW.1.1⟩
    rcases hW.2.2 with ⟨t, ht3, htW⟩
    refine ⟨t, by omega, fun htA ↦ ?_, htW⟩
    rcases hA _ htA with h' | h' | h' | h' <;>
      have hv := congr_arg Fin.val h' <;> simp only [val_cycIdx, val_fundIdx] at hv <;> omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at h₁ h₂
    have hd1 := Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right h₁.1.1 hdisj)
    have hd2 := Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right h₂.1.1 hdisj)
    dsimp only at hEq; rw [← hd1, ← hd2, hEq]

/-- Recursive lower bound on $\beta_N(\mathcal{G}_k, s)$ over $\mathbb{Z}/2\mathbb{Z}$ for
$k \ge 4$ and $s \ge 2$ (matching the guarded `chooseSub` Pascal reduction). -/
theorem betaNRateHalf_rec_ge {k s : ℕ} (hk : 4 ≤ k) (hs2 : 2 ≤ s) :
    chooseSub (2 * k) 3 s +
      betaNRateHalf (ZMod 2) (k - 1) (s - 1) +
      (∑ j ∈ Finset.range s, chooseSub (2 * k) (2 * j + 5) (s - j - 1)) +
      (∑ j ∈ Finset.range (s - 1), chooseSub (2 * k) (2 * j + 7) (s - j - 2)) +
      2 * (∑ j ∈ Finset.range (s - 2), chooseSub (2 * k) (2 * j + 7) (s - j - 3)) +
      (∑ j ∈ Finset.range (s - 3), chooseSub (2 * k) (2 * j + 7) (s - j - 4)) ≤
    betaNRateHalf (ZMod 2) k s := by
  classical
  have hk0 : 0 < k := by omega
  let c0 := cycIdx (⟨0, hk0⟩ : Fin k); let c1 := cycIdx (⟨1, by omega⟩ : Fin k)
  let c2 := cycIdx (⟨2, by omega⟩ : Fin k); let f0 := fundIdx (⟨0, hk0⟩ : Fin k)
  let f1 := fundIdx (⟨1, by omega⟩ : Fin k); let f2 := fundIdx (⟨2, by omega⟩ : Fin k)
  have hc01 : c0 ≠ c1 := Fin.ne_of_val_ne (by simp [c0, c1])
  have hc0f1 : c0 ≠ f1 := cycIdx_ne_fundIdx _ _
  have hf0f1 : f0 ≠ f1 := Fin.ne_of_val_ne (by simp [f0, f1])
  have hc1f1 : c1 ≠ f1 := cycIdx_ne_fundIdx _ _
  have hc1f2 : c1 ≠ f2 := cycIdx_ne_fundIdx _ _
  have hc12 : c1 ≠ c2 := Fin.ne_of_val_ne (by simp [c1, c2])
  have hc2f2 : c2 ≠ f2 := cycIdx_ne_fundIdx _ _
  have hc2f1 : c2 ≠ f1 := cycIdx_ne_fundIdx _ _
  have hf1f2 : f1 ≠ f2 := Fin.ne_of_val_ne (by simp [f1, f2])
  have hnc {m₀} (r : Fin k) (hr : r.val < m₀) {W} (hW : W ⊆ redSuffixPool k m₀) :
      cycIdx r ∉ W := fun h ↦ by have := cycIdx_mem_redSuffixPool_iff.mp (hW h); omega
  have hnf {m₀} (r : Fin k) (hr : r.val < m₀) {W} (hW : W ⊆ redSuffixPool k m₀) :
      fundIdx r ∉ W := fun h ↦ by have := fundIdx_mem_redSuffixPool_iff.mp (hW h); omega
  let G := (Finset.univ.powersetCard s).filter (fun V : Finset (Fin (2 * k)) ↦
    rateHalfVec (ZMod 2) k c0 ∉
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (V : Set (Fin (2 * k)))))
  have hGcard : betaNRateHalf (ZMod 2) k s = G.card := betaNRateHalf_zmod2_eq_card_filter hk0
  have h1 : chooseSub (2 * k) 3 s ≤ (G.filter (fun V ↦ c1 ∉ V ∧ f1 ∉ V)).card := by
    rw [chooseSub_of_le (by omega)]
    let T3 := (Finset.univ : Finset (Fin (2 * k))) \ {c0, c1, f1}
    have hT3card : T3.card = 2 * k - 3 := by
      have hcard3 : ({c0, c1, f1} : Finset (Fin (2 * k))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc01, hc0f1]),
          Finset.card_insert_of_notMem (by simp [hc1f1]), Finset.card_singleton]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard3]
    rw [← hT3card, ← Finset.card_powersetCard s T3]
    refine Finset.card_le_card fun V hV ↦ ?_; rw [Finset.mem_powersetCard] at hV
    have hVsub : c0 ∉ V ∧ c1 ∉ V ∧ f1 ∉ V :=
      ⟨fun h ↦ by simpa [T3] using hV.1 h, fun h ↦ by simpa [T3] using hV.1 h,
       fun h ↦ by simpa [T3] using hV.1 h⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV.2⟩, ?_⟩, hVsub.2⟩
    rw [not_mem_span_e12_iff_sharp (by omega) hVsub.1]
    refine ⟨⟨⟨1, by omega⟩, le_rfl, hVsub.2.1⟩, fun ⟨_, hr1⟩ ↦ ?_⟩
    rcases hr1 with ⟨_, hf1⟩ | ⟨m, hm2, _, hall⟩
    · exact hVsub.2.2 hf1
    · exact hVsub.2.1 (hall ⟨1, by omega⟩ le_rfl hm2)
  have h2 : ∑ j ∈ Finset.range s, chooseSub (2 * k) (2 * j + 5) (s - j - 1) ≤
      (G.filter (fun V ↦ c1 ∉ V ∧ f1 ∈ V)).card := by
    have hbase := card_redSuffixPool_avoid_suffix (k := k) (m₀ := 2) (by omega) (s - 1)
    simp only [show ∀ j, 2 * j + 2 * 2 + 1 = 2 * j + 5 by intro j; omega,
      show s - 1 + 1 = s by omega, show ∀ j, s - 1 - j = s - j - 1 by intro j; omega] at hbase
    have hle : ∑ j ∈ Finset.range s, chooseSub (2 * k) (2 * j + 5) (s - j - 1) ≤
        (((redSuffixPool k 2).powersetCard (s - 1)).filter (fun W : Finset (Fin (2 * k)) ↦
          ∀ m : Fin k, 2 ≤ m.val →
            ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W))).card := by omega
    refine hle.trans (Finset.card_le_card_of_injOn (fun W ↦ insert f1 W) (fun W hW ↦ ?_)
      (fun W₁ h₁ W₂ h₂ hEq ↦ ?_))
    · simp only [G, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hW ⊢
      have hf1W : f1 ∉ W := hnf ⟨1, by omega⟩ (by dsimp; omega) hW.1.1
      have hc0W : c0 ∉ insert f1 W := by
        rw [Finset.mem_insert, not_or]; exact ⟨hc0f1, hnc ⟨0, hk0⟩ (by dsimp; omega) hW.1.1⟩
      have hc1W : c1 ∉ insert f1 W := by
        rw [Finset.mem_insert, not_or]; exact ⟨hc1f1, hnc ⟨1, by omega⟩ (by dsimp; omega) hW.1.1⟩
      have hf0W : f0 ∉ insert f1 W := by
        rw [Finset.mem_insert, not_or]; exact ⟨hf0f1, hnf ⟨0, hk0⟩ (by dsimp; omega) hW.1.1⟩
      refine ⟨⟨by rw [Finset.card_insert_of_notMem hf1W, hW.1.2]; omega, ?_⟩,
        hc1W, Finset.mem_insert_self _ _⟩
      rw [not_mem_span_e12_iff_sharp (by omega) hc0W]
      refine ⟨⟨⟨1, by omega⟩, le_rfl, hc1W⟩, fun ⟨hr0, _⟩ ↦ ?_⟩
      rcases hr0 with ⟨_, h⟩ | ⟨m, hm2, hfm, hall⟩
      · exact hf0W h
      · exact hW.2 m hm2 ⟨(Finset.mem_insert.mp hfm).resolve_left
            (fundIdx_injective.ne (Fin.ne_of_val_ne (by dsimp; omega))),
          fun t ht ↦ (Finset.mem_insert.mp (hall t ht)).resolve_left (cycIdx_ne_fundIdx _ _)⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at h₁ h₂
      have hf11 : f1 ∉ W₁ := hnf ⟨1, by omega⟩ (by dsimp; omega) h₁.1.1
      have hf12 : f1 ∉ W₂ := hnf ⟨1, by omega⟩ (by dsimp; omega) h₂.1.1
      dsimp only at hEq; have := congr_arg (·.erase f1) hEq
      rwa [Finset.erase_insert hf11, Finset.erase_insert hf12] at this
  have h3 : betaNRateHalf (ZMod 2) (k - 1) (s - 1) ≤
      (G.filter (fun V ↦ c1 ∈ V ∧ f2 ∉ V)).card := by
    rw [← card_case3_mem hk (by omega : 1 ≤ s) c0 c1 f2 rfl rfl rfl]
    refine (congr_arg Finset.card (Finset.ext fun V ↦ ?_)).le
    simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and];
      tauto
  have h4a : ∑ j ∈ Finset.range (s - 1), chooseSub (2 * k) (2 * j + 7) (s - j - 2) ≤
      (G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∉ V ∧ f1 ∉ V)).card := by
    let A : Finset (Fin (2 * k)) := {c1, f2}
    have hcall := card_filter_red3_of_sub hk s 2 c0 rfl (A := A)
      (fun x hx ↦ by simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
      (Finset.card_pair hc1f2) hs2 (P := fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∉ V ∧ f1 ∉ V)
      fun W hWsub ↦ by
        have hc2W : c2 ∉ W := hnc ⟨2, by omega⟩ (by dsimp; omega) hWsub
        have hf1W : f1 ∉ W := hnf ⟨1, by omega⟩ (by dsimp; omega) hWsub
        simp [A, hc12.symm, hc2f2, hc1f1.symm, hf1f2, hc2W, hf1W]
    rw [show s - 2 + 1 = s - 1 by omega] at hcall
    refine hcall.trans (congr_arg Finset.card (Finset.ext fun V ↦ ?_)).le
    simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and];
      tauto
  have h4b : ∑ j ∈ Finset.range (s - 2), chooseSub (2 * k) (2 * j + 7) (s - j - 3) ≤
      (G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∉ V ∧ f1 ∈ V)).card := by
    by_cases hs3 : 3 ≤ s
    · let A : Finset (Fin (2 * k)) := {c1, f2, f1}
      have hcard : A.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc1f2, hc1f1]), Finset.card_pair hf1f2.symm]
      have hcall := card_filter_red3_of_sub hk s 3 c0 rfl (A := A)
        (fun x hx ↦ by simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
        hcard hs3 (P := fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∉ V ∧ f1 ∈ V) fun W hWsub ↦ by
          have hc2W : c2 ∉ W := hnc ⟨2, by omega⟩ (by dsimp; omega) hWsub
          simp [A, hc12.symm, hc2f2, hc2f1, hc2W]
      rw [show s - 3 + 1 = s - 2 by omega] at hcall
      refine hcall.trans (congr_arg Finset.card (Finset.ext fun V ↦ ?_)).le
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and];
        tauto
    · rw [show s - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty]; exact Nat.zero_le _
  have h5a : ∑ j ∈ Finset.range (s - 2), chooseSub (2 * k) (2 * j + 7) (s - j - 3) ≤
      (G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∈ V ∧ f1 ∉ V)).card := by
    by_cases hs3 : 3 ≤ s
    · let A : Finset (Fin (2 * k)) := {c1, f2, c2}
      have hcard : A.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc1f2, hc12]), Finset.card_pair hc2f2.symm]
      have hcall := card_filter_red3_of_sub hk s 3 c0 rfl (A := A)
        (fun x hx ↦ by simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
        hcard hs3 (P := fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∈ V ∧ f1 ∉ V) fun W hWsub ↦ by
          have hf1W : f1 ∉ W := hnf ⟨1, by omega⟩ (by dsimp; omega) hWsub
          simp [A, hc1f1.symm, hf1f2, hc2f1.symm, hf1W]
      rw [show s - 3 + 1 = s - 2 by omega] at hcall
      refine hcall.trans (congr_arg Finset.card (Finset.ext fun V ↦ ?_)).le
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and];
        tauto
    · rw [show s - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty]; exact Nat.zero_le _
  have h5b : ∑ j ∈ Finset.range (s - 3), chooseSub (2 * k) (2 * j + 7) (s - j - 4) ≤
      (G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∈ V ∧ f1 ∈ V)).card := by
    by_cases hs4 : 4 ≤ s
    · let A : Finset (Fin (2 * k)) := {c1, f2, c2, f1}
      have hcard : A.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hc1f2, hc12, hc1f1]),
          Finset.card_insert_of_notMem (by simp [hc2f2.symm, hf1f2.symm]),
          Finset.card_pair hc2f1]
      have hcall := card_filter_red3_of_sub hk s 4 c0 rfl (A := A)
        (fun x hx ↦ by simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx; tauto)
        hcard hs4 (P := fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∈ V ∧ f1 ∈ V) fun W _ ↦ by simp [A]
      rw [show s - 4 + 1 = s - 3 by omega] at hcall
      refine hcall.trans (congr_arg Finset.card (Finset.ext fun V ↦ ?_)).le
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and];
        tauto
    · rw [show s - 3 = 0 by omega, Finset.range_zero, Finset.sum_empty]; exact Nat.zero_le _
  have p_c1 := Finset.card_filter_add_card_filter_not (s := G) (p := (c1 ∈ ·))
  have p_nc1 := Finset.card_filter_add_card_filter_not (s := G.filter (c1 ∉ ·)) (p := (f1 ∈ ·))
  have p_c1f2 := Finset.card_filter_add_card_filter_not (s := G.filter (c1 ∈ ·)) (p := (f2 ∈ ·))
  have p_c2 := Finset.card_filter_add_card_filter_not
    (s := G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V)) (p := (c2 ∈ ·))
  have p_nc2 := Finset.card_filter_add_card_filter_not
    (s := G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∉ V)) (p := (f1 ∈ ·))
  have p_yc2 := Finset.card_filter_add_card_filter_not
    (s := G.filter (fun V ↦ c1 ∈ V ∧ f2 ∈ V ∧ c2 ∈ V)) (p := (f1 ∈ ·))
  simp only [Finset.filter_filter, and_assoc] at p_nc1 p_c1f2 p_c2 p_nc2 p_yc2
  omega

/-- Unified piecewise lower bound for $\beta_N(\mathcal{G}_k, s)$ over $\mathbb{Z}/2\mathbb{Z}$ for
all $k \ge 1$ and $s \ge 1$. -/
theorem betaNRateHalf_ge {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    (if k = 1 then 0
      else if k = 2 ∧ s = 1 then 2
      else if 3 ≤ k ∧ s = 1 then 2 * k - 1
      else if k = 2 ∧ 2 ≤ s then 0
      else if k = 3 ∧ s = 2 then 8
      else if k = 3 ∧ s = 3 then 2
      else if 4 ≤ k ∧ 2 ≤ s ∧ s ≤ 2 * k - 3 then
        chooseSub (2 * k) 3 s +
          betaNRateHalf (ZMod 2) (k - 1) (s - 1) +
          (∑ j ∈ Finset.range s, chooseSub (2 * k) (2 * j + 5) (s - j - 1)) +
          (∑ j ∈ Finset.range (s - 1), chooseSub (2 * k) (2 * j + 7) (s - j - 2)) +
          2 * (∑ j ∈ Finset.range (s - 2), chooseSub (2 * k) (2 * j + 7) (s - j - 3)) +
          (∑ j ∈ Finset.range (s - 3), chooseSub (2 * k) (2 * j + 7) (s - j - 4))
      else 0) ≤ betaNRateHalf (ZMod 2) k s := by
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact Nat.zero_le _
  · rcases h2 with ⟨rfl, rfl⟩; exact betaNRateHalf_two_one.ge
  · rw [h3.2]; exact (betaNRateHalf_s_one h3.1).ge
  · exact Nat.zero_le _
  · rcases h5 with ⟨rfl, rfl⟩; exact betaNRateHalf_three_two.ge
  · rcases h6 with ⟨rfl, rfl⟩; exact betaNRateHalf_three_three.ge
  · exact betaNRateHalf_rec_ge h7.1 h7.2.1
  · exact Nat.zero_le _

end NonFundamentalRecursion

end Papers.arxiv_2411_08924

end
