module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MoranStages

/-!
# Moran-Like Fractal Construction, Tree Shadowing, and Level-Set Inclusion

This module constructs under standard Lean axioms the word-parameterized Moran-like fractal `F`
and proves separation, nested compactness, nonemptiness, orbit shadowing, and the Birkhoff
level-set inclusion $F \subseteq K_\alpha$:
1. Cluster map `moranClusterMap`, cluster set `moranClusterSet`, and `\label{lem 3.9}`
   (`moranClusterMap_separated`, `moranClusterSet_card`).
2. Recursive tree gluing map `moranTreeMap`, tree level set `moranTreeSet`, ancestor shadowing
   (`moranTreeMap_ancestor_bowenDist_lt`), subword shadowing `\label{lem 3.12}`
   (`moranTreeMap_subword_bowenDist_lt`), tree-level separation and closed-ball disjointness
   `\label{lem 3.10}` (`moranTreeMap_separated`, `moranTreeSet_card`,
   `pairwiseDisjoint_moranTreeSet_bowenClosedBall`), and descendant ball nesting `\label{lem 3.11}`
   (`bowenClosedBall_moranTreeMap_succ_subset`).
3. Compact level sets `moranLevelCompact` and Moran-like fractal `moranFractal`, together with
   nonemptiness (`moranFractal_nonempty`), subword shadowing (`moranFractal_subword_bowenDist_lt`),
   tree horizon decomposition (`exists_moranTree_decomp`), and the Birkhoff level-set inclusion
   `\label{lem 3.13}` (`moranFractal_subset_birkhoffLevelSet`,
   `moranFractal_moranRepCount_subset_birkhoffLevelSet`).

## Main declarations

- `Papers.arxiv_2407_15027.moranClusterMap`, `Papers.arxiv_2407_15027.moranClusterSet`,
  `Papers.arxiv_2407_15027.moranClusterMap_separated`,
  `Papers.arxiv_2407_15027.moranClusterSet_card`.
- `Papers.arxiv_2407_15027.moranTreeMap`, `Papers.arxiv_2407_15027.moranTreeSet`,
  `Papers.arxiv_2407_15027.moranTreeMap_ancestor_bowenDist_lt`,
  `Papers.arxiv_2407_15027.moranTreeMap_subword_bowenDist_lt`,
  `Papers.arxiv_2407_15027.moranTreeMap_separated`,
  `Papers.arxiv_2407_15027.moranTreeSet_card`,
  `Papers.arxiv_2407_15027.pairwiseDisjoint_moranTreeSet_bowenClosedBall`,
  `Papers.arxiv_2407_15027.bowenClosedBall_moranTreeMap_succ_subset`.
- `Papers.arxiv_2407_15027.moranLevelCompact`, `Papers.arxiv_2407_15027.moranFractal`,
  `Papers.arxiv_2407_15027.moranFractal_nonempty`,
  `Papers.arxiv_2407_15027.moranFractal_subword_bowenDist_lt`,
  `Papers.arxiv_2407_15027.exists_moranTree_decomp`,
  `Papers.arxiv_2407_15027.moranGapCount`, `Papers.arxiv_2407_15027.moranUsedLen`,
  `Papers.arxiv_2407_15027.abs_birkhoffSum_moranTree_decomp_sub_le`,
  `Papers.arxiv_2407_15027.exists_moranGapCount_le_mul_of_atTop`,
  `Papers.arxiv_2407_15027.moranFractal_subset_birkhoffLevelSet`,
  `Papers.arxiv_2407_15027.moranFractal_moranRepCount_subset_birkhoffLevelSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §3, lines 783–942:
- Cluster sets $\mathcal{C}_k$ and `\label{lem 3.9}` (`main.tex` lines 783–801).
- Tree sets $\mathcal{T}_k$, and `\label{lem 3.11}` (`main.tex` lines 803–835).
- Moran-like fractal $F$, and `\label{lem 3.13}` (`main.tex` lines 837–942).

## Formalization Notes

- In `main.tex` lines 908 and 923, triangle-inequality bounds for subword shadowing of points in
  $F$ pick up $\varepsilon_0 / 2^{k+4}$ in place of $\varepsilon_0 / 2^{k+5}$ (still tending to
  $0$ as $k \to \infty$); `moranFractal_subword_bowenDist_lt` proves the sharp bound
  $< \varepsilon_0 / 2^{k+5}$.
- In `main.tex` line 922, the extra $+ m_{k+1}|\alpha|$ is unnecessary once $|\varphi - \alpha| \le
  \|\varphi\| + |\alpha|$ is used directly on the $m_{k+1}$ gap steps.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology
open scoped Topology

/-! ## Private Birkhoff Sum and Bound Helpers -/

section PrivateHelpers

private lemma exists_pos_bound_tree {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {g : Y → ℝ} (hg : Continuous g) : ∃ M : ℝ, 0 < M ∧ ∀ x : Y, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
  have hx := hC x (mem_univ x); rw [Real.norm_eq_abs] at hx; linarith [le_max_left C 0]

private lemma abs_birkhoffSum_le_mul_tree {Y : Type*} (f : Y → Y) {g : Y → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (n : ℕ) (x : Y) :
    |birkhoffSum f g n x| ≤ (n : ℝ) * M := by
  rcases n with _ | n'
  · simp [birkhoffSum]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (n' + 1), |g (f^[k] x)|
        ≤ ∑ _k ∈ Finset.range (n' + 1), M := Finset.sum_le_sum fun k _ ↦ hM _
      _ = ((n' + 1 : ℕ) : ℝ) * M := by simp

private lemma birkhoffSum_split_add_tree {Y : Type*} (f : Y → Y) (g : Y → ℝ) (a b : ℕ) (x : Y) :
    birkhoffSum f g (a + b) x = birkhoffSum f g a x + birkhoffSum f g b (f^[a] x) := by
  simp only [birkhoffSum, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Function.iterate_add_apply, add_comm k a]

private lemma abs_birkhoffSum_uniformBlocks_sub_sum_le {Y : Type*} (f : Y → Y) {g : Y → ℝ}
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (n_val m_val : ℕ) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ y : Y,
      |birkhoffSum f g (r * n_val + (r - 1) * m_val) y -
          ∑ l ∈ Finset.range r, birkhoffSum f g n_val (f^[l * (n_val + m_val)] y)| ≤
        (((r - 1) * m_val : ℕ) : ℝ) * M
  | 0, hr, _ => absurd hr (by omega)
  | 1, _, y => by simp
  | r + 2, _, y => by
    have hr' : 1 ≤ r + 1 := Nat.succ_pos r
    let prev : ℕ := (r + 1) * n_val + r * m_val
    have hprev_add : prev + m_val = (r + 1) * (n_val + m_val) := by
      dsimp only [prev]; ring
    have hnext_eq : (r + 2) * n_val + ((r + 2) - 1) * m_val = (prev + m_val) + n_val := by
      rw [show (r + 2) - 1 = r + 1 by omega, hprev_add]
      change (r + 1 + 1) * n_val + (r + 1) * m_val = (r + 1) * (n_val + m_val) + n_val; ring
    rw [hnext_eq, birkhoffSum_split_add_tree, birkhoffSum_split_add_tree, hprev_add,
      Finset.sum_range_succ (fun l ↦ birkhoffSum f g n_val (f^[l * (n_val + m_val)] y)) (r + 1)]
    have hdiff : birkhoffSum f g prev y + birkhoffSum f g m_val (f^[prev] y) +
          birkhoffSum f g n_val (f^[(r + 1) * (n_val + m_val)] y) -
        ((∑ l ∈ Finset.range (r + 1), birkhoffSum f g n_val (f^[l * (n_val + m_val)] y)) +
          birkhoffSum f g n_val (f^[(r + 1) * (n_val + m_val)] y)) =
        (birkhoffSum f g prev y -
          ∑ l ∈ Finset.range (r + 1), birkhoffSum f g n_val (f^[l * (n_val + m_val)] y)) +
          birkhoffSum f g m_val (f^[prev] y) := by ring
    have hih := abs_birkhoffSum_uniformBlocks_sub_sum_le f hM n_val m_val hr' y
    have hgap := abs_birkhoffSum_le_mul_tree f hM m_val (f^[prev] y)
    have hnat : ((r * m_val : ℕ) : ℝ) + (m_val : ℝ) = (((r + 2 - 1) * m_val : ℕ) : ℝ) := by
      norm_cast; rw [show r + 2 - 1 = r + 1 by omega]; ring
    change |birkhoffSum f g prev y + birkhoffSum f g m_val (f^[prev] y) +
        birkhoffSum f g n_val (f^[(r + 1) * (n_val + m_val)] y) -
        ((∑ l ∈ Finset.range (r + 1), birkhoffSum f g n_val (f^[l * (n_val + m_val)] y)) +
          birkhoffSum f g n_val (f^[(r + 1) * (n_val + m_val)] y))| ≤ _
    rw [hdiff, ← hnat, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hih hgap)

private lemma abs_birkhoffSum_blocks_sub_sum_le {Y : Type*} (f : Y → Y) {g : Y → ℝ}
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) (n_val m_val : ℕ) :
    ∀ (j : ℕ) (y : Y),
      |birkhoffSum f g (j * (n_val + m_val)) y -
          ∑ l ∈ Finset.range j,
            birkhoffSum f g n_val (f^[m_val + l * (n_val + m_val)] y)| ≤
        ((j * m_val : ℕ) : ℝ) * M
  | 0, y => by simp
  | j + 1, y => by
    have hmul : (j + 1) * (n_val + m_val) = j * (n_val + m_val) + (m_val + n_val) := by ring
    rw [hmul, birkhoffSum_split_add_tree, birkhoffSum_split_add_tree, Finset.sum_range_succ,
      show f^[m_val] (f^[j * (n_val + m_val)] y) = f^[m_val + j * (n_val + m_val)] y by
        rw [← Function.iterate_add_apply]]
    have hdiff : birkhoffSum f g (j * (n_val + m_val)) y +
          (birkhoffSum f g m_val (f^[j * (n_val + m_val)] y) +
            birkhoffSum f g n_val (f^[m_val + j * (n_val + m_val)] y)) -
        ((∑ l ∈ Finset.range j, birkhoffSum f g n_val (f^[m_val + l * (n_val + m_val)] y)) +
          birkhoffSum f g n_val (f^[m_val + j * (n_val + m_val)] y)) =
        (birkhoffSum f g (j * (n_val + m_val)) y -
          ∑ l ∈ Finset.range j, birkhoffSum f g n_val (f^[m_val + l * (n_val + m_val)] y)) +
          birkhoffSum f g m_val (f^[j * (n_val + m_val)] y) := by ring
    have hih := abs_birkhoffSum_blocks_sub_sum_le f hM n_val m_val j y
    have hgap := abs_birkhoffSum_le_mul_tree f hM m_val (f^[j * (n_val + m_val)] y)
    have hnat : ((j * m_val : ℕ) : ℝ) + (m_val : ℝ) = (((j + 1) * m_val : ℕ) : ℝ) := by
      push_cast; ring
    rw [hdiff, ← hnat, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hih hgap)

end PrivateHelpers

/-! ## Section 1: Cluster Set Construction and Lemma 3.9 -/

section ClusterConstruction

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def chooseClusterPoint {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k))
    (hε₀ : 0 < ε₀) (k : ℕ) (u : MoranClusterWord S N k) :
    {y : X // ∀ l : Fin (N k),
      Dynamics.bowenDist f (n k) (f^[l.1 * (n k + m k)] y) (u l : X) < ε₀ / 2 ^ (k + 6)} := by
  let a : Fin (N k) → ℕ := fun l ↦ l.1 * (n k + m k)
  let b : Fin (N k) → ℕ := fun l ↦ l.1 * (n k + m k) + n k
  have hab : ∀ l : Fin (N k), a l < b l := fun l ↦ by
    have := hn k; dsimp only [a, b]; omega
  have hsep : ∀ (l : ℕ) (hl : l + 1 < N k),
      b ⟨l, Nat.lt_of_succ_lt hl⟩ + m k ≤ a ⟨l + 1, hl⟩ := fun l hl ↦ by
    dsimp only [a, b]; ring_nf; omega
  have hspec : ∃ y : X, ∀ l : Fin (N k),
      Dynamics.bowenDist f (b l - a l) (f^[a l] y) (u l : X) < ε₀ / 2 ^ (k + 6) :=
    (isSpecGap_iff.mp ((hgap k).mono_eps (by
      have hpow : (2 : ℝ) ^ (k + 6) ≤ (2 : ℝ) ^ (k + 7) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < 2 ^ (k + 6) := by positivity
      exact div_le_div_of_nonneg_left hε₀.le hpos hpow)))
      (N k) (hN k) (fun l ↦ (u l : X)) a b hab hsep
  refine ⟨Classical.choose hspec, fun l ↦ ?_⟩
  have hsub : b l - a l = n k := by dsimp only [a, b]; omega
  simpa only [hsub, a] using Classical.choose_spec hspec l

/-- Cluster map $y_k(u)$ shadowing the word $u : \mathrm{Fin}(N_k) \to S_k$ along subintervals
$[l (n_k + m_k), l (n_k + m_k) + n_k)$ within $\varepsilon_0 / 2^{k+6}$. -/
noncomputable def moranClusterMap {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k))
    (hε₀ : 0 < ε₀) (k : ℕ) (u : MoranClusterWord S N k) : X :=
  (chooseClusterPoint hn hN hgap hε₀ k u).1

/-- Subinterval Bowen-distance shadowing property of `moranClusterMap`. -/
theorem moranClusterMap_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k))
    (hε₀ : 0 < ε₀) (k : ℕ) (u : MoranClusterWord S N k) (l : Fin (N k)) :
    Dynamics.bowenDist f (n k)
        (f^[l.1 * (n k + m k)] (moranClusterMap hn hN hgap hε₀ k u)) (u l : X) <
      ε₀ / 2 ^ (k + 6) :=
  (chooseClusterPoint hn hN hgap hε₀ k u).2 l

/-- **Lemma 3.9**: distinct cluster words in `MoranClusterWord S N k` have
`c_k`-Bowen distance strictly greater than `17 * ε₀ / 16`. -/
theorem moranClusterMap_separated {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    {k : ℕ} {u₁ u₂ : MoranClusterWord S N k} (hne : u₁ ≠ u₂) :
    17 * ε₀ / 16 <
      Dynamics.bowenDist f (moranClusterTime n m N k)
        (moranClusterMap hn hN hgap hε₀ k u₁) (moranClusterMap hn hN hgap hε₀ k u₂) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin (N k), u₁ l ≠ u₂ l := by
    by_contra! hall; exact hne (funext hall)
  have hval_ne : (u₁ l : X) ≠ (u₂ l : X) := Subtype.coe_ne_coe.mpr hl
  have h98 : 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) (u₁ l : X) (u₂ l : X) :=
    hS_sep k (u₁ l : X) (u₁ l).2 (u₂ l : X) (u₂ l).2 hval_ne
  have hd1 := moranClusterMap_bowenDist_lt hn hN hgap hε₀ k u₁ l
  have hd2 := moranClusterMap_bowenDist_lt hn hN hgap hε₀ k u₂ l
  have htri1 := Dynamics.bowenDist_triangle f (n k) (u₁ l : X)
    (f^[l.1 * (n k + m k)] (moranClusterMap hn hN hgap hε₀ k u₁)) (u₂ l : X)
  have htri2 := Dynamics.bowenDist_triangle f (n k)
    (f^[l.1 * (n k + m k)] (moranClusterMap hn hN hgap hε₀ k u₁))
    (f^[l.1 * (n k + m k)] (moranClusterMap hn hN hgap hε₀ k u₂)) (u₂ l : X)
  rw [Dynamics.bowenDist_comm f (n k) (u₁ l : X)
    (f^[l.1 * (n k + m k)] (moranClusterMap hn hN hgap hε₀ k u₁))] at htri1
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (k + 6) := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (k + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have heps_le : ε₀ / 2 ^ (k + 6) ≤ ε₀ / 64 :=
    div_le_div_of_nonneg_left hε₀.le (by positivity) hpow
  have hadd_le : l.1 * (n k + m k) + n k ≤ moranClusterTime n m N k := by
    rw [moranClusterTime_apply]
    have h1 : l.1 + 1 ≤ N k := l.2
    have h2 : l.1 ≤ N k - 1 := by omega
    have h3 : (l.1 + 1) * n k ≤ N k * n k := Nat.mul_le_mul_right (n k) h1
    have h4 : l.1 * m k ≤ (N k - 1) * m k := Nat.mul_le_mul_right (m k) h2
    have hrew : l.1 * (n k + m k) + n k = (l.1 + 1) * n k + l.1 * m k := by ring
    omega
  have hmono := bowenDist_iterate_le_of_add_le f hadd_le
    (moranClusterMap hn hN hgap hε₀ k u₁) (moranClusterMap hn hN hgap hε₀ k u₂)
  linarith

/-- Injectivity of `moranClusterMap hn hN hgap hε₀ k`. -/
theorem moranClusterMap_injective {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (k : ℕ) : Function.Injective (moranClusterMap (S := S) hn hN hgap hε₀ k) := fun u₁ u₂ h ↦ by
  by_contra hne
  have hlt := moranClusterMap_separated hn hN hgap hε₀ hS_sep hne
  rw [h, Dynamics.bowenDist_self] at hlt
  linarith

/-- Intermediate finite cluster set $\mathcal{C}_k$. -/
noncomputable def moranClusterSet {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) : Finset X := by
  classical
  exact (Finset.univ : Finset (MoranClusterWord S N k)).image (moranClusterMap hn hN hgap hε₀ k)

/-- Exact cardinality `#C_k = (#S_k)^{N_k}`. -/
theorem moranClusterSet_card {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (k : ℕ) :
    (moranClusterSet (S := S) hn hN hgap hε₀ k).card = (S k).card ^ N k := by
  classical
  rw [moranClusterSet, Finset.card_image_of_injective _
    (moranClusterMap_injective hn hN hgap hε₀ hS_sep k), Finset.card_univ, Fintype.card_fun]
  simp [Fintype.card_coe]

end ClusterConstruction

/-! ## Section 2: Recursive Tree Shadowing and Lemmas 3.10–3.12 -/

section TreeConstruction

variable {X : Type*} [PseudoMetricSpace X]

private noncomputable def moranTreeGluePair {f : X → X} {n m N : ℕ → ℕ}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) (x y : X) :
    {z : X //
      Dynamics.bowenDist f (moranTreeTime n m N k) z x < ε₀ / 2 ^ (k + 7) ∧
      Dynamics.bowenDist f (moranClusterTime n m N (k + 1))
        (f^[moranTreeTime n m N k + m (k + 1)] z) y < ε₀ / 2 ^ (k + 7)} := by
  let a : Fin 2 → ℕ := ![0, moranTreeTime n m N k + m (k + 1)]
  let b : Fin 2 → ℕ :=
    ![moranTreeTime n m N k,
      moranTreeTime n m N k + m (k + 1) + moranClusterTime n m N (k + 1)]
  have hab : ∀ l : Fin 2, a l < b l := fun l ↦ by
    fin_cases l
    · exact one_le_moranTreeTime hn hN k
    · have hck : 1 ≤ moranClusterTime n m N (k + 1) := one_le_moranClusterTime hn hN (k + 1)
      change moranTreeTime n m N k + m (k + 1) <
        moranTreeTime n m N k + m (k + 1) + moranClusterTime n m N (k + 1)
      omega
  have hsep : ∀ (l : ℕ) (hl : l + 1 < 2),
      b ⟨l, Nat.lt_of_succ_lt hl⟩ + m (k + 1) ≤ a ⟨l + 1, hl⟩ := fun l hl ↦ by
    have hl0 : l = 0 := by omega
    subst hl0; dsimp only [a, b]; simp
  have hspec : ∃ z : X, ∀ l : Fin 2,
      Dynamics.bowenDist f (b l - a l) (f^[a l] z) (![x, y] l) < ε₀ / 2 ^ (k + 7) :=
    (isSpecGap_iff.mp ((hgap (k + 1)).mono_eps (div_le_div_of_nonneg_left
      hε₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))))
      2 zero_lt_two ![x, y] a b hab hsep
  refine ⟨Classical.choose hspec, ?_, ?_⟩
  · simpa [a, b] using Classical.choose_spec hspec 0
  · have hsub : b 1 - a 1 = moranClusterTime n m N (k + 1) := by
      change (moranTreeTime n m N k + m (k + 1) + moranClusterTime n m N (k + 1)) -
        (moranTreeTime n m N k + m (k + 1)) = moranClusterTime n m N (k + 1)
      omega
    have ha1 : a 1 = moranTreeTime n m N k + m (k + 1) := rfl
    have hxy1 : ![x, y] 1 = y := rfl
    have hsp := Classical.choose_spec hspec 1
    rwa [hsub, ha1, hxy1] at hsp

/-- Recursive tree map sending a level-`k` word `w : MoranTreeWord S N k` to its shadowing orbit
center in `X`. -/
noncomputable def moranTreeMap {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    ∀ k : ℕ, MoranTreeWord S N k → X
  | 0, w => moranClusterMap hn hN hgap hε₀ 0 (w 0)
  | k + 1, w =>
    (moranTreeGluePair hn hN hgap hε₀ k
      (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (Nat.le_succ k) w))
      (moranClusterMap hn hN hgap hε₀ (k + 1) (w (Fin.last (k + 1))))).1

/-- Level-0 evaluation of `moranTreeMap`. -/
@[simp] theorem moranTreeMap_zero {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (w : MoranTreeWord S N 0) :
    moranTreeMap hn hN hgap hε₀ 0 w = moranClusterMap hn hN hgap hε₀ 0 (w 0) := by
  unfold moranTreeMap; rfl

/-- Step shadowing to the level-`k` prefix orbit. -/
theorem moranTreeMap_succ_prefix_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) (w : MoranTreeWord S N (k + 1)) :
    Dynamics.bowenDist f (moranTreeTime n m N k)
        (moranTreeMap hn hN hgap hε₀ (k + 1) w)
        (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (Nat.le_succ k) w)) <
      ε₀ / 2 ^ (k + 7) :=
  (moranTreeGluePair hn hN hgap hε₀ k _ _).2.1

/-- Step shadowing to the `(k + 1)`-st cluster word point. -/
theorem moranTreeMap_succ_cluster_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) (w : MoranTreeWord S N (k + 1)) :
    Dynamics.bowenDist f (moranClusterTime n m N (k + 1))
        (f^[moranTreeTime n m N k + m (k + 1)] (moranTreeMap hn hN hgap hε₀ (k + 1) w))
        (moranClusterMap hn hN hgap hε₀ (k + 1) (w (Fin.last (k + 1)))) <
      ε₀ / 2 ^ (k + 7) :=
  (moranTreeGluePair hn hN hgap hε₀ k _ _).2.2

/-- Telescoping ancestor shadowing bound for `moranTreeMap`. -/
theorem moranTreeMap_ancestor_bowenDist_le_sub {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    ∀ {i k : ℕ} (hik : i ≤ k) (w : MoranTreeWord S N k),
      Dynamics.bowenDist f (moranTreeTime n m N i)
          (moranTreeMap hn hN hgap hε₀ k w)
          (moranTreeMap hn hN hgap hε₀ i (moranWordTrunc hik w)) ≤
        ε₀ / 2 ^ (i + 6) - ε₀ / 2 ^ (k + 6)
  | i, k, hik, w => by
    rcases eq_or_lt_of_le hik with rfl | hlt
    · rw [moranWordTrunc_self, Dynamics.bowenDist_self, sub_self]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hik' : i ≤ k' := by omega
      let w' : MoranTreeWord S N k' := moranWordTrunc (Nat.le_succ k') w
      have htrunc : moranWordTrunc hik w = moranWordTrunc hik' w' :=
        (moranWordTrunc_trans hik' (Nat.le_succ k') w).symm
      rw [htrunc]
      have htri := Dynamics.bowenDist_triangle f (moranTreeTime n m N i)
        (moranTreeMap hn hN hgap hε₀ (k' + 1) w)
        (moranTreeMap hn hN hgap hε₀ k' w')
        (moranTreeMap hn hN hgap hε₀ i (moranWordTrunc hik' w'))
      have hstep : Dynamics.bowenDist f (moranTreeTime n m N i)
            (moranTreeMap hn hN hgap hε₀ (k' + 1) w)
            (moranTreeMap hn hN hgap hε₀ k' w') ≤ ε₀ / 2 ^ (k' + 7) := by
        have hmono : Dynamics.bowenDist f (moranTreeTime n m N i)
              (moranTreeMap hn hN hgap hε₀ (k' + 1) w)
              (moranTreeMap hn hN hgap hε₀ k' w') ≤
            Dynamics.bowenDist f (moranTreeTime n m N k')
              (moranTreeMap hn hN hgap hε₀ (k' + 1) w)
              (moranTreeMap hn hN hgap hε₀ k' w') := by
          simpa using bowenDist_iterate_le_of_add_le f (a := 0)
            (by simpa using moranTreeTime_mono hn hN hik')
            (moranTreeMap hn hN hgap hε₀ (k' + 1) w)
            (moranTreeMap hn hN hgap hε₀ k' w')
        exact hmono.trans (moranTreeMap_succ_prefix_bowenDist_lt hn hN hgap hε₀ k' w).le
      have hih := moranTreeMap_ancestor_bowenDist_le_sub hn hN hgap hε₀ hik' w'
      have halg : ε₀ / (2 : ℝ) ^ (k' + 7) + (ε₀ / 2 ^ (i + 6) - ε₀ / 2 ^ (k' + 6)) =
          ε₀ / 2 ^ (i + 6) - ε₀ / 2 ^ (k' + 1 + 6) := by
        rw [show k' + 7 = (k' + 6) + 1 by omega, show k' + 1 + 6 = (k' + 6) + 1 by omega,
          pow_succ]
        ring
      linarith

/-- Strict ancestor shadowing bound: `d_{t_i}(moranTreeMap k w, moranTreeMap i (trunc w)) <
ε₀ / 2 ^ (i + 6)` whenever `i ≤ k`. -/
theorem moranTreeMap_ancestor_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {i k : ℕ} (hik : i ≤ k) (w : MoranTreeWord S N k) :
    Dynamics.bowenDist f (moranTreeTime n m N i)
        (moranTreeMap hn hN hgap hε₀ k w)
        (moranTreeMap hn hN hgap hε₀ i (moranWordTrunc hik w)) <
      ε₀ / 2 ^ (i + 6) :=
  (moranTreeMap_ancestor_bowenDist_le_sub hn hN hgap hε₀ hik w).trans_lt
    (sub_lt_self _ (by positivity))

private def moranClusterOffset (n m N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i' + 1 => moranTreeTime n m N i' + m (i' + 1)

private lemma moranTreeMap_level_cluster_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ}
    {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {i k : ℕ} (hik : i ≤ k) (w : MoranTreeWord S N k) :
    Dynamics.bowenDist f (moranClusterTime n m N i)
        (f^[moranClusterOffset n m N i] (moranTreeMap hn hN hgap hε₀ k w))
        (moranClusterMap hn hN hgap hε₀ i (w ⟨i, Nat.lt_succ_of_le hik⟩)) <
      ε₀ / 2 ^ (max i 1 + 5) := by
  cases i with
  | zero =>
    have hanc := moranTreeMap_ancestor_bowenDist_lt hn hN hgap hε₀ hik w
    have heq1 : moranTreeTime n m N 0 = moranClusterTime n m N 0 := moranTreeTime_zero n m N
    have heq2 : moranTreeMap hn hN hgap hε₀ 0 (moranWordTrunc hik w) =
        moranClusterMap hn hN hgap hε₀ 0 (w ⟨0, Nat.lt_succ_of_le hik⟩) := by
      rw [moranTreeMap_zero, moranWordTrunc_apply]
      rfl
    have hoff0 : moranClusterOffset n m N 0 = 0 := rfl
    simpa [hoff0, heq1, heq2] using hanc
  | succ i' =>
    let wi : MoranTreeWord S N (i' + 1) := moranWordTrunc hik w
    let z : X := moranTreeMap hn hN hgap hε₀ k w
    let zi : X := moranTreeMap hn hN hgap hε₀ (i' + 1) wi
    let off : ℕ := moranClusterOffset n m N (i' + 1)
    have hoff_eq : off + moranClusterTime n m N (i' + 1) ≤ moranTreeTime n m N (i' + 1) := by
      change moranTreeTime n m N i' + m (i' + 1) + moranClusterTime n m N (i' + 1) ≤ _
      rw [moranTreeTime_succ]
    have hanc : Dynamics.bowenDist f (moranClusterTime n m N (i' + 1)) (f^[off] z) (f^[off] zi) ≤
        Dynamics.bowenDist f (moranTreeTime n m N (i' + 1)) z zi :=
      bowenDist_iterate_le_of_add_le f hoff_eq z zi
    have hanc_lt : Dynamics.bowenDist f (moranTreeTime n m N (i' + 1)) z zi <
        ε₀ / 2 ^ (i' + 1 + 6) :=
      moranTreeMap_ancestor_bowenDist_lt hn hN hgap hε₀ hik w
    have hclust : Dynamics.bowenDist f (moranClusterTime n m N (i' + 1)) (f^[off] zi)
        (moranClusterMap hn hN hgap hε₀ (i' + 1) (w ⟨i' + 1, Nat.lt_succ_of_le hik⟩)) <
        ε₀ / 2 ^ (i' + 7) := by
      have hlast : wi (Fin.last (i' + 1)) = w ⟨i' + 1, Nat.lt_succ_of_le hik⟩ := by
        simp [wi, moranWordTrunc_apply]; rfl
      simpa only [wi, zi, off, moranClusterOffset, hlast] using
        moranTreeMap_succ_cluster_bowenDist_lt hn hN hgap hε₀ i' wi
    have htri := Dynamics.bowenDist_triangle f (moranClusterTime n m N (i' + 1))
      (f^[off] z) (f^[off] zi)
      (moranClusterMap hn hN hgap hε₀ (i' + 1) (w ⟨i' + 1, Nat.lt_succ_of_le hik⟩))
    have halg : ε₀ / (2 : ℝ) ^ (i' + 1 + 6) + ε₀ / 2 ^ (i' + 7) =
        ε₀ / 2 ^ (max (i' + 1) 1 + 5) := by
      rw [show max (i' + 1) 1 + 5 = i' + 6 by omega, show i' + 1 + 6 = (i' + 6) + 1 by omega,
        show i' + 7 = (i' + 6) + 1 by omega, pow_succ]
      ring
    linarith

/-- **Subword Orbit Shadowing**: for any `i ≤ k`, any word `w` at level `k`,
and any `l : Fin (N i)`, the subinterval starting at `moranSubwordStart n m N i l.1` of
`moranTreeMap ... k w` shadows the stage-`i` generator point `(w ⟨i, _⟩ l : X)` within
`3 * ε₀ / 2 ^ (i + 6)` (and hence strictly within `ε₀`). -/
theorem moranTreeMap_subword_bowenDist_lt_dyadic {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {i k : ℕ} (hik : i ≤ k) (w : MoranTreeWord S N k) (l : Fin (N i)) :
    Dynamics.bowenDist f (n i)
        (f^[moranSubwordStart n m N i l.1] (moranTreeMap hn hN hgap hε₀ k w))
        (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X) <
      3 * ε₀ / 2 ^ (i + 6) := by
  let off : ℕ := moranClusterOffset n m N i
  let b : ℕ := l.1 * (n i + m i)
  have hst : moranSubwordStart n m N i l.1 = off + b := by
    cases i <;> simp [moranSubwordStart_zero, moranSubwordStart_succ, moranClusterOffset, off, b]
  rw [hst, add_comm off b, Function.iterate_add_apply]
  let y : X := moranClusterMap hn hN hgap hε₀ i (w ⟨i, Nat.lt_succ_of_le hik⟩)
  have hb_add : b + n i ≤ moranClusterTime n m N i := by
    rw [moranClusterTime_apply]
    have h1 : l.1 + 1 ≤ N i := l.2
    have h2 : l.1 ≤ N i - 1 := by omega
    have h3 : (l.1 + 1) * n i ≤ N i * n i := Nat.mul_le_mul_right (n i) h1
    have h4 : l.1 * m i ≤ (N i - 1) * m i := Nat.mul_le_mul_right (m i) h2
    have hrew : b + n i = (l.1 + 1) * n i + l.1 * m i := by dsimp [b]; ring
    omega
  have h1_raw : Dynamics.bowenDist f (n i)
        (f^[b] (f^[off] (moranTreeMap hn hN hgap hε₀ k w))) (f^[b] y) <
      ε₀ / 2 ^ (max i 1 + 5) :=
    (bowenDist_iterate_le_of_add_le f hb_add _ _).trans_lt
      (moranTreeMap_level_cluster_bowenDist_lt hn hN hgap hε₀ hik w)
  have hpow : (2 : ℝ) ^ (i + 5) ≤ (2 : ℝ) ^ (max i 1 + 5) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : Dynamics.bowenDist f (n i)
        (f^[b] (f^[off] (moranTreeMap hn hN hgap hε₀ k w))) (f^[b] y) < ε₀ / 2 ^ (i + 5) :=
    h1_raw.trans_le (div_le_div_of_nonneg_left hε₀.le (by positivity) hpow)
  have h2 : Dynamics.bowenDist f (n i) (f^[b] y) (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X) <
      ε₀ / 2 ^ (i + 6) :=
    moranClusterMap_bowenDist_lt hn hN hgap hε₀ i (w ⟨i, Nat.lt_succ_of_le hik⟩) l
  have htri := Dynamics.bowenDist_triangle f (n i)
    (f^[b] (f^[off] (moranTreeMap hn hN hgap hε₀ k w))) (f^[b] y)
    (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X)
  have halg : ε₀ / (2 : ℝ) ^ (i + 5) + ε₀ / 2 ^ (i + 6) = 3 * ε₀ / 2 ^ (i + 6) := by
    rw [show i + 6 = (i + 5) + 1 by omega, pow_succ]
    ring
  linarith

/-- **Subword Orbit Shadowing**: `bowenDist < ε₀` form. -/
theorem moranTreeMap_subword_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {i k : ℕ} (hik : i ≤ k) (w : MoranTreeWord S N k) (l : Fin (N i)) :
    Dynamics.bowenDist f (n i)
        (f^[moranSubwordStart n m N i l.1] (moranTreeMap hn hN hgap hε₀ k w))
        (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X) < ε₀ := by
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (i + 6) := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (i + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hle : 3 * ε₀ / (2 : ℝ) ^ (i + 6) ≤ 3 * ε₀ / 64 :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hpow
  exact (moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ hik w l).trans_le
    (hle.trans (by linarith))

/-- Two level-`(k + 1)` words sharing the same level-`k` prefix agree within `ε₀ / 2 ^ (k + 6)`
on `[0, t_k)`. -/
theorem moranTreeMap_prefix_eq_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {k : ℕ} {w₁ w₂ : MoranTreeWord S N (k + 1)}
    (hpref : moranWordTrunc (Nat.le_succ k) w₁ = moranWordTrunc (Nat.le_succ k) w₂) :
    Dynamics.bowenDist f (moranTreeTime n m N k)
        (moranTreeMap hn hN hgap hε₀ (k + 1) w₁)
        (moranTreeMap hn hN hgap hε₀ (k + 1) w₂) <
      ε₀ / 2 ^ (k + 6) := by
  let x : X := moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (Nat.le_succ k) w₁)
  have hd1 := moranTreeMap_succ_prefix_bowenDist_lt hn hN hgap hε₀ k w₁
  have hd2 := moranTreeMap_succ_prefix_bowenDist_lt hn hN hgap hε₀ k w₂
  rw [← hpref] at hd2
  have htri := Dynamics.bowenDist_triangle f (moranTreeTime n m N k)
    (moranTreeMap hn hN hgap hε₀ (k + 1) w₁) x (moranTreeMap hn hN hgap hε₀ (k + 1) w₂)
  rw [Dynamics.bowenDist_comm f (moranTreeTime n m N k) x
    (moranTreeMap hn hN hgap hε₀ (k + 1) w₂)] at htri
  have halg : ε₀ / (2 : ℝ) ^ (k + 7) + ε₀ / 2 ^ (k + 7) = ε₀ / 2 ^ (k + 6) := by
    rw [show k + 7 = (k + 6) + 1 by omega, pow_succ]; ring
  linarith

/-- **Lemma 3.10**: distinct words in `MoranTreeWord S N k` have
`t_k`-Bowen distance strictly greater than `33 * ε₀ / 32`. -/
theorem moranTreeMap_separated {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    {k : ℕ} {w₁ w₂ : MoranTreeWord S N k} (hne : w₁ ≠ w₂) :
    33 * ε₀ / 32 <
      Dynamics.bowenDist f (moranTreeTime n m N k)
        (moranTreeMap hn hN hgap hε₀ k w₁) (moranTreeMap hn hN hgap hε₀ k w₂) := by
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin (k + 1), w₁ i ≠ w₂ i := by
    by_contra! hall; exact hne (funext hall)
  have hik : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
  let off : ℕ := moranClusterOffset n m N i.1
  have hoff_add : off + moranClusterTime n m N i.1 ≤ moranTreeTime n m N k := by
    have hle_i : off + moranClusterTime n m N i.1 ≤ moranTreeTime n m N i.1 := by
      cases hi : i.1 with
      | zero => simp [off, moranClusterOffset, hi, moranTreeTime_zero]
      | succ i' => simp [off, moranClusterOffset, hi, moranTreeTime_succ]
    exact hle_i.trans (moranTreeTime_mono hn hN hik)
  let y₁ : X := moranClusterMap hn hN hgap hε₀ i.1 (w₁ i)
  let y₂ : X := moranClusterMap hn hN hgap hε₀ i.1 (w₂ i)
  have hsep_c : 17 * ε₀ / 16 < Dynamics.bowenDist f (moranClusterTime n m N i.1) y₁ y₂ :=
    moranClusterMap_separated hn hN hgap hε₀ hS_sep hi_ne
  have hd1 : Dynamics.bowenDist f (moranClusterTime n m N i.1)
      (f^[off] (moranTreeMap hn hN hgap hε₀ k w₁)) y₁ < ε₀ / 2 ^ (max i.1 1 + 5) :=
    moranTreeMap_level_cluster_bowenDist_lt hn hN hgap hε₀ hik w₁
  have hd2 : Dynamics.bowenDist f (moranClusterTime n m N i.1)
      (f^[off] (moranTreeMap hn hN hgap hε₀ k w₂)) y₂ < ε₀ / 2 ^ (max i.1 1 + 5) :=
    moranTreeMap_level_cluster_bowenDist_lt hn hN hgap hε₀ hik w₂
  have htri1 := Dynamics.bowenDist_triangle f (moranClusterTime n m N i.1)
    y₁ (f^[off] (moranTreeMap hn hN hgap hε₀ k w₁)) y₂
  have htri2 := Dynamics.bowenDist_triangle f (moranClusterTime n m N i.1)
    (f^[off] (moranTreeMap hn hN hgap hε₀ k w₁))
    (f^[off] (moranTreeMap hn hN hgap hε₀ k w₂)) y₂
  rw [Dynamics.bowenDist_comm f (moranClusterTime n m N i.1) y₁
    (f^[off] (moranTreeMap hn hN hgap hε₀ k w₁))] at htri1
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (max i.1 1 + 5) := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (max i.1 1 + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have heps_le : ε₀ / 2 ^ (max i.1 1 + 5) ≤ ε₀ / 64 :=
    div_le_div_of_nonneg_left hε₀.le (by positivity) hpow
  have hmono := bowenDist_iterate_le_of_add_le f hoff_add
    (moranTreeMap hn hN hgap hε₀ k w₁) (moranTreeMap hn hN hgap hε₀ k w₂)
  linarith

/-- Injectivity of `moranTreeMap hn hN hgap hε₀ k`. -/
theorem moranTreeMap_injective {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (k : ℕ) : Function.Injective (moranTreeMap (S := S) hn hN hgap hε₀ k) := fun w₁ w₂ h ↦ by
  by_contra hne
  have hlt := moranTreeMap_separated hn hN hgap hε₀ hS_sep hne
  rw [h, Dynamics.bowenDist_self] at hlt
  linarith

/-- Finite tree level set $\mathcal{T}_k$ as image of `MoranTreeWord S N k`. -/
noncomputable def moranTreeSet {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) : Finset X := by
  classical
  exact (Finset.univ : Finset (MoranTreeWord S N k)).image (moranTreeMap hn hN hgap hε₀ k)

/-- Exact cardinality `#T_k = ∏_{i ≤ k} (#S_i)^{N_i}`. -/
theorem moranTreeSet_card {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (k : ℕ) :
    (moranTreeSet (S := S) hn hN hgap hε₀ k).card =
      ∏ i ∈ Finset.range (k + 1), (S i).card ^ N i := by
  classical
  rw [moranTreeSet, Finset.card_image_of_injective _
    (moranTreeMap_injective hn hN hgap hε₀ hS_sep k), Finset.card_univ, Fintype.card_pi,
    Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card (Fin (N i) → S i)) (k + 1)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Fintype.card_coe]

/-- Disjointness of level-`k` closed Bowen balls around distinct points of `moranTreeSet k`. -/
theorem pairwiseDisjoint_moranTreeSet_bowenClosedBall {f : X → X} {n m N : ℕ → ℕ}
    {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (k : ℕ) :
    (moranTreeSet (S := S) hn hN hgap hε₀ k : Set X).PairwiseDisjoint
      (fun z ↦ Dynamics.bowenClosedBall f (moranTreeTime n m N k) z (ε₀ / 2 ^ (k + 6))) := by
  classical
  intro z₁ hz₁ z₂ hz₂ hne
  rw [Finset.mem_coe, moranTreeSet, Finset.mem_image] at hz₁ hz₂
  obtain ⟨w₁, -, rfl⟩ := hz₁
  obtain ⟨w₂, -, rfl⟩ := hz₂
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [Dynamics.mem_bowenClosedBall_iff] at hp₁ hp₂
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg _ h)
  have hsep := moranTreeMap_separated hn hN hgap hε₀ hS_sep hw_ne
  have htri := Dynamics.bowenDist_triangle f (moranTreeTime n m N k)
    (moranTreeMap hn hN hgap hε₀ k w₁) p (moranTreeMap hn hN hgap hε₀ k w₂)
  rw [Dynamics.bowenDist_comm f (moranTreeTime n m N k) (moranTreeMap hn hN hgap hε₀ k w₁) p]
    at htri
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (k + 6) := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (k + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have heps_le : ε₀ / 2 ^ (k + 6) ≤ ε₀ / 64 :=
    div_le_div_of_nonneg_left hε₀.le (by positivity) hpow
  linarith

/-- **Lemma 3.11**: every level-`(k + 1)` closed Bowen ball
$\overline{B}_{t_{k+1}}(z(x, y), \varepsilon_0 / 2^{k+7})$ is contained in the parent level-`k`
closed Bowen ball $\overline{B}_{t_k}(x, \varepsilon_0 / 2^{k+6})$. -/
theorem bowenClosedBall_moranTreeMap_succ_subset {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) (w : MoranTreeWord S N (k + 1)) :
    Dynamics.bowenClosedBall f (moranTreeTime n m N (k + 1))
        (moranTreeMap hn hN hgap hε₀ (k + 1) w) (ε₀ / 2 ^ (k + 7)) ⊆
      Dynamics.bowenClosedBall f (moranTreeTime n m N k)
        (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (Nat.le_succ k) w))
        (ε₀ / 2 ^ (k + 6)) := by
  intro p hp
  rw [Dynamics.mem_bowenClosedBall_iff] at hp ⊢
  have hle_tk : Dynamics.bowenDist f (moranTreeTime n m N k)
      p (moranTreeMap hn hN hgap hε₀ (k + 1) w) ≤ ε₀ / 2 ^ (k + 7) := by
    refine (bowenDist_iterate_le_of_add_le f (a := 0) ?_ p _).trans hp
    simpa using moranTreeTime_mono hn hN (Nat.le_succ k)
  have hanc := moranTreeMap_succ_prefix_bowenDist_lt hn hN hgap hε₀ k w
  have htri := Dynamics.bowenDist_triangle f (moranTreeTime n m N k)
    p (moranTreeMap hn hN hgap hε₀ (k + 1) w)
    (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (Nat.le_succ k) w))
  have halg : ε₀ / (2 : ℝ) ^ (k + 7) + ε₀ / 2 ^ (k + 7) = ε₀ / 2 ^ (k + 6) := by
    rw [show k + 7 = (k + 6) + 1 by omega, pow_succ]; ring
  linarith

end TreeConstruction

/-! ## Section 3: Moran-Like Fractal and Birkhoff Level-Set Inclusion -/

section MoranFractalSection

variable {X : Type*} [PseudoMetricSpace X]

/-- Compact `k`-th level union
$F_k = \bigcup_{z \in \mathcal{T}_k} \overline{B}_{t_k}(z, \varepsilon_0 / 2^{k+6})$. -/
noncomputable def moranLevelCompact {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) : Set X :=
  ⋃ z ∈ moranTreeSet (S := S) hn hN hgap hε₀ k,
    Dynamics.bowenClosedBall f (moranTreeTime n m N k) z (ε₀ / 2 ^ (k + 6))

/-- Membership characterization for `moranLevelCompact`. -/
theorem mem_moranLevelCompact_iff {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) (x : X) :
    x ∈ moranLevelCompact (S := S) hn hN hgap hε₀ k ↔
      ∃ w : MoranTreeWord S N k,
        x ∈ Dynamics.bowenClosedBall f (moranTreeTime n m N k)
          (moranTreeMap hn hN hgap hε₀ k w) (ε₀ / 2 ^ (k + 6)) := by
  classical
  simp only [moranLevelCompact, moranTreeSet, mem_iUnion]
  exact ⟨fun ⟨_, hz, hx⟩ ↦ let ⟨w, _, hw⟩ := Finset.mem_image.mp hz; ⟨w, hw ▸ hx⟩,
    fun ⟨w, hx⟩ ↦ ⟨_, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hx⟩⟩

/-- Every `moranLevelCompact ... k` is closed when `f` is continuous. -/
theorem isClosed_moranLevelCompact {f : X → X} (hf : Continuous f) {n m N : ℕ → ℕ}
    {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) :
    IsClosed (moranLevelCompact (S := S) hn hN hgap hε₀ k) :=
  isClosed_biUnion_finset fun z _ ↦
    isClosed_bowenClosedBall hf (moranTreeTime n m N k) z (ε₀ / 2 ^ (k + 6))

/-- Every `moranLevelCompact ... k` is compact on a compact space. -/
theorem isCompact_moranLevelCompact [CompactSpace X] {f : X → X} (hf : Continuous f)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) :
    IsCompact (moranLevelCompact (S := S) hn hN hgap hε₀ k) :=
  (isClosed_moranLevelCompact hf hn hN hgap hε₀ k).isCompact

/-- Nonemptiness of `moranLevelCompact` whenever every `S i` is nonempty. -/
theorem moranLevelCompact_nonempty {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) (k : ℕ) :
    (moranLevelCompact (S := S) hn hN hgap hε₀ k).Nonempty := by
  let w : MoranTreeWord S N k := fun i _ ↦ ⟨(hS_ne i.1).choose, (hS_ne i.1).choose_spec⟩
  refine ⟨moranTreeMap hn hN hgap hε₀ k w,
    (mem_moranLevelCompact_iff hn hN hgap hε₀ k _).mpr ⟨w, ?_⟩⟩
  rw [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_self]
  positivity

/-- Nested level-compact inclusion $F_{k+1} \subseteq F_k$. -/
theorem moranLevelCompact_succ_subset {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) :
    moranLevelCompact (S := S) hn hN hgap hε₀ (k + 1) ⊆
      moranLevelCompact (S := S) hn hN hgap hε₀ k := by
  intro x hx
  obtain ⟨w, hw⟩ := (mem_moranLevelCompact_iff hn hN hgap hε₀ (k + 1) x).mp hx
  exact (mem_moranLevelCompact_iff hn hN hgap hε₀ k x).mpr
    ⟨moranWordTrunc (Nat.le_succ k) w,
      bowenClosedBall_moranTreeMap_succ_subset hn hN hgap hε₀ k w hw⟩

/-- Antitonicity of `moranLevelCompact` across all levels `i ≤ k`. -/
theorem moranLevelCompact_antitone {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    Antitone (moranLevelCompact (S := S) hn hN hgap hε₀) :=
  antitone_nat_of_succ_le (moranLevelCompact_succ_subset hn hN hgap hε₀)

/-- Moran-like fractal $F = \bigcap_{k \in \mathbb{N}} F_k$. -/
noncomputable def moranFractal {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) : Set X :=
  ⋂ k : ℕ, moranLevelCompact (S := S) hn hN hgap hε₀ k

/-- Definitional unfolding of `moranFractal`. -/
lemma moranFractal_def {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    moranFractal (S := S) hn hN hgap hε₀ =
      ⋂ k : ℕ, moranLevelCompact (S := S) hn hN hgap hε₀ k := by
  unfold moranFractal; rfl

/-- Every `x ∈ moranFractal` belongs to `moranLevelCompact k`. -/
theorem moranFractal_subset_moranLevelCompact {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) :
    moranFractal (S := S) hn hN hgap hε₀ ⊆ moranLevelCompact (S := S) hn hN hgap hε₀ k :=
  iInter_subset _ k

/-- `moranFractal` is closed for continuous `f`. -/
theorem isClosed_moranFractal {f : X → X} (hf : Continuous f) {n m N : ℕ → ℕ}
    {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    IsClosed (moranFractal (S := S) hn hN hgap hε₀) :=
  isClosed_iInter fun k ↦ isClosed_moranLevelCompact hf hn hN hgap hε₀ k

/-- `moranFractal` is compact on a compact space when `f` is continuous. -/
theorem isCompact_moranFractal [CompactSpace X] {f : X → X} (hf : Continuous f)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) :
    IsCompact (moranFractal (S := S) hn hN hgap hε₀) :=
  (isClosed_moranFractal hf hn hN hgap hε₀).isCompact

/-- Nonemptiness of `moranFractal` on a compact space with continuous `f` and nonempty `S i`. -/
theorem moranFractal_nonempty [CompactSpace X] {f : X → X} (hf : Continuous f)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) :
    (moranFractal (S := S) hn hN hgap hε₀).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (moranLevelCompact (S := S) hn hN hgap hε₀)
    (moranLevelCompact_succ_subset hn hN hgap hε₀)
    (fun k ↦ moranLevelCompact_nonempty hn hN hgap hε₀ hS_ne k)
    (isCompact_moranLevelCompact hf hn hN hgap hε₀ 0)
    (fun k ↦ isClosed_moranLevelCompact hf hn hN hgap hε₀ k)

/-- Any `x ∈ moranFractal` shadows every stage-`k` subblock along its `(k + 1)`-st word within
`ε₀ / 2 ^ (k + 5)` (the sharp form of `main.tex` lines 906–909). -/
theorem moranFractal_subword_bowenDist_lt {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (k : ℕ) {x : X} (hx : x ∈ moranFractal (S := S) hn hN hgap hε₀) :
    ∃ w : MoranTreeWord S N (k + 1),
      Dynamics.bowenDist f (moranTreeTime n m N (k + 1))
        x (moranTreeMap hn hN hgap hε₀ (k + 1) w) ≤ ε₀ / 2 ^ (k + 7) ∧
      ∀ l : Fin (N (k + 1)),
        Dynamics.bowenDist f (n (k + 1))
          (f^[moranSubwordStart n m N (k + 1) l.1] x) (w (Fin.last (k + 1)) l : X) <
        ε₀ / 2 ^ (k + 5) := by
  obtain ⟨w, hw⟩ := (mem_moranLevelCompact_iff hn hN hgap hε₀ (k + 1) x).mp
    (moranFractal_subset_moranLevelCompact hn hN hgap hε₀ (k + 1) hx)
  rw [Dynamics.mem_bowenClosedBall_iff] at hw
  refine ⟨w, hw, fun l ↦ ?_⟩
  let st := moranSubwordStart n m N (k + 1) l.1
  have hst_le : st + n (k + 1) ≤ moranTreeTime n m N (k + 1) :=
    moranSubwordStart_add_le_moranTreeTime n m N le_rfl l.2
  have h1 : Dynamics.bowenDist f (n (k + 1))
        (f^[st] x) (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) ≤ ε₀ / 2 ^ (k + 7) :=
    (bowenDist_iterate_le_of_add_le f hst_le x _).trans hw
  have h2 : Dynamics.bowenDist f (n (k + 1))
        (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) (w (Fin.last (k + 1)) l : X) <
      3 * ε₀ / 2 ^ (k + 1 + 6) :=
    moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ (le_rfl : k + 1 ≤ k + 1) w l
  have htri := Dynamics.bowenDist_triangle f (n (k + 1))
    (f^[st] x) (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) (w (Fin.last (k + 1)) l : X)
  have halg : ε₀ / (2 : ℝ) ^ (k + 7) + 3 * ε₀ / 2 ^ (k + 1 + 6) =
      ε₀ / 2 ^ (k + 5) := by
    rw [show k + 1 + 6 = k + 7 by omega, show k + 7 = (k + 5) + 2 by omega, pow_add]
    ring
  linarith

/-- Unique tree-level and subword block decomposition of any horizon `len ≥ t_0`
(`main.tex` line 901 / line 972). -/
theorem exists_moranTree_decomp {n m N : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    {len : ℕ} (hlen : moranTreeTime n m N 0 ≤ len) :
    ∃ (k j : ℕ), j < N (k + 1) ∧
      moranTreeTime n m N k ≤ len ∧ len < moranTreeTime n m N (k + 1) ∧
      moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len ∧
      len < moranTreeTime n m N k + (j + 1) * (n (k + 1) + m (k + 1)) := by
  classical
  have hex : ∃ r : ℕ, len < moranTreeTime n m N (r + 1) := by
    refine ⟨len, lt_of_lt_of_le (Nat.lt_succ_self len) ?_⟩
    exact (moranTreeTime_strictMono hn hN).id_le (len + 1)
  let k : ℕ := Nat.find hex
  have hk_lt : len < moranTreeTime n m N (k + 1) := Nat.find_spec hex
  have hk_ge : moranTreeTime n m N k ≤ len := by
    cases hk : k with
    | zero => exact hlen
    | succ k' =>
      have hnot := Nat.find_min hex (show k' < k by omega)
      omega
  let step : ℕ := n (k + 1) + m (k + 1)
  have hstep_pos : 0 < step := by have := hn (k + 1); dsimp [step]; omega
  let j : ℕ := (len - moranTreeTime n m N k) / step
  have hdiv_le : j * step ≤ len - moranTreeTime n m N k := Nat.div_mul_le_self _ _
  have hlt_succ : len - moranTreeTime n m N k < (j + 1) * step := by
    have h := Nat.lt_mul_div_succ (len - moranTreeTime n m N k) hstep_pos
    dsimp only [j]; nlinarith
  have hj_lt : j < N (k + 1) := by
    have h1 : moranTreeTime n m N k + j * step < moranTreeTime n m N k + N (k + 1) * step := by
      calc moranTreeTime n m N k + j * step
          ≤ len := by omega
        _ < moranTreeTime n m N (k + 1) := hk_lt
        _ = moranTreeTime n m N k + N (k + 1) * step :=
            moranTreeTime_succ_eq_add_mul hN k
    have hmul_lt : j * step < N (k + 1) * step := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  dsimp only [step] at hdiv_le hlt_succ
  exact ⟨k, j, hj_lt, hk_ge, hk_lt, by omega, by omega⟩

/-- Total uncovered gap and tail step count for horizon `len` decomposed at `(k, j)`. -/
def moranGapCount (n m N : ℕ → ℕ) (k j : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (k + 1), N i * m i) + j * m (k + 1) + (n (k + 1) + m (k + 1))

/-- Definitional unfolding of `moranGapCount`. -/
lemma moranGapCount_def (n m N : ℕ → ℕ) (k j : ℕ) :
    moranGapCount n m N k j =
      (∑ i ∈ Finset.range (k + 1), N i * m i) + j * m (k + 1) + (n (k + 1) + m (k + 1)) := by
  unfold moranGapCount; rfl

/-- Evaluation of `moranGapCount`. -/
@[simp] theorem moranGapCount_apply (n m N : ℕ → ℕ) (k j : ℕ) :
    moranGapCount n m N k j =
      (∑ i ∈ Finset.range (k + 1), N i * m i) + j * m (k + 1) + (n (k + 1) + m (k + 1)) := by
  unfold moranGapCount; rfl

/-- Total covered subword step count `(∑ i ≤ k, N i * n i) + j * n (k + 1)` at `(k, j)`. -/
def moranUsedLen (n N : ℕ → ℕ) (k j : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (k + 1), N i * n i) + j * n (k + 1)

/-- Definitional unfolding of `moranUsedLen`. -/
lemma moranUsedLen_def (n N : ℕ → ℕ) (k j : ℕ) :
    moranUsedLen n N k j = (∑ i ∈ Finset.range (k + 1), N i * n i) + j * n (k + 1) := by
  unfold moranUsedLen; rfl

/-- Evaluation of `moranUsedLen`. -/
@[simp] theorem moranUsedLen_apply (n N : ℕ → ℕ) (k j : ℕ) :
    moranUsedLen n N k j = (∑ i ∈ Finset.range (k + 1), N i * n i) + j * n (k + 1) := by
  unfold moranUsedLen; rfl

/-- Covered subword step count never exceeds `len` in a tree decomposition. -/
theorem moranUsedLen_le_of_decomp (n m N : ℕ → ℕ) {k j len : ℕ}
    (hle : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len) :
    moranUsedLen n N k j ≤ len := by
  rw [moranUsedLen_apply]
  have h1 := sum_mul_le_moranTreeTime n m N k
  have h2 : j * n (k + 1) ≤ j * (n (k + 1) + m (k + 1)) :=
    Nat.mul_le_mul_left j (Nat.le_add_right _ _)
  omega

/-- Covered plus gap/tail step counts cover any decomposed horizon `len`. -/
theorem le_moranUsedLen_add_moranGapCount {n m N : ℕ → ℕ} (hN : ∀ i, 1 ≤ N i)
    {k j len : ℕ} (hlt : len < moranTreeTime n m N k + (j + 1) * (n (k + 1) + m (k + 1))) :
    len ≤ moranUsedLen n N k j + moranGapCount n m N k j := by
  rw [moranUsedLen_apply, moranGapCount_apply]
  have htree : moranTreeTime n m N k ≤
      (∑ i ∈ Finset.range (k + 1), N i * n i) + ∑ i ∈ Finset.range (k + 1), N i * m i := by
    calc moranTreeTime n m N k
        ≤ ∑ i ∈ Finset.range (k + 1), N i * (n i + m i) := moranTreeTime_le_sum_mul_add hN k
      _ = (∑ i ∈ Finset.range (k + 1), N i * n i) + ∑ i ∈ Finset.range (k + 1), N i * m i := by
          simp_rw [Nat.mul_add, Finset.sum_add_distrib]
  have hstep : (j + 1) * (n (k + 1) + m (k + 1)) =
      j * n (k + 1) + j * m (k + 1) + (n (k + 1) + m (k + 1)) := by ring
  omega

private lemma abs_birkhoffSum_moranTreeTime_sub_sum_le {X : Type*} (f : X → X) {g : X → ℝ}
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) {n m N : ℕ → ℕ} (hN : ∀ i, 1 ≤ N i) :
    ∀ (k : ℕ) (x : X),
      |birkhoffSum f g (moranTreeTime n m N k) x -
          ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| ≤
        ((∑ i ∈ Finset.range (k + 1), N i * m i : ℕ) : ℝ) * M
  | 0, x => by
    have h0 := abs_birkhoffSum_uniformBlocks_sub_sum_le f hM (n 0) (m 0) (hN 0) x
    have hrew : (∑ l ∈ Finset.range (N 0), birkhoffSum f g (n 0) (f^[l * (n 0 + m 0)] x)) =
        ∑ l ∈ Finset.range (N 0), birkhoffSum f g (n 0) (f^[moranSubwordStart n m N 0 l] x) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [moranSubwordStart_zero]
    rw [moranTreeTime_zero, moranClusterTime_apply, show (0 : ℕ) + 1 = 1 from rfl,
      Finset.sum_range_one, Finset.sum_range_one, ← hrew]
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x)
    exact h0.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right (m 0) (Nat.sub_le (N 0) 1)) hM_nn)
  | k + 1, x => by
    have hih := abs_birkhoffSum_moranTreeTime_sub_sum_le f hM (n := n) (m := m) hN k x
    have hblk := abs_birkhoffSum_blocks_sub_sum_le f hM (n (k + 1)) (m (k + 1)) (N (k + 1))
      (f^[moranTreeTime n m N k] x)
    have htree_eq : moranTreeTime n m N (k + 1) =
        moranTreeTime n m N k + N (k + 1) * (n (k + 1) + m (k + 1)) :=
      moranTreeTime_succ_eq_add_mul hN k
    have hiter : ∀ l : ℕ,
        f^[m (k + 1) + l * (n (k + 1) + m (k + 1))] (f^[moranTreeTime n m N k] x) =
          f^[moranSubwordStart n m N (k + 1) l] x := fun l ↦ by
      rw [← Function.iterate_add_apply, moranSubwordStart_succ, add_comm (m (k + 1) + _)]
      congr 1; ring
    have hblk' :
        |birkhoffSum f g (N (k + 1) * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
            ∑ l ∈ Finset.range (N (k + 1)),
              birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| ≤
          ((N (k + 1) * m (k + 1) : ℕ) : ℝ) * M := by
      refine hblk.trans_eq' ?_
      congr 2
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hiter l]
    have hsplit : birkhoffSum f g (moranTreeTime n m N (k + 1)) x =
        birkhoffSum f g (moranTreeTime n m N k) x +
          birkhoffSum f g (N (k + 1) * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) := by
      rw [htree_eq, birkhoffSum_split_add_tree]
    have hsum_split :
        (∑ i ∈ Finset.range (k + 2), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) =
          (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
            ∑ l ∈ Finset.range (N (k + 1)),
              birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x) :=
      Finset.sum_range_succ _ (k + 1)
    have hdiff : birkhoffSum f g (moranTreeTime n m N (k + 1)) x -
          ∑ i ∈ Finset.range (k + 2), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x) =
        (birkhoffSum f g (moranTreeTime n m N k) x -
          ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
        (birkhoffSum f g (N (k + 1) * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
          ∑ l ∈ Finset.range (N (k + 1)),
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)) := by
      rw [hsplit, hsum_split]; ring
    rw [hdiff]
    have hnat : ((∑ i ∈ Finset.range (k + 1), N i * m i : ℕ) : ℝ) +
          ((N (k + 1) * m (k + 1) : ℕ) : ℝ) =
        ((∑ i ∈ Finset.range (k + 2), N i * m i : ℕ) : ℝ) := by
      norm_cast
      exact (Finset.sum_range_succ (fun i ↦ N i * m i) (k + 1)).symm
    calc |(_ - _) + (_ - _)|
        ≤ |birkhoffSum f g (moranTreeTime n m N k) x -
            ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
              birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| +
            |birkhoffSum f g (N (k + 1) * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
              ∑ l ∈ Finset.range (N (k + 1)),
                birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| :=
          abs_add_le _ _
      _ ≤ ((∑ i ∈ Finset.range (k + 1), N i * m i : ℕ) : ℝ) * M +
            ((N (k + 1) * m (k + 1) : ℕ) : ℝ) * M := add_le_add hih hblk'
      _ = ((∑ i ∈ Finset.range (k + 2), N i * m i : ℕ) : ℝ) * M := by rw [← add_mul, hnat]

/-- Decomposition of `birkhoffSum f g len x` along all completed subwords `(i, l)`
(`i ≤ k, l < N i` and `i = k + 1, l < j`) up to `moranGapCount n m N k j * M`. -/
theorem abs_birkhoffSum_moranTree_decomp_sub_le {X : Type*} (f : X → X) {g : X → ℝ}
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) {n m N : ℕ → ℕ} (hN : ∀ i, 1 ≤ N i)
    {k j len : ℕ}
    (hle : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len)
    (hlt : len < moranTreeTime n m N k + (j + 1) * (n (k + 1) + m (k + 1))) (x : X) :
    |birkhoffSum f g len x -
        ((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x))| ≤
      (moranGapCount n m N k j : ℝ) * M := by
  let a : ℕ := moranTreeTime n m N k + j * (n (k + 1) + m (k + 1))
  let rem : ℕ := len - a
  have hlen_eq : len = moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) + rem := by
    dsimp only [a, rem]; omega
  have hrem_le : rem ≤ n (k + 1) + m (k + 1) := by
    dsimp only [a, rem]
    have hmul : (j + 1) * (n (k + 1) + m (k + 1)) =
        j * (n (k + 1) + m (k + 1)) + (n (k + 1) + m (k + 1)) := by ring
    omega
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have h1 := abs_birkhoffSum_moranTreeTime_sub_sum_le f hM (n := n) (m := m) hN k x
  have h2_raw := abs_birkhoffSum_blocks_sub_sum_le f hM (n (k + 1)) (m (k + 1)) j
    (f^[moranTreeTime n m N k] x)
  have hiter : ∀ l : ℕ,
      f^[m (k + 1) + l * (n (k + 1) + m (k + 1))] (f^[moranTreeTime n m N k] x) =
        f^[moranSubwordStart n m N (k + 1) l] x := fun l ↦ by
    rw [← Function.iterate_add_apply, moranSubwordStart_succ, add_comm (m (k + 1) + _)]
    congr 1; ring
  have h2 :
      |birkhoffSum f g (j * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| ≤
        ((j * m (k + 1) : ℕ) : ℝ) * M := by
    refine h2_raw.trans_eq' ?_
    congr 2
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hiter l]
  have h3 : |birkhoffSum f g rem (f^[a] x)| ≤ ((n (k + 1) + m (k + 1) : ℕ) : ℝ) * M :=
    (abs_birkhoffSum_le_mul_tree f hM rem (f^[a] x)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_le) hM_nn)
  have hsplit : birkhoffSum f g len x =
      birkhoffSum f g (moranTreeTime n m N k) x +
        birkhoffSum f g (j * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) +
        birkhoffSum f g rem (f^[a] x) := by
    conv_lhs => rw [hlen_eq, birkhoffSum_split_add_tree, birkhoffSum_split_add_tree]
  have hdiff : birkhoffSum f g len x -
        ((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)) =
      ((birkhoffSum f g (moranTreeTime n m N k) x -
          ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
        (birkhoffSum f g (j * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x))) +
        birkhoffSum f g rem (f^[a] x) := by
    rw [hsplit]; ring
  rw [hdiff]
  have htri : |((_ - _) + (_ - _)) + birkhoffSum f g rem (f^[a] x)| ≤
      (|birkhoffSum f g (moranTreeTime n m N k) x -
          ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| +
        |birkhoffSum f g (j * (n (k + 1) + m (k + 1))) (f^[moranTreeTime n m N k] x) -
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)|) +
        |birkhoffSum f g rem (f^[a] x)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcast : ((∑ i ∈ Finset.range (k + 1), N i * m i : ℕ) : ℝ) +
        ((j * m (k + 1) : ℕ) : ℝ) + ((n (k + 1) + m (k + 1) : ℕ) : ℝ) =
      (moranGapCount n m N k j : ℝ) := by
    rw [moranGapCount_apply]; norm_cast
  calc |((_ - _) + (_ - _)) + birkhoffSum f g rem (f^[a] x)|
      ≤ (((∑ i ∈ Finset.range (k + 1), N i * m i : ℕ) : ℝ) * M +
          ((j * m (k + 1) : ℕ) : ℝ) * M) +
          ((n (k + 1) + m (k + 1) : ℕ) : ℝ) * M := htri.trans (add_le_add (add_le_add h1 h2) h3)
    _ = (moranGapCount n m N k j : ℝ) * M := by rw [← add_mul, ← add_mul, hcast]

/-- Asymptotic vanishing of `moranGapCount n m N k j / len`: for every `δ > 0`, there exist `K`
and `L₀ ≥ moranTreeTime n m N K` such that for all `len ≥ L₀` and all decomposed `(k, j)`,
`K ≤ k` and `(moranGapCount n m N k j : ℝ) ≤ δ * len`. -/
theorem exists_moranGapCount_le_mul_of_atTop {n m N : ℕ → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hN : ∀ i, 1 ≤ N i)
    (hm_div_n : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0))
    (hN_div₁ : Tendsto (fun k ↦ ((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / (N k : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K L₀ : ℕ), moranTreeTime n m N K ≤ L₀ ∧
      ∀ {len k j : ℕ}, L₀ ≤ len →
        moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len →
        len < moranTreeTime n m N (k + 1) →
        K ≤ k ∧ (moranGapCount n m N k j : ℝ) ≤ δ * (len : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hm_div_n (δ / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hN_div₁ (δ / 4) (by positivity)
  let K : ℕ := max K₁ K₂
  let C_K : ℝ := ∑ i ∈ Finset.range K, ((N i * m i : ℕ) : ℝ)
  let L₀ : ℕ := max (moranTreeTime n m N K) (⌈4 * C_K / δ⌉₊ + 1)
  refine ⟨K, L₀, le_max_left _ _, fun {len k j} hlen hdecomp hk_lt ↦ ?_⟩
  have hK_le_k : K ≤ k := by
    have hlt_t : moranTreeTime n m N K < moranTreeTime n m N (k + 1) :=
      (le_max_left _ _).trans hlen |>.trans_lt hk_lt
    exact Nat.lt_succ_iff.mp ((moranTreeTime_strictMono hn hN).lt_iff_lt.mp hlt_t)
  have hm_le : ∀ i ≥ K, (m i : ℝ) ≤ (δ / 4) * (n i : ℝ) := fun i hi ↦ by
    have hdi := hK₁ i ((le_max_left _ _).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      at hdi
    have hnpos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
    exact (div_le_iff₀ hnpos).mp hdi.le
  have hN_le : ∀ i ≥ K, (n (i + 1) : ℝ) + (m (i + 1) : ℝ) ≤ (δ / 4) * (N i : ℝ) := fun i hi ↦ by
    have hdi := hK₂ i ((le_max_right _ _).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))]
      at hdi
    have hNpos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr (hN i)
    exact (div_le_iff₀ hNpos).mp hdi.le
  have htk_le : (moranTreeTime n m N k : ℝ) ≤ (len : ℝ) := by
    have hle_t : moranTreeTime n m N k ≤ len := le_trans (Nat.le_add_right _ _) hdecomp
    exact_mod_cast hle_t
  have hCK_le : C_K ≤ (δ / 4) * (len : ℝ) := by
    have h1 : 4 * C_K / δ ≤ (⌈4 * C_K / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * C_K / δ⌉₊ : ℝ) ≤ (len : ℝ) := by
      exact_mod_cast (le_trans (by omega) ((le_max_right _ _).trans hlen))
    have hdiv : C_K / (δ / 4) ≤ (len : ℝ) := by linarith [show 4 * C_K / δ = C_K / (δ / 4) by ring]
    exact ((div_le_iff₀ (by positivity)).mp hdiv).trans_eq (mul_comm _ _)
  have hsum_nm : (∑ i ∈ Finset.range (k + 1), ((N i * m i : ℕ) : ℝ)) ≤
      (δ / 4) * (len : ℝ) + (δ / 4) * (len : ℝ) := by
    have hK_lt : K ≤ k + 1 := Nat.le_succ_of_le hK_le_k
    rw [← Finset.sum_range_add_sum_Ico _ hK_lt]
    have htail : (∑ i ∈ Finset.Ico K (k + 1), ((N i * m i : ℕ) : ℝ)) ≤ (δ / 4) * (len : ℝ) := by
      calc ∑ i ∈ Finset.Ico K (k + 1), ((N i * m i : ℕ) : ℝ)
          = ∑ i ∈ Finset.Ico K (k + 1), (N i : ℝ) * (m i : ℝ) := by
            exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
        _ ≤ ∑ i ∈ Finset.Ico K (k + 1), (N i : ℝ) * ((δ / 4) * (n i : ℝ)) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (hm_le i (Finset.mem_Ico.mp hi).1) (Nat.cast_nonneg _)
        _ = (δ / 4) * ∑ i ∈ Finset.Ico K (k + 1), ((N i * n i : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        _ ≤ (δ / 4) * ∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
              (fun _ _ _ ↦ Nat.cast_nonneg _)) (by positivity)
        _ ≤ (δ / 4) * (moranTreeTime n m N k : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast sum_mul_le_moranTreeTime n m N k
        _ ≤ (δ / 4) * (len : ℝ) := mul_le_mul_of_nonneg_left htk_le (by positivity)
    exact add_le_add hCK_le htail
  have hjm : ((j * m (k + 1) : ℕ) : ℝ) ≤ (δ / 4) * (len : ℝ) := by
    have hjn_le : ((j * n (k + 1) : ℕ) : ℝ) ≤ (len : ℝ) := by
      have h1 : j * n (k + 1) ≤ len := by
        have h2 : j * n (k + 1) ≤ j * (n (k + 1) + m (k + 1)) :=
          Nat.mul_le_mul_left j (Nat.le_add_right _ _)
        omega
      exact_mod_cast h1
    calc ((j * m (k + 1) : ℕ) : ℝ)
        = (j : ℝ) * (m (k + 1) : ℝ) := by push_cast; ring
      _ ≤ (j : ℝ) * ((δ / 4) * (n (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hm_le (k + 1) (Nat.le_succ_of_le hK_le_k)) (Nat.cast_nonneg _)
      _ = (δ / 4) * ((j * n (k + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (δ / 4) * (len : ℝ) := mul_le_mul_of_nonneg_left hjn_le (by positivity)
  have hlast : ((n (k + 1) + m (k + 1) : ℕ) : ℝ) ≤ (δ / 4) * (len : ℝ) := by
    have hNk_le : (N k : ℝ) ≤ (len : ℝ) := by
      have h1 : N k ≤ moranTreeTime n m N k := repCount_le_moranTreeTime hn k
      have h2 : moranTreeTime n m N k ≤ len := le_trans (Nat.le_add_right _ _) hdecomp
      exact_mod_cast h1.trans h2
    calc ((n (k + 1) + m (k + 1) : ℕ) : ℝ)
        = (n (k + 1) : ℝ) + (m (k + 1) : ℝ) := by push_cast; rfl
      _ ≤ (δ / 4) * (N k : ℝ) := hN_le k hK_le_k
      _ ≤ (δ / 4) * (len : ℝ) := mul_le_mul_of_nonneg_left hNk_le (by positivity)
  refine ⟨hK_le_k, ?_⟩
  rw [moranGapCount_apply]
  have hcast : ((∑ i ∈ Finset.range (k + 1), N i * m i + j * m (k + 1) +
        (n (k + 1) + m (k + 1)) : ℕ) : ℝ) =
      (∑ i ∈ Finset.range (k + 1), ((N i * m i : ℕ) : ℝ)) +
        ((j * m (k + 1) : ℕ) : ℝ) + ((n (k + 1) + m (k + 1) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  linarith

end MoranFractalSection

section MoranLevelSetInclusion

/-- **Lemma 3.13**: the Moran-like fractal `F` is contained in the Birkhoff
level set `birkhoffLevelSet f φ α`. -/
theorem moranFractal_subset_birkhoffLevelSet
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ}
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {err : ℕ → ℝ} (herr_lim : Tendsto err atTop (𝓝 0))
    (hS_birk : ∀ k, ∀ x ∈ S k, |birkhoffAverage ℝ f φ (n k) x - α| < err k)
    (hm_div_n : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0))
    (hN_div₁ : Tendsto (fun k ↦ ((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / (N k : ℝ)) atTop (𝓝 0)) :
    moranFractal (S := S) hn hN hgap hε₀ ⊆ birkhoffLevelSet f φ α := by
  intro x hx
  rw [mem_birkhoffLevelSet, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M_φ, hMφ_pos, hMφ⟩ := exists_pos_bound_tree hφ
  let M_g : ℝ := M_φ + |α|
  have hMg_pos : 0 < M_g := by positivity
  let g : X → ℝ := fun y ↦ φ y - α
  have hg_le : ∀ y : X, |g y| ≤ M_g := fun y ↦ (abs_sub _ _).trans (add_le_add (hMφ y) le_rfl)
  have hlim_sub : Tendsto (fun i : ℕ ↦ potentialOsc φ (ε₀ / 2 ^ (i + 4)) + max (err i) 0)
      atTop (𝓝 0) := by
    have h1 := tendsto_potentialOsc_dyadic_zero hφ hε₀ 4
    have h2 : Tendsto (fun i : ℕ ↦ max (err i) 0) atTop (𝓝 0) := by
      simpa using herr_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h1.add h2
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim_sub (ε / 4) (by positivity)
  have hsub_le : ∀ i ≥ K₁,
      potentialOsc φ (ε₀ / 2 ^ (i + 4)) + max (err i) 0 ≤ ε / 4 := fun i hi ↦ by
    have hd := hK₁ i hi
    have hnn : 0 ≤ potentialOsc φ (ε₀ / 2 ^ (i + 4)) + max (err i) 0 :=
      add_nonneg (potentialOsc_nonneg _ _) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd.le
  obtain ⟨K₂, L₀, hK₂_le, hgap_lim⟩ := exists_moranGapCount_le_mul_of_atTop hn hN hm_div_n hN_div₁
    (δ := ε / (4 * M_g)) (by positivity)
  let K : ℕ := max K₁ K₂
  let C_K : ℝ := (moranTreeTime n m N K : ℝ) * M_g
  let L₁ : ℕ := max (max L₀ (moranTreeTime n m N K)) (⌈4 * C_K / ε⌉₊ + 1)
  refine ⟨L₁, fun len hlen ↦ ?_⟩
  have hlen_t0 : moranTreeTime n m N 0 ≤ len :=
    (moranTreeTime_mono hn hN (Nat.zero_le K)).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans hlen))
  have hlen_pos : 0 < len := lt_of_lt_of_le (one_le_moranTreeTime hn hN 0) hlen_t0
  have hlen_rpos : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr hlen_pos
  obtain ⟨k, j, hj_lt, _, hk_lt, hdecomp_le, hdecomp_lt⟩ :=
    exists_moranTree_decomp hn hN hlen_t0
  have hgap_res := hgap_lim ((le_max_left _ _).trans ((le_max_left _ _).trans hlen))
    hdecomp_le hk_lt
  have hK₂_le_k : K₂ ≤ k := hgap_res.1
  have hK_le_k : K ≤ k := by
    have hlt_t : moranTreeTime n m N K < moranTreeTime n m N (k + 1) :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans hlen)).trans_lt hk_lt
    exact Nat.lt_succ_iff.mp ((moranTreeTime_strictMono hn hN).lt_iff_lt.mp hlt_t)
  have hK₁_le_k : K₁ ≤ k := (le_max_left _ _).trans hK_le_k
  obtain ⟨w, hw_dist, _⟩ := moranFractal_subword_bowenDist_lt hn hN hgap hε₀ k hx
  have hword_shad : ∀ (i : ℕ) (hik : i ≤ k + 1) (l : Fin (N i)),
      Dynamics.bowenDist f (n i) (f^[moranSubwordStart n m N i l.1] x)
          (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X) <
        ε₀ / 2 ^ (i + 4) := fun i hik l ↦ by
    let st := moranSubwordStart n m N i l.1
    have hst_le : st + n i ≤ moranTreeTime n m N (k + 1) :=
      moranSubwordStart_add_le_moranTreeTime n m N hik l.2
    have h1 : Dynamics.bowenDist f (n i)
          (f^[st] x) (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) ≤
        ε₀ / 2 ^ (k + 7) :=
      (bowenDist_iterate_le_of_add_le f hst_le x _).trans hw_dist
    have hpow : (2 : ℝ) ^ (i + 6) ≤ (2 : ℝ) ^ (k + 7) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1' : Dynamics.bowenDist f (n i)
          (f^[st] x) (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) ≤
        ε₀ / 2 ^ (i + 6) :=
      h1.trans (div_le_div_of_nonneg_left hε₀.le (by positivity) hpow)
    have h2 := moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ hik w l
    have htri := Dynamics.bowenDist_triangle f (n i) (f^[st] x)
      (f^[st] (moranTreeMap hn hN hgap hε₀ (k + 1) w)) (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X)
    have halg : ε₀ / (2 : ℝ) ^ (i + 6) + 3 * ε₀ / 2 ^ (i + 6) = ε₀ / 2 ^ (i + 4) := by
      rw [show i + 6 = (i + 4) + 2 by omega, pow_add]; ring
    linarith
  have hsub_block : ∀ (i : ℕ) (hik : i ≤ k + 1) (l : Fin (N i)),
      |birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l.1] x)| ≤
        (n i : ℝ) * (potentialOsc φ (ε₀ / 2 ^ (i + 4)) + max (err i) 0) := fun i hik l ↦ by
    let z : X := (w ⟨i, Nat.lt_succ_of_le hik⟩ l : X)
    have hz_mem : z ∈ S i := (w ⟨i, Nat.lt_succ_of_le hik⟩ l).2
    have hball : f^[moranSubwordStart n m N i l.1] x ∈
        Dynamics.bowenBall f (n i) z (ε₀ / 2 ^ (i + 4)) := by
      rw [Dynamics.mem_bowenBall_iff_bowenDist_lt (hn i)]
      dsimp only [z]; exact hword_shad i hik l
    have hosc := abs_birkhoffSum_sub_le_potentialOsc hφ hball
    have hbirk_z : |birkhoffSum f g (n i) z| ≤ (n i : ℝ) * max (err i) 0 := by
      have hnip : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
      have havg : |birkhoffAverage ℝ f φ (n i) z - α| ≤ max (err i) 0 :=
        (hS_birk i z hz_mem).le.trans (le_max_left (err i) 0)
      have hmul := mul_le_mul_of_nonneg_left havg hnip.le
      have hrew : (n i : ℝ) * (birkhoffAverage ℝ f φ (n i) z - α) = birkhoffSum f g (n i) z := by
        simp [g, birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, smul_eq_mul, mul_sub,
          inv_mul_eq_div, mul_div_cancel₀ _ hnip.ne']
      calc |birkhoffSum f g (n i) z|
          = |(n i : ℝ) * (birkhoffAverage ℝ f φ (n i) z - α)| := by rw [hrew]
        _ = (n i : ℝ) * |birkhoffAverage ℝ f φ (n i) z - α| := by rw [abs_mul, abs_of_pos hnip]
        _ ≤ (n i : ℝ) * max (err i) 0 := hmul
    have hdiff_eq : birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l.1] x) =
        (birkhoffSum f φ (n i) (f^[moranSubwordStart n m N i l.1] x) - birkhoffSum f φ (n i) z) +
          birkhoffSum f g (n i) z := by
      simp [g, birkhoffSum, Finset.sum_sub_distrib]
    rw [hdiff_eq, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hosc hbirk_z)
  have hsum_low :
      |∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
          birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| ≤ C_K := by
    calc |∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)|
        ≤ ∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
            |birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ Finset.range K, ∑ _l ∈ Finset.range (N i), (n i : ℝ) * M_g :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
            (abs_birkhoffSum_le_mul_tree f hg_le (n i) _)
      _ = (∑ i ∈ Finset.range K, ((N i * n i : ℕ) : ℝ)) * M_g := by
          simp [Finset.sum_mul, mul_assoc]
      _ ≤ C_K := by
          refine mul_le_mul_of_nonneg_right ?_ hMg_pos.le
          exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ K)) (fun _ _ _ ↦ Nat.zero_le _)).trans
            (sum_mul_le_moranTreeTime n m N K)
  have hsum_high :
      |∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| +
        |∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| ≤
        (len : ℝ) * (ε / 4) := by
    have h1 : |∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| ≤
        (∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) * (ε / 4) := by
      calc |∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
              birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)|
          ≤ ∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
              |birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i ∈ Finset.Ico K (k + 1), ∑ _l ∈ Finset.range (N i), (n i : ℝ) * (ε / 4) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun l hl ↦ ?_
            have hik : i ≤ k + 1 := Nat.le_of_lt (Finset.mem_Ico.mp hi).2
            have hiK₁ : K₁ ≤ i := (le_max_left _ _).trans (Finset.mem_Ico.mp hi).1
            exact (hsub_block i hik ⟨l, Finset.mem_range.mp hl⟩).trans
              (mul_le_mul_of_nonneg_left (hsub_le i hiK₁) (Nat.cast_nonneg _))
        _ = (∑ i ∈ Finset.Ico K (k + 1), ((N i * n i : ℕ) : ℝ)) * (ε / 4) := by
            simp [Finset.sum_mul, mul_assoc]
        _ ≤ (∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) * (ε / 4) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
              (fun _ _ _ ↦ Nat.cast_nonneg _)) (by positivity)
    have h2 : |∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| ≤
        ((j * n (k + 1) : ℕ) : ℝ) * (ε / 4) := by
      calc |∑ l ∈ Finset.range j,
              birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)|
          ≤ ∑ l ∈ Finset.range j,
              |birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.range j, (n (k + 1) : ℝ) * (ε / 4) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hlN : l < N (k + 1) := (Finset.mem_range.mp hl).trans hj_lt
            exact (hsub_block (k + 1) le_rfl ⟨l, hlN⟩).trans
              (mul_le_mul_of_nonneg_left (hsub_le (k + 1) (Nat.le_succ_of_le hK₁_le_k))
                (Nat.cast_nonneg _))
        _ = ((j * n (k + 1) : ℕ) : ℝ) * (ε / 4) := by simp [mul_assoc]
    have hused : (∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) +
          ((j * n (k + 1) : ℕ) : ℝ) ≤ (len : ℝ) := by
      have hcast : (∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) +
            ((j * n (k + 1) : ℕ) : ℝ) = (moranUsedLen n N k j : ℝ) := by
        rw [moranUsedLen_apply]; norm_cast
      rw [hcast]
      exact_mod_cast moranUsedLen_le_of_decomp n m N hdecomp_le
    linarith [mul_le_mul_of_nonneg_right hused (by positivity : 0 ≤ ε / 4)]
  have hdecomp := abs_birkhoffSum_moranTree_decomp_sub_le f hg_le hN hdecomp_le hdecomp_lt x
  have hgap_bd : (moranGapCount n m N k j : ℝ) * M_g ≤ (len : ℝ) * (ε / 4) := by
    have hmul := mul_le_mul_of_nonneg_right hgap_res.2 hMg_pos.le
    calc (moranGapCount n m N k j : ℝ) * M_g
        ≤ (ε / (4 * M_g) * (len : ℝ)) * M_g := hmul
      _ = (len : ℝ) * (ε / 4) := by field_simp [hMg_pos.ne']
  have hCK_lt : C_K < (len : ℝ) * (ε / 4) := by
    have h1 : 4 * C_K / ε ≤ (⌈4 * C_K / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * C_K / ε⌉₊ : ℝ) + 1 ≤ (len : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hlen
    have hlt : 4 * C_K / ε < (len : ℝ) := by linarith
    have hdiv : C_K / (ε / 4) < (len : ℝ) := by linarith [show 4 * C_K / ε = C_K / (ε / 4) by ring]
    rwa [div_lt_iff₀ (by positivity)] at hdiv
  have hsum_all_split :
      (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
          birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) =
        (∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
          birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
        ∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
          birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x) :=
    (Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hK_le_k)).symm
  have htot : |birkhoffSum f g len x| < (len : ℝ) * ε := by
    have htri : |birkhoffSum f g len x| ≤
        |birkhoffSum f g len x -
          ((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
              birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
            ∑ l ∈ Finset.range j,
              birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x))| +
        |∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| +
        |∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)| +
        |∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)| := by
      let s0 := birkhoffSum f g len x -
        ((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
            birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)) +
          ∑ l ∈ Finset.range j,
            birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x))
      let s1 := ∑ i ∈ Finset.range K, ∑ l ∈ Finset.range (N i),
        birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)
      let s2 := ∑ i ∈ Finset.Ico K (k + 1), ∑ l ∈ Finset.range (N i),
        birkhoffSum f g (n i) (f^[moranSubwordStart n m N i l] x)
      let s3 := ∑ l ∈ Finset.range j,
        birkhoffSum f g (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] x)
      have hrew : birkhoffSum f g len x = s0 + (s1 + (s2 + s3)) := by
        dsimp only [s0, s1, s2, s3]; rw [hsum_all_split]; ring
      conv_lhs => rw [hrew]
      linarith [abs_add_le s0 (s1 + (s2 + s3)), abs_add_le s1 (s2 + s3), abs_add_le s2 s3]
    have h4 : (len : ℝ) * (ε / 4) + (len : ℝ) * (ε / 4) + (len : ℝ) * (ε / 4) < (len : ℝ) * ε :=
      by nlinarith
    linarith
  have hdist : dist (birkhoffAverage ℝ f φ len x) α = |birkhoffSum f g len x| / (len : ℝ) := by
    rw [Real.dist_eq, ← abs_of_pos hlen_rpos, ← abs_div]
    congr 1
    simp only [g, birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, smul_eq_mul, inv_mul_eq_div, sub_div,
      mul_div_cancel_left₀ _ hlen_rpos.ne']
  rw [hdist, div_lt_iff₀ hlen_rpos]
  linarith

/-- Specialization of `moranFractal_subset_birkhoffLevelSet` to the
canonical lookahead repetition counts `N = moranRepCount n m`. -/
theorem moranFractal_moranRepCount_subset_birkhoffLevelSet
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {φ : X → ℝ} (hφ : Continuous φ) {f : X → X} {α : ℝ}
    {n m : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {err : ℕ → ℝ} (herr_lim : Tendsto err atTop (𝓝 0))
    (hS_birk : ∀ k, ∀ x ∈ S k, |birkhoffAverage ℝ f φ (n k) x - α| < err k)
    (hm_div_n : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0)) :
    moranFractal (S := S) hn (one_le_moranRepCount n m) hgap hε₀ ⊆ birkhoffLevelSet f φ α :=
  moranFractal_subset_birkhoffLevelSet hφ hn (one_le_moranRepCount n m) hgap hε₀
    herr_lim hS_birk hm_div_n (tendsto_add_div_moranRepCount n m)

end MoranLevelSetInclusion

end Papers.arxiv_2407_15027
