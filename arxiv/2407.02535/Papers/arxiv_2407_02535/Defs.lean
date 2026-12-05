module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Afshari, M. Afshari, "Eccentricity and
   algebraic connectivity of graphs", arXiv:2407.02535, https://arxiv.org/abs/2407.02535, DOI:
   https://doi.org/10.1016/j.disc.2025.114663. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Eccentricity Counts, Distance-Power Laplacians, and Algebraic Connectivity Lower Bounds

This module develops the eccentricity-counting parameter $s_\ell(G)$ (`eccentLeCount`) and
foundational spectral-combinatorial reductions under standard Lean axioms for B. Afshari and
M. Afshari, *Eccentricity and Algebraic Connectivity of Graphs* (`arXiv:2407.02535`,
`Eccentricity_and_algebraic_connectivity_of_graphs.tex`):

1. **Eccentricity count $s_\ell(G)$ (`eccentLeCount`)**: cardinality of the set of vertices of
   eccentricity at most $\ell$, its `Set.ncard` characterization, upper bound by $|V|$,
   monotonicity in both $\ell$ and $G$, isomorphism invariance, vanishing at $\ell = 0$ (on
   nontrivial vertex sets) and on disconnected graphs, saturation $s_{\mathrm{diam}(G)}(G) = |V|$
   on connected graphs, the distance-power identity $s_1(G^{(\ell)}) = s_\ell(G)$, and the
   characterization of universal vertices ($\mathrm{eccent}_G(u) \le 1 \iff \deg_G(u) = |V| - 1$).
2. **Universal-vertex lower bound and complete-graph algebraic connectivity**: the spectral bound
   $s_1(G) \le a(G)$ (`eccentLeCount_one_le_algebraicConnectivity`) and exact evaluation
   $a(\top) = |V|$ on any nontrivial finite vertex type (`algebraicConnectivity_top`).
3. **Positive-semidefinite distance-power reduction**: if $\gamma L(G) - L(G^{(\ell)})$ is positive
   semidefinite for $\gamma > 0$, then $s_\ell(G) / \gamma \le a(G)$
   (`div_le_algebraicConnectivity_of_posSemidef_sub_graphPower`).
4. **Diameter-at-most-two lower bound**: every connected graph on a nontrivial finite vertex set
   with $\mathrm{diam}(G) \le 2$ satisfies $1 \le a(G)$
   (`one_le_algebraicConnectivity_of_diam_le_two`).

## Main declarations

* **Eccentricity count $s_\ell(G)$ and combinatorial API**:
  `Papers.arxiv_2407_02535.eccentLeCount`,
  `Papers.arxiv_2407_02535.eccentLeCount_def`,
  `Papers.arxiv_2407_02535.eccentLeCount_eq_ncard`,
  `Papers.arxiv_2407_02535.eccentLeCount_le_card`,
  `Papers.arxiv_2407_02535.eccentLeCount_mono_right`,
  `Papers.arxiv_2407_02535.eccentLeCount_mono_left`,
  `Papers.arxiv_2407_02535.eccentLeCount_congr`,
  `Papers.arxiv_2407_02535.eccentLeCount_zero_of_nontrivial`,
  `Papers.arxiv_2407_02535.eccentLeCount_eq_zero_of_not_connected`,
  `Papers.arxiv_2407_02535.eccentLeCount_diam`,
  `Papers.arxiv_2407_02535.eccentLeCount_graphPower_one`,
  `Papers.arxiv_2407_02535.eccent_le_one_iff_degree_eq`,
  `Papers.arxiv_2407_02535.eccentLeCount_one_eq_card_degree_eq`.
* **Universal-vertex lower bound and complete graph**:
  `Papers.arxiv_2407_02535.eccentLeCount_one_le_algebraicConnectivity`,
  `Papers.arxiv_2407_02535.algebraicConnectivity_top`.
* **PSD distance-power reduction**:
  `Papers.arxiv_2407_02535.div_le_algebraicConnectivity_of_posSemidef_sub_graphPower`.
* **Diameter $\le 2$ lower bound**:
  `Papers.arxiv_2407_02535.one_le_algebraicConnectivity_of_diam_le_two`.

## Source correspondence

* `Eccentricity_and_algebraic_connectivity_of_graphs.tex`
  (`arXiv:2407.02535`):
  - Introduction (line 83, definition of $s_\ell$): `eccentLeCount`, `eccentLeCount_def`,
    `eccentLeCount_eq_ncard`, `eccentLeCount_le_card`, `eccentLeCount_mono_right`,
    `eccentLeCount_mono_left`, `eccentLeCount_congr`, `eccentLeCount_zero_of_nontrivial`.
  - Introduction (lines 88–89, universal-vertex count and $\lambda_2 \ge s_1$):
    `eccent_le_one_iff_degree_eq`, `eccentLeCount_one_eq_card_degree_eq`,
    `eccentLeCount_one_le_algebraicConnectivity`, `algebraicConnectivity_top`.
  - Introduction (line 103, $s_d = n$ on connected graphs): `eccentLeCount_diam`.
  - Proofs (`\label{g1}`, lines 123–135, disconnected vanishing $s_\ell = 0$, identity
    $s_1(G^\ell) = s_\ell(G)$, and PSD reduction $\gamma L(G) - L(G^\ell) \succeq 0 \implies
    \lambda_2 \ge s_\ell / \gamma$): `eccentLeCount_eq_zero_of_not_connected`,
    `eccentLeCount_graphPower_one`, `div_le_algebraicConnectivity_of_posSemidef_sub_graphPower`.
  - Diameter $\le 2$ eigenvalue lower bound ($\mathrm{diam}(G) \le 2 \implies \lambda_2 \ge 1$,
    used for the $d = 2$ case of the diameter corollary in lines 58 and 105):
    `one_le_algebraicConnectivity_of_diam_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02535

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Eccentricity Count $s_\ell(G)$ and Combinatorial Properties -/

/-- The number $s_\ell(G)$ of vertices in a finite simple graph $G$ whose eccentricity is at most
$\ell$. -/
noncomputable def eccentLeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  #(Finset.univ.filter fun u : V ↦ G.eccent u ≤ l)

/-- Definitional unfolding of `eccentLeCount` when the eccentricity bound predicate is decidable.
-/
theorem eccentLeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ)
    [DecidablePred fun u : V ↦ G.eccent u ≤ l] :
    eccentLeCount G l = #(Finset.univ.filter fun u : V ↦ G.eccent u ≤ l) := by
  unfold eccentLeCount
  congr!

/-- `Set.ncard` characterization of `eccentLeCount`. -/
theorem eccentLeCount_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    eccentLeCount G l = {u : V | G.eccent u ≤ l}.ncard := by
  classical
  rw [eccentLeCount_def, Set.ncard_eq_toFinset_card']
  congr 1
  ext u
  simp

/-- The number of vertices of eccentricity at most $\ell$ never exceeds $|V|$. -/
theorem eccentLeCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    eccentLeCount G l ≤ Fintype.card V := by
  classical
  rw [eccentLeCount_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ

/-- Monotonicity of `eccentLeCount` in the eccentricity threshold $\ell$. -/
theorem eccentLeCount_mono_right {V : Type*} [Fintype V] (G : SimpleGraph V) {l₁ l₂ : ℕ}
    (hl : l₁ ≤ l₂) :
    eccentLeCount G l₁ ≤ eccentLeCount G l₂ := by
  classical
  simp only [eccentLeCount_def]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.trans (Nat.cast_le.mpr hl)

/-- Monotonicity of `eccentLeCount` with respect to edge addition ($G \le H$). -/
theorem eccentLeCount_mono_left {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (l : ℕ) :
    eccentLeCount G l ≤ eccentLeCount H l := by
  classical
  simp only [eccentLeCount_def]
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eccent_le_iff] at hu ⊢
  exact fun v ↦ (edist_anti hGH).trans (hu v)

/-- Graph isomorphisms preserve `eccentLeCount`. -/
theorem eccentLeCount_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (l : ℕ) :
    eccentLeCount G l = eccentLeCount H l := by
  classical
  simp only [eccentLeCount_def]
  refine Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eccent_le_iff] at hu ⊢
    intro w
    rw [← e.apply_symm_apply w, e.edist_eq]
    exact hu (e.symm w)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eccent_le_iff] at hw ⊢
    intro v
    rw [← e.edist_eq, e.apply_symm_apply]
    exact hw (e v)

/-- On any nontrivial finite vertex set, no vertex has eccentricity $0$. -/
@[simp]
theorem eccentLeCount_zero_of_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    eccentLeCount G 0 = 0 := by
  classical
  rw [eccentLeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  simp [G.eccent_ne_zero u]

/-- If $G$ is not connected, every vertex has infinite extended eccentricity, so
$s_\ell(G) = 0$ for every $\ell \in \mathbb{N}$. -/
theorem eccentLeCount_eq_zero_of_not_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) (l : ℕ) :
    eccentLeCount G l = 0 := by
  classical
  rw [eccentLeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  rw [eccent_eq_top_of_not_connected hnc u]
  exact not_le_of_gt (ENat.natCast_lt_top l)

/-- On a connected finite graph $G$, every vertex has eccentricity at most $\mathrm{diam}(G)$, so
$s_{\mathrm{diam}(G)}(G) = |V|$. -/
theorem eccentLeCount_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    eccentLeCount G G.diam = Fintype.card V := by
  classical
  have : Nonempty V := hG.nonempty
  have hediam : (G.diam : ℕ∞) = G.ediam :=
    G.natCast_diam_eq_ediam_iff.mpr (G.connected_iff_ediam_ne_top.mp hG)
  rw [eccentLeCount_def, Finset.filter_eq_self.mpr, Finset.card_univ]
  intro u _
  rw [hediam]
  exact eccent_le_ediam

/-- Vertices of eccentricity at most $1$ in the $\ell$-th distance power $G^{(\ell)}$ are precisely
the vertices of eccentricity at most $\ell$ in $G$: $s_1(G^{(\ell)}) = s_\ell(G)$. -/
@[simp]
theorem eccentLeCount_graphPower_one {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    eccentLeCount (G.graphPower l) 1 = eccentLeCount G l := by
  classical
  simp only [eccentLeCount_def]
  congr 1
  ext u
  simp [eccent_le_iff, edist_graphPower_le_one_iff]

/-- On a nontrivial finite vertex set, a vertex $u$ has eccentricity at most $1$ in $G$ if and only
if it is universal, i.e. $\deg_G(u) = |V| - 1$. -/
theorem eccent_le_one_iff_degree_eq {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.eccent u ≤ 1 ↔ G.degree u = Fintype.card V - 1 := by
  classical
  have hge : 1 ≤ G.eccent u := Order.one_le_iff_ne_zero.mpr (G.eccent_ne_zero u)
  rw [hge.ge_iff_eq', eccent_eq_one_iff, ← card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne', Finset.mem_univ v⟩
  have hcard : #(Finset.univ.erase u) = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  constructor
  · intro hall
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.Subset.antisymm hsub fun v hv ↦
        (G.mem_neighborFinset u v).mpr (hall v (Finset.mem_erase.mp hv).1.symm)
    rw [heq, hcard]
  · intro hdeg v huv
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact (G.mem_neighborFinset u v).mp (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)

/-- On a nontrivial finite vertex set, $s_1(G)$ equals the number of vertices of degree $|V| - 1$.
-/
theorem eccentLeCount_one_eq_card_degree_eq {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    eccentLeCount G 1 = #(Finset.univ.filter fun u : V ↦ G.degree u = Fintype.card V - 1) := by
  classical
  rw [eccentLeCount_def]
  congr 1
  ext u
  simp [eccent_le_one_iff_degree_eq]

/-! ### 2. Universal-Vertex Lower Bound $s_1(G) \le a(G)$ and Complete Graphs -/

private lemma lapMatrix_mulVec_apply_of_eccent_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu0 : ∑ y : V, u y = 0)
    {x : V} (hx : G.eccent x ≤ 1) :
    (G.lapMatrix ℝ *ᵥ u) x = (Fintype.card V : ℝ) * u x := by
  rw [lapMatrix_mulVec_apply']
  have hneig : G.neighborFinset x = Finset.univ.erase x := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨Adj.ne', fun hyx ↦ (eccent_le_one_iff x).mp hx y hyx.symm⟩
  rw [hneig]
  have hsum : ∑ y ∈ Finset.univ.erase x, (u x - u y) = ∑ y : V, (u x - u y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, zero_add]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hu0,
    sub_zero]

/-- On any nontrivial finite vertex set, the algebraic connectivity of $G$ is at least the number
$s_1(G)$ of universal vertices. -/
theorem eccentLeCount_one_le_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    (eccentLeCount G 1 : ℝ) ≤ G.algebraicConnectivity := by
  classical
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
  let S : Finset V := Finset.univ.filter fun x : V ↦ G.eccent x ≤ (1 : ℕ)
  rw [eccentLeCount_def]
  change (#S : ℝ) ≤ G.algebraicConnectivity
  by_cases hex : ∃ x ∈ S, u x ≠ 0
  · obtain ⟨x, hxS, hux⟩ := hex
    have hx : G.eccent x ≤ 1 := by simpa [S] using hxS
    have h1 := lapMatrix_mulVec_apply_of_eccent_le_one G hu0 hx
    have h2 : (G.lapMatrix ℝ *ᵥ u) x = G.algebraicConnectivity * u x := by
      simpa using congr_fun heig x
    have hlam : G.algebraicConnectivity = Fintype.card V :=
      mul_right_cancel₀ hux (h2.symm.trans h1)
    rw [hlam]
    exact_mod_cast Finset.card_le_univ S
  · push Not at hex
    have huS_sq : ∑ x ∈ Sᶜ, u x ^ 2 = 1 := by
      have h0 : ∑ x ∈ S, u x ^ 2 = 0 := Finset.sum_eq_zero fun x hx ↦ by simp [hex x hx]
      linarith [Finset.sum_add_sum_compl S (fun x ↦ u x ^ 2)]
    let f : V × V → ℝ := fun p ↦ if G.Adj p.1 p.2 then (u p.1 - u p.2) ^ 2 else 0
    have hf_nonneg : ∀ p : V × V, 0 ≤ f p := fun p ↦ by
      dsimp only [f]; split_ifs <;> positivity
    have hsum1 : ∑ p ∈ Sᶜ ×ˢ S, f p = #S := by
      rw [Finset.sum_product]
      calc
        ∑ x ∈ Sᶜ, ∑ y ∈ S, f (x, y)
            = ∑ x ∈ Sᶜ, ∑ _y ∈ S, u x ^ 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
              have hxy : y ≠ x := fun h ↦ Finset.mem_compl.mp hx (h ▸ hy)
              have hadj : G.Adj x y :=
                ((eccent_le_one_iff y).mp (by simpa [S] using hy) x hxy).symm
              simp [f, hadj, hex y hy]
        _ = ∑ x ∈ Sᶜ, (#S : ℝ) * u x ^ 2 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (#S : ℝ) * ∑ x ∈ Sᶜ, u x ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = #S := by rw [huS_sq, mul_one]
    have hsum2 : ∑ p ∈ S ×ˢ Sᶜ, f p = #S := by
      rw [Finset.sum_product]
      calc
        ∑ x ∈ S, ∑ y ∈ Sᶜ, f (x, y)
            = ∑ _x ∈ S, ∑ y ∈ Sᶜ, u y ^ 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
              have hxy : x ≠ y := fun h ↦ Finset.mem_compl.mp hy (h ▸ hx)
              have hadj : G.Adj x y := (eccent_le_one_iff x).mp (by simpa [S] using hx) y hxy
              simp [f, hadj, hex x hx]
        _ = (#S : ℝ) * ∑ y ∈ Sᶜ, u y ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = #S := by rw [huS_sq, mul_one]
    have hdisj : Disjoint (Sᶜ ×ˢ S) (S ×ˢ Sᶜ) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        (Finset.mem_compl.mp (Finset.mem_product.mp hp1).1) (Finset.mem_product.mp hp2).1
    have htot_ge : 2 * (#S : ℝ) ≤ ∑ x : V, ∑ y : V, f (x, y) := by
      rw [← Fintype.sum_prod_type]
      calc
        2 * (#S : ℝ) = ∑ p ∈ Sᶜ ×ˢ S, f p + ∑ p ∈ S ×ˢ Sᶜ, f p := by linarith
        _ = ∑ p ∈ (Sᶜ ×ˢ S) ∪ (S ×ˢ Sᶜ), f p := (Finset.sum_union hdisj).symm
        _ ≤ ∑ p : V × V, f p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hf_nonneg p
    have hquad : G.algebraicConnectivity = (∑ x : V, ∑ y : V, f (x, y)) / 2 := by
      have hdot : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.algebraicConnectivity := by
        rw [heig, dotProduct_smul, smul_eq_mul]
        have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
        rw [huu, mul_one]
      rw [← hdot, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
    linarith

/-- The complete graph $\top$ on any nontrivial finite vertex set $V$ has algebraic connectivity
$|V|$. -/
theorem algebraicConnectivity_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = Fintype.card V := by
  classical
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
  have hex : ∃ x : V, u x ≠ 0 := by
    by_contra! h
    simp [h] at hu1
  obtain ⟨x, hx⟩ := hex
  have hecc : (⊤ : SimpleGraph V).eccent x ≤ 1 := by simp
  have h1 := lapMatrix_mulVec_apply_of_eccent_le_one (⊤ : SimpleGraph V) hu0 hecc
  have h2 : ((⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ u) x =
      (⊤ : SimpleGraph V).algebraicConnectivity * u x := by
    simpa using congr_fun heig x
  exact mul_right_cancel₀ hx (h2.symm.trans h1)

/-! ### 3. Positive-Semidefinite Distance-Power Reduction -/

/-- If $\gamma > 0$ and $\gamma L(G) - L(G^{(\ell)})$ is positive semidefinite on a nontrivial
finite vertex set, then $s_\ell(G) / \gamma \le a(G)$. -/
theorem div_le_algebraicConnectivity_of_posSemidef_sub_graphPower
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) (l : ℕ) [DecidableRel G.Adj] [DecidableRel (G.graphPower l).Adj]
    {γ : ℝ} (hγ : 0 < γ)
    (hpsd : (γ • G.lapMatrix ℝ - (G.graphPower l).lapMatrix ℝ).PosSemidef) :
    (eccentLeCount G l : ℝ) / γ ≤ G.algebraicConnectivity := by
  obtain ⟨z, hz1, hz0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
  have hnonneg := hpsd.dotProduct_mulVec_nonneg z
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hnonneg
  have hzL : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = G.algebraicConnectivity := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hzz : z ⬝ᵥ z = 1 := by simpa [dotProduct, sq] using hz1
    rw [hzz, mul_one]
  have hray := algebraicConnectivity_mul_sum_sq_le_lapMatrix (G.graphPower l) hz0
  rw [hz1, mul_one] at hray
  have hs1 := eccentLeCount_one_le_algebraicConnectivity (G.graphPower l)
  rw [eccentLeCount_graphPower_one] at hs1
  rw [hzL] at hnonneg
  rw [div_le_iff₀ hγ]
  linarith

/-! ### 4. Diameter-at-Most-Two Eigenvalue Lower Bound -/

/-- Every connected graph $G$ on a nontrivial finite vertex set with $\mathrm{diam}(G) \le 2$
satisfies $1 \le a(G)$. -/
theorem one_le_algebraicConnectivity_of_diam_le_two
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hd : G.diam ≤ 2) :
    1 ≤ G.algebraicConnectivity := by
  classical
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  obtain ⟨vmin, _, hvmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have hdiff : 0 < u vmax - u vmin := by
    by_contra! hle
    have hconst : ∀ z : V, u z = u vmin := fun z ↦
      le_antisymm ((hvmax z (Finset.mem_univ z)).trans (sub_nonpos.mp hle))
        (hvmin z (Finset.mem_univ z))
    have hsum : (Fintype.card V : ℝ) * u vmin = 0 := by simpa [hconst] using hu0
    have huv0 : u vmin = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hu_zero : ∀ z : V, u z = 0 := fun z ↦ (hconst z).trans huv0
    simp [hu_zero] at hu1
  have hne : vmax ≠ vmin := fun h ↦ by simp [h] at hdiff
  have heig_diff :
      (G.lapMatrix ℝ *ᵥ u) vmax - (G.lapMatrix ℝ *ᵥ u) vmin =
        G.algebraicConnectivity * (u vmax - u vmin) := by
    have hmax_eq : (G.lapMatrix ℝ *ᵥ u) vmax = G.algebraicConnectivity * u vmax := by
      simpa using congr_fun heig vmax
    have hmin_eq : (G.lapMatrix ℝ *ᵥ u) vmin = G.algebraicConnectivity * u vmin := by
      simpa using congr_fun heig vmin
    linarith
  have hmax_nonneg : ∀ z ∈ G.neighborFinset vmax, 0 ≤ u vmax - u z := fun z _ ↦
    sub_nonneg.mpr (hvmax z (Finset.mem_univ z))
  have hmin_nonneg : ∀ z ∈ G.neighborFinset vmin, 0 ≤ u z - u vmin := fun z _ ↦
    sub_nonneg.mpr (hvmin z (Finset.mem_univ z))
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist vmax vmin
  have hplen : p.length ≤ 2 :=
    hp.trans_le ((G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)).trans hd)
  have hge : u vmax - u vmin ≤ (G.lapMatrix ℝ *ᵥ u) vmax - (G.lapMatrix ℝ *ᵥ u) vmin := by
    have hmin_eq :
        (G.lapMatrix ℝ *ᵥ u) vmin = -∑ z ∈ G.neighborFinset vmin, (u z - u vmin) := by
      rw [lapMatrix_mulVec_apply', ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
    rw [lapMatrix_mulVec_apply', hmin_eq, sub_neg_eq_add]
    match p with
    | .nil => exact False.elim (hne rfl)
    | .cons h1 .nil =>
      have hle1 : u vmax - u vmin ≤ ∑ z ∈ G.neighborFinset vmax, (u vmax - u z) :=
        Finset.single_le_sum hmax_nonneg ((G.mem_neighborFinset vmax vmin).mpr h1)
      have hle2 : 0 ≤ ∑ z ∈ G.neighborFinset vmin, (u z - u vmin) :=
        Finset.sum_nonneg hmin_nonneg
      linarith
    | .cons (v := w) h1 (.cons h2 .nil) =>
      have hle1 : u vmax - u w ≤ ∑ z ∈ G.neighborFinset vmax, (u vmax - u z) :=
        Finset.single_le_sum hmax_nonneg ((G.mem_neighborFinset vmax w).mpr h1)
      have hle2 : u w - u vmin ≤ ∑ z ∈ G.neighborFinset vmin, (u z - u vmin) :=
        Finset.single_le_sum hmin_nonneg ((G.mem_neighborFinset vmin w).mpr h2.symm)
      linarith
    | .cons _ (.cons _ (.cons _ _)) =>
      simp only [Walk.length_cons] at hplen
      omega
  rw [heig_diff] at hge
  exact le_of_mul_le_mul_right (by linarith) hdiff

end Papers.arxiv_2407_02535
