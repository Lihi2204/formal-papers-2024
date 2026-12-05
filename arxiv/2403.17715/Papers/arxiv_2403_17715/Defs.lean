module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Definitions and Tree Classes for `arXiv:2403.17715v1`

This module formalizes the graph-theoretic and spectral invariants and recursive tree families from
Sections 1 and 2 of Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`):

- **Spectral invariants (`p-2-0325.tex:99-108`)**: adjacency eigenvalue membership `IsEigenvalue`,
  connected component count `numComponents` ($\omega(G)$), canonical cyclomatic number
  `SimpleGraph.cyclomaticNumber` ($c(G) = |E(G)| - |V(G)| + \omega(G)$), and Problem 1.2 extremal
  predicate `IsExtremalMultiplicity` ($m(G, \lambda) = 2c(G) + p(G) - 1$).
- **Vertex degree classes and counts (`p-2-0325.tex:329-351`)**: `IsPendantVertex` (bridging to
  `SimpleGraph.IsPendant` for $|V(G)| \ge 2$ and incorporating the paper's single-vertex
  convention), `IsQuasiPendantVertex`, `IsMajorVertex` ($d_G(x) \ge 3$), `pendantCount` ($p(G)$,
  with $p(G) = 2$ when $|V(G)| = 1$), `majorCount` ($\gamma(G)$), `IsPathGraph`, `IsCycleGraph`,
  canonical `SimpleGraph.deleteVertex` ($G - w$, from
  `PaperLib.Combinatorics.Domination.Contraction`), and `deleteVertices` ($G - S$).
- **Recursive tree families $\Gamma_k(\lambda)$ and $\Gamma^2_k(\lambda)$
  (`p-2-0325.tex:169-186, 219-291`)**: `IsCosineParam`, `isCosineParam_unique`, `InGammaZero`
  ($\Gamma_0(\lambda)$), `InGamma` ($\Gamma_k(\lambda)$), `InGammaTwoZero` ($\Gamma^2_0(\lambda)$),
  `InGammaTwo` ($\Gamma^2_k(\lambda)$), and `InGammaTwoRepaired`.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Polynomial

universe u v

/-! ### 1. Induced Subgraphs and Structural Predicates -/

section Subgraphs

variable {V : Type u}

/-- A graph `G` is a path graph if it is isomorphic to `pathGraph n` for some `n ≥ 1`. -/
def IsPathGraph (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n)

theorem isPathGraph_def (G : SimpleGraph V) :
    IsPathGraph G ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g pathGraph n) :=
  Iff.rfl

/-- A graph `G` is a cycle graph if it is isomorphic to `cycleGraph n` for some `n ≥ 3`. -/
def IsCycleGraph (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n)

theorem isCycleGraph_def (G : SimpleGraph V) :
    IsCycleGraph G ↔ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) :=
  Iff.rfl

/-- Decidable adjacency relation on the induced subgraph `C.toSimpleGraph` of a connected
component `C` of `G`. -/
scoped instance instDecidableRelConnectedComponentToSimpleGraphAdj (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    DecidableRel C.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- The induced subgraph $G - S$ obtained from `G` by deleting a set of vertices `S`
(`p-2-0325.tex:345-347`). -/
def deleteVertices (G : SimpleGraph V) (S : Set V) : SimpleGraph {v : V // v ∉ S} :=
  G.induce {v : V | v ∉ S}

theorem deleteVertices_def (G : SimpleGraph V) (S : Set V) :
    deleteVertices G S = G.induce {v : V | v ∉ S} := by
  ext u v
  rfl

@[simp]
theorem deleteVertices_adj (G : SimpleGraph V) (S : Set V) (u v : {x : V // x ∉ S}) :
    (deleteVertices G S).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

end Subgraphs

/-! ### 2. Adjacency Eigenvalues, Cyclomatic Number, and Vertex Counts -/

section GraphInvariants

variable {V : Type u}

/-- A real number `lam` is an eigenvalue of the adjacency matrix `A(G)` of a finite simple graph
`G` (`p-2-0325.tex:99-101`). -/
def IsEigenvalue [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : Prop :=
  lam ∈ G.spectrumMultiset

theorem isEigenvalue_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    IsEigenvalue G lam ↔ lam ∈ G.spectrumMultiset :=
  Iff.rfl

@[simp]
theorem isEigenvalue_iff_mem_spectrumMultiset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    IsEigenvalue G lam ↔ lam ∈ G.spectrumMultiset :=
  Iff.rfl

theorem isEigenvalue_iff_pos_eigenvalueMultiplicity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    IsEigenvalue G lam ↔ 0 < G.eigenvalueMultiplicity lam :=
  G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity lam

theorem isEigenvalue_iff_exists_eigenvector [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    IsEigenvalue G lam ↔ ∃ x : V → ℝ, x ≠ 0 ∧ x ∈ G.eigenspace lam :=
  G.mem_spectrumMultiset_iff_exists_eigenvector lam

theorem isEigenvalue_iff_eval_charpoly_eq_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    IsEigenvalue G lam ↔ ((G.adjMatrix ℝ).charpoly).eval lam = 0 :=
  G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero lam

theorem Iso.isEigenvalue_iff {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (lam : ℝ) :
    IsEigenvalue G lam ↔ IsEigenvalue H lam := by
  rw [isEigenvalue_def, isEigenvalue_def, e.spectrumMultiset_eq]

/-- The number of connected components $\omega(G)$ of a simple graph `G`
(`p-2-0325.tex:103-105`). -/
noncomputable def numComponents (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

theorem numComponents_def (G : SimpleGraph V) :
    numComponents G = Nat.card G.ConnectedComponent := by
  rfl

theorem numComponents_eq_card (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    numComponents G = Fintype.card G.ConnectedComponent := by
  rw [numComponents_def, Nat.card_eq_fintype_card]

@[simp]
theorem numComponents_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    numComponents G = 1 := by
  rw [numComponents_def, G.card_connectedComponent_eq_one_iff.mpr hG]

private lemma natCard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

/-- A vertex `v` is a pendant vertex of `G` if `d_G(v) = 1`, or if `G` has only one vertex
(`p-2-0325.tex:333-341`: "If $G$ has only one vertex, we assume $p(G) = 2$ and the single vertex is
also viewed as a pendant vertex of $G$"). -/
def IsPendantVertex (G : SimpleGraph V) (v : V) : Prop :=
  Nat.card (G.neighborSet v) = 1 ∨ Nat.card V = 1

theorem isPendantVertex_def (G : SimpleGraph V) (v : V) :
    IsPendantVertex G v ↔ Nat.card (G.neighborSet v) = 1 ∨ Nat.card V = 1 :=
  Iff.rfl

theorem isPendantVertex_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsPendantVertex G v ↔ G.degree v = 1 ∨ Fintype.card V = 1 := by
  rw [isPendantVertex_def, natCard_neighborSet_eq_degree, Nat.card_eq_fintype_card]

@[simp]
theorem isPendantVertex_iff_degree_eq_one_of_two_le_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsPendantVertex G v ↔ G.degree v = 1 := by
  rw [isPendantVertex_iff_degree]
  omega

theorem isPendantVertex_iff_isPendant_of_two_le_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsPendantVertex G v ↔ G.IsPendant v := by
  rw [isPendantVertex_iff_degree_eq_one_of_two_le_card G hcard, SimpleGraph.isPendant_iff]

theorem isPendantVertex_of_card_eq_one [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) (v : V) :
    IsPendantVertex G v := by
  rw [isPendantVertex_def]
  right
  rwa [Nat.card_eq_fintype_card]

/-- A vertex `v` is a quasi-pendant vertex of `G` if it is adjacent to a pendant vertex
(`p-2-0325.tex:335-336`). -/
def IsQuasiPendantVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u : V, G.Adj v u ∧ IsPendantVertex G u

theorem isQuasiPendantVertex_def (G : SimpleGraph V) (v : V) :
    IsQuasiPendantVertex G v ↔ ∃ u : V, G.Adj v u ∧ IsPendantVertex G u :=
  Iff.rfl

/-- A vertex `v` is a major vertex of `G` if `d_G(v) ≥ 3` (`p-2-0325.tex:336-337`). -/
def IsMajorVertex (G : SimpleGraph V) (v : V) : Prop :=
  3 ≤ Nat.card (G.neighborSet v)

theorem isMajorVertex_def (G : SimpleGraph V) (v : V) :
    IsMajorVertex G v ↔ 3 ≤ Nat.card (G.neighborSet v) :=
  Iff.rfl

@[simp]
theorem isMajorVertex_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsMajorVertex G v ↔ 3 ≤ G.degree v := by
  rw [isMajorVertex_def, natCard_neighborSet_eq_degree]

/-- The number of pendant vertices without the single-vertex override, i.e., the literal cardinality
$|\{v \in V(G) \mid d_G(v) = 1\}|$. -/
noncomputable def strictPendantCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // Nat.card (G.neighborSet v) = 1}

theorem strictPendantCount_def (G : SimpleGraph V) :
    strictPendantCount G = Nat.card {v : V // Nat.card (G.neighborSet v) = 1} := by
  rfl

theorem strictPendantCount_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    strictPendantCount G = (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  rw [strictPendantCount_def]
  simp_rw [natCard_neighborSet_eq_degree]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of pendant vertices $p(G)$ of a finite simple graph `G`, with the paper's standing
single-vertex convention $p(G) = 2$ when $|V(G)| = 1$ (`p-2-0325.tex:337-342`). -/
noncomputable def pendantCount (G : SimpleGraph V) : ℕ :=
  if Nat.card V = 1 then 2 else strictPendantCount G

theorem pendantCount_def (G : SimpleGraph V) :
    pendantCount G = if Nat.card V = 1 then 2 else strictPendantCount G := by
  rfl

theorem pendantCount_eq_ite_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantCount G =
      if Fintype.card V = 1 then 2 else (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  rw [pendantCount_def, Nat.card_eq_fintype_card, strictPendantCount_eq_card_filter]

@[simp]
theorem pendantCount_of_card_eq_one [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) :
    pendantCount G = 2 := by
  simp [pendantCount_def, hcard]

theorem pendantCount_of_two_le_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    pendantCount G = (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  have hne : Fintype.card V ≠ 1 := by omega
  simp [pendantCount_eq_ite_card_filter, hne]

theorem pendantCount_eq_strictPendantCount_of_two_le_card [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    pendantCount G = strictPendantCount G := by
  have hne : Fintype.card V ≠ 1 := by omega
  simp [pendantCount_def, hne]

/-- The number of major vertices $\gamma(G) = |\{v \in V(G) \mid d_G(v) \ge 3\}|$ of a finite
simple graph `G` (`p-2-0325.tex:337-338`). -/
noncomputable def majorCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // 3 ≤ Nat.card (G.neighborSet v)}

theorem majorCount_def (G : SimpleGraph V) :
    majorCount G = Nat.card {v : V // 3 ≤ Nat.card (G.neighborSet v)} := by
  rfl

theorem majorCount_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    majorCount G = (Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v).card := by
  rw [majorCount_def]
  simp_rw [natCard_neighborSet_eq_degree]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Problem 1.2 (`\label{p1-2}`, `p-2-0325.tex:120-124`): the property that a connected graph `G`
with eigenvalue `lam` achieves the Wang et al. extremal multiplicity bound
$m(G, \lambda) = 2c(G) + p(G) - 1$. -/
def IsExtremalMultiplicity [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : Prop :=
  G.Connected ∧ IsEigenvalue G lam ∧
    G.eigenvalueMultiplicity lam = 2 * G.cyclomaticNumber + pendantCount G - 1

theorem isExtremalMultiplicity_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    IsExtremalMultiplicity G lam ↔
      G.Connected ∧ IsEigenvalue G lam ∧
        G.eigenvalueMultiplicity lam = 2 * G.cyclomaticNumber + pendantCount G - 1 :=
  Iff.rfl

end GraphInvariants

/-! ### 3. Isomorphism Invariance of Degree Invariants -/

section IsoInvariants

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma Iso.natCard_neighborSet_eq (e : G ≃g H) (v : V) :
    Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (e v)) :=
  Nat.card_congr (e.mapNeighborSet v)

theorem Iso.isPendantVertex_iff (e : G ≃g H) (v : V) :
    IsPendantVertex G v ↔ IsPendantVertex H (e v) := by
  simp only [isPendantVertex_def, Iso.natCard_neighborSet_eq e v, Nat.card_congr e.toEquiv]

theorem Iso.isQuasiPendantVertex_iff (e : G ≃g H) (v : V) :
    IsQuasiPendantVertex G v ↔ IsQuasiPendantVertex H (e v) := by
  simp only [isQuasiPendantVertex_def]
  exact ⟨fun ⟨u, hadj, hp⟩ ↦ ⟨e u, e.map_rel_iff.mpr hadj, (Iso.isPendantVertex_iff e u).mp hp⟩,
    fun ⟨w, hadj, hp⟩ ↦ ⟨e.symm w, by simpa using e.symm.map_rel_iff.mpr hadj,
      by simpa using (Iso.isPendantVertex_iff e.symm w).mp hp⟩⟩

theorem Iso.isMajorVertex_iff (e : G ≃g H) (v : V) :
    IsMajorVertex G v ↔ IsMajorVertex H (e v) := by
  simp only [isMajorVertex_def, Iso.natCard_neighborSet_eq e v]

theorem Iso.strictPendantCount_eq (e : G ≃g H) :
    strictPendantCount G = strictPendantCount H := by
  rw [strictPendantCount_def, strictPendantCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun v ↦ by
    change Nat.card (G.neighborSet v) = 1 ↔ Nat.card (H.neighborSet (e v)) = 1
    rw [Iso.natCard_neighborSet_eq e v])

theorem Iso.pendantCount_eq (e : G ≃g H) :
    pendantCount G = pendantCount H := by
  rw [pendantCount_def, pendantCount_def, Nat.card_congr e.toEquiv, Iso.strictPendantCount_eq e]

theorem Iso.majorCount_eq (e : G ≃g H) :
    majorCount G = majorCount H := by
  rw [majorCount_def, majorCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun v ↦ by
    change 3 ≤ Nat.card (G.neighborSet v) ↔ 3 ≤ Nat.card (H.neighborSet (e v))
    rw [Iso.natCard_neighborSet_eq e v])

end IsoInvariants

/-! ### 4. Cosine Parameters and the Tree Classes $\Gamma_k(\lambda)$ and $\Gamma^2_k(\lambda)$ -/

section TreeClasses

/-- The coprime cosine parameterization $\lambda = 2\cos\left(\frac{i\pi}{m+1}\right)$ with
$1 \le i \le m$ and $\gcd(i, m+1) = 1$ (`p-2-0325.tex:163-164, 169-170, 219-221`). -/
def IsCosineParam (i m : ℕ) (lam : ℝ) : Prop :=
  1 ≤ i ∧ i ≤ m ∧ Nat.Coprime i (m + 1) ∧
    lam = 2 * Real.cos ((i : ℝ) * Real.pi / ((m : ℝ) + 1))

theorem isCosineParam_def (i m : ℕ) (lam : ℝ) :
    IsCosineParam i m lam ↔
      1 ≤ i ∧ i ≤ m ∧ Nat.Coprime i (m + 1) ∧
        lam = 2 * Real.cos ((i : ℝ) * Real.pi / ((m : ℝ) + 1)) :=
  Iff.rfl

/-- Uniqueness of the coprime cosine parameters `(i, m)` for a given real number `lam`. -/
theorem isCosineParam_unique {i₁ m₁ i₂ m₂ : ℕ} {lam : ℝ}
    (h₁ : IsCosineParam i₁ m₁ lam) (h₂ : IsCosineParam i₂ m₂ lam) :
    i₁ = i₂ ∧ m₁ = m₂ := by
  rcases h₁ with ⟨hi₁, hm₁, hcop₁, hlam₁⟩
  rcases h₂ with ⟨hi₂, hm₂, hcop₂, hlam₂⟩
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
  have hmem₁ : (i₁ : ℝ) * Real.pi / ((m₁ : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hm1_pos).mpr ?_⟩
    have hle : (i₁ : ℝ) ≤ (m₁ : ℝ) + 1 := by exact_mod_cast (by omega : i₁ ≤ m₁ + 1)
    nlinarith [Real.pi_pos]
  have hmem₂ : (i₂ : ℝ) * Real.pi / ((m₂ : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hm2_pos).mpr ?_⟩
    have hle : (i₂ : ℝ) ≤ (m₂ : ℝ) + 1 := by exact_mod_cast (by omega : i₂ ≤ m₂ + 1)
    nlinarith [Real.pi_pos]
  have hcos : Real.cos ((i₁ : ℝ) * Real.pi / ((m₁ : ℝ) + 1)) =
      Real.cos ((i₂ : ℝ) * Real.pi / ((m₂ : ℝ) + 1)) := by
    linarith
  have hinj := Real.strictAntiOn_cos.injOn hmem₁ hmem₂ hcos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcross_real : (i₁ : ℝ) * ((m₂ : ℝ) + 1) = (i₂ : ℝ) * ((m₁ : ℝ) + 1) := by
    have h1 := (div_eq_div_iff hm1_pos.ne' hm2_pos.ne').mp hinj
    exact mul_right_cancel₀ hpi_ne (by linarith)
  have hcross : i₁ * (m₂ + 1) = i₂ * (m₁ + 1) := by
    exact_mod_cast hcross_real
  have hdvd₁ : m₁ + 1 ∣ m₂ + 1 :=
    hcop₁.symm.dvd_of_dvd_mul_left ⟨i₂, by linarith⟩
  have hdvd₂ : m₂ + 1 ∣ m₁ + 1 :=
    hcop₂.symm.dvd_of_dvd_mul_left ⟨i₁, by linarith⟩
  have hm_eq : m₁ + 1 = m₂ + 1 := Nat.dvd_antisymm hdvd₁ hdvd₂
  have hm : m₁ = m₂ := by omega
  subst hm
  have hi : i₁ = i₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m₁ + 1) hcross
  exact ⟨hi, rfl⟩

/-- The base path family $\Gamma_0(\lambda) = \{P_n \mid n \equiv m \pmod{m+1}\}$ with respect to
$\lambda = 2\cos\left(\frac{i\pi}{m+1}\right)$ (`p-2-0325.tex:172`). -/
def InGammaZero {V : Type u} (lam : ℝ) (G : SimpleGraph V) : Prop :=
  ∃ i m n : ℕ, IsCosineParam i m lam ∧ 1 ≤ n ∧ n % (m + 1) = m ∧ Nonempty (G ≃g pathGraph n)

theorem inGammaZero_def {V : Type u} (lam : ℝ) (G : SimpleGraph V) :
    InGammaZero lam G ↔
      ∃ i m n : ℕ, IsCosineParam i m lam ∧ 1 ≤ n ∧ n % (m + 1) = m ∧ Nonempty (G ≃g pathGraph n) :=
  Iff.rfl

/-- The base path family $\Gamma^2_0(\lambda)$ obtained from trees $T \in \Gamma_0(\lambda)$ by
deleting a pendant vertex (`p-2-0325.tex:226-227`). -/
def InGammaTwoZero {V : Type u} (lam : ℝ) (G : SimpleGraph V) : Prop :=
  G.IsTree ∧
    ∃ (n : ℕ) (v : Fin n),
      InGammaZero lam (pathGraph n) ∧
        IsPendantVertex (pathGraph n) v ∧
        Nonempty (G ≃g deleteVertex (pathGraph n) v)

theorem inGammaTwoZero_def {V : Type u} (lam : ℝ) (G : SimpleGraph V) :
    InGammaTwoZero lam G ↔
      G.IsTree ∧
        ∃ (n : ℕ) (v : Fin n),
          InGammaZero lam (pathGraph n) ∧
            IsPendantVertex (pathGraph n) v ∧
            Nonempty (G ≃g deleteVertex (pathGraph n) v) :=
  Iff.rfl

/-- Predicate stating that in $T - w$, the neighborhood of `w` in a connected component `C` is a
pendant vertex of `C` (`p-2-0325.tex:175-185, 235-290`). -/
def AttachesAtPendant {V : Type u} (T : SimpleGraph V) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) : Prop :=
  ∀ u : C, T.Adj w u.1.1 → IsPendantVertex C.toSimpleGraph u

theorem attachesAtPendant_def {V : Type u} (T : SimpleGraph V) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    AttachesAtPendant T w C ↔
      ∀ u : C, T.Adj w u.1.1 → IsPendantVertex C.toSimpleGraph u :=
  Iff.rfl

/-- Predicate stating that in $T - w$, the unique neighbor of `w` lying in component `C` is not a
pendant vertex of `C` (`p-2-0325.tex:249-250, 262, 284-285`). -/
def AttachesAtNonPendant {V : Type u} (T : SimpleGraph V) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) : Prop :=
  ∃ u : C, T.Adj w u.1.1 ∧ ¬ IsPendantVertex C.toSimpleGraph u

theorem attachesAtNonPendant_def {V : Type u} (T : SimpleGraph V) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    AttachesAtNonPendant T w C ↔
      ∃ u : C, T.Adj w u.1.1 ∧ ¬ IsPendantVertex C.toSimpleGraph u :=
  Iff.rfl

/-- The recursive Wong et al. tree class $\Gamma_k(\lambda)$ (`p-2-0325.tex:171-185`).
- For $k = 0$, $\Gamma_0(\lambda)$ consists of paths $P_n$ with $n \equiv m \pmod{m+1}$.
- For $k + 1$, each $T \in \Gamma_{k+1}(\lambda)$ is a tree with $\gamma(T) = k + 1$ and a major
  vertex $w$ such that $T - w$ has one component in $\Gamma_k(\lambda)$, all other components in
  $\Gamma_0(\lambda)$, and the neighbor of $w$ in every component of $T - w$ is a pendant vertex of
  that component. -/
def InGamma : ℕ → ℝ → ∀ {V : Type u}, SimpleGraph V → Prop
  | 0, lam, _, T => InGammaZero lam T
  | k + 1, lam, _, T =>
      T.IsTree ∧ majorCount T = k + 1 ∧
        ∃ w, IsMajorVertex T w ∧
          (∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
          ∃ C₁ : (deleteVertex T w).ConnectedComponent,
            InGamma k lam C₁.toSimpleGraph ∧
            ∀ C : (deleteVertex T w).ConnectedComponent,
              C ≠ C₁ → InGammaZero lam C.toSimpleGraph

@[simp]
theorem inGamma_zero_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGamma 0 lam T ↔ InGammaZero lam T :=
  Iff.rfl

theorem inGamma_succ_iff {V : Type u} (k : ℕ) (lam : ℝ) (T : SimpleGraph V) :
    InGamma (k + 1) lam T ↔
      T.IsTree ∧ majorCount T = k + 1 ∧
        ∃ w : V, IsMajorVertex T w ∧
          (∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
          ∃ C₁ : (deleteVertex T w).ConnectedComponent,
            InGamma k lam C₁.toSimpleGraph ∧
            ∀ C : (deleteVertex T w).ConnectedComponent,
              C ≠ C₁ → InGammaZero lam C.toSimpleGraph :=
  Iff.rfl

/-- The recursive tree class $\Gamma^2_k(\lambda)$ introduced in Section 1 of the paper
(`p-2-0325.tex:219-291`).
- For $k = 0$, $\Gamma^2_0(\lambda)$ consists of trees obtained from $T \in \Gamma_0(\lambda)$ by
  deleting a pendant vertex.
- For $k = 1$, each $T \in \Gamma^2_1(\lambda)$ is a tree with $\gamma(T) = 1$ and a major vertex
  $w_1$ whose neighbor in every component of $T - w_1$ is a pendant vertex of that component, such
  that either (1) $T - w_1$ has exactly three components all from $\Gamma^2_0(\lambda)$, or
  (2) $T - w_1$ has exactly one component from $\Gamma^2_0(\lambda)$ and all other components from
  $\Gamma_0(\lambda)$.
- For $k = 2$ (`p-2-0325.tex:243-252`), each $T \in \Gamma^2_2(\lambda)$ is a tree with
  $\gamma(T) = 2$ and a major vertex $w_2$ satisfying branch (1) or (2).
- For $k = j + 3 \ge 3$ (`p-2-0325.tex:254-291`), each $T \in \Gamma^2_{j+3}(\lambda)$ is a tree
  with $\gamma(T) = j + 3$ and a major vertex $w$ satisfying branch (1), (2), or (3). -/
def InGammaTwo : ℕ → ℝ → ∀ {V : Type u}, SimpleGraph V → Prop
  | 0, lam, _, T => InGammaTwoZero lam T
  | 1, lam, _, T =>
      T.IsTree ∧ majorCount T = 1 ∧
        ∃ w, IsMajorVertex T w ∧
          (∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
          ((numComponents (deleteVertex T w) = 3 ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                InGammaTwoZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGammaTwoZero lam C₁.toSimpleGraph ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ → InGammaZero lam C.toSimpleGraph))
  | 2, lam, _, T =>
      T.IsTree ∧ majorCount T = 2 ∧
        ∃ w, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwo 1 lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma 1 lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C))
  | j + 3, lam, _, T =>
      T.IsTree ∧ majorCount T = j + 3 ∧
        ∃ w, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwo (j + 2) lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma (j + 2) lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C) ∨
            ((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
                C₁ ≠ C₂ ∧
                InGamma (j + 2) lam C₁.toSimpleGraph ∧
                InGammaTwoZero lam C₂.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → C ≠ C₂ → InGammaZero lam C.toSimpleGraph))

@[simp]
theorem inGammaTwo_zero_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwo 0 lam T ↔ InGammaTwoZero lam T :=
  Iff.rfl

theorem inGammaTwo_one_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwo 1 lam T ↔
      T.IsTree ∧ majorCount T = 1 ∧
        ∃ w : V, IsMajorVertex T w ∧
          (∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
          ((numComponents (deleteVertex T w) = 3 ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                InGammaTwoZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGammaTwoZero lam C₁.toSimpleGraph ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ → InGammaZero lam C.toSimpleGraph)) :=
  Iff.rfl

theorem inGammaTwo_two_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwo 2 lam T ↔
      T.IsTree ∧ majorCount T = 2 ∧
        ∃ w : V, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwo 1 lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma 1 lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C)) :=
  Iff.rfl

theorem inGammaTwo_add_three_iff {V : Type u} (j : ℕ) (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwo (j + 3) lam T ↔
      T.IsTree ∧ majorCount T = j + 3 ∧
        ∃ w : V, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwo (j + 2) lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma (j + 2) lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C) ∨
            ((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
                C₁ ≠ C₂ ∧
                InGamma (j + 2) lam C₁.toSimpleGraph ∧
                InGammaTwoZero lam C₂.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → C ≠ C₂ → InGammaZero lam C.toSimpleGraph)) :=
  Iff.rfl

/-- Repaired recursive tree class $\Gamma^2_k(\lambda)$ for the sufficiency ("If") direction of
Theorem 1.5 (`\label{1.4}`, `p-2-0325.tex:209-215, 456-539`), modifying `InGammaTwo` in two
respects: (a) at base level $k = 1$, the tree is required to have $\lambda$ as an eigenvalue
(automatic when $\lambda = 0$, $p(T) \ge 4$, or $T$ lies in Branch (2) of $\Gamma^2_1(\lambda)$),
and (b) at $k = 2$, Branch (3) is included alongside Branches (1) and (2). -/
def InGammaTwoRepaired : ℕ → ℝ → ∀ {V : Type u}, SimpleGraph V → Prop
  | 0, lam, _, T => InGammaTwoZero lam T
  | 1, lam, V, T =>
      InGammaTwo 1 lam T ∧
        ∀ [Fintype V] [DecidableEq V] [DecidableRel T.Adj], IsEigenvalue T lam
  | j + 2, lam, _, T =>
      T.IsTree ∧ majorCount T = j + 2 ∧
        ∃ w, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwoRepaired (j + 1) lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma (j + 1) lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C) ∨
            ((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
                C₁ ≠ C₂ ∧
                InGamma (j + 1) lam C₁.toSimpleGraph ∧
                InGammaTwoZero lam C₂.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → C ≠ C₂ → InGammaZero lam C.toSimpleGraph))

@[simp]
theorem inGammaTwoRepaired_zero_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwoRepaired 0 lam T ↔ InGammaTwoZero lam T :=
  Iff.rfl

theorem inGammaTwoRepaired_one_iff {V : Type u} (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwoRepaired 1 lam T ↔
      InGammaTwo 1 lam T ∧
        ∀ [Fintype V] [DecidableEq V] [DecidableRel T.Adj], IsEigenvalue T lam :=
  Iff.rfl

theorem inGammaTwoRepaired_add_two_iff {V : Type u} (j : ℕ) (lam : ℝ) (T : SimpleGraph V) :
    InGammaTwoRepaired (j + 2) lam T ↔
      T.IsTree ∧ majorCount T = j + 2 ∧
        ∃ w : V, IsMajorVertex T w ∧
          (((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ : (deleteVertex T w).ConnectedComponent,
                InGammaTwoRepaired (j + 1) lam C₁.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → InGammaZero lam C.toSimpleGraph) ∨
            (∃ C₁ : (deleteVertex T w).ConnectedComponent,
              InGamma (j + 1) lam C₁.toSimpleGraph ∧
              AttachesAtNonPendant T w C₁ ∧
              ∀ C : (deleteVertex T w).ConnectedComponent,
                C ≠ C₁ →
                  InGammaZero lam C.toSimpleGraph ∧ AttachesAtPendant T w C) ∨
            ((∀ C : (deleteVertex T w).ConnectedComponent, AttachesAtPendant T w C) ∧
              ∃ C₁ C₂ : (deleteVertex T w).ConnectedComponent,
                C₁ ≠ C₂ ∧
                InGamma (j + 1) lam C₁.toSimpleGraph ∧
                InGammaTwoZero lam C₂.toSimpleGraph ∧
                ∀ C : (deleteVertex T w).ConnectedComponent,
                  C ≠ C₁ → C ≠ C₂ → InGammaZero lam C.toSimpleGraph)) :=
  Iff.rfl

end TreeClasses

end Papers.arxiv_2403_17715
