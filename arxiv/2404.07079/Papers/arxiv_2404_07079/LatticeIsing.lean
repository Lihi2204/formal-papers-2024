module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v2), https://arxiv.org/abs/2404.07079v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Anisotropic Nearest-Neighbor Ferromagnetic Ising Model on $\mathbb{Z}^{d+s}$

Finite-volume hypercubes $\Lambda_N = \bar{\Lambda}_N \times \hat{\Lambda}_N \subset \mathbb{Z}^d
\times \mathbb{Z}^s$, planar and vertical nearest-neighbor edges with ferromagnetic couplings
$J_d > 0$ and $J_s > 0$, edge-restricted Hamiltonians $H_U$, partition functions $Z_U(J_d, J_s)$,
two-point spin correlation functions $\langle \sigma_x \sigma_y \rangle_U$, finite-volume
susceptibilities $\chi_{\Lambda_N}(J_d, J_s)$ and $\chi_{\Lambda_N^t}(J_d)$, hyperplane
translation invariance, GKS monotonicity in volume, and thermodynamic-limit susceptibilities
$\chi_{d+s}(J_d, J_s)$ and $\chi_d(J_d)$.

## Main declarations
- `Papers.arxiv_2404_07079.Site`, `Papers.arxiv_2404_07079.anisoDist`,
  `Papers.arxiv_2404_07079.anisoAdj`, `Papers.arxiv_2404_07079.siteAppendEquiv`,
  `Papers.arxiv_2404_07079.anisoGraphIsoIntLattice`.
- `Papers.arxiv_2404_07079.box`, `Papers.arxiv_2404_07079.BoxSite`,
  `Papers.arxiv_2404_07079.Edge`, `Papers.arxiv_2404_07079.IsPlanar`,
  `Papers.arxiv_2404_07079.IsVertical`, `Papers.arxiv_2404_07079.anisoCoupling`,
  `Papers.arxiv_2404_07079.restrictCoupling`, `Papers.arxiv_2404_07079.sliceVertices`,
  `Papers.arxiv_2404_07079.sliceEdges`.
- `Papers.arxiv_2404_07079.subHamiltonian`, `Papers.arxiv_2404_07079.subPartition`,
  `Papers.arxiv_2404_07079.subTwoPointCorr`, `Papers.arxiv_2404_07079.twoPointCorr`,
  `Papers.arxiv_2404_07079.sliceTwoPointCorr`.
- `Papers.arxiv_2404_07079.finiteSusceptibility`,
  `Papers.arxiv_2404_07079.sliceFiniteSusceptibility`,
  `Papers.arxiv_2404_07079.anisoSusceptibility`,
  `Papers.arxiv_2404_07079.planarSusceptibility`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v2`):
- Section 2: lattice $\mathbb{Z}^{d+s} = \mathbb{Z}^d \times \mathbb{Z}^s$,
  boxes $\Lambda_N = \bar{\Lambda}_N \times \hat{\Lambda}_N$, slices $\Lambda_N^w$, planar and
  vertical couplings $J_d, J_s$, Hamiltonian $H_{\Lambda_N}$, partition function
  $Z_{\Lambda_N}(J_d, J_s)$, two-point correlation function, finite-volume
  susceptibilities $\chi_{\Lambda_N}(J_d, J_s)$ and $\chi_{\Lambda_N^t}(J_d)$,
  and infinite-volume susceptibilities $\chi_{d+s}(J_d, J_s)$ and $\chi_d(J_d)$.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### The $(d+s)$-dimensional cubic lattice $\mathbb{Z}^{d+s} = \mathbb{Z}^d \times \mathbb{Z}^s$
-/

section LatticeGeometry

/-- Site type $\mathbb{Z}^{d+s} = \mathbb{Z}^d \times \mathbb{Z}^s$, writing $x = (u, t)$ with
$u \in \mathbb{Z}^d$ (`Fin d → ℤ`) and $t \in \mathbb{Z}^s$ (`Fin s → ℤ`). -/
abbrev Site (d s : ℕ) : Type := (Fin d → ℤ) × (Fin s → ℤ)

/-- Graph $\ell_1$ distance $|x - y| = \|u - u'\|_1 + \|t - t'\|_1$ on $\mathbb{Z}^{d+s}$. -/
def anisoDist {d s : ℕ} (x y : Site d s) : ℕ :=
  intL1Dist x.1 y.1 + intL1Dist x.2 y.2

/-- Definitional unfolding of `anisoDist`. -/
lemma anisoDist_def {d s : ℕ} (x y : Site d s) :
    anisoDist x y = intL1Dist x.1 y.1 + intL1Dist x.2 y.2 := rfl

/-- Reflexivity of `anisoDist`. -/
@[simp, grind =] lemma anisoDist_self {d s : ℕ} (x : Site d s) : anisoDist x x = 0 := by
  simp [anisoDist_def]

/-- Symmetry of `anisoDist`. -/
lemma anisoDist_comm {d s : ℕ} (x y : Site d s) : anisoDist x y = anisoDist y x := by
  simp [anisoDist_def, intL1Dist_comm]

/-- Nearest-neighbor adjacency $|x - y| = 1$ on $\mathbb{Z}^{d+s}$. -/
def anisoAdj {d s : ℕ} (x y : Site d s) : Prop := anisoDist x y = 1

/-- Definitional unfolding of `anisoAdj`. -/
lemma anisoAdj_def {d s : ℕ} (x y : Site d s) : anisoAdj x y ↔ anisoDist x y = 1 := Iff.rfl

/-- Symmetry of `anisoAdj`. -/
lemma anisoAdj_comm {d s : ℕ} (x y : Site d s) : anisoAdj x y ↔ anisoAdj y x := by
  rw [anisoAdj_def, anisoAdj_def, anisoDist_comm]

/-- Decidability of `anisoAdj`. -/
instance instDecidableAnisoAdj {d s : ℕ} (x y : Site d s) : Decidable (anisoAdj x y) :=
  inferInstanceAs (Decidable (anisoDist x y = 1))

/-- Characterization of nearest neighbors in $\mathbb{Z}^d \times \mathbb{Z}^s$ as either a planar
step ($t = t'$ and $\|u - u'\|_1 = 1$) or a vertical step ($u = u'$ and $\|t - t'\|_1 = 1$). -/
lemma anisoAdj_iff {d s : ℕ} (x y : Site d s) :
    anisoAdj x y ↔
      (x.2 = y.2 ∧ intL1Dist x.1 y.1 = 1) ∨ (x.1 = y.1 ∧ intL1Dist x.2 y.2 = 1) := by
  rw [anisoAdj_def, anisoDist_def, ← intL1Dist_eq_zero_iff (x := x.1),
    ← intL1Dist_eq_zero_iff (x := x.2)]
  omega

/-- Canonical coordinate equivalence $\mathbb{Z}^d \times \mathbb{Z}^s \simeq \mathbb{Z}^{d+s}$
via `Fin.append`. -/
def siteAppendEquiv (d s : ℕ) : Site d s ≃ (Fin (d + s) → ℤ) where
  toFun x := Fin.append x.1 x.2
  invFun z := (fun i ↦ z (Fin.castAdd s i), fun j ↦ z (Fin.natAdd d j))
  left_inv x := by ext i <;> simp
  right_inv z := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- `siteAppendEquiv` preserves $\ell_1$ distance:
$\|\mathrm{append}(u, t) - \mathrm{append}(u', t')\|_1 = \|u - u'\|_1 + \|t - t'\|_1$. -/
lemma intL1Dist_siteAppendEquiv {d s : ℕ} (x y : Site d s) :
    intL1Dist (siteAppendEquiv d s x) (siteAppendEquiv d s y) = anisoDist x y := by
  simp only [intL1Dist_def, intL1Norm_def, anisoDist_def, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [siteAppendEquiv]

/-- The nearest-neighbor graph on $\mathbb{Z}^d \times \mathbb{Z}^s$ is isomorphic to the
standard integer lattice graph `SimpleGraph.intLatticeGraph (d + s)`. -/
def anisoGraphIsoIntLattice (d s : ℕ) :
    ({ Adj := fun x y : Site d s ↦ anisoAdj x y
       symm.symm := fun _ _ h ↦ (anisoAdj_comm _ _).mp h
       loopless.irrefl := fun x h ↦ by simp [anisoAdj_def] at h } : SimpleGraph (Site d s)) ≃g
      intLatticeGraph (d + s) where
  toEquiv := siteAppendEquiv d s
  map_rel_iff' {x y} := by
    simp only [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_siteAppendEquiv]
    rfl

end LatticeGeometry

/-! ### Finite boxes $\Lambda_N = \bar{\Lambda}_N \times \hat{\Lambda}_N$, slices, and edges -/

section BoxesAndEdges

/-- The $(d+s)$-dimensional hypercube $\Lambda_N = \bar{\Lambda}_N \times \hat{\Lambda}_N$ of side
length $2N + 1$ centered at the origin, where $\bar{\Lambda}_N = B^\infty_N(0) \subset \mathbb{Z}^d$
and $\hat{\Lambda}_N = B^\infty_N(0) \subset \mathbb{Z}^s$. -/
def box (d s N : ℕ) : Finset (Site d s) :=
  (intLInfBall (0 : Fin d → ℤ) N) ×ˢ (intLInfBall (0 : Fin s → ℤ) N)

/-- Definitional unfolding of `box`. -/
lemma box_def (d s N : ℕ) :
    box d s N = (intLInfBall (0 : Fin d → ℤ) N) ×ˢ (intLInfBall (0 : Fin s → ℤ) N) := rfl

/-- Membership characterization for `box d s N`. -/
@[simp, grind =] lemma mem_box {d s N : ℕ} {x : Site d s} :
    x ∈ box d s N ↔ x.1 ∈ intLInfBall (0 : Fin d → ℤ) N ∧ x.2 ∈ intLInfBall (0 : Fin s → ℤ) N :=
  Finset.mem_product

/-- The origin $(0, 0)$ belongs to `box d s N` for every $N \in \mathbb{N}$. -/
lemma zero_mem_box (d s N : ℕ) : ((0 : Fin d → ℤ), (0 : Fin s → ℤ)) ∈ box d s N := by
  simp

/-- Every hypercube `box d s N` is nonempty. -/
lemma box_nonempty (d s N : ℕ) : (box d s N).Nonempty := ⟨(0, 0), zero_mem_box d s N⟩

/-- Monotonicity of `box d s N` in the radius $N$. -/
lemma box_mono {d s N M : ℕ} (hNM : N ≤ M) : box d s N ⊆ box d s M :=
  Finset.product_subset_product (intLInfBall_mono 0 hNM) (intLInfBall_mono 0 hNM)

/-- Nominal vertex type of the finite hypercube $\Lambda_N$. -/
@[ext] structure BoxSite (d s N : ℕ) : Type where
  /-- Ambient lattice coordinate $(u, t) \in \mathbb{Z}^d \times \mathbb{Z}^s$. -/
  val : Site d s
  /-- Membership in $\Lambda_N$. -/
  mem : val ∈ box d s N

/-- Decidable equality on `BoxSite d s N`. -/
instance instDecidableEqBoxSite (d s N : ℕ) : DecidableEq (BoxSite d s N) :=
  fun x y ↦ decidable_of_iff (x.val = y.val)
    ⟨fun h ↦ BoxSite.ext h, fun h ↦ congrArg BoxSite.val h⟩

/-- Fintype instance on `BoxSite d s N`. -/
instance instFintypeBoxSite (d s N : ℕ) : Fintype (BoxSite d s N) :=
  Fintype.ofEquiv ↥(box d s N)
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every `BoxSite d s N` is inhabited by the origin `(0, 0)`. -/
instance instNonemptyBoxSite (d s N : ℕ) : Nonempty (BoxSite d s N) :=
  ⟨⟨(0, 0), zero_mem_box d s N⟩⟩

/-- Adjacency predicate on unordered pairs `Sym2 (BoxSite d s N)`. -/
def sym2AnisoAdj {d s N : ℕ} (e : Sym2 (BoxSite d s N)) : Prop :=
  Sym2.lift ⟨fun x y ↦ anisoAdj x.val y.val, fun _ _ ↦ propext (anisoAdj_comm _ _)⟩ e

/-- Decidability of `sym2AnisoAdj`. -/
noncomputable instance instDecidableSym2AnisoAdj {d s N : ℕ} (e : Sym2 (BoxSite d s N)) :
    Decidable (sym2AnisoAdj e) :=
  Classical.dec _

/-- Undirected nearest-neighbor edges $E_N$ of $\mathbb{G}^{d+s}|_{\Lambda_N}$. -/
@[ext] structure Edge (d s N : ℕ) : Type where
  /-- Underlying unordered vertex pair `{x, y}` in $\Lambda_N$. -/
  ends : Sym2 (BoxSite d s N)
  /-- Nearest-neighbor adjacency proof $|x - y| = 1$. -/
  adj : sym2AnisoAdj ends

/-- Decidable equality on `Edge d s N`. -/
instance instDecidableEqEdge (d s N : ℕ) : DecidableEq (Edge d s N) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.ends = e₂.ends)
    ⟨fun h ↦ Edge.ext h, fun h ↦ congrArg Edge.ends h⟩

/-- Fintype instance on `Edge d s N` via equivalence with `{e : Sym2 (BoxSite d s N) //
sym2AnisoAdj e}`. -/
noncomputable instance instFintypeEdge (d s N : ℕ) : Fintype (Edge d s N) :=
  Fintype.ofEquiv {e : Sym2 (BoxSite d s N) // sym2AnisoAdj e}
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun e ↦ ⟨e.ends, e.adj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Edge.ends` is injective. -/
lemma edgeEnds_injective {d s N : ℕ} : Function.Injective (@Edge.ends d s N) :=
  fun _ _ h ↦ Edge.ext h

/-- No edge in `Edge d s N` is a self-loop (`IsDiag`). -/
lemma not_isDiag_edgeEnds {d s N : ℕ} (e : Edge d s N) : ¬ e.ends.IsDiag := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    intro hdiag
    have hxy : x = y := Sym2.mk_isDiag_iff.mp hdiag
    subst hxy
    simp [sym2AnisoAdj, anisoAdj_def] at he

/-- Helper constructor for an edge in `Edge d s N` from adjacent endpoints. -/
def mkEdge {d s N : ℕ} {x y : BoxSite d s N} (h : anisoAdj x.val y.val) : Edge d s N :=
  ⟨s(x, y), h⟩

/-- Endpoint pair of `mkEdge`. -/
@[simp, grind =] lemma edgeEnds_mkEdge {d s N : ℕ} {x y : BoxSite d s N}
    (h : anisoAdj x.val y.val) : (mkEdge h).ends = s(x, y) := rfl

/-- An edge $\{x, y\} \in E_N$ is *planar* if $x = (u, t)$ and $y = (u', t)$ share the same
$\mathbb{Z}^s$-coordinate. -/
def IsPlanar {d s N : ℕ} (e : Edge d s N) : Prop :=
  Sym2.lift ⟨fun x y ↦ x.val.2 = y.val.2, fun _ _ ↦ propext eq_comm⟩ e.ends

/-- Definitional unfolding of `IsPlanar`. -/
lemma isPlanar_def {d s N : ℕ} (e : Edge d s N) :
    IsPlanar e =
      Sym2.lift ⟨fun x y ↦ x.val.2 = y.val.2, fun _ _ ↦ propext eq_comm⟩ e.ends := rfl

/-- Characterization of `IsPlanar` on `mkEdge`. -/
@[simp, grind =] lemma isPlanar_mkEdge {d s N : ℕ} {x y : BoxSite d s N}
    (h : anisoAdj x.val y.val) : IsPlanar (mkEdge h) ↔ x.val.2 = y.val.2 := Iff.rfl

/-- Decidability of `IsPlanar`. -/
noncomputable instance instDecidablePredIsPlanar {d s N : ℕ} : DecidablePred (@IsPlanar d s N) :=
  fun _ ↦ Classical.dec _

/-- An edge $\{x, y\} \in E_N$ is *vertical* if $x = (u, t)$ and $y = (u, t')$ share the same
$\mathbb{Z}^d$-coordinate. -/
def IsVertical {d s N : ℕ} (e : Edge d s N) : Prop :=
  Sym2.lift ⟨fun x y ↦ x.val.1 = y.val.1, fun _ _ ↦ propext eq_comm⟩ e.ends

/-- Definitional unfolding of `IsVertical`. -/
lemma isVertical_def {d s N : ℕ} (e : Edge d s N) :
    IsVertical e =
      Sym2.lift ⟨fun x y ↦ x.val.1 = y.val.1, fun _ _ ↦ propext eq_comm⟩ e.ends := rfl

/-- Characterization of `IsVertical` on `mkEdge`. -/
@[simp, grind =] lemma isVertical_mkEdge {d s N : ℕ} {x y : BoxSite d s N}
    (h : anisoAdj x.val y.val) : IsVertical (mkEdge h) ↔ x.val.1 = y.val.1 := Iff.rfl

/-- Every edge in $E_N$ is planar if and only if it is not vertical. -/
lemma isPlanar_iff_not_isVertical {d s N : ℕ} (e : Edge d s N) :
    IsPlanar e ↔ ¬ IsVertical e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [IsPlanar, IsVertical, Sym2.lift_mk]
    have hadj : anisoAdj x.val y.val := he
    rw [anisoAdj_iff] at hadj
    rcases hadj with ⟨ht, hu⟩ | ⟨hu, ht⟩
    · refine ⟨fun _ h ↦ ?_, fun _ ↦ ht⟩
      have h0 : intL1Dist x.val.1 y.val.1 = 0 := intL1Dist_eq_zero_iff.mpr h
      omega
    · refine ⟨fun ht' ↦ ?_, fun h ↦ (h hu).elim⟩
      have h0 : intL1Dist x.val.2 y.val.2 = 0 := intL1Dist_eq_zero_iff.mpr ht'
      omega

/-- Anisotropic nearest-neighbor coupling $J_{\{x, y\}}$ taking value $J_d$ on planar edges and
$J_s$ on vertical edges. -/
noncomputable def anisoCoupling {d s N : ℕ} (J_d J_s : ℝ) (e : Edge d s N) : ℝ :=
  if IsPlanar e then J_d else J_s

/-- Definitional unfolding of `anisoCoupling`. -/
lemma anisoCoupling_def {d s N : ℕ} (J_d J_s : ℝ) (e : Edge d s N) :
    anisoCoupling J_d J_s e = if IsPlanar e then J_d else J_s := rfl

/-- Value of `anisoCoupling` on a planar edge. -/
lemma anisoCoupling_of_isPlanar {d s N : ℕ} (J_d J_s : ℝ) {e : Edge d s N} (he : IsPlanar e) :
    anisoCoupling J_d J_s e = J_d := by
  rw [anisoCoupling_def, ite_eq_left_iff.mpr fun h ↦ (h he).elim]

/-- Value of `anisoCoupling` on a vertical edge. -/
lemma anisoCoupling_of_isVertical {d s N : ℕ} (J_d J_s : ℝ) {e : Edge d s N} (he : IsVertical e) :
    anisoCoupling J_d J_s e = J_s := by
  rw [anisoCoupling_def]; split_ifs with hp
  · exact ((isPlanar_iff_not_isVertical e).mp hp he).elim
  · rfl

/-- Nonnegativity of `anisoCoupling` when $0 \le J_d$ and $0 \le J_s$. -/
lemma anisoCoupling_nonneg {d s N : ℕ} {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s)
    (e : Edge d s N) : 0 ≤ anisoCoupling J_d J_s e := by
  rw [anisoCoupling_def]; split_ifs; exacts [hJd, hJs]

/-- Edge coupling restricted to an edge subset $U \subseteq E_N$ (zero outside $U$). -/
def restrictCoupling {d s N : ℕ} (J : Edge d s N → ℝ) (U : Finset (Edge d s N))
    (e : Edge d s N) : ℝ :=
  if e ∈ U then J e else 0

/-- Definitional unfolding of `restrictCoupling`. -/
lemma restrictCoupling_def {d s N : ℕ} (J : Edge d s N → ℝ) (U : Finset (Edge d s N))
    (e : Edge d s N) : restrictCoupling J U e = if e ∈ U then J e else 0 := rfl

/-- Nonnegativity of `restrictCoupling`. -/
lemma restrictCoupling_nonneg {d s N : ℕ} {J : Edge d s N → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (U : Finset (Edge d s N)) (e : Edge d s N) : 0 ≤ restrictCoupling J U e := by
  rw [restrictCoupling_def]; split_ifs; exacts [hJ e, le_rfl]

/-- Monotonicity of `restrictCoupling` under edge-set inclusion $U_1 \subseteq U_2$ for nonnegative
couplings. -/
lemma restrictCoupling_mono {d s N : ℕ} {J : Edge d s N → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {U₁ U₂ : Finset (Edge d s N)} (hU : U₁ ⊆ U₂) (e : Edge d s N) :
    restrictCoupling J U₁ e ≤ restrictCoupling J U₂ e := by
  rw [restrictCoupling_def, restrictCoupling_def]
  by_cases he : e ∈ U₁
  · simp [he, hU he]
  · simp only [he, ↓reduceIte]; split_ifs; exacts [hJ e, le_rfl]

/-- The $d$-dimensional hyperplane slice $\Lambda_N^w = \{(u, w) \in \Lambda_N\}$ for
$w \in \hat{\Lambda}_N$. -/
def sliceVertices (d s N : ℕ) (w : intLInfBall (0 : Fin s → ℤ) N) : Finset (BoxSite d s N) :=
  Finset.univ.filter fun x : BoxSite d s N ↦ x.val.2 = w.1

/-- Definitional unfolding of `sliceVertices`. -/
lemma sliceVertices_def (d s N : ℕ) (w : intLInfBall (0 : Fin s → ℤ) N) :
    sliceVertices d s N w = Finset.univ.filter fun x : BoxSite d s N ↦ x.val.2 = w.1 := rfl

/-- Membership characterization for `sliceVertices`. -/
@[simp, grind =] lemma mem_sliceVertices {d s N : ℕ} {w : intLInfBall (0 : Fin s → ℤ) N}
    {x : BoxSite d s N} : x ∈ sliceVertices d s N w ↔ x.val.2 = w.1 := by simp [sliceVertices_def]

/-- Embedding a $d$-dimensional site $u \in \bar{\Lambda}_N$ into the slice $\Lambda_N^w$. -/
def sliceSite (d : ℕ) {s N : ℕ} (w : intLInfBall (0 : Fin s → ℤ) N)
    (u : intLInfBall (0 : Fin d → ℤ) N) : BoxSite d s N :=
  ⟨(u.1, w.1), mem_box.mpr ⟨u.2, w.2⟩⟩

/-- Coordinate value of `sliceSite d w u`. -/
@[simp, grind =] lemma sliceSite_val (d : ℕ) {s N : ℕ} (w : intLInfBall (0 : Fin s → ℤ) N)
    (u : intLInfBall (0 : Fin d → ℤ) N) : (sliceSite d w u).val = (u.1, w.1) := rfl

/-- Every `sliceSite d w u` lies in `sliceVertices d s N w`. -/
lemma sliceSite_mem_sliceVertices (d : ℕ) {s N : ℕ} (w : intLInfBall (0 : Fin s → ℤ) N)
    (u : intLInfBall (0 : Fin d → ℤ) N) : sliceSite d w u ∈ sliceVertices d s N w := by
  simp [sliceSite]

/-- The slice edge set $E_N^w$ consisting of edges in $E_N$ with both endpoints in $\Lambda_N^w$. -/
noncomputable def sliceEdges (d s N : ℕ) (w : intLInfBall (0 : Fin s → ℤ) N) :
    Finset (Edge d s N) :=
  Finset.univ.filter fun e : Edge d s N ↦ ∀ x ∈ e.ends, x ∈ sliceVertices d s N w

/-- Definitional unfolding of `sliceEdges`. -/
lemma sliceEdges_def (d s N : ℕ) (w : intLInfBall (0 : Fin s → ℤ) N) :
    sliceEdges d s N w =
      Finset.univ.filter fun e : Edge d s N ↦ ∀ x ∈ e.ends, x ∈ sliceVertices d s N w := rfl

/-- Membership characterization for `sliceEdges`. -/
@[simp, grind =] lemma mem_sliceEdges {d s N : ℕ} {w : intLInfBall (0 : Fin s → ℤ) N}
    {e : Edge d s N} :
    e ∈ sliceEdges d s N w ↔ ∀ x ∈ e.ends, x ∈ sliceVertices d s N w := by simp [sliceEdges_def]

/-- Every edge in `sliceEdges d s N w` is planar. -/
lemma isPlanar_of_mem_sliceEdges {d s N : ℕ} {w : intLInfBall (0 : Fin s → ℤ) N}
    {e : Edge d s N} (he : e ∈ sliceEdges d s N w) : IsPlanar e := by
  rw [mem_sliceEdges] at he
  obtain ⟨e, _⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [isPlanar_def, Sym2.lift_mk]
    have hx := mem_sliceVertices.mp (he x (Sym2.mem_mk_left x y))
    have hy := mem_sliceVertices.mp (he y (Sym2.mem_mk_right x y))
    exact hx.trans hy.symm

/-- Induced edge set $E_U = \{e \in E_N : e \subseteq U\}$ for a vertex subset
$U \subseteq \Lambda_N$. -/
noncomputable def inducedEdges {d s N : ℕ} (U : Finset (BoxSite d s N)) : Finset (Edge d s N) :=
  Finset.univ.filter fun e : Edge d s N ↦ ∀ x ∈ e.ends, x ∈ U

/-- Definitional unfolding of `inducedEdges`. -/
lemma inducedEdges_def {d s N : ℕ} (U : Finset (BoxSite d s N)) :
    inducedEdges U = Finset.univ.filter fun e : Edge d s N ↦ ∀ x ∈ e.ends, x ∈ U := rfl

end BoxesAndEdges

/-! ### Edge-restricted Ising Hamiltonians, partition functions, and two-point correlations -/

section IsingObservables

/-- Coupling matrix on `BoxSite d s N` induced by edge subset $U \subseteq E_N$ with couplings
$(J_d, J_s)$. -/
noncomputable def subCouplingMatrix {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    Matrix (BoxSite d s N) (BoxSite d s N) ℝ :=
  edgeCouplingMatrix Edge.ends (restrictCoupling (anisoCoupling J_d J_s) U)

/-- Definitional unfolding of `subCouplingMatrix`. -/
lemma subCouplingMatrix_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    subCouplingMatrix U J_d J_s =
      edgeCouplingMatrix Edge.ends (restrictCoupling (anisoCoupling J_d J_s) U) := rfl

/-- When $0 \le J_d$ and $0 \le J_s$, `subCouplingMatrix U J_d J_s` is ferromagnetic. -/
lemma isFerromagnetic_subCouplingMatrix {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) : IsFerromagnetic (subCouplingMatrix U J_d J_s) :=
  isFerromagnetic_edgeCouplingMatrix Edge.ends
    (restrictCoupling_nonneg (anisoCoupling_nonneg hJd hJs) U)

/-- Edge-restricted Ising Hamiltonian $H_U(\sigma) = -\sum_{e \in U} J_e \sigma_x \sigma_y$ on
$\Lambda_N$ at zero external field. -/
noncomputable def subHamiltonian {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (σ : BoxSite d s N → Bool) : ℝ :=
  isingHamiltonian (subCouplingMatrix U J_d J_s) 0 σ

/-- Definitional unfolding of `subHamiltonian`. -/
lemma subHamiltonian_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (σ : BoxSite d s N → Bool) :
    subHamiltonian U J_d J_s σ = isingHamiltonian (subCouplingMatrix U J_d J_s) 0 σ := rfl

/-- Exact edge-sum formula $H_U(\sigma) = -\sum_{e \in U} J_e \sigma_e$ matching Section 2 of the
paper. -/
lemma subHamiltonian_eq_neg_sum {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (σ : BoxSite d s N → Bool) :
    subHamiltonian U J_d J_s σ = -∑ e ∈ U, anisoCoupling J_d J_s e * edgeSpinProd σ e.ends := by
  rw [subHamiltonian_def, subCouplingMatrix_def, isingHamiltonian_edgeCouplingMatrix]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, neg_inj,
    restrictCoupling_def]
  rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ U) fun e _ he ↦ by simp [he]]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp [he, not_isDiag_edgeEnds e]

/-- Normalized partition function $Z_U(J_d, J_s) = 2^{-|\Lambda_N|} \sum_{\sigma} e^{-H_U(\sigma)}$
under the product uniform spin measure $\int d\mu_{\Lambda_N}(\sigma)$. -/
noncomputable def subPartition {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ Fintype.card (BoxSite d s N) * isingPartition 1 (subCouplingMatrix U J_d J_s) 0

/-- Definitional unfolding of `subPartition`. -/
lemma subPartition_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    subPartition U J_d J_s =
      (2 : ℝ)⁻¹ ^ Fintype.card (BoxSite d s N) *
        isingPartition 1 (subCouplingMatrix U J_d J_s) 0 := rfl

/-- `subPartition U J_d J_s` is strictly positive for all real couplings. -/
lemma subPartition_pos {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ) :
    0 < subPartition U J_d J_s :=
  mul_pos (by positivity) (isingPartition_pos 1 (subCouplingMatrix U J_d J_s) 0)

/-- Two-point spin correlation function $\langle \sigma_x \sigma_y \rangle_U$ on edge set
$U \subseteq E_N$ at $\beta = 1, h = 0$. -/
noncomputable def subTwoPointCorr {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (x y : BoxSite d s N) : ℝ :=
  isingExpect 1 (subCouplingMatrix U J_d J_s) 0 (fun σ ↦ isingSpin (σ x) * isingSpin (σ y))

/-- Definitional unfolding of `subTwoPointCorr`. -/
lemma subTwoPointCorr_def {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (x y : BoxSite d s N) :
    subTwoPointCorr U J_d J_s x y =
      isingExpect 1 (subCouplingMatrix U J_d J_s) 0
        (fun σ ↦ isingSpin (σ x) * isingSpin (σ y)) := rfl

/-- Full-box two-point correlation function $\langle \sigma_x \sigma_y \rangle_{\Lambda_N}$
(`U = Finset.univ`). -/
noncomputable def twoPointCorr {d s N : ℕ} (J_d J_s : ℝ) (x y : BoxSite d s N) : ℝ :=
  subTwoPointCorr Finset.univ J_d J_s x y

/-- Definitional unfolding of `twoPointCorr`. -/
lemma twoPointCorr_def {d s N : ℕ} (J_d J_s : ℝ) (x y : BoxSite d s N) :
    twoPointCorr J_d J_s x y = subTwoPointCorr Finset.univ J_d J_s x y := rfl

/-- Hyperplane-slice two-point correlation function
$\langle \sigma_x \sigma_y \rangle_{\Lambda_N^t}$ (`U = sliceEdges d s N t`). -/
noncomputable def sliceTwoPointCorr {d s N : ℕ} (t : intLInfBall (0 : Fin s → ℤ) N) (J_d : ℝ)
    (x y : BoxSite d s N) : ℝ :=
  subTwoPointCorr (sliceEdges d s N t) J_d 0 x y

/-- Definitional unfolding of `sliceTwoPointCorr`. -/
lemma sliceTwoPointCorr_def {d s N : ℕ} (t : intLInfBall (0 : Fin s → ℤ) N) (J_d : ℝ)
    (x y : BoxSite d s N) :
    sliceTwoPointCorr t J_d x y = subTwoPointCorr (sliceEdges d s N t) J_d 0 x y := rfl

/-- Writing `subTwoPointCorr` via multi-spin observable `isingSpinProd (symmDiff {x} {y})`. -/
lemma subTwoPointCorr_eq_isingSpinProd_symmDiff {d s N : ℕ} (U : Finset (Edge d s N))
    (J_d J_s : ℝ) (x y : BoxSite d s N) :
    subTwoPointCorr U J_d J_s x y =
      isingExpect 1 (subCouplingMatrix U J_d J_s) 0 (isingSpinProd (symmDiff {x} {y})) := by
  rw [subTwoPointCorr_def, isingExpect_def, isingExpect_def]
  congr 1; ext σ
  rw [← isingSpinProd_singleton x σ, ← isingSpinProd_singleton y σ, isingSpinProd_mul]

/-- Self-correlation $\langle \sigma_x \sigma_x \rangle_U = 1$. -/
@[simp, grind =] lemma subTwoPointCorr_self {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (x : BoxSite d s N) : subTwoPointCorr U J_d J_s x x = 1 := by
  rw [subTwoPointCorr_eq_isingSpinProd_symmDiff, symmDiff_self, Finset.bot_eq_empty,
    isingExpect_def]
  simp

/-- Symmetry $\langle \sigma_x \sigma_y \rangle_U = \langle \sigma_y \sigma_x \rangle_U$. -/
lemma subTwoPointCorr_comm {d s N : ℕ} (U : Finset (Edge d s N)) (J_d J_s : ℝ)
    (x y : BoxSite d s N) : subTwoPointCorr U J_d J_s x y = subTwoPointCorr U J_d J_s y x := by
  rw [subTwoPointCorr_def, subTwoPointCorr_def, isingExpect_def, isingExpect_def]
  congr 1; ext σ; exact mul_comm _ _

/-- **First Griffiths inequality** for `subTwoPointCorr`:
$\langle \sigma_x \sigma_y \rangle_U \ge 0$ whenever $0 \le J_d$ and $0 \le J_s$. -/
lemma subTwoPointCorr_nonneg {d s N : ℕ} (U : Finset (Edge d s N)) {J_d J_s : ℝ}
    (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (x y : BoxSite d s N) :
    0 ≤ subTwoPointCorr U J_d J_s x y := by
  rw [subTwoPointCorr_eq_isingSpinProd_symmDiff]
  exact isingExpect_isingSpinProd_nonneg zero_le_one
    (isFerromagnetic_subCouplingMatrix U hJd hJs) (fun _ ↦ le_rfl) _

/-- **GKS monotonicity in edge sets**: if $U_1 \subseteq U_2 \subseteq E_N$ and $0 \le J_d, J_s$,
then $\langle \sigma_x \sigma_y \rangle_{U_1} \le \langle \sigma_x \sigma_y \rangle_{U_2}$. -/
lemma subTwoPointCorr_mono {d s N : ℕ} {U₁ U₂ : Finset (Edge d s N)} (hU : U₁ ⊆ U₂)
    {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) (x y : BoxSite d s N) :
    subTwoPointCorr U₁ J_d J_s x y ≤ subTwoPointCorr U₂ J_d J_s x y := by
  rw [subTwoPointCorr_eq_isingSpinProd_symmDiff, subTwoPointCorr_eq_isingSpinProd_symmDiff,
    subCouplingMatrix_def, subCouplingMatrix_def]
  exact isingExpect_isingSpinProd_edgeCouplingMatrix_mono Edge.ends zero_le_one
    (restrictCoupling_nonneg (anisoCoupling_nonneg hJd hJs) U₁)
    (restrictCoupling_mono (anisoCoupling_nonneg hJd hJs) hU)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) _

end IsingObservables

/-! ### Finite-volume and thermodynamic-limit susceptibilities -/

section Susceptibilities

/-- Finite-volume $(d+s)$-dimensional susceptibility
$\chi_{\Lambda_N}(J_d, J_s) = \sup_{x \in \Lambda_N} \sum_{y \in \Lambda_N}
\langle \sigma_x \sigma_y \rangle_{\Lambda_N}$. -/
noncomputable def finiteSusceptibility (d s N : ℕ) (J_d J_s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : BoxSite d s N ↦
    ∑ y : BoxSite d s N, twoPointCorr J_d J_s x y

/-- Definitional unfolding of `finiteSusceptibility`. -/
lemma finiteSusceptibility_def (d s N : ℕ) (J_d J_s : ℝ) :
    finiteSusceptibility d s N J_d J_s =
      Finset.univ.sup' Finset.univ_nonempty fun x : BoxSite d s N ↦
        ∑ y : BoxSite d s N, twoPointCorr J_d J_s x y := rfl

/-- Lower bound $1 \le \chi_{\Lambda_N}(J_d, J_s)$ for ferromagnetic couplings. -/
lemma one_le_finiteSusceptibility (d s N : ℕ) {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    1 ≤ finiteSusceptibility d s N J_d J_s := by
  let x : BoxSite d s N := ⟨(0, 0), zero_mem_box d s N⟩
  have hterm : (1 : ℝ) ≤ ∑ y : BoxSite d s N, twoPointCorr J_d J_s x y := by
    calc (1 : ℝ) = twoPointCorr J_d J_s x x := (subTwoPointCorr_self _ _ _ x).symm
      _ ≤ ∑ y : BoxSite d s N, twoPointCorr J_d J_s x y :=
          Finset.single_le_sum (fun y _ ↦ subTwoPointCorr_nonneg _ hJd hJs x y) (Finset.mem_univ x)
  rw [finiteSusceptibility_def]
  exact hterm.trans (Finset.le_sup' (f := fun z : BoxSite d s N ↦
    ∑ y : BoxSite d s N, twoPointCorr J_d J_s z y) (Finset.mem_univ x))

/-- Nonemptiness of `sliceVertices d s N t`. -/
lemma sliceVertices_nonempty (d s N : ℕ) (t : intLInfBall (0 : Fin s → ℤ) N) :
    (sliceVertices d s N t).Nonempty :=
  ⟨sliceSite d t ⟨0, self_mem_intLInfBall 0 N⟩, sliceSite_mem_sliceVertices d t _⟩

/-- Finite-volume slice susceptibility
$\chi_{\Lambda_N^t}(J_d) = \sup_{x \in \Lambda_N^t} \sum_{y \in \Lambda_N^t}
\langle \sigma_x \sigma_y \rangle_{\Lambda_N^t}$ for $t \in \hat{\Lambda}_N$. -/
noncomputable def sliceFiniteSusceptibility (d s N : ℕ) (t : intLInfBall (0 : Fin s → ℤ) N)
    (J_d : ℝ) : ℝ :=
  (sliceVertices d s N t).sup' (sliceVertices_nonempty d s N t) fun x ↦
    ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d x y

/-- Definitional unfolding of `sliceFiniteSusceptibility`. -/
lemma sliceFiniteSusceptibility_def (d s N : ℕ) (t : intLInfBall (0 : Fin s → ℤ) N) (J_d : ℝ) :
    sliceFiniteSusceptibility d s N t J_d =
      (sliceVertices d s N t).sup' (sliceVertices_nonempty d s N t) fun x ↦
        ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d x y := rfl

/-- Lower bound $1 \le \chi_{\Lambda_N^t}(J_d)$ for $0 \le J_d$. -/
lemma one_le_sliceFiniteSusceptibility (d s N : ℕ) (t : intLInfBall (0 : Fin s → ℤ) N)
    {J_d : ℝ} (hJd : 0 ≤ J_d) : 1 ≤ sliceFiniteSusceptibility d s N t J_d := by
  let x : BoxSite d s N := sliceSite d t ⟨0, self_mem_intLInfBall 0 N⟩
  have hx : x ∈ sliceVertices d s N t := sliceSite_mem_sliceVertices d t _
  have hterm : (1 : ℝ) ≤ ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d x y := by
    calc (1 : ℝ) = sliceTwoPointCorr t J_d x x := (subTwoPointCorr_self _ _ _ x).symm
      _ ≤ ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d x y :=
          Finset.single_le_sum (fun y _ ↦ subTwoPointCorr_nonneg _ hJd le_rfl x y) hx
  rw [sliceFiniteSusceptibility_def]
  exact hterm.trans (Finset.le_sup' (f := fun z ↦
    ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d z y) hx)

/-- Vertical slice-swap involution exchanging slice $\Lambda_N^{t_1}$ and slice
$\Lambda_N^{t_2}$ when $t_1 \ne t_2$. -/
private def swapSliceFun {d s N : ℕ} (t₁ t₂ : intLInfBall (0 : Fin s → ℤ) N)
    (x : BoxSite d s N) : BoxSite d s N :=
  if x.val.2 = t₁.1 then sliceSite d t₂ ⟨x.val.1, (mem_box.mp x.mem).1⟩
  else if x.val.2 = t₂.1 then sliceSite d t₁ ⟨x.val.1, (mem_box.mp x.mem).1⟩
  else x

private lemma swapSliceFun_invol {d s N : ℕ} {t₁ t₂ : intLInfBall (0 : Fin s → ℤ) N}
    (hne : t₁ ≠ t₂) (x : BoxSite d s N) :
    swapSliceFun t₁ t₂ (swapSliceFun t₁ t₂ x) = x := by
  have hne' : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
  dsimp only [swapSliceFun, sliceSite]
  by_cases h1 : x.val.2 = t₁.1
  · simp only [h1, ↓reduceIte, hne'.symm]
    exact BoxSite.ext (Prod.ext rfl h1.symm)
  · by_cases h2 : x.val.2 = t₂.1
    · split_ifs with h3
      · exact BoxSite.ext (Prod.ext rfl h2.symm)
      · exact (h3 rfl).elim
    · split_ifs; rfl

private def swapSlicePerm {d s N : ℕ} {t₁ t₂ : intLInfBall (0 : Fin s → ℤ) N}
    (hne : t₁ ≠ t₂) : BoxSite d s N ≃ BoxSite d s N where
  toFun := swapSliceFun t₁ t₂
  invFun := swapSliceFun t₁ t₂
  left_inv := swapSliceFun_invol hne
  right_inv := swapSliceFun_invol hne

private lemma swapSliceFun_anisoAdj {d s N : ℕ} (t₁ t₂ : intLInfBall (0 : Fin s → ℤ) N)
    {x y : BoxSite d s N} (hx : x.val.2 = t₁.1) (hy : y.val.2 = t₁.1) :
    anisoAdj (swapSliceFun t₁ t₂ x).val (swapSliceFun t₁ t₂ y).val ↔ anisoAdj x.val y.val := by
  simp [swapSliceFun, hx, hy, sliceSite, anisoAdj_def, anisoDist_def]

private lemma subHamiltonian_sliceEdges_swapSliceFun {d s N : ℕ}
    {t₁ t₂ : intLInfBall (0 : Fin s → ℤ) N} (hne : t₁ ≠ t₂) (J_d : ℝ)
    (σ : BoxSite d s N → Bool) :
    subHamiltonian (sliceEdges d s N t₁) J_d 0 (σ ∘ swapSliceFun t₁ t₂) =
      subHamiltonian (sliceEdges d s N t₂) J_d 0 σ := by
  have hne' : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
  have hφφ : ∀ z : BoxSite d s N, swapSliceFun t₁ t₂ (swapSliceFun t₁ t₂ z) = z :=
    swapSliceFun_invol hne
  have hmap1 : ∀ e ∈ sliceEdges d s N t₁,
      sym2AnisoAdj (e.ends.map (swapSliceFun t₁ t₂)) := by
    intro e he
    rw [mem_sliceEdges] at he
    obtain ⟨e, hadj⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hx := mem_sliceVertices.mp (he x (Sym2.mem_mk_left x y))
      have hy := mem_sliceVertices.mp (he y (Sym2.mem_mk_right x y))
      exact (swapSliceFun_anisoAdj t₁ t₂ hx hy).mpr hadj
  have hmap2 : ∀ e ∈ sliceEdges d s N t₂,
      sym2AnisoAdj (e.ends.map (swapSliceFun t₁ t₂)) := by
    intro e he
    rw [mem_sliceEdges] at he
    obtain ⟨e, hadj⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hx := mem_sliceVertices.mp (he x (Sym2.mem_mk_left x y))
      have hy := mem_sliceVertices.mp (he y (Sym2.mem_mk_right x y))
      change anisoAdj (swapSliceFun t₁ t₂ x).val (swapSliceFun t₁ t₂ y).val
      have h1 : swapSliceFun t₁ t₂ x = swapSliceFun t₂ t₁ x := by
        simp [swapSliceFun, hx, hne'.symm]
      have h2 : swapSliceFun t₁ t₂ y = swapSliceFun t₂ t₁ y := by
        simp [swapSliceFun, hy, hne'.symm]
      rw [h1, h2]
      exact (swapSliceFun_anisoAdj t₂ t₁ hx hy).mpr hadj
  rw [subHamiltonian_eq_neg_sum, subHamiltonian_eq_neg_sum]
  congr 1
  refine Finset.sum_nbij'
    (fun e : Edge d s N ↦
      if he : e ∈ sliceEdges d s N t₁ then ⟨e.ends.map (swapSliceFun t₁ t₂), hmap1 e he⟩ else e)
    (fun e : Edge d s N ↦
      if he : e ∈ sliceEdges d s N t₂ then ⟨e.ends.map (swapSliceFun t₁ t₂), hmap2 e he⟩ else e)
    (fun e he ↦ by
      have he' : e ∈ sliceEdges d s N t₁ := he
      simp only [he', ↓reduceDIte, mem_sliceEdges]
      obtain ⟨e, _⟩ := e
      induction e using Sym2.ind with
      | _ x y =>
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · have hx := mem_sliceVertices.mp ((mem_sliceEdges.mp he') x (Sym2.mem_mk_left x y))
          simp [swapSliceFun, hx, sliceSite]
        · have hy := mem_sliceVertices.mp ((mem_sliceEdges.mp he') y (Sym2.mem_mk_right x y))
          simp [swapSliceFun, hy, sliceSite])
    (fun e he ↦ by
      have he' : e ∈ sliceEdges d s N t₂ := he
      simp only [he', ↓reduceDIte, mem_sliceEdges]
      obtain ⟨e, _⟩ := e
      induction e using Sym2.ind with
      | _ x y =>
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · have hx := mem_sliceVertices.mp ((mem_sliceEdges.mp he') x (Sym2.mem_mk_left x y))
          simp [swapSliceFun, hx, hne'.symm, sliceSite]
        · have hy := mem_sliceVertices.mp ((mem_sliceEdges.mp he') y (Sym2.mem_mk_right x y))
          simp [swapSliceFun, hy, hne'.symm, sliceSite])
    (fun e he ↦ by
      have he' : e ∈ sliceEdges d s N t₁ := he
      have he₀ :
          (⟨e.ends.map (swapSliceFun t₁ t₂), hmap1 e he'⟩ : Edge d s N) ∈ sliceEdges d s N t₂ := by
        rw [mem_sliceEdges]
        obtain ⟨e, _⟩ := e
        induction e using Sym2.ind with
        | _ x y =>
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · have hx := mem_sliceVertices.mp ((mem_sliceEdges.mp he') x (Sym2.mem_mk_left x y))
            simp [swapSliceFun, hx, sliceSite]
          · have hy := mem_sliceVertices.mp ((mem_sliceEdges.mp he') y (Sym2.mem_mk_right x y))
            simp [swapSliceFun, hy, sliceSite]
      simp only [he', ↓reduceDIte, he₀]
      ext1; simp [Sym2.map_map, hφφ])
    (fun e he ↦ by
      have he' : e ∈ sliceEdges d s N t₂ := he
      have he₁ :
          (⟨e.ends.map (swapSliceFun t₁ t₂), hmap2 e he'⟩ : Edge d s N) ∈ sliceEdges d s N t₁ := by
        rw [mem_sliceEdges]
        obtain ⟨e, _⟩ := e
        induction e using Sym2.ind with
        | _ x y =>
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · have hx := mem_sliceVertices.mp ((mem_sliceEdges.mp he') x (Sym2.mem_mk_left x y))
            simp [swapSliceFun, hx, hne'.symm, sliceSite]
          · have hy := mem_sliceVertices.mp ((mem_sliceEdges.mp he') y (Sym2.mem_mk_right x y))
            simp [swapSliceFun, hy, hne'.symm, sliceSite]
      simp only [he', ↓reduceDIte, he₁]
      ext1; simp [Sym2.map_map, hφφ])
    (fun e he ↦ by
      have he' : e ∈ sliceEdges d s N t₁ := he
      simp only [he', ↓reduceDIte]
      have hp1 := isPlanar_of_mem_sliceEdges he'
      have hp2 : IsPlanar (⟨e.ends.map (swapSliceFun t₁ t₂), hmap1 e he'⟩ : Edge d s N) := by
        obtain ⟨e, _⟩ := e
        induction e using Sym2.ind with
        | _ x y =>
          have hx := mem_sliceVertices.mp ((mem_sliceEdges.mp he') x (Sym2.mem_mk_left x y))
          have hy := mem_sliceVertices.mp ((mem_sliceEdges.mp he') y (Sym2.mem_mk_right x y))
          simp [isPlanar_def, swapSliceFun, hx, hy, sliceSite]
      rw [anisoCoupling_of_isPlanar _ _ hp1, anisoCoupling_of_isPlanar _ _ hp2]
      congr 1
      obtain ⟨e, _⟩ := e
      induction e using Sym2.ind with
      | _ x y => rfl)

private lemma isingExpect_eq_of_ham_comp {V : Type*} [Fintype V] (φ : V ≃ V)
    (J₁ J₂ : Matrix V V ℝ) (f₁ f₂ : (V → Bool) → ℝ)
    (hham : ∀ σ : V → Bool, isingHamiltonian J₁ 0 (σ ∘ φ) = isingHamiltonian J₂ 0 σ)
    (hf : ∀ σ : V → Bool, f₁ (σ ∘ φ) = f₂ σ) :
    isingExpect 1 J₁ 0 f₁ = isingExpect 1 J₂ 0 f₂ := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  let ePerm : (V → Bool) ≃ (V → Bool) :=
    ⟨fun σ z ↦ σ (φ z), fun σ z ↦ σ (φ.symm z),
     fun σ ↦ funext fun z ↦ by simp,
     fun σ ↦ funext fun z ↦ by simp⟩
  have hbw : ∀ σ : V → Bool,
      isingBoltzmannWeight 1 J₁ 0 (ePerm σ) = isingBoltzmannWeight 1 J₂ 0 σ := fun σ ↦ by
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def]
    exact congrArg (fun r ↦ Real.exp (-1 * r)) (hham σ)
  simp only [isingExpect_eq_sum]
  congr 1
  · rw [← ePerm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hbw σ]
    exact congrArg (isingBoltzmannWeight 1 J₂ 0 σ * ·) (hf σ)
  · rw [isingPartition_def, isingPartition_def, ← ePerm.sum_comp]
    exact Finset.sum_congr rfl fun σ _ ↦ hbw σ

/-- **Hyperplane translation invariance**: for every $t \in \hat{\Lambda}_N$ and every $J_d \in
\mathbb{R}$, $\chi_{\Lambda_N^t}(J_d) = \chi_{\Lambda_N^0}(J_d)$. -/
theorem sliceFiniteSusceptibility_eq_zero (d s N : ℕ) (t : intLInfBall (0 : Fin s → ℤ) N)
    (J_d : ℝ) :
    sliceFiniteSusceptibility d s N t J_d =
      sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d := by
  let t₀ : intLInfBall (0 : Fin s → ℤ) N := ⟨0, self_mem_intLInfBall 0 N⟩
  by_cases hteq : t = t₀
  · rw [hteq]
  · let φ : BoxSite d s N ≃ BoxSite d s N := swapSlicePerm hteq
    have hφφ : ∀ z : BoxSite d s N, φ (φ z) = z := swapSliceFun_invol hteq
    have hcorr : ∀ x y : BoxSite d s N,
        sliceTwoPointCorr t J_d x y = sliceTwoPointCorr t₀ J_d (φ x) (φ y) := fun x y ↦
      isingExpect_eq_of_ham_comp φ _ _ _ _
        (subHamiltonian_sliceEdges_swapSliceFun hteq J_d) (fun _ ↦ rfl)
    rw [sliceFiniteSusceptibility_def, sliceFiniteSusceptibility_def]
    have himg : (sliceVertices d s N t).image φ = sliceVertices d s N t₀ := by
      have hne' : t₀.1 ≠ t.1 := fun h ↦ hteq (Subtype.ext h.symm)
      ext z; simp only [Finset.mem_image, mem_sliceVertices]
      refine ⟨?_, fun hz ↦ ⟨φ z, ?_, hφφ z⟩⟩
      · rintro ⟨x, hx, rfl⟩; simp [φ, swapSlicePerm, swapSliceFun, hx, sliceSite]
      · simp [φ, swapSlicePerm, swapSliceFun, hz, hne', sliceSite]
    have hsup : ((sliceVertices d s N t).image φ).sup'
        ((sliceVertices d s N t).image_nonempty.mpr (sliceVertices_nonempty d s N t))
        (fun x ↦ ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d x y) =
        (sliceVertices d s N t).sup' (sliceVertices_nonempty d s N t)
          (fun x ↦ ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d (φ x) y) :=
      Finset.sup'_image _ _
    calc (sliceVertices d s N t).sup' _
            (fun x ↦ ∑ y ∈ sliceVertices d s N t, sliceTwoPointCorr t J_d x y)
        = (sliceVertices d s N t).sup' _
            (fun x ↦ ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d (φ x) y) := by
          refine Finset.sup'_congr _ rfl fun x _ ↦ ?_
          rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ φ.injective hab)]
          exact Finset.sum_congr rfl fun y _ ↦ hcorr x y
      _ = (sliceVertices d s N t₀).sup' _
            (fun x ↦ ∑ y ∈ sliceVertices d s N t₀, sliceTwoPointCorr t₀ J_d x y) := by
          rw [← hsup]; exact Finset.sup'_congr _ himg fun _ _ ↦ rfl

/-- Infinite-volume $(d+s)$-dimensional susceptibility
$\chi_{d+s}(J_d, J_s) = \sup_{N \in \mathbb{N}} \chi_{\Lambda_N}(J_d, J_s) \in [0, +\infty]$. -/
noncomputable def anisoSusceptibility (d s : ℕ) (J_d J_s : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (finiteSusceptibility d s N J_d J_s)

/-- Definitional unfolding of `anisoSusceptibility`. -/
lemma anisoSusceptibility_def (d s : ℕ) (J_d J_s : ℝ) :
    anisoSusceptibility d s J_d J_s =
      ⨆ N : ℕ, ENNReal.ofReal (finiteSusceptibility d s N J_d J_s) := rfl

/-- Infinite-volume $d$-dimensional slice susceptibility
$\chi_d(J_d) = \sup_{N \in \mathbb{N}} \chi_{\Lambda_N^0}(J_d) \in [0, +\infty]$. -/
noncomputable def planarSusceptibility (d s : ℕ) (J_d : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d)

/-- Definitional unfolding of `planarSusceptibility`. -/
lemma planarSusceptibility_def (d s : ℕ) (J_d : ℝ) :
    planarSusceptibility d s J_d =
      ⨆ N : ℕ, ENNReal.ofReal
        (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d) := rfl

/-- Lower bound $1 \le \chi_d(J_d)$ in `ℝ≥0∞` for $0 \le J_d$. -/
lemma one_le_planarSusceptibility (d s : ℕ) {J_d : ℝ} (hJd : 0 ≤ J_d) :
    1 ≤ planarSusceptibility d s J_d := by
  rw [planarSusceptibility_def]
  refine le_iSup_of_le 0 ?_
  simpa using ENNReal.ofReal_le_ofReal (one_le_sliceFiniteSusceptibility d s 0 _ hJd)

/-- Real-valued finite-volume slice susceptibility is bounded above by
`(planarSusceptibility d s J_d).toReal` whenever `planarSusceptibility d s J_d < ⊤`. -/
lemma sliceFiniteSusceptibility_le_toReal_planarSusceptibility (d s N : ℕ)
    (t : intLInfBall (0 : Fin s → ℤ) N) {J_d : ℝ}
    (hfin : planarSusceptibility d s J_d < ⊤) :
    sliceFiniteSusceptibility d s N t J_d ≤ (planarSusceptibility d s J_d).toReal := by
  rw [sliceFiniteSusceptibility_eq_zero]
  have hle : ENNReal.ofReal
      (sliceFiniteSusceptibility d s N ⟨0, self_mem_intLInfBall 0 N⟩ J_d) ≤
      planarSusceptibility d s J_d :=
    le_iSup (fun M ↦ ENNReal.ofReal
      (sliceFiniteSusceptibility d s M ⟨0, self_mem_intLInfBall 0 M⟩ J_d)) N
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle

/-- Whenever $\chi_d(J_d) < +\infty$ and $0 \le J_d$, $1 \le (\chi_d(J_d)).\mathrm{toReal}$. -/
lemma one_le_toReal_planarSusceptibility (d s : ℕ) {J_d : ℝ} (hJd : 0 ≤ J_d)
    (hfin : planarSusceptibility d s J_d < ⊤) :
    1 ≤ (planarSusceptibility d s J_d).toReal := by
  let t₀ : intLInfBall (0 : Fin s → ℤ) 0 := ⟨0, self_mem_intLInfBall 0 0⟩
  exact (one_le_sliceFiniteSusceptibility d s 0 t₀ hJd).trans
    (sliceFiniteSusceptibility_le_toReal_planarSusceptibility d s 0 t₀ hfin)

/-- For $N \le M$, $\chi_{\Lambda_N}(J_d, J_s) \le \chi_{\Lambda_M}(J_d, J_s)$ when $0 \le J_d,
J_s$, so $\chi_{d+s}(J_d, J_s)$ is the true thermodynamic limit $\lim_{N \to \infty}
\chi_{\Lambda_N}(J_d, J_s)$ in `ℝ≥0∞`. -/
theorem monotone_finiteSusceptibility (d s : ℕ) {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    Monotone fun N : ℕ ↦ finiteSusceptibility d s N J_d J_s := by
  intro N M hNM
  let embV : BoxSite d s N → BoxSite d s M := fun x ↦ ⟨x.val, box_mono hNM x.mem⟩
  have hembV_inj : Function.Injective embV := fun a b h ↦ BoxSite.ext (BoxSite.mk.inj h)
  let embE : Edge d s N → Edge d s M := fun e ↦ ⟨e.ends.map embV, by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact he⟩
  have hembE_inj : Function.Injective embE := fun a b h ↦ Edge.ext (by
    have h1 := congrArg Edge.ends h
    exact Sym2.map.injective hembV_inj h1)
  let UN : Finset (Edge d s M) := Finset.univ.image embE
  have hcorr_eq : ∀ x y : BoxSite d s N,
      twoPointCorr J_d J_s x y = subTwoPointCorr UN J_d J_s (embV x) (embV y) := by
    intro x y
    let inSub (z : BoxSite d s M) : Prop := z.val ∈ box d s N
    let splitEquiv : (BoxSite d s M → Bool) ≃
        (BoxSite d s N → Bool) × ({z : BoxSite d s M // ¬ inSub z} → Bool) :=
      ⟨fun σ ↦ (fun u ↦ σ (embV u), fun v ↦ σ v.1),
       fun p z ↦ if hz : inSub z then p.1 ⟨z.val, hz⟩ else p.2 ⟨z, hz⟩,
       fun σ ↦ funext fun z ↦ by dsimp only; by_cases hz : inSub z <;> simp [hz, embV],
       fun ⟨p₁, p₂⟩ ↦ Prod.ext
         (funext fun u ↦ by
           dsimp only; by_cases hz : inSub (embV u)
           · simp only [hz, ↓reduceDIte]; rfl
           · exact (hz u.mem).elim)
         (funext fun v ↦ by
           dsimp only; by_cases hz : inSub v.1
           · exact (v.2 hz).elim
           · simp [hz])⟩
    have hsplit_emb : ∀ (p : (BoxSite d s N → Bool) × ({z : BoxSite d s M // ¬ inSub z} → Bool))
        (u : BoxSite d s N), splitEquiv.symm p (embV u) = p.1 u := by
      intro p u; dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
      split_ifs with hz
      · rfl
      · exact (hz u.mem).elim
    have hham : ∀ p : (BoxSite d s N → Bool) × ({z : BoxSite d s M // ¬ inSub z} → Bool),
        subHamiltonian UN J_d J_s (splitEquiv.symm p) =
          subHamiltonian Finset.univ J_d J_s p.1 := by
      intro p
      rw [subHamiltonian_eq_neg_sum, subHamiltonian_eq_neg_sum]
      congr 1
      rw [Finset.sum_image (fun a _ b _ hab ↦ hembE_inj hab)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hc : anisoCoupling J_d J_s (embE e) = anisoCoupling J_d J_s e := by
        obtain ⟨e, _⟩ := e
        induction e using Sym2.ind with
        | _ a b => rfl
      rw [hc]; congr 1
      obtain ⟨e, _⟩ := e
      induction e using Sym2.ind with
      | _ a b =>
        change edgeSpinProd (splitEquiv.symm p) (Sym2.map embV s(a, b)) = edgeSpinProd p.1 s(a, b)
        rw [Sym2.map_mk, edgeSpinProd_mk, edgeSpinProd_mk, hsplit_emb, hsplit_emb]
    let K : ℕ := Fintype.card {z : BoxSite d s M // ¬ inSub z}
    have hcard_out_pi :
        (Finset.univ : Finset ({z : BoxSite d s M // ¬ inSub z} → Bool)).card = 2 ^ K := by
      simp [K]
    let _ : Fintype (BoxSite d s N → Bool) := Fintype.ofFinite _
    let _ : Fintype ({z : BoxSite d s M // ¬ inSub z} → Bool) := Fintype.ofFinite _
    let _ : Fintype (BoxSite d s M → Bool) := Fintype.ofFinite _
    have hcard_out :
        (Finset.univ : Finset ({z : BoxSite d s M // ¬ inSub z} → Bool)).card = 2 ^ K := by
      convert hcard_out_pi
    simp only [twoPointCorr_def, subTwoPointCorr_def, isingExpect_eq_sum]
    have hnum : (∑ σ : BoxSite d s M → Bool,
          isingBoltzmannWeight 1 (subCouplingMatrix UN J_d J_s) 0 σ *
            (isingSpin (σ (embV x)) * isingSpin (σ (embV y)))) =
        (2 : ℝ) ^ K * ∑ τ : BoxSite d s N → Bool,
          isingBoltzmannWeight 1 (subCouplingMatrix Finset.univ J_d J_s) 0 τ *
            (isingSpin (τ x) * isingSpin (τ y)) := by
      rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hterm : ∀ q : {z : BoxSite d s M // ¬ inSub z} → Bool,
          isingBoltzmannWeight 1 (subCouplingMatrix UN J_d J_s) 0 (splitEquiv.symm (τ, q)) *
            (isingSpin (splitEquiv.symm (τ, q) (embV x)) *
              isingSpin (splitEquiv.symm (τ, q) (embV y))) =
          isingBoltzmannWeight 1 (subCouplingMatrix Finset.univ J_d J_s) 0 τ *
            (isingSpin (τ x) * isingSpin (τ y)) := fun q ↦ by
        rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def,
          ← subHamiltonian_def, ← subHamiltonian_def, hham (τ, q), hsplit_emb, hsplit_emb]
      simp_rw [hterm, Finset.sum_const, hcard_out, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hden : isingPartition 1 (subCouplingMatrix UN J_d J_s) 0 =
        (2 : ℝ) ^ K *
          isingPartition 1 (subCouplingMatrix (Finset.univ : Finset (Edge d s N)) J_d J_s) 0 := by
      rw [isingPartition_def, isingPartition_def, ← splitEquiv.symm.sum_comp,
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hterm : ∀ q : {z : BoxSite d s M // ¬ inSub z} → Bool,
          isingBoltzmannWeight 1 (subCouplingMatrix UN J_d J_s) 0 (splitEquiv.symm (τ, q)) =
          isingBoltzmannWeight 1 (subCouplingMatrix Finset.univ J_d J_s) 0 τ := fun q ↦ by
        rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def,
          ← subHamiltonian_def, ← subHamiltonian_def, hham (τ, q)]
      simp_rw [hterm, Finset.sum_const, hcard_out, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]
  dsimp only
  rw [finiteSusceptibility_def, finiteSusceptibility_def, Finset.sup'_le_iff]
  intro x _
  have hsum : (∑ y : BoxSite d s N, twoPointCorr J_d J_s x y) ≤
      ∑ z : BoxSite d s M, twoPointCorr J_d J_s (embV x) z := by
    calc (∑ y : BoxSite d s N, twoPointCorr J_d J_s x y)
        = ∑ y : BoxSite d s N, subTwoPointCorr UN J_d J_s (embV x) (embV y) :=
          Finset.sum_congr rfl fun y _ ↦ hcorr_eq x y
      _ ≤ ∑ y : BoxSite d s N, twoPointCorr J_d J_s (embV x) (embV y) :=
          Finset.sum_le_sum fun y _ ↦
            subTwoPointCorr_mono (Finset.subset_univ UN) hJd hJs (embV x) (embV y)
      _ = ∑ z ∈ Finset.univ.image embV, twoPointCorr J_d J_s (embV x) z :=
          (Finset.sum_image (fun a _ b _ hab ↦ hembV_inj hab)).symm
      _ ≤ ∑ z : BoxSite d s M, twoPointCorr J_d J_s (embV x) z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ ↦ subTwoPointCorr_nonneg _ hJd hJs (embV x) z
  exact hsum.trans (Finset.le_sup' (f := fun z : BoxSite d s M ↦
    ∑ w : BoxSite d s M, twoPointCorr J_d J_s z w) (Finset.mem_univ (embV x)))

/-- Thermodynamic convergence $\lim_{N \to \infty} \chi_{\Lambda_N}(J_d, J_s) = \chi_{d+s}(J_d,
J_s)$ in `ℝ≥0∞` (`Filter.Tendsto`). -/
theorem tendsto_finiteSusceptibility (d s : ℕ) {J_d J_s : ℝ} (hJd : 0 ≤ J_d) (hJs : 0 ≤ J_s) :
    Filter.Tendsto (fun N : ℕ ↦ ENNReal.ofReal (finiteSusceptibility d s N J_d J_s))
      Filter.atTop (nhds (anisoSusceptibility d s J_d J_s)) :=
  tendsto_atTop_iSup fun _ _ hNM ↦
    ENNReal.ofReal_le_ofReal (monotone_finiteSusceptibility d s hJd hJs hNM)

end Susceptibilities

end Papers.arxiv_2404_07079
