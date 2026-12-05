module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.Delineability
public import Papers.arxiv_2411_13300.ResultantDiscriminant
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Topology.Homotopy.Covering

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Discriminant.Global

/-!
# Local and Global Projective Delineability

This module formalizes Section 5 (Local Result) and Section 6 (Global Result and Coverings,
including Definition `def:covering`, Theorem `thrm:global`, and the analyticity remark) of
Michel et al., *On Projective Delineability* (`arXiv:2411.13300v1`), entirely under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2411_13300.exists_open_connected_nhd_submanifold`,
  `Papers.arxiv_2411_13300.locallyPathConnectedSpace_of_isAnalyticSubmanifold`:
  local path-connectedness of real analytic submanifolds.
- `Papers.arxiv_2411_13300.natDegree_actPoly_mv_le`,
  `Papers.arxiv_2411_13300.coeff_actPoly_top_eq_eval_homogenize`,
  `Papers.arxiv_2411_13300.liftMuA_image_zeroSetProjDeg`,
  `Papers.arxiv_2411_13300.liftMuA_image_zeroSetProj_of_natDegree_eq`,
  `Papers.arxiv_2411_13300.lemma_key_item2_literal_counterexample`,
  `Papers.arxiv_2411_13300.lemma_key_item3`,
  `Papers.arxiv_2411_13300.lemma_key_item4`: Lemma `lemma:key` (items 1–4) and a counterexample
  to the degree-dropping literal reading of item 2.
- `Papers.arxiv_2411_13300.example_cub_hyp2`: Example `ex:cub-hyp2` demonstrating the
  $\mathrm{GL}(2, \mathbb{R})$ chart transformation on $P(x_1, x_2) = (x_1 x_2 - 1)(x_2 + x_1^3)$.
- `Papers.arxiv_2411_13300.local_projDelineable_analytic`,
  `Papers.arxiv_2411_13300.local_projDelineable`: Theorem `thrm:local` and local chart
  analyticity of the projective root functions.
- `Papers.arxiv_2411_13300.projZeroProj`,
  `Papers.arxiv_2411_13300.local_covering_sheets_of_isProjDelineable`,
  `Papers.arxiv_2411_13300.isCoveringMap_projZeroProj`: Definition `def:covering`, local
  sections, and the covering-space property of $p : Z_{\mathbb{RP}^1}(P, S) \to S$.
- `Papers.arxiv_2411_13300.global_projDelineable_analytic`,
  `Papers.arxiv_2411_13300.global_projDelineable`: Theorem `thrm:global` and global local-chart
  analyticity over simply connected analytic submanifolds, together with the non-vacuity sanity
  check `Papers.arxiv_2411_13300.global_projDelineable_example_hyperbola`.

## Source correspondence

- `proj-del.tex`, Section 5 (lines 86–204):
  `example_cub_hyp2`, Lemma `lemma:key` (`natDegree_actPoly_mv_le`,
  `coeff_actPoly_top_eq_eval_homogenize`, `liftMuA_image_zeroSetProjDeg`,
  `liftMuA_image_zeroSetProj_of_natDegree_eq`, `lemma_key_item3`, `lemma_key_item4`),
  Theorem `thrm:local` (`local_projDelineable`, `local_projDelineable_analytic`).
- `proj-del.tex`, Section 6 (lines 206–233):
  Definition `def:covering` and Remark on local sections (`projZeroProj`,
  `local_covering_sheets_of_isProjDelineable`, `isCoveringMap_projZeroProj`),
  Theorem `thrm:global` (`global_projDelineable`), and Remark on analyticity
  (`global_projDelineable_analytic`).

## Formalization Notes

- In Lemma `lemma:key` item 2 (`proj-del.tex:151`), the literal claim
  $\mu_A(Z_{\mathbb{RP}^1}(A^{*d_n} P)) = Z_{\mathbb{RP}^1}(P)$ fails when
  $\deg_{x_n}(A^{*d_n} P) < d_n$ (see `lemma_key_item2_literal_counterexample` for
  $P(x_1, x_2) = x_2$ and $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$). It holds
  unconditionally for the fixed-degree locus `zeroSetProjDeg P.natDegree`
  (`liftMuA_image_zeroSetProjDeg`) and literally whenever
  $\deg_{x_n}(A^{*d_n} P) = d_n$ (`liftMuA_image_zeroSetProj_of_natDegree_eq`), which is
  ensured by item 4 before item 2 is invoked in Theorem `thrm:local`.
-/

public section

open Polynomial Projectivization Set Topology
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Local Path-Connectedness of Real Analytic Submanifolds -/

/-- Every point of a $d$-dimensional real analytic submanifold $S \subseteq \mathbb{R}^m$ admits
arbitrarily small open neighbourhoods $U \subseteq V$ in $\mathbb{R}^m$ such that $S \cap U$ is
a connected and path-connected $d$-dimensional analytic submanifold. -/
theorem exists_open_connected_nhd_submanifold {m d : ℕ} {S V : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {s : Fin m → ℝ} (hs : s ∈ S)
    (hV : IsOpen V) (hsV : s ∈ V) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ⊆ V ∧ s ∈ U ∧
      TauCeti.IsAnalyticSubmanifold d (S ∩ U) ∧ IsConnected (S ∩ U) ∧
      IsPathConnected (S ∩ U) ∧ s ∈ S ∩ U := by
  obtain ⟨e, hse, he⟩ := hS.exists_isAnalyticChart s hs
  let e' := e.restrOpen V hV
  have he' : TauCeti.IsAnalyticChart d S e' := he.restrOpen hV
  have hse' : s ∈ e'.source := ⟨hse, hsV⟩
  have hst : e' s ∈ e'.target := e'.map_source hse'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e'.open_target (e' s) hst
  let U : Set (Fin m → ℝ) := e'.source ∩ e' ⁻¹' Metric.ball (e' s) r
  have hU_open : IsOpen U :=
    e'.continuousOn.isOpen_inter_preimage e'.open_source Metric.isOpen_ball
  have hU_sub : U ⊆ V := Set.inter_subset_left.trans Set.inter_subset_right
  have hsU : s ∈ U := ⟨hse', Metric.mem_ball_self hr⟩
  have hs_zero : ∀ i : Fin m, d ≤ i.val → e' s i = 0 := (he'.mem_iff hse').1 hs
  let c : Fin d → ℝ := TauCeti.firstCoords ℝ m d (e' s)
  let B : Set (Fin d → ℝ) := Metric.ball c r
  have hfc_ball : ∀ u : Fin d → ℝ,
      TauCeti.firstCoords ℝ d m u ∈ Metric.ball (e' s) r ↔ u ∈ B := by
    intro u
    rw [Metric.mem_ball, Metric.mem_ball, dist_pi_lt_iff hr, dist_pi_lt_iff hr]
    constructor
    · intro h j
      have hjm : j.val < m := lt_of_lt_of_le j.isLt hS.le
      have h1 := h ⟨j.val, hjm⟩
      rw [TauCeti.firstCoords_apply, dite_eq_left j.isLt] at h1
      simpa [c, TauCeti.firstCoords_apply, dite_eq_left hjm] using h1
    · intro h i
      by_cases hid : i.val < d
      · have h1 := h ⟨i.val, hid⟩
        rw [TauCeti.firstCoords_apply, dite_eq_left hid]
        simpa [c, TauCeti.firstCoords_apply, dite_eq_left i.isLt] using h1
      · rw [TauCeti.firstCoords_apply_of_le u (Nat.le_of_not_lt hid),
          hs_zero i (Nat.le_of_not_lt hid), dist_self]
        exact hr
  let f : (Fin d → ℝ) → (Fin m → ℝ) := fun u ↦ e'.symm (TauCeti.firstCoords ℝ d m u)
  have hf_img : f '' B = S ∩ U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hy_ball : TauCeti.firstCoords ℝ d m u ∈ Metric.ball (e' s) r := (hfc_ball u).2 hu
      have hy_tgt : TauCeti.firstCoords ℝ d m u ∈ e'.target := hball hy_ball
      have hx_src : f u ∈ e'.source := e'.map_target hy_tgt
      have he_fx : e' (f u) = TauCeti.firstCoords ℝ d m u := e'.right_inv hy_tgt
      have hx_S : f u ∈ S := (he'.mem_iff hx_src).2 fun i hi ↦ by
        rw [he_fx, TauCeti.firstCoords_apply_of_le u hi]
      exact ⟨hx_S, hx_src, by rwa [Set.mem_preimage, he_fx]⟩
    · rintro ⟨hxS, hx_src, hx_ball⟩
      have hx_zero : ∀ i : Fin m, d ≤ i.val → e' x i = 0 := (he'.mem_iff hx_src).1 hxS
      refine ⟨TauCeti.firstCoords ℝ m d (e' x), ?_, ?_⟩
      · rw [← hfc_ball, TauCeti.firstCoords_firstCoords_of_forall hx_zero]
        exact hx_ball
      · simp only [f, TauCeti.firstCoords_firstCoords_of_forall hx_zero, e'.left_inv hx_src]
  have hB_pc : IsPathConnected B :=
    (convex_ball c r).isPathConnected ⟨c, Metric.mem_ball_self hr⟩
  have hf_cont : ContinuousOn f B :=
    e'.continuousOn_symm.comp (TauCeti.firstCoords ℝ d m).continuous.continuousOn
      fun u hu ↦ hball ((hfc_ball u).2 hu)
  have hN_pc : IsPathConnected (S ∩ U) := hf_img ▸ hB_pc.image' hf_cont
  exact ⟨U, hU_open, hU_sub, hsU, hS.inter hU_open ⟨s, hs, hsU⟩, hN_pc.isConnected, hN_pc, hs, hsU⟩

/-- Every real analytic submanifold $S \subseteq \mathbb{R}^m$ is locally path-connected. -/
theorem locallyPathConnectedSpace_of_isAnalyticSubmanifold {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) : LocallyPathConnectedSpace S := by
  refine ⟨fun x ↦ Filter.hasBasis_self.2 fun W hW ↦ ?_⟩
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hW
  obtain ⟨V₀, hV₀, hV₀W⟩ := hW
  obtain ⟨V, hVV₀, hV_open, hxV⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨U, hU_open, hUV, hxU, -, -, hSU_pc, -⟩ :=
    exists_open_connected_nhd_submanifold hS x.2 hV_open hxV
  refine ⟨Subtype.val ⁻¹' U, (hU_open.preimage continuous_subtype_val).mem_nhds hxU, ?_,
    (Set.preimage_mono (hUV.trans hVV₀)).trans hV₀W⟩
  refine ⟨x, hxU, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hSU_pc.joinedIn x.1 ⟨x.2, hxU⟩ y.1 ⟨y.2, hy⟩
  let γ' : Path x y :=
    { toFun := fun t ↦ ⟨γ t, (hγ t).1⟩
      continuous_toFun := γ.continuous.subtype_mk fun t ↦ (hγ t).1
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact ⟨γ', fun t ↦ (hγ t).2⟩

/-! ### Lemma `lemma:key` (`proj-del.tex`, lines 144–175) -/

/-- Acting on a polynomial $P \in \mathbb{R}[\mathbf{x}; x_n]$ of degree $d_n = \deg_{x_n}(P)$
by $A \in \mathrm{GL}(2, \mathbb{R})$ satisfies $\deg_{x_n}(A^{*d_n} P) \le d_n$. -/
lemma natDegree_actPoly_mv_le {m : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m) :
    (actPoly (liftMat m A.1) P.natDegree P).natDegree ≤ P.natDegree :=
  natDegree_actPoly_le (liftMat m A.1) P.natDegree P

/-- Algebraic form of the leading-coefficient formula: the coefficient of $x_n^d$ in $A^{*d} P$
equals $H^d(P)(\mathbf{x}, (a_{11}, a_{21}))$ in $\mathbb{R}[\mathbf{x}]$. -/
lemma coeff_actPoly_top_mv {m : ℕ} (A : GL (Fin 2) ℝ) (d : ℕ) (P : PolyMv m) :
    (actPoly (liftMat m A.1) d P).coeff d =
      MvPolynomial.eval ![MvPolynomial.C (A.1 0 0), MvPolynomial.C (A.1 1 0)] (homogenize d P) :=
  coeff_actPoly_top (liftMat m A.1) d P

/-- Pointwise leading-coefficient formula: evaluating the degree-$d$ coefficient of $A^{*d} P$
at $\mathbf{x} \in \mathbb{R}^m$ gives $H^d(E_{\mathbf{x}}(P))(a_{11}, a_{21})$. -/
lemma coeff_actPoly_top_eq_eval_homogenize {m : ℕ} (A : GL (Fin 2) ℝ) (d : ℕ) (P : PolyMv m)
    (x : Fin m → ℝ) :
    MvPolynomial.eval x ((actPoly (liftMat m A.1) d P).coeff d) =
      MvPolynomial.eval ![A.1 0 0, A.1 1 0] (homogenize d (evalAt x P)) := by
  rw [← coeff_evalAt, evalAt_actPoly, coeff_actPoly_top]

/-- First part of the $\mathrm{GL}(2, \mathbb{R})$ action lemma: the $x_n$-degree of $A^{*d_n} P$
is at most $d_n = \deg_{x_n}(P)$, and evaluating its degree-$d_n$ coefficient at $\mathbf{x}$
yields $H^{d_n}(E_{\mathbf{x}}(P))(a_{11}, a_{21})$. -/
theorem lemma_key_item1 {m : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m) :
    (actPoly (liftMat m A.1) P.natDegree P).natDegree ≤ P.natDegree ∧
      ∀ x : Fin m → ℝ,
        MvPolynomial.eval x ((actPoly (liftMat m A.1) P.natDegree P).coeff P.natDegree) =
          MvPolynomial.eval ![A.1 0 0, A.1 1 0] (homogenize P.natDegree (evalAt x P)) :=
  ⟨natDegree_actPoly_mv_le A P, coeff_actPoly_top_eq_eval_homogenize A P.natDegree P⟩

/-- Multiplicity preservation under $\mathrm{GL}(2, \mathbb{R})$: for every $d$, $\mathbf{x}$,
and $p \in \mathbb{RP}^1$, the projective root multiplicity of $p$ in $E_{\mathbf{x}}(A^{*d} P)$
equals that of $\mu_A(p)$ in $E_{\mathbf{x}}(P)$. -/
lemma projRootMultPoly_evalAt_actPoly {m : ℕ} (A : GL (Fin 2) ℝ) (d : ℕ) (P : PolyMv m)
    (x : Fin m → ℝ) (p : RP1) :
    projRootMultPoly d (evalAt x (actPoly (liftMat m A.1) d P)) p =
      projRootMultPoly d (evalAt x P) (muA A p) := by
  rw [evalAt_actPoly, projRootMultPoly_actPoly]

/-- Projective root equivalence under $\mathrm{GL}(2, \mathbb{R})$: $p \in \mathbb{RP}^1$ is a
projective root of $E_{\mathbf{x}}(A^{*d} P)$ (with respect to $d$) if and only if $\mu_A(p)$
is a projective root of $E_{\mathbf{x}}(P)$. -/
lemma isProjRootPoly_evalAt_actPoly_iff {m : ℕ} (A : GL (Fin 2) ℝ) (d : ℕ) (P : PolyMv m)
    (x : Fin m → ℝ) (p : RP1) :
    IsProjRootPoly d (evalAt x (actPoly (liftMat m A.1) d P)) p ↔
      IsProjRootPoly d (evalAt x P) (muA A p) := by
  rw [isProjRootPoly_def, evalAt_actPoly, homogenize_actPoly,
    isProjRoot_rightComp_iff (isHomogeneous_homogenize d _) A p, ← isProjRootPoly_def]

/-- Unconditional fixed-degree invariance of projective zero loci under
$\mathrm{GL}(2, \mathbb{R})$:
$\mu_A(Z_{\mathbb{RP}^1}^{d_n}(A^{*d_n} P, S)) = Z_{\mathbb{RP}^1}(P, S)$. -/
theorem liftMuA_image_zeroSetProjDeg {m : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m)
    (S : Set (Fin m → ℝ)) :
    liftMuA m A '' zeroSetProjDeg P.natDegree (actPoly (liftMat m A.1) P.natDegree P) S =
      zeroSetProj P S := by
  ext ⟨x, p⟩
  constructor
  · rintro ⟨⟨x', q⟩, ⟨hx', hroot⟩, hEq⟩
    simp only [liftMuA_apply, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨hx', (isProjRootPoly_evalAt_actPoly_iff A P.natDegree P x' q).1 hroot⟩
  · rintro ⟨hx, hroot⟩
    refine ⟨(x, muA A⁻¹ p), ⟨hx, ?_⟩, ?_⟩
    · rw [isProjRootPoly_evalAt_actPoly_iff, ← muA_mul, mul_inv_cancel, muA_one]
      exact hroot
    · simp [← muA_mul]

/-- When $\deg_{x_n}(A^{*d_n} P) = d_n$, the projective transformation $\mu_A$ maps
$Z_{\mathbb{RP}^1}(A^{*d_n} P, S)$ onto $Z_{\mathbb{RP}^1}(P, S)$. -/
theorem liftMuA_image_zeroSetProj_of_natDegree_eq {m : ℕ} (A : GL (Fin 2) ℝ) {P : PolyMv m}
    (hdeg : (actPoly (liftMat m A.1) P.natDegree P).natDegree = P.natDegree)
    (S : Set (Fin m → ℝ)) :
    liftMuA m A '' zeroSetProj (actPoly (liftMat m A.1) P.natDegree P) S = zeroSetProj P S := by
  have hEq : zeroSetProj (actPoly (liftMat m A.1) P.natDegree P) S =
      zeroSetProjDeg P.natDegree (actPoly (liftMat m A.1) P.natDegree P) S := by
    ext ⟨x, p⟩
    rw [mem_zeroSetProj_iff, mem_zeroSetProjDeg_iff, hdeg]
  rw [hEq]
  exact liftMuA_image_zeroSetProjDeg A P S

/-- Repaired second part of the $\mathrm{GL}(2, \mathbb{R})$ action lemma: unconditionally in
the degree of $A^{*d_n} P$, $\mu_A$ maps the degree-$d_n$ projective zero locus
$Z_{\mathbb{RP}^1}^{d_n}(A^{*d_n} P, S)$ onto $Z_{\mathbb{RP}^1}(P, S)$ and preserves projective
root multiplicities with respect to $d_n$. -/
theorem lemma_key_item2_repaired {m : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m)
    (S : Set (Fin m → ℝ)) :
    liftMuA m A '' zeroSetProjDeg P.natDegree (actPoly (liftMat m A.1) P.natDegree P) S =
      zeroSetProj P S ∧
    ∀ (x : Fin m → ℝ) (p : RP1),
      projRootMultPoly P.natDegree (evalAt x (actPoly (liftMat m A.1) P.natDegree P)) p =
        projRootMultPoly P.natDegree (evalAt x P) (muA A p) :=
  ⟨liftMuA_image_zeroSetProjDeg A P S, projRootMultPoly_evalAt_actPoly A P.natDegree P⟩

/-- Degree-dropping counterexample showing that $\deg_{x_n}(A^{*d_n} P) = d_n$ is necessary for
$\mu_A(Z_{\mathbb{RP}^1}(A^{*d_n} P, S)) = Z_{\mathbb{RP}^1}(P, S)$: for $P(x_1, x_2) = x_2$ and
$A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}(2, \mathbb{R})$, we have
$A^{*1} P = 1$ of degree $0 < 1$, so $Z_{\mathbb{RP}^1}(A^{*1} P, \mathbb{R}) = \emptyset$
whereas $Z_{\mathbb{RP}^1}(P, \mathbb{R}) \neq \emptyset$. -/
theorem lemma_key_item2_literal_counterexample :
    ∃ (P : PolyMv 1) (A : GL (Fin 2) ℝ),
      P ≠ 0 ∧ P.natDegree = 1 ∧
      actPoly (liftMat 1 A.1) P.natDegree P = 1 ∧
      (actPoly (liftMat 1 A.1) P.natDegree P).natDegree = 0 ∧
      zeroSetProj (actPoly (liftMat 1 A.1) P.natDegree P) Set.univ = ∅ ∧
      liftMuA 1 A '' zeroSetProj (actPoly (liftMat 1 A.1) P.natDegree P) Set.univ ≠
        zeroSetProj P Set.univ := by
  let P : PolyMv 1 := Polynomial.X
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hdet : M.det ≠ 0 := by
    simp [M, Matrix.det_fin_two]
  let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  have hP_ne : P ≠ 0 := Polynomial.X_ne_zero
  have hP_deg : P.natDegree = 1 := Polynomial.natDegree_X
  have hact : actPoly (liftMat 1 A.1) P.natDegree P = 1 := by
    rw [hP_deg, actPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp [P, A, M]
  have hact_deg : (actPoly (liftMat 1 A.1) P.natDegree P).natDegree = 0 := by
    rw [hact, Polynomial.natDegree_one]
  have hzero_empty : zeroSetProj (actPoly (liftMat 1 A.1) P.natDegree P) Set.univ = ∅ := by
    ext ⟨x, p⟩
    simp only [mem_zeroSetProj_iff, hact, Polynomial.natDegree_one, mem_univ, true_and,
      mem_empty_iff_false, iff_false]
    rw [isProjRootPoly_def, evalAt_one, homogenize_def, Finset.sum_range_one]
    simp only [AddMonoidAlgebra.coeff_one_zero, map_one, pow_zero, mul_one, tsub_zero]
    intro hroot
    induction p using Projectivization.ind with
    | h v hv =>
      have hv1 := hroot v hv rfl
      simp at hv1
  have hmem : (![0], phi 0) ∈ zeroSetProj P Set.univ := by
    rw [phi_mem_zeroSetProj_iff, mem_zeroSetReal_iff]
    exact ⟨trivial, by simp [P, Polynomial.IsRoot]⟩
  refine ⟨P, A, hP_ne, hP_deg, hact, hact_deg, hzero_empty, fun hEq ↦ ?_⟩
  rw [hzero_empty, Set.image_empty] at hEq
  exact Set.notMem_empty _ (hEq ▸ hmem)

/-- Ambient projective vanishing orders are preserved by $\mu_A$: the projective order of
$H^{d_n}(A^{*d_n} P)$ at $(\mathbf{x}, p)$ equals that of $H^{d_n}(P)$ at
$(\mathbf{x}, \mu_A(p))$. -/
theorem lemma_key_item3 {m : ℕ} (A : GL (Fin 2) ℝ) (P : PolyMv m) (x : Fin m → ℝ) (p : RP1) :
    projOrderAt (homogenize P.natDegree (actPoly (liftMat m A.1) P.natDegree P)) x p =
      projOrderAt (homogenize P.natDegree P) x (muA A p) :=
  projOrderAt_homogenize_actPoly A P x p

/-- If $H^{d_n}(E_{\mathbf{s}}(P))(a_{11}, a_{21}) \neq 0$ for $A \in \mathrm{GL}(2, \mathbb{R})$
and $\mathbf{s} \in \mathbb{R}^m$, then $\deg_{x_n}(A^{*d_n} P) = d_n$, and
$V_{\mathbf{s}} = \{\mathbf{x} \mid H^{d_n}(E_{\mathbf{x}}(P))(a_{11}, a_{21}) \neq 0\}$ is an
open neighbourhood of $\mathbf{s}$ over which $A^{*d_n} P$ has nonvanishing degree-$d_n$
coefficient and no projective root at $\infty$. -/
theorem lemma_key_item4 {m : ℕ} (A : GL (Fin 2) ℝ) {P : PolyMv m} {s : Fin m → ℝ}
    (hs : MvPolynomial.eval ![A.1 0 0, A.1 1 0] (homogenize P.natDegree (evalAt s P)) ≠ 0) :
    let Q := actPoly (liftMat m A.1) P.natDegree P
    let V := {x : Fin m → ℝ |
      MvPolynomial.eval ![A.1 0 0, A.1 1 0] (homogenize P.natDegree (evalAt x P)) ≠ 0}
    Q.natDegree = P.natDegree ∧
      IsOpen V ∧
      s ∈ V ∧
      (∀ x ∈ V, MvPolynomial.eval x (Q.coeff P.natDegree) ≠ 0) ∧
      (∀ x ∈ V, ¬ IsProjRootPoly P.natDegree (evalAt x Q) infty) := by
  intro Q V
  have hcoeff : ∀ x : Fin m → ℝ,
      MvPolynomial.eval x (Q.coeff P.natDegree) =
        MvPolynomial.eval ![A.1 0 0, A.1 1 0] (homogenize P.natDegree (evalAt x P)) :=
    coeff_actPoly_top_eq_eval_homogenize A P.natDegree P
  have hQ_coeff_ne : Q.coeff P.natDegree ≠ 0 := fun h0 ↦
    hs (by rw [← hcoeff s, h0, map_zero])
  have hQ_deg : Q.natDegree = P.natDegree :=
    le_antisymm (natDegree_actPoly_mv_le A P) (Polynomial.le_natDegree_of_ne_zero hQ_coeff_ne)
  have hV_eq : V = (fun x : Fin m → ℝ ↦ MvPolynomial.eval x (Q.coeff P.natDegree)) ⁻¹' {0}ᶜ := by
    ext x
    simp [V, hcoeff x]
  have hV_open : IsOpen V :=
    hV_eq ▸ isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval (Q.coeff P.natDegree))
  refine ⟨hQ_deg, hV_open, hs, fun x hx ↦ by rwa [hcoeff x], fun x hx hinf ↦ ?_⟩
  rw [isProjRootPoly_infty_iff ((natDegree_evalAt_le x Q).trans (hQ_deg.le)), coeff_evalAt,
    hcoeff x] at hinf
  exact hx hinf

/-! ### Example `ex:cub-hyp2` (`proj-del.tex`, lines 139–142) -/

private lemma natDegree_C_mul_X_sub_one_le_mv (c : MvPoly 1) :
    (Polynomial.C c * Polynomial.X - 1 : PolyMv 1).natDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simpa using Polynomial.natDegree_C_mul_X_pow_le c 1) (by simp))

private lemma natDegree_X_add_C_le_mv (c : MvPoly 1) :
    (Polynomial.X + Polynomial.C c : PolyMv 1).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (by simp)

/-- For $P(x_1, x_2) = (x_1 x_2 - 1)(x_2 + x_1^3)$ and the lower-triangular shear
$A = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, we have
$A^{*2} P(x_1, x_2) = ((x_1 - 1) x_2 - 1)((1 + x_1^3) x_2 + x_1^3)$, whose leading coefficient
vanishes precisely at $x_1 = \pm 1$; on $N = (-1, 1)$, $A^{*2} P$ has no root at $\infty$ and is
delineable with root functions $\eta_1(x_1) = (x_1 - 1)^{-1}$ and
$\eta_2(x_1) = -x_1^3 / (1 + x_1^3)$, whose compositions with $\varphi_A$ recover the projective
root functions $(1 : x_1)$ and $(-x_1^3 : 1)$ of $P$. -/
theorem example_cub_hyp2 :
    let x₁ : MvPoly 1 := MvPolynomial.X 0
    let P : PolyMv 1 :=
      (Polynomial.C x₁ * Polynomial.X - 1) * (Polynomial.X + Polynomial.C (x₁ ^ 3))
    let A : GL (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
    let Q : PolyMv 1 :=
      (Polynomial.C (x₁ - 1) * Polynomial.X - 1) *
        (Polynomial.C (1 + x₁ ^ 3) * Polynomial.X + Polynomial.C (x₁ ^ 3))
    let N : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}
    let η₁ : N → ℝ := fun x ↦ 1 / (x.1 0 - 1)
    let η₂ : N → ℝ := fun x ↦ -(x.1 0) ^ 3 / (1 + (x.1 0) ^ 3)
    actPoly (liftMat 1 A.1) 2 P = Q ∧
      (∀ x : Fin 1 → ℝ, MvPolynomial.eval x (Q.coeff 2) = 0 ↔ x 0 = 1 ∨ x 0 = -1) ∧
      (∀ x ∈ N, ¬ IsProjRootPoly 2 (evalAt x Q) infty) ∧
      IsDelineable Q N ∧
      (∀ x : N,
        phiA A (η₁ x) = mk ℝ ![1, x.1 0] ((vec2_ne_zero_iff 1 (x.1 0)).2 (Or.inl one_ne_zero)) ∧
        phiA A (η₂ x) = phi (-(x.1 0) ^ 3)) := by
  intro x₁ P A Q N η₁ η₂
  let P₁ : PolyMv 1 := Polynomial.C x₁ * Polynomial.X - 1
  let P₂ : PolyMv 1 := Polynomial.X + Polynomial.C (x₁ ^ 3)
  have hA : A.1 = !![1, 0; 1, 1] := rfl
  have hact1 : actPoly (liftMat 1 A.1) 1 P₁ = Polynomial.C (x₁ - 1) * Polynomial.X - 1 := by
    rw [actPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, hA]
    have hc0 : P₁.coeff 0 = -1 := by simp [P₁]
    have hc1 : P₁.coeff 1 = x₁ := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]; simp
    simp only [hc0, hc1, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, add_zero,
      pow_zero, pow_one, tsub_zero, tsub_self, one_mul, mul_one, map_neg, map_sub]
    ring
  have hact2 : actPoly (liftMat 1 A.1) 1 P₂ =
      Polynomial.C (1 + x₁ ^ 3) * Polynomial.X + Polynomial.C (x₁ ^ 3) := by
    rw [actPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one, hA]
    have hc0 : P₂.coeff 0 = x₁ ^ 3 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
    have hc1 : P₂.coeff 1 = 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C]; simp
    simp only [hc0, hc1, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, add_zero,
      pow_zero, pow_one, tsub_zero, tsub_self, one_mul, mul_one, map_add]
    ring
  have hact : actPoly (liftMat 1 A.1) 2 P = Q := by
    change actPoly (liftMat 1 A.1) (1 + 1) (P₁ * P₂) = _
    rw [actPoly_mul_poly _ (natDegree_C_mul_X_sub_one_le_mv x₁) (natDegree_X_add_C_le_mv _),
      hact1, hact2]
  have hQ_coeff2 : Q.coeff 2 = (x₁ - 1) * (1 + x₁ ^ 3) := by
    have h1 : Q = Polynomial.C ((x₁ - 1) * (1 + x₁ ^ 3)) * Polynomial.X ^ 2 +
        Polynomial.C ((x₁ - 1) * x₁ ^ 3 - (1 + x₁ ^ 3)) * Polynomial.X -
        Polynomial.C (x₁ ^ 3) := by
      simp only [Q, map_mul, map_sub, map_add, map_one]; ring
    rw [h1, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  have hlc_iff : ∀ x : Fin 1 → ℝ,
      MvPolynomial.eval x (Q.coeff 2) = 0 ↔ x 0 = 1 ∨ x 0 = -1 := by
    intro x
    rw [hQ_coeff2]
    simp only [x₁, map_mul, map_sub, map_add, map_one, map_pow, MvPolynomial.eval_X, mul_eq_zero,
      sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        have hfac : (x 0 + 1) * ((x 0) ^ 2 - x 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.1 hfac with h0 | hq
        · linarith
        · nlinarith [sq_nonneg (x 0 - 1 / 2)]
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h]; norm_num
  have hQ_deg_le : Q.natDegree ≤ 2 := hact ▸ natDegree_actPoly_le _ 2 P
  have hno_inf : ∀ x ∈ N, ¬ IsProjRootPoly 2 (evalAt x Q) infty := by
    intro x hx hinf
    rw [isProjRootPoly_infty_iff ((natDegree_evalAt_le x Q).trans hQ_deg_le), coeff_evalAt,
      hlc_iff] at hinf
    rcases hinf with h1 | h2
    · exact hx.2.ne h1
    · exact hx.1.ne' h2
  have hne1 : ∀ x : N, x.1 0 - 1 ≠ 0 := fun x ↦ sub_ne_zero.2 x.2.2.ne
  have hne2 : ∀ x : N, 1 + (x.1 0) ^ 3 ≠ 0 := fun x h0 ↦ by
    have h := (hlc_iff x.1).1 (by
      rw [hQ_coeff2]
      simp [x₁, h0])
    rcases h with h1 | h2
    · exact x.2.2.ne h1
    · exact x.2.1.ne' h2
  have hη_ne : ∀ x : N, η₁ x ≠ η₂ x := fun x hEq ↦ by
    have h1 := hne1 x
    have h2 := hne2 x
    dsimp only [η₁, η₂] at hEq
    field_simp [h1, h2] at hEq
    have h4 : (x.1 0) ^ 4 + 1 = 0 := by linarith
    nlinarith [sq_nonneg ((x.1 0) ^ 2)]
  have hev_fac : ∀ x : N, evalAt x.1 Q =
      Polynomial.C ((x.1 0 - 1) * (1 + (x.1 0) ^ 3)) *
        ((Polynomial.X - Polynomial.C (η₁ x)) * (Polynomial.X - Polynomial.C (η₂ x))) := by
    intro x
    have h1 := hne1 x
    have h2 := hne2 x
    have hevQ : evalAt x.1 Q =
        (Polynomial.C (x.1 0 - 1) * Polynomial.X - 1) *
          (Polynomial.C (1 + (x.1 0) ^ 3) * Polynomial.X + Polynomial.C ((x.1 0) ^ 3)) := by
      rw [show Q = (Polynomial.C (x₁ - 1) * Polynomial.X - 1) *
        (Polynomial.C (1 + x₁ ^ 3) * Polynomial.X + Polynomial.C (x₁ ^ 3)) from rfl]
      simp only [evalAt_mul, evalAt_sub, evalAt_add, evalAt_C, evalAt_X, evalAt_one]
      simp [x₁]
    have hf1 : Polynomial.C (x.1 0 - 1) * Polynomial.X - 1 =
        Polynomial.C (x.1 0 - 1) * (Polynomial.X - Polynomial.C (η₁ x)) := by
      rw [mul_sub, ← map_mul, show (x.1 0 - 1) * η₁ x = 1 by dsimp [η₁]; field_simp [h1], map_one]
    have hf2 : Polynomial.C (1 + (x.1 0) ^ 3) * Polynomial.X + Polynomial.C ((x.1 0) ^ 3) =
        Polynomial.C (1 + (x.1 0) ^ 3) * (Polynomial.X - Polynomial.C (η₂ x)) := by
      rw [mul_sub, ← map_mul,
        show (1 + (x.1 0) ^ 3) * η₂ x = -((x.1 0) ^ 3) by dsimp [η₂]; field_simp [h2],
        map_neg, sub_neg_eq_add]
    rw [hevQ, hf1, hf2, map_mul]
    ring
  have hdel : IsDelineable Q N := by
    refine ⟨2, ![η₁, η₂], ![1, 1], fun i ↦ ?_,
      fun i j hij x ↦ by fin_cases i <;> fin_cases j <;> simp_all [(hη_ne x).symm], ?_,
      fun i ↦ ?_⟩
    · fin_cases i
      · exact continuous_const.div (((continuous_apply 0).comp continuous_subtype_val).sub
          continuous_const) hne1
      · exact ((((continuous_apply 0).comp continuous_subtype_val).pow 3).neg).div
          (continuous_const.add (((continuous_apply 0).comp continuous_subtype_val).pow 3)) hne2
    · ext ⟨x, u⟩
      simp only [mem_zeroSetReal_iff, mem_iUnion, mem_graphOn_iff, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · rintro ⟨hx, hr⟩
        rw [hev_fac ⟨x, hx⟩, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
        have hcne : (x 0 - 1) * (1 + (x 0) ^ 3) ≠ 0 := mul_ne_zero (hne1 ⟨x, hx⟩) (hne2 ⟨x, hx⟩)
        rcases mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left hcne) with h1 | h2
        · exact Or.inl ⟨hx, sub_eq_zero.1 h1⟩
        · exact Or.inr ⟨hx, sub_eq_zero.1 h2⟩
      · rintro (⟨hx, hu⟩ | ⟨hx, hu⟩)
        · exact ⟨hx, by rw [hu, hev_fac ⟨x, hx⟩]; simp [Polynomial.IsRoot]⟩
        · exact ⟨hx, by rw [hu, hev_fac ⟨x, hx⟩]; simp [Polynomial.IsRoot]⟩
    · fin_cases i
      · refine ⟨by norm_num, fun x ↦ ?_⟩
        have hcne : (x.1 0 - 1) * (1 + (x.1 0) ^ 3) ≠ 0 := mul_ne_zero (hne1 x) (hne2 x)
        rw [hev_fac x, Polynomial.rootMultiplicity_C_mul hcne,
          Polynomial.rootMultiplicity_mul
            (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
          Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
        simp [hη_ne x]
      · refine ⟨by norm_num, fun x ↦ ?_⟩
        have hcne : (x.1 0 - 1) * (1 + (x.1 0) ^ 3) ≠ 0 := mul_ne_zero (hne1 x) (hne2 x)
        rw [hev_fac x, Polynomial.rootMultiplicity_C_mul hcne,
          Polynomial.rootMultiplicity_mul
            (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
          Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
        simp [(hη_ne x).symm]
  refine ⟨hact, hlc_iff, hno_inf, hdel, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [phiA_def, mk_eq_mk_iff']
    refine ⟨1 / (x.1 0 - 1), ?_⟩
    have h1 := hne1 x
    ext i
    fin_cases i
    · simp [iotaA_def, iota_def, hA, η₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [iotaA_def, iota_def, hA, η₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [h1]
      ring
  · rw [phiA_def, phi_def, mk_eq_mk_iff']
    refine ⟨1 / (1 + (x.1 0) ^ 3), ?_⟩
    have h2 := hne2 x
    ext i
    fin_cases i
    · simp [iotaA_def, iota_def, hA, η₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [h2]
    · simp [iotaA_def, iota_def, hA, η₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [h2]
      ring

/-! ### Theorem `thrm:local` and Analyticity Remark (`proj-del.tex`, lines 90–92, 178–204) -/

/-- Theorem `thrm:local` with local chart analyticity (`proj-del.tex:90-92, 231-233`):
under the hypotheses of `thrm:local`, around every $\mathbf{s} \in S$ there exist an open set
$U \subseteq \mathbb{R}^m$ with $N = S \cap U$ a connected and path-connected $d$-dimensional
analytic submanifold containing $\mathbf{s}$, a matrix $A \in \mathrm{SL}(2, \mathbb{R})$, and
intrinsically analytic real root functions $\eta_1, \dots, \eta_k : N \to \mathbb{R}$ whose
images $\theta_l = \varphi_A \circ \eta_l$ witness order-invariant projective delineability of
$P$ on $N$. -/
theorem local_projDelineable_analytic {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {P : PolyMv m}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0)
    (hdiscr_ne : discrDeg P.natDegree P ≠ 0)
    (hdiscr_ord : ∀ x ∈ S, ∀ y ∈ S,
      (discrDeg P.natDegree P).orderAt x = (discrDeg P.natDegree P).orderAt y)
    {s : Fin m → ℝ} (hs : s ∈ S) :
    ∃ (U : Set (Fin m → ℝ)) (A : GL (Fin 2) ℝ) (k : ℕ)
      (η : Fin k → ↥(S ∩ U) → ℝ) (mult : Fin k → ℕ),
      IsOpen U ∧ s ∈ U ∧
      TauCeti.IsAnalyticSubmanifold d (S ∩ U) ∧
      IsConnected (S ∩ U) ∧ IsPathConnected (S ∩ U) ∧
      A.1.det = 1 ∧
      (∀ i, Continuous (η i)) ∧
      (∀ i, ∃ r : (Fin m → ℝ) → ℝ, TauCeti.AnalyticOnSubmanifold d r (S ∩ U) ∧
        ∀ x : ↥(S ∩ U), r x.1 = η i x) ∧
      Pairwise (fun i j ↦ ∀ x : ↥(S ∩ U), phiA A (η i x) ≠ phiA A (η j x)) ∧
      zeroSetProj P (S ∩ U) = ⋃ i : Fin k, graphOn (S ∩ U) (fun x ↦ phiA A (η i x)) ∧
      (∀ i, 0 < mult i ∧ ∀ x : ↥(S ∩ U),
        projRootMultPoly P.natDegree (evalAt x.1 P) (phiA A (η i x)) = mult i) ∧
      ∀ i, ∀ x y : ↥(S ∩ U),
        projOrderAt (homogenize P.natDegree P) x.1 (phiA A (η i x)) =
          projOrderAt (homogenize P.natDegree P) y.1 (phiA A (η i y)) := by
  have hhom_ne : homogenize P.natDegree (evalAt s P) ≠ 0 := fun h0 ↦
    hP_ne s hs (by rw [← pullback_homogenize (natDegree_evalAt_le s P), h0, map_zero])
  obtain ⟨A, hAdet, hA_eval⟩ :=
    exists_sl2_eval_first_col_ne_zero (isHomogeneous_homogenize P.natDegree (evalAt s P)) hhom_ne
  set Q : PolyMv m := actPoly (liftMat m A.1) P.natDegree P
  obtain ⟨hQ_deg, hV_open, hsV, hV_lc, -⟩ := lemma_key_item4 A hA_eval
  obtain ⟨U, hU_open, hUV, hsU, hN_mfld, hN_conn, hN_pc, -⟩ :=
    exists_open_connected_nhd_submanifold hS hs hV_open hsV
  set N : Set (Fin m → ℝ) := S ∩ U
  have hN_lc : ∀ x ∈ N, MvPolynomial.eval x (Q.coeff Q.natDegree) ≠ 0 := fun x hx ↦ by
    rw [hQ_deg]; exact hV_lc x (hUV hx.2)
  have hQ_ne : ∀ x ∈ N, Q.map (MvPolynomial.eval x) ≠ 0 := fun x hx h0 ↦
    hN_lc x hx (by rw [← coeff_evalAt, evalAt_def, h0, Polynomial.coeff_zero])
  have hQ_deg_const : ∀ x ∈ N, (Q.map (MvPolynomial.eval x)).natDegree = P.natDegree := fun x hx ↦
    le_antisymm ((natDegree_evalAt_le x Q).trans hQ_deg.le)
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hV_lc x (hUV hx.2)))
  have hQ_discr : Q.discr = discrDeg P.natDegree P := by
    rw [← discrDeg_eq_discr hQ_deg, discrDeg_actPoly le_rfl (liftMat m A.1), liftMat_det,
      hAdet, map_one, one_pow, one_mul]
  obtain ⟨D, hD_an, hD_ord⟩ := TauCeti.exists_analytic_delineation_of_orderAt_discr_eq
    hN_mfld hN_conn.isPreconnected hQ_ne
    (fun x hx y hy ↦ by rw [hQ_deg_const x hx, hQ_deg_const y hy])
    (hQ_discr ▸ hdiscr_ne)
    (fun x hx y hy ↦ by rw [hQ_discr]; exact hdiscr_ord x hx.1 y hy.1)
  have hreal : zeroSetReal Q N = ⋃ i : Fin D.count, graphOn N (D.root i) := by
    ext ⟨x, u⟩
    simp only [mem_zeroSetReal_iff, mem_iUnion, mem_graphOn_iff]
    refine ⟨fun ⟨hx, hr⟩ ↦ ?_, fun ⟨i, hx, hu⟩ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := D.exists_root_eq () ⟨x, hx⟩ (hQ_ne x hx) u hr
      exact ⟨i, hx, hi.symm⟩
    · obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos i
      exact ⟨hx, hu ▸ ((D.multiplicity_pos_iff ⟨x, hx⟩).1 hpos).2⟩
  have hzero : zeroSetProj P N = ⋃ i : Fin D.count, graphOn N (fun x ↦ phiA A (D.root i x)) := by
    rw [← liftMuA_image_zeroSetProj_of_natDegree_eq A hQ_deg N,
      ← liftPhi_image_zeroSetReal_eq_zeroSetProj_of_no_infty hN_lc, Set.image_image]
    have hcomp : (fun z ↦ liftMuA m A (liftPhi m z)) = liftPhiA m A :=
      funext (fun z ↦ (liftPhiA_eq_liftMuA_comp_liftPhi m A z).symm)
    rw [hcomp, hreal, Set.image_iUnion]
    exact Set.iUnion_congr fun i ↦ image_prodMap_id_graphOn N (D.root i) (phiA A)
  have hphiA_inj : Function.Injective (phiA A) := fun u v huv ↦ by
    rw [phiA_eq_muA_comp_phi, phiA_eq_muA_comp_phi] at huv
    exact phi_injective ((muA A).injective huv)
  refine ⟨U, A, D.count, D.root, D.multiplicity (), hU_open, hsU, hN_mfld, hN_conn, hN_pc, hAdet,
    D.continuous_root, hD_an,
    fun i j hij x ↦ hphiA_inj.ne ((D.strictMono_root x).injective.ne hij), hzero,
    fun i ↦ ?_, fun i x y ↦ ?_⟩
  · obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos i
    refine ⟨hpos, fun x ↦ ?_⟩
    rw [phiA_eq_muA_comp_phi, ← projRootMultPoly_evalAt_actPoly A P.natDegree P x.1,
      projRootMultPoly_phi ((natDegree_evalAt_le x.1 Q).trans hQ_deg.le) (hQ_ne x.1 x.2)]
    exact D.rootMultiplicity_root () i x
  · rw [← orderAt_flattenPoly_actPoly A P x.1 (D.root i x),
      ← orderAt_flattenPoly_actPoly A P y.1 (D.root i y)]
    exact hD_ord i x y

/-- Theorem `thrm:local` (`proj-del.tex:90-92`): for every point $\mathbf{s} \in S$ of an analytic
submanifold $S \subseteq \mathbb{R}^m$ on which $P$ never nullifies and $\mathrm{Disc}^{d_n}(P)$
is nonzero and order-invariant, there exists an open set $U \subseteq \mathbb{R}^m$ with
$\mathbf{s} \in U$ such that $N = S \cap U$ is a connected $d$-dimensional analytic submanifold
on which $P$ is order-invariantly projectively delineable. -/
theorem local_projDelineable {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {P : PolyMv m}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0)
    (hdiscr_ne : discrDeg P.natDegree P ≠ 0)
    (hdiscr_ord : ∀ x ∈ S, ∀ y ∈ S,
      (discrDeg P.natDegree P).orderAt x = (discrDeg P.natDegree P).orderAt y)
    {s : Fin m → ℝ} (hs : s ∈ S) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ s ∈ U ∧
      TauCeti.IsAnalyticSubmanifold d (S ∩ U) ∧ IsConnected (S ∩ U) ∧
      IsProjDelineableOrderInvariant P (S ∩ U) := by
  obtain ⟨U, A, k, η, mult, hU, hsU, hN_mfld, hN_conn, -, -, hη_cont, -, hpw, hzero, hmult, hord⟩ :=
    local_projDelineable_analytic hS hP_ne hdiscr_ne hdiscr_ord hs
  exact ⟨U, hU, hsU, hN_mfld, hN_conn, k, fun i x ↦ phiA A (η i x), mult,
    fun i ↦ (continuous_phiA A).comp (hη_cont i), hpw, hzero, hmult, hord⟩

/-! ### Covering Space Structure (`def:covering`, `proj-del.tex`, lines 209–229) -/

/-- The canonical projection $p : Z_{\mathbb{RP}^1}(P, S) \to S$,
$(\mathbf{x}, q) \mapsto \mathbf{x}$ (`proj-del.tex:224`). -/
def projZeroProj {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    zeroSetProj P S → S :=
  fun z ↦ ⟨z.1.1, z.2.1⟩

lemma projZeroProj_def {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    projZeroProj P S = fun z ↦ ⟨z.1.1, z.2.1⟩ := by
  rfl

@[simp]
lemma projZeroProj_apply {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) (z : zeroSetProj P S) :
    (projZeroProj P S z : Fin m → ℝ) = z.1.1 := by
  rfl

lemma continuous_projZeroProj {m : ℕ} (P : PolyMv m) (S : Set (Fin m → ℝ)) :
    Continuous (projZeroProj P S) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

private lemma t2Space_RP1 : T2Space RP1 :=
  psiHomeomorph.symm.t2Space

/-- Definition `def:covering` and Remark (`proj-del.tex:209-216`): if $P$ is projectively
delineable on $S \cap U$ ($U \subseteq \mathbb{R}^m$ open), then over $U_S = S \cap U \subseteq S$
the preimage $p^{-1}(U_S)$ decomposes into finitely many disjoint open sheets $V_i$, each
homeomorphic to $U_S$ via $p$ with continuous local section $s_i : U_S \to Z_{\mathbb{RP}^1}(P, S)$
satisfying $p \circ s_i = \mathrm{id}_{U_S}$ and $\mathrm{range}(s_i) = V_i$. -/
theorem local_covering_sheets_of_isProjDelineable {m : ℕ} {P : PolyMv m}
    {S U : Set (Fin m → ℝ)} (hU : IsOpen U) (hdel : IsProjDelineable P (S ∩ U)) :
    let U_S : Set S := Subtype.val ⁻¹' U
    ∃ (k : ℕ) (V : Fin k → Set (zeroSetProj P S))
      (s : Fin k → U_S → zeroSetProj P S),
      (∀ i, IsOpen (V i)) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
      projZeroProj P S ⁻¹' U_S = ⋃ i : Fin k, V i ∧
      (∀ i, Continuous (s i)) ∧
      (∀ i (x : U_S), projZeroProj P S (s i x) = x.1) ∧
      (∀ i, Set.range (s i) = V i) ∧
      ∀ i, Nonempty (V i ≃ₜ U_S) := by
  have : T2Space RP1 := t2Space_RP1
  intro U_S
  rcases hdel with ⟨k, θ, -, hθ_cont, hθ_pw, hθ_zero, -⟩
  let W : Set (zeroSetProj P S) := projZeroProj P S ⁻¹' U_S
  have hU_S : IsOpen U_S := hU.preimage continuous_subtype_val
  have hW_open : IsOpen W := hU_S.preimage (continuous_projZeroProj P S)
  let toN : W → ↥(S ∩ U) := fun w ↦ ⟨w.1.1.1, w.1.2.1, w.2⟩
  have htoN_cont : Continuous toN :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let V' : Fin k → Set W := fun i ↦ {w | w.1.1.2 = θ i (toN w)}
  have hV'_closed : ∀ i, IsClosed (V' i) := fun i ↦
    isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      ((hθ_cont i).comp htoN_cont)
  have hV'_cover : ∀ w : W, ∃ i : Fin k, w ∈ V' i := fun w ↦ by
    have hmem : w.1.1 ∈ zeroSetProj P (S ∩ U) := ⟨⟨w.1.2.1, w.2⟩, w.1.2.2⟩
    obtain ⟨i, hi_mem⟩ := mem_iUnion.1 (hθ_zero ▸ hmem)
    obtain ⟨_, hi⟩ := mem_graphOn_iff.1 hi_mem
    exact ⟨i, hi⟩
  have hV'_open : ∀ i, IsOpen (V' i) := fun i ↦ by
    have hcompl : V' i = (⋃ j : {j : Fin k // j ≠ i}, V' j.1)ᶜ := by
      ext w
      simp only [mem_compl_iff, mem_iUnion, Subtype.exists, not_exists]
      refine ⟨fun hi j hji hj ↦ hθ_pw hji (toN w) (hj.symm.trans hi), fun hnot ↦ ?_⟩
      obtain ⟨j, hj⟩ := hV'_cover w
      by_contra hne
      exact hnot j (fun h ↦ hne (h ▸ hj)) hj
    rw [hcompl]
    exact (isClosed_iUnion_of_finite fun j : {j : Fin k // j ≠ i} ↦ hV'_closed j.1).isOpen_compl
  let V : Fin k → Set (zeroSetProj P S) := fun i ↦ Subtype.val '' V' i
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦
    hW_open.isOpenMap_subtype_val (V' i) (hV'_open i)
  have hV_mem : ∀ i (z : zeroSetProj P S),
      z ∈ V i ↔ ∃ hz : z.1.1 ∈ U, z.1.2 = θ i ⟨z.1.1, z.2.1, hz⟩ := fun i z ↦ by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨hz, hEq⟩
      exact ⟨⟨z, hz⟩, hEq, rfl⟩
  have hV_disj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := fun i j hij ↦
    Set.disjoint_left.2 fun z hzi hzj ↦ by
      obtain ⟨hz, hi⟩ := (hV_mem i z).1 hzi
      obtain ⟨_, hj⟩ := (hV_mem j z).1 hzj
      exact hθ_pw hij ⟨z.1.1, z.2.1, hz⟩ (hi.symm.trans hj)
  have hW_union : W = ⋃ i : Fin k, V i := by
    ext z
    simp only [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hV'_cover ⟨z, hz⟩
      exact ⟨i, ⟨z, hz⟩, hi, rfl⟩
    · rintro ⟨i, w, -, rfl⟩
      exact w.2
  have hs_mem : ∀ i (x : U_S), (x.1.1, θ i ⟨x.1.1, x.1.2, x.2⟩) ∈ zeroSetProj P S := fun i x ↦ by
    have hmem : (x.1.1, θ i ⟨x.1.1, x.1.2, x.2⟩) ∈ zeroSetProj P (S ∩ U) := by
      rw [hθ_zero, mem_iUnion]
      exact ⟨i, ⟨x.1.2, x.2⟩, rfl⟩
    exact ⟨x.1.2, hmem.2⟩
  let s : Fin k → U_S → zeroSetProj P S :=
    fun i x ↦ ⟨(x.1.1, θ i ⟨x.1.1, x.1.2, x.2⟩), hs_mem i x⟩
  have hs_cont : ∀ i, Continuous (s i) := fun i ↦ by
    have htoN' : Continuous (fun x : U_S ↦ (⟨x.1.1, x.1.2, x.2⟩ : ↥(S ∩ U))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((hθ_cont i).comp htoN')).subtype_mk _
  have hs_sec : ∀ i (x : U_S), projZeroProj P S (s i x) = x.1 := fun _ _ ↦ Subtype.ext rfl
  have hs_range : ∀ i, Set.range (s i) = V i := fun i ↦ by
    ext z
    rw [Set.mem_range, hV_mem]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.2, rfl⟩
    · rintro ⟨hz, hEq⟩
      refine ⟨⟨⟨z.1.1, z.2.1⟩, hz⟩, Subtype.ext (Prod.ext rfl hEq.symm)⟩
  have hhomeo : ∀ i, Nonempty (V i ≃ₜ U_S) := fun i ↦
    ⟨{ toFun := fun z ↦ ⟨projZeroProj P S z.1, ((hV_mem i z.1).1 z.2).1⟩
       invFun := fun x ↦ ⟨s i x, (hs_range i).symm ▸ ⟨x, rfl⟩⟩
       left_inv := fun z ↦ by
         obtain ⟨hz, hEq⟩ := (hV_mem i z.1).1 z.2
         exact Subtype.ext (Subtype.ext (Prod.ext rfl hEq.symm))
       right_inv := fun x ↦ Subtype.ext (hs_sec i x)
       continuous_toFun :=
         ((continuous_projZeroProj P S).comp continuous_subtype_val).subtype_mk _
       continuous_invFun := (hs_cont i).subtype_mk _ }⟩
  exact ⟨k, V, s, hV_open, hV_disj, hW_union, hs_cont, hs_sec, hs_range, hhomeo⟩

/-- Trivial covering clause of the covering-space definition: when $P$ is projectively
delineable on $S$, the projection $p : Z_{\mathbb{RP}^1}(P, S) \to S$ is a trivial finite-sheeted
covering, decomposing $Z_{\mathbb{RP}^1}(P, S)$ into disjoint open sheets $V_i$ with global
continuous sections $s_i : S \to Z_{\mathbb{RP}^1}(P, S)$ and a fiber-preserving homeomorphism
$Z_{\mathbb{RP}^1}(P, S) \simeq_t S \times \mathrm{Fin}\,k$. -/
theorem trivial_covering_sheets_of_isProjDelineable {m : ℕ} {P : PolyMv m}
    {S : Set (Fin m → ℝ)} (hdel : IsProjDelineable P S) :
    ∃ (k : ℕ) (V : Fin k → Set (zeroSetProj P S))
      (s : Fin k → S → zeroSetProj P S)
      (e : zeroSetProj P S ≃ₜ S × Fin k),
      (∀ i, IsOpen (V i)) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
      (Set.univ : Set (zeroSetProj P S)) = ⋃ i : Fin k, V i ∧
      (∀ i, Continuous (s i)) ∧
      (∀ i (x : S), projZeroProj P S (s i x) = x) ∧
      (∀ i, Set.range (s i) = V i) ∧
      ∀ z : zeroSetProj P S, (e z).1 = projZeroProj P S z := by
  classical
  obtain ⟨k, V, s₀, hV_open, hV_disj, hW_union, hs₀_cont, hs₀_proj, hs₀_range, -⟩ :=
    local_covering_sheets_of_isProjDelineable isOpen_univ (by simpa using hdel)
  let s : Fin k → S → zeroSetProj P S := fun i x ↦ s₀ i ⟨x, trivial⟩
  have hs_cont : ∀ i, Continuous (s i) := fun i ↦
    (hs₀_cont i).comp (continuous_id.subtype_mk fun _ ↦ trivial)
  have hs_proj : ∀ i (x : S), projZeroProj P S (s i x) = x := fun i x ↦
    hs₀_proj i ⟨x, trivial⟩
  have hs_range : ∀ i, Set.range (s i) = V i := fun i ↦ by
    rw [← hs₀_range i]
    ext z
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨⟨x, trivial⟩, rfl⟩,
      by rintro ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩⟩
  have hcov : ∀ z : zeroSetProj P S, ∃ i : Fin k, z ∈ V i := fun z ↦
    mem_iUnion.1 (hW_union ▸ trivial)
  let idx : zeroSetProj P S → Fin k := fun z ↦ (hcov z).choose
  have hidx_mem : ∀ z, z ∈ V (idx z) := fun z ↦ (hcov z).choose_spec
  have hidx_eq : ∀ {z : zeroSetProj P S} {i : Fin k}, z ∈ V i → idx z = i := by
    intro z i hi
    by_contra hne
    exact Set.disjoint_left.1 (hV_disj hne) (hidx_mem z) hi
  have hidx_cont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro i
    have hpre : idx ⁻¹' {i} = V i := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h ▸ hidx_mem z, hidx_eq⟩
    rw [hpre]
    exact hV_open i
  have hs_inj : ∀ i (z : zeroSetProj P S), z ∈ V i → s i (projZeroProj P S z) = z := by
    intro i z hz
    obtain ⟨x, hx⟩ := (hs_range i).symm ▸ hz
    have hx_eq : x = projZeroProj P S z := by rw [← hx, hs_proj i x]
    rw [← hx_eq, hx]
  let e : zeroSetProj P S ≃ₜ S × Fin k :=
    { toFun := fun z ↦ (projZeroProj P S z, idx z)
      invFun := fun xi ↦ s xi.2 xi.1
      left_inv := fun z ↦ hs_inj (idx z) z (hidx_mem z)
      right_inv := fun ⟨x, i⟩ ↦ Prod.ext (hs_proj i x)
        (hidx_eq (z := s i x) ((hs_range i).symm ▸ ⟨x, rfl⟩))
      continuous_toFun := (continuous_projZeroProj P S).prodMk hidx_cont
      continuous_invFun := continuous_prod_of_discrete_right.2 fun i ↦ hs_cont i }
  exact ⟨k, V, s, e, hV_open, hV_disj, hW_union, hs_cont, hs_proj, hs_range, fun _ ↦ rfl⟩

/-- Local projective delineability on $S \cap U$ implies that every point of $S \cap U$ is evenly
covered by $p : Z_{\mathbb{RP}^1}(P, S) \to S$. -/
theorem isEvenlyCovered_projZeroProj_of_isProjDelineable {m : ℕ} {P : PolyMv m}
    {S U : Set (Fin m → ℝ)} (hU : IsOpen U) (hdel : IsProjDelineable P (S ∩ U))
    {s : S} (hs : s.1 ∈ U) :
    IsEvenlyCovered (projZeroProj P S) s (projZeroProj P S ⁻¹' {s}) := by
  classical
  let U_S : Set S := Subtype.val ⁻¹' U
  obtain ⟨k, V, sec, hV_open, hV_disj, hW_union, hsec_cont, hsec_proj, hsec_range, -⟩ :=
    local_covering_sheets_of_isProjDelineable hU hdel
  have hU_S : IsOpen U_S := hU.preimage continuous_subtype_val
  have hW_open : IsOpen (projZeroProj P S ⁻¹' U_S) :=
    hU_S.preimage (continuous_projZeroProj P S)
  have hcov : ∀ w : projZeroProj P S ⁻¹' U_S, ∃ i : Fin k, w.1 ∈ V i := fun w ↦
    mem_iUnion.1 (hW_union ▸ w.2)
  let idx : projZeroProj P S ⁻¹' U_S → Fin k := fun w ↦ (hcov w).choose
  have hidx_mem : ∀ w, w.1 ∈ V (idx w) := fun w ↦ (hcov w).choose_spec
  have hidx_eq : ∀ {w : projZeroProj P S ⁻¹' U_S} {i : Fin k}, w.1 ∈ V i → idx w = i := by
    intro w i hi
    by_contra hne
    exact Set.disjoint_left.1 (hV_disj hne) (hidx_mem w) hi
  have hidx_cont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro i
    have hpre : idx ⁻¹' {i} = Subtype.val ⁻¹' V i := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h ▸ hidx_mem w, hidx_eq⟩
    rw [hpre]
    exact (hV_open i).preimage continuous_subtype_val
  have hsec_in_W : ∀ i (x : U_S), sec i x ∈ projZeroProj P S ⁻¹' U_S := fun i x ↦ by
    rw [Set.mem_preimage, hsec_proj i x]; exact x.2
  have hsec_inj : ∀ i (w : projZeroProj P S ⁻¹' U_S),
      w.1 ∈ V i → sec i ⟨projZeroProj P S w.1, w.2⟩ = w.1 := by
    intro i w hw
    obtain ⟨x, hx⟩ := (hsec_range i).symm ▸ hw
    have hx_eq : x = ⟨projZeroProj P S w.1, w.2⟩ :=
      Subtype.ext (show x.1 = projZeroProj P S w.1 by rw [← hx, hsec_proj i x])
    rw [← hx_eq, hx]
  let H : projZeroProj P S ⁻¹' U_S ≃ₜ U_S × Fin k :=
    { toFun := fun w ↦ (⟨projZeroProj P S w.1, w.2⟩, idx w)
      invFun := fun xi ↦ ⟨sec xi.2 xi.1, hsec_in_W xi.2 xi.1⟩
      left_inv := fun w ↦ Subtype.ext (hsec_inj (idx w) w (hidx_mem w))
      right_inv := fun ⟨x, i⟩ ↦ by
        refine Prod.ext (Subtype.ext (hsec_proj i x)) ?_
        exact hidx_eq (w := ⟨sec i x, hsec_in_W i x⟩) ((hsec_range i).symm ▸ ⟨x, rfl⟩)
      continuous_toFun :=
        (((continuous_projZeroProj P S).comp continuous_subtype_val).subtype_mk _).prodMk hidx_cont
      continuous_invFun := continuous_prod_of_discrete_right.2 fun i ↦
        (hsec_cont i).subtype_mk _ }
  have heven : IsEvenlyCovered (projZeroProj P S) s (Fin k) :=
    ⟨inferInstance, U_S, hs, hU_S, hW_open, H, fun _ ↦ rfl⟩
  exact heven.to_isEvenlyCovered_preimage

/-- Under the hypotheses of Theorem `thrm:local`, the canonical projection
$p : Z_{\mathbb{RP}^1}(P, S) \to S$ is a covering map (`proj-del.tex:223-227`). -/
theorem isCoveringMap_projZeroProj {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {P : PolyMv m}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0)
    (hdiscr_ne : discrDeg P.natDegree P ≠ 0)
    (hdiscr_ord : ∀ x ∈ S, ∀ y ∈ S,
      (discrDeg P.natDegree P).orderAt x = (discrDeg P.natDegree P).orderAt y) :
    IsCoveringMap (projZeroProj P S) := by
  intro s
  obtain ⟨U, hU, hsU, -, -, hdel⟩ :=
    local_projDelineable hS hP_ne hdiscr_ne hdiscr_ord s.2
  exact isEvenlyCovered_projZeroProj_of_isProjDelineable hU hdel.isProjDelineable hsU

/-! ### Theorem `thrm:global` and Analyticity Remark (`proj-del.tex`, lines 219–233) -/

/-- Theorem `thrm:global` together with the analyticity remark (`proj-del.tex:219-233`):
over a simply connected $d$-dimensional analytic submanifold $S \subseteq \mathbb{R}^m$, if $P$
never nullifies on $S$ and $\mathrm{Disc}^{d_n}(P)$ is nonzero and order-invariant on $S$, then
$P$ is order-invariantly projectively delineable on $S$ by global root functions
$\theta_1, \dots, \theta_k : S \to \mathbb{RP}^1$ whose local chart expressions are intrinsically
analytic on $S$. -/
theorem global_projDelineable_analytic {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) [SimplyConnectedSpace S]
    {P : PolyMv m}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0)
    (hdiscr_ne : discrDeg P.natDegree P ≠ 0)
    (hdiscr_ord : ∀ x ∈ S, ∀ y ∈ S,
      (discrDeg P.natDegree P).orderAt x = (discrDeg P.natDegree P).orderAt y) :
    ∃ (k : ℕ) (θ : Fin k → S → RP1) (mult : Fin k → ℕ),
      (∀ i, Continuous (θ i)) ∧
      Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) ∧
      zeroSetProj P S = ⋃ i : Fin k, graphOn S (θ i) ∧
      (∀ i, 0 < mult i ∧ ∀ x : S, projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) = mult i) ∧
      (∀ i, ∀ x y : S, projOrderAt (homogenize P.natDegree P) x.1 (θ i x) =
        projOrderAt (homogenize P.natDegree P) y.1 (θ i y)) ∧
      ∀ s ∈ S, ∃ (U : Set (Fin m → ℝ)) (A : GL (Fin 2) ℝ),
        IsOpen U ∧ s ∈ U ∧ A.1.det = 1 ∧
        ∀ i : Fin k, ∃ r : (Fin m → ℝ) → ℝ,
          TauCeti.AnalyticOnSubmanifold d r (S ∩ U) ∧
          ∀ x : S, x.1 ∈ U → θ i x = phiA A (r x.1) := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isAnalyticSubmanifold hS
  have hp : IsCoveringMap (projZeroProj P S) :=
    isCoveringMap_projZeroProj hS hP_ne hdiscr_ne hdiscr_ord
  obtain ⟨s₀_val, hs₀⟩ := hS.nonempty
  let s₀ : S := ⟨s₀_val, hs₀⟩
  obtain ⟨U₀, -, hs₀U₀, -, -, k, θ₀, -, -, hθ₀_pw, hθ₀_zero, -, -⟩ :=
    local_projDelineable hS hP_ne hdiscr_ne hdiscr_ord hs₀
  have he₀_mem : ∀ i : Fin k, (s₀.1, θ₀ i ⟨s₀.1, hs₀, hs₀U₀⟩) ∈ zeroSetProj P S := fun i ↦ by
    have hmem : (s₀.1, θ₀ i ⟨s₀.1, hs₀, hs₀U₀⟩) ∈ zeroSetProj P (S ∩ U₀) := by
      rw [hθ₀_zero, mem_iUnion]
      exact ⟨i, ⟨hs₀, hs₀U₀⟩, rfl⟩
    exact ⟨hs₀, hmem.2⟩
  let e₀ : Fin k → zeroSetProj P S := fun i ↦ ⟨(s₀.1, θ₀ i ⟨s₀.1, hs₀, hs₀U₀⟩), he₀_mem i⟩
  have he₀_proj : ∀ i : Fin k, projZeroProj P S (e₀ i) = s₀ := fun _ ↦ Subtype.ext rfl
  have hlifts : ∀ i : Fin k,
      ∃ σ : C(S, zeroSetProj P S), σ s₀ = e₀ i ∧ projZeroProj P S ∘ σ = id := fun i ↦ by
    obtain ⟨σ, ⟨hσ0, hσp⟩, -⟩ :=
      hp.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
        (f := ContinuousMap.id S) (a₀ := s₀) (e₀ := e₀ i) (he₀_proj i)
    exact ⟨σ, hσ0, hσp⟩
  choose σ hσ_base hσ_proj using hlifts
  have hσ_fst : ∀ i (x : S), (σ i x).1.1 = x.1 := fun i x ↦ by
    have h := congrFun (hσ_proj i) x
    exact congrArg Subtype.val h
  let θ : Fin k → S → RP1 := fun i x ↦ (σ i x).1.2
  have hθ_cont : ∀ i, Continuous (θ i) := fun i ↦
    continuous_snd.comp (continuous_subtype_val.comp (σ i).continuous)
  have hθ_pw : Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) := by
    intro i j hij x hEq
    have hσ_eq_x : σ i x = σ j x :=
      Subtype.ext (Prod.ext ((hσ_fst i x).trans (hσ_fst j x).symm) hEq)
    have hσ_eq : (σ i : S → zeroSetProj P S) = σ j :=
      hp.eq_of_comp_eq (σ i).continuous (σ j).continuous
        ((hσ_proj i).trans (hσ_proj j).symm) x hσ_eq_x
    have h0 : e₀ i = e₀ j := by rw [← hσ_base i, ← hσ_base j, hσ_eq]
    exact hθ₀_pw hij ⟨s₀.1, hs₀, hs₀U₀⟩ (congrArg (fun z : zeroSetProj P S ↦ z.1.2) h0)
  have hθ_zero : zeroSetProj P S = ⋃ i : Fin k, graphOn S (θ i) := by
    ext ⟨x, q⟩
    simp only [mem_iUnion, mem_graphOn_iff]
    constructor
    · intro hz
      let e : zeroSetProj P S := ⟨(x, q), hz⟩
      let s₁ : S := ⟨x, hz.1⟩
      obtain ⟨τ, ⟨hτ_base, hτ_proj⟩, -⟩ :=
        hp.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
          (f := ContinuousMap.id S) (a₀ := s₁) (e₀ := e) (Subtype.ext rfl)
      have hτ0_fst : (τ s₀).1.1 = s₀.1 := congrArg Subtype.val (congrFun hτ_proj s₀)
      have hτ0_mem : (τ s₀).1 ∈ zeroSetProj P (S ∩ U₀) :=
        ⟨⟨(τ s₀).2.1, hτ0_fst.symm ▸ hs₀U₀⟩, (τ s₀).2.2⟩
      obtain ⟨i, hi_mem⟩ := mem_iUnion.1 (hθ₀_zero ▸ hτ0_mem)
      obtain ⟨_, hi⟩ := mem_graphOn_iff.1 hi_mem
      have hτ_eq_s₀ : τ s₀ = σ i s₀ := by
        rw [hσ_base i]
        refine Subtype.ext (Prod.ext hτ0_fst ?_)
        have hsub : (⟨(τ s₀).1.1, (τ s₀).2.1, hτ0_fst.symm ▸ hs₀U₀⟩ : ↥(S ∩ U₀)) =
            ⟨s₀.1, hs₀, hs₀U₀⟩ := Subtype.ext hτ0_fst
        simpa [e₀, hsub] using hi
      have hτ_eq : (τ : S → zeroSetProj P S) = σ i :=
        hp.eq_of_comp_eq τ.continuous (σ i).continuous
          (hτ_proj.trans (hσ_proj i).symm) s₀ hτ_eq_s₀
      have he_eq : e = σ i s₁ := by rw [← hτ_base, hτ_eq]
      exact ⟨i, hz.1, congrArg (fun z : zeroSetProj P S ↦ z.1.2) he_eq⟩
    · rintro ⟨i, hx, hq⟩
      have hmem := (σ i ⟨x, hx⟩).2
      have hfst := hσ_fst i ⟨x, hx⟩
      have heq : (x, q) = (σ i ⟨x, hx⟩).1 := Prod.ext hfst.symm hq
      exact heq.symm ▸ hmem
  have hlocal_match : ∀ s (hs : s ∈ S),
      ∃ (U : Set (Fin m → ℝ)) (A : GL (Fin 2) ℝ),
        IsOpen U ∧ s ∈ U ∧ A.1.det = 1 ∧
        ∀ i : Fin k,
          (∃ r : (Fin m → ℝ) → ℝ, TauCeti.AnalyticOnSubmanifold d r (S ∩ U) ∧
            ∀ x : S, x.1 ∈ U → θ i x = phiA A (r x.1)) ∧
          0 < projRootMultPoly P.natDegree (evalAt s P) (θ i ⟨s, hs⟩) ∧
          (∀ x : S, x.1 ∈ U →
            projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) =
              projRootMultPoly P.natDegree (evalAt s P) (θ i ⟨s, hs⟩)) ∧
          (∀ x : S, x.1 ∈ U →
            projOrderAt (homogenize P.natDegree P) x.1 (θ i x) =
              projOrderAt (homogenize P.natDegree P) s (θ i ⟨s, hs⟩)) := by
    intro s hs
    obtain ⟨U, A, ks, η, mult_s, hU, hsU, -, hN_conn, -, hAdet, hη_cont, hη_an, -, hN_zero,
      hN_mult, hN_ord⟩ := local_projDelineable_analytic hS hP_ne hdiscr_ne hdiscr_ord hs
    have : PreconnectedSpace ↥(S ∩ U) :=
      isPreconnected_iff_preconnectedSpace.1 hN_conn.isPreconnected
    refine ⟨U, A, hU, hsU, hAdet, fun i ↦ ?_⟩
    have hsi_mem : (s, θ i ⟨s, hs⟩) ∈ zeroSetProj P (S ∩ U) := by
      have hS_mem : (s, θ i ⟨s, hs⟩) ∈ zeroSetProj P S := by
        rw [hθ_zero, mem_iUnion]; exact ⟨i, hs, rfl⟩
      exact ⟨⟨hs, hsU⟩, hS_mem.2⟩
    obtain ⟨l, hl_mem⟩ := mem_iUnion.1 (hN_zero ▸ hsi_mem)
    obtain ⟨_, hl_eq⟩ := mem_graphOn_iff.1 hl_mem
    have hloc_mem : ∀ x : ↥(S ∩ U), (x.1, phiA A (η l x)) ∈ zeroSetProj P S := fun x ↦ by
      have hmem : (x.1, phiA A (η l x)) ∈ zeroSetProj P (S ∩ U) := by
        rw [hN_zero, mem_iUnion]; exact ⟨l, x.2, rfl⟩
      exact ⟨x.2.1, hmem.2⟩
    let g₁ : ↥(S ∩ U) → zeroSetProj P S := fun x ↦ σ i ⟨x.1, x.2.1⟩
    let g₂ : ↥(S ∩ U) → zeroSetProj P S := fun x ↦ ⟨(x.1, phiA A (η l x)), hloc_mem x⟩
    have hg₁_cont : Continuous g₁ :=
      (σ i).continuous.comp (continuous_subtype_val.subtype_mk fun x : ↥(S ∩ U) ↦ x.2.1)
    have hg₂_cont : Continuous g₂ :=
      (continuous_subtype_val.prodMk ((continuous_phiA A).comp (hη_cont l))).subtype_mk _
    have hg_comp : projZeroProj P S ∘ g₁ = projZeroProj P S ∘ g₂ := by
      funext x
      exact Subtype.ext (hσ_fst i ⟨x.1, x.2.1⟩)
    have hg_at_s : g₁ ⟨s, hs, hsU⟩ = g₂ ⟨s, hs, hsU⟩ :=
      Subtype.ext (Prod.ext (hσ_fst i ⟨s, hs⟩) hl_eq)
    have hg_eq : g₁ = g₂ :=
      hp.eq_of_comp_eq hg₁_cont hg₂_cont hg_comp ⟨s, hs, hsU⟩ hg_at_s
    have hθ_eq_loc : ∀ x : S, (hxU : x.1 ∈ U) → θ i x = phiA A (η l ⟨x.1, x.2, hxU⟩) :=
      fun x hxU ↦ congrArg (fun z : zeroSetProj P S ↦ z.1.2) (congrFun hg_eq ⟨x.1, x.2, hxU⟩)
    obtain ⟨r, hr_an, hr_eq⟩ := hη_an l
    refine ⟨⟨r, hr_an, fun x hxU ↦ by rw [hθ_eq_loc x hxU, hr_eq ⟨x.1, x.2, hxU⟩]⟩, ?_, ?_, ?_⟩
    · rw [hθ_eq_loc ⟨s, hs⟩ hsU, (hN_mult l).2 ⟨s, hs, hsU⟩]
      exact (hN_mult l).1
    · intro x hxU
      rw [hθ_eq_loc x hxU, hθ_eq_loc ⟨s, hs⟩ hsU, (hN_mult l).2 ⟨x.1, x.2, hxU⟩,
        (hN_mult l).2 ⟨s, hs, hsU⟩]
    · intro x hxU
      rw [hθ_eq_loc x hxU, hθ_eq_loc ⟨s, hs⟩ hsU]
      exact hN_ord l ⟨x.1, x.2, hxU⟩ ⟨s, hs, hsU⟩
  let mult : Fin k → ℕ := fun i ↦ projRootMultPoly P.natDegree (evalAt s₀.1 P) (θ i s₀)
  have hmult_lc : ∀ i, IsLocallyConstant
      (fun x : S ↦ projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x)) := fun i ↦ by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨U, _, hU, hsU, -, hloc⟩ := hlocal_match s.1 s.2
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hsU] with x hxU
    exact (hloc i).2.2.1 x hxU
  have hord_lc : ∀ i, IsLocallyConstant
      (fun x : S ↦ projOrderAt (homogenize P.natDegree P) x.1 (θ i x)) := fun i ↦ by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨U, _, hU, hsU, -, hloc⟩ := hlocal_match s.1 s.2
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hsU] with x hxU
    exact (hloc i).2.2.2 x hxU
  refine ⟨k, θ, mult, hθ_cont, hθ_pw, hθ_zero, fun i ↦ ⟨?_, fun x ↦ ?_⟩, fun i x y ↦ ?_,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, _, -, -, -, hloc⟩ := hlocal_match s₀.1 s₀.2
    exact (hloc i).2.1
  · exact congrFun ((hmult_lc i).eq_const s₀) x
  · rw [congrFun ((hord_lc i).eq_const s₀) x, congrFun ((hord_lc i).eq_const s₀) y]
    rfl
  · obtain ⟨U, A, hU, hsU, hAdet, hloc⟩ := hlocal_match s hs
    exact ⟨U, A, hU, hsU, hAdet, fun i ↦ (hloc i).1⟩

/-- Theorem `thrm:global` (`proj-del.tex:219-221`): under the hypotheses of Theorem `thrm:local`
and assuming $S$ is simply connected, $P$ is order-invariantly projectively delineable on $S$. -/
theorem global_projDelineable {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) [SimplyConnectedSpace S]
    {P : PolyMv m}
    (hP_ne : ∀ x ∈ S, evalAt x P ≠ 0)
    (hdiscr_ne : discrDeg P.natDegree P ≠ 0)
    (hdiscr_ord : ∀ x ∈ S, ∀ y ∈ S,
      (discrDeg P.natDegree P).orderAt x = (discrDeg P.natDegree P).orderAt y) :
    IsProjDelineableOrderInvariant P S := by
  obtain ⟨k, θ, mult, hcont, hpw, hzero, hmult, hord, -⟩ :=
    global_projDelineable_analytic hS hP_ne hdiscr_ne hdiscr_ord
  exact ⟨k, θ, mult, hcont, hpw, hzero, hmult, hord⟩

/-! ### Non-Vacuity Check for Theorem `thrm:global` -/

/-- Non-vacuity check: Theorem `thrm:global` applies directly to the hyperbola
$Q(x_1, x_2) = x_1 x_2 - 1$ over the simply connected 1-manifold $S = \mathbb{R}$ (where the
leading coefficient vanishes at $0$), yielding order-invariant projective delineability on
$\mathbb{R}$. -/
theorem global_projDelineable_example_hyperbola :
    let Q : PolyMv 1 := Polynomial.C (MvPolynomial.X 0) * Polynomial.X - 1
    IsProjDelineableOrderInvariant Q Set.univ := by
  intro Q
  have hS : TauCeti.IsAnalyticSubmanifold 1 (Set.univ : Set (Fin 1 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have : ContractibleSpace (Set.univ : Set (Fin 1 → ℝ)) :=
    convex_univ.contractibleSpace Set.univ_nonempty
  have : SimplyConnectedSpace (Set.univ : Set (Fin 1 → ℝ)) :=
    SimplyConnectedSpace.ofContractible _
  have hQ_ne : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), evalAt x Q ≠ 0 := fun x _ h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0
    simp [Q] at h
  have hQ_deg : Q.natDegree = 1 := by
    refine le_antisymm (natDegree_C_mul_X_sub_one_le_mv (MvPolynomial.X 0)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    have hc1 : Q.coeff 1 = MvPolynomial.X 0 := by simp [Q, Polynomial.coeff_one]
    rw [hc1]
    exact MvPolynomial.X_ne_zero 0
  have hdiscr : discrDeg Q.natDegree Q = 1 := by rw [hQ_deg, discrDeg_one]
  exact global_projDelineable hS hQ_ne (by rw [hdiscr]; exact one_ne_zero)
    (fun x _ y _ ↦ by rw [hdiscr, MvPolynomial.orderAt_one, MvPolynomial.orderAt_one])

end Papers.arxiv_2411_13300
