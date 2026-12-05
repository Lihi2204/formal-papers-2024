module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjun Liu, Ling Xia, Shasha Yan,
   "Quasihyperbolic metric and Gromov hyperbolic spaces I", arXiv:2409.12006,
   https://arxiv.org/abs/2409.12006. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12006.BoundaryRays

/-!
# Coherent Sequences of Quasihyperbolic $h$-Short Arcs Joining Distinct Boundary Points

This module formalizes Claim 3.2 and Theorem 1.4 (`\label{main}`, proved in Section 3.2) of
Hongjun Liu, Ling Xia, and Shasha Yan, *Quasihyperbolic metric and Gromov hyperbolic spaces I*
(`arXiv:2409.12006`), together with a non-vacuity instantiation on the real half-line
$(0, \infty) \subsetneq \mathbb{R}$:

- **Boundedness of Gromov products (`claim_3_2_gromovProduct_bounded`)**:
  if $\{x_i\} \in a$ and $\{y_i\} \in b$ represent distinct points $a \ne b$ of the Gromov
  boundary $\partial_\infty s$, then $\{(x_i \mid y_i)_z\}$ is bounded above.
- **Coherent Busemann line approximation (`QuasihyperbolicBusemannLine`,
  `exists_quasihyperbolicBusemannLine`)**: for any Gromov $\delta$-hyperbolic quasihyperbolic
  domain $s \subsetneq E$, distinct boundary points $a, b \in \partial_\infty s$ ($a \ne b$), and
  $h > 0$, there exists a sequence of quasihyperbolic $h$-short arcs
  $\alpha_i : x_i \curvearrowright y_i$ with $\{x_i\} \in a$ and $\{y_i\} \in b$, a point
  $s_1 \in \alpha_0$ with $k_s(x_i, s_1) \to \infty$ and $k_s(y_i, s_1) \to \infty$, and coherent
  length maps $f_{ij} : \alpha_i \to \alpha_j$ ($i \le j$) satisfying $f_{ii} = \mathrm{id}$,
  $f_{im} = f_{jm} \circ f_{ij}$ for $i \le j \le m$, and $k_s(f_{ij}(u), u) \le 12(\delta + h)$
  for all $u \in \alpha_i$.
- **Non-vacuity on $(0, \infty) \subsetneq \mathbb{R}$ (`nonvacuous_main_Ioi_zero`)**: explicit
  instantiation verifying that all hypotheses of Theorem 1.4 hold jointly on the open connected
  proper domain $(0, \infty) \subsetneq \mathbb{R}$ with $\delta = 0$ and $h = 1$.

## Main declarations

- `Papers.arxiv_2409_12006.claim_3_2_gromovProduct_bounded`: boundedness of $\{(x_i \mid y_i)_z\}$
  when $\{x_i\} \in a$, $\{y_i\} \in b$, and $a \ne b$ (Section 3.2, Claim 3.2).
- `Papers.arxiv_2409_12006.QuasihyperbolicBusemannLine`: package bundling the sequence
  $\bar{\alpha}$ of arcs $\alpha_i : x_i \curvearrowright y_i$, pivot $s_1 \in \alpha_0$, and
  coherent length maps $f_{ij}$ of Theorem 1.4.
- `Papers.arxiv_2409_12006.exists_quasihyperbolicBusemannLine`: main theorem establishing the
  existence of a `QuasihyperbolicBusemannLine` for any $a \ne b$ in $\partial_\infty s$ and
  $h > 0$ (Section 1 & Section 3.2, Theorem 1.4 `\label{main}`).
- `Papers.arxiv_2409_12006.nonvacuous_main_Ioi_zero`: concrete non-vacuity witness on
  $(0, \infty) \subsetneq \mathbb{R}$.

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 3.2, Claim 3.2 (lines 720–730): `claim_3_2_gromovProduct_bounded`.
- Section 1 & Section 3.2, Theorem 1.4 (`\label{main}`, lines 254–270 and 699–1137):
  `QuasihyperbolicBusemannLine`, `exists_quasihyperbolicBusemannLine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology

section Claim32

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty]

/-- **Claim 3.2 (Section 3.2, lines 720–730)**: if $\{x_i\} \in a$ and $\{y_i\} \in b$ represent
distinct points $a \ne b$ in the Gromov boundary $\partial_\infty s$, then the sequence of
Gromov products $\{(x_i \mid y_i)_z\}$ with respect to any basepoint $z \in s$ is bounded
above. -/
theorem claim_3_2_gromovProduct_bounded
    [Metric.IsGromovHyperbolic (QuasihyperbolicPoint s)]
    {o : QuasihyperbolicPoint s} {a b : Metric.GromovBoundary o} (hab : a ≠ b)
    (z : QuasihyperbolicPoint s)
    {x y : ℕ → QuasihyperbolicPoint s}
    (hx : Metric.IsGromovSeq o x) (hy : Metric.IsGromovSeq o y)
    (hxa : Metric.GromovBoundary.mk x hx = a)
    (hyb : Metric.GromovBoundary.mk y hy = b) :
    ∃ C : ℝ, ∀ i : ℕ, Metric.gromovProduct z (x i) (y i) ≤ C := by
  by_contra hunb
  push Not at hunb
  let step : ℕ → ℕ → ℕ := fun n prev ↦
    Classical.choose (hunb (max ((n + 1 : ℕ) : ℝ)
      ((Finset.range (prev + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ Metric.gromovProduct z (x k) (y k))))
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hunb (0 : ℝ))) step
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [φ]
    by_contra hle
    push Not at hle
    have hspec := Classical.choose_spec (hunb (max ((n + 1 : ℕ) : ℝ)
      ((Finset.range (φ n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ Metric.gromovProduct z (x k) (y k))))
    have hmem : step n (φ n) ∈ Finset.range (φ n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hsup : Metric.gromovProduct z (x (step n (φ n))) (y (step n (φ n))) ≤
        (Finset.range (φ n + 1)).sup' Finset.nonempty_range_add_one
          fun k ↦ Metric.gromovProduct z (x k) (y k) :=
      Finset.le_sup' (fun k ↦ Metric.gromovProduct z (x k) (y k)) hmem
    linarith [le_max_right ((n + 1 : ℕ) : ℝ)
      ((Finset.range (φ n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ Metric.gromovProduct z (x k) (y k))]
  have hφ_ge : ∀ n : ℕ, (n : ℝ) ≤ Metric.gromovProduct z (x (φ n)) (y (φ n)) := by
    intro n
    cases n with
    | zero =>
      simpa [φ] using (Classical.choose_spec (hunb (0 : ℝ))).le
    | succ n =>
      have hspec := Classical.choose_spec (hunb (max ((n + 1 : ℕ) : ℝ)
        ((Finset.range (φ n + 1)).sup' Finset.nonempty_range_add_one
          fun k ↦ Metric.gromovProduct z (x k) (y k))))
      exact (le_max_left _ _).trans hspec.le
  have hdiag : Tendsto (fun n : ℕ ↦ Metric.gromovProduct z (x (φ n)) (y (φ n))) atTop atTop :=
    tendsto_atTop_mono hφ_ge tendsto_natCast_atTop_atTop
  have hx_z : Metric.IsGromovSeq z x := hx.changeBasepoint z
  have hy_z : Metric.IsGromovSeq z y := hy.changeBasepoint z
  have hxφ_z : Metric.IsGromovSeq z (x ∘ φ) := hx_z.comp_tendsto hφ_strict.tendsto_atTop
  have hyφ_z : Metric.IsGromovSeq z (y ∘ φ) := hy_z.comp_tendsto hφ_strict.tendsto_atTop
  have hφ_equiv : Metric.GromovSeqEquiv z (x ∘ φ) (y ∘ φ) :=
    (gromovSeqEquiv_iff_tendsto_diag hxφ_z hyφ_z).mpr hdiag
  have hx_equiv_xφ : Metric.GromovSeqEquiv z x (x ∘ φ) := by
    intro M
    obtain ⟨K, hK⟩ := hx_z M
    exact ⟨K, fun m hm n hn ↦ hK m hm (φ n) (hn.trans (hφ_strict.id_le n))⟩
  have hyφ_equiv_y : Metric.GromovSeqEquiv z (y ∘ φ) y := by
    intro M
    obtain ⟨K, hK⟩ := hy_z M
    exact ⟨K, fun m hm n hn ↦ hK (φ m) (hm.trans (hφ_strict.id_le m)) n hn⟩
  have hxy_o : Metric.GromovSeqEquiv o x y :=
    ((hx_equiv_xφ.trans hφ_equiv).trans hyφ_equiv_y).changeBasepoint o
  exact hab (hxa.symm.trans (((Metric.GromovBoundary.mk_eq_mk_iff hx hy).mpr hxy_o).trans hyb))

end Claim32

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty]

/-- Package witnessing the coherent sequence of quasihyperbolic $h$-short arcs
$\alpha_i : x_i \curvearrowright y_i$ joining two distinct Gromov boundary points
$a, b \in \partial_\infty s$ (Section 1 & Section 3.2, Theorem 1.4 `\label{main}`). -/
structure QuasihyperbolicBusemannLine
    [Metric.IsGromovHyperbolic (QuasihyperbolicPoint s)]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s))
    (o : QuasihyperbolicPoint s) (a b : Metric.GromovBoundary o) (h : ℝ) where
  /-- Initial endpoints $x_i \in s$ of the arcs $\alpha_i$. -/
  startPt : ℕ → QuasihyperbolicPoint s
  /-- Terminal endpoints $y_i \in s$ of the arcs $\alpha_i$. -/
  endPt : ℕ → QuasihyperbolicPoint s
  /-- $\{x_i\}$ is a Gromov sequence in $(s, k_s)$. -/
  startPt_isGromovSeq : Metric.IsGromovSeq o startPt
  /-- $\{y_i\}$ is a Gromov sequence in $(s, k_s)$. -/
  endPt_isGromovSeq : Metric.IsGromovSeq o endPt
  /-- Membership $\{x_i\} \in a \in \partial_\infty s$. -/
  startPt_mem_boundary : Metric.GromovBoundary.mk startPt startPt_isGromovSeq = a
  /-- Membership $\{y_i\} \in b \in \partial_\infty s$. -/
  endPt_mem_boundary : Metric.GromovBoundary.mk endPt endPt_isGromovSeq = b
  /-- Sequence $\bar{\alpha}$ of quasihyperbolic arcs $\alpha_i : x_i \curvearrowright y_i$. -/
  arc : ∀ i : ℕ, QuasihyperbolicArc s (startPt i) (endPt i)
  /-- Theorem 1.4(1): each $\alpha_i$ is a quasihyperbolic $h$-short arc. -/
  arc_short : ∀ i : ℕ, IsQuasihyperbolicShortArc (arc i) h
  /-- Theorem 1.4(2), pivot point $s_1 \in \alpha_0$. -/
  pivot : (arc 0).carrier
  /-- Theorem 1.4(2a): $k_s(x_i, s_1) \to \infty$ as $i \to \infty$. -/
  tendsto_dist_start_pivot : Tendsto (fun i ↦ dist (startPt i) pivot.1) atTop atTop
  /-- Theorem 1.4(2b): $k_s(y_i, s_1) \to \infty$ as $i \to \infty$. -/
  tendsto_dist_end_pivot : Tendsto (fun i ↦ dist (endPt i) pivot.1) atTop atTop
  /-- Theorem 1.4(3), map family: length maps $f_{ij} : \alpha_i \to \alpha_j$ for $i \le j$. -/
  lengthMap : ∀ {i j : ℕ}, i ≤ j → (arc i).carrier → (arc j).carrier
  /-- Theorem 1.4(3a): each $f_{ij}$ is a length map. -/
  lengthMap_isLengthMap : ∀ {i j : ℕ} (hij : i ≤ j), IsLengthMap (arc i) (arc j) (lengthMap hij)
  /-- Theorem 1.4(3b): $f_{ii} = \mathrm{id}$. -/
  lengthMap_id : ∀ (i : ℕ) (u : (arc i).carrier), lengthMap le_rfl u = u
  /-- Theorem 1.4(3c): $f_{im} = f_{jm} \circ f_{ij}$ for $i \le j \le m$. -/
  lengthMap_comp :
    ∀ {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (u : (arc i).carrier),
      lengthMap (hij.trans hjm) u = lengthMap hjm (lengthMap hij u)
  /-- Theorem 1.4(4): $k_s(f_{ij}(u), u) \le 12(\delta + h)$ for all $u \in \alpha_i$ and
  $i \le j$. -/
  dist_lengthMap_le :
    ∀ {i j : ℕ} (hij : i ≤ j) (u : (arc i).carrier),
      dist (lengthMap hij u).1 u.1 ≤ 12 * (δ + h)

/-- Helper for Theorem 1.4, Case 1 (`u ∈ α_i''`, lines 928–1090): proves
$k_s(f_{ij}(u), u) \le 12\delta + 10h$ when $u$ lies in the terminal subarc
$\alpha_i'' = \alpha_i|_{[p_i, y_i]}$. -/
private lemma main_case1_bound
    {δ h : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s)) (hh : 0 < h)
    {z : QuasihyperbolicPoint s}
    {x y : ℕ → QuasihyperbolicPoint s}
    {α : ∀ i : ℕ, QuasihyperbolicArc s (x i) (y i)}
    {γ : ∀ i : ℕ, QuasihyperbolicArc s z (y i)}
    (hα_short : ∀ i : ℕ, IsQuasihyperbolicShortArc (α i) h)
    (hγ_short : ∀ i : ℕ, IsQuasihyperbolicShortArc (γ i) h)
    {g : ∀ {i j : ℕ}, i ≤ j → (γ i).carrier → (γ j).carrier}
    (hg_len : ∀ {i j : ℕ} (hij : i ≤ j), IsLengthMap (γ i) (γ j) (g hij))
    (hg_start : ∀ {i j : ℕ} (hij : i ≤ j), (g hij ⟨z, (γ i).start_mem_carrier⟩).1 = z)
    (hg_dist : ∀ {i j : ℕ} (hij : i ≤ j) (v : (γ i).carrier),
      dist (g hij v).1 v.1 ≤ 4 * δ + 2 * h)
    (hm1 : ∀ i j : ℕ,
      |Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j)| ≤ h)
    {cw cp cq : ℕ → ℝ}
    (hcw_le_cp : ∀ i : ℕ, cw i ≤ cp i)
    (hcp_le_len : ∀ i : ℕ, cp i ≤ (α i).length)
    (hα_tail : ∀ i : ℕ, (α i).length - cp i = Metric.gromovProduct (y i) z (x i))
    (hcq_le_len : ∀ i : ℕ, cq i ≤ (γ i).length)
    (hγ_tail : ∀ i : ℕ, (γ i).length - cq i = Metric.gromovProduct (y i) z (x i))
    (hcq_decomp : ∀ i : ℕ,
      cq i = Metric.gromovProduct z (x i) (y i) + ((γ i).length - dist z (y i)))
    (hγ_star_le : ∀ i : ℕ, (γ i).length - dist z (y i) ≤ h)
    (hα_star_le : ∀ i : ℕ, cp i - cw i ≤ h)
    {f : ∀ {i j : ℕ}, i ≤ j → (α i).carrier → (α j).carrier}
    (hf_coord : ∀ {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier),
      (α j).coord (f hij u) = cw j + ((α i).coord u - cw i))
    {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier) (hu : cp i ≤ (α i).coord u) :
    dist (f hij u).1 u.1 ≤ 12 * δ + 10 * h := by
  have hgp_y_le_γ : ∀ k : ℕ, Metric.gromovProduct (y k) z (x k) ≤ (γ k).length := fun k ↦ by
    have h1 : Metric.gromovProduct (y k) z (x k) ≤ dist (y k) z :=
      Metric.gromovProduct_le_dist_left (y k) z (x k)
    rw [dist_comm] at h1
    exact h1.trans (γ k).dist_endpoints_le_length
  have hgp_y_le_α : ∀ k : ℕ, Metric.gromovProduct (y k) z (x k) ≤ (α k).length := fun k ↦ by
    have h1 : Metric.gromovProduct (y k) z (x k) ≤ dist (y k) (x k) :=
      Metric.gromovProduct_le_dist_right (y k) z (x k)
    rw [dist_comm] at h1
    exact h1.trans (α k).dist_endpoints_le_length
  let φ_coord : ∀ k : ℕ, (α k).carrier → ℝ := fun k w ↦
    (γ k).length - ((α k).length - (α k).coord w)
  have hφ_mem : ∀ (k : ℕ) (w : (α k).carrier), cp k ≤ (α k).coord w →
      φ_coord k w ∈ Icc 0 (γ k).length := by
    intro k w hw
    have h1 : (α k).length - (α k).coord w ≤ Metric.gromovProduct (y k) z (x k) := by
      linarith [hα_tail k]
    dsimp [φ_coord]
    refine ⟨?_, ?_⟩
    · linarith [hgp_y_le_γ k]
    · linarith [(α k).coord_le_length w]
  let φ : ∀ (k : ℕ) (w : (α k).carrier), cp k ≤ (α k).coord w → (γ k).carrier :=
    fun k w hw ↦ (γ k).pointAt (φ_coord k w) (hφ_mem k w hw)
  have hφ_dist : ∀ (k : ℕ) (w : (α k).carrier) (hw : cp k ≤ (α k).coord w),
      dist (φ k w hw).1 w.1 ≤ 4 * δ + 2 * h := by
    intro k w hw
    let w_rev : (α k).reverse.carrier := ⟨w.1, ((α k).mem_carrier_reverse_iff w.1).mpr w.2⟩
    let v_rev : (γ k).reverse.carrier :=
      ⟨(φ k w hw).1, ((γ k).mem_carrier_reverse_iff _).mpr (φ k w hw).2⟩
    have hcoord_rev : (α k).reverse.coord w_rev = (γ k).reverse.coord v_rev := by
      rw [(α k).coord_reverse w, (γ k).coord_reverse (φ k w hw)]
      dsimp [φ, φ_coord]
      rw [(γ k).coord_pointAt]
      ring
    have hyw_le : dist (y k) w.1 ≤ Metric.gromovProduct (y k) (x k) z := by
      rw [Metric.gromovProduct_comm]
      have h1 :
          dist (y k) w.1 ≤
            (α k).reverse.subarcLength ⟨y k, (α k).reverse.start_mem_carrier⟩ w_rev :=
        (α k).reverse.dist_le_subarcLength ⟨y k, (α k).reverse.start_mem_carrier⟩ w_rev
      rw [(α k).reverse.subarcLength_start_left, (α k).coord_reverse w] at h1
      linarith [hα_tail k]
    exact shortArc_equalCoord_dist_le hδ (hα_short k).reverse (hγ_short k).reverse
      w_rev v_rev hcoord_rev hyw_le
  have hcp_nonneg : ∀ k : ℕ, 0 ≤ cp k := fun k ↦ by
    linarith [hα_tail k, hgp_y_le_α k]
  let pj : (α j).carrier :=
    (α j).pointAt (cp j) (mem_Icc.mpr ⟨hcp_nonneg j, hcp_le_len j⟩)
  let qj : (γ j).carrier :=
    (γ j).pointAt (cq j)
      (mem_Icc.mpr ⟨by linarith [hcq_decomp j, Metric.gromovProduct_nonneg z (x j) (y j),
        (γ j).dist_endpoints_le_length], hcq_le_len j⟩)
  have hpj_coord : cp j ≤ (α j).coord pj := by
    dsimp [pj]; rw [(α j).coord_pointAt]
  have hφ_pj : (φ j pj hpj_coord).1 = qj.1 := by
    apply QuasihyperbolicPoint.ext
    dsimp [φ, φ_coord, pj, qj]
    rw [(α j).coord_pointAt]
    congr 1
    linarith [hα_tail j, hγ_tail j]
  have hpj_qj : dist pj.1 qj.1 ≤ 4 * δ + 2 * h := by
    rw [dist_comm, ← hφ_pj]
    exact hφ_dist j pj hpj_coord
  let φu : (γ i).carrier := φ i u hu
  have hφu_u : dist φu.1 u.1 ≤ 4 * δ + 2 * h := hφ_dist i u hu
  let vj : (γ j).carrier := g hij φu
  have hvj_φu : dist vj.1 φu.1 ≤ 4 * δ + 2 * h := hg_dist hij φu
  have hvj_coord : (γ j).coord vj =
      Metric.gromovProduct z (x i) (y i) + ((γ i).length - dist z (y i)) +
        ((α i).coord u - cp i) := by
    have hφu_coord : (γ i).coord φu = (γ i).length - ((α i).length - (α i).coord u) :=
      (γ i).coord_pointAt _ _
    rw [(hg_len hij).coord_eq_of_map_start (hg_start hij) φu, hφu_coord]
    linarith [hα_tail i, hγ_tail i, hcq_decomp i]
  by_cases hsub1 : cq j ≤ (γ j).coord vj
  · -- Subcase 1.1: `g_{ij}(φ_i(u)) ∈ γ_j''`
    let sw : ℝ := (γ j).coord vj - cq j
    have hsw_nonneg : 0 ≤ sw := sub_nonneg.mpr hsub1
    have hcp_sw_mem : cp j + sw ∈ Icc 0 (α j).length := by
      refine ⟨by linarith [hcp_nonneg j, hsw_nonneg], ?_⟩
      have h1 : (γ j).coord vj ≤ (γ j).length := (γ j).coord_le_length vj
      dsimp [sw]
      linarith [hα_tail j, hγ_tail j]
    let w_pt : (α j).carrier := (α j).pointAt (cp j + sw) hcp_sw_mem
    have hφ_w : φ j w_pt (by dsimp [w_pt]; rw [(α j).coord_pointAt]; linarith) = vj := by
      apply Subtype.ext
      apply QuasihyperbolicPoint.ext
      dsimp [φ, φ_coord, w_pt, sw]
      rw [(α j).coord_pointAt]
      have h1 : (γ j).length - ((α j).length - (cp j + ((γ j).coord vj - cq j))) =
          (γ j).coord vj := by
        linarith [hα_tail j, hγ_tail j]
      rw [h1]
      exact (γ j).param_coord vj
    have hvj_w : dist vj.1 w_pt.1 ≤ 4 * δ + 2 * h := by
      rw [← hφ_w]
      exact hφ_dist j w_pt (by dsimp [w_pt]; rw [(α j).coord_pointAt]; linarith)
    have hu_w : dist u.1 w_pt.1 ≤ 12 * δ + 6 * h := by
      linarith [dist_triangle u.1 φu.1 w_pt.1, dist_triangle φu.1 vj.1 w_pt.1,
        dist_comm u.1 φu.1, dist_comm φu.1 vj.1, hφu_u, hvj_φu, hvj_w]
    have hw_f : dist w_pt.1 (f hij u).1 ≤ 3 * h := by
      have h1 : dist w_pt.1 (f hij u).1 ≤ (α j).subarcLength w_pt (f hij u) :=
        (α j).dist_le_subarcLength w_pt (f hij u)
      have hw_pt_coord : (α j).coord w_pt = cp j + ((γ j).coord vj - cq j) :=
        (α j).coord_pointAt _ _
      rw [(α j).subarcLength_def, hf_coord hij u, hw_pt_coord, hvj_coord, hcq_decomp j] at h1
      have hdiff :
          cw j + ((α i).coord u - cw i) -
            (cp j + (Metric.gromovProduct z (x i) (y i) + ((γ i).length - dist z (y i)) +
              ((α i).coord u - cp i) -
              (Metric.gromovProduct z (x j) (y j) + ((γ j).length - dist z (y j))))) =
          (cp i - cw i) - (cp j - cw j) +
            (Metric.gromovProduct z (x j) (y j) - Metric.gromovProduct z (x i) (y i)) +
            (((γ j).length - dist z (y j)) - ((γ i).length - dist z (y i))) := by ring
      rw [hdiff] at h1
      have ha1 : 0 ≤ cp i - cw i := sub_nonneg.mpr (hcw_le_cp i)
      have ha2 : 0 ≤ cp j - cw j := sub_nonneg.mpr (hcw_le_cp j)
      have hg1 : 0 ≤ (γ i).length - dist z (y i) :=
        sub_nonneg.mpr (γ i).dist_endpoints_le_length
      have hg2 : 0 ≤ (γ j).length - dist z (y j) :=
        sub_nonneg.mpr (γ j).dist_endpoints_le_length
      have hgp_abs :
          |Metric.gromovProduct z (x j) (y j) - Metric.gromovProduct z (x i) (y i)| ≤ h := by
        rw [abs_sub_comm]; exact hm1 i j
      rw [abs_le] at hgp_abs
      refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;>
        linarith [hα_star_le i, hα_star_le j, hγ_star_le i, hγ_star_le j]
    linarith [dist_triangle (f hij u).1 w_pt.1 u.1,
      dist_comm (f hij u).1 w_pt.1, dist_comm w_pt.1 u.1, hw_f, hu_w]
  · -- Subcase 1.2: `g_{ij}(φ_i(u)) ∉ γ_j''`
    push Not at hsub1
    have hγ_seg_sum : (γ j).subarcLength vj qj + ((α i).coord u - cp i) ≤ 2 * h := by
      rw [(γ j).subarcLength_def]
      dsimp [qj]
      rw [(γ j).coord_pointAt, abs_of_pos (sub_pos.mpr hsub1), hvj_coord, hcq_decomp j]
      have hgp_abs :
          |Metric.gromovProduct z (x j) (y j) - Metric.gromovProduct z (x i) (y i)| ≤ h := by
        rw [abs_sub_comm]; exact hm1 i j
      have hg1 : 0 ≤ (γ i).length - dist z (y i) :=
        sub_nonneg.mpr (γ i).dist_endpoints_le_length
      rw [abs_le] at hgp_abs
      linarith [hγ_star_le j]
    have hf_pj : dist (f hij u).1 pj.1 ≤ ((α i).coord u - cp i) + 2 * h := by
      have h1 : dist (f hij u).1 pj.1 ≤ (α j).subarcLength (f hij u) pj :=
        (α j).dist_le_subarcLength (f hij u) pj
      have hpj_c : (α j).coord pj = cp j := (α j).coord_pointAt _ _
      rw [(α j).subarcLength_def, hf_coord hij u, hpj_c] at h1
      have ha1 : 0 ≤ cp i - cw i := sub_nonneg.mpr (hcw_le_cp i)
      have ha2 : 0 ≤ cp j - cw j := sub_nonneg.mpr (hcw_le_cp j)
      have hu_ge : 0 ≤ (α i).coord u - cp i := sub_nonneg.mpr hu
      refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hα_star_le i, hα_star_le j]
    have hqj_φu : dist qj.1 φu.1 ≤ (γ j).subarcLength vj qj + (4 * δ + 2 * h) := by
      calc dist qj.1 φu.1
          ≤ dist qj.1 vj.1 + dist vj.1 φu.1 := dist_triangle _ _ _
        _ ≤ (γ j).subarcLength qj vj + (4 * δ + 2 * h) :=
            add_le_add ((γ j).dist_le_subarcLength qj vj) hvj_φu
        _ = (γ j).subarcLength vj qj + (4 * δ + 2 * h) := by rw [(γ j).subarcLength_comm]
    linarith [dist_triangle (f hij u).1 pj.1 u.1, dist_triangle pj.1 qj.1 u.1,
      dist_triangle qj.1 φu.1 u.1, hf_pj, hpj_qj, hqj_φu, hφu_u, hγ_seg_sum]

/-- Helper for Theorem 1.4, Case 2 (`u ∈ α_i'`, lines 1094–1104): proves
$k_s(f_{ij}(u), u) \le 12\delta + 10h$ when $u$ lies in the initial subarc
$\alpha_i' = \alpha_i|_{[x_i, w_i]}$. -/
private lemma main_case2_bound
    {δ h : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s)) (hh : 0 < h)
    {z : QuasihyperbolicPoint s}
    {x y : ℕ → QuasihyperbolicPoint s}
    {α : ∀ i : ℕ, QuasihyperbolicArc s (x i) (y i)}
    {β : ∀ i : ℕ, QuasihyperbolicArc s z (x i)}
    (hα_short : ∀ i : ℕ, IsQuasihyperbolicShortArc (α i) h)
    (hβ_short : ∀ i : ℕ, IsQuasihyperbolicShortArc (β i) h)
    {h_map : ∀ {i j : ℕ}, i ≤ j → (β i).carrier → (β j).carrier}
    (hh_len : ∀ {i j : ℕ} (hij : i ≤ j), IsLengthMap (β i) (β j) (h_map hij))
    (hh_start : ∀ {i j : ℕ} (hij : i ≤ j), (h_map hij ⟨z, (β i).start_mem_carrier⟩).1 = z)
    (hh_dist : ∀ {i j : ℕ} (hij : i ≤ j) (t : (β i).carrier),
      dist (h_map hij t).1 t.1 ≤ 4 * δ + 2 * h)
    (hm1 : ∀ i j : ℕ,
      |Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j)| ≤ h)
    {cw cs' : ℕ → ℝ}
    (hcw_eq : ∀ i : ℕ, cw i = Metric.gromovProduct (x i) z (y i))
    (hcw_le_len : ∀ i : ℕ, cw i ≤ (α i).length)
    (hcs'_le_len : ∀ i : ℕ, cs' i ≤ (β i).length)
    (hβ_tail : ∀ i : ℕ, (β i).length - cs' i = Metric.gromovProduct (x i) z (y i))
    (hcs'_decomp : ∀ i : ℕ,
      cs' i = Metric.gromovProduct z (x i) (y i) + ((β i).length - dist z (x i)))
    (hβ_star_le : ∀ i : ℕ, (β i).length - dist z (x i) ≤ h)
    {f : ∀ {i j : ℕ}, i ≤ j → (α i).carrier → (α j).carrier}
    (hf_coord : ∀ {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier),
      (α j).coord (f hij u) = cw j + ((α i).coord u - cw i))
    {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier) (hu : (α i).coord u ≤ cw i) :
    dist (f hij u).1 u.1 ≤ 12 * δ + 10 * h := by
  have hgp_x_le_β : ∀ k : ℕ, Metric.gromovProduct (x k) z (y k) ≤ (β k).length := fun k ↦ by
    have h1 : Metric.gromovProduct (x k) z (y k) ≤ dist (x k) z :=
      Metric.gromovProduct_le_dist_left (x k) z (y k)
    rw [dist_comm] at h1
    exact h1.trans (β k).dist_endpoints_le_length
  let ψ_coord : ∀ k : ℕ, (α k).carrier → ℝ := fun k w ↦
    (β k).length - (α k).coord w
  have hψ_mem : ∀ (k : ℕ) (w : (α k).carrier), (α k).coord w ≤ cw k →
      ψ_coord k w ∈ Icc 0 (β k).length := by
    intro k w hw
    have h1 : (α k).coord w ≤ Metric.gromovProduct (x k) z (y k) := hcw_eq k ▸ hw
    dsimp [ψ_coord]
    exact ⟨by linarith [hgp_x_le_β k], sub_le_self _ ((α k).coord_nonneg w)⟩
  let ψ : ∀ (k : ℕ) (w : (α k).carrier), (α k).coord w ≤ cw k → (β k).carrier :=
    fun k w hw ↦ (β k).pointAt (ψ_coord k w) (hψ_mem k w hw)
  have hψ_dist : ∀ (k : ℕ) (w : (α k).carrier) (hw : (α k).coord w ≤ cw k),
      dist (ψ k w hw).1 w.1 ≤ 4 * δ + 2 * h := by
    intro k w hw
    let v_rev : (β k).reverse.carrier :=
      ⟨(ψ k w hw).1, ((β k).mem_carrier_reverse_iff _).mpr (ψ k w hw).2⟩
    have hcoord_rev : (α k).coord w = (β k).reverse.coord v_rev := by
      rw [(β k).coord_reverse (ψ k w hw)]
      dsimp [ψ, ψ_coord]
      rw [(β k).coord_pointAt]
      ring
    have hxw_le : dist (x k) w.1 ≤ Metric.gromovProduct (x k) (y k) z := by
      rw [Metric.gromovProduct_comm]
      have h1 : dist (x k) w.1 ≤ (α k).subarcLength ⟨x k, (α k).start_mem_carrier⟩ w :=
        (α k).dist_le_subarcLength ⟨x k, (α k).start_mem_carrier⟩ w
      rw [(α k).subarcLength_start_left] at h1
      exact h1.trans (hcw_eq k ▸ hw)
    exact shortArc_equalCoord_dist_le hδ (hα_short k) (hβ_short k).reverse
      w v_rev hcoord_rev hxw_le
  let wj : (α j).carrier :=
    (α j).pointAt (cw j)
      (mem_Icc.mpr ⟨hcw_eq j ▸ Metric.gromovProduct_nonneg (x := x j) (y := z) (z := y j),
        hcw_le_len j⟩)
  let sj' : (β j).carrier :=
    (β j).pointAt (cs' j)
      (mem_Icc.mpr ⟨by linarith [hcs'_decomp j, Metric.gromovProduct_nonneg z (x j) (y j),
        (β j).dist_endpoints_le_length], hcs'_le_len j⟩)
  have hwj_coord : (α j).coord wj ≤ cw j := by
    dsimp [wj]; rw [(α j).coord_pointAt]
  have hψ_wj : (ψ j wj hwj_coord).1 = sj'.1 := by
    apply QuasihyperbolicPoint.ext
    dsimp [ψ, ψ_coord, wj, sj']
    rw [(α j).coord_pointAt]
    congr 1
    linarith [hcw_eq j, hβ_tail j]
  have hwj_sj' : dist wj.1 sj'.1 ≤ 4 * δ + 2 * h := by
    rw [dist_comm, ← hψ_wj]
    exact hψ_dist j wj hwj_coord
  let ψu : (β i).carrier := ψ i u hu
  have hψu_u : dist ψu.1 u.1 ≤ 4 * δ + 2 * h := hψ_dist i u hu
  let tj : (β j).carrier := h_map hij ψu
  have htj_ψu : dist tj.1 ψu.1 ≤ 4 * δ + 2 * h := hh_dist hij ψu
  have htj_coord : (β j).coord tj =
      Metric.gromovProduct z (x i) (y i) + ((β i).length - dist z (x i)) +
        (cw i - (α i).coord u) := by
    have hψu_coord : (β i).coord ψu = (β i).length - (α i).coord u :=
      (β i).coord_pointAt _ _
    rw [(hh_len hij).coord_eq_of_map_start (hh_start hij) ψu, hψu_coord]
    linarith [hcw_eq i, hβ_tail i, hcs'_decomp i]
  by_cases hsub2 : cs' j ≤ (β j).coord tj
  · -- Subcase 2.1: `h_{ij}(ψ_i(u)) ∈ β_j''`
    let sw : ℝ := (β j).coord tj - cs' j
    have hsw_nonneg : 0 ≤ sw := sub_nonneg.mpr hsub2
    have hcw_sw_mem : cw j - sw ∈ Icc 0 (α j).length := by
      have h1 : (β j).coord tj ≤ (β j).length := (β j).coord_le_length tj
      refine ⟨by dsimp [sw]; linarith [hcw_eq j, hβ_tail j], ?_⟩
      linarith [hcw_le_len j]
    let w_pt : (α j).carrier := (α j).pointAt (cw j - sw) hcw_sw_mem
    have hψ_w : ψ j w_pt (by dsimp [w_pt]; rw [(α j).coord_pointAt]; linarith) = tj := by
      apply Subtype.ext
      apply QuasihyperbolicPoint.ext
      dsimp [ψ, ψ_coord, w_pt, sw]
      rw [(α j).coord_pointAt]
      have h1 : (β j).length - (cw j - ((β j).coord tj - cs' j)) = (β j).coord tj := by
        linarith [hcw_eq j, hβ_tail j]
      rw [h1]
      exact (β j).param_coord tj
    have htj_w : dist tj.1 w_pt.1 ≤ 4 * δ + 2 * h := by
      rw [← hψ_w]
      exact hψ_dist j w_pt (by dsimp [w_pt]; rw [(α j).coord_pointAt]; linarith)
    have hu_w : dist u.1 w_pt.1 ≤ 12 * δ + 6 * h := by
      linarith [dist_triangle u.1 ψu.1 w_pt.1, dist_triangle ψu.1 tj.1 w_pt.1,
        dist_comm u.1 ψu.1, dist_comm ψu.1 tj.1, hψu_u, htj_ψu, htj_w]
    have hw_f : dist w_pt.1 (f hij u).1 ≤ 2 * h := by
      have h1 : dist w_pt.1 (f hij u).1 ≤ (α j).subarcLength w_pt (f hij u) :=
        (α j).dist_le_subarcLength w_pt (f hij u)
      have hw_pt_coord : (α j).coord w_pt = cw j - ((β j).coord tj - cs' j) :=
        (α j).coord_pointAt _ _
      rw [(α j).subarcLength_def, hf_coord hij u, hw_pt_coord, htj_coord, hcs'_decomp j] at h1
      have hdiff :
          cw j + ((α i).coord u - cw i) -
            (cw j - (Metric.gromovProduct z (x i) (y i) + ((β i).length - dist z (x i)) +
              (cw i - (α i).coord u) -
              (Metric.gromovProduct z (x j) (y j) + ((β j).length - dist z (x j))))) =
          (Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j)) +
            (((β i).length - dist z (x i)) - ((β j).length - dist z (x j))) := by ring
      rw [hdiff] at h1
      have hb1 : 0 ≤ (β i).length - dist z (x i) :=
        sub_nonneg.mpr (β i).dist_endpoints_le_length
      have hb2 : 0 ≤ (β j).length - dist z (x j) :=
        sub_nonneg.mpr (β j).dist_endpoints_le_length
      have hgp_abs :
          |Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j)| ≤ h :=
        hm1 i j
      rw [abs_le] at hgp_abs
      refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hβ_star_le i, hβ_star_le j]
    linarith [dist_triangle (f hij u).1 w_pt.1 u.1,
      dist_comm (f hij u).1 w_pt.1, dist_comm w_pt.1 u.1, hw_f, hu_w]
  · -- Subcase 2.2: `h_{ij}(ψ_i(u)) ∉ β_j''`
    push Not at hsub2
    have hβ_seg_sum : (β j).subarcLength tj sj' + (cw i - (α i).coord u) ≤ 2 * h := by
      rw [(β j).subarcLength_def]
      dsimp [sj']
      rw [(β j).coord_pointAt, abs_of_pos (sub_pos.mpr hsub2), htj_coord, hcs'_decomp j]
      have hgp_abs :
          |Metric.gromovProduct z (x j) (y j) - Metric.gromovProduct z (x i) (y i)| ≤ h := by
        rw [abs_sub_comm]; exact hm1 i j
      have hb1 : 0 ≤ (β i).length - dist z (x i) :=
        sub_nonneg.mpr (β i).dist_endpoints_le_length
      rw [abs_le] at hgp_abs
      linarith [hβ_star_le j]
    have hf_wj : dist (f hij u).1 wj.1 ≤ cw i - (α i).coord u := by
      have h1 : dist (f hij u).1 wj.1 ≤ (α j).subarcLength (f hij u) wj :=
        (α j).dist_le_subarcLength (f hij u) wj
      have hwj_c : (α j).coord wj = cw j := (α j).coord_pointAt _ _
      rw [(α j).subarcLength_def, hf_coord hij u, hwj_c] at h1
      have hu_le : 0 ≤ cw i - (α i).coord u := sub_nonneg.mpr hu
      refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
    have hsj'_ψu : dist sj'.1 ψu.1 ≤ (β j).subarcLength tj sj' + (4 * δ + 2 * h) := by
      calc dist sj'.1 ψu.1
          ≤ dist sj'.1 tj.1 + dist tj.1 ψu.1 := dist_triangle _ _ _
        _ ≤ (β j).subarcLength sj' tj + (4 * δ + 2 * h) :=
            add_le_add ((β j).dist_le_subarcLength sj' tj) htj_ψu
        _ = (β j).subarcLength tj sj' + (4 * δ + 2 * h) := by rw [(β j).subarcLength_comm]
    linarith [dist_triangle (f hij u).1 wj.1 u.1, dist_triangle wj.1 sj'.1 u.1,
      dist_triangle sj'.1 ψu.1 u.1, hf_wj, hwj_sj', hsj'_ψu, hψu_u, hβ_seg_sum]

/-- **Theorem 1.4 (`\label{main}`, proved in Section 3.2)**: let $s \subsetneq E$ be a
Gromov $\delta$-hyperbolic quasihyperbolic domain, $a, b \in \partial_\infty s$ with $a \ne b$,
and $h > 0$. Then there exists a sequence $\bar{\alpha}$ of quasihyperbolic $h$-short arcs
$\alpha_i : x_i \curvearrowright y_i$ with $\{x_i\} \in a$ and $\{y_i\} \in b$, a point
$s_1 \in \alpha_0$ with $k_s(x_i, s_1) \to \infty$ and $k_s(y_i, s_1) \to \infty$, and coherent
length maps $f_{ij} : \alpha_i \to \alpha_j$ ($i \le j$) satisfying $f_{ii} = \mathrm{id}$,
$f_{im} = f_{jm} \circ f_{ij}$, and $k_s(f_{ij}(u), u) \le 12(\delta + h)$ for all
$u \in \alpha_i$. -/
theorem exists_quasihyperbolicBusemannLine
    [Metric.IsGromovHyperbolic (QuasihyperbolicPoint s)]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ (QuasihyperbolicPoint s))
    (o : QuasihyperbolicPoint s) {a b : Metric.GromovBoundary o} (hab : a ≠ b)
    {h : ℝ} (hh : 0 < h) :
    Nonempty (QuasihyperbolicBusemannLine hδ o a b h) := by
  let z : QuasihyperbolicPoint s := o
  obtain ⟨Rx⟩ := exists_quasihyperbolicBoundaryRay hδ z o a hh
  obtain ⟨Ry⟩ := exists_quasihyperbolicBoundaryRay hδ z o b hh
  obtain ⟨C, hC⟩ := claim_3_2_gromovProduct_bounded hab z
    Rx.endPt_isGromovSeq Ry.endPt_isGromovSeq Rx.endPt_mem_boundary Ry.endPt_mem_boundary
  let rSeq : ℕ → ℝ := fun k ↦ Metric.gromovProduct z (Rx.endPt k) (Ry.endPt k)
  have hr_mem : ∀ k : ℕ, rSeq k ∈ Icc 0 (max 0 C) := fun k ↦
    ⟨Metric.gromovProduct_nonneg (x := z) (y := Rx.endPt k) (z := Ry.endPt k),
     (hC k).trans (le_max_right 0 C)⟩
  obtain ⟨L, _, ψ, hψ_mono, hψ_tendsto⟩ := isCompact_Icc.tendsto_subseq hr_mem
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hψ_tendsto (h / 2) (half_pos hh)
  have hψ_close : ∀ {k₁ k₂ : ℕ}, K₀ ≤ k₁ → K₀ ≤ k₂ →
      |rSeq (ψ k₁) - rSeq (ψ k₂)| ≤ h := by
    intro k₁ k₂ hk₁ hk₂
    have d1 : |rSeq (ψ k₁) - L| < h / 2 := Real.dist_eq _ _ ▸ hK₀ k₁ hk₁
    have d2 : |rSeq (ψ k₂) - L| < h / 2 := Real.dist_eq _ _ ▸ hK₀ k₂ hk₂
    rw [abs_lt] at d1 d2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hβ_tendsto_ψ : Tendsto (fun k ↦ (Rx.arc (ψ k)).length) atTop atTop :=
    Rx.length_tendsto.comp hψ_mono.tendsto_atTop
  have hγ_tendsto_ψ : Tendsto (fun k ↦ (Ry.arc (ψ k)).length) atTop atTop :=
    Ry.length_tendsto.comp hψ_mono.tendsto_atTop
  let idx : ℕ → ℕ := Nat.rec K₀ fun _ prev ↦
    max (prev + 1)
      (max (Classical.choose
              (tendsto_atTop_atTop.mp hβ_tendsto_ψ ((Rx.arc (ψ prev)).length + 3 * h)))
           (Classical.choose
              (tendsto_atTop_atTop.mp hγ_tendsto_ψ ((Ry.arc (ψ prev)).length + 3 * h))))
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun i ↦ by
    dsimp [idx]
    exact lt_of_lt_of_le (Nat.lt_succ_self (idx i)) (le_max_left _ _)
  have hidx_ge_K₀ : ∀ i : ℕ, K₀ ≤ idx i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (hidx_strict.monotone (Nat.le_succ i))
  let σ : ℕ → ℕ := ψ ∘ idx
  have hσ_strict : StrictMono σ := hψ_mono.comp hidx_strict
  have hm1 : ∀ i j : ℕ, |rSeq (σ i) - rSeq (σ j)| ≤ h := fun i j ↦
    hψ_close (hidx_ge_K₀ i) (hidx_ge_K₀ j)
  have hm2_β : ∀ i : ℕ, (Rx.arc (σ i)).length + 3 * h ≤ (Rx.arc (σ (i + 1))).length := by
    intro i
    have h1 := Classical.choose_spec
      (tendsto_atTop_atTop.mp hβ_tendsto_ψ ((Rx.arc (ψ (idx i))).length + 3 * h))
      (idx (i + 1)) ((le_max_left _ _).trans (le_max_right _ _))
    exact h1
  have hm2_γ : ∀ i : ℕ, (Ry.arc (σ i)).length + 3 * h ≤ (Ry.arc (σ (i + 1))).length := by
    intro i
    have h1 := Classical.choose_spec
      (tendsto_atTop_atTop.mp hγ_tendsto_ψ ((Ry.arc (ψ (idx i))).length + 3 * h))
      (idx (i + 1)) ((le_max_right _ _).trans (le_max_right _ _))
    exact h1
  let x : ℕ → QuasihyperbolicPoint s := Rx.endPt ∘ σ
  let y : ℕ → QuasihyperbolicPoint s := Ry.endPt ∘ σ
  let β : ∀ i : ℕ, QuasihyperbolicArc s z (x i) := fun i ↦ Rx.arc (σ i)
  let γ : ∀ i : ℕ, QuasihyperbolicArc s z (y i) := fun i ↦ Ry.arc (σ i)
  have hx_isGromov : Metric.IsGromovSeq o x :=
    Rx.endPt_isGromovSeq.comp_tendsto hσ_strict.tendsto_atTop
  have hy_isGromov : Metric.IsGromovSeq o y :=
    Ry.endPt_isGromovSeq.comp_tendsto hσ_strict.tendsto_atTop
  have hx_mem_a : Metric.GromovBoundary.mk x hx_isGromov = a := by
    have heq : Metric.GromovSeqEquiv o x Rx.endPt := by
      intro M
      obtain ⟨K, hK⟩ := Rx.endPt_isGromovSeq M
      exact ⟨K, fun m hm n hn ↦ hK (σ m) (hm.trans (hσ_strict.id_le m)) n hn⟩
    exact ((Metric.GromovBoundary.mk_eq_mk_iff hx_isGromov Rx.endPt_isGromovSeq).mpr heq).trans
      Rx.endPt_mem_boundary
  have hy_mem_b : Metric.GromovBoundary.mk y hy_isGromov = b := by
    have heq : Metric.GromovSeqEquiv o y Ry.endPt := by
      intro M
      obtain ⟨K, hK⟩ := Ry.endPt_isGromovSeq M
      exact ⟨K, fun m hm n hn ↦ hK (σ m) (hm.trans (hσ_strict.id_le m)) n hn⟩
    exact ((Metric.GromovBoundary.mk_eq_mk_iff hy_isGromov Ry.endPt_isGromovSeq).mpr heq).trans
      Ry.endPt_mem_boundary
  choose α hα_short using fun i : ℕ ↦ exists_quasihyperbolicShortArc (x i) (y i) hh
  have hgp_xy : ∀ i : ℕ,
      Metric.gromovProduct (x i) z (y i) + Metric.gromovProduct (y i) z (x i) =
        dist (x i) (y i) := fun i ↦ by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm (x i) z, dist_comm (y i) z,
      dist_comm (y i) (x i)]
    ring
  have hgp_zx : ∀ i : ℕ,
      Metric.gromovProduct z (x i) (y i) + Metric.gromovProduct (x i) z (y i) =
        dist z (x i) := fun i ↦ by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm (x i) z]
    ring
  have hgp_zy : ∀ i : ℕ,
      Metric.gromovProduct z (x i) (y i) + Metric.gromovProduct (y i) z (x i) =
        dist z (y i) := fun i ↦ by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm (y i) z, dist_comm (y i) (x i)]
    ring
  let cw : ℕ → ℝ := fun i ↦ Metric.gromovProduct (x i) z (y i)
  let cp : ℕ → ℝ := fun i ↦ (α i).length - Metric.gromovProduct (y i) z (x i)
  let cs' : ℕ → ℝ := fun i ↦ (β i).length - Metric.gromovProduct (x i) z (y i)
  let cq : ℕ → ℝ := fun i ↦ (γ i).length - Metric.gromovProduct (y i) z (x i)
  have hcw_le_cp : ∀ i : ℕ, cw i ≤ cp i := fun i ↦ by
    dsimp [cw, cp]
    linarith [hgp_xy i, (α i).dist_endpoints_le_length]
  have hcp_le_len : ∀ i : ℕ, cp i ≤ (α i).length := fun i ↦
    sub_le_self _ (Metric.gromovProduct_nonneg (x := y i) (y := z) (z := x i))
  have hα_star_le : ∀ i : ℕ, cp i - cw i ≤ h := fun i ↦ by
    dsimp [cp, cw]
    linarith [hgp_xy i, (hα_short i).length_le]
  have hβ_star_le : ∀ i : ℕ, (β i).length - dist z (x i) ≤ h := fun i ↦ by
    have h1 : (β i).length ≤ dist z (x i) + h := (Rx.arc_short (σ i)).length_le
    linarith
  have hγ_star_le : ∀ i : ℕ, (γ i).length - dist z (y i) ≤ h := fun i ↦ by
    have h1 : (γ i).length ≤ dist z (y i) + h := (Ry.arc_short (σ i)).length_le
    linarith
  have hβ_lt_step : ∀ {i j : ℕ}, i < j → (β i).length + 3 * h ≤ (β j).length := by
    intro i j hij
    induction hij with
    | refl => exact hm2_β i
    | @step m _ ih => linarith [hm2_β m]
  have hγ_lt_step : ∀ {i j : ℕ}, i < j → (γ i).length + 3 * h ≤ (γ j).length := by
    intro i j hij
    induction hij with
    | refl => exact hm2_γ i
    | @step m _ ih => linarith [hm2_γ m]
  have hcw_lt_step : ∀ {i j : ℕ}, i < j → cw i + h ≤ cw j := by
    intro i j hij
    have hgp := hm1 i j
    rw [abs_le] at hgp
    have hb1 : 0 ≤ (β i).length - dist z (x i) :=
      sub_nonneg.mpr (Rx.arc (σ i)).dist_endpoints_le_length
    have hb2 : 0 ≤ (β j).length - dist z (x j) :=
      sub_nonneg.mpr (Rx.arc (σ j)).dist_endpoints_le_length
    change -h ≤ Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j) ∧
      Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j) ≤ h at hgp
    change Metric.gromovProduct (x i) z (y i) + h ≤ Metric.gromovProduct (x j) z (y j)
    linarith [hgp_zx i, hgp_zx j, hβ_lt_step hij, hβ_star_le i, hβ_star_le j]
  have hgpy_lt_step : ∀ {i j : ℕ}, i < j →
      Metric.gromovProduct (y i) z (x i) + h ≤ Metric.gromovProduct (y j) z (x j) := by
    intro i j hij
    have hgp := hm1 i j
    rw [abs_le] at hgp
    have hg1 : 0 ≤ (γ i).length - dist z (y i) :=
      sub_nonneg.mpr (Ry.arc (σ i)).dist_endpoints_le_length
    have hg2 : 0 ≤ (γ j).length - dist z (y j) :=
      sub_nonneg.mpr (Ry.arc (σ j)).dist_endpoints_le_length
    change -h ≤ Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j) ∧
      Metric.gromovProduct z (x i) (y i) - Metric.gromovProduct z (x j) (y j) ≤ h at hgp
    linarith [hgp_zy i, hgp_zy j, hγ_lt_step hij, hγ_star_le i, hγ_star_le j]
  have htail_le : ∀ {i j : ℕ}, i ≤ j → (α i).length - cw i ≤ (α j).length - cw j := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have ha1 : 0 ≤ cp i - cw i := sub_nonneg.mpr (hcw_le_cp i)
      have ha2 : 0 ≤ cp j - cw j := sub_nonneg.mpr (hcw_le_cp j)
      dsimp [cp, cw] at ha1 ha2 ⊢
      linarith [hgpy_lt_step hlt, hα_star_le i]
  have hcw_le : ∀ {i j : ℕ}, i ≤ j → cw i ≤ cw j := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · linarith [hcw_lt_step hlt]
  let f : ∀ {i j : ℕ}, i ≤ j → (α i).carrier → (α j).carrier := fun {i j} hij u ↦
    (α j).pointAt (cw j + ((α i).coord u - cw i))
      (mem_Icc.mpr ⟨by linarith [hcw_le hij, (α i).coord_nonneg u],
       by linarith [htail_le hij, (α i).coord_le_length u]⟩)
  have hf_coord : ∀ {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier),
      (α j).coord (f hij u) = cw j + ((α i).coord u - cw i) := fun {i j} hij u ↦
    (α j).coord_pointAt _ _
  let wi : ∀ i : ℕ, (α i).carrier := fun i ↦
    (α i).pointAt (cw i)
      (mem_Icc.mpr ⟨Metric.gromovProduct_nonneg (x := x i) (y := z) (z := y i),
       (hcw_le_cp i).trans (hcp_le_len i)⟩)
  have hf_wi : ∀ {i j : ℕ} (hij : i ≤ j), f hij (wi i) = wi j := by
    intro i j hij
    apply Subtype.ext
    apply QuasihyperbolicPoint.ext
    dsimp [f, wi]
    rw [(α i).coord_pointAt]
    congr 1
    ring
  let s1 : (α 0).carrier := ⟨x 0, (α 0).start_mem_carrier⟩
  have hs1_start : Tendsto (fun i ↦ dist (x i) s1.1) atTop atTop := by
    have hbound : ∀ i : ℕ, (β i).length - h - (α 0).length - (β 0).length ≤ dist (x i) s1.1 := by
      intro i
      have h1 : (β i).length ≤ dist z (x i) + h := (Rx.arc_short (σ i)).length_le
      have h2 : dist s1.1 (x 0) ≤ (α 0).length := by
        have hself : dist (x 0) (x 0) = 0 := dist_self (x 0)
        linarith [(α 0).length_nonneg]
      have h3 : dist z (x 0) ≤ (β 0).length := (Rx.arc (σ 0)).dist_endpoints_le_length
      have htri : dist z (x i) ≤ dist (x i) s1.1 + (dist s1.1 (x 0) + dist z (x 0)) := by
        linarith [dist_triangle z (x 0) (x i), dist_triangle (x 0) s1.1 (x i),
          dist_comm (x 0) s1.1, dist_comm s1.1 (x i)]
      linarith
    exact tendsto_atTop_mono hbound
      ((((Rx.length_tendsto.comp hσ_strict.tendsto_atTop).atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hs1_end : Tendsto (fun i ↦ dist (y i) s1.1) atTop atTop := by
    have hbound : ∀ i : ℕ, (γ i).length - h - (α 0).length - (γ 0).length ≤ dist (y i) s1.1 := by
      intro i
      have h1 : (γ i).length ≤ dist z (y i) + h := (Ry.arc_short (σ i)).length_le
      have h2 : dist s1.1 (y 0) ≤ (α 0).length := (α 0).dist_endpoints_le_length
      have h3 : dist z (y 0) ≤ (γ 0).length := (Ry.arc (σ 0)).dist_endpoints_le_length
      have htri : dist z (y i) ≤ dist (y i) s1.1 + (dist s1.1 (y 0) + dist z (y 0)) := by
        linarith [dist_triangle z (y 0) (y i), dist_triangle (y 0) s1.1 (y i),
          dist_comm (y 0) s1.1, dist_comm s1.1 (y i)]
      linarith
    exact tendsto_atTop_mono hbound
      ((((Ry.length_tendsto.comp hσ_strict.tendsto_atTop).atTop_add tendsto_const_nhds).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hgp_zy_eq : ∀ k : ℕ, (γ k).length - cq k = Metric.gromovProduct (y k) z (x k) := fun k ↦ by
    dsimp [cq]; ring
  have hcq_decomp : ∀ k : ℕ,
      cq k = Metric.gromovProduct z (x k) (y k) + ((γ k).length - dist z (y k)) := fun k ↦ by
    change (γ k).length - Metric.gromovProduct (y k) z (x k) =
      Metric.gromovProduct z (x k) (y k) + ((γ k).length - dist z (y k))
    linarith [hgp_zy k]
  have hβ_tx_eq : ∀ k : ℕ, (β k).length - cs' k = Metric.gromovProduct (x k) z (y k) := fun k ↦ by
    dsimp [cs']; ring
  have hcs'_decomp : ∀ k : ℕ,
      cs' k = Metric.gromovProduct z (x k) (y k) + ((β k).length - dist z (x k)) := fun k ↦ by
    change (β k).length - Metric.gromovProduct (x k) z (y k) =
      Metric.gromovProduct z (x k) (y k) + ((β k).length - dist z (x k))
    linarith [hgp_zx k]
  have hcase1 : ∀ {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier),
      cp i ≤ (α i).coord u → dist (f hij u).1 u.1 ≤ 12 * δ + 10 * h := fun hij u hu ↦
    main_case1_bound hδ hh hα_short (fun k ↦ Ry.arc_short (σ k))
      (fun {k l} hkl ↦ Ry.lengthMap_isLengthMap (hσ_strict.monotone hkl))
      (fun {k l} hkl ↦ Ry.lengthMap_start (hσ_strict.monotone hkl))
      (fun {k l} hkl v ↦ Ry.dist_lengthMap_le (hσ_strict.monotone hkl) v)
      hm1 hcw_le_cp hcp_le_len (fun k ↦ by dsimp [cp]; ring)
      (fun k ↦ sub_le_self _ (Metric.gromovProduct_nonneg (x := y k) (y := z) (z := x k)))
      hgp_zy_eq hcq_decomp hγ_star_le hα_star_le hf_coord hij u hu
  have hcase2 : ∀ {i j : ℕ} (hij : i ≤ j) (u : (α i).carrier),
      (α i).coord u ≤ cw i → dist (f hij u).1 u.1 ≤ 12 * δ + 10 * h := fun hij u hu ↦
    main_case2_bound hδ hh hα_short (fun k ↦ Rx.arc_short (σ k))
      (fun {k l} hkl ↦ Rx.lengthMap_isLengthMap (hσ_strict.monotone hkl))
      (fun {k l} hkl ↦ Rx.lengthMap_start (hσ_strict.monotone hkl))
      (fun {k l} hkl t ↦ Rx.dist_lengthMap_le (hσ_strict.monotone hkl) t)
      hm1 (fun _ ↦ rfl) (fun k ↦ (hcw_le_cp k).trans (hcp_le_len k))
      (fun k ↦ sub_le_self _ (Metric.gromovProduct_nonneg (x := x k) (y := z) (z := y k)))
      hβ_tx_eq hcs'_decomp hβ_star_le hf_coord hij u hu
  refine ⟨{
    startPt := x
    endPt := y
    startPt_isGromovSeq := hx_isGromov
    endPt_isGromovSeq := hy_isGromov
    startPt_mem_boundary := hx_mem_a
    endPt_mem_boundary := hy_mem_b
    arc := α
    arc_short := hα_short
    pivot := s1
    tendsto_dist_start_pivot := hs1_start
    tendsto_dist_end_pivot := hs1_end
    lengthMap := fun hij ↦ f hij
    lengthMap_isLengthMap := fun {i j} hij u v ↦ by
      simp [QuasihyperbolicArc.subarcLength_def, hf_coord hij]
    lengthMap_id := fun i u ↦ by
      apply Subtype.ext
      apply QuasihyperbolicPoint.ext
      dsimp [f]
      simp
    lengthMap_comp := fun {i j m} hij hjm u ↦ by
      apply Subtype.ext
      apply QuasihyperbolicPoint.ext
      dsimp [f]
      rw [(α j).coord_pointAt]
      congr 1
      ring
    dist_lengthMap_le := fun {i j} hij u ↦ ?_
  }⟩
  by_cases hu1 : cp i ≤ (α i).coord u
  · exact (hcase1 hij u hu1).trans (by linarith)
  · by_cases hu2 : (α i).coord u ≤ cw i
    · exact (hcase2 hij u hu2).trans (by linarith)
    · -- Case 3: `u ∈ α_i*` (`cw i < α_i.coord u < cp i`)
      push Not at hu1 hu2
      have hwi_wj : dist (wi j).1 (wi i).1 ≤ 12 * δ + 10 * h := by
        rw [← hf_wi hij]
        exact hcase2 hij (wi i) (by dsimp [wi]; rw [(α i).coord_pointAt])
      have hfu_wj : dist (f hij u).1 (wi j).1 ≤ h := by
        have h1 : dist (f hij u).1 (wi j).1 ≤ (α j).subarcLength (f hij u) (wi j) :=
          (α j).dist_le_subarcLength (f hij u) (wi j)
        have hwij_c : (α j).coord (wi j) = cw j := (α j).coord_pointAt _ _
        rw [(α j).subarcLength_def, hf_coord hij u, hwij_c] at h1
        refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hα_star_le i]
      have hwi_u : dist (wi i).1 u.1 ≤ h := by
        have h1 : dist (wi i).1 u.1 ≤ (α i).subarcLength (wi i) u :=
          (α i).dist_le_subarcLength (wi i) u
        have hwii_c : (α i).coord (wi i) = cw i := (α i).coord_pointAt _ _
        rw [(α i).subarcLength_def, hwii_c] at h1
        refine h1.trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hα_star_le i]
      linarith [dist_triangle (f hij u).1 (wi j).1 u.1,
        dist_triangle (wi j).1 (wi i).1 u.1, hfu_wj, hwi_wj, hwi_u]

end MainTheorem

section NonVacuity

/-- Exact quasihyperbolic distance formula $k_{(0, \infty)}(x, y) = |\log x - \log y|$ on the
real half-line $(0, \infty) \subsetneq \mathbb{R}$. -/
private lemma quasihyperbolicDist_Ioi_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Metric.quasihyperbolicDist (Ioi (0 : ℝ)) a b = |Real.log a - Real.log b| := by
  have hbd_eq : ∀ x : ℝ, 0 < x →
      Metric.boundaryDist (Ioi (0 : ℝ)) x = Metric.boundaryDist ({0}ᶜ : Set ℝ) x := by
    intro x hx
    rw [Metric.boundaryDist_compl_singleton, Real.dist_eq, sub_zero, abs_of_pos hx]
    refine le_antisymm ?_ ?_
    · have h1 : Metric.boundaryDist (Ioi (0 : ℝ)) x ≤ dist x 0 :=
        Metric.boundaryDist_le_dist_of_notMem (by simp)
      rwa [Real.dist_eq, sub_zero, abs_of_pos hx] at h1
    · rw [Metric.boundaryDist_def]
      refine (Metric.le_infDist ⟨0, by simp⟩).mpr fun y hy ↦ ?_
      simp only [mem_compl_iff, mem_Ioi, not_lt] at hy
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
  have hed_eq : Metric.quasihyperbolicEDist (Ioi (0 : ℝ)) a b =
      Metric.quasihyperbolicEDist ({0}ᶜ : Set ℝ) a b := by
    refine le_antisymm ?_ ?_
    · rw [Metric.quasihyperbolicEDist_def, Metric.quasihyperbolicEDist_def]
      refine le_iInf fun γ ↦ le_iInf fun hγ0 ↦ le_iInf fun hγ1 ↦ le_iInf fun hγc1 ↦
        le_iInf fun hγmem ↦ ?_
      have hpos : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ioi (0 : ℝ) := by
        intro t ht
        by_contra hnot
        simp only [mem_Ioi, not_lt] at hnot
        have hcont : ContinuousOn γ (Icc 0 t) :=
          (uIcc_of_le (zero_le_one' ℝ) ▸ hγc1.continuousOn).mono (Icc_subset_Icc_right ht.2)
        have h0_mem : (0 : ℝ) ∈ Icc (γ t) (γ 0) := ⟨hnot, by linarith [ha, hγ0]⟩
        obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc' ht.1 hcont h0_mem
        exact hγmem t₀ ⟨ht₀.1, ht₀.2.trans ht.2⟩ hzero
      have hlen_eq : Metric.quasihyperbolicLength (Ioi (0 : ℝ)) γ 0 1 =
          Metric.quasihyperbolicLength ({0}ᶜ : Set ℝ) γ 0 1 := by
        rw [Metric.quasihyperbolicLength_def, Metric.quasihyperbolicLength_def]
        refine TauCeti.densityLength_congr_of_eqOn fun t ht ↦ ?_
        rw [uIoo_of_le (zero_le_one' ℝ)] at ht
        simp [Metric.quasihyperbolicDensity_def, hbd_eq (γ t) (hpos t (Ioo_subset_Icc_self ht))]
      rw [← hlen_eq]
      exact (iInf_le _ γ).trans ((iInf_le _ hγ0).trans
        ((iInf_le _ hγ1).trans ((iInf_le _ hγc1).trans (iInf_le _ hpos))))
    · rw [Metric.quasihyperbolicEDist_def, Metric.quasihyperbolicEDist_def]
      refine le_iInf fun γ ↦ le_iInf fun hγ0 ↦ le_iInf fun hγ1 ↦ le_iInf fun hγc1 ↦
        le_iInf fun hγmem ↦ ?_
      have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ({0}ᶜ : Set ℝ) := fun t ht ↦
        ne_of_gt (hγmem t ht)
      have hlen_eq : Metric.quasihyperbolicLength (Ioi (0 : ℝ)) γ 0 1 =
          Metric.quasihyperbolicLength ({0}ᶜ : Set ℝ) γ 0 1 := by
        rw [Metric.quasihyperbolicLength_def, Metric.quasihyperbolicLength_def]
        refine TauCeti.densityLength_congr_of_eqOn fun t ht ↦ ?_
        rw [uIoo_of_le (zero_le_one' ℝ)] at ht
        simp [Metric.quasihyperbolicDensity_def, hbd_eq (γ t) (hγmem t (Ioo_subset_Icc_self ht))]
      rw [hlen_eq]
      exact (iInf_le _ γ).trans ((iInf_le _ hγ0).trans
        ((iInf_le _ hγ1).trans ((iInf_le _ hγc1).trans (iInf_le _ hmem'))))
  rw [Metric.quasihyperbolicDist_def, hed_eq, ← Metric.quasihyperbolicDist_def]
  have hray : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      Metric.quasihyperbolicDist ({0}ᶜ : Set ℝ) u v = |Real.log u - Real.log v| := by
    intro u v hu huv
    have hv : 0 < v := hu.trans_le huv
    have h1 := Metric.quasihyperbolicDist_compl_zero_ray (u := (1 : ℝ)) (by simp) hu huv
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1, Real.log_div hv.ne' hu.ne', abs_sub_comm]
    have hnonneg : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log hu huv)
    rw [abs_of_nonneg hnonneg]
  rcases le_total a b with hab | hba
  · exact hray ha hab
  · rw [Metric.quasihyperbolicDist_comm, abs_sub_comm]
    exact hray hb hba

/-- **Non-vacuity instantiation of Theorem 1.4**: on the open connected proper
domain $s = (0, \infty) \subsetneq \mathbb{R}$, the quasihyperbolic space $(s, k_s)$ is
Gromov $0$-hyperbolic (isometric to $\mathbb{R}$ via $\log$), the sequences $x_n = e^{n+1}$
and $y_n = e^{-(n+1)}$ represent distinct boundary points $a \ne b$ in $\partial_\infty s$, and
Theorem 1.4 produces a concrete `QuasihyperbolicBusemannLine` for $h = 1$. -/
theorem nonvacuous_main_Ioi_zero :
    let : Fact (IsOpen (Ioi (0 : ℝ))) := ⟨isOpen_Ioi⟩
    let : Fact (IsConnected (Ioi (0 : ℝ))) := ⟨isConnected_Ioi⟩
    let : Fact ((Ioi (0 : ℝ))ᶜ.Nonempty) := ⟨⟨0, by simp⟩⟩
    ∃ (hδ : Metric.IsGromovHyperbolicWith 0 (QuasihyperbolicPoint (Ioi (0 : ℝ)))),
      let : Metric.IsGromovHyperbolic (QuasihyperbolicPoint (Ioi (0 : ℝ))) :=
        hδ.isGromovHyperbolic
      ∃ (o : QuasihyperbolicPoint (Ioi (0 : ℝ)))
        (a b : Metric.GromovBoundary o),
        a ≠ b ∧ Nonempty (QuasihyperbolicBusemannLine hδ o a b 1) := by
  let : Fact (IsOpen (Ioi (0 : ℝ))) := ⟨isOpen_Ioi⟩
  let : Fact (IsConnected (Ioi (0 : ℝ))) := ⟨isConnected_Ioi⟩
  let : Fact ((Ioi (0 : ℝ))ᶜ.Nonempty) := ⟨⟨0, by simp⟩⟩
  have hiso : Isometry (fun p : QuasihyperbolicPoint (Ioi (0 : ℝ)) ↦ Real.log p.val) := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    rw [dist_quasihyperbolicPoint_eq, quasihyperbolicDist_Ioi_zero p.property q.property,
      Real.dist_eq]
  have hδ : Metric.IsGromovHyperbolicWith 0 (QuasihyperbolicPoint (Ioi (0 : ℝ))) :=
    hiso.isGromovHyperbolicWith Metric.isGromovHyperbolicWith_zero_real
  let : Metric.IsGromovHyperbolic (QuasihyperbolicPoint (Ioi (0 : ℝ))) := hδ.isGromovHyperbolic
  let o : QuasihyperbolicPoint (Ioi (0 : ℝ)) := ⟨1, zero_lt_one⟩
  let u : ℕ → QuasihyperbolicPoint (Ioi (0 : ℝ)) :=
    fun n ↦ ⟨Real.exp ((n + 1 : ℕ) : ℝ), Real.exp_pos _⟩
  let v : ℕ → QuasihyperbolicPoint (Ioi (0 : ℝ)) :=
    fun n ↦ ⟨Real.exp (-((n + 1 : ℕ) : ℝ)), Real.exp_pos _⟩
  have hu_gp : ∀ m n : ℕ,
      Metric.gromovProduct o (u m) (u n) = min ((m + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro m n
    rw [Metric.gromovProduct_eq, dist_quasihyperbolicPoint_eq, dist_quasihyperbolicPoint_eq,
      dist_quasihyperbolicPoint_eq,
      quasihyperbolicDist_Ioi_zero o.property (u m).property,
      quasihyperbolicDist_Ioi_zero o.property (u n).property,
      quasihyperbolicDist_Ioi_zero (u m).property (u n).property]
    dsimp [o, u]
    rw [Real.log_one, Real.log_exp, Real.log_exp, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    rcases le_total ((m + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) with hmn | hnm
    · rw [min_eq_left hmn, abs_of_nonpos (sub_nonpos.mpr hmn)]; ring
    · rw [min_eq_right hnm, abs_of_nonneg (sub_nonneg.mpr hnm)]; ring
  have hv_gp : ∀ m n : ℕ,
      Metric.gromovProduct o (v m) (v n) = min ((m + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro m n
    rw [Metric.gromovProduct_eq, dist_quasihyperbolicPoint_eq, dist_quasihyperbolicPoint_eq,
      dist_quasihyperbolicPoint_eq,
      quasihyperbolicDist_Ioi_zero o.property (v m).property,
      quasihyperbolicDist_Ioi_zero o.property (v n).property,
      quasihyperbolicDist_Ioi_zero (v m).property (v n).property]
    dsimp [o, v]
    rw [Real.log_one, Real.log_exp, Real.log_exp, zero_sub, abs_neg, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), zero_sub, abs_neg, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    rcases le_total ((m + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) with hmn | hnm
    · rw [min_eq_left hmn, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hnm, abs_of_nonpos (by linarith)]; ring
  have hu_seq : Metric.IsGromovSeq o u := by
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt M
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [hu_gp m n]
    have hm' : (K : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
    have hn' : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact le_min (hK.le.trans hm') (hK.le.trans hn')
  have hv_seq : Metric.IsGromovSeq o v := by
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt M
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [hv_gp m n]
    have hm' : (K : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
    have hn' : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact le_min (hK.le.trans hm') (hK.le.trans hn')
  have huv_zero : ∀ n : ℕ, Metric.gromovProduct o (u n) (v n) = 0 := by
    intro n
    rw [Metric.gromovProduct_eq, dist_quasihyperbolicPoint_eq, dist_quasihyperbolicPoint_eq,
      dist_quasihyperbolicPoint_eq,
      quasihyperbolicDist_Ioi_zero o.property (u n).property,
      quasihyperbolicDist_Ioi_zero o.property (v n).property,
      quasihyperbolicDist_Ioi_zero (u n).property (v n).property]
    dsimp [o, u, v]
    rw [Real.log_one, Real.log_exp, Real.log_exp, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), zero_sub, abs_neg, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), sub_neg_eq_add,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))]
    ring
  have hab : Metric.GromovBoundary.mk u hu_seq ≠ Metric.GromovBoundary.mk v hv_seq := by
    intro heq
    obtain ⟨N, hN⟩ := ((Metric.GromovBoundary.mk_eq_mk_iff hu_seq hv_seq).mp heq) 1
    have h0 := hN N le_rfl N le_rfl
    rw [huv_zero N] at h0
    linarith
  exact ⟨hδ, o, Metric.GromovBoundary.mk u hu_seq, Metric.GromovBoundary.mk v hv_seq,
    hab, exists_quasihyperbolicBusemannLine hδ o hab zero_lt_one⟩

end NonVacuity

end Papers.arxiv_2409_12006

