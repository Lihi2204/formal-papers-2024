module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.Basic
public import Mathlib.Topology.Bornology.Constructions

/-!
# Pole Diameter, Asymptotic Extremal Identities, and Continuity on Open Regions

Formalizes the definitions, asymptotic identities, and open-domain continuity properties of
Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov, and Thomas (*Lipschitzness of
the width and diameter functions of convex bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* Pole diameter $e_K(O)$ (`poleDiam`), pole thickness $\varepsilon_K = \inf_{O \in E} e_K(O)$
  (`poleThickness`), and asymptotic pole infimum
  $\tilde{\varepsilon}_K = \liminf_{O \to \infty} e_K(O)$ (`poleAsymptoticInf`).
* Attainment of $e_K(O)$ by a chord of $K$ on a line through $O$ (`exists_chord_eq_poleDiam`),
  global supremum identity $\delta_K = \max_{O \in E} e_K(O)$ (`sSup_poleDiam_eq_maxDiam`), and
  cobounded limit superior identity $\delta_K = \limsup_{O \to \infty} e_K(O)$
  (`limsup_cobounded_poleDiam_eq_maxDiam`).
* Upper semicontinuity of $e_K$ on $E$ (`upperSemicontinuous_poleDiam`) and continuity of its
  restrictions to $\mathrm{int}\,K$ (`continuousOn_interior_poleDiam`) and $E \setminus K$
  (`continuousOn_compl_poleDiam`).

## Main declarations

* `Papers.arxiv_2406_12537.poleDiam`, `Papers.arxiv_2406_12537.poleThickness`,
  `Papers.arxiv_2406_12537.poleAsymptoticInf`.
* `Papers.arxiv_2406_12537.poleDiam_nonneg`, `Papers.arxiv_2406_12537.poleDiam_le_maxDiam`,
  `Papers.arxiv_2406_12537.exists_chord_eq_poleDiam`,
  `Papers.arxiv_2406_12537.sSup_poleDiam_eq_maxDiam`,
  `Papers.arxiv_2406_12537.limsup_cobounded_poleDiam_eq_maxDiam`.
* `Papers.arxiv_2406_12537.upperSemicontinuous_poleDiam`,
  `Papers.arxiv_2406_12537.continuousOn_interior_poleDiam`,
  `Papers.arxiv_2406_12537.continuousOn_compl_poleDiam`.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 349–386, 447):
  - Pole diameter and extremal identities (lines 352–356): `poleDiam`,
    `exists_chord_eq_poleDiam`, `sSup_poleDiam_eq_maxDiam`,
    `limsup_cobounded_poleDiam_eq_maxDiam`.
  - Proposition 6 (lines 358–361): `upperSemicontinuous_poleDiam`,
    `continuousOn_interior_poleDiam`, `continuousOn_compl_poleDiam`.
  - Pole thickness and asymptotic infimum definitions (lines 447–448, 473): `poleThickness`,
    `poleAsymptoticInf`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Private geometric and compactness helpers -/

private lemma unit_vec_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private lemma ball_combo_subset_of_mem_ball_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {z w : E} {r a b : ℝ}
    (hz : Metric.ball z r ⊆ S) (hw : w ∈ S) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.ball (a • z + b • w) (a * r) ⊆ S := by
  intro y hy
  let z' : E := z + a⁻¹ • (y - (a • z + b • w))
  have hz'_mem : z' ∈ S := hz (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_lt_iff₀ ha, ← dist_eq_norm]
    exact Metric.mem_ball.mp hy)
  have hy_eq : y = a • z' + b • w := by
    dsimp only [z']
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    abel
  rw [hy_eq]
  exact hS hz'_mem hw ha.le hb hab

private lemma combo_mem_interior_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z w : E} (hz : z ∈ interior S) (hw : w ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • z + b • w ∈ interior S := by
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior z hz
  exact interior_maximal
    (ball_combo_subset_of_mem_ball_left hS (hball.trans interior_subset) hw ha hb hab)
    Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ha hr))

private lemma exists_seq_tendsto_of_not_eventually_lt {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {O : E} {y : ℝ} (h : ¬ ∀ᶠ O' in nhds O, f O' < y) :
    ∃ u : ℕ → E, Tendsto u atTop (nhds O) ∧ ∀ n : ℕ, y ≤ f (u n) := by
  rw [Metric.eventually_nhds_iff] at h
  push Not at h
  choose u hu_dist hu_ge using fun n : ℕ ↦ h (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨u, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, hu_ge⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hu_dist n).trans ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hn))
  linarith

private lemma line_mem_of_collinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {O x y x' : E} {t s : ℝ} (hO : O = (1 - t) • x + t • y)
    (hx' : x' = (1 - s) • x + s • y) (hs : s ≠ 1) :
    ∃ t' : ℝ, O = (1 - t') • x' + t' • y := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  refine ⟨(t - s) / (1 - s), ?_⟩
  have h1 : 1 - (t - s) / (1 - s) = (1 - t) / (1 - s) := by field_simp [h1s]; ring
  rw [h1, hx', smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  have h2 : (1 - t) / (1 - s) * (1 - s) = 1 - t := div_mul_cancel₀ _ h1s
  have h3 : (1 - t) / (1 - s) * s + (t - s) / (1 - s) = t := by field_simp [h1s]; ring
  rw [h2, h3, ← hO]

private lemma exists_limit_chord_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {O : E} {Oseq : ℕ → E}
    (hO_tendsto : Tendsto Oseq atTop (nhds O)) {x y : ℕ → E} (hx : ∀ n, x n ∈ (K : Set E))
    (hy : ∀ n, y n ∈ (K : Set E)) {t : ℕ → ℝ}
    (ht : ∀ n, Oseq n = (1 - t n) • x n + t n • y n) {c : ℝ} (hc : 0 < c)
    (hlen : ∀ n, c ≤ ‖x n - y n‖) :
    ∃ x₀ ∈ (K : Set E), ∃ y₀ ∈ (K : Set E),
      (∃ t₀ : ℝ, O = (1 - t₀) • x₀ + t₀ • y₀) ∧
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        Tendsto (fun k ↦ ‖x (χ k) - y (χ k)‖) atTop (nhds ‖x₀ - y₀‖) := by
  obtain ⟨x₀, hx₀, φ, hφ_mono, hxφ⟩ := K.isCompact.tendsto_subseq hx
  obtain ⟨y₀, hy₀, ψ, hψ_mono, hyψ⟩ := K.isCompact.tendsto_subseq (fun n ↦ hy (φ n))
  let idx : ℕ → ℕ := φ ∘ ψ
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hx_sub : Tendsto (fun k ↦ x (idx k)) atTop (nhds x₀) := hxφ.comp hψ_mono.tendsto_atTop
  have hy_sub : Tendsto (fun k ↦ y (idx k)) atTop (nhds y₀) := hyψ
  have hO_sub : Tendsto (fun k ↦ Oseq (idx k)) atTop (nhds O) :=
    hO_tendsto.comp hidx_mono.tendsto_atTop
  have hnorm_sub : Tendsto (fun k ↦ ‖x (idx k) - y (idx k)‖) atTop (nhds ‖x₀ - y₀‖) :=
    (hx_sub.sub hy_sub).norm
  have hxy_ge : c ≤ ‖x₀ - y₀‖ :=
    ge_of_tendsto hnorm_sub (Filter.Eventually.of_forall fun k ↦ hlen (idx k))
  have hxy_ne : y₀ - x₀ ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0, sub_self, norm_zero] at hxy_ge
    linarith
  have hynorm_pos : 0 < ‖y₀ - x₀‖ := norm_pos_iff.mpr hxy_ne
  let M : ℝ := (‖O - x₀‖ + 1) / (‖y₀ - x₀‖ / 2)
  have hev1 : ∀ᶠ k in atTop, ‖y₀ - x₀‖ / 2 < ‖y (idx k) - x (idx k)‖ :=
    (tendsto_order.mp (hy_sub.sub hx_sub).norm).1 _ (half_lt_self hynorm_pos)
  have hev2 : ∀ᶠ k in atTop, ‖Oseq (idx k) - x (idx k)‖ < ‖O - x₀‖ + 1 :=
    (tendsto_order.mp (hO_sub.sub hx_sub).norm).2 _ (lt_add_one _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  have ht_bdd : ∀ k : ℕ, t (idx (k + N)) ∈ Set.Icc (-M) M := by
    intro k
    obtain ⟨h1, h2⟩ := hN (k + N) (Nat.le_add_left N k)
    have hrel : Oseq (idx (k + N)) - x (idx (k + N)) =
        t (idx (k + N)) • (y (idx (k + N)) - x (idx (k + N))) := by
      rw [ht (idx (k + N))]
      module
    have hnorm_rel : ‖Oseq (idx (k + N)) - x (idx (k + N))‖ =
        |t (idx (k + N))| * ‖y (idx (k + N)) - x (idx (k + N))‖ := by
      rw [hrel, norm_smul, Real.norm_eq_abs]
    have habs : |t (idx (k + N))| ≤ M := by
      have hmul : |t (idx (k + N))| * (‖y₀ - x₀‖ / 2) ≤ ‖O - x₀‖ + 1 := by
        calc |t (idx (k + N))| * (‖y₀ - x₀‖ / 2)
            ≤ |t (idx (k + N))| * ‖y (idx (k + N)) - x (idx (k + N))‖ :=
              mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
          _ = ‖Oseq (idx (k + N)) - x (idx (k + N))‖ := hnorm_rel.symm
          _ ≤ ‖O - x₀‖ + 1 := h2.le
      exact (le_div_iff₀ (half_pos hynorm_pos)).mpr hmul
    exact abs_le.mp habs
  obtain ⟨t₀, _, χ, hχ_mono, htχ⟩ := isCompact_Icc.tendsto_subseq ht_bdd
  let sub : ℕ → ℕ := fun j ↦ idx (χ j + N)
  have hsub_mono : StrictMono sub := fun a b hab ↦
    hidx_mono (Nat.add_lt_add_right (hχ_mono hab) N)
  have hx_final : Tendsto (fun j ↦ x (sub j)) atTop (nhds x₀) :=
    hx_sub.comp ((tendsto_add_atTop_nat N).comp hχ_mono.tendsto_atTop)
  have hy_final : Tendsto (fun j ↦ y (sub j)) atTop (nhds y₀) :=
    hy_sub.comp ((tendsto_add_atTop_nat N).comp hχ_mono.tendsto_atTop)
  have hO_final : Tendsto (fun j ↦ Oseq (sub j)) atTop (nhds O) :=
    hO_sub.comp ((tendsto_add_atTop_nat N).comp hχ_mono.tendsto_atTop)
  have h1mt : Tendsto (fun j ↦ 1 - t (sub j)) atTop (nhds (1 - t₀)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub htχ
  have hlim_rhs : Tendsto (fun j ↦ (1 - t (sub j)) • x (sub j) + t (sub j) • y (sub j)) atTop
      (nhds ((1 - t₀) • x₀ + t₀ • y₀)) :=
    (h1mt.smul hx_final).add (htχ.smul hy_final)
  have hO_eq_fn : (fun j ↦ Oseq (sub j)) =
      (fun j ↦ (1 - t (sub j)) • x (sub j) + t (sub j) • y (sub j)) :=
    funext fun j ↦ ht (sub j)
  rw [hO_eq_fn] at hO_final
  have hO_eq : O = (1 - t₀) • x₀ + t₀ • y₀ :=
    tendsto_nhds_unique hO_final hlim_rhs
  exact ⟨x₀, hx₀, y₀, hy₀, ⟨t₀, hO_eq⟩, sub, hsub_mono,
    hnorm_sub.comp ((tendsto_add_atTop_nat N).comp hχ_mono.tendsto_atTop)⟩

/-! ### Pole diameter, pole thickness, and asymptotic pole infimum -/

section PoleDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of lengths $\|x - y\|$ of chords $[x, y] \subseteq K$ whose affine line passes through
$O \in E$. -/
def poleChordLengths (K : ConvexBody E) (O : E) : Set ℝ :=
  {d : ℝ | ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
    (∃ t : ℝ, O = (1 - t) • x + t • y) ∧ d = ‖x - y‖}

/-- The pole diameter $e_K(O)$ of a convex body $K$ with respect to $O \in E$, defined as the
maximal length of a chord of $K$ cut by a line through $O$. -/
noncomputable def poleDiam (K : ConvexBody E) (O : E) : ℝ :=
  sSup (poleChordLengths K O)

/-- Definitional unfolding of `poleDiam`. -/
theorem poleDiam_def (K : ConvexBody E) (O : E) :
    poleDiam K O = sSup {d : ℝ | ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
      (∃ t : ℝ, O = (1 - t) • x + t • y) ∧ d = ‖x - y‖} := (rfl)

/-- The set of chord lengths through $O$ is bounded above by $\delta_K = \mathrm{diam}\,K$. -/
theorem poleChordLengths_bddAbove (K : ConvexBody E) (O : E) :
    BddAbove (poleChordLengths K O) := by
  refine ⟨maxDiam K, ?_⟩
  rintro _ ⟨x, hx, y, hy, _, rfl⟩
  rw [← dist_eq_norm, maxDiam_def]
  exact Metric.dist_le_diam_of_mem K.isBounded hx hy

/-- Pole diameter is nonnegative: $0 \le e_K(O)$. -/
theorem poleDiam_nonneg (K : ConvexBody E) (O : E) :
    0 ≤ poleDiam K O := by
  by_cases hne : (poleChordLengths K O).Nonempty
  · obtain ⟨_, x, hx, y, hy, ht, rfl⟩ := hne
    exact (norm_nonneg (x - y)).trans
      (le_csSup (poleChordLengths_bddAbove K O) ⟨x, hx, y, hy, ht, rfl⟩)
  · rw [poleDiam, not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Pole diameter never exceeds maximum diameter: $e_K(O) \le \delta_K$. -/
theorem poleDiam_le_maxDiam (K : ConvexBody E) (O : E) :
    poleDiam K O ≤ maxDiam K := by
  by_cases hne : (poleChordLengths K O).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, y, hy, _, rfl⟩
    rw [← dist_eq_norm, maxDiam_def]
    exact Metric.dist_le_diam_of_mem K.isBounded hx hy
  · rw [poleDiam, not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact maxDiam_nonneg K

/-- Any chord $[x, y] \subseteq K$ whose line passes through $O$ has length
$\|x - y\| \le e_K(O)$. -/
theorem le_poleDiam_of_mem (K : ConvexBody E) {O x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : O = (1 - t) • x + t • y) :
    ‖x - y‖ ≤ poleDiam K O :=
  le_csSup (poleChordLengths_bddAbove K O) ⟨x, hx, y, hy, ⟨t, ht⟩, rfl⟩

/-- If $K$ has nonempty interior in a nontrivial space, then $e_K(O) > 0$ for every $O \in E$. -/
theorem poleDiam_pos_of_nonempty_interior [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (O : E) :
    0 < poleDiam K O := by
  obtain ⟨z₀, hz₀⟩ := hK
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior z₀ hz₀
  by_cases hOz : O = z₀
  · subst hOz
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hx : O - (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith))
    have hy : O + (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith))
    have hlen : ‖(O - (r / 2) • u) - (O + (r / 2) • u)‖ = r := by
      have hsub : (O - (r / 2) • u) - (O + (r / 2) • u) = (-r) • u := by module
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
    exact hr.trans_le (hlen ▸ le_poleDiam_of_mem K hx hy (t := 1 / 2) (by module))
  · let d : ℝ := ‖z₀ - O‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hOz))
    let u : E := d⁻¹ • (z₀ - O)
    have hu_norm : ‖u‖ = 1 := unit_vec_norm (sub_ne_zero.mpr (Ne.symm hOz))
    have hzO : z₀ = O + d • u := by simp [u, d, smul_smul, mul_inv_cancel₀ hd.ne']
    have hx : z₀ - (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith))
    have hy : z₀ + (r / 2) • u ∈ (K : Set E) := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith))
    let t : ℝ := -(d - r / 2) / r
    have ht : O = (1 - t) • (z₀ - (r / 2) • u) + t • (z₀ + (r / 2) • u) := by
      rw [hzO]
      have h1 : 1 - t = (d + r / 2) / r := by dsimp only [t]; field_simp [hr.ne']; ring
      have hcoeff : ((d + r / 2) / r) * (d - r / 2) + t * (d + r / 2) = 0 := by
        dsimp only [t]; field_simp [hr.ne']; ring
      have hzero : (((d + r / 2) / r) * (d - r / 2) + t * (d + r / 2)) • u = (0 : ℝ) • u := by
        rw [hcoeff]
      rw [h1]
      calc O = O + (0 : ℝ) • u := by simp
        _ = O + (((d + r / 2) / r) * (d - r / 2) + t * (d + r / 2)) • u := by rw [hzero]
        _ = ((d + r / 2) / r) • (O + d • u - (r / 2) • u) +
              t • (O + d • u + (r / 2) • u) := by rw [← h1]; module
    have hlen : ‖(z₀ - (r / 2) • u) - (z₀ + (r / 2) • u)‖ = r := by
      have hsub : (z₀ - (r / 2) • u) - (z₀ + (r / 2) • u) = (-r) • u := by module
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
    exact hr.trans_le (hlen ▸ le_poleDiam_of_mem K hx hy ht)

/-- Attainment of `poleDiam K O` whenever `0 < poleDiam K O`. -/
theorem exists_chord_eq_poleDiam_of_pos {K : ConvexBody E} {O : E}
    (hpos : 0 < poleDiam K O) :
    ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
      (∃ t : ℝ, O = (1 - t) • x + t • y) ∧ ‖x - y‖ = poleDiam K O := by
  have hne : (poleChordLengths K O).Nonempty := by
    by_contra hemp
    rw [poleDiam, not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hseq : ∀ n : ℕ, ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
      (∃ t : ℝ, O = (1 - t) • x + t • y) ∧
      max (poleDiam K O / 2) (poleDiam K O - 1 / (n + 1 : ℝ)) ≤ ‖x - y‖ := by
    intro n
    obtain ⟨d, hd_mem, hd_gt⟩ := exists_lt_of_lt_csSup hne
      (max_lt (half_lt_self hpos)
        (sub_lt_self (poleDiam K O) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))))
    rcases hd_mem with ⟨x, hx, y, hy, ht, rfl⟩
    exact ⟨x, hx, y, hy, ht, hd_gt.le⟩
  choose x hx y hy ht hge using hseq
  choose t ht_eq using ht
  obtain ⟨x₀, hx₀, y₀, hy₀, ht₀, χ, hχ_mono, hnorm_sub⟩ :=
    exists_limit_chord_of_tendsto (tendsto_const_nhds (x := O)) hx hy ht_eq (half_pos hpos)
      fun n ↦ (le_max_left _ _).trans (hge n)
  refine ⟨x₀, hx₀, y₀, hy₀, ht₀, le_antisymm ?_ ?_⟩
  · exact le_of_tendsto hnorm_sub (Filter.Eventually.of_forall fun k ↦
      le_poleDiam_of_mem K (hx (χ k)) (hy (χ k)) (ht_eq (χ k)))
  · have hlow : Tendsto (fun k : ℕ ↦ poleDiam K O - 1 / ((χ k : ℝ) + 1)) atTop
        (nhds (poleDiam K O)) := by
      simpa using (tendsto_const_nhds (x := poleDiam K O)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlow hnorm_sub
      (Filter.Eventually.of_forall fun k ↦ (le_max_right _ _).trans (hge (χ k)))

/-- For a convex body $K$ with nonempty interior, the supremum in $e_K(O)$ is attained by some
chord $[x, y] \subseteq K$ whose line passes through $O$. -/
theorem exists_chord_eq_poleDiam {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (O : E) :
    ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
      (∃ t : ℝ, O = (1 - t) • x + t • y) ∧ ‖x - y‖ = poleDiam K O := by
  by_cases hsub : Subsingleton E
  · obtain ⟨z₀, hz₀⟩ := hK
    have hOz : O = z₀ := Subsingleton.elim O z₀
    have hdiam0 : maxDiam K = 0 := by
      rw [maxDiam_def]
      exact Metric.diam_subsingleton Set.subsingleton_of_subsingleton
    have h0 : poleDiam K O = 0 :=
      le_antisymm ((poleDiam_le_maxDiam K O).trans_eq hdiam0) (poleDiam_nonneg K O)
    exact ⟨O, hOz ▸ interior_subset hz₀, O, hOz ▸ interior_subset hz₀, ⟨0, by simp⟩,
      by simp [h0]⟩
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    exact exists_chord_eq_poleDiam_of_pos (poleDiam_pos_of_nonempty_interior hK O)

/-- Any chord $[x, y] \subseteq K$ through $O$ attaining $e_K(O) > 0$ has both endpoints in
$\partial K = \mathrm{frontier}\,K$. -/
theorem endpoints_mem_frontier_of_chord_eq_poleDiam {K : ConvexBody E} {O x y : E}
    (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : O = (1 - t) • x + t • y)
    (hlen : ‖x - y‖ = poleDiam K O) (hpos : 0 < poleDiam K O) :
    x ∈ frontier (K : Set E) ∧ y ∈ frontier (K : Set E) := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hlen; linarith
  have hfront : ∀ {a b : E} {s : ℝ}, a ∈ (K : Set E) → b ∈ (K : Set E) → a ≠ b →
      O = (1 - s) • a + s • b → ‖a - b‖ = poleDiam K O → a ∈ frontier (K : Set E) := by
    intro a b s ha hb hab hs hlen_ab
    refine ⟨K.isClosed.closure_eq.symm ▸ ha, fun ha_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior a ha_int
    let δ : ℝ := (r / 2) / ‖b - a‖
    have hδ : 0 < δ := div_pos (half_pos hr) (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    let a' : E := a - δ • (b - a)
    have ha'_mem : a' ∈ (K : Set E) := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show a' - a = (-δ) • (b - a) by simp [a'],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      dsimp only [δ]
      rw [div_mul_cancel₀ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)).ne']
      linarith))
    obtain ⟨t', ht'⟩ := line_mem_of_collinear hs
      (show a' = (1 - (-δ)) • a + (-δ) • b by dsimp only [a']; module) (by linarith)
    have hle := le_poleDiam_of_mem K ha'_mem hb ht'
    have hgt : ‖a - b‖ < ‖a' - b‖ := by
      rw [show a' - b = (1 + δ) • (a - b) by dsimp only [a']; module,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hab)]
    linarith
  refine ⟨hfront (s := t) hx hy hxy ht hlen,
    hfront (s := 1 - t) hy hx hxy.symm ?_ (by rwa [norm_sub_rev])⟩
  rw [ht]; module

/-- The pole thickness $\varepsilon_K := \inf_{O \in E} e_K(O)$ of a convex body $K$. -/
noncomputable def poleThickness (K : ConvexBody E) : ℝ :=
  sInf (Set.range (poleDiam K))

/-- Definitional unfolding of `poleThickness`. -/
theorem poleThickness_def (K : ConvexBody E) :
    poleThickness K = sInf (Set.range (poleDiam K)) := (rfl)

/-- Pole thickness is nonnegative: $0 \le \varepsilon_K$. -/
theorem poleThickness_nonneg (K : ConvexBody E) :
    0 ≤ poleThickness K :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨O, rfl⟩; exact poleDiam_nonneg K O)

/-- Pole thickness is at most the pole diameter at any point: $\varepsilon_K \le e_K(O)$. -/
theorem poleThickness_le_poleDiam (K : ConvexBody E) (O : E) :
    poleThickness K ≤ poleDiam K O :=
  csInf_le ⟨0, by rintro _ ⟨P, rfl⟩; exact poleDiam_nonneg K P⟩ ⟨O, rfl⟩

/-- Pole thickness never exceeds maximum diameter: $\varepsilon_K \le \delta_K$. -/
theorem poleThickness_le_maxDiam (K : ConvexBody E) :
    poleThickness K ≤ maxDiam K :=
  (poleThickness_le_poleDiam K 0).trans (poleDiam_le_maxDiam K 0)

/-- The asymptotic pole infimum $\tilde{\varepsilon}_K := \liminf_{O \to \infty} e_K(O)$ along the
cobounded filter of $E$. -/
noncomputable def poleAsymptoticInf (K : ConvexBody E) : ℝ :=
  Filter.liminf (poleDiam K) (Bornology.cobounded E)

/-- Definitional unfolding of `poleAsymptoticInf`. -/
theorem poleAsymptoticInf_def (K : ConvexBody E) :
    poleAsymptoticInf K = Filter.liminf (poleDiam K) (Bornology.cobounded E) := (rfl)

/-! ### Asymptotic and global maximum identities (Section 3, line 356) -/

/-- Global supremum identity: $\sup_{O \in E} e_K(O) = \delta_K$, attained at a point of $K$. -/
theorem sSup_poleDiam_eq_maxDiam (K : ConvexBody E) :
    sSup (Set.range (poleDiam K)) = maxDiam K ∧
      ∃ O ∈ (K : Set E), poleDiam K O = maxDiam K := by
  obtain ⟨p, hp_mem, hp_max⟩ := (K.isCompact.prod K.isCompact).exists_isMaxOn
    (K.nonempty.prod K.nonempty) continuous_dist.continuousOn
  rcases mem_prod.mp hp_mem with ⟨hx, hy⟩
  have hdiam : maxDiam K = ‖p.1 - p.2‖ := by
    rw [maxDiam_def, ← dist_eq_norm]
    exact le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg
      fun a ha b hb ↦ hp_max (mk_mem_prod ha hb)) (Metric.dist_le_diam_of_mem K.isBounded hx hy)
  have hOx : poleDiam K p.1 = maxDiam K :=
    le_antisymm (poleDiam_le_maxDiam K p.1)
      (hdiam ▸ le_poleDiam_of_mem K hx hy (t := 0) (by simp))
  have hbdd : BddAbove (Set.range (poleDiam K)) :=
    ⟨maxDiam K, by rintro _ ⟨P, rfl⟩; exact poleDiam_le_maxDiam K P⟩
  refine ⟨le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_, p.1, hx, hOx⟩
  · rintro _ ⟨O, rfl⟩; exact poleDiam_le_maxDiam K O
  · rw [← hOx]; exact le_csSup hbdd ⟨p.1, rfl⟩

/-- Cobounded limit superior identity: $\limsup_{O \to \infty} e_K(O) = \delta_K$. -/
theorem limsup_cobounded_poleDiam_eq_maxDiam [Nontrivial E] (K : ConvexBody E) :
    Filter.limsup (poleDiam K) (Bornology.cobounded E) = maxDiam K := by
  have : Filter.NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) (Bornology.cobounded E) (poleDiam K) :=
    ⟨maxDiam K, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun P : E ↦
      poleDiam_le_maxDiam K P)⟩
  have hbdd_below : Filter.IsCoboundedUnder (· ≤ ·) (Bornology.cobounded E) (poleDiam K) :=
    ⟨0, fun a ha ↦ by
      obtain ⟨P, hP⟩ := (Filter.eventually_map.mp ha).exists
      exact (poleDiam_nonneg K P).trans hP⟩
  refine le_antisymm (Filter.limsup_le_of_le hbdd_below
    (Filter.Eventually.of_forall fun P : E ↦ poleDiam_le_maxDiam K P)) ?_
  obtain ⟨p, hp_mem, hp_max⟩ := (K.isCompact.prod K.isCompact).exists_isMaxOn
    (K.nonempty.prod K.nonempty) continuous_dist.continuousOn
  rcases mem_prod.mp hp_mem with ⟨hx, hy⟩
  have hdiam : maxDiam K = ‖p.1 - p.2‖ := by
    rw [maxDiam_def, ← dist_eq_norm]
    exact le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg
      fun a ha b hb ↦ hp_max (mk_mem_prod ha hb)) (Metric.dist_le_diam_of_mem K.isBounded hx hy)
  by_cases hxy : p.1 = p.2
  · rw [hdiam, hxy, sub_self, norm_zero]
    exact Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun P : E ↦ poleDiam_nonneg K P) hbdd_above
  · let u : E := p.2 - p.1
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    refine Filter.le_limsup_of_frequently_le ?_ hbdd_above
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨R, hR⟩ := (Bornology.isBounded_compl_iff.mpr hU).subset_closedBall (0 : E)
    let t : ℝ := (max R 0 + ‖p.1‖ + 1) / ‖u‖
    let O : E := (1 - t) • p.1 + t • p.2
    have hO_eq : O = p.1 + t • u := by dsimp only [O, u]; module
    have hO_norm : R < ‖O‖ := by
      have ht_nn : 0 ≤ t := by positivity
      have h1 : t * ‖u‖ ≤ ‖p.1‖ + ‖O‖ := by
        calc t * ‖u‖ = ‖t • u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nn]
          _ = ‖O - p.1‖ := by rw [hO_eq, add_sub_cancel_left]
          _ ≤ ‖O‖ + ‖p.1‖ := norm_sub_le O p.1
          _ = ‖p.1‖ + ‖O‖ := add_comm _ _
      have h2 : t * ‖u‖ = max R 0 + ‖p.1‖ + 1 := div_mul_cancel₀ _ hu_pos.ne'
      linarith [le_max_left R 0]
    refine ⟨O, ?_, hdiam ▸ le_poleDiam_of_mem K hx hy rfl⟩
    by_contra hnot
    linarith [mem_closedBall_zero_iff.mp (hR hnot)]

/-! ### Proposition 6: Semicontinuity and interior/exterior continuity of $e_K$ -/

/-- **Proposition 6 (part 1a)**: $e_K$ is upper semicontinuous at every point $O \in E$. -/
theorem upperSemicontinuousAt_poleDiam (K : ConvexBody E) (O : E) :
    UpperSemicontinuousAt (poleDiam K) O := by
  intro y hy
  by_contra hnot
  obtain ⟨Oseq, hO_tendsto, hO_ge⟩ := exists_seq_tendsto_of_not_eventually_lt hnot
  have hy_pos : 0 < y := (poleDiam_nonneg K O).trans_lt hy
  choose x hx y' hy' ht hlen using fun n : ℕ ↦
    exists_chord_eq_poleDiam_of_pos (hy_pos.trans_le (hO_ge n))
  choose t ht_eq using ht
  obtain ⟨x₀, hx₀, y₀, hy₀, ⟨t₀, ht₀⟩, χ, _, hnorm_sub⟩ :=
    exists_limit_chord_of_tendsto hO_tendsto hx hy' ht_eq hy_pos
      fun n ↦ (hO_ge n).trans_eq (hlen n).symm
  have hxy_ge : y ≤ ‖x₀ - y₀‖ :=
    ge_of_tendsto hnorm_sub (Filter.Eventually.of_forall fun k ↦
      (hO_ge (χ k)).trans_eq (hlen (χ k)).symm)
  linarith [le_poleDiam_of_mem K hx₀ hy₀ ht₀]

/-- **Proposition 6 (part 1)**: $e_K$ is upper semicontinuous on $E$. -/
theorem upperSemicontinuous_poleDiam (K : ConvexBody E) :
    UpperSemicontinuous (poleDiam K) :=
  fun O ↦ upperSemicontinuousAt_poleDiam K O

/-- **Proposition 6 (part 2)**: the restriction of $e_K$ to the interior $\mathrm{int}\,K$ is
continuous. -/
theorem continuousOn_interior_poleDiam (K : ConvexBody E) :
    ContinuousOn (poleDiam K) (interior (K : Set E)) := by
  intro O hO
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_iff_lower_upperSemicontinuousAt]
  refine ⟨fun c hc ↦ ?_, upperSemicontinuousAt_poleDiam K O⟩
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact Filter.Eventually.of_forall fun O' ↦ hc0.trans_le (poleDiam_nonneg K O')
  · have hpos : 0 < poleDiam K O := hc0.trans_lt hc
    obtain ⟨x, hx, y, hy, ⟨t, ht⟩, hlen⟩ := exists_chord_eq_poleDiam ⟨O, hO⟩ O
    let lam : ℝ := max (1 / 2 : ℝ) ((c + poleDiam K O) / (2 * poleDiam K O))
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlam_lt : lam < 1 := max_lt (by norm_num) (by rw [div_lt_one (by positivity)]; linarith)
    have h1m : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have hlam_mul : c < lam * poleDiam K O := by
      have h1 : c + poleDiam K O ≤ lam * (2 * poleDiam K O) :=
        (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
      linarith
    let x₁ : E := (1 - lam) • O + lam • x
    let y₁ : E := (1 - lam) • O + lam • y
    have hx₁_int : x₁ ∈ interior (K : Set E) :=
      combo_mem_interior_left K.convex hO hx h1m hlam_pos.le (sub_add_cancel 1 lam)
    have hy₁_int : y₁ ∈ interior (K : Set E) :=
      combo_mem_interior_left K.convex hO hy h1m hlam_pos.le (sub_add_cancel 1 lam)
    obtain ⟨r₁, hr₁, hball₁⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior x₁ hx₁_int
    obtain ⟨r₂, hr₂, hball₂⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior y₁ hy₁_int
    rw [Metric.eventually_nhds_iff]
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun O' hO' ↦ ?_⟩
    let x' : E := x₁ + (O' - O)
    let y' : E := y₁ + (O' - O)
    have hx'_mem : x' ∈ (K : Set E) := interior_subset (hball₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact lt_of_lt_of_le hO' (min_le_left _ _)))
    have hy'_mem : y' ∈ (K : Set E) := interior_subset (hball₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact lt_of_lt_of_le hO' (min_le_right _ _)))
    have ht' : O' = (1 - t) • x' + t • y' := by
      dsimp only [x', y', x₁, y₁]
      calc O' = O + (O' - O) := by abel
        _ = ((1 - lam) • O + lam • ((1 - t) • x + t • y)) +
              ((1 - t) + t) • (O' - O) := by rw [← ht]; module
        _ = (1 - t) • ((1 - lam) • O + lam • x + (O' - O)) +
              t • ((1 - lam) • O + lam • y + (O' - O)) := by module
    have hlen' : lam * poleDiam K O = ‖x' - y'‖ := by
      rw [show x' - y' = lam • (x - y) by dsimp only [x', y', x₁, y₁]; module,
        norm_smul, Real.norm_of_nonneg hlam_pos.le, hlen]
    exact (hlam_mul.trans_eq hlen').trans_le (le_poleDiam_of_mem K hx'_mem hy'_mem ht')

/-- **Proposition 6 (part 3)**: the restriction of $e_K$ to the exterior $E \setminus K$ is
continuous whenever $K$ has nonempty interior. -/
theorem continuousOn_compl_poleDiam {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    ContinuousOn (poleDiam K) (K : Set E)ᶜ := by
  intro O hO
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_iff_lower_upperSemicontinuousAt]
  refine ⟨fun c hc ↦ ?_, upperSemicontinuousAt_poleDiam K O⟩
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact Filter.Eventually.of_forall fun O' ↦ hc0.trans_le (poleDiam_nonneg K O')
  · obtain ⟨z₀, hz₀⟩ := hK
    have hpos : 0 < poleDiam K O := hc0.trans_lt hc
    obtain ⟨x₀, hx₀, y₀, hy₀, ⟨t₀, ht₀⟩, hlen₀⟩ := exists_chord_eq_poleDiam ⟨z₀, hz₀⟩ O
    have ht₀_not_mem : t₀ ∉ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨h0, h1⟩
      exact hO (ht₀ ▸ K.convex hx₀ hy₀ (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 t₀))
    have hex_neg : ∃ x ∈ (K : Set E), ∃ y ∈ (K : Set E),
        ∃ t : ℝ, t < 0 ∧ O = (1 - t) • x + t • y ∧ ‖x - y‖ = poleDiam K O := by
      by_cases ht0 : t₀ = 0
      · exact False.elim (ht₀_not_mem ⟨ht0.ge, by linarith⟩)
      · rcases lt_or_gt_of_ne ht0 with hlt | hgt
        · exact ⟨x₀, hx₀, y₀, hy₀, t₀, hlt, ht₀, hlen₀⟩
        · by_cases ht1 : t₀ = 1
          · exact False.elim (ht₀_not_mem ⟨by linarith, ht1.le⟩)
          · have hgt1 : 1 < t₀ := lt_of_le_of_ne (le_of_not_ge fun hle ↦
              ht₀_not_mem ⟨hgt.le, hle⟩) (Ne.symm ht1)
            exact ⟨y₀, hy₀, x₀, hx₀, 1 - t₀, sub_neg.mpr hgt1, by rw [ht₀]; module,
              by rwa [norm_sub_rev]⟩
    obtain ⟨x, hx, y, hy, t, ht_neg, ht_eq, hlen⟩ := hex_neg
    let α : ℝ := -t / (1 - t)
    have hα_pos : 0 < α := div_pos (neg_pos.mpr ht_neg) (by linarith)
    have hα_lt : α < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
    have hyO_pos : 0 < ‖y - O‖ := norm_pos_iff.mpr (fun h0 ↦ hO (sub_eq_zero.mp h0 ▸ hy))
    have hyx_eq : y - x = (1 - α) • (y - O) := by
      have hα_rel : 1 - α = 1 / (1 - t) := by
        dsimp only [α]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
      rw [hα_rel, ht_eq, show y - ((1 - t) • x + t • y) = (1 - t) • (y - x) by module,
        smul_smul, one_div_mul_cancel (by linarith : 1 - t ≠ 0), one_smul]
    have hlen_yO : (1 - α) * ‖y - O‖ = poleDiam K O := by
      rw [← hlen, norm_sub_rev x y, hyx_eq, norm_smul, Real.norm_of_nonneg h1mα.le]
    let α' : ℝ := min ((α + 1) / 2) (1 - (c + poleDiam K O) / (2 * ‖y - O‖))
    have hα_lt_α' : α < α' := by
      refine lt_min (by linarith) ?_
      have hdiv_lt : (c + poleDiam K O) / (2 * ‖y - O‖) < 1 - α := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [show (1 - α) * (2 * ‖y - O‖) = 2 * ((1 - α) * ‖y - O‖) by ring,
          show poleDiam K O > c from hc]
      linarith
    have hα'_lt : α' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1mα' : 0 < 1 - α' := sub_pos.mpr hα'_lt
    have hc_lt_α' : c < (1 - α') * ‖y - O‖ := by
      have h1 : (c + poleDiam K O) / (2 * ‖y - O‖) ≤ 1 - α' :=
        le_sub_comm.mp (min_le_right _ _)
      have h2 : c + poleDiam K O ≤ 2 * ((1 - α') * ‖y - O‖) := by
        have h2' := (div_le_iff₀ (by positivity)).mp h1
        linarith [show (1 - α') * (2 * ‖y - O‖) = 2 * ((1 - α') * ‖y - O‖) by ring]
      have h3 : 2 * ((1 - α') * ‖y - O‖) = (1 - α') * ‖y - O‖ + (1 - α') * ‖y - O‖ := two_mul _
      linarith [show poleDiam K O > c from hc, h3]
    have hO_from_xy : O = (1 / (1 - α)) • x + (-α / (1 - α)) • y := by
      have h1 : 1 / (1 - α) = 1 - t := by
        dsimp only [α]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
      have h2 : -α / (1 - α) = t := by
        dsimp only [α]; field_simp [(by linarith : 1 - t ≠ 0)]; ring
      rw [h1, h2, ht_eq]
    have hlim_y : Tendsto (fun n : ℕ ↦ (1 - (1 - 1 / ((n : ℝ) + 2))) • z₀ +
        (1 - 1 / ((n : ℝ) + 2)) • y) atTop (nhds y) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).smul
        (tendsto_const_nhds (x := z₀))).add (h1.smul (tendsto_const_nhds (x := y)))
      simpa using h2
    have hlim_norm : Tendsto (fun n : ℕ ↦ (1 - α') * ‖((1 - (1 - 1 / ((n : ℝ) + 2))) • z₀ +
        (1 - 1 / ((n : ℝ) + 2)) • y) - O‖) atTop (nhds ((1 - α') * ‖y - O‖)) :=
      tendsto_const_nhds.mul (hlim_y.sub tendsto_const_nhds).norm
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim_norm).1 c hc_lt_α')
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (α' * (1 - α) / (α' - α))
    let n : ℕ := max N₁ N₂
    let μ : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have h1mμ_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hμ_pos : 0 < μ := by
      dsimp only [μ]
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hμ_lt : μ < 1 := by dsimp only [μ]; linarith
    let y₁ : E := (1 - μ) • z₀ + μ • y
    let q : E := (1 - α') • O + α' • y₁
    have hy₁_int : y₁ ∈ interior (K : Set E) :=
      combo_mem_interior_left K.convex hz₀ hy (sub_pos.mpr hμ_lt) hμ_pos.le (sub_add_cancel 1 μ)
    have hq_int : q ∈ interior (K : Set E) := by
      let cz : ℝ := α' * (1 - μ)
      let cx : ℝ := (1 - α') / (1 - α)
      let cy : ℝ := α' * μ - (1 - α') * α / (1 - α)
      have hcz_pos : 0 < cz := mul_pos (hα_pos.trans hα_lt_α') (sub_pos.mpr hμ_lt)
      have hcx_pos : 0 < cx := div_pos h1mα' h1mα
      have hcy_pos : 0 < cy := by
        have hn_gt : α' * (1 - α) / (α' - α) < (n : ℝ) + 2 :=
          lt_of_lt_of_le hN₂
            (by exact_mod_cast le_trans (le_max_right N₁ N₂) (Nat.le_add_right n 2))
        have h1mμ : 1 - μ = 1 / ((n : ℝ) + 2) := by dsimp only [μ]; ring
        have hcy_eq : cy * (1 - α) = (α' - α) - α' * (1 - μ) * (1 - α) := by
          dsimp only [cy]; field_simp [h1mα.ne']; ring
        have hbound : α' * (1 - μ) * (1 - α) < α' - α := by
          rw [h1mμ, show α' * (1 / ((n : ℝ) + 2)) * (1 - α) =
            α' * (1 - α) / ((n : ℝ) + 2) by ring, div_lt_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ (sub_pos.mpr hα_lt_α')).mp hn_gt
          linarith [show ((n : ℝ) + 2) * (α' - α) = (α' - α) * ((n : ℝ) + 2) by ring]
        exact pos_of_mul_pos_left (by linarith) h1mα.le
      have hsum : cz + cx + cy = 1 := by dsimp only [cz, cx, cy]; field_simp [h1mα.ne']; ring
      let w : E := (cx / (cx + cy)) • x + (cy / (cx + cy)) • y
      have hw_mem : w ∈ (K : Set E) := K.convex hx hy
        (div_nonneg hcx_pos.le (by linarith)) (div_nonneg hcy_pos.le (by linarith))
        (by field_simp [(by linarith : cx + cy ≠ 0)])
      have hq_eq : q = cz • z₀ + (1 - cz) • w := by
        rw [show 1 - cz = cx + cy by linarith]
        dsimp only [q, y₁, w, cz, cx, cy]
        rw [hO_from_xy]
        have hc1 : (cx + cy) * (cx / (cx + cy)) = cx := mul_div_cancel₀ _ (by linarith)
        have hc2 : (cx + cy) * (cy / (cx + cy)) = cy := mul_div_cancel₀ _ (by linarith)
        calc (1 - α') • ((1 / (1 - α)) • x + (-α / (1 - α)) • y) +
              α' • ((1 - μ) • z₀ + μ • y)
            = (α' * (1 - μ)) • z₀ + cx • x + cy • y := by dsimp only [cx, cy]; module
          _ = (α' * (1 - μ)) • z₀ + ((cx + cy) * (cx / (cx + cy))) • x +
                ((cx + cy) * (cy / (cx + cy))) • y := by rw [hc1, hc2]
          _ = (α' * (1 - μ)) • z₀ + (cx + cy) •
                ((cx / (cx + cy)) • x + (cy / (cx + cy)) • y) := by module
      rw [hq_eq]
      exact combo_mem_interior_left K.convex hz₀ hw_mem hcz_pos (by linarith) (add_sub_cancel cz 1)
    have hlen_q : c < ‖q - y₁‖ := by
      rw [show q - y₁ = (-(1 - α')) • (y₁ - O) by dsimp only [q]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1mα']
      exact hN₁ n (le_max_left N₁ N₂)
    obtain ⟨r₁, hr₁, hball₁⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior q hq_int
    obtain ⟨r₂, hr₂, hball₂⟩ := (Metric.isOpen_iff (α := E)).mp isOpen_interior y₁ hy₁_int
    rw [Metric.eventually_nhds_iff]
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun O' hO' ↦ ?_⟩
    let q' : E := q + (O' - O)
    let y₁' : E := y₁ + (O' - O)
    have hq'_mem : q' ∈ (K : Set E) := interior_subset (hball₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact lt_of_lt_of_le hO' (min_le_left _ _)))
    have hy₁'_mem : y₁' ∈ (K : Set E) := interior_subset (hball₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact lt_of_lt_of_le hO' (min_le_right _ _)))
    have hO'_eq : O' = (1 - (-α' / (1 - α'))) • q' + (-α' / (1 - α')) • y₁' := by
      dsimp only [q', y₁', q]
      have h1 : 1 - (-α' / (1 - α')) = 1 / (1 - α') := by field_simp [h1mα'.ne']; ring
      have hc1 : (1 / (1 - α')) * (1 - α') = 1 := one_div_mul_cancel h1mα'.ne'
      have hc2 : (1 / (1 - α')) * α' + (-α' / (1 - α')) = 0 := by field_simp [h1mα'.ne']; ring
      have h3 : (1 / (1 - α')) + (-α' / (1 - α')) = 1 := by field_simp [h1mα'.ne']; ring
      rw [h1]
      calc O' = (1 : ℝ) • O + (1 : ℝ) • (O' - O) := by simp
        _ = (1 / (1 - α')) • ((1 - α') • O) +
              ((1 / (1 - α')) * α' + (-α' / (1 - α'))) • y₁ +
              ((1 / (1 - α')) + (-α' / (1 - α'))) • (O' - O) := by
            rw [smul_smul, hc1, hc2, h3, zero_smul, add_zero]
        _ = (1 / (1 - α')) • ((1 - α') • O + α' • y₁ + (O' - O)) +
              (-α' / (1 - α')) • (y₁ + (O' - O)) := by module
    have hdiff' : q' - y₁' = q - y₁ := by dsimp only [q', y₁']; abel
    exact (hlen_q.trans_eq (congrArg norm hdiff'.symm)).trans_le
      (le_poleDiam_of_mem K hq'_mem hy₁'_mem hO'_eq)

end PoleDefinitions

end Papers.arxiv_2406_12537
