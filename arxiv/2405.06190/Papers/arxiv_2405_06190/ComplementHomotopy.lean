module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_2405_06190.Defs
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2405_06190.NilpotentCone
import Papers.arxiv_2405_06190.SubmanifoldPushoff
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Homotopy Groups of Submanifold Complements and Connectivity of Non-Nilpotent Matrices

This module proves that removing a finite union of smooth embedded submanifolds of real codimension
at least $m$ from a connected smooth manifold $X$ preserves nonemptiness ($m \ge 1$),
path-connectedness ($m \ge 2$), and the homotopy groups $\pi_k$ up to $k + 2 \le m$, and deduces
the homotopy $k$-connectedness of the spaces of complex and real non-nilpotent matrices from
Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`), under standard Lean axioms.

## Proof architecture

1. **Normalized slice charts and countable plaque cover**: around each point of each smooth
   embedded submanifold $Y_j$, rescaling and translating a submanifold slice chart yields a
   countable cover of $\bigcup_j Y_j$ by plaques $e_i^{-1}(\overline{B}(0, 1) \times \{0\})$ with
   extended plaques $e_i^{-1}(\overline{B}(0, 2) \times \{0\}) \subseteq Y_j$.
2. **Manifold relative cube push-off**: combining the countable cover with
   `countable_plaque_pushoff` (`SubmanifoldPushoff.lean`) deforms any cube map
   $f : C(I^r, X)$ ($r + 1 \le m$) missing $\bigcup_j Y_j$ on a closed subset $K \subseteq I^r$
   into $\left(\bigcup_j Y_j\right)^{\mathrm{c}}$ relative to $K$.
3. **Homotopy groups of complements**: applying relative push-off for $r = 0, 1, k, k + 1$ yields
   nonemptiness ($m \ge 1$), path-connectedness ($m \ge 2$), and bijectivity of
   $\pi_k(X \setminus \bigcup_j Y_j, x_0) \to \pi_k(X, x_0)$ ($k + 2 \le m$).
4. **Consequences for non-nilpotent matrices**: combining the general complement theorem with
   `complex_nilpotentCone_union_submanifolds` and `real_nilpotentCone_union_submanifolds` shows
   that `nonNilpotentMatrices d` is $k$-connected for $k + 2 \le 2d$ and
   `realNonNilpotentMatrices d` is $k$-connected for $k + 2 \le d$.

## Main declarations

* `submanifoldComplement_nonempty`, `submanifoldComplement_pathConnectedSpace`,
  `submanifoldComplement_homotopyGroup_bijective`, `submanifoldComplement_homotopyGroupEquiv`,
  `submanifoldComplement_homotopyGroupMulEquiv`: general smooth manifold complement homotopy
  theorems.
* `nonNilpotentMatrices_isHomotopyKConnected`, `nonNilpotentMatrices_pathConnectedSpace`,
  `nonNilpotentMatrices_nonempty`: $k$-connectedness ($k + 2 \le 2d$), path-connectedness, and
  nonemptiness ($1 \le d$) of $\mathcal{M}_d$.
* `realNonNilpotentMatrices_isHomotopyKConnected`, `realNonNilpotentMatrices_pathConnectedSpace`,
  `realNonNilpotentMatrices_nonempty`: $k$-connectedness ($k + 2 \le d$), path-connectedness
  ($2 \le d$), and nonemptiness ($1 \le d$) of $\mathcal{M}_d^{\mathbb{R}}$.

## Source correspondence

* §3.2 (`lem:fundamental_group_complement`, `main.tex:599-609`):
  `submanifoldComplement_nonempty`, `submanifoldComplement_pathConnectedSpace`,
  `submanifoldComplement_homotopyGroup_bijective`, `submanifoldComplement_homotopyGroupEquiv`,
  `submanifoldComplement_homotopyGroupMulEquiv`.
* §3.2 (`thm:topology_unit_normal` proof, `main.tex:611-617`, connectivity of
  $\mathcal{M}_d$): `nonNilpotentMatrices_isHomotopyKConnected`.
* §3.3 (`thm:topology_unit_normal_real` proof, `main.tex:644-672`, connectivity of
  $\mathcal{M}_d^{\mathbb{R}}$): `realNonNilpotentMatrices_isHomotopyKConnected`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Metric Set Topology unitInterval
open scoped ContDiff Manifold Topology

/-! ### Normalized Slice Charts and Manifold Relative Cube Push-Off -/

section ManifoldPushoff

private lemma exists_normalized_sliceChart
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {Z : Set X}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) d Z)
    {y : X} (hy : y ∈ Z) :
    ∃ e' : OpenPartialHomeomorph X ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)),
      y ∈ e'.source ∧
      e' y = (0, 0) ∧
      closedBall (0 : Fin d → ℝ) 2 ×ˢ
        closedBall (0 : Fin (Module.finrank ℝ E - d) → ℝ) 2 ⊆ e'.target ∧
      (∀ z ∈ e'.source, z ∈ Z ↔ (e' z).2 = 0) := by
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) d Z).1 hZ
  obtain ⟨e, hy_src, he_slice, _, _⟩ := hcharts y hy
  let c : ℕ := Module.finrank ℝ E - d
  have hey2 : (e y).2 = 0 := (he_slice y hy_src).1 hy
  let a : Fin d → ℝ := (e y).1
  have hey_eq : e y = (a, 0) := Prod.ext rfl hey2
  have hey_tgt : (a, (0 : Fin c → ℝ)) ∈ e.target := hey_eq ▸ e.map_source hy_src
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 e.open_target (a, 0) hey_tgt
  let s : ℝ := ρ / 4
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let Φ : ((Fin d → ℝ) × (Fin c → ℝ)) ≃ₜ ((Fin d → ℝ) × (Fin c → ℝ)) :=
    { toFun := fun p ↦ (s⁻¹ • (p.1 - a), s⁻¹ • p.2)
      invFun := fun q ↦ (a + s • q.1, s • q.2)
      left_inv := fun p ↦ Prod.ext (by simp [smul_smul, mul_inv_cancel₀ hs_ne])
        (by simp [smul_smul, mul_inv_cancel₀ hs_ne])
      right_inv := fun q ↦ Prod.ext (by simp [smul_smul, inv_mul_cancel₀ hs_ne])
        (by simp [smul_smul, inv_mul_cancel₀ hs_ne])
      continuous_toFun := ((continuous_fst.sub continuous_const).const_smul s⁻¹).prodMk
        (continuous_snd.const_smul s⁻¹)
      continuous_invFun := (continuous_const.add (continuous_fst.const_smul s)).prodMk
        (continuous_snd.const_smul s) }
  let e' : OpenPartialHomeomorph X ((Fin d → ℝ) × (Fin c → ℝ)) := e.transHomeomorph Φ
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · simpa only [e', OpenPartialHomeomorph.transHomeomorph_source] using hy_src
  · simp [e', Φ, hey_eq]
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
    apply hρ_sub
    change dist (a + s • u, s • v) (a, 0) < ρ
    rw [Prod.dist_eq]
    dsimp only
    rw [dist_eq_norm, add_sub_cancel_left, dist_zero_right, norm_smul, norm_smul,
      Real.norm_of_nonneg hs_pos.le]
    have hu' : ‖u‖ ≤ 2 := mem_closedBall_zero_iff.1 hu
    have hv' : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.1 hv
    have h1 : s * ‖u‖ < ρ :=
      (mul_le_mul_of_nonneg_left hu' hs_pos.le).trans_lt (by dsimp only [s]; linarith)
    have h2 : s * ‖v‖ < ρ :=
      (mul_le_mul_of_nonneg_left hv' hs_pos.le).trans_lt (by dsimp only [s]; linarith)
    exact max_lt h1 h2
  · intro z hz
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hz
    rw [he_slice z hz]
    simp [e', Φ, hs_ne]

private lemma exists_submanifold_plaque_cover.{u}
    {E : Type*} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [SecondCountableTopology X] [ChartedSpace E X]
    {d : ℕ} {Z : Set X}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) d Z) :
    ∃ (ι : Type u) (_ : Countable ι)
      (e : ι → OpenPartialHomeomorph X ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ))),
      (∀ i, closedBall (0 : Fin d → ℝ) 2 ×ˢ
        closedBall (0 : Fin (Module.finrank ℝ E - d) → ℝ) 2 ⊆ (e i).target) ∧
      (∀ i, (e i).symm '' (closedBall 0 2 ×ˢ {0}) ⊆ Z) ∧
      Z = ⋃ i, (e i).symm '' (closedBall 0 1 ×ˢ {0}) := by
  choose e_y hey_src hey_zero hey_tgt hey_slice using
    fun y : Z ↦ exists_normalized_sliceChart hZ y.2
  let U : Z → Set X := fun y ↦ (e_y y).source ∩ (e_y y) ⁻¹' (ball 0 1 ×ˢ ball 0 1)
  have hU_open : ∀ y : Z, IsOpen (U y) := fun y ↦
    (e_y y).continuousOn.isOpen_inter_preimage (e_y y).open_source (isOpen_ball.prod isOpen_ball)
  obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  refine ⟨s, hs_count.to_subtype, fun i ↦ e_y i.1, fun i ↦ hey_tgt i.1, fun i ↦ ?_, ?_⟩
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq_tgt : q ∈ (e_y i.1).target := hey_tgt i.1
      ⟨hq1, by rw [mem_singleton_iff.1 hq2]; exact mem_closedBall_self (by norm_num)⟩
    rw [hey_slice i.1 _ ((e_y i.1).map_target hq_tgt), (e_y i.1).right_inv hq_tgt]
    exact mem_singleton_iff.1 hq2
  · apply Subset.antisymm
    · intro z hz
      have hz_all : z ∈ ⋃ y : Z, U y := mem_iUnion.2 ⟨⟨z, hz⟩, hey_src ⟨z, hz⟩, by
        rw [mem_preimage, hey_zero ⟨z, hz⟩]
        exact ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩⟩
      rw [← hs_cov] at hz_all
      obtain ⟨y, hys, hzU⟩ := mem_iUnion₂.1 hz_all
      refine mem_iUnion.2 ⟨⟨y, hys⟩, e_y y z, ⟨?_, ?_⟩, (e_y y).left_inv hzU.1⟩
      · exact ball_subset_closedBall hzU.2.1
      · exact mem_singleton_iff.2 ((hey_slice y z hzU.1).1 hz)
    · refine iUnion_subset fun i ↦ ?_
      rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_tgt : q ∈ (e_y i.1).target := hey_tgt i.1
        ⟨closedBall_subset_closedBall (by norm_num) hq1,
          by rw [mem_singleton_iff.1 hq2]; exact mem_closedBall_self (by norm_num)⟩
      rw [hey_slice i.1 _ ((e_y i.1).map_target hq_tgt), (e_y i.1).right_inv hq_tgt]
      exact mem_singleton_iff.1 hq2

private lemma relative_cube_pushoff
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m r : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hrm : r + 1 ≤ m)
    {K : Set (I^(Fin r))} (hK : IsClosed K) (f : C(I^(Fin r), X))
    (hfK : ∀ t ∈ K, f t ∈ (⋃ j, Y j)ᶜ) :
    ∃ g : C(I^(Fin r), X),
      (∀ t, g t ∈ (⋃ j, Y j)ᶜ) ∧ Nonempty (f.HomotopyRel g K) := by
  classical
  choose ι hι_count e_pl htgt_pl hsub_pl hcov_pl using
    fun j : Fin l ↦ exists_submanifold_plaque_cover (hY j)
  let Ι := Σ j : Fin l, ι j
  by_cases hΙ : Nonempty Ι
  · have hcountΙ : Countable Ι :=
      have : ∀ j, Countable (ι j) := hι_count
      instCountableSigma
    obtain ⟨φ, hφ_surj⟩ := @exists_surjective_nat Ι hΙ hcountΙ
    let d_seq : ℕ → ℕ := fun i ↦ dimY (φ i).1
    let c_seq : ℕ → ℕ := fun i ↦ Module.finrank ℝ E - dimY (φ i).1
    let e_seq : ∀ i, OpenPartialHomeomorph X ((Fin (d_seq i) → ℝ) × (Fin (c_seq i) → ℝ)) :=
      fun i ↦ e_pl (φ i).1 (φ i).2
    have hrc : ∀ i, r < c_seq i := fun i ↦ by
      have hcod := hcodim (φ i).1
      dsimp only [c_seq]
      omega
    have htgt : ∀ i, closedBall (0 : Fin (d_seq i) → ℝ) 2 ×ˢ
        closedBall (0 : Fin (c_seq i) → ℝ) 2 ⊆ (e_seq i).target :=
      fun i ↦ htgt_pl (φ i).1 (φ i).2
    have hdisj : ∀ i, ∀ t ∈ K, f t ∉ (e_seq i).symm '' (closedBall 0 (3 / 2) ×ˢ {0}) := by
      intro i t htK hmem
      have hsub2 : (e_seq i).symm '' (closedBall 0 (3 / 2) ×ˢ {0}) ⊆ Y (φ i).1 := by
        refine (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
          Subset.rfl)).trans (hsub_pl (φ i).1 (φ i).2)
      exact hfK t htK (mem_iUnion.2 ⟨(φ i).1, hsub2 hmem⟩)
    have hLC : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    have hMet : TopologicalSpace.MetrizableSpace X :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable X
    let mX : MetricSpace X := @TopologicalSpace.metrizableSpaceMetric X _ hMet
    obtain ⟨g, hg_miss, hH⟩ := @countable_plaque_pushoff X mX hLC r K hK f
      d_seq c_seq e_seq hrc htgt hdisj
    refine ⟨g, fun t ht_union ↦ ?_, hH⟩
    obtain ⟨j, htj⟩ := mem_iUnion.1 ht_union
    rw [hcov_pl j] at htj
    obtain ⟨idx, ht_pl⟩ := mem_iUnion.1 htj
    obtain ⟨i, hi_eq⟩ := hφ_surj ⟨j, idx⟩
    let plaqueSet : Ι → Set X := fun p ↦ (e_pl p.1 p.2).symm '' (closedBall 0 1 ×ˢ {0})
    have hmiss_i : g t ∉ plaqueSet (φ i) := hg_miss i t
    rw [hi_eq] at hmiss_i
    exact hmiss_i ht_pl
  · have hempty : (⋃ j, Y j) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
      rw [hcov_pl j] at hxj
      obtain ⟨idx, _⟩ := mem_iUnion.1 hxj
      exact hΙ ⟨⟨j, idx⟩⟩
    exact ⟨f, fun t ↦ by simp [hempty], ⟨ContinuousMap.HomotopyRel.refl f K⟩⟩

end ManifoldPushoff

/-! ### General Smooth Manifold Complement Homotopy Theorems -/

section ComplementHomotopy

/-- Removing a finite union of $C^\infty$ embedded submanifolds of real codimension at least
$m \ge 1$ from a connected charted space $X$ leaves a nonempty complement. -/
theorem submanifoldComplement_nonempty
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    [ConnectedSpace X]
    {l m : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hm : 1 ≤ m) :
    Nonempty ↥(⋃ j, Y j)ᶜ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, hg, -⟩ := relative_cube_pushoff hY hcodim (r := 0) (by omega)
    isClosed_empty (ContinuousMap.const (I^(Fin 0)) x₀) (fun _ ht ↦ ht.elim)
  exact ⟨⟨g 0, hg 0⟩⟩

/-- Removing a finite union of $C^\infty$ embedded submanifolds of real codimension at least
$m \ge 2$ from a connected charted space $X$ leaves a path-connected complement. -/
theorem submanifoldComplement_pathConnectedSpace
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    [ConnectedSpace X]
    {l m : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hm : 2 ≤ m) :
    PathConnectedSpace ↥(⋃ j, Y j)ᶜ := by
  have hne : Nonempty ↥(⋃ j, Y j)ᶜ := submanifoldComplement_nonempty hY hcodim (by omega)
  have hLPC : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have hPC : PathConnectedSpace X := @PathConnectedSpace.of_locallyPathConnectedSpace X _ hLPC _
  refine @PathConnectedSpace.mk ↥(⋃ j, Y j)ᶜ _ hne fun x y ↦ ?_
  let γ : Path x.1 y.1 := (hPC.joined x.1 y.1).somePath
  let f : C(I^(Fin 1), X) := ⟨fun t ↦ γ (t 0), γ.continuous.comp (continuous_apply 0)⟩
  let K : Set (I^(Fin 1)) := {t | t 0 = 0 ∨ t 0 = 1}
  have hK_closed : IsClosed K :=
    (isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq (continuous_apply 0) continuous_const)
  have hfK : ∀ t ∈ K, f t ∈ (⋃ j, Y j)ᶜ := by
    rintro t (ht0 | ht1)
    · change γ (t 0) ∈ (⋃ j, Y j)ᶜ
      rw [ht0, γ.source]
      exact x.2
    · change γ (t 0) ∈ (⋃ j, Y j)ᶜ
      rw [ht1, γ.target]
      exact y.2
  obtain ⟨g, hg, ⟨H⟩⟩ := relative_cube_pushoff hY hcodim (r := 1) (by omega) hK_closed f hfK
  have hg_eq_f : ∀ t ∈ K, g t = f t := fun t ht ↦ by
    rw [← H.apply_one t, H.eq_fst 1 ht]
  refine ⟨{
    toFun := fun s ↦ ⟨g (fun _ ↦ s), hg (fun _ ↦ s)⟩
    continuous_toFun := (g.continuous.comp (continuous_pi fun _ ↦ continuous_id)).subtype_mk _
    source' := Subtype.ext ((hg_eq_f (fun _ ↦ 0) (Or.inl rfl)).trans γ.source)
    target' := Subtype.ext ((hg_eq_f (fun _ ↦ 1) (Or.inr rfl)).trans γ.target) }⟩

/-- Let $Y_1, \dots, Y_\ell \subset X$ be $C^\infty$ embedded submanifolds of real codimension at
least $m$. Then for every $k$ with $k + 2 \le m$ and every basepoint
$x_0 \in X \setminus \bigcup_j Y_j$, the inclusion $X \setminus \bigcup_j Y_j \hookrightarrow X$
induces a bijection on $\pi_k$. -/
theorem submanifoldComplement_homotopyGroup_bijective
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m k : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hk : k + 2 ≤ m)
    (x₀ : ↥(⋃ j, Y j)ᶜ) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin k) (y := x₀.1) (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl :
        π_ k ↥(⋃ j, Y j)ᶜ x₀ → π_ k X x₀.1) := by
  let ι : C(↥(⋃ j, Y j)ᶜ, X) := ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ
  have hι_x₀ : ι x₀ = x₀.1 := rfl
  constructor
  · intro a₀ a₁ hmap
    obtain ⟨q₀, rfl⟩ := Quotient.exists_rep a₀
    obtain ⟨q₁, rfl⟩ := Quotient.exists_rep a₁
    have hmap' : (⟦GenLoop.map ι hι_x₀ q₀⟧ : π_ k X x₀.1) = ⟦GenLoop.map ι hι_x₀ q₁⟧ :=
      (HomotopyGroup.map_mk ι hι_x₀ q₀).symm.trans (hmap.trans (HomotopyGroup.map_mk ι hι_x₀ q₁))
    obtain ⟨H_X⟩ := Quotient.exact hmap'
    let split_e := TauCeti.cubeSplitHomeomorph k
    let f : C(I^(Fin (k + 1)), X) :=
      H_X.toContinuousMap.comp (split_e : C(I^(Fin (k + 1)), I × I^(Fin k)))
    let K : Set (I^(Fin (k + 1))) := Cube.boundary (Fin (k + 1))
    have hK_closed : IsClosed K := Cube.isClosed_boundary
    have hfK : ∀ z ∈ K, f z ∈ (⋃ j, Y j)ᶜ := by
      intro z hz
      have hpb : split_e z ∈ TauCeti.Cube.prodBoundary (Fin k) :=
        (TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff (n := k)).2 hz
      rw [TauCeti.Cube.mem_prodBoundary_iff] at hpb
      change H_X (split_e z) ∈ (⋃ j, Y j)ᶜ
      rcases hpb with (hy0 | hy1) | hyb
      · rw [show split_e z = (0, (split_e z).2) from Prod.ext hy0 rfl, H_X.apply_zero,
          GenLoop.coe_map]
        exact (q₀ (split_e z).2).2
      · rw [show split_e z = (1, (split_e z).2) from Prod.ext hy1 rfl, H_X.apply_one,
          GenLoop.coe_map]
        exact (q₁ (split_e z).2).2
      · rw [show split_e z = ((split_e z).1, (split_e z).2) from rfl, H_X.eq_fst _ hyb]
        change (GenLoop.map ι hι_x₀ q₀) (split_e z).2 ∈ (⋃ j, Y j)ᶜ
        rw [GenLoop.boundary (GenLoop.map ι hι_x₀ q₀) _ hyb]
        exact x₀.2
    obtain ⟨g, hg, ⟨Φ⟩⟩ := relative_cube_pushoff hY hcodim (r := k + 1) (by omega) hK_closed f hfK
    have hg_eq_f : ∀ z ∈ K, g z = f z := fun z hz ↦ by
      rw [← Φ.apply_one z, Φ.eq_fst 1 hz]
    let H_U : C(I × I^(Fin k), ↥(⋃ j, Y j)ᶜ) :=
      ⟨fun y ↦ ⟨g (split_e.symm y), hg (split_e.symm y)⟩,
        (g.continuous.comp split_e.symm.continuous).subtype_mk _⟩
    refine Quotient.sound (GenLoop.homotopic_of_continuousMap H_U ?_ ?_ ?_)
    · intro t
      apply Subtype.ext
      have hmem : split_e.symm (0, t) ∈ K :=
        TauCeti.cubeSplitHomeomorph_symm_mem_boundary (TauCeti.Cube.mk_zero_mem_prodBoundary t)
      change g (split_e.symm (0, t)) = (q₀ t).1
      rw [hg_eq_f _ hmem]
      change H_X (split_e (split_e.symm (0, t))) = (q₀ t).1
      rw [split_e.apply_symm_apply, H_X.apply_zero, GenLoop.coe_map]
      rfl
    · intro t
      apply Subtype.ext
      have hmem : split_e.symm (1, t) ∈ K :=
        TauCeti.cubeSplitHomeomorph_symm_mem_boundary
          (TauCeti.Cube.mk_mem_prodBoundary (Or.inl rfl))
      change g (split_e.symm (1, t)) = (q₁ t).1
      rw [hg_eq_f _ hmem]
      change H_X (split_e (split_e.symm (1, t))) = (q₁ t).1
      rw [split_e.apply_symm_apply, H_X.apply_one, GenLoop.coe_map]
      rfl
    · intro s t htb
      apply Subtype.ext
      have hmem : split_e.symm (s, t) ∈ K :=
        TauCeti.cubeSplitHomeomorph_symm_mem_boundary
          (TauCeti.Cube.mk_mem_prodBoundary (Or.inr htb))
      change g (split_e.symm (s, t)) = x₀.1
      rw [hg_eq_f _ hmem]
      change H_X (split_e (split_e.symm (s, t))) = x₀.1
      rw [split_e.apply_symm_apply, H_X.eq_fst s htb]
      exact GenLoop.boundary (GenLoop.map ι hι_x₀ q₀) t htb
  · intro a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    let K : Set (I^(Fin k)) := Cube.boundary (Fin k)
    have hK_closed : IsClosed K := Cube.isClosed_boundary
    have hpK : ∀ t ∈ K, (p : C(I^(Fin k), X)) t ∈ (⋃ j, Y j)ᶜ := fun t ht ↦ by
      change p t ∈ (⋃ j, Y j)ᶜ
      rw [GenLoop.boundary p t ht]
      exact x₀.2
    obtain ⟨g, hg, ⟨H⟩⟩ := relative_cube_pushoff hY hcodim (r := k) (by omega)
      hK_closed (p : C(I^(Fin k), X)) hpK
    have hg_eq_p : ∀ t ∈ K, g t = p t := fun t ht ↦ by
      rw [← H.apply_one t, H.eq_fst 1 ht]
      rfl
    let q : GenLoop (Fin k) ↥(⋃ j, Y j)ᶜ x₀ :=
      ⟨⟨fun t ↦ ⟨g t, hg t⟩, g.continuous.subtype_mk _⟩,
        fun t ht ↦ Subtype.ext ((hg_eq_p t ht).trans (GenLoop.boundary p t ht))⟩
    refine ⟨⟦q⟧, (HomotopyGroup.map_mk ι hι_x₀ q).trans ?_⟩
    refine Quotient.sound ?_
    have hmap_eq : (GenLoop.map ι hι_x₀ q : C(I^(Fin k), X)) = g := by
      rw [GenLoop.coe_map]
      ext t
      rfl
    exact ⟨hmap_eq ▸ H.symm⟩

/-- Bundled equivalence $\pi_k(X \setminus \bigcup_j Y_j, x_0) \simeq \pi_k(X, x_0)$ induced by
inclusion whenever every $C^\infty$ embedded submanifold $Y_j$ has real codimension at least $m$
and $k + 2 \le m$. -/
def submanifoldComplement_homotopyGroupEquiv
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m k : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hk : k + 2 ≤ m)
    (x₀ : ↥(⋃ j, Y j)ᶜ) :
    π_ k ↥(⋃ j, Y j)ᶜ x₀ ≃ π_ k X x₀.1 :=
  Equiv.ofBijective
    (HomotopyGroup.map (N := Fin k) (y := x₀.1) (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl)
    (submanifoldComplement_homotopyGroup_bijective hY hcodim hk x₀)

@[simp]
theorem submanifoldComplement_homotopyGroupEquiv_apply
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m k : ℕ} {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hk : k + 2 ≤ m)
    (x₀ : ↥(⋃ j, Y j)ᶜ) (a : π_ k ↥(⋃ j, Y j)ᶜ x₀) :
    submanifoldComplement_homotopyGroupEquiv hY hcodim hk x₀ a =
      HomotopyGroup.map (N := Fin k) (y := x₀.1) (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl a :=
  Equiv.ofBijective_apply _ _ a

/-- Bundled group isomorphism $\pi_k(X \setminus \bigcup_j Y_j, x_0) \simeq^* \pi_k(X, x_0)$ for
$k \ge 1$ (`[NeZero k]`) and $k + 2 \le m$. -/
def submanifoldComplement_homotopyGroupMulEquiv
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m k : ℕ} [NeZero k] {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hk : k + 2 ≤ m)
    (x₀ : ↥(⋃ j, Y j)ᶜ) :
    π_ k ↥(⋃ j, Y j)ᶜ x₀ ≃* π_ k X x₀.1 :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin k) (y := x₀.1) (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl)
    (by
      have hbij := submanifoldComplement_homotopyGroup_bijective hY hcodim hk x₀
      refine ⟨fun a b hab ↦ hbij.1 ?_, fun b ↦ ?_⟩
      · exact (((HomotopyGroup.mapHom_apply (N := Fin k) (y := x₀.1)
          (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl a).symm.trans hab).trans
          (HomotopyGroup.mapHom_apply (N := Fin k) (y := x₀.1)
            (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl b))
      · obtain ⟨a, ha⟩ := hbij.2 b
        exact ⟨a, (HomotopyGroup.mapHom_apply (N := Fin k) (y := x₀.1)
          (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl a).trans ha⟩)

@[simp]
theorem submanifoldComplement_homotopyGroupMulEquiv_apply
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
    {l m k : ℕ} [NeZero k] {Y : Fin l → Set X} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E)
    (hk : k + 2 ≤ m)
    (x₀ : ↥(⋃ j, Y j)ᶜ) (a : π_ k ↥(⋃ j, Y j)ᶜ x₀) :
    submanifoldComplement_homotopyGroupMulEquiv hY hcodim hk x₀ a =
      HomotopyGroup.map (N := Fin k) (y := x₀.1) (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl a :=
  HomotopyGroup.mapHom_apply (N := Fin k) (y := x₀.1)
    (ContinuousMap.subtypeVal (⋃ j, Y j)ᶜ) rfl a

end ComplementHomotopy

/-! ### Homotopy Connectivity of Complex and Real Non-Nilpotent Matrices -/

section NonNilpotentOperatorNorm

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

local instance instFiniteDimensionalComplexMatrixReal (d : ℕ) :
    FiniteDimensional ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Matrix (Fin d) (Fin d) ℂ)

private lemma nonNilpotentMatrices_eq_compl {d l : ℕ}
    {Y : Fin l → Set (Matrix (Fin d) (Fin d) ℂ)} (hU_eq : nilpotentMatrices d = ⋃ j, Y j) :
    nonNilpotentMatrices d = (⋃ j, Y j)ᶜ :=
  Set.ext fun A ↦ by
    rw [mem_nonNilpotentMatrices_iff, ← mem_nilpotentMatrices_iff, hU_eq, mem_compl_iff]

private lemma realNonNilpotentMatrices_eq_compl {d l : ℕ}
    {Y : Fin l → Set (Matrix (Fin d) (Fin d) ℝ)} (hU_eq : realNilpotentMatrices d = ⋃ j, Y j) :
    realNonNilpotentMatrices d = (⋃ j, Y j)ᶜ :=
  Set.ext fun A ↦ by
    rw [mem_realNonNilpotentMatrices_iff, ← mem_realNilpotentMatrices_iff, hU_eq, mem_compl_iff]

private lemma submanifoldComplement_isHomotopyKConnected_of_contractible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {l m k : ℕ} {Y : Fin l → Set E} {dimY : Fin l → ℕ}
    (hY : ∀ j, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : ℕ∞ω) (dimY j) (Y j))
    (hcodim : ∀ j, dimY j + m ≤ Module.finrank ℝ E) (hk : k + 2 ≤ m) :
    IsHomotopyKConnected k ↥(⋃ j, Y j)ᶜ := by
  rw [isHomotopyKConnected_iff]
  refine ⟨submanifoldComplement_pathConnectedSpace hY hcodim (by omega), fun j hjk x₀ ↦ ?_⟩
  have hbij := submanifoldComplement_homotopyGroup_bijective hY hcodim (k := j) (by omega) x₀
  exact ⟨fun a b ↦ hbij.1 (Subsingleton.elim _ _)⟩

private lemma nonNilpotentMatrices_nonempty_op {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(nonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := complex_nilpotentCone_union_submanifolds d
  rw [nonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_nonempty hY hcodim (by omega)

private lemma nonNilpotentMatrices_pathConnected_op {d : ℕ} (hd : 1 ≤ d) :
    PathConnectedSpace ↥(nonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := complex_nilpotentCone_union_submanifolds d
  suffices PathConnectedSpace ↥(⋃ j, Y j)ᶜ by rwa [nonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_pathConnectedSpace hY hcodim (by omega)

private lemma nonNilpotentMatrices_isHomotopyKConnected_op {d k : ℕ} (hk : k + 2 ≤ 2 * d) :
    IsHomotopyKConnected k ↥(nonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := complex_nilpotentCone_union_submanifolds d
  suffices IsHomotopyKConnected k ↥(⋃ j, Y j)ᶜ by rwa [nonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_isHomotopyKConnected_of_contractible hY hcodim hk

private lemma realNonNilpotentMatrices_nonempty_op {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(realNonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := real_nilpotentCone_union_submanifolds d
  rw [realNonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_nonempty hY hcodim hd

private lemma realNonNilpotentMatrices_pathConnected_op {d : ℕ} (hd : 2 ≤ d) :
    PathConnectedSpace ↥(realNonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := real_nilpotentCone_union_submanifolds d
  suffices PathConnectedSpace ↥(⋃ j, Y j)ᶜ by rwa [realNonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_pathConnectedSpace hY hcodim hd

private lemma realNonNilpotentMatrices_isHomotopyKConnected_op {d k : ℕ} (hk : k + 2 ≤ d) :
    IsHomotopyKConnected k ↥(realNonNilpotentMatrices d) := by
  obtain ⟨l, Y, dimY, hU_eq, hY, hcodim⟩ := real_nilpotentCone_union_submanifolds d
  suffices IsHomotopyKConnected k ↥(⋃ j, Y j)ᶜ by rwa [realNonNilpotentMatrices_eq_compl hU_eq]
  exact submanifoldComplement_isHomotopyKConnected_of_contractible hY hcodim hk

end NonNilpotentOperatorNorm

section NonNilpotentConnectivity

private lemma transport_subtype_top {α : Type*} {S : Set α}
    (P : TopologicalSpace ↥S → Prop) {t₁ t₂ : TopologicalSpace α} (h : t₁ = t₂)
    (hp : P (@instTopologicalSpaceSubtype α (· ∈ S) t₁)) :
    P (@instTopologicalSpaceSubtype α (· ∈ S) t₂) :=
  h ▸ hp

/-- The space $\mathcal{M}_d$ of complex $d \times d$ non-nilpotent matrices is nonempty for all
$d \ge 1$. -/
theorem nonNilpotentMatrices_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(nonNilpotentMatrices d) :=
  nonNilpotentMatrices_nonempty_op hd

/-- The space $\mathcal{M}_d$ of complex $d \times d$ non-nilpotent matrices is path-connected for
all $d \ge 1$. -/
theorem nonNilpotentMatrices_pathConnectedSpace {d : ℕ} (hd : 1 ≤ d) :
    PathConnectedSpace ↥(nonNilpotentMatrices d) :=
  transport_subtype_top (fun t ↦ @PathConnectedSpace ↥(nonNilpotentMatrices d) t)
    (@Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) _ _ ℂ _)
    (nonNilpotentMatrices_pathConnected_op hd)

/-- The space $\mathcal{M}_d = \mathbb{C}^{d \times d} \setminus \mathcal{P}_d$ of complex
$d \times d$ non-nilpotent matrices is homotopy $k$-connected whenever $k + 2 \le 2d$. -/
theorem nonNilpotentMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ 2 * d) :
    IsHomotopyKConnected k ↥(nonNilpotentMatrices d) :=
  transport_subtype_top (fun t ↦ @IsHomotopyKConnected k ↥(nonNilpotentMatrices d) t)
    (@Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) _ _ ℂ _)
    (nonNilpotentMatrices_isHomotopyKConnected_op hk)

/-- The space $\mathcal{M}_d^{\mathbb{R}}$ of real $d \times d$ non-nilpotent matrices is nonempty
for all $d \ge 1$. -/
theorem realNonNilpotentMatrices_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(realNonNilpotentMatrices d) :=
  realNonNilpotentMatrices_nonempty_op hd

/-- The space $\mathcal{M}_d^{\mathbb{R}}$ of real $d \times d$ non-nilpotent matrices is
path-connected for all $d \ge 2$. -/
theorem realNonNilpotentMatrices_pathConnectedSpace {d : ℕ} (hd : 2 ≤ d) :
    PathConnectedSpace ↥(realNonNilpotentMatrices d) :=
  transport_subtype_top (fun t ↦ @PathConnectedSpace ↥(realNonNilpotentMatrices d) t)
    (@Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) _ _ ℝ _)
    (realNonNilpotentMatrices_pathConnected_op hd)

/-- The space
$\mathcal{M}_d^{\mathbb{R}} = \mathbb{R}^{d \times d} \setminus \mathcal{P}_d^{\mathbb{R}}$ of real
$d \times d$ non-nilpotent matrices is homotopy $k$-connected whenever $k + 2 \le d$. -/
theorem realNonNilpotentMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ d) :
    IsHomotopyKConnected k ↥(realNonNilpotentMatrices d) :=
  transport_subtype_top (fun t ↦ @IsHomotopyKConnected k ↥(realNonNilpotentMatrices d) t)
    (@Matrix.linftyOpTopologicalSpace_eq (Fin d) (Fin d) _ _ ℝ _)
    (realNonNilpotentMatrices_isHomotopyKConnected_op hk)

end NonNilpotentConnectivity

end Papers.arxiv_2405_06190
