module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04948.EuclideanWeakTiling
public import Papers.arxiv_2410_04948.LonelyWeakTile

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum.Prime

/-!
# Headline Lonely Weak Tile Theorems in $\mathbb{Z}^5$ and $\mathbb{R}^5$

This module assembles the final Section 3 lifting theorems (`main.tex:398–410`) of Kiss, Londner,
Matolcsi, and Somlai, *A lonely weak tile* (`arXiv:2410.04948`), under standard Lean axioms:

1. **Lifted Lonely Weak Tiles**: `lonelySetProdZMod`, `lonelySetZ5` ($P(k) \subset \mathbb{Z}^5$),
   and `lonelySetR5` ($C(k) = P(k) + [0, 1)^5 \subset \mathbb{R}^5$).
2. **Headline Theorems**:
   - `lonelyWeakTile_Z5` and `exists_lonelyWeakTile_Z5`: $P(k)$ pd-tiles $\mathbb{Z}^5$ (via the
     Fejér-tapered periodic weight) and weakly tiles $P(k)^c$, yet is neither a tile nor spectral.
   - `lonelyWeakTile_R5` and `exists_lonelyWeakTile_R5`: $C(k) \subset \mathbb{R}^5$ is bounded
     and measurable with positive finite Lebesgue measure, pd-tiles $\mathbb{R}^5$, weakly tiles
     its complement $C(k)^c$, is not a translational tile, and is not a spectral set.
   - `exists_lonelyWeakTile_R5_open_and_closed`: open ($P(k) + (0, 1)^5$) and compact/closed
     ($P(k) + [0, 1]^5$) realizations (`main.tex:180`).
3. **Erratum Counterexample (`main.tex:405`)**:
   `not_isPositiveDefiniteZ_boxPeriodicWeight_of_ne_univ`
   and `not_isPositiveDefiniteZ_boxPeriodicWeight_lonelySet` show that for every $k \ge 2$ and
   every pd-tiling weight $w$ of $P_t$, the literal box-cut weight $w(k) = w * 1_{(6pk\mathbb{Z})^4
   \times (6qk\mathbb{Z})}$ fails positive definiteness (even though it still gives a weak tiling of
   the complement and is repaired to a genuine pd-tiling weight by `fejerPeriodicWeight`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_04948

/-- Image of the finite-group lonely weak tile $P_t \subseteq G \times H$ inside
$\mathbb{Z}_{6p}^4 \times \mathbb{Z}_{6q}$ under the CRT isomorphism `groupEAddEquiv`. -/
noncomputable def lonelySetProdZMod {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    Set (ProdZMod (boxDims p q)) :=
  groupEAddEquiv hp3 hq '' lonelySet p q (by omega) v

theorem lonelySetProdZMod_def {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    lonelySetProdZMod hp3 hq v = groupEAddEquiv hp3 hq '' lonelySet p q (by omega) v := by rfl

/-- The lifted discrete subset $P(k) = P + T(k) \subset \mathbb{Z}^5$ (`main.tex:403–404`). -/
noncomputable def lonelySetZ5 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) (k : ℕ) :
    Set (Fin 5 → ℤ) :=
  liftedSet (boxDims p q) (lonelySetProdZMod hp3 hq v) k

theorem lonelySetZ5_def {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) (k : ℕ) :
    lonelySetZ5 hp3 hq v k = liftedSet (boxDims p q) (lonelySetProdZMod hp3 hq v) k := by rfl

/-- The Euclidean lonely weak tile $C(k) = P(k) + [0, 1)^5 \subset \mathbb{R}^5$
(`main.tex:409`). -/
noncomputable def lonelySetR5 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 5)) :=
  cubeUnion (lonelySetZ5 hp3 hq v k)

theorem lonelySetR5_def {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) (k : ℕ) :
    lonelySetR5 hp3 hq v k = cubeUnion (lonelySetZ5 hp3 hq v k) := by rfl

private theorem volume_cubeUnion_of_finite {d : ℕ} {Q : Set (Fin d → ℤ)} (hfin : Q.Finite) :
    volume (cubeUnion Q) = (hfin.toFinset.card : ℝ≥0∞) := by
  have hcoe : (hfin.toFinset : Set (Fin d → ℤ)) = Q := hfin.coe_toFinset
  rw [← volume_cubeUnion_finset hfin.toFinset, hcoe]

/-- **Main $\mathbb{Z}^5$ Theorem** (`main.tex:402–406`): for primes $p > 3$ and $q > 6p^4$ and
any basis $v$ of $\mathbb{Z}_p^4$, for all sufficiently large $k$, the finite set $P(k) \subset
\mathbb{Z}^5$ pd-tiles $\mathbb{Z}^5$ (via the Fejér-tapered periodic weight) and weakly tiles
$P(k)^c$, yet is neither a tile nor spectral in $\mathbb{Z}^5$. -/
theorem lonelyWeakTile_Z5 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      (lonelySetZ5 hp3 hq v k).Finite ∧ (lonelySetZ5 hp3 hq v k).Nonempty ∧
        PdTilesZ (lonelySetZ5 hp3 hq v k) ∧
        WeaklyTilesComplementZ (lonelySetZ5 hp3 hq v k) ∧
        ¬ IsTileZ (lonelySetZ5 hp3 hq v k) ∧
        ¬ IsSpectralZ (lonelySetZ5 hp3 hq v k) := by
  have : NeZero p := ⟨by omega⟩
  have hq0 : q ≠ 0 := by
    have : 0 < 6 * p ^ 4 := by positivity
    omega
  have : NeZero q := ⟨hq0⟩
  obtain ⟨hpd, _, hnt, hns⟩ := lonelyWeakTile_finite hp3 hq v
  have hne : (lonelySetProdZMod hp3 hq v).Nonempty :=
    (nonempty_lonelySet p q (by omega) v).image _
  have hpd' : PdTilesWeakly (lonelySetProdZMod hp3 hq v) :=
    (pdTilesWeakly_image_addEquiv_iff (groupEAddEquiv hp3 hq) _).mpr hpd
  have hnt' : ¬ IsTile (lonelySetProdZMod hp3 hq v) :=
    fun h ↦ hnt ((isTile_image_addEquiv_iff (groupEAddEquiv hp3 hq) _).mp h)
  have hns' : ¬ IsSpectral (lonelySetProdZMod hp3 hq v) :=
    fun h ↦ hns ((isSpectral_image_addEquiv_iff (groupEAddEquiv hp3 hq) _).mp h)
  obtain ⟨K₁, hK₁, hntZ⟩ := not_isTileZ_liftedSet_of_not_isTile hne hnt'
  obtain ⟨K₂, hK₂, hnsZ⟩ := not_isSpectralZ_liftedSet_of_not_isSpectral hne hns'
  refine ⟨max K₁ K₂, le_trans hK₁ (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos 0)
    (le_trans hK₁ (le_trans (le_max_left _ _) hk))
  have hfin : (lonelySetZ5 hp3 hq v k).Finite := by
    rw [lonelySetZ5_def, ← coe_liftedFinset]; exact Finset.finite_toSet _
  have hneZ : (lonelySetZ5 hp3 hq v k).Nonempty := by
    rcases hne with ⟨g, hg⟩
    refine ⟨boxSection (boxDims p q) g, ?_⟩
    rw [lonelySetZ5_def, mem_liftedSet_iff]
    refine ⟨fun j ↦ ?_, by rwa [projZMod_boxSection]⟩
    have hb := boxSection_mem_box (boxDims p q) g j
    have hle : (boxDims p q j : ℤ) ≤ ((k * boxDims p q j : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hk_pos)
    exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩
  have hpdZ := pdTilesZ_liftedSet_of_pdTilesWeakly hk_pos hpd'
  exact ⟨hfin, hneZ, hpdZ, hpdZ.weaklyTilesComplementZ,
    hntZ k (le_trans (le_max_left _ _) hk), hnsZ k (le_trans (le_max_right _ _) hk)⟩

/-- **Main $\mathbb{R}^5$ Theorem** (`main.tex:124, 180, 409`): for primes $p > 3$ and $q > 6p^4$
and any basis $v$ of $\mathbb{Z}_p^4$, for all sufficiently large $k$, the finite union of unit
cubes $C(k) = P(k) + [0, 1)^5 \subset \mathbb{R}^5$ is bounded and measurable with positive finite
volume, pd-tiles $\mathbb{R}^5$, weakly tiles its complement $C(k)^c$, is not a translational tile
of $\mathbb{R}^5$, and is not a spectral set in $\mathbb{R}^5$. -/
theorem lonelyWeakTile_R5 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      MeasurableSet (lonelySetR5 hp3 hq v k) ∧
        Bornology.IsBounded (lonelySetR5 hp3 hq v k) ∧
        0 < volume (lonelySetR5 hp3 hq v k) ∧
        volume (lonelySetR5 hp3 hq v k) < ⊤ ∧
        PdTilesR (lonelySetR5 hp3 hq v k) ∧
        WeaklyTilesComplementR (lonelySetR5 hp3 hq v k) ∧
        ¬ IsTranslationalTile (lonelySetR5 hp3 hq v k) ∧
        ¬ IsSpectralSet (lonelySetR5 hp3 hq v k) := by
  obtain ⟨K, hK, hZ⟩ := lonelyWeakTile_Z5 hp3 hq v
  refine ⟨K, hK, fun k hk ↦ ?_⟩
  obtain ⟨hfin, hne, hpdZ, _, hntZ, hnsZ⟩ := hZ k hk
  have hvol : volume (lonelySetR5 hp3 hq v k) = (hfin.toFinset.card : ℝ≥0∞) := by
    rw [lonelySetR5_def, volume_cubeUnion_of_finite hfin]
  have hpos : 0 < volume (lonelySetR5 hp3 hq v k) := by
    rw [hvol]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne))
  have hlt : volume (lonelySetR5 hp3 hq v k) < ⊤ := by
    rw [hvol]; exact ENNReal.natCast_lt_top _
  have hpdR := pdTilesR_cubeUnion_of_pdTilesZ hpdZ
  exact ⟨measurableSet_cubeUnion _, isBounded_cubeUnion hfin, hpos, hlt, hpdR,
    hpdR.weaklyTilesComplementR,
    not_isTranslationalTile_cubeUnion_of_not_isTileZ hntZ,
    not_isSpectralSet_cubeUnion_of_not_isSpectralZ hfin hnsZ⟩

/-- **Open and closed variants in $\mathbb{R}^5$** (`main.tex:180`): the lonely weak tile in
$\mathbb{R}^5$ can be taken to be either open ($P(k) + (0, 1)^5$) or compact/closed
($P(k) + [0, 1]^5$). -/
theorem exists_lonelyWeakTile_R5_open_and_closed :
    (∃ U : Set (EuclideanSpace ℝ (Fin 5)), IsOpen U ∧ Bornology.IsBounded U ∧
      0 < volume U ∧ volume U < ⊤ ∧ WeaklyTilesComplementR U ∧
      ¬ IsTranslationalTile U ∧ ¬ IsSpectralSet U) ∧
    (∃ F : Set (EuclideanSpace ℝ (Fin 5)), IsCompact F ∧ IsClosed F ∧
      0 < volume F ∧ volume F < ⊤ ∧ WeaklyTilesComplementR F ∧
      ¬ IsTranslationalTile F ∧ ¬ IsSpectralSet F) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3761) := ⟨by norm_num⟩
  let v : Module.Basis (Fin 4) (ZMod 5) (GroupH 5) := Pi.basisFun (ZMod 5) (Fin 4)
  obtain ⟨K, _, hZ⟩ := lonelyWeakTile_Z5 (p := 5) (q := 3761) (by decide) (by norm_num) v
  obtain ⟨hfin, hne, hpdZ, _, hntZ, hnsZ⟩ := hZ K le_rfl
  let Q := lonelySetZ5 (p := 5) (q := 3761) (by decide) (by norm_num) v K
  have hvolC : volume (cubeUnion Q) = (hfin.toFinset.card : ℝ≥0∞) :=
    volume_cubeUnion_of_finite hfin
  have hposC : 0 < volume (cubeUnion Q) := by
    rw [hvolC]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne))
  have hltC : volume (cubeUnion Q) < ⊤ := by rw [hvolC]; exact ENNReal.natCast_lt_top _
  have hwtC := (pdTilesR_cubeUnion_of_pdTilesZ hpdZ).weaklyTilesComplementR
  have hntC := not_isTranslationalTile_cubeUnion_of_not_isTileZ hntZ
  have hnsC := not_isSpectralSet_cubeUnion_of_not_isSpectralZ hfin hnsZ
  have haeO := openCubeUnion_ae_eq_cubeUnion Q
  have haeF := cubeUnion_ae_eq_closedCubeUnion Q
  refine ⟨⟨openCubeUnion Q, isOpen_openCubeUnion Q, isBounded_openCubeUnion hfin, ?_, ?_, ?_, ?_,
      ?_⟩,
    ⟨closedCubeUnion Q, isCompact_closedCubeUnion hfin, isClosed_closedCubeUnion hfin, ?_, ?_, ?_,
      ?_, ?_⟩⟩
  · rwa [measure_congr haeO]
  · rwa [measure_congr haeO]
  · exact weaklyTilesComplementR_congr_ae (measurableSet_openCubeUnion Q)
      (isBounded_openCubeUnion hfin) haeO.symm hwtC
  · exact fun h ↦ hntC (h.congr_ae (measurableSet_cubeUnion Q) haeO)
  · exact fun h ↦ hnsC (h.congr_ae (measurableSet_cubeUnion Q) haeO)
  · rwa [← measure_congr haeF]
  · rwa [← measure_congr haeF]
  · exact weaklyTilesComplementR_congr_ae (measurableSet_closedCubeUnion Q)
      (isBounded_closedCubeUnion hfin) haeF hwtC
  · exact fun h ↦ hntC (h.congr_ae (measurableSet_cubeUnion Q) haeF.symm)
  · exact fun h ↦ hnsC (h.congr_ae (measurableSet_cubeUnion Q) haeF.symm)

/-- Concrete non-vacuity instantiation of a lonely weak tile in $\mathbb{Z}^5$ (taking $p = 5$,
$q = 3761$, and the standard basis of $\mathbb{Z}_5^4$). -/
theorem exists_lonelyWeakTile_Z5 :
    ∃ Q : Set (Fin 5 → ℤ), Q.Finite ∧ Q.Nonempty ∧
      PdTilesZ Q ∧ WeaklyTilesComplementZ Q ∧ ¬ IsTileZ Q ∧ ¬ IsSpectralZ Q := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3761) := ⟨by norm_num⟩
  let v : Module.Basis (Fin 4) (ZMod 5) (GroupH 5) := Pi.basisFun (ZMod 5) (Fin 4)
  obtain ⟨K, _, hK⟩ := lonelyWeakTile_Z5 (p := 5) (q := 3761) (by decide) (by norm_num) v
  exact ⟨_, hK K le_rfl⟩

/-- Concrete non-vacuity instantiation answering the Kolountzakis–Lev–Matolcsi question
(`main.tex:124, 180, 409`): there exists a bounded measurable set $C \subset \mathbb{R}^5$ of
positive finite Lebesgue measure which pd-tiles $\mathbb{R}^5$ and weakly tiles its complement
$C^c$, yet is neither a translational tile nor a spectral set in $\mathbb{R}^5$. -/
theorem exists_lonelyWeakTile_R5 :
    ∃ C : Set (EuclideanSpace ℝ (Fin 5)),
      MeasurableSet C ∧ Bornology.IsBounded C ∧ 0 < volume C ∧ volume C < ⊤ ∧
      PdTilesR C ∧ WeaklyTilesComplementR C ∧ ¬ IsTranslationalTile C ∧ ¬ IsSpectralSet C := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3761) := ⟨by norm_num⟩
  let v : Module.Basis (Fin 4) (ZMod 5) (GroupH 5) := Pi.basisFun (ZMod 5) (Fin 4)
  obtain ⟨K, _, hK⟩ := lonelyWeakTile_R5 (p := 5) (q := 3761) (by decide) (by norm_num) v
  exact ⟨_, hK K le_rfl⟩

/-- **General Erratum Witness for `main.tex:405`**: for any proper subset $P_G \subsetneq
\prod_j \mathbb{Z}_{N_j}$, any pd-tiling weight $w_G$ of $P_G$, and any $k \ge 2$, the literal
box-cut periodic weight $w(k) = w_G * 1_{k N \mathbb{Z}^d}$ (`boxPeriodicWeight`) is not positive
definite on $\mathbb{Z}^d$ (violating Hermitian symmetry $w(-z) = w(z)$ at some $g \ne 0$ with
$w_G(g) > 0$). -/
theorem not_isPositiveDefiniteZ_boxPeriodicWeight_of_ne_univ {d : ℕ} {N : Fin d → ℕ}
    [∀ j, NeZero (N j)] {P_G : Set (ProdZMod N)} (hproper : P_G ≠ Set.univ)
    {w_G : ProdZMod N → ℝ} (hw : IsPdTilingWeight P_G w_G) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPositiveDefiniteZ (boxPeriodicWeight N k w_G) := by
  classical
  rcases (isPdTilingWeight_iff P_G w_G).mp hw with ⟨hw_nn, hw0, hconv, _⟩
  have hex_g : ∃ g : ProdZMod N, g ≠ 0 ∧ 0 < w_G g := by
    by_contra hno
    push Not at hno
    have hw_zero (g : ProdZMod N) (hg : g ≠ 0) : w_G g = 0 := le_antisymm (hno g hg) (hw_nn g)
    have hP_univ : P_G = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      have hx := congr_fun hconv u
      rw [AddChar.discreteConv_apply, setIndicator_univ] at hx
      rw [Finset.sum_eq_single u] at hx
      · rw [sub_self, hw0, Complex.ofReal_one, mul_one] at hx
        by_contra hu
        rw [setIndicator_apply, Set.indicator_of_notMem hu] at hx
        exact zero_ne_one hx
      · intro y _ hy
        have hne : u - y ≠ 0 := sub_ne_zero.mpr hy.symm
        rw [hw_zero (u - y) hne, Complex.ofReal_zero, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ u)).elim
    exact hproper hP_univ
  obtain ⟨g, hg_ne, hwg_pos⟩ := hex_g
  intro hpd
  rw [isPositiveDefiniteZ_iff] at hpd
  let z0 : Fin d → ℤ := 0
  let z1 : Fin d → ℤ := boxSection N g
  have hne : z0 ≠ z1 := fun hEq ↦ hg_ne (by
    have := congrArg (projZMod N) hEq
    simpa [z0, z1, projZMod_boxSection] using this.symm)
  have hval_box (u : ProdZMod N) : boxPeriodicWeight N k w_G (boxSection N u) = w_G u := by
    rw [boxPeriodicWeight_apply, ite_eq_left_iff.mpr fun hnot ↦ ?_, projZMod_boxSection]
    exfalso
    apply hnot
    intro j
    have hb := boxSection_mem_box N u j
    have hlt : boxSection N u j < ((k * N j : ℕ) : ℤ) :=
      lt_of_lt_of_le hb.2 (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
    rw [Int.emod_eq_of_lt hb.1 hlt]
    exact hb.2
  have h00 : boxPeriodicWeight N k w_G (z0 - z0) = 1 := by
    rw [sub_self]; exact boxPeriodicWeight_zero hw0
  have h11 : boxPeriodicWeight N k w_G (z1 - z1) = 1 := by
    rw [sub_self]; exact boxPeriodicWeight_zero hw0
  have h10 : boxPeriodicWeight N k w_G (z1 - z0) = w_G g := by
    rw [sub_zero]; exact hval_box g
  have h01 : boxPeriodicWeight N k w_G (z0 - z1) = 0 := by
    rw [zero_sub, boxPeriodicWeight_apply, ite_eq_right_iff.mpr fun hall ↦ ?_]
    exfalso
    have hex_j : ∃ j : Fin d, g j ≠ 0 := by
      by_contra h
      push Not at h
      exact hg_ne (funext h)
    obtain ⟨j, hj⟩ := hex_j
    have hgj_pos : 0 < (g j).val := Nat.pos_of_ne_zero fun h0 ↦ hj (by
      have := ZMod.natCast_zmod_val (g j); rw [h0, Nat.cast_zero] at this; exact this.symm)
    have hgj_lt : (g j).val < N j := ZMod.val_lt (g j)
    have hmod_lt := hall j
    change (-(boxSection N g j)) % ((k * N j : ℕ) : ℤ) < (N j : ℤ) at hmod_lt
    rw [boxSection_apply] at hmod_lt
    have hM_eq : (-((g j).val : ℤ)) % ((k * N j : ℕ) : ℤ) =
        ((k * N j - (g j).val : ℕ) : ℤ) := by
      have hle : (g j).val ≤ k * N j :=
        le_trans hgj_lt.le (Nat.le_mul_of_pos_left _ (by omega))
      have hadd : -((g j).val : ℤ) + ((k * N j : ℕ) : ℤ) =
          ((k * N j - (g j).val : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]; ring
      rw [← Int.add_emod_right, hadd, Int.emod_eq_of_lt (Nat.cast_nonneg _)]
      exact Nat.cast_lt.mpr (by omega)
    rw [hM_eq] at hmod_lt
    have hlt_nat : k * N j - (g j).val < N j := Nat.cast_lt.mp hmod_lt
    have h2N : 2 * N j ≤ k * N j := Nat.mul_le_mul_right (N j) hk
    omega
  have him := (hpd {z0, z1} (fun x ↦ if x = z0 then 1 else Complex.I)).2
  simp only [Finset.sum_pair hne, ↓reduceIte, hne.symm, h00, h11, h10, h01, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.star_def, map_one, Complex.conj_I, mul_one, one_mul, mul_zero,
    add_zero, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at him
  linarith

/-- Specialization of the `main.tex:405` erratum to the paper's exact lonely weak tile $P_t$:
for any pd-tiling weight $w$ of $P_t$ and any $k \ge 2$, $w(k) = w * 1_{(6pk\mathbb{Z})^4 \times
(6qk\mathbb{Z})}$ is not positive definite on $\mathbb{Z}^5$. -/
theorem not_isPositiveDefiniteZ_boxPeriodicWeight_lonelySet {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p))
    {w_G : ProdZMod (boxDims p q) → ℝ} (hw : IsPdTilingWeight (lonelySetProdZMod hp3 hq v) w_G)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPositiveDefiniteZ (boxPeriodicWeight (boxDims p q) k w_G) := by
  have : NeZero p := ⟨by omega⟩
  have hq0 : q ≠ 0 := by
    have : 0 < 6 * p ^ 4 := by positivity
    omega
  have : NeZero q := ⟨hq0⟩
  refine not_isPositiveDefiniteZ_boxPeriodicWeight_of_ne_univ ?_ hw hk
  intro huniv
  have htile : IsTile (lonelySetProdZMod hp3 hq v) := by
    rw [huniv, isTile_iff]
    refine ⟨{0}, (isTileWith_iff_unique_translate _ _).mpr ⟨⟨0, Set.mem_univ 0⟩, fun e ↦ ?_⟩⟩
    exact ⟨0, ⟨Set.mem_singleton 0, Set.mem_univ _⟩, fun m hm ↦ Set.mem_singleton_iff.mp hm.1⟩
  exact not_isTile_lonelySet p q (by omega) v
    ((isTile_image_addEquiv_iff (groupEAddEquiv hp3 hq) _).mp htile)

end Papers.arxiv_2410_04948
