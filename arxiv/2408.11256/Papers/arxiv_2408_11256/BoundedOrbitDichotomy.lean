module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.EquipotentialTopology

import PaperLib.Topology.JordanCurve.JordanDomainCover
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Connectivity Dichotomy for $\partial I(H_{K,\theta,c})$ and $BO(H_{K,\theta,c})$ (Theorem 1.2)

Formalization of Theorem 1.2 (`\label{thm:conn}`) of Broderius and Fletcher, *An analogue of
Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard Lean axioms:

- If $c \in \mathcal{M}_{K,\theta}$, then both $BO(H_{K,\theta,c})$ and
  $\partial I(H_{K,\theta,c})$ are connected (`isConnected_boundedOrbitSet_of_mem_mandelbrotQR`,
  `isConnected_frontier_escapingSet_of_mem_mandelbrotQR`).
- If $c \notin \mathcal{M}_{K,\theta}$, symbolic dynamics on the two inverse branches $g_1, g_2$
  mapping $X_0 = \overline{\mathbb{C} \setminus U(t_1)}$ ($t_1 = \frac{3}{2} t_0$) onto the two
  disks $Y_1, Y_2$ bounded by $E(t_1 / 2)$ produces an injective Cantor family of connected
  components of $BO(H_{K,\theta,c})$ indexed by $\{0, 1\}^{\mathbb{N}}$
  (`exists_injective_cantor_connectedComponents_boundedOrbitSet`), whence both
  $BO(H_{K,\theta,c})$ and $\partial I(H_{K,\theta,c})$ have uncountably many connected components
  (`uncountable_connectedComponents_frontier_escapingSet_of_notMem_mandelbrotQR`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti
open scoped BigOperators

/-! ### 1. Equipotential Intersection Characterization of $BO(H_{K,\theta,c})$ -/

private lemma qrGreen_iterate_qrQuad_bo {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (n : ℕ) (z : ℂ) :
    qrGreen K θ c ((qrQuad K θ c)^[n] z) = (2 : ℝ) ^ n * qrGreen K θ c z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qrGreen_qrQuad hK θ c, ih, pow_succ']; ring

/-- **Equation (13)** (`\label{eq:bointersection}`):
$BO(H_{K,\theta,c}) = \bigcap_{t > 0} (\mathbb{C} \setminus U_{K,\theta,c}(t))$. -/
theorem boundedOrbitSet_eq_iInter_pos_compl_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    boundedOrbitSet (qrQuad K θ c) =
      ⋂ (t : {t : ℝ // 0 < t}), (superlevelSet K θ c t.1)ᶜ := by
  ext z
  simp only [mem_iInter, mem_compl_iff, mem_superlevelSet_iff, not_lt]
  constructor
  · intro hz ⟨t, ht⟩
    rw [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz]
    exact ht.le
  · intro hle
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff]
    intro hesc
    have hpos := qrGreen_pos_of_mem_escapingSet hK θ c hesc
    have hle_half : qrGreen K θ c z ≤ qrGreen K θ c z / 2 :=
      hle ⟨qrGreen K θ c z / 2, half_pos hpos⟩
    linarith

/-- Sequential form of `\eqref{eq:bointersection}` for any positive sequence $t_k \to 0$. -/
theorem boundedOrbitSet_eq_iInter_seq_compl_superlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {t : ℕ → ℝ} (ht_pos : ∀ k : ℕ, 0 < t k) (ht_tend : Tendsto t atTop (𝓝 0)) :
    boundedOrbitSet (qrQuad K θ c) = ⋂ k : ℕ, (superlevelSet K θ c (t k))ᶜ := by
  ext z
  simp only [mem_iInter, mem_compl_iff, mem_superlevelSet_iff, not_lt]
  constructor
  · intro hz k
    rw [qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hz]
    exact (ht_pos k).le
  · intro hle
    have hG0 : qrGreen K θ c z ≤ 0 :=
      ge_of_tendsto ht_tend (Filter.Eventually.of_forall hle)
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff]
    intro hesc
    have hpos := qrGreen_pos_of_mem_escapingSet hK θ c hesc
    linarith

/-- $I(H_{K,\theta,c})$ is connected for all $K > 1$, $\theta \in \mathbb{R}$,
$c \in \mathbb{C}$. -/
theorem isConnected_escapingSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsConnected (escapingSet (qrQuad K θ c)) := by
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have hunion : escapingSet (qrQuad K θ c) = ⋃ k : ℕ, superlevelSet K θ c (t k) := by
    ext z; simp only [mem_iUnion, mem_superlevelSet_iff]
    constructor
    · intro hesc
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (qrGreen_pos_of_mem_escapingSet hK θ c hesc)
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_contra hnot
      rw [← mem_compl_iff, ← boundedOrbitSet_qrQuad_eq_compl hK θ c] at hnot
      have h0 := qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hnot
      linarith [ht_pos k]
  rw [hunion]
  have hmono : Monotone fun k : ℕ ↦ superlevelSet K θ c (t k) := by
    intro a b hab z hz
    change t a < qrGreen K θ c z at hz
    change t b < qrGreen K θ c z
    dsimp [t] at hz ⊢
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1) hcast]
  obtain ⟨z₀, hz₀⟩ := (isConnected_superlevelSet hK θ c (ht_pos 0)).nonempty
  refine ⟨⟨z₀, mem_iUnion.mpr ⟨0, hz₀⟩⟩, ?_⟩
  refine isPreconnected_iUnion ⟨z₀, mem_iInter.mpr fun k ↦ hmono (Nat.zero_le k) hz₀⟩
    fun k ↦ (isConnected_superlevelSet hK θ c (ht_pos k)).isPreconnected

/-! ### 2. Connectedness for $c \in \mathcal{M}_{K,\theta}$ (Theorem 1.2, First Part) -/

/-- **Theorem 1.2 (part 1a)** (`\label{thm:conn}`): If $c \in \mathcal{M}_{K,\theta}$, then
$BO(H_{K,\theta,c})$ is connected. -/
theorem isConnected_boundedOrbitSet_of_mem_mandelbrotQR {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∈ mandelbrotQR K θ) :
    IsConnected (boundedOrbitSet (qrQuad K θ c)) := by
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_tend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [boundedOrbitSet_eq_iInter_seq_compl_superlevelSet hK θ c ht_pos ht_tend]
  have hJc : ∀ k : ℕ, IsJordanCurve (equipotentialSet K θ c (t k)) := fun k ↦
    isJordanCurve_equipotentialSet_of_mem_mandelbrotQR hK θ hc (ht_pos k)
  have hcompl_eq : ∀ k : ℕ,
      (superlevelSet K θ c (t k))ᶜ = filledHull (equipotentialSet K θ c (t k)) := fun k ↦ by
    rw [superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c (ht_pos k) (hJc k),
      TauCeti.jordanOutside_def, compl_compl]
  have hanti : Antitone fun k : ℕ ↦ (superlevelSet K θ c (t k))ᶜ := by
    intro a b hab
    exact compl_subset_compl.mpr fun z hz ↦ by
      change t a < qrGreen K θ c z at hz; change t b < qrGreen K θ c z
      dsimp [t] at hz ⊢
      have hcast : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (a : ℝ) + 1) hcast]
  have hfilled_conn : ∀ k : ℕ, IsConnected (filledHull (equipotentialSet K θ c (t k))) := fun k ↦ by
    rw [← (hJc k).closure_jordanInside]
    exact (hJc k).isConnected_jordanInside.closure
  refine TauCeti.isConnected_iInter_of_directed
    (fun a b ↦ ⟨max a b, hanti (le_max_left a b), hanti (le_max_right a b)⟩)
    (fun k ↦ by rw [hcompl_eq]; exact (hfilled_conn k).nonempty)
    (fun k ↦ by rw [hcompl_eq]; exact (hJc k).isCompact_filledHull)
    (fun k ↦ by rw [hcompl_eq]; exact (hfilled_conn k).isPreconnected)

/-- **Theorem 1.2 (part 1b)** (`\label{thm:conn}`): If $c \in \mathcal{M}_{K,\theta}$, then
$\partial I(H_{K,\theta,c})$ is connected. -/
theorem isConnected_frontier_escapingSet_of_mem_mandelbrotQR {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∈ mandelbrotQR K θ) :
    IsConnected (frontier (escapingSet (qrQuad K θ c))) := by
  have hbo_eq : (boundedOrbitSet (qrQuad K θ c))ᶜ = escapingSet (qrQuad K θ c) := by
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, compl_compl]
  rw [← hbo_eq, frontier_compl]
  refine Topology.isConnected_frontier_of_compact_connected_compl
    (isCompact_boundedOrbitSet_qrQuad hK θ c)
    (isConnected_boundedOrbitSet_of_mem_mandelbrotQR hK θ hc)
    (by rw [hbo_eq]; exact isConnected_escapingSet hK θ c)

/-! ### 3. Symbolic Coding and Cantor Family of Components for $c \notin \mathcal{M}_{K,\theta}$ -/

private lemma branch_equipotential_two_components {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    ∃ (_ : Finite (ConnectedComponents
        ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0)))),
      @Nat.card (ConnectedComponents
        ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))) = 2 ∧
      ∀ cc : ConnectedComponents ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0)),
        IsJordanCurve (Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc})) := by
  classical
  let t₀ : ℝ := qrGreen K θ c 0
  have ht₀_pos : 0 < t₀ := by
    apply qrGreen_pos_of_mem_escapingSet hK θ c
    rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact hc
  let s : ℝ := (3 / 4 : ℝ) * t₀
  have hs : 0 < s := by dsimp [s]; linarith
  have hlt : s < t₀ := by dsimp [s]; linarith
  have h2s_gt : t₀ < (2 : ℝ) ^ 1 * s := by dsimp [s]; linarith
  have hnonper : ∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0 := by
    intro k hk heq
    have hG := qrGreen_iterate_qrQuad' hK θ c k 0
    rw [heq] at hG
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith
  obtain ⟨hC, _, _⟩ :=
    equipotentialSet_isJordanCurve_of_crit_lt hK θ c (by positivity : 0 < (2 : ℝ) ^ 1 * s) h2s_gt
  have hcrit_avoid : ∀ j < 1,
      (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c ((2 : ℝ) ^ 1 * s) := by
    intro j hj hmem
    have hj0 : j = 0 := by omega
    subst hj0
    change qrGreen K θ c (qrQuad K θ c 0) = (2 : ℝ) ^ 1 * s at hmem
    rw [qrGreen_qrQuad hK θ c] at hmem
    dsimp [s, t₀] at hmem; linarith
  obtain ⟨hfin_s, hcomp_s, _, hbranch_s, hrh_s⟩ :=
    equipotential_preimage_riemannHurwitz hK θ c hs 1 hC hcrit_avoid (Or.inr hnonper)
  let D₁ := sphericalSuperlevelSet K θ c s
  let D₂ := sphericalSuperlevelSet K θ c ((2 : ℝ) ^ 1 * s)
  have hmaps : MapsTo (onePointQrQuadIterate K θ c 1) D₁ D₂ := by
    intro x hx; induction x using OnePoint.rec with
    | infty => simp [D₂]
    | coe w =>
      have hw : s < qrGreen K θ c w :=
        mem_superlevelSet_iff.mp (mem_sphericalSuperlevelSet_coe_iff.mp hx)
      simp only [D₂, onePointQrQuadIterate_coe, mem_sphericalSuperlevelSet_coe_iff,
        mem_superlevelSet_iff, qrGreen_iterate_qrQuad' hK θ c]
      exact mul_lt_mul_of_pos_left hw (by positivity)
  let f : ↥D₁ → ↥D₂ := fun z ↦ ⟨onePointQrQuadIterate K θ c 1 z.1, hmaps z.2⟩
  let p_inf : ↥D₁ := ⟨∞, by simp [D₁]⟩
  let p_zero : ↥D₁ := ⟨OnePoint.some 0, by simpa [D₁] using hlt⟩
  have hD₁_open : IsOpen D₁ := isOpen_sphericalSuperlevelSet hK θ c s
  have hD₂_open : IsOpen D₂ := isOpen_sphericalSuperlevelSet hK θ c ((2 : ℝ) ^ 1 * s)
  have hlift_coe : ∀ (w : ℂ) (e : ℕ),
      IsLocalPowerAt ((qrQuad K θ c)^[1]) w e →
      IsLocalPowerAt (onePointQrQuadIterate K θ c 1) (OnePoint.some w) e := by
    intro w e hpow
    rw [isLocalPowerAt_iff] at hpow ⊢
    obtain ⟨φ, ψ, hwφ, hmaps_φ, hφw, hψfw, hpow_eq⟩ := hpow
    let hcoe_emb : OpenPartialHomeomorph ℂ (OnePoint ℂ) :=
      OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph
    have hcoe_left : ∀ u : ℂ, hcoe_emb.symm (OnePoint.some u) = u := fun u ↦
      hcoe_emb.left_inv trivial
    let liftChart : OpenPartialHomeomorph ℂ ℂ → OpenPartialHomeomorph (OnePoint ℂ) ℂ := fun χ ↦
      { toFun := fun x ↦ χ (hcoe_emb.symm x)
        invFun := fun z ↦ OnePoint.some (χ.symm z)
        source := OnePoint.some '' χ.source
        target := χ.target
        map_source' := by rintro _ ⟨u, hu, rfl⟩; rw [hcoe_left]; exact χ.map_source hu
        map_target' := fun z hz ↦ ⟨χ.symm z, χ.map_target hz, rfl⟩
        left_inv' := by rintro _ ⟨u, hu, rfl⟩; rw [hcoe_left, χ.left_inv hu]
        right_inv' := fun z hz ↦ by rw [hcoe_left, χ.right_inv hz]
        open_source := OnePoint.isOpenEmbedding_coe.isOpenMap _ χ.open_source
        open_target := χ.open_target
        continuousOn_toFun := by
          have hsub : OnePoint.some '' χ.source ⊆ hcoe_emb.target := by
            intro x hx; rcases hx with ⟨u, _, rfl⟩; exact ⟨u, mem_univ u, rfl⟩
          refine χ.continuousOn.comp (hcoe_emb.symm.continuousOn.mono hsub) ?_
          intro x hx; rcases hx with ⟨u, hu, rfl⟩; rw [hcoe_left]; exact hu
        continuousOn_invFun := OnePoint.continuous_coe.comp_continuousOn χ.symm.continuousOn }
    refine ⟨liftChart φ, liftChart ψ, ⟨w, hwφ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [onePointQrQuadIterate_coe]
      exact ⟨(qrQuad K θ c)^[1] u, hmaps_φ hu, rfl⟩
    · change φ (hcoe_emb.symm (OnePoint.some w)) = 0
      rw [hcoe_left]; exact hφw
    · rw [onePointQrQuadIterate_coe]
      change ψ (hcoe_emb.symm (OnePoint.some ((qrQuad K θ c)^[1] w))) = 0
      rw [hcoe_left]; exact hψfw
    · intro z hz
      change ψ (hcoe_emb.symm (onePointQrQuadIterate K θ c 1 (OnePoint.some (φ.symm z)))) = z ^ e
      rw [onePointQrQuadIterate_coe, hcoe_left]
      exact hpow_eq z hz
  have hpm_inf : IsLocalPowerAt f p_inf 2 := by
    have hinf_raw := isLocalPowerAt_onePointQrQuadIterate_infty hK θ c Nat.zero_lt_one
    simpa [p_inf] using isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps hinf_raw
  have hpm_zero : IsLocalPowerAt f p_zero 2 := by
    have hpow2 : IsLocalPowerAt ((qrQuad K θ c)^[1]) 0 2 :=
      (isLocalPowerAt_iterate_qrQuad hK θ c 1 0).2 hnonper ⟨0, Nat.zero_lt_one, rfl⟩
    exact isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps (hlift_coe 0 2 hpow2)
  have hbranch_eq : hbranch_s.toFinset = {p_inf, p_zero} := by
    ext z
    rw [hbranch_s.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases z with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty =>
      simp only [p_inf, true_or, iff_true]
      change 1 < Topology.localDegreeAt f p_inf
      rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpm_inf]; norm_num
    | coe w =>
      simp only [p_inf, p_zero, Subtype.mk.injEq, OnePoint.coe_ne_infty, OnePoint.coe_eq_coe,
        false_or]
      constructor
      · intro hz
        by_contra hw0
        have hpow1 : IsLocalPowerAt ((qrQuad K θ c)^[1]) w 1 :=
          (isLocalPowerAt_iterate_qrQuad hK θ c 1 w).1 fun j hj ↦ by
            have hj0 : j = 0 := by omega
            subst hj0; simpa using hw0
        have hf1 : IsLocalPowerAt f ⟨OnePoint.some w, hx⟩ 1 :=
          isLocalPowerAt_restrict_open hD₁_open hD₂_open hmaps (hlift_coe w 1 hpow1)
        change 1 < Topology.localDegreeAt f ⟨OnePoint.some w, hx⟩ at hz
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hf1] at hz
        omega
      · rintro rfl
        change 1 < Topology.localDegreeAt f p_zero
        rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpm_zero]; norm_num
  have hne_pz : p_inf ≠ p_zero := by simp [p_inf, p_zero]
  have hsum_L : ∑ z ∈ hbranch_s.toFinset, (Topology.localDegreeAt f z - 1) = 2 := by
    rw [hbranch_eq, Finset.sum_pair hne_pz,
      Topology.localDegreeAt_eq_of_isLocalPowerAt hpm_inf,
      Topology.localDegreeAt_eq_of_isLocalPowerAt hpm_zero]
  rw [hsum_L] at hrh_s
  have hcard2 : @Nat.card (ConnectedComponents ↥(equipotentialSet K θ c s)) = 2 := by
    have h2 : (2 : ℤ) -
        (Nat.card (ConnectedComponents ↥(equipotentialSet K θ c s)) : ℤ) =
        ((2 ^ 1 : ℕ) : ℤ) * ((2 : ℤ) - 1) - 2 := hrh_s
    omega
  exact ⟨hfin_s, hcard2, hcomp_s⟩

private noncomputable def branchEquiv {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    Bool ≃ ConnectedComponents ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0)) := by
  classical
  have hspec := branch_equipotential_two_components hK θ hc
  have hcard2 : @Nat.card (ConnectedComponents
      ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))) = 2 := hspec.2.1
  have instFin : Fintype (ConnectedComponents
      ↥(equipotentialSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))) :=
    @Fintype.ofFinite _ hspec.1
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_bool, ← Nat.card_eq_fintype_card]
    exact hcard2.symm)

/-- Exterior disk $X_0 = \overline{\mathbb{C} \setminus U_{K,\theta,c}(t_1)}$ bounded by the simple
closed curve $E_{K,\theta,c}(t_1)$ with $t_1 = \frac{3}{2} G_{K,\theta,c}(0)$ (`BF_greens.tex`
line 615). -/
@[expose] noncomputable def exteriorDisk (K θ : ℝ) (c : ℂ) : Set ℂ :=
  (superlevelSet K θ c ((3 / 2 : ℝ) * qrGreen K θ c 0))ᶜ

/-- The two inverse-branch disks $Y_{\mathrm{false}}, Y_{\mathrm{true}}$ bounded by the two Jordan
curve components of $E_{K,\theta,c}(t_1 / 2)$ for $c \notin \mathcal{M}_{K,\theta}$
(`BF_greens.tex` line 615). -/
noncomputable def branchDisks {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) (b : Bool) : Set ℂ :=
  filledHull (Subtype.val '' (ConnectedComponents.mk ⁻¹' {branchEquiv hK θ hc b}))

/-- Finite-word cylinder disk $X_w$ for $w \in \{\mathrm{false}, \mathrm{true}\}^*$
(`BF_greens.tex` line 622). -/
@[expose] noncomputable def cylinderDisk {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) : List Bool → Set ℂ
  | [] => exteriorDisk K θ c
  | b :: bs => branchDisks hK θ hc b ∩ (qrQuad K θ c) ⁻¹' (cylinderDisk hK θ hc bs)

@[simp] lemma cylinderDisk_nil {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    cylinderDisk hK θ hc [] = exteriorDisk K θ c := rfl

@[simp] lemma cylinderDisk_cons {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) (b : Bool) (bs : List Bool) :
    cylinderDisk hK θ hc (b :: bs) =
      branchDisks hK θ hc b ∩ (qrQuad K θ c) ⁻¹' (cylinderDisk hK θ hc bs) := rfl

/-- Infinite-word intersection $K_\omega = \bigcap_{k \in \mathbb{N}} X_{\omega|_{[0, k)}}$ for
$\omega \in \{\mathrm{false}, \mathrm{true}\}^{\mathbb{N}}$. -/
@[expose] noncomputable def infiniteCylinder {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) (ω : ℕ → Bool) : Set ℂ :=
  ⋂ k : ℕ, cylinderDisk hK θ hc (List.ofFn fun i : Fin k ↦ ω i.1)

lemma infiniteCylinder_def {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) (ω : ℕ → Bool) :
    infiniteCylinder hK θ hc ω =
      ⋂ k : ℕ, cylinderDisk hK θ hc (List.ofFn fun i : Fin k ↦ ω i.1) := rfl

/-- Core structural properties of the two inverse-branch disks $Y_b = \mathrm{branchDisks}\ b$ and
the homeomorphism $H_{K,\theta,c} : Y_b \simeqₜ X_0$ (`BF_greens.tex` lines 615–617). -/
theorem branchDisks_spec {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    IsCompact (exteriorDisk K θ c) ∧
    IsConnected (exteriorDisk K θ c) ∧
    (∀ b : Bool,
      IsCompact (branchDisks hK θ hc b) ∧
      IsConnected (branchDisks hK θ hc b) ∧
      branchDisks hK θ hc b ⊆ exteriorDisk K θ c ∧
      (qrQuad K θ c) '' branchDisks hK θ hc b = exteriorDisk K θ c ∧
      Set.InjOn (qrQuad K θ c) (branchDisks hK θ hc b)) ∧
    Disjoint (branchDisks hK θ hc false) (branchDisks hK θ hc true) ∧
    branchDisks hK θ hc false ∪ branchDisks hK θ hc true =
      (superlevelSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))ᶜ := by
  classical
  let t₀ : ℝ := qrGreen K θ c 0
  have ht₀_pos : 0 < t₀ := by
    apply qrGreen_pos_of_mem_escapingSet hK θ c
    rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact hc
  let t₁ : ℝ := (3 / 2 : ℝ) * t₀
  let t_half : ℝ := (3 / 4 : ℝ) * t₀
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
  have h_half_pos : 0 < t_half := by dsimp [t_half]; linarith
  have h_half_lt : t_half < t₀ := by dsimp [t_half]; linarith
  obtain ⟨hC₀_jc, _, _⟩ := equipotentialSet_isJordanCurve_of_crit_lt hK θ c ht₁_pos ht₁_gt
  have hX₀_eq : exteriorDisk K θ c = filledHull (equipotentialSet K θ c t₁) := by
    dsimp [exteriorDisk, t₁, t₀]
    rw [superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c ht₁_pos hC₀_jc,
      TauCeti.jordanOutside_def, compl_compl]
  have hX₀_comp : IsCompact (exteriorDisk K θ c) := hX₀_eq ▸ hC₀_jc.isCompact_filledHull
  have hX₀_conn : IsConnected (exteriorDisk K θ c) := by
    rw [hX₀_eq, ← hC₀_jc.closure_jordanInside]
    exact hC₀_jc.isConnected_jordanInside.closure
  have hspec := branch_equipotential_two_components hK θ hc
  let e_b : Bool ≃ ConnectedComponents ↥(equipotentialSet K θ c t_half) := branchEquiv hK θ hc
  let J : Bool → Set ℂ := fun b ↦
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {e_b b})
  have hbranch_eq : ∀ b : Bool, branchDisks hK θ hc b = filledHull (J b) := fun _ ↦ rfl
  have hJ_jc : ∀ b : Bool, IsJordanCurve (J b) := fun b ↦ hspec.2.2 (e_b b)
  have hJ_sub_E : ∀ b : Bool, J b ⊆ equipotentialSet K θ c t_half := by
    rintro b _ ⟨x, _, rfl⟩; exact x.2
  have hJ_map : ∀ b : Bool,
      qrQuad K θ c '' J b = equipotentialSet K θ c t₁ ∧
      qrQuad K θ c '' jordanInside (J b) = jordanInside (equipotentialSet K θ c t₁) := by
    intro b
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_b b)
    have hpre_eq :
        ((qrQuad K θ c)^[1] ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ 1 * t_half)) =
          equipotentialSet K θ c t_half :=
      preimage_iterate_equipotentialSet hK θ c 1 t_half
    have hJe : J b = connectedComponentIn
        ((qrQuad K θ c)^[1] ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ 1 * t_half)) x₀.1 := by
      rw [hpre_eq]
      ext z; simp only [J, mem_image, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hcc : ConnectedComponents.mk x = ConnectedComponents.mk x₀ := hx.trans hx₀.symm
        rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 x₀.2] at hcc
        exact hcc ▸ mem_connectedComponentIn x.2
      · intro hz
        have hzE : z ∈ equipotentialSet K θ c t_half :=
          connectedComponentIn_subset (equipotentialSet K θ c t_half) x₀.1 hz
        refine ⟨⟨z, hzE⟩, ?_, rfl⟩
        rw [← hx₀, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzE x₀.2]
        exact (connectedComponentIn_eq hz).symm
    have h2t : (2 : ℝ) ^ 1 * t_half = t₁ := by dsimp [t₁, t_half]; ring
    rw [h2t] at hJe
    have hcrit : ∀ j < 1, (qrQuad K θ c)^[j + 1] 0 ∉ equipotentialSet K θ c t₁ := by
      intro j hj hmem
      have hj0 : j = 0 := by omega
      subst hj0
      change qrGreen K θ c (qrQuad K θ c 0) = t₁ at hmem
      rw [qrGreen_qrQuad hK θ c] at hmem
      dsimp [t₁, t₀] at hmem; linarith
    have hpre0 : x₀.1 ∈ (qrQuad K θ c)^[1] ⁻¹' equipotentialSet K θ c t₁ := by
      rw [← h2t, hpre_eq]; exact x₀.2
    have hres := isJordanCurve_component_preimage_jordanCurve hK θ c 1 hC₀_jc hcrit hpre0
    rw [← hJe] at hres
    simpa only [Function.iterate_one] using hres.2
  have hJ_disj : Disjoint (J false) (J true) := by
    rw [disjoint_left]; rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    have h1 : ConnectedComponents.mk x₁ = e_b false := hx₁
    have h2 : ConnectedComponents.mk x₂ = e_b true := hx₂
    have h12 : ConnectedComponents.mk x₁ = ConnectedComponents.mk x₂ :=
      congrArg ConnectedComponents.mk (Subtype.ext hxeq.symm)
    have heq_cc : e_b false = e_b true := h1.symm.trans (h12.trans h2)
    cases e_b.injective heq_cc
  have hin_lt : ∀ (b : Bool) (w : ℂ), w ∈ jordanInside (J b) → qrGreen K θ c w < t_half := by
    intro b w hw
    have hfw : qrQuad K θ c w ∈ jordanInside (equipotentialSet K θ c t₁) :=
      (hJ_map b).2 ▸ ⟨w, hw, rfl⟩
    have hnot_out : qrQuad K θ c w ∉ jordanOutside (equipotentialSet K θ c t₁) := by
      rw [TauCeti.jordanOutside_def, mem_compl_iff, not_not]
      exact TauCeti.jordanInside_subset_filledHull _ hfw
    rw [← superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c ht₁_pos hC₀_jc] at hnot_out
    have hle : qrGreen K θ c (qrQuad K θ c w) ≤ t₁ := not_lt.mp hnot_out
    have hne : qrGreen K θ c (qrQuad K θ c w) ≠ t₁ := by
      intro heq
      have hw_u : qrQuad K θ c w ∈
          jordanInside (equipotentialSet K θ c t₁) ∪
          jordanOutside (equipotentialSet K θ c t₁) := Or.inl hfw
      rw [TauCeti.jordanInside_union_jordanOutside] at hw_u; exact hw_u heq
    rw [qrGreen_qrQuad hK θ c] at hle hne
    dsimp [t₁, t_half] at *; linarith [lt_of_le_of_ne hle hne]
  have hconn_split : ∀ {A U : Set ℂ}, IsConnected A → IsOpen U → Disjoint A (frontier U) →
      A ⊆ U ∨ Disjoint A U := by
    intro A U hA hU hdisj_fr
    by_cases hAU : (A ∩ U).Nonempty
    · left
      have hcov : A ⊆ U ∪ interior Uᶜ := fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · refine Or.inr ?_
          have hnot_fr : x ∉ frontier U := disjoint_left.mp hdisj_fr hx
          rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and] at hnot_fr
          rw [← compl_compl U, interior_compl, mem_compl_iff]
          intro hcl; rw [compl_compl] at hcl; exact hnot_fr hcl (subset_closure hxU)
      by_contra hnot_sub
      obtain ⟨w, hwA, hwU⟩ := not_subset.mp hnot_sub
      have hw_int : w ∈ interior Uᶜ := (hcov hwA).resolve_left hwU
      obtain ⟨y, _, hyU, hy_int⟩ :=
        hA.isPreconnected U (interior Uᶜ) hU isOpen_interior hcov hAU ⟨w, hwA, hw_int⟩
      exact interior_subset hy_int hyU
    · right
      exact disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hAU)
  have hJ_hull_disj : Disjoint (filledHull (J false)) (filledHull (J true)) := by
    have h_out : ∀ b : Bool, J (!b) ⊆ jordanOutside (J b) := by
      intro b z hz
      have hdisj_b : Disjoint (J b) (J (!b)) := by cases b <;> [exact hJ_disj; exact hJ_disj.symm]
      have hzc : z ∈ jordanInside (J b) ∪ jordanOutside (J b) := by
        rw [TauCeti.jordanInside_union_jordanOutside]; exact disjoint_right.mp hdisj_b hz
      refine hzc.resolve_left fun hzin ↦ ?_
      have h1 := hin_lt b z hzin; have h2 : qrGreen K θ c z = t_half := hJ_sub_E (!b) hz; linarith
    have hin_out : ∀ b : Bool, jordanInside (J (!b)) ⊆ jordanOutside (J b) := by
      intro b
      have hdisj_fr : Disjoint (jordanInside (J (!b))) (frontier (jordanOutside (J b))) := by
        rw [(hJ_jc b).frontier_jordanOutside]
        exact disjoint_left.mpr fun z hzin hzb ↦ by
          have h1 := hin_lt (!b) z hzin
          have h2 : qrGreen K θ c z = t_half := mem_equipotentialSet_iff.mp (hJ_sub_E b hzb)
          linarith
      rcases hconn_split (hJ_jc (!b)).isConnected_jordanInside
          (hJ_jc b).isOpen_jordanOutside hdisj_fr with h_in | h_disj
      · exact h_in
      · exfalso
        obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (e_b (!b))
        have hx₀_mem : x₀.1 ∈ J (!b) := ⟨x₀, hx₀, rfl⟩
        have hx₀_cl : x₀.1 ∈ closure (jordanInside (J (!b))) := by
          rw [(hJ_jc (!b)).closure_jordanInside]
          exact TauCeti.jordanInside_union_self (J (!b)) ▸ Or.inr hx₀_mem
        obtain ⟨w, hwout, hwin⟩ :=
          _root_.mem_closure_iff.mp hx₀_cl (jordanOutside (J b)) (hJ_jc b).isOpen_jordanOutside
            (h_out b hx₀_mem)
        exact disjoint_left.mp h_disj hwin hwout
    rw [disjoint_left]; intro z hz0 hz1
    rw [← TauCeti.jordanInside_union_self (J true)] at hz1
    have hz_out0 : z ∈ jordanOutside (J false) :=
      hz1.elim (fun h ↦ hin_out false h) (fun h ↦ h_out false h)
    rw [TauCeti.jordanOutside_def] at hz_out0; exact hz_out0 hz0
  have hY_sub_X₀ : ∀ b : Bool, branchDisks hK θ hc b ⊆ exteriorDisk K θ c := by
    intro b z hz
    rw [hbranch_eq, ← TauCeti.jordanInside_union_self (J b)] at hz
    have hz_compl : z ∈ (superlevelSet K θ c t_half)ᶜ := by
      rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
      rcases hz with hzin | hzc
      · have hfw : qrQuad K θ c z ∈ jordanInside (equipotentialSet K θ c t₁) :=
          (hJ_map b).2 ▸ ⟨z, hzin, rfl⟩
        have hnot_out : qrQuad K θ c z ∉ jordanOutside (equipotentialSet K θ c t₁) := by
          rw [TauCeti.jordanOutside_def, mem_compl_iff, not_not]
          exact TauCeti.jordanInside_subset_filledHull _ hfw
        rw [← superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c ht₁_pos hC₀_jc] at hnot_out
        have hle : qrGreen K θ c (qrQuad K θ c z) ≤ t₁ := not_lt.mp hnot_out
        rw [qrGreen_qrQuad hK θ c] at hle
        dsimp [t₁, t_half] at *; linarith
      · have hG : qrGreen K θ c z = t_half := hJ_sub_E b hzc
        exact hG.le
    dsimp [exteriorDisk, t₀]
    rw [mem_compl_iff, mem_superlevelSet_iff, not_lt] at hz_compl ⊢
    dsimp [t_half, t₀] at hz_compl
    linarith
  have hY_img : ∀ b : Bool, (qrQuad K θ c) '' branchDisks hK θ hc b = exteriorDisk K θ c := by
    intro b
    rw [hbranch_eq, hX₀_eq, ← TauCeti.jordanInside_union_self (J b),
      ← TauCeti.jordanInside_union_self (equipotentialSet K θ c t₁), image_union,
      (hJ_map b).1, (hJ_map b).2]
  have hY_inj : ∀ b : Bool, Set.InjOn (qrQuad K θ c) (branchDisks hK θ hc b) := by
    have hneg_J : ∀ (b : Bool) (z : ℂ), z ∈ J b → -z ∈ J (!b) := by
      intro b
      have hneg_sub : (fun z : ℂ ↦ -z) '' J b ⊆ J (!b) := by
        have heven : ∀ w : ℂ, qrQuad K θ c (-w) = qrQuad K θ c w := by
          intro w
          have hst : stretchMap K θ (-w) = -stretchMap K θ w := by
            simp [stretchMap_apply]; ring
          rw [qrQuad_apply, quadPoly_apply, hst, neg_sq, ← quadPoly_apply, ← qrQuad_apply]
        have hsub_E : (fun z : ℂ ↦ -z) '' J b ⊆ equipotentialSet K θ c t_half := by
          rintro _ ⟨w, hw, rfl⟩
          change qrGreen K θ c (-w) = t_half
          have hG2 : 2 * qrGreen K θ c (-w) = 2 * qrGreen K θ c w := by
            rw [← qrGreen_qrQuad hK θ c, heven, qrGreen_qrQuad hK θ c]
          have hGw : qrGreen K θ c w = t_half := hJ_sub_E b hw
          linarith
        have hE_union : equipotentialSet K θ c t_half = J b ∪ J (!b) := by
          ext w; simp only [J, mem_union, mem_image, mem_preimage, mem_singleton_iff]
          refine ⟨fun hw ↦ ?_, ?_⟩
          · cases hval : e_b.symm (ConnectedComponents.mk ⟨w, hw⟩)
            · cases b <;> [left; right] <;>
                exact ⟨⟨w, hw⟩, e_b.symm_apply_eq.mp hval, rfl⟩
            · cases b <;> [right; left] <;>
                exact ⟨⟨w, hw⟩, e_b.symm_apply_eq.mp hval, rfl⟩
          · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.2
        have hdisj_b : Disjoint (J b) (J (!b)) := by cases b <;> [exact hJ_disj; exact hJ_disj.symm]
        have hmeet : (((fun z : ℂ ↦ -z) '' J b) ∩ J (!b)).Nonempty := by
          obtain ⟨y₀, hy₀⟩ := hC₀_jc.isConnected.nonempty
          obtain ⟨u, hu, rfl⟩ : y₀ ∈ qrQuad K θ c '' J (!b) := (hJ_map (!b)).1.symm ▸ hy₀
          obtain ⟨v, hv, hvu⟩ : qrQuad K θ c u ∈ qrQuad K θ c '' J b := (hJ_map b).1.symm ▸ hy₀
          have huv_ne : u ≠ v := fun heq ↦ disjoint_left.mp hdisj_b hv (heq ▸ hu)
          have hsq : (stretchMap K θ v) ^ 2 = (stretchMap K θ u) ^ 2 := by
            rw [qrQuad_apply, quadPoly_apply, qrQuad_apply, quadPoly_apply] at hvu
            linear_combination hvu
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exfalso
            exact huv_ne ((stretchHomeomorph (zero_lt_one.trans hK) θ).injective hpos).symm
          · have hneg_v : -v = u := by
              apply (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
              change stretchMap K θ (-v) = stretchMap K θ u
              have hst : stretchMap K θ (-v) = -stretchMap K θ v := by
                simp [stretchMap_apply]; ring
              rw [hst, hneg, neg_neg]
            exact ⟨u, ⟨v, hv, hneg_v⟩, hu⟩
        by_contra hnot_sub
        obtain ⟨y₀, hy₀_neg, hy₀_not⟩ := not_subset.mp hnot_sub
        have hcov_open : (fun z : ℂ ↦ -z) '' J b ⊆ (J (!b))ᶜ ∪ (J b)ᶜ := by
          intro x hx
          rcases hE_union ▸ hsub_E hx with hx1 | hx2
          · exact Or.inl fun hx_nb ↦ disjoint_left.mp hdisj_b hx1 hx_nb
          · exact Or.inr fun hx_b ↦ disjoint_left.mp hdisj_b hx_b hx2
        obtain ⟨w₀, hw₀_neg, hw₀_nb⟩ := hmeet
        have hw₀_in_compl_b : w₀ ∈ (J b)ᶜ := fun hw₀_b ↦ disjoint_left.mp hdisj_b hw₀_b hw₀_nb
        obtain ⟨z, hz_neg, hz_not_nb, hz_not_b⟩ :=
          ((hJ_jc b).isConnected.isPreconnected.image _ continuous_neg.continuousOn)
            (J (!b))ᶜ (J b)ᶜ (hJ_jc (!b)).isCompact.isClosed.isOpen_compl
            (hJ_jc b).isCompact.isClosed.isOpen_compl hcov_open
            ⟨y₀, hy₀_neg, hy₀_not⟩ ⟨w₀, hw₀_neg, hw₀_in_compl_b⟩
        rcases hE_union ▸ hsub_E hz_neg with hz1 | hz2
        · exact hz_not_b hz1
        · exact hz_not_nb hz2
      exact fun z hz ↦ hneg_sub ⟨z, hz, rfl⟩
    have hneg_J_img : ∀ b : Bool, (fun z : ℂ ↦ -z) '' J b = J (!b) := by
      intro b
      refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hneg_J b z hz) fun w hw ↦ ?_
      refine ⟨-w, ?_, neg_neg w⟩
      have h1 := hneg_J (!b) w hw
      simpa using h1
    have hneg_hull : ∀ (b : Bool) (z : ℂ), z ∈ filledHull (J b) → -z ∈ filledHull (J (!b)) := by
      intro b z hz
      rw [← TauCeti.jordanInside_union_self (J b)] at hz
      rcases hz with hzin | hzc
      · refine TauCeti.jordanInside_subset_filledHull _ ?_
        let S : Set ℂ := (fun w : ℂ ↦ -w) '' jordanInside (J b)
        have hS_open : IsOpen S := (Homeomorph.neg ℂ).isOpenMap _ (hJ_jc b).isOpen_jordanInside
        have hS_conn : IsConnected S :=
          (hJ_jc b).isConnected_jordanInside.image _ continuous_neg.continuousOn
        have hS_cl : closure S = S ∪ J (!b) := by
          have h1 : closure S = (Homeomorph.neg ℂ) '' closure (jordanInside (J b)) :=
            ((Homeomorph.neg ℂ).image_closure (jordanInside (J b))).symm
          rw [h1, (hJ_jc b).closure_jordanInside, ← TauCeti.jordanInside_union_self (J b),
            image_union]
          exact congrArg (S ∪ ·) (hneg_J_img b)
        have hS_disj_J : Disjoint S (J (!b)) := by
          rw [disjoint_left]; rintro _ ⟨w, hwin, rfl⟩ hw_not
          have hw_J : w ∈ J b := by simpa using hneg_J (!b) (-w) hw_not
          exact disjoint_left.mp (TauCeti.disjoint_jordanInside_self (J b)) hwin hw_J
        have hS_disj_fr : Disjoint S (frontier (jordanOutside (J (!b)))) :=
          (hJ_jc (!b)).frontier_jordanOutside.symm ▸ hS_disj_J
        rcases hconn_split hS_conn (hJ_jc (!b)).isOpen_jordanOutside hS_disj_fr with
          hS_sub_out | hS_disj_out
        · exfalso
          have hS_clopen : IsClopen {x : ↥(jordanOutside (J (!b))) | x.1 ∈ S} := by
            refine ⟨?_, hS_open.preimage continuous_subtype_val⟩
            rw [isClosed_induced_iff]
            refine ⟨closure S, isClosed_closure, ?_⟩
            ext x; simp only [mem_preimage, hS_cl, mem_union, mem_ofPred_eq]
            refine or_iff_left fun hxJ ↦ ?_
            have hx_u : x.1 ∈ jordanInside (J (!b)) ∪ jordanOutside (J (!b)) := Or.inr x.2
            rw [TauCeti.jordanInside_union_jordanOutside] at hx_u
            exact hx_u hxJ
          have _ : ConnectedSpace ↥(jordanOutside (J (!b))) :=
            isConnected_iff_connectedSpace.mp (hJ_jc (!b)).isConnected_jordanOutside
          obtain ⟨w₀, hw₀⟩ := hS_conn.nonempty
          have hS_univ : {x : ↥(jordanOutside (J (!b))) | x.1 ∈ S} = univ :=
            hS_clopen.eq_univ ⟨⟨w₀, hS_sub_out hw₀⟩, hw₀⟩
          have hout_sub_S : jordanOutside (J (!b)) ⊆ S := fun y hy ↦ by
            have hmem : (⟨y, hy⟩ : ↥(jordanOutside (J (!b)))) ∈ univ := trivial
            rw [← hS_univ] at hmem; exact hmem
          have hS_bdd : Bornology.IsBounded S := by
            obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hJ_jc b).isBounded_jordanInside
            refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
            rintro _ ⟨w, hw, rfl⟩; rw [norm_neg]; exact hC w hw
          exact (hJ_jc (!b)).not_isBounded_jordanOutside (hS_bdd.subset hout_sub_S)
        · have hS_sub : S ⊆ jordanInside (J (!b)) := by
            intro y hy
            have hy_not_out : y ∉ jordanOutside (J (!b)) := disjoint_left.mp hS_disj_out hy
            have hy_u : y ∈ jordanInside (J (!b)) ∪ jordanOutside (J (!b)) := by
              rw [TauCeti.jordanInside_union_jordanOutside]
              exact disjoint_left.mp hS_disj_J hy
            exact hy_u.resolve_right hy_not_out
          exact hS_sub ⟨z, hzin, rfl⟩
      · exact TauCeti.jordanInside_union_self (J (!b)) ▸ Or.inr (hneg_J b z hzc)
    intro b z₁ hz₁ z₂ hz₂ heq
    have hsq : (stretchMap K θ z₁) ^ 2 = (stretchMap K θ z₂) ^ 2 := by
      rw [qrQuad_apply, quadPoly_apply, qrQuad_apply, quadPoly_apply] at heq
      linear_combination heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact (stretchHomeomorph (zero_lt_one.trans hK) θ).injective hpos
    · exfalso
      have hneg_z : -z₂ = z₁ := by
        apply (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
        change stretchMap K θ (-z₂) = stretchMap K θ z₁
        have hst : stretchMap K θ (-z₂) = -stretchMap K θ z₂ := by
          simp [stretchMap_apply]; ring
        rw [hst, hneg]
      have hz₁_other : z₁ ∈ branchDisks hK θ hc (!b) := by
        rw [hbranch_eq]
        exact hneg_z ▸ hneg_hull b z₂ (hbranch_eq b ▸ hz₂)
      have hdisj_hull : Disjoint (branchDisks hK θ hc b) (branchDisks hK θ hc (!b)) := by
        rw [hbranch_eq, hbranch_eq]
        cases b <;> [exact hJ_hull_disj; exact hJ_hull_disj.symm]
      exact disjoint_left.mp hdisj_hull hz₁ hz₁_other
  have hY_union : branchDisks hK θ hc false ∪ branchDisks hK θ hc true =
      (superlevelSet K θ c t_half)ᶜ := by
    refine Subset.antisymm (union_subset ?_ ?_) (fun z hz ↦ ?_)
    · intro z hz
      rw [hbranch_eq, ← TauCeti.jordanInside_union_self (J false)] at hz
      rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
      rcases hz with hzin | hzc
      · exact (hin_lt false z hzin).le
      · exact (hJ_sub_E false hzc).le
    · intro z hz
      rw [hbranch_eq, ← TauCeti.jordanInside_union_self (J true)] at hz
      rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
      rcases hz with hzin | hzc
      · exact (hin_lt true z hzin).le
      · exact (hJ_sub_E true hzc).le
    · by_cases hzE : z ∈ equipotentialSet K θ c t_half
      · cases hval : e_b.symm (ConnectedComponents.mk ⟨z, hzE⟩)
        · left
          rw [hbranch_eq, ← TauCeti.jordanInside_union_self (J false)]
          exact Or.inr ⟨⟨z, hzE⟩, e_b.symm_apply_eq.mp hval, rfl⟩
        · right
          rw [hbranch_eq, ← TauCeti.jordanInside_union_self (J true)]
          exact Or.inr ⟨⟨z, hzE⟩, e_b.symm_apply_eq.mp hval, rfl⟩
      · by_contra hnot_u
        rw [mem_union, not_or, hbranch_eq, hbranch_eq,
          ← TauCeti.jordanInside_union_self (J false),
          ← TauCeti.jordanInside_union_self (J true),
          mem_union, mem_union, not_or, not_or] at hnot_u
        have hz_out0 : z ∈ jordanOutside (J false) := by
          have hz_u0 : z ∈ jordanInside (J false) ∪ jordanOutside (J false) := by
            rw [TauCeti.jordanInside_union_jordanOutside]; exact hnot_u.1.2
          exact hz_u0.resolve_left hnot_u.1.1
        have hz_out1 : z ∈ jordanOutside (J true) := by
          have hz_u1 : z ∈ jordanInside (J true) ∪ jordanOutside (J true) := by
            rw [TauCeti.jordanInside_union_jordanOutside]; exact hnot_u.2.2
          exact hz_u1.resolve_left hnot_u.2.1
        have hz_not_E : z ∉ J false ∪ J true := not_or.mpr ⟨hnot_u.1.2, hnot_u.2.2⟩
        have hE_eq : equipotentialSet K θ c t_half = J false ∪ J true := by
          ext w; simp only [J, mem_union, mem_image, mem_preimage, mem_singleton_iff]
          refine ⟨fun hw ↦ ?_, ?_⟩
          · cases hval : e_b.symm (ConnectedComponents.mk ⟨w, hw⟩)
            · left; exact ⟨⟨w, hw⟩, e_b.symm_apply_eq.mp hval, rfl⟩
            · right; exact ⟨⟨w, hw⟩, e_b.symm_apply_eq.mp hval, rfl⟩
          · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.2
        rw [← hE_eq] at hz_not_E
        have hGz_lt : qrGreen K θ c z < t_half := by
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt] at hz
          exact lt_of_le_of_ne hz hz_not_E
        have hfz_X₀ : qrQuad K θ c z ∈ exteriorDisk K θ c := by
          change qrQuad K θ c z ∈ (superlevelSet K θ c ((3 / 2 : ℝ) * qrGreen K θ c 0))ᶜ
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt, qrGreen_qrQuad hK θ c]
          dsimp [t_half, t₀] at hGz_lt; linarith
        obtain ⟨u₀, hu₀, hfu₀⟩ : qrQuad K θ c z ∈ qrQuad K θ c '' branchDisks hK θ hc false :=
          (hY_img false).symm ▸ hfz_X₀
        obtain ⟨u₁, hu₁, hfu₁⟩ : qrQuad K θ c z ∈ qrQuad K θ c '' branchDisks hK θ hc true :=
          (hY_img true).symm ▸ hfz_X₀
        have hu_ne : u₀ ≠ u₁ := fun heq ↦
          disjoint_left.mp hJ_hull_disj (hbranch_eq false ▸ hu₀) (heq ▸ (hbranch_eq true ▸ hu₁))
        have h_or : ∀ u : ℂ, qrQuad K θ c u = qrQuad K θ c z → u = z ∨ u = -z := by
          intro u hfu
          have hsq : (stretchMap K θ u) ^ 2 = (stretchMap K θ z) ^ 2 := by
            rw [qrQuad_apply, quadPoly_apply, qrQuad_apply, quadPoly_apply] at hfu
            linear_combination hfu
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · left; exact (stretchHomeomorph (zero_lt_one.trans hK) θ).injective hpos
          · right; apply (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
            change stretchMap K θ u = stretchMap K θ (-z)
            have hst : stretchMap K θ (-z) = -stretchMap K θ z := by
              simp [stretchMap_apply]; ring
            rw [hst, hneg]
        rcases h_or u₀ hfu₀ with rfl | rfl
        · rcases (TauCeti.jordanInside_union_self (J false) ▸ (hbranch_eq false ▸ hu₀)) with
            h | h
          · exact hnot_u.1.1 h
          · exact hnot_u.1.2 h
        · rcases h_or u₁ hfu₁ with rfl | hneg1
          · rcases (TauCeti.jordanInside_union_self (J true) ▸ (hbranch_eq true ▸ hu₁)) with
              h | h
            · exact hnot_u.2.1 h
            · exact hnot_u.2.2 h
          · have hu₀_eq : -z = u₁ := hneg1.symm
            exact hu_ne hu₀_eq
  exact ⟨hX₀_comp, hX₀_conn, fun b ↦ ⟨hbranch_eq b ▸ (hJ_jc b).isCompact_filledHull,
    by
      rw [hbranch_eq, ← (hJ_jc b).closure_jordanInside]
      exact (hJ_jc b).isConnected_jordanInside.closure,
    hY_sub_X₀ b, hY_img b, hY_inj b⟩,
    by rw [hbranch_eq, hbranch_eq]; exact hJ_hull_disj, hY_union⟩

/-- Structural properties of finite cylinder disks $X_w$ (`cylinderDisk hK θ hc w`) for all
words $w \in \{\mathrm{false}, \mathrm{true}\}^*$. -/
theorem cylinderDisk_spec {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    (∀ w : List Bool,
      IsCompact (cylinderDisk hK θ hc w) ∧
      IsConnected (cylinderDisk hK θ hc w) ∧
      cylinderDisk hK θ hc w ⊆ exteriorDisk K θ c ∧
      (qrQuad K θ c)^[w.length] '' cylinderDisk hK θ hc w = exteriorDisk K θ c ∧
      Set.InjOn ((qrQuad K θ c)^[w.length]) (cylinderDisk hK θ hc w)) ∧
    (∀ (w : List Bool) (b : Bool),
      cylinderDisk hK θ hc (w ++ [b]) ⊆ cylinderDisk hK θ hc w) ∧
    (∀ (k : ℕ),
      Pairwise (fun w₁ w₂ : Fin k → Bool ↦
        Disjoint (cylinderDisk hK θ hc (List.ofFn w₁))
          (cylinderDisk hK θ hc (List.ofFn w₂))) ∧
      (⋃ w : Fin k → Bool, cylinderDisk hK θ hc (List.ofFn w)) =
        (superlevelSet K θ c (((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ k))ᶜ) := by
  obtain ⟨hX₀_comp, hX₀_conn, hY_spec, hY_disj, hY_union⟩ := branchDisks_spec hK θ hc
  have h_word : ∀ w : List Bool,
      IsCompact (cylinderDisk hK θ hc w) ∧
      IsConnected (cylinderDisk hK θ hc w) ∧
      cylinderDisk hK θ hc w ⊆ exteriorDisk K θ c ∧
      (qrQuad K θ c)^[w.length] '' cylinderDisk hK θ hc w = exteriorDisk K θ c ∧
      Set.InjOn ((qrQuad K θ c)^[w.length]) (cylinderDisk hK θ hc w) := by
    intro w
    induction w with
    | nil =>
      refine ⟨hX₀_comp, hX₀_conn, Subset.rfl, ?_, Set.injOn_id _⟩
      simp [cylinderDisk]
    | cons b bs ih =>
      obtain ⟨hbs_comp, hbs_conn, hbs_sub, hbs_img, hbs_inj⟩ := ih
      obtain ⟨hYb_comp, hYb_conn, hYb_sub, hYb_img, hYb_inj⟩ := hY_spec b
      let f_b : ↥(branchDisks hK θ hc b) → ↥(exteriorDisk K θ c) := fun z ↦
        ⟨qrQuad K θ c z.1, hYb_img ▸ ⟨z.1, z.2, rfl⟩⟩
      have hfb_bij : Function.Bijective f_b :=
        ⟨fun z₁ z₂ h ↦ Subtype.ext (hYb_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
         fun y ↦ by
           obtain ⟨z, hz, hfz⟩ : y.1 ∈ qrQuad K θ c '' branchDisks hK θ hc b := hYb_img.symm ▸ y.2
           exact ⟨⟨z, hz⟩, Subtype.ext hfz⟩⟩
      have _ : CompactSpace ↥(branchDisks hK θ hc b) := isCompact_iff_compactSpace.mp hYb_comp
      have _ : T2Space ↥(exteriorDisk K θ c) := inferInstance
      let e_b : ↥(branchDisks hK θ hc b) ≃ₜ ↥(exteriorDisk K θ c) :=
        (Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective f_b hfb_bij)
          (((continuous_qrQuad K θ c).comp continuous_subtype_val).subtype_mk _))
      have heq_img : cylinderDisk hK θ hc (b :: bs) =
          Subtype.val ''
            (e_b.symm '' {y : ↥(exteriorDisk K θ c) | y.1 ∈ cylinderDisk hK θ hc bs}) := by
        ext z; simp only [cylinderDisk, mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨hzY, hzbs⟩
          refine ⟨⟨z, hzY⟩, ⟨e_b ⟨z, hzY⟩, hzbs, e_b.symm_apply_apply ⟨z, hzY⟩⟩, rfl⟩
        · rintro ⟨x, ⟨y, hybs, rfl⟩, rfl⟩
          refine ⟨(e_b.symm y).2, ?_⟩
          have hval : qrQuad K θ c (e_b.symm y).1 = (e_b (e_b.symm y)).1 := rfl
          rw [hval, e_b.apply_symm_apply]
          exact hybs
      have hsub_ext : {y : ↥(exteriorDisk K θ c) | y.1 ∈ cylinderDisk hK θ hc bs} ≃ₜ
          ↥(cylinderDisk hK θ hc bs) :=
        { toFun := fun y ↦ ⟨y.1.1, y.2⟩
          invFun := fun z ↦ ⟨⟨z.1, hbs_sub z.2⟩, z.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y ↦ y.2
          continuous_invFun :=
            ((continuous_subtype_val.subtype_mk (fun z : ↥(cylinderDisk hK θ hc bs) ↦
              hbs_sub z.2)).subtype_mk fun z ↦ z.2) }
      have _ : CompactSpace ↥(exteriorDisk K θ c) := isCompact_iff_compactSpace.mp hX₀_comp
      have hsub_comp : IsCompact {y : ↥(exteriorDisk K θ c) | y.1 ∈ cylinderDisk hK θ hc bs} :=
        (hbs_comp.isClosed.preimage continuous_subtype_val).isCompact
      have hsub_conn : IsConnected {y : ↥(exteriorDisk K θ c) | y.1 ∈ cylinderDisk hK θ hc bs} :=
        isConnected_iff_connectedSpace.mpr
          (hsub_ext.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hbs_conn))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [heq_img]
        exact (hsub_comp.image e_b.symm.continuous).image continuous_subtype_val
      · rw [heq_img]
        exact (hsub_conn.image _ e_b.symm.continuous.continuousOn).image _
          continuous_subtype_val.continuousOn
      · exact inter_subset_left.trans hYb_sub
      · rw [List.length_cons, Function.iterate_succ]
        have h1 : qrQuad K θ c '' cylinderDisk hK θ hc (b :: bs) = cylinderDisk hK θ hc bs := by
          ext y; simp only [cylinderDisk, mem_image, mem_inter_iff, mem_preimage]
          refine ⟨by rintro ⟨z, ⟨_, hzbs⟩, rfl⟩; exact hzbs, fun hybs ↦ ?_⟩
          obtain ⟨z, hzY, hfz⟩ : y ∈ qrQuad K θ c '' branchDisks hK θ hc b :=
            hYb_img.symm ▸ hbs_sub hybs
          exact ⟨z, ⟨hzY, hfz.symm ▸ hybs⟩, hfz⟩
        rw [image_comp, h1, hbs_img]
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [List.length_cons, Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
        have hstep := hbs_inj hz₁.2 hz₂.2 heq
        exact hYb_inj hz₁.1 hz₂.1 hstep
  have h_nested : ∀ (w : List Bool) (b : Bool),
      cylinderDisk hK θ hc (w ++ [b]) ⊆ cylinderDisk hK θ hc w := by
    intro w
    induction w with
    | nil =>
      intro b; simp only [List.nil_append]
      exact (h_word [b]).2.2.1
    | cons a as ih =>
      intro b z ⟨hzY, hz_as⟩
      exact ⟨hzY, ih b hz_as⟩
  have h_part : ∀ (k : ℕ),
      Pairwise (fun w₁ w₂ : Fin k → Bool ↦
        Disjoint (cylinderDisk hK θ hc (List.ofFn w₁))
          (cylinderDisk hK θ hc (List.ofFn w₂))) ∧
      (⋃ w : Fin k → Bool, cylinderDisk hK θ hc (List.ofFn w)) =
        (superlevelSet K θ c (((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ k))ᶜ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun w₁ w₂ hne ↦ absurd (Subsingleton.elim w₁ w₂) hne, ?_⟩
      ext z
      simp [exteriorDisk]
    | succ k ih =>
      obtain ⟨ih_disj, ih_union⟩ := ih
      refine ⟨?_, ?_⟩
      · intro w₁ w₂ hne
        rw [List.ofFn_succ, List.ofFn_succ]
        by_cases h0 : w₁ 0 = w₂ 0
        · rw [h0]
          have htail_ne : (fun i : Fin k ↦ w₁ i.succ) ≠ (fun i : Fin k ↦ w₂ i.succ) := by
            intro htail
            apply hne; ext i; refine Fin.cases h0 (fun j ↦ ?_) i
            exact congrFun htail j
          exact (ih_disj htail_ne).preimage (qrQuad K θ c) |>.mono inter_subset_right
            inter_subset_right
        · have hdisj_b : Disjoint (branchDisks hK θ hc (w₁ 0)) (branchDisks hK θ hc (w₂ 0)) := by
            cases hb1 : w₁ 0 <;> cases hb2 : w₂ 0 <;> simp [hb1, hb2] at h0
            · exact hY_disj
            · exact hY_disj.symm
          exact hdisj_b.mono inter_subset_left inter_subset_left
      · ext z
        simp only [mem_iUnion, List.ofFn_succ, cylinderDisk, mem_inter_iff, mem_preimage,
          mem_compl_iff, mem_superlevelSet_iff, not_lt]
        constructor
        · rintro ⟨w, hzY, hztail⟩
          have hz_half : z ∈ (superlevelSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))ᶜ := by
            rw [← hY_union]
            cases hb : w 0 <;> simp only [hb] at hzY ⊢
            · exact Or.inl hzY
            · exact Or.inr hzY
          have hqr_mem : qrQuad K θ c z ∈
              ⋃ u : Fin k → Bool, cylinderDisk hK θ hc (List.ofFn u) :=
            mem_iUnion.mpr ⟨fun i ↦ w i.succ, hztail⟩
          rw [ih_union] at hqr_mem
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt, qrGreen_qrQuad hK θ c] at hqr_mem
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h1 : (2 : ℝ) * qrGreen K θ c z ≤ ((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ k :=
            hqr_mem
          have h2 : qrGreen K θ c z ≤ ((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ, ← div_div]
            exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr h1
          exact h2
        · intro hz_le
          have hz_half : z ∈ (superlevelSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))ᶜ := by
            rw [mem_compl_iff, mem_superlevelSet_iff, not_lt]
            have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
            have ht₀_nn : 0 ≤ qrGreen K θ c 0 := qrGreen_nonneg hK θ c 0
            have h1 : ((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ (k + 1) ≤
                (3 / 2 : ℝ) * qrGreen K θ c 0 :=
              div_le_self (by positivity) hpow_ge
            have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
              have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              simpa using this
            have h2 : ((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ (k + 1) ≤
                ((3 / 2 : ℝ) * qrGreen K θ c 0) / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow2
            linarith
          rw [← hY_union] at hz_half
          have hqr_mem : qrQuad K θ c z ∈
              (superlevelSet K θ c (((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ k))ᶜ := by
            rw [mem_compl_iff, mem_superlevelSet_iff, not_lt, qrGreen_qrQuad hK θ c]
            rw [pow_succ, ← div_div] at hz_le
            exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hz_le
          rw [← ih_union] at hqr_mem
          rcases mem_iUnion.mp hqr_mem with ⟨u, hu⟩
          rcases hz_half with hz0 | hz1
          · refine ⟨Fin.cons false u, ?_, ?_⟩
            · simpa using hz0
            · simpa using hu
          · refine ⟨Fin.cons true u, ?_, ?_⟩
            · simpa using hz1
            · simpa using hu
  exact ⟨h_word, h_nested, h_part⟩

/-- Properties of the infinite cylinders $K_\omega$ (`infiniteCylinder hK θ hc ω`): each $K_\omega$
is nonempty, compact, connected, and contained in $BO(H_{K,\theta,c})$, and distinct sequences
$\omega_1 \ne \omega_2$ produce disjoint cylinders $K_{\omega_1} \cap K_{\omega_2} = \emptyset$. -/
theorem infiniteCylinder_spec {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) :
    (∀ ω : ℕ → Bool,
      IsCompact (infiniteCylinder hK θ hc ω) ∧
      IsConnected (infiniteCylinder hK θ hc ω) ∧
      infiniteCylinder hK θ hc ω ⊆ boundedOrbitSet (qrQuad K θ c)) ∧
    Pairwise fun ω₁ ω₂ : ℕ → Bool ↦
      Disjoint (infiniteCylinder hK θ hc ω₁) (infiniteCylinder hK θ hc ω₂) := by
  obtain ⟨h_word, h_nested, h_part⟩ := cylinderDisk_spec hK θ hc
  have hprefix_succ : ∀ (ω : ℕ → Bool) (k : ℕ),
      (List.ofFn fun i : Fin (k + 1) ↦ ω i.1) =
        (List.ofFn fun i : Fin k ↦ ω i.1) ++ [ω k] := by
    intro ω k
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · rfl
      · have hik : i = k := by simp at hi1; omega
        subst hik; simp
  have hanti : ∀ (ω : ℕ → Bool),
      Antitone fun k : ℕ ↦ cylinderDisk hK θ hc (List.ofFn fun i : Fin k ↦ ω i.1) := by
    intro ω a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      dsimp only
      rw [hprefix_succ]
      exact (h_nested _ _).trans ih
  have ht₀_pos : 0 < qrGreen K θ c 0 := by
    apply qrGreen_pos_of_mem_escapingSet hK θ c
    rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact hc
  refine ⟨fun ω ↦ ?_, fun ω₁ ω₂ hne ↦ ?_⟩
  · have hconn : IsConnected (infiniteCylinder hK θ hc ω) :=
      TauCeti.isConnected_iInter_of_directed
        (fun a b ↦ ⟨max a b, hanti ω (le_max_left a b), hanti ω (le_max_right a b)⟩)
        (fun k ↦ (h_word _).2.1.nonempty)
        (fun k ↦ (h_word _).1)
        (fun k ↦ (h_word _).2.1.isPreconnected)
    have hcomp : IsCompact (infiniteCylinder hK θ hc ω) :=
      (h_word []).1.of_isClosed_subset
        (isClosed_iInter fun k ↦ (h_word _).1.isClosed)
        (iInter_subset_of_subset 0 Subset.rfl)
    have hsub_bo : infiniteCylinder hK θ hc ω ⊆ boundedOrbitSet (qrQuad K θ c) := by
      let tk : ℕ → ℝ := fun k ↦ ((3 / 2 : ℝ) * qrGreen K θ c 0) / (2 : ℝ) ^ k
      have htk_pos : ∀ k : ℕ, 0 < tk k := fun k ↦ by dsimp [tk]; positivity
      have htk_tend : Tendsto tk atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : tk = fun k : ℕ ↦ ((3 / 2 : ℝ) * qrGreen K θ c 0) * ((1 / 2 : ℝ)) ^ k := by
          ext k; dsimp [tk]; rw [one_div, inv_pow, div_eq_mul_inv]
        rw [h2]; simpa using h1.const_mul ((3 / 2 : ℝ) * qrGreen K θ c 0)
      rw [boundedOrbitSet_eq_iInter_seq_compl_superlevelSet hK θ c htk_pos htk_tend]
      refine iInter_mono fun k ↦ ?_
      rw [← (h_part k).2]
      exact subset_iUnion (fun w : Fin k → Bool ↦ cylinderDisk hK θ hc (List.ofFn w))
        (fun i : Fin k ↦ ω i.1)
    exact ⟨hcomp, hconn, hsub_bo⟩
  · have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨n, hn⟩ := hex
    have hw_ne : (fun i : Fin (n + 1) ↦ ω₁ i.1) ≠ (fun i : Fin (n + 1) ↦ ω₂ i.1) := fun h ↦
      hn (congrFun h ⟨n, Nat.lt_succ_self n⟩)
    exact ((h_part (n + 1)).1 hw_ne).mono
      (iInter_subset_of_subset (n + 1) Subset.rfl)
      (iInter_subset_of_subset (n + 1) Subset.rfl)

/-- **Theorem 1.2 (part 2a)** (`\label{thm:conn}`): When $c \notin \mathcal{M}_{K,\theta}$, the
Cantor space $\{0, 1\}^{\mathbb{N}}$ embeds injectively into the connected components of
$BO(H_{K,\theta,c})$, so $BO(H_{K,\theta,c})$ has uncountably many connected components. -/
theorem exists_injective_cantor_connectedComponents_boundedOrbitSet {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∉ mandelbrotQR K θ) :
    ∃ ι : (ℕ → Bool) → ConnectedComponents ↥(boundedOrbitSet (qrQuad K θ c)),
      Function.Injective ι := by
  obtain ⟨hinf, _⟩ := infiniteCylinder_spec hK θ hc
  choose z_ω hz_mem using fun ω : ℕ → Bool ↦ (hinf ω).2.1.nonempty
  refine ⟨fun ω ↦ ConnectedComponents.mk ⟨z_ω ω, (hinf ω).2.2 (hz_mem ω)⟩, fun ω₁ ω₂ heq ↦ ?_⟩
  by_contra hne
  have hclopen : ∀ k : ℕ, IsClopen
      {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
        (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (ω₁ k)} := by
    intro k
    obtain ⟨_, _, hY_spec, hY_disj, hY_union⟩ := branchDisks_spec hK θ hc
    refine ⟨(hY_spec (ω₁ k)).1.isClosed.preimage
      (((continuous_qrQuad K θ c).iterate k).comp continuous_subtype_val), ?_⟩
    have heq_compl :
        {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
          (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (ω₁ k)} =
        {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
          (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (!(ω₁ k))}ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff]
      refine ⟨fun h1 h2 ↦ ?_, fun hnot ↦ ?_⟩
      · have hdisj_b : Disjoint (branchDisks hK θ hc (ω₁ k))
            (branchDisks hK θ hc (!(ω₁ k))) := by
          cases hb : ω₁ k <;> [exact hY_disj; exact hY_disj.symm]
        exact disjoint_left.mp hdisj_b h1 h2
      · have hiter_bo : (qrQuad K θ c)^[k] x.1 ∈ boundedOrbitSet (qrQuad K θ c) := by
          obtain ⟨M, hM_pos, hM⟩ := x.2
          exact ⟨M, hM_pos, fun n ↦ by rw [← Function.iterate_add_apply]; exact hM (n + k)⟩
        have hiter_half : (qrQuad K θ c)^[k] x.1 ∈
            (superlevelSet K θ c ((3 / 4 : ℝ) * qrGreen K θ c 0))ᶜ := by
          rw [mem_compl_iff, mem_superlevelSet_iff, not_lt,
            qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c hiter_bo]
          have ht₀_pos : 0 < qrGreen K θ c 0 := by
            apply qrGreen_pos_of_mem_escapingSet hK θ c
            rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
            exact hc
          linarith
        rw [← hY_union] at hiter_half
        cases hb : ω₁ k <;> simp [hb] at hiter_half hnot ⊢ <;> tauto
    rw [heq_compl]
    exact ((hY_spec (!(ω₁ k))).1.isClosed.preimage
      (((continuous_qrQuad K θ c).iterate k).comp continuous_subtype_val)).isOpen_compl
  have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hmem_of_cyl : ∀ (ω : ℕ → Bool) (z : ℂ), z ∈ infiniteCylinder hK θ hc ω →
      ∀ j : ℕ, (qrQuad K θ c)^[j] z ∈ branchDisks hK θ hc (ω j) := by
    intro ω z hz j
    have hzj : z ∈ cylinderDisk hK θ hc (List.ofFn fun i : Fin (j + 1) ↦ ω i.1) :=
      mem_iInter.mp hz (j + 1)
    have hstep : ∀ (m : ℕ) (u : ℂ) (f : Fin (m + 1) → Bool),
        u ∈ cylinderDisk hK θ hc (List.ofFn f) →
        (qrQuad K θ c)^[m] u ∈ branchDisks hK θ hc (f ⟨m, Nat.lt_succ_self m⟩) := by
      intro m
      induction m with
      | zero =>
        intro u f hu
        rw [List.ofFn_succ, List.ofFn_zero, cylinderDisk] at hu
        exact hu.1
      | succ m ihm =>
        intro u f hu
        rw [List.ofFn_succ, cylinderDisk] at hu
        rw [Function.iterate_succ_apply]
        exact ihm (qrQuad K θ c u) (fun i ↦ f i.succ) hu.2
    simpa using hstep j z (fun i : Fin (j + 1) ↦ ω i.1) hzj
  have h1_in : (⟨z_ω ω₁, (hinf ω₁).2.2 (hz_mem ω₁)⟩ :
      ↥(boundedOrbitSet (qrQuad K θ c))) ∈
      {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
        (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (ω₁ k)} :=
    hmem_of_cyl ω₁ (z_ω ω₁) (hz_mem ω₁) k
  have h2_in : (⟨z_ω ω₂, (hinf ω₂).2.2 (hz_mem ω₂)⟩ :
      ↥(boundedOrbitSet (qrQuad K θ c))) ∈
      {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
        (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (ω₁ k)} := by
    have _ : CompactSpace ↥(boundedOrbitSet (qrQuad K θ c)) :=
      isCompact_iff_compactSpace.mp (isCompact_boundedOrbitSet_qrQuad hK θ c)
    let p₁ : ↥(boundedOrbitSet (qrQuad K θ c)) := ⟨z_ω ω₁, (hinf ω₁).2.2 (hz_mem ω₁)⟩
    have hcc_sub : connectedComponent p₁ ⊆
        {x : ↥(boundedOrbitSet (qrQuad K θ c)) |
          (qrQuad K θ c)^[k] x.1 ∈ branchDisks hK θ hc (ω₁ k)} :=
      connectedComponent_eq_iInter_isClopen p₁ ▸
        iInter_subset_of_subset ⟨_, hclopen k, h1_in⟩ Subset.rfl
    apply hcc_sub
    rw [ConnectedComponents.coe_eq_coe.mp heq]
    exact mem_connectedComponent
  have h2_own := hmem_of_cyl ω₂ (z_ω ω₂) (hz_mem ω₂) k
  obtain ⟨_, _, _, hY_disj, _⟩ := branchDisks_spec hK θ hc
  have hdisj_b : Disjoint (branchDisks hK θ hc (ω₁ k)) (branchDisks hK θ hc (ω₂ k)) := by
    cases hb1 : ω₁ k <;> cases hb2 : ω₂ k <;> simp [hb1, hb2] at hk
    · exact hY_disj
    · exact hY_disj.symm
  exact disjoint_left.mp hdisj_b h2_in h2_own

/-- **Theorem 1.2 (part 2b)** (`\label{thm:conn}`): If $c \notin \mathcal{M}_{K,\theta}$, then
both $BO(H_{K,\theta,c})$ and $\partial I(H_{K,\theta,c})$ have uncountably many connected
components. -/
theorem uncountable_connectedComponents_boundedOrbitSet_of_notMem_mandelbrotQR {K : ℝ} (hK : 1 < K)
    (θ : ℝ) {c : ℂ} (hc : c ∉ mandelbrotQR K θ) :
    Uncountable (ConnectedComponents ↥(boundedOrbitSet (qrQuad K θ c))) := by
  obtain ⟨ι, hinj⟩ := exists_injective_cantor_connectedComponents_boundedOrbitSet hK θ hc
  have hunc : Uncountable (ℕ → Bool) := by
    classical
    rw [← not_countable_iff]
    intro hcnt
    have hinj_set : Function.Injective (fun (g : Set ℕ) (n : ℕ) ↦ decide (n ∈ g)) := by
      intro g₁ g₂ h
      ext n
      simpa using congrFun h n
    have hcnt_set : Countable (Set ℕ) := hinj_set.countable
    obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective e he
  exact @Function.Injective.uncountable _ _ hunc _ hinj

theorem uncountable_connectedComponents_frontier_escapingSet_of_notMem_mandelbrotQR {K : ℝ}
    (hK : 1 < K) (θ : ℝ) {c : ℂ} (hc : c ∉ mandelbrotQR K θ) :
    Uncountable (ConnectedComponents ↥(frontier (escapingSet (qrQuad K θ c)))) := by
  have hbo_eq : (boundedOrbitSet (qrQuad K θ c))ᶜ = escapingSet (qrQuad K θ c) := by
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, compl_compl]
  rw [← hbo_eq, frontier_compl]
  exact Topology.uncountable_connectedComponents_frontier_of_compact_connected_compl
    (isCompact_boundedOrbitSet_qrQuad hK θ c)
    (by rw [hbo_eq]; exact isConnected_escapingSet hK θ c)
    (uncountable_connectedComponents_boundedOrbitSet_of_notMem_mandelbrotQR hK θ hc)

/-- **Theorem 1.2** (`\label{thm:conn}`, combined dichotomy): For $K > 1$, $\theta \in \mathbb{R}$,
and $c \in \mathbb{C}$, $\partial I(H_{K,\theta,c})$ is connected if $c \in \mathcal{M}_{K,\theta}$,
and has uncountably many connected components if $c \notin \mathcal{M}_{K,\theta}$. -/
theorem connectivity_dichotomy_frontier_escapingSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    (c ∈ mandelbrotQR K θ → IsConnected (frontier (escapingSet (qrQuad K θ c)))) ∧
    (c ∉ mandelbrotQR K θ →
      Uncountable (ConnectedComponents ↥(frontier (escapingSet (qrQuad K θ c))))) :=
  ⟨isConnected_frontier_escapingSet_of_mem_mandelbrotQR hK θ,
   uncountable_connectedComponents_frontier_escapingSet_of_notMem_mandelbrotQR hK θ⟩

end Papers.arxiv_2408_11256
