module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.OracleModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Scaman Network Graphs and Exact Spectral-Gap Mixing Matrices (`arXiv:2402.02569v1`)

This module formalizes the network graphs, extended-distance vertex subsets $\mathcal{C}_\sigma$,
and exact-spectral-gap mixing matrices from Section 4 and Appendix B.3 of `arXiv:2402.02569v1`
(adapting Scaman, Bach, Bubeck, Lee, and Massoulié, ICML 2017):

- **Extended-distance far set $\mathcal{C}_\sigma$ (`farSet`)**: vertices at extended graph distance
  at least $\sigma$ from every vertex of $\mathcal{C}$ (using `SimpleGraph.edist` in
  $\mathbb{N}_\infty$).
- **Linear path graph (`SimpleGraph.pathGraph`)**: undirected path on `Fin n` with exact
  shortest-path distance `|i - j|` and balanced separated subsets `pathSourceSet`, `farSet`
  separated by $\sigma = \lceil 15n / 16 \rceil - 1$.
- **$K_3$ mixing matrix (`k3MixingMatrix`, $m = 2$, $\gamma \in (1/3, 1]$)**: closed-form gossip
  matrix on the complete graph `⊤ : SimpleGraph (Fin 3)` achieving `IsMixingMatrix` and exact
  spectral gap $\gamma(\mathbf{W}) = \gamma$.
- **Weighted path Laplacian (`pathLaplacian`, $m \ge 3$, $\gamma \in (0, 1/3]$)**: continuous family
  of weighted path Laplacians $\hat{\mathbf{R}}_l$ ($l \in [0, 1]$), DCT-II eigenbasis at $l = 0$,
  rank bound at $l = 1$, and intermediate-value construction of $\mathbf{W} = \mathbf{I} -
  \hat{\mathbf{R}}_l / \lambda_1(\hat{\mathbf{R}}_l)$ achieving
  `IsMixingMatrix (SimpleGraph.pathGraph n) γ W` with exact spectral gap $\gamma(\mathbf{W}) =
  \gamma$ and $\sigma \ge 1 / (5\sqrt{\gamma})$.

## Main declarations

- `Papers.arxiv_2402_02569.farSet`, `disjoint_farSet`: $\sigma$-separated vertex set
  $\mathcal{C}_\sigma$ via `SimpleGraph.edist`.
- `Papers.arxiv_2402_02569.edist_pathGraph_eq`: exact shortest-path distance on
  `SimpleGraph.pathGraph n`.
- `Papers.arxiv_2402_02569.iotaGap`, `scamanM`: spectral-gap threshold sequence $\iota_m$ and
  graph-size selector $m = \lfloor \pi / \arccos((1 - \gamma)/(1 + \gamma)) \rfloor$.
- `Papers.arxiv_2402_02569.k3MixingMatrix`, `exists_k3_mixingMatrix`: $m = 2$ ($K_3$) mixing
  matrix for $\gamma \in (1/3, 1]$.
- `Papers.arxiv_2402_02569.pathLaplacian`, `exists_pathGraph_mixingMatrix`: $m \ge 3$ weighted
  path Laplacian and mixing matrix for $\gamma \in (0, 1/3]$.

## Source correspondence

- `main.tex`, lines 409, 429--431, and 1103--1211.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_02569

open Filter Topology BigOperators Set
open scoped RealInnerProductSpace

/-! ### Extended-distance $\sigma$-separated vertex set $\mathcal{C}_\sigma$ -/

/-- Set $\mathcal{C}_\sigma = \{v \in \mathcal{V} : \mathrm{dis}(\mathcal{C}, v) \ge \sigma\}$ of
vertices at extended graph distance at least $\sigma$ from every vertex of $\mathcal{C}$, defined
via `SimpleGraph.edist` so disconnected vertices correctly have distance $\top \ge \sigma$. -/
noncomputable def farSet {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (σ : ℕ) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun v ↦ ∀ u ∈ C, (σ : ℕ∞) ≤ G.edist u v) (Classical.decPred _)
    Finset.univ

theorem farSet_def {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (σ : ℕ) :
    farSet G C σ =
      @Finset.filter (Fin n) (fun v ↦ ∀ u ∈ C, (σ : ℕ∞) ≤ G.edist u v) (Classical.decPred _)
        Finset.univ := by rfl

@[simp]
theorem mem_farSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {σ : ℕ}
    {v : Fin n} :
    v ∈ farSet G C σ ↔ ∀ u ∈ C, (σ : ℕ∞) ≤ G.edist u v := by
  simp [farSet_def]

/-- Whenever $\sigma \ge 1$, $\mathcal{C}$ and $\mathcal{C}_\sigma$ are disjoint. -/
theorem disjoint_farSet {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) {σ : ℕ}
    (hσ : 1 ≤ σ) :
    Disjoint C (farSet G C σ) := by
  rw [Finset.disjoint_left]
  intro v hvC hvFar
  have hle := mem_farSet_iff.mp hvFar v hvC
  rw [SimpleGraph.edist_self] at hle
  have h0 : σ ≤ 0 := by exact_mod_cast hle
  omega

/-! ### Linear path graph `SimpleGraph.pathGraph` and separated subsets -/

private theorem nat_dist_le_walk_length {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    Nat.dist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    have hab_dist : Nat.dist a.val b.val = 1 := by
      rw [SimpleGraph.pathGraph_adj] at hab
      unfold Nat.dist
      omega
    calc
      Nat.dist a.val c.val ≤ Nat.dist a.val b.val + Nat.dist b.val c.val :=
        Nat.dist.triangle_inequality _ _ _
      _ ≤ 1 + rest.length := by omega
      _ = (SimpleGraph.Walk.cons hab rest).length := by simp [Nat.add_comm]

private theorem exists_pathWalk_le {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val →
      ∃ p : (SimpleGraph.pathGraph n).Walk u v, p.length = d
  | 0, u, v, h => by
      have huv : u = v := Fin.ext (by omega)
      subst huv
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | d + 1, u, v, h => by
      let w : Fin n := ⟨u.val + 1, by omega⟩
      have hadj : (SimpleGraph.pathGraph n).Adj u w := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨q, hq⟩ := exists_pathWalk_le d w v (by simp [w]; omega)
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- Exact shortest-path extended distance `(SimpleGraph.pathGraph n).edist u v = |u - v|` on
`SimpleGraph.pathGraph n`. -/
theorem edist_pathGraph_eq {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = (Nat.dist u.val v.val : ℕ∞) := by
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · obtain ⟨p, hp⟩ := exists_pathWalk_le (v.val - u.val) u v (Nat.add_sub_of_le huv)
      rw [Nat.dist_eq_sub_of_le huv]
      exact (SimpleGraph.Walk.edist_le p).trans_eq (by exact_mod_cast hp)
    · rw [SimpleGraph.edist_comm, Nat.dist_comm, Nat.dist_eq_sub_of_le hvu]
      obtain ⟨p, hp⟩ := exists_pathWalk_le (u.val - v.val) v u (Nat.add_sub_of_le hvu)
      exact (SimpleGraph.Walk.edist_le p).trans_eq (by exact_mod_cast hp)
  · refine le_iInf fun p ↦ ?_
    exact_mod_cast nat_dist_le_walk_length p

private theorem nat_ceil_div_eq (a b : ℕ) (hb : 0 < b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (Nat.sub_lt hb zero_lt_one)]
  · set q := (a + b - 1) / b
    have hmod : q * b + (a + b - 1) % b = a + b - 1 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (a + b - 1) b
    have hlt_mod : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
    have h_le : a ≤ q * b := by omega
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqp
      · simp [hq0] at h_le; omega
      · exact hqp
    have h_gt : (q - 1) * b < a := by
      have hqb : q * b = (q - 1) * b + b := by
        calc
          q * b = ((q - 1) + 1) * b := by congr 1; omega
          _ = (q - 1) * b + b := by ring
      omega
    apply le_antisymm
    · exact Nat.ceil_le.mpr ((div_le_iff₀ hbR).mpr (by exact_mod_cast h_le))
    · have hltR : ((q - 1 : ℕ) : ℝ) < (a : ℝ) / (b : ℝ) :=
        (lt_div_iff₀ hbR).mpr (by exact_mod_cast h_gt)
      have hceil_lt := lt_of_lt_of_le hltR (Nat.le_ceil _)
      have hnat_lt : q - 1 < Nat.ceil ((a : ℝ) / (b : ℝ)) := by exact_mod_cast hceil_lt
      omega

/-- Left endpoint source set $\mathcal{C} = \{0, \dots, \lceil n / 32 \rceil - 1\}$ on
`SimpleGraph.pathGraph n`. -/
noncomputable def pathSourceSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u ↦ u.val < Nat.ceil ((n : ℝ) / 32))

/-- Path separation threshold $\sigma = \lceil 15 n / 16 \rceil - 1$. -/
noncomputable def pathSepDist (n : ℕ) : ℕ :=
  Nat.ceil (15 * (n : ℝ) / 16) - 1

private theorem card_pathSourceSet {n : ℕ} (hn : 3 ≤ n) :
    (pathSourceSet n).card = (n + 31) / 32 := by
  have hceil : Nat.ceil ((n : ℝ) / 32) = (n + 31) / 32 := by
    have h32 : (32 : ℝ) = ((32 : ℕ) : ℝ) := by norm_num
    rw [h32]
    exact nat_ceil_div_eq n 32 (by norm_num)
  set k := (n + 31) / 32
  have hk_le : k ≤ n := by omega
  have heq : pathSourceSet n = (Finset.range k).attach.map
      ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk_le⟩,
       fun a b h ↦ Subtype.ext (by simpa using congr_arg Fin.val h)⟩ := by
    ext u
    simp only [pathSourceSet, hceil, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · intro hu
      exact ⟨⟨u.val, Finset.mem_range.mpr hu⟩, Fin.ext rfl⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩
      exact Finset.mem_range.mp hm
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private theorem pathSepDist_eq (n : ℕ) :
    pathSepDist n = (15 * n + 15) / 16 - 1 := by
  have hceil : Nat.ceil (15 * (n : ℝ) / 16) = (15 * n + 15) / 16 := by
    have hcast : 15 * (n : ℝ) / 16 = ((15 * n : ℕ) : ℝ) / ((16 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, nat_ceil_div_eq (15 * n) 16 (by norm_num)]
    rfl
  rw [pathSepDist, hceil]

theorem pathSourceSet_farSet_props {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ pathSepDist n ∧
      1 ≤ (pathSourceSet n).card ∧
      (n : ℝ) / 32 ≤ ((pathSourceSet n).card : ℝ) ∧
      (pathSourceSet n).card ≤
        (farSet (SimpleGraph.pathGraph n) (pathSourceSet n) (pathSepDist n)).card := by
  have hσ_eq := pathSepDist_eq n
  have hcard_eq := card_pathSourceSet hn
  set k := (n + 31) / 32
  set σ := pathSepDist n
  have hσ_ge : 1 ≤ σ := by omega
  have hk_ge : 1 ≤ k := by omega
  have hceil32 : Nat.ceil ((n : ℝ) / 32) = k := by
    have h32 : (32 : ℝ) = ((32 : ℕ) : ℝ) := by norm_num
    rw [h32]
    exact nat_ceil_div_eq n 32 (by norm_num)
  have hk_real : (n : ℝ) / 32 ≤ (k : ℝ) := by
    rw [← hceil32]
    exact Nat.le_ceil _
  have hfit : 2 * k + σ ≤ n + 1 := by omega
  let tail : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ n - k ≤ v.val)
  have htail_sub : tail ⊆ farSet (SimpleGraph.pathGraph n) (pathSourceSet n) σ := by
    intro v hv
    simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [mem_farSet_iff]
    intro u hu
    simp only [pathSourceSet, hceil32, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [edist_pathGraph_eq]
    have hle : u.val ≤ v.val := by omega
    rw [Nat.dist_eq_sub_of_le hle]
    have hdiff : σ ≤ v.val - u.val := by omega
    exact_mod_cast hdiff
  have htail_card : tail.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun v _ ↦ v.val - (n - k)) ?_ ?_ ?_
    · intro v hv
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact Fin.ext (by omega)
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      refine ⟨⟨n - k + m, by omega⟩, ?_, by dsimp; omega⟩
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  refine ⟨hσ_ge, ?_, ?_, ?_⟩
  · omega
  · rwa [hcard_eq]
  · rw [hcard_eq, ← htail_card]
    exact Finset.card_le_card htail_sub

/-! ### Scaman spectral-gap thresholds $\iota_m$ and $m(\gamma)$ -/

/-- Spectral-gap threshold $\iota_m = \frac{1 - \cos(\pi / m)}{1 + \cos(\pi / m)}$. -/
noncomputable def iotaGap (m : ℕ) : ℝ :=
  (1 - Real.cos (Real.pi / m)) / (1 + Real.cos (Real.pi / m))

theorem iotaGap_def (m : ℕ) :
    iotaGap m = (1 - Real.cos (Real.pi / m)) / (1 + Real.cos (Real.pi / m)) := by rfl

/-- Graph-size parameter $m(\gamma) = \lfloor \pi / \arccos((1 - \gamma)/(1 + \gamma)) \rfloor$. -/
noncomputable def scamanM (γ : ℝ) : ℕ :=
  Nat.floor (Real.pi / Real.arccos ((1 - γ) / (1 + γ)))

theorem scamanM_def (γ : ℝ) :
    scamanM γ = Nat.floor (Real.pi / Real.arccos ((1 - γ) / (1 + γ))) := by rfl

theorem scamanM_props {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) (1 / 3)) :
    3 ≤ scamanM γ ∧
      iotaGap (scamanM γ + 1) < γ ∧
      γ ≤ iotaGap (scamanM γ) ∧
      2 / ((scamanM γ + 1 : ℝ) ^ 2) < γ ∧
      1 / (5 * Real.sqrt γ) ≤ (pathSepDist (scamanM γ) : ℝ) := by
  rcases hγ with ⟨hγ_pos, hγ_le⟩
  set x := (1 - γ) / (1 + γ)
  have hx_ge_half : (1 / 2 : ℝ) ≤ x := by
    dsimp [x]; rw [le_div_iff₀ (by linarith)]; linarith
  have hx_lt_one : x < 1 := by
    dsimp [x]; rw [div_lt_one (by linarith)]; linarith
  set θ := Real.arccos x
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx_lt_one
  have hθ_le_third : θ ≤ Real.pi / 3 := by
    have h1 : Real.arccos x ≤ Real.arccos (1 / 2) := Real.arccos_le_arccos hx_ge_half
    have hcos3 : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hdiv_ge3 : (3 : ℝ) ≤ Real.pi / θ := by
    rw [le_div_iff₀ hθ_pos]; linarith
  set m := scamanM γ
  have hm_ge3 : 3 ≤ m := Nat.le_floor hdiv_ge3
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_le_div : (m : ℝ) ≤ Real.pi / θ := Nat.floor_le (by positivity)
  have hdiv_lt_succ : Real.pi / θ < (m : ℝ) + 1 := by
    simpa [m, scamanM] using Nat.lt_floor_add_one (Real.pi / θ)
  have hθ_le_pim : θ ≤ Real.pi / m := (le_div_iff₀ hm_pos).mpr
    (by have := (le_div_iff₀ hθ_pos).mp hm_le_div; linarith)
  have hpim1_lt_θ : Real.pi / ((m : ℝ) + 1) < θ := (div_lt_iff₀ (by positivity)).mpr
    (by have := (div_lt_iff₀ hθ_pos).mp hdiv_lt_succ; linarith)
  have hcos_θ : Real.cos θ = x := Real.cos_arccos (by linarith) hx_lt_one.le
  have hcos_m_le : Real.cos (Real.pi / m) ≤ x := by
    rw [← hcos_θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ m by omega))⟩
      hθ_le_pim
  have hx_lt_cos_m1 : x < Real.cos (Real.pi / ((m : ℝ) + 1)) := by
    rw [← hcos_θ]
    exact Real.strictAntiOn_cos ⟨by positivity,
        (div_le_self Real.pi_pos.le (by linarith)).trans le_rfl⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hpim1_lt_θ
  have h1_add_cosm : 0 < 1 + Real.cos (Real.pi / m) := by
    have hnn : 0 ≤ Real.cos (Real.pi / m) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
        div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two
          (by exact_mod_cast (show 2 ≤ m by omega))⟩
    linarith
  have h1_add_cosm1 : 0 < 1 + Real.cos (Real.pi / ((m : ℝ) + 1)) := by linarith
  have hγ_le_iota : γ ≤ iotaGap m := by
    rw [iotaGap_def, le_div_iff₀ h1_add_cosm]
    have hmul := (le_div_iff₀ (by linarith : 0 < 1 + γ)).mp hcos_m_le
    linarith
  have hiota_lt_γ : iotaGap (m + 1) < γ := by
    rw [iotaGap_def, Nat.cast_add, Nat.cast_one, div_lt_iff₀ h1_add_cosm1]
    have hmul := (div_lt_iff₀ (by linarith : 0 < 1 + γ)).mp hx_lt_cos_m1
    linarith
  have htwo_lt_iota : 2 / ((m + 1 : ℝ) ^ 2) < iotaGap (m + 1) := by
    rw [iotaGap_def, Nat.cast_add, Nat.cast_one]
    set φ := Real.pi / (2 * ((m : ℝ) + 1))
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2φ : Real.pi / ((m : ℝ) + 1) = 2 * φ := by dsimp [φ]; field_simp [hm1_ne]
    have hφ_pos : 0 < φ := by dsimp [φ]; positivity
    have hφ_lt : φ < Real.pi / 2 := by
      dsimp [φ]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
    have htan : φ < Real.tan φ := Real.lt_tan hφ_pos hφ_lt
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan
    have hsq : φ ^ 2 * Real.cos φ ^ 2 < Real.sin φ ^ 2 := by
      have h1 := pow_lt_pow_left₀ htan (by positivity) (by norm_num : 2 ≠ 0)
      simpa [mul_pow] using h1
    have hnum : 1 - Real.cos (2 * φ) = 2 * Real.sin φ ^ 2 := by
      have := Real.cos_two_mul φ
      have := Real.sin_sq_add_cos_sq φ
      linarith
    have hden : 1 + Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 := by
      rw [Real.cos_two_mul]; ring
    rw [h2φ, hnum, hden]
    have hdiv_gt : φ ^ 2 < (2 * Real.sin φ ^ 2) / (2 * Real.cos φ ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hpi_gt : 2 / ((m : ℝ) + 1) ^ 2 < φ ^ 2 := by
      dsimp [φ]
      rw [div_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi_sq : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hm1_sq : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    exact hpi_gt.trans hdiv_gt
  have htwo_lt_γ : 2 / ((m + 1 : ℝ) ^ 2) < γ := htwo_lt_iota.trans hiota_lt_γ
  have hσ_bound : 1 / (5 * Real.sqrt γ) ≤ (pathSepDist m : ℝ) := by
    have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    have hm1_gt : Real.sqrt (2 / γ) < (m : ℝ) + 1 := by
      have h1 : 2 / γ < ((m : ℝ) + 1) ^ 2 := by
        rw [div_lt_iff₀ hγ_pos]
        have := (div_lt_iff₀ (by positivity : 0 < ((m : ℝ) + 1) ^ 2)).mp htwo_lt_γ
        linarith
      exact (Real.sqrt_lt' (by positivity)).mpr h1
    have hσ_pos_nat : 1 ≤ Nat.ceil (15 * (m : ℝ) / 16) := by
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (15 * (m : ℝ) / 16)
        rw [h0] at this
        norm_num at this
        linarith)
    have hσ_ge_real : 15 * (m : ℝ) / 16 - 1 ≤ (pathSepDist m : ℝ) := by
      rw [pathSepDist, Nat.cast_sub hσ_pos_nat, Nat.cast_one]
      linarith [Nat.le_ceil (15 * (m : ℝ) / 16)]
    set s := 1 / Real.sqrt γ
    have hs_pos : 0 < s := by positivity
    have hs_ge_sqrt3 : Real.sqrt 3 ≤ s := by
      dsimp [s]
      rw [le_div_iff₀ hsqrtγ_pos]
      have hle1 : Real.sqrt 3 * Real.sqrt γ ≤ Real.sqrt 3 * Real.sqrt (1 / 3) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ_le) (Real.sqrt_nonneg _)
      have heq1 : Real.sqrt 3 * Real.sqrt (1 / 3) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      linarith
    have hsqrt2_s : Real.sqrt (2 / γ) = Real.sqrt 2 * s := by
      dsimp [s]
      rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num), Real.sqrt_inv, one_div]
    have h75_ge : 155 ≤ (75 * Real.sqrt 2 - 16) * s := by
      have h75_pos : 0 < 75 * Real.sqrt 2 - 16 := by
        have : (16 : ℝ) ^ 2 < (75 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hmul_s : (75 * Real.sqrt 2 - 16) * Real.sqrt 3 ≤ (75 * Real.sqrt 2 - 16) * s :=
        mul_le_mul_of_nonneg_left hs_ge_sqrt3 h75_pos.le
      have hbase : 155 + 16 * Real.sqrt 3 ≤ 75 * Real.sqrt 6 := by
        have hsq1 : (4960 * Real.sqrt 3) ^ 2 ≤ (8957 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have h1 : 4960 * Real.sqrt 3 ≤ 8957 :=
          (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq1
        have hsq2 : (155 + 16 * Real.sqrt 3) ^ 2 ≤ (75 * Real.sqrt 6) ^ 2 := by
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          nlinarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq2
      have hsqrt6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      nlinarith
    have h1 : (1 / 5 : ℝ) * s ≤ 15 / 16 * (Real.sqrt 2 * s - 1) - 1 := by linarith
    have h2 : 15 / 16 * (Real.sqrt 2 * s - 1) - 1 ≤ 15 * (m : ℝ) / 16 - 1 := by linarith
    have hrew : 1 / (5 * Real.sqrt γ) = (1 / 5 : ℝ) * s := by dsimp [s]; ring
    linarith
  exact ⟨hm_ge3, hiota_lt_γ, hγ_le_iota, by simpa using htwo_lt_γ, hσ_bound⟩

/-! ### Closed-form $K_3$ mixing matrix for $\gamma \in (1/3, 1]$ ($m = 2$) -/

/-- Closed-form mixing matrix $\mathbf{W} = \mathbf{I} - \frac{1}{3}\hat{\mathbf{R}}_l$ on $K_3$
with $l = \frac{3\gamma - 1}{2}$, having entries $\frac{1}{3}$ except
$W_{0,0} = W_{2,2} = \frac{5 - 3\gamma}{6}$ and $W_{0,2} = W_{2,0} = \frac{3\gamma - 1}{6}$. -/
noncomputable def k3MixingMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(5 - 3 * γ) / 6, 1 / 3, (3 * γ - 1) / 6],
              ![1 / 3, 1 / 3, 1 / 3],
              ![(3 * γ - 1) / 6, 1 / 3, (5 - 3 * γ) / 6]]

private noncomputable def k3BasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 <| match i with
    | 0 => fun _ ↦ 1 / Real.sqrt 3
    | 1 => fun j ↦ match j with | 0 => 1 / Real.sqrt 2 | 1 => 0 | 2 => -(1 / Real.sqrt 2)
    | 2 => fun j ↦ match j with
      | 0 => 1 / Real.sqrt 6 | 1 => -(2 / Real.sqrt 6) | 2 => 1 / Real.sqrt 6

private theorem orthonormal_k3BasisVec : Orthonormal ℝ k3BasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [k3BasisVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq]
  · field_simp; linarith
  · ring
  · ring
  · ring
  · field_simp; linarith
  · ring
  · ring
  · ring
  · field_simp; linarith

/-- Explicit $K_3$ mixing-matrix witness achieving spectral gap $\gamma \in (1/3, 1]$. -/
theorem exists_k3_mixingMatrix {γ : ℝ} (hγ : γ ∈ Ioc (1 / 3 : ℝ) 1) :
    ∃ (hW : IsMixingMatrix (⊤ : SimpleGraph (Fin 3)) γ (k3MixingMatrix γ)),
      spectralGap (k3MixingMatrix γ) hW.isHermitian = γ ∧
      (farSet (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3)) 1).card = 2 ∧
      1 / (5 * Real.sqrt γ) ≤ (1 : ℝ) := by
  rcases hγ with ⟨hγ_gt, hγ_le⟩
  let W := k3MixingMatrix γ
  have hHerm : W.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, k3MixingMatrix]
  have hOnes : W.mulVec (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> simp [W, k3MixingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hPSD : W.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hquad : star x ⬝ᵥ W.mulVec x =
        x 0 * ((5 - 3 * γ) / 6 * x 0 + 1 / 3 * x 1 + (3 * γ - 1) / 6 * x 2) +
        x 1 * (1 / 3 * x 0 + 1 / 3 * x 1 + 1 / 3 * x 2) +
        x 2 * ((3 * γ - 1) / 6 * x 0 + 1 / 3 * x 1 + (5 - 3 * γ) / 6 * x 2) := by
      simp [W, k3MixingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hquad]
    have hident : x 0 * ((5 - 3 * γ) / 6 * x 0 + 1 / 3 * x 1 + (3 * γ - 1) / 6 * x 2) +
        x 1 * (1 / 3 * x 0 + 1 / 3 * x 1 + 1 / 3 * x 2) +
        x 2 * ((3 * γ - 1) / 6 * x 0 + 1 / 3 * x 1 + (5 - 3 * γ) / 6 * x 2) =
        1 / 3 * (x 0 + x 1 + x 2) ^ 2 + (1 - γ) / 2 * (x 0 - x 2) ^ 2 := by ring
    rw [hident]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 2)]
  have hOneSubPSD : (1 - W).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hHerm)
      fun x ↦ ?_
    have hquad : star x ⬝ᵥ (1 - W).mulVec x =
        x 0 * (x 0 - ((5 - 3 * γ) / 6 * x 0 + 1 / 3 * x 1 + (3 * γ - 1) / 6 * x 2)) +
        x 1 * (x 1 - (1 / 3 * x 0 + 1 / 3 * x 1 + 1 / 3 * x 2)) +
        x 2 * (x 2 - ((3 * γ - 1) / 6 * x 0 + 1 / 3 * x 1 + (5 - 3 * γ) / 6 * x 2)) := by
      simp [W, k3MixingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hquad]
    have hident :
        x 0 * (x 0 - ((5 - 3 * γ) / 6 * x 0 + 1 / 3 * x 1 + (3 * γ - 1) / 6 * x 2)) +
        x 1 * (x 1 - (1 / 3 * x 0 + 1 / 3 * x 1 + 1 / 3 * x 2)) +
        x 2 * (x 2 - ((3 * γ - 1) / 6 * x 0 + 1 / 3 * x 1 + (5 - 3 * γ) / 6 * x 2)) =
        1 / 3 * (x 0 - x 1) ^ 2 + 1 / 3 * (x 1 - x 2) ^ 2 +
          (3 * γ - 1) / 6 * (x 0 - x 2) ^ 2 := by ring
    rw [hident]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]
  have hEntryPos : ∀ i j : Fin 3, 0 < W i j ↔ ((⊤ : SimpleGraph (Fin 3)).Adj i j ∨ i = j) := by
    intro i j
    have htrue : (⊤ : SimpleGraph (Fin 3)).Adj i j ∨ i = j := by
      simpa [SimpleGraph.top_adj] using ne_or_eq i j
    simp only [htrue, iff_true]
    fin_cases i <;> fin_cases j <;> simp [W, k3MixingMatrix] <;> linarith
  have hEntryZero : ∀ i j : Fin 3, ¬ ((⊤ : SimpleGraph (Fin 3)).Adj i j ∨ i = j) → W i j = 0 := by
    intro i j hnot
    exact absurd (by simpa [SimpleGraph.top_adj] using ne_or_eq i j) hnot
  let bas := basisOfLinearIndependentOfCardEqFinrank
    orthonormal_k3BasisVec.linearIndependent (by simp)
  have hbas : (bas : Fin 3 → EuclideanSpace ℝ (Fin 3)) = k3BasisVec :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let onb : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    bas.toOrthonormalBasis (hbas.symm ▸ orthonormal_k3BasisVec)
  have honb : (onb : Fin 3 → EuclideanSpace ℝ (Fin 3)) = k3BasisVec := by
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
  let μ : Fin 3 → ℝ := ![1, 1 - γ, 0]
  have hμ_anti : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> linarith
  have hSymm : (Matrix.toEuclideanLin W).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have heig_vec : ∀ i : Fin 3, Matrix.toEuclideanLin W (onb i) = μ i • onb i := by
    intro i
    rw [honb]
    ext r
    change (W.mulVec (k3BasisVec i).ofLp) r = μ i * k3BasisVec i r
    fin_cases i <;> fin_cases r <;>
      simp [k3BasisVec, W, k3MixingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, μ] <;>
      ring
  have heig_eq := hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin onb hμ_anti heig_vec
  have hsec : secondEigenvalue W hHerm = 1 - γ := by
    rw [secondEigenvalue_of_one_lt (by norm_num)]
    change hSymm.eigenvalues finrank_euclideanSpace ⟨1, by simp⟩ = 1 - γ
    rw [hSymm.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin
      (Fintype.card_fin 3), heig_eq]
    simp [μ]
  have hgap : spectralGap W hHerm = γ := by
    rw [spectralGap_def, hsec]; ring
  have hMix : IsMixingMatrix (⊤ : SimpleGraph (Fin 3)) γ W :=
    { isHermitian := hHerm
      mulVec_ones := hOnes
      posSemidef := hPSD
      one_sub_posSemidef := hOneSubPSD
      entry_pos_iff := hEntryPos
      entry_eq_zero_of_not := hEntryZero
      gamma_mem := ⟨by linarith, hγ_le⟩
      gap_ge := hgap.symm.le }
  have hfar : farSet (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3)) 1 = {1, 2} := by
    ext v
    rw [mem_farSet_iff]
    fin_cases v <;> simp [SimpleGraph.edist_top]
  have hsqrt_lb : 1 / (5 * Real.sqrt γ) ≤ (1 : ℝ) := by
    have hγ_pos : 0 < γ := by linarith
    have hsq : (1 : ℝ) ^ 2 ≤ (5 * Real.sqrt γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ_pos.le]; linarith
    have h1 : 1 ≤ 5 * Real.sqrt γ := (sq_le_sq₀ zero_le_one (by positivity)).mp hsq
    exact (div_le_one (by positivity)).mpr h1
  exact ⟨hMix, hgap, by rw [hfar]; decide, hsqrt_lb⟩

/-! ### Weighted path Laplacian and DCT-II eigenbasis for $\gamma \in (0, 1/3]$ ($m \ge 3$) -/

private def pathEdgeWeight (l : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - l else 1

private def edgeDiffVec (n : ℕ) (k : Fin (n - 1)) (i : Fin n) : ℝ :=
  (if i.val = k.val then 1 else 0) - (if i.val = k.val + 1 then 1 else 0)

/-- Weighted path Laplacian $\hat{\mathbf{R}}_l \in \mathbb{R}^{n \times n}$ on
`SimpleGraph.pathGraph n` with edge weight $1 - l$ on $\{0, 1\}$ and $1$ on $\{k, k + 1\}$ for
$k \ge 1$. -/
def pathLaplacian (n : ℕ) (l : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin (n - 1), pathEdgeWeight l k.val • Matrix.vecMulVec (edgeDiffVec n k) (edgeDiffVec n k)

private theorem edgeDiffVec_dotProduct (n : ℕ) (k : Fin (n - 1)) (x : Fin n → ℝ) :
    dotProduct (edgeDiffVec n k) x =
      x ⟨k.val, by omega⟩ - x ⟨k.val + 1, by omega⟩ := by
  have hk0 : k.val < n := by omega
  have hk1 : k.val + 1 < n := by omega
  simp only [dotProduct, edgeDiffVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ i : Fin n, if i.val = k.val then x i else 0) = x ⟨k.val, hk0⟩ := by
    rw [Finset.sum_eq_single ⟨k.val, hk0⟩]
    · simp
    · intro i _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ i : Fin n, if i.val = k.val + 1 then x i else 0) = x ⟨k.val + 1, hk1⟩ := by
    rw [Finset.sum_eq_single ⟨k.val + 1, hk1⟩]
    · simp
    · intro i _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

private theorem pathLaplacian_mulVec (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    (pathLaplacian n l).mulVec x =
      ∑ k : Fin (n - 1),
        (pathEdgeWeight l k.val * (x ⟨k.val, by omega⟩ - x ⟨k.val + 1, by omega⟩)) •
          edgeDiffVec n k := by
  rw [pathLaplacian, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, edgeDiffVec_dotProduct]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

private theorem pathLaplacian_quad (n : ℕ) (l : ℝ) (x : Fin n → ℝ) :
    dotProduct x ((pathLaplacian n l).mulVec x) =
      ∑ k : Fin (n - 1),
        pathEdgeWeight l k.val * (x ⟨k.val, by omega⟩ - x ⟨k.val + 1, by omega⟩) ^ 2 := by
  rw [pathLaplacian_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, dotProduct_comm x (edgeDiffVec n k), edgeDiffVec_dotProduct, smul_eq_mul,
    sq, mul_assoc]

private theorem pathLaplacian_isHermitian (n : ℕ) (l : ℝ) :
    (pathLaplacian n l).IsHermitian := by
  ext i j
  simp only [pathLaplacian, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem pathLaplacian_mulVec_ones (n : ℕ) (l : ℝ) :
    (pathLaplacian n l).mulVec (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
  rw [pathLaplacian_mulVec]
  simp

private theorem pathLaplacian_posSemidef (n : ℕ) {l : ℝ} (hl : l ≤ 1) :
    (pathLaplacian n l).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pathLaplacian_isHermitian n l) fun x ↦ ?_
  rw [star_trivial, pathLaplacian_quad]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
  unfold pathEdgeWeight; split_ifs <;> linarith

private theorem pathLaplacian_diag_le_two (n : ℕ) {l : ℝ} (hl : 0 ≤ l) (i : Fin n) :
    pathLaplacian n l i i ≤ 2 := by
  simp only [pathLaplacian, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hw_le : ∀ k : Fin (n - 1), pathEdgeWeight l k.val ≤ 1 := fun k ↦ by
    unfold pathEdgeWeight; split_ifs <;> linarith
  have hsq_eq : ∀ k : Fin (n - 1),
      edgeDiffVec n k i * edgeDiffVec n k i =
        (if k.val = i.val then 1 else 0) + (if k.val + 1 = i.val then 1 else 0) := fun k ↦ by
    unfold edgeDiffVec
    split_ifs <;> first | omega | norm_num
  have hterm_le : ∀ k : Fin (n - 1),
      pathEdgeWeight l k.val * (edgeDiffVec n k i * edgeDiffVec n k i) ≤
        (if k.val = i.val then 1 else 0) + (if k.val + 1 = i.val then 1 else 0) := fun k ↦ by
    rw [hsq_eq k]
    have hnn : 0 ≤ (if k.val = i.val then (1 : ℝ) else 0) +
        (if k.val + 1 = i.val then 1 else 0) := by split_ifs <;> norm_num
    nlinarith [hw_le k]
  refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans ?_
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin (n - 1), if k.val = i.val then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hi : i.val < n - 1
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro k _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]; norm_num
  have hs2 : (∑ k : Fin (n - 1), if k.val + 1 = i.val then (1 : ℝ) else 0) ≤ 1 := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]; norm_num
    · have hi1 : i.val - 1 < n - 1 := by omega
      rw [Finset.sum_eq_single ⟨i.val - 1, hi1⟩]
      · simp [show i.val - 1 + 1 = i.val by omega]
      · intro k _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  linarith

private theorem pathLaplacian_adj (n : ℕ) (l : ℝ) {i j : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj i j) :
    pathLaplacian n l i j = -pathEdgeWeight l (min i.val j.val) := by
  have hne : i ≠ j := (SimpleGraph.pathGraph n).ne_of_adj hadj
  have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hne
  simp only [pathLaplacian, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  rw [SimpleGraph.pathGraph_adj] at hadj
  rcases hadj with hij | hji
  · have hk : i.val < n - 1 := by omega
    rw [Finset.sum_eq_single ⟨i.val, hk⟩]
    · dsimp only [edgeDiffVec]
      have hmin : min i.val j.val = i.val := Nat.min_eq_left (by omega)
      rw [hmin]
      split_ifs <;> first | omega | ring
    · intro k _ hkne
      have hkval : k.val ≠ i.val := fun h ↦ hkne (Fin.ext h)
      dsimp only [edgeDiffVec]
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hk : j.val < n - 1 := by omega
    rw [Finset.sum_eq_single ⟨j.val, hk⟩]
    · dsimp only [edgeDiffVec]
      have hmin : min i.val j.val = j.val := Nat.min_eq_right (by omega)
      rw [hmin]
      split_ifs <;> first | omega | ring
    · intro k _ hkne
      have hkval : k.val ≠ j.val := fun h ↦ hkne (Fin.ext h)
      dsimp only [edgeDiffVec]
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem pathLaplacian_nonadj (n : ℕ) (l : ℝ) {i j : Fin n} (hne : i ≠ j)
    (hnot : ¬ (SimpleGraph.pathGraph n).Adj i j) :
    pathLaplacian n l i j = 0 := by
  have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hne
  simp only [pathLaplacian, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  rw [SimpleGraph.pathGraph_adj] at hnot
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  dsimp only [edgeDiffVec]
  split_ifs <;> first | omega | ring

private noncomputable def dctGhost (n k : ℕ) (z : ℤ) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi * (2 * (z : ℝ) + 1) / (2 * (n : ℝ)))

private theorem dctGhost_stencil {n : ℕ} (hn : 0 < n) (k : ℕ) (z : ℤ) :
    2 * dctGhost n k z - dctGhost n k (z - 1) - dctGhost n k (z + 1) =
      2 * (1 - Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) * dctGhost n k z := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set α := (k : ℝ) * Real.pi * (2 * (z : ℝ) + 1) / (2 * (n : ℝ))
  set β := (k : ℝ) * Real.pi / (n : ℝ)
  have hm : (k : ℝ) * Real.pi * (2 * ((z - 1 : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) = α - β := by
    dsimp [α, β]; push_cast; field_simp [hn0]; ring
  have hp : (k : ℝ) * Real.pi * (2 * ((z + 1 : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) = α + β := by
    dsimp [α, β]; push_cast; field_simp [hn0]; ring
  simp only [dctGhost, hm, hp]
  change 2 * Real.cos α - Real.cos (α - β) - Real.cos (α + β) = 2 * (1 - Real.cos β) * Real.cos α
  rw [Real.cos_sub, Real.cos_add]
  ring

private theorem dctGhost_left (n k : ℕ) : dctGhost n k (-1) = dctGhost n k 0 := by
  simp only [dctGhost]
  rw [← Real.cos_neg]
  congr 1
  push_cast
  ring

private theorem dctGhost_right {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dctGhost n k n = dctGhost n k (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [dctGhost]
  set δ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have h1 : (k : ℝ) * Real.pi * (2 * ((n : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) =
      (k : ℝ) * Real.pi + δ := by
    dsimp [δ]; push_cast; field_simp [hn0]
  have h2 : (k : ℝ) * Real.pi * (2 * ((n - 1 : ℤ) : ℝ) + 1) / (2 * (n : ℝ)) =
      (k : ℝ) * Real.pi - δ := by
    dsimp [δ]; push_cast; field_simp [hn0]; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi k]
  ring

private theorem pathLaplacian_zero_mulVec_dct {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (pathLaplacian n 0).mulVec (fun j : Fin n ↦ dctGhost n k.val j.val) =
      (2 * (1 - Real.cos ((k.val : ℝ) * Real.pi / (n : ℝ)))) •
        (fun j : Fin n ↦ dctGhost n k.val j.val) := by
  have hn_pos : 0 < n := by omega
  ext j
  rw [pathLaplacian_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hw0 : ∀ r : Fin (n - 1), pathEdgeWeight 0 r.val = 1 := fun r ↦ by
    unfold pathEdgeWeight; split_ifs <;> ring
  simp_rw [hw0, one_mul]
  have hsplit : ∀ r : Fin (n - 1),
      (dctGhost n k.val (r.val : ℤ) - dctGhost n k.val ((r.val + 1 : ℕ) : ℤ)) *
        edgeDiffVec n r j =
      (if r.val = j.val then dctGhost n k.val (j.val : ℤ) - dctGhost n k.val ((j.val : ℤ) + 1)
       else 0) -
      (if r.val + 1 = j.val then dctGhost n k.val ((j.val : ℤ) - 1) - dctGhost n k.val (j.val : ℤ)
       else 0) := fun r ↦ by
    by_cases h1 : r.val = j.val
    · have hed : edgeDiffVec n r j = 1 := by
        unfold edgeDiffVec; split_ifs <;> first | omega | norm_num
      have hne : ¬ (r.val + 1 = j.val) := by omega
      have hc1 : (r.val : ℤ) = (j.val : ℤ) := by omega
      have hc2 : ((r.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 := by omega
      rw [hed, hc1, hc2, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; ring
    · by_cases h2 : r.val + 1 = j.val
      · have hed : edgeDiffVec n r j = -1 := by
          unfold edgeDiffVec; split_ifs <;> first | omega | norm_num
        have hc1 : (r.val : ℤ) = (j.val : ℤ) - 1 := by omega
        have hc2 : ((r.val + 1 : ℕ) : ℤ) = (j.val : ℤ) := by omega
        rw [hed, hc1, hc2, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]; ring
      · have hed : edgeDiffVec n r j = 0 := by
          unfold edgeDiffVec; split_ifs <;> first | omega | norm_num
        rw [hed, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hs1 : (∑ r : Fin (n - 1),
      if r.val = j.val then dctGhost n k.val (j.val : ℤ) - dctGhost n k.val ((j.val : ℤ) + 1)
      else 0) = dctGhost n k.val (j.val : ℤ) - dctGhost n k.val ((j.val : ℤ) + 1) := by
    by_cases hj : j.val < n - 1
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro r _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      have hcast : ((j.val : ℤ) + 1) = (n : ℤ) := by omega
      have hcast0 : (j.val : ℤ) = (n : ℤ) - 1 := by omega
      rw [hcast, hcast0, dctGhost_right hn_pos k.val]; ring
  have hs2 : (∑ r : Fin (n - 1),
      if r.val + 1 = j.val then dctGhost n k.val ((j.val : ℤ) - 1) - dctGhost n k.val (j.val : ℤ)
      else 0) = dctGhost n k.val ((j.val : ℤ) - 1) - dctGhost n k.val (j.val : ℤ) := by
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      simp [hj0, dctGhost_left]
    · have hj1 : j.val - 1 < n - 1 := by omega
      rw [Finset.sum_eq_single ⟨j.val - 1, hj1⟩]
      · simp [show j.val - 1 + 1 = j.val by omega]
      · intro r _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2]
  have hst := dctGhost_stencil hn_pos k.val (j.val : ℤ)
  linarith

private theorem pathLaplacian_zero_eigenvalues {n : ℕ} (hn : 3 ≤ n) :
    (pathLaplacian_isHermitian n 0).eigenvalues₀ ⟨0, by simp; omega⟩ =
        2 * (1 + Real.cos (Real.pi / n)) ∧
      (pathLaplacian_isHermitian n 0).eigenvalues₀ ⟨n - 2, by simp; omega⟩ =
        2 * (1 - Real.cos (Real.pi / n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun j : Fin n ↦ dctGhost n k.val j.val)
  let ev : Fin n → ℝ := fun k ↦ 2 * (1 - Real.cos ((k.val : ℝ) * Real.pi / (n : ℝ)))
  have hw_pos : ∀ k : Fin n, 0 < ‖w k‖ := fun k ↦ by
    rw [norm_pos_iff]
    intro h0
    have hc := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
    change dctGhost n k.val 0 = 0 at hc
    rw [dctGhost, Int.cast_zero, mul_zero, zero_add, mul_one] at hc
    have hlt : (k.val : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hk_lt : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos ((k.val : ℝ) * Real.pi / (2 * (n : ℝ))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (show (0 : ℝ) ≤ (k.val : ℝ) * Real.pi /
        (2 * (n : ℝ)) by positivity)], hlt⟩
    linarith
  have hev_strict : StrictMono ev := by
    intro a b hab
    dsimp [ev]
    have ha : (a.val : ℝ) * Real.pi / n < (b.val : ℝ) * Real.pi / n := by
      rw [div_lt_div_iff_of_pos_right hn_pos]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) Real.pi_pos
    have hb_le : (b.val : ℝ) * Real.pi / n ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      have : (b.val : ℝ) ≤ n := by exact_mod_cast b.isLt.le
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨by positivity, ha.le.trans hb_le⟩ ⟨by positivity, hb_le⟩ ha
    linarith
  let T := Matrix.toEuclideanLin (pathLaplacian n 0)
  have hSymm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (pathLaplacian_isHermitian n 0)
  have hTw : ∀ k : Fin n, T (w k) = ev k • w k := fun k ↦ by
    ext j
    change ((pathLaplacian n 0).mulVec (w k).ofLp) j = ev k * w k j
    exact congr_fun (pathLaplacian_zero_mulVec_dct hn k) j
  have horth_w : ∀ a b : Fin n, a ≠ b → ⟪w a, w b⟫ = 0 := fun a b hab ↦ by
    have h1 : ⟪T (w a), w b⟫ = ⟪w a, T (w b)⟫ := hSymm (w a) (w b)
    rw [hTw a, hTw b, real_inner_smul_left, real_inner_smul_right] at h1
    have hne : ev a ≠ ev b := hev_strict.injective.ne hab
    have hsub : (ev a - ev b) * ⟪w a, w b⟫ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (‖w (Fin.rev i)‖)⁻¹ • w (Fin.rev i)
  let μ : Fin n → ℝ := fun i ↦ ev (Fin.rev i)
  have hu_on : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [u]
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      have hne : ‖w (Fin.rev i)‖ ≠ 0 := (hw_pos _).ne'
      field_simp [hne]
    · simp only [hij, ↓reduceIte, horth_w _ _ (Fin.rev_injective.ne hij), mul_zero]
  let bas := basisOfLinearIndependentOfCardEqFinrank
    hu_on.linearIndependent (by simp)
  have hbas : (bas : Fin n → EuclideanSpace ℝ (Fin n)) = u :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let onb : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    bas.toOrthonormalBasis (hbas.symm ▸ hu_on)
  have honb : (onb : Fin n → EuclideanSpace ℝ (Fin n)) = u := by
    rw [Module.Basis.coe_toOrthonormalBasis, hbas]
  have hμ_anti : Antitone μ := fun i j hij ↦ hev_strict.monotone (Fin.rev_anti hij)
  have hTu : ∀ i : Fin n, T (onb i) = μ i • onb i := fun i ↦ by
    rw [honb]
    dsimp [u, μ]
    rw [map_smul, hTw, smul_comm]
  have heig := hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin onb hμ_anti hTu
  have hcast : ∀ k : Fin (Fintype.card (Fin n)),
      (pathLaplacian_isHermitian n 0).eigenvalues₀ k = μ (Fin.cast (Fintype.card_fin n) k) := by
    intro k
    change hSymm.eigenvalues finrank_euclideanSpace k = _
    rw [hSymm.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin
      (Fintype.card_fin n), heig]
  rw [hcast ⟨0, by simp; omega⟩, hcast ⟨n - 2, by simp; omega⟩]
  constructor
  · dsimp [μ, ev]
    have hrev0 : (Fin.rev (⟨0, by omega⟩ : Fin n)).val = n - 1 := by simp [Fin.val_rev]
    change 2 * (1 - Real.cos (((Fin.rev (⟨0, by omega⟩ : Fin n)).val : ℝ) * Real.pi / n)) = _
    rw [hrev0, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have harg : ((n : ℝ) - 1) * Real.pi / n = Real.pi - Real.pi / n := by
      field_simp [hn_pos.ne']
    rw [harg, Real.cos_pi_sub]
    ring
  · dsimp [μ, ev]
    have hrev2 : (Fin.rev (⟨n - 2, by omega⟩ : Fin n)).val = 1 := by simp [Fin.val_rev]; omega
    change 2 * (1 - Real.cos (((Fin.rev (⟨n - 2, by omega⟩ : Fin n)).val : ℝ) * Real.pi / n)) = _
    rw [hrev2, Nat.cast_one, one_mul]

private theorem pathLaplacian_one_eigenvalue_second_last {n : ℕ} (hn : 3 ≤ n) :
    (pathLaplacian_isHermitian n 1).eigenvalues₀ ⟨n - 2, by simp; omega⟩ = 0 := by
  classical
  have hPSD := pathLaplacian_posSemidef n (le_rfl : (1 : ℝ) ≤ 1)
  let S : Finset (Fin (n - 1)) := Finset.univ.erase ⟨0, by omega⟩
  have hrange : LinearMap.range (Matrix.mulVecLin (pathLaplacian n 1)) ≤
      Submodule.span ℝ ((S.image (edgeDiffVec n) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rintro _ ⟨x, rfl⟩
    change (pathLaplacian n 1).mulVec x ∈ _
    rw [pathLaplacian_mulVec]
    have hw0 : pathEdgeWeight 1 0 = 0 := by simp [pathEdgeWeight]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))]
    change (pathEdgeWeight 1 0 * _) • _ + _ ∈ _
    rw [hw0, zero_mul, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hk)))
  have hrank : (pathLaplacian n 1).rank ≤ n - 2 := by
    unfold Matrix.rank
    let img := S.image (edgeDiffVec n)
    calc
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (pathLaplacian n 1)))
          ≤ Module.finrank ℝ (Submodule.span ℝ (img : Set (Fin n → ℝ))) :=
            Submodule.finrank_mono hrange
      _ ≤ (img : Set (Fin n → ℝ)).toFinset.card := finrank_span_le_card _
      _ = img.card := by simp
      _ ≤ S.card := Finset.card_image_le
      _ = n - 2 := by simp [S, Finset.card_erase_of_mem]; omega
  exact hPSD.eigenvalues₀_eq_zero_of_rank_le hrank ⟨n - 2, by simp; omega⟩ (by simp)

private theorem pathLaplacian_top_eigenvalue_ge {n : ℕ} (hn : 3 ≤ n) {l : ℝ} (hl : l ≤ 1) :
    (5 - l) / 2 ≤ (pathLaplacian_isHermitian n l).eigenvalues₀ ⟨0, by simp; omega⟩ := by
  let z : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦
      if i.val = 1 then 1 / Real.sqrt 2 else if i.val = 2 then -(1 / Real.sqrt 2) else 0
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let pair : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩}
    rw [← Finset.sum_subset (Finset.subset_univ pair)]
    · have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; simp at this
      rw [Finset.sum_pair h12]
      simp only [z, Real.norm_eq_abs, sq_abs]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change (if (1 : ℕ) = 1 then 1 / Real.sqrt 2
          else if (1 : ℕ) = 2 then -(1 / Real.sqrt 2) else 0) ^ 2 +
        (if (2 : ℕ) = 1 then 1 / Real.sqrt 2
          else if (2 : ℕ) = 2 then -(1 / Real.sqrt 2) else 0) ^ 2 = 1
      simp only [↓reduceIte, OfNat.ofNat_ne_one]
      field_simp; linarith
    · intro i _ hi
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.val ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
      have h2 : i.val ≠ 2 := fun h ↦ hi.2 (Fin.ext h)
      simp [z, h1, h2]
  have hz_norm : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz_norm_sq)
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz_norm
  let T := Matrix.toEuclideanLin (pathLaplacian n l)
  have hSymm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (pathLaplacian_isHermitian n l)
  let V := Submodule.span ℝ ({z} : Set (EuclideanSpace ℝ (Fin n)))
  have hVdim : Module.finrank ℝ V = 1 := finrank_span_singleton hz_ne
  obtain ⟨x, hxV, hx_norm, hx_le⟩ :=
    hSymm.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace ⟨0, by simp; omega⟩
      V hVdim
  rw [Submodule.mem_span_singleton] at hxV
  rcases hxV with ⟨c, rfl⟩
  have hc_abs : |c| = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hz_norm, mul_one] at hx_norm
    exact hx_norm
  have hc_sq : c ^ 2 = 1 := by rw [← sq_abs, hc_abs, one_pow]
  have hTz : ⟪T (c • z), c • z⟫ = dotProduct z.ofLp ((pathLaplacian n l).mulVec z.ofLp) := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, hc_sq, one_mul]
    simp only [T, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct]
  have hquad_ge : (5 - l) / 2 ≤ dotProduct z.ofLp ((pathLaplacian n l).mulVec z.ofLp) := by
    rw [pathLaplacian_quad]
    let p01 : Finset (Fin (n - 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub_le : ∑ k ∈ p01, pathEdgeWeight l k.val *
        (z.ofLp ⟨k.val, by omega⟩ - z.ofLp ⟨k.val + 1, by omega⟩) ^ 2 ≤
        ∑ k : Fin (n - 1), pathEdgeWeight l k.val *
          (z.ofLp ⟨k.val, by omega⟩ - z.ofLp ⟨k.val + 1, by omega⟩) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
        mul_nonneg ?_ (sq_nonneg _)
      unfold pathEdgeWeight; split_ifs <;> linarith
    have h01 : (⟨0, by omega⟩ : Fin (n - 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; simp at this
    rw [Finset.sum_pair h01] at hsub_le
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have heval : pathEdgeWeight l 0 * (z.ofLp ⟨0, by omega⟩ - z.ofLp ⟨1, by omega⟩) ^ 2 +
        pathEdgeWeight l 1 * (z.ofLp ⟨1, by omega⟩ - z.ofLp ⟨2, by omega⟩) ^ 2 = (5 - l) / 2 := by
      change (1 - l) * ((0 : ℝ) - 1 / Real.sqrt 2) ^ 2 +
        1 * (1 / Real.sqrt 2 - -(1 / Real.sqrt 2)) ^ 2 = (5 - l) / 2
      field_simp; nlinarith
    linarith
  rw [RCLike.re_to_real, hTz] at hx_le
  exact hquad_ge.trans hx_le

private theorem pathLaplacian_mixingMatrix_of_ratio {n : ℕ} (hn : 3 ≤ n) {γ l : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hratio :
      (pathLaplacian_isHermitian n l).eigenvalues₀ ⟨n - 2, by simp; omega⟩ /
        (pathLaplacian_isHermitian n l).eigenvalues₀ ⟨0, by simp; omega⟩ = γ) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsMixingMatrix (SimpleGraph.pathGraph n) γ W),
      spectralGap W hW.isHermitian = γ := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let kn2 : Fin (Fintype.card (Fin n)) := ⟨n - 2, by simp; omega⟩
  set c := (pathLaplacian_isHermitian n l).eigenvalues₀ k0
  have hc_gt2 : 2 < c := by
    have := pathLaplacian_top_eigenvalue_ge hn hl1.le
    linarith
  have hc_pos : 0 < c := by linarith
  let W : Matrix (Fin n) (Fin n) ℝ := 1 - c⁻¹ • pathLaplacian n l
  have hHermW : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, pathLaplacian_isHermitian n l]
  have hOnesW : W.mulVec (fun _ : Fin n ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      pathLaplacian_mulVec_ones, smul_zero, sub_zero]
  have hOneSubW : (1 - W).PosSemidef := by
    have heq : 1 - W = c⁻¹ • pathLaplacian n l := by simp [W]
    rw [heq]
    have hHermSub : (c⁻¹ • pathLaplacian n l).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        pathLaplacian_isHermitian n l]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermSub fun x ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    refine mul_nonneg (inv_nonneg.mpr hc_pos.le) ?_
    rw [pathLaplacian_quad]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
    unfold pathEdgeWeight; split_ifs <;> linarith
  let SR := Matrix.toEuclideanLin (pathLaplacian n l)
  have hSymmR : SR.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (pathLaplacian_isHermitian n l)
  let bR := hSymmR.eigenvectorBasis finrank_euclideanSpace
  let bW : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    bR.reindex Fin.revPerm
  let ν : Fin (Fintype.card (Fin n)) → ℝ := (pathLaplacian_isHermitian n l).eigenvalues₀
  let μW : Fin (Fintype.card (Fin n)) → ℝ := fun i ↦ 1 - c⁻¹ * ν (Fin.rev i)
  have hμW_anti : Antitone μW := by
    intro i j hij
    dsimp [μW]
    have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_anti hij
    have hν : ν (Fin.rev i) ≤ ν (Fin.rev j) :=
      (pathLaplacian_isHermitian n l).eigenvalues₀_antitone hrev
    nlinarith [inv_nonneg.mpr hc_pos.le]
  let SW := Matrix.toEuclideanLin W
  have hSymmW : SW.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHermW
  have hSW_eig : ∀ i : Fin (Fintype.card (Fin n)), SW (bW i) = μW i • bW i := by
    intro i
    have hbW_eq : bW i = bR (Fin.rev i) := by simp [bW]
    rw [hbW_eq]
    have hSR_eq : SR (bR (Fin.rev i)) = ν (Fin.rev i) • bR (Fin.rev i) :=
      hSymmR.apply_eigenvectorBasis finrank_euclideanSpace (Fin.rev i)
    ext r
    have hlin : SW (bR (Fin.rev i)) = bR (Fin.rev i) - c⁻¹ • SR (bR (Fin.rev i)) := by
      simp [SW, W, SR, map_sub, map_smul]
    rw [hlin, hSR_eq, smul_smul]
    simp [μW, sub_smul, one_smul]
  have heigW := hSymmW.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace bW hμW_anti hSW_eig
  have hμW_nonneg : ∀ i : Fin (Fintype.card (Fin n)), 0 ≤ μW i := fun i ↦ by
    dsimp [μW]
    have hle_c : ν (Fin.rev i) ≤ c :=
      (pathLaplacian_isHermitian n l).eigenvalues₀_antitone (show k0 ≤ Fin.rev i from Nat.zero_le _)
    have hmul : c⁻¹ * ν (Fin.rev i) ≤ c⁻¹ * c :=
      mul_le_mul_of_nonneg_left hle_c (inv_nonneg.mpr hc_pos.le)
    rw [inv_mul_cancel₀ hc_pos.ne'] at hmul
    linarith
  have hPSDW : W.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermW fun x ↦ ?_
    let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hinner : dotProduct (star x) (W.mulVec x) = RCLike.re (inner ℝ (SW xE) xE) := by
      simp only [star_trivial, SW, xE, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real, dotProduct]
    rw [hinner, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis SW bW hSW_eig xE]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμW_nonneg i) (sq_nonneg _)
  have hEntryZero : ∀ i j : Fin n, ¬ ((SimpleGraph.pathGraph n).Adj i j ∨ i = j) → W i j = 0 := by
    intro i j hnot
    push Not at hnot
    simp only [W, Matrix.sub_apply, Matrix.one_apply_ne hnot.2, Matrix.smul_apply, smul_eq_mul,
      pathLaplacian_nonadj n l hnot.2 hnot.1, mul_zero, sub_zero]
  have hEntryPos : ∀ i j : Fin n, 0 < W i j ↔ ((SimpleGraph.pathGraph n).Adj i j ∨ i = j) := by
    intro i j
    constructor
    · intro hpos
      by_contra hnot
      rw [hEntryZero i j hnot] at hpos
      exact lt_irrefl 0 hpos
    · rintro (hadj | rfl)
      · have hne : i ≠ j := (SimpleGraph.pathGraph n).ne_of_adj hadj
        simp only [W, Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, smul_eq_mul,
          pathLaplacian_adj n l hadj, zero_sub, mul_neg, neg_neg]
        refine mul_pos (inv_pos.mpr hc_pos) ?_
        unfold pathEdgeWeight; split_ifs <;> linarith
      · simp only [W, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
        have hdiag := pathLaplacian_diag_le_two n hl0 i
        have hlt1 : c⁻¹ * pathLaplacian n l i i < 1 := by
          rw [inv_mul_lt_iff₀ hc_pos, mul_one]; linarith
        linarith
  have hgapW : spectralGap W hHermW = γ := by
    rw [spectralGap_def, secondEigenvalue_of_one_lt (by omega)]
    have hev1 : hHermW.eigenvalues₀ ⟨1, by simp; omega⟩ = μW ⟨1, by simp; omega⟩ := by
      change hSymmW.eigenvalues finrank_euclideanSpace ⟨1, by simp; omega⟩ = _
      rw [heigW]
    rw [hev1]
    dsimp [μW]
    have hrev1 : Fin.rev (⟨1, by simp; omega⟩ : Fin (Fintype.card (Fin n))) = kn2 := by
      ext; simp [Fin.val_rev, kn2]
    rw [hrev1]
    have hrat : ν kn2 / c = γ := hratio
    rw [div_eq_inv_mul] at hrat
    linarith
  exact ⟨W, { isHermitian := hHermW
              mulVec_ones := hOnesW
              posSemidef := hPSDW
              one_sub_posSemidef := hOneSubW
              entry_pos_iff := hEntryPos
              entry_eq_zero_of_not := hEntryZero
              gamma_mem := hγ
              gap_ge := hgapW.symm.le }, hgapW⟩

private theorem continuous_pathLaplacian_eigenvalues₀ {n : ℕ} (hn : 3 ≤ n)
    (idx : Fin (Fintype.card (Fin n))) :
    Continuous (fun l : ℝ ↦ (pathLaplacian_isHermitian n l).eigenvalues₀ idx) := by
  refine (LipschitzWith.of_dist_le_mul (K := (n : NNReal)) fun l₁ l₂ ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  have hentry : ∀ i j : Fin n, ‖pathLaplacian n l₁ i j - pathLaplacian n l₂ i j‖ ≤ |l₁ - l₂| := by
    intro i j
    have hdiff : pathLaplacian n l₁ i j - pathLaplacian n l₂ i j =
        (l₂ - l₁) * (edgeDiffVec n ⟨0, by omega⟩ i * edgeDiffVec n ⟨0, by omega⟩ j) := by
      simp only [pathLaplacian, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
      · simp only [pathEdgeWeight, ↓reduceIte]; ring
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
        simp only [pathEdgeWeight, hk0, ↓reduceIte]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    have hed_le : |edgeDiffVec n ⟨0, by omega⟩ i * edgeDiffVec n ⟨0, by omega⟩ j| ≤ 1 := by
      unfold edgeDiffVec; split_ifs <;> norm_num
    nlinarith [abs_nonneg (l₁ - l₂)]
  have hweyl :=
    (pathLaplacian_isHermitian n l₁).abs_eigenvalues₀_sub_le_of_entry_le
      (pathLaplacian_isHermitian n l₂) hentry idx
  simpa using hweyl

private theorem exists_pathGraph_mixingMatrix_aux {n : ℕ} (hn : 3 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) (1 / 3)) (hγ_le_iota : γ ≤ iotaGap n) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsMixingMatrix (SimpleGraph.pathGraph n) γ W),
      spectralGap W hW.isHermitian = γ := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let kn2 : Fin (Fintype.card (Fin n)) := ⟨n - 2, by simp; omega⟩
  let ratio : ℝ → ℝ := fun l ↦
    (pathLaplacian_isHermitian n l).eigenvalues₀ kn2 /
      (pathLaplacian_isHermitian n l).eigenvalues₀ k0
  have hcont_ratio : ContinuousOn ratio (Icc 0 1) := by
    refine (continuous_pathLaplacian_eigenvalues₀ hn kn2).continuousOn.div
      (continuous_pathLaplacian_eigenvalues₀ hn k0).continuousOn fun l hl ↦ ?_
    have hlb := pathLaplacian_top_eigenvalue_ge hn hl.2
    linarith [hl.2]
  obtain ⟨hev0_0, hev0_n2⟩ := pathLaplacian_zero_eigenvalues hn
  have hratio0 : ratio 0 = iotaGap n := by
    dsimp [ratio, k0, kn2]
    rw [hev0_0, hev0_n2, iotaGap_def, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hratio1 : ratio 1 = 0 := by
    dsimp [ratio, kn2]
    rw [pathLaplacian_one_eigenvalue_second_last hn, zero_div]
  have hmem_ivt : γ ∈ Icc (ratio 1) (ratio 0) := by
    rw [hratio1, hratio0]
    exact ⟨hγ.1.le, hγ_le_iota⟩
  obtain ⟨l, ⟨hl0, hl1⟩, hl_eq⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont_ratio hmem_ivt
  have hl_lt1 : l < 1 := lt_of_le_of_ne hl1 fun h1 ↦ by
    subst h1; rw [hratio1] at hl_eq; linarith [hγ.1]
  exact pathLaplacian_mixingMatrix_of_ratio hn ⟨hγ.1, hγ.2.trans (by norm_num)⟩ hl0 hl_lt1 hl_eq

/-- Weighted-path mixing-matrix witness achieving spectral gap $\gamma \in (0, 1/3]$ on
`SimpleGraph.pathGraph (scamanM γ)`. -/
theorem exists_pathGraph_mixingMatrix {γ : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) (1 / 3)) :
    let n := scamanM γ
    3 ≤ n ∧
      1 ≤ pathSepDist n ∧
      1 ≤ (pathSourceSet n).card ∧
      (n : ℝ) / 32 ≤ ((pathSourceSet n).card : ℝ) ∧
      (pathSourceSet n).card ≤
        (farSet (SimpleGraph.pathGraph n) (pathSourceSet n) (pathSepDist n)).card ∧
      1 / (5 * Real.sqrt γ) ≤ (pathSepDist n : ℝ) ∧
      ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsMixingMatrix (SimpleGraph.pathGraph n) γ W),
        spectralGap W hW.isHermitian = γ := by
  intro n
  obtain ⟨hn, _, hγ_le_iota, _, hσ_lb⟩ := scamanM_props hγ
  obtain ⟨hσ1, hC1, hC_real, hC_le_far⟩ := pathSourceSet_farSet_props hn
  exact ⟨hn, hσ1, hC1, hC_real, hC_le_far, hσ_lb,
    exists_pathGraph_mixingMatrix_aux hn hγ hγ_le_iota⟩

end Papers.arxiv_2402_02569
