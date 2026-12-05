module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.CrossingPatterns
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Tightness Constructions for Propositions 2 and 3 (`arXiv:2409.11614`)

This module formalizes the tight lower-bound family (Figure 1, `main.tex:516-537`) showing that:

* **Proposition 2 (`\label{pp:crossings}`, tightness)**: for every $n \ge 2$, there exists a set of
  $n$ bichromatic points in general position in the plane whose (unique) MinBST has exactly
  $\lfloor n^2/4 \rfloor - n + 1 = (\lfloor n/2 \rfloor - 1)(\lceil n/2 \rceil - 1)$ crossings.
* **Proposition 3 (`\label{pp:localcrossings}`, tightness)**: for every $n \ge 3$, there exists a
  set of $n$ bichromatic points in general position in the plane whose (unique) MinBST has an edge
  crossing exactly $n - 3$ other edges.

Both families are unified as a two-parameter configuration `clusterPos k₁ k₂` on the parabola
$t \mapsto (t, t^2)$ (`EuclideanSpace.momentCurve 2`), with two central anchor points at
$t = \pm 1/10$ and two tight clusters of sizes $k_1$ and $k_2$ near $t = -1/5$ and $t = +1/5$.
Every double-star tree edge has length $< 0.4$, while every cross-cluster bichromatic pair has
length $> 0.4$, making the double-star the unique MinBST with exactly $k_1 k_2$ crossings.

## Main definitions

* `Papers.arxiv_2409_11614.clusterParam`: parabola parameters for the $(k_1, k_2)$ cluster family.
* `Papers.arxiv_2409_11614.clusterPos`: general-position point set on the moment curve.
* `Papers.arxiv_2409_11614.clusterColor`: bichromatic coloring of the cluster configuration.
* `Papers.arxiv_2409_11614.clusterTree`: the double-star spanning tree on the cluster family.

## Main results

* `Papers.arxiv_2409_11614.isMinBST_clusterTree`: `clusterTree k₁ k₂` is a (unique) MinBST.
* `Papers.arxiv_2409_11614.crossingCount_clusterTree`: `clusterTree k₁ k₂` has `k₁ * k₂`
  crossings.
* `Papers.arxiv_2409_11614.edgeCrossingCount_clusterTree`: each blue-cluster edge crosses `k₂`
  other edges.
* `Papers.arxiv_2409_11614.exists_isMinBST_crossingCount_eq`: tightness of Proposition 2 for all
  $n \ge 2$.
* `Papers.arxiv_2409_11614.exists_isMinBST_edgeCrossingCount_eq`: tightness of Proposition 3 for
  all $n \ge 3$.
-/

public section

namespace Papers.arxiv_2409_11614

/-! ### Parabola Crossing and Distance Lemmas -/

section ParabolaGeometry

private lemma momentCurve_dist_sq (t₁ t₂ : ℝ) :
    dist (EuclideanSpace.momentCurve 2 t₁) (EuclideanSpace.momentCurve 2 t₂) ^ 2 =
      (t₁ - t₂) ^ 2 + (t₁ ^ 2 - t₂ ^ 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [EuclideanSpace.momentCurve_apply, Fin.val_zero, Fin.val_one, Nat.zero_add,
    pow_one, Real.dist_eq, sq_abs]

private lemma momentCurve_edgesCross_of_interleave {V : Type*} {t : V → ℝ}
    {a b c d : V} (hab : t a < t c) (hcb : t c < t b) (hbd : t b < t d) :
    EdgesCross (fun v ↦ EuclideanSpace.momentCurve 2 (t v)) s(a, b) s(c, d) := by
  have hne : s(a, b) ≠ s(c, d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  rw [edgesCross_iff]
  refine ⟨hne, ?_⟩
  simp only [edgeOpenSegment_mk]
  set t₁ := t a
  set t₂ := t b
  set t₃ := t c
  set t₄ := t d
  set D : ℝ := (t₃ + t₄) - (t₁ + t₂)
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have h21_pos : 0 < t₂ - t₁ := by linarith
  have h43_pos : 0 < t₄ - t₃ := by linarith
  have hne1 : t₂ - t₁ ≠ 0 := h21_pos.ne'
  have hne2 : t₄ - t₃ ≠ 0 := h43_pos.ne'
  have hneD : t₃ + t₄ - (t₁ + t₂) ≠ 0 := hD_pos.ne'
  let α : ℝ := (t₃ - t₁) * (t₄ - t₁) / ((t₂ - t₁) * D)
  let β : ℝ := (t₃ - t₁) * (t₂ - t₃) / ((t₄ - t₃) * D)
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h1 : 0 < t₃ - t₁ := by linarith
    have h2 : 0 < t₄ - t₁ := by linarith
    positivity
  have h1α_eq : 1 - α = (t₂ - t₃) * (t₄ - t₂) / ((t₂ - t₁) * D) := by
    dsimp only [α, D]
    field_simp [hne1, hneD]
    ring
  have hα_lt : α < 1 := by
    have h1 : 0 < t₂ - t₃ := by linarith
    have h2 : 0 < t₄ - t₂ := by linarith
    have hpos : 0 < 1 - α := by rw [h1α_eq]; positivity
    linarith
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have h1 : 0 < t₃ - t₁ := by linarith
    have h2 : 0 < t₂ - t₃ := by linarith
    positivity
  have h1β_eq : 1 - β = (t₄ - t₁) * (t₄ - t₂) / ((t₄ - t₃) * D) := by
    dsimp only [β, D]
    field_simp [hne2, hneD]
    ring
  have hβ_lt : β < 1 := by
    have h1 : 0 < t₄ - t₁ := by linarith
    have h2 : 0 < t₄ - t₂ := by linarith
    have hpos : 0 < 1 - β := by rw [h1β_eq]; positivity
    linarith
  let p : EuclideanSpace ℝ (Fin 2) :=
    (1 - α) • EuclideanSpace.momentCurve 2 t₁ + α • EuclideanSpace.momentCurve 2 t₂
  have hp_eq : p = (1 - β) • EuclideanSpace.momentCurve 2 t₃ +
      β • EuclideanSpace.momentCurve 2 t₄ := by
    ext j
    fin_cases j
    · simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.momentCurve_apply, Fin.zero_eta, Fin.val_zero, Nat.zero_add, pow_one]
      rw [h1α_eq, h1β_eq]
      dsimp only [α, β, D]
      field_simp [hne1, hne2, hneD]
      ring
    · simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.momentCurve_apply, Fin.mk_one, Fin.val_one]
      rw [h1α_eq, h1β_eq]
      dsimp only [α, β, D]
      field_simp [hne1, hne2, hneD]
      ring
  refine ⟨p, ?_, ?_⟩
  · rw [openSegment_eq_image]
    exact ⟨α, ⟨hα_pos, hα_lt⟩, rfl⟩
  · rw [openSegment_eq_image]
    exact ⟨β, ⟨hβ_pos, hβ_lt⟩, hp_eq.symm⟩

end ParabolaGeometry

/-! ### Two-Cluster Double-Star Tightness Family -/

section ClusterFamily

/-- Parabola parameters for the two-cluster tightness family on `Fin (2 + k₁ + k₂)`:
* vertex `0` (blue anchor $b_0$): $t = -1/10$,
* vertex `1` (red anchor $r_0$): $t = +1/10$,
* vertices `2 .. 1 + k₁` (blue cluster): $t \in (-21/100, -1/5)$,
* vertices `2 + k₁ .. 1 + k₁ + k₂` (red cluster): $t \in (1/5, 21/100)$. -/
noncomputable def clusterParam (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) : ℝ :=
  if v.val = 0 then -(1 : ℝ) / 10
  else if v.val = 1 then (1 : ℝ) / 10
  else if v.val < 2 + k₁ then
    -(2 : ℝ) / 10 - ((v.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ))
  else
    (2 : ℝ) / 10 + ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ))

/-- Planar positions of the $(k_1, k_2)$ cluster family along the moment curve $t \mapsto (t, t^2)$.
-/
noncomputable def clusterPos (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.momentCurve 2 (clusterParam k₁ k₂ v)

/-- Bichromatic coloring of the $(k_1, k_2)$ cluster family: vertex `1` and vertices `≥ 2 + k₁`
are red (`true`); vertex `0` and vertices in `[2, 2 + k₁)` are blue (`false`). -/
def clusterColor (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) : Bool :=
  decide (v.val = 1 ∨ 2 + k₁ ≤ v.val)

/-- The double-star spanning tree of the $(k_1, k_2)$ cluster family: spine `(0, 1)`, red anchor `1`
connected to all `k₁` blue-cluster leaves, and blue anchor `0` connected to all `k₂` red-cluster
leaves. -/
def clusterTree (k₁ k₂ : ℕ) : SimpleGraph (Fin (2 + k₁ + k₂)) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ 2 + k₁ ≤ v.val)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ 2 + k₁ ≤ u.val)) ∨
    (u.val = 1 ∧ 2 ≤ v.val ∧ v.val < 2 + k₁) ∨
    (v.val = 1 ∧ 2 ≤ u.val ∧ u.val < 2 + k₁)
  symm := ⟨by intro u v h; tauto⟩
  loopless := ⟨by intro v h; omega⟩

/-- Adjacency characterization for `clusterTree`. -/
theorem clusterTree_adj_iff (k₁ k₂ : ℕ) (u v : Fin (2 + k₁ + k₂)) :
    (clusterTree k₁ k₂).Adj u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ 2 + k₁ ≤ v.val)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ 2 + k₁ ≤ u.val)) ∨
      (u.val = 1 ∧ 2 ≤ v.val ∧ v.val < 2 + k₁) ∨
      (v.val = 1 ∧ 2 ≤ u.val ∧ u.val < 2 + k₁) :=
  Iff.rfl

private lemma clusterParam_zero (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) (hv : v.val = 0) :
    clusterParam k₁ k₂ v = -(1 : ℝ) / 10 := by
  simp [clusterParam, hv]

private lemma clusterParam_one (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) (hv : v.val = 1) :
    clusterParam k₁ k₂ v = (1 : ℝ) / 10 := by
  simp [clusterParam, hv]

private lemma clusterParam_blueLeaf_bounds {k₁ k₂ : ℕ} {v : Fin (2 + k₁ + k₂)}
    (hv2 : 2 ≤ v.val) (hvk : v.val < 2 + k₁) :
    -(21 : ℝ) / 100 < clusterParam k₁ k₂ v ∧ clusterParam k₁ k₂ v < -(2 : ℝ) / 10 := by
  have hv0 : v.val ≠ 0 := by omega
  have hv1 : v.val ≠ 1 := by omega
  have heq : clusterParam k₁ k₂ v =
      -(2 : ℝ) / 10 - ((v.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ)) := by
    simp [clusterParam, hv0, hv1, hvk]
  rw [heq]
  have hden : (0 : ℝ) < 100 * ((k₁ + 1 : ℕ) : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < ((v.val - 1 : ℕ) : ℝ) := by
    have : 0 < v.val - 1 := by omega
    exact_mod_cast this
  have hnum_lt : ((v.val - 1 : ℕ) : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by
    have : v.val - 1 < k₁ + 1 := by omega
    exact_mod_cast this
  have hfrac_pos : (0 : ℝ) < ((v.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ)) :=
    div_pos hnum_pos hden
  have hfrac_lt : ((v.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ)) < 1 / 100 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 100)]
    linarith
  constructor <;> linarith

private lemma clusterParam_redLeaf_bounds {k₁ k₂ : ℕ} {v : Fin (2 + k₁ + k₂)}
    (hvk : 2 + k₁ ≤ v.val) :
    (2 : ℝ) / 10 < clusterParam k₁ k₂ v ∧ clusterParam k₁ k₂ v < (21 : ℝ) / 100 := by
  have hv0 : v.val ≠ 0 := by omega
  have hv1 : v.val ≠ 1 := by omega
  have hvnot : ¬ v.val < 2 + k₁ := by omega
  have heq : clusterParam k₁ k₂ v =
      (2 : ℝ) / 10 + ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ)) := by
    simp [clusterParam, hv0, hv1, hvnot]
  rw [heq]
  have hden : (0 : ℝ) < 100 * ((k₂ + 1 : ℕ) : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) := by positivity
  have hnum_lt : ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by
    have hvlt := v.isLt
    have : v.val - (2 + k₁) + 1 < k₂ + 1 := by omega
    exact_mod_cast this
  have hfrac_pos : (0 : ℝ) < ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ)) :=
    div_pos hnum_pos hden
  have hfrac_lt : ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ)) < 1 / 100 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 100)]
    linarith
  constructor <;> linarith

private lemma clusterParam_injective (k₁ k₂ : ℕ) : Function.Injective (clusterParam k₁ k₂) := by
  intro u v huv
  by_cases hu0 : u.val = 0
  · rw [clusterParam_zero k₁ k₂ u hu0] at huv
    by_cases hv0 : v.val = 0
    · exact Fin.ext (hu0.trans hv0.symm)
    · by_cases hv1 : v.val = 1
      · rw [clusterParam_one k₁ k₂ v hv1] at huv; norm_num at huv
      · by_cases hvk : v.val < 2 + k₁
        · have hb := clusterParam_blueLeaf_bounds (by omega) hvk; linarith
        · have hr := clusterParam_redLeaf_bounds (by omega : 2 + k₁ ≤ v.val); linarith
  · by_cases hu1 : u.val = 1
    · rw [clusterParam_one k₁ k₂ u hu1] at huv
      by_cases hv0 : v.val = 0
      · rw [clusterParam_zero k₁ k₂ v hv0] at huv; norm_num at huv
      · by_cases hv1 : v.val = 1
        · exact Fin.ext (hu1.trans hv1.symm)
        · by_cases hvk : v.val < 2 + k₁
          · have hb := clusterParam_blueLeaf_bounds (by omega) hvk; linarith
          · have hr := clusterParam_redLeaf_bounds (by omega : 2 + k₁ ≤ v.val); linarith
    · by_cases huk : u.val < 2 + k₁
      · have hub := clusterParam_blueLeaf_bounds (by omega) huk
        by_cases hv0 : v.val = 0
        · rw [clusterParam_zero k₁ k₂ v hv0] at huv; linarith
        · by_cases hv1 : v.val = 1
          · rw [clusterParam_one k₁ k₂ v hv1] at huv; linarith
          · by_cases hvk : v.val < 2 + k₁
            · have hden : (100 * ((k₁ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              simp only [clusterParam, hu0, hu1, huk, hv0, hv1, hvk, ↓reduceIte] at huv
              have hdiv : ((u.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ)) =
                  ((v.val - 1 : ℕ) : ℝ) / (100 * ((k₁ + 1 : ℕ) : ℝ)) := by linarith
              have hnat : ((u.val - 1 : ℕ) : ℝ) = ((v.val - 1 : ℕ) : ℝ) :=
                (div_left_inj₀ hden).mp hdiv
              have hsub : u.val - 1 = v.val - 1 := by exact_mod_cast hnat
              exact Fin.ext (by omega)
            · have hr := clusterParam_redLeaf_bounds (by omega : 2 + k₁ ≤ v.val); linarith
      · have hur := clusterParam_redLeaf_bounds (by omega : 2 + k₁ ≤ u.val)
        by_cases hv0 : v.val = 0
        · rw [clusterParam_zero k₁ k₂ v hv0] at huv; linarith
        · by_cases hv1 : v.val = 1
          · rw [clusterParam_one k₁ k₂ v hv1] at huv; linarith
          · by_cases hvk : v.val < 2 + k₁
            · have hb := clusterParam_blueLeaf_bounds (by omega) hvk; linarith
            · have hden : (100 * ((k₂ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              simp only [clusterParam, hu0, hu1, huk, hv0, hv1, hvk, ↓reduceIte] at huv
              have hdiv : ((u.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ)) =
                  ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) / (100 * ((k₂ + 1 : ℕ) : ℝ)) := by linarith
              have hnat : ((u.val - (2 + k₁) + 1 : ℕ) : ℝ) =
                  ((v.val - (2 + k₁) + 1 : ℕ) : ℝ) :=
                (div_left_inj₀ hden).mp hdiv
              have hsub : u.val - (2 + k₁) + 1 = v.val - (2 + k₁) + 1 := by exact_mod_cast hnat
              exact Fin.ext (by omega)

/-- The $(k_1, k_2)$ cluster point set is in general position in $\mathbb{R}^2$. -/
theorem inGeneralPosition_clusterPos (k₁ k₂ : ℕ) :
    EuclideanSpace.InGeneralPosition (clusterPos k₁ k₂) :=
  EuclideanSpace.inGeneralPosition_momentCurve (clusterParam_injective k₁ k₂)

/-- Each point of `clusterPos` lies on the moment curve at `clusterParam`. -/
theorem clusterPos_eq_momentCurve (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) :
    clusterPos k₁ k₂ v = EuclideanSpace.momentCurve 2 (clusterParam k₁ k₂ v) := by
  rfl

/-- Every parabola parameter of the $(k_1, k_2)$ cluster family lies strictly below `1 / 2`. -/
theorem clusterParam_lt_half (k₁ k₂ : ℕ) (v : Fin (2 + k₁ + k₂)) :
    clusterParam k₁ k₂ v < 1 / 2 := by
  by_cases hv0 : v.val = 0
  · rw [clusterParam_zero k₁ k₂ v hv0]; norm_num
  · by_cases hv1 : v.val = 1
    · rw [clusterParam_one k₁ k₂ v hv1]; norm_num
    · by_cases hvk : v.val < 2 + k₁
      · linarith [(clusterParam_blueLeaf_bounds (by omega) hvk).2]
      · linarith [(clusterParam_redLeaf_bounds (by omega : 2 + k₁ ≤ v.val)).2]

/-- The $(k_1, k_2)$ cluster coloring uses both red and blue. -/
theorem hasBothColors_clusterColor (k₁ k₂ : ℕ) : HasBothColors (clusterColor k₁ k₂) := by
  rw [hasBothColors_iff]
  refine ⟨⟨⟨1, by omega⟩, by simp [clusterColor]⟩, ⟨⟨0, by omega⟩, by simp [clusterColor]⟩⟩

private lemma isProperlyColored_clusterTree (k₁ k₂ : ℕ) :
    IsProperlyColored (clusterColor k₁ k₂) (clusterTree k₁ k₂) := by
  rw [isProperlyColored_iff]
  intro u v huv
  rw [clusterTree_adj_iff] at huv
  simp only [clusterColor, ne_eq, decide_eq_decide]
  omega

private lemma isTree_clusterTree (k₁ k₂ : ℕ) : (clusterTree k₁ k₂).IsTree := by
  classical
  let G := clusterTree k₁ k₂
  let v0 : Fin (2 + k₁ + k₂) := ⟨0, by omega⟩
  let v1 : Fin (2 + k₁ + k₂) := ⟨1, by omega⟩
  have h01 : G.Adj v0 v1 := Or.inl ⟨rfl, Or.inl rfl⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ x : Fin (2 + k₁ + k₂), G.Reachable x v0 := by
      intro x
      by_cases hx0 : x.val = 0
      · have : x = v0 := Fin.ext hx0; rw [this]
      · by_cases hx1 : x.val = 1
        · have : x = v1 := Fin.ext hx1; rw [this]; exact h01.symm.reachable
        · by_cases hxk : x.val < 2 + k₁
          · have hxv1 : G.Adj x v1 := Or.inr (Or.inr (Or.inr ⟨rfl, by omega, hxk⟩))
            exact hxv1.reachable.trans h01.symm.reachable
          · have hxv0 : G.Adj x v0 := Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩)
            exact hxv0.reachable
    exact (hreach0 u).trans (hreach0 v).symm
  have hcard : G.edgeFinset.card + 1 = Fintype.card (Fin (2 + k₁ + k₂)) := by
    let parent : Fin (2 + k₁ + k₂) → Fin (2 + k₁ + k₂) := fun x ↦
      if x.val < 2 + k₁ ∧ 2 ≤ x.val then v1 else v0
    have hbij : G.edgeFinset.card =
        (Finset.univ.filter fun x : Fin (2 + k₁ + k₂) ↦ x.val ≠ 0).card := by
      symm
      refine Finset.card_bij (fun x _ ↦ s(parent x, x)) ?_ ?_ ?_
      · intro x hx
        have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        by_cases hx1 : x.val = 1
        · have hpar : parent x = v0 := by simp [parent, hx1]
          rw [hpar]
          exact Or.inl ⟨rfl, Or.inl hx1⟩
        · by_cases hxk : x.val < 2 + k₁
          · have hpar : parent x = v1 := by simp [parent, hxk, show 2 ≤ x.val by omega]
            rw [hpar]
            exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hxk⟩))
          · have hpar : parent x = v0 := by simp [parent, hxk]
            rw [hpar]
            exact Or.inl ⟨rfl, Or.inr (by omega)⟩
      · intro x hx y hy hxy
        have hx0 : x.val ≠ 0 := (Finset.mem_filter.mp hx).2
        have hy0 : y.val ≠ 0 := (Finset.mem_filter.mp hy).2
        rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · have hpx : (parent x).val ≤ 1 := by
            dsimp only [parent]; split_ifs <;> simp [v0, v1]
          have hpy : (parent y).val ≤ 1 := by
            dsimp only [parent]; split_ifs <;> simp [v0, v1]
          have hx_le : x.val ≤ 1 := by rw [h2]; exact hpy
          have hy_le : y.val ≤ 1 := by rw [← h1]; exact hpx
          exact Fin.ext (by omega)
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨ha0, hb⟩ | ⟨hb0, ha⟩ | ⟨ha1, hb2, hbk⟩ | ⟨hb1, ha2, hak⟩
        · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have hpar : parent b = v0 := by dsimp only [parent]; split_ifs <;> omega
          rw [hpar, show a = v0 from Fin.ext ha0]
        · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have hpar : parent a = v0 := by dsimp only [parent]; split_ifs <;> omega
          rw [hpar, show b = v0 from Fin.ext hb0, Sym2.eq_swap]
        · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have hpar : parent b = v1 := by simp [parent, hb2, hbk]
          rw [hpar, show a = v1 from Fin.ext ha1]
        · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          have hpar : parent a = v1 := by simp [parent, ha2, hak]
          rw [hpar, show b = v1 from Fin.ext hb1, Sym2.eq_swap]
    have hfilt : (Finset.univ.filter fun x : Fin (2 + k₁ + k₂) ↦ x.val ≠ 0).card =
        1 + k₁ + k₂ := by
      have hcompl : (Finset.univ.filter fun x : Fin (2 + k₁ + k₂) ↦ x.val ≠ 0) =
          Finset.univ.erase v0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, v0, and_true]
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hbij, hfilt, Fintype.card_fin]
    omega
  have hncard : Nat.card G.edgeSet + 1 = Nat.card (Fin (2 + k₁ + k₂)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      (Set.toFinset_card G.edgeSet).symm]
    exact hcard
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hncard⟩

/-- Every edge of `clusterTree k₁ k₂` has Euclidean length strictly less than `4 / 10`. -/
private lemma clusterTree_edge_dist_lt {k₁ k₂ : ℕ} {u v : Fin (2 + k₁ + k₂)}
    (huv : (clusterTree k₁ k₂).Adj u v) :
    dist (clusterPos k₁ k₂ u) (clusterPos k₁ k₂ v) < (4 : ℝ) / 10 := by
  have hsq : dist (clusterPos k₁ k₂ u) (clusterPos k₁ k₂ v) ^ 2 < ((4 : ℝ) / 10) ^ 2 := by
    dsimp only [clusterPos]
    rw [momentCurve_dist_sq]
    have hstep : ∀ {a b : Fin (2 + k₁ + k₂)},
        ((a.val = 0 ∧ (b.val = 1 ∨ 2 + k₁ ≤ b.val)) ∨
          (a.val = 1 ∧ 2 ≤ b.val ∧ b.val < 2 + k₁)) →
        (clusterParam k₁ k₂ a - clusterParam k₁ k₂ b) ^ 2 +
          (clusterParam k₁ k₂ a ^ 2 - clusterParam k₁ k₂ b ^ 2) ^ 2 < ((4 : ℝ) / 10) ^ 2 := by
      intro a b h
      rcases h with ⟨ha0, hb1 | hbk⟩ | ⟨ha1, hb2, hbk⟩
      · rw [clusterParam_zero k₁ k₂ a ha0, clusterParam_one k₁ k₂ b hb1]
        norm_num
      · rw [clusterParam_zero k₁ k₂ a ha0]
        obtain ⟨hb_lo, hb_hi⟩ := clusterParam_redLeaf_bounds hbk
        have ht2_lo : (4 : ℝ) / 100 < clusterParam k₁ k₂ b ^ 2 := by nlinarith
        have ht2_hi : clusterParam k₁ k₂ b ^ 2 < (5 : ℝ) / 100 := by nlinarith
        nlinarith
      · rw [clusterParam_one k₁ k₂ a ha1]
        obtain ⟨hb_lo, hb_hi⟩ := clusterParam_blueLeaf_bounds hb2 hbk
        have ht2_lo : (4 : ℝ) / 100 < clusterParam k₁ k₂ b ^ 2 := by nlinarith
        have ht2_hi : clusterParam k₁ k₂ b ^ 2 < (5 : ℝ) / 100 := by nlinarith
        nlinarith
    rcases huv with h1 | h2 | h3 | h4
    · exact hstep (Or.inl h1)
    · have := hstep (Or.inl h2); linarith [show (clusterParam k₁ k₂ u - clusterParam k₁ k₂ v) ^ 2 =
        (clusterParam k₁ k₂ v - clusterParam k₁ k₂ u) ^ 2 by ring,
        show (clusterParam k₁ k₂ u ^ 2 - clusterParam k₁ k₂ v ^ 2) ^ 2 =
        (clusterParam k₁ k₂ v ^ 2 - clusterParam k₁ k₂ u ^ 2) ^ 2 by ring]
    · exact hstep (Or.inr h3)
    · have := hstep (Or.inr h4); linarith [show (clusterParam k₁ k₂ u - clusterParam k₁ k₂ v) ^ 2 =
        (clusterParam k₁ k₂ v - clusterParam k₁ k₂ u) ^ 2 by ring,
        show (clusterParam k₁ k₂ u ^ 2 - clusterParam k₁ k₂ v ^ 2) ^ 2 =
        (clusterParam k₁ k₂ v ^ 2 - clusterParam k₁ k₂ u ^ 2) ^ 2 by ring]
  nlinarith [dist_nonneg (x := clusterPos k₁ k₂ u) (y := clusterPos k₁ k₂ v)]

/-- Every bichromatic pair NOT in `clusterTree k₁ k₂` has Euclidean length strictly greater than
`4 / 10`. -/
private lemma clusterTree_nonedge_dist_gt {k₁ k₂ : ℕ} {u v : Fin (2 + k₁ + k₂)}
    (hcol : clusterColor k₁ k₂ u ≠ clusterColor k₁ k₂ v)
    (hnadj : ¬ (clusterTree k₁ k₂).Adj u v) :
    (4 : ℝ) / 10 < dist (clusterPos k₁ k₂ u) (clusterPos k₁ k₂ v) := by
  have hsq : ((4 : ℝ) / 10) ^ 2 < dist (clusterPos k₁ k₂ u) (clusterPos k₁ k₂ v) ^ 2 := by
    dsimp only [clusterPos]
    rw [momentCurve_dist_sq]
    rw [clusterTree_adj_iff] at hnadj
    simp only [clusterColor, ne_eq, decide_eq_decide] at hcol
    have hcase : (2 ≤ u.val ∧ u.val < 2 + k₁ ∧ 2 + k₁ ≤ v.val) ∨
        (2 ≤ v.val ∧ v.val < 2 + k₁ ∧ 2 + k₁ ≤ u.val) := by omega
    rcases hcase with ⟨hu2, huk, hvk⟩ | ⟨hv2, hvk, huk⟩
    · obtain ⟨_, hu_hi⟩ := clusterParam_blueLeaf_bounds hu2 huk
      obtain ⟨hv_lo, _⟩ := clusterParam_redLeaf_bounds hvk
      nlinarith
    · obtain ⟨_, hv_hi⟩ := clusterParam_blueLeaf_bounds hv2 hvk
      obtain ⟨hu_lo, _⟩ := clusterParam_redLeaf_bounds huk
      nlinarith
  nlinarith [dist_nonneg (x := clusterPos k₁ k₂ u) (y := clusterPos k₁ k₂ v)]

/-- The double-star `clusterTree k₁ k₂` is the unique Euclidean MinBST of `clusterPos k₁ k₂`. -/
theorem isMinBST_clusterTree (k₁ k₂ : ℕ) :
    IsMinBST (clusterPos k₁ k₂) (clusterColor k₁ k₂) (clusterTree k₁ k₂) := by
  classical
  rw [isMinBST_iff, isMinProperST_iff]
  refine ⟨isProperSpanningTree_iff.mpr
    ⟨isTree_clusterTree k₁ k₂, isProperlyColored_clusterTree k₁ k₂⟩, ?_⟩
  intro T hT
  obtain ⟨hT_tree, hT_prop⟩ := isProperSpanningTree_iff.mp hT
  let E := (clusterTree k₁ k₂).edgeFinset
  let F := T.edgeFinset
  have hcard_eq : E.card = F.card := by
    have h1 := (isTree_clusterTree k₁ k₂).card_edgeFinset
    have h2 := hT_tree.card_edgeFinset
    dsimp only [E, F]
    omega
  have hdiff_card : (E \ F).card = (F \ E).card := by
    have hE := Finset.card_sdiff_add_card_inter E F
    have hF := Finset.card_sdiff_add_card_inter F E
    rw [Finset.inter_comm] at hF
    omega
  have hsum_E : graphWeight (clusterPos k₁ k₂) (clusterTree k₁ k₂) =
      (∑ e ∈ E \ F, edgeLength (clusterPos k₁ k₂) e) +
      (∑ e ∈ E ∩ F, edgeLength (clusterPos k₁ k₂) e) := by
    rw [graphWeight_eq_sum, ← Finset.sum_union (Finset.disjoint_sdiff_inter E F),
      Finset.sdiff_union_inter]
  have hsum_F : graphWeight (clusterPos k₁ k₂) T =
      (∑ e ∈ F \ E, edgeLength (clusterPos k₁ k₂) e) +
      (∑ e ∈ E ∩ F, edgeLength (clusterPos k₁ k₂) e) := by
    rw [graphWeight_eq_sum, Finset.inter_comm E F,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter F E), Finset.sdiff_union_inter]
  have hE_ub : ∑ e ∈ E \ F, edgeLength (clusterPos k₁ k₂) e ≤
      ((E \ F).card : ℝ) * ((4 : ℝ) / 10) := by
    calc
      ∑ e ∈ E \ F, edgeLength (clusterPos k₁ k₂) e
          ≤ ∑ _ ∈ E \ F, ((4 : ℝ) / 10) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
            induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heE
            rw [edgeLength_mk]
            exact (clusterTree_edge_dist_lt heE).le
      _ = ((E \ F).card : ℝ) * ((4 : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hF_lb : ((F \ E).card : ℝ) * ((4 : ℝ) / 10) ≤
      ∑ e ∈ F \ E, edgeLength (clusterPos k₁ k₂) e := by
    calc
      ((F \ E).card : ℝ) * ((4 : ℝ) / 10)
          = ∑ _ ∈ F \ E, ((4 : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ F \ E, edgeLength (clusterPos k₁ k₂) e := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            obtain ⟨heF, henotE⟩ := Finset.mem_sdiff.mp he
            induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heF henotE
            rw [edgeLength_mk]
            exact (clusterTree_nonedge_dist_gt (hT_prop.ne_color heF) henotE).le
  rw [hsum_E, hsum_F, hdiff_card] at *
  linarith

/-- The `i`-th blue-cluster edge `s(1, 2 + i)` of `clusterTree k₁ k₂`. -/
def clusterBlueEdge (k₁ k₂ : ℕ) (i : Fin k₁) : (clusterTree k₁ k₂).edgeSet :=
  ⟨s(⟨1, by omega⟩, ⟨2 + i.val, by omega⟩), by
    rw [SimpleGraph.mem_edgeSet, clusterTree_adj_iff]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))⟩

/-- Underlying undirected edge of `clusterBlueEdge`. -/
@[simp]
theorem clusterBlueEdge_val (k₁ k₂ : ℕ) (i : Fin k₁) :
    (clusterBlueEdge k₁ k₂ i).1 = s(⟨1, by omega⟩, ⟨2 + i.val, by omega⟩) := by
  rfl

/-- The `j`-th red-cluster edge `s(0, 2 + k₁ + j)` of `clusterTree k₁ k₂`. -/
def clusterRedEdge (k₁ k₂ : ℕ) (j : Fin k₂) : (clusterTree k₁ k₂).edgeSet :=
  ⟨s(⟨0, by omega⟩, ⟨2 + k₁ + j.val, by omega⟩), by
    rw [SimpleGraph.mem_edgeSet, clusterTree_adj_iff]
    exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩⟩

/-- Underlying undirected edge of `clusterRedEdge`. -/
@[simp]
theorem clusterRedEdge_val (k₁ k₂ : ℕ) (j : Fin k₂) :
    (clusterRedEdge k₁ k₂ j).1 = s(⟨0, by omega⟩, ⟨2 + k₁ + j.val, by omega⟩) := by
  rfl

/-- Every blue-cluster edge crosses every red-cluster edge in `clusterTree k₁ k₂`. -/
theorem clusterBlueEdge_cross_clusterRedEdge (k₁ k₂ : ℕ) (i : Fin k₁) (j : Fin k₂) :
    (crossingGraph (clusterPos k₁ k₂) (clusterTree k₁ k₂)).Adj
      (clusterBlueEdge k₁ k₂ i) (clusterRedEdge k₁ k₂ j) := by
  rw [crossingGraph_adj]
  dsimp only [clusterBlueEdge, clusterRedEdge]
  rw [Sym2.eq_swap (a := (⟨1, by omega⟩ : Fin (2 + k₁ + k₂)))]
  have hbi := (clusterParam_blueLeaf_bounds (k₁ := k₁) (k₂ := k₂)
    (v := ⟨2 + i.val, by omega⟩) (by dsimp; omega) (by dsimp; omega)).2
  have hrj := (clusterParam_redLeaf_bounds (k₁ := k₁) (k₂ := k₂)
    (v := ⟨2 + k₁ + j.val, by omega⟩) (by dsimp; omega)).1
  have h0 := clusterParam_zero k₁ k₂ ⟨0, by omega⟩ rfl
  have h1 := clusterParam_one k₁ k₂ ⟨1, by omega⟩ rfl
  exact momentCurve_edgesCross_of_interleave (by linarith) (by linarith) (by linarith)

private lemma clusterTree_edge_cases {k₁ k₂ : ℕ} (e : (clusterTree k₁ k₂).edgeSet) :
    e.1 = s(⟨0, by omega⟩, ⟨1, by omega⟩) ∨
      (∃ i : Fin k₁, e = clusterBlueEdge k₁ k₂ i) ∨
      (∃ j : Fin k₂, e = clusterRedEdge k₁ k₂ j) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, clusterTree_adj_iff] at he
  rcases he with ⟨ha0, hb1 | hbk⟩ | ⟨hb0, ha1 | hak⟩ | ⟨ha1, hb2, hbk⟩ | ⟨hb1, ha2, hak⟩
  · left
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ha0, Fin.ext hb1⟩)
  · right; right
    refine ⟨⟨b.val - (2 + k₁), by omega⟩, Subtype.ext ?_⟩
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ha0, Fin.ext (by dsimp; omega)⟩)
  · left
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ha1, Fin.ext hb0⟩)
  · right; right
    refine ⟨⟨a.val - (2 + k₁), by omega⟩, Subtype.ext ?_⟩
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hb0⟩)
  · right; left
    refine ⟨⟨b.val - 2, by omega⟩, Subtype.ext ?_⟩
    exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ha1, Fin.ext (by dsimp; omega)⟩)
  · right; left
    refine ⟨⟨a.val - 2, by omega⟩, Subtype.ext ?_⟩
    exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext hb1⟩)

private lemma not_edgesCross_of_shared_endpoint {V : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition pos)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ EdgesCross pos s(a, b) s(a, c) := fun hcr ↦
  (hcr.disjoint_endpoints_of_inGeneralPosition hp hab hac).1 rfl

private lemma blueEdge_injective (k₁ k₂ : ℕ) : Function.Injective (clusterBlueEdge k₁ k₂) := by
  intro i₁ i₂ h
  have hval := congrArg Subtype.val h
  dsimp only [clusterBlueEdge] at hval
  rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val h2; dsimp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val h1; dsimp at this; omega

private lemma redEdge_injective (k₁ k₂ : ℕ) : Function.Injective (clusterRedEdge k₁ k₂) := by
  intro j₁ j₂ h
  have hval := congrArg Subtype.val h
  dsimp only [clusterRedEdge] at hval
  rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val h2; dsimp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val h1; dsimp at this; omega

private lemma blueEdge_ne_redEdge (k₁ k₂ : ℕ) (i : Fin k₁) (j : Fin k₂) :
    clusterBlueEdge k₁ k₂ i ≠ clusterRedEdge k₁ k₂ j := by
  intro h
  have hval := congrArg Subtype.val h
  dsimp only [clusterBlueEdge, clusterRedEdge] at hval
  rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (have := congrArg Fin.val h1; dsimp at this; omega)

private lemma fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma clusterTree_crossing_iff (k₁ k₂ : ℕ)
    (e₁ e₂ : (clusterTree k₁ k₂).edgeSet) :
    (crossingGraph (clusterPos k₁ k₂) (clusterTree k₁ k₂)).Adj e₁ e₂ ↔
      (∃ i : Fin k₁, ∃ j : Fin k₂,
        (e₁ = clusterBlueEdge k₁ k₂ i ∧ e₂ = clusterRedEdge k₁ k₂ j) ∨
        (e₁ = clusterRedEdge k₁ k₂ j ∧ e₂ = clusterBlueEdge k₁ k₂ i)) := by
  have hp := inGeneralPosition_clusterPos k₁ k₂
  constructor
  · intro hadj
    have hcr : EdgesCross (clusterPos k₁ k₂) e₁.1 e₂.1 := crossingGraph_adj.mp hadj
    rcases clusterTree_edge_cases e₁ with h1s | ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
      rcases clusterTree_edge_cases e₂ with h2s | ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
    · rw [h1s, h2s] at hcr; exact (edgesCross_irrefl _ _ hcr).elim
    · rw [h1s, Sym2.eq_swap] at hcr
      exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
    · rw [h1s] at hcr
      exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
    · rw [h2s, Sym2.eq_swap (a := (⟨0, by omega⟩ : Fin (2 + k₁ + k₂)))] at hcr
      exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
    · exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
    · exact ⟨i₁, j₂, Or.inl ⟨rfl, rfl⟩⟩
    · rw [h2s] at hcr
      exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
    · exact ⟨i₂, j₁, Or.inr ⟨rfl, rfl⟩⟩
    · exact (not_edgesCross_of_shared_endpoint hp
        (fin_ne_of_val_ne (by dsimp; omega)) (fin_ne_of_val_ne (by dsimp; omega)) hcr).elim
  · rintro ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact clusterBlueEdge_cross_clusterRedEdge k₁ k₂ i j
    · exact (clusterBlueEdge_cross_clusterRedEdge k₁ k₂ i j).symm

/-- The total number of crossings in `clusterTree k₁ k₂` is exactly `k₁ * k₂`. -/
theorem crossingCount_clusterTree (k₁ k₂ : ℕ) :
    crossingCount (clusterPos k₁ k₂) (clusterTree k₁ k₂) = k₁ * k₂ := by
  classical
  rw [crossingCount_eq]
  have hbij : (crossingGraph (clusterPos k₁ k₂) (clusterTree k₁ k₂)).edgeFinset.card =
      (Finset.univ : Finset (Fin k₁ × Fin k₂)).card := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ s(clusterBlueEdge k₁ k₂ p.1, clusterRedEdge k₁ k₂ p.2)) ?_ ?_ ?_
    · intro p _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact clusterBlueEdge_cross_clusterRedEdge k₁ k₂ p.1 p.2
    · intro p _ q _ hpq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (blueEdge_injective k₁ k₂ h1) (redEdge_injective k₁ k₂ h2)
      · exact (blueEdge_ne_redEdge k₁ k₂ p.1 q.2 h1).elim
    · intro e he
      induction e using Sym2.ind with | _ e₁ e₂ =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (clusterTree_crossing_iff k₁ k₂ e₁ e₂).mp he
      · exact ⟨(i, j), Finset.mem_univ _, rfl⟩
      · exact ⟨(i, j), Finset.mem_univ _, Sym2.eq_swap⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Each blue-cluster edge of `clusterTree k₁ k₂` crosses exactly `k₂` other edges. -/
theorem edgeCrossingCount_clusterTree (k₁ k₂ : ℕ) (i : Fin k₁) :
    edgeCrossingCount (clusterPos k₁ k₂) (clusterTree k₁ k₂) (clusterBlueEdge k₁ k₂ i) = k₂ := by
  classical
  rw [edgeCrossingCount_eq, SimpleGraph.degree]
  have hbij : ((crossingGraph (clusterPos k₁ k₂) (clusterTree k₁ k₂)).neighborFinset
      (clusterBlueEdge k₁ k₂ i)).card = (Finset.univ : Finset (Fin k₂)).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ clusterRedEdge k₁ k₂ j) ?_ ?_ ?_
    · intro j _
      rw [SimpleGraph.mem_neighborFinset]
      exact clusterBlueEdge_cross_clusterRedEdge k₁ k₂ i j
    · intro j₁ _ j₂ _ h
      exact redEdge_injective k₁ k₂ h
    · intro e he
      rw [SimpleGraph.mem_neighborFinset] at he
      obtain ⟨_, j, ⟨_, rfl⟩ | ⟨h1, _⟩⟩ :=
        (clusterTree_crossing_iff k₁ k₂ (clusterBlueEdge k₁ k₂ i) e).mp he
      · exact ⟨j, Finset.mem_univ _, rfl⟩
      · exact (blueEdge_ne_redEdge k₁ k₂ i j h1).elim
  rw [hbij, Finset.card_univ, Fintype.card_fin]

end ClusterFamily

/-! ### Tightness of Propositions 2 and 3 -/

section TightnessResults

/-- **Proposition 2, Tightness (`\label{pp:crossings}`, `main.tex:509-520`)**:
For every integer $n \ge 2$, there exists a set of $n$ bichromatic points in general position in
the plane whose MinBST has exactly
$\lfloor n^2/4 \rfloor - n + 1 = (\lfloor n/2 \rfloor - 1)(\lceil n/2 \rceil - 1)$ crossings. -/
theorem exists_isMinBST_crossingCount_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ (pos : Fin n → EuclideanSpace ℝ (Fin 2)) (c : Fin n → Bool) (T : SimpleGraph (Fin n)),
      EuclideanSpace.InGeneralPosition pos ∧
      HasBothColors c ∧
      IsMinBST pos c T ∧
      crossingCount pos T = (n ^ 2 / 4 + 1) - n ∧
      crossingCount pos T = (n / 2 - 1) * ((n + 1) / 2 - 1) ∧
      (crossingCount pos T : ℤ) = (n : ℤ) ^ 2 / 4 - (n : ℤ) + 1 := by
  obtain ⟨k₁, hk1⟩ : ∃ k₁, k₁ = n / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨k₂, hk2⟩ : ∃ k₂, k₂ = (n + 1) / 2 - 1 := ⟨_, rfl⟩
  have hsum : n = 2 + k₁ + k₂ := by omega
  subst hsum
  refine ⟨clusterPos k₁ k₂, clusterColor k₁ k₂, clusterTree k₁ k₂,
    inGeneralPosition_clusterPos k₁ k₂, hasBothColors_clusterColor k₁ k₂,
    isMinBST_clusterTree k₁ k₂, ?_, ?_, ?_⟩
  · have hcc := crossingCount_clusterTree k₁ k₂
    have hid := crossingBound_eq_sub_two_sq_div_four hn
    have hprod : k₁ * k₂ = ((2 + k₁ + k₂) / 2 - 1) * (((2 + k₁ + k₂) + 1) / 2 - 1) := by
      rw [← hk1, ← hk2]
    omega
  · rw [crossingCount_clusterTree, ← hk1, ← hk2]
  · have hid := crossingBound_eq_sub_two_sq_div_four hn
    have hprod : k₁ * k₂ = ((2 + k₁ + k₂) / 2 - 1) * (((2 + k₁ + k₂) + 1) / 2 - 1) := by
      rw [← hk1, ← hk2]
    have hnat : crossingCount (clusterPos k₁ k₂) (clusterTree k₁ k₂) =
        ((2 + k₁ + k₂) - 2) ^ 2 / 4 := by
      rw [crossingCount_clusterTree, hprod, ← hid.2.1]
    rw [hnat, hid.2.2]

/-- **Proposition 3, Tightness (`\label{pp:localcrossings}`, `main.tex:530-535`)**:
For every integer $n \ge 3$, there exists a set of $n$ bichromatic points in general position in
the plane whose MinBST contains an edge crossing exactly $n - 3$ other edges. -/
theorem exists_isMinBST_edgeCrossingCount_eq {n : ℕ} (hn : 3 ≤ n) :
    ∃ (pos : Fin n → EuclideanSpace ℝ (Fin 2)) (c : Fin n → Bool) (T : SimpleGraph (Fin n))
      (e : T.edgeSet),
      EuclideanSpace.InGeneralPosition pos ∧
      HasBothColors c ∧
      IsMinBST pos c T ∧
      edgeCrossingCount pos T e = n - 3 := by
  obtain ⟨k₂, hk2⟩ : ∃ k₂, k₂ = n - 3 := ⟨_, rfl⟩
  have hsum : n = 2 + 1 + k₂ := by omega
  subst hsum
  refine ⟨clusterPos 1 k₂, clusterColor 1 k₂, clusterTree 1 k₂,
    clusterBlueEdge 1 k₂ ⟨0, by omega⟩,
    inGeneralPosition_clusterPos 1 k₂, hasBothColors_clusterColor 1 k₂,
    isMinBST_clusterTree 1 k₂, ?_⟩
  rw [edgeCrossingCount_clusterTree]
  omega

end TightnessResults

end Papers.arxiv_2409_11614
