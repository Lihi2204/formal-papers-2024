module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Percolation.QuasiTransitiveSharpness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
/-!
# Overlap Model Cones, Good Environments, and Quenched Disconnection (`arxiv-2406.08614`, Section 3)
Upwards and downwards cones, layer decompositions, good environment events, homogeneous
cone-crossing bounds, and
quenched disconnection lower bounds.
## Main declarations
- **Deterministic cones and layers**:
  `overlapUpCone`, `overlapDownCone`, `overlapLayerUp`, `overlapLayerDown`,
  `disjoint_overlapUpCone_overlapDownCone`, `not_adj_overlapUpCone_overlapDownCone`,
  `overlapUpCone_eq_biUnion_overlapLayerUp`, `overlapDownCone_eq_biUnion_overlapLayerDown`.
- **Good environments**:
  `overlapGoodEnv`, `overlapGoodEnv_of_le`, `overlapRegion_subset_of_mem_overlapGoodEnv`,
  `summable_tail_of_integrable_mul`, `exists_pos_measure_overlapGoodEnv`.
- **Cone crossing and quenched lower bound**:
  `overlapConeDisconnEvent`, `measurableSet_overlapConeDisconnEvent`,
  `exists_homogeneous_cone_crossing_le_half`,
  `quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv`,
  `not_overlapTail_from_n0_subset_overlapUpCone`.
## Source correspondence
- `main.tex`: `\label{def:overlapcones}` (`overlapUpCone`,
  `overlapDownCone`); `\label{def:goodenvironments}` (`overlapGoodEnv`);
  `\label{lema: environment}` (`exists_pos_measure_overlapGoodEnv`);
  `\label{eq:layers_W}`–`\label{lifteq}` (`overlapLayerUp`, `overlapLayerDown`,
  `exists_homogeneous_cone_crossing_le_half`,
  `quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv`).
## Formalization notes
- Lines 537–552: display sums write `n, m ≥ n_0 / 2`, whereas layers in
  `\label{eq:layers_W}` (line 520) are indexed by `n ≥ n_0`. Exact cone decomposition holds over
  `Set.Ici n₀`, giving vertical distance `n + m`.
## Formalization Notes
- Lines 603–610: defines `R^± = ⋃_{n ≥ n₀} B(±n, X_{±n})` and claims
  `R^± ⊆ W^±` for `Λ ∈ A(n₀)`. Because Definition 2 only covers
  indices `n ≥ 2 n₀` in `W^±`, for every `n₀ ≥ 1` and `Λ ∈ A(n₀)` one has
  `(o, ±(n₀ - 1)) ∈ B(±n₀, X_{±n₀}) ⊆ R^± \ W^±` (refuted on `hasse ℤ` in
  `not_overlapTail_from_n0_subset_overlapUpCone`). Sharp repair: use
  `R ⊆ (B_G(g(2n₀)) × [-n₀, n₀]) ∪ W^+ ∪ W^-` (`overlapRegion_subset_of_mem_overlapGoodEnv`).
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
/-! ### 1. Deterministic Cones, Layers, and Good Environments -/
section ConesAndGoodEnv
variable {V : Type*} (G : SimpleGraph V) (o : V) (g : ℝ → ℝ) (n₀ : ℕ)
/-- Upwards cone `W^+ = ⋃_{n ≥ 2 n₀} B_G^o(g(n)) × [n / 2, ∞)`. -/
def overlapUpCone : Set (V × ℤ) :=
  ⋃ n ∈ Set.Ici (2 * n₀), realMetricBall G o (g n) ×ˢ {z : ℤ | (n : ℝ) / 2 ≤ (z : ℝ)}
theorem overlapUpCone_def : overlapUpCone G o g n₀ =
    ⋃ n ∈ Set.Ici (2 * n₀), realMetricBall G o (g n) ×ˢ {z : ℤ | (n : ℝ) / 2 ≤ (z : ℝ)} := rfl
@[simp, grind =] theorem mem_overlapUpCone {u : V × ℤ} :
    u ∈ overlapUpCone G o g n₀ ↔
      ∃ n : ℕ, 2 * n₀ ≤ n ∧ u.1 ∈ realMetricBall G o (g n) ∧ (n : ℝ) / 2 ≤ (u.2 : ℝ) := by
  simp only [overlapUpCone_def, Set.mem_iUnion, Set.mem_Ici, Set.mem_prod, Set.mem_ofPred_eq,
    exists_prop]
/-- Downwards cone `W^- = ⋃_{n ≥ 2 n₀} B_G^o(g(n)) × (-∞, -n / 2]`. -/
def overlapDownCone : Set (V × ℤ) :=
  ⋃ n ∈ Set.Ici (2 * n₀), realMetricBall G o (g n) ×ˢ {z : ℤ | (z : ℝ) ≤ -(n : ℝ) / 2}
theorem overlapDownCone_def : overlapDownCone G o g n₀ =
    ⋃ n ∈ Set.Ici (2 * n₀), realMetricBall G o (g n) ×ˢ {z : ℤ | (z : ℝ) ≤ -(n : ℝ) / 2} := rfl
@[simp, grind =] theorem mem_overlapDownCone {u : V × ℤ} :
    u ∈ overlapDownCone G o g n₀ ↔
      ∃ n : ℕ, 2 * n₀ ≤ n ∧ u.1 ∈ realMetricBall G o (g n) ∧ (u.2 : ℝ) ≤ -(n : ℝ) / 2 := by
  simp only [overlapDownCone_def, Set.mem_iUnion, Set.mem_Ici, Set.mem_prod, Set.mem_ofPred_eq,
    exists_prop]
/-- Upwards cone layer `L_n^+ = B_G^o(g(2 n)) × {n}`. -/
def overlapLayerUp (n : ℕ) : Set (V × ℤ) :=
  realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ×ˢ {(n : ℤ)}
theorem overlapLayerUp_def (n : ℕ) :
    overlapLayerUp G o g n = realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ×ˢ {(n : ℤ)} := rfl
@[simp, grind =] theorem mem_overlapLayerUp {n : ℕ} {u : V × ℤ} :
    u ∈ overlapLayerUp G o g n ↔
      u.1 ∈ realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ∧ u.2 = (n : ℤ) := by
  simp only [overlapLayerUp_def, Set.mem_prod, Set.mem_singleton_iff]
/-- Downwards cone layer `L_n^- = B_G^o(g(2 n)) × {-n}`. -/
def overlapLayerDown (n : ℕ) : Set (V × ℤ) :=
  realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ×ˢ {-(n : ℤ)}
theorem overlapLayerDown_def (n : ℕ) :
    overlapLayerDown G o g n = realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ×ˢ {-(n : ℤ)} := rfl
@[simp, grind =] theorem mem_overlapLayerDown {n : ℕ} {u : V × ℤ} :
    u ∈ overlapLayerDown G o g n ↔
      u.1 ∈ realMetricBall G o (g ((2 * n : ℕ) : ℝ)) ∧ u.2 = -(n : ℤ) := by
  simp only [overlapLayerDown_def, Set.mem_prod, Set.mem_singleton_iff]
theorem snd_ge_of_mem_overlapUpCone {u : V × ℤ} (hu : u ∈ overlapUpCone G o g n₀) :
    (n₀ : ℤ) ≤ u.2 := by
  obtain ⟨n, hn, _, hz⟩ := (mem_overlapUpCone G o g n₀).mp hu
  have hn' : (2 * (n₀ : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Int.cast_le.mp (by push_cast; linarith : ((n₀ : ℤ) : ℝ) ≤ (u.2 : ℝ))
theorem snd_le_neg_of_mem_overlapDownCone {u : V × ℤ} (hu : u ∈ overlapDownCone G o g n₀) :
    u.2 ≤ -(n₀ : ℤ) := by
  obtain ⟨n, hn, _, hz⟩ := (mem_overlapDownCone G o g n₀).mp hu
  have hn' : (2 * (n₀ : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Int.cast_le.mp (by push_cast; linarith : (u.2 : ℝ) ≤ ((-(n₀ : ℤ) : ℤ) : ℝ))
/-- For `1 ≤ n₀`, `overlapUpCone` and `overlapDownCone` are disjoint. -/
theorem disjoint_overlapUpCone_overlapDownCone {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    Disjoint (overlapUpCone G o g n₀) (overlapDownCone G o g n₀) :=
  Set.disjoint_left.mpr fun _ hu hw ↦ by
    have := snd_ge_of_mem_overlapUpCone G o g n₀ hu
    have := snd_le_neg_of_mem_overlapDownCone G o g n₀ hw; omega
/-- For `1 ≤ n₀`, no edge of `G □ hasse ℤ` joins `overlapUpCone` to `overlapDownCone`. -/
theorem not_adj_overlapUpCone_overlapDownCone {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∀ u ∈ overlapUpCone G o g n₀, ∀ w ∈ overlapDownCone G o g n₀, ¬ (G □ hasse ℤ).Adj u w := by
  intro _ hu _ hw hadj
  have := snd_ge_of_mem_overlapUpCone G o g n₀ hu
  have := snd_le_neg_of_mem_overlapDownCone G o g n₀ hw
  rw [boxProd_adj, adj_hasse_int_iff] at hadj; omega
/-- Exact layer decomposition `W^+ = ⋃_{k ≥ n₀} L_k^+` when `g` is monotone. -/
theorem overlapUpCone_eq_biUnion_overlapLayerUp {g : ℝ → ℝ} (hg : Monotone g) (n₀ : ℕ) :
    overlapUpCone G o g n₀ = ⋃ k ∈ Set.Ici n₀, overlapLayerUp G o g k := by
  ext ⟨v, z⟩; simp only [mem_overlapUpCone, Set.mem_iUnion, mem_overlapLayerUp, exists_prop]
  refine ⟨fun ⟨n, hn, hv, hz⟩ ↦ ?_, fun ⟨k, hk, hv, hzk⟩ ↦ ?_⟩
  · have hz_ge : (n₀ : ℤ) ≤ z := snd_ge_of_mem_overlapUpCone G o g n₀ (u := (v, z))
      ((mem_overlapUpCone G o g n₀).mpr ⟨n, hn, hv, hz⟩)
    let k : ℕ := z.toNat
    have hzk : (k : ℤ) = z := Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg n₀) hz_ge)
    have hzk_r : (z : ℝ) = (k : ℝ) := by exact_mod_cast hzk.symm
    have hn_le : n ≤ 2 * k := Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((2 * k : ℕ) : ℝ))
    exact ⟨k, Int.ofNat_le.mp (hzk.symm ▸ hz_ge),
      realMetricBall_mono G (hg (Nat.cast_le.mpr hn_le)) hv, hzk.symm⟩
  · subst hzk; exact ⟨2 * k, Nat.mul_le_mul_left 2 hk, hv, by push_cast; linarith⟩
/-- Exact layer decomposition `W^- = ⋃_{k ≥ n₀} L_k^-` when `g` is monotone. -/
theorem overlapDownCone_eq_biUnion_overlapLayerDown {g : ℝ → ℝ} (hg : Monotone g) (n₀ : ℕ) :
    overlapDownCone G o g n₀ = ⋃ k ∈ Set.Ici n₀, overlapLayerDown G o g k := by
  ext ⟨v, z⟩; simp only [mem_overlapDownCone, Set.mem_iUnion, mem_overlapLayerDown, exists_prop]
  refine ⟨fun ⟨n, hn, hv, hz⟩ ↦ ?_, fun ⟨k, hk, hv, hzk⟩ ↦ ?_⟩
  · have hz_le : z ≤ -(n₀ : ℤ) := snd_le_neg_of_mem_overlapDownCone G o g n₀ (u := (v, z))
      ((mem_overlapDownCone G o g n₀).mpr ⟨n, hn, hv, hz⟩)
    let k : ℕ := (-z).toNat
    have hzk : z = -(k : ℤ) := by have := Int.toNat_of_nonneg (by omega : 0 ≤ -z); omega
    have hzk_r : (z : ℝ) = -(k : ℝ) := by rw [hzk]; push_cast; ring
    have hn_le : n ≤ 2 * k := Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((2 * k : ℕ) : ℝ))
    exact ⟨k, Int.ofNat_le.mp (by omega : (n₀ : ℤ) ≤ (k : ℤ)),
      realMetricBall_mono G (hg (Nat.cast_le.mpr hn_le)) hv, hzk⟩
  · subst hzk; exact ⟨2 * k, Nat.mul_le_mul_left 2 hk, hv, by push_cast; linarith⟩
/-- Set of good environments `𝒜(n₀)`. -/
def overlapGoodEnv : Set (ℤ → ℕ+) :=
  {Λ | (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (n : ℤ)) ⊆ overlapUpCone G o g n₀ ∧
       (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (-(n : ℤ))) ⊆ overlapDownCone G o g n₀ ∧
       ∀ n ∈ Set.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ)), (Λ n : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)}
theorem overlapGoodEnv_def : overlapGoodEnv G o g n₀ =
    {Λ | (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (n : ℤ)) ⊆ overlapUpCone G o g n₀ ∧
         (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (-(n : ℤ))) ⊆ overlapDownCone G o g n₀ ∧
         ∀ n ∈ Set.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ)), (Λ n : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)} := rfl
@[simp, grind =] theorem mem_overlapGoodEnv {Λ : ℤ → ℕ+} :
    Λ ∈ overlapGoodEnv G o g n₀ ↔
      (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (n : ℤ)) ⊆ overlapUpCone G o g n₀ ∧
      (⋃ n ∈ Set.Ici (2 * n₀), overlapBox G o Λ (-(n : ℤ))) ⊆ overlapDownCone G o g n₀ ∧
      ∀ n ∈ Set.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ)), (Λ n : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ) := Iff.rfl
/-- Sufficient pointwise radius condition for `Λ ∈ overlapGoodEnv G o g n₀`
(used in `\label{lema: environment}`). -/
theorem overlapGoodEnv_of_le {g : ℝ → ℝ} {n₀ : ℕ}
    (hg_half : ∀ n : ℕ, n₀ ≤ n → g n ≤ (n : ℝ) / 2) {Λ : ℤ → ℕ+}
    (hpos : ∀ n : ℕ, 2 * n₀ ≤ n → (Λ (n : ℤ) : ℝ) ≤ g n)
    (hneg : ∀ n : ℕ, 2 * n₀ ≤ n → (Λ (-(n : ℤ)) : ℝ) ≤ g n)
    (hmid : ∀ n ∈ Set.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ)), (Λ n : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)) :
    Λ ∈ overlapGoodEnv G o g n₀ := by
  refine ⟨Set.iUnion₂_subset fun n hn u hu ↦ ?_, Set.iUnion₂_subset fun n hn u hu ↦ ?_, hmid⟩
  · rw [overlapBox_def, mem_box] at hu
    have hgn := hg_half n (le_trans (Nat.le_mul_of_pos_left n₀ two_pos) hn)
    exact (mem_overlapUpCone G o g n₀).mpr ⟨n, hn, realMetricBall_mono G (hpos n hn) hu.1,
      by linarith [hu.2.1, hpos n hn, Int.cast_natCast (R := ℝ) n]⟩
  · rw [overlapBox_def, mem_box] at hu
    have hgn := hg_half n (le_trans (Nat.le_mul_of_pos_left n₀ two_pos) hn)
    have hn_eq : ((-(n : ℤ) : ℤ) : ℝ) = -(n : ℝ) := by push_cast; rfl
    exact (mem_overlapDownCone G o g n₀).mpr ⟨n, hn, realMetricBall_mono G (hneg n hn) hu.1,
      by linarith [hu.2.2, hneg n hn]⟩
/-- Covering of `overlapRegion G o Λ` by `(B_G^o(g(2 n₀)) × [-n₀, n₀]) ∪ W^+ ∪ W^-`
whenever `Λ ∈ overlapGoodEnv G o g n₀` and `g` is monotone (Section 3, line 466 & line 587). -/
theorem overlapRegion_subset_of_mem_overlapGoodEnv {g : ℝ → ℝ} (hg : Monotone g) {n₀ : ℕ}
    {Λ : ℤ → ℕ+} (hΛ : Λ ∈ overlapGoodEnv G o g n₀) :
    overlapRegion G o Λ ⊆
      (realMetricBall G o (g ((2 * n₀ : ℕ) : ℝ)) ×ˢ
        {z : ℤ | -(n₀ : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (n₀ : ℝ)}) ∪
      overlapUpCone G o g n₀ ∪ overlapDownCone G o g n₀ := by
  rcases hΛ with ⟨hup, hdown, hmid⟩; rintro ⟨v, z⟩ hvz
  obtain ⟨m, hm⟩ := (mem_overlapRegion G o Λ).mp hvz
  by_cases hm_up : (2 * (n₀ : ℤ)) ≤ m
  · let k : ℕ := m.toNat; have hmk : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
    exact Or.inl (Or.inr (hup (Set.mem_biUnion
      (Int.ofNat_le.mp (by omega : ((2 * n₀ : ℕ) : ℤ) ≤ (k : ℤ))) (hmk.symm ▸ hm))))
  · by_cases hm_down : m ≤ -(2 * (n₀ : ℤ))
    · let k : ℕ := (-m).toNat
      have hmk : -(k : ℤ) = m := by have := Int.toNat_of_nonneg (by omega : 0 ≤ -m); omega
      exact Or.inr (hdown (Set.mem_biUnion
        (Int.ofNat_le.mp (by omega : ((2 * n₀ : ℕ) : ℤ) ≤ (k : ℤ))) (hmk.symm ▸ hm)))
    · have hv_ball : v ∈ realMetricBall G o (g ((2 * n₀ : ℕ) : ℝ)) :=
        realMetricBall_mono G (hmid m ⟨by omega, by omega⟩) ((overlapBox_def G o Λ m ▸ hm).1)
      by_cases hz_up : (n₀ : ℤ) ≤ z
      · let k : ℕ := z.toNat
        have hzk : (k : ℤ) = z := Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg n₀) hz_up)
        have hk : 2 * n₀ ≤ 2 * k := Nat.mul_le_mul_left 2 (Int.ofNat_le.mp (hzk.symm ▸ hz_up))
        have hzk_r : (z : ℝ) = (k : ℝ) := by exact_mod_cast hzk.symm
        exact Or.inl (Or.inr ((mem_overlapUpCone G o g n₀).mpr
          ⟨2 * k, hk, realMetricBall_mono G (hg (Nat.cast_le.mpr hk)) hv_ball,
            by push_cast; linarith⟩))
      · by_cases hz_down : z ≤ -(n₀ : ℤ)
        · let k : ℕ := (-z).toNat
          have hzk : -(k : ℤ) = z := by have := Int.toNat_of_nonneg (by omega : 0 ≤ -z); omega
          have hk : 2 * n₀ ≤ 2 * k :=
            Nat.mul_le_mul_left 2 (Int.ofNat_le.mp (by omega : (n₀ : ℤ) ≤ (k : ℤ)))
          have hzk_r : (z : ℝ) = -(k : ℝ) := by rw [← hzk]; push_cast; ring
          exact Or.inr ((mem_overlapDownCone G o g n₀).mpr
            ⟨2 * k, hk, realMetricBall_mono G (hg (Nat.cast_le.mpr hk)) hv_ball,
              by push_cast; linarith⟩)
        · exact Or.inl (Or.inl ⟨hv_ball,
            by simpa using Int.cast_le (R := ℝ) |>.mpr (show -(n₀ : ℤ) ≤ z by omega),
            by exact_mod_cast (show z ≤ (n₀ : ℤ) by omega)⟩)
end ConesAndGoodEnv
/-! ### 2. Tail Summability and Good-Environment Positivity -/
section GoodEnvironmentMeasure
/-- Layer-cake tail-sum bound from the improved moment `Integrable (fun k ↦ k * f k) μ`
(Section 3, line 429). -/
theorem summable_tail_of_integrable_mul {μ : Measure ℕ+} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ) * f (k : ℝ)) μ) (hg_mono : Monotone g)
    (hg_left : ∀ x : ℝ, 0 ≤ x → g (x * f x) = x) :
    Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | g n < (k : ℝ)}) := by
  have hsub : ∀ n : ℕ, {k : ℕ+ | g n < (k : ℝ)} ⊆
      {k : ℕ+ | (n : ℝ) ≤ (k : ℝ) * f (k : ℝ)} := fun n k hk ↦ by
    change (n : ℝ) ≤ (k : ℝ) * f (k : ℝ); by_contra! hlt
    have h1 := hg_mono hlt.le
    rw [hg_left (k : ℝ) (Nat.cast_nonneg _)] at h1; linarith [Set.mem_ofPred_eq.mp hk]
  have hlint : ∑' n : ℕ, μ {k : ℕ+ | ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ)} ≤
      ∫⁻ k : ℕ+, ‖(k : ℝ) * f (k : ℝ)‖ₑ ∂μ := by
    rw [lintegral_countable']
    have hterm : ∀ n : ℕ, μ {k : ℕ+ | ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ)} =
        ∑' k : ℕ+, if ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ) then μ {k} else 0 := fun n ↦ by
      rw [(lintegral_indicator_one .of_discrete).symm, lintegral_countable']
      refine tsum_congr fun k ↦ ?_
      by_cases hk : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ) <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hk, ↓reduceIte, one_mul,
          zero_mul]
    simp_rw [hterm]; rw [tsum_comm]; refine tsum_le_tsum fun k ↦ ?_
    have hval_nn : 0 ≤ (k : ℝ) * f (k : ℝ) := mul_nonneg (Nat.cast_nonneg _) (hf_nn _)
    let M : ℕ := ⌊(k : ℝ) * f (k : ℝ)⌋₊
    have h1 : (∑' n : ℕ,
        if ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ) then (1 : ℝ≥0∞) else 0) = (M : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h <| not_le.mpr <|
          (Nat.lt_floor_add_one _).trans_le
            (by exact_mod_cast Nat.add_le_add_right (not_lt.mp (Finset.mem_range.not.mp hn)) 1)]
      have hcongr : ∑ n ∈ Finset.range M,
          (if ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ) then (1 : ℝ≥0∞) else 0) =
          ∑ _n ∈ Finset.range M, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd
          ((Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hn))).trans
            (Nat.floor_le hval_nn)) h
      rw [hcongr]; simp
    have hsum_ind : (∑' n : ℕ,
        if ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ) then μ {k} else 0) = (M : ℝ≥0∞) * μ {k} := by
      rw [← h1, ← ENNReal.tsum_mul_right]; exact tsum_congr fun n ↦ by split_ifs <;> simp
    rw [hsum_ind, Real.eNorm_of_nonneg hval_nn]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_natCast M ▸ ENNReal.ofReal_le_ofReal (Nat.floor_le hval_nn)) (by positivity)
  have hsum1 : Summable (fun n : ℕ ↦
      μ.real {k : ℕ+ | ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * f (k : ℝ)}) :=
    (tsum_measure_ne_top_iff_summable_measureReal _).mp
      (ne_top_of_le_ne_top hint.hasFiniteIntegral.ne hlint)
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n))
    ((summable_nat_add_iff (f := fun n : ℕ ↦ μ.real {k : ℕ+ | (n : ℝ) ≤ (k : ℝ) * f (k : ℝ)}) 1).mp
      hsum1)
/-- Measurability of `overlapGoodEnv G o g n₀` on `ℤ → ℕ+`. -/
theorem measurableSet_overlapGoodEnv {V : Type*} (G : SimpleGraph V) (o : V)
    (g : ℝ → ℝ) (n₀ : ℕ) : MeasurableSet (overlapGoodEnv G o g n₀) := by
  let S_ioo : Finset ℤ := Finset.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ))
  rw [show overlapGoodEnv G o g n₀ =
      (⋂ (n : ℕ) (_ : 2 * n₀ ≤ n), (fun Λ : ℤ → ℕ+ ↦ Λ (n : ℤ)) ⁻¹'
        {k : ℕ+ | box G o (n : ℤ) (k : ℝ) ⊆ overlapUpCone G o g n₀}) ∩
      ((⋂ (n : ℕ) (_ : 2 * n₀ ≤ n), (fun Λ : ℤ → ℕ+ ↦ Λ (-(n : ℤ))) ⁻¹'
        {k : ℕ+ | box G o (-(n : ℤ)) (k : ℝ) ⊆ overlapDownCone G o g n₀}) ∩
       (⋂ n ∈ (S_ioo : Set ℤ),
        (fun Λ : ℤ → ℕ+ ↦ Λ n) ⁻¹' {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)})) by
    ext Λ; simp only [S_ioo, mem_overlapGoodEnv, Set.iUnion₂_subset_iff, Set.mem_Ici,
      overlapBox_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      Finset.mem_coe, Finset.mem_Ioo, Set.mem_Ioo]]
  exact (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.preimage .of_discrete (measurable_pi_apply _)).inter
    ((MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.preimage .of_discrete (measurable_pi_apply _)).inter
      (MeasurableSet.biInter S_ioo.countable_toSet fun n _ ↦
        MeasurableSet.preimage .of_discrete (measurable_pi_apply n)))
private lemma pos_measure_tail_side {μ : Measure ℕ+} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | g n < (k : ℝ)})) {n₀ : ℕ}
    (htail_lt : (∑' m : ℕ, μ.real {k : ℕ+ | g ((2 * n₀ + m : ℕ) : ℝ) < (k : ℝ)}) < 1 / 2)
    (s : ℤ) :
    0 < (envMeasure μ).real (⋂ m : ℕ,
      (fun Λ : ℤ → ℕ+ ↦ Λ (s * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
        {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)}) := by
  let C : ℕ → Set (ℤ → ℕ+) := fun m ↦ (fun Λ : ℤ → ℕ+ ↦ Λ (s * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
    {k : ℕ+ | g ((2 * n₀ + m : ℕ) : ℝ) < (k : ℝ)}
  have hprobC : ∀ m : ℕ, (envMeasure μ).real (C m) =
      μ.real {k : ℕ+ | g ((2 * n₀ + m : ℕ) : ℝ) < (k : ℝ)} := fun m ↦ by
    dsimp only [C]
    rw [← map_measureReal_apply (measurable_pi_apply _) .of_discrete, envMeasure_def,
      Measure.infinitePi_map_eval]
  have hsumC : Summable (fun m : ℕ ↦ (envMeasure μ).real (C m)) := by
    simp_rw [hprobC, Nat.add_comm (2 * n₀)]
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ μ.real {k : ℕ+ | g (n : ℝ) < (k : ℝ)})
      (2 * n₀)).mpr hsum
  have hunion_le : (envMeasure μ).real (⋃ m : ℕ, C m) ≤ ∑' m : ℕ, (envMeasure μ).real (C m) := by
    have hto := ENNReal.toReal_mono
      ((tsum_measure_ne_top_iff_summable_measureReal C).mpr hsumC) (measure_iUnion_le C)
    rwa [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _] at hto
  have h1 := probReal_add_probReal_compl (μ := envMeasure μ) (MeasurableSet.iInter fun _ ↦
    MeasurableSet.preimage .of_discrete (measurable_pi_apply _) : MeasurableSet (⋂ m : ℕ,
      (fun Λ : ℤ → ℕ+ ↦ Λ (s * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
        {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)}))
  rw [show (⋂ m : ℕ, (fun Λ : ℤ → ℕ+ ↦ Λ (s * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
      {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)})ᶜ = ⋃ m : ℕ, C m by ext Λ; simp [C]] at h1
  simp_rw [hprobC] at hunion_le; linarith
/-- **Lemma 2**: for all sufficiently large `n₀`, the set of good
environments `overlapGoodEnv G o g n₀` has strictly positive `envMeasure μ`-probability. -/
theorem exists_pos_measure_overlapGoodEnv {V : Type*} (G : SimpleGraph V) (o : V)
    {μ : Measure ℕ+} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg_tend : Tendsto g atTop atTop)
    (hg_div : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0))
    (hsum : Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | g n < (k : ℝ)})) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n₀ : ℕ, N₀ ≤ n₀ →
      (∀ n : ℕ, n₀ ≤ n → g n ≤ (n : ℝ) / 2) ∧
      0 < (envMeasure μ).real (overlapGoodEnv G o g n₀) := by
  have hex_k : ∃ k₀ : ℕ+, 0 < μ.real {k₀} := by
    by_contra! hall
    have huniv : μ Set.univ = 0 := by
      rw [show (Set.univ : Set ℕ+) = ⋃ k : ℕ+, {k} by ext; simp]
      exact measure_iUnion_null fun k ↦ (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (hall k) measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)
    simp at huniv
  obtain ⟨k₀, hk₀_pos⟩ := hex_k
  obtain ⟨M₁, hM₁⟩ := tendsto_atTop_atTop.mp hg_tend (k₀ : ℝ)
  obtain ⟨N_M₁, hN_M₁⟩ := exists_nat_ge M₁
  obtain ⟨N_half, hN_half⟩ := eventually_atTop.mp <|
    show ∀ᶠ n : ℕ in atTop, g n ≤ (n : ℝ) / 2 by
      filter_upwards [hg_div (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 1] with n hlt hn1
      linarith [(div_lt_iff₀ (Nat.cast_pos (α := ℝ).mpr hn1)).mp hlt]
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, μ.real {k : ℕ+ | g ((N + m : ℕ) : ℝ) < (k : ℝ)})
      atTop (nhds 0) := by
    simpa only [Nat.add_comm] using
      _root_.tendsto_sum_nat_add (fun n : ℕ ↦ μ.real {k : ℕ+ | g (n : ℝ) < (k : ℝ)})
  obtain ⟨N_tail, hN_tail⟩ := eventually_atTop.mp
    (htend_tail (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N₀ : ℕ := max 1 (max N_M₁ (max N_half N_tail))
  refine ⟨N₀, le_max_left _ _, fun n₀ hn₀ ↦ ?_⟩
  have hn₀_M₁ : N_M₁ ≤ n₀ := ((le_max_left _ _).trans (le_max_right 1 _)).trans hn₀
  have hn₀_half : N_half ≤ n₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans hn₀
  have hn₀_tail : N_tail ≤ n₀ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans hn₀
  have hg_half : ∀ n : ℕ, n₀ ≤ n → g n ≤ (n : ℝ) / 2 := fun n hn ↦ hN_half n (hn₀_half.trans hn)
  refine ⟨hg_half, ?_⟩
  have hsingle_pos : 0 < μ.real {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)} :=
    lt_of_lt_of_le hk₀_pos (measureReal_mono (Set.singleton_subset_iff.mpr
      (hM₁ _ (hN_M₁.trans (by exact_mod_cast hn₀_M₁.trans (Nat.le_mul_of_pos_left n₀ two_pos))))))
  let S_mid : Set ℤ := Set.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ))
  let S_up : Set ℤ := {z : ℤ | (2 * (n₀ : ℤ)) ≤ z}
  let S_down : Set ℤ := {z : ℤ | z ≤ -(2 * (n₀ : ℤ))}
  have hdisj_mid_rest : Disjoint S_mid (S_up ∪ S_down) := Set.disjoint_left.mpr fun z ⟨h1, h2⟩ h ↦
    h.elim (fun hu : 2 * (n₀ : ℤ) ≤ z ↦ by omega) (fun hd : z ≤ -(2 * (n₀ : ℤ)) ↦ by omega)
  have hdisj_up_down : Disjoint S_up S_down := Set.disjoint_left.mpr
    fun z (hu : 2 * (n₀ : ℤ) ≤ z) (hd : z ≤ -(2 * (n₀ : ℤ))) ↦ by
      have : 1 ≤ n₀ := (le_max_left 1 _).trans hn₀; omega
  let B_mid : Set (S_mid → ℕ+) :=
    ⋂ z : S_mid, (fun η : S_mid → ℕ+ ↦ η z) ⁻¹' {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)}
  let B_up : Set (S_up → ℕ+) :=
    ⋂ m : ℕ, (fun η : S_up → ℕ+ ↦ η ⟨((2 * n₀ + m : ℕ) : ℤ),
      by change 2 * (n₀ : ℤ) ≤ _; exact_mod_cast Nat.le_add_right (2 * n₀) m⟩) ⁻¹'
      {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)}
  let B_down : Set (S_down → ℕ+) :=
    ⋂ m : ℕ, (fun η : S_down → ℕ+ ↦ η ⟨-((2 * n₀ + m : ℕ) : ℤ),
      by change _ ≤ -(2 * (n₀ : ℤ)); exact neg_le_neg (by exact_mod_cast Nat.le_add_right _ m)⟩) ⁻¹'
      {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)}
  have _ : Finite S_mid := ((Finset.Ioo (-(2 * (n₀ : ℤ))) (2 * (n₀ : ℤ))).finite_toSet.subset
    fun z hz ↦ by simpa [S_mid] using hz).to_subtype
  have hm_mid : MeasurableSet B_mid :=
    MeasurableSet.iInter fun z ↦ MeasurableSet.preimage .of_discrete (measurable_pi_apply z)
  have hm_up : MeasurableSet B_up :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.preimage .of_discrete (measurable_pi_apply _)
  have hm_down : MeasurableSet B_down :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.preimage .of_discrete (measurable_pi_apply _)
  let E_mid : Set (ℤ → ℕ+) := S_mid.domRestrict ⁻¹' B_mid
  let E_up : Set (ℤ → ℕ+) := S_up.domRestrict ⁻¹' B_up
  let E_down : Set (ℤ → ℕ+) := S_down.domRestrict ⁻¹' B_down
  have hsub_good : E_mid ∩ (E_up ∩ E_down) ⊆ overlapGoodEnv G o g n₀ := fun Λ ⟨hm, hu, hd⟩ ↦
    overlapGoodEnv_of_le G o hg_half
      (fun n hn ↦ by
        simpa [Set.domRestrict, Nat.add_sub_of_le hn] using Set.mem_iInter.mp hu (n - 2 * n₀))
      (fun n hn ↦ by
        simpa [Set.domRestrict, Nat.add_sub_of_le hn] using Set.mem_iInter.mp hd (n - 2 * n₀))
      (fun z hz ↦ Set.mem_iInter.mp hm ⟨z, hz⟩)
  let S_rest : Set ℤ := S_up ∪ S_down
  let B_rest : Set (S_rest → ℕ+) :=
    (fun η : S_rest → ℕ+ ↦ fun x : S_up ↦ η ⟨x.1, Or.inl x.2⟩) ⁻¹' B_up ∩
    (fun η : S_rest → ℕ+ ↦ fun x : S_down ↦ η ⟨x.1, Or.inr x.2⟩) ⁻¹' B_down
  have hmul1 : (envMeasure μ).real (E_mid ∩ (E_up ∩ E_down)) =
      (envMeasure μ).real E_mid * (envMeasure μ).real (E_up ∩ E_down) := by
    rw [show E_up ∩ E_down = S_rest.domRestrict ⁻¹' B_rest from rfl, envMeasure_def]
    have he := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ μ)
      hdisj_mid_rest).measure_inter_preimage_eq_mul B_mid B_rest hm_mid
      ((hm_up.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).inter
        (hm_down.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))
    simpa [E_mid, S_rest, measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal he
  have hmul2 : (envMeasure μ).real (E_up ∩ E_down) =
      (envMeasure μ).real E_up * (envMeasure μ).real E_down := by
    rw [envMeasure_def]
    have he := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ μ)
      hdisj_up_down).measure_inter_preimage_eq_mul B_up B_down hm_up hm_down
    simpa [E_up, E_down, measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal he
  have hpos_mid : 0 < (envMeasure μ).real E_mid := by
    classical let _ : Fintype S_mid := Fintype.ofFinite S_mid
    rw [show E_mid = S_mid.domRestrict ⁻¹' B_mid from rfl,
      ← map_measureReal_apply (Set.measurable_restrict S_mid) hm_mid, envMeasure_def,
      Measure.infinitePi_map_restrict', Measure.infinitePi_eq_pi,
      show B_mid = Set.univ.pi (fun _ : S_mid ↦ {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ : ℕ) : ℝ)}) by
        ext η; simp [B_mid], measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_pos fun _ _ ↦ hsingle_pos
  have htail_lt := hN_tail (2 * n₀) (hn₀_tail.trans (Nat.le_mul_of_pos_left n₀ two_pos))
  have hpos_up : 0 < (envMeasure μ).real E_up := by
    rw [show E_up = ⋂ m : ℕ, (fun Λ : ℤ → ℕ+ ↦ Λ (1 * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
        {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)} by
      ext Λ; simp [E_up, B_up, Set.domRestrict]]
    exact pos_measure_tail_side hsum htail_lt 1
  have hpos_down : 0 < (envMeasure μ).real E_down := by
    rw [show E_down = ⋂ m : ℕ, (fun Λ : ℤ → ℕ+ ↦ Λ ((-1) * ((2 * n₀ + m : ℕ) : ℤ))) ⁻¹'
        {k : ℕ+ | (k : ℝ) ≤ g ((2 * n₀ + m : ℕ) : ℝ)} by
      ext Λ; simp [E_down, B_down, Set.domRestrict]]
    exact pos_measure_tail_side hsum htail_lt (-1)
  exact lt_of_lt_of_le (by rw [hmul1, hmul2]; positivity) (measureReal_mono hsub_good)
end GoodEnvironmentMeasure
/-! ### 3. Subcritical Cone Crossing Bound and Quenched Disconnection Lower Bound -/
section ConeCrossingAndQuenched
/-- Event `D(n₀) = {W^+ ↮ W^-}` of open-cluster disconnection between `overlapUpCone` and
`overlapDownCone`. -/
def overlapConeDisconnEvent {V : Type*} (G : SimpleGraph V) (o : V) (g : ℝ → ℝ) (n₀ : ℕ) :
    Set ((G □ hasse ℤ).edgeSet → Bool) :=
  {ω | ¬ ∃ u ∈ overlapUpCone G o g n₀, ∃ w ∈ overlapDownCone G o g n₀,
    ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}
theorem overlapConeDisconnEvent_def {V : Type*} (G : SimpleGraph V) (o : V) (g : ℝ → ℝ)
    (n₀ : ℕ) : overlapConeDisconnEvent G o g n₀ =
      {ω | ¬ ∃ u ∈ overlapUpCone G o g n₀, ∃ w ∈ overlapDownCone G o g n₀,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := rfl
@[simp, grind =] theorem mem_overlapConeDisconnEvent {V : Type*} {G : SimpleGraph V} {o : V}
    {g : ℝ → ℝ} {n₀ : ℕ} {ω : (G □ hasse ℤ).edgeSet → Bool} :
    ω ∈ overlapConeDisconnEvent G o g n₀ ↔
      ¬ ∃ u ∈ overlapUpCone G o g n₀, ∃ w ∈ overlapDownCone G o g n₀,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w := Iff.rfl
theorem measurableSet_overlapConeDisconnEvent {V : Type*} [Countable V] (G : SimpleGraph V)
    (o : V) (g : ℝ → ℝ) (n₀ : ℕ) : MeasurableSet (overlapConeDisconnEvent G o g n₀) := by
  rw [show overlapConeDisconnEvent G o g n₀ =
      (⋃ (u : V × ℤ) (_ : u ∈ overlapUpCone G o g n₀)
         (w : V × ℤ) (_ : w ∈ overlapDownCone G o g n₀),
        (G □ hasse ℤ).bondConnEvent u w)ᶜ by
    ext ω; simp only [overlapConeDisconnEvent_def, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iUnion, exists_prop, mem_bondConnEvent]]
  exact (MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
      (G □ hasse ℤ).measurableSet_bondConnEvent u w).compl
private instance instLocallyFiniteBoxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [G.LocallyFinite] [H.LocallyFinite] : (G □ H).LocallyFinite := fun _ ↦ inferInstance
/-- Subcritical homogeneous cone-crossing bound `ℙ_p(W^+ ↔ W^-) ≤ 1 / 2` for large `n₀`. -/
theorem exists_homogeneous_cone_crossing_le_half {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {p : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0))
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_div : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n₀ : ℕ, N₁ ≤ n₀ →
      1 / 2 ≤ ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀) := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  obtain ⟨c, hc_pos, hdecay⟩ := exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive
    (G □ hasse ℤ) hconn_prod (hqt.boxProd isQuasiTransitive_hasse_int) (o, 0) hp
  obtain ⟨c_G, hcG_pos, hgrowth⟩ := exists_exp_growth_of_isQuasiTransitive G hqt
  have hdiv2 : Tendsto (fun k : ℕ ↦ g ((2 * k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) atTop (nhds 0) :=
    hg_div.comp (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)
  obtain ⟨N_rate, hN_rate⟩ := eventually_atTop.mp <|
    show ∀ᶠ k : ℕ in atTop, c_G * g ((2 * k : ℕ) : ℝ) ≤ (c / 2) * (k : ℝ) by
      filter_upwards [hdiv2 (Iio_mem_nhds (by positivity : 0 < c / (4 * c_G))),
        eventually_ge_atTop 1] with k hk hk1
      have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hk) hcG_pos
      have hsimp : c_G * (c / (4 * c_G) * ((2 * k : ℕ) : ℝ)) = (c / 2) * (k : ℝ) := by
        push_cast; field_simp [hcG_pos.ne']; ring
      linarith
  let r : ℝ := Real.exp (-(c / 2))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend_r : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, r ^ (N + j)) atTop (nhds 0) := by
    simpa only [Nat.add_comm] using _root_.tendsto_sum_nat_add (fun k : ℕ ↦ r ^ k)
  obtain ⟨N_geom, hN_geom⟩ := eventually_atTop.mp
    (htend_r (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max 1 (max N_rate N_geom), le_max_left _ _, fun n₀ hn₀ ↦ ?_⟩
  have hn₀_rate : N_rate ≤ n₀ := ((le_max_left _ _).trans (le_max_right 1 _)).trans hn₀
  have hn₀_geom : N_geom ≤ n₀ := ((le_max_right _ _).trans (le_max_right 1 _)).trans hn₀
  suffices hcompl :
      ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀)ᶜ ≤ 1 / 2 by
    linarith [probReal_add_probReal_compl (μ := (G □ hasse ℤ).bondMeasure p)
      (measurableSet_overlapConeDisconnEvent G o g n₀)]
  let pairLayer : ℕ × ℕ → Set ((G □ hasse ℤ).edgeSet → Bool) := fun ⟨j₁, j₂⟩ ↦
    ⋃ (u ∈ overlapLayerUp G o g (n₀ + j₁)) (w ∈ overlapLayerDown G o g (n₀ + j₂)),
      (G □ hasse ℤ).bondConnEvent u w
  have hcompl_sub : (overlapConeDisconnEvent G o g n₀)ᶜ ⊆ ⋃ q : ℕ × ℕ, pairLayer q := by
    intro ω hω; simp only [Set.mem_compl_iff, mem_overlapConeDisconnEvent, not_not] at hω
    obtain ⟨u, hu, w, hw, hr⟩ := hω
    rw [overlapUpCone_eq_biUnion_overlapLayerUp G o hg_mono n₀] at hu
    rw [overlapDownCone_eq_biUnion_overlapLayerDown G o hg_mono n₀] at hw
    simp only [Set.mem_iUnion, Set.mem_Ici] at hu hw
    obtain ⟨k₁, hk₁, huL⟩ := hu; obtain ⟨k₂, hk₂, hwL⟩ := hw
    refine Set.mem_iUnion.mpr ⟨(k₁ - n₀, k₂ - n₀), ?_⟩
    simp only [pairLayer, Nat.add_sub_of_le hk₁, Nat.add_sub_of_le hk₂, Set.mem_iUnion]
    exact ⟨u, huL, w, hwL, hr⟩
  have hpair_bound : ∀ j₁ j₂ : ℕ,
      ((G □ hasse ℤ).bondMeasure p).real (pairLayer (j₁, j₂)) ≤
        r ^ (n₀ + j₁) * r ^ (n₀ + j₂) := fun j₁ j₂ ↦ by
    classical
    let k₁ := n₀ + j₁; let k₂ := n₀ + j₂
    have hfin₁ : (overlapLayerUp G o g k₁).Finite :=
      (finite_realMetricBall G o _).prod (Set.finite_singleton _)
    have hfin₂ : (overlapLayerDown G o g k₂).Finite :=
      (finite_realMetricBall G o _).prod (Set.finite_singleton _)
    let F₁ : Finset (V × ℤ) := hfin₁.toFinset; let F₂ : Finset (V × ℤ) := hfin₂.toFinset
    have hncard_slice : ∀ (z : ℤ) (rad : ℝ) (hf : (realMetricBall G o rad ×ˢ {z}).Finite),
        0 ≤ rad → (hf.toFinset.card : ℝ) ≤ Real.exp (c_G * rad) := fun z rad hf hrad ↦ by
      have heq_s :
          realMetricBall G o rad ×ˢ {z} = (fun v : V ↦ (v, z)) '' realMetricBall G o rad := by
        ext ⟨v, y⟩; simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨hv, hy⟩ ↦ ⟨v, hv, rfl, hy.symm⟩, fun ⟨w, hw, hwv, hy⟩ ↦ ⟨hwv ▸ hw, hy.symm⟩⟩
      rw [← Set.ncard_eq_toFinset_card _ hf, heq_s,
        Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
      exact hgrowth o rad hrad
    have hpt : ∀ u ∈ F₁, ∀ w ∈ F₂,
        ((G □ hasse ℤ).bondMeasure p).real ((G □ hasse ℤ).bondConnEvent u w) ≤
          Real.exp (-c * ((k₁ : ℝ) + (k₂ : ℝ))) := fun ⟨u₁, z₁⟩ hu ⟨w₁, z₂⟩ hw ↦ by
      obtain ⟨_, rfl⟩ := (mem_overlapLayerUp G o g).mp (hfin₁.mem_toFinset.mp hu)
      obtain ⟨_, rfl⟩ := (mem_overlapLayerDown G o g).mp (hfin₂.mem_toFinset.mp hw)
      have hedist : ((k₁ + k₂ : ℕ) : ℕ∞) ≤ (G □ hasse ℤ).edist (u₁, (k₁ : ℤ)) (w₁, -(k₂ : ℤ)) := by
        have hv := verticalProd_edist_ge_vertical_dist G u₁ w₁ (k₁ : ℤ) (-(k₂ : ℤ))
        rwa [show ((k₁ : ℤ) - -(k₂ : ℤ)).natAbs = k₁ + k₂ by omega] at hv
      rw [← (hconn_prod _ _).coe_dist_eq_edist, Nat.cast_le] at hedist
      have hdist_r :
          (k₁ : ℝ) + (k₂ : ℝ) ≤ ((G □ hasse ℤ).dist (u₁, (k₁ : ℤ)) (w₁, -(k₂ : ℤ)) : ℝ) := by
        exact_mod_cast hedist
      rw [← bondTwoPoint_def]; exact (hdecay _ _).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hsum_le : ((G □ hasse ℤ).bondMeasure p).real (pairLayer (j₁, j₂)) ≤
        ∑ u ∈ F₁, ∑ w ∈ F₂, Real.exp (-c * ((k₁ : ℝ) + (k₂ : ℝ))) := by
      rw [show pairLayer (j₁, j₂) = ⋃ u ∈ F₁, ⋃ w ∈ F₂, (G □ hasse ℤ).bondConnEvent u w by
        ext ω; simp [pairLayer, k₁, k₂, F₁, F₂]]
      exact (measureReal_biUnion_finset_le F₁ _).trans (Finset.sum_le_sum fun u hu ↦
        (measureReal_biUnion_finset_le F₂ _).trans (Finset.sum_le_sum fun w hw ↦ hpt u hu w hw))
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hr₁ := hN_rate k₁ (hn₀_rate.trans (Nat.le_add_right n₀ j₁))
    have hr₂ := hN_rate k₂ (hn₀_rate.trans (Nat.le_add_right n₀ j₂))
    have hncard₁ : (F₁.card : ℝ) ≤ Real.exp (c_G * g ((2 * k₁ : ℕ) : ℝ)) :=
      hncard_slice (k₁ : ℤ) _ hfin₁ (hg_nn _)
    have hncard₂ : (F₂.card : ℝ) ≤ Real.exp (c_G * g ((2 * k₂ : ℕ) : ℝ)) :=
      hncard_slice (-(k₂ : ℤ)) _ hfin₂ (hg_nn _)
    calc ((G □ hasse ℤ).bondMeasure p).real (pairLayer (j₁, j₂))
        ≤ (F₁.card : ℝ) * ((F₂.card : ℝ) * Real.exp (-c * ((k₁ : ℝ) + (k₂ : ℝ)))) := hsum_le
      _ ≤ Real.exp (c_G * g ((2 * k₁ : ℕ) : ℝ)) *
            (Real.exp (c_G * g ((2 * k₂ : ℕ) : ℝ)) * Real.exp (-c * ((k₁ : ℝ) + (k₂ : ℝ)))) := by
          gcongr
      _ = Real.exp (c_G * g ((2 * k₁ : ℕ) : ℝ) + c_G * g ((2 * k₂ : ℕ) : ℝ) +
            (-c * ((k₁ : ℝ) + (k₂ : ℝ)))) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(c / 2) * (k₁ : ℝ) + (-(c / 2) * (k₂ : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = r ^ k₁ * r ^ k₂ := by
          rw [Real.exp_add]
          congr 1 <;> [change Real.exp (-(c / 2) * (k₁ : ℝ)) = (Real.exp (-(c / 2))) ^ k₁;
            change Real.exp (-(c / 2) * (k₂ : ℝ)) = (Real.exp (-(c / 2))) ^ k₂] <;>
            rw [← Real.exp_nat_mul] <;> ring_nf
  have hsum_r_norm : Summable (fun j : ℕ ↦ ‖r ^ (n₀ + j)‖) := by
    rw [show (fun j : ℕ ↦ ‖r ^ (n₀ + j)‖) = fun j : ℕ ↦ r ^ (n₀ + j) from
      funext fun _ ↦ Real.norm_of_nonneg (pow_nonneg hr_nn _)]
    exact (summable_geometric_of_lt_one hr_nn hr_lt1).comp_injective (add_right_injective n₀)
  have hsum_prod : Summable (fun q : ℕ × ℕ ↦ r ^ (n₀ + q.1) * r ^ (n₀ + q.2)) :=
    summable_mul_of_summable_norm hsum_r_norm hsum_r_norm
  have hsum_pair : Summable (fun q : ℕ × ℕ ↦ ((G □ hasse ℤ).bondMeasure p).real (pairLayer q)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun ⟨j₁, j₂⟩ ↦ hpair_bound j₁ j₂)
      hsum_prod
  have hunion_le : ((G □ hasse ℤ).bondMeasure p).real (⋃ q : ℕ × ℕ, pairLayer q) ≤
      ∑' q : ℕ × ℕ, ((G □ hasse ℤ).bondMeasure p).real (pairLayer q) := by
    have hto := ENNReal.toReal_mono
      ((tsum_measure_ne_top_iff_summable_measureReal pairLayer).mpr hsum_pair)
      (measure_iUnion_le pairLayer)
    rwa [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _] at hto
  have htail_r : (∑' j : ℕ, r ^ (n₀ + j)) < 1 / 2 := hN_geom n₀ hn₀_geom
  calc ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀)ᶜ
      ≤ ((G □ hasse ℤ).bondMeasure p).real (⋃ q : ℕ × ℕ, pairLayer q) :=
        measureReal_mono hcompl_sub
    _ ≤ ∑' q : ℕ × ℕ, ((G □ hasse ℤ).bondMeasure p).real (pairLayer q) := hunion_le
    _ ≤ ∑' q : ℕ × ℕ, r ^ (n₀ + q.1) * r ^ (n₀ + q.2) :=
        hsum_pair.tsum_le_tsum (fun ⟨j₁, j₂⟩ ↦ hpair_bound j₁ j₂) hsum_prod
    _ = (∑' j : ℕ, r ^ (n₀ + j)) * (∑' j : ℕ, r ^ (n₀ + j)) :=
        (tsum_mul_tsum_of_summable_norm hsum_r_norm hsum_r_norm).symm
    _ ≤ (1 / 2) * (1 / 2) := mul_le_mul htail_r.le htail_r.le
        (tsum_nonneg fun _ ↦ pow_nonneg hr_nn _) (by norm_num)
    _ ≤ 1 / 2 := by norm_num
/-- **Quenched disconnection lower bound**:
when `1 ≤ n₀`, `Λ ∈ overlapGoodEnv G o g n₀`, and `ℙ_p(D(n₀)) ≥ 1 / 2`,
the quenched probability `ℙ_{p,q}^Λ(D(n₀))` is bounded below by the environment-independent
constant `(1 / 2) * (1 - max p q) ^ c(G, n₀)`. -/
theorem quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (o : V) {g : ℝ → ℝ} (hg_mono : Monotone g)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {p q : unitInterval}
    (hcone : 1 / 2 ≤ ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀)) :
    let B : Set (V × ℤ) := realMetricBall G o (g ((2 * n₀ : ℕ) : ℝ)) ×ˢ
      {z : ℤ | -(n₀ : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (n₀ : ℝ)}
    let E_B : Set (G □ hasse ℤ).edgeSet := {e | ∃ x ∈ e.1, x ∈ B}
    ∀ {Λ : ℤ → ℕ+}, Λ ∈ overlapGoodEnv G o g n₀ →
      (1 / 2 : ℝ) * (1 - max (p : ℝ) (q : ℝ)) ^ E_B.ncard ≤
        (inhomBondMeasure (G □ hasse ℤ) (overlapRegion G o Λ) p q).real
          (overlapConeDisconnEvent G o g n₀) := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  intro B E_B Λ hΛ
  let M_rad : ℝ := max (g ((2 * n₀ : ℕ) : ℝ)) (n₀ : ℝ)
  have hM_right : (n₀ : ℝ) ≤ M_rad := le_max_right _ _
  have hB_sub : B ⊆ box G o 0 M_rad := fun ⟨v, z⟩ ⟨hv, hz1, hz2⟩ ↦
    ⟨realMetricBall_mono G (le_max_left _ _) hv,
      by simp only [Int.cast_zero, zero_sub, neg_le]; linarith,
      by simp only [Int.cast_zero, zero_add]; linarith⟩
  have hEB_fin : E_B.Finite :=
    (finite_incidentEdges_of_finite (G □ hasse ℤ) (finite_box G o 0 _ |>.subset hB_sub)).preimage
      Subtype.val_injective.injOn |>.subset fun e ⟨x, hxe, hxB⟩ ↦ ⟨e.2, x, hxe, hxB⟩
  have hF_ge := inhomBondMeasure_real_closed_set_ge (G □ hasse ℤ) (overlapRegion G o Λ) p q hEB_fin
  have hDF_ge := inhomBondMeasure_real_disconn_inter_closed_ge (G □ hasse ℤ)
    (overlapRegion_subset_of_mem_overlapGoodEnv G o hg_mono hΛ)
    (disjoint_overlapUpCone_overlapDownCone G o g hn₀)
    (not_adj_overlapUpCone_overlapDownCone G o g hn₀) p q
  calc (1 / 2 : ℝ) * (1 - max (p : ℝ) (q : ℝ)) ^ E_B.ncard
      ≤ ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀) *
          (inhomBondMeasure (G □ hasse ℤ) (overlapRegion G o Λ) p q).real
            {ω | ∀ e ∈ E_B, ω e = false} :=
        mul_le_mul hcone hF_ge
          (pow_nonneg (sub_nonneg.mpr (max_le p.2.2 q.2.2)) _) measureReal_nonneg
    _ = (inhomBondMeasure (G □ hasse ℤ) (overlapRegion G o Λ) p q).real
          {ω | ∀ e ∈ E_B, ω e = false} *
        ((G □ hasse ℤ).bondMeasure p).real (overlapConeDisconnEvent G o g n₀) := mul_comm _ _
    _ ≤ (inhomBondMeasure (G □ hasse ℤ) (overlapRegion G o Λ) p q).real
          (overlapConeDisconnEvent G o g n₀) :=
        hDF_ge.trans (measureReal_mono Set.inter_subset_left)
/-- Counterexample to the claim `R^± ⊆ W^±` for `Λ ∈ overlapGoodEnv` (`main.tex` lines
603–610): on `G = hasse ℤ` with `o = 0`, `g(x) = 1 + Real.sqrt (max x 0) / 2`,
`n₀ = 4`, and `Λ ≡ 1 ∈ overlapGoodEnv`, `(0, 3) ∈ B(4, X_4) \ W^+` and
`(0, -3) ∈ B(-4, X_{-4}) \ W^-`. -/
theorem not_overlapTail_from_n0_subset_overlapUpCone :
    ¬ ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (_ : G.Connected)
      (_ : G.IsQuasiTransitive) (o : V) (g : ℝ → ℝ) (n₀ : ℕ) (Λ : ℤ → ℕ+),
      1 ≤ n₀ → Monotone g → (∀ x : ℝ, 0 ≤ g x) → Tendsto g atTop atTop →
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0) →
      Λ ∈ overlapGoodEnv G o g n₀ →
      (⋃ n ∈ Set.Ici n₀, overlapBox G o Λ (n : ℤ)) ⊆ overlapUpCone G o g n₀ ∨
      (⋃ n ∈ Set.Ici n₀, overlapBox G o Λ (-(n : ℤ))) ⊆ overlapDownCone G o g n₀ := by
  intro hall
  let g : ℝ → ℝ := fun x ↦ 1 + Real.sqrt (max x 0) / 2
  have hg_mono : Monotone g := fun _ _ h ↦
    add_le_add le_rfl (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (max_le_max_right 0 h))
      zero_le_two)
  have hg_one : ∀ x : ℝ, 1 ≤ g x := fun x ↦
    le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) zero_le_two)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ zero_le_one.trans (hg_one x)
  have hg_tend : Tendsto g atTop atTop :=
    tendsto_const_nhds.add_atTop ((Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun x ↦ le_max_left x 0) tendsto_id)).atTop_div_const (by norm_num))
  have hg_div : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 2 / (n : ℝ)) atTop (nhds 0) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          Real.sqrt (n : ℝ) / 2 / (n : ℝ) = (2 * Real.sqrt (n : ℝ))⁻¹ :=
        eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp; rw [Real.sq_sqrt hn0.le]⟩
      have ht' : Tendsto (fun n : ℕ ↦ (2 * Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (by norm_num))
      exact ht'.congr' (hev.mono fun _ h ↦ h.symm)
    simpa [g, add_div, max_eq_left (Nat.cast_nonneg _)] using h1.add h2
  let Λ : ℤ → ℕ+ := fun _ ↦ 1
  have hg_half : ∀ n : ℕ, 4 ≤ n → g n ≤ (n : ℝ) / 2 := fun n hn ↦ by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 :=
      Real.sqrt_le_left (by positivity) |>.mpr (by nlinarith)
    dsimp only [g]; rw [max_eq_left (Nat.cast_nonneg _)]; linarith
  have hΛ : Λ ∈ overlapGoodEnv (hasse ℤ) 0 g 4 :=
    overlapGoodEnv_of_le (hasse ℤ) 0 hg_half (fun _ _ ↦ by simpa [Λ] using hg_one _)
      (fun _ _ ↦ by simpa [Λ] using hg_one _) (fun _ _ ↦ by simpa [Λ] using hg_one _)
  rcases hall (hasse ℤ) connected_hasse_int isQuasiTransitive_hasse_int
      0 g 4 Λ (by decide) hg_mono hg_nn hg_tend hg_div hΛ with hsub_up | hsub_dn
  · have h03 : ((0 : ℤ), (3 : ℤ)) ∈
        ⋃ n ∈ Set.Ici (4 : ℕ), overlapBox (hasse ℤ) 0 Λ (n : ℤ) := by
      refine Set.mem_biUnion (show 4 ∈ Set.Ici (4 : ℕ) by decide) ?_
      rw [mem_overlapBox]
      exact ⟨(hasse ℤ).self_mem_metricBall 0 1, by simp [Λ], by simp [Λ]⟩
    have h03_up := snd_ge_of_mem_overlapUpCone (hasse ℤ) 0 g 4 (hsub_up h03)
    omega
  · have h03 : ((0 : ℤ), (-3 : ℤ)) ∈
        ⋃ n ∈ Set.Ici (4 : ℕ), overlapBox (hasse ℤ) 0 Λ (-(n : ℤ)) := by
      refine Set.mem_biUnion (show 4 ∈ Set.Ici (4 : ℕ) by decide) ?_
      rw [mem_overlapBox]
      exact ⟨(hasse ℤ).self_mem_metricBall 0 1, by simp [Λ], by simp [Λ]⟩
    have h03_dn := snd_le_neg_of_mem_overlapDownCone (hasse ℤ) 0 g 4 (hsub_dn h03)
    omega
end ConeCrossingAndQuenched
end Papers.arxiv_2406_08614
