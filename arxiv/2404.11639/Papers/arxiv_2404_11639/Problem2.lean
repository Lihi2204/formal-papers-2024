module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11639.Problem2Support

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimum Number of Rectangular-Prism Beams in a Divided Cube

We formalize the second problem and its complete solution from Béla Bajnok's report on the 49th
Annual United States of America Mathematical Olympiad (`arXiv:2404.11639v1`) in Lean with standard
axioms.

Given an $n \times n \times n$ cube $[0, n]^3 \subset \mathbb{R}^3$ whose six boundary faces are
subdivided into $n \times n$ grids of unit squares, a *placed beam* is a $1 \times 1 \times n$
rectangular prism inside the cube whose two $1 \times 1$ end-faces coincide with aligned unit cells
on opposite faces of the cube. A finite collection of beams is *valid* if no two beams have
intersecting three-dimensional interiors and the two-dimensional relative interior of each of the
four $1 \times n$ lateral faces of every beam touches either a face of the cube or a face interior
of another beam in the collection. We prove that for every positive even integer $n$, the minimum
positive number of beams in a valid configuration is $3n/2$, yielding $3030$ for $n = 2020$.

## Main declarations

* `Papers.arxiv_2404_11639.bajnokBeamConfig`,
  `Papers.arxiv_2404_11639.isValidBeamConfig_bajnokBeamConfig`,
  `Papers.arxiv_2404_11639.card_bajnokBeamConfig`: explicit valid configuration of $3n/2$
  beams for positive even $n$.
* `Papers.arxiv_2404_11639.axisBeams`, `Papers.arxiv_2404_11639.card_eq_sum_axisBeams`,
  `Papers.arxiv_2404_11639.card_beamX_eq_sq_of_only_x`,
  `Papers.arxiv_2404_11639.le_card_horizontal_of_nonempty`: decomposition $|C| = N_x + N_y +
  N_z$, single-type saturation $N_x = n^2$ when $N_y = N_z = 0$, and horizontal-beam bound
  $N_x + N_y \ge n$.
* `Papers.arxiv_2404_11639.three_mul_le_two_mul_card_of_isValidBeamConfig`,
  `Papers.arxiv_2404_11639.three_mul_div_two_le_card_of_isValidBeamConfig`,
  `Papers.arxiv_2404_11639.isLeast_validBeamConfig_card`,
  `Papers.arxiv_2404_11639.isLeast_validBeamConfig_card_2020`: the $3n/2$ lower bound, the sharp
  minimum theorem for all positive even $n$, and the specialization $3030$ for $n = 2020$.

## Source correspondence

* Problem statement and solution: `USAMO2020toMathMag.tex`,
  lines 82–121 (`arXiv:2404.11639v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11639

/-! ### Explicit valid configuration of $3n/2$ beams for even $n > 0$ -/

/-- The explicit alternating configuration of $3n/2$ beams in `cubeSolid n` for positive even $n$:
$$B_x(1,1), B_x(3,3), \dots, B_x(n-1, n-1),$$
$$B_y(1,n), B_y(3, n-2), \dots, B_y(n-1, 2),$$
$$B_z(2,2), B_z(4,4), \dots, B_z(n,n).$$ -/
noncomputable def bajnokBeamConfig (n : ℕ) : Finset (Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact ((Finset.Icc 1 (n / 2)).image fun k ↦ beamX n (2 * k - 1) (2 * k - 1)) ∪
    ((Finset.Icc 1 (n / 2)).image fun k ↦ beamY n (2 * k - 1) (n + 2 - 2 * k)) ∪
    ((Finset.Icc 1 (n / 2)).image fun k ↦ beamZ n (2 * k) (2 * k))

theorem bajnokBeamConfig_def (n : ℕ) :
    bajnokBeamConfig n =
      by
        classical
        exact ((Finset.Icc 1 (n / 2)).image fun k ↦ beamX n (2 * k - 1) (2 * k - 1)) ∪
          ((Finset.Icc 1 (n / 2)).image fun k ↦ beamY n (2 * k - 1) (n + 2 - 2 * k)) ∪
          ((Finset.Icc 1 (n / 2)).image fun k ↦ beamZ n (2 * k) (2 * k)) := by
  rfl

@[simp, grind =]
theorem mem_bajnokBeamConfig_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin 3))} :
    B ∈ bajnokBeamConfig n ↔
      (∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧ B = beamX n (2 * k - 1) (2 * k - 1)) ∨
      (∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧ B = beamY n (2 * k - 1) (n + 2 - 2 * k)) ∨
      (∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧ B = beamZ n (2 * k) (2 * k)) := by
  classical
  simp only [bajnokBeamConfig, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_) <;>
    exact ⟨fun ⟨k, ⟨hk1, hk2⟩, hB⟩ ↦ ⟨k, hk1, hk2, hB.symm⟩,
      fun ⟨k, hk1, hk2, hB⟩ ↦ ⟨k, ⟨hk1, hk2⟩, hB.symm⟩⟩

/-- For positive even $n$, `bajnokBeamConfig n` has cardinality $3n/2$. -/
theorem card_bajnokBeamConfig {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (bajnokBeamConfig n).card = 3 * n / 2 := by
  classical
  obtain ⟨m, rfl⟩ := heven
  have hn2 : 2 ≤ m + m := by omega
  let S := Finset.Icc 1 ((m + m) / 2)
  let fx := fun k ↦ beamAxis (m + m) 0 (2 * k - 1) (2 * k - 1)
  let fy := fun k ↦ beamAxis (m + m) 1 (2 * k - 1) (m + m + 2 - 2 * k)
  let fz := fun k ↦ beamAxis (m + m) 2 (2 * k) (2 * k)
  have hcfg : bajnokBeamConfig (m + m) = S.image fx ∪ S.image fy ∪ S.image fz := by
    simp [bajnokBeamConfig, S, fx, fy, fz]
  have hb : ∀ k ∈ S, 1 ≤ 2 * k - 1 ∧ 2 * k - 1 ≤ m + m ∧ 1 ≤ 2 * k ∧ 2 * k ≤ m + m ∧
      1 ≤ m + m + 2 - 2 * k ∧ m + m + 2 - 2 * k ≤ m + m := by
    intro k hk; rw [Finset.mem_Icc] at hk; omega
  have hdisj_xy : Disjoint (S.image fx) (S.image fy) := by
    rw [Finset.disjoint_left]; intro B hx hy
    rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨ky, hky, heq⟩
    obtain ⟨x1, x2, _, _, _, _⟩ := hb kx hkx
    obtain ⟨y1, y2, _, _, y5, y6⟩ := hb ky hky
    exact absurd (beamAxis_injective_of_two_le hn2 y1 y2 y5 y6 x1 x2 x1 x2 heq).1 (by decide)
  have hdisj_xyz : Disjoint (S.image fx ∪ S.image fy) (S.image fz) := by
    rw [Finset.disjoint_left]; intro B hxy hz
    rcases Finset.mem_image.mp hz with ⟨kz, hkz, rfl⟩
    obtain ⟨_, _, z3, z4, _, _⟩ := hb kz hkz
    rcases Finset.mem_union.mp hxy with hx | hy
    · rcases Finset.mem_image.mp hx with ⟨kx, hkx, heq⟩
      obtain ⟨x1, x2, _, _, _, _⟩ := hb kx hkx
      exact absurd (beamAxis_injective_of_two_le hn2 x1 x2 x1 x2 z3 z4 z3 z4 heq).1 (by decide)
    · rcases Finset.mem_image.mp hy with ⟨ky, hky, heq⟩
      obtain ⟨y1, y2, _, _, y5, y6⟩ := hb ky hky
      exact absurd (beamAxis_injective_of_two_le hn2 y1 y2 y5 y6 z3 z4 z3 z4 heq).1 (by decide)
  rw [hcfg, Finset.card_union_of_disjoint hdisj_xyz, Finset.card_union_of_disjoint hdisj_xy,
    Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · simp only [S, Nat.card_Icc]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨_, _, b3, b4, _, _⟩ := hb k₁ hk₁; obtain ⟨_, _, c3, c4, _, _⟩ := hb k₂ hk₂
    have := (beamAxis_injective_of_two_le hn2 b3 b4 b3 b4 c3 c4 c3 c4 heq).2.1; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨b1, b2, _, _, b5, b6⟩ := hb k₁ hk₁; obtain ⟨c1, c2, _, _, c5, c6⟩ := hb k₂ hk₂
    have := (beamAxis_injective_of_two_le hn2 b1 b2 b5 b6 c1 c2 c5 c6 heq).2.1
    have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨b1, b2, _, _, _, _⟩ := hb k₁ hk₁; obtain ⟨c1, c2, _, _, _, _⟩ := hb k₂ hk₂
    have := (beamAxis_injective_of_two_le hn2 b1 b2 b1 b2 c1 c2 c1 c2 heq).2.1
    have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega

private lemma ne_of_mem_Ioo_unit {a b : ℕ} {t : ℝ}
    (ha : t ∈ Set.Ioo ((a : ℝ) - 1) a) (hb : t ∈ Set.Ioo ((b : ℝ) - 1) b) : a = b := by
  have h1 : a < b + 1 := by exact_mod_cast (by linarith [ha.1, hb.2] : (a : ℝ) < b + 1)
  have h2 : b < a + 1 := by exact_mod_cast (by linarith [hb.1, ha.2] : (b : ℝ) < a + 1)
  omega

private lemma bajnok_pairwise_disjoint_interiors {n : ℕ} (heven : Even n) :
    (bajnokBeamConfig n : Set (Set (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun B₁ B₂ ↦ Disjoint (interior B₁) (interior B₂)) := by
  obtain ⟨m, rfl⟩ := heven
  intro B₁ h₁ B₂ h₂ hne
  rw [Finset.mem_coe, mem_bajnokBeamConfig_iff] at h₁ h₂
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  rcases h₁ with ⟨k₁, hk₁1, _, rfl⟩ | ⟨k₁, hk₁1, _, rfl⟩ | ⟨k₁, hk₁1, _, rfl⟩ <;>
  rcases h₂ with ⟨k₂, hk₂1, _, rfl⟩ | ⟨k₂, hk₂1, _, rfl⟩ | ⟨k₂, hk₂1, _, rfl⟩
  · rw [interior_beamX, Set.mem_ofPred_eq] at hp₁ hp₂
    have := ne_of_mem_Ioo_unit hp₁.2.1 hp₂.2.1
    have hk : k₁ = k₂ := by omega
    subst hk; exact hne rfl
  · rw [interior_beamX, Set.mem_ofPred_eq] at hp₁; rw [interior_beamY, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.2.2 hp₂.2.2; omega
  · rw [interior_beamX, Set.mem_ofPred_eq] at hp₁; rw [interior_beamZ, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.2.1 hp₂.2.1; omega
  · rw [interior_beamY, Set.mem_ofPred_eq] at hp₁; rw [interior_beamX, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.2.2 hp₂.2.2; omega
  · rw [interior_beamY, Set.mem_ofPred_eq] at hp₁ hp₂
    have := ne_of_mem_Ioo_unit hp₁.1 hp₂.1
    have hk : k₁ = k₂ := by omega
    subst hk; exact hne rfl
  · rw [interior_beamY, Set.mem_ofPred_eq] at hp₁; rw [interior_beamZ, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.1 hp₂.1; omega
  · rw [interior_beamZ, Set.mem_ofPred_eq] at hp₁; rw [interior_beamX, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.2.1 hp₂.2.1; omega
  · rw [interior_beamZ, Set.mem_ofPred_eq] at hp₁; rw [interior_beamY, Set.mem_ofPred_eq] at hp₂
    have := ne_of_mem_Ioo_unit hp₁.1 hp₂.1; omega
  · rw [interior_beamZ, Set.mem_ofPred_eq] at hp₁ hp₂
    have := ne_of_mem_Ioo_unit hp₁.1 hp₂.1
    have hk : k₁ = k₂ := by omega
    subst hk; exact hne rfl

private def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

private lemma bajnok_touch_x_y {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamY n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) n) (hy : y ∈ Set.Ioo ((a₁ : ℝ) - 1) a₁)
    (hy' : y ∈ Set.Ioo (0 : ℝ) n) (hx' : x ∈ Set.Ioo ((a₂ : ℝ) - 1) a₂)
    (hz₁ : z = if u₁ then (b₁ : ℝ) else (b₁ : ℝ) - 1)
    (hz₂ : z = if u₂ then (b₂ : ℝ) else (b₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 0 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 0 a₁ b₁ 1 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 1 a₂ b₂, by rw [beamAxis_one]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 1 a₂ b₂ 1 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 1 ha₂ ha₂' hb₂ hb₂').mpr ⟨1, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hx, hy, hz₁⟩
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hy', hx', hz₂⟩

private lemma bajnok_touch_x_z {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamZ n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) n) (hz : z ∈ Set.Ioo ((b₁ : ℝ) - 1) b₁)
    (hz' : z ∈ Set.Ioo (0 : ℝ) n) (hx' : x ∈ Set.Ioo ((a₂ : ℝ) - 1) a₂)
    (hy₁ : y = if u₁ then (a₁ : ℝ) else (a₁ : ℝ) - 1)
    (hy₂ : y = if u₂ then (b₂ : ℝ) else (b₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 0 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 0 a₁ b₁ 0 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 2 a₂ b₂, by rw [beamAxis_two]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 2 a₂ b₂ 1 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 2 ha₂ ha₂' hb₂ hb₂').mpr ⟨1, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hx, hy₁, hz⟩
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hz', hx', hy₂⟩

private lemma bajnok_touch_y_z {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamZ n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) n) (hz : z ∈ Set.Ioo ((b₁ : ℝ) - 1) b₁)
    (hz' : z ∈ Set.Ioo (0 : ℝ) n) (hy' : y ∈ Set.Ioo ((b₂ : ℝ) - 1) b₂)
    (hx₁ : x = if u₁ then (a₁ : ℝ) else (a₁ : ℝ) - 1)
    (hx₂ : x = if u₂ then (a₂ : ℝ) else (a₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 1 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 1 a₁ b₁ 0 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 2 a₂ b₂, by rw [beamAxis_two]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 2 a₂ b₂ 0 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 2 ha₂ ha₂' hb₂ hb₂').mpr ⟨0, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hy, hx₁, hz⟩
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hz', hx₂, hy'⟩

private lemma bajnok_touch_y_x {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamX n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) n) (hx : x ∈ Set.Ioo ((a₁ : ℝ) - 1) a₁)
    (hx' : x ∈ Set.Ioo (0 : ℝ) n) (hy' : y ∈ Set.Ioo ((a₂ : ℝ) - 1) a₂)
    (hz₁ : z = if u₁ then (b₁ : ℝ) else (b₁ : ℝ) - 1)
    (hz₂ : z = if u₂ then (b₂ : ℝ) else (b₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 1 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 1 a₁ b₁ 1 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 0 a₂ b₂, by rw [beamAxis_zero]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 0 a₂ b₂ 1 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 0 ha₂ ha₂' hb₂ hb₂').mpr ⟨1, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hy, hx, hz₁⟩
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hx', hy', hz₂⟩

private lemma bajnok_touch_z_y {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamY n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) n) (hy : y ∈ Set.Ioo ((b₁ : ℝ) - 1) b₁)
    (hy' : y ∈ Set.Ioo (0 : ℝ) n) (hz' : z ∈ Set.Ioo ((b₂ : ℝ) - 1) b₂)
    (hx₁ : x = if u₁ then (a₁ : ℝ) else (a₁ : ℝ) - 1)
    (hx₂ : x = if u₂ then (a₂ : ℝ) else (a₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 2 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 2 a₁ b₁ 0 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 1 a₂ b₂, by rw [beamAxis_one]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 1 a₂ b₂ 0 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 1 ha₂ ha₂' hb₂ hb₂').mpr ⟨0, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hz, hx₁, hy⟩
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hy', hx₂, hz'⟩

private lemma bajnok_touch_z_x {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (u₁ u₂ : Bool) (hmem : beamX n a₂ b₂ ∈ bajnokBeamConfig n)
    (x y z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) n) (hx : x ∈ Set.Ioo ((a₁ : ℝ) - 1) a₁)
    (hx' : x ∈ Set.Ioo (0 : ℝ) n) (hz' : z ∈ Set.Ioo ((b₂ : ℝ) - 1) b₂)
    (hy₁ : y = if u₁ then (b₁ : ℝ) else (b₁ : ℝ) - 1)
    (hy₂ : y = if u₂ then (a₂ : ℝ) else (a₂ : ℝ) - 1) :
    ∃ B' ∈ bajnokBeamConfig n, B' ≠ beamAxis n 2 a₁ b₁ ∧
      ∃ U' ∈ lateralFaceInteriors n B',
        (axisLateralFaceInterior n 2 a₁ b₁ 1 u₁ ∩ U').Nonempty := by
  refine ⟨beamAxis n 0 a₂ b₂, by rw [beamAxis_zero]; exact hmem, fun heq ↦ ?_,
    axisLateralFaceInterior n 0 a₂ b₂ 0 u₂,
    (mem_lateralFaceInteriors_beamAxis_iff hn 0 ha₂ ha₂' hb₂ hb₂').mpr ⟨0, u₂, rfl⟩,
    ⟨vec3 x y z, ?_, ?_⟩⟩
  · exact absurd (beamAxis_injective_of_two_le hn ha₂ ha₂' hb₂ hb₂' ha₁ ha₁' hb₁ hb₁' heq).1
      (by decide)
  · rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq]; exact ⟨hz, hx, hy₁⟩
  · rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq]; exact ⟨hx', hy₂, hz'⟩

private lemma axisLateralFaceInterior_subset_cubeFace {n a b : ℕ} (i : Fin 3)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
    (k : Fin 2) (upper side : Bool)
    (heq : (if k = 0 then (if upper then (a : ℝ) else (a : ℝ) - 1)
      else (if upper then (b : ℝ) else (b : ℝ) - 1)) = if side then (n : ℝ) else 0) :
    axisLateralFaceInterior n i a b k upper ⊆ cubeFace n (i.succAbove k) side := by
  intro p hp
  rw [mem_cubeFace_iff]
  refine ⟨axisLateralFaceInterior_subset_cubeSolid i ha₁ ha₂ hb₁ hb₂ k upper hp, ?_⟩
  fin_cases k
  · change p ∈ axisLateralFaceInterior n i a b 0 upper at hp
    rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp
    exact hp.2.1.trans (by simpa using heq)
  · change p ∈ axisLateralFaceInterior n i a b 1 upper at hp
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp
    exact hp.2.2.trans (by simpa using heq)

/-- For every positive even integer $n$, `bajnokBeamConfig n` is a valid beam configuration in
`cubeSolid n`. -/
theorem isValidBeamConfig_bajnokBeamConfig {n : ℕ} (hn : 0 < n) (heven : Even n) :
    IsValidBeamConfig n (bajnokBeamConfig n) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hn2 : 2 ≤ m + m := by omega
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  rw [isValidBeamConfig_def]
  refine ⟨?_, bajnok_pairwise_disjoint_interiors ⟨m, rfl⟩, ?_⟩
  · intro B hB
    rw [mem_bajnokBeamConfig_iff] at hB; rw [isPlacedBeam_iff]
    rcases hB with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · exact ⟨2 * k - 1, 2 * k - 1, by omega, by omega, by omega, by omega, Or.inl rfl⟩
    · exact ⟨2 * k - 1, m + m + 2 - 2 * k, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl rfl)⟩
    · exact ⟨2 * k, 2 * k, by omega, by omega, by omega, by omega, Or.inr (Or.inr rfl)⟩
  · intro B hB U hU
    rw [mem_bajnokBeamConfig_iff] at hB
    rcases hB with ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · have ha₁ : 1 ≤ 2 * k - 1 := by omega
      have ha₂ : 2 * k - 1 ≤ m + m := by omega
      have hkR1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      have hkR2 : (k : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
      have hc_km1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← beamAxis_zero] at hU ⊢
      rw [mem_lateralFaceInteriors_beamAxis_iff hn2 0 ha₁ ha₂ ha₁ ha₂] at hU
      rcases hU with ⟨idx, upper, rfl⟩
      fin_cases idx
      · cases upper
        · by_cases hk_eq : k = 1
          · subst hk_eq; left
            exact ⟨1, false, axisLateralFaceInterior_subset_cubeFace 0 ha₁ ha₂ ha₁ ha₂ 0
              false false (by simp)⟩
          · right
            have hk_gt : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
            have hjR : ((2 * (k - 1) : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
              have : 2 * (k - 1) = 2 * k - 2 := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            refine bajnok_touch_x_z hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
              (by omega) false true
              (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inr ⟨k - 1, by omega, by omega, rfl⟩)))
              (2 * (k : ℝ) - 5 / 2) (2 * (k : ℝ) - 2) (2 * (k : ℝ) - 3 / 2)
              ⟨by linarith, by push_cast; linarith⟩
              ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hjR]; linarith, by rw [hjR]; linarith⟩
              (by simp [hc_km1]; ring) (by simp [hjR])
        · right
          refine bajnok_touch_x_z hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
            (by omega) true false
            (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inr ⟨k, hk1, hk2, rfl⟩)))
            (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 3 / 2)
            ⟨by linarith, by push_cast; linarith⟩
            ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
            (by simp [hc_km1]) (by simp)
      · cases upper
        · by_cases hk_eq : k = 1
          · subst hk_eq; left
            exact ⟨2, false, axisLateralFaceInterior_subset_cubeFace 0 ha₁ ha₂ ha₁ ha₂ 1
              false false (by simp)⟩
          · right
            have hk_gt : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
            let j := m + 2 - k
            have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 - 2 * (k : ℝ) := by
              have : 2 * j - 1 = 2 * m + 3 - 2 * k := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            have hc_b : ((m + m + 2 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
              have : m + m + 2 - 2 * j = 2 * k - 2 := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            refine bajnok_touch_x_y hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
              (by omega) false true
              (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inl ⟨j, by omega, by omega, rfl⟩)))
              (2 * (m : ℝ) + 5 / 2 - 2 * (k : ℝ)) (2 * (k : ℝ) - 3 / 2) (2 * (k : ℝ) - 2)
              ⟨by linarith, by push_cast; linarith⟩
              ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_a]; linarith, by rw [hc_a]; linarith⟩
              (by simp [hc_km1]; ring) (by simp [hc_b])
        · right
          let j := m + 1 - k
          have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - 2 * (k : ℝ) := by
            have : 2 * j - 1 = 2 * m + 1 - 2 * k := by omega
            rw [this, Nat.cast_sub (by omega)]; push_cast; ring
          have hc_b : ((m + m + 2 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) := by
            have : m + m + 2 - 2 * j = 2 * k := by omega
            rw [this]; push_cast; ring
          refine bajnok_touch_x_y hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
            (by omega) true false
            (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inl ⟨j, by omega, by omega, rfl⟩)))
            (2 * (m : ℝ) + 1 / 2 - 2 * (k : ℝ)) (2 * (k : ℝ) - 3 / 2) (2 * (k : ℝ) - 1)
            ⟨by linarith, by push_cast; linarith⟩
            ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_a]; linarith, by rw [hc_a]; linarith⟩
            (by simp [hc_km1]) (by simp [hc_b])
    · have ha₁ : 1 ≤ 2 * k - 1 := by omega
      have ha₂ : 2 * k - 1 ≤ m + m := by omega
      have hb₁ : 1 ≤ m + m + 2 - 2 * k := by omega
      have hb₂ : m + m + 2 - 2 * k ≤ m + m := by omega
      have hkR1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      have hkR2 : (k : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
      have hc_km1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc_bk : ((m + m + 2 - 2 * k : ℕ) : ℝ) = 2 * (m : ℝ) + 2 - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← beamAxis_one] at hU ⊢
      rw [mem_lateralFaceInteriors_beamAxis_iff hn2 1 ha₁ ha₂ hb₁ hb₂] at hU
      rcases hU with ⟨idx, upper, rfl⟩
      fin_cases idx
      · cases upper
        · by_cases hk_eq : k = 1
          · subst hk_eq; left
            exact ⟨0, false, axisLateralFaceInterior_subset_cubeFace 1 ha₁ ha₂ hb₁ hb₂ 0
              false false (by simp)⟩
          · right
            have hk_gt : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
            have hjR : ((2 * (k - 1) : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
              have : 2 * (k - 1) = 2 * k - 2 := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            refine bajnok_touch_y_z hn2 _ _ _ _ ha₁ ha₂ hb₁ hb₂ (by omega) (by omega) (by omega)
              (by omega) false true
              (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inr ⟨k - 1, by omega, by omega, rfl⟩)))
              (2 * (k : ℝ) - 2) (2 * (k : ℝ) - 5 / 2) (2 * (m : ℝ) + 3 / 2 - 2 * (k : ℝ))
              ⟨by linarith, by push_cast; linarith⟩
              ⟨by rw [hc_bk]; linarith, by rw [hc_bk]; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hjR]; linarith, by rw [hjR]; linarith⟩
              (by simp [hc_km1]; ring) (by simp [hjR])
        · right
          refine bajnok_touch_y_z hn2 _ _ _ _ ha₁ ha₂ hb₁ hb₂ (by omega) (by omega) (by omega)
            (by omega) true false
            (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inr ⟨k, hk1, hk2, rfl⟩)))
            (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 1 / 2) (2 * (m : ℝ) + 3 / 2 - 2 * (k : ℝ))
            ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_bk]; linarith, by rw [hc_bk]; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
            (by simp [hc_km1]) (by simp)
      · cases upper
        · right
          let j := m + 1 - k
          have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - 2 * (k : ℝ) := by
            have : 2 * j - 1 = 2 * m + 1 - 2 * k := by omega
            rw [this, Nat.cast_sub (by omega)]; push_cast; ring
          refine bajnok_touch_y_x hn2 _ _ _ _ ha₁ ha₂ hb₁ hb₂ (by omega) (by omega) (by omega)
            (by omega) false true
            (mem_bajnokBeamConfig_iff.mpr (Or.inl ⟨j, by omega, by omega, rfl⟩))
            (2 * (k : ℝ) - 3 / 2) (2 * (m : ℝ) + 1 / 2 - 2 * (k : ℝ))
            (2 * (m : ℝ) + 1 - 2 * (k : ℝ))
            ⟨by linarith, by push_cast; linarith⟩
            ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_a]; linarith, by rw [hc_a]; linarith⟩
            (by simp [hc_bk]; ring) (by simp [hc_a])
        · by_cases hk_eq : k = 1
          · subst hk_eq; left
            refine ⟨2, true, axisLateralFaceInterior_subset_cubeFace 1 ha₁ ha₂ hb₁ hb₂ 1
              true true ?_⟩
            have : m + m + 2 - 2 * 1 = m + m := by omega
            simp [this]
          · right
            have hk_gt : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
            let j := m + 2 - k
            have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 3 - 2 * (k : ℝ) := by
              have : 2 * j - 1 = 2 * m + 3 - 2 * k := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            refine bajnok_touch_y_x hn2 _ _ _ _ ha₁ ha₂ hb₁ hb₂ (by omega) (by omega) (by omega)
              (by omega) true false
              (mem_bajnokBeamConfig_iff.mpr (Or.inl ⟨j, by omega, by omega, rfl⟩))
              (2 * (k : ℝ) - 3 / 2) (2 * (m : ℝ) + 5 / 2 - 2 * (k : ℝ))
              (2 * (m : ℝ) + 2 - 2 * (k : ℝ))
              ⟨by linarith, by push_cast; linarith⟩
              ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_a]; linarith, by rw [hc_a]; linarith⟩
              (by simp [hc_bk]) (by simp [hc_a]; ring)
    · have ha₁ : 1 ≤ 2 * k := by omega
      have ha₂ : 2 * k ≤ m + m := by omega
      have hkR1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      have hkR2 : (k : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
      have hc_km1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc_bk : ((m + m + 2 - 2 * k : ℕ) : ℝ) = 2 * (m : ℝ) + 2 - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← beamAxis_two] at hU ⊢
      rw [mem_lateralFaceInteriors_beamAxis_iff hn2 2 ha₁ ha₂ ha₁ ha₂] at hU
      rcases hU with ⟨idx, upper, rfl⟩
      fin_cases idx
      · cases upper
        · right
          refine bajnok_touch_z_y hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
            (by omega) false true
            (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inl ⟨k, hk1, hk2, rfl⟩)))
            (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 1 / 2) (2 * (m : ℝ) + 3 / 2 - 2 * (k : ℝ))
            ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_bk]; linarith, by rw [hc_bk]; linarith⟩
            (by simp) (by simp [hc_km1])
        · by_cases hk_eq : k = m
          · subst hk_eq; left
            refine ⟨0, true, axisLateralFaceInterior_subset_cubeFace 2 ha₁ ha₂ ha₁ ha₂ 0
              true true ?_⟩
            have : 2 * k = k + k := by omega
            simp [this]
          · right
            have hk_lt : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
            let j := k + 1
            have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
              have : 2 * j - 1 = 2 * k + 1 := by omega
              rw [this]; push_cast; ring
            have hc_b : ((m + m + 2 - 2 * j : ℕ) : ℝ) = 2 * (m : ℝ) - 2 * (k : ℝ) := by
              have : m + m + 2 - 2 * j = 2 * m - 2 * k := by omega
              rw [this, Nat.cast_sub (by omega)]; push_cast; ring
            refine bajnok_touch_z_y hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
              (by omega) true false
              (mem_bajnokBeamConfig_iff.mpr (Or.inr (Or.inl ⟨j, by omega, by omega, rfl⟩)))
              (2 * (k : ℝ)) (2 * (k : ℝ) - 1 / 2) (2 * (m : ℝ) - 1 / 2 - 2 * (k : ℝ))
              ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_b]; linarith, by rw [hc_b]; linarith⟩
              (by simp) (by simp [hc_a])
      · cases upper
        · right
          refine bajnok_touch_z_x hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
            (by omega) false true
            (mem_bajnokBeamConfig_iff.mpr (Or.inl ⟨k, hk1, hk2, rfl⟩))
            (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 3 / 2)
            ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
            ⟨by linarith, by push_cast; linarith⟩
            ⟨by rw [hc_km1]; linarith, by rw [hc_km1]; linarith⟩
            (by simp) (by simp [hc_km1])
        · by_cases hk_eq : k = m
          · subst hk_eq; left
            refine ⟨1, true, axisLateralFaceInterior_subset_cubeFace 2 ha₁ ha₂ ha₁ ha₂ 1
              true true ?_⟩
            have : 2 * k = k + k := by omega
            simp [this]
          · right
            have hk_lt : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
            let j := k + 1
            have hc_a : ((2 * j - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
              have : 2 * j - 1 = 2 * k + 1 := by omega
              rw [this]; push_cast; ring
            refine bajnok_touch_z_x hn2 _ _ _ _ ha₁ ha₂ ha₁ ha₂ (by omega) (by omega) (by omega)
              (by omega) true false
              (mem_bajnokBeamConfig_iff.mpr (Or.inl ⟨j, by omega, by omega, rfl⟩))
              (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ)) (2 * (k : ℝ) + 1 / 2)
              ⟨by linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
              ⟨by linarith, by push_cast; linarith⟩ ⟨by rw [hc_a]; linarith, by rw [hc_a]; linarith⟩
              (by simp) (by simp [hc_a])

/-! ### Lower bound $N_x + N_y + N_z \ge 3n/2$ and minimum theorem -/

private lemma fin3_eq_or_succAbove_or_succAbove_add_one (i : Fin 3) (k : Fin 2) (x : Fin 3) :
    x = i ∨ x = i.succAbove k ∨ x = i.succAbove (k + 1) := by
  fin_cases i <;> fin_cases k <;> fin_cases x <;> decide

private lemma not_int_of_mem_Ioo_unit {t : ℝ} {d : ℕ}
    (ht : t ∈ Set.Ioo ((d : ℝ) - 1) d) (z : ℤ) : t ≠ (z : ℝ) := by
  intro heq; rw [heq] at ht
  have h1 : (d : ℤ) - 1 < z := by exact_mod_cast ht.1
  have h2 : z < d := by exact_mod_cast ht.2
  omega

private lemma mem_axisLateralFaceInterior_inter_same_normal {n : ℕ}
    {i₁ i₂ : Fin 3} {a₁ b₁ a₂ b₂ : ℕ} {k₁ k₂ : Fin 2} {u₁ u₂ : Bool}
    (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ n) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ n)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ n) (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ n)
    (hdisj : Disjoint (interior (beamAxis n i₁ a₁ b₁)) (interior (beamAxis n i₂ a₂ b₂)))
    (hne : (axisLateralFaceInterior n i₁ a₁ b₁ k₁ u₁ ∩
      axisLateralFaceInterior n i₂ a₂ b₂ k₂ u₂).Nonempty) :
    i₁.succAbove k₁ = i₂.succAbove k₂ := by
  rcases hne with ⟨p, hp₁, hp₂⟩
  by_contra hne_j
  let d₁ : ℕ := if k₁ = 0 then b₁ else a₁
  let e₁ : ℕ := if k₁ = 0 then a₁ else b₁
  let d₂ : ℕ := if k₂ = 0 then b₂ else a₂
  let e₂ : ℕ := if k₂ = 0 then a₂ else b₂
  have hd₁1 : 1 ≤ d₁ := by fin_cases k₁ <;> assumption
  have hd₁2 : d₁ ≤ n := by fin_cases k₁ <;> assumption
  have he₁1 : 1 ≤ e₁ := by fin_cases k₁ <;> assumption
  have he₁2 : e₁ ≤ n := by fin_cases k₁ <;> assumption
  have hd₂1 : 1 ≤ d₂ := by fin_cases k₂ <;> assumption
  have hd₂2 : d₂ ≤ n := by fin_cases k₂ <;> assumption
  have he₂1 : 1 ≤ e₂ := by fin_cases k₂ <;> assumption
  have he₂2 : e₂ ≤ n := by fin_cases k₂ <;> assumption
  have hp₁_int : ∃ z : ℤ, p (i₁.succAbove k₁) = (z : ℝ) := by
    fin_cases k₁
    · change p ∈ axisLateralFaceInterior n i₁ a₁ b₁ 0 u₁ at hp₁
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp₁
      cases u₁
      · refine ⟨(a₁ : ℤ) - 1, ?_⟩; simpa using hp₁.2.1
      · refine ⟨(a₁ : ℤ), ?_⟩; simpa using hp₁.2.1
    · change p ∈ axisLateralFaceInterior n i₁ a₁ b₁ 1 u₁ at hp₁
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp₁
      cases u₁
      · refine ⟨(b₁ : ℤ) - 1, ?_⟩; simpa using hp₁.2.2
      · refine ⟨(b₁ : ℤ), ?_⟩; simpa using hp₁.2.2
  have hp₂_int : ∃ z : ℤ, p (i₂.succAbove k₂) = (z : ℝ) := by
    fin_cases k₂
    · change p ∈ axisLateralFaceInterior n i₂ a₂ b₂ 0 u₂ at hp₂
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp₂
      cases u₂
      · refine ⟨(a₂ : ℤ) - 1, ?_⟩; simpa using hp₂.2.1
      · refine ⟨(a₂ : ℤ), ?_⟩; simpa using hp₂.2.1
    · change p ∈ axisLateralFaceInterior n i₂ a₂ b₂ 1 u₂ at hp₂
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp₂
      cases u₂
      · refine ⟨(b₂ : ℤ) - 1, ?_⟩; simpa using hp₂.2.2
      · refine ⟨(b₂ : ℤ), ?_⟩; simpa using hp₂.2.2
  have hp₁_Ioo : p (i₁.succAbove (k₁ + 1)) ∈ Set.Ioo ((d₁ : ℝ) - 1) d₁ := by
    fin_cases k₁
    · change p ∈ axisLateralFaceInterior n i₁ a₁ b₁ 0 u₁ at hp₁
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp₁; exact hp₁.2.2
    · change p ∈ axisLateralFaceInterior n i₁ a₁ b₁ 1 u₁ at hp₁
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp₁; exact hp₁.2.1
  have hp₂_Ioo : p (i₂.succAbove (k₂ + 1)) ∈ Set.Ioo ((d₂ : ℝ) - 1) d₂ := by
    fin_cases k₂
    · change p ∈ axisLateralFaceInterior n i₂ a₂ b₂ 0 u₂ at hp₂
      rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp₂; exact hp₂.2.2
    · change p ∈ axisLateralFaceInterior n i₂ a₂ b₂ 1 u₂ at hp₂
      rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp₂; exact hp₂.2.1
  have hj₁_ne_m₂ : i₁.succAbove k₁ ≠ i₂.succAbove (k₂ + 1) := by
    intro h; rcases hp₁_int with ⟨z, hz⟩
    rw [h] at hz; exact not_int_of_mem_Ioo_unit hp₂_Ioo z hz
  have hj₂_ne_m₁ : i₂.succAbove k₂ ≠ i₁.succAbove (k₁ + 1) := by
    intro h; rcases hp₂_int with ⟨z, hz⟩
    rw [h] at hz; exact not_int_of_mem_Ioo_unit hp₁_Ioo z hz
  have hj₁_eq_i₂ : i₁.succAbove k₁ = i₂ := by
    rcases fin3_eq_or_succAbove_or_succAbove_add_one i₂ k₂ (i₁.succAbove k₁) with h | h | h
    · exact h
    · exact absurd h hne_j
    · exact absurd h hj₁_ne_m₂
  have hj₂_eq_i₁ : i₂.succAbove k₂ = i₁ := by
    rcases fin3_eq_or_succAbove_or_succAbove_add_one i₁ k₁ (i₂.succAbove k₂) with h | h | h
    · exact h
    · exact absurd h.symm hne_j
    · exact absurd h hj₂_ne_m₁
  have hm_eq : i₁.succAbove (k₁ + 1) = i₂.succAbove (k₂ + 1) := by
    rcases fin3_eq_or_succAbove_or_succAbove_add_one i₂ k₂ (i₁.succAbove (k₁ + 1)) with h | h | h
    · exfalso; rw [← hj₁_eq_i₂] at h
      exact Fin.succAbove_right_injective.ne (by fin_cases k₁ <;> decide : k₁ + 1 ≠ k₁) h
    · exact absurd h.symm hj₂_ne_m₁
    · exact h
  have hd_eq : d₁ = d₂ := ne_of_mem_Ioo_unit hp₁_Ioo (hm_eq ▸ hp₂_Ioo)
  have hi_ne : i₁ ≠ i₂ := by rw [← hj₁_eq_i₂]; exact (Fin.succAbove_ne i₁ k₁).symm
  let q : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun idx ↦
      if idx = i₁ then (e₂ : ℝ) - 1 / 2
      else if idx = i₂ then (e₁ : ℝ) - 1 / 2
      else (d₁ : ℝ) - 1 / 2)
  have hq₁_i : q i₁ ∈ Set.Ioo (0 : ℝ) n := by
    have he₂R1 : (1 : ℝ) ≤ e₂ := Nat.one_le_cast.mpr he₂1
    have he₂R2 : (e₂ : ℝ) ≤ n := Nat.cast_le.mpr he₂2
    simp only [q, ↓reduceIte]; constructor <;> linarith
  have hq₂_i : q i₂ ∈ Set.Ioo (0 : ℝ) n := by
    have he₁R1 : (1 : ℝ) ≤ e₁ := Nat.one_le_cast.mpr he₁1
    have he₁R2 : (e₁ : ℝ) ≤ n := Nat.cast_le.mpr he₁2
    simp only [q, hi_ne.symm, ↓reduceIte]; constructor <;> linarith
  have hq₁_j : q (i₁.succAbove k₁) ∈ Set.Ioo ((e₁ : ℝ) - 1) e₁ := by
    rw [hj₁_eq_i₂]; simp only [q, hi_ne.symm, ↓reduceIte]; constructor <;> linarith
  have hq₂_j : q (i₂.succAbove k₂) ∈ Set.Ioo ((e₂ : ℝ) - 1) e₂ := by
    rw [hj₂_eq_i₁]; simp only [q, ↓reduceIte]; constructor <;> linarith
  have hq₁_m : q (i₁.succAbove (k₁ + 1)) ∈ Set.Ioo ((d₁ : ℝ) - 1) d₁ := by
    have hmi₁ : i₁.succAbove (k₁ + 1) ≠ i₁ := Fin.succAbove_ne i₁ _
    have hmi₂ : i₁.succAbove (k₁ + 1) ≠ i₂ := by
      rw [← hj₁_eq_i₂]; exact Fin.succAbove_right_injective.ne (by fin_cases k₁ <;> decide)
    simp only [q, hmi₁, hmi₂, ↓reduceIte]; constructor <;> linarith
  have hq₂_m : q (i₂.succAbove (k₂ + 1)) ∈ Set.Ioo ((d₂ : ℝ) - 1) d₂ := by
    rw [← hm_eq, ← hd_eq]; exact hq₁_m
  have hq_mem₁ : q ∈ interior (beamAxis n i₁ a₁ b₁) := by
    rw [interior_beamAxis, Set.mem_ofPred_eq]
    fin_cases k₁
    · exact ⟨hq₁_i, hq₁_j, hq₁_m⟩
    · exact ⟨hq₁_i, hq₁_m, hq₁_j⟩
  have hq_mem₂ : q ∈ interior (beamAxis n i₂ a₂ b₂) := by
    rw [interior_beamAxis, Set.mem_ofPred_eq]
    fin_cases k₂
    · exact ⟨hq₂_i, hq₂_j, hq₂_m⟩
    · exact ⟨hq₂_i, hq₂_m, hq₂_j⟩
  exact Set.disjoint_left.mp hdisj hq_mem₁ hq_mem₂

/-- The subcollection of beams in `C` directed along coordinate axis `i` (so the cardinalities for
`i = 0, 1, 2` are $N_x, N_y, N_z$). -/
noncomputable def axisBeams (n : ℕ) (i : Fin 3)
    (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    Finset (Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact C.filter fun B ↦ ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n i a b

theorem axisBeams_def (n : ℕ) (i : Fin 3) (C : Finset (Set (EuclideanSpace ℝ (Fin 3)))) :
    axisBeams n i C =
      by
        classical
        exact C.filter fun B ↦ ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n i a b := by
  rfl

@[simp, grind =]
theorem mem_axisBeams_iff {n : ℕ} {i : Fin 3}
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} {B : Set (EuclideanSpace ℝ (Fin 3))} :
    B ∈ axisBeams n i C ↔
      B ∈ C ∧ ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n i a b := by
  classical
  simp [axisBeams]

/-- For $n \ge 2$, any finite collection of placed beams partitions into its beams of type $x$,
$y$, and $z$, so $|C| = N_x + N_y + N_z$. -/
theorem card_eq_sum_axisBeams {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hPlaced : ∀ B ∈ C, IsPlacedBeam n B) :
    C.card = (axisBeams n 0 C).card + (axisBeams n 1 C).card + (axisBeams n 2 C).card := by
  classical
  have h01 : Disjoint (axisBeams n 0 C) (axisBeams n 1 C) := by
    rw [Finset.disjoint_left]; intro B h0 h1
    obtain ⟨_, a0, b0, ha01, ha02, hb01, hb02, rfl⟩ := mem_axisBeams_iff.mp h0
    obtain ⟨_, a1, b1, ha11, ha12, hb11, hb12, heq⟩ := mem_axisBeams_iff.mp h1
    exact absurd (beamAxis_injective_of_two_le hn ha01 ha02 hb01 hb02 ha11 ha12 hb11 hb12 heq).1
      (by decide)
  have h012 : Disjoint (axisBeams n 0 C ∪ axisBeams n 1 C) (axisBeams n 2 C) := by
    rw [Finset.disjoint_left]; intro B h01' h2
    obtain ⟨_, a2, b2, ha21, ha22, hb21, hb22, heq⟩ := mem_axisBeams_iff.mp h2
    rcases Finset.mem_union.mp h01' with h0 | h1
    · obtain ⟨_, a0, b0, ha01, ha02, hb01, hb02, rfl⟩ := mem_axisBeams_iff.mp h0
      exact absurd (beamAxis_injective_of_two_le hn ha01 ha02 hb01 hb02 ha21 ha22 hb21 hb22 heq).1
        (by decide)
    · obtain ⟨_, a1, b1, ha11, ha12, hb11, hb12, rfl⟩ := mem_axisBeams_iff.mp h1
      exact absurd (beamAxis_injective_of_two_le hn ha11 ha12 hb11 hb12 ha21 ha22 hb21 hb22 heq).1
        (by decide)
  have hcov : C = axisBeams n 0 C ∪ axisBeams n 1 C ∪ axisBeams n 2 C := by
    ext B; constructor
    · intro hB
      obtain ⟨i, a, b, ha1, ha2, hb1, hb2, rfl⟩ :=
        (isPlacedBeam_iff_beamAxis n B).mp (hPlaced B hB)
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_axisBeams_iff.mpr ⟨hB, a, b, ha1, ha2, hb1, hb2, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_axisBeams_iff.mpr ⟨hB, a, b, ha1, ha2, hb1, hb2, rfl⟩))
      · exact Finset.mem_union_right _
          (mem_axisBeams_iff.mpr ⟨hB, a, b, ha1, ha2, hb1, hb2, rfl⟩)
    · intro hB
      rcases Finset.mem_union.mp hB with h01' | h2
      · rcases Finset.mem_union.mp h01' with h0 | h1
        · exact (mem_axisBeams_iff.mp h0).1
        · exact (mem_axisBeams_iff.mp h1).1
      · exact (mem_axisBeams_iff.mp h2).1
  conv_lhs => rw [hcov]
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]

private lemma card_axisBeams_permConfig {n : ℕ} (_hn : 2 ≤ n) (σ : Equiv.Perm (Fin 3))
    {i : Fin 3} {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} :
    (axisBeams n i (permConfig σ C)).card = (axisBeams n (σ.symm i) C).card := by
  classical
  refine Finset.card_bij (fun B' _ ↦ permPoint σ.symm '' B') ?_ ?_ ?_
  · intro B' hB'
    obtain ⟨hB'_mem, a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_axisBeams_iff.mp hB'
    rw [mem_permConfig_iff] at hB'_mem
    refine mem_axisBeams_iff.mpr ⟨hB'_mem, ?_⟩
    rw [image_permPoint_beamAxis]
    split_ifs
    · exact ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
    · exact ⟨b, a, hb1, hb2, ha1, ha2, rfl⟩
  · intro B₁' _ B₂' _ heq
    exact Set.image_injective.mpr (permPoint σ.symm).injective heq
  · intro B hB
    obtain ⟨hB_mem, a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_axisBeams_iff.mp hB
    refine ⟨permPoint σ '' beamAxis n (σ.symm i) a b, ?_, image_permPoint_involutive σ _⟩
    refine mem_axisBeams_iff.mpr ⟨?_, ?_⟩
    · rw [mem_permConfig_iff, image_permPoint_involutive]; exact hB_mem
    · rw [image_permPoint_beamAxis, Equiv.apply_symm_apply]
      split_ifs
      · exact ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
      · exact ⟨b, a, hb1, hb2, ha1, ha2, rfl⟩

private lemma horizontal_beam_z_step {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C)
    {i : Fin 3} (hi : i ≠ 2) {a b : ℕ} (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
    (hmem : beamAxis n i a b ∈ C) (upper : Bool)
    (hbound : if upper then b < n else 2 ≤ b) :
    ∃ i' a', i' ≠ 2 ∧ 1 ≤ a' ∧ a' ≤ n ∧
      beamAxis n i' a' (if upper then b + 1 else b - 1) ∈ C := by
  rw [isValidBeamConfig_def] at hC
  rcases hC with ⟨hPlaced, hDisj, hTouch⟩
  have hU : axisLateralFaceInterior n i a b 1 upper ∈
      lateralFaceInteriors n (beamAxis n i a b) :=
    (mem_lateralFaceInteriors_beamAxis_iff hn i ha₁ ha₂ hb₁ hb₂).mpr ⟨1, upper, rfl⟩
  have hc_lt : 0 < (if upper then (b : ℝ) else (b : ℝ) - 1) ∧
      (if upper then (b : ℝ) else (b : ℝ) - 1) < n := by
    cases upper <;> simp only [↓reduceIte, Bool.false_eq_true] at hbound ⊢
    · constructor <;>
        linarith [show (2 : ℝ) ≤ b from by exact_mod_cast hbound,
          show (b : ℝ) ≤ n from by exact_mod_cast hb₂]
    · constructor <;> [exact_mod_cast hb₁; exact_mod_cast hbound]
  have hno_cube : ¬ ∃ j side, axisLateralFaceInterior n i a b 1 upper ⊆ cubeFace n j side := by
    rintro ⟨j, side, hsub⟩
    obtain ⟨p, hp⟩ := axisLateralFaceInterior_nonempty n (by omega) i a b 1 upper
    have hpF := mem_cubeFace_iff.mp (hsub hp)
    have hp_face := hpF.2
    change p ∈ axisLateralFaceInterior n i a b 1 upper at hp
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp
    have hs2 : i.succAbove 1 = 2 := by fin_cases i <;> [decide; decide; exact absurd rfl hi]
    rcases fin3_eq_or_succAbove_or_succAbove_add_one i 1 j with rfl | rfl | rfl
    · have hpi := hp.1
      cases side <;> simp [hp_face] at hpi
    · rw [hs2] at hp_face
      have hp2 := hp.2.2; rw [hs2] at hp2
      cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face
      · linarith [hc_lt.1, hp2]
      · linarith [hc_lt.2, hp2]
    · have hp_m := hp.2.1
      have hm0 : i.succAbove (1 + 1 : Fin 2) = i.succAbove 0 := rfl
      rw [hm0] at hp_face
      cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face
      · exact not_int_of_mem_Ioo_unit hp_m (0 : ℤ) (by simpa using hp_face)
      · exact not_int_of_mem_Ioo_unit hp_m (n : ℤ) (by simpa using hp_face)
  rcases hTouch _ hmem _ hU with hcube | ⟨B', hB'C, hB'ne, U', hU', hne⟩
  · exact absurd hcube hno_cube
  · obtain ⟨i', a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩ :=
      (isPlacedBeam_iff_beamAxis n B').mp (hPlaced B' hB'C)
    rw [mem_lateralFaceInteriors_beamAxis_iff hn i' ha₁' ha₂' hb₁' hb₂'] at hU'
    rcases hU' with ⟨k', upper', rfl⟩
    have hdisj' := hDisj hmem hB'C hB'ne.symm
    have hj_eq := mem_axisLateralFaceInterior_inter_same_normal
      ha₁ ha₂ hb₁ hb₂ ha₁' ha₂' hb₁' hb₂' hdisj' hne
    have hs2 : i.succAbove 1 = 2 := by fin_cases i <;> [decide; decide; exact absurd rfl hi]
    rw [hs2] at hj_eq
    have hi' : i' ≠ 2 := fun h ↦ by
      rw [hj_eq] at h; exact Fin.succAbove_ne i' k' h.symm
    have hk' : k' = 1 := by
      fin_cases i' <;> fin_cases k' <;>
        first | rfl | exact absurd rfl hi' | (exfalso; revert hj_eq; decide)
    subst hk'
    rcases hne with ⟨p, hp, hp'⟩
    change p ∈ axisLateralFaceInterior n i a b 1 upper at hp
    change p ∈ axisLateralFaceInterior n i' a' b' 1 upper' at hp'
    rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp hp'
    have hp2 := hp.2.2; rw [hs2] at hp2
    have hs2' : i'.succAbove 1 = 2 := by fin_cases i' <;> [decide; decide; exact absurd rfl hi']
    have hp2' := hp'.2.2; rw [hs2'] at hp2'
    have hsame_b : b' = b → upper' ≠ upper := by
      intro hb_eq hu_eq
      subst hu_eq
      by_cases hii' : i = i'
      · subst hii'
        have ha_eq := ne_of_mem_Ioo_unit hp.2.1 hp'.2.1
        subst ha_eq; rw [hb_eq] at hB'ne; exact hB'ne rfl
      · have hs0 : i.succAbove 0 = i' := by
          revert hi hi' hii'; fin_cases i <;> fin_cases i' <;> decide
        have hs0' : i'.succAbove 0 = i := by
          revert hi hi' hii'; fin_cases i <;> fin_cases i' <;> decide
        let q : EuclideanSpace ℝ (Fin 3) :=
          WithLp.toLp 2 (fun idx : Fin 3 ↦
            if idx = i then (a' : ℝ) - 1 / 2
            else if idx = i' then (a : ℝ) - 1 / 2
            else (b : ℝ) - 1 / 2)
        have hq_i : q i = (a' : ℝ) - 1 / 2 := by simp [q]
        have hq_i' : q i' = (a : ℝ) - 1 / 2 := by simp [q, Ne.symm hii']
        have hq_2 : q 2 = (b : ℝ) - 1 / 2 := by simp [q, Ne.symm hi, Ne.symm hi']
        have ha₁R : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha₁
        have ha₂R : (a : ℝ) ≤ n := Nat.cast_le.mpr ha₂
        have ha₁'R : (1 : ℝ) ≤ a' := Nat.one_le_cast.mpr ha₁'
        have ha₂'R : (a' : ℝ) ≤ n := Nat.cast_le.mpr ha₂'
        have hb₁R : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb₁
        have hb₂R : (b : ℝ) ≤ n := Nat.cast_le.mpr hb₂
        have hqB : q ∈ interior (beamAxis n i a b) := by
          rw [interior_beamAxis, Set.mem_ofPred_eq, hs0, hs2]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩
        have hqB' : q ∈ interior (beamAxis n i' a' b') := by
          rw [hb_eq, interior_beamAxis, Set.mem_ofPred_eq, hs0', hs2']
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩
        exact Set.disjoint_left.mp hdisj' hqB hqB'
    have hceq : (if upper then (b : ℝ) else (b : ℝ) - 1) =
        (if upper' then (b' : ℝ) else (b' : ℝ) - 1) := hp2.symm.trans hp2'
    have hbeq : b' = if upper then b + 1 else b - 1 := by
      cases upper <;> cases upper' <;> simp only [↓reduceIte, Bool.false_eq_true] at hceq ⊢
      · exfalso
        have : b' = b := by exact_mod_cast (by linarith : (b' : ℝ) = b)
        exact hsame_b this rfl
      · have h1 : (b' : ℝ) = b - 1 := by linarith
        have h2 : (b' : ℤ) = (b : ℤ) - 1 := by exact_mod_cast h1
        omega
      · have h1 : (b' : ℝ) = b + 1 := by linarith
        exact_mod_cast h1
      · exfalso
        have : b' = b := by exact_mod_cast (by linarith : (b' : ℝ) = b)
        exact hsame_b this rfl
    subst hbeq
    exact ⟨i', a', hi', ha₁', ha₂', hB'C⟩

/-- For $n \ge 2$, any valid beam configuration containing at least one horizontal beam (of type $x$
or type $y$) contains at least $n$ horizontal beams: $N_x + N_y \ge n$. -/
theorem le_card_horizontal_of_nonempty {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C)
    (hne : 0 < (axisBeams n 0 C).card + (axisBeams n 1 C).card) :
    n ≤ (axisBeams n 0 C).card + (axisBeams n 1 C).card := by
  classical
  let H := axisBeams n 0 C ∪ axisBeams n 1 C
  have hHdisj : Disjoint (axisBeams n 0 C) (axisBeams n 1 C) := by
    rw [Finset.disjoint_left]; intro B h0 h1
    obtain ⟨_, a0, b0, ha01, ha02, hb01, hb02, rfl⟩ := mem_axisBeams_iff.mp h0
    obtain ⟨_, a1, b1, ha11, ha12, hb11, hb12, heq⟩ := mem_axisBeams_iff.mp h1
    exact absurd (beamAxis_injective_of_two_le hn ha01 ha02 hb01 hb02 ha11 ha12 hb11 hb12 heq).1
      (by decide)
  have hHcard : H.card = (axisBeams n 0 C).card + (axisBeams n 1 C).card :=
    Finset.card_union_of_disjoint hHdisj
  have hHne : H.Nonempty := by
    rw [← Finset.card_pos, hHcard]; exact hne
  rcases hHne with ⟨B₀, hB₀⟩
  have hmemH : ∀ B ∈ H, ∃ i a b, i ≠ 2 ∧ 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n i a b := by
    intro B hB
    rcases Finset.mem_union.mp hB with h0 | h1
    · obtain ⟨_, a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_axisBeams_iff.mp h0
      exact ⟨0, a, b, by decide, ha1, ha2, hb1, hb2, rfl⟩
    · obtain ⟨_, a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_axisBeams_iff.mp h1
      exact ⟨1, a, b, by decide, ha1, ha2, hb1, hb2, rfl⟩
  obtain ⟨i₀, a₀, b₀, hi₀, ha₀1, ha₀2, hb₀1, hb₀2, rfl⟩ := hmemH B₀ hB₀
  have hB₀C : beamAxis n i₀ a₀ b₀ ∈ C := by
    rcases Finset.mem_union.mp hB₀ with h0 | h1 <;> exact (mem_axisBeams_iff.mp ‹_›).1
  have hdown : ∀ d : ℕ, d ≤ b₀ - 1 →
      ∃ i a, i ≠ 2 ∧ 1 ≤ a ∧ a ≤ n ∧ beamAxis n i a (b₀ - d) ∈ C := by
    intro d hd
    induction d with
    | zero => exact ⟨i₀, a₀, hi₀, ha₀1, ha₀2, by simpa using hB₀C⟩
    | succ d ih =>
      obtain ⟨i, a, hi, ha1, ha2, hmem⟩ := ih (by omega)
      have hb1 : 1 ≤ b₀ - d := by omega
      have hb2 : b₀ - d ≤ n := by omega
      obtain ⟨i', a', hi', ha1', ha2', hmem'⟩ :=
        horizontal_beam_z_step hn hC hi ha1 ha2 hb1 hb2 hmem false (by simp; omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem'
      exact ⟨i', a', hi', ha1', ha2', by convert hmem' using 2⟩
  have hup : ∀ d : ℕ, b₀ + d ≤ n →
      ∃ i a, i ≠ 2 ∧ 1 ≤ a ∧ a ≤ n ∧ beamAxis n i a (b₀ + d) ∈ C := by
    intro d hd
    induction d with
    | zero => exact ⟨i₀, a₀, hi₀, ha₀1, ha₀2, by simpa using hB₀C⟩
    | succ d ih =>
      obtain ⟨i, a, hi, ha1, ha2, hmem⟩ := ih (by omega)
      have hb1 : 1 ≤ b₀ + d := by omega
      have hb2 : b₀ + d ≤ n := by omega
      obtain ⟨i', a', hi', ha1', ha2', hmem'⟩ :=
        horizontal_beam_z_step hn hC hi ha1 ha2 hb1 hb2 hmem true (by simp; omega)
      simp only [↓reduceIte] at hmem'
      exact ⟨i', a', hi', ha1', ha2', by convert hmem' using 2⟩
  have hall : ∀ t ∈ Finset.Icc 1 n, ∃ B ∈ H,
      ∃ i a, i ≠ 2 ∧ 1 ≤ a ∧ a ≤ n ∧ B = beamAxis n i a t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_cases htb : t ≤ b₀
    · obtain ⟨i, a, hi, ha1, ha2, hmem⟩ := hdown (b₀ - t) (by omega)
      have hsub : b₀ - (b₀ - t) = t := by omega
      rw [hsub] at hmem
      refine ⟨beamAxis n i a t, ?_, i, a, hi, ha1, ha2, rfl⟩
      fin_cases i
      · exact Finset.mem_union_left _
          (mem_axisBeams_iff.mpr ⟨hmem, a, t, ha1, ha2, ht.1, ht.2, rfl⟩)
      · exact Finset.mem_union_right _
          (mem_axisBeams_iff.mpr ⟨hmem, a, t, ha1, ha2, ht.1, ht.2, rfl⟩)
      · exact absurd rfl hi
    · obtain ⟨i, a, hi, ha1, ha2, hmem⟩ := hup (t - b₀) (by omega)
      have hadd : b₀ + (t - b₀) = t := by omega
      rw [hadd] at hmem
      refine ⟨beamAxis n i a t, ?_, i, a, hi, ha1, ha2, rfl⟩
      fin_cases i
      · exact Finset.mem_union_left _
          (mem_axisBeams_iff.mpr ⟨hmem, a, t, ha1, ha2, ht.1, ht.2, rfl⟩)
      · exact Finset.mem_union_right _
          (mem_axisBeams_iff.mpr ⟨hmem, a, t, ha1, ha2, ht.1, ht.2, rfl⟩)
      · exact absurd rfl hi
  let f : Finset.Icc 1 n → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun t ↦ (hall t.1 t.2).choose
  have hf_mem : ∀ t : Finset.Icc 1 n, f t ∈ H := fun t ↦ (hall t.1 t.2).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    obtain ⟨i₁, a₁, hi₁, ha₁1, ha₁2, hB₁⟩ := (hall t₁.1 t₁.2).choose_spec.2
    obtain ⟨i₂, a₂, hi₂, ha₂1, ha₂2, hB₂⟩ := (hall t₂.1 t₂.2).choose_spec.2
    have hB_eq : beamAxis n i₁ a₁ t₁.1 = beamAxis n i₂ a₂ t₂.1 := hB₁.symm.trans (heq.trans hB₂)
    have ht₁ := Finset.mem_Icc.mp t₁.2
    have ht₂ := Finset.mem_Icc.mp t₂.2
    have heq_b := (beamAxis_injective_of_two_le hn ha₁1 ha₁2 ht₁.1 ht₁.2
      ha₂1 ha₂2 ht₂.1 ht₂.2 hB_eq).2.2
    exact Subtype.ext heq_b
  rw [← hHcard]
  have hsub : Finset.univ.image f ⊆ H := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
    exact hf_mem t
  have hle : (Finset.Icc 1 n).card ≤ H.card := by
    calc (Finset.Icc 1 n).card
        = Fintype.card (Finset.Icc 1 n) := (Fintype.card_coe (Finset.Icc 1 n)).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ H.card := Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hle

/-- For $n \ge 2$, if a nonempty valid beam configuration contains no beams of type $y$ or type $z$
($N_y = N_z = 0$ and $N_x > 0$), then it contains all $n^2$ beams of type $x$ ($N_x = n^2$). -/
theorem card_beamX_eq_sq_of_only_x {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C)
    (h1 : (axisBeams n 1 C).card = 0) (h2 : (axisBeams n 2 C).card = 0)
    (h0 : 0 < (axisBeams n 0 C).card) :
    (axisBeams n 0 C).card = n ^ 2 := by
  classical
  have hC_unfold := hC
  rw [isValidBeamConfig_def] at hC_unfold
  rcases hC_unfold with ⟨hPlaced, hDisj, hTouch⟩
  have honly0 : ∀ B ∈ C, ∃ a b, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ B = beamAxis n 0 a b := by
    intro B hB
    obtain ⟨i, a, b, ha1, ha2, hb1, hb2, rfl⟩ := (isPlacedBeam_iff_beamAxis n B).mp (hPlaced B hB)
    fin_cases i
    · exact ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
    · exfalso; have hmem : beamAxis n 1 a b ∈ axisBeams n 1 C :=
        mem_axisBeams_iff.mpr ⟨hB, a, b, ha1, ha2, hb1, hb2, rfl⟩
      exact Finset.card_eq_zero.mp h1 ▸ hmem |> Finset.notMem_empty _
    · exfalso; have hmem : beamAxis n 2 a b ∈ axisBeams n 2 C :=
        mem_axisBeams_iff.mpr ⟨hB, a, b, ha1, ha2, hb1, hb2, rfl⟩
      exact Finset.card_eq_zero.mp h2 ▸ hmem |> Finset.notMem_empty _
  have hstep : ∀ {a b : ℕ} (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
      (hmem : beamAxis n 0 a b ∈ C) (k : Fin 2) (upper : Bool)
      (hbound : if k = 0 then (if upper then a < n else 2 ≤ a)
        else (if upper then b < n else 2 ≤ b)),
      beamAxis n 0 (if k = 0 then (if upper then a + 1 else a - 1) else a)
        (if k = 0 then b else (if upper then b + 1 else b - 1)) ∈ C := by
    intro a b ha₁ ha₂ hb₁ hb₂ hmem k upper hbound
    have hU : axisLateralFaceInterior n 0 a b k upper ∈
        lateralFaceInteriors n (beamAxis n 0 a b) :=
      (mem_lateralFaceInteriors_beamAxis_iff hn 0 ha₁ ha₂ hb₁ hb₂).mpr ⟨k, upper, rfl⟩
    have hno_cube : ¬ ∃ j side, axisLateralFaceInterior n 0 a b k upper ⊆ cubeFace n j side := by
      rintro ⟨j, side, hsub⟩
      obtain ⟨p, hp⟩ := axisLateralFaceInterior_nonempty n (by omega) 0 a b k upper
      have hp_face := (mem_cubeFace_iff.mp (hsub hp)).2
      fin_cases k
      · change p ∈ axisLateralFaceInterior n 0 a b 0 upper at hp
        rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp
        dsimp at hbound
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · change p 0 = if side then (n : ℝ) else 0 at hp_face
          cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face <;>
            linarith [hp.1.1, hp.1.2, hp_face]
        · have hp1 : p 1 = if upper then (a : ℝ) else (a : ℝ) - 1 := hp.2.1
          change p 1 = if side then (n : ℝ) else 0 at hp_face
          cases upper <;> cases side <;>
            simp only [↓reduceIte, Bool.false_eq_true] at hbound hp1 hp_face
          · linarith [hp1, hp_face, show (2 : ℝ) ≤ a from by exact_mod_cast hbound]
          · linarith [hp1, hp_face, show (a : ℝ) ≤ n from by exact_mod_cast ha₂,
              show (2 : ℝ) ≤ n from by exact_mod_cast hn]
          · exfalso; linarith [hp1, hp_face, show (1 : ℝ) ≤ a from by exact_mod_cast ha₁]
          · linarith [hp1, hp_face, show (a : ℝ) < n from by exact_mod_cast hbound]
        · have hp2 : p 2 ∈ Set.Ioo ((b : ℝ) - 1) b := hp.2.2
          change p 2 = if side then (n : ℝ) else 0 at hp_face
          cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face
          · exact not_int_of_mem_Ioo_unit hp2 0 (by simpa using hp_face)
          · exact not_int_of_mem_Ioo_unit hp2 n hp_face
      · change p ∈ axisLateralFaceInterior n 0 a b 1 upper at hp
        rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp
        dsimp at hbound
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · change p 0 = if side then (n : ℝ) else 0 at hp_face
          cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face <;>
            linarith [hp.1.1, hp.1.2, hp_face]
        · have hp1 : p 1 ∈ Set.Ioo ((a : ℝ) - 1) a := hp.2.1
          change p 1 = if side then (n : ℝ) else 0 at hp_face
          cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_face
          · exact not_int_of_mem_Ioo_unit hp1 0 (by simpa using hp_face)
          · exact not_int_of_mem_Ioo_unit hp1 n hp_face
        · have hp2 : p 2 = if upper then (b : ℝ) else (b : ℝ) - 1 := hp.2.2
          change p 2 = if side then (n : ℝ) else 0 at hp_face
          cases upper <;> cases side <;>
            simp only [↓reduceIte, Bool.false_eq_true] at hbound hp2 hp_face
          · linarith [hp2, hp_face, show (2 : ℝ) ≤ b from by exact_mod_cast hbound]
          · linarith [hp2, hp_face, show (b : ℝ) ≤ n from by exact_mod_cast hb₂,
              show (2 : ℝ) ≤ n from by exact_mod_cast hn]
          · exfalso; linarith [hp2, hp_face, show (1 : ℝ) ≤ b from by exact_mod_cast hb₁]
          · linarith [hp2, hp_face, show (b : ℝ) < n from by exact_mod_cast hbound]
    rcases hTouch _ hmem _ hU with hcube | ⟨B', hB'C, hB'ne, U', hU', hne⟩
    · exact absurd hcube hno_cube
    · obtain ⟨a', b', ha₁', ha₂', hb₁', hb₂', rfl⟩ := honly0 B' hB'C
      rw [mem_lateralFaceInteriors_beamAxis_iff hn 0 ha₁' ha₂' hb₁' hb₂'] at hU'
      rcases hU' with ⟨k', upper', rfl⟩
      have hdisj' := hDisj hmem hB'C hB'ne.symm
      have hj_eq := mem_axisLateralFaceInterior_inter_same_normal
        ha₁ ha₂ hb₁ hb₂ ha₁' ha₂' hb₁' hb₂' hdisj' hne
      have hk' : k' = k := Fin.succAbove_right_injective hj_eq.symm
      subst hk'
      rcases hne with ⟨p, hp, hp'⟩
      fin_cases k'
      · change p ∈ axisLateralFaceInterior n 0 a b 0 upper at hp
        change p ∈ axisLateralFaceInterior n 0 a' b' 0 upper' at hp'
        rw [axisLateralFaceInterior_zero, Set.mem_ofPred_eq] at hp hp'
        have hbeq : b' = b := (ne_of_mem_Ioo_unit hp.2.2 hp'.2.2).symm
        subst hbeq
        have hceq : (if upper then (a : ℝ) else (a : ℝ) - 1) =
            (if upper' then (a' : ℝ) else (a' : ℝ) - 1) := hp.2.1.symm.trans hp'.2.1
        have haeq : a' = if upper then a + 1 else a - 1 := by
          cases upper <;> cases upper' <;> simp only [↓reduceIte, Bool.false_eq_true] at hceq ⊢
          · exfalso
            have : a' = a := by exact_mod_cast (by linarith : (a' : ℝ) = a)
            subst this; exact hB'ne rfl
          · have h1 : (a' : ℝ) = a - 1 := by linarith
            have h2 : (a' : ℤ) = (a : ℤ) - 1 := by exact_mod_cast h1
            omega
          · exact_mod_cast (by linarith : (a' : ℝ) = a + 1)
          · exfalso
            have : a' = a := by exact_mod_cast (by linarith : (a' : ℝ) = a)
            subst this; exact hB'ne rfl
        subst haeq; exact hB'C
      · change p ∈ axisLateralFaceInterior n 0 a b 1 upper at hp
        change p ∈ axisLateralFaceInterior n 0 a' b' 1 upper' at hp'
        rw [axisLateralFaceInterior_one, Set.mem_ofPred_eq] at hp hp'
        have haeq : a' = a := (ne_of_mem_Ioo_unit hp.2.1 hp'.2.1).symm
        subst haeq
        have hceq : (if upper then (b : ℝ) else (b : ℝ) - 1) =
            (if upper' then (b' : ℝ) else (b' : ℝ) - 1) := hp.2.2.symm.trans hp'.2.2
        have hbeq : b' = if upper then b + 1 else b - 1 := by
          cases upper <;> cases upper' <;> simp only [↓reduceIte, Bool.false_eq_true] at hceq ⊢
          · exfalso
            have : b' = b := by exact_mod_cast (by linarith : (b' : ℝ) = b)
            subst this; exact hB'ne rfl
          · have h1 : (b' : ℝ) = b - 1 := by linarith
            have h2 : (b' : ℤ) = (b : ℤ) - 1 := by exact_mod_cast h1
            omega
          · exact_mod_cast (by linarith : (b' : ℝ) = b + 1)
          · exfalso
            have : b' = b := by exact_mod_cast (by linarith : (b' : ℝ) = b)
            subst this; exact hB'ne rfl
        subst hbeq; exact hB'C
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp h0
  obtain ⟨hB₀C, a₀, b₀, ha₀1, ha₀2, hb₀1, hb₀2, rfl⟩ := mem_axisBeams_iff.mp hB₀
  have ha_all : ∀ a, 1 ≤ a → a ≤ n → beamAxis n 0 a b₀ ∈ C := by
    intro a ha1 ha2
    by_cases hle : a ≤ a₀
    · have hdown : ∀ d, d ≤ a₀ - 1 → beamAxis n 0 (a₀ - d) b₀ ∈ C := by
        intro d hd; induction d with
        | zero => simpa using hB₀C
        | succ d ih =>
          have hs := hstep (by omega) (by omega) hb₀1 hb₀2 (ih (by omega)) 0 false (by simp; omega)
          simp only [↓reduceIte, Bool.false_eq_true] at hs
          convert hs using 3
      have h := hdown (a₀ - a) (by omega)
      convert h using 3; omega
    · have hup : ∀ d, a₀ + d ≤ n → beamAxis n 0 (a₀ + d) b₀ ∈ C := by
        intro d hd; induction d with
        | zero => simpa using hB₀C
        | succ d ih =>
          have hs := hstep (by omega) (by omega) hb₀1 hb₀2 (ih (by omega)) 0 true (by simp; omega)
          simp only [↓reduceIte] at hs
          convert hs using 3
      have h := hup (a - a₀) (by omega)
      convert h using 3; omega
  have hab_all : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → beamAxis n 0 a b ∈ C := by
    intro a b ha1 ha2 hb1 hb2
    by_cases hle : b ≤ b₀
    · have hdown : ∀ d, d ≤ b₀ - 1 → beamAxis n 0 a (b₀ - d) ∈ C := by
        intro d hd; induction d with
        | zero => simpa using ha_all a ha1 ha2
        | succ d ih =>
          have hs := hstep ha1 ha2 (by omega) (by omega) (ih (by omega)) 1 false (by simp; omega)
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Bool.false_eq_true] at hs
          convert hs using 3
      have h := hdown (b₀ - b) (by omega)
      convert h using 3; omega
    · have hup : ∀ d, b₀ + d ≤ n → beamAxis n 0 a (b₀ + d) ∈ C := by
        intro d hd; induction d with
        | zero => simpa using ha_all a ha1 ha2
        | succ d ih =>
          have hs := hstep ha1 ha2 (by omega) (by omega) (ih (by omega)) 1 true (by simp; omega)
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hs
          convert hs using 3
      have h := hup (b - b₀) (by omega)
      convert h using 3; omega
  have heq_set : axisBeams n 0 C =
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun ⟨a, b⟩ ↦ beamAxis n 0 a b := by
    ext B; constructor
    · intro hB
      obtain ⟨_, a, b, ha1, ha2, hb1, hb2, rfl⟩ := mem_axisBeams_iff.mp hB
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩, rfl⟩
    · intro hB
      rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
      exact mem_axisBeams_iff.mpr ⟨hab_all a b hab.1.1 hab.1.2 hab.2.1 hab.2.2,
        a, b, hab.1.1, hab.1.2, hab.2.1, hab.2.2, rfl⟩
  rw [heq_set, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]; ring
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h₁ h₂
    obtain ⟨_, rfl, rfl⟩ := beamAxis_injective_of_two_le hn
      h₁.1.1 h₁.1.2 h₁.2.1 h₁.2.2 h₂.1.1 h₂.1.2 h₂.2.1 h₂.2.2 heq
    rfl

/-- For every integer $n \ge 2$, any nonempty valid beam configuration in `cubeSolid n` satisfies
$3n \le 2 |C|$. -/
theorem three_mul_le_two_mul_card_of_isValidBeamConfig {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C)
    (hne : 0 < C.card) : 3 * n ≤ 2 * C.card := by
  let N0 := (axisBeams n 0 C).card
  let N1 := (axisBeams n 1 C).card
  let N2 := (axisBeams n 2 C).card
  have hsum : C.card = N0 + N1 + N2 :=
    card_eq_sum_axisBeams hn ((isValidBeamConfig_def n C).mp hC).1
  have hpair01 : 0 < N0 + N1 → n ≤ N0 + N1 := le_card_horizontal_of_nonempty hn hC
  have hpair12 : 0 < N1 + N2 → n ≤ N1 + N2 := by
    intro hpos
    let σ := Equiv.swap (0 : Fin 3) 2
    have hC' := isValidBeamConfig_permConfig σ hC
    have h0' : (axisBeams n 0 (permConfig σ C)).card = N2 := by
      rw [card_axisBeams_permConfig hn]; rfl
    have h1' : (axisBeams n 1 (permConfig σ C)).card = N1 := by
      rw [card_axisBeams_permConfig hn]; rfl
    have hres := le_card_horizontal_of_nonempty hn hC' (by rw [h0', h1']; omega)
    rw [h0', h1'] at hres; omega
  have hpair02 : 0 < N0 + N2 → n ≤ N0 + N2 := by
    intro hpos
    let σ := Equiv.swap (1 : Fin 3) 2
    have hC' := isValidBeamConfig_permConfig σ hC
    have h0' : (axisBeams n 0 (permConfig σ C)).card = N0 := by
      rw [card_axisBeams_permConfig hn]; rfl
    have h1' : (axisBeams n 1 (permConfig σ C)).card = N2 := by
      rw [card_axisBeams_permConfig hn]; rfl
    have hres := le_card_horizontal_of_nonempty hn hC' (by rw [h0', h1']; omega)
    rw [h0', h1'] at hres; omega
  by_cases h_two : (0 < N0 ∧ 0 < N1) ∨ (0 < N1 ∧ 0 < N2) ∨ (0 < N0 ∧ 0 < N2)
  · have h01 : n ≤ N0 + N1 := hpair01 (by rcases h_two with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    have h12 : n ≤ N1 + N2 := hpair12 (by rcases h_two with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    have h02 : n ≤ N0 + N2 := hpair02 (by rcases h_two with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    omega
  · push Not at h_two
    rcases h_two with ⟨h01, h12, h02⟩
    have hsq : C.card = n ^ 2 := by
      by_cases hN0 : 0 < N0
      · have hN1 : N1 = 0 := by omega
        have hN2 : N2 = 0 := by omega
        have h0eq := card_beamX_eq_sq_of_only_x hn hC hN1 hN2 hN0
        omega
      · by_cases hN1 : 0 < N1
        · have hN0z : N0 = 0 := by omega
          have hN2z : N2 = 0 := by omega
          let σ := Equiv.swap (0 : Fin 3) 1
          have hC' := isValidBeamConfig_permConfig σ hC
          have h0' : (axisBeams n 0 (permConfig σ C)).card = N1 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h1' : (axisBeams n 1 (permConfig σ C)).card = N0 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h2' : (axisBeams n 2 (permConfig σ C)).card = N2 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h1eq := card_beamX_eq_sq_of_only_x hn hC'
            (by rw [h1']; exact hN0z) (by rw [h2']; exact hN2z) (by rw [h0']; exact hN1)
          rw [h0'] at h1eq; omega
        · have hN0z : N0 = 0 := by omega
          have hN1z : N1 = 0 := by omega
          have hN2 : 0 < N2 := by omega
          let σ := Equiv.swap (0 : Fin 3) 2
          have hC' := isValidBeamConfig_permConfig σ hC
          have h0' : (axisBeams n 0 (permConfig σ C)).card = N2 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h1' : (axisBeams n 1 (permConfig σ C)).card = N1 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h2' : (axisBeams n 2 (permConfig σ C)).card = N0 := by
            rw [card_axisBeams_permConfig hn]; rfl
          have h2eq := card_beamX_eq_sq_of_only_x hn hC'
            (by rw [h1']; exact hN1z) (by rw [h2']; exact hN0z) (by rw [h0']; exact hN2)
          rw [h0'] at h2eq; omega
    have hnsq : 3 * n ≤ 2 * n ^ 2 := by nlinarith
    omega

/-- For any positive even integer $n$, every nonempty valid beam configuration in `cubeSolid n`
contains at least $3n/2$ beams. -/
theorem three_mul_div_two_le_card_of_isValidBeamConfig {n : ℕ} (hn : 0 < n) (heven : Even n)
    {C : Finset (Set (EuclideanSpace ℝ (Fin 3)))} (hC : IsValidBeamConfig n C)
    (hne : 0 < C.card) :
    3 * n / 2 ≤ C.card := by
  obtain ⟨m, rfl⟩ := heven
  have h2m : 2 ≤ m + m := by omega
  have h := three_mul_le_two_mul_card_of_isValidBeamConfig h2m hC hne
  omega

/-- For every positive even integer $n$, the smallest positive number of beams in a valid beam
configuration in `cubeSolid n` is $3n/2$. -/
theorem isLeast_validBeamConfig_card {n : ℕ} (hn : 0 < n) (heven : Even n) :
    IsLeast {k : ℕ | 0 < k ∧ ∃ C, IsValidBeamConfig n C ∧ C.card = k} (3 * n / 2) := by
  refine ⟨⟨by obtain ⟨m, rfl⟩ := heven; omega, bajnokBeamConfig n,
    isValidBeamConfig_bajnokBeamConfig hn heven, card_bajnokBeamConfig hn heven⟩, ?_⟩
  rintro k ⟨hk, C, hC, rfl⟩
  exact three_mul_div_two_le_card_of_isValidBeamConfig hn heven hC hk

/-- For a $2020 \times 2020 \times 2020$ cube, the smallest positive number of beams in a valid
beam configuration is $3030$. -/
theorem isLeast_validBeamConfig_card_2020 :
    IsLeast {k : ℕ | 0 < k ∧ ∃ C, IsValidBeamConfig 2020 C ∧ C.card = k} 3030 := by
  have h := isLeast_validBeamConfig_card (n := 2020) (by decide) ⟨1010, rfl⟩
  simpa using h

end Papers.arxiv_2404_11639
