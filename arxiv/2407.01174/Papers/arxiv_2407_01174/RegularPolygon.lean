module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, "A problem of
   Erd\H{o}s about rich distances", arXiv:2407.01174, https://arxiv.org/abs/2407.01174v3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01174.Defs
public import PaperLib.Geometry.Polygon.Regular.Basic

/-!
# Regular Polygons and Exact Distance Multiplicities (Claim 2.1)

Formalization of Claim `\label{claim:mgon}` from Bhowmick (`arXiv:2407.01174`): in a regular
`m`-gon (`3 ≤ m`), `⌊(m - 1) / 2⌋` distinct distances each occur exactly `m` times among unordered
vertex pairs. All results are established under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_01174.regularStepDist`: chord distance between vertices separated by `k`
  steps on a regular `m`-gon of circumradius `r`.
* `Papers.arxiv_2407_01174.regularPolygonFinset`: vertex finset of `Polygon.regular m c r θ₀`.
* `Papers.arxiv_2407_01174.dist_regular_vertices`,
  `Papers.arxiv_2407_01174.dist_regular_step`: exact chord distance formulas.
* `Papers.arxiv_2407_01174.strictMonoOn_regularStepDist`,
  `Papers.arxiv_2407_01174.dist_regular_eq_regularStepDist_iff`: strict monotonicity of step
  distances and exact characterization of vertex pairs attaining `regularStepDist m r k`.
* `Papers.arxiv_2407_01174.distMultiplicity_regularPolygonFinset`,
  `Papers.arxiv_2407_01174.regularPolygonDistances`,
  `Papers.arxiv_2407_01174.claim_regular_mgon_canonical`,
  `Papers.arxiv_2407_01174.claim_regular_mgon`,
  `Papers.arxiv_2407_01174.claim_regular_mgon_all`: exact multiplicity `m` and Claim 2.1 for
  canonical, arbitrary injective regular, and all `m : ℕ`.

## Source correspondence

* Bhowmick, *A problem of Erd\H{o}s about rich distances*, `arXiv:2407.01174`
  (`main.tex`), Section 2, Claim `\label{claim:mgon}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_01174

open scoped EuclideanGeometry

section RegularStepAndFinset

/-- Chord distance between vertices separated by `k` steps in a regular `m`-gon of circumradius
`r`. -/
noncomputable def regularStepDist (m : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  2 * r * Real.sin (Real.pi * k / m)

/-- Definitional expansion of `regularStepDist`. -/
theorem regularStepDist_def (m : ℕ) (r : ℝ) :
    regularStepDist m r = fun (k : ℕ) ↦ 2 * r * Real.sin (Real.pi * k / m) := by rfl

/-- Evaluation of `regularStepDist` at step `k`. -/
@[simp, grind =]
theorem regularStepDist_apply (m : ℕ) (r : ℝ) (k : ℕ) :
    regularStepDist m r k = 2 * r * Real.sin (Real.pi * k / m) := by rfl

/-- Positivity of `regularStepDist m r k` for `3 ≤ m`, `0 < r`, `1 ≤ k`, and `2 * k < m`. -/
theorem regularStepDist_pos {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k < m) : 0 < regularStepDist m r k := by
  rw [regularStepDist_apply]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlt : Real.pi * k / m < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hkm : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
    nlinarith [Real.pi_pos]
  exact mul_pos (by positivity)
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hk_pos) hm_pos) hlt)

private lemma pi_mul_div_mem_Icc (m t : ℕ) (hm : 0 < m) (ht : 2 * t ≤ m) :
    Real.pi * t / m ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨le_trans (neg_nonpos.mpr (div_nonneg Real.pi_pos.le zero_le_two)) (by positivity), ?_⟩
  rw [div_le_div_iff₀ hm_pos two_pos]
  have ht' : 2 * (t : ℝ) ≤ m := by exact_mod_cast ht
  nlinarith [Real.pi_pos]

/-- `regularStepDist m r` is strictly increasing on `Set.Icc 1 ((m - 1) / 2)` for `3 ≤ m` and
`0 < r`. -/
theorem strictMonoOn_regularStepDist {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (regularStepDist m r) (Set.Icc 1 ((m - 1) / 2)) := by
  intro a ha b hb hab
  rw [regularStepDist_apply, regularStepDist_apply]
  have hm_pos : (0 : ℝ) < m := by positivity
  have ha_mem := pi_mul_div_mem_Icc m a (by omega) (by have := ha.2; omega)
  have hb_mem := pi_mul_div_mem_Icc m b (by omega) (by have := hb.2; omega)
  have hlt : Real.pi * a / m < Real.pi * b / m :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hab) Real.pi_pos) hm_pos
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ha_mem hb_mem hlt) (by positivity)

/-- Finite vertex set of the canonical regular `m`-gon `Polygon.regular m c r θ₀`. -/
noncomputable def regularPolygonFinset (m : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (Polygon.regular m c r θ₀)

/-- Definitional expansion of `regularPolygonFinset`. -/
theorem regularPolygonFinset_def (m : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularPolygonFinset m c r θ₀ = Finset.univ.image (Polygon.regular m c r θ₀) := by rfl

/-- Membership characterization for `regularPolygonFinset`. -/
@[simp, grind =]
theorem mem_regularPolygonFinset_iff {m : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ regularPolygonFinset m c r θ₀ ↔ ∃ i : Fin m, Polygon.regular m c r θ₀ i = x := by
  rw [regularPolygonFinset_def, Finset.mem_image]
  simp

/-- Coercion of `regularPolygonFinset m c r θ₀` to `Set` equals `Polygon.vertexSet`. -/
theorem coe_regularPolygonFinset (m : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    (regularPolygonFinset m c r θ₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      (Polygon.regular m c r θ₀).vertexSet := by
  ext x
  simp [Polygon.mem_vertexSet_iff]

/-- The vertex map `Polygon.regular m c r θ₀` is injective for `3 ≤ m` and `0 < r`. -/
theorem injective_regular {m : ℕ} (hm : 3 ≤ m) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) : Function.Injective (Polygon.regular m c r θ₀) :=
  (Polygon.isStrictlyPosConvex_regular hm c hr θ₀).injective

/-- Cardinality of `regularPolygonFinset m c r θ₀` equals `m` for `3 ≤ m` and `0 < r`. -/
theorem card_regularPolygonFinset {m : ℕ} (hm : 3 ≤ m) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regularPolygonFinset m c r θ₀).card = m := by
  rw [regularPolygonFinset_def,
    Finset.card_image_of_injective _ (injective_regular hm c hr θ₀), Finset.card_fin]

end RegularStepAndFinset

section ChordDistances

/-- Shortest cyclic step count between vertex indices `i` and `j` modulo `m`. -/
private def arcSteps (m : ℕ) (i j : Fin m) : ℕ :=
  min ((j.val + m - i.val) % m) ((i.val + m - j.val) % m)

private lemma arcSteps_symm (m : ℕ) (i j : Fin m) : arcSteps m i j = arcSteps m j i :=
  min_comm _ _

private lemma two_mul_arcSteps_le {m : ℕ} (i j : Fin m) : 2 * arcSteps m i j ≤ m := by
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · have h1 : (j.val + m - i.val) % m = j.val - i.val := by
      rw [show j.val + m - i.val = m + (j.val - i.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + m - j.val) % m = m - (j.val - i.val) := by
      rw [show i.val + m - j.val = m - (j.val - i.val) by omega, Nat.mod_eq_of_lt (by omega)]
    dsimp [arcSteps]; rw [h1, h2]; omega
  · have h1 : (j.val + m - i.val) % m = 0 := by
      rw [show j.val + m - i.val = m by omega, Nat.mod_self]
    dsimp [arcSteps]; rw [h1]; omega
  · have h1 : (j.val + m - i.val) % m = m - (i.val - j.val) := by
      rw [show j.val + m - i.val = m - (i.val - j.val) by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + m - j.val) % m = i.val - j.val := by
      rw [show i.val + m - j.val = m + (i.val - j.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    dsimp [arcSteps]; rw [h1, h2]; omega

/-- Exact Euclidean distance between vertices `i` and `j` of `Polygon.regular m c r θ₀`
(`0 ≤ r`). -/
theorem dist_regular_vertices (m : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (i j : Fin m) :
    dist (Polygon.regular m c r θ₀ i) (Polygon.regular m c r θ₀ j) =
      2 * r * |Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / m)| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Real.dist_eq, Polygon.regular_apply, Fin.isValue, ↓reduceIte, h10,
    add_sub_add_left_eq_sub, mul_pow, sq_abs]
  set α : ℝ := θ₀ + 2 * Real.pi * (i : ℕ) / m
  set β : ℝ := θ₀ + 2 * Real.pi * (j : ℕ) / m
  set δ : ℝ := Real.pi * ((i : ℝ) - (j : ℝ)) / m
  have hcos_sub : Real.cos α * Real.cos β + Real.sin α * Real.sin β = Real.cos (2 * δ) := by
    rw [← show α - β = 2 * δ by dsimp [α, β, δ]; ring, Real.cos_sub]
  have hcos_two : Real.cos (2 * δ) = 1 - 2 * Real.sin δ ^ 2 := by
    rw [Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq δ]
  nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β, sq_nonneg r]

private lemma dist_regular_vertices_eq_arcSteps_of_le {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) {i j : Fin m}
    (hij : i.val ≤ j.val) :
    dist (Polygon.regular m c r θ₀ i) (Polygon.regular m c r θ₀ j) =
      regularStepDist m r (arcSteps m i j) := by
  rw [dist_regular_vertices m c hr θ₀ i j, regularStepDist_apply]
  congr 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  rcases eq_or_lt_of_le hij with heq | hlt
  · have has : arcSteps m i j = 0 := by
      dsimp [arcSteps]
      rw [show j.val + m - i.val = m by omega, Nat.mod_self, Nat.zero_min]
    rw [heq, has]; simp
  · set d₁ : ℕ := j.val - i.val
    set d₂ : ℕ := m - d₁
    have hd₁_lt : d₁ < m := by omega
    have hd₂_lt : d₂ < m := by omega
    have hm1 : (j.val + m - i.val) % m = d₁ := by
      rw [show j.val + m - i.val = m + d₁ by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hd₁_lt]
    have hm2 : (i.val + m - j.val) % m = d₂ := by
      rw [show i.val + m - j.val = d₂ by omega, Nat.mod_eq_of_lt hd₂_lt]
    have hdiff : (i : ℝ) - (j : ℝ) = -(d₁ : ℝ) := by
      have : (j : ℝ) - (i : ℝ) = (d₁ : ℝ) := by exact_mod_cast (by omega : j.val - i.val = d₁)
      linarith
    have hsin_nonneg : ∀ t : ℕ, t ≤ m → 0 ≤ Real.sin (Real.pi * (t : ℝ) / m) := fun t ht ↦
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_iff₀ hm_pos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht)
          Real.pi_pos.le))
    by_cases hle : d₁ ≤ d₂
    · have has : arcSteps m i j = d₁ := by dsimp [arcSteps]; rw [hm1, hm2, min_eq_left hle]
      rw [has, hdiff, mul_neg, neg_div, Real.sin_neg, abs_neg,
        abs_of_nonneg (hsin_nonneg d₁ hd₁_lt.le)]
    · have has : arcSteps m i j = d₂ := by
        dsimp [arcSteps]; rw [hm1, hm2, min_eq_right (by omega : d₂ ≤ d₁)]
      have hd₁_eq : (d₁ : ℝ) = (m : ℝ) - (d₂ : ℝ) := by
        rw [show d₁ = m - d₂ by omega, Nat.cast_sub hd₂_lt.le]
      have hang : Real.pi * ((i : ℝ) - (j : ℝ)) / m = -(Real.pi - Real.pi * (d₂ : ℝ) / m) := by
        rw [hdiff, hd₁_eq]; field_simp [hm0]
      rw [has, hang, Real.sin_neg, abs_neg, Real.sin_pi_sub,
        abs_of_nonneg (hsin_nonneg d₂ hd₂_lt.le)]

private lemma dist_regular_vertices_eq_arcSteps {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) (i j : Fin m) :
    dist (Polygon.regular m c r θ₀ i) (Polygon.regular m c r θ₀ j) =
      regularStepDist m r (arcSteps m i j) := by
  rcases le_total i.val j.val with hij | hji
  · exact dist_regular_vertices_eq_arcSteps_of_le hm c hr θ₀ hij
  · rw [dist_comm, arcSteps_symm]
    exact dist_regular_vertices_eq_arcSteps_of_le hm c hr θ₀ hji

private lemma arcSteps_step {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < m) (i : Fin m) :
    arcSteps m i ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩ = k := by
  have hk_lt : k < m := by omega
  dsimp [arcSteps]
  rcases lt_or_ge (i.val + k) m with hik | hik
  · rw [Nat.mod_eq_of_lt hik, show i.val + k + m - i.val = m + k by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hk_lt, show i.val + m - (i.val + k) = m - k by omega,
      Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]
  · have hmod : (i.val + k) % m = i.val + k - m := by
      rw [Nat.mod_eq_sub_mod hik, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.val + k - m + m - i.val = k by omega, Nat.mod_eq_of_lt hk_lt,
      show i.val + m - (i.val + k - m) = m + (m - k) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]

private lemma arcSteps_eq_iff {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < m) (i j : Fin m) :
    arcSteps m i j = k ↔ j.val = (i.val + k) % m ∨ i.val = (j.val + k) % m := by
  constructor
  · intro has
    have hcases : (j.val + m - i.val) % m = k ∨ (i.val + m - j.val) % m = k := by
      dsimp [arcSteps] at has
      rcases le_total ((j.val + m - i.val) % m) ((i.val + m - j.val) % m) with h | h
      · exact Or.inl (by rwa [min_eq_left h] at has)
      · exact Or.inr (by rwa [min_eq_right h] at has)
    have hstep : ∀ a b : Fin m, (b.val + m - a.val) % m = k → b.val = (a.val + k) % m := by
      intro a b hab
      by_cases hle : a.val ≤ b.val
      · rw [show b.val + m - a.val = m + (b.val - a.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hab
        rw [show a.val + k = b.val by omega, Nat.mod_eq_of_lt b.isLt]
      · rw [Nat.mod_eq_of_lt (by omega)] at hab
        rw [show a.val + k = b.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    rcases hcases with h | h
    · exact Or.inl (hstep i j h)
    · exact Or.inr (hstep j i h)
  · rintro (hj | hi)
    · rw [show j = ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hj,
        arcSteps_step hk1 hk2 i]
    · rw [arcSteps_symm,
        show i = ⟨(j.val + k) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hi,
        arcSteps_step hk1 hk2 j]

/-- Distance between vertices separated by `k` cyclic steps in `Polygon.regular m c r θ₀`
equals `regularStepDist m r k` (`3 ≤ m`, `0 ≤ r`, `1 ≤ k`, `2 * k < m`). -/
theorem dist_regular_step {m : ℕ} (hm : 3 ≤ m) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < m) (i : Fin m) :
    dist (Polygon.regular m c r θ₀ i)
      (Polygon.regular m c r θ₀ ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩) =
      regularStepDist m r k := by
  rw [dist_regular_vertices_eq_arcSteps (by omega) c hr θ₀, arcSteps_step hk1 hk2 i]

/-- Exact characterization of pairs `(i, j)` in `Polygon.regular m c r θ₀` realizing
`regularStepDist m r k` (`3 ≤ m`, `0 < r`, `1 ≤ k`, `2 * k < m`). -/
theorem dist_regular_eq_regularStepDist_iff {m : ℕ} (hm : 3 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : 2 * k < m) (i j : Fin m) :
    dist (Polygon.regular m c r θ₀ i) (Polygon.regular m c r θ₀ j) =
      regularStepDist m r k ↔ j.val = (i.val + k) % m ∨ i.val = (j.val + k) % m := by
  rw [dist_regular_vertices_eq_arcSteps (by omega) c hr.le θ₀ i j, regularStepDist_apply,
    regularStepDist_apply, ← arcSteps_eq_iff hk1 hk2 i j]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hr2 : (2 * r) ≠ 0 := by positivity
  have hpi : Real.pi / m ≠ 0 := (div_pos Real.pi_pos hm_pos).ne'
  have hδ_mem := pi_mul_div_mem_Icc m (arcSteps m i j) (by omega) (two_mul_arcSteps_le i j)
  have hk_mem := pi_mul_div_mem_Icc m k (by omega) hk2.le
  constructor
  · intro h
    have hsin : Real.sin (Real.pi * (arcSteps m i j : ℝ) / m) = Real.sin (Real.pi * k / m) :=
      mul_left_cancel₀ hr2 h
    have hang : Real.pi * (arcSteps m i j : ℝ) / m = Real.pi * k / m :=
      Real.injOn_sin hδ_mem hk_mem hsin
    have hcast : (arcSteps m i j : ℝ) = (k : ℝ) := by
      rw [show Real.pi * (arcSteps m i j : ℝ) / m = (Real.pi / m) * arcSteps m i j by ring,
        show Real.pi * (k : ℝ) / m = (Real.pi / m) * k by ring] at hang
      exact mul_left_cancel₀ hpi hang
    exact_mod_cast hcast
  · intro h
    rw [h]

end ChordDistances

section MultiplicityAndClaim

private lemma add_mod_ne_self {m a t : ℕ} (ha : a < m) (ht1 : 1 ≤ t) (ht2 : t < m) :
    (a + t) % m ≠ a := by
  intro h
  by_cases hlt : a + t < m
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma add_mod_inj_left {m a b t : ℕ} (ha : a < m) (hb : b < m) (ht : t < m)
    (h : (a + t) % m = (b + t) % m) : a = b := by
  rcases lt_or_ge (a + t) m with ha' | ha' <;> rcases lt_or_ge (b + t) m with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hb',
      Nat.mod_eq_of_lt (by omega)] at h; omega

/-- For `3 ≤ m`, `0 < r`, and `1 ≤ k ≤ (m - 1) / 2`, the distance `regularStepDist m r k`
occurs with exact multiplicity `m` in `regularPolygonFinset m c r θ₀`. -/
theorem distMultiplicity_regularPolygonFinset {m : ℕ} (hm : 3 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ (m - 1) / 2) :
    distMultiplicity (regularPolygonFinset m c r θ₀) (regularStepDist m r k) = m := by
  classical
  have hk2' : 2 * k < m := by omega
  let poly := Polygon.regular m c r θ₀
  have hinj : Function.Injective poly := injective_regular hm c hr θ₀
  let step : Fin m → Fin m := fun i ↦ ⟨(i.val + k) % m, Nat.mod_lt _ (by omega)⟩
  let f : Fin m → Finset (EuclideanSpace ℝ (Fin 2)) := fun i ↦ {poly i, poly (step i)}
  have hstep_ne : ∀ i : Fin m, step i ≠ i := fun i hi ↦
    add_mod_ne_self i.isLt hk1 (by omega) (congrArg Fin.val hi)
  have hstep_inj : Function.Injective step := fun i j hij ↦
    Fin.ext (add_mod_inj_left i.isLt j.isLt (by omega) (congrArg Fin.val hij))
  have hstep_invol_false : ∀ i : Fin m, step (step i) ≠ i := by
    intro i hi
    have hval : ((i.val + k) % m + k) % m = i.val := congrArg Fin.val hi
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k < m), Nat.mod_mod] at hval
    have hval' : (i.val + 2 * k) % m = i.val := by simpa [two_mul, add_assoc] using hval
    exact add_mod_ne_self i.isLt (by omega) hk2' hval'
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi_mem : poly i ∈ f j := hij ▸ by simp [f]
    have hsi_mem : poly (step i) ∈ f j := hij ▸ by simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi_mem hsi_mem
    rcases hi_mem with h1 | h1
    · exact hinj h1
    · have hij' : i = step j := hinj h1
      rcases hsi_mem with h2 | h2
      · exact False.elim (hstep_invol_false j (by rw [← hij', hinj h2]))
      · exact hstep_inj (hinj h2)
  have hpairs :
      distPairs (regularPolygonFinset m c r θ₀) (regularStepDist m r k) =
        Finset.univ.image f := by
    ext p
    constructor
    · intro hp
      rcases mem_distPairs_iff.mp hp with ⟨hsub, hcard, x, hx, y, hy, hxy, hdist⟩
      obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp (hsub hx)
      obtain ⟨j, rfl⟩ := mem_regularPolygonFinset_iff.mp (hsub hy)
      have hp_eq : ({poly i, poly j} : Finset (EuclideanSpace ℝ (Fin 2))) = p :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
          (by rw [hcard, Finset.card_pair hxy])
      have hchar := (dist_regular_eq_regularStepDist_iff hm c hr θ₀ hk1 hk2' i j).mp hdist
      rw [Finset.mem_image]
      rcases hchar with hj_step | hi_step
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        have hstep_eq : step i = j := Fin.ext hj_step.symm
        rw [← hp_eq, ← hstep_eq]
      · refine ⟨j, Finset.mem_univ j, ?_⟩
        have hstep_eq : step j = i := Fin.ext hi_step.symm
        rw [← hp_eq, Finset.pair_comm, ← hstep_eq]
    · rintro hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      refine pair_mem_distPairs_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · exact mem_regularPolygonFinset_iff.mpr ⟨i, rfl⟩
      · exact mem_regularPolygonFinset_iff.mpr ⟨step i, rfl⟩
      · exact hinj.ne (hstep_ne i).symm
      · exact dist_regular_step hm c hr.le θ₀ hk1 hk2' i
  rw [distMultiplicity_def, hpairs, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- The `(m - 1) / 2` step distances appearing `m` times in a regular `m`-gon of
circumradius `r`. -/
noncomputable def regularPolygonDistances (m : ℕ) (r : ℝ) : Finset ℝ :=
  (Finset.Icc 1 ((m - 1) / 2)).image (regularStepDist m r)

/-- Definitional expansion of `regularPolygonDistances`. -/
theorem regularPolygonDistances_def (m : ℕ) (r : ℝ) :
    regularPolygonDistances m r = (Finset.Icc 1 ((m - 1) / 2)).image (regularStepDist m r) :=
  by rfl

/-- Membership characterization for `regularPolygonDistances`. -/
theorem mem_regularPolygonDistances_iff {m : ℕ} {r d : ℝ} :
    d ∈ regularPolygonDistances m r ↔
      ∃ k, 1 ≤ k ∧ k ≤ (m - 1) / 2 ∧ regularStepDist m r k = d := by
  rw [regularPolygonDistances_def, Finset.mem_image]
  simp [Finset.mem_Icc, and_assoc]

/-- Cardinality of `regularPolygonDistances m r` equals `(m - 1) / 2` for `3 ≤ m` and
`0 < r`. -/
theorem card_regularPolygonDistances {m : ℕ} (hm : 3 ≤ m) {r : ℝ} (hr : 0 < r) :
    (regularPolygonDistances m r).card = (m - 1) / 2 := by
  rw [regularPolygonDistances_def, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]
    omega
  · rw [Finset.coe_Icc]
    exact (strictMonoOn_regularStepDist hm hr).injOn

/-- Claim 2.1 for the canonical regular `m`-gon `Polygon.regular m c r θ₀`:
`(m - 1) / 2` distinct distances each occur with exact multiplicity `m`. -/
theorem claim_regular_mgon_canonical {m : ℕ} (hm : 3 ≤ m) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    ∃ D : Finset ℝ, D.card = (m - 1) / 2 ∧
      ∀ d ∈ D, distMultiplicity (regularPolygonFinset m c r θ₀) d = m := by
  refine ⟨regularPolygonDistances m r, card_regularPolygonDistances hm hr, fun d hd ↦ ?_⟩
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_regularPolygonDistances_iff.mp hd
  exact distMultiplicity_regularPolygonFinset hm c hr θ₀ hk1 hk2

/-- Rich-distance formulation of Claim 2.1 for `regularPolygonFinset m c r θ₀`. -/
theorem hasRichDistances_regularPolygonFinset {m : ℕ} (hm : 3 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    HasRichDistances (regularPolygonFinset m c r θ₀) ((m - 1) / 2) m := by
  obtain ⟨D, hcard, hmult⟩ := claim_regular_mgon_canonical hm c hr θ₀
  exact hasRichDistances_iff.mpr ⟨D, hcard.ge, fun d hd ↦ (hmult d hd).ge⟩

private lemma pos_radius_of_injective_regular {m : ℕ} (hm : 3 ≤ m)
    {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr : 0 ≤ r)
    (hinj : Function.Injective (Polygon.regular m c r θ₀)) : 0 < r := by
  by_contra hr_le
  have hr0 : r = 0 := le_antisymm (le_of_not_gt hr_le) hr
  subst hr0
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  have h0 : Polygon.regular m c 0 θ₀ i₀ = c :=
    dist_eq_zero.mp (Polygon.dist_regular_center m c le_rfl θ₀ i₀)
  have h1 : Polygon.regular m c 0 θ₀ i₁ = c :=
    dist_eq_zero.mp (Polygon.dist_regular_center m c le_rfl θ₀ i₁)
  exact hne (hinj (h0.trans h1.symm))

/-- Claim 2.1 for any injective regular `m`-gon
(`Polygon.IsRegular EuclideanGeometry.stdPlaneOrientation poly`, `3 ≤ m`): its vertex set `S` has
cardinality `m` and admits `(m - 1) / 2` distinct positive distances in `S.distances`, each
occurring with exact multiplicity `m`. -/
theorem claim_regular_mgon {m : ℕ} (hm : 3 ≤ m)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hinj : Function.Injective poly) :
    (Finset.univ.image poly).card = m ∧
      ∃ D : Finset ℝ, D.card = (m - 1) / 2 ∧
        (∀ d ∈ D, d ∈ ((Finset.univ.image poly : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))).distances ∧ 0 < d) ∧
        ∀ d ∈ D, distMultiplicity (Finset.univ.image poly) d = m := by
  have hcardS : (Finset.univ.image poly).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  refine ⟨hcardS, ?_⟩
  have hcanon : ∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
      0 < r ∧ Finset.univ.image poly = regularPolygonFinset m c r θ₀ := by
    rcases Polygon.isRegular_iff_exists_regular.mp hreg with
      ⟨c, r, θ₀, hr, hpoly⟩ | ⟨c, r, θ₀, hr, hrev⟩
    · have hinj' : Function.Injective (Polygon.regular m c r θ₀) := by
        rw [← hpoly]
        exact hinj
      have hr_pos : 0 < r := pos_radius_of_injective_regular hm hr hinj'
      refine ⟨c, r, θ₀, hr_pos, ?_⟩
      rw [hpoly, regularPolygonFinset_def]
    · have hinj_rev : Function.Injective (Polygon.regular m c r θ₀) := by
        rw [← hrev]
        intro i j hij
        rw [Polygon.reverse_apply, Polygon.reverse_apply] at hij
        exact neg_inj.mp (hinj hij)
      have hr_pos : 0 < r := pos_radius_of_injective_regular hm hr hinj_rev
      refine ⟨c, r, θ₀, hr_pos, ?_⟩
      apply Finset.coe_injective
      rw [coe_regularPolygonFinset, ← hrev, Polygon.vertexSet_reverse, Polygon.vertexSet_def]
      ext x
      simp
  obtain ⟨c, r, θ₀, hr_pos, hS⟩ := hcanon
  obtain ⟨D, hDcard, hDmult⟩ := claim_regular_mgon_canonical hm c hr_pos θ₀
  refine ⟨D, hDcard, fun d hd ↦ ?_, fun d hd ↦ by rw [hS]; exact hDmult d hd⟩
  have hm_pos : 0 < distMultiplicity (Finset.univ.image poly) d := by
    rw [hS, hDmult d hd]
    omega
  have hmem : d ∈ ((Finset.univ.image poly : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).distances :=
    mem_distances_of_distMultiplicity_pos hm_pos
  exact ⟨hmem, Set.distances_pos hmem⟩

/-- Claim 2.1 for all `m : ℕ`: for every `m`, there exists an `m`-point
set in the Euclidean plane with `(m - 1) / 2` distinct distances each appearing `m` times. -/
theorem claim_regular_mgon_all (m : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = m ∧
      ∃ D : Finset ℝ, D.card = (m - 1) / 2 ∧
        ∀ d ∈ D, distMultiplicity S d = m := by
  by_cases hm : 3 ≤ m
  · obtain ⟨D, hDcard, hDmult⟩ := claim_regular_mgon_canonical hm 0 zero_lt_one 0
    exact ⟨regularPolygonFinset m 0 1 0, card_regularPolygonFinset hm 0 zero_lt_one 0,
      D, hDcard, hDmult⟩
  · have hm_div : (m - 1) / 2 = 0 := by omega
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hv₀ : v₀ ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0
    have hinj : Function.Injective (fun i : ℕ ↦ (i : ℝ) • v₀) := fun a b hab ↦ by
      exact_mod_cast smul_left_injective ℝ hv₀ hab
    refine ⟨(Finset.range m).image (fun i : ℕ ↦ (i : ℝ) • v₀), ?_, ∅, by simp [hm_div], by simp⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

end MultiplicityAndClaim

end Papers.arxiv_2407_01174
