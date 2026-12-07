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
# Non-Overlapping Reflection Chains of Regular Polygons

Constructs a sequence `P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))` of isometric copies of a unit
regular `p`-gon (`3 ≤ p`) such that each `P j` (`1 ≤ j`) shares exactly two vertices with
`(Finset.range j).biUnion P`, treating `p = 3`, even `p ≥ 4`, and odd `p ≥ 5` under standard
Lean axioms (`baseVerts`, `exists_reflection_chain_three`, `exists_reflection_chain_even`,
`exists_reflection_chain_odd`, `exists_reflection_polygon_chain`; `arXiv:2407.01174` Section 3).
-/

public section

namespace Papers.arxiv_2407_01174

open scoped RealInnerProductSpace

section BaseAndPlanarHelpers

/-- The vertex set of the canonical unit regular `p`-gon centered at the origin. -/
noncomputable def baseVerts (p : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (Polygon.regular p 0 1 0)

/-- Definitional expansion of `baseVerts`. -/
theorem baseVerts_def (p : ℕ) :
    baseVerts p = Finset.univ.image (Polygon.regular p 0 1 0) := by rfl

/-- Membership characterization for `baseVerts`. -/
@[simp, grind =]
theorem mem_baseVerts_iff {p : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ baseVerts p ↔ ∃ k : Fin p, Polygon.regular p 0 1 0 k = x := by
  rw [baseVerts_def, Finset.mem_image]; simp

/-- The vertex map `Polygon.regular p 0 1 0` is injective whenever `3 ≤ p`. -/
theorem regular_zero_one_zero_injective {p : ℕ} (hp : 3 ≤ p) :
    Function.Injective (Polygon.regular p 0 1 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  exact (Polygon.isStrictlyPosConvex_regular hp 0 one_pos 0).injective

/-- For `3 ≤ p`, `baseVerts p` has cardinality `p`. -/
theorem card_baseVerts {p : ℕ} (hp : 3 ≤ p) : (baseVerts p).card = p := by
  rw [baseVerts_def, Finset.card_image_of_injective _ (regular_zero_one_zero_injective hp),
    Finset.card_fin]

private lemma toLp2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> [exact h0; exact h1]

private lemma isometry_of_coord_sq {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (f x 0 - f y 0) ^ 2 + (f x 1 - f y 1) ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :
    Isometry f := by
  refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simpa only [PiLp.sub_apply] using h x y

private lemma inter_biUnion_range_eq_prev {α : Type*} [DecidableEq α] (P : ℕ → Finset α)
    {j : ℕ} (hj : 1 ≤ j) (hdisj : ∀ i, i + 2 ≤ j → Disjoint (P i) (P j)) :
    P j ∩ (Finset.range j).biUnion P = P j ∩ P (j - 1) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨fun ⟨hxj, i, hij, hxi⟩ ↦ ⟨hxj, ?_⟩, fun ⟨hxj, hxp⟩ ↦ ⟨hxj, j - 1, by omega, hxp⟩⟩
  by_cases h : i = j - 1
  · rwa [← h]
  · exact absurd hxj (Finset.disjoint_left.mp (hdisj i (by omega)) hxi)

private lemma mem_image_baseVerts {p : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    f (Polygon.regular p 0 1 0 k) ∈ (baseVerts p).image f :=
  Finset.mem_image_of_mem _ (mem_baseVerts_iff.mpr ⟨k, rfl⟩)

private lemma card_inter_eq_two_of_sep {p : ℕ} (hp : 3 ≤ p)
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Function.Injective f)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ) {a b : Fin p} (hab : a ≠ b)
    (hlo : ∀ k : Fin p, c ≤ φ (f (Polygon.regular p 0 1 0 k)))
    (heq : ∀ k : Fin p, φ (f (Polygon.regular p 0 1 0 k)) = c → k = a ∨ k = b)
    (hhi : ∀ k : Fin p, φ (g (Polygon.regular p 0 1 0 k)) ≤ c)
    (ha : f (Polygon.regular p 0 1 0 a) ∈ (baseVerts p).image g)
    (hb : f (Polygon.regular p 0 1 0 b) ∈ (baseVerts p).image g) :
    ((baseVerts p).image f ∩ (baseVerts p).image g).card = 2 := by
  have hinter : (baseVerts p).image f ∩ (baseVerts p).image g =
      {f (Polygon.regular p 0 1 0 a), f (Polygon.regular p 0 1 0 b)} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hvf, hvg⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, hkf, rfl⟩ := Finset.mem_image.mp hvf
      obtain ⟨k₁, rfl⟩ := mem_baseVerts_iff.mp hkf
      obtain ⟨_, hkg, hgq⟩ := Finset.mem_image.mp hvg
      obtain ⟨k₂, rfl⟩ := mem_baseVerts_iff.mp hkg
      have h2 := hhi k₂; rw [hgq] at h2
      rcases heq k₁ (le_antisymm h2 (hlo k₁)) with rfl | rfl <;> simp
    · rcases h with rfl | rfl <;> exact ⟨mem_image_baseVerts f _, ‹_›⟩
  rw [hinter, Finset.card_pair fun h ↦ hab (regular_zero_one_zero_injective hp (hf h))]

private noncomputable def rotTrans (θ : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  ![c 0 + (Real.cos θ * x 0 - Real.sin θ * x 1), c 1 + (Real.sin θ * x 0 + Real.cos θ * x 1)]

private lemma isometry_rotTrans (θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    Isometry (rotTrans θ c) := isometry_of_coord_sq fun x y ↦ by
  simp only [rotTrans, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma rotTrans_regular (θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (p : ℕ) (k : Fin p) :
    rotTrans θ c (Polygon.regular p 0 1 0 k) = Polygon.regular p c 1 θ k :=
  toLp2_ext (by simp [rotTrans, Polygon.regular_apply, Real.cos_add])
    (by simp [rotTrans, Polygon.regular_apply, Real.sin_add])

private def xRefl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0, x 1]

private lemma isometry_xRefl : Isometry xRefl := isometry_of_coord_sq fun x y ↦ by
  simp only [xRefl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cos_pi_div_pos {p : ℕ} (hp : 3 ≤ p) : 0 < Real.cos (Real.pi / p) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < p),
    Real.pi_pos], (div_lt_div_iff₀ (by linarith : (0 : ℝ) < p) two_pos).mpr
    (by nlinarith [Real.pi_pos])⟩

private lemma cos_neg_pi_div_add_le {p : ℕ} (hp : 3 ≤ p) (k : Fin p) :
    Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) ≤ Real.cos (Real.pi / p) ∧
    (Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) = Real.cos (Real.pi / p) ↔
      (k : ℕ) = 0 ∨ (k : ℕ) = 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  set θ : ℝ := -Real.pi / p + 2 * Real.pi * (k : ℕ) / p
  have hθ : θ = (2 * ((k : ℕ) : ℝ) - 1) * Real.pi / p := by dsimp [θ]; ring
  by_cases hk0 : (k : ℕ) = 0
  · have hc : Real.cos θ = Real.cos (Real.pi / p) := by rw [hθ, hk0]; simp [neg_div, Real.cos_neg]
    exact ⟨hc.le, ⟨fun _ ↦ Or.inl hk0, fun _ ↦ hc⟩⟩
  · by_cases hk1 : (k : ℕ) = 1
    · have hc : Real.cos θ = Real.cos (Real.pi / p) := by rw [hθ, hk1]; congr 1; ring
      exact ⟨hc.le, ⟨fun _ ↦ Or.inr hk1, fun _ ↦ hc⟩⟩
    · have hk2 : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast (show 2 ≤ (k : ℕ) by omega)
      have hk_le : ((k : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast k.isLt
      have hlo : Real.pi / p < θ := by
        rw [hθ, div_lt_div_iff_of_pos_right hp_pos]; nlinarith [Real.pi_pos]
      have hhi : θ < 2 * Real.pi - Real.pi / p := by
        rw [hθ, show 2 * Real.pi - Real.pi / p = (2 * (p : ℝ) - 1) * Real.pi / p by field_simp,
          div_lt_div_iff_of_pos_right hp_pos]; nlinarith [Real.pi_pos]
      have hpi_p : 0 < Real.pi / p := div_pos Real.pi_pos hp_pos
      have hpi := div_le_self Real.pi_pos.le (by linarith : (1 : ℝ) ≤ p)
      have hlt : Real.cos θ < Real.cos (Real.pi / p) := by
        rcases le_or_gt θ Real.pi with h | h
        · exact Real.strictAntiOn_cos ⟨hpi_p.le, hpi⟩ ⟨hpi_p.le.trans hlo.le, h⟩ hlo
        · rw [← Real.cos_two_pi_sub]
          exact Real.strictAntiOn_cos ⟨hpi_p.le, hpi⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h ↦ by omega⟩⟩

private lemma neg_cos_neg_pi_div_add_ge {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (m : Fin p)
    (hx : Real.cos (-Real.pi / p + 2 * Real.pi * (m : ℕ) / p) = -x) :
    -Real.cos (Real.pi / p) ≤ x ∧
    (x = -Real.cos (Real.pi / p) ↔ (m : ℕ) = 0 ∨ (m : ℕ) = 1) := by
  have hm := cos_neg_pi_div_add_le hp m; rw [hx] at hm
  exact ⟨by linarith [hm.1], by rw [← hm.2]; constructor <;> intro h <;> linarith⟩

end BaseAndPlanarHelpers

section TriangleStrip

private noncomputable def triVertex (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t : ℝ) * Real.sqrt 3 / 2, if t % 2 = 0 then 0 else 3 / 2]

private lemma triVertex_injective : Function.Injective triVertex := fun a b hab ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
  simp only [triVertex, PiLp.toLp_apply, Matrix.cons_val_zero] at h0
  exact Nat.cast_injective (mul_right_cancel₀ (by positivity)
    (by linarith : (a : ℝ) * (Real.sqrt 3 / 2) = b * (Real.sqrt 3 / 2)))

private noncomputable def triStripIso (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  ![-x 1 + ((j : ℝ) + 1) * Real.sqrt 3 / 2, if j % 2 = 0 then x 0 + 1 / 2 else 1 - x 0]

private lemma isometry_triStripIso (j : ℕ) : Isometry (triStripIso j) := isometry_of_coord_sq
  fun x y ↦ by
    simp only [triStripIso, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> ring

private lemma triStripIso_regular_three (j : ℕ) (k : Fin 3) :
    triStripIso j (Polygon.regular 3 0 1 0 k) =
      triVertex (if (k : ℕ) = 0 then 1 + j else if (k : ℕ) = 1 then j else 2 + j) := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs4 : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  fin_cases k <;> refine toLp2_ext ?_ ?_ <;>
    simp only [triStripIso, triVertex, Polygon.regular_apply, PiLp.toLp_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, one_mul, mul_one, mul_zero, zero_div,
      Real.cos_zero, Real.sin_zero, hc2, hs2, hc4, hs4, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  all_goals first | (split_ifs; all_goals first | omega | ring) | (push_cast; ring)

private noncomputable def triStripPoly (j : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (baseVerts 3).image (triStripIso j)

private lemma triStripPoly_eq (j : ℕ) :
    triStripPoly j = {triVertex j, triVertex (j + 1), triVertex (j + 2)} := by
  ext v; simp only [triStripPoly, Finset.mem_image, mem_baseVerts_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ?_, ?_⟩
  · rw [← h, triStripIso_regular_three]; fin_cases k <;> simp [Nat.add_comm]
  · rintro (rfl | rfl | rfl) <;>
      [exact ⟨_, ⟨1, rfl⟩, by simpa using triStripIso_regular_three j 1⟩;
       exact ⟨_, ⟨0, rfl⟩, by simpa [Nat.add_comm] using triStripIso_regular_three j 0⟩;
       exact ⟨_, ⟨2, rfl⟩, by simpa [Nat.add_comm] using triStripIso_regular_three j 2⟩]

/-- Non-overlapping equilateral-triangle reflection chain (`p = 3`). -/
theorem exists_reflection_chain_three :
    ∃ (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (v₀ : EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ P 0 ∧ (∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ P j = (baseVerts 3).image f) ∧
      (∀ j : ℕ, 1 ≤ j → (P j ∩ (Finset.range j).biUnion P).card = 2) := by
  refine ⟨triStripPoly, triVertex 0, by rw [triStripPoly_eq 0]; simp,
    fun j ↦ ⟨triStripIso j, isometry_triStripIso j, rfl⟩, fun j hj ↦ ?_⟩
  have hinter : triStripPoly j ∩ (Finset.range j).biUnion triStripPoly =
      {triVertex j, triVertex (j + 1)} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range, triStripPoly_eq,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, i, hij, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hi with h0 | h1 | h2 <;> exact absurd (triVertex_injective ‹_›) (by omega)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, j - 1, by omega, Or.inr (Or.inl (by congr 1; omega))⟩
      · exact ⟨Or.inr (Or.inl rfl), j - 1, by omega, Or.inr (Or.inr (by congr 1; omega))⟩
  rw [hinter, Finset.card_pair (triVertex_injective.ne (by omega))]

end TriangleStrip

section EvenChain

private noncomputable def evenChainIso (p j : ℕ) :=
  rotTrans (-Real.pi / p) (WithLp.toLp 2 ![2 * (j : ℝ) * Real.cos (Real.pi / p), 0])

private noncomputable def evenChainPoly (p j : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (baseVerts p).image (evenChainIso p j)

private lemma evenChainIso_regular_apply (p j : ℕ) (k : Fin p) :
    evenChainIso p j (Polygon.regular p 0 1 0 k) = WithLp.toLp 2
      ![2 * (j : ℝ) * Real.cos (Real.pi / p) +
          Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p),
        Real.sin (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p)] := by
  rw [evenChainIso, rotTrans_regular]; refine toLp2_ext ?_ ?_ <;> simp [Polygon.regular_apply]

private lemma even_cos_ge_bounds {p q : ℕ} (hq : 2 ≤ q) (hpq : p = 2 * q) (k : Fin p) :
    -Real.cos (Real.pi / p) ≤ Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) ∧
    (Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) = -Real.cos (Real.pi / p) ↔
      (k : ℕ) = q ∨ (k : ℕ) = q + 1) := by
  have hp3 : 3 ≤ p := by omega
  have hp_real : (p : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hpq
  have hrun (m : Fin p) (hc : Real.cos (-Real.pi / p + 2 * Real.pi * (m : ℕ) / p) =
        -Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p))
      (hi : ((m : ℕ) = 0 ∨ (m : ℕ) = 1) ↔ ((k : ℕ) = q ∨ (k : ℕ) = q + 1)) := by
    have hm := neg_cos_neg_pi_div_add_ge hp3 m hc; rwa [hi] at hm
  by_cases hkq : (k : ℕ) < q
  · refine hrun ⟨(k : ℕ) + q, by omega⟩ ?_ (by dsimp; omega)
    rw [show (((k : ℕ) + q : ℕ) : ℝ) = (k : ℕ) + q by simp,
      show -Real.pi / p + 2 * Real.pi * ((k : ℕ) + (q : ℝ)) / p =
        (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) + Real.pi by rw [hp_real]; field_simp; ring,
      Real.cos_add_pi]
  · refine hrun ⟨(k : ℕ) - q, by omega⟩ ?_ (by dsimp; omega)
    rw [show (((k : ℕ) - q : ℕ) : ℝ) = (k : ℕ) - q by rw [Nat.cast_sub (by omega)],
      show -Real.pi / p + 2 * Real.pi * ((k : ℕ) - (q : ℝ)) / p =
        -(Real.pi - (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p)) by
        rw [hp_real]; field_simp; ring, Real.cos_neg, Real.cos_pi_sub]

/-- Non-overlapping reflection chain for even `p ≥ 4`. -/
theorem exists_reflection_chain_even {p : ℕ} (hp : 4 ≤ p) (heven : Even p) :
    ∃ (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (v₀ : EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ P 0 ∧ (∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ P j = (baseVerts p).image f) ∧
      (∀ j : ℕ, 1 ≤ j → (P j ∩ (Finset.range j).biUnion P).card = 2) := by
  obtain ⟨q, hq_add⟩ := heven
  have hpq : p = 2 * q := (by omega); have hq : 2 ≤ q := (by omega)
  have hp3 : 3 ≤ p := (by omega)
  let k0 : Fin p := ⟨0, by omega⟩; let k1 : Fin p := ⟨1, by omega⟩
  let kq : Fin p := ⟨q, by omega⟩; let kq1 : Fin p := ⟨q + 1, by omega⟩
  refine ⟨evenChainPoly p, evenChainIso p 0 (Polygon.regular p 0 1 0 k0),
    mem_image_baseVerts _ k0, fun j ↦ ⟨evenChainIso p j, isometry_rotTrans _ _, rfl⟩,
    fun j hj ↦ ?_⟩
  have hjm : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hp_real : (p : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hpq
  have hmq : evenChainIso p j (Polygon.regular p 0 1 0 kq) =
      evenChainIso p (j - 1) (Polygon.regular p 0 1 0 k1) := by
    rw [evenChainIso_regular_apply, evenChainIso_regular_apply,
      show -Real.pi / p + 2 * Real.pi * (kq : ℕ) / p = Real.pi - Real.pi / p by
        simp only [kq]; rw [hp_real]; field_simp; ring,
      show -Real.pi / p + 2 * Real.pi * (k1 : ℕ) / p = Real.pi / p by
        simp only [k1]; push_cast; ring]
    refine toLp2_ext ?_ ?_ <;> simp [Real.cos_pi_sub, Real.sin_pi_sub, hjm]; ring
  have hmq1 : evenChainIso p j (Polygon.regular p 0 1 0 kq1) =
      evenChainIso p (j - 1) (Polygon.regular p 0 1 0 k0) := by
    rw [evenChainIso_regular_apply, evenChainIso_regular_apply,
      show -Real.pi / p + 2 * Real.pi * (kq1 : ℕ) / p = Real.pi / p + Real.pi by
        simp only [kq1]; push_cast; rw [hp_real]; field_simp; ring,
      show -Real.pi / p + 2 * Real.pi * (k0 : ℕ) / p = -Real.pi / p by
        simp only [k0]; push_cast; ring, neg_div]
    refine toLp2_ext ?_ ?_ <;>
      simp [Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg, hjm]; ring
  rw [inter_biUnion_range_eq_prev (evenChainPoly p) hj fun i hij ↦ by
    rw [Finset.disjoint_left]; intro x hxi hxj
    obtain ⟨_, hkx, rfl⟩ := Finset.mem_image.mp hxj; obtain ⟨kx, rfl⟩ := mem_baseVerts_iff.mp hkx
    obtain ⟨_, hki, hxi_eq⟩ := Finset.mem_image.mp hxi
    obtain ⟨ki, rfl⟩ := mem_baseVerts_iff.mp hki
    have h0 := congrArg (· 0) hxi_eq
    rw [evenChainIso_regular_apply, evenChainIso_regular_apply] at h0
    simp only [Matrix.cons_val_zero] at h0
    have := cos_pi_div_pos hp3; have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
    nlinarith [(even_cos_ge_bounds hq hpq kx).1, (cos_neg_pi_div_add_le hp3 ki).1]]
  refine card_inter_eq_two_of_sep hp3 (isometry_rotTrans _ _).injective (· 0)
    ((2 * (j : ℝ) - 1) * Real.cos (Real.pi / p)) (a := kq) (b := kq1)
    (Fin.ne_of_val_ne (by simp [kq, kq1]))
    (fun k ↦ by rw [evenChainIso_regular_apply]; simp only [Matrix.cons_val_zero]
                linarith [(even_cos_ge_bounds hq hpq k).1])
    (fun k hk ↦ by rw [evenChainIso_regular_apply] at hk; simp only [Matrix.cons_val_zero] at hk
                   rcases (even_cos_ge_bounds hq hpq k).2.mp (by linarith) with h1 | h1 <;>
                     [exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h1)])
    (fun k ↦ by rw [evenChainIso_regular_apply]; simp only [Matrix.cons_val_zero]; rw [hjm]
                linarith [(cos_neg_pi_div_add_le hp3 k).1])
    (hmq ▸ mem_image_baseVerts _ k1) (hmq1 ▸ mem_image_baseVerts _ k0)

end EvenChain

section OddChain

private lemma odd_gap_pos {p : ℕ} (hp : 5 ≤ p) :
    0 < Real.cos (Real.pi / p) + 2 * Real.cos (Real.pi / p) ^ 2 - 1 := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hlt := Real.strictAntiOn_cos (a := Real.pi / p) (b := Real.pi / 3)
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith))
  rw [Real.cos_pi_div_three] at hlt; nlinarith

private noncomputable def oddIso0 (p : ℕ) :=
  rotTrans (-Real.pi / p) (WithLp.toLp 2 ![-Real.cos (Real.pi / p), 0])

private noncomputable def oddIso1 (p : ℕ) := xRefl ∘ oddIso0 p

private noncomputable def oddNormal (p : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (Real.pi / p), Real.sin (Real.pi / p)]

private noncomputable def oddReflL2 (p : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :=
  u + (2 * (Real.cos (Real.pi / p) -
    ⟪u - WithLp.toLp 2 ![Real.cos (Real.pi / p), 0], oddNormal p⟫)) • oddNormal p

private noncomputable def oddStepVec (p : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.cos (Real.pi / p) * (1 + Real.cos (Real.pi / p)),
    2 * Real.cos (Real.pi / p) * Real.sin (Real.pi / p)]

private noncomputable def oddChainIso (p : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => oddIso0 p
  | n + 1 => if n % 2 = 0 then fun x ↦ oddIso1 p x + ((n / 2 : ℕ) : ℝ) • oddStepVec p
    else fun x ↦ oddReflL2 p (oddIso1 p x) + ((n / 2 : ℕ) : ℝ) • oddStepVec p

private noncomputable def oddChainPoly (p j : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (baseVerts p).image (oddChainIso p j)

private lemma oddChainIso_odd (p t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    oddChainIso p (2 * t + 1) x = oddIso1 p x + (t : ℝ) • oddStepVec p := by
  simp [oddChainIso, show (2 * t) % 2 = 0 by omega, show 2 * t / 2 = t by omega]

private lemma oddChainIso_even_succ (p t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    oddChainIso p (2 * t + 2) x = oddReflL2 p (oddIso1 p x) + (t : ℝ) • oddStepVec p := by
  rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega]
  simp [oddChainIso, show (2 * t + 1) / 2 = t by omega]

private lemma norm_oddNormal_sq (p : ℕ) : ‖oddNormal p‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [oddNormal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_sq_add_sin_sq]

private lemma isometry_oddReflL2 (p : ℕ) : Isometry (oddReflL2 p) := by
  refine Isometry.of_dist_eq fun u v ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hin : ⟪u - WithLp.toLp 2 ![Real.cos (Real.pi / p), 0], oddNormal p⟫ -
      ⟪v - WithLp.toLp 2 ![Real.cos (Real.pi / p), 0], oddNormal p⟫ = ⟪u - v, oddNormal p⟫ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hdiff : oddReflL2 p u - oddReflL2 p v =
      (u - v) - (2 * ⟪u - v, oddNormal p⟫) • oddNormal p := by
    rw [oddReflL2, oddReflL2, ← hin]; module
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, norm_oddNormal_sq]; ring

private lemma isometry_oddChainIso (p j : ℕ) : Isometry (oddChainIso p j) := by
  cases j with
  | zero => exact isometry_rotTrans _ _
  | succ n =>
    dsimp [oddChainIso]; split_ifs
    · exact (isometry_add_right _).comp (isometry_xRefl.comp (isometry_rotTrans _ _))
    · exact (isometry_add_right _).comp
        ((isometry_oddReflL2 p).comp (isometry_xRefl.comp (isometry_rotTrans _ _)))

private lemma oddIso0_regular (p : ℕ) (k : Fin p) :
    oddIso0 p (Polygon.regular p 0 1 0 k) = WithLp.toLp 2
      ![-Real.cos (Real.pi / p) + Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p),
        Real.sin (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p)] := by
  rw [oddIso0, rotTrans_regular]; refine toLp2_ext ?_ ?_ <;> simp [Polygon.regular_apply]

private lemma oddIso1_regular (p : ℕ) (k : Fin p) :
    oddIso1 p (Polygon.regular p 0 1 0 k) = WithLp.toLp 2
      ![Real.cos (Real.pi / p) - Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p),
        Real.sin (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p)] := by
  rw [oddIso1, Function.comp_apply, oddIso0_regular]
  refine toLp2_ext ?_ ?_ <;> [simp [xRefl]; simp [xRefl]]; ring

private lemma oddIso1_inner_eq (p : ℕ) (k : Fin p) :
    ⟪oddIso1 p (Polygon.regular p 0 1 0 k) - WithLp.toLp 2 ![Real.cos (Real.pi / p), 0],
        oddNormal p⟫ = -Real.cos (2 * Real.pi * (k : ℕ) / p) := by
  rw [oddIso1_regular, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [oddNormal, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, sub_zero]
  rw [show Real.cos (Real.pi / p) - Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) -
      Real.cos (Real.pi / p) = -Real.cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p) by ring,
    show -Real.pi / p + 2 * Real.pi * (k : ℕ) / p =
      2 * Real.pi * (k : ℕ) / p - Real.pi / p by ring, Real.cos_sub, Real.sin_sub]
  linear_combination -Real.cos (2 * Real.pi * (k : ℕ) / p) * Real.sin_sq_add_cos_sq (Real.pi / p)

private lemma odd_neg_cos_le_h {p q : ℕ} (hq : 2 ≤ q) (hpq : p = 2 * q + 1) (k : Fin p) :
    -Real.cos (2 * Real.pi * (k : ℕ) / p) ≤ Real.cos (Real.pi / p) ∧
    (-Real.cos (2 * Real.pi * (k : ℕ) / p) = Real.cos (Real.pi / p) ↔
      (k : ℕ) = q ∨ (k : ℕ) = q + 1) := by
  have hp_real : (p : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hpq
  have hrun (m : Fin p) (hc : Real.cos (-Real.pi / p + 2 * Real.pi * (m : ℕ) / p) =
        -Real.cos (2 * Real.pi * (k : ℕ) / p))
      (hi : ((m : ℕ) = 0 ∨ (m : ℕ) = 1) ↔ ((k : ℕ) = q ∨ (k : ℕ) = q + 1)) := by
    have hm := cos_neg_pi_div_add_le (by omega) m; rw [hc] at hm; rwa [hi] at hm
  by_cases hkq : (k : ℕ) ≤ q
  · refine hrun ⟨q + 1 - (k : ℕ), by omega⟩ ?_ (by dsimp; omega)
    rw [show ((q + 1 - (k : ℕ) : ℕ) : ℝ) = (q : ℝ) + 1 - (k : ℕ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one],
      show -Real.pi / p + 2 * Real.pi * ((q : ℝ) + 1 - (k : ℕ)) / p =
        Real.pi - 2 * Real.pi * (k : ℕ) / p by rw [hp_real]; field_simp; ring, Real.cos_pi_sub]
  · refine hrun ⟨(k : ℕ) - q, by omega⟩ ?_ (by dsimp; omega)
    rw [show (((k : ℕ) - q : ℕ) : ℝ) = (k : ℕ) - q by rw [Nat.cast_sub (by omega)],
      show -Real.pi / p + 2 * Real.pi * ((k : ℕ) - (q : ℝ)) / p =
        -(Real.pi - 2 * Real.pi * (k : ℕ) / p) by rw [hp_real]; field_simp; ring,
      Real.cos_neg, Real.cos_pi_sub]

private lemma oddReflL2_oddIso1_regular (p : ℕ) (k : Fin p) :
    oddReflL2 p (oddIso1 p (Polygon.regular p 0 1 0 k)) =
      WithLp.toLp 2 ![oddStepVec p 0 - Real.cos (Real.pi / p) +
        Real.cos (Real.pi / p + 2 * Real.pi * (k : ℕ) / p),
        oddStepVec p 1 + Real.sin (Real.pi / p + 2 * Real.pi * (k : ℕ) / p)] := by
  dsimp [oddReflL2]; rw [oddIso1_inner_eq, oddIso1_regular]
  set α : ℝ := 2 * Real.pi * (k : ℕ) / p
  have hs : -Real.pi / p + α = α - Real.pi / p := by ring
  have ha : Real.pi / p + α = α + Real.pi / p := by ring
  refine toLp2_ext ?_ ?_ <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, oddNormal, oddStepVec, hs, ha,
        Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring

private lemma odd_cos_add_le_h {p : ℕ} (hp : 3 ≤ p) (k : Fin p) :
    Real.cos (Real.pi / p + 2 * Real.pi * (k : ℕ) / p) ≤ Real.cos (Real.pi / p) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  by_cases hlt : (k : ℕ) + 1 < p
  · simpa only [show Real.pi / p + 2 * Real.pi * (k : ℕ) / p =
      -Real.pi / p + 2 * Real.pi * ((⟨(k : ℕ) + 1, hlt⟩ : Fin p) : ℕ) / p by
      simp only [Nat.cast_add, Nat.cast_one]; ring] using
      (cos_neg_pi_div_add_le hp ⟨(k : ℕ) + 1, hlt⟩).1
  · have hkp : (p : ℝ) = (k : ℕ) + 1 := by exact_mod_cast (show p = (k : ℕ) + 1 by omega)
    rw [show Real.pi / p + 2 * Real.pi * (k : ℕ) / p = 2 * Real.pi - Real.pi / p by
      field_simp; linarith, Real.cos_two_pi_sub]

private lemma oddChainPoly_x_bounds {p q : ℕ} (hq : 2 ≤ q) (hpq : p = 2 * q + 1)
    {j : ℕ} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ oddChainPoly p j) :
    v 0 ≤ ((j / 2 : ℕ) : ℝ) * oddStepVec p 0 +
      (if j % 2 = 0 then 0 else Real.cos (Real.pi / p) + 1) ∧
    (1 ≤ j → ((j / 2 : ℕ) : ℝ) * oddStepVec p 0 -
      (if j % 2 = 0 then Real.cos (Real.pi / p) + 1 else 0) ≤ v 0) := by
  obtain ⟨_, hk, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨k, rfl⟩ := mem_baseVerts_iff.mp hk
  have hle0 := (cos_neg_pi_div_add_le (by omega) k).1
  have hle_add := odd_cos_add_le_h (by omega) k
  have hcos_ge := Real.neg_one_le_cos (-Real.pi / p + 2 * Real.pi * (k : ℕ) / p)
  have hcos_add_ge := Real.neg_one_le_cos (Real.pi / p + 2 * Real.pi * (k : ℕ) / p)
  have hs : oddStepVec p 0 = 2 * Real.cos (Real.pi / p) * (1 + Real.cos (Real.pi / p)) := rfl
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · rcases t with _ | t
    · simp only [mul_zero, Nat.zero_div, Nat.cast_zero, zero_mul, Nat.zero_mod, ↓reduceIte,
        add_zero]; refine ⟨?_, fun h ↦ by omega⟩
      rw [oddChainIso, oddIso0_regular]; simp only [Matrix.cons_val_zero]; linarith
    · rw [show 2 * (t + 1) = 2 * t + 2 by ring, oddChainIso_even_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, oddReflL2_oddIso1_regular,
        Matrix.cons_val_zero, show (2 * t + 2) % 2 = 0 by omega, ↓reduceIte,
        show (2 * t + 2) / 2 = t + 1 by omega, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  · rw [oddChainIso_odd]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, oddIso1_regular,
      Matrix.cons_val_zero, show (2 * t + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
      show (2 * t + 1) / 2 = t by omega]
    exact ⟨by linarith, fun _ ↦ by linarith⟩

private lemma oddChainPoly_disjoint_of_add_two_le {p q : ℕ} (hp : 5 ≤ p) (hq : 2 ≤ q)
    (hpq : p = 2 * q + 1) {i j : ℕ} (hij : i + 2 ≤ j) :
    Disjoint (oddChainPoly p i) (oddChainPoly p j) := by
  rw [Finset.disjoint_left]; intro v hvi hvj
  have hcos_pos := cos_pi_div_pos (by omega : 3 ≤ p); have hδ := odd_gap_pos hp
  have hs0 : oddStepVec p 0 = 2 * Real.cos (Real.pi / p) * (1 + Real.cos (Real.pi / p)) := rfl
  have hs0_pos : 0 < oddStepVec p 0 := by rw [hs0]; positivity
  have hs0_gt : Real.cos (Real.pi / p) + 1 < oddStepVec p 0 := by rw [hs0]; linarith
  have hi := (oddChainPoly_x_bounds hq hpq hvi).1
  have hj := (oddChainPoly_x_bounds hq hpq hvj).2 (by omega)
  have hm {a b : ℕ} (hab : a ≤ b) : (a : ℝ) * oddStepVec p 0 ≤ (b : ℝ) * oddStepVec p 0 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hs0_pos.le
  split_ifs at hi hj
  all_goals first
    | (have := hm (show i / 2 + 2 ≤ j / 2 by omega); push_cast at *; linarith)
    | (have := hm (show i / 2 + 1 ≤ j / 2 by omega); push_cast at *; linarith)

/-- Non-overlapping reflection chain for odd `p ≥ 5`. -/
theorem exists_reflection_chain_odd {p : ℕ} (hp : 5 ≤ p) (hodd : Odd p) :
    ∃ (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (v₀ : EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ P 0 ∧ (∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ P j = (baseVerts p).image f) ∧
      (∀ j : ℕ, 1 ≤ j → (P j ∩ (Finset.range j).biUnion P).card = 2) := by
  obtain ⟨q, hq_eq⟩ := hodd; have hpq : p = 2 * q + 1 := (by omega)
  have hq : 2 ≤ q := (by omega); have hp3 : 3 ≤ p := (by omega)
  let k0 : Fin p := ⟨0, by omega⟩; let k1 : Fin p := ⟨1, by omega⟩
  let kq : Fin p := ⟨q, by omega⟩; let kq1 : Fin p := ⟨q + 1, by omega⟩
  let k2q : Fin p := ⟨2 * q, by omega⟩
  refine ⟨oddChainPoly p, oddIso0 p (Polygon.regular p 0 1 0 k0), mem_image_baseVerts _ k0,
    fun j ↦ ⟨oddChainIso p j, isometry_oddChainIso p j, rfl⟩, fun j hj ↦ ?_⟩
  have h10 : ∀ k : Fin p, (oddIso1 p (Polygon.regular p 0 1 0 k)) 0 = 0 → k = k0 ∨ k = k1 := by
    intro k hk; rw [oddIso1_regular] at hk; simp only [Matrix.cons_val_zero, sub_eq_zero] at hk
    rcases (cos_neg_pi_div_add_le hp3 k).2.mp hk.symm with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have hPo (t : ℕ) : oddChainPoly p (2 * t + 1) =
      ((baseVerts p).image (oddIso1 p)).image (· + (t : ℝ) • oddStepVec p) := by
    dsimp [oddChainPoly]; rw [Finset.image_image]; congr 1; exact funext (oddChainIso_odd p t)
  have hPe (t : ℕ) : oddChainPoly p (2 * t + 2) = ((baseVerts p).image
      fun x ↦ oddReflL2 p (oddIso1 p x)).image (· + (t : ℝ) • oddStepVec p) := by
    dsimp [oddChainPoly]; rw [Finset.image_image]; congr 1
    exact funext (oddChainIso_even_succ p t)
  have hshift (A B : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :
      (A.image (· + (t : ℝ) • oddStepVec p) ∩
        B.image (· + (t : ℝ) • oddStepVec p)).card = (A ∩ B).card := by
    rw [← Finset.image_inter _ _ (add_left_injective _),
      Finset.card_image_of_injective _ (add_left_injective _)]
  rw [inter_biUnion_range_eq_prev (oddChainPoly p) hj
    fun _ hij ↦ oddChainPoly_disjoint_of_add_two_le hp hq hpq hij]
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · rcases t with _ | t
    · omega
    · have hfix (k : Fin p) (hk : (k : ℕ) = q ∨ (k : ℕ) = q + 1) :
          oddReflL2 p (oddIso1 p (Polygon.regular p 0 1 0 k)) =
            oddIso1 p (Polygon.regular p 0 1 0 k) := by
        dsimp [oddReflL2]
        rw [(oddIso1_inner_eq p k).trans ((odd_neg_cos_le_h hq hpq k).2.mpr hk)]
        simp
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, show 2 * (t + 1) = 2 * t + 2 by ring,
        hPe, hPo, hshift, Finset.inter_comm]
      refine card_inter_eq_two_of_sep hp3 (isometry_xRefl.comp (isometry_rotTrans _ _)).injective
        (fun u ↦ -⟪u - WithLp.toLp 2 ![Real.cos (Real.pi / p), 0], oddNormal p⟫)
        (-Real.cos (Real.pi / p)) (a := kq) (b := kq1) (Fin.ne_of_val_ne (by simp [kq, kq1]))
        (fun k ↦ by rw [oddIso1_inner_eq]; linarith [(odd_neg_cos_le_h hq hpq k).1])
        (fun k hk ↦ by rw [oddIso1_inner_eq] at hk
                       rcases (odd_neg_cos_le_h hq hpq k).2.mp (by linarith) with h | h <;>
                         [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)])
        (fun k ↦ by dsimp [oddReflL2]
                    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left,
                      real_inner_self_eq_norm_sq, norm_oddNormal_sq, oddIso1_inner_eq]
                    linarith [(odd_neg_cos_le_h hq hpq k).1])
        (Finset.mem_image.mpr ⟨_, mem_baseVerts_iff.mpr ⟨kq, rfl⟩, hfix kq (Or.inl rfl)⟩)
        (Finset.mem_image.mpr ⟨_, mem_baseVerts_iff.mpr ⟨kq1, rfl⟩, hfix kq1 (Or.inr rfl)⟩)
  · rcases t with _ | t
    · have hm0 : oddIso1 p (Polygon.regular p 0 1 0 k0) =
          oddIso0 p (Polygon.regular p 0 1 0 k0) := by
        rw [oddIso1_regular, oddIso0_regular]; exact toLp2_ext (by simp [k0, neg_div]) rfl
      have hm1 : oddIso1 p (Polygon.regular p 0 1 0 k1) =
          oddIso0 p (Polygon.regular p 0 1 0 k1) := by
        rw [oddIso1_regular, oddIso0_regular,
          show -Real.pi / p + 2 * Real.pi * (k1 : ℕ) / p = Real.pi / p by simp [k1]; ring]
        exact toLp2_ext (by simp) rfl
      rw [show 2 * 0 + 1 - 1 = 0 by decide, show 2 * 0 + 1 = 1 by decide,
        show oddChainPoly p 1 = (baseVerts p).image (oddIso1 p) by simpa using hPo 0]
      refine card_inter_eq_two_of_sep hp3 (isometry_xRefl.comp (isometry_rotTrans _ _)).injective
        (· 0) 0 (a := k0) (b := k1) (Fin.ne_of_val_ne (by simp [k0, k1]))
        (fun k ↦ by rw [oddIso1_regular]; simp only [Matrix.cons_val_zero]
                    linarith [(cos_neg_pi_div_add_le hp3 k).1])
        h10 (fun k ↦ by
          dsimp [oddChainIso]; rw [oddIso0_regular]; simp only [Matrix.cons_val_zero]
          linarith [(cos_neg_pi_div_add_le hp3 k).1])
        (hm0 ▸ mem_image_baseVerts _ k0) (hm1 ▸ mem_image_baseVerts _ k1)
    · have hP3 : oddChainPoly p (2 * (t + 1) + 1) = ((baseVerts p).image
          fun x ↦ oddIso1 p x + oddStepVec p).image (· + (t : ℝ) • oddStepVec p) := by
        rw [hPo, Finset.image_image, Finset.image_image]; congr 1; funext x; dsimp
        push_cast; module
      have hm1 : oddIso1 p (Polygon.regular p 0 1 0 k1) + oddStepVec p =
          oddReflL2 p (oddIso1 p (Polygon.regular p 0 1 0 k0)) := by
        rw [oddReflL2_oddIso1_regular, oddIso1_regular,
          show -Real.pi / p + 2 * Real.pi * (k1 : ℕ) / p = Real.pi / p by simp [k1]; ring]
        exact toLp2_ext (by simp [k0]) (by simp [k0, add_comm])
      have hm0 : oddIso1 p (Polygon.regular p 0 1 0 k0) + oddStepVec p =
          oddReflL2 p (oddIso1 p (Polygon.regular p 0 1 0 k2q)) := by
        have hp_real : (p : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hpq
        rw [oddReflL2_oddIso1_regular, oddIso1_regular,
          show Real.pi / p + 2 * Real.pi * (k2q : ℕ) / p = 2 * Real.pi - Real.pi / p by
            simp only [k2q]; push_cast; rw [hp_real]; field_simp; ring]
        exact toLp2_ext (by simp [Real.cos_two_pi_sub, k0, neg_div])
          (by simp [Real.sin_two_pi_sub, k0, neg_div]; ring)
      rw [hP3, show 2 * (t + 1) + 1 - 1 = 2 * t + 2 by omega, hPe t, hshift]
      refine card_inter_eq_two_of_sep hp3 ((add_left_injective (oddStepVec p)).comp
          (isometry_xRefl.comp (isometry_rotTrans _ _)).injective)
        (· 0) (oddStepVec p 0) (a := k0) (b := k1) (Fin.ne_of_val_ne (by simp [k0, k1]))
        (fun k ↦ by dsimp; rw [oddIso1_regular]; simp only [Matrix.cons_val_zero]
                    linarith [(cos_neg_pi_div_add_le hp3 k).1])
        (fun k hk ↦ h10 k (by dsimp at hk; linarith))
        (fun k ↦ by dsimp; rw [oddReflL2_oddIso1_regular]; simp only [Matrix.cons_val_zero]
                    linarith [odd_cos_add_le_h hp3 k])
        (Finset.mem_image.mpr ⟨_, mem_baseVerts_iff.mpr ⟨k2q, rfl⟩, hm0.symm⟩)
        (Finset.mem_image.mpr ⟨_, mem_baseVerts_iff.mpr ⟨k0, rfl⟩, hm1.symm⟩)

end OddChain

section UnifiedChain

/-- For every `p ≥ 3` and `s : ℕ`, there exists a chain of regular `p`-gons `P 0, P 1, ...`
(each isometric to `Finset.univ.image (Polygon.regular p 0 1 0)`) containing a designated point
`v₀ ∈ P 0` such that each step `1 ≤ j ≤ s` shares exactly `2` vertices with the preceding union
`(Finset.range j).biUnion P`. -/
theorem exists_reflection_polygon_chain {p : ℕ} (hp : 3 ≤ p) (s : ℕ) :
    ∃ (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (v₀ : EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ P 0 ∧ (∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ P j = (Finset.univ.image (Polygon.regular p 0 1 0)).image f) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ s → (P j ∩ (Finset.range j).biUnion P).card = 2) := by
  suffices ∃ (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (v₀ : EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ P 0 ∧ (∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ P j = (baseVerts p).image f) ∧
      (∀ j : ℕ, 1 ≤ j → (P j ∩ (Finset.range j).biUnion P).card = 2) by
    obtain ⟨P, v₀, hv₀, hiso, hinter⟩ := this
    exact ⟨P, v₀, hv₀, fun j ↦ by simpa only [baseVerts_def] using hiso j,
      fun j hj _ ↦ hinter j hj⟩
  by_cases hp3 : p = 3
  · subst hp3; exact exists_reflection_chain_three
  · rcases Nat.even_or_odd p with heven | hodd
    · exact exists_reflection_chain_even (by obtain ⟨k, rfl⟩ := heven; omega) heven
    · exact exists_reflection_chain_odd (by obtain ⟨k, rfl⟩ := hodd; omega) hodd

end UnifiedChain

end Papers.arxiv_2407_01174
