module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08803.SquareBit
public import Papers.arxiv_2406_08803.SquareBitChannels

/-!
# State Transformation Criteria in the Square-Bit Model

This module formalizes state transformation criteria in the square-bit operational theory under
bistochastic channels (`BiSto_□`) and random reversible channels (`RaRe_□`). It establishes:

1. Reversible quadrant folding `p ↦ max p (1 - p)` reducing arbitrary square-bit states in
   `[0, 1]²` to the first quadrant `[1/2, 1]²` via dihedral symmetries.
2. Exact convex-hull characterizations of the reachable state polytopes `S^ω_BiSto` (four
   signed-maximum corners) and `S^ω_RaRe` (eight signed-permutation vertices).
3. Necessary and sufficient state-transformation criteria under `BiSto_□` and `RaRe_□`, both in
   the first quadrant `[1/2, 1]²` and across the full state space `S_□`, together with explicit
   counterexamples showing that omitting quadrant folding on `[0, 1]²` refutes the literal
   unguarded inequalities, and an explicit interior witness separating `BiSto_□` from `RaRe_□`
   at the level of single-copy state convertibility.

## Main declarations

- `Papers.«arxiv-2406.08803».quadrantFold`, `exists_reversible_to_firstQuadrant`: quadrant-folded
  probability coordinate `max p (1 - p)` and reversible interconvertibility with `[1/2, 1]²`.
- `Papers.«arxiv-2406.08803».biStoOrbitCorner`, `biStoOrbitPolytope`,
  `biSto_reachable_eq_orbitPolytope`: four-vertex reachable polytope `S^ω_BiSto`.
- `Papers.«arxiv-2406.08803».raReOrbitVertex`, `raReOrbitPolytope`,
  `raRe_reachable_eq_orbitPolytope`, `raReOrbitPolytope_squareBitState`: eight-vertex reachable
  polytope `S^ω_RaRe`.
- `Papers.«arxiv-2406.08803».squareBit_biSto_transform_iff_firstQuadrant`,
  `squareBit_biSto_transform_iff`, `squareBit_biSto_transform_iff_coords`,
  `theorem4_literal_false_on_full_square`: state-transformation criteria under `BiSto_□` and
  full-square counterexample to the unguarded inequality.
- `Papers.«arxiv-2406.08803».squareBit_raRe_transform_iff_firstQuadrant`,
  `squareBit_raRe_transform_iff`, `squareBit_raRe_transform_iff_coords`,
  `theorem5_literal_false_on_full_square`: state-transformation criteria under `RaRe_□` and
  full-square counterexample to the unguarded inequalities.
- `Papers.«arxiv-2406.08803».biSto_not_raRe_state_transform_witness`,
  `exists_biSto_not_raRe_state_transform`: strict operational state-convertibility gap between
  `BiSto_□` and `RaRe_□`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2406.08803v1`), Section "Thermodynamic
  Implications" (Theorem `theo4`, Theorem `theo5`, lines 211--223) and Appendix E, Subsections
  E.1--E.2 (lines 1337--1520, Figures `fig5` and `fig6`, equations `eqbi`, `eqra1`, `eqra2`).
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

/-! ### Quadrant Folding and Reversible Reduction to the First Quadrant -/

/-- Quadrant-folded probability coordinate `max p (1 - p)`, mapping `[0, 1]` into `[1/2, 1]`
invariantly under `p ↦ 1 - p`. -/
def quadrantFold (p : ℝ) : ℝ :=
  max p (1 - p)

/-- Unfolding equation for `quadrantFold`. -/
theorem quadrantFold_def (p : ℝ) : quadrantFold p = max p (1 - p) := by
  rfl

/-- Affine bias identity `2 * quadrantFold p - 1 = |2 * p - 1|`. -/
theorem two_mul_quadrantFold_sub_one (p : ℝ) : 2 * quadrantFold p - 1 = |2 * p - 1| := by
  rw [quadrantFold_def]
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]

/-- Reflection symmetry `quadrantFold (1 - p) = quadrantFold p`. -/
@[simp]
lemma quadrantFold_one_sub (p : ℝ) : quadrantFold (1 - p) = quadrantFold p := by
  rw [quadrantFold_def, quadrantFold_def, sub_sub_self, max_comm]

/-- On `[1/2, ∞)`, `quadrantFold` is the identity. -/
lemma quadrantFold_eq_self {p : ℝ} (hp : 1 / 2 ≤ p) : quadrantFold p = p := by
  rw [quadrantFold_def, max_eq_left (by linarith)]

/-- On `(-∞, 1/2]`, `quadrantFold p = 1 - p`. -/
lemma quadrantFold_eq_one_sub {p : ℝ} (hp : p ≤ 1 / 2) : quadrantFold p = 1 - p := by
  rw [quadrantFold_def, max_eq_right (by linarith)]

/-- For `p ∈ [0, 1]`, `quadrantFold p` lies in `[1/2, 1]`. -/
theorem quadrantFold_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    quadrantFold p ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  rcases hp with ⟨hp0, hp1⟩
  rw [quadrantFold_def]
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, hp1⟩

lemma abs_squareBitState_zero (p q : ℝ) :
    |squareBitState p q 0| = 2 * quadrantFold p - 1 := by
  rw [squareBitState_zero, two_mul_quadrantFold_sub_one]

lemma abs_squareBitState_one (p q : ℝ) :
    |squareBitState p q 1| = 2 * quadrantFold q - 1 := by
  rw [squareBitState_one, two_mul_quadrantFold_sub_one]

lemma max_abs_squareBitState (p q : ℝ) :
    max |squareBitState p q 0| |squareBitState p q 1| =
      2 * max (quadrantFold p) (quadrantFold q) - 1 := by
  rw [abs_squareBitState_zero, abs_squareBitState_one]
  rcases le_total (quadrantFold p) (quadrantFold q) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

lemma sum_abs_squareBitState (p q : ℝ) :
    |squareBitState p q 0| + |squareBitState p q 1| =
      2 * (quadrantFold p + quadrantFold q) - 2 := by
  rw [abs_squareBitState_zero, abs_squareBitState_one]
  ring

/-- Coordinate-sign reflection channel `(x, y, z) ↦ (± x, ± y, z)` of the square-bit model. -/
def squareBitSignFlip (b₁ b₂ : Bool) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  squareBitExtremeChannel ((0, b₁), (1, b₂))

/-- Unfolding equation for `squareBitSignFlip`. -/
theorem squareBitSignFlip_def (b₁ b₂ : Bool) :
    squareBitSignFlip b₁ b₂ = squareBitExtremeChannel ((0, b₁), (1, b₂)) := by
  rfl

@[simp]
lemma squareBitSignFlip_apply (b₁ b₂ : Bool) (ω : Fin 3 → ℝ) :
    squareBitSignFlip b₁ b₂ ω =
      ![(if b₁ then 1 else -1) * ω 0, (if b₂ then 1 else -1) * ω 1, ω 2] := by
  rw [squareBitSignFlip_def, squareBitExtremeChannel_def]
  ext j; fin_cases j <;> cases b₁ <;> cases b₂ <;> simp [dotProduct]

lemma squareBitSignFlip_mem_reversibleChannels (b₁ b₂ : Bool) :
    squareBitSignFlip b₁ b₂ ∈ squareBitGPT.reversibleChannels := by
  rw [squareBit_reversibleChannels_eq]
  exact ⟨((0, b₁), (1, b₂)), by simp, rfl⟩

lemma squareBitSignFlip_involutive (b₁ b₂ : Bool) (ω : Fin 3 → ℝ) :
    squareBitSignFlip b₁ b₂ (squareBitSignFlip b₁ b₂ ω) = ω := by
  ext j; fin_cases j <;> cases b₁ <;> cases b₂ <;> simp

lemma squareBitSignFlip_squareBitState (b₁ b₂ : Bool) (p q : ℝ) :
    squareBitSignFlip b₁ b₂ (squareBitState p q) =
      squareBitState (if b₁ then p else 1 - p) (if b₂ then q else 1 - q) := by
  ext j; fin_cases j <;> cases b₁ <;> cases b₂ <;> simp <;> ring

/-- Every square-bit state `squareBitState p q` with `p, q ∈ [0, 1]` is reversibly
interconvertible with its first-quadrant representative
`squareBitState (quadrantFold p) (quadrantFold q)` having coordinates in `[1/2, 1]`. -/
theorem exists_reversible_to_firstQuadrant {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    quadrantFold p ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    quadrantFold q ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    ∃ R ∈ squareBitGPT.reversibleChannels,
      ∃ Rinv ∈ squareBitGPT.reversibleChannels,
        R (squareBitState p q) = squareBitState (quadrantFold p) (quadrantFold q) ∧
        Rinv (squareBitState (quadrantFold p) (quadrantFold q)) = squareBitState p q := by
  classical
  let b₁ : Bool := decide (1 / 2 ≤ p)
  let b₂ : Bool := decide (1 / 2 ≤ q)
  have hb₁ : (if b₁ then p else 1 - p) = quadrantFold p := by
    dsimp [b₁]; split_ifs with h1 <;> rw [decide_eq_true_iff] at h1
    · exact (quadrantFold_eq_self h1).symm
    · exact (quadrantFold_eq_one_sub (le_of_not_ge h1)).symm
  have hb₂ : (if b₂ then q else 1 - q) = quadrantFold q := by
    dsimp [b₂]; split_ifs with h2 <;> rw [decide_eq_true_iff] at h2
    · exact (quadrantFold_eq_self h2).symm
    · exact (quadrantFold_eq_one_sub (le_of_not_ge h2)).symm
  have hfwd : squareBitSignFlip b₁ b₂ (squareBitState p q) =
      squareBitState (quadrantFold p) (quadrantFold q) := by
    rw [squareBitSignFlip_squareBitState, hb₁, hb₂]
  refine ⟨quadrantFold_mem_Icc hp, quadrantFold_mem_Icc hq,
    squareBitSignFlip b₁ b₂, squareBitSignFlip_mem_reversibleChannels b₁ b₂,
    squareBitSignFlip b₁ b₂, squareBitSignFlip_mem_reversibleChannels b₁ b₂,
    hfwd, ?_⟩
  rw [← hfwd, squareBitSignFlip_involutive]

/-! ### Reachable Polytope `S^ω_BiSto` and Bistochastic State Transformations -/

/-- The four signed-maximum corners `(± m, ± m, 1)` with `m = max |ω 0| |ω 1|` spanning the
bistochastic reachable polytope of `ω`. -/
def biStoOrbitCorner (ω : Fin 3 → ℝ) (b : Bool × Bool) : Fin 3 → ℝ :=
  let m := max |ω 0| |ω 1|
  ![if b.1 then m else -m, if b.2 then m else -m, 1]

@[simp]
lemma biStoOrbitCorner_zero (ω : Fin 3 → ℝ) (b : Bool × Bool) :
    biStoOrbitCorner ω b 0 = if b.1 then max |ω 0| |ω 1| else -max |ω 0| |ω 1| := by rfl

@[simp]
lemma biStoOrbitCorner_one (ω : Fin 3 → ℝ) (b : Bool × Bool) :
    biStoOrbitCorner ω b 1 = if b.2 then max |ω 0| |ω 1| else -max |ω 0| |ω 1| := by rfl

@[simp]
lemma biStoOrbitCorner_two (ω : Fin 3 → ℝ) (b : Bool × Bool) :
    biStoOrbitCorner ω b 2 = 1 := by rfl

/-- When `1 / 2 ≤ p ≤ q`, the four corners of `biStoOrbitCorner (squareBitState p q)` coincide
with `(q, q)`, `(1 - q, q)`, `(q, 1 - q)`, and `(1 - q, 1 - q)` in `squareBitState` coordinates. -/
theorem biStoOrbitCorner_firstQuadrant_of_le {p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p ≤ q) :
    biStoOrbitCorner (squareBitState p q) (true, true) = squareBitState q q ∧
    biStoOrbitCorner (squareBitState p q) (false, true) = squareBitState (1 - q) q ∧
    biStoOrbitCorner (squareBitState p q) (true, false) = squareBitState q (1 - q) ∧
    biStoOrbitCorner (squareBitState p q) (false, false) = squareBitState (1 - q) (1 - q) := by
  have hm : max |squareBitState p q 0| |squareBitState p q 1| = 2 * q - 1 := by
    rw [max_abs_squareBitState, quadrantFold_eq_self hp, quadrantFold_eq_self (le_trans hp hpq),
      max_eq_right hpq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, biStoOrbitCorner_zero,
      biStoOrbitCorner_one, biStoOrbitCorner_two, ↓reduceIte, Bool.false_eq_true] <;>
    (try rw [hm]) <;> simp <;> ring)

/-- Reachable polytope `S^ω_BiSto` under bistochastic channels, defined as the convex hull of the
four signed-maximum corners `biStoOrbitCorner ω b`. -/
def biStoOrbitPolytope (ω : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range (biStoOrbitCorner ω))

/-- Unfolding equation for `biStoOrbitPolytope`. -/
theorem biStoOrbitPolytope_def (ω : Fin 3 → ℝ) :
    biStoOrbitPolytope ω = convexHull ℝ (Set.range (biStoOrbitCorner ω)) := by rfl

private lemma abs_combo_le {x y a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) : |a * x + b * y| ≤ M := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by rw [← add_mul, hab, one_mul]

/-- Coordinate characterization of membership in `biStoOrbitPolytope ω`. -/
theorem mem_biStoOrbitPolytope_iff {ω ω' : Fin 3 → ℝ} :
    ω' ∈ biStoOrbitPolytope ω ↔
      max |ω' 0| |ω' 1| ≤ max |ω 0| |ω 1| ∧ ω' 2 = 1 := by
  let m := max |ω 0| |ω 1|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  constructor
  · intro hmem
    let B : Set (Fin 3 → ℝ) := {v | |v 0| ≤ m ∧ |v 1| ≤ m ∧ v 2 = 1}
    have hconv : Convex ℝ B := by
      intro x hx y hy a b ha hb hab
      refine ⟨abs_combo_le ha hb hab hx.1 hy.1, abs_combo_le ha hb hab hx.2.1 hy.2.1, ?_⟩
      change a * x 2 + b * y 2 = 1
      rw [hx.2.2, hy.2.2]; linarith
    have hsub : Set.range (biStoOrbitCorner ω) ⊆ B := by
      rintro _ ⟨⟨b₁, b₂⟩, rfl⟩
      have habs : |(max |ω 0| |ω 1|)| = m := abs_of_nonneg hm_nn
      cases b₁ <;> cases b₂ <;> simp [B, biStoOrbitCorner, habs]
    obtain ⟨hx0, hx1, hx2⟩ := convexHull_min hsub hconv hmem
    exact ⟨max_le hx0 hx1, hx2⟩
  · rintro ⟨hmax, hz⟩
    have hx0 : |ω' 0| ≤ m := le_trans (le_max_left _ _) hmax
    have hx1 : |ω' 1| ≤ m := le_trans (le_max_right _ _) hmax
    by_cases hm0 : m = 0
    · have h0 : ω' 0 = 0 := abs_nonpos_iff.mp (hm0 ▸ hx0)
      have h1 : ω' 1 = 0 := abs_nonpos_iff.mp (hm0 ▸ hx1)
      have hω' : ω' = biStoOrbitCorner ω (true, true) := by
        ext j; fin_cases j <;> simp [biStoOrbitCorner, m, hm0, h0, h1, hz]
      rw [hω', biStoOrbitPolytope_def]
      exact subset_convexHull ℝ _ ⟨(true, true), rfl⟩
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      have hx0' := abs_le.mp hx0
      have hx1' := abs_le.mp hx1
      let u := (ω' 0 + m) / (2 * m)
      let v := (ω' 1 + m) / (2 * m)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
      have hu1 : 0 ≤ 1 - u := by
        dsimp [u]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hv0 : 0 ≤ v := div_nonneg (by linarith) (by positivity)
      have hv1 : 0 ≤ 1 - v := by
        dsimp [v]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      let w : Bool × Bool → ℝ := fun ⟨b₁, b₂⟩ ↦
        (if b₁ then u else 1 - u) * (if b₂ then v else 1 - v)
      have hw_nn : ∀ b : Bool × Bool, 0 ≤ w b := by
        rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> dsimp [w] <;> positivity
      have hw_sum : ∑ b : Bool × Bool, w b = 1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]
        ring
      rw [biStoOrbitPolytope_def, convexHull_eq]
      refine ⟨Bool × Bool, Finset.univ, w, biStoOrbitCorner ω,
        fun b _ ↦ hw_nn b, hw_sum, fun b _ ↦ ⟨b, rfl⟩, ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext j
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, w]
      fin_cases j
      · simp only [Fin.zero_eta, biStoOrbitCorner_zero, ↓reduceIte, Bool.false_eq_true]
        change u * v * m + u * (1 - v) * m + ((1 - u) * v * -m + (1 - u) * (1 - v) * -m) = ω' 0
        dsimp [u]
        field_simp [ne_of_gt hm_pos]
        ring
      · simp only [Fin.mk_one, biStoOrbitCorner_one, ↓reduceIte, Bool.false_eq_true]
        change u * v * m + u * (1 - v) * -m + ((1 - u) * v * m + (1 - u) * (1 - v) * -m) = ω' 1
        dsimp [v]
        field_simp [ne_of_gt hm_pos]
        ring
      · simp only [Fin.reduceFinMk, biStoOrbitCorner_two, ↓reduceIte, Bool.false_eq_true, hz]
        ring

private lemma squareBitExtremeChannel_same_apply (i : Fin 2) (c₁ c₂ : Bool) (ω : Fin 3 → ℝ) :
    squareBitExtremeChannel ((i.castSucc, c₁), (i.castSucc, c₂)) ω =
      ![(if c₁ then 1 else -1) * ω i.castSucc,
        (if c₂ then 1 else -1) * ω i.castSucc, ω 2] := by
  rw [squareBitExtremeChannel_def]
  ext j; fin_cases i <;> fin_cases j <;> cases c₁ <;> cases c₂ <;> simp [dotProduct]

private lemma signed_abs_mul (b : Bool) (x : ℝ) :
    (if (if b then decide (0 ≤ x) else !decide (0 ≤ x)) then (1 : ℝ) else -1) * x =
      if b then |x| else -|x| := by
  by_cases hx : 0 ≤ x
  · cases b <;> simp [hx, abs_of_nonneg hx]
  · cases b <;> simp [hx, abs_of_neg (lt_of_not_ge hx)]

/-- For every normalized state `ω ∈ squareBitStates`, the set of states reachable from `ω` under
`BiSto_□` coincides with `biStoOrbitPolytope ω` and lies inside `squareBitStates`. -/
theorem biSto_reachable_eq_orbitPolytope {ω : Fin 3 → ℝ} (hω : ω ∈ squareBitStates) :
    {T ω | T ∈ squareBitGPT.biStoChannels squareBitMixedState} = biStoOrbitPolytope ω ∧
    biStoOrbitPolytope ω ⊆ squareBitStates := by
  obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, hω2⟩ := mem_squareBitStates_iff.mp hω
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨r, s, rfl, hr2, hs2, hr, hs⟩ := mem_squareBitBiSto_iff.mp hT
    rw [mem_biStoOrbitPolytope_iff]
    let m := max |ω 0| |ω 1|
    have hm0 : |ω 0| ≤ m := le_max_left _ _
    have hm1 : |ω 1| ≤ m := le_max_right _ _
    have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) hm0
    have hrow : ∀ v : Fin 3 → ℝ, v 2 = 0 → |v 0| + |v 1| ≤ 1 → |v ⬝ᵥ ω| ≤ m := by
      intro v hv2 hvl1
      have hdot : v ⬝ᵥ ω = v 0 * ω 0 + v 1 * ω 1 := by
        simp [dotProduct, Fin.sum_univ_three, hv2]
      rw [hdot]
      calc |v 0 * ω 0 + v 1 * ω 1|
          ≤ |v 0 * ω 0| + |v 1 * ω 1| := abs_add_le _ _
        _ = |v 0| * |ω 0| + |v 1| * |ω 1| := by rw [abs_mul, abs_mul]
        _ ≤ |v 0| * m + |v 1| * m :=
            add_le_add (mul_le_mul_of_nonneg_left hm0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _))
        _ = (|v 0| + |v 1|) * m := by ring
        _ ≤ 1 * m := mul_le_mul_of_nonneg_right hvl1 hm_nn
        _ = m := one_mul m
    simp only [squareBitChannel_apply_zero, squareBitChannel_apply_one, squareBitChannel_apply_two]
    exact ⟨max_le (hrow r hr2 hr) (hrow s hs2 hs), hω2⟩
  · have hconv_reach : Convex ℝ {T ω | T ∈ squareBitGPT.biStoChannels squareBitMixedState} := by
      have himg : {T ω | T ∈ squareBitGPT.biStoChannels squareBitMixedState} =
          (LinearMap.applyₗ ω) '' (squareBitGPT.biStoChannels squareBitMixedState) := by
        ext v; simp
      rw [himg]
      exact (squareBitGPT.convex_biStoChannels squareBitMixedState).linear_image
        (LinearMap.applyₗ ω)
    rw [biStoOrbitPolytope_def]
    refine convexHull_min ?_ hconv_reach
    rintro _ ⟨⟨b₁, b₂⟩, rfl⟩
    classical
    rcases le_total |ω 1| |ω 0| with hle | hle
    · let c₁ : Bool := if b₁ then decide (0 ≤ ω 0) else !decide (0 ≤ ω 0)
      let c₂ : Bool := if b₂ then decide (0 ≤ ω 0) else !decide (0 ≤ ω 0)
      refine ⟨squareBitExtremeChannel ((0, c₁), (0, c₂)), ?_, ?_⟩
      · rw [squareBit_biStoChannels_eq]
        exact subset_convexHull ℝ _ ⟨((0, c₁), (0, c₂)), by simp, rfl⟩
      · have hsame := squareBitExtremeChannel_same_apply 0 c₁ c₂ ω
        simp only [Fin.castSucc_zero] at hsame; rw [hsame]
        have hm : max |ω 0| |ω 1| = |ω 0| := max_eq_left hle
        ext j; fin_cases j
        · simpa [c₁, biStoOrbitCorner, hm] using signed_abs_mul b₁ (ω 0)
        · simpa [c₂, biStoOrbitCorner, hm] using signed_abs_mul b₂ (ω 0)
        · simp [biStoOrbitCorner, hω2]
    · let c₁ : Bool := if b₁ then decide (0 ≤ ω 1) else !decide (0 ≤ ω 1)
      let c₂ : Bool := if b₂ then decide (0 ≤ ω 1) else !decide (0 ≤ ω 1)
      refine ⟨squareBitExtremeChannel ((1, c₁), (1, c₂)), ?_, ?_⟩
      · rw [squareBit_biStoChannels_eq]
        exact subset_convexHull ℝ _ ⟨((1, c₁), (1, c₂)), by simp, rfl⟩
      · have hsame := squareBitExtremeChannel_same_apply 1 c₁ c₂ ω
        simp only [Fin.castSucc_one] at hsame; rw [hsame]
        have hm : max |ω 0| |ω 1| = |ω 1| := max_eq_right hle
        ext j; fin_cases j
        · simpa [c₁, biStoOrbitCorner, hm] using signed_abs_mul b₁ (ω 1)
        · simpa [c₂, biStoOrbitCorner, hm] using signed_abs_mul b₂ (ω 1)
        · simp [biStoOrbitCorner, hω2]
  · intro ω' hω'
    obtain ⟨hmax, hz⟩ := mem_biStoOrbitPolytope_iff.mp hω'
    have hm_le : max |ω 0| |ω 1| ≤ 1 := max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩)
    have h0' := abs_le.mp (le_trans (le_max_left _ _) (le_trans hmax hm_le))
    have h1' := abs_le.mp (le_trans (le_max_right _ _) (le_trans hmax hm_le))
    exact mem_squareBitStates_iff.mpr ⟨h0', h1', hz⟩

/-- Coordinate form of the bistochastic state-transformation criterion on `squareBitStates`. -/
theorem squareBit_biSto_transform_iff_coords {ω ω' : Fin 3 → ℝ}
    (hω : ω ∈ squareBitStates) (hω' : ω' ∈ squareBitStates) :
    (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState, T ω = ω') ↔
      max |ω' 0| |ω' 1| ≤ max |ω 0| |ω 1| := by
  have hreach := (biSto_reachable_eq_orbitPolytope hω).1
  change ω' ∈ {T ω | T ∈ squareBitGPT.biStoChannels squareBitMixedState} ↔ _
  rw [hreach, mem_biStoOrbitPolytope_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_squareBitStates_iff.mp hω').2.2⟩⟩

/-- Repaired bistochastic state-transformation criterion across all `p, q, p', q' ∈ [0, 1]`. -/
theorem squareBit_biSto_transform_iff {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1) :
    (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
        T (squareBitState p q) = squareBitState p' q') ↔
      max (quadrantFold p') (quadrantFold q') ≤ max (quadrantFold p) (quadrantFold q) := by
  rw [squareBit_biSto_transform_iff_coords (squareBitState_mem_states hp hq)
    (squareBitState_mem_states hp' hq'), max_abs_squareBitState, max_abs_squareBitState]
  constructor <;> intro h <;> linarith

/-- First-quadrant bistochastic state-transformation criterion for `p, q, p', q' ∈ [1/2, 1]`. -/
theorem squareBit_biSto_transform_iff_firstQuadrant {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (hq : q ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (1 / 2 : ℝ) 1) (hq' : q' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
        T (squareBitState p q) = squareBitState p' q') ↔
      max p' q' ≤ max p q := by
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by norm_num)
  rw [squareBit_biSto_transform_iff (hsub hp) (hsub hq) (hsub hp') (hsub hq'),
    quadrantFold_eq_self hp.1, quadrantFold_eq_self hq.1,
    quadrantFold_eq_self hp'.1, quadrantFold_eq_self hq'.1]

/-- Counterexample on full `S_□` to the unguarded inequality `max p' q' ≤ max p q` for `BiSto_□`:
the `180°` rotation maps `squareBitState 0 0` (`ω₃`) to `squareBitState 1 1` (`ω₁`), while
`max 1 1 ≤ max 0 0` fails. -/
theorem theorem4_literal_false_on_full_square :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
      T (squareBitState 0 0) = squareBitState 1 1) ∧
    ¬ (max (1 : ℝ) 1 ≤ max 0 0) := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_, by norm_num⟩
  refine ⟨squareBitSignFlip false false, ?_, ?_⟩
  · apply squareBit_raRe_ssubset_biSto.1.1
    rw [GPT.raReChannels_def]
    exact subset_convexHull ℝ _ (squareBitSignFlip_mem_reversibleChannels false false)
  · have h := squareBitSignFlip_squareBitState false false 0 0
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h
    exact h

/-! ### Reachable Polytope `S^ω_RaRe`, Random Reversible Transformations, and Resource Gap -/

/-- Reachable polytope `S^ω_RaRe` under random reversible channels, defined as the convex hull of
the reversible orbit `{R ω | R ∈ squareBitGPT.reversibleChannels}`. -/
def raReOrbitPolytope (ω : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ {R ω | R ∈ squareBitGPT.reversibleChannels}

/-- Unfolding equation for `raReOrbitPolytope`. -/
theorem raReOrbitPolytope_def (ω : Fin 3 → ℝ) :
    raReOrbitPolytope ω = convexHull ℝ {R ω | R ∈ squareBitGPT.reversibleChannels} := by
  rfl

/-- The eight signed-permutation vertices `ω'_1, ..., ω'_8` generated from `squareBitState p q`
under the dihedral reversible group. -/
def raReOrbitVertex (p q : ℝ) : Fin 8 → (Fin 3 → ℝ)
  | 0 => squareBitState p q
  | 1 => squareBitState q p
  | 2 => squareBitState q (1 - p)
  | 3 => squareBitState p (1 - q)
  | 4 => squareBitState (1 - p) (1 - q)
  | 5 => squareBitState (1 - q) (1 - p)
  | 6 => squareBitState (1 - q) p
  | 7 => squareBitState (1 - p) q

private lemma squareBitSwapFlip_apply (b₁ b₂ : Bool) (ω : Fin 3 → ℝ) :
    squareBitExtremeChannel ((1, b₁), (0, b₂)) ω =
      ![(if b₁ then 1 else -1) * ω 1, (if b₂ then 1 else -1) * ω 0, ω 2] := by
  rw [squareBitExtremeChannel_def]
  ext j; fin_cases j <;> cases b₁ <;> cases b₂ <;> simp [dotProduct]

private lemma squareBitSwapFlip_squareBitState (b₁ b₂ : Bool) (p q : ℝ) :
    squareBitExtremeChannel ((1, b₁), (0, b₂)) (squareBitState p q) =
      squareBitState (if b₁ then q else 1 - q) (if b₂ then p else 1 - p) := by
  ext j; fin_cases j <;> cases b₁ <;> cases b₂ <;> simp [squareBitSwapFlip_apply] <;> ring

/-- The reversible orbit of `squareBitState p q` equals the range of `raReOrbitVertex p q`. -/
theorem reversible_orbit_squareBitState_eq_range (p q : ℝ) :
    {R (squareBitState p q) | R ∈ squareBitGPT.reversibleChannels} =
      Set.range (raReOrbitVertex p q) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨R, hR, rfl⟩
    rw [squareBit_reversibleChannels_eq] at hR
    rcases hR with ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, hidx, rfl⟩
    rw [Set.mem_ofPred_eq, isReversibleChannelIdx_iff] at hidx
    rcases hidx with ⟨hi2, hj2, hij⟩
    fin_cases i <;> fin_cases j <;> try contradiction
    · change squareBitSignFlip b₁ b₂ (squareBitState p q) ∈ Set.range (raReOrbitVertex p q)
      rw [squareBitSignFlip_squareBitState]
      cases b₁ <;> cases b₂ <;> [exact ⟨4, rfl⟩; exact ⟨7, rfl⟩; exact ⟨3, rfl⟩; exact ⟨0, rfl⟩]
    · change squareBitExtremeChannel ((1, b₁), (0, b₂)) (squareBitState p q) ∈
        Set.range (raReOrbitVertex p q)
      rw [squareBitSwapFlip_squareBitState]
      cases b₁ <;> cases b₂ <;> [exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
  · rintro _ ⟨k, rfl⟩
    let idx : Fin 8 → (Fin 3 × Bool) × (Fin 3 × Bool)
      | 0 => ((0, true), (1, true))
      | 1 => ((1, true), (0, true))
      | 2 => ((1, true), (0, false))
      | 3 => ((0, true), (1, false))
      | 4 => ((0, false), (1, false))
      | 5 => ((1, false), (0, false))
      | 6 => ((1, false), (0, true))
      | 7 => ((0, false), (1, true))
    refine ⟨squareBitExtremeChannel (idx k), ?_, ?_⟩
    · rw [squareBit_reversibleChannels_eq]
      exact ⟨idx k, by fin_cases k <;> simp [idx], rfl⟩
    · fin_cases k
      · simpa [idx, raReOrbitVertex, ← squareBitSignFlip_def] using
          squareBitSignFlip_squareBitState true true p q
      · simpa [idx, raReOrbitVertex] using squareBitSwapFlip_squareBitState true true p q
      · simpa [idx, raReOrbitVertex] using squareBitSwapFlip_squareBitState true false p q
      · simpa [idx, raReOrbitVertex, ← squareBitSignFlip_def] using
          squareBitSignFlip_squareBitState true false p q
      · simpa [idx, raReOrbitVertex, ← squareBitSignFlip_def] using
          squareBitSignFlip_squareBitState false false p q
      · simpa [idx, raReOrbitVertex] using squareBitSwapFlip_squareBitState false false p q
      · simpa [idx, raReOrbitVertex] using squareBitSwapFlip_squareBitState false true p q
      · simpa [idx, raReOrbitVertex, ← squareBitSignFlip_def] using
          squareBitSignFlip_squareBitState false true p q

/-- For `squareBitState p q`, `raReOrbitPolytope` equals the convex hull of the eight vertices
`raReOrbitVertex p q`. -/
theorem raReOrbitPolytope_squareBitState (p q : ℝ) :
    raReOrbitPolytope (squareBitState p q) = convexHull ℝ (Set.range (raReOrbitVertex p q)) := by
  rw [raReOrbitPolytope_def, reversible_orbit_squareBitState_eq_range]

private lemma reversibleChannels_comp {R S : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hR : R ∈ squareBitGPT.reversibleChannels) (hS : S ∈ squareBitGPT.reversibleChannels) :
    R.comp S ∈ squareBitGPT.reversibleChannels := by
  rw [GPT.mem_reversibleChannels_iff] at hR hS ⊢
  rcases hR with ⟨eR, rfl, heR, heR_symm⟩
  rcases hS with ⟨eS, rfl, heS, heS_symm⟩
  exact ⟨eS.trans eR, rfl, heR.comp heS, heS_symm.comp heR_symm⟩

private lemma reversible_maps_raReOrbitPolytope {ω z : Fin 3 → ℝ}
    {R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} (hR : R ∈ squareBitGPT.reversibleChannels)
    (hz : z ∈ raReOrbitPolytope ω) : R z ∈ raReOrbitPolytope ω := by
  have hconv : Convex ℝ (R ⁻¹' raReOrbitPolytope ω) := by
    rw [raReOrbitPolytope_def]; exact (convex_convexHull ℝ _).linear_preimage R
  have hsub : {S ω | S ∈ squareBitGPT.reversibleChannels} ⊆ R ⁻¹' raReOrbitPolytope ω := by
    rintro _ ⟨S, hS, rfl⟩
    rw [Set.mem_preimage, raReOrbitPolytope_def]
    exact subset_convexHull ℝ _ ⟨R.comp S, reversibleChannels_comp hR hS, rfl⟩
  rw [raReOrbitPolytope_def] at hz
  exact convexHull_min hsub hconv hz

private lemma rect_mem_raReOrbitPolytope {ω : Fin 3 → ℝ} {x₀ y₀ x y : ℝ}
    (hz : ![x₀, y₀, 1] ∈ raReOrbitPolytope ω) (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀)
    (hx : |x| ≤ x₀) (hy : |y| ≤ y₀) :
    ![x, y, 1] ∈ raReOrbitPolytope ω := by
  have hconv : Convex ℝ (raReOrbitPolytope ω) := by
    rw [raReOrbitPolytope_def]; exact convex_convexHull ℝ _
  have hx_step : ![x, y₀, 1] ∈ raReOrbitPolytope ω := by
    by_cases hx0 : x₀ = 0
    · simpa [hx0, abs_nonpos_iff.mp (hx0 ▸ hx)] using hz
    · have hx_pos : 0 < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hx0)
      have hneg : ![-x₀, y₀, 1] ∈ raReOrbitPolytope ω := by
        simpa using reversible_maps_raReOrbitPolytope
          (squareBitSignFlip_mem_reversibleChannels false true) hz
      have hx' := abs_le.mp hx
      let α := (x₀ + x) / (2 * x₀)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by positivity)
      have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hcomb := hconv hz hneg hα0 hα1 (by ring)
      have heq : α • ![x₀, y₀, 1] + (1 - α) • ![-x₀, y₀, 1] = ![x, y₀, 1] := by
        ext j; fin_cases j <;> simp [α] <;> field_simp [ne_of_gt hx_pos] <;> ring
      rwa [heq] at hcomb
  by_cases hy0 : y₀ = 0
  · simpa [hy0, abs_nonpos_iff.mp (hy0 ▸ hy)] using hx_step
  · have hy_pos : 0 < y₀ := lt_of_le_of_ne hy₀ (Ne.symm hy0)
    have hneg : ![x, -y₀, 1] ∈ raReOrbitPolytope ω := by
      simpa using reversible_maps_raReOrbitPolytope
        (squareBitSignFlip_mem_reversibleChannels true false) hx_step
    have hy' := abs_le.mp hy
    let β := (y₀ + y) / (2 * y₀)
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by positivity)
    have hβ1 : 0 ≤ 1 - β := by dsimp [β]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hcomb := hconv hx_step hneg hβ0 hβ1 (by ring)
    have heq : β • ![x, y₀, 1] + (1 - β) • ![x, -y₀, 1] = ![x, y, 1] := by
      ext j; fin_cases j <;> simp [β] <;> field_simp [ne_of_gt hy_pos] <;> ring
    rwa [heq] at hcomb

/-- Coordinate characterization of `raReOrbitPolytope ω` for normalized states (`ω 2 = 1`). -/
theorem mem_raReOrbitPolytope_iff {ω ω' : Fin 3 → ℝ} (hω2 : ω 2 = 1) :
    ω' ∈ raReOrbitPolytope ω ↔
      max |ω' 0| |ω' 1| ≤ max |ω 0| |ω 1| ∧
      |ω' 0| + |ω' 1| ≤ |ω 0| + |ω 1| ∧
      ω' 2 = 1 := by
  constructor
  · intro hmem
    let M := max |ω 0| |ω 1|
    let S := |ω 0| + |ω 1|
    let B : Set (Fin 3 → ℝ) := {v | |v 0| ≤ M ∧ |v 1| ≤ M ∧ |v 0| + |v 1| ≤ S ∧ v 2 = 1}
    have hconv : Convex ℝ B := by
      intro x hx y hy c d hc hd hcd
      refine ⟨abs_combo_le hc hd hcd hx.1 hy.1, abs_combo_le hc hd hcd hx.2.1 hy.2.1, ?_, ?_⟩
      · have h0 := abs_add_le (c * x 0) (d * y 0)
        have h1 := abs_add_le (c * x 1) (d * y 1)
        simp only [abs_mul, abs_of_nonneg hc, abs_of_nonneg hd] at h0 h1
        change |c * x 0 + d * y 0| + |c * x 1 + d * y 1| ≤ S
        have hsum_le : c * (|x 0| + |x 1|) + d * (|y 0| + |y 1|) ≤ c * S + d * S :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 hc)
            (mul_le_mul_of_nonneg_left hy.2.2.1 hd)
        have hcdS : c * S + d * S = S := by rw [← add_mul, hcd, one_mul]
        linarith
      · change c * x 2 + d * y 2 = 1
        rw [hx.2.2.2, hy.2.2.2]; linarith
    have hsub : {R ω | R ∈ squareBitGPT.reversibleChannels} ⊆ B := by
      rintro _ ⟨R, hR, rfl⟩
      rw [squareBit_reversibleChannels_eq] at hR
      rcases hR with ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, hidx, rfl⟩
      rw [Set.mem_ofPred_eq, isReversibleChannelIdx_iff] at hidx
      rcases hidx with ⟨hi2, hj2, hij⟩
      fin_cases i <;> fin_cases j <;> try contradiction
      · cases b₁ <;> cases b₂ <;> simp [B, M, S, ← squareBitSignFlip_def, hω2]
      · cases b₁ <;> cases b₂ <;> simp [B, M, S, squareBitSwapFlip_apply, hω2, add_comm]
    rw [raReOrbitPolytope_def] at hmem
    obtain ⟨hx0, hx1, hxs, hxz⟩ := convexHull_min hsub hconv hmem
    exact ⟨max_le hx0 hx1, hxs, hxz⟩
  · rintro ⟨hmax, hsum, hω'2⟩
    classical
    let s₀ : Bool := decide (0 ≤ ω 0)
    let s₁ : Bool := decide (0 ≤ ω 1)
    have hs₀ : (if s₀ then (1 : ℝ) else -1) * ω 0 = |ω 0| := by
      by_cases h : 0 ≤ ω 0 <;> simp [s₀, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    have hs₁ : (if s₁ then (1 : ℝ) else -1) * ω 1 = |ω 1| := by
      by_cases h : 0 ≤ ω 1 <;> simp [s₁, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    have hid_mem : ![|ω 0|, |ω 1|, 1] ∈ raReOrbitPolytope ω := by
      rw [raReOrbitPolytope_def]
      refine subset_convexHull ℝ _ ⟨squareBitSignFlip s₀ s₁,
        squareBitSignFlip_mem_reversibleChannels s₀ s₁, ?_⟩
      ext j; fin_cases j <;> simp [hs₀, hs₁, hω2]
    have hswap_mem : ![|ω 1|, |ω 0|, 1] ∈ raReOrbitPolytope ω := by
      rw [raReOrbitPolytope_def]
      refine subset_convexHull ℝ _ ⟨squareBitExtremeChannel ((1, s₁), (0, s₀)), ?_, ?_⟩
      · rw [squareBit_reversibleChannels_eq]
        exact ⟨((1, s₁), (0, s₀)), by simp, rfl⟩
      · rw [squareBitSwapFlip_apply]
        ext j; fin_cases j <;> simp [hs₀, hs₁, hω2]
    let a := min |ω 0| |ω 1|
    let b := max |ω 0| |ω 1|
    have ha_nn : 0 ≤ a := le_min (abs_nonneg _) (abs_nonneg _)
    have hb_nn : 0 ≤ b := le_trans (abs_nonneg _) (le_max_left _ _)
    have hab_sum : a + b = |ω 0| + |ω 1| := min_add_max |ω 0| |ω 1|
    have hab_mem : ![a, b, 1] ∈ raReOrbitPolytope ω ∧ ![b, a, 1] ∈ raReOrbitPolytope ω := by
      rcases le_total |ω 0| |ω 1| with hle | hle
      · simpa [a, b, min_eq_left hle, max_eq_right hle] using ⟨hid_mem, hswap_mem⟩
      · simpa [a, b, min_eq_right hle, max_eq_left hle] using ⟨hswap_mem, hid_mem⟩
    have hω'_eq : ω' = ![ω' 0, ω' 1, 1] := by ext j; fin_cases j <;> simp [hω'2]
    rw [hω'_eq]
    have hx_le_b : |ω' 0| ≤ b := le_trans (le_max_left _ _) hmax
    have hy_le_b : |ω' 1| ≤ b := le_trans (le_max_right _ _) hmax
    by_cases hxa : |ω' 0| ≤ a
    · exact rect_mem_raReOrbitPolytope hab_mem.1 ha_nn hb_nn hxa hy_le_b
    · have ha_lt_x : a < |ω' 0| := lt_of_not_ge hxa
      have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_lt_of_le ha_lt_x hx_le_b)
      let u := |ω' 0|
      let v' := a + b - u
      let t := (b - u) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_le_b) (le_of_lt hba_pos)
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one hba_pos]; linarith
      have hseg : ![u, v', 1] ∈ raReOrbitPolytope ω := by
        have hconv : Convex ℝ (raReOrbitPolytope ω) := by
          rw [raReOrbitPolytope_def]; exact convex_convexHull ℝ _
        have hcomb := hconv hab_mem.1 hab_mem.2 ht0 ht1 (by ring)
        have heq : t • ![a, b, 1] + (1 - t) • ![b, a, 1] = ![u, v', 1] := by
          ext j; fin_cases j <;> simp [t, v'] <;> field_simp [ne_of_gt hba_pos] <;> ring
        rwa [heq] at hcomb
      have hy_le_v' : |ω' 1| ≤ v' := by dsimp [u, v']; linarith
      have hv'_nn : 0 ≤ v' := le_trans (abs_nonneg _) hy_le_v'
      exact rect_mem_raReOrbitPolytope hseg (abs_nonneg _) hv'_nn le_rfl hy_le_v'

/-- For every normalized state `ω ∈ squareBitStates`, the set of states reachable from `ω` under
`RaRe_□` coincides with `raReOrbitPolytope ω` and lies inside `squareBitStates`. -/
theorem raRe_reachable_eq_orbitPolytope {ω : Fin 3 → ℝ} (hω : ω ∈ squareBitStates) :
    {T ω | T ∈ squareBitGPT.raReChannels} = raReOrbitPolytope ω ∧
    raReOrbitPolytope ω ⊆ squareBitStates := by
  refine ⟨?_, ?_⟩
  · have himg : {T ω | T ∈ squareBitGPT.raReChannels} =
        (LinearMap.applyₗ ω) '' (convexHull ℝ squareBitGPT.reversibleChannels) := by
      ext v; simp [GPT.raReChannels_def]
    rw [himg, (LinearMap.applyₗ ω).image_convexHull, raReOrbitPolytope_def]
    rfl
  · have hc : Convex ℝ squareBitStates := by
      simpa [squareBitGPT_states] using squareBitGPT.convex_states
    rw [raReOrbitPolytope_def]
    refine convexHull_min ?_ hc
    rintro _ ⟨R, hR, rfl⟩
    have hch := squareBitGPT.reversibleChannels_subset_channels hR
    rw [GPT.mem_channels_iff, squareBitGPT_states] at hch
    exact hch hω

/-- Coordinate form of the `RaRe_□` state-transformation criterion on `squareBitStates`. -/
theorem squareBit_raRe_transform_iff_coords {ω ω' : Fin 3 → ℝ}
    (hω : ω ∈ squareBitStates) (hω' : ω' ∈ squareBitStates) :
    (∃ T ∈ squareBitGPT.raReChannels, T ω = ω') ↔
      max |ω' 0| |ω' 1| ≤ max |ω 0| |ω 1| ∧ |ω' 0| + |ω' 1| ≤ |ω 0| + |ω 1| := by
  have hreach := (raRe_reachable_eq_orbitPolytope hω).1
  change ω' ∈ {T ω | T ∈ squareBitGPT.raReChannels} ↔ _
  rw [hreach, mem_raReOrbitPolytope_iff (mem_squareBitStates_iff.mp hω).2.2]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (mem_squareBitStates_iff.mp hω').2.2⟩⟩

/-- Repaired `RaRe_□` state-transformation criterion across all `p, q, p', q' ∈ [0, 1]`. -/
theorem squareBit_raRe_transform_iff {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hq' : q' ∈ Set.Icc (0 : ℝ) 1) :
    (∃ T ∈ squareBitGPT.raReChannels,
        T (squareBitState p q) = squareBitState p' q') ↔
      max (quadrantFold p') (quadrantFold q') ≤ max (quadrantFold p) (quadrantFold q) ∧
      quadrantFold p' + quadrantFold q' ≤ quadrantFold p + quadrantFold q := by
  rw [squareBit_raRe_transform_iff_coords (squareBitState_mem_states hp hq)
    (squareBitState_mem_states hp' hq'), max_abs_squareBitState, max_abs_squareBitState,
    sum_abs_squareBitState, sum_abs_squareBitState]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- First-quadrant `RaRe_□` state-transformation criterion for `p, q, p', q' ∈ [1/2, 1]`. -/
theorem squareBit_raRe_transform_iff_firstQuadrant {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (hq : q ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (1 / 2 : ℝ) 1) (hq' : q' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (∃ T ∈ squareBitGPT.raReChannels,
        T (squareBitState p q) = squareBitState p' q') ↔
      max p' q' ≤ max p q ∧ p' + q' ≤ p + q := by
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_left (by norm_num)
  rw [squareBit_raRe_transform_iff (hsub hp) (hsub hq) (hsub hp') (hsub hq'),
    quadrantFold_eq_self hp.1, quadrantFold_eq_self hq.1,
    quadrantFold_eq_self hp'.1, quadrantFold_eq_self hq'.1]

/-- Counterexample on full `S_□` to the unguarded `RaRe_□` inequalities: `squareBitState 0 0`
(`ω₃`) maps reversibly (hence under `RaRe_□`) to `squareBitState 1 1` (`ω₁`), while
`max 1 1 ≤ max 0 0 ∧ 1 + 1 ≤ 0 + 0` fails. -/
theorem theorem5_literal_false_on_full_square :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∃ T ∈ squareBitGPT.raReChannels, T (squareBitState 0 0) = squareBitState 1 1) ∧
    ¬ (max (1 : ℝ) 1 ≤ max 0 0 ∧ (1 : ℝ) + 1 ≤ 0 + 0) := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨squareBitSignFlip false false, ?_, ?_⟩,
    by norm_num⟩
  · rw [GPT.raReChannels_def]
    exact subset_convexHull ℝ _ (squareBitSignFlip_mem_reversibleChannels false false)
  · have h := squareBitSignFlip_squareBitState false false 0 0
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h; exact h

/-- Explicit interior first-quadrant state pair `ω = squareBitState (3/5) (4/5)` and
`ω' = squareBitState (4/5) (4/5)` achievable under `BiSto_□` yet impossible under `RaRe_□`. -/
theorem biSto_not_raRe_state_transform_witness :
    squareBitState (3 / 5) (4 / 5) ∈ squareBitStates ∧
    squareBitState (4 / 5) (4 / 5) ∈ squareBitStates ∧
    (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
      T (squareBitState (3 / 5) (4 / 5)) = squareBitState (4 / 5) (4 / 5)) ∧
    ¬ (∃ T ∈ squareBitGPT.raReChannels,
      T (squareBitState (3 / 5) (4 / 5)) = squareBitState (4 / 5) (4 / 5)) := by
  have h35 : (3 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h45 : (4 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h35' : (3 / 5 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  have h45' : (4 / 5 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  refine ⟨squareBitState_mem_states h35 h45, squareBitState_mem_states h45 h45, ?_, ?_⟩
  · rw [squareBit_biSto_transform_iff_firstQuadrant h35' h45' h45' h45']; norm_num
  · rw [squareBit_raRe_transform_iff_firstQuadrant h35' h45' h45' h45']; norm_num

/-- Strict single-copy state-transformation separation between `BiSto_□` and `RaRe_□`. -/
theorem exists_biSto_not_raRe_state_transform :
    ∃ ω ∈ squareBitStates, ∃ ω' ∈ squareBitStates,
      (∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState, T ω = ω') ∧
      ¬ (∃ T ∈ squareBitGPT.raReChannels, T ω = ω') := by
  obtain ⟨hω, hω', hbi, hnra⟩ := biSto_not_raRe_state_transform_witness
  exact ⟨_, hω, _, hω', hbi, hnra⟩

end Papers.arxiv_2406_08803
