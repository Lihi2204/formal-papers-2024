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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2406_08803.SquareBit

/-!
# Square-Bit Channel Polytope, Reversible Symmetries, and Single-Copy Birkhoff Violation

This module formalizes the channel polytope `T_□` of the square-bit operational theory, the
`6`-vertex octahedron in `ℝ³`, the `36` extreme channels in Table `tab1` (`Proposition 1` and
`Remark 1`), the `8` reversible dihedral symmetries and `RaRe_□`, the `16`-vertex bistochastic
polytope `BiSto_□` (`Remark 2`), and the strict single-copy Birkhoff violation `RaRe_□ ⊂ BiSto_□`
(`Theorem 1`).

## Main declarations

- `Papers.«arxiv-2406.08803».squareBitChannel`, `octahedronSet`, `gammaVec`,
  `octahedronSet_extremePoints`: normalization-preserving channel parametrization and the
  `6`-vertex octahedron.
- `Papers.«arxiv-2406.08803».squareBitExtremeChannel`, `squareBit_paramPolytope_extremePoints`,
  `squareBit_channels_eq_convexHull`, `squareBit_channels_extremePoints`,
  `squareBit_ncard_extremeChannels`: `Proposition 1` and `Remark 1` (`36` extreme channels).
- `Papers.«arxiv-2406.08803».squareBit_reversibleChannels_eq`,
  `squareBit_ncard_reversibleChannels`, `squareBit_raReChannels_eq`, `mem_squareBitBiSto_iff`,
  `squareBit_biStoChannels_eq`: `Remark 2` characterizations of `RaRe_□` and `BiSto_□`.
- `Papers.«arxiv-2406.08803».squareBitBirkhoffWitness`, `squareBit_raRe_ssubset_biSto`:
  `Theorem 1` (`RaRe_□ ⊂ BiSto_□ ⊂ T_□`).

## Source correspondence

- `Manuscript.tex` (`arXiv:2406.08803v1`), Section
  "Birkhoff-Violation in Non-Quantum GPTs" (Proposition `prop1`, Table `tab1`, Theorem `theo1`,
  lines 80--119) and Appendix B (lines 1077--1144, Figure `fig3`, Remarks `extch` and `raext`).
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

/-! ### Channel Parametrization, Octahedron, and Proposition 1 -/

/-- Normalization-preserving linear transformation `T = [r, s, (0, 0, 1)]` on `Fin 3 → ℝ`. -/
def squareBitChannel (r s : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun ω := ![r ⬝ᵥ ω, s ⬝ᵥ ω, ω 2]
  map_add' x y := by
    ext j; fin_cases j <;> simp [dotProduct_add]
  map_smul' c x := by
    ext j; fin_cases j <;> simp [dotProduct_smul]

@[simp]
lemma squareBitChannel_apply_zero (r s ω : Fin 3 → ℝ) :
    squareBitChannel r s ω 0 = r ⬝ᵥ ω := by rfl

@[simp]
lemma squareBitChannel_apply_one (r s ω : Fin 3 → ℝ) :
    squareBitChannel r s ω 1 = s ⬝ᵥ ω := by rfl

@[simp]
lemma squareBitChannel_apply_two (r s ω : Fin 3 → ℝ) :
    squareBitChannel r s ω 2 = ω 2 := by rfl

/-- Equality characterization for `squareBitChannel r s`. -/
lemma squareBitChannel_eq_iff {r₁ s₁ r₂ s₂ : Fin 3 → ℝ} :
    squareBitChannel r₁ s₁ = squareBitChannel r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have hr : ∀ i : Fin 3, r₁ i = r₂ i := fun i ↦ by
      have := congrFun (LinearMap.congr_fun h (Pi.single i 1)) 0
      fin_cases i <;> simpa [squareBitChannel, dotProduct, Fin.sum_univ_three] using this
    have hs : ∀ i : Fin 3, s₁ i = s₂ i := fun i ↦ by
      have := congrFun (LinearMap.congr_fun h (Pi.single i 1)) 1
      fin_cases i <;> simpa [squareBitChannel, dotProduct, Fin.sum_univ_three] using this
    exact ⟨funext hr, funext hs⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma squareBitChannel_combo {r₁ s₁ r₂ s₂ : Fin 3 → ℝ} {a b : ℝ} (hab : a + b = 1) :
    a • squareBitChannel r₁ s₁ + b • squareBitChannel r₂ s₂ =
      squareBitChannel (a • r₁ + b • r₂) (a • s₁ + b • s₂) := by
  apply LinearMap.ext; intro ω
  ext j
  fin_cases j
  · simp [add_dotProduct, smul_dotProduct]
  · simp [add_dotProduct, smul_dotProduct]
  · simp
    linarith [congrArg (· * ω 2) hab]

private lemma sum_smul_dotProduct {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (v : ι → (Fin 3 → ℝ)) (ω : Fin 3 → ℝ) :
    (∑ i ∈ t, w i • v i) ⬝ᵥ ω = ∑ i ∈ t, w i * (v i ⬝ᵥ ω) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every normalization-preserving linear map on `S_□` has the form `squareBitChannel r s`. -/
lemma exists_rows_of_mem_squareBitChannels {T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hT : T ∈ squareBitGPT.channels) :
    ∃ r s : Fin 3 → ℝ, T = squareBitChannel r s := by
  have hu : squareBitGPT.unitEffect.comp T = squareBitGPT.unitEffect :=
    squareBitGPT.unitEffect_comp_channel_eq squareBitGPT_span_states hT
  let r : Fin 3 → ℝ := fun i ↦ T (Pi.single i 1) 0
  let s : Fin 3 → ℝ := fun i ↦ T (Pi.single i 1) 1
  refine ⟨r, s, ?_⟩
  apply LinearMap.ext; intro ω
  ext j
  have hω : ω = ω 0 • Pi.single 0 1 + ω 1 • Pi.single 1 1 + ω 2 • Pi.single 2 1 := by
    ext k; fin_cases k <;> simp
  fin_cases j
  · conv_lhs => rw [hω]
    simp [r, dotProduct, Fin.sum_univ_three, mul_comm]
  · conv_lhs => rw [hω]
    simp [s, dotProduct, Fin.sum_univ_three, mul_comm]
  · have h2 := LinearMap.congr_fun hu ω
    simpa using h2

/-- The octahedron polytope in `ℝ³` defined by the eight facet inequalities
`-1 ≤ ± r₁ ± r₂ + r₃ ≤ 1` (Appendix B, equations `ineqa`--`ineqd`). -/
def octahedronSet : Set (Fin 3 → ℝ) :=
  {r | ∀ i : Fin 4, r ⬝ᵥ squareBitVertex i ∈ Set.Icc (-1 : ℝ) 1}

/-- Equivalence between the facet inequalities of `octahedronSet` and the `ℓ¹` unit ball
`|r 0| + |r 1| + |r 2| ≤ 1`. -/
theorem mem_octahedronSet_iff_l1 {r : Fin 3 → ℝ} :
    r ∈ octahedronSet ↔ |r 0| + |r 1| + |r 2| ≤ 1 := by
  constructor
  · intro hr
    have h0 := hr 0; rw [← dotEffect_apply, dotEffect_vertex_zero] at h0
    have h1 := hr 1; rw [← dotEffect_apply, dotEffect_vertex_one] at h1
    have h2 := hr 2; rw [← dotEffect_apply, dotEffect_vertex_two] at h2
    have h3 := hr 3; rw [← dotEffect_apply, dotEffect_vertex_three] at h3
    rcases le_total 0 (r 0) with ha | ha <;>
      rcases le_total 0 (r 1) with hb | hb <;>
      rcases le_total 0 (r 2) with hc | hc
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]; linarith [h0.2]
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonpos hc]; linarith [h2.1]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg hc]; linarith [h1.2]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hc]; linarith [h3.1]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]; linarith [h3.2]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hc]; linarith [h1.1]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hc]; linarith [h2.2]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos hc]; linarith [h0.1]
  · intro hl1 i
    have h0 := le_abs_self (r 0); have h0' := neg_le_abs (r 0)
    have h1 := le_abs_self (r 1); have h1' := neg_le_abs (r 1)
    have h2 := le_abs_self (r 2); have h2' := neg_le_abs (r 2)
    fin_cases i
    · change r ⬝ᵥ squareBitVertex 0 ∈ Set.Icc (-1 : ℝ) 1
      rw [← dotEffect_apply, dotEffect_vertex_zero]; exact ⟨by linarith, by linarith⟩
    · change r ⬝ᵥ squareBitVertex 1 ∈ Set.Icc (-1 : ℝ) 1
      rw [← dotEffect_apply, dotEffect_vertex_one]; exact ⟨by linarith, by linarith⟩
    · change r ⬝ᵥ squareBitVertex 2 ∈ Set.Icc (-1 : ℝ) 1
      rw [← dotEffect_apply, dotEffect_vertex_two]; exact ⟨by linarith, by linarith⟩
    · change r ⬝ᵥ squareBitVertex 3 ∈ Set.Icc (-1 : ℝ) 1
      rw [← dotEffect_apply, dotEffect_vertex_three]; exact ⟨by linarith, by linarith⟩

/-- Channel membership in `T_□`: `squareBitChannel r s` is an allowed square-bit channel iff both
`r` and `s` lie in `octahedronSet`. -/
theorem squareBitChannel_mem_channels_iff {r s : Fin 3 → ℝ} :
    squareBitChannel r s ∈ squareBitGPT.channels ↔ r ∈ octahedronSet ∧ s ∈ octahedronSet := by
  simp only [GPT.mem_channels_iff, Set.MapsTo, squareBitGPT_states]
  constructor
  · intro hT
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · exact (mem_squareBitStates_iff.mp (hT (squareBitVertex_mem_states i))).1
    · exact (mem_squareBitStates_iff.mp (hT (squareBitVertex_mem_states i))).2.1
  · rintro ⟨hr, hs⟩
    have hsub : Set.range squareBitVertex ⊆ squareBitChannel r s ⁻¹' squareBitStates := by
      rintro _ ⟨i, rfl⟩
      rw [Set.mem_preimage, mem_squareBitStates_iff]
      exact ⟨hr i, hs i, by simp⟩
    have hconv : Convex ℝ (squareBitChannel r s ⁻¹' squareBitStates) := by
      have hc := squareBitGPT.convex_states.linear_preimage (squareBitChannel r s)
      rwa [squareBitGPT_states] at hc
    intro x hx
    rw [squareBitStates_def] at hx
    exact convexHull_min hsub hconv hx

/-- The six signed standard basis vectors `γ₁±, γ₂±, γ₃±` of the octahedron (Figure `fig3` and
Table `tab1`). -/
def gammaVec (p : Fin 3 × Bool) : Fin 3 → ℝ :=
  Pi.single p.1 (if p.2 then (1 : ℝ) else -1)

@[simp]
lemma gammaVec_apply (p : Fin 3 × Bool) (j : Fin 3) :
    gammaVec p j = if j = p.1 then (if p.2 then (1 : ℝ) else -1) else 0 := by
  simp [gammaVec, Pi.single_apply]

lemma gammaVec_injective : Function.Injective gammaVec := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hi : i₁ = i₂ := by
    by_contra hne
    have := congrFun h i₁
    cases b₁ <;> simp [gammaVec_apply, hne] at this
  subst hi
  have hb := congrFun h i₁
  cases b₁ <;> cases b₂ <;> simp [gammaVec_apply] at hb ⊢ <;> norm_num at hb

/-- The octahedron equals the convex hull of the six signed basis vectors `γ₁±, γ₂±, γ₃±`. -/
theorem octahedronSet_eq_convexHull : octahedronSet = convexHull ℝ (Set.range gammaVec) := by
  apply Set.Subset.antisymm
  · intro r hr
    have hl1 := mem_octahedronSet_iff_l1.mp hr
    let rem := 1 - (|r 0| + |r 1| + |r 2|)
    have hrem : 0 ≤ rem := by dsimp [rem]; linarith
    let w : Fin 3 × Bool → ℝ := fun ⟨i, b⟩ ↦
      (if b then max (r i) 0 else max (-r i) 0) + rem / 6
    have hw_nn : ∀ p, 0 ≤ w p := by
      rintro ⟨i, b⟩; dsimp [w]; cases b <;> positivity
    have habs : ∀ i : Fin 3, max (r i) 0 + max (-r i) 0 = |r i| := fun i ↦ by
      rcases le_total 0 (r i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have hsub : ∀ i : Fin 3, max (r i) 0 - max (-r i) 0 = r i := fun i ↦ by
      rcases le_total 0 (r i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hw_sum : ∑ p : Fin 3 × Bool, w p = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, w,
        ↓reduceIte, Bool.false_eq_true]
      linarith [habs 0, habs 1, habs 2]
    rw [convexHull_eq]
    refine ⟨Fin 3 × Bool, Finset.univ, w, gammaVec,
      fun p _ ↦ hw_nn p, hw_sum, fun p _ ↦ ⟨p, rfl⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    ext j
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, gammaVec_apply, w]
    fin_cases j
    · simp [Fin.sum_univ_three]; linarith [hsub 0]
    · simp [Fin.sum_univ_three]; linarith [hsub 1]
    · simp [Fin.sum_univ_three]; linarith [hsub 2]
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨⟨i, b⟩, rfl⟩
      rw [mem_octahedronSet_iff_l1]
      fin_cases i <;> cases b <;> simp
    · intro x hx y hy a b ha hb hab
      rw [mem_octahedronSet_iff_l1] at hx hy ⊢
      have h0 := abs_add_le (a * x 0) (b * y 0)
      have h1 := abs_add_le (a * x 1) (b * y 1)
      have h2 := abs_add_le (a * x 2) (b * y 2)
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1 h2
      dsimp
      nlinarith

/-- The extreme points of the octahedron are precisely the six signed basis vectors `γᵢ±`. -/
theorem octahedronSet_extremePoints :
    octahedronSet.extremePoints ℝ = Set.range gammaVec := by
  apply Set.Subset.antisymm
  · rw [octahedronSet_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    rw [mem_extremePoints_iff_left]
    have hmem : gammaVec (i, b) ∈ octahedronSet := by
      rw [octahedronSet_eq_convexHull]; exact subset_convexHull ℝ _ ⟨(i, b), rfl⟩
    refine ⟨hmem, fun u hu v hv hseg ↦ ?_⟩
    rcases hseg with ⟨c, d, hc, hd, hcd, hcomb⟩
    have hu1 := mem_octahedronSet_iff_l1.mp hu
    have hv1 := mem_octahedronSet_iff_l1.mp hv
    have hi := congrFun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gammaVec_apply, ↓reduceIte] at hi
    have hu_sum : ∑ k : Fin 3, |u k| ≤ 1 := by simpa [Fin.sum_univ_three, add_assoc] using hu1
    have hv_sum : ∑ k : Fin 3, |v k| ≤ 1 := by simpa [Fin.sum_univ_three, add_assoc] using hv1
    have hui_le : |u i| ≤ 1 := le_trans
      (Finset.single_le_sum (f := fun k : Fin 3 ↦ |u k|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_univ i)) hu_sum
    have hvi_le : |v i| ≤ 1 := le_trans
      (Finset.single_le_sum (f := fun k : Fin 3 ↦ |v k|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_univ i)) hv_sum
    have hui_eq : u i = if b then 1 else -1 := by
      cases b <;> simp at hi ⊢ <;> nlinarith [abs_le.mp hui_le, abs_le.mp hvi_le]
    have hui_abs : |u i| = 1 := by rw [hui_eq]; cases b <;> simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hui_abs] at hu_sum
    have hrem : ∑ k ∈ Finset.univ.erase i, |u k| ≤ 0 := by linarith
    ext j
    by_cases hj : j = i
    · subst hj; simp [hui_eq]
    · simp only [gammaVec_apply, hj, ↓reduceIte]
      have hj_le : |u j| ≤ ∑ k ∈ Finset.univ.erase i, |u k| :=
        Finset.single_le_sum (f := fun k : Fin 3 ↦ |u k|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact abs_nonpos_iff.mp (le_trans hj_le hrem)

/-- The `36` extreme channels `[γᵢ^{k₁}, γⱼ^{k₂}]` of the square-bit model (Table `tab1`). -/
def squareBitExtremeChannel (p : (Fin 3 × Bool) × (Fin 3 × Bool)) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  squareBitChannel (gammaVec p.1) (gammaVec p.2)

/-- Unfolding equation for `squareBitExtremeChannel`. -/
theorem squareBitExtremeChannel_def (p : (Fin 3 × Bool) × (Fin 3 × Bool)) :
    squareBitExtremeChannel p = squareBitChannel (gammaVec p.1) (gammaVec p.2) := by rfl

lemma squareBitExtremeChannel_injective : Function.Injective squareBitExtremeChannel := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  obtain ⟨h1, h2⟩ := squareBitChannel_eq_iff.mp h
  exact Prod.ext (gammaVec_injective h1) (gammaVec_injective h2)

/-- Parameter-space polytope `(octahedronSet ×ˢ octahedronSet) ⊆ ℝ³ × ℝ³ ≅ ℝ⁶` has `36` extreme
points (`Proposition 1` in parameter coordinates). -/
theorem squareBit_paramPolytope_extremePoints :
    (octahedronSet ×ˢ octahedronSet).extremePoints ℝ =
      Set.range gammaVec ×ˢ Set.range gammaVec ∧
    Set.ncard ((octahedronSet ×ˢ octahedronSet).extremePoints ℝ) = 36 := by
  have hext : (octahedronSet ×ˢ octahedronSet).extremePoints ℝ =
      Set.range gammaVec ×ˢ Set.range gammaVec := by
    rw [extremePoints_prod, octahedronSet_extremePoints]
  refine ⟨hext, ?_⟩
  rw [hext]
  have heq : Set.range gammaVec ×ˢ Set.range gammaVec =
      Set.range (fun p : (Fin 3 × Bool) × (Fin 3 × Bool) ↦ (gammaVec p.1, gammaVec p.2)) := by
    ext ⟨u, v⟩; simp [Set.mem_prod]
  rw [heq, Set.ncard_range_of_injective]
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    exact Prod.ext (gammaVec_injective (congrArg Prod.fst h))
      (gammaVec_injective (congrArg Prod.snd h))

/-- `T_□` equals the convex hull of the `36` extreme channels in Table `tab1` (`Proposition 1`
and `Remark 1`). -/
theorem squareBit_channels_eq_convexHull :
    squareBitGPT.channels = convexHull ℝ (Set.range squareBitExtremeChannel) := by
  apply Set.Subset.antisymm
  · intro T hT
    obtain ⟨r, s, rfl⟩ := exists_rows_of_mem_squareBitChannels hT
    obtain ⟨hr, hs⟩ := squareBitChannel_mem_channels_iff.mp hT
    have hprod : (r, s) ∈ convexHull ℝ (Set.range gammaVec ×ˢ Set.range gammaVec) := by
      rw [convexHull_prod, ← octahedronSet_eq_convexHull]
      exact ⟨hr, hs⟩
    rw [convexHull_eq] at hprod ⊢
    rcases hprod with ⟨ι, t, w, z, hw_nn, hw_sum, hz, hcm⟩
    refine ⟨ι, t, w, fun i ↦ squareBitChannel (z i).1 (z i).2,
      hw_nn, hw_sum, ?_, ?_⟩
    · intro i hi
      rcases hz i hi with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      refine ⟨(p, q), ?_⟩
      dsimp [squareBitExtremeChannel]
      rw [hp, hq]
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcm ⊢
      have hr_eq : ∑ i ∈ t, w i • (z i).1 = r := by
        simpa [Prod.fst_sum] using congrArg Prod.fst hcm
      have hs_eq : ∑ i ∈ t, w i • (z i).2 = s := by
        simpa [Prod.snd_sum] using congrArg Prod.snd hcm
      apply LinearMap.ext; intro ω
      ext j
      have hsum_app : (∑ i ∈ t, w i • squareBitChannel (z i).1 (z i).2) ω j =
          ∑ i ∈ t, w i * (squareBitChannel (z i).1 (z i).2 ω j) := by simp
      rw [hsum_app]
      fin_cases j
      · change ∑ i ∈ t, w i * ((z i).1 ⬝ᵥ ω) = r ⬝ᵥ ω
        rw [← hr_eq, sum_smul_dotProduct]
      · change ∑ i ∈ t, w i * ((z i).2 ⬝ᵥ ω) = s ⬝ᵥ ω
        rw [← hs_eq, sum_smul_dotProduct]
      · change ∑ i ∈ t, w i * ω 2 = ω 2
        rw [← Finset.sum_mul, hw_sum, one_mul]
  · refine convexHull_min ?_ squareBitGPT.convex_channels
    rintro _ ⟨⟨p, q⟩, rfl⟩
    rw [squareBitExtremeChannel, squareBitChannel_mem_channels_iff, octahedronSet_eq_convexHull]
    exact ⟨subset_convexHull ℝ _ ⟨p, rfl⟩, subset_convexHull ℝ _ ⟨q, rfl⟩⟩

/-- The extreme points of `T_□` are precisely the `36` extreme channels of Table `tab1`. -/
theorem squareBit_channels_extremePoints :
    squareBitGPT.channels.extremePoints ℝ = Set.range squareBitExtremeChannel := by
  apply Set.Subset.antisymm
  · rw [squareBit_channels_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨⟨p, q⟩, rfl⟩
    rw [mem_extremePoints_iff_left]
    have hmem : squareBitExtremeChannel (p, q) ∈ squareBitGPT.channels := by
      rw [squareBit_channels_eq_convexHull]; exact subset_convexHull ℝ _ ⟨(p, q), rfl⟩
    refine ⟨hmem, fun T₁ hT₁ T₂ hT₂ hseg ↦ ?_⟩
    obtain ⟨r₁, s₁, rfl⟩ := exists_rows_of_mem_squareBitChannels hT₁
    obtain ⟨r₂, s₂, rfl⟩ := exists_rows_of_mem_squareBitChannels hT₂
    obtain ⟨hr₁, hs₁⟩ := squareBitChannel_mem_channels_iff.mp hT₁
    obtain ⟨hr₂, hs₂⟩ := squareBitChannel_mem_channels_iff.mp hT₂
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    rw [squareBitChannel_combo hab] at hcomb
    obtain ⟨h1, h2⟩ := squareBitChannel_eq_iff.mp hcomb
    have hr_ext : gammaVec p ∈ octahedronSet.extremePoints ℝ := by
      rw [octahedronSet_extremePoints]; exact ⟨p, rfl⟩
    have hs_ext : gammaVec q ∈ octahedronSet.extremePoints ℝ := by
      rw [octahedronSet_extremePoints]; exact ⟨q, rfl⟩
    have hr_eq := (mem_extremePoints_iff_left.mp hr_ext).2 r₁ hr₁ r₂ hr₂ ⟨a, b, ha, hb, hab, h1⟩
    have hs_eq := (mem_extremePoints_iff_left.mp hs_ext).2 s₁ hs₁ s₂ hs₂ ⟨a, b, ha, hb, hab, h2⟩
    rw [hr_eq, hs_eq]; rfl

/-- `T_□` has `36` extreme points (`Proposition 1`). -/
theorem squareBit_ncard_extremeChannels :
    Set.ncard (squareBitGPT.channels.extremePoints ℝ) = 36 := by
  rw [squareBit_channels_extremePoints,
    Set.ncard_range_of_injective squareBitExtremeChannel_injective, Nat.card_eq_fintype_card]
  decide

/-! ### Reversible Channels, Bistochastic Channels, Remark 2, and Theorem 1 -/

/-- Index predicate for the `8` reversible dihedral extreme channels (`i, j ∈ {0, 1}`, `i ≠ j`). -/
def IsReversibleChannelIdx (p : (Fin 3 × Bool) × (Fin 3 × Bool)) : Prop :=
  p.1.1 ≠ 2 ∧ p.2.1 ≠ 2 ∧ p.1.1 ≠ p.2.1

@[simp]
lemma isReversibleChannelIdx_iff {p : (Fin 3 × Bool) × (Fin 3 × Bool)} :
    IsReversibleChannelIdx p ↔ p.1.1 ≠ 2 ∧ p.2.1 ≠ 2 ∧ p.1.1 ≠ p.2.1 := Iff.rfl

/-- Index predicate for the `16` bistochastic extreme channels (`i, j ∈ {0, 1}`). -/
def IsBiStoChannelIdx (p : (Fin 3 × Bool) × (Fin 3 × Bool)) : Prop :=
  p.1.1 ≠ 2 ∧ p.2.1 ≠ 2

@[simp]
lemma isBiStoChannelIdx_iff {p : (Fin 3 × Bool) × (Fin 3 × Bool)} :
    IsBiStoChannelIdx p ↔ p.1.1 ≠ 2 ∧ p.2.1 ≠ 2 := Iff.rfl

private lemma reversible_maps_extremePoints {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {G : GPT V} {T : V →ₗ[ℝ] V} (hT : T ∈ G.reversibleChannels)
    {x : V} (hx : x ∈ G.states.extremePoints ℝ) : T x ∈ G.states.extremePoints ℝ := by
  rw [GPT.mem_reversibleChannels_iff] at hT
  rcases hT with ⟨e, rfl, he, he_symm⟩
  obtain ⟨hx_mem, hx_ext⟩ := mem_extremePoints_iff_left.mp hx
  rw [mem_extremePoints_iff_left]
  refine ⟨he hx_mem, fun a ha b hb hseg ↦ ?_⟩
  rcases hseg with ⟨u, v, hu, hv, huv, hcomb⟩
  have hcomb' : u • e.symm a + v • e.symm b = x := by
    apply e.injective
    simp [map_add, map_smul, hcomb]
  have heq := hx_ext (e.symm a) (he_symm ha) (e.symm b) (he_symm hb) ⟨u, v, hu, hv, huv, hcomb'⟩
  simpa using congrArg e heq

private lemma mem_gammaVec_of_vertex_eval {r : Fin 3 → ℝ}
    (hr : ∀ i : Fin 4, r ⬝ᵥ squareBitVertex i ∈ ({-1, 1} : Set ℝ)) :
    r ∈ Set.range gammaVec := by
  have h0 := hr 0; rw [← dotEffect_apply, dotEffect_vertex_zero] at h0
  have h1 := hr 1; rw [← dotEffect_apply, dotEffect_vertex_one] at h1
  have h2 := hr 2; rw [← dotEffect_apply, dotEffect_vertex_two] at h2
  have h3 := hr 3; rw [← dotEffect_apply, dotEffect_vertex_three] at h3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2 h3
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> try linarith
  · refine ⟨(2, false), ?_⟩; ext j; fin_cases j <;> simp <;> linarith
  · refine ⟨(0, false), ?_⟩; ext j; fin_cases j <;> simp <;> linarith
  · refine ⟨(1, false), ?_⟩; ext j; fin_cases j <;> simp <;> linarith
  · refine ⟨(1, true), ?_⟩; ext j; fin_cases j <;> simp <;> linarith
  · refine ⟨(0, true), ?_⟩; ext j; fin_cases j <;> simp <;> linarith
  · refine ⟨(2, true), ?_⟩; ext j; fin_cases j <;> simp <;> linarith

/-- The reversible channels of the square-bit GPT are precisely the `8` dihedral symmetries
(`4` rotations and `4` reflections, `Remark 2`). -/
theorem squareBit_reversibleChannels_eq :
    squareBitGPT.reversibleChannels =
      squareBitExtremeChannel '' {p | IsReversibleChannelIdx p} := by
  apply Set.Subset.antisymm
  · intro T hT
    obtain ⟨r, s, hTrs⟩ := exists_rows_of_mem_squareBitChannels
      (squareBitGPT.reversibleChannels_subset_channels hT)
    have hveval : ∀ i : Fin 4, T (squareBitVertex i) ∈ Set.range squareBitVertex := by
      intro i
      have hsrc : squareBitVertex i ∈ squareBitGPT.states.extremePoints ℝ := by
        rw [squareBitGPT_states, squareBitStates_extremePoints]
        exact ⟨i, rfl⟩
      have hdst := reversible_maps_extremePoints hT hsrc
      rwa [squareBitGPT_states, squareBitStates_extremePoints] at hdst
    have hr_ev : ∀ i : Fin 4, r ⬝ᵥ squareBitVertex i ∈ ({-1, 1} : Set ℝ) := by
      intro i
      obtain ⟨k, hk⟩ := hveval i
      have h0 : squareBitVertex k 0 = r ⬝ᵥ squareBitVertex i := by
        simpa [hTrs] using congrFun hk 0
      fin_cases k <;> simp [← h0]
    have hs_ev : ∀ i : Fin 4, s ⬝ᵥ squareBitVertex i ∈ ({-1, 1} : Set ℝ) := by
      intro i
      obtain ⟨k, hk⟩ := hveval i
      have h1 : squareBitVertex k 1 = s ⬝ᵥ squareBitVertex i := by
        simpa [hTrs] using congrFun hk 1
      fin_cases k <;> simp [← h1]
    obtain ⟨p, rfl⟩ := mem_gammaVec_of_vertex_eval hr_ev
    obtain ⟨q, rfl⟩ := mem_gammaVec_of_vertex_eval hs_ev
    have hinj := squareBitGPT.injective_of_mem_reversibleChannels hT
    rw [hTrs] at hinj ⊢
    refine ⟨(p, q), ?_, rfl⟩
    rcases p with ⟨i, b₁⟩
    rcases q with ⟨j, b₂⟩
    have hi2 : i ≠ 2 := by
      rintro rfl
      by_cases hj0 : j = 0
      · subst hj0
        have heq : squareBitChannel (gammaVec (2, b₁)) (gammaVec (0, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (2, b₁)) (gammaVec (0, b₂)) (squareBitVertex 1) := by
          ext m; fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 1; norm_num at this
      · have heq : squareBitChannel (gammaVec (2, b₁)) (gammaVec (j, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (2, b₁)) (gammaVec (j, b₂)) (squareBitVertex 3) := by
          ext m; fin_cases j <;> dsimp at * <;> try contradiction
          all_goals fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 0; norm_num at this
    have hj2 : j ≠ 2 := by
      rintro rfl
      by_cases hi0 : i = 0
      · subst hi0
        have heq : squareBitChannel (gammaVec (0, b₁)) (gammaVec (2, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (0, b₁)) (gammaVec (2, b₂)) (squareBitVertex 1) := by
          ext m; fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 1; norm_num at this
      · have heq : squareBitChannel (gammaVec (i, b₁)) (gammaVec (2, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (i, b₁)) (gammaVec (2, b₂)) (squareBitVertex 3) := by
          ext m; fin_cases i <;> dsimp at * <;> try contradiction
          fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 0; norm_num at this
    have hij : i ≠ j := by
      rintro rfl
      fin_cases i
      · have heq : squareBitChannel (gammaVec (0, b₁)) (gammaVec (0, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (0, b₁)) (gammaVec (0, b₂)) (squareBitVertex 1) := by
          ext m; fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 1; norm_num at this
      · have heq : squareBitChannel (gammaVec (1, b₁)) (gammaVec (1, b₂)) (squareBitVertex 0) =
            squareBitChannel (gammaVec (1, b₁)) (gammaVec (1, b₂)) (squareBitVertex 3) := by
          ext m; fin_cases m <;> cases b₁ <;> cases b₂ <;>
            simp [squareBitChannel, dotProduct]
        have hv := hinj heq
        have := congrFun hv 0; norm_num at this
      · exact hi2 rfl
    exact ⟨hi2, hj2, hij⟩
  · rintro _ ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, ⟨hi2, hj2, hij⟩, rfl⟩
    let invMap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      if i = 0 then
        squareBitExtremeChannel ((0, b₁), (1, b₂))
      else
        squareBitExtremeChannel ((1, b₂), (0, b₁))
    have hmem_fwd : squareBitExtremeChannel ((i, b₁), (j, b₂)) ∈ squareBitGPT.channels := by
      rw [squareBit_channels_eq_convexHull]; exact subset_convexHull ℝ _ ⟨_, rfl⟩
    have hmem_inv : invMap ∈ squareBitGPT.channels := by
      dsimp [invMap]
      split_ifs <;>
        (rw [squareBit_channels_eq_convexHull]; exact subset_convexHull ℝ _ ⟨_, rfl⟩)
    rw [GPT.mem_channels_iff] at hmem_fwd hmem_inv
    have hleft : invMap.comp (squareBitExtremeChannel ((i, b₁), (j, b₂))) = LinearMap.id := by
      apply LinearMap.ext; intro ω; ext m
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals fin_cases m <;> cases b₁ <;> cases b₂ <;>
        simp [invMap, squareBitExtremeChannel, squareBitChannel, dotProduct]
    have hright : (squareBitExtremeChannel ((i, b₁), (j, b₂))).comp invMap = LinearMap.id := by
      apply LinearMap.ext; intro ω; ext m
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals fin_cases m <;> cases b₁ <;> cases b₂ <;>
        simp [invMap, squareBitExtremeChannel, squareBitChannel, dotProduct]
    rw [GPT.mem_reversibleChannels_iff]
    exact ⟨LinearEquiv.ofLinearMap (squareBitExtremeChannel ((i, b₁), (j, b₂))) invMap hright hleft,
      rfl, hmem_fwd, hmem_inv⟩

/-- Exactly `8` of the `36` extreme channels are reversible (`Remark 2`). -/
theorem squareBit_ncard_reversibleChannels :
    Set.ncard squareBitGPT.reversibleChannels = 8 := by
  rw [squareBit_reversibleChannels_eq,
    Set.ncard_image_of_injective _ squareBitExtremeChannel_injective]
  classical
  have heq : ({p : (Fin 3 × Bool) × (Fin 3 × Bool) | IsReversibleChannelIdx p} : Set _) =
      ↑(Finset.univ.filter (fun p : (Fin 3 × Bool) × (Fin 3 × Bool) ↦
        decide (p.1.1 ≠ 2 ∧ p.2.1 ≠ 2 ∧ p.1.1 ≠ p.2.1))) := by
    ext p; simp [IsReversibleChannelIdx]
  rw [heq, Set.ncard_coe_finset]
  decide

/-- `RaRe_□` equals the convex hull of the `8` reversible extreme channels (`Remark 2`,
equation `raext`). -/
theorem squareBit_raReChannels_eq :
    squareBitGPT.raReChannels =
      convexHull ℝ (squareBitExtremeChannel '' {p | IsReversibleChannelIdx p}) := by
  rw [GPT.raReChannels_def, squareBit_reversibleChannels_eq]

/-- Coordinate characterization of `BiSto_□`: `T ∈ BiSto_□` iff `T = squareBitChannel r s` with
`r 2 = 0`, `s 2 = 0`, `|r 0| + |r 1| ≤ 1`, and `|s 0| + |s 1| ≤ 1`. -/
theorem mem_squareBitBiSto_iff {T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} :
    T ∈ squareBitGPT.biStoChannels squareBitMixedState ↔
      ∃ r s : Fin 3 → ℝ, T = squareBitChannel r s ∧
        r 2 = 0 ∧ s 2 = 0 ∧ |r 0| + |r 1| ≤ 1 ∧ |s 0| + |s 1| ≤ 1 := by
  rw [GPT.mem_biStoChannels_iff]
  constructor
  · rintro ⟨hT, hfix⟩
    obtain ⟨r, s, rfl⟩ := exists_rows_of_mem_squareBitChannels hT
    obtain ⟨hr, hs⟩ := squareBitChannel_mem_channels_iff.mp hT
    have hr1 := mem_octahedronSet_iff_l1.mp hr
    have hs1 := mem_octahedronSet_iff_l1.mp hs
    have hr2 : r 2 = 0 := by
      have := congrFun hfix 0
      simpa [squareBitChannel, dotProduct, Fin.sum_univ_three] using this
    have hs2 : s 2 = 0 := by
      have := congrFun hfix 1
      simpa [squareBitChannel, dotProduct, Fin.sum_univ_three] using this
    refine ⟨r, s, rfl, hr2, hs2, ?_, ?_⟩
    · rw [hr2, abs_zero, add_zero] at hr1; exact hr1
    · rw [hs2, abs_zero, add_zero] at hs1; exact hs1
  · rintro ⟨r, s, rfl, hr2, hs2, hr, hs⟩
    refine ⟨squareBitChannel_mem_channels_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_octahedronSet_iff_l1, hr2, abs_zero, add_zero]; exact hr
    · rw [mem_octahedronSet_iff_l1, hs2, abs_zero, add_zero]; exact hs
    · ext j
      fin_cases j <;> simp [squareBitChannel, dotProduct, Fin.sum_univ_three, hr2, hs2]

/-- `BiSto_□` equals the convex hull of the `16` bistochastic extreme channels (`Remark 2`). -/
theorem squareBit_biStoChannels_eq :
    squareBitGPT.biStoChannels squareBitMixedState =
      convexHull ℝ (squareBitExtremeChannel '' {p | IsBiStoChannelIdx p}) := by
  let diamond2 : Set (Fin 3 → ℝ) := {r | r 2 = 0 ∧ |r 0| + |r 1| ≤ 1}
  let biVerts : Set (Fin 3 → ℝ) := gammaVec '' {q : Fin 3 × Bool | q.1 ≠ 2}
  have hdiamond : diamond2 = convexHull ℝ biVerts := by
    apply Set.Subset.antisymm
    · intro r ⟨hr2, hr⟩
      let rem := 1 - (|r 0| + |r 1|)
      have hrem : 0 ≤ rem := by dsimp [rem]; linarith
      let f : Fin 2 × Bool → Fin 3 × Bool := fun ⟨i, b⟩ ↦ (i.castSucc, b)
      let w : Fin 2 × Bool → ℝ := fun ⟨i, b⟩ ↦
        (if b then max (r i.castSucc) 0 else max (-r i.castSucc) 0) + rem / 4
      have hw_nn : ∀ p, 0 ≤ w p := by rintro ⟨i, b⟩; dsimp [w]; cases b <;> positivity
      have habs : ∀ i : Fin 2, max (r i.castSucc) 0 + max (-r i.castSucc) 0 = |r i.castSucc| :=
        fun i ↦ by
          rcases le_total 0 (r i.castSucc) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
      have hsub : ∀ i : Fin 2, max (r i.castSucc) 0 - max (-r i.castSucc) 0 = r i.castSucc :=
        fun i ↦ by
          rcases le_total 0 (r i.castSucc) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hw_sum : ∑ p : Fin 2 × Bool, w p = 1 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, w,
          ↓reduceIte, Bool.false_eq_true]
        have h0 := habs 0; have h1 := habs 1
        simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1 ⊢
        linarith
      rw [convexHull_eq]
      refine ⟨Fin 2 × Bool, Finset.univ, w, gammaVec ∘ f,
        fun p _ ↦ hw_nn p, hw_sum, fun p _ ↦ ⟨f p, ?_, rfl⟩, ?_⟩
      · rcases p with ⟨i, b⟩; fin_cases i <;> simp [f]
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
        ext j
        have hs0 : max (r 0) 0 - max (-r 0) 0 = r 0 := hsub 0
        have hs1 : max (r 1) 0 - max (-r 1) 0 = r 1 := hsub 1
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Function.comp_apply, gammaVec_apply, w, f, Fin.sum_univ_two,
          Fin.castSucc_zero, Fin.castSucc_one]
        fin_cases j
        · dsimp; linarith [hs0]
        · dsimp; linarith [hs1]
        · simp [hr2]
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨⟨i, b⟩, hi, rfl⟩
        fin_cases i <;> try contradiction
        all_goals cases b <;> simp [diamond2]
      · intro x hx y hy a b ha hb hab
        refine ⟨by dsimp; rw [hx.1, hy.1]; ring, ?_⟩
        have h0 := abs_add_le (a * x 0) (b * y 0)
        have h1 := abs_add_le (a * x 1) (b * y 1)
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
        dsimp; nlinarith [hx.2, hy.2]
  apply Set.Subset.antisymm
  · intro T hT
    obtain ⟨r, s, rfl, hr2, hs2, hr, hs⟩ := mem_squareBitBiSto_iff.mp hT
    have hprod : (r, s) ∈ convexHull ℝ (biVerts ×ˢ biVerts) := by
      rw [convexHull_prod, ← hdiamond]
      exact ⟨⟨hr2, hr⟩, ⟨hs2, hs⟩⟩
    rw [convexHull_eq] at hprod ⊢
    rcases hprod with ⟨ι, t, w, z, hw_nn, hw_sum, hz, hcm⟩
    refine ⟨ι, t, w, fun i ↦ squareBitChannel (z i).1 (z i).2,
      hw_nn, hw_sum, ?_, ?_⟩
    · intro i hi
      rcases hz i hi with ⟨⟨p, hp, hp_eq⟩, ⟨q, hq, hq_eq⟩⟩
      refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
      dsimp [squareBitExtremeChannel]
      rw [hp_eq, hq_eq]
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcm ⊢
      have hr_eq : ∑ i ∈ t, w i • (z i).1 = r := by
        simpa [Prod.fst_sum] using congrArg Prod.fst hcm
      have hs_eq : ∑ i ∈ t, w i • (z i).2 = s := by
        simpa [Prod.snd_sum] using congrArg Prod.snd hcm
      apply LinearMap.ext; intro ω
      ext j
      have hsum_app : (∑ i ∈ t, w i • squareBitChannel (z i).1 (z i).2) ω j =
          ∑ i ∈ t, w i * (squareBitChannel (z i).1 (z i).2 ω j) := by simp
      rw [hsum_app]
      fin_cases j
      · change ∑ i ∈ t, w i * ((z i).1 ⬝ᵥ ω) = r ⬝ᵥ ω
        rw [← hr_eq, sum_smul_dotProduct]
      · change ∑ i ∈ t, w i * ((z i).2 ⬝ᵥ ω) = s ⬝ᵥ ω
        rw [← hs_eq, sum_smul_dotProduct]
      · change ∑ i ∈ t, w i * ω 2 = ω 2
        rw [← Finset.sum_mul, hw_sum, one_mul]
  · refine convexHull_min ?_ (squareBitGPT.convex_biStoChannels squareBitMixedState)
    rintro _ ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, ⟨hi2, hj2⟩, rfl⟩
    rw [squareBitExtremeChannel, mem_squareBitBiSto_iff]
    refine ⟨gammaVec (i, b₁), gammaVec (j, b₂), rfl, ?_, ?_, ?_, ?_⟩
    · simp [gammaVec_apply, Ne.symm hi2]
    · simp [gammaVec_apply, Ne.symm hj2]
    · fin_cases i <;> try contradiction
      all_goals cases b₁ <;> simp
    · fin_cases j <;> try contradiction
      all_goals cases b₂ <;> simp

/-- Every channel in `RaRe_□` satisfies the trace-type `ℓ¹` bound
`|T(e₀) 0| + |T(e₀) 1| ≤ 1` (i.e., `|r 0| + |s 0| ≤ 1`). -/
lemma abs_col0_sum_le_one_of_mem_raRe {T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hT : T ∈ squareBitGPT.raReChannels) :
    |T (Pi.single 0 1) 0| + |T (Pi.single 0 1) 1| ≤ 1 := by
  let S : Set ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :=
    {L | |L (Pi.single 0 1) 0| + |L (Pi.single 0 1) 1| ≤ 1}
  have hconv : Convex ℝ S := by
    intro L₁ hL₁ L₂ hL₂ a b ha hb hab
    have hL₁' : |L₁ (Pi.single 0 1) 0| + |L₁ (Pi.single 0 1) 1| ≤ 1 := hL₁
    have hL₂' : |L₂ (Pi.single 0 1) 0| + |L₂ (Pi.single 0 1) 1| ≤ 1 := hL₂
    have h0 := abs_add_le (a * L₁ (Pi.single 0 1) 0) (b * L₂ (Pi.single 0 1) 0)
    have h1 := abs_add_le (a * L₁ (Pi.single 0 1) 1) (b * L₂ (Pi.single 0 1) 1)
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
    change |a * L₁ (Pi.single 0 1) 0 + b * L₂ (Pi.single 0 1) 0| +
      |a * L₁ (Pi.single 0 1) 1 + b * L₂ (Pi.single 0 1) 1| ≤ 1
    nlinarith
  have hsub : squareBitExtremeChannel '' {p | IsReversibleChannelIdx p} ⊆ S := by
    rintro _ ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, ⟨hi2, hj2, hij⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals cases b₁ <;> cases b₂ <;>
      simp [S, squareBitExtremeChannel, squareBitChannel, dotProduct]
  rw [squareBit_raReChannels_eq] at hT
  exact convexHull_min hsub hconv hT

/-- The bistochastic channel `[γ₁⁺, γ₁⁺]` (first entry `_{34}□^{12}` in Table `tab1`), mapping
`(x, y, z) ↦ (x, x, z)`. -/
def squareBitBirkhoffWitness : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  squareBitExtremeChannel ((0, true), (0, true))

/-- Unfolding equation for `squareBitBirkhoffWitness`. -/
theorem squareBitBirkhoffWitness_def :
    squareBitBirkhoffWitness = squareBitExtremeChannel ((0, true), (0, true)) := by rfl

@[simp]
lemma squareBitBirkhoffWitness_apply (ω : Fin 3 → ℝ) :
    squareBitBirkhoffWitness ω = ![ω 0, ω 0, ω 2] := by
  ext j; fin_cases j <;>
    simp [squareBitBirkhoffWitness, squareBitExtremeChannel, dotProduct]

lemma squareBitBirkhoffWitness_mem_biSto :
    squareBitBirkhoffWitness ∈ squareBitGPT.biStoChannels squareBitMixedState := by
  rw [squareBit_biStoChannels_eq]
  exact subset_convexHull ℝ _ ⟨((0, true), (0, true)), ⟨by decide, by decide⟩, rfl⟩

lemma squareBitBirkhoffWitness_not_mem_raRe :
    squareBitBirkhoffWitness ∉ squareBitGPT.raReChannels := by
  intro hmem
  have hle := abs_col0_sum_le_one_of_mem_raRe hmem
  have hval : |squareBitBirkhoffWitness (Pi.single 0 1) 0| +
      |squareBitBirkhoffWitness (Pi.single 0 1) 1| = 2 := by
    simp [squareBitBirkhoffWitness, squareBitExtremeChannel, squareBitChannel, dotProduct]
    norm_num
  linarith

/-- Single-copy Birkhoff violation in the square-bit model (`Theorem 1`):
`RaRe_□ ⊂ BiSto_□`, and `BiSto_□ ⊂ T_□` (`Remark 2`). -/
theorem squareBit_raRe_ssubset_biSto :
    squareBitGPT.raReChannels ⊂ squareBitGPT.biStoChannels squareBitMixedState ∧
    squareBitGPT.biStoChannels squareBitMixedState ⊂ squareBitGPT.channels := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [squareBit_raReChannels_eq, squareBit_biStoChannels_eq]
    exact convexHull_mono (Set.image_mono fun p hp ↦ ⟨hp.1, hp.2.1⟩)
  · intro hsub
    exact squareBitBirkhoffWitness_not_mem_raRe (hsub squareBitBirkhoffWitness_mem_biSto)
  · intro T hT
    rw [GPT.mem_biStoChannels_iff] at hT
    exact hT.1
  · intro hsub
    let Tconst := squareBitExtremeChannel ((2, true), (2, true))
    have hmem : Tconst ∈ squareBitGPT.channels := by
      rw [squareBit_channels_eq_convexHull]; exact subset_convexHull ℝ _ ⟨_, rfl⟩
    have hbi := hsub hmem
    rw [GPT.mem_biStoChannels_iff] at hbi
    have h0 := congrFun hbi.2 0
    simp [Tconst, squareBitExtremeChannel, squareBitChannel, dotProduct] at h0

end Papers.arxiv_2406_08803
