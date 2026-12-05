module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina Kamber Hamzić, László Németh, Zenan Å
   abanac, "Generalisation of an IMO Geometry Problem", arXiv:2408.01071,
   https://arxiv.org/abs/2408.01071, DOI: https://doi.org/10.1017/mag.2025.10076. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Papers.arxiv_2408_01071.CoordinateTheorem
public import Papers.arxiv_2408_01071.Generalisation
public import Papers.arxiv_2408_01071.Parametrization

/-!
# Original 36th IMO Geometry Problem (1995) and Non-Vacuity Witnesses

Derivation of the original 1995 International Mathematical Olympiad geometry problem from
`Imo1995Generalisation.imo1995_generalisation` (Section 1 and the Section 2 *Remark* of Dina
Kamber Hamzić, László Németh, and Zenan Šabanac, *Generalisation of an IMO Geometry Problem*,
*Math. Gaz.* **109** (2025), 273–280; `arXiv:2408.01071`), together with concrete
intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`:

* **Section 1 — Original 36th IMO Geometry Problem (1995)**:
  - `imo1995_exists_intersections`: given four points `A, B, C, D` in strict linear order, the
    circles on diameters `AC` and `BD` intersect in two distinct points `X ≠ Y`, the line `XY`
    coincides with their radical axis, and `XY` meets `BC` at a unique point `Z` with
    `Sbtw ℝ B Z C`.
  - `imo1995_concurrence`: for any `P ∈ XY \ {Z}`, lines `CP` and `(AC)` meet again at a unique
    `M ≠ C`, lines `BP` and `(BD)` meet again at a unique `N ≠ B`, lines `AM` and `DN` are
    non-parallel, and `AM`, `DN`, and `XY` concur at a unique point.
* **Section 2 — Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  - `witness_generalisation_intersecting`: intersecting-circles branch (`A < B < C < D`) with
    distinct target line `x = 3 / 2` and intersection `(3 / 2, 9 / 4)`.
  - `witness_generalisation_disjoint`: disjoint-circles branch (`A < C < B < D`) fixed on the
    radical axis `x = 0` with intersection `(0, -3)`.
  - `witness_external_tangency`: external tangency (`B = C`, `r₁ + r₂ = 2a`) yielding parallel
    lines `AM ∥ DN` and Thales right angles.
  - `witness_imo1995_original`: explicit joint witness for `imo1995_concurrence`.

## Main declarations

* `Imo1995Generalisation.imo1995_exists_intersections`,
  `Imo1995Generalisation.imo1995_concurrence`.
* `Imo1995Generalisation.witness_generalisation_intersecting`,
  `Imo1995Generalisation.witness_generalisation_disjoint`,
  `Imo1995Generalisation.witness_external_tangency`,
  `Imo1995Generalisation.witness_imo1995_original`.

## Source correspondence

* `IMO_geometry_problem_generalization.tex`:
  - Section 1, *Original 36th IMO Geometry Problem*, and Section 2, *Remark*:
    `imo1995_exists_intersections`, `imo1995_concurrence`.

## Formalization Notes

None.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace Imo1995Generalisation

open EuclideanGeometry

/-! ### Section 1: Original 36th IMO Geometry Problem (1995) -/

section OriginalProblem

private theorem finrank_span_pair_one {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {x y : P} (hxy : x ≠ y) :
    Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, finrank_span_singleton (vsub_ne_zero.mpr hxy.symm)]

private theorem span_pair_eq_line {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {L : AffineSubspace ℝ P} (hL : Module.finrank ℝ L.direction = 1) {x y : P} (hx : x ∈ L)
    (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  have : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_eq_succ hL
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.2 (Set.pair_subset hx hy)
  have hdir : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      ((finrank_span_pair_one hxy).trans hL.symm)
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle

private theorem coord0_lt_right_of_sbtw {x y z : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ x y z)
    (hxy : x 0 < y 0) :
    y 0 < z 0 := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxy ⊢
  nlinarith

private theorem coord0_lt_of_sbtw {x y z : EuclideanSpace ℝ (Fin 2)} (h : Sbtw ℝ x y z)
    (hxz : x 0 < z 0) :
    x 0 < y 0 ∧ y 0 < z 0 := by
  rcases h.mem_image_Ioo with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem order_ABCD_line_memberships {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C D : P}
    (hABC : Sbtw ℝ A B C) (hBCD : Sbtw ℝ B C D) :
    let ℓ := line[ℝ, B, C]
    Module.finrank ℝ ℓ.direction = 1 ∧
      A ∈ ℓ ∧ B ∈ ℓ ∧ C ∈ ℓ ∧ D ∈ ℓ ∧
      (Sphere.ofDiameter A C).center ∈ ℓ ∧ (Sphere.ofDiameter B D).center ∈ ℓ := by
  have hBC : B ≠ C := hBCD.left_ne
  have hAC : A ≠ C := hABC.left_ne_right
  have hBD : B ≠ D := hBCD.left_ne_right
  have hℓ_dim : Module.finrank ℝ (line[ℝ, B, C]).direction = 1 := finrank_span_pair_one hBC
  have hBC_le_AC : line[ℝ, B, C] ≤ line[ℝ, A, C] :=
    affineSpan_le.2 (Set.pair_subset hABC.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ A C))
  have hBC_eq_AC : line[ℝ, B, C] = line[ℝ, A, C] :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by
        have : FiniteDimensional ℝ (line[ℝ, A, C]).direction :=
          Module.finite_of_finrank_eq_succ (finrank_span_pair_one hAC)
        exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hBC_le_AC)
          (hℓ_dim.trans (finrank_span_pair_one hAC).symm))
      ⟨B, left_mem_affineSpan_pair ℝ B C⟩ hBC_le_AC
  have hBC_le_BD : line[ℝ, B, C] ≤ line[ℝ, B, D] :=
    affineSpan_le.2 (Set.pair_subset (left_mem_affineSpan_pair ℝ B D) hBCD.wbtw.mem_affineSpan)
  have hBC_eq_BD : line[ℝ, B, C] = line[ℝ, B, D] :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by
        have : FiniteDimensional ℝ (line[ℝ, B, D]).direction :=
          Module.finite_of_finrank_eq_succ (finrank_span_pair_one hBD)
        exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hBC_le_BD)
          (hℓ_dim.trans (finrank_span_pair_one hBD).symm))
      ⟨B, left_mem_affineSpan_pair ℝ B C⟩ hBC_le_BD
  have hAℓ : A ∈ line[ℝ, B, C] := hBC_eq_AC ▸ left_mem_affineSpan_pair ℝ A C
  have hDℓ : D ∈ line[ℝ, B, C] := hBC_eq_BD ▸ right_mem_affineSpan_pair ℝ B D
  have hc₁ : (Sphere.ofDiameter A C).center ∈ line[ℝ, B, C] :=
    hBC_eq_AC ▸ AffineMap.lineMap_mem_affineSpan_pair (⅟(2 : ℝ)) A C
  have hc₂ : (Sphere.ofDiameter B D).center ∈ line[ℝ, B, C] :=
    hBC_eq_BD ▸ AffineMap.lineMap_mem_affineSpan_pair (⅟(2 : ℝ)) B D
  exact ⟨hℓ_dim, hAℓ, left_mem_affineSpan_pair ℝ B C, right_mem_affineSpan_pair ℝ B C, hDℓ,
    hc₁, hc₂⟩

/-- For four collinear points `A, B, C, D` in that strict order, the circles on diameters `AC` and
`BD` intersect in two distinct points `X ≠ Y`, their line `XY` equals the radical axis, and `XY`
meets `BC` at a unique point `Z`, which satisfies `Sbtw ℝ B Z C`. -/
theorem imo1995_exists_intersections (V : Type*) {P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {A B C D : P} (hABC : Sbtw ℝ A B C) (hBCD : Sbtw ℝ B C D) :
    let k₁ := Sphere.ofDiameter A C
    let k₂ := Sphere.ofDiameter B D
    (∃ X Y, X ≠ Y ∧ X ∈ k₁ ∧ X ∈ k₂ ∧ Y ∈ k₁ ∧ Y ∈ k₂) ∧
      (∀ X Y, X ≠ Y → X ∈ k₁ → X ∈ k₂ → Y ∈ k₁ → Y ∈ k₂ →
        line[ℝ, X, Y] = k₁.radicalAxis k₂ ∧
        (∃! Z, Z ∈ line[ℝ, X, Y] ∧ Z ∈ line[ℝ, B, C]) ∧
        (∀ Z, Z ∈ line[ℝ, X, Y] → Z ∈ line[ℝ, B, C] → Sbtw ℝ B Z C)) := by
  let k₁ := Sphere.ofDiameter A C
  let k₂ := Sphere.ofDiameter B D
  obtain ⟨hℓ_dim, hAℓ, hBℓ, hCℓ, hDℓ, hc₁, hc₂⟩ := order_ABCD_line_memberships hABC hBCD
  have hd₁ := Sphere.isDiameter_ofDiameter A C
  have hd₂ := Sphere.isDiameter_ofDiameter B D
  obtain ⟨ha_pos, hr₁_pos, hr₂_pos, _, _, e, hk₁, hk₂, heA, heC, heB, heD, hℓ_iff, _⟩ :=
    symmetric_frame_reduction hℓ_dim hc₁ hc₂ hd₁.left_mem hd₁.right_mem hd₂.left_mem
      hd₂.right_mem hAℓ hCℓ hBℓ hDℓ (Or.inl ⟨hABC, hBCD⟩)
  set a : ℝ := dist k₁.center k₂.center / 2
  set r₁ : ℝ := k₁.radius
  set r₂ : ℝ := k₂.radius
  have hinj : Function.Injective e.toAffineMap := e.injective
  have he_ord : Sbtw ℝ (e A) (e B) (e C) ∧ Sbtw ℝ (e B) (e C) (e D) := by
    change Sbtw ℝ (e.toAffineMap A) (e.toAffineMap B) (e.toAffineMap C) ∧
      Sbtw ℝ (e.toAffineMap B) (e.toAffineMap C) (e.toAffineMap D)
    simpa only [hinj.sbtw_map_iff] using And.intro hABC hBCD
  have hAC_lt : (e A) 0 < (e C) 0 := by
    rw [heA, heC, ptA_def, ptC_def]
    simp only [Matrix.cons_val_zero]
    linarith
  have hAB_lt := coord0_lt_of_sbtw he_ord.1 hAC_lt
  have hCD_lt := coord0_lt_right_of_sbtw he_ord.2 hAB_lt.2
  have hAB_x : (e A) 0 < (e B) 0 := hAB_lt.1
  have hBC_x : (e B) 0 < (e C) 0 := hAB_lt.2
  rw [heA, ptA_def] at hAB_x
  rw [heB, ptB_def] at hAB_x hBC_x
  rw [heC, ptC_def] at hBC_x hCD_lt
  rw [heD, ptD_def] at hCD_lt
  simp only [Matrix.cons_val_zero] at hAB_x hBC_x hCD_lt
  have h_bounds := order_ABCD_iff.mp ⟨hAB_x, hBC_x, hCD_lt⟩
  have hdist_c : dist k₁.center k₂.center = 2 * a := by
    change dist k₁.center k₂.center = 2 * (dist k₁.center k₂.center / 2)
    ring
  have hex : ∃ X Y, X ≠ Y ∧ X ∈ k₁ ∧ X ∈ k₂ ∧ Y ∈ k₁ ∧ Y ∈ k₂ :=
    Sphere.exists_ne_mem_of_dist_center_lt V hr₁_pos.le hr₂_pos.le (hdist_c ▸ h_bounds.1)
      (hdist_c ▸ h_bounds.2)
  refine ⟨hex, fun X Y hXY hX₁ hX₂ hY₁ hY₂ ↦ ?_⟩
  have hcc : k₁.center ≠ k₂.center := dist_pos.mp (by linarith)
  have hline_rad : line[ℝ, X, Y] = k₁.radicalAxis k₂ :=
    (Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hcc hX₁ hX₂ hY₁ hY₂ hXY).symm
  have hrad_e :
      (k₁.radicalAxis k₂).map e.toAffineMap = verticalLine ((r₁ ^ 2 - r₂ ^ 2) / (4 * a)) := by
    have hmap : (k₁.radicalAxis k₂).map e.toAffineMap =
        (leftCircle a r₁).radicalAxis (rightCircle a r₂) := by
      simpa only [← hk₁, ← hk₂] using Sphere.radicalAxis_map_sphere e k₁ k₂
    exact hmap.trans (radicalAxis_symm_eq_verticalLine ha_pos.ne')
  let xZ : ℝ := (r₁ ^ 2 - r₂ ^ 2) / (4 * a)
  let Z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xZ, 0]
  have hxZ_lo : a - r₂ < xZ := by
    dsimp only [xZ]
    have h4a : 0 < 4 * a := by positivity
    have hnum : 0 < (r₁ + r₂ - 2 * a) * (r₁ - r₂ + 2 * a) := by
      have h1 : 0 < r₁ + r₂ - 2 * a := by linarith [h_bounds.2]
      have h2 : 0 < r₁ - r₂ + 2 * a := by linarith [(abs_lt.mp h_bounds.1).2]
      exact mul_pos h1 h2
    rw [lt_div_iff₀ h4a]
    nlinarith
  have hxZ_hi : xZ < -a + r₁ := by
    dsimp only [xZ]
    have h4a : 0 < 4 * a := by positivity
    have hnum : 0 < (r₁ + r₂ - 2 * a) * (r₂ - r₁ + 2 * a) := by
      have h1 : 0 < r₁ + r₂ - 2 * a := by linarith [h_bounds.2]
      have h2 : 0 < r₂ - r₁ + 2 * a := by linarith [(abs_lt.mp h_bounds.1).1]
      exact mul_pos h1 h2
    rw [div_lt_iff₀ h4a]
    nlinarith
  have hZ_sbtw_e : Sbtw ℝ (ptB a r₂) Z₀ (ptC a r₁) := by
    let t : ℝ := (xZ - (a - r₂)) / ((-a + r₁) - (a - r₂))
    have hden : (-a + r₁) - (a - r₂) ≠ 0 := by linarith
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by linarith) (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith
    have hline : AffineMap.lineMap (ptB a r₂) (ptC a r₁) t = Z₀ := by
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ptB_def, ptC_def, Z₀, Matrix.cons_val_zero, t]
        field_simp [hden]
        ring
      · simp [AffineMap.lineMap_apply_module, ptB_def, ptC_def, Z₀]
    rw [← hline, sbtw_lineMap_iff]
    refine ⟨?_, ht_Ioo⟩
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [ptB_def, ptC_def, Matrix.cons_val_zero] at h0
    linarith
  have hZ_mem_rad : e.symm Z₀ ∈ k₁.radicalAxis k₂ := by
    rw [← AffineSubspace.mem_map_iff_mem_of_injective (f := e.toAffineMap) e.injective]
    change e (e.symm Z₀) ∈ (k₁.radicalAxis k₂).map e.toAffineMap
    rw [e.apply_symm_apply, hrad_e, mem_verticalLine_iff]
    simp [Z₀, xZ]
  have hZ_sbtw : Sbtw ℝ B (e.symm Z₀) C := by
    rw [← hinj.sbtw_map_iff]
    change Sbtw ℝ (e B) (e (e.symm Z₀)) (e C)
    rw [heB, heC, e.apply_symm_apply]
    exact hZ_sbtw_e
  have hZ_mem_BC : e.symm Z₀ ∈ line[ℝ, B, C] := hZ_sbtw.wbtw.mem_affineSpan
  have huniq : ∃! Z, Z ∈ line[ℝ, X, Y] ∧ Z ∈ line[ℝ, B, C] := by
    rw [hline_rad]
    refine ⟨e.symm Z₀, ⟨hZ_mem_rad, hZ_mem_BC⟩, ?_⟩
    rintro Z ⟨hZ₁, hZ₂⟩
    have heZ₁ : (e Z) 0 = xZ := by
      have hm : e Z ∈ (k₁.radicalAxis k₂).map e.toAffineMap :=
        AffineSubspace.mem_map.mpr ⟨Z, hZ₁, rfl⟩
      rw [hrad_e, mem_verticalLine_iff] at hm
      exact hm
    have heZ₂ : (e Z) 1 = 0 := (hℓ_iff Z).mp hZ₂
    apply e.injective
    rw [e.apply_symm_apply]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [Z₀, heZ₁], by simp [Z₀, heZ₂]⟩)
  refine ⟨hline_rad, huniq, fun Z hZ₁ hZ₂ ↦ ?_⟩
  have hZ_eq : Z = e.symm Z₀ := huniq.unique ⟨hZ₁, hZ₂⟩ ⟨hline_rad ▸ hZ_mem_rad, hZ_mem_BC⟩
  exact hZ_eq ▸ hZ_sbtw

/-- **Original 36th IMO Geometry Problem (1995)**:
for four distinct points `A, B, C, D` in that order on a line, intersecting circles `(AC)` and
`(BD)` at `X ≠ Y`, `Z ∈ XY ∩ BC`, and any `P ∈ XY` with `P ≠ Z`, lines `CP` and `(AC)` meet again at
`M ≠ C`, lines `BP` and `(BD)` meet again at `N ≠ B`, and the lines `AM`, `DN`, and `XY` are
concurrent. -/
theorem imo1995_concurrence {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {A B C D X Y Z Ppt : P} (hABC : Sbtw ℝ A B C) (hBCD : Sbtw ℝ B C D)
    (hXY : X ≠ Y) (hX₁ : X ∈ Sphere.ofDiameter A C) (hX₂ : X ∈ Sphere.ofDiameter B D)
    (hY₁ : Y ∈ Sphere.ofDiameter A C) (hY₂ : Y ∈ Sphere.ofDiameter B D)
    (hZ_XY : Z ∈ line[ℝ, X, Y]) (hZ_BC : Z ∈ line[ℝ, B, C])
    (hP_XY : Ppt ∈ line[ℝ, X, Y]) (hP_ne_Z : Ppt ≠ Z) :
    let k₁ := Sphere.ofDiameter A C
    let k₂ := Sphere.ofDiameter B D
    let M := k₁.secondInter C (Ppt -ᵥ C)
    let N := k₂.secondInter B (Ppt -ᵥ B)
    M ∈ k₁ ∧ M ∈ line[ℝ, C, Ppt] ∧ M ≠ A ∧ M ≠ C ∧
      (∀ M', M' ∈ k₁ → M' ∈ line[ℝ, C, Ppt] → M' ≠ C → M' = M) ∧
    N ∈ k₂ ∧ N ∈ line[ℝ, B, Ppt] ∧ N ≠ D ∧ N ≠ B ∧
      (∀ N', N' ∈ k₂ → N' ∈ line[ℝ, B, Ppt] → N' ≠ B → N' = N) ∧
    ¬ line[ℝ, A, M] ∥ line[ℝ, D, N] ∧
      ∃! Q, Q ∈ line[ℝ, A, M] ∧ Q ∈ line[ℝ, D, N] ∧ Q ∈ line[ℝ, X, Y] := by
  let k₁ := Sphere.ofDiameter A C
  let k₂ := Sphere.ofDiameter B D
  obtain ⟨hℓ_dim, hAℓ, hBℓ, hCℓ, hDℓ, hc₁, hc₂⟩ := order_ABCD_line_memberships hABC hBCD
  have hd₁ := Sphere.isDiameter_ofDiameter A C
  have hd₂ := Sphere.isDiameter_ofDiameter B D
  obtain ⟨_, hex_u⟩ := imo1995_exists_intersections V hABC hBCD
  obtain ⟨hXY_rad, hZu, hZ_sbtw_all⟩ := hex_u X Y hXY hX₁ hX₂ hY₁ hY₂
  have hZ_sbtw : Sbtw ℝ B Z C := hZ_sbtw_all Z hZ_XY hZ_BC
  have hP_notMem : Ppt ∉ line[ℝ, B, C] := by
    intro hP_BC
    have hPZ : Ppt = Z := by
      rcases hZu with ⟨Z₀, _, hZ₀u⟩
      exact (hZ₀u Ppt ⟨hP_XY, hP_BC⟩).trans (hZ₀u Z ⟨hZ_XY, hZ_BC⟩).symm
    exact hP_ne_Z hPZ
  have hXY_dim : Module.finrank ℝ (line[ℝ, X, Y]).direction = 1 := finrank_span_pair_one hXY
  have hcc : k₁.center ≠ k₂.center := by
    obtain ⟨ha_pos, -⟩ := symmetric_frame_reduction hℓ_dim hc₁ hc₂ hd₁.left_mem hd₁.right_mem
      hd₂.left_mem hd₂.right_mem hAℓ hCℓ hBℓ hDℓ (Or.inl ⟨hABC, hBCD⟩)
    exact dist_pos.mp (by linarith)
  have hXY_perp : (line[ℝ, X, Y]).direction ⟂ (line[ℝ, B, C]).direction := by
    rw [hXY_rad, Sphere.direction_radicalAxis_of_center_ne hcc]
    have hℓ_eq : line[ℝ, B, C] = line[ℝ, k₁.center, k₂.center] :=
      (span_pair_eq_line hℓ_dim hc₁ hc₂ hcc).symm
    rw [hℓ_eq, direction_affineSpan, vectorSpan_pair_rev]
    intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu, mul_zero]
  obtain ⟨p', -, -, hmain, -, hrad⟩ := imo1995_generalisation hℓ_dim hc₁ hc₂ hd₁.left_mem
    hd₁.right_mem hd₂.left_mem hd₂.right_mem hAℓ hCℓ hBℓ hDℓ (Or.inl ⟨hABC, hBCD⟩) hXY_dim
    hXY_perp
  have hp'_eq : p' = line[ℝ, X, Y] := hrad.mp hXY_rad
  obtain ⟨hM₁, hM₂, hMA, hMC, hN₁, hN₂, hND, hNB, hnotpar, ⟨Q₀, ⟨hQ₀₁, hQ₀₂⟩, hQ₀u⟩, hmem_p'⟩ :=
    hmain Ppt hP_XY hP_notMem
  have hC_not_XY : C ∉ line[ℝ, X, Y] := fun hC_XY ↦
    hZ_sbtw.ne_right (hZu.unique ⟨hZ_XY, hZ_BC⟩ ⟨hC_XY, right_mem_affineSpan_pair ℝ B C⟩)
  have hB_not_XY : B ∉ line[ℝ, X, Y] := fun hB_XY ↦
    hZ_sbtw.left_ne (hZu.unique ⟨hB_XY, left_mem_affineSpan_pair ℝ B C⟩ ⟨hZ_XY, hZ_BC⟩)
  have hM_ne_C : k₁.secondInter C (Ppt -ᵥ C) ≠ C := by rwa [ne_eq, hMC]
  have hN_ne_B : k₂.secondInter B (Ppt -ᵥ B) ≠ B := by rwa [ne_eq, hNB]
  have hM_uniq : ∀ M', M' ∈ k₁ → M' ∈ line[ℝ, C, Ppt] → M' ≠ C →
      M' = k₁.secondInter C (Ppt -ᵥ C) := by
    intro M' hM'₁ hM'₂ hM'ne
    rcases (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hd₁.right_mem hM'₂).mpr
        hM'₁ with h | h
    · exact False.elim (hM'ne h)
    · exact h
  have hN_uniq : ∀ N', N' ∈ k₂ → N' ∈ line[ℝ, B, Ppt] → N' ≠ B →
      N' = k₂.secondInter B (Ppt -ᵥ B) := by
    intro N' hN'₁ hN'₂ hN'ne
    rcases (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hd₂.left_mem hN'₂).mpr
        hN'₁ with h | h
    · exact False.elim (hN'ne h)
    · exact h
  refine ⟨hM₁, hM₂, hMA, hM_ne_C, hM_uniq, hN₁, hN₂, hND, hN_ne_B, hN_uniq, hnotpar, ?_⟩
  refine ⟨Q₀, ⟨hQ₀₁, hQ₀₂, hp'_eq ▸ hmem_p' Q₀ hQ₀₁ hQ₀₂⟩, ?_⟩
  rintro Q ⟨hQ₁, hQ₂, -⟩
  exact hQ₀u Q ⟨hQ₁, hQ₂⟩

end OriginalProblem

/-! ### Section 2: Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitnesses

private theorem sbtw_horizontal_fin2 {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    Sbtw ℝ (WithLp.toLp 2 ![x₁, 0]) (WithLp.toLp 2 ![x₂, 0]) (WithLp.toLp 2 ![x₃, 0]) := by
  let t : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have hden : x₃ - x₁ ≠ 0 := by linarith
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  have hline :
      AffineMap.lineMap (WithLp.toLp 2 ![x₁, (0 : ℝ)]) (WithLp.toLp 2 ![x₃, 0]) t =
        WithLp.toLp 2 ![x₂, 0] := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, t]
      field_simp [hden]
      ring
    · simp [AffineMap.lineMap_apply_module]
  rw [← hline, sbtw_lineMap_iff]
  refine ⟨?_, ht⟩
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [Matrix.cons_val_zero] at h0
  linarith

private theorem xAxis_mem_and_dim :
    let ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      line[ℝ, WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    Module.finrank ℝ ℓ.direction = 1 ∧
      ∀ x : ℝ, WithLp.toLp 2 ![x, 0] ∈ ℓ := by
  have hne : (WithLp.toLp 2 ![0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![1, 0] := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num at h0
  refine ⟨finrank_span_pair_one hne, fun x ↦ ?_⟩
  have hline : AffineMap.lineMap (WithLp.toLp 2 ![0, (0 : ℝ)]) (WithLp.toLp 2 ![1, 0]) x =
      WithLp.toLp 2 ![x, 0] := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [AffineMap.lineMap_apply_module],
      by simp [AffineMap.lineMap_apply_module]⟩)
  rw [← hline]
  exact AffineMap.lineMap_mem_affineSpan_pair x _ _

private theorem verticalLine_ortho_xAxis (p : ℝ) :
    (verticalLine p).direction ⟂
      (line[ℝ, WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]] :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction := by
  have hv : (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) -ᵥ
      WithLp.toLp 2 ![0, 0] = WithLp.toLp 2 ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [direction_affineSpan, vectorSpan_pair_rev, hv]
  exact verticalLine_direction_isOrtho_xAxis p

private theorem mem_symm_circle_of_sq {c r x y : ℝ} (hr : 0 ≤ r)
    (hs : (x - c) ^ 2 + y ^ 2 = r ^ 2) :
    WithLp.toLp 2 ![x, y] ∈
      (⟨WithLp.toLp 2 ![c, 0], r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hs

/-- Joint intended-domain non-vacuity witness for the intersecting-circles branch (`A < B < C < D`)
of `imo1995_generalisation`: circles centered at `(-1, 0)` and `(1, 0)` of radius `2`, with
non-radical vertical line `x = 1 / 2` avoiding `B = (-1, 0)` and `C = (1, 0)`, yielding the
distinct parallel target line `p' = x = 3 / 2` and intersection `(3 / 2, 9 / 4)`. -/
theorem witness_generalisation_intersecting :
    let k₁ := leftCircle 1 2
    let k₂ := rightCircle 1 2
    let A := ptA 1 2
    let B := ptB 1 2
    let C := ptC 1 2
    let D := ptD 1 2
    let p := verticalLine (1 / 2)
    let ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      line[ℝ, WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    Module.finrank ℝ ℓ.direction = 1 ∧ k₁.center ∈ ℓ ∧ k₂.center ∈ ℓ ∧
      A ∈ k₁ ∧ C ∈ k₁ ∧ B ∈ k₂ ∧ D ∈ k₂ ∧ A ∈ ℓ ∧ C ∈ ℓ ∧ B ∈ ℓ ∧ D ∈ ℓ ∧
      ((Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D)) ∧
      Module.finrank ℝ p.direction = 1 ∧ p.direction ⟂ ℓ.direction ∧ B ∉ p ∧ C ∉ p ∧
      ∃ Q, Q ∈ line[ℝ, A, k₁.secondInter C (WithLp.toLp 2 ![1 / 2, 1] -ᵥ C)] ∧
        Q ∈ line[ℝ, D, k₂.secondInter B (WithLp.toLp 2 ![1 / 2, 1] -ᵥ B)] ∧
        Q = WithLp.toLp 2 ![3 / 2, 9 / 4] := by
  dsimp only
  obtain ⟨hℓ_dim, hx_mem⟩ := xAxis_mem_and_dim
  have hABCD : Sbtw ℝ (ptA 1 2) (ptB 1 2) (ptC 1 2) ∧
      Sbtw ℝ (ptB 1 2) (ptC 1 2) (ptD 1 2) := by
    refine ⟨?_, ?_⟩
    · simpa only [ptA_def, ptB_def, ptC_def, show (-1 - 2 : ℝ) = -3 by norm_num,
        show (1 - 2 : ℝ) = -1 by norm_num, show (-1 + 2 : ℝ) = 1 by norm_num]
        using sbtw_horizontal_fin2 (by norm_num : (-3 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1)
    · simpa only [ptB_def, ptC_def, ptD_def, show (1 - 2 : ℝ) = -1 by norm_num,
        show (-1 + 2 : ℝ) = 1 by norm_num, show (1 + 2 : ℝ) = 3 by norm_num]
        using sbtw_horizontal_fin2 (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hc_int := coord_generalisation_unique_inter (a := 1) (r₁ := 2) (r₂ := 2) (p := 1 / 2)
    (q := 1) (by norm_num) (by norm_num) one_ne_zero (by norm_num)
  have htx : targetX (1 / 2) 1 2 2 = 3 / 2 := by
    rw [targetX_def]
    norm_num
  have hty : targetY (1 / 2) 1 1 2 2 = 9 / 4 := by
    rw [targetY_def]
    norm_num
  refine ⟨hℓ_dim, ?_, ?_, ptA_mem_leftCircle (by norm_num), ptC_mem_leftCircle (by norm_num),
    ptB_mem_rightCircle (by norm_num), ptD_mem_rightCircle (by norm_num), ?_, ?_, ?_, ?_,
    Or.inl hABCD, finrank_direction_verticalLine _, verticalLine_ortho_xAxis _, ?_, ?_, ?_⟩
  · simpa only [leftCircle_center] using hx_mem (-1)
  · simpa only [rightCircle_center] using hx_mem 1
  · simpa only [ptA_def] using hx_mem (-1 - 2)
  · simpa only [ptC_def] using hx_mem (-1 + 2)
  · simpa only [ptB_def] using hx_mem (1 - 2)
  · simpa only [ptD_def] using hx_mem (1 + 2)
  · rw [mem_verticalLine_iff, ptB_def]
    norm_num
  · rw [mem_verticalLine_iff, ptC_def]
    norm_num
  · refine ⟨WithLp.toLp 2 ![targetX (1 / 2) 1 2 2, targetY (1 / 2) 1 1 2 2],
      hc_int.2.2.1, hc_int.2.2.2.1, ?_⟩
    rw [htx, hty]

/-- Joint intended-domain non-vacuity witness for the disjoint-circles branch (`A < C < B < D`) of
`imo1995_generalisation`: circles centered at `(-2, 0)` and `(2, 0)` of radius `1`, with vertical
line `x = 0` giving `P' = (0, -3)` on the radical axis `x = 0`. -/
theorem witness_generalisation_disjoint :
    let k₁ := leftCircle 2 1
    let k₂ := rightCircle 2 1
    let A := ptA 2 1
    let C := ptC 2 1
    let B := ptB 2 1
    let D := ptD 2 1
    let p := verticalLine 0
    let ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      line[ℝ, WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    Module.finrank ℝ ℓ.direction = 1 ∧ k₁.center ∈ ℓ ∧ k₂.center ∈ ℓ ∧
      A ∈ k₁ ∧ C ∈ k₁ ∧ B ∈ k₂ ∧ D ∈ k₂ ∧ A ∈ ℓ ∧ C ∈ ℓ ∧ B ∈ ℓ ∧ D ∈ ℓ ∧
      ((Sbtw ℝ A B C ∧ Sbtw ℝ B C D) ∨ (Sbtw ℝ A C B ∧ Sbtw ℝ C B D)) ∧
      Module.finrank ℝ p.direction = 1 ∧ p.direction ⟂ ℓ.direction ∧
      p = k₁.radicalAxis k₂ ∧
      ∃ Q, Q ∈ line[ℝ, A, k₁.secondInter C (WithLp.toLp 2 ![0, 1] -ᵥ C)] ∧
        Q ∈ line[ℝ, D, k₂.secondInter B (WithLp.toLp 2 ![0, 1] -ᵥ B)] ∧
        Q ∈ p ∧ Q = WithLp.toLp 2 ![0, -3] := by
  dsimp only
  obtain ⟨hℓ_dim, hx_mem⟩ := xAxis_mem_and_dim
  have hACBD : Sbtw ℝ (ptA 2 1) (ptC 2 1) (ptB 2 1) ∧
      Sbtw ℝ (ptC 2 1) (ptB 2 1) (ptD 2 1) := by
    refine ⟨?_, ?_⟩
    · simpa only [ptA_def, ptC_def, ptB_def, show (-2 - 1 : ℝ) = -3 by norm_num,
        show (-2 + 1 : ℝ) = -1 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num]
        using sbtw_horizontal_fin2 (by norm_num : (-3 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1)
    · simpa only [ptC_def, ptB_def, ptD_def, show (-2 + 1 : ℝ) = -1 by norm_num,
        show (2 - 1 : ℝ) = 1 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num]
        using sbtw_horizontal_fin2 (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hrad : verticalLine 0 = (leftCircle 2 1).radicalAxis (rightCircle 2 1) := by
    rw [radicalAxis_symm_eq_verticalLine (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hc_int := coord_generalisation_unique_inter (a := 2) (r₁ := 1) (r₂ := 1) (p := 0) (q := 1)
    one_pos one_pos one_ne_zero (by norm_num)
  have htx : targetX 0 2 1 1 = 0 := by
    rw [targetX_def]
    norm_num
  have hty : targetY 0 1 2 1 1 = -3 := by
    rw [targetY_def]
    norm_num
  refine ⟨hℓ_dim, ?_, ?_, ptA_mem_leftCircle zero_le_one, ptC_mem_leftCircle zero_le_one,
    ptB_mem_rightCircle zero_le_one, ptD_mem_rightCircle zero_le_one, ?_, ?_, ?_, ?_,
    Or.inr hACBD, finrank_direction_verticalLine _, verticalLine_ortho_xAxis _, hrad, ?_⟩
  · simpa only [leftCircle_center] using hx_mem (-2)
  · simpa only [rightCircle_center] using hx_mem 2
  · simpa only [ptA_def] using hx_mem (-2 - 1)
  · simpa only [ptC_def] using hx_mem (-2 + 1)
  · simpa only [ptB_def] using hx_mem (2 - 1)
  · simpa only [ptD_def] using hx_mem (2 + 1)
  · refine ⟨WithLp.toLp 2 ![targetX 0 2 1 1, targetY 0 1 2 1 1],
      hc_int.2.2.1, hc_int.2.2.2.1, ?_, ?_⟩
    · rw [mem_verticalLine_iff]
      simpa using htx
    · rw [htx, hty]

/-- Joint intended-domain non-vacuity witness for external tangency `r₁ + r₂ = 2a`
(`imo1995_external_tangency_parallel`): circles centered at `(-2, 0)` and `(2, 0)` of radius `2`,
externally tangent at `B = C = (0, 0)`, with `P = (1, 1)` producing parallel lines `AM ∥ DN`. -/
theorem witness_external_tangency :
    let k₁ := leftCircle 2 2
    let k₂ := rightCircle 2 2
    let A := ptA 2 2
    let B := ptB 2 2
    let C := ptC 2 2
    let D := ptD 2 2
    let Ppt := WithLp.toLp 2 ![1, 1]
    k₁.IsExtTangentAt k₂ C ∧ B = C ∧ Sbtw ℝ A C D ∧
      Collinear ℝ ({Ppt, C, B, k₁.secondInter C (Ppt -ᵥ C), k₂.secondInter B (Ppt -ᵥ B)} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∠ A (k₁.secondInter C (Ppt -ᵥ C)) C = π / 2 ∧
      ∠ D (k₂.secondInter B (Ppt -ᵥ B)) B = π / 2 ∧
      line[ℝ, A, k₁.secondInter C (Ppt -ᵥ C)] ∥ line[ℝ, D, k₂.secondInter B (Ppt -ᵥ B)] := by
  dsimp only
  have htan : (2 : ℝ) + 2 = 2 * 2 := by norm_num
  have hext := isExtTangentAt_leftCircle_rightCircle (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2) htan
  have hBC := ptB_eq_ptC_of_extTangent htan
  have hACD : Sbtw ℝ (ptA 2 2) (ptC 2 2) (ptD 2 2) := by
    simpa only [ptA_def, ptC_def, ptD_def, show (-2 - 2 : ℝ) = -4 by norm_num,
      show (-2 + 2 : ℝ) = 0 by norm_num, show (2 + 2 : ℝ) = 4 by norm_num]
      using sbtw_horizontal_fin2 (by norm_num : (-4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 4)
  have hspec := coord_extTangent_parallel (a := 2) (r₁ := 2) (r₂ := 2) (p := 1) (q := 1)
    (by norm_num) (by norm_num) htan one_ne_zero
  exact ⟨hext, hBC, hACD, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- Joint intended-domain non-vacuity witness for the original 1995 IMO concurrence problem
(`imo1995_concurrence`): `A = (-3, 0)`, `B = (-1, 0)`, `C = (1, 0)`, `D = (3, 0)`,
`X = (0, √3)`, `Y = (0, -√3)`, `Z = (0, 0)`, and `P = (0, 1)`. -/
theorem witness_imo1995_original :
    let A := WithLp.toLp 2 ![-3, (0 : ℝ)]
    let B := WithLp.toLp 2 ![-1, (0 : ℝ)]
    let C := WithLp.toLp 2 ![1, (0 : ℝ)]
    let D := WithLp.toLp 2 ![3, (0 : ℝ)]
    let X := WithLp.toLp 2 ![0, Real.sqrt 3]
    let Y := WithLp.toLp 2 ![0, -Real.sqrt 3]
    let Z := WithLp.toLp 2 ![0, (0 : ℝ)]
    let Ppt := WithLp.toLp 2 ![0, (1 : ℝ)]
    Sbtw ℝ A B C ∧ Sbtw ℝ B C D ∧ X ≠ Y ∧
      X ∈ Sphere.ofDiameter A C ∧ X ∈ Sphere.ofDiameter B D ∧
      Y ∈ Sphere.ofDiameter A C ∧ Y ∈ Sphere.ofDiameter B D ∧
      Z ∈ line[ℝ, X, Y] ∧ Z ∈ line[ℝ, B, C] ∧ Ppt ∈ line[ℝ, X, Y] ∧ Ppt ≠ Z ∧
      ∃! Q, Q ∈ line[ℝ, A, (Sphere.ofDiameter A C).secondInter C (Ppt -ᵥ C)] ∧
        Q ∈ line[ℝ, D, (Sphere.ofDiameter B D).secondInter B (Ppt -ᵥ B)] ∧
        Q ∈ line[ℝ, X, Y] := by
  dsimp only
  let A := WithLp.toLp 2 ![-3, (0 : ℝ)]
  let B := WithLp.toLp 2 ![-1, (0 : ℝ)]
  let C := WithLp.toLp 2 ![1, (0 : ℝ)]
  let D := WithLp.toLp 2 ![3, (0 : ℝ)]
  let X := WithLp.toLp 2 ![0, Real.sqrt 3]
  let Y := WithLp.toLp 2 ![0, -Real.sqrt 3]
  let Z := WithLp.toLp 2 ![0, (0 : ℝ)]
  let Ppt := WithLp.toLp 2 ![0, (1 : ℝ)]
  have hABC : Sbtw ℝ A B C := sbtw_horizontal_fin2 (by norm_num) (by norm_num)
  have hBCD : Sbtw ℝ B C D := sbtw_horizontal_fin2 (by norm_num) (by norm_num)
  have hsAC : Sphere.ofDiameter A C = leftCircle 1 2 := by
    have hcen : midpoint ℝ A C = WithLp.toLp 2 ![-1, (0 : ℝ)] :=
      PiLp.ext (Fin.forall_fin_two.mpr ⟨by
        simp [A, C, midpoint_eq_smul_add, invOf_eq_inv]
        norm_num,
        by simp [A, C, midpoint_eq_smul_add, invOf_eq_inv]⟩)
    have hrad : dist A C / 2 = 2 := by
      have hACd : dist A C = 4 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
        simp [A, C, Fin.sum_univ_two, Real.dist_eq, sq_abs]
        norm_num
      linarith
    refine Sphere.ext ?_ ?_
    · rw [leftCircle_center]
      exact hcen
    · rw [leftCircle_radius]
      exact hrad
  have hsBD : Sphere.ofDiameter B D = rightCircle 1 2 := by
    have hcen : midpoint ℝ B D = WithLp.toLp 2 ![1, (0 : ℝ)] :=
      PiLp.ext (Fin.forall_fin_two.mpr ⟨by
        simp [B, D, midpoint_eq_smul_add, invOf_eq_inv]
        norm_num,
        by simp [B, D, midpoint_eq_smul_add, invOf_eq_inv]⟩)
    have hrad : dist B D / 2 = 2 := by
      have hBDd : dist B D = 4 := by
        rw [← sq_eq_sq₀ dist_nonneg (by norm_num), EuclideanSpace.dist_sq_eq]
        simp [B, D, Fin.sum_univ_two, Real.dist_eq, sq_abs]
        norm_num
      linarith
    refine Sphere.ext ?_ ?_
    · rw [rightCircle_center]
      exact hcen
    · rw [rightCircle_radius]
      exact hrad
  have hXY : X ≠ Y := by
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [X, Y, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hX₁ : X ∈ Sphere.ofDiameter A C := hsAC ▸ (leftCircle_def 1 2 ▸
    mem_symm_circle_of_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num))
  have hX₂ : X ∈ Sphere.ofDiameter B D := hsBD ▸ (rightCircle_def 1 2 ▸
    mem_symm_circle_of_sq (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num))
  have hY₁ : Y ∈ Sphere.ofDiameter A C := hsAC ▸ (leftCircle_def 1 2 ▸
    mem_symm_circle_of_sq (by norm_num) (by rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num))
  have hY₂ : Y ∈ Sphere.ofDiameter B D := hsBD ▸ (rightCircle_def 1 2 ▸
    mem_symm_circle_of_sq (by norm_num) (by rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num))
  have hline_XY : line[ℝ, X, Y] = verticalLine 0 := by
    have hrad : line[ℝ, X, Y] = (leftCircle 1 2).radicalAxis (rightCircle 1 2) := by
      have hcc : (leftCircle 1 2).center ≠ (rightCircle 1 2).center := by
        intro h
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        norm_num at h0
      exact (Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hcc
        (hsAC ▸ hX₁) (hsBD ▸ hX₂) (hsAC ▸ hY₁) (hsBD ▸ hY₂) hXY).symm
    rw [hrad, radicalAxis_symm_eq_verticalLine one_ne_zero]
    norm_num
  have hZ_XY : Z ∈ line[ℝ, X, Y] := by
    rw [hline_XY, mem_verticalLine_iff]
    rfl
  have hZ_BC : Z ∈ line[ℝ, B, C] := by
    have hm : Z = midpoint ℝ B C := PiLp.ext (Fin.forall_fin_two.mpr ⟨by
      simp [Z, B, C, midpoint_eq_smul_add, invOf_eq_inv],
      by simp [Z, B, C, midpoint_eq_smul_add, invOf_eq_inv]⟩)
    rw [hm]
    exact AffineMap.lineMap_mem_affineSpan_pair (⅟(2 : ℝ)) B C
  have hP_XY : Ppt ∈ line[ℝ, X, Y] := by
    rw [hline_XY, mem_verticalLine_iff]
    rfl
  have hP_ne_Z : Ppt ≠ Z := by
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp only [Ppt, Z, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    norm_num at h1
  have hconc := imo1995_concurrence hABC hBCD hXY hX₁ hX₂ hY₁ hY₂ hZ_XY hZ_BC hP_XY hP_ne_Z
  exact ⟨hABC, hBCD, hXY, hX₁, hX₂, hY₁, hY₂, hZ_XY, hZ_BC, hP_XY, hP_ne_Z,
    hconc.2.2.2.2.2.2.2.2.2.2.2⟩

end NonVacuityWitnesses

end Imo1995Generalisation
