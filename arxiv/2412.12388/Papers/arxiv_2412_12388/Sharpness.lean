module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "Spherical quadrilateral with
   three right angles and its application for diameter of extreme points of a convex body",
   arXiv:2412.12388, https://arxiv.org/abs/2412.12388. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2412_12388.TriangleBounds

/-!
# Regular Spherical Triangles and Sharpness (`arXiv:2412.12388` Section 4)

Formalization of the sharpness construction in Section 4 of Marek Lassak (`arXiv:2412.12388`):
for every $\delta \in (\pi / 2, \pi)$, the regular spherical triangle $T(\delta) \subset S^2$ of
side length $2\varphi(\delta)$ and altitude $\delta$ is a spherical convex body whose diameter
equals $\delta$, whose extreme points are its three vertices, and whose extreme-point diameter
equals $2\varphi(\delta)$.

## Main declarations

- `Papers.arxiv_2412_12388.eqTriJ`, `Papers.arxiv_2412_12388.eqTriR`,
  `Papers.arxiv_2412_12388.eqTriS`, `Papers.arxiv_2412_12388.eqTriG`,
  `Papers.arxiv_2412_12388.sphericalEquilateralTriangle`: explicit vertices, side midpoint, and
  regular spherical triangle $T(\delta) \subset S^2$.
- `Papers.arxiv_2412_12388.isSphericalConvexBody_sphericalEquilateralTriangle`: $T(\delta)$ is a
  spherical convex body for every $\delta \in (\pi / 2, \pi)$.
- `Papers.arxiv_2412_12388.sphericalDiam_sphericalEquilateralTriangle`:
  $\mathrm{diam}(T(\delta)) = \delta$.
- `Papers.arxiv_2412_12388.sphericalExtremePoints_sphericalEquilateralTriangle`:
  $E(T(\delta)) = \{j(\delta), r(\delta), s(\delta)\}$.
- `Papers.arxiv_2412_12388.sphericalDiam_extremePoints_sphericalEquilateralTriangle`:
  $\mathrm{diam}(E(T(\delta))) = 2\varphi(\delta)$.
- `Papers.arxiv_2412_12388.theorem2_sharpness`: existence of a spherical convex body of diameter
  $\delta$ whose extreme points have diameter $2\varphi(\delta)$ for every
  $\delta \in (\pi / 2, \pi)$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 4 (Sharpness of Theorem 2, lines 536–550),
  `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set
open scoped RealInnerProductSpace

private lemma sphericalDist_le_iff_cos_le {p q : S2} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    Metric.sphericalDist p q ≤ r ↔ Real.cos r ≤ ⟪(p : E3), (q : E3)⟫ := by
  rw [← Metric.cos_sphericalDist p q]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi (Metric.sphericalDist_nonneg p q) hrpi h,
    fun h ↦ (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      ⟨Metric.sphericalDist_nonneg p q, Metric.sphericalDist_le_pi p q⟩).mp h⟩

/-! ### Explicit Regular Spherical Triangle `T(δ)` and Sharpness -/

/-- First vertex $j(\delta) = (\cos\delta, \sin\delta, 0) \in S^2$ of the regular spherical
triangle $T(\delta)$ of side length $2\varphi(\delta)$ and altitude $\delta$. -/
noncomputable def eqTriJ (δ : ℝ) : S2 :=
  mkS2 (Real.cos δ) (Real.sin δ) 0 (by
    have := Real.sin_sq_add_cos_sq δ
    linarith)

/-- Definitional unfolding of `eqTriJ`. -/
theorem eqTriJ_def (δ : ℝ) :
    eqTriJ δ =
      mkS2 (Real.cos δ) (Real.sin δ) 0 (by have := Real.sin_sq_add_cos_sq δ; linarith) := (rfl)

/-- Second vertex $r(\delta) = (\cos\varphi(\delta), 0, \sin\varphi(\delta)) \in S^2$ of
$T(\delta)$. -/
noncomputable def eqTriR (δ : ℝ) : S2 :=
  mkS2 (Real.cos (phi δ)) 0 (Real.sin (phi δ)) (by
    have := Real.sin_sq_add_cos_sq (phi δ)
    linarith)

/-- Definitional unfolding of `eqTriR`. -/
theorem eqTriR_def (δ : ℝ) :
    eqTriR δ =
      mkS2 (Real.cos (phi δ)) 0 (Real.sin (phi δ))
        (by have := Real.sin_sq_add_cos_sq (phi δ); linarith) := (rfl)

/-- Third vertex $s(\delta) = (\cos\varphi(\delta), 0, -\sin\varphi(\delta)) \in S^2$ of
$T(\delta)$. -/
noncomputable def eqTriS (δ : ℝ) : S2 :=
  mkS2 (Real.cos (phi δ)) 0 (-Real.sin (phi δ)) (by
    have := Real.sin_sq_add_cos_sq (phi δ)
    linarith)

/-- Definitional unfolding of `eqTriS`. -/
theorem eqTriS_def (δ : ℝ) :
    eqTriS δ =
      mkS2 (Real.cos (phi δ)) 0 (-Real.sin (phi δ))
        (by have := Real.sin_sq_add_cos_sq (phi δ); linarith) := (rfl)

/-- Midpoint $g = (1, 0, 0) \in S^2$ of the side $r(\delta) s(\delta)$. -/
noncomputable def eqTriG : S2 :=
  mkS2 1 0 0 (by norm_num)

/-- Definitional unfolding of `eqTriG`. -/
theorem eqTriG_def : eqTriG = mkS2 1 0 0 (by norm_num) := (rfl)

/-- Regular spherical triangle $T(\delta) = \mathrm{conv}\{j(\delta), r(\delta), s(\delta)\}
\subset S^2$. -/
def sphericalEquilateralTriangle (δ : ℝ) : Set S2 :=
  {x : S2 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    (x : E3) = α • (eqTriJ δ : E3) + β • (eqTriR δ : E3) + γ • (eqTriS δ : E3)}

/-- Definitional unfolding of `sphericalEquilateralTriangle`. -/
theorem sphericalEquilateralTriangle_def (δ : ℝ) :
    sphericalEquilateralTriangle δ =
      {x : S2 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        (x : E3) = α • (eqTriJ δ : E3) + β • (eqTriR δ : E3) + γ • (eqTriS δ : E3)} := (rfl)

@[simp, grind =]
theorem mem_sphericalEquilateralTriangle_iff {δ : ℝ} {x : S2} :
    x ∈ sphericalEquilateralTriangle δ ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        (x : E3) = α • (eqTriJ δ : E3) + β • (eqTriR δ : E3) + γ • (eqTriS δ : E3) := Iff.rfl

private lemma eqTri_inner_pairs {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    ⟪(eqTriJ δ : E3), (eqTriR δ : E3)⟫ = Real.cos (2 * phi δ) ∧
    ⟪(eqTriJ δ : E3), (eqTriS δ : E3)⟫ = Real.cos (2 * phi δ) ∧
    ⟪(eqTriR δ : E3), (eqTriS δ : E3)⟫ = Real.cos (2 * phi δ) := by
  have h1 : ⟪(eqTriJ δ : E3), (eqTriR δ : E3)⟫ = Real.cos δ * Real.cos (phi δ) := by
    rw [inner_E3]
    simp [eqTriJ, eqTriR, coe_mkS2]
  have h2 : ⟪(eqTriJ δ : E3), (eqTriS δ : E3)⟫ = Real.cos δ * Real.cos (phi δ) := by
    rw [inner_E3]
    simp [eqTriJ, eqTriS, coe_mkS2]
  have h3 : ⟪(eqTriR δ : E3), (eqTriS δ : E3)⟫ =
      Real.cos (phi δ) ^ 2 - Real.sin (phi δ) ^ 2 := by
    rw [inner_E3, eqTriR_def, eqTriS_def, coe_mkS2, coe_mkS2]
    change Real.cos (phi δ) * Real.cos (phi δ) + 0 * 0 +
      Real.sin (phi δ) * (-Real.sin (phi δ)) = _
    ring
  have hc2 := cos_two_mul_phi hδ0 hδpi
  have hc_sub : Real.cos (phi δ) ^ 2 - Real.sin (phi δ) ^ 2 = Real.cos (2 * phi δ) := by
    have := Real.cos_two_mul (phi δ)
    linarith [Real.sin_sq_add_cos_sq (phi δ)]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, mul_comm]; exact hc2.symm
  · rw [h2, mul_comm]; exact hc2.symm
  · rw [h3, hc_sub]

private lemma mem_eqTri_coords_iff {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    (x : E3) :
    (∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      x = α • (eqTriJ δ : E3) + β • (eqTriR δ : E3) + γ • (eqTriS δ : E3)) ↔
      0 ≤ x 1 / Real.sin δ ∧
      0 ≤ ((x 0 * Real.sin δ - x 1 * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) +
        x 2 / Real.sin (phi δ)) / 2 ∧
      0 ≤ ((x 0 * Real.sin δ - x 1 * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) -
        x 2 / Real.sin (phi δ)) / 2 := by
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
  have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
  have hsinφ : 0 < Real.sin (phi δ) := sin_phi_pos hδ0 hδpi
  let α := x 1 / Real.sin δ
  let β := ((x 0 * Real.sin δ - x 1 * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) +
    x 2 / Real.sin (phi δ)) / 2
  let γ := ((x 0 * Real.sin δ - x 1 * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) -
    x 2 / Real.sin (phi δ)) / 2
  have hcoord : ∀ (a b c : ℝ),
      (a • (eqTriJ δ : E3) + b • (eqTriR δ : E3) + c • (eqTriS δ : E3)) 0 =
        a * Real.cos δ + (b + c) * Real.cos (phi δ) ∧
      (a • (eqTriJ δ : E3) + b • (eqTriR δ : E3) + c • (eqTriS δ : E3)) 1 =
        a * Real.sin δ ∧
      (a • (eqTriJ δ : E3) + b • (eqTriR δ : E3) + c • (eqTriS δ : E3)) 2 =
        (b - c) * Real.sin (phi δ) := fun a b c ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eqTriJ, eqTriR, eqTriS, coe_mkS2]
    refine ⟨?_, ?_, ?_⟩
    · change a * Real.cos δ + b * Real.cos (phi δ) + c * Real.cos (phi δ) = _
      ring
    · change a * Real.sin δ + b * 0 + c * 0 = _
      ring
    · change a * 0 + b * Real.sin (phi δ) + c * (-Real.sin (phi δ)) = _
      ring
  have hrecon : x = α • (eqTriJ δ : E3) + β • (eqTriR δ : E3) + γ • (eqTriS δ : E3) := by
    obtain ⟨h0, h1, h2⟩ := hcoord α β γ
    have hx0' : x 0 = α * Real.cos δ + (β + γ) * Real.cos (phi δ) := by
      dsimp only [α, β, γ]; field_simp [hsinδ.ne', hcosφ.ne', hsinφ.ne']; ring
    have hx1' : x 1 = α * Real.sin δ := by
      dsimp only [α]; field_simp [hsinδ.ne']
    have hx2' : x 2 = (β - γ) * Real.sin (phi δ) := by
      dsimp only [β, γ]; field_simp [hsinφ.ne']; ring
    ext i
    fin_cases i
    · exact hx0'.trans h0.symm
    · exact hx1'.trans h1.symm
    · exact hx2'.trans h2.symm
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hx⟩
    obtain ⟨h0, h1, h2⟩ := hcoord a b c
    have hx0 : x 0 = a * Real.cos δ + (b + c) * Real.cos (phi δ) := by
      rw [← h0]; exact congrArg (fun v : E3 ↦ v 0) hx
    have hx1 : x 1 = a * Real.sin δ := by
      rw [← h1]; exact congrArg (fun v : E3 ↦ v 1) hx
    have hx2 : x 2 = (b - c) * Real.sin (phi δ) := by
      rw [← h2]; exact congrArg (fun v : E3 ↦ v 2) hx
    have ha_eq : α = a := by
      dsimp only [α]; rw [hx1]; field_simp [hsinδ.ne']
    have hb_eq : β = b := by
      dsimp only [β]; rw [hx0, hx1, hx2]; field_simp [hsinδ.ne', hcosφ.ne', hsinφ.ne']; ring
    have hc_eq : γ = c := by
      dsimp only [γ]; rw [hx0, hx1, hx2]; field_simp [hsinδ.ne', hcosφ.ne', hsinφ.ne']; ring
    change 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ
    rw [ha_eq, hb_eq, hc_eq]
    exact ⟨ha, hb, hc⟩
  · rintro ⟨hα, hβ, hγ⟩
    exact ⟨α, β, γ, hα, hβ, hγ, hrecon⟩

private lemma eqTri_linearIndependent {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    LinearIndependent ℝ ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] := by
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
  have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
  have hsinφ : 0 < Real.sin (phi δ) := sin_phi_pos hδ0 hδpi
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ k : Fin 3, c k • ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k =
      c 0 • (eqTriJ δ : E3) + c 1 • (eqTriR δ : E3) + c 2 • (eqTriS δ : E3) := by
    simp [Fin.sum_univ_three, add_assoc]
  rw [hsum] at hc
  have h0 : c 0 * Real.cos δ + (c 1 + c 2) * Real.cos (phi δ) = 0 := by
    have h := congrArg (fun v : E3 ↦ v 0) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eqTriJ, eqTriR, eqTriS, coe_mkS2,
      PiLp.zero_apply] at h
    change c 0 * Real.cos δ + c 1 * Real.cos (phi δ) + c 2 * Real.cos (phi δ) = 0 at h
    linarith
  have h1 : c 0 * Real.sin δ = 0 := by
    have h := congrArg (fun v : E3 ↦ v 1) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eqTriJ, eqTriR, eqTriS, coe_mkS2,
      PiLp.zero_apply] at h
    change c 0 * Real.sin δ + c 1 * 0 + c 2 * 0 = 0 at h
    linarith
  have h2 : (c 1 - c 2) * Real.sin (phi δ) = 0 := by
    have h := congrArg (fun v : E3 ↦ v 2) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eqTriJ, eqTriR, eqTriS, coe_mkS2,
      PiLp.zero_apply] at h
    change c 0 * 0 + c 1 * Real.sin (phi δ) + c 2 * (-Real.sin (phi δ)) = 0 at h
    linarith
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right hsinδ.ne'
  have hc12_sub : c 1 = c 2 := by
    have := (mul_eq_zero.mp h2).resolve_right hsinφ.ne'
    linarith
  have hc12_sum : c 1 + c 2 = 0 := by
    rw [hc0, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hcosφ.ne'
  have hc10 : c 1 = 0 := by linarith
  have hc20 : c 2 = 0 := by linarith
  fin_cases i <;> [exact hc0; exact hc10; exact hc20]

/-- For every $\delta \in (\pi / 2, \pi)$, `sphericalEquilateralTriangle δ` is a spherical
convex body on $S^2$. -/
theorem isSphericalConvexBody_sphericalEquilateralTriangle {δ : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    IsSphericalConvexBody (sphericalEquilateralTriangle δ) := by
  let f₁ : S2 → ℝ := fun x ↦ (x : E3) 1 / Real.sin δ
  let f₂ : S2 → ℝ := fun x ↦
    (((x : E3) 0 * Real.sin δ - (x : E3) 1 * Real.cos δ) /
      (Real.sin δ * Real.cos (phi δ)) + (x : E3) 2 / Real.sin (phi δ)) / 2
  let f₃ : S2 → ℝ := fun x ↦
    (((x : E3) 0 * Real.sin δ - (x : E3) 1 * Real.cos δ) /
      (Real.sin δ * Real.cos (phi δ)) - (x : E3) 2 / Real.sin (phi δ)) / 2
  have hmem_iff : ∀ x : S2,
      x ∈ sphericalEquilateralTriangle δ ↔ 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ 0 ≤ f₃ x := fun x ↦
    mem_eqTri_coords_iff hδ0 hδpi (x : E3)
  have hf_cont : Continuous f₁ ∧ Continuous f₂ ∧ Continuous f₃ := by
    have hcoord : ∀ j : Fin 3, Continuous (fun x : S2 ↦ (x : E3) j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp continuous_subtype_val
    refine ⟨(hcoord 1).div_const _, ?_, ?_⟩
    · exact (((((hcoord 0).mul continuous_const).sub
        ((hcoord 1).mul continuous_const)).div_const _).add
        ((hcoord 2).div_const _)).div_const _
    · exact (((((hcoord 0).mul continuous_const).sub
        ((hcoord 1).mul continuous_const)).div_const _).sub
        ((hcoord 2).div_const _)).div_const _
  rw [isSphericalConvexBody_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hset : sphericalEquilateralTriangle δ =
        (f₁ ⁻¹' Ici 0) ∩ ((f₂ ⁻¹' Ici 0) ∩ (f₃ ⁻¹' Ici 0)) := by
      ext x; simp [hmem_iff]
    rw [hset]
    exact (isClosed_Ici.preimage hf_cont.1).inter
      ((isClosed_Ici.preimage hf_cont.2.1).inter (isClosed_Ici.preimage hf_cont.2.2))
  · rw [isSphericalConvex_iff]
    refine ⟨?_, ?_⟩
    · intro p hp hp_neg
      have hp' := (hmem_iff p).mp hp
      have hn' := (hmem_iff (-p)).mp hp_neg
      have hcoord : ∀ i : Fin 3, ((-p : S2) : E3) i = -(p : E3) i := fun i ↦ by
        rw [coe_neg_sphere]; rfl
      have h01 : f₁ (-p) = -f₁ p := by dsimp only [f₁]; rw [hcoord 1]; ring
      have h02 : f₂ (-p) = -f₂ p := by
        dsimp only [f₂]; rw [hcoord 0, hcoord 1, hcoord 2]; ring
      have h03 : f₃ (-p) = -f₃ p := by
        dsimp only [f₃]; rw [hcoord 0, hcoord 1, hcoord 2]; ring
      have hf10 : f₁ p = 0 := by linarith [hp'.1, hn'.1, h01]
      have hf20 : f₂ p = 0 := by linarith [hp'.2.1, hn'.2.1, h02]
      have hf30 : f₃ p = 0 := by linarith [hp'.2.2, hn'.2.2, h03]
      have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
      have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
      have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
      have hsinφ : 0 < Real.sin (phi δ) := sin_phi_pos hδ0 hδpi
      have hx1 : (p : E3) 1 = 0 := by
        dsimp only [f₁] at hf10
        exact (div_eq_zero_iff.mp hf10).resolve_right hsinδ.ne'
      have hx2 : (p : E3) 2 = 0 := by
        dsimp only [f₂, f₃] at hf20 hf30
        have : (p : E3) 2 / Real.sin (phi δ) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right hsinφ.ne'
      have hx0 : (p : E3) 0 = 0 := by
        dsimp only [f₂, f₃] at hf20 hf30
        have : ((p : E3) 0 * Real.sin δ - (p : E3) 1 * Real.cos δ) /
            (Real.sin δ * Real.cos (phi δ)) = 0 := by linarith
        have hnum := (div_eq_zero_iff.mp this).resolve_right (mul_ne_zero hsinδ.ne' hcosφ.ne')
        rw [hx1, zero_mul, sub_zero] at hnum
        exact (mul_eq_zero.mp hnum).resolve_right hsinδ.ne'
      have hp0 : (p : E3) = 0 := by
        ext i; fin_cases i <;> assumption
      have hnorm : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
      rw [hp0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · intro p hp q hq x hx
      by_cases hneg : p = -q
      · rw [sphericalArc_def, ite_eq_left hneg] at hx; exact hx.elim
      obtain ⟨a, b, ha, hb, hxab⟩ := (by rw [sphericalArc_eq_conical hneg] at hx; exact hx :
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (x : E3) = a • (p : E3) + b • (q : E3))
      rcases hp with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hp_eq⟩
      rcases hq with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hq_eq⟩
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
        by positivity, by positivity, by positivity, ?_⟩
      rw [hxab, hp_eq, hq_eq]
      module
  · let v : E3 := (eqTriJ δ : E3) + (eqTriR δ : E3) + (eqTriS δ : E3)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hli := Fintype.linearIndependent_iff.mp (eqTri_linearIndependent hδ0 hδpi) ![1, 1, 1]
      have hsum : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) i •
          ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] i = 0 := by
        simpa [Fin.sum_univ_three, v, add_assoc] using hv0
      have h0 := hli hsum 0
      simp at h0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let m : S2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']⟩
    let U : Set S2 := (f₁ ⁻¹' Ioi 0) ∩ ((f₂ ⁻¹' Ioi 0) ∩ (f₃ ⁻¹' Ioi 0))
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage hf_cont.1).inter
        ((isOpen_Ioi.preimage hf_cont.2.1).inter (isOpen_Ioi.preimage hf_cont.2.2))
    have hU_sub : U ⊆ sphericalEquilateralTriangle δ := by
      intro y hy
      exact (hmem_iff y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    have hmU : m ∈ U := by
      have hm_eq : (m : E3) = ‖v‖⁻¹ • (eqTriJ δ : E3) + ‖v‖⁻¹ • (eqTriR δ : E3) +
          ‖v‖⁻¹ • (eqTriS δ : E3) := by
        change ‖v‖⁻¹ • ((eqTriJ δ : E3) + (eqTriR δ : E3) + (eqTriS δ : E3)) = _
        module
      have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
      have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
      have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
      have hx0 : (m : E3) 0 = ‖v‖⁻¹ * Real.cos δ + 2 * ‖v‖⁻¹ * Real.cos (phi δ) := by
        rw [hm_eq, eqTriJ_def, eqTriR_def, eqTriS_def, coe_mkS2, coe_mkS2, coe_mkS2]
        change ‖v‖⁻¹ * Real.cos δ + ‖v‖⁻¹ * Real.cos (phi δ) + ‖v‖⁻¹ * Real.cos (phi δ) = _
        ring
      have hx1 : (m : E3) 1 = ‖v‖⁻¹ * Real.sin δ := by
        rw [hm_eq]; simp [eqTriJ, eqTriR, eqTriS, coe_mkS2]
      have hx2 : (m : E3) 2 = 0 := by
        rw [hm_eq]; simp [eqTriJ, eqTriR, eqTriS, coe_mkS2]
      refine ⟨?_, ?_, ?_⟩
      · change 0 < (m : E3) 1 / Real.sin δ
        rw [hx1]
        have hpos1 : 0 < ‖v‖⁻¹ * Real.sin δ / Real.sin δ :=
          div_pos (mul_pos (inv_pos.mpr hv_pos) hsinδ) hsinδ
        exact hpos1
      · change 0 < (((m : E3) 0 * Real.sin δ - (m : E3) 1 * Real.cos δ) /
            (Real.sin δ * Real.cos (phi δ)) + (m : E3) 2 / Real.sin (phi δ)) / 2
        rw [hx0, hx1, hx2]
        have heq : (((‖v‖⁻¹ * Real.cos δ + 2 * ‖v‖⁻¹ * Real.cos (phi δ)) * Real.sin δ -
            ‖v‖⁻¹ * Real.sin δ * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) +
            0 / Real.sin (phi δ)) / 2 = ‖v‖⁻¹ := by
          field_simp [hsinδ.ne', hcosφ.ne']
          ring
        rw [heq]; exact inv_pos.mpr hv_pos
      · change 0 < (((m : E3) 0 * Real.sin δ - (m : E3) 1 * Real.cos δ) /
            (Real.sin δ * Real.cos (phi δ)) - (m : E3) 2 / Real.sin (phi δ)) / 2
        rw [hx0, hx1, hx2]
        have heq : (((‖v‖⁻¹ * Real.cos δ + 2 * ‖v‖⁻¹ * Real.cos (phi δ)) * Real.sin δ -
            ‖v‖⁻¹ * Real.sin δ * Real.cos δ) / (Real.sin δ * Real.cos (phi δ)) -
            0 / Real.sin (phi δ)) / 2 = ‖v‖⁻¹ := by
          field_simp [hsinδ.ne', hcosφ.ne']
          ring
        rw [heq]; exact inv_pos.mpr hv_pos
    exact ⟨m, mem_interior.mpr ⟨U, hU_sub, hU_open, hmU⟩⟩

/-- The diameter of `sphericalEquilateralTriangle δ` equals $\delta$ for every
$\delta \in (\pi / 2, \pi)$. -/
theorem sphericalDiam_sphericalEquilateralTriangle {δ : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    sphericalDiam (sphericalEquilateralTriangle δ) = δ := by
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
  have hj_mem : eqTriJ δ ∈ sphericalEquilateralTriangle δ :=
    ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp⟩
  have hg_mem : eqTriG ∈ sphericalEquilateralTriangle δ := by
    refine ⟨0, (2 * Real.cos (phi δ))⁻¹, (2 * Real.cos (phi δ))⁻¹, le_rfl,
      by positivity, by positivity, ?_⟩
    ext i
    fin_cases i
    · simp only [eqTriG, eqTriJ, eqTriR, eqTriS, coe_mkS2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (1 : ℝ) = 0 * Real.cos δ + (2 * Real.cos (phi δ))⁻¹ * Real.cos (phi δ) +
        (2 * Real.cos (phi δ))⁻¹ * Real.cos (phi δ)
      field_simp [hcosφ.ne']; ring
    · simp only [eqTriG, eqTriJ, eqTriR, eqTriS, coe_mkS2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (0 : ℝ) = 0 * Real.sin δ + (2 * Real.cos (phi δ))⁻¹ * 0 +
        (2 * Real.cos (phi δ))⁻¹ * 0
      ring
    · simp only [eqTriG, eqTriJ, eqTriR, eqTriS, coe_mkS2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (0 : ℝ) = 0 * 0 + (2 * Real.cos (phi δ))⁻¹ * Real.sin (phi δ) +
        (2 * Real.cos (phi δ))⁻¹ * (-Real.sin (phi δ))
      ring
  have hdist_jg : Metric.sphericalDist (eqTriJ δ) eqTriG = δ := by
    have hdot : ⟪(eqTriJ δ : E3), (eqTriG : E3)⟫ = Real.cos δ := by
      rw [inner_E3, eqTriJ_def, eqTriG_def, coe_mkS2, coe_mkS2]
      change Real.cos δ * 1 + Real.sin δ * 0 + 0 * 0 = Real.cos δ
      ring
    rw [Metric.sphericalDist_def, hdot]
    exact Real.arccos_cos hδ_pos.le hδpi.le
  refine le_antisymm ?_ (hdist_jg.symm.trans_le (sphericalDist_le_sphericalDiam hj_mem hg_mem))
  refine sphericalDiam_le ⟨eqTriJ δ, hj_mem⟩ ?_
  intro p hp q hq
  rw [sphericalDist_le_iff_cos_le hδ_pos.le hδpi.le]
  rcases hp with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hp_eq⟩
  rcases hq with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hq_eq⟩
  set S₁ := α₁ + β₁ + γ₁
  set S₂ := α₂ + β₂ + γ₂
  have hS₁_pos : 0 < S₁ := by
    by_contra hle; push Not at hle
    have ha0 : α₁ = 0 := by linarith
    have hb0 : β₁ = 0 := by linarith
    have hc0 : γ₁ = 0 := by linarith
    have hp0 : (p : E3) = 0 := by rw [hp_eq, ha0, hb0, hc0]; simp
    have hnorm : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
    rw [hp0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hS₂_pos : 0 < S₂ := by
    by_contra hle; push Not at hle
    have ha0 : α₂ = 0 := by linarith
    have hb0 : β₂ = 0 := by linarith
    have hc0 : γ₂ = 0 := by linarith
    have hq0 : (q : E3) = 0 := by rw [hq_eq, ha0, hb0, hc0]; simp
    have hnorm : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
    rw [hq0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  set u₁ := α₁ / S₁; set u₂ := β₁ / S₁; set u₃ := γ₁ / S₁
  set v₁ := α₂ / S₂; set v₂ := β₂ / S₂; set v₃ := γ₂ / S₂
  have hu₁ : 0 ≤ u₁ := div_nonneg hα₁ hS₁_pos.le
  have hu₂ : 0 ≤ u₂ := div_nonneg hβ₁ hS₁_pos.le
  have hu₃ : 0 ≤ u₃ := div_nonneg hγ₁ hS₁_pos.le
  have hu_sum : u₁ + u₂ + u₃ = 1 := by
    dsimp only [u₁, u₂, u₃]
    have hs1 : S₁ ≠ 0 := hS₁_pos.ne'
    calc α₁ / S₁ + β₁ / S₁ + γ₁ / S₁ = (α₁ + β₁ + γ₁) / S₁ := by ring
      _ = S₁ / S₁ := rfl
      _ = 1 := div_self hs1
  have hv₁ : 0 ≤ v₁ := div_nonneg hα₂ hS₂_pos.le
  have hv₂ : 0 ≤ v₂ := div_nonneg hβ₂ hS₂_pos.le
  have hv₃ : 0 ≤ v₃ := div_nonneg hγ₂ hS₂_pos.le
  have hv_sum : v₁ + v₂ + v₃ = 1 := by
    dsimp only [v₁, v₂, v₃]
    have hs2 : S₂ ≠ 0 := hS₂_pos.ne'
    calc α₂ / S₂ + β₂ / S₂ + γ₂ / S₂ = (α₂ + β₂ + γ₂) / S₂ := by ring
      _ = S₂ / S₂ := rfl
      _ = 1 := div_self hs2
  obtain ⟨hjr, hjs, hrs⟩ := eqTri_inner_pairs hδ0 hδpi
  have hj1 : ⟪(eqTriJ δ : E3), (eqTriJ δ : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (eqTriJ δ), one_pow]
  have hr1 : ⟪(eqTriR δ : E3), (eqTriR δ : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (eqTriR δ), one_pow]
  have hs1 : ⟪(eqTriS δ : E3), (eqTriS δ : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (eqTriS δ), one_pow]
  have hrj : ⟪(eqTriR δ : E3), (eqTriJ δ : E3)⟫ = Real.cos (2 * phi δ) := by
    rw [real_inner_comm]; exact hjr
  have hsj : ⟪(eqTriS δ : E3), (eqTriJ δ : E3)⟫ = Real.cos (2 * phi δ) := by
    rw [real_inner_comm]; exact hjs
  have hsr : ⟪(eqTriS δ : E3), (eqTriR δ : E3)⟫ = Real.cos (2 * phi δ) := by
    rw [real_inner_comm]; exact hrs
  let c₂ := Real.cos (2 * phi δ)
  let Bform : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ x₃ y₁ y₂ y₃ ↦
    (1 - c₂) * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) + c₂ * (x₁ + x₂ + x₃) * (y₁ + y₂ + y₃)
  have hB_inner : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
      ⟪x₁ • (eqTriJ δ : E3) + x₂ • (eqTriR δ : E3) + x₃ • (eqTriS δ : E3),
        y₁ • (eqTriJ δ : E3) + y₂ • (eqTriR δ : E3) + y₃ • (eqTriS δ : E3)⟫ =
        Bform x₁ x₂ x₃ y₁ y₂ y₃ := by
    intro x₁ x₂ x₃ y₁ y₂ y₃
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hj1, hr1, hs1, hjr, hjs, hrs, hrj, hsj, hsr]
    dsimp only [Bform, c₂]
    ring
  have hp1_eq : (p : E3) = S₁ • (u₁ • (eqTriJ δ : E3) + u₂ • (eqTriR δ : E3) +
      u₃ • (eqTriS δ : E3)) := by
    rw [hp_eq]
    dsimp only [u₁, u₂, u₃]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hS₁_pos.ne']
  have hq1_eq : (q : E3) = S₂ • (v₁ • (eqTriJ δ : E3) + v₂ • (eqTriR δ : E3) +
      v₃ • (eqTriS δ : E3)) := by
    rw [hq_eq]
    dsimp only [v₁, v₂, v₃]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hS₂_pos.ne']
  have hp_norm_sq : 1 = S₁ ^ 2 * Bform u₁ u₂ u₃ u₁ u₂ u₃ := by
    have h1 : ⟪(p : E3), (p : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
    rw [← h1, hp1_eq, real_inner_smul_left, real_inner_smul_right, hB_inner]
    ring
  have hq_norm_sq : 1 = S₂ ^ 2 * Bform v₁ v₂ v₃ v₁ v₂ v₃ := by
    have h1 : ⟪(q : E3), (q : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]
    rw [← h1, hq1_eq, real_inner_smul_left, real_inner_smul_right, hB_inner]
    ring
  by_cases hsame : u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃
  · have hqp : p = q := Subtype.ext (by
      have hu_n : S₁ ^ 2 * Bform u₁ u₂ u₃ u₁ u₂ u₃ = S₂ ^ 2 * Bform u₁ u₂ u₃ u₁ u₂ u₃ := by
        rw [← hp_norm_sq, hq_norm_sq, hsame.1, hsame.2.1, hsame.2.2]
      have hB_pos : 0 < Bform u₁ u₂ u₃ u₁ u₂ u₃ := by
        have hnn : 0 ≤ Bform u₁ u₂ u₃ u₁ u₂ u₃ := by
          rw [← hB_inner]
          exact real_inner_self_nonneg
        rcases hnn.eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, mul_zero] at hp_norm_sq; exact one_ne_zero hp_norm_sq
        · exact hpos
      have hS_sq : S₁ ^ 2 = S₂ ^ 2 := by
        exact mul_right_cancel₀ hB_pos.ne' hu_n
      have hS_eq : S₁ = S₂ := by
        have hfac : (S₁ - S₂) * (S₁ + S₂) = 0 := by linarith [hS_sq]
        have hsum_pos : S₁ + S₂ ≠ 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_pos)
      rw [hp1_eq, hq1_eq, hsame.1, hsame.2.1, hsame.2.2, hS_eq])
    rw [hqp, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]
    exact Real.cos_le_one δ
  · have hne : u₁ ≠ v₁ ∨ u₂ ≠ v₂ ∨ u₃ ≠ v₃ := by tauto
    obtain ⟨u'₁, u'₂, u'₃, v'₁, v'₂, v'₃, a, b,
      hu'₁, hu'₂, hu'₃, hu'_sum, hu'_z, hv'₁, hv'₂, hv'₃, hv'_sum, hv'_z,
      ha_mem, hb_mem, _, hu1_eq, hu2_eq, hu3_eq, hv1_eq, hv2_eq, hv3_eq⟩ :=
      simplex_boundary_reduction hu₁ hu₂ hu₃ hu_sum hv₁ hv₂ hv₃ hv_sum hne
    obtain ⟨hBu'_pos, hBv'_pos, hB_bound⟩ :=
      boundary_pair_inner_ge_cos_delta hδ0 hδpi hu'₁ hu'₂ hu'₃ hu'_sum hu'_z
        hv'₁ hv'₂ hv'₃ hv'_sum hv'_z
    have hBu'_eq : (1 - c₂) * (u'₁ ^ 2 + u'₂ ^ 2 + u'₃ ^ 2) + c₂ =
        Bform u'₁ u'₂ u'₃ u'₁ u'₂ u'₃ := by
      dsimp only [Bform]; rw [hu'_sum]; ring
    have hBv'_eq : (1 - c₂) * (v'₁ ^ 2 + v'₂ ^ 2 + v'₃ ^ 2) + c₂ =
        Bform v'₁ v'₂ v'₃ v'₁ v'₂ v'₃ := by
      dsimp only [Bform]; rw [hv'_sum]; ring
    have hBuv'_eq : (1 - c₂) * (u'₁ * v'₁ + u'₂ * v'₂ + u'₃ * v'₃) + c₂ =
        Bform u'₁ u'₂ u'₃ v'₁ v'₂ v'₃ := by
      dsimp only [Bform]; rw [hu'_sum, hv'_sum]; ring
    rw [hBu'_eq, hBv'_eq, hBuv'_eq] at hB_bound
    rw [hBu'_eq] at hBu'_pos
    rw [hBv'_eq] at hBv'_pos
    let x' := u'₁ • (eqTriJ δ : E3) + u'₂ • (eqTriR δ : E3) + u'₃ • (eqTriS δ : E3)
    let y' := v'₁ • (eqTriJ δ : E3) + v'₂ • (eqTriR δ : E3) + v'₃ • (eqTriS δ : E3)
    have hx'_norm : ‖x'‖ = Real.sqrt (Bform u'₁ u'₂ u'₃ u'₁ u'₂ u'₃) := by
      rw [← Real.sqrt_sq (norm_nonneg x'), ← real_inner_self_eq_norm_sq, hB_inner]
    have hy'_norm : ‖y'‖ = Real.sqrt (Bform v'₁ v'₂ v'₃ v'₁ v'₂ v'₃) := by
      rw [← Real.sqrt_sq (norm_nonneg y'), ← real_inner_self_eq_norm_sq, hB_inner]
    have hx'_pos : 0 < ‖x'‖ := by rw [hx'_norm]; exact Real.sqrt_pos.mpr hBu'_pos
    have hy'_pos : 0 < ‖y'‖ := by rw [hy'_norm]; exact Real.sqrt_pos.mpr hBv'_pos
    let p' : S2 := ⟨‖x'‖⁻¹ • x', mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'_pos.le),
        inv_mul_cancel₀ hx'_pos.ne']⟩
    let q' : S2 := ⟨‖y'‖⁻¹ • y', mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy'_pos.le),
        inv_mul_cancel₀ hy'_pos.ne']⟩
    have hp'q'_cos : Real.cos δ ≤ ⟪(p' : E3), (q' : E3)⟫ := by
      have hdot : ⟪(p' : E3), (q' : E3)⟫ =
          Bform u'₁ u'₂ u'₃ v'₁ v'₂ v'₃ /
            Real.sqrt (Bform u'₁ u'₂ u'₃ u'₁ u'₂ u'₃ * Bform v'₁ v'₂ v'₃ v'₁ v'₂ v'₃) := by
        change ⟪‖x'‖⁻¹ • x', ‖y'‖⁻¹ • y'⟫ = _
        rw [real_inner_smul_left, real_inner_smul_right, hB_inner, hx'_norm, hy'_norm]
        rw [div_eq_mul_inv, Real.sqrt_mul hBu'_pos.le, mul_inv]
        ring
      rw [hdot, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hBu'_pos hBv'_pos))]
      exact hB_bound
    have hp'q'_ne_neg : p' ≠ -q' := by
      intro heq
      have h1 : ⟪(p' : E3), (q' : E3)⟫ = -1 := by
        rw [heq, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere q', one_pow]
      have hcos_gt : -1 < Real.cos δ := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨hδ_pos.le, hδpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hδpi
      linarith
    have hp_arc : p ∈ sphericalArc p' q' := by
      rw [sphericalArc_eq_conical hp'q'_ne_neg]
      refine ⟨S₁ * (1 - a) * ‖x'‖, S₁ * a * ‖y'‖,
        mul_nonneg (mul_nonneg hS₁_pos.le (sub_nonneg.mpr ha_mem.2)) hx'_pos.le,
        mul_nonneg (mul_nonneg hS₁_pos.le ha_mem.1) hy'_pos.le, ?_⟩
      rw [hp1_eq, hu1_eq, hu2_eq, hu3_eq]
      change _ = (S₁ * (1 - a) * ‖x'‖) • (‖x'‖⁻¹ • x') + (S₁ * a * ‖y'‖) • (‖y'‖⁻¹ • y')
      rw [smul_smul, smul_smul,
        show S₁ * (1 - a) * ‖x'‖ * ‖x'‖⁻¹ = S₁ * (1 - a) by field_simp [hx'_pos.ne'],
        show S₁ * a * ‖y'‖ * ‖y'‖⁻¹ = S₁ * a by field_simp [hy'_pos.ne']]
      dsimp only [x', y']
      module
    have hq_arc : q ∈ sphericalArc p' q' := by
      rw [sphericalArc_eq_conical hp'q'_ne_neg]
      refine ⟨S₂ * (1 - b) * ‖x'‖, S₂ * b * ‖y'‖,
        mul_nonneg (mul_nonneg hS₂_pos.le (sub_nonneg.mpr hb_mem.2)) hx'_pos.le,
        mul_nonneg (mul_nonneg hS₂_pos.le hb_mem.1) hy'_pos.le, ?_⟩
      rw [hq1_eq, hv1_eq, hv2_eq, hv3_eq]
      change _ = (S₂ * (1 - b) * ‖x'‖) • (‖x'‖⁻¹ • x') + (S₂ * b * ‖y'‖) • (‖y'‖⁻¹ • y')
      rw [smul_smul, smul_smul,
        show S₂ * (1 - b) * ‖x'‖ * ‖x'‖⁻¹ = S₂ * (1 - b) by field_simp [hx'_pos.ne'],
        show S₂ * b * ‖y'‖ * ‖y'‖⁻¹ = S₂ * b by field_simp [hy'_pos.ne']]
      dsimp only [x', y']
      module
    have hpq_le : Metric.sphericalDist p q ≤ Metric.sphericalDist p' q' := by
      rcases (mem_sphericalArc_iff hp'q'_ne_neg).mp hp_arc with ⟨t₁, ht₁, htp⟩
      rcases (mem_sphericalArc_iff hp'q'_ne_neg).mp hq_arc with ⟨t₂, ht₂, htq⟩
      have hp'p : Metric.sphericalDist p' p = t₁ * Metric.sphericalDist p' q' := by
        rw [← htp, Metric.sphericalDist_comm, Metric.sphericalDist_def,
          Metric.sphericalDist_def p' q', Metric.inner_slerp_left hp'q'_ne_neg]
        have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hp'q'_ne_neg
        exact Real.arccos_cos (mul_nonneg ht₁.1 hθ.1)
          ((mul_le_of_le_one_left hθ.1 ht₁.2).trans hθ.2.le)
      have hp'q : Metric.sphericalDist p' q = t₂ * Metric.sphericalDist p' q' := by
        rw [← htq, Metric.sphericalDist_comm, Metric.sphericalDist_def,
          Metric.sphericalDist_def p' q', Metric.inner_slerp_left hp'q'_ne_neg]
        have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hp'q'_ne_neg
        exact Real.arccos_cos (mul_nonneg ht₂.1 hθ.1)
          ((mul_le_of_le_one_left hθ.1 ht₂.2).trans hθ.2.le)
      have hpq'_p : Metric.sphericalDist p q' = (1 - t₁) * Metric.sphericalDist p' q' := by
        rw [← htp, Metric.sphericalDist_def, Metric.sphericalDist_def p' q',
          Metric.inner_slerp_right hp'q'_ne_neg]
        have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hp'q'_ne_neg
        exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr ht₁.2) hθ.1)
          ((mul_le_of_le_one_left hθ.1 (sub_le_self 1 ht₁.1)).trans hθ.2.le)
      have hpq'_q : Metric.sphericalDist q q' = (1 - t₂) * Metric.sphericalDist p' q' := by
        rw [← htq, Metric.sphericalDist_def, Metric.sphericalDist_def p' q',
          Metric.inner_slerp_right hp'q'_ne_neg]
        have hθ := Metric.arccos_inner_mem_Ico_of_ne_neg hp'q'_ne_neg
        exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr ht₂.2) hθ.1)
          ((mul_le_of_le_one_left hθ.1 (sub_le_self 1 ht₂.1)).trans hθ.2.le)
      have htri1 :
          Metric.sphericalDist p q ≤ Metric.sphericalDist p p' + Metric.sphericalDist p' q :=
        Metric.sphericalDist_triangle p p' q
      have htri2 :
          Metric.sphericalDist p q ≤ Metric.sphericalDist p q' + Metric.sphericalDist q' q :=
        Metric.sphericalDist_triangle p q' q
      rw [Metric.sphericalDist_comm p p', hp'p, hp'q] at htri1
      rw [Metric.sphericalDist_comm q' q, hpq'_p, hpq'_q] at htri2
      have hsum : Metric.sphericalDist p q ≤ Metric.sphericalDist p' q' := by
        have hnonneg : 0 ≤ Metric.sphericalDist p' q' := Metric.sphericalDist_nonneg p' q'
        rcases le_total (t₁ + t₂) 1 with hle | hge
        · have : (t₁ + t₂) * Metric.sphericalDist p' q' ≤ Metric.sphericalDist p' q' :=
            mul_le_of_le_one_left hnonneg hle
          linarith
        · have : (1 - t₁ + (1 - t₂)) * Metric.sphericalDist p' q' ≤ Metric.sphericalDist p' q' :=
            mul_le_of_le_one_left hnonneg (by linarith)
          linarith
      exact hsum
    have hp'q'_le : Metric.sphericalDist p' q' ≤ δ :=
      (sphericalDist_le_iff_cos_le hδ_pos.le hδpi.le).mpr hp'q'_cos
    exact (sphericalDist_le_iff_cos_le hδ_pos.le hδpi.le).mp (hpq_le.trans hp'q'_le)

/-- The extreme points of `sphericalEquilateralTriangle δ` are precisely its three vertices
$\{j(\delta), r(\delta), s(\delta)\}$. -/
theorem sphericalExtremePoints_sphericalEquilateralTriangle {δ : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    sphericalExtremePoints (sphericalEquilateralTriangle δ) =
      {eqTriJ δ, eqTriR δ, eqTriS δ} := by
  have hli := eqTri_linearIndependent hδ0 hδpi
  have hj_mem : eqTriJ δ ∈ sphericalEquilateralTriangle δ :=
    ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp⟩
  have hr_mem : eqTriR δ ∈ sphericalEquilateralTriangle δ :=
    ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by simp⟩
  have hs_mem : eqTriS δ ∈ sphericalEquilateralTriangle δ :=
    ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by simp⟩
  have hext_vtx : ∀ (idx : Fin 3) (v : S2),
      v ∈ sphericalEquilateralTriangle δ →
      (v : E3) = ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] idx →
      v ∈ sphericalExtremePoints (sphericalEquilateralTriangle δ) := by
    intro idx v hv hv_eq
    rw [mem_sphericalExtremePoints_iff]
    refine ⟨hv, ?_⟩
    rintro p hp q hq hpq hv_open
    have hneg : p ≠ -q := by
      intro h; rw [sphericalOpenArc_def, ite_eq_left h] at hv_open; exact hv_open
    obtain ⟨a, b, ha, hb, hvab⟩ :=
      (by rw [sphericalOpenArc_eq_conical hneg hpq] at hv_open; exact hv_open :
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (v : E3) = a • (p : E3) + b • (q : E3))
    rcases hp with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hp_eq⟩
    rcases hq with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hq_eq⟩
    let cP : Fin 3 → ℝ := ![α₁, β₁, γ₁]
    let cQ : Fin 3 → ℝ := ![α₂, β₂, γ₂]
    let eI : Fin 3 → ℝ := fun k ↦ if k = idx then 1 else 0
    have hsum : ∑ k : Fin 3, (a * cP k + b * cQ k - eI k) •
        ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k = 0 := by
      have h1 : (v : E3) = ∑ k : Fin 3, eI k •
          ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k := by
        rw [hv_eq]
        fin_cases idx <;> simp [eI]
      have h2 : a • (p : E3) + b • (q : E3) = ∑ k : Fin 3, (a * cP k + b * cQ k) •
          ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k := by
        rw [hp_eq, hq_eq, Fin.sum_univ_three]
        dsimp only [cP, cQ]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        module
      calc ∑ k : Fin 3, (a * cP k + b * cQ k - eI k) •
            ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k
          = (∑ k : Fin 3, (a * cP k + b * cQ k) •
              ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k) -
            (∑ k : Fin 3, eI k •
              ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k) := by
              simp [sub_smul, Finset.sum_sub_distrib]
        _ = (a • (p : E3) + b • (q : E3)) - (v : E3) := by rw [← h2, ← h1]
        _ = 0 := by rw [hvab, sub_self]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli _ hsum
    have hc_nonneg : ∀ k : Fin 3, 0 ≤ cP k ∧ 0 ≤ cQ k := fun k ↦ by
      fin_cases k <;> exact ⟨by assumption, by assumption⟩
    have hother_zero : ∀ k : Fin 3, k ≠ idx → cP k = 0 ∧ cQ k = 0 := fun k hk ↦ by
      have hck := hcoeff0 k
      simp only [eI, hk, ↓reduceIte, sub_zero] at hck
      have : a * cP k + b * cQ k = 0 := by linarith
      obtain ⟨hcp, hcq⟩ := hc_nonneg k
      exact ⟨by nlinarith, by nlinarith⟩
    have hpeq : (p : E3) = cP idx • (v : E3) := by
      have hp3 : (p : E3) = ∑ k : Fin 3, cP k •
          ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k := by
        rw [hp_eq, Fin.sum_univ_three]
        dsimp only [cP]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hp3, hv_eq, Finset.sum_eq_single idx]
      · intro k _ hk; rw [(hother_zero k hk).1, zero_smul]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hqeq : (q : E3) = cQ idx • (v : E3) := by
      have hq3 : (q : E3) = ∑ k : Fin 3, cQ k •
          ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k := by
        rw [hq_eq, Fin.sum_univ_three]
        dsimp only [cQ]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hq3, hv_eq, Finset.sum_eq_single idx]
      · intro k _ hk; rw [(hother_zero k hk).2, zero_smul]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have hp1 : cP idx = 1 := by
      have h1 : ‖(p : E3)‖ = 1 := norm_eq_of_mem_sphere p
      rw [hpeq, norm_smul, Real.norm_of_nonneg (hc_nonneg idx).1, norm_eq_of_mem_sphere v,
        mul_one] at h1
      exact h1
    have hq1 : cQ idx = 1 := by
      have h1 : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
      rw [hqeq, norm_smul, Real.norm_of_nonneg (hc_nonneg idx).2, norm_eq_of_mem_sphere v,
        mul_one] at h1
      exact h1
    rw [hp1, one_smul] at hpeq
    rw [hq1, one_smul] at hqeq
    exact hpq (Subtype.ext (hpeq.trans hqeq.symm))
  ext x
  constructor
  · intro hx
    rw [mem_sphericalExtremePoints_iff] at hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hx_eq⟩ := hx.1
    have hnot_two : ∀ (idx₁ idx₂ : Fin 3) (c₁ c₂ : ℝ),
        idx₁ ≠ idx₂ → 0 < c₁ → 0 < c₂ →
        ((x : E3) = c₁ • ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] idx₁ +
          c₂ • ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] idx₂) → False := by
      intro i₁ i₂ c₁ c₂ hne hc₁ hc₂ hcomb
      let v₁ : S2 := ![eqTriJ δ, eqTriR δ, eqTriS δ] i₁
      let v₂ : S2 := ![eqTriJ δ, eqTriR δ, eqTriS δ] i₂
      have hv₁_mem : v₁ ∈ sphericalEquilateralTriangle δ := by
        fin_cases i₁ <;> [exact hj_mem; exact hr_mem; exact hs_mem]
      have hv₂_mem : v₂ ∈ sphericalEquilateralTriangle δ := by
        fin_cases i₂ <;> [exact hj_mem; exact hr_mem; exact hs_mem]
      let V : Fin 3 → E3 := ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)]
      have hv1_coe : (v₁ : E3) = V i₁ := by fin_cases i₁ <;> rfl
      have hv2_coe : (v₂ : E3) = V i₂ := by fin_cases i₂ <;> rfl
      have hv_ne : v₁ ≠ v₂ := by
        intro heq
        have hsum : V i₁ - V i₂ = 0 := sub_eq_zero.mpr (by
          rw [← hv1_coe, ← hv2_coe]; exact congrArg Subtype.val heq)
        have hli0 := Fintype.linearIndependent_iff.mp hli
          (fun k ↦ (if k = i₁ then (1 : ℝ) else 0) - (if k = i₂ then 1 else 0))
        have h0 : ∑ k : Fin 3, ((if k = i₁ then (1 : ℝ) else 0) -
            (if k = i₂ then 1 else 0)) • V k = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hsum
        have h1 := hli0 h0 i₁
        simp [hne] at h1
      have hv_ne_neg : v₁ ≠ -v₂ := by
        intro heq
        have hsum : V i₁ + V i₂ = 0 := by
          have h1 := congrArg Subtype.val heq
          rw [hv1_coe, coe_neg_sphere, hv2_coe] at h1
          exact add_eq_zero_iff_eq_neg.mpr h1
        have hli0 := Fintype.linearIndependent_iff.mp hli
          (fun k ↦ (if k = i₁ then (1 : ℝ) else 0) + (if k = i₂ then 1 else 0))
        have h0 : ∑ k : Fin 3, ((if k = i₁ then (1 : ℝ) else 0) +
            (if k = i₂ then 1 else 0)) • V k = 0 := by
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hsum
        have h1 := hli0 h0 i₁
        simp [hne] at h1
      have hx_open : x ∈ sphericalOpenArc v₁ v₂ := by
        rw [sphericalOpenArc_eq_conical hv_ne_neg hv_ne]
        refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
        rw [hcomb, hv1_coe, hv2_coe]
      exact hx.2 v₁ hv₁_mem v₂ hv₂_mem hv_ne hx_open
    by_cases hα0 : α = 0
    · by_cases hβ0 : β = 0
      · have hx_s : (x : E3) = γ • (eqTriS δ : E3) := by rw [hx_eq, hα0, hβ0]; simp
        have hγ1 : γ = 1 := by
          have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
          rw [hx_s, norm_smul, Real.norm_of_nonneg hγ, norm_eq_of_mem_sphere (eqTriS δ),
            mul_one] at h1
          exact h1
        rw [hγ1, one_smul] at hx_s
        exact Or.inr (Or.inr (Subtype.ext hx_s))
      · by_cases hγ0 : γ = 0
        · have hx_r : (x : E3) = β • (eqTriR δ : E3) := by rw [hx_eq, hα0, hγ0]; simp
          have hβ1 : β = 1 := by
            have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
            rw [hx_r, norm_smul, Real.norm_of_nonneg hβ, norm_eq_of_mem_sphere (eqTriR δ),
              mul_one] at h1
            exact h1
          rw [hβ1, one_smul] at hx_r
          exact Or.inr (Or.inl (Subtype.ext hx_r))
        · exfalso
          exact hnot_two 1 2 β γ (by decide) (lt_of_le_of_ne hβ (Ne.symm hβ0))
            (lt_of_le_of_ne hγ (Ne.symm hγ0)) (by rw [hx_eq, hα0]; simp)
    · by_cases hβ0 : β = 0
      · by_cases hγ0 : γ = 0
        · have hx_j : (x : E3) = α • (eqTriJ δ : E3) := by rw [hx_eq, hβ0, hγ0]; simp
          have hα1 : α = 1 := by
            have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
            rw [hx_j, norm_smul, Real.norm_of_nonneg hα, norm_eq_of_mem_sphere (eqTriJ δ),
              mul_one] at h1
            exact h1
          rw [hα1, one_smul] at hx_j
          exact Or.inl (Subtype.ext hx_j)
        · exfalso
          exact hnot_two 0 2 α γ (by decide) (lt_of_le_of_ne hα (Ne.symm hα0))
            (lt_of_le_of_ne hγ (Ne.symm hγ0)) (by rw [hx_eq, hβ0]; simp)
      · exfalso
        have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        let w_E3 : E3 := β • (eqTriR δ : E3) + γ • (eqTriS δ : E3)
        have hw_ne : w_E3 ≠ 0 := by
          intro hw0
          have hli0 := Fintype.linearIndependent_iff.mp hli ![0, β, γ]
          have h0 : ∑ k : Fin 3, ![0, β, γ] k •
              ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k = 0 := by
            simpa [Fin.sum_univ_three, w_E3] using hw0
          exact hβ0 (hli0 h0 1)
        have hw_pos : 0 < ‖w_E3‖ := norm_pos_iff.mpr hw_ne
        let w : S2 := ⟨‖w_E3‖⁻¹ • w_E3, mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']⟩
        have hw_mem : w ∈ sphericalEquilateralTriangle δ := by
          refine ⟨0, ‖w_E3‖⁻¹ * β, ‖w_E3‖⁻¹ * γ, le_rfl, by positivity, by positivity, ?_⟩
          change ‖w_E3‖⁻¹ • w_E3 = _
          dsimp only [w_E3]; module
        have hw_ne_j : eqTriJ δ ≠ w := by
          intro heq
          have h1 := congrArg Subtype.val heq
          have hli0 := Fintype.linearIndependent_iff.mp hli ![1, -(‖w_E3‖⁻¹ * β), -(‖w_E3‖⁻¹ * γ)]
          have h0 : ∑ k : Fin 3, ![1, -(‖w_E3‖⁻¹ * β), -(‖w_E3‖⁻¹ * γ)] k •
              ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k = 0 := by
            have h2 : (eqTriJ δ : E3) = (‖w_E3‖⁻¹ * β) • (eqTriR δ : E3) +
                (‖w_E3‖⁻¹ * γ) • (eqTriS δ : E3) := by
              rw [h1]
              change ‖w_E3‖⁻¹ • (β • (eqTriR δ : E3) + γ • (eqTriS δ : E3)) = _
              module
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [h2]; module
          have h00 := hli0 h0 0
          simp at h00
        have hw_ne_neg_j : eqTriJ δ ≠ -w := by
          intro heq
          have h1 := congrArg Subtype.val heq
          have hli0 := Fintype.linearIndependent_iff.mp hli ![1, ‖w_E3‖⁻¹ * β, ‖w_E3‖⁻¹ * γ]
          have h0 : ∑ k : Fin 3, ![1, ‖w_E3‖⁻¹ * β, ‖w_E3‖⁻¹ * γ] k •
              ![(eqTriJ δ : E3), (eqTriR δ : E3), (eqTriS δ : E3)] k = 0 := by
            have h2 : (eqTriJ δ : E3) = -(‖w_E3‖⁻¹ * β) • (eqTriR δ : E3) -
                (‖w_E3‖⁻¹ * γ) • (eqTriS δ : E3) := by
              rw [h1, coe_neg_sphere]
              change -(‖w_E3‖⁻¹ • (β • (eqTriR δ : E3) + γ • (eqTriS δ : E3))) = _
              module
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [h2]; module
          have h00 := hli0 h0 0
          simp at h00
        have hx_open : x ∈ sphericalOpenArc (eqTriJ δ) w := by
          rw [sphericalOpenArc_eq_conical hw_ne_neg_j hw_ne_j]
          refine ⟨α, ‖w_E3‖, hα_pos, hw_pos, ?_⟩
          rw [hx_eq]
          change _ = α • (eqTriJ δ : E3) + ‖w_E3‖ • (‖w_E3‖⁻¹ • w_E3)
          rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
          dsimp only [w_E3]; module
        exact hx.2 (eqTriJ δ) hj_mem w hw_mem hw_ne_j hx_open
  · rintro (rfl | rfl | rfl)
    · exact hext_vtx 0 (eqTriJ δ) hj_mem rfl
    · exact hext_vtx 1 (eqTriR δ) hr_mem rfl
    · exact hext_vtx 2 (eqTriS δ) hs_mem rfl

/-- The diameter of the extreme points of `sphericalEquilateralTriangle δ` equals $2\varphi(\delta)$
for every $\delta \in (\pi / 2, \pi)$. -/
theorem sphericalDiam_extremePoints_sphericalEquilateralTriangle {δ : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    sphericalDiam (sphericalExtremePoints (sphericalEquilateralTriangle δ)) = 2 * phi δ := by
  rw [sphericalExtremePoints_sphericalEquilateralTriangle hδ0 hδpi]
  have hφ_mem : phi δ ∈ Ioo (Real.pi / 4) (Real.pi / 3) :=
    image_phi_Ioo ▸ ⟨δ, ⟨hδ0, hδpi⟩, rfl⟩
  have h2φ0 : 0 ≤ 2 * phi δ := by linarith [hφ_mem.1, Real.pi_pos]
  have h2φpi : 2 * phi δ ≤ Real.pi := by linarith [hφ_mem.2, Real.pi_pos]
  obtain ⟨hjr, hjs, hrs⟩ := eqTri_inner_pairs hδ0 hδpi
  have djr : Metric.sphericalDist (eqTriJ δ) (eqTriR δ) = 2 * phi δ := by
    rw [Metric.sphericalDist_def, hjr, Real.arccos_cos h2φ0 h2φpi]
  have djs : Metric.sphericalDist (eqTriJ δ) (eqTriS δ) = 2 * phi δ := by
    rw [Metric.sphericalDist_def, hjs, Real.arccos_cos h2φ0 h2φpi]
  have drs : Metric.sphericalDist (eqTriR δ) (eqTriS δ) = 2 * phi δ := by
    rw [Metric.sphericalDist_def, hrs, Real.arccos_cos h2φ0 h2φpi]
  refine le_antisymm ?_ ?_
  · refine sphericalDiam_le ⟨eqTriJ δ, by simp⟩ ?_
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl)
    · exact (Metric.sphericalDist_self _).le.trans h2φ0
    · exact djr.le
    · exact djs.le
    · rw [Metric.sphericalDist_comm]; exact djr.le
    · exact (Metric.sphericalDist_self _).le.trans h2φ0
    · exact drs.le
    · rw [Metric.sphericalDist_comm]; exact djs.le
    · rw [Metric.sphericalDist_comm]; exact drs.le
    · exact (Metric.sphericalDist_self _).le.trans h2φ0
  · exact djr.symm.trans_le (sphericalDist_le_sphericalDiam
      (by simp : eqTriJ δ ∈ {eqTriJ δ, eqTriR δ, eqTriS δ})
      (by simp : eqTriR δ ∈ {eqTriJ δ, eqTriR δ, eqTriS δ}))

/-- Sharpness of the lower bound on the diameter of extreme points: for every
$\delta \in (\pi / 2, \pi)$, there exists a spherical convex body $C \subset S^2$ with
$\mathrm{diam}(C) = \delta$ and $\mathrm{diam}(E(C)) = 2\varphi(\delta)$. -/
theorem theorem2_sharpness {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    ∃ C : Set S2, IsSphericalConvexBody C ∧ sphericalDiam C = δ ∧
      sphericalDiam (sphericalExtremePoints C) = 2 * phi δ :=
  ⟨sphericalEquilateralTriangle δ,
    isSphericalConvexBody_sphericalEquilateralTriangle hδ0 hδpi,
    sphericalDiam_sphericalEquilateralTriangle hδ0 hδpi,
    sphericalDiam_extremePoints_sphericalEquilateralTriangle hδ0 hδpi⟩

end Papers.arxiv_2412_12388
