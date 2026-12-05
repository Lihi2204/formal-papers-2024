module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A class of explicit
   solutions for the Fermat problem for tetrahedra", arXiv:2405.08004 (v1),
   https://arxiv.org/abs/2405.08004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08004.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Explicit Quadratic Solutions for Tetrahedra (Section 3, Theorem 4)

This module formalizes Section 3 (Theorem 4) of Anastasios N. Zachos, *A class
of explicit solutions for the Fermat problem for tetrahedra* (`arXiv:2405.08004v1`):

* **Closed-form radial algebraic functions (`\ref{eq7}`, `\ref{eq10fund1}`, `\ref{eq14fund2}`,
  `\ref{eq17fund3}`, `\ref{eq18fund4}`)**: `phiCos`, the repaired `xExplicit` (together with the
  printed `xPrinted`), `zExplicit`, `dExplicit`, and `a14Explicit`.
* **Theorem 4**: step-by-step derivation (`cos_phi_eq_phiCos`,
  `law_of_cosines_six_triangles`, `dist_zero_eq_dist_one_of_a23_eq_a13`, `dist_zero_eq_xExplicit`,
  `z_quadratic_and_eq_zExplicit`, `d_quadratic_and_eq_dExplicit`, `a14_a24_eq_a14Explicit`) and the
  bundled theorem `explicit_solution_theorem`.
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-! ### Closed-form algebraic functions -/

/-- The cosine $\cos \phi = (-1 - \cos \omega) / 2$ of the four equal lateral angles at the
Fermat--Torricelli point from (`\ref{eq7}`). -/
noncomputable def phiCos (ω : ℝ) : ℝ :=
  (-1 - Real.cos ω) / 2

/-- Definitional unfolding of `phiCos`. -/
theorem phiCos_def (ω : ℝ) : phiCos ω = (-1 - Real.cos ω) / 2 := by
  unfold phiCos
  rfl

/-- Repaired radial distance $x(a_{12}, \omega) = \sqrt{2}\,a_{12} / (2\sqrt{1 - \cos \omega})$
from (`\ref{eq5}`) and (`\ref{eq10fund1}`). -/
noncomputable def xExplicit (a₁₂ ω : ℝ) : ℝ :=
  Real.sqrt 2 * a₁₂ / (2 * Real.sqrt (1 - Real.cos ω))

/-- Definitional unfolding of `xExplicit`. -/
theorem xExplicit_def (a₁₂ ω : ℝ) :
    xExplicit a₁₂ ω = Real.sqrt 2 * a₁₂ / (2 * Real.sqrt (1 - Real.cos ω)) := by
  unfold xExplicit
  rfl

/-- Printed radial expression $\sqrt{2}\,a_{12} / (2(1 - \cos \omega))$ in (`\ref{eq10fund1}`),
which omitted the square root on $1 - \cos \omega$. -/
noncomputable def xPrinted (a₁₂ ω : ℝ) : ℝ :=
  Real.sqrt 2 * a₁₂ / (2 * (1 - Real.cos ω))

/-- Definitional unfolding of `xPrinted`. -/
theorem xPrinted_def (a₁₂ ω : ℝ) :
    xPrinted a₁₂ ω = Real.sqrt 2 * a₁₂ / (2 * (1 - Real.cos ω)) := by
  unfold xPrinted
  rfl

/-- Explicit radial distance $z(a_{12}, \omega, a_{13}) = a_{03}$ from (`\ref{eq14fund2}`). -/
noncomputable def zExplicit (a₁₂ ω a₁₃ : ℝ) : ℝ :=
  let x := xExplicit a₁₂ ω
  let cφ := phiCos ω
  x * cφ + Real.sqrt (a₁₃ ^ 2 - x ^ 2 * (1 - cφ ^ 2))

/-- Definitional unfolding of `zExplicit`. -/
theorem zExplicit_def (a₁₂ ω a₁₃ : ℝ) :
    zExplicit a₁₂ ω a₁₃ =
      let x := xExplicit a₁₂ ω
      let cφ := phiCos ω
      x * cφ + Real.sqrt (a₁₃ ^ 2 - x ^ 2 * (1 - cφ ^ 2)) := by
  unfold zExplicit
  rfl

/-- Explicit radial distance $d(a_{12}, \omega, a_{13}, a_{34}) = a_{04}$ from
(`\ref{eq17fund3}`). -/
noncomputable def dExplicit (a₁₂ ω a₁₃ a₃₄ : ℝ) : ℝ :=
  let z := zExplicit a₁₂ ω a₁₃
  z * Real.cos ω + Real.sqrt (a₃₄ ^ 2 - z ^ 2 * Real.sin ω ^ 2)

/-- Definitional unfolding of `dExplicit`. -/
theorem dExplicit_def (a₁₂ ω a₁₃ a₃₄ : ℝ) :
    dExplicit a₁₂ ω a₁₃ a₃₄ =
      let z := zExplicit a₁₂ ω a₁₃
      z * Real.cos ω + Real.sqrt (a₃₄ ^ 2 - z ^ 2 * Real.sin ω ^ 2) := by
  unfold dExplicit
  rfl

/-- Explicit edge length $a_{14} = a_{24}$ from (`\ref{eq18fund4}`). -/
noncomputable def a14Explicit (a₁₂ ω a₁₃ a₃₄ : ℝ) : ℝ :=
  let x := xExplicit a₁₂ ω
  let d := dExplicit a₁₂ ω a₁₃ a₃₄
  Real.sqrt (x ^ 2 + d ^ 2 - 2 * x * d * phiCos ω)

/-- Definitional unfolding of `a14Explicit`. -/
theorem a14Explicit_def (a₁₂ ω a₁₃ a₃₄ : ℝ) :
    a14Explicit a₁₂ ω a₁₃ a₃₄ =
      let x := xExplicit a₁₂ ω
      let d := dExplicit a₁₂ ω a₁₃ a₃₄
      Real.sqrt (x ^ 2 + d ^ 2 - 2 * x * d * phiCos ω) := by
  unfold a14Explicit
  rfl

/-! ### Geometric helpers for interior Fermat--Torricelli points -/

private lemma dist_fermatPoint3_pos {T : Tetrahedron3}
    (hnot : fermatPoint3 T ∉ Set.range T.points) (i : Fin 4) :
    0 < dist (fermatPoint3 T) (T.points i) :=
  dist_pos.mpr fun h ↦ hnot ⟨i, h.symm⟩

private lemma abs_cos_angle_lt_one_of_not_mem_range {T : Tetrahedron3}
    (hnot : fermatPoint3 T ∉ Set.range T.points) {i j : Fin 4} (hij : i ≠ j) :
    |Real.cos (∠ (T.points i) (fermatPoint3 T) (T.points j))| < 1 := by
  set A₀ := fermatPoint3 T
  have hAi : ∀ k : Fin 4, A₀ ≠ T.points k := fun k h ↦ hnot ⟨k, h.symm⟩
  let u : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanGeometry.unitVec A₀ (T.points k)
  have hu : ∀ k : Fin 4, ‖u k‖ = 1 := fun k ↦ EuclideanGeometry.norm_unitVec (hAi k)
  have hsum : ∑ k : Fin 4, u k = 0 :=
    (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp (fermatPoint3_spec T)
  have hcos : ⟪u i, u j⟫ = Real.cos (∠ (T.points i) A₀ (T.points j)) :=
    EuclideanGeometry.inner_unitVec_eq_cos_angle (hAi i) (hAi j)
  have hnot_opp : ∀ {a b : Fin 4}, a ≠ b → u a + u b ≠ 0 := by
    intro a b hab h_opp
    have hcard_er : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
    have hcompl_card : ({a, b} : Finset (Fin 4))ᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_er]
    obtain ⟨k, l, hkl, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
    have hsum4 : u a + u b + (u k + u l) = 0 := by
      have huniv : (Finset.univ : Finset (Fin 4)) = {a, b} ∪ {a, b}ᶜ :=
        (Finset.union_compl _).symm
      rw [← hsum, huniv, Finset.sum_union disjoint_compl_right,
        Finset.sum_pair hab, hcompl_eq, Finset.sum_pair hkl]
    have hkl_opp : u k + u l = 0 := by
      calc
        u k + u l = (u a + u b + (u k + u l)) - (u a + u b) := by abel
        _ = 0 - 0 := by rw [hsum4, h_opp]
        _ = 0 := sub_zero 0
    have hka : k ≠ a := by
      intro h
      have hk_mem : k ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcompl_eq]; simp
      simp [h] at hk_mem
    have hkb : k ≠ b := by
      intro h
      have hk_mem : k ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcompl_eq]; simp
      simp [h] at hk_mem
    have hla : l ≠ a := by
      intro h
      have hl_mem : l ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcompl_eq]; simp
      simp [h] at hl_mem
    have hlb : l ≠ b := by
      intro h
      have hl_mem : l ∈ ({a, b} : Finset (Fin 4))ᶜ := by rw [hcompl_eq]; simp
      simp [h] at hl_mem
    let da := dist A₀ (T.points a)
    let db := dist A₀ (T.points b)
    let dk := dist A₀ (T.points k)
    let dl := dist A₀ (T.points l)
    have hda : 0 < da := dist_pos.mpr (hAi a)
    have hdb : 0 < db := dist_pos.mpr (hAi b)
    have hdk : 0 < dk := dist_pos.mpr (hAi k)
    have hdl : 0 < dl := dist_pos.mpr (hAi l)
    have hab_rel : da⁻¹ • (T.points a - A₀) + db⁻¹ • (T.points b - A₀) = 0 := by
      simpa only [u, EuclideanGeometry.unitVec_def, vsub_eq_sub, da, db] using h_opp
    have hkl_rel : dk⁻¹ • (T.points k - A₀) + dl⁻¹ • (T.points l - A₀) = 0 := by
      simpa only [u, EuclideanGeometry.unitVec_def, vsub_eq_sub, dk, dl] using hkl_opp
    let sa := da⁻¹ + db⁻¹
    let sk := dk⁻¹ + dl⁻¹
    have hsa : sa ≠ 0 := by positivity
    have hsk : sk ≠ 0 := by positivity
    have hA₀_ab : A₀ = (da⁻¹ / sa) • T.points a + (db⁻¹ / sa) • T.points b := by
      apply smul_right_injective _ hsa
      calc
        sa • A₀ = (da⁻¹ • T.points a + db⁻¹ • T.points b) -
            (da⁻¹ • (T.points a - A₀) + db⁻¹ • (T.points b - A₀)) := by
              simp only [sa, add_smul, smul_sub]; abel
        _ = da⁻¹ • T.points a + db⁻¹ • T.points b := by rw [hab_rel, sub_zero]
        _ = sa • ((da⁻¹ / sa) • T.points a + (db⁻¹ / sa) • T.points b) := by
              rw [smul_add, smul_smul, mul_div_cancel₀ _ hsa, smul_smul, mul_div_cancel₀ _ hsa]
    have hA₀_kl : A₀ = (dk⁻¹ / sk) • T.points k + (dl⁻¹ / sk) • T.points l := by
      apply smul_right_injective _ hsk
      calc
        sk • A₀ = (dk⁻¹ • T.points k + dl⁻¹ • T.points l) -
            (dk⁻¹ • (T.points k - A₀) + dl⁻¹ • (T.points l - A₀)) := by
              simp only [sk, add_smul, smul_sub]; abel
        _ = dk⁻¹ • T.points k + dl⁻¹ • T.points l := by rw [hkl_rel, sub_zero]
        _ = sk • ((dk⁻¹ / sk) • T.points k + (dl⁻¹ / sk) • T.points l) := by
              rw [smul_add, smul_smul, mul_div_cancel₀ _ hsk, smul_smul, mul_div_cancel₀ _ hsk]
    let w : Fin 4 → ℝ := fun m ↦
      if m = a then da⁻¹ / sa else if m = b then db⁻¹ / sa
      else if m = k then -(dk⁻¹ / sk) else -(dl⁻¹ / sk)
    have hw_sum : ∑ m : Fin 4, w m = 0 := by
      have huniv : (Finset.univ : Finset (Fin 4)) = {a, b} ∪ {a, b}ᶜ :=
        (Finset.union_compl _).symm
      rw [huniv, Finset.sum_union disjoint_compl_right, Finset.sum_pair hab,
        hcompl_eq, Finset.sum_pair hkl]
      simp only [w, ↓reduceIte, hab.symm, hka, hkb, hla, hlb, hkl.symm]
      dsimp only [sa, sk]
      field_simp [hsa, hsk]
      ring
    have hw_comb : ∑ m : Fin 4, w m • T.points m = 0 := by
      have huniv : (Finset.univ : Finset (Fin 4)) = {a, b} ∪ {a, b}ᶜ :=
        (Finset.union_compl _).symm
      rw [huniv, Finset.sum_union disjoint_compl_right, Finset.sum_pair hab,
        hcompl_eq, Finset.sum_pair hkl]
      simp only [w, ↓reduceIte, hab.symm, hka, hkb, hla, hlb, hkl.symm, neg_smul]
      calc
        (da⁻¹ / sa) • T.points a + (db⁻¹ / sa) • T.points b +
            (-((dk⁻¹ / sk) • T.points k) + -((dl⁻¹ / sk) • T.points l))
            = ((da⁻¹ / sa) • T.points a + (db⁻¹ / sa) • T.points b) -
                ((dk⁻¹ / sk) • T.points k + (dl⁻¹ / sk) • T.points l) := by abel
        _ = A₀ - A₀ := by rw [← hA₀_ab, ← hA₀_kl]
        _ = 0 := sub_self A₀
    have hw0 := Fintype.linearIndependent_iff.mp
      ((affineIndependent_iff_linearIndependent_vsub ℝ T.points a).mp T.independent)
    have hw_sub : ∑ m : Fin 4, w m • (T.points m -ᵥ T.points a) = 0 := by
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
        zero_smul, sub_zero, hw_comb]
    have hw_sub_sub : ∑ x : { x // x ≠ a }, w x • (T.points x -ᵥ T.points a) = 0 := by
      rw [← hw_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        vsub_self, smul_zero, zero_add]
      exact (Finset.sum_subtype (Finset.univ.erase a) (fun x ↦ by simp [ne_comm])
        (fun x ↦ w x • (T.points x -ᵥ T.points a))).symm
    have hwb : w b = 0 := hw0 (fun x : { x // x ≠ a } ↦ w x) hw_sub_sub ⟨b, hab.symm⟩
    simp only [w, ↓reduceIte, hab.symm] at hwb
    exact div_ne_zero (inv_ne_zero hdb.ne') hsa hwb
  have hnot_eq : u i - u j ≠ 0 := by
    intro h_eq
    have hui_uj : u i = u j := sub_eq_zero.mp h_eq
    have hcard_er : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij
    have hcompl_card : ({i, j} : Finset (Fin 4))ᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_er]
    obtain ⟨k, l, hkl, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl_card
    have hki : k ≠ i := by
      intro h
      have hk_mem : k ∈ ({i, j} : Finset (Fin 4))ᶜ := by rw [hcompl_eq]; simp
      simp [h] at hk_mem
    have hsum4 : u i + u j + (u k + u l) = 0 := by
      have huniv : (Finset.univ : Finset (Fin 4)) = {i, j} ∪ {i, j}ᶜ :=
        (Finset.union_compl _).symm
      rw [← hsum, huniv, Finset.sum_union disjoint_compl_right,
        Finset.sum_pair hij, hcompl_eq, Finset.sum_pair hkl]
    have hkl_eq : u k + u l = -((2 : ℝ) • u i) := by
      rw [two_smul]
      calc
        u k + u l = (u i + u j + (u k + u l)) - (u i + u j) := by abel
        _ = 0 - (u i + u i) := by rw [hsum4, hui_uj]
        _ = -(u i + u i) := zero_sub _
    have hsq_kl : ‖u k + u l‖ ^ 2 = 4 := by
      rw [hkl_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hu i]
      norm_num
    rw [norm_add_sq_real, hu k, hu l] at hsq_kl
    have huk_ul : u k = u l := by
      have hsub_sq : ‖u k - u l‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu k, hu l]
        linarith
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u k - u l)]))
    have huik : u i + u k = 0 := by
      have h2 : (2 : ℝ) • (u i + u k) = 0 := by
        rw [two_smul]
        calc
          (u i + u k) + (u i + u k) = (u i + u i) + (u k + u l) := by rw [huk_ul]; abel
          _ = (u i + u i) + -(u i + u i) := by rw [hkl_eq, two_smul]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact hnot_opp hki.symm huik
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hsq : ‖u i + u j‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, hu i, hu j, hcos]
      linarith
    exact hnot_opp hij (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u i + u j)]))
  · by_contra hle
    push Not at hle
    have hsq : ‖u i - u j‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu i, hu j, hcos]
      linarith
    exact hnot_eq (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u i - u j)]))

private lemma cos_angle_lt_one_and_gt_neg_one {T : Tetrahedron3}
    (hnot : fermatPoint3 T ∉ Set.range T.points) {i j : Fin 4} (hij : i ≠ j) :
    -1 < Real.cos (∠ (T.points i) (fermatPoint3 T) (T.points j)) ∧
      Real.cos (∠ (T.points i) (fermatPoint3 T) (T.points j)) < 1 :=
  abs_lt.mp (abs_cos_angle_lt_one_of_not_mem_range hnot hij)

/-! ### Theorem 4: Step-by-step and bundled explicit solutions -/

/-- **Equation (`\ref{eq7}`)**: under the equal-angle symmetry of Section 3,
$\cos \phi = (-1 - \cos \omega) / 2 < 0$. -/
theorem cos_phi_eq_phiCos (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2)) :
    Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 2)) =
        phiCos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ∧
      Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 2)) < 0 := by
  have hsum := spira_synge_one_add_cos_sum T hnot
  rw [hφ₁] at hsum
  have hcos : Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 2)) =
      phiCos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) := by
    rw [phiCos_def]
    linarith
  have ⟨hgt, _⟩ := cos_angle_lt_one_and_gt_neg_one hnot (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨hcos, ?_⟩
  rw [hcos, phiCos_def]
  linarith

/-- **Equations (`\ref{eq1}`)--(`\ref{eq6}`)**: the six law-of-cosines identities at the
Fermat--Torricelli point $A_0$. -/
theorem law_of_cosines_six_triangles (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2)) :
    let A₀ := fermatPoint3 T
    let x := dist A₀ (T.points 0)
    let y := dist A₀ (T.points 1)
    let z := dist A₀ (T.points 2)
    let d := dist A₀ (T.points 3)
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let φ := ∠ (T.points 1) A₀ (T.points 2)
    Real.cos φ = (y ^ 2 + z ^ 2 - dist (T.points 1) (T.points 2) ^ 2) / (2 * y * z) ∧
      Real.cos φ = (x ^ 2 + d ^ 2 - dist (T.points 0) (T.points 3) ^ 2) / (2 * x * d) ∧
      Real.cos φ = (x ^ 2 + z ^ 2 - dist (T.points 0) (T.points 2) ^ 2) / (2 * x * z) ∧
      Real.cos φ = (y ^ 2 + d ^ 2 - dist (T.points 1) (T.points 3) ^ 2) / (2 * y * d) ∧
      Real.cos ω = (x ^ 2 + y ^ 2 - dist (T.points 0) (T.points 1) ^ 2) / (2 * x * y) ∧
      Real.cos ω = (z ^ 2 + d ^ 2 - dist (T.points 2) (T.points 3) ^ 2) / (2 * z * d) := by
  dsimp only
  set A₀ := fermatPoint3 T
  have hx : 0 < dist A₀ (T.points 0) := dist_fermatPoint3_pos hnot 0
  have hy : 0 < dist A₀ (T.points 1) := dist_fermatPoint3_pos hnot 1
  have hz : 0 < dist A₀ (T.points 2) := dist_fermatPoint3_pos hnot 2
  have hd : 0 < dist A₀ (T.points 3) := dist_fermatPoint3_pos hnot 3
  have hlaw : ∀ i j : Fin 4, 0 < dist A₀ (T.points i) → 0 < dist A₀ (T.points j) →
      Real.cos (∠ (T.points i) A₀ (T.points j)) =
        (dist A₀ (T.points i) ^ 2 + dist A₀ (T.points j) ^ 2 -
          dist (T.points i) (T.points j) ^ 2) /
          (2 * dist A₀ (T.points i) * dist A₀ (T.points j)) := by
    intro i j hi hj
    have htri :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        (T.points i) A₀ (T.points j)
    rw [dist_comm (T.points i) A₀, dist_comm (T.points j) A₀] at htri
    have hden : 2 * dist A₀ (T.points i) * dist A₀ (T.points j) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    nlinarith [sq (dist (T.points i) (T.points j)), sq (dist A₀ (T.points i)),
      sq (dist A₀ (T.points j))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlaw 1 2 hy hz
  · rw [← hφ₂]; exact hlaw 0 3 hx hd
  · rw [← hφ₁]; exact hlaw 0 2 hx hz
  · rw [← hφ₃]; exact hlaw 1 3 hy hd
  · exact hlaw 0 1 hx hy
  · rw [← hω]; exact hlaw 2 3 hz hd

/-- **Symmetry $x = y$**: when $a_{23} = a_{13}$, subtracting (`\ref{eq1}`) from (`\ref{eq3}`)
forces $a_{01} = a_{02}$ because $\cos \phi < 0$ rules out $z > a_{23}$. -/
theorem dist_zero_eq_dist_one_of_a23_eq_a13 (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    dist (fermatPoint3 T) (T.points 0) = dist (fermatPoint3 T) (T.points 1) := by
  set A₀ := fermatPoint3 T
  have hx : 0 < dist A₀ (T.points 0) := dist_fermatPoint3_pos hnot 0
  have hy : 0 < dist A₀ (T.points 1) := dist_fermatPoint3_pos hnot 1
  have hz : 0 < dist A₀ (T.points 2) := dist_fermatPoint3_pos hnot 2
  obtain ⟨_, hcos_neg⟩ := cos_phi_eq_phiCos T hnot hφ₁
  obtain ⟨hc1, _, hc3, _, _, _⟩ := law_of_cosines_six_triangles T hnot hω hφ₁ hφ₂ hφ₃
  rw [ha23] at hc1
  have hden1 : 2 * dist A₀ (T.points 1) * dist A₀ (T.points 2) ≠ 0 := by positivity
  have hden3 : 2 * dist A₀ (T.points 0) * dist A₀ (T.points 2) ≠ 0 := by positivity
  have hmul1 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
      (2 * dist A₀ (T.points 1) * dist A₀ (T.points 2)) =
      dist A₀ (T.points 1) ^ 2 + dist A₀ (T.points 2) ^ 2 -
        dist (T.points 0) (T.points 2) ^ 2 :=
    (eq_div_iff hden1).mp hc1
  have hmul3 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
      (2 * dist A₀ (T.points 0) * dist A₀ (T.points 2)) =
      dist A₀ (T.points 0) ^ 2 + dist A₀ (T.points 2) ^ 2 -
        dist (T.points 0) (T.points 2) ^ 2 :=
    (eq_div_iff hden3).mp hc3
  have hprod : (dist A₀ (T.points 0) - dist A₀ (T.points 1)) *
      (dist A₀ (T.points 2) ^ 2 - dist (T.points 0) (T.points 2) ^ 2 -
        dist A₀ (T.points 0) * dist A₀ (T.points 1)) = 0 := by
    have hcross : dist A₀ (T.points 0) *
        (dist A₀ (T.points 1) ^ 2 + dist A₀ (T.points 2) ^ 2 -
          dist (T.points 0) (T.points 2) ^ 2) =
        dist A₀ (T.points 1) *
        (dist A₀ (T.points 0) ^ 2 + dist A₀ (T.points 2) ^ 2 -
          dist (T.points 0) (T.points 2) ^ 2) := by
      rw [← hmul1, ← hmul3]
      ring
    linarith
  have hlt_zero : dist A₀ (T.points 2) ^ 2 - dist (T.points 0) (T.points 2) ^ 2 -
      dist A₀ (T.points 0) * dist A₀ (T.points 1) < 0 := by
    have hneg1 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
        (2 * dist A₀ (T.points 1) * dist A₀ (T.points 2)) < 0 :=
      mul_neg_of_neg_of_pos hcos_neg (by positivity)
    nlinarith [sq_pos_of_pos hy, mul_pos hx hy]
  rcases mul_eq_zero.mp hprod with hxy | hbranch
  · exact sub_eq_zero.mp hxy
  · linarith

/-- **Repaired equation (`\ref{eq10fund1}`)**: $a_{01} = a_{02} = x(a_{12}, \omega)$ with
$0 < a_{12}$ and $\cos \omega < 1$. -/
theorem dist_zero_eq_xExplicit (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    dist (fermatPoint3 T) (T.points 0) =
        xExplicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ∧
      0 < dist (T.points 0) (T.points 1) ∧
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) < 1 := by
  set A₀ := fermatPoint3 T
  have hx : 0 < dist A₀ (T.points 0) := dist_fermatPoint3_pos hnot 0
  have ha12 : 0 < dist (T.points 0) (T.points 1) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  have ⟨_, hcos_lt⟩ := cos_angle_lt_one_and_gt_neg_one hnot (by decide : (0 : Fin 4) ≠ 1)
  have h1c : 0 < 1 - Real.cos (∠ (T.points 0) A₀ (T.points 1)) := sub_pos.mpr hcos_lt
  have hxy := dist_zero_eq_dist_one_of_a23_eq_a13 T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, _, _, _, hc5, _⟩ := law_of_cosines_six_triangles T hnot hω hφ₁ hφ₂ hφ₃
  rw [← hxy] at hc5
  have hden : 2 * dist A₀ (T.points 0) * dist A₀ (T.points 0) ≠ 0 := by positivity
  have hmul : Real.cos (∠ (T.points 0) A₀ (T.points 1)) *
      (2 * dist A₀ (T.points 0) * dist A₀ (T.points 0)) =
      dist A₀ (T.points 0) ^ 2 + dist A₀ (T.points 0) ^ 2 -
        dist (T.points 0) (T.points 1) ^ 2 :=
    (eq_div_iff hden).mp hc5
  have hsq_eq : (2 * dist A₀ (T.points 0) *
      Real.sqrt (1 - Real.cos (∠ (T.points 0) A₀ (T.points 1)))) ^ 2 =
      (Real.sqrt 2 * dist (T.points 0) (T.points 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1c.le, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hlin : 2 * dist A₀ (T.points 0) *
      Real.sqrt (1 - Real.cos (∠ (T.points 0) A₀ (T.points 1))) =
      Real.sqrt 2 * dist (T.points 0) (T.points 1) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
  refine ⟨?_, ha12, hcos_lt⟩
  rw [xExplicit_def, eq_div_iff (by positivity)]
  linarith

/-- **Equations (`\ref{eq11}`) and (`\ref{eq14fund2}`)**: $z = a_{03}$ satisfies the quadratic
equation $z^2 - 2 x \cos \phi \, z + x^2 - a_{13}^2 = 0$, obeys $x < a_{13}$, and equals
`zExplicit a₁₂ ω a₁₃`. -/
theorem z_quadratic_and_eq_zExplicit (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let φ := ∠ (T.points 1) A₀ (T.points 2)
    let a₁₂ := dist (T.points 0) (T.points 1)
    let a₁₃ := dist (T.points 0) (T.points 2)
    let x := xExplicit a₁₂ ω
    let z := dist A₀ (T.points 2)
    z ^ 2 - 2 * x * Real.cos φ * z + (x ^ 2 - a₁₃ ^ 2) = 0 ∧
      x < a₁₃ ∧
      z = zExplicit a₁₂ ω a₁₃ := by
  dsimp only
  set A₀ := fermatPoint3 T
  have hz : 0 < dist A₀ (T.points 2) := dist_fermatPoint3_pos hnot 2
  have ha13_pos : 0 < dist (T.points 0) (T.points 2) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  obtain ⟨hx_eq, _, _⟩ := dist_zero_eq_xExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨hcos_eq, hcos_neg⟩ := cos_phi_eq_phiCos T hnot hφ₁
  obtain ⟨_, _, hc3, _, _, _⟩ := law_of_cosines_six_triangles T hnot hω hφ₁ hφ₂ hφ₃
  rw [hx_eq] at hc3
  have hx_pos : 0 < xExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) A₀ (T.points 1)) := hx_eq ▸ dist_fermatPoint3_pos hnot 0
  have hden : 2 * xExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) A₀ (T.points 1)) * dist A₀ (T.points 2) ≠ 0 := by positivity
  have hmul : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
      (2 * xExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) * dist A₀ (T.points 2)) =
      xExplicit (dist (T.points 0) (T.points 1)) (∠ (T.points 0) A₀ (T.points 1)) ^ 2 +
        dist A₀ (T.points 2) ^ 2 - dist (T.points 0) (T.points 2) ^ 2 :=
    (eq_div_iff hden).mp hc3
  have hquad : dist A₀ (T.points 2) ^ 2 -
      2 * xExplicit (dist (T.points 0) (T.points 1)) (∠ (T.points 0) A₀ (T.points 1)) *
        Real.cos (∠ (T.points 1) A₀ (T.points 2)) * dist A₀ (T.points 2) +
      (xExplicit (dist (T.points 0) (T.points 1)) (∠ (T.points 0) A₀ (T.points 1)) ^ 2 -
        dist (T.points 0) (T.points 2) ^ 2) = 0 := by
    linarith
  have hx_lt_a13 : xExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) A₀ (T.points 1)) < dist (T.points 0) (T.points 2) := by
    have hneg : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
        (2 * xExplicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) A₀ (T.points 1)) * dist A₀ (T.points 2)) < 0 :=
      mul_neg_of_neg_of_pos hcos_neg (by positivity)
    have hsq_lt : xExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) ^ 2 < dist (T.points 0) (T.points 2) ^ 2 := by
      nlinarith [sq_pos_of_pos hz]
    nlinarith
  set x := xExplicit (dist (T.points 0) (T.points 1)) (∠ (T.points 0) A₀ (T.points 1))
  set cφ := phiCos (∠ (T.points 0) A₀ (T.points 1))
  have hcφ_neg : cφ < 0 := hcos_eq ▸ hcos_neg
  have hcos_eq' : Real.cos (∠ (T.points 1) A₀ (T.points 2)) = cφ := hcos_eq
  have hdisc_eq : (dist A₀ (T.points 2) - x * cφ) ^ 2 =
      dist (T.points 0) (T.points 2) ^ 2 - x ^ 2 * (1 - cφ ^ 2) := by
    rw [hcos_eq'] at hquad
    linear_combination hquad
  have hdiff_nonneg : 0 ≤ dist A₀ (T.points 2) - x * cφ := by
    nlinarith [mul_neg_of_pos_of_neg hx_pos hcφ_neg]
  have hsqrt : dist A₀ (T.points 2) - x * cφ =
      Real.sqrt (dist (T.points 0) (T.points 2) ^ 2 - x ^ 2 * (1 - cφ ^ 2)) := by
    rw [← hdisc_eq, Real.sqrt_sq hdiff_nonneg]
  refine ⟨hquad, hx_lt_a13, ?_⟩
  rw [zExplicit_def]
  dsimp only
  linarith

/-- **Equations (`\ref{eq15}`) and (`\ref{eq17fund3}`)**: $d = a_{04}$ satisfies the quadratic
equation $d^2 - 2 z \cos \omega \, d + z^2 - a_{34}^2 = 0$, and equals `dExplicit a₁₂ ω a₁₃ a₃₄`
if and only if the exact root-selection inequality $z \cos \omega \le d$ holds. -/
theorem d_quadratic_and_eq_dExplicit (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    dist (fermatPoint3 T) (T.points 3) ^ 2 -
        2 * zExplicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) *
          Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) *
          dist (fermatPoint3 T) (T.points 3) +
        (zExplicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) ^ 2 -
          dist (T.points 2) (T.points 3) ^ 2) = 0 ∧
      (dist (fermatPoint3 T) (T.points 3) =
          dExplicit (dist (T.points 0) (T.points 1))
            (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
            (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) ↔
        zExplicit (dist (T.points 0) (T.points 1))
            (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) *
            Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤
          dist (fermatPoint3 T) (T.points 3)) := by
  set A₀ := fermatPoint3 T
  have hd : 0 < dist A₀ (T.points 3) := dist_fermatPoint3_pos hnot 3
  obtain ⟨_, _, hz_eq⟩ := z_quadratic_and_eq_zExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, _, _, _, _, hc6⟩ := law_of_cosines_six_triangles T hnot hω hφ₁ hφ₂ hφ₃
  rw [hz_eq] at hc6
  have hz_pos : 0 < zExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) :=
    hz_eq ▸ dist_fermatPoint3_pos hnot 2
  have hden : 2 * zExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) *
      dist A₀ (T.points 3) ≠ 0 := by positivity
  have hmul : Real.cos (∠ (T.points 0) A₀ (T.points 1)) *
      (2 * zExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) *
        dist A₀ (T.points 3)) =
      zExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) ^ 2 +
        dist A₀ (T.points 3) ^ 2 - dist (T.points 2) (T.points 3) ^ 2 :=
    (eq_div_iff hden).mp hc6
  have hquad : dist A₀ (T.points 3) ^ 2 -
      2 * zExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) *
        Real.cos (∠ (T.points 0) A₀ (T.points 1)) * dist A₀ (T.points 3) +
      (zExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2)) ^ 2 -
        dist (T.points 2) (T.points 3) ^ 2) = 0 := by
    linarith
  set z := zExplicit (dist (T.points 0) (T.points 1))
    (∠ (T.points 0) A₀ (T.points 1)) (dist (T.points 0) (T.points 2))
  set ω := ∠ (T.points 0) A₀ (T.points 1)
  have hdisc_eq : (dist A₀ (T.points 3) - z * Real.cos ω) ^ 2 =
      dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2 := by
    have htrig : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    linear_combination hquad + z ^ 2 * htrig
  refine ⟨hquad, ⟨fun hd_eq ↦ ?_, fun hle ↦ ?_⟩⟩
  · rw [dExplicit_def] at hd_eq
    dsimp only at hd_eq
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2) :=
      Real.sqrt_nonneg _
    have hd_eq' : dist A₀ (T.points 3) =
        z * Real.cos ω +
          Real.sqrt (dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2) := hd_eq
    linarith
  · have hdiff_nonneg : 0 ≤ dist A₀ (T.points 3) - z * Real.cos ω := sub_nonneg.mpr hle
    have hsqrt : dist A₀ (T.points 3) - z * Real.cos ω =
        Real.sqrt (dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2) := by
      rw [← hdisc_eq, Real.sqrt_sq hdiff_nonneg]
    rw [dExplicit_def]
    dsimp only
    linarith

/-- **Negative-root companion to (`\ref{eq17fund3}`)**: in the acute regime where
$d \le z \cos \omega$, $d$ equals the minus root
$z \cos \omega - \sqrt{a_{34}^2 - z^2 \sin^2 \omega}$ of (`\ref{eq15}`). -/
theorem d_eq_minus_root_iff (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let a₁₂ := dist (T.points 0) (T.points 1)
    let a₁₃ := dist (T.points 0) (T.points 2)
    let a₃₄ := dist (T.points 2) (T.points 3)
    let z := zExplicit a₁₂ ω a₁₃
    dist A₀ (T.points 3) = z * Real.cos ω - Real.sqrt (a₃₄ ^ 2 - z ^ 2 * Real.sin ω ^ 2) ↔
      dist A₀ (T.points 3) ≤ z * Real.cos ω := by
  dsimp only
  obtain ⟨hquad, _⟩ := d_quadratic_and_eq_dExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  set A₀ := fermatPoint3 T
  set ω := ∠ (T.points 0) A₀ (T.points 1)
  set z := zExplicit (dist (T.points 0) (T.points 1)) ω (dist (T.points 0) (T.points 2))
  have hdisc_eq : (z * Real.cos ω - dist A₀ (T.points 3)) ^ 2 =
      dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2 := by
    have htrig : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    linear_combination hquad + z ^ 2 * htrig
  constructor
  · intro hd_eq
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2) :=
      Real.sqrt_nonneg _
    linarith
  · intro hle
    have hdiff_nonneg : 0 ≤ z * Real.cos ω - dist A₀ (T.points 3) := sub_nonneg.mpr hle
    have hsqrt : z * Real.cos ω - dist A₀ (T.points 3) =
        Real.sqrt (dist (T.points 2) (T.points 3) ^ 2 - z ^ 2 * Real.sin ω ^ 2) := by
      rw [← hdisc_eq, Real.sqrt_sq hdiff_nonneg]
    linarith

/-- **Equation (`\ref{eq18fund4}`)**: $a_{14} = a_{24} = \mathrm{a14Explicit}(a_{12}, \omega,
a_{13}, a_{34})$ under the sharp root-selection condition $z \cos \omega \le d$. -/
theorem a14_a24_eq_a14Explicit (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2))
    (hbranch : dist (fermatPoint3 T) (T.points 2) *
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤
      dist (fermatPoint3 T) (T.points 3)) :
    dist (T.points 0) (T.points 3) =
        a14Explicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
          (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) ∧
      dist (T.points 1) (T.points 3) =
        a14Explicit (dist (T.points 0) (T.points 1))
          (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
          (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) := by
  set A₀ := fermatPoint3 T
  have hx_pos : 0 < dist A₀ (T.points 0) := dist_fermatPoint3_pos hnot 0
  have hy_pos : 0 < dist A₀ (T.points 1) := dist_fermatPoint3_pos hnot 1
  have hd_pos : 0 < dist A₀ (T.points 3) := dist_fermatPoint3_pos hnot 3
  have hxy := dist_zero_eq_dist_one_of_a23_eq_a13 T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨hx_eq, _, _⟩ := dist_zero_eq_xExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, _, hz_eq⟩ := z_quadratic_and_eq_zExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, hd_iff⟩ := d_quadratic_and_eq_dExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  have hd_eq := hd_iff.mpr (hz_eq ▸ hbranch)
  obtain ⟨hcos_eq, _⟩ := cos_phi_eq_phiCos T hnot hφ₁
  obtain ⟨_, hc2, _, hc4, _, _⟩ := law_of_cosines_six_triangles T hnot hω hφ₁ hφ₂ hφ₃
  have hden2 : 2 * dist A₀ (T.points 0) * dist A₀ (T.points 3) ≠ 0 := by positivity
  have hden4 : 2 * dist A₀ (T.points 1) * dist A₀ (T.points 3) ≠ 0 := by positivity
  have hmul2 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
      (2 * dist A₀ (T.points 0) * dist A₀ (T.points 3)) =
      dist A₀ (T.points 0) ^ 2 + dist A₀ (T.points 3) ^ 2 -
        dist (T.points 0) (T.points 3) ^ 2 :=
    (eq_div_iff hden2).mp hc2
  have hmul4 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) *
      (2 * dist A₀ (T.points 1) * dist A₀ (T.points 3)) =
      dist A₀ (T.points 1) ^ 2 + dist A₀ (T.points 3) ^ 2 -
        dist (T.points 1) (T.points 3) ^ 2 :=
    (eq_div_iff hden4).mp hc4
  have ha14_sq : dist (T.points 0) (T.points 3) ^ 2 =
      dist A₀ (T.points 0) ^ 2 + dist A₀ (T.points 3) ^ 2 -
        2 * dist A₀ (T.points 0) * dist A₀ (T.points 3) *
          Real.cos (∠ (T.points 1) A₀ (T.points 2)) := by
    linarith
  have ha24_sq : dist (T.points 1) (T.points 3) ^ 2 = dist (T.points 0) (T.points 3) ^ 2 := by
    rw [← hxy] at hmul4
    linarith
  have ha14_eq : dist (T.points 0) (T.points 3) =
      a14Explicit (dist (T.points 0) (T.points 1)) (∠ (T.points 0) A₀ (T.points 1))
        (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) := by
    rw [a14Explicit_def]
    dsimp only
    rw [← hx_eq, ← hd_eq, ← hcos_eq, ← ha14_sq, Real.sqrt_sq dist_nonneg]
  refine ⟨ha14_eq, ?_⟩
  have ha24_eq : dist (T.points 1) (T.points 3) = dist (T.points 0) (T.points 3) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ha24_sq
  exact ha24_eq.trans ha14_eq

/-- **Theorem 4**: bundled explicit closed-form solution for the
Fermat--Torricelli radii $x = y$, $z$, $d$ and the edges $a_{14} = a_{24}$ when
$a_{23} = a_{13}$ under the sharp root-selection inequality $z \cos \omega \le d$. -/
theorem explicit_solution_theorem (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2))
    (hbranch : dist (fermatPoint3 T) (T.points 2) *
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤
      dist (fermatPoint3 T) (T.points 3)) :
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let a₁₂ := dist (T.points 0) (T.points 1)
    let a₁₃ := dist (T.points 0) (T.points 2)
    let a₃₄ := dist (T.points 2) (T.points 3)
    dist A₀ (T.points 0) = xExplicit a₁₂ ω ∧
      dist A₀ (T.points 1) = xExplicit a₁₂ ω ∧
      dist A₀ (T.points 2) = zExplicit a₁₂ ω a₁₃ ∧
      dist A₀ (T.points 3) = dExplicit a₁₂ ω a₁₃ a₃₄ ∧
      dist (T.points 0) (T.points 3) = a14Explicit a₁₂ ω a₁₃ a₃₄ ∧
      dist (T.points 1) (T.points 3) = a14Explicit a₁₂ ω a₁₃ a₃₄ := by
  dsimp only
  have hxy := dist_zero_eq_dist_one_of_a23_eq_a13 T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨hx_eq, _, _⟩ := dist_zero_eq_xExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, _, hz_eq⟩ := z_quadratic_and_eq_zExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, hd_iff⟩ := d_quadratic_and_eq_dExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  have hd_eq := hd_iff.mpr (hz_eq ▸ hbranch)
  obtain ⟨ha14_eq, ha24_eq⟩ := a14_a24_eq_a14Explicit T hnot hω hφ₁ hφ₂ hφ₃ ha23 hbranch
  exact ⟨hx_eq, hxy.symm.trans hx_eq, hz_eq, hd_eq, ha14_eq, ha24_eq⟩

end Papers.arxiv_2405_08004
