module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.ProjectionsSections

/-!
# Face Intersections, Cube Boundaries, and $p$-th Refinements (Section 2.2–2.3)

This module formalizes Subsections 2.2–2.3 of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Theorem `bma0`: fractal-cube representation of face intersections
   $K_{\bm{\alpha}} = K \cap P_{\bm{\alpha}}$ and projected faces $K^0_{\bm{\alpha}}$, plus
   complementary faces $K_{\bm{\alpha}+\bm{\beta}}$ and cube-boundary formulas (5) (together with a
   counterexample showing topological `frontier K` differs from cube-boundary intersection).
2. $p$-th refinement $D^{(p)}$ and Lemma `Dap`: $(D^{(p)})_{\bm{\alpha}} = (D_{\bm{\alpha}})^{(p)}$.
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

private lemma faceProjInt_eq {k : ℕ} (α : FaceCode k) (d : Fin k → ℤ) (i : Fin k) :
    faceProjInt α d i = if α.val i = 0 then d i else 0 := rfl

private lemma faceCompProjInt_eq' {k : ℕ} (α : FaceCode k) (d : Fin k → ℤ) (i : Fin k) :
    faceCompProjInt α d i = if α.val i = 0 then 0 else d i := rfl

private lemma faceShiftInt_eq {k : ℕ} (α : FaceCode k) (i : Fin k) :
    faceShiftInt α i = max (α.val i) 0 := rfl

private lemma refinementWordDigit_eq {k n p : ℕ} (w : Fin p → Fin k → ℤ) (i : Fin k) :
    refinementWordDigit n p w i = ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i := by
  change (∑ j : Fin p, ((n : ℤ) ^ (p - 1 - j.1)) • w j) i = _
  simp [Finset.sum_apply]

/-! ### Subsection 2.2: $\bm{\alpha}$-Sections Corresponding to Cube Faces (Theorem `bma0`) -/

/-- Face digit set $D_{\bm{\alpha}} = D \cap (n - 1) P_{\bm{\alpha}}$. -/
def faceDigitSet {k : ℕ} (n : ℕ) (α : FaceCode k) (D : Finset (Fin k → ℤ)) :
    Finset (Fin k → ℤ) :=
  by
    classical
    exact D.filter fun d ↦
      ∀ i : Fin k, (α.val i = 1 → d i = (n : ℤ) - 1) ∧ (α.val i = -1 → d i = 0)

@[simp] lemma mem_faceDigitSet_iff {k n : ℕ} {α : FaceCode k} {D : Finset (Fin k → ℤ)}
    {d : Fin k → ℤ} :
    d ∈ faceDigitSet n α D ↔
      d ∈ D ∧ ∀ i : Fin k, (α.val i = 1 → d i = (n : ℤ) - 1) ∧ (α.val i = -1 → d i = 0) := by
  classical
  simp [faceDigitSet]

lemma mem_faceDigitSet_iff_mem_smul_faceCube {k n : ℕ} (hn : 2 ≤ n) {α : FaceCode k}
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) {d : Fin k → ℤ} :
    d ∈ faceDigitSet n α D ↔
      d ∈ D ∧ toEuc d ∈ (fun x : EuclideanSpace ℝ (Fin k) ↦ ((n : ℝ) - 1) • x) '' faceCube α := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  rw [mem_faceDigitSet_iff]
  refine and_congr_right fun hdD ↦ ?_
  constructor
  · intro hdα
    refine ⟨((n : ℝ) - 1)⁻¹ • toEuc d, mem_faceCube_iff.mpr ⟨fixedPoint_mem_unitCube hn
      (isDigitSet_iff.mp hD d hdD), fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩, ?_⟩
    · have hdi : d i = (n : ℤ) - 1 := (hdα i).1 ha
      simp only [PiLp.smul_apply, toEuc_apply, smul_eq_mul, hdi]
      have hcast : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; rfl
      rw [hcast, inv_mul_cancel₀ hn1.ne']
    · have hdi : d i = 0 := (hdα i).2 ha
      simp [hdi]
    · simp [smul_smul, mul_inv_cancel₀ hn1.ne']
  · rintro ⟨x, hxα, hx_eq⟩ i
    have hxi := congr_arg (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) hx_eq
    simp only [PiLp.smul_apply, smul_eq_mul, toEuc_apply] at hxi
    constructor
    · intro ha
      have h1 : x i = 1 := ((mem_faceCube_iff.mp hxα).2 i).1 ha
      rw [h1, mul_one] at hxi
      have : (d i : ℝ) = ((n : ℤ) - 1 : ℤ) := by push_cast; exact hxi.symm
      exact Int.cast_injective this
    · intro ha
      have h0 : x i = 0 := ((mem_faceCube_iff.mp hxα).2 i).2 ha
      rw [h0, mul_zero] at hxi
      have : (d i : ℝ) = (0 : ℤ) := by push_cast; exact hxi.symm
      exact Int.cast_injective this

/-- Projected face digit set $D^0_{\bm{\alpha}} = D_{\bm{\alpha}} - (n-1)\bm{\alpha}^0 =
\mathrm{pr}_{\bm{\alpha}}(D_{\bm{\alpha}})$. -/
def faceOriginDigitSet {k : ℕ} (n : ℕ) (α : FaceCode k) (D : Finset (Fin k → ℤ)) :
    Finset (Fin k → ℤ) :=
  (faceDigitSet n α D).image (fun d ↦ d - ((n : ℤ) - 1) • faceShiftInt α)

lemma faceOriginDigitSet_eq_faceProjInt_image {k n : ℕ} (α : FaceCode k)
    (D : Finset (Fin k → ℤ)) :
    faceOriginDigitSet n α D = (faceDigitSet n α D).image (faceProjInt α) := by
  ext d'
  simp only [faceOriginDigitSet, Finset.mem_image]
  refine exists_congr fun d ↦ and_congr_right fun hd ↦ ?_
  have hdα := (mem_faceDigitSet_iff.mp hd).2
  suffices h : d - ((n : ℤ) - 1) • faceShiftInt α = faceProjInt α d by rw [h]
  ext i
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, faceShiftInt_eq, faceProjInt_eq]
  rcases α.prop i with ha | ha | ha
  · simp [ha, (hdα i).2 ha]
  · simp [ha]
  · simp [ha, (hdα i).1 ha]

lemma faceDigitSet_eq_sectionDigitSet {k n : ℕ} (α : FaceCode k) (D : Finset (Fin k → ℤ)) :
    faceDigitSet n α D = sectionDigitSet α D (((n : ℤ) - 1) • faceShiftInt α) := by
  ext d
  simp only [mem_faceDigitSet_iff, mem_sectionDigitSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hdα
    ext i
    rw [faceCompProjInt_eq', Pi.smul_apply, smul_eq_mul, faceShiftInt_eq]
    rcases α.prop i with ha | ha | ha
    · simp [ha, (hdα i).2 ha]
    · simp [ha]
    · simp [ha, (hdα i).1 ha]
  · intro hproj i
    have hcoord := congr_fun hproj i
    rw [faceCompProjInt_eq', Pi.smul_apply, smul_eq_mul, faceShiftInt_eq] at hcoord
    constructor
    · intro ha
      simp only [ha, one_ne_zero, ↓reduceIte] at hcoord
      rw [show max (1 : ℤ) 0 = 1 from rfl, mul_one] at hcoord
      exact hcoord
    · intro ha
      simp only [ha, show (-1 : ℤ) ≠ 0 from by decide, ↓reduceIte] at hcoord
      rw [show max (-1 : ℤ) 0 = 0 from rfl, mul_zero] at hcoord
      exact hcoord

private lemma shift_fractalCube_faceDigitSet {k n : ℕ} (hn : 2 ≤ n) (α : FaceCode k)
    (D : Finset (Fin k → ℤ)) :
    (· - faceShift α) '' fractalCube n (faceDigitSet n α D) =
      fractalCube n (faceOriginDigitSet n α D) := by
  by_cases hne : (faceDigitSet n α D).Nonempty
  · have hcomp : IsCompact ((· - faceShift α) '' fractalCube n (faceDigitSet n α D)) :=
      (isCompact_fractalCube _).image (continuous_id.sub continuous_const)
    have hne' : (faceOriginDigitSet n α D).Nonempty →
        ((· - faceShift α) '' fractalCube n (faceDigitSet n α D)).Nonempty :=
      fun _ ↦ ((fractalCube_nonempty_iff hn).mpr hne).image _
    refine eq_fractalCube_of_isCompact_fixed hn hcomp hne' ?_
    conv_lhs => rw [fractalCube_eq_biUnion hn (faceDigitSet n α D)]
    ext y
    simp only [mem_image, mem_iUnion, exists_prop, faceOriginDigitSet, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨d, hd, z, hz, rfl⟩, rfl⟩
      refine ⟨d - ((n : ℤ) - 1) • faceShiftInt α, ⟨d, hd, rfl⟩, z - faceShift α,
        ⟨z, hz, rfl⟩, ?_⟩
      ext i
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [digitSim_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, faceShift_apply, faceShiftInt_eq]
      push_cast
      field_simp
      ring
    · rintro ⟨_, ⟨d, hd, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨digitSim n d z, ⟨d, hd, z, hz, rfl⟩, ?_⟩
      ext i
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [digitSim_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, faceShift_apply, faceShiftInt_eq]
      push_cast
      field_simp
      ring
  · have hempty : faceDigitSet n α D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty, faceOriginDigitSet, fractalCube_empty]

/-- Theorem 4 (`bma0`): For each face $P_{\bm{\alpha}}$, $K_{\bm{\alpha}} = K \cap P_{\bm{\alpha}}$
is a fractal cube with digit set $D_{\bm{\alpha}} = D \cap (n-1)P_{\bm{\alpha}}$, and its
translate $K^0_{\bm{\alpha}} = K_{\bm{\alpha}} - \bm{\alpha}^0$ (which equals
$\mathrm{pr}_{\bm{\alpha}}(K_{\bm{\alpha}})$) is a fractal cube with digit set
$D^0_{\bm{\alpha}} = D_{\bm{\alpha}} - (n-1)\bm{\alpha}^0 =
\mathrm{pr}_{\bm{\alpha}}(D_{\bm{\alpha}})$. -/
theorem fractalCube_inter_faceCube {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (α : FaceCode k) :
    fractalCube n D ∩ faceCube α = fractalCube n (faceDigitSet n α D) ∧
      (· - faceShift α) '' (fractalCube n D ∩ faceCube α) =
        fractalCube n (faceOriginDigitSet n α D) ∧
      faceProj α '' (fractalCube n D ∩ faceCube α) =
        fractalCube n (faceOriginDigitSet n α D) := by
  let δ : Fin k → ℤ := ((n : ℤ) - 1) • faceShiftInt α
  have hσ_eq : ((n : ℝ) - 1)⁻¹ • toEuc δ = faceShift α := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    ext i
    simp only [δ, PiLp.smul_apply, toEuc_apply, Pi.smul_apply, smul_eq_mul, faceShift_apply,
      faceShiftInt_eq]
    push_cast
    rw [inv_mul_cancel_left₀ hn1]
  have hmain : fractalCube n D ∩ faceCube α = fractalCube n (faceDigitSet n α D) := by
    by_cases hne : (faceDigitSet n α D).Nonempty
    · have hδ : δ ∈ D.image (faceCompProjInt α) := by
        rcases hne with ⟨d, hd⟩
        rw [faceDigitSet_eq_sectionDigitSet, mem_sectionDigitSet_iff] at hd
        exact Finset.mem_image.mpr ⟨d, hd.1, hd.2⟩
      have hsec := (section_eq_fractalCube hn hD α hδ).2
      rw [hσ_eq, ← faceCube_eq_faceShift_add_faceOriginCube α,
        ← faceDigitSet_eq_sectionDigitSet α D] at hsec
      rwa [inter_comm]
    · have hempty : faceDigitSet n α D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, fractalCube_empty]
      by_contra hne_int
      have hne_set : (fractalCube n D ∩ faceCube α).Nonempty :=
        nonempty_iff_ne_empty.mpr hne_int
      rcases hne_set with ⟨x, hxK, hxα⟩
      have hxK1 : x ∈ (digitOp n D)^[1] (unitCube k) := by
        rw [fractalCube_eq_iInter_digitOp hn hD] at hxK
        exact mem_iInter.mp hxK 1
      simp only [Function.iterate_one, digitOp_apply, mem_iUnion, mem_image, exists_prop] at hxK1
      rcases hxK1 with ⟨d, hdD, y, hyP, rfl⟩
      have hd_mem : d ∈ faceDigitSet n α D := by
        rw [mem_faceDigitSet_iff]
        refine ⟨hdD, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
        · have hx1 : digitSim n d y i = 1 := ((mem_faceCube_iff.mp hxα).2 i).1 ha
          have hyi := mem_unitCube_iff.mp hyP i
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
            smul_eq_mul] at hx1
          have hsum : y i + (d i : ℝ) = (n : ℝ) := by
            have := congr_arg ((n : ℝ) * ·) hx1
            rw [mul_inv_cancel_left₀ hn0.ne', mul_one] at this
            exact this
          have hdi1 : (n : ℝ) - 1 ≤ (d i : ℝ) := by linarith [hyi.2]
          have hdi2 : (d i : ℝ) ≤ (n : ℝ) - 1 := by
            exact_mod_cast Int.le_sub_one_of_lt (isDigitSet_iff.mp hD d hdD i).2
          have : (d i : ℝ) = ((n : ℤ) - 1 : ℤ) := by push_cast; linarith
          exact Int.cast_injective this
        · have hx0 : digitSim n d y i = 0 := ((mem_faceCube_iff.mp hxα).2 i).2 ha
          have hyi := mem_unitCube_iff.mp hyP i
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
            smul_eq_mul] at hx0
          have hsum : y i + (d i : ℝ) = 0 := by
            have := congr_arg ((n : ℝ) * ·) hx0
            rw [mul_inv_cancel_left₀ hn0.ne', mul_zero] at this
            exact this
          have hdi1 : (d i : ℝ) ≤ 0 := by linarith [hyi.1]
          have hdi2 : (0 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast (isDigitSet_iff.mp hD d hdD i).1
          have : (d i : ℝ) = (0 : ℤ) := by push_cast; linarith
          exact Int.cast_injective this
      rw [hempty] at hd_mem
      exact Finset.notMem_empty d hd_mem
  have hproj_eq : faceProj α '' (fractalCube n D ∩ faceCube α) =
      (· - faceShift α) '' (fractalCube n D ∩ faceCube α) := by
    refine image_congr fun x hx ↦ ?_
    rw [faceCube_eq_faceShift_add_faceOriginCube] at hx
    rcases hx.2 with ⟨y, hy0, rfl⟩
    have hyE : y ∈ faceSubspace α :=
      mem_faceSubspace_iff.mpr (mem_faceOriginCube_iff.mp hy0).2
    ext i
    by_cases hi : α.val i = 0
    · simp [hi]
    · simp [hi, mem_faceSubspace_iff.mp hyE i hi]
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain]; exact shift_fractalCube_faceDigitSet hn α D
  · rw [hproj_eq, hmain]; exact shift_fractalCube_faceDigitSet hn α D

theorem fractalCube_inter_faceCube_addOfCompl {k n : ℕ}
    (D : Finset (Fin k → ℤ)) {α β : FaceCode k} (h : α.compl β) :
    (fractalCube n D ∩ faceCube α) ∩ (fractalCube n D ∩ faceCube β) =
      fractalCube n D ∩ faceCube (α.addOfCompl h) ∧
      faceDigitSet n (α.addOfCompl h) D = faceDigitSet n α D ∩ faceDigitSet n β D := by
  constructor
  · rw [faceCube_addOfCompl h]
    ext x
    simp only [mem_inter_iff]
    tauto
  · ext d
    simp only [Finset.mem_inter, mem_faceDigitSet_iff]
    constructor
    · rintro ⟨hdD, hdab⟩
      refine ⟨⟨hdD, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩,
              ⟨hdD, fun i ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩⟩⟩
      · have hb : β.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_left (by simp [ha])
        exact (hdab i).1 (by simp [FaceCode.addOfCompl_val, ha, hb])
      · have hb : β.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_left (by simp [ha])
        exact (hdab i).2 (by simp [FaceCode.addOfCompl_val, ha, hb])
      · have ha : α.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_right (by simp [hb])
        exact (hdab i).1 (by simp [FaceCode.addOfCompl_val, ha, hb])
      · have ha : α.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_right (by simp [hb])
        exact (hdab i).2 (by simp [FaceCode.addOfCompl_val, ha, hb])
    · rintro ⟨⟨hdD, hdα⟩, ⟨_, hdβ⟩⟩
      refine ⟨hdD, fun i ↦ ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩⟩
      · simp only [FaceCode.addOfCompl_val] at hsum
        rcases FaceCode.compl_iff.mp h i with ha | hb
        · simp only [ha, zero_add] at hsum
          exact (hdβ i).1 hsum
        · simp only [hb, add_zero] at hsum
          exact (hdα i).1 hsum
      · simp only [FaceCode.addOfCompl_val] at hsum
        rcases FaceCode.compl_iff.mp h i with ha | hb
        · simp only [ha, zero_add] at hsum
          exact (hdβ i).2 hsum
        · simp only [hb, add_zero] at hsum
          exact (hdα i).2 hsum

/-- Equation (5) (cube-boundary version):
$K \cap \partial P^k = \bigcup_{\bm{\alpha} \in A_k \setminus \{0\}} K_{\bm{\alpha}}$,
$K_{\bm{\alpha}} \cap \partial P_{\bm{\alpha}} =
\bigcup_{\bm{\beta} \in A_{\bm{\alpha}} \setminus \{0\}} K_{\bm{\alpha}+\bm{\beta}}$, and
$K^0_{\bm{\alpha}} \cap \partial P^0_{\bm{\alpha}} =
\bigcup_{\bm{\beta} \in A_{\bm{\alpha}} \setminus \{0\}}
(K^0_{\bm{\alpha}+\bm{\beta}} + \bm{\beta}^0)$. -/
theorem fractalCube_cubeBoundary_eqs {k n : ℕ} (α : FaceCode k)
    (D : Finset (Fin k → ℤ)) :
    (fractalCube n D ∩ frontier (unitCube k) =
      ⋃ β ∈ (Finset.univ.erase (0 : FaceCode k)), fractalCube n D ∩ faceCube β) ∧
    ((fractalCube n D ∩ faceCube α) ∩ faceBoundary α =
      ⋃ β ∈ α.compSet.erase 0,
        if h : α.compl β then fractalCube n D ∩ faceCube (α.addOfCompl h) else ∅) ∧
    (((· - faceShift α) '' (fractalCube n D ∩ faceCube α)) ∩ faceOriginBoundary α =
      ⋃ β ∈ α.compSet.erase 0,
        if h : α.compl β then
          (· + faceShift β) '' ((· - faceShift (α.addOfCompl h)) ''
            (fractalCube n D ∩ faceCube (α.addOfCompl h)))
        else ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [frontier_unitCube_eq k, inter_iUnion₂]
  · rw [faceBoundary_eq_biUnion_compl α, inter_iUnion₂]
    refine iUnion₂_congr fun β hβ ↦ ?_
    have hcompl := (Finset.mem_erase.mp hβ).2 |> FaceCode.mem_compSet_iff.mp
    rw [dite_eq_left hcompl, dite_eq_left hcompl, faceCube_addOfCompl hcompl]
    ext x
    simp only [mem_inter_iff]
    tauto
  · rw [faceOriginBoundary_eq_biUnion_compl α, inter_iUnion₂]
    refine iUnion₂_congr fun β hβ ↦ ?_
    have hcompl := (Finset.mem_erase.mp hβ).2 |> FaceCode.mem_compSet_iff.mp
    rw [dite_eq_left hcompl, dite_eq_left hcompl]
    ext y
    simp only [mem_inter_iff, mem_image, mem_faceOriginCube_iff]
    constructor
    · rintro ⟨⟨x, ⟨hxK, hxα⟩, hxy⟩, ⟨z, hz, hzy⟩⟩
      have hzx : x = z + faceShift (α.addOfCompl hcompl) := by
        calc x = y + faceShift α := eq_add_of_sub_eq hxy
          _ = (z + faceShift β) + faceShift α := by rw [hzy]
          _ = z + (faceShift α + faceShift β) := by abel
          _ = z + faceShift (α.addOfCompl hcompl) := by rw [faceShift_addOfCompl hcompl]
      have hxβ : x ∈ faceCube (α.addOfCompl hcompl) := by
        rw [hzx, faceCube_eq_faceShift_add_faceOriginCube]
        exact ⟨z, mem_faceOriginCube_iff.mpr hz, rfl⟩
      refine ⟨z, ⟨x, ⟨hxK, hxβ⟩, ?_⟩, hzy⟩
      rw [hzx, add_sub_cancel_right]
    · rintro ⟨z, ⟨x, ⟨hxK, hxab⟩, hxz⟩, rfl⟩
      have hxαβ : x ∈ faceCube α ∩ faceCube β := (faceCube_addOfCompl hcompl) ▸ hxab
      have hz0 : z ∈ faceOriginCube (α.addOfCompl hcompl) := by
        rw [← faceCube_inter_sub_shifts_eq_faceOriginCube hcompl]
        refine ⟨x, hxαβ, ?_⟩
        rw [← hxz, faceShift_addOfCompl hcompl]
      refine ⟨⟨x, ⟨hxK, hxαβ.1⟩, ?_⟩, ⟨z, mem_faceOriginCube_iff.mp hz0, rfl⟩⟩
      rw [← hxz, faceShift_addOfCompl hcompl]
      abel

/-- Counterexample showing `eq:kpk` (`230823.tex:332`) applies to cube boundary
`K ∩ frontier (unitCube k)`, NOT topological `frontier K`: for the middle-thirds Cantor set
(`k = 1, n = 3, D = {0, 2}`), `1/3 ∈ frontier K` yet `1/3 ∉ K_{-1} ∪ K_1`. -/
theorem eq5_topological_frontier_counterexample :
    ∃ (k n : ℕ) (_ : 2 ≤ n) (D : Finset (Fin k → ℤ)) (_ : IsDigitSet n D),
      fractalCube n D ∩ frontier (unitCube k) ≠ frontier (fractalCube n D) := by
  let d₀ : Fin 1 → ℤ := fun _ ↦ 0
  let d₂ : Fin 1 → ℤ := fun _ ↦ 2
  let D : Finset (Fin 1 → ℤ) := {d₀, d₂}
  have hn : 2 ≤ 3 := by omega
  have hD : IsDigitSet 3 D := by
    rw [isDigitSet_iff]
    intro d hd i
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> dsimp only [d₀, d₂] <;> omega
  refine ⟨1, 3, hn, D, hD, ?_⟩
  let p : EuclideanSpace ℝ (Fin 1) := digitSim 3 d₂ 0
  have hp_mem : p ∈ fractalCube 3 D := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ fractalCube 3 D := by
      have hd0 : ∀ i : Fin 1, 0 ≤ d₀ i ∧ d₀ i < (3 : ℤ) := isDigitSet_iff.mp hD d₀ (by simp [D])
      have hfix := (fixedPoint_mem_fractalCube_iff hn hD hd0).mpr (by simp [D])
      have h0eq : (((3 : ℕ) : ℝ) - 1)⁻¹ • toEuc d₀ = 0 := by ext i; simp [d₀]
      rwa [h0eq] at hfix
    have hp_eq : fractalCube 3 D = ⋃ d ∈ D, digitSim 3 d '' fractalCube 3 D :=
      fractalCube_eq_biUnion hn D
    rw [hp_eq]
    exact mem_iUnion₂.mpr ⟨d₂, by simp [D], 0, h0_mem, rfl⟩
  have hp_not_bd : p ∉ fractalCube 3 D ∩ frontier (unitCube 1) := by
    rintro ⟨_, hfp⟩
    rw [(isClosed_unitCube 1).frontier_eq, interior_unitCube] at hfp
    apply hfp.2
    intro i
    fin_cases i
    simp only [p, digitSim_apply, zero_add, PiLp.smul_apply, toEuc_apply, d₂, Int.cast_ofNat,
      Nat.cast_ofNat, smul_eq_mul, mem_Ioo]
    norm_num
  have hp_frontier : p ∈ frontier (fractalCube 3 D) := by
    rw [(isCompact_fractalCube D).isClosed.frontier_eq]
    refine ⟨hp_mem, fun hp_int ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
    obtain ⟨r, hr, hball⟩ := hp_int
    have h_not_mem : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) →
        x ∉ fractalCube 3 D := by
      intro x hxIoo hxK
      rw [fractalCube_eq_biUnion hn D] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨d, hd, y, hyK, rfl⟩
      have hyP := mem_unitCube_iff.mp (fractalCube_subset_unitCube hn hD hyK) 0
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, d₀, Int.cast_zero,
          add_zero, Nat.cast_ofNat, smul_eq_mul, mem_Ioo] at hxIoo
        linarith [hyP.2]
      · simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, d₂,
          Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul, mem_Ioo] at hxIoo
        linarith [hyP.1]
    let ε := min (r / 2) (1 / 6 : ℝ)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 / 3 : ℝ) - ε)
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hcoord : ∀ i : Fin 1, ‖(q - p) i‖ ^ 2 = ε ^ 2 := by
        intro i
        fin_cases i
        simp only [q, p, digitSim_apply, zero_add, PiLp.sub_apply, PiLp.smul_apply, toEuc_apply,
          d₂, Int.cast_ofNat, Nat.cast_ofNat, smul_eq_mul]
        rw [show ((2 / 3 : ℝ) - ε) - (3 : ℝ)⁻¹ * 2 = -ε by ring, norm_neg,
          Real.norm_of_nonneg hε.le]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [hcoord 0, Real.sqrt_sq hε.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hq_Ioo : q 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
      simp only [q, mem_Ioo]
      constructor <;> linarith [min_le_right (r / 2) (1 / 6 : ℝ)]
    exact h_not_mem q hq_Ioo (hball hq_ball)
  intro heq
  rw [heq] at hp_not_bd
  exact hp_not_bd hp_frontier

/-! ### Subsection 2.3: $p$-th Refinement and Lemma `Dap` -/

private lemma geom_sum_sub_one {n p : ℕ} (hp : 1 ≤ p) :
    ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) = (n : ℤ) ^ p - 1 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Nat.add_sub_cancel, Fin.val_succ]
    rcases eq_or_lt_of_le (Nat.zero_le p) with h0 | hp_pos
    · subst h0; simp
    · have hsub : ∀ j : Fin p, p - (j.1 + 1) = p - 1 - j.1 := fun j ↦ by omega
      have hrest : ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - (j.1 + 1)) = (n : ℤ) ^ p - 1 := by
        calc ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - (j.1 + 1))
            = ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsub j]
          _ = (n : ℤ) ^ p - 1 := ih hp_pos
      rw [hrest, pow_succ']
      ring

lemma digitWordMap_ofFn {k n p : ℕ} (w : Fin p → Fin k → ℤ)
    (x : EuclideanSpace ℝ (Fin k)) :
    digitWordMap n (List.ofFn w) x =
      digitSim (n ^ p) (refinementWordDigit n p w) x := by
  induction p generalizing x with
  | zero =>
    ext i
    rw [List.ofFn_zero, digitWordMap_nil, id_eq, digitSim_apply, PiLp.smul_apply, PiLp.add_apply,
      toEuc_apply, refinementWordDigit_eq]
    simp
  | succ p ih =>
    rw [List.ofFn_succ, digitWordMap_cons, Function.comp_apply,
      ih (fun j ↦ w j.succ)]
    ext i
    simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, refinementWordDigit_eq]
    simp only [smul_eq_mul, Fin.sum_univ_succ, Fin.val_zero, tsub_zero, Nat.add_sub_cancel,
      Fin.val_succ, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hpow : ∀ j : Fin p, p - (j.1 + 1) = p - 1 - j.1 := fun j ↦ by omega
    have hsum : ∑ j : Fin p, (n : ℝ) ^ (p - (j.1 + 1)) * (w j.succ i : ℝ) =
        ∑ j : Fin p, (n : ℝ) ^ (p - 1 - j.1) * (w j.succ i : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow j]
    rw [hsum]
    push_cast
    by_cases hn0 : (n : ℝ) = 0
    · simp [hn0]
    · rw [pow_succ']
      field_simp
      ring

theorem isDigitSet_refinementDigitSet {k n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) :
    IsDigitSet (n ^ p) (refinementDigitSet n p D) := by
  rw [isDigitSet_iff]
  intro d hd i
  obtain ⟨w, hw, rfl⟩ := mem_refinementDigitSet_iff.mp hd
  rw [refinementWordDigit_eq]
  have hnonneg : 0 ≤ ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg (by omega) _) (isDigitSet_iff.mp hD (w j) (hw j) i).1
  have hle : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i ≤ (n : ℤ) ^ p - 1 := by
    have hstep : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i ≤
        ∑ j : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : w j i ≤ (n : ℤ) - 1 := Int.le_sub_one_of_lt (isDigitSet_iff.mp hD (w j) (hw j) i).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by omega) _)
    linarith [geom_sum_sub_one (n := n) hp]
  exact ⟨hnonneg, by push_cast; omega⟩

theorem fractalCube_refinement {k n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (D : Finset (Fin k → ℤ)) :
    fractalCube (n ^ p) (refinementDigitSet n p D) = fractalCube n D := by
  have hnp : 2 ≤ n ^ p := by
    calc 2 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ p := Nat.pow_le_pow_right (by omega) hp
  by_cases hD : D.Nonempty
  · have hK_fixed : (digitOp n D)^[p] (fractalCube n D) = fractalCube n D := by
      clear hp hnp
      induction p with
      | zero => rfl
      | succ p ih => rw [Function.iterate_succ_apply', ih, digitOp_fractalCube hn D]
    refine (eq_fractalCube_of_isCompact_fixed hnp (isCompact_fractalCube D) (fun _ ↦
      (fractalCube_nonempty_iff hn).mpr hD) ?_).symm
    conv_lhs => rw [← hK_fixed, digitOp_iterate_eq_biUnion_wordMap]
    ext x
    simp only [mem_iUnion, mem_image, exists_prop, mem_refinementDigitSet_iff]
    constructor
    · rintro ⟨w, ⟨hwlen, hwD⟩, y, hyK, rfl⟩
      subst hwlen
      let f : Fin w.length → Fin k → ℤ := fun j ↦ w.get j
      have hf : List.ofFn f = w := List.ofFn_get w
      refine ⟨refinementWordDigit n w.length f, ⟨f, fun j ↦ hwD (w.get j) (List.get_mem _ _),
        rfl⟩, y, hyK, ?_⟩
      rw [← digitWordMap_ofFn f y, hf]
    · rintro ⟨_, ⟨f, hf, rfl⟩, y, hyK, rfl⟩
      refine ⟨List.ofFn f, ⟨List.length_ofFn, fun d hd ↦ ?_⟩, y, hyK, digitWordMap_ofFn f y⟩
      rcases List.mem_ofFn.mp hd with ⟨j, rfl⟩
      exact hf j
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst hDe
    have hre : refinementDigitSet n p (∅ : Finset (Fin k → ℤ)) = ∅ := by
      ext d
      simp only [Finset.notMem_empty, iff_false]
      intro hd
      obtain ⟨w, hw, _⟩ := mem_refinementDigitSet_iff.mp hd
      have j0 : Fin p := ⟨0, hp⟩
      exact Finset.notMem_empty (w j0) (hw j0)
    rw [hre, fractalCube_empty, fractalCube_empty]

/-- Lemma 5 (`Dap`): For every $\bm{\alpha} \in A_k$ and $p \ge 1$, the face digit set of the
$p$-th refinement satisfies $(D^{(p)})_{\bm{\alpha}} = (D_{\bm{\alpha}})^{(p)}$. -/
theorem faceDigitSet_refinementDigitSet {k n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) (α : FaceCode k) :
    faceDigitSet (n ^ p) α (refinementDigitSet n p D) =
      refinementDigitSet n p (faceDigitSet n α D) := by
  ext d
  simp only [mem_faceDigitSet_iff, mem_refinementDigitSet_iff]
  constructor
  · rintro ⟨⟨w, hwD, rfl⟩, hbd⟩
    refine ⟨w, fun j ↦ ?_, rfl⟩
    refine ⟨hwD j, fun i ↦ ?_⟩
    have hdi := hbd i
    have hpow_pos : ∀ j' : Fin p, (0 : ℤ) < (n : ℤ) ^ (p - 1 - j'.1) := fun j' ↦
      pow_pos (by omega) _
    have hgeom : ∑ j' : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j'.1) = (n : ℤ) ^ p - 1 :=
      geom_sum_sub_one hp
    constructor
    · intro ha
      have hsum := hdi.1 ha
      rw [refinementWordDigit_eq, Nat.cast_pow] at hsum
      have hterm_le : ∀ j' : Fin p, (n : ℤ) ^ (p - 1 - j'.1) * w j' i ≤
          ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j'.1) := by
        intro j'
        have hwle : w j' i ≤ (n : ℤ) - 1 :=
          Int.le_sub_one_of_lt (isDigitSet_iff.mp hD (w j') (hwD j') i).2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hwle (hpow_pos j').le
      by_contra hne
      have hlt : w j i < (n : ℤ) - 1 :=
        lt_of_le_of_ne (Int.le_sub_one_of_lt (isDigitSet_iff.mp hD (w j) (hwD j) i).2) hne
      have hstrict : (n : ℤ) ^ (p - 1 - j.1) * w j i <
          ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j.1) := by
        rw [mul_comm]
        exact mul_lt_mul_of_pos_right hlt (hpow_pos j)
      have hsum_lt : ∑ j' : Fin p, (n : ℤ) ^ (p - 1 - j'.1) * w j' i <
          ∑ j' : Fin p, ((n : ℤ) - 1) * (n : ℤ) ^ (p - 1 - j'.1) :=
        Finset.sum_lt_sum (fun j' _ ↦ hterm_le j') ⟨j, Finset.mem_univ j, hstrict⟩
      linarith
    · intro ha
      have hsum := hdi.2 ha
      rw [refinementWordDigit_eq] at hsum
      have hterm_nonneg : ∀ j' : Fin p, 0 ≤ (n : ℤ) ^ (p - 1 - j'.1) * w j' i := fun j' ↦
        mul_nonneg (hpow_pos j').le (isDigitSet_iff.mp hD (w j') (hwD j') i).1
      have hterm_zero : (n : ℤ) ^ (p - 1 - j.1) * w j i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nonneg j').mp hsum j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm_zero).resolve_left (hpow_pos j).ne'
  · rintro ⟨w, hwDα, rfl⟩
    have hwD : ∀ j : Fin p, w j ∈ D := fun j ↦ (hwDα j).1
    refine ⟨⟨w, hwD, rfl⟩, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
    · rw [refinementWordDigit_eq, Nat.cast_pow]
      have hgeom : ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * ((n : ℤ) - 1) = (n : ℤ) ^ p - 1 := by
        simpa [mul_comm] using geom_sum_sub_one (n := n) hp
      calc ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * w j i
          = ∑ j : Fin p, (n : ℤ) ^ (p - 1 - j.1) * ((n : ℤ) - 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [((hwDα j).2 i).1 ha]
        _ = (n : ℤ) ^ p - 1 := hgeom
    · rw [refinementWordDigit_eq]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [((hwDα j).2 i).2 ha, mul_zero]

end

end Papers.arxiv_2410_03388
