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

public import Papers.arxiv_2410_03388.UnitCubeFaces

/-!
# Origin-Containing Faces and Cube/Face Boundaries (Section 1.3–1.4)

This module formalizes Subsections 1.3–1.4 of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Origin-containing faces $P^0_{\bm{\alpha}} = P^k \cap E_{\bm{\alpha}}$, shift vectors
   $\bm{\alpha}^0$, translation formulas $P_{\bm{\alpha}} = \bm{\alpha}^0 + P^0_{\bm{\alpha}}$
   and $P_{-\bm{\alpha}} = \bm{\alpha}^0 - \bm{\alpha} + P^0_{\bm{\alpha}}$, and intersections
   $P^0_{\bm{\alpha}+\bm{\beta}} = P^0_{\bm{\alpha}} \cap P^0_{\bm{\beta}}$.
2. Boundary formulas (2)–(4) for $\partial P^k$, $\partial P_{\bm{\alpha}}$, and
   $\partial P^0_{\bm{\alpha}}$.
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

/-! ### Subsection 1.3: Faces Containing the Origin -/

@[simp] lemma faceShiftInt_neg {k : ℕ} (α : FaceCode k) :
    faceShiftInt (-α) = faceShiftInt α - α.val := by
  ext i
  change max ((-α).val i) 0 = max (α.val i) 0 - α.val i
  rcases α.prop i with h | h | h <;> simp [h]

@[simp] lemma faceShift_neg {k : ℕ} (α : FaceCode k) :
    faceShift (-α) = faceShift α - α.toVec := by
  ext i
  rw [faceShift_apply, PiLp.sub_apply, faceShift_apply, FaceCode.toVec_apply, FaceCode.neg_val]
  rcases α.prop i with h | h | h <;> simp [h]

@[simp] lemma faceShift_zero {k : ℕ} : faceShift (0 : FaceCode k) = 0 := by
  ext i
  simp

theorem faceCube_eq_faceShift_add_faceOriginCube {k : ℕ} (α : FaceCode k) :
    faceCube α = (· + faceShift α) '' faceOriginCube α := by
  ext x
  simp only [mem_image, mem_faceCube_iff, mem_faceOriginCube_iff, mem_unitCube_iff]
  constructor
  · rintro ⟨hxP, hxα⟩
    refine ⟨x - faceShift α, ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, sub_add_cancel x _⟩
    · rcases α.prop i with ha | ha | ha
      · have hx0 := (hxα i).2 ha
        simp [ha, hx0]
      · simp [ha, (hxP i).1, (hxP i).2]
      · have hx1 := (hxα i).1 ha
        simp [ha, hx1]
    · rcases α.prop i with ha | ha | ha
      · have hx0 := (hxα i).2 ha
        simp [ha, hx0]
      · exact absurd ha hi
      · have hx1 := (hxα i).1 ha
        simp [ha, hx1]
  · rintro ⟨y, ⟨hyP, hyE⟩, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
    · rcases α.prop i with ha | ha | ha
      · have hy0 := hyE i (by simp [ha])
        simp [ha, hy0]
      · simp [ha, (hyP i).1, (hyP i).2]
      · have hy0 := hyE i (by simp [ha])
        simp [ha, hy0]
    · have hy0 := hyE i (by simp [ha])
      simp [ha, hy0]
    · have hy0 := hyE i (by simp [ha])
      simp [ha, hy0]

theorem faceCube_neg_eq_shift_add_faceOriginCube {k : ℕ} (α : FaceCode k) :
    faceCube (-α) = (· + (faceShift α - α.toVec)) '' faceOriginCube α := by
  have h0 : faceOriginCube (-α) = faceOriginCube α := by
    ext x
    simp [mem_faceOriginCube_iff]
  rw [faceCube_eq_faceShift_add_faceOriginCube (-α), faceShift_neg, h0]

theorem zero_mem_faceOriginCube {k : ℕ} (α : FaceCode k) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ faceOriginCube α :=
  mem_faceOriginCube_iff.mpr ⟨mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ rfl⟩

lemma faceShift_addOfCompl {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    faceShift (α.addOfCompl h) = faceShift α + faceShift β := by
  ext i
  rcases FaceCode.compl_iff.mp h i with ha | hb
  · simp [ha]
  · simp [hb]

theorem faceOriginCube_addOfCompl {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    faceOriginCube (α.addOfCompl h) = faceOriginCube α ∩ faceOriginCube β := by
  ext x
  simp only [mem_inter_iff, mem_faceOriginCube_iff, FaceCode.addOfCompl_val]
  constructor
  · rintro ⟨hxP, hxE⟩
    refine ⟨⟨hxP, fun i ha ↦ ?_⟩, ⟨hxP, fun i hb ↦ ?_⟩⟩
    · have hb : β.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_left ha
      exact hxE i (by simp [hb, ha])
    · have ha : α.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_right hb
      exact hxE i (by simp [ha, hb])
  · rintro ⟨⟨hxP, hxα⟩, ⟨_, hxβ⟩⟩
    refine ⟨hxP, fun i hsum ↦ ?_⟩
    rcases FaceCode.compl_iff.mp h i with ha | hb
    · simp only [ha, zero_add] at hsum
      exact hxβ i hsum
    · simp only [hb, add_zero] at hsum
      exact hxα i hsum

theorem faceCube_inter_sub_shifts_eq_faceOriginCube {k : ℕ} {α β : FaceCode k}
    (h : α.compl β) :
    (· - (faceShift α + faceShift β)) '' (faceCube α ∩ faceCube β) =
      faceOriginCube (α.addOfCompl h) := by
  rw [← faceCube_addOfCompl h, faceCube_eq_faceShift_add_faceOriginCube, faceShift_addOfCompl]
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨x + (faceShift α + faceShift β), ⟨x, hx, rfl⟩, by simp⟩

theorem faceOriginCube_eq_singleton_zero_of_faceIdx_empty {k : ℕ} {α : FaceCode k}
    (hJ : faceIdx α = ∅) :
    faceOriginCube α = {0} := by
  ext x
  simp only [mem_singleton_iff, mem_faceOriginCube_iff]
  constructor
  · rintro ⟨_, hxE⟩
    ext i
    have ha : α.val i ≠ 0 := fun h0 ↦
      Finset.notMem_empty i (hJ ▸ mem_faceIdx_iff.mpr h0)
    exact hxE i ha
  · rintro rfl
    exact mem_faceOriginCube_iff.mp (zero_mem_faceOriginCube α)

/-! ### Subsection 1.4: Boundary of the Unit Cube $P^k$ and Its Faces (Equations (2)–(4)) -/

private lemma norm_single_one_euc {k : ℕ} (i : Fin k) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [EuclideanSpace.single, PiLp.single_apply]

theorem isClosed_unitCube (k : ℕ) : IsClosed (unitCube k) := by
  have h : unitCube k = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹'
      Icc (0 : ℝ) 1 := by
    ext x; simp [mem_unitCube_iff]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem interior_unitCube (k : ℕ) :
    interior (unitCube k) = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, x i ∈ Ioo (0 : ℝ) 1} := by
  have h : unitCube k = ⋂ i : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹'
      Icc (0 : ℝ) 1 := by
    ext x; simp [mem_unitCube_iff]
  rw [h, interior_iInter_of_finite]
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  have hopen : IsOpen ((fun y : EuclideanSpace ℝ (Fin k) ↦ y i) ⁻¹' Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  constructor
  · intro hx
    have hx' : x ∈ interior ((fun y : EuclideanSpace ℝ (Fin k) ↦ y i) ⁻¹' Icc (0 : ℝ) 1) := hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx'
    obtain ⟨r, hr, hball⟩ := hx'
    have hplus : x + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_single_one_euc, mul_one]
      linarith
    have hminus : x - (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_single_one_euc, mul_one]
      linarith
    have hp := hball hplus
    have hm := hball hminus
    simp only [mem_preimage, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one, mem_Icc] at hp hm
    exact ⟨by linarith [hm.1], by linarith [hp.2]⟩
  · intro hx
    exact interior_mono (preimage_mono Ioo_subset_Icc_self) (by rwa [hopen.interior_eq])

/-- Equation (2): $\partial P^k = \bigcup_{\bm{\alpha} \in A_k \setminus \{0\}} P_{\bm{\alpha}}$. -/
theorem frontier_unitCube_eq (k : ℕ) :
    frontier (unitCube k) = ⋃ α ∈ (Finset.univ.erase (0 : FaceCode k)), faceCube α := by
  rw [(isClosed_unitCube k).frontier_eq, interior_unitCube]
  ext x
  simp only [mem_sdiff, mem_unitCube_iff, mem_ofPred_eq, not_forall, mem_iUnion,
    Finset.mem_erase, Finset.mem_univ, and_true, exists_prop, mem_faceCube_iff]
  constructor
  · rintro ⟨hxP, i, hi⟩
    have hxi := hxP i
    have hbd : x i = 0 ∨ x i = 1 := by
      rcases lt_or_eq_of_le hxi.1 with hgt | h0
      · rcases lt_or_eq_of_le hxi.2 with hlt | h1
        · exact absurd ⟨hgt, hlt⟩ hi
        · exact Or.inr h1
      · exact Or.inl h0.symm
    let α : FaceCode k :=
      { val j := if j = i then (if x i = 1 then 1 else -1) else 0
        prop j := by
          by_cases hj : j = i
          · by_cases hx1 : x i = 1 <;> simp [hj, hx1]
          · simp [hj] }
    have hα_ne : α ≠ 0 := by
      intro h0
      have hi0 := congr_arg (fun δ : FaceCode k ↦ δ.val i) h0
      by_cases hx1 : x i = 1 <;> simp [α, hx1] at hi0
    refine ⟨α, hα_ne, hxP, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
    · by_cases hji : j = i
      · subst hji
        by_cases hx1 : x j = 1
        · exact hx1
        · simp [α, hx1] at hj
      · simp [α, hji] at hj
    · by_cases hji : j = i
      · subst hji
        rcases hbd with h0 | h1
        · exact h0
        · simp [α, h1] at hj
      · simp [α, hji] at hj
  · rintro ⟨α, hα_ne, hxP, hxα⟩
    refine ⟨hxP, ?_⟩
    have hex : ∃ i : Fin k, α.val i ≠ 0 := by
      by_contra hnone
      apply hα_ne
      ext i
      push Not at hnone
      exact hnone i
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun hIoo ↦ ?_⟩
    rcases α.prop i with ha | ha | ha
    · have := (hxα i).2 ha
      linarith [hIoo.1]
    · exact hi ha
    · have := (hxα i).1 ha
      linarith [hIoo.2]

/-- Relative boundary of an origin face $P^0_{\bm{\alpha}}$ inside $E_{\bm{\alpha}}$, viewed as a
subset of $\mathbb{R}^k$. -/
def faceOriginBoundary {k : ℕ} (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  Subtype.val '' frontier
    ((fun y : faceSubspace α ↦ (y : EuclideanSpace ℝ (Fin k))) ⁻¹' faceOriginCube α)

/-- Relative boundary of a face $P_{\bm{\alpha}}$ inside its affine hull $\bm{\alpha}^0 +
E_{\bm{\alpha}}$. -/
def faceBoundary {k : ℕ} (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  (· + faceShift α) '' faceOriginBoundary α

theorem mem_faceOriginBoundary_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ faceOriginBoundary α ↔
      x ∈ faceOriginCube α ∧ ∃ i ∈ faceIdx α, x i = 0 ∨ x i = 1 := by
  let S : Set (faceSubspace α) :=
    (fun y : faceSubspace α ↦ (y : EuclideanSpace ℝ (Fin k))) ⁻¹' faceOriginCube α
  have hS_closed : IsClosed S := by
    have hsub : S = ⋂ i : Fin k,
        (fun y : faceSubspace α ↦ (y : EuclideanSpace ℝ (Fin k)) i) ⁻¹' Icc (0 : ℝ) 1 := by
      ext ⟨y, hy⟩
      simp only [S, mem_preimage, mem_faceOriginCube_iff, mem_unitCube_iff, mem_iInter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_faceSubspace_iff.mp hy⟩⟩
    rw [hsub]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  have hS_int : interior S =
      {y : faceSubspace α | ∀ i ∈ faceIdx α, (y : EuclideanSpace ℝ (Fin k)) i ∈ Ioo (0 : ℝ) 1} := by
    ext ⟨y, hy⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    constructor
    · rintro ⟨r, hr, hball⟩ i hi
      have hai : α.val i = 0 := mem_faceIdx_iff.mp hi
      have he_mem : EuclideanSpace.single i (1 : ℝ) ∈ faceSubspace α := by
        rw [mem_faceSubspace_iff]
        intro j hj
        have hji : j ≠ i := fun h ↦ hj (h ▸ hai)
        simp [EuclideanSpace.single, hji]
      let eSub : faceSubspace α := ⟨EuclideanSpace.single i (1 : ℝ), he_mem⟩
      have hplus : ⟨y, hy⟩ + (r / 2) • eSub ∈ Metric.ball (⟨y, hy⟩ : faceSubspace α) r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        simp only [Submodule.coe_add, Submodule.coe_smul, add_sub_cancel_left, norm_smul, eSub]
        rw [Real.norm_of_nonneg (by positivity), norm_single_one_euc, mul_one]
        linarith
      have hminus : ⟨y, hy⟩ - (r / 2) • eSub ∈ Metric.ball (⟨y, hy⟩ : faceSubspace α) r := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        simp only [Submodule.coe_sub, Submodule.coe_smul, sub_sub_cancel_left, norm_neg, norm_smul,
          eSub]
        rw [Real.norm_of_nonneg (by positivity), norm_single_one_euc, mul_one]
        linarith
      have hp := mem_unitCube_iff.mp (mem_faceOriginCube_iff.mp (hball hplus)).1 i
      have hm := mem_unitCube_iff.mp (mem_faceOriginCube_iff.mp (hball hminus)).1 i
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eSub, EuclideanSpace.single,
        PiLp.single_apply, ↓reduceIte, mul_one, mem_Icc] at hp hm
      exact ⟨by linarith [hm.1], by linarith [hp.2]⟩
    · intro hyIoo
      have hopen_sub : IsOpen ({z : faceSubspace α |
          ∀ i ∈ faceIdx α, (z : EuclideanSpace ℝ (Fin k)) i ∈ Ioo (0 : ℝ) 1}) := by
        have : {z : faceSubspace α |
            ∀ i ∈ faceIdx α, (z : EuclideanSpace ℝ (Fin k)) i ∈ Ioo (0 : ℝ) 1} =
            ⋂ i ∈ faceIdx α,
              (fun z : faceSubspace α ↦ (z : EuclideanSpace ℝ (Fin k)) i) ⁻¹' Ioo (0 : ℝ) 1 := by
          ext z; simp
        rw [this]
        refine isOpen_biInter_finset fun i _ ↦ isOpen_Ioo.preimage
          ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_sub ⟨y, hy⟩ hyIoo
      refine ⟨r, hr, fun z hz ↦ ?_⟩
      have hzIoo := hball hz
      refine mem_faceOriginCube_iff.mpr ⟨mem_unitCube_iff.mpr fun i ↦ ?_,
        mem_faceSubspace_iff.mp z.2⟩
      by_cases hi : α.val i = 0
      · exact Ioo_subset_Icc_self (hzIoo i (mem_faceIdx_iff.mpr hi))
      · rw [mem_faceSubspace_iff.mp z.2 i hi]
        exact ⟨le_rfl, zero_le_one⟩
  rw [faceOriginBoundary, hS_closed.frontier_eq, hS_int]
  simp only [mem_image, mem_sdiff, mem_ofPred_eq, not_forall, Subtype.exists]
  constructor
  · rintro ⟨y, hyE, ⟨hyα, i, hi, hnot⟩, rfl⟩
    refine ⟨hyα, i, hi, ?_⟩
    have hyi := mem_unitCube_iff.mp (mem_faceOriginCube_iff.mp hyα).1 i
    rcases lt_or_eq_of_le hyi.1 with hgt | h0
    · rcases lt_or_eq_of_le hyi.2 with hlt | h1
      · exact absurd ⟨hgt, hlt⟩ hnot
      · exact Or.inr h1
    · exact Or.inl h0.symm
  · rintro ⟨hxα, i, hi, hbd⟩
    have hxE : x ∈ faceSubspace α :=
      mem_faceSubspace_iff.mpr (mem_faceOriginCube_iff.mp hxα).2
    refine ⟨x, hxE, ⟨hxα, i, hi, fun hIoo ↦ ?_⟩, rfl⟩
    rcases hbd with h0 | h1
    · linarith [hIoo.1]
    · linarith [hIoo.2]

/-- Equation (3) (second equality):
$\partial P_{\bm{\alpha}} = \bigcup_{\bm{\gamma} \in A_{\bm{\alpha}} \setminus \{0\}}
P_{\bm{\alpha}+\bm{\gamma}}$. -/
theorem faceBoundary_eq_biUnion_compl {k : ℕ} (α : FaceCode k) :
    faceBoundary α =
      ⋃ (γ ∈ α.compSet.erase 0),
        if h : α.compl γ then faceCube (α.addOfCompl h) else ∅ := by
  ext x
  simp only [faceBoundary, mem_image, mem_faceOriginBoundary_iff, mem_iUnion, Finset.mem_erase,
    FaceCode.mem_compSet_iff, exists_prop]
  constructor
  · rintro ⟨y, ⟨hy0, i, hi, hbd⟩, rfl⟩
    have hai : α.val i = 0 := mem_faceIdx_iff.mp hi
    let γ : FaceCode k :=
      { val j := if j = i then (if y i = 1 then 1 else -1) else 0
        prop j := by
          by_cases hj : j = i
          · by_cases hy1 : y i = 1 <;> simp [hj, hy1]
          · simp [hj] }
    have hγ_ne : γ ≠ 0 := by
      intro h0
      have hi0 := congr_arg (fun δ : FaceCode k ↦ δ.val i) h0
      by_cases hy1 : y i = 1 <;> simp [γ, hy1] at hi0
    have hcompl : α.compl γ := by
      rw [FaceCode.compl_iff]
      intro j
      by_cases hj : j = i
      · exact Or.inl (hj ▸ hai)
      · exact Or.inr (by simp [γ, hj])
    refine ⟨γ, ⟨hγ_ne, hcompl⟩, ?_⟩
    rw [dite_eq_left hcompl, faceCube_addOfCompl hcompl]
    refine ⟨?_, ?_⟩
    · rw [faceCube_eq_faceShift_add_faceOriginCube]
      exact ⟨y, hy0, rfl⟩
    · refine mem_faceCube_iff.mpr ⟨mem_unitCube_iff.mpr fun j ↦ ?_, fun j ↦ ⟨fun h ↦ ?_,
        fun h ↦ ?_⟩⟩
      · have hyj := mem_unitCube_iff.mp (mem_faceOriginCube_iff.mp hy0).1 j
        rcases α.prop j with haj | haj | haj
        · simp [haj, (mem_faceOriginCube_iff.mp hy0).2 j (by simp [haj])]
        · simp [haj, hyj.1, hyj.2]
        · simp [haj, (mem_faceOriginCube_iff.mp hy0).2 j (by simp [haj])]
      · by_cases hji : j = i
        · subst hji
          by_cases hy1 : y j = 1
          · simp [hai, hy1]
          · simp [γ, hy1] at h
        · simp [γ, hji] at h
      · by_cases hji : j = i
        · subst hji
          rcases hbd with h0 | h1
          · simp [hai, h0]
          · simp [γ, h1] at h
        · simp [γ, hji] at h
  · rintro ⟨γ, ⟨hγ_ne, hcompl⟩, hx⟩
    rw [dite_eq_left hcompl, faceCube_addOfCompl hcompl] at hx
    rcases hx with ⟨hxα, hxγ⟩
    rw [faceCube_eq_faceShift_add_faceOriginCube] at hxα
    rcases hxα with ⟨y, hy0, rfl⟩
    refine ⟨y, ⟨hy0, ?_⟩, rfl⟩
    have hex : ∃ i : Fin k, γ.val i ≠ 0 := by
      by_contra hnone
      apply hγ_ne
      ext i
      push Not at hnone
      exact hnone i
    obtain ⟨i, hi⟩ := hex
    have hai : α.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_right hi
    refine ⟨i, mem_faceIdx_iff.mpr hai, ?_⟩
    rcases γ.prop i with hg | hg | hg
    · have h1 := ((mem_faceCube_iff.mp hxγ).2 i).2 hg
      simp only [PiLp.add_apply, faceShift_apply, hai, max_self, Int.cast_zero, add_zero] at h1
      exact Or.inl h1
    · exact absurd hg hi
    · have h1 := ((mem_faceCube_iff.mp hxγ).2 i).1 hg
      simp only [PiLp.add_apply, faceShift_apply, hai, max_self, Int.cast_zero, add_zero] at h1
      exact Or.inr h1

/-- Equation (3) (first equality):
$\partial P_{\bm{\alpha}} = \bigcup_{\bm{\beta} \sqsupset \bm{\alpha}} P_{\bm{\beta}}$. -/
theorem faceBoundary_eq_biUnion_gt {k : ℕ} (α : FaceCode k) :
    faceBoundary α = ⋃ (β : FaceCode k) (_ : α ≤ β ∧ α ≠ β), faceCube β := by
  rw [faceBoundary_eq_biUnion_compl]
  ext x
  simp only [mem_iUnion, Finset.mem_erase, FaceCode.mem_compSet_iff, exists_prop]
  constructor
  · rintro ⟨γ, ⟨hγ_ne, hcompl⟩, hx⟩
    rw [dite_eq_left hcompl] at hx
    exact ⟨α.addOfCompl hcompl, FaceCode.addOfCompl_strict_le hcompl hγ_ne, hx⟩
  · rintro ⟨β, ⟨hle, hne⟩, hx⟩
    obtain ⟨γ, hcompl, hγ_ne, rfl⟩ := FaceCode.exists_addOfCompl_of_strict_le hle hne
    exact ⟨γ, ⟨hγ_ne, hcompl⟩, by rw [dite_eq_left hcompl]; exact hx⟩

/-- Equation (4):
$\partial P^0_{\bm{\alpha}} = \bigcup_{\bm{\beta} \in A_{\bm{\alpha}} \setminus \{0\}}
(P^0_{\bm{\alpha}+\bm{\beta}} + \bm{\beta}^0)$. -/
theorem faceOriginBoundary_eq_biUnion_compl {k : ℕ} (α : FaceCode k) :
    faceOriginBoundary α =
      ⋃ (β ∈ α.compSet.erase 0),
        if h : α.compl β then (· + faceShift β) '' faceOriginCube (α.addOfCompl h) else ∅ := by
  have heq := faceBoundary_eq_biUnion_compl α
  ext y
  have hy : y ∈ faceOriginBoundary α ↔ y + faceShift α ∈ faceBoundary α := by
    simp only [faceBoundary, mem_image]
    exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ (add_right_cancel hzx) ▸ hz⟩
  rw [hy, heq]
  simp only [mem_iUnion, Finset.mem_erase, FaceCode.mem_compSet_iff, exists_prop]
  refine exists_congr fun β ↦ and_congr_right fun hβ ↦ ?_
  have hcompl := hβ.2
  rw [dite_eq_left hcompl, dite_eq_left hcompl, faceCube_eq_faceShift_add_faceOriginCube,
    faceShift_addOfCompl hcompl]
  simp only [mem_image]
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨z, hz, ?_⟩
    have : z + (faceShift α + faceShift β) = (z + faceShift β) + faceShift α := by abel
    exact add_right_cancel (b := faceShift α) (by rw [← this, hzx])
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by abel⟩

end

end Papers.arxiv_2410_03388
