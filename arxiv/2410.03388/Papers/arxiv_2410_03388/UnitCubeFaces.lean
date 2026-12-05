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

public import Papers.arxiv_2410_03388.Defs

/-!
# Unit $k$-Cube, Faces, Subspaces, and Partial Order (Section 1.1–1.2)

This module formalizes Subsections 1.1–1.2 of Tetenov and Drozdov (`arXiv:2410.03388`):
1. Opposite faces $P_{-\bm{\alpha}} + \bm{\alpha} = P_{\bm{\alpha}}$ and
   $P^k \cap (P^k + \bm{\alpha}) = P_{\bm{\alpha}}$.
2. Orthogonal complementary subspaces $E_{\bm{\alpha}}$ and $E'_{\bm{\alpha}}$, dimensions
   $k - |\bm{\alpha}|$ and $|\bm{\alpha}|$, projections $\mathrm{pr}_{\bm{\alpha}}$ and
   $\mathrm{pr}'_{\bm{\alpha}}$, and invariance under fixed zero-index set $J_{\bm{\alpha}}$.
3. The face partial order $\bm{\alpha} \sqsubseteq \bm{\beta}$, complementarity
   $\bm{\alpha} \perp \bm{\beta}$, intersections
   $P_{\bm{\alpha}+\bm{\beta}} = P_{\bm{\alpha}} \cap P_{\bm{\beta}}$, and maximality.
-/

open Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2410_03388

public section

/-! ### Subsection 1.1: The Family of Faces of the Unit Cube -/

/-- The face center $c_{\bm{\alpha}} = c + \bm{\alpha}/2$. -/
noncomputable def faceCenter {k : ℕ} (α : FaceCode k) : EuclideanSpace ℝ (Fin k) :=
  cubeCenter k + (1 / 2 : ℝ) • α.toVec

@[simp] lemma faceCenter_apply {k : ℕ} (α : FaceCode k) (i : Fin k) :
    faceCenter α i = 1 / 2 + (α.val i : ℝ) / 2 := by
  simp [faceCenter, div_eq_inv_mul, mul_comm]

theorem faceCenter_mem_faceCube {k : ℕ} (α : FaceCode k) : faceCenter α ∈ faceCube α := by
  refine mem_faceCube_iff.mpr ⟨mem_unitCube_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases α.prop i with h | h | h <;> simp [h] <;> norm_num
  · constructor <;> intro h <;> simp [h] <;> norm_num

theorem faceCube_nonempty {k : ℕ} (α : FaceCode k) : (faceCube α).Nonempty :=
  ⟨faceCenter α, faceCenter_mem_faceCube α⟩

theorem faceCube_zero {k : ℕ} : faceCube (0 : FaceCode k) = unitCube k := by
  ext x
  simp

theorem faceCube_symm_about_faceCenter {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ faceCube α) :
    (2 : ℝ) • faceCenter α - x ∈ faceCube α := by
  rcases mem_faceCube_iff.mp hx with ⟨hxP, hxα⟩
  refine mem_faceCube_iff.mpr ⟨mem_unitCube_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · have hxi := mem_unitCube_iff.mp hxP i
    rcases α.prop i with h | h | h
    · have h0 := (hxα i).2 h
      simp [h, h0]; norm_num
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, faceCenter_apply, h, Int.cast_zero,
        zero_div, add_zero, mem_Icc]
      constructor <;> linarith [hxi.1, hxi.2]
    · have h1 := (hxα i).1 h
      simp [h, h1]; norm_num
  · constructor
    · intro h
      have h1 := (hxα i).1 h
      simp [h, h1]; norm_num
    · intro h
      have h0 := (hxα i).2 h
      simp [h, h0]; norm_num

theorem faceCube_neg_add {k : ℕ} (α : FaceCode k) :
    (· + α.toVec) '' faceCube (-α) = faceCube α := by
  ext x
  simp only [mem_image, mem_faceCube_iff, mem_unitCube_iff]
  constructor
  · rintro ⟨y, ⟨hyP, hyα⟩, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · have hyi := hyP i
      rcases α.prop i with ha | ha | ha
      · have hy1 := (hyα i).1 (by simp [ha])
        simp [ha, hy1]
      · simp [ha, hyi.1, hyi.2]
      · have hy0 := (hyα i).2 (by simp [ha])
        simp [ha, hy0]
    · have hy0 := (hyα i).2 (by simp [h])
      simp [h, hy0]
    · have hy1 := (hyα i).1 (by simp [h])
      simp [h, hy1]
  · rintro ⟨hxP, hxα⟩
    refine ⟨x - α.toVec, ⟨fun i ↦ ?_, fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, sub_add_cancel x _⟩
    · have hxi := hxP i
      rcases α.prop i with ha | ha | ha
      · have hx0 := (hxα i).2 ha
        simp [ha, hx0]
      · simp [ha, hxi.1, hxi.2]
      · have hx1 := (hxα i).1 ha
        simp [ha, hx1]
    · have ha : α.val i = -1 := by
        have h' : -α.val i = 1 := h
        omega
      have hx0 := (hxα i).2 ha
      simp [ha, hx0]
    · have ha : α.val i = 1 := by
        have h' : -α.val i = -1 := h
        omega
      have hx1 := (hxα i).1 ha
      simp [ha, hx1]

theorem unitCube_inter_add_eq_faceCube {k : ℕ} (α : FaceCode k) :
    unitCube k ∩ ((· + α.toVec) '' unitCube k) = faceCube α := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_unitCube_iff, mem_faceCube_iff]
  constructor
  · rintro ⟨hxP, y, hyP, rfl⟩
    refine ⟨hxP, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
    · have hy0 := (hyP i).1
      have hx1 := (hxP i).2
      simp only [PiLp.add_apply, FaceCode.toVec_apply, ha, Int.cast_one] at hx1 ⊢
      linarith
    · have hy1 := (hyP i).2
      have hx0 := (hxP i).1
      simp only [PiLp.add_apply, FaceCode.toVec_apply, ha, Int.cast_neg, Int.cast_one] at hx0 ⊢
      linarith
  · rintro ⟨hxP, hxα⟩
    refine ⟨hxP, x - α.toVec, fun i ↦ ?_, sub_add_cancel x _⟩
    have hxi := hxP i
    rcases α.prop i with ha | ha | ha
    · have hx0 := (hxα i).2 ha
      simp [ha, hx0]
    · simp [ha, hxi.1, hxi.2]
    · have hx1 := (hxα i).1 ha
      simp [ha, hx1]

theorem faceCube_inj {k : ℕ} {α β : FaceCode k} (h : faceCube α = faceCube β) : α = β := by
  have hmem : faceCenter α ∈ faceCube β := h ▸ faceCenter_mem_faceCube α
  have hmem' : faceCenter β ∈ faceCube α := h.symm ▸ faceCenter_mem_faceCube β
  ext i
  have hα := (mem_faceCube_iff.mp hmem').2 i
  have hβ := (mem_faceCube_iff.mp hmem).2 i
  rcases α.prop i with ha | ha | ha <;> rcases β.prop i with hb | hb | hb
  · rw [ha, hb]
  · have h1 := hα.2 ha; simp only [faceCenter_apply, hb] at h1; norm_num at h1
  · have h1 := hα.2 ha; simp only [faceCenter_apply, hb] at h1; norm_num at h1
  · have h1 := hβ.2 hb; simp only [faceCenter_apply, ha] at h1; norm_num at h1
  · rw [ha, hb]
  · have h1 := hβ.1 hb; simp only [faceCenter_apply, ha] at h1; norm_num at h1
  · have h1 := hα.1 ha; simp only [faceCenter_apply, hb] at h1; norm_num at h1
  · have h1 := hα.1 ha; simp only [faceCenter_apply, hb] at h1; norm_num at h1
  · rw [ha, hb]

@[simp] lemma faceCube_eq_iff {k : ℕ} {α β : FaceCode k} : faceCube α = faceCube β ↔ α = β :=
  ⟨faceCube_inj, congrArg faceCube⟩

/-! ### Subsection 1.2: Relations Between Faces, Subspaces, and Partial Order -/

theorem faceSubspace_orthogonal {k : ℕ} (α : FaceCode k) {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ faceSubspace α) (hy : y ∈ faceCompSubspace α) :
    ⟪x, y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : α.val i = 0
  · simp [mem_faceCompSubspace_iff.mp hy i hi]
  · simp [mem_faceSubspace_iff.mp hx i hi]

theorem faceCompSubspace_eq_orthogonal {k : ℕ} (α : FaceCode k) :
    faceCompSubspace α = (faceSubspace α)ᗮ := by
  ext y
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hy x hx
    exact faceSubspace_orthogonal α hx hy
  · intro hy
    refine mem_faceCompSubspace_iff.mpr fun i hi ↦ ?_
    have hei : EuclideanSpace.single i (1 : ℝ) ∈ faceSubspace α := by
      refine mem_faceSubspace_iff.mpr fun j hj ↦ ?_
      have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [EuclideanSpace.single, hij]
    have h0 := hy (EuclideanSpace.single i (1 : ℝ)) hei
    rw [PiLp.inner_apply] at h0
    simpa [EuclideanSpace.single, PiLp.single_apply] using h0

theorem faceProj_mem_faceSubspace {k : ℕ} (α : FaceCode k) (x : EuclideanSpace ℝ (Fin k)) :
    faceProj α x ∈ faceSubspace α := by
  rw [mem_faceSubspace_iff]
  intro i hi
  simp [hi]

theorem faceCompProj_mem_faceCompSubspace {k : ℕ} (α : FaceCode k)
    (x : EuclideanSpace ℝ (Fin k)) :
    faceCompProj α x ∈ faceCompSubspace α := by
  rw [mem_faceCompSubspace_iff]
  intro i hi
  simp [hi]

@[simp] lemma faceProj_add_faceCompProj {k : ℕ} (α : FaceCode k)
    (x : EuclideanSpace ℝ (Fin k)) :
    faceProj α x + faceCompProj α x = x := by
  ext i
  by_cases hi : α.val i = 0 <;> simp [hi]

theorem isCompl_faceSubspace {k : ℕ} (α : FaceCode k) :
    IsCompl (faceSubspace α) (faceCompSubspace α) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rw [Submodule.mem_bot]
    ext i
    by_cases hi : α.val i = 0
    · exact mem_faceCompSubspace_iff.mp hx2 i hi
    · exact mem_faceSubspace_iff.mp hx1 i hi
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← faceProj_add_faceCompProj α x]
    exact Submodule.add_mem_sup (faceProj_mem_faceSubspace α x)
      (faceCompProj_mem_faceCompSubspace α x)

@[simp] lemma faceProj_eq_self_iff {k : ℕ} {α : FaceCode k} {x : EuclideanSpace ℝ (Fin k)} :
    faceProj α x = x ↔ x ∈ faceSubspace α := by
  constructor
  · intro h
    rw [← h]
    exact faceProj_mem_faceSubspace α x
  · intro hx
    ext i
    by_cases hi : α.val i = 0 <;> simp [hi, mem_faceSubspace_iff.mp hx]

@[simp] lemma faceCompProj_eq_self_iff {k : ℕ} {α : FaceCode k}
    {x : EuclideanSpace ℝ (Fin k)} :
    faceCompProj α x = x ↔ x ∈ faceCompSubspace α := by
  constructor
  · intro h
    rw [← h]
    exact faceCompProj_mem_faceCompSubspace α x
  · intro hx
    ext i
    by_cases hi : α.val i = 0 <;> simp [hi, mem_faceCompSubspace_iff.mp hx]

theorem faceCode_toVec_mem_faceCompSubspace {k : ℕ} (α : FaceCode k) :
    α.toVec ∈ faceCompSubspace α := by
  rw [mem_faceCompSubspace_iff]
  intro i hi
  simp [hi]

theorem faceCube_sub_mem_faceSubspace {k : ℕ} {α : FaceCode k}
    {x y : EuclideanSpace ℝ (Fin k)} (hx : x ∈ faceCube α) (hy : y ∈ faceCube α) :
    x - y ∈ faceSubspace α := by
  rw [mem_faceSubspace_iff]
  intro i hi
  rcases α.prop i with ha | ha | ha
  · have hx0 := ((mem_faceCube_iff.mp hx).2 i).2 ha
    have hy0 := ((mem_faceCube_iff.mp hy).2 i).2 ha
    simp [hx0, hy0]
  · exact absurd ha hi
  · have hx1 := ((mem_faceCube_iff.mp hx).2 i).1 ha
    have hy1 := ((mem_faceCube_iff.mp hy).2 i).1 ha
    simp [hx1, hy1]

/-- Face code with `-1` on $J_{\bm{\alpha}}$ and `0` on $J'_{\bm{\alpha}}$, realizing
$P'_{\bm{\alpha}} = P^k \cap E'_{\bm{\alpha}}$ as a face of $P^k$. -/
def FaceCode.compOriginCode {k : ℕ} (α : FaceCode k) : FaceCode k where
  val i := if α.val i = 0 then -1 else 0
  prop i := by
    by_cases h : α.val i = 0
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))

@[simp] lemma FaceCode.compOriginCode_val {k : ℕ} (α : FaceCode k) (i : Fin k) :
    α.compOriginCode.val i = if α.val i = 0 then -1 else 0 := by
  unfold FaceCode.compOriginCode; rfl

theorem faceCompCube_eq_faceCube_compOriginCode {k : ℕ} (α : FaceCode k) :
    faceCompCube α = faceCube α.compOriginCode := by
  ext x
  simp only [mem_faceCompCube_iff, mem_faceCube_iff, FaceCode.compOriginCode_val]
  constructor
  · rintro ⟨hxP, hxE⟩
    refine ⟨hxP, fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · by_cases hi : α.val i = 0 <;> simp [hi] at h
    · by_cases hi : α.val i = 0
      · exact hxE i hi
      · simp [hi] at h
  · rintro ⟨hxP, hxα⟩
    refine ⟨hxP, fun i hi ↦ ?_⟩
    exact (hxα i).2 (by simp [hi])

theorem zero_mem_faceCompCube {k : ℕ} (α : FaceCode k) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ faceCompCube α :=
  mem_faceCompCube_iff.mpr ⟨mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ rfl⟩

theorem card_faceIdx_add_faceWeight {k : ℕ} (α : FaceCode k) :
    (faceIdx α).card + faceWeight α = k := by
  have h1 : faceIdx α = Finset.univ.filter fun i ↦ α.val i = 0 := by ext; simp
  have h2 : faceCompIdx α = Finset.univ.filter fun i ↦ ¬ α.val i = 0 := by ext; simp
  rw [faceWeight_def, h1, h2]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i ↦ α.val i = 0)
  simpa using h

theorem faceWeight_eq_sum_natAbs {k : ℕ} (α : FaceCode k) :
    faceWeight α = ∑ i : Fin k, (α.val i).natAbs := by
  have h2 : faceCompIdx α = Finset.univ.filter fun i ↦ α.val i ≠ 0 := by ext; simp
  rw [faceWeight_def, h2, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases α.prop i with h | h | h <;> simp [h]

private lemma basis_faceSubspace_aux {k : ℕ} (α : FaceCode k) :
    Submodule.span ℝ ((fun i : faceIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) '' univ) =
      faceSubspace α := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    rw [SetLike.mem_coe, mem_faceSubspace_iff]
    intro j hj
    have hij : j ≠ i.1 := fun h ↦ hj (h ▸ mem_faceIdx_iff.mp i.2)
    simp [EuclideanSpace.single, hij]
  · intro x hx
    have hx_sum : x = ∑ i : faceIdx α, x i.1 • EuclideanSpace.single i.1 (1 : ℝ) := by
      ext j
      simp only [Finset.univ_eq_attach, EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul,
        PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : α.val j = 0
      · have hj' : j ∈ faceIdx α := mem_faceIdx_iff.mpr hj
        rw [Finset.sum_eq_single ⟨j, hj'⟩]
        · simp
        · intro i _ hi
          have hji : j ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
          simp [hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [mem_faceSubspace_iff.mp hx j hj, Finset.sum_eq_zero]
        intro i _
        have hji : j ≠ i.1 := fun h ↦ hj (h ▸ mem_faceIdx_iff.mp i.2)
        simp [hji]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, mem_univ _, rfl⟩

private lemma basis_faceCompSubspace_aux {k : ℕ} (α : FaceCode k) :
    Submodule.span ℝ ((fun i : faceCompIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) '' univ) =
      faceCompSubspace α := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    rw [SetLike.mem_coe, mem_faceCompSubspace_iff]
    intro j hj
    have hij : j ≠ i.1 := fun h ↦ (mem_faceCompIdx_iff.mp i.2) (h ▸ hj)
    simp [EuclideanSpace.single, hij]
  · intro x hx
    have hx_sum : x = ∑ i : faceCompIdx α, x i.1 • EuclideanSpace.single i.1 (1 : ℝ) := by
      ext j
      simp only [Finset.univ_eq_attach, EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul,
        PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : α.val j = 0
      · rw [mem_faceCompSubspace_iff.mp hx j hj, Finset.sum_eq_zero]
        intro i _
        have hji : j ≠ i.1 := fun h ↦ (mem_faceCompIdx_iff.mp i.2) (h ▸ hj)
        simp [hji]
      · have hj' : j ∈ faceCompIdx α := mem_faceCompIdx_iff.mpr hj
        rw [Finset.sum_eq_single ⟨j, hj'⟩]
        · simp
        · intro i _ hi
          have hji : j ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
          simp [hji]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, mem_univ _, rfl⟩

theorem finrank_faceSubspace {k : ℕ} (α : FaceCode k) :
    Module.finrank ℝ (faceSubspace α) = (faceIdx α).card := by
  have hind : LinearIndependent ℝ (fun i : faceIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) := by
    have hfn : (fun i : faceIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) =
        (EuclideanSpace.basisFun (Fin k) ℝ) ∘ Subtype.val :=
      funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin k) ℝ i.1).symm
    rw [hfn]
    exact (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.linearIndependent.comp
      Subtype.val Subtype.val_injective
  have hspan : (faceSubspace α : Submodule ℝ (EuclideanSpace ℝ (Fin k))) =
      Submodule.span ℝ (Set.range fun i : faceIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) := by
    rw [← Set.image_univ, basis_faceSubspace_aux]
  rw [hspan, finrank_span_eq_card hind, Fintype.card_coe]

theorem finrank_faceCompSubspace {k : ℕ} (α : FaceCode k) :
    Module.finrank ℝ (faceCompSubspace α) = faceWeight α := by
  have hind : LinearIndependent ℝ
      (fun i : faceCompIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) := by
    have hfn : (fun i : faceCompIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) =
        (EuclideanSpace.basisFun (Fin k) ℝ) ∘ Subtype.val :=
      funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin k) ℝ i.1).symm
    rw [hfn]
    exact (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.linearIndependent.comp
      Subtype.val Subtype.val_injective
  have hspan : (faceCompSubspace α : Submodule ℝ (EuclideanSpace ℝ (Fin k))) =
      Submodule.span ℝ (Set.range fun i : faceCompIdx α ↦ EuclideanSpace.single i.1 (1 : ℝ)) := by
    rw [← Set.image_univ, basis_faceCompSubspace_aux]
  rw [hspan, finrank_span_eq_card hind, Fintype.card_coe, faceWeight_def]

theorem finrank_faceSubspace_eq_sub {k : ℕ} (α : FaceCode k) :
    Module.finrank ℝ (faceSubspace α) = k - faceWeight α := by
  rw [finrank_faceSubspace]
  have h := card_faceIdx_add_faceWeight α
  omega

theorem faceSubspace_eq_of_faceIdx_eq {k : ℕ} {α β : FaceCode k}
    (h : faceIdx α = faceIdx β) : faceSubspace α = faceSubspace β := by
  ext x
  simp only [mem_faceSubspace_iff]
  have hmem : ∀ i : Fin k, α.val i = 0 ↔ β.val i = 0 := fun i ↦ by
    simpa [mem_faceIdx_iff] using Finset.ext_iff.mp h i
  constructor <;> intro hx i hi
  · exact hx i (fun h0 ↦ hi ((hmem i).mp h0))
  · exact hx i (fun h0 ↦ hi ((hmem i).mpr h0))

theorem faceCompSubspace_eq_of_faceIdx_eq {k : ℕ} {α β : FaceCode k}
    (h : faceIdx α = faceIdx β) : faceCompSubspace α = faceCompSubspace β := by
  rw [faceCompSubspace_eq_orthogonal, faceCompSubspace_eq_orthogonal,
    faceSubspace_eq_of_faceIdx_eq h]

theorem faceCompCube_eq_of_faceIdx_eq {k : ℕ} {α β : FaceCode k}
    (h : faceIdx α = faceIdx β) : faceCompCube α = faceCompCube β := by
  rw [faceCompCube_def, faceCompCube_def, faceCompSubspace_eq_of_faceIdx_eq h]

theorem faceProj_eq_of_faceIdx_eq {k : ℕ} {α β : FaceCode k}
    (h : faceIdx α = faceIdx β) : faceProj α = faceProj β := by
  ext1 x
  ext i
  simp only [faceProj_apply]
  have hmem : α.val i = 0 ↔ β.val i = 0 := by
    simpa [mem_faceIdx_iff] using Finset.ext_iff.mp h i
  by_cases hi : α.val i = 0
  · simp [hi, hmem.mp hi]
  · have hbi : β.val i ≠ 0 := fun h0 ↦ hi (hmem.mpr h0)
    simp [hi, hbi]

theorem faceCompProj_eq_of_faceIdx_eq {k : ℕ} {α β : FaceCode k}
    (h : faceIdx α = faceIdx β) : faceCompProj α = faceCompProj β := by
  ext1 x
  ext i
  simp only [faceCompProj_apply]
  have hmem : α.val i = 0 ↔ β.val i = 0 := by
    simpa [mem_faceIdx_iff] using Finset.ext_iff.mp h i
  by_cases hi : α.val i = 0
  · simp [hi, hmem.mp hi]
  · have hbi : β.val i ≠ 0 := fun h0 ↦ hi (hmem.mpr h0)
    simp [hi, hbi]

theorem card_filter_faceIdx_eq {k : ℕ} (α : FaceCode k) :
    (Finset.univ.filter fun β : FaceCode k ↦ faceIdx β = faceIdx α).card = 2 ^ faceWeight α := by
  let toFace : (faceCompIdx α → Bool) → FaceCode k := fun f ↦
    ⟨fun i ↦ if hi : i ∈ faceCompIdx α then if f ⟨i, hi⟩ then 1 else -1 else 0,
     fun i ↦ by
       by_cases hi : i ∈ faceCompIdx α
       · cases hfi : f ⟨i, hi⟩ <;> simp [hi, hfi]
       · simp [hi]⟩
  have htoFace_val : ∀ (f : faceCompIdx α → Bool) (i : Fin k),
      (toFace f).val i = if hi : i ∈ faceCompIdx α then if f ⟨i, hi⟩ then 1 else -1 else 0 :=
    fun _ _ ↦ rfl
  have htoFace_inj : Function.Injective toFace := by
    intro f g hfg
    funext ⟨i, hi⟩
    have h1 := congr_arg (fun β : FaceCode k ↦ β.val i) hfg
    rw [htoFace_val f i, htoFace_val g i, dite_eq_left hi, dite_eq_left hi] at h1
    cases hf : f ⟨i, hi⟩ <;> cases hg : g ⟨i, hi⟩ <;> simp_all
  let emb : (faceCompIdx α → Bool) ↪ FaceCode k := ⟨toFace, htoFace_inj⟩
  have heq : (Finset.univ.filter fun β : FaceCode k ↦ faceIdx β = faceIdx α) =
      Finset.univ.map emb := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hJ
      refine ⟨fun x ↦ decide (β.val x.1 = 1), ?_⟩
      ext i
      change (toFace (fun x ↦ decide (β.val x.1 = 1))).val i = β.val i
      dsimp only [toFace]
      by_cases hi : i ∈ faceCompIdx α
      · have hbi : β.val i ≠ 0 := by
          intro hb0
          have hiJ : i ∈ faceIdx β := mem_faceIdx_iff.mpr hb0
          rw [hJ, mem_faceIdx_iff] at hiJ
          exact mem_faceCompIdx_iff.mp hi hiJ
        rw [dite_eq_left hi]
        rcases β.prop i with hb | hb | hb
        · simp [hb]
        · exact absurd hb hbi
        · simp [hb]
      · have hai : α.val i = 0 := by
          by_contra hne
          exact hi (mem_faceCompIdx_iff.mpr hne)
        have hbi : β.val i = 0 := by
          have hiJ : i ∈ faceIdx α := mem_faceIdx_iff.mpr hai
          rw [← hJ, mem_faceIdx_iff] at hiJ
          exact hiJ
        rw [dite_eq_right hi, hbi]
    · rintro ⟨f, rfl⟩
      ext i
      simp only [mem_faceIdx_iff]
      change (toFace f).val i = 0 ↔ α.val i = 0
      dsimp only [toFace]
      by_cases hi : α.val i = 0
      · have hi' : i ∉ faceCompIdx α := fun h ↦ (mem_faceCompIdx_iff.mp h) hi
        rw [dite_eq_right hi']
        exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
      · have hi' : i ∈ faceCompIdx α := mem_faceCompIdx_iff.mpr hi
        rw [dite_eq_left hi']
        cases hfi : f ⟨i, hi'⟩ <;> simp [hi]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, faceWeight_def]

lemma FaceCode.le_refl {k : ℕ} (α : FaceCode k) : α ≤ α :=
  FaceCode.le_iff.mpr fun _ _ ↦ rfl

lemma FaceCode.le_trans {k : ℕ} {α β γ : FaceCode k} (h1 : α ≤ β) (h2 : β ≤ γ) : α ≤ γ := by
  rw [FaceCode.le_iff] at h1 h2 ⊢
  intro i hi
  have hab := h1 i hi
  exact hab.trans (h2 i (hab ▸ hi))

lemma FaceCode.le_antisymm {k : ℕ} {α β : FaceCode k} (h1 : α ≤ β) (h2 : β ≤ α) : α = β := by
  rw [FaceCode.le_iff] at h1 h2
  ext i
  by_cases ha : α.val i = 0
  · by_cases hb : β.val i = 0
    · rw [ha, hb]
    · exact (h2 i hb).symm
  · exact h1 i ha

lemma FaceCode.zero_le {k : ℕ} (α : FaceCode k) : (0 : FaceCode k) ≤ α := by
  rw [FaceCode.le_iff]
  intro i hi
  simp at hi

lemma FaceCode.faceCompIdx_subset_of_le {k : ℕ} {α β : FaceCode k} (h : α ≤ β) :
    faceCompIdx α ⊆ faceCompIdx β := by
  intro i hi
  have ha := mem_faceCompIdx_iff.mp hi
  exact mem_faceCompIdx_iff.mpr ((FaceCode.le_iff.mp h i ha) ▸ ha)

theorem FaceCode.le_iff_faceCube_subset {k : ℕ} {α β : FaceCode k} :
    α ≤ β ↔ faceCube β ⊆ faceCube α := by
  constructor
  · intro h x hx
    rcases mem_faceCube_iff.mp hx with ⟨hxP, hxβ⟩
    refine mem_faceCube_iff.mpr ⟨hxP, fun i ↦ ?_⟩
    constructor
    · intro ha
      have hb : β.val i = 1 := (FaceCode.le_iff.mp h i (by simp [ha])).symm.trans ha
      exact (hxβ i).1 hb
    · intro ha
      have hb : β.val i = -1 := (FaceCode.le_iff.mp h i (by simp [ha])).symm.trans ha
      exact (hxβ i).2 hb
  · intro h
    rw [FaceCode.le_iff]
    intro i ha
    have hmem : faceCenter β ∈ faceCube α := h (faceCenter_mem_faceCube β)
    have hα := (mem_faceCube_iff.mp hmem).2 i
    rcases α.prop i with ha1 | ha0 | ha2
    · have h1 := hα.2 ha1
      simp only [faceCenter_apply] at h1
      have hbi : (β.val i : ℝ) = -1 := by linarith
      have : β.val i = -1 := by exact_mod_cast hbi
      omega
    · exact absurd ha0 ha
    · have h1 := hα.1 ha2
      simp only [faceCenter_apply] at h1
      have hbi : (β.val i : ℝ) = 1 := by linarith
      have : β.val i = 1 := by exact_mod_cast hbi
      omega

theorem FaceCode.addOfCompl_strict_le {k : ℕ} {α γ : FaceCode k} (h : α.compl γ) (hγ : γ ≠ 0) :
    α ≤ α.addOfCompl h ∧ α ≠ α.addOfCompl h := by
  constructor
  · rw [FaceCode.le_iff]
    intro i hi
    rcases FaceCode.compl_iff.mp h i with h0 | h0
    · exact absurd h0 hi
    · simp [h0]
  · intro heq
    apply hγ
    ext i
    have hval := congr_arg (fun δ : FaceCode k ↦ δ.val i) heq
    simp only [FaceCode.addOfCompl_val, FaceCode.zero_val] at hval ⊢
    omega

theorem FaceCode.exists_addOfCompl_of_strict_le {k : ℕ} {α β : FaceCode k}
    (hle : α ≤ β) (hne : α ≠ β) :
    ∃ (γ : FaceCode k) (h : α.compl γ), γ ≠ 0 ∧ β = α.addOfCompl h := by
  let γ : FaceCode k :=
    { val := β.val - α.val
      prop i := by
        by_cases ha : α.val i = 0
        · simpa [ha] using β.prop i
        · have hab := FaceCode.le_iff.mp hle i ha
          simp [← hab] }
  have hcompl : α.compl γ := by
    rw [FaceCode.compl_iff]
    intro i
    by_cases ha : α.val i = 0
    · exact Or.inl ha
    · have hab := FaceCode.le_iff.mp hle i ha
      exact Or.inr (by simp [γ, ← hab])
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hne
    ext i
    have hi := congr_arg (fun δ : FaceCode k ↦ δ.val i) h0
    simp only [Pi.sub_apply, FaceCode.zero_val, γ] at hi
    omega
  refine ⟨γ, hcompl, hγ_ne, ?_⟩
  ext i
  simp [γ]

theorem FaceCode.compl_subspace_le {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    faceCompSubspace α ≤ faceSubspace β := by
  intro x hx
  rw [mem_faceSubspace_iff]
  intro i hbi
  rcases FaceCode.compl_iff.mp h i with ha | hb
  · exact mem_faceCompSubspace_iff.mp hx i ha
  · exact absurd hb hbi

theorem FaceCode.compl_orthogonal_compSubspace {k : ℕ} {α β : FaceCode k} (h : α.compl β)
    {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ faceCompSubspace α) (hy : y ∈ faceCompSubspace β) :
    ⟪x, y⟫_ℝ = 0 :=
  faceSubspace_orthogonal β (FaceCode.compl_subspace_le h hx) hy

theorem FaceCode.compl_disjoint_compSubspace {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    Disjoint (faceCompSubspace α) (faceCompSubspace β) := by
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hxα, hxβ⟩
    ext i
    rcases FaceCode.compl_iff.mp h i with ha | hb
    · exact mem_faceCompSubspace_iff.mp hxα i ha
    · exact mem_faceCompSubspace_iff.mp hxβ i hb
  · rintro rfl
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

theorem faceCube_addOfCompl {k : ℕ} {α β : FaceCode k} (h : α.compl β) :
    faceCube (α.addOfCompl h) = faceCube α ∩ faceCube β := by
  ext x
  simp only [mem_inter_iff, mem_faceCube_iff, FaceCode.addOfCompl_val]
  constructor
  · rintro ⟨hxP, hxy⟩
    refine ⟨⟨hxP, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩,
            ⟨hxP, fun i ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩⟩⟩
    · have hb : β.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_left (by simp [ha])
      exact (hxy i).1 (by simp [ha, hb])
    · have hb : β.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_left (by simp [ha])
      exact (hxy i).2 (by simp [ha, hb])
    · have ha : α.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_right (by simp [hb])
      exact (hxy i).1 (by simp [ha, hb])
    · have ha : α.val i = 0 := (FaceCode.compl_iff.mp h i).resolve_right (by simp [hb])
      exact (hxy i).2 (by simp [ha, hb])
  · rintro ⟨⟨hxP, hxα⟩, ⟨_, hxβ⟩⟩
    refine ⟨hxP, fun i ↦ ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩⟩
    · rcases FaceCode.compl_iff.mp h i with ha | hb
      · simp only [ha, zero_add] at hsum
        exact (hxβ i).1 hsum
      · simp only [hb, add_zero] at hsum
        exact (hxα i).1 hsum
    · rcases FaceCode.compl_iff.mp h i with ha | hb
      · simp only [ha, zero_add] at hsum
        exact (hxβ i).2 hsum
      · simp only [hb, add_zero] at hsum
        exact (hxα i).2 hsum

theorem FaceCode.isMax_iff_faceIdx_empty {k : ℕ} (α : FaceCode k) :
    (∀ β : FaceCode k, α ≤ β → β = α) ↔ faceIdx α = ∅ := by
  constructor
  · intro hmax
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have ha : α.val i = 0 := mem_faceIdx_iff.mp hi
    let β : FaceCode k :=
      { val j := if j = i then 1 else α.val j
        prop j := by
          by_cases hji : j = i
          · exact Or.inr (Or.inr (by simp [hji]))
          · simpa [hji] using α.prop j }
    have hle : α ≤ β := by
      rw [FaceCode.le_iff]
      intro j hj
      by_cases hji : j = i
      · exact absurd (hji ▸ ha) hj
      · simp [β, hji]
    have hval := congr_arg (fun δ : FaceCode k ↦ δ.val i) (hmax β hle)
    simp [β, ha] at hval
  · intro hJ β hle
    ext i
    have ha : α.val i ≠ 0 := by
      intro h0
      have hi : i ∈ faceIdx α := mem_faceIdx_iff.mpr h0
      rw [hJ] at hi
      exact Finset.notMem_empty i hi
    exact (FaceCode.le_iff.mp hle i ha).symm

theorem faceCube_eq_singleton_of_faceIdx_empty {k : ℕ} {α : FaceCode k} (hJ : faceIdx α = ∅) :
    faceCube α = {faceCenter α} := by
  ext x
  simp only [mem_singleton_iff, mem_faceCube_iff]
  constructor
  · rintro ⟨_, hxα⟩
    ext i
    have ha : α.val i ≠ 0 := fun h0 ↦
      Finset.notMem_empty i (hJ ▸ mem_faceIdx_iff.mpr h0)
    rcases α.prop i with h | h | h
    · rw [(hxα i).2 h]
      simp [h]; norm_num
    · exact absurd h ha
    · rw [(hxα i).1 h]
      simp [h]; norm_num
  · rintro rfl
    exact mem_faceCube_iff.mp (faceCenter_mem_faceCube α)

end

end Papers.arxiv_2410_03388
