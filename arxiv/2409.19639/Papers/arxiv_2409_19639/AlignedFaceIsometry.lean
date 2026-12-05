module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19639.RibbonTreeEmbedding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aligned `SO(3)` Face Isometries for Planar Decompositions

Constructs `alignedFaceIsometry` and its outward spoke direction `outDir` for a `TreeBoxLayout`
(`arXiv:2409.19639`, `3d.tex` §§2.2, 2.4), placing each face center `(L.xCenter u, L.yCenter u)`
inside `L.closedBox u` and aligning the distinguished spoke `L.distDart u` along `faceSign L u * I`.
-/

public section

universe u w
namespace Papers.arxiv_2409_19639
open Matrix Real SimpleGraph

/-! ### 1. Aligned `SO(3)` face isometries and canonical outward spoke directions -/
/-- Euclidean distance in `ℝ³` from corner vertex `c` to the face center of `c.1`. -/
@[expose] noncomputable def cornerDist3D {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation) (x : V → Fin 3 → ℝ)
    (c : Φ.toSurfaceModel.Corner) : ℝ :=
  √((x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1) ⬝ᵥ
    (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1))
section AlignedFaceIsometry
variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation} {hχ : Φ.eulerChar = 2}
  {hsd : Φ.IsSimpleDual} {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}

private lemma dot_self_nonneg' (w : Fin 3 → ℝ) : 0 ≤ w ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
private lemma dot_self_pos_of_ne_zero' {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  refine lt_of_le_of_ne (dot_self_nonneg' w) fun h ↦ hw ?_
  have hs : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h.symm
  ext i; fin_cases i <;> [change w 0 = 0; change w 1 = 0; change w 2 = 0] <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
private lemma faceVert_sub_faceCenter_dot_normal (hori : IsOrientedImmersion Φ htri ho x n)
    (u : Φ.Face) (j : Fin (Φ.sides u)) :
    (x (Φ.faceVertex u j) - faceCenter3D Φ htri x u) ⬝ᵥ n u = 0 := by
  have hs := (Φ.isTriangulation_iff.mp htri).2 u
  have hj : x (Φ.faceVertex u j) = x (triVert Φ htri u (Fin.cast hs j)) := by
    rw [triVert_def]; congr 2
  have hmem := hori.faceCenter3D_mem_faceTriangle u; rw [faceTriangle_def] at hmem
  obtain ⟨a₀, a₁, a₂, _, _, _, hsum, hc⟩ := mem_openTriangle3D_iff.mp hmem
  have hsub : x (triVert Φ htri u (Fin.cast hs j)) - faceCenter3D Φ htri x u =
      a₀ • (x (triVert Φ htri u (Fin.cast hs j)) - x (triVert Φ htri u 0)) +
      a₁ • (x (triVert Φ htri u (Fin.cast hs j)) - x (triVert Φ htri u 1)) +
      a₂ • (x (triVert Φ htri u (Fin.cast hs j)) - x (triVert Φ htri u 2)) := by
    rw [hc]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x (triVert Φ htri u (Fin.cast hs j)) i * hsum.symm
  rw [hj, hsub, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    hori.sub_triVert_dot_normal u _ 0, hori.sub_triVert_dot_normal u _ 1,
    hori.sub_triVert_dot_normal u _ 2]; simp
private lemma dart_sub_dot_normal (hori : IsOrientedImmersion Φ htri ho x n) (d : G.Dart) :
    (x d.fst - x d.snd) ⬝ᵥ n (Φ.faceOfDart ho d) = 0 := by
  obtain ⟨h0, h1, _⟩ := dart_vertices_eq_triVert Φ htri ho d
  rw [h0, h1]; exact hori.sub_triVert_dot_normal (Φ.faceOfDart ho d) _ _
/-- Oriented sign `s_u = -1` at `L.root` and `+1` at `u ≠ L.root`. -/
noncomputable def faceSign (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) : ℝ :=
  @ite ℝ (u = L.root) (Classical.propDecidable _) (-1) 1
@[simp] theorem faceSign_root (L : TreeBoxLayout Φ htri ho hχ hsd) :
    faceSign L L.root = -1 := by classical exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
@[simp] theorem faceSign_of_ne_root (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (hu : u ≠ L.root) : faceSign L u = 1 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
private lemma faceSign_sq (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    (faceSign L u) ^ 2 = 1 := by unfold faceSign; split_ifs <;> norm_num
private noncomputable def frameVec1 (x : V → Fin 3 → ℝ)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) : Fin 3 → ℝ :=
  let d := Φ.dualDartEquiv L.isStrong ho hsd (L.distDart u)
  let v := x d.fst - x d.snd; ((-faceSign L u) / √(v ⬝ᵥ v)) • v
private noncomputable def frameVec2 (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) : Fin 3 → ℝ :=
  n u ⨯₃ frameVec1 x L u
private lemma frameVec1_dot_self (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    frameVec1 x L u ⬝ᵥ frameVec1 x L u = 1 := by
  set d := Φ.dualDartEquiv L.isStrong ho hsd (L.distDart u); set v := x d.fst - x d.snd
  have hv_pos : 0 < v ⬝ᵥ v := dot_self_pos_of_ne_zero' (sub_ne_zero.mpr (hori.dart_fst_ne_snd d))
  rw [frameVec1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hfs := faceSign_sq L u; have hrt := Real.mul_self_sqrt hv_pos.le
  calc (-faceSign L u / √(v ⬝ᵥ v)) * ((-faceSign L u / √(v ⬝ᵥ v)) * (v ⬝ᵥ v))
      = (faceSign L u) ^ 2 * ((v ⬝ᵥ v) / (√(v ⬝ᵥ v) * √(v ⬝ᵥ v))) := by ring
    _ = 1 := by rw [hfs, hrt, div_self hv_pos.ne', one_mul]
private lemma frameVec1_dot_normal (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    frameVec1 x L u ⬝ᵥ n u = 0 := by
  set d := Φ.dualDartEquiv L.isStrong ho hsd (L.distDart u)
  have hf : Φ.faceOfDart ho d = u :=
    (Φ.faceOfDart_dualDartEquiv L.isStrong ho hsd (L.distDart u)).trans (L.distDart_fst u)
  have hd0 : (x d.fst - x d.snd) ⬝ᵥ n u = 0 := by rw [← hf]; exact dart_sub_dot_normal hori d
  rw [frameVec1, smul_dotProduct, smul_eq_mul]; exact mul_eq_zero_of_right _ hd0
private lemma frameVec2_orthonormal (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    frameVec2 x n L u ⬝ᵥ frameVec2 x n L u = 1 ∧
      frameVec1 x L u ⬝ᵥ frameVec2 x n L u = 0 ∧ frameVec2 x n L u ⬝ᵥ n u = 0 := by
  have ha1 := frameVec1_dot_self hori L u; have hn := hori.dot_self_normal u
  have hn1 : n u ⬝ᵥ frameVec1 x L u = 0 := by rw [dotProduct_comm, frameVec1_dot_normal hori L u]
  refine ⟨by rw [frameVec2, cross_dot_cross, hn, ha1, hn1]; ring,
    by rw [frameVec2]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring,
    by rw [frameVec2]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring⟩
private noncomputable def frameMatrix (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![frameVec1 x L u, frameVec2 x n L u, n u])ᵀ
  have h11 := frameVec1_dot_self hori L u; have h1n := frameVec1_dot_normal hori L u
  have hnn := hori.dot_self_normal u; have ⟨h22, h12, h2n⟩ := frameVec2_orthonormal hori L u
  have horth : Mᵀ * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at * <;> linarith
  have hdet : M.det = 1 := by
    rw [Matrix.det_transpose]
    change Matrix.det ![frameVec1 x L u, frameVec2 x n L u, n u] = 1
    rw [← triple_product_eq_det, triple_product_permutation, ← frameVec2, h22]
  ⟨M, ⟨horth, mul_eq_one_comm.mp horth⟩, hdet⟩
private lemma so3_mul_T (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : M.1 * M.1ᵀ = 1 := M.2.1.2
private lemma so3_T_mul (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : M.1ᵀ * M.1 = 1 := M.2.1.1
private lemma frameMatrix_mulVec_e3 (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    (frameMatrix hori L u).1 *ᵥ ![0, 0, 1] = n u := by
  ext i; simp [frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma frameMatrix_mulVec_embedComplexXY (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) {w : Fin 3 → ℝ} (hw : w ⬝ᵥ n u = 0) :
    (frameMatrix hori L u).1 *ᵥ
      embedComplexXY ⟨frameVec1 x L u ⬝ᵥ w, frameVec2 x n L u ⬝ᵥ w⟩ = w := by
  have hproj : embedComplexXY ⟨frameVec1 x L u ⬝ᵥ w, frameVec2 x n L u ⬝ᵥ w⟩ =
      (frameMatrix hori L u).1ᵀ *ᵥ w := by
    ext i; fin_cases i <;> first
      | (simp [frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; done)
      | simpa [embedComplexXY_def, frameMatrix, Matrix.mulVec, dotProduct_comm] using hw.symm
  rw [hproj, Matrix.mulVec_mulVec, so3_mul_T, Matrix.one_mulVec]
private lemma norm_proj_eq_sqrt_dot (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) {w : Fin 3 → ℝ} (hw : w ⬝ᵥ n u = 0) :
    ‖(⟨frameVec1 x L u ⬝ᵥ w, frameVec2 x n L u ⬝ᵥ w⟩ : ℂ)‖ = √(w ⬝ᵥ w) := by
  set z : ℂ := ⟨frameVec1 x L u ⬝ᵥ w, frameVec2 x n L u ⬝ᵥ w⟩
  have hmul := frameMatrix_mulVec_embedComplexXY hori L u hw
  have hdot : w ⬝ᵥ w = z.re ^ 2 + z.im ^ 2 := by
    calc w ⬝ᵥ w = embedComplexXY z ᵥ* (frameMatrix hori L u).1ᵀ ⬝ᵥ
            ((frameMatrix hori L u).1 *ᵥ embedComplexXY z) := by
          rw [← hmul, Matrix.vecMul_transpose]
      _ = embedComplexXY z ⬝ᵥ embedComplexXY z := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, so3_T_mul, Matrix.one_mulVec]
      _ = z.re ^ 2 + z.im ^ 2 := by rw [embedComplexXY_dot]; ring
  rw [hdot, Complex.norm_def, Complex.normSq_apply]; simp [sq]
private lemma aligned_triangle_subset_closedBox (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) (u : Φ.Face) :
    planarFaceTriangle Φ htri (fun c ↦
      ⟨L.xCenter c.1, L.yCenter c.1⟩ +
        ⟨frameVec1 x L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1),
         frameVec2 x n L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1)⟩) u ⊆
      L.closedBox u := by
  intro z hz; rw [planarFaceTriangle_def, mem_openTriangle2D_iff] at hz
  rcases hz with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
  set ctr : ℂ := ⟨L.xCenter u, L.yCenter u⟩; set hs := (Φ.isTriangulation_iff.mp htri).2 u
  let d : Fin 3 → ℂ := fun k ↦
    ⟨frameVec1 x L u ⬝ᵥ (x (Φ.faceVertex u (Fin.cast hs.symm k)) - faceCenter3D Φ htri x u),
     frameVec2 x n L u ⬝ᵥ (x (Φ.faceVertex u (Fin.cast hs.symm k)) - faceCenter3D Φ htri x u)⟩
  have hd : ∀ k : Fin 3, ‖d k‖ < R_tri := fun k ↦ by
    rw [show ‖d k‖ = √((x (Φ.faceVertex u (Fin.cast hs.symm k)) - faceCenter3D Φ htri x u) ⬝ᵥ _)
      from norm_proj_eq_sqrt_dot hori L u (faceVert_sub_faceCenter_dot_normal hori u _)]
    exact hR_tri ⟨u, Fin.cast hs.symm k⟩
  set p : ℂ := a₀ • (ctr + d 0) + a₁ • (ctr + d 1) + a₂ • (ctr + d 2)
  change p ∈ L.closedBox u
  have hdiff : p - ctr = a₀ • d 0 + a₁ • d 1 + a₂ • d 2 := by
    simp only [p, Complex.real_smul]
    linear_combination ctr * (by exact_mod_cast hsum : (a₀ : ℂ) + (a₁ : ℂ) + (a₂ : ℂ) = 1)
  have hnorm : ‖p - ctr‖ < L.radius := by
    rw [hdiff]; have h1 := norm_add_le (a₀ • d 0 + a₁ • d 1) (a₂ • d 2)
    have h2 := norm_add_le (a₀ • d 0) (a₁ • d 1)
    simp only [norm_smul, Real.norm_of_nonneg ha₀.le, Real.norm_of_nonneg ha₁.le,
      Real.norm_of_nonneg ha₂.le] at h1 h2
    have hsumR : a₀ * R_tri + a₁ * R_tri + a₂ * R_tri = R_tri := by
      linear_combination R_tri * hsum
    linarith [mul_lt_mul_of_pos_left (hd 0) ha₀, mul_lt_mul_of_pos_left (hd 1) ha₁,
      mul_lt_mul_of_pos_left (hd 2) ha₂]
  rw [TreeBoxLayout.mem_closedBox_iff, TreeBoxLayout.unitStep_def]
  exact ⟨by linarith [(show |p.re - L.xCenter u| ≤ L.radius by
      simpa [ctr] using (Complex.abs_re_le_norm (p - ctr)).trans hnorm.le)],
    by simpa [ctr] using (Complex.abs_im_le_norm (p - ctr)).trans hnorm.le⟩
/-- Aligned `FaceIsometryData` placing `zFace u` at `(L.xCenter u, L.yCenter u)` and aligning
`distDart u`'s outward spoke along `faceSign L u * I`. -/
noncomputable def alignedFaceIsometry (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) : FaceIsometryData Φ htri ho x n where
  rot u := frameMatrix hori L u
  trans u := faceCenter3D Φ htri x u -
    (frameMatrix hori L u).1 *ᵥ embedComplexXY ⟨L.xCenter u, L.yCenter u⟩
  zCorner c := ⟨L.xCenter c.1, L.yCenter c.1⟩ +
    ⟨frameVec1 x L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1),
     frameVec2 x n L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1)⟩
  map_corner c := by
    rw [embedComplexXY_add, Matrix.mulVec_add, frameMatrix_mulVec_embedComplexXY hori L c.1
      (faceVert_sub_faceCenter_dot_normal hori c.1 c.2)]; abel
  map_e3 u := frameMatrix_mulVec_e3 hori L u
  disjoint_triangles u v hne := Set.disjoint_of_subset
    (aligned_triangle_subset_closedBox hori L hR_lt hR_tri u)
    (aligned_triangle_subset_closedBox hori L hR_lt hR_tri v) (L.closedBox_disjoint hne)
theorem alignedFaceIsometry_zFace (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) (u : Φ.Face) :
    (alignedFaceIsometry hori L hR_lt hR_tri).zFace u = ⟨L.xCenter u, L.yCenter u⟩ := by
  set iso := alignedFaceIsometry hori L hR_lt hR_tri
  have h2 : iso.applyIso u (embedComplexXY ⟨L.xCenter u, L.yCenter u⟩) =
      faceCenter3D Φ htri x u := by simp [iso, alignedFaceIsometry, FaceIsometryData.applyIso_def]
  have h3 := (iso.applyIso_zFace hori u).trans h2.symm
  rw [FaceIsometryData.applyIso_def, FaceIsometryData.applyIso_def, add_left_inj] at h3
  have h4 := congrArg ((iso.rot u).1ᵀ *ᵥ ·) h3
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, so3_T_mul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h4; exact embedComplexXY_injective h4
/-- Outward unit spoke direction `outDir e = -I * exp(I * betaAngle e)` for `iso`. -/
noncomputable def outDir (iso : FaceIsometryData Φ htri ho x n) (hsd : Φ.IsSimpleDual)
    (e : Φ.dualGraph.Dart) : ℂ :=
  -Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ))
theorem norm_outDir (iso : FaceIsometryData Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    ‖outDir iso hsd e‖ = 1 := by simp [outDir, Complex.norm_exp_I_mul_ofReal]
theorem outDir_eq_div (iso : FaceIsometryData Φ htri ho x n)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    outDir iso hsd e =
      -Complex.I * (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1) / (iso.edgeRhoSq hsd e : ℂ) := by
  rw [outDir, iso.exp_I_mul_betaAngle hori hsd e]; ring
private lemma aligned_distDart_corner_diff (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) (u : Φ.Face) :
    let iso := alignedFaceIsometry hori L hR_lt hR_tri; let e := L.distDart u
    (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1).im = 0 ∧
      (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1).re = (-faceSign L u) * iso.edgeRhoSq hsd e := by
  intro iso e; set d := Φ.dualDartEquiv L.isStrong ho hsd e
  obtain ⟨hm0, hm1, _⟩ := iso.applyIso_cornerZ hsd e
  have hsub : x d.fst - x d.snd = (iso.rot e.fst).1 *ᵥ
      embedComplexXY (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1) := by
    rw [← hm0, ← hm1, iso.applyIso_sub, embedComplexXY_sub]
  have hsub' := congrArg ((iso.rot e.fst).1ᵀ *ᵥ ·) hsub
  rw [Matrix.mulVec_mulVec, so3_T_mul, Matrix.one_mulVec, L.distDart_fst u] at hsub'
  have hv_pos : 0 < (x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd) :=
    dot_self_pos_of_ne_zero' (sub_ne_zero.mpr (hori.dart_fst_ne_snd d))
  have hrho : iso.edgeRhoSq hsd e = √((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd)) := by
    rw [FaceIsometryData.edgeRhoSq_def]; exact (iso.clockwise_and_angles hori hsd e).2.1
  have hre : (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1).re =
      frameVec1 x L u ⬝ᵥ (x d.fst - x d.snd) := by
    simpa [iso, alignedFaceIsometry, frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using (congrFun hsub' 0).symm
  have him : (iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1).im =
      frameVec2 x n L u ⬝ᵥ (x d.fst - x d.snd) := by
    simpa [iso, alignedFaceIsometry, frameMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using (congrFun hsub' 1).symm
  refine ⟨by rw [him, frameVec2, frameVec1]
             simp [cross_apply, dotProduct, Fin.sum_univ_three, d, e]; ring, ?_⟩
  rw [hre, frameVec1, smul_dotProduct, smul_eq_mul, hrho]
  set s := √((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd))
  have hrt : s * s = (x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd) := Real.mul_self_sqrt hv_pos.le
  change (-faceSign L u / s) * ((x d.fst - x d.snd) ⬝ᵥ (x d.fst - x d.snd)) = -faceSign L u * s
  rw [← hrt]; field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
private lemma cornerZ_rot (iso : FaceIsometryData Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) (e : Φ.dualGraph.Dart) :
    iso.cornerZ hsd (L.rot e) 0 = iso.cornerZ hsd e 1 ∧
      iso.cornerZ hsd (L.rot e) 1 = iso.cornerZ hsd e 2 ∧
      iso.cornerZ hsd (L.rot e) 2 = iso.cornerZ hsd e 0 := by
  set d := Φ.dualDartEquiv L.isStrong ho hsd e
  have hnext : Φ.cornerOfDart ho (Φ.dualDartEquiv L.isStrong ho hsd (L.rot e)) =
      Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d) := by
    rw [TreeBoxLayout.rot_def, Φ.dualVertRotPerm_apply L.isStrong ho hsd e,
      Equiv.apply_symm_apply, Φ.cornerOfDart_def ho, Equiv.symm_apply_apply]
  have h3 : Φ.toSurfaceModel.nextCorner (Φ.toSurfaceModel.nextCorner
      (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d))) = Φ.cornerOfDart ho d := by
    set c := Φ.cornerOfDart ho d; simp only [Φ.toSurfaceModel.nextCorner_def]
    refine Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr ?_)
    have hfin : ∀ (m : ℕ), m = 3 → ∀ i : Fin m,
        ((finRotate m (finRotate m (finRotate m i))) : ℕ) = (i : ℕ) := by
      rintro _ rfl i; fin_cases i <;> decide
    exact hfin _ ((Φ.isTriangulation_iff.mp htri).2 c.1) c.2
  simp only [FaceIsometryData.cornerZ_def, hnext, h3, d, and_self]
theorem aligned_outDir_signs (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) (u : Φ.Face) :
    let iso := alignedFaceIsometry hori L hR_lt hR_tri
    outDir iso hsd (L.distDart u) = (faceSign L u : ℂ) * Complex.I ∧
      0 < (outDir iso hsd (L.rightDart u)).re ∧ (outDir iso hsd (L.leftDart u)).re < 0 := by
  intro iso; set e := L.distDart u
  set z₁ := iso.cornerZ hsd e 0; set z₂ := iso.cornerZ hsd e 1; set z₃ := iso.cornerZ hsd e 2
  obtain ⟨him0, hre0⟩ := aligned_distDart_corner_diff hori L hR_lt hR_tri u
  have him0' : z₁.im - z₂.im = 0 := by simpa [iso, e, z₁, z₂] using him0
  have hre0' : z₁.re - z₂.re = (-faceSign L u) * iso.edgeRhoSq hsd e := by
    simpa [iso, e, z₁, z₂] using hre0
  have hcw := iso.clockwise_and_angles hori hsd e; dsimp only at hcw
  have hrho_pos : ∀ e', 0 < iso.edgeRhoSq hsd e' := fun e' ↦ by
    rw [FaceIsometryData.edgeRhoSq_def]; exact (iso.clockwise_and_angles hori hsd e').1
  have hdet_pos : 0 < (z₁.re - z₂.re) * (z₃.im - z₁.im) := by
    have hne : z₁ - z₂ ≠ 0 := fun h ↦ by
      have h1 : 0 < ‖z₁ - z₂‖ := hcw.1; rw [h, norm_zero] at h1; linarith
    have hdiv : 0 < ((z₃ - z₁) / (z₁ - z₂)).im := hcw.2.2.1
    rw [Complex.div_im, ← sub_div] at hdiv
    have hnum := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hne)).mp hdiv
    simp only [Complex.sub_re, Complex.sub_im] at hnum
    rw [him0', mul_zero, sub_zero] at hnum; linarith
  have hout_dist : outDir iso hsd e = (faceSign L u : ℂ) * Complex.I := by
    rw [outDir_eq_div iso hori e]
    have hz : z₁ - z₂ = (((-faceSign L u) * iso.edgeRhoSq hsd e : ℝ) : ℂ) :=
      Complex.ext (by simpa [z₁, z₂] using hre0') (by simpa [z₁, z₂] using him0')
    rw [show iso.cornerZ hsd e 0 - iso.cornerZ hsd e 1 = z₁ - z₂ from rfl, hz]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hrho_pos e).ne']
  have hre_rot1 : (outDir iso hsd (L.rot e)).re =
      (z₂.im - z₃.im) / iso.edgeRhoSq hsd (L.rot e) := by
    rw [outDir_eq_div iso hori (L.rot e), (cornerZ_rot iso L e).1, (cornerZ_rot iso L e).2.1,
      Complex.div_ofReal_re]; simp [z₂, z₃]
  have hre_rot2 : (outDir iso hsd (L.rot (L.rot e))).re =
      (z₃.im - z₁.im) / iso.edgeRhoSq hsd (L.rot (L.rot e)) := by
    rw [outDir_eq_div iso hori (L.rot (L.rot e)), (cornerZ_rot iso L (L.rot e)).1,
      (cornerZ_rot iso L (L.rot e)).2.1, (cornerZ_rot iso L e).2.1, (cornerZ_rot iso L e).2.2,
      Complex.div_ofReal_re]; simp [z₁, z₃]
  by_cases hu : u = L.root
  · subst hu; have hfs : faceSign L L.root = -1 := by unfold faceSign; simp
    have hz3_gt : z₁.im < z₃.im := by
      nlinarith [show 0 < z₁.re - z₂.re by rw [hre0', hfs]; linarith [hrho_pos e]]
    have hleft : L.leftDart L.root = L.rot e := by
      rw [TreeBoxLayout.leftDart_root, show e = L.rot L.rootDart from L.distDart_root]
    have hright : L.rightDart L.root = L.rot (L.rot e) := by
      rw [TreeBoxLayout.rightDart_root, show e = L.rot L.rootDart from L.distDart_root,
        L.rot_cubed]
    exact ⟨hout_dist, by rw [hright, hre_rot2]; exact div_pos (by linarith) (hrho_pos _),
      by rw [hleft, hre_rot1]; exact div_neg_of_neg_of_pos (by linarith) (hrho_pos _)⟩
  · have hfs : faceSign L u = 1 := by unfold faceSign; simp [hu]
    have hz3_lt : z₃.im < z₁.im := by
      nlinarith [show z₁.re - z₂.re < 0 by rw [hre0', hfs]; linarith [hrho_pos e]]
    have hright : L.rightDart u = L.rot e := by
      rw [L.rightDart_of_ne_root hu, show e = L.parentDart hu from L.distDart_of_ne_root hu]
    have hleft : L.leftDart u = L.rot (L.rot e) := by
      rw [L.leftDart_of_ne_root hu, show e = L.parentDart hu from L.distDart_of_ne_root hu]
    exact ⟨hout_dist, by rw [hright, hre_rot1]; exact div_pos (by linarith) (hrho_pos _),
      by rw [hleft, hre_rot2]; exact div_neg_of_neg_of_pos (by linarith) (hrho_pos _)⟩
theorem aligned_zPort_spoke (hori : IsOrientedImmersion Φ htri ho x n)
    (L : TreeBoxLayout Φ htri ho hχ hsd) {R_tri : ℝ} (hR_lt : R_tri < L.radius)
    (hR_tri : ∀ c, cornerDist3D Φ htri x c < R_tri) (e : Φ.dualGraph.Dart) :
    let iso := alignedFaceIsometry hori L hR_lt hR_tri
    ∃ h_e : ℝ, 0 < h_e ∧ h_e < R_tri ∧
      iso.zPort hsd e = iso.zFace e.fst + (h_e : ℂ) * outDir iso hsd e := by
  intro iso
  obtain ⟨⟨s, t, hs, ht, hst, hz⟩, _, h_e, hh_pos, hdiff, _⟩ :=
    iso.zPort_mem_openSegment_and_spoke hori hsd e
  have hnorm_c : ∀ k : Fin 3, ‖iso.cornerZ hsd e k - iso.zFace e.fst‖ < R_tri := fun k ↦ by
    have hc : ∀ c : Φ.toSurfaceModel.Corner, c.1 = e.fst →
        ‖iso.zCorner c - iso.zFace e.fst‖ < R_tri := fun c hc ↦ by
      rw [alignedFaceIsometry_zFace hori L hR_lt hR_tri e.fst, ← hc]
      rw [show iso.zCorner c - ⟨L.xCenter c.1, L.yCenter c.1⟩ =
          ⟨frameVec1 x L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1),
           frameVec2 x n L c.1 ⬝ᵥ (x (Φ.faceVertex c.1 c.2) - faceCenter3D Φ htri x c.1)⟩
        by simp [iso, alignedFaceIsometry],
        norm_proj_eq_sqrt_dot hori L c.1 (faceVert_sub_faceCenter_dot_normal hori c.1 c.2)]
      exact hR_tri c
    have hfe : (Φ.cornerOfDart ho (Φ.dualDartEquiv L.isStrong ho hsd e)).1 = e.fst :=
      (Φ.faceOfDart_def ho _).symm.trans (Φ.faceOfDart_dualDartEquiv L.isStrong ho hsd e)
    fin_cases k <;> rw [FaceIsometryData.cornerZ_def] <;>
      exact hc _ (by simpa [TauCeti.PolygonalComplex.nextCorner_fst] using hfe)
  have hnorm_port : ‖iso.zPort hsd e - iso.zFace e.fst‖ < R_tri := by
    rw [show iso.zPort hsd e - iso.zFace e.fst =
        s • (iso.cornerZ hsd e 0 - iso.zFace e.fst) +
        t • (iso.cornerZ hsd e 1 - iso.zFace e.fst) by
      rw [← hz]; simp only [Complex.real_smul]
      linear_combination iso.zFace e.fst * (by exact_mod_cast hst : (s : ℂ) + (t : ℂ) = 1)]
    have hle := norm_add_le (s • (iso.cornerZ hsd e 0 - iso.zFace e.fst))
      (t • (iso.cornerZ hsd e 1 - iso.zFace e.fst))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le] at hle
    have hsumR : s * R_tri + t * R_tri = R_tri := by linear_combination R_tri * hst
    linarith [mul_lt_mul_of_pos_left (hnorm_c 0) hs, mul_lt_mul_of_pos_left (hnorm_c 1) ht]
  have hh_lt : h_e < R_tri := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
      show ‖-Complex.I * Complex.exp (Complex.I * (iso.betaAngle hsd e : ℂ))‖ = 1 from
        norm_outDir iso e, mul_one] at hnorm_port; exact hnorm_port
  exact ⟨h_e, hh_pos, hh_lt, by rw [outDir, ← hdiff]; ring⟩

end AlignedFaceIsometry

end Papers.arxiv_2409_19639
