module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.FiniteMassCenterDefs

import Papers.arxiv_2412_03080.Hyperplanes

/-!
# Involutions, 2-Plane Reflections, Basic Mass Center Propositions, and Canonical System

Geodesic point reflections $\iota_{\mathbf{c}}$, spherical antipodal isometry, reflections across
2-planes $\mathrm{Span}\{\mathbf{p}, \mathbf{q}\}$, characterization of zero-sum mass centers
($\mathbf{a} \oplus \mathbf{b} = \mathbf{0} \iff \mathbf{a} + \mathbf{b} = \mathbf{0}$), geodesic
span containment ($\mathbf{a} \oplus \mathbf{b} \in \mathrm{Span}\{\mathbf{a}, \mathbf{b}\}$),
equal-mass midpoint property ($[\mathbf{a} \oplus \mathbf{b}] = [\mathbf{a} + \mathbf{b}]$), and
existence of the canonical additive mass center system on $\mathbb{E}^n, \mathbb{S}^n,
\mathbb{H}^n$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.antipodalIsometry`,
  `Papers.arxiv_2412_03080.pointInvolution`,
  `Papers.arxiv_2412_03080.planeReflection`:
  spherical antipodal map, geodesic point reflection $\iota_{\mathbf{c}}$, and reflection across
  the ambient 2-plane spanned by two model points.
* `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_zero_iff_of_pos_mass`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_zero_iff`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add_of_pointVec_eq_neg`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add_of_not_linearIndependent`:
  positive-mass cancellation only for equal-mass antipodal pairs on $\mathbb{S}^n$, unified
  zero-sum criterion, and additivity on linearly dependent material vectors.
* `Papers.arxiv_2412_03080.MassCenterSystem.vec_op_mem_span`,
  `Papers.arxiv_2412_03080.MassCenterSystem.pointVec_op_mem_span`,
  `Papers.arxiv_2412_03080.MassCenterSystem.pointVec_op_eq_pointVec_add_of_eq_mass`,
  `Papers.arxiv_2412_03080.MassCenterSystem.toModelSpace_op_eq_toModelSpace_add_of_eq_mass`:
  geodesic-span containment and equal-mass midpoint theorem in all three geometries.
* `Papers.arxiv_2412_03080.canonicalMassCenterSystem`:
  the canonical additive mass center system $\mathcal{F}\{\mathbf{a}_1, \dots, \mathbf{a}_N\} =
  \mathbf{a}_1 + \dots + \mathbf{a}_N$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsections
  3.2–3.3 (`\label{prop33}`, lines 526–680).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Antipodal Map, Point Involutions, and Zero-Sum Cancellation -/

private lemma mem_modelSet_hyperbolic_of_bilin_neg {n : ℕ} {z : Ambient n}
    (hzz : ambientBilin .hyperbolic n z z = -1) {c : ModelSpace .hyperbolic n}
    (hzc : ambientBilin .hyperbolic n z c.val < 0) :
    z ∈ modelSet .hyperbolic n := by
  rw [mem_modelSet_hyperbolic]
  refine ⟨hzz, ?_⟩
  have hc_pos : 0 < c.val (Fin.last n) := c.last_val_pos_hyperbolic
  have hcs : ambientBilin .hyperbolic n z c.val =
      ⟪spatialCoords z, spatialCoords c.val⟫ - z (Fin.last n) * c.val (Fin.last n) := by
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_apply]
  have hnorm_c : ‖spatialCoords c.val‖ < c.val (Fin.last n) := by
    have hc1 := c.ambientBilin_val_self_hyperbolic
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
      TauCeti.minkowskiNormSq_def] at hc1
    exact (sq_lt_sq₀ (norm_nonneg _) hc_pos.le).mp (by linarith)
  have hnorm_z : ‖spatialCoords z‖ < |z (Fin.last n)| := by
    have hz1 := hzz
    rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
      TauCeti.minkowskiNormSq_def] at hz1
    exact (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs]; linarith)
  by_contra hz_nonpos
  push Not at hz_nonpos
  rw [abs_of_nonpos hz_nonpos] at hnorm_z
  have hprod := mul_lt_mul'' hnorm_z hnorm_c (norm_nonneg _) (norm_nonneg _)
  have hinner := (abs_le.mp (abs_real_inner_le_norm (spatialCoords z) (spatialCoords c.val))).1
  linarith

/-- Antipodal map $\iota_0(\mathbf{p}) = -\mathbf{p}$ on $\mathbb{S}^n$ as an intrinsic
isometry equivalence. -/
def antipodalIsometry (n : ℕ) : ModelSpace .spherical n ≃ᵢ ModelSpace .spherical n where
  toFun p := ⟨-p.val, by
    rw [mem_modelSet_spherical_iff_norm, norm_neg]; exact p.norm_val_spherical⟩
  invFun p := ⟨-p.val, by
    rw [mem_modelSet_spherical_iff_norm, norm_neg]; exact p.norm_val_spherical⟩
  left_inv p := ModelSpace.ext (neg_neg p.val)
  right_inv p := ModelSpace.ext (neg_neg p.val)
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq]
    congr 1
    simp only [map_neg, LinearMap.neg_apply, neg_neg]

@[simp, grind =] theorem val_antipodalIsometry {n : ℕ} (p : ModelSpace .spherical n) :
    (antipodalIsometry n p).val = -p.val := by rfl

/-- The antipodal map on $\mathbb{S}^n$ has no fixed points. -/
theorem antipodalIsometry_ne_self {n : ℕ} (p : ModelSpace .spherical n) :
    antipodalIsometry n p ≠ p := fun h ↦ by
  have hv := congrArg ModelSpace.val h
  rw [val_antipodalIsometry] at hv
  exact p.val_ne_zero (by
    ext i
    have hi := congrArg (fun x : Ambient n ↦ x i) hv
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
    linarith)

@[simp, grind =] theorem vec_mapIsometry_antipodalIsometry {n : ℕ}
    (a : MaterialVec .spherical n) :
    (MaterialVec.mapIsometry (antipodalIsometry n) a).vec = -a.vec := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MaterialVec.mapIsometry_of_ne_zero _ ha, MaterialVec.vec_ofMassPoint,
      val_antipodalIsometry, MaterialVec.val_toModelSpace, smul_neg,
      ← a.vec_eq_mass_smul_pointVec]

private def pointInvolutionVec {G : GeometryKind} {n : ℕ} (c : ModelSpace G n)
    (v : Ambient n) : Ambient n :=
  match G with
  | .euclidean => (2 : ℝ) • c.val - v
  | .spherical => (2 * ambientBilin .spherical n v c.val) • c.val - v
  | .hyperbolic => (-2 * ambientBilin .hyperbolic n v c.val) • c.val - v

private lemma pointInvolutionVec_mem_modelSet {G : GeometryKind} {n : ℕ} (c q : ModelSpace G n) :
    pointInvolutionVec c q.val ∈ modelSet G n := by
  cases G
  · rw [mem_modelSet_euclidean]
    simp only [pointInvolutionVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      c.last_val_euclidean, q.last_val_euclidean]; ring
  · rw [mem_modelSet_spherical]; dsimp [pointInvolutionVec]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      c.ambientBilin_val_self_spherical, q.ambientBilin_val_self_spherical,
      ambientBilin_comm .spherical c.val q.val]; ring
  · dsimp [pointInvolutionVec]
    refine mem_modelSet_hyperbolic_of_bilin_neg ?_ (c := c) ?_
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_hyperbolic, q.ambientBilin_val_self_hyperbolic,
        ambientBilin_comm .hyperbolic c.val q.val]; ring
    · have hle := ModelSpace.ambientBilin_hyperbolic_le_neg_one q c
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_hyperbolic]; linarith

private lemma pointInvolutionVec_involutive {G : GeometryKind} {n : ℕ} (c : ModelSpace G n)
    (v : Ambient n) : pointInvolutionVec c (pointInvolutionVec c v) = v := by
  cases G
  · dsimp [pointInvolutionVec]; module
  · dsimp [pointInvolutionVec]
    have hp : ambientBilin .spherical n
        ((2 * ambientBilin .spherical n v c.val) • c.val - v) c.val =
        ambientBilin .spherical n v c.val := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_spherical]; ring
    rw [hp]; module
  · dsimp [pointInvolutionVec]
    have hp : ambientBilin .hyperbolic n
        ((-2 * ambientBilin .hyperbolic n v c.val) • c.val - v) c.val =
        ambientBilin .hyperbolic n v c.val := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_hyperbolic]; ring
    rw [hp]; module

/-- Geodesic point reflection (involution $\iota_{\mathbf{c}}$) through a point
$\mathbf{c} \in \mathbb{X}^n$ as an intrinsic isometry equivalence. -/
def pointInvolution {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) :
    ModelSpace G n ≃ᵢ ModelSpace G n where
  toFun q := ⟨pointInvolutionVec c q.val, pointInvolutionVec_mem_modelSet c q⟩
  invFun q := ⟨pointInvolutionVec c q.val, pointInvolutionVec_mem_modelSet c q⟩
  left_inv q := ModelSpace.ext (pointInvolutionVec_involutive c q.val)
  right_inv q := ModelSpace.ext (pointInvolutionVec_involutive c q.val)
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    cases G
    · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq]; dsimp [pointInvolutionVec]
      have heq : ((2 : ℝ) • c.val - p.val) - ((2 : ℝ) • c.val - q.val) = -(p.val - q.val) := by
        module
      rw [heq, norm_neg]
    · rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq]; congr 1
      dsimp [pointInvolutionVec]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_spherical, ambientBilin_comm .spherical c.val]; ring
    · rw [ModelSpace.dist_hyperbolic_eq, ModelSpace.dist_hyperbolic_eq]; congr 1
      dsimp [pointInvolutionVec]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_hyperbolic, ambientBilin_comm .hyperbolic c.val]; ring

@[simp, grind =] theorem val_pointInvolution_euclidean {n : ℕ} (c q : ModelSpace .euclidean n) :
    (pointInvolution c q).val = (2 : ℝ) • c.val - q.val := by rfl

@[simp, grind =] theorem val_pointInvolution_spherical {n : ℕ} (c q : ModelSpace .spherical n) :
    (pointInvolution c q).val = (2 * ambientBilin .spherical n q.val c.val) • c.val - q.val := by
  rfl

@[simp, grind =] theorem val_pointInvolution_hyperbolic {n : ℕ}
    (c q : ModelSpace .hyperbolic n) :
    (pointInvolution c q).val =
      (-2 * ambientBilin .hyperbolic n q.val c.val) • c.val - q.val := by rfl

@[simp, grind =] theorem pointInvolution_self {G : GeometryKind} {n : ℕ} (c : ModelSpace G n) :
    pointInvolution c c = c := by
  apply ModelSpace.ext
  cases G
  · rw [val_pointInvolution_euclidean]; module
  · rw [val_pointInvolution_spherical, c.ambientBilin_val_self_spherical]; module
  · rw [val_pointInvolution_hyperbolic, c.ambientBilin_val_self_hyperbolic]; module

@[simp, grind =] theorem pointInvolution_apply_pointInvolution {G : GeometryKind} {n : ℕ}
    (c q : ModelSpace G n) : pointInvolution c (pointInvolution c q) = q :=
  ModelSpace.ext (pointInvolutionVec_involutive c q.val)

/-- In $\mathbb{E}^n$ and $\mathbb{H}^n$, `pointInvolution c` has `c` as its unique fixed point. -/
theorem pointInvolution_eq_self_iff_of_ne_spherical {G : GeometryKind} (hG : G ≠ .spherical)
    {n : ℕ} (c q : ModelSpace G n) :
    pointInvolution c q = q ↔ q = c := by
  refine ⟨fun h ↦ ModelSpace.ext ?_, fun h ↦ by rw [h, pointInvolution_self]⟩
  have hv := congrArg ModelSpace.val h
  cases G
  · rw [val_pointInvolution_euclidean] at hv
    ext i
    have hi := congrArg (fun x : Ambient n ↦ x i) hv
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
  · exact False.elim (hG rfl)
  · rw [val_pointInvolution_hyperbolic] at hv
    set β : ℝ := -ambientBilin .hyperbolic n q.val c.val
    have hqc : q.val = β • c.val := by
      ext i; have hi := congrArg (fun x : Ambient n ↦ x i) hv
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; dsimp [β]; linarith
    have hβ_pos : 0 < β := by
      have hq_pos := q.last_val_pos_hyperbolic
      have hc_pos := c.last_val_pos_hyperbolic
      rw [hqc, PiLp.smul_apply, smul_eq_mul] at hq_pos; nlinarith
    have hsq : β ^ 2 = 1 := by
      have hqq := q.ambientBilin_val_self_hyperbolic
      rw [hqc] at hqq
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        c.ambientBilin_val_self_hyperbolic] at hqq
      nlinarith
    have hβ1 : β = 1 := by nlinarith
    rw [hqc, hβ1, one_smul]

/-- In $\mathbb{S}^n$, the fixed points of `pointInvolution c` are precisely `c` and `-c`. -/
theorem pointInvolution_eq_self_iff_spherical {n : ℕ} (c q : ModelSpace .spherical n) :
    pointInvolution c q = q ↔ q = c ∨ q.val = -c.val := by
  constructor
  · intro h
    have hv := congrArg ModelSpace.val h
    rw [val_pointInvolution_spherical] at hv
    set α : ℝ := ambientBilin .spherical n q.val c.val
    have hqc : q.val = α • c.val := by
      ext i; have hi := congrArg (fun x : Ambient n ↦ x i) hv
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; dsimp [α]; linarith
    have hnorm : |α| = 1 := by
      have hq := q.norm_val_spherical
      rwa [hqc, norm_smul, c.norm_val_spherical, mul_one, Real.norm_eq_abs] at hq
    rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with hα | hα
    · exact Or.inl (ModelSpace.ext (by rw [hqc, hα, one_smul]))
    · exact Or.inr (by rw [hqc, hα, neg_one_smul])
  · rintro (rfl | hneg)
    · exact pointInvolution_self q
    · apply ModelSpace.ext
      rw [val_pointInvolution_spherical, hneg, map_neg, LinearMap.neg_apply,
        c.ambientBilin_val_self_spherical]; module

namespace MassCenterSystem

variable {G : GeometryKind} {n : ℕ}

private lemma op_eq_zero_of_spherical_vec_add_eq_zero (F : MassCenterSystem .spherical n)
    {a b : MaterialVec .spherical n} (hab : a.vec + b.vec = 0) :
    F.op a b = 0 := by
  have hb_eq : MaterialVec.mapIsometry (antipodalIsometry n) a = b :=
    MaterialVec.ext (by
      rw [vec_mapIsometry_antipodalIsometry]; exact (eq_neg_of_add_eq_zero_right hab).symm)
  have ha_eq : MaterialVec.mapIsometry (antipodalIsometry n) b = a :=
    MaterialVec.ext (by
      rw [vec_mapIsometry_antipodalIsometry]; exact (eq_neg_of_add_eq_zero_left hab).symm)
  have hfix : MaterialVec.mapIsometry (antipodalIsometry n) (F.op a b) = F.op a b := by
    rw [← F.mapIsometry_op, hb_eq, ha_eq, F.op_comm]
  apply MaterialVec.ext
  have hvec := congrArg MaterialVec.vec hfix
  rw [vec_mapIsometry_antipodalIsometry] at hvec
  ext i; have hi := congrArg (fun x : Ambient n ↦ x i) hvec
  simp only [PiLp.neg_apply, MaterialVec.vec_zero, PiLp.zero_apply] at hi ⊢; linarith

private lemma op_ofMassPoint_same (F : MassCenterSystem G n) {m₁ m₂ : ℝ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (p : ModelSpace G n) :
    F.op (MaterialVec.ofMassPoint m₁ hm₁ p) (MaterialVec.ofMassPoint m₂ hm₂ p) =
      MaterialVec.ofMassPoint (m₁ + m₂) (add_nonneg hm₁ hm₂) p := by
  have h1 : MaterialVec.ofMassPoint m₁ hm₁ p =
      MaterialVec.scaleNonneg m₁ hm₁ (MaterialVec.ofMassPoint 1 zero_le_one p) :=
    MaterialVec.ext (by simp)
  have h2 : MaterialVec.ofMassPoint m₂ hm₂ p =
      MaterialVec.scaleNonneg m₂ hm₂ (MaterialVec.ofMassPoint 1 zero_le_one p) :=
    MaterialVec.ext (by simp)
  rw [h1, h2, F.op_overlapping, MaterialVec.scaleNonneg_ofMassPoint]
  exact MaterialVec.ext (by simp)

/-- Positive-mass cancellation characterization: for material vectors $\mathbf{a}, \mathbf{b}$ with
positive masses, $\mathbf{a} \oplus \mathbf{b} = \mathbf{0}$ if and only if
$\mathbb{X}^n = \mathbb{S}^n$ and $\mathbf{a} + \mathbf{b} = \mathbf{0}$. -/
theorem op_eq_zero_iff_of_pos_mass (F : MassCenterSystem G n) {a b : MaterialVec G n}
    (ha : 0 < a.mass) (hb : 0 < b.mass) :
    F.op a b = 0 ↔ G = .spherical ∧ a.vec + b.vec = 0 := by
  have ha_ne : a ≠ 0 := (a.mass_pos_iff).mp ha
  have hb_ne : b ≠ 0 := (b.mass_pos_iff).mp hb
  constructor
  · intro h0
    let c : ModelSpace G n := a.toModelSpace ha_ne
    let g := pointInvolution c
    have ha_c : a = MaterialVec.ofMassPoint a.mass a.mass_nonneg c :=
      MaterialVec.ext (by
        rw [MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace]
        exact a.vec_eq_mass_smul_pointVec)
    have hga : MaterialVec.mapIsometry g a = a := by
      rw [ha_c, MaterialVec.mapIsometry_ofMassPoint, pointInvolution_self]
    have hop_gb : F.op a (MaterialVec.mapIsometry g b) = 0 := by
      calc F.op a (MaterialVec.mapIsometry g b)
          = F.op (MaterialVec.mapIsometry g a) (MaterialVec.mapIsometry g b) := by rw [hga]
        _ = MaterialVec.mapIsometry g (F.op a b) := F.mapIsometry_op g a b
        _ = 0 := by rw [h0, MaterialVec.mapIsometry_zero]
    have hgb_eq : MaterialVec.mapIsometry g b = b := by
      calc MaterialVec.mapIsometry g b
          = F.op (F.op a b) (MaterialVec.mapIsometry g b) := by rw [h0, F.op_zero_left]
        _ = F.op (F.op a (MaterialVec.mapIsometry g b)) b := by
              rw [F.op_assoc, F.op_comm b (MaterialVec.mapIsometry g b), ← F.op_assoc]
        _ = b := by rw [hop_gb, F.op_zero_left]
    have hfix_b : g (b.toModelSpace hb_ne) = b.toModelSpace hb_ne :=
      (MaterialVec.toModelSpace_mapIsometry g hb_ne).symm.trans (by congr 1)
    have hne_bc : b.toModelSpace hb_ne ≠ c := fun hbc ↦ by
      have hb_c : b = MaterialVec.ofMassPoint b.mass b.mass_nonneg c :=
        MaterialVec.ext (by
          rw [MaterialVec.vec_ofMassPoint, ← hbc, MaterialVec.val_toModelSpace]
          exact b.vec_eq_mass_smul_pointVec)
      have hop_sum : F.op a b =
          MaterialVec.ofMassPoint (a.mass + b.mass) (add_nonneg a.mass_nonneg b.mass_nonneg) c := by
        conv_lhs => rw [ha_c, hb_c]
        exact F.op_ofMassPoint_same a.mass_nonneg b.mass_nonneg c
      have hmass0 := congrArg MaterialVec.mass h0
      rw [hop_sum, MaterialVec.mass_ofMassPoint, MaterialVec.mass_zero] at hmass0; linarith
    have hG : G = .spherical := by
      by_contra hGs
      exact hne_bc ((pointInvolution_eq_self_iff_of_ne_spherical hGs c _).mp hfix_b)
    subst hG
    refine ⟨rfl, ?_⟩
    have hanti : (b.toModelSpace hb_ne).val = -c.val :=
      ((pointInvolution_eq_self_iff_spherical c _).mp hfix_b).resolve_left hne_bc
    have hmass_eq : a.mass = b.mass := by
      let pb := b.toModelSpace hb_ne
      have hb_pb : b = MaterialVec.ofMassPoint b.mass b.mass_nonneg pb :=
        MaterialVec.ext (by
          rw [MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace]
          exact b.vec_eq_mass_smul_pointVec)
      rcases le_total b.mass a.mass with hle | hle
      · set u := MaterialVec.ofMassPoint (a.mass - b.mass) (sub_nonneg.mpr hle) c
        set a' := MaterialVec.ofMassPoint b.mass hb.le c
        have ha_split : a = F.op u a' := by
          rw [F.op_ofMassPoint_same]
          exact MaterialVec.ext (by
            rw [MaterialVec.vec_ofMassPoint, sub_add_cancel, MaterialVec.val_toModelSpace]
            exact a.vec_eq_mass_smul_pointVec)
        have ha'b : F.op a' b = 0 := op_eq_zero_of_spherical_vec_add_eq_zero F (by
          rw [MaterialVec.vec_ofMassPoint, b.vec_eq_mass_smul_pointVec,
            ← MaterialVec.val_toModelSpace hb_ne, hanti, smul_neg, add_neg_cancel])
        have hu0 : u = 0 := by
          calc u = F.op u 0 := (F.op_zero_right u).symm
            _ = F.op u (F.op a' b) := by rw [ha'b]
            _ = F.op a b := by rw [← F.op_assoc, ← ha_split]
            _ = 0 := h0
        have hm := congrArg MaterialVec.mass hu0
        simp only [u, MaterialVec.mass_ofMassPoint, MaterialVec.mass_zero] at hm; linarith
      · set v := MaterialVec.ofMassPoint (b.mass - a.mass) (sub_nonneg.mpr hle) pb
        set b' := MaterialVec.ofMassPoint a.mass ha.le pb
        have hb_split : b = F.op b' v := by
          rw [F.op_ofMassPoint_same]
          exact MaterialVec.ext (by
            rw [MaterialVec.vec_ofMassPoint, add_sub_cancel, MaterialVec.val_toModelSpace]
            exact b.vec_eq_mass_smul_pointVec)
        have hab' : F.op a b' = 0 := op_eq_zero_of_spherical_vec_add_eq_zero F (by
          rw [a.vec_eq_mass_smul_pointVec, MaterialVec.vec_ofMassPoint, hanti,
            MaterialVec.val_toModelSpace, smul_neg, add_neg_cancel])
        have hv0 : v = 0 := by
          calc v = F.op 0 v := (F.op_zero_left v).symm
            _ = F.op (F.op a b') v := by rw [hab']
            _ = F.op a b := by rw [F.op_assoc, ← hb_split]
            _ = 0 := h0
        have hm := congrArg MaterialVec.mass hv0
        simp only [v, MaterialVec.mass_ofMassPoint, MaterialVec.mass_zero] at hm; linarith
    rw [a.vec_eq_mass_smul_pointVec, b.vec_eq_mass_smul_pointVec, hmass_eq,
      ← MaterialVec.val_toModelSpace hb_ne, hanti, MaterialVec.val_toModelSpace, smul_neg,
      add_neg_cancel]
  · rintro ⟨rfl, hab⟩; exact op_eq_zero_of_spherical_vec_add_eq_zero F hab

/-- Unified zero-sum criterion: for all material vectors $\mathbf{a}, \mathbf{b}$ in any geometry,
$\mathbf{a} \oplus \mathbf{b} = \mathbf{0} \iff \mathbf{a} + \mathbf{b} = \mathbf{0}$. -/
@[simp, grind =] theorem op_eq_zero_iff (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    F.op a b = 0 ↔ a + b = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [F.op_eq_zero_iff_of_pos_mass (a.mass_pos_iff.mpr ha) (b.mass_pos_iff.mpr hb)]
  refine ⟨fun ⟨_, h⟩ ↦ MaterialVec.ext h, fun hab ↦ ?_⟩
  have hvec : a.vec + b.vec = 0 := by simpa using congrArg MaterialVec.vec hab
  refine ⟨?_, hvec⟩
  cases G
  · exfalso
    have hma : 0 < a.vec (Fin.last n) := by
      rw [← MaterialVec.mass_euclidean]; exact a.mass_pos_iff.mpr ha
    have hmb : 0 < b.vec (Fin.last n) := by
      rw [← MaterialVec.mass_euclidean]; exact b.mass_pos_iff.mpr hb
    have hlast := congrArg (fun v : Ambient n ↦ v (Fin.last n)) hvec
    simp only [PiLp.add_apply, PiLp.zero_apply] at hlast; linarith
  · rfl
  · exfalso
    rcases (mem_materialCone_hyperbolic_iff.mp a.mem_cone).resolve_left
      (fun h0 ↦ ha (MaterialVec.ext h0)) with ⟨_, ha_last⟩
    rcases (mem_materialCone_hyperbolic_iff.mp b.mem_cone).resolve_left
      (fun h0 ↦ hb (MaterialVec.ext h0)) with ⟨_, hb_last⟩
    have hlast := congrArg (fun v : Ambient n ↦ v (Fin.last n)) hvec
    simp only [PiLp.add_apply, PiLp.zero_apply] at hlast; linarith

/-- Nonzero criterion for $\oplus$: $\mathbf{a} \oplus \mathbf{b} \neq \mathbf{0} \iff
\mathbf{a} + \mathbf{b} \neq \mathbf{0}$. -/
theorem op_ne_zero_iff (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    F.op a b ≠ 0 ↔ a + b ≠ 0 :=
  (F.op_eq_zero_iff a b).not

/-- Spherical antipodal additivity: if $\mathbf{a}, \mathbf{b} \in \mathbb{R}^+ \mathbb{S}^n
\setminus \{\mathbf{0}\}$ satisfy $[\mathbf{b}] = -[\mathbf{a}]$, then
$\mathbf{a} \oplus \mathbf{b} = \mathbf{a} + \mathbf{b}$. -/
theorem op_eq_add_of_pointVec_eq_neg (F : MassCenterSystem .spherical n)
    {a b : MaterialVec .spherical n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hanti : b.pointVec = -a.pointVec) :
    F.op a b = a + b := by
  have hma : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb : 0 < b.mass := b.mass_pos_iff.mpr hb
  let pa := a.toModelSpace ha
  let pb := b.toModelSpace hb
  rcases le_total b.mass a.mass with hle | hle
  · set u := MaterialVec.ofMassPoint (a.mass - b.mass) (sub_nonneg.mpr hle) pa
    set a' := MaterialVec.ofMassPoint b.mass hmb.le pa
    have ha_split : a = F.op u a' := by
      rw [F.op_ofMassPoint_same]
      exact MaterialVec.ext (by
        rw [MaterialVec.vec_ofMassPoint, sub_add_cancel, MaterialVec.val_toModelSpace]
        exact a.vec_eq_mass_smul_pointVec)
    have ha'b : F.op a' b = 0 := op_eq_zero_of_spherical_vec_add_eq_zero F (by
      rw [MaterialVec.vec_ofMassPoint, b.vec_eq_mass_smul_pointVec, hanti,
        MaterialVec.val_toModelSpace, smul_neg, add_neg_cancel])
    conv_lhs => rw [ha_split, F.op_assoc, ha'b, F.op_zero_right]
    apply MaterialVec.ext
    rw [MaterialVec.vec_ofMassPoint, MaterialVec.vec_add, a.vec_eq_mass_smul_pointVec,
      b.vec_eq_mass_smul_pointVec, hanti, MaterialVec.val_toModelSpace]; module
  · set v := MaterialVec.ofMassPoint (b.mass - a.mass) (sub_nonneg.mpr hle) pb
    set b' := MaterialVec.ofMassPoint a.mass hma.le pb
    have hb_split : b = F.op b' v := by
      rw [F.op_ofMassPoint_same]
      exact MaterialVec.ext (by
        rw [MaterialVec.vec_ofMassPoint, add_sub_cancel, MaterialVec.val_toModelSpace]
        exact b.vec_eq_mass_smul_pointVec)
    have hab' : F.op a b' = 0 := op_eq_zero_of_spherical_vec_add_eq_zero F (by
      rw [a.vec_eq_mass_smul_pointVec, MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace,
        hanti, smul_neg, add_neg_cancel])
    conv_lhs => rw [hb_split, ← F.op_assoc, hab', F.op_zero_left]
    apply MaterialVec.ext
    rw [MaterialVec.vec_ofMassPoint, MaterialVec.vec_add, a.vec_eq_mass_smul_pointVec,
      b.vec_eq_mass_smul_pointVec, MaterialVec.val_toModelSpace, hanti]; module

/-- If two material vectors $\mathbf{a}, \mathbf{b}$ are linearly dependent in $\mathbb{R}^{n+1}$,
then $\mathbf{a} \oplus \mathbf{b} = \mathbf{a} + \mathbf{b}$ in every geometry. -/
theorem op_eq_add_of_not_linearIndependent (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (hdep : ¬ LinearIndependent ℝ ![a.vec, b.vec]) :
    F.op a b = a + b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  rcases hdep with ⟨c, hc0, idx, hidx⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
  have hc1_ne : c 1 ≠ 0 := by
    fin_cases idx
    · intro h1; rw [h1, zero_smul, add_zero, smul_eq_zero] at hc0
      exact ha (MaterialVec.ext (hc0.resolve_left hidx))
    · exact hidx
  set r : ℝ := -(c 0 / c 1)
  have hb_eq : b.vec = r • a.vec := by
    have hmul : c 1 • b.vec = -(c 0 • a.vec) := eq_neg_of_add_eq_zero_right hc0
    calc b.vec = (c 1)⁻¹ • (c 1 • b.vec) := by rw [inv_smul_smul₀ hc1_ne]
      _ = (-((c 1)⁻¹ * c 0)) • a.vec := by rw [hmul, smul_neg, smul_smul, ← neg_smul]
      _ = r • a.vec := by congr 1; dsimp [r]; ring
  rcases le_or_gt 0 r with hr | hr
  · have hb_sc : b = MaterialVec.scaleNonneg r hr a :=
      MaterialVec.ext (hb_eq.trans (MaterialVec.vec_scaleNonneg r hr a).symm)
    have ha_sc : a = MaterialVec.scaleNonneg 1 zero_le_one a :=
      (MaterialVec.scaleNonneg_one_left a).symm
    calc F.op a b
        = F.op (MaterialVec.scaleNonneg 1 zero_le_one a) (MaterialVec.scaleNonneg r hr a) := by
            conv_lhs => rw [ha_sc, hb_sc]
      _ = MaterialVec.scaleNonneg (1 + r) (add_nonneg zero_le_one hr) a :=
            F.op_overlapping 1 r zero_le_one hr a
      _ = a + b := MaterialVec.ext (by
            rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_add, hb_eq, add_smul, one_smul])
  · cases G
    · exfalso
      have hma : 0 < a.vec (Fin.last n) := by
        rw [← MaterialVec.mass_euclidean]; exact a.mass_pos_iff.mpr ha
      have hmb : 0 < b.vec (Fin.last n) := by
        rw [← MaterialVec.mass_euclidean]; exact b.mass_pos_iff.mpr hb
      have hlast := congrArg (fun v : Ambient n ↦ v (Fin.last n)) hb_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at hlast; nlinarith
    · have hanti : b.pointVec = -a.pointVec := by
        have hr_ne : r ≠ 0 := hr.ne
        have hmass_b : b.mass = (-r) * a.mass := by
          rw [MaterialVec.mass_spherical, MaterialVec.mass_spherical, hb_eq, norm_smul,
            Real.norm_eq_abs, abs_of_neg hr]
        rw [MaterialVec.pointVec_of_ne_zero hb, MaterialVec.pointVec_of_ne_zero ha, hb_eq,
          hmass_b, smul_smul, ← neg_smul]
        congr 1
        have hma_ne : a.mass ≠ 0 := (a.mass_pos_iff.mpr ha).ne'
        field_simp [hr_ne, hma_ne]
      exact F.op_eq_add_of_pointVec_eq_neg ha hb hanti
    · exfalso
      rcases (mem_materialCone_hyperbolic_iff.mp a.mem_cone).resolve_left
        (fun h0 ↦ ha (MaterialVec.ext h0)) with ⟨_, ha_last⟩
      rcases (mem_materialCone_hyperbolic_iff.mp b.mem_cone).resolve_left
        (fun h0 ↦ hb (MaterialVec.ext h0)) with ⟨_, hb_last⟩
      have hlast := congrArg (fun v : Ambient n ↦ v (Fin.last n)) hb_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at hlast; nlinarith

end MassCenterSystem

/-! ### 2. 2-Plane Reflections, Geodesic Span Containment, and Equal-Mass Midpoint -/

private def planeProjLin {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    Ambient n →ₗ[ℝ] Ambient n := by
  classical
  cases G
  · let w : Ambient n := q.val - p.val
    let lLast : Ambient n →ₗ[ℝ] ℝ :=
      (LinearMap.proj (Fin.last n)).comp (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap
    let lBase : Ambient n →ₗ[ℝ] Ambient n := lLast.smulRight p.val
    let lDiff : Ambient n →ₗ[ℝ] Ambient n := LinearMap.id - lBase
    exact if w = 0 then lBase
      else lBase + ((⟪w, w⟫)⁻¹ • ((innerSL ℝ w).toLinearMap.comp lDiff)).smulRight w
  · let w : Ambient n := q.val - ambientBilin .spherical n q.val p.val • p.val
    let lp : Ambient n →ₗ[ℝ] Ambient n := (ambientBilin .spherical n p.val).smulRight p.val
    exact if w = 0 then lp
      else lp + ((ambientBilin .spherical n w w)⁻¹ • ambientBilin .spherical n w).smulRight w
  · let w : Ambient n := q.val + ambientBilin .hyperbolic n q.val p.val • p.val
    let lp : Ambient n →ₗ[ℝ] Ambient n := (-ambientBilin .hyperbolic n p.val).smulRight p.val
    exact if w = 0 then lp
      else lp + ((ambientBilin .hyperbolic n w w)⁻¹ • ambientBilin .hyperbolic n w).smulRight w

private lemma planeProjLin_nonEuclidean_props {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (p q : ModelSpace G n) :
    let P := planeProjLin p q
    P p.val = p.val ∧
    P q.val = q.val ∧
    (∀ x, P x ∈ Submodule.span ℝ {p.val, q.val}) ∧
    (∀ x, P (P x) = P x) ∧
    (∀ x y, ambientBilin G n ((2 : ℝ) • P x - x) ((2 : ℝ) • P y - y) = ambientBilin G n x y) := by
  classical
  have hp_mem : p.val ∈ Submodule.span ℝ {p.val, q.val} := Submodule.subset_span (by simp)
  have hq_mem : q.val ∈ Submodule.span ℝ {p.val, q.val} := Submodule.subset_span (by simp)
  cases G
  · exact False.elim (hG rfl)
  · dsimp only
    set w : Ambient n := q.val - ambientBilin .spherical n q.val p.val • p.val
    have hpp : ambientBilin .spherical n p.val p.val = 1 := p.ambientBilin_val_self_spherical
    have hpw : ambientBilin .spherical n p.val w = 0 := by
      simp only [w, map_sub, map_smul, hpp, ambientBilin_comm .spherical p.val q.val, smul_eq_mul]
      ring
    have hwp : ambientBilin .spherical n w p.val = 0 :=
      (ambientBilin_comm .spherical w p.val).trans hpw
    have hw_tan : w ∈ tangentSpaceAt p := (mem_tangentSpaceAt_spherical p w).mpr hwp
    have hw_span : w ∈ Submodule.span ℝ {p.val, q.val} :=
      Submodule.sub_mem _ hq_mem (Submodule.smul_mem _ _ hp_mem)
    by_cases hw0 : w = 0
    · have hP : ∀ x, planeProjLin p q x = ambientBilin .spherical n p.val x • p.val := fun x ↦ by
        dsimp only [planeProjLin]
        rw [show q.val - ambientBilin .spherical n q.val p.val • p.val = w from rfl]
        simp [hw0]
      have hq_eq : q.val = ambientBilin .spherical n q.val p.val • p.val := sub_eq_zero.mp hw0
      refine ⟨by rw [hP, hpp, one_smul],
        by rw [hP, ambientBilin_comm, ← hq_eq],
        fun x ↦ by rw [hP]; exact Submodule.smul_mem _ _ hp_mem,
        fun x ↦ by rw [hP, hP, map_smul, hpp, smul_eq_mul, mul_one],
        fun x y ↦ ?_⟩
      rw [hP x, hP y]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hpp,
        ambientBilin_comm .spherical x p.val]
      ring
    · have hww_ne : ambientBilin .spherical n w w ≠ 0 :=
        (ambientBilin_tangent_pos_of_ne_zero p hw_tan hw0).ne'
      have hP : ∀ x, planeProjLin p q x = ambientBilin .spherical n p.val x • p.val +
          ((ambientBilin .spherical n w w)⁻¹ * ambientBilin .spherical n w x) • w := fun x ↦ by
        dsimp only [planeProjLin]
        rw [show q.val - ambientBilin .spherical n q.val p.val • p.val = w from rfl]
        simp [hw0]
      have hPp : planeProjLin p q p.val = p.val := by
        rw [hP, hpp, one_smul, hwp, mul_zero, zero_smul, add_zero]
      have hPw : planeProjLin p q w = w := by
        rw [hP, hpw, zero_smul, zero_add, inv_mul_cancel₀ hww_ne, one_smul]
      have hPq : planeProjLin p q q.val = q.val := by
        have hq_d : q.val = w + ambientBilin .spherical n q.val p.val • p.val := by simp [w]
        conv_lhs => rw [hq_d]
        rw [map_add, map_smul, hPw, hPp, ← hq_d]
      refine ⟨hPp, hPq,
        fun x ↦ by
          rw [hP]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp_mem)
            (Submodule.smul_mem _ _ hw_span),
        fun x ↦ by
          conv_lhs => rw [hP x]
          rw [map_add, map_smul, map_smul, hPp, hPw, ← hP x],
        fun x y ↦ ?_⟩
      have horth_p : ∀ z, ambientBilin .spherical n p.val (planeProjLin p q z - z) = 0 :=
        fun z ↦ by
          rw [hP z, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpp, hpw]
          ring
      have horth_w : ∀ z, ambientBilin .spherical n w (planeProjLin p q z - z) = 0 := fun z ↦ by
        rw [hP z, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hwp, mul_zero,
          zero_add, mul_right_comm, inv_mul_cancel₀ hww_ne, one_mul, sub_self]
      have horth : ∀ u z, ambientBilin .spherical n (planeProjLin p q u)
          (planeProjLin p q z - z) = 0 := fun u z ↦ by
        rw [hP u, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, horth_p z, horth_w z]; ring
      set px := planeProjLin p q x
      set py := planeProjLin p q y
      set rx := px - x
      set ry := py - y
      have hx1 : (2 : ℝ) • px - x = px + rx := by dsimp [rx]; module
      have hy1 : (2 : ℝ) • py - y = py + ry := by dsimp [ry]; module
      have hx2 : x = px - rx := by dsimp [rx]; module
      have hy2 : y = py - ry := by dsimp [ry]; module
      have hxy : ambientBilin .spherical n px ry = 0 := horth x y
      have hyx : ambientBilin .spherical n rx py = 0 :=
        (ambientBilin_comm .spherical rx py).trans (horth y x)
      rw [hx1, hy1]; conv_rhs => rw [hx2, hy2]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hxy, hyx]
      ring
  · dsimp only
    set w : Ambient n := q.val + ambientBilin .hyperbolic n q.val p.val • p.val
    have hpp : ambientBilin .hyperbolic n p.val p.val = -1 := p.ambientBilin_val_self_hyperbolic
    have hpw : ambientBilin .hyperbolic n p.val w = 0 := by
      simp only [w, map_add, map_smul, hpp, ambientBilin_comm .hyperbolic p.val q.val, smul_eq_mul]
      ring
    have hwp : ambientBilin .hyperbolic n w p.val = 0 :=
      (ambientBilin_comm .hyperbolic w p.val).trans hpw
    have hw_tan : w ∈ tangentSpaceAt p := (mem_tangentSpaceAt_hyperbolic p w).mpr hwp
    have hw_span : w ∈ Submodule.span ℝ {p.val, q.val} :=
      Submodule.add_mem _ hq_mem (Submodule.smul_mem _ _ hp_mem)
    by_cases hw0 : w = 0
    · have hP : ∀ x, planeProjLin p q x = (-ambientBilin .hyperbolic n p.val x) • p.val :=
        fun x ↦ by
          dsimp only [planeProjLin]
          rw [show q.val + ambientBilin .hyperbolic n q.val p.val • p.val = w from rfl]
          simp [hw0]
      have hq_eq : q.val = (-ambientBilin .hyperbolic n q.val p.val) • p.val := by
        have := eq_neg_of_add_eq_zero_left hw0; rwa [← neg_smul] at this
      refine ⟨by rw [hP, hpp, neg_neg, one_smul],
        by rw [hP, ambientBilin_comm, ← hq_eq],
        fun x ↦ by rw [hP]; exact Submodule.smul_mem _ _ hp_mem,
        fun x ↦ by rw [hP, hP, map_smul, hpp, smul_eq_mul]; congr 1; ring,
        fun x y ↦ ?_⟩
      rw [hP x, hP y]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hpp,
        ambientBilin_comm .hyperbolic x p.val]
      ring
    · have hww_ne : ambientBilin .hyperbolic n w w ≠ 0 :=
        (ambientBilin_tangent_pos_of_ne_zero p hw_tan hw0).ne'
      have hP : ∀ x, planeProjLin p q x = (-ambientBilin .hyperbolic n p.val x) • p.val +
          ((ambientBilin .hyperbolic n w w)⁻¹ * ambientBilin .hyperbolic n w x) • w := fun x ↦ by
        dsimp only [planeProjLin]
        rw [show q.val + ambientBilin .hyperbolic n q.val p.val • p.val = w from rfl]
        simp [hw0]
      have hPp : planeProjLin p q p.val = p.val := by
        rw [hP, hpp, neg_neg, one_smul, hwp, mul_zero, zero_smul, add_zero]
      have hPw : planeProjLin p q w = w := by
        rw [hP, hpw, neg_zero, zero_smul, zero_add, inv_mul_cancel₀ hww_ne, one_smul]
      have hPq : planeProjLin p q q.val = q.val := by
        have hq_d : q.val = w - ambientBilin .hyperbolic n q.val p.val • p.val := by simp [w]
        conv_lhs => rw [hq_d]
        rw [map_sub, map_smul, hPw, hPp, ← hq_d]
      refine ⟨hPp, hPq,
        fun x ↦ by
          rw [hP]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp_mem)
            (Submodule.smul_mem _ _ hw_span),
        fun x ↦ by
          conv_lhs => rw [hP x]
          rw [map_add, map_smul, map_smul, hPp, hPw, ← hP x],
        fun x y ↦ ?_⟩
      have horth_p : ∀ z, ambientBilin .hyperbolic n p.val (planeProjLin p q z - z) = 0 :=
        fun z ↦ by
          rw [hP z, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpp, hpw]
          ring
      have horth_w : ∀ z, ambientBilin .hyperbolic n w (planeProjLin p q z - z) = 0 := fun z ↦ by
        rw [hP z, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hwp, mul_zero,
          zero_add, mul_right_comm, inv_mul_cancel₀ hww_ne, one_mul, sub_self]
      have horth : ∀ u z, ambientBilin .hyperbolic n (planeProjLin p q u)
          (planeProjLin p q z - z) = 0 := fun u z ↦ by
        rw [hP u, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, horth_p z, horth_w z]; ring
      set px := planeProjLin p q x
      set py := planeProjLin p q y
      set rx := px - x
      set ry := py - y
      have hx1 : (2 : ℝ) • px - x = px + rx := by dsimp [rx]; module
      have hy1 : (2 : ℝ) • py - y = py + ry := by dsimp [ry]; module
      have hx2 : x = px - rx := by dsimp [rx]; module
      have hy2 : y = py - ry := by dsimp [ry]; module
      have hxy : ambientBilin .hyperbolic n px ry = 0 := horth x y
      have hyx : ambientBilin .hyperbolic n rx py = 0 :=
        (ambientBilin_comm .hyperbolic rx py).trans (horth y x)
      rw [hx1, hy1]; conv_rhs => rw [hx2, hy2]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hxy, hyx]
      ring

private lemma planeProjLin_euclidean_props {n : ℕ} (p q : ModelSpace .euclidean n) :
    let P := planeProjLin p q
    P p.val = p.val ∧
    P q.val = q.val ∧
    (∀ x, (P x) (Fin.last n) = x (Fin.last n)) ∧
    (∀ x, P x ∈ Submodule.span ℝ {p.val, q.val}) ∧
    (∀ x, P (P x) = P x) ∧
    (∀ u v : ModelSpace .euclidean n,
      ‖((2 : ℝ) • P u.val - u.val) - ((2 : ℝ) • P v.val - v.val)‖ = ‖u.val - v.val‖) := by
  classical
  dsimp only
  set w : Ambient n := q.val - p.val
  have hw_last : w (Fin.last n) = 0 := by simp [w, p.last_val_euclidean, q.last_val_euclidean]
  have hp_mem : p.val ∈ Submodule.span ℝ {p.val, q.val} := Submodule.subset_span (by simp)
  have hw_span : w ∈ Submodule.span ℝ {p.val, q.val} :=
    Submodule.sub_mem _ (Submodule.subset_span (by simp)) hp_mem
  by_cases hw0 : w = 0
  · have hP : ∀ x, planeProjLin p q x = x (Fin.last n) • p.val := fun x ↦ by
      dsimp only [planeProjLin]
      rw [show q.val - p.val = w from rfl]
      simp [hw0]
    have hq_eq : q.val = p.val := sub_eq_zero.mp hw0
    refine ⟨by rw [hP, p.last_val_euclidean, one_smul],
      by rw [hq_eq, hP, p.last_val_euclidean, one_smul],
      fun x ↦ by simp [hP, p.last_val_euclidean],
      fun x ↦ by rw [hP]; exact Submodule.smul_mem _ _ hp_mem,
      fun x ↦ by simp [hP, p.last_val_euclidean], fun u v ↦ ?_⟩
    rw [hP u.val, hP v.val, u.last_val_euclidean, v.last_val_euclidean, one_smul]
    have heq : ((2 : ℝ) • p.val - u.val) - ((2 : ℝ) • p.val - v.val) = -(u.val - v.val) := by
      module
    rw [heq, norm_neg]
  · have hww_ne : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw0
    have hP : ∀ x, planeProjLin p q x = x (Fin.last n) • p.val +
        ((⟪w, w⟫)⁻¹ * ⟪w, x - x (Fin.last n) • p.val⟫) • w := fun x ↦ by
      dsimp only [planeProjLin]
      rw [show q.val - p.val = w from rfl]
      simp [hw0]
    have hPp : planeProjLin p q p.val = p.val := by
      rw [hP, p.last_val_euclidean, one_smul, sub_self, inner_zero_right, mul_zero, zero_smul,
        add_zero]
    have hPw : planeProjLin p q w = w := by
      rw [hP, hw_last, zero_smul, zero_add, sub_zero, inv_mul_cancel₀ hww_ne, one_smul]
    have hPq : planeProjLin p q q.val = q.val := by
      have hq_d : q.val = p.val + w := by simp [w]
      conv_lhs => rw [hq_d]; rw [map_add, hPp, hPw, ← hq_d]
    refine ⟨hPp, hPq,
      fun x ↦ by simp [hP, p.last_val_euclidean, hw_last],
      fun x ↦ by
        rw [hP]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp_mem)
          (Submodule.smul_mem _ _ hw_span),
      fun x ↦ by
        conv_lhs => rw [hP x]; rw [map_add, map_smul, map_smul, hPp, hPw, ← hP x],
      fun u v ↦ ?_⟩
    set d : Ambient n := u.val - v.val
    have hd_last : d (Fin.last n) = 0 := by simp [d, u.last_val_euclidean, v.last_val_euclidean]
    have hPd : planeProjLin p q d = ((⟪w, w⟫)⁻¹ * ⟪w, d⟫) • w := by
      rw [hP d, hd_last, zero_smul, zero_add, sub_zero]
    have hdiff : ((2 : ℝ) • planeProjLin p q u.val - u.val) -
        ((2 : ℝ) • planeProjLin p q v.val - v.val) = (2 : ℝ) • planeProjLin p q d - d := by
      have : planeProjLin p q u.val - planeProjLin p q v.val = planeProjLin p q d :=
        (map_sub (planeProjLin p q) u.val v.val).symm
      rw [← this]; dsimp [d]; module
    rw [hdiff, hPd, smul_smul]
    have hortho_refl : ∀ (w₀ e : Ambient n), ⟪w₀, w₀⟫ ≠ 0 →
        ‖(2 * ((⟪w₀, w₀⟫)⁻¹ * ⟪w₀, e⟫)) • w₀ - e‖ ^ 2 = ‖e‖ ^ 2 := fun w₀ e h0 ↦ by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm w₀ e]
      field_simp [h0]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hortho_refl w d hww_ne)

/-- Geodesic reflection across the 2-plane $\mathrm{Span}\{\mathbf{p}, \mathbf{q}\} \subseteq
\mathbb{R}^{n+1}$ spanned by two model points $\mathbf{p}, \mathbf{q} \in \mathbb{X}^n$,
realized as an intrinsic isometry equivalence whose fixed-point set in $\mathbb{X}^n$ is
$\mathrm{Span}\{\mathbf{p}, \mathbf{q}\} \cap \mathbb{X}^n$. -/
def planeReflection {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    ModelSpace G n ≃ᵢ ModelSpace G n := by
  have hmem : ∀ r : ModelSpace G n,
      (2 : ℝ) • planeProjLin p q r.val - r.val ∈ modelSet G n := fun r ↦ by
    cases G
    · rcases planeProjLin_euclidean_props p q with ⟨_, _, hlast, _, _, _⟩
      rw [mem_modelSet_euclidean]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlast r.val, r.last_val_euclidean]
      ring
    · rcases planeProjLin_nonEuclidean_props (by decide) p q with ⟨_, _, _, _, hbilin⟩
      rw [mem_modelSet_spherical, hbilin r.val r.val, r.ambientBilin_val_self_spherical]
    · rcases planeProjLin_nonEuclidean_props (by decide) p q with ⟨hPp, _, _, _, hbilin⟩
      refine mem_modelSet_hyperbolic_of_bilin_neg
        (by rw [hbilin r.val r.val, r.ambientBilin_val_self_hyperbolic]) (c := p) ?_
      have hp_fix : (2 : ℝ) • planeProjLin p q p.val - p.val = p.val := by rw [hPp]; module
      rw [← hp_fix, hbilin r.val p.val]
      exact lt_of_le_of_lt (ModelSpace.ambientBilin_hyperbolic_le_neg_one r p) (by norm_num)
  have hinv : ∀ r : ModelSpace G n,
      (2 : ℝ) • planeProjLin p q ((2 : ℝ) • planeProjLin p q r.val - r.val) -
        ((2 : ℝ) • planeProjLin p q r.val - r.val) = r.val := fun r ↦ by
    have hidem : planeProjLin p q (planeProjLin p q r.val) = planeProjLin p q r.val := by
      cases G
      · exact (planeProjLin_euclidean_props p q).2.2.2.2.1 r.val
      · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.2.2.1 r.val
      · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.2.2.1 r.val
    rw [map_sub, map_smul, hidem]; module
  exact
    { toFun := fun r ↦ ⟨(2 : ℝ) • planeProjLin p q r.val - r.val, hmem r⟩
      invFun := fun r ↦ ⟨(2 : ℝ) • planeProjLin p q r.val - r.val, hmem r⟩
      left_inv := fun r ↦ ModelSpace.ext (hinv r)
      right_inv := fun r ↦ ModelSpace.ext (hinv r)
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        cases G
        · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq]
          exact (planeProjLin_euclidean_props p q).2.2.2.2.2 u v
        · rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq]; congr 1
          exact (planeProjLin_nonEuclidean_props (by decide) p q).2.2.2.2 u.val v.val
        · rw [ModelSpace.dist_hyperbolic_eq, ModelSpace.dist_hyperbolic_eq]; congr 1
          exact congrArg Neg.neg
            ((planeProjLin_nonEuclidean_props (by decide) p q).2.2.2.2 u.val v.val) }

@[simp, grind =] theorem planeReflection_left {G : GeometryKind} {n : ℕ}
    (p q : ModelSpace G n) : planeReflection p q p = p := by
  apply ModelSpace.ext
  change (2 : ℝ) • planeProjLin p q p.val - p.val = p.val
  have hPp : planeProjLin p q p.val = p.val := by
    cases G
    · exact (planeProjLin_euclidean_props p q).1
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).1
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).1
  rw [hPp]; module

@[simp, grind =] theorem planeReflection_right {G : GeometryKind} {n : ℕ}
    (p q : ModelSpace G n) : planeReflection p q q = q := by
  apply ModelSpace.ext
  change (2 : ℝ) • planeProjLin p q q.val - q.val = q.val
  have hPq : planeProjLin p q q.val = q.val := by
    cases G
    · exact (planeProjLin_euclidean_props p q).2.1
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.1
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.1
  rw [hPq]; module

/-- Fixed-point characterization of `planeReflection p q`: a point `r : ModelSpace G n` is fixed
if and only if `r.val ∈ Submodule.span ℝ {p.val, q.val}`. -/
theorem planeReflection_eq_self_iff {G : GeometryKind} {n : ℕ} (p q r : ModelSpace G n) :
    planeReflection p q r = r ↔ r.val ∈ Submodule.span ℝ {p.val, q.val} := by
  constructor
  · intro h
    have hv : (2 : ℝ) • planeProjLin p q r.val - r.val = r.val := congrArg ModelSpace.val h
    have heq : r.val = planeProjLin p q r.val := by
      ext i; have hi := congrArg (fun x : Ambient n ↦ x i) hv
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
    rw [heq]
    cases G
    · exact (planeProjLin_euclidean_props p q).2.2.2.1 r.val
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.2.1 r.val
    · exact (planeProjLin_nonEuclidean_props (by decide) p q).2.2.1 r.val
  · intro hmem
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨α, β, hαβ⟩
    obtain ⟨L, hL, _⟩ := exists_linearMap_of_isometryEquiv (planeReflection p q)
    apply ModelSpace.ext
    rw [hL r, ← hαβ, map_add, map_smul, map_smul, ← hL p, ← hL q,
      planeReflection_left, planeReflection_right]

namespace MassCenterSystem

variable {G : GeometryKind} {n : ℕ}

/-- Geodesic span containment: for any two material vectors
$\mathbf{a}, \mathbf{b} \in \mathbb{R}^+ \mathbb{X}^n$,
$\mathbf{a} \oplus \mathbf{b} \in \mathrm{Span}\{\mathbf{a}, \mathbf{b}\}$. -/
theorem vec_op_mem_span (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    (F.op a b).vec ∈ Submodule.span ℝ {a.vec, b.vec} := by
  by_cases ha : a = 0
  · subst ha; rw [F.op_zero_left]; exact Submodule.subset_span (by simp)
  by_cases hb : b = 0
  · subst hb; rw [F.op_zero_right]; exact Submodule.subset_span (by simp)
  by_cases hop : F.op a b = 0
  · rw [hop, MaterialVec.vec_zero]; exact Submodule.zero_mem _
  let p := a.toModelSpace ha
  let q := b.toModelSpace hb
  let g := planeReflection p q
  have hga : MaterialVec.mapIsometry g a = a := by
    rw [MaterialVec.mapIsometry_of_ne_zero g ha]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, planeReflection_left, MaterialVec.val_toModelSpace,
        ← a.vec_eq_mass_smul_pointVec])
  have hgb : MaterialVec.mapIsometry g b = b := by
    rw [MaterialVec.mapIsometry_of_ne_zero g hb]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, planeReflection_right, MaterialVec.val_toModelSpace,
        ← b.vec_eq_mass_smul_pointVec])
  have hfix : g ((F.op a b).toModelSpace hop) = (F.op a b).toModelSpace hop := by
    have h1 : MaterialVec.mapIsometry g (F.op a b) = F.op a b := by
      rw [← F.mapIsometry_op, hga, hgb]
    exact (MaterialVec.toModelSpace_mapIsometry g hop).symm.trans (by congr 1)
  have hspan_pq := (planeReflection_eq_self_iff p q _).mp hfix
  have hsub : Submodule.span ℝ {p.val, q.val} ≤ Submodule.span ℝ {a.vec, b.vec} := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [(F.op a b).vec_eq_mass_smul_pointVec, ← MaterialVec.val_toModelSpace hop]
  exact Submodule.smul_mem _ _ (hsub hspan_pq)

/-- Bracket-level geodesic span containment: when $\mathbf{a} + \mathbf{b} \neq \mathbf{0}$,
$[\mathbf{a} \oplus \mathbf{b}] \in \mathrm{Span}\{[\mathbf{a}], [\mathbf{b}]\}$. -/
theorem pointVec_op_mem_span (F : MassCenterSystem G n) {a b : MaterialVec G n}
    (hab : a + b ≠ 0) :
    (F.op a b).pointVec ∈ Submodule.span ℝ {a.pointVec, b.pointVec} := by
  have hop : F.op a b ≠ 0 := (F.op_ne_zero_iff a b).mpr hab
  have hsub : Submodule.span ℝ {a.vec, b.vec} ≤ Submodule.span ℝ {a.pointVec, b.pointVec} := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [a.vec_eq_mass_smul_pointVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [b.vec_eq_mass_smul_pointVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [MaterialVec.pointVec_of_ne_zero hop]
  exact Submodule.smul_mem _ _ (hsub (F.vec_op_mem_span a b))

private lemma pointInvolution_midpoint_swap {G : GeometryKind} {n : ℕ}
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hmass : a.mass = b.mass)
    (hab : a + b ≠ 0) :
    pointInvolution ((a + b).toModelSpace hab) (a.toModelSpace ha) = b.toModelSpace hb := by
  set m := a.mass
  have hm_pos : 0 < m := a.mass_pos_iff.mpr ha
  set p := a.toModelSpace ha
  set q := b.toModelSpace hb
  set mPt := (a + b).toModelSpace hab
  have hab_vec : (a + b).vec = m • (p.val + q.val) := by
    rw [MaterialVec.vec_add, a.vec_eq_mass_smul_pointVec, b.vec_eq_mass_smul_pointVec, ← hmass,
      MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace, smul_add]
  apply ModelSpace.ext
  cases G
  · rw [val_pointInvolution_euclidean]
    have hm_sum : (a + b).mass = 2 * m := by
      rw [MaterialVec.mass_euclidean, MaterialVec.vec_add, PiLp.add_apply,
        ← MaterialVec.mass_euclidean, ← MaterialVec.mass_euclidean, ← hmass]; ring
    have hmPt : mPt.val = (2 : ℝ)⁻¹ • (p.val + q.val) := by
      rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hab, hab_vec, hm_sum,
        smul_smul]; congr 1; field_simp [hm_pos.ne']
    rw [hmPt]; module
  · rw [val_pointInvolution_spherical]
    set M := (a + b).mass
    have hM_pos : 0 < M := (a + b).mass_pos_iff.mpr hab
    have hM_sq : M ^ 2 = 2 * m ^ 2 * (1 + ambientBilin .spherical n p.val q.val) := by
      have h1 := (a + b).ambientBilin_vec_self (by decide)
      rw [deltaSign_spherical, one_mul, hab_vec] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ambientBilin_add_self,
        p.ambientBilin_val_self_spherical, q.ambientBilin_val_self_spherical] at h1
      dsimp [M]; linarith
    have hmPt : mPt.val = (m / M) • (p.val + q.val) := by
      rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hab, hab_vec, smul_smul]
      dsimp [M]; ring_nf
    rw [hmPt, map_smul, map_add, smul_eq_mul, p.ambientBilin_val_self_spherical, smul_smul]
    have hcoeff : 2 * (m / M * (1 + ambientBilin .spherical n p.val q.val)) * (m / M) = 1 := by
      have hnum : 2 * (m / M * (1 + ambientBilin .spherical n p.val q.val)) * (m / M) =
          (2 * m ^ 2 * (1 + ambientBilin .spherical n p.val q.val)) / M ^ 2 := by ring
      rw [hnum, ← hM_sq, div_self (pow_ne_zero 2 hM_pos.ne')]
    rw [hcoeff, one_smul]; module
  · rw [val_pointInvolution_hyperbolic]
    set M := (a + b).mass
    have hM_pos : 0 < M := (a + b).mass_pos_iff.mpr hab
    have hM_sq : M ^ 2 = 2 * m ^ 2 * (1 - ambientBilin .hyperbolic n p.val q.val) := by
      have h1 := (a + b).ambientBilin_vec_self (by decide)
      rw [deltaSign_hyperbolic, hab_vec] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ambientBilin_add_self,
        p.ambientBilin_val_self_hyperbolic, q.ambientBilin_val_self_hyperbolic] at h1
      dsimp [M]; linarith
    have hmPt : mPt.val = (m / M) • (p.val + q.val) := by
      rw [MaterialVec.val_toModelSpace, MaterialVec.pointVec_of_ne_zero hab, hab_vec, smul_smul]
      dsimp [M]; ring_nf
    rw [hmPt, map_smul, map_add, smul_eq_mul, p.ambientBilin_val_self_hyperbolic, smul_smul]
    have hcoeff : -2 * (m / M * (-1 + ambientBilin .hyperbolic n p.val q.val)) * (m / M) = 1 := by
      have hnum : -2 * (m / M * (-1 + ambientBilin .hyperbolic n p.val q.val)) * (m / M) =
          (2 * m ^ 2 * (1 - ambientBilin .hyperbolic n p.val q.val)) / M ^ 2 := by ring
      rw [hnum, ← hM_sq, div_self (pow_ne_zero 2 hM_pos.ne')]
    rw [hcoeff, one_smul]; module

private lemma fixed_by_midpoint_involution (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hmass : a.mass = b.mass)
    (hab : a + b ≠ 0) (hop : F.op a b ≠ 0) :
    pointInvolution ((a + b).toModelSpace hab) ((F.op a b).toModelSpace hop) =
      (F.op a b).toModelSpace hop := by
  let g := pointInvolution ((a + b).toModelSpace hab)
  have hswap := pointInvolution_midpoint_swap ha hb hmass hab
  have hga : MaterialVec.mapIsometry g a = b := by
    rw [MaterialVec.mapIsometry_of_ne_zero g ha]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, hswap, MaterialVec.val_toModelSpace, hmass,
        ← b.vec_eq_mass_smul_pointVec])
  have hgb : MaterialVec.mapIsometry g b = a := by
    rw [← hga, MaterialVec.mapIsometry_of_ne_zero g ha, MaterialVec.mapIsometry_ofMassPoint,
      pointInvolution_apply_pointInvolution]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace, ← a.vec_eq_mass_smul_pointVec])
  have hop_fix : MaterialVec.mapIsometry g (F.op a b) = F.op a b := by
    rw [← F.mapIsometry_op, hga, hgb, F.op_comm]
  exact (MaterialVec.toModelSpace_mapIsometry g hop).symm.trans (by congr 1)

/-- Equal-mass midpoint property: if $m_{\mathbf{a}} = m_{\mathbf{b}}$ and
$\mathbf{a} + \mathbf{b} \neq \mathbf{0}$, then
$[\mathbf{a} \oplus \mathbf{b}] = [\mathbf{a} + \mathbf{b}]$. -/
theorem pointVec_op_eq_pointVec_add_of_eq_mass (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (hmass : a.mass = b.mass) (hab : a + b ≠ 0) :
    (F.op a b).pointVec = (a + b).pointVec := by
  have ha : a ≠ 0 := fun h0 ↦ hab (by
    subst h0; simp only [MaterialVec.mass_zero] at hmass
    rw [(b.mass_eq_zero_iff).mp hmass.symm, add_zero])
  have hb : b ≠ 0 := fun h0 ↦ hab (by
    subst h0; simp only [MaterialVec.mass_zero] at hmass
    rw [(a.mass_eq_zero_iff).mp hmass, add_zero])
  have hop : F.op a b ≠ 0 := (F.op_ne_zero_iff a b).mpr hab
  have hfix := fixed_by_midpoint_involution F ha hb hmass hab hop
  by_cases hGs : G ≠ .spherical
  · have heq := congrArg ModelSpace.val
      ((pointInvolution_eq_self_iff_of_ne_spherical hGs _ _).mp hfix)
    rwa [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace] at heq
  · push Not at hGs; subst hGs
    set m := a.mass
    have hm_pos : 0 < m := a.mass_pos_iff.mpr ha
    set p := a.toModelSpace ha
    set q := b.toModelSpace hb
    set u : Ambient n := p.val + q.val
    have hu_ne : u ≠ 0 := fun h0 ↦ hab (MaterialVec.ext (by
      rw [MaterialVec.vec_add, a.vec_eq_mass_smul_pointVec, b.vec_eq_mass_smul_pointVec, ← hmass,
        ← smul_add, ← MaterialVec.val_toModelSpace ha, ← MaterialVec.val_toModelSpace hb]
      change m • u = 0; rw [h0, smul_zero]))
    have hpu_pos : 0 < 1 + ⟪p.val, q.val⟫ := by
      have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      rw [← real_inner_self_eq_norm_sq] at hsq
      dsimp [u] at hsq
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm p.val q.val,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.norm_val_spherical,
        q.norm_val_spherical, one_pow] at hsq
      linarith
    let chord : ℝ → Ambient n := fun t ↦ (1 - t) • p.val + t • q.val
    have hchord_u : ∀ t : ℝ, ⟪chord t, u⟫ = 1 + ⟪p.val, q.val⟫ := fun t ↦ by
      simp only [chord, u, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_comm p.val q.val, real_inner_self_eq_norm_sq, p.norm_val_spherical,
        q.norm_val_spherical]; ring
    have hchord_ne : ∀ t : ℝ, chord t ≠ 0 := fun t h0 ↦ by
      have h := hchord_u t; rw [h0, inner_zero_left] at h; linarith
    let qt : ℝ → ModelSpace .spherical n := fun t ↦
      ⟨‖chord t‖⁻¹ • chord t, by
        rw [mem_modelSet_spherical_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hchord_ne t))]⟩
    let bt : ℝ → MaterialVec .spherical n := fun t ↦ MaterialVec.ofMassPoint m hm_pos.le (qt t)
    have hbt_cont : Continuous bt := by
      rw [(MaterialVec.isInducing_vec .spherical n).continuous_iff]
      have hchord_cont : Continuous chord :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hqt_cont : Continuous (fun t : ℝ ↦ (qt t).val) :=
        ((continuous_norm.comp hchord_cont).inv₀
          (fun t ↦ norm_ne_zero_iff.mpr (hchord_ne t))).smul hchord_cont
      have heq_vec : MaterialVec.vec ∘ bt = fun t : ℝ ↦ m • (qt t).val :=
        funext fun t ↦ MaterialVec.vec_ofMassPoint m hm_pos.le (qt t)
      rw [heq_vec]; exact hqt_cont.const_smul m
    have hab_t_u : ∀ t : ℝ, 0 < ⟪(a + bt t).vec, u⟫ := fun t ↦ by
      have hnorm_pos : 0 < ‖chord t‖ := norm_pos_iff.mpr (hchord_ne t)
      rw [MaterialVec.vec_add, a.vec_eq_mass_smul_pointVec, MaterialVec.vec_ofMassPoint,
        ← MaterialVec.val_toModelSpace ha, inner_add_left, real_inner_smul_left,
        real_inner_smul_left]
      have hpu : ⟪p.val, u⟫ = 1 + ⟪p.val, q.val⟫ := by simpa [chord] using hchord_u 0
      have hqtu : ⟪(qt t).val, u⟫ = ‖chord t‖⁻¹ * (1 + ⟪p.val, q.val⟫) := by
        dsimp [qt]; rw [real_inner_smul_left, hchord_u t]
      rw [hpu, hqtu]; positivity
    have hab_t_ne : ∀ t : ℝ, a + bt t ≠ 0 := fun t h0 ↦ by
      have h := hab_t_u t; rw [h0, MaterialVec.vec_zero, inner_zero_left] at h; linarith
    have hpt_u_pos : ∀ t : ℝ, 0 < ⟪(a + bt t).pointVec, u⟫ := fun t ↦ by
      have hmab_pos : 0 < (a + bt t).mass := (a + bt t).mass_pos_iff.mpr (hab_t_ne t)
      rw [MaterialVec.pointVec_of_ne_zero (hab_t_ne t), real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hmab_pos) (hab_t_u t)
    let φ : ℝ → ℝ := fun t ↦ ⟪(F.op a (bt t)).vec, u⟫
    have hφ_cont : Continuous φ :=
      ((MaterialVec.continuous_vec .spherical n).comp
        (F.continuous_op_comp continuous_const hbt_cont)).inner continuous_const
    have hφ_ne : ∀ t : ℝ, φ t ≠ 0 := fun t ↦ by
      have hmass_bt : (bt t).mass = m := MaterialVec.mass_ofMassPoint m hm_pos.le (qt t)
      have hbt_ne : bt t ≠ 0 := (bt t).mass_pos_iff.mp (hmass_bt.symm ▸ hm_pos)
      have hop_t : F.op a (bt t) ≠ 0 := (F.op_ne_zero_iff a (bt t)).mpr (hab_t_ne t)
      have hfix_t := fixed_by_midpoint_involution F ha hbt_ne hmass_bt.symm (hab_t_ne t) hop_t
      have hmop_pos : 0 < (F.op a (bt t)).mass := (F.op a (bt t)).mass_pos_iff.mpr hop_t
      dsimp [φ]
      rw [(F.op a (bt t)).vec_eq_mass_smul_pointVec, real_inner_smul_left]
      rcases (pointInvolution_eq_self_iff_spherical _ _).mp hfix_t with heq | hneg
      · have hpv := congrArg ModelSpace.val heq
        rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace] at hpv
        rw [hpv]; exact (mul_pos hmop_pos (hpt_u_pos t)).ne'
      · rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace] at hneg
        rw [hneg, inner_neg_left]; linarith [mul_pos hmop_pos (hpt_u_pos t)]
    have hbt0 : bt 0 = a := by
      have hqt0 : qt 0 = p := ModelSpace.ext (by simp [qt, chord, p.norm_val_spherical])
      rw [show bt 0 = MaterialVec.ofMassPoint m hm_pos.le (qt 0) from rfl, hqt0]
      exact MaterialVec.ext (by
        rw [MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace]
        exact a.vec_eq_mass_smul_pointVec.symm)
    have hφ0_pos : 0 < φ 0 := by
      dsimp [φ]
      have ha1 : a = MaterialVec.scaleNonneg 1 zero_le_one a :=
        (MaterialVec.scaleNonneg_one_left a).symm
      have hop_aa : F.op a a = MaterialVec.scaleNonneg 2 (by norm_num) a := by
        conv_lhs => rw [ha1]
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
          F.op_overlapping 1 1 zero_le_one zero_le_one a
      rw [hbt0, hop_aa, MaterialVec.vec_scaleNonneg, a.vec_eq_mass_smul_pointVec,
        ← MaterialVec.val_toModelSpace ha, real_inner_smul_left, real_inner_smul_left]
      have hpu : ⟪p.val, u⟫ = 1 + ⟪p.val, q.val⟫ := by simpa [chord] using hchord_u 0
      rw [hpu]; positivity
    have hbt1 : bt 1 = b := by
      have hqt1 : qt 1 = q := ModelSpace.ext (by simp [qt, chord, q.norm_val_spherical])
      rw [show bt 1 = MaterialVec.ofMassPoint m hm_pos.le (qt 1) from rfl, hqt1]
      exact MaterialVec.ext (by
        rw [MaterialVec.vec_ofMassPoint, hmass, MaterialVec.val_toModelSpace]
        exact b.vec_eq_mass_smul_pointVec.symm)
    have hφ1_pos : 0 < φ 1 := by
      by_contra hle; push Not at hle
      have hlt : φ 1 < 0 := lt_of_le_of_ne hle (hφ_ne 1)
      rcases intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨hlt.le, hφ0_pos.le⟩ with
        ⟨t, _, ht0⟩
      exact hφ_ne t ht0
    rcases (pointInvolution_eq_self_iff_spherical _ _).mp hfix with heq | hneg
    · have hpv := congrArg ModelSpace.val heq
      rwa [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace] at hpv
    · exfalso
      rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace] at hneg
      have h1 : φ 1 = -(F.op a b).mass * ⟪(a + bt 1).pointVec, u⟫ := by
        dsimp [φ]
        rw [hbt1, (F.op a b).vec_eq_mass_smul_pointVec, hneg, real_inner_smul_left,
          inner_neg_left, ← hbt1]; ring
      have hmop_pos : 0 < (F.op a b).mass := (F.op a b).mass_pos_iff.mpr hop
      linarith [mul_pos hmop_pos (hpt_u_pos 1)]

/-- `ModelSpace`-valued equal-mass midpoint theorem: if $m_{\mathbf{a}} = m_{\mathbf{b}}$ and
$\mathbf{a} + \mathbf{b} \neq \mathbf{0}$, then
$[\mathbf{a} \oplus \mathbf{b}] = [\mathbf{a} + \mathbf{b}]$ in `ModelSpace G n`. -/
theorem toModelSpace_op_eq_toModelSpace_add_of_eq_mass (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (hmass : a.mass = b.mass) (hab : a + b ≠ 0)
    (hop : F.op a b ≠ 0 := (F.op_ne_zero_iff a b).mpr hab) :
    (F.op a b).toModelSpace hop = (a + b).toModelSpace hab := by
  apply ModelSpace.ext
  rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
  exact F.pointVec_op_eq_pointVec_add_of_eq_mass hmass hab

end MassCenterSystem

/-! ### 3. Existence of the Canonical Mass Center System -/

/-- The canonical additive mass center system
$\mathcal{F}\{\mathbf{a}_1, \dots, \mathbf{a}_N\} = \mathbf{a}_1 + \dots + \mathbf{a}_N$ on
$\mathbb{X}^n$, valid for every geometry `G` and every dimension `n : ℕ`. -/
def canonicalMassCenterSystem (G : GeometryKind) (n : ℕ) : MassCenterSystem G n where
  eval {_} _ a := ∑ i, a i
  single_point f := Fin.sum_univ_one f
  overlapping r₁ r₂ hr₁ hr₂ a := by
    rw [Fin.sum_univ_two]; exact MaterialVec.scaleNonneg_add r₁ r₂ hr₁ hr₂ a
  perm_partition {N m} hm1 hmN σ a := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hperm : (∑ i : Fin N, a i) = ∑ i : Fin N, a (σ i) := (Equiv.sum_comp σ a).symm
    rw [hperm]
    let e : Fin (m + (N - m)) ≃ Fin N := (Fin.castOrderIso (by omega)).toEquiv
    rw [← Equiv.sum_comp e (fun k ↦ a (σ k)), Fin.sum_univ_add]
    congr 1
  isometry_invariant _ g a := (MaterialVec.mapIsometry_sum g Finset.univ a).symm
  continuous_pair a b ha hb := by
    have heq : (fun t ↦ ∑ i : Fin 2, ![a t, b t] i) = fun t ↦ a t + b t := by
      ext t; simp [Fin.sum_univ_two]
    rw [heq]; exact ha.add hb

theorem canonicalMassCenterSystem_def (G : GeometryKind) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) :
    (canonicalMassCenterSystem G n).eval hN a = ∑ i, a i := by rfl

@[simp, grind =] theorem canonicalMassCenterSystem_eval {G : GeometryKind} {n N : ℕ}
    (hN : 1 ≤ N) (a : Fin N → MaterialVec G n) :
    (canonicalMassCenterSystem G n).eval hN a = ∑ i, a i := by rfl

@[simp, grind =] theorem canonicalMassCenterSystem_op {G : GeometryKind} {n : ℕ}
    (a b : MaterialVec G n) :
    (canonicalMassCenterSystem G n).op a b = a + b := by
  rw [MassCenterSystem.op_def, canonicalMassCenterSystem_eval]
  simp [Fin.sum_univ_two]

end Papers.arxiv_2412_03080
