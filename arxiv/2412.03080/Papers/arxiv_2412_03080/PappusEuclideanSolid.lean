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

public import Papers.arxiv_2412_03080.PappusEuclideanFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Euclidean Pappus Solid, Proposition 9, and Proposition 10

Bundled structure `EuclideanPappusSolid` for a Euclidean Pappus solid
$\mathcal{P}[\mathbf{c}(t), L_t, \theta_t] \subseteq \mathbb{E}^{m+1}$ laminated along a
$C^1$ arclength-parametrized centroid curve $\mathbf{c} : [a, b] \to \mathbb{E}^{m+1}$,
canonical geometric fields (`tVec`, `nVec`, `basisVec`, `polarVec`, `cosSlant`, `slantAngleAt`,
`leaf`, `solid`, `curveDensity`), and leaf coordinate-integral identities (Propositions 9 and 10)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.EuclideanPappusSolid`: Euclidean Pappus solid structure.
* `Papers.arxiv_2412_03080.EuclideanPappusSolid.tVec`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.nVec`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.polarVec`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.cosSlant`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.slantAngleAt`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.leaf`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.solid`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.curveDensity`: geometric accessors and induced
  1D curve density $\tilde{\rho}$.
* `Papers.arxiv_2412_03080.EuclideanPappusSolid.prop9_centeredMass_smul_c_eq_integral`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.leaf_integral_coord_eq_zero`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.leaf_integral_eq_centeredMass`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.leaf_integral_eq_totalMass`,
  `Papers.arxiv_2412_03080.EuclideanPappusSolid.leaf_integral_abs_normalSpeed_eq`:
  Proposition 9, Proposition 10, and normal-speed weighted leaf integral.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  5.1 (lines 1543–1572) and Subsection 5.3 (Propositions 9–10 `\label{pro8}`, lines 2022–2058).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. `EuclideanPappusSolid` Structure and Geometric Accessors -/

/-- A **Euclidean Pappus solid** $\mathcal{P}[\mathbf{c}(t), L_t, \theta_t] \subseteq
\mathbb{E}^{m+1}$ laminated along an arclength-parametrized $C^1$ centroid curve
$\mathbf{c} : [a, b] \to \mathbb{E}^{m+1}$ by hyperplanar sections $L_t$ with nonnegative mass
density $\rho$ and Lebesgue-null singular sets `Z_leaf t` and `Z_solid`. -/
structure EuclideanPappusSolid (m : ℕ) where
  /-- Left endpoint of the arclength parameter interval $[a, b]$. -/
  a : ℝ
  /-- Right endpoint of the arclength parameter interval $[a, b]$. -/
  b : ℝ
  /-- Interval ordering $a \le b$. -/
  hab : a ≤ b
  /-- Arclength-parametrized centroid curve $\mathbf{c} : \mathbb{R} \to \mathbb{E}^{m+1}$. -/
  c : ℝ → ModelSpace .euclidean (m + 1)
  /-- Velocity vector field $\mathbf{c}' : \mathbb{R} \to \mathbb{R}^{m+2}$ along $[a, b]$. -/
  cDeriv : ℝ → Ambient (m + 1)
  /-- Differentiability of `fun s ↦ (c s).val` within $[a, b]$ with derivative `cDeriv t`. -/
  hc_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ (c s).val) (cDeriv t) (Icc a b) t
  /-- Continuity of $\mathbf{c}'$ on $[a, b]$. -/
  hcDeriv_cont : ContinuousOn cDeriv (Icc a b)
  /-- Injectivity of the centroid curve on the open interval $(a, b)$. -/
  hc_inj : InjOn c (Ioo a b)
  /-- Moving orthonormal basis $F_t = [\mathbf{n}(t), \mathbf{n}_1(t), \dots, \mathbf{n}_m(t),
  \mathbb{E}_{m+2}]$. -/
  F : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ
  /-- Entrywise derivative matrix $F_t'$ of the moving basis along $[a, b]$. -/
  FDeriv : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ
  /-- Differentiability of every entry of $F_t$ within $[a, b]$. -/
  hF_deriv : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s ↦ F s i j) (FDeriv t i j) (Icc a b) t
  /-- Continuity of $F_t'$ on $[a, b]$. -/
  hFDeriv_cont : ContinuousOn FDeriv (Icc a b)
  /-- Orthonormality $(F_t)^T F_t = I_{m+2}$ for all $t \in [a, b]$. -/
  hF_orth : ∀ t ∈ Icc a b, IsJOrthonormal .euclidean (F t)
  /-- Last column of $F_t$ equals $\mathbb{E}_{m+2}$ for all $t \in [a, b]$. -/
  hF_last : ∀ t ∈ Icc a b, colVec (F t) (Fin.last (m + 1)) = eucLastBasis m
  /-- Velocity $\mathbf{t}(t) = \mathbf{c}'(t)$ lies in $T_{\mathbf{c}(t)}\mathbb{E}^{m+1}$. -/
  ht_tan : ∀ t ∈ Icc a b, cDeriv t ∈ tangentSpaceAt (c t)
  /-- Unit-speed arclength normalization $\langle \mathbf{t}(t), \mathbf{t}(t) \rangle = 1$. -/
  ht_unit : ∀ t ∈ Icc a b, ⟪cDeriv t, cDeriv t⟫ = 1
  /-- Orientation convention $\langle \mathbf{t}(t), \mathbf{n}(t) \rangle \ge 0$ on $[a, b]$. -/
  hpolar_nonneg : ∀ t ∈ Icc a b, 0 ≤ ⟪cDeriv t, colVec (F t) 0⟫
  /-- Leaf parameter domain $D_t \subseteq \mathbb{R}^m$ for each $t \in \mathbb{R}$. -/
  D : ℝ → Set (Fin m → ℝ)
  /-- Measurability of $\Omega = \{u \mid u_0 \in [a, b] \wedge
  (u_1, \dots, u_m) \in D_{u_0}\}$. -/
  hΩ_meas : MeasurableSet {u : Fin (m + 1) → ℝ | u 0 ∈ Icc a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)}
  /-- Leaf singular null set $Z_{\mathrm{leaf}}(t) \subseteq \mathbb{R}^m$ for each $t$. -/
  Z_leaf : ℝ → Set (Fin m → ℝ)
  /-- Measurability of $Z_{\mathrm{leaf}}(t)$ for each $t \in (a, b)$. -/
  hZ_leaf_meas : ∀ t ∈ Ioo a b, MeasurableSet (Z_leaf t)
  /-- Leaf singular set has $m$-dimensional Lebesgue measure zero on $D_t$. -/
  hZ_leaf_vol : ∀ t ∈ Ioo a b, volume (D t ∩ Z_leaf t) = 0
  /-- Solid singular null set $Z_{\mathrm{solid}} \subseteq \mathbb{R}^{m+1}$. -/
  Z_solid : Set (Fin (m + 1) → ℝ)
  /-- Measurability of $Z_{\mathrm{solid}}$. -/
  hZ_solid_meas : MeasurableSet Z_solid
  /-- Solid singular set has $(m+1)$-dimensional Lebesgue measure zero on $\Omega$. -/
  hZ_solid_vol : volume
    ({u : Fin (m + 1) → ℝ | u 0 ∈ Icc a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} ∩ Z_solid) = 0
  /-- Regularity of the Pappus parametrization on the interior regular locus. -/
  hsolid_reg : ∀ u ∈ {u : Fin (m + 1) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} \
    Z_solid, Injective (fderiv ℝ (eucPappusAmbientParam c F) u)
  /-- Injectivity of the Pappus parametrization on the interior regular locus. -/
  hsolid_inj : InjOn (eucPappusSolidParam c F)
    ({u : Fin (m + 1) → ℝ | u 0 ∈ Ioo a b ∧ (fun i ↦ u i.succ) ∈ D (u 0)} \ Z_solid)
  /-- Non-sign-changing normal speed across each regular leaf for $t \in (a, b)$. -/
  hspeed_sign : ∀ t ∈ Ioo a b,
    (∀ x ∈ D t \ Z_leaf t, 0 ≤ eucNormalSpeed (cDeriv t) (F t) (FDeriv t) x) ∨
      (∀ x ∈ D t \ Z_leaf t, eucNormalSpeed (cDeriv t) (F t) (FDeriv t) x ≤ 0)
  /-- Nonnegative mass density $\rho : \mathbb{E}^{m+1} \to \mathbb{R}$. -/
  ρ : ModelSpace .euclidean (m + 1) → ℝ
  /-- Nonnegativity of $\rho$ on the solid $\mathcal{P}$. -/
  hρ_nonneg : ∀ x ∈ ⋃ t ∈ Icc a b, eucLeafParam (c t) (F t) '' D t, 0 ≤ ρ x
  /-- Boundedness of the Pappus solid $\mathcal{P}$ in $\mathbb{E}^{m+1}$. -/
  hsolid_bdd : IsBounded (⋃ t ∈ Icc a b, eucLeafParam (c t) (F t) '' D t)
  /-- Integrability of $\rho$ on the solid $\mathcal{P}$ under $\mu_{\mathrm{HE}}[m+1]$. -/
  hρ_solid_int : IntegrableOn ρ (⋃ t ∈ Icc a b, eucLeafParam (c t) (F t) '' D t) μHE[m + 1]
  /-- Integrability of $\rho$ on each interior leaf $L_t$ ($t \in (a, b)$). -/
  hρ_leaf_int : ∀ t ∈ Ioo a b, IntegrableOn ρ (eucLeafParam (c t) (F t) '' D t) μHE[m]
  /-- Leaf mass-center condition along $(a, b)$. -/
  hleaf_centroid : ∀ (t : ℝ) (ht : t ∈ Ioo a b),
    manifoldIntegralVec .euclidean m (eucLeafParam (c t) (F t) '' D t) ρ =
      manifoldCenteredMass .euclidean m (eucLeafParam (c t) (F t) '' D t) ρ
        (fun x hx ↦ hρ_nonneg x (mem_biUnion (Ioo_subset_Icc_self ht) hx)) • (c t).val

namespace EuclideanPappusSolid

variable {m : ℕ} (P : EuclideanPappusSolid m)

/-- Unit velocity vector $\mathbf{t}(t) = \mathbf{c}'(t)$. -/
def tVec (t : ℝ) : Ambient (m + 1) := P.cDeriv t
theorem tVec_def (t : ℝ) : P.tVec t = P.cDeriv t := by rfl
/-- Unit normal vector $\mathbf{n}(t)$ from column `0` of `P.F t`. -/
def nVec (t : ℝ) : Ambient (m + 1) := colVec (P.F t) 0
theorem nVec_def (t : ℝ) : P.nVec t = colVec (P.F t) 0 := by rfl
/-- Tangential basis vector $\mathbf{n}_i(t)$ from column `i.castSucc.succ` of `P.F t`. -/
def basisVec (t : ℝ) (i : Fin m) : Ambient (m + 1) := colVec (P.F t) i.castSucc.succ
theorem basisVec_def (t : ℝ) (i : Fin m) : P.basisVec t i = colVec (P.F t) i.castSucc.succ := by
  rfl
/-- Bundled `PolarVector (P.c t)` with normal `P.nVec t` for `t ∈ Icc P.a P.b`. -/
def polarVec {t : ℝ} (ht : t ∈ Icc P.a P.b) : PolarVector (P.c t) where
  vec := P.nVec t
  mem_tangent := by
    rw [mem_tangentSpaceAt_euclidean, P.nVec_def, colVec_apply]
    exact (row_last_eq_of_isJOrthonormal_euclidean (P.hF_orth t ht) (P.hF_last t ht) 0).trans
      (ite_eq_right_iff.mpr fun h ↦ False.elim ((Fin.castSucc_ne_last (0 : Fin (m + 1))) h))
  unit_bilin := ((isJOrthonormal_iff_cols .euclidean (P.F t)).mp (P.hF_orth t ht) 0 0).trans
    (gramMatrix_apply_castSucc_castSucc .euclidean 0)
@[simp, grind =] theorem vec_polarVec {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    (P.polarVec ht).vec = P.nVec t := by rfl
/-- Slant cosine $\cos \theta_t = \langle \mathbf{t}(t), \mathbf{n}(t) \rangle$. -/
def cosSlant (t : ℝ) : ℝ := ⟪P.tVec t, P.nVec t⟫
theorem cosSlant_def (t : ℝ) : P.cosSlant t = ⟪P.tVec t, P.nVec t⟫ := by rfl
/-- Slant angle $\theta_t = \arccos(\langle \mathbf{t}(t), \mathbf{n}(t) \rangle) \in
[0, \pi/2]$. -/
def slantAngleAt (t : ℝ) : ℝ := Real.arccos (P.cosSlant t)
theorem slantAngleAt_def (t : ℝ) : P.slantAngleAt t = Real.arccos (P.cosSlant t) := by rfl
theorem slantAngleAt_eq_slantAngle {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.slantAngleAt t = slantAngle (P.polarVec ht) (P.tVec t) := by
  have ht_unit : ambientBilin .euclidean (m + 1) (P.tVec t) (P.tVec t) = 1 := by
    rw [ambientBilin_euclidean, P.tVec_def]; exact P.ht_unit t ht
  rw [slantAngleAt_def, slantAngle_def, slantCos_eq_abs_ambientBilin (P.polarVec ht) ht_unit,
    ambientBilin_euclidean, vec_polarVec, abs_of_nonneg (by
      rw [P.tVec_def, P.nVec_def]; exact P.hpolar_nonneg t ht), cosSlant_def]
@[simp, grind =] theorem cos_slantAngleAt {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    Real.cos (P.slantAngleAt t) = P.cosSlant t := by
  have ht_unit : ambientBilin .euclidean (m + 1) (P.tVec t) (P.tVec t) = 1 := by
    rw [ambientBilin_euclidean, P.tVec_def]; exact P.ht_unit t ht
  have ht_tan : P.tVec t ∈ tangentSpaceAt (P.c t) := P.ht_tan t ht
  rw [P.slantAngleAt_eq_slantAngle ht,
    (cos_slantAngle_eq_abs_ambientBilin (P.polarVec ht) ht_tan ht_unit).1,
    ambientBilin_euclidean, vec_polarVec, abs_of_nonneg (by
      rw [P.tVec_def, P.nVec_def]; exact P.hpolar_nonneg t ht), cosSlant_def]
theorem cosSlant_nonneg {t : ℝ} (ht : t ∈ Icc P.a P.b) : 0 ≤ P.cosSlant t := P.hpolar_nonneg t ht
/-- Connection matrix $\Lambda_t = (F_t)^T F_t'$ of `P`. -/
def frameConn (t : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  frameConnMatrix .euclidean (P.F t) (P.FDeriv t)
theorem frameConn_def (t : ℝ) :
    P.frameConn t = frameConnMatrix .euclidean (P.F t) (P.FDeriv t) := by rfl
/-- Normal speed factor $\cos\theta_t + \sum_{i < m} \alpha_i x_i$ of `P`. -/
def normalSpeed (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  eucNormalSpeed (P.cDeriv t) (P.F t) (P.FDeriv t) x
theorem normalSpeed_eq_eucNormalSpeed (t : ℝ) (x : Fin m → ℝ) :
    P.normalSpeed t x = eucNormalSpeed (P.cDeriv t) (P.F t) (P.FDeriv t) x := by rfl
theorem normalSpeed_def (t : ℝ) (x : Fin m → ℝ) : P.normalSpeed t x =
    P.cosSlant t + ∑ i : Fin m, frameAlpha .euclidean (P.F t) (P.FDeriv t) i * x i := by
  rw [normalSpeed_eq_eucNormalSpeed, eucNormalSpeed_def, cosSlant_def, tVec_def, nVec_def]
/-- Adapted Euclidean leaf parametrization `x ↦ eucLeafParam (P.c t) (P.F t) x`. -/
def leafParam (t : ℝ) (x : Fin m → ℝ) : ModelSpace .euclidean (m + 1) :=
  eucLeafParam (P.c t) (P.F t) x
theorem leafParam_def (t : ℝ) (x : Fin m → ℝ) :
    P.leafParam t x = eucLeafParam (P.c t) (P.F t) x := by rfl
/-- Hyperplanar section $L_t \subseteq \mathbb{E}^{m+1}$ (`∅` outside `[a, b]`). -/
def leaf (t : ℝ) : Set (ModelSpace .euclidean (m + 1)) := by
  classical exact if t ∈ Icc P.a P.b then P.leafParam t '' P.D t else ∅
theorem leaf_of_mem_Icc {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.leaf t = P.leafParam t '' P.D t := by classical simp [leaf, ht]
theorem leaf_of_notMem_Icc {t : ℝ} (ht : t ∉ Icc P.a P.b) : P.leaf t = ∅ := by
  classical simp [leaf, ht]
/-- Every leaf $L_t$ ($t \in [a, b]$) lies in the Euclidean hyperplane through `P.c t` with
normal `P.nVec t`: `⟪r.val - (P.c t).val, P.nVec t⟫ = 0`. -/
theorem leaf_subset_hyperplane {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    P.leaf t ⊆ {r : ModelSpace .euclidean (m + 1) | ⟪r.val - (P.c t).val, P.nVec t⟫ = 0} := by
  rw [P.leaf_of_mem_Icc ht]; rintro _ ⟨x, _, rfl⟩
  rw [Set.mem_ofPred_eq, P.leafParam_def,
    val_eucLeafParam_of_isJOrthonormal (P.c t) (P.hF_orth t ht) (P.hF_last t ht) x, P.nVec_def]
  exact (eucLeafAmbientParam_mem_modelSet (P.c t) (P.hF_orth t ht) (P.hF_last t ht) x).2
/-- Parameter domain $\Omega \subseteq \mathbb{R}^{m+1}$ of the Euclidean Pappus solid. -/
def solidDomain : Set (Fin (m + 1) → ℝ) :=
  {u | u 0 ∈ Icc P.a P.b ∧ (fun i ↦ u i.succ) ∈ P.D (u 0)}
theorem solidDomain_def :
    P.solidDomain = {u | u 0 ∈ Icc P.a P.b ∧ (fun i ↦ u i.succ) ∈ P.D (u 0)} := by rfl
/-- Model-space parametrization `u ↦ eucPappusSolidParam P.c P.F u` of `P`. -/
def pappusParam (u : Fin (m + 1) → ℝ) : ModelSpace .euclidean (m + 1) :=
  eucPappusSolidParam P.c P.F u
theorem pappusParam_def (u : Fin (m + 1) → ℝ) :
    P.pappusParam u = eucPappusSolidParam P.c P.F u := by rfl
/-- The Euclidean Pappus solid $\mathcal{P} = \bigcup_{t \in [a, b]} L_t \subseteq
\mathbb{E}^{m+1}$. -/
def solid : Set (ModelSpace .euclidean (m + 1)) :=
  ⋃ t ∈ Icc P.a P.b, P.leafParam t '' P.D t
theorem solid_def : P.solid = ⋃ t ∈ Icc P.a P.b, P.leafParam t '' P.D t := by rfl
theorem solid_eq_biUnion_leaf : P.solid = ⋃ t ∈ Icc P.a P.b, P.leaf t := by
  rw [solid_def]; exact iUnion₂_congr fun t ht ↦ (P.leaf_of_mem_Icc ht).symm
theorem solid_eq_image_solidDomain : P.solid = P.pappusParam '' P.solidDomain := by
  ext x; rw [solid_def, P.solidDomain_def]
  simp only [mem_iUnion, mem_image, pappusParam_def, eucPappusSolidParam_def, leafParam_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, φ, hφ, rfl⟩
    exact ⟨Fin.cons t φ, ⟨by simpa using ht, by simpa using hφ⟩, by simp⟩
  · rintro ⟨u, ⟨hu0, hus⟩, rfl⟩; exact ⟨u 0, hu0, fun i ↦ u i.succ, hus, rfl⟩
theorem leaf_subset_solid (t : ℝ) : P.leaf t ⊆ P.solid := by
  by_cases ht : t ∈ Icc P.a P.b
  · rw [P.leaf_of_mem_Icc ht, solid_def]
    exact subset_biUnion_of_mem (u := fun s ↦ P.leafParam s '' P.D s) ht
  · rw [P.leaf_of_notMem_Icc ht]; exact empty_subset _
theorem rho_nonneg_leaf (t : ℝ) : ∀ x ∈ P.leaf t, 0 ≤ P.ρ x :=
  fun x hx ↦ P.hρ_nonneg x (P.leaf_subset_solid t hx)
/-- Measurability of $D_t$ for every $t \in [a, b]$, deduced as a slice of `P.hΩ_meas`. -/
theorem measurableSet_D {t : ℝ} (ht : t ∈ Icc P.a P.b) : MeasurableSet (P.D t) := by
  rw [show P.D t = (fun φ : Fin m → ℝ ↦ (Fin.cons t φ : Fin (m + 1) → ℝ)) ⁻¹' P.solidDomain by
    ext φ; simp [solidDomain_def, mem_Icc.mp ht]]
  exact P.hΩ_meas.preimage
    (measurable_pi_iff.mpr fun k ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) k)
/-- Induced 1D density $\tilde{\rho}$ along the centroid curve $\mathbf{c}([a, b])$. -/
def curveDensity (x : ModelSpace .euclidean (m + 1)) : ℝ := by
  classical
  exact if h : ∃ t ∈ Ioo P.a P.b, P.c t = x then
    manifoldCenteredMass .euclidean m (P.leaf (Classical.choose h)) P.ρ
      (P.rho_nonneg_leaf (Classical.choose h)) * P.cosSlant (Classical.choose h)
  else if h' : ∃ t ∈ Icc P.a P.b, P.c t = x then
    manifoldCenteredMass .euclidean m (P.leaf (Classical.choose h')) P.ρ
      (P.rho_nonneg_leaf (Classical.choose h')) * P.cosSlant (Classical.choose h')
  else 0
theorem curveDensity_c_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo P.a P.b) : P.curveDensity (P.c t) =
    manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  classical
  have hex : ∃ s ∈ Ioo P.a P.b, P.c s = P.c t := ⟨t, ht, rfl⟩
  simp only [curveDensity, hex, ↓reduceDIte]
  exact congrArg (fun s ↦ manifoldCenteredMass .euclidean m (P.leaf s) P.ρ
    (P.rho_nonneg_leaf s) * P.cosSlant s)
    (P.hc_inj (Classical.choose_spec hex).1 ht (Classical.choose_spec hex).2)

/-! ### 2. Propositions 9 and 10 -/

/-- **Proposition 9**: for every interior leaf $L_t$ ($t \in (a, b)$),
$m_{\mathrm{cen}}(L_t, \rho)\,\mathbf{c}(t) = \int_{L_t} \rho \mathbf{r}\, \mathrm{d}V_m$. -/
theorem prop9_centeredMass_smul_c_eq_integral {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) • (P.c t).val =
      ∫ r in P.leaf t, P.ρ r • r.val ∂μHE[m] := by
  have ht_cc : t ∈ Icc P.a P.b := Ioo_subset_Icc_self ht
  have hL_eq : P.leaf t = P.leafParam t '' P.D t := P.leaf_of_mem_Icc ht_cc
  have hLP_eq : P.leafParam t = eucLeafParam (P.c t) (P.F t) := funext (P.leafParam_def t)
  conv_rhs => rw [← manifoldIntegralVec_def, hL_eq, hLP_eq, P.hleaf_centroid t ht]
  simp only [manifoldCenteredMass_def]; congr 2; exact MaterialVec.ext (by simp [hL_eq, hLP_eq])

private lemma leaf_coord_integrable_and_integral {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    (IntegrableOn (fun x ↦ P.ρ (P.leafParam t x)) (P.D t) volume ∧
      ∫ x in P.D t, P.ρ (P.leafParam t x) =
        manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t)) ∧
    ∀ i : Fin m,
      IntegrableOn (fun x ↦ P.ρ (P.leafParam t x) * x i) (P.D t) volume ∧
      ∫ x in P.D t, P.ρ (P.leafParam t x) * x i = 0 := by
  have ht_cc := Ioo_subset_Icc_self ht; have hF := P.hF_orth t ht_cc
  have hval_pt (x : Fin m → ℝ) :
      (P.leafParam t x).val = eucLeafAmbientParam (P.c t) (P.F t) x := by
    rw [P.leafParam_def]
    exact val_eucLeafParam_of_isJOrthonormal (P.c t) hF (P.hF_last t ht_cc) x
  have hval_eq : (fun x ↦ (P.leafParam t x).val) = eucLeafAmbientParam (P.c t) (P.F t) :=
    funext hval_pt
  have hd_eq : eucLeafAmbientParam (P.c t) (P.F t) =
      fun x ↦ (P.c t).val + eucLeafAffineCLM (P.F t) x :=
    funext (eucLeafAmbientParam_eq_add_CLM (P.c t) (P.F t))
  have hcontDiff : ContDiff ℝ 1 (fun x ↦ (P.leafParam t x).val) := by
    rw [hval_eq, hd_eq]
    exact (contDiff_const.add (eucLeafAffineCLM (P.F t)).contDiff).of_le le_top
  have hZ_img := euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_contDiff hcontDiff
    (P.hZ_leaf_vol t ht)
  have hd_leaf : ∀ x ∈ P.D t \ P.Z_leaf t, DifferentiableAt ℝ (fun v ↦ (P.leafParam t v).val) x :=
    fun x _ ↦ hcontDiff.differentiable one_ne_zero x
  have hinj_d_leaf : ∀ x ∈ P.D t \ P.Z_leaf t,
      Injective (fderiv ℝ (fun v ↦ (P.leafParam t v).val) x) := fun x _ ↦ by
    rw [hval_eq, hd_eq, fderiv_const_add, ContinuousLinearMap.fderiv]
    exact eucLeafAffineCLM_injective hF
  have hinj_leaf : InjOn (P.leafParam t) (P.D t \ P.Z_leaf t) := fun x₁ _ x₂ _ heq ↦ by
    have hval := congrArg ModelSpace.val heq
    rw [hval_pt x₁, hval_pt x₂, eucLeafAmbientParam_eq_add_CLM,
      eucLeafAmbientParam_eq_add_CLM] at hval
    exact eucLeafAffineCLM_injective hF (add_left_cancel hval)
  have hL_eq : P.leaf t = P.leafParam t '' P.D t := P.leaf_of_mem_Icc ht_cc
  have hLP_eq : P.leafParam t = eucLeafParam (P.c t) (P.F t) := funext (P.leafParam_def t)
  have hρ_int_L : IntegrableOn P.ρ (P.leafParam t '' P.D t) μHE[m] := by
    rw [hLP_eq]; exact P.hρ_leaf_int t ht
  have hvec_int_L : IntegrableOn (fun x ↦ P.ρ x • x.val) (P.leafParam t '' P.D t) μHE[m] := by
    rw [← hL_eq]; exact integrableOn_smul_val_of_isBounded
      (P.hsolid_bdd.subset (P.leaf_subset_solid t)) (hL_eq ▸ hρ_int_L)
  have hρ_int_D := (integrableOn_image_modelSpace_iff_of_null_euc (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img P.ρ).mp
    hρ_int_L
  have hρ_eq := setIntegral_image_modelSpace_eq_of_null .euclidean (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img P.ρ
  have hvec_int_D := (integrableOn_image_modelSpace_iff_of_null_euc (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img
    (fun x ↦ P.ρ x • x.val)).mp hvec_int_L
  have hvec_eq := setIntegral_image_modelSpace_eq_of_null .euclidean (P.measurableSet_D ht_cc)
    (P.hZ_leaf_meas t ht) hd_leaf hinj_d_leaf hinj_leaf (P.hZ_leaf_vol t ht) hZ_img
    (fun x ↦ P.ρ x • x.val)
  rw [← hL_eq, ← P.prop9_centeredMass_smul_c_eq_integral ht] at hvec_eq
  have hρ_int_D' : IntegrableOn (fun x ↦ P.ρ (P.leafParam t x)) (P.D t) volume :=
    hρ_int_D.congr_fun (fun x _ ↦ by
      dsimp only; rw [hval_eq, paramVolumeElem_eucLeafAmbientParam (P.c t) hF x, one_smul])
      (P.measurableSet_D ht_cc)
  have hρ_val : ∫ x in P.D t, P.ρ (P.leafParam t x) =
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) := by
    have htm := manifoldTotalMass_euclidean_eq_manifoldCenteredMass (P.rho_nonneg_leaf t)
      (P.hsolid_bdd.subset (P.leaf_subset_solid t)) (hL_eq ▸ hρ_int_L)
    conv_lhs at htm => rw [manifoldTotalMass_def, hL_eq, hρ_eq]
    rw [← htm]; exact setIntegral_congr_fun (P.measurableSet_D ht_cc) fun x _ ↦ by
      rw [hval_eq, paramVolumeElem_eucLeafAmbientParam (P.c t) hF x, one_smul]
  refine ⟨⟨hρ_int_D', hρ_val⟩, fun i ↦ ?_⟩
  let Li : Ambient (m + 1) →L[ℝ] ℝ := innerSL ℝ (colVec (P.F t) i.castSucc.succ)
  have hLi_diff (x : Fin m → ℝ) : Li ((P.leafParam t x).val - (P.c t).val) = x i := by
    change ⟪colVec (P.F t) i.castSucc.succ, (P.leafParam t x).val - (P.c t).val⟫ = x i
    rw [hval_pt x, eucLeafAmbientParam_def, add_sub_cancel_left, ← ambientBilin_euclidean]
    have hsum_apply (s : Finset (Fin m)) (g : Fin m → Ambient (m + 1)) (r : Fin (m + 2)) :
        (∑ j ∈ s, g j) r = ∑ j ∈ s, g j r := by
      induction s using Finset.induction_on with
      | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hcoord_eq : WithLp.toLp 2 (P.F t *ᵥ eucLeafCoordVec x) =
        ∑ j : Fin m, x j • colVec (P.F t) j.castSucc.succ := by
      ext r; rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        eucLeafCoordVec_zero, mul_zero, zero_add, Fin.sum_univ_castSucc, Fin.succ_last,
        eucLeafCoordVec_last, mul_zero, add_zero, hsum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, colVec_apply, eucLeafCoordVec_castSucc_succ]; ring
    rw [hcoord_eq, map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        change ambientBilin .euclidean (m + 1) (colVec (P.F t) i.castSucc.succ)
          (x j • colVec (P.F t) j.castSucc.succ) = 0
        rw [map_smul, smul_eq_mul,
          (isJOrthonormal_iff_cols .euclidean (P.F t)).mp hF i.castSucc.succ j.castSucc.succ,
          gramMatrix_apply_of_ne .euclidean (fun h ↦ hji
            (Fin.castSucc_inj.mp (Fin.succ_inj.mp h)).symm), mul_zero])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    change ambientBilin .euclidean (m + 1) (colVec (P.F t) i.castSucc.succ)
      (x i • colVec (P.F t) i.castSucc.succ) = x i
    rw [map_smul, smul_eq_mul,
      (isJOrthonormal_iff_cols .euclidean (P.F t)).mp hF i.castSucc.succ i.castSucc.succ,
      show i.castSucc.succ = i.succ.castSucc from rfl,
      gramMatrix_apply_castSucc_castSucc, mul_one]
  have h1 : IntegrableOn
      (fun x ↦ P.ρ (P.leafParam t x) • (P.leafParam t x).val) (P.D t) volume :=
    hvec_int_D.congr_fun (fun x _ ↦ by
      dsimp only; rw [hval_eq, paramVolumeElem_eucLeafAmbientParam (P.c t) hF x, one_smul])
      (P.measurableSet_D ht_cc)
  have h2 := hρ_int_D'.smul_const (P.c t).val
  have hsub_pt : (fun x ↦ P.ρ (P.leafParam t x) • ((P.leafParam t x).val - (P.c t).val)) =
      fun x ↦ P.ρ (P.leafParam t x) • (P.leafParam t x).val -
        P.ρ (P.leafParam t x) • (P.c t).val := by ext x; rw [smul_sub]
  have hvec_int_D' : IntegrableOn
      (fun x ↦ P.ρ (P.leafParam t x) • ((P.leafParam t x).val - (P.c t).val)) (P.D t) volume :=
    (h1.sub h2).congr_fun (fun x _ ↦ (smul_sub _ _ _).symm) (P.measurableSet_D ht_cc)
  have hcomp_eq : (fun x ↦ P.ρ (P.leafParam t x) * x i) =
      fun x ↦ Li (P.ρ (P.leafParam t x) • ((P.leafParam t x).val - (P.c t).val)) := by
    ext x; rw [map_smul, smul_eq_mul, hLi_diff]
  refine ⟨hcomp_eq ▸ Li.integrable_comp hvec_int_D', ?_⟩
  rw [hcomp_eq, Li.integral_comp_comm hvec_int_D']
  have hdiff_zero :
      ∫ x in P.D t, P.ρ (P.leafParam t x) • ((P.leafParam t x).val - (P.c t).val) = 0 := by
    rw [hsub_pt, integral_sub h1 h2,
      show ∫ x in P.D t, P.ρ (P.leafParam t x) • (P.leafParam t x).val =
          manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) •
            (P.c t).val by
        rw [hvec_eq]; exact setIntegral_congr_fun (P.measurableSet_D ht_cc) fun x _ ↦ by
          rw [hval_eq, paramVolumeElem_eucLeafAmbientParam (P.c t) hF x, one_smul],
      integral_smul_const, hρ_val, sub_self]
  rw [hdiff_zero, map_zero]
/-- **Proposition 10, part 1**: for every $t \in (a, b)$ and $i : \mathrm{Fin}\,
m$, $\int_{D_t} \rho(\mathbf{r}(t, x)) x_i\, \mathrm{d}x = 0$. -/
theorem leaf_integral_coord_eq_zero {t : ℝ} (ht : t ∈ Ioo P.a P.b) (i : Fin m) :
    ∫ x in P.D t, P.ρ (P.leafParam t x) * x i = 0 :=
  ((P.leaf_coord_integrable_and_integral ht).2 i).2
/-- **Proposition 10, part 2**: for every $t \in (a, b)$,
$\int_{D_t} \rho(\mathbf{r}(t, x))\, \mathrm{d}x = m_{\mathrm{cen}}(L_t, \rho)$. -/
theorem leaf_integral_eq_centeredMass {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    ∫ x in P.D t, P.ρ (P.leafParam t x) =
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) :=
  (P.leaf_coord_integrable_and_integral ht).1.2
/-- Total-mass form of Proposition 10: $\int_{D_t} \rho(\mathbf{r}(t, x))\, \mathrm{d}x =
m_{\mathrm{tot}}(L_t, \rho)$. -/
theorem leaf_integral_eq_totalMass {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    ∫ x in P.D t, P.ρ (P.leafParam t x) = manifoldTotalMass .euclidean m (P.leaf t) P.ρ := by
  have ht_cc := Ioo_subset_Icc_self ht
  have hL_eq : P.leaf t = P.leafParam t '' P.D t := P.leaf_of_mem_Icc ht_cc
  have hLP_eq : P.leafParam t = eucLeafParam (P.c t) (P.F t) := funext (P.leafParam_def t)
  rw [P.leaf_integral_eq_centeredMass ht, manifoldTotalMass_euclidean_eq_manifoldCenteredMass
    (P.rho_nonneg_leaf t) (P.hsolid_bdd.subset (P.leaf_subset_solid t))
    (by rw [hL_eq, hLP_eq]; exact P.hρ_leaf_int t ht)]
/-- Weighted normal-speed integral across an interior Euclidean leaf $L_t$ ($t \in (a, b)$):
$\int_{D_t} \rho |\cos\theta_t + \sum_i \alpha_i x_i|\, \mathrm{d}x =
m_{\mathrm{cen}}(L_t, \rho) \cos\theta_t$. -/
theorem leaf_integral_abs_normalSpeed_eq {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    ∫ x in P.D t, P.ρ (P.leafParam t x) * |P.normalSpeed t x| =
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  have ht_cc := Ioo_subset_Icc_self ht
  let f_signed (x : Fin m → ℝ) : ℝ := P.ρ (P.leafParam t x) * P.normalSpeed t x
  have hf_expand : f_signed = fun x ↦ P.cosSlant t * P.ρ (P.leafParam t x) +
      ∑ i : Fin m, frameAlpha .euclidean (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t x) * x i) := by
    ext x; dsimp only [f_signed]; rw [P.normalSpeed_def, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsum (s : Finset (Fin m)) :
      IntegrableOn (fun x ↦ ∑ i ∈ s, frameAlpha .euclidean (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t x) * x i)) (P.D t) volume ∧
      ∫ x in P.D t, (∑ i ∈ s, frameAlpha .euclidean (P.F t) (P.FDeriv t) i *
        (P.ρ (P.leafParam t x) * x i)) = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hi_int := ((P.leaf_coord_integrable_and_integral ht).2 i).1.const_mul
          (frameAlpha .euclidean (P.F t) (P.FDeriv t) i)
        exact ⟨hi_int.add ih.1, by rw [integral_add hi_int ih.1, ih.2, add_zero,
          integral_const_mul, P.leaf_integral_coord_eq_zero ht i, mul_zero]⟩
  have hsigned_val : ∫ x in P.D t, f_signed x =
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
    rw [hf_expand, integral_add
      ((P.leaf_coord_integrable_and_integral ht).1.1.const_mul (P.cosSlant t))
      (hsum Finset.univ).1, (hsum Finset.univ).2, add_zero, integral_const_mul,
      P.leaf_integral_eq_centeredMass ht, mul_comm]
  have hdom_ae := ae_eq_sdiff_of_inter_null_euc (P.hZ_leaf_vol t ht)
  have hDm := (P.measurableSet_D ht_cc).diff (P.hZ_leaf_meas t ht)
  have hnonneg_lhs : 0 ≤ ∫ x in P.D t \ P.Z_leaf t,
      P.ρ (P.leafParam t x) * |P.normalSpeed t x| :=
    setIntegral_nonneg hDm fun x hx ↦ mul_nonneg (P.rho_nonneg_leaf t _
      (P.leaf_of_mem_Icc ht_cc ▸ mem_image_of_mem _ hx.1)) (abs_nonneg _)
  rcases P.hspeed_sign t ht with hpos | hneg
  · exact (setIntegral_congr_set hdom_ae).trans <| (setIntegral_congr_fun hDm fun x hx ↦ by
      dsimp only [f_signed]; rw [P.normalSpeed_eq_eucNormalSpeed, abs_of_nonneg (hpos x hx)]
    ).trans <| (setIntegral_congr_set hdom_ae).symm.trans hsigned_val
  · have heq_neg : ∫ x in P.D t \ P.Z_leaf t, P.ρ (P.leafParam t x) * |P.normalSpeed t x| =
        -(manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
          P.cosSlant t) := by
      rw [setIntegral_congr_fun hDm fun x hx ↦ show _ = -f_signed x by
          dsimp only [f_signed]; rw [P.normalSpeed_eq_eucNormalSpeed,
            abs_of_nonpos (hneg x hx)]; ring,
        integral_neg f_signed, ← setIntegral_congr_set hdom_ae, hsigned_val]
    have hrhs_nonneg := mul_nonneg (manifoldCenteredMass_nonneg (k := m) (P.rho_nonneg_leaf t))
      (P.cosSlant_nonneg ht_cc)
    rw [setIntegral_congr_set hdom_ae, heq_neg,
      show manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
        P.cosSlant t = 0 by linarith, neg_zero]

end EuclideanPappusSolid

end Papers.arxiv_2412_03080
